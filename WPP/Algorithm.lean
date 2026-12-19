import WPP.Choices
/-! Correctness of the algorithm with exact subproblem minima. -/
namespace WPP
variable {E V : Type} [Fintype E]
namespace Exact
variable {G : Graph V E} {p : E → Price} {f t : E → ℚ} (A : Exact G p f t)

def thirdPlan := direct A.g
def output := cheaper p (cheaper p A.R.firstPlan A.second) A.thirdPlan

theorem first_min (i : Fin A.R.b.n) :
    A.R.firstPlan.cost p ≤ value p (A.R.b.pt i) :=
  select_spec (fun j => value p (A.R.b.pt j)) _ A.R.b.nonempty i (List.mem_finRange _)

theorem pair_min (r : Fin A.R.b.n × S) :
    value p (chosen p A.R.b A.R.z) ≤ value p (perturbFamily A.R.b A.R.z r) :=
  select_spec (fun r => value p (perturbFamily A.R.b A.R.z r)) _
    (pairs_nonempty A.R.b) r (pairs_all _)

theorem second_bound : A.second.cost p ≤ ∑ e, B₂ (p e) (f e) (t e) := by
  apply le_trans _ A.R.second_ok.2
  exact A.least _ ⟨A.R.second_ok.1.1,fun e => ⟨le_max_left _ _,(A.R.second_ok.1.2 e).2.2.1⟩⟩

theorem third_bound : Valid G A.thirdPlan ∧ A.thirdPlan.cost p ≤ ∑ e, B₃ (p e) (f e) (t e) := by
  let i := A.R.last.minPoint (value p)
  exact ⟨direct_valid G A.box.1 (fun e => (A.box.2.1 e).1),
    (A.box.2.2 _ (pt_balanced G A.R.last A.R.chosen_bal i)
      (fun e => seg (A.R.last.near i e))).trans A.R.third_ok.2⟩

theorem best : Valid G A.output ∧ A.output.cost p ≤ A.R.firstPlan.cost p ∧
    A.output.cost p ≤ A.second.cost p ∧ A.output.cost p ≤ A.thirdPlan.cost p := by
  obtain ⟨h,h1,h2⟩ := cheaper_spec G p A.R.first_ok.1 A.valid
  obtain ⟨hv,ha,hb⟩ := cheaper_spec G p h A.third_bound.1
  exact ⟨hv,ha.trans h1,ha.trans h2,hb⟩

theorem strong : 14011*A.output.cost p ≤
    20923*(original f t).cost p - ∑ e, loss (p e) (f e) (t e) :=
  weighted p f t _ (A.best.2.1.trans A.R.first_ok.2)
    (A.best.2.2.1.trans A.second_bound) (A.best.2.2.2.trans A.third_bound.2)

theorem ratio : A.output.cost p ≤ (20923/14011)*(original f t).cost p := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun e _ => loss_nonneg (p e) (A.R.lp.2.1 e))
  linarith only [A.strong,h]

theorem traversal_bound (hs : ∀ e, f e ≤ 2*Fintype.card E) (e : E) :
    A.output.vol e ≤ 4*Fintype.card E+4 := by
  have h1 : A.R.firstPlan.vol e ≤ 4*Fintype.card E+4 := by linarith [hs e,A.R.vol_first e]
  have h2 : A.second.vol e ≤ 4*Fintype.card E+4 := by linarith [A.small e,mass_ceiling e]
  have h3 : A.thirdPlan.vol e ≤ 4*Fintype.card E+4 := by
    apply volume_sufficient
    · obtain ⟨h1',h2'⟩ := abs_lt.mp (A.box.2.1 e).2
      obtain ⟨l,u⟩ := abs_le.mp (A.R.chosen_small e)
      rw [abs_le]; constructor <;> linarith [hs e]
    · linarith [mass_ceiling e]
  unfold output cheaper
  split_ifs <;> assumption

theorem copies_bound (i : Fin A.R.b.n) :
    (∑ e, cap t (A.R.b.pt i) e) ≤ 23*Fintype.card E := by
  calc
    _ ≤ ∑ _ : E, (23:ℚ) := Finset.sum_le_sum fun e _ => by
      unfold cap
      exact_mod_cast (copies_bounds (g := A.R.b.pt i e) (A.R.lp.2.1 e).excess).2
    _ = _ := by simp [mul_comm]

theorem pair_count : (pairs A.R.b.n).length ≤ 2048*(Fintype.card E+1) := by
  rw [pairs_length,mul_comm]
  exact Nat.mul_le_mul_left _ A.R.b.small
end Exact

variable (G : Graph V E) (p : E → Price)

structure Trace where
  v : Plan E
  feasible : Relaxed G v
  optimal : ∀ y, Relaxed G y → v.cost p ≤ y.cost p
  bounded : ∀ e, v.vol e ≤ 2*Fintype.card E
  A : Exact (switch G (negdir v.net)) (prices p (negdir v.net))
    (switched (negdir v.net) v.net) (extra v)

theorem trace_exists [Fintype V] : Nonempty (Trace G p) := by
  obtain ⟨v,hv,ho,hb⟩ := small_lp G p
  obtain ⟨A⟩ := exact_exists _ (prices p (negdir v.net)) (normalize G hv)
  exact ⟨⟨v,hv,ho,hb,A⟩⟩

namespace Trace
variable {G p} (T : Trace G p)

def result : Plan E := ⟨switched (negdir T.v.net) T.A.output.net,T.A.output.vol⟩
def deficit : ℚ := ∑ e, loss (prices p (negdir T.v.net) e) (|T.v.net e|) (extra T.v e)

theorem valid : Valid G T.result := valid_back G _ T.A.best.1

theorem base : (original (switched (negdir T.v.net) T.v.net) (extra T.v)).cost
    (prices p (negdir T.v.net)) = T.v.cost p := by
  have hv : (fun e => 1+extra T.v e) = T.v.vol := by funext e; unfold extra; ring
  unfold original; rw [hv]; exact swap_cost p _ _ _

theorem strong : 14011*T.result.cost p ≤ 20923*T.v.cost p - T.deficit := by
  have h := T.A.strong
  rw [T.base] at h
  have he : T.result.cost p = _ := back_cost p _ T.A.output
  rw [he]
  unfold deficit
  simpa only [positive_net] using h

theorem ratio : T.result.cost p ≤ (20923/14011)*T.v.cost p := by
  have h := T.A.ratio
  rw [T.base] at h
  exact (back_cost p _ T.A.output).le.trans h

theorem lower (k) (hk : Tour G k) : T.v.cost p ≤ cost p k := by
  obtain ⟨w,hw,he⟩ := tour_to_plan G p hk
  rw [← he]
  exact T.optimal w (valid_relaxed G hw)

theorem length_bound : (∑ e, T.result.vol e) ≤ (Fintype.card E:ℚ)*(4*Fintype.card E+4) := by
  have hs (e) : switched (negdir T.v.net) T.v.net e ≤ 2*Fintype.card E := by
    rw [positive_net]; exact (T.feasible.2.1 e).2.trans (T.bounded e)
  simpa [nsmul_eq_mul,result] using Finset.sum_le_card_nsmul Finset.univ T.A.output.vol
    (4*(Fintype.card E:ℚ)+4) (fun e _ => T.A.traversal_bound hs e)

theorem correct [Nonempty V] (conn : Connected G) :
    ∃ l, Tour G l ∧ cost p l = T.result.cost p ∧
      14011*cost p l ≤ 20923*T.v.cost p - T.deficit ∧
      cost p l ≤ (20923/14011)*T.v.cost p ∧
      (∀ k, Tour G k → (20923/14011)*T.v.cost p ≤ (20923/14011)*cost p k) ∧
      l.length ≤ Fintype.card E*(4*Fintype.card E+4) := by
  obtain ⟨l,hl,he,hs⟩ := recover G conn p T.valid
  refine ⟨l,hl,he,by rw [he]; exact T.strong,he.le.trans T.ratio,
    fun k hk => mul_le_mul_of_nonneg_left (T.lower k hk) (by norm_num),?_⟩
  exact_mod_cast hs.le.trans T.length_bound
end Trace
end WPP
