import WPP.Search
import WPP.Recovery

namespace WPP
variable {V E : Type} [Fintype E] (G : Graph V E) (p : E → Price) (f t : E → ℚ)

def req (j : E → ℚ) (e : E) := 1+j e
def twice (f : E → ℚ) (e : E) := 2*f e

/-- Data required from the construction. No bound on any candidate cost
is a field of this record. A join need only meet its fractional comparison. -/
structure Run where
  lp : IsLP G f t
  b : Blend G f
  j : E → ℚ
  join : Join G (fun _ => 1) j
  price : (∑ e, ell (p e) (f e)*j e) ≤ ∑ e, ell (p e) (f e)*t e
  aug : Blend G (shift (twice f) (req j))
  k : Fin b.n → Fin 11 → E → ℤ
  pack : ∀ i, Packing G (cap t (b.pt i)) (k i)
  z : Fin b.n → E → Dir
  orient : ∀ i a, Oriented G (evenSet (b.pt i) (k i) a) (fun e => z i e a)
  last : Blend G (chosen p b z)

variable {G p f t}

theorem req_whole {j : E → ℚ} (hj : Join G (fun _ => 1) j) (e : E) :
    Whole (req j e) := by
  rcases hj.1 e with h|h
  · exact ⟨1,by norm_num [req,h]⟩
  · exact ⟨2,by norm_num [req,h]⟩

theorem req_low {j : E → ℚ} (hj : Join G (fun _ => 1) j) (e : E) :
    1 ≤ req j e := by rcases hj.1 e with h|h <;> norm_num [req,h]

theorem twice_bal (b : Balanced G f) : Balanced G (twice f) := by
  intro X
  simp only [twice,mul_left_comm (G.dir X _) 2,← Finset.mul_sum,b X,mul_zero]

def GridLaw (b : Blend G f) :=
  ∀ D : ℚ, Whole D → (∀ e, Whole (D*f e)) → ∀ i, Whole (D*b.law.p i)

theorem makeRunGrid (ej : JoinProperty G) (ds : PackProperty G) (a : IsLP G f t) (p : E → Price) :
    ∃ R : Run G p f t, GridLaw R.b := by
  have tu := integral_flow_decomposition G
  obtain ⟨b,_,hgrid⟩ := split_flow G f (fun X => ⟨0,by simpa [divergence] using a.1 X⟩)
  obtain ⟨j,hj,hc⟩ := ej t (fun e => ell (p e) (f e)) a.2.2 (fun e => (a.2.1 e).excess)
    (fun e => (join_weight (p e) (a.2.1 e)).1)
  obtain ⟨aug⟩ := tu _ (shift_div G (twice_bal a.1) (req_whole hj) (join_even G hj))
  have ex (i : Fin b.n) : ∃ k, Packing G (cap t (b.pt i)) k :=
    ds _ (fun _ => ⟨_,rfl⟩) (fun e => by
      unfold cap; exact_mod_cast (copies_bounds (g := b.pt i e) (a.2.1 e).excess).1)
      (auxiliary_cut G a _)
  choose k pk using ex
  have eo (i : Fin b.n) (s : Fin 11) : ∃ z, Oriented G (evenSet (b.pt i) (k i) s) z :=
    orient G tu (fun _ => flip_bit (bit_miss _) (residue_bit _))
      (flip_even G (fun _ => bit_miss _) (projected G (pk i)
        (cap_parity G a (pt_balanced G b a.1 i) (b.near i)) s))
  choose y hy using eo
  let z := fun i e s => y i s e
  let r := bestPair p b z
  have hb : Balanced G (chosen p b z) :=
    perturb_balanced G (z := z r.1) a.1 (pt_balanced G b a.1 r.1)
      (fun s => (hy r.1 s).1) r.2
  obtain ⟨last⟩ := box_circulation G tu hb
  exact ⟨⟨a,b,j,hj,hc,aug,k,pk,z,hy,last⟩,hgrid⟩

theorem makeRun (ej : JoinProperty G) (ds : PackProperty G) (a : IsLP G f t) (p : E → Price) :
    Nonempty (Run G p f t) := by
  obtain ⟨R,_⟩ := makeRunGrid ej ds a p
  exact ⟨R⟩

namespace Run
variable (R : Run G p f t)
def firstPlan := direct (R.b.pt (R.b.minPoint (value p)))
def lifted (y : E → ℚ) := augment (req R.j) (back (req R.j) y)
def secondPlan := R.lifted (R.aug.pt (R.aug.minPoint (fun v => (R.lifted v).cost p)))
def thirdPlan := direct (R.last.pt (R.last.minPoint (value p)))
def output := cheaper p (cheaper p R.firstPlan R.secondPlan) R.thirdPlan

theorem first_ok : Valid G R.firstPlan ∧ R.firstPlan.cost p ≤ ∑ e, B₁ (p e) (f e) := by
  refine ⟨direct_valid G (pt_balanced G R.b R.lp.1 _) (fun e => (R.b.near _ e).1),
    (R.b.bound (value p)).trans_eq ?_⟩
  unfold value; rw [Law.sum]
  exact Finset.sum_congr rfl fun e _ => avg_first _ (R.lp.2.1 e)
    (fun i => R.b.near i e) (R.b.mean e)

theorem second_ok : Valid G R.secondPlan ∧ R.secondPlan.cost p ≤ ∑ e, B₂ (p e) (f e) (t e) := by
  let F := fun v => (R.lifted v).cost p
  let i := R.aug.minPoint F
  have he (e) : EvenQ (back (req R.j) (R.aug.pt i) e-req R.j e) := by
    obtain ⟨k,hk⟩ := (R.aug.near i e).1
    exact ⟨k,by unfold back; rw [hk]; ring⟩
  refine ⟨aug_valid G (back_balance G (twice_bal R.lp.1) R.aug i)
    (req_whole R.join) (req_low R.join) he, (R.aug.bound F).trans ?_⟩
  have ee : R.aug.law.ev (fun s => F (R.aug.pt s)) =
      ∑ e, charge (p e) (2*f e) (max (1+R.j e) (2*f e)) := by
    unfold F lifted Plan.cost
    rw [Law.sum]
    exact Finset.sum_congr rfl fun e _ => aug_expected (p e) R.aug.law
      (req_whole R.join e) (req_low R.join e) (mul_nonneg (by norm_num) (R.lp.2.1 e).flow)
      (fun s => R.aug.pt s e) (R.aug.mean e) (fun s => R.aug.near s e)
  rw [ee]
  apply le_trans (Finset.sum_le_sum (fun e _ => second_edge (f := f e) (p e) (R.join.1 e)))
  unfold B₂
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun e => 2*((p e).a * f e) +
      (p e).c*u (f e)^2) (g := fun e => (p e).c*q (f e) (t e))]
  exact add_le_add le_rfl (R.price.trans (Finset.sum_le_sum
    (fun e _ => (join_weight (p e) (R.lp.2.1 e)).2)))

theorem chosen_bal : Balanced G (chosen p R.b R.z) := by
  let r := bestPair p R.b R.z
  exact perturb_balanced G (z := R.z r.1) R.lp.1 (pt_balanced G R.b R.lp.1 r.1)
    (fun s => (R.orient r.1 s).1) r.2

theorem third_ok : Valid G R.thirdPlan ∧ R.thirdPlan.cost p ≤ ∑ e, B₃ (p e) (f e) (t e) := by
  refine ⟨direct_valid G (pt_balanced G R.last R.chosen_bal _)
    (fun e => (R.last.near _ e).1), (R.last.bound (value p)).trans ?_⟩
  have he : R.last.law.ev (fun i => value p (R.last.pt i)) = value p (chosen p R.b R.z) := by
    unfold value; rw [Law.sum]
    exact Finset.sum_congr rfl fun e _ => interpolate _ _ (fun i => R.last.pt i e)
      (R.last.mean e) (fun i => R.last.near i e)
  apply le_trans (he.le.trans (pair_bound p R.b R.z))
  simp only [value,Law.sum]
  exact Finset.sum_le_sum fun e _ => avg_third (p e) (R.lp.2.1 e)
    (g := fun j => R.b.pt j e) (z := fun j => R.z j e)
    (fun j => R.b.near j e) (R.b.mean e)
    (fun j => incidence G (z := R.z j) (R.pack j) (R.orient j) e)

theorem bound : Valid G R.output ∧
    14011*R.output.cost p ≤ 20923*(original f t).cost p - ∑ e, loss (p e) (f e) (t e) := by
  obtain ⟨hv,hl,hr⟩ := cheaper_spec G p R.first_ok.1 R.second_ok.1
  obtain ⟨hw,ha,hb⟩ := cheaper_spec G p hv R.third_ok.1
  exact ⟨hw,weighted p f t _ (ha.trans (hl.trans R.first_ok.2))
    (ha.trans (hr.trans R.second_ok.2)) (hb.trans R.third_ok.2)⟩

theorem ratio : R.output.cost p ≤ (20923/14011)*(original f t).cost p := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun e _ => loss_nonneg (p e) (R.lp.2.1 e))
  linarith only [R.bound.2,h]

/-- Number of entries in the four search lists. Does not count data preparation. -/
def visits : ℕ := (List.finRange R.b.n).length + (List.finRange R.aug.n).length +
    (pairs R.b.n).length + (List.finRange R.last.n).length

theorem search_bound : R.visits ≤ 2051*(Fintype.card E+1) := by
  simp only [visits,List.length_finRange,pairs_length]
  have := R.b.small
  have := R.aug.small
  have := R.last.small
  omega
end Run
end WPP
