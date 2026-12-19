import WPP.Guarantee
namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E) (p : E → Price) (s : E → Bool)

def switch : Graph V E where
  src e := if s e then G.dst e else G.src e
  dst e := if s e then G.src e else G.dst e

def prices (e : E) : Price :=
  if s e then ⟨(p e).b,(p e).a,(p e).hb,(p e).ha⟩ else p e

def switched (x : E → ℚ) (e : E) := if s e then -x e else x e

theorem cut_switch (X : V → Bool) : (switch G s).cut X = G.cut X := by
  ext e
  cases he : s e <;> simp [switch,Graph.cut,he,ne_comm]

theorem bal_switch {x : E → ℚ} (h : Balanced G x) :
    Balanced (switch G s) (switched s x) := by
  intro X
  rw [cut_switch, ← h X]
  apply Finset.sum_congr rfl
  intro e he
  have hx := (Finset.mem_filter.mp he).2
  cases hs : s e <;> cases ha : X (G.src e) <;> cases hb : X (G.dst e) <;>
    simp_all only [switch,Graph.dir,switched, Bool.false_eq_true, if_true,if_false,
      ne_eq, not_true_eq_false, neg_one_mul,one_mul,neg_neg]

theorem join_switch (ej : JoinProperty G) : JoinProperty (switch G s) := by
  intro t w ho ht hw
  have ho' : OddCuts G t := by simpa only [OddCuts,cut_switch] using ho
  obtain ⟨j,hj,hc⟩ := ej t w ho' ht hw
  exact ⟨j,by simpa only [Join,Parity,cut_switch] using hj,hc⟩

theorem pack_switch (ds : PackProperty G) : PackProperty (switch G s) := by
  intro m h h₁ h₂
  obtain ⟨k,hk⟩ := ds m h h₁ (by simpa only [Thick,cut_switch] using h₂)
  exact ⟨k,hk.nonneg,fun i => by simpa only [Parity,cut_switch] using hk.parity i,hk.disjoint⟩

theorem swap_cost (x r : E → ℚ) :
    Plan.cost (prices p s) ⟨switched s x,r⟩ = Plan.cost p ⟨x,r⟩ := by
  apply Finset.sum_congr rfl
  intro e _
  cases h : s e <;> simp [prices,switched,h,charge,Price.c]; ring

theorem valid_back {w : Plan E} (h : Valid (switch G s) w) :
    Valid G ⟨switched s w.net,w.vol⟩ := by
  refine ⟨?_,?_⟩
  · have hg : switch (switch G s) s = G := by
      cases G with
      | mk a b =>
        apply congrArg₂ Graph.mk <;> funext e <;> cases h : s e <;> simp [switch,h]
    rw [← hg]
    exact bal_switch (switch G s) s h.1
  · intro e
    obtain ⟨⟨k,hk⟩,hl,ha,⟨j,hj⟩⟩ := h.2 e
    cases hs : s e
    · simpa only [switched,hs,Bool.false_eq_true,if_false] using h.2 e
    · simp only [switched,hs,if_true,abs_neg]
      exact ⟨⟨-k,by simp [hk]⟩,hl,ha,⟨j+k,by push_cast; linarith⟩⟩

theorem back_cost (w : Plan E) :
    Plan.cost p ⟨switched s w.net,w.vol⟩ = w.cost (prices p s) := by
  have he : switched s (switched s w.net) = w.net := by
    funext e; cases hs : s e <;> simp [switched,hs]
  rw [← swap_cost p s,he]

def negdir (x : E → ℚ) (e : E) := decide (x e < 0)

omit [Fintype E] in
theorem positive_net (x : E → ℚ) : switched (negdir x) x = fun e => |x e| := by
  funext e
  by_cases h : x e < 0
  · simp [switched,negdir,h,abs_of_neg h]
  · simp [switched,negdir,h,abs_of_nonneg (not_lt.mp h)]

def extra (v : Plan E) (e : E) := v.vol e - 1

theorem normalize {v : Plan E} (h : Relaxed G v) :
    IsLP (switch G (negdir v.net)) (switched (negdir v.net) v.net) (extra v) := by
  refine ⟨bal_switch G _ h.1,?_,?_⟩
  · rw [positive_net]; intro e
    obtain ⟨h₁,h₂⟩ := h.2.1 e
    exact ⟨abs_nonneg _,sub_nonneg.mpr h₁, by unfold extra; linarith⟩
  · simpa only [OddCuts,extra,cut_switch] using h.2.2

/-- The input may use any reference directions. Only the two parity
theorems remain as graph-specific hypotheses in this LP-relative statement. -/
theorem arbitrary_rounding [Nonempty V] (conn : Connected G)
    (ej : JoinProperty G) (ds : PackProperty G) (v : Plan E) (h : Relaxed G v) :
    ∃ l, Tour G l ∧ cost p l ≤ (20923/14011)*v.cost p ∧
      (l.length:ℚ) ≤ ∑ e, (2*|v.net e|+4) := by
  let s := negdir v.net
  obtain ⟨R⟩ := makeRun (join_switch G s ej) (pack_switch G s ds) (normalize G h) (prices p s)
  obtain ⟨l,hl,he,hlen⟩ := recover G conn p (valid_back G s R.bound.1)
  refine ⟨l,hl,?_,hlen.le.trans ?_⟩
  · rw [he,back_cost]
    have eq : (original (switched s v.net) (extra v)).cost (prices p s) = v.cost p := by
      have hv : (fun e => 1+extra v e) = v.vol := by funext e; unfold extra; ring
      unfold original; rw [hv,swap_cost]
    exact R.ratio.trans_eq (congrArg (fun c : ℚ => 20923/14011*c) eq)
  · apply Finset.sum_le_sum
    intro e _
    have hh := R.volume e
    exact hh.trans_eq (congrArg (fun y : ℚ => 2*y+4) (congrFun (positive_net v.net) e))

theorem conditional_approximation [Nonempty V] (conn : Connected G)
    (ej : JoinProperty G) (ds : PackProperty G) (v : Plan E)
    (h : Relaxed G v) (opt : ∀ u, Relaxed G u → v.cost p ≤ u.cost p) :
    ∃ l, Tour G l ∧ cost p l ≤ (20923/14011)*v.cost p ∧
      (∀ k, Tour G k → cost p l ≤ (20923/14011)*cost p k) ∧
      (l.length:ℚ) ≤ ∑ e, (2*|v.net e|+4) := by
  obtain ⟨l,hl,hc,hv⟩ := arbitrary_rounding G p conn ej ds v h
  refine ⟨l,hl,hc,?_,hv⟩
  intro k hk
  obtain ⟨w,hw,he⟩ := tour_to_plan G p hk
  rw [← he]
  exact hc.trans (mul_le_mul_of_nonneg_left (opt _ (valid_relaxed G hw)) (by norm_num))
end WPP
