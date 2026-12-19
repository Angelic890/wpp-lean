import WPP.Buckets
/-! Polynomial bit size of a common denominator for an optimal bounded LP point.
All rows and right hand sides are integral and each row is sparse. -/
namespace WPP.Grid
variable {E V : Type} [Fintype E] (G : Graph V E) (p : E → Price)

noncomputable def limits (x : Plan E) : E ⊕ Row V E → ℚ :=
  Sum.elim (fun e => 2*Fintype.card E - x.vol e) (margin G x)

theorem model (x : Plan E) :
    Good (fun y => Balanced G y.net) (limits G) x ↔
    Relaxed G x ∧ ∀ e, x.vol e ≤ 2*Fintype.card E := by
  classical
  constructor
  · intro h
    exact ⟨(rows_correct G _).mp ⟨h.1,fun i => h.2 (.inr i)⟩,
      fun e => sub_nonneg.mp (h.2 (.inl e))⟩
  · rintro ⟨h,hb⟩
    exact ⟨h.1,fun i => Sum.rec (fun e => sub_nonneg.mpr (hb e))
      (fun j => ((rows_correct G _).mpr h).2 j) i⟩

theorem system : LinearData (fun y => Balanced G y.net) (limits G) (Plan.cost p) blendPlan := by
  classical
  refine ⟨(linear_lp G p).closed,?_,(linear_lp G p).value,?_⟩
  · intro x y t i
    rcases i with e|j
    · simp [limits,blendPlan]; ring
    · exact (linear_lp G p).rows x y t j
  · intro x hx
    exact (linear_lp G p).lower x ((rows_correct G _).mpr ((model G _).mp hx).1)

variable {M D : ℕ} {x : Plan E} {u v : E → ℚ}

theorem stays_balanced (hx : Balanced G x.net) (hm : Fintype.card E < M)
    (hu : ∀ e, Fits M D (x.net e) (u e)) : Balanced G (fun e => x.net e+u e) := by
  intro X
  have hz : Whole (∑ e ∈ G.cut X, G.dir X e*x.net e) := ⟨0,by rw [hx X]; simp⟩
  have ha (e : E) : Fits M D (G.dir X e*x.net e) (G.dir X e*u e) := by
    cases h : X (G.src e)
    · simpa [Graph.dir,h] using neg (hu e)
    · simpa [Graph.dir,h] using hu e
  have hh := sum_zero (G.cut X) (lt_of_le_of_lt (Finset.card_le_univ _) hm) ha hz
  simp only [mul_add,Finset.sum_add_distrib,hx X,hh,zero_add]

def perturbPlan (x : Plan E) (u v : E → ℚ) : Plan E :=
  ⟨fun e => x.net e + u e,fun e => x.vol e + v e⟩

theorem preserves_rows (hm : Fintype.card E < M) (hm' : 2 < M)
    (hu : ∀ e, Fits M D (x.net e) (u e)) (hv : ∀ e, Fits M D (x.vol e) (v e))
    (i) (h : limits G x i = 0) : limits G (perturbPlan x u v) i = 0 := by
  classical
  rcases i with e|e|e|e|X
  · change 2*(Fintype.card E:ℚ)-x.vol e = 0 at h
    have hz := single_zero hm' (hv e)
      ⟨2*(Fintype.card E:ℤ),by push_cast; linarith⟩
    simpa [limits,perturbPlan,hz] using h
  · change x.vol e-1=0 at h
    have hz := single_zero hm' (hv e) ⟨1,by push_cast; linarith⟩
    simpa [limits,margin,perturbPlan,hz] using h
  · change x.vol e-x.net e=0 at h
    have he := cancel hm' (hv e) (hu e) (sub_eq_zero.mp h)
    change x.vol e + v e - (x.net e + u e) = 0
    linarith
  · change x.vol e+x.net e=0 at h
    have he := cancel hm' (hv e) (neg (hu e)) (by linarith)
    change x.vol e + v e + (x.net e + u e) = 0
    linarith
  · by_cases ho : EvenQ ((G.cut X).card:ℚ)
    · simp [limits,margin,ho]
    simp only [limits,margin,Sum.elim_inr,if_neg ho,perturbPlan,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at h ⊢
    have hw : Whole (∑ e ∈ G.cut X, x.vol e) := ⟨((G.cut X).card:ℤ)+1,by push_cast; linarith⟩
    rw [sum_zero (G.cut X) (lt_of_le_of_lt (Finset.card_le_univ _) hm) hv hw,add_zero]
    exact h

def bits (m : ℕ) := (m+3)*(m+m)

def OnGrid (x : Plan E) (D : ℕ) :=
  (∀ e, Whole (D*x.net e)) ∧ (∀ e, Whole (D*x.vol e))

variable [Fintype V] [DecidableEq V]

theorem grid_of_rigid
    (hx : Optimal (fun y => Balanced G y.net) (limits G) (Plan.cost p) x)
    (hmax : ∀ z, Optimal (fun y => Balanced G y.net) (limits G) (Plan.cost p) z →
      ¬fixedRows (limits G) x ⊂ fixedRows (limits G) z) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^bits (Fintype.card E) ∧ OnGrid x D := by
  let M := Fintype.card E+3
  have hm : Fintype.card E < M := by unfold M; omega
  have hm' : 2 < M := by unfold M; omega
  obtain ⟨d,hd,hb,z,hz⟩ := pigeon (Sum.elim x.net x.vol : E ⊕ E → ℚ) M (by omega)
  let a := fun e => z (.inl e)
  let b := fun e => z (.inr e)
  have ha (e) : Fits M d (x.net e) (a e) := hz (.inl e)
  have hv (e) : Fits M d (x.vol e) (b e) := hz (.inr e)
  have he := rigid (system G p) hx hmax (y := perturbPlan x a b)
    (stays_balanced G hx.1.1 hm ha) (preserves_rows G hm hm' ha hv)
  have same (e) : b e = 0 ∧ a e = 0 := by
    have h1 := he (.inl e)
    have h2 := he (.inr (.inr (.inl e)))
    simp only [limits,margin,perturbPlan,Sum.elim_inl,Sum.elim_inr] at h1 h2
    constructor <;> linarith
  refine ⟨d,hd,?_,fun e => ?_,fun e => ?_⟩
  · rw [Fintype.card_sum] at hb
    unfold bits
    rw [pow_mul]
    exact hb.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
  · simpa [(same e).2] using (ha e).1
  · simpa [(same e).1] using (hv e).1

omit [DecidableEq V] in
theorem encoded_optimum :
    ∃ x D, Relaxed G x ∧ (∀ y, Relaxed G y → x.cost p ≤ y.cost p) ∧
      (∀ e, x.vol e ≤ 2*Fintype.card E) ∧
      0 < D ∧ D ≤ 2^bits (Fintype.card E) ∧ OnGrid x D := by
  classical
  obtain ⟨w,hw,ho,hb⟩ := small_lp G p
  obtain ⟨x,hx,hm⟩ := full (system G p) ((model G _).mpr ⟨hw,hb⟩)
  obtain ⟨d,hd,hs,hg⟩ := grid_of_rigid G p hx hm
  obtain ⟨h1,h2⟩ := (model G _).mp hx.1
  exact ⟨x,d,h1,fun y hy => (hx.2 w ((model G _).mpr ⟨hw,hb⟩)).trans (ho y hy),h2,hd,hs,hg⟩
end WPP.Grid
