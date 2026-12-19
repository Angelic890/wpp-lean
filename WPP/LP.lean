import WPP.Attainment
import WPP.Bounded
import Mathlib.Data.Fintype.Sum

namespace WPP
variable {V E : Type} [Fintype E] (G : Graph V E) (p : E → Price)

abbrev Row (V E : Type) := E ⊕ E ⊕ E ⊕ (V → Bool)
noncomputable def margin (x : Plan E) : Row V E → ℚ := by
  classical
  exact Sum.elim (fun e => x.vol e-1)
    (Sum.elim (fun e => x.vol e-x.net e)
    (Sum.elim (fun e => x.vol e+x.net e)
    (fun X => if EvenQ ((G.cut X).card:ℚ) then 0 else
      (∑ e ∈ G.cut X, (x.vol e-1))-1)))

def blendPlan (x y : Plan E) (τ : ℚ) : Plan E :=
  ⟨fun e => x.net e+τ*(y.net e-x.net e),fun e => x.vol e+τ*(y.vol e-x.vol e)⟩

theorem zero_start : Relaxed G (⟨fun _ => 0, fun _ => 2⟩ : Plan E) := by
  refine ⟨fun X => by simp,fun e => by norm_num,?_⟩
  intro X h
  have hn : 0 < (G.cut X).card := by
    by_contra! he
    have he' : (G.cut X).card = 0 := Nat.eq_zero_of_le_zero he
    apply h; simpa [he'] using EvenQ.zero
  have hc : (1:ℚ) ≤ (G.cut X).card := by exact_mod_cast (show 1 ≤ (G.cut X).card from hn)
  simp only [show (2:ℚ)-1 = 1 by norm_num,Finset.sum_const,nsmul_eq_mul,mul_one]; exact hc

theorem charge_nonneg (w : Price) {x r : ℚ} (h : |x| ≤ r) : 0 ≤ charge w x r := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have ha := mul_nonneg w.ha (show 0 ≤ r+x by linarith)
  have hb := mul_nonneg w.hb (show 0 ≤ r-x by linarith)
  unfold charge Price.c
  linarith only [ha,hb]


theorem rows_correct (x : Plan E) :
    Good (fun z => Balanced G z.net) (margin G) x ↔ Relaxed G x := by
  classical
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun e => ?_,?_⟩
    · have hi : 0 ≤ x.vol e - 1 := h (.inl e)
      have hj : 0 ≤ x.vol e - x.net e := h (.inr (.inl e))
      have hk : 0 ≤ x.vol e + x.net e := h (.inr (.inr (.inl e)))
      rw [abs_le]; exact ⟨by linarith,by linarith,by linarith⟩
    · intro X ho
      have hh := h (.inr (.inr (.inr X)))
      simpa [margin,ho] using hh
  · intro h
    refine ⟨h.1,?_⟩
    rintro (e|e|e|X)
    · exact sub_nonneg.mpr (h.2.1 e).1
    · exact sub_nonneg.mpr (abs_le.mp (h.2.1 e).2).2
    · change 0 ≤ x.vol e + x.net e
      linarith [(abs_le.mp (h.2.1 e).2).1]
    · by_cases h' : EvenQ ((G.cut X).card:ℚ)
      · simp [margin,h']
      · simpa [margin,h'] using h.2.2 X h'

theorem linear_lp : LinearData (fun z => Balanced G z.net) (margin G)
    (Plan.cost p) blendPlan := by
  classical
  constructor
  · intro x y τ bx by' X
    change divergence G (fun e => x.net e + τ*(y.net e - x.net e)) X = 0
    rw [div_add, div_smul, div_sub, show divergence G x.net X = 0 from bx X,
        show divergence G y.net X = 0 from by' X]
    ring
  · intro x y τ i
    rcases i with e|e|e|X
    · simp [margin,blendPlan]; ring
    · simp [margin,blendPlan]; ring
    · simp [margin,blendPlan]; ring
    · by_cases ho : EvenQ ((G.cut X).card:ℚ)
      · simp [margin,ho]
      · simp only [margin, Sum.elim_inr,if_neg ho,blendPlan,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum]
        ring
  · intro x y τ
    unfold Plan.cost
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold charge blendPlan; simp only; ring
  · intro x hx
    exact Finset.sum_nonneg fun e _ => charge_nonneg _ (((rows_correct G x).mp hx).2.1 e).2

variable [Fintype V] [DecidableEq V]

theorem lp_attained : ∃ v, Relaxed G v ∧ ∀ u, Relaxed G u → v.cost p ≤ u.cost p := by
  obtain ⟨v,hv,ho⟩ := attained (linear_lp G p) ((rows_correct G _).mpr (zero_start G))
  exact ⟨v,(rows_correct G v).mp hv,fun u hu => ho u ((rows_correct G u).mpr hu)⟩

end WPP
