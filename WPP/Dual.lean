import WPP.Recovery

/-! A finitely supported lower bound on the odd-cut LP. Allows an external LP
solver to justify optimality using primal and dual data instead of an oracle. -/
namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E) (p : E → Price)

structure Dual (V E : Type) where
  n : ℕ
  X : Fin n → V → Bool
  mult : Fin n → ℚ
  price : Fin n → ℚ
  edge : E → ℚ

namespace Dual
variable (D : Dual V E)

def load (e : E) := ∑ i, if D.X i (G.src e) ≠ D.X i (G.dst e) then D.price i else 0
def pot (e : E) := ∑ i, if D.X i (G.src e) ≠ D.X i (G.dst e) then
    D.mult i * G.dir (D.X i) e else 0

def objective := (∑ e, D.edge e) + ∑ i, D.price i

structure Feasible : Prop where
  pos : ∀ i, 0 ≤ D.price i
  odd : ∀ i, D.price i ≠ 0 → ¬EvenQ ((G.cut (D.X i)).card:ℚ)
  capacity : ∀ e, D.load G e ≤ D.edge e
  forward : ∀ e, D.edge e + D.pot G e ≤ (p e).a
  backward : ∀ e, D.edge e - D.pot G e ≤ (p e).b

theorem zero_pot {x : E → ℚ} (b : Balanced G x) :
    ∑ e, D.pot G e*x e = 0 := by
  unfold pot
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp only [ite_mul,zero_mul,mul_assoc,← Finset.sum_filter,← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (b (D.X i))

theorem pay {t : E → ℚ} (a : D.Feasible G p) (h : OddCuts G t) :
    (∑ i, D.price i) ≤ ∑ e, D.load G e*t e := by
  unfold load
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simp only [ite_mul,zero_mul,← Finset.sum_filter,← Finset.mul_sum]
  by_cases hi : D.price i = 0
  · simp [hi]
  · exact le_mul_of_one_le_right (a.pos i) (h _ (a.odd i hi))

theorem edge_bound (a : D.Feasible G p) (e : E) (x r : ℚ) (hr : |x| ≤ r) :
    D.edge e*r + D.pot G e*x ≤ charge (p e) x r := by
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have hf := mul_le_mul_of_nonneg_right (a.forward e) (show 0 ≤ r+x by linarith)
  have hb := mul_le_mul_of_nonneg_right (a.backward e) (show 0 ≤ r-x by linarith)
  unfold charge Price.c
  linarith only [hf,hb]

theorem weak (a : D.Feasible G p) {v : Plan E} (hv : Relaxed G v) :
    D.objective ≤ v.cost p := by
  have h := (D.pay G p a hv.2.2).trans (Finset.sum_le_sum (fun e _ =>
    mul_le_mul_of_nonneg_right (a.capacity e) (sub_nonneg.mpr (hv.2.1 e).1)))
  have h' := Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => D.edge_bound G p a e _ _ (hv.2.1 e).2)
  rw [Finset.sum_add_distrib,D.zero_pot G hv.1] at h'
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at h
  unfold objective Plan.cost
  linarith only [h,h']

end Dual
end WPP
