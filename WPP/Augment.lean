import WPP.Box
namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E)

/-- Edmonds--Johnson in the form needed for a weighted join. -/
def JoinProperty : Prop := ∀ t w : E → ℚ, OddCuts G t → (∀ e, 0 ≤ t e) → (∀ e, 0 ≤ w e) →
    ∃ j, Join G (fun _ => 1) j ∧ (∑ e, w e*j e) ≤ ∑ e, w e*t e

theorem join_even {j : E → ℚ} (h : Join G (fun _ => 1) j) : EvenGraph G (fun e => 1+j e) := by
  intro X
  have h₁ := h.2 X
  have h₂ := even_sum (G.cut X) (fun e => 2*j e) (by
    intro i _
    rcases h.1 i with he|he
    · exact ⟨0,by simp [he]⟩
    · exact ⟨1,by simp [he]⟩)
  have he := h₁.add h₂
  rw [← Finset.sum_add_distrib] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro e _; ring

theorem aug_cell {r x y : ℚ} (hr : Whole r) (hr₁ : 1 ≤ r) (hx : 0 ≤ x)
    (h : Near ((x-r)/2) y) :
    max r |r+2*y| = if x ≤ r then r else r+2*y := by
  obtain ⟨k,hk⟩ := hr
  have hi := seg h 0
  have hl := seg h (-k)
  norm_num at hi hl
  have hb := hl.2 (by linarith)
  split
  next hxr =>
    have hu := hi.1 (by linarith)
    exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  next hxr =>
    have hu := hi.2 (by linarith)
    rw [abs_of_pos (by linarith),max_eq_right (by linarith)]

theorem aug_expected {I : Type} [Fintype I] (p : Price) (P : Law I)
    {r x : ℚ} (hr : Whole r) (hr₁ : 1 ≤ r) (hx : 0 ≤ x) (y : I → ℚ)
    (m : P.ev y = (x-r)/2) (d : ∀ i, Near ((x-r)/2) (y i)) :
    P.ev (fun i => charge p (r+2*y i) (max r |r+2*y i|)) = charge p x (max r x) := by
  simp only [fun i => aug_cell hr hr₁ hx (d i)]
  have hm : P.ev (fun i => r+2*y i) = x := by
    rw [Law.add,Law.const,Law.scale,m]; ring
  unfold charge
  rw [Law.add,Law.scale, Law.scale, Law.sub,hm]
  by_cases h : x ≤ r
  · simp [h]
  · simp [h,hm,max_eq_right (le_of_not_ge h)]

/-- It suffices to round the doubled LP flow in a shifted box. No optimization
over all augmented solutions is required for this variant. -/
theorem double_round (tu : BoxProperty G) (p : E → Price) {r x : E → ℚ}
    (hr : ∀ e, Whole (r e)) (hr₁ : ∀ e, 1 ≤ r e) (ev : EvenGraph G r)
    (bx : Balanced G x) (hx : ∀ e, 0 ≤ x e) :
    ∃ w : Plan E, Valid G w ∧ (∀ e, r e ≤ w.vol e) ∧
       w.cost p ≤ ∑ e, charge (p e) (x e) (max (r e) (x e)) := by
  obtain ⟨b⟩ := tu _ (shift_div G bx hr ev)
  obtain ⟨i,h⟩ := b.law.choose_le (fun i => (augment r (back r (b.pt i))).cost p)
  have he (e) : EvenQ (back r (b.pt i) e-r e) := by
    obtain ⟨k,hk⟩ := (b.near i e).1
    exact ⟨k,by unfold back; rw [hk]; ring⟩
  refine ⟨_,aug_valid G (back_balance G bx b i) hr hr₁ he,fun e => le_max_left _ _,h.trans_eq ?_⟩
  unfold Plan.cost
  rw [Law.sum]
  exact Finset.sum_congr rfl fun e _ =>
    aug_expected (p e) b.law (hr e) (hr₁ e) (hx e)
      (fun i => b.pt i e) (b.mean e) (fun i => b.near i e)

theorem second (tu : BoxProperty G) (ej : JoinProperty G) (p : E → Price)
    {f t : E → ℚ} (a : IsLP G f t) :
    ∃ w : Plan E, Valid G w ∧ w.cost p ≤ ∑ e, B₂ (p e) (f e) (t e) := by
  let l := fun e => ell (p e) (f e)
  obtain ⟨j,hj,hcost⟩ := ej t l a.2.2 (fun e => (a.2.1 e).excess)
    (fun e => (join_weight (p e) (a.2.1 e)).1)
  have bw : Balanced G (fun e => 2*f e) := by
    intro X
    simp only [mul_left_comm (G.dir X _) 2,← Finset.mul_sum,a.1 X,mul_zero]
  have wh (e) : Whole (1+j e) := by
    rcases hj.1 e with he|he
    · exact ⟨1,by norm_num [he]⟩
    · exact ⟨2,by norm_num [he]⟩
  have lo (e) : 1 ≤ 1+j e := by rcases hj.1 e with he|he <;> norm_num [he]
  obtain ⟨w,hw,_,hc⟩ := double_round G tu p wh lo (join_even G hj) bw
    (fun e => mul_nonneg (by norm_num) (a.2.1 e).flow)
  have hh := hcost.trans (Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => (join_weight (p e) (a.2.1 e)).2))
  refine ⟨w,hw,hc.trans ?_⟩
  apply le_trans (Finset.sum_le_sum (fun e _ => second_edge (f := f e) (p e) (hj.1 e)))
  unfold B₂
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun e => 2*((p e).a * f e) +
      (p e).c*u (f e)^2) (g := fun e => (p e).c*q (f e) (t e))]
  exact add_le_add le_rfl hh

end WPP
