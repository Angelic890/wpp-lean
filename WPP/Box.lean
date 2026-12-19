import WPP.Plans

namespace WPP
variable {I : Type} [Fintype I]

theorem Law.choose_le (P : Law I) (x : I → ℚ) : ∃ i, x i ≤ P.ev x := by
  classical
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    have hh := P.total
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hh
    norm_num at hh
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image _ x hn
  exact ⟨i,P.lower (fun j => hi j (Finset.mem_univ _))⟩

theorem Law.pick (P : Law I) (x : I → ℚ) : ∃ i, ∀ j, x i ≤ x j := by
  obtain ⟨i,_⟩ := P.choose_le x
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ x ⟨i,Finset.mem_univ i⟩
  exact ⟨j,fun k => hj k (Finset.mem_univ k)⟩

variable {V E : Type} [Fintype E] (G : Graph V E)

def divergence (x : E → ℚ) (X : V → Bool) : ℚ :=
  ∑ e ∈ G.cut X, G.dir X e*x e

/-- The standard integral bounded-flow decomposition, with an explicit support.
The demand vector is fixed and may be nonzero. -/
structure Blend (x : E → ℚ) where
  n : ℕ
  small : n ≤ Fintype.card E + 1
  law : Law (Fin n)
  pt : Fin n → E → ℚ
  mean : ∀ e, law.ev (fun i => pt i e) = x e
  near : ∀ i e, Near (x e) (pt i e)
  div : ∀ i X, divergence G (pt i) X = divergence G x X

def BoxProperty : Prop :=
  ∀ x : E → ℚ, (∀ X, Whole (divergence G x X)) → Nonempty (Blend G x)

theorem box_circulation (tu : BoxProperty G) {x : E → ℚ} (h : Balanced G x) :
    Nonempty (Blend G x) := tu x fun X => ⟨0, by simpa [divergence] using h X⟩

theorem pt_balanced {x : E → ℚ} (b : Blend G x) (h : Balanced G x) (i : Fin b.n) :
    Balanced G (b.pt i) := fun X => (b.div i X).trans (h X)

/-- A piece of the interpolation is selected by the input, not the rounded endpoint. -/
def line (x y : ℚ) : ℚ :=
  if x ≤ -1 then -2*y else if x ≤ 0 then 2 else if x ≤ 1 then 2-2*y else 0

theorem psi_line (x : ℚ) : ψ x = line x x := by
  unfold ψ line
  split
  · rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  split
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  split
  · rw [abs_of_pos (by linarith), max_eq_left (by linarith)]; ring
  · rw [abs_of_pos (by linarith), max_eq_right (by linarith)]; ring

theorem seg {x y : ℚ} (h : Near x y) (k : ℤ) :
    (x ≤ k → y ≤ k) ∧ ((k:ℚ) ≤ x → (k:ℚ) ≤ y) := by
  obtain ⟨⟨j,rfl⟩,hj⟩ := h
  obtain ⟨hl,hu⟩ := abs_lt.mp hj
  constructor
  · intro hx
    have hk : j < k+1 := by exact_mod_cast (show (j:ℚ) < k+1 by linarith)
    exact_mod_cast (show j ≤ k by omega)
  · intro hx
    have hk : k < j+1 := by exact_mod_cast (show (k:ℚ) < j+1 by linarith)
    exact_mod_cast (show k ≤ j by omega)

theorem near_line {x y : ℚ} (h : Near x y) : ψ y = line x y := by
  have ha := seg h (-1)
  have hb := seg h 0
  have hc := seg h 1
  norm_num at ha hb hc
  unfold ψ line
  split
  next hi =>
    have := ha.1 hi
    rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  next hi =>
    have := ha.2 (by linarith)
    split
    next hj =>
      have := hb.1 hj
      rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    next hj =>
      have := hb.2 (by linarith)
      split
      next hk =>
        have := hc.1 hk
        rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
      next hk =>
        have := hc.2 (by linarith)
        rw [abs_of_pos (by linarith), max_eq_right (by linarith)]; ring

theorem interpolate (p : Price) (P : Law I) {x : ℚ} (y : I → ℚ) (m : P.ev y = x)
    (d : ∀ i, Near x (y i)) : P.ev (fun i => φ p (y i)) = φ p x := by
  simp only [φ, Law.add, Law.scale, m, fun i => near_line (d i)]
  rw [psi_line x]
  unfold line
  split_ifs <;> simp only [Law.scale,Law.sub, Law.const, m]

theorem round_down (tu : BoxProperty G) (p : E → Price) (x : E → ℚ) (h : Balanced G x) :
    ∃ g, Balanced G g ∧ (∀ e, Near (x e) (g e)) ∧
      Plan.cost p (direct g) ≤ ∑ e, φ (p e) (x e) := by
  obtain ⟨b⟩ := box_circulation G tu h
  obtain ⟨i,hi⟩ := b.law.choose_le (fun j => ∑ e, φ (p e) (b.pt j e))
  refine ⟨b.pt i,pt_balanced G b h i,b.near i,hi.trans_eq ?_⟩
  rw [Law.sum]
  exact Finset.sum_congr rfl fun e _ =>
    interpolate _ _ (fun j => b.pt j e) (b.mean e) (fun j => b.near j e)

def shift (x r : E → ℚ) (e : E) := (x e-r e)/2
def back (r y : E → ℚ) (e : E) := r e+2*y e

theorem shift_div {x r : E → ℚ} (h : Balanced G x) (hr : ∀ e, Whole (r e))
    (ev : EvenGraph G r) (X : V → Bool) : Whole (divergence G (shift x r) X) := by
  have hh := even_sum (G.cut X) (fun e => r e-G.dir X e*r e) (by
    intro e _
    obtain ⟨k,hk⟩ := hr e
    simp only [Graph.dir]
    split
    · exact ⟨0,by simp⟩
    · exact ⟨k,by rw [hk]; ring⟩)
  rw [Finset.sum_sub_distrib] at hh
  have hh' := (ev X).sub hh
  rw [sub_sub_cancel] at hh'
  obtain ⟨k,hk⟩ := hh'
  refine ⟨-k,?_⟩
  simp only [divergence,shift, ← mul_div_assoc,mul_sub,← Finset.sum_div,
    Finset.sum_sub_distrib,h X,hk]
  push_cast; ring

theorem back_balance {x r : E → ℚ} (h : Balanced G x) (b : Blend G (shift x r))
    (i : Fin b.n) : Balanced G (back r (b.pt i)) := by
  intro X
  have hd := b.div i X
  simp only [divergence,shift, ← mul_div_assoc,mul_sub,← Finset.sum_div,
    Finset.sum_sub_distrib,h X] at hd
  simp only [back,mul_add, mul_left_comm (G.dir X _) 2, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linarith

theorem orient (tu : BoxProperty G) {r : E → ℚ} (bit : ∀ e, Bit (r e)) (ev : EvenGraph G r) :
    ∃ z, Oriented G r z := by
  have h : Balanced G (fun _ => 0) := by intro X; simp
  have hr : ∀ e, Whole (r e) := by
    intro e; rcases bit e with he|he
    · exact ⟨0,by simp [he]⟩
    · exact ⟨1,by simp [he]⟩
  obtain ⟨b⟩ := tu _ (shift_div G h hr ev)
  obtain ⟨i,_⟩ := b.law.choose_le (fun _ => 0)
  refine ⟨back r (b.pt i),back_balance G h b i,?_⟩
  intro e
  obtain ⟨⟨k,hk⟩,hd⟩ := b.near i e
  unfold shift at hd
  rw [hk] at hd
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  have hi : k < (1:ℤ) := by
    rcases bit e with he|he <;> exact_mod_cast (show (k:ℚ) < 1 by linarith)
  unfold back; rw [hk]
  rcases bit e with he|he
  · have lo : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℚ) < k by linarith)
    rw [show k = 0 by omega, he]; norm_num
  · have lo : (-2:ℤ) < k := by exact_mod_cast (show (-2:ℚ) < k by linarith)
    rcases (show k = 0 ∨ k = -1 by omega) with h'|h' <;> rw [h',he] <;> norm_num

end WPP
