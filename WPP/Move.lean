import WPP.Circuit
namespace WPP

def Cell (x y : ℚ) : Prop := ∀ k : ℤ, (x ≤ k → y ≤ k) ∧ ((k:ℚ) ≤ x → (k:ℚ) ≤ y)

theorem Cell.refl (x : ℚ) : Cell x x := fun _ => ⟨id,id⟩

theorem Cell.trans {x y z : ℚ} (h : Cell x y) (k : Cell y z) : Cell x z :=
  fun i => ⟨(k i).1 ∘ (h i).1,(k i).2 ∘ (h i).2⟩

theorem Cell.fixed {x y : ℚ} (h : Cell x y) (w : Whole x) : y = x := by
  obtain ⟨j,rfl⟩ := w
  exact le_antisymm ((h j).1 le_rfl) ((h j).2 le_rfl)

theorem Cell.dist {x y : ℚ} (h : Cell x y) : |x-y| < 1 := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  have h' := (h ⌊x⌋).2 hl
  have h'' := (h (⌊x⌋+1)).1 (by push_cast; linarith)
  push_cast at h''
  by_cases hw : Whole x
  · rw [h.fixed hw]; norm_num
  · have hn : (⌊x⌋:ℚ) ≠ x := fun e => hw ⟨_,e.symm⟩
    rw [abs_lt]; constructor <;> linarith [lt_of_le_of_ne hl hn]

theorem Cell.of_bounds {x y : ℚ} (h : ¬Whole x) (lo : (⌊x⌋:ℚ) ≤ y)
    (hi : y ≤ (⌊x⌋:ℚ)+1) : Cell x y := by
  intro k; constructor
  · intro hx
    have hk : ⌊x⌋ < k := by
      have h' := lt_of_le_of_ne (Int.floor_le x) (show (⌊x⌋:ℚ) ≠ x from fun eq => h ⟨_,eq.symm⟩)
      exact_mod_cast (h'.trans_le hx)
    exact hi.trans (by exact_mod_cast (show ⌊x⌋+1 ≤ k by omega))
  · intro hx
    have hk : k ≤ ⌊x⌋ := Int.le_floor.mpr hx
    exact (Int.cast_le.mpr hk).trans lo

def target (x z : ℚ) := if 0 < z then (⌊x⌋:ℚ)+1 else (⌊x⌋:ℚ)
def step (x z : ℚ) : ℚ := (target x z - x)/z

theorem step_pos {x z : ℚ} (h : ¬Whole x) (hz : z ≠ 0) : 0 < step x z := by
  unfold step target
  split
  next hp => exact div_pos (sub_pos.mpr (Int.lt_floor_add_one x)) hp
  next hn =>
    have hl := lt_of_le_of_ne (Int.floor_le x) (show (⌊x⌋:ℚ) ≠ x from fun e => h ⟨_,e.symm⟩)
    exact div_pos_of_neg_of_neg (sub_neg.mpr hl) (lt_of_le_of_ne (le_of_not_gt hn) hz)

theorem at_step {x z : ℚ} (hz : z ≠ 0) : Whole (x+step x z*z) := by
  unfold step
  rw [div_mul_cancel₀ _ hz,add_sub_cancel]
  unfold target; split
  · exact ⟨⌊x⌋+1,by push_cast; rfl⟩
  · exact ⟨⌊x⌋,rfl⟩

theorem until_step {x z τ : ℚ} (h : ¬Whole x) (hz : z ≠ 0)
    (ht : 0 < τ) (hs : τ ≤ step x z) : Cell x (x+τ*z) := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  unfold step target at hs
  split at hs
  next hp =>
    have hh := (le_div_iff₀ hp).mp hs
    exact Cell.of_bounds h (by linarith [mul_pos ht hp]) (by linarith)
  next hn =>
    have hm : z < 0 := lt_of_le_of_ne (le_of_not_gt hn) hz
    have hh := (le_div_iff_of_neg hm).mp hs
    exact Cell.of_bounds h (by linarith) (by linarith [mul_neg_of_pos_of_neg ht hm])

variable {E V : Type} [Fintype E] (G : Graph V E)
noncomputable def frac (x : E → ℚ) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => ¬Whole (x e))

@[simp] theorem mem_frac {x : E → ℚ} {e : E} : e ∈ frac x ↔ ¬Whole (x e) := by
  classical
  simp [frac]

theorem advance {x z : E → ℚ} (h : ∃ i, z i ≠ 0)
    (lock : ∀ e, Whole (x e) → z e = 0) (b : Balanced G z) :
    ∃ τ : ℚ, 0 < τ ∧ ∃ y : E → ℚ, (∀ e, y e = x e + τ*z e) ∧
      (∀ e, Cell (x e) (y e)) ∧ (∀ X, divergence G y X = divergence G x X) ∧
      (frac y).card < (frac x).card := by
  classical
  let A := Finset.univ.filter fun e => z e ≠ 0
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image A (fun e => step (x e) (z e))
    ⟨i,by simp [A,hi]⟩
  have hn := (Finset.mem_filter.mp hj).2
  have hf : ¬Whole (x j) := fun he => hn (lock j he)
  let τ := step (x j) (z j)
  have ht : 0 < τ := step_pos hf hn
  let y := fun e => x e+τ*z e
  have cell (e) : Cell (x e) (y e) := by
    by_cases he : z e = 0
    · simpa [y,he] using Cell.refl (x e)
    · exact until_step (fun hw => he (lock e hw)) he ht (hm e (by simp [A,he]))
  refine ⟨τ,ht,y,fun _ => rfl,cell,?_,?_⟩
  · intro X
    unfold y
    rw [div_add,div_smul,show divergence G z X = 0 from b X]; ring
  · apply Finset.card_lt_card
    constructor
    · intro e he
      rw [mem_frac] at *
      intro hw
      exact he ((cell e).fixed hw ▸ hw)
    · intro hh
      have hj' := hh (mem_frac.mpr hf)
      exact mem_frac.mp hj' (at_step hn)

theorem integer_vertex (x : E → ℚ) (dx : ∀ X, Whole (divergence G x X)) :
    ∃ g : E → ℚ, (∀ e, Whole (g e)) ∧ (∀ e, Cell (x e) (g e)) ∧
      ∀ X, divergence G g X = divergence G x X := by
  by_cases h : ∀ e, Whole (x e)
  · exact ⟨x,h,fun _ => Cell.refl _,fun _ => rfl⟩
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨z,hz,hl,hb⟩ := direction G dx hi
  obtain ⟨_,_,y,_,hc,hd,hlt⟩ := advance G ⟨i,hz⟩ hl hb
  obtain ⟨g,hw,hg,hg'⟩ := integer_vertex y (fun X => by rw [hd]; exact dx X)
  exact ⟨g,hw,fun e => (hc e).trans (hg e),fun X => (hg' X).trans (hd X)⟩
termination_by (frac x).card

end WPP
