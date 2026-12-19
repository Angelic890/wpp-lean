import WPP.Result
/-! An optimal point determined by tight rows. No rank or real compactness
assumptions are needed. -/
namespace WPP.Grid
variable {A I : Type} [Fintype I] {ok : A → Prop} {r : A → I → ℚ}
  {c : A → ℚ} {b : A → A → ℚ → A}

def Optimal (ok : A → Prop) (r : A → I → ℚ) (c : A → ℚ) (x : A) :=
  Good ok r x ∧ ∀ y, Good ok r y → c x ≤ c y

theorem full (d : LinearData ok r c b) {x} (hx : Good ok r x) :
    ∃ z, Optimal ok r c z ∧ ∀ y, Optimal ok r c y → ¬fixedRows r z ⊂ fixedRows r y := by
  classical
  obtain ⟨z,hz,ho⟩ := attained d hx
  let P := fun S => ∃ w, Optimal ok r c w ∧ fixedRows r w = S
  obtain ⟨S,hs,hm⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨fixedRows r z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,⟨hz,ho⟩,rfl⟩⟩
  obtain ⟨w,hw,rfl⟩ := (Finset.mem_filter.mp hs).2
  exact ⟨w,hw,fun y hy hs' => (Finset.card_lt_card hs').not_ge
    (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,rfl⟩))⟩

theorem rigid (d : LinearData ok r c b) {x} (hx : Optimal ok r c x)
    (maximal : ∀ z, Optimal ok r c z → ¬fixedRows r x ⊂ fixedRows r z) {y}
    (hy : ok y) (fix : ∀ i, r x i = 0 → r y i = 0) : ∀ i, r y i = r x i := by
  classical
  have ray (z : A) (hz : ok z) (hf : ∀ i, r x i = 0 → r z i = 0)
      (hc : c z ≤ c x) : c x ≤ c z ∧ ∀ i, r x i ≤ r z i := by
    by_cases hh : ∀ i, r x i ≤ r z i
    · exact ⟨hx.2 z ⟨hz,fun i => (hx.1.2 i).trans (hh i)⟩,hh⟩
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    let R := Finset.univ.filter (fun i => r z i < r x i)
    let ratio := fun i => r x i / (r x i-r z i)
    obtain ⟨j,hj,hm⟩ := Finset.exists_min_image R ratio ⟨i,by simp [R,hi]⟩
    have hj' := (Finset.mem_filter.mp hj).2
    have hp : 0 < r x j := lt_of_le_of_ne (hx.1.2 j) (fun h => hj'.ne ((hf _ h.symm).trans h))
    let t := ratio j
    have ht : 0 < t := div_pos hp (sub_pos.mpr hj')
    have hu : Good ok r (b x z t) := by
      refine ⟨d.closed x z t hx.1.1 hz,fun a => ?_⟩
      rw [d.rows]
      rcases lt_or_ge (r z a) (r x a) with h|h
      · have he : t ≤ r x a/(r x a-r z a) := hm a (by simp [R,h])
        linarith [(le_div_iff₀ (sub_pos.mpr h)).mp he]
      · exact add_nonneg (hx.1.2 a) (mul_nonneg ht.le (sub_nonneg.mpr h))
    have ho : Optimal ok r c (b x z t) := by
      refine ⟨hu,fun u h => le_trans ?_ (hx.2 u h)⟩
      rw [d.value]; linarith [mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hc)]
    exfalso
    apply maximal _ ho
    constructor
    · intro a ha
      have eq := (Finset.mem_filter.mp ha).2
      simp [fixedRows,d.rows,eq,hf a eq]
    · intro h
      have he : t * (r x j-r z j) = r x j := div_mul_cancel₀ _ (sub_pos.mpr hj').ne'
      have hjx : j ∈ fixedRows r (b x z t) := by
        simp only [fixedRows,Finset.mem_filter,Finset.mem_univ,true_and,d.rows]
        linarith
      exact hp.ne' (Finset.mem_filter.mp (h hjx)).2
  have h1 := ray y hy fix
  have h2 := ray (b x y (-1)) (d.closed _ _ _ hx.1.1 hy)
    (fun i hi => by simp [d.rows,hi,fix i hi])
  have he : c y = c x := by
    rcases le_total (c y) (c x) with h|h
    · exact le_antisymm h (h1 h).1
    · have hh := (h2 (by rw [d.value]; linarith)).1
      rw [d.value] at hh; linarith
  intro i
  have hi := (h2 (by rw [d.value,he]; simp)).2 i
  rw [d.rows] at hi
  exact le_antisymm (by linarith) ((h1 he.le).2 i)
end WPP.Grid
