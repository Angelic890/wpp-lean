import WPP.JoinTheorem

/-! A forest is recognized by cuts isolating its individual edges. -/
namespace WPP.DS
variable {E V : Type} [Fintype E] (G : Graph V E)

def Forest (F : Finset E) := ∀ e ∈ F, ∃ X, e ∈ G.cut X ∧
  ∀ i ∈ F, i ∈ G.cut X → i=e

theorem cross (X : V → Bool) (i : E) :
    i ∈ G.cut X ↔ X (G.src i) ≠ X (G.dst i) := by simp [Graph.cut]

theorem xor_cut (X Y : V → Bool) (i : E) :
    i ∈ G.cut (fun v => X v ^^ Y v) ↔
      (i ∈ G.cut X ∧ i ∉ G.cut Y) ∨ (i ∉ G.cut X ∧ i ∈ G.cut Y) := by
  simp only [cross]
  cases X (G.src i) <;> cases X (G.dst i) <;>
    cases Y (G.src i) <;> cases Y (G.dst i) <;> decide

theorem forest_sub {F H : Finset E} (h : Forest G F) (s : H ⊆ F) : Forest G H := by
  intro e he
  obtain ⟨X,hX,hY⟩ := h _ (s he)
  exact ⟨X,hX,fun i hi => hY i (s hi)⟩

variable [DecidableEq E]
theorem add_forest {F : Finset E} (h : Forest G F) {e : E} {X : V → Bool}
    (he : e ∈ G.cut X) (avoid : ∀ j ∈ F, j ∉ G.cut X) : Forest G (insert e F) := by
  intro i hi
  rcases Finset.mem_insert.mp hi with heq|hi
  · subst i
    refine ⟨X,he,fun j hj h' => ?_⟩
    exact (Finset.mem_insert.mp hj).elim id (fun hh => (avoid j hh h').elim)
  obtain ⟨Y,hY,only⟩ := h i hi
  by_cases hy : e ∈ G.cut Y
  · refine ⟨fun v => X v ^^ Y v, (xor_cut G X Y i).mpr (.inr ⟨avoid _ hi,hY⟩),?_⟩
    intro j hj hj'
    have hh := (xor_cut G X Y j).mp hj'
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (hh.elim (fun z => z.2 hy) (fun z => z.1 he)).elim
    · exact only _ hj ((hh.resolve_left (fun z => avoid _ hj z.1)).2)
  · refine ⟨Y,hY,?_⟩
    intro j hj hj'
    exact only _ ((Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction)) hj'

omit [DecidableEq E] in
theorem forest_bound (F : Finset E) (A : Finset V) (h : Forest G F) (hn : A.Nonempty)
    (live : ∀ e ∈ F, G.src e ∈ A ∧ G.dst e ∈ A) : F.card < A.card := by
  classical
  by_cases hf : F.Nonempty
  · obtain ⟨i,hi⟩ := hf
    obtain ⟨X,hx,ho⟩ := h i hi
    let L := A.filter fun v => X v = true
    let R := A.filter fun v => X v ≠ true
    have hl : L.Nonempty ∧ R.Nonempty := by
      have he := (cross G X i).mp hx
      obtain ⟨hs,hd⟩ := live i hi
      cases h₁ : X (G.src i) <;> cases h₂ : X (G.dst i) <;> simp [h₁,h₂] at he
      · exact ⟨⟨_,Finset.mem_filter.mpr ⟨hd,h₂⟩⟩,⟨_,Finset.mem_filter.mpr ⟨hs,by simp [h₁]⟩⟩⟩
      · exact ⟨⟨_,Finset.mem_filter.mpr ⟨hs,h₁⟩⟩,⟨_,Finset.mem_filter.mpr ⟨hd,by simp [h₂]⟩⟩⟩
    let B := (F.erase i).filter fun e => X (G.src e) = true
    let C := (F.erase i).filter fun e => X (G.src e) ≠ true
    have same (e) (he : e ∈ F.erase i) : X (G.src e) = X (G.dst e) := by
      by_contra hn
      exact Finset.ne_of_mem_erase he (ho e (Finset.mem_of_mem_erase he) ((cross G X e).mpr hn))
    have sb : B ⊆ F := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have sc : C ⊆ F := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have bl (e) (he : e ∈ B) : G.src e ∈ L ∧ G.dst e ∈ L := by
      obtain ⟨hs,hd⟩ := live _ (sb he)
      obtain ⟨k,hh⟩ := Finset.mem_filter.mp he
      exact ⟨Finset.mem_filter.mpr ⟨hs,hh⟩,Finset.mem_filter.mpr ⟨hd,(same e k).symm.trans hh⟩⟩
    have cr (e) (he : e ∈ C) : G.src e ∈ R ∧ G.dst e ∈ R := by
      obtain ⟨hs,hd⟩ := live _ (sc he)
      obtain ⟨k,hh⟩ := Finset.mem_filter.mp he
      exact ⟨Finset.mem_filter.mpr ⟨hs,hh⟩,Finset.mem_filter.mpr ⟨hd,fun z => hh ((same e k).trans z)⟩⟩
    have ha : L.card + R.card = A.card := Finset.card_filter_add_card_filter_not _
    have hbc : B.card + C.card = (F.erase i).card := Finset.card_filter_add_card_filter_not _
    have h₁ := Finset.card_pos.mpr hl.1
    have h₂ := Finset.card_pos.mpr hl.2
    have hl' := forest_bound B L (forest_sub G h sb) hl.1 bl
    have hr' := forest_bound C R (forest_sub G h sc) hl.2 cr
    have hi' := Finset.card_erase_add_one hi
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hf,Finset.card_empty]; exact Finset.card_pos.mpr hn
termination_by A.card
decreasing_by all_goals (dsimp only [L,R] at ha h₁ h₂; omega)

/-- If a new edge is blocked, an exchange is possible on every cut it crosses. -/
theorem exchange {F : Finset E} (h : Forest G F) {e : E}
    (blocked : ¬ Forest G (insert e F)) (X : V → Bool) (he : e ∈ G.cut X) :
    ∃ i ∈ F, i ∈ G.cut X ∧ Forest G (insert e (F.erase i)) := by
  by_cases hn : (F ∩ G.cut X).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨hf,hc⟩ := Finset.mem_inter.mp hi
    obtain ⟨Y,hY,only⟩ := h i hf
    by_cases hy : e ∈ G.cut Y
    · exact ⟨i,hf,hc,add_forest G (forest_sub G h (Finset.erase_subset i F)) hy
        (fun j hj h' => Finset.ne_of_mem_erase hj (only j (Finset.mem_of_mem_erase hj) h'))⟩
    let Z := fun v => X v ^^ Y v
    have hz : e ∈ G.cut Z := (xor_cut G X Y _).mpr (.inl ⟨he,hy⟩)
    have hs : F ∩ G.cut Z ⊂ F ∩ G.cut X := by
      constructor
      · intro j hj
        obtain ⟨hv,hj'⟩ := Finset.mem_inter.mp hj
        rcases (xor_cut G X Y j).mp hj' with hx|hx
        · exact Finset.mem_inter.mpr ⟨hv,hx.1⟩
        · exact (hx.1 ((only j hv hx.2).symm ▸ hc)).elim
      · intro hk
        have hh := (xor_cut G X Y i).mp (Finset.mem_inter.mp (hk hi)).2
        simp [hc,hY] at hh
    have hd := Finset.card_lt_card hs
    obtain ⟨j,hj,hj',hb⟩ := exchange h blocked Z hz
    exact ⟨j,hj,(Finset.mem_inter.mp (hs.1 (Finset.mem_inter.mpr ⟨hj,hj'⟩))).2,hb⟩
  · exact (blocked (add_forest G h he fun j hj hj' =>
      hn ⟨j,Finset.mem_inter.mpr ⟨hj,hj'⟩⟩)).elim
termination_by (F ∩ G.cut X).card

end WPP.DS
