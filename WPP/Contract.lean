import WPP.Color
/-! Contraction of a region spanned by all eleven color classes. -/
namespace WPP.DS
variable {E V : Type} [Fintype E] (G : Graph V E)

def Big := ∀ X, (G.cut X).card % 2 = 1 → 23 ≤ (G.cut X).card
def Paint (C : Color E) := Separate C ∧
  ∀ X, (G.cut X).card % 2 = 1 → ∀ i, ∃ e ∈ G.cut X, e ∈ C i

theorem representatives (U : Finset E) : ∃ r : V → V,
    (∀ e ∈ U, r (G.src e) = r (G.dst e)) ∧
    (∀ X, (∀ e ∈ U, e ∉ G.cut X) → X ∘ r = X) := by
  let R := fun u v : V => ∀ X, (∀ e ∈ U, e ∉ G.cut X) → X v = X u
  have h (u) : ∃ v, R u v := ⟨u,fun _ _ => rfl⟩
  refine ⟨fun u => Classical.choose (h u),?_,fun X hx =>
    funext fun u => Classical.choose_spec (h u) X hx⟩
  intro e he
  have heq : R (G.src e) = R (G.dst e) := by
    funext v
    have hh (X) (hs : ∀ a ∈ U, a ∉ G.cut X) : X (G.src e) = X (G.dst e) :=
      by_contra fun hn => hs e he ((cross G X e).mpr hn)
    exact propext ⟨fun h1 X hx => (h1 X hx).trans (hh X hx),
      fun h1 X hx => (h1 X hx).trans (hh X hx).symm⟩
  dsimp
  congr 1

variable [DecidableEq V]
theorem cut_live (X : V → Bool) : G.cut X ⊆ live G :=
  fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,cross_live G X e he⟩

theorem contract {B : Color E} (hb : Best G B) (hu : (possible G B).Nonempty)
    (hg : Big G) :
    ∃ H : Graph V E, Big H ∧ (live H).card < (live G).card ∧
      ∀ D, Paint H D → ∃ C, Paint G C := by
  classical
  let U := possible G B
  obtain ⟨r,hr,hr'⟩ := representatives G U
  let H : Graph V E := ⟨r ∘ G.src,r ∘ G.dst⟩
  have cuts (X) : H.cut X = G.cut (X ∘ r) := rfl
  refine ⟨H,fun X => by rw [cuts]; exact hg _,Finset.card_lt_card ?_,?_⟩
  · constructor
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
        (Finset.mem_filter.mp he).2 (congrArg r h)⟩
    · intro sub
      obtain ⟨e,he⟩ := hu
      exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mp he).1)).2 (hr e he)
  intro D hd
  refine ⟨fun i => (B i ∩ U) ∪ (D i \ U),?_,?_⟩
  · intro i j e hi hj
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] at hi hj
    rcases hi with h1|h1 <;> rcases hj with h2|h2
    · exact hb.1.1 i j e h1.1 h2.1
    · exact (h2.2 h1.2).elim
    · exact (h1.2 h2.2).elim
    · exact hd.1 i j e h1.1 h2.1
  intro X hx i
  by_cases hu' : ∃ e ∈ G.cut X, e ∈ U
  · obtain ⟨e,he,hf⟩ := protected_cut G hb X hu' i
    exact ⟨e,he,Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr hf))⟩
  · have ha (e) (he : e ∈ U) (hh : e ∈ G.cut X) := hu' ⟨e,hh,he⟩
    have eq : H.cut X = G.cut X := by rw [cuts,hr' X ha]
    obtain ⟨e,he,hf⟩ := hd.2 X (by rwa [eq]) i
    rw [eq] at he
    exact ⟨e,he,Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hf,fun hh => ha _ hh he⟩))⟩

variable [Fintype V]
def activeV := Finset.univ.filter fun v => (G.cut (J.single v)).Nonempty

theorem ends (e : E) (h : G.src e ≠ G.dst e) : G.src e ∈ activeV G ∧ G.dst e ∈ activeV G := by
  constructor <;> apply Finset.mem_filter.mpr <;>
    refine ⟨Finset.mem_univ _,e,?_⟩ <;> simp [cross,J.single,h,Ne.symm h]

theorem dense (hl : (live G).Nonempty)
    (hd : ∀ v ∈ activeV G, 22 ≤ (G.cut (J.single v)).card) :
    ∃ B, Best G B ∧ (possible G B).Nonempty := by
  classical
  have hn : (activeV G).Nonempty := by
    obtain ⟨e,he⟩ := hl
    exact ⟨_,(ends G e (Finset.mem_filter.mp he).2).1⟩
  have hh := J.degree_count G (live G) (activeV G)
  have hsum : (activeV G).card * 22 ≤ ∑ v ∈ activeV G, (J.star G (live G) v).card := by
    calc
      _ = ∑ _ ∈ activeV G, 22 := by simp
      _ ≤ _ := Finset.sum_le_sum fun v hv => by
        rw [J.star,Finset.inter_eq_right.mpr (cut_live G _)]
        exact hd _ hv
  obtain ⟨B,hb⟩ := best_exists G
  have hs : score B < 11 * (activeV G).card := by
    calc
      _ < ∑ _ : Fin 11, (activeV G).card := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        refine forest_bound G (B i) _ (hb.1.2 i) hn ?_
        intro e he
        obtain ⟨X,hx,_⟩ := hb.1.2 i e he
        exact ends G e (cross_live G X e hx)
      _ = _ := by simp
  refine ⟨B,hb,?_⟩
  by_contra hem
  have sub : live G ⊆ Finset.univ.biUnion B := by
    intro e he
    by_contra hk
    have hf : Free B e := fun i hi => hk (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)
    exact hem ⟨e,Finset.mem_filter.mpr ⟨he,B,.start,hf⟩⟩
  have hi : (live G).card ≤ score B :=
    (Finset.card_le_card sub).trans Finset.card_biUnion_le
  omega
end WPP.DS
