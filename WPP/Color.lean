import WPP.Forest
/-! Maximum systems of eleven disjoint forests. -/
namespace WPP.DS
variable {E V : Type} [Fintype E]
abbrev Color (E : Type) := Fin 11 → Finset E
def Separate (C : Color E) := ∀ i j e, e ∈ C i → e ∈ C j → i=j
def Free (C : Color E) (e : E) := ∀ i, e ∉ C i
def score (C : Color E) := ∑ i, (C i).card
variable (G : Graph V E)
def Good (C : Color E) := Separate C ∧ ∀ i, Forest G (C i)
def Best (C : Color E) := Good G C ∧ ∀ D, Good G D → score D ≤ score C
theorem best_exists : ∃ C, Best G C := by
  classical
  let O : Color E := fun _ => ∅
  have h : Good G O := by simp [Good,Separate,O,Forest]
  obtain ⟨C,hc,hm⟩ := Finset.exists_max_image (Finset.univ.filter (Good G)) score
    ⟨O,by simp [h]⟩
  exact ⟨C,(Finset.mem_filter.mp hc).2,fun D hd => hm D (by simp [hd])⟩

def upd (C : Color E) (i : Fin 11) (H : Finset E) : Color E :=
  fun j => if j=i then H else C j
omit [Fintype E] in
theorem score_up (C : Color E) (i : Fin 11) (H : Finset E) :
    score (upd C i H) + (C i).card = score C + H.card := by
  have h := Finset.sum_erase_add _ (fun j => (C j).card) (Finset.mem_univ i)
  have k := Finset.sum_erase_add _ (fun j => (upd C i H j).card) (Finset.mem_univ i)
  have eq : (∑ j ∈ Finset.univ.erase i, (upd C i H j).card) =
      ∑ j ∈ Finset.univ.erase i, (C j).card :=
    Finset.sum_congr rfl fun j hj => by simp [upd,Finset.ne_of_mem_erase hj]
  unfold score
  rw [← h,← k,eq]
  simp only [upd,if_true]
  omega

variable [DecidableEq E] {C : Color E}
theorem good_up {e : E} (hc : Good G C) (he : Free C e) (i : Fin 11)
    {H : Finset E} (sub : H ⊆ insert e (C i)) (h : Forest G H) : Good G (upd C i H) := by
  have old (j : Fin 11) (a) (ha : a ∈ upd C i H j) : (a=e ∧ j=i) ∨ a ∈ C j := by
    by_cases hj : j=i
    · subst j
      simp [upd] at ha
      simpa using Finset.mem_insert.mp (sub ha)
    · exact .inr (by simpa [upd,hj] using ha)
  constructor
  · intro j k a hj hk
    rcases old j a hj with ⟨rfl,rfl⟩|h1 <;> rcases old k a hk with ⟨ha,h2⟩|h2
    · exact h2.symm
    · exact (he k h2).elim
    · exact (he j (ha ▸ h1)).elim
    · exact hc.1 _ _ a h1 h2
  · intro j
    unfold upd
    split
    · exact h
    · exact hc.2 j

theorem blocked {e : E} (hc : Best G C) (he : Free C e) (i : Fin 11) :
    ¬ Forest G (insert e (C i)) := by
  intro h
  have ha := hc.2 _ (good_up G hc.1 he i (Finset.Subset.refl _) h)
  have hb := score_up C i (insert e (C i))
  rw [Finset.card_insert_of_notMem (he i)] at hb
  omega

def Step (C D : Color E) := ∀ i a, a ∈ D i → a ∈ C i ∨ Free C a
theorem swap {e f : E} (hc : Best G C) (he : Free C e)
    (i : Fin 11) (hf : f ∈ C i) (h : Forest G (insert e ((C i).erase f))) :
    ∃ D, Best G D ∧ Step C D ∧ Free D f := by
  let H := insert e ((C i).erase f)
  have sub : H ⊆ insert e (C i) := Finset.insert_subset_insert e (Finset.erase_subset _ _)
  have hg := good_up G hc.1 he i sub h
  have eq : H.card = (C i).card := by
    have hn : e ∉ (C i).erase f := fun k => he i (Finset.mem_of_mem_erase k)
    exact (Finset.card_insert_of_notMem hn).trans (Finset.card_erase_add_one hf)
  refine ⟨upd C i H,⟨hg,?_⟩,?_,?_⟩
  · intro A ha
    have := score_up C i H
    exact (hc.2 A ha).trans (by omega)
  · intro j a ha
    by_cases hj : j=i
    · subst j
      simp [upd] at ha
      exact (Finset.mem_insert.mp (sub ha)).elim (by rintro rfl; exact .inr he) Or.inl
    · exact .inl (by simpa [upd,hj] using ha)
  · intro j hj
    by_cases hk : j=i
    · have hn : f ≠ e := fun hh => he i (hh ▸ hf)
      simp [upd,hk,H,hn] at hj
    · exact hk (hc.1.1 j i f (by simpa [upd,hk] using hj) hf)

inductive Reach (B : Color E) : Color E → Prop where
  | start : Reach B B
  | next {C D} : Reach B C → Best G D → Step C D → Reach B D

omit [DecidableEq E] in
theorem cross_live (X : V → Bool) (e) (h : e ∈ G.cut X) :
    G.src e ≠ G.dst e := fun k => (cross G X e).mp h (congrArg X k)

variable [DecidableEq V]
def live := Finset.univ.filter fun e => G.src e ≠ G.dst e
open scoped Classical in
noncomputable def possible (B : Color E) :=
  (live G).filter fun e => ∃ C, Reach G B C ∧ Free C e

theorem protected_cut {B : Color E} (hb : Best G B) (X : V → Bool)
    (hu : ∃ e ∈ G.cut X, e ∈ possible G B) (i : Fin 11) :
    ∃ f ∈ G.cut X, f ∈ B i ∧ f ∈ possible G B := by
  classical
  by_contra! hn
  have no_free (D : Color E) (hr : Reach G B D) (hd : Best G D)
      (avoid : ∀ f ∈ G.cut X, f ∈ D i → f ∉ possible G B) :
      ∀ e ∈ G.cut X, ¬Free D e := by
    intro e he he'
    obtain ⟨f,hf,hfx,hs⟩ := exchange G (hd.1.2 i) (blocked G hd he' i) X he
    obtain ⟨A,ha,hs',hf'⟩ := swap G hd he' i hf hs
    exact avoid f hfx hf (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,cross_live G X f hfx⟩,A,.next hr ha hs',hf'⟩)
  have inv (D) (hr : Reach G B D) : Best G D ∧
      ∀ f ∈ G.cut X, f ∈ D i → f ∉ possible G B := by
    induction hr with
    | start => exact ⟨hb,hn⟩
    | @next A D hA hd hs ih =>
      refine ⟨hd,fun f hf hf' => ?_⟩
      exact ih.2 f hf ((hs i f hf').resolve_right (no_free A hA ih.1 ih.2 f hf))
  obtain ⟨e,he,hu⟩ := hu
  obtain ⟨D,hr,hf⟩ := (Finset.mem_filter.mp hu).2
  exact no_free D hr (inv D hr).1 (inv D hr).2 e he hf
end WPP.DS
