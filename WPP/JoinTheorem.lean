import WPP.Face

namespace WPP.J
variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def Lives (G : Graph V E) (A : Finset V) := ∀ e, G.src e ∈ A ∧ G.dst e ∈ A
def PairIn (A : Finset V) (X : V → Bool) :=
  ∃ u ∈ A, ∃ v ∈ A, X u = true ∧ X v = true ∧ u ≠ v

omit [Fintype E] [Fintype V] [DecidableEq E] in
theorem shrink {G : Graph V E} {A : Finset V} (ha : Lives G A) {X : V → Bool}
    {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (_xu : X u = false) (xv : X v = false) (ne : u ≠ v) :
    Lives (keep G X u) (A.erase v) := by
  have h (w) (hw : w ∈ A) : (if X w then w else u) ∈ A.erase v := by
    split
    next he =>
      exact Finset.mem_erase.mpr ⟨by rintro rfl; simp_all,hw⟩
    · exact Finset.mem_erase.mpr ⟨ne,hu⟩
  exact fun e => ⟨h _ (ha e).1,h _ (ha e).2⟩

omit [Fintype V] [DecidableEq E] in
theorem singleton_cut {G : Graph V E} {A : Finset V} (ha : Lives G A)
    (X : V → Bool) (no : ¬PairIn A X) (hne : (G.cut X).Nonempty) :
    ∃ v, G.cut X = G.cut (single v) := by
  obtain ⟨e,he⟩ := hne
  have h := (Finset.mem_filter.mp he).2
  have ex : ∃ v ∈ A, X v = true := by
    by_cases hs : X (G.src e) = true
    · exact ⟨_,(ha e).1,hs⟩
    · exact ⟨_,(ha e).2,by cases h' : X (G.dst e) <;> simp_all⟩
  obtain ⟨v,hv,hx⟩ := ex
  have eq (w) (hw : w ∈ A) : X w = single v w := by
    by_cases heq : w=v
    · simp [heq,hx,single]
    · have hn : X w ≠ true := fun h' => no ⟨w,hw,v,hv,h',hx,heq⟩
      simp [single,hn,heq]
  refine ⟨v,?_⟩
  ext i
  simp only [Graph.cut,Finset.mem_filter,eq _ (ha i).1,eq _ (ha i).2]

omit [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem complement (G : Graph V E) (X : V → Bool) :
    G.cut (fun v => !(X v)) = G.cut X := by
  ext e; simp [Graph.cut]

def Split (G : Graph V E) (A : Finset V) (t : E → ℚ) :=
  ∃ X, Tight G t X ∧ PairIn A X ∧ PairIn A (fun v => !(X v))

theorem flexible {G : Graph V E} {A : Finset V} {t : E → ℚ}
    (ha : Lives G A) (ht : Feasible G t) (hn : (Fraction t).Nonempty)
    (nosplit : ¬Split G A t) : ∃ d, Free G t d := by
  obtain ⟨d,⟨i,_,hi⟩,hz,hs⟩ := degree_direction G ht.pos ht.odd hn
  refine ⟨d,⟨i,hi⟩,hz,?_⟩
  intro X h
  have hne : (G.cut X).Nonempty := by
    by_contra he
    exact h.1 (by rw [Finset.not_nonempty_iff_eq_empty.mp he]; simpa using EvenQ.zero)
  have ex : ∃ v, G.cut X = G.cut (single v) := by
    by_cases hp : PairIn A X
    · have h' : ¬PairIn A (fun v => !(X v)) := fun hn => nosplit ⟨X,h,hp,hn⟩
      obtain ⟨v,hv⟩ := singleton_cut ha _ h' (by rw [complement]; exact hne)
      rw [complement] at hv; exact ⟨v,hv⟩
    · exact singleton_cut ha X hp hne
  obtain ⟨v,hv⟩ := ex
  have h' : Tight G t (single v) := by simpa only [Tight,mass,hv] using h
  simpa only [mass,hv] using hs v h'

/-- Lexicographic induction. A proper tight cut reduces the number of live
vertices, and otherwise a price-nonincreasing step increases the tight row set. -/
theorem bounded (G : Graph V E) (A : Finset V) (ha : Lives G A)
    (t : E → ℚ) (ht : Feasible G t) : Cheap G t := by
  classical
  by_cases hf : (Fraction t).Nonempty
  · by_cases sp : Split G A t
    · obtain ⟨X,hh,⟨v,hv,v',hv',xv,xv',nev⟩,⟨u,hu,u',hu',xu,xu',neu⟩⟩ := sp
      have xu1 : X u = false := by simpa using xu
      have xu2 : X u' = false := by simpa using xu'
      have sl := shrink ha hu hu' xu1 xu2 neu
      have sr := shrink (X := fun v => !X v) ha hv hv' (by simp [xv]) (by simp [xv']) nev
      have hlu : (A.erase u').card < A.card := Finset.card_erase_lt_of_mem hu'
      have hlv : (A.erase v').card < A.card := Finset.card_erase_lt_of_mem hv'
      have l := bounded _ _ sl t ⟨ht.pos,ht.top,keep_odd G X u ht.odd⟩
      have r := bounded _ _ sr t ⟨ht.pos,ht.top,keep_odd G _ v ht.odd⟩
      exact split_price G X xu1 xv hh ht.pos l r
    · obtain ⟨d,hd⟩ := flexible ha ht hf sp
      intro w hw
      obtain ⟨y,hy,hz,hc,hlt⟩ := descend G ht hd w
      obtain ⟨j,hj,hj'⟩ := bounded G A ha y hy w hw
      exact ⟨j,⟨hj.1,fun e h => hj.2 e (hz e h)⟩,hj'.trans hc⟩
  · intro w hw
    obtain ⟨j,hj,hz⟩ := inside G ht.odd ht.pos
    refine ⟨j,⟨hj,hz⟩,Finset.sum_le_sum ?_⟩
    intro e _
    apply mul_le_mul_of_nonneg_left _ (hw e)
    rcases (ht.pos e).eq_or_lt with he|he
    · rw [hz e he.symm]; exact ht.pos e
    · exact (bit_bounds (hj.1 e)).2.trans
        (le_of_not_gt (fun h => hf ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,h⟩⟩))
termination_by (A.card,freedom G t)

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem clamp (G : Graph V E) (t : E → ℚ) (ho : OddCuts G t) (ht : ∀ e, 0 ≤ t e) :
    Feasible G (fun e => min (t e) 1) := by
  refine ⟨fun e => le_min (ht e) (by norm_num),fun _ => min_le_right _ _,?_⟩
  intro X hx
  by_cases h : ∃ i ∈ G.cut X, 1 ≤ t i
  · obtain ⟨i,hi,he⟩ := h
    exact (le_min he le_rfl).trans (Finset.single_le_sum
      (f := fun i => min (t i) 1) (fun e _ => le_min (ht e) (by norm_num)) hi)
  · apply (ho _ hx).trans
    exact Finset.sum_le_sum fun i hi =>
      le_min le_rfl (le_of_not_ge (fun he => h ⟨i,hi,he⟩))

omit [DecidableEq E] [DecidableEq V] in
theorem join_property (G : Graph V E) : JoinProperty G := by
  classical
  intro t w ho ht hw
  obtain ⟨j,hj,hc⟩ := bounded G Finset.univ (fun _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
    _ (clamp G t ho ht) w hw
  exact ⟨j,hj.1,hc.trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i))⟩
end WPP.J
