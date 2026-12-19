import WPP.Pair
/-! Split off two incident copies, keeping a loop as an unused index. -/
namespace WPP.DS
variable {E V : Type} [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E)

def off (v : V) (i j : E) : Graph V E where
  src e := if e=i then other G v i else if e=j then v else G.src e
  dst e := if e=i then other G v j else if e=j then v else G.dst e

omit [DecidableEq E] in
theorem delta_incident {v : V} {e} (h : e ∈ G.cut (J.single v)) (X : V → Bool) :
    delta G X e = if X (other G v e) ≠ X v then 1 else 0 := by
  have he := incident G v h X
  rw [cross] at he
  simp only [delta,he]

theorem effect {v : V} {i j : E} (hi : i ∈ G.cut (J.single v)) (hj : j ∈ G.cut (J.single v))
    (hne : i ≠ j) (X : V → Bool) :
    (G.cut X).card = ((off G v i j).cut X).card +
      (if i ∈ G.cut X ∧ j ∈ G.cut X then 2 else 0) := by
  let H := off G v i j
  have key : delta G X i + delta G X j = delta H X i + delta H X j +
      (if i ∈ G.cut X ∧ j ∈ G.cut X then 2 else 0) := by
    simp only [delta_incident G hi,delta_incident G hj,incident G v hi,incident G v hj]
    simp only [H,delta,off,if_true,if_neg hne.symm]
    cases X (other G v i) <;> cases X (other G v j) <;> cases X v <;> decide
  let L := (Finset.univ.erase i).erase j
  have total (K : Graph V E) : (K.cut X).card =
      delta K X i + delta K X j + ∑ e ∈ L, delta K X e := by
    have h' : j ∈ Finset.univ.erase i := by simp [hne.symm]
    rw [delta_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ h',← add_assoc]
  have he : (∑ e ∈ L, delta G X e) = ∑ e ∈ L, delta H X e := by
    apply Finset.sum_congr rfl
    intro e he
    have hj' := Finset.ne_of_mem_erase he
    have hi' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)
    simp [delta,H,off,hi',hj']
  rw [total G,total H,key,he]
  exact add_right_comm _ _ _

theorem split_off (hg : Big G) {v : V} {i j : E} (hi : i ∈ G.cut (J.single v))
    (hj : j ∈ G.cut (J.single v)) (hne : i ≠ j) (hs : Safe G i j) :
    ∃ H : Graph V E, Big H ∧ (live H).card < (live G).card ∧
      ∀ D, Paint H D → ∃ C, Paint G C := by
  let H := off G v i j
  have he (X) : (G.cut X).card = (H.cut X).card +
      (if i ∈ G.cut X ∧ j ∈ G.cut X then 2 else 0) := effect G hi hj hne X
  have ho (X) : (G.cut X).card % 2 = (H.cut X).card % 2 := by
    rw [he]; split <;> omega
  refine ⟨H,?_,Finset.card_lt_card ?_,?_⟩
  · intro X odd
    have h := hg X ((ho X).trans odd)
    have h' := he X
    split at h'
    next hboth =>
      have hn : (G.cut X).card ≠ 23 := fun h23 => hs X h23 hboth.1 hboth.2
      omega
    · omega
  · constructor
    · intro e hy
      by_cases ha : e=i
      · subst e; exact cut_live G _ hi
      by_cases hb : e=j
      · subst e; exact cut_live G _ hj
      simpa [live,H,off,ha,hb] using hy
    · intro hsub
      have hh := hsub (cut_live G _ hj)
      simp [live,H,off,hne.symm] at hh
  intro D hd
  let col := fun e => if e=j then i else e
  let C : Color E := fun a => Finset.univ.filter fun e => col e ∈ D a
  have lift (a) (e) (he : col e ∈ D a) : e ∈ C a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  refine ⟨C,fun a b e ha hb => hd.1 a b (col e) (Finset.mem_filter.mp ha).2
    (Finset.mem_filter.mp hb).2,?_⟩
  intro X hx a
  obtain ⟨e,he,hd'⟩ := hd.2 X ((ho X).symm.trans hx) a
  by_cases h1 : e=i
  · subst e
    by_cases hx' : i ∈ G.cut X
    · exact ⟨i,hx',lift a i (by simpa [col] using hd')⟩
    have hxj : j ∈ G.cut X := by
      rw [incident G v hj]
      rw [incident G v hi,not_not] at hx'
      simp only [H,off,cross,if_true] at he
      exact fun h => he (hx'.trans h.symm)
    exact ⟨j,hxj,lift a j (by simpa [col] using hd')⟩
  by_cases h2 : e=j
  · subst e; simp [cross,H,off,hne.symm] at he
  exact ⟨e,by simpa [cross,H,off,h1,h2] using he,lift a e (by simpa [col,h2] using hd')⟩

variable [Fintype V]
omit [DecidableEq E] in
theorem reduce (big : Big G) (hn : (live G).Nonempty) :
    ∃ H : Graph V E, Big H ∧ (live H).card < (live G).card ∧
      ∀ D, Paint H D → ∃ C, Paint G C := by
  classical
  by_cases hd : ∀ v ∈ activeV G, 22 ≤ (G.cut (J.single v)).card
  · obtain ⟨B,hb,hu⟩ := dense G hn hd
    exact contract G hb hu big
  push Not at hd
  obtain ⟨v,hv,hv'⟩ := hd
  have pos := Finset.card_pos.mpr (Finset.mem_filter.mp hv).2
  have low := big (J.single v)
  obtain ⟨i,hi,j,hj,hne,hs⟩ := pair G big pos (by omega)
  exact split_off G big hi hj hne hs

omit [DecidableEq V] [DecidableEq E] in
theorem paint (big : Big G) : ∃ C, Paint G C := by
  classical
  suffices ∀ n, ∀ K : Graph V E, (live K).card = n → Big K → ∃ C, Paint K C from
    this _ G rfl big
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K hn hk
    by_cases h : (live K).Nonempty
    · obtain ⟨H,hh,hlt,hl⟩ := reduce K hk h
      obtain ⟨D,hd⟩ := ih _ (hlt.trans_eq hn) H rfl hh
      exact hl D hd
    refine ⟨fun _ => ∅,by simp [Separate],?_⟩
    intro X hx
    exact (h ((Finset.card_pos.mp (show 0 < (K.cut X).card by omega)).mono (cut_live K X))).elim

end WPP.DS
