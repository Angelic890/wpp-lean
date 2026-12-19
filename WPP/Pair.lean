import WPP.Uncross

namespace WPP.DS
variable {E V : Type} [Fintype E] [DecidableEq V] (G : Graph V E)

def Safe (i j : E) := ∀ X, (G.cut X).card = 23 → i ∈ G.cut X → j ∉ G.cut X
theorem safe_of {v : V} {i j : E} (hi : i ∈ G.cut (J.single v)) (hj : j ∈ G.cut (J.single v))
    (h : ∀ X, Tight G v X → X (other G v i) = true → X (other G v j) ≠ true) : Safe G i j := by
  have hn (X) (hx : Tight G v X) (h1 : i ∈ G.cut X) (h2 : j ∈ G.cut X) : False := by
    rw [incident G v hi,hx.1] at h1
    rw [incident G v hj,hx.1] at h2
    exact h X hx (by simpa using h1) (by simpa using h2)
  intro X hx h1 h2
  cases hh : X v with
  | false => exact hn X ⟨hh,hx⟩ h1 h2
  | true =>
    exact hn (fun u => !(X u)) ⟨by simp [hh],by rwa [J.complement]⟩
      (by rwa [J.complement]) (by rwa [J.complement])

variable [Fintype V]
theorem pair (big : Big G) {v : V} (pos : 0 < (G.cut (J.single v)).card)
    (ev : (G.cut (J.single v)).card % 2 = 0) :
    ∃ i ∈ G.cut (J.single v), ∃ j ∈ G.cut (J.single v), i ≠ j ∧ Safe G i j := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  let A := Finset.univ.filter fun X => Tight G v X ∧ X (other G v i) = true
  by_cases ha : A.Nonempty
  · let vertices := fun X : V → Bool => Finset.univ.filter fun v => X v = true
    obtain ⟨X,hx,hm⟩ := Finset.exists_max_image A (fun X => (vertices X).card) ha
    obtain ⟨ht,hxi⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨j,hj,hxj⟩ := outside G big pos ev ht
    have ne : i ≠ j := by rintro rfl; simp [hxi] at hxj
    refine ⟨i,hi,j,hj,ne,safe_of G hi hj ?_⟩
    intro Y hy hyi hyj
    have hu := uncross G big ht hy i (by
      rw [incident G v hi]; simp [ci,hxi,hyi,ht.1,hy.1])
      (by rw [incident G v hi]; simp [hxi,ht.1])
      (by rw [incident G v hi]; simp [hyi,hy.1])
    have inc : vertices X ⊂ vertices (cu X Y) := by
      constructor
      · intro a ha'
        simp [vertices,cu,(Finset.mem_filter.mp ha').2]
      · intro hs
        have := hs (show other G v j ∈ vertices (cu X Y) by simp [vertices,cu,hyj])
        simp [vertices,hxj] at this
    exact (Finset.card_lt_card inc).not_ge (hm _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hu,by simp [cu,hxi]⟩))
  · have hsize := Finset.card_erase_add_one hi
    obtain ⟨j,hj⟩ := Finset.card_pos.mp
      (show 0 < ((G.cut (J.single v)).erase i).card by omega)
    have hj' := Finset.mem_of_mem_erase hj
    exact ⟨i,hi,j,hj',(Finset.ne_of_mem_erase hj).symm,safe_of G hi hj'
      (fun X hx he _ => ha ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,he⟩⟩)⟩
end WPP.DS
