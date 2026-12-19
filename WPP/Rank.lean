import WPP.Parity

namespace WPP.J
variable {E V : Type}

/-- Elementary elimination over the rationals, using only finite sums. -/
theorem kernel (A : Finset E) (B : Finset V) (M : V → E → ℚ) (size : B.card < A.card) :
    ∃ d : E → ℚ, (∃ i ∈ A, d i ≠ 0) ∧ (∀ i, i ∉ A → d i = 0) ∧
      ∀ v ∈ B, ∑ i ∈ A, M v i * d i = 0 := by
  classical
  induction B using Finset.induction_on generalizing A M with
  | empty =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by simpa using size)
    exact ⟨fun e => if e=i then 1 else 0, ⟨i,hi,by simp⟩,fun j hj =>
      if_neg (by rintro rfl; exact hj hi),by simp⟩
  | @insert v B h ih =>
    rw [Finset.card_insert_of_notMem h] at size
    by_cases hz : ∀ i ∈ A, M v i = 0
    · obtain ⟨d,h₁,h₂,h₃⟩ := ih A M (by omega)
      refine ⟨d,h₁,h₂,?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact Finset.sum_eq_zero fun e he => by simp [hz e he]
      · exact h₃ w hw
    push Not at hz
    obtain ⟨i,hi,hp⟩ := hz
    let C := A.erase i
    let N := fun w e => M w e - (M w i / M v i)*M v e
    have hs : B.card < C.card := by
      rw [show C=A.erase i from rfl, Finset.card_erase_of_mem hi]; omega
    obtain ⟨b,⟨j,hj,hb⟩,ho,hm⟩ := ih C N hs
    let r := ∑ e ∈ C, M v e*b e
    let d := fun e => if e=i then -r/M v i else b e
    have he (e) (he : e ∈ C) : d e = b e := if_neg (Finset.ne_of_mem_erase he)
    have eq (w) : (∑ e ∈ A, M w e*d e) =
        (∑ e ∈ C, M w e*b e) - (M w i/M v i)*r := by
      rw [← Finset.add_sum_erase _ _ hi]
      have hc := Finset.sum_congr (s₁:=C) rfl
        (fun e he' => congrArg (fun a => M w e*a) (he e he'))
      change M w i * d i + (∑ e ∈ C, M w e * d e) = _
      rw [hc, show d i = -r/M v i by simp [d]]
      ring
    refine ⟨d,⟨j,Finset.mem_of_mem_erase hj,by rw [he j hj]; exact hb⟩,?_,?_⟩
    · intro e hn
      have hne : e ≠ i := by rintro rfl; exact hn hi
      exact (if_neg hne).trans (ho e (fun h' => hn (Finset.mem_of_mem_erase h')))
    · intro w hw
      rw [eq]
      rcases Finset.mem_insert.mp hw with hw|hw
      · subst w; rw [div_self hp,one_mul]; exact sub_self _
      · have hl := hm w hw
        simp only [N,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] at hl
        exact hl

variable [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E)

def single (v : V) (w : V) := decide (w=v)
def star (F : Finset E) (v : V) := F ∩ G.cut (single v)

theorem degree_count (F : Finset E) (A : Finset V) :
    (∑ v ∈ A, (star G F v).card) ≤ F.card * 2 := by
  calc
    _ = ∑ v ∈ A, ∑ e ∈ F, (if e ∈ G.cut (single v) then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      congr 1
    _ ≤ ∑ e ∈ F, 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro e _
      rw [Finset.sum_boole]
      have sub : A.filter (fun v => e ∈ G.cut (single v)) ⊆ {G.src e,G.dst e} := by
        intro v hv
        have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
        by_cases hs : G.src e = v
        · simp [hs]
        by_cases hd : G.dst e = v
        · simp [hd]
        simp [single,hs,hd] at h
      exact (Finset.card_le_card sub).trans (Finset.card_le_two)
    _ = _ := by simp

theorem cut_kernel (F : Finset E) (A : Finset V) (hs : A.card < F.card) :
    ∃ d : E → ℚ, (∃ i ∈ F, d i ≠ 0) ∧ (∀ i, i ∉ F → d i = 0) ∧
      ∀ v ∈ A, mass G d (single v) = 0 := by
  let M := fun v e => if e ∈ G.cut (single v) then (1:ℚ) else 0
  obtain ⟨d,hn,hz,he⟩ := kernel F A M hs
  refine ⟨d,hn,hz,?_⟩
  intro v hv
  have hm := he v hv
  rw [Finset.sum_subset (Finset.subset_univ F)
    (fun e _ hn => show M v e * d e = 0 by rw [hz e hn,mul_zero])] at hm
  simpa [M,ite_mul,← Finset.sum_filter,mass] using hm

end WPP.J
