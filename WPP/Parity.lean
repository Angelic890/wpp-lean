import WPP.Theorems

namespace WPP.J
variable {E V : Type} [Fintype E] (G : Graph V E)

def mass (x : E → ℚ) (X : V → Bool) := ∑ i ∈ G.cut X, x i

@[simp] theorem mass_one (X : V → Bool) :
    mass G (fun _ => 1) X = ((G.cut X).card:ℚ) := by simp [mass]

theorem parity_xor (x : E → ℚ) (h : ∀ e, Whole (x e)) (X Y : V → Bool) :
    EvenQ (mass G x X + mass G x Y - mass G x (fun v => xor (X v) (Y v))) := by
  unfold mass Graph.cut
  simp only [Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply even_sum
  intro e _
  obtain ⟨k,hk⟩ := h e
  rcases Bool.eq_false_or_eq_true (X (G.src e)) with h1|h1 <;> rcases Bool.eq_false_or_eq_true (X (G.dst e)) with h2|h2 <;>
    rcases Bool.eq_false_or_eq_true (Y (G.src e)) with h3|h3 <;> rcases Bool.eq_false_or_eq_true (Y (G.dst e)) with h4|h4 <;>
    simp [h1,h2,h3,h4] <;> first | exact EvenQ.zero | exact ⟨k,by rw [hk]; ring⟩

theorem odd_witness {x : ℚ} (w : Whole x) (h : ¬EvenQ x) : ∃ k : ℤ, x = 2*(k:ℚ)+1 := by
  obtain ⟨i,rfl⟩ := w
  have hn : i%2 ≠ 0 := fun he => h ⟨i/2,by exact_mod_cast (show i=2*(i/2) by omega)⟩
  exact ⟨i/2,by exact_mod_cast (show i=2*(i/2)+1 by omega)⟩

theorem odd_card (X : V → Bool) (h : ¬EvenQ ((G.cut X).card:ℚ)) :
    ∃ k : ℤ, ((G.cut X).card:ℚ) = 2*(k:ℚ)+1 :=
  odd_witness ⟨((G.cut X).card:ℤ),by simp⟩ h

def Hits (D : Finset E) := ∀ X, ¬EvenQ ((G.cut X).card:ℚ) → ∃ e ∈ G.cut X, e ∈ D
def ind [DecidableEq E] (D : Finset E) (e : E) : ℚ := if e ∈ D then 1 else 0

variable [DecidableEq E]
omit [Fintype E] in
theorem ind_bit (D : Finset E) (e : E) : Bit (ind D e) := by
  unfold ind Bit; split <;> simp

theorem minimal_join {P : Finset E} (h : Hits G P)
    (m : ∀ D, D ⊂ P → ¬Hits G D) :
    Join G (fun _ => 1) (ind P) := by
  refine ⟨ind_bit _,?_⟩
  let a := fun e => 1-ind P e
  have hw (e) : Whole (a e) := by
    rcases ind_bit P e with he|he
    · exact ⟨1,by simp [a,he]⟩
    · exact ⟨0,by simp [a,he]⟩
  have witness (i : E) (hi : i ∈ P) :
      ∃ Y, EvenQ (mass G a Y) ∧ ∀ j ∈ P, (j ∈ G.cut Y ↔ j=i) := by
    have hn := m (P.erase i) (Finset.erase_ssubset hi)
    unfold Hits at hn
    push Not at hn
    obtain ⟨Y,hy,hj⟩ := hn
    have hj' (j) (he : j ∈ G.cut Y) (hp : j ∈ P) : j=i := by
      by_contra ne; exact hj j he (Finset.mem_erase.mpr ⟨ne,hp⟩)
    have hi' : i ∈ G.cut Y := by
      obtain ⟨j,he,hp⟩ := h Y hy
      rwa [← hj' j he hp]
    refine ⟨Y,?_,fun j hp => ⟨fun he => hj' j he hp,fun eq => eq.symm ▸ hi'⟩⟩
    have heq : mass G (ind P) Y = 1 := by
      unfold mass; rw [Finset.sum_eq_single_of_mem i hi']
      · simp [ind,hi]
      · exact fun j he ne => if_neg (fun hp => ne (hj' j he hp))
    obtain ⟨k,hk⟩ := odd_card G Y hy
    refine ⟨k,?_⟩
    unfold mass a
    rw [Finset.sum_sub_distrib,show (∑ j ∈ G.cut Y, ind P j) = 1 from heq]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    linarith
  suffices ∀ n : ℕ, ∀ X, (P ∩ G.cut X).card = n → EvenQ (mass G a X) from
    fun X => this _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hx
    by_cases hn : (P ∩ G.cut X).Nonempty
    · obtain ⟨i,hi⟩ := hn
      obtain ⟨hp,hx'⟩ := Finset.mem_inter.mp hi
      obtain ⟨Y,hy,hwit⟩ := witness i hp
      let Z := fun v => xor (X v) (Y v)
      have sub : P ∩ G.cut Z ⊂ P ∩ G.cut X := by
        have eq (j) (hj : j ∈ P) : j ∈ G.cut Z ↔
            ((j ∈ G.cut X ∧ j ≠ i) ∨ (j ∉ G.cut X ∧ j = i)) := by
          simp only [ne_eq,← hwit j hj]
          cases h1 : X (G.src j) <;> cases h2 : X (G.dst j) <;>
            cases h3 : Y (G.src j) <;> cases h4 : Y (G.dst j) <;>
            simp [Graph.cut,Z,h1,h2,h3,h4]
        constructor
        · intro j hj
          obtain ⟨hp',hj'⟩ := Finset.mem_inter.mp hj
          rcases (eq j hp').mp hj' with h|h
          · exact Finset.mem_inter.mpr ⟨hp',h.1⟩
          · exact (h.1 (h.2.symm ▸ hx')).elim
        · intro hh
          have hh' := (eq i hp).mp (Finset.mem_inter.mp (hh hi)).2
          simp [hx'] at hh'
      have hz := ih _ ((Finset.card_lt_card sub).trans_eq hx) Z rfl
      have he : EvenQ (mass G a X+mass G a Y-mass G a Z) := parity_xor G a hw X Y
      simpa using (he.add hz).sub hy
    · have hx' (e) (he : e ∈ G.cut X) : e ∉ P :=
        fun hp => hn ⟨e,Finset.mem_inter.mpr ⟨hp,he⟩⟩
      have ev : EvenQ ((G.cut X).card:ℚ) := by
        by_contra ho
        obtain ⟨e,he,hp⟩ := h X ho
        exact hx' e he hp
      have he : mass G a X = mass G (fun _ => 1) X :=
        Finset.sum_congr rfl fun e h' => by simp [a,ind,hx' e h']
      rwa [he,mass_one]

omit [DecidableEq E] in
theorem inside {t : E → ℚ} (ho : OddCuts G t) (ht : ∀ e, 0 ≤ t e) :
    ∃ j, Join G (fun _ => 1) j ∧ ∀ e, t e = 0 → j e = 0 := by
  classical
  let A := Finset.univ.filter fun e => 0 < t e
  have ha : Hits G A := by
    intro X h
    by_contra! hn
    have he := Finset.sum_eq_zero (s := G.cut X) (f := t) (fun e he =>
      le_antisymm (le_of_not_gt (fun h' => hn e he (by simp [A,h']))) (ht e))
    linarith [ho X h]
  let F := A.powerset.filter (Hits G)
  obtain ⟨D,hD,hm⟩ := Finset.exists_min_image F Finset.card ⟨A,by simp [F,ha]⟩
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  refine ⟨ind D,minimal_join G (Finset.mem_filter.mp hD).2 ?_,?_⟩
  · intro P hp hh
    have := hm P (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hp.1.trans hsub),hh⟩)
    exact (Finset.card_lt_card hp).not_ge this
  · intro e he
    exact if_neg (fun hd => (Finset.mem_filter.mp (hsub hd)).2.ne' he)

end WPP.J
