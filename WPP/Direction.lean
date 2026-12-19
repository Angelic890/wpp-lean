import WPP.Rank
namespace WPP.J
variable {E V : Type} [Fintype E] (G : Graph V E)
def Tight (t : E → ℚ) (X : V → Bool) :=
  ¬ EvenQ ((G.cut X).card:ℚ) ∧ mass G t X = 1
def Fraction (t : E → ℚ) := Finset.univ.filter (fun e => 0 < t e ∧ t e < 1)

theorem join_cross {j : E → ℚ} (hj : Join G (fun _ => 1) j) (X : V → Bool)
    (h : ¬EvenQ ((G.cut X).card:ℚ)) :
    ∃ k : ℤ, mass G j X = 2*(k:ℚ)+1 := by
  obtain ⟨k,hk⟩ := hj.2 X
  obtain ⟨n,hn⟩ := odd_card G X h
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hk
  exact ⟨n-k,by unfold mass; push_cast; linarith⟩

theorem odd_bounds {a : ℚ} (h : ∃ k : ℤ, a = 2*(k:ℚ)+1) (ha : 0 ≤ a) :
    1 ≤ a ∧ (a ≤ 2 → a = 1) := by
  obtain ⟨k,rfl⟩ := h
  have hp : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℚ) < k by linarith)
  have hh : (0:ℚ) ≤ k := by exact_mod_cast (show 0 ≤ k by omega)
  refine ⟨by linarith,fun h => ?_⟩
  have hn : k < (1:ℤ) := by exact_mod_cast (show (k:ℚ) < 1 by linarith)
  rw [show k = 0 by omega]; norm_num

theorem bit_bounds {r : ℚ} (h : Bit r) : 0 ≤ r ∧ r ≤ 1 := by
  rcases h with rfl|rfl <;> norm_num

theorem lower {j : E → ℚ} (hj : Join G (fun _ => 1) j) (X : V → Bool)
    (h : ¬EvenQ ((G.cut X).card:ℚ)) : 1 ≤ mass G j X :=
  (odd_bounds (join_cross G hj X h)
    (Finset.sum_nonneg fun i _ => (bit_bounds (hj.1 i)).1)).1

variable [DecidableEq E]
theorem restrict_cut (X : V → Bool) {t : E → ℚ} (ht : ∀ e, 0 ≤ t e)
    (he : mass G t X = 1) (hn : (Fraction t ∩ G.cut X).Nonempty)
    {x : E → ℚ} (hx : ∀ e, t e = 0 → x e = 0) :
    mass G x X = ∑ e ∈ Fraction t ∩ G.cut X, x e := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hfi,hci⟩ := Finset.mem_inter.mp hi
  have hti := (Finset.mem_filter.mp hfi).2
  symm
  apply Finset.sum_subset Finset.inter_subset_right
  intro e he' hn
  have hne : i ≠ e := by rintro rfl; exact hn (Finset.mem_inter.mpr ⟨hfi,hci⟩)
  have hsub : t i ≤ ∑ j ∈ (G.cut X).erase e, t j :=
    Finset.single_le_sum (fun j _ => ht j) (Finset.mem_erase.mpr ⟨hne,hci⟩)
  unfold mass at he
  rw [← Finset.add_sum_erase _ _ he'] at he
  apply hx
  by_contra h
  exact hn (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,lt_of_le_of_ne (ht e) (Ne.symm h),by linarith [hti.1]⟩,he'⟩)

theorem two_incident (X : V → Bool) {t : E → ℚ} (ht : ∀ e, 0 ≤ t e)
    (he : mass G t X = 1) (hn : (Fraction t ∩ G.cut X).Nonempty) :
    2 ≤ (Fraction t ∩ G.cut X).card := by
  have eq := restrict_cut G X ht he hn (x := t) (fun _ h => h)
  obtain ⟨i,hi⟩ := hn
  by_contra! hl
  have hpos := Finset.card_pos.mpr (show (Fraction t ∩ G.cut X).Nonempty from ⟨i,hi⟩)
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (Fraction t ∩ G.cut X).card = 1 by omega)
  rw [hj, Finset.sum_singleton] at eq
  have hm : j ∈ Fraction t ∩ G.cut X := by rw [hj]; simp
  exact ((Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.2).ne (eq.symm.trans he)

variable [Fintype V] [DecidableEq V]
theorem degree_direction {t : E → ℚ} (ht : ∀ e, 0 ≤ t e) (ho : OddCuts G t)
    (hn : (Fraction t).Nonempty) :
    ∃ d : E → ℚ, (∃ i ∈ Fraction t, d i ≠ 0) ∧ (∀ i, i ∉ Fraction t → d i = 0) ∧
      ∀ v, Tight G t (single v) → mass G d (single v) = 0 := by
  classical
  let F := Fraction t
  let A := Finset.univ.filter (fun v => Tight G t (single v) ∧ (star G F v).Nonempty)
  suffices ∃ d : E → ℚ, (∃ i ∈ F, d i ≠ 0) ∧ (∀ i, i ∉ F → d i = 0) ∧
      ∀ v ∈ A, mass G d (single v) = 0 by
    obtain ⟨d,hd,hz,he⟩ := this
    refine ⟨d,hd,hz,fun v h => ?_⟩
    by_cases hs : (star G F v).Nonempty
    · exact he v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h,hs⟩)
    · exact Finset.sum_eq_zero (fun e he => hz e
        (fun hf => hs ⟨e,Finset.mem_inter.mpr ⟨hf,he⟩⟩))
  by_cases hlt : A.card < F.card
  · exact cut_kernel G F A hlt
  have all (v) (hv : v ∈ A) : 2 ≤ (star G F v).card := by
    obtain ⟨hh,hs⟩ := (Finset.mem_filter.mp hv).2
    exact two_incident G _ ht hh.2 hs
  have eq (v) (hv : v ∈ A) : (star G F v).card = 2 := by
    by_contra he
    have hsum := Finset.sum_lt_sum all ⟨v,hv,lt_of_le_of_ne (all v hv) (Ne.symm he)⟩
    rw [Finset.sum_const,smul_eq_mul] at hsum
    have hc := degree_count G F A
    omega
  obtain ⟨j,hj,hz⟩ := inside G ho ht
  let d := fun i => if i ∈ F then j i - t i else 0
  obtain ⟨i,hi⟩ := hn
  have hi' : i ∈ F := hi
  refine ⟨d,⟨i,hi,?_⟩,fun e he => if_neg he,?_⟩
  · have h := (Finset.mem_filter.mp hi).2
    simp only [d,if_pos hi',ne_eq]
    rcases hj.1 i with h'|h' <;> linarith [h.1,h.2]
  · intro v hv
    obtain ⟨hh,hs⟩ := (Finset.mem_filter.mp hv).2
    let X := single v
    have h₁ := restrict_cut G X ht hh.2 hs hz
    have h₂ := restrict_cut G X ht hh.2 hs (x := t) (fun _ h => h)
    have h₃ : mass G j X ≤ 2 := by
      rw [h₁]
      have hm := Finset.sum_le_card_nsmul (star G F v) j 1 (fun e _ => (bit_bounds (hj.1 e)).2)
      rw [eq v hv] at hm
      norm_num at hm
      exact hm
    have he := (odd_bounds (join_cross G hj X hh.1)
      (Finset.sum_nonneg fun i _ => (bit_bounds (hj.1 i)).1)).2 h₃
    have hd : ∀ e, t e=0 → d e=0 := fun e he => by simp [d,F,Fraction,he]
    rw [restrict_cut G X ht hh.2 hs hd]
    have hdis := Finset.sum_congr (s₁:=F ∩ G.cut X) rfl (fun e he =>
      show d e = j e-t e from if_pos (Finset.mem_inter.mp he).1)
    rw [hdis,Finset.sum_sub_distrib,← h₁,← h₂,he,hh.2,sub_self]

end WPP.J
