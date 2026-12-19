import WPP.SplitOff
/-! The eleven-join packing theorem, with parallel copies expanded explicitly. -/
namespace WPP.DS
variable {E V : Type} [Fintype E] (G : Graph V E)

theorem odd_iff (n : ℕ) : ¬EvenQ (n:ℚ) ↔ n % 2 = 1 := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨(n:ℤ)/2,by exact_mod_cast (show (n:ℤ) = 2*((n:ℤ)/2) by omega)⟩
  · rintro hn ⟨k,hk⟩
    have he : (n:ℤ) = 2*k := by exact_mod_cast hk
    omega

variable [DecidableEq E]
theorem prune {C : Color E} (hc : Paint G C) :
    ∃ D : Color E, Separate D ∧ ∀ i, Join G (fun _ => 1) (J.ind (D i)) := by
  classical
  have small (i) : ∃ A, A ⊆ C i ∧ Join G (fun _ => 1) (J.ind A) := by
    have h : J.Hits G (C i) := fun X hx => hc.2 X ((odd_iff _).mp hx) i
    let F := (C i).powerset.filter (J.Hits G)
    obtain ⟨A,ha,hm⟩ := Finset.exists_min_image F Finset.card ⟨C i,by simp [F,h]⟩
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1
    refine ⟨A,hsub,J.minimal_join G (Finset.mem_filter.mp ha).2 ?_⟩
    intro B hb hh
    exact (Finset.card_lt_card hb).not_ge (hm B (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hb.1.trans hsub),hh⟩))
  choose D hd using small
  exact ⟨D,fun i j e hi hj => hc.1 i j e ((hd i).1 hi) ((hd j).1 hj),fun i => (hd i).2⟩

omit [Fintype E] in
theorem unit_load {C : Color E} (hc : Separate C) (e : E) :
    ∑ i, J.ind (C i) e ≤ 1 := by
  by_cases hn : ∃ i, e ∈ C i
  · obtain ⟨i,hi⟩ := hn
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [J.ind,hi]
    · exact fun j _ h => if_neg (fun hj => h (hc j i e hj hi))
  · push Not at hn; simp [J.ind,hn]

variable (n : E → ℕ)
abbrev Copies := Σ e, Fin (n e)
def expand : Graph V (Copies n) := ⟨fun e => G.src e.1, fun e => G.dst e.1⟩

omit [DecidableEq E] in
theorem cut_sum (X : V → Bool) (w : Copies n → ℚ) :
    (∑ p ∈ (expand G n).cut X, w p) = ∑ e ∈ G.cut X, ∑ j, w ⟨e,j⟩ := by
  simp only [Graph.cut,Finset.sum_filter,Fintype.sum_sigma,expand]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : X (G.src e) = X (G.dst e) <;> simp [h]

def count (D : Finset (Copies n)) (e : E) : ℤ :=
  ∑ j : Fin (n e), if (⟨e,j⟩ : Copies n) ∈ D then (1:ℤ) else 0
omit [Fintype E] in
theorem count_eq (D : Finset (Copies n)) (e : E) :
    (count n D e:ℚ) = ∑ j, J.ind D ⟨e,j⟩ := by
  unfold count J.ind
  push_cast
  rfl

variable [Fintype V]
omit [DecidableEq E] in
theorem pack_property : PackProperty G := by
  classical
  intro m hm hp ht
  have ex (e) : ∃ a : ℕ, m e = a := by
    obtain ⟨k,hk⟩ := hm e
    have hn : 0 ≤ k := by exact_mod_cast (show (0:ℚ) ≤ k by rw [← hk]; linarith [hp e])
    exact ⟨k.toNat,by rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hn).symm⟩
  choose b hb using ex
  let H := expand G b
  have mass (X) : ((H.cut X).card:ℚ) = ∑ e ∈ G.cut X, m e := by
    simpa [H,hb] using cut_sum G b X (fun _ => 1)
  have hg : Big H := by
    intro X hx
    have h := (odd_iff _).mpr hx
    rw [mass] at h
    have hh := ht X h
    rw [← mass] at hh
    have h22 : 22 ≤ (H.cut X).card := by exact_mod_cast hh
    omega
  obtain ⟨C,hc⟩ := paint H hg
  obtain ⟨D,hd,hj⟩ := prune H hc
  refine ⟨fun i => count b (D i),?_,?_,?_⟩
  · intro i e
    exact Finset.sum_nonneg (fun _ _ => by split <;> simp)
  · intro i X
    have h := (hj i).2 X
    rw [cut_sum G b] at h
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,count_eq,hb] at h ⊢
    exact h
  · intro e
    simp only [count_eq,hb]
    rw [Finset.sum_comm]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin (b e)))) => unit_load hd ⟨e,j⟩))
end WPP.DS
