import WPP.Vertex
/-! Simultaneous rational approximation by pigeonhole. -/
namespace WPP.Grid
variable {A : Type}

def bucket (M : ℕ) (hm : 0 < M) (x : ℚ) : Fin M :=
  ⟨⌊Int.fract x*M⌋.toNat,by
    rw [Int.toNat_lt (Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) (by positivity))),
      Int.floor_lt]
    push_cast
    exact mul_lt_of_lt_one_left (by positivity) (Int.fract_lt_one x)⟩

theorem close {M : ℕ} {hm : 0 < M} {x y : ℚ}
    (h : bucket M hm x = bucket M hm y) :
    |Int.fract x - Int.fract y| ≤ 1/(M:ℚ) := by
  have he := congrArg Fin.val h
  have hf : ⌊Int.fract x*M⌋ = ⌊Int.fract y*M⌋ := by
    have hx := Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg x) (Nat.cast_nonneg (α := ℚ) M))
    have hy := Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg y) (Nat.cast_nonneg (α := ℚ) M))
    simp only [bucket] at he
    omega
  have h1 := Int.floor_le (Int.fract x*M)
  have h2 := Int.lt_floor_add_one (Int.fract x*M)
  rw [hf] at h1 h2
  have h3 := Int.floor_le (Int.fract y*M)
  have h4 := Int.lt_floor_add_one (Int.fract y*M)
  rw [le_div_iff₀ (by positivity),← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) M),
    ← abs_mul,abs_le]
  constructor <;> linarith

def Fits (M D : ℕ) (x u : ℚ) := Whole (D*x-u) ∧ |u| ≤ 1/(M:ℚ)

theorem pigeon [Fintype A] (x : A → ℚ) (M : ℕ) (hm : 0 < M) :
    ∃ D : ℕ, 0 < D ∧ D ≤ M ^ Fintype.card A ∧
      ∃ u : A → ℚ, ∀ i, Fits M D (x i) (u i) := by
  classical
  let N := M ^ Fintype.card A
  let f := fun (k : Fin (N+1)) i => bucket M hm (k.val*x i)
  have hn : ¬Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin,Fintype.card_fun] at this
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨k,l,he,hne⟩ := hn
  have hp : ∃ a b : Fin (N+1), b.val < a.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨l,k,h,he.symm⟩
    · exact ⟨k,l,h,he⟩
  obtain ⟨a,b,hlt,h⟩ := hp
  refine ⟨a.val-b.val,by omega,by omega,
    fun i => Int.fract (a.val*x i)-Int.fract (b.val*x i),fun i =>
    ⟨⟨⌊a.val*x i⌋-⌊b.val*x i⌋,?_⟩,close (congrFun h i)⟩⟩
  rw [Nat.cast_sub hlt.le,Int.cast_sub]
  linarith [Int.floor_add_fract (a.val*x i),Int.floor_add_fract (b.val*x i)]

theorem small_integer {x : ℚ} (h : Whole x) (hs : |x| < 1) : x = 0 := by
  obtain ⟨k,rfl⟩ := h
  have hl : |k| < 1 := by exact_mod_cast hs
  have := abs_lt.mp hl
  exact_mod_cast (show k=0 by omega)

theorem sum_whole (I : Finset A) (x : A → ℚ) (hx : ∀ i, Whole (x i)) :
    Whole (∑ i ∈ I, x i) := by
  choose b hb using hx
  exact ⟨∑ i ∈ I, b i,by simp only [hb,Int.cast_sum]⟩

variable {M D : ℕ}
theorem sum_zero (I : Finset A) (hM : I.card < M) {x u : A → ℚ}
    (h : ∀ i, Fits M D (x i) (u i)) (hw : Whole (∑ i ∈ I, x i)) :
    ∑ i ∈ I, u i = 0 := by
  have hm : 0 < M := by omega
  have hD : Whole D := ⟨D,by simp⟩
  have hh := sum_whole I _ (fun i => (h i).1)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hh
  apply small_integer (by simpa using (hD.mul hw).sub hh)
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  apply lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (1/(M:ℚ)) (fun i _ => (h i).2))
  rw [nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast hM

theorem single_zero {x u : ℚ} (hM : 2 < M) (h : Fits M D x u)
    (hw : Whole x) : u = 0 := by
  have hd : Whole D := ⟨D,by simp⟩
  apply small_integer (by simpa using (hd.mul hw).sub h.1)
  have hh : (2:ℚ) < M := by exact_mod_cast hM
  exact h.2.trans_lt ((div_lt_iff₀ (by linarith : (0:ℚ) < M)).mpr (by linarith))

theorem cancel {x y u v : ℚ} (hM : 2 < M) (h : Fits M D x u) (k : Fits M D y v)
    (hw : x = y) : u = v := by
  subst y
  apply sub_eq_zero.mp
  apply small_integer (by convert k.1.sub h.1 using 1; ring)
  have hh : (2:ℚ) < M := by exact_mod_cast hM
  apply lt_of_le_of_lt (abs_sub _ _)
  apply lt_of_le_of_lt (add_le_add h.2 k.2)
  rw [← add_div,div_lt_iff₀ (by linarith : (0:ℚ) < M)]; linarith

theorem neg {x u : ℚ} (h : Fits M D x u) : Fits M D (-x) (-u) := by
  refine ⟨?_,by simpa using h.2⟩
  have hz : Whole 0 := ⟨0,by simp⟩
  convert hz.sub h.1 using 1; ring
end WPP.Grid
