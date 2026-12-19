import WPP.Average

/-! Edges are indexed, so parallel copies remain distinct. Cuts are Boolean vertex
sets. Parity is expressed with an explicit integer witness in the rational model. -/
namespace WPP

def EvenQ (a : ℚ) := ∃ k : ℤ, a = 2*(k:ℚ)
def Whole (a : ℚ) := ∃ k : ℤ, a = k
def Bit (a : ℚ) := a = 0 ∨ a = 1

theorem EvenQ.add {a b : ℚ} (h : EvenQ a) (k : EvenQ b) : EvenQ (a+b) := by
  obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := k
  exact ⟨i+j, by push_cast; ring⟩

theorem EvenQ.sub {a b : ℚ} (h : EvenQ a) (k : EvenQ b) : EvenQ (a-b) := by
  obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := k
  exact ⟨i-j, by push_cast; ring⟩

theorem EvenQ.zero : EvenQ 0 := ⟨0,by simp⟩

variable {E V : Type}

theorem even_sum (A : Finset E) (a : E → ℚ) (h : ∀ e ∈ A, EvenQ (a e)) :
    EvenQ (∑ e ∈ A, a e) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using EvenQ.zero
  | @insert e A he ih =>
    rw [Finset.sum_insert he]
    exact (h e (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem whole_sum (A : Finset E) (a : E → ℚ) (h : ∀ e ∈ A, Whole (a e)) :
    Whole (∑ e ∈ A, a e) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert e A he ih =>
    obtain ⟨n,hn⟩ := h e (by simp)
    obtain ⟨m,hm⟩ := ih fun i hi => h i (by simp [hi])
    exact ⟨n+m, by rw [Finset.sum_insert he, hn, hm, Int.cast_add]⟩

structure Graph (V E : Type) where
  src : E → V
  dst : E → V

variable [Fintype E] (G : Graph V E)

def Graph.cut (X : V → Bool) := Finset.univ.filter (fun e => X (G.src e) ≠ X (G.dst e))
def Graph.dir (X : V → Bool) (e : E) : ℚ := if X (G.src e) then 1 else -1
def Balanced (a : E → ℚ) := ∀ X, ∑ e ∈ G.cut X, G.dir X e * a e = 0

def OddCuts (t : E → ℚ) :=
  ∀ X, ¬EvenQ ((G.cut X).card : ℚ) → 1 ≤ ∑ e ∈ G.cut X, t e

def Parity (a b : E → ℚ) :=
  ∀ X, EvenQ (∑ e ∈ G.cut X, (a e-b e))

def Join (a j : E → ℚ) := (∀ e, Bit (j e)) ∧ Parity G a j

def IsLP (f t : E → ℚ) := Balanced G f ∧ (∀ e, Feas (f e) (t e)) ∧ OddCuts G t

theorem even_cross {a : E → ℚ} (b : Balanced G a) (h : ∀ e, Whole (a e))
    (X : V → Bool) : EvenQ (∑ e ∈ G.cut X, a e) := by
  have h' := even_sum (G.cut X) (fun e => a e-G.dir X e*a e) (by
    intro e _
    obtain ⟨k,hk⟩ := h e
    simp only [Graph.dir]
    split
    · exact ⟨0,by simp⟩
    · exact ⟨k,by rw [hk]; ring⟩)
  rw [Finset.sum_sub_distrib, b X, sub_zero] at h'
  exact h'

/-- Formula (13), represented as an integer before casting into cut sums. -/
def copies (t g : ℚ) : ℤ :=
  if g ≤ 1 then min 23 (1+2*⌊21*t⌋) else 22 + ⌊g⌋ % 2

theorem copies_bounds {t g : ℚ} (ht : 0 ≤ t) :
    1 ≤ copies t g ∧ copies t g ≤ 23 := by
  have hh := Int.floor_nonneg.mpr (show 0 ≤ 21*t by linarith)
  unfold copies; split <;> omega

theorem copies_upper {t g : ℚ} (h : g ≤ 1) :
    (copies t g : ℚ) ≤ 1+42*t := by
  rw [copies, if_pos h]
  have hh := (Int.cast_le (R := ℚ)).mpr (min_le_right (23:ℤ) (1+2*⌊21*t⌋))
  push_cast at hh ⊢
  linarith [Int.floor_le (21*t)]

theorem few_copies {t g : ℚ} (ht : 0 ≤ t) (h : copies t g < 22) :
    g ≤ 1 ∧ 21*t < (copies t g : ℚ) ∧ EvenQ ((copies t g : ℚ)-1) := by
  unfold copies at *
  split at h
  next hg =>
    rw [if_pos hg, min_eq_right (by omega)]
    refine ⟨hg, ?_, ⌊21*t⌋, ?_⟩
    · have h0 : (0:ℚ) ≤ (⌊21*t⌋ : ℚ) :=
        by exact_mod_cast (Int.floor_nonneg.mpr (show (0:ℚ) ≤ 21*t by linarith))
      push_cast
      linarith [Int.lt_floor_add_one (21*t)]
    · push_cast; ring
  next => omega

theorem copies_parity {f t g : ℚ} (a : Feas f t) (b : Near f g) :
    EvenQ ((copies t g : ℚ)-miss g-g) := by
  rcases near_cases a b with h|h|h
  · rw [h.1, copies, if_pos (by norm_num : (0:ℚ) ≤ 1), miss, if_pos rfl]
    rcases le_total (23:ℤ) (1+2*⌊21*t⌋) with hh|hh
    · rw [min_eq_left hh]; exact ⟨11,by norm_num⟩
    · rw [min_eq_right hh]; exact ⟨⌊21*t⌋, by push_cast; ring⟩
  · rw [h, copies, if_pos le_rfl, miss, if_neg one_ne_zero]
    rcases le_total (23:ℤ) (1+2*⌊21*t⌋) with hh|hh
    · rw [min_eq_left hh]; exact ⟨11,by norm_num⟩
    · rw [min_eq_right hh]; exact ⟨⌊21*t⌋, by push_cast; ring⟩
  · obtain ⟨k,hk⟩ := b.1
    rw [copies, if_neg (by linarith [h.1]), miss, if_neg (by linarith [h.1]), hk,
        Int.floor_intCast, sub_zero]
    exact ⟨11-k/2, by exact_mod_cast (show 22+k%2-k = 2*(11-k/2) by omega)⟩

def cap (t g : E → ℚ) (e : E) : ℚ := copies (t e) (g e)
def Thick (m : E → ℚ) :=
  ∀ X, ¬EvenQ (∑ e ∈ G.cut X, m e) → 22 ≤ ∑ e ∈ G.cut X, m e

variable {f t g : E → ℚ}

theorem cap_parity (a : IsLP G f t) (b : Balanced G g) (d : ∀ e, Near (f e) (g e)) :
    Parity G (cap t g) (fun e => miss (g e)) := by
  intro X
  have h := even_sum (G.cut X) (fun e => cap t g e-miss (g e)-g e)
    (fun e _ => copies_parity (a.2.1 e) (d e))
  rw [Finset.sum_sub_distrib] at h
  simpa using h.add (even_cross G b (fun e => (d e).1) X)

/-- A short odd cut would project to an original odd cut with t-value < 1. -/
theorem auxiliary_cut (a : IsLP G f t) (g : E → ℚ) : Thick G (cap t g) := by
  intro X hodd
  by_contra! h
  have small (e) (he : e ∈ G.cut X) := by
    have h0 : ∀ i ∈ G.cut X, 0 ≤ cap t g i := by
      intro i _
      unfold cap
      exact_mod_cast (le_trans (by decide : (0:ℤ) ≤ 1) (copies_bounds (g := g i) (a.2.1 i).excess).1)
    have hl : ((copies (t e) (g e)):ℚ) < 22 := (Finset.single_le_sum h0 he).trans_lt h
    exact few_copies (a.2.1 e).excess (g := g e) (by exact_mod_cast hl)
  have horig : ¬EvenQ ((G.cut X).card : ℚ) := by
    intro he
    have hm := even_sum (G.cut X) (fun e => cap t g e - 1) (fun i hi => (small i hi).2.2)
    rw [Finset.sum_sub_distrib] at hm
    apply hodd
    simpa using hm.add he
  have hne : (G.cut X).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hodd
    exact hodd EvenQ.zero
  have hs : (∑ e ∈ G.cut X, 21*t e) < ∑ e ∈ G.cut X, cap t g e :=
    Finset.sum_lt_sum_of_nonempty hne fun i hi => (small i hi).2.1
  rw [← Finset.mul_sum] at hs
  obtain ⟨k,hk⟩ := whole_sum (G.cut X) (cap t g) (fun i _ => ⟨copies (t i) (g i), rfl⟩)
  have h1 : (21:ℤ) < k := by
    exact_mod_cast (show (21:ℚ) < k by linarith [a.2.2 X horig])
  have h2 : k < (22:ℤ) := by
    exact_mod_cast (show (k:ℚ) < 22 by linarith)
  omega

theorem size_bound (a : IsLP G f t) (g : E → ℚ) :
    ∑ e, copies (t e) (g e) ≤ 23 * (Fintype.card E : ℤ) := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun e => copies (t e) (g e)) 23
    (fun i _ => (copies_bounds (a.2.1 i).excess).2)
  simpa [nsmul_eq_mul, mul_comm] using h
end WPP
