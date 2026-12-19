import WPP.Edge

namespace WPP
variable {I : Type} [Fintype I] {P : Law I}
variable {f t : ℚ} {g : I → ℚ} {z : I → Dir}

theorem marginal (a : Feas f t) (d : ∀ i, Near f (g i)) (m : P.ev g = f) :
    P.ev (fun i => miss (g i)) = u f := by
  by_cases h : f < 1
  · have e : (fun i => miss (g i)) = fun i => 1 - g i := by
      funext i
      rcases near_cases a (d i) with hi|hi|hi
      · simp [miss, hi.1]
      · simp [miss, hi]
      · linarith [hi.2]
    rw [e, Law.sub, Law.const, m, u, max_eq_left (by linarith)]
  · have e : (fun i => miss (g i)) = fun _ => 0 := by
      funext i; apply if_neg
      intro hi; have hh := (abs_lt.mp (d i).2).2
      linarith
    rw [e, Law.const, u, max_eq_right (by linarith)]

def B₁ (p : Price) (f : ℚ) := p.a*f + (2*p.c)*u f
def B₂ (p : Price) (f t : ℚ) := 2*(p.a*f)+p.c*u f^2+p.c*q f t
def B₃ (p : Price) (f t : ℚ) :=
  (54/53)*(p.a*f)+p.c*((2-315/6784)*u f+(42/53)*u f*(1-u f)+2*(42/53)*q f t)

theorem avg_first (p : Price) (a : Feas f t) (d : ∀ i, Near f (g i))
    (m : P.ev g = f) : P.ev (fun i => φ p (g i)) = B₁ p f := by
  simp only [fun i => first_edge p a (d i)]
  rw [Law.add, Law.scale, Law.scale, marginal a d m, m, B₁]

theorem avg_third (p : Price) (a : Feas f t) (d : ∀ i, Near f (g i))
    (m : P.ev g = f) (b : ∀ i, Exposure t (g i) (z i)) :
    P.ev (fun i => (fair 11).ev (fun s => φ p (perturb f (g i) (z i) s))) ≤ B₃ p f t := by
  refine (P.mono (fun i => third_edge p a (d i) (b i))).trans_eq ?_
  have h : u f * f = u f * (1-u f) := by
    unfold u
    rcases le_total (1-f) 0 with hf|hf
    · rw [max_eq_right hf]; ring
    · rw [max_eq_left hf]; ring
  unfold envelope
  rw [Law.add, Law.scale, Law.add, Law.scale, Law.const, m,
      Law.scale, Law.add, Law.const, Law.scale, marginal a d m]
  unfold bonus B₃
  linear_combination -42/53 * p.c * h

def loss (p : Price) (f t : ℚ) := 1408 * (p.c*u f*(1-u f)) + 3387 * (p.c*q f t)

theorem loss_nonneg (p : Price) (a : Feas f t) : 0 ≤ loss p f t := by
  obtain ⟨hu,h1,hq⟩ := slack a
  have hc := p.nonneg
  have h2 := sub_nonneg.mpr h1
  unfold loss; positivity

theorem identity (p : Price) (f t : ℚ) :
    443*B₁ p f+6784*B₂ p f t+6784*B₃ p f t =
    20923*charge p f (1+t) - loss p f t := by
  unfold B₁ B₂ B₃ charge loss q; ring

theorem gap : (20923:ℚ)/14011 = 3/2-187/28022 ∧ (20923:ℚ)/14011 < 3/2 := by
  norm_num

variable {E : Type} [Fintype E]

/-- The first two candidates already suffice away from the common tight case. -/
theorem first_two (p : E → Price) (x y : E → ℚ) (c₁ c₂ : ℚ)
    (h₁ : c₁ ≤ ∑ e, B₁ (p e) (x e))
    (h₂ : c₂ ≤ ∑ e, B₂ (p e) (x e) (y e)) :
    min c₁ c₂ ≤ (3/2) * (∑ e, charge (p e) (x e) (1+y e)) -
      (1/2)*(∑ e, (p e).c*u (x e)*(1-u (x e))) - ∑ e, (p e).c*q (x e) (y e) := by
  have he : (∑ e, B₁ (p e) (x e)) + (∑ e, B₂ (p e) (x e) (y e)) =
      3*(∑ e, charge (p e) (x e) (1+y e)) -
      (∑ e, (p e).c*u (x e)*(1-u (x e))) - 2*∑ e, (p e).c*q (x e) (y e) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold B₁ B₂ charge q; ring
  linarith only [he, h₁, h₂, min_le_left c₁ c₂, min_le_right c₁ c₂]

theorem weighted (p : E → Price) (x y : E → ℚ) (c : ℚ)
    (h₁ : c ≤ ∑ e, B₁ (p e) (x e))
    (h₂ : c ≤ ∑ e, B₂ (p e) (x e) (y e))
    (h₃ : c ≤ ∑ e, B₃ (p e) (x e) (y e)) :
    14011*c ≤ 20923*(∑ e, charge (p e) (x e) (1+y e)) -
                  ∑ e, loss (p e) (x e) (y e) := by
  have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset E)) rfl
    (fun e _ => identity (p e) (x e) (y e))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at eq
  linarith only [eq, h₁, h₂, h₃]

end WPP
