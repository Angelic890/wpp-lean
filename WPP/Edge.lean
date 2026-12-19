import WPP.Signs
namespace WPP

/-- Costs are in the reference direction and the reverse direction. -/
structure Price where
  a : ℚ
  b : ℚ
  ha : 0 ≤ a
  hb : 0 ≤ b

def Price.c (p : Price) := (p.a + p.b) / 2

theorem Price.nonneg (p : Price) : 0 ≤ p.c := by
  unfold Price.c; linarith [p.ha, p.hb]

def u (f : ℚ) := max (1-f) 0
def q (f t : ℚ) := 1+t-f-u f
def miss (g : ℚ) : ℚ := if g = 0 then 1 else 0
def ψ (x : ℚ) := |x| + 2 * max (1-|x|) 0 - x
def φ (p : Price) (x : ℚ) := p.a*x + p.c * ψ x
def charge (p : Price) (f r : ℚ) := p.a*f + p.c*(r-f)
def ell (p : Price) (f : ℚ) := p.c*(2*u f - u f ^ 2)

structure Feas (f t : ℚ) : Prop where
  flow : 0 ≤ f
  excess : 0 ≤ t
  size : f ≤ 1 + t

/-- A rounded coordinate lies strictly less than one unit from the input. -/
def Near (f g : ℚ) : Prop := (∃ k : ℤ, g = k) ∧ |f-g| < 1

theorem near_cases {f t g : ℚ} (a : Feas f t) (b : Near f g) :
    (g = 0 ∧ f < 1) ∨ g = 1 ∨ (2 ≤ g ∧ 1 ≤ f) := by
  obtain ⟨⟨k,rfl⟩, h⟩ := b
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have h' : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℚ) < k by linarith [a.flow])
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with e|e|e
  · left; subst k; simp only [Int.cast_zero] at hu ⊢; exact ⟨trivial, by linarith⟩
  · right; left; simp [e]
  · have he : (2:ℚ) ≤ k := by exact_mod_cast e
    right; right; exact ⟨he, by linarith⟩

theorem slack {f t : ℚ} (a : Feas f t) : 0 ≤ u f ∧ u f ≤ 1 ∧ 0 ≤ q f t := by
  unfold q u
  rcases le_total (1-f) 0 with h|h
  · rw [max_eq_right h]; exact ⟨le_rfl, by norm_num, by linarith [a.size]⟩
  · rw [max_eq_left h]; exact ⟨h, by linarith [a.flow], by linarith [a.excess]⟩

theorem first_edge {f t g : ℚ} (p : Price) (a : Feas f t) (b : Near f g) :
    φ p g = p.a*g + (2*p.c)*miss g := by
  unfold φ ψ miss
  rcases near_cases a b with ⟨rfl,_⟩ | rfl | ⟨h,_⟩
  · norm_num; ring
  · norm_num
  · rw [abs_of_pos (by linarith), max_eq_right (by linarith), if_neg (by linarith)]
    ring

theorem join_weight {f t : ℚ} (p : Price) (a : Feas f t) :
    0 ≤ ell p f ∧ ell p f * t ≤ p.c*q f t := by
  obtain ⟨hu,hl,hq⟩ := slack a
  constructor
  · exact mul_nonneg p.nonneg (by nlinarith)
  by_cases h : f ≤ 1
  · have hq' : q f t = t := by unfold q u; rw [max_eq_left (by linarith)]; ring
    rw [hq']; exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right p.nonneg (by nlinarith [sq_nonneg (1-u f)])) a.excess
  · have hu' : u f = 0 := max_eq_right (by linarith)
    simpa [ell, hu'] using mul_nonneg p.nonneg hq

theorem second_edge {f j : ℚ} (p : Price) (bj : j = 0 ∨ j = 1) :
    charge p (2*f) (max (1+j) (2*f)) ≤
      2*(p.a*f)+p.c*(u f)^2 + ell p f*j := by
  have h : max (1+j) (2*f) - 2*f ≤ u f ^2 + (2*u f-u f ^2)*j := by
    rw [sub_le_iff_le_add, max_le_iff]
    rcases bj with rfl|rfl
    · constructor
      · unfold u
        rcases le_total (1-f) 0 with h|h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith [sq_nonneg f]
      · nlinarith [sq_nonneg (u f)]
    · constructor <;> linarith [show 1-f ≤ u f from le_max_left _ _,
                                  show 0 ≤ u f from le_max_right _ _]
  unfold charge ell
  linarith only [mul_le_mul_of_nonneg_left h p.nonneg]

abbrev S := Signs 11
abbrev Dir := Fin 11 → ℚ
def perturb (f g : ℚ) (z : Dir) (s : S) :=
  (12*g+42*f+toss z s)/53

/-- Edge incidence conditions, deduced from the packing in Graph. -/
structure Exposure (t g : ℚ) (z : Dir) : Prop where
  unit : UnitSteps z
  zero : g = 0 → 10-42*t ≤ (active z : ℚ)
  one : g = 1 → (active z : ℚ) ≤ 1+42*t

theorem perturb_mean (f g : ℚ) (z : Dir) :
    (fair 11).ev (perturb f g z) = (12/53)*g+(42/53)*f := by
  have h : perturb f g z = fun s => (1/53)*((12*g+42*f)+toss z s) := by
    funext s; unfold perturb; ring
  rw [h, Law.scale, Law.add, Law.const, centered]
  ring

theorem zero_edge {f t : ℚ} {z : Dir} (a : Feas f t) (hf : f < 1)
    (b : Exposure t 0 z) :
    (fair 11).ev (fun s => ψ (perturb f 0 z s)) ≤
      2-(42/53)*f-315/6784+(42/53)*(315/128)/10*q f t := by
  have hab (s : S) : |perturb f 0 z s| ≤ 1 := by
    have hm : (active z : ℚ) ≤ 11 := by exact_mod_cast active_le z
    obtain ⟨h1,h2⟩ := abs_le.mp (magnitude b.unit s)
    unfold perturb
    rw [abs_le]; constructor <;> linarith [a.flow]
  have he : (fun s => ψ (perturb f 0 z s)) =
      fun s => (2 - (1/53)*|42*f + toss z s|) - perturb f 0 z s := by
    funext s
    unfold ψ
    rw [max_eq_left (sub_nonneg.mpr (hab s))]
    unfold perturb
    rw [abs_div, abs_of_pos (by norm_num : (0:ℚ)<53), mul_zero, zero_add]
    ring
  have hq : q f t = t := by unfold q u; rw [max_eq_left (by linarith)]; ring
  rw [he, Law.sub, Law.sub, Law.const, Law.scale, perturb_mean, hq]
  linarith only [sign_gain le_rfl b.unit (42*f), b.zero rfl]

theorem pos_edge {f t g : ℚ} {z : Dir} (a : Feas f t) (d : Near f g)
    (b : Exposure t g z) (hg : g ≠ 0) (s : S) :
    ψ (perturb f g z s) ≤ 2*(42/53)*(u f+q f t) := by
  have hm : (active z : ℚ) ≤ 11 := by exact_mod_cast active_le z
  have hl := (abs_le.mp (magnitude b.unit s)).1
  have h1 : 1 ≤ g := by
    rcases near_cases a d with h|h|h
    · exact (hg h.1).elim
    · exact h.ge
    · linarith [h.1]
  have hp : 0 < perturb f g z s := by unfold perturb; linarith [a.flow]
  obtain ⟨hu,_,hq⟩ := slack a
  have h2 : 1 - perturb f g z s ≤ (42/53)*(u f+q f t) := by
    unfold perturb
    rcases near_cases a d with h|h|h
    · exact (hg h.1).elim
    · unfold q; linarith [b.one h]
    · linarith [h.1,h.2]
  unfold ψ
  rw [abs_of_pos hp]
  have hm' := max_le h2 (show 0 ≤ 42/53*(u f+q f t) by linarith)
  linarith

def bonus (f : ℚ) := 2-(42/53)*f-315/6784-2*(42/53)*u f
def envelope (f t g : ℚ) := 2*(42/53)*(u f+q f t) + bonus f * miss g

theorem third_edge {f t g : ℚ} {z : Dir} (p : Price)
    (a : Feas f t) (d : Near f g) (b : Exposure t g z) :
    (fair 11).ev (fun s => φ p (perturb f g z s)) ≤
    p.a*((12/53)*g+(42/53)*f)+p.c*envelope f t g := by
  have bound : (fair 11).ev (fun s => ψ (perturb f g z s)) ≤ envelope f t g := by
    by_cases hg : g = 0
    · subst g
      have hf : f < 1 := by simpa using (abs_lt.mp d.2).2
      simp only [envelope, bonus, miss, if_true]
      linarith [zero_edge a hf b, (slack a).2.2]
    · simp only [envelope, miss, if_neg hg, mul_zero, add_zero]
      exact ((fair 11).mono (y := fun _ => 2*(42/53)*(u f+q f t))
        (pos_edge a d b hg)).trans_eq ((fair 11).const _)
  unfold φ
  rw [Law.add, Law.scale, Law.scale, perturb_mean]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound p.nonneg)
end WPP
