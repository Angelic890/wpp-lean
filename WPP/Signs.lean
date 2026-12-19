import WPP.Base

/-! Uniform signs are actual functions on a finite index set. All means are exact. -/
namespace WPP

structure Law (ι : Type) [Fintype ι] where
  p : ι → ℚ
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1

namespace Law
variable {ι : Type} [Fintype ι] (P : Law ι)

def ev (x : ι → ℚ) : ℚ := ∑ i, P.p i * x i

theorem mono {x y : ι → ℚ} (h : ∀ i, x i ≤ y i) : P.ev x ≤ P.ev y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.pos i).le

@[simp] theorem const (a : ℚ) : P.ev (fun _ => a) = a := by
  rw [ev, ← Finset.sum_mul, P.total, one_mul]

theorem lower {x : ι → ℚ} {a : ℚ} (h : ∀ i, a ≤ x i) : a ≤ P.ev x :=
  (P.const a) ▸ P.mono (x := fun _ => a) h

theorem add (x y : ι → ℚ) :
    P.ev (fun i => x i + y i) = P.ev x + P.ev y := by
  simp only [ev, mul_add, Finset.sum_add_distrib]

theorem sub (x y : ι → ℚ) :
    P.ev (fun i => x i - y i) = P.ev x - P.ev y := by
  simp only [ev, mul_sub, Finset.sum_sub_distrib]

theorem scale (a : ℚ) (x : ι → ℚ) :
    P.ev (fun i => a * x i) = a * P.ev x := by
  simp only [ev, Finset.mul_sum, mul_left_comm a]

theorem sum {E : Type} [Fintype E] (x : ι → E → ℚ) :
    P.ev (fun i => ∑ e, x i e) = ∑ e, P.ev (fun i => x i e) := by
  simp only [ev, Finset.mul_sum]
  rw [Finset.sum_comm]

end Law

abbrev Signs (n : ℕ) := Fin n → Bool

theorem sign_count (n : ℕ) : Fintype.card (Signs n) = 2^n := by
  simp [Signs]

def fair (n : ℕ) : Law (Signs n) where
  p _ := 1 / 2^n
  pos _ := by positivity
  total := by
    rw [Finset.sum_const, Finset.card_univ, sign_count, nsmul_eq_mul]
    push_cast
    field_simp

theorem split_signs {n : ℕ} (x : Signs (n+1) → ℚ) :
    (fair (n+1)).ev x =
    ((fair n).ev (fun s => x (Fin.cons true s)) +
     (fair n).ev (fun s => x (Fin.cons false s))) / 2 := by
  simp only [Law.ev, fair, ← Finset.mul_sum]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp x,
    Fintype.sum_prod_type, Fintype.sum_bool]
  change 1 / (2:ℚ)^(n+1) *
    ((∑ s : Signs n, x (Fin.cons true s)) + ∑ s : Signs n, x (Fin.cons false s)) = _
  rw [pow_succ]
  ring

variable {n : ℕ}

def toss (z : Fin n → ℚ) (s : Signs n) : ℚ :=
  ∑ i, if s i then z i else -z i

def active (z : Fin n → ℚ) : ℕ :=
  ∑ i, if z i = 0 then 0 else 1

def UnitSteps (z : Fin n → ℚ) := ∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1

theorem toss_cons (z : Fin (n+1) → ℚ) (s : Signs n) (b : Bool) :
    toss z (Fin.cons b s) = (if b then z 0 else -z 0) + toss (fun i => z i.succ) s := by
  unfold toss
  rw [Fin.sum_univ_succ]
  simp

theorem centered (z : Fin n → ℚ) : (fair n).ev (toss z) = 0 := by
  induction n with
  | zero => simp [show toss z = fun _ => 0 by funext s; simp [toss]]
  | succ n ih =>
    rw [split_signs]
    simp only [toss_cons, Law.add, Law.const, ih]
    norm_num

theorem magnitude {z : Fin n → ℚ} (hz : UnitSteps z) (s : Signs n) :
    |toss z s| ≤ (active z : ℚ) := by
  unfold toss active
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rcases hz i with h|h|h <;> cases hb : s i <;> norm_num [h]

theorem active_le (z : Fin n → ℚ) : active z ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, (1:ℕ) := Finset.sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp

/-- Expected distance from zero of a walk starting at a rational point. -/
def dist : ℕ → ℚ → ℚ
  | 0, x => |x|
  | k+1, x => (dist k (x+1) + dist k (x + -1)) / 2

theorem distance {z : Fin n → ℚ} (hz : UnitSteps z) (x : ℚ) :
    (fair n).ev (fun s => |x + toss z s|) = dist (active z) x := by
  induction n generalizing x with
  | zero => simp [toss, active, dist]
  | succ n ih =>
    let y : Fin n → ℚ := fun i => z i.succ
    have hy : UnitSteps y := fun i => hz i.succ
    have ha : active z = (if z 0 = 0 then 0 else 1) + active y := by
      unfold active; rw [Fin.sum_univ_succ]
    rw [split_signs, ha]
    simp only [toss_cons, ← add_assoc, Bool.false_eq_true, if_false, if_true]
    rw [ih hy (x + z 0), ih hy (x + -z 0)]
    rcases hz 0 with h|h|h <;>
      norm_num [h, y, Nat.add_comm 1, dist]; ring

theorem symmetric (k : ℕ) (x : ℚ) : dist k (-x) = dist k x := by
  induction k generalizing x with
  | zero => simp [dist]
  | succ k ih =>
    rw [dist, dist, show -x + 1 = -(x + -1) by ring, show -x + -1 = -(x+1) by ring,
      ih, ih, add_comm]

theorem midpoint (k : ℕ) (x y : ℚ) :
    2 * dist k ((x+y)/2) ≤ dist k x + dist k y := by
  induction k generalizing x y with
  | zero =>
    simp only [dist, abs_div, abs_of_pos (by norm_num : (0:ℚ) < 2)]
    linarith [abs_add_le x y]
  | succ k ih =>
    simp only [dist]
    rw [show (x+y)/2 + 1 = ((x+1)+(y+1))/2 by ring,
        show (x+y)/2 + -1 = ((x + -1)+(y + -1))/2 by ring]
    linarith [ih (x+1) (y+1), ih (x + -1) (y + -1)]

def mass : ℕ → ℤ → ℕ
  | 0, j => j.natAbs
  | k+1, j => mass k (j+1) + mass k (j-1)

theorem mass_eq (k : ℕ) (j : ℤ) : dist k j = (mass k j : ℚ) / 2^k := by
  induction k generalizing j with
  | zero => simp [dist, mass]
  | succ k ih =>
    rw [dist, mass, ← Int.cast_one (R := ℚ), ← Int.cast_add, ← Int.cast_neg,
      ← Int.cast_add, ih, ih, sub_eq_add_neg j]
    rw [Nat.cast_add, pow_succ]
    ring

set_option maxHeartbeats 2000000 in
theorem signs_bound {k : ℕ} (hk : k ≤ 11) (x : ℚ) :
    (k : ℚ) * (63/256) ≤ dist k x := by
  have hm := midpoint k x (-x)
  rw [add_neg_cancel, zero_div, symmetric] at hm
  have h0 : (k : ℚ) * (63/256) ≤ dist k 0 := by
    have ht : ∀ j : Fin 12, j.val * 63 * 2^j.val ≤ 256 * mass j.val 0 := by
      decide +kernel
    have h := ht ⟨k, by omega⟩
    change k * 63 * 2^k ≤ 256 * mass k 0 at h
    have h' : (k:ℚ) * 63 * 2^k ≤ 256 * (mass k 0:ℚ) := by exact_mod_cast h
    rw [← Int.cast_zero (R := ℚ), mass_eq]
    apply (le_div_iff₀ (by positivity : 0 < (2:ℚ)^k)).mpr
    linarith
  linarith

theorem sign_gain {z : Fin n → ℚ} (hn : n ≤ 11) (hz : UnitSteps z) (x : ℚ) :
    (active z : ℚ) * (63/256) ≤ (fair n).ev (fun s => |x + toss z s|) := by
  rw [distance hz]
  exact signs_bound ((active_le z).trans hn) x
end WPP
