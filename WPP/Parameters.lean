import WPP.Signs
/-! The arithmetic optimization in Appendix C, starting from its recurrence. -/
namespace WPP.Parameters
def K : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n+2 => K (n+1) + K (n+1) / (2*((n:ℚ)+1))

def delta (j : ℕ) := (K j - 1)/(2*(20*(j:ℚ)+7+K j))

theorem succ {j : ℕ} (h : 1 ≤ j) : K (j+1) = K j + K j / (2*j) := by
  cases j with
  | zero => omega
  | succ i => rw [K,Nat.cast_succ]

theorem five : K 5 = 315/128 ∧ delta 5 = 187/28022 := by
  norm_num [K,delta]

theorem tail_lower (j : ℕ) (h : 5 ≤ j) : 315/128 ≤ K j := by
  induction j, h using Nat.le_induction with
  | base => exact five.1.ge
  | succ j h ih =>
    rw [succ (by omega : 1 ≤ j)]
    linarith [div_nonneg (show 0 ≤ K j by linarith) (show (0:ℚ) ≤ 2*j by positivity)]

theorem decreasing (j : ℕ) (h : 5 ≤ j) : delta (j+1) < delta j := by
  have k := tail_lower j h
  have k' := tail_lower (j+1) (by omega)
  have s : (5:ℚ) ≤ j := by exact_mod_cast h
  unfold delta
  rw [Nat.cast_succ,div_lt_div_iff₀ (by linarith) (by linarith)]
  rw [succ (by omega : 1 ≤ j)]
  have hd : K j / (2*j) * (2*j) = K j := div_mul_cancel₀ _ (by linarith)
  have hi : K j / (2*j) ≤ K j / 10 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  linarith only [hd,hi,k]

theorem optimal (j : ℕ) (h : 1 ≤ j) (hne : j ≠ 5) : delta j < delta 5 := by
  by_cases hlow : j ≤ 4
  · interval_cases j <;> norm_num [delta,K]
  have hhigh : 6 ≤ j := by omega
  clear h hne hlow
  induction j,hhigh using Nat.le_induction with
  | base => exact decreasing 5 le_rfl
  | succ j h ih => exact (decreasing j (by omega)).trans ih
end WPP.Parameters
