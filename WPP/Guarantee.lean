import WPP.Dual
import WPP.Length
namespace WPP
variable {V E : Type} [Fintype E] [Nonempty V]
variable {G : Graph V E} {p : E → Price} {f t : E → ℚ}

/-- This theorem recovers a walk for the very plan selected by the four scans.
The input need only be feasible for the LP-relative rounding estimate. -/
theorem Run.circuit (conn : Connected G) (R : Run G p f t) :
    ∃ l, Tour G l ∧ cost p l = R.output.cost p ∧
      cost p l ≤ (20923/14011)*(original f t).cost p ∧
      (l.length:ℚ) ≤ ∑ e, (2*f e+4) := by
  obtain ⟨l,h,he,hlen⟩ := recover G conn p R.bound.1
  exact ⟨l,h,he,he.le.trans R.ratio,hlen.le.trans
    (Finset.sum_le_sum (fun e _ => R.volume e))⟩

/-- Certificate formulation. No global packing, matching, integrality, or LP
duality theorem is assumed. A trace and a matching dual are required inputs. -/
theorem certified (conn : Connected G) (R : Run G p f t)
    (D : Dual V E) (hd : D.Feasible G p) (matchCost : (original f t).cost p ≤ D.objective)
    (small : ∀ e, f e ≤ 4*(Fintype.card E:ℚ)) :
    ∃ l, Tour G l ∧ cost p l = R.output.cost p ∧
      cost p l ≤ (20923/14011)*(original f t).cost p ∧
      (∀ v, Relaxed G v → (original f t).cost p ≤ v.cost p) ∧
      (∀ k, Tour G k → cost p l ≤ (20923/14011)*cost p k) ∧
      l.length ≤ Fintype.card E*(8*Fintype.card E+4) ∧
      R.visits ≤ 2051*(Fintype.card E+1) := by
  have opt (v) (h : Relaxed G v) := matchCost.trans (D.weak G p hd h)
  obtain ⟨l,h,he,hlen⟩ := recover G conn p R.bound.1
  have hc := he.le.trans R.ratio
  refine ⟨l,h,he,hc,opt,?_,?_,R.search_bound⟩
  · intro k hk
    obtain ⟨w,hw,hw'⟩ := tour_to_plan G p hk
    rw [← hw']
    exact hc.trans (mul_le_mul_of_nonneg_left (opt w (valid_relaxed G hw)) (by norm_num))
  · exact_mod_cast hlen.le.trans (R.size small)

/-- A relative rounding theorem conditional on two graph-theoretic statements.
This does not assert polynomial-time generation of the record. -/
theorem conditional_rounding (conn : Connected G)
    (ej : JoinProperty G) (ds : PackProperty G) (p : E → Price) (a : IsLP G f t) :
    ∃ (R : Run G p f t) (l : List (Arc E)), Tour G l ∧ cost p l = R.output.cost p ∧
      cost p l ≤ (20923/14011)*(original f t).cost p ∧
      (l.length:ℚ) ≤ ∑ e, (2*f e+4) ∧ R.visits ≤ 2051*(Fintype.card E+1) := by
  obtain ⟨R⟩ := makeRun ej ds a p
  obtain ⟨l,h,he,hc,hlen⟩ := R.circuit conn
  exact ⟨R,l,h,he,hc,hlen,R.search_bound⟩
end WPP
