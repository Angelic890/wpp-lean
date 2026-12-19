import WPP.LP
import WPP.Mixed
/-! Main statements for finite graphs. The only combinatorial inputs in
approximation_of_joins are JoinProperty and PackProperty. The statements are
existence and output guarantees, not binary running-time theorems. -/
namespace WPP
variable {V E : Type} [Fintype E] [Fintype V] [Nonempty V] (G : Graph V E)
  (p : E → Price)

/-- All inequalities refer to the same returned tour and one common LP optimum. -/
theorem approximation_of_joins (conn : Connected G)
    (ej : JoinProperty G) (ds : PackProperty G) :
    ∃ (v : Plan E) (l : List (Arc E)) (f t : E → ℚ)
      (R : Run (switch G (negdir v.net)) (prices p (negdir v.net)) f t),
      Relaxed G v ∧ (∀ y, Relaxed G y → v.cost p ≤ y.cost p) ∧
      Tour G l ∧ cost p l = R.output.cost (prices p (negdir v.net)) ∧
      cost p l ≤ (20923/14011)*v.cost p ∧
      (∀ k, Tour G k → cost p l ≤ (20923/14011)*cost p k) ∧
      l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      R.visits ≤ 2051*(Fintype.card E+1) := by
  classical
  obtain ⟨v,hv,ho⟩ := lp_attained G p
  obtain ⟨l,f,t,R,hr⟩ := ratio_with_size G p conn ej ds v hv ho
  exact ⟨v,l,f,t,R,hv,ho,hr⟩

theorem mixed_of_joins (conn : Connected G) (ej : JoinProperty G) (ds : PackProperty G)
    (arc : E → Bool) (known : List (Arc E)) (ht : Tour G known) (ha : Mixed.Allowed arc known) :
    ∃ l, Tour G l ∧ Mixed.Allowed arc l ∧ l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      ∀ k, Tour G k → Mixed.Allowed arc k → cost p l ≤ (20923/14011)*cost p k := by
  classical
  obtain ⟨v,hv,ho⟩ := lp_attained G (Mixed.penalty p arc (cost p known) (Mixed.cost_pos p known))
  exact Mixed.transfer G conn ej ds p arc known ht ha v hv ho

/-- Integral recovery of a fractional optimum for the Eulerian special case
uses neither of the two join properties. -/
theorem eulerian_exact (conn : Connected G) (even : EvenGraph G (fun _ => 1)) :
    ∃ l, Tour G l ∧ ∀ y, Relaxed G y → cost p l ≤ y.cost p := by
  classical
  obtain ⟨v,hv,ho⟩ := lp_attained G p
  let s := negdir v.net
  let x := switched s v.net
  have he : EvenGraph (switch G s) (fun _ => 1) := by simpa only [EvenGraph,cut_switch] using even
  have hx : ∀ e, 0 ≤ x e := fun e => ((normalize G hv).2.1 e).flow
  have hu (e) : max 1 (x e) ≤ v.vol e := by
    unfold x s; rw [positive_net]; exact max_le (hv.2.1 e).1 (hv.2.1 e).2
  obtain ⟨w,hw,_,hc⟩ := double_round _ (integral_flow_decomposition _) (prices p s)
    (r := fun _ => 1) (fun _ => ⟨1,by norm_num⟩) (fun _ => le_rfl) he
    (bal_switch G s hv.1) hx
  obtain ⟨l,hl,hcost,_⟩ := recover G conn p (valid_back G s hw)
  refine ⟨l,hl,fun y hy => ?_⟩
  rw [hcost,back_cost]
  apply le_trans _ (ho y hy)
  have eq : Plan.cost (prices p s) ⟨x,v.vol⟩ = v.cost p := swap_cost p s _ _
  rw [← eq]
  refine hc.trans (Finset.sum_le_sum ?_)
  intro e _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub (hu e) le_rfl) (prices p s e).nonneg)
end WPP
