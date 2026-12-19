import WPP
/-! Main result first. Earlier conditional lemmas below expose the reduction. -/
#check WPP.Paper.guarantee
#print axioms WPP.Paper.guarantee
#check WPP.IntSearch.dispatch
#print axioms WPP.IntSearch.dispatch
#print axioms WPP.IntSearch.score_eq
#print axioms WPP.IntSearch.choose_spec
#print WPP.Paper.LP
#print WPP.Paper.obj
#print WPP.Paper.Short
#print WPP.Grid.bits
#print axioms WPP.Paper.model_iff
#print axioms WPP.Grid.encoded_optimum
#print axioms WPP.Paper.short_trace
#print axioms WPP.Exact.first_min
#print axioms WPP.Exact.pair_min
#print axioms WPP.Exact.best
#check WPP.approximation
#print axioms WPP.approximation
#check WPP.Trace.correct
#print axioms WPP.Trace.correct
#print WPP.Trace
#print WPP.Exact
#print WPP.AugFeasible
#print WPP.BoxMin
#print WPP.Connected
#print WPP.Price
#print axioms WPP.DS.pack_property
#print axioms WPP.DS.paint
#print axioms WPP.small_lp
#print axioms WPP.integral_aug
#print axioms WPP.box_min
#print axioms WPP.Exact.strong
#print axioms WPP.trace_exists
#print axioms WPP.tour_attained
#print axioms WPP.mixed
open WPP
namespace Review
variable {E V : Type} [Fintype E] [Nonempty V]

/-- The mathematical reduction for every feasible LP solution, of either sign. -/
theorem relative (G : Graph V E) (p : E → Price) (c : Connected G)
    (ej : JoinProperty G) (ds : PackProperty G) (v : Plan E) (hv : Relaxed G v) :
    ∃ (l : List (Arc E)) (f t : E → ℚ)
      (R : Run (switch G (negdir v.net)) (prices p (negdir v.net)) f t),
      Tour G l ∧ cost p l = R.output.cost (prices p (negdir v.net)) ∧
      cost p l ≤ (20923/14011)*v.cost p ∧
      l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      R.visits ≤ 2051*(Fintype.card E+1) :=
  WPP.bounded_rounding G p c ej ds v hv

/-- LP-relative and tour-relative inequalities hold for one and the same walk.
A visit here is one candidate in a search list, not a binary machine step. -/
theorem conditional (G : Graph V E) (p : E → Price) (c : Connected G)
    (ej : JoinProperty G) (ds : PackProperty G) (v : Plan E) (hv : Relaxed G v)
    (op : ∀ u, Relaxed G u → v.cost p ≤ u.cost p) :
    ∃ (l : List (Arc E)) (f t : E → ℚ)
      (R : Run (switch G (negdir v.net)) (prices p (negdir v.net)) f t),
      Tour G l ∧ cost p l = R.output.cost (prices p (negdir v.net)) ∧
      cost p l ≤ (20923/14011)*v.cost p ∧
      (∀ k, Tour G k → cost p l ≤ (20923/14011)*cost p k) ∧
      l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      R.visits ≤ 2051*(Fintype.card E+1) :=
  WPP.ratio_with_size G p c ej ds v hv op

/-- Instance-specific guarantee. The caller supplies the certified run and dual.
It is not asserted here that a polynomial algorithm supplies them. -/
theorem given_data (G : Graph V E) (p : E → Price) (c : Connected G)
    (f t : E → ℚ) (R : Run G p f t) (D : Dual V E) (hd : D.Feasible G p)
    (h : (original f t).cost p ≤ D.objective)
    (small : ∀ e, f e ≤ 4*(Fintype.card E:ℚ)) :
    ∃ l, Tour G l ∧ cost p l = R.output.cost p ∧
      cost p l ≤ (20923/14011)*(original f t).cost p ∧
      (∀ v, Relaxed G v → (original f t).cost p ≤ v.cost p) ∧
      (∀ k, Tour G k → cost p l ≤ (20923/14011)*cost p k) ∧
      l.length ≤ Fintype.card E*(8*Fintype.card E+4) ∧
      R.visits ≤ 2051*(Fintype.card E+1) :=
  WPP.certified c R D hd h small
end Review

#print WPP.Tour
#print WPP.Walk
#print WPP.Relaxed
#print WPP.JoinProperty
#print WPP.PackProperty
#print WPP.Run
#check WPP.approximation_of_packing
#print axioms WPP.approximation_of_packing
#print axioms WPP.J.join_property
#check WPP.approximation_of_joins
#print axioms WPP.approximation_of_joins
#print axioms WPP.lp_attained
#print axioms WPP.split_flow
#print axioms WPP.eulerian_exact
#print axioms WPP.mixed_of_joins
#check Review.relative
#check Review.conditional
#check Review.given_data
#check WPP.gap
#print axioms Review.relative
#print axioms Review.conditional
#print axioms Review.given_data
#print axioms WPP.Run.bound
#print axioms WPP.auxiliary_cut
#print axioms WPP.integral_flow_decomposition
#print axioms WPP.sign_gain
#print axioms WPP.avg_third
#print axioms WPP.recover
#print axioms WPP.tour_to_plan
#print axioms WPP.Parameters.optimal
#print axioms WPP.Mixed.transfer
#print axioms WPP.Example.primal
#print axioms WPP.Example.lp_four
#print axioms WPP.Example.candidate_tours
#print axioms WPP.Example.candidate_costs
#print axioms WPP.Example.doubled_lower
#print axioms WPP.Example.optimum
