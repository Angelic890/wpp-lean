import WPP.JoinTheorem

namespace WPP
variable {V E : Type} [Fintype V] [Fintype E] [Nonempty V]
theorem approximation_of_packing (G : Graph V E) (p : E → Price) (c : Connected G)
    (ds : PackProperty G) :
    ∃ (v : Plan E) (l : List (Arc E)) (f t : E → ℚ)
      (R : Run (switch G (negdir v.net)) (prices p (negdir v.net)) f t),
      Relaxed G v ∧ (∀ y, Relaxed G y → v.cost p ≤ y.cost p) ∧
      Tour G l ∧ cost p l = R.output.cost (prices p (negdir v.net)) ∧
      cost p l ≤ (20923/14011)*v.cost p ∧
      (∀ k, Tour G k → cost p l ≤ (20923/14011)*cost p k) ∧
      l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      R.visits ≤ 2051*(Fintype.card E+1) :=
  approximation_of_joins G p c (J.join_property G) ds
end WPP
