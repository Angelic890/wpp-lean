import WPP.Cap
namespace WPP

variable {E V : Type} [Fintype E] [Nonempty V] (G : Graph V E) (p : E → Price)

/-- Polynomial output length, for every feasible fractional solution, without
assuming any bound on its coordinates. The visit count excludes preprocessing. -/
theorem bounded_rounding (conn : Connected G) (ej : JoinProperty G) (ds : PackProperty G)
    (v : Plan E) (h : Relaxed G v) :
    ∃ (l : List (Arc E)) (f t : E → ℚ)
      (R : Run (switch G (negdir v.net)) (prices p (negdir v.net)) f t),
      Tour G l ∧ cost p l = R.output.cost (prices p (negdir v.net)) ∧
      cost p l ≤ (20923/14011)*v.cost p ∧
      l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      R.visits ≤ 2051*(Fintype.card E+1) := by
  let s := negdir v.net
  have eq : (original (switched s v.net) (extra v)).cost (prices p s) = v.cost p := by
    have hv : (fun e => 1+extra v e) = v.vol := by funext e; unfold extra; ring
    unfold original; rw [hv,swap_cost]
  obtain ⟨f,t,a,hc,hs⟩ := trim _ (prices p s) _ _ (normalize G h)
  obtain ⟨R⟩ := makeRun (join_switch G s ej) (pack_switch G s ds) a (prices p s)
  obtain ⟨l,hl,he,hlen⟩ := recover G conn p (valid_back G s R.bound.1)
  have heq := he.trans (back_cost p s R.output)
  refine ⟨l,f,t,R,hl,heq,?_,?_,R.search_bound⟩
  · exact heq.le.trans (R.ratio.trans
      (mul_le_mul_of_nonneg_left (hc.trans eq.le) (by norm_num)))
  · have hh := Finset.sum_le_card_nsmul Finset.univ R.output.vol
      (4*(Fintype.card E:ℚ)+4) (by intro e _; linarith [R.volume e,hs e])
    rw [nsmul_eq_mul,Finset.card_univ] at hh
    exact_mod_cast hlen.le.trans hh

theorem ratio_with_size (conn : Connected G) (ej : JoinProperty G) (ds : PackProperty G)
    (v : Plan E) (h : Relaxed G v) (opt : ∀ u, Relaxed G u → v.cost p ≤ u.cost p) :
    ∃ (l : List (Arc E)) (f t : E → ℚ)
      (R : Run (switch G (negdir v.net)) (prices p (negdir v.net)) f t),
      Tour G l ∧ cost p l = R.output.cost (prices p (negdir v.net)) ∧
      cost p l ≤ (20923/14011)*v.cost p ∧
      (∀ k, Tour G k → cost p l ≤ (20923/14011)*cost p k) ∧
      l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      R.visits ≤ 2051*(Fintype.card E+1) := by
  obtain ⟨l,f,t,R,hl,he,hc,hlen,hw⟩ := bounded_rounding G p conn ej ds v h
  refine ⟨l,f,t,R,hl,he,hc,?_,hlen,hw⟩
  intro k hk
  obtain ⟨w,hw',he'⟩ := tour_to_plan G p hk
  rw [← he']
  exact hc.trans (mul_le_mul_of_nonneg_left (opt _ (valid_relaxed G hw')) (by norm_num))

end WPP
