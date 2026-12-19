import WPP.Directional
/-! Entry point in the manuscript's directional variables. -/
namespace WPP.Paper
variable {V E : Type} [Fintype E] {G : Graph V E} {p : E → Price}

omit [Fintype E] in
theorem on_grid {x : Plan E} {D : ℕ} (h : Grid.OnGrid x D) (e : E) :
    Whole (2*D*plus x e) ∧ Whole (2*D*minus x e) ∧ Whole (D*extra x e) := by
  have hd : Whole D := ⟨D,by simp⟩
  refine ⟨?_,?_,?_⟩
  · convert (h.2 e).add (h.1 e) using 1; unfold plus; ring
  · convert (h.2 e).sub (h.1 e) using 1; unfold minus; ring
  · convert (h.2 e).sub hd using 1; unfold extra; ring

omit [Fintype E] in
theorem switched_grid {x : Plan E} {D : ℕ} (h : Grid.OnGrid x D) (e : E) :
    Whole (D * switched (negdir x.net) x.net e) := by
  unfold switched
  split
  · have hz : Whole 0 := ⟨0,by simp⟩
    convert hz.sub (h.1 e) using 1; ring
  · exact h.1 e

theorem integer_sign {z : Dir} (h : UnitSteps z) (s : S) : Whole (toss z s) := by
  apply whole_sum
  intro i _
  rcases h i with he|he|he <;> cases hh : s i <;> simp [he] <;>
    first | exact (show Whole 0 from ⟨0,by norm_num⟩) | exact (show Whole 1 from ⟨1,by norm_num⟩) | exact (show Whole (-1) from ⟨-1,by norm_num⟩)

theorem perturb_grid {f t : E → ℚ} (R : Run G p f t) {D : ℕ}
    (h : ∀ e, Whole (D * f e)) (r : Fin R.b.n × S) (e) :
    Whole (53*D*perturbFamily R.b R.z r e) := by
  have hh := (incidence G (z := R.z r.1) (R.pack r.1) (R.orient r.1) e).unit
  have hd : Whole D := ⟨D,by simp⟩
  have hu : Whole 12 := ⟨12,by norm_num⟩
  have hv : Whole 42 := ⟨42,by norm_num⟩
  have hp := (((hu.mul hd).mul (R.b.near r.1 e).1).add
    (hv.mul (h e))).add (hd.mul (integer_sign hh r.2))
  convert hp using 1; unfold perturbFamily perturb; ring

def Short (T : Trace G p) (D : ℕ) :=
  0 < D ∧ D ≤ 2^Grid.bits (Fintype.card E) ∧ Grid.OnGrid T.v D ∧
  (∀ e, Whole (2*D*plus T.v e) ∧ Whole (2*D*minus T.v e) ∧ Whole (D*extra T.v e)) ∧
  (∀ i, 0 < T.A.R.b.law.p i ∧ Whole (D*T.A.R.b.law.p i)) ∧
  (∀ r e, Whole (53*D*perturbFamily T.A.R.b T.A.R.z r e))

variable (G p) [Fintype V]
theorem short_trace : ∃ (T : Trace G p) (D : ℕ), Short T D := by
  obtain ⟨x,D,hx,ho,hs,hd,hb,hg⟩ := Grid.encoded_optimum G p
  obtain ⟨A⟩ := exact_exists _ (prices p (negdir x.net)) (normalize G hx)
  exact ⟨⟨x,hx,ho,hs,A⟩,D,hd,hb,hg,on_grid hg,fun i =>
    ⟨A.R.b.law.pos i,A.grid D ⟨D,by simp⟩ (switched_grid hg) i⟩,perturb_grid A.R (switched_grid hg)⟩

/-- All existential witnesses refer to a common execution trace. Deterministic
polynomial-time computation of the trace is a separate obligation. -/
theorem guarantee [DecidableEq V] [Nonempty V] (conn : Connected G) :
    ∃ (T : Trace G p) (D : ℕ) (l opt : List (Arc E)),
      Short T D ∧
      LP G (plus T.v) (minus T.v) (extra T.v) ∧
      (∀ a b t, LP G a b t → obj p (plus T.v) (minus T.v) ≤ obj p a b) ∧
      Tour G opt ∧ (∀ k, Tour G k → cost p opt ≤ cost p k) ∧
      Tour G l ∧ cost p l = T.result.cost p ∧
      14011*cost p l ≤ 20923*obj p (plus T.v) (minus T.v) - T.deficit ∧
      cost p l ≤ (20923/14011)*obj p (plus T.v) (minus T.v) ∧
      (20923/14011)*obj p (plus T.v) (minus T.v) ≤ (20923/14011)*cost p opt ∧
      (20923:ℚ)/14011 = 3/2 - 187/28022 ∧ (20923:ℚ)/14011 < 3/2 ∧
      l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      (pairs T.A.R.b.n).length ≤ 2048*(Fintype.card E+1) ∧
      (∀ i, (∑ e, cap (extra T.v) (T.A.R.b.pt i) e) ≤ 23*Fintype.card E) := by
  obtain ⟨T,D,ht⟩ := short_trace G p
  obtain ⟨h0,h1⟩ := optimum G p T
  obtain ⟨l,hl,he,hs,hb,hk,hlen⟩ := T.correct conn
  obtain ⟨opt,ho,hopt⟩ := tour_attained G p ⟨l,hl⟩
  refine ⟨T,D,l,opt,ht,h0,h1,ho,hopt,hl,he,?_,?_,?_,gap.1,gap.2,hlen,
    T.A.pair_count,T.A.copies_bound⟩
  · rwa [objective]
  · rwa [objective]
  · rw [objective]; exact hk opt ho
end WPP.Paper
