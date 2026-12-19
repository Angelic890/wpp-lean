import WPP.Algorithm
/-! The approximation inequality, including attainment on both sides. -/
namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E) (p : E → Price)

theorem scale_cost : ∃ D : ℚ, 0 < D ∧
    ∀ l : List (Arc E), ∃ n : ℕ, cost p l * D = n := by
  classical
  let d := fun a : Arc E => (fare p a).den
  let D := ∏ a, d a
  have hd : (0:ℚ) < D := by exact_mod_cast
    (show 0 < D from Finset.prod_pos fun a _ => Rat.den_pos _)
  have h (a : Arc E) : Whole (fare p a * D) := by
    let b := ∏ x ∈ Finset.univ.erase a, d x
    have eq : D = (fare p a).den * b := (Finset.mul_prod_erase _ d (Finset.mem_univ a)).symm
    refine ⟨(fare p a).num * b,?_⟩
    rw [eq,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num]; push_cast; rfl
  have wh (l : List (Arc E)) : Whole (cost p l * D) := by
    induction l with
    | nil => exact ⟨0,by simp [cost]⟩
    | cons a l ih =>
      rw [cost,total_cons,add_mul]; exact (h a).add ih
  refine ⟨D,hd,?_⟩
  intro l
  obtain ⟨k,hk⟩ := wh l
  have hp : 0 ≤ k := by exact_mod_cast
    (show (0:ℚ) ≤ k by rw [← hk]; exact mul_nonneg (Mixed.cost_pos _ _) hd.le)
  exact ⟨k.toNat,by rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hp).symm⟩

theorem tour_attained (hn : ∃ l, Tour G l) :
    ∃ l, Tour G l ∧ ∀ k, Tour G k → cost p l ≤ cost p k := by
  classical
  obtain ⟨D,hd,hs⟩ := scale_cost p
  let P := fun n : ℕ => ∃ l, Tour G l ∧ cost p l * D = n
  have ex : ∃ n, P n := by
    obtain ⟨l,hl⟩ := hn
    obtain ⟨n,h⟩ := hs l
    exact ⟨n,l,hl,h⟩
  obtain ⟨l,hl,h⟩ := Nat.find_spec ex
  refine ⟨l,hl,?_⟩
  intro k hk
  obtain ⟨n,he⟩ := hs k
  apply le_of_mul_le_mul_right _ hd
  rw [h,he]
  exact_mod_cast (Nat.find_min' ex (show P n from ⟨k,hk,he⟩))

variable [Fintype V] [Nonempty V]

/-- The returned walk is recovered from the actual selected plan. The
inequalities apply also to zero optimal value. No running time claim here. -/
theorem approximation (conn : Connected G) :
    ∃ (T : Trace G p) (l opt : List (Arc E)),
      Relaxed G T.v ∧ (∀ y, Relaxed G y → T.v.cost p ≤ y.cost p) ∧
      Tour G opt ∧ (∀ k, Tour G k → cost p opt ≤ cost p k) ∧
      Tour G l ∧ cost p l = T.result.cost p ∧
      14011*cost p l ≤ 20923*T.v.cost p - T.deficit ∧
      cost p l ≤ (20923/14011)*T.v.cost p ∧
      (20923/14011)*T.v.cost p ≤ (20923/14011)*cost p opt ∧
      (20923:ℚ)/14011 = 3/2 - 187/28022 ∧ (20923:ℚ)/14011 < 3/2 ∧
      l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      (pairs T.A.R.b.n).length ≤ 2048*(Fintype.card E+1) := by
  obtain ⟨T⟩ := trace_exists G p
  obtain ⟨l,hl,he,hs,hb,hk,hlen⟩ := T.correct conn
  obtain ⟨opt,ho,hopt⟩ := tour_attained G p ⟨l,hl⟩
  exact ⟨T,l,opt,T.feasible,T.optimal,ho,hopt,hl,he,hs,hb,hk opt ho,
    gap.1,gap.2,hlen,T.A.pair_count⟩

theorem mixed (conn : Connected G) (arc : E → Bool) (known : List (Arc E))
    (ht : Tour G known) (ha : Mixed.Allowed arc known) :
    ∃ l, Tour G l ∧ Mixed.Allowed arc l ∧ l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      ∀ k, Tour G k → Mixed.Allowed arc k → cost p l ≤ (20923/14011)*cost p k :=
  mixed_of_joins G p conn (J.join_property G) (DS.pack_property G) arc known ht ha
end WPP
