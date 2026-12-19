import WPP.Move
namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E)

def prepend {n : ℕ} (P : Law (Fin n)) (τ : ℚ) (h : 0 < τ) : Law (Fin (n+1)) where
  p := Fin.cons (τ/(1+τ)) (fun i => (1/(1+τ))*P.p i)
  pos i := by
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; positivity
    | succ j => rw [Fin.cons_succ]; exact mul_pos (by positivity) (P.pos j)
  total := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,P.total]
    field_simp; ring

theorem prepend_ev {n : ℕ} (P : Law (Fin n)) (τ : ℚ) (h : 0 < τ) (x : Fin (n+1) → ℚ) :
    (prepend P τ h).ev x = τ/(1+τ)*x 0 + (1/(1+τ))*P.ev (fun i => x i.succ) := by
  rw [Law.ev,Fin.sum_univ_succ]
  simp only [prepend,Law.ev,Fin.cons_zero,Fin.cons_succ,Finset.mul_sum,mul_assoc]

theorem card_frac (x : E → ℚ) : (frac x).card ≤ Fintype.card E :=
  Finset.card_le_univ _

theorem Whole.add {x y : ℚ} (a : Whole x) (b : Whole y) : Whole (x+y) := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,by push_cast; rfl⟩

theorem Whole.sub {x y : ℚ} (a : Whole x) (b : Whole y) : Whole (x-y) := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  exact ⟨i-j,by push_cast; rfl⟩

theorem Whole.mul {x y : ℚ} (a : Whole x) (b : Whole y) : Whole (x*y) := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  exact ⟨i*j,by push_cast; rfl⟩

/-- When the new point hits an integer face, that coordinate and the vertex
are the two distinct endpoints of a unit interval. -/
theorem unit_gap {x y g τ : ℚ} (ht : 0 < τ) (hy : y = x+τ*(x-g))
    (hx : ¬Whole x) (wy : Whole y) (wg : Whole g) (cy : Cell x y) (cg : Cell x g) :
    y-g = 1 ∨ y-g = -1 := by
  have he : y ≠ g := by
    intro h
    have h0 : (1+τ)*(x-g) = 0 := by linarith
    have hxg := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by linarith))
    exact hx (hxg.symm ▸ wg)
  obtain ⟨m,hm⟩ := wy.sub wg
  obtain ⟨a,b⟩ := abs_lt.mp cy.dist
  obtain ⟨c,d⟩ := abs_lt.mp cg.dist
  have lo : (-2:ℤ) < m := by exact_mod_cast (show (-2:ℚ) < m by linarith)
  have hi : m < (2:ℤ) := by exact_mod_cast (show (m:ℚ) < 2 by linarith)
  have hn : m ≠ 0 := by intro h; rw [h, Int.cast_zero] at hm; exact he (sub_eq_zero.mp hm)
  rw [hm]; rcases (show m = 1 ∨ m = -1 by omega) with h|h <;> simp [h]

theorem remainder_grid {x y g : E → ℚ} {τ D : ℚ} (ht : 0 < τ)
    (hy : ∀ e, y e = x e + τ*(x e-g e)) (wg : ∀ e, Whole (g e))
    (cy : ∀ e, Cell (x e) (y e)) (cg : ∀ e, Cell (x e) (g e))
    (hlt : (frac y).card < (frac x).card)
    (wd : Whole D) (wx : ∀ e, Whole (D*x e)) :
    Whole (D/(1+τ)) ∧ ∀ e, Whole (D/(1+τ)*y e) := by
  classical
  have ex : ∃ e, ¬Whole (x e) ∧ Whole (y e) := by
    by_contra! hn
    have sub : frac x ⊆ frac y := by
      intro i hi; exact mem_frac.mpr (hn i (mem_frac.mp hi))
    exact not_le.mpr hlt (Finset.card_le_card sub)
  have eq (i) : D/(1+τ)*(y i-g i) = D*x i - D*g i := by
    rw [hy i]
    field_simp; ring
  have hi (i) : Whole (D/(1+τ)*(y i-g i)) := by
    rw [eq]; exact (wx i).sub (wd.mul (wg i))
  obtain ⟨e,he,hey⟩ := ex
  have h := hi e
  have hr : Whole (D/(1+τ)) := by
    rcases unit_gap ht (hy e) he hey (wg e) (cy e) (cg e) with h'|h'
    · simpa [h'] using h
    · simpa [h'] using (Whole.sub (show Whole 0 from ⟨0,by simp⟩) h)
  refine ⟨hr,fun i => ?_⟩
  simpa [mul_sub] using (hi i).add (hr.mul (wg i))

/-- The induction measure counts nonintegral coordinates, not the numerical
size of the common denominator. -/
theorem split_flow (x : E → ℚ) (dx : ∀ X, Whole (divergence G x X)) :
    ∃ b : Blend G x, b.n ≤ (frac x).card + 1 ∧
      ∀ D : ℚ, Whole D → (∀ e, Whole (D*x e)) → ∀ i, Whole (D*b.law.p i) := by
  classical
  by_cases h : ∀ e, Whole (x e)
  · let P : Law (Fin 1) := ⟨fun _ => 1,fun _ => by norm_num,by simp⟩
    exact ⟨⟨1, by omega, P, fun _ => x,fun e => P.const _,fun i e =>
      ⟨h e,by simp⟩,fun _ _ => rfl⟩,by simp,fun D hD _ i => by simpa [P] using hD⟩
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨g,hw,hc,hd⟩ := integer_vertex G x dx
  let z := fun e => x e - g e
  have hz : z i ≠ 0 := fun he => hi ((sub_eq_zero.mp he : x i = g i).symm ▸ hw i)
  have lock (e) (he : Whole (x e)) : z e = 0 := sub_eq_zero.mpr ((hc e).fixed he).symm
  have bz : Balanced G z := by
    intro X
    change divergence G z X = 0
    unfold z; rw [div_sub,hd,sub_self]
  obtain ⟨τ,ht,y,hy,cell,divy,hlt⟩ := advance G ⟨i,hz⟩ lock bz
  obtain ⟨b,hb,grid⟩ := split_flow y (fun X => by rw [divy]; exact dx X)
  let pt : Fin (b.n+1) → E → ℚ := Fin.cons g b.pt
  have hn : b.n+1 ≤ (frac x).card + 1 := by omega
  refine ⟨⟨b.n+1,hn.trans (Nat.add_le_add_right (card_frac x) 1),
    prepend b.law τ ht,pt,?_,?_,?_⟩,hn,?_⟩
  · intro e
    rw [prepend_ev]
    simp only [pt,Fin.cons_zero,Fin.cons_succ,b.mean,hy,z]
    field_simp; ring
  · intro j e
    cases j using Fin.cases with
    | zero =>
      simp only [pt,Fin.cons_zero]
      exact ⟨hw e,(hc e).dist⟩
    | succ k =>
      simp only [pt,Fin.cons_succ]
      exact ⟨(b.near k e).1,((cell e).trans (seg (b.near k e))).dist⟩
  · intro j X
    cases j using Fin.cases with
    | zero => simpa [pt] using hd X
    | succ k => simpa [pt] using (b.div k X).trans (divy X)
  · intro D hD hx j
    have hr := remainder_grid (x := x) (y := y) (g := g) ht hy hw cell hc hlt hD hx
    cases j using Fin.cases with
    | zero =>
      change Whole (D*(prepend b.law τ ht).p 0)
      simp only [prepend,Fin.cons_zero]
      rw [show D*(τ/(1+τ)) = D-D/(1+τ) by field_simp; ring]
      exact hD.sub hr.1
    | succ k =>
      change Whole (D*(prepend b.law τ ht).p k.succ)
      simp only [prepend,Fin.cons_succ,← mul_assoc]
      rw [show D*(1/(1+τ)) = D/(1+τ) by ring]
      exact grid _ hr.1 hr.2 k
termination_by (frac x).card

theorem integral_flow_decomposition : BoxProperty G := by
  intro x dx
  obtain ⟨b,_⟩ := split_flow G x dx
  exact ⟨b⟩

end WPP
