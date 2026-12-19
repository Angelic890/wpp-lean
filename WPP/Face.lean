import WPP.Gluing
namespace WPP.J
variable {E V : Type} [Fintype E] (G : Graph V E)

abbrev Row (V E : Type) := E ⊕ E ⊕ (V → Bool)
noncomputable def slack (x : E → ℚ) : Row V E → ℚ := by
  classical
  exact Sum.elim x (Sum.elim (fun e => 1-x e)
    (fun X => if EvenQ ((G.cut X).card:ℚ) then 1 else mass G x X - 1))

noncomputable def slope (d : E → ℚ) : Row V E → ℚ := by
  classical
  exact Sum.elim d (Sum.elim (fun e => -d e)
    (fun X => if EvenQ ((G.cut X).card:ℚ) then 0 else mass G d X))

structure Feasible (x : E → ℚ) : Prop where
  pos : ∀ e, 0 ≤ x e
  top : ∀ e, x e ≤ 1
  odd : OddCuts G x

theorem test {x : E → ℚ} : Feasible G x ↔ ∀ i, 0 ≤ slack G x i := by
  classical
  constructor
  · intro h i
    rcases i with e|e|X
    · exact h.pos e
    · exact sub_nonneg.mpr (h.top e)
    · by_cases ho : EvenQ ((G.cut X).card:ℚ)
      · simp [slack,ho]
      · simpa [slack,ho,mass] using h.odd X ho
  · intro h
    refine ⟨fun e => h (.inl e),fun e => sub_nonneg.mp (h (.inr (.inl e))),?_⟩
    intro X ho
    simpa [slack,ho,mass] using h (.inr (.inr X))

def slide (x d : E → ℚ) (τ : ℚ) (e : E) := x e + τ*d e

theorem linear (x d : E → ℚ) (τ : ℚ) (i : Row V E) :
    slack G (slide x d τ) i = slack G x i + τ*slope G d i := by
  classical
  rcases i with e|e|X
  · rfl
  · simp [slack,slope,slide]; ring
  · by_cases h : EvenQ ((G.cut X).card:ℚ)
    · simp [slack,slope,h]
    · simp [slack,slope,h,mass,slide,Finset.sum_add_distrib,← Finset.mul_sum]; ring

structure Free (x d : E → ℚ) : Prop where
  nz : ∃ i, d i ≠ 0
  edge : ∀ i, i ∉ Fraction x → d i = 0
  cut : ∀ X, Tight G x X → mass G d X = 0

theorem Free.neg {G : Graph V E} {x d : E → ℚ} (q : Free G x d) :
    Free G x (fun e => -d e) := by
  obtain ⟨i,hi⟩ := q.nz
  refine ⟨⟨i,neg_ne_zero.mpr hi⟩,fun e he => by simp [q.edge e he],?_⟩
  intro X hh
  unfold mass; rw [Finset.sum_neg_distrib,show ∑ e ∈ G.cut X,d e = 0 from q.cut X hh,neg_zero]

theorem stationary {x d : E → ℚ} (q : Free G x d) (i) (hi : slack G x i = 0) :
    slope G d i = 0 := by
  classical
  rcases i with e|e|X
  · change x e = 0 at hi
    exact q.edge e (by simp [Fraction,hi])
  · change 1-x e = 0 at hi
    have he := (sub_eq_zero.mp hi).symm
    change -d e = 0
    simp [q.edge e (by simp [Fraction,he])]
  · by_cases h : EvenQ ((G.cut X).card:ℚ)
    · simp [slope,h]
    · have he : mass G x X = 1 := by simpa [slack,h,sub_eq_zero] using hi
      simp [slope,h,q.cut X ⟨h,he⟩]

variable [Fintype V] [DecidableEq V]

noncomputable def freedom (x : E → ℚ) :=
  Fintype.card (Row V E) - (fixedRows (slack G) x).card

theorem step {x d : E → ℚ} (h : Feasible G x) (q : Free G x d)
    (w : E → ℚ) (hw : dot w d ≤ 0) :
    ∃ y, Feasible G y ∧ (∀ e, x e = 0 → y e = 0) ∧ dot w y ≤ dot w x ∧
      freedom G y < freedom G x := by
  classical
  let A := Finset.univ.filter fun i => slope G d i < 0
  have hn : A.Nonempty := by
    obtain ⟨e,he⟩ := q.nz
    rcases lt_or_gt_of_ne he with he|he
    · exact ⟨.inl e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    · exact ⟨.inr (.inl e),Finset.mem_filter.mpr ⟨Finset.mem_univ _,neg_neg_of_pos he⟩⟩
  let dist := fun i => slack G x i / (-slope G d i)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image A dist hn
  have hp : slope G d j < 0 := (Finset.mem_filter.mp hj).2
  have hz : 0 < slack G x j := lt_of_le_of_ne ((test G).mp h j)
    (fun he => hp.ne (stationary G q j he.symm))
  let τ := dist j
  have ht : 0 < τ := div_pos hz (neg_pos.mpr hp)
  let y := slide x d τ
  refine ⟨y, (test G).mpr ?_,?_,?_,?_⟩
  · intro i
    unfold y; rw [linear]
    by_cases hs : slope G d i < 0
    · have he : τ ≤ slack G x i / (-slope G d i) := hmin i (by simp [A,hs])
      linarith [(le_div_iff₀ (neg_pos.mpr hs)).mp he]
    · exact add_nonneg ((test G).mp h i) (mul_nonneg ht.le (le_of_not_gt hs))
  · intro i hi
    have hd := q.edge i (by simp [Fraction,hi])
    simp [y,slide,hi,hd]
  · have he : dot w y = dot w x + τ*dot w d := by
      simp only [dot,y,slide,mul_add,mul_left_comm (w _) τ,Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [he]; exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hw)
  · have sub : fixedRows (slack G) x ⊂ fixedRows (slack G) y := by
      constructor
      · intro i hi
        have he := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          unfold y; rw [linear,stationary G q i he,he];ring⟩
      · intro hh
        have h0 : τ*(-slope G d j) = slack G x j :=
          div_mul_cancel₀ _ (neg_pos.mpr hp).ne'
        have hj' : j ∈ fixedRows (slack G) y := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by unfold y; rw [linear];linarith⟩
        exact hz.ne' (Finset.mem_filter.mp (hh hj')).2
    have hc := Finset.card_lt_card sub
    have hb := Finset.card_le_univ (fixedRows (slack G) y)
    unfold freedom; omega

theorem descend {x d : E → ℚ} (h : Feasible G x) (q : Free G x d) (w : E → ℚ) :
    ∃ y, Feasible G y ∧ (∀ e, x e = 0 → y e = 0) ∧ dot w y ≤ dot w x ∧
      freedom G y < freedom G x := by
  rcases le_total (dot w d) 0 with h'|h'
  · exact step G h q w h'
  · exact step G h q.neg w (by simpa [dot,Finset.sum_neg_distrib] using h')

end WPP.J
