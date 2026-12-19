import WPP.Graph
namespace WPP
variable {V E : Type} [Fintype E] (G : Graph V E)

/-- A packing gives the number of copies of each edge used in each join.
The capacity inequality means that distinct copies can be allocated. -/
structure Packing (m : E → ℚ) (k : Fin 11 → E → ℤ) : Prop where
  nonneg : ∀ i e, 0 ≤ k i e
  parity : ∀ i, Parity G m (fun e => (k i e : ℚ))
  disjoint : ∀ e, (∑ i, (k i e : ℚ)) ≤ m e

def residue (k : ℤ) : ℚ := (k % 2 : ℤ)
theorem residue_bit (k : ℤ) : Bit (residue k) := by
  rcases Int.emod_two_eq_zero_or_one k with h|h <;> simp [Bit,residue,h]

theorem residue_even (k : ℤ) : EvenQ ((k:ℚ)-residue k) := by
  exact ⟨k/2, by unfold residue; exact_mod_cast (show k-k%2=2*(k/2) by omega)⟩

def EvenGraph (r : E → ℚ) := ∀ X, EvenQ (∑ e ∈ G.cut X, r e)

theorem projected {a m : E → ℚ} {k : Fin 11 → E → ℤ}
    (p : Packing G m k) (h : Parity G m a) (i : Fin 11) :
    Join G a (fun e => residue (k i e)) := by
  refine ⟨fun _ => residue_bit _, ?_⟩
  intro X
  have h₁ := (p.parity i X).sub (h X)
  have h₂ := even_sum (G.cut X) (fun e => (k i e : ℚ) - residue (k i e))
    (fun _ _ => residue_even _)
  have h₃ := h₁.add h₂
  simp only [Finset.sum_sub_distrib] at h₃ ⊢
  convert h₃ using 1; ring

def flip (a j : ℚ) := a+j-2*(a*j)
theorem flip_bit {a j : ℚ} (ha : Bit a) (hj : Bit j) : Bit (flip a j) := by
  rcases ha with rfl|rfl <;> rcases hj with rfl|rfl <;> norm_num [Bit, flip]

theorem flip_even {a j : E → ℚ} (ha : ∀ e, Bit (a e)) (hj : Join G a j) :
    EvenGraph G (fun e => flip (a e) (j e)) := by
  intro X
  have h := even_sum (G.cut X) (fun e => flip (a e) (j e) - (a e - j e)) (by
    intro e _
    rcases ha e with h|h <;> rcases hj.1 e with k|k <;>
      norm_num [h,k,flip] <;> first | exact EvenQ.zero | exact ⟨1, by norm_num⟩)
  rw [Finset.sum_sub_distrib] at h
  simpa using h.add (hj.2 X)

theorem bit_miss (g : ℚ) : Bit (miss g) := by unfold Bit miss; split <;> simp

def Oriented (a z : E → ℚ) := Balanced G z ∧ ∀ e, |z e| = a e

theorem unit_orientation {z : Dir} {a : Fin 11 → ℚ} (b : ∀ i, Bit (a i))
    (h : ∀ i, |z i| = a i) : UnitSteps z ∧ (active z : ℚ) = ∑ i, a i := by
  constructor
  · intro i
    rcases b i with h₁|h₁
    · exact Or.inl (abs_eq_zero.mp ((h i).trans h₁))
    · exact Or.inr ((abs_eq (by norm_num : (0:ℚ) ≤ 1)).mp ((h i).trans h₁))
  · unfold active; push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : z i = 0
    · simp [← h i,hz]
    · rcases b i with h₁|h₁
      · exact (hz (abs_eq_zero.mp ((h i).trans h₁))).elim
      · simp [hz,h₁]

def evenSet (g : E → ℚ) (k : Fin 11 → E → ℤ) (i : Fin 11) (e : E) :=
  flip (miss (g e)) (residue (k i e))

theorem projected_load {m : E → ℚ} {k : Fin 11 → E → ℤ}
    (p : Packing G m k) (e : E) : (∑ i, residue (k i e)) ≤ m e := by
  apply le_trans _ (p.disjoint e)
  apply Finset.sum_le_sum
  intro i _
  have h := p.nonneg i e
  unfold residue
  exact_mod_cast (show k i e % 2 ≤ k i e by omega)

theorem incidence {t g : E → ℚ} {k : Fin 11 → E → ℤ} {z : E → Dir}
    (p : Packing G (cap t g) k)
    (o : ∀ i, Oriented G (evenSet g k i) (fun e => z e i)) (e : E) :
    Exposure (t e) (g e) (z e) := by
  obtain ⟨hz,ha⟩ := unit_orientation
    (a := fun i => evenSet g k i e) (z := z e)
    (fun i => flip_bit (bit_miss _) (residue_bit _)) (fun i => (o i).2 e)
  have hn := projected_load G p e
  refine ⟨hz, ?_, ?_⟩
  · intro he
    have hm := hn.trans (copies_upper (by rw [he]; norm_num : g e ≤ 1))
    have hs : (active (z e):ℚ) = ∑ i, (1-residue (k i e)) := by
      rw [ha]
      apply Finset.sum_congr rfl
      intro i _
      simp only [evenSet, flip, he, miss, if_true]; ring
    rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul] at hs
    norm_num at hs
    linarith
  · intro he
    have hm := hn.trans (copies_upper he.le)
    simpa [ha, evenSet, flip, he, miss] using
      (show (active (z e):ℚ) ≤ 1+42*t e by
        rw [ha]; simpa [evenSet,flip,he,miss] using hm)

theorem toss_balanced {z : E → Dir} (b : ∀ i, Balanced G (fun e => z e i)) (s : S) :
    Balanced G (fun e => toss (z e) s) := by
  intro X
  simp only [toss,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  cases h : s i <;> simp [b i X, Finset.sum_neg_distrib]

theorem perturb_balanced {f g : E → ℚ} {z : E → Dir} (bf : Balanced G f)
    (bg : Balanced G g) (bz : ∀ i, Balanced G (fun e => z e i)) (s : S) :
    Balanced G (fun e => perturb (f e) (g e) (z e) s) := by
  intro X
  have eq : ∀ e, G.dir X e * perturb (f e) (g e) (z e) s =
      (12*(G.dir X e*g e)+42*(G.dir X e*f e)+G.dir X e*toss (z e) s)/53 := by
    intro e; unfold perturb; ring
  simp only [eq, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    bg X,bf X,toss_balanced G bz s X]
  norm_num

end WPP
