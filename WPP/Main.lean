import WPP.Augment

namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E)

/-- The parity packing theorem, specialized to k = 11, in capacity notation. -/
def PackProperty : Prop :=
  ∀ m : E → ℚ, (∀ e, Whole (m e)) → (∀ e, 1 ≤ m e) →
    Thick G m → ∃ k, Packing G m k

theorem directions (tu : BoxProperty G) (ds : PackProperty G)
    {t f g : E → ℚ} (a : IsLP G f t) (bg : Balanced G g)
    (d : ∀ e, Near (f e) (g e)) :
    ∃ z : E → Dir, (∀ i, Balanced G (fun e => z e i)) ∧
      ∀ e, Exposure (t e) (g e) (z e) := by
  obtain ⟨k,hk⟩ := ds (cap t g) (fun _ => ⟨_,rfl⟩)
    (fun e => by unfold cap; exact_mod_cast (copies_bounds (g := g e) (a.2.1 e).excess).1)
    (auxiliary_cut G a g)
  have he (i : Fin 11) : ∃ z, Oriented G (evenSet g k i) z := by
    exact orient G tu (fun e => flip_bit (bit_miss _) (residue_bit _))
      (flip_even G (fun _ => bit_miss _) (projected G hk (cap_parity G a bg d) i))
  choose z hz using he
  exact ⟨fun e i => z i e,fun i => (hz i).1,
    incidence G (z := fun e i => z i e) hk hz⟩

def value (p : E → Price) (x : E → ℚ) := ∑ e, φ (p e) (x e)

theorem first (p : E → Price) {f t : E → ℚ} (a : IsLP G f t) (b : Blend G f) :
    ∃ w : Plan E, Valid G w ∧ w.cost p ≤ ∑ e, B₁ (p e) (f e) := by
  obtain ⟨i,hi⟩ := b.law.pick (fun j => value p (b.pt j))
  refine ⟨direct (b.pt i), direct_valid G (pt_balanced G b a.1 i)
    (fun e => (b.near i e).1), (b.law.lower hi).trans_eq ?_⟩
  unfold value; rw [Law.sum]
  exact Finset.sum_congr rfl fun e _ => avg_first _ (a.2.1 e)
    (fun j => b.near j e) (b.mean e)

theorem third (tu : BoxProperty G) (ds : PackProperty G)
    (p : E → Price) {f t : E → ℚ} (a : IsLP G f t) (b : Blend G f) :
    ∃ w : Plan E, Valid G w ∧ w.cost p ≤ ∑ e, B₃ (p e) (f e) (t e) := by
  choose z bz hz using (fun i => directions G tu ds a (pt_balanced G b a.1 i) (b.near i))
  let y := fun i s e => perturb (f e) (b.pt i e) (z i e) s
  have bal (i) (s) : Balanced G (y i s) :=
    perturb_balanced G a.1 (pt_balanced G b a.1 i) (bz i) s
  let score := fun (r : Fin b.n × S) => value p (y r.1 r.2)
  obtain ⟨i₀,_⟩ := b.law.choose_le (fun _ => 0)
  obtain ⟨⟨i,s⟩,_,hmin⟩ := Finset.exists_min_image Finset.univ score
    ⟨(i₀,fun _ => true),Finset.mem_univ _⟩
  obtain ⟨g,bg,d,hg⟩ := round_down G tu p _ (bal i s)
  have hmean : value p (y i s) ≤ b.law.ev (fun j =>
      (fair 11).ev (fun σ => value p (y j σ))) :=
    b.law.lower fun j => (fair 11).lower fun σ => hmin (j,σ) (Finset.mem_univ _)
  refine ⟨direct g,direct_valid G bg (fun e => (d e).1),hg.trans (hmean.trans ?_)⟩
  simp only [value,Law.sum]
  exact Finset.sum_le_sum fun e _ => avg_third (p e) (a.2.1 e)
    (g := fun j => b.pt j e) (z := fun j => z j e)
    (fun j => b.near j e) (b.mean e) (fun j => hz j e)

def cheaper (p : E → Price) (w w' : Plan E) := if w.cost p ≤ w'.cost p then w else w'

theorem cheaper_spec (p : E → Price) {w w' : Plan E} (h : Valid G w) (h' : Valid G w') :
    Valid G (cheaper p w w') ∧ (cheaper p w w').cost p ≤ w.cost p ∧
    (cheaper p w w').cost p ≤ w'.cost p := by
  unfold cheaper
  split
  next he => exact ⟨h,le_rfl,he⟩
  next he => exact ⟨h',le_of_not_ge he,le_rfl⟩

/-- Eq. (23) for any reoriented feasible LP solution, including nonoptimal ones. -/
theorem rounding (tu : BoxProperty G) (ej : JoinProperty G) (ds : PackProperty G)
    (p : E → Price) {f t : E → ℚ} (a : IsLP G f t) :
    ∃ w : Plan E, Valid G w ∧
      14011*w.cost p ≤ 20923*(original f t).cost p - ∑ e, loss (p e) (f e) (t e) := by
  obtain ⟨b⟩ := box_circulation G tu a.1
  obtain ⟨w₁,v₁,c₁⟩ := first G p a b
  obtain ⟨w₂,v₂,c₂⟩ := second G tu ej p a
  obtain ⟨w₃,v₃,c₃⟩ := third G tu ds p a b
  obtain ⟨hv,hl,hr⟩ := cheaper_spec G p v₁ v₂
  obtain ⟨hw,ha,hb⟩ := cheaper_spec G p hv v₃
  exact ⟨_,hw,weighted p f t _ (ha.trans (hl.trans c₁)) (ha.trans (hr.trans c₂)) (hb.trans c₃)⟩

theorem relative (tu : BoxProperty G) (ej : JoinProperty G) (ds : PackProperty G)
    (p : E → Price) {f t : E → ℚ} (a : IsLP G f t) :
    ∃ w : Plan E, Valid G w ∧ w.cost p ≤ (20923/14011)*(original f t).cost p := by
  obtain ⟨w,hv,hc⟩ := rounding G tu ej ds p a
  have h := Finset.sum_nonneg (s := Finset.univ) (fun e _ => loss_nonneg (p e) (a.2.1 e))
  exact ⟨w,hv,by linarith⟩

theorem from_optimum (tu : BoxProperty G) (ej : JoinProperty G) (ds : PackProperty G)
    (p : E → Price) {f t : E → ℚ} (a : IsLP G f t)
    (opt : ∀ v, Relaxed G v → (original f t).cost p ≤ v.cost p) :
    ∃ w : Plan E, Valid G w ∧ w.cost p ≤ (20923/14011)*(original f t).cost p ∧
      ∀ v, Valid G v → w.cost p ≤ (20923/14011)*v.cost p := by
  obtain ⟨w,hv,hc⟩ := relative G tu ej ds p a
  exact ⟨w,hv,hc,fun v h => hc.trans
    (mul_le_mul_of_nonneg_left (opt v (valid_relaxed G h)) (by norm_num))⟩

theorem evaluations {f : E → ℚ} (b : Blend G f) :
    Fintype.card (Fin b.n × S) ≤ 2048*(Fintype.card E + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, sign_count, mul_comm]
  exact Nat.mul_le_mul_left _ b.small

end WPP
