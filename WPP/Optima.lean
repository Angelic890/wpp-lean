import WPP.PackTheorem
/-! Bounded optima for the two rational programs in the manuscript. -/
namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E) (p : E → Price)

theorem mass_ceiling (e : E) : (2:ℚ) ≤ 2*Fintype.card E := by
  haveI : Nonempty E := ⟨e⟩
  have h : (1:ℚ) ≤ Fintype.card E := by exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  linarith

theorem unflip (s : E → Bool) {f : E → ℚ} (hb : Balanced (switch G s) f) :
    Balanced G (switched s f) := by
  have hg : switch (switch G s) s = G := by
    cases G with
    | mk a b =>
      apply congrArg₂ Graph.mk <;> funext e <;> cases h : s e <;> simp [switch,h]
  rw [← hg]
  exact bal_switch _ _ hb

theorem small_lp [Fintype V] :
    ∃ w, Relaxed G w ∧ (∀ u, Relaxed G u → w.cost p ≤ u.cost p) ∧
      ∀ e, w.vol e ≤ 2*Fintype.card E := by
  classical
  obtain ⟨v,hv,ho⟩ := lp_attained G p
  let s := negdir v.net
  let H := switch G s
  let q := prices p s
  obtain ⟨f,t,a,hc,hs⟩ := trim H q _ _ (normalize G hv)
  let r := fun e => max (f e) (1+min (t e) 1)
  have ht := J.clamp H t a.2.2 (fun e => (a.2.1 e).excess)
  have hh (e) : r e ≤ 1+t e := max_le (a.2.1 e).size
    (add_le_add le_rfl (min_le_left _ _))
  refine ⟨⟨switched s f,r⟩,⟨unflip G _ a.1,fun e => ?_,?_⟩,?_,fun e =>
    max_le (hs e) (by linarith [ht.top e,mass_ceiling e])⟩
  · have hf : |switched s f e| = f e := by
      cases he : s e <;> simp [switched,he,abs_of_nonneg (a.2.1 e).flow]
    exact ⟨(le_add_of_nonneg_right (ht.pos e)).trans (le_max_right _ _),hf.le.trans (le_max_left _ _)⟩
  · have he : OddCuts G (fun e => min (t e) 1) := by
      simpa only [OddCuts,H,cut_switch] using ht.odd
    intro X hx
    apply (he X hx).trans
    exact Finset.sum_le_sum fun e _ => by
      change _ ≤ r e - 1
      linarith [show 1+min (t e) 1 ≤ r e from le_max_right _ _]
  · intro y hy
    have he : (original (switched s v.net) (extra v)).cost q = v.cost p := by
      have eq : (fun e => 1+extra v e) = v.vol := by funext e; unfold extra; ring
      unfold original; rw [eq]; exact swap_cost p s _ _
    have eq := back_cost p s (⟨f,r⟩ : Plan E)
    apply eq.le.trans
    refine le_trans ?_ (hc.trans (he.le.trans (ho y hy)))
    apply Finset.sum_le_sum
    intro e _
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub (hh e) le_rfl) (q e).nonneg)

def AugFeasible (r : E → ℚ) (w : Plan E) :=
  Balanced G w.net ∧ ∀ e, r e ≤ w.vol e ∧ |w.net e| ≤ w.vol e

def slackAug (r : E → ℚ) (w : Plan E) : E ⊕ E ⊕ E → ℚ :=
  Sum.elim (fun e => w.vol e-r e) (Sum.elim (fun e => w.vol e-w.net e) (fun e => w.vol e+w.net e))

theorem aug_rows (r : E → ℚ) (w : Plan E) :
    Good (fun z => Balanced G z.net) (slackAug r) w ↔ AugFeasible G r w := by
  constructor
  · rintro ⟨hb,hm⟩
    refine ⟨hb,fun e => ?_⟩
    have h1 : 0 ≤ w.vol e-r e := hm (.inl e)
    have h2 : 0 ≤ w.vol e-w.net e := hm (.inr (.inl e))
    have h3 : 0 ≤ w.vol e+w.net e := hm (.inr (.inr e))
    rw [abs_le]; exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨hb,hm⟩
    refine ⟨hb,?_⟩
    rintro (e|e|e)
    · exact sub_nonneg.mpr (hm e).1
    · exact sub_nonneg.mpr (abs_le.mp (hm e).2).2
    · change 0 ≤ w.vol e+w.net e; linarith [(abs_le.mp (hm e).2).1]

theorem aug_attained [Fintype V] {r : E → ℚ} (hr : ∀ e, 1 ≤ r e) :
    ∃ w, AugFeasible G r w ∧ ∀ y, AugFeasible G r y → w.cost p ≤ y.cost p := by
  classical
  have lin : LinearData (fun z => Balanced G z.net) (slackAug r) (Plan.cost p) blendPlan := by
    refine ⟨(linear_lp G p).closed,?_,(linear_lp G p).value,?_⟩
    · intro x y τ i
      rcases i with e|e|e <;> simp [slackAug,blendPlan] <;> ring
    · exact fun x hx => Finset.sum_nonneg fun e _ =>
        charge_nonneg _ (((aug_rows G r x).mp hx).2 e).2
  have h : AugFeasible G r ⟨fun _ => 0,r⟩ :=
    ⟨fun X => by simp,fun e => ⟨le_rfl,by simp; linarith [hr e]⟩⟩
  obtain ⟨w,hw,ho⟩ := attained lin ((aug_rows G r _).mpr h)
  exact ⟨w,(aug_rows G r w).mp hw,fun y hy => ho y ((aug_rows G r y).mpr hy)⟩

theorem cutback (r x y : ℚ) (hr : r ≤ 2) (h : y = x ∨ 2 ≤ y ∧ y ≤ x)
    (w : Price) : charge w y (max r y) ≤ charge w x (max r x) := by
  rcases h with rfl|⟨h1,h2⟩
  · exact le_rfl
  · rw [max_eq_right (hr.trans h1),max_eq_right (hr.trans (h1.trans h2))]
    simp only [charge,sub_self,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left h2 w.ha

theorem integral_aug [Fintype V] {r : E → ℚ} (hw : ∀ e, Whole (r e))
    (hr : ∀ e, 1 ≤ r e) (ev : EvenGraph G r) :
    ∃ w, Valid G w ∧ AugFeasible G r w ∧ (∀ y, AugFeasible G r y → w.cost p ≤ y.cost p) ∧
      ((∀ e, r e ≤ 2) → ∀ e, w.vol e ≤ 2*Fintype.card E+2) := by
  classical
  obtain ⟨v,hv,ho⟩ := aug_attained G p hr
  let s := negdir v.net
  let H := switch G s
  let q := prices p s
  let f := switched s v.net
  have hf : Balanced H f := bal_switch G s hv.1
  have ha (e) : f e = |v.net e| := congrFun (positive_net _) e
  have hp (e) : 0 ≤ f e := (abs_nonneg _).trans_eq (ha e).symm
  have init : IsLP H f (fun e => max 1 (f e)) := by
    refine ⟨hf,fun e => ⟨hp e,?_,?_⟩,?_⟩
    · exact (hp e).trans (le_max_right _ _)
    · linarith [le_max_right (1:ℚ) (f e)]
    · intro X hx
      obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (H.cut X).card by
        by_contra! h
        exact hx (by simpa [Nat.eq_zero_of_le_zero h] using EvenQ.zero))
      exact (le_max_left _ _).trans (Finset.single_le_sum
        (f := fun i => max 1 (f i)) (fun i _ => (hp i).trans (le_max_right _ _)) he)
  have short : ∃ x, Balanced H x ∧ (∀ e, 0 ≤ x e) ∧
      (∀ e, charge (q e) (x e) (max (r e) (x e)) ≤ charge (q e) (f e) (max (r e) (f e))) ∧
      ((∀ e, r e ≤ 2) → ∀ e, x e ≤ 2*Fintype.card E) := by
    by_cases h : ∀ e, r e ≤ 2
    · obtain ⟨x,_,hx,_,hm,hc⟩ := trimFull H q _ _ init
      exact ⟨x,hx.1,fun i => (hx.2.1 i).flow,fun i => cutback _ _ _ (h i) (hc i) _,fun _ => hm⟩
    · exact ⟨f,hf,hp,fun _ => le_rfl,fun hh => (h hh).elim⟩
  obtain ⟨x,bx,hx,hc,small⟩ := short
  have he : EvenGraph H r := by simpa only [EvenGraph,H,cut_switch] using ev
  obtain ⟨b⟩ := integral_flow_decomposition H _ (shift_div H bx hw he)
  let F := fun i => augment r (back r (b.pt i))
  obtain ⟨i,hi⟩ := b.law.choose_le (fun i => (F i).cost q)
  have hh (e) : EvenQ (back r (b.pt i) e-r e) := by
    obtain ⟨k,hk⟩ := (b.near i e).1
    exact ⟨k,by unfold back; rw [hk]; ring⟩
  have valid := valid_back G s (aug_valid H (back_balance H bx b i) hw hr hh)
  refine ⟨_,valid,⟨valid.1,fun e => ⟨le_max_left _ _,(valid.2 e).2.2.1⟩⟩,?_,?_⟩
  · intro y hy
    refine (back_cost p s (F i)).le.trans (hi.trans (le_trans ?_ (ho y hy)))
    have eq : Plan.cost q ⟨f,v.vol⟩ = v.cost p := swap_cost p s _ _
    rw [← eq]
    unfold Plan.cost
    rw [Law.sum]
    apply Finset.sum_le_sum
    intro e _
    apply le_trans (aug_expected (q e) b.law (hw e) (hr e) (hx e)
      (fun j => b.pt j e) (b.mean e) (fun j => b.near j e)).le
    refine (hc e).trans ?_
    have hv' : max (r e) (f e) ≤ v.vol e :=
      max_le (hv.2 e).1 ((ha e).le.trans (hv.2 e).2)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hv' le_rfl) (q e).nonneg)
  · intro h e
    obtain ⟨hl,hu⟩ := abs_lt.mp (b.near i e).2
    change max (r e) |r e + 2*b.pt i e| ≤ _
    unfold shift at hl hu
    rw [max_le_iff,abs_le]
    have := small h e
    have := hx e
    have := mass_ceiling e
    have := h e
    constructor <;> [skip;constructor] <;> linarith
end WPP
