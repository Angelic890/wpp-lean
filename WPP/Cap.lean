import WPP.Normalize

/-! Polynomial output length. Reduce high flows before running the construction.
Only the net flow needs a uniform bound for this variant. -/
namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E)

def HighReach (x : E → ℚ) (u v : V) :=
  ∃ y : E → ℚ, (∀ e, 0 ≤ y e) ∧ (∀ e, x e ≤ 2 → y e = 0) ∧
    ∀ X, divergence G y X = lamp X u - lamp X v

theorem follow_high {x : E → ℚ} {i : E} {u : V} (h : HighReach G x u (G.src i))
    (hi : 2 < x i) : HighReach G x u (G.dst i) := by
  classical
  obtain ⟨y,hy,hl,hd⟩ := h
  refine ⟨fun e => y e+spike i e,fun e => add_nonneg (hy e) ?_,?_,?_⟩
  · unfold spike; split <;> norm_num
  · intro e he
    have hn : i ≠ e := by rintro rfl; linarith
    simp [hl e he,spike,hn]
  · intro X; rw [div_add,hd,div_spike]; ring

theorem high_direction {x : E → ℚ} (b : Balanced G x) (hx : ∀ e, 0 ≤ x e)
    {i : E} (hi : 2*(Fintype.card E:ℚ) < x i) :
    ∃ z : E → ℚ, Balanced G z ∧ (∀ e, 0 ≤ z e) ∧ (∀ e, x e ≤ 2 → z e = 0) ∧
      0 < z i := by
  classical
  have hm : (1:ℚ) ≤ Fintype.card E := by
    haveI : Nonempty E := ⟨i⟩
    exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  have hr : HighReach G x (G.dst i) (G.src i) := by
    by_contra hn
    let X := fun v => decide (HighReach G x (G.dst i) v)
    have hd : X (G.dst i) = true := decide_eq_true
      ⟨fun _ => 0,fun _ => le_rfl,fun _ _ => rfl,by intro Y; simp [divergence]⟩
    have hs : X (G.src i) = false := by simp [X,hn]
    have hc : i ∈ G.cut X := by simp [Graph.cut,hs,hd]
    let A := (G.cut X).erase i
    have hle : ∀ j ∈ A, G.dir X j*x j ≤ 2 := by
      intro j hj
      have hne := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
      cases h : X (G.src j)
      · simp [Graph.dir,h]; linarith [hx j]
      · simp only [Graph.dir,h,if_true,one_mul]
        by_contra! ht
        have h' := follow_high G (x := x) (u := G.dst i) (of_decide_eq_true h) ht
        exact hne (h.trans (decide_eq_true h').symm)
    have hh := Finset.sum_le_card_nsmul A (fun j => G.dir X j*x j) 2 hle
    rw [nsmul_eq_mul] at hh
    have ha : (A.card:ℚ) ≤ Fintype.card E := by exact_mod_cast Finset.card_le_univ A
    have he := b X
    rw [← Finset.add_sum_erase _ _ hc,show G.dir X i = -1 by simp [Graph.dir,hs]] at he
    unfold A at hh ha
    linarith
  obtain ⟨y,hy,hl,hd⟩ := hr
  refine ⟨fun e => y e + spike i e,?_,?_,?_,?_⟩
  · intro X; change divergence G (fun e => y e + spike i e) X = 0
    rw [div_add,hd,div_spike]; ring
  · intro e; apply add_nonneg (hy e); unfold spike; split <;> norm_num
  · intro e he
    have hn : i ≠ e := by rintro rfl; linarith
    simp [hl e he,spike,hn]
  · simp [spike]; linarith [hy i]

def large (x : E → ℚ) := Finset.univ.filter (fun e => 2 < x e)

theorem trim_once (p : E → Price) {f t : E → ℚ} (a : IsLP G f t)
    {i : E} (hi : 2*(Fintype.card E:ℚ) < f i) :
    ∃ f' t', IsLP G f' t' ∧ (original f' t').cost p ≤ (original f t).cost p ∧
      (large f').card < (large f).card ∧
      ∀ e, f' e = f e ∨ (2 ≤ f' e ∧ f' e ≤ f e) := by
  classical
  obtain ⟨z,bz,hz,hlock,hzi⟩ := high_direction G a.1 (fun e => (a.2.1 e).flow) hi
  let A := Finset.univ.filter (fun e => 0 < z e)
  let d := fun e => (f e-2)/z e
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image A d ⟨i,by simp [A,hzi]⟩
  have hzj := (Finset.mem_filter.mp hj).2
  have hl (e) (h : 0 < z e) : 2 < f e := by
    by_contra! he; exact (ne_of_gt h) (hlock _ he)
  let τ := d j
  have ht : 0 < τ := div_pos (sub_pos.mpr (hl j hzj)) hzj
  let f' := fun e => f e - τ*z e
  let t' := fun e => t e - τ*z e
  have hp (e) (h : 0 < z e) : 2 ≤ f' e := by
    have hm : τ ≤ (f e-2)/z e := hmin e (by simp [A,h])
    unfold f'; linarith [(le_div_iff₀ h).mp hm]
  have hfe (e) : Feas (f' e) (t' e) := by
    have he := a.2.1 e
    rcases (hz e).eq_or_lt with h|h
    · simpa [f',t',← h] using he
    · have hf := hp e h
      unfold f' at hf
      unfold f' t'
      exact ⟨by linarith,by linarith [he.size],by linarith [he.size]⟩
  refine ⟨f',t',⟨?_,hfe,?_⟩,?_,?_,?_⟩
  · intro X
    change divergence G f' X = 0
    unfold f'
    rw [div_sub,div_smul,show divergence G f X = 0 from a.1 X,show divergence G z X = 0 from bz X]
    ring
  · intro X ho
    by_cases he : ∃ e ∈ G.cut X, 0 < z e
    · obtain ⟨e,he,h⟩ := he
      have h1 : 1 ≤ t' e := by linarith [(hfe e).size,hp e h]
      exact h1.trans (Finset.single_le_sum (fun e _ => (hfe e).excess) he)
    · have hm : (∑ e ∈ G.cut X, t' e) = ∑ e ∈ G.cut X, t e := by
        apply Finset.sum_congr rfl
        intro e he'
        have hh : z e = 0 := le_antisymm (le_of_not_gt (fun k => he ⟨e,he',k⟩)) (hz e)
        simp [t',hh]
      rw [hm]; exact a.2.2 X ho
  · apply Finset.sum_le_sum
    intro e _
    simp only [original,charge,f',t']
    linarith only [mul_nonneg (p e).ha (mul_nonneg ht.le (hz e))]
  · have hj' : f' j = 2 := by
      unfold f' τ d
      rw [div_mul_cancel₀ _ hzj.ne']; ring
    apply Finset.card_lt_card
    constructor
    · intro e he
      have hh := (Finset.mem_filter.mp he).2
      simp only [large,Finset.mem_filter,Finset.mem_univ,true_and]
      unfold f' at hh
      linarith [mul_nonneg ht.le (hz e)]
    · intro hsub
      have hh := hsub (show j ∈ large f by simp [large,hl j hzj])
      simp [large,hj'] at hh

  · intro e
    rcases (hz e).eq_or_lt with he|he
    · exact Or.inl (by simp [f',← he])
    · exact Or.inr ⟨hp e he,sub_le_self _ (mul_nonneg ht.le he.le)⟩

theorem trimFull (p : E → Price) (f t : E → ℚ) (a : IsLP G f t) :
    ∃ f' t', IsLP G f' t' ∧ (original f' t').cost p ≤ (original f t).cost p ∧
      (∀ e, f' e ≤ 2*(Fintype.card E:ℚ)) ∧
      ∀ e, f' e = f e ∨ (2 ≤ f' e ∧ f' e ≤ f e) := by
  by_cases h : ∀ e, f e ≤ 2*(Fintype.card E:ℚ)
  · exact ⟨f,t,a,le_rfl,h,fun _ => Or.inl rfl⟩
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨g,s,hg,hc,hlt,hg'⟩ := trim_once G p a (lt_of_not_ge hi)
  obtain ⟨x,y,ha,hb,hd,hx⟩ := trimFull p g s hg
  refine ⟨x,y,ha,hb.trans hc,hd,fun e => ?_⟩
  rcases hx e with h'|h' <;> rcases hg' e with h''|h''
  · exact Or.inl (h'.trans h'')
  · exact Or.inr (h'.symm ▸ h'')
  · exact Or.inr (by rw [← h'']; exact h')
  · exact Or.inr ⟨h'.1,h'.2.trans h''.2⟩
termination_by (large f).card

theorem trim (p : E → Price) (f t : E → ℚ) (a : IsLP G f t) :
    ∃ f' t', IsLP G f' t' ∧ (original f' t').cost p ≤ (original f t).cost p ∧
      ∀ e, f' e ≤ 2*(Fintype.card E:ℚ) := by
  obtain ⟨x,y,ha,hb,hd,_⟩ := trimFull G p f t a
  exact ⟨x,y,ha,hb,hd⟩

end WPP
