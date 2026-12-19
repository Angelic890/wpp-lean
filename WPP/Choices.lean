import WPP.Optima

namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E) (p : E → Price)

/-- A finite-choice argument for existence. It does not prescribe enumeration. -/
theorem two_choices (a b : E → ℚ) (P : (E → ℚ) → Prop) (F : (E → ℚ) → ℚ)
    (hn : ∃ x, P x) (h : ∀ x, P x → ∀ e, x e = a e ∨ x e = b e) :
    ∃ x, P x ∧ ∀ y, P y → F x ≤ F y := by
  classical
  let val := fun (s : E → Bool) e => if s e then a e else b e
  have enc (x) (hx : P x) : ∃ s, val s = x := by
    refine ⟨fun e => decide (x e = a e),?_⟩
    funext e
    by_cases he : x e = a e
    · simp [val,he]
    · simpa [val,he] using ((h x hx e).resolve_left he).symm
  obtain ⟨x,hx⟩ := hn
  obtain ⟨s,rfl⟩ := enc x hx
  let D := Finset.univ.filter (fun s => P (val s))
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image D (fun s => F (val s)) ⟨s,by simp [D,hx]⟩
  refine ⟨val i,(Finset.mem_filter.mp hi).2,fun y hy => ?_⟩
  obtain ⟨j,rfl⟩ := enc y hy
  exact hm j (by simp [D,hy])

def BoxMin (x g : E → ℚ) := Balanced G g ∧ (∀ e, Near (x e) (g e)) ∧
  ∀ y, Balanced G y → (∀ e, Cell (x e) (y e)) → value p g ≤ value p y

theorem box_min (x : E → ℚ) (hx : Balanced G x) : ∃ g, BoxMin G p x g := by
  let P := fun g : E → ℚ => Balanced G g ∧ ∀ e, Near (x e) (g e)
  have h (g) (hg : P g) (e) : g e = (⌊x e⌋:ℚ) ∨ g e = (⌊x e⌋:ℚ)+1 := by
    obtain ⟨⟨k,hk⟩,hn⟩ := hg.2 e
    rw [hk] at hn ⊢
    obtain ⟨h1,h2⟩ := abs_lt.mp hn
    have lo : ⌊x e⌋ < k+1 := by exact_mod_cast
      (show (⌊x e⌋:ℚ) < k+1 by linarith [Int.floor_le (x e)])
    have hi : k < ⌊x e⌋+2 := by exact_mod_cast
      (show (k:ℚ) < ⌊x e⌋+2 by linarith [Int.lt_floor_add_one (x e)])
    exact_mod_cast (show k = ⌊x e⌋ ∨ k = ⌊x e⌋+1 by omega)
  obtain ⟨u,hu,hn,_⟩ := round_down G (integral_flow_decomposition G) p x hx
  obtain ⟨g,hg,hm⟩ := two_choices _ _ P (value p) ⟨u,hu,hn⟩ h
  refine ⟨g,hg.1,hg.2,?_⟩
  intro y hy hd
  obtain ⟨w,hw,hnw,hcost⟩ := round_down G (integral_flow_decomposition G) p y hy
  exact (hm w ⟨hw,fun e => ⟨(hnw e).1,((hd e).trans (seg (hnw e))).dist⟩⟩).trans hcost

def MinJoin (f j : E → ℚ) := ∀ y, Join G (fun _ => 1) y →
    (∑ e, ell (p e) (f e)*j e) ≤ ∑ e, ell (p e) (f e)*y e

variable [Fintype V]
theorem exact_run {f t : E → ℚ} (a : IsLP G f t) :
    ∃ R : Run G p f t, MinJoin G p f R.j ∧ GridLaw R.b := by
  classical
  obtain ⟨R,grid⟩ := makeRunGrid (J.join_property G) (DS.pack_property G) a p
  let F := fun y : E → ℚ => ∑ e, ell (p e) (f e)*y e
  obtain ⟨j,hj,hm⟩ := two_choices (fun _ => 0) (fun _ => 1) (Join G (fun _ => 1)) F
    ⟨R.j,R.join⟩ (fun _ h => h.1)
  obtain ⟨aug⟩ := integral_flow_decomposition G _
    (shift_div G (twice_bal a.1) (req_whole hj) (join_even G hj))
  exact ⟨⟨a,R.b,j,hj,(hm R.j R.join).trans R.price,aug,R.k,R.pack,R.z,R.orient,R.last⟩,hm,grid⟩

/-- Additional data for precisely the two minimizations in Algorithm 1.
Run.aug and Run.last are comparison witnesses used in the analysis. -/
structure Exact (f t : E → ℚ) where
  R : Run G p f t
  minimum : MinJoin G p f R.j
  grid : GridLaw R.b
  second : Plan E
  valid : Valid G second
  feasible : AugFeasible G (req R.j) second
  least : ∀ y, AugFeasible G (req R.j) y → second.cost p ≤ y.cost p
  small : ∀ e, second.vol e ≤ 2*Fintype.card E+2
  g : E → ℚ
  box : BoxMin G p (chosen p R.b R.z) g

theorem exact_exists {f t : E → ℚ} (a : IsLP G f t) : Nonempty (Exact G p f t) := by
  obtain ⟨R,hj,grid⟩ := exact_run G p a
  obtain ⟨y,hy,hf,hm,hs⟩ := integral_aug G p (req_whole R.join) (req_low R.join)
    (join_even G R.join)
  obtain ⟨g,hg⟩ := box_min G p _ R.chosen_bal
  have ht (e) : req R.j e ≤ 2 := by rcases R.join.1 e with h|h <;> norm_num [req,h]
  exact ⟨⟨R,hj,grid,y,hy,hf,hm,hs ht,g,hg⟩⟩
end WPP
