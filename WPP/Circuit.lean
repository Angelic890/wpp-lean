import WPP.Box
/-! An elementary proof of the bounded-flow integrality step. A fractional
coordinate cannot be a bridge of the fractional support. We define reachability
by the existence of an auxiliary signed flow, so no path encoding is needed. -/
namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E)

theorem div_add (x y : E → ℚ) (X : V → Bool) :
    divergence G (fun e => x e + y e) X = divergence G x X + divergence G y X := by
  simp [divergence,mul_add,Finset.sum_add_distrib]

theorem div_sub (x y : E → ℚ) (X : V → Bool) :
    divergence G (fun e => x e - y e) X = divergence G x X - divergence G y X := by
  simp [divergence,mul_sub,Finset.sum_sub_distrib]

theorem div_smul (a : ℚ) (x : E → ℚ) (X : V → Bool) :
    divergence G (fun e => a*x e) X = a * divergence G x X := by
  simp only [divergence,mul_left_comm (G.dir X _) a, Finset.mul_sum]

def lamp (X : V → Bool) (v : V) : ℚ := if X v then 1 else 0

section
variable [DecidableEq E]
def spike (i e : E) : ℚ := if i = e then 1 else 0

theorem div_spike (i : E) (X : V → Bool) :
    divergence G (spike i) X = lamp X (G.src i) - lamp X (G.dst i) := by
  unfold divergence spike
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
  cases hs : X (G.src i) <;> cases hd : X (G.dst i) <;> norm_num [Graph.cut,Graph.dir,lamp,hs,hd]

def Reach (x : E → ℚ) (i : E) (v : V) :=
  ∃ y : E → ℚ, y i = 0 ∧ (∀ e, Whole (x e) → y e = 0) ∧
    ∀ X, divergence G y X = lamp X (G.src i)-lamp X v

theorem reach_edge {x : E → ℚ} {i j : E} (hne : i ≠ j) (h : ¬Whole (x j)) :
    Reach G x i (G.src j) ↔ Reach G x i (G.dst j) := by
  have h0 : spike j i = 0 := if_neg (Ne.symm hne)
  have he (e) (hh : Whole (x e)) : spike j e = 0 :=
    if_neg (fun (hj : j = e) => h (hj.symm ▸ hh))
  constructor
  · rintro ⟨y,yi,hy,dy⟩
    refine ⟨fun e => y e+spike j e,by simp [yi,h0],fun e hw => by simp [hy e hw,he e hw],?_⟩
    intro X; rw [div_add,dy,div_spike]; ring
  · rintro ⟨y,yi,hy,dy⟩
    refine ⟨fun e => y e-spike j e,by simp [yi,h0],fun e hw => by simp [hy e hw,he e hw],?_⟩
    intro X; rw [div_sub,dy,div_spike]; ring

omit [DecidableEq E] in
theorem single_fraction {x : E → ℚ} (dx : ∀ X, Whole (divergence G x X)) (X : V → Bool)
    {i : E} (hi : i ∈ G.cut X) (hh : ∀ j ∈ G.cut X, i ≠ j → Whole (x j)) :
    Whole (x i) := by
  classical
  have h := whole_sum ((G.cut X).erase i) (fun e => G.dir X e * x e) (by
    intro j hj
    obtain ⟨k,hk⟩ := hh j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj))
    simp only [Graph.dir,hk]
    split
    · exact ⟨k,by simp⟩
    · exact ⟨-k,by simp⟩)
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := dx X
  unfold divergence at hl
  rw [← Finset.add_sum_erase _ _ hi,hk] at hl
  unfold Graph.dir at hl
  split at hl
  · exact ⟨l-k,by push_cast; linarith⟩
  · exact ⟨k-l,by push_cast; linarith⟩

omit [DecidableEq E] in
theorem direction {x : E → ℚ} (dx : ∀ X, Whole (divergence G x X))
    {i : E} (hi : ¬Whole (x i)) :
    ∃ z : E → ℚ, z i ≠ 0 ∧ (∀ e, Whole (x e) → z e = 0) ∧ Balanced G z := by
  classical
  have rs : Reach G x i (G.src i) :=
    ⟨fun _ => 0,rfl,fun _ _ => rfl, by intro X; simp [divergence]⟩
  have rd : Reach G x i (G.dst i) := by
    by_contra hn
    let X := fun v => decide (Reach G x i v)
    have hc : i ∈ G.cut X := by simp [Graph.cut,X,rs,hn]
    apply hi (single_fraction G dx X hc ?_)
    intro j hj hij
    by_contra hj'
    have heq := reach_edge G hij hj'
    exact (Finset.mem_filter.mp hj).2 (by simp [X,heq])
  obtain ⟨y,yi,hy,dy⟩ := rd
  refine ⟨fun e => spike i e - y e,by simp [spike,yi],?_,?_⟩
  · intro e he
    have hne : i ≠ e := by rintro rfl; exact hi he
    simp [spike,hne,hy e he]
  · intro X
    change divergence G (fun e => spike i e - y e) X = 0
    rw [div_sub,div_spike,dy,sub_self]
end
end WPP
