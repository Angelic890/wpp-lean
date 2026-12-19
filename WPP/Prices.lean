import WPP.Direction

namespace WPP.J
variable {E V : Type} [Fintype E] (G : Graph V E)

def dot (w j : E → ℚ) := ∑ e, w e * j e

def Supported (t j : E → ℚ) := Join G (fun _ => 1) j ∧ ∀ e, t e = 0 → j e = 0
def Cheap (t : E → ℚ) := ∀ w : E → ℚ, (∀ e, 0 ≤ w e) →
    ∃ j, Supported G t j ∧ dot w j ≤ dot w t

def Only (K : Finset E) (i : E) (j : E → ℚ) :=
  i ∈ K ∧ j i = 1 ∧ ∀ k ∈ K, k ≠ i → j k = 0

theorem dot_pos {w j : E → ℚ} (hw : ∀ e, 0 ≤ w e) (hj : ∀ e, 0 ≤ j e) :
    0 ≤ dot w j := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hj i)

theorem dot_add (w y j : E → ℚ) :
    dot (fun e => w e + y e) j = dot w j + dot y j := by
  simp only [dot,add_mul,Finset.sum_add_distrib]

theorem only_one {j : E → ℚ} (hj : Join G (fun _ => 1) j) (X : V → Bool)
    (h : ¬EvenQ ((G.cut X).card:ℚ)) (hh : mass G j X ≤ 2) :
    ∃ i, Only (G.cut X) i j := by
  classical
  have he := (odd_bounds (join_cross G hj X h)
    (Finset.sum_nonneg fun i _ => (bit_bounds (hj.1 i)).1)).2 hh
  obtain ⟨i,hi,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ e ∈ G.cut X, j e ≠ 0 by unfold mass at he; rw [he]; norm_num)
  have h1 := (hj.1 i).resolve_left hne
  refine ⟨i,hi,h1,?_⟩
  intro k hk hn
  have hh' : j k ≤ ∑ e ∈ (G.cut X).erase i, j e :=
    Finset.single_le_sum (fun e _ => (bit_bounds (hj.1 e)).1)
      (Finset.mem_erase.mpr ⟨hn,hk⟩)
  unfold mass at he
  rw [← Finset.add_sum_erase _ _ hi] at he
  exact le_antisymm (by linarith) (bit_bounds (hj.1 k)).1

variable [DecidableEq E]

theorem dot_cut (K : Finset E) (x y : E → ℚ) :
    dot (fun e => if e ∈ K then x e else 0) y = ∑ e ∈ K, x e*y e := by
  simp [dot,ite_mul]

theorem dot_only {K : Finset E} {i : E} {j : E → ℚ} (hc : Only K i j) (x : E → ℚ) :
    dot (fun e => if e ∈ K then x e else 0) j = x i := by
  rw [dot_cut,Finset.sum_eq_single_of_mem i hc.1]
  · rw [hc.2.1,mul_one]
  · exact fun e he ne => by simp [hc.2.2 e he ne]

theorem face {t : E → ℚ} (ht : ∀ e, 0 ≤ t e) (c : Cheap G t)
    {X : V → Bool} (hh : Tight G t X) {w : E → ℚ} (hw : ∀ i, 0 ≤ w i) :
    ∃ j i, Supported G t j ∧ Only (G.cut X) i j ∧ dot w j ≤ dot w t := by
  let M := dot w t + 1
  let bonus := fun e => if e ∈ G.cut X then M else 0
  have hm : 0 < M := by unfold M; linarith [dot_pos hw ht]
  obtain ⟨j,hj,h⟩ := c (fun e => w e + bonus e)
    (fun e => add_nonneg (hw e) (by unfold bonus; split <;> linarith))
  have he (y : E → ℚ) : dot bonus y = M * mass G y X := by
    unfold bonus mass; rw [dot_cut,Finset.mul_sum]
  rw [dot_add,dot_add,he,he,hh.2] at h
  have hn := dot_pos hw (fun e => (bit_bounds (hj.1.1 e)).1)
  have h2 : mass G j X ≤ 2 := by
    apply le_of_mul_le_mul_left _ hm
    linarith [show M = dot w t+1 from rfl]
  obtain ⟨i,hi⟩ := only_one G hj.1 X hh.1 h2
  have h1 := (odd_bounds (join_cross G hj.1 X hh.1)
    (Finset.sum_nonneg fun e _ => (bit_bounds (hj.1.1 e)).1)).2 h2
  rw [h1] at h
  exact ⟨j,i,hj,hi,by linarith⟩

theorem force_edge {t : E → ℚ} (ht : ∀ e, 0 ≤ t e) (c : Cheap G t)
    {X : V → Bool} (hh : Tight G t X) (i : E) (hi : i ∈ G.cut X) (hp : t i ≠ 0) :
    ∃ j, Supported G t j ∧ Only (G.cut X) i j := by
  let w := fun e => if e ∈ G.cut X then (if e=i then (0:ℚ) else 1) else 0
  obtain ⟨j,k,hj,hk,hc⟩ := face G ht c hh (w := w) (fun e => by
    unfold w; split_ifs <;> norm_num)
  have he : dot w t = 1-t i := by
    unfold w; rw [dot_cut,← Finset.add_sum_erase _ _ hi]
    have hs := hh.2
    unfold mass at hs
    rw [← Finset.add_sum_erase _ _ hi] at hs
    rw [Finset.sum_congr (s₁:=(G.cut X).erase i) (g:=t) rfl
      (fun e he => by simp [Finset.ne_of_mem_erase he])]
    simp; linarith
  have hki : k=i := by
    by_contra hn
    have he' : dot w j = 1 := by unfold w; rw [dot_only hk,if_neg hn]
    linarith [lt_of_le_of_ne (ht i) (Ne.symm hp)]
  exact ⟨j,hj,hki ▸ hk⟩

theorem finite_min {Q : (E → ℚ) → Prop} (b : ∀ j, Q j → ∀ e, Bit (j e))
    (h : ∃ j, Q j) (w : E → ℚ) :
    ∃ j, Q j ∧ ∀ y, Q y → dot w j ≤ dot w y := by
  classical
  let S := Finset.univ.powerset.image (ind (E := E))
  have mem (j) (hj : Q j) : j ∈ S := by
    refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun i => j i = 1), by simp,?_⟩
    funext i; rcases b j hj i with he|he <;> simp [ind,he]
  obtain ⟨j,hj⟩ := h
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image (S.filter Q) (dot w)
    ⟨j,Finset.mem_filter.mpr ⟨mem j hj,hj⟩⟩
  exact ⟨y,(Finset.mem_filter.mp hy).2,fun z hz => hm z
    (Finset.mem_filter.mpr ⟨mem z hz,hz⟩)⟩
end WPP.J
