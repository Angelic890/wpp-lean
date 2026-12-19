import WPP.Prices
namespace WPP.J
variable {E V : Type} [Fintype E] [DecidableEq E]

theorem discounted (L R : Graph V E) {X : V → Bool} {t : E → ℚ}
    (h : L.cut X = R.cut X) (tx : Tight L t X) (ht : ∀ e, 0 ≤ t e)
    (cl : Cheap L t) (cr : Cheap R t) (a b : E → ℚ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) :
    ∃ l r i, Supported L t l ∧ Supported R t r ∧ Only (L.cut X) i l ∧ Only (L.cut X) i r ∧
      dot a l + dot b r ≤ dot a t + dot b t := by
  classical
  let K := L.cut X
  let Q := fun i j => Supported L t j ∧ Only K i j
  have pick (i) : ∃ j, (i ∈ K ∧ t i ≠ 0 → Q i j ∧ ∀ y, Q i y → dot a j ≤ dot a y) ∧
      ∀ e, Bit (j e) := by
    by_cases hi : i ∈ K ∧ t i ≠ 0
    · have hex := force_edge L ht cl tx i hi.1 hi.2
      obtain ⟨j,hj,hm⟩ := finite_min (Q := Q i) (fun _ hj => hj.1.1.1) hex a
      exact ⟨j,fun _ => ⟨hj,hm⟩,hj.1.1.1⟩
    · exact ⟨fun _ => 0,fun h' => (hi h').elim,fun _ => Or.inl rfl⟩
  choose best spec bits using pick
  let price := fun i => dot a (best i)
  let M := ∑ e, a e
  have lo (i) : 0 ≤ price i := dot_pos ha (fun e => (bit_bounds (bits i e)).1)
  have up (i) : price i ≤ M :=
    Finset.sum_le_sum (fun e _ => mul_le_of_le_one_right (ha e) (bit_bounds (bits i e)).2)
  let x := fun i => if i ∈ K then M-price i else 0
  let y := fun i => if i ∈ K then price i else 0
  have hx (i) : 0 ≤ x i := by unfold x; split; exact sub_nonneg.mpr (up i); exact le_rfl
  have hy (i) : 0 ≤ y i := by unfold y; split; exact lo i; exact le_rfl
  obtain ⟨l,i,hl,hi,hle⟩ := face L ht cl tx (w := fun e => a e+x e)
    (fun e => add_nonneg (ha e) (hx e))
  have hit : t i ≠ 0 := fun he => zero_ne_one ((hl.2 i he).symm.trans hi.2.1)
  have hli : price i ≤ dot a l := (spec i ⟨hi.1,hit⟩).2 _ ⟨hl,hi⟩
  rw [dot_add,dot_add,show dot x l = M-price i from dot_only hi _] at hle
  have het : dot x t + dot y t = M := by
    unfold x y; rw [dot_cut,dot_cut,← Finset.sum_add_distrib]
    have eq : (∑ e ∈ K, t e) = 1 := tx.2
    calc
      _ = ∑ e ∈ K, M * t e := by apply Finset.sum_congr rfl; intro e _; ring
      _ = M := by rw [← Finset.mul_sum,eq,mul_one]
  have tr : Tight R t X := by simpa only [Tight,mass,← h] using tx
  obtain ⟨r,j,hr,hj,hre⟩ := face R ht cr tr (w := fun e => b e+y e)
    (fun e => add_nonneg (hb e) (hy e))
  rw [← h] at hj
  have hjt : t j ≠ 0 := fun he => zero_ne_one ((hr.2 j he).symm.trans hj.2.1)
  obtain ⟨hs,ho⟩ := (spec j ⟨hj.1,hjt⟩).1
  rw [dot_add,dot_add,show dot y r = price j from dot_only hj _] at hre
  exact ⟨_,_,_,hs,hr,ho,hj,by change price j + dot b r ≤ _; linarith⟩

def keep (G : Graph V E) (X : V → Bool) (u : V) : Graph V E where
  src e := if X (G.src e) then G.src e else u
  dst e := if X (G.dst e) then G.dst e else u

omit [DecidableEq E] in
theorem keep_cut (G : Graph V E) (X : V → Bool) (u : V) (Y : V → Bool) :
    (keep G X u).cut Y = G.cut (fun v => Y (if X v then v else u)) := rfl

omit [DecidableEq E] in
theorem keep_odd (G : Graph V E) (X : V → Bool) (u : V) {t : E → ℚ} (ho : OddCuts G t) :
    OddCuts (keep G X u) t := fun Y => ho (fun v => Y (if X v then v else u))

omit [DecidableEq E] in
theorem lift_parity (G : Graph V E) (X : V → Bool) (u : V) (hu : X u = false)
    {j y : E → ℚ} (h : Join (keep G X u) (fun _ => 1) j)
    (hc : ∀ e, X (G.src e) = true ∨ X (G.dst e) = true → y e = j e) (Y : V → Bool) :
    EvenQ (mass G (fun e => 1-y e) (fun v => X v && Y v)) := by
  let Z := fun v => X v && Y v
  have eq : (keep G X u).cut Z = G.cut Z := by
    rw [keep_cut]; apply congrArg G.cut; funext v
    cases hv : X v <;> simp [Z,hv,hu]
  have he := h.2 Z
  rw [eq] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro e hm
  have ha := (Finset.mem_filter.mp hm).2
  have hx : X (G.src e) = true ∨ X (G.dst e) = true := by
    by_contra! hn; simp [hn.1,hn.2] at ha
  exact congrArg (fun z => 1-z) (hc e hx)

def splice (G : Graph V E) (X : V → Bool) (l r : E → ℚ) (e : E) :=
  if X (G.src e) then l e else r e

omit [DecidableEq E] in
theorem glue_join (G : Graph V E) (X : V → Bool) {u v : V}
    (hu : X u = false) (hv : X v = true) {l r t : E → ℚ}
    (hl : Supported (keep G X u) t l) (hr : Supported (keep G (fun w => !(X w)) v) t r)
    (matchc : ∀ e ∈ G.cut X, l e = r e) :
    Supported G t (splice G X l r) := by
  let j := splice G X l r
  have bj (e) : Bit (j e) := by
    unfold j splice; split; exact hl.1.1 e; exact hr.1.1 e
  refine ⟨⟨bj,?_⟩,fun e he => by simp [splice,hl.2 e he,hr.2 e he]⟩
  intro Y
  let a := fun e => 1-j e
  have wh (e) : Whole (a e) := by
    rcases bj e with h|h
    · exact ⟨1,by simp [a,h]⟩
    · exact ⟨0,by simp [a,h]⟩
  have hl' := lift_parity G X u hu (y := j) hl.1 (by
    intro e he
    unfold j splice
    split
    · rfl
    next hn =>
      exact (matchc e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he.resolve_left hn]; exact hn⟩)).symm) Y
  have hr' := lift_parity G (fun w => !(X w)) v (by simp [hv]) (y := j) hr.1 (by
    intro e he
    unfold j splice
    split
    next hn =>
      apply matchc
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simp [hn] at he; simp [hn,he]⟩
    · rfl) Y
  have he := parity_xor G a wh (fun w => X w && Y w) (fun w => (!X w) && Y w)
  have hz : (fun w => xor (X w && Y w) ((!X w) && Y w)) = Y := by
    funext w; cases X w <;> cases Y w <;> rfl
  rw [hz] at he
  have hq : EvenQ (mass G a Y) := by
    have h' : EvenQ (mass G a (fun w => X w && Y w) + mass G a (fun w => (!X w) && Y w)) :=
      hl'.add hr'
    simpa using h'.sub he
  exact hq

theorem split_price (G : Graph V E) (X : V → Bool) {u v : V}
    (hu : X u = false) (hv : X v = true) {t : E → ℚ} (h : Tight G t X)
    (ht : ∀ e, 0 ≤ t e) (cl : Cheap (keep G X u) t)
    (cr : Cheap (keep G (fun w => !X w) v) t) : Cheap G t := by
  have hl : (keep G X u).cut X = G.cut X := by
    rw [keep_cut]; apply congrArg G.cut; funext i; cases hh : X i <;> simp [hh,hu]
  have hr : (keep G (fun w => !X w) v).cut X = G.cut X := by
    rw [keep_cut]; apply congrArg G.cut; funext i; cases hh : X i <;> simp [hh,hv]
  have tx : Tight (keep G X u) t X := by simpa only [Tight,mass,hl] using h
  intro w hw
  let a := fun e => if X (G.src e) then w e else 0
  let b := fun e => if X (G.src e) then 0 else w e
  obtain ⟨l,r,i,sl,sr,ol,or',c⟩ := discounted _ _ (hl.trans hr.symm) tx ht cl cr a b
    (fun e => by unfold a; split; exact hw e; exact le_rfl)
    (fun e => by unfold b; split; exact le_rfl; exact hw e)
  rw [hl] at ol or'
  have matchc (e) (he : e ∈ G.cut X) : l e = r e := by
    by_cases hn : e=i
    · subst e; rw [ol.2.1,or'.2.1]
    · rw [ol.2.2 e he hn,or'.2.2 e he hn]
  have eq (s q : E → ℚ) : dot a s + dot b q = dot w (splice G X s q) := by
    unfold dot; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _; unfold a b splice; split <;> simp
  rw [eq,eq, show splice G X t t = t by funext e; simp [splice]] at c
  exact ⟨_,glue_join G X hu hv sl sr matchc,c⟩
end WPP.J
