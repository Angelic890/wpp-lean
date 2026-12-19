import WPP.Circuit
/-! Rational LP attainment without a real compactness theorem. Travel along
an improving direction until a new inequality is tight. This is an existence
argument only. It does not give a polynomial LP solver. -/
namespace WPP

section Linear
variable {A I : Type} [Fintype I]
variable (ok : A → Prop) (margin : A → I → ℚ) (obj : A → ℚ)

def Good (x : A) := ok x ∧ ∀ i, 0 ≤ margin x i
def fixedRows (x : A) := Finset.univ.filter (fun i => margin x i = 0)
def Stable (x : A) := Good ok margin x ∧ ∀ y, Good ok margin y →
    fixedRows margin x ⊆ fixedRows margin y → obj x ≤ obj y

structure LinearData (blend : A → A → ℚ → A) : Prop where
  closed : ∀ x y t, ok x → ok y → ok (blend x y t)
  rows : ∀ x y t i, margin (blend x y t) i = margin x i + t*(margin y i - margin x i)
  value : ∀ x y t, obj (blend x y t) = obj x + t*(obj y - obj x)
  lower : ∀ x, Good ok margin x → 0 ≤ obj x

variable {ok margin obj} {blend : A → A → ℚ → A}

theorem improve (d : LinearData ok margin obj blend) {x y : A} (hx : Good ok margin x)
    (hy : Good ok margin y) (hyx : fixedRows margin x ⊆ fixedRows margin y)
    (c : obj y < obj x) : ∃ z, Good ok margin z ∧
    fixedRows margin x ⊂ fixedRows margin z ∧ obj z ≤ obj x := by
  classical
  let R := Finset.univ.filter (fun i => margin y i < margin x i)
  have hn : R.Nonempty := by
    by_contra h
    let t := (obj x + 1)/(obj x-obj y)
    have ht : 0 < t := div_pos (by linarith [d.lower x hx]) (by linarith)
    have he : Good ok margin (blend x y t) := by
      refine ⟨d.closed x y t hx.1 hy.1,fun i => ?_⟩
      have hi : margin x i ≤ margin y i := le_of_not_gt (fun ho => h ⟨i,by simp [R,ho]⟩)
      rw [d.rows]
      exact add_nonneg (hx.2 i) (mul_nonneg ht.le (sub_nonneg.mpr hi))
    have hq := d.lower _ he
    rw [d.value] at hq
    have heq : t*(obj x-obj y) = obj x+1 := div_mul_cancel₀ _ (by linarith)
    linarith
  let ratio := fun i => margin x i / (margin x i-margin y i)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image R ratio hn
  have hlt := (Finset.mem_filter.mp hj).2
  have hp : 0 < margin x j := (hy.2 j).trans_lt hlt
  let t := ratio j
  have ht : 0 < t := div_pos hp (sub_pos.mpr hlt)
  refine ⟨blend x y t, ⟨d.closed x y t hx.1 hy.1,?_⟩, ⟨?_,?_⟩,?_⟩
  · intro i
    rw [d.rows]
    rcases lt_or_ge (margin y i) (margin x i) with h|h
    · have he : t ≤ margin x i/(margin x i-margin y i) := hmin i (by simp [R,h])
      linarith [(le_div_iff₀ (sub_pos.mpr h)).mp he]
    · exact add_nonneg (hx.2 i) (mul_nonneg ht.le (sub_nonneg.mpr h))
  · intro i hi
    have hh := hyx hi
    have he := (Finset.mem_filter.mp hi).2
    have he' := (Finset.mem_filter.mp hh).2
    simp [fixedRows,d.rows,he,he']
  · intro hh
    have he : t * (margin x j-margin y j) = margin x j :=
      div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
    have hj' : j ∈ fixedRows margin (blend x y t) := by
      simp only [fixedRows,Finset.mem_filter,Finset.mem_univ,true_and,d.rows]
      linarith
    exact hp.ne' (Finset.mem_filter.mp (hh hj')).2
  · rw [d.value]
    linarith [mul_neg_of_pos_of_neg ht (sub_neg.mpr c)]

theorem stable_below (d : LinearData ok margin obj blend) (x : A) (hx : Good ok margin x) :
    ∃ z, Stable ok margin obj z ∧ obj z ≤ obj x := by
  classical
  by_cases h : Stable ok margin obj x
  · exact ⟨x,h,le_rfl⟩
  have hh : ¬ ∀ y, Good ok margin y → fixedRows margin x ⊆ fixedRows margin y →
      obj x ≤ obj y := fun e => h ⟨hx,e⟩
  push Not at hh
  obtain ⟨y,hy,hs,hc⟩ := hh
  obtain ⟨z,hz,hsub,hle⟩ := improve d hx hy hs hc
  have hd := Finset.card_lt_card hsub
  have hb := Finset.card_le_univ (fixedRows margin z)
  obtain ⟨u,hu,huz⟩ := stable_below d z hz
  exact ⟨u,hu,huz.trans hle⟩
termination_by Fintype.card I - (fixedRows margin x).card

theorem attained (d : LinearData ok margin obj blend) {x : A} (hx : Good ok margin x) :
    ∃ z, Good ok margin z ∧ ∀ y, Good ok margin y → obj z ≤ obj y := by
  classical
  let eligible := fun s : Finset I => ∃ z, Stable ok margin obj z ∧ fixedRows margin z = s
  let B := (Finset.univ : Finset I).powerset.filter eligible
  have memB (s : Finset I) : s ∈ B ↔ eligible s := by simp [B]
  have pick (s : B) : ∃ z, Stable ok margin obj z ∧ fixedRows margin z = s.val :=
    (memB _).mp s.property
  choose rep hs hr using pick
  obtain ⟨u,hu,_⟩ := stable_below d x hx
  let u₀ : B := ⟨fixedRows margin u,(memB _).mpr ⟨_,hu,rfl⟩⟩
  obtain ⟨s,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun s => obj (rep s))
    ⟨u₀,Finset.mem_univ _⟩
  refine ⟨rep s,(hs s).1,?_⟩
  intro y hy
  obtain ⟨w,hw,hc⟩ := stable_below d y hy
  let sw : B := ⟨fixedRows margin w,(memB _).mpr ⟨_,hw,rfl⟩⟩
  exact (hmin sw (Finset.mem_univ _)).trans (((hs sw).2 w hw.1 (by rw [hr sw])).trans hc)
end Linear
end WPP
