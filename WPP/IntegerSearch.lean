import WPP.Manuscript

/-! An integer implementation of the perturbation search. The counter counts
score evaluations. It carries no interpretation as a count of bit operations. -/
namespace WPP.IntSearch

variable {A E V : Type}

def loop (f : A → ℤ) (x : A) (s : ℤ) : List A → A × ℕ
  | [] => (x,0)
  | y::ys =>
    let v := f y
    let b := if v < s then (y,v) else (x,s)
    let r := loop f b.1 b.2 ys
    (r.1,r.2+1)

def choose (f : A → ℤ) (xs : List A) (hn : xs ≠ []) : A × ℕ :=
  match xs with
  | [] => False.elim (hn rfl)
  | y::ys => let r := loop f y (f y) ys; (r.1,r.2+1)

theorem loop_spec (f : A → ℤ) (g : A → ℚ)
    (h : ∀ a b, f a < f b ↔ g a < g b) (x : A) (xs : List A) :
    loop f x (f x) xs = ((scan g (x,g x) xs).1,xs.length) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : f y < f x
    · simp only [loop,scan,if_pos hy,if_pos ((h _ _).mp hy),ih,List.length_cons]
    · simp only [loop,scan,if_neg hy,if_neg (mt (h _ _).mpr hy),ih,List.length_cons]

theorem choose_spec (f : A → ℤ) (g : A → ℚ) (k : ℚ) (hk : 0 < k)
    (h : ∀ a, (f a:ℚ) = k * g a) (xs : List A) (hn : xs ≠ []) :
    choose f xs hn = (selectMin g xs hn,xs.length) := by
  have lt (a b) : f a < f b ↔ g a < g b := by
    rw [← Int.cast_lt (R := ℚ),h,h,mul_lt_mul_iff_right₀ hk]
  cases xs with
  | nil => contradiction
  | cons x xs => simp only [choose,selectMin,loop_spec f g lt,List.length_cons]

structure Table (E : Type) (n : ℕ) where
  D : ℕ
  a : E → ℤ
  b : E → ℤ
  flow : E → ℤ
  point : Fin n → E → ℤ
  signs : Fin n → E → Fin 11 → ℤ

variable {n : ℕ}
def numerator (d : Table E n) (r : Fin n × S) (e : E) : ℤ :=
  12*d.D*d.point r.1 e + 42*d.flow e +
    d.D*(∑ j, if r.2 j then d.signs r.1 e j else -(d.signs r.1 e j))

def term (a b L x : ℤ) :=
  (a-b)*x + (a+b)*(|x|+2*max (L-|x|) 0)

def score [Fintype E] (d : Table E n) (r : Fin n × S) :=
  ∑ e, term (d.a e) (d.b e) (53*d.D) (numerator d r e)

theorem scale_term (p : Price) (C L x : ℚ) (hL : 0 ≤ L)
    (a b l u : ℤ) (ha : (a:ℚ) = C*p.a) (hb : (b:ℚ) = C*p.b)
    (hl : (l:ℚ) = L) (hu : (u:ℚ) = L*x) :
    (term a b l u:ℚ) = 2*C*L*φ p x := by
  unfold term φ ψ Price.c
  push_cast
  rw [ha,hb,hl,hu,abs_mul,abs_of_nonneg hL]
  have he : max (L - L*|x|) 0 = L * max (1-|x|) 0 := by
    rw [mul_max_of_nonneg _ _ hL,mul_zero,mul_sub,mul_one]
  rw [he]; ring

variable [Fintype E] {G : Graph V E} {p : E → Price} {f t : E → ℚ}
variable (R : Run G p f t) (D : ℕ) (C : ℚ)

def table : Table E R.b.n where
  D := D
  a e := ⌊C*(p e).a⌋
  b e := ⌊C*(p e).b⌋
  flow e := ⌊D*f e⌋
  point i e := ⌊R.b.pt i e⌋
  signs i e j := ⌊R.z i e j⌋

theorem fl {x : ℚ} (h : Whole x) : (⌊x⌋:ℚ) = x := by
  obtain ⟨k,rfl⟩ := h; simp

theorem num_eq (hf : ∀ e, Whole (D*f e)) (r : Fin R.b.n × S) (e : E) :
    (numerator (table R D C) r e : ℚ) = 53*D*perturbFamily R.b R.z r e := by
  have hz := (incidence G (z := R.z r.1) (R.pack r.1) (R.orient r.1) e).unit
  have h (j) : Whole (R.z r.1 e j) := by
    rcases hz j with h|h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩
  simp only [numerator,table,perturbFamily,perturb,toss]
  push_cast
  simp only [fl (hf e),fl (R.b.near r.1 e).1,fun j => fl (h j)]
  ring

theorem score_eq (hf : ∀ e, Whole (D*f e))
    (hp : ∀ e, Whole (C*(p e).a) ∧ Whole (C*(p e).b)) (r : Fin R.b.n × S) :
    (score (table R D C) r:ℚ) = 2*C*(53*D)*value p (perturbFamily R.b R.z r) := by
  rw [score,Int.cast_sum,value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact scale_term _ _ _ _ (by positivity) _ _ _ _ (fl (hp e).1) (fl (hp e).2)
    (by simp [table]) (num_eq R D C hf r e)

def search (d : Table E R.b.n) := choose (score d) (pairs R.b.n) (pairs_nonempty R.b)

theorem search_spec (hd : 0 < D) (hc : 0 < C) (hf : ∀ e, Whole (D*f e))
    (hp : ∀ e, Whole (C*(p e).a) ∧ Whole (C*(p e).b)) :
    search R (table R D C) = (bestPair p R.b R.z,R.b.n*2048) := by
  rw [search,choose_spec _ (fun r => value p (perturbFamily R.b R.z r)) (2*C*(53*D))
    (by positivity) (score_eq R D C hf hp),pairs_length]
  rfl

theorem prices_grid (p : E → Price) :
    ∃ B : ℚ, 0 < B ∧ ∀ e, Whole (B*(p e).a) ∧ Whole (B*(p e).b) := by
  obtain ⟨B,hb,h⟩ := scale_cost p
  refine ⟨B,hb,fun e => ?_⟩
  obtain ⟨i,hi⟩ := h [(e,true)]
  obtain ⟨j,hj⟩ := h [(e,false)]
  exact ⟨⟨i,by rw [mul_comm]; simpa [cost,fare] using hi⟩,
    ⟨j,by rw [mul_comm]; simpa [cost,fare] using hj⟩⟩

theorem dispatch (T : Trace G p) (h : Paper.Short T D) :
    ∃ B : ℚ, 0 < B ∧
      search T.A.R (table T.A.R D B) =
        (bestPair (prices p (negdir T.v.net)) T.A.R.b T.A.R.z,T.A.R.b.n*2048) ∧
      (search T.A.R (table T.A.R D B)).2 ≤ 2048*(Fintype.card E+1) := by
  obtain ⟨B,hb,hp⟩ := prices_grid (prices p (negdir T.v.net))
  have he := search_spec T.A.R D B h.1 hb (Paper.switched_grid h.2.2.1) hp
  refine ⟨B,hb,he,?_⟩
  rw [he]
  simpa only [pairs_length] using T.A.pair_count
end WPP.IntSearch
