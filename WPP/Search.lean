import WPP.Main
import WPP.Decomposition

namespace WPP

/-- A left-to-right scan. The score of the incumbent is cached. -/
def scan {A : Type} (f : A → ℚ) (best : A × ℚ) : List A → A × ℚ
  | [] => best
  | x :: xs =>
    let v := f x
    scan f (if v < best.2 then (x,v) else best) xs

theorem scan_spec {A : Type} (f : A → ℚ) (xs : List A) (x : A) :
    let b := scan f (x,f x) xs
    b.2 = f b.1 ∧ b.2 ≤ f x ∧ ∀ y ∈ xs, b.2 ≤ f y := by
  induction xs generalizing x with
  | nil => simp [scan]
  | cons y ys ih =>
    simp only [scan]
    split
    next h =>
      obtain ⟨hv,hy,hz⟩ := ih y
      exact ⟨hv,hy.trans h.le,fun i hi => (List.mem_cons.mp hi).elim
        (fun e => e.symm ▸ hy) (hz i)⟩
    next h =>
      obtain ⟨hv,hx,hz⟩ := ih x
      exact ⟨hv,hx,fun i hi => (List.mem_cons.mp hi).elim
        (fun e => e.symm ▸ hx.trans (le_of_not_gt h)) (hz i)⟩

def selectMin {A : Type} (f : A → ℚ) (xs : List A) (h : xs ≠ []) : A :=
  match xs with
  | [] => False.elim (h rfl)
  | x::ys => (scan f (x,f x) ys).1

theorem select_spec {A : Type} (f : A → ℚ) (xs : List A) (h : xs ≠ []) (i : A)
    (hi : i ∈ xs) : f (selectMin f xs h) ≤ f i := by
  cases xs with
  | nil => contradiction
  | cons x ys =>
    obtain ⟨he,hl,hr⟩ := scan_spec f ys x
    simp only [selectMin]
    rw [← he]
    exact (List.mem_cons.mp hi).elim (fun e => e.symm ▸ hl) (hr i)

def signsList : (n : ℕ) → List (Signs n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 =>
    let u := signsList n
    u.map (fun s => Fin.cons true s) ++ u.map (fun s => Fin.cons false s)

theorem all_signs {n : ℕ} (s : Signs n) : s ∈ signsList n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (by funext i; exact Fin.elim0 i)
  | succ n ih =>
    rw [signsList, List.mem_append]
    have he := Fin.cons_self_tail s
    cases h : s 0
    · right; exact List.mem_map.mpr ⟨_,ih (Fin.tail s),by rw [← h]; exact he⟩
    · left; exact List.mem_map.mpr ⟨_,ih (Fin.tail s),by rw [← h]; exact he⟩

@[simp] theorem signs_length (n : ℕ) : (signsList n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [signsList,ih,pow_succ,mul_two]

def pairs (n : ℕ) : List (Fin n × S) :=
  (List.finRange n).flatMap fun i => (signsList 11).map (fun s => (i,s))

theorem pairs_all {n : ℕ} (r : Fin n × S) : r ∈ pairs n := by
  exact List.mem_flatMap.mpr ⟨r.1,List.mem_finRange _, List.mem_map.mpr ⟨r.2,all_signs _,rfl⟩⟩

theorem pairs_length (n : ℕ) : (pairs n).length = n * 2048 := by
  simp [pairs,List.length_flatMap,List.map_const',List.sum_replicate,smul_eq_mul]

variable {E V : Type} [Fintype E] {G : Graph V E} {f : E → ℚ}

theorem Blend.nonempty (b : Blend G f) : List.finRange b.n ≠ [] := by
  obtain ⟨i,_⟩ := b.law.choose_le (fun _ => 0)
  exact List.ne_nil_of_mem (List.mem_finRange i)

def Blend.minPoint (b : Blend G f) (F : (E → ℚ) → ℚ) :=
  selectMin (fun i => F (b.pt i)) (List.finRange b.n) b.nonempty

theorem Blend.bound (b : Blend G f) (F : (E → ℚ) → ℚ) :
    F (b.pt (b.minPoint F)) ≤ b.law.ev (fun i => F (b.pt i)) :=
  b.law.lower fun i => select_spec (fun j => F (b.pt j)) _ b.nonempty i (List.mem_finRange i)

def perturbFamily (b : Blend G f) (z : Fin b.n → E → Dir) (r : Fin b.n × S) (e : E) :=
  perturb (f e) (b.pt r.1 e) (z r.1 e) r.2

theorem pairs_nonempty (b : Blend G f) : pairs b.n ≠ [] := by
  obtain ⟨i,_⟩ := b.law.choose_le (fun _ => 0)
  exact List.ne_nil_of_mem (pairs_all (i,fun _ => true))

def bestPair (p : E → Price) (b : Blend G f) (z : Fin b.n → E → Dir) :=
  selectMin (fun r => value p (perturbFamily b z r)) (pairs b.n) (pairs_nonempty b)

def chosen (p : E → Price) (b : Blend G f) (z : Fin b.n → E → Dir) :=
  perturbFamily b z (bestPair p b z)

theorem pair_bound (p : E → Price) (b : Blend G f) (z : Fin b.n → E → Dir) :
    value p (chosen p b z) ≤ b.law.ev (fun i =>
      (fair 11).ev (fun s => value p (perturbFamily b z (i,s)))) :=
  b.law.lower fun i => (fair 11).lower fun s =>
    select_spec (fun r => value p (perturbFamily b z r)) _ (pairs_nonempty b) (i,s) (pairs_all _)

end WPP
