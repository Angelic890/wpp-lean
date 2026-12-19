import WPP.Contract
/-! Uncrossing tight odd cuts at a common incident edge. -/
namespace WPP.DS
variable {E V : Type} [Fintype E] (G : Graph V E)

def delta (X : V → Bool) (e : E) : ℕ := if X (G.src e) ≠ X (G.dst e) then 1 else 0
theorem delta_sum (X : V → Bool) : (G.cut X).card = ∑ e, delta G X e := by
  simp only [delta,Finset.sum_boole,Graph.cut,Nat.cast_id]

theorem parity (X Y : V → Bool) :
    ((G.cut X).card + (G.cut Y).card) % 2 =
      (G.cut (fun v => X v ^^ Y v)).card % 2 := by
  obtain ⟨k,h⟩ := J.parity_xor G (fun _ => 1) (fun _ => ⟨1,by norm_num⟩) X Y
  simp only [J.mass_one] at h
  have h' : ((G.cut X).card : ℤ) + (G.cut Y).card -
      (G.cut (fun v => X v ^^ Y v)).card = 2*k := by exact_mod_cast h
  omega

def cu (X Y : V → Bool) := fun u => X u || Y u
def ci (X Y : V → Bool) := fun u => X u && Y u
def cd (X Y : V → Bool) := fun u => X u && !Y u

theorem submod (X Y : V → Bool) :
    (G.cut (cu X Y)).card + (G.cut (ci X Y)).card ≤ (G.cut X).card + (G.cut Y).card := by
  simp only [delta_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  unfold delta cu ci
  cases X (G.src e) <;> cases Y (G.src e) <;> cases X (G.dst e) <;>
    cases Y (G.dst e) <;> decide

theorem posimod (X Y : V → Bool) (i : E) (h : i ∈ G.cut (ci X Y))
    (hx : i ∈ G.cut X) (hy : i ∈ G.cut Y) :
    (G.cut (cd X Y)).card + (G.cut (cd Y X)).card < (G.cut X).card + (G.cut Y).card := by
  simp only [delta_sum,← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro e _
    unfold delta cd
    cases X (G.src e) <;> cases Y (G.src e) <;> cases X (G.dst e) <;>
      cases Y (G.dst e) <;> decide
  · refine ⟨i,Finset.mem_univ _,?_⟩
    simp only [cross,ci] at h hx hy
    unfold delta cd
    revert h hx hy
    cases X (G.src i) <;> cases Y (G.src i) <;> cases X (G.dst i) <;>
      cases Y (G.dst i) <;> decide

def Tight (v : V) (X : V → Bool) := X v = false ∧ (G.cut X).card = 23

theorem uncross (big : Big G) {v : V} {X Y : V → Bool}
    (hx : Tight G v X) (hy : Tight G v Y) (i : E)
    (hi : i ∈ G.cut (ci X Y)) (h1 : i ∈ G.cut X) (h2 : i ∈ G.cut Y) :
    Tight G v (cu X Y) := by
  obtain ⟨vx,cx⟩ := hx
  obtain ⟨vy,cy⟩ := hy
  refine ⟨by simp [cu,vx,vy],?_⟩
  have hp := parity G (cu X Y) (ci X Y)
  have heq : (fun w => cu X Y w ^^ ci X Y w) = (fun w => X w ^^ Y w) := by
    funext w; unfold cu ci; cases X w <;> cases Y w <;> rfl
  rw [heq,← parity G X Y] at hp
  have hdiff (A B : V → Bool) :
      ((G.cut A).card + (G.cut (ci X Y)).card) % 2 =
        (G.cut (cd A B)).card % 2 ∨ ci X Y ≠ ci A B := by
    by_cases hh : ci X Y = ci A B
    · left
      rw [hh,parity]
      congr 3
      funext w; unfold cd ci; cases A w <;> cases B w <;> rfl
    · exact .inr hh
  have ha := (hdiff X Y).resolve_right (by simp)
  have hb := (hdiff Y X).resolve_right (by
    intro hn; apply hn; funext w; unfold ci; exact Bool.and_comm _ _)
  by_cases odd : (G.cut (ci X Y)).card % 2 = 1
  · have h₁ := big _ odd
    have h₂ := big (cu X Y) (by omega)
    have := submod G X Y
    omega
  · have h₁ := big (cd X Y) (by omega)
    have h₂ := big (cd Y X) (by omega)
    have := posimod G X Y i hi h1 h2
    omega

variable [DecidableEq V]
def other (v : V) (e : E) : V := if G.src e = v then G.dst e else G.src e

theorem ends_at (v : V) {e} (h : e ∈ G.cut (J.single v)) :
    (G.src e = v ∧ G.dst e = other G v e) ∨ (G.dst e = v ∧ G.src e = other G v e) := by
  by_cases hs : G.src e = v
  · exact .inl ⟨hs,by simp [other,hs]⟩
  have hd : G.dst e = v := by
    by_contra hn; simp [cross,J.single,hs,hn] at h
  exact .inr ⟨hd,by simp [other,hs]⟩

theorem incident (v : V) {e} (h : e ∈ G.cut (J.single v)) (X : V → Bool) :
    e ∈ G.cut X ↔ X (other G v e) ≠ X v := by
  rw [cross]
  rcases ends_at G v h with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,ne_comm]
  · rw [a,b]

theorem outside (big : Big G) {v} (pos : 0 < (G.cut (J.single v)).card)
    (ev : (G.cut (J.single v)).card % 2 = 0) {X} (ht : Tight G v X) :
    ∃ j ∈ G.cut (J.single v), X (other G v j) = false := by
  classical
  by_contra! hn
  obtain ⟨vx,hx⟩ := ht
  have sub : G.cut (J.single v) ⊆ G.cut X := by
    intro j hj
    rw [incident G v hj,vx]
    exact hn j hj
  let Z := fun w => X w ^^ J.single v w
  have eq : G.cut Z = G.cut X \ G.cut (J.single v) := by
    ext e
    rw [Finset.mem_sdiff,xor_cut G X (J.single v)]
    exact or_iff_left (fun h => h.1 (sub h.2))
  have h : (G.cut Z).card + (G.cut (J.single v)).card = (G.cut X).card := by
    rw [eq,Finset.card_sdiff_add_card_eq_card sub]
  have := big Z (by omega)
  omega
end WPP.DS
