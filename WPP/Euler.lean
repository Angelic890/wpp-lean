import WPP.Circuit
/-! Directed Euler circuits by extending a partial walk, rotating at a used vertex
when necessary. Loops and parallel edges have their original edge indices. -/
namespace WPP

abbrev Arc (E : Type) := E × Bool
variable {V E : Type} (G : Graph V E)

def tail (a : Arc E) := if a.2 then G.src a.1 else G.dst a.1
def head (a : Arc E) := if a.2 then G.dst a.1 else G.src a.1

inductive Walk : V → List (Arc E) → V → Prop where
  | nil (v) : Walk v [] v
  | cons {a l v} : Walk (head G a) l v → Walk (tail G a) (a :: l) v

def Covers (l : List (Arc E)) := ∀ e, ∃ b : Bool, (e,b) ∈ l
def Tour (l : List (Arc E)) := (∃ v, Walk G v l v) ∧ Covers l

def Connected : Prop :=
  ∀ X : V → Bool, (∃ v, X v = true) → (∃ v, X v = false) →
    ∃ e, X (G.src e) ≠ X (G.dst e)

def total {A : Type} (l : List A) (f : A → ℚ) : ℚ := (l.map f).sum

@[simp] theorem total_nil {A : Type} (f : A → ℚ) : total [] f = 0 := rfl
@[simp] theorem total_cons {A : Type} (a : A) (l : List A) (f : A → ℚ) :
    total (a::l) f = f a + total l f := by simp [total]
@[simp] theorem total_append {A : Type} (b c : List A) (f : A → ℚ) :
    total (b++c) f = total b f + total c f := by simp [total]

def flux (X : V → Bool) (a : Arc E) := lamp X (tail G a)-lamp X (head G a)
def Conserves (l : List (Arc E)) := ∀ X, total l (flux G X) = 0

variable {G} {v w : V} {l r : List (Arc E)}

theorem Walk.append {u : V} (h : Walk G v l w) (k : Walk G w r u) :
    Walk G v (l++r) u := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

theorem Walk.balance (h : Walk G v l w) (X : V → Bool) :
    total l (flux G X) = lamp X v - lamp X w := by
  induction h with
  | nil => simp
  | cons _ ih => rw [total_cons, ih, flux]; ring

theorem Walk.split (h : Walk G v (l++r) w) : ∃ u, Walk G v l u ∧ Walk G u r w := by
  induction l generalizing v with
  | nil => exact ⟨v, .nil v,h⟩
  | cons a l ih =>
    cases h with
    | cons h =>
      obtain ⟨u,hl,hr⟩ := ih h
      exact ⟨u,.cons hl,hr⟩

def Seen (G : Graph V E) (v : V) (l : List (Arc E)) (w : V) :=
  ∃ b c, l = b++c ∧ Walk G v b w ∧ Walk G w c v

theorem seen_arc (h : Walk G v l v) {a} (ha : a ∈ l) :
    Seen G v l (tail G a) ∧ Seen G v l (head G a) := by
  obtain ⟨b,c,rfl⟩ := List.append_of_mem ha
  obtain ⟨u,hb,hc⟩ := h.split
  cases hc with
  | cons h' =>
    exact ⟨⟨b,a::c,rfl,hb,.cons h'⟩,⟨b++[a],c,by simp,
      hb.append (.cons (.nil _)),h'⟩⟩

theorem no_out (G : Graph V E) (X : V → Bool) (l : List (Arc E))
    (hn : ∀ a ∈ l, X (tail G a) = false) : total l (flux G X) ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hb := ih (fun b h => hn b (by simp [h]))
    have ha := hn a (by simp)
    rw [total_cons]
    apply add_nonpos _ hb
    cases h : X (head G a) <;> norm_num [flux,lamp,ha,h]

theorem next_open (h : Walk G v l w) (hc : Conserves G (l++r)) (hw : w ≠ v) :
    ∃ a ∈ r, tail G a = w := by
  classical
  by_contra! hn
  let X := fun u => decide (u = w)
  have hr := no_out G X r (fun a ha => by simp [X,hn a ha])
  have hh := hc X
  rw [total_append,h.balance] at hh
  simp [lamp,X,Ne.symm hw] at hh
  linarith

theorem next_closed (conn : Connected G) (h : Walk G v l v) (hr : r ≠ [])
    (hc : Conserves G (l++r)) (cover : Covers (l++r)) :
    ∃ a ∈ r, Seen G v l (tail G a) := by
  classical
  by_contra! hn
  let X := fun u => decide (Seen G v l u)
  have hx : X v = true := decide_eq_true (show Seen G v l v from ⟨[],l,rfl,.nil _,h⟩)
  have hr₀ (a) (ha : a ∈ r) : X (tail G a) = false := by simp [X,hn a ha]
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil r hr
  obtain ⟨e,he⟩ := conn X ⟨v,hx⟩ ⟨_,hr₀ a ha⟩
  obtain ⟨b,hb⟩ := cover e
  have hd : X (tail G (e,b)) ≠ X (head G (e,b)) := by
    cases b
    · exact Ne.symm he
    · exact he
  rcases List.mem_append.mp hb with hm|hm
  · obtain ⟨ht,hh⟩ := seen_arc h hm
    exact hd (by simp [X,ht,hh])
  · have ht := hr₀ _ hm
    have hh : X (head G (e,b)) = true := by
      cases h' : X (head G (e,b)) <;> simp_all only [ne_eq,not_true_eq_false]
    have hf : flux G X (e,b) = -1 := by simp [flux,lamp,ht,hh]
    have hz := hc X
    rw [total_append,h.balance] at hz
    obtain ⟨s,t,hst⟩ := List.append_of_mem hm
    have hs := no_out G X s (fun i hi => hr₀ i (by rw [hst]; simp [hi]))
    have hu := no_out G X t (fun i hi => hr₀ i (by rw [hst]; simp [hi]))
    rw [hst,total_append,total_cons,hf] at hz
    linarith

theorem extend_walk (conn : Connected G) (l r : List (Arc E)) {v w : V}
    (h : Walk G v l w) (hc : Conserves G (l++r)) (cover : Covers (l++r)) :
    ∃ u k, Walk G u k u ∧ Covers k ∧ ∀ f : Arc E → ℚ, total k f = total (l++r) f := by
  by_cases hr : r = []
  · subst r
    have he : w = v := by
      by_contra hn
      obtain ⟨a,ha,_⟩ := next_open h hc hn
      simp at ha
    subst w
    exact ⟨v,l++[],by simpa using h,cover,fun _ => rfl⟩
  have step : ∃ a ∈ r, ∃ u L, Walk G u L (tail G a) ∧
      (∀ f : Arc E → ℚ, total L f = total l f) ∧ (∀ i, i ∈ l → i ∈ L) := by
    by_cases hv : w = v
    · subst w
      obtain ⟨a,ha,b,c,he,hb,hc'⟩ := next_closed conn h hr hc cover
      exact ⟨a,ha,_,c++b,hc'.append hb,fun f => by simp [he,add_comm],
        fun i hi => by simpa [he,or_comm] using hi⟩
    · obtain ⟨a,ha,he⟩ := next_open h hc hv
      exact ⟨a,ha,v,l,he.symm ▸ h,fun _ => rfl,fun _ hi => hi⟩
  obtain ⟨a,ha,u,L,hw,ht,hm⟩ := step
  obtain ⟨s,t,he⟩ := List.append_of_mem ha
  have eq (f : Arc E → ℚ) : total ((L++[a])++(s++t)) f = total (l++r) f := by
    simp only [total_append,he,total_cons,ht,total_nil]; ring
  have hb : Conserves G ((L++[a])++(s++t)) := fun X => (eq _).trans (hc X)
  have hcover : Covers ((L++[a])++(s++t)) := by
    intro e
    obtain ⟨b,hb⟩ := cover e
    refine ⟨b,?_⟩
    simp only [he,List.mem_append,List.mem_cons] at hb
    simp only [List.mem_append,List.mem_singleton]
    rcases hb with hh|(hh|hh|hh)
    · exact Or.inl (Or.inl (hm _ hh))
    · exact Or.inr (Or.inl hh)
    · exact Or.inl (Or.inr hh)
    · exact Or.inr (Or.inr hh)
  have hlt : (s++t).length < r.length := by simp [he]
  obtain ⟨u',k,hk,hv,heq⟩ := extend_walk conn (L++[a]) (s++t)
    (hw.append (.cons (.nil _))) hb hcover
  exact ⟨u',k,hk,hv,fun f => (heq f).trans (eq f)⟩
termination_by r.length

end WPP
