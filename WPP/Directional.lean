import WPP.Encoding
/-! The LP in the directional variables of the paper. -/
namespace WPP.Paper
variable {E V : Type} [Fintype E] (G : Graph V E) (p : E → Price)

def flux (f : E → ℚ) (X : V → Bool) :=
  ∑ e, (lamp X (G.src e) - lamp X (G.dst e))*f e

theorem flux_eq (f : E → ℚ) (X : V → Bool) :
    flux G f X = divergence G f X := by
  unfold flux divergence Graph.cut
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  cases h : X (G.src e) <;> cases k : X (G.dst e) <;> simp [h,k,lamp,Graph.dir]

variable [DecidableEq V]
def node (f : E → ℚ) (v : V) :=
  ∑ e, ((if G.src e=v then (1:ℚ) else 0) - (if G.dst e=v then (1:ℚ) else 0))*f e

theorem node_eq (f : E → ℚ) (v : V) :
    node G f v = flux G f (J.single v) := by simp [node,flux,lamp,J.single]

theorem nodes [Fintype V] (f : E → ℚ) : Balanced G f ↔ ∀ v, node G f v = 0 := by
  constructor
  · intro h v
    rw [node_eq,flux_eq]; exact h _
  · intro h X
    let A := Finset.univ.filter (fun v => X v = true)
    have one (w : V) : (∑ v ∈ A, if w=v then (1:ℚ) else 0) = lamp X w := by
      simp [A,lamp,Finset.sum_ite_eq]
    change divergence G f X = 0
    rw [← flux_eq]
    have he : flux G f X = ∑ v ∈ A, node G f v := by
      unfold flux node
      rw [Finset.sum_comm (s := A)]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_mul,Finset.sum_sub_distrib,one,one]
    rw [he]
    exact Finset.sum_eq_zero fun v _ => h v

def LP (a b t : E → ℚ) :=
  (∀ v, node G (fun e => a e - b e) v = 0) ∧
  (∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ t e ∧ a e + b e = 1 + t e) ∧
  ∀ X, (G.cut X).card % 2 = 1 → 1 ≤ ∑ e ∈ G.cut X, t e

def obj (a b : E → ℚ) := ∑ e, ((p e).a*a e + (p e).b*b e)
def plan (a b : E → ℚ) : Plan E := ⟨fun e => a e-b e,fun e => a e+b e⟩
def plus (w : Plan E) (e : E) := (w.vol e + w.net e)/2
def minus (w : Plan E) (e : E) := (w.vol e - w.net e)/2

theorem exact_cost (a b : E → ℚ) : obj p a b = (plan a b).cost p := by
  apply Finset.sum_congr rfl
  intro e _
  simp only [plan,charge,Price.c]; ring

omit [Fintype E] in
theorem inverse (w : Plan E) : plan (plus w) (minus w) = w := by
  cases w with
  | mk f t =>
    apply congrArg₂ Plan.mk <;> funext e <;> simp [plus,minus] <;> ring

variable [Fintype V]
theorem model_iff (a b t : E → ℚ) :
    LP G a b t ↔ Relaxed G (plan a b) ∧ t = extra (plan a b) := by
  constructor
  · rintro ⟨h,h1,h2⟩
    have he : t = extra (plan a b) := by
      funext e; simp only [extra,plan]; linarith [(h1 e).2.2.2]
    refine ⟨⟨(nodes G _).mpr h,?_,?_⟩,he⟩
    · intro e
      obtain ⟨ha,hb,ht,heq⟩ := h1 e
      simp only [plan,abs_le]; exact ⟨by linarith,by linarith,by linarith⟩
    · intro X hx
      rw [he] at h2
      exact h2 X ((DS.odd_iff _).mp hx)
  · rintro ⟨h,rfl⟩
    refine ⟨(nodes G _).mp h.1,?_,fun X hx => h.2.2 X ((DS.odd_iff _).mpr hx)⟩
    intro e
    obtain ⟨hh,hl,hu⟩ := And.intro (h.2.1 e).1 (abs_le.mp (h.2.1 e).2)
    simp only [plan,extra] at *
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem translation {w : Plan E} (hw : Relaxed G w) :
    LP G (plus w) (minus w) (extra w) := by
  rw [model_iff,inverse]; exact ⟨hw,rfl⟩

theorem objective (w : Plan E) : obj p (plus w) (minus w) = w.cost p := by
  rw [exact_cost,inverse]

theorem optimum (T : Trace G p) :
    LP G (plus T.v) (minus T.v) (extra T.v) ∧
    ∀ a b t, LP G a b t → obj p (plus T.v) (minus T.v) ≤ obj p a b := by
  refine ⟨translation G T.feasible,?_⟩
  intro a b t h
  rw [objective,exact_cost]
  exact T.optimal _ ((model_iff G _ _ _).mp h).1
end WPP.Paper
