import WPP.Bounded
namespace WPP.Mixed

variable {E V : Type}
def Allowed (arc : E → Bool) (l : List (Arc E)) : Prop :=
  ∀ a ∈ l, arc a.1 = true → a.2 = true

def penalty (p : E → Price) (arc : E → Bool) (B : ℚ) (h : 0 ≤ B) (e : E) : Price :=
  if arc e then ⟨(p e).a, 2*B+1,(p e).ha,by linarith⟩ else p e

theorem price_pos (p : E → Price) (a : Arc E) : 0 ≤ fare p a := by
  unfold fare; split
  · exact (p _).ha
  · exact (p _).hb

theorem cost_pos (p : E → Price) (l : List (Arc E)) : 0 ≤ cost p l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    unfold cost at *
    rw [total_cons]; exact add_nonneg (price_pos _ _) ih

theorem preserved (p : E → Price) (arc : E → Bool) {B : ℚ} (h : 0 ≤ B)
    {l : List (Arc E)} (ha : Allowed arc l) :
    cost (penalty p arc B h) l = cost p l := by
  unfold cost total
  apply congrArg List.sum
  apply List.map_congr_left
  intro a he
  cases hn : arc a.1
  · simp [fare,penalty,hn]
  · simp [fare,penalty,hn,ha a he hn]

theorem exclusion (p : E → Price) (arc : E → Bool) {B : ℚ} (h : 0 ≤ B)
    {l : List (Arc E)} (hc : cost (penalty p arc B h) l < 2*B+1) : Allowed arc l := by
  intro a he ha
  by_contra hb
  obtain ⟨u,v,rfl⟩ := List.append_of_mem he
  let p' := penalty p arc B h
  have hp : fare p' a = 2*B+1 := by simp [p',fare,penalty,ha,hb]
  change total (u++a::v) (fare p') < _ at hc
  rw [total_append,total_cons,hp] at hc
  have hu := cost_pos p' u
  have hv := cost_pos p' v
  unfold cost at hu hv
  linarith

/-- The input feasible walk supplies a finite penalty. Symmetric undirected
links are the special case p.a = p.b on each non-arc. -/
theorem transfer [Fintype E] [Nonempty V] (G : Graph V E) (conn : Connected G)
    (ej : JoinProperty G) (ds : PackProperty G) (p : E → Price) (arc : E → Bool)
    (known : List (Arc E)) (ht : Tour G known) (ha : Allowed arc known)
    (v : Plan E) (hv : Relaxed G v)
    (opt : let w := penalty p arc (cost p known) (cost_pos p known)
           ∀ x, Relaxed G x → v.cost w ≤ x.cost w) :
    ∃ l, Tour G l ∧ Allowed arc l ∧ l.length ≤ Fintype.card E*(4*Fintype.card E+4) ∧
      ∀ k, Tour G k → Allowed arc k → cost p l ≤ (20923/14011)*cost p k := by
  let w := penalty p arc (cost p known) (cost_pos p known)
  obtain ⟨l,_,_,_,hl,_,_,hc,hlen,_⟩ := ratio_with_size G w conn ej ds v hv opt
  have h := hc known ht
  have hk : cost w known = cost p known := preserved p arc _ ha
  rw [hk] at h
  have hw : Allowed arc l := exclusion p arc (cost_pos p known)
    (show cost w l < 2*cost p known+1 by linarith [cost_pos p known])
  refine ⟨l,hl,hw,hlen,?_⟩
  intro k h' ha'
  rw [← preserved p arc (cost_pos p known) hw,← preserved p arc (cost_pos p known) ha']
  exact hc k h'
end WPP.Mixed
