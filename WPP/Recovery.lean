import WPP.Euler
namespace WPP
variable {E V : Type} [Fintype E] (G : Graph V E)

def fare (p : E → Price) (a : Arc E) := if a.2 then (p a.1).a else (p a.1).b
def cost (p : E → Price) (l : List (Arc E)) := total l (fare p)

def Represents (l : List (Arc E)) (a b : E → ℕ) :=
  ∀ h : Arc E → ℚ, total l h =
    ∑ e, ((a e:ℚ)*h (e,true)+(b e:ℚ)*h (e,false))

theorem encode (a b : E → ℕ) : ∃ l, Represents l a b := by
  classical
  suffices ∀ D : Finset E, ∃ l, ∀ h : Arc E → ℚ, total l h =
      ∑ e ∈ D, ((a e:ℚ)*h (e,true)+(b e:ℚ)*h (e,false)) from this Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert e D h ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨(List.replicate (a e) (e,true) ++ List.replicate (b e) (e,false)) ++ l,?_⟩
    intro f
    rw [total_append,total_append,hl, Finset.sum_insert h]
    simp [total,List.sum_replicate,nsmul_eq_mul]

theorem decode (l : List (Arc E)) : ∃ a b, Represents l a b := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 0,fun _ => 0,by intro f; simp⟩
  | cons d l ih =>
    obtain ⟨a,b,h⟩ := ih
    rcases d with ⟨e,s⟩
    cases s
    · refine ⟨a,fun j => (if j=e then 1 else 0)+b j,?_⟩
      intro f
      rw [total_cons,h f]
      push_cast
      simp only [add_mul, ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
        Finset.mem_univ,if_true]
      ring
    · refine ⟨fun j => (if j=e then 1 else 0)+a j,b,?_⟩
      intro f
      rw [total_cons,h f]
      push_cast
      simp only [add_mul, ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
        Finset.mem_univ,if_true]
      ring

variable {l : List (Arc E)} {a b : E → ℕ}

theorem coverage_iff (h : Represents l a b) : Covers l ↔ ∀ e, 1 ≤ a e+b e := by
  classical
  have one (e : E) : (∃ s, (e,s) ∈ l) ↔ 1 ≤ a e + b e := by
    let f := fun d : Arc E => if d.1 = e then (1:ℚ) else 0
    have he : total l f = (a e:ℚ)+b e := by
      rw [h]
      simp [f,mul_ite,Finset.sum_add_distrib]
    have hn (k : List (Arc E)) : 0 ≤ total k f := by
      induction k with
      | nil => simp
      | cons i k ih =>
        rw [total_cons]; apply add_nonneg _ ih
        unfold f; split <;> norm_num
    constructor
    · rintro ⟨s,hs⟩
      obtain ⟨u,v,hv⟩ := List.append_of_mem hs
      rw [hv,total_append,total_cons, show f (e,s) = 1 by simp [f]] at he
      exact_mod_cast (show (1:ℚ) ≤ (a e:ℚ)+b e by linarith [hn u,hn v])
    · intro ha
      by_contra! hne
      have hz : total l f = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨⟨i,s⟩,hi,rfl⟩ := List.mem_map.mp hx
        have he' : i ≠ e := by rintro rfl; exact hne s hi
        simp [f,he']
      have h' : (1:ℚ) ≤ (a e:ℚ)+b e := by exact_mod_cast ha
      linarith
  exact forall_congr' one

def counts (a b : E → ℕ) : Plan E :=
  ⟨fun e => (a e:ℚ)-b e,fun e => (a e:ℚ)+b e⟩

theorem rep_cost (p : E → Price) (h : Represents l a b) :
    cost p l = (counts a b).cost p := by
  rw [cost,h]
  simp only [counts, Plan.cost,charge_counts,fare,if_true,Bool.false_eq_true,if_false]
  apply Finset.sum_congr rfl; intro i _; ring

theorem rep_flux (h : Represents l a b) (X : V → Bool) :
    total l (flux G X) = divergence G (counts a b).net X := by
  rw [h, divergence,Graph.cut,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : X (G.src i) <;> cases hy : X (G.dst i) <;>
    simp [flux, tail, head, lamp, hx, hy, Graph.dir,counts] <;> ring

theorem recover [Nonempty V] (conn : Connected G) (p : E → Price)
    {w : Plan E} (valid : Valid G w) :
    ∃ k : List (Arc E), Tour G k ∧ cost p k = w.cost p ∧ (k.length:ℚ) = ∑ e, w.vol e := by
  choose a b ha hb hc using fun e => (multiplicities _ _).mp (valid.2 e)
  obtain ⟨l,h⟩ := encode a b
  have hw : w = counts a b := by
    cases w with
    | mk net vol =>
      exact congrArg₂ Plan.mk (funext ha) (funext hb)
  subst w
  have hbal : Conserves G l := fun X => (rep_flux G h X).trans (valid.1 X)
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨u,k,hk,hc',ht⟩ := extend_walk conn [] l (Walk.nil v) hbal ((coverage_iff h).mpr hc)
  refine ⟨k,⟨⟨u,hk⟩,hc'⟩,(ht (fare p)).trans (rep_cost p h),?_⟩
  have he := (ht (fun _ => (1:ℚ))).trans (h _)
  simpa [total,counts,List.sum_replicate] using he

theorem tour_to_plan (p : E → Price) (h : Tour G l) :
    ∃ w : Plan E, Valid G w ∧ w.cost p = cost p l := by
  obtain ⟨a,b,hrep⟩ := decode l
  obtain ⟨⟨v,hv⟩,hc⟩ := h
  refine ⟨counts a b,⟨?_,fun e => (multiplicities _ _).mpr
    ⟨a e,b e,rfl,rfl,(coverage_iff hrep).mp hc e⟩⟩,(rep_cost p hrep).symm⟩
  intro X
  change divergence G (counts a b).net X = 0
  rw [← rep_flux G hrep,hv.balance,sub_self]
end WPP
