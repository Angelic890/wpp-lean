import WPP.Guarantee
/-! The ten-edge example. Each occurrence carries its edge index and direction. -/
namespace WPP.Example
inductive Vertex where
  | a | b | c | d
  deriving DecidableEq, Inhabited
open Vertex
abbrev Idx := Fin 10

def G : Graph Vertex Idx where
  src := ![a,c,a,b,c,d,a,b,c,d]
  dst := ![b,d,b,a,d,c,c,d,b,a]

def p (i : Idx) : Price :=
  if i.val < 2 then ⟨1,1,by norm_num, by norm_num⟩
  else if i.val < 8 then ⟨0,3,le_rfl,by norm_num⟩
  else ⟨1,3,by norm_num,by norm_num⟩

def f : Idx → ℚ := ![0,0,2,2,2,2,1,1,1,1]
def t : Idx → ℚ := ![0,0,1,1,1,1,0,0,0,0]

def W₁ : List (Arc Idx) :=
  [(0,true),(0,false),(2,true),(3,true),(2,true),(3,true),(6,true),
   (1,true),(1,false),(4,true),(5,true),(4,true),(5,true),(8,true),(7,true),(9,true)]
def W₂ : List (Arc Idx) :=
  [(0,true),(3,true),(2,true),(3,true),(6,true),(1,true),(5,true),
   (4,true),(5,true),(8,true),(7,true),(9,true),(6,true),(8,true),(7,true),(9,true)]
def W₃ : List (Arc Idx) :=
  [(0,true),(3,true),(2,true),(3,true),(2,true),(3,true),(6,true),
   (1,true),(5,true),(4,true),(5,true),(4,true),(5,true),(8,true),(7,true),(9,true)]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000


def chain : Vertex → List (Arc Idx) → Vertex → Bool
  | u, [], v => decide (u = v)
  | u, i::l, v => decide (u = tail G i) && chain (head G i) l v

theorem chain_sound (l : List (Arc Idx)) (u v : Vertex) (h : chain u l v = true) :
    Walk G u l v := by
  induction l generalizing u with
  | nil =>
    simp [chain] at h
    subst u; exact Walk.nil _
  | cons i l ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.1]; exact Walk.cons (ih _ h.2)

theorem candidate_tours : Tour G W₁ ∧ Tour G W₂ ∧ Tour G W₃ := by
  refine ⟨⟨⟨a,chain_sound W₁ a a (by decide +kernel)⟩,?_⟩,
    ⟨⟨a,chain_sound W₂ a a (by decide +kernel)⟩,?_⟩,
    ⟨⟨a,chain_sound W₃ a a (by decide +kernel)⟩,?_⟩⟩
  all_goals intro e; exact ⟨true,by fin_cases e <;> decide⟩

theorem candidate_costs : cost p W₁ = 6 ∧ cost p W₂ = 6 ∧ cost p W₃ = 4 := by
  decide +kernel

def D : Dual Vertex Idx where
  n := 0
  X := Fin.elim0
  mult := Fin.elim0
  price := Fin.elim0
  edge := fun e => (p e).a

theorem feasibleDual : D.Feasible G p := by
  constructor
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro e
    simp only [D,Dual.load,Finset.univ_eq_empty,Finset.sum_empty]; exact (p e).ha
  · intro e
    simp [Dual.pot,D]
  · intro e
    simp [Dual.pot,D]
    fin_cases e <;> decide

theorem dual_four : D.objective = 4 := by
  simp only [Dual.objective,D]
  decide +kernel

theorem optimum : Tour G W₃ ∧ cost p W₃ = 4 ∧ (∀ l, Tour G l → 4 ≤ cost p l) := by
  refine ⟨candidate_tours.2.2,candidate_costs.2.2,?_⟩
  intro l hl
  obtain ⟨w,hv,he⟩ := tour_to_plan G p hl
  rw [← he,← dual_four]
  exact D.weak G p feasibleDual (valid_relaxed G hv)


def bits (i j k m : Bool) : Vertex → Bool
  | a => i
  | b => j
  | c => k
  | d => m

theorem cut_test : ∀ i j k m : Bool,
    divergence G f (bits i j k m) = 0 ∧
    ((G.cut (bits i j k m)).card % 2 = 0 ∨ 1 ≤ ∑ e ∈ G.cut (bits i j k m), t e) := by
  decide +kernel

theorem primal : IsLP G f t := by
  have h (X : Vertex → Bool) : divergence G f X = 0 ∧
      ((G.cut X).card % 2 = 0 ∨ 1 ≤ ∑ e ∈ G.cut X, t e) := by
    have he : bits (X a) (X b) (X c) (X d) = X := by funext u; cases u <;> rfl
    simpa only [he] using cut_test (X a) (X b) (X c) (X d)
  refine ⟨fun X => (h X).1,?_,?_⟩
  · intro i; fin_cases i <;> constructor <;> decide +kernel
  · intro X ho
    rcases (h X).2 with ht|ht
    · exfalso
      apply ho
      let n := (G.cut X).card
      have hn : n%2=0 := ht
      exact ⟨(n/2:ℕ),by exact_mod_cast (show n = 2*(n/2) by omega)⟩
    · exact ht

theorem lp_four : (original f t).cost p = 4 ∧ ∀ v, Relaxed G v → 4 ≤ v.cost p := by
  refine ⟨by decide +kernel,?_⟩
  intro v hv
  rw [← dual_four]
  exact D.weak G p feasibleDual hv

/-- A dual certificate for the doubled group-3 requirements. The multiplier
on the cut {a,b} is -1. The lower bound holds even for fractional plans. -/
def doubled : Idx → ℚ := ![1,1,1,1,1,1,2,2,1,1]
def DA : Dual Vertex Idx where
  n := 1
  X := fun _ => bits true true false false
  mult := fun _ => -1
  price := fun _ => 0
  edge := ![1,1,0,0,0,0,1,1,0,0]

theorem DA_feasible : DA.Feasible G p := by
  constructor
  · intro i; exact le_rfl
  · intro i he; exact (he rfl).elim
  · intro e; fin_cases e <;> decide +kernel
  · intro e; fin_cases e <;> decide +kernel
  · intro e; fin_cases e <;> decide +kernel

theorem doubled_lower (v : Plan Idx) (b : Balanced G v.net)
    (h : ∀ e, doubled e ≤ v.vol e ∧ |v.net e| ≤ v.vol e) : 6 ≤ v.cost p := by
  have hp (e) : 0 ≤ DA.edge e := by fin_cases e <;> decide +kernel
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    DA.edge_bound G p DA_feasible e _ _ (h e).2)
  rw [Finset.sum_add_distrib,DA.zero_pot G b,add_zero] at hs
  have he : (6:ℚ) = ∑ e, DA.edge e * doubled e := by decide +kernel
  rw [he]
  exact (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (h e).1 (hp e))).trans hs

def traversals (l : List (Arc Idx)) (e : Idx) :=
  total l (fun d => if d.1 = e then 1 else 0)
theorem W₂_doubled (e : Idx) : doubled e ≤ traversals W₂ e := by
  fin_cases e <;> decide +kernel

theorem lp_integral_net : (∑ e, φ (p e) (f e)) = 6 := by decide +kernel
end WPP.Example
