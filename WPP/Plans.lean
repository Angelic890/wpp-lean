import WPP.Packing
namespace WPP
variable {V E : Type} [Fintype E] (G : Graph V E)

/-- Signed net flow and total traversal counts. -/
structure Plan (E : Type) where
  net : E → ℚ
  vol : E → ℚ

def Plan.cost (p : E → Price) (w : Plan E) := ∑ e, charge (p e) (w.net e) (w.vol e)

def Valid (w : Plan E) :=
  Balanced G w.net ∧ ∀ e, Whole (w.net e) ∧ 1 ≤ w.vol e ∧ |w.net e| ≤ w.vol e ∧
    EvenQ (w.vol e - w.net e)

def Relaxed (w : Plan E) :=
  Balanced G w.net ∧ (∀ e, 1 ≤ w.vol e ∧ |w.net e| ≤ w.vol e) ∧
    OddCuts G (fun e => w.vol e - 1)

theorem multiplicities (x r : ℚ) :
    (Whole x ∧ 1 ≤ r ∧ |x| ≤ r ∧ EvenQ (r-x)) ↔
    ∃ a b : ℕ, x = (a:ℚ) - b ∧ r = (a:ℚ) + b ∧ 1 ≤ a+b := by
  constructor
  · rintro ⟨⟨k,hk⟩, hr,h,⟨j,hj⟩⟩
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have ha : (0:ℤ) ≤ k+j := by exact_mod_cast (show (0:ℚ) ≤ (k:ℚ)+j by linarith)
    have hb : (0:ℤ) ≤ j := by exact_mod_cast (show (0:ℚ) ≤ (j:ℚ) by linarith)
    have h' : (1:ℤ) ≤ k+j+j := by exact_mod_cast (show (1:ℚ) ≤ (k:ℚ)+j+j by linarith)
    have ca : ((k+j).toNat:ℚ) = (k:ℚ)+j := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg ha,Int.cast_add]
    have cb : (j.toNat:ℚ) = (j:ℚ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hb]
    exact ⟨(k+j).toNat,j.toNat,by linarith,by linarith,by omega⟩
  · rintro ⟨a,b,rfl,rfl,h⟩
    refine ⟨⟨(a:ℤ)-b,by push_cast; rfl⟩, by exact_mod_cast h, ?_, ⟨b,by push_cast; ring⟩⟩
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℚ) a, Nat.cast_nonneg (α := ℚ) b]

theorem charge_counts (p : Price) (a b : ℕ) :
    charge p ((a:ℚ)-b) ((a:ℚ)+b) = p.a*a+p.b*b := by unfold charge Price.c; ring

theorem valid_relaxed {w : Plan E} (h : Valid G w) : Relaxed G w := by
  refine ⟨h.1, fun e => ⟨(h.2 e).2.1,(h.2 e).2.2.1⟩,?_⟩
  intro X ho
  have hev := even_sum (G.cut X) (fun e => w.vol e-w.net e) (fun e _ => (h.2 e).2.2.2)
  rw [Finset.sum_sub_distrib] at hev
  have hes : EvenQ (∑ e ∈ G.cut X, w.vol e) := by
    simpa using hev.add (even_cross G h.1 (fun e => (h.2 e).1) X)
  have hc : (∑ e ∈ G.cut X, (1:ℚ)) < ∑ e ∈ G.cut X, w.vol e := by
    refine lt_of_le_of_ne (Finset.sum_le_sum fun e _ => (h.2 e).2.1) ?_
    intro eq
    rw [← eq] at hes; exact ho (by simpa using hes)
  obtain ⟨k,hk⟩ := hes
  have hn : ((G.cut X).card : ℤ) < 2*k := by
    rw [hk] at hc
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hc
    exact_mod_cast hc
  rw [Finset.sum_sub_distrib,hk]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show (1:ℤ) ≤ 2*k - (G.cut X).card by omega)

def original (f t : E → ℚ) : Plan E := ⟨f,fun e => 1+t e⟩

theorem lp_relaxed {f t : E → ℚ} (a : IsLP G f t) : Relaxed G (original f t) := by
  refine ⟨a.1,fun e => ?_, ?_⟩
  · have b := a.2.1 e
    simp only [original, abs_of_nonneg b.flow]; exact ⟨by linarith [b.excess],b.size⟩
  · simpa [original] using a.2.2

def liftVol (x : ℚ) := |x|+2*max (1-|x|) 0
def direct (g : E → ℚ) : Plan E := ⟨g,fun e => liftVol (g e)⟩

theorem lift_whole {x : ℚ} (h : Whole x) :
    1 ≤ liftVol x ∧ |x| ≤ liftVol x ∧ EvenQ (liftVol x-x) := by
  obtain ⟨k,rfl⟩ := h
  unfold liftVol
  rcases lt_trichotomy k 0 with hn|hn|hn
  · have hk : (k:ℚ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rw [abs_of_neg (by linarith), max_eq_right (by linarith)]
    exact ⟨by linarith,by linarith, -k,by push_cast; ring⟩
  · subst k; norm_num; exact ⟨1,by norm_num⟩
  · have hk : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [abs_of_pos (by linarith), max_eq_right (by linarith)]
    exact ⟨by linarith,by linarith, 0,by simp⟩

theorem direct_valid {g : E → ℚ} (b : Balanced G g) (h : ∀ e, Whole (g e)) :
    Valid G (direct g) := ⟨b,fun e => ⟨h e,lift_whole (h e)⟩⟩

theorem direct_cost (p : E → Price) (g : E → ℚ) :
    Plan.cost p (direct g) = ∑ e, φ (p e) (g e) := rfl

def augment (r g : E → ℚ) : Plan E := ⟨g,fun e => max (r e) |g e|⟩

theorem aug_valid {r g : E → ℚ} (b : Balanced G g) (hr : ∀ e, Whole (r e))
    (h : ∀ e, 1 ≤ r e) (d : ∀ e, EvenQ (g e-r e)) : Valid G (augment r g) := by
  refine ⟨b,fun e => ?_⟩
  obtain ⟨i,hi⟩ := hr e
  obtain ⟨j,hj⟩ := d e
  have hg : g e = ((i+2*j : ℤ):ℚ) := by push_cast; linarith
  refine ⟨⟨_,hg⟩, (h e).trans (le_max_left _ _), le_max_right _ _,?_⟩
  change EvenQ (max (r e) |g e| - g e)
  rcases le_total |g e| (r e) with ha|ha
  · rw [max_eq_left ha]; exact ⟨-j,by push_cast; linarith⟩
  · rw [max_eq_right ha]
    rcases le_total 0 (g e) with hh|hh
    · rw [abs_of_nonneg hh, sub_self]; exact EvenQ.zero
    · rw [abs_of_nonpos hh]; exact ⟨-(i+2*j),by rw [hg]; push_cast; ring⟩
end WPP
