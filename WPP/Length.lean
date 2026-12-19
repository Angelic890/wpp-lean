import WPP.Run
namespace WPP
variable {V E : Type} [Fintype E] {G : Graph V E} {p : E → Price} {f t : E → ℚ}

theorem volume_sufficient {x B : ℚ} (hx : |x| ≤ B) (hb : 2 ≤ B) : liftVol x ≤ B := by
  unfold liftVol
  rcases le_total (1-|x|) 0 with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith [abs_nonneg x]

namespace Run
variable (R : Run G p f t)

theorem vol_first (e : E) : R.firstPlan.vol e ≤ 2*f e+4 := by
  have a := (R.lp.2.1 e).flow
  let i := R.b.minPoint (value p)
  apply volume_sufficient
  · obtain ⟨hl,hu⟩ := abs_lt.mp (R.b.near i e).2
    change |R.b.pt i e| ≤ _
    rw [abs_le]; constructor <;> linarith
  · linarith

theorem vol_second (e : E) : R.secondPlan.vol e ≤ 2*f e+4 := by
  have a := (R.lp.2.1 e).flow
  let i := R.aug.minPoint (fun v => (R.lifted v).cost p)
  have hr : req R.j e ≤ 2 := by rcases R.join.1 e with he|he <;> norm_num [req,he]
  change max (req R.j e) |req R.j e + 2 * R.aug.pt i e| ≤ _
  obtain ⟨hl,hu⟩ := abs_lt.mp (R.aug.near i e).2
  unfold shift twice at hl hu
  rw [max_le_iff,abs_le]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem chosen_small (e : E) : |chosen p R.b R.z e| ≤ 2*f e+1 := by
  let r := bestPair p R.b R.z
  have a := (R.lp.2.1 e).flow
  obtain ⟨hl,hu⟩ := abs_lt.mp (R.b.near r.1 e).2
  have hz := (incidence G (z := R.z r.1) (R.pack r.1) (R.orient r.1) e).unit
  have ha : (active (R.z r.1 e) : ℚ) ≤ 11 := by exact_mod_cast active_le (R.z r.1 e)
  obtain ⟨h1,h2⟩ := abs_le.mp ((magnitude hz r.2).trans ha)
  change |perturb (f e) (R.b.pt r.1 e) (R.z r.1 e) r.2| ≤ _
  unfold perturb
  rw [abs_le]; constructor <;> linarith

theorem vol_third (e : E) : R.thirdPlan.vol e ≤ 2*f e+4 := by
  let i := R.last.minPoint (value p)
  have a := (R.lp.2.1 e).flow
  apply volume_sufficient
  · obtain ⟨hl,hu⟩ := abs_lt.mp (R.last.near i e).2
    obtain ⟨h1,h2⟩ := abs_le.mp (R.chosen_small e)
    change |R.last.pt i e| ≤ _
    rw [abs_le]; constructor <;> linarith
  · linarith

theorem volume (e : E) : R.output.vol e ≤ 2*f e+4 := by
  unfold output cheaper
  split_ifs <;> first | exact R.vol_first e | exact R.vol_second e | exact R.vol_third e

theorem size (h : ∀ e, f e ≤ 4*(Fintype.card E:ℚ)) :
    (∑ e, R.output.vol e) ≤ (Fintype.card E:ℚ)*(8*Fintype.card E+4) := by
  have hh := Finset.sum_le_card_nsmul Finset.univ R.output.vol
    (8*(Fintype.card E:ℚ)+4) (by intro e _; linarith [R.volume e,h e])
  simpa [nsmul_eq_mul] using hh

end Run
end WPP
