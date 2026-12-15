module

public import NavierStokes.BoundaryDirection.MixedPrice
public import NavierStokes.BoundaryDirection.TestingSize
public import NavierStokes.BoundaryDirection.Trial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The exact velocity and its uniform estimates on the original domain. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}

open BoundaryDirection Real

set_option maxHeartbeats 500000 in
theorem trial_correction (D : Domain d) (G : Background d) (hd : d=2 ∨ d=3)
    (s t : ℝ) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
    ∀ {K a h σ k m B δ x g err l S T L₀} (L : LinearStep D G a h σ x g err l S T L₀)
      (H : WaveStep D K a h σ k m B δ (G.field+L.U) g err),
    s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → 0 ≤ B → δ ∈ Ioc 0 1 →
    B ≤ ε*(δ^2*√δ) → S ≤ B^2 → (∀ r ∈ Icc a (a+h), D.SmoothSolenoidal (G.slice r)) →
    ∃ w e f, MixedCorrection D G a (a+h) (L.u+trialBody H) (L.e+trialRate H)
      (trialOne H) w e f (C*B) (C*B*δ) (C*B^2*√δ) ∧
      StrongState D a (a+h) (L.u+trialBody H+D.toH1Graph ∘ w) (L.e+trialRate H+e) 1 := by
  obtain ⟨J,hJ,hj⟩ := trial_size D
  obtain ⟨Y,hY,hy⟩ := maxH2 D hd
  obtain ⟨P,hP,hp⟩ := trial_constants (bodyCost_nonneg D) hY (trialCost_nonneg D hd) hJ
  obtain ⟨C,ε,hC,hε,he⟩ := mixed_correction D G hd s t hP
  refine ⟨C,min ε 1,hC,lt_min hε zero_lt_one,?_⟩
  intro K a h σ k m B δ x g err l S T L₀ L H ha hb hh hB hd' hsmall hS hG
  have hz := hd'.1
  have hδ : B ≤ δ^2*√δ := hsmall.trans (mul_le_of_le_one_left (by positivity) (min_le_right ..))
  have hε' := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
  obtain ⟨hs,hu,hf,hf',hf''⟩ := hp hB hd' hδ L.state.rate.nonneg hS
  have hstate := (L.state.add (trial_state H hh hB)).mono hs
  obtain ⟨hload,hdual,higher,hmax⟩ := hj H hh hB hd' hδ
  have hsup : SupSize D a (a+h) (D.H1Embed ∘ (L.u+trialBody H)) (P*B/√δ) := by
    rw [show D.H1Embed ∘ (L.u+trialBody H) =
      D.H1Embed ∘ L.u + D.H1Embed ∘ trialBody H by ext1; simp]
    exact ((L.state.supSize hY hy).add hmax).mono hu
  have hdiv (r : ℝ) (_ : r ∈ Icc a (a+h)) :
      D.DivFree (D.H1Embed ((L.u+trialBody H) r)) := by
    rw [Pi.add_apply,map_add]
    exact (D.solenoidal _).add_mem (L.div r) (trial_div H r)
  obtain ⟨F,hF,p,hP',hm⟩ := trial_momentum hd L H hG
  have htotal := (hF.add hload).mono hf
  have ht := ((DualSize.of_time hF).add hdual).mono hf'
  rw [← add_assoc] at htotal ht
  have htest : DualSize D a (a+h) (trialOne H-(F+trialOne H+trialTwo H)) (P*B^2*√δ) := by
    rw [show trialOne H-(F+trialOne H+trialTwo H) = -(F+trialTwo H) by abel]
    exact (((DualSize.of_time hF).add higher).mono hf'').neg
  obtain ⟨w,e,f,hw,h1⟩ := he ha hb (le_add_of_nonneg_right hh.1.le)
    (by linarith [hh.2]) hB hd' hε' hstate hsup hdiv htotal ht htest hP' hm
  exact ⟨w,e,f,hw,(hstate.add hw.state).mono h1⟩

end NavierStokes.Linear.Boundary
