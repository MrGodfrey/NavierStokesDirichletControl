module

public import NavierStokes.Three.ExteriorProjection
public import NavierStokes.Three.Profile
public import NavierStokes.Pressure.Parametric
public import NavierStokes.Linear.SmoothingJets
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


open Linear Linear.Smoothing Stress.Smooth Stress.Line

variable {f : Fin 3 → Smooth (SpaceTime 3)} {k : ℕ}

def dataCost := ∑ i : Fin 3, ‖ContinuousLinearMap.toSpanSingleton ℝ (axis i)‖ * (1:ℝ)

theorem data_jet (hf : ∀ i, Full k (f i).val 1) (t : ℝ) (x : Point 3) :
    JetBound k (fun s => assemble f s x) t dataCost := by
  exact synth_jet axis (fun s => (sum_axis (assemble f s x)).symm)
    (f := fun i s => (f i).val (s,x)) (fun i => (regular (f i)).comp
      (contDiff_id.prodMk contDiff_const)) (fun i => (hf i).time (regular _) t x)

theorem coordinate_jet (D : Domain 3) (p : Point 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {k : ℕ} {f : Fin 3 → Smooth (SpaceTime 3)},
      (∀ i, Full k (f i).val 1) → ∀ t, JetBound k (fun s => Rotation.moment D f s p) t K := by
  have hc : Continuous (fun x => innerSL ℝ (field p x)) := (innerSL ℝ).continuous.comp (field p).continuous
  obtain ⟨L,hl⟩ := D.compact_closure.exists_bound_of_continuousOn hc.continuousOn
  have hd : 0 ≤ dataCost := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) zero_le_one
  refine ⟨|L| * dataCost * D.bulk.real (closure D.carrier),by positivity,?_⟩
  intro k f hf t j hj
  have hs : ContDiff ℝ ∞ (field p) :=
    contDiff_const.add (turn.contDiff.const_smul (p 2))
  have he : (fun s => Rotation.moment D f s p) = fun s =>
      ∫ x in closure D.carrier, ⟪field p x,assemble f s x⟫ ∂D.bulk := by
    funext s
    rw [Rotation.moment_apply,bulk,Measure.restrict_restrict isClosed_closure.measurableSet,inter_eq_right.mpr subset_closure]
    exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  rw [he]
  apply Pressure.param_bound (f := fun s x => ⟪field p x,assemble f s x⟫)
    D.compact_closure ((hs.comp contDiff_snd).inner ℝ (assemble_smooth f))
  intro x hx
  have hu : ContDiff ℝ ∞ (fun s => assemble f s x) :=
    (assemble_smooth f).comp (contDiff_id.prodMk contDiff_const)
  exact ((data_jet hf t x).map hu.contDiffAt (innerSL ℝ (field p x)) j hj).trans
    (mul_le_mul_of_nonneg_right ((hl x hx).trans (le_abs_self _)) hd)

def coord (i : Fin 3) : Moment := EuclideanSpace.proj i

theorem moment_coord (w : Moment) : w = ∑ i, w (axis i) • coord i := by
  apply ContinuousLinearMap.ext
  intro p
  rw [sum_apply]
  conv_lhs => rw [← sum_axis p,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem moment_regular (D : Domain 3) (f : Fin 3 → Smooth (SpaceTime 3)) :
    ContDiff ℝ ∞ (Rotation.moment D f) := by
  rw [show Rotation.moment D f = fun s => ∑ i, Rotation.moment D f s (axis i) • coord i from
    funext fun s => moment_coord _]
  exact ContDiff.sum fun i _ => (Rotation.moment_smooth D f (axis i)).smul contDiff_const

theorem moment_jet (D : Domain 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {k : ℕ} {f : Fin 3 → Smooth (SpaceTime 3)},
      (∀ i, Full k (f i).val 1) → ∀ t, JetBound k (Rotation.moment D f) t K := by
  choose C hC hc using fun i => coordinate_jet D (axis i)
  refine ⟨∑ i, ‖ContinuousLinearMap.toSpanSingleton ℝ (coord i)‖ * C i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg (ContinuousLinearMap.toSpanSingleton ℝ (coord i))) (hC i)),?_⟩
  intro k f hf t
  exact synth_jet coord (fun y => moment_coord _) (fun i => Rotation.moment_smooth D f (axis i))
    (fun i => hc i hf t)

end NavierStokes.Three
