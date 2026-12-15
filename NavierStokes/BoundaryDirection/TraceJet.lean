module

public import NavierStokes.BoundaryDirection.AmplitudeJet
public import NavierStokes.Layers.InnerGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Wall data in a collar with uniform space-time estimates

Evaluating an ambient extension of a boundary control at the foot of
the normal controls all jets using only the values on the closed domain.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set E} {f : E → F} {x : E} {k : ℕ}

theorem compact_jets (hK : IsCompact K) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, JetBound k f x C := by
  obtain ⟨C,_,h⟩ := jet_near hK (Eventually.of_forall fun _ => hf.contDiffAt) k
  exact ⟨max C 1,le_max_right _ _,fun _ hx =>
    ((h.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds).mono (le_max_left _ _)⟩

omit [LocallyCompactSpace E] in
theorem composition_jets {g : F → G} {A B : ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hA : 1 ≤ A) (ha : JetBound k f x A)
    (hb : JetBound k g (f x) B) : JetBound k (g ∘ f) x (k.factorial * A^k * B) := by
  intro j hj
  refine (norm_iteratedFDeriv_comp_le hg hf (by simp : (j : ℕ∞ω) ≤ ∞) x
    (C := B) (D := A) (hb.lower hj) fun i hi hi' =>
      (ha i (hi'.trans hj)).trans (le_self_pow₀ hA (by omega))).trans ?_
  rw [mul_right_comm]
  have hB := hb.nonneg
  have h := zero_le_one.trans hA
  gcongr

theorem project_smooth (D : Domain d) :
    ContDiff ℝ ∞ (fun x => project (D.normalExtension x)) := by
  have hs : ContDiff ℝ ∞ (fun x => innerSL ℝ (D.normalExtension x)) :=
    (InnerProductSpace.toDual ℝ (Point d)).toContinuousLinearEquiv.contDiff.comp
      D.normalExtension_smooth
  exact contDiff_const.sub (hs.smulRight D.normalExtension_smooth)

variable (T : D.TubeWidth) {p : SpaceTime d} {G₀ : SpaceTime d → Point d}

def footTime (p : SpaceTime d) : SpaceTime d := (p.1,T.base p.2)

def traceField (G₀ : SpaceTime d → Point d) (p : SpaceTime d) :=
  project (D.normalExtension p.2) (G₀ (footTime T p))

theorem footTime_smooth : ContDiff ℝ ∞ (footTime T) :=
  contDiff_fst.prodMk (T.base_smooth.comp contDiff_snd)

theorem traceField_smooth (hG : ContDiff ℝ ∞ G₀) : ContDiff ℝ ∞ (traceField T G₀) :=
  ((project_smooth D).comp contDiff_snd).clm_apply (hG.comp (footTime_smooth T))

theorem traceField_wall (G₀ : SpaceTime d → Point d) (hp : p.2 ∈ frontier D.carrier) :
    traceField T G₀ p = project (D.normal p.2) (G₀ p) := by
  rw [traceField,footTime,(T.base_eq (T.core_wall hp)).self_of_nhds,T.foot_wall hp,
    D.normalExtension_eq hp]

theorem traceField_tangent (G₀ : SpaceTime d → Point d) (hp : p.2 ∈ frontier D.carrier) :
    ⟪D.normal p.2,traceField T G₀ p⟫ = 0 := by
  rw [traceField_wall T _ hp,project_apply,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,D.normal_unit hp,one_pow,mul_one,sub_self]

theorem traceField_bound {J : Set ℝ} (hJ : IsCompact J) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₀ : SpaceTime d → Point d} {p : SpaceTime d} {R : ℝ},
      ContDiff ℝ ∞ G₀ → p.1 ∈ J → p.2 ∈ T.core →
      (∀ x ∈ frontier D.carrier, JetBound k G₀ (p.1,x) R) →
      JetBound k (traceField T G₀) p (C*R) := by
  obtain ⟨A,hA,h⟩ := compact_jets (hJ.prod T.core_compact) (footTime_smooth T) k
  obtain ⟨B,hB,h'⟩ := static_jets T.core_compact (project_smooth D) k
  have hAn := zero_le_one.trans hA
  refine ⟨2^k*B*(k.factorial*A^k),by positivity,?_⟩
  intro G p R hG ht hx hg
  have hb : JetBound k G (footTime T p) R := by
    rw [footTime,(T.base_eq hx).self_of_nhds]
    exact hg _ (T.foot_mem (T.core_subset hx))
  have ha := composition_jets (footTime_smooth T) hG hA (h p ⟨ht,hx⟩) hb
  rw [mul_assoc]
  exact (h' p hx).clm_apply ha ((project_smooth D).comp contDiff_snd).contDiffOn
    (hG.comp (footTime_smooth T)).contDiffOn isOpen_univ (mem_univ _)

end NavierStokes.BoundaryDirection
