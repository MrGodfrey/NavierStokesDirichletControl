module

public import NavierStokes.NormalWave.Centered
public import NavierStokes.Spaces.Ball
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Returning the missing spatial mean through the chosen patch

A single smooth potential has constant Laplacian and a normal trace
supported in a fixed small neighbourhood. It is chosen before the
frequency, time window and right hand side.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Domain MeasureTheory

variable {D : Domain d} {U : Set (Point d)} {x : Point d}

structure Port (D : Domain d) (U : Set (Point d)) where
  potential : Point d → ℝ
  density : Point d → ℝ
  smooth : ContDiff ℝ ∞ potential
  regular : ContDiff ℝ ∞ density
  compact : HasCompactSupport density
  support : tsupport density ⊆ U
  laplace : ∀ y ∈ D.carrier, scalarLap potential y = 1 / volume.real D.carrier
  normal : ∀ y ∈ frontier D.carrier, ⟪D.normal y,gradient potential y⟫ = density y

variable [NeZero d]

theorem flux_input (T : D.TubeWidth) (ho : IsOpen U) (hx : x ∈ frontier D.carrier)
    (hu : x ∈ U) :
    ∃ q : Point d → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ U ∧
      (∫ y, scalarLap (T.seed q) y ∂D.bulk) ≠ 0 := by
  obtain ⟨q,V,hq,hc,hs,hb,hV,hm,he⟩ := smooth_plateau
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hu)
  have hp : D.IsPatch (frontier D.carrier ∩ V) :=
    ⟨⟨x,hx,hm (mem_singleton _)⟩,V,hV,rfl⟩
  have ht : 0 < ∫ y, q y ∂D.surface := by
    apply (integral_pos_iff_support_of_nonneg (fun y => (hb y).1)
      (hq.continuous.integrable_of_hasCompactSupport hc)).mpr
    refine hp.surface_pos.trans_le (measure_mono ?_)
    intro y hy
    exact ne_of_eq_of_ne (he y hy.2) one_ne_zero
  have hz := Piola.gauss D (T.seed_gradient_smooth hq.contDiffOn)
  have hh : (∫ y, q y ∂D.surface) = (Area.surfaceScale d : ℝ) *
      (∫ y, scalarLap (T.seed q) y ∂D.bulk) :=
    (integral_congr_ae (D.ae_boundary.mono fun _ hy =>
      (T.seed_normal hq.contDiffOn hy).symm)).trans hz
  refine ⟨q,hq,hc,hs,fun h => ht.ne' ?_⟩
  rw [hh,h,mul_zero]

theorem port_exists (T : D.TubeWidth) (ho : IsOpen U) (hx : x ∈ frontier D.carrier)
    (hu : x ∈ U) : Nonempty (Port D U) := by
  obtain ⟨q,hq,hc,hs,h₀⟩ := flux_input T ho hx hu
  let v := T.seed q
  have hv : ContDiff ℝ ∞ v := T.seed_smooth hq.contDiffOn
  let f : SpaceTime d → ℝ := fun z => scalarLap v z.2
  have hf : ContDiff ℝ ∞ f := (scalarLap_smooth hv).comp contDiff_snd
  let M := mass D hf 0
  have hM : M ≠ 0 := by rw [show M = _ from mass_eq D hf 0]; exact h₀
  have hN : ContDiffOn ℝ ∞ (fun y => solution D hf (0,y)) (closure D.carrier) :=
    (solution_smooth D hf).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ h => ⟨mem_univ _,h⟩)
  obtain ⟨N,hn,_,he⟩ := D.extend_closure hN
  let β := fun y => M⁻¹ * (v y + (-1) * N y)
  have hβ : ContDiff ℝ ∞ β :=
    contDiff_const.mul (hv.add (contDiff_const.mul hn))
  let ζ := fun y => M⁻¹ * q y
  have hz : tsupport ζ ⊆ tsupport q := by
    refine closure_minimal (fun y hy => subset_tsupport _ ?_) (isClosed_tsupport _)
    exact fun h => hy (by simp [ζ,h])
  refine ⟨⟨β,ζ,hβ,contDiff_const.mul hq,hc.of_isClosed_subset (isClosed_tsupport _) hz,
    hz.trans hs,?_,?_⟩⟩
  · intro y hy
    have h : scalarLap N y = scalarLap v y - M / volume.real D.carrier :=
      solution_centered hf hn he hy
    unfold β
    rw [scalarLap_scale (hv.add (contDiff_const.mul hn)),
      scalarLap_add hv (contDiff_const.mul hn),scalarLap_scale hn,h]
    field_simp
    ring
  intro y hy
  unfold β ζ
  rw [grad_scale (hv.add (contDiff_const.mul hn)),grad_add hv (contDiff_const.mul hn),
    grad_scale hn,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    solution_wall hf hn he hy,mul_zero,add_zero]
  exact congrArg (M⁻¹ * ·) (T.seed_normal hq.contDiffOn hy)

end NavierStokes.NormalWave
