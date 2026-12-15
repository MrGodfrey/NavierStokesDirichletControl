module

public import NavierStokes.Theorems.InteriorTracking
public import NavierStokes.Spaces.Ball
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A nontrivial tracking test in the unit ball

A rigid rotation is tangent to the sphere. Its initial velocity is admissible in H and is nonzero. Tracking a short piece of its free evolution from rest forces the scalar control to be nonzero by the energy inequality.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Examples

variable {d : ℕ}

open Domain Metric

variable [NeZero d]

def swirl (i j : Fin d) : Point d →L[ℝ] Point d :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (axis i) -
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (axis j)

omit [NeZero d] in
theorem swirl_inner (i j : Fin d) (x : Point d) :
    ⟪x,swirl i j x⟫ = 0 := by
  change ⟪x,x j • axis i - x i • axis j⟫ = _
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  simp [axis,EuclideanSpace.inner_single_right,mul_comm]

omit [NeZero d] in
theorem swirl_solenoidal (i j : Fin d) : (unitBall d).SmoothSolenoidal (swirl i j) := by
  refine ⟨(swirl i j).contDiff.contDiffOn,fun _ _ => Finset.sum_eq_zero (fun k _ => ?_)⟩
  rw [axis_component_deriv (swirl i j).differentiableAt,(swirl i j).fderiv,real_inner_comm]
  exact swirl_inner _ _ _

def swirlVelocity (i j : Fin d) : (unitBall d).Velocity :=
  ((unitBall d).continuous_mem_bulk (swirl i j).continuous).toLp _

omit [NeZero d] in
theorem swirlVelocity_ae (i j : Fin d) :
    ⇑(swirlVelocity i j) =ᵐ[(unitBall d).bulk] ⇑(swirl i j) :=
  ((unitBall d).continuous_mem_bulk (swirl i j).continuous).coeFn_toLp

/-- A nonzero admissible velocity, with no imposed tangential trace. -/
theorem swirl_data {i j : Fin d} (hij : i ≠ j) :
    swirlVelocity i j ∈ (unitBall d).H ∧ swirlVelocity i j ≠ 0 := by
  let A := swirl i j
  let D := unitBall d
  have hs := swirl_solenoidal i j
  have hm := D.continuous_mem_bulk A.continuous
  change hm.toLp _ ∈ D.H ∧ hm.toLp _ ≠ 0
  constructor
  · apply (Gauss.solenoidal_iff D _ univ).mpr
    intro φ hφ _ _
    have he := hs.transport hφ.contDiffOn
    have hw : (∫ y, φ y * ⟪D.normal y,A y⟫ ∂D.surface) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with y
      rw [show ⟪D.normal y,A y⟫ = 0 from swirl_inner i j y,mul_zero]
      rfl
    have hi := (mul_eq_zero.mp (he.symm.trans hw)).resolve_left (NNReal.coe_ne_zero.mpr
      (Area.surfaceScale_pos d).ne')
    refine Eq.trans (integral_congr_ae ?_) hi
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx,inner_gradient_left]
  intro hz
  have he : ⇑A =ᵐ[D.bulk] 0 := by
    have ha := hm.coeFn_toLp.symm
    rw [hz] at ha
    exact ha.trans (Lp.coeFn_zero (Point d) 2 D.bulk)
  have h := Measure.eqOn_of_ae_eq (μ := volume) he A.continuous.continuousOn
    continuousOn_const (by rw [D.isOpen.interior_eq];exact subset_closure)
  have hm' : (1/2 : ℝ) • axis j ∈ D.carrier := by
    change _ ∈ ball (0:Point d) 1
    norm_num [mem_ball,dist_zero_right,norm_smul,axis]
  have hc := h hm'
  rw [map_smul,Pi.zero_apply] at hc
  have hn : A (axis j) = axis i := by
    change (axis j) j • axis i - (axis j) i • axis j = _
    simp [axis,hij]
  rw [hn] at hc
  have hn' := congrArg norm hc
  norm_num [norm_smul,axis] at hn'

omit [NeZero d] in
/-- Unfolded quantifiers of the interior tracking conclusion. -/
theorem literal : ∀ d : ℕ, d = 2 ∨ d = 3 → ∀ (D : Domain d) (e : Point d), ‖e‖ = 1 →
    ∀ W : Set (Point d), W.Nonempty → IsOpen W → W ⊆ D.carrier →
    ∀ τ T : ℝ, 0 < τ → τ < T → ∀ x ∈ D.H, ∀ v : D.Path,
      D.LerayHopf (v 0) 0 v 0 T →
      ∃ (ζ : SpaceTime d → ℝ) (u : D.Path),
        ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ioo 0 τ ×ˢ W ∧
        D.LerayHopf x (fun z => ζ z • e) u 0 T ∧
        ∀ t ∈ Icc τ T, u t = v t := by
  intro d hd D e he W hw hn hi τ T hτ ht x hx v hv
  obtain ⟨ζ,u,⟨h,hc,hs⟩,hu,he⟩ := interiorTracking d hd D e he W
    ⟨hw,hn,hi⟩ τ T hτ ht x hx v hv
  exact ⟨ζ,u,h,hc,hs,hu,he⟩

/-- The control and the tracked state are both nonzero. -/
theorem strict_test {i j : Fin d} (hij : i ≠ j) (hd : d = 2 ∨ d = 3)
    (e : Point d) (he : ‖e‖ = 1) :
    ∃ (v : (unitBall d).Path) (τ : ℝ) (ζ : SpaceTime d → ℝ) (u : (unitBall d).Path),
    (unitBall d).Free v 0 1 ∧ v 0 ≠ 0 ∧ τ ∈ Ioo (0:ℝ) 1 ∧
    InteriorControl (ball 0 (1/2)) 0 τ ζ ∧ ζ ≠ 0 ∧
    (unitBall d).LerayHopf 0 (scalarForce e ζ) u 0 1 ∧
    u τ ≠ 0 ∧ ∀ t ∈ Icc τ 1, u t = v t := by
  let D := unitBall d
  obtain ⟨hx,hne⟩ := swirl_data hij
  obtain ⟨v,hv,hx'⟩ := D.exists_free hd zero_lt_one hx
  have hv0 : v 0 ≠ 0 := hx'.trans_ne hne
  have hsmall := hv.strong_initial.eventually (isOpen_ne_fun continuous_id
    (continuous_const (y:= (0:D.Velocity))) |>.mem_nhds hv0)
  have : (nhdsWithin 0 (Ioo (0:ℝ) 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
  obtain ⟨τ,hτ,hn⟩ := ((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioo (0:ℝ) 1)).and
    (hsmall.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self))).exists
  have hw : D.IsInteriorControl (ball (0:Point d) (1/2)) :=
    ⟨⟨0,mem_ball_self (by norm_num)⟩,isOpen_ball,ball_subset_ball (by norm_num)⟩
  obtain ⟨ζ,u,hζ,hu,ht⟩ := interiorTracking d hd D e he _ hw τ 1 hτ.1 hτ.2 _
    (D.solenoidal univ).zero_mem v hv
  have ht' : u τ ≠ 0 := (ht _ (left_mem_Icc.mpr hτ.2.le)).trans_ne hn
  refine ⟨v,τ,ζ,u,hv,hv0,hτ,hζ,?_,hu,ht',ht⟩
  intro hz
  obtain ⟨g,_,hs,_⟩ := hu.energy
  have hi := hs τ (Ioo_subset_Icc_self hτ)
  rw [hu.initial] at hi
  have hp : D.power u (scalarForce e ζ) = 0 := by
    ext1
    simp [hz,power,scalarForce]
  rw [hp] at hi
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    Pi.zero_apply,integral_zero,mul_zero,add_zero] at hi
  have hn' : 0 ≤ ∫ r in Ioc (0:ℝ) τ, ‖g r‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr ht')]


end NavierStokes.Examples
