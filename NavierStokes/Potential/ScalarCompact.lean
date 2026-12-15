module

public import NavierStokes.Spaces.GeneralRellich
public import NavierStokes.Spaces.TangentialPair
public import NavierStokes.Potential.SpatialInverse

/-!
# Scalar compact embedding and the mean-zero H¹ graph
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory Filter Metric
open scoped RealInnerProductSpace ContDiff Topology

variable {d : ℕ} (D : Domain d)

def scalarEmbed : D.gradientGraph ℝ →L[ℝ] D.Bulk ℝ :=
  (WithLp.fstL 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ)).comp (D.gradientGraph ℝ).subtypeL

def scalarDeriv : D.gradientGraph ℝ →L[ℝ] D.Derivs ℝ :=
  (WithLp.sndL 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ)).comp (D.gradientGraph ℝ).subtypeL

theorem scalarEmbed_compact [NeZero d] : IsCompactOperator D.scalarEmbed := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)).flip (axis 0)
  let P := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)
  obtain ⟨A,hA⟩ := TangentOperator.constant_multiplier D L
  obtain ⟨B,hB⟩ := TangentOperator.constant_multiplier D P
  have h : ⇑D.scalarEmbed = B.act D.bulk ∘ D.H1Embed ∘ A.onH1 D := by
    funext u
    apply Lp.ext
    refine EventuallyEq.symm (((B.act_ae _)).trans ?_)
    filter_upwards [A.onH1_ae u,ae_restrict_mem D.isOpen.measurableSet] with x hx hu
    rw [hB x (subset_closure hu),Function.comp_apply,H1Embed_apply,hx,hA x (subset_closure hu)]
    change (u.val.fst x • axis (0 : Fin d)) 0 = u.val.fst x
    simp [axis]
  rw [h]
  exact (D.H1Embed_isCompactOperator.comp_clm (A.onH1 D)).clm_comp (B.act D.bulk)

def scalarOne : D.Bulk ℝ :=
  (D.continuous_mem_bulk (continuous_const (y := (1:ℝ)))).toLp _

theorem scalarOne_ae : ⇑D.scalarOne =ᵐ[D.bulk] fun _ => (1:ℝ) :=
  (D.continuous_mem_bulk (continuous_const (y := (1:ℝ)))).coeFn_toLp

def scalarMass : D.Bulk ℝ →L[ℝ] ℝ := innerSL ℝ D.scalarOne

theorem scalarMass_eq (u : D.Bulk ℝ) : D.scalarMass u = ∫ x, u x ∂D.bulk := by
  change ⟪D.scalarOne,u⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.scalarOne_ae] with x hx
  simp [hx]

theorem scalarMass_one : D.scalarMass D.scalarOne = volume.real D.carrier := by
  rw [scalarMass_eq,integral_congr_ae D.scalarOne_ae,bulk,setIntegral_const,smul_eq_mul,mul_one]

theorem volume_real_pos : 0 < volume.real D.carrier :=
  ENNReal.toReal_pos (D.isOpen.measure_pos volume D.connected.nonempty).ne'
    D.bounded.measure_lt_top.ne

theorem scalar_zero {u : D.Bulk ℝ} (hu : D.HasGrad u 0) (hm : D.scalarMass u = 0) :
    u = 0 := by
  obtain ⟨c,hc⟩ := hu.constant_of_zero
  rw [scalarMass_eq,integral_congr_ae hc,bulk,setIntegral_const,smul_eq_mul] at hm
  have hz := (mul_eq_zero.mp hm).resolve_left D.volume_real_pos.ne'
  subst c
  exact Lp.ext (hc.trans (Lp.coeFn_zero ℝ 2 D.bulk).symm)

def meanZeroGraph : Submodule ℝ (D.gradientGraph ℝ) :=
  (D.scalarMass ∘L D.scalarEmbed).ker

instance meanZeroGraph_complete : CompleteSpace D.meanZeroGraph :=
  completeSpace_coe_iff_isComplete.mpr (D.scalarMass ∘L D.scalarEmbed).isClosed_ker.isComplete

end
end NavierStokes.Domain
