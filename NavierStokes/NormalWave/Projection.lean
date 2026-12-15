module

public import NavierStokes.NormalWave.Demodulation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Projection of the complex wall symbol

We use the outward normal in the geometry and the inward derivative as the control.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain Complex

variable {D : Domain d} {e x : Point d} {k : ℕ} {a : SpaceTime d → ℝ}
  {L : Set (SpaceTime d)} {K : Set (Point d)} {M B R : ℝ}

theorem direction_extension (T : D.TubeWidth) (hc : IsCompact K) (hs : K ⊆ patch T e)
    (he : ‖e‖ = 1) (k : ℕ) :
    ∃ (V : Fin d → SpaceTime d → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ i, Envelope D k (V i) C) ∧
    ∀ t x, x ∈ K → x ∈ frontier D.carrier → ∀ i, V i (t,x) = direction D e x i := by
  obtain ⟨χ,W,hχ,hK,hT,_,_,hW,h₁⟩ := smooth_plateau hc (patch_open T e) hs
  let f (y : Point d) := χ y • ((speed T e y)⁻¹ • (e - slope T e y • T.inward y))
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · have hv := hT hy
      have hn := ne_of_gt (lt_trans (by norm_num : (0:ℝ) < 1/2) hv.2)
      exact hχ.contDiffAt.smul (((speed_smooth T e hv).inv hn).smul
        (contDiffAt_const.sub ((slope_smooth T e hv.1).smul (T.inward_smooth hv.1))))
    refine (contDiffAt_const (c := (0:Point d))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [f,hz]
  have hk (i : Fin d) : HasCompactSupport (fun y => f y i) := by
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro y hy
    exact subset_tsupport _ (show χ y ≠ 0 from fun h => hy (by simp [f,h]))
  obtain ⟨C,hC,hb⟩ := fixed_finite (f := fun i y => f y i)
    (fun i => contDiff_euclidean.mp hf i) hk k
  refine ⟨fun i z => f z.2 i,C,hC,fun i =>
    ⟨(contDiff_euclidean.mp hf i).comp contDiff_snd,fun z _ => hb i z⟩,?_⟩
  intro t y hy hw i
  simp only [f,h₁ _ (hW hy),one_smul,direction_eq T he hw]

theorem direction_ortho (e : Point d) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,direction D e x⟫ = 0 := by
  rw [direction,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,D.normal_unit hx]
  ring

theorem incident_normal (e : Point d) (hx : x ∈ frontier D.carrier) :
    ∑ i, (D.normal x i : ℂ) * incident D e i x = -1 := by
  have hn : ∑ i, D.normal x i * D.normal x i = 1 := by
    simpa only [PiLp.inner_apply,Real.inner_apply,D.normal_unit hx,one_pow] using
      real_inner_self_eq_norm_sq (D.normal x)
  have hv := direction_ortho e hx
  simp only [PiLp.inner_apply,Real.inner_apply] at hv
  calc
    _ = -(↑(∑ i, D.normal x i * D.normal x i) : ℂ)
        - I * ↑(∑ i, D.normal x i * direction D e x i) := by
      simp only [ofReal_sum,ofReal_mul,Finset.mul_sum,← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold incident; ring
    _ = _ := by simp [hn,hv]

namespace Pair

variable (Y : Pair D e a k L M R B)

def normalError (z : SpaceTime d) : ℂ :=
  ∑ i, (coordN D i z : ℂ) * Y.demod i z

def tangentError (i : Fin d) (z : SpaceTime d) : ℂ :=
  Y.demod i z - (coordN D i z : ℂ) * Y.normalError z

theorem control_complex (t : ℝ) (hx : x ∈ frontier D.carrier) :
    (Y.u.F (t,x):ℂ) + I * (Y.v.F (t,x):ℂ) =
    oscillation e M (t,x) * (↑(a (t,x)) - Y.normalError (t,x)) := by
  calc
    _ = -(∑ i, (D.normal x i : ℂ) * ((gradient (sectionAt Y.u.p t) x i : ℂ)
          + I * (gradient (sectionAt Y.v.p t) x i : ℂ))) := by
      rw [← Y.u.normal t x hx,← Y.v.normal t x hx,inner_neg_left,inner_neg_left]
      simp only [PiLp.inner_apply,Real.inner_apply,ofReal_neg,ofReal_sum,ofReal_mul,
        Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = -(oscillation e M (t,x) * ((a (t,x) : ℂ) *
        (∑ i, (D.normal x i : ℂ) * incident D e i x) + Y.normalError (t,x))) := by
      simp only [normalError,coordN,D.normalExtension_eq hx,Finset.mul_sum,
        ← Finset.sum_add_distrib,Y.gradient_complex t hx]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring)
    _ = _ := by rw [incident_normal e hx]; ring

theorem tangent_complex (t : ℝ) (hx : x ∈ frontier D.carrier) (i : Fin d) :
    (tangential D Y.u.p Y.u.F t x i : ℂ) + I * (tangential D Y.v.p Y.v.F t x i : ℂ) =
      oscillation e M (t,x) * (Y.tangentError i (t,x) -
        I * ((a (t,x) : ℂ) * (direction D e x i : ℂ))) := by
  have h := Y.gradient_complex t hx i
  simp only [incident] at h
  simp only [tangential,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,ofReal_add,ofReal_mul,
    tangentError,coordN,D.normalExtension_eq hx]
  linear_combination h + (D.normal x i : ℂ) * Y.control_complex t hx

end Pair

end NavierStokes.NormalWave
