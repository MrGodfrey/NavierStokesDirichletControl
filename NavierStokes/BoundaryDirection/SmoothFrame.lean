module

public import NavierStokes.BoundaryDirection.Frame
public import NavierStokes.Spaces.WhitneyLocal
import Mathlib.Tactic.Ring

/-! # Global smooth coefficient maps and odd-frequency phase pairs -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {x z : Point d}

def coefLinear (i : Index D z) (x : Point d) : Point d →L[ℝ] ℝ :=
  (‖D.wallAxis i z‖ * speed T (axisDir i) x) •
    (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin d) -
      (D.normalExtension x i / ⟪D.normal z,D.normalExtension x⟫) • innerSL ℝ (D.normal z))

theorem coefLinear_apply (i : Index D z) (x w : Point d) :
    coefLinear T i x w = coefficient T i x w := by
  simp only [coefLinear,coefficient,pull,smul_apply,sub_apply,smul_eq_mul,
    show EuclideanSpace.proj (𝕜 := ℝ) (i : Fin d) w = w i from rfl,innerSL_apply_apply,PiLp.sub_apply,PiLp.smul_apply]
  ring

theorem coefLinear_smooth (i : Index D z) (hx : x ∈ patch T (axisDir i))
    (hn : ⟪D.normal z,D.normalExtension x⟫ ≠ 0) :
    ContDiffAt ℝ ∞ (coefLinear T i) x := by
  have hp : ContDiff ℝ ∞ (fun x => D.normalExtension x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin d)).contDiff.comp D.normalExtension_smooth
  have hq : ContDiff ℝ ∞ (fun x => ⟪D.normal z,D.normalExtension x⟫) :=
    (innerSL ℝ (D.normal z)).contDiff.comp D.normalExtension_smooth
  exact (contDiffAt_const.mul (speed_smooth T _ hx)).smul
    (contDiffAt_const.sub ((hp.contDiffAt.div hq.contDiffAt hn).smul contDiffAt_const))

structure Frame (z : Point d) [Fintype (Index D z)] where
  area : Set (Point d)
  isOpen : IsOpen area
  center : z ∈ area
  valid : ∀ i : Index D z, area ⊆ patch T (axisDir i)
  coeff : Index D z → Point d → Point d →L[ℝ] ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (coeff i)
  compact : ∀ i, HasCompactSupport (coeff i)
  represent : ∀ x ∈ frontier D.carrier, x ∈ area → ∀ w : Point d, ⟪D.normal x,w⟫ = 0 →
    ∑ i, coeff i x w • direction D (axisDir i) x = w

theorem frame_exists [Fintype (Index D z)] (hz : z ∈ frontier D.carrier) :
    Nonempty (Frame T z) := by
  let U := {x | ⟪D.normal z,D.normalExtension x⟫ ≠ 0} ∩
    ⋂ i : Index D z, patch T (axisDir i)
  have ho : IsOpen U := (isOpen_ne_fun
    ((innerSL ℝ (D.normal z)).continuous.comp D.normalExtension_smooth.continuous)
    continuous_const).inter (isOpen_iInter_of_finite fun i => patch_open T _)
  have hu : z ∈ U := by
    refine ⟨?_,mem_iInter.mpr fun i => patch_center T _ hz (axisDir_tangent hz i)⟩
    change ⟪D.normal z,D.normalExtension z⟫ ≠ 0
    rw [D.normalExtension_eq hz,real_inner_self_eq_norm_sq,D.normal_unit hz,one_pow]
    exact one_ne_zero
  obtain ⟨χ,V,hχ,hc,hs,_,hV,hzV,he⟩ := smooth_plateau isCompact_singleton ho
    (singleton_subset_iff.mpr hu)
  have hsub : V ⊆ U := fun x hx => hs (subset_tsupport χ (show χ x ≠ 0 by rw [he x hx];simp))
  have hv (i : Index D z) : V ⊆ patch T (axisDir i) :=
    fun x hx => mem_iInter.mp (hsub hx).2 i
  refine ⟨⟨V,hV,hzV (mem_singleton _),hv,fun i => χ • coefLinear T i,?_,
    fun _ => hc.smul_right,?_⟩⟩
  · intro i
    rw [← contDiffOn_univ]
    apply Whitney.cutoff_contDiff ho _ hχ hs
    exact fun _ hx => (coefLinear_smooth T i (mem_iInter.mp hx.2.2 i)
      hx.2.1).contDiffWithinAt
  intro x hx hx' w hw
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (reconstruct T hz hx (hsub hx').1 (fun i => hv i hx') hw)
  rw [Pi.smul_apply',he x hx',one_smul,coefLinear_apply]

abbrev Mode (D : Domain d) (z : Point d) := Index D z × Bool

def orient (m : Mode D z) : Point d := if m.2 then axisDir m.1 else -axisDir m.1

theorem orient_unit (m : Mode D z) : ‖orient m‖ = 1 := by
  unfold orient
  split <;> simp [axisDir_unit]

theorem orient_tangent (hz : z ∈ frontier D.carrier) (m : Mode D z) :
    ⟪orient m,D.normal z⟫ = 0 := by
  unfold orient
  split <;> simp [axisDir_tangent hz]

theorem Frame.valid_mode [Fintype (Index D z)] (S : Frame T z) (m : Mode D z) :
    S.area ⊆ patch T (orient m) := by
  unfold orient
  split
  · exact S.valid _
  rw [patch_neg]
  exact S.valid _

variable [Fintype (Index D z)]

def frequency (m : Mode D z) : ℕ :=
  2 * (Fintype.equivFin (Mode D z) m).val + 1

theorem frequency_odd (m : Mode D z) : Odd (frequency m) := ⟨_,rfl⟩

theorem frequency_pos (m : Mode D z) : 0 < frequency m := Nat.succ_pos _

theorem frequency_injective : Function.Injective (frequency (D := D) (z := z)) := by
  intro i j h
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  unfold frequency at h
  omega

end NavierStokes.BoundaryDirection
