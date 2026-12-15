module

public import NavierStokes.Potential.WallChart
public import NavierStokes.Spaces.HighWall
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! # Straight normal lines as local wall coordinates -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- Signed inward normal coordinate. -/
def tubePoint (r : ℝ) (y : Point d) : Point d := y - r • D.normalExtension y

@[simp] theorem tubePoint_zero (y : Point d) : D.tubePoint 0 y = y := by simp [tubePoint]

theorem tubePoint_smooth : ContDiff ℝ ∞ D.tubePoint.uncurry :=
  contDiff_snd.sub (contDiff_fst.smul (D.normalExtension_smooth.comp contDiff_snd))

namespace FlatChart

variable {D} {x : Point d} (C : D.FlatChart x)

def wallBase (u : Point d) := C.e.symm (wallProjection (D.normal x) u)

def normalChart (u : Point d) :=
  C.wallBase u + ⟪D.normal x,u⟫ • D.normalExtension (C.wallBase u)

theorem target_zero : (0 : Point d) ∈ C.e.target := C.origin ▸ C.e.map_source C.center

theorem inverse_zero : C.e.symm 0 = x := by
  rw [← C.origin,C.e.left_inv C.center]

theorem wallBase_zero : C.wallBase 0 = x := by rw [wallBase,map_zero,C.inverse_zero]

theorem normalChart_zero : C.normalChart 0 = x := by simp [normalChart,C.wallBase_zero]

theorem wallBase_deriv :
    HasFDerivAt C.wallBase (wallProjection (D.normal x)) 0 := by
  let A := ContinuousLinearEquiv.refl ℝ (Point d)
  have h : HasFDerivAt C.e (A : Point d →L[ℝ] Point d) (C.e.symm 0) := by
    rw [C.inverse_zero]
    exact C.derivative
  have he : HasFDerivAt C.e.symm (ContinuousLinearMap.id ℝ (Point d)) 0 :=
    C.e.hasFDerivAt_symm C.target_zero h
  have he' : HasFDerivAt C.e.symm (ContinuousLinearMap.id ℝ (Point d))
      (wallProjection (D.normal x) 0) := by rw [map_zero]; exact he
  exact he'.comp 0 (wallProjection (D.normal x)).hasFDerivAt

theorem wallBase_smooth {u : Point d} (hu : wallProjection (D.normal x) u ∈ C.e.target) :
    ContDiffAt ℝ ∞ C.wallBase u :=
  (C.smooth_inv.contDiffAt (C.e.open_target.mem_nhds hu)).comp u
    (wallProjection (D.normal x)).contDiff.contDiffAt

theorem normalChart_smooth {u : Point d} (hu : wallProjection (D.normal x) u ∈ C.e.target) :
    ContDiffAt ℝ ∞ C.normalChart u :=
  (C.wallBase_smooth hu).add ((innerSL ℝ (D.normal x)).contDiff.contDiffAt.smul
    (D.normalExtension_smooth.contDiffAt.comp u (C.wallBase_smooth hu)))

theorem normalChart_deriv (hx : x ∈ frontier D.carrier) :
    HasFDerivAt C.normalChart (ContinuousLinearMap.id ℝ (Point d)) 0 := by
  have he := (D.normalExtension_smooth.differentiable (by simp) _).hasFDerivAt.comp 0
    C.wallBase_deriv
  have h := C.wallBase_deriv.add ((innerSL ℝ (D.normal x)).hasFDerivAt.smul he)
  rw [map_zero,zero_smul,zero_add,Function.comp_apply,C.wallBase_zero,
    D.normalExtension_eq hx,wallProjection,sub_add_cancel] at h
  exact h

theorem normalChart_inverse (hx : x ∈ frontier D.carrier) :
    ∃ E : OpenPartialHomeomorph (Point d) (Point d), ⇑E = C.normalChart ∧
      (0 : Point d) ∈ E.source ∧
      ∀ u ∈ E.source, wallProjection (D.normal x) u ∈ C.e.target ∧
        ContDiffAt ℝ ∞ E.symm (E u) := by
  let A := ContinuousLinearEquiv.refl ℝ (Point d)
  have hd : HasFDerivAt C.normalChart (A : Point d →L[ℝ] Point d) 0 :=
    C.normalChart_deriv hx
  have hs := C.normalChart_smooth (u := 0) (by rw [map_zero]; exact C.target_zero)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let E := hs.toOpenPartialHomeomorph _ hd hn
  have hE : (0 : Point d) ∈ E.source := hs.mem_toOpenPartialHomeomorph_source hd hn
  have hi : (fderiv ℝ C.normalChart 0).IsInvertible := ⟨A,hd.fderiv.symm⟩
  have ht : ∀ᶠ u in 𝓝 (0 : Point d), wallProjection (D.normal x) u ∈ C.e.target :=
    ((wallProjection (D.normal x)).continuous.tendsto _).eventually
      (eventually_mem_set.mpr (C.e.open_target.mem_nhds (by rw [map_zero]; exact C.target_zero)))
  obtain ⟨V,hV,ho,h0⟩ := mem_nhds_iff.mp
    (ht.and ((hs.continuousAt_fderiv hn).eventually hi.eventually_nhds))
  let G := E.restrOpen V ho
  refine ⟨G,rfl,⟨hE,h0⟩,fun u hu => ⟨(hV hu.2).1,?_⟩⟩
  obtain ⟨B,hB⟩ := (hV hu.2).2
  have hc : ContDiffAt ℝ ∞ G (G.symm (G u)) := by
    rw [G.left_inv hu]
    exact C.normalChart_smooth (hV hu.2).1
  refine G.contDiffAt_symm (G.map_source hu) (f₀' := B) ?_ hc
  rw [G.left_inv hu,hB]
  exact ((C.normalChart_smooth (hV hu.2).1).differentiableAt hn).hasFDerivAt

end FlatChart
end NavierStokes.Domain
