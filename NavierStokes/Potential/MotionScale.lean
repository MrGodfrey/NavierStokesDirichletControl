module

public import NavierStokes.Potential.MotionCoefficients
import Mathlib.Tactic.Module

/-! # Exact expansion of the Navier–Stokes operator after rescaling time -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)
  {A V : Point d → Point d} {x : Point d}

theorem vectorLaplace_smul_add (hA : ContDiffOn ℝ ∞ A (closure D.carrier))
    (hV : ContDiffOn ℝ ∞ V (closure D.carrier)) (hx : x ∈ closure D.carrier) (c : ℝ) :
    D.vectorLaplace (c • A + V) x = c • D.vectorLaplace A x + D.vectorLaplace V x := by
  let S := closure D.carrier
  let dir := fun (i : Fin d) (F : Point d → Point d) (y : Point d) =>
    fderivWithin ℝ F S y (axis i)
  have hd {F : Point d → Point d} (h : ContDiffOn ℝ ∞ F S) (i) :
      DifferentiableWithinAt ℝ (dir i F) S x :=
    (((h.fderivWithin D.uniqueDiffOn_closure (m := ∞) (by simp)).clm_apply
      contDiffOn_const).differentiableOn (by simp)) x hx
  unfold vectorLaplace
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : EqOn (dir i (c • A + V)) (c • dir i A + dir i V) S := by
    intro y hy
    have hu := D.uniqueDiffOn_closure y hy
    have ha := hA.differentiableOn (by simp) y hy
    unfold dir
    rw [fderivWithin_add hu (ha.const_smul _) (hV.differentiableOn (by simp) y hy),
      fderivWithin_const_smul hu ha]
    rfl
  change fderivWithin ℝ (dir i (c • A + V)) S x (axis i) = _
  have hu := D.uniqueDiffOn_closure x hx
  rw [fderivWithin_congr' he hx,
    fderivWithin_add hu ((hd hA i).const_smul _) (hd hV i),
    fderivWithin_const_smul hu (hd hA i)]
  rfl

namespace ReturnMotion.Material

variable [NeZero d] {D} {B C K : Set (Point d)} {M : D.ReturnMotion B C K}
  {w₀ w : Point d → Point d} (P : M.Material w₀ w) {φ : ℝ → Point d → ℝ}

/-- Velocity and pressure of (large). -/
def reference (ε t : ℝ) := ε⁻¹ • M.U (t/ε) + P.v (t/ε)

def pressure (φ : ℝ → Point d → ℝ) (ε t : ℝ) :=
  (-(ε⁻¹ ^ 2)) • M.bernoulli φ (t/ε) + ε⁻¹ • P.advected (t/ε)

/-- The regular part of the residual, measured on the slow clock. -/
def remainder (s : ℝ) (x : Point d) :=
  -D.vectorLaplace (P.v s) x + fderivWithin ℝ (P.v s) (closure D.carrier) x (P.v s x)

theorem v_fixed (s : ℝ) : ContDiffOn ℝ ∞ (P.v s) (closure D.carrier) :=
  P.v_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨mem_univ _,hx⟩

theorem remainder_smooth :
    ContDiffOn ℝ ∞ (Function.uncurry P.remainder) (univ ×ˢ closure D.carrier) :=
  (D.vectorLaplace_joint P.v_smooth).neg.add
    ((spatial_diff_smooth P.v_smooth).clm_apply P.v_smooth)

theorem reference_smooth (ε : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (P.reference ε)) (univ ×ˢ closure D.carrier) := by
  have ht : ContDiff ℝ ∞ (fun z : SpaceTime d => (z.1/ε,z.2)) :=
    (contDiff_fst.div_const ε).prodMk contDiff_snd
  exact ((M.generated.smooth.const_smul ε⁻¹).add P.v_smooth).comp ht.contDiffOn
    (fun _ hp => ⟨mem_univ _,hp.2⟩)

theorem pressure_smooth (hφ : D.TimePotential B M.U φ) (ε : ℝ) :
    D.ScalarFamily (P.pressure φ ε) := by
  have ht : ContDiff ℝ ∞ (fun z : SpaceTime d => (z.1/ε,z.2)) :=
    (contDiff_fst.div_const ε).prodMk contDiff_snd
  exact (((M.bernoulli_smooth hφ).smooth.const_smul (-(ε⁻¹ ^ 2))).add
    (P.advected_smooth.smooth.const_smul ε⁻¹)).comp ht.contDiffOn (fun _ hp => ⟨mem_univ _,hp.2⟩)

theorem reference_time (ε t : ℝ) (hx : x ∈ D.carrier) :
    deriv (fun s => P.reference ε s x) t =
      ε⁻¹ • (ε⁻¹ • deriv (fun s => M.U s x) (t/ε)) +
        ε⁻¹ • deriv (fun s => P.v s x) (t/ε) := by
  have h₁ := time_partial ((smooth_at M.generated.smooth (t/ε) hx).differentiableAt (by simp))
  have h₂ := time_partial ((smooth_at P.v_smooth (t/ε) hx).differentiableAt (by simp))
  have ht : HasDerivAt (fun t => t/ε) ε⁻¹ t := by
    simpa only [one_div] using (hasDerivAt_id' t).div_const ε
  rw [h₁.deriv,h₂.deriv]
  exact (((h₁.scomp t ht).const_smul ε⁻¹).add (h₂.scomp t ht)).deriv

theorem pressure_gradient (hφ : D.TimePotential B M.U φ) (ε t : ℝ) (hx : x ∈ D.carrier) :
    gradient (P.pressure φ ε t) x =
      (-(ε⁻¹ ^ 2)) • gradient (M.bernoulli φ (t/ε)) x +
        ε⁻¹ • gradient (P.advected (t/ε)) x := by
  have h₁ := closure_diff_at ((M.bernoulli_smooth hφ).spatial (t/ε)) hx
  have h₂ := closure_diff_at (P.advected_smooth.spatial (t/ε)) hx
  rw [pressure,gradient,fderiv_add (h₁.const_smul _) (h₂.const_smul _),
    fderiv_const_smul h₁,fderiv_const_smul h₂,map_add,map_smul,map_smul]
  rfl

end ReturnMotion.Material

end NavierStokes.Domain
