module

public import NavierStokes.Layers.CollarExtend

/-! # Solenoidal extension of a smooth tangential field (§3.1)

Choose a compactly supported primitive equal to the identity near zero.
Its derivative is the zero-integral cutoff in the paper.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {b : Point d → Point d} {y : Point d}

theorem surfaceDiv_smul (D : Domain d) (a : ℝ) (hb : DifferentiableAt ℝ b y) :
    D.surfaceDiv (fun z => a • b z) y = a * D.surfaceDiv b y := by
  have h : HasFDerivAt (fun z => a • b z) (a • fderiv ℝ b y) y :=
    hb.hasFDerivAt.const_smul a
  simp [surfaceDiv,h.fderiv,Finset.mul_sum]

namespace TubeWidth

variable (T : D.TubeWidth) {r : ℝ}

def cutoff : ContDiffBump (0 : ℝ) :=
  ⟨T.radius / 2 / 2,T.radius / 2,half_pos (half_pos T.pos),half_lt_self (half_pos T.pos)⟩

def primitive (r : ℝ) := r * T.cutoff r

theorem primitive_smooth : ContDiff ℝ ∞ T.primitive := contDiff_id.mul T.cutoff.contDiff

theorem primitive_deriv_smooth : ContDiff ℝ ∞ (deriv T.primitive) :=
  (T.primitive_smooth.fderiv_right (by simp)).clm_apply (contDiff_const (c := (1:ℝ)))

theorem primitive_near : T.primitive =ᶠ[𝓝 (0:ℝ)] id := by
  filter_upwards [T.cutoff.eventuallyEq_one] with s hs
  exact (congrArg (s * ·) hs).trans (mul_one _)

theorem primitive_vanish (hr : T.radius / 2 < |r|) :
    T.primitive =ᶠ[𝓝 r] fun _ => 0 := by
  filter_upwards [continuousAt_id.abs.eventually (lt_mem_nhds hr)] with s hs
  rw [primitive,T.cutoff.zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_eq_abs]; exact le_of_lt hs),mul_zero]

def tangential (b : Point d → Point d) (r : ℝ) (y : Point d) :=
  deriv T.primitive r • b y

def correction (b : Point d → Point d) (r : ℝ) (y : Point d) :=
  -T.primitive r * D.surfaceDiv b y

def liftProfile (b : Point d → Point d) := T.combine (T.tangential b) (T.correction b)

def lift (b : Point d → Point d) := T.extend (T.liftProfile b)

theorem lift_capped (b : Point d → Point d) : T.Capped (T.liftProfile b) := by
  intro r _ hr y _
  have h := T.primitive_vanish hr
  simp [liftProfile,combine,tangential,correction,h.self_of_nhds,h.deriv_eq]

theorem tangential_smooth (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (T.tangential b).uncurry :=
  (T.primitive_deriv_smooth.comp contDiff_fst).smul (hb.comp contDiff_snd)

theorem correction_smooth (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (T.correction b).uncurry :=
  (T.primitive_smooth.comp contDiff_fst).neg.mul ((D.surfaceDiv_smooth hb).comp contDiff_snd)

theorem lift_smooth (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (T.lift b) :=
  T.extend_smooth (T.lift_capped b) fun _ _ _ hy =>
    T.combine_smooth hy (T.tangential_smooth hb).contDiffAt (T.correction_smooth hb).contDiffAt

theorem lift_compact (b : Point d → Point d) : HasCompactSupport (T.lift b) :=
  T.extend_compact (T.lift_capped b)

theorem lift_wall (b : Point d → Point d) (hy : y ∈ frontier D.carrier) :
    T.lift b y = b y := by
  rw [lift,T.extend_wall _ hy]
  simp [liftProfile,combine,tangential,correction,T.primitive_near.deriv_eq,
    T.primitive_near.self_of_nhds]

theorem lift_div (hb : ContDiff ℝ ∞ b)
    (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y,b y⟫ = 0) (x : Point d) :
    Piola.div (T.lift b) x = 0 := by
  apply T.extend_div (T.lift_capped b)
    (fun _ _ _ _ => (T.tangential_smooth hb).contDiffAt)
    (fun _ _ _ _ => (T.correction_smooth hb).contDiffAt) _ _ x
  · intro r _ y hy
    rw [tangential,real_inner_smul_right,ht y hy,mul_zero]
  · intro r _ y _
    have he : HasDerivAt (fun s => T.correction b s y)
        (-deriv T.primitive r * D.surfaceDiv b y) r :=
      (T.primitive_smooth.differentiable (by simp) r).hasDerivAt.neg.mul_const _
    unfold tangential
    rw [he.deriv,D.surfaceDiv_smul _ (hb.differentiable (by simp) y),
      neg_mul,add_neg_cancel]

end TubeWidth
end NavierStokes.Domain
