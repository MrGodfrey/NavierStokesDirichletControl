module

public import NavierStokes.Linear.Symmetric
import Mathlib.Tactic.Abel

/-!
# All spatial orders for the physical adjoint system

A smooth ambient coefficient gives an unprojected, smooth elliptic
load at every interior time. No regularity of the initial data beyond
membership in the form domain enters this argument.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Background

open Domain Strong

variable {d : ℕ} {D : Domain d} {B : Background d} {a b : ℝ}
    {x : D.VGraph} {w : ℝ → D.VGraph} {e : D.Path} {k : ℕ}

def force (D : Domain d) (B : Background d) (w : ℝ → D.VGraph) : D.Path :=
  Linear.load D.massInclusion (B.backward D) w

theorem force_eq (t : ℝ) :
    B.force D w t = B.sym D t (w t) - deriv (D.massInclusion ∘ w) t := by
  unfold force Linear.load sym
  abel

theorem force_step (hd : d = 2 ∨ d = 3)
    (hu : SmoothOrder D (k+2) (D.massInclusion ∘ w) (Ioo a b)) :
    SmoothOrder D (k+1) (B.force D w) (Ioo a b) := by
  obtain ⟨F,hF,he⟩ := B.sym_order D hd hu
  obtain ⟨G,hG,hg⟩ := (hu.mono (Nat.le_succ (k+1))).derivative isOpen_Ioo
  refine ⟨F-G,hF.sub hG,fun t ht => ?_⟩
  rw [Pi.sub_apply,map_sub,he t ht,hg t ht,force_eq]

variable [NeZero d]

theorem force_velocity
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) a b x 0 w e)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    (D.stokesSolve (B.force D w t)).1 = D.vToDirichlet (w t) :=
  linear_load_stokes hw (B.backward_smooth D) ht

theorem velocity_step
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) a b x 0 w e)
    (hf : SmoothOrder D k (B.force D w) (Ioo a b)) :
    SmoothOrder D (k+2) (D.massInclusion ∘ w) (Ioo a b) := by
  obtain ⟨F,hF,he⟩ := hf
  refine ⟨_,(D.stokesVelocityLift k).contDiff.comp_contDiffOn hF,fun t ht => ?_⟩
  rw [Function.comp_apply,D.stokesVelocityLift_apply,he t ht,force_velocity hw ht]
  rfl

omit [NeZero d] in
theorem orders (hd : d = 2 ∨ d = 3)
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) a b x 0 w e) :
    (∀ k, SmoothOrder D k (D.massInclusion ∘ w) (Ioo a b)) ∧
      ∀ k, SmoothOrder D k (B.force D w) (Ioo a b) := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  have hf (k) : SmoothOrder D k (B.force D w) (Ioo a b) := by
    induction k with
    | zero =>
      have h := hw.smooth_load D.massInclusion_compact D.massInclusion_injective
        (B.backward_smooth D)
      exact ⟨_,D.vectorSobolev0.contDiff.comp_contDiffOn h,fun t _ => D.vectorSobolev0_apply _⟩
    | succ k ih => exact force_step hd (velocity_step hw ih)
  exact ⟨fun k => (velocity_step hw (hf k)).mono (by omega),hf⟩

def reverse (B : Background d) (a b : ℝ) : Background d where
  field := fun z => B.field (reflect a b z.1,z.2)
  smooth := B.smooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

omit [NeZero d] in
theorem reverse_backward (D : Domain d) (B : Background d) (a b : ℝ) :
    (B.reverse a b).backward D = B.reversed D a b := rfl

end NavierStokes.Linear.Background
