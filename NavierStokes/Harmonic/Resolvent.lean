module

public import NavierStokes.Energy.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real harmonic response of a coercive form

For T = i i*, project (u,0) onto the graph of ωT. Its coordinates q,z
satisfy q + ωTz = u and z = ωTq. The graph projection is used only
for bounded time-independent maps; no compact spectral expansion is needed. -/

@[expose] public section

open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Harmonic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {ω M : ℝ} {P : ℝ → H →L[ℝ] H}


open Energy

section
variable (i) (ω : ℝ)

def kernel : H →L[ℝ] H := ω • (i ∘L i.adjoint)

def graph : Submodule ℝ (WithLp 2 (H × H)) :=
  (WithLp.sndL 2 ℝ H H - kernel i ω ∘L WithLp.fstL 2 ℝ H H).ker

instance : CompleteSpace (graph i ω) :=
  completeSpace_coe_iff_isComplete.mpr
    (WithLp.sndL 2 ℝ H H - kernel i ω ∘L WithLp.fstL 2 ℝ H H).isClosed_ker.isComplete

def cosine : H →L[ℝ] H := smoothing (graph i ω)
def sine : H →L[ℝ] H := kernel i ω ∘L cosine i ω
def cosineV : H →L[ℝ] V := ω • (i.adjoint ∘L sine i ω)
def sineV : H →L[ℝ] V := ω • (i.adjoint ∘L cosine i ω)

theorem kernel_inner (u v : H) :
    ⟪kernel i ω u,v⟫ = ω * ⟪i.adjoint u,i.adjoint v⟫ := by
  change ⟪ω • i (i.adjoint u),v⟫ = _
  rw [real_inner_smul_left,ContinuousLinearMap.adjoint_inner_right]

theorem kernel_swap (u v : H) : ⟪kernel i ω u,v⟫ = ⟪u,kernel i ω v⟫ := by
  rw [real_inner_comm (kernel i ω v) u,kernel_inner,kernel_inner,real_inner_comm]

theorem cosine_eq (u : H) : cosine i ω u + kernel i ω (sine i ω u) = u := by
  let M := graph i ω
  let x := WithLp.toLp 2 (u,(0:H))
  have hz : (smoothingLift M u).snd = sine i ω u := by
    apply sub_eq_zero.mp
    exact smoothingLift_mem M u
  refine ext_inner_left ℝ (fun w => ?_)
  have hw : WithLp.toLp 2 (w,kernel i ω w) ∈ M := by
    change kernel i ω w - kernel i ω w = 0
    exact sub_self _
  have he := (Submodule.mem_orthogonal _ _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := M) x) _ hw
  rw [inner_sub_right] at he
  change (⟪w,u⟫ + ⟪kernel i ω w,(0:H)⟫) -
    (⟪w,cosine i ω u⟫ + ⟪kernel i ω w,(smoothingLift M u).snd⟫) = 0 at he
  rw [inner_zero_right,add_zero,hz,kernel_swap] at he
  rw [inner_add_right]
  exact (sub_eq_zero.mp he).symm

theorem cosine_mass (u : H) : i (cosineV i ω u) = u - cosine i ω u := by
  change i (ω • i.adjoint (sine i ω u)) = _
  rw [map_smul]
  exact eq_sub_of_add_eq' (cosine_eq i ω u)

theorem sine_mass (u : H) : i (sineV i ω u) = sine i ω u := by
  change i (ω • i.adjoint (cosine i ω u)) = _
  rw [map_smul]
  rfl

theorem energy (u : H) :
    ‖cosine i ω u‖^2 + ‖sine i ω u‖^2 +
      ω * (‖i.adjoint (cosine i ω u)‖^2 + ‖i.adjoint (sine i ω u)‖^2) =
    ⟪cosine i ω u,u⟫ + ⟪sine i ω u,u⟫ := by
  let q := cosine i ω u
  let z := sine i ω u
  have hq : ⟪q,u⟫ = ‖q‖^2 + ‖z‖^2 := by
    nth_rw 1 [show u = q + kernel i ω z from (cosine_eq i ω u).symm]
    rw [inner_add_right,real_inner_self_eq_norm_sq,← kernel_swap]
    exact congrArg (‖q‖ ^ 2 + ·) (real_inner_self_eq_norm_sq z)
  have hz : ⟪z,u⟫ = ω * ‖i.adjoint q‖^2 + ω * ‖i.adjoint z‖^2 := by
    nth_rw 1 [show u = q + kernel i ω z from (cosine_eq i ω u).symm]
    rw [inner_add_right,real_inner_comm (kernel i ω z) z,kernel_inner,real_inner_self_eq_norm_sq]
    have h : ⟪z,q⟫ = ω * ‖i.adjoint q‖^2 := by
      change ⟪kernel i ω q,q⟫ = _
      rw [kernel_inner,real_inner_self_eq_norm_sq]
    rw [h]
  rw [mul_add]
  exact congrArg₂ (· + ·) hq.symm hz.symm

end

end NavierStokes.Harmonic
