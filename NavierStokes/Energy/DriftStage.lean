module

public import NavierStokes.Energy.DriftForce
import Mathlib.Tactic.Ring

/-!
# Solving finite stages in an L⁴-dependent drift

The drift belongs to the linear part of the ODE. It need not be
skew-adjoint. Cancellation is used for the quadratic part only.
We read the resulting trajectory as a forced trajectory, with the
time-dependent linear term included in the load.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

namespace NavierStokes
namespace Energy.Galerkin

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure DriftStage (J : W → V) (G : V → V → ℝ) (T : V → V → V → ℝ)
    (f : ℝ → V → V → ℝ) (a b ν : ℝ) (x : W) where
  field : ℝ → W → W
  solve : ∃ u, SolvesAE field a b x u
  deriv : ∀ u, SolvesAE field a b x u → MemLp (deriv u) 2 (volume.restrict (Icc a b))
  test : ∀ u, SolvesAE field a b x u → ∀ᵐ t, t ∈ Icc a b → ∀ z : W,
    HasDerivAt (fun s => ⟪z, u s⟫)
      (-ν * G (J z) (J (u t)) - T (J (u t)) (J (u t)) (J z) + f t (J (u t)) (J z)) t

variable [CompleteSpace V] [CompleteSpace H] {a b : ℝ}

def Frame.driftStage {j : V → H} (r : Frame j)
    (i : V →L[ℝ] H) (G : V → V → ℝ) (hG : ∀ z w, ⟪z, w⟫ = ⟪i z, i w⟫ + G z w)
    (C : V →L[ℝ] V →L[ℝ] V) (T : V → V → V → ℝ)
    (hC : ∀ u v w, ⟪w, C u v⟫ = -T u v w) (hT : ∀ u, T u u u = 0)
    (g : ℝ → V) (A : ℝ → V →L[ℝ] V) (f : ℝ → V → V → ℝ)
    (hF : ∀ t v w, ⟪w, g t⟫ + ⟪w,A t v⟫ = f t v w)
    (hab : a ≤ b) (hf : MemLp g 2 (volume.restrict (Icc a b)))
    (hA : ContinuousOn A (Icc a b)) (ν : ℝ) (n : ℕ) (x : H) :
    DriftStage (r.J n) G T f a b ν (r.data n x) := by
  let P : Dynamics V := ⟨fun _ => 0, fun t => ν • gram i + A t, fun _ => C⟩
  have h : P.Regular a b := ⟨continuousOn_const,continuousOn_const.add hA,continuousOn_const⟩
  have hc : P.Cancel a b := fun _ _ u => (hC u u u).trans (by rw [hT,neg_zero])
  refine ⟨r.field P ν g n,(r.solve hab h hc ν hf n x).imp (fun _ huv => huv.1),
    fun _ hw => r.deriv_L2 hw h hf,?_⟩
  intro v hv
  filter_upwards [r.test hv] with t ht hm z
  have he := ht hm z
  have htest (v w : V) :
      ⟪w, P.field t v⟫ - ν * ⟪w,v⟫ + ⟪w,g t⟫ =
        -ν * G w v - T v v w + f t v w := by
    change ⟪w, 0 + (ν • gram i v + A t v) + C v v⟫ - _ + _ = _
    rw [zero_add,inner_add_right,inner_add_right,inner_smul_right,gram_inner,hC,hG w v,← hF]
    ring
  rw [htest] at he
  exact he

end Energy.Galerkin

namespace Domain
open Energy.Galerkin

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
  {a b : ℝ} {B : ℝ → D.Drift} {g : ℝ → D.VDual}

def stageDrift (B : ℝ → D.Drift) (t : ℝ) : D.VGraph →L[ℝ] D.VGraph :=
  D.VRiesz ∘L (B t ∘L D.VEmbedFour hd)

private theorem comp_dual_continuous {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : StrongDual ℝ X →L[ℝ] X)
    (J : X →L[ℝ] Y) {L : ℝ → Y →L[ℝ] StrongDual ℝ X}
    (h : ContinuousOn L (Icc a b)) :
    ContinuousOn (fun t => A ∘L (L t ∘L J)) (Icc a b) :=
  continuousOn_const.clm_comp (h.clm_comp continuousOn_const)

theorem stageDrift_continuous (hB : ContinuousOn B (Icc a b)) :
    ContinuousOn (D.stageDrift hd B) (Icc a b) :=
  comp_dual_continuous D.VRiesz (D.VEmbedFour hd) hB

theorem stageDrift_test (B : ℝ → D.Drift) (g : ℝ → D.VDual) (t : ℝ) (v w : D.VGraph) :
    ⟪w,D.VRiesz (g t)⟫ + ⟪w,D.stageDrift hd B t v⟫ =
      (g t + B t (D.VEmbedFour hd v)) w := by
  simp only [stageDrift,ContinuousLinearMap.comp_apply,D.VRiesz_test,add_apply]

def driftPlan (hab : a ≤ b) (ν : ℝ) (hB : ContinuousOn B (Icc a b))
    (hg : MemLp g 2 (volume.restrict (Icc a b))) (n : ℕ) (y : D.Velocity) :
    DriftStage (V := D.VGraph) (W := D.trial n) (D.trialLift n)
      (fun v w => ⟪v.val.snd,w.val.snd⟫) (fun v w z => D.trilinear hd v w z)
      (fun t v w => (g t + B t (D.VEmbedFour hd v)) w) a b ν (D.trialDatum n y) :=
  D.spectral.driftStage D.massInclusion (fun v w => ⟪v.val.snd,w.val.snd⟫)
    D.VGraph_inner (D.advectiveDrift (D.trilinear hd))
    (fun u v w => D.trilinear hd u v w) (D.advectiveDrift_test (D.trilinear hd))
    (fun u => D.trilinear_diag hd u u)
    (fun t => D.VRiesz (g t)) (D.stageDrift hd B)
    (fun t v w => (g t + B t (D.VEmbedFour hd v)) w) (D.stageDrift_test hd B g)
    hab (D.VRiesz_L2 hg) (D.stageDrift_continuous hd hB) ν n y

theorem solveDrift (hab : a ≤ b) (ν : ℝ) (hB : ContinuousOn B (Icc a b))
    (hg : MemLp g 2 (volume.restrict (Icc a b))) (n : ℕ) (y : D.Velocity) :
    ∃ u : ℝ → D.trial n, D.SolvesFree hd ν
      (D.driftForce hd B g (fun t => D.trialLift n (u t))) a b y n u := by
  let r := D.driftPlan hd hab ν hB hg n y
  obtain ⟨u,hu⟩ := r.solve
  refine ⟨u,hu.initial,hu.ac,?_,r.deriv u hu,r.test u hu⟩
  filter_upwards [hu.deriv] with t ht hm
  exact (ht (Icc_subset_uIcc hm)).differentiableAt.hasDerivAt

end Domain
end NavierStokes
