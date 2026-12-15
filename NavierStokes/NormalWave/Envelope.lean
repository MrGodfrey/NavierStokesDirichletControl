module

public import NavierStokes.NormalWave.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds on smooth maps over the closed cylinder

These estimates keep the ambient derivatives, including all mixed time derivatives.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain Complex

variable {D : Domain d} {k : ℕ} {A B : ℝ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : SpaceTime d → E} {u v : Pulse d}

structure Envelope (D : Domain d) (k : ℕ) (f : SpaceTime d → E) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : OnClosure D k f A

namespace Envelope

theorem mono (h : Envelope D k f A) (hAB : A ≤ B) : Envelope D k f B :=
  ⟨h.smooth,fun z hz => (h.bound z hz).mono hAB⟩

theorem map (h : Envelope D k f A) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    Envelope D k (L ∘ f) A :=
  ⟨L.contDiff.comp h.smooth,fun z hz => ((h.bound z hz).map h.smooth.contDiffAt L).mono
    (mul_le_of_le_one_left (h.bound z hz).nonneg hL)⟩

theorem add (h : Envelope D k f A) (w : Envelope D k g B) :
    Envelope D k (fun z => f z + g z) (A+B) :=
  ⟨h.smooth.add w.smooth,fun z hz => (h.bound z hz).add (w.bound z hz)
    h.smooth.contDiffAt w.smooth.contDiffAt⟩

theorem sub (h : Envelope D k f A) (w : Envelope D k g B) :
    Envelope D k (fun z => f z - g z) (A+B) :=
  ⟨h.smooth.sub w.smooth,fun z hz => (h.bound z hz).sub (w.bound z hz)
    h.smooth.contDiffAt w.smooth.contDiffAt⟩

theorem mul (h : Envelope D k u A) (w : Envelope D k v B) :
    Envelope D k (fun z => u z * v z) (2^k*A*B) :=
  ⟨h.smooth.mul w.smooth,fun z hz => jet_mul h.smooth.contDiffAt w.smooth.contDiffAt
    (h.bound z hz) (w.bound z hz)⟩

theorem scale (h : Envelope D k u A) (c : ℂ) :
    Envelope D k (fun z => c*u z) (‖c‖*A) :=
  ⟨contDiff_const.mul h.smooth,fun z hz => jet_scale h.smooth.contDiffAt (h.bound z hz) c⟩

theorem imag (h : Envelope D k u A) : Envelope D k (fun z => I*u z) A := by
  simpa only [norm_I,one_mul] using h.scale I

theorem conj (h : Envelope D k u A) : Envelope D k (fun z => (starRingEnd ℂ) (u z)) A :=
  h.map conjCLE.toContinuousLinearMap
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp)

theorem extract (h : Envelope D k u A) :
    Envelope D k (fun z => (u z).re + (u z).im) (A+A) :=
  (h.map reCLM (reCLM.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]; exact abs_re_le_norm z)).add
  (h.map imCLM (imCLM.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]; exact abs_im_le_norm z))

theorem complex {r : SpaceTime d → ℝ} (h : Envelope D k r A) :
    Envelope D k (fun z => (r z : ℂ)) A :=
  h.map ofRealCLM (ofRealCLM.opNorm_le_bound zero_le_one fun z => by simp)

theorem sum {g : Fin d → SpaceTime d → E} (h : ∀ i, Envelope D k (g i) A) :
    Envelope D k (fun z => ∑ i, g i z) (d * A) :=
  ⟨ContDiff.sum fun i _ => (h i).smooth,fun z hz =>
    jet_dsum (fun i => (h i).smooth) (fun i => (h i).bound z hz)⟩

theorem basis {r : SpaceTime d → ℝ} (h : Envelope D k r A) (i : Fin d) :
    Envelope D k (fun z => r z • axis i) A :=
  h.map ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [norm_smul,axis])

end Envelope

end NavierStokes.NormalWave
