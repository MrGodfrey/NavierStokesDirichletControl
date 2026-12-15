module

public import NavierStokes.NormalWave.Projection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact wall interaction for the two quadratures

After taking the conjugate product the fast phase cancels. Only the terms containing a gradient
error remain in the remainder.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain Complex
open scoped ComplexConjugate

variable {D : Domain d} {e x : Point d} {k : ℕ} {a : SpaceTime d → ℝ}
  {L : Set (SpaceTime d)} {K : Set (Point d)} {M B R : ℝ}

def crossError (a v : ℝ) (r s : ℂ) : ℂ :=
  ↑a * s - conj r * (s - I * ((a:ℂ)*↑v))

theorem interaction_scalar {a v F G T S : ℝ} {z r s : ℂ} (hz : z * conj z = 1)
    (hf : (F:ℂ) + I * ↑G = z * (↑a - r))
    (ht : (T:ℂ) + I * ↑S = z * (s - I * ((a:ℂ) * ↑v))) :
    (F-G)*T + (F+G)*S =
      -a^2 * v + ((crossError a v r s).re + (crossError a v r s).im) := by
  have h : conj ((F:ℂ) + I * ↑G) * ((T:ℂ) + I * ↑S) =
      -I * ((a:ℂ)^2 * ↑v) + crossError a v r s := by
    rw [hf,ht,map_mul,map_sub,conj_ofReal,mul_mul_mul_comm,mul_comm (conj z),hz,one_mul]
    unfold crossError
    ring
  have h' := congrArg (fun w : ℂ => w.re + w.im) h
  simp only [conj_re,conj_im,mul_re,mul_im,add_re,add_im,neg_re,neg_im,I_re,I_im,
    ofReal_re,ofReal_im,pow_two] at h'
  linear_combination h'

namespace Pair

variable (Y : Pair D e a k L M R B) (V : Fin d → SpaceTime d → ℝ)

def cross (i : Fin d) (z : SpaceTime d) : ℂ :=
  crossError (a z) (V i z) (Y.normalError z) (Y.tangentError i z)

def error (z : SpaceTime d) : Point d :=
  ∑ i, ((Y.cross V i z).re + (Y.cross V i z).im) • axis i

theorem error_coord (z : SpaceTime d) (i : Fin d) :
    Y.error V z i = (Y.cross V i z).re + (Y.cross V i z).im := by
  rw [← axes,error,sum_inner]
  simp only [real_inner_smul_left,axes]
  simp [axis,PiLp.single_apply]

theorem error_zero (t : ℝ) (ht : ∀ y, a (t,y) = 0) (hx : x ∈ closure D.carrier) :
    Y.error V (t,x) = 0 := by
  ext i
  simp [error_coord,cross,crossError,ht,tangentError,normalError,Y.demod_zero t ht hx]

theorem interaction (hV : ∀ t x, x ∈ frontier D.carrier → ∀ i,
    a (t,x) * V i (t,x) = a (t,x) * direction D e x i)
    (t : ℝ) (hx : x ∈ frontier D.carrier) :
    (Y.u.F (t,x) - Y.v.F (t,x)) • tangential D Y.u.p Y.u.F t x +
    (Y.u.F (t,x) + Y.v.F (t,x)) • tangential D Y.v.p Y.v.F t x =
      (-(a (t,x))^2) • direction D e x + Y.error V (t,x) := by
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,error_coord,cross,crossError,
    ← ofReal_mul,hV t x hx]
  simpa only [crossError,← ofReal_mul] using interaction_scalar (oscillation_unit e M t x) (Y.control_complex t hx)
    (Y.tangent_complex t hx i)

end Pair

end NavierStokes.NormalWave
