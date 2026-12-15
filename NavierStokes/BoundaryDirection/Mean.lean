module

public import NavierStokes.BoundaryDirection.Parity
public import NavierStokes.BoundaryDirection.Amplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # First moment of the normal transport of a heat wave

The first argument is the tangential component of the leading layer,
the second the inward velocity. Their relative complex phase fixes the
sign of the induced wall velocity.
-/

@[expose] public section

open Set Filter Complex
open scoped Real ContDiff Topology ComplexConjugate
noncomputable section

namespace NavierStokes.BoundaryDirection

open Layers

variable {m n : ℕ}

def drift (n m : ℕ) (u v : ℂ) : ℝ :=
  if n = m then 1/2 * (u * conj v / root n).re else 0

def transport (n m : ℕ) (u v : ℂ) (z θ : ℝ) : ℝ :=
  dz (peel n u) z θ * wave m v θ

theorem transport_mem (hn : 0 < n) (m : ℕ) (u v : ℂ) :
    Cell (transport n m u v) :=
  (peel_mem hn u).dz_mem.times_trig (Trig.basic _ _)

theorem transport_even (hn : Odd n) (hm : Odd m) (u v : ℂ) :
    EvenPhase (transport n m u v) := by
  intro z θ
  rw [transport,transport,(peel_odd hn u).dz_mem z θ,wave_odd hm,neg_mul_neg]

theorem transport_mean (hn : 0 < n) (hm : 0 < m) (u v : ℂ) (z : ℝ) :
    avg (transport n m u v z) = if n = m then
      1/2 * (-u * root n * damp (root n) z * conj v).re else 0 := by
  unfold transport
  simp_rw [dz_peel hn,peel,mode]
  simp only [avg_wave_mul (by exact_mod_cast hn : 0 < (n:ℤ)) (by exact_mod_cast hm : 0 < (m:ℤ)),
    Int.ofNat_inj]

theorem transport_moment (hn : 0 < n) (hm : 0 < m) (u v : ℂ) :
    Moment (transport n m u v) (-drift n m u v) := by
  refine ⟨fun z => ((transport_mem hn m u v).section_trig z).smooth.continuous,?_⟩
  simp_rw [transport_mean hn hm,drift]
  split
  · have h := root_ne hn
    have he : -(1 / 2 * (u * conj v / root n).re) =
        1/2 * ((-u * root n * conj v) * (1 / root n ^ 2)).re := by
      rw [show (-u * root n * conj v) * (1 / root n ^ 2) =
        -(u * conj v / root n) by field_simp,neg_re,mul_neg]
    rw [he]
    apply ((((Integrates.atom1 (root_pos hn)).scale (-u * root n * conj v)).real).scale
      (1/2:ℝ)).congr
    intro z
    rw [show -u * root n * conj v * atom (root n) 1 z =
        z * (-u * root n * damp (root n) z * conj v) by unfold atom;ring,
        mul_re (z:ℂ),ofReal_re,ofReal_im]
    ring
  simp only [neg_zero,mul_zero]
  exact Integrates.zero

theorem drift_same (hn : 0 < n) (u v : ℂ) :
    drift n n u v = ((u * conj v).re + (u * conj v).im) / denom n := by
  let a := Real.sqrt ((n:ℝ)/2)
  have ha : 0 < a := by unfold a; positivity
  have he : Real.sqrt (2 * n) = 2 * a := by
    rw [show 2 * (n:ℝ) = 2^2 * ((n:ℝ)/2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hr : (root n).re = a := by simp [root,a]
  have hi : (root n).im = a := by simp [root,a]
  rw [drift,ite_eq_left rfl,div_re,normSq_apply,hr,hi,denom,he]
  rw [show a*a+a*a = 2*a^2 by ring]
  field_simp

theorem drift_scalar (hn : 0 < n) (a b : ℝ) (u v : ℂ) :
    drift n n (a*u) (b*v) = a * b * drift n n u v := by
  rw [drift_same hn,drift_same hn,map_mul,conj_ofReal,
    show (a:ℂ)*u*(b*conj v) = (↑(a*b):ℂ)*(u*conj v) by rw [ofReal_mul];ring]
  simp only [mul_re (↑(a*b):ℂ),mul_im (↑(a*b):ℂ),ofReal_re,ofReal_im]
  ring

end NavierStokes.BoundaryDirection
