module

public import NavierStokes.Layers.SmallPairs
import Mathlib.Tactic.Ring

/-! # Explicit lead, curvature and zero-integral wall profiles -/

@[expose] public section
noncomputable section

open Set Filter Complex MeasureTheory
open scoped ContDiff Topology

namespace NavierStokes.Layers

variable {n : ℕ} {f g : Profile}

theorem Cell.tail_unique (hf : Cell f) (hg : Cell g) (hd : ∀ z θ, dz g z θ = -f z θ) :
    radialTail f = g := by
  funext z θ
  have hh : ∀ s, HasDerivAt (fun z => g z θ - radialTail f z θ) 0 s := by
    intro s
    have h := ((hg.radial θ).differentiable (by simp) s).hasDerivAt.sub
      ((hf.radialTail_spec.1.radial θ).differentiable (by simp) s).hasDerivAt
    change HasDerivAt _ (dz g s θ - dz (radialTail f) s θ) s at h
    rw [hd,hf.radialTail_spec.2,Pi.neg_apply,Pi.neg_apply,sub_self] at h
    exact h
  have he : (fun s => g s θ - radialTail f s θ) = fun _ => g z θ - radialTail f z θ :=
    funext fun s => is_const_of_deriv_eq_zero (fun x => (hh x).differentiableAt)
      (fun x => (hh x).deriv) s z
  have hu := (hg.decay θ).sub (hf.radialTail_spec.1.decay θ)
  change Tendsto (fun s => g s θ - radialTail f s θ) atTop _ at hu
  rw [he,sub_zero] at hu
  exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hu)).symm

def peel (n : ℕ) (u : ℂ) : Profile := mode n (fun z => u * damp (root n) z)

theorem peel_mem (hn : 0 < n) (u : ℂ) : Cell (peel n u) :=
  Cell.basic n ((Damped.damped (root_pos hn)).scale u)

theorem peel_heat (hn : 0 < n) (u : ℂ) (z θ : ℝ) : heat (peel n u) z θ = 0 := by
  let w := fun z => u * damp (root n) z
  have hw : Damped w := .scale _ (.damped (root_pos hn))
  have hd : deriv w = fun z => u * (-root n * damp (root n) z) :=
    funext fun z => ((damp_deriv (root n) z).const_mul u).deriv
  have he (z) : HasDerivAt (deriv w) (pole n^2 * w z + (0:ℂ)) z := by
    rw [hd,show pole n = root n by simp [pole]]
    convert ((damp_deriv (root n) z).const_mul (-root n)).const_mul u using 1
    unfold w
    ring
  change heat (mode n w) z θ = 0
  rw [mode_heat (f := fun _ => 0) n hw he]
  simp [mode,wave]

theorem dz_peel (hn : 0 < n) (u : ℂ) (z θ : ℝ) :
    dz (peel n u) z θ = peel n (-u*root n) z θ := by
  have hw := (Damped.damped (root_pos hn)).scale u
  unfold dz peel
  rw [mode_deriv _ hw]
  change wave n (deriv (fun s => u * damp (root n) s) z) θ = _
  rw [((damp_deriv (root n) z).const_mul u).deriv,mode]
  congr 1
  ring

theorem peel_tail (hn : 0 < n) (u : ℂ) :
    radialTail (peel n u) = peel n (u / root n) := by
  apply (peel_mem hn u).tail_unique (peel_mem hn _)
  intro z θ
  have h : root n ≠ 0 := fun he => by simpa [he] using root_pos hn
  rw [dz_peel hn,neg_mul,div_mul_cancel₀ _ h]
  simp [peel,mode,wave]

theorem peel_wall (n : ℕ) (u : ℂ) : peel n u 0 = wave n u := by
  funext θ
  simp [peel,mode]

theorem peel_cos (n : ℕ) (θ : ℝ) : peel n (-1) 0 θ = -Real.cos (n * θ) := by
  rw [peel_wall]
  simp [wave,phase,Complex.exp_re]

theorem peel_mean (hn : 0 < n) (u : ℂ) (z : ℝ) : avg (peel n u z) = 0 :=
  avg_wave_ne (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0) _

def resonant (f : Profile) (z θ : ℝ) := (-1/2:ℝ) * (z * f z θ)

theorem Cell.resonant_mem (hf : Cell f) : Cell (resonant f) := hf.times_z.scale _

theorem dz_times (hf : Cell f) : dz (fun z θ => z * f z θ) = fun z θ => f z θ + z * dz f z θ := by
  funext z θ
  have h := ((hasDerivAt_id' z).mul ((hf.radial θ).differentiable (by simp) z).hasDerivAt).deriv
  rw [one_mul] at h
  exact h

theorem resonant_heat (hf : Cell f) (he : ∀ z θ, heat f z θ = 0) (z θ : ℝ) :
    heat (resonant f) z θ = dz f z θ := by
  change heat ((-1/2:ℝ) • (fun z θ => z * f z θ)) z θ = _
  rw [heat_scale hf.times_z]
  have h := he z θ
  change deriv (f z) θ - dz (dz f) z θ = 0 at h
  change (-1/2:ℝ) * (deriv (fun θ => z * f z θ) θ -
    dz (dz (fun z θ => z * f z θ)) z θ) = _
  rw [dz_times hf,dz_add hf hf.dz_mem.times_z,dz_times hf.dz_mem,
    deriv_const_mul z ((hf.section_trig z).smooth.differentiable (by simp) _),sub_eq_zero.mp h]
  ring

end NavierStokes.Layers
