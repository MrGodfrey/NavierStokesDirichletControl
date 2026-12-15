module

public import NavierStokes.NormalWave.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Demodulating the harmonic gradient

The elliptic loss was paid before restoring harmonicity. A final loss of k powers of frequency
is paid here to remove the carrier.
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
  {L : Set (SpaceTime d)} {M B R : ℝ}

def oscillation (e : Point d) (M : ℝ) := static (carrier 0 (plane e) M)

theorem oscillation_eq (e : Point d) (M t : ℝ) (x : Point d) :
    oscillation e M (t,x) = exp ((M:ℂ)*plane e x) := by
  rw [oscillation,static,carrier,damping_eq,pow_zero,one_mul]
  simp [plane]

theorem oscillation_unit (e : Point d) (M t : ℝ) (x : Point d) :
    oscillation e M (t,x) * conj (oscillation e M (t,x)) = 1 := by
  rw [mul_conj,normSq_eq_norm_sq,oscillation_eq,norm_exp]
  simp [plane]

theorem oscillation_estimate (D : Domain d) (e : Point d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → Envelope D k (oscillation e M) (C*M^k) := by
  obtain ⟨C,hC,h⟩ := carrier_bound (p := plane e) D.compact_closure
    (Eventually.of_forall fun _ => (plane_smooth e).contDiffAt) k 0
  refine ⟨C,hC,fun M hM => ⟨(damping_smooth 0).comp
    (contDiff_const.mul ((plane_smooth e).comp contDiff_snd)),?_⟩⟩
  exact fun z hz => ((h.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds M hM z.1).2

theorem spatial_zero_closure {v : SpaceTime d → ℝ} {t : ℝ} (h : ContDiff ℝ ∞ v)
    (hz : ∀ y ∈ closure D.carrier, v (t,y) = 0) (hx : x ∈ closure D.carrier) (i : Fin d) :
    spatial i v (t,x) = 0 := by
  have hs : IsClosed {y | spatial i v (t,y) = 0} :=
    isClosed_eq (section_smooth (spatial_smooth h i) t).continuous continuous_const
  refine closure_minimal (s := D.carrier) ?_ hs hx
  intro y hy
  have he : sectionAt v t =ᶠ[𝓝 y] 0 :=
    (eventually_mem_set.mpr (D.isOpen.mem_nhds hy)).mono fun z hz' => hz z (subset_closure hz')
  change spatial i v (t,y) = 0
  rw [spatial_eq h,grad_component,he.fderiv_eq]
  simp

namespace Pair

variable (Y : Pair D e a k L M R B)

def correctionField (i : Fin d) (z : SpaceTime d) : ℂ :=
  (spatial i Y.u.h z : ℂ) + I * (spatial i Y.v.h z : ℂ)

def demod (i : Fin d) (z : SpaceTime d) : ℂ :=
  (M:ℂ)⁻¹ * Y.Q i z - conj (oscillation e M z) * Y.correctionField i z

theorem demod_zero (t : ℝ) (ht : ∀ y, a (t,y) = 0) (hx : x ∈ closure D.carrier)
    (i : Fin d) : Y.demod i (t,x) = 0 := by
  simp [demod,correctionField,(Y.correction i).zero t ht,
    spatial_zero_closure Y.u.smoothH (Y.u.zeroH t ht) hx,
    spatial_zero_closure Y.v.smoothH (Y.v.zeroH t ht) hx]

theorem demod_bound {C : ℝ} (hM : 1 ≤ M) (h : Envelope D k (oscillation e M) (C*M^k))
    (i : Fin d) :
    Envelope D k (Y.demod i) ((1+2^k*C*2)*B*M⁻¹) := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  have hu : Envelope D k (spatial i Y.u.h) (B*M⁻¹^(k+1)) :=
    ⟨spatial_smooth Y.u.smoothH i,fun z hz =>
      spatial_jet Y.u.smoothH (Y.u.boundH z hz) i⟩
  have hv : Envelope D k (spatial i Y.v.h) (B*M⁻¹^(k+1)) :=
    ⟨spatial_smooth Y.v.smoothH i,fun z hz =>
      spatial_jet Y.v.smoothH (Y.v.boundH z hz) i⟩
  have hq : Envelope D k (Y.Q i) B :=
    ⟨(Y.correction i).smooth,fun z _ => (Y.correction i).bound z⟩
  apply ((hq.scale (M:ℂ)⁻¹).sub (h.conj.mul (hu.complex.add hv.complex.imag))).mono
  rw [norm_inv,norm_real,Real.norm_of_nonneg hp.le,pow_succ,inv_pow]
  field_simp
  exact le_of_eq (by ring)

theorem gradient_complex (t : ℝ) (hx : x ∈ frontier D.carrier) (i : Fin d) :
    (gradient (sectionAt Y.u.p t) x i : ℂ) + I * (gradient (sectionAt Y.v.p t) x i : ℂ) =
    oscillation e M (t,x) * ((a (t,x):ℂ) * incident D e i x + Y.demod i (t,x)) := by
  have h (f : ℂ →L[ℝ] ℝ) : gradient (sectionAt (f ∘ Y.P) t) x i =
      f (part i (slice Y.P t) x) := grad_map (section_smooth Y.smooth t) i x f
  rw [Y.u.identity,Y.v.identity,h,h,reCLM_apply,imCLM_apply,ofReal_sub,ofReal_sub,
    demod,correctionField]
  have h₁ : oscillation e M (t,x) * (↑(a (t,x)) * incident D e i x
      + (M:ℂ)⁻¹ * Y.Q i (t,x)) = part i (slice Y.P t) x := by
    rw [oscillation_eq,Y.wall t x hx]
  rw [← add_sub_assoc,mul_sub (oscillation e M (t,x)),← mul_assoc (oscillation e M (t,x)) (conj _),
    oscillation_unit,one_mul,h₁]
  generalize part i (slice Y.P t) x = w
  linear_combination re_add_im w

end Pair

end NavierStokes.NormalWave
