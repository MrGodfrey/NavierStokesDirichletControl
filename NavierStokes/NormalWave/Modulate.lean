module

public import NavierStokes.NormalWave.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bounds for a carrier times its slowly varying amplitude

Each space-time derivative costs at most one power of the frequency.
The powers from the signed distance are recovered exactly.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Complex

variable {D : Domain d} {T : D.TubeWidth} {S : Set (Point d)} {e : Point d} {n : ℕ}
    {p : Scalar d} {A : Family d} {k : ℕ} {F : ℝ → ℝ}

def carrier (m : ℕ) (p : Scalar d) (K : ℝ) (x : Point d) :=
  damping m ((K : ℂ)*p x)

theorem carrier_bound (hc : IsCompact S) (hp : Smooth S p) (k m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝ˢ S, ∀ K : ℝ, 1 ≤ K → ∀ t : ℝ,
      ContDiffAt ℝ ∞ (static (carrier m p K)) (t,x) ∧
        JetBound k (static (carrier m p K)) (t,x) (B * K^k) := by
  obtain ⟨C,_,hc'⟩ := jet_static hc hp k
  obtain ⟨B,hB,hb⟩ := damping_bound k m
  refine ⟨(k.factorial : ℝ) * B * (max C 1)^k,by positivity,?_⟩
  filter_upwards [hp,hc'] with x hx hy K hK t
  have hz : ContDiffAt ℝ ∞ (static p) (t,x) := hx.comp _ contDiffAt_snd
  have hh := jet_scale hz ((hy t).mono (le_max_left C 1)) (K:ℂ)
  have hh' := hz.const_smul (K:ℂ)
  rw [norm_real,Real.norm_of_nonneg (zero_le_one.trans hK)] at hh
  have h := jet_comp hh' (damping_smooth m) (one_le_mul_of_one_le_of_one_le
    hK (le_max_right ..)) hh (hb _)
  rw [mul_pow] at h
  exact ⟨(damping_smooth m).contDiffAt.comp _ hh',h.mono (by ring_nf; exact le_rfl)⟩

def modulate (p : Scalar d) (m : ℕ) (A : Family d) : Family d :=
  fun K u x => carrier m p K x * A K u x

theorem Uniform.modulated (hA : Uniform S A) (hc : IsCompact S) (hp : Smooth S p) (m k : ℕ) :
    Controlled S (modulate p m A) k (fun K => K^k) := by
  unfold modulate
  simpa only [mul_one] using (hA k).mul (v := carrier m p)
    (G := fun K => K^k) (carrier_bound hc hp k m)

def lower (m : ℕ) (A : Family d) : Family d :=
  fun K u x => ((K:ℂ)⁻¹)^m * A K u x

theorem Controlled.lowered (hA : Controlled S A k F) (m : ℕ) :
    Controlled S (lower m A) k (fun K => K⁻¹^m * F K) := by
  obtain ⟨n,C,hC,ha⟩ := hA
  refine ⟨n,C,hC,?_⟩
  filter_upwards [ha] with x hu K hK t f hf
  obtain ⟨hs,hh⟩ := hu K hK t f hf
  refine ⟨hs.const_smul ((K:ℂ)⁻¹^m),fun R hR => ?_⟩
  have h := jet_scale hs (hh R hR) ((K:ℂ)⁻¹^m)
  rw [norm_pow,norm_inv,norm_real,Real.norm_of_nonneg (zero_le_one.trans hK)] at h
  exact h.mono (by ring_nf; exact le_rfl)

namespace Phase

variable (P : Phase T e S n)

def factor (m : ℕ) (x : Point d) : ℂ := (((P.slopeFn x).re : ℂ)⁻¹)^m

theorem factor_smooth (m : ℕ) : Smooth S (P.factor m) := by
  filter_upwards [P.amplitude,P.decay] with x hx hd
  have hn : (P.slopeFn x).re ≠ 0 := ne_of_lt (hd.trans (by norm_num))
  exact ((ofRealCLM.contDiff.contDiffAt.comp x
    (reCLM.contDiff.contDiffAt.comp x hx)).inv (ofReal_ne_zero.mpr hn)).pow _

theorem carrier_eq (m : ℕ) {x : Point d} (h : (P.slopeFn x).re ≠ 0)
    {K : ℝ} (hk : ((K : ℂ)*P.val x).re ≤ 1) :
    carrier m P.val K x * P.factor m x =
      (K:ℂ)^m * depth T x ^ m * exp ((K : ℂ)*P.val x) := by
  rw [carrier,damping_eq m hk,factor]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,P.real_part,ofReal_mul,depth,ofRealCLM_apply,mul_pow]
  have hh := pow_ne_zero m (ofReal_ne_zero.mpr h)
  rw [inv_pow]
  field_simp

end Phase

end NavierStokes.NormalWave
