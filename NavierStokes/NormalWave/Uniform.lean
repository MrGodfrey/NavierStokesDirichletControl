module

public import NavierStokes.NormalWave.Amplitude
public import NavierStokes.NormalWave.Series
public import NavierStokes.NormalWave.Spin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local symbol estimates uniform in the oscillation parameter

A bounded family acts on each time slice. Spatial differentiation costs
a finite number of amplitude derivatives, with no loss of frequency.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear

abbrev Family (d : ℕ) := ℝ → Operator d

variable {S : Set (Point d)} {A B : Family d}

def Controlled (S : Set (Point d)) (A : Family d) (k : ℕ) (F : ℝ → ℝ) :=
  ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ x in 𝓝ˢ S,
    ∀ (K : ℝ), 1 ≤ K → ∀ (t : ℝ) (f : Pulse d), ContDiff ℝ ∞ f →
      ContDiffAt ℝ ∞ (run (A K) f) (t,x) ∧
        ∀ R, JetBound n f (t,x) R → JetBound k (run (A K) f) (t,x) (C * F K * R)

def Uniform (S : Set (Point d)) (A : Family d) :=
  ∀ k, Controlled S A k (fun _ => 1)

variable {F : ℝ → ℝ} {k : ℕ}

theorem LocalOp.uniform {L : Operator d} (hL : LocalOp S L) (hc : IsCompact S) :
    Uniform S (fun _ => L) := by
  intro k
  obtain ⟨n,C,hC,h⟩ := hL.tame hc k
  refine ⟨n,C,hC,?_⟩
  filter_upwards [h] with x hx K hK
  simpa only [mul_one] using hx

theorem Controlled.add (hA : Controlled S A k F) (hB : Controlled S B k F) :
    Controlled S (fun K u x => A K u x + B K u x) k F := by
  obtain ⟨m,C,hC,hm⟩ := hA
  obtain ⟨n,D,hD,hn⟩ := hB
  refine ⟨max m n,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hm,hn] with x hu hv K hK t f hf
  obtain ⟨ha,h₁⟩ := hu K hK t f hf
  obtain ⟨hb,h₂⟩ := hv K hK t f hf
  refine ⟨ha.add hb,fun R hR => ?_⟩
  rw [add_mul,add_mul]
  exact (h₁ R (hR.lower (le_max_left ..))).add (h₂ R (hR.lower (le_max_right ..))) ha hb

theorem Controlled.scale (hA : Controlled S A k F) {c : ℝ → ℂ}
    (h : ∀ K, 1 ≤ K → ‖c K‖ ≤ 1) :
    Controlled S (fun K u x => c K * A K u x) k F := by
  obtain ⟨m,C,hC,hm⟩ := hA
  refine ⟨m,C,hC,?_⟩
  filter_upwards [hm] with x hu K hK t f hf
  obtain ⟨ha,h₁⟩ := hu K hK t f hf
  refine ⟨ha.const_smul (c K),fun R hR => ?_⟩
  exact (jet_scale ha (h₁ R hR) (c K)).mono
    (mul_le_of_le_one_left (h₁ R hR).nonneg (h K hK))

theorem Controlled.mul {v : ℝ → Scalar d} {G : ℝ → ℝ}
    (hA : Controlled S A k F)
    (hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝ˢ S, ∀ K : ℝ, 1 ≤ K → ∀ t : ℝ,
      ContDiffAt ℝ ∞ (static (v K)) (t,x) ∧ JetBound k (static (v K)) (t,x) (B * G K)) :
    Controlled S (fun K u x => v K x * A K u x) k (fun K => G K * F K) := by
  obtain ⟨m,C,hC,hm⟩ := hA
  obtain ⟨B,hB,hb⟩ := hv
  refine ⟨m,2^k*B*C,by positivity,?_⟩
  filter_upwards [hm,hb] with x hu h K hK t f hf
  obtain ⟨ha,h₁⟩ := hu K hK t f hf
  obtain ⟨hv,h₂⟩ := h K hK t
  refine ⟨hv.mul ha,fun R hR => ?_⟩
  exact (jet_mul hv ha h₂ (h₁ R hR)).mono (by ring_nf; exact le_rfl)

theorem Uniform.scale (hA : Uniform S A) {c : ℝ → ℂ}
    (h : ∀ K, 1 ≤ K → ‖c K‖ ≤ 1) : Uniform S (fun K u x => c K * A K u x) :=
  fun k => (hA k).scale h

theorem Uniform.add (hA : Uniform S A) (hB : Uniform S B) :
    Uniform S (fun K u x => A K u x + B K u x) := fun k => (hA k).add (hB k)

theorem Uniform.diff (hA : Uniform S A) (i : Fin d) :
    Uniform S (fun K u => part i (A K u)) := by
  intro k
  obtain ⟨m,C,hC,hm⟩ := hA (k+1)
  refine ⟨m,C,hC,?_⟩
  filter_upwards [hm,localize hm] with x hu hv K hK t f hf
  obtain ⟨ha,h₁⟩ := hu K hK t f hf
  have he := run_diff_local (A := A K) (f := f) i ((hv t).mono fun z hz => (hz K hK z.1 f hf).1)
  refine ⟨((ha.fderiv_right (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq he,
    fun R hR => ?_⟩
  exact (jet_part ha (v := (0,axis i)) (by simp [Prod.norm_def,axis]) (h₁ R hR)).congr he.symm

theorem Uniform.fixed (hA : Uniform S A) (hc : IsCompact S) {g : Scalar d} (hg : Smooth S g) :
    Uniform S (fun K u x => g x * A K u x) := by
  intro k
  have hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝ˢ S, ∀ K : ℝ, 1 ≤ K → ∀ t : ℝ,
      ContDiffAt ℝ ∞ (static g) (t,x) ∧ JetBound k (static g) (t,x) (B * 1) := by
    obtain ⟨B,hB,hb⟩ := jet_static hc hg k
    refine ⟨B,hB,?_⟩
    filter_upwards [hg,hb] with x hx hy K hK t
    exact ⟨hx.comp _ contDiffAt_snd,by rw [mul_one]; exact hy t⟩
  simpa only [mul_one] using (hA k).mul (v := fun _ => g) (G := fun _ => 1) hv

def expansion (a : ℕ → Operator d) (n : ℕ) : Family d :=
  fun K u => series K (fun j => a j u) n

theorem inv_bound (K : ℝ) (hK : 1 ≤ K) : ‖(K:ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hK)]
  exact inv_le_one_of_one_le₀ hK

theorem expansion_uniform (hc : IsCompact S) {a : ℕ → Operator d}
    (h : ∀ j, LocalOp S (a j)) (n : ℕ) : Uniform S (expansion a n) := by
  induction n with
  | zero =>
    unfold expansion
    simp_rw [series_zero]
    exact (h 0).uniform hc
  | succ n ih =>
    unfold expansion
    simp_rw [series_next]
    exact ih.add (((h _).uniform hc).scale (c := fun K => ((K : ℂ)⁻¹)^(n+1))
      fun K hK => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (inv_bound K hK))

end NavierStokes.NormalWave
