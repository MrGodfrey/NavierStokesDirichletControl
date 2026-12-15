module

public import NavierStokes.Layers.FourierRoot

/-! # Half-line integrals with absolute integrability tracked -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Complex
open scoped ContDiff Topology ComplexConjugate

namespace NavierStokes.Layers

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Integrates (f : ℝ → E) (a : E) : Prop where
  integrable : IntegrableOn f (Ioi 0)
  eq : (∫ s in Ioi 0, f s) = a

namespace Integrates

variable {f g : ℝ → E} {a b : E}

theorem congr (h : Integrates f a) (he : ∀ s, g s = f s) : Integrates g a :=
  (funext he : g = f).symm ▸ h

theorem add (h : Integrates f a) (k : Integrates g b) : Integrates (fun s => f s + g s) (a+b) :=
  ⟨h.integrable.add k.integrable,by rw [integral_add h.integrable k.integrable,h.eq,k.eq]⟩

theorem sub (h : Integrates f a) (k : Integrates g b) : Integrates (fun s => f s - g s) (a-b) :=
  ⟨h.integrable.sub k.integrable,by rw [integral_sub h.integrable k.integrable,h.eq,k.eq]⟩

theorem neg (h : Integrates f a) : Integrates (fun s => -f s) (-a) :=
  ⟨h.integrable.neg,by rw [integral_neg,h.eq]⟩

theorem rscale (h : Integrates f a) (c : ℝ) : Integrates (fun s => c • f s) (c • a) :=
  ⟨h.integrable.smul c,by rw [integral_smul,h.eq]⟩

theorem zero : Integrates (fun _ => (0:E)) 0 := ⟨integrable_zero _ _ _,integral_zero _ _⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {a : ι → E}
    (h : ∀ i ∈ s, Integrates (f i) (a i)) :
    Integrates (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, a i) := by
  have hi := fun i hi => (h i hi).integrable
  exact ⟨integrable_finsetSum _ hi,(integral_finsetSum _ hi).trans
    (Finset.sum_congr rfl fun i hi => (h i hi).eq)⟩

theorem real {f : ℝ → ℂ} {a : ℂ} (h : Integrates f a) :
    Integrates (fun s => (f s).re) a.re :=
  ⟨Complex.reCLM.integrable_comp h.integrable,by
    rw [← h.eq]
    exact Complex.reCLM.integral_comp_comm h.integrable⟩

theorem scale {K : Type} [RCLike K] {f : ℝ → K} {a : K} (h : Integrates f a) (c : K) :
    Integrates (fun s => c * f s) (c * a) :=
  ⟨h.integrable.const_mul c,by rw [integral_const_mul,h.eq]⟩

theorem atom1 {μ : ℂ} (hμ : 0 < μ.re) : Integrates (atom μ 1) (1/μ^2) :=
  ⟨atom_integrable hμ 1,by simpa using atom_integral hμ 1⟩

theorem atom2 {μ : ℂ} (hμ : 0 < μ.re) : Integrates (atom μ 2) (2/μ^3) :=
  ⟨atom_integrable hμ 2,by norm_num [atom_integral hμ 2,Nat.factorial]⟩

end Integrates
end NavierStokes.Layers
