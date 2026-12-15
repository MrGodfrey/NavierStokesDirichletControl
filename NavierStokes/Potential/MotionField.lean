module

public import NavierStokes.Potential.RungeField

/-! # Finite time-dependent combinations of potential fields -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B : Set (Point d)}
  {A C : Point d → Point d} {x : Point d}

theorem IsPotential.coord (hA : D.IsPotential B A) (hx : x ∈ D.carrier) (i : Fin d) :
    DifferentiableAt ℝ (fun y => A y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
    (((hA.smooth.mono subset_closure).contDiffAt (D.isOpen.mem_nhds hx)).differentiableAt (by simp))

theorem IsPotential.zero : D.IsPotential B 0 := by
  refine ⟨contDiffOn_const,?_,fun x _ => inner_zero_right _,
    ⟨fun _ => 0,contDiffOn_const,?_⟩⟩
  · intro x _
    simp
  · intro x _
    simp [gradientWithin]

theorem IsPotential.add (hA : D.IsPotential B A) (hC : D.IsPotential B C) :
    D.IsPotential B (A + C) := by
  refine ⟨hA.smooth.add hC.smooth,?_,?_,?_⟩
  · intro x hx
    change ∑ i, fderiv ℝ ((fun y => A y i) + (fun y => C y i)) x (axis i) = 0
    simp_rw [fun i => fderiv_add (hA.coord hx i) (hC.coord hx i),add_apply]
    rw [Finset.sum_add_distrib,hA.div x hx,hC.div x hx,zero_add]
  · intro x hx
    rw [Pi.add_apply,inner_add_right,hA.tangent x hx,hC.tangent x hx,zero_add]
  · obtain ⟨F,hF,he⟩ := hA.potential
    obtain ⟨G,hG,he'⟩ := hC.potential
    refine ⟨F+G,hF.add hG,?_⟩
    intro x hx
    rw [Pi.add_apply,he hx,he' hx,gradientWithin,gradientWithin,gradientWithin,
      fderivWithin_add (D.uniqueDiffOn_closure x hx.1) (hF.differentiableOn (by simp) x hx.1)
        (hG.differentiableOn (by simp) x hx.1),map_add]

theorem IsPotential.smul (hA : D.IsPotential B A) (c : ℝ) : D.IsPotential B (c • A) := by
  refine ⟨hA.smooth.const_smul c,?_,?_,?_⟩
  · intro x hx
    change ∑ i, fderiv ℝ (c • (fun y => A y i)) x (axis i) = 0
    simp_rw [fun i => fderiv_const_smul (hA.coord hx i) c,smul_apply]
    rw [← Finset.smul_sum,hA.div x hx,smul_zero]
  · intro x hx
    rw [Pi.smul_apply,real_inner_smul_right,hA.tangent x hx,mul_zero]
  · obtain ⟨F,hF,he⟩ := hA.potential
    refine ⟨c • F,hF.const_smul c,?_⟩
    intro x hx
    rw [Pi.smul_apply,he hx,gradientWithin,gradientWithin,
      fderivWithin_const_smul (D.uniqueDiffOn_closure x hx.1)
        (hF.differentiableOn (by simp) x hx.1) c,map_smul]

/-- Time-dependent fields built from finitely many stationary potential fields. -/
inductive Generated (D : Domain d) (B : Set (Point d)) :
    (ℝ → Point d → Point d) → Prop where
  | zero : Generated D B 0
  | pulse {f : ℝ → ℝ} {A : Point d → Point d} (hf : ContDiff ℝ ∞ f) (hA : D.IsPotential B A) :
      Generated D B (fun t => f t • A)
  | add {U V : ℝ → Point d → Point d} (hU : Generated D B U) (hV : Generated D B V) :
      Generated D B (U+V)

namespace Generated

variable {U : ℝ → Point d → Point d}

theorem sum {ι : Type*} (s : Finset ι) (A : ι → ℝ → Point d → Point d)
    (h : ∀ i, D.Generated B (A i)) : D.Generated B (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem spatial (h : D.Generated B U) (t : ℝ) : D.IsPotential B (U t) := by
  induction h with
  | zero => exact .zero
  | pulse _ hA => exact hA.smul _
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

theorem smooth (h : D.Generated B U) :
    ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ closure D.carrier) := by
  induction h with
  | zero => exact contDiffOn_const
  | pulse hf hA =>
    exact (hf.comp contDiff_fst).contDiffOn.smul
      (hA.smooth.comp contDiffOn_snd (fun _ hx => hx.2))
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

theorem changeTime (h : D.Generated B U) {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) : D.Generated B (fun t => α t • U (β t)) := by
  induction h with
  | zero => simp; exact .zero
  | pulse hf hA =>
    simp_rw [smul_smul]
    exact .pulse (hα.mul (hf.comp hβ)) hA
  | add _ _ ih₁ ih₂ =>
    simp_rw [Pi.add_apply,smul_add]
    exact ih₁.add ih₂

end Generated
end NavierStokes.Domain
