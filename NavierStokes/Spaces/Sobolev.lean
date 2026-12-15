module

public import NavierStokes.Spaces.Domain
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.NormNum

/-!
# Weak spatial derivatives on the open fluid domain

The state is an L² class on the domain. A gradient is a tuple of L²
classes indexed by the spatial derivative direction. It is characterized
by distributional differentiation on the open domain. In particular
these derivatives do not include a surface measure from extension by zero.
-/

@[expose] public section

open MeasureTheory
open scoped Distributions

namespace NavierStokes

noncomputable section

variable {d : ℕ}

namespace Domain

variable (D : Domain d) (E : Type*) [NormedAddCommGroup E]

/-- Scalar or vector fields with two-integrable norm. -/
abbrev Bulk := Lp E 2 D.bulk

/-- One L² field for each direction of weak differentiation. -/
abbrev Derivs := PiLp 2 (fun _ : Fin d => D.Bulk E)

/-- A field together with its d candidate weak derivatives. -/
abbrev Jet := WithLp 2 (D.Bulk E × D.Derivs E)

/-- The state of a velocity at one instant. -/
abbrev Velocity := D.Bulk (Point d)

/-- A time-indexed family with genuine endpoint values. -/
abbrev Path := ℝ → D.Velocity

variable {E}

/-- This step rules out the fallback zero in the definition of
`Distribution.ofFun` for non-locally integrable functions. -/
theorem locallyIntegrable (u : D.Bulk E) : LocallyIntegrableOn u D.region volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp u).locallyIntegrable (by norm_num))

variable [NormedSpace ℝ E]

/-- The distribution of the velocity or scalar field on the open domain. -/
def toDistribution : D.Bulk E →ₗ[ℝ] 𝓓'(D.region, E) where
  toFun u := Distribution.ofFun D.region u volume ⊤
  map_add' u v := by
    change Distribution.ofFun D.region (⇑(u + v)) volume ⊤ = _
    rw [Distribution.ofFun_congr_ae (Ω := D.region) (μ := volume) (Lp.coeFn_add u v)]
    exact Distribution.ofFun_add (D.locallyIntegrable u) (D.locallyIntegrable v)
  map_smul' c u := by
    change Distribution.ofFun D.region (⇑(c • u)) volume ⊤ = _
    rw [Distribution.ofFun_congr_ae (Ω := D.region) (μ := volume) (Lp.coeFn_smul c u)]
    exact Distribution.ofFun_smul c

theorem toDistribution_injective [CompleteSpace E] : Function.Injective (D.toDistribution (E := E)) := by
  intro u v huv
  exact Lp.ext (Distribution.ofFun_injective (D.locallyIntegrable u) (D.locallyIntegrable v) huv)

/-- The test identity includes the sign in the distributional derivative. -/
def HasGrad (u : D.Bulk E) (g : D.Derivs E) : Prop :=
  ∀ i, Distribution.lineDerivCLM (axis i) (D.toDistribution u) = D.toDistribution (g i)

/-- Ordinary Sobolev membership, without a condition on the trace. -/
def H1 (u : D.Bulk E) : Prop := ∃ g, D.HasGrad u g

/-- The strict H¹ estimate uses the inhomogeneous norm of the full jet. -/
def SmallH1 (u : D.Bulk E) (η : ℝ) : Prop :=
  ∃ g, D.HasGrad u g ∧ ‖WithLp.toLp 2 (u,g)‖ < η

theorem hasGrad_zero : D.HasGrad (0 : D.Bulk E) 0 := by
  intro i
  simp only [PiLp.zero_apply, map_zero]

variable {D} {u v : D.Bulk E} {g h : D.Derivs E}

theorem HasGrad.unique [CompleteSpace E] (hg : D.HasGrad u g) (hh : D.HasGrad u h) : g = h :=
  PiLp.ext fun i => D.toDistribution_injective ((hg i).symm.trans (hh i))

theorem HasGrad.add (hg : D.HasGrad u g) (hh : D.HasGrad v h) :
    D.HasGrad (u + v) (g + h) := by
  intro i
  simp only [PiLp.add_apply, map_add, hg i, hh i]

theorem HasGrad.sub (hg : D.HasGrad u g) (hh : D.HasGrad v h) :
    D.HasGrad (u - v) (g - h) := by
  intro i
  simp only [PiLp.sub_apply, map_sub, hg i, hh i]

theorem HasGrad.smul (hg : D.HasGrad u g) (c : ℝ) :
    D.HasGrad (c • u) (c • g) := by
  intro i
  simp only [PiLp.smul_apply, map_smul, hg i]

theorem SmallH1.norm_lt {η : ℝ} (hu : D.SmallH1 u η) : ‖u‖ < η := by
  obtain ⟨g, _, he⟩ := hu
  exact (WithLp.norm_fst_le (α := D.Bulk E) (WithLp.toLp 2 (u,g))).trans_lt he

theorem SmallH1.dist_lt {η : ℝ} (hu : D.SmallH1 (u - v) η) : dist u v < η := by
  rw [dist_eq_norm]
  exact hu.norm_lt

theorem smallH1_zero {η : ℝ} (hη : 0 < η) : D.SmallH1 (0 : D.Bulk E) η := by
  refine ⟨0, D.hasGrad_zero, ?_⟩
  change ‖(0 : D.Jet E)‖ < η
  rwa [norm_zero]

theorem smallH1_iff [CompleteSpace E] (hg : D.HasGrad u g) (η : ℝ) :
    D.SmallH1 u η ↔ ‖WithLp.toLp 2 (u,g)‖ < η := by
  refine ⟨?_, fun h => ⟨g, hg, h⟩⟩
  rintro ⟨h, hh, e⟩
  rwa [hg.unique hh]

/-- The gradient graph as a linear subspace of the L² product. -/
def gradientGraph (D : Domain d) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Submodule ℝ (D.Jet E) where
  carrier := {x | D.HasGrad x.fst x.snd}
  zero_mem' := D.hasGrad_zero
  add_mem' := fun {_ _} hx hy => HasGrad.add hx hy
  smul_mem' := fun c _ h => HasGrad.smul h c

end Domain
end
end NavierStokes
