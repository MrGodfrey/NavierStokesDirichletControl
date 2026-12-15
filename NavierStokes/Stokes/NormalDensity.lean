module

public import NavierStokes.Stokes.NormalApprox
import Mathlib.Tactic.Positivity

/-! # Density of ambient smooth restrictions in Hᵏ, including at the wall -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {k : ℕ} {U : Set (Point d)}

theorem Cutoff.sobolev_density (χ : Cutoff d) (hU : D.Inward U) (hs : tsupport χ.val ⊆ U)
    (u : D.sobolev k) :
    ∃ (A : ℕ → D.sobolev k) (a : D.sobolev k), Tendsto A atTop (𝓝 a) ∧
      D.sobolevEmbed k a = χ.act D (D.sobolevEmbed k u) ∧
      ∀ n, ∃ g : Point d → ℝ, ContDiff ℝ ∞ g ∧ ⇑(D.sobolevEmbed k (A n)) =ᵐ[D.bulk] g := by
  let r := fun n : ℕ => (1 : ℝ) / (n + 1)
  choose K hδ hK using fun n : ℕ => hU (r n) (by unfold r; positivity)
  have ht (v : D.Bulk ℝ) : Tendsto (fun n => (K n).approx v) atTop (𝓝 v) :=
    Kernel.approx_tendsto tendsto_one_div_add_atTop_nhds_zero_nat hδ v
  obtain ⟨A,a,hA,ha,he⟩ := χ.approx_lift K hK ht hs _ (D.sobolev_reg k u)
  refine ⟨A,a,hA,ha,fun n => ?_⟩
  rw [he]
  let v := D.sobolevEmbed k u
  refine ⟨fun x => χ.val x • (K n).mollify (D.zeroExtend v) x,
    χ.smooth.smul ((K n).mollify_smooth _),(χ.act_ae _).trans ?_⟩
  filter_upwards [(K n).approx_ae v] with x hx
  exact congrArg (χ.val x • ·) hx

variable (D) [NeZero d] (k)

theorem sobolev_density (u : D.sobolev k) :
    ∃ A : ℕ → D.sobolev k, Tendsto A atTop (𝓝 u) ∧
      ∀ n, ∃ g : Point d → ℝ, ContDiff ℝ ∞ g ∧ ⇑(D.sobolevEmbed k (A n)) =ᵐ[D.bulk] g := by
  choose V ho hx hU using fun x : closure D.carrier => exists_inward x.property
  have hcov : closure D.carrier ⊆ ⋃ x, V x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  obtain ⟨s,f,W,_,hW,hf,hs⟩ := finite_smooth_partition V ho D.compact_closure hcov
  let χ := fun j => (⟨f j,(hf j).1,(hf j).2.1⟩ : Cutoff d)
  choose A a ht ha hA using fun j => (χ j).sobolev_density (hU j) (hf j).2.2.1 u
  have he : ∑ j ∈ s, a j = u := by
    apply D.sobolevEmbed_injective k
    rw [map_sum]
    simp_rw [ha]
    apply Lp.ext
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [(eventually_all_finset s).mpr (fun j _ =>
      (χ j).act_ae (D.sobolevEmbed k u)),ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
    rw [Finset.sum_apply,Finset.sum_congr rfl hx,← Finset.sum_smul]
    exact (congrArg (· • D.sobolevEmbed k u x) (hs x (hW (subset_closure hxD)))).trans
      (one_smul ℝ _)
  refine ⟨fun n => ∑ j ∈ s, A j n,?_,fun n => ?_⟩
  · exact he ▸ (tendsto_finsetSum s (fun j _ => ht j))
  choose g hg he' using fun j => hA j n
  refine ⟨fun x => ∑ j ∈ s, g j x,ContDiff.sum (fun j _ => hg j),?_⟩
  rw [map_sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [(eventually_all_finset s).mpr fun j _ => he' j] with x hx
  rw [Finset.sum_apply,Finset.sum_congr rfl hx]

theorem vectorSobolev_density (u : D.vectorSobolev k) :
    ∃ A : ℕ → D.vectorSobolev k, Tendsto A atTop (𝓝 u) ∧
      ∀ n i, ∃ g : Point d → ℝ, ContDiff ℝ ∞ g ∧
        ⇑(D.componentBulk i (D.vectorSobolevEmbed k (A n))) =ᵐ[D.bulk] g := by
  choose A ht hA using fun i => D.sobolev_density k (u i)
  refine ⟨fun n i => A i n,tendsto_pi_nhds.mpr ht,fun n i => ?_⟩
  rw [D.component_vectorSobolevEmbed]
  exact hA i n

end NavierStokes.Domain
