module

public import NavierStokes.Spaces.LocalDensity
public import NavierStokes.Spaces.Partition

/-!
# Density of ambient smooth restrictions in H¹

The cutoff derivatives cancel since the cutoff functions add up to
one on a neighbourhood of the closed domain.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Cutoff.sum_deriv {ι : Type*} (χ : ι → Cutoff d) (s : Finset ι)
    {V : Set (Point d)} (hV : IsOpen V) (hs : ∀ y ∈ V, ∑ j ∈ s, (χ j).val y = 1)
    {x : Point d} (hx : x ∈ V) (i : Fin d) :
    ∑ j ∈ s, fderiv ℝ (χ j).val x (axis i) = 0 := by
  have he : (fun y => ∑ j ∈ s, (χ j).val y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    eventually_of_mem (hV.mem_nhds hx) hs
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (fun j _ => (χ j).smooth.differentiable (by simp) x),fderiv_fun_const] at h
  rw [← sum_apply,h]
  rfl

theorem Cutoff.sum_localJet {ι : Type*} (χ : ι → Cutoff d) (s : Finset ι)
    {V : Set (Point d)} (hV : IsOpen V) (hD : D.carrier ⊆ V)
    (hs : ∀ y ∈ V, ∑ j ∈ s, (χ j).val y = 1) (u : D.Bulk E) (g : D.Derivs E) :
    (∑ j ∈ s, (χ j).localJet u g) = WithLp.toLp 2 (u,g) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change WithLp.fstL 2 ℝ (D.Bulk E) (D.Derivs E) _ = u
    rw [map_sum]
    apply Lp.ext
    refine (Lp.coeFn_finsetSum s (fun j => (χ j).act D u)).trans ?_
    have ha : ∀ᵐ x ∂D.bulk, ∀ j ∈ s, (χ j).act D u x = (χ j).val x • u x :=
      (eventually_all_finset s).mpr fun j _ => (χ j).act_ae u
    filter_upwards [ha,ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
    rw [Finset.sum_apply,Finset.sum_congr rfl hx,← Finset.sum_smul,hs x (hD hxD),one_smul]
  · apply PiLp.ext
    intro i
    change (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => D.Bulk E) i)
      (WithLp.sndL 2 ℝ (D.Bulk E) (D.Derivs E) _) = g i
    rw [map_sum,map_sum]
    apply Lp.ext
    refine (Lp.coeFn_finsetSum s (fun j => ((χ j).localJet u g).snd i)).trans ?_
    have ha : ∀ᵐ x ∂D.bulk, ∀ j ∈ s, ((χ j).localJet u g).snd i x =
        (χ j).val x • g i x + fderiv ℝ (χ j).val x (axis i) • u x :=
      (eventually_all_finset s).mpr fun j _ => (χ j).localJet_ae u g i
    filter_upwards [ha,ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
    rw [Finset.sum_apply,Finset.sum_congr rfl hx,Finset.sum_add_distrib,← Finset.sum_smul,
      ← Finset.sum_smul,hs x (hD hxD),sum_deriv χ s hV hs (hD hxD) i,one_smul,zero_smul,add_zero]

theorem HasGrad.smooth_density [NeZero d] [CompleteSpace E] {u : D.Bulk E} {g : D.Derivs E}
    (hg : D.HasGrad u g) :
    WithLp.toLp 2 (u,g) ∈ closure (D.smoothJets E : Set (D.Jet E)) := by
  choose U ho hx hU using fun x : closure D.carrier => exists_inward x.property
  have hcov : closure D.carrier ⊆ ⋃ x, U x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  obtain ⟨s,f,V,hV,hKV,hf,hs⟩ := finite_smooth_partition U ho D.compact_closure hcov
  let χ := fun j => (⟨f j,(hf j).1,(hf j).2.1⟩ : Cutoff d)
  rw [← Cutoff.sum_localJet χ s hV (subset_closure.trans hKV) hs u g]
  exact (D.smoothJets E).topologicalClosure.sum_mem fun j _ =>
    (χ j).localJet_mem hg (hU j) (hf j).2.2.1

end NavierStokes.Domain
