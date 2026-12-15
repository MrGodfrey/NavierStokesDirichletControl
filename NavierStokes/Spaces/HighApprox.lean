module

public import NavierStokes.Spaces.HighBound
public import NavierStokes.Spaces.Partition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Positivity

/-!
# Simultaneous local uniform approximation of all weak derivatives

On a small patch one sequence of one-sided kernels works for all orders.
The grid estimate makes every order uniformly Cauchy up to the boundary.
-/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U V : Set (Point d)}
  {F : ℕ → List (Fin d) → Point d → ℝ}
  {G : ℕ → List (Fin d) → D.Bulk ℝ} {g : List (Fin d) → D.Bulk ℝ}

namespace HighGrid

theorem uniform_cauchy (hU : D.GridPatch U) (hF : ∀ n, D.SmoothTower U (F n))
    (hG : ∀ n l, ⇑(G n l) =ᵐ[D.bulk] F n l) (ht : Tendsto G atTop (𝓝 g))
    (χ : Cutoff d) (hs : tsupport χ.val ⊆ U) (hV : ∀ x ∈ V, χ.val x = 1)
    (l : List (Fin d)) :
    UniformCauchySeqOn (fun n => F n l) atTop (closure D.carrier ∩ V) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have h : Tendsto (fun p : ℕ × ℕ => control D d χ l (G p.1 - G p.2)) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    have H := ((control_continuous D d χ l).tendsto _).comp
      ((ht.comp tendsto_fst).sub (ht.comp tendsto_snd))
    rwa [sub_self,control_zero] at H
  obtain ⟨⟨p,q⟩,hp⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
  refine ⟨max p q,?_⟩
  intro m hm n hn x hx
  have H := bound hU ((hF m).sub (hF n))
    (g := G m - G n) (fun k => (Lp.coeFn_sub _ _).trans ((hG m k).sub (hG n k))) χ hs l x hx.1
  rw [hV x hx.2,one_smul] at H
  rw [dist_eq_norm]
  exact H.trans_lt (hp (m,n) ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩)

theorem uniform_rep (hU : D.GridPatch U) (hF : ∀ n, D.SmoothTower U (F n))
    (hG : ∀ n l, ⇑(G n l) =ᵐ[D.bulk] F n l) (ht : Tendsto G atTop (𝓝 g))
    (χ : Cutoff d) (hs : tsupport χ.val ⊆ U) (hV : ∀ x ∈ V, χ.val x = 1)
    (l : List (Fin d)) :
    ∃ f : Point d → ℝ, TendstoUniformlyOn (fun n => F n l) f atTop (closure D.carrier ∩ V) ∧
      (∀ᵐ x ∂D.bulk, x ∈ V → f x = g l x) ∧
      ∀ x ∈ closure D.carrier ∩ V, ‖f x‖ ≤ control D d χ l g := by
  have hc := uniform_cauchy hU hF hG ht χ hs hV l
  let f := fun x => limUnder atTop fun n => F n l x
  have hu : TendstoUniformlyOn (fun n => F n l) f atTop (closure D.carrier ∩ V) := by
    refine hc.tendstoUniformlyOn_of_tendsto fun x hx => ?_
    obtain ⟨y,hy⟩ := cauchy_iff_exists_le_nhds.mp (hc.cauchy_map hx)
    have ht' : Tendsto (fun n => F n l x) atTop (𝓝 y) := hy
    unfold f
    rwa [ht'.limUnder_eq]
  refine ⟨f,hu,?_,?_⟩
  · obtain ⟨s,hsm,ha⟩ := (tendstoInMeasure_of_tendsto_Lp
      (tendsto_pi_nhds.mp ht l)).exists_seq_tendsto_ae
    filter_upwards [ha,ae_all_iff.2 (fun n => hG n l),ae_restrict_mem D.isOpen.measurableSet]
      with x h1 h2 h3
    intro hx
    exact tendsto_nhds_unique ((hu.tendsto_at ⟨subset_closure h3,hx⟩).comp hsm.tendsto_atTop)
      (h1.congr (fun n => h2 (s n)))
  · intro x hx
    refine le_of_tendsto_of_tendsto (hu.tendsto_at hx).norm
      (((control_continuous D d χ l).tendsto _).comp ht) (Eventually.of_forall fun n => ?_)
    have h := bound hU (hF n) (hG n) χ hs l x hx.1
    rwa [hV x hx.2,one_smul] at h

end HighGrid

theorem high_local_approx [NeZero d]
    {x : Point d} (hx : x ∈ closure D.carrier) :
    ∃ (V : Set (Point d)) (χ : Cutoff d), IsOpen V ∧ x ∈ V ∧
      ∀ g : List (Fin d) → D.Bulk ℝ, D.GradTower g →
      ∃ (A : ℕ → List (Fin d) → Point d → ℝ)
      (f : List (Fin d) → Point d → ℝ),
      (∀ n, D.SmoothTower V (A n)) ∧
      ∀ l, TendstoUniformlyOn (fun n => A n l) (f l) atTop (closure D.carrier ∩ V) ∧
        (∀ᵐ y ∂D.bulk, y ∈ V → f l y = g l y) ∧
        ∀ y ∈ closure D.carrier ∩ V, ‖f l y‖ ≤ HighGrid.control D d χ l g := by
  obtain ⟨W,hW,hxW,hgW⟩ := gridPatch_exists hx
  obtain ⟨Z,hZ,hxZ,hiZ⟩ := exists_inward hx
  let U := W ∩ Z
  have hU : D.GridPatch U := by
    obtain ⟨R,hR⟩ := hgW
    exact ⟨R,fun y hy z hz => hR y ⟨hy.1,hy.2.1⟩ z hz.1⟩
  obtain ⟨φ,V,hφ,hc,hs,_,ho,hxV,hV⟩ := smooth_plateau (isCompact_singleton (x := x))
    (hW.inter hZ) (singleton_subset_iff.mpr ⟨hxW,hxZ⟩)
  let χ : Cutoff d := ⟨φ,hφ,hc⟩
  refine ⟨V,χ,ho,singleton_subset_iff.mp hxV,?_⟩
  intro g hg
  let r := fun n : ℕ => (1 : ℝ) / (n + 1)
  choose k hδ hk using fun n : ℕ => hiZ (r n) (by unfold r; positivity)
  let A := fun n l => (k n).mollify (D.zeroExtend (g l))
  let B := fun n l => (k n).approx (g l)
  have hA (n) : D.SmoothTower U (A n) :=
    ⟨fun l => (k n).mollify_smooth _, fun l y hy i => (k n).mollify_gradient (hg l)
      (hk n y ⟨hy.1,hy.2.2⟩) i⟩
  have ht : Tendsto B atTop (𝓝 g) :=
    tendsto_pi_nhds.mpr fun l =>
      Kernel.approx_tendsto tendsto_one_div_add_atTop_nhds_zero_nat hδ _
  choose f hf using HighGrid.uniform_rep hU hA (fun n l => (k n).approx_ae (g l)) ht χ hs hV
  refine ⟨A,f,?_,hf⟩
  intro n
  refine ⟨(hA n).smooth,fun l y hy => (hA n).grad l y ⟨hy.1,hs (subset_tsupport φ ?_)⟩⟩
  exact show φ y ≠ 0 by simp [hV y hy.2]

end NavierStokes.Domain
