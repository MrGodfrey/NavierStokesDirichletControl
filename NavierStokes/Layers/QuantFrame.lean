module

public import NavierStokes.Layers.QuantPull
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


theorem main_frame (b : Point d → Point d) (x : Point d) :
    T.mainWeight b x =
      ∑ i, b (T.base x) i • T.mainWeight (fun _ => axis i) x := by
  by_cases hx : x ∈ T.core
  · have ht := T.core_subset hx
    simp only [mainWeight,fun a => (T.extend_eq a ht).self_of_nhds,layer,sample,mainJet,zero_add,
      (T.base_eq hx).self_of_nhds,map_smul]
    conv_rhs => enter [2,i];rw [smul_comm]
    rw [← Finset.smul_sum]
    simp only [← map_smul,← map_sum,sum_axis]
  simp [mainWeight,fun a => T.extend_zero (T.mainJet_capped a) hx]

theorem tail_frame (b : Point d → Point d) (x : Point d) :
    T.tailWeight b x =
      D.surfaceDiv b (T.base x) • T.mainWeight T.director x +
        ∑ i, b (T.base x) i • T.tailWeight (fun _ => axis i) x := by
  by_cases hx : x ∈ T.core
  · have ht := T.core_subset hx
    have hn : T.director (T.foot x) = T.inward (T.foot x) :=
      (T.director_eq (T.core_wall (T.foot_mem ht))).self_of_nhds
    have h0 (i : Fin d) : D.surfaceDiv (fun _ => axis i) (T.foot x) = 0 := by
      simp [surfaceDiv]
    simp only [mainWeight,tailWeight,fun a => (T.extend_eq a ht).self_of_nhds,layer,sample,mainJet,
      tailJet,zero_add,(T.base_eq hx).self_of_nhds,hn,h0,mul_zero,zero_smul,zero_sub,map_sub,
      map_neg,map_smul,smul_neg,Finset.sum_neg_distrib]
    conv_rhs => arg 2;arg 1;enter [2,i];rw [smul_comm]
    rw [← Finset.smul_sum]
    simp only [← map_smul,← map_sum,sum_axis,mul_smul,sub_eq_add_neg]
    rw [smul_comm (T.cutoff _) (D.surfaceDiv b _)]
  simp [mainWeight,tailWeight,fun a => T.extend_zero (T.mainJet_capped a) hx,
    fun a => T.extend_zero (T.tailJet_capped a) hx]

theorem bend_frame (A : Flow d) (t : ℝ) (x : Point d) :
    T.bend A t x = fderiv ℝ (T.mainWeight (A t)) x ((2:ℝ) • T.director x) +
      Piola.div T.director x • T.mainWeight (A t) x := by
  rw [bend,curvature,map_smul]
  by_cases hx : x ∈ T.core
  · rw [Piola.div,Piola.div,(T.director_eq hx).self_of_nhds,(T.director_eq hx).fderiv_eq]
  have he := T.extend_vanish (T.mainJet_capped (A t)) hx
  simp [mainWeight,he.self_of_nhds,he.fderiv_eq]

theorem sum_jet {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → SpaceTime d → E} {z : SpaceTime d} {C : ι → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (f i)) (hb : ∀ i, JetBound k (f i) z (C i)) :
    JetBound k (fun w => ∑ i, f i w) z (∑ i, C i) := by
  intro j hj
  rw [iteratedFDeriv_fun_sum_apply (f := f) (fun i _ => (hs i).contDiffAt.of_le (by simp))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i j hj)

theorem surface_jet (D : Domain d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry →
      OnClosure D (k+1) A.uncurry B →
      OnClosure D k (fun z => D.surfaceDiv (A z.1) z.2) (C*B) := by
  choose K hK hk using fun i => fixed_bound D (D.wallAxis_smooth i) k
  let P (i : Fin d) := EuclideanSpace.proj (𝕜 := ℝ) i
  refine ⟨∑ i, ‖P i‖ * (2^k * K i),Finset.sum_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (hK i))),?_⟩
  intro A B ha hb z hz
  rw [Finset.sum_mul]
  let g := fun w : SpaceTime d => fderiv ℝ (A w.1) w.2
  have hs : ContDiff ℝ ∞ g := spatial_smooth ha
  have hw (i) : ContDiff ℝ ∞ (fun w : SpaceTime d => D.wallAxis i w.2) :=
    (D.wallAxis_smooth i).comp contDiff_snd
  apply sum_jet (f := fun i w => P i (g w (D.wallAxis i w.2)))
    (fun i => (P i).contDiff.comp (hs.clm_apply (hw i)))
  intro i
  have h := (space_jet ha z (hb z hz)).clm_apply (hk i z hz) hs.contDiffOn
    (hw i).contDiffOn isOpen_univ (mem_univ _)
  exact (h.map (hs.clm_apply (hw i)).contDiffAt (P i)).mono (le_of_eq (by ring))

end NavierStokes.Domain.TubeWidth
