module

public import NavierStokes.Stress.WallMollify
import Mathlib.Tactic.Ring

/-! # Local boundary pairing for a directional Neumann annihilator -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} [NeZero d] (D : Domain d)
  {U : Set (Point d)} {f g : Point d → ℝ}

theorem local_second_green (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hn : ∀ x ∈ frontier D.carrier, fderiv ℝ f x (D.normal x) = 0)
    (hs : tsupport f ⊆ U) (hΔ : ∀ x ∈ D.carrier ∩ U, Potential.lap g x = 0) :
    (∫ x, f x * fderiv ℝ g x (D.normal x) ∂D.surface) =
      -(Area.surfaceScale d : ℝ) * ⟪D.ambient g,D.ambient (Potential.lap f)⟫ := by
  have hi (i : Fin d) :
      Integrable (fun x => dir (axis i) g x * f x * ⟪D.normal x,axis i⟫) D.surface :=
    (Gauss.normal_weight D ((dir_smooth _ hg).mul hf) i).integrable (by norm_num)
  have hj (i : Fin d) :
      Integrable (fun x => dir (axis i) (dir (axis i) g) x * f x) D.bulk :=
    (D.continuous_mem_bulk (dir_smooth _ (dir_smooth _ hg)).continuous).integrable_mul
      (D.continuous_mem_bulk hf.continuous)
  have he (x) : f x * fderiv ℝ g x (D.normal x) =
      ∑ i, dir (axis i) g x * f x * ⟪D.normal x,axis i⟫ := by
    conv_lhs => rw [← sum_axis (D.normal x),map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,dir,Potential.inner_axis]
    ring
  have hz : (∑ i, ∫ x, dir (axis i) (dir (axis i) g) x * f x ∂D.bulk) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => hj i)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [← Finset.sum_mul]
    change Potential.lap g x * f x = 0
    by_cases hu : x ∈ U
    · rw [hΔ x ⟨hx,hu⟩,zero_mul]
    rw [image_eq_zero_of_notMem_tsupport (f := f) (fun h => hu (hs h)),mul_zero]
  have ht : (∑ i, ∫ x, dir (axis i) g x * dir (axis i) f x ∂D.bulk) =
      -⟪D.ambient g,D.ambient (Potential.lap f)⟫ := by
    simp_rw [mul_comm (dir _ g _) (dir _ f _)]
    rw [D.wall_green_smooth hf hg hn,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [D.ambient_ae hg,D.ambient_ae (lap_smooth hf)] with x hx hy
    simp [hx,hy]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [D.wall_green_axis hg hf,← Finset.mul_sum,Finset.sum_add_distrib,hz,ht]
  ring

def wallRange (Q : Set (Point d)) (v : Point d) : Submodule ℝ D.WaveTraceSpace where
  carrier := {u | ∃ H : 𝓓(D.region, ℝ), tsupport H ⊆ Q ∧
    D.neumannWall (D.testScalar (D.waveSource v H)) = u}
  zero_mem' := ⟨0,by simp,by
    rw [map_zero,show D.testScalar 0 = 0 from Lp.ext ((D.testScalar_ae _).trans
      (Lp.coeFn_zero _ _ _).symm),map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨H,hH,rfl⟩ ⟨G,hG,rfl⟩
    exact ⟨H+G,(tsupport_add H G).trans (union_subset hH hG),
      by rw [map_add,D.testScalar_add,map_add]⟩
  smul_mem' := by
    rintro a _ ⟨H,hH,rfl⟩
    exact ⟨a • H,(tsupport_smul_subset_right (fun _ => a) H).trans hH,
      by rw [map_smul,D.testScalar_smul,map_smul]⟩

variable {D} {Q : Set (Point d)} {v : Point d}

theorem wallDual_directional (hQ : D.IsInteriorControl Q)
    (L : StrongDual ℝ D.WaveTraceSpace) (hL : ∀ u ∈ D.wallRange Q v, L u = 0)
    (φ : 𝓓(D.region, ℝ)) : D.toDistribution (D.wallDual L) (partialTest v φ) = 0 := by
  apply directional_continuation (U := D.region) D.connected _ (D.wallDual_harmonic L)
    hQ.2.1 hQ.1 hQ.2.2 v _ φ
  intro H hH
  have he := hL _ ⟨H,hH,rfl⟩
  rw [← D.wallDual_test] at he
  change D.toDistribution (D.wallDual L) (-(partialTest v H)) = 0 at he
  rwa [map_neg,neg_eq_zero] at he

theorem wallRange_closure (hQ : D.IsInteriorControl Q) (hi : D.Inward U)
    (hf : ContDiff ℝ ∞ f) (hn : ∀ x ∈ frontier D.carrier, fderiv ℝ f x (D.normal x) = 0)
    (hs : tsupport f ⊆ U)
    (ht : ∀ g : Point d → ℝ, ContDiff ℝ ∞ g →
      (∀ x ∈ D.carrier ∩ U, Potential.lap g x = 0 ∧ dir v g x = 0) →
      (∫ x, f x * fderiv ℝ g x (D.normal x) ∂D.surface) = 0) :
    D.neumannWall (D.ambient (Potential.lap f)) ∈ (D.wallRange Q v).topologicalClosure := by
  let S := D.wallRange Q v
  by_contra hh
  obtain ⟨L,r,hl,hr⟩ := geometric_hahn_banach_point_closed S.convex.closure isClosed_closure hh
  have hz (z : D.WaveTraceSpace) (hx : z ∈ S) : L z = 0 := by
    by_contra he
    have he' := hr ((r / L z) • z) (subset_closure (S.smul_mem _ hx))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ he] at he'
    exact lt_irrefl _ he'
  obtain ⟨g,hg,hc,hg'⟩ := hi.harmonic_approx (D.wallDual_harmonic L) (wallDual_directional hQ L hz)
  have he (n : ℕ) : ⟪D.ambient (g n),D.ambient (Potential.lap f)⟫ = 0 := by
    have h := ht (g n) (hg n) (hg' n)
    rw [D.local_second_green hf (hg n) hn hs (fun x hx => (hg' n x hx).1)] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr
      (NNReal.coe_pos.mpr (Area.surfaceScale_pos d)).ne')
  have he' : ⟪D.wallDual L,D.ambient (Potential.lap f)⟫ = 0 :=
    tendsto_nhds_unique (hc.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr (fun n => (he n).symm))
  rw [D.wallDual_apply] at he'
  rw [he'] at hl
  exact lt_irrefl _ (hl.trans (by simpa using hr 0 (subset_closure S.zero_mem)))

end NavierStokes.Domain
