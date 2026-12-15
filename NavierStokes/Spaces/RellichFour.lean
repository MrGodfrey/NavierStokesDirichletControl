module

public import NavierStokes.Spaces.SobolevInequality
public import NavierStokes.Spaces.Rellich
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Compact L⁴ embedding of the physical velocity space

The interpolation estimate transfers finite L² nets on H¹-bounded
sets to L⁴ nets with the same centers.
-/

@[expose] public section

open Set MeasureTheory Metric Filter
open scoped Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)

instance one_le_four_ennreal : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

theorem VEmbed_memLp_four (u : D.VGraph) (h : d = 2 ∨ d = 3) :
    MemLp (D.VEmbed u) 4 D.bulk :=
  D.memLp_four_H10 h (D.VEmbed_mem u).2

def VFourLinear (h : d = 2 ∨ d = 3) :
    D.VGraph →ₗ[ℝ] Lp (Point d) 4 D.bulk where
  toFun u := (D.VEmbed_memLp_four u h).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (D.VEmbed_memLp_four (u + v) h).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans
      ((D.VEmbed_memLp_four u h).coeFn_toLp.symm.add (D.VEmbed_memLp_four v h).coeFn_toLp.symm)
  map_smul' c u := by
    apply Lp.ext
    refine (D.VEmbed_memLp_four (c • u) h).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans
      ((D.VEmbed_memLp_four u h).coeFn_toLp.symm.fun_comp (c • ·))

/-- The same velocity viewed in L⁴. -/
def VEmbedFour : D.VGraph →L[ℝ] Lp (Point d) 4 D.bulk :=
  (D.VFourLinear hd).mkContinuous D.sobolevFourConst fun u => by
    change ‖(D.VEmbed_memLp_four u hd).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    exact (D.sobolev_four_H10 hd (D.VEmbed_mem u).2 (D.VEmbed_hasGrad u)).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le D.Velocity u.val)
        D.sobolevFourConst_nonneg)

theorem VEmbedFour_ae (u : D.VGraph) :
    ⇑(D.VEmbedFour hd u) =ᵐ[D.bulk] ⇑(D.VEmbed u) :=
  (D.VEmbed_memLp_four u hd).coeFn_toLp

theorem VEmbedFour_injective : Function.Injective (D.VEmbedFour hd) := by
  intro u v h
  apply D.VEmbed_injective
  apply Lp.ext
  refine (D.VEmbedFour_ae hd u).symm.trans ?_
  rw [h]
  exact D.VEmbedFour_ae hd v

theorem VEmbedFour_norm (u : D.VGraph) :
    ‖D.VEmbedFour hd u‖ = lpNorm (D.VEmbed u) 4 D.bulk :=
  Lp.norm_toLp _ (D.VEmbed_memLp_four u hd)

theorem VEmbedFour_interpolation (u : D.VGraph) :
    ‖D.VEmbedFour hd u‖ ≤ interpolationConst d * ‖D.VEmbed u‖ ^ (1 - (d : ℝ) / 4) *
      ‖u.val.snd‖ ^ ((d : ℝ) / 4) := by
  rw [D.VEmbedFour_norm]
  exact D.interpolation_H10 hd (D.VEmbed_mem u).2 (D.VEmbed_hasGrad u)

theorem VEmbedFour_opNorm_le : ‖D.VEmbedFour hd‖ ≤ D.sobolevFourConst := by
  apply ContinuousLinearMap.opNorm_le_bound _ D.sobolevFourConst_nonneg
  intro u
  rw [D.VEmbedFour_norm]
  exact (D.sobolev_four_H10 hd (D.VEmbed_mem u).2 (D.VEmbed_hasGrad u)).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le D.Velocity u.val)
      D.sobolevFourConst_nonneg)

theorem VEmbedFour_dist_le {R : ℝ} {u v : D.VGraph}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    dist (D.VEmbedFour hd u) (D.VEmbedFour hd v) ≤
      interpolationConst d * (dist (D.VEmbed u) (D.VEmbed v)) ^ (1 - (d : ℝ) / 4) *
      (R + R) ^ ((d : ℝ) / 4) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  refine (D.VEmbedFour_interpolation hd (u - v)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (interpolationConst_nonneg d)
    (Real.rpow_nonneg (norm_nonneg _) _))
  apply Real.rpow_le_rpow (norm_nonneg _) _ (by positivity)
  exact (WithLp.norm_snd_le D.Velocity (u - v).val).trans
    ((norm_sub_le u v).trans (add_le_add hu hv))

theorem VEmbedFour_totallyBounded {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded (D.VEmbedFour hd '' closedBall 0 R) := by
  classical
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  let B := fun s : ℝ => interpolationConst d * s ^ (1 - (d : ℝ) / 4) *
      (R + R) ^ ((d : ℝ) / 4)
  have ha : 0 < 1 - (d : ℝ) / 4 := by rcases hd with rfl | rfl <;> norm_num
  have hc : Continuous B :=
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr ha.le))).mul
      continuous_const
  have h0 : B 0 = 0 := by simp [B, Real.zero_rpow ha.ne']
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto 0).eventually (gt_mem_nhds (h0.trans_lt hε)))
  obtain ⟨t, ht, hfin, hcover⟩ := finite_approx_of_totallyBounded
    (D.VEmbed_totallyBounded hR) δ hδ
  let g := Function.invFun D.VEmbed
  have hleft : Function.LeftInverse g D.VEmbed := Function.leftInverse_invFun D.VEmbed_injective
  refine ⟨(D.VEmbedFour hd ∘ g) '' t, hfin.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨p, hp, hnear'⟩ := Set.mem_iUnion₂.mp (hcover ⟨u, hu, rfl⟩)
  obtain ⟨v, hv, rfl⟩ := ht hp
  refine Set.mem_iUnion₂.mpr ⟨D.VEmbedFour hd (g (D.VEmbed v)), ⟨_, hp, rfl⟩, ?_⟩
  rw [hleft v]
  apply mem_ball.mpr
  refine (D.VEmbedFour_dist_le hd (mem_closedBall_zero_iff.mp hu)
    (mem_closedBall_zero_iff.mp hv)).trans_lt ?_
  exact hnear (by rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
                  exact mem_ball.mp hnear')

theorem VEmbedFour_compact :
    IsCompact (closure (D.VEmbedFour hd '' closedBall 0 1)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(D.VEmbedFour_totallyBounded hd zero_le_one).closure, isClosed_closure.isComplete⟩

theorem VEmbedFour_isCompactOperator : IsCompactOperator (D.VEmbedFour hd) :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall (D.VEmbedFour hd).toLinearMap
    zero_lt_one).mpr (D.VEmbedFour_compact hd)

end NavierStokes.Domain
