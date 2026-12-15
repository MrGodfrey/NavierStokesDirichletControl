module

public import NavierStokes.Stress.WallSelection
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Forward invariance for rigid velocities without outward wall speed

For an orbit at time t choose a closest point of the closed domain. The
velocity there is realized by a right-hand curve staying in the closure.
Infinitesimal rigidity forces the squared separation of the two curves to
have derivative zero. This bounds the right slope of squared distance to
the closure, even when the closest point is not unique.
-/

@[expose] public section

namespace NavierStokes.Stress.External.Rigid

open Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {D : Domain 3} {x v : Point 3} {c : ℝ → Point 3}

theorem enters (hx : x ∈ frontier D.carrier) (hv : ⟪D.normal x,v⟫ < 0)
    (hc : c 0 = x) (hd : HasDerivAt c v 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c t ∈ D.carrier := by
  obtain ⟨U,ρ,ho,hu,hs,hi,hb⟩ := D.charts x hx
  obtain ⟨hz,_,hn⟩ := hb x ⟨hu,hx⟩
  rw [hn, real_inner_smul_left, inner_gradient_left] at hv
  have hneg := neg_of_mul_neg_right hv (inv_nonneg.mpr (norm_nonneg _))
  have hf : HasFDerivAt ρ (fderiv ℝ ρ x) (c 0) := by
    rw [hc]
    exact ((hs.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hh := (hf.comp_hasDerivAt 0 hd).tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
  have ht : Tendsto c (𝓝[>] (0:ℝ)) (𝓝 x) := by
    rw [← hc]
    exact hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht (ho.mem_nhds hu), hh, self_mem_nhdsWithin] with t hm he hp
  apply (hi _ hm).mpr
  simp only [Function.comp_apply, hc, hz, zero_add, sub_zero, smul_eq_mul] at he
  exact neg_of_mul_neg_right he (inv_nonneg.mpr (le_of_lt hp))

theorem local_path (hx : x ∈ closure D.carrier)
    (hv : x ∈ frontier D.carrier → ⟪D.normal x,v⟫ ≤ 0) :
    ∃ p : ℝ → Point 3, p 0 = x ∧ HasDerivAt p v 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), p t ∈ closure D.carrier := by
  let p : ℝ → Point 3 := fun t => x + t • v
  have hp : p 0 = x := by simp [p]
  have hd : HasDerivAt p v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  by_cases hi : x ∈ D.carrier
  · refine ⟨p,hp,hd,?_⟩
    have h : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ D.carrier :=
      hd.continuousAt.preimage_mem_nhds (D.isOpen.mem_nhds (hp.symm ▸ hi))
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h => subset_closure h
  have hw : x ∈ frontier D.carrier := ⟨hx, by rwa [D.isOpen.interior_eq]⟩
  rcases (hv hw).eq_or_lt with he | he
  · obtain ⟨q,hq,hq',hq''⟩ := wall_curve hw he
    exact ⟨q,hq,hq', (hq''.filter_mono nhdsWithin_le_nhds).mono fun _ hy => hy.1⟩
  · exact ⟨p,hp,hd,(enters hw he hp hd).mono fun _ hy => subset_closure hy⟩

theorem no_exit (K : Point 3 → Point 3)
    (rigid : ∀ x y, ⟪x-y, K x-K y⟫ = 0)
    (inward : ∀ x ∈ frontier D.carrier, ⟪D.normal x, K x⟫ ≤ 0)
    (hc : c 0 ∈ closure D.carrier) (hd : ∀ t, HasDerivAt c (K (c t)) t)
    {T : ℝ} (hT : 0 ≤ T) : c T ∈ closure D.carrier := by
  let S := closure D.carrier
  let f (t : ℝ) := infDist (c t) S ^ 2
  have hn : S.Nonempty := ⟨_,hc⟩
  have hcont : Continuous c := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hf : Continuous f := ((continuous_infDist_pt S).comp hcont).pow 2
  have hz : f 0 = 0 := by simp [f, infDist_zero_of_mem (show c 0 ∈ S from hc)]
  have hb (t : ℝ) (_ : t ∈ Ico 0 T) (r : ℝ) (hr : 0 < r) :
      ∃ᶠ z in 𝓝[>] t, slope f t z < r := by
    obtain ⟨x,hx,hmin⟩ := D.compact_closure.exists_infDist_eq_dist hn (c t)
    obtain ⟨p,hp,hp',hp''⟩ := local_path (v := K x) hx (inward x)
    let q (u : ℝ) := p (u-t)
    have hq : q t = x := by simp [q,hp]
    have hq' : HasDerivAt q (K x) t :=
      HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hp')
    have hqt : Tendsto (fun u => u - t) (𝓝[>] t) (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (continuousAt_id (x := t)).sub_const t |>.mono_left
          (nhdsWithin_le_nhds (s := Ioi t))
      · filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.mpr hu
    let g (u : ℝ) := ‖c u - q u‖ ^ 2
    have hgt : g t = f t := by simp only [g, f, hq, S, hmin, dist_eq_norm]
    have hg : HasDerivAt g 0 t := by
      have h := ((hd t).sub hq').norm_sq
      rw [Pi.sub_apply,hq,rigid,mul_zero] at h
      exact h
    have hlt := hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t) |>.eventually (gt_mem_nhds hr)
    apply Eventually.frequently
    filter_upwards [hqt.eventually hp'', hlt, self_mem_nhdsWithin] with u hu he hut
    have hle : f u ≤ g u := by
      rw [show g u = dist (c u) (q u) ^ 2 from by rw [dist_eq_norm]]
      exact pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hu) _
    refine lt_of_le_of_lt ?_ he
    rw [slope_def_field, slope_def_field, hgt]
    exact div_le_div_of_nonneg_right (sub_le_sub hle le_rfl) (sub_nonneg.mpr (le_of_lt hut))
  have h := image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ => 0)
    (B' := fun _ => 0) hf.continuousOn hz.le continuousOn_const
    (fun t _ => (hasDerivAt_const t _).hasDerivWithinAt) hb (right_mem_Icc.mpr hT)
  exact (isClosed_closure.mem_iff_infDist_zero hn).mpr
    (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

theorem tangent_at_return (K : Point 3 → Point 3)
    (rigid : ∀ x y, ⟪x-y, K x-K y⟫ = 0)
    (inward : ∀ x ∈ frontier D.carrier, ⟪D.normal x, K x⟫ ≤ 0)
    (hx : x ∈ frontier D.carrier) (hc : c 0 = x) (hd : ∀ t, HasDerivAt c (K (c t)) t)
    {T : ℝ} (hT : 0 < T) (hr : c T = x) : ⟪D.normal x,K x⟫ = 0 := by
  obtain ⟨U,ρ,ho,hu,hs,hi,hb⟩ := D.charts x hx
  obtain ⟨hz,_,hn⟩ := hb x ⟨hu,hx⟩
  have ht : Tendsto c (𝓝 T) (𝓝 x) := by simpa only [hr] using (hd T).continuousAt.tendsto
  have hx' : c 0 ∈ closure D.carrier := hc.symm ▸ hx.1
  have hm : IsLocalMax (ρ ∘ c) T := by
    filter_upwards [ht (ho.mem_nhds hu), lt_mem_nhds hT] with t hu' ht'
    rw [Function.comp_apply, Function.comp_apply, hr, hz]
    by_cases h : c t ∈ D.carrier
    · exact ((hi _ hu').mp h).le
    have hcl := no_exit K rigid inward hx' hd (le_of_lt ht')
    exact (hb _ ⟨hu', hcl, by rwa [D.isOpen.interior_eq]⟩).1.le
  have hf : HasFDerivAt ρ (fderiv ℝ ρ x) (c T) := by
    rw [hr]
    exact ((hs.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have h0 := hm.hasDerivAt_eq_zero (hf.comp_hasDerivAt T (hd T))
  rw [hr] at h0
  rw [hn, real_inner_smul_left, inner_gradient_left, h0, mul_zero]

theorem translation_zero (b : Point 3)
    (inward : ∀ x ∈ frontier D.carrier, ⟪D.normal x,b⟫ ≤ 0) : b = 0 := by
  obtain ⟨z,hz,hm⟩ := D.compact_closure.exists_isMaxOn D.connected.nonempty.closure
    (show ContinuousOn (fun y => ⟪b,y⟫) _ from
      continuousOn_const.inner (𝕜 := ℝ) continuousOn_id)
  let c (t : ℝ) := z + t • b
  have hd (t : ℝ) : HasDerivAt c b t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const b).const_add z
  have hmem := no_exit (fun _ => b) (by simp) inward
    (show c 0 ∈ closure D.carrier by simpa [c]) hd (show (0 : ℝ) ≤ 1 by norm_num)
  have hh : ⟪b,c 1⟫ ≤ ⟪b,z⟫ := hm hmem
  rw [show c 1 = z + b by simp [c], inner_add_right, real_inner_self_eq_norm_sq] at hh
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith only [hh] : ‖b‖^2 ≤ 0) (sq_nonneg _)))

end NavierStokes.Stress.External.Rigid
