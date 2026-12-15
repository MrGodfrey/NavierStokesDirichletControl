module

public import NavierStokes.Spaces.Inward
public import NavierStokes.Spaces.Partition
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth inward deformations

A finite partition on the wall averages fixed inward normals. Strict
differentiability of a defining function controls the displaced points,
uniformly near each wall point. Compactness of the closure then gives a
single range of positive parameters for the whole domain.
-/

@[expose] public section

open Set Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

structure InwardFlow (D : Domain d) where
  W : Point d → Point d
  smooth : ContDiff ℝ ∞ W
  compact : HasCompactSupport W
  strict : ∀ x ∈ frontier D.carrier, ⟪W x, D.normal x⟫ < 0

private theorem normal_neighborhood (D : Domain d) (a : frontier D.carrier) :
    ∃ U : Set (Point d), IsOpen U ∧ a.val ∈ U ∧
      ∀ x ∈ U ∩ frontier D.carrier, 1/2 < ⟪D.normal a.val,D.normal x⟫ := by
  have hc : ContinuousOn (fun x => ⟪D.normal a.val, D.normal x⟫) (frontier D.carrier) :=
    continuousOn_const.inner (𝕜 := ℝ) D.normal_continuousOn
  have h : 1/2 < ⟪D.normal a.val,D.normal a.val⟫ := by
    rw [real_inner_self_eq_norm_sq, D.normal_unit a.property]
    norm_num
  obtain ⟨V,hv,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hc _ a.property).eventually (lt_mem_nhds h))
  obtain ⟨U,hu,ho,ha⟩ := mem_nhds_iff.mp hv
  exact ⟨U,ho,ha,fun y hy => hs ⟨hu hy.1,hy.2⟩⟩

private theorem compact_sum {ι : Type*} (s : Finset ι) (f : ι → Point d → Point d)
    (h : ∀ i, HasCompactSupport (f i)) : HasCompactSupport fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem inwardFlow_exists (D : Domain d) : Nonempty D.InwardFlow := by
  choose U ho ha h using normal_neighborhood D
  obtain ⟨s,χ,V,_,hv,hχ,h1⟩ := finite_smooth_partition U ho D.compact_boundary
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ha _⟩)
  let f (a : frontier D.carrier) (x : Point d) := χ a x • (-D.normal a.val)
  refine ⟨⟨fun x => ∑ a ∈ s, f a x, ContDiff.sum (f := f) (fun a _ =>
    (hχ a).1.smul contDiff_const), compact_sum s f (fun a => (hχ a).2.1.smul_right), ?_⟩⟩
  intro x hx
  rw [sum_inner]
  have he : ∑ a ∈ s, ⟪f a x,D.normal x⟫ ≤ ∑ a ∈ s, χ a x * (-(1/2 : ℝ)) := by
    refine Finset.sum_le_sum fun a _ => ?_
    unfold f
    rw [real_inner_smul_left, inner_neg_left]
    by_cases hm : χ a x = 0
    · simp [hm]
    have hu := (hχ a).2.2.1 (subset_tsupport _ hm)
    exact mul_le_mul_of_nonneg_left (neg_le_neg (h a x ⟨hu,hx⟩).le) ((hχ a).2.2.2 x).1
  rw [← Finset.sum_mul, h1 x (hv hx), one_mul] at he
  exact he.trans_lt (by norm_num)

namespace InwardFlow

variable (F : D.InwardFlow)

def phi (δ : ℝ) (x : Point d) := x + δ • F.W x

theorem phi_smooth (δ : ℝ) : ContDiff ℝ ∞ (F.phi δ) :=
  contDiff_id.add ((contDiff_const (c := δ)).smul F.smooth)

theorem phi_continuous : Continuous (fun p : ℝ × Point d => F.phi p.1 p.2) :=
  continuous_snd.add (continuous_fst.smul (F.smooth.continuous.comp continuous_snd))

@[simp] theorem phi_zero (x : Point d) : F.phi 0 x = x := by simp [phi]

theorem phi_fderiv (δ : ℝ) (x : Point d) :
    fderiv ℝ (F.phi δ) x = ContinuousLinearMap.id ℝ _ + δ • fderiv ℝ F.W x := by
  change fderiv ℝ (id + δ • F.W) x = _
  have h := F.smooth.differentiable (by simp) x
  rw [fderiv_add differentiableAt_id (h.const_smul δ), fderiv_id, fderiv_const_smul h]

theorem deriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ δ x,
    ‖fderiv ℝ (F.phi δ) x - ContinuousLinearMap.id ℝ _‖ ≤ |δ| * C := by
  obtain ⟨C,hC⟩ := (F.compact.fderiv ℝ).exists_bound_of_continuous
    (F.smooth.continuous_fderiv (by simp))
  refine ⟨max 1 C, lt_max_of_lt_left one_pos, fun δ x => ?_⟩
  rw [F.phi_fderiv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_right _ _)) (abs_nonneg _)

theorem displacement_bound : ∃ C : ℝ, 0 < C ∧ ∀ δ x, dist (F.phi δ x) x ≤ |δ| * C := by
  obtain ⟨C,hC⟩ := F.compact.exists_bound_of_continuous F.smooth.continuous
  refine ⟨max 1 C, lt_max_of_lt_left one_pos, fun δ x => ?_⟩
  rw [dist_eq_norm, phi, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_right _ _)) (abs_nonneg _)

theorem eventually_dist : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x y,
    dist x y ≤ 2 * dist (F.phi δ x) (F.phi δ y) := by
  obtain ⟨C,hC,h⟩ := F.deriv_bound
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos (show (0 : ℝ) < 1/2 by norm_num) hC))] with δ hδ hd
  have hb : ∀ x, ‖fderiv ℝ (F.phi δ - id) x‖ ≤ 1/2 := by
    intro x
    rw [fderiv_sub ((F.phi_smooth δ).differentiable (by simp) x) differentiableAt_id,
      fderiv_id]
    apply (h δ x).trans
    rw [abs_of_pos (show 0 < δ from hδ)]
    exact ((lt_div_iff₀ hC).mp hd).le
  intro x y
  have hs := ((F.phi_smooth δ).differentiable (by simp)).sub differentiable_id
  have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun a _ => hs a) (fun a _ => hb a) (mem_univ y) (mem_univ x)
  simp only [Pi.sub_apply, id_eq] at he
  rw [sub_sub_sub_comm] at he
  have ht := norm_sub_norm_le (x-y) (F.phi δ x - F.phi δ y)
  rw [norm_sub_rev (x-y)] at ht
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [he,ht]

private theorem local_inward (x : Point d) (hx : x ∈ closure D.carrier) :
    ∀ᶠ p : ℝ × Point d in 𝓝 (0, x), p.2 ∈ closure D.carrier → 0 < p.1 →
      F.phi p.1 p.2 ∈ D.carrier := by
  have hφ : Tendsto (fun p : ℝ × Point d => F.phi p.1 p.2) (𝓝 (0,x)) (𝓝 x) := by
    simpa only [phi_zero] using F.phi_continuous.continuousAt (x := (0,x)) |>.tendsto
  by_cases hi : x ∈ D.carrier
  · filter_upwards [hφ (D.isOpen.mem_nhds hi)] with p hp using fun _ _ => hp
  have hw : x ∈ frontier D.carrier := ⟨hx, by rwa [D.isOpen.interior_eq]⟩
  obtain ⟨U,ρ,ho,hu,hs,hD,hb⟩ := D.charts x hw
  obtain ⟨_,hg,hn⟩ := hb x ⟨hu,hw⟩
  have hneg : fderiv ℝ ρ x (F.W x) < 0 := by
    have h := F.strict x hw
    rw [hn,real_inner_comm,real_inner_smul_left,inner_gradient_left] at h
    exact neg_of_mul_neg_right h (inv_nonneg.mpr (norm_nonneg _))
  let ε := -fderiv ℝ ρ x (F.W x) / (‖F.W x‖ + 1)
  have he : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
  have hε : ε * ‖F.W x‖ + fderiv ℝ ρ x (F.W x) < 0 := by
    have heq : ε * (‖F.W x‖ + 1) = -fderiv ℝ ρ x (F.W x) :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [he,heq]
  have hc : Continuous (fun y => ε * ‖F.W y‖ + fderiv ℝ ρ x (F.W y)) :=
    (continuous_const.mul F.smooth.continuous.norm).add
      ((fderiv ℝ ρ x).continuous.comp F.smooth.continuous)
  have hf := (hs.contDiffAt (ho.mem_nhds hu)).hasStrictFDerivAt_fderiv (by simp)
  have h2 : Tendsto Prod.snd (𝓝 ((0 : ℝ),x)) (𝓝 x) := continuous_snd.continuousAt
  have hp := (hφ.prodMk_nhds h2).eventually (hf.isLittleO.bound he)
  filter_upwards [hp, hφ (ho.mem_nhds hu), h2 (ho.mem_nhds hu),
    h2.eventually (hc.continuousAt.eventually (gt_mem_nhds hε))]
      with p hp hφu hyu hstrict
  intro hy ht
  have hle : ρ p.2 ≤ 0 := by
    by_cases hm : p.2 ∈ D.carrier
    · exact ((hD _ hyu).mp hm).le
    · exact (hb _ ⟨hyu,hy,by rwa [D.isOpen.interior_eq]⟩).1.le
  apply (hD _ hφu).mpr
  change ‖ρ (F.phi p.1 p.2) - ρ p.2 - fderiv ℝ ρ x (F.phi p.1 p.2 - p.2)‖ ≤
    ε * ‖F.phi p.1 p.2 - p.2‖ at hp
  have hsub : F.phi p.1 p.2 - p.2 = p.1 • F.W p.2 := add_sub_cancel_left _ _
  rw [hsub, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_eq_abs] at hp
  change ε * ‖F.W p.2‖ + fderiv ℝ ρ x (F.W p.2) < 0 at hstrict
  linarith only [(abs_le.mp hp).2, hle, mul_neg_of_pos_of_neg ht hstrict]

theorem eventually_mapsTo : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    MapsTo (F.phi δ) (closure D.carrier) D.carrier := by
  have hu := D.compact_closure.eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun δ y => y ∈ closure D.carrier → 0 < δ → F.phi δ y ∈ D.carrier)
    F.local_inward
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hδ hd
  exact fun x hx => hδ x hx hx hd

theorem eventually_antilipschitz : ∀ᶠ δ in 𝓝[>] (0:ℝ), AntilipschitzWith 2 (F.phi δ) := by
  filter_upwards [F.eventually_dist] with δ h
  exact AntilipschitzWith.of_le_mul_dist (fun x y => by simpa using h x y)

/-- The entire displaced support allows a common positive mollification radius. -/
theorem eventually_thickening : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ ε : ℝ, 0 < ε ∧
    Metric.cthickening ε (F.phi δ '' closure D.carrier) ⊆ D.carrier := by
  filter_upwards [F.eventually_mapsTo] with δ h
  exact (D.compact_closure.image (F.phi_smooth δ).continuous).exists_cthickening_subset_open
    D.isOpen h.image_subset

end InwardFlow
end NavierStokes.Domain
