module

public import NavierStokes.Layers.CollarDerivative
import Mathlib.Topology.Connected.Clopen

/-! # Which side of the wall a signed normal coordinate lies on -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {y : Point d}

theorem tubePoint_deriv (r : ℝ) (y : Point d) :
    HasDerivAt (fun s => D.tubePoint s y) (-D.normalExtension y) r := by
  simpa [tubePoint] using ((hasDerivAt_id' r).smul_const (D.normalExtension y)).const_sub y

theorem tubePoint_side_near (hy : y ∈ frontier D.carrier) :
    ∀ᶠ r in 𝓝 (0 : ℝ), D.tubePoint r y ∈ D.carrier ↔ 0 < r := by
  obtain ⟨C⟩ := flatChart_exists hy
  let F (r : ℝ) := D.tubePoint r y
  let a := innerSL ℝ (D.normal y)
  have hF : HasDerivAt F (-D.normal y) 0 := by
    rw [← D.normalExtension_eq hy]
    exact D.tubePoint_deriv _ _
  have hd : HasFDerivAt C.e (ContinuousLinearMap.id ℝ _) (F 0) := by
    rw [show F 0 = y from D.tubePoint_zero y]
    exact C.derivative
  have h : HasDerivAt (a ∘ C.e ∘ F) (-1) 0 := by
    have he : a ((ContinuousLinearMap.id ℝ (Point d)) (-D.normal y)) = -1 := by
      simp [a,D.normal_unit hy]
    exact he ▸ (a.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hF))
  have h0 : (a ∘ C.e ∘ F) 0 = 0 := by simp [F,C.origin]
  have hx := h.tendsto_slope_zero.eventually (gt_mem_nhds (neg_lt_zero.mpr one_pos))
  rw [eventually_nhdsWithin_iff] at hx
  have hc : F 0 ∈ C.e.source := by simpa [F] using C.center
  filter_upwards [hx,hF.continuousAt.eventually (C.e.open_source.eventually_mem hc)] with r hr hs
  by_cases hz : r = 0
  · subst r
    rw [D.isOpen.frontier_eq] at hy
    simp [hy.2]
  specialize hr hz
  change r⁻¹ • ((a ∘ C.e ∘ F) (0+r) - (a ∘ C.e ∘ F) 0) < (0:ℝ) at hr
  rw [h0,zero_add,sub_zero,smul_eq_mul] at hr
  rw [C.inside _ hs]
  change (a ∘ C.e ∘ F) r < (0:ℝ) ↔ 0 < r
  rcases mul_neg_iff.mp hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact iff_of_true h₂ (inv_pos.mp h₁)
  · exact iff_of_false (not_lt.mpr h₂.le) (fun h => (inv_pos.mpr h).not_ge h₁.le)

namespace TubeWidth

variable {D} (T : D.TubeWidth) {r : ℝ}

theorem tubePoint_wall_iff (hr : |r| < T.radius) (hy : y ∈ frontier D.carrier) :
    D.tubePoint r y ∈ frontier D.carrier ↔ r = 0 := by
  constructor
  · intro h
    exact (T.depth_tubePoint hr hy).symm.trans (T.depth_wall h)
  · rintro rfl
    simpa

theorem tubePoint_inside (hr : |r| < T.radius) (hy : y ∈ frontier D.carrier) :
    D.tubePoint r y ∈ D.carrier ↔ 0 < r := by
  by_cases hz : r = 0
  · subst r
    exact (D.tubePoint_side_near hy).self_of_nhds
  let F (t : ℝ) := D.tubePoint (t*r) y
  have hc : Continuous F :=
    D.tubePoint_smooth.continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)
  let S := F '' Ioc (0:ℝ) 1
  have hs : IsPreconnected S := isPreconnected_Ioc.image _ hc.continuousOn
  have hsub : S ⊆ D.carrier ∪ (closure D.carrier)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_contra hn
    have hw : F t ∈ frontier D.carrier := by
      rw [D.isOpen.frontier_eq]
      exact ⟨Classical.byContradiction fun h => hn (Or.inr h),fun h => hn (Or.inl h)⟩
    have hb : |t*r| < T.radius := by
      rw [abs_mul,abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hr
    exact mul_ne_zero ht.1.ne' hz ((T.tubePoint_wall_iff hb hy).mp hw)
  have he : S ∩ (D.carrier ∩ (closure D.carrier)ᶜ) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => h.2.2 (subset_closure h.2.1)
  have hm : Tendsto (fun t => t*r) (𝓝[>] 0) (𝓝 0) := by
    have hm' : ContinuousAt (fun t => t*r) 0 := continuousAt_id.mul continuousAt_const
    simpa using hm'.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have ht₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ht₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,hl,ha⟩ := (ht₀.and (ht₁.and (hm.eventually (D.tubePoint_side_near hy)))).exists
  have ht' : 0 < t := ht
  rw [mul_pos_iff_of_pos_left ht'] at ha
  have htS : F t ∈ S := ⟨t,⟨ht',hl.le⟩,rfl⟩
  have h1 : D.tubePoint r y ∈ S := ⟨1,⟨one_pos,le_rfl⟩,by simp [F]⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hs _ _ D.isOpen isClosed_closure.isOpen_compl
    hsub he with h|h
  · exact iff_of_true (h h1) (ha.mp (h htS))
  · exact iff_of_false (fun hx => h h1 (subset_closure hx))
      (fun hx => h htS (subset_closure (ha.mpr hx)))

end TubeWidth
end NavierStokes.Domain
