module

public import NavierStokes.Layers.SmallBasis

/-! # Spatial factors of a separated solenoidal layer -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {b : Point d → Point d}
  {A : ℝ → Point d → Point d} {x : Point d}

theorem depth_pos (hc : x ∈ T.tube) (hx : x ∈ D.carrier) : 0 < T.depth x :=
  (T.tubePoint_inside (T.depth_lt hc) (T.foot_mem hc)).mp
    (by rw [T.tubePoint_coords hc]; exact hx)

theorem infDist_le_depth (hc : x ∈ T.tube) (hx : x ∈ D.carrier) :
    Metric.infDist x (frontier D.carrier) ≤ T.depth x := by
  apply (Metric.infDist_le_dist_of_mem (T.foot_mem hc)).trans
  rw [dist_eq_norm,show x - T.foot x = T.depth x • T.inward x from
    sub_eq_iff_eq_add'.mpr (T.reconstruct hc).symm,norm_smul,T.inward_norm hc,
    Real.norm_of_nonneg (T.depth_pos hc hx).le,mul_one]

def mainJet (b : Point d → Point d) (r : ℝ) (y : Point d) := T.cutoff r • b y

def tailJet (b : Point d → Point d) (r : ℝ) (y : Point d) :=
  (T.cutoff r * D.surfaceDiv b y) • T.inward y - deriv T.cutoff r • b y

def mainWeight (b : Point d → Point d) := T.extend (T.mainJet b)
def tailWeight (b : Point d → Point d) := T.extend (T.tailJet b)

theorem mainJet_capped (b : Point d → Point d) : T.Capped (T.mainJet b) := by
  intro r _ hr y _
  rw [mainJet,(T.cutoff_off hr).self_of_nhds,zero_smul]

theorem tailJet_capped (b : Point d → Point d) : T.Capped (T.tailJet b) := by
  intro r _ hr y _
  simp [tailJet,(T.cutoff_off hr).self_of_nhds,(T.cutoff_off hr).deriv_eq]

theorem mainWeight_wall (b : Point d → Point d) (hx : x ∈ frontier D.carrier) :
    T.mainWeight b x = b x := by
  rw [mainWeight,T.extend_wall _ hx,mainJet,T.cutoff.eventuallyEq_one.self_of_nhds,Pi.one_apply,one_smul]

theorem tailWeight_wall (b : Point d → Point d) (hx : x ∈ frontier D.carrier) :
    T.tailWeight b x = D.surfaceDiv b x • T.inward x := by
  simp [tailWeight,T.extend_wall _ hx,tailJet,T.cutoff.eventuallyEq_one.self_of_nhds,
    T.cutoff.eventuallyEq_one.deriv_eq]

theorem mainWeight_tangent (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y,b y⟫ = 0)
    (hx : x ∈ T.tube) : ⟪T.inward x,T.mainWeight b x⟫ = 0 := by
  have hi : T.inward x = T.inward (T.foot x) :=
    (T.inward_eq hx).trans (T.inward_wall (T.foot_mem hx)).symm
  rw [hi,mainWeight,(T.extend_eq _ hx).self_of_nhds,layer,piola,smul_apply,
    real_inner_smul_right,T.matrix_tangent _ (T.wall_subset (T.foot_mem hx)),
    sample,mainJet,real_inner_smul_right,T.inward_wall (T.foot_mem hx),inner_neg_left,
    ht _ (T.foot_mem hx),neg_zero,mul_zero,mul_zero]

theorem extend_family {W : ℝ → ℝ → Point d → Point d} (hc : ∀ t, T.Capped (W t))
    (hs : ∀ t r, |r| < T.radius → ∀ y ∈ frontier D.carrier,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × Point d => W p.1 p.2.1 p.2.2) (t,r,y)) :
    ContDiff ℝ ∞ (fun p : ℝ × Point d => T.extend (W p.1) p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  by_cases hx : x ∈ T.tube
  · have hp := T.piola_smooth (T.wall_subset (T.foot_mem hx)) (r := T.depth x)
      (by rw [T.depth_wall (T.foot_mem hx),add_zero]; exact T.depth_lt hx)
    have ha : ContDiffAt ℝ ∞ (fun p : ℝ × Point d => (T.depth p.2,T.foot p.2)) (t,x) :=
      ((T.depth_smooth hx).comp (f := Prod.snd) (t,x) contDiffAt_snd).prodMk
        ((T.foot_smooth hx).comp (f := Prod.snd) (t,x) contDiffAt_snd)
    have hw := (hs t _ (T.depth_lt hx) _ (T.foot_mem hx)).comp (t,x)
      (contDiffAt_fst.prodMk ha)
    apply ((hp.comp (f := fun p : ℝ × Point d => (T.depth p.2,T.foot p.2)) (t,x) ha).clm_apply hw).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (T.isOpen_tube.eventually_mem hx)] with q hq
    rw [(T.extend_eq _ hq).self_of_nhds,layer,sample,zero_add]
    rfl
  · have hn : x ∉ T.core := fun h => hx (T.core_subset h)
    apply (contDiffAt_const (c := (0:Point d))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (T.core_compact.isClosed.isOpen_compl.eventually_mem hn)]
      with q hq
    exact T.extend_zero (hc q.1) hq

theorem mainWeight_family (hs : ContDiff ℝ ∞ A.uncurry) :
    ContDiff ℝ ∞ (fun p : ℝ × Point d => T.mainWeight (A p.1) p.2) :=
  T.extend_family (W := fun t => T.mainJet (A t)) (fun _ => T.mainJet_capped _) fun _ _ _ _ _ =>
    (T.cutoff.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)).smul
      (hs.contDiffAt.comp _ (contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd)))

theorem tailWeight_family (hs : ContDiff ℝ ∞ A.uncurry) :
    ContDiff ℝ ∞ (fun p : ℝ × Point d => T.tailWeight (A p.1) p.2) := by
  apply T.extend_family (W := fun t => T.tailJet (A t)) (fun _ => T.tailJet_capped _)
  intro t r _ y hy
  have hm : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × Point d => (p.1,p.2.2)) (t,r,y) := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × Point d => p.2.1) (t,r,y) := by fun_prop
  exact (((T.cutoff.contDiff.contDiffAt.comp _ hr).mul
    ((surfaceDiv_family (D := D) hs).contDiffAt.comp _ hm)).smul
    ((T.inward_smooth (T.wall_subset hy)).comp _ (contDiffAt_snd.comp _ contDiffAt_snd))).sub
      ((T.cutoff_deriv_smooth.contDiffAt.comp _ hr).smul (hs.contDiffAt.comp _ hm))

end NavierStokes.Domain.TubeWidth
