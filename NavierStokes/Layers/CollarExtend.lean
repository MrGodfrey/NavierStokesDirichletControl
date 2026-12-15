module

public import NavierStokes.Layers.CollarDivergence

/-! # Smooth extension by zero of a family of Piola fields -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {x y : Point d} {r : ℝ}
  {W : ℝ → Point d → Point d}

def core : Set (Point d) :=
  D.tubePoint.uncurry '' (Icc (-(T.radius / 2)) (T.radius / 2) ×ˢ frontier D.carrier)

theorem core_compact : IsCompact T.core :=
  (isCompact_Icc.prod D.compact_boundary).image D.tubePoint_smooth.continuous

theorem core_subset : T.core ⊆ T.tube := by
  rintro _ ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
  exact T.tubePoint_mem ((abs_le.mpr hs).trans_lt (half_lt_self T.pos)) hy

def Capped (W : ℝ → Point d → Point d) : Prop :=
  ∀ r, |r| < T.radius → T.radius / 2 < |r| → ∀ y ∈ frontier D.carrier, W r y = 0

def extend (W : ℝ → Point d → Point d) : Point d → Point d :=
  T.tube.indicator (T.layer W 0)

theorem extend_eq (W : ℝ → Point d → Point d) (hx : x ∈ T.tube) :
    T.extend W =ᶠ[𝓝 x] T.layer W 0 :=
  (T.isOpen_tube.eventually_mem hx).mono fun _ hz => indicator_of_mem hz _

theorem extend_wall (W : ℝ → Point d → Point d) (hy : y ∈ frontier D.carrier) :
    T.extend W y = W 0 y := by
  rw [(T.extend_eq W (T.wall_subset hy)).self_of_nhds,T.layer_wall _ _ hy]

theorem extend_zero (hc : T.Capped W) (hx : x ∉ T.core) : T.extend W x = 0 := by
  by_cases h : x ∈ T.tube
  · have ht : T.radius / 2 < |T.depth x| := by
      by_contra! hle
      exact hx ⟨(T.depth x,T.foot x),⟨abs_le.mp hle,T.foot_mem h⟩,T.tubePoint_coords h⟩
    rw [(T.extend_eq W h).self_of_nhds,layer,sample,zero_add,
      hc _ (T.depth_lt h) ht _ (T.foot_mem h),map_zero]
  exact indicator_of_notMem h _

theorem extend_vanish (hc : T.Capped W) (hx : x ∉ T.core) :
    T.extend W =ᶠ[𝓝 x] fun _ => 0 :=
  (T.core_compact.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hz =>
    T.extend_zero hc hz

theorem extend_compact (hc : T.Capped W) : HasCompactSupport (T.extend W) := by
  apply HasCompactSupport.intro T.core_compact
  intro x hx
  exact T.extend_zero hc hx

theorem extend_smooth (hc : T.Capped W)
    (hw : ∀ r, |r| < T.radius → ∀ y ∈ frontier D.carrier, ContDiffAt ℝ ∞ W.uncurry (r,y)) :
    ContDiff ℝ ∞ (T.extend W) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ T.tube
  · apply ContDiffAt.congr_of_eventuallyEq _ (T.extend_eq W hx)
    apply T.layer_smooth hx
    rw [zero_add]
    exact hw _ (T.depth_lt hx) _ (T.foot_mem hx)
  exact contDiffAt_const.congr_of_eventuallyEq
    (T.extend_vanish hc (fun h => hx (T.core_subset h)))

theorem extend_div {b : ℝ → Point d → Point d} {h : ℝ → Point d → ℝ}
    (hc : T.Capped (T.combine b h))
    (hb : ∀ r, |r| < T.radius → ∀ y ∈ frontier D.carrier, ContDiffAt ℝ ∞ b.uncurry (r,y))
    (hh : ∀ r, |r| < T.radius → ∀ y ∈ frontier D.carrier, ContDiffAt ℝ ∞ h.uncurry (r,y))
    (ht : ∀ r, |r| < T.radius → ∀ y ∈ frontier D.carrier, ⟪D.normal y,b r y⟫ = 0)
    (hd : ∀ r, |r| < T.radius → ∀ y ∈ frontier D.carrier,
      D.surfaceDiv (b r) y + deriv (fun s => h s y) r = 0) (x : Point d) :
    Piola.div (T.extend (T.combine b h)) x = 0 := by
  by_cases hx : x ∈ T.tube
  · have he := (T.extend_eq (T.combine b h) hx).fderiv_eq (𝕜 := ℝ)
    rw [Piola.div,he,← Piola.div]
    obtain ⟨⟨r,y⟩,hr,hy,rfl⟩ := hx
    have ht' : ∀ᶠ s in 𝓝 r, ⟪D.normal y,b s y⟫ = 0 :=
      (continuousAt_id.abs.eventually (gt_mem_nhds hr)).mono fun s hs => ht s hs y hy
    rw [T.div_piola hr hy (hb _ hr _ hy) (hh _ hr _ hy) ht',hd _ hr _ hy,mul_zero]
  rw [Piola.div,(T.extend_vanish hc (fun h => hx (T.core_subset h))).fderiv_eq,
    fderiv_fun_const,Pi.zero_apply,map_zero]

end NavierStokes.Domain.TubeWidth
