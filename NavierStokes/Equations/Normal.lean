module

public import NavierStokes.Equations.RegularTimes
public import NavierStokes.Spaces.LinearBoundary

/-!
# Boundary trajectories and the homogeneous problem

No density theorem for fields with prescribed normal trace is used here.
For a free trajectory, weak continuity alone puts every value in the
closure of the zero-Dirichlet test space.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {a b t : ℝ} {u : D.Path} {x : D.Velocity}
  {Γ Γ₀ : Set (Point d)} {g : ℝ → D.Wall ℝ}

/-- The strong normal boundary condition implies membership of the
corresponding restricted velocity space almost everywhere in time. -/
theorem NormalControlled.normal_ae (h : D.NormalControlled Γ x g u a b) :
    ∀ᵐ t ∂timeMeasure a b, u t ∈ D.VNormal Γ := by
  filter_upwards [h.admissible, h.off_patch, h.normal] with r hu hg hr
  obtain ⟨w, hw, hn⟩ := hr
  refine ⟨hu.1, w, hw, ?_, ?_⟩
  · filter_upwards [hn, hg] with y hy hz
    intro hΓ
    rw [hy, hz hΓ, zero_smul]
  · filter_upwards [hn, D.ae_boundary] with y hy hb
    rw [hy, real_inner_smul_left, real_inner_self_eq_norm_sq, D.normal_unit hb,
      one_pow, mul_one]

theorem NormalControlled.mem_closure (h : D.NormalControlled Γ x g u a b)
    (hab : a < b) (ht : t ∈ Icc a b) : u t ∈ closure (D.VNormal Γ) :=
  h.weak.mem_closure hab (D.VNormalSpace Γ) h.normal_ae ht

/-- Necessary condition for arbitrary normal boundary steering. -/
theorem NormalControlled.initial_mem_closure (h : D.NormalControlled Γ x g u a b)
    (hab : a < b) : x ∈ closure (D.VNormal Γ) := by
  rw [← h.initial]
  exact h.mem_closure hab (left_mem_Icc.mpr hab.le)

/-- The wall support condition controls the trace at each time, including
time endpoints. -/
theorem SmoothBoundaryControl.off_patch (h : D.SmoothBoundaryControl Γ₀ a b g)
    (t : ℝ) : D.OffPatchZero Γ₀ (g t) := by
  obtain ⟨w, _, _, hs, hw⟩ := h
  filter_upwards [D.ae_boundary, hw t] with y hy he
  intro hΓ
  rw [he]
  by_contra hn
  exact hΓ (hs (subset_closure (show (t,y) ∈
    {z : SpaceTime d | z.2 ∈ frontier D.carrier ∧ w z ≠ 0} from ⟨hy,hn⟩))).2

theorem SmoothBoundaryControl.zero_outside (h : D.SmoothBoundaryControl Γ₀ a b g)
    (ht : t ∉ Ioo a b) : g t = 0 := by
  obtain ⟨w, _, _, hs, hw⟩ := h
  apply Lp.ext
  filter_upwards [D.ae_boundary, hw t, Lp.coeFn_zero ℝ 2 D.surface] with y hy he hz
  refine he.trans (Eq.trans ?_ hz.symm)
  change w (t,y) = 0
  by_contra hn
  exact ht (hs (subset_closure (show (t,y) ∈
    {z : SpaceTime d | z.2 ∈ frontier D.carrier ∧ w z ≠ 0} from ⟨hy,hn⟩))).1

/-- A free solution provides a normal controlled path with zero control. -/
theorem LerayHopf.asNormal (h : D.LerayHopf x 0 u a b) (Γ : Set (Point d))
    (hab : a < b) : D.NormalControlled Γ x 0 u a b where
  initial := h.initial
  strong_initial := h.strong_initial
  weak := h.weak
  values := fun _ ht => h.mem_L2Gamma Γ hab ht
  spatial := by obtain ⟨g,hg,_⟩ := h.energy; exact ⟨g,hg⟩
  admissible := h.dirichlet.mono fun _ hv =>
    D.VNormal_subset_VGamma Γ (D.V_subset_VNormal Γ hv)
  momentum := h.momentum
  regular := D.timeTraceHalf_zero _ _
  off_patch := ae_of_all _ fun _ => D.offPatchZero_zero _
  flux := (D.normalControlled_zero Γ a b).flux
  normal := by
    filter_upwards [h.dirichlet] with r hr
    refine ⟨0, hr.2.zero_trace, ?_⟩
    filter_upwards [Lp.coeFn_zero (Point d) 2 D.surface, Lp.coeFn_zero ℝ 2 D.surface]
      with y hv hs
    change (0 : D.Wall (Point d)) y = (0 : D.Wall ℝ) y • D.normal y
    rw [hv, hs]
    simp

theorem Free.asNormal (h : D.Free u a b) (Γ : Set (Point d))
    (hab : a < b) : D.NormalControlled Γ (u a) 0 u a b :=
  LerayHopf.asNormal h Γ hab

theorem Free.boundary_track_from_initial {T τ : ℝ} (h : D.Free u 0 T)
    (Γ Γ₀ : Set (Point d)) (hT : 0 < T) :
    ∃ (g : ℝ → D.Wall ℝ) (w : D.Path), D.NormalControlled Γ (u 0) g w 0 T ∧
      D.SmoothBoundaryControl Γ₀ 0 τ g ∧ ∀ t ∈ Icc τ T, w t = u t :=
  ⟨0, u, h.asNormal Γ hT, D.smoothBoundaryControl_zero _ _ _, fun _ _ => rfl⟩

end NavierStokes.Domain
