module

public import NavierStokes.Stress.WallMoment
public import NavierStokes.Spaces.Surface
public import NavierStokes.Spaces.Ball
import Mathlib.Tactic.FinCases

/-!
# Compactly supported tangential gradients on a wall graph

The wall carries the domain's surface measure, pulled back under subtype
inclusion. In a graph patch the horizontal extension of a scalar function
has a horizontal ambient gradient. Orthogonal projection to the tangent
plane is injective on horizontal vectors because the normal is not horizontal.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

open Set MeasureTheory Topology HarmonicJet
open scoped ContDiff RealInnerProductSpace

abbrev Boundary (D : Domain 3) := ↥(frontier D.carrier)

instance boundaryCompact (D : Domain 3) : CompactSpace (Boundary D) :=
  isCompact_iff_compactSpace.mp D.compact_boundary

def area (D : Domain 3) : Measure (Boundary D) := D.surface.comap Subtype.val

instance areaFinite (D : Domain 3) : IsFiniteMeasure (area D) where
  measure_univ_lt_top := by
    rw [area, comap_subtype_coe_apply isClosed_frontier.measurableSet]
    exact measure_lt_top _ _

instance areaOpenPos (D : Domain 3) : (area D).IsOpenPosMeasure where
  open_pos s hs hn := by
    obtain ⟨V, ho, rfl⟩ := isOpen_induced_iff.mp hs
    obtain ⟨y, hy⟩ := hn
    rw [area, comap_subtype_coe_apply isClosed_frontier.measurableSet,
      Subtype.image_preimage_coe]
    exact (show D.IsPatch (frontier D.carrier ∩ V) from
      ⟨⟨y.val, y.property, hy⟩, V, ho, rfl⟩).surface_pos.ne'

theorem area_integral (D : Domain 3) (f : Point 3 → ℝ) :
    (∫ x, f x.val ∂area D) = ∫ x, f x ∂D.surface := by
  rw [area, integral_subtype_comap isClosed_frontier.measurableSet,
    Measure.restrict_eq_self_of_ae_mem D.ae_boundary]

variable {D : Domain 3}

def xy (x : Boundary D) : Plane :=
  x.val 0 • axis 0 + x.val 1 • axis 1

theorem continuous_xy : Continuous (xy (D := D)) := by
  have hc (i : Fin 3) : Continuous (fun x : Boundary D => x.val i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  exact ((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)

def horizontal (L : Plane →L[ℝ] ℝ) : Point 3 :=
  L (axis 0) • axis 0 + L (axis 1) • axis 1

def tangentPart (n v : Point 3) := v - ⟪n,v⟫ • n

theorem tangentPart_horizontal_ne {n : Point 3} (hn : n 2 ≠ 0)
    {L : Plane →L[ℝ] ℝ} (hL : L ≠ 0) : tangentPart n (horizontal L) ≠ 0 := by
  intro hz
  have he := sub_eq_zero.mp hz
  have h2 := congrArg (fun v : Point 3 => v 2) he
  simp [horizontal, axis, EuclideanSpace.single] at h2
  have h0 : horizontal L = 0 := by
    have hz : ⟪n, horizontal L⟫ = 0 := h2.resolve_right hn
    rw [he, hz, zero_smul]
  have ha := congrArg (fun v : Point 3 => v 0) h0
  have hb := congrArg (fun v : Point 3 => v 1) h0
  simp [horizontal, axis, EuclideanSpace.single] at ha hb
  apply hL
  ext v
  have hv : v = v 0 • axis 0 + v 1 • axis 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [axis, EuclideanSpace.single]
  rw [hv, map_add, map_smul, map_smul]
  simp [axis, EuclideanSpace.single, ha, hb]

/-- A graph parametrized by the first two coordinates of a boundary point. -/
structure WallPatch (D : Domain 3) where
  U : Set Plane
  ho : IsOpen U
  hne : U.Nonempty
  graph : Plane → Boundary D
  cont : ContinuousOn graph U
  proj : ∀ x ∈ U, xy (graph x) = x
  open_image : IsOpen (graph '' U)
  vertical : ∀ x ∈ U, D.normal (graph x).val 2 ≠ 0

namespace WallPatch

variable (P : WallPatch D) {ψ : Scalar}

def field (ψ : Scalar) (y : Boundary D) : Point 3 :=
  tangentPart (D.normal y.val) (horizontal (fderiv ℝ ψ (xy y)))

theorem field_cont (h : ContDiff ℝ ∞ ψ) : Continuous (field (D := D) ψ) := by
  have hn : Continuous (fun y : Boundary D => D.normal y.val) :=
    continuousOn_iff_continuous_domRestrict.mp D.normal_continuousOn
  have hd := (h.continuous_fderiv (by simp)).comp (continuous_xy (D := D))
  have hh : Continuous (fun y : Boundary D => horizontal (fderiv ℝ ψ (xy y))) :=
    ((hd.clm_apply continuous_const).smul continuous_const).add
      ((hd.clm_apply continuous_const).smul continuous_const)
  exact hh.sub ((hn.inner (𝕜 := ℝ) hh).smul hn)

open scoped Classical in
def lift (ψ : Scalar) : Boundary D → Point 3 := (P.graph '' P.U).indicator (field ψ)

theorem lift_on (x : Plane) (hx : x ∈ P.U) (ψ : Scalar) :
    P.lift ψ (P.graph x) =
      tangentPart (D.normal (P.graph x).val) (horizontal (fderiv ℝ ψ x)) := by
  rw [lift, indicator_of_mem (mem_image_of_mem _ hx), field, P.proj x hx]

theorem lift_support (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ P.U) :
    tsupport (P.lift ψ) ⊆ P.graph '' tsupport ψ := by
  apply closure_minimal _ ((show IsCompact (tsupport ψ) from hc).image_of_continuousOn
    (P.cont.mono ht)).isClosed
  intro y hy
  by_cases h : y ∈ P.graph '' P.U
  · obtain ⟨x, hx, rfl⟩ := h
    refine mem_image_of_mem _ ?_
    by_contra hn
    have hz : fderiv ℝ ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_fderiv_subset ℝ h))
    apply hy
    rw [P.lift_on x hx, hz]
    simp [tangentPart, horizontal]
  · exact False.elim (hy (indicator_of_notMem h _))

theorem lift_cont (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ P.U) :
    Continuous (P.lift ψ) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ P.graph '' P.U
  · apply (field_cont h).continuousAt.congr
    filter_upwards [P.open_image.mem_nhds hy] with z hz
    exact (indicator_of_mem hz _).symm
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp
      (fun hz => hy (image_mono ht (P.lift_support hc ht hz)))).symm

def grad (ψ : Scalar) (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ P.U) :
    WallGradient (Boundary D) := ⟨P.lift ψ, P.lift_cont h hc ht⟩

theorem grad_neg (k : C(Boundary D, ℝ)) (hk : ∀ x ∈ P.U, 0 < k (P.graph x))
    (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ P.U)
    (hn : ∃ x ∈ P.U, ψ x ≠ 0) :
    wallMoment (area D) k (P.grad ψ h hc ht) < 0 := by
  apply wallMoment_neg
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := P.lift_support hc ht (subset_tsupport _ hy)
    exact hk x (ht hx)
  · obtain ⟨x, hx, hn'⟩ := nonzero_derivative h hc hn
    refine ⟨P.graph x, ?_⟩
    change P.lift ψ (P.graph x) ≠ 0
    rw [P.lift_on x (ht hx)]
    exact tangentPart_horizontal_ne (P.vertical _ (ht hx)) hn'

end WallPatch
end
end NavierStokes.Stress.External
