module

public import NavierStokes.Spaces.WhitneyMoments
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Reflection in one coordinate of a closed cylinder -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Whitney

/-- The transverse direction preserves the ambient cylinder.
This also permits an independent closed time interval. -/
structure Side (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  carrier : Set E
  closed : IsClosed carrier
  convex : Convex ℝ carrier
  inside : (interior carrier).Nonempty
  l : E →L[ℝ] ℝ
  c : ℝ
  v : E
  unit : l v = 1
  shift : ∀ x ∈ carrier, ∀ t : ℝ, x + t • v ∈ carrier

namespace Side

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Side E)

def lower := S.carrier ∩ {x | S.l x ≤ S.c}
def upper := S.carrier ∩ {x | S.c ≤ S.l x}

theorem lower_closed : IsClosed S.lower :=
  S.closed.inter (isClosed_le S.l.continuous continuous_const)

theorem upper_closed : IsClosed S.upper :=
  S.closed.inter (isClosed_le continuous_const S.l.continuous)

theorem upper_convex : Convex ℝ S.upper :=
  S.convex.inter (convex_halfSpace_ge S.l.isLinear S.c)

theorem interior_level (t : ℝ) : ∃ x ∈ interior S.carrier, S.l x = t := by
  obtain ⟨x,hx⟩ := S.inside
  let a := (t-S.l x) • S.v
  refine ⟨x+a,mem_interior_iff_mem_nhds.mpr ?_,?_⟩
  · have h : ∀ᶠ y in 𝓝 (x+a), y-a ∈ S.carrier :=
      ((continuous_id.sub continuous_const).tendsto (x+a)).eventually
        (by simpa [a] using mem_interior_iff_mem_nhds.mp hx)
    exact h.mono fun y hy => by
      have he : y-a+a ∈ S.carrier := S.shift _ hy _
      rwa [sub_add_cancel] at he
  · simp [a,S.unit]

theorem lower_unique : UniqueDiffOn ℝ S.lower := by
  apply uniqueDiffOn_convex (S.convex.inter (convex_halfSpace_le S.l.isLinear S.c))
  obtain ⟨x,hx,he⟩ := S.interior_level (S.c-1)
  rw [interior_inter]
  exact ⟨x,hx,mem_interior_iff_mem_nhds.mpr
    ((S.l.continuous.tendsto x).eventually (ge_mem_nhds (by linarith : S.l x < S.c)))⟩

theorem upper_dense : closure (interior S.upper) = S.upper := by
  rw [S.upper_convex.closure_interior_eq_closure_of_nonempty_interior _,S.upper_closed.closure_eq]
  obtain ⟨x,hx,he⟩ := S.interior_level (S.c+1)
  rw [upper,interior_inter]
  exact ⟨x,hx,mem_interior_iff_mem_nhds.mpr
    ((S.l.continuous.tendsto x).eventually (le_mem_nhds (by linarith : S.c < S.l x)))⟩

def normal : E →L[ℝ] E := S.l.smulRight S.v
def tangent : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - S.normal

def reflect (i : Idx) (x : E) : E :=
  x + ((dilation i - 1) * (S.l x - S.c)) • S.v

theorem reflect_hasFDerivAt (i : Idx) (x : E) :
    HasFDerivAt (S.reflect i) (S.tangent + dilation i • S.normal) x := by
  have h := (hasFDerivAt_id x (𝕜 := ℝ)).add
    (((S.l.hasFDerivAt.sub_const S.c).smul_const S.v).const_smul (dilation i - 1))
  rw [show ContinuousLinearMap.id ℝ E + (dilation i - 1) • S.l.smulRight S.v =
    S.tangent + dilation i • S.normal by unfold tangent normal;module] at h
  convert h using 1
  ext y
  simp [reflect,mul_smul]

theorem reflect_maps (i : Idx) : MapsTo (S.reflect i) S.upper S.lower := by
  intro x hx
  refine ⟨S.shift x hx.1 _,?_⟩
  change S.l (S.reflect i x) ≤ S.c
  rw [reflect,map_add,map_smul,S.unit,smul_eq_mul,mul_one]
  linarith [mul_nonpos_of_nonpos_of_nonneg (dilation_neg i).le (sub_nonneg.mpr hx.2)]

end Side
end NavierStokes.Whitney
