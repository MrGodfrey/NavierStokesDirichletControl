module

public import NavierStokes.Layers.CollarChart

/-! # Local inverses for the normal coordinate map -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d}

def TubeBranch (D : Domain d) (L : Point d → ℝ × Point d) (z : Point d) : Prop :=
  ContDiffAt ℝ ∞ L z ∧ ∀ᶠ w in 𝓝 z,
    (L w).2 ∈ frontier D.carrier ∧ D.tubePoint (L w).1 (L w).2 = w

namespace FlatChart

variable (C : D.FlatChart x)

def chartDecode (u : Point d) : ℝ × Point d := (-⟪D.normal x,u⟫, C.wallBase u)

def chartEncode (p : ℝ × Point d) : Point d := C.e p.2 - p.1 • D.normal x

theorem chartDecode_right {u : Point d} (hx : x ∈ frontier D.carrier)
    (hu : wallProjection (D.normal x) u ∈ C.e.target) :
    (C.chartDecode u).2 ∈ frontier D.carrier ∧
      D.tubePoint (C.chartDecode u).1 (C.chartDecode u).2 = C.normalChart u := by
  constructor
  · change C.e.symm _ ∈ frontier D.carrier
    rw [C.wall _ (C.e.map_target hu),C.e.right_inv hu]
    exact wallProjection_orthogonal (Or.inr (D.normal_unit hx)) u
  · simp only [chartDecode,tubePoint,normalChart,neg_smul,sub_neg_eq_add]

theorem chartDecode_left (hx : x ∈ frontier D.carrier)
    {p : ℝ × Point d} (hp : p.2 ∈ C.e.source) (hy : p.2 ∈ frontier D.carrier) :
    C.chartDecode (C.chartEncode p) = p := by
  have he : ⟪D.normal x,C.chartEncode p⟫ = -p.1 := by
    rw [chartEncode,inner_sub_right,(C.wall _ hp).mp hy,real_inner_smul_right,
      real_inner_self_eq_norm_sq,D.normal_unit hx,one_pow,mul_one,zero_sub]
  have hP : wallProjection (D.normal x) (C.chartEncode p) = C.e p.2 := by
    rw [wallProjection_apply,he,neg_smul,sub_neg_eq_add,chartEncode,sub_add_cancel]
  exact Prod.ext (by change -⟪D.normal x,_⟫ = _; rw [he,neg_neg])
    (by change C.e.symm (wallProjection _ _) = _; rw [hP,C.e.left_inv hp])

theorem chartEncode_continuousAt : ContinuousAt C.chartEncode (0,x) :=
  ((C.e.continuousAt C.center).comp (f := Prod.snd) continuousAt_snd).sub
    (continuousAt_fst.smul continuousAt_const)

theorem decoded_branch (hx : x ∈ frontier D.carrier)
    (E : OpenPartialHomeomorph (Point d) (Point d)) (he : ⇑E = C.normalChart)
    (h : ∀ u ∈ E.source, wallProjection (D.normal x) u ∈ C.e.target ∧
      ContDiffAt ℝ ∞ E.symm (E u)) {u : Point d} (hu : u ∈ E.source) :
    D.TubeBranch (C.chartDecode ∘ E.symm) (E u) := by
  have hs : ContDiffAt ℝ ∞ C.chartDecode u :=
    (innerSL ℝ (D.normal x)).contDiff.contDiffAt.neg.prodMk (C.wallBase_smooth (h u hu).1)
  refine ⟨ContDiffAt.comp _ (by rw [E.left_inv hu]; exact hs) (h u hu).2,?_⟩
  filter_upwards [E.open_target.eventually_mem (E.map_source hu)] with z hz
  have hr := C.chartDecode_right hx (h _ (E.map_target hz)).1
  rw [← he,E.right_inv hz] at hr
  exact hr

theorem tube_branch (hx : x ∈ frontier D.carrier) :
    ∃ L, ∀ᶠ p in 𝓝 ((0,x) : ℝ × Point d), p.2 ∈ frontier D.carrier →
      L (D.tubePoint p.1 p.2) = p ∧ D.TubeBranch L (D.tubePoint p.1 p.2) := by
  obtain ⟨C⟩ := flatChart_exists hx
  obtain ⟨E,he,h0,h⟩ := C.normalChart_inverse hx
  refine ⟨C.chartDecode ∘ E.symm,?_⟩
  have henc : C.chartEncode (0,x) ∈ E.source := by simpa [chartEncode,C.origin] using h0
  filter_upwards [C.chartEncode_continuousAt.eventually (E.open_source.eventually_mem henc),
    (continuous_snd.tendsto ((0,x) : ℝ × Point d)).eventually
      (C.e.open_source.eventually_mem C.center)] with p hp hy
  intro hw
  have hleft := C.chartDecode_left hx hy hw
  have hr := (C.chartDecode_right hx (h _ hp).1).2
  rw [hleft,← he] at hr
  rw [hr]
  exact ⟨by rw [Function.comp_apply,E.left_inv hp,hleft],C.decoded_branch hx E he h hp⟩

end FlatChart

end NavierStokes.Domain
