module

public import NavierStokes.BoundaryDirection.Field
public import NavierStokes.Layers.QuantStrong
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ c H L : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d} {F G : SpaceTime d → Point d} {f : Profile}


structure InnerRegular (D : Domain d) (J : Set ℝ) (F : SpaceTime d → Point d) : Prop where
  smooth : ContDiff ℝ ∞ F
  quiet : Quiet D J F
  div : ∀ t, ∀ x ∈ D.carrier, Piola.div (sectionAt F t) x = 0

namespace InnerRegular

theorem zero : InnerRegular D J 0 := by
  refine ⟨contDiff_const,fun _ _ _ _ => rfl,?_⟩
  intro t x _
  change Piola.div (fun _ => (0:Point d)) x = 0
  simp [Piola.div]

theorem add (h : InnerRegular D J F) (g : InnerRegular D J G) :
    InnerRegular D J (F + G) := by
  refine ⟨h.smooth.add g.smooth,fun t ht x hx => ?_,fun t x hx => ?_⟩
  · rw [Pi.add_apply,h.quiet t ht x hx,g.quiet t ht x hx,zero_add]
  change Piola.div (sectionAt F t + sectionAt G t) x = _
  rw [NormalOuter.div_add (section_smooth h.smooth t) (section_smooth g.smooth t),
    h.div t x hx,g.div t x hx,zero_add]

theorem scale (h : InnerRegular D J F) (r : ℝ) : InnerRegular D J (r • F) := by
  refine ⟨h.smooth.const_smul r,fun t ht x hx => ?_,fun t x hx => ?_⟩
  · rw [Pi.smul_apply,h.quiet t ht x hx,smul_zero]
  change Piola.div (r • sectionAt F t) x = _
  rw [NormalOuter.div_smul (section_smooth h.smooth t),h.div t x hx,mul_zero]

theorem sum {Y : ι → SpaceTime d → Point d} (h : ∀ i, InnerRegular D J (Y i)) :
    InnerRegular D J (∑ i, Y i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem single (T : D.TubeWidth) (ha : Tangent D J k F B)
    (hf : Cell f) (hδ : 0 < δ) : InnerRegular D J (packet T F f δ) :=
  ⟨(packet_active T ha hf δ).1,(packet_active T ha hf δ).2,
    fun t _ hx => packet_div T ha hf hδ t hx⟩

theorem linked (T : D.TubeWidth) (Y : Linked D J k B F)
    (hf : Cell f) (hδ : 0 < δ) : InnerRegular D J (Y.closed T f δ) :=
  ⟨(Y.regular T hf δ).1,(Y.regular T hf δ).2,fun t _ hx => Y.div T hf hδ t hx⟩

theorem line {w : Driver D J K} (Y : LinearBlock T k B U w) (a : Tone)
    (hδ : 0 < δ) : InnerRegular D J (Y.layer a δ) := by
  have hm := single T Y.main.main a.first_mem hδ
  have hs := (linked T Y.geometry a.first_mem.resonant_mem hδ).add
    (linked T Y.boundary a.tail.first_mem hδ)
  have hg := (single T (LinearBlock.tangent Y.first) a.primitive_trig.vent_mem hδ).add
    ((single T (LinearBlock.tangent Y.second) a.tail.primitive_trig.vent_mem hδ).scale δ)
  exact ((hm.scale (Real.sqrt δ)⁻¹).add (hs.scale (Real.sqrt δ))).add (hg.scale (δ*Real.sqrt δ))

end InnerRegular

theorem Blocks.inner_regular (X : Blocks T k M B U v) (a : ι → Tone) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (X.innerLayer a δ) ∧ Quiet D J (X.innerLayer a δ) ∧
      ∀ t, ∀ x ∈ D.carrier, Piola.div (sectionAt (X.innerLayer a δ) t) x = 0 := by
  have hl : InnerRegular D J (X.linear a δ) :=
    .sum fun i => .line (X.line i) (a i) hδ
  have hs : InnerRegular D J (X.second a δ) :=
    .sum fun i => .sum fun j => .linked T (X.quadratic i j) ((a i).second_mem (a j)) hδ
  have ht : InnerRegular D J (X.third a δ) :=
    .sum fun i => .sum fun j => .sum fun l =>
      .linked T (X.cubic i j l) ((a i).third_mem (a j) (a l)) hδ
  have h := (hl.add hs).add (ht.scale (Real.sqrt δ))
  exact ⟨h.smooth,h.quiet,h.div⟩

end NavierStokes.BoundaryDirection
