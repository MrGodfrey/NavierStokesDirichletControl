module

public import NavierStokes.Layers.FourierSource
import Mathlib.Tactic.Ring

/-! # Linear response operators for finite profiles

A solution selector is fixed once for all amplitudes. Algebraic extension outside
the admissible class lets the operators commute with arbitrary finite physical
linear combinations without carrying proof arguments.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace NavierStokes.Layers

theorem linear_selector {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : X → Y → Prop) (h0 : P 0 0)
    (ha : ∀ {x y u v}, P x y → P u v → P (x+u) (y+v))
    (hs : ∀ (r : ℝ) {x y}, P x y → P (r • x) (r • y)) :
    ∃ L : X →ₗ[ℝ] Y, ∀ x, (∃ y, P x y) → P x (L x) := by
  let G : Submodule ℝ (X × Y) := {
    carrier := {z | P z.1 z.2}
    zero_mem' := h0
    add_mem' := fun h k => ha h k
    smul_mem' := fun r _ h => hs r h }
  let A : G →ₗ[ℝ] X := (LinearMap.fst ℝ X Y).comp G.subtype
  obtain ⟨J,hJ⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨x,u,rfl⟩; exact ⟨u,rfl⟩))
  let B := ((LinearMap.snd ℝ X Y).comp G.subtype).comp J
  obtain ⟨L,hL⟩ := B.exists_extend
  refine ⟨L,?_⟩
  rintro x ⟨y,hy⟩
  let u : A.range := ⟨x,⟨⟨(x,y),hy⟩,rfl⟩⟩
  have he : (J u).val.1 = x := congrArg Subtype.val (LinearMap.congr_fun hJ u)
  have hf : L x = (J u).val.2 := LinearMap.congr_fun hL u
  rw [hf,← he]
  exact (J u).property

abbrev Profile := ℝ → ℝ → ℝ
abbrev Osc := ℝ → ℝ

variable {f g : Profile} {a : Osc}

theorem dz_scale (hf : Cell f) (r : ℝ) : dz (r • f) = r • dz f := by
  funext z θ
  exact deriv_const_mul r ((hf.radial θ).differentiable (by simp) z)

theorem heat_scale (hf : Cell f) (r : ℝ) (z θ : ℝ) :
    heat (r • f) z θ = r * heat f z θ := by
  change deriv (r • f z) θ - dz (dz (r • f)) z θ = _
  rw [dz_scale hf,dz_scale hf.dz_mem,deriv_const_smul r
    ((hf.section_trig z).smooth.differentiable (by simp) θ),heat,mul_sub]
  rfl

theorem cell_response_exists :
    ∃ L : Profile →ₗ[ℝ] Profile, ∀ f, Cell f →
      Cell (L f) ∧ ∀ z θ, heat (L f) z θ = -f z θ := by
  let P (f g : Profile) := Cell g ∧ ∀ z θ, heat g z θ = -f z θ
  have hz : P 0 0 := ⟨.zero,by simp [heat]⟩
  have ha {f g u v} (h : P f g) (k : P u v) : P (f+u) (g+v) := by
    refine ⟨h.1.add k.1,fun z θ => ?_⟩
    exact (heat_add h.1 k.1 z θ).trans (by rw [h.2,k.2]; simp [add_comm])
  have hs (r : ℝ) {f g} (h : P f g) : P (r • f) (r • g) := by
    refine ⟨h.1.scale r,fun z θ => ?_⟩
    rw [heat_scale h.1,h.2]
    simp
  obtain ⟨L,hL⟩ := linear_selector P hz ha hs
  refine ⟨L,fun f hf => hL f ?_⟩
  obtain ⟨g,hg,he,_⟩ := hf.particular
  exact ⟨g,hg,he⟩

theorem wall_response_exists :
    ∃ L : Osc →ₗ[ℝ] Profile, ∀ a, Trig a →
      Cell (L a) ∧ (∀ z θ, heat (L a) z θ = 0) ∧ ∀ θ, L a 0 θ = a θ - avg a := by
  let P (a : Osc) (g : Profile) := Trig a ∧ Cell g ∧ (∀ z θ, heat g z θ = 0) ∧
    ∀ θ, g 0 θ = a θ - avg a
  have hz : P 0 0 := ⟨.const 0,.zero,by simp [heat],by simp [avg]⟩
  have ha {a g b v} (h : P a g) (k : P b v) : P (a+b) (g+v) := by
    refine ⟨h.1.add k.1,h.2.1.add k.2.1,fun z θ => ?_,fun θ => ?_⟩
    · exact (heat_add h.2.1 k.2.1 z θ).trans (by rw [h.2.2.1,k.2.2.1,add_zero])
    · change g 0 θ + v 0 θ = a θ + b θ - avg (fun θ => a θ + b θ)
      rw [avg_add h.1.smooth.continuous k.1.smooth.continuous,h.2.2.2,k.2.2.2]
      ring
  have hs (r : ℝ) {a g} (h : P a g) : P (r • a) (r • g) := by
    refine ⟨h.1.scale r,h.2.1.scale r,fun z θ => ?_,fun θ => ?_⟩
    · rw [heat_scale h.2.1,h.2.2.1,mul_zero]
    · change r * g 0 θ = r * a θ - avg (fun θ => r * a θ)
      rw [avg_mul,h.2.2.2,mul_sub]
  obtain ⟨L,hL⟩ := linear_selector P hz ha hs
  refine ⟨L,fun a ha => (hL a ?_).2⟩
  obtain ⟨g,hg⟩ := ha.homogeneous
  exact ⟨g,ha,hg⟩

def sourceResponse := Classical.choose cell_response_exists
def wallResponse := Classical.choose wall_response_exists

theorem Cell.source (hf : Cell f) :
    Cell (sourceResponse f) ∧ ∀ z θ, heat (sourceResponse f) z θ = -f z θ :=
  Classical.choose_spec cell_response_exists f hf

theorem Trig.wall (ha : Trig a) :
    Cell (wallResponse a) ∧ (∀ z θ, heat (wallResponse a) z θ = 0) ∧
      ∀ θ, wallResponse a 0 θ = a θ - avg a :=
  Classical.choose_spec wall_response_exists a ha

def solve (f : Profile) (a : Osc) : Profile :=
  sourceResponse f + wallResponse (a - sourceResponse f 0)

theorem solve_spec (hf : Cell f) (ha : Trig a) :
    Cell (solve f a) ∧ (∀ z θ, heat (solve f a) z θ = -f z θ) ∧
      ∀ θ, solve f a 0 θ = a θ - avg a + avg (sourceResponse f 0) := by
  have ht := hf.source.1.section_trig 0
  obtain ⟨hw,he,h0⟩ := (ha.sub ht).wall
  refine ⟨hf.source.1.add hw,fun z θ => ?_,fun θ => ?_⟩
  · exact (heat_add hf.source.1 hw z θ).trans (by rw [hf.source.2,he,add_zero])
  · change sourceResponse f 0 θ + wallResponse (fun θ => a θ - sourceResponse f 0 θ) 0 θ = _
    rw [h0,avg_sub ha.smooth.continuous ht.smooth.continuous]
    ring

theorem Cell.moment (hf : Cell f) : Moment f (avg (sourceResponse f 0)) := by
  simpa only [hf.source.2,neg_neg] using hf.source.1.heat_moment

end NavierStokes.Layers
