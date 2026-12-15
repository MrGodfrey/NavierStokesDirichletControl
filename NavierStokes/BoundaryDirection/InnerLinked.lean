module

public import NavierStokes.BoundaryDirection.InnerPacket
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


namespace InnerControl

theorem small (h : InnerControl D δ c H F) (hδ : 0 < δ) (hH : 0 ≤ H)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : InnerControl D δ c H (a • F) :=
  (h.scale ha).mono hδ (mul_le_of_le_one_left hH ha')

def Pair (T : D.TubeWidth) (f : Profile) (p : ℝ × ℝ) : Prop :=
  ∀ {J : Set ℝ} {k : ℕ} {L B : ℝ} {F : SpaceTime d → Point d},
    3 ≤ k → 0 ≤ B → L ≤ B → ∀ X : Linked D J k L F, ∀ δ ∈ Ioc (0:ℝ) 1,
      InnerControl D δ p.2 (2*(p.1*B)) (X.closed T f δ)

theorem pair (T : D.TubeWidth) (hf : Cell f) : ∀ᶠ p in rates, Pair T f p := by
  filter_upwards [rates_large 0,single T hf,single T (hf.radialTail_spec.1.section_trig 0).vent_mem]
    with p hp h g
  intro J k L B F hk hB hl X δ hδ
  have h₁ := h hB ((X.main.lower hk).mono hl) δ hδ
  have h₂ := g hB ((X.repair.lower hk).mono hl) δ hδ
  rw [two_mul]
  exact h₁.add (h₂.small hδ.1 (mul_nonneg hp hB) hδ.1.le hδ.2)

def Line (T : D.TubeWidth) (a : Tone) (p : ℝ × ℝ) : Prop :=
  ∀ {J : Set ℝ} {K : Set (Point d)} {k : ℕ} {B : ℝ} {U : SpaceTime d → Point d}
    {w : Driver D J K}, 3 ≤ k → 0 ≤ B → ∀ X : LinearBlock T k B U w, ∀ δ ∈ Ioc (0:ℝ) 1,
      InnerControl D δ p.2 (7*(p.1*B)*(Real.sqrt δ)⁻¹) (X.layer a δ)

theorem line (T : D.TubeWidth) (a : Tone) : ∀ᶠ p in rates, Line T a p := by
  filter_upwards [rates_large 0,single T a.first_mem,pair T a.first_mem.resonant_mem,
    pair T a.tail.first_mem,single T a.primitive_trig.vent_mem,
    single T a.tail.primitive_trig.vent_mem] with p hp hm hg hb h₁ h₂
  intro J K k B U w hk hB X δ hδ
  have hu := hm hB (X.main.main.lower hk) δ hδ
  have hv := (hg hk hB le_rfl X.geometry δ hδ).add (hb hk hB le_rfl X.boundary δ hδ)
  have h₃ := h₁ hB ((LinearBlock.tangent X.first).lower hk) δ hδ
  have h₄ := h₂ hB ((LinearBlock.tangent X.second).lower hk) δ hδ
  have hP := mul_nonneg hp hB
  have hw := h₃.add (h₄.small hδ.1 hP hδ.1.le hδ.2)
  have hs := Real.sqrt_pos.mpr hδ.1
  have ht : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ.2
  apply (((hu.scale (inv_nonneg.mpr hs.le)).add
    (hv.small hδ.1 (by positivity) hs.le ht)).add
    (hw.small hδ.1 (by positivity) (mul_nonneg hδ.1.le hs.le)
      ((mul_le_of_le_one_left hs.le hδ.2).trans ht))).mono hδ.1
  have hq := le_mul_of_one_le_right hP ((one_le_inv₀ hs).mpr ht)
  linarith

end InnerControl

end NavierStokes.BoundaryDirection
