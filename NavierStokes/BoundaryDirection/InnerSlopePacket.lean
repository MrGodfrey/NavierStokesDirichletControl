module

public import NavierStokes.BoundaryDirection.InnerSlope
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
    {I : Set ℝ} {s : T.Sample I} {V W : Point d} {p : ℝ × ℝ}


namespace InnerSlope

def leading (s : T.Sample I) (F : SpaceTime d → Point d) (f : Profile) :=
  dz f s.z s.angle • T.mainWeight (sectionAt F s.t) s.x

def Single (T : D.TubeWidth) (f : Profile) (p : ℝ × ℝ) : Prop :=
  ∀ {J : Set ℝ} {k : ℕ} {B : ℝ} {F : SpaceTime d → Point d},
    3 ≤ k → 0 ≤ B → Tangent D J k F B → ∀ {I : Set ℝ} (s : T.Sample I),
      InnerSlope s (packet T F f s.δ) (leading s F f) (major p s.z*B)

theorem single (T : D.TubeWidth) (hf : Cell f) : ∀ᶠ p in rates, Single T f p := by
  obtain ⟨C,c,hC,hc,h⟩ := T.moving_ordered_bound hf
  filter_upwards [rates_large C,rates_small hc] with p hp hq
  intro J k B F hk hB ha I s
  obtain ⟨hu,hn,hd,hv,he⟩ := h (A := sectionAt F) ha.smooth hB
    (ha.lower (by omega : 2 ≤ k)).bound ha.tangent s
  have hm : C*B*Real.exp (-c*s.z) ≤ major p s.z*B := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (major_mono (a := (C,c)) s.zpos.le hC hp hq) hB
  refine ⟨(packet_active T ha hf _).1,hv.trans hm,hu.trans hm,?_,?_⟩
  · rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le),Real.norm_eq_abs] at hn
    exact (inv_mul_le_iff₀ s.pos).mp (hn.trans hm) |>.trans (mul_comm _ _).le
  intro w
  change ‖fderiv ℝ (T.moving (sectionAt F) f s.δ s.t) s.x w - _‖ ≤ _
  rw [he,leading,add_sub_cancel_right]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (hd.trans hm) (norm_nonneg _))

def Pair (T : D.TubeWidth) (f : Profile) (p : ℝ × ℝ) : Prop :=
  ∀ {J : Set ℝ} {k : ℕ} {L B : ℝ} {F : SpaceTime d → Point d},
    3 ≤ k → 0 ≤ B → L ≤ B → ∀ X : Linked D J k L F, ∀ {I : Set ℝ} (s : T.Sample I),
      InnerSlope s (X.closed T f s.δ) (leading s F f) (3*(major p s.z*B))

theorem pair (T : D.TubeWidth) (hf : Cell f) : ∀ᶠ p in rates, Pair T f p := by
  filter_upwards [single T hf,single T (hf.radialTail_spec.1.section_trig 0).vent_mem]
    with p h g
  intro J k L B F hk hB hl X I s
  have h₁ := h hk hB (X.main.mono hl) s
  have h₂ := g hk hB (X.repair.mono hl) s
  have h₃ := h₁.add (h₂.reset.scale s.pos.le)
  rw [smul_zero,add_zero] at h₃
  apply h₃.mono
  have := s.pos
  exact le_of_eq (by field_simp; ring)

def Line (T : D.TubeWidth) (a : Tone) (p : ℝ × ℝ) : Prop :=
  ∀ {J : Set ℝ} {K : Set (Point d)} {k : ℕ} {B : ℝ} {U : SpaceTime d → Point d}
    {w : Driver D J K}, 3 ≤ k → 0 ≤ B → ∀ X : LinearBlock T k B U w,
      ∀ {I : Set ℝ} (s : T.Sample I), InnerSlope s (X.layer a s.δ)
        ((Real.sqrt s.δ)⁻¹ • leading s w.layer.uncurry a.first)
        (17*(major p s.z*B)*(Real.sqrt s.δ)⁻¹)

theorem attenuate (h : InnerSlope s F V H) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ Real.sqrt s.δ) :
    InnerSlope s (a • F) 0 (2*H*(Real.sqrt s.δ)⁻¹) := by
  have h' := h.reset.scale ha
  rw [smul_zero] at h'
  apply h'.mono
  have hu := (norm_nonneg _).trans h.slope
  have hd := s.pos
  have hs := Real.sqrt_pos.mpr hd
  apply (mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*H*s.δ⁻¹ by positivity)).trans
  exact le_of_eq (by field_simp; rw [Real.sq_sqrt hd.le,mul_comm])

theorem line (T : D.TubeWidth) (a : Tone) : ∀ᶠ p in rates, Line T a p := by
  filter_upwards [single T a.first_mem,pair T a.first_mem.resonant_mem,
    pair T a.tail.first_mem,single T a.primitive_trig.vent_mem,
    single T a.tail.primitive_trig.vent_mem] with p hm hg hb h₁ h₂
  intro J K k B U w hk hB X I s
  have hu := hm hk hB X.main.main s
  have hv := (hg hk hB le_rfl X.geometry s).add (hb hk hB le_rfl X.boundary s)
  have h₃ := h₁ hk hB (LinearBlock.tangent X.first) s
  have h₄ := h₂ hk hB (LinearBlock.tangent X.second) s
  have hw := h₃.add ((h₄.scale s.pos.le).mono (mul_le_of_le_one_left
    ((norm_nonneg _).trans h₄.slope) s.small))
  have hs := Real.sqrt_nonneg s.δ
  have hl := ((hu.scale (inv_nonneg.mpr hs)).add (hv.attenuate hs le_rfl)).add
    (hw.attenuate (mul_nonneg s.pos.le hs) (mul_le_of_le_one_left hs s.small))
  rw [add_zero,add_zero] at hl
  exact hl.mono (le_of_eq (by ring))

end InnerSlope

end NavierStokes.BoundaryDirection
