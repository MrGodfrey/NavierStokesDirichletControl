module

public import NavierStokes.Layers.SmallWeights
import Mathlib.Tactic.Module

/-! # Separation of a full solenoidal lift into two physical pulses -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

open Layers

variable {d : ℕ} {D : Domain d} {b : Point d → Point d} {f : Profile}

def TailProfile.separated (hb : ContDiff ℝ ∞ b)
    (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y,b y⟫ = 0)
    (hf : Cell f) (θ : ℝ) : D.TailProfile where
  field z y := f z θ • b y
  tail z y := radialTail f z θ • b y
  smooth := ((hf.radial θ).comp contDiff_fst).smul (hb.comp contDiff_snd)
  regular := ((hf.radialTail_spec.1.radial θ).comp contDiff_fst).smul (hb.comp contDiff_snd)
  tangent _ _ y hy := by rw [real_inner_smul_right,ht _ hy,mul_zero]
  tail_tangent _ _ y hy := by rw [real_inner_smul_right,ht _ hy,mul_zero]
  radial z _ y _ := by
    have h := ((hf.radialTail_spec.1.radial θ).differentiable (by simp) z).hasDerivAt
    change HasDerivAt _ (dz (radialTail f) z θ) z at h
    rw [hf.radialTail_spec.2,Pi.neg_apply,Pi.neg_apply] at h
    rw [← neg_smul]
    exact h.smul_const _

namespace TubeWidth

variable (T : D.TubeWidth) {δ : ℝ} {x : Point d}

def pulse (δ : ℝ) (b : Point d → Point d) (f : Profile) (θ : ℝ) (x : Point d) :=
  f (T.depth x / δ) θ • b x

def packet (δ : ℝ) (b : Point d → Point d) (f : Profile) (θ : ℝ) (x : Point d) :=
  T.pulse δ (T.mainWeight b) f θ x +
    δ • T.pulse δ (T.tailWeight b) (radialTail f) θ x

theorem packet_eq (hδ : 0 < δ) (hb : ContDiff ℝ ∞ b)
    (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y,b y⟫ = 0)
    (hf : Cell f) (θ : ℝ) :
    T.packet δ b f θ = T.solenoidal (TailProfile.separated hb ht hf θ) δ := by
  funext x
  by_cases hx : x ∈ T.tube
  · rw [packet,pulse,pulse,mainWeight,tailWeight,solenoidal,
      (T.extend_eq _ hx).self_of_nhds,(T.extend_eq _ hx).self_of_nhds,
      (T.extend_eq _ hx).self_of_nhds]
    simp only [layer,sample,zero_add,scaled,combine,TailProfile.scaleField,TailProfile.scaleNormal,
      smul_smul,truncate,TailProfile.separated,TailProfile.Q,mainJet,tailJet,
      mul_div_cancel₀ _ hδ.ne']
    rw [D.surfaceDiv_smul _ (hb.differentiable (by simp) (T.foot x))]
    simp only [map_add,map_sub,map_smul]
    module
  · simp [packet,pulse,mainWeight,tailWeight,solenoidal,extend,hx]

theorem packet_div (hδ : 0 < δ) (hb : ContDiff ℝ ∞ b)
    (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y,b y⟫ = 0)
    (hf : Cell f) (θ : ℝ) (hx : x ∈ D.carrier) :
    Piola.div (T.packet δ b f θ) x = 0 := by
  rw [T.packet_eq hδ hb ht hf,T.solenoidal_div _ hδ hx]

theorem packet_wall (δ : ℝ) (b : Point d → Point d) (f : Profile) (θ : ℝ)
    (hx : x ∈ frontier D.carrier) :
    T.packet δ b f θ x = f 0 θ • b x +
      (δ * radialTail f 0 θ * D.surfaceDiv b x) • T.inward x := by
  simp only [packet,pulse,T.mainWeight_wall _ hx,T.tailWeight_wall _ hx,
    T.depth_wall hx,zero_div,smul_smul,mul_assoc]

end TubeWidth
end NavierStokes.Domain
