module

public import NavierStokes.Layers.InnerPressure
import Mathlib.Tactic.Module

/-! # Elimination of the normal component of an arbitrary separated source -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {ε : ℝ} {D : Domain d} (T : D.TubeWidth)
  {A B : VectorSheet d} {a : Flow d} {f : Profile}

theorem tangentPart_add (D : Domain d) (A B : VectorSheet d) :
    tangentPart D (A+B) = tangentPart D A + tangentPart D B := by
  funext t x z θ
  simp only [tangentPart,Pi.add_apply,inner_add_right,add_smul]
  abel

theorem tangentPart_scale (D : Domain d) (a : Flow d) (f : Profile) (t : ℝ) (x : Point d)
    (z θ : ℝ) :
    tangentPart D (fun r y u φ => f u φ • a r y) t x z θ = f z θ • projected D a t x := by
  simp only [tangentPart,projected,real_inner_smul_right,smul_sub,smul_smul]

theorem normal_patch (hA : Inner ε A) :
    ∃ P B, T.ScalarPatch ε P B ∧ OnWall D ε (A+B) (tangentPart D A) := by
  induction hA with
  | @basic a f ha hs hf =>
    let q := fun t x => ⟪T.director x,T.mainWeight (a t) x⟫
    have hq : ContDiff ℝ ∞ q.uncurry :=
      (T.director_smooth.comp contDiff_snd).inner ℝ (T.mainWeight_family ha)
    have hq' : tsupport q ⊆ tsupport (fun t => T.mainWeight (a t)) := by
      apply closure_mono
      intro t ht h
      exact ht (by funext x; simp [q,show T.mainWeight (a t) = 0 from h])
    have hz (t : ℝ) (x : Point d) (hx : x ∉ T.core) : q t x = 0 := by
      simp [q,mainWeight,T.extend_zero (T.mainJet_capped _) hx]
    refine ⟨_,_,T.scalarWave_patch hq (hq'.trans (T.m_support.trans hs)) hz
      hf.radialTail_spec.1,?_⟩
    intro t _ x hx z θ
    rw [tangentPart_scale]
    simp only [Pi.add_apply,hf.radialTail_spec.2,Pi.neg_apply,q,T.director_wall hx,
      T.mainWeight_wall (a t) hx,projected,D.normalExtension_eq hx,inner_neg_left]
    module
  | @add A B h k ih ik =>
    obtain ⟨P,F,hp,hf⟩ := ih
    obtain ⟨Q,G,hq,hg⟩ := ik
    refine ⟨_,_,hp.add hq,?_⟩
    intro t ht x hx z θ
    rw [tangentPart_add]
    simp only [Pi.add_apply]
    have h₁ := hf t ht x hx z θ
    have h₂ := hg t ht x hx z θ
    simp only [Pi.add_apply] at h₁ h₂
    rw [← h₁,← h₂]
    abel

theorem ScalarPatch.gradient_off {T : D.TubeWidth} {P : ScalarRun d} (h : T.ScalarPatch ε P A)
    (δ t : ℝ) {x : Point d} (hx : x ∉ T.core) : gradient (P δ t) x = 0 := by
  have he : P δ t =ᶠ[𝓝 x] fun _ => 0 :=
    (T.core_compact.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => h.off δ t y hy
  simp [gradient,he.fderiv_eq]

end NavierStokes.Domain.TubeWidth
