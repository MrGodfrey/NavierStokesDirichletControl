module

public import NavierStokes.BoundaryLocal.DriftJet
public import NavierStokes.BoundaryLocal.TimeJet
import Mathlib.Tactic.Abel

/-! # Interior elliptic estimates with time derivatives -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong

variable {d : ℕ} {D : Domain d} {B : ℝ → HilbertMap D.VGraph D.Velocity}
    {I : Set ℝ} {t R L : ℝ} {k j : ℕ} {w : ℝ → D.VGraph} {f g : D.Path}

def SobolevJet (D : Domain d) (k j : ℕ) (u : D.Path) (I : Set ℝ) (t R : ℝ) : Prop :=
  ∃ U : ℝ → D.vectorSobolev k, ContDiffOn ℝ ∞ U I ∧
    (∀ s ∈ I, D.vectorSobolevEmbed k (U s) = u s) ∧ JetBound j U t R

def ellipticRhs (D : Domain d) (B : ℝ → HilbertMap D.VGraph D.Velocity)
    (w : ℝ → D.VGraph) (f : D.Path) (t : ℝ) : D.Velocity :=
  f t + (B t (w t) - D.massInclusion (w t)) - D.massInclusion (deriv w t)

theorem LocalForm.stokes [NeZero d]
    (h : LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B I w f)
    (ht : t ∈ I) :
    (D.stokesSolve (ellipticRhs D B w f t)).1 = D.vToDirichlet (w t) := by
  apply D.stokesSolve_of_test
  intro z
  have he := h.equation t ht z
  rw [D.VGraph_inner] at he
  rw [real_inner_comm z.val.snd,real_inner_comm z.val.fst,ellipticRhs,
    show f t + (B t (w t) - D.massInclusion (w t)) - D.massInclusion (deriv w t) =
      f t + B t (w t) - D.massInclusion (deriv w t) - D.massInclusion (w t) by abel,
    inner_sub_right,← show D.massInclusion z = z.val.fst from rfl,← he]
  exact (add_sub_cancel_left _ _).symm

namespace SobolevJet

theorem smooth (h : SobolevJet D k j g I t R) : SmoothOrder D k g I := by
  obtain ⟨U,hU,he,_⟩ := h
  exact ⟨U,hU,he⟩

theorem mono (h : SobolevJet D k j g I t R) (hle : R ≤ L) : SobolevJet D k j g I t L := by
  obtain ⟨U,hU,he,hb⟩ := h
  exact ⟨U,hU,he,hb.mono hle⟩

theorem time {n : ℕ} (h : SobolevJet D k j g I t R) (hle : n ≤ j) :
    SobolevJet D k n g I t R := by
  obtain ⟨U,hU,he,hb⟩ := h
  exact ⟨U,hU,he,hb.lower hle⟩

theorem lower {n : ℕ} (h : SobolevJet D k j g I t R) (hle : n ≤ k)
    (ho : IsOpen I) (ht : t ∈ I) :
    SobolevJet D n j g I t (‖D.vectorSobolevLower hle‖*R) := by
  obtain ⟨U,hU,he,hb⟩ := h
  exact ⟨_,(D.vectorSobolevLower hle).contDiff.comp_contDiffOn hU,
    fun s hs => (D.vectorSobolevLower_apply hle (U s)).trans (he s hs),
    hb.map (hU.contDiffAt (ho.mem_nhds ht)) _⟩

theorem velocity [NeZero d]
    (h : LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B I w f)
    (ht : t ∈ I) (hg : SobolevJet D k j (ellipticRhs D B w f) I t R) :
    SobolevJet D (k+2) j (D.massInclusion ∘ w) I t (‖D.stokesVelocityLift k‖*R) := by
  obtain ⟨U,hU,he,hb⟩ := hg
  refine ⟨_,(D.stokesVelocityLift k).contDiff.comp_contDiffOn hU,fun s hs => ?_,
    hb.map (hU.contDiffAt (h.openSet.mem_nhds ht)) _⟩
  rw [Function.comp_apply,D.stokesVelocityLift_apply,he s hs,h.stokes hs]
  rfl

theorem pressure [NeZero d] (hg : SobolevJet D k j g I t R) (ho : IsOpen I) (ht : t ∈ I) :
    ∃ P : ℝ → D.sobolev (k+1), ContDiffOn ℝ ∞ P I ∧
      (∀ s ∈ I, D.sobolevEmbed (k+1) (P s) = (D.stokesSolve (g s)).2) ∧
      JetBound j P t (‖D.stokesPressureLift k‖*R) := by
  obtain ⟨U,hU,he,hb⟩ := hg
  refine ⟨_,(D.stokesPressureLift k).contDiff.comp_contDiffOn hU,fun s hs => ?_,
    hb.map (hU.contDiffAt (ho.mem_nhds ht)) _⟩
  rw [Function.comp_apply,D.stokesPressureLift_apply,he s hs]

theorem jet (h : SobolevJet D k j g I t R) (ho : IsOpen I) (ht : t ∈ I) :
    JetBound j g t (‖D.vectorSobolevEmbed k‖*R) := by
  obtain ⟨U,hU,he,hb⟩ := h
  refine (hb.map (hU.contDiffAt (ho.mem_nhds ht)) (D.vectorSobolevEmbed k)).congr ?_
  filter_upwards [ho.mem_nhds ht] with s hs using he s hs

end SobolevJet

end NavierStokes.Linear
