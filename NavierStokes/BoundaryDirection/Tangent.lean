module

public import NavierStokes.BoundaryDirection.WaveJets
public import NavierStokes.NormalOuter.Projection
public import NavierStokes.Layers.QuantWeights
public import NavierStokes.Layers.SmallVent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tangential coefficients of the separated boundary layers -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k n : ℕ} {A B M : ℝ}
  {F G U : SpaceTime d → Point d} {u : SpaceTime d → ℝ}

structure Tangent (D : Domain d) (J : Set ℝ) (k : ℕ)
    (F : SpaceTime d → Point d) (B : ℝ) : Prop extends Active D J k F B where
  tangent : ∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,F (t,x)⟫ = 0

def along (D : Domain d) (F : SpaceTime d → Point d) (z : SpaceTime d) :=
  project (D.normalExtension z.2) (F z)

def inward (D : Domain d) (U : SpaceTime d → Point d) (z : SpaceTime d) :=
  ⟪-D.normalExtension z.2,U z⟫

theorem along_bound (D : Domain d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {F : SpaceTime d → Point d} {B : ℝ},
      Active D J k F B → Tangent D J k (along D F) (C*B) := by
  obtain ⟨P,hP,hp⟩ := static_jets D.compact_closure (project_smooth D) k
  refine ⟨2^k*P,by positivity,?_⟩
  intro J F B h
  refine ⟨h.apply (L := fun z => project (D.normalExtension z.2))
    ⟨(project_smooth D).comp contDiff_snd,hp⟩,?_⟩
  intro t x hx
  simp only [along,project_apply,D.normalExtension_eq hx,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,D.normal_unit hx,one_pow,mul_one,sub_self]

theorem inward_smooth (D : Domain d) (h : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (inward D U) :=
  ((D.normalExtension_smooth.comp contDiff_snd).neg).inner ℝ h

theorem inward_bound (D : Domain d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : SpaceTime d → Point d} {M : ℝ} {p : SpaceTime d},
      ContDiff ℝ ∞ U → p.2 ∈ closure D.carrier → JetBound k U p M →
      JetBound k (inward D U) p (C*M) := by
  obtain ⟨P,hP,hp⟩ := static_jets D.compact_closure D.normalExtension_smooth.neg k
  let L := innerSL ℝ (E := Point d)
  refine ⟨‖L‖*(2^k*P),by positivity,?_⟩
  intro U M p hu hx hj
  rw [mul_assoc]
  exact (hp p hx).bilinear hj (D.normalExtension_smooth.neg.comp contDiff_snd).contDiffOn
    hu.contDiffOn isOpen_univ (mem_univ _) L

def factor (d k : ℕ) := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)‖ * 2^k

theorem factor_nonneg (d k : ℕ) : 0 ≤ factor d k := by unfold factor;positivity

namespace Tangent

theorem lower (h : Tangent D J k F B) (hn : n ≤ k) : Tangent D J n F B :=
  ⟨h.toActive.lower hn,h.tangent⟩

theorem mono (h : Tangent D J k F A) (hle : A ≤ B) : Tangent D J k F B :=
  ⟨h.toActive.mono hle,h.tangent⟩

theorem sub (h : Tangent D J k F A) (w : Tangent D J k G B) :
    Tangent D J k (fun z => F z - G z) (A+B) := by
  refine ⟨⟨h.toEnvelope.sub w.toEnvelope,fun t ht x hx => ?_⟩,fun t x hx => ?_⟩
  · rw [h.off t ht x hx,w.off t ht x hx,sub_zero]
  rw [inner_sub_right,h.tangent t x hx,w.tangent t x hx,sub_zero]

theorem weight (h : Tangent D J k F B) (w : Active D J k u A) :
    Tangent D J k (fun z => u z • F z) (factor d k*A*B) := by
  refine ⟨(w.weight h.toEnvelope).mono (le_of_eq (by unfold factor;ring)),?_⟩
  intro t x hx
  rw [real_inner_smul_right,h.tangent t x hx,mul_zero]

theorem inward_weight (D : Domain d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {U F : SpaceTime d → Point d} {M B : ℝ},
      IsCompact J → ContDiff ℝ ∞ U → 0 ≤ M → BoundOn D J k U M → 0 ≤ B →
      Tangent D J k F B → Tangent D J k (fun z => inward D U z • F z) (C*M*B) := by
  obtain ⟨P,hP,hp⟩ := inward_bound D k
  have hfac := factor_nonneg d k
  refine ⟨factor d k*P,by positivity,?_⟩
  intro J U F M B hJ hu hM hm hB hf
  have hs := (inward_smooth D hu).smul hf.smooth
  have ho : Quiet D J (fun z => inward D U z • F z) :=
    fun t ht x hx => by simp only [hf.off t ht x hx,smul_zero]
  refine ⟨⟨⟨hs,?_⟩,ho⟩,fun t x hx => by rw [real_inner_smul_right,hf.tangent t x hx,mul_zero]⟩
  intro p hx
  by_cases ht : p.1 ∈ J
  · exact ((hp hu hx (hm _ ht _ hx)).bilinear (hf.bound p hx)
      (inward_smooth D hu).contDiffOn hf.smooth.contDiffOn isOpen_univ (mem_univ _)
      (ContinuousLinearMap.lsmul ℝ ℝ)).mono (le_of_eq (by unfold factor;ring))
  exact (jet_outside hs hJ ho ht hx).mono (by positivity)

theorem bend_bound (T : D.TubeWidth) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {F : SpaceTime d → Point d} {B : ℝ},
      0 ≤ B → Tangent D J (k+1) F B →
      Tangent D J k (T.bend (sectionAt F)).uncurry (C*B) := by
  obtain ⟨C,hC,h⟩ := T.bend_bound k
  refine ⟨C,hC,?_⟩
  intro J F B hB hf
  refine ⟨⟨⟨T.bend_smooth (A := sectionAt F) hf.smooth,
    h (A := sectionAt F) hf.smooth hB hf.bound⟩,?_⟩,
    T.bend_tangent (A := sectionAt F) hf.smooth hf.tangent⟩
  intro t ht x _
  have hz : EqOn (sectionAt F t) 0 (closure D.carrier) := fun _ hx => hf.off t ht _ hx
  have hw := (TubeWidth.weight_vanish (T := T) (section_smooth hf.smooth t) hz).1
  simp [Function.uncurry,TubeWidth.bend,TubeWidth.curvature,hw]

end Tangent
end NavierStokes.BoundaryDirection
