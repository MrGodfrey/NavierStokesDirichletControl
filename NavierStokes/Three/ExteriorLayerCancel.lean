module

public import NavierStokes.Three.ExteriorLayerLinear
public import NavierStokes.Layers.OuterProjection
public import NavierStokes.Stress.SmoothCutoff
import Mathlib.Tactic.Linarith

/-! # Tangent projection of a time-dependent oscillatory forcing -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Three

open Domain Stress Layers

structure Cancels (D : Domain 3) (s t : ℝ) (n : ℕ) (u : ℂ) (X : Stress.Osc.Field 3) where
  V : Stress.Osc.Field 3
  q : ℝ → Point 3 → ℝ
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ V.uncurry
  pressure : ContDiff ℝ ∞ q.uncurry
  trig : Layers.Trig g
  primitive : ∀ θ, HasDerivAt g (-Layers.wave n u θ) θ
  split : ∀ τ ∈ Icc s t, ∀ x, X τ x = V τ x + gradient (q τ) x
  sol : ∀ τ, D.SmoothSolenoidal (V τ)
  tangent : ∀ τ, ∀ x ∈ frontier D.carrier, ⟪D.normal x,V τ x⟫ = 0

variable {D : Domain 3} {s t : ℝ} {n : ℕ} {u : ℂ} {X : Stress.Osc.Field 3}

def Cancels.modes (A : Cancels D s t n u X) : FourierSum 3 Unit :=
  ⟨fun _ => A.V,fun _ => A.g,fun _ => A.smooth,fun _ => A.trig⟩

theorem Cancels.eval (A : Cancels D s t n u X) (τ θ : ℝ) (x : Point 3) :
    A.modes.eval τ θ x = A.g θ • A.V τ x := by simp [modes,FourierSum.eval]

theorem cancels (T : D.TubeWidth) (_hst : s < t) (hn : 0 < n) (u : ℂ)
    (hX : ContDiff ℝ ∞ X.uncurry) : Nonempty (Cancels D s t n u X) := by
  obtain ⟨g,hg,_,hp⟩ := (Trig.basic (n : ℤ) (-u)).primitive
  have hd (θ : ℝ) : HasDerivAt g (-wave n u θ) θ := by
    have h := hp θ
    rw [avg_wave_ne (by exact_mod_cast hn.ne'),sub_zero] at h
    simpa [wave] using h
  have hs : Icc 1 (t-s+1) ⊆ Ioo 0 (t-s+2) := by
    intro r hr
    constructor <;> linarith [hr.1,hr.2]
  obtain ⟨K,_,_,hK,χ,hχ,he⟩ := Smooth.cutoff isCompact_Icc isOpen_Ioo hs
  let Y := fun r => χ.val r • X (r+s-1)
  have hy : ContDiff ℝ ∞ Y.uncurry :=
    (χ.regular.comp contDiff_fst).smul (hX.comp
      (((contDiff_fst.add contDiff_const).sub contDiff_const).prodMk contDiff_snd))
  have ha : tsupport Y ⊆ Ioo 0 (t-s+2) :=
    (tsupport_smul_subset_left (f := χ.val) (g := fun r => X (r+s-1))).trans
      (Set.Subset.trans hχ hK)
  obtain ⟨P⟩ := outerProjection T hy ha
  let V := fun τ => P.V (τ-s+1)
  let q := fun τ => P.q (τ-s+1)
  have hm : ContDiff ℝ ∞ (fun p : SpaceTime 3 => (p.1-s+1,p.2)) := by fun_prop
  refine ⟨⟨V,q,g,P.field.comp hm,P.pressure.comp hm,hg,hd,?_,fun _ => P.sol _,
    fun _ => P.tangent _⟩⟩
  intro τ ht x
  have h₁ : χ.val (τ-s+1) = 1 := he _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h := P.split (τ-s+1) x
  rw [show Y (τ-s+1) = X τ by
    unfold Y
    rw [h₁,one_smul,show τ-s+1+s-1 = τ by ring]] at h
  exact h

end NavierStokes.Three
