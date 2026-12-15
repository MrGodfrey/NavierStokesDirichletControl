module

public import NavierStokes.BoundaryLocal.BodyJet
public import NavierStokes.BoundaryLocal.JointJet
public import NavierStokes.Stokes.NormalEquation

/-! # All interior orders for a forced physical linearization -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong Pressure

variable {d : ℕ} [NeZero d] {D : Domain d} {B : ℝ → HilbertMap D.VGraph D.Velocity}
    {w : ℝ → D.VGraph} {a b : ℝ} {f : D.Path} {F : SpaceTime d → Point d}

theorem LocalForm.orders
    (h : LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B (Ioo a b) w f)
    (hB : ContDiff ℝ ∞ B) (hl : ∀ k, DriftLift D k B)
    (hf : ∀ k, SmoothOrder D k f (Ioo a b)) :
    (∀ k, SmoothOrder D k (D.massInclusion ∘ w) (Ioo a b)) ∧
      ∀ k, SmoothOrder D k (ellipticRhs D B w f) (Ioo a b) := by
  have hv {k} (hg : SmoothOrder D k (ellipticRhs D B w f) (Ioo a b)) :
      SmoothOrder D (k+2) (D.massInclusion ∘ w) (Ioo a b) := by
    obtain ⟨U,hU,he⟩ := hg
    refine ⟨_,(D.stokesVelocityLift k).contDiff.comp_contDiffOn hU,fun s hs => ?_⟩
    rw [Function.comp_apply,D.stokesVelocityLift_apply,he s hs,h.stokes hs]
    rfl
  have hg (k) : SmoothOrder D k (ellipticRhs D B w f) (Ioo a b) := by
    induction k with
    | zero =>
      have hd := h.state.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
      have hm := D.massInclusion.contDiff (𝕜 := ℝ) (n := ∞)
      have hs := (h.source.add ((hB.contDiffOn.clm_apply h.state).sub
        (hm.comp_contDiffOn h.state))).sub (hm.comp_contDiffOn hd)
      exact ⟨_,D.vectorSobolev0.contDiff.comp_contDiffOn hs,fun t _ => D.vectorSobolev0_apply _⟩
    | succ k ih =>
      obtain ⟨A,hA,ha⟩ := hl k
      obtain ⟨U,hU,hu⟩ := hv ih
      obtain ⟨Z,hZ,hz⟩ := ((hv ih).mono (Nat.le_succ (k+1))).derivative isOpen_Ioo
      obtain ⟨G,hG,hg⟩ := hf (k+1)
      refine ⟨_,(hG.add (hA.contDiffOn.clm_apply hU)).sub hZ,fun t ht => ?_⟩
      have hd := ((h.state.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
      change D.vectorSobolevEmbed (k+1) (G t + A t (U t) - Z t) = _
      rw [map_sub,map_add,hg t ht,ha _ _ _ (hu t ht),hz t ht,
        (D.massInclusion.hasFDerivAt.comp_hasDerivAt t hd).deriv]
      rfl
  exact ⟨fun k => (hv (hg k)).mono (by omega),hg⟩

theorem LocalForm.body_orders {M : ℕ → ℕ → ℝ} {hF : ContDiff ℝ ∞ F}
    (h : LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B (Ioo a b) w
      (bodySlice D hF.continuous))
    (hB : DriftJet D B (Ioo a b) M) :
    (∀ k, SmoothOrder D k (D.massInclusion ∘ w) (Ioo a b)) ∧
      ∀ k, SmoothOrder D k (ellipticRhs D B w (bodySlice D hF.continuous)) (Ioo a b) := by
  apply h.orders hB.smooth
  · intro k
    obtain ⟨A,hA,_,he⟩ := hB.lift k
    exact ⟨A,hA,he⟩
  intro k
  exact ⟨bodySobolev D hF k,(bodySobolev_smooth D hF k).contDiffOn,
    fun s _ => bodySobolev_apply D hF k s⟩

end NavierStokes.Linear
