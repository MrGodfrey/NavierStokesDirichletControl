module

public import NavierStokes.Spaces.HighEstimate

/-!
# Tangential jets on the wall

Project each coordinate direction to the tangent hyperplane, using the
smooth extension of the normal to differentiate the resulting fields.
Record all ordered tangential derivatives through order k, with the
maximum of the boundary supremum norms.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Distributions Topology ContDiff BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def wallAxis (i : Fin d) (x : Point d) : Point d :=
  axis i - D.normalExtension x i • D.normalExtension x

theorem wallAxis_smooth (i : Fin d) : ContDiff ℝ ∞ (D.wallAxis i) :=
  contDiff_const.sub ((Stress.Smooth.regular (High.normal D i)).smul D.normalExtension_smooth)

theorem wallAxis_tangent (i : Fin d) {x : Point d} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,D.wallAxis i x⟫ = 0 := by
  rw [wallAxis,D.normalExtension_eq hx,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,D.normal_unit hx,one_pow,mul_one,axis,
    EuclideanSpace.inner_single_right]
  simp

def wallDiff (i : Fin d) (f : Point d → ℝ) (x : Point d) : ℝ :=
  fderivWithin ℝ f (closure D.carrier) x (D.wallAxis i x)

def wallWord : List (Fin d) → (Point d → ℝ) → Point d → ℝ
  | [], f => f
  | i::l, f => wallWord l (D.wallDiff i f)

abbrev WallJetSpace (k : ℕ) := High.Words d k → (↥(frontier D.carrier) →ᵇ ℝ)

variable {D} {f g : Point d → ℝ}

theorem wallDiff_smooth (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) (i : Fin d) :
    ContDiffOn ℝ ∞ (D.wallDiff i f) (closure D.carrier) :=
  (hf.fderivWithin D.uniqueDiffOn_closure (by simp)).clm_apply (D.wallAxis_smooth i).contDiffOn

theorem wallWord_smooth (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) (l : List (Fin d)) :
    ContDiffOn ℝ ∞ (D.wallWord l f) (closure D.carrier) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (wallDiff_smooth hf i)

def wallJets (D : Domain d) (k : ℕ) (f : Point d → ℝ) : D.WallJetSpace k := by
  classical
  have : CompactSpace (frontier D.carrier) := isCompact_iff_compactSpace.mp D.compact_boundary
  by_cases hf : ContDiffOn ℝ ∞ f (closure D.carrier)
  · exact fun l => BoundedContinuousFunction.mkOfCompact ⟨fun x => D.wallWord l.val f x,
      ((wallWord_smooth hf l.val).continuousOn.mono frontier_subset_closure).domRestrict⟩
  · exact 0

theorem wallJets_apply (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) (k : ℕ)
    (l : High.Words d k) (x : frontier D.carrier) :
    D.wallJets k f l x = D.wallWord l.val f x := by
  simp [wallJets,hf]
  rfl

theorem wallWord_congr (h : EqOn f g (closure D.carrier)) (l : List (Fin d)) :
    EqOn (D.wallWord l f) (D.wallWord l g) (closure D.carrier) := by
  induction l generalizing f g with
  | nil => exact h
  | cons i l ih =>
    apply ih
    intro x hx
    rw [wallDiff,wallDiff,fderivWithin_congr' h hx]

theorem wallWord_add (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (hg : ContDiffOn ℝ ∞ g (closure D.carrier)) (l : List (Fin d)) :
    EqOn (D.wallWord l (f+g)) (D.wallWord l f + D.wallWord l g) (closure D.carrier) := by
  induction l generalizing f g with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    have he : EqOn (D.wallDiff i (f+g)) (D.wallDiff i f + D.wallDiff i g)
        (closure D.carrier) := by
      intro x hx
      simp only [wallDiff,Pi.add_apply,fderivWithin_add (D.uniqueDiffOn_closure x hx)
        (hf.differentiableOn (by simp) x hx) (hg.differentiableOn (by simp) x hx),add_apply]
    exact (wallWord_congr he l).trans (ih (wallDiff_smooth hf i) (wallDiff_smooth hg i))

theorem wallJets_add (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (hg : ContDiffOn ℝ ∞ g (closure D.carrier)) (k : ℕ) :
    D.wallJets k (f+g) = D.wallJets k f + D.wallJets k g := by
  ext l x
  rw [Pi.add_apply,add_apply,wallJets_apply (f := f+g) (hf.add hg),
    wallJets_apply hf,wallJets_apply hg]
  exact wallWord_add hf hg l.val (frontier_subset_closure x.property)

theorem wallWord_smul (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (c : ℝ) (l : List (Fin d)) :
    EqOn (D.wallWord l (c • f)) (c • D.wallWord l f) (closure D.carrier) := by
  induction l generalizing f with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    have he : EqOn (D.wallDiff i (c • f)) (c • D.wallDiff i f) (closure D.carrier) := by
      intro x hx
      simp only [wallDiff,Pi.smul_apply,fderivWithin_const_smul (D.uniqueDiffOn_closure x hx)
        (hf.differentiableOn (by simp) x hx),smul_apply]
    exact (wallWord_congr he l).trans (ih (wallDiff_smooth hf i))

theorem wallJets_smul (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) (c : ℝ) (k : ℕ) :
    D.wallJets k (c • f) = c • D.wallJets k f := by
  ext l x
  rw [Pi.smul_apply,smul_apply,wallJets_apply (f := c • f) (contDiffOn_const.smul hf),
    wallJets_apply hf]
  exact wallWord_smul hf c l.val (frontier_subset_closure x.property)

end NavierStokes.Domain
