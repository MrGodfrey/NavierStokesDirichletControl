module

public import NavierStokes.NormalWave.Harmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact harmonic correction and its two scales

The gradient correction is bounded by the small residual norm.
Only the potential and boundary control retain the larger norm.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain MeasureTheory TopologicalSpace

variable {D : Domain d} {K U : Set (Point d)} {I : Set ℝ} {k : ℕ}
  {f v a p F : SpaceTime d → ℝ} {B C t : ℝ}

theorem grad_sub' {g h : Point d → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    gradient (g-h) = fun x => gradient g x - gradient h x := by
  funext x
  rw [gradient,fderiv_sub (hg.differentiable (by simp) x) (hh.differentiable (by simp) x),
    map_sub]
  rfl

theorem lap_sub' {g h : Point d → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (x : Point d) : scalarLap (g-h) x = scalarLap g x - scalarLap h x := by
  unfold scalarLap Piola.div
  rw [grad_sub' hg hh,fderiv_fun_sub ((grad_smooth hg).differentiable (by simp) x)
    ((grad_smooth hh).differentiable (by simp) x),map_sub]

theorem Port.correct [NeZero d] (H : Port D U) (hk : IsCompact K) (hu : U ⊆ K)
    (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), k+1 ≤ n ∧ 1 ≤ C ∧
      ∀ {I : Set ℝ}, IsCompact I →
      ∀ {v f a : SpaceTime d → ℝ}, ContDiff ℝ ∞ v → ContDiff ℝ ∞ f →
        tsupport v ⊆ I ×ˢ K → tsupport f ⊆ I ×ˢ K →
        (∀ t, (∀ y, a (t,y) = 0) → ∀ x, v (t,x) = 0) →
        (∀ t, (∀ y, a (t,y) = 0) → ∀ x, f (t,x) = 0) →
        (∀ t x, x ∈ D.carrier → scalarLap (sectionAt v t) x = f (t,x)) →
        ∀ {B R : ℝ}, 0 ≤ B → B ≤ R → Bounded n f B → Bounded (k+1) v R →
          Nonempty (Harmonic D a k (I ×ˢ K) (C*R) (C*B) v) := by
  obtain ⟨n,C,hk',hC,hc⟩ := H.solve ⟨K,hk⟩ (k+1)
  obtain ⟨A,hA,ha⟩ := flux_bound D k
  obtain ⟨M,hM,hm⟩ := restore_bound H k
  let J := 1+C+A+M
  have hJ : 1 ≤ J := by unfold J; linarith
  have h₁ : 1+C ≤ J := by unfold J; linarith
  have h₂ : M+A ≤ J := by unfold J; linarith
  refine ⟨n,J,hk',hJ,?_⟩
  intro I hi v f a hv hf ht hs hz hw he B R hB hR hb hr
  obtain ⟨P⟩ := hc hf ((hi.prod hk).of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans (prod_mono (subset_univ _) Subset.rfl)) _ hB hb
  have hu' := restore_support H hf hi.isClosed hk.isClosed hu hs
  have h₃ := restore_smooth H hf
  have h₄ := flux_smooth D hv
  have h₅ := hm hf (hb.lower ((Nat.le_succ k).trans hk'))
  have h₆ := ha hv hr
  refine ⟨⟨v - P.v,restore H hf - flux D v,P.v,hv.sub P.smooth,h₃.sub h₄,
    P.smooth,?_,?_,?_,?_,?_,?_,?_,?_,fun t h => P.zero t (hw t h),?_⟩⟩
  · refine closure_minimal ?_ (hi.isClosed.prod hk.isClosed)
    intro z hn
    by_contra hy
    exact hn (by rw [Pi.sub_apply,image_eq_zero_of_notMem_tsupport (fun h => hy (hu' h)),
      image_eq_zero_of_notMem_tsupport (fun h => hy (ht (flux_support D v h))),sub_zero])
  · intro z hz'
    refine (((hr z).lower (Nat.le_succ k)).sub ((P.bound z hz').lower (Nat.le_succ k))
      hv.contDiffAt P.smooth.contDiffAt).mono ?_
    calc
      _ ≤ R + C*R := add_le_add le_rfl (mul_le_mul_of_nonneg_left hR hC)
      _ = (1+C)*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (hB.trans hR)
  · intro z
    refine ((h₅ z).sub (h₆ z) h₃.contDiffAt h₄.contDiffAt).mono ?_
    calc
      _ ≤ M*R + A*R := add_le_add (mul_le_mul_of_nonneg_left hR hM) le_rfl
      _ = (M+A)*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (hB.trans hR)
  · exact fun z h => (P.bound z h).mono (mul_le_mul_of_nonneg_right (by linarith only [h₁]) hB)
  · intro t x hx
    change scalarLap (sectionAt v t - sectionAt P.v t) x = 0
    rw [lap_sub' (section_smooth hv _) (section_smooth P.smooth _),he t x hx]
    exact sub_eq_zero.mpr (P.equation _ _ hx).symm
  · intro t x hx
    change ⟪-D.normal x,gradient (sectionAt v t - sectionAt P.v t) x⟫ = _
    rw [grad_sub' (section_smooth hv _) (section_smooth P.smooth _),inner_neg_left,
      inner_sub_right,Pi.sub_apply,flux_wall hv t hx]
    have w : ⟪D.normal x,gradient (sectionAt P.v t) x⟫ = restore H hf (t,x) := by
      rw [restore,mass_eq]
      exact P.normal _ _ hx
    rw [w,neg_sub]
  · intro t h x
    rw [Pi.sub_apply,restore_zero H hf (hw t h),flux_zero D hv (hz t h),sub_zero]
  · intro t h x hx
    rw [Pi.sub_apply,hz t h x,P.zero t (hw t h) x hx,sub_zero]
  intro t x i
  change gradient (sectionAt v t - sectionAt P.v t) x i = _
  rw [grad_sub' (section_smooth hv _) (section_smooth P.smooth _),PiLp.sub_apply,spatial_eq P.smooth]

end NavierStokes.NormalWave
