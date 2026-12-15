module

public import NavierStokes.Potential.MotionResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform velocity and residual estimates after the wall correction -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain.ReturnMotion.Material

variable {d : ℕ} [NeZero d] {D : Domain d} {B C K : Set (Point d)} {M : D.ReturnMotion B C K}
  {w₀ w : Point d → Point d} (P : M.Material w₀ w) {φ : ℝ → Point d → ℝ}
  {ε κ : ℝ} (T : D.TubeWidth) (A : D.SlipFamily B (Ioo 0 ε) κ)

theorem corrected_bound {a b : ℝ} (hb : 0 ≤ b)
    (hε : 0 < ε) (hε' : ε ≤ 1) {t : ℝ}
    (hu : D.spatialBound 2 (P.reference ε t) (a/ε))
    (hc : SpaceTimeBound 2 (P.correction T A) t (b*ε^2)) :
    D.spatialBound 2 (P.corrected T A t) ((a+b)/ε) := by
  have hU : ContDiffOn ℝ ∞ (P.reference ε t) (closure D.carrier) :=
    ((M.generated.spatial (t/ε)).smooth.const_smul ε⁻¹).add (P.v_fixed _)
  have hC : ContDiff ℝ ∞ (P.correction T A t) :=
    T.traceLift_smooth ((P.correction_input A).spatial t)
  rw [corrected]
  refine (spatialBound.add hU hC.contDiffOn hu (hc.spatial D hC)).mono ?_
  rw [add_div]
  have he := mul_le_of_le_one_right hb (pow_le_one₀ hε.le hε' (n := 2))
  exact add_le_add le_rfl (he.trans (by simpa using div_le_div_of_nonneg_left hb hε hε'))

def defect (φ : ℝ → Point d → ℝ) (t : ℝ) (x : Point d) :=
  D.closedNS (P.corrected T A) (P.pressure φ ε) t x - P.force φ ε (t,x)

theorem defect_smooth (hφ : D.TimePotential B M.U φ) (hb : closure B ⊆ D.carrier)
    (hc : closure C ⊆ D.carrier) :
    ContDiffOn ℝ ∞ (Function.uncurry (P.defect T A φ)) (univ ×ˢ closure D.carrier) :=
  (D.closedNS_joint (P.corrected_smooth T A) (P.pressure_smooth hφ ε)).sub
    (P.force_smooth hφ ε hb hc).contDiffOn

private theorem scale_estimate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : 0 < ε) (hε' : ε ≤ 1) (d : ℕ) :
    b * ε ^ 2 + d * (b * ε ^ 2) + a/ε * (b * ε ^ 2) + b * ε ^ 2 * (a/ε) +
      b * ε ^ 2 * (b * ε ^ 2) ≤ b + d*b + a*b + a*b + b*b := by
  have h₁ := mul_le_of_le_one_right hb (pow_le_one₀ hε.le hε' (n := 2))
  have h₂ : a/ε * (b * ε ^ 2) ≤ a*b := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hε]
    calc
      _ = a*b*ε*ε := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hε'
  rw [mul_comm (b * ε ^ 2) (a/ε)]
  exact add_le_add (add_le_add (add_le_add (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₁ (by positivity))) h₂) h₂)
      (mul_le_mul h₁ h₁ (by positivity) hb)

theorem defect_bound {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : 0 < ε) (hε' : ε ≤ 1) {t : ℝ}
    (hu : D.spatialBound 2 (P.reference ε t) (a/ε))
    (hc : SpaceTimeBound 2 (P.correction T A) t (b*ε^2))
    (hr : ∀ x ∈ closure D.carrier, ‖P.remainder (t/ε) x‖ ≤ r)
    (φ : ℝ → Point d → ℝ) (x : Point d) (hx : x ∈ D.carrier) :
    ‖P.defect T A φ t x‖ ≤ b + d*b + a*b + a*b + b*b + r := by
  have he : P.defect T A φ t x =
      D.pointNS (P.reference ε + P.correction T A) (P.pressure φ ε) t x -
        D.pointNS (P.reference ε) (P.pressure φ ε) t x + P.remainder (t/ε) x := by
    rw [defect,D.closedNS_eq _ _ t hx,P.force_eq φ ε t hx,sub_sub_eq_add_sub]
    exact add_sub_right_comm _ _ _
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hr _ (subset_closure hx)))
  exact (pointNS_add_bound (P.reference_smooth ε) (P.correction_smooth T A)
    (P.pressure φ ε) hu hc hx).trans (scale_estimate ha hb hε hε' d)

omit [NeZero d] in
private theorem continuous_slice {F : ℝ → Point d → Point d}
    (h : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ closure D.carrier)) (t : ℝ) :
    ContinuousOn (F t) (closure D.carrier) :=
  (h.comp (contDiffOn_const (c := t) |>.prodMk contDiffOn_id)
    (fun _ hx => ⟨mem_univ _,hx⟩)).continuousOn

theorem uniform (hφ : D.TimePotential B M.U φ) (hb : closure B ⊆ D.carrier)
    (hc : closure C ⊆ D.carrier) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ε κ : ℝ), 0 < ε → ε ≤ 1 → ∀ A : D.SlipFamily B (Ioo 0 ε) κ,
      D.WallClose (Icc 0 ε) 3 3 (ε^2) A.mean (P.components ε) →
      ∀ t ∈ Icc 0 ε, D.spatialBound 2 (P.corrected T A t) (L/ε) ∧
        MemLp (P.defect T A φ t) 2 D.bulk ∧ lpNorm (P.defect T A φ t) 2 D.bulk ≤ L := by
  obtain ⟨a,ha,hA⟩ := P.reference_bound 2
  obtain ⟨b,h₁,hB⟩ := P.correction_bound 2 T
  obtain ⟨r,_,hR⟩ := D.spatial_family_bound P.remainder_smooth 0
  let c := b + d*b + a*b + a*b + b*b + r
  let m := lpNorm (fun _ => c) 2 D.bulk
  refine ⟨max (a+b) m,(add_nonneg ha h₁).trans (le_max_left _ _),?_⟩
  intro ε κ hε hε' A hw t ht
  have hu := hA ε hε hε' t ht
  have hv := hB ε κ A hw t ht
  have hs : t/ε ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hε.le,(div_le_one hε).mpr ht.2⟩
  have hd : ContinuousOn (P.defect T A φ t) (closure D.carrier) :=
    continuous_slice (P.defect_smooth T A hφ hb hc) t
  have he := D.bulk_bound hd (P.defect_bound T A ha h₁ hε hε' hu hv
    (fun _ hx => (hR _ hs).value hx) φ)
  exact ⟨(P.corrected_bound T A h₁ hε hε' hu hv).mono
    (div_le_div_of_nonneg_right (le_max_left _ _) hε.le),he.1,he.2.trans (le_max_right _ _)⟩

end NavierStokes.Domain.ReturnMotion.Material
