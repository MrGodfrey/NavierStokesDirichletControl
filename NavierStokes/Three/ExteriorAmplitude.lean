module

public import NavierStokes.Three.ExteriorRoot
public import NavierStokes.Three.ExteriorInverse
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


open Linear Linear.Smoothing Stress.Smooth Stress.Line
namespace Exterior

variable [Fintype ι] {M : Exterior D Q ι} {T : D.TubeWidth} {δ R K : ℝ}

def Solver.coord (S : M.Solver T δ R) (i : ι) : Moment →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp S.L

theorem Solver.coord_norm (S : M.Solver T δ R) (hR : 0 ≤ R) (i : ι) :
    ‖S.coord i‖ ≤ R := by
  apply (S.coord i).opNorm_le_bound hR
  intro w
  exact (norm_le_pi_norm (S.L w) i).trans
    ((S.L.le_opNorm w).trans (mul_le_mul_of_nonneg_right S.bound (norm_nonneg _)))

def Solver.shift (S : M.Solver T δ R) (K : ℝ) (m : ℝ → Moment) (i : ι) (t : ℝ) :=
  S.L (m t) i + (R*K+1)*S.c i

theorem Solver.shift_smooth (S : M.Solver T δ R) (K : ℝ) {m : ℝ → Moment}
    (hm : ContDiff ℝ ∞ m) (i : ι) : ContDiff ℝ ∞ (S.shift K m i) :=
  ((S.coord i).contDiff.comp hm).add contDiff_const

theorem Solver.shift_estimate (S : M.Solver T δ R) (hR : 0 ≤ R) (hK : 0 ≤ K)
    {m : ℝ → Moment} (hm : ContDiff ℝ ∞ m) (i : ι) {k : ℕ} {t : ℝ} (hu : JetBound k m t K) :
    1 ≤ S.shift K m i t ∧ JetBound k (S.shift K m i) t (R*K+(R*K+1)*R) := by
  have ha := (hu.map hm.contDiffAt (S.coord i)).mono
    (mul_le_mul_of_nonneg_right (S.coord_norm hR i) hK)
  have hx : |S.L (m t) i| ≤ R*K := ha.base
  have hn : 0 ≤ R*K+1 := by positivity
  constructor
  · unfold shift
    linarith [(abs_le.mp hx).1,mul_le_mul_of_nonneg_left (S.lower i) hn]
  apply (ha.add (jet_const ((R*K+1)*S.c i) t)
    ((S.coord i).contDiff.comp hm).contDiffAt contDiffAt_const).mono
  rw [abs_of_nonneg (mul_nonneg hn (zero_le_one.trans (S.lower i)))]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (S.upper i) hn) _

theorem amplitudes (M : Exterior D Q ι) (T : D.TubeWidth)
    {I : Set ℝ} (hi : IsCompact I) {χ : Smooth ℝ} (hχ : Supported I χ)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {δ : ℝ}, M.Solver T δ R → ∀ m : ℝ → Moment,
      ContDiff ℝ ∞ m → (∀ t, JetBound k m t K) → (∀ t, m t ≠ 0 → χ.val t = 1) →
      ∃ α : ι → Smooth ℝ, (∀ i, Supported I (α i)) ∧
        (∀ i t, JetBound k (α i).val t B) ∧
        ∀ t, (∑ i, (α i).val t ^ 2 • M.profileMoment T δ i) = -(δ • m t) := by
  obtain ⟨A,hA,φ,hφ,he,hj⟩ := root_jet (R*K+(R*K+1)*R) (by positivity) k
  obtain ⟨C,hC,hc⟩ := (hχ.compact hi).exists_bound_iteratedFDeriv (regular χ) k
  refine ⟨2^k*C*A,by positivity,?_⟩
  intro δ S m hm hu hw
  have hv (i : ι) (t : ℝ) := S.shift_estimate hR hK hm i (hu t)
  have hg (i : ι) := S.shift_smooth K hm i
  let α : ι → Smooth ℝ := fun i =>
    ⟨fun t => χ.val t * φ (S.shift K m i t),(regular χ).mul (hφ.comp (hg i))⟩
  refine ⟨α,?_,?_,?_⟩
  · intro i
    apply supported_of_off hi.isClosed
    intro t ht
    change ev t χ * _ = 0
    rw [hχ.off t ht,zero_mul]
  · intro i t
    exact jet_product (regular χ) (hφ.comp (hg i)) (fun l hl => hc l hl t)
      (hj _ (hg i) (fun s => (hv i s).1) (fun s => (hv i s).2) t)
  intro t
  have hs (i : ι) : (α i).val t ^ 2 = χ.val t ^ 2 * S.shift K m i t := by
    exact (mul_pow _ _ _).trans (congrArg (χ.val t ^ 2 * ·)
      (he _ ⟨(hv i t).1,(le_abs_self _).trans (hv i t).2.base⟩))
  simp only [hs,mul_smul,← Finset.smul_sum]
  change χ.val t ^ 2 • (∑ i, (S.L (m t) i + (R*K+1)*S.c i) • M.profileMoment T δ i) = _
  rw [S.solve]
  by_cases h : m t = 0
  · simp [h]
  simp [hw t h]

end Exterior

end NavierStokes.Three
