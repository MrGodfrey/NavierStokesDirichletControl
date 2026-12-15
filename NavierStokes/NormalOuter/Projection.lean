module

public import NavierStokes.NormalOuter.Local
public import NavierStokes.BoundaryDirection.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative projected primitives for an odd angular mode -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

open Layers

theorem project_mix_exists (D : Domain d) [NeZero d] (k : ℕ) (hM : 0 ≤ M) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {J : Set ℝ} {U V : SpaceTime d → Point d} {B : ℝ},
      IsCompact J → ContDiff ℝ ∞ U → BoundOn D J n U M → ContDiff ℝ ∞ V →
      Quiet D J V → 0 ≤ B → OnClosure D n V B →
      Nonempty (Projected D J k (C*B) (mix U V) 0) := by
  obtain ⟨n,C,hC,h⟩ := projected_exists D k
  have hk : 0 ≤ mixCost n M := by unfold mixCost; positivity
  refine ⟨n+1,C*mixCost n M,by positivity,?_⟩
  intro J U V B hJ hU hu hV hz hB hv
  rw [mul_assoc]
  exact h J hJ _ (mix_smooth hU hV) (mix_off hJ hU hV hz) _ (mul_nonneg hk hB)
    (mix_bound hJ hU hV hz hu hv hM hB)

theorem mix_smul (hV : ContDiff ℝ ∞ V) (U : SpaceTime d → Point d) (r : ℝ) :
    mix U (r • V) = r • mix U V := by
  funext z
  simp only [mix,adv,Pi.add_apply,Pi.smul_apply,smul_add,
    fderiv_const_smul (hV.differentiable (by simp) z) r,smul_apply]
  rw [show ((0:ℝ),r • V z) = r • ((0:ℝ),V z) by simp,map_smul]

theorem div_smul {F : Point d → Point d} (h : ContDiff ℝ ∞ F) (r : ℝ) (x : Point d) :
    Piola.div (r • F) x = r * Piola.div F x := by
  simp only [Piola.div,Piola.tr_eq_sum,fderiv_const_smul (h.differentiable (by simp) x) r,
    smul_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem grad_smul {p : Point d → ℝ} (h : ContDiff ℝ ∞ p) (r : ℝ) (x : Point d) :
    gradient (r • p) x = r • gradient p x := by
  rw [gradient,fderiv_const_smul (h.differentiable (by simp) x) r,map_smul]
  rfl

def primitive (n : ℕ) (u : ℂ) (θ : ℝ) := -wave n (u / (n * Complex.I)) θ

theorem primitive_rate {n : ℕ} (hn : Odd n) (u : ℂ) (θ : ℝ) :
    HasDerivAt (primitive n u) (-wave n u θ) θ := by
  have hn' : (n:ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.pos.ne') Complex.I_ne_zero
  have hd := wave_deriv n (u / (n * Complex.I)) θ
  rw [Int.cast_natCast,div_mul_cancel₀ u hn'] at hd
  exact hd.neg

theorem wave_bound (n : ℕ) (u : ℂ) (θ : ℝ) : ‖wave n u θ‖ ≤ ‖u‖ := by
  rw [Layers.wave,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by simp [Layers.phase,Complex.norm_exp])

theorem mode_corrects {n : ℕ} (hn : Odd n) (u : ℂ)
    (hV : ContDiff ℝ ∞ V) (P : Projected D J k B (mix U V) 0) :
    Corrects D J k (‖u / (n * Complex.I)‖ * B) U
      (fun θ => wave n u θ • V) (fun θ => primitive n u θ • P.U)
      (fun θ => wave n u θ • P.p) := by
  have hs : ContDiff ℝ ∞ (primitive n u) :=
    (Trig.basic n (u / (n * Complex.I))).smooth.neg
  refine ⟨⟨(hs.comp contDiff_fst).smul (P.smoothU.comp contDiff_snd),?_,?_,?_⟩,
    (((Trig.basic n u).smooth).comp contDiff_fst).smul (P.smoothP.comp contDiff_snd),?_,?_,?_⟩
  · intro θ t ht x hx
    rw [Pi.smul_apply,P.zeroU t ht x hx,smul_zero]
  · intro θ z hz
    apply (jet_scale P.smoothU.contDiffAt (P.boundU z hz) (primitive n u θ)).mono
    rw [primitive,norm_neg]
    exact mul_le_mul_of_nonneg_right (wave_bound _ _ _) (P.boundU z hz).nonneg
  · intro θ t x hx
    change Piola.div (primitive n u θ • sectionAt P.U t) x = _
    rw [div_smul (section_smooth P.smoothU t),P.div _ _ hx,mul_zero]
  · intro θ
    dsimp only [primitive]
    rw [BoundaryDirection.wave_odd hn,neg_neg,neg_smul,neg_neg]
  · intro θ t x hx
    rw [Pi.smul_apply,real_inner_smul_right,P.normal _ _ hx,Pi.zero_apply,mul_zero]
  intro θ t x hx
  change HasDerivAt (fun r => primitive n u r • P.U (t,x))
    (gradient (wave n u θ • sectionAt P.p t) x - mix U (wave n u θ • V) (t,x)) θ
  rw [grad_smul (section_smooth P.smoothP t),mix_smul hV,Pi.smul_apply,← smul_sub,
    ← neg_sub,smul_neg,← neg_smul,← P.identity t x (subset_closure hx)]
  exact (primitive_rate hn u θ).smul_const _

end NavierStokes.NormalOuter
