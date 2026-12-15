module

public import NavierStokes.NormalOuter.Velocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical time derivative with a separate angular bound -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

variable {x : Point d}

def AngleBound (D : Domain d) (A : ℝ → SpaceTime d → Point d) (B : ℝ) :=
  ∀ θ, ∀ z : SpaceTime d, z.2 ∈ closure D.carrier → ‖deriv (fun r => A r z) θ‖ ≤ B

theorem Profile.rate (h : Profile D J (k+1) B A) (ha : AngleBound D A B)
    (hδ : δ ∈ Ioc 0 1) (t : ℝ) (hx : x ∈ closure D.carrier) :
    ‖deriv (fun s => run δ A (s,x)) t‖ ≤ 2*B*(δ^2)⁻¹ := by
  let θ := t/δ^2
  have hs : ContDiff ℝ ∞ (fun r => A r (t,x)) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hb := h.bound θ (t,x) hx
  have hslow : ‖fderiv ℝ (A θ) (t,x) (1,0)‖ ≤ B :=
    ((fderiv ℝ (A θ) (t,x)).le_opNorm _).trans (by
      rw [show ‖((1:ℝ),(0:Point d))‖ = 1 by simp [Prod.norm_def],mul_one]
      exact (jet_diff hb).base)
  have hd := hδ.1
  have hi : 1 ≤ (δ^2)⁻¹ := (one_le_inv₀ (by positivity : 0 < δ^2)).mpr
    (pow_le_one₀ hd.le hδ.2)
  rw [run_rate h.smooth δ t x (hs.differentiable (by simp) θ).hasDerivAt]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (δ^2)⁻¹)]
  exact (add_le_add (hslow.trans (le_mul_of_one_le_right hb.nonneg hi))
    (mul_le_mul_of_nonneg_left (ha θ (t,x) hx) (by positivity))).trans_eq (by ring)

theorem Data.velocity_rate (h : Data D J k M B U A L W H πA πL πW q)
    (hM : 0 ≤ M) (hB : B ∈ Icc 0 1) (hδ : δ ∈ Ioc 0 1)
    (ha : AngleBound D A (M*B)) (hl : AngleBound D L (M*B))
    (hw : AngleBound D W (M*B)) (hh : AngleBound D H (M*B))
    (t : ℝ) (hx : x ∈ closure D.carrier) :
    ‖deriv (fun s => velocity δ A L W H (s,x)) t‖ ≤
      8*M*B*(Real.sqrt δ)⁻¹*(δ^2)⁻¹ := by
  let r := (Real.sqrt δ)⁻¹
  let e := δ*Real.sqrt δ
  let g (F : ℝ → SpaceTime d → Point d) := fun s => run δ F (s,x)
  have hd := hδ.1
  have hb := hB.1
  have hr : 1 ≤ r := (one_le_inv₀ (Real.sqrt_pos.mpr hd)).mpr (Real.sqrt_le_one.mpr hδ.2)
  have he : e ∈ Icc 0 r := ⟨by unfold e; positivity,(mul_le_of_le_one_right hd.le
    (Real.sqrt_le_one.mpr hδ.2)).trans (hδ.2.trans hr)⟩
  have hs {F} (hf : Profile D J (k+2) (M*B) F) (hu : AngleBound D F (M*B))
      {a : ℝ} (hc : a ∈ Icc 0 r) :
      HasDerivAt (a • g F) (a • deriv (g F) t) t ∧
      ‖a • deriv (g F) t‖ ≤ r*(2*(M*B)*(δ^2)⁻¹) := by
    have hg : ContDiff ℝ ∞ (g F) := (run_smooth hf.smooth δ).comp
      (contDiff_id.prodMk contDiff_const)
    refine ⟨((hg.differentiable (by simp) t).hasDerivAt.const_smul a),?_⟩
    rw [norm_smul,Real.norm_of_nonneg hc.1]
    exact mul_le_mul hc.2 (hf.rate hu hδ t hx) (norm_nonneg _) (zero_le_one.trans hr)
  have hW := h.higher.toProfile.mono (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hb hB.2 (by decide)) hM)
  obtain ⟨d₁,h₁⟩ := hs h.leading.toProfile ha (a := r) ⟨zero_le_one.trans hr,le_rfl⟩
  obtain ⟨d₂,h₂⟩ := hs h.linear.toProfile hl he
  obtain ⟨d₃,h₃⟩ := hs hW hw (a := δ) ⟨hd.le,hδ.2.trans hr⟩
  obtain ⟨d₄,h₄⟩ := hs h.correction.toProfile hh he
  change ‖deriv (r • g A + e • g L + δ • g W + e • g H) t‖ ≤ _
  rw [(((d₁.add d₂).add d₃).add d₄).deriv]
  have hadd {x y : Point d} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :=
    (norm_add_le x y).trans (add_le_add hx hy)
  exact (hadd (hadd (hadd h₁ h₂) h₃) h₄).trans_eq (by unfold r; ring)

end NavierStokes.NormalOuter
