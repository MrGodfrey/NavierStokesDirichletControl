module

public import NavierStokes.BoundaryDirection.ScalarPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar boundary control for the shrinking normal step

The ambient scalar control has compact support in time and in the fixed patch. The control equals the full normal coefficient at every time.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear NormalWave Layers

variable {D : Domain d} {T : D.TubeWidth} {a b t h σ δ B ε : ℝ}
  {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {W : Window a b} {n m : ℕ} {G : SpaceTime d → Point d}

theorem Patch.scalar_step (S : Patch T z Γ) (p q : ℝ) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a h σ B δ ε : ℝ} {G : SpaceTime d → Point d},
      p ≤ a → a+h ≤ q → 0 ≤ B → δ ∈ Ioc (0:ℝ) 1 →
      ∀ (hσ : 0 < σ) (hs : σ ≤ h/12) {n : ℕ}
        (H : Family S (Window.shrinking a hσ hs) G n B ε),
      m ≤ n → ContDiff ℝ ∞ G → tsupport G ⊆ Icc (a+σ) (a+7*h/8) ×ˢ univ →
      (∀ t x, x ∈ frontier D.carrier → G (t,x) ≠ 0 → x ∈ S.inner) →
      OnClosure D m G B →
      ∃ g, InteriorControl (tsupport S.χ) a (a+h) g ∧
        (∀ y, JetBound m g y (C*B*(Real.sqrt δ)⁻¹*δ⁻¹^(2*m))) ∧
        ∀ t, ∀ x ∈ frontier D.carrier,
          g (t,x) = ⟪D.normal x,G (t,x)⟫ - (Real.sqrt δ)⁻¹ * H.beta δ (t,x) := by
  obtain ⟨A,hA,ha⟩ := S.normalPart_bound p q m
  obtain ⟨L,hL,hl⟩ := beta_jets D z m
  refine ⟨1+A+L,by linarith,?_⟩
  intro a h σ B δ ε G hp hq hB hδ hσ hs n H hm hg hgt hgw hG
  let W := Window.shrinking a hσ hs
  let c := (Real.sqrt δ)⁻¹
  let g := S.normalPart G - c • H.beta δ
  have h₁ : tsupport (S.normalPart G) ⊆ W.span ×ˢ tsupport S.χ :=
    (S.normalPart_support isClosed_Icc hgt).trans (prod_mono W.inner Subset.rfl)
  have h₂ : tsupport g ⊆ W.span ×ˢ tsupport S.χ := by
    apply closure_minimal _ (isClosed_Icc.prod (isClosed_tsupport _))
    intro y hy
    by_contra he
    have h₀ := image_eq_zero_of_notMem_tsupport (f := S.normalPart G)
      (x := y) (fun h => he (h₁ h))
    have h₃ := image_eq_zero_of_notMem_tsupport (f := H.beta δ)
      (x := y) (fun h => he (H.beta_support δ h))
    exact hy (by simp [g,h₀,h₃])
  have hu : ContDiff ℝ ∞ (c • H.beta δ) := contDiff_const.smul (H.beta_smooth δ)
  refine ⟨g,⟨(S.normalPart_smooth hg).sub hu,
    (isCompact_Icc.prod S.bounded).of_isClosed_subset (isClosed_tsupport _) h₂,
    h₂.trans (prod_mono W.outer Subset.rfl)⟩,?_,?_⟩
  · intro y
    have h₃ : tsupport G ⊆ Icc p q ×ˢ univ :=
      hgt.trans (prod_mono (Icc_subset_Icc (by linarith) (by linarith)) Subset.rfl)
    have h₄ := jet_scale (H.beta_smooth δ).contDiffAt (hl hB hδ H hm y) c
    have hc : 1 ≤ c := (one_le_inv₀ (Real.sqrt_pos.mpr hδ.1)).mpr
      (by simpa using Real.sqrt_le_sqrt hδ.2)
    have hi : 1 ≤ δ⁻¹^(2*m) := one_le_pow₀ ((one_le_inv₀ hδ.1).mpr hδ.2)
    rw [Real.norm_of_nonneg (zero_le_one.trans hc)] at h₄
    refine ((ha hB hg h₃ hG y).sub h₄ (S.normalPart_smooth hg).contDiffAt hu.contDiffAt).mono ?_
    have hle : A*B ≤ (1+A)*B*c*δ⁻¹^(2*m) := by
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB).trans ?_
      exact (le_mul_of_one_le_right (by positivity) hc).trans
        (le_mul_of_one_le_right (by positivity) hi)
    refine (add_le_add hle le_rfl).trans (le_of_eq ?_)
    unfold c
    ring
  intro t x hx
  rw [show g (t,x) = S.normalPart G (t,x) - c * H.beta δ (t,x) from rfl,
    S.normalPart_wall hgw t hx]

end NavierStokes.BoundaryDirection
