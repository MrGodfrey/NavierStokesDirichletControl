module

public import NavierStokes.NormalWave.NormalInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Quantitative Leray projection and harmonic wall correction

The estimates depend on a finite number of derivatives of the data on the closed domain alone.
Neither constant depends on the time support.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain MeasureTheory

theorem projected_exists (D : Domain d) [NeZero d] (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (J : Set ℝ), IsCompact J →
      ∀ F : SpaceTime d → Point d, ContDiff ℝ ∞ F →
      (∀ t ∉ J, ∀ x ∈ closure D.carrier, F (t,x) = 0) →
      ∀ B : ℝ, 0 ≤ B → OnClosure D n F B →
        Nonempty (Projected D J k (C*B) F 0) := by
  obtain ⟨n,C,hk,hC,h⟩ := normal_inverse D k
  obtain ⟨A,hA,ha⟩ := outward_bound D n
  let R := max 1 A
  have hr : 1 ≤ R := le_max_left _ _
  let L := C*R
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨n,1+L+d*L,by linarith [show 0 ≤ (d:ℝ)*L by positivity],?_⟩
  intro J hJ F hf hz B hB hb
  have hF : Envelope D n F B := ⟨hf,hb⟩
  have hq : Quiet D J F := hz
  have hc (t : ℝ) : (∫ x, ⟪D.normal x,F (t,x)⟫ - outward D F (t,x) ∂D.surface) = 0 :=
    integral_eq_zero_of_ae (D.ae_boundary.mono fun _ hx => sub_eq_zero.mpr (outward_eq F t hx).symm)
  obtain ⟨p,hp,hz',he,hw⟩ := h hJ (B := R*B) (by positivity)
    (hF.mono (le_mul_of_one_le_left hB hr)) hq
    ((ha hF).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)) hq.outward_zero hc
  have hp' : Envelope D (k+1) p (L*B) := by unfold L; rw [mul_assoc]; exact hp
  have hu := (hF.lower hk).sub hp'.gradient
  have h₁ : L*B ≤ (1+L+d*L)*B :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (d:ℝ)*L by positivity]) hB
  have h₂ : B+d*(L*B) ≤ (1+L+d*L)*B := by linarith [mul_nonneg hL hB]
  refine ⟨p,fun z => F z - gradField p z,hp.smooth,hu.smooth,
    ((hp'.lower (Nat.le_succ k)).mono h₁).bound,(hu.mono h₂).bound,hz',?_,
    fun _ _ _ => rfl,?_,?_⟩
  · intro t ht x hx
    exact sub_eq_zero.mpr ((hz t ht x hx).trans (hz'.gradient hp.smooth t ht x hx).symm)
  · intro t x hx
    exact (divField_sub hf hp.gradient.smooth t x).trans (sub_eq_zero.mpr (he t x hx).symm)
  intro t x hx
  change ⟪D.normal x,F (t,x) - gradField p (t,x)⟫ = 0
  rw [inner_sub_right,hw t x hx,outward_eq F t hx,sub_self]

theorem surfaceProjected_exists (D : Domain d) [NeZero d] (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (J : Set ℝ), IsCompact J →
      ∀ F : SpaceTime d → Point d, ContDiff ℝ ∞ F →
      (∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,F (t,x)⟫ = 0) →
      (∀ t ∉ J, ∀ x ∈ closure D.carrier, F (t,x) = 0) →
      ∀ B : ℝ, 0 ≤ B → OnClosure D n F B →
        Nonempty (SurfaceProjected D J k (C*B) (fun z => D.surfaceDiv (sectionAt F z.1) z.2)) := by
  obtain ⟨n,C,_,hC,h⟩ := normal_inverse D k
  obtain ⟨A,hA,ha⟩ := area_bound D n
  let L := C*A
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨n+1,1+L+d*L,by linarith [show 0 ≤ (d:ℝ)*L by positivity],?_⟩
  intro J hJ F hf ht hz B hB hb
  have hF : Envelope D (n+1) F B := ⟨hf,hb⟩
  have hq : Quiet D J F := hz
  have hc (t : ℝ) : (∫ x, ⟪D.normal x,(0 : Point d)⟫ - areaDivergence D F (t,x)
      ∂D.surface) = 0 := by
    have hs := surfaceDiv_integral_zero (D := D) (section_smooth hf t) (ht t)
    simp only [inner_zero_right,zero_sub,areaDivergence,integral_neg,hs,neg_zero]
  have h₀ : Envelope D n (0 : SpaceTime d → Point d) (A*B) :=
    ⟨contDiff_zero_fun,fun z _ => (jet_zero n z).mono (by positivity)⟩
  obtain ⟨p,hp,hz',he,hw⟩ := h hJ (B := A*B) (by positivity)
    h₀ (fun _ _ _ _ => rfl) (ha hF) (hq.area_zero hf) hc
  have hp' : Envelope D (k+1) p (L*B) := by unfold L; rw [mul_assoc]; exact hp
  have h₁ : L*B ≤ (1+L+d*L)*B :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (d:ℝ)*L by positivity]) hB
  have h₂ : d*(L*B) ≤ (1+L+d*L)*B := by linarith [mul_nonneg hL hB]
  refine ⟨p,gradField p,hp.smooth,hp.gradient.smooth,((hp'.lower (Nat.le_succ k)).mono h₁).bound,
    (hp'.gradient.mono h₂).bound,hz',hz'.gradient hp.smooth,fun _ _ _ => rfl,?_,hw⟩
  intro t x hx
  refine (he t x hx).trans ?_
  change Piola.tr (fderiv ℝ (fun _ : Point d => (0 : Point d)) x) = 0
  rw [fderiv_fun_const,Pi.zero_apply,map_zero]

end NavierStokes.NormalWave
