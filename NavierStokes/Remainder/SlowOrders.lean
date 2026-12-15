module

public import NavierStokes.Remainder.SlowLoad
public import NavierStokes.Stokes.NormalEquation
public import NavierStokes.Products.Convection
import Mathlib.Tactic.Abel

/-! # All-order spatial regularity of the slow correction on open time intervals -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Remainder.SmoothLoad

open Domain Strong Linear Pressure

variable {d : ℕ} {D : Domain d} {a b : ℝ}
    {B : Background d} {F : SpaceTime d → Point d} {hF : ContDiff ℝ ∞ F}
    {v : ℝ → D.VGraph} {l : D.Path} {k : ℕ}

private theorem coefficient_grad (B : Background d) (D : Domain d) (t : ℝ) :
    ∃ g : D.Derivs (Point d), D.HasGrad (bodySlice D B.smooth.continuous t) g ∧
      ∀ᵐ x ∂D.bulk, ∀ j, g j x = fderiv ℝ (B.slice t) x (axis j) := by
  have hm (j : Fin d) := D.continuous_mem_bulk
    (((B.slice_smooth t).continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis j)))
  let g : D.Derivs (Point d) := WithLp.toLp 2 fun i => (hm i).toLp _
  have h : D.Represents (WithLp.toLp 2 (bodySlice D B.smooth.continuous t,g)) (B.slice t) :=
    ⟨B.slice_smooth t,bodySlice_ae D B.smooth.continuous t,fun i => (hm i).coeFn_toLp⟩
  exact ⟨g,h.hasGrad,ae_all_iff.mpr h.2.2⟩

private theorem column_map (u : Point d) (L : Point d →L[ℝ] Point d) :
    (∑ j, u j • L (axis j)) = L u := by
  conv_rhs => rw [← sum_axis u,map_sum]
  simp only [map_smul]

private theorem cross_smooth {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (C : X →L[ℝ] X →L[ℝ] Y)
    {A U : ℝ → X} (hA : ContDiffOn ℝ ∞ A (Ioo a b)) (hu : ContDiffOn ℝ ∞ U (Ioo a b)) :
    ContDiffOn ℝ ∞ (fun t => C (A t + U t) (U t) + C (U t) (A t)) (Ioo a b) :=
  ((C.contDiff.comp_contDiffOn (hA.add hu)).clm_apply hu).add
    ((C.contDiff.comp_contDiffOn hu).clm_apply hA)

set_option maxHeartbeats 400000 in
private theorem convective_identity (hd : d = 2 ∨ d = 3) (B : Background d)
    {U : ℝ → D.vectorSobolev (k+2)} (hu : ContDiffOn ℝ ∞ U (Ioo a b))
    (he : ∀ t ∈ Ioo a b, D.vectorSobolevEmbed (k+2) (U t) = D.massInclusion (v t)) :
    ∃ H : ℝ → D.vectorSobolev (k+1), ContDiffOn ℝ ∞ H (Ioo a b) ∧
      ∀ t ∈ Ioo a b, ∀ᵐ x ∂D.bulk,
        D.vectorSobolevEmbed (k+1) (H t) x =
          (∑ j, (B.slice t x j + D.VEmbed (v t) x j) • (v t).val.snd j x) +
            fderiv ℝ (B.slice t) x (D.VEmbed (v t) x) := by
  obtain ⟨C,hC⟩ := D.highConvection hd k
  let A := bodySobolev D B.smooth (k+2)
  have hA : ContDiffOn ℝ ∞ A (Ioo a b) := (bodySobolev_smooth D B.smooth (k+2)).contDiffOn
  refine ⟨_,cross_smooth (X := D.vectorSobolev (k+2)) (Y := D.vectorSobolev (k+1)) C hA hu,?_⟩
  intro t ht
  obtain ⟨g,hg,hg'⟩ := coefficient_grad B D t
  have hAt : D.vectorSobolevEmbed (k+2) (A t) = bodySlice D B.smooth.continuous t :=
    bodySobolev_apply D B.smooth (k+2) t
  have h₁ := hC (A t + U t) (U t) (v t).val.snd (by rw [he t ht]; exact D.VEmbed_hasGrad _)
  have h₂ := hC (U t) (A t) g (by rw [hAt]; exact hg)
  rw [map_add (D.vectorSobolevEmbed (k+2)),hAt,he t ht] at h₁
  rw [he t ht] at h₂
  dsimp only
  rw [map_add (D.vectorSobolevEmbed (k+1))]
  filter_upwards [h₁,h₂,hg',Lp.coeFn_add
    (D.vectorSobolevEmbed (k+1) (C (A t + U t) (U t)))
    (D.vectorSobolevEmbed (k+1) (C (U t) (A t))),
    Lp.coeFn_add (bodySlice D B.smooth.continuous t) (D.massInclusion (v t)),
    bodySlice_ae D B.smooth.continuous t] with x h₁' h₂' hg'' hx hy hz
  rw [hx,Pi.add_apply,h₁',h₂',hy,Pi.add_apply,hz]
  simp only [PiLp.add_apply,hg'',column_map]
  rfl

variable [NeZero d] (h : SmoothLoad D B a b (bodySlice D hF.continuous) v l)
include h

theorem gain (hl : SmoothOrder D k l (Ioo a b)) :
    SmoothOrder D (k+2) (D.massInclusion ∘ v) (Ioo a b) := by
  obtain ⟨L,hL,he⟩ := hl
  refine ⟨_,(D.stokesVelocityLift k).contDiff.comp_contDiffOn hL,fun t ht => ?_⟩
  rw [Function.comp_apply,D.stokesVelocityLift_apply,he t ht,h.velocity t ht]
  rfl

theorem step (hd : d = 2 ∨ d = 3)
    (hu : SmoothOrder D (k+2) (D.massInclusion ∘ v) (Ioo a b)) :
    SmoothOrder D (k+1) l (Ioo a b) := by
  obtain ⟨Y,hY,hy⟩ := (hu.mono (Nat.le_succ (k+1))).derivative isOpen_Ioo
  obtain ⟨U,hU,he⟩ := hu
  obtain ⟨H,hH,hc⟩ := convective_identity (v := v) hd B hU he
  refine ⟨fun t => bodySobolev D hF (k+1) t - Y t - H t,
    ((bodySobolev_smooth D hF (k+1)).contDiffOn.sub hY).sub hH,fun t ht => ?_⟩
  have hh : D.vectorSobolevEmbed (k+1) (H t) =
      bodySlice D hF.continuous t - deriv (D.massInclusion ∘ v) t - l t := by
    apply Lp.ext
    filter_upwards [hc t ht,h.equation t ht] with x hx hy using hx.trans hy.symm
  rw [map_sub,map_sub,bodySobolev_apply,hy t ht,hh]
  abel

theorem orders (hd : d = 2 ∨ d = 3) :
    (∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a b)) ∧
      ∀ k, SmoothOrder D k l (Ioo a b) := by
  have hl (k) : SmoothOrder D k l (Ioo a b) := by
    induction k with
    | zero => exact ⟨_,D.vectorSobolev0.contDiff.comp_contDiffOn h.smooth,
        fun t _ => D.vectorSobolev0_apply _⟩
    | succ k ih => exact h.step (hF := hF) hd (h.gain (hF := hF) ih)
  exact ⟨fun k => (h.gain (hF := hF) (hl k)).mono (by omega),hl⟩

end NavierStokes.Remainder.SmoothLoad
