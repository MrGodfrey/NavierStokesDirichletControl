module

public import NavierStokes.Remainder.SlowElliptic
public import NavierStokes.Remainder.SlowForward
public import NavierStokes.Stokes.NormalBody
import Mathlib.Tactic.Abel

/-! # The stationary Stokes load at every interior time -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes

open Domain Strong Linear Pressure

variable {d : ℕ} {D : Domain d} {a b : ℝ} {x : D.VGraph}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {B : Background d} {F : SpaceTime d → Point d} {hF : ContDiff ℝ ∞ F}
    {v : ℝ → D.VGraph} {r g : D.Path}

theorem Strong.bodySlice_smooth (D : Domain d) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (bodySlice D hF.continuous) := by
  have he : bodySlice D hF.continuous = D.vectorSobolevEmbed 0 ∘ bodySobolev D hF 0 :=
    funext fun t => (bodySobolev_apply D hF 0 t).symm
  rw [he]
  exact (D.vectorSobolevEmbed 0).contDiff.comp (bodySobolev_smooth D hF 0)

variable [NeZero d]

theorem Linear.Background.forward_vector {t : ℝ} (B : Background d)
    (ha : D.SmoothSolenoidal (B.slice t)) (v : D.VGraph) :
    ∀ᵐ x ∂D.bulk, B.forward D t v x = D.VEmbed v x -
      (∑ j, B.slice t x j • v.val.snd j x) - fderiv ℝ (B.slice t) x (D.VEmbed v x) := by
  filter_upwards [ae_all_iff.mpr (B.forward_coordinate ha v)] with x hx
  apply PiLp.ext
  intro i
  have he : (∑ j, B.slice t x j • v.val.snd j x : Point d) i =
      ∑ j, B.slice t x j * v.val.snd j x i := by
    change EuclideanSpace.proj (𝕜 := ℝ) i (∑ j, B.slice t x j • v.val.snd j x) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [hx,PiLp.sub_apply,PiLp.sub_apply,he]

namespace Remainder

structure SmoothLoad (D : Domain d) [NeZero d] (B : Background d) (a b : ℝ)
    (f : D.Path) (v : ℝ → D.VGraph) (l : D.Path) : Prop where
  smooth : ContDiffOn ℝ ∞ l (Ioo a b)
  velocity : ∀ t ∈ Ioo a b, (D.stokesSolve (l t)).1 = D.vToDirichlet (v t)
  equation : ∀ t ∈ Ioo a b, ∀ᵐ x ∂D.bulk,
    (f t - deriv (D.massInclusion ∘ v) t - l t) x =
      (∑ j, (B.slice t x j + D.VEmbed (v t) x j) • (v t).val.snd j x) +
        fderiv ℝ (B.slice t) x (D.VEmbed (v t) x)

theorem Evolution.smooth_load
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N) (ha : Advects D N)
    (hB : ∀ t ∈ Ioo a b, D.SmoothSolenoidal (B.slice t))
    (h : Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (B.forward D)
      a b x (bodySlice D hF.continuous) v r g) :
    ∃ l, SmoothLoad D B a b (bodySlice D hF.continuous) v l := by
  obtain ⟨G,hG,_,he⟩ := h.smooth_elliptic D.massInclusion_compact D.massInclusion_injective
    hn (B.forward_smooth D) (bodySlice_smooth D hF)
  have hw := h.time_smooth D.massInclusion_compact D.massInclusion_injective hn
    (B.forward_smooth D) (bodySlice_smooth D hF)
  let l := fun t => G t - D.massInclusion (v t)
  refine ⟨l,hG.sub (D.massInclusion.contDiff.comp_contDiffOn hw),?_,?_⟩
  · intro t ht
    have hh := shifted_load D (G t)
    rw [show D.VAdjoint (G t) = v t from (he t ht).1] at hh
    exact hh
  intro t ht
  have ht' : D.VAdjoint (G t) = v t := (he t ht).1
  have hN := ha (v t) (G t)
  rw [ht'] at hN
  have hh : bodySlice D hF.continuous t - deriv (D.massInclusion ∘ v) t - l t =
      D.VEmbed (v t) - B.forward D t (v t) + N (v t) (G t) := by
    unfold l
    conv_lhs => rhs; lhs; rw [(he t ht).2]
    simp only [Function.comp_def,massInclusion]
    abel
  rw [hh]
  filter_upwards [hN,B.forward_vector (hB t ht) (v t),
    Lp.coeFn_add (D.VEmbed (v t) - B.forward D t (v t)) (N (v t) (G t)),
    Lp.coeFn_sub (D.VEmbed (v t)) (B.forward D t (v t))] with x hx hb hu hd
  rw [hu,Pi.add_apply,hd,Pi.sub_apply,hb,hx]
  simp only [add_smul,Finset.sum_add_distrib]
  abel

end Remainder

end NavierStokes
