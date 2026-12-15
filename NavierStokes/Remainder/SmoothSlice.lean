module

public import NavierStokes.Remainder.EllipticLoad
public import NavierStokes.Remainder.SlowForward
public import NavierStokes.BoundaryLocal.BodyDerivative
public import NavierStokes.Pressure.TestPathLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time derivative, kinetic transport and bulk balance of a smooth reference -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

variable {p : ℝ → Point d → ℝ} {f : D.Path}

theorem time_rate (G : Background d) (t : ℝ) (x : Point d) :
    timePartial G.field (t,x) = deriv (fun s => G.slice s x) t := by
  have h₁ := HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x)
  exact ((G.smooth.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t h₁).deriv.symm

theorem body_derivative (D : Domain d) (G : Background d) (t : ℝ) :
    HasDerivAt (bodySlice D G.smooth.continuous)
      (bodySlice D (timePartial_smooth G.smooth).continuous t) t := by
  have h := (D.vectorSobolevEmbed 0).hasFDerivAt.comp_hasDerivAt t
    (((bodySobolev_smooth D G.smooth 0).differentiable (by simp) t).hasDerivAt)
  rw [bodySobolev_derivative,bodySobolev_apply,show D.vectorSobolevEmbed 0 ∘
    bodySobolev D G.smooth 0 = bodySlice D G.smooth.continuous from
    funext (bodySobolev_apply D G.smooth 0)] at h
  exact h

theorem body_primitive (D : Domain d) (G : Background d) (hat : a ≤ t) :
    bodySlice D G.smooth.continuous t = bodySlice D G.smooth.continuous a +
      ∫ r in Ioc a t, bodySlice D (timePartial_smooth G.smooth).continuous r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => body_derivative D G r)
    ((bodySlice_continuous D (timePartial_smooth G.smooth).continuous).intervalIntegrable a t)
  rw [intervalIntegral.integral_of_le hat] at h
  rw [h,add_sub_cancel]

def transport (G : Background d) (z : SpaceTime d) :=
  fderiv ℝ (G.slice z.1) z.2 (G.slice z.1 z.2)

theorem transport_smooth (G : Background d) : ContDiff ℝ ∞ (transport G) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun x t => G.slice t x)) :=
    G.smooth.comp (contDiff_snd.prodMk contDiff_fst)
  exact ((param_deriv_smooth h).comp
    (contDiff_snd.prodMk contDiff_fst)).clm_apply G.smooth

def forceLoad (D : Domain d) (G : Background d) (f : D.Path) (t : ℝ) :=
  f t + bodySlice D G.smooth.continuous t -
    bodySlice D (timePartial_smooth G.smooth).continuous t -
    bodySlice D (transport_smooth G).continuous t

theorem load_continuous (G : Background d) (hf : Continuous f) :
    Continuous (forceLoad D G f) :=
  ((hf.add (bodySlice_continuous D G.smooth.continuous)).sub
    (bodySlice_continuous D (timePartial_smooth G.smooth).continuous)).sub
    (bodySlice_continuous D (transport_smooth G).continuous)

structure SmoothBalance (D : Domain d) (G : Background d) (p : ℝ → Point d → ℝ)
    (f : D.Path) (a b : ℝ) : Prop where
  smooth : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (p t)
  solenoidal : ∀ t ∈ Icc a b, D.SmoothSolenoidal (G.slice t)
  force : Continuous f
  equation : ∀ t ∈ Icc a b, ⇑(f t) =ᵐ[D.bulk] D.pointNS G.slice p t

theorem SmoothBalance.load (h : SmoothBalance D G p f a b) (ht : t ∈ Icc a b) :
    ⇑(forceLoad D G f t) =ᵐ[D.bulk] fun x =>
      G.slice t x - D.vectorLaplace (G.slice t) x + gradient (p t) x := by
  unfold forceLoad
  filter_upwards [h.equation t ht,bodySlice_ae D G.smooth.continuous t,
    bodySlice_ae D (timePartial_smooth G.smooth).continuous t,
    bodySlice_ae D (transport_smooth G).continuous t,
    Lp.coeFn_add (f t) (bodySlice D G.smooth.continuous t),
    Lp.coeFn_sub (f t + bodySlice D G.smooth.continuous t)
      (bodySlice D (timePartial_smooth G.smooth).continuous t),
    Lp.coeFn_sub (f t + bodySlice D G.smooth.continuous t -
      bodySlice D (timePartial_smooth G.smooth).continuous t)
      (bodySlice D (transport_smooth G).continuous t)]
    with x hf hw hr hc ha hb hd
  rw [hd,Pi.sub_apply,hb,Pi.sub_apply,ha,Pi.add_apply,hf,hw,hr,hc,time_rate,
    pointNS,transport,show G.field (t,x) = G.slice t x from rfl]
  abel

end NavierStokes.Remainder
