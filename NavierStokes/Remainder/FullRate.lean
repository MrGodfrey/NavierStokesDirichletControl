module

public import NavierStokes.Remainder.MixedWork
public import NavierStokes.Remainder.Conservative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Form identity for nonhomogeneous boundary values corrected by a strong remainder -/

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
    {w : ℝ → D.VGraph} {r q : D.Path} {x : D.VGraph} [NeZero d]

theorem SmoothBalance.rate (h : SmoothBalance D G p f a b) (hd : d = 2 ∨ d = 3)
    (ht : t ∈ Icc a b) (z : D.VGraph) :
    fullRate hd (bodyJet D G t) z =
      ⟪D.VEmbed z,f t - bodySlice D (timePartial_smooth G.smooth).continuous t⟫ := by
  have he := jet_elliptic_work (bodyJet_rep D G t) (h.smooth _ ht) (h.load ht) z
  rw [forceLoad,inner_sub_right,inner_sub_right,inner_add_right,bodyJet_fst] at he
  rw [fullRate,bodyJet_convection,inner_sub_right]
  linarith only [he]

private theorem rate_sum {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (B : X →L[ℝ] Y →L[ℝ] X →L[ℝ] ℝ) (u v z : X) (U V Z : Y) :
    ⟪Z,U+V⟫ + B (u+v) (U+V) z =
      (⟪Z,U⟫ + B u U z) + ⟪Z,V⟫ + B v V z + (B u V z + B v U z) := by
  simp only [inner_add_right,map_add,add_apply]
  ring

theorem totalJet_rate (h : D.SmoothSolenoidal (G.slice t)) (hd : d = 2 ∨ d = 3)
    (w : ℝ → D.VGraph) (z : D.VGraph) :
    fullRate hd (totalJet D G w t) z = fullRate hd (bodyJet D G t) z +
      ⟪z.val.snd,(w t).val.snd⟫ + D.trilinear hd (w t) (w t) z +
      ⟪D.VEmbed z,D.VEmbed (w t) - G.forward D t (w t)⟫ := by
  have he : D.fourEmbed (Point d) hd (totalJet D G w t) =
      D.fourEmbed (Point d) hd (bodyJet D G t) + D.VEmbedFour hd (w t) := by
    rw [totalJet,map_add,D.fourEmbed_toH1Graph]
  have e := congrArg (fun L : D.VelocityFour =>
    ⟪z.val.snd,(bodyJet D G t).val.snd + (w t).val.snd⟫ +
    D.mixedTrilinear L ((bodyJet D G t).val.snd + (w t).val.snd) (D.VEmbedFour hd z)) he
  have hi := rate_sum D.mixedTrilinear (D.fourEmbed (Point d) hd (bodyJet D G t))
    (D.VEmbedFour hd (w t)) (D.VEmbedFour hd z)
    (bodyJet D G t).val.snd (w t).val.snd z.val.snd
  have hj := congrArg (fun R => fullRate hd (bodyJet D G t) z +
      ⟪z.val.snd,(w t).val.snd⟫ + D.trilinear hd (w t) (w t) z + R)
    (forward_convection hd h (w t) z)
  exact (e.trans hi).trans hj

theorem Evolution.as_solution {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {e q f : ℝ → H}
    (hw : Evolution i N B a b x f w e q) :
    Strong.Solution i N a b x (fun t => f t + B t (w t) - i (w t)) w e q := by
  refine ⟨hw.initial,hw.continuous,hw.rate,hw.elliptic,hw.primitive,hw.adjoint,?_⟩
  filter_upwards [hw.equation] with t he
  rw [sub_add_cancel]
  exact he

private theorem rate_arith {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z U F R B V : H) (X Y P : ℝ)
    (hp : P = ⟪Z,F-U⟫)
    (he : ⟪Z,R⟫ + X + Y = ⟪Z,-F + B - V⟫) :
    P + X + Y + ⟪Z,V-B⟫ = -⟪Z,U+R⟫ := by
  rw [inner_sub_right,inner_add_right,inner_neg_right] at he
  rw [hp,inner_sub_right,inner_sub_right,inner_add_right]
  linarith only [he]

set_option maxHeartbeats 350000 in
theorem Evolution.full_rate
    (hw : Evolution (V := D.VGraph) (H := D.Velocity) D.VEmbed N (G.forward D)
      a b x (-f) w r q)
    (h : SmoothBalance D G p f a b) (hc : Realizes D hd N) :
    ∀ᵐ t ∂timeMeasure a b, ∀ z : D.VGraph,
      fullRate hd (totalJet D G w t) z =
        -⟪D.VEmbed z,bodySlice D (timePartial_smooth G.smooth).continuous t + r t⟫ := by
  have ha := Strong.Solution.test (D := D) hw.as_solution hc
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioo] with t he ht z
  have ht' := Ioo_subset_Icc_self ht
  have he' := rate_arith (D.VEmbed z)
    (bodySlice D (timePartial_smooth G.smooth).continuous t)
    (f t) (r t) (G.forward D t (w t)) (D.VEmbed (w t)) _ _ _ (h.rate hd ht' z) (he z)
  exact (totalJet_rate (h.solenoidal t ht') hd w z).trans he'

end NavierStokes.Remainder
