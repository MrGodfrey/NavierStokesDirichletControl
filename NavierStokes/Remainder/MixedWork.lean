module

public import NavierStokes.Remainder.BodyJet
public import NavierStokes.Remainder.SlowLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed convection on a test velocity, with the background trace retained -/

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

def pointConv {D : Domain d} (u : D.VelocityFour) (Y : D.Derivs (Point d)) (x : Point d) :=
  ∑ i, u x i • Y i x

theorem pointConv_pair (u : D.VelocityFour) (Y : D.Derivs (Point d)) (z : D.VelocityFour) :
    Integrable (fun x => ⟪pointConv u Y x,z x⟫) D.bulk ∧
      D.mixedTrilinear u Y z = ∫ x, ⟪pointConv u Y x,z x⟫ ∂D.bulk := by
  have hi (i : Fin d) := D.convection_integrable i u (Y i) z
  simp only [pointConv,sum_inner,real_inner_smul_left,D.mixedTrilinear_apply]
  exact ⟨integrable_finsetSum _ (fun i _ => hi i),
    (integral_finsetSum _ (fun i _ => hi i)).symm⟩

theorem pointConv_smooth {u : D.VelocityFour} {X : Point d → Point d}
    {q : D.Jet (Point d)} (hu : ⇑u =ᵐ[D.bulk] X) (hv : D.Represents q W) :
    pointConv u q.snd =ᵐ[D.bulk] fun x => fderiv ℝ W x (X x) := by
  filter_upwards [hu,ae_all_iff.mpr hv.2.2] with x hx he
  unfold pointConv
  conv_rhs => rw [← sum_axis (X x),map_sum]
  simp only [hx,he,map_smul]

theorem bodyJet_convection (hd : d = 2 ∨ d = 3) (G : Background d) (t : ℝ) (z : D.VGraph) :
    D.mixedTrilinear (D.fourEmbed (Point d) hd (bodyJet D G t))
      (bodyJet D G t).val.snd (D.VEmbedFour hd z) =
      ⟪D.VEmbed z,bodySlice D (transport_smooth G).continuous t⟫ := by
  rw [(pointConv_pair _ _ _).2,real_inner_comm,L2.inner_def]
  apply integral_congr_ae
  have hr := bodyJet_rep D G t
  have hu := (fourEmbed_ae hd (bodyJet D G t)).trans hr.2.1
  filter_upwards [pointConv_smooth hu hr,D.VEmbedFour_ae hd z,
    bodySlice_ae D (transport_smooth G).continuous t] with x hx hz ht
  rw [hx,hz,ht]
  rfl

theorem forward_convection [NeZero d] (hd : d = 2 ∨ d = 3)
    (h : D.SmoothSolenoidal (G.slice t)) (v z : D.VGraph) :
    D.mixedTrilinear (D.fourEmbed (Point d) hd (bodyJet D G t))
        v.val.snd (D.VEmbedFour hd z) +
      D.mixedTrilinear (D.VEmbedFour hd v) (bodyJet D G t).val.snd (D.VEmbedFour hd z) =
      ⟪D.VEmbed z,D.VEmbed v - G.forward D t v⟫ := by
  let q := bodyJet D G t
  let y := D.fourEmbed (Point d) hd q
  let w := D.VEmbedFour hd v
  let Z := D.VEmbedFour hd z
  obtain ⟨hi,he⟩ := pointConv_pair y v.val.snd Z
  obtain ⟨hj,he'⟩ := pointConv_pair w q.val.snd Z
  change D.mixedTrilinear y v.val.snd Z + D.mixedTrilinear w q.val.snd Z = _
  rw [he,he',← integral_add hi hj,real_inner_comm,L2.inner_def]
  apply integral_congr_ae
  have hy : ⇑y =ᵐ[D.bulk] G.slice t := (fourEmbed_ae hd q).trans (bodyJet_rep D G t).2.1
  have hw := pointConv_smooth (D.VEmbedFour_ae hd v) (bodyJet_rep D G t)
  filter_upwards [G.forward_vector h v,hy,hw,D.VEmbedFour_ae hd z,
    Lp.coeFn_sub (D.VEmbed v) (G.forward D t v)] with x hx hy' hw' hz hs
  rw [← inner_add_left,show Z x = _ from hz,hs,Pi.sub_apply]
  congr 1
  change _ + pointConv (D.VEmbedFour hd v) (bodyJet D G t).val.snd x = _
  rw [hw',hx]
  unfold pointConv
  simp only [hy']
  abel

end NavierStokes.Remainder
