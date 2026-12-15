module

public import NavierStokes.BoundaryDirection.WallTransport
public import NavierStokes.Energy.GraphTestStage
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong BoundaryDirection Pressure Stress NormalWave
open Remainder (bodyJet bodyJet_rep)
variable {d : ℕ} [NeZero d] {D : Domain d} {a b t h S J T : ℝ}
  {G : Background d} {z : D.gradientGraph (Point d)} {v e : D.Path}
  {P : ℝ → Point d → ℝ} {K Γ : Set (Point d)} {x : D.VGraph} {m : ℕ}


omit [NeZero d] in
theorem SelfAt.pair (hd : d=2 ∨ d=3) {c : D.Velocity} (h : SelfAt D z c)
    (y : D.VGraph) :
    D.mixedTrilinear (D.fourEmbed (Point d) hd z) z.val.snd (D.VEmbedFour hd y) =
      ⟪c,D.VEmbed y⟫ := by
  rw [D.mixedTrilinear_inner]
  let f := fun j => D.flux j (D.fourEmbed (Point d) hd z) (D.VEmbedFour hd y)
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun j _ => L2.integrable_inner (𝕜 := ℝ) (z.val.snd j) (f j))]
  apply integral_congr_ae
  filter_upwards [h,ae_all_iff.mpr (fun j => D.flux_ae j
    (D.fourEmbed (Point d) hd z) (D.VEmbedFour hd y)),D.VEmbedFour_ae hd y,
      fourEmbed_ae hd z] with x hx hf hy hz
  rw [hx,sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [hf,hy,hz,real_inner_smul_left,real_inner_smul_right]
  rfl

set_option maxHeartbeats 600000 in
theorem exact_rate (hd : d=2 ∨ d=3) (hG : D.SmoothSolenoidal (G.slice t))
    (hp : ContDiff ℝ ∞ P.uncurry) (he : ∀ x ∈ D.carrier, D.pointNS G.slice P t x = 0)
    (hz : D.DivFree (D.H1Embed z))
    {q : D.Bulk ℝ} {c r : D.Velocity} (hc : SelfAt D z c)
    (hm : MomentumAt D G t z.val r q (-c)) (y : D.VGraph) :
    fullRate hd (bodyJet D G t+z) y = -⟪D.VEmbed y,bodyRate D G t+r⟫ := by
  have hp' : ContDiff ℝ ∞ (P t) := hp.comp (contDiff_const.prodMk contDiff_id)
  have hq := D.continuous_mem_bulk hp'.continuous
  have ht := D.continuous_mem_bulk
    (((G.slice_smooth t).continuous_fderiv (by simp)).clm_apply (G.slice_smooth t).continuous)
  let A := ht.toLp _
  have ha : ⇑A =ᵐ[D.bulk] Osc.transport G.slice t := ht.coeFn_toLp
  have hr : ⇑A =ᵐ[D.bulk] fun x => -counter G G (t,x) + gradient (P t) x := by
    filter_upwards [ha,ae_restrict_mem D.isOpen.measurableSet] with x hx hmem
    rw [hx,counter_classical hG (Osc.solenoidal_div hG hmem) hmem]
    have hh := he x hmem
    rw [Osc.pointNS_eq] at hh
    unfold Osc.mixed
    change _ = _ + (Osc.transport G.slice t x + Osc.transport G.slice t x) + _
    rw [show Osc.heat D G.slice t x = -(Osc.transport G.slice t x) - gradient (P t) x by
      calc
        _ = (Osc.heat D G.slice t x + Osc.transport G.slice t x + gradient (P t) x) -
          Osc.transport G.slice t x - gradient (P t) x := by abel
        _ = _ := by rw [hh,zero_sub]]
    abel
  have h₁ := body_momentum_pressure D G G t hp' hq.coeFn_toLp hr
  have hu := (h₁.sum hm) (D.vToDirichlet y)
  have hx : D.traceDerivs (D.vToDirichlet y).val.snd = 0 :=
    congrArg Subtype.val ((D.divergence_eq_zero_iff (D.vToDirichlet y)).mpr y.property)
  rw [hx,inner_zero_right,sub_zero,map_add] at hu
  have ha' : transport D G t (bodyJet D G t).val = A+A := by
    apply Lp.ext
    filter_upwards [transport_ae D G G t,ha,Lp.coeFn_add A A,
      ae_restrict_mem D.isOpen.measurableSet] with x hx hr hA hmem
    rw [hx,hA,Pi.add_apply,hr,conv_classical G (Osc.solenoidal_div hG hmem)]
    rfl
  rw [ha',show (D.vToDirichlet y).val = y.val from rfl] at hu
  rw [fullRate,(total_self hG hz hc ha).pair hd,real_inner_comm _ y.val.snd,real_inner_comm _ (D.VEmbed y)]
  change ⟪((bodyJet D G t).val+z.val).snd,y.val.snd⟫ +
    ⟪A+c+transport D G t z.val,D.VEmbed y⟫ = -⟪bodyRate D G t+r,D.VEmbed y⟫
  rw [hu]
  simp only [inner_sub_left,inner_add_left,inner_neg_left,D.VEmbed_apply]
  abel

end NavierStokes.Linear.Boundary
