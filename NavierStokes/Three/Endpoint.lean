module

public import NavierStokes.Three.Cost
public import NavierStokes.Three.WallSignal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Duality and smoothing of the final eighth for a quantitative strong response. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

open Strong Pressure Iteration
variable [Fintype ι] [Fintype J] {M : Exterior D Q ι} {T : D.TubeWidth} {l : J → ℕ}
    {s t : ℝ} {G : Background 3}
attribute [local instance] Smoothing.compactCarrier

set_option maxHeartbeats 800000 in
theorem endpoint (hQ : closure Q ⊆ D.carrier) (hgap : Three.StrongGap G M T l s t)
    (hl : Function.Injective l) (hl' : ∀ i, 0 < l i) (k : ℕ) :
    ∃ (Y : Factors) (L ε : ℝ), 0 ≤ L ∧ 0 < ε ∧
      ∀ {a h B δ C r σ : ℝ}, s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → B ∈ Icc 0 1 →
      δ ∈ Ioc 0 1 → δ ≤ ε → B*δ⁻¹^18 ≤ 1 → (∀ i, ((M.n i:ℝ)+1)*δ^6 ≤ 1) →
      ∀ {α : ι → Smooth ℝ} {W : J → Wave D (Ioo a (a+2*h/3)) Q 2}
        {f g E : Fin 3 → Smooth (SpaceTime 3)} {p F : Smooth (SpaceTime 3)}
        {K : Set (Point 3)} {x : D.VGraph} {u w : ℝ → D.VGraph} {d e : D.Path}
        {P : Strong.Force D.Velocity a (a+h)} {n : ℕ},
      Fixed M T n C → k+2 ≤ n → 3 ≤ n → Data M T n B δ α W f g p F E →
      SmoothControl D G K a h x σ r (assemble f).uncurry u e → ‖x‖ ≤ B^2 →
      let hf := (singleForce_smooth 2 (M.control α δ l W F)).continuous
      let m := max ‖x‖ ‖body D hf a (a+h)‖
      ‖body D hf a (a+h)‖ ≤ 1 → m^2 ≤ B*δ*√δ →
      Perturbation dim3 (G.forward D) a (a+h) x (bodySlice D hf) w d P m →
      Propagates w (bodySlice D hf) a (a+h) →
        ‖w (a+h)‖ ≤ Y.cost D (Fintype.card (Index ι J)) k C L h δ B r σ := by
  obtain ⟨L,ε,κ,hL,hε,hκ,H⟩ := hgap
  obtain ⟨X,_,hX⟩ := exists_drift_bound s t (G.forward_smooth D).continuous
  obtain ⟨Z,_,hZ⟩ := exists_drift_bound s t (G.backward_smooth D).continuous
  obtain ⟨c,hc,N,hN⟩ := profile D G s t k
  obtain ⟨R,hR,m,hm⟩ := profile_cost D G dim3 s t
  obtain ⟨A,hA,j,hj⟩ := data_layer_tests G M T l s t hQ hκ hL
  let Y : Factors := ⟨⟨X,Z,c,N,R,m,hc,hR⟩,A,j,hA⟩
  refine ⟨Y,L,ε,hL,hε,?_⟩
  intro a h B δ C r σ ha hb hh hB hd he hs hn α W f g E p F K x u w d e P n
    hC hk h₃ hw hu hx hf m₀ h₁ h₂ hp hg
  obtain ⟨Z',V,hV,hv,hz,herror,htail⟩ := H ha hb hh hB hd he hs (hw.lower h₃) hx h₁ h₂ hp hg
  have h₀ := hh.1
  have hδ := hd.1
  have hB' := hB.1
  have hC' := hC.large
  have hi : Ioo a (a+2*h/3) ⊆ Ioo a (a+3*h/4) := Ioo_subset_Ioo_right (by linarith)
  obtain ⟨z,P',H',R',hinput⟩ := hw.input hC hB' hd hk hi l (bodySlice_ae D hu.smooth.continuous)
  have htest := hN ha hb hh hinput (M.phases hl hl' hd hn) (by positivity) (by positivity)
  let U := fun i => spatialPath D 2 (M.profile_smooth T α δ W i)
  have hmode (τ : ℝ) (_ : τ ∈ Ioo a (a+3*h/4)) :=
    M.mode_image T α δ l W τ (U := U) (fun i => spatialPath_ae D 2 _ τ)
  have hwtest := hj ha hb hh hB' hd (hw.lower h₃) hV hv hmode hz
  have hsize := fun τ hτ => hw.size hC hB' hd l hκ hL (hv τ hτ) (hz τ hτ)
  have hearly := hm ha hb hh (hwtest.add htest) (bodySlice_continuous D hf)
    (bodySlice_continuous D hu.smooth.continuous) hp.equation.strong.continuous hsize herror
  refine hu.gain hf hp hg hh (hX.restrict ha hb) (hZ.restrict ha hb) ?_ htail
    (Y.early_nonneg D (Fintype.card (Index ι J)) k hC' hL h₀ hδ hB') hearly
  intro z hz'
  have ht := ((hw.inside l).2 (singleForce_support 2 _ hz')).1.2
  linarith

end NavierStokes.Three
