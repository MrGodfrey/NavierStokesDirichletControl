module

public import NavierStokes.Linear.SmoothingDeliver
public import NavierStokes.Stress.OscEntry

/-! # Planar tracking from the physical strong gap and approximate entry -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Osc Pressure Real
open Stress.BoxVolume
variable {D : Domain 2} {a h r σ δ B : ℝ} {d k : ℕ} {S K : Set (Point 2)}
    {G : Background 2} {x : D.VGraph}
    {f : Fin 2 → Smooth (SpaceTime 2)} {p : Smooth (SpaceTime 2)}
    {W : Fin 4 → Wave D (Ioo a (a+3*h/4)) S 0}

open Iteration

def GapLaw (D : Domain 2) (S : Set (Point 2)) : Prop :=
  ∀ (G : Background 2) (s t : ℝ), s < t → HasCompactSupport G.field →
    (∀ τ ∈ Icc s t, ∀ x ∈ D.carrier, Piola.div (fun y => G.field (τ,y)) x = 0) →
    (∀ τ ∈ Icc s t, ∀ x ∈ frontier D.carrier, G.field (τ,x) = 0) →
    StrongGap D G S s t

variable {s t T : ℝ} {v : D.Path}

theorem physical_window (hw : RegularWindow D v s t T) (hs : s < t) (ht : t ≤ T) :
    ∃ (G : Background 2) (b : ℝ), b ∈ Ioc s t ∧ HasCompactSupport G.field ∧
      Available D planeDim v G s b ∧
      (∀ τ ∈ Icc s b, ∀ x ∈ D.carrier, Piola.div (fun y => G.field (τ,y)) x = 0) ∧
      (∀ τ ∈ Icc s b, ∀ x ∈ frontier D.carrier, G.field (τ,x) = 0) := by
  obtain ⟨G,_,b,hb,hc,he,_,_,ha⟩ := hw.toWindow.prepare planeDim hs ht
  obtain ⟨I,_,_,hI,_,_,_,H⟩ := hw.classical
  refine ⟨G,b,hb,hc,ha,?_,?_⟩
  · intro τ hτ x hx
    have hτ' := Icc_subset_Icc le_rfl hb.2 hτ
    refine solenoidal_div (D := D) ⟨((G.smooth.comp
      ((contDiff_const (c := τ)).prodMk contDiff_id))).contDiffOn,?_⟩ hx
    intro y hy
    have hm : closure D.carrier ∈ 𝓝 y :=
      mem_of_superset (D.isOpen.mem_nhds hy) subset_closure
    refine (Finset.sum_congr rfl ?_).trans
      (((H τ (hI hτ')).2.2 y (subset_closure hy)).1)
    intro i _
    have heq : (fun z => G.field (τ,z) i) =ᶠ[𝓝 y] fun z => Strong.field v (τ,z) i :=
      (eventually_mem_set.mpr hm).mono fun z hz => congrArg (fun w : Point 2 => w i)
        (he (show (τ,z) ∈ Icc s t ×ˢ closure D.carrier from ⟨hτ',hz⟩)).symm
    change fderiv ℝ (fun z => G.field (τ,z) i) y (axis i) = _
    rw [heq.fderiv_eq,partialOn,fderivWithin_of_mem_nhds hm]
  · intro τ hτ x hx
    have hτ' := Icc_subset_Icc le_rfl hb.2 hτ
    exact (he (show (τ,x) ∈ Icc s t ×ˢ closure D.carrier from
      ⟨hτ',frontier_subset_closure hx⟩)).symm.trans ((H τ (hI hτ')).2.1 x hx)

theorem planar_prepared {Ω : Set (Point 2)} (hΩ : D.IsInteriorControl Ω)
    (gap : ∀ S, D.IsInteriorControl S → GapLaw D S)
    (enter : ∀ a b c T : ℝ, 0 < a → a < b → b < c → c < T → ∀ x ∈ D.V, ∀ v : D.Path,
      D.Free v a T → v a ∈ D.V → RegularWindow D v b c T → InteriorEntry Ω (axis 0) x v a b) :
    D.InteriorFromV Ω (axis 0) := by
  obtain ⟨x₀,r,hr,hball⟩ := hΩ.exists_ball
  let K := Metric.closedBall x₀ r
  have hk : IsCompact K := isCompact_closedBall x₀ r
  have hb : D.IsInteriorControl (Metric.ball x₀ r) :=
    ⟨⟨x₀,Metric.mem_ball_self hr⟩,Metric.isOpen_ball,
      Metric.ball_subset_closedBall.trans (hball.trans hΩ.2.2)⟩
  obtain ⟨l,u,hl,hS,hsub⟩ := inner_box hb
  intro a τ T ha haτ hτ x hx v _ hva hV
  obtain ⟨s,t,has,hst,htτ,hw⟩ := regular_window planeDim hva le_rfl haτ hτ.le
  have he := enter a s t T ha has hst (htτ.trans hτ) x hx v hva hV hw
  obtain ⟨G,b,hb,hc,hav,hd,hz⟩ := physical_window hw hst (htτ.trans hτ).le
  obtain ⟨p,C,hp,hrule⟩ := planar_rule hl hS hav (gap _ hS G s b hb.1 hc hd hz)
  refine he.track has.le hb.1 (hb.2.trans htτ.le) hτ.le hw.restart
    (hw.time.continuousOn.mono ((Ioo_subset_Ioo_right hb.2).trans Ioo_subset_Icc_self))
    hk hball hp (C := C) ?_
  intro t h m r z ht hh hu ht' hr hr' hg h₀
  obtain ⟨ζ,w,y,hw,hζ,hy⟩ := hrule t h m r z ht hh hu ht' hr hr' hg h₀
  exact ⟨ζ,w,y,hw,⟨hζ.1,hζ.2.1,hζ.2.2.trans (prod_mono (Subset.refl _)
    (hsub.trans Metric.ball_subset_closedBall))⟩,hy⟩

end Smoothing
end NavierStokes.Linear
