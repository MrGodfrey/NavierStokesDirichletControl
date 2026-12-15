module

public import NavierStokes.BoundaryDirection.TestingStep
public import NavierStokes.BoundaryDirection.TestingRecover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint wall, strong norm and terminal bounds from the mixed solution -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong BoundaryDirection Pressure NormalWave Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ σ B T L₀ : ℝ}
    {k m : ℕ} {J : Set (Point d)}
    {x : D.VGraph} {U v err : SpaceTime d → Point d}
    (H : WaveStep D J a h σ k m B δ U v err)


variable {C S A Y W : ℝ} {j : ℕ}

set_option maxHeartbeats 650000 in
theorem mixed_finish (D : Domain d) [NeZero d] (G : Background d)
    (hd : d = 2 ∨ d = 3) (s t : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ n : ℕ,
    ∀ {K a h σ m B δ x g err l S T L₀ W Y A P}
      (L : LinearStep D G a h σ x g err l S T L₀)
      (H : WaveStep D K a h σ k m B δ (G.field+L.U) g err)
      {w : ℝ → D.VGraph} {e f : D.Path},
    s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → 0 < σ → 0 ≤ B → 0 < δ →
    MixedCorrection D G a (a+h) (L.u+trialBody H) (L.e+trialRate H) (trialOne H) w e f W Y A →
    StrongState D a (a+h) (L.u+trialBody H+D.toH1Graph ∘ w) (L.e+trialRate H+e) 1 →
    S + bodyCost D * (B*(√δ)⁻¹*δ⁻¹^2) + W ≤ P → B*(√δ)⁻¹*δ⁻¹^(2*m) ≤ P →
    Nonempty (NormalStep D G a h x K m P (C*h⁻¹^n*(T+B*δ^(2*k)+A))) := by
  obtain ⟨N,hn,hr,hadv⟩ := (stokesH2 D).physical_exists hd
  obtain ⟨C,hC,n,hc⟩ := test_endpoint hd G hn hr s t k
  refine ⟨C,hC,n,?_⟩
  intro K a h σ m B δ x g err l S T L₀ W Y A P L H w e f ha hb hh hσ hB hδ hw hz hs hj
  obtain ⟨p,hp⟩ := hw.momentum
  have ht := hh.1
  have hleft : a ≤ a+29*h/32 := by linarith
  have hright : a+29*h/32 ≤ a+h := by linarith
  have hV (u) (hu : u ∈ Icc (a+29*h/32) (a+h)) :
      D.H1Embed ((L.u+trialBody H+D.toH1Graph ∘ w) u) ∈ D.V := by
    rw [trial_last_velocity L H w hu.1]
    exact D.VSpace.add_mem (L.terminal u hu).1 (D.VEmbed_mem (w u))
  obtain ⟨v,r,hv,hval⟩ := hp.tail hz hleft hright hV hd hadv
  have hv' (u) (hu : u ∈ Icc (a+29*h/32) (a+h)) : ‖v u‖ ≤ 1 := by
    change ‖D.toH1Graph (v u)‖ ≤ _
    rw [hval _ hu]
    exact hz.h1 _ (Icc_subset_Icc hleft le_rfl hu)
  have hu : a+15*h/16 ∈ Icc (a+29*h/32) (a+h) := by constructor <;> linarith
  have he : D.massInclusion (v (a+15*h/16)) =
      D.H1Embed (L.u (a+15*h/16))+D.massInclusion (w (a+15*h/16)) :=
    (congrArg D.H1Embed (hval _ hu)).trans (trial_last_velocity L H w hu.1)
  obtain ⟨q,hq,hq'⟩ := hw.test
  have hfinal := hc ha hb hh hσ hδ hB H.oscillation hw.solve hq hq' hv hv'
    (show ‖D.massInclusion (v (a+15*h/16))-D.massInclusion (w (a+15*h/16))‖ ≤ T by
      rw [he,add_sub_cancel_right]
      exact (L.terminal _ hu).2)
  exact ⟨⟨_,_,p,H.g,((L.state.add (trial_state H hh hB)).add hw.state).mono hs,hp,
    trial_initial L H hσ hw,trial_corrected_div L H w,H.control,
    fun y => (H.jets y).mono hj,trial_corrected_trace L H w,
    v (a+h),(hval _ (right_mem_Icc.mpr hright)).symm,hfinal⟩⟩

end NavierStokes.Linear.Boundary
