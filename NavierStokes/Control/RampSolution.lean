module

public import NavierStokes.Control.RampEquation
public import NavierStokes.Control.RampEnergy
public import NavierStokes.Control.RampWork
public import NavierStokes.Control.SwitchEquation
public import NavierStokes.Spaces.NormalGraph

/-!
# A single normal ramp and hold for arbitrary incoming and target fields

We first construct the full path, with its pressure and energy inequality.
The cost of the stationary part only depends on the target. All parameters
for the incoming field are fixed before either duration is specified.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3) {Γ : Set (Point d)}
    (w : D.VGraph) {y : D.gradientGraph (Point d)} {h s T α β R : ℝ}

theorem WeakOn.add_continuous {D : Domain d} {u b : D.Path} {a T : ℝ} (hu : D.WeakOn u a T)
    (hb : Continuous b) : D.WeakOn (u + b) a T := by
  intro v
  simp only [Pi.add_apply,inner_add_left]
  exact (hu v).add (hb.inner continuous_const).continuousOn

def rampForce (y : D.gradientGraph (Point d)) (h : ℝ) (z : ℝ → D.VGraph) : ℝ → D.VDual :=
  D.driftForce hd (D.rampDrift hd w y h) (D.rampLoad hd w y h) z

theorem rampSolution (hy : y.val.fst ∈ D.VNormal Γ) (hh : 0 < h) (hT : h ≤ T) :
    ∃ (c : ℝ → D.Wall ℝ) (u : D.Path) (z : ℝ → D.VGraph) (U : D.Path),
      D.NormalControlled Γ (D.VEmbed w) c u 0 T ∧
      MemLp z 2 (timeMeasure 0 T) ∧ MemLp (D.rampForce hd w y h z) 2 (timeMeasure 0 T) ∧
      (∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = U t) ∧
      u - liftPath (D.VEmbed w) y.val.fst h = U ∧ U 0 = 0 ∧ Growth U T ∧
      D.GraphEnergyFrom U z (D.rampForce hd w y h z) 1 0 T := by
  obtain ⟨U,z,hz,hF,h₀,hc,hw,he,hq,hE,hL⟩ := D.solveDrift_global hd (hh.le.trans hT)
    (D.continuous_rampDrift hd w y h).continuousOn (D.rampLoad_memLp hd w y h 0 T)
    (subset_closure D.zero_mem_V)
  let L := liftPath (D.VEmbed w) y.val.fst h
  have hl : Continuous L := continuous_liftPath _ _ _
  have hu : (U+L) 0 = D.VEmbed w := by rw [Pi.add_apply,h₀,zero_add,show L 0 = D.VEmbed w from liftPath_start _ _ _]
  have hu' : U + L - L = U := add_sub_cancel_right U L
  obtain ⟨a,_,_,ha⟩ := (hq.of_ramp hy.1).normalControlled hh hT hy hz
    (u := U+L) (by rw [show U+L - liftPath (D.VEmbed w) y.val.fst h = U from hu']; exact he)
    hu (hc.add hl.continuousWithinAt) (hw.add_continuous hl)
  exact ⟨_,_,z,U,ha,hz,hF,he,hu',h₀,hE.growth_L2 hL hF hz,hE⟩

def rampResidual : D.Velocity → D.VDual :=
  Function.extend D.H1Embed (D.stationaryLoad hd) (fun _ => 0)

theorem rampResidual_apply (y : D.gradientGraph (Point d)) :
    D.rampResidual hd y.val.fst = D.stationaryLoad hd y :=
  D.H1Embed_injective.extend_apply (D.stationaryLoad hd) (fun _ => 0) y

set_option maxHeartbeats 1200000 in
theorem rampSolutions (Γ : Set (Point d)) : D.RampSolutions Γ (D.rampResidual hd) := by
  intro y hy
  obtain ⟨Y,rfl⟩ := (D.range_normalEmbed Γ ▸ hy : y ∈ range (D.normalEmbed Γ))
  let A := Y.val
  have hA : A.val.fst ∈ D.VNormal Γ := hy
  obtain ⟨β,hβ,hhold⟩ := D.holdWork_le hd (D.liftDrift hd A)
  refine ⟨1,2,max 1 β,zero_le_one,le_rfl,?_⟩
  intro v hv
  obtain ⟨w,rfl⟩ := (D.range_VEmbed.symm ▸ hv : v ∈ range D.VEmbed)
  obtain ⟨α,R,hα,hR,hrise⟩ := D.rampWork_bound hd w A
  refine ⟨max 1 (max α R),fun h s hh hs _ => ?_⟩
  obtain ⟨c,u,z,U,hu,hz,hF,he,heq,h₀,hg,hE⟩ :=
    D.rampSolution hd w hA hh (le_add_of_nonneg_right hs.le)
  refine ⟨c,u,z,hu,hz,?_⟩
  change (∀ᵐ r ∂timeMeasure 0 (h+s), D.VEmbed (z r) =
    (u - liftPath (D.VEmbed w) A.val.fst h) r) ∧
    Growth (u - liftPath (D.VEmbed w) A.val.fst h) (h+s) ∧
    RawEnergy (D.rampResidual hd A.val.fst) _ _ _ _ _ _
      (fun t => ‖(u - liftPath (D.VEmbed w) A.val.fst h) t‖ ^ 2)
  rw [heq,D.rampResidual_apply]
  refine ⟨he,hg,?_⟩
  have hstation (r : ℝ) (hr : r ∈ Ioo h (h+s)) :
      let v := z r;
      2 * D.rampForce hd w A h z r v + 2 * ‖D.VEmbed v‖ ^ 2 ≤
        ‖v‖ ^ 2 / 2 + β * ‖D.VEmbed v‖ ^ 2 + 2 * |D.stationaryLoad hd A v| := by
    dsimp only
    rw [rampForce,driftForce,D.hold_driftForce hd w A hh hr.1.le]
    exact hhold _ _
  have hr := hE.rawEnergy hh hs.le hα hβ (norm_nonneg _) hR h₀ hz hF he
    (fun r ht => hrise h hh r ht (z r)) hstation
  exact hr.ramp_standard hh.le hs.le

end NavierStokes.Domain
