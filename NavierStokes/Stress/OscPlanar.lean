module

public import NavierStokes.Stress.OscEntry
public import NavierStokes.Layers.SmallResponse
public import NavierStokes.Strong.Restart
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Strong Iteration

theorem layerSolver [NeZero d] (D : Domain d) {a b : ℝ} (hab : a < b) :
    LayerSolver D a b :=
  fun n A hn hs ht c hc => Layers.small_response D hab n A hn hs ht c hc

def Drives (D : Domain d) (hd : d = 2 ∨ d = 3) :=
  ∀ N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity,
    Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N → Realizes D hd N → Advects D N →
    ∀ Q, D.IsInteriorControl Q → D.ShortDrive N Q

theorem horizontal_entry {P : Domain 2} {Ω : Set (Point 2)} {a b : ℝ}
    (hΩ : P.IsInteriorControl Ω) (h : Drives P (Or.inl rfl)) (hab : a < b)
    {v : P.Path} {x : P.Velocity} (hx : x ∈ P.V) (hv : v b ∈ P.V) :
    InteriorEntry Ω (axis 0) x v a b := by
  obtain ⟨N,hn,hr,ha⟩ := (stokesH2 P).physical_exists (Or.inl rfl)
  exact planar_entry hn hr ha hΩ (h N hn hr ha) (fun _ => layerSolver P) hab hx hv

theorem horizontal_from_gain {P : Domain 2} {Ω : Set (Point 2)}
    (hΩ : P.IsInteriorControl Ω) (h : Drives P (Or.inl rfl))
    (gain : P.ScalarGain Ω (axis 0)) : P.InteriorFromV Ω (axis 0) := by
  obtain ⟨N,hn,hr,ha⟩ := (stokesH2 P).physical_exists (Or.inl rfl)
  exact planar_from_gain hn hr ha hΩ (h N hn hr ha) (fun _ _ => layerSolver P) gain

end
end NavierStokes.Stress.Osc
