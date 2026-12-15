module

public import NavierStokes.Theorems.InteriorEntry
public import NavierStokes.Equations.InteriorDensity
public import NavierStokes.Spaces.HDensity

/-! # Theorem 1.4 — scalar interior density at every prescribed time

We prove this independently of the exact tracking iteration. A prefix of a
free Leray–Hopf solution supplies an admissible form state. The control on
the remaining interval steers that state to within the prescribed tolerance
in H¹. Only targets outside V use a separate density argument. -/

@[expose] public section

open Set

namespace NavierStokes

noncomputable section

variable {d : ℕ} {D : Domain d} {Q : Set (Point d)} {e : Point d}
    {T η : ℝ} {x y : D.Velocity}

theorem Domain.scalar_reach_near (hd : d = 2 ∨ d = 3)
    (he : ‖e‖ = 1) (hQ : D.IsInteriorControl Q)
    (hT : 0 < T) (hx : x ∈ D.H) (hy : y ∈ D.V) (hη : 0 < η) :
    ∃ z, D.InteriorReach Q e T x z ∧ dist z y < η ∧ D.SmallH1 (z-y) η := by
  obtain ⟨w,hw⟩ := D.exists_lerayHopf hd hT hx continuous_zero
  obtain ⟨a,ha,hwv⟩ := exists_time hw.dirichlet le_rfl hT le_rfl
  obtain ⟨ζ,u,hζ,hu,_,hs⟩ := Domain.scalar_entry (v := fun _ => y)
    hd he hQ ha.2 hwv hy η hη
  have hw' : D.LerayHopf x (scalarForce e ζ) w 0 a := by
    apply (hw.shorten ha.2.le).congr_force
    intro r hr z
    change (0 : Point d) = ζ (r,z) • e
    rw [hζ.zero_outside (fun h => hr.2.not_ge h.1.le),zero_smul]
  exact ⟨u T,⟨ζ,_,hζ.enlarge ha.1.le le_rfl,hw'.join hu ha.1.le ha.2.le
    hu.initial.symm (hζ.1.continuous.smul continuous_const),joinPath_right ha.2⟩,hs.dist_lt,hs⟩

/-- Theorem 1.4 of the paper, for all stated domains, directions, data and times. -/
theorem interiorDensity : Targets.InteriorDensity := by
  intro d hd D e he Q hQ T hT x hx y hy η hη
  have : NeZero d := ⟨by omega⟩
  obtain ⟨z,⟨ζ,u,hζ,hu,hz⟩,he',hmore⟩ := Control.extend_target
    (P := D.InteriorReach Q e T x) (extra := fun u y ε => D.SmallH1 (u-y) ε)
    (fun _ hv _ hp => Domain.scalar_reach_near hd he hQ hT hx hv hp)
    (D.H_subset_closure_V hy) hη
  subst z
  rw [dist_eq_norm] at he'
  exact ⟨ζ,u,hζ,hu,he',hmore⟩

end
end NavierStokes
