module

public import NavierStokes.Pressure.Transfer
public import NavierStokes.Equations.Weak

/-!
# Local pressure operators on a domain

All identities use the spatial test derivative of the weak momentum
equation. Overlapping balls admit the same normalized density regarded
as a test on either ball.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory Metric TopologicalSpace
open scoped Distributions

variable {d : ℕ} {c c' : Point d} {r r' : ℝ}

theorem shared_density (hne : (ball c r ∩ ball c' r').Nonempty) :
    ∃ (ρ : 𝓓(openBall c r, ℝ)) (σ : 𝓓(openBall c' r', ℝ)),
      ⇑ρ = ⇑σ ∧ (∫ y, ρ y) = 1 ∧ (∫ y, σ y) = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, h⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball) x hx
  obtain ⟨τ, ht⟩ := exists_density x hs
  exact ⟨⟨τ, τ.contDiff, τ.hasCompactSupport, fun _ hy => (h (τ.tsupport_subset hy)).1⟩,
    ⟨τ, τ.contDiff, τ.hasCompactSupport, fun _ hy => (h (τ.tsupport_subset hy)).2⟩, rfl, ht, ht⟩

def interval (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩

variable {D : Domain d} {a b : ℝ} {K : Compacts (SpaceTime d)}

theorem in_domain (h : ball c r ⊆ D.carrier) :
    cylinder (interval a b) c r ≤ D.cylinder a b := prod_mono (Subset.refl _) h

theorem domain_time (z : SpaceTime d) (hz : z ∈ D.cylinder a b) : z.1 ∈ interval a b := hz.1

theorem domain_dx_mass (i : Fin d) (f : D.Test a b) (t : ℝ) :
    sliceMass (Domain.dx i f) t = 0 := sliceMass_dx i f t

def solveDomain (hr : 0 < r) (h : ball c (3*r) ⊆ D.carrier)
    (hK : (K : Set (SpaceTime d)) ⊆ cylinder (interval a b) c r)
    (ρ : 𝓓(openBall c r, ℝ)) (i : Fin d) :
    𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] D.Test a b :=
  solveOnCompact hr (in_domain h) hK ρ i

theorem solveDomain_div (hr : 0 < r) (h : ball c (3*r) ⊆ D.carrier)
    (hK : (K : Set (SpaceTime d)) ⊆ cylinder (interval a b) c r)
    (ρ : 𝓓(openBall c r, ℝ)) (hρ : (∫ y, ρ y) = 1)
    (f : 𝓓_{K}(SpaceTime d, ℝ)) (z : SpaceTime d) :
    (∑ i, Domain.dx i (solveDomain hr h hK ρ i f) z) = f z - ρ z.2 * sliceMass f z.1 :=
  solveOnCompact_div hr (in_domain h) hK ρ hρ f z

def transferDomain (hr : 0 < r) (h : ball c (3*r) ⊆ D.carrier)
    (ρ σ : 𝓓(openBall c r, ℝ)) (i : Fin d) : D.Test a b →L[ℝ] D.Test a b :=
  transferCLM hr domain_time (in_domain h) ρ σ i

theorem transferDomain_div (hr : 0 < r) (h : ball c (3*r) ⊆ D.carrier)
    (ρ σ : 𝓓(openBall c r, ℝ)) (hρ : (∫ y, ρ y) = 1) (hσ : (∫ y, σ y) = 1)
    (f : D.Test a b) (z : SpaceTime d) :
    (∑ i, Domain.dx i (transferDomain hr h ρ σ i f) z) =
      (ρ z.2 - σ z.2) * sliceMass f z.1 :=
  transferCLM_div hr domain_time (in_domain h) ρ σ hρ hσ f z

end
end NavierStokes.Pressure
