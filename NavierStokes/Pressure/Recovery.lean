module

public import NavierStokes.Pressure.GlobalInverse

/-!
# Pressure recovery on a connected cylinder

A vector of distributions is a spatial gradient exactly when its
action on all spatially divergence-free tests vanishes. The local
inverses need not agree on overlapping compact supports. The kernel
condition makes their scalar actions agree, and the universal property
of test functions then supplies a continuous distribution. This
construction fixes the pressure gauge with one spatial unit density.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open TopologicalSpace Set
open scoped Distributions

variable {d : ℕ} {D : Domain d} {a b : ℝ}

/-- Spatial divergence, as a scalar test on the original cylinder. -/
def divTest (X : Fin d → D.Test a b) : D.Test a b := ∑ i, Domain.dx i (X i)

theorem divTest_apply (X : Fin d → D.Test a b) (z : SpaceTime d) :
    divTest X z = ∑ i, Domain.dx i (X i) z := by
  simp only [divTest, sum_apply]

theorem divTest_sub (X Y : Fin d → D.Test a b) : divTest (X - Y) = divTest X - divTest Y := by
  simp only [divTest, Pi.sub_apply, Domain.dx, map_sub, Finset.sum_sub_distrib]

/-- This is the kernel condition, with no assumption about gradients
or the existence of a pressure. -/
def SolenoidalTests (R : Fin d → D.Test a b →L[ℝ] ℝ) : Prop :=
  ∀ X : Fin d → D.Test a b, divTest X = 0 → ∑ i, R i (X i) = 0

variable {R : Fin d → D.Test a b →L[ℝ] ℝ}

theorem SolenoidalTests.congr_div (h : SolenoidalTests R) {X Y : Fin d → D.Test a b}
    (he : divTest X = divTest Y) : ∑ i, R i (X i) = ∑ i, R i (Y i) := by
  have hz := h (X - Y) (by rw [divTest_sub, he, sub_self])
  simpa only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib, sub_eq_zero] using hz

variable (A : Cell D) {K : Compacts (SpaceTime d)}

def inverseOn (hK : (K : Set (SpaceTime d)) ⊆ D.cylinder a b) :
    Fin d → 𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] D.Test a b :=
  (divergence_inverse A hK).choose

theorem inverseOn_div (hK : (K : Set (SpaceTime d)) ⊆ D.cylinder a b)
    (φ : 𝓓_{K}(SpaceTime d, ℝ)) (z : SpaceTime d) :
    divTest (fun i => inverseOn A hK i φ) z = φ z - A.ρ z.2 * sliceMass φ z.1 := by
  rw [divTest_apply]
  exact (divergence_inverse A hK).choose_spec φ z

/-- The inverse selected using a test's own support. This selection is
not asserted linear before applying the functional. -/
def select (φ : D.Test a b) (i : Fin d) : D.Test a b :=
  inverseOn A (K := testSupport φ) φ.tsupport_subset i (onSupport φ)

theorem select_div (φ : D.Test a b) (z : SpaceTime d) :
    divTest (select A φ) z = φ z - A.ρ z.2 * sliceMass φ z.1 :=
  inverseOn_div A φ.tsupport_subset (onSupport φ) z

/-- Only the scalar action matters. It is independent of the compact
support used to construct the lifted vector test. -/
theorem compatible (h : SolenoidalTests R) (hK : (K : Set (SpaceTime d)) ⊆ D.cylinder a b)
    (φ : 𝓓_{K}(SpaceTime d, ℝ)) :
    ∑ i, R i (select A (TestFunction.ofSupportedIn hK φ) i) =
      (∑ i, R i ∘L inverseOn A hK i) φ := by
  rw [sum_apply]
  simp only [ContinuousLinearMap.comp_apply]
  apply h.congr_div (Y := fun i => inverseOn A hK i φ)
  apply TestFunction.ext
  intro z
  rw [select_div, inverseOn_div]
  rfl

def recovered (h : SolenoidalTests R) : D.Test a b →L[ℝ] ℝ :=
  TestFunction.limitCLM ℝ
    (fun φ => ∑ i, R i (select A φ i))
    (fun _ hK => ∑ i, R i ∘L inverseOn A hK i)
    (fun _ hK => compatible A h hK)

theorem recovered_div (h : SolenoidalTests R) (X : Fin d → D.Test a b) :
    recovered A h (divTest X) = ∑ i, R i (X i) := by
  have hm (t : ℝ) : sliceMass (divTest X) t = 0 := by
    have hi (i : Fin d) (_ : i ∈ Finset.univ) :
        MeasureTheory.Integrable (fun y => Domain.dx i (X i) (t,y)) :=
      slice_integrable (Domain.dx i (X i)).hasCompactSupport
        (Domain.dx i (X i)).contDiff.continuous t
    unfold sliceMass
    simp only [divTest_apply]
    rw [MeasureTheory.integral_finsetSum _ hi]
    exact Finset.sum_eq_zero fun i _ => domain_dx_mass i (X i) t
  apply h.congr_div (X := select A (divTest X)) (Y := X)
  apply TestFunction.ext
  intro z
  rw [select_div, hm, mul_zero, sub_zero]

theorem recovered_dx (h : SolenoidalTests R) (i : Fin d) (φ : D.Test a b) :
    recovered A h (Domain.dx i φ) = R i φ := by
  let X : Fin d → D.Test a b := fun j => if j = i then φ else 0
  have div : divTest X = Domain.dx i φ := by
    rw [divTest, Finset.sum_eq_single i]
    · simp [X]
    · intro j _ hji
      simp only [X, ite_eq_right hji, Domain.dx, map_zero]
    · simp
  rw [← div, recovered_div, Finset.sum_eq_single i]
  · simp [X]
  · intro j _ hji
    simp only [X, ite_eq_right hji, map_zero]
  · simp

/-- The sign convention is that of the momentum identity tested after
moving derivatives to the scalar test. -/
theorem pressure_iff :
    (∃ p : D.Pressure a b, ∀ i φ, R i φ = p (Domain.dx i φ)) ↔ SolenoidalTests R := by
  constructor
  · rintro ⟨p,hp⟩ X hx
    simp only [hp, ← map_sum]
    change p (divTest X) = 0
    rw [hx,map_zero]
  · intro h
    obtain ⟨B⟩ := cell_nonempty D
    let L := recovered B h
    exact ⟨⟨L.toLinearMap,L.continuous⟩, fun i φ => (recovered_dx B h i φ).symm⟩

end
end NavierStokes.Pressure
