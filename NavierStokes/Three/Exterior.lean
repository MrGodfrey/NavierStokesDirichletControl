module

public import NavierStokes.Stress.SpinMode

/-! Spatial profiles of finitely many complex exterior oscillations. The Boolean
coordinate is false for the cosine and true for the negative sine. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

/-- One frequency for each complex wave, shared by its two real components. -/
structure Exterior (D : Domain 3) (Q : Set (Point 3)) (ι : Type) where
  n : ι → ℕ
  pos : ∀ i, 0 < n i
  inj : Function.Injective n
  mode : ι → Mode D Q

namespace Exterior

variable (M : Exterior D Q ι)

def H (i : ι × Bool) : 𝓓(D.region, ℝ) :=
  if i.2 then (M.mode i.1).imagInput else (M.mode i.1).realInput

def φ (i : ι × Bool) : Point 3 → ℝ :=
  if i.2 then (M.mode i.1).imagPotential else (M.mode i.1).realPotential

def A (i : ι × Bool) (x : Point 3) : Point 3 :=
  gradient (M.φ i) x + M.H i x • axis 2

def flux (i : ι × Bool) : Point 3 → ℝ :=
  if i.2 then imagFlux D (M.n i.1) (M.mode i.1).realPotential (M.mode i.1).imagPotential
  else realFlux D (M.n i.1) (M.mode i.1).realPotential (M.mode i.1).imagPotential

def b (T : D.TubeWidth) (i : ι × Bool) : Point 3 → Point 3 := T.repair (M.flux i)

theorem rep (i : ι × Bool) : WaveRep D (M.H i) (M.φ i) := by
  rcases i with ⟨i,_|_⟩
  · exact (M.mode i).realRep
  · exact (M.mode i).imagRep

theorem support (i : ι × Bool) : tsupport (M.H i) ⊆ Q := by
  rcases i with ⟨i,_|_⟩
  · exact (M.mode i).realSupport
  · exact (M.mode i).imagSupport

theorem load (i : ι × Bool) : WallLoad D (M.flux i) := by
  rcases i with ⟨i,_|_⟩
  · exact (M.mode i).realRep.load (M.mode i).imagRep _ _
  · exact (M.mode i).imagRep.load (M.mode i).realRep _ _

theorem velocity (i : ι × Bool) {x : Point 3} (hx : x ∈ closure D.carrier) :
    M.A i x = D.waveVelocity (axis 2) (M.H i) x := by
  rw [A,waveVelocity,(M.rep i).velocity hx]

theorem smooth (i : ι × Bool) : ContDiff ℝ ∞ (M.A i) :=
  (grad_regular (M.rep i).regular).add ((M.H i).contDiff.smul contDiff_const)

theorem tangent (i : ι × Bool) {x : Point 3} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,M.A i x⟫ = 0 := by
  rw [M.velocity i (frontier_subset_closure hx),(M.rep i).boundary hx]
  exact (M.rep i).wall.tangent x hx

end Exterior
end NavierStokes.Three
