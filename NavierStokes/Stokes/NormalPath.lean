module

public import NavierStokes.Stokes.NormalBoundary
public import NavierStokes.Stokes.FiniteEstimate
public import NavierStokes.Strong.Field

/-! # The normalized pressure and pointwise no-slip condition on regular windows -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Strong

open Domain

variable {n : ℕ} [NeZero n] {D : Domain n} {u f : D.Path} {a b T t : ℝ} {I : Set ℝ}

theorem field_boundary_zero (h : ∀ k, SmoothOrder D k u I) (ht : t ∈ I)
    (hv : u t ∈ D.V) {x : Point n} (hx : x ∈ frontier D.carrier) :
    field u (t,x) = 0 := by
  rw [← D.range_VEmbed] at hv
  obtain ⟨w,hw⟩ := hv
  apply PiLp.ext
  intro i
  have hu := component_all h ht i
  rw [field_apply,← hw]
  rw [← hw] at hu
  exact D.highRep_component_zero (D.vToDirichlet w) i hu hx

theorem Window.boundary_zero (h : Window D u a b T) (ht : t ∈ Icc a b)
    {x : Point n} (hx : x ∈ frontier D.carrier) :
    field u (t,x) = 0 := field_boundary_zero h.orders ht (h.values t ht) hx

def pressurePath (D : Domain n) (f : D.Path) (t : ℝ) : D.Bulk ℝ :=
  (D.stokesSolve (f t)).2

def pressureField (D : Domain n) (f : D.Path) (p : SpaceTime n) : ℝ :=
  D.highRep (pressurePath D f p.1) p.2

theorem pressurePath_mass (D : Domain n) (f : D.Path) (t : ℝ) :
    D.scalarMass (pressurePath D f t) = 0 := D.stokesSolve_mass _

theorem pressure_tower (h : ∀ k, SmoothOrder D k f I) :
    ∃ g, Tower D I g ∧ ∀ t ∈ I, g t [] = pressurePath D f t := by
  choose U hU he using h
  let A := D.stokesPressureLift
  have hA := D.stokesPressureLift_apply
  let g := fun t (l : List (Fin n)) => (A l.length (U l.length t)).val ⟨l,Nat.le_succ _⟩
  have hg (t) (ht : t ∈ I) (l : List (Fin n)) :
      High.ofL2 D (g t l) = High.word (High.ofL2 D (pressurePath D f t)) l := by
    rw [pressurePath,← he l.length t ht,← hA]
    exact D.sobolev_word (l.length+1) _ ⟨l,Nat.le_succ _⟩
  refine ⟨g,⟨fun t ht l j => ?_,fun l => ?_⟩,fun t ht => ?_⟩
  · apply (High.deriv_ofL2_iff j (g t l) (g t (j::l))).mp
    rw [hg t ht,hg t ht,High.word]
  · let k := l.length
    let B := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : High.Words n (k+1) => D.Bulk ℝ) (⟨l,Nat.le_succ _⟩ : High.Words n (k+1))
    exact (B ∘L (D.sobolev (k+1)).subtypeL ∘L A k).contDiff.comp_contDiffOn (hU k)
  · exact High.ofL2_injective D (hg t ht [])

theorem pressureField_smooth (ho : IsOpen I) (h : ∀ k, SmoothOrder D k f I) :
    ContDiffOn ℝ ∞ (pressureField D f) (I ×ˢ closure D.carrier) := by
  obtain ⟨g,hg,he⟩ := pressure_tower h
  refine (hg.joint_smooth ho []).congr fun p hp => ?_
  rw [pressureField,joint,he p.1 hp.1]

theorem pressureField_ae (h : ∀ k, SmoothOrder D k f I)
    (ht : t ∈ I) :
    (fun x => pressureField D f (t,x)) =ᵐ[D.bulk] pressurePath D f t := by
  obtain ⟨g,hg,he⟩ := pressure_tower h
  exact HasAllGrad.highRep_smoothOn (u := pressurePath D f t) ⟨g t,he t ht,hg.grad t ht⟩ |>.2

theorem pressureField_mean (h : ∀ k, SmoothOrder D k f I)
    (ht : t ∈ I) :
    ∫ x, pressureField D f (t,x) ∂D.bulk = 0 := by
  rw [integral_congr_ae (pressureField_ae h ht),← D.scalarMass_eq,pressurePath_mass]

end NavierStokes.Strong
