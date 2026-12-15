module

public import NavierStokes.Layers.InnerNormal
public import NavierStokes.Layers.OuterRun

/-! # Finite separated representations of the sources -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {D : Domain d} {ε : ℝ} {I J : Type} {A : VectorSheet d}

structure Roster (d : ℕ) (ε : ℝ) (I : Type) where
  a : I → Flow d
  f : I → Profile
  smooth : ∀ i, ContDiff ℝ ∞ (a i).uncurry
  support : ∀ i, tsupport (a i) ⊆ Ioo 0 ε
  cell : ∀ i, Cell (f i)

def Roster.Tangent (D : Domain d) (R : Roster d ε I) :=
  ∀ i t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,R.a i t x⟫ = 0

def Roster.append (R : Roster d ε I) (S : Roster d ε J) : Roster d ε (I ⊕ J) where
  a := Sum.elim R.a S.a
  f := Sum.elim R.f S.f
  smooth := by rintro (i|j); exact R.smooth i; exact S.smooth j
  support := by rintro (i|j); exact R.support i; exact S.support j
  cell := by rintro (i|j); exact R.cell i; exact S.cell j

theorem Roster.Tangent.append {R : Roster d ε I} {S : Roster d ε J}
    (h : R.Tangent D) (k : S.Tangent D) : (R.append S).Tangent D := by
  rintro (i|j)
  · exact h i
  · exact k j

theorem projected_support (D : Domain d) (a : Flow d) : tsupport (projected D a) ⊆ tsupport a := by
  apply closure_mono
  intro t h ht
  apply h
  funext x
  simp [projected,show a t = 0 from ht]

theorem finite_support {E : Type} [AddCommMonoid E] [Fintype I] {a : I → ℝ → E}
    (ha : ∀ i, tsupport (a i) ⊆ Ioo 0 ε) : tsupport (fun t => ∑ i, a i t) ⊆ Ioo 0 ε := by
  intro t ht
  by_contra h
  apply notMem_tsupport_iff_eventuallyEq.mpr _ ht
  filter_upwards [eventually_all.mpr fun i => notMem_tsupport_iff_eventuallyEq.mp
    (show t ∉ tsupport (a i) from fun hi => h (ha i hi))] with r hr
  change ∑ i, a i r = 0
  exact Finset.sum_eq_zero fun i _ => hr i

variable [Fintype I] [Fintype J]

def Roster.sheet (R : Roster d ε I) : VectorSheet d :=
  fun t x z θ => ∑ i, R.f i z θ • R.a i t x

theorem Roster.append_sheet (R : Roster d ε I) (S : Roster d ε J) :
    (R.append S).sheet = R.sheet + S.sheet := by
  funext t x z θ
  simp [Roster.sheet,Roster.append,Fintype.sum_sum_type]

theorem roster_exists (hA : Inner ε A) :
    ∃ (I : Type) (_ : Fintype I) (R : Roster d ε I), R.sheet = A := by
  induction hA with
  | @basic a f ha hi hf =>
    refine ⟨Unit,inferInstance,⟨fun _ => a,fun _ => f,fun _ => ha,fun _ => hi,fun _ => hf⟩,?_⟩
    funext t x z θ
    simp [Roster.sheet]
  | add h k ih ik =>
    obtain ⟨I,i,R,hr⟩ := ih
    obtain ⟨J,j,S,hs⟩ := ik
    exact ⟨I ⊕ J,inferInstance,R.append S,by rw [Roster.append_sheet,hr,hs]⟩

def Roster.wallHeat (T : D.TubeWidth) (R : Roster d ε I) : VectorSheet d :=
  ∑ i, T.front (R.a i) (heat (R.f i))

theorem Roster.append_heat (T : D.TubeWidth) (R : Roster d ε I) (S : Roster d ε J) :
    (R.append S).wallHeat T = R.wallHeat T + S.wallHeat T := by
  simp [Roster.wallHeat,Roster.append,Fintype.sum_sum_type]

theorem Roster.wallHeat_eq (T : D.TubeWidth) (R : Roster d ε I) (t : ℝ) {x : Point d}
    (hx : x ∈ frontier D.carrier) (z θ : ℝ) :
    R.wallHeat T t x z θ = ∑ i, heat (R.f i) z θ • R.a i t x := by
  simp only [wallHeat,Finset.sum_apply,front,T.mainWeight_wall _ hx]

end NavierStokes.Layers
