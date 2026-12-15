module

public import NavierStokes.Layers.InnerRoster
import Mathlib.Tactic.Module

/-! # Tangential cell solution and its unresolved mean trace -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {D : Domain d} {ε : ℝ} {I J : Type} {x : Point d}

def Roster.particular (D : Domain d) (R : Roster d ε I) : Roster d ε I where
  a i := projected D (R.a i)
  f i := solve (R.f i) 0
  smooth i := projected_smooth D (R.smooth i)
  support i := (projected_support D _).trans (R.support i)
  cell i := (solve_spec (R.cell i) (.const 0)).1

def boundaryResponse (D : Domain d) (b : FourierSum d J) (hb : b.Active ε) : Roster d ε J where
  a j := projected D (b.F j)
  f j := (-1:ℝ) • wallResponse (b.g j)
  smooth j := projected_smooth D (b.smooth j)
  support j := (projected_support D _).trans (hb j)
  cell j := (b.trig j).wall.1.scale _

def Roster.driven (D : Domain d) (R : Roster d ε I) (b : FourierSum d J) (hb : b.Active ε) :=
  (R.particular D).append (boundaryResponse D b hb)

theorem Roster.driven_tangent (D : Domain d) (R : Roster d ε I) (b : FourierSum d J)
    (hb : b.Active ε) : (R.driven D b hb).Tangent D :=
  Roster.Tangent.append (fun i => projected_tangent D (R.a i))
    (fun j => projected_tangent D (b.F j))

variable [Fintype I] [Fintype J]

def Roster.trace (R : Roster d ε I) (t θ : ℝ) (x : Point d) := R.sheet t x 0 θ

theorem Roster.driven_heat (T : D.TubeWidth) (R : Roster d ε I) (b : FourierSum d J)
    (hb : b.Active ε) (t : ℝ) (hx : x ∈ frontier D.carrier) (z θ : ℝ) :
    (R.driven D b hb).wallHeat T t x z θ = -tangentPart D R.sheet t x z θ := by
  rw [driven,append_heat,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,
    wallHeat_eq _ _ t hx,wallHeat_eq _ _ t hx]
  have hs (i) : heat (solve (R.f i) 0) z θ = -R.f i z θ :=
    (solve_spec (R.cell i) (.const 0)).2.1 z θ
  simp only [particular,boundaryResponse,hs,
    fun j => heat_scale (b.trig j).wall.1 (-1) z θ,fun j => (b.trig j).wall.2.1 z θ,
    mul_zero,zero_smul,Finset.sum_const_zero,add_zero]
  simp only [tangentPart,sheet,inner_sum,real_inner_smul_right,Finset.sum_smul,
    ← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [projected]
  module

def Roster.meanDefect (D : Domain d) (R : Roster d ε I) : Flow d :=
  ∑ i, avg (sourceResponse (R.f i) 0) • projected D (R.a i)

def boundaryMean (D : Domain d) (b : FourierSum d J) : Flow d :=
  ∑ j, avg (b.g j) • projected D (b.F j)

def Roster.defect (D : Domain d) (R : Roster d ε I) (b : FourierSum d J) :=
  R.meanDefect D + boundaryMean D b

theorem Roster.driven_trace (D : Domain d) (R : Roster d ε I) (b : FourierSum d J)
    (hb : b.Active ε) (t θ : ℝ) (x : Point d) :
    (R.driven D b hb).trace t θ x = R.defect D b t x -
      wallProjection (D.normalExtension x) (b.eval t θ x) := by
  have hs (i) : solve (R.f i) 0 0 θ = avg (sourceResponse (R.f i) 0) := by
    exact ((solve_spec (R.cell i) (.const 0)).2.2 θ).trans (by simp [avg_const])
  rw [trace,driven,append_sheet]
  simp only [Pi.add_apply,sheet,particular,boundaryResponse,defect,meanDefect,boundaryMean,
    Finset.sum_apply,Pi.smul_apply,FourierSum.eval,map_sum,map_smul,wallProjection_apply,
    hs,fun j => (b.trig j).wall.2.2 θ,smul_eq_mul]
  rw [add_sub_assoc,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [projected]
  module

theorem Roster.moment (D : Domain d) (R : Roster d ε I) (t : ℝ) (x : Point d) (i : Fin d) :
    Moment (fun z θ => tangentPart D R.sheet t x z θ i) (R.meanDefect D t x i) := by
  have h (z θ) : tangentPart D R.sheet t x z θ =
      ∑ j, R.f j z θ • projected D (R.a j) t x := by
    simp only [tangentPart,sheet,inner_sum,real_inner_smul_right,Finset.sum_smul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [projected]
    module
  have hc (v : I → Point d) : (∑ j, v j) i = ∑ j, v j i := by
    rw [← axis_inner,sum_inner]
    simp only [axis_inner]
  simp only [h,meanDefect,Finset.sum_apply,Pi.smul_apply,hc,PiLp.smul_apply,smul_eq_mul]
  simpa only [mul_comm] using Moment.sum fun j =>
    (R.cell j).moment.scale (projected D (R.a j) t x i)

end NavierStokes.Layers
