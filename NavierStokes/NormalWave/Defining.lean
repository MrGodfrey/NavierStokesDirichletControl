module

public import NavierStokes.NormalWave.ProjectionCalculus
public import NavierStokes.Layers.CollarNeumann
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed smooth lifting of scalar boundary data

Multiplication by a defining function lifts the normal derivative. The estimate does not require
bounds for the data outside the fluid domain.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain MeasureTheory

variable {D : Domain d} {J : Set ℝ} {q : SpaceTime d → ℝ}
  {k : ℕ} {B : ℝ} {x : Point d}

def defining (T : D.TubeWidth) := T.seed (fun _ => 1)

theorem defining_smooth (T : D.TubeWidth) : ContDiff ℝ ∞ (defining T) :=
  T.seed_smooth contDiffOn_const

theorem defining_zero (T : D.TubeWidth) (hx : x ∈ frontier D.carrier) :
    defining T x = 0 := by
  have hz : T.primitive 0 = 0 := T.primitive_near.self_of_nhds
  simp [defining,TubeWidth.seed,TubeWidth.Weight.pull,TubeWidth.seedWeight,
    indicator_of_mem (T.wall_subset hx),T.depth_wall hx,hz]

def inheritNormal (T : D.TubeWidth) (q : SpaceTime d → ℝ) (z : SpaceTime d) :=
  defining T z.2 * q z

theorem inheritNormal_wall (T : D.TubeWidth) (h : ContDiff ℝ ∞ q) (t : ℝ)
    (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,gradField (inheritNormal T q) (t,x)⟫ = q (t,x) := by
  have hd : ⟪D.normal x,gradient (defining T) x⟫ = 1 :=
    T.seed_normal contDiffOn_const hx
  rw [real_inner_comm,inner_gradient_left] at hd
  change ⟪D.normal x,gradient (fun y => defining T y * sectionAt q t y) x⟫ = _
  rw [real_inner_comm,inner_gradient_left,
    fderiv_fun_mul ((defining_smooth T).differentiable (by simp) x)
      ((section_smooth h t).differentiable (by simp) x),defining_zero T hx]
  simp [hd,sectionAt]

theorem inheritNormal_bound (T : D.TubeWidth) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : SpaceTime d → ℝ} {B : ℝ},
      Envelope D k q B → Envelope D k (inheritNormal T q) (C*B) := by
  obtain ⟨A,hA,ha⟩ := jet_fixed (defining_smooth T) D.compact_closure k
  have h : Envelope D k (fun z => defining T z.2) A :=
    ⟨(defining_smooth T).comp contDiff_snd,ha⟩
  exact ⟨2^k*A,by positivity,fun hq => h.real_mul hq⟩

theorem Quiet.inherit_normal (h : Quiet D J q) (T : D.TubeWidth) :
    Quiet D J (inheritNormal T q) := by
  intro t ht y hy
  simp [inheritNormal,h t ht y hy]

end NavierStokes.NormalWave
