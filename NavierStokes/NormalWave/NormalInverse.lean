module

public import NavierStokes.NormalWave.Defining
public import NavierStokes.NormalWave.ProjectionData
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative inverse with an inhomogeneous normal derivative

A fixed lift of the boundary datum reduces both applications to the same homogeneous inverse.
The compatibility condition is expressed as zero total flux of the remaining velocity.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain MeasureTheory

variable {D : Domain d} {J : Set ℝ} {q : SpaceTime d → ℝ} {F : SpaceTime d → Point d}
  {k : ℕ} {B : ℝ} {x : Point d}

theorem divField_sub {G : SpaceTime d → Point d} (h : ContDiff ℝ ∞ F)
    (g : ContDiff ℝ ∞ G) (t : ℝ) (x : Point d) :
    divField (fun z => F z - G z) (t,x) = divField F (t,x) - divField G (t,x) := by
  change Piola.div (fun y => sectionAt F t y - sectionAt G t y) x = _
  unfold divField Piola.div
  rw [fderiv_fun_sub ((section_smooth h t).differentiable (by simp) x)
    ((section_smooth g t).differentiable (by simp) x),map_sub]

theorem compatible [NeZero d] (T : D.TubeWidth) (h : ContDiff ℝ ∞ F)
    (g : ContDiff ℝ ∞ q) (t : ℝ)
    (hz : (∫ x, ⟪D.normal x,F (t,x)⟫ - q (t,x) ∂D.surface) = 0) :
    (∫ x, divField (fun z => F z - gradField (inheritNormal T q) z) (t,x) ∂D.bulk) = 0 := by
  have hp : ContDiff ℝ ∞ (inheritNormal T q) :=
    ((defining_smooth T).comp contDiff_snd).mul g
  have hg := (section_smooth h t).sub (grad_smooth (section_smooth hp t))
  have he := Piola.gauss D hg
  apply (mul_eq_zero.mp (he.symm.trans ((integral_congr_ae ?_).trans hz))).resolve_left
    (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
  filter_upwards [D.ae_boundary] with x hx
  change ⟪D.normal x,F (t,x) - gradField (inheritNormal T q) (t,x)⟫ = _
  rw [inner_sub_right,inheritNormal_wall T g t hx]

theorem normal_inverse [NeZero d] (D : Domain d) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), k ≤ n ∧ 0 ≤ C ∧ ∀ {J : Set ℝ}, IsCompact J →
      ∀ {F : SpaceTime d → Point d} {q : SpaceTime d → ℝ} {B : ℝ}, 0 ≤ B →
      Envelope D n F B → Quiet D J F → Envelope D n q B → Quiet D J q →
      (∀ t : ℝ, (∫ x, ⟪D.normal x,F (t,x)⟫ - q (t,x) ∂D.surface) = 0) →
      ∃ p : SpaceTime d → ℝ, Envelope D (k+1) p (C*B) ∧ Quiet D J p ∧
        (∀ t x, x ∈ D.carrier → divField (gradField p) (t,x) = divField F (t,x)) ∧
        ∀ t x, x ∈ frontier D.carrier → ⟪D.normal x,gradField p (t,x)⟫ = q (t,x) := by
  obtain ⟨T⟩ := D.tubeWidth_exists
  obtain ⟨m,C,hC,hn⟩ := neumann_inverse D (k+1)
  let n := m+k+2
  have hmk : m+2 ≤ n := by unfold n; omega
  have hk : k+1 ≤ n := by unfold n; omega
  obtain ⟨A,hA,ha⟩ := inheritNormal_bound T n
  refine ⟨n,A+C*(d*(1+d*A)),(Nat.le_succ k).trans hk,by positivity,?_⟩
  intro J hJ F q B hB hf hF hq hQ hz
  let u := inheritNormal T q
  have hu : Envelope D n u (A*B) := ha hq
  have hg : Envelope D (m+1) (gradField u) (d*(A*B)) := (hu.lower hmk).gradient
  let X (z) := F z - gradField u z
  have hX : Quiet D J X := by
    intro t ht x hx
    exact sub_eq_zero.mpr ((hF t ht x hx).trans
      (((hQ.inherit_normal T).gradient hu.smooth) t ht x hx).symm)
  have hx : Envelope D (m+1) X (B+d*(A*B)) :=
    (hf.lower ((Nat.le_succ _).trans hmk)).sub hg
  obtain ⟨v,hv,hV,he,hw⟩ := hn hJ (by positivity) hx.divergence
    (hX.divergence hx.smooth) (fun t => compatible T hf.smooth hq.smooth t (hz t))
  refine ⟨fun z => u z + v z,((hu.lower hk).add hv).mono (le_of_eq (by ring)),?_,?_,?_⟩
  · intro t ht x hx'
    simp only [hV t ht x hx',add_zero]
    exact hQ.inherit_normal T t ht x hx'
  · intro t x hx'
    change scalarLap (fun y => sectionAt u t y + sectionAt v t y) x = _
    rw [scalarLap_add (section_smooth hu.smooth t) (section_smooth hv.smooth t),
      he t x hx',show divField X (t,x) = _ from divField_sub hf.smooth hg.smooth t x]
    exact add_sub_cancel _ _
  intro t x hx'
  change ⟪D.normal x,gradient (fun y => sectionAt u t y + sectionAt v t y) x⟫ = _
  rw [grad_add (section_smooth hu.smooth t) (section_smooth hv.smooth t),inner_add_right,
    hw t x hx',add_zero]
  exact inheritNormal_wall T hq.smooth t hx'

end NavierStokes.NormalWave
