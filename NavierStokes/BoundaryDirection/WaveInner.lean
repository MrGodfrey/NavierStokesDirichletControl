module

public import NavierStokes.BoundaryDirection.WaveHeat
public import NavierStokes.BoundaryDirection.InnerRegular
public import NavierStokes.BoundaryDirection.WaveData
import Mathlib.Tactic.Abel

/-! # Exact separation of the linear and nonlinear layer residuals -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J I : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {M B δ : ℝ} {U Z L A N : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d}

/-- The heat term, transport of the background, and fast quadratic interactions. -/
def interactions (U Z L N : SpaceTime d → Point d) :=
  slow N + mix U N + mix Z L + adv L L

theorem thermal_eq_slow (T : D.TubeWidth) (hN : ContDiff ℝ ∞ N)
    (t : ℝ) (hx : x ∈ D.carrier) :
    T.thermal (sectionAt N) t x = slow N (t,x) := by
  have ht : deriv (fun s => sectionAt N s x) t = NormalOuter.part (1,0) N (t,x) :=
    (ReturnMotion.time_partial (G := sectionAt N) (hN.differentiable (by simp) (t,x))).deriv
  rw [TubeWidth.thermal,ht,lap_at hN t hx]
  rfl

theorem interactions_apply (hU : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ Z)
    (hL : ContDiff ℝ ∞ L) (hN : ContDiff ℝ ∞ N) (s : T.Sample I) :
    interactions U Z L N (s.t,s.x) =
      thermal s N + fderiv ℝ (sectionAt U s.t) s.x (N (s.t,s.x)) +
      fderiv ℝ (sectionAt N s.t) s.x (U (s.t,s.x)) +
      fderiv ℝ (sectionAt Z s.t) s.x (L (s.t,s.x)) +
      fderiv ℝ (sectionAt L s.t) s.x (Z (s.t,s.x)+L (s.t,s.x)) := by
  simp only [interactions,mix,Pi.add_apply,adv_at hU,adv_at hZ,adv_at hL,adv_at hN,
    thermal,thermal_eq_slow T hN s.t s.inside,map_add,sectionAt]
  abel

theorem interactions_smooth (hU : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ Z)
    (hL : ContDiff ℝ ∞ L) (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (interactions U Z L N) :=
  (((slow_smooth hN).add (mix_smooth hU hN)).add (mix_smooth hZ hL)).add (adv_smooth hL hL)

theorem interactions_off (hU : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ Z)
    (hL : ContDiff ℝ ∞ L) (hN : ContDiff ℝ ∞ N)
    (hJ : IsCompact J) (hl : Quiet D J L) (hn : Quiet D J N) :
    Quiet D J (interactions U Z L N) := by
  intro t ht x hx
  simp only [interactions,Pi.add_apply,slow_off hJ hN hn t ht x hx,
    mix_off hJ hU hN hn t ht x hx,mix_off hJ hZ hL hl t ht x hx,zero_add]
  rw [adv,hl t ht x hx]
  exact map_zero _

theorem interactions_increment (T : D.TubeWidth) (hU : ContDiff ℝ ∞ U)
    (hZ : ContDiff ℝ ∞ Z) (hA : ContDiff ℝ ∞ A) (hN : ContDiff ℝ ∞ N)
    (he : L = A + N) {p : SpaceTime d → ℝ} (hp : ContDiff ℝ ∞ p)
    (t : ℝ) (hx : x ∈ D.carrier) :
    D.pointNS (sectionAt (U + (Z+L))) (sectionAt p) t x -
      D.pointNS (sectionAt (U+Z)) (sectionAt p) t x =
      T.thermal (sectionAt A) t x + mix U A (t,x) + interactions U Z L N (t,x) := by
  have hL : ContDiff ℝ ∞ L := he.symm ▸ hA.add hN
  have hs : slow L (t,x) = T.thermal (sectionAt A) t x + slow N (t,x) := by
    rw [← thermal_eq_slow T hL t hx,← thermal_eq_slow T hN t hx,he]
    exact T.thermal_sum (A := sectionAt A) (B := sectionAt N) hA hN t hx
  have hm : mix (U+Z) L = mix U A + mix U N + mix Z L := by
    rw [mix_comm,mix_add hU hZ,mix_comm L U,mix_comm L Z,he,mix_add hA hN U]
  have hn := ns_increment (q := 0) (show ContDiff ℝ ∞ (U+Z) from hU.add hZ)
    hL hp contDiff_const t hx
  have hz : gradField (0 : SpaceTime d → ℝ) (t,x) = 0 := by
    change gradient (fun _ : Point d => (0:ℝ)) x = 0
    simp [gradient]
  rw [add_zero,hz,add_zero,hm,hs] at hn
  rw [← add_assoc,hn]
  simp only [interactions,Pi.add_apply]
  abel

namespace Blocks

variable (X : Blocks T k M B U v) (a : ι → Tone)

theorem regular_linear (hδ : 0 < δ) : InnerRegular D J (X.linear a δ) :=
  .sum fun i => .line (X.line i) (a i) hδ

theorem regular_nonlinear (hδ : 0 < δ) : InnerRegular D J (X.nonlinear a δ) := by
  have hs : InnerRegular D J (X.second a δ) :=
    .sum fun i => .sum fun j => .linked T (X.quadratic i j) ((a i).second_mem (a j)) hδ
  have ht : InnerRegular D J (X.third a δ) :=
    .sum fun i => .sum fun j => .sum fun l =>
      .linked T (X.cubic i j l) ((a i).third_mem (a j) (a l)) hδ
  exact hs.add (ht.scale (Real.sqrt δ))

def collision (δ : ℝ) := interactions U (X.outer a δ) (X.innerLayer a δ) (X.nonlinear a δ)

end Blocks
end NavierStokes.BoundaryDirection
