module

public import NavierStokes.Stress.BoxVolume
import Mathlib.Tactic.FinCases

/-!
# Spatial mass at each time

On a supported smooth field the iterated interval integral evaluates to
the genuine Euclidean integral on each time slice, at every spatial point.
-/

@[expose] public section

namespace NavierStokes.Stress.BoxVolume

noncomputable section

open Smooth Set MeasureTheory

variable {d : ℕ}

theorem replace_time (x : SpaceTime d) (i : Fin d) (u : ℝ) :
    (((spatialAxes d).axis i).replace x u).1 = x.1 := by
  change x.1 + (u - (spatialAxes d).coord i x) • (0 : ℝ) = x.1
  rw [smul_zero, add_zero]

theorem replace_coord (x : SpaceTime d) (i j : Fin d) (u : ℝ) :
    (((spatialAxes d).axis i).replace x u).2 j = if i = j then u else x.2 j := by
  split
  · subst j
    exact ((spatialAxes d).axis i).coord_replace x u
  · rename_i h
    exact ((spatialAxes d).axis i).transverse ((spatialAxes d).coord j)
      (((spatialAxes d).dual i j).trans (ite_eq_right h)) x u

theorem replace_two (x : SpaceTime 2) (u v : ℝ) :
    ((spatialAxes 2).axis 0).replace (((spatialAxes 2).axis 1).replace x v) u =
      (x.1, point₂ u v) := by
  apply Prod.ext
  · simp only [replace_time]
  · ext i
    fin_cases i <;> simp [replace_coord, point₂]

theorem replace_three (x : SpaceTime 3) (u v z : ℝ) :
    ((spatialAxes 3).axis 0).replace (((spatialAxes 3).axis 1).replace
      (((spatialAxes 3).axis 2).replace x z) v) u = (x.1, point₃ u v z) := by
  apply Prod.ext
  · simp only [replace_time]
  · ext i
    fin_cases i <;> simp [replace_coord, point₃]

theorem interval_full (w : BoxWindow) (f : ℝ → ℝ)
    (hf : ∀ u ∉ Icc w.lo w.hi, f u = 0) :
    (∫ u in w.lo..w.hi, f u) = ∫ u, f u := by
  rw [intervalIntegral.integral_of_le w.lt.le, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hf

theorem full_two (a b : BoxWindow) (f : ℝ → ℝ → ℝ)
    (ha : ∀ u ∉ Icc a.lo a.hi, ∀ v, f u v = 0)
    (hb : ∀ v ∉ Icc b.lo b.hi, ∀ u, f u v = 0) :
    (∫ v in b.lo..b.hi, ∫ u in a.lo..a.hi, f u v) = ∫ v, ∫ u, f u v := by
  have h (v : ℝ) := interval_full a (fun u => f u v) (fun u hu => ha u hu v)
  simp_rw [h]
  exact interval_full b _ (by intro v hv; simp only [hb v hv, integral_zero])

theorem full_three (a b c : BoxWindow) (f : ℝ → ℝ → ℝ → ℝ)
    (ha : ∀ u ∉ Icc a.lo a.hi, ∀ v z, f u v z = 0)
    (hb : ∀ v ∉ Icc b.lo b.hi, ∀ u z, f u v z = 0)
    (hc : ∀ z ∉ Icc c.lo c.hi, ∀ u v, f u v z = 0) :
    (∫ z in c.lo..c.hi, ∫ v in b.lo..b.hi, ∫ u in a.lo..a.hi, f u v z) =
      ∫ z, ∫ v, ∫ u, f u v z := by
  have h (z : ℝ) := full_two a b (fun u v => f u v z)
    (fun u hu v => ha u hu v z) (fun v hv u => hb v hv u z)
  simp_rw [h]
  exact interval_full c _ (by intro z hz; simp only [hc z hz, integral_zero])

variable {S : Set ℝ}

theorem raw_cons (w : Fin d → BoxWindow) (hS : IsClosed S) (i : Fin d)
    (js : List (Fin d)) (f : Smooth (SpaceTime d)) (x : SpaceTime d) :
    ev x ((system w S hS).raw (i :: js) f) = ∫ u in (w i).lo..(w i).hi,
      ev (((spatialAxes d).axis i).replace x u) ((system w S hS).raw js f) := rfl

theorem raw_nil (w : Fin d → BoxWindow) (hS : IsClosed S)
    (f : Smooth (SpaceTime d)) : (system w S hS).raw [] f = f := rfl

theorem raw_two (w : Fin 2 → BoxWindow) (hc : IsCompact S)
    {f : Smooth (SpaceTime 2)} (hf : Supported (system w S hc.isClosed).K f) (x : SpaceTime 2) :
    ev x ((system w S hc.isClosed).raw [1,0] f) = ∫ y : Space 2, ev (x.1,y) f := by
  rw [integral_two _ (integrable_slice (compact_system w hc.isClosed hc) hf x.1)]
  simp only [raw_cons, raw_nil, replace_two]
  exact full_two (w 0) (w 1) (fun u v => ev (x.1,point₂ u v) f)
    (fun u hu v => hf.off _ (fun h => hu (((mem_system w hc.isClosed _).mp h).2 0)))
    (fun v hv u => hf.off _ (fun h => hv (((mem_system w hc.isClosed _).mp h).2 1)))

theorem raw_three (w : Fin 3 → BoxWindow) (hc : IsCompact S)
    {f : Smooth (SpaceTime 3)} (hf : Supported (system w S hc.isClosed).K f) (x : SpaceTime 3) :
    ev x ((system w S hc.isClosed).raw [2,1,0] f) = ∫ y : Space 3, ev (x.1,y) f := by
  rw [integral_three _ (integrable_slice (compact_system w hc.isClosed hc) hf x.1)]
  simp only [raw_cons, raw_nil, replace_three]
  exact full_three (w 0) (w 1) (w 2) (fun u v z => ev (x.1,point₃ u v z) f)
    (fun u hu v z => hf.off _ (fun h => hu (((mem_system w hc.isClosed _).mp h).2 0)))
    (fun v hv u z => hf.off _ (fun h => hv (((mem_system w hc.isClosed _).mp h).2 1)))
    (fun z hz u v => hf.off _ (fun h => hz (((mem_system w hc.isClosed _).mp h).2 2)))

end
end NavierStokes.Stress.BoxVolume
