module

public import NavierStokes.NormalWave.Towers
public import NavierStokes.Spaces.SmoothGradient
import Mathlib.Tactic.Positivity

/-!
# Closed-domain estimates for the spatial Neumann derivatives

The input is given by ambient derivatives only at points of the closed domain.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain MeasureTheory

variable {D : Domain d} {f : SpaceTime d → ℝ} {k n : ℕ} {B : ℝ}

def iterSpace (f : SpaceTime d → ℝ) : List (Fin d) → SpaceTime d → ℝ
  | [] => f
  | i::l => spatial i (iterSpace f l)

theorem iterSpace_smooth (h : ContDiff ℝ ∞ f) (l : List (Fin d)) :
    ContDiff ℝ ∞ (iterSpace f l) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact spatial_smooth ih i

theorem iterSpace_bound (h : ContDiff ℝ ∞ f) (hb : OnClosure D n f B)
    (l : List (Fin d)) (hl : l.length+k ≤ n) :
    OnClosure D k (iterSpace f l) B := by
  induction l generalizing k with
  | nil => exact fun z hz => (hb z hz).lower (by simpa using hl)
  | cons i l ih =>
    have hh := ih (k := k+1) (by simp only [List.length_cons] at hl; omega)
    exact fun z hz => spatial_jet (iterSpace_smooth h l) (hh z hz) i

def dataTower (D : Domain d) (h : ContDiff ℝ ∞ f) (t : ℝ) : towers D := by
  let g (l : List (Fin d)) := bulk D (iterSpace_smooth h l) t
  refine ⟨g,?_⟩
  intro l
  let z : D.Jet ℝ := WithLp.toLp 2 (g l,WithLp.toLp 2 (fun i => g (i::l)))
  have hr : D.Represents z (sectionAt (iterSpace f l) t) := by
    refine ⟨section_smooth (iterSpace_smooth h l) t,
      bulk_ae D (iterSpace_smooth h l) t,fun i => ?_⟩
    filter_upwards [bulk_ae D (iterSpace_smooth h (i::l)) t] with y hy
    exact hy.trans ((spatial_eq (iterSpace_smooth h l) t y i).trans
      (grad_component _ _ _))
  exact hr.hasGrad

theorem interior_tower_estimate [NeZero d] (D : Domain d) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {f : SpaceTime d → ℝ} (h : ContDiff ℝ ∞ f),
      ∀ {B : ℝ}, 0 ≤ B → OnClosure D n f B →
      ∀ t : ℝ, ∀ g : List (Fin d) → D.Bulk ℝ, D.GradTower g →
        g [] = (D.neumann (bulk D h t)).val.fst →
      ∀ l : List (Fin d), l.length ≤ k → ‖g l‖ ≤ C * B := by
  obtain ⟨n,C,hC,hc⟩ := interior_uniform D k
  have ho : ContDiff ℝ ∞ (fun _ : SpaceTime d => (1 : ℝ)) := contDiff_const
  let O := bulk D ho 0
  refine ⟨n,C*‖O‖,by positivity,?_⟩
  intro f h B hB hb t g hg he l hl
  have hu (m : List (Fin d)) (hm : m.length ≤ n) :
      ‖(dataTower D h t).val m‖ ≤ B * ‖O‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,bulk_ae D ho 0,
      bulk_ae D (iterSpace_smooth h m) t] with x hx hx' hx''
    have h₁ : (dataTower D h t).val m x = iterSpace f m (t,x) := hx''
    have h₂ : O x = 1 := hx'
    rw [h₁,h₂,norm_one,mul_one]
    exact (iterSpace_bound h hb m (k := 0) hm (t,x) (subset_closure hx)).base
  rw [mul_assoc C,mul_comm ‖O‖]
  exact hc (dataTower D h t) _ (by positivity) hu g hg he l hl

end NavierStokes.NormalWave
