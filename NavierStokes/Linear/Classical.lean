module

public import NavierStokes.Linear.Regular
import Mathlib.Tactic.Abel

/-!
# The classical adjoint equation, including the wall

All pointwise representatives agree at every open-interval time with
the original strong solution, the rate and stationary pressure being
chosen through time differentiation and mean-zero pressure recovery.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Background

open Domain Strong

variable {d : ℕ} {D : Domain d} {B : Background d} {a b t : ℝ}
    {x : D.VGraph} {w : ℝ → D.VGraph} {e : D.Path} {z : Point d}

def velocity (D : Domain d) (w : ℝ → D.VGraph) : SpaceTime d → Point d :=
  Strong.field (D.massInclusion ∘ w)

def pressure (D : Domain d) [NeZero d] (B : Background d) (w : ℝ → D.VGraph) :
    SpaceTime d → ℝ := pressureField D (B.force D w)

variable [NeZero d]

theorem balance (hu : ∀ k, SmoothOrder D k (D.massInclusion ∘ w) (Ioo a b))
    (hf : ∀ k, SmoothOrder D k (B.force D w) (Ioo a b))
    (ht : t ∈ Ioo a b) (i : Fin d) (hz : z ∈ closure D.carrier) :
    deriv (fun r => velocity D w (r,z) i) t + Strong.field (B.force D w) (t,z) i =
    ∑ j, B.field (t,z) j * (partialOn D j (fun y => velocity D w (t,y) i) z +
      partialOn D i (fun y => velocity D w (t,y) j) z) := by
  let u := D.massInclusion ∘ w
  let v := D.vToDirichlet (w t)
  have hv : v.val.fst = u t := rfl
  let g := fun i j => D.highRep (D.componentBulk i (v.val.snd j))
  have hg (i j : Fin d) := (field_space_rep hu ht hv i j).highRep_smoothOn
  have hd := fun k => (hu k).derivative isOpen_Ioo
  let F := fun y => Strong.field (deriv u) (t,y) i + Strong.field (B.force D w) (t,y) i -
      ∑ j, B.field (t,y) j * (g i j y + g j i y)
  have hc : ContinuousOn F (closure D.carrier) := by
    have hc' (j : Fin d) : Continuous (fun y => B.field (t,y) j) :=
      (Stress.Smooth.regular (B.col j t)).continuous
    exact (((component_all hd ht i).highRep_smoothOn.1.continuousOn).add
      (component_all hf ht i).highRep_smoothOn.1.continuousOn).sub
      (continuousOn_finsetSum _ (fun j _ => (hc' j).continuousOn.mul
        ((hg i j).1.continuousOn.add (hg j i).1.continuousOn)))
  have ha : F =ᵐ[D.bulk] 0 := by
    have hg' (i j) : g i j =ᵐ[D.bulk] fun y => (w t).val.snd j y i :=
      (hg i j).2.trans (D.componentBulk_ae i _)
    have hforce := field_ae hf ht
    rw [force_eq] at hforce
    filter_upwards [field_ae hd ht,hforce,ae_all_iff.mpr (fun j => hg' i j),
      ae_all_iff.mpr (fun j => hg' j i),B.sym_ae D t (w t),
      Lp.coeFn_sub (B.sym D t (w t)) (deriv u t)] with y hy hy' hj hk hs hsub
    change Strong.field (deriv u) (t,y) i + Strong.field (B.force D w) (t,y) i -
      (∑ j, B.field (t,y) j * (g i j y + g j i y)) = 0
    rw [hy,hy',hsub,Pi.sub_apply,PiLp.sub_apply,hs]
    simp only [hj,hk]
    unfold u
    abel
  unfold velocity
  rw [(field_time isOpen_Ioo hu ht hz i).deriv]
  simp only [field_space hu ht hv _ _ hz]
  exact sub_eq_zero.mp (highRep_zero hc ha hz)

theorem classical (hd : d = 2 ∨ d = 3)
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) a b x 0 w e)
    (ht : t ∈ Ioo a b) (i : Fin d) (hz : z ∈ closure D.carrier) :
    deriv (fun r => velocity D w (r,z) i) t +
      (partialOn D i (fun y => B.pressure D w (t,y)) z -
        ∑ j, partialOn D j (partialOn D j (fun y => velocity D w (t,y) i)) z) =
      ∑ j, B.field (t,z) j * (partialOn D j (fun y => velocity D w (t,y) i) z +
        partialOn D i (fun y => velocity D w (t,y) j) z) := by
  obtain ⟨hu,hf⟩ := orders hd hw
  have he : (D.stokesSolve (B.force D w t)).1.val.fst = (D.massInclusion ∘ w) t := by
    rw [force_velocity hw ht]
    rfl
  unfold velocity pressure
  rw [field_stokes hu hf ht he i hz]
  exact balance hu hf ht i hz

theorem smooth_solution (hd : d = 2 ∨ d = 3)
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) a b x 0 w e) :
    ContDiffOn ℝ ∞ (velocity D w) (Ioo a b ×ˢ closure D.carrier) ∧
    ContDiffOn ℝ ∞ (B.pressure D w) (Ioo a b ×ˢ closure D.carrier) ∧
    ∀ t ∈ Ioo a b, (fun y => velocity D w (t,y)) =ᵐ[D.bulk] D.massInclusion (w t) ∧
      (∀ y ∈ frontier D.carrier, velocity D w (t,y) = 0) ∧
      (∫ y, B.pressure D w (t,y) ∂D.bulk) = 0 ∧
      ∀ y ∈ closure D.carrier, ∑ i, partialOn D i (fun z => velocity D w (t,z) i) y = 0 := by
  obtain ⟨hu,hf⟩ := orders hd hw
  refine ⟨field_smooth isOpen_Ioo hu,pressureField_smooth isOpen_Ioo hf,fun t ht =>
    ⟨field_ae hu ht,fun _ hy => field_boundary_zero hu ht (D.VEmbed_mem (w t)) hy,
      pressureField_mean hf ht,fun y hy => ?_⟩⟩
  have he : (D.stokesSolve (B.force D w t)).1.val.fst = (D.massInclusion ∘ w) t := by
    rw [force_velocity hw ht]
    rfl
  exact field_div hu ht he (D.stokesSolve_divergence _) hy

end NavierStokes.Linear.Background
