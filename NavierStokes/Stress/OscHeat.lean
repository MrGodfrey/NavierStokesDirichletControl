module

public import NavierStokes.Stress.OscQuadratic
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

def dt (d : ℕ) := Smooth.D ((1,0) : SpaceTime d)

def scalarHeat (f : Smooth (SpaceTime d)) :=
  dt d f - ∑ i, (spatialAxes d).d i ((spatialAxes d).d i f)

theorem heat_direction (f : Smooth (SpaceTime d)) (i : Fin d) :
    scalarHeat ((spatialAxes d).d i f) = (spatialAxes d).d i (scalarHeat f) := by
  have h : dt d ((spatialAxes d).d i f) = (spatialAxes d).d i (dt d f) := D_comm _ _ _
  rw [scalarHeat,scalarHeat,map_sub,map_sum,h]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(spatialAxes d).d_comm j i,(spatialAxes d).d_comm j i]

theorem heat_add (f g : Smooth (SpaceTime d)) :
    scalarHeat (f+g) = scalarHeat f + scalarHeat g := by
  simp only [scalarHeat,map_add,Finset.sum_add_distrib];abel

theorem heat_inside {U : Set (SpaceTime d)} {f : Smooth (SpaceTime d)} (h : Inside U f) :
    Inside U (scalarHeat f) := by
  have hs : Supported (tsupport f.val) f := Subset.refl _
  have h₁ : Supported (tsupport f.val) (scalarHeat f) :=
    (supportedFields _).sub_mem (hs.D _) ((supportedFields _).sum_mem
      fun i _ => (hs.d _ i).d _ i)
  exact ⟨h₁.compact h.1,Set.Subset.trans h₁ h.2⟩

theorem atTime_dt (f : Smooth (SpaceTime d)) (t : ℝ) (x : Point d) :
    HasDerivAt (fun s => atTime f s x) (ev (t,x) (dt d f)) t :=
  (diff f (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

def heat (D : Domain d) (A : Field d) (t : ℝ) (x : Point d) :=
  deriv (fun s => A s x) t - D.vectorLaplace (A t) x

theorem regular_time {A : Field d} (ha : Regular A) (x : Point d) :
    ContDiff ℝ ∞ (fun s => A s x) :=
  (show ContDiff ℝ ∞ (Function.uncurry A) from ha).comp (f := fun t => (t,x))
    (contDiff_id.prodMk contDiff_const)

theorem coordinate_deriv {A : Point d → Point d} {x : Point d}
    (ha : DifferentiableAt ℝ A x) (v : Point d) (i : Fin d) :
    fderiv ℝ A x v i = fderiv ℝ (fun y => A y i) x v := by
  change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ A) x v
  rw [fderiv_comp x (EuclideanSpace.proj i).differentiableAt ha,ContinuousLinearMap.fderiv]
  rfl

theorem heat_component {A : Field d} (ha : Regular A)
    {i : Fin d} {f : Smooth (SpaceTime d)} (he : ∀ s y, A s y i = atTime f s y)
    (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    heat D A t x i = ev (t,x) (scalarHeat f) := by
  have ht : deriv (fun s => A s x) t i = ev (t,x) (dt d f) := by
    have hd := (regular_time ha x).differentiable (by simp) t
    have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    exact h₀.unique ((atTime_dt f t x).congr_of_eventuallyEq (Eventually.of_forall fun s => he s x))
  have hs := ha.slice t
  have hi (j : Fin d) (y : Point d) :
      fderiv ℝ (A t) y (axis j) i = atTime ((spatialAxes d).d j f) t y := by
    rw [coordinate_deriv (hs.differentiable (by simp) y),funext (he t),atTime_deriv]
    rfl
  rw [heat,PiLp.sub_apply,ht,scalarHeat,map_sub,map_sum,D.vectorLaplace_eq _ hx]
  congr 1
  rw [← NavierStokes.Potential.inner_axis,sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  have hd := ((hs.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := axis j))).differentiable (by simp) x
  rw [NavierStokes.Potential.inner_axis,coordinate_deriv hd,funext (hi j),atTime_deriv]

theorem heat_wave {A : Field d} (ha : Regular A) {φ H : Smooth (SpaceTime d)}
    (he : ∀ t x, A t x = gradient (atTime φ t) x + atTime H t x • axis j)
    (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    heat D A t x = gradient (atTime (scalarHeat φ) t) x + atTime (scalarHeat H) t x • axis j := by
  ext i
  rw [PiLp.add_apply,atTime_grad,PiLp.smul_apply]
  by_cases hi : i = j
  · subst i
    have h (s : ℝ) (y : Point d) :
        A s y j = atTime ((spatialAxes d).d j φ + H) s y := by
      rw [he,PiLp.add_apply,atTime_grad,PiLp.smul_apply]
      simp [axis,EuclideanSpace.single,atTime]
    rw [heat_component ha h t hx,heat_add,heat_direction]
    simp [axis,EuclideanSpace.single,atTime]
  have h (s : ℝ) (y : Point d) : A s y i = atTime ((spatialAxes d).d i φ) s y := by
    rw [he,PiLp.add_apply,atTime_grad,PiLp.smul_apply]
    simp [axis,EuclideanSpace.single,atTime,hi]
  rw [heat_component ha h t hx,heat_direction]
  simp [axis,EuclideanSpace.single,hi]

theorem heat_add_field {A B : Field d} (ha : Regular A) (hb : Regular B)
    (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    heat D (A+B) t x = heat D A t x + heat D B t x := by
  have hu := ha.slice t
  have hv := hb.slice t
  have ht := ((regular_time ha x).differentiable (by simp) t).hasDerivAt.add
    ((regular_time hb x).differentiable (by simp) t).hasDerivAt
  have hs : D.vectorLaplace ((A+B) t) x = D.vectorLaplace (A t) x + D.vectorLaplace (B t) x := by
    simp only [D.vectorLaplace_eq _ hx,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd (C : Point d → Point d) (hc : ContDiff ℝ ∞ C) :
        DifferentiableAt ℝ (fun y => fderiv ℝ C y (axis i)) x :=
      ((hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
    simp only [fun y => fderiv_add (hu.differentiable (by simp) y) (hv.differentiable (by simp) y),
      add_apply]
    exact DFunLike.congr_fun (((hd _ hu).hasFDerivAt.add (hd _ hv).hasFDerivAt).fderiv) _
  unfold heat
  rw [hs,show deriv (fun s => (A+B) s x) t = _ from ht.deriv]
  abel

open Layers

variable {ι J : Type} [Fintype ι] [Fintype J]
  {a b δ C κ : ℝ} {n : ι → ℕ} {A : ι → Field d} {c : FourierSum d J}

def repairPressure (S : SmallResponse D a b n A c δ C κ) : Smooth (SpaceTime d) :=
  dt d ⟨Function.uncurry S.P,S.potential⟩

theorem repair_heat (S : SmallResponse D a b n A c δ C κ) {t : ℝ} (ht : t ∈ Ioo a b)
    {x : Point d} (hx : x ∈ D.carrier) :
    heat D S.R t x = gradient (atTime (repairPressure S) t) x := by
  have hp : D.ScalarFamily S.P := S.potential.contDiffOn
  have he : (fun y => deriv (fun s => S.P s y) t) = atTime (repairPressure S) t := by
    funext y
    exact (atTime_dt ⟨Function.uncurry S.P,S.potential⟩ t y).deriv
  have hh := hp.gradient_time t hx
  rw [he] at hh
  rw [heat,S.laplace t (Ioo_subset_Icc_self ht) _ hx,sub_zero]
  exact (hh.congr_of_eventuallyEq
    (show (fun s => S.R s x) =ᶠ[𝓝 t] (fun s => gradient (S.P s) x) from
      (isOpen_Ioo.eventually_mem ht).mono fun s hs => (S.grad s (Ioo_subset_Icc_self hs) x hx).symm)).deriv

end
end NavierStokes.Stress.Osc
