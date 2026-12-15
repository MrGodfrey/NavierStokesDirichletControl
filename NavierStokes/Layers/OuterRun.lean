module

public import NavierStokes.Layers.OuterFields
import Mathlib.Tactic.Abel

/-! # Differentiation of physical fields on the fast clock -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}


variable {D : Domain d} {δ : ℝ} {x : Point d} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : J → ℝ → Point d → E} {g : J → ℝ → ℝ} [Fintype J]

def runModes (g : J → ℝ → ℝ) (F : J → ℝ → Point d → E) (δ t : ℝ) (x : Point d) :=
  ∑ j, g j (t/δ^2) • F j t x

def slowRate (g : J → ℝ → ℝ) (F : J → ℝ → Point d → E) (δ t : ℝ) (x : Point d) :=
  ∑ j, g j (t/δ^2) • deriv (fun s => F j s x) t

theorem runModes_smooth (hg : ∀ j, Trig (g j)) (hF : ∀ j, ContDiff ℝ ∞ (F j).uncurry)
    (δ : ℝ) : ContDiff ℝ ∞ (runModes g F δ).uncurry :=
  ContDiff.sum (fun i _ => ((hg i).smooth.comp (contDiff_fst.div_const _)).smul (hF i))

theorem runModes_quiet (hF : ∀ j, tsupport (F j) ⊆ Ioo 0 ε) (ht : t ∉ Ioo 0 ε) :
    ∀ᶠ s in 𝓝 t, ∀ δ, runModes g F δ s = 0 := by
  have hz : ∀ᶠ s in 𝓝 t, ∀ i, F i s = 0 := eventually_all.mpr fun i =>
    notMem_tsupport_iff_eventuallyEq.mp fun h => ht (hF i h)
  filter_upwards [hz] with s hs δ
  funext x
  simp [runModes,hs]

theorem runModes_deriv (hg : ∀ j, Trig (g j)) (hF : ∀ j, ContDiff ℝ ∞ (F j).uncurry)
    (δ t : ℝ) (x : Point d) :
    HasDerivAt (fun s => runModes g F δ s x)
      (slowRate g F δ t x + (δ^2)⁻¹ • runModes (fun i => deriv (g i)) F δ t x) t := by
  unfold slowRate runModes
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (A := fun i s => g i (s/δ^2) • F i s x) ?_
  intro i _
  have h : ContDiff ℝ ∞ (fun s => F i s x) := (hF i).comp (contDiff_id.prodMk contDiff_const)
  have hd := (((hg i).smooth.differentiable (by simp) (t/δ^2)).hasDerivAt.scomp t
    ((hasDerivAt_id' t).div_const (δ^2))).smul ((h.differentiable (by simp) t).hasDerivAt)
  rw [one_div,smul_assoc] at hd
  exact hd

theorem runModes_gradient {q : J → ℝ → Point d → ℝ}
    (h : ∀ j, ContDiff ℝ ∞ (q j).uncurry) (g : J → ℝ → ℝ) (δ t : ℝ) (x : Point d) :
    gradient (runModes g q δ t) x = ∑ i, g i (t/δ^2) • gradient (q i t) x := by
  have hd (i) := (flow_slice (h i) t).differentiable (by simp) x
  unfold gradient
  change (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ (fun y => ∑ i, (g i (t/δ^2) • q i t) y) x) = _
  rw [fderiv_fun_sum (A := fun i => g i (t/δ^2) • q i t) (fun i _ => (hd i).const_smul _),
    map_sum]
  simp_rw [fun i => fderiv_const_smul (hd i) (g i (t/δ^2)),map_smul]

namespace FourierSum

variable (a : FourierSum d J)

theorem run_smooth (δ : ℝ) : ContDiff ℝ ∞ (a.run δ).uncurry :=
  runModes_smooth a.trig a.smooth δ

theorem run_quiet (h : a.Active ε) (ht : t ∉ Ioo 0 ε) :
    ∀ᶠ s in 𝓝 t, ∀ δ, a.run δ s = 0 :=
  runModes_quiet (g := a.g) h ht

theorem run_div (t : ℝ) (h : ∀ i, Piola.div (a.F i t) x = 0) (δ : ℝ) :
    Piola.div (a.run δ t) x = 0 := by
  rw [Piola.div,run,eval_grad,map_sum]
  unfold Piola.div at h
  simp only [map_smul,h,smul_zero,Finset.sum_const_zero]

end FourierSum

namespace Cancellation

variable {H : FourierSum d J} (C : Cancellation D ε H)

def potential := runModes H.g C.q

theorem smooth (δ : ℝ) : ContDiff ℝ ∞ (C.potential δ).uncurry :=
  runModes_smooth H.trig C.pressure δ

theorem quiet (ht : t ∉ Ioo 0 ε) : ∀ᶠ s in 𝓝 t, ∀ δ, C.potential δ s = 0 :=
  runModes_quiet C.support ht

theorem rate (δ t : ℝ) (x : Point d) :
    HasDerivAt (fun s => C.c.run δ s x)
      (slowRate C.c.g C.c.F δ t x +
        (δ^2)⁻¹ • (gradient (C.potential δ t) x - H.run δ t x)) t := by
  have hd := runModes_deriv C.c.trig C.c.smooth δ t x
  have he : runModes (fun i => deriv (C.c.g i)) C.c.F δ t x =
      gradient (C.potential δ t) x - H.run δ t x := by
    rw [potential,runModes_gradient C.pressure,FourierSum.run,FourierSum.eval,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [(C.primitive i _).deriv,neg_smul,C.split,smul_add]
    abel
  rw [he] at hd
  exact hd

end Cancellation

theorem layer_residual {U L : Flow d} {p : ℝ → Point d → ℝ}
    (hU : ContDiff ℝ ∞ U.uncurry) (hL : ContDiff ℝ ∞ L.uncurry)
    (t : ℝ) (hx : x ∈ D.carrier) :
    D.pointNS (U+L) p t x - D.pointNS U 0 t x =
      deriv (fun s => L s x) t - D.vectorLaplace (L t) x + gradient (p t) x +
        fderiv ℝ (U t) x (L t x) + fderiv ℝ (L t) x (U t x + L t x) := by
  rw [sub_eq_iff_eq_add.mp (pointNS_add hU.contDiffOn hL p t hx),map_add]
  simp [pointNS,gradient]
  abel

end NavierStokes.Layers
