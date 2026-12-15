module

public import NavierStokes.Observability.PressurePrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorption of the gradient part of the physical drift

The pressure correction is B·u. Its exact spatial and time derivatives
are expanded so that the pressure Laplacian has no second derivative
of the velocity after taking divergence.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {B u T V : Components d} {π P : Point d → ℝ}

/-- The physical right hand side from the symmetric gradient. -/
def symDrift (B u : Components d) : Components d :=
  fun i x => ∑ j, B j x * (dir j (u i) x + dir i (u j) x)

/-- The spatial equation satisfied by a classical adjoint solution. -/
def PhysicalMomentum (D : Domain d) (B u T : Components d) (π : Point d → ℝ) :=
  ∀ x ∈ D.carrier, ∀ i, T i x + (dir i π x - lap (u i) x) = symDrift B u i x

def shiftPressure (B u : Components d) (π : Point d → ℝ) :=
  fun x => π x - ∑ j, B j x * u j x

/-- V denotes the time derivative of B and T that of u. -/
def shiftJet (B V u T : Components d) (P : Point d → ℝ) :=
  fun x => P x - ∑ j, (V j x * u j x + B j x * T j x)

theorem dir_sum_fn {α : Type*} {f : α → Point d → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (s : Finset α) (k : Fin d) (x : Point d) :
    dir k (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dir k (f i) x := by
  unfold dir
  rw [fderiv_fun_sum (fun i _ => (hf i).differentiable (by simp) x),sum_apply]

theorem dir_sub {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) (x : Point d) :
    dir i (fun y => f y - g y) x = dir i f x - dir i g x := by
  unfold dir
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem shift_smooth (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hπ : ContDiff ℝ ∞ π) : ContDiff ℝ ∞ (shiftPressure B u π) :=
  hπ.sub (ContDiff.sum fun j _ => (hB j).mul (hu j))

theorem shift_drift (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hπ : ContDiff ℝ ∞ π) (i : Fin d) (x : Point d) :
    dir i (shiftPressure B u π) x =
      dir i π x - symDrift B u i x + drift B u i x := by
  let f := fun j y => B j y * u j y
  have hf (j) : ContDiff ℝ ∞ (f j) := (hB j).mul (hu j)
  change dir i (fun y => π y - ∑ j, f j y) x = _
  have hs (a b c : ℝ) : a-b+c = a-(b-c) := by ring
  rw [dir_sub hπ (ContDiff.sum fun j _ => hf j),dir_sum_fn hf,
    symDrift,drift,hs,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [dir_mul (hB j) (hu j)]
  ring

theorem shifted_balance (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hπ : ContDiff ℝ ∞ π) (h : PhysicalMomentum D B u T π) :
    PressureBalance D B u T (shiftPressure B u π) := by
  intro x hx i
  rw [shift_drift hB hu hπ]
  linarith only [h x hx i]

variable {I : Set ℝ} {Y U : ℝ → Components d} {p : ℝ → Point d → ℝ}

theorem shift_regular (hY : ∀ i, Regular I (fun t => Y t i))
    (hU : ∀ i, Regular I (fun t => U t i)) (hp : Regular I p) :
    Regular I (fun t => shiftPressure (Y t) (U t) (p t)) := by
  refine hp.sub ⟨hp.isOpen,fun t ht x => ?_⟩
  exact ContDiffAt.sum fun j _ =>
    ((hY j).smooth t ht x).mul ((hU j).smooth t ht x)

theorem shift_time (hY : ∀ i, Regular I (fun t => Y t i))
    (hU : ∀ i, Regular I (fun t => U t i)) (hp : Regular I p) {t : ℝ} (ht : t ∈ I) :
    dt (fun s => shiftPressure (Y s) (U s) (p s)) t =
      shiftJet (Y t) (componentTime Y t) (U t) (componentTime U t) (dt p t) := by
  funext x
  have h (j) := ((hY j).time ht x).mul ((hU j).time ht x)
  exact ((shift_regular hY hU hp).time ht x).unique
    ((hp.time ht x).sub (HasDerivAt.fun_sum (fun j _ => h j)))

variable {ι : Type*} {K : ι → ℝ} {b v u₀ u₁ : ι → Components d}
    {p₀ p₁ : ι → Point d → ℝ}

theorem uniform_shift (hb : ∀ i, UniformCoeff D 3 (fun a => b a i))
    (hu : ∀ i, UniformJet D 3 K (fun a => u₀ a i)) (hp : UniformJet D 3 K p₀) :
    UniformJet D 3 K (fun a => shiftPressure (b a) (u₀ a) (p₀ a)) :=
  hp.sub (UniformJet.sum _ (fun i => (hu i).multiply (hb i)))

theorem uniform_shift_time (hb : ∀ i, UniformCoeff D 3 (fun a => b a i))
    (hv : ∀ i, UniformCoeff D 1 (fun a => v a i))
    (hu : ∀ i, UniformJet D 3 K (fun a => u₀ a i))
    (ht : ∀ i, UniformJet D 2 K (fun a => u₁ a i)) (hp : UniformJet D 1 K p₁) :
    UniformJet D 1 K (fun a => shiftJet (b a) (v a) (u₀ a) (u₁ a) (p₁ a)) :=
  hp.sub (UniformJet.sum _ (fun i =>
    (((hu i).lower (by decide : 1 ≤ 3)).multiply (hv i)).add
      (((ht i).lower (by decide : 1 ≤ 2)).multiply ((hb i).lower (by decide)))))

end NavierStokes.Observability.Heat
