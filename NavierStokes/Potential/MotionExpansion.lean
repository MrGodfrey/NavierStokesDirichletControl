module

public import NavierStokes.Potential.MotionScale
import Mathlib.Tactic.Module

/-! # Cancellation of the singular residual outside the active region -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain.ReturnMotion.Material

variable {d : ℕ} [NeZero d] {D : Domain d} {B C K : Set (Point d)} {M : D.ReturnMotion B C K}
  {w₀ w : Point d → Point d} (P : M.Material w₀ w) {φ : ℝ → Point d → ℝ}
  {x : Point d} {s : ℝ}

def fast (s : ℝ) (x : Point d) :=
  deriv (fun r => P.v r x) s - D.vectorLaplace (M.U s) x +
    fderiv ℝ (P.v s) x (M.U s x) + fderiv ℝ (M.U s) x (P.v s x) +
      gradient (P.advected s) x

def fastest (M : D.ReturnMotion B C K) (φ : ℝ → Point d → ℝ) (s : ℝ) (x : Point d) :=
  deriv (fun r => M.U r x) s + fderiv ℝ (M.U s) x (M.U s x) - gradient (M.bernoulli φ s) x

theorem expansion (hφ : D.TimePotential B M.U φ) (ε t : ℝ) (hx : x ∈ D.carrier) :
    D.pointNS (P.reference ε) (P.pressure φ ε) t x =
      ε⁻¹ ^ 2 • fastest M φ (t/ε) x + ε⁻¹ • P.fast (t/ε) x + P.remainder (t/ε) x := by
  have hA := (M.generated.spatial (t/ε)).smooth
  have hV := P.v_fixed (t/ε)
  have ha := closure_diff_at hA hx
  have hv := closure_diff_at hV hx
  rw [pointNS,P.reference_time ε t hx,P.pressure_gradient hφ ε t hx,reference,
    D.vectorLaplace_smul_add hA hV (subset_closure hx),
    fderiv_add (ha.const_smul _) hv,fderiv_const_smul ha,Pi.add_apply,Pi.smul_apply,
    add_apply,smul_apply,map_add,map_add,map_smul,map_smul,fastest,fast,remainder,
    fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)]
  module

theorem expansion_outside (hφ : D.TimePotential B M.U φ) (ε t : ℝ) (hx : x ∈ D.carrier)
    (hb : x ∉ closure B) (hc : x ∉ C) :
    D.pointNS (P.reference ε) (P.pressure φ ε) t x = P.remainder (t/ε) x := by
  have hz : fastest M φ (t/ε) x = 0 := sub_eq_zero.mpr (M.bernoulli_gradient hφ _ hx hb).symm
  have hy : P.fast (t/ε) x = 0 := P.transport_cancel _ hx hb hc
  rw [P.expansion hφ ε t hx,hz,hy,smul_zero,smul_zero,zero_add,zero_add]

omit [NeZero d] in
theorem fastest_zero (M : D.ReturnMotion B C K) (hu : s ∉ tsupport M.U)
    (hp : s ∉ tsupport φ) (x : Point d) : fastest M φ s x = 0 := by
  have hU : (fun r => M.U r x) =ᶠ[𝓝 s] (fun _ => 0) :=
    (notMem_tsupport_iff_eventuallyEq.mp hu).mono fun _ he => congrFun he x
  have hφ (y) : (fun r => φ r y) =ᶠ[𝓝 s] (fun _ => 0) :=
    (notMem_tsupport_iff_eventuallyEq.mp hp).mono fun _ he => congrFun he y
  have hb : M.bernoulli φ s = 0 := by
    funext y
    simp [bernoulli,kinetic,(hφ y).deriv_eq,image_eq_zero_of_notMem_tsupport hu]
  simp [fastest,hU.deriv_eq,hb,gradient,image_eq_zero_of_notMem_tsupport hu]

theorem fast_zero (hu : s ∉ tsupport M.U) (hp : s ∉ tsupport P.q)
    (hv : ∃ V, ∀ᶠ r in 𝓝 s, EqOn (P.v r) V (closure D.carrier))
    (hx : x ∈ D.carrier) : P.fast s x = 0 := by
  obtain ⟨V,hV⟩ := hv
  have he : (fun r => P.v r x) =ᶠ[𝓝 s] (fun _ => V x) :=
    hV.mono fun _ he => he (subset_closure hx)
  have hq (y) : (fun r => P.q r y) =ᶠ[𝓝 s] (fun _ => 0) :=
    (notMem_tsupport_iff_eventuallyEq.mp hp).mono fun _ he => congrFun he y
  have hb : P.advected s = 0 := by
    funext y
    simp [advected,(hq y).deriv_eq,image_eq_zero_of_notMem_tsupport hu]
  rw [fast,D.vectorLaplace_eq _ hx]
  simp [he.deriv_eq,hb,gradient,image_eq_zero_of_notMem_tsupport hu]

end NavierStokes.Domain.ReturnMotion.Material
