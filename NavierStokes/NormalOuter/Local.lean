module

public import NavierStokes.NormalOuter.Data
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localized jet bounds and the mixed convection term -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : SpaceTime d → E} {z : SpaceTime d}

omit [NormedSpace ℝ E] in
theorem quiet_near (hJ : IsCompact J) (hf : Quiet D J F)
    (ht : z.1 ∉ J) (hx : z.2 ∈ D.carrier) : F =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [prod_mem_nhds (hJ.isClosed.isOpen_compl.mem_nhds ht)
    (D.isOpen.mem_nhds hx)] with w hw
  exact hf w.1 hw.1 w.2 (subset_closure hw.2)

omit [NormedSpace ℝ E] in
theorem quiet_closure (hf : Continuous F)
    (h : ∀ t ∉ J, ∀ x ∈ D.carrier, F (t,x) = 0) : Quiet D J F := by
  intro t ht x hx
  have he : EqOn (sectionAt F t) 0 D.carrier := fun _ hy => h t ht _ hy
  exact he.of_subset_closure (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    continuousOn_const subset_closure (Subset.refl _) hx

theorem jet_outside (hs : ContDiff ℝ ∞ F) (hJ : IsCompact J) (hf : Quiet D J F)
    (ht : z.1 ∉ J) (hx : z.2 ∈ closure D.carrier) : JetBound k F z 0 := by
  intro j _
  have h : Quiet D J (iteratedFDeriv ℝ j F) := by
    apply quiet_closure (hs.continuous_iteratedFDeriv (by simp))
    intro t ht x hx
    have he := quiet_near (z := (t,x)) hJ hf ht hx
    exact norm_le_zero_iff.mp (((jet_zero j (t,x)).congr he.symm) j le_rfl)
  rw [h z.1 ht z.2 hx,norm_zero]

theorem adv_smooth (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (adv U V) :=
  (hU.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hV)

theorem mix_smooth (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (mix U V) := (adv_smooth hU hV).add (adv_smooth hV hU)

theorem mix_off (hJ : IsCompact J) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hz : Quiet D J V) : Quiet D J (mix U V) := by
  apply quiet_closure (mix_smooth hU hV).continuous
  intro t ht x hx
  have he := quiet_near (z := (t,x)) hJ hz ht hx
  simp [mix,adv,he.fderiv_eq,he.eq_of_nhds,show fderiv ℝ U (t,x) (0,0) = 0 from map_zero _]

theorem adv_jet (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hu : JetBound (k+1) U z M) (hv : JetBound k V z B) :
    JetBound k (adv U V) z (2^k*M*B) := by
  have hd : JetBound k (fderiv ℝ U) z M := by
    intro i hi
    rw [norm_iteratedFDeriv_fderiv]
    exact hu _ (Nat.succ_le_succ hi)
  let i := ContinuousLinearMap.inr ℝ ℝ (Point d)
  have hi : ‖i‖ ≤ 1 := i.opNorm_le_bound zero_le_one fun w => by simp [i,Prod.norm_def]
  have hg := (hv.map hV.contDiffAt i).mono (mul_le_of_le_one_left hv.nonneg hi)
  exact hd.clm_apply hg (hU.fderiv_right (by simp)).contDiffOn
    (i.contDiff.comp hV).contDiffOn isOpen_univ (mem_univ _)

def mixCost (k : ℕ) (M : ℝ) := 2^k*M + 2^k*M

theorem mix_jet (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hu : JetBound (k+1) U z M) (hv : JetBound (k+1) V z B) :
    JetBound k (mix U V) z (mixCost k M * B) := by
  have h := (adv_jet hU hV hu (hv.lower (Nat.le_succ k))).add
    (adv_jet hV hU hv (hu.lower (Nat.le_succ k))) (adv_smooth hU hV).contDiffAt
    (adv_smooth hV hU).contDiffAt
  rwa [show mixCost k M * B = 2^k*M*B+2^k*B*M by unfold mixCost; ring]

theorem mix_bound (hJ : IsCompact J) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hz : Quiet D J V) (hu : BoundOn D J (k+1) U M) (hv : OnClosure D (k+1) V B)
    (hM : 0 ≤ M) (hB : 0 ≤ B) :
    OnClosure D k (mix U V) (mixCost k M * B) := by
  intro z hx
  by_cases ht : z.1 ∈ J
  · exact mix_jet hU hV (hu z.1 ht z.2 hx) (hv z hx)
  apply (jet_outside (mix_smooth hU hV) hJ (mix_off hJ hU hV hz) ht hx).mono
  unfold mixCost
  positivity

end NavierStokes.NormalOuter
