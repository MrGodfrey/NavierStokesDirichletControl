module

public import NavierStokes.Layers.QuantSmooth
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


variable {f : Profile}

theorem uniformCell (hf : Cell f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 ≤ z → ∀ θ, ‖f z θ‖ ≤ C := by
  obtain ⟨p,hp,hk,h⟩ := hf.majorant
  refine ⟨p.1,hp,fun z hz θ => (h z hz θ).trans ?_⟩
  exact mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hz))

theorem radial_bound (hf : Cell f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 ≤ z → ∀ θ,
    JetBound 2 (fun r => f r θ) z C := by
  obtain ⟨C,hC,h⟩ := uniformCell hf
  obtain ⟨L,hL,hl⟩ := uniformCell hf.dz_mem
  obtain ⟨M,hM,hm⟩ := uniformCell hf.dz_mem.dz_mem
  refine ⟨C+L+M,by positivity,?_⟩
  intro z hz θ
  apply JetBound.succ
  · exact (h z hz θ).trans (by linarith)
  apply JetBound.succ
  · exact (hl z hz θ).trans (by linarith)
  intro j hj
  rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero]
  exact (hm z hz θ).trans (by linarith)

theorem depth_pulse_bound (hf : Cell f) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ θ, ∀ x ∈ T.core, x ∈ D.carrier →
      JetBound 2 (fun y => f (T.depth y / δ) θ) x (C*δ⁻¹^2) := by
  have hd : ∀ᶠ x in 𝓝ˢ T.core, ContDiffAt ℝ ∞ T.depth x := by
    filter_upwards [T.isOpen_tube.mem_nhdsSet.mpr T.core_subset] with x hx
    exact T.depth_smooth hx
  obtain ⟨K,hK,hk⟩ := jet_near T.core_compact hd 2
  obtain ⟨C,hC,hc⟩ := radial_bound hf
  refine ⟨(Nat.factorial 2:ℝ)*C*(K+1)^2,by positivity,?_⟩
  intro δ hδ hs θ x hx hi
  have hu := (hk.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have ht := T.depth_smooth (T.core_subset hx)
  have h₀ : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr hs
  have hj : JetBound 2 (fun y => T.depth y / δ) x ((K+1)*δ⁻¹) := by
    intro j hj
    rw [show (fun y => T.depth y / δ) = δ⁻¹ • T.depth from funext fun y => div_eq_inv_mul _ _,
      iteratedFDeriv_const_smul_apply (ht.of_le (by simp)),norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),mul_comm]
    exact mul_le_mul_of_nonneg_right ((hu j hj).trans (by linarith)) (inv_nonneg.mpr hδ.le)
  apply (jet_comp (ht.div_const δ) (hf.radial θ)
    (one_le_mul_of_one_le_of_one_le (by linarith) h₀) hj
    (hc _ (div_nonneg (T.depth_pos (T.core_subset hx) hi).le hδ.le) θ)).mono
  exact le_of_eq (by ring)

theorem flow_space_jet (ha : ContDiff ℝ ∞ A.uncurry) {t : ℝ} {x : Point d}
    (hb : JetBound k A.uncurry (t,x) B) : JetBound k (A t) x B := by
  let L := ContinuousLinearMap.inr ℝ ℝ (Point d)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by simp [L,Prod.norm_def]
  let g : SpaceTime d → Point d := fun z => A.uncurry (z + (t,0))
  have hg : ContDiff ℝ ∞ g := ha.comp (contDiff_id.add contDiff_const)
  have he : JetBound k g (L x) B := by
    intro j hj
    unfold g
    rw [iteratedFDeriv_comp_add_right]
    simpa [L] using hb j hj
  rw [show A t = g ∘ L from funext fun y => by simp [g,L]]
  exact jet_linear L hL hg he

end NavierStokes.Domain.TubeWidth
