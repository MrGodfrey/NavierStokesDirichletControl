module

public import NavierStokes.Potential.BoundaryDescent
public import NavierStokes.Potential.Regularity
public import NavierStokes.Spaces.AreaFlux

/-! Green's identity on smooth Neumann data and the normalized left inverse. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} [NeZero d] (D : Domain d) {g h : Point d → ℝ}

theorem wall_green_axis (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (i : Fin d) :
    (∫ x, dir (axis i) g x * h x * ⟪D.normal x,axis i⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) *
        ((∫ x, dir (axis i) g x * dir (axis i) h x ∂D.bulk) +
        ∫ x, dir (axis i) (dir (axis i) g) x * h x ∂D.bulk) := by
  have hp := dir_smooth (axis i) hg
  have hi : Integrable (fun x => dir (axis i) g x * dir (axis i) h x) D.bulk := (D.continuous_mem_bulk hp.continuous).integrable_mul
    (D.continuous_mem_bulk (dir_smooth (axis i) hh).continuous)
  have hj : Integrable (fun x => dir (axis i) (dir (axis i) g) x * h x) D.bulk := (D.continuous_mem_bulk (dir_smooth (axis i) hp).continuous).integrable_mul
    (D.continuous_mem_bulk hh.continuous)
  rw [Gauss.integral_direction D (hp.mul hh),← integral_add hi hj]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [fderiv_fun_mul (hp.differentiable (by simp) x) (hh.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul,dir]
  rw [mul_comm (h x)]

theorem wall_green_smooth (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hw : ∀ x ∈ frontier D.carrier, fderiv ℝ g x (D.normal x) = 0) :
    (∑ i, ∫ x, dir (axis i) g x * dir (axis i) h x ∂D.bulk) =
      - ∫ x, Potential.lap g x * h x ∂D.bulk := by
  have hi (i : Fin d) :
      Integrable (fun x => dir (axis i) g x * h x * ⟪D.normal x,axis i⟫) D.surface :=
    (Gauss.normal_weight D ((dir_smooth _ hg).mul hh) i).integrable (by norm_num)
  have hj (i : Fin d) :
      Integrable (fun x => dir (axis i) (dir (axis i) g) x * h x) D.bulk :=
    (D.continuous_mem_bulk (dir_smooth _ (dir_smooth _ hg)).continuous).integrable_mul
      (D.continuous_mem_bulk hh.continuous)
  have hz : (∫ x, ∑ i, dir (axis i) g x * h x * ⟪D.normal x,axis i⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    have he := hw x hx
    rw [← sum_axis (D.normal x),map_sum] at he
    simp only [map_smul,smul_eq_mul] at he
    simp only [dir,axis,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,mul_one,Pi.zero_apply,
      mul_comm _ (D.normal x _),← mul_assoc,← Finset.sum_mul]
    rw [show (∑ i, D.normal x i * fderiv ℝ g x (EuclideanSpace.single i 1)) = 0 from he,zero_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)] at hz
  simp only [D.wall_green_axis hg hh,← Finset.mul_sum,Finset.sum_add_distrib] at hz
  simp only [Potential.lap,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hj i)]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left
    (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne'))

theorem wall_green {z : D.ScalarH1} {b : D.Bulk ℝ} (hg : D.Represents z.val g)
    (hw : ∀ x ∈ frontier D.carrier, fderiv ℝ g x (D.normal x) = 0)
    (hb : ⇑b =ᵐ[D.bulk] Potential.lap g) (v : D.ScalarH1) :
    ⟪z.val.snd,v.val.snd⟫ = -⟪b,v.val.fst⟫ := by
  have hc : IsClosed {w : D.ScalarH1 | ⟪z.val.snd,w.val.snd⟫ = -⟪b,w.val.fst⟫} :=
    isClosed_eq (continuous_const.inner (𝕜 := ℝ) D.scalarDeriv.continuous)
      (continuous_const.inner (𝕜 := ℝ) D.scalarEmbed.continuous).neg
  obtain ⟨w,ht,he⟩ := scalarH1_density v
  refine hc.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  obtain ⟨h,hh⟩ := he n
  change ⟪z.val.snd,(w n).val.snd⟫ = -⟪b,(w n).val.fst⟫
  rw [PiLp.inner_apply,L2.inner_def]
  refine Eq.trans ?_ ((D.wall_green_smooth hg.1 hh.1 hw).trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.2.2 i,hh.2.2 i] with x hx hy
    simp [hx,hy,dir,mul_comm]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hb,hh.2.1] with x hx hy
    simp [hx,hy,mul_comm]

theorem neumann_ambient {b : D.Bulk ℝ} (hg : ContDiff ℝ ∞ g)
    (hw : ∀ x ∈ frontier D.carrier, fderiv ℝ g x (D.normal x) = 0)
    (hb : ⇑b =ᵐ[D.bulk] Potential.lap g) :
    D.scalarMass b = 0 ∧ ∃ c : ℝ, EqOn (D.highRep (D.neumann b).val.fst)
      (fun x => g x - c) (closure D.carrier) := by
  obtain ⟨w,hg'⟩ := TangentOperator.jet_exists D hg
  let z : D.ScalarH1 := ⟨w,hg'.hasGrad⟩
  have h := D.wall_green (z := z) hg' hw hb
  have hm := h D.constantJet
  change ⟪z.val.snd,(0 : D.Derivs ℝ)⟫ = -⟪b,D.scalarOne⟫ at hm
  rw [inner_zero_right,real_inner_comm,eq_neg_iff_add_eq_zero,zero_add] at hm
  have hb0 : D.scalarMass b = 0 := hm
  let c := D.scalarMass z.val.fst / volume.real D.carrier
  have he : z - c • D.constantJet = D.neumann b := by
    apply D.neumann_unique
    · change D.scalarMass (z.val.fst - c • D.scalarOne) = 0
      rw [show z.val.fst - c • D.scalarOne = D.centered z.val.fst from
        (D.centered_apply _).symm, D.centered_mass]
    intro v
    rw [D.centered_eq hb0]
    change ⟪z.val.snd - c • (0 : D.Derivs ℝ),v.val.snd⟫ = _
    rw [smul_zero,sub_zero,h]
  refine ⟨hb0,c,?_⟩
  have ha : ⇑(D.neumann b).val.fst =ᵐ[D.bulk] fun x => g x - c := by
    rw [← he]
    change ⇑(z.val.fst - c • D.scalarOne) =ᵐ[D.bulk] _
    filter_upwards [Lp.coeFn_sub z.val.fst (c • D.scalarOne),Lp.coeFn_smul c D.scalarOne,
      hg'.2.1,D.scalarOne_ae] with x hs hc hx hy
    simp only [hs,Pi.sub_apply,hc,Pi.smul_apply,hy,smul_eq_mul,mul_one]
    exact congrArg (· - c) hx
  have hh := highRep_eq (D := D) (u := (D.neumann b).val.fst) (f := fun x => g x - c)
    isOpen_univ (hg.continuous.sub continuous_const).continuousOn
    (ha.symm.mono fun _ hx _ => hx)
  simpa only [inter_univ] using hh

end NavierStokes.Domain
