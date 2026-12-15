module

public import NavierStokes.Spaces.ExtensionCube
public import NavierStokes.Spaces.SmoothGradient
public import NavierStokes.Spaces.RellichFour
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Positivity

/-!
# The full H¹ to L⁴ embedding in dimensions two and three

No zero trace is required. The graph norm is the inhomogeneous norm,
including both the field and all weak derivatives.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff NNReal ENNReal Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Represents.fderiv_bound {z : D.Jet E} {u : Point d → E} (hu : D.Represents z u) :
    eLpNorm (fderiv ℝ u) 2 D.bulk ≤ ENNReal.ofReal ‖z‖ := by
  have hm := D.continuous_mem_bulk (hu.1.continuous_fderiv (by simp))
  let v := hm.toLp (fderiv ℝ u)
  have he : eLpNorm (fderiv ℝ u) 2 D.bulk = ENNReal.ofReal ‖v‖ := by
    rw [ofReal_norm,Lp.eNorm_def,eLpNorm_congr_ae hm.coeFn_toLp]
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),l2_norm_sq]
  have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  refine (integral_mono_ae hv (D.traceEnergy_integrable hu.1) ?_).trans hu.energy_le
  filter_upwards [hm.coeFn_toLp] with x hx
  change ‖v x‖^2 ≤ _
  rw [show v x = _ from hx]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem sobolev_four_on_smoothJets (D : Domain d) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D.smoothJets E, eLpNorm z.fst 4 D.bulk ≤ ENNReal.ofReal (C * ‖z‖) := by
  obtain ⟨C,hC,H⟩ := D.sobolev_four_smooth_unrestricted (E := E) hd
  refine ⟨C.toReal * (1+3),by positivity,?_⟩
  rintro z ⟨u,hu,hc⟩
  have h₀ : eLpNorm u 2 D.bulk ≤ ENNReal.ofReal ‖z‖ := by
    rw [← eLpNorm_congr_ae hu.2.1,← Lp.eNorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (WithLp.norm_fst_le (α := D.Bulk E) z)
  rw [eLpNorm_congr_ae hu.2.1]
  refine (H u (hu.1.of_le (by simp)) hc).trans ?_
  refine (mul_le_mul_right (add_le_add h₀ (mul_le_mul_right hu.fderiv_bound 3)) C).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hC, ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat,mul_assoc,add_mul,one_mul]

variable [CompleteSpace E]

theorem sobolev_four_H1 (D : Domain d) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : D.gradientGraph E,
      eLpNorm z.val.fst 4 D.bulk ≤ ENNReal.ofReal (C * ‖z‖) := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> simp⟩
  obtain ⟨C,hC,H⟩ := D.sobolev_four_on_smoothJets E hd
  refine ⟨C,hC,?_⟩
  intro z
  have hz : z.val ∈ closure (D.smoothJets E : Set (D.Jet E)) := by
    rw [D.closure_smoothJets]
    exact z.property
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have hv : Tendsto (fun n => (w n).fst) atTop (𝓝 z.val.fst) :=
    ((WithLp.continuous_fst _ _ _).tendsto z.val).comp ht
  obtain ⟨k,hk,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have he : Tendsto (fun n => ENNReal.ofReal (C * ‖w (k n)‖)) atTop
      (𝓝 (ENNReal.ofReal (C * ‖z‖))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.mul (ht.comp hk.tendsto_atTop).norm)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => ⇑(w (k n)).fst)
    (fun _ => Lp.aestronglyMeasurable _) z.val.fst (Lp.aestronglyMeasurable _) ha).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall fun n => H _ (hw (k n)))).trans_eq he.liminf_eq

theorem memLp_four_H1 (hd : d = 2 ∨ d = 3) {u : D.Bulk E} (hu : D.H1 u) :
    MemLp u 4 D.bulk := by
  obtain ⟨g,hg⟩ := hu
  obtain ⟨_,_,H⟩ := D.sobolev_four_H1 E hd
  exact (H ⟨WithLp.toLp 2 (u,g),hg⟩).trans_lt ENNReal.ofReal_lt_top

theorem gradientGraph_mem_four (hd : d = 2 ∨ d = 3) (z : D.gradientGraph E) :
    MemLp z.val.fst 4 D.bulk := memLp_four_H1 hd ⟨z.val.snd,z.property⟩

def fourLinear (D : Domain d) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hd : d = 2 ∨ d = 3) : D.gradientGraph E →ₗ[ℝ] Lp E 4 D.bulk where
  toFun z := (gradientGraph_mem_four hd z).toLp _
  map_add' z w := by
    apply Lp.ext
    refine (gradientGraph_mem_four hd (z+w)).coeFn_toLp.trans ?_
    refine (Lp.coeFn_add z.val.fst w.val.fst).trans ?_
    exact ((gradientGraph_mem_four hd z).coeFn_toLp.add
      (gradientGraph_mem_four hd w).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' c z := by
    apply Lp.ext
    refine (gradientGraph_mem_four hd (c • z)).coeFn_toLp.trans ?_
    refine (Lp.coeFn_smul c z.val.fst).trans ?_
    exact ((gradientGraph_mem_four hd z).coeFn_toLp.fun_comp (c • ·)).symm.trans
      (Lp.coeFn_smul c _).symm

def fourEmbed (D : Domain d) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hd : d = 2 ∨ d = 3) : D.gradientGraph E →L[ℝ] Lp E 4 D.bulk :=
  (D.fourLinear E hd).mkContinuousOfExistsBound (by
    obtain ⟨C,hC,H⟩ := D.sobolev_four_H1 E hd
    refine ⟨C,fun z => ?_⟩
    change ‖(gradientGraph_mem_four hd z).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (H z)).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))

theorem fourEmbed_ae (hd : d = 2 ∨ d = 3) (z : D.gradientGraph E) :
    ⇑(D.fourEmbed E hd z) =ᵐ[D.bulk] z.val.fst := (gradientGraph_mem_four hd z).coeFn_toLp

theorem fourEmbed_injective (hd : d = 2 ∨ d = 3) : Function.Injective (D.fourEmbed E hd) := by
  intro z w he
  have hu : z.val.fst = w.val.fst := by
    apply Lp.ext
    refine (fourEmbed_ae hd z).symm.trans ?_
    rw [he]
    exact fourEmbed_ae hd w
  have hg : D.HasGrad z.val.fst z.val.snd := z.property
  rw [hu] at hg
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext hu (hg.unique w.property)

end NavierStokes.Domain
