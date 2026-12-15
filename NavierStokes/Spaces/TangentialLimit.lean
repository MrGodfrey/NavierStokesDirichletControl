module

public import NavierStokes.Spaces.TangentOperator
public import NavierStokes.Spaces.AreaFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing a scalar normal derivative lifting to H¹

All derivative directions use the same approximating inputs, so the
antisymmetric combinations continue to satisfy the divergence constraint.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

namespace NavierStokes.Domain.TangentOperator

variable {d : ℕ} {D : Domain d} (S : D.TangentOperator)

def part (i : Fin d) (f : Point d → ℝ) : Point d → ℝ :=
  fun x => fderiv ℝ (S.T f) x (axis i)

theorem partial_smooth (i : Fin d) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (S.part i f) :=
  ((S.smooth hf).fderiv_right (by simp)).clm_apply contDiff_const

theorem partial_sub (i : Fin d) {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : S.part i (f-g) = S.part i f - S.part i g := by
  funext x
  rw [part,map_sub,fderiv_sub ((S.smooth hf).differentiable (by simp) x)
    ((S.smooth hg).differentiable (by simp) x)]
  rfl

theorem jet_exists (D : Domain d) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ z : D.Jet ℝ, D.Represents z f := by
  have hm := D.continuous_mem_bulk hf.continuous
  have hd (i : Fin d) : MemLp (fun x => fderiv ℝ f x (axis i)) 2 D.bulk :=
    D.continuous_mem_bulk ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact ⟨WithLp.toLp 2 (hm.toLp _,WithLp.toLp 2 fun i => (hd i).toLp _),
    hf,hm.coeFn_toLp,fun i => (hd i).coeFn_toLp⟩

theorem partial_limit (i : Fin d) {z : ℕ → D.Jet ℝ} {f : ℕ → Point d → ℝ}
    (hz : CauchySeq z) (hf : ∀ n, D.Represents (z n) (f n)) :
    ∃ (q : ℕ → D.Jet ℝ) (w : D.Jet ℝ), Tendsto q atTop (𝓝 w) ∧
      ∀ n, D.Represents (q n) (S.part i (f n)) := by
  choose q hq using fun n => jet_exists D (S.partial_smooth i (hf n).1)
  obtain ⟨C,H⟩ := S.bound
  have hC : CauchySeq q := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz (ε/(|C|+1)) (by positivity)
    refine ⟨N,?_⟩
    intro m hm n hn
    have hp := (hq m).sub (hq n)
    rw [← S.partial_sub i (hf m).1 (hf n).1] at hp
    have he := H i ((hf m).sub (hf n)) hp
    rw [← dist_eq_norm,← dist_eq_norm] at he
    refine he.trans_lt ?_
    have hlt := (lt_div_iff₀ (by positivity : 0 < |C|+1)).mp (hN m hm n hn)
    rw [mul_comm] at hlt
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (lt_add_one _).le) dist_nonneg) hlt
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨q,w,hw,hq⟩

def normalFactor (D : Domain d) (i : Fin d) : Multiplier d ℝ ℝ :=
  let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).comp (EuclideanSpace.proj i)
  ⟨B ∘ D.normalExtension,B.contDiff.comp D.normalExtension_smooth,
    D.normalExtension_compact.comp_left (map_zero B)⟩

theorem normalFactor_ae (i : Fin d) (a : D.Wall ℝ) :
    ⇑((normalFactor D i).act D.surface a) =ᵐ[D.surface] fun x => D.normal x i * a x := by
  refine ((normalFactor D i).act_ae a).trans ?_
  filter_upwards [D.ae_boundary] with x hx
  change D.normalExtension x i * a x = _
  rw [D.normalExtension_eq hx]

theorem derivatives {u : D.Bulk ℝ} {a : D.Wall ℝ} (ha : D.HasTrace u a) :
    ∃ (f : ℕ → Point d → ℝ) (q : Fin d → ℕ → D.Bulk ℝ) (w : Fin d → D.Bulk ℝ),
      (∀ n, ContDiff ℝ ∞ (f n)) ∧
      ∀ i, Tendsto (q i) atTop (𝓝 (w i)) ∧
        D.HasTrace (w i) ((normalFactor D i).act D.surface a) ∧
        ∀ n, ⇑(q i n) =ᵐ[D.bulk] S.part i (f n) := by
  obtain ⟨g,_,hc⟩ := ha
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose f hf hb using fun n =>
    (show ∃ f, D.Represents (p n).1 f ∧ ⇑(p n).2 =ᵐ[D.surface] f from hp n)
  choose q w hw hq using fun i => S.partial_limit i ((continuous_fst.tendsto _).comp ht).cauchySeq hf
  refine ⟨f,fun i n => (q i n).fst,fun i => (w i).fst,fun n => (hf n).1,?_⟩
  intro i
  refine ⟨((WithLp.continuous_fst _ _ _).tendsto _).comp (hw i),?_,fun n => (hq i n).2.1⟩
  refine ((mem_traceClosure_iff (z := w i)).mp ?_).2
  have hh := ((normalFactor D i).act D.surface).continuous.continuousAt.tendsto.comp ((continuous_snd.tendsto _).comp ht)
  refine mem_closure_of_tendsto ((hw i).prodMk_nhds hh) (Eventually.of_forall fun n => ?_)
  refine ⟨_,hq i n,(normalFactor_ae i (p n).2).trans ?_⟩
  filter_upwards [hb n,D.ae_boundary] with x hx hy
  rw [hx,part,S.deriv (hf n).1 x hy]
  simp [axis,EuclideanSpace.inner_single_right]

end NavierStokes.Domain.TangentOperator
