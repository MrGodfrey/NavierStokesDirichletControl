module

public import NavierStokes.BoundaryLocal.AdjointJet
public import NavierStokes.Linear.Classical
import Mathlib.Tactic.Linarith

/-! # A bulk gradient bound from interior space-time estimates -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {n : ℕ} [NeZero n] {D : Domain n} {a s t A h : ℝ} {v : ℝ → D.VGraph}
  {G : Background n} {y : D.VGraph} {l : D.Path}

theorem gradient_rep (hu : ∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a s))
    (ht : t ∈ Ioo a s) (j : Fin n) :
    ∀ᵐ x ∂D.bulk, (v t).val.snd j x =
      fderiv ℝ (Strong.field (D.massInclusion ∘ v)) (t,x) (0,axis j) := by
  let w := D.vToDirichlet (v t)
  have hw : w.val.fst = (D.massInclusion ∘ v) t := rfl
  have hg (i : Fin n) := (field_space_rep hu ht hw i j).highRep_smoothOn.2.trans
    (D.componentBulk_ae i _)
  filter_upwards [ae_all_iff.mpr hg,ae_restrict_mem D.isOpen.measurableSet] with x hx hz
  have hi := subset_closure hz
  have hN : Ioo a s ×ˢ closure D.carrier ∈ 𝓝 (t,x) :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (mem_of_superset (D.isOpen.mem_nhds hz) subset_closure)
  have hd := ((field_smooth isOpen_Ioo hu).contDiffAt hN).differentiableAt (by simp)
  have hy := (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  ext i
  have he := (EuclideanSpace.proj i : Point n →L[ℝ] ℝ).hasFDerivAt.comp x
    (hd.hasFDerivAt.comp x hy)
  have hp := he.hasFDerivWithinAt.fderivWithin (D.uniqueDiffOn_closure x hi)
  refine Eq.trans (hx i).symm ?_
  rw [← field_space hu ht hw i j hi]
  exact congrArg (fun L : Point n →L[ℝ] ℝ => L (axis j)) hp

theorem gradient_bound (hu : ∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a s))
    (ht : t ∈ Ioo a s)
    (hb : ∀ x ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ 1 (Strong.field (D.massInclusion ∘ v))
        (Ioo a s ×ˢ closure D.carrier) (t,x)‖ ≤ A) (j : Fin n) :
    ∀ᵐ x ∂D.bulk, ‖(v t).val.snd j x‖ ≤ A := by
  filter_upwards [gradient_rep hu ht j,ae_restrict_mem D.isOpen.measurableSet] with x hx hz
  have hN : Ioo a s ×ˢ closure D.carrier ∈ 𝓝 (t,x) :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (mem_of_superset (D.isOpen.mem_nhds hz) subset_closure)
  have he := hb x (subset_closure hz)
  rw [norm_iteratedFDerivWithin_one _ (uniqueDiffWithinAt_of_mem_nhds hN),
    fderivWithin_of_mem_nhds hN] at he
  rw [hx]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simpa only [Prod.norm_def,norm_zero,axis_norm,max_eq_right zero_le_one,mul_one] using
    (mul_le_mul_of_nonneg_right he (norm_nonneg ((0:ℝ),axis j)))

theorem adjoint_gradient (D : Domain n) (G : Background n) (hd : n = 2 ∨ n = 3) (p q : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    ∀ {y : D.VGraph} {v : ℝ → D.VGraph} {l : D.Path}, ‖D.massInclusion y‖ = 1 →
    Solution D.massInclusion (G.reversed D a (a+7*h/8)) a (a+7*h/8) y 0 v l →
    ∀ t ∈ Ioo a (a+3*h/4), ∀ j : Fin n,
    ∀ᵐ x ∂D.bulk, ‖(v (reflect a (a+7*h/8) t)).val.snd j x‖ ≤ C * (h/8)⁻¹^N := by
  obtain ⟨C,hC,N,hN⟩ := adjoint_field_bound D G hd p q 1
  refine ⟨C,hC,N,fun {a h} ha hb hh {y v l} hy hv t ht j => ?_⟩
  let s := a+7*h/8
  have hs : reflect a s t ∈ Ioo a s := by
    unfold reflect s
    constructor <;> linarith [ht.1,ht.2,hh.1]
  have hu := (Background.orders (B := G.reverse a s) hd hv).1
  refine gradient_bound hu hs (fun x hx => ?_) j
  have hz := hN (δ := h/8) hv ha (by linarith [hh.1]) (by linarith [hh.2])
    (by linarith [hh.1]) (by linarith [hh.2]) _ hs (by unfold reflect s; linarith [ht.2]) x hx
  rwa [hy,mul_one] at hz

end Smoothing
end NavierStokes.Linear
