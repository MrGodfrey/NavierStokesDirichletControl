module

public import NavierStokes.Spaces.HighRep
import NavierStokes.Spaces.SobolevInequality
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Differentiation in the interior

Pass to the limit in the Fréchet derivatives by estimating their norms
by sums of the norms of coordinate derivatives.
-/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {V : Set (Point d)}
  {g : List (Fin d) → D.Bulk ℝ}

def towerDiff (f : List (Fin d) → Point d → ℝ) (l : List (Fin d))
    (x : Point d) : Point d →L[ℝ] ℝ :=
  ∑ i : Fin d, f (i::l) x • EuclideanSpace.proj i

@[simp] theorem towerDiff_axis (f : List (Fin d) → Point d → ℝ)
    (l : List (Fin d)) (x : Point d) (i : Fin d) :
    towerDiff f l x (axis i) = f (i::l) x := by
  simp [towerDiff,sum_apply,axis,EuclideanSpace.single]

theorem towerDiff_continuousOn {f : List (Fin d) → Point d → ℝ}
    (hf : ∀ l, ContinuousOn (f l) V) (l : List (Fin d)) :
    ContinuousOn (towerDiff f l) V :=
  continuousOn_finsetSum _ fun i _ => (hf (i::l)).smul continuousOn_const

theorem SmoothTower.hasFDerivAt {f : List (Fin d) → Point d → ℝ}
    (hf : D.SmoothTower V f) (l : List (Fin d)) {x : Point d} (hx : x ∈ D.carrier ∩ V) :
    HasFDerivAt (f l) (towerDiff f l x) x := by
  have he : fderiv ℝ (f l) x = towerDiff f l x := by
    ext y
    rw [← sum_axis y,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,hf.grad l x hx,towerDiff_axis]
  rw [← he]
  exact ((hf.smooth l).differentiable (by simp) x).hasFDerivAt

theorem towerDiff_uniform {F : ℕ → List (Fin d) → Point d → ℝ}
    {f : List (Fin d) → Point d → ℝ}
    (ht : ∀ l, TendstoUniformlyOn (fun n => F n l) (f l) atTop V)
    (l : List (Fin d)) :
    TendstoUniformlyOn (fun n => towerDiff (F n) l) (towerDiff f l) atTop V := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (d+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_all.mpr (fun i : Fin d =>
    (Metric.tendstoUniformlyOn_iff.mp (ht (i::l))) δ hd)] with n hn
  intro x hx
  rw [dist_eq_norm]
  refine (opNorm_le_sum_axis _).trans_lt ((Finset.sum_le_sum
    (g := fun _ => δ) (fun i _ => ?_)).trans_lt ?_)
  · rw [sub_apply,towerDiff_axis,towerDiff_axis,← dist_eq_norm]
    exact (hn i x hx).le
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h : ((d:ℝ)+1)*δ = ε := mul_div_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)
    linarith

theorem GradTower.highRep_hasFDerivAt [NeZero d] (hg : D.GradTower g)
    (l : List (Fin d)) {x : Point d} (hx : x ∈ D.carrier) :
    HasFDerivAt (D.highRep (g l)) (towerDiff (D.highRep ∘ g) l x) x := by
  obtain ⟨V,_,ho,hxV,h⟩ := high_patch (subset_closure hx)
  obtain ⟨A,hA,ht⟩ := h g hg
  have hu (m) : TendstoUniformlyOn (fun n => A n m) ((D.highRep ∘ g) m) atTop
      (D.carrier ∩ V) := (ht m).1.mono (
        inter_subset_inter subset_closure (Subset.refl _))
  exact hasFDerivAt_of_tendstoUniformlyOn (D.isOpen.inter ho) (towerDiff_uniform hu l)
    (fun n y hy => (hA n).hasFDerivAt l hy) (fun _ hy => (hu l).tendsto_at hy) ⟨hx,hxV⟩

end NavierStokes.Domain
