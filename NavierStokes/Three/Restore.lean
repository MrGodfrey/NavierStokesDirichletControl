module

public import NavierStokes.Three.Dilate
public import NavierStokes.Linear.SmoothingScaled
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

open Stress.Smooth
variable {I I' : Set ℝ} {r R h C : ℝ}


def dilateScalar (a R r : ℝ) (g : Smooth ℝ) : Smooth ℝ :=
  ⟨fun t => r*g.val (a+R*t), contDiff_const.mul (g.regular.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)))⟩

variable [Fintype ι] [Fintype J] {M : Exterior D Q ι} {T : D.TubeWidth}
    {α : ι → Smooth ℝ} {W : J → Wave D I Q 2} {f g E : Body} {p F : Proto}

theorem Data.dilate (hw : Data M T (k+1) B δ α W f g p F E)
    (hr : 0 < r) (hR : 1 ≤ R) (hd : δ ∈ Ioc 0 1) (hB : 1 ≤ B)
    (hc : r*B*R^(k+1) ≤ C) (h : Retimes I I' a R (Smooth.const r)) :
    Data M T k C δ (dilateScalar a R r ∘ α) (h.wave ∘ W)
      (pull a R (Smooth.const r^2) ∘ f) (pull a R (Smooth.const r^2) ∘ g)
      (pull a R (Smooth.const r^2) p) (pull a R (Smooth.const r^2) F)
      (pull a R (Smooth.const r^2) ∘ E) := by
  have hs (i) : tsupport (dilateScalar a R r (α i)).val ⊆
      (fun t => a+R*t) ⁻¹' tsupport (α i).val := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (by fun_prop))
    intro t ht
    exact subset_tsupport _ (right_ne_zero_of_mul (show r*(α i).val (a+R*t) ≠ 0 from ht))
  refine ⟨fun i => h.sq.inside (hw.source i),
    fun i => dilate_square ((hw.full i).lower (Nat.le_succ _)) hr hR hB hc (Nat.le_succ _) a,
    ?_,?_,?_,?_,hw.inner.dilate hr hR hd hB hc h⟩
  · intro i
    refine ((hw.compact i).image (show Continuous (fun u : ℝ => (u-a)/R) by fun_prop)).of_isClosed_subset
      (isClosed_tsupport _) ?_
    intro t ht
    exact ⟨a+R*t,hs i ht,by have : 0 < R := (by positivity); dsimp; field_simp ; ring⟩
  · intro i t ht
    exact h.maps t (subset_tsupport _ hr.ne') (hw.support i (hs i ht))
  · intro i t
    refine (dilate_time (α i).regular (fun s => (hw.slow i s).lower (Nat.le_succ _))
      hR hr.le a t).mono ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ _)) (by positivity)).trans hc
  · intro t x
    have he (b : Body) : assemble (pull a R (Smooth.const r^2) ∘ b) t x =
        r^2 • assemble b (a+R*t) x := by ext i; rfl
    rw [he,he,hw.balance,smul_add,Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by
      change _ = (r*(α i).val (a+R*t))^2 • _
      rw [mul_pow,mul_smul])


end NavierStokes.Three
