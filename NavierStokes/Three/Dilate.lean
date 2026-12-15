module

public import NavierStokes.Three.Time
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Rescaling both stages of the normalized mean equation. -/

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

theorem CompactBounds.dilate {W : Wave D I Q 2} (hw : CompactBounds (k+1) B δ W)
    (hr : 0 < r) (hR : 1 ≤ R) (hd : δ ∈ Ioc 0 1) (hB : 1 ≤ B)
    (hc : r*B*R^(k+1) ≤ C) (h : Retimes I I' a R (Smooth.const r)) :
    CompactBounds k C δ (h.wave W) := by
  have hδ := hd.1
  have aux (j) (hj : j ≤ k+1) : r*(B*δ⁻¹^j*R^j) ≤ C*δ⁻¹^j := by
    rw [show r*(B*δ⁻¹^j*R^j) = r*B*R^j*δ⁻¹^j by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hj)
      (by positivity)).trans hc) (by positivity)
  have hu : r*(B*R^k) ≤ C := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ _)) (by positivity)).trans hc
  have H (j) (hj : j ≤ k+1) : Full j (h.wave W).A.uncurry (C*δ⁻¹^j) :=
    (dilate_full W.smooth (hw.fullA j hj) hR hr.le a).mono (aux j hj)
  refine ⟨?_,fun j hj => ?_,?_,?_,by simpa using H 1 (by omega),?_,
    fun j hj => H j (by omega)⟩
  · have he : tsupport (h.wave W).A.uncurry ⊆ slot a R ⁻¹' tsupport W.A.uncurry := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage (slot_smooth a R).continuous)
      rintro ⟨t,x⟩ ht
      apply subset_tsupport
      intro hz
      change r • W.A (a+R*t) x ≠ 0 at ht
      change W.A (a+R*t) x = 0 at hz
      exact ht (by rw [hz,smul_zero])
    intro z hz
    exact ⟨h.maps z.1 (subset_tsupport _ hr.ne') (hw.spatial (he hz)).1,(hw.spatial (he hz)).2⟩
  · exact (dilate_full W.H.regular (hw.input j (by omega)) hR hr.le a).mono (aux j (by omega))
  · intro t x
    exact (dilate_time (W.H.regular.comp (contDiff_id.prodMk (contDiff_const (c := x))))
      (fun s => (hw.slow s x).lower (Nat.le_succ _)) hR hr.le a t).mono hu
  · intro t x
    exact (dilate_time (W.smooth.comp (contDiff_id.prodMk (contDiff_const (c := x))))
      (fun s => (hw.velocity s x).lower (Nat.le_succ _)) hR hr.le a t).mono hu
  · intro t x
    exact (dilate_heat_bound hw (zero_le_one.trans hB) hR hr.le hd a t x).mono
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

theorem dilate_square {j : ℕ} {f : Proto} (hf : Full j f.val (B^2))
    (hr : 0 < r) (hR : 1 ≤ R) (hB : 1 ≤ B) (hc : r*B*R^(k+1) ≤ C) (hj : j ≤ k+1) (a : ℝ) :
    Full j (pull a R (Smooth.const r^2) f).val (C^2) := by
  refine (dilate_full f.regular hf hR (sq_nonneg r) a).mono ?_
  rw [← mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR
    (show j ≤ (k+1)*2 by omega)) (sq_nonneg _)).trans
      (by rw [pow_mul,← mul_pow]; exact pow_le_pow_left₀ (by positivity) hc _)

theorem CompactData.dilate [Fintype J] {g : Body} {W : J → Wave D I Q 2}
    {p F : Proto} {E : Body} (hw : CompactData (k+1) B δ g W p F E)
    (hr : 0 < r) (hR : 1 ≤ R) (hd : δ ∈ Ioc 0 1) (hB : 1 ≤ B)
    (hc : r*B*R^(k+1) ≤ C) (h : Retimes I I' a R (Smooth.const r)) :
    CompactData k C δ (pull a R (Smooth.const r^2) ∘ g) (h.wave ∘ W)
      (pull a R (Smooth.const r^2) p) (pull a R (Smooth.const r^2) F)
      (pull a R (Smooth.const r^2) ∘ E) := by
  refine ⟨fun j => (hw.wave j).dilate hr hR hd hB hc h,
    h.sq.inside hw.pressure,h.sq.inside hw.control,fun i => h.sq.inside (hw.error i),
    ?_,dilate_square (hw.full.lower (Nat.le_succ _)) hr hR hB hc (Nat.le_succ _) a,?_⟩
  · intro i
    apply Smooth.ext
    rintro ⟨t,x⟩
    have hz := congrArg (ev (a+R*t,x)) (hw.identity i)
    split <;> simp_all only [ite_true,ite_false,corrected,map_add,map_sum,Function.comp_apply,
      pull_spatial,Retimes.wave,pull_ev,← Finset.mul_sum,← mul_add,zero_add]
  · intro i
    refine (dilate_full (E i).regular (hw.small i) hR (sq_nonneg r) a).mono ?_
    rw [pow_zero,mul_one,← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)).trans hc) 2) (sq_nonneg _)

end NavierStokes.Three
