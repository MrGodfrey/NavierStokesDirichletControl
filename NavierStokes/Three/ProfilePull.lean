module

public import NavierStokes.Three.Profile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for time-localized profiles -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Linear Linear.Smoothing Stress Stress.Smooth Stress.Line

variable {D : Domain 3} {Q : Set (Point 3)} {I J : Set ℝ}
  {a h N B M : ℝ} {k m : ℕ} {χ : Smooth ℝ}


variable {f : ℝ → Proto} {ι : Type} [Fintype ι]

theorem family_constant (P : ι → ℝ → Prop)
    (hp : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ P i C)
    (hm : ∀ i {B C}, P i B → B ≤ C → P i C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, P i C := by
  choose c hc he using hp
  exact ⟨∑ i,c i,Finset.sum_nonneg (fun i _ => hc i),
    fun i => hm i (he i) (Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_univ i))⟩

private theorem time_affine {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : h ∈ Ioc 0 1)
    (a t : ℝ) (hb : JetBound k g (a+h*t) B) :
    JetBound k (fun s => g (a+h*s)) t B := by
  let L := h • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun x => ?_
    change ‖h*x‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg hh.1.le,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hh.2
  let G := fun s => g (a+s)
  have hG : ContDiff ℝ ∞ G := hg.comp (contDiff_const.add contDiff_id)
  intro j hj
  change ‖iteratedFDeriv ℝ j (G ∘ L) t‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hG _ (by simp : (j : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun i _ => norm_nonneg _) fun i _ => hL)).trans ?_)
  unfold G
  rw [iteratedFDeriv_comp_add_left]
  exact hb j hj

theorem Profile.pull_time (hf : Profile m f) (hχ : HasCompactSupport χ.val) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a h : ℝ, h ∈ Ioc 0 1 → ∀ t x,
      JetBound k (fun s => (pull a h χ (f N)).val (s,x)) t (C*N^m) := by
  obtain ⟨C,hC,hb⟩ := hf.time k
  obtain ⟨M,hM,hm⟩ := hχ.exists_bound_iteratedFDeriv (regular χ) k
  refine ⟨2^k*M*C,by positivity,?_⟩
  intro N hn a h hh t x
  have hg : ContDiff ℝ ∞ (fun s => (f N).val (s,x)) :=
    (regular _).comp (contDiff_id.prodMk contDiff_const)
  have hg' : ContDiff ℝ ∞ (fun s => (f N).val (a+h*s,x)) :=
    hg.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hv := time_affine hg hh a t (hb N hn _ x)
  have hm' : JetBound k χ.val t M := fun j hj => hm j hj t
  have he := hm'.bilinear hv (regular χ).contDiffOn hg'.contDiffOn isOpen_univ
    (mem_univ _) (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
  rw [mul_assoc _ C]
  exact he.mono (mul_le_of_le_one_left (mul_nonneg (by positivity) hv.nonneg)
    ContinuousLinearMap.opNorm_lsmul_le)

theorem Profile.pull_full (hf : Profile 0 f) (hχ : HasCompactSupport χ.val) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ N : ℝ, 1 ≤ N → ∀ a h : ℝ, h ∈ Ioc 0 1 →
      Full j (pull a h χ (f N)).val (C*N^j) := by
  let P := fun (j : Fin (k+1)) (C : ℝ) => ∀ N : ℝ, 1 ≤ N → ∀ a h : ℝ, h ∈ Ioc 0 1 →
      Full j.val (pull a h χ (f N)).val (C*N^j.val)
  have hp (j) : ∃ C : ℝ, 0 ≤ C ∧ P j C := by
    obtain ⟨C,hC,hc⟩ := hf.full j.val
    obtain ⟨M,hM,hm⟩ := time_full 3 j.val hχ
    refine ⟨2^j.val*M*C,by positivity,?_⟩
    intro N hn a h hh
    have hh' : |h| ≤ (1:ℝ) := by rw [abs_of_pos hh.1]; exact hh.2
    have he := (hc N hn).pull (regular _) hm le_rfl hh' a
    refine he.mono ?_
    rw [one_pow,mul_one,zero_add]
    exact le_of_eq (by ring)
  have hmono : ∀ i {B C}, P i B → B ≤ C → P i C := by
    intro i B C hB hBC N hn a h hh
    exact (hB N hn a h hh).mono
      (mul_le_mul_of_nonneg_right hBC (pow_nonneg (zero_le_one.trans hn) _))
  obtain ⟨C,hC,hb⟩ := family_constant P hp hmono
  exact ⟨C,hC,fun j hj => hb ⟨j,Nat.lt_succ_of_le hj⟩⟩

theorem Profile.laplace (hf : Profile 0 f) :
    Profile 2 (fun N => ∑ i, (spatialAxes 3).d i ((spatialAxes 3).d i (f N))) := by
  intro js
  simp_rw [map_sum]
  exact Growth.sum (u := fun i N => mixed diff3 js
    ((spatialAxes 3).d i ((spatialAxes 3).d i (f N)))) fun i =>
      (hf.derivative (some i)).derivative (some i) js

theorem Profile.pull_heat (hf : Profile 0 f) (hχ : HasCompactSupport χ.val) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a h : ℝ, h ∈ Ioc 0 1 → ∀ t x,
      JetBound k (fun s => (Osc.scalarHeat (pull a h χ (f N))).val (s,x)) t (C*N^2) := by
  obtain ⟨C,hC,hb⟩ := hf.pull_time hχ (k+1)
  obtain ⟨Y,hY,hy⟩ := hf.laplace.pull_time hχ k
  refine ⟨C+Y,add_nonneg hC hY,?_⟩
  intro N hn a h hh t x
  let u := pull a h χ (f N)
  let v := pull a h χ (∑ i, (spatialAxes 3).d i ((spatialAxes 3).d i (f N)))
  have hd : deriv (fun s => u.val (s,x)) = fun s => (Osc.dt 3 u).val (s,x) :=
    funext fun s => (Osc.atTime_dt u s x).deriv
  have ht : JetBound k (deriv (fun s => u.val (s,x))) t (C*N^2) :=
    ((hb N hn a h hh t x).derivative).mono
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide)) hC)
  rw [hd] at ht
  have he : (fun s => (Osc.scalarHeat u).val (s,x)) =
      (fun s => (Osc.dt 3 u).val (s,x)) - (fun s => v.val (s,x)) := by
    funext s
    change ev (s,x) (Osc.scalarHeat u) = ev (s,x) (Osc.dt 3 u) - ev (s,x) v
    rw [Osc.scalarHeat,map_sub]
    congr 1
    unfold v u
    rw [map_sum,pull_ev,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsp : (spatialAxes 3).d i (pull a h χ (f N)) =
        pull a h χ ((spatialAxes 3).d i (f N)) :=
      Smooth.ext fun z => pull_spatial a h χ (f N) i z.1 z.2
    rw [hsp,pull_spatial]
  rw [he,add_mul]
  exact ht.sub (hy N hn a h hh t x)
    ((regular _).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    ((regular _).comp (contDiff_id.prodMk contDiff_const)).contDiffAt

end NavierStokes.Three
