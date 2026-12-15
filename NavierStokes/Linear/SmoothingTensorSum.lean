module

public import NavierStokes.Linear.SmoothingFamily
import Mathlib.Tactic.Ring

/-! # Expansion of the spatial tensor pairing for a finite wave family -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {n : ℕ} {D : Domain n} {v : D.VGraph} {A : ℝ}
    {ι : Type} [Fintype ι]

theorem stressRow_expand (hA : 0 ≤ A) (i : Fin n)
    (hv : ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ A) (U : ι → D.Velocity) (c : ι → ℝ) :
    let w := ∑ j, c j • U j
    (∫ x, stressRow i v w w x ∂D.bulk) =
      ∑ j, ∑ k, (∫ x, stressRow i v (U j) (U k) x ∂D.bulk) * (c j * c k) := by
  intro w
  have hi (j k : ι) := (stress_row hA i hv (U j) (U k)).1.mul_const (c j*c k)
  have hu : ⇑w =ᵐ[D.bulk] (fun x => ∑ j, c j • U j x) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => c j • U j),
      ae_all_iff.mpr (fun j => Lp.coeFn_smul (c j) (U j))] with x hx hz
    rw [Finset.sum_apply] at hx
    exact hx.trans (Finset.sum_congr rfl (fun j _ => hz j))
  simp_rw [← integral_mul_const]
  have hsum (j : ι) := integral_finsetSum Finset.univ (fun k _ => hi j k)
  simp_rw [← hsum]
  rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  have he : (∑ j, c j • U j x) i = ∑ j, (c j • U j x) i :=
    map_sum (EuclideanSpace.proj i : Point n →L[ℝ] ℝ) (fun j => c j • U j x) _
  rw [stressRow,hx,inner_sum,he,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [stressRow,PiLp.smul_apply,smul_eq_mul,real_inner_smul_right]
  ring

theorem stress_expand (hA : 0 ≤ A) (hv : ∀ i, ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ A)
    (U : ι → D.Velocity) (c : ι → ℝ) :
    let w := ∑ j, c j • U j
    stress v w w = ∑ j, ∑ k, stress v (U j) (U k) * (c j * c k) := by
  intro w
  unfold stress
  have he (i : Fin n) := stressRow_expand hA i (hv i) U c
  dsimp only at he
  unfold w
  simp_rw [Finset.sum_mul, he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

def modes (ν : ι → ℝ) (U : ι → D.Path) : D.Path :=
  fun t => ∑ i, Real.cos (ν i*t) • U i t

def loads (ν : ι → ℝ) (P H : ι → D.Path) : D.Path :=
  fun t => ∑ i, (Real.cos (ν i*t) • P i t - (ν i * Real.sin (ν i*t)) • H i t)

def modePair (a s : ℝ) (P : ι → D.Path) (v : ℝ → D.VGraph) (i : ι) (t : ℝ) :=
  ⟪P i t,D.massInclusion (v (reflect a s t))⟫

def tensorPair (a s : ℝ) (U : ι → D.Path) (v : ℝ → D.VGraph) (i j : ι) (t : ℝ) :=
  stress (v (reflect a s t)) (U i t) (U j t)

theorem remove_mean {ν : ι → ℝ} (hi : Function.Injective ν)
    (Q : ι → ι → ℝ) (c : ι → ℝ) :
    (∑ i, ∑ j, Q i j * (c i*c j - if ν i = ν j then 1/2 else 0)) =
      (∑ i, ∑ j, Q i j * (c i*c j)) - ∑ i, Q i i / 2 := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_sub,Finset.sum_sub_distrib,hi.eq_iff,mul_ite,mul_zero]
  simp [div_eq_mul_inv]

theorem expand {ν : ι → ℝ} (hi : Function.Injective ν)
    {a s t : ℝ} {v : ℝ → D.VGraph} {f g z : D.Path} {P H U : ι → D.Path}
    (hA : 0 ≤ A) (hv : ∀ i, ∀ᵐ x ∂D.bulk, ‖(v (reflect a s t)).val.snd i x‖ ≤ A)
    (hf : f t - g t = z t + loads ν P H t)
    (hz : ⟪z t,D.massInclusion (v (reflect a s t))⟫ =
      -(∑ i, stress (v (reflect a s t)) (U i t) (U i t) / 2)) :
    profileTest D a s f g (modes ν U) v t =
      family ν (modePair a s P v) (modePair a s H v) (tensorPair a s U v) t := by
  have he := stress_expand hA hv (fun i => U i t) (fun i => Real.cos (ν i*t))
  dsimp only at he
  simp only [profileTest,hf,inner_add_left,hz,loads,sum_inner,inner_sub_left,real_inner_smul_left,
    modes,he,family,modePair,tensorPair]
  rw [remove_mean hi (fun i j => stress (v (reflect a s t)) (U i t) (U j t))
    (fun i => Real.cos (ν i*t))]
  have hn (i : ι) : Real.cos (ν i*t) * ⟪P i t,D.massInclusion (v (reflect a s t))⟫ -
      ν i * Real.sin (ν i*t) * ⟪H i t,D.massInclusion (v (reflect a s t))⟫ =
      ⟪P i t,D.massInclusion (v (reflect a s t))⟫ * Real.cos (ν i*t) -
      ν i * (⟪H i t,D.massInclusion (v (reflect a s t))⟫ * Real.sin (ν i*t)) := by ring
  simp_rw [hn]
  ring

end Smoothing
end NavierStokes.Linear
