module

public import NavierStokes.NormalWave.Transport
public import NavierStokes.NormalWave.Conjugate
import Mathlib.Tactic.Ring

/-!
# Cancellation of consecutive transport coefficients

Only the last Laplacian survives. The two other errors carry explicit
powers of the signed depth, before estimating derivatives.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Complex

variable {S : Set (Point d)} {p r : Scalar d} {x : Point d} {m : ℕ}

def series (K : ℂ) (a : ℕ → Scalar d) (n : ℕ) (x : Point d) :=
  ∑ j ∈ Finset.range (n+1), (K⁻¹)^j * a j x

theorem series_zero (K : ℂ) (a : ℕ → Scalar d) : series K a 0 = a 0 := by
  funext z
  simp [series]

theorem series_next (K : ℂ) (a : ℕ → Scalar d) (n : ℕ) :
    series K a (n+1) = fun x => series K a n x + (K⁻¹)^(n+1) * a (n+1) x :=
  funext fun _ => Finset.sum_range_succ _ _

theorem series_smooth {a : ℕ → Scalar d} {n : ℕ} (ha : ∀ j ≤ n, Near x (a j)) (K : ℂ) :
    Near x (series K a n) := by
  induction n with
  | zero =>
    rw [series_zero]
    exact ha 0 le_rfl
  | succ n ih =>
    rw [series_next]
    filter_upwards [ih (fun j hj => ha j hj.step),ha (n+1) le_rfl] with z h₁ h₂
    exact h₁.add (contDiffAt_const.mul h₂)

theorem lap_series {a : ℕ → Scalar d} {n : ℕ} (ha : ∀ j ≤ n, Near x (a j)) (K : ℂ) :
    lap (series K a n) x = series K (fun j => lap (a j)) n x := by
  induction n with
  | zero => rw [series_zero,series_zero]
  | succ n ih =>
    have h (j : ℕ) (hj : j ≤ n) := ha j hj.step
    have h₁ : Near x (fun z => (K⁻¹)^(n+1) * a (n+1) z) :=
      (ha _ le_rfl).mono fun _ hz => contDiffAt_const.mul hz
    rw [series_next,series_next K (fun j => lap _),lap_add (series_smooth h K) h₁,
      lap_scale (ha _ le_rfl),ih h]

theorem telescope {a b c : ℕ → ℂ} {K U : ℂ} (hK : K ≠ 0) (n : ℕ)
    (h₀ : b 0 = U * c 0) (h : ∀ j < n, b (j+1) + a j = U * c (j+1)) :
    (∑ j ∈ Finset.range (n+1), (K⁻¹)^j * (K * b j + a j)) =
      K * U * (∑ j ∈ Finset.range (n+1), (K⁻¹)^j * c j) + (K⁻¹)^n * a n := by
  induction n with
  | zero => simp [h₀,mul_assoc]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      Finset.sum_range_succ (fun j => (K⁻¹)^j * c j) (n+1),eq_sub_of_add_eq (h n (by omega)),
      pow_succ]
    rw [show (K⁻¹)^n * K⁻¹ * (K * (U * c (n+1) - a n) + a (n+1)) =
        (K⁻¹)^n * (U * c (n+1) - a n) + (K⁻¹)^n * K⁻¹ * a (n+1) by
          rw [mul_add, mul_assoc, ← mul_assoc K⁻¹, inv_mul_cancel₀ hK,one_mul]]
    have he : K * U * ((K⁻¹)^n * K⁻¹ * c (n+1)) = U * (K⁻¹)^n * c (n+1) := by
      calc
        _ = K * K⁻¹ * U * (K⁻¹)^n * c (n+1) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hK,one_mul]
    rw [mul_add,he]
    ring

theorem conjugate_series {a c : ℕ → Scalar d} {K U : ℂ} (hK : K ≠ 0) (n : ℕ)
    (hp : Near x p) (ha : ∀ j ≤ n, Near x (a j))
    (h₀ : transport p (a 0) x = U * c 0 x)
    (h : ∀ j < n, transport p (a (j+1)) x + lap (a j) x = U * c (j+1) x) :
    lap (series K (fun j => wave K p (a j)) n) x =
      exp (K*p x) * (K^2 * pair p p x * series K a n x +
        K * U * series K c n x + (K⁻¹)^n * lap (a n) x) := by
  have hw (j : ℕ) (hj : j ≤ n) : Near x (wave K p (a j)) := by
    filter_upwards [hp,ha j hj] with y hy hy'
    exact wave_smooth hy hy' K
  rw [lap_series hw,add_assoc,series,series,series,← telescope (a := fun j => lap (a j) x)
    (b := fun j => transport p (a j) x) (c := fun j => c j x) hK n h₀ h]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lap_wave hp (ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]
  ring

theorem near_of_smooth {f : Scalar d} (hf : Smooth S f) :
    ∀ᶠ x in 𝓝ˢ S, Near x f :=
  eventually_nhdsSet_iff_forall.mpr fun _ hx =>
    (hf.filter_mono (nhds_le_nhdsSet hx)).eventually_nhds

namespace Expansion

variable (E : Expansion S p r m)

def potential (K : ℂ) (n : ℕ) (u : Scalar d) : Scalar d :=
  series K (fun j => wave K p (E.coeff j u)) n

theorem principal_laplace (hp : Smooth S p) (n : ℕ) :
    ∀ᶠ x in 𝓝ˢ S, ∀ u : Scalar d, ContDiff ℝ ∞ u → ∀ K : ℂ, K ≠ 0 →
      lap (E.potential K n u) x = exp (K*p x) *
        (K^2 * pair p p x * series K (fun j => E.coeff j u) n x +
          K * r x^m * series K (fun j => E.error j u) n x +
          (K⁻¹)^n * lap (E.coeff n u) x) := by
  have hc (j : ℕ) : ∀ᶠ x in 𝓝ˢ S, ∀ u : Scalar d, ContDiff ℝ ∞ u → Near x (E.coeff j u) := by
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    filter_upwards [((E.coeff_local j).smooth.filter_mono (nhds_le_nhdsSet hx)).eventually_nhds]
      with z hz u hu
    exact hz.mono fun _ hy => hy u hu.contDiffAt
  have ha := (eventually_all_finite (finite_Iic n)).mpr (fun j _ => hc j)
  have hb := (eventually_all_finite (finite_Iio n)).mpr (fun j _ => E.next j)
  filter_upwards [near_of_smooth hp,E.principal,ha,hb] with x h₁ h₂ h₃ h₄ u hu K hK
  exact conjugate_series (a := fun j => E.coeff j u) (c := fun j => E.error j u)
    hK n h₁ (fun j hj => h₃ j hj u hu) (h₂ u hu.contDiffAt)
    (fun j hj => h₄ j hj u hu.contDiffAt)

end Expansion

end NavierStokes.NormalWave
