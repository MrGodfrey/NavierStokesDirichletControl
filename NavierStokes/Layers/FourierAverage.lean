module

public import NavierStokes.Layers.FourierMoments

/-! # Orthogonality of finite signals with separated positive frequencies -/

@[expose] public section
noncomputable section

open Set MeasureTheory Complex
open scoped ComplexConjugate

namespace NavierStokes.Layers

variable {ι : Type} [Fintype ι] {n : ι → ℕ}

def signal (n : ι → ℕ) (u : ι → ℂ) (a : ι → ℝ) (θ : ℝ) :=
  ∑ i, a i * wave (n i) (u i) θ

theorem signal_continuous (n : ι → ℕ) (u : ι → ℂ) (a : ι → ℝ) :
    Continuous (signal n u a) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (wave_continuous _ _)

theorem avg_signal (hn : ∀ i, 0 < n i) (u : ι → ℂ) (a : ι → ℝ) :
    avg (signal n u a) = 0 := by
  unfold signal
  rw [avg_sum _ (F := fun i θ => a i * wave (n i) (u i) θ)
    (fun i _ => continuous_const.mul (wave_continuous _ _))]
  apply Finset.sum_eq_zero
  intro i _
  rw [avg_mul,avg_wave_ne (by exact_mod_cast (hn i).ne'),mul_zero]

theorem avg_signal_mul (hn : ∀ i, 0 < n i) (hi : Function.Injective n)
    (u v : ι → ℂ) (a b : ι → ℝ) :
    avg (fun θ => signal n u a θ * signal n v b θ) =
      ∑ i, a i * b i * ((1/2:ℝ) * (u i * conj (v i)).re) := by
  classical
  let W := fun i j θ => (a i * b j) * (wave (n i) (u i) θ * wave (n j) (v j) θ)
  have hw (i j) : Continuous (W i j) := continuous_const.mul
    ((wave_continuous _ _).mul (wave_continuous _ _))
  have he (θ : ℝ) : signal n u a θ * signal n v b θ = ∑ i, ∑ j, W i j θ := by
    simp only [signal,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold W
    ring
  simp_rw [he]
  rw [avg_sum _ (F := fun i θ => ∑ j, W i j θ)
    (fun i _ => continuous_finsetSum _ fun j _ => hw i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [avg_sum _ (F := W i) (fun j _ => hw i j),Finset.sum_eq_single i]
  · unfold W
    rw [avg_mul,avg_wave_mul (by exact_mod_cast hn i) (by exact_mod_cast hn i),ite_eq_left rfl]
  · intro j _ hj
    have hne : (n i:ℤ) ≠ (n j:ℤ) := by exact_mod_cast (fun h => hj (hi h).symm : n i ≠ n j)
    unfold W
    rw [avg_mul,avg_wave_mul (by exact_mod_cast hn i) (by exact_mod_cast hn j),
      ite_eq_right hne,mul_zero]
  · simp

def advPair (n : ι → ℕ) (a b : ι → ℝ) (z θ : ℝ) :=
  signal n (fun i => wallFactor (n i) z) a θ *
    signal n (fun i => wallFactor (n i) z) b θ -
  signal n (fun _ => 1) a θ * signal n (fun _ => 1) b θ

def normalPair (n : ι → ℕ) (a b : ι → ℝ) (z θ : ℝ) :=
  (-1:ℝ) * (signal n (fun i => wallPrimitive (n i) z) a θ *
    signal n (fun i => wallSlope (n i) z) b θ)

theorem advPair_continuous (n : ι → ℕ) (a b : ι → ℝ) (z : ℝ) :
    Continuous (advPair n a b z) :=
  ((signal_continuous _ _ _).mul (signal_continuous _ _ _)).sub
    ((signal_continuous _ _ _).mul (signal_continuous _ _ _))

theorem normalPair_continuous (n : ι → ℕ) (a b : ι → ℝ) (z : ℝ) :
    Continuous (normalPair n a b z) :=
  continuous_const.mul ((signal_continuous _ _ _).mul (signal_continuous _ _ _))

theorem avg_advPair (hn : ∀ i, 0 < n i) (hi : Function.Injective n)
    (a b : ι → ℝ) (z : ℝ) :
    avg (advPair n a b z) = ∑ i, a i * b i * advMean (n i) z := by
  unfold advPair
  rw [avg_sub (f := fun θ => signal n (fun i => wallFactor (n i) z) a θ *
      signal n (fun i => wallFactor (n i) z) b θ)
    (g := fun θ => signal n (fun _ => 1) a θ * signal n (fun _ => 1) b θ)
    (Continuous.mul (signal_continuous _ _ _) (signal_continuous _ _ _))
      (Continuous.mul (signal_continuous _ _ _) (signal_continuous _ _ _)),
    avg_signal_mul hn hi,avg_signal_mul hn hi,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [advMean,map_one,one_mul,one_re]
  ring

theorem avg_normalPair (hn : ∀ i, 0 < n i) (hi : Function.Injective n)
    (a b : ι → ℝ) (z : ℝ) :
    avg (normalPair n a b z) = ∑ i, a i * b i * normalMean (n i) z := by
  unfold normalPair
  rw [avg_mul,avg_signal_mul hn hi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold normalMean
  ring

end NavierStokes.Layers
