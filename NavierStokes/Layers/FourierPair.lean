module

public import NavierStokes.Layers.FourierAverage

/-! # A real first-moment calculation for the cell compatibility condition -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace NavierStokes.Layers

structure Moment (f : ℝ → ℝ → ℝ) (a : ℝ) : Prop where
  continuous : ∀ z, Continuous (f z)
  integral : Integrates (fun z => z * avg (f z)) a

namespace Moment

variable {f g : ℝ → ℝ → ℝ} {a b : ℝ}

theorem add (h : Moment f a) (k : Moment g b) :
    Moment (fun z θ => f z θ + g z θ) (a+b) := by
  refine ⟨fun z => (h.continuous z).add (k.continuous z),
    (h.integral.add k.integral).congr ?_⟩
  intro z
  rw [avg_add (h.continuous z) (k.continuous z),mul_add]

theorem sub (h : Moment f a) (k : Moment g b) :
    Moment (fun z θ => f z θ - g z θ) (a-b) := by
  refine ⟨fun z => (h.continuous z).sub (k.continuous z),
    (h.integral.sub k.integral).congr ?_⟩
  intro z
  rw [avg_sub (h.continuous z) (k.continuous z),mul_sub]

theorem scale (h : Moment f a) (c : ℝ) : Moment (fun z θ => c * f z θ) (c*a) := by
  refine ⟨fun z => continuous_const.mul (h.continuous z),(h.integral.scale c).congr ?_⟩
  intro z
  rw [avg_mul,mul_left_comm]

theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i, Moment (f i) (a i)) :
    Moment (fun z θ => ∑ i, f i z θ) (∑ i, a i) := by
  refine ⟨fun z => continuous_finsetSum _ fun i _ => (h i).continuous z,
    (Integrates.sum Finset.univ (fun i _ => (h i).integral)).congr ?_⟩
  intro z
  rw [avg_sum _ (fun i _ => (h i).continuous z),Finset.mul_sum]

theorem eq (h : Moment f a) (he : a = b) : Moment f b := he ▸ h

theorem value (h : Moment f a) : (∫ z in Ioi 0, z * avg (f z)) = a := h.integral.eq

variable {ι : Type} [Fintype ι] {n : ι → ℕ}

theorem linear (hn : ∀ i, 0 < n i) (u : ℝ → ι → ℂ) (v : ι → ℝ) :
    Moment (fun z => signal n (u z) v) 0 := by
  refine ⟨fun z => signal_continuous _ _ _,Integrates.zero.congr ?_⟩
  intro z
  rw [avg_signal hn,mul_zero]

theorem advection (hn : ∀ i, 0 < n i) (hi : Function.Injective n) (a b : ι → ℝ) :
    Moment (advPair n a b) (∑ i, a i * b i * (1/(4*(n i:ℝ)))) := by
  refine ⟨advPair_continuous n a b,(Integrates.sum Finset.univ
    (fun i _ => (advMoment (hn i)).scale (a i * b i))).congr ?_⟩
  intro z
  rw [avg_advPair hn hi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]

theorem normal (hn : ∀ i, 0 < n i) (hi : Function.Injective n) (a b : ι → ℝ) :
    Moment (normalPair n a b) (∑ i, a i * b i * (1/(2*(n i:ℝ)))) := by
  refine ⟨normalPair_continuous n a b,(Integrates.sum Finset.univ
    (fun i _ => (normalMoment (hn i)).scale (a i * b i))).congr ?_⟩
  intro z
  rw [avg_normalPair hn hi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]

end Moment
end NavierStokes.Layers
