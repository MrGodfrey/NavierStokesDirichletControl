module

public import NavierStokes.Stress.OscProjection
public import NavierStokes.Layers.SmallBasis
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

abbrev Harmonic (ι : Type) := ι ⊕ (ι × ι)

variable {ι : Type} (n : ι → ℕ) (w : ι → Wave D I Q j) (U : Field d)

def cosine (k : ℕ) (θ : ℝ) := Real.cos (k * θ)

theorem cosine_wave (k : ℕ) : cosine k = wave (k : ℤ) 1 := by
  funext θ
  simp [cosine,wave,phase,Complex.exp_re]

theorem cosine_trig (k : ℕ) : Trig (cosine k) := by rw [cosine_wave]; exact .basic _ _

def factor : Harmonic ι → ℝ → ℝ
  | .inl i => cosine (n i)
  | .inr (i,k) => fun θ => cosine (n i) θ * cosine (n k) θ

theorem factor_trig (l : Harmonic ι) : Trig (factor n l) := by
  rcases l with i | ⟨i,k⟩
  · exact cosine_trig _
  exact (cosine_trig _).mul (cosine_trig _)

theorem factor_linear (hn : ∀ i, 0 < n i) (i : ι) : avg (factor n (.inl i)) = 0 := by
  rw [factor,cosine_wave,avg_wave_ne (by exact_mod_cast (hn i).ne')]

theorem factor_quadratic [DecidableEq ι] (hn : ∀ i, 0 < n i)
    (hi : Function.Injective n) (i k : ι) :
    avg (factor n (.inr (i,k))) = if i = k then 1/2 else 0 := by
  simp only [factor,cosine_wave]
  rw [avg_wave_mul (by exact_mod_cast hn i) (by exact_mod_cast hn k)]
  simp [hi.eq_iff]

def coefficient : Harmonic ι → Field d
  | .inl i => mixed U (w i).A
  | .inr (i,k) => paired (w i).A (w k).A

theorem coefficient_load (hQ : Q ⊆ D.carrier)
    (hu : Regular U) (he : ∀ t ∈ I, EqOn (U t) 0 (frontier D.carrier)) (l : Harmonic ι) :
    Load D I (coefficient w U l) := by
  rcases l with i | ⟨i,k⟩
  · exact mixed_load _ hu he
  exact paired_load _ _ hQ

variable {a b : ℝ} {W : ι → Wave D (Ioo a b) Q j} {U}

abbrev Projections (W : ι → Wave D (Ioo a b) Q j) (U : Field d) :=
  ∀ l, Projected D a b (coefficient W U l)

theorem projections [NeZero d] (hQ : Q ⊆ D.carrier)
    (hu : Regular U) (he : ∀ t ∈ Ioo a b, EqOn (U t) 0 (frontier D.carrier))
    (W : ι → Wave D (Ioo a b) Q j) : Nonempty (Projections W U) :=
  ⟨fun l => Classical.choice (coefficient_load W U hQ hu he l).project⟩

def corrector (P : Projections W U) : FourierSum d (Harmonic ι) where
  F l := (P l).V
  g l θ := -periodicPrimitive (factor n l) θ
  smooth l := (P l).smooth
  trig l := by simpa only [neg_one_mul] using (factor_trig n l).primitive_spec.1.scale (-1)

theorem corrector_deriv (P : Projections W U) (l : Harmonic ι) (θ : ℝ) :
    deriv ((corrector n P).g l) θ = avg (factor n l) - factor n l θ := by
  exact ((factor_trig n l).primitive_spec.2.2 θ).neg.deriv.trans (neg_sub _ _)

variable [Fintype ι]

def oscPressure (P : Projections W U) (t θ : ℝ) (x : Point d) :=
  ∑ l, (avg (factor n l) - factor n l θ) • (P l).q t x

def oscillation {J : Type} [Fintype J] (c : FourierSum d J) (t θ : ℝ) (x : Point d) :=
  ∑ l, deriv (c.g l) θ • c.F l t x

theorem projection_identity (P : Projections W U) (t θ : ℝ) (x : Point d) :
    oscillation (corrector n P) t θ x + gradient (oscPressure n P t θ) x =
      ∑ l, (avg (factor n l) - factor n l θ) • coefficient W U l t x := by
  let r := fun l => avg (factor n l) - factor n l θ
  have hd (l : Harmonic ι) : DifferentiableAt ℝ ((P l).q t) x := by
    have hh : ContDiff ℝ ∞ ((P l).q t) :=
      (P l).pressure.comp (f := fun y => (t,y)) (contDiff_const.prodMk contDiff_id)
    exact hh.differentiable (by simp) _
  have hg : gradient (oscPressure n P t θ) x =
      ∑ l, r l • gradient ((P l).q t) x := by
    unfold gradient oscPressure
    erw [fderiv_fun_sum (A := fun l => r l • (P l).q t)
      (fun l _ => (hd l).const_smul _),map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [fderiv_const_smul (hd l),map_smul]
  rw [hg,oscillation,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [corrector_deriv,(P l).split,smul_add]
  rfl

theorem pressure_smooth (P : Projections W U) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : SpaceTime d => oscPressure n P z.1 (f z.1) z.2) := by
  unfold oscPressure
  exact ContDiff.sum fun l _ =>
    (contDiff_const.sub ((factor_trig n l).smooth.comp (hf.comp contDiff_fst))).smul (P l).pressure

end
end NavierStokes.Stress.Osc
