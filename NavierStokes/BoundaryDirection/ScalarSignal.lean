module

public import NavierStokes.BoundaryDirection.NormalTrace
public import NavierStokes.Layers.SmallBasis
public import NavierStokes.NormalWave.Flux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed derivatives of the oscillatory boundary control

The fast argument is t divided by δ². Each time derivative therefore costs at most δ⁻².
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear NormalWave Layers

variable {D : Domain d} {T : D.TubeWidth} {a b t h σ δ B ε : ℝ}
  {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {W : Window a b} {n m : ℕ} {G : SpaceTime d → Point d}

theorem signal_jets {u : Osc} (hu : Trig u) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, JetBound m u θ C := by
  induction m generalizing u with
  | zero =>
    obtain ⟨A,hA,h⟩ := hu.bounded
    exact ⟨A,hA,fun t => JetBound.zero (h t)⟩
  | succ m ih =>
    obtain ⟨A,hA,h⟩ := hu.bounded
    obtain ⟨C,hC,hc⟩ := ih hu.derivative
    exact ⟨A+C,add_nonneg hA hC,fun t => JetBound.succ
      ((h t).trans (le_add_of_nonneg_right hC)) ((hc t).mono (le_add_of_nonneg_left hA))⟩

theorem fast_jets {u : Osc} (hu : Trig u) (d m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, δ ∈ Ioc (0:ℝ) 1 →
      ∀ p : SpaceTime d, JetBound m (fun q : SpaceTime d => u (q.1/δ^2)) p (C * δ⁻¹^(2*m)) := by
  obtain ⟨C,hC,hc⟩ := signal_jets hu m
  refine ⟨C,hC,?_⟩
  intro δ hδ p j hj
  have hp := hδ.1
  have hi := (one_le_inv₀ hp).mpr hδ.2
  let A := (δ⁻¹)^2 • ContinuousLinearMap.fst ℝ ℝ (Point d)
  have ha : ‖A‖ ≤ δ⁻¹^2 := A.opNorm_le_bound (by positivity) fun y => by
    change ‖δ⁻¹^2 • y.1‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_fst_le _) (by positivity)
  have he : (fun q : SpaceTime d => u (q.1/δ^2)) = u ∘ A := by
    funext q
    change u _ = u (δ⁻¹^2 * q.1)
    rw [div_eq_mul_inv,inv_pow,mul_comm]
  rw [he,A.iteratedFDeriv_comp_right hu.smooth _ (by simp : (j : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul (hc (A p) j hj) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) ha _).trans (pow_le_pow_right₀ (one_le_pow₀ hi) hj)

theorem beta_jets (D : Domain d) (z : Point d) [Fintype (Index D z)] (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : D.TubeWidth} {Γ : Set (Point d)} {S : Patch T z Γ}
      {a b : ℝ} {W : Window a b} {G : SpaceTime d → Point d} {n : ℕ} {B ε δ : ℝ},
      0 ≤ B → δ ∈ Ioc (0:ℝ) 1 → ∀ H : Family S W G n B ε, m ≤ n →
      ∀ p, JetBound m (H.beta δ) p (C*B*δ⁻¹^(2*m)) := by
  choose L hL hl using fun i : Band D z => fast_jets (bandTone i).trig d m
  let U := ∑ i, L i
  have hU : 0 ≤ U := Finset.sum_nonneg (fun i _ => hL i)
  refine ⟨(Finset.univ : Finset (Band D z)).card * (2^m*U),by positivity,?_⟩
  intro T Γ S a b W G n B ε δ hB hδ H hm p
  let f := fun i : Band D z => fun q : SpaceTime d =>
    (bandTone i).signal (q.1/δ^2) * (H.driver i).F q
  have hs (i : Band D z) : ContDiff ℝ ∞ (fun q : SpaceTime d =>
      (bandTone i).signal (q.1/δ^2)) :=
    (bandTone i).trig.smooth.comp (contDiff_fst.div_const _)
  have h (i : Band D z) : JetBound m (f i) p (2^m * (U * δ⁻¹^(2*m)) * B) := by
    have hi : L i ≤ U := Finset.single_le_sum (f := L) (fun i _ => hL i) (Finset.mem_univ _)
    have hp := hδ.1
    exact jet_real_mul (hs i) (H.driver i).regular
      ((hl i hδ p).mono (mul_le_mul_of_nonneg_right hi (by positivity)))
      (((H.bound i).1 p).lower hm)
  exact (jet_sum Finset.univ (f:=f) (fun i => (hs i).mul (H.driver i).regular) h).mono
    (le_of_eq (by ring))

end NavierStokes.BoundaryDirection
