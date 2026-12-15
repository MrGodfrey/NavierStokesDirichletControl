module

public import NavierStokes.NormalWave.Correct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A real pair of harmonic potentials from a complex parametrix

The loss in the elliptic estimate is paid in advance by the order of matching at the wall.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain Complex

variable {D : Domain d} {e x : Point d} {K : Set (Point d)} {k n : ℕ}
  {a : SpaceTime d → ℝ} {M B R : ℝ}

structure Pair (D : Domain d) (e : Point d) (a : SpaceTime d → ℝ) (k : ℕ)
    (L : Set (SpaceTime d)) (M R B : ℝ) where
  P : Pulse d
  Q : Fin d → Pulse d
  u : Harmonic D a k L R (B*(M⁻¹)^(k+1)) (reCLM ∘ P)
  v : Harmonic D a k L R (B*(M⁻¹)^(k+1)) (imCLM ∘ P)
  smooth : ContDiff ℝ ∞ P
  correction : ∀ i, Output a k B (Q i)
  wall : ∀ t x, x ∈ frontier D.carrier → ∀ i, part i (slice P t) x =
    exp ((M:ℂ)*plane e x) * ((a (t,x):ℂ) * incident D e i x + (M:ℂ)⁻¹ * Q i (t,x))

theorem Output.project {v : Pulse d} (h : Output a n B v)
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (hk : k ≤ n) (hB : B ≤ R) :
    Bounded k (L ∘ v) R ∧ tsupport (L ∘ v) ⊆ tsupport a ∧
    ∀ t, (∀ x, a (t,x) = 0) → ∀ x, (L ∘ v) (t,x) = 0 := by
  refine ⟨fun z => (((h.bound z).lower hk).map h.smooth.contDiffAt L).mono
    ((mul_le_of_le_one_left (h.bound z).nonneg hL).trans hB),
    closure_minimal ?_ (isClosed_tsupport _), fun t ht x => ?_⟩
  · intro z hz
    exact h.support (subset_tsupport _ (show v z ≠ 0 from
      fun h' => hz (by simp [h'])))
  · simp [h.zero t ht x]

theorem scale_collapse (hM : 1 ≤ M) (n k : ℕ) :
    M⁻¹^(n+(k+1))*M^n = M⁻¹^(k+1) := by
  have : 0 < M := zero_lt_one.trans_le hM
  rw [pow_add,inv_pow M n]
  field_simp

theorem pair_exists [NeZero d] (T : D.TubeWidth)
    (hx : x ∈ frontier D.carrier) (hi : x ∈ interior K) (hc : IsCompact K)
    (hs : K ⊆ patch T e) (he : ‖e‖ = 1) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), k ≤ n ∧ 1 ≤ C ∧ ∀ (J : Set ℝ), IsCompact J →
    ∀ (a : SpaceTime d → ℝ), ContDiff ℝ ∞ a → tsupport a ⊆ J ×ˢ K →
    ∀ B : ℝ, 1 ≤ B → Bounded n a B → ∀ M : ℝ, 1 ≤ M →
      Nonempty (Pair D e a k (J ×ˢ K) M (C*B*M^n) (C*B)) := by
  obtain ⟨H⟩ := port_exists T isOpen_interior hx hi
  obtain ⟨n,C,hk,hC,hsolve⟩ := H.correct hc interior_subset k
  obtain ⟨m,A,hA,hget⟩ := approximation (hc.inter_right isClosed_frontier)
    inter_subset_right (inter_subset_left.trans hs) he (n+(k+1)) n
  let N := max m n
  let L := max A 1
  have hL : 1 ≤ L := le_max_right _ _
  have hAL : A ≤ L := le_max_left _ _
  have hN : n ≤ N := le_max_right _ _
  refine ⟨N,C*L,(Nat.le_succ k).trans (hk.trans hN),one_le_mul_of_one_le_of_one_le hC hL,?_⟩
  intro J hJ a ha hsup B hB hb M hM
  have hB₀ := zero_le_one.trans hB
  have hM₀ := zero_le_one.trans hM
  obtain ⟨Y⟩ := hget M hM a ha (fun _ _ hz hy => ⟨(hsup hz).2,hy⟩)
    B hB₀ (fun z => (hb z).lower (le_max_left _ _))
  have hsmall : M⁻¹^(k+1) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hM)
  have hlarge : 1 ≤ M^N := one_le_pow₀ hM
  have hpair (f : ℂ →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) :
      Nonempty (Harmonic D a k (J ×ˢ K) (C*L*B*M^N) (C*L*B*(M⁻¹)^(k+1)) (f ∘ Y.P)) := by
    have h₁ : A*B*(M⁻¹*M^n) ≤ L*B*M^N :=
      mul_le_mul (mul_le_mul_of_nonneg_right hAL hB₀)
        ((mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hM)).trans
          (pow_le_pow_right₀ hM hN)) (by positivity) (by positivity)
    have h₂ : A*B*(M⁻¹^(n+(k+1))*M^n) ≤ L*B*M⁻¹^(k+1) := by
      rw [scale_collapse hM]
      gcongr
    obtain ⟨hP,hPs,hPz⟩ := Y.potential.project f hf hk h₁
    obtain ⟨hR,hRs,hRz⟩ := Y.residual.project f hf le_rfl h₂
    rw [mul_assoc C L B,mul_assoc C (L*B),mul_assoc C (L*B)]
    refine hsolve hJ (f.contDiff.comp Y.potential.smooth) (f.contDiff.comp Y.residual.smooth)
      (hPs.trans hsup) (hRs.trans hsup) hPz hRz ?_ (by positivity)
      (mul_le_mul_of_nonneg_left (hsmall.trans hlarge) (by positivity)) hR hP
    intro t y hy
    exact (lap_map (section_smooth Y.potential.smooth t) y f).trans
      (congrArg f (Y.laplace t y hy))
  obtain ⟨u⟩ := hpair reCLM (reCLM.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]; exact abs_re_le_norm z)
  obtain ⟨v⟩ := hpair imCLM (imCLM.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]; exact abs_im_le_norm z)
  refine ⟨Y.P,Y.Q,u,v,Y.potential.smooth,fun i => ?_,Y.wall⟩
  have h := Y.correction i
  exact ⟨h.smooth,h.support,fun z => ((h.bound z).lower ((Nat.le_succ k).trans hk)).mono
    (mul_le_mul_of_nonneg_right (hAL.trans (le_mul_of_one_le_left (by positivity) hC)) hB₀),
    h.zero⟩

end NavierStokes.NormalWave
