module

public import NavierStokes.BoundaryDirection.InnerSlopePacket
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ c H L : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d} {F G : SpaceTime d → Point d} {f : Profile}
    {I : Set ℝ} {s : T.Sample I} {V W : Point d} {p : ℝ × ℝ}


namespace Blocks

theorem order_sum (a : ι → Tone) (X : Blocks T k M B U v) (hk : 3 ≤ k) (hb : B ≤ 1)
    (s : T.Sample I)
    (hp : 0 ≤ p.1) (hl : ∀ i, InnerSlope.Line T (a i) p)
    (hs : ∀ i j, InnerSlope.Pair T ((a i).second (a j)) p)
    (ht : ∀ i j l, InnerSlope.Pair T ((a i).third (a j) (a l)) p) :
    let n : ℝ := Fintype.card ι
    let P := 17*n
    let Q := 3*n^2+3*n^3
    let A := major p s.z * M
    InnerSlope s (X.innerLayer a s.δ) (slope v a s)
      ((P+2*Q)*A*B*(Real.sqrt s.δ)⁻¹) ∧
    ∃ V, InnerSlope s (X.nonlinear a s.δ) V (Q*A*B^2) := by
  intro n P Q A
  have hB := X.nonneg
  have hM := zero_le_one.trans X.positive
  have hn : 0 ≤ n := by unfold n; positivity
  have hu := mul_nonneg hM hB
  have hw := mul_nonneg hM (sq_nonneg B)
  have h₀ : M*B^3 ≤ M*B^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hB hb (by decide)) hM
  have h₁ := InnerSlope.sum (fun i => hl i hk hu (X.line i) s)
  rw [← Finset.smul_sum] at h₁
  have h₂ := InnerSlope.sum fun i => InnerSlope.sum fun j =>
    hs i j hk hw le_rfl (X.quadratic i j) s
  have h₃ := InnerSlope.sum fun i => InnerSlope.sum fun j => InnerSlope.sum fun l =>
    ht i j l hk hw h₀ (X.cubic i j l) s
  have hv := (h₃.scale (Real.sqrt_nonneg s.δ)).mono
    (mul_le_of_le_one_left ((norm_nonneg _).trans h₃.slope) (Real.sqrt_le_one.mpr s.small))
  have hr := (h₃.attenuate (Real.sqrt_nonneg s.δ) le_rfl)
  have hr' := h₂.add hr
  rw [add_zero] at hr'
  refine ⟨?_,⟨_,(h₂.add hv).mono (le_of_eq ?_)⟩⟩
  · rw [inner_eq]
    apply (h₁.add hr').mono
    let W := major p s.z * (M * B^2)
    have hq : 0 ≤ n * (n * (3*W)) := (norm_nonneg _).trans h₂.slope
    have hi := (one_le_inv₀ (Real.sqrt_pos.mpr s.pos)).mpr (Real.sqrt_le_one.mpr s.small)
    have hPos := le_mul_of_one_le_right hq hi
    have hpp : 0 ≤ major p s.z * (M*B) := mul_nonneg (mul_nonneg hp (Real.exp_pos _).le) hu
    have hB' := mul_le_of_le_one_right hpp hb
    change n * (17 * (major p s.z * (M*B)) * (Real.sqrt s.δ)⁻¹) +
      (n * (n * (3 * W)) + 2 * (n * (n * (n * (3 * W)))) * (Real.sqrt s.δ)⁻¹) ≤ _
    apply le_trans (add_le_add le_rfl (add_le_add hPos le_rfl))
    have hcmp := mul_le_mul_of_nonneg_right hB'
      (show 0 ≤ (6*n^2 + 6*n^3)*(Real.sqrt s.δ)⁻¹ by positivity)
    have hextra := mul_nonneg hq (zero_le_one.trans hi)
    unfold P Q A
    unfold W at *
    linarith only [hcmp,hextra]
  unfold Q A n
  ring

end Blocks

end NavierStokes.BoundaryDirection
