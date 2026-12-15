module

public import NavierStokes.BoundaryDirection.MixedRefine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scalar constants for the correction in a layer of thickness δ. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}

open Real

theorem correction_constants {P I J X Y K L : ℝ} (hp : 1 ≤ P) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hk : 1 ≤ K) (hl : 0 ≤ L) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ {B δ : ℝ}, 0 ≤ B → δ ∈ Ioc 0 1 →
      B ≤ ε*(δ^2*√δ) →
      let T := P*B/(δ^2*√δ)
      let r := K*(2*(P*B))
      let y := X*(Y*r+P*B/√δ)
      let j := L*(P*B*δ+y*r)
      I*T*K + 2*J*K^2*(2*(P*B)) ≤ 1/2 ∧ r ≤ C*B ∧ j ≤ C*B*δ ∧
        P*B^2*√δ+y*j ≤ C*B^2*√δ ∧ T + C*B ≤ 1 := by
  let U := K*(2*P)
  let V := X*(Y*U+P)
  let W := L*(P+V*U)
  let C := 1+U+W+(P+V*W)
  let A := I*P*K+2*J*K^2*(2*P)
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have hc : 1 ≤ C := by unfold C;linarith [show 0 ≤ V*W by positivity]
  have hA : 0 ≤ A := by unfold A;positivity
  let ε := (P+C+2*A)⁻¹
  have hε : 0 < ε := by unfold ε;positivity
  have h1 : (P+C)*ε+2*(A*ε) = 1 := by
    rw [show (P+C)*ε+2*(A*ε) = (P+C+2*A)*ε by ring]
    exact mul_inv_cancel₀ (by positivity)
  refine ⟨C,ε,hc,hε,?_⟩
  intro B δ hb hd hs T r y j
  have hd0 := hd.1
  have he : ε ≤ 1 := (inv_le_one_of_one_le₀ (by linarith : 1 ≤ P+C+2*A))
  have hs0 := sqrt_pos_of_pos hd0
  have hs1 := sqrt_le_one.mpr hd.2
  have hδ : δ^2*√δ ≤ 1 := (mul_le_of_le_one_right (sq_nonneg δ) hs1).trans (pow_le_one₀ hd0.le hd.2)
  have hb' := hs.trans (mul_le_of_le_one_right hε.le hδ)
  have hb'' : B ≤ δ*√δ := hs.trans ((mul_le_of_le_one_left (by positivity) he).trans
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one hd0.le hd.2 (by decide)) hs0.le))
  have ht : T ≤ P*ε := by
    rw [show T = P*(B/(δ^2*√δ)) by unfold T;ring]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hs) (by positivity)
  have hr : r = U*B := by unfold r U;ring
  have hy' : y ≤ V*B/√δ := by
    unfold y V
    rw [hr,show X*(Y*U+P)*B/√δ = X*(Y*(U*B)/√δ+P*B/√δ) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (le_div_self (by positivity) hs0 hs1) _)
      (by positivity)
  have hj' : j ≤ W*B*δ := by
    have h0 : y*r ≤ V*U*B*δ := by
      rw [hr]
      refine (mul_le_mul_of_nonneg_right hy' (by positivity : 0 ≤ U*B)).trans ?_
      rw [show V*B/√δ*(U*B) = V*U*B*(B/√δ) by ring]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hs0).mpr hb'') (by positivity)
    unfold W j
    exact (mul_le_mul_of_nonneg_left (add_le_add_right h0 (P*B*δ)) hl).trans_eq (by ring)
  have hyj : y*j ≤ V*W*B^2*√δ := by
    have hnn : 0 ≤ j := by unfold j y;rw [hr];positivity
    refine (mul_le_mul hy' hj' hnn (by positivity)).trans_eq ?_
    field_simp
    ring_nf
    rw [sq_sqrt hd0.le]
  have hc' : 0 ≤ V*W := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · have he' : A*ε ≤ 1/2 := by linarith only [h1,show 0 ≤ (P+C)*ε by positivity]
    refine le_trans ?_ he'
    unfold A
    refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hi) (by positivity : 0 ≤ K))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ P)) (by norm_num : (0:ℝ) ≤ 2))
        (by positivity : 0 ≤ 2*J*K^2))) ?_
    exact le_of_eq (by ring)
  · rw [hr]
    exact mul_le_mul_of_nonneg_right (by unfold C;linarith) hb
  · exact hj'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C;linarith) hb) hd0.le)
  · refine (add_le_add_right hyj (P*B^2*√δ)).trans ?_
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C;linarith) (sq_nonneg _)) hs0.le
  exact (add_le_add ht (mul_le_mul_of_nonneg_left hb' (by positivity))).trans
    (by linarith only [h1,show 0 ≤ A*ε by positivity])

end NavierStokes.Linear.Boundary
