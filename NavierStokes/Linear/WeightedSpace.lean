module

public import NavierStokes.Linear.WeightedJets
public import NavierStokes.Linear.WeightedLoad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform pointwise control of the spatial jets

The velocity and pressure lifts are bounded maps on the finite Sobolev
scale. We use the velocity lift twice, starting with the unprojected
force and then applying it to the order-one force. The order-two force
suffices for the order-three pressure.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Weighted

open Domain Strong Jets

variable {d : ℕ} {D : Domain d} {B : Background d} {l t : ℝ}
    {x : D.VGraph} {w : ℝ → D.VGraph} {e : D.Path}

private theorem step {k : ℕ} (hk : k ≤ 2) {c b C r : ℝ} (hC : 0 ≤ C)
    (hs : ∀ (v : D.VGraph) (U : D.vectorSobolev (k+1)),
      D.vectorSobolevEmbed (k+1) U = D.massInclusion v →
      ∃ Y : D.vectorSobolev k, D.vectorSobolevEmbed k Y = B.sym D t v ∧
        ‖Y‖ ≤ C*‖U‖)
    {U : D.vectorSobolev (k+1)} {R : D.vectorSobolev 2} {F : D.vectorSobolev k}
    (hu : D.vectorSobolevEmbed (k+1) U = D.massInclusion (w t))
    (hr : D.vectorSobolevEmbed 2 R = deriv (D.massInclusion ∘ w) t)
    (hf : D.vectorSobolevEmbed k F = B.force D w t)
    (hU : ‖U‖ ≤ c*r) (hR : ‖R‖ ≤ b*r) :
    ‖F‖ ≤ (C*c + ‖D.vectorSobolevLower hk‖*b)*r := by
  obtain ⟨Y,hY,hb⟩ := hs (w t) U hu
  have he : F = Y - D.vectorSobolevLower hk R := by
    apply D.vectorSobolevEmbed_injective k
    rw [hf,map_sub,hY,D.vectorSobolevLower_apply,hr,Background.force_eq]
  rw [he]
  exact sub_le (hb.trans ((mul_le_mul_of_nonneg_left hU hC).trans_eq
    (mul_assoc _ _ _).symm)) (map_le _ hR)

private theorem four_sq {x y z u A B C D r : ℝ}
    (hx : x ∈ Icc 0 (A * Real.sqrt r)) (hy : y ∈ Icc 0 (B * Real.sqrt r))
    (hz : z ∈ Icc 0 (C * Real.sqrt r)) (hu : u ∈ Icc 0 (D * Real.sqrt r)) (hr : 0 ≤ r) :
    x^2+y^2+z^2+u^2 ∈ Icc 0 ((1+(A^2+B^2+C^2+D^2))*r) := by
  refine ⟨by positivity,?_⟩
  have hsq {v a : ℝ} (h : v ∈ Icc 0 (a * Real.sqrt r)) : v^2 ≤ a^2*r := by
    refine (pow_le_pow_left₀ h.1 h.2 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hr]
  linarith only [hsq hx,hsq hy,hsq hz,hsq hu,hr]

variable [NeZero d]

set_option maxHeartbeats 350000 in
theorem spatial (D : Domain d) (B : Background d) (hd : d = 2 ∨ d = 3) (p q : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a l, p ≤ a → a+l ≤ q → ∀ x w e,
      Linear.Solution (V := D.VGraph) (H := D.Velocity)
        D.massInclusion ((B.onSlab a l).backward D) 0 l x 0 w e →
      ∃ J : Jets D, J.Represents (B.onSlab a l) w l ∧ ∀ t ∈ Ioo 0 l,
        J.energy t ∈ Icc 0 (C*sumEnergy D.massInclusion w t) := by
  obtain ⟨M,_,hM⟩ := B.slab_bounds D p q
  obtain ⟨C,hC,h₁⟩ := B.sym_bound D hd p q 0
  obtain ⟨K,hK,h₂⟩ := B.sym_bound D hd p q 1
  let A := loadCost D.massInclusion M
  let H := ‖liftU D‖ * A
  let P := ‖liftP D‖ * A
  let U := ‖D.stokesVelocityLift 1‖ *
    (C*H + ‖D.vectorSobolevLower (by decide : 1 ≤ 2)‖*H)
  let R := ‖D.stokesPressureLift 2‖ *
    (K*U + ‖D.vectorSobolevLower (by decide : 2 ≤ 2)‖*H)
  refine ⟨1+(U^2+R^2+H^2+P^2),le_add_of_nonneg_right (by positivity),?_⟩
  intro a l ha hb x w e hw
  let G := B.onSlab a l
  let f := G.force D w
  have hf := (Background.orders hd hw).2
  obtain ⟨F₁,hf₁,he₁⟩ := hf 1
  obtain ⟨F₂,hf₂,he₂⟩ := hf 2
  have hj := ofForces_spec hd hw hf₁.continuousOn hf₂.continuousOn he₁ he₂
  refine ⟨ofForces f F₁ F₂,hj,?_⟩
  intro t ht
  let r := sumEnergy D.massInclusion w t
  have hg := G.backward_smooth D
  have hsm := hw.time_smooth D.massInclusion_compact D.massInclusion_injective hg
  have hload : ‖f t‖ ≤ A * Real.sqrt r ∧ ‖deriv f t‖ ≤ A * Real.sqrt r :=
    load_bound (V := D.VGraph) (H := D.Velocity) D.massInclusion hg hsm ht (hM a l ha hb t ht)
  have hu : ‖liftU D (f t)‖ ≤ H * Real.sqrt r := map_le (liftU D) hload.1
  have hut : ‖liftU D (deriv f t)‖ ≤ H * Real.sqrt r := map_le (liftU D) hload.2
  have hpt : ‖liftP D (deriv f t)‖ ≤ P * Real.sqrt r := map_le (liftP D) hload.2
  have hU : D.vectorSobolevEmbed 2 (liftU D (f t)) = D.massInclusion (w t) := by
    rw [liftU_embed,show (D.stokesSolve (f t)).1 = _ from Background.force_velocity hw ht]
    rfl
  have hT : D.vectorSobolevEmbed 2 (liftU D (deriv f t)) = deriv (D.massInclusion ∘ w) t :=
    (liftU_embed _).trans (Background.force_velocity_rate hw ht)
  have hs := Background.slab_time ha hb ht
  have hs₀ : G.sym D t = B.sym D (reflect 0 l t + a) := rfl
  have hs₁ : ∀ (v : D.VGraph) (U : D.vectorSobolev 2),
      D.vectorSobolevEmbed 2 U = D.massInclusion v →
        ∃ Y : D.vectorSobolev 1, D.vectorSobolevEmbed 1 Y = G.sym D t v ∧
          ‖Y‖ ≤ C*‖U‖ := by
    rw [hs₀]
    exact h₁ _ hs
  have hs₂ : ∀ (v : D.VGraph) (U : D.vectorSobolev 3),
      D.vectorSobolevEmbed 3 U = D.massInclusion v →
        ∃ Y : D.vectorSobolev 2, D.vectorSobolevEmbed 2 Y = G.sym D t v ∧
          ‖Y‖ ≤ K*‖U‖ := by
    rw [hs₀]
    exact h₂ _ hs
  have hv₁ := step (D := D) (w := w) (t := t) (B := G) (k := 1)
    (U := liftU D (f t)) (R := liftU D (deriv f t)) (F := F₁ t)
    (c := H) (b := H) (r := Real.sqrt r) (by decide) hC hs₁ hU hT (he₁ t ht) hu hut
  have hv : ‖D.stokesVelocityLift 1 (F₁ t)‖ ≤ U * Real.sqrt r :=
    map_le (D.stokesVelocityLift 1) hv₁
  have hv₂ := step (D := D) (w := w) (t := t) (B := G) (k := 2)
    (U := D.stokesVelocityLift 1 (F₁ t)) (R := liftU D (deriv f t)) (F := F₂ t)
    (c := U) (b := H) (r := Real.sqrt r) (by decide) hK hs₂ (hj.u_eq t ht) hT (he₂ t ht) hv hut
  have hπ : ‖D.stokesPressureLift 2 (F₂ t)‖ ≤ R * Real.sqrt r :=
    map_le (D.stokesPressureLift 2) hv₂
  have hsq := four_sq (A := U) (B := R) (C := H) (D := P) (r := r)
    (x := ‖D.stokesVelocityLift 1 (F₁ t)‖) (y := ‖D.stokesPressureLift 2 (F₂ t)‖)
    (z := ‖liftU D (deriv f t)‖) (u := ‖liftP D (deriv f t)‖)
    ⟨norm_nonneg _,hv⟩ ⟨norm_nonneg _,hπ⟩ ⟨norm_nonneg _,hut⟩
    ⟨norm_nonneg _,hpt⟩ (sum_nonneg D.massInclusion w t)
  simp only [Jets.energy,ofForces,Function.comp_apply]
  exact hsq

end NavierStokes.Linear.Weighted
