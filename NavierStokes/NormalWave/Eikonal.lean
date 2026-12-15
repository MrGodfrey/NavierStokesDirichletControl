module

public import NavierStokes.NormalWave.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Eikonal correction preserving the first boundary jet

A noncharacteristic phase can be made isotropic to arbitrarily high
normal order. Factoring powers of the depth in a neighbourhood avoids
Taylor expansions in surface coordinates.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

abbrev Smooth (S : Set (Point d)) (f : Scalar d) :=
  ∀ᶠ x in 𝓝ˢ S, ContDiffAt ℝ ∞ f x

variable {S : Set (Point d)} {r p f g v c : Scalar d}

theorem nonzero_near (hf : Smooth S f) (h : ∀ x ∈ S, f x ≠ 0) :
    ∀ᶠ x in 𝓝ˢ S, f x ≠ 0 :=
  eventually_nhdsSet_iff_forall.mpr fun x hx =>
    (hf.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds.continuousAt.eventually_ne (h x hx)

def cancel (p r v : Scalar d) (k : ℕ) (x : Point d) :=
  -(v x) * (2 * (k+1 : ℂ) * pair p r x)⁻¹

theorem cancel_eq {x : Point d} (h : pair p r x ≠ 0) (k : ℕ) :
    v x + 2 * (k+1 : ℂ) * cancel p r v k x * pair p r x = 0 := by
  have hk : (k+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  unfold cancel
  field_simp
  ring

theorem cancel_smooth (hp : Smooth S p) (hr : Smooth S r) (hv : Smooth S v)
    (h : ∀ᶠ x in 𝓝ˢ S, pair p r x ≠ 0) (k : ℕ) : Smooth S (cancel p r v k) := by
  have hk : (k+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  filter_upwards [hp,hr,hv,h] with x h₁ h₂ h₃ hx
  exact h₃.neg.mul ((contDiffAt_const.mul (pair_smooth h₁ h₂)).inv
    (mul_ne_zero (mul_ne_zero (by norm_num) hk) hx))

theorem corrected_square {x : Point d} (hp : ContDiffAt ℝ ∞ p x)
    (hr : ContDiffAt ℝ ∞ r x) (hu : ContDiffAt ℝ ∞ g x)
    {k : ℕ} (hv : pair p p x = r x ^ (k+1) * v x)
    (hc : v x + 2 * (↑(k+1 : ℕ)+1 : ℂ) * g x * pair p r x = 0) :
    let m := (↑(k+1 : ℕ)+1 : ℂ)
    let q : Scalar d := fun z => p z + r z ^ (k+1+1) * g z
    pair q q x = r x ^ (k+1+1) * (2 * pair p g x + r x ^ k *
      ((m*g x)^2 * pair r r x + 2*m*g x * r x * pair r g x + r x ^ 2 * pair g g x)) := by
  dsimp only
  rw [square_add hp ((hr.pow _).mul hu),pair_power hr hu,square_power hr hu,hv]
  rw [eq_neg_of_add_eq_zero_left hc]
  ring

def phase (f r c : Scalar d) (x : Point d) := f x + r x * c x

theorem phase_smooth (hf : Smooth S f) (hr : Smooth S r) (hc : Smooth S c) :
    Smooth S (phase f r c) := by
  filter_upwards [hf,hr,hc] with x h₁ h₂ h₃
  exact h₁.add (h₂.mul h₃)

theorem phase_transverse (hf : Smooth S f) (hr : Smooth S r) (hc : Smooth S c)
    (hz : ∀ x ∈ S, r x = 0)
    (ht : ∀ x ∈ S, pair f r x + c x * pair r r x ≠ 0) :
    ∀ᶠ x in 𝓝ˢ S, pair (phase f r c) r x ≠ 0 := by
  refine nonzero_near ?_ ?_
  · filter_upwards [phase_smooth hf hr hc,hr] with x h₁ h₂
    exact pair_smooth h₁ h₂
  intro x hx
  have h₁ := (hf.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have h₂ := (hr.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have h₃ := (hc.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  unfold phase
  rw [pair_symm _ r,pair_add h₁ (h₂.mul h₃),pair_mul h₂ h₃,hz x hx,zero_mul,zero_add,pair_symm r f]
  exact ht x hx

theorem eikonal (hf : Smooth S f) (hr : Smooth S r) (hc : Smooth S c)
    (hz : ∀ x ∈ S, r x = 0)
    (ht : ∀ x ∈ S, pair f r x + c x * pair r r x ≠ 0)
    (hs : ∀ᶠ x in 𝓝ˢ S, pair f f x + 2 * c x * pair f r x + c x ^ 2 * pair r r x = 0)
    (n : ℕ) :
    ∃ a v : Scalar d, Smooth S a ∧ EqOn a c S ∧ Smooth S v ∧
      ∀ᶠ x in 𝓝ˢ S, pair (phase f r a) (phase f r a) x = r x ^ (n+1) * v x := by
  induction n with
  | zero =>
    refine ⟨c,fun x => 2 * pair f c x + 2 * c x * pair r c x + r x * pair c c x,
      hc,fun _ _ => rfl,?_,?_⟩
    · filter_upwards [hf,hr,hc] with x h₁ h₂ h₃
      exact ((contDiffAt_const.mul (pair_smooth h₁ h₃)).add
        ((contDiffAt_const.mul h₃).mul (pair_smooth h₂ h₃))).add (h₂.mul (pair_smooth h₃ h₃))
    filter_upwards [hf,hr,hc,hs] with x h₁ h₂ h₃ he
    unfold phase
    rw [square_add h₁ (h₂.mul h₃),pair_mul h₂ h₃,pair_mul h₂ h₃,pair_symm (fun x => r x * c x) c,
      pair_symm (fun x => r x * c x) r,pair_mul h₂ h₃,pair_mul h₂ h₃,pair_symm c r]
    rw [eq_neg_of_add_eq_zero_left (show pair f f x +
       (2 * c x * pair f r x + c x ^ 2 * pair r r x) = 0 by rwa [← add_assoc])]
    ring
  | succ n ih =>
    obtain ⟨a,v,ha,he,hv,hv'⟩ := ih
    let p := phase f r a
    have hp : Smooth S p := phase_smooth hf hr ha
    have ht' : ∀ᶠ x in 𝓝ˢ S, pair p r x ≠ 0 :=
      phase_transverse hf hr ha hz (fun x hx => by rw [he hx]; exact ht x hx)
    let m := (↑(n+1 : ℕ)+1 : ℂ)
    let g := cancel p r v (n+1)
    have hg : Smooth S g := cancel_smooth hp hr hv ht' _
    refine ⟨fun x => a x + r x^(n+1) * g x, fun x => 2 * pair p g x + r x ^ n *
      ((m*g x)^2 * pair r r x + 2*m*g x * r x * pair r g x + r x ^ 2 * pair g g x),
      ?_,?_,?_,?_⟩
    · filter_upwards [ha,hr,hg] with x h₁ h₂ h₃
      exact h₁.add ((h₂.pow _).mul h₃)
    · intro x hx
      simp [he hx,hz x hx]
    · filter_upwards [hp,hr,hg] with x h₁ h₂ h₃
      exact (contDiffAt_const.mul (pair_smooth h₁ h₃)).add ((h₂.pow _).mul
        (((((contDiffAt_const.mul h₃).pow _).mul (pair_smooth h₂ h₂)).add
          (((contDiffAt_const.mul h₃).mul h₂).mul (pair_smooth h₂ h₃))).add
          ((h₂.pow _).mul (pair_smooth h₃ h₃))))
    have heq : phase f r (fun x => a x + r x^(n+1) * g x) =
        fun x => p x + r x^(n+1+1) * g x := by
      funext x
      unfold p phase
      ring
    rw [heq]
    filter_upwards [hp,hr,hg,hv',ht'] with x h₁ h₂ h₃ h₄ h₅
    exact corrected_square h₁ h₂ h₃ h₄ (cancel_eq h₅ _)

end NavierStokes.NormalWave
