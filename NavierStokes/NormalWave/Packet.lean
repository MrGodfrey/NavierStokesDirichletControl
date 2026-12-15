module

public import NavierStokes.NormalWave.Modulate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An explicit local potential and a small extended residual

The potential is normalized by one inverse power of the frequency.
At order m the extended residual has a further m inverse powers.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Complex

variable {D : Domain d} {T : D.TubeWidth} {S : Set (Point d)} {e : Point d} {m : ℕ}

structure Packet (T : D.TubeWidth) (e : Point d) (S : Set (Point d)) (m : ℕ) where
  P : Phase T e S m
  E : Expansion S P.val (depth T) m

theorem packet_exists (hw : S ⊆ frontier D.carrier) (h : S ⊆ patch T e) (he : ‖e‖ = 1)
    (m : ℕ) : Nonempty (Packet T e S m) := by
  obtain ⟨P⟩ := phase_exists hw h he m
  obtain ⟨E⟩ := expansion_exists P m
  exact ⟨⟨P,E⟩⟩

namespace Packet

variable (W : Packet T e S m)

def principal : Family d := expansion W.E.coeff m

def potential : Family d := lower 1 (modulate W.P.val 0 W.principal)

def defect : Family d := fun K u x =>
  W.P.factor (m+1) x * (W.P.defect x * W.principal K u x)

def source : Family d := fun K u x =>
  W.P.factor m x * expansion W.E.error m K u x

def terminal : Family d := fun K u x => (K:ℂ)⁻¹ * lap (W.E.coeff m u) x

def remainder : Family d := lower m fun K u x =>
  modulate W.P.val (m+1) W.defect K u x + modulate W.P.val m W.source K u x +
    modulate W.P.val 0 W.terminal K u x

theorem principal_uniform (hc : IsCompact S) : Uniform S W.principal :=
  expansion_uniform hc W.E.coeff_local _

theorem potential_controlled (hc : IsCompact S) (k : ℕ) :
    Controlled S W.potential k (fun K => K⁻¹ * K^k) := by
  have h := ((W.principal_uniform hc).modulated hc W.P.smooth 0 k).lowered 1
  simp only [pow_one] at h
  exact h

theorem defect_uniform (hc : IsCompact S) : Uniform S W.defect :=
  ((W.principal_uniform hc).fixed hc W.P.error).fixed hc (W.P.factor_smooth _)

theorem source_uniform (hc : IsCompact S) : Uniform S W.source :=
  (expansion_uniform hc W.E.error_local m).fixed hc (W.P.factor_smooth _)

theorem terminal_uniform (hc : IsCompact S) : Uniform S W.terminal :=
  ((W.E.coeff_local m).laplace.uniform hc).scale (c := fun K => (K:ℂ)⁻¹) inv_bound

theorem remainder_controlled (hc : IsCompact S) (k : ℕ) :
    Controlled S W.remainder k (fun K => K⁻¹^m * K^k) :=
  ((((W.defect_uniform hc).modulated hc W.P.smooth (m+1) k).add
    ((W.source_uniform hc).modulated hc W.P.smooth m k)).add
      ((W.terminal_uniform hc).modulated hc W.P.smooth 0 k)).lowered m

theorem potential_eq {x : Point d} {K : ℝ} (hk : ((K:ℂ)*W.P.val x).re ≤ 1)
    (u : Scalar d) :
    W.potential K u x = (K:ℂ)⁻¹ * W.E.potential K m u x := by
  simp only [potential,lower,pow_one,modulate,carrier,damping_eq 0 hk,pow_zero,one_mul,
    principal,expansion,Expansion.potential,series,wave,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem remainder_eq {x : Point d} {K : ℝ} (hk : ((K:ℂ)*W.P.val x).re ≤ 1)
    (h : (W.P.slopeFn x).re ≠ 0) (hK : (K:ℂ) ≠ 0) (u : Scalar d) :
    W.remainder K u x = (K:ℂ)⁻¹ * (exp (K*W.P.val x) *
      ((K:ℂ)^2 * (depth T x ^ (m+1) * W.P.defect x) * W.principal K u x +
        (K:ℂ) * depth T x^m * expansion W.E.error m K u x +
          (K:ℂ)⁻¹^m * lap (W.E.coeff m u) x)) := by
  dsimp only [remainder,lower,modulate,defect,source,terminal]
  rw [← mul_assoc (carrier _ _ _ _) (W.P.factor (m+1) x),W.P.carrier_eq _ h hk,
    ← mul_assoc (carrier _ _ _ _) (W.P.factor m x),W.P.carrier_eq _ h hk]
  rw [show carrier 0 W.P.val K x = exp (K*W.P.val x) by
    simp [carrier,damping_eq 0 hk]]
  rw [inv_pow, pow_succ (K:ℂ)]
  field_simp

end Packet

end NavierStokes.NormalWave
