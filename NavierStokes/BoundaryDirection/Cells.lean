module

public import NavierStokes.BoundaryDirection.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The three normal boundary cells on scalar Fourier generators

Every factor depending on the wall point or slow time can be left
outside these cells. In particular the selectors do not depend on the
amplitude, the spatial frequency, or the active time window. -/

@[expose] public section

open Set Filter Complex
open scoped Real ContDiff Topology ComplexConjugate
noncomputable section

namespace NavierStokes.BoundaryDirection

open Layers

structure Tone where
  n : ℕ
  odd : Odd n
  u : ℂ

namespace Tone

variable (a b c : Tone)

theorem pos : 0 < a.n := Nat.pos_of_ne_zero fun h => by simpa [h] using a.odd

def signal : Osc := wave a.n a.u
def first : Profile := peel a.n a.u
def mean := drift a.n b.n a.u b.u

theorem trig : Trig a.signal := .basic _ _
theorem anti (θ : ℝ) : a.signal (θ+π) = -a.signal θ := wave_odd a.odd _ _
theorem zero_mean : avg a.signal = 0 := avg_odd a.trig a.anti
theorem first_mem : Cell a.first := peel_mem a.pos _
theorem first_heat (z θ : ℝ) : heat a.first z θ = 0 := peel_heat a.pos _ _ _
theorem first_wall : a.first 0 = a.signal := peel_wall _ _
theorem first_odd : OddPhase a.first := peel_odd a.odd _
theorem first_tail : radialTail a.first = peel a.n (a.u / root a.n) := peel_tail a.pos _
theorem tail_heat (z θ : ℝ) : heat (radialTail a.first) z θ = 0 := by
  rw [a.first_tail,peel_heat a.pos]

theorem mean_integral : Integrates
    (fun z => avg (fun θ => a.first z θ * b.signal θ)) (a.mean b) := by
  have hn : 0 < (a.n:ℤ) := by exact_mod_cast a.pos
  have hm : 0 < (b.n:ℤ) := by exact_mod_cast b.pos
  simp only [first,signal,peel,mode,avg_wave_mul hn hm,Int.ofNat_inj,mean,drift]
  split
  · have h := root_ne a.pos
    have hi : Integrates (atom (root a.n) 0) (1/root a.n) :=
      ⟨atom_integrable (root_pos a.pos) 0,by
        simpa using atom_integral (root_pos a.pos) 0⟩
    rw [show a.u * conj b.u / root a.n = a.u * conj b.u * (1/root a.n) by ring]
    apply ((hi.scale (a.u * conj b.u)).real.scale (1/2:ℝ)).congr
    intro z
    rw [atom,pow_zero,one_mul,mul_right_comm a.u]
  exact Integrates.zero

theorem second_exists :
    ∃ g, Cell g ∧ EvenPhase g ∧
      (∀ z θ, heat g z θ = -(dz a.first z θ * b.signal θ)) ∧
      ∀ θ, g 0 θ = -a.mean b := by
  apply solve_even (transport_mem a.pos b.n a.u b.u) (transport_even a.odd b.odd a.u b.u)
  rw [avg_const]
  exact transport_moment a.pos b.pos _ _

def second : Profile := (a.second_exists b).choose

theorem second_mem : Cell (a.second b) := (a.second_exists b).choose_spec.1
theorem second_even : EvenPhase (a.second b) := (a.second_exists b).choose_spec.2.1
theorem second_heat (z θ : ℝ) :
    heat (a.second b) z θ = -(dz a.first z θ * b.signal θ) :=
  (a.second_exists b).choose_spec.2.2.1 z θ
theorem second_wall (θ : ℝ) : a.second b 0 θ = -a.mean b :=
  (a.second_exists b).choose_spec.2.2.2 θ

theorem third_exists :
    ∃ g, Cell g ∧ (∀ z θ, heat g z θ = -(dz (a.second b) z θ * c.signal θ)) ∧
      g 0 = fun _ => 0 := by
  refine solve_odd ((a.second_mem b).dz_mem.times_trig c.trig) ?_ (.const 0) (by simp)
  intro z θ
  dsimp only
  rw [(a.second_even b).dz_mem z θ,c.anti,mul_neg]

def third : Profile := (a.third_exists b c).choose

theorem third_mem : Cell (a.third b c) := (a.third_exists b c).choose_spec.1
theorem third_heat (z θ : ℝ) :
    heat (a.third b c) z θ = -(dz (a.second b) z θ * c.signal θ) :=
  (a.third_exists b c).choose_spec.2.1 z θ
theorem third_wall (θ : ℝ) : a.third b c 0 θ = 0 :=
  congrFun (a.third_exists b c).choose_spec.2.2 θ

end Tone
end NavierStokes.BoundaryDirection
