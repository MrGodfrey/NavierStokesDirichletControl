module

public import NavierStokes.Layers.SmallWave
import Mathlib.Tactic.Ring

/-! # Half-period symmetry in the boundary heat problem -/

@[expose] public section

open Set Filter Complex
open scoped Real ContDiff Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Layers

variable {f g : Profile} {a : Osc} {m n : ℕ}

theorem shift_wave (j : ℤ) (u : ℂ) (θ t : ℝ) :
    wave j u (θ+t) = wave j (phase j t*u) θ := by
  unfold wave phase
  rw [ofReal_add,mul_add,Complex.exp_add]
  congr 1
  ring

theorem wave_odd (hn : Odd n) (u : ℂ) (θ : ℝ) :
    wave n u (θ+π) = -wave n u θ := by
  have h : phase n π = -1 := by
    unfold phase
    rw [Int.cast_natCast,mul_assoc,mul_comm I,Complex.exp_nat_mul,Complex.exp_pi_mul_I,
      hn.neg_one_pow]
  rw [shift_wave,h,neg_one_mul]
  simp [wave]

theorem avg_shift (ha : Trig a) (t : ℝ) :
    avg (fun θ => a (θ+t)) = avg a := by
  induction ha with
  | basic j u =>
    simp_rw [shift_wave]
    rw [avg_wave,avg_wave]
    split
    · subst j
      simp [phase]
    rfl
  | @add a b h k ih ik =>
    have hs : Continuous (fun θ => θ + t) := continuous_id.add continuous_const
    have hu : Continuous (fun θ => a (θ+t)) := h.smooth.continuous.comp hs
    have hv : Continuous (fun θ => b (θ+t)) := k.smooth.continuous.comp hs
    change avg (fun θ => a (θ+t)+b (θ+t)) = _
    rw [avg_add hu hv,
      avg_add h.smooth.continuous k.smooth.continuous,ih,ik]

theorem avg_odd (ha : Trig a) (ho : ∀ θ, a (θ+π) = -a θ) : avg a = 0 := by
  have h := avg_shift ha π
  have he : (fun θ => a (θ+π)) = fun θ => (-1:ℝ)*a θ := by
    funext θ
    rw [ho,neg_one_mul]
  rw [he,avg_mul,neg_one_mul] at h
  exact neg_eq_self.mp h

def shift (f : Profile) (z θ : ℝ) := f z (θ+π)

theorem shift_mem (hf : Cell f) : Cell (shift f) := by
  induction hf with
  | @basic n w h =>
    have he : shift (mode n w) = mode n (fun z => phase n π*w z) := by
      funext z θ
      exact shift_wave _ _ _ _
    rw [he]
    exact Cell.basic n (h.scale _)
  | add _ _ ih ik => exact ih.add ik

theorem shift_heat (f : Profile) (z θ : ℝ) :
    heat (shift f) z θ = heat f z (θ+π) := by
  change deriv (fun s => f z (s+π)) θ - dz (dz (shift f)) z θ = _
  rw [deriv_comp_add_const]
  rfl

def EvenPhase (f : Profile) := ∀ z θ, f z (θ+π) = f z θ
def OddPhase (f : Profile) := ∀ z θ, f z (θ+π) = -f z θ

theorem peel_odd (hn : Odd n) (u : ℂ) : OddPhase (peel n u) :=
  fun _ _ => wave_odd hn _ _

theorem EvenPhase.dz_mem (h : EvenPhase f) : EvenPhase (dz f) := by
  intro z θ
  unfold dz
  simp_rw [fun u => h u θ]

theorem OddPhase.dz_mem (h : OddPhase f) : OddPhase (dz f) := by
  intro z θ
  unfold dz
  simp_rw [fun u => h u θ]
  exact deriv.fun_neg

theorem solve_even {r : ℝ} (hf : Cell f) (he : EvenPhase f)
    (hm : Moment f (avg fun _ => r)) :
    ∃ g, Cell g ∧ EvenPhase g ∧ (∀ z θ, heat g z θ = -f z θ) ∧ ∀ θ, g 0 θ = r := by
  obtain ⟨g,hg,hheat,hwall⟩ := hf.solve (Trig.const r) hm
  let G := fun z θ => g z θ + shift g z θ
  have hG : Cell G := hg.add (shift_mem hg)
  refine ⟨(1/2:ℝ) • G,hG.scale _,?_,?_,?_⟩
  · intro z θ
    have hh := (hg.section_trig z).periodic θ
    simp only [Pi.smul_apply,smul_eq_mul,G,shift,show θ+π+π = θ+2*π by ring,hh,add_comm]
  · intro z θ
    rw [heat_scale hG]
    unfold G
    rw [heat_add hg (shift_mem hg),shift_heat,hheat,hheat,he]
    ring
  intro θ
  simp only [Pi.smul_apply,smul_eq_mul,G,shift,hwall]
  ring

theorem solve_odd (hf : Cell f) (ho : OddPhase f)
    (ha : Trig a) (hao : ∀ θ, a (θ+π) = -a θ) :
    ∃ g, Cell g ∧ (∀ z θ, heat g z θ = -f z θ) ∧ g 0 = a := by
  apply (hf.solvable_iff ha).mpr
  simp only [fun z => avg_odd (hf.section_trig z) (ho z),avg_odd ha hao,mul_zero]
  simp

end NavierStokes.BoundaryDirection
