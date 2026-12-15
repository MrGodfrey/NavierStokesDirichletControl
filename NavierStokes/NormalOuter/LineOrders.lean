module

public import NavierStokes.NormalOuter.LineRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Heat and mixed-convection orders of a single packet -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


def order₂ (T : D.TubeWidth) (δ : ℝ) (f : Profile) (F : SpaceTime d → Point d) :=
  radial T δ (heat f) (front T F)

def order₁ (T : D.TubeWidth) (δ : ℝ) (f : Profile) (U F : SpaceTime d → Point d) :=
  radial T δ (dz f) (first T U (front T F)) + radial T δ (heat (radialTail f)) (back T F)

def order₀ (T : D.TubeWidth) (δ : ℝ) (f : Profile) (U F : SpaceTime d → Point d) :=
  radial T δ f (zeroth U (front T F)) + δ • radial T δ (radialTail f) (zeroth U (back T F)) +
    radial T δ (dz (radialTail f)) (first T U (back T F))

def orders (T : D.TubeWidth) (δ : ℝ) (f : Profile) (U F : SpaceTime d → Point d) :=
  δ⁻¹ ^ 2 • order₂ T δ f F + δ⁻¹ • order₁ T δ f U F + order₀ T δ f U F

theorem odd_heat (ho : OddPhase f) : OddPhase (heat f) := by
  intro z θ
  have he : deriv (f z) (θ+Real.pi) = -deriv (f z) θ := by
    rw [← deriv_comp_add_const (f := f z)]
    simp_rw [ho z]
    exact deriv.fun_neg
  change deriv (f z) (θ+Real.pi) - dz (dz f) z (θ+Real.pi) =
    -(deriv (f z) θ - dz (dz f) z θ)
  rw [he,ho.dz_mem.dz_mem z θ]
  abel

structure Measured (p : ℝ × ℝ) (f : Profile) : Prop where
  cell : Cell f
  odd : OddPhase f
  main : Small p f
  tail : Small p (radialTail f)
  main_heat : Small p (heat f)
  tail_heat : Small p (heat (radialTail f))
  main_dz : Small p (dz f)
  tail_dz : Small p (dz (radialTail f))
  gap : Small p (fun z θ => z*dz f z θ)

theorem measured (hf : Cell f) (ho : OddPhase f) : ∀ᶠ p in rates, Measured p f := by
  have ht := hf.radialTail_spec.1
  filter_upwards [hf.exp_bound,ht.exp_bound,hf.heat_mem.exp_bound,ht.heat_mem.exp_bound,
    hf.dz_mem.exp_bound,ht.dz_mem.exp_bound,hf.dz_mem.times_z.exp_bound]
    with p ha hb hc hd he hg hh
  exact ⟨hf,ho,ha,hb,hc,hd,he,hg,hh⟩

theorem Frame.estimates (h : Frame T J l B U F) (hB : 0 ≤ B) (hp : 0 ≤ p.1)
    (m : Measured p f) (hd : δ ∈ Ioc 0 1) :
    Sheet T J l δ p B (order₂ T δ f F) ∧
    Sheet T J l δ p (2*B) (order₁ T δ f U F) ∧
    Sheet T J l δ p (3*B) (order₀ T δ f U F) := by
  have ht := m.cell.radialTail_spec.1
  have ho := radialTail_odd m.cell m.odd
  have hf := h.front.lower (Nat.le_succ _)
  have hb := h.back.lower (Nat.le_succ _)
  have hu := h.front₁.lower (Nat.le_succ _)
  have hv := h.back₁.lower (Nat.le_succ _)
  refine ⟨hf.mode m.cell.heat_mem (odd_heat m.odd) hd.1 hB m.main_heat,?_,?_⟩
  · rw [two_mul]
    exact (hu.mode m.cell.dz_mem m.odd.dz_mem hd.1 hB m.main_dz).add
      (hb.mode ht.heat_mem (odd_heat ho) hd.1 hB m.tail_heat)
  · rw [show 3*B = B+B+B by ring]
    exact ((h.front₀.mode m.cell m.odd hd.1 hB m.main).add
      ((h.back₀.mode ht ho hd.1 hB m.tail).small hp hB hd)).add
        (hv.mode ht.dz_mem ho.dz_mem hd.1 hB m.tail_dz)

theorem Frame.second (h : Frame T J l B U F) (hB : 0 ≤ B) (hp : 0 ≤ p.1)
    (m : Measured p f) (hd : δ ∈ Ioc 0 1) :
    Sheet T J l δ p (6*B) (δ • δ • orders T δ f U F) := by
  obtain ⟨h₂,h₁,h₀⟩ := h.estimates hB hp m hd
  have hd₀ := hd.1
  rw [orders,smul_add,smul_add,smul_add,smul_add,smul_smul δ (δ⁻¹ ^ 2),
    smul_smul δ (δ * δ⁻¹ ^ 2),smul_smul δ δ⁻¹,mul_inv_cancel₀ hd₀.ne',
    show δ * (δ * δ⁻¹ ^ 2) = 1 by field_simp,one_smul,one_smul]
  exact ((h₂.add (h₁.small hp (by positivity) hd)).add
    ((h₀.small hp (by positivity) hd).small hp (by positivity) hd)).mono hp (le_of_eq (by ring))

end NavierStokes.BoundaryDirection.NormalLine
