module

public import NavierStokes.NormalOuter.LineOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first singular term cancels against the resonant correction -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


theorem Frame.heat_zero (h : Frame T J l B U F) (hB : 0 ≤ B) (hp : 0 ≤ p.1)
    (m : Measured p f) (he : ∀ z θ, heat f z θ = 0) (hd : δ ∈ Ioc 0 1) :
    Sheet T J l δ p (5*B) (δ • orders T δ f U F) := by
  obtain ⟨_,h₁,h₀⟩ := h.estimates hB hp m hd
  have hz : order₂ T δ f F = 0 := by ext; simp [order₂,radial,he]
  rw [orders,hz,smul_zero,zero_add,smul_add,smul_inv_smul₀ hd.1.ne']
  exact (h₁.add (h₀.small hp (by positivity) hd)).mono hp (le_of_eq (by ring))

theorem pair_eq (T : D.TubeWidth) (U F : SpaceTime d → Point d)
    (hf : Cell f) (he : ∀ z θ, heat f z θ = 0)
    (ht : ∀ z θ, heat (radialTail f) z θ = 0) (hd : 0 < δ) :
    let G := BoundaryDirection.curvature T U F
    orders T δ f U F + δ • orders T δ (resonant f) U G =
    δ⁻¹ • radial T δ (dz f) (first T U (front T F) + front T G) +
    order₀ T δ f U F + order₁ T δ (resonant f) U G + δ • order₀ T δ (resonant f) U G := by
  intro G
  have hz : order₂ T δ f F = 0 := by ext; simp [order₂,radial,he]
  have hm : order₁ T δ f U F + order₂ T δ (resonant f) G =
      radial T δ (dz f) (first T U (front T F) + front T G) := by
    funext θ z
    simp only [order₁,order₂,radial,Pi.add_apply,ht,zero_smul,add_zero,resonant_heat hf he,
      smul_add]
  rw [orders,orders,hz,smul_zero,zero_add,smul_add,smul_add,
    smul_smul δ (δ⁻¹ ^ 2),show δ * δ⁻¹ ^ 2 = δ⁻¹ by field_simp,
    smul_inv_smul₀ hd.ne',← hm,smul_add]
  abel

theorem Frame.pair (h : Frame T J l B U F)
    (g : Frame T J l B U (BoundaryDirection.curvature T U F))
    (hB : 0 ≤ B) (hp : 0 ≤ p.1) (m : Measured p f) (r : Measured p (resonant f))
    (he : ∀ z θ, heat f z θ = 0) (ht : ∀ z θ, heat (radialTail f) z θ = 0)
    (hd : δ ∈ Ioc 0 1) :
    Sheet T J l δ p (10*B) (orders T δ f U F +
      δ • orders T δ (resonant f) U (BoundaryDirection.curvature T U F)) := by
  rw [pair_eq T U F m.cell he ht hd.1]
  have hh := (h.front₁.add g.front).gap m.cell.dz_mem m.odd.dz_mem
    (fun t _ hx => cancel_wall T U F t hx) hd.1 (add_nonneg hB hB) m.gap
  have ha := (h.estimates hB hp m hd).2.2
  obtain ⟨_,hb,hc⟩ := g.estimates hB hp r hd
  exact (((hh.add ha).add hb).add (hc.small hp (by positivity) hd)).mono hp (le_of_eq (by ring))

end NavierStokes.BoundaryDirection.NormalLine
