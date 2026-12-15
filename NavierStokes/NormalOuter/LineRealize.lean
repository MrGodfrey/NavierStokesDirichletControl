module

public import NavierStokes.NormalOuter.LineIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Superposition of exact phase residuals -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


variable {P Q : Family d}


structure Realizes (T : D.TubeWidth) (U : SpaceTime d → Point d) (δ : ℝ)
    (F : SpaceTime d → Point d) (P : Family d) : Prop where
  smooth : ContDiff ℝ ∞ F
  eq : ∀ t, ∀ x ∈ D.carrier, NormalOuter.run δ P (t,x) =
    T.thermal (sectionAt F) t x + NormalOuter.mix U F (t,x)

theorem Realizes.add (h : Realizes T U δ F P) (g : Realizes T U δ G Q) :
    Realizes T U δ (F+G) (P+Q) := by
  refine ⟨h.smooth.add g.smooth,fun t x hx => ?_⟩
  change NormalOuter.run δ P (t,x) + NormalOuter.run δ Q (t,x) = _
  rw [h.eq t x hx,g.eq t x hx,NormalOuter.mix_add h.smooth g.smooth,
    Pi.add_apply,show sectionAt (F+G) = sectionAt F + sectionAt G from rfl,
    T.thermal_sum (A := sectionAt F) (B := sectionAt G) h.smooth g.smooth t hx,add_add_add_comm]

theorem Realizes.scale (h : Realizes T U δ F P) (r : ℝ) :
    Realizes T U δ (r • F) (r • P) := by
  refine ⟨h.smooth.const_smul r,fun t x hx => ?_⟩
  change r • NormalOuter.run δ P (t,x) = _
  rw [h.eq t x hx,NormalOuter.mix_smul h.smooth,Pi.smul_apply,
    show sectionAt (r • F) = r • sectionAt F from rfl,
    T.thermal_smul (A := sectionAt F) h.smooth t hx,smul_add]

theorem Realizes.sum {ι : Type} [Fintype ι] {V : ι → SpaceTime d → Point d}
    {R : ι → Family d} (h : ∀ i, Realizes T U δ (V i) (R i)) :
    Realizes T U δ (∑ i, V i) (∑ i, R i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    refine ⟨contDiff_const,fun t x hx => ?_⟩
    have hh : T.thermal (sectionAt (0 : SpaceTime d → Point d)) t x = 0 := by
      change T.thermal 0 t x = 0
      simp [TubeWidth.thermal,D.vectorLaplace_eq _ hx]
    rw [hh,zero_add]
    have hz : NormalOuter.mix U 0 = 0 := by
      simpa using (NormalOuter.mix_smul (V := (0 : SpaceTime d → Point d))
        contDiff_const U 0)
    rw [hz]
    rfl
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem Frame.realizes (h : Frame T J l B U F) (hu : ContDiff ℝ ∞ U)
    (ht : Tangent D J k F A) (hf : Cell f) (hd : δ ∈ Ioc 0 1) :
    Realizes T U δ (packet T F f δ) (orders T δ f U F) := by
  have hs := (packet_active T ht hf δ).1
  refine ⟨hs,fun t x hx => ?_⟩
  by_cases hc : x ∈ T.core
  · exact core_identity hu ht.smooth hf h.front.smooth h.back.smooth
      ⟨δ,t,x,hd.1,hd.2,mem_univ _,hx,hc⟩ hs
  have hw (r y) (hy : y ∉ T.core) : packet T F f δ (r,y) = 0 := by
    change f _ _ • NormalLine.front T F (r,y) +
      δ • (radialTail f _ _ • NormalLine.back T F (r,y)) = 0
    rw [h.front.away r y hy,h.back.away r y hy,smul_zero,smul_zero,smul_zero,add_zero]
  have he : packet T F f δ =ᶠ[𝓝 (t,x)] fun _ => 0 := by
    filter_upwards [continuousAt_snd.eventually
      (T.core_compact.isClosed.isOpen_compl.eventually_mem hc)] with z hz
    exact hw _ _ hz
  rw [T.thermal_ambient _ _ hx,T.ambientHeat_off (A := sectionAt (packet T F f δ)) hw t hc]
  simp [NormalOuter.run,orders,order₂,order₁,order₀,radial,h.front.away t x hc,h.back.away t x hc,
    h.front₁.away t x hc,h.back₁.away t x hc,h.front₀.away t x hc,h.back₀.away t x hc,
    NormalOuter.mix,NormalOuter.adv,hw t x hc,he.fderiv_eq]
  exact (map_zero _).symm

end NavierStokes.BoundaryDirection.NormalLine
