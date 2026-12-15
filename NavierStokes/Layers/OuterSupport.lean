module

public import NavierStokes.Layers.OuterEstimate

/-! # Solenoidality and the common terminal neighborhood -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}

variable {D : Domain d} {B : Set (Point d)} {δ : ℝ} {x : Point d}
  {I M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [Fintype N]
  {a : FourierSum d I} {b : FourierSum d J} {b₁ : FourierSum d K}
  {b₂ : FourierSum d M} {U Z : Flow d} {hU : ContDiff ℝ ∞ U.uncurry}
  {hZ : ContDiff ℝ ∞ Z.uncurry}
  (C : Cancellation D ε (a.pair U hU))
  (E : Cancellation D ε (orderZero a b C.c U Z hU hZ))

variable {X Y : Family d}

def OuterSol (D : Domain d) (ε : ℝ) (X : Family d) : Prop :=
  (∀ δ, ContDiff ℝ ∞ (X δ).uncurry) ∧
    ∀ δ t, t ∈ Icc 0 ε → ∀ x ∈ D.carrier, Piola.div (X δ t) x = 0

theorem OuterSol.add (hX : OuterSol D ε X) (hY : OuterSol D ε Y) :
    OuterSol D ε (X + Y) := by
  refine ⟨fun δ => (hX.1 δ).add (hY.1 δ),fun δ t ht x hx => ?_⟩
  change Piola.div (X δ t + Y δ t) x = 0
  rw [Piola.div,fderiv_add ((flow_slice (hX.1 δ) t).differentiable (by simp) x)
    ((flow_slice (hY.1 δ) t).differentiable (by simp) x),map_add,← Piola.div,← Piola.div,
    hX.2 δ t ht x hx,hY.2 δ t ht x hx,add_zero]

theorem OuterSol.scale (hX : OuterSol D ε X) (r : ℝ → ℝ) :
    OuterSol D ε (fun δ => r δ • X δ) := by
  refine ⟨fun δ => (hX.1 δ).const_smul (r δ),fun δ t ht x hx => ?_⟩
  change Piola.div (r δ • X δ t) x = 0
  rw [Piola.div,fderiv_const_smul ((flow_slice (hX.1 δ) t).differentiable (by simp) x),
    map_smul,← Piola.div,hX.2 δ t ht x hx,smul_zero]

theorem OuterSol.tangent (h : D.OuterTangent ε a) : OuterSol D ε a.run := by
  refine ⟨a.run_smooth,fun δ t ht x hx => a.run_div t (fun i => ?_) δ⟩
  have he := ((h i).2 t ht).1
  rw [Piola.div_coords (closure_diff_at he.smooth hx)]
  exact he.div x hx

theorem outerY_sol (H : Exterior D B ε (outerZ a b b₁ b₂))
    (hu : ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier, Piola.div (U t) x = 0)
    (hz : ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier, Piola.div (Z t) x = 0) :
    OuterSol D ε (outerY U a b b₁ b₂ C.c Z E.c) := by
  have ho : OuterSol D ε (outerZ a b b₁ b₂) := ⟨H.field,H.sol⟩
  have h₀ : OuterSol D ε (fun _ => U) := ⟨fun _ => hU,fun _ => hu⟩
  have h₁ : OuterSol D ε (fun _ => Z) := ⟨fun _ => hZ,fun _ => hz⟩
  exact ((ho.add h₀).add (((OuterSol.tangent C.tangent).add h₁).scale id)).add
    ((OuterSol.tangent E.tangent).scale (·^2))

theorem outerDrift_quiet (hs : tsupport Z ⊆ Ioo 0 ε) :
    Quiet ε (outerDrift C.c Z E.c) := by
  have h₁ : Quiet ε C.c.run := fun _ ht => C.c.run_quiet (fun i => (C.tangent i).1) ht
  have h₂ : Quiet ε E.c.run := fun _ ht => E.c.run_quiet (fun i => (E.tangent i).1) ht
  exact ((h₁.add (quiet_const hs)).scale id).add (h₂.scale (·^2))

theorem outerY_quiet (H : Exterior D B ε (outerZ a b b₁ b₂))
    (hs : tsupport Z ⊆ Ioo 0 ε) (ht : t ∉ Ioo 0 ε) :
    ∀ᶠ s in 𝓝 t, ∀ δ, outerY U a b b₁ b₂ C.c Z E.c δ s = U s := by
  filter_upwards [H.quiet t ht,outerDrift_quiet C E hs t ht] with s h₁ h₂ δ
  have he : outerY U a b b₁ b₂ C.c Z E.c δ =
      outerZ a b b₁ b₂ δ + U + outerDrift C.c Z E.c δ := add_assoc _ _ _
  rw [he,Pi.add_apply,Pi.add_apply,h₁,h₂,zero_add,add_zero]

theorem outer_final_zero (H : Exterior D B ε (outerZ a b b₁ b₂))
    (hs : tsupport Z ⊆ Ioo 0 ε) (p : ℝ → Point d → ℝ) :
    ∀ᶠ t in 𝓝 ε, ∀ δ, ∀ x ∈ D.carrier,
      D.pointNS (outerY U a b b₁ b₂ C.c Z E.c δ)
        (H.pressure δ + p - mixedPressure C E δ) t x =
      D.pointNS (outerZ a b b₁ b₂ δ) (H.pressure δ) t x + D.pointNS U p t x := by
  have ht : ε ∉ Ioo 0 ε := fun h => h.2.false
  filter_upwards [(outerY_quiet C E H hs ht).eventually_nhds,
    (H.quiet ε ht).eventually_nhds,H.pressure_quiet ε ht,C.quiet ht,E.quiet ht]
      with t hu hv hh hc he δ x hx
  have hz : outerZ a b b₁ b₂ δ =ᶠ[𝓝 t] 0 := hv.mono fun _ h => h δ
  have hY : outerY U a b b₁ b₂ C.c Z E.c δ =ᶠ[𝓝 t] U := hu.mono fun _ h => h δ
  have hd : (fun s => outerY U a b b₁ b₂ C.c Z E.c δ s x) =ᶠ[𝓝 t] (fun s => U s x) :=
    hY.mono fun _ h => congrFun h x
  have hp : (H.pressure δ + p - mixedPressure C E δ) t = p t := by
    simp [mixedPressure,hh,hc,he]
  rw [pointNS_zero_of_quiet hz (hh δ) hx,zero_add,pointNS,hd.deriv_eq,hY.eq_of_nhds,hp]
  rfl

theorem tail_of_eventually {P : ℝ → Prop} (he : 0 < ε) (h : ∀ᶠ t in 𝓝 ε, P t) :
    ∃ s ∈ Ico 0 ε, ∀ t ∈ Ioc s ε, P t := by
  obtain ⟨s,r,⟨hs,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact ⟨max 0 s,⟨le_max_left ..,max_lt he hs⟩,
    fun _ ht => hsub ⟨(le_max_right ..).trans_lt ht.1,ht.2.trans_lt hr⟩⟩

end NavierStokes.Layers
