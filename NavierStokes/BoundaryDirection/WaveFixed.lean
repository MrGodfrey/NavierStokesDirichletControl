module

public import NavierStokes.BoundaryDirection.Blocks
public import NavierStokes.BoundaryDirection.TraceJet

/-! # Amplitude normalization after fixing the slow trajectory -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Blocks

open Domain Linear NormalWave NormalOuter

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {M B : ℝ} {U : SpaceTime d → Point d} {ι : Type}
    {v : ι → Driver D J K}

theorem order_one (X : Blocks T k M B U v) :
    ∃ C : ℝ, Nonempty (Blocks T k C 1 U v) := by
  let C := max M (max (M*B) (max (M*B^2) (M*B^3)))
  have h₀ : M ≤ C := le_max_left ..
  have h₁ : M*B ≤ C := (le_max_left ..).trans (le_max_right ..)
  have h₂ : M*B^2 ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h₃ : M*B^3 ≤ C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  exact ⟨C,⟨⟨X.compact,X.smooth,fun t ht x hx => (X.bound t ht x hx).mono h₀,
    X.positive.trans h₀,zero_le_one,fun i => (X.line i).weaken le_rfl (by simpa using h₁),
    fun i j => (X.quadratic i j).weaken le_rfl (by simpa using h₂),
    fun i j l => (X.cubic i j l).weaken le_rfl (by simpa using h₃)⟩⟩⟩

theorem build_fixed [NeZero d] (T : D.TubeWidth) :
    ∃ n : ℕ, 4 ≤ n ∧ ∀ {J K U B} {v : ι → Driver D J K},
      IsCompact J → ContDiff ℝ ∞ U → 0 ≤ B → (∀ i, (v i).Bound n B) →
      ∃ M : ℝ, Nonempty (Blocks T 4 M 1 U v) := by
  obtain ⟨n,hn,h⟩ := build_uniform (ι:=ι) T 4
  refine ⟨n,hn,?_⟩
  intro J K U B v hJ hu hb hv
  obtain ⟨C,hC,hc⟩ := compact_jets (hJ.prod D.compact_closure) hu n
  obtain ⟨M,_,hm⟩ := h (zero_le_one.trans hC)
  obtain ⟨X⟩ := hm hJ hu (fun t ht x hx => hc _ ⟨ht,hx⟩) hb hv
  exact X.order_one

end NavierStokes.BoundaryDirection.Blocks
