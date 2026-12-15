module

public import NavierStokes.Stress.BoxMoments
public import NavierStokes.Stress.Symmetric
public import NavierStokes.Stress.SmoothCutoff
import Mathlib.Tactic.FinCases

/-!
# From vanishing box moments to the compact stress balance

Both dimensions use ordinary interval integrals in spatial coordinates.
No primitive, tensor, cutoff or wave is an input to the balance theorem.
The ambient set U is open and contains the common compact box K.
-/

@[expose] public section

namespace NavierStokes.Stress.BoxSystem

noncomputable section

open Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Spatial

variable (s : BoxSystem E (Fin 3))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symmetric_three (u v : BoxField s.K)
    (mu : s.mass [2, 1, 0] u = 0) (mv : s.mass [2, 1, 0] v = 0)
    (rot : s.moment [2, 1, 0] 0 v = s.moment [2, 1, 0] 1 u) :
    ∃ M : Fin 3 → Fin 3 → BoxField s.K, (∀ i j, M i j = M j i) ∧
      div s.d (M 0) = u ∧ div s.d (M 1) = v := by
  have all (j : Fin 3) : j ∈ ([2, 1, 0] : List (Fin 3)) := by fin_cases j <;> decide
  have nd : ([2, 1, 0] : List (Fin 3)).Nodup := by decide
  exact horizontal_stress_of_box (V := BoxField s.K) (W := s.MassSpace [2, 1, 0]) s.d s.d_comm (s.mass [2, 1, 0]) (s.moment [2, 1, 0])
    (fun j => s.mass_d _ (all j)) (fun i j => s.parts _ i j (all j))
    (s.lift _ nd) (s.mass_lift _ nd) s.P s.T s.fundamental
    (fun f => (s.lift_mass _ nd f).symm) u v mu mv rot

end Spatial

section Planar

variable (s : BoxSystem E (Fin 2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symmetric_two (u : BoxField s.K) (mu : s.mass [1, 0] u = 0) :
    ∃ M : Fin 2 → Fin 2 → BoxField s.K, (∀ i j, M i j = M j i) ∧ div s.d (M 0) = u := by
  have nd : ([1, 0] : List (Fin 2)).Nodup := by decide
  refine Planar.horizontal_stress (V := BoxField s.K) (W := s.MassSpace [1, 0]) (fun i => (s.d i).toAddMonoidHom)
    (s.mass [1, 0]).toAddMonoidHom (fun i => s.P i) (fun i => s.T i) s.fundamental ?_ u mu
  intro f hf
  change s.mass [1, 0] f = 0 at hf
  change s.project [1, 0] f = 0
  rw [← s.lift_mass _ nd, hf, map_zero]

end Planar

variable {I : Type*} [DecidableEq I] [Fintype I] (s : BoxSystem E I)

set_option synthInstance.maxHeartbeats 80000 in
/-- Coercing a restricted derivative sum back to the ambient smooth algebra. -/
theorem div_val (f : I → BoxField s.K) :
    (div s.d f).val = ∑ j, s.a.d j (f j).val :=
  map_sum (supportedFields s.K).subtype (fun j => s.d j (f j)) Finset.univ

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem balance_three (b : BoxSystem E (Fin 3)) {U : Set E}
    (hK : IsCompact b.K) (hU : IsOpen U) (hKU : b.K ⊆ U)
    (g : Fin 3 → Smooth E) (hg : ∀ i, Supported b.K (g i))
    (m0 : b.raw [2, 1, 0] (g 0) = 0) (m1 : b.raw [2, 1, 0] (g 1) = 0)
    (rot : b.raw [2, 1, 0] (b.position 0 * g 1) = b.raw [2, 1, 0] (b.position 1 * g 0)) :
    ∃ T : Set E, IsCompact T ∧ b.K ⊆ T ∧ T ⊆ U ∧
      CompactStress b.a 2 T g (WaveIndex (Fin 9)) := by
  let f := fun i => (⟨g i, hg i⟩ : BoxField b.K)
  have h0 : b.mass [2, 1, 0] (f 0) = 0 := Subtype.ext m0
  have h1 : b.mass [2, 1, 0] (f 1) = 0 := Subtype.ext m1
  have hrot : b.moment [2, 1, 0] 0 (f 1) = b.moment [2, 1, 0] 1 (f 0) := Subtype.ext rot
  obtain ⟨M, hs, hM0, hM1⟩ := b.symmetric_three ((-2 : ℝ) • f 0) ((-2 : ℝ) • f 1)
    (by rw [map_smul, h0, smul_zero]) (by rw [map_smul, h1, smul_zero])
    (by rw [map_smul, map_smul, hrot])
  refine (spatialFrame E).compactStress_inside b.a hK hU hKU g hg
    (fun i j => (M i j).val) (fun i j => (M i j).property)
    (fun i j => congrArg Subtype.val (hs i j)) ?_
  intro i hi
  rw [← b.div_val]
  fin_cases i
  · exact congrArg Subtype.val hM0
  · exact congrArg Subtype.val hM1
  · exact (hi rfl).elim

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem balance_two (b : BoxSystem E (Fin 2)) {U : Set E}
    (hK : IsCompact b.K) (hU : IsOpen U) (hKU : b.K ⊆ U)
    (g : Fin 2 → Smooth E) (hg : ∀ i, Supported b.K (g i))
    (m0 : b.raw [1, 0] (g 0) = 0) :
    ∃ T : Set E, IsCompact T ∧ b.K ⊆ T ∧ T ⊆ U ∧
      CompactStress b.a 1 T g (WaveIndex (Fin 3)) := by
  let f : BoxField b.K := ⟨g 0, hg 0⟩
  have h0 : b.mass [1, 0] f = 0 := Subtype.ext m0
  obtain ⟨M, hs, hM0⟩ := b.symmetric_two ((-2 : ℝ) • f)
    (by rw [map_smul, h0, smul_zero])
  refine (planarFrame E).compactStress_inside b.a hK hU hKU g hg
    (fun i j => (M i j).val) (fun i j => (M i j).property)
    (fun i j => congrArg Subtype.val (hs i j)) ?_
  intro i hi
  rw [← b.div_val]
  have : i = 0 := by omega
  subst i
  exact congrArg Subtype.val hM0

end
end NavierStokes.Stress.BoxSystem
