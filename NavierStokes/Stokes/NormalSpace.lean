module

public import NavierStokes.Stokes.NormalWords

/-!
# Finite-order Sobolev spaces on the fluid domain

The scalar norm is the maximum of the L² norms over all ordered derivatives
through order k. All compatibility conditions are weak identities on the open
domain. The velocity space uses the maximum over the scalar components.
-/

@[expose] public section

open Set MeasureTheory
open scoped Distributions

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} (D : Domain d) (k : ℕ)

def sobolev : Submodule ℝ (Words d k → D.Bulk ℝ) where
  carrier := {g | ∀ l : Words d k, ofL2 D (g l) = word (ofL2 D (g (emptyWord d k))) l.val}
  zero_mem' := by
    intro l
    simp only [Pi.zero_apply,map_zero,word_zero]
  add_mem' := by
    intro g h hg hh l
    simp only [Pi.add_apply,map_add,word_add,hg l,hh l]
  smul_mem' := by
    intro c g hg l
    simp only [Pi.smul_apply,map_smul,word_smul,hg l]

theorem sobolev_isClosed : IsClosed (D.sobolev k : Set (Words d k → D.Bulk ℝ)) := by
  have he : (D.sobolev k : Set (Words d k → D.Bulk ℝ)) =
      ⋂ l : Words d k, ⋂ φ : 𝓓(D.region, ℝ), {g | ofL2 D (g l) φ =
        word (ofL2 D (g (emptyWord d k))) l.val φ} := by
    ext g
    simp only [mem_iInter,mem_ofPred_eq]
    exact ⟨fun h l => DFunLike.congr_fun (h l),fun h l => LinearMap.ext (h l)⟩
  rw [he]
  exact isClosed_iInter fun l => isClosed_iInter fun φ =>
    isClosed_eq ((D.continuous_toDistribution_apply (E := ℝ) φ).comp (continuous_apply l))
      ((continuous_word D l.val φ).comp (continuous_apply (emptyWord d k)))

instance sobolev_complete : CompleteSpace (D.sobolev k) :=
  completeSpace_coe_iff_isComplete.mpr (D.sobolev_isClosed k).isComplete

def sobolevEmbed : D.sobolev k →L[ℝ] D.Bulk ℝ :=
  ContinuousLinearMap.proj (emptyWord d k) ∘L (D.sobolev k).subtypeL

theorem sobolev_word (z : D.sobolev k) (l : Words d k) :
    ofL2 D (z.val l) = word (ofL2 D (D.sobolevEmbed k z)) l.val := z.property l

theorem sobolevEmbed_injective : Function.Injective (D.sobolevEmbed k) := by
  intro x y h
  apply Subtype.ext
  funext l
  apply ofL2_injective D
  rw [D.sobolev_word k x,D.sobolev_word k y,h]

theorem sobolev_reg (z : D.sobolev k) :
    Reg k (ofL2 D (D.sobolevEmbed k z)) :=
  reg_of_words fun l => ⟨z.val l,(D.sobolev_word k z l).symm⟩

theorem sobolev_range (u : D.Bulk ℝ) :
    (∃ z, D.sobolevEmbed k z = u) ↔ Reg k (ofL2 D u) := by
  constructor
  · rintro ⟨z,rfl⟩
    exact D.sobolev_reg k z
  intro hu
  choose g hg using fun l : Words d k =>
    hu.of_word l.val (n := 0) (by rw [Nat.add_zero]; exact l.property)
  have h0 : g (emptyWord d k) = u := ofL2_injective D (hg (emptyWord d k)).symm
  exact ⟨⟨g,fun l => by rw [h0]; exact (hg l).symm⟩,h0⟩

abbrev vectorSobolev := Fin d → ↥(D.sobolev k)

def vectorSobolevEmbed : D.vectorSobolev k →L[ℝ] D.Velocity :=
  D.vectorize ∘L
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => D.Bulk ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i => D.sobolevEmbed k ∘L ContinuousLinearMap.proj i

theorem component_vectorSobolevEmbed (z : D.vectorSobolev k) (i : Fin d) :
    D.componentBulk i (D.vectorSobolevEmbed k z) = D.sobolevEmbed k (z i) :=
  D.component_vectorize (WithLp.toLp 2 (fun j => D.sobolevEmbed k (z j))) i

theorem vectorSobolevEmbed_injective : Function.Injective (D.vectorSobolevEmbed k) := by
  intro x y h
  funext i
  apply D.sobolevEmbed_injective k
  rw [← D.component_vectorSobolevEmbed,← D.component_vectorSobolevEmbed,h]

theorem vectorSobolev_reg (z : D.vectorSobolev k) (i : Fin d) :
    Reg k (ofL2 D (D.componentBulk i (D.vectorSobolevEmbed k z))) := by
  rw [D.component_vectorSobolevEmbed]
  exact D.sobolev_reg k _

theorem vectorSobolev_range (u : D.Velocity) :
    (∃ z, D.vectorSobolevEmbed k z = u) ↔ ∀ i, Reg k (ofL2 D (D.componentBulk i u)) := by
  constructor
  · rintro ⟨z,rfl⟩
    exact D.vectorSobolev_reg k z
  intro h
  choose g hg using fun i => (D.sobolev_range k _).mpr (h i)
  refine ⟨g,D.velocity_ext fun i => ?_⟩
  rw [D.component_vectorSobolevEmbed,hg]

end NavierStokes.Domain
