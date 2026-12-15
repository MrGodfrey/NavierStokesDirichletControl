module

public import NavierStokes.Stokes.NormalSpace
import Mathlib.Tactic.Positivity

/-!
# One-sided approximation in each finite-order Sobolev space

Moving the last index of an ordered derivative to the innermost position
reduces the approximation argument to the ordinary first-order product
rule for a localized mollification.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} {D : Domain d} {k : ℕ} {U : Set (Point d)}

theorem Cutoff.approx_deriv (χ : Cutoff d)
    {u : D.Bulk ℝ} {g : D.Derivs ℝ} (hg : D.HasGrad u g) (K : Kernel d)
    (hK : ∀ x ∈ D.carrier ∩ tsupport χ.val, ∀ z ∈ tsupport K.weight, x-z ∈ D.carrier)
    (i : Fin d) :
    High.deriv i (ofL2 D (χ.act D (K.approx u))) =
      ofL2 D (χ.act D (K.approx (g i))) + ofL2 D ((χ.deriv i).act D (K.approx u)) := by
  obtain ⟨_,hr,_⟩ := χ.approxJet_mem hg K hK
  rw [← map_add]
  exact (deriv_ofL2_iff _ _ _).mpr (hr.hasGrad i)

theorem Cutoff.approx_word (K : ℕ → Kernel d)
    (hK : ∀ n, ∀ x ∈ D.carrier ∩ U, ∀ z ∈ tsupport (K n).weight, x-z ∈ D.carrier)
    (ht : ∀ u : D.Bulk ℝ, Tendsto (fun n => (K n).approx u) atTop (𝓝 u))
    (χ : Cutoff d) (hs : tsupport χ.val ⊆ U) (u : D.Bulk ℝ)
    (hu : Reg k (ofL2 D u)) (l : List (Fin d)) (hl : l.length ≤ k) :
    ∃ (B : ℕ → D.Bulk ℝ) (b : D.Bulk ℝ), Tendsto B atTop (𝓝 b) ∧
      ∀ n, word (ofL2 D (χ.act D ((K n).approx u))) l = ofL2 D (B n) := by
  induction l using List.reverseRecOn generalizing χ u k with
  | nil =>
    exact ⟨_,_,((χ.act D).continuous.tendsto u).comp (ht u),fun _ => rfl⟩
  | append_singleton l i ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have hl' : l.length ≤ k := by simpa using hl
      obtain ⟨v,hv⟩ := (hu.mono (show 1 ≤ k+1 by omega)).exists_H1
      have hg : D.HasGrad u v.val.snd := hv ▸ (show D.HasGrad v.val.fst v.val.snd from v.property)
      have hd := hu.diff i
      rw [(deriv_ofL2_iff _ _ _).mpr (hg i)] at hd
      obtain ⟨B,b,hb,hB⟩ := ih χ hs _ hd hl'
      obtain ⟨A,a,ha,hA⟩ := ih (χ.deriv i) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
        _ hu.lower hl'
      refine ⟨_,_,hb.add ha,fun n => ?_⟩
      rw [word_snoc,χ.approx_deriv hg (K n) (fun x hx => hK n x ⟨hx.1,hs hx.2⟩),
        word_add,hB,hA,← map_add]

theorem Cutoff.approx_lift (K : ℕ → Kernel d)
    (hK : ∀ n, ∀ x ∈ D.carrier ∩ U, ∀ z ∈ tsupport (K n).weight, x-z ∈ D.carrier)
    (ht : ∀ u : D.Bulk ℝ, Tendsto (fun n => (K n).approx u) atTop (𝓝 u))
    (χ : Cutoff d) (hs : tsupport χ.val ⊆ U) (u : D.Bulk ℝ)
    (hu : Reg k (ofL2 D u)) :
    ∃ (A : ℕ → D.sobolev k) (a : D.sobolev k), Tendsto A atTop (𝓝 a) ∧
      D.sobolevEmbed k a = χ.act D u ∧
      ∀ n, D.sobolevEmbed k (A n) = χ.act D ((K n).approx u) := by
  choose B b hb hB using fun l : Words d k => χ.approx_word K hK ht hs u hu l.val l.property
  let F (n : ℕ) : Words d k → D.Bulk ℝ := fun l => B l n
  have h0 (n) : F n (emptyWord d k) = χ.act D ((K n).approx u) :=
    ofL2_injective D (hB (emptyWord d k) n).symm
  have hF (n) : F n ∈ D.sobolev k := by
    intro l
    rw [h0]
    exact (hB l n).symm
  have hf : Tendsto F atTop (𝓝 b) := tendsto_pi_nhds.mpr hb
  have ha := (D.sobolev_isClosed k).mem_of_tendsto hf (Eventually.of_forall hF)
  let A := fun n => (⟨F n,hF n⟩ : D.sobolev k)
  let a : D.sobolev k := ⟨b,ha⟩
  have hA : Tendsto A atTop (𝓝 a) := tendsto_subtype_rng.mpr hf
  refine ⟨A,a,hA,?_,h0⟩
  exact tendsto_nhds_unique ((((D.sobolevEmbed k).continuous.tendsto a).comp hA).congr h0)
    (((χ.act D).continuous.tendsto u).comp (ht u))

end NavierStokes.Domain
