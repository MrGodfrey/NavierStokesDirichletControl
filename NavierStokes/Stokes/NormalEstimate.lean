module

public import NavierStokes.Stokes.NormalSpace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Continuous lifting into the finite-order Sobolev graph

A continuous map into L² with pointwise Sobolev regularity lifts by the
closed graph theorem. For the bilinear version we lift again, now on the
space of operators in the second variable.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} (D : Domain d)
  {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem High.closed_lift (J : Y →L[ℝ] Z) (hi : Function.Injective J)
    (L : X →L[ℝ] Z) (h : ∀ x, ∃ y, J y = L x) :
    ∃ A : X →L[ℝ] Y, ∀ x, J (A x) = L x := by
  choose f hf using h
  let A : X →ₗ[ℝ] Y := {
    toFun := f
    map_add' := by intro x y; apply hi; rw [map_add,hf,hf,hf,map_add]
    map_smul' := by intro c x; apply hi; rw [map_smul,hf,hf,map_smul]; rfl }
  have hc : Continuous A := by
    refine A.continuous_of_seq_closed_graph fun u x y hu hy => hi ?_
    have he : J ∘ (A ∘ u) = L ∘ u := funext fun n => hf _
    exact (tendsto_nhds_unique (((J.continuous.tendsto _).comp hy).congr
      (congrFun he)) ((L.continuous.tendsto _).comp hu)).trans (hf x).symm
  exact ⟨⟨A,hc⟩,hf⟩

theorem High.closed_lift₂ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (J : W →L[ℝ] Z) (hi : Function.Injective J)
    (L : X →L[ℝ] Y →L[ℝ] Z) (h : ∀ x y, ∃ w, J w = L x y) :
    ∃ A : X →L[ℝ] Y →L[ℝ] W, ∀ x y, J (A x y) = L x y := by
  let K := ContinuousLinearMap.compL ℝ Y W Z J
  have hK : Function.Injective K := by
    intro F G hFG
    exact ContinuousLinearMap.ext fun y => hi (DFunLike.congr_fun hFG y)
  have hr (x : X) : ∃ F, K F = L x := by
    obtain ⟨F,hF⟩ := closed_lift J hi (L x) (h x)
    exact ⟨F,ContinuousLinearMap.ext hF⟩
  obtain ⟨A,hA⟩ := closed_lift K hK L hr
  exact ⟨A,fun x y => DFunLike.congr_fun (hA x) y⟩

theorem vectorSobolev_lift (k : ℕ) (L : X →L[ℝ] D.Velocity)
    (h : ∀ x, ∃ z, D.vectorSobolevEmbed k z = L x) :
    ∃ A : X →L[ℝ] D.vectorSobolev k, ∀ x, D.vectorSobolevEmbed k (A x) = L x :=
  closed_lift _ (D.vectorSobolevEmbed_injective k) L h

theorem vectorSobolev_lift₂ (k : ℕ) (L : X →L[ℝ] Y →L[ℝ] D.Velocity)
    (h : ∀ x y, ∃ z, D.vectorSobolevEmbed k z = L x y) :
    ∃ A : X →L[ℝ] Y →L[ℝ] D.vectorSobolev k, ∀ x y, D.vectorSobolevEmbed k (A x y) = L x y :=
  closed_lift₂ _ (D.vectorSobolevEmbed_injective k) L h

theorem exists_vectorSobolev0 :
    ∃ A : D.Velocity →L[ℝ] D.vectorSobolev 0, ∀ u, D.vectorSobolevEmbed 0 (A u) = u :=
  D.vectorSobolev_lift 0 (ContinuousLinearMap.id ℝ D.Velocity) fun u =>
    (D.vectorSobolev_range 0 u).mpr fun _ => reg_ofL2 _

def vectorSobolev0 : D.Velocity →L[ℝ] D.vectorSobolev 0 := D.exists_vectorSobolev0.choose

theorem vectorSobolev0_apply (u : D.Velocity) :
    D.vectorSobolevEmbed 0 (D.vectorSobolev0 u) = u := D.exists_vectorSobolev0.choose_spec u

variable {n k : ℕ}

theorem exists_vectorSobolevLower (h : n ≤ k) :
    ∃ A : D.vectorSobolev k →L[ℝ] D.vectorSobolev n,
      ∀ u, D.vectorSobolevEmbed n (A u) = D.vectorSobolevEmbed k u :=
  D.vectorSobolev_lift n (D.vectorSobolevEmbed k) fun u =>
    (D.vectorSobolev_range n _).mpr fun i => (D.vectorSobolev_reg k u i).mono h

def vectorSobolevLower (h : n ≤ k) : D.vectorSobolev k →L[ℝ] D.vectorSobolev n :=
  (D.exists_vectorSobolevLower h).choose

theorem vectorSobolevLower_apply (h : n ≤ k) (z : D.vectorSobolev k) :
    D.vectorSobolevEmbed n (D.vectorSobolevLower h z) = D.vectorSobolevEmbed k z :=
  (D.exists_vectorSobolevLower h).choose_spec z

variable [NeZero d]

theorem stokes_bounded (k : ℕ)
    (h : ∀ f : D.Velocity, (∀ i, Reg k (ofL2 D (D.componentBulk i f))) →
      ∀ i, Reg (k+2) (ofL2 D (D.componentBulk i (D.stokesSolve f).1.val.fst))) :
    ∃ A : D.vectorSobolev k →L[ℝ] D.vectorSobolev (k+2), ∀ z,
      D.vectorSobolevEmbed (k+2) (A z) = (D.stokesSolve (D.vectorSobolevEmbed k z)).1.val.fst :=
  D.vectorSobolev_lift (k+2)
    (D.H10Embed ∘L D.stokesVelocity ∘L D.stokesSolve ∘L D.vectorSobolevEmbed k) fun z =>
      (D.vectorSobolev_range (k+2) _).mpr (h _ (D.vectorSobolev_reg k z))

theorem stokes_pressure_bounded (k : ℕ)
    (h : ∀ f : D.Velocity, (∀ i, Reg k (ofL2 D (D.componentBulk i f))) →
      Reg (k+1) (ofL2 D (D.stokesSolve f).2)) :
    ∃ A : D.vectorSobolev k →L[ℝ] D.sobolev (k+1), ∀ z,
      D.sobolevEmbed (k+1) (A z) = (D.stokesSolve (D.vectorSobolevEmbed k z)).2 :=
  closed_lift _ (D.sobolevEmbed_injective (k+1))
    (D.stokesPressure ∘L D.stokesSolve ∘L D.vectorSobolevEmbed k) fun z =>
      (D.sobolev_range (k+1) _).mpr (h _ (D.vectorSobolev_reg k z))

end NavierStokes.Domain
