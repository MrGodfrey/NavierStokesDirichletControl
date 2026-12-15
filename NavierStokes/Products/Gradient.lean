module

public import NavierStokes.Products.Regular
public import NavierStokes.Stokes.NormalEstimate
public import NavierStokes.Spaces.NormalGraph

/-!
# Extraction of first derivatives on the finite-order Sobolev graph
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} (D : Domain d) (k : ℕ)

theorem exists_vectorSobolevJet :
    ∃ A : D.vectorSobolev (k+1) →L[ℝ] D.gradientGraph (Point d),
      ∀ u, (A u).val.fst = D.vectorSobolevEmbed (k+1) u := by
  apply closed_lift D.H1Embed D.H1Embed_injective (D.vectorSobolevEmbed (k+1))
  intro u
  have h : D.H1 (D.vectorSobolevEmbed (k+1) u) :=
    D.h1_of_componentBulk fun i => ((D.vectorSobolev_reg _ u i).mono
      (Nat.succ_le_succ (Nat.zero_le _))).h1
  obtain ⟨g,hg⟩ := h
  exact ⟨⟨WithLp.toLp 2 (_,g),hg⟩,rfl⟩

def vectorSobolevJet : D.vectorSobolev (k+1) →L[ℝ] D.gradientGraph (Point d) :=
  (D.exists_vectorSobolevJet k).choose

theorem vectorSobolevJet_apply (u : D.vectorSobolev (k+1)) :
    (D.vectorSobolevJet k u).val.fst = D.vectorSobolevEmbed (k+1) u :=
  (D.exists_vectorSobolevJet k).choose_spec u

theorem vectorSobolevJet_grad (u : D.vectorSobolev (k+1)) :
    D.HasGrad (D.vectorSobolevEmbed (k+1) u) (D.vectorSobolevJet k u).val.snd := by
  rw [← D.vectorSobolevJet_apply]
  exact (D.vectorSobolevJet k u).property

theorem vectorSobolev_deriv_reg (u : D.vectorSobolev (k+1))
    {g : D.Derivs (Point d)} (hg : D.HasGrad (D.vectorSobolevEmbed (k+1) u) g)
    (j i : Fin d) : Reg k (ofL2 D (D.componentBulk i (g j))) := by
  have he : deriv j (ofL2 D (D.componentBulk i (D.vectorSobolevEmbed (k+1) u))) =
      ofL2 D (D.componentBulk i (g j)) :=
    (deriv_ofL2_iff j _ _).mpr (D.component_hasGrad i hg j)
  rw [← he]
  exact (D.vectorSobolev_reg _ u i).diff j

theorem exists_vectorSobolevPartial (j : Fin d) :
    ∃ A : D.vectorSobolev (k+1) →L[ℝ] D.vectorSobolev k,
      ∀ u, D.vectorSobolevEmbed k (A u) = (D.vectorSobolevJet k u).val.snd j := by
  let L := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => D.Velocity) j) ∘L
    (WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))) ∘L
    (D.gradientGraph (Point d)).subtypeL ∘L D.vectorSobolevJet k
  apply D.vectorSobolev_lift k L
  intro u
  exact (D.vectorSobolev_range k _).mpr (D.vectorSobolev_deriv_reg k u
    (D.vectorSobolevJet_grad k u) j)

def vectorSobolevPartial (j : Fin d) :
    D.vectorSobolev (k+1) →L[ℝ] D.vectorSobolev k :=
  (D.exists_vectorSobolevPartial k j).choose

theorem vectorSobolevPartial_apply (u : D.vectorSobolev (k+1))
    {g : D.Derivs (Point d)} (hg : D.HasGrad (D.vectorSobolevEmbed (k+1) u) g)
    (j : Fin d) :
    D.vectorSobolevEmbed k (D.vectorSobolevPartial k j u) = g j := by
  rw [vectorSobolevPartial,(D.exists_vectorSobolevPartial k j).choose_spec u,
    (D.vectorSobolevJet_grad k u).unique hg]

def vectorSobolevFour (hd : d = 2 ∨ d = 3) :
    D.vectorSobolev (k+1) →L[ℝ] D.VelocityFour :=
  D.fourEmbed _ hd ∘L D.vectorSobolevJet k

theorem vectorSobolevFour_ae (hd : d = 2 ∨ d = 3) (u : D.vectorSobolev (k+1)) :
    ⇑(D.vectorSobolevFour k hd u) =ᵐ[D.bulk] D.vectorSobolevEmbed (k+1) u := by
  rw [← D.vectorSobolevJet_apply]
  exact fourEmbed_ae hd _

end NavierStokes.Domain
