module

public import NavierStokes.Spaces.HighOrder
public import NavierStokes.Spaces.GeneralRellichSix
import Mathlib.Tactic.Linarith

/-!
# Distributional product rule for two H¹ factors

Pair products with a smooth test via an L² inner product. Continuity in
the first Sobolev graph then extends the ordinary smooth coefficient
rule, with no assumption that either function vanishes on the boundary.
-/

@[expose] public section

open Set MeasureTheory Filter NavierStokes.Stress
open scoped RealInnerProductSpace Topology ContDiff Distributions

noncomputable section

namespace NavierStokes.Domain.High

variable {d : ℕ} {D : Domain d}

def pair (φ : 𝓓(D.region, ℝ)) (u v : D.Bulk ℝ) : ℝ :=
  ⟪coeffL2 D (testCoeff φ) u,v⟫

theorem pair_smooth (φ : 𝓓(D.region, ℝ)) {u : D.Bulk ℝ} (v : D.Bulk ℝ)
    (a : Coeff d) (hu : ⇑u =ᵐ[D.bulk] a.val) :
    pair φ u v = mul a (ofL2 D v) φ := by
  rw [pair,mul_apply,ofL2_apply,← D.testScalar_inner,real_inner_comm]
  congr 1
  apply Lp.ext
  filter_upwards [coeffL2_ae (testCoeff φ) u,hu,D.testScalar_ae (testMul a φ)]
    with x hx hu' ht
  rw [hx,hu',ht,testMul_apply,mul_comm]
  rfl

theorem pair_product (φ : 𝓓(D.region, ℝ)) {u v z : D.Bulk ℝ}
    (hz : ⇑z =ᵐ[D.bulk] fun x => u x * v x) : pair φ u v = ofL2 D z φ := by
  rw [pair,L2.inner_def,ofL2_apply,← D.testPairing_apply,D.testPairing_integral]
  apply integral_congr_ae
  filter_upwards [coeffL2_ae (testCoeff φ) u,hz] with x hx hz'
  rw [hx,hz',Real.inner_apply,smul_eq_mul]
  change φ x * u x * v x = _
  ring

theorem pair_parts_smooth (φ : 𝓓(D.region, ℝ)) {u : D.Jet ℝ} (v : D.ScalarH1)
    {f : Point d → ℝ} (hu : D.Represents u f) (i : Fin d) :
    -pair (D.testPartial i φ) u.fst v.val.fst =
      pair φ u.fst (v.val.snd i) + pair φ (u.snd i) v.val.fst := by
  let a : Coeff d := ⟨f,hu.1⟩
  rw [pair_smooth _ _ a hu.2.1,pair_smooth _ _ a hu.2.1,
    pair_smooth _ _ (Smooth.D (axis i) a) (hu.2.2 i),← deriv_apply,
    deriv_mul,deriv_ofH1,LinearMap.add_apply]

variable [NeZero d]

theorem pair_parts (φ : 𝓓(D.region, ℝ)) (u v : D.ScalarH1) (i : Fin d) :
    -pair (D.testPartial i φ) u.val.fst v.val.fst =
      pair φ u.val.fst (v.val.snd i) + pair φ (u.val.snd i) v.val.fst := by
  let p (z : D.Jet ℝ) := -pair (D.testPartial i φ) z.fst v.val.fst
  let q (z : D.Jet ℝ) := pair φ z.fst (v.val.snd i) + pair φ (z.snd i) v.val.fst
  have hf : Continuous (fun z : D.Jet ℝ => z.fst) := WithLp.continuous_fst _ _ _
  have hs : Continuous (fun z : D.Jet ℝ => z.snd i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => D.Bulk ℝ) i).continuous.comp
      (WithLp.continuous_snd _ _ _)
  have hp : Continuous p := (((coeffL2 D _).continuous.comp hf).inner
    (𝕜 := ℝ) continuous_const).neg
  have hq : Continuous q := (((coeffL2 D _).continuous.comp hf).inner
    (𝕜 := ℝ) continuous_const).add (((coeffL2 D _).continuous.comp hs).inner
      (𝕜 := ℝ) continuous_const)
  have h : closure (D.smoothJets ℝ : Set (D.Jet ℝ)) ⊆ {z | p z = q z} := by
    apply closure_minimal _ (isClosed_eq hp hq)
    rintro z ⟨f,hf,_⟩
    exact pair_parts_smooth φ v hf i
  rw [D.closure_smoothJets] at h
  exact h u.property

theorem deriv_product {z r s : D.Bulk ℝ} (u v : D.ScalarH1) (i : Fin d)
    (hz : ⇑z =ᵐ[D.bulk] fun x => u.val.fst x * v.val.fst x)
    (hr : ⇑r =ᵐ[D.bulk] fun x => u.val.fst x * v.val.snd i x)
    (hs : ⇑s =ᵐ[D.bulk] fun x => u.val.snd i x * v.val.fst x) :
    deriv i (ofL2 D z) = ofL2 D (r+s) := by
  ext φ
  rw [deriv_apply,map_add,LinearMap.add_apply,← pair_product _ hz,← pair_product _ hr,
    ← pair_product _ hs,pair_parts]

end NavierStokes.Domain.High
