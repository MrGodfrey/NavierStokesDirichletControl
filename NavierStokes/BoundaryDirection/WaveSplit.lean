module

public import NavierStokes.BoundaryDirection.WaveBound
public import NavierStokes.BoundaryDirection.WaveEstimate
import Mathlib.Tactic.Abel

/-! # Reconstruction of the full fast residual for arbitrary ambient pressure -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k l : ℕ} {M B C c δ t : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d} {a : ι → Tone}

theorem temporal_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime d → E} (hF : ContDiff ℝ ∞ F) (h : JetBound k F (t,x) B) :
    JetBound k (fun s => F (s,x)) t B := by
  intro j hj
  let P := ContinuousLinearMap.inl ℝ ℝ (Point d)
  have hp : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun y => by simp [P,Prod.norm_def]
  let G := fun p : SpaceTime d => F (((0:ℝ),x) + p)
  have hg : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
  have he : (fun s => F (s,x)) = G ∘ P := by ext y; simp [P,G]
  rw [he,P.iteratedFDeriv_comp_right hg _ (by simp : (j : ℕ∞ω) ≤ ∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hp)) ?_
  unfold G
  rw [iteratedFDeriv_comp_add_left]
  simpa [P] using h j hj

namespace Blocks

variable (X : Blocks T k M B U v) (a : ι → Tone)

def fastPressure (δ : ℝ) :=
  NormalOuter.pressure δ (X.leading a δ) (X.harmonic a) (X.higher a δ)
    (X.potential a δ) (X.pressure a) (X.higherPotential a δ) (X.projection a δ)

def exteriorOdd (δ : ℝ) := NormalOuter.linear δ U (X.harmonic a) (X.correction a δ)

def remainder (δ : ℝ) :=
  run δ (NormalOuter.higher δ U (X.leading a δ) (X.harmonic a) (X.higher a δ)
    (X.correction a δ)) + X.collision a δ

structure LinearLayer (l : ℕ) (C c δ : ℝ) (R : ℝ → SpaceTime d → Point d) : Prop where
  smooth : ContDiff ℝ ∞ R.uncurry
  anti : Anti R
  off : ∀ θ, Quiet D J (R θ)
  bound : ∀ θ t, ∀ x ∈ D.carrier, JetBound l (fun r => R θ (r,x)) t
    (C*B*(Real.sqrt δ)⁻¹*envelope D c δ x)
  formula : ∀ t ∈ J, ∀ x ∈ D.carrier, run δ R (t,x) =
    T.thermal (sectionAt (X.linear a δ)) t x + mix U (X.linear a δ) (t,x)

variable {X a} {R : ℝ → SpaceTime d → Point d}

theorem LinearLayer.all (h : X.LinearLayer a l C c δ R) (hd : 0 < δ)
    (t : ℝ) (hx : x ∈ D.carrier) : run δ R (t,x) =
    T.thermal (sectionAt (X.linear a δ)) t x + mix U (X.linear a δ) (t,x) := by
  by_cases ht : t ∈ J
  · exact h.formula t ht x hx
  have hl := X.regular_linear a hd
  rw [thermal_eq_slow T hl.smooth t hx,slow_off X.compact hl.smooth hl.quiet t ht x
    (subset_closure hx),mix_off X.compact X.smooth hl.smooth hl.quiet t ht x (subset_closure hx),
    zero_add]
  exact h.off _ t ht x (subset_closure hx)

theorem LinearLayer.split (h : X.LinearLayer a l C c δ R)
    (hk : 3 ≤ k) (hb : B ≤ 1) (hd : δ ∈ Ioc 0 1)
    (p : SpaceTime d → ℝ) (hp : ContDiff ℝ ∞ p) (t : ℝ) (hx : x ∈ D.carrier) :
    D.pointNS (sectionAt (U+X.field a δ)) (sectionAt (p+X.fastPressure a δ)) t x -
      D.pointNS (sectionAt U) (sectionAt p) t x =
      run δ (X.exteriorOdd a δ + R) (t,x) + X.remainder a δ (t,x) := by
  have ho := (X.outer_data a (l:=1) hk hb hd).1
  have hZ : ContDiff ℝ ∞ (X.outer a δ) := ho.velocity_smooth δ
  have hP : ContDiff ℝ ∞ (X.fastPressure a δ) := ho.pressure_smooth δ
  have hi := interactions_increment T X.smooth hZ (X.regular_linear a hd.1).smooth
    (X.regular_nonlinear a hd.1).smooth (X.inner_eq a δ) (p:=p+X.fastPressure a δ) (hp.add hP) t hx
  rw [← h.all hd.1 t hx] at hi
  have he := ho.residual hd.1 hp t hx
  change D.pointNS (sectionAt (U+X.outer a δ)) (sectionAt (p+X.fastPressure a δ)) t x -
    D.pointNS (sectionAt U) (sectionAt p) t x = run δ (X.exteriorOdd a δ) (t,x) + _ at he
  rw [field,sub_eq_iff_eq_add.mp hi,sub_eq_iff_eq_add.mp he]
  simp only [remainder,collision,NormalOuter.run,Pi.add_apply]
  abel

end Blocks
end NavierStokes.BoundaryDirection
