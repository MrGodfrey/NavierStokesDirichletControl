module

public import NavierStokes.NormalWave.ProjectionCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal and surface-divergence data

Both boundary data are realized by smooth scalar fields with estimates on the entire closure.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain

variable {D : Domain d} {J : Set ℝ} {F : SpaceTime d → Point d}
  {k : ℕ} {A B : ℝ}

def outward (D : Domain d) (F : SpaceTime d → Point d) (z : SpaceTime d) :=
  ∑ i, coordN D i z * coord F i z

def areaDivergence (D : Domain d) (F : SpaceTime d → Point d) (z : SpaceTime d) :=
  D.surfaceDiv (sectionAt F z.1) z.2

theorem outward_eq (F : SpaceTime d → Point d) (t : ℝ) {x : Point d}
    (hx : x ∈ frontier D.carrier) : outward D F (t,x) = ⟪D.normal x,F (t,x)⟫ := by
  simp only [outward,coordN,coord,D.normalExtension_eq hx,PiLp.inner_apply,Real.inner_apply]

theorem areaDivergence_eq (D : Domain d) (h : ContDiff ℝ ∞ F) :
    areaDivergence D F = fun z => ∑ i, ∑ j, D.wallAxis i z.2 j * spatial j (coord F i) z := by
  funext z
  rcases z with ⟨t,x⟩
  simp only [areaDivergence,surfaceDiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : HasFDerivAt (sectionAt (coord F i) t)
      (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fderiv ℝ (sectionAt F t) x) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      ((section_smooth h t).differentiable (by simp) x).hasFDerivAt
  have he : fderiv ℝ (sectionAt F t) x (D.wallAxis i x) i =
      fderiv ℝ (sectionAt (coord F i) t) x (D.wallAxis i x) := by rw [hd.fderiv]; rfl
  rw [he]
  conv_lhs => rw [← sum_axis (D.wallAxis i x),map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,smul_eq_mul,spatial_eq (coord_smooth h i),grad_component]

theorem Quiet.outward_zero (h : Quiet D J F) : Quiet D J (outward D F) := by
  intro t ht x hx
  simp [outward,coord,h t ht x hx]

theorem Quiet.area_zero (h : Quiet D J F) (hf : ContDiff ℝ ∞ F) :
    Quiet D J (areaDivergence D F) := by
  rw [areaDivergence_eq D hf]
  intro t ht x hx
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _
    (spatial_zero_closure (coord_smooth hf i) (fun y hy => by simp [coord,h t ht y hy]) hx j)

theorem outward_bound (D : Domain d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : SpaceTime d → Point d} {B : ℝ}, Envelope D k F B →
      Envelope D k (outward D F) (C*B) := by
  obtain ⟨N,hN,hn⟩ := coordN_bound D k
  have h (i : Fin d) : Envelope D k (coordN D i) N :=
    ⟨coordN_smooth D i, fun z _ => hn i z⟩
  refine ⟨d*(2^k*N),by positivity,fun hf => ?_⟩
  apply (Envelope.sum (fun i => (h i).real_mul (hf.component i))).mono
  exact le_of_eq (by ring)

theorem area_bound (D : Domain d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : SpaceTime d → Point d} {B : ℝ}, Envelope D (k+1) F B →
      Envelope D k (areaDivergence D F) (C*B) := by
  have hs (i : Fin d × Fin d) : ContDiff ℝ ∞ (fun x => D.wallAxis i.1 x i.2) :=
    contDiff_euclidean.mp (D.wallAxis_smooth i.1) i.2
  choose A hA ha using fun i => jet_fixed (hs i) D.compact_closure k
  let R := ∑ i, A i
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => hA i
  have h (i j : Fin d) : Envelope D k (fun z => D.wallAxis i z.2 j) R :=
    ⟨(hs (i,j)).comp contDiff_snd,fun z hz => (ha (i,j) z hz).mono
      (Finset.single_le_sum (f := A) (fun l _ => hA l) (Finset.mem_univ (i,j)))⟩
  refine ⟨d*(d*(2^k*R)),by positivity,fun hf => ?_⟩
  rw [areaDivergence_eq D hf.smooth]
  apply (Envelope.sum (fun i => Envelope.sum fun j =>
    (h i j).real_mul ((hf.component i).spatialDeriv j))).mono
  exact le_of_eq (by ring)

end NavierStokes.NormalWave
