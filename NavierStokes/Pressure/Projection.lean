module

public import NavierStokes.Pressure.Mass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localizing a spatial integral by a fixed smooth density

Multiplying a timewise integral by a fixed spatial test is continuous
from spacetime tests to tests on the target cylinder. It preserves the
integral on every time slice when the density has unit mass.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory Metric TopologicalSpace
open scoped ContDiff Distributions

variable {d : ℕ} {K : Compacts (SpaceTime d)} {k : ℕ} {A : ℝ}

def timeMass (f : SpaceTime d → ℝ) (z : SpaceTime d) := sliceMass f z.1

theorem timeMass_eq (f : 𝓓_{K}(SpaceTime d, ℝ)) :
    timeMass f = (fun z => ∫ y in Prod.snd '' (K : Set (SpaceTime d)), f (z.1,y)) :=
  funext fun z => sliceMass_eq f.zero_on_compl z.1

theorem timeMass_smooth (f : 𝓓_{K}(SpaceTime d, ℝ)) : ContDiff ℝ ∞ (timeMass f) := by
  rw [timeMass_eq]
  have hk := K.isCompact.image continuous_snd
  exact ContDiff.parametric_integral (f := fun (z : SpaceTime d) y => f (z.1,y)) hk (Subset.refl _)
    hk.measure_lt_top.ne (f.contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))

theorem timeMass_bound (f : 𝓓_{K}(SpaceTime d, ℝ)) (h : JetsThrough k A f) :
    JetsThrough k (A * volume.real (Prod.snd '' (K : Set (SpaceTime d)))) (timeMass f) := by
  rw [timeMass_eq]
  intro j hj z
  exact param_bound (f := fun (x : SpaceTime d) y => f (x.1,y))
    (K.isCompact.image continuous_snd)
    (f.contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) j z
    (fun y _ => h.sample f.contDiff y j hj z)

def project (ρ : Point d → ℝ) (f : SpaceTime d → ℝ) (z : SpaceTime d) :=
  ρ z.2 * sliceMass f z.1

theorem sliceMass_project {ρ : Point d → ℝ} (unit : (∫ y, ρ y) = 1)
    (f : SpaceTime d → ℝ) (t : ℝ) : sliceMass (project ρ f) t = sliceMass f t := by
  change (∫ y, ρ y * sliceMass f t) = sliceMass f t
  rw [integral_mul_const, unit, one_mul]

variable {c : Point d} {r : ℝ} (ρ : 𝓓(openBall c r, ℝ))

def projectSupport (K : Compacts (SpaceTime d)) (ρ : 𝓓(openBall c r, ℝ)) :
    Compacts (SpaceTime d) :=
  ⟨(Prod.fst '' (K : Set (SpaceTime d))) ×ˢ tsupport ρ,
    (K.isCompact.image continuous_fst).prod ρ.hasCompactSupport⟩

theorem project_support (f : 𝓓_{K}(SpaceTime d, ℝ)) :
    EqOn (project ρ f) 0 (projectSupport K ρ : Set (SpaceTime d))ᶜ := by
  intro z hz
  by_cases h : z.2 ∈ tsupport ρ
  · have he (y : Point d) : f (z.1,y) = 0 := f.zero_on_compl
      fun hy => hz ⟨⟨(z.1,y),hy,rfl⟩,h⟩
    simp only [project, sliceMass, he, integral_zero, mul_zero, Pi.zero_apply]
  · simp only [project, image_eq_zero_of_notMem_tsupport h, zero_mul, Pi.zero_apply]

def projectCompact (K : Compacts (SpaceTime d)) :
    𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] 𝓓_{projectSupport K ρ}(SpaceTime d, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun f => project ρ f)
    (by
      intro f g z
      change ρ z.2 * sliceMass (⇑f + ⇑g) z.1 = ρ z.2 * sliceMass f z.1 + ρ z.2 * sliceMass g z.1
      rw [sliceMass_add f.compact_supp f.contDiff.continuous g.compact_supp g.contDiff.continuous, mul_add])
    (by
      intro a f z
      change ρ z.2 * sliceMass (a • ⇑f) z.1 = a • (ρ z.2 * sliceMass f z.1)
      rw [sliceMass_smul, mul_smul_comm])
    (fun f => (density_smooth ρ.contDiff).mul (timeMass_smooth f))
    (fun f => project_support ρ f)
    (by
      intro k _
      obtain ⟨B, hB, hb⟩ := ρ.hasCompactSupport.exists_bound_iteratedFDeriv ρ.contDiff k
      let S := Prod.snd '' (K : Set (SpaceTime d))
      refine ⟨Finset.Iic k, 2^k * B * volume.real S, by positivity, ?_⟩
      intro f z _
      let A := ((Finset.Iic k).sup fun j => N[ℝ]_{K, j}) f
      have ha : JetsThrough k A f := fun _ hj _ =>
        (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
          (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr hj))
      exact (JetsThrough.mul_bound hB (density_smooth ρ.contDiff) (timeMass_smooth f)
        (JetsThrough.density_bound ρ.contDiff hb) (timeMass_bound f ha) z).trans
          (le_of_eq (by change 2^k * B * (A * volume.real S) = 2^k * B * volume.real S * A; ring)))

variable {I : Opens ℝ} {V : Opens (SpaceTime d)}

theorem projectSupport_subset (hV : ∀ z ∈ V, z.1 ∈ I) (hK : (K : Set (SpaceTime d)) ⊆ V) :
    (projectSupport K ρ : Set (SpaceTime d)) ⊆ cylinder I c r := by
  intro z hz
  obtain ⟨⟨x,hx,hxz⟩,h⟩ := hz
  exact ⟨hxz ▸ hV x (hK hx), ρ.tsupport_subset h⟩

def projectCLM (hV : ∀ z ∈ V, z.1 ∈ I) (ρ : 𝓓(openBall c r, ℝ)) :
    𝓓(V, ℝ) →L[ℝ] 𝓓(cylinder I c r, ℝ) :=
  TestFunction.limitCLM ℝ
    (fun f => TestFunction.ofSupportedIn
      (projectSupport_subset ρ hV (K := testSupport f) f.tsupport_subset)
      (projectCompact ρ _ (onSupport f)))
    (fun K hK => TestFunction.ofSupportedInCLM ℝ (projectSupport_subset ρ hV hK)
      ∘L projectCompact ρ K)
    (fun _ _ _ => TestFunction.ext fun _ => rfl)

theorem projectCLM_apply (hV : ∀ z ∈ V, z.1 ∈ I) (f : 𝓓(V, ℝ)) (z : SpaceTime d) :
    projectCLM hV ρ f z = ρ z.2 * sliceMass f z.1 := rfl

end
end NavierStokes.Pressure
