module

public import NavierStokes.Three.Restore
public import NavierStokes.Three.ExteriorData
public import NavierStokes.Linear.SmoothingSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

open Stress.Smooth
variable {I I' : Set ℝ} {r R h C : ℝ}


open Stress.BoxVolume

theorem spatial_data {l u : Fin 3 → ℝ} {K : Set (Point 3)}
    (hlr : ∀ i, l i < u i) (hQ : D.IsInteriorControl (region l u))
    (T : D.TubeWidth) (hk : IsCompact K) (hi : K ⊆ region l u)
    {J : ℝ} (hJ : 1 ≤ J) :
    ∃ (ι : Type) (_ : Fintype ι) (M : Exterior D (region l u) ι) (d : ℝ),
      0 < d ∧ ∀ k : ℕ, ∃ N : ℕ, ∃ U : ℝ, 1 ≤ U ∧
      ∀ {a h r σ δ : ℝ}, h ∈ Ioc 0 1 → 0 < r → 0 < σ → σ ≤ h → δ ∈ Ioc 0 d →
      ∀ {G : Background 3} {x : D.VGraph} {F : NavierStokes.Force 3}
        {v : ℝ → D.VGraph} {e : D.Path}
        (hc : SmoothControl D G K a h x σ (exp (J*(h⁻¹)^4)*r) F v e),
      ∃ (α : ι → Smooth ℝ) (g : Body)
        (W : Three.Mode → Wave D (Ioo a (a+2*h/3)) (region l u) 2)
        (p P : Proto) (E : Body),
        Data M T k (size U N h r σ / √δ) δ α W (columns hc.smooth) g p P E := by
  obtain ⟨ι,hι,M,d,hd,hd',H⟩ := normalized_data hlr hQ T hk hi
  refine ⟨ι,hι,M,d,hd,?_⟩
  intro k
  obtain ⟨n,B,_,hB,hf⟩ := H (k+1)
  obtain ⟨N,U,hU,ht⟩ := smooth_cost D n hJ zero_lt_one
  have hb := zero_le_one.trans hB
  refine ⟨N+(k+1),B+U,hU.trans (le_add_of_nonneg_left hb),?_⟩
  intro a h r σ δ hh hr hσ hs hδ G x F v e hc
  let s := size U N h r σ
  have hp : 0 < s := size_pos hr hσ _ _ _
  have hz := hδ.1
  let f := columns hc.smooth
  let b := pull a h (Smooth.const (s^2)⁻¹) ∘ f
  obtain ⟨α,g,W,p,P,E,HW⟩ := hf δ hδ b
    (fun i => reduce_support hh.1 _ ((columns_support hc.smooth i).trans hc.support) hk)
    (fun i => reduce_full hh hp (columns_full hc.smooth i (ht hh hr hσ hs hc)) a)
  let τ := s/√δ
  have hτ : 0 < τ := by unfold τ; positivity
  have hcost : τ*B*h⁻¹^(k+1) ≤ size (B+U) (N+(k+1)) h r σ / √δ := by
    rw [show τ*B*h⁻¹^(k+1) = B*s*h⁻¹^(k+1) / √δ by unfold τ;ring]
    exact div_le_div_of_nonneg_right (size_scaled hb hh hr hσ hs) (by positivity)
  have hw := HW.dilate hτ ((one_le_inv₀ hh.1).mpr hh.2) ⟨hz,hδ.2.trans hd'⟩ hB
    hcost (restore_time a hh.1 τ)
  have hid : pull (-a/h) h⁻¹ (Smooth.const τ^2) ∘ (δ • b) = f := by
    funext i
    apply Smooth.ext
    rintro ⟨t,x⟩
    change τ^2 * (δ * ((s^2)⁻¹ * (f i).val (a+h*(-a/h+h⁻¹*t),x))) = (f i).val (t,x)
    have h0 := hh.1
    rw [show a+h*(-a/h+h⁻¹*t) = t by field_simp; ring]
    unfold τ
    rw [div_pow,sq_sqrt hz.le]
    field_simp
  rw [hid] at hw
  exact ⟨_,_,_,_,_,_,hw⟩


end NavierStokes.Three
