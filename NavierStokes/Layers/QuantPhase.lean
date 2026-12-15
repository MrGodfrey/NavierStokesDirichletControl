module

public import NavierStokes.Layers.QuantMixed
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


variable {f : Profile}

theorem slowGrad_bound (hf : Cell f) (k : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {A : Flow d} {B : ℝ},
      ContDiff ℝ ∞ A.uncurry → 0 ≤ B → OnClosure D (k+2) A.uncurry B →
        ∀ {δ z : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ z → ∀ θ t, ∀ x ∈ closure D.carrier,
          JetBound k (T.slowGrad A f δ z θ).uncurry (t,x) (C*B*Real.exp (-c*z)) := by
  obtain ⟨C,hC,h⟩ := T.weight_bounds (k+1)
  obtain ⟨L,hL,hl⟩ := T.normalOp_bound k
  have hg := hf.radialTail_spec.1
  obtain ⟨p,hp,hq,hf',hg',hd'⟩ := ((rates_large 0).and (rates_pos.and
    (hf.exp_bound.and (hg.exp_bound.and hg.dz_mem.exp_bound)))).exists
  refine ⟨p.1*(C+C+L*C),p.2,by positivity,hq,?_⟩
  intro A B ha hB hb δ z hδ hs hz θ t x hx
  let u := fun t => T.mainWeight (A t)
  let v := fun t => T.tailWeight (A t)
  have hu : ContDiff ℝ ∞ u.uncurry := T.mainWeight_family ha
  have hv : ContDiff ℝ ∞ v.uncurry := T.tailWeight_family ha
  obtain ⟨hm,hn,_⟩ := h ha hB hb
  have h₁ := jet_scale_const (spatial_smooth hu) (space_jet hu (t,x) (hm _ hx)) (hf' z hz θ)
  have h₂ := jet_scale_const (spatial_smooth hv) (space_jet hv (t,x) (hn _ hx)) (hg' z hz θ)
  have h₃ := jet_scale_const ((spatial_smooth hv).const_smul (radialTail f z θ))
    h₂ (show ‖δ‖ ≤ 1 by rwa [Real.norm_of_nonneg hδ.le])
  have h₄ := jet_scale_const (T.normalOp_smooth hv)
    (hl hv (B := C*B) (fun w hw => (hn w hw).lower (Nat.le_succ _)) (t,x) hx) (hd' z hz θ)
  have ha' := (spatial_smooth hu).const_smul (f z θ)
  have hb' := ((spatial_smooth hv).const_smul (radialTail f z θ)).const_smul δ
  have hc' := (T.normalOp_smooth hv).const_smul (dz (radialTail f) z θ)
  apply ((h₁.add h₃ ha'.contDiffAt hb'.contDiffAt).add h₄
    (ha'.add hb').contDiffAt hc'.contDiffAt).mono
  unfold major
  exact le_of_eq (by ring)

theorem slowHeat_bound (hf : Cell f) (k : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {A : Flow d} {B : ℝ},
      ContDiff ℝ ∞ A.uncurry → 0 ≤ B → OnClosure D (k+3) A.uncurry B →
        ∀ {δ z : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ z → ∀ θ t, ∀ x ∈ closure D.carrier, x ∈ T.core →
          JetBound k (T.slowHeat A f δ z θ).uncurry (t,x) (C*B*Real.exp (-c*z)) := by
  obtain ⟨C,hC,h⟩ := T.weight_bounds (k+2)
  obtain ⟨L,hL,hl⟩ := T.curvature_core_bound k
  have hg := hf.radialTail_spec.1
  obtain ⟨p,hp,hq,hf',hg',hd'⟩ := ((rates_large 0).and (rates_pos.and
    (hf.exp_bound.and (hg.exp_bound.and hg.dz_mem.exp_bound)))).exists
  refine ⟨p.1*((1+d:ℝ)*C+(1+d:ℝ)*C+L*C),p.2,by positivity,hq,?_⟩
  intro A B ha hB hb δ z hδ hs hz θ t x hx hc
  let u := fun t => T.mainWeight (A t)
  let v := fun t => T.tailWeight (A t)
  have hu : ContDiff ℝ ∞ u.uncurry := T.mainWeight_family ha
  have hv : ContDiff ℝ ∞ v.uncurry := T.tailWeight_family ha
  obtain ⟨hm,hn,_⟩ := h ha hB hb
  have h₁ := jet_scale_const (ambientHeat_smooth hu) (ambientHeat_jet hu (hm (t,x) hx)) (hf' z hz θ)
  have h₂ := jet_scale_const (ambientHeat_smooth hv) (ambientHeat_jet hv (hn (t,x) hx)) (hg' z hz θ)
  have h₃ := jet_scale_const ((ambientHeat_smooth hv).const_smul (radialTail f z θ))
    h₂ (show ‖δ‖ ≤ 1 by rwa [Real.norm_of_nonneg hδ.le])
  have h₄ := jet_scale_const (T.curvature_smooth hv (fun _ _ h => T.extend_zero (T.tailJet_capped _) h))
    (hl hv (B := C*B) (fun w hw => (hn w hw).lower (Nat.le_succ _)) (t,x) hx hc) (hd' z hz θ)
  have ha' := (ambientHeat_smooth hu).const_smul (f z θ)
  have hb' := ((ambientHeat_smooth hv).const_smul (radialTail f z θ)).const_smul δ
  have hc' := (T.curvature_smooth hv (fun _ _ h => T.extend_zero (T.tailJet_capped _) h)).const_smul (dz (radialTail f) z θ)
  apply (h₁.add (h₃.sub h₄ hb'.contDiffAt hc'.contDiffAt)
    ha'.contDiffAt (hb'.sub hc').contDiffAt).mono
  unfold major
  exact le_of_eq (by ring)

end NavierStokes.Domain.TubeWidth
