module

public import NavierStokes.NormalOuter.Higher
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Sampling a smooth profile on the physical clock -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → SpaceTime d → E} {x : Point d} {t : ℝ}

theorem run_smooth (hs : ContDiff ℝ ∞ F.uncurry) (δ : ℝ) :
    ContDiff ℝ ∞ (run δ F) :=
  hs.comp ((contDiff_fst.div_const _).prodMk contDiff_id)

theorem run_rate (hs : ContDiff ℝ ∞ F.uncurry) (δ t : ℝ) (x : Point d)
    {e : E} (he : HasDerivAt (fun r => F r (t,x)) e (t/δ^2)) :
    deriv (fun s => run δ F (s,x)) t =
      fderiv ℝ (F (t/δ^2)) (t,x) (1,0) + (δ^2)⁻¹ • e := by
  let z : ℝ × SpaceTime d := (t/δ^2,t,x)
  let L := fderiv ℝ F.uncurry z
  have hd : HasFDerivAt F.uncurry L z := (hs.differentiable (by simp) z).hasFDerivAt
  have h₁ : L (1,0) = e := by
    have hh : HasDerivAt (fun r => (r,(t,x))) ((1,0) : ℝ × SpaceTime d) (t/δ^2) :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have h' := hd.comp_hasDerivAt (t/δ^2) (f := fun r => (r,(t,x))) (f' := (1,0)) hh
    change HasDerivAt (fun r => F r (t,x)) (L (1,0)) (t/δ^2) at h'
    exact h'.unique he
  have h₂ : L (0,1,0) = fderiv ℝ (F (t/δ^2)) (t,x) (1,0) := by
    have hh : HasDerivAt (fun s => (t/δ^2,s,x)) ((0,1,0) : ℝ × SpaceTime d) t :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
    have h' := hd.comp_hasDerivAt t (f := fun s => (t/δ^2,s,x)) (f' := (0,1,0)) hh
    have h'' := ReturnMotion.time_partial (G := sectionAt (F (t/δ^2))) (x := x) (t := t)
      ((slice_smooth hs (t/δ^2)).differentiable (by simp) (t,x))
    change HasDerivAt (fun s => F (t/δ^2) (s,x)) (L (0,1,0)) t at h'
    exact h'.unique h''
  have hr : HasDerivAt (fun s => (s/δ^2,s,x)) (((δ^2)⁻¹,1,0) : ℝ × SpaceTime d) t := by
    have ht := ((hasDerivAt_id' t).div_const (δ^2)).prodMk
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    rw [one_div] at ht
    exact ht
  have h' := hd.comp_hasDerivAt t (f := fun s => (s/δ^2,s,x)) (f' := ((δ^2)⁻¹,1,0)) hr
  change HasDerivAt (fun s => run δ F (s,x)) (L ((δ^2)⁻¹,1,0)) t at h'
  refine h'.deriv.trans ?_
  rw [show (((δ^2)⁻¹,1,0) : ℝ × SpaceTime d) = (0,1,0) + (δ^2)⁻¹ • (1,0) by
    simp,map_add,map_smul,h₁,h₂]

theorem adv_at (hU : ContDiff ℝ ∞ U) (V : SpaceTime d → Point d) (t : ℝ) (x : Point d) :
    adv U V (t,x) = fderiv ℝ (sectionAt U t) x (sectionAt V t x) :=
  (space_at hU _ _ _).symm

theorem mix_run (_hU : ContDiff ℝ ∞ U) (hs : ContDiff ℝ ∞ H.uncurry)
    (δ t : ℝ) (x : Point d) :
    mix U (run δ H) (t,x) = mix U (H (t/δ^2)) (t,x) := by
  rw [mix,mix,Pi.add_apply,Pi.add_apply,adv_at (run_smooth hs δ),adv_at (slice_smooth hs _)]
  rfl

theorem mix_runs (ha : ContDiff ℝ ∞ A.uncurry) (hs : ContDiff ℝ ∞ H.uncurry)
    (δ t : ℝ) (x : Point d) :
    mix (run δ A) (run δ H) (t,x) = mix (A (t/δ^2)) (H (t/δ^2)) (t,x) := by
  rw [mix,mix,Pi.add_apply,Pi.add_apply,adv_at (run_smooth hs δ),adv_at (slice_smooth hs _),
    adv_at (run_smooth ha δ),adv_at (slice_smooth ha _)]
  rfl

theorem slow_run (hs : ContDiff ℝ ∞ H.uncurry) (δ t : ℝ)
    (hx : x ∈ D.carrier) {e : Point d} (he : HasDerivAt (fun r => H r (t,x)) e (t/δ^2)) :
    slow (run δ H) (t,x) = slow (H (t/δ^2)) (t,x) + (δ^2)⁻¹ • e := by
  have h : part (1,0) (run δ H) (t,x) = deriv (fun s => run δ H (s,x)) t :=
    (((run_smooth hs δ).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv.symm
  have hl : lap (run δ H) (t,x) = lap (H (t/δ^2)) (t,x) :=
    (lap_at (run_smooth hs δ) t hx).symm.trans (lap_at (slice_smooth hs (t/δ^2)) t hx)
  rw [slow,slow,Pi.sub_apply,Pi.sub_apply,h,run_rate hs δ t x he,hl,part]
  abel

theorem mix_comm (U V : SpaceTime d → Point d) : mix U V = mix V U := add_comm _ _

theorem ns_increment {p q : SpaceTime d → ℝ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (t : ℝ) (hx : x ∈ D.carrier) :
    D.pointNS (sectionAt (U+V)) (sectionAt (p+q)) t x -
      D.pointNS (sectionAt U) (sectionAt p) t x =
      slow V (t,x) + adv V V (t,x) + gradField q (t,x) + mix U V (t,x) := by
  have he := pointNS_add (U := sectionAt U) (W := sectionAt V)
    hU.contDiffOn hV (sectionAt (p+q)) t hx
  have hg : gradient (sectionAt (p+q) t) x =
      gradient (sectionAt p t) x + gradient (sectionAt q t) x :=
    grad_add (section_smooth hp t) (section_smooth hq t) x
  have ht : deriv (fun s => sectionAt V s x) t = part (1,0) V (t,x) :=
    (ReturnMotion.time_partial (G := sectionAt V) (hV.differentiable (by simp) (t,x))).deriv
  change D.pointNS (sectionAt U + sectionAt V) _ _ _ - _ = _
  rw [sub_eq_iff_eq_add.mp he]
  simp only [pointNS,hg,ht,gradField,mix,Pi.add_apply,adv_at hV,adv_at hU,slow,
    Pi.sub_apply,lap_at hV t hx]
  abel

end NavierStokes.NormalOuter
