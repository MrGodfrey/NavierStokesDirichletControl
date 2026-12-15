module

public import NavierStokes.Layers.OuterBernoulli
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Extracting a factor of δ from all remaining outer terms -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}


variable {D : Domain d} {x : Point d} {δ : ℝ} {U Z W : Flow d}
  {p q π₀ : ℝ → Point d → ℝ} {a b e v k : Point d → Point d}

theorem pointNS_sum (hZ : ContDiff ℝ ∞ Z.uncurry) (hU : ContDiff ℝ ∞ U.uncurry)
    (hp : ContDiff ℝ ∞ (p t)) (hq : ContDiff ℝ ∞ (q t)) (hx : x ∈ D.carrier) :
    D.pointNS (Z+U) (p+q) t x =
      D.pointNS Z p t x + D.pointNS U q t x + mixed (Z t) (U t) x := by
  have he : gradient ((p+q) t) x = gradient (p t) x + gradient (q t) x := by
    rw [Pi.add_apply,gradient,fderiv_add (hp.differentiable (by simp) x)
      (hq.differentiable (by simp) x),map_add]
    rfl
  rw [sub_eq_iff_eq_add.mp (pointNS_add hZ.contDiffOn hU (p+q) t hx)]
  unfold pointNS mixed
  rw [he]
  abel

theorem mixed_add_left (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    mixed (a+b) v x = mixed a v x + mixed b v x := by
  unfold mixed
  rw [Pi.add_apply,map_add,fderiv_add (ha.differentiable (by simp) x)
    (hb.differentiable (by simp) x),add_apply]
  abel

theorem mixed_scale_left (ha : ContDiff ℝ ∞ a) (δ : ℝ) :
    mixed (δ • a) v x = δ • mixed a v x := by
  unfold mixed
  rw [Pi.smul_apply,map_smul,fderiv_const_smul (ha.differentiable (by simp) x),smul_apply,smul_add]

theorem mixed_correction (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (he : ContDiff ℝ ∞ e) (hu : ContDiff ℝ ∞ (U t)) (hv : ContDiff ℝ ∞ v)
    (hk : ContDiff ℝ ∞ k) (hδ : 0 < δ)
    (h₁ : Z t = δ⁻¹ • a + b + δ • e) (h₂ : W t = δ • (v+δ • k)) :
    mixed (Z t) (U t) x + mixed ((Z+U) t) (W t) x =
      δ⁻¹ • mixed a (U t) x + (mixed b (U t) x + mixed a v x) +
        δ • (mixed e (U t) x + mixed a k x + mixed (b+δ • e+U t) (v+δ • k) x) := by
  have hak : ContDiff ℝ ∞ (δ⁻¹ • a) := ha.const_smul δ⁻¹
  have hakb : ContDiff ℝ ∞ (δ⁻¹ • a + b) := hak.add hb
  have hek : ContDiff ℝ ∞ (δ • e) := he.const_smul δ
  have hkk : ContDiff ℝ ∞ (δ • k) := hk.const_smul δ
  have hf : ContDiff ℝ ∞ (b+δ • e+U t) := (hb.add (he.const_smul δ)).add hu
  have hm : ContDiff ℝ ∞ (v+δ • k) := hv.add (hk.const_smul δ)
  have hm' (f) : mixed f (δ • (v+δ • k)) x = δ • mixed f (v+δ • k) x := by
    unfold mixed
    rw [Pi.smul_apply,map_smul,fderiv_const_smul (hm.differentiable (by simp) x),smul_apply,smul_add]
  have ha' : mixed a (v+δ • k) x = mixed a v x + δ • mixed a k x := by
    unfold mixed
    rw [Pi.add_apply,map_add,Pi.smul_apply,map_smul,
      fderiv_add (hv.differentiable (by simp) x) (hkk.differentiable (by simp) x),
      fderiv_const_smul (hk.differentiable (by simp) x),add_apply,smul_apply,smul_add]
    abel
  have hz : (Z+U) t = δ⁻¹ • a + (b+δ • e+U t) := by rw [Pi.add_apply,h₁]; abel
  rw [hz,h₁,h₂,hm',mixed_add_left hakb hek,
    mixed_add_left hak hb,mixed_scale_left ha,mixed_scale_left he,
    mixed_add_left hak hf,mixed_scale_left ha,smul_add δ,
    smul_inv_smul₀ hδ.ne',ha']
  simp only [smul_add]
  abel

def outerError (D : Domain d) (δ : ℝ) (R : Point d)
    (a b e u v k : Point d → Point d) (x : Point d) : Point d :=
  let X := v + δ • k
  R - D.vectorLaplace X x + mixed e u x + mixed a k x + mixed (b+δ • e+u) X x +
    δ • fderiv ℝ X x (X x)

theorem pointNS_expansion (hZ : ContDiff ℝ ∞ Z.uncurry) (hU : ContDiff ℝ ∞ U.uncurry)
    (hW : ContDiff ℝ ∞ W.uncurry) (hp : ContDiff ℝ ∞ (p t)) (hq : ContDiff ℝ ∞ (q t))
    (hπ : ContDiff ℝ ∞ (π₀ t)) (hx : x ∈ D.carrier)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (he : ContDiff ℝ ∞ e)
    (hv : ContDiff ℝ ∞ v) (hk : ContDiff ℝ ∞ k) (hδ : 0 < δ)
    (h₁ : Z t = δ⁻¹ • a + b + δ • e) (h₂ : W t = δ • (v+δ • k))
    {R : Point d} (h₃ : deriv (fun s => W s x) t = δ • R + gradient (π₀ t) x -
      (δ⁻¹ • mixed a (U t) x + (mixed b (U t) x + mixed a v x))) :
    D.pointNS (Z+U+W) (p+q-π₀) t x =
      D.pointNS Z p t x + D.pointNS U q t x + δ • outerError D δ R a b e (U t) v k x := by
  have hm := mixed_correction (x := x) ha hb he (flow_slice hU t) hv hk hδ h₁ h₂
  have hl : D.vectorLaplace (W t) x = δ • D.vectorLaplace (v+δ • k) x := by
    have hz : D.vectorLaplace 0 x = 0 := by rw [D.vectorLaplace_eq _ hx]; simp
    have h := D.vectorLaplace_smul_add (hv.add (hk.const_smul δ)).contDiffOn
      (contDiffOn_const (c := (0:Point d))) (subset_closure hx) δ
    change D.vectorLaplace (δ • (v+δ • k) + 0) x =
      δ • D.vectorLaplace (v+δ • k) x + D.vectorLaplace 0 x at h
    simpa only [h₂,hz,add_zero] using h
  have hw : D.pointNS W (-π₀) t x =
      δ • R - (δ⁻¹ • mixed a (U t) x + (mixed b (U t) x + mixed a v x)) -
      δ • D.vectorLaplace (v+δ • k) x +
      δ • δ • fderiv ℝ (v+δ • k) x ((v+δ • k) x) := by
    have hg : gradient ((-π₀) t) x = -gradient (π₀ t) x := by
      rw [Pi.neg_apply,gradient,fderiv_neg,map_neg]
      rfl
    erw [pointNS,hg,h₃,hl,h₂,fderiv_const_smul
      ((hv.add (hk.const_smul δ)).differentiable (by simp) _),smul_apply,Pi.smul_apply,map_smul]
    abel
  rw [sub_eq_add_neg,pointNS_sum (hZ.add hU) hW (hp.add hq) hπ.neg hx,
    pointNS_sum hZ hU hp hq hx,hw,eq_sub_iff_add_eq.mpr hm,outerError]
  simp only [smul_add,smul_sub]
  abel

end NavierStokes.Layers
