module

public import NavierStokes.Layers.FourierPrimitive

/-! # Uniform exponential bounds closed under heat and derivatives -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace NavierStokes.Layers

/-- A common majorant is obtained by intersecting finitely many eventual bounds. -/
def rates : Filter (ℝ × ℝ) := atTop ×ˢ 𝓝[>] 0

instance : NeBot rates := by unfold rates; infer_instance

theorem rates_large (C : ℝ) : ∀ᶠ p in rates, C ≤ p.1 :=
  tendsto_fst.eventually (eventually_ge_atTop C)

theorem rates_small {κ : ℝ} (hk : 0 < κ) : ∀ᶠ p in rates, p.2 ≤ κ :=
  tendsto_snd.eventually ((ge_mem_nhds hk).filter_mono nhdsWithin_le_nhds)

theorem rates_pos : ∀ᶠ p in rates, 0 < p.2 :=
  tendsto_snd.eventually self_mem_nhdsWithin

def major (p : ℝ × ℝ) (z : ℝ) := p.1 * Real.exp (-p.2*z)

theorem major_mono {a b : ℝ × ℝ} {z : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a.1)
    (hh : a.1 ≤ b.1) (hk : b.2 ≤ a.2) : major a z ≤ major b z :=
  mul_le_mul hh (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk) hz))
    (Real.exp_pos _).le (ha.trans hh)

theorem major_add {a b : ℝ × ℝ} {z : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a.1)
    (hb : 0 ≤ b.1) : major a z + major b z ≤ major (a.1+b.1,min a.2 b.2) z := by
  unfold major
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) hz)) ha)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) hz)) hb)

theorem Damped.majorant {f} (h : Damped f) :
    ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧ ∀ z, 0 ≤ z → ‖f z‖ ≤ major p z := by
  induction h with
  | @basis μ h k =>
    exact ⟨(k.factorial / (μ.re/2)^k, μ.re/2),by dsimp; positivity,half_pos h,
      fun _ hz => atom_exp_bound h k hz⟩
  | add _ _ ih ik =>
    obtain ⟨a,ha,ha',he⟩ := ih
    obtain ⟨b,hb,hb',hd⟩ := ik
    exact ⟨_,add_nonneg ha hb,lt_min ha' hb',
      fun z hz => (norm_add_le _ _).trans ((add_le_add (he z hz) (hd z hz)).trans
        (major_add hz ha hb))⟩
  | scale c _ ih =>
    obtain ⟨a,ha,ha',he⟩ := ih
    refine ⟨(‖c‖*a.1,a.2),mul_nonneg (norm_nonneg _) ha,ha',fun z hz => ?_⟩
    rw [norm_mul,major,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he z hz) (norm_nonneg _)

variable {f : Profile}

theorem Cell.majorant (h : Cell f) :
    ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧ ∀ z, 0 ≤ z → ∀ θ, ‖f z θ‖ ≤ major p z := by
  induction h with
  | @basic n f h =>
    obtain ⟨p,hp,hk,he⟩ := h.majorant
    refine ⟨p,hp,hk,fun z hz θ => ?_⟩
    exact (Complex.abs_re_le_norm (f z * phase n θ)).trans
      (by simpa [phase,Complex.norm_exp] using he z hz)
  | add _ _ ih ik =>
    obtain ⟨a,ha,ha',he⟩ := ih
    obtain ⟨b,hb,hb',hd⟩ := ik
    exact ⟨_,add_nonneg ha hb,lt_min ha' hb',
      fun z hz θ => (norm_add_le _ _).trans ((add_le_add (he z hz θ) (hd z hz θ)).trans
        (major_add hz ha hb))⟩

theorem Cell.exp_bound (h : Cell f) :
    ∀ᶠ p in rates, ∀ z, 0 ≤ z → ∀ θ, ‖f z θ‖ ≤ major p z := by
  obtain ⟨a,ha,hk,he⟩ := h.majorant
  filter_upwards [rates_large a.1,rates_small hk] with p hp hq z hz θ
  exact (he z hz θ).trans (major_mono hz ha hp hq)

theorem Cell.angular (h : Cell f) : Cell (fun z => deriv (f z)) := by
  induction h with
  | @basic n f h =>
    have he (z θ) : deriv (mode n f z) θ = mode n (fun z => (n * Complex.I) * f z) z θ := by
      unfold mode
      rw [(wave_deriv n (f z) θ).deriv,mul_comm]
    rw [show (fun z => deriv (mode n f z)) = _ from funext fun z => funext (he z)]
    exact basic n (h.scale _)
  | @add f g h k ih ik =>
    have he (z θ) : deriv (fun θ => f z θ + g z θ) θ = deriv (f z) θ + deriv (g z) θ :=
      ((((h.section_trig z).smooth.differentiable (by simp)) θ).hasDerivAt.add
        (((k.section_trig z).smooth.differentiable (by simp)) θ).hasDerivAt).deriv
    rw [show (fun z => deriv (fun θ => f z θ + g z θ)) = _ from
      funext fun z => funext (he z)]
    exact ih.add ik

theorem Cell.heat_mem (h : Cell f) : Cell (heat f) :=
  h.angular.sub h.dz_mem.dz_mem

end NavierStokes.Layers
