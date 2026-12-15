module

public import NavierStokes.Strong.Body
public import NavierStokes.Strong.Difference

/-! # Restarting around a strong reference on an unforced subinterval -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

variable {s t r : ℝ}

set_option maxHeartbeats 600000

theorem Solution.free_on (h : Solution D.VEmbed N a b x f w d g) (hn : Realizes D hd N)
    (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) (hf : ∀ᵐ y ∂timeMeasure s t, f y = 0) :
    D.Free (D.VEmbed ∘ w) s t := by
  have hm : timeMeasure s t ≤ timeMeasure a b :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo ha hb)
  have hr := h.stokes.restrict ha hst.le hb
  have hz : Continuous (0 : NavierStokes.Force n) := continuous_zero
  have he : Solution D.VEmbed N s t (w s) (Pressure.bodySlice D hz) w d g := by
    refine ⟨rfl,hr.continuous,hr.rate,h.elliptic.mono_measure hm,hr.primitive,
      ae_mono hm h.adjoint,?_⟩
    filter_upwards [ae_mono hm h.equation,hf] with y hy hf'
    have h0 : Pressure.bodySlice D hz y = 0 := by
      apply Lp.ext
      exact (Pressure.bodySlice_ae D hz y).trans (Lp.coeFn_zero _ _ _).symm
    rw [hy,hf',h0]
  exact he.leray hn hst

/-- On short intervals and bounded data, all strong pairs have a uniform
propagation bound after the forcing has stopped. -/
theorem free_propagation (D : Domain n) (hd : n = 2 ∨ n = 3) (hr : 0 ≤ r) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ}, a ≤ b → b-a < T →
      ∀ {u v : ℝ → D.VGraph}, D.Free (D.VEmbed ∘ u) a b → D.Free (D.VEmbed ∘ v) a b →
        ‖u a‖ ≤ r → ‖v a‖ ≤ r → ∀ t ∈ Icc a b, ‖u t-v t‖ ≤ 4 * ‖u a-v a‖ := by
  obtain ⟨T,hT,ht⟩ := free_stability D hd hr
  refine ⟨T,hT,fun {a b} hab hlen {u v} hu hv hx hy t hm => ?_⟩
  obtain ⟨w,z,_,_,hw,hz,hb⟩ := ht hab hlen hu hv rfl rfl hx hy
  rw [show u t = w t from D.VEmbed_injective (hw hm),
    show v t = z t from D.VEmbed_injective (hz hm)]
  exact hb t hm

end NavierStokes.Strong
