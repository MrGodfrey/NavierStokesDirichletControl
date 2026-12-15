module

public import NavierStokes.Strong.Work
public import NavierStokes.Strong.Uniform

/-! # Continuous physical forces and comparison to the given free path -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open Pressure
variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

variable {r : ℝ} {A : LinearFlow (V := D.VGraph) (H := D.Velocity) D.VEmbed a b}
    {R : Response A N}

/-- Actual continuous body force, restricted to this time slab. -/
def body (D : Domain n) (hf : Continuous F) (a b : ℝ) : Force D.Velocity a b :=
  ((bodySlice_memLp D hf a b).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).toLp _

theorem body_ae (D : Domain n) (hf : Continuous F) (a b : ℝ) :
    ⇑(body D hf a b) =ᵐ[timeMeasure a b] bodySlice D hf :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 650000

theorem Solver.body_solution (S : Solver R r) (hf : Continuous F)
    (hx : ‖x‖ ≤ r) (hb : ‖body D hf a b‖ ≤ r) :
    Solution D.VEmbed N a b x (bodySlice D hf) (S.velocity (x,body D hf a b))
      (S.rate (x,body D hf a b)) (S.elliptic (x,body D hf a b)) := by
  have hz : ‖(x,body D hf a b)‖ ≤ r := max_le hx hb
  have h := S.solution hz
  refine ⟨h.initial,h.continuous,h.rate,h.elliptic,h.primitive,h.adjoint,?_⟩
  filter_upwards [h.equation,body_ae D hf a b] with t ht he
  rw [← he]
  exact ht

theorem Solver.leray (S : Solver R r) (hn : Realizes D hd N)
    (hab : a < b) (hf : Continuous F) (hx : ‖x‖ ≤ r) (hb : ‖body D hf a b‖ ≤ r) :
    D.LerayHopf (D.VEmbed x) F (D.VEmbed ∘ S.velocity (x,body D hf a b)) a b :=
  (S.body_solution hf hx hb).leray hn hab

theorem body_stability (D : Domain n) (hd : n = 2 ∨ n = 3) (hr : 0 ≤ r) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ}, a < b → b-a < T →
      ∀ {F : NavierStokes.Force n} (hf : Continuous F) {u : D.Path} {x z : D.VGraph},
        D.Free u a b → D.VEmbed x = u a → ‖x‖ ≤ r → ‖x+z‖ ≤ r → ‖body D hf a b‖ ≤ r →
        ∃ v : D.Path, D.LerayHopf (u a + D.VEmbed z) F v a b ∧
          ∃ y : ℝ → D.VGraph, ContinuousOn y (Icc a b) ∧ y a = z ∧
            ∀ t ∈ Icc a b, v t = u t + D.VEmbed (y t) ∧
              ‖y t‖ ≤ 4 * max ‖z‖ ‖body D hf a b‖ := by
  obtain ⟨N,_,hn,_,T,hT,ht⟩ := short_solver D hd hr
  refine ⟨T,hT,fun {a b} hab hlen {F} hf {u x z} hu hx hxr hz hb => ?_⟩
  obtain ⟨R,⟨S⟩⟩ := ht hab.le hlen
  have h := S.free_solution hxr
  have k := S.body_solution hf hz hb
  have he := h.eq_free hn hu hx
  have hl := k.leray hn hab
  rw [map_add,hx] at hl
  refine ⟨_,hl,_,k.continuous.sub h.continuous,?_,fun t ht => ⟨?_,?_⟩⟩
  · rw [Pi.sub_apply,k.initial,h.initial,add_sub_cancel_left]
  · rw [he ht,Pi.sub_apply,map_sub,add_sub_cancel]
    rfl
  · have h₁ : ‖(x + z,body D hf a b)‖ ≤ r := max_le hz hb
    have h₂ : ‖(x,(0 : Force D.Velocity a b))‖ ≤ r := max_le hxr (norm_zero.trans_le hr)
    simpa only [Pi.sub_apply,Prod.mk_sub_mk,add_sub_cancel_left,sub_zero,Prod.norm_def] using
      S.velocity_stability h₁ h₂ t

end NavierStokes.Strong
