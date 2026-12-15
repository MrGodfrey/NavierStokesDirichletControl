module

public import NavierStokes.Strong.Reference
public import NavierStokes.Linear.Existence
import Mathlib.Tactic.Linarith

/-! # Exact difference equation along a reference trajectory -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

variable {B C : ℝ → D.VGraph →L[ℝ] D.Velocity} {u : ℝ → D.VGraph} {e l : ℝ → D.Velocity}
    {r : ℝ} {A : LinearFlow (V := D.VGraph) (H := D.Velocity) D.VEmbed a b} {R : Response A N}


/-- The mass correction is included since the Stokes form is the H¹ inner product. -/
def Linearizes {D : Domain n} (hd : n = 2 ∨ n = 3)
    (B : ℝ → D.VGraph →L[ℝ] D.Velocity) (u : ℝ → D.VGraph) (a b : ℝ) : Prop :=
  ∀ᵐ t ∂timeMeasure a b, ∀ y z : D.VGraph, ⟪D.VEmbed z,B t y⟫ =
    ⟪D.VEmbed z,D.VEmbed y⟫ - D.trilinear hd (u t) y z - D.trilinear hd y (u t) z

set_option maxHeartbeats 600000

theorem Solution.stokes (h : Solution D.VEmbed N a b x f w d g) :
    Stokes.StrongSolution D.VEmbed a b x (d+g) w d := by
  refine ⟨h.initial,h.continuous,h.rate,h.primitive,?_⟩
  filter_upwards [h.adjoint] with t ht z
  rw [Pi.add_apply,inner_add_right,← ht,ContinuousLinearMap.adjoint_inner_right,add_comm]

private theorem test_difference {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (i : V →L[ℝ] H) (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (w u v : V) (f p q k : H) (B : V →L[ℝ] H)
    (hb : ∀ y z, ⟪i z,B y⟫ = ⟪i z,i y⟫ - T u y z - T y u z)
    (hp : ⟪i v,p⟫ = T w w v) (hk : ⟪i v,k⟫ = T u u v)
    (hq : ⟪i v,q⟫ = T (w-u) (w-u) v) :
    ⟪i v,f + i w - p - (i u - k)⟫ = ⟪i v,f - q + B (w-u)⟫ := by
  rw [inner_sub_right,inner_sub_right,inner_sub_right,inner_add_right,inner_add_right,
    inner_sub_right,hb,hp,hk,hq]
  simp only [map_sub,sub_apply,inner_sub_right]
  ring

/-- Any representative of the quadratic remainder on solenoidal tests suffices. -/
theorem Solution.difference {z : D.VGraph} {q : ℝ → D.Velocity}
    (h : Solution D.VEmbed N a b (x+z) f w d g)
    (k : Solution D.VEmbed N a b x 0 u e l)
    (hn : Realizes D hd N) (hb : Linearizes hd B u a b)
    (hq : ∀ᵐ t ∂timeMeasure a b, ∀ v : D.VGraph,
      ⟪D.VEmbed v,q t⟫ = D.trilinear hd (w t-u t) (w t-u t) v) :
    Linear.Solution D.VEmbed B a b z (f-q) (w-u) (d-e) := by
  have hh := h.stokes.sub k.stokes
  rw [add_sub_cancel_left] at hh
  refine ⟨hh.initial,hh.continuous,hh.rate,hh.primitive,?_⟩
  filter_upwards [hh.equation,h.equation,k.equation,h.adjoint,k.adjoint,hb,hq]
    with t he ht kt hw hu bt qt v
  rw [he v,Pi.sub_apply,Pi.add_apply,Pi.add_apply,ht,kt,Pi.zero_apply,zero_add,
    Linear.rhs,Pi.sub_apply,Pi.sub_apply]
  have hp := hn (w t) (g t) v
  have hk := hn (u t) (l t) v
  rw [hw] at hp
  rw [hu] at hk
  exact test_difference (V := D.VGraph) (H := D.Velocity) D.VEmbed (D.trilinear hd)
    (w t) (u t) v (f t) (N (w t) (g t)) (q t) (N (u t) (l t)) (B t) bt hp hk (qt v)

end NavierStokes.Strong
