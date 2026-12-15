module

public import NavierStokes.Three.WallIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform order-two bound for the reflected test field -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Three

open Domain Domain.TubeWidth Linear Linear.Smoothing Strong

variable {D : Domain 3} {T : D.TubeWidth} {p q a s t h A : ℝ}
  {v : ℝ → D.VGraph} {l : D.Path} {G : Background 3}

def testField (D : Domain 3) (v : ℝ → D.VGraph) :=
  Strong.field (D.massInclusion ∘ v)

theorem field_order_two (D : Domain 3) (G : Background 3) (p q : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    ∀ {y : D.VGraph} {v : ℝ → D.VGraph} {l : D.Path}, ‖D.massInclusion y‖ = 1 →
    Solution D.massInclusion (G.reversed D a (a+7*h/8)) a (a+7*h/8) y 0 v l →
    ∀ t ∈ Ioo a (a+3*h/4), ∀ x ∈ closure D.carrier, ∀ j ∈ ({1,2} : Finset ℕ),
      ‖iteratedFDerivWithin ℝ j (testField D v)
        (Ioo a (a+7*h/8) ×ˢ closure D.carrier) (reflect a (a+7*h/8) t,x)‖ ≤
          C * (h/8)⁻¹^N := by
  obtain ⟨C,hC,N,hN⟩ := adjoint_field_bound D G (Or.inr rfl) p q 1
  obtain ⟨R,hR,M,hM⟩ := adjoint_field_bound D G (Or.inr rfl) p q 2
  refine ⟨max C R,hC.trans (le_max_left ..),max N M,?_⟩
  intro a h ha hb hh y v l hy hv t ht x hx j hj
  have hs : reflect a (a+7*h/8) t ∈ Ioo a (a+7*h/8) := by
    unfold reflect
    constructor <;> linarith [ht.1,ht.2,hh.1]
  have hk : 1 ≤ (h/8)⁻¹ := (one_le_inv₀ (by linarith [hh.1] : 0 < h/8)).mpr
    (by linarith [hh.2])
  have hp : a+h/8 ≤ reflect a (a+7*h/8) t := by unfold reflect; linarith [ht.2]
  have h₀ := zero_le_one.trans hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl
  · have he := hN hv ha (by linarith [hh.1]) (by linarith [hh.2]) (by linarith [hh.1])
      (by linarith [hh.2]) _ hs hp x hx
    rw [hy,mul_one] at he
    exact he.trans (mul_le_mul (le_max_left ..)
      (pow_le_pow_right₀ hk (le_max_left ..)) (by positivity) (zero_le_one.trans (hC.trans (le_max_left ..))))
  · have he := hM hv ha (by linarith [hh.1]) (by linarith [hh.2]) (by linarith [hh.1])
      (by linarith [hh.2]) _ hs hp x hx
    rw [hy,mul_one] at he
    exact he.trans (mul_le_mul (le_max_right ..)
      (pow_le_pow_right₀ hk (le_max_right ..)) (by positivity) (zero_le_one.trans (hC.trans (le_max_left ..))))

theorem adjoint_at (hu : ∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a s))
    (ht : t ∈ Ioo a s)
    (hb : ∀ x ∈ closure D.carrier, ∀ j ∈ ({1,2} : Finset ℕ),
      ‖iteratedFDerivWithin ℝ j (testField D v)
        (Ioo a s ×ˢ closure D.carrier) (t,x)‖ ≤ A) :
    (∀ i, ∀ᵐ x ∂D.bulk, ‖(v t).val.snd i x‖ ≤ A) ∧
    (∀ i, ∀ᵐ x ∂D.bulk, (v t).val.snd i x =
      jointD D (Ioo a s) (testField D v) (t,x) (0,axis i)) ∧
    ∀ x ∈ D.carrier ∩ T.core,
      WallGradient T x A (jointD D (Ioo a s) (testField D v) (t,x)) := by
  refine ⟨gradient_bound hu ht (fun x hx => hb x hx 1 (by simp)),?_,?_⟩
  · intro i
    filter_upwards [gradient_rep hu ht i,ae_restrict_mem D.isOpen.measurableSet] with x hx hz
    have hN : Ioo a s ×ˢ closure D.carrier ∈ 𝓝 (t,x) :=
      prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (mem_of_superset (D.isOpen.mem_nhds hz) subset_closure)
    rwa [jointD,fderivWithin_of_mem_nhds hN]
  · intro x hx
    let z : T.Sample univ := ⟨1,t,x,one_pos,le_rfl,mem_univ _,hx.1,hx.2⟩
    apply gradient_at_wall z isOpen_Ioo ht (field_smooth isOpen_Ioo hu)
      (fun _ hy => field_boundary_zero hu ht (D.VEmbed_mem (v t)) hy) _
      (fun x hx => hb x hx 2 (by simp))
    intro y hy
    have h := hb y hy 1 (by simp)
    rw [norm_iteratedFDerivWithin_one _
      (((isOpen_Ioo.uniqueDiffOn (𝕜 := ℝ)).prod D.uniqueDiffOn_closure) (t,y) ⟨ht,hy⟩)] at h
    exact h

end NavierStokes.Three
