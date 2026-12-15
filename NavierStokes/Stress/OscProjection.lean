module

public import NavierStokes.Stress.OscLoad
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

variable {a b : ℝ} [NeZero d] {R : Field d}

structure Projected (D : Domain d) (a b : ℝ) (R : Field d) where
  V : Field d
  q : ℝ → Point d → ℝ
  smooth : Regular V
  pressure : ContDiff ℝ ∞ (Function.uncurry q)
  time : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ t ∉ K, V t = 0
  div : ∀ t, D.SmoothSolenoidal (V t)
  tangent : ∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,V t x⟫ = 0
  split : ∀ t x, R t x = V t x + gradient (q t) x

theorem Load.pressure (h : Load D (Ioo a b) R) :
    ∃ q : ℝ → Point d → ℝ, ContDiff ℝ ∞ (Function.uncurry q) ∧
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ t ∉ K, R t = 0 ∧ q t = 0) ∧
      ∀ t, EqOn (D.lerayPressure (R t)) (q t) (closure D.carrier) := by
  obtain ⟨K,hK,hs,hz⟩ := h.time
  obtain ⟨T,hT,hkt,ht,χ,hχ,h1⟩ := Smooth.cutoff hK isOpen_Ioo hs
  have hr : ContDiff ℝ ∞ (Function.uncurry R) := h.smooth
  have hu := D.lerayPressure_joint (G := R) hr.contDiffOn
  obtain ⟨p,hp,_,he⟩ := D.extend_cylinder (a := a) (b := b)
    (hu.smooth.mono (prod_mono (subset_univ _) (Subset.refl _)))
  let q := fun t x => ev t χ * p (t,x)
  have hq : ContDiff ℝ ∞ (Function.uncurry q) := ((regular χ).comp contDiff_fst).mul hp
  refine ⟨q,hq,⟨T,hT,ht,?_⟩,?_⟩
  · intro t hti
    exact ⟨hz _ (mt (@hkt t) hti),funext fun x => by simp [q,hχ.off t hti]⟩
  intro t x hx
  by_cases hk : t ∈ K
  · rw [show q t x = ev t χ * p (t,x) from rfl,h1 _ hk,one_mul]
    exact @he (t,x) ⟨Ioo_subset_Icc_self (hs hk),hx⟩
  have hz' : D.lerayPressure (R t) = 0 := by
    rw [hz t hk]
    exact D.lerayPressure_zero contDiff_zero_fun.contDiffOn (fun x _ => by simp)
  change _ = ev t χ * p (t,x)
  rw [hz',Pi.zero_apply]
  by_cases ht' : t ∈ T
  · have h0 : D.lerayPressure (R t) x = p (t,x) :=
      @he (t,x) ⟨Ioo_subset_Icc_self (ht ht'),hx⟩
    rw [← h0,hz',Pi.zero_apply,mul_zero]
  rw [hχ.off t ht',zero_mul]

theorem Load.project (h : Load D (Ioo a b) R) : Nonempty (Projected D a b R) := by
  obtain ⟨q,hq,⟨T,hT,hs,hz⟩,he⟩ := h.pressure
  let V := fun t => R t - gradient (q t)
  have hr : ContDiff ℝ ∞ (Function.uncurry R) := h.smooth
  have hv : Regular V := hr.sub
    ((InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp (spatial_smooth hq))
  have hm (t) : EqOn (V t) (D.lerayVelocity (R t)) (closure D.carrier) := by
    intro x hx
    have hd : ContDiff ℝ ∞ (q t) := hq.comp (f := fun y => (t,y)) (contDiff_const.prodMk contDiff_id)
    rw [D.lerayVelocity_eq _ hx,gradientWithin,fderivWithin_congr' (he t) hx,
      fderivWithin_eq_fderiv (D.uniqueDiffOn_closure _ hx) (hd.differentiable (by simp) x)]
    rfl
  refine ⟨⟨V,q,hv,hq,⟨T,hT,hs,?_⟩,?_,?_,?_⟩⟩
  · intro t ht
    funext x
    simp [V,(hz t ht).1,(hz t ht).2,gradient]
  · intro t
    refine ⟨(hv.slice t).contDiffOn,?_⟩
    intro x hx
    rw [← (D.lerayVelocity_solenoidal (h.smooth.slice t).contDiffOn (h.wall t)).div x hx]
    have hw := (hm t).eventuallyEq_of_mem (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)
    apply Finset.sum_congr rfl
    intro i _
    exact DFunLike.congr_fun (EventuallyEq.fderiv_eq
      (show (fun y => V t y i) =ᶠ[𝓝 x] (fun y => D.lerayVelocity (R t) y i) from
        hw.mono fun y h => congrArg (fun v : Point d => v i) h)) _
  · intro t x hx
    rw [hm t (frontier_subset_closure hx),D.lerayVelocity_eq _ (frontier_subset_closure hx),
      show R t x = 0 from h.wall t hx,zero_sub,inner_neg_right,real_inner_comm,
      inner_gradientWithin_left,D.lerayPressure_normal (h.smooth.slice t).contDiffOn hx,neg_zero]
  intro t x
  exact (sub_add_cancel _ _).symm

end
end NavierStokes.Stress.Osc
