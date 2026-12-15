module

public import NavierStokes.Control.VectorEquation
public import NavierStokes.Spaces.Whitney

/-!
# Transport of the classical equations by ambient extension

Equality of representatives throughout a closed cylinder determines
the space and time derivatives at interior points, including the
second spatial derivatives in the Stokes Laplacian.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {r s t : ℝ} {x : Point d}
    {U V : ℝ → Point d → Point d} {p q : ℝ → Point d → ℝ}

theorem pointNS_congr_cylinder
    (hU : ∀ t ∈ Icc r s, EqOn (U t) (V t) (closure D.carrier))
    (hp : ∀ t ∈ Icc r s, EqOn (p t) (q t) (closure D.carrier))
    (ht : t ∈ Ioo r s) (hx : x ∈ D.carrier) :
    D.pointNS U p t x = D.pointNS V q t x ∧ Piola.div (U t) x = Piola.div (V t) x := by
  have hn := mem_of_superset (D.isOpen.mem_nhds hx) subset_closure
  have hu := hU t (Ioo_subset_Icc_self ht)
  have hv := hp t (Ioo_subset_Icc_self ht)
  have he := hu.eventuallyEq_of_mem hn
  have hg := hv.eventuallyEq_of_mem hn
  have hder : (fun τ => U τ x) =ᶠ[𝓝 t] fun τ => V τ x :=
    eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ h => hU _ h (subset_closure hx)
  have hLap : D.vectorLaplace (U t) x = D.vectorLaplace (V t) x := by
    rw [D.vectorLaplace_eq _ hx,D.vectorLaplace_eq _ hx]
    apply Finset.sum_congr rfl
    intro i _
    have he' : (fun y => fderiv ℝ (U t) y (axis i)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ (V t) y (axis i) := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      rw [(hu.eventuallyEq_of_mem (mem_of_superset (D.isOpen.mem_nhds hy)
        subset_closure)).fderiv_eq]
    exact DFunLike.congr_fun (he'.fderiv_eq (𝕜 := ℝ)) _
  simp only [pointNS,hder.deriv_eq,hLap,he.fderiv_eq,he.eq_of_nhds,
    gradient,hg.fderiv_eq,Piola.div,and_self]

/-- A smooth velocity and pressure on a closed spatial domain and
an open time interval admit a single pair of compactly supported
ambient representatives on any compact subinterval. -/
theorem extend_pair {a b : ℝ}
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Ioo a b ×ˢ closure D.carrier))
    (hp : ContDiffOn ℝ ∞ (Function.uncurry p) (Ioo a b ×ˢ closure D.carrier))
    (ha : a < r) (hb : s < b) :
    ∃ V : ℝ → Point d → Point d, ∃ q : ℝ → Point d → ℝ,
      ContDiff ℝ ∞ (Function.uncurry V) ∧ ContDiff ℝ ∞ (Function.uncurry q) ∧
      HasCompactSupport (Function.uncurry V) ∧ HasCompactSupport (Function.uncurry q) ∧
      ∀ t ∈ Icc r s, EqOn (U t) (V t) (closure D.carrier) ∧ EqOn (p t) (q t) (closure D.carrier) ∧
        ∀ x ∈ D.carrier, D.pointNS U p t x = D.pointNS V q t x ∧
          Piola.div (U t) x = Piola.div (V t) x := by
  obtain ⟨a',haa,hra⟩ := exists_between ha
  obtain ⟨b',hsb,hbb⟩ := exists_between hb
  have hi : Icc a' b' ⊆ Ioo a b :=
    fun _ hz => ⟨haa.trans_le hz.1,hz.2.trans_lt hbb⟩
  obtain ⟨W,hW,hc,he⟩ := D.extend_cylinder (hU.mono (prod_mono hi Subset.rfl))
  obtain ⟨P,hP,hk,hg⟩ := D.extend_cylinder (hp.mono (prod_mono hi Subset.rfl))
  let V := Function.curry W
  let q := Function.curry P
  have hu (t) (ht : t ∈ Icc a' b') : EqOn (U t) (V t) (closure D.carrier) :=
    fun x hx => he (x := (t,x)) ⟨ht,hx⟩
  have hq (t) (ht : t ∈ Icc a' b') : EqOn (p t) (q t) (closure D.carrier) :=
    fun x hx => hg (x := (t,x)) ⟨ht,hx⟩
  refine ⟨V,q,hW,hP,hc,hk,fun t ht => ?_⟩
  have ht' : t ∈ Ioo a' b' := ⟨hra.trans_le ht.1,ht.2.trans_lt hsb⟩
  exact ⟨hu t (Ioo_subset_Icc_self ht'),hq t (Ioo_subset_Icc_self ht'),
    fun _ hx => pointNS_congr_cylinder hu hq ht' hx⟩

end NavierStokes.Domain
