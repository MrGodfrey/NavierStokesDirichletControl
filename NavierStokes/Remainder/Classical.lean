module

public import NavierStokes.Remainder.SmoothSlice
public import NavierStokes.Remainder.SlowLoad
public import NavierStokes.Strong.Convection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Turning a smooth no-slip approximate solution into the strong graph formulation -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

variable {p : ℝ → Point d → ℝ} {f : D.Path} {z : D.VGraph} {q l : D.Velocity}

theorem advected (hn : Advects D N) (hv : D.Represents v.val W)
    (hq : D.VAdjoint q = v) (z : D.VGraph) :
    ⇑(N z q) =ᵐ[D.bulk] fun x => fderiv ℝ W x (D.VEmbed z x) := by
  have h := hn z q
  rw [hq] at h
  filter_upwards [h,ae_all_iff.mpr hv.2.2] with x hx hh
  rw [hx]
  conv_rhs => rw [← sum_axis (D.VEmbed z x),map_sum]
  simp only [hh,map_smul]

variable [NeZero d]

theorem forward_exact (hn : Advects D N) (ha : D.SmoothSolenoidal (G.slice t))
    (hv : D.Represents v.val (G.slice t)) (hq : D.VAdjoint q = v)
    (hz : D.VAdjoint l = z) :
    G.forward D t z = D.VEmbed z - N v l - N z q := by
  have h := hn v l
  rw [hz] at h
  apply Lp.ext
  filter_upwards [G.forward_vector ha z,advected hn hv hq z,h,hv.2.1,
    Lp.coeFn_sub (D.VEmbed z - N v l) (N z q),Lp.coeFn_sub (D.VEmbed z) (N v l)]
    with x he hg hl hu hs ht
  rw [he,hs,Pi.sub_apply,ht,Pi.sub_apply,hg,hl,D.VEmbed_apply v,hu]

def regularPath (D : Domain d) (G : Background d) (f : D.Path) (t : ℝ) :=
  D.VAdjoint (forceLoad D G f t)

namespace SmoothBalance

variable (h : SmoothBalance D G p f a b)
    (hw : ∀ t ∈ Icc a b, EqOn (G.slice t) 0 (frontier D.carrier))
include h hw

theorem rep (ht : t ∈ Icc a b) :
    D.Represents (regularPath D G f t).val (G.slice t) := by
  obtain ⟨w,he⟩ := smooth_dirichlet_graph (G.slice_smooth t)
    (h.solenoidal t ht) (hw t ht)
  rw [regularPath,elliptic_adjoint he (h.smooth t ht) (h.load ht)]
  exact he

theorem bulk (ht : t ∈ Icc a b) :
    D.VEmbed (regularPath D G f t) = bodySlice D G.smooth.continuous t :=
  Lp.ext ((h.rep hw ht).2.1.trans (bodySlice_ae D G.smooth.continuous t).symm)

theorem eq (ht : t ∈ Icc a b) (hv : D.Represents v.val (G.slice t)) :
    regularPath D G f t = v :=
  D.VEmbed_injective (Lp.ext ((h.rep hw ht).2.1.trans hv.2.1.symm))

private theorem convective (ht : t ∈ Icc a b) (hn : Advects D N) :
    N (regularPath D G f t) (forceLoad D G f t) = bodySlice D (transport_smooth G).continuous t := by
  apply Lp.ext
  refine (advected hn (h.rep hw ht) (q := forceLoad D G f t) rfl _).trans ?_
  filter_upwards [(h.rep hw ht).2.1,bodySlice_ae D (transport_smooth G).continuous t]
    with x hu hx
  rw [VEmbed_apply,hu,hx]
  rfl

set_option maxHeartbeats 500000 in
theorem solution (hn : Advects D N) (hab : a ≤ b)
    (hv : D.Represents v.val (G.slice a)) :
    Strong.Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N a b v f
      (regularPath D G f) (bodySlice D (timePartial_smooth G.smooth).continuous) (forceLoad D G f) := by
  have hc := load_continuous G h.force
  have hm : timeMeasure a b ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hc.continuousOn
  have hl : MemLp (forceLoad D G f) 2 (volume.restrict (Icc a b)) :=
    MemLp.of_bound hc.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Icc).mono hC)
  have ha := left_mem_Icc.mpr hab
  refine ⟨h.eq hw ha hv,(D.VAdjoint.continuous.comp hc).continuousOn,
    (bodySlice_memLp D (timePartial_smooth G.smooth).continuous a b).mono_measure hm,
    hl.mono_measure hm,fun t ht => ?_,
    ae_of_all _ (fun _ => rfl),?_⟩
  · rw [h.bulk hw ht,← h.eq hw ha hv,h.bulk hw ha]
    exact body_primitive D G ht.1
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := Ioo_subset_Icc_self ht
  rw [h.convective hw ht' hn,h.bulk hw ht',forceLoad]
  abel

end SmoothBalance

end NavierStokes.Remainder
