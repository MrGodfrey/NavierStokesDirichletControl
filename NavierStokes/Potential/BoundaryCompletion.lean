module

public import NavierStokes.Potential.BoundaryRunge
public import NavierStokes.Spaces.InwardFlow

/-!
# The completion contains all traces smooth up to the wall

Push the whole closure into the interior, then extend the resulting
function by a cutoff. The parameter and the closed domain together
form a set of unique differentiation, including parameter zero.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Distributions

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} {D : Domain d} {F : ℝ → Point d → ℝ} {r : ℝ}

theorem wallDiff_family (hr : 0 < r)
    (h : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 r ×ˢ closure D.carrier)) (i : Fin d) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point d => D.wallDiff i (F p.1) p.2)
      (Icc 0 r ×ˢ closure D.carrier) := by
  have hu := (uniqueDiffOn_Icc hr).prod D.uniqueDiffOn_closure
  have hs := (h.fderivWithin hu (by simp : ∞ + 1 ≤ ∞)).clm_apply
    ((contDiffOn_const (c := (0 : ℝ))).prodMk
      ((D.wallAxis_smooth i).contDiffOn.comp contDiffOn_snd (fun _ hx => hx.2)))
  apply hs.congr
  rintro ⟨t,x⟩ hx
  have hd : HasFDerivAt (fun y : Point d => (t,y))
      (ContinuousLinearMap.inr ℝ ℝ (Point d)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) (x := x))
  have he := ((h.differentiableOn (by simp) (t,x) hx).hasFDerivWithinAt.comp x
    hd.hasFDerivWithinAt (s := closure D.carrier) (fun _ hy => ⟨hx.1,hy⟩)).fderivWithin
      (D.uniqueDiffOn_closure x hx.2)
  change fderivWithin ℝ (F t) (closure D.carrier) x = _ at he
  rw [wallDiff,he]
  rfl

theorem wallWord_family (hr : 0 < r)
    (h : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 r ×ˢ closure D.carrier)) (l : List (Fin d)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point d => D.wallWord l (F p.1) p.2)
      (Icc 0 r ×ˢ closure D.carrier) := by
  induction l generalizing F with
  | nil => exact h
  | cons i l ih => exact ih (F := fun t => D.wallDiff i (F t)) (wallDiff_family hr h i)

theorem wallJets_tendsto (hr : 0 < r)
    (h : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 r ×ˢ closure D.carrier)) (k : ℕ) :
    Tendsto (fun t => D.wallJets k (F t)) (𝓝[>] 0) (𝓝 (D.wallJets k (F 0))) := by
  have hs t (ht : t ∈ Icc 0 r) : ContDiffOn ℝ ∞ (F t) (closure D.carrier) :=
    h.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht,hx⟩)
  refine tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := (isCompact_Icc.prod D.compact_closure).uniformContinuousOn_of_continuous
    (wallWord_family hr h i.val).continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hr : Iio r ∈ 𝓝 (0:ℝ)) |>.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hδ)] with t ht hu hv
  have ht' : t ∈ Icc 0 r := ⟨le_of_lt ht,le_of_lt hu⟩
  have h0 : 0 ∈ Icc (0:ℝ) r := ⟨le_rfl,hr.le⟩
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro x
  rw [wallJets_apply (hs t ht'),wallJets_apply (hs 0 h0)]
  have hx := frontier_subset_closure x.property
  exact (hd (t,x.val) ⟨ht',hx⟩ (0,x.val) ⟨h0,hx⟩ (by
    simpa [Prod.dist_eq] using (show dist t 0 < δ from hv))).le

theorem smoothWall_of_open {f : Point d → ℝ} {U : Set (Point d)}
    (hU : IsOpen U) (hs : closure D.carrier ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    D.wallJets k f ∈ D.smoothWall k := by
  obtain ⟨χ,V,hχ,_,hc,_,_,hv,he⟩ := smooth_plateau D.compact_closure hU hs
  have h : ContDiff ℝ ∞ (fun x => χ x * f x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hc hx)))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  refine ⟨_,h,wallJets_congr h.contDiffOn (hf.mono hs) ?_ k⟩
  intro x hx
  dsimp only
  rw [he x (hv (frontier_subset_closure hx)),one_mul]

theorem wallJets_mem {f : Point d → ℝ} (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) (k : ℕ) :
    D.wallJets k f ∈ D.wallCk k := by
  obtain ⟨A⟩ := D.inwardFlow_exists
  let G := fun t => f ∘ A.phi t
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (eventually_nhdsWithin_iff.mp A.eventually_mapsTo)
  have hs : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc 0 r ×ˢ closure D.carrier) := by
    have hp : ContDiff ℝ ∞ (Function.uncurry A.phi) :=
      contDiff_snd.add (contDiff_fst.smul (A.smooth.comp contDiff_snd))
    apply hf.comp hp.contDiffOn
    rintro ⟨t,x⟩ ⟨⟨ht,ht'⟩,hx⟩
    change A.phi t x ∈ _
    rcases ht.eq_or_lt with e|lt
    · change 0 = t at e
      rw [← e]
      simpa [InwardFlow.phi] using hx
    · exact subset_closure (he (show t ∈ Metric.closedBall (0:ℝ) r by
        simpa [Metric.mem_closedBall,Real.dist_eq,abs_of_pos lt] using ht') lt hx)
  have ht := wallJets_tendsto hr hs k
  have hz : G 0 = f := by funext x; simp [G,InwardFlow.phi]
  rw [hz] at ht
  refine isClosed_closure.mem_of_tendsto ht ?_
  filter_upwards [A.eventually_mapsTo] with t h
  apply subset_closure
  exact smoothWall_of_open (D.isOpen.preimage (A.phi_smooth t).continuous)
    h ((hf.mono subset_closure).comp (A.phi_smooth t).contDiffOn (fun _ hx => hx)) k

theorem wallCk_eq_controlled [NeZero d] {B : Set (Point d)} (hB : D.IsInteriorControl B) (k : ℕ) :
    D.wallCk k = (D.controlledWall B k).topologicalClosure := by
  refine le_antisymm (D.wallCk_le_controlled hB k)
    (closure_minimal ?_ (D.smoothWall k).isClosed_topologicalClosure)
  rintro _ ⟨φ,_,c,rfl⟩
  rw [D.wallTest_apply]
  exact (D.wallCk k).add_mem (wallJets_mem (D.testPotential_smooth φ).1 k)
    (wallJets_mem contDiffOn_const k)

end NavierStokes.Domain
