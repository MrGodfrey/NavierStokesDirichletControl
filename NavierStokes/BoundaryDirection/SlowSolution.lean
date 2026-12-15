module

public import NavierStokes.BoundaryDirection.SlowBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Exact slow trajectories for the travelling-wave synthesis -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Boundary Linear.Boundary.Entry Pressure Remainder Strong

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {a b i j η : ℝ}
  {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {Y : Pair d} {W : Window a b} {k : ℕ} {B ε : ℝ}

structure SlowSolution (H : Family S W Y.U.uncurry k B ε)
    (P : Pair d) (v : D.VGraph) : Prop where
  exactAt : ∀ t ∈ Icc a b, P.ExactAt D t
  start : Y.U a =ᵐ[D.bulk] P.U a
  finish : ⇑(D.VEmbed v) =ᵐ[D.bulk] fun x => P.U b x - Y.U b x
  wall : ∀ t ∈ Icc a b, ∀ x ∈ frontier D.carrier, P.U t x = Y.U t x + H.error (t,x)

variable [NeZero d] {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

set_option maxHeartbeats 700000 in
theorem Family.solve (H : Family S W Y.U.uncurry k B ε) (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hab : a < b) (hi : i < a) (hj : b < j)
    (he : ∀ t ∈ Icc i j, Y.ExactAt D t)
    {F : NavierStokes.Force d} {hF : ContDiff ℝ ∞ F}
    (hf : ∀ t ∈ Icc i j, ∀ x ∈ D.carrier, F (t,x) = -D.pointNS (H.slow Y).U Y.p t x)
    (hc : Cancels D (H.slow Y) i j (bodySlice D hF.continuous))
    {v : ℝ → D.VGraph} {e g : D.Path}
    (hv : Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N
      ((H.slow Y).bg.forward D) i j 0 (bodySlice D hF.continuous) v e g) :
    ∃ P : Pair d, SlowSolution (Y := Y) H P (v b) := by
  obtain ⟨P,hP⟩ := correct (Z := H.slow Y) (hF := hF) hd hn ha hi hj
    (fun t ht => H.slow_solenoidal Y (he t ht)) hf hv
  have hz := zero_on hn hv hc (show a ∈ Icc i j from ⟨hi.le,(hab.trans hj).le⟩) (fun t ht =>
    (H.slow_off Y (fun h => (W.outer h).1.not_ge ht.2)).exactAt
      (he _ ⟨ht.1,ht.2.trans (hab.trans hj).le⟩))
  refine ⟨P,fun t ht => (hP t ht).1,?_,?_,?_⟩
  · have hm := (hP a (left_mem_Icc.mpr hab.le)).2.2
    rw [hz,map_zero,(H.slow_off Y (fun h => lt_irrefl a (W.outer h).1)).velocity] at hm
    filter_upwards [hm,Lp.coeFn_zero (Point d) 2 D.bulk] with x hx hx'
    exact (sub_eq_zero.mp (hx.symm.trans hx')).symm
  · have hm := (hP b (right_mem_Icc.mpr hab.le)).2.2
    rwa [(H.slow_off Y (fun h => lt_irrefl b (W.outer h).2)).velocity] at hm
  intro t ht x hx
  rw [(hP t ht).2.1 hx,← H.correction_wall t hx]
  rfl

private theorem choose_error {C L R δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    ∃ ε ∈ Ioc (0:ℝ) 1, C * (L*ε + d*(L*ε) + R*(L*ε) + L*ε*R + L*ε*(L*ε)) ≤ δ := by
  have hf : Continuous (fun ε : ℝ => C *
      (L*ε + d*(L*ε) + R*(L*ε) + L*ε*R + L*ε*(L*ε))) := by fun_prop
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), C *
      (L*ε + d*(L*ε) + R*(L*ε) + L*ε*R + L*ε*(L*ε)) < δ :=
    hf.continuousAt.eventually (gt_mem_nhds (by simp [hδ]))
  have h' : ∀ᶠ ε in 𝓝 (0:ℝ), ε < 1 := gt_mem_nhds one_pos
  obtain ⟨ε,⟨he,he'⟩,hε⟩ := (((h.and h').filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0))).exists
  exact ⟨ε,⟨hε,he'.le⟩,he.le⟩

set_option maxHeartbeats 600000 in
theorem Patch.slow (S : Patch T z Γ) (hd : d = 2 ∨ d = 3)
    (hY : SmoothArc D S.inner a b Y) (hm : Margin D a b Y) (hη : 0 < η)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ W : Window a b, S.Localized W Y.U.uncurry ∧ ∃ ε ∈ Ioc (0:ℝ) 1, ∃ B : ℝ, ∃ H : Family S W Y.U.uncurry k B ε,
      ∃ P : Pair d, ∃ v : D.VGraph, ‖v‖ < η ∧ SlowSolution (Y := Y) H P v := by
  obtain ⟨i,hi,j,hj,he⟩ := hm
  obtain ⟨N,hn,_,ha⟩ := (stokesH2 D).physical_exists hd
  have hij := (hi.trans (hY.ordered.trans hj)).le
  obtain ⟨W,hG,hW⟩ := S.synthesis_fixed hY k
  obtain ⟨R,hR,hr⟩ := compact_jets ((isCompact_Icc (a := i) (b := j)).prod D.compact_closure)
    Y.smooth 2
  have hR' := zero_le_one.trans hR
  have hy (t) (ht : t ∈ Icc i j) : D.spatialBound 2 (Y.U t) R :=
    spatial_jets D (G := Y.U.uncurry) (t := t) Y.smooth (fun x hx => hr (t,x) ⟨ht,hx⟩)
  obtain ⟨L,hL,hl⟩ := lift_bound T (isCompact_Icc (a := i) (b := j)) 2
  obtain ⟨M,hM⟩ := slow_drift D hij (add_nonneg hR' hL)
  obtain ⟨C,_,hc⟩ := slow_load D hij
  obtain ⟨δ,hδ,hs⟩ := perturbation (V := D.VGraph) (H := D.Velocity) (i := D.massInclusion)
    D.massInclusion_compact D.massInclusion_injective hn M hη
  obtain ⟨ε,hε,hsmall⟩ := choose_error (C := C) (L := L) (R := R) hδ d
  obtain ⟨B,⟨H⟩⟩ := hW ε hε.1 hε.2
  have hp (t) (ht : t ∈ Icc i j) : SpaceTimeBound 2 (NormalWave.sectionAt H.correction) t (L*ε) :=
    mixed_jets (G := H.correction) (t := t) H.correction_smooth (fun x => hl hε.1.le H.smooth
      (fun _ hx => (H.small _ hx).lower hk) (t,x) ht)
  have hz := hM (H.slow Y) (fun t ht => H.slow_solenoidal Y (he _ ht)) (by
    intro t ht
    exact (hy t ht).add (Y.slice t).contDiffOn
      (NormalWave.section_smooth H.correction_smooth t).contDiffOn
      (((hp t ht).spatial D (NormalWave.section_smooth H.correction_smooth t)).mono
        (mul_le_of_le_one_right hL hε.2)))
  obtain ⟨F,hF,hf,hf'⟩ := load D (H.slow Y) i j
  have hε' := hε.1
  have hu := hc hF.continuous (by positivity) (M := L*ε + d*(L*ε) + R*(L*ε) + L*ε*R + L*ε*(L*ε))
    (fun t ht x hx => by
      rw [hf t ht x hx,norm_neg]
      exact H.residual Y (he _ ht) (hy _ ht) (hp _ ht) hx)
  obtain ⟨v,e,g,hv,hv'⟩ := hs hij ((H.slow Y).bg.forward_smooth D).continuous.continuousOn
    hz (hu.mono hsmall) (show ‖(0 : D.VGraph)‖ ≤ δ by simpa using hδ.le)
  obtain ⟨P,hP⟩ := H.solve (Y := Y) (hF := hF) hd hn ha hY.ordered hi hj he hf hf' hv
  exact ⟨W,hG,ε,hε,B,H,P,v b,hv' b ⟨(hi.trans hY.ordered).le,hj.le⟩,hP⟩

end NavierStokes.BoundaryDirection
