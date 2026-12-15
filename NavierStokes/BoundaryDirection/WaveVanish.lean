module

public import NavierStokes.BoundaryDirection.WaveInner

/-! # Localization of all nonlinear interactions in the collar -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {M B : ℝ} {U Z L N : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d}

private theorem outside_packet (F : SpaceTime d → Point d) (f : Layers.Profile)
    (δ t : ℝ) (hx : x ∉ T.core) : packet T F f δ (t,x) = 0 := by
  simp only [packet,TubeWidth.moving,TubeWidth.packet,TubeWidth.pulse,
    TubeWidth.mainWeight,TubeWidth.tailWeight,T.extend_zero (T.mainJet_capped _) hx,
    T.extend_zero (T.tailJet_capped _) hx,smul_zero,add_zero]

private theorem part_vanish {z : SpaceTime d} (h : N =ᶠ[𝓝 z] fun _ => 0)
    (w : SpaceTime d) : NormalOuter.part w N =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  simp [NormalOuter.part,Filter.EventuallyEq.fderiv_eq hy]

theorem interactions_vanish {z : SpaceTime d} (h : N =ᶠ[𝓝 z] fun _ => 0)
    (g : L =ᶠ[𝓝 z] fun _ => 0) : interactions U Z L N z = 0 := by
  have hh : lap N z = 0 :=
    Finset.sum_eq_zero fun i _ => (part_vanish (part_vanish h (0,axis i)) _).self_of_nhds
  simp [interactions,slow,hh,(part_vanish h (1,0)).self_of_nhds,mix,adv,h.self_of_nhds,
    g.self_of_nhds,h.fderiv_eq,g.fderiv_eq,show fderiv ℝ U z (0,0) = 0 from map_zero _,
    show fderiv ℝ Z z (0,0) = 0 from map_zero _]

theorem Blocks.collision_vanish (X : Blocks T k M B U v) (a : ι → Tone) (δ t : ℝ)
    (hx : x ∉ T.core) : X.collision a δ (t,x) = 0 := by
  have ht : ∀ᶠ z : SpaceTime d in 𝓝 (t,x), z.2 ∉ T.core :=
    continuousAt_snd (T.core_compact.isClosed.isOpen_compl.mem_nhds hx)
  apply interactions_vanish
  · filter_upwards [ht] with z hz
    simp only [nonlinear,second,third,Linked.closed,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
      outside_packet _ _ _ _ hz,smul_zero,add_zero,Finset.sum_const_zero]
  filter_upwards [ht] with z hz
  simp only [innerLayer,linear,LinearBlock.layer,LinearBlock.sublayer,LinearBlock.last,
    second,third,Linked.closed,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
    outside_packet _ _ _ _ hz,smul_zero,add_zero,Finset.sum_const_zero]

end NavierStokes.BoundaryDirection
