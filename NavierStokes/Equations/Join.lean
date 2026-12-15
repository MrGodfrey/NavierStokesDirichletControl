module

public import NavierStokes.Pressure.Evolution
public import NavierStokes.Equations.Shift
public import NavierStokes.Equations.JoinClasses
public import NavierStokes.Equations.Tracking

/-!
# Concatenating controlled solutions

The equalities at the joining time are equalities in the spatial L²
space. No conditions on pressure gauges or values of wall controls
at the joining time enter the proof.
-/

@[expose] public section

namespace NavierStokes.Domain
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {D : Domain d} {a b c : ℝ} {x y : D.Velocity}
  {u v : D.Path} {f : Force d} {Γ : Set (Point d)} {g h : ℝ → D.Wall ℝ}

theorem join_momentum (hac : a ≤ c) (hcb : c ≤ b) (he : u c = v c)
    (hu : D.WeakOn u a c) (hv : D.WeakOn v c b)
    (mu : MemLp u 2 (timeMeasure a c)) (mv : MemLp v 2 (timeMeasure c b))
    (hf : Continuous f)
    (hp : ∃ p : D.Pressure a c, Momentum u f p)
    (hq : ∃ q : D.Pressure c b, Momentum v f q) :
    ∃ r : D.Pressure a b, Momentum (joinPath c u v) f r := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact Momentum.of_sides hac hcb (hu.join hv hac hcb he) (joinPath_memLp hac hcb mu mv) hf
    ⟨p,hp.congr_path joinPath_ae_left.symm⟩ ⟨q,hq.congr_path joinPath_ae_right.symm⟩

theorem LerayHopf.join (hu : D.LerayHopf x f u a c) (hv : D.LerayHopf y f v c b)
    (hac : a ≤ c) (hcb : c ≤ b) (he : u c = v c) (hf : Continuous f) :
    D.LerayHopf x f (joinPath c u v) a b := by
  obtain ⟨_,mu,_⟩ := hu.energy
  obtain ⟨_,mv,_⟩ := hv.energy
  exact hu.join_of_momentum hv hac hcb he
    (join_momentum hac hcb he hu.weak hv.weak mu.1 mv.1 hf hu.momentum hv.momentum)

theorem WeakControlled.join (hu : D.WeakControlled Γ x u a c)
    (hv : D.WeakControlled Γ y v c b) (hac : a ≤ c) (hcb : c ≤ b) (he : u c = v c) :
    D.WeakControlled Γ x (joinPath c u v) a b := by
  obtain ⟨_,mu⟩ := hu.spatial
  obtain ⟨_,mv⟩ := hv.spatial
  exact hu.join_of_momentum hv hac hcb he
    (join_momentum hac hcb he hu.weak hv.weak mu.1 mv.1 continuous_const hu.momentum hv.momentum)

theorem NormalControlled.join (hu : D.NormalControlled Γ x g u a c)
    (hv : D.NormalControlled Γ y h v c b) (hac : a ≤ c) (hcb : c ≤ b) (he : u c = v c) :
    D.NormalControlled Γ x (joinPath c g h) (joinPath c u v) a b := by
  obtain ⟨_,mu⟩ := hu.spatial
  obtain ⟨_,mv⟩ := hv.spatial
  exact hu.join_of_momentum hv hac hcb he
    (join_momentum hac hcb he hu.weak hv.weak mu.1 mv.1 continuous_const hu.momentum hv.momentum)

theorem join_terminal (hcb : c < b) (he : u c = v c)
    (hc : ContinuousWithinAt v (Icc c b) b) :
    ContinuousWithinAt (joinPath c u v) (Icc a b) b := by
  have h : Icc c b ∈ 𝓝[Icc a b] b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcb)]
      with r hr hr'
    exact ⟨le_of_lt hr',hr.2⟩
  exact (hc.congr (fun _ ht => joinPath_right_eq he ht.1)
    (joinPath_right hcb)).mono_of_mem_nhdsWithin h

theorem normalReach_composes (D : Domain d) (Γ : Set (Point d)) :
    Control.Composes (D.NormalReach Γ) := by
  rintro s t hs ht x y z ⟨g,u,hu,_,huy⟩ ⟨h,v,hv,hcv,hvz⟩
  have hvs := hv.shift s
  have hcs := TimeShift.continuousWithinAt s hcv
  rw [zero_add,add_comm t s] at hvs hcs
  have he : u s = (fun r => v (r-s)) s := huy.trans hvs.initial.symm
  have hl : s < s+t := lt_add_of_pos_right _ ht
  refine ⟨_,_,hu.join hvs hs.le hl.le he,join_terminal hl he hcs,?_⟩
  rw [joinPath_right hl,add_sub_cancel_left,hvz]

end
end NavierStokes.Domain
