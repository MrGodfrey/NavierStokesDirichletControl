module

public import NavierStokes.BoundaryDirection.FixedWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed-window conversion of a full wall drive into a normal one -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Remainder Linear Linear.Boundary.Entry Strong NormalWave Real

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {a b s t δ ε B M C κ : ℝ}
  {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {W : Window a b} {Y P : Pair d} {k n : ℕ} {H : Family S W Y.U.uncurry k B ε}
  {y : D.VGraph}

variable {Γ' : Set (Point d)}

theorem Patch.fixed_transfer (S : Patch T z Γ)
    (hw : ∀ M, WaveBounds D T (bandTone (D := D) (z := z)) 0 M)
    (hd : d = 2 ∨ d = 3) (hΓ : Γ ⊆ Γ') : MarginTransfer D Γ' Γ S.inner := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> decide⟩
  obtain ⟨N,hn,hc,_⟩ := (stokesH2 D).physical_exists hd
  obtain ⟨κ,hκ,h⟩ := rapid_wall hn hc
  obtain ⟨n,hₙ,hb⟩ := Blocks.build_fixed (ι := Band D z) T
  intro a b Y x hY hm _ hx η hη
  obtain ⟨W,hl,ε,_,B,H,P,y,hy,hP⟩ := S.slow hd hY hm (half_pos hη) n (by omega)
  have hd' (i) : (H.driver i).Bound n (max B 0) :=
    ⟨fun p => ((H.bound i).1 p).mono (le_max_left ..),
      fun p hp => ((H.bound i).2 p hp).mono (le_max_left ..)⟩
  obtain ⟨M,⟨X⟩⟩ := hb isCompact_Icc P.smooth (le_max_right ..) hd'
  obtain ⟨s,hs,M',hM,hA⟩ := hP.fixed hl X le_rfl (hw M) hκ
  obtain ⟨ρ,hρ,hsol⟩ := h hs.1 hs.2 M' hM _ (half_pos hη)
  obtain ⟨δ,hδ,⟨A⟩⟩ := hA ρ hρ
  obtain ⟨c,u,hc',hu,w,hw',he⟩ := hsol A.continuous hδ.1 hδ.2 A.smooth A.pressure
    A.div A.equation A.bounds A.tail A.scalar A.compact A.support hΓ A.wall (hx.trans A.start)
  refine ⟨c,u,hc',hu,w+y,(norm_add_le _ _).trans_lt (by linarith),?_⟩
  rw [map_add,← sub_sub]
  filter_upwards [he,A.finish,Lp.coeFn_sub (u b - D.VEmbed w) (D.VEmbed y)] with q hq hyq hsub
  rw [hsub,Pi.sub_apply,hq,hyq,sub_sub_cancel]
end NavierStokes.BoundaryDirection
