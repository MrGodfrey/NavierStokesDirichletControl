module

public import NavierStokes.Products.Convection
public import NavierStokes.Stokes.NormalEquation
public import NavierStokes.Stokes.FiniteEstimate

/-!
# A regular reference interval inside any prescribed time interval

Section 9.1 for arbitrary free trajectories. The representative agrees
with the given velocity at every time in the interval. The open time
neighbourhood keeps both endpoints away from the loss of regularity.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

namespace NavierStokes.Strong

open Domain

variable {d : ℕ} {D : Domain d} {u : D.Path} {a b s t p q T : ℝ}

structure RegularWindow (D : Domain d) (u : D.Path) (p q T : ℝ) : Prop
    extends Window D u p q T where
  classical : ∃ (I : Set ℝ) (P : SpaceTime d → ℝ), IsOpen I ∧ Icc p q ⊆ I ∧
    (∀ k, SmoothOrder D k u I) ∧
    ContDiffOn ℝ ∞ (field u) (I ×ˢ closure D.carrier) ∧
    ContDiffOn ℝ ∞ P (I ×ˢ closure D.carrier) ∧
    ∀ t ∈ I, (fun x => field u (t,x)) =ᵐ[D.bulk] u t ∧
      (∀ x ∈ frontier D.carrier, field u (t,x) = 0) ∧
      ∀ x ∈ closure D.carrier, (∑ i, partialOn D i (fun y => field u (t,y) i) x) = 0 ∧
        ∀ i, deriv (fun r => field u (r,x) i) t +
          (partialOn D i (fun y => P (t,y)) x -
            ∑ j, partialOn D j (partialOn D j (fun y => field u (t,y) i)) x) +
          (∑ j, field u (t,x) j * partialOn D j (fun y => field u (t,y) i) x) = 0

theorem regular_window (hd : d = 2 ∨ d = 3) (hu : D.Free u a b)
    (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) :
    ∃ p q : ℝ, s < p ∧ p < q ∧ q < t ∧ RegularWindow D u p q b := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  obtain ⟨r,y,hs,hry,hy,_,⟨w,hw,he⟩,h,f,hf,hf'⟩ :=
    free_all_orders hd hu ha hst hb D.exists_stokesVelocityLift (D.highConvection hd)
  obtain ⟨p,hp,_,_,hr⟩ := hu.restart (ha.trans hs.le) hry (hy.le.trans hb)
  obtain ⟨q,hpq,hq⟩ := exists_between hp.2
  have hj : Icc p q ⊆ Ioo r y := fun _ hz => ⟨hp.1.trans_le hz.1,hz.2.trans_lt hq⟩
  have hv : ∀ t ∈ Ioo r y, u t ∈ D.V := by
    intro z hz
    rw [← D.range_VEmbed]
    exact ⟨w z,(he (Ioo_subset_Icc_self hz)).symm⟩
  have hw' : Window D u p q b := by
    refine ⟨hr b (right_mem_Icc.mpr ((hp.2.trans hy).le.trans hb)),fun t ht => hv t (hj ht),
      ?_,?_,(field_smooth isOpen_Ioo h).mono (prod_mono hj Subset.rfl),
      fun _ hz => field_ae h (hj hz)⟩
    · intro k
      obtain ⟨U,hU,hu⟩ := h k
      exact ⟨U,hU.mono hj,fun z hz => hu z (hj hz)⟩
    · exact (D.VEmbed.contDiff.comp_contDiffOn (hw.mono hj)).congr
        (fun _ hz => he (Ioo_subset_Icc_self (hj hz)))
  refine ⟨p,q,hs.trans hp.1,hpq,hq.trans hy,hw',Ioo r y,pressureField D f,isOpen_Ioo,hj,h,
    field_smooth isOpen_Ioo h,pressureField_smooth isOpen_Ioo hf',fun z hz =>
      ⟨field_ae h hz,fun x hx => field_boundary_zero h hz (hv z hz) hx,
        fun x hx => ⟨field_div h hz (hf.velocity z hz) (D.stokesSolve_divergence _) hx,
          fun i => hf.classical h hf' hz i hx⟩⟩⟩

end NavierStokes.Strong
