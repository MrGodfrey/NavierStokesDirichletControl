module

public import NavierStokes.Observability.DriftBounds

/-!
# Classical representatives of adjoint flows on the open time cylinder

Whitney extension is used solely to evaluate ambient derivatives.
The equation is transferred on the open domain and the wall values
are preserved by the extension.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Linear Strong

variable [NeZero d] {B : Background d} {w : ℝ → D.VGraph} {l t : ℝ}
    {x : Point d} {y : D.VGraph} {e : D.Path}

structure Ambient (D : Domain d) (B : Background d) (w : ℝ → D.VGraph) (l : ℝ) where
  u : ℝ → Components d
  p : ℝ → Point d → ℝ
  velocity : ∀ i, Regular (Ioo 0 l) (fun t => u t i)
  pressure : Regular (Ioo 0 l) p
  u_eq : ∀ t ∈ Ioo 0 l, ∀ x ∈ closure D.carrier, ∀ i, u t i x = Background.velocity D w (t,x) i
  p_eq : ∀ t ∈ Ioo 0 l, ∀ x ∈ closure D.carrier, p t x = B.pressure D w (t,x)

theorem ambient_exists (hd : d = 2 ∨ d = 3)
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) 0 l y 0 w e) : Nonempty (Ambient D B w l) := by
  obtain ⟨hu,hp,_⟩ := Background.smooth_solution hd hw
  obtain ⟨g,hg,he⟩ := extend_open_cylinder hu
  obtain ⟨f,hf,hf'⟩ := extend_open_cylinder hp
  refine ⟨fun t i x => g (t,x) i,fun t x => f (t,x),?_,⟨isOpen_Ioo,fun t ht x =>
    hf (t,x) ht⟩,?_,?_⟩
  · intro i
    exact ⟨isOpen_Ioo,fun t ht x =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).comp (t,x) (hg _ ht)⟩
  · intro t ht x hx i
    exact congrArg (fun v : Point d => v i) (he (x := (t,x)) ⟨ht,hx⟩).symm
  · intro t ht x hx
    exact (hf' (x := (t,x)) ⟨ht,hx⟩).symm

omit [NeZero d] in
theorem dir_eq_partialOn {f g : Point d → ℝ} (hf : EqOn f g D.carrier)
    (i : Fin d) (hx : x ∈ D.carrier) : dir i f x = partialOn D i g x := by
  rw [dir_eq_on hf hx,partialOn,fderivWithin_of_mem_nhds
    (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)]
  rfl

namespace Ambient

variable (F : Ambient D B w l)

theorem ut_eq (ht : t ∈ Ioo 0 l) (hx : x ∈ closure D.carrier) (i : Fin d) :
    componentTime F.u t i x = deriv (fun r => Background.velocity D w (r,x) i) t := by
  have he : (fun r => F.u r i x) =ᶠ[𝓝 t] fun r => Background.velocity D w (r,x) i := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using F.u_eq r hr x hx i
  exact ((F.velocity i).time ht x).deriv.symm.trans he.deriv_eq

theorem pt_eq (ht : t ∈ Ioo 0 l) (hx : x ∈ closure D.carrier) :
    dt F.p t x = deriv (fun r => B.pressure D w (r,x)) t := by
  have he : (fun r => F.p r x) =ᶠ[𝓝 t] fun r => B.pressure D w (r,x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using F.p_eq r hr x hx
  exact (F.pressure.time ht x).deriv.symm.trans he.deriv_eq

theorem du_eq (ht : t ∈ Ioo 0 l) (hx : x ∈ D.carrier) (i j : Fin d) :
    dir j (F.u t i) x = partialOn D j (fun z => Background.velocity D w (t,z) i) x :=
  dir_eq_partialOn (fun _ hz => F.u_eq t ht _ (subset_closure hz) i) j hx

variable (hd : d = 2 ∨ d = 3)
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) 0 l y 0 w e)
include hd hw

theorem physical (ht : t ∈ Ioo 0 l) :
    PhysicalMomentum D (columns B t) (F.u t) (componentTime F.u t) (F.p t) := by
  intro x hx i
  have hx' := subset_closure hx
  have hp : EqOn (F.p t) (fun z => B.pressure D w (t,z)) D.carrier :=
    fun z hz => F.p_eq t ht z (subset_closure hz)
  have hdd (j : Fin d) : dir j (dir j (F.u t i)) x =
      partialOn D j (partialOn D j (fun z => Background.velocity D w (t,z) i)) x :=
    dir_eq_partialOn (fun _ hz => F.du_eq ht hz i j) j hx
  rw [F.ut_eq ht hx',dir_eq_partialOn hp i hx,lap_sum ((F.velocity i).slice ht)]
  simp only [symDrift,hdd,F.du_eq ht hx]
  exact Background.classical hd hw ht i hx'

theorem solenoidal (ht : t ∈ Ioo 0 l) : SolenoidalOn D (F.u t) := by
  intro x hx
  simp only [F.du_eq ht hx]
  exact ((Background.smooth_solution hd hw).2.2 t ht).2.2.2 x (subset_closure hx)

theorem wall (ht : t ∈ Ioo 0 l) (i : Fin d) (hx : x ∈ frontier D.carrier) :
    F.u t i x = 0 := by
  rw [F.u_eq t ht x (frontier_subset_closure hx),((Background.smooth_solution hd hw).2.2 t ht).2.1 x hx]
  rfl

theorem ae (ht : t ∈ Ioo 0 l) :
    ∀ᵐ x ∂D.bulk, ∀ i, F.u t i x = D.massInclusion (w t) x i := by
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet,((Background.smooth_solution hd hw).2.2 t ht).1]
    with x hx he i
  exact (F.u_eq t ht x (subset_closure hx) i).trans (congrArg (fun v : Point d => v i) he)

end Ambient

end NavierStokes.Observability.Heat
