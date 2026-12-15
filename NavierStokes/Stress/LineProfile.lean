module

public import NavierStokes.Stress.LineFactor
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (s : BoxSystem E (Fin 2))

def slab := {x : E | (s.a.axis 1).coord x ∈ Icc (s.w 1).lo (s.w 1).hi}

theorem slab_closed : IsClosed (slab s) :=
  isClosed_Icc.preimage (s.a.axis 1).coord.continuous

theorem profile_support : Supported (slab s) (profile s) := by
  apply supported_of_off (slab_closed s)
  intro x hx
  exact (s.w 1).supp.off _ fun h => hx (Ioo_subset_Icc_self h)

theorem cubic_derivative :
    s.a.d 1 (s.a.d 1 ((-1/6 : ℝ) • (s.position 1 * s.position 1 * s.position 1))) =
      -s.position 1 := by
  have he : s.a.d 1 (s.position 1) = 1 := by simpa [Axes.d] using s.position_derivative 1 1
  simp only [map_smul,s.a.d_mul,he,map_add]
  have hz : s.a.d 1 1 = 0 := s.a.d_const 1 1
  simp only [hz]
  apply Smooth.ext
  intro x
  simp only [map_smul,map_add,map_neg,map_mul,map_zero,map_one,smul_eq_mul]
  ring

theorem profile_partner :
    ∃ V : Smooth E, Supported (slab s) V ∧ s.a.d 0 V = 0 ∧
      s.a.d 1 (profile s) * s.a.d 1 (s.a.d 1 V) =
        profile s - s.a.d 1 (s.position 1 * profile s) := by
  let p := s.a.axis 1
  let w := s.w 1
  have hc : IsCompact (tsupport w.χ.val) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (w.supp.trans Ioo_subset_Icc_self)
  obtain ⟨L,hL,hχ,hs⟩ := exists_compact_between hc isOpen_Ioo w.supp
  obtain ⟨T,hT,_,ht,β,hβ,hb⟩ := Smooth.cutoff hL isOpen_Ioo hs
  let B : Smooth E := ⟨β.val ∘ p.coord,(regular β).comp p.coord.contDiff⟩
  let R := (-1/6 : ℝ) • (s.position 1 * s.position 1 * s.position 1)
  have hv : Supported (slab s) B := by
    apply supported_of_off (slab_closed s)
    intro x hx
    exact hβ.off _ fun h => hx (Ioo_subset_Icc_self (ht h))
  refine ⟨B*R,(tsupport_mul_subset_left (f := B.val) (g := R.val)).trans hv,?_,?_⟩
  · have hb0 : s.a.d 0 B = 0 := by
      apply Flat.derivative (p := s.a.axis 0)
      intro x u
      change ev (p.coord ((s.a.axis 0).replace x u)) β = ev (p.coord x) β
      rw [BoxAxis.transverse _ _ (s.transverse (show (0 : Fin 2) ≠ 1 by decide))]
    have he : s.a.d 0 (s.position 1) = 0 := by simpa [Axes.d] using s.position_derivative 1 0
    simp [R,s.a.d_mul,he,hb0]
  have he : s.a.d 1 (s.position 1) = 1 := by simpa [Axes.d] using s.position_derivative 1 1
  rw [s.a.d_mul 1 (s.position 1),he,one_mul,sub_add_cancel_left]
  apply Smooth.ext
  intro x
  simp only [map_mul (ev x),map_neg (ev x)]
  by_cases hz : p.coord x ∈ tsupport w.χ.val
  · have hr : (B*R).val =ᶠ[𝓝 x] R.val := by
      filter_upwards [p.coord.continuous.continuousAt.eventually
        (mem_interior_iff_mem_nhds.mp (hχ hz))] with y hy
      change ev (p.coord y) β * R.val y = R.val y
      rw [hb _ hy,one_mul]
    have h₁ : (s.a.d 1 (B*R)).val =ᶠ[𝓝 x] (s.a.d 1 R).val :=
      hr.fderiv.mono fun _ hy => DFunLike.congr_fun hy _
    have h₂ : ev x (s.a.d 1 (s.a.d 1 (B*R))) = ev x (-s.position 1) :=
      (DFunLike.congr_fun h₁.fderiv_eq p.vec).trans (congrArg (ev x) (cubic_derivative s))
    rw [h₂,map_neg];ring
  have ht' : (profile s).val =ᶠ[𝓝 x] (fun _ => 0) :=
    (p.coord.continuous.continuousAt.eventually
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hz)).mono
      fun _ hy => image_eq_zero_of_notMem_tsupport (f := w.χ.val) hy
  have hd : ev x (s.a.d 1 (profile s)) = 0 := by
    change fderiv ℝ (profile s).val x p.vec = 0
    rw [ht'.fderiv_eq];simp
  simp [hd]

end
end NavierStokes.Stress.Line
