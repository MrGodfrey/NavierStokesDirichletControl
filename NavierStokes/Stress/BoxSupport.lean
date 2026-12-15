module

public import NavierStokes.Stress.BoxProjection
public import NavierStokes.Stress.SmoothRemainder

/-!
# Keeping all primitives in the same closed box

The transverse coordinates need no estimates: the whole fibre is zero
when any of them is outside its interval. The derivative and both linear
operators therefore restrict to the same space of supported fields.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Set MeasureTheory Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def supportedFields (K : Set E) : Submodule ℝ (Smooth E) where
  carrier := {f | Supported K f}
  zero_mem' := by
    change tsupport (0 : E → ℝ) ⊆ K
    simp
  add_mem' := by
    intro f g hf hg
    exact (tsupport_add f.val g.val).trans (union_subset hf hg)
  smul_mem' := by
    intro r f hf
    exact (tsupport_smul_subset_right (fun _ => r) f.val).trans hf

abbrev BoxField (K : Set E) := ↥(supportedFields K)

namespace BoxAxis

variable (p : BoxAxis E) (w : BoxWindow)

/-- K is a union of full closed coordinate segments, with all their
endpoints kept inside the same K. -/
structure Fits (K : Set E) : Prop where
  closed : IsClosed K
  inside : ∀ x ∈ K, p.coord x ∈ Icc w.lo w.hi
  segment : ∀ x ∈ K, ∀ u ∈ Icc w.lo w.hi, p.replace x u ∈ K

variable {p w} {K : Set E} {f : Smooth E}

theorem Fits.off_fibre (h : p.Fits w K) (hf : Supported K f)
    {x : E} (hx : x ∉ K) (hi : p.coord x ∈ Icc w.lo w.hi) (u : ℝ) :
    ev (p.replace x u) f = 0 := by
  apply hf.off
  intro hu
  have hin := h.segment _ hu _ hi
  rw [replace_replace, replace_self] at hin
  exact hx hin

theorem Fits.P_support (h : p.Fits w K) (hf : Supported K f) :
    Supported K (p.P w f) := by
  apply supported_of_off h.closed
  intro x hx
  by_cases hi : p.coord x ∈ Ioo w.lo w.hi
  · rw [ev_P, ev_mass]
    simp only [h.off_fibre hf hx (Ioo_subset_Icc_self hi), intervalIntegral.integral_zero, mul_zero]
  · exact p.P_off w hi f

theorem Fits.T_support (h : p.Fits w K) (hf : Supported K f) :
    Supported K (p.T w f) := by
  apply supported_of_off h.closed
  intro x hx
  by_cases hi : p.coord x ∈ Ioo w.lo w.hi
  · have hi' := Ioo_subset_Icc_self hi
    rw [ev_T]
    simp only [map_sub, h.off_fibre hf hx hi', h.off_fibre (h.P_support hf) hx hi',
      sub_zero, intervalIntegral.integral_zero]
  · apply p.T_off w hi
    intro u hu
    apply hf.off
    intro hm
    have hin := h.inside _ hm
    rw [coord_replace] at hin
    exact hu hin

/-- Closed support suffices for cancellation of the boundary terms:
the input is continuous and zero on both open exterior half-lines. -/
theorem Fits.endpoints (h : p.Fits w K) (hf : Supported K f) (x : E) :
    ev (p.replace x w.lo) f = 0 ∧ ev (p.replace x w.hi) f = 0 := by
  let F := fun u => ev (p.replace x u) f
  have outside (u : ℝ) (hu : u ∉ Icc w.lo w.hi) : F u = 0 := by
    apply hf.off
    intro hm
    have hin := h.inside _ hm
    rw [coord_replace] at hin
    exact hu hin
  have left : EqOn F (fun _ => 0) (Iio w.lo) :=
    fun u hu => outside u (fun hm => (show u < w.lo from hu).not_ge hm.1)
  have right : EqOn F (fun _ => 0) (Ioi w.hi) :=
    fun u hu => outside u (fun hm => (show w.hi < u from hu).not_ge hm.2)
  exact ⟨left.closure (p.fibre_cont f x) continuous_const (by simp),
    right.closure (p.fibre_cont f x) continuous_const (by simp)⟩

theorem Fits.mass_D_zero (h : p.Fits w K) (hf : Supported K f) :
    p.mass w.lo w.hi (D p.vec f) = 0 := by
  apply Smooth.ext
  intro x
  rw [p.mass_D, (h.endpoints hf x).1, (h.endpoints hf x).2, sub_zero, map_zero]

theorem Fits.T_D (h : p.Fits w K) (hf : Supported K f) : p.T w (D p.vec f) = f := by
  have hz : p.P w (D p.vec f) = 0 := by rw [P_apply, h.mass_D_zero hf, mul_zero]
  apply Smooth.ext
  intro x
  rw [T_apply, hz, sub_zero, ev_primitive]
  change ev x (p.mass w.lo (p.coord x) (D p.vec f)) = _
  rw [p.mass_D, replace_self, (h.endpoints hf x).1, sub_zero]

def restrictedD (p : BoxAxis E) (K : Set E) : BoxField K →ₗ[ℝ] BoxField K :=
  (D p.vec).restrict fun f hf => Supported.D (f := f) hf _

def Fits.projection (h : p.Fits w K) : BoxField K →ₗ[ℝ] BoxField K :=
  (p.P w).restrict fun f hf => h.P_support (f := f) hf

def Fits.primitive (h : p.Fits w K) : BoxField K →ₗ[ℝ] BoxField K :=
  (p.T w).restrict fun f hf => h.T_support (f := f) hf

theorem Fits.fundamental (h : p.Fits w K) (f : BoxField K) :
    p.restrictedD K (h.primitive f) = f - h.projection f :=
  Subtype.ext (p.D_T w f.val)

theorem Fits.primitive_D (h : p.Fits w K) (f : BoxField K) :
    h.primitive (p.restrictedD K f) = f :=
  Subtype.ext (h.T_D (f := f.val) f.property)

theorem restrictedD_comm (p q : BoxAxis E) (K : Set E) (f : BoxField K) :
    p.restrictedD K (q.restrictedD K f) = q.restrictedD K (p.restrictedD K f) :=
  Subtype.ext (D_comm p.vec q.vec f.val)

end BoxAxis

namespace Axes

variable {I : Type*} [DecidableEq I] (a : Axes E I) (w : I → BoxWindow)

/-- Closed spatial box, intersected with a transverse set such as
a closed time interval pulled back to spacetime. -/
def box (S : Set E) : Set E :=
  S ∩ ⋂ i, (a.coord i) ⁻¹' Icc (w i).lo (w i).hi

theorem mem_box {S : Set E} {x : E} :
    x ∈ a.box w S ↔ x ∈ S ∧ ∀ i, a.coord i x ∈ Icc (w i).lo (w i).hi := by
  simp only [box, mem_inter_iff, mem_iInter, mem_preimage]

theorem fits_box {S : Set E} (hS : IsClosed S)
    (ht : ∀ x ∈ S, ∀ i u, (a.axis i).replace x u ∈ S) (i : I) :
    (a.axis i).Fits (w i) (a.box w S) where
  closed := hS.inter (isClosed_iInter fun j => isClosed_Icc.preimage (a.coord j).continuous)
  inside x hx := ((a.mem_box w).mp hx).2 i
  segment := by
    intro x hx u hu
    obtain ⟨hxS, hxw⟩ := (a.mem_box w).mp hx
    refine (a.mem_box w).mpr ⟨ht x hxS i u, fun j => ?_⟩
    by_cases hij : i = j
    · subst j
      change (a.axis i).coord ((a.axis i).replace x u) ∈ _
      rw [BoxAxis.coord_replace]
      exact hu
    · have hz : a.coord j (a.axis i).vec = 0 := by
        change a.coord j (a.vec i) = 0
        simp [a.dual, hij]
      rw [(a.axis i).transverse _ hz]
      exact hxw j

end Axes
end
end NavierStokes.Stress
