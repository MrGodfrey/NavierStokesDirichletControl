module

public import NavierStokes.Stress.LinePressure
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A scalar field independent of the chosen coordinate. -/
def Flat (p : BoxAxis E) (f : Smooth E) :=
  ∀ x u, ev (p.replace x u) f = ev x f

theorem Flat.derivative {p : BoxAxis E} {f : Smooth E} (h : Flat p f) :
    D p.vec f = 0 := by
  apply Smooth.ext
  intro x
  have he := p.fibre_deriv f x (p.coord x)
  unfold Flat at h
  rw [map_zero]
  simp only [p.replace_self,h] at he
  exact he.unique (hasDerivAt_const _ _)

variable (s : BoxSystem E (Fin 2))

def horizontal (g : Smooth E) :=
  -((s.a.axis 0).primitive (s.w 0).lo (s.integrate 1 g))

theorem horizontal_flat (g : Smooth E) : Flat (s.a.axis 1) (horizontal s g) := by
  intro x u
  have h := s.transverse (show (0 : Fin 2) ≠ 1 by decide)
  have h' := s.transverse (show (1 : Fin 2) ≠ 0 by decide)
  simp only [horizontal,map_neg,BoxAxis.ev_primitive,BoxAxis.transverse _ _ h',
    BoxAxis.replace_comm _ _ h h',BoxSystem.integrate,BoxAxis.mass_replace]

def profile := (s.a.axis 1).bump (s.w 1)

theorem profile_flat : Flat (s.a.axis 0) (profile s) := by
  intro x u
  simp only [profile,BoxAxis.ev_bump,BoxAxis.transverse _ _
    (s.transverse (show (0 : Fin 2) ≠ 1 by decide))]

theorem horizontal_derivative (g : Smooth E) :
    s.a.d 0 (horizontal s g * profile s) = -(s.a.axis 1).P (s.w 1) g := by
  have hz : s.a.d 0 (profile s) = 0 := (profile_flat s).derivative
  rw [s.a.d_mul,hz,mul_zero,add_zero,horizontal,map_neg,BoxAxis.P_apply]
  change -(D (s.a.axis 0).vec ((s.a.axis 0).primitive _ _)) * profile s = _
  rw [BoxAxis.D_primitive]
  unfold BoxSystem.integrate profile
  ring

theorem factor_support {g : Smooth E} (hg : Supported s.K g) (hm : s.raw [1,0] g = 0) :
    Supported s.K (horizontal s g * profile s) := by
  let f : BoxField s.K := ⟨g,hg⟩
  have hz : ((s.P 0 (s.P 1 f))).val = 0 := by
    rw [s.P_comm]
    change (s.project [1,0] f).val = 0
    rw [s.project_factor (by decide),show s.raw [1,0] f.val = 0 from hm,mul_zero]
  have hc : (s.a.axis 0).P (s.w 0) ((s.a.axis 1).P (s.w 1) g) = 0 := hz
  have he : horizontal s g * profile s = -(s.T 0 (s.P 1 f)).val := by
    change _ = -(s.a.axis 0).T (s.w 0) ((s.a.axis 1).P (s.w 1) g)
    rw [BoxAxis.T_apply,hc,sub_zero,mul_comm]
    apply Smooth.ext
    intro x
    simp only [profile,horizontal,map_neg,map_mul,BoxAxis.ev_primitive,BoxAxis.ev_P,
      BoxAxis.ev_bump,BoxAxis.transverse _ _ (s.transverse (show (0 : Fin 2) ≠ 1 by decide)),
      intervalIntegral.integral_const_mul,BoxSystem.integrate,mul_neg]
  rw [he]
  exact (supportedFields s.K).neg_mem (s.T 0 (s.P 1 f)).property

theorem factor {g : Smooth E} (hg : Supported s.K g) (hm : s.raw [1,0] g = 0) :
    ∃ l r, Flat (s.a.axis 1) l ∧ Supported s.K (l*profile s) ∧ Supported s.K r ∧
      g = s.a.d 1 r - s.a.d 0 (l*profile s) := by
  refine ⟨horizontal s g,(s.a.axis 1).T (s.w 1) g,horizontal_flat s g,
    factor_support s hg hm,(s.fits 1).T_support hg,?_⟩
  rw [horizontal_derivative]
  change g = D (s.a.axis 1).vec _ - _
  rw [BoxAxis.D_T];abel

end
end NavierStokes.Stress.Line
