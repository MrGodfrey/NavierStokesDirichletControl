module

public import NavierStokes.Potential.BoundaryPower

/-!
# Elimination of a wall-supported functional

Each Laplacian of a test with zero first jet eliminates one remaining
power of the defining function. An extra power at the start keeps the
multiplier compactly supported even for noncompact ambient test data.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Potential

variable {d : ℕ} (D : Domain d) (T : (Point d → ℝ) → ℝ) {ρ : Point d → ℝ}

theorem boundary_descent
    (hr : ContDiff ℝ ∞ ρ) (hcr : HasCompactSupport ρ)
    (hwall : ∀ x ∈ frontier D.carrier, ρ x = 0 ∧ ∀ v, fderiv ℝ ρ x v = ⟪D.normal x,v⟫)
    (ha : ∀ f g : Point d → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      T (fun x => f x + g x) = T f + T g)
    (hl : ∀ f g : Point d → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∀ a : ℝ, (∀ x ∈ frontier D.carrier, f =ᶠ[𝓝 x] a • g) → T f = a * T g)
    {q : ℕ} {L : ℝ} (hb : ∀ f : Point d → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ tsupport ρ →
      ∀ R : ℝ, 0 ≤ R → (∀ i ≤ q, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ R) → |T f| ≤ L * R)
    (hz : ∀ f : Point d → ℝ, ContDiff ℝ ∞ f →
      (∀ x ∈ frontier D.carrier, f x = 0 ∧ fderiv ℝ f x (D.normal x) = 0) → T (lap f) = 0)
    (f : Point d → ℝ) (hf : ContDiff ℝ ∞ f) : T f = 0 := by
  obtain ⟨u,hu,he⟩ := speed_inv hr
  let P (k : ℕ) := ∀ g : Point d → ℝ, ContDiff ℝ ∞ g → T (fun x => ρ x ^ k * g x) = 0
  have htop : P (q+2) := by
    intro g hg
    have h := boundary_order T hr hcr (S := frontier D.carrier) (fun x hx => (hwall x hx).1)
      hl hb (hr.mul hg) (hcr.mul_right (f' := g))
    simpa only [Pi.mul_apply,pow_succ,mul_assoc] using h
  have step (k : ℕ) (hnext : P (k+1)) : P k := by
    intro g hg
    let v := fun x => u x * g x
    have hv : ContDiff ℝ ∞ v := hu.mul hg
    have hzero := hz (fun x => ρ x ^ (k+2) * v x) ((hr.pow _).mul hv) (by
      intro x hx
      have hr0 := (hwall x hx).1
      refine ⟨by simp [hr0],?_⟩
      change dir _ _ _ = _
      rw [dir_pow _ hr hv (k+1)]
      simp [hr0])
    obtain ⟨b,hb',hpow⟩ := lap_pow hr hv k
    let a := ((k : ℝ)+1) * (k+2)
    let F := fun x => a * (ρ x ^ k * (speed ρ x * v x))
    have hF : ContDiff ℝ ∞ F := contDiff_const.mul
      ((hr.pow _).mul ((speed_smooth hr).mul hv))
    rw [hpow,ha F _ hF ((hr.pow (k+1)).mul hb'),hnext b hb',add_zero] at hzero
    have hloc := hl F (fun x => ρ x ^ k * g x) hF ((hr.pow _).mul hg) a (by
      intro x hx
      filter_upwards [he x (speed_wall D hx (hwall x hx).2)] with y hy
      simp only [F,v,Pi.smul_apply,smul_eq_mul,← mul_assoc (speed ρ y),hy,one_mul])
    exact (mul_eq_zero.mp (hloc.symm.trans hzero)).resolve_left (by unfold a; positivity)
  have all (k : ℕ) : P k → P 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (step k h)
  simpa using all _ htop f hf

/-- An ambient trace can be realized with homogeneous Neumann data. -/
theorem wall_neumann_extension {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : Point d → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f (frontier D.carrier) ∧
      ∀ x ∈ frontier D.carrier, fderiv ℝ g x (D.normal x) = 0 := by
  obtain ⟨r,hr,_,he⟩ := D.radius_exists
  let a := fun x => fderiv ℝ f x (D.normalExtension x)
  have ha : ContDiff ℝ ∞ a := (hf.fderiv_right (by simp)).clm_apply D.normalExtension_smooth
  refine ⟨fun x => f x - r x * a x,hf.sub (hr.mul ha),fun x hx => ?_,fun x hx => ?_⟩
  · simp [(he x hx).1]
  · rw [fderiv_fun_sub (hf.differentiable (by simp) x)
        ((hr.mul ha).differentiable (by simp) x),
      fderiv_fun_mul (hr.differentiable (by simp) x) (ha.differentiable (by simp) x)]
    simp [a,D.normalExtension_eq hx,(he x hx).1,(he x hx).2,
      D.normal_unit hx]

end NavierStokes.Potential
