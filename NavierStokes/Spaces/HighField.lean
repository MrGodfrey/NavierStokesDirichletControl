module

public import NavierStokes.Spaces.HighOrder
public import NavierStokes.Spaces.ExtensionNormal

/-!
# Tangential derivative operators on scalar distributions

Use the smooth normal extension N. The rotated fields Nᵢeⱼ−Nⱼeᵢ and
the fields (1−|N|²)eⱼ are all tangential and will recover the Hessian
without any division by the normal extension in the interior.
-/

@[expose] public section

open Set MeasureTheory NavierStokes.Stress
open scoped RealInnerProductSpace Distributions ContDiff

noncomputable section

namespace NavierStokes.Domain.High

variable {d : ℕ} {D : Domain d} {n : ℕ} {T : Dist D}

abbrev Field (d : ℕ) := Fin d → Coeff d

def vector (a : Field d) (x : Point d) : Point d :=
  WithLp.toLp 2 fun i => (a i).val x

theorem vector_smooth (a : Field d) : ContDiff ℝ ∞ (vector a) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  exact L.contDiff.comp (contDiff_pi.mpr (fun i => Smooth.regular (a i)))

def Tangent (D : Domain d) (a : Field d) : Prop :=
  ∀ x ∈ frontier D.carrier, (∑ i, Smooth.ev x (a i) * D.normal x i) = 0

theorem Tangent.inner {a : Field d} (ha : Tangent D a) :
    ∀ x ∈ frontier D.carrier, ⟪D.normal x,vector a x⟫ = 0 := by
  intro x hx
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  exact ha x hx

def act (a : Field d) (T : Dist D) : Dist D :=
  ∑ i, mul (a i) (deriv i T)

theorem act_ofH1 (a : Field d) (u : D.ScalarH1) {v : D.Bulk ℝ}
    (hv : D.HasXderiv (vector a) u v) :
    act a (ofL2 D u.val.fst) = ofL2 D v := by
  simp only [act,deriv_ofH1,mul_ofL2,← map_sum]
  apply congrArg (ofL2 D)
  apply Lp.ext
  refine (Lp.coeFn_finsetSum _ _).trans (Filter.EventuallyEq.trans ?_ hv.symm)
  filter_upwards [ae_all_iff.mpr (fun i => coeffL2_ae (a i) (u.val.snd i))] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

theorem act_sub (a b : Field d) (T : Dist D) :
    act (a-b) T = act a T - act b T := by
  simp only [act,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem mul_zero (T : Dist D) : mul 0 T = 0 := by
  ext φ
  rw [mul_apply,show testMul 0 φ = 0 from TestFunction.ext fun x => zero_mul _,map_zero]
  rfl

theorem act_single (i : Fin d) (a : Coeff d) (T : Dist D) :
    act (Pi.single i a) T = mul a (deriv i T) := by
  unfold act
  rw [Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,mul_zero]
  · simp

def normal (D : Domain d) (i : Fin d) : Coeff d :=
  ⟨fun x => D.normalExtension x i,(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp D.normalExtension_smooth⟩

def rotate (D : Domain d) (i j : Fin d) : Field d :=
  Pi.single j (normal D i) - Pi.single i (normal D j)

def deficit (D : Domain d) : Coeff d := 1 - ∑ i, normal D i * normal D i

theorem normal_ev {x : Point d} (hx : x ∈ frontier D.carrier) (i : Fin d) :
    Smooth.ev x (normal D i) = D.normal x i :=
  congrArg (fun u : Point d => u i) (D.normalExtension_eq hx)

private theorem single_sum (D : Domain d) (i : Fin d) (a : Coeff d) (x : Point d) :
    (∑ j, Smooth.ev x ((Pi.single i a : Field d) j) * D.normal x j) = Smooth.ev x a * D.normal x i := by
  rw [Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem rotate_tangent (D : Domain d) (i j : Fin d) : Tangent D (rotate D i j) := by
  intro x hx
  simp only [rotate,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib,single_sum,
    normal_ev hx,mul_comm (D.normal x i),sub_self]

theorem deficit_tangent (D : Domain d) (i : Fin d) :
    Tangent D (Pi.single i (deficit D)) := by
  intro x hx
  have he : ∑ j, D.normal x j * D.normal x j = 1 := by
    have h : ∑ j, D.normal x j * D.normal x j = ⟪D.normal x,D.normal x⟫ := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply,conj_trivial]
    rw [h,real_inner_self_eq_norm_sq,D.normal_unit hx,one_pow]
  simp only [single_sum,deficit,map_sub,map_one,map_sum,map_mul,normal_ev hx,he,
    sub_self,zero_mul]

end NavierStokes.Domain.High
