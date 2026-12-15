module

public import NavierStokes.Potential.MotionForce
public import NavierStokes.Potential.Synthesis

/-! # The reference trace is a compactly timed tangential gradient -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)} {M : D.ReturnMotion B C K}
  {w₀ w : Point d → Point d}

theorem SmoothSolenoidal.add (h₀ : D.SmoothSolenoidal w₀) (h : D.SmoothSolenoidal w) :
    D.SmoothSolenoidal (w₀+w) := by
  have hz : D.SmoothSolenoidal 0 := IsPotential.zero (B := ∅) |>.solenoidal
  simpa using (h₀.sub (hz.sub h))

theorem SmoothSolenoidal.smul (h : D.SmoothSolenoidal w) (a : ℝ) :
    D.SmoothSolenoidal (a • w) := by
  refine ⟨h.smooth.const_smul a,?_⟩
  intro x hx
  have hd (i : Fin d) : DifferentiableAt ℝ (fun y => w y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ (closure_diff_at h.smooth hx)
  change ∑ i, fderiv ℝ (a • (fun y => w y i)) x (axis i) = 0
  simp_rw [fun i => fderiv_const_smul (hd i) a,smul_apply]
  rw [← Finset.smul_sum,h.div x hx,smul_zero]

namespace ReturnMotion.Material

variable [NeZero d] (P : M.Material w₀ w) {φ : ℝ → Point d → ℝ}
  {x : Point d} {ε : ℝ}

def surfacePotential (φ : ℝ → Point d → ℝ) (ε t : ℝ) :=
  ε⁻¹ • φ (t/ε) + (-1:ℝ) • P.q (t/ε)

def components (ε : ℝ) : WallComponents d := fun i t x => P.reference ε t x i

theorem reference_solenoidal (hK : K ⊆ D.carrier) (hz : EqOn w₀ 0 (frontier D.carrier))
    (ε t : ℝ) : D.SmoothSolenoidal (P.reference ε t) :=
  ((M.generated.spatial _).solenoidal.smul _).add (P.v_solenoidal hK hz _)

theorem reference_initial (h₀ : D.SmoothSolenoidal w₀) (ε : ℝ) :
    EqOn (P.reference ε 0) w₀ (closure D.carrier) := by
  have hu : M.U 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (M.support h).1.false
  rw [reference,zero_div,hu,smul_zero,zero_add]
  exact (P.v_initial h₀ le_rfl).self_of_nhds

theorem reference_final (h₀ : D.SmoothSolenoidal w₀) (h : D.SmoothSolenoidal w)
    (hε : 0 < ε) : EqOn (P.reference ε ε) (w₀-w) (closure D.carrier) := by
  have hu : M.U 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (M.support h).2.false
  rw [reference,div_self hε.ne',hu,smul_zero,zero_add]
  exact (P.v_final h₀ h le_rfl).self_of_nhds

theorem surfacePotential_smooth (hφ : D.TimePotential B M.U φ) (ε : ℝ) :
    D.ScalarFamily (P.surfacePotential φ ε) := by
  have ht : ContDiff ℝ ∞ (fun z : SpaceTime d => (z.1/ε,z.2)) :=
    (contDiff_fst.div_const ε).prodMk contDiff_snd
  exact ((hφ.smooth.const_smul ε⁻¹).add
    (P.q_smooth.smooth.const_smul (-1:ℝ))).comp ht.contDiffOn (fun _ hp => ⟨mem_univ _,hp.2⟩)

theorem surfacePotential_support (hp : tsupport φ ⊆ Ioo 0 1)
    (h₀ : D.SmoothSolenoidal w₀) (h : D.SmoothSolenoidal w) (hε : 0 < ε) :
    tsupport (P.surfacePotential φ ε) ⊆ Ioo 0 ε := by
  let F := ε⁻¹ • φ + (-1:ℝ) • P.q
  have hs : tsupport F ⊆ Ioo 0 1 := (tsupport_add _ _).trans
    (union_subset ((tsupport_smul_subset_right (fun _ => ε⁻¹) φ).trans hp)
      ((tsupport_smul_subset_right (fun _ => (-1:ℝ)) P.q).trans (P.q_support h₀ h)))
  intro t ht
  have hy : t/ε ∈ Ioo 0 1 := hs (tsupport_comp_subset_preimage F (continuous_id.div_const ε) ht)
  exact ⟨(div_pos_iff_of_pos_right hε).mp hy.1,(div_lt_one hε).mp hy.2⟩

theorem reference_wall (hφ : D.TimePotential B M.U φ) (hp : tsupport φ ⊆ Ioo 0 1)
    (hb : D.IsInteriorControl B) (hK : K ⊆ D.carrier) (hz : EqOn w₀ 0 (frontier D.carrier))
    (ε t : ℝ) (hx : x ∈ frontier D.carrier) (i : Fin d) :
    P.components ε i t x = D.surfaceGrad (P.surfacePotential φ ε) i t x := by
  let A : D.WallMode B (Ioo 0 1) := ⟨M.U,φ,M.generated,hφ,M.support,hp⟩
  have ha : M.U (t/ε) x i = D.wallDiff i (φ (t/ε)) x := A.trace hb _ hx i
  have hm := frontier_subset_closure hx
  have hq := P.q_smooth.spatial (t/ε)
  have hf := hφ.spatial (t/ε)
  change ε⁻¹ * M.U (t/ε) x i + P.v (t/ε) x i = D.wallDiff i (P.surfacePotential φ ε t) x
  rw [surfacePotential,wallDiff_add (u := ε⁻¹ • φ (t/ε)) (v := (-1:ℝ) • P.q (t/ε))
    (hf.const_smul ε⁻¹) (hq.const_smul (-1:ℝ)) hm,
    wallDiff_smul hf hm,wallDiff_smul hq hm,neg_one_mul,ha,P.v_wall hK hz _ hx]
  rfl

theorem components_smooth (ε : ℝ) (i : Fin d) : D.ScalarFamily (P.components ε i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (P.reference_smooth ε)

theorem synthesize (hd : d < 5) (hφ : D.TimePotential B M.U φ) (hp : tsupport φ ⊆ Ioo 0 1)
    (hb : D.IsInteriorControl B) (hK : K ⊆ D.carrier) (hz : EqOn w₀ 0 (frontier D.carrier))
    (h₀ : D.SmoothSolenoidal w₀) (h : D.SmoothSolenoidal w) (hε : 0 < ε)
    (k j : ℕ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ A : D.SlipFamily B (Ioo 0 ε) κ,
      D.WallClose (Icc 0 ε) k j ρ A.mean (P.components ε) := by
  have hq := P.surfacePotential_smooth hφ ε
  obtain ⟨A,hA⟩ := synthesis hd hb hε hq (P.surfacePotential_support hp h₀ h hε) k j hρ hκ
  have hm : D.WallClose (Icc 0 ε) k j ρ (D.surfaceGrad (P.surfacePotential φ ε)) A.mean := by
    intro i l hl m hj t ht
    rw [dist_comm]
    exact hA i l hl m hj t ht
  have he := hm.trace_congr (fun i => hq.diff i) (P.components_smooth ε)
    (fun i t _ hx => (P.reference_wall hφ hp hb hK hz ε t hx i).symm)
  refine ⟨A,fun i l hl m hj t ht => ?_⟩
  rw [dist_comm]
  exact he i l hl m hj t ht

end ReturnMotion.Material

end NavierStokes.Domain
