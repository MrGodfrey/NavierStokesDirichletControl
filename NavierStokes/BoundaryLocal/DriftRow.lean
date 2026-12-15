module

public import NavierStokes.Linear.Symmetric

/-! # A smooth family of first-order operators between consecutive Sobolev spaces -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

noncomputable section

namespace NavierStokes.Linear

open Domain Domain.High Stress Strong Pressure

variable {d : ℕ} {D : Domain d} {k : ℕ}

def RowLift (D : Domain d) (k : ℕ) (g : ℝ → D.VGraph → D.Bulk ℝ) : Prop :=
  ∃ L : ℝ → D.vectorSobolev (k+2) →L[ℝ] D.sobolev (k+1), ContDiff ℝ ∞ L ∧
    ∀ t u v, D.vectorSobolevEmbed (k+2) u = D.massInclusion v →
      D.sobolevEmbed (k+1) (L t u) = g t v

namespace RowLift

variable {g h : ℝ → D.VGraph → D.Bulk ℝ}

theorem add (hg : RowLift D k g) (hh : RowLift D k h) :
    RowLift D k (fun t v => g t v + h t v) := by
  obtain ⟨L,hL,he⟩ := hg
  obtain ⟨M,hM,hf⟩ := hh
  refine ⟨L+M,hL.add hM,fun t u v hu => ?_⟩
  rw [Pi.add_apply,add_apply,map_add,he t u v hu,hf t u v hu]

theorem neg (hg : RowLift D k g) : RowLift D k (fun t v => -g t v) := by
  obtain ⟨L,hL,he⟩ := hg
  refine ⟨-L,hL.neg,fun t u v hu => ?_⟩
  rw [Pi.neg_apply,neg_apply,map_neg,he t u v hu]

theorem sum {g : Fin d → ℝ → D.VGraph → D.Bulk ℝ} (hg : ∀ j, RowLift D k (g j)) :
    RowLift D k (fun t v => ∑ j, g j t v) := by
  choose L hL he using hg
  refine ⟨fun t => ∑ j, L j t,ContDiff.sum (f := L) (fun j _ => hL j),fun t u v hu => ?_⟩
  rw [_root_.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => he j t u v hu

variable (D) (hd : d = 2 ∨ d = 3) (k)

include hd in
theorem multiply {a : ℝ → Coeff d}
    (ha : ContDiff ℝ ∞ (fun p : SpaceTime d => (a p.1).val p.2)) (i : Fin d)
    (P : D.vectorSobolev (k+2) →L[ℝ] D.vectorSobolev (k+1))
    (Q : D.VGraph → D.Velocity)
    (hp : ∀ u v, D.vectorSobolevEmbed (k+2) u = D.massInclusion v →
      D.vectorSobolevEmbed (k+1) (P u) = Q v) :
    RowLift D k (fun t v => coeffL2 D (a t) (D.componentBulk i (Q v))) := by
  obtain ⟨F,hF⟩ := D.exists_highFlux hd k i
  let A := fun p : SpaceTime d => (a p.1).val p.2 • axis i
  have hA : ContDiff ℝ ∞ A := ha.smul contDiff_const
  let Y := bodySobolev D hA (k+2)
  let J := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ↥(D.sobolev (k+1))) i
  have hs : ContDiff ℝ ∞ (fun t => J ∘L F (Y t) ∘L P) := by
    have hf := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := D.vectorSobolev (k+2)) (F := D.vectorSobolev (k+1) →L[ℝ] D.vectorSobolev (k+1)) F
    exact contDiff_const.clm_comp ((hf.comp (bodySobolev_smooth D hA _)).clm_comp contDiff_const)
  refine ⟨_,hs,fun t u v hu => ?_⟩
  change D.sobolevEmbed (k+1) (F (Y t) (P u) i) = _
  rw [← D.component_vectorSobolevEmbed]
  have hh := hF (Y t) (P u)
  rw [show D.vectorSobolevEmbed (k+2) (Y t) = _ from bodySobolev_apply D hA (k+2) t,
    hp u v hu] at hh
  apply Lp.ext
  filter_upwards [D.componentBulk_ae i (D.vectorSobolevEmbed (k+1) (F (Y t) (P u))),hh,
    bodySlice_ae D hA.continuous t,coeffL2_ae (a t) (D.componentBulk i (Q v)),
    D.componentBulk_ae i (Q v)] with x hx he hy hm hz
  rw [hx,he,hy,hm,hz]
  simp [A,axis,EuclideanSpace.single]

include hd in
theorem grad {a : ℝ → Coeff d}
    (ha : ContDiff ℝ ∞ (fun p : SpaceTime d => (a p.1).val p.2)) (i j : Fin d) :
    RowLift D k (fun t v => coeffL2 D (a t) (gradL D i j v)) := by
  refine multiply D k hd ha i (D.vectorSobolevPartial (k+1) j)
    (fun v => v.val.snd j) ?_
  intro u v hu
  exact D.vectorSobolevPartial_apply _ u (by rw [hu];exact D.VEmbed_hasGrad v) j

include hd in
theorem product (B : Background d) (r i j : Fin d) :
    RowLift D k (fun t v => productDeriv D (B.col r t) i j v) := by
  refine (grad D k hd (a := B.col r) (B.col_smooth r) i j).add
    (multiply D k hd (a := fun t => Smooth.D (axis j) (B.col r t)) (B.partial_smooth r j)
      i (D.vectorSobolevLower (Nat.le_succ (k+1))) D.massInclusion ?_)
  intro u v hu
  exact (D.vectorSobolevLower_apply _ u).trans hu

end RowLift

end NavierStokes.Linear
