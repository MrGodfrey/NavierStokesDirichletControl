module

public import NavierStokes.Spaces.HighBarrelled
public import NavierStokes.Spaces.HighCk

/-!
# Automatic continuity of a solution tower

A continuous linear map from a barrelled space to scalar L² that always
has derivatives of all orders is continuous into each derivative space.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions Topology ContDiff

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} {D : Domain d} {E : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [BarrelledSpace ℝ E]

theorem exists_towerCLM (L : E →L[ℝ] D.Bulk ℝ) (hL : ∀ x, D.HasAllGrad (L x)) :
    ∃ A : List (Fin d) → E →L[ℝ] D.Bulk ℝ, A [] = L ∧
      ∀ x, D.GradTower (fun l => A l x) := by
  choose g h0 hg using hL
  have hd (x : E) (l : List (Fin d)) (i : Fin d) :
      ofL2 D (g x (i::l)) = deriv i (ofL2 D (g x l)) :=
    ((deriv_ofL2_iff _ _ _).mpr (hg x l i)).symm
  have hc (l : List (Fin d)) : ∃ A : E →L[ℝ] D.Bulk ℝ, ∀ x, A x = g x l := by
    induction l with
    | nil => exact ⟨L,fun x => (h0 x).symm⟩
    | cons i l ih =>
      obtain ⟨A,hA⟩ := ih
      have he (x : E) : ofL2 D (g x (i::l)) = deriv i (ofL2 D (A x)) := by rw [hd,hA]
      let B : E →ₗ[ℝ] D.Bulk ℝ :=
        { toFun := fun x => g x (i::l)
          map_add' := fun x y => ofL2_injective D (by simp only [he,map_add])
          map_smul' := fun c x => ofL2_injective D (by simp only [he,map_smul,RingHom.id_apply]) }
      have hb : Continuous B := by
        apply continuous_of_tests
        intro φ
        change Continuous (fun x => ofL2 D (g x (i::l)) φ)
        simp only [he,deriv_apply,ofL2_apply,← D.testPairing_apply]
        exact ((D.testPairing (D.testPartial i φ)).continuous.comp A.continuous).neg
      exact ⟨⟨B,hb⟩,fun _ => rfl⟩
  choose A hA using hc
  refine ⟨A,?_,?_⟩
  · ext x
    rw [hA,h0]
  · intro x
    simp only [hA]
    exact hg _

variable {g h : List (Fin d) → D.Bulk ℝ}

theorem GradTower.sub (hg : D.GradTower g) (hh : D.GradTower h) : D.GradTower (g-h) := by
  intro l i
  change Distribution.lineDerivCLM (axis i) (D.toDistribution (g l - h l)) =
    D.toDistribution (g (i::l) - h (i::l))
  rw [map_sub,map_sub,map_sub,hg l i,hh l i]

theorem GradTower.highRep_sub [NeZero d] (hg : D.GradTower g) (hh : D.GradTower h)
    (l : List (Fin d)) :
    EqOn (D.highRep ((g-h) l)) (D.highRep (g l) - D.highRep (h l)) (closure D.carrier) := by
  have ha : (D.highRep (g l) - D.highRep (h l)) =ᵐ[D.bulk] ⇑((g-h) l) :=
    ((hg.highRep_ae l).sub (hh.highRep_ae l)).trans (Lp.coeFn_sub _ _).symm
  have hc := (hg.highRep_continuousOn l).sub (hh.highRep_continuousOn l)
  have he := highRep_eq isOpen_univ (hc.mono inter_subset_left)
    (ha.mono fun x hx _ => hx)
  exact fun x hx => he ⟨hx,mem_univ x⟩

theorem continuous_highRep [NeZero d] (L : E →L[ℝ] D.Bulk ℝ)
    (hL : ∀ x, D.HasAllGrad (L x)) (x : Point d) (hx : x ∈ closure D.carrier) :
    Continuous (fun v => D.highRep (L v) x) := by
  obtain ⟨A,h0,hA⟩ := exists_towerCLM L hL
  obtain ⟨s,hs⟩ := D.high_bound
  rw [← h0,continuous_iff_continuousAt]
  intro v
  let z := fun u l => A l u - A l v
  have hc : Continuous z := continuous_pi fun l => (A l).continuous.sub continuous_const
  have ht : Tendsto (fun u => ∑ χ ∈ s, HighGrid.control D d χ [] (z u)) (𝓝 v) (𝓝 0) := by
    have he : z v = 0 := funext fun l => sub_self _
    have H := (continuous_finsetSum s fun χ _ =>
      (HighGrid.control_continuous D d χ []).comp hc).tendsto v
    simpa only [Function.comp_apply,he,HighGrid.control_zero,Finset.sum_const_zero] using H
  rw [ContinuousAt,← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ ht
  filter_upwards with u
  have hb := (hs _ ((hA u).sub (hA v)) []).2 x hx
  rw [(hA u).highRep_sub (hA v) [] hx] at hb
  exact hb

theorem GradTower.hasAllGrad (hg : D.GradTower g) (l : List (Fin d)) :
    D.HasAllGrad (g l) := by
  refine ⟨fun m => g (m ++ l),rfl,?_⟩
  intro m
  exact hg (m ++ l)

theorem continuous_highRep_fderivWithin [NeZero d] (L : E →L[ℝ] D.Bulk ℝ)
    (hL : ∀ x, D.HasAllGrad (L x)) (x : Point d) (hx : x ∈ closure D.carrier) :
    Continuous (fun v => fderivWithin ℝ (D.highRep (L v)) (closure D.carrier) x) := by
  obtain ⟨A,h0,hA⟩ := exists_towerCLM L hL
  rw [← h0]
  have he (v : E) : fderivWithin ℝ (D.highRep (A [] v)) (closure D.carrier) x =
      ∑ i : Fin d, D.highRep (A [i] v) x • EuclideanSpace.proj i :=
    (hA v).highRep_fderivWithin [] hx
  simp only [he]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_highRep (A [i]) (fun v => (hA v).hasAllGrad [i]) x hx).smul continuous_const

end NavierStokes.Domain
