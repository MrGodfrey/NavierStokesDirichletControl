module

public import NavierStokes.BoundaryLocal.JointStep
public import NavierStokes.BoundaryLocal.SobolevJet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative joint regularity on time intervals times the spatial closure -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong

variable {d : ℕ} {D : Domain d} {I : Set ℝ}
    {g : ℝ → List (Fin d) → D.Bulk ℝ} {p : SpaceTime d} {R : ℝ}
    {u : D.Path} {k j : ℕ} {t : ℝ}

theorem tower_jet (hg : Tower D I g) (ho : IsOpen I) (ht : t ∈ I)
    {i : Fin d} (he : ∀ s ∈ I, g s [] = D.componentBulk i (u s))
    (hu : SobolevJet D k j u I t R) (l : List (Fin d)) (hl : l.length ≤ k) :
    JetBound j (fun s => g s l) t R := by
  obtain ⟨U,hU,hw,hb⟩ := hu
  let A := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ↥(D.sobolev k)) i
  let B := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : High.Words d k => D.Bulk ℝ)
    (⟨l,hl⟩ : High.Words d k)
  let P := B ∘L (D.sobolev k).subtypeL ∘L A
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact (norm_le_pi_norm (z i).val (⟨l,hl⟩ : High.Words d k)).trans (norm_le_pi_norm z i)
  refine ((hb.map (hU.contDiffAt (ho.mem_nhds ht)) P).mono
    (mul_le_of_le_one_left hb.nonneg hP)).congr ?_
  filter_upwards [ho.mem_nhds ht] with s hs
  apply High.ofL2_injective D
  change High.ofL2 D ((U s i).val (⟨l,hl⟩ : High.Words d k)) = High.ofL2 D (g s l)
  rw [D.sobolev_word,← D.component_vectorSobolevEmbed,hw s hs,← he s hs]
  exact (hg.grad s hs).word l

theorem vector_norm_le (z : Point d) : ‖z‖ ≤ ∑ i, ‖z i‖ := by
  conv_lhs => rw [← sum_axis z]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by simp [norm_smul,axis])

variable [NeZero d]

theorem joint_bound (D : Domain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {g : ℝ → List (Fin d) → D.Bulk ℝ}
        {p : SpaceTime d} {R : ℝ} (l : List (Fin d)) (k : ℕ),
      Tower D I g → IsOpen I → p ∈ I ×ˢ closure D.carrier →
      (∀ m : List (Fin d), m.length ≤ l.length+k+d → JetBound k (fun t => g t m) p.1 R) →
      ‖iteratedFDerivWithin ℝ k (joint g l) (I ×ˢ closure D.carrier) p‖ ≤
        ((d:ℝ)+1)^k * (C*R) := by
  obtain ⟨C,hC,hb⟩ := D.highRep_value_bound
  refine ⟨C,hC,?_⟩
  intro I g p R l k hg ho hp h
  induction k generalizing g l with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero,pow_zero,one_mul]
    exact hb _ (hg.grad p.1 hp.1) l R (fun m hm => (h m hm).base) p.2 hp.2
  | succ k ih =>
    refine (joint_step hg ho hp l k).trans ?_
    have ht := ih l (hg.derivative ho) (fun m hm => (h m (by omega)).derivative)
    have hs (i : Fin d) := ih (i::l) hg (fun m hm =>
      (h m (by simp only [List.length_cons] at hm; omega)).lower (Nat.le_succ _))
    refine (add_le_add ht (Finset.sum_le_sum fun i _ => hs i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
    exact le_of_eq (by ring)

theorem field_bound (D : Domain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {u : D.Path} {p : SpaceTime d} {R : ℝ} (k : ℕ),
      (∀ n, SmoothOrder D n u I) → IsOpen I → p ∈ I ×ˢ closure D.carrier →
      SobolevJet D (k+d) k u I p.1 R →
      ‖iteratedFDerivWithin ℝ k (field u) (I ×ˢ closure D.carrier) p‖ ≤
        ((d:ℝ)+1)^k * (C*R) := by
  obtain ⟨C,hC,hb⟩ := joint_bound D
  refine ⟨d*C,by positivity,?_⟩
  intro I u p R k hu ho hp hj
  have hd := (ho.uniqueDiffOn (𝕜 := ℝ)).prod D.uniqueDiffOn_closure
  have hr := (hj.jet ho hp.1).nonneg
  have hr' : 0 ≤ R := by obtain ⟨_,_,_,h⟩ := hj;exact h.nonneg
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  refine (vector_norm_le _).trans ?_
  have hh (i : Fin d) : ‖(iteratedFDerivWithin ℝ k (field u) (I ×ˢ closure D.carrier) p v) i‖ ≤
      (((d:ℝ)+1)^k * (C*R)) * ∏ m, ‖v m‖ := by
    obtain ⟨g,hg,he⟩ := component_tower hu i
    let P := EuclideanSpace.proj (𝕜 := ℝ) i
    have heq : EqOn (joint g []) (P ∘ field u) (I ×ˢ closure D.carrier) := by
      intro q hq
      rw [joint,he _ hq.1]
      rfl
    have ha := hb [] k hg ho hp (fun m hm => tower_jet hg ho hp.1 he hj m (by simpa using hm))
    rw [iteratedFDerivWithin_congr heq hp,
      P.iteratedFDerivWithin_comp_left (field_smooth ho hu _ hp) hd hp (by simp)] at ha
    exact (ContinuousMultilinearMap.le_opNorm
      (P.compContinuousMultilinearMap (iteratedFDerivWithin ℝ k (field u)
        (I ×ˢ closure D.carrier) p)) v).trans
          (mul_le_mul_of_nonneg_right ha (by positivity))
  refine (Finset.sum_le_sum fun i _ => hh i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end NavierStokes.Linear
