module

public import NavierStokes.Three.ExteriorNormalized
public import NavierStokes.Three.ProfileBox
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


open Linear Linear.Smoothing Stress.Smooth Stress.Line Iteration BoxVolume

variable {l r : Fin 3 → ℝ} {K : Set (Point 3)}

/-- Normalized scalar two-scale data for the three-dimensional interior scheme.
The spatial modes, all exterior frequencies and the smallness threshold are
chosen independently of the differentiability order and of the body force. -/
theorem normalized_data_jets (hlr : ∀ i, l i < r i) (hQ : D.IsInteriorControl (region l r))
    (T : D.TubeWidth) (hk : IsCompact K) (hq : K ⊆ region l r) :
    ∃ (ι : Type) (_ : Fintype ι) (M : Exterior D (region l r) ι) (d : ℝ),
      0 < d ∧ d ≤ 1 ∧ ∀ k : ℕ, ∃ (N : ℕ) (B : ℝ), k ≤ N ∧ 1 ≤ B ∧
      ∀ δ ∈ Ioc 0 d, ∀ f : Body,
        (∀ i, Supported (Icc (1/4) (3/5) ×ˢ K) (f i)) → (∀ i, Full N (f i).val 1) →
        ∃ (α : ι → Smooth ℝ) (g : Body) (W : NavierStokes.Three.Mode → Wave D (Ioo 0 (2/3)) (region l r) 2)
          (p F : Proto) (E : Body), Data M T k B δ α W (δ • f) g p F E ∧
          ∀ i, Full k (E i).val (B^2*δ^2) := by
  obtain ⟨ι,hι,M,I,J,d,hi,hi',hj,hj',hd,hd',he⟩ := normalized_exterior hQ T hk hq
  refine ⟨ι,hι,M,d,hd,hd',?_⟩
  intro k
  obtain ⟨N,hn,C,hC,hc⟩ := normalized_profiles_jets hlr hQ.2.2 hi hi' hj hj' k
  obtain ⟨A,hA,ha⟩ := he N
  have hA₀ := zero_lt_one.trans_le hA
  have hab : A ≤ C*A := le_mul_of_one_le_left hA₀.le hC
  have hb := hA.trans hab
  refine ⟨N,C*A,hn,hb,?_⟩
  intro δ hδ f hf hu
  obtain ⟨α,g,hα,hα',hg,hg',hm,hs⟩ := ha δ hδ f hf hu
  have hδ' : δ ∈ Ioc (0:ℝ) 1 := ⟨hδ.1,hδ.2.trans hd'⟩
  obtain ⟨W,p,F,E,h,hE⟩ := hc hA₀ g hg hg' hm δ hδ'
  refine ⟨α,g,W,p,F,E,⟨?_,?_,fun i => (hα i).compact hi,
    fun i => Subset.trans (hα i) hi',fun i t => ((hα' i t).lower hn).mono hab,hs,h⟩,hE⟩
  · intro i
    have hz : Supported (Icc (1/4) (3/5) ×ˢ K) ((δ • f) i) :=
      (supportedFields _).smul_mem δ (hf i)
    have hsub : Icc (1/4:ℝ) (3/5) ⊆ Ioo 0 (2/3) := by
      intro t ht
      exact ⟨lt_of_lt_of_le (by norm_num) ht.1,lt_of_le_of_lt ht.2 (by norm_num)⟩
    exact ⟨hz.compact (isCompact_Icc.prod hk),Subset.trans hz (prod_mono hsub hq)⟩
  intro i
  exact (full_scale ((hu i).lower hn) (regular _) hδ.1.le).mono
    (by rw [mul_one];exact hδ'.2.trans (one_le_pow₀ hb))

theorem normalized_data (hlr : ∀ i, l i < r i) (hQ : D.IsInteriorControl (region l r))
    (T : D.TubeWidth) (hk : IsCompact K) (hq : K ⊆ region l r) :
    ∃ (ι : Type) (_ : Fintype ι) (M : Exterior D (region l r) ι) (d : ℝ),
      0 < d ∧ d ≤ 1 ∧ ∀ k : ℕ, ∃ (N : ℕ) (B : ℝ), k ≤ N ∧ 1 ≤ B ∧
      ∀ δ ∈ Ioc 0 d, ∀ f : Body,
        (∀ i, Supported (Icc (1/4) (3/5) ×ˢ K) (f i)) → (∀ i, Full N (f i).val 1) →
        ∃ (α : ι → Smooth ℝ) (g : Body) (W : NavierStokes.Three.Mode → Wave D (Ioo 0 (2/3)) (region l r) 2)
          (p F : Proto) (E : Body), Data M T k B δ α W (δ • f) g p F E := by
  obtain ⟨ι,hι,M,d,hd,hd',he⟩ := normalized_data_jets hlr hQ T hk hq
  refine ⟨ι,hι,M,d,hd,hd',?_⟩
  intro k
  obtain ⟨N,B,hn,hb,h⟩ := he k
  refine ⟨N,B,hn,hb,?_⟩
  intro δ hδ f hf hu
  obtain ⟨α,g,W,p,F,E,H,_⟩ := h δ hδ f hf hu
  exact ⟨α,g,W,p,F,E,H⟩

end NavierStokes.Three
