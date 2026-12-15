module

public import NavierStokes.Stokes.NormalClassical

/-! # Pointwise spatial Stokes identities, including on the boundary -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Strong

open Domain Domain.High

variable {n : ℕ} [NeZero n] {D : Domain n} {u f : D.Path}
  {I : Set ℝ} {t : ℝ} {x : Point n}

theorem field_space (h : ∀ k, SmoothOrder D k u I) (ht : t ∈ I)
    {w : D.H10Graph} (hw : w.val.fst = u t)
    (i j : Fin n) (hx : x ∈ closure D.carrier) :
    partialOn D j (fun y => field u (t,y) i) x = D.highRep (D.componentBulk i (w.val.snd j)) x := by
  obtain ⟨g,hg,he⟩ := component_tower h i
  have h0 := he t ht
  rw [← hw] at h0
  have hd : g t [j] = D.componentBulk i (w.val.snd j) := by
    apply ofL2_injective D
    rw [← (hg.grad t ht).word,h0]
    exact deriv_ofH1 j (D.componentH1 i w)
  simp only [field_apply,← he t ht]
  rw [partialOn_rep (hg.grad t ht) [] j hx,hd]

theorem field_div (h : ∀ k, SmoothOrder D k u I) (ht : t ∈ I)
    {w : D.H10Graph} (hw : w.val.fst = u t) (hd : D.divergence w = 0)
    (hx : x ∈ closure D.carrier) :
    ∑ i, partialOn D i (fun y => field u (t,y) i) x = 0 := by
  choose g hg he using component_tower h
  have h0 : ∑ i, g i t [i] = 0 := by
    apply ofL2_injective D
    rw [map_sum,map_zero]
    have h1 := D.divergence_distribution w
    rw [hd,Submodule.coe_zero,map_zero,hw] at h1
    refine Eq.trans ?_ h1
    exact Finset.sum_congr rfl fun i _ => by rw [← ((hg i).grad t ht).word,he i t ht];rfl
  have hh : (fun y => ∑ i, D.highRep (g i t [i]) y) =ᵐ[D.bulk] 0 := by
    filter_upwards [ae_all_iff.mpr (fun i => ((hg i).grad t ht).highRep_ae [i]),
      Lp.coeFn_finsetSum Finset.univ (fun i => g i t [i]),Lp.coeFn_zero ℝ 2 D.bulk] with y hy hs hz
    rw [Finset.sum_congr rfl (fun i _ => hy i),← Finset.sum_apply,← hs,h0,hz]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (highRep_zero (continuousOn_finsetSum _ (fun i _ =>
      ((hg i).grad t ht).highRep_continuousOn [i])) hh hx)
  simp only [field_apply,← he i t ht]
  exact partialOn_rep ((hg i).grad t ht) [] i hx

theorem field_stokes (hu : ∀ k, SmoothOrder D k u I) (hf : ∀ k, SmoothOrder D k f I)
    (ht : t ∈ I) (hv : (D.stokesSolve (f t)).1.val.fst = u t)
    (i : Fin n) (hx : x ∈ closure D.carrier) :
    partialOn D i (fun y => pressureField D f (t,y)) x -
      (∑ j, partialOn D j (partialOn D j (fun y => field u (t,y) i)) x) = field f (t,x) i := by
  obtain ⟨g,hg,he⟩ := component_tower hu i
  obtain ⟨p,hp,he'⟩ := pressure_tower hf
  have h0 : p t [i] - (∑ j, g t [j,j]) = D.componentBulk i (f t) := by
    apply ofL2_injective D
    have H := D.stokes_distribution _ _ _ (D.stokesSolve_weak (f t)) i
    rw [hv,stokes,laplace_eq] at H
    rw [map_sub,map_sum,← (hp.grad t ht).word,he' t ht]
    refine Eq.trans ?_ H
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← (hg.grad t ht).word,he t ht];rfl
  have hh : (fun y => D.highRep (p t [i]) y - ∑ j, D.highRep (g t [j,j]) y) =ᵐ[D.bulk]
      ⇑(D.componentBulk i (f t)) := by
    rw [← h0]
    refine EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
    filter_upwards [(hp.grad t ht).highRep_ae [i],
      ae_all_iff.mpr (fun j => (hg.grad t ht).highRep_ae [j,j]),
      Lp.coeFn_finsetSum Finset.univ (fun j => g t [j,j])] with y hy hy' hs
    rw [Pi.sub_apply,hy,hs,Finset.sum_apply,Finset.sum_congr rfl (fun j _ => hy' j)]
  have hc := ((hp.grad t ht).highRep_continuousOn [i]).sub
    (continuousOn_finsetSum Finset.univ (fun j _ => (hg.grad t ht).highRep_continuousOn [j,j]))
  have H := highRep_eq isOpen_univ (hc.mono inter_subset_left)
    (hh.mono fun y hy _ => hy) ⟨hx,mem_univ x⟩
  simp only [pressureField,field_apply,← he t ht,← he' t ht]
  rw [partialOn_rep (hp.grad t ht) [] i hx,H]
  exact congrArg (D.highRep (p t [i]) x - ·)
    (Finset.sum_congr rfl fun j _ => partialOn_twice (hg.grad t ht) [] j j hx)

end NavierStokes.Strong
