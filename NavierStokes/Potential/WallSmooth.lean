module

public import NavierStokes.Potential.PathEndpoint
public import NavierStokes.Potential.WallContinuity

/-!
# Smooth dependence up to the boundary for non-autonomous flows

Adjoin a constant signed time increment and a running clock to the
state. The time-one endpoint of this autonomous system describes
both forward and backward transport, including zero elapsed time.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U X : ℝ → Point d → Point d}

namespace IsWallField

theorem smooth_evolve (h : D.IsWallField U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × Point d => h.evolve p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ closure D.carrier) := by
  let S := D.closedTube (ℝ × ℝ)
  let V := fun z : (ℝ × ℝ) × Point d => (((0 : ℝ),z.1.1),z.1.1 • U z.1.2 z.2)
  have hv : ContDiffOn ℝ ∞ V S := by
    have hr : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × Point d => z.1.1) S :=
      contDiffOn_fst.comp contDiffOn_fst (t := univ) (fun _ _ => mem_univ _)
    have hq : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Point d => (z.1.2,z.2)) := by fun_prop
    exact (contDiffOn_const.prodMk hr).prodMk (hr.smul
      (h.smooth.comp hq.contDiffOn (fun _ hz => ⟨mem_univ _,hz.2⟩)))
  let w := fun (z : (ℝ × ℝ) × Point d) (s : ℝ) =>
    ((z.1.1,z.1.2 + s*z.1.1),h.evolve z.1.2 (z.1.2 + s*z.1.1) z.2)
  have hc : ContinuousOn w.uncurry (S ×ˢ univ) := by
    let q := fun p : ((ℝ × ℝ) × Point d) × ℝ =>
      (p.1.1.2,p.1.1.2 + p.2*p.1.1.1,p.1.2)
    have hq : Continuous q := by unfold q; fun_prop
    have hp : Continuous (fun p : ((ℝ × ℝ) × Point d) × ℝ =>
        (p.1.1.1,p.1.1.2 + p.2*p.1.1.1)) := by fun_prop
    exact hp.continuousOn.prodMk (h.joint.comp hq.continuousOn
      (fun _ hx => ⟨mem_univ _,mem_univ _,hx.1.2⟩))
  have h0 : ∀ x ∈ S, w x 0 = x := by
    rintro ⟨⟨r,a⟩,x⟩ hx
    simp [w,(h.flow a).initial x hx.2]
  have hs : ∀ x ∈ S, ∀ t, w x t ∈ S := fun x hx t =>
    ⟨mem_univ _,(h.flow _).stays _ hx.2 _⟩
  have hd : ∀ x ∈ S, ∀ t, HasDerivAt (w x) (V (w x t)) t := by
    rintro ⟨⟨r,a⟩,x⟩ hx t
    have ht : HasDerivAt (fun s => a + s*r) r t := by
      simpa using (((hasDerivAt_id' t).mul_const r).const_add a)
    have he := ((h.flow a).deriv x hx.2 (a+t*r)).scomp t ht
    exact ((hasDerivAt_const t r).prodMk ht).prodMk he
  have he := endpoint_smooth hv w hc h0 hs hd
  let q := fun p : ℝ × ℝ × Point d => ((p.2.1-p.1,p.1),p.2.2)
  have hq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  have hm : MapsTo q (univ ×ˢ univ ×ˢ closure D.carrier) S :=
    fun _ hp => ⟨mem_univ _,hp.2.2⟩
  apply (he.comp hq.contDiffOn hm).snd.congr
  intro p _
  simp [w,q]

theorem smooth_fixed (h : D.IsWallField U) (a t : ℝ) :
    ContDiffOn ℝ ∞ (h.evolve a t) (closure D.carrier) :=
  h.smooth_evolve.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
    (fun _ hx => ⟨mem_univ _,mem_univ _,hx⟩)

end IsWallField

theorem IsWallFlow.smooth {a : ℝ} (H : D.IsWallFlow U a X) (h : D.IsWallField U) :
    ContDiffOn ℝ ∞ (Function.uncurry X) (univ ×ˢ closure D.carrier) := by
  have hs := h.smooth_evolve.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (show MapsTo (fun p => (a,p)) (univ ×ˢ closure D.carrier) (univ ×ˢ univ ×ˢ closure D.carrier)
      from fun _ hp => ⟨mem_univ _,hp⟩)
  exact hs.congr fun p hp => H.eq_evolve h _ hp.2

end NavierStokes.Domain
