module

public import NavierStokes.BoundaryEntry.Bridge
public import NavierStokes.Remainder.ShortDrive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Approximate entry by a smooth vector boundary control

For an arbitrary form target, run a free reference for a short positive
time before the prescribed endpoint. The control is zero in neighborhoods
of both ends of the smooth arc and off a compact subpatch.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Pressure Remainder Strong

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)}
    {a b c s t l m η τ : ℝ} {P Q Z : Pair d} {u v : ℝ → D.VGraph}

structure SmoothArc (D : Domain d) (Γ : Set (Point d)) (a b : ℝ) (Y : Pair d) : Prop where
  ordered : a < b
  equation : ∀ y ∈ Icc a b, Y.ExactAt D y
  support : ∃ s l : ℝ, a < s ∧ l < b ∧ ∃ K : Set (Point d), IsCompact K ∧ K ⊆ Γ ∧
    ∀ y ∈ Icc a b, ∀ x ∈ frontier D.carrier, Y.U y x ≠ 0 → y ∈ Icc s l ∧ x ∈ K

private theorem wall (E : D.Enlargement Γ) (hp : Reference D a m u P)
    (hq : Reference D b c v Q) (hm : m < b) (ht : t < c)
    (hs : s ∈ Ioo a m) (hl : l ∈ Ioo b t)
    (hz : ∀ y ∈ Icc (a+(s-a)/4) l, ∀ x ∈ frontier D.carrier, x ∉ E.patch → Z.U y x = 0)
    {y : ℝ} (hy : y ∈ Icc (a+(s-a)/4) t) {x : Point d} (hx : x ∈ frontier D.carrier)
    (hn : (double P Z Q a s b l).U y x ≠ 0) :
    y ∈ Icc (a+(s-a)/3) l ∧ x ∈ closure E.patch := by
  have hsb := hs.2.trans hm
  rcases le_total y b with hb|hb
  · rw [(double_left P Z Q hl.1 hb).velocity] at hn
    have hl' : a+(s-a)/3 ≤ y := by
      by_contra! hh
      rw [(splice_left Z P hs.1 hh).velocity,hp.wall y
        ⟨by linarith [hy.1,hs.1],by linarith [hs.1,hs.2]⟩ _ hx] at hn
      exact hn rfl
    refine ⟨⟨hl',hb.trans hl.1.le⟩,subset_closure ?_⟩
    by_contra h
    have he := hz y ⟨hy.1,hb.trans hl.1.le⟩ x hx h
    by_cases hys : y ≤ s
    · have hw := hp.wall y ⟨by linarith [hy.1,hs.1],hys.trans hs.2.le⟩ x hx
      exact hn (by simp [splice,Pair.blend,he,hw])
    rw [(splice_right Z P hs.1 (show a+2*(s-a)/3 < y by linarith [hs.1])).velocity,he] at hn
    exact hn rfl
  rw [(double_right P Z Q hs.1 hsb.le hb).velocity] at hn
  have hw := hq.wall y ⟨hb,hy.2.trans ht.le⟩ x hx
  have hyl : y ≤ l := by
    by_contra! hh
    rw [(splice_right Q Z hl.1 (show b+2*(l-b)/3 < y by linarith [hl.1])).velocity,hw] at hn
    exact hn rfl
  refine ⟨⟨by linarith [hs.1],hyl⟩,subset_closure ?_⟩
  by_contra h
  have he := hz y ⟨hy.1,hyl⟩ x hx h
  exact hn (by simp [splice,Pair.blend,he,hw])

variable [NeZero d]

omit [NeZero d] in
private theorem end_error {Y : Pair d} {y z : D.VGraph}
    (hq : Reference D b c v Q) (ht : t ∈ Ioo b c)
    (hz : ‖z‖ < η/2) (he : ⇑(D.VEmbed z) =ᵐ[D.bulk] fun x => Y.U t x - Q.U t x)
    (hy : ‖v t-y‖ < η/2) :
    ∃ z' : D.VGraph, ‖z'‖ < η ∧ ⇑(D.VEmbed (y+z')) =ᵐ[D.bulk] Y.U t := by
  refine ⟨v t-y+z,(norm_add_le _ _).trans_lt (by linarith),?_⟩
  rw [← add_assoc,add_sub_cancel,map_add]
  filter_upwards [he,(hq.models _ (Ioo_subset_Icc_self ht)).2,
    Lp.coeFn_add (D.VEmbed (v t)) (D.VEmbed z)] with x h hx ha
  rw [ha,Pi.add_apply,h,show D.VEmbed (v t) x = Q.U t x from hx,add_sub_cancel]

set_option maxHeartbeats 900000 in
theorem smooth_entry_margin_on (E : D.Enlargement Γ) (hd : d = 2 ∨ d = 3)
    (hlayers : E.G.BuildsLayers) (hab : a < t) (x y : D.VGraph) (hη : 0 < η) :
    ∃ j ∈ Ioo a t, ∃ w : D.Path, ∃ Y : Pair d,
      D.LerayHopf (D.VEmbed x) 0 w a j ∧ SmoothArc D Γ j t Y ∧ Margin D j t Y ∧
      ⇑(w j) =ᵐ[D.bulk] Y.U j ∧
      ∃ z : D.VGraph, ‖z‖ < η ∧ ⇑(D.VEmbed (y+z)) =ᵐ[D.bulk] Y.U t := by
  obtain ⟨N,hn,hr,ha⟩ := (stokesH2 D).physical_exists hd
  obtain ⟨H,hn',hr',ha'⟩ := (stokesH2 E.G).physical_exists hd
  obtain ⟨b,c,hb,hbt,ht,v,Q,hq,hy⟩ := final_reference hd hn ha hab y (half_pos hη)
  obtain ⟨p,m,hp,hm,u,P,hP,hfree⟩ := initial_reference hd hn ha hr hb x
  obtain ⟨s,hs,l,hl,Z,hZ,r,δ,hR,h₁,h₂⟩ := bridge E hd hn hn' ha'
    (hlayers.short_drive hn' ha' hr' E.control) hP hq hm ⟨hbt,ht⟩ (half_pos hη)
  let j := p+(s-p)/4
  have hj : j ∈ Icc p m := by unfold j; constructor <;> linarith [hs.1,hs.2]
  have hjt := hj.2.trans_lt (hm.trans hbt)
  obtain ⟨Y,z,hz,hY,hstart,hend,hmar⟩ := two_corrections_margin hd hn ha hs.1 (hs.2.trans hm).le
    hl.1 hl.2 ht hR (fun y h => (hP.models _ ⟨h.1,h.2.trans hs.2.le⟩).1) h₁ h₂
  refine ⟨j,⟨hp.trans_le hj.1,hjt⟩,_,Y,hfree j hj,
    ⟨hjt,fun y h => (hY y h).1,?_⟩,hmar,(hP.models j hj).2.trans hstart.symm,
    end_error hq ⟨hbt,ht⟩ hz hend hy⟩
  refine ⟨p+(s-p)/3,l,by unfold j;linarith [hs.1],hl.2,
    closure E.patch,E.patch_compact,E.patch_sub,?_⟩
  intro y h x hx hn
  rw [(hY y h).2 hx] at hn
  exact wall E hP hq hm ht hs hl hZ h hx hn

theorem smooth_entry_on (E : D.Enlargement Γ) (hd : d = 2 ∨ d = 3)
    (hlayers : E.G.BuildsLayers) (hab : a < t) (x y : D.VGraph) (hη : 0 < η) :
    ∃ j ∈ Ioo a t, ∃ w : D.Path, ∃ Y : Pair d,
      D.LerayHopf (D.VEmbed x) 0 w a j ∧ SmoothArc D Γ j t Y ∧
      ⇑(w j) =ᵐ[D.bulk] Y.U j ∧
      ∃ z : D.VGraph, ‖z‖ < η ∧ ⇑(D.VEmbed (y+z)) =ᵐ[D.bulk] Y.U t := by
  obtain ⟨j,hj,w,Y,hw,hY,_,hs,he⟩ := smooth_entry_margin_on E hd hlayers hab x y hη
  exact ⟨j,hj,w,Y,hw,hY,hs,he⟩

theorem smooth_entry (hd : d = 2 ∨ d = 3) (hlayers : ∀ G : Domain d, G.BuildsLayers)
    (hΓ : D.IsPatch Γ) (hab : a < t) (x y : D.VGraph) (hη : 0 < η) :
    ∃ j ∈ Ioo a t, ∃ w : D.Path, ∃ Y : Pair d,
      D.LerayHopf (D.VEmbed x) 0 w a j ∧ SmoothArc D Γ j t Y ∧
      ⇑(w j) =ᵐ[D.bulk] Y.U j ∧
      ∃ z : D.VGraph, ‖z‖ < η ∧ ⇑(D.VEmbed (y+z)) =ᵐ[D.bulk] Y.U t := by
  obtain ⟨E⟩ := hΓ.enlarge
  exact smooth_entry_on E hd (hlayers E.G) hab x y hη

end NavierStokes.Linear.Boundary.Entry
