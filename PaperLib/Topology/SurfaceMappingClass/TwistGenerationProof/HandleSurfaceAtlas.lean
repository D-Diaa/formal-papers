module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceCharts

/-!
# Seam Charts, `T2Space`, and `ChartedSpace ℂ` on `HandleSurface g`

Constructs the holomorphic seam charts `handleSeamChart g i`, proves Hausdorffness (`T2Space`),
and assembles the explicit `ChartedSpace ℂ (HandleSurface g)` atlas.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

section SeamAtlas

/-- Open annulus target `{ w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2 }` of each holomorphic seam chart. -/
def seamChartTarget : Set ℂ := {w : ℂ | (1 / 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 2}

theorem seamChartTarget_def :
    seamChartTarget = {w : ℂ | (1 / 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 2} := rfl

theorem isOpen_seamChartTarget : IsOpen seamChartTarget :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Inverse coordinate map `w ↦ handleDomain g` on `seamChartTarget`:
holomorphic on `‖w‖ ≥ 1` (`4*(2i) + (1/2)*w`) and on `‖w‖ < 1` (`4*(2i+1) - (1/2)*w⁻¹`). -/
def seamInvToOnePoint (i : ℕ) (w : ℂ) : OnePoint ℂ :=
  if 1 ≤ ‖w‖ then ((4 * (2 * i : ℝ) + (1 / 2 : ℂ) * w : ℂ) : OnePoint ℂ)
  else ((4 * (2 * i + 1 : ℝ) - (1 / 2 : ℂ) * w⁻¹ : ℂ) : OnePoint ℂ)

theorem seamInvToOnePoint_def (i : ℕ) (w : ℂ) :
    seamInvToOnePoint i w =
      if 1 ≤ ‖w‖ then ((4 * (2 * i : ℝ) + (1 / 2 : ℂ) * w : ℂ) : OnePoint ℂ)
      else ((4 * (2 * i + 1 : ℝ) - (1 / 2 : ℂ) * w⁻¹ : ℂ) : OnePoint ℂ) := rfl

private lemma seamInvToOnePoint_dist_lt_one (i : ℕ) {w : ℂ} (hw : w ∈ seamChartTarget) :
    ∃ (z : ℂ) (k : ℕ), seamInvToOnePoint i w = (z : OnePoint ℂ) ∧
      ((1 ≤ ‖w‖ ∧ k = 2 * i ∧ ‖z - (4 * (k : ℝ) : ℂ)‖ = (1 / 2) * ‖w‖) ∨
       (‖w‖ < 1 ∧ k = 2 * i + 1 ∧ ‖z - (4 * (k : ℝ) : ℂ)‖ = (1 / 2) * ‖w‖⁻¹)) ∧
      (1 / 2 : ℝ) ≤ ‖z - (4 * (k : ℝ) : ℂ)‖ ∧ ‖z - (4 * (k : ℝ) : ℂ)‖ < 1 := by
  unfold seamInvToOnePoint
  split_ifs with h1
  · have hnorm'' : ‖(4 * ((2 * i : ℕ) : ℝ) + (1 / 2 : ℂ) * w) - (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ =
        (1 / 2) * ‖w‖ := by
      push_cast; rw [add_sub_cancel_left, norm_mul]; norm_num
    have hlo : (1 / 2 : ℝ) ≤ (1 / 2) * ‖w‖ := by linarith
    have hhi : (1 / 2) * ‖w‖ < 1 := by linarith [hw.2]
    refine ⟨4 * ((2 * i : ℕ) : ℝ) + (1 / 2 : ℂ) * w, 2 * i,
      by push_cast; rfl, Or.inl ⟨h1, rfl, hnorm''⟩, ?_, ?_⟩
    · rw [hnorm'']; exact hlo
    · rw [hnorm'']; exact hhi
  · push Not at h1
    have hwpos : 0 < ‖w‖ := by linarith [hw.1]
    have hinv_gt : 1 < ‖w‖⁻¹ := one_lt_inv₀ hwpos |>.mpr h1
    have hinv_lt : ‖w‖⁻¹ < 2 := by
      rw [inv_lt_comm₀ hwpos (by norm_num : (0 : ℝ) < 2)]; linarith [hw.1]
    have hnorm'' : ‖(4 * ((2 * i + 1 : ℕ) : ℝ) - (1 / 2 : ℂ) * w⁻¹) -
        (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ = (1 / 2) * ‖w‖⁻¹ := by
      push_cast; rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_inv]; norm_num
    have hlo : (1 / 2 : ℝ) ≤ (1 / 2) * ‖w‖⁻¹ := by linarith
    have hhi : (1 / 2) * ‖w‖⁻¹ < 1 := by linarith
    refine ⟨4 * ((2 * i + 1 : ℕ) : ℝ) - (1 / 2 : ℂ) * w⁻¹, 2 * i + 1,
      by push_cast; rfl, Or.inr ⟨h1, rfl, hnorm''⟩, ?_, ?_⟩
    · rw [hnorm'']; exact hlo
    · rw [hnorm'']; exact hhi

theorem seamInvToOnePoint_mem_handleDomain (g : ℕ) (i : Fin g) {w : ℂ}
    (hw : w ∈ seamChartTarget) : seamInvToOnePoint i.1 w ∈ handleDomain g := by
  obtain ⟨z, k₀, hz, _, hge, hlt⟩ := seamInvToOnePoint_dist_lt_one i.1 hw
  rw [hz, coe_mem_handleDomain_iff]; intro k
  by_cases hk : k.1 = k₀
  · rw [hk]; exact hge
  · linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hk) hlt]

/-- `seamInvToOnePoint i w` is never equal to any `seamRightPt j u` when `w ∈ seamChartTarget`. -/
private lemma seamInvToOnePoint_ne_seamRightPt (i j : ℕ) {w : ℂ} (hw : w ∈ seamChartTarget)
    (u : Circle) : seamInvToOnePoint i w ≠ seamRightPt j u := by
  intro heq
  obtain ⟨z, k₀, hz, hcase, _, hlt⟩ := seamInvToOnePoint_dist_lt_one i hw
  have hzc : z = seamRightComplex j u :=
    OnePoint.coe_eq_coe.mp (hz.symm.trans heq)
  have hlt2 : ‖z - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
    rw [hzc, norm_seamRight_sub]; norm_num
  have hk0 : k₀ = 2 * j + 1 := eq_of_norm_sub_lt_one hlt hlt2
  rcases hcase with ⟨_, rfl, _⟩ | ⟨h1, rfl, hnorm⟩
  · omega
  · have hnorm' : ‖z - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [show 2 * i + 1 = 2 * j + 1 from hk0, hzc, norm_seamRight_sub]
    have hinv1 : ‖w‖⁻¹ = 1 := by linarith
    rw [inv_eq_one] at hinv1; linarith

/-- If `seamInvToOnePoint i w = seamLeftPt j u`, then `j = i` and `w = u`. -/
private lemma eq_of_seamInvToOnePoint_eq_seamLeftPt {i j : ℕ} {w : ℂ} (hw : w ∈ seamChartTarget)
    {u : Circle} (heq : seamInvToOnePoint i w = seamLeftPt j u) : j = i ∧ w = (u : ℂ) := by
  obtain ⟨z, k₀, hz, hcase, _, hlt⟩ := seamInvToOnePoint_dist_lt_one i hw
  have hzc : z = seamLeftComplex j u :=
    OnePoint.coe_eq_coe.mp (hz.symm.trans heq)
  have hlt2 : ‖z - (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖ < 1 := by
    rw [hzc, norm_seamLeft_sub]; norm_num
  have hk0 : k₀ = 2 * j := eq_of_norm_sub_lt_one hlt hlt2
  rcases hcase with ⟨h1, rfl, _⟩ | ⟨_, rfl, _⟩
  · have hij : j = i := by omega
    refine ⟨hij, ?_⟩
    subst hij
    rw [seamInvToOnePoint, ite_eq_left h1] at heq
    simp only [seamLeftPt_def, OnePoint.coe_eq_coe] at heq
    have := congrArg (fun z' : ℂ ↦ 2 * (z' - (4 * ((2 * j : ℕ) : ℝ) : ℂ))) heq
    rw [seamLeftComplex_def] at this
    simpa [mul_sub, mul_add] using this
  · omega

private lemma seamInvNeg_mem_handleDomain (g : ℕ) (i : Fin g) {w : ℂ}
    (hw1 : (1 / 2 : ℝ) < ‖w‖) (hw2 : ‖w‖ ≤ 1) :
    ((4 * (2 * i.1 + 1 : ℝ) - (1 / 2 : ℂ) * w⁻¹ : ℂ) : OnePoint ℂ) ∈ handleDomain g := by
  rw [coe_mem_handleDomain_iff]; intro k
  have hwpos : 0 < ‖w‖ := by linarith
  have hinv_ge : 1 ≤ ‖w⁻¹‖ := by rw [norm_inv]; exact one_le_inv₀ hwpos |>.mpr hw2
  have hinv_lt : ‖w⁻¹‖ < 2 := by
    rw [norm_inv, inv_lt_comm₀ hwpos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hnorm : ‖(4 * (2 * (i.1 : ℝ) + 1) - (1 / 2 : ℂ) * w⁻¹) -
      (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ)‖ = (1 / 2) * ‖w⁻¹‖ := by
    push_cast; rw [sub_sub_cancel_left, norm_neg, norm_mul]; norm_num
  by_cases hk : k.1 = 2 * i.1 + 1
  · rw [hk]
    have hnorm' : ‖(4 * (2 * (i.1 : ℝ) + 1) - (1 / 2 : ℂ) * w⁻¹) -
        (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ)‖ = (1 / 2) * ‖w⁻¹‖ := hnorm
    push_cast at hnorm' ⊢; linarith
  · have hlt_w : ‖(4 * (2 * (i.1 : ℝ) + 1) - (1 / 2 : ℂ) * w⁻¹) -
        (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ)‖ < 1 := by rw [hnorm]; linarith
    have hsub := sub_lt_norm_of_norm_sub_lt (Ne.symm hk) hlt_w
    push_cast at hsub ⊢; linarith

private lemma seamInvPos_mem_handleDomain (g : ℕ) (i : Fin g) {w : ℂ}
    (hw1 : 1 ≤ ‖w‖) (hw2 : ‖w‖ < 2) :
    ((4 * (2 * i.1 : ℝ) + (1 / 2 : ℂ) * w : ℂ) : OnePoint ℂ) ∈ handleDomain g := by
  simpa [seamInvToOnePoint, hw1] using
    seamInvToOnePoint_mem_handleDomain g i (show w ∈ seamChartTarget from ⟨by linarith, hw2⟩)

/-- Canonical map `ℂ → HandleSurface g` sending `w ∈ seamChartTarget` to
`handleQuot g (seamInvToOnePoint i w)` and points outside to `∞`. -/
def seamInvFun (g : ℕ) (i : Fin g) (w : ℂ) : HandleSurface g := by
  classical
  exact if hw : w ∈ seamChartTarget then
    handleQuot g ⟨seamInvToOnePoint i.1 w, seamInvToOnePoint_mem_handleDomain g i hw⟩
  else handleQuot g ⟨OnePoint.infty, infty_mem_handleDomain g⟩

theorem seamInvFun_eq {g : ℕ} {i : Fin g} {w : ℂ} (hw : w ∈ seamChartTarget) :
    seamInvFun g i w =
      handleQuot g ⟨seamInvToOnePoint i.1 w, seamInvToOnePoint_mem_handleDomain g i hw⟩ := by
  classical exact dite_eq_left hw

theorem continuousOn_seamInv (g : ℕ) (i : Fin g) :
    ContinuousOn (seamInvFun g i) seamChartTarget := by
  rw [continuousOn_iff_continuous_domRestrict]
  let A₁ : Set seamChartTarget := {w | (1 : ℝ) ≤ ‖w.1‖}
  let A₂ : Set seamChartTarget := {w | ‖w.1‖ ≤ (1 : ℝ)}
  have hA₁ : IsClosed A₁ :=
    isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  have hA₂ : IsClosed A₂ :=
    isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  have hcov : A₁ ∪ A₂ = Set.univ := by ext w; simp [A₁, A₂, le_total]
  have hC₁ : ContinuousOn (seamChartTarget.domRestrict (seamInvFun g i)) A₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : A₁.domRestrict (seamChartTarget.domRestrict (seamInvFun g i)) = fun w : A₁ ↦
        handleQuot g ⟨((4 * (2 * i.1 : ℝ) + (1 / 2 : ℂ) * w.1.1 : ℂ) : OnePoint ℂ),
          seamInvPos_mem_handleDomain g i w.2 w.1.2.2⟩ := by
      ext ⟨⟨w, hw⟩, h1⟩
      change seamInvFun g i w = _
      rw [seamInvFun_eq hw]
      simp [seamInvToOnePoint, show (1 : ℝ) ≤ ‖w‖ from h1]
    rw [heq]
    exact (continuous_handleQuot g).comp
      ((OnePoint.continuous_coe.comp (by fun_prop)).subtype_mk _)
  have hC₂ : ContinuousOn (seamChartTarget.domRestrict (seamInvFun g i)) A₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : A₂.domRestrict (seamChartTarget.domRestrict (seamInvFun g i)) = fun w : A₂ ↦
        handleQuot g ⟨((4 * (2 * i.1 + 1 : ℝ) - (1 / 2 : ℂ) * w.1.1⁻¹ : ℂ) : OnePoint ℂ),
          seamInvNeg_mem_handleDomain g i w.1.2.1 w.2⟩ := by
      ext ⟨⟨w, hw⟩, h2⟩
      change seamInvFun g i w = _
      rw [seamInvFun_eq hw]
      unfold seamInvToOnePoint
      split_ifs with h1
      · have hnorm1 : ‖w‖ = 1 := le_antisymm h2 h1
        let u : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hnorm1⟩
        have hinv : w⁻¹ = star (u : ℂ) := by
          have hmul : w * star w = 1 := by
            rw [show star w = starRingEnd ℂ w from rfl, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, hnorm1]; simp
          exact (eq_inv_of_mul_eq_one_right hmul).symm
        have hR : ((4 * (2 * i.1 + 1 : ℝ) - (1 / 2 : ℂ) * w⁻¹ : ℂ) : OnePoint ℂ) =
            seamRightPt i.1 u := by
          rw [hinv]; simp [seamRightPt_def, seamRightComplex_def]
        exact Quotient.sound (Or.inr ⟨i, u, Or.inl
          ⟨by rw [seamLeftPt_def, seamLeftComplex_def]; push_cast; rfl, hR⟩⟩)
      · rfl
    rw [heq]
    have hcont_inv : Continuous (fun w : A₂ ↦ w.1.1⁻¹) :=
      Continuous.inv₀ (continuous_subtype_val.comp continuous_subtype_val) fun w h0 ↦ by
        have := w.1.2.1; rw [h0, norm_zero] at this; norm_num at this
    exact (continuous_handleQuot g).comp
      ((OnePoint.continuous_coe.comp
        (continuous_const.sub (continuous_const.mul hcont_inv))).subtype_mk _)
  have hunion := hC₁.union_of_isClosed hC₂ hA₁ hA₂
  rwa [hcov, continuousOn_univ] at hunion

/-- Open set of `HandleSurface g` forming the source of `handleSeamChart g i`. -/
def handleSeamSource (g : ℕ) (i : Fin g) : Set (HandleSurface g) :=
  seamInvFun g i '' seamChartTarget

theorem mem_handleSeamSource_iff {g : ℕ} {i : Fin g} {q : HandleSurface g} :
    q ∈ handleSeamSource g i ↔
      ∃ (w : ℂ) (hw : w ∈ seamChartTarget),
        q = handleQuot g ⟨seamInvToOnePoint i.1 w, seamInvToOnePoint_mem_handleDomain g i hw⟩ := by
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, seamInvFun_eq hw⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, seamInvFun_eq hw⟩

private lemma seamInv_injective {g : ℕ} (i : Fin g) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ seamChartTarget) (hw₂ : w₂ ∈ seamChartTarget)
    (heq : handleQuot g ⟨seamInvToOnePoint i.1 w₁, seamInvToOnePoint_mem_handleDomain g i hw₁⟩ =
      handleQuot g ⟨seamInvToOnePoint i.1 w₂, seamInvToOnePoint_mem_handleDomain g i hw₂⟩) :
    w₁ = w₂ := by
  rcases handleQuot_eq_iff.mp heq with hsub | ⟨j, u, ⟨_, hR⟩ | ⟨hR, _⟩⟩
  · have h1 : seamInvToOnePoint i.1 w₁ = seamInvToOnePoint i.1 w₂ := congrArg Subtype.val hsub
    obtain ⟨z₁, k₁, hz₁, hc₁, _, hlt₁⟩ := seamInvToOnePoint_dist_lt_one i.1 hw₁
    obtain ⟨z₂, k₂, hz₂, hc₂, _, hlt₂⟩ := seamInvToOnePoint_dist_lt_one i.1 hw₂
    have hzeq : z₁ = z₂ := OnePoint.coe_eq_coe.mp (hz₁.symm.trans (h1.trans hz₂))
    have hk : k₁ = k₂ := eq_of_norm_sub_lt_one hlt₁ (hzeq ▸ hlt₂)
    rcases hc₁ with ⟨ha, rfl, _⟩ | ⟨ha, rfl, _⟩ <;> rcases hc₂ with ⟨hb, rfl, _⟩ | ⟨hb, rfl, _⟩
    · simp only [seamInvToOnePoint, ha, hb, ↓reduceIte, OnePoint.coe_eq_coe] at h1
      have := congrArg (fun z : ℂ ↦ 2 * (z - (4 * (2 * (i.1 : ℝ)) : ℂ))) h1
      simpa [mul_sub, mul_add] using this
    · omega
    · omega
    · simp only [seamInvToOnePoint, not_le.mpr ha, not_le.mpr hb, ↓reduceIte,
        OnePoint.coe_eq_coe] at h1
      have h2 := congrArg (fun z : ℂ ↦ -(2 * (z - (4 * (2 * (i.1 : ℝ) + 1) : ℂ)))) h1
      have hinv : w₁⁻¹ = w₂⁻¹ := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h2
      exact inv_injective hinv
  · exact absurd hR (seamInvToOnePoint_ne_seamRightPt i.1 j.1 hw₂ u)
  · exact absurd hR (seamInvToOnePoint_ne_seamRightPt i.1 j.1 hw₁ u)

theorem isOpen_handleSeamSource (g : ℕ) (i : Fin g) : IsOpen (handleSeamSource g i) := by
  rw [(isQuotientMap_handleQuot g).isOpen_preimage.symm]
  have hpre : handleQuot g ⁻¹' handleSeamSource g i =
      Subtype.val ⁻¹' (OnePoint.some '' (Metric.ball (4 * (2 * i.1 : ℝ) : ℂ) 1 ∪
        Metric.ball (4 * (2 * i.1 + 1 : ℝ) : ℂ) 1)) := by
    ext ⟨x1, hx1⟩
    simp only [mem_preimage, mem_handleSeamSource_iff, mem_image, mem_union, Metric.mem_ball,
      Complex.dist_eq]
    constructor
    · rintro ⟨w, hw, hq⟩
      rcases handleQuot_eq_iff.mp hq with hsub | ⟨j, u, ⟨_, hR⟩ | ⟨hxR, hL⟩⟩
      · obtain ⟨z, k₀, hz, hcase, _, hlt⟩ := seamInvToOnePoint_dist_lt_one i.1 hw
        have hx_eq : x1 = (z : OnePoint ℂ) := (congrArg Subtype.val hsub).trans hz
        rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact ⟨z, Or.inl (by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using hlt), hx_eq.symm⟩
        · exact ⟨z, Or.inr (by
            simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hlt),
            hx_eq.symm⟩
      · exact absurd hR (seamInvToOnePoint_ne_seamRightPt i.1 j.1 hw u)
      · obtain ⟨hij, _⟩ := eq_of_seamInvToOnePoint_eq_seamLeftPt hw hL
        have hxR' : x1 = seamRightPt i.1 u := by rw [← hij]; exact hxR
        rw [hxR', seamRightPt_def]
        exact ⟨_, Or.inr (by
          rw [show (4 * (2 * i.1 + 1 : ℝ) : ℂ) = (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ) by
            push_cast; ring, norm_seamRight_sub]; norm_num), rfl⟩
    · rintro ⟨z, hz | hz, rfl⟩
      · have hdom := (coe_mem_handleDomain_iff g z).mp hx1 ⟨2 * i.1, by omega⟩
        push_cast at hdom
        let w : ℂ := 2 * (z - (4 * (2 * i.1 : ℝ) : ℂ))
        have hwn : ‖w‖ = 2 * ‖z - (4 * (2 * i.1 : ℝ) : ℂ)‖ := by
          dsimp only [w]; rw [norm_mul]; norm_num
        have hdom' : (1 / 2 : ℝ) ≤ ‖z - (4 * (2 * i.1 : ℝ) : ℂ)‖ := by
          simpa [Nat.cast_mul, Nat.cast_ofNat] using hdom
        have hwT : w ∈ seamChartTarget := ⟨by linarith, by linarith⟩
        refine ⟨w, hwT, ?_⟩
        apply congrArg (handleQuot g); apply Subtype.ext
        change (z : OnePoint ℂ) = seamInvToOnePoint i.1 w
        rw [seamInvToOnePoint_def, ite_eq_left (show (1 : ℝ) ≤ ‖w‖ by linarith)]
        congr 1; dsimp only [w]; ring
      · have hdom := (coe_mem_handleDomain_iff g z).mp hx1 ⟨2 * i.1 + 1, by omega⟩
        push_cast at hdom
        let v : ℂ := -(2 * (z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)))
        have hvn : ‖v‖ = 2 * ‖z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖ := by
          dsimp only [v]; rw [norm_neg, norm_mul]; norm_num
        have hdom' : (1 / 2 : ℝ) ≤ ‖z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖ := by
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hdom
        have hv1 : 1 ≤ ‖v‖ := by linarith
        have hv2 : ‖v‖ < 2 := by linarith
        let w : ℂ := v⁻¹
        have hwn : ‖w‖ = ‖v‖⁻¹ := norm_inv v
        have hw_gt : (1 / 2 : ℝ) < ‖w‖ := by
          rw [hwn, one_div]; exact inv_strictAnti₀ (by linarith) hv2
        have hw_le : ‖w‖ ≤ 1 := by rw [hwn]; exact inv_le_one_of_one_le₀ hv1
        have hwT : w ∈ seamChartTarget := ⟨hw_gt, by linarith⟩
        refine ⟨w, hwT, ?_⟩
        by_cases h1 : 1 ≤ ‖w‖
        · have hwn1 : ‖w‖ = 1 := le_antisymm hw_le h1
          let u : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hwn1⟩
          have hstar : star (u : ℂ) = v := by
            have hmul : w * star w = 1 := by
              rw [show star w = starRingEnd ℂ w from rfl, Complex.mul_conj,
                Complex.normSq_eq_norm_sq, hwn1]; simp
            have hwstar : star w = w⁻¹ := eq_inv_of_mul_eq_one_right hmul
            change star w = v; rw [hwstar]; simp [w]
          refine Quotient.sound (Or.inr ⟨i, u, Or.inr ⟨?_, ?_⟩⟩)
          · change (z : OnePoint ℂ) = seamRightPt i.1 u
            rw [seamRightPt_def, seamRightComplex_def, hstar]
            congr 1; dsimp only [v]; push_cast; ring
          · change seamInvToOnePoint i.1 w = seamLeftPt i.1 u
            simp only [seamInvToOnePoint_def, ite_eq_left h1, seamLeftPt_def, seamLeftComplex_def]
            congr 1; push_cast; rfl
        · apply congrArg (handleQuot g); apply Subtype.ext
          change (z : OnePoint ℂ) = seamInvToOnePoint i.1 w
          rw [seamInvToOnePoint_def, ite_eq_right h1]
          congr 1; dsimp only [w, v]; rw [inv_inv]; ring
  rw [hpre]
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _
    (Metric.isOpen_ball.union Metric.isOpen_ball)).preimage continuous_subtype_val

/-- The holomorphic seam chart `handleSeamChart g i : OpenPartialHomeomorph (HandleSurface g) ℂ`
mapping an open collar neighborhood of the `i`-th seam onto `seamChartTarget`. -/
def handleSeamChart (g : ℕ) (i : Fin g) : OpenPartialHomeomorph (HandleSurface g) ℂ where
  toFun q := by
    classical
    exact if hq : q ∈ handleSeamSource g i then (mem_handleSeamSource_iff.mp hq).choose else 0
  invFun := seamInvFun g i
  source := handleSeamSource g i
  target := seamChartTarget
  map_source' q hq := by
    simp only [hq, ↓reduceDIte]; exact (mem_handleSeamSource_iff.mp hq).choose_spec.choose
  map_target' w hw := ⟨w, hw, rfl⟩
  left_inv' q hq := by
    simp only [hq, ↓reduceDIte]
    have hspec := (mem_handleSeamSource_iff.mp hq).choose_spec
    rw [seamInvFun_eq hspec.choose]
    exact hspec.choose_spec.symm
  right_inv' w hw := by
    have hq : seamInvFun g i w ∈ handleSeamSource g i := ⟨w, hw, rfl⟩
    simp only [hq, ↓reduceDIte]
    have hspec := (mem_handleSeamSource_iff.mp hq).choose_spec
    set w' := (mem_handleSeamSource_iff.mp hq).choose
    have hEq : handleQuot g ⟨seamInvToOnePoint i.1 w, seamInvToOnePoint_mem_handleDomain g i hw⟩ =
        handleQuot g ⟨seamInvToOnePoint i.1 w',
          seamInvToOnePoint_mem_handleDomain g i hspec.choose⟩ :=
      (seamInvFun_eq hw).symm.trans hspec.choose_spec
    exact (seamInv_injective i hw hspec.choose hEq).symm
  open_source := isOpen_handleSeamSource g i
  open_target := isOpen_seamChartTarget
  continuousOn_toFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    let pre : Set (handleDomain g) := handleQuot g ⁻¹' handleSeamSource g i
    have hquot_res : IsQuotientMap
        (fun x : pre ↦ (⟨handleQuot g x.1, x.2⟩ : handleSeamSource g i)) :=
      (isQuotientMap_handleQuot g).restrictPreimage_isOpen (isOpen_handleSeamSource g i)
    let F_dom : OnePoint ℂ → ℂ := fun p ↦ OnePoint.elim p 0 fun z ↦
      if ‖z - (4 * (2 * i.1 : ℝ) : ℂ)‖ < 1 then 2 * (z - (4 * (2 * i.1 : ℝ) : ℂ))
      else (-(2 * (z - (4 * (2 * i.1 + 1 : ℝ) : ℂ))))⁻¹
    have hfun : ((handleSeamSource g i).domRestrict
          (fun q ↦ if hq : q ∈ handleSeamSource g i then
            (mem_handleSeamSource_iff.mp hq).choose else 0) ∘
          fun x : pre ↦ (⟨handleQuot g x.1, x.2⟩ : handleSeamSource g i)) =
        fun x : pre ↦ F_dom x.1.1 := by
      ext ⟨x, hx⟩
      change (if hq : handleQuot g x ∈ handleSeamSource g i then
          (mem_handleSeamSource_iff.mp hq).choose else 0) = F_dom x.1
      rw [dite_eq_left (show handleQuot g x ∈ handleSeamSource g i from hx)]
      set w := (mem_handleSeamSource_iff.mp hx).choose
      have hw : w ∈ seamChartTarget := (mem_handleSeamSource_iff.mp hx).choose_spec.choose
      have hq : handleQuot g x = handleQuot g ⟨seamInvToOnePoint i.1 w,
          seamInvToOnePoint_mem_handleDomain g i hw⟩ :=
        (mem_handleSeamSource_iff.mp hx).choose_spec.choose_spec
      rcases handleQuot_eq_iff.mp hq with hsub | ⟨j, u, ⟨_, hR⟩ | ⟨hxR, hL⟩⟩
      · rw [show x.1 = seamInvToOnePoint i.1 w from congrArg Subtype.val hsub]
        obtain ⟨z, k₀, hz, hcase, _, hlt⟩ := seamInvToOnePoint_dist_lt_one i.1 hw
        rw [hz]; unfold F_dom
        rcases hcase with ⟨h1, rfl, _⟩ | ⟨h1, rfl, _⟩
        · have hlt' : ‖z - (4 * (2 * i.1 : ℝ) : ℂ)‖ < 1 := by
            push_cast at hlt ⊢; exact hlt
          simp only [OnePoint.elim_some, ite_eq_left hlt']
          simp only [seamInvToOnePoint, h1, ↓reduceIte, OnePoint.coe_eq_coe] at hz
          rw [← hz]; ring
        · have hnot : ¬ ‖z - (4 * (2 * i.1 : ℝ) : ℂ)‖ < 1 := by
            intro hlt'
            have hlt'' : ‖z - (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
              push_cast; push_cast at hlt'; exact hlt'
            have := eq_of_norm_sub_lt_one hlt hlt''; omega
          simp only [OnePoint.elim_some, ite_eq_right hnot]
          simp only [seamInvToOnePoint, not_le.mpr h1, ↓reduceIte, OnePoint.coe_eq_coe] at hz
          rw [← hz, sub_sub_cancel_left, mul_neg, neg_neg,
            show (2 : ℂ) * ((1 / 2 : ℂ) * w⁻¹) = w⁻¹ by ring, inv_inv]
      · exact absurd hR (seamInvToOnePoint_ne_seamRightPt i.1 j.1 hw u)
      · obtain ⟨hij, hwu⟩ := eq_of_seamInvToOnePoint_eq_seamLeftPt hw hL
        rw [hxR, hij, hwu, seamRightPt_def]; unfold F_dom
        have hnot : ¬ ‖seamRightComplex i.1 u - (4 * (2 * (i.1 : ℝ)) : ℂ)‖ < 1 := by
          intro hlt'
          have hlt2 : ‖seamRightComplex i.1 u - (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
            rw [norm_seamRight_sub]; norm_num
          have hlt1 : ‖seamRightComplex i.1 u - (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
            push_cast; push_cast at hlt'; exact hlt'
          have := eq_of_norm_sub_lt_one hlt2 hlt1; omega
        have hnot' : ¬ ‖seamRightComplex i.1 u - (4 * (2 * i.1 : ℝ) : ℂ)‖ < 1 := by
          simpa [Nat.cast_mul, Nat.cast_ofNat] using hnot
        rw [OnePoint.elim_some, ite_eq_right hnot', seamRightComplex_def]
        push_cast
        rw [sub_sub_cancel_left, mul_neg, neg_neg,
          show (2 : ℂ) * ((1 / 2 : ℂ) * star (u : ℂ)) = star (u : ℂ) by ring]
        have hmul : (u : ℂ) * star (u : ℂ) = 1 := by
          rw [show star (u : ℂ) = starRingEnd ℂ (u : ℂ) from rfl, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
        exact eq_inv_of_mul_eq_one_right (by rwa [mul_comm])
    rw [hquot_res.continuous_iff, hfun, continuous_iff_continuousAt]
    rintro ⟨⟨x1, hx1⟩, hx⟩
    have hpre_mem : x1 ∈ OnePoint.some '' (Metric.ball (4 * (2 * i.1 : ℝ) : ℂ) 1 ∪
        Metric.ball (4 * (2 * i.1 + 1 : ℝ) : ℂ) 1) := by
      obtain ⟨w, hw, hq⟩ := mem_handleSeamSource_iff.mp hx
      rcases handleQuot_eq_iff.mp hq with hsub | ⟨j, u, ⟨_, hR⟩ | ⟨hxR, hL⟩⟩
      · obtain ⟨z, k₀, hz, hcase, _, hlt⟩ := seamInvToOnePoint_dist_lt_one i.1 hw
        have hx_eq : x1 = (z : OnePoint ℂ) := (congrArg Subtype.val hsub).trans hz
        rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact ⟨z, Or.inl (by
            rw [Metric.mem_ball, Complex.dist_eq]; push_cast at hlt ⊢; exact hlt), hx_eq.symm⟩
        · exact ⟨z, Or.inr (by
            rw [Metric.mem_ball, Complex.dist_eq]; push_cast at hlt ⊢; exact hlt), hx_eq.symm⟩
      · exact absurd hR (seamInvToOnePoint_ne_seamRightPt i.1 j.1 hw u)
      · obtain ⟨hij, _⟩ := eq_of_seamInvToOnePoint_eq_seamLeftPt hw hL
        have hxR' : x1 = seamRightPt i.1 u := by rw [← hij]; exact hxR
        rw [hxR', seamRightPt_def]
        exact ⟨seamRightComplex i.1 u, Or.inr (by
          rw [Metric.mem_ball, Complex.dist_eq]
          have hsub := norm_seamRight_sub i.1 u
          push_cast at hsub ⊢; rw [hsub]; norm_num), rfl⟩
    rcases hpre_mem with ⟨z, hz | hz, rfl⟩
    · have hcont : ContinuousAt F_dom (z : OnePoint ℂ) := by
        rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)]
        refine (show ContinuousAt (fun z' : ℂ ↦ (2 : ℂ) * (z' - (4 * (2 * i.1 : ℝ) : ℂ))) z by
          fun_prop).congr
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun z' hz' ↦ ?_)
        have hlt : ‖z' - (4 * (2 * i.1 : ℝ) : ℂ)‖ < 1 := by
          rw [Metric.mem_ball, Complex.dist_eq] at hz'; push_cast at hz' ⊢; exact hz'
        change 2 * (z' - (4 * (2 * i.1 : ℝ) : ℂ)) = F_dom (z' : OnePoint ℂ)
        dsimp only [F_dom]; rw [OnePoint.elim_some, ite_eq_left hlt]
      exact ContinuousAt.comp (g := F_dom) (f := fun y : pre ↦ y.1.1) hcont
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    · have hdom := (coe_mem_handleDomain_iff g z).mp hx1 ⟨2 * i.1 + 1, by omega⟩
      push_cast at hdom
      have hne : -(2 * (z - (4 * (2 * i.1 + 1 : ℝ) : ℂ))) ≠ 0 := by
        intro h0
        have hnorm0 : ‖-(2 * (z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)))‖ = 0 := by rw [h0, norm_zero]
        rw [norm_neg, norm_mul] at hnorm0; norm_num at hnorm0
        have hnorm0' : ‖z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖ = 0 := by
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hnorm0
        have hdom' : (1 / 2 : ℝ) ≤ ‖z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖ := by
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hdom
        linarith
      have hcont : ContinuousAt F_dom (z : OnePoint ℂ) := by
        rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)]
        refine (((continuousAt_id.sub continuousAt_const).const_mul _).neg.inv₀ hne).congr
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun z' hz' ↦ ?_)
        have hlt : ‖z' - (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
          rw [Metric.mem_ball, Complex.dist_eq] at hz'; push_cast at hz' ⊢; exact hz'
        have hnot : ¬ ‖z' - (4 * (2 * i.1 : ℝ) : ℂ)‖ < 1 := by
          intro hlt'
          have hlt'' : ‖z' - (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
            push_cast; push_cast at hlt'; exact hlt'
          have := eq_of_norm_sub_lt_one hlt hlt''; omega
        change (-(2 * (z' - (4 * (2 * i.1 + 1 : ℝ) : ℂ))))⁻¹ = F_dom (z' : OnePoint ℂ)
        dsimp only [F_dom]; rw [OnePoint.elim_some, ite_eq_right hnot]
      exact ContinuousAt.comp (g := F_dom) (f := fun y : pre ↦ y.1.1) hcont
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  continuousOn_invFun := continuousOn_seamInv g i

@[simp]
theorem handleSeamChart_symm_apply (g : ℕ) (i : Fin g) {w : ℂ} (hw : w ∈ seamChartTarget) :
    (handleSeamChart g i).symm w =
      handleQuot g ⟨seamInvToOnePoint i.1 w, seamInvToOnePoint_mem_handleDomain g i hw⟩ :=
  seamInvFun_eq hw

theorem handleSeamChart_apply_symm (g : ℕ) (i : Fin g) {w : ℂ} (hw : w ∈ seamChartTarget) :
    handleSeamChart g i ((handleSeamChart g i).symm w) = w :=
  (handleSeamChart g i).right_inv hw

theorem mem_atlas_cover (g : ℕ) (q : HandleSurface g) :
    q ∈ handleAmbientSource g ∨ q ∈ handleInftySource g ∨
      ∃ i : Fin g, q ∈ handleSeamSource g i := by
  obtain ⟨⟨x1, hx1⟩, rfl⟩ := handleQuot_surjective g q
  induction x1 using OnePoint.rec with
  | infty =>
    right; left
    exact mem_handleInftySource_iff.mpr
      ⟨0, Metric.mem_ball_self (by positivity [handleInftyRadius_pos g]),
        by simp [inftyInvToOnePoint_def]⟩
  | coe z =>
    by_cases hz : z ∈ handleAmbientTarget g
    · left; exact mem_handleAmbientSource_iff.mpr ⟨z, hz, rfl⟩
    · right; right
      have hdom := (coe_mem_handleDomain_iff g z).mp hx1
      have hnot : ¬ ∀ k : Fin (2 * g), (1 / 2 : ℝ) < ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := hz
      push Not at hnot; obtain ⟨k, hk⟩ := hnot
      have hnorm : ‖z - (4 * (k.1 : ℝ) : ℂ)‖ = 1 / 2 := le_antisymm hk (hdom k)
      let i : Fin g := ⟨k.1 / 2, by omega⟩
      refine ⟨i, ?_⟩
      by_cases heven : k.1 % 2 = 0
      · have hk_eq : k.1 = 2 * i.1 := by dsimp only [i]; omega
        let w : ℂ := 2 * (z - (4 * (2 * i.1 : ℝ) : ℂ))
        have hwn : ‖w‖ = 1 := by
          dsimp only [w]; rw [norm_mul]
          have hsub : ‖z - (4 * (2 * i.1 : ℝ) : ℂ)‖ = 1 / 2 := by
            simpa [hk_eq, Nat.cast_mul, Nat.cast_ofNat] using hnorm
          rw [hsub]; norm_num
        refine mem_handleSeamSource_iff.mpr ⟨w, ⟨by linarith, by linarith⟩, ?_⟩
        apply congrArg (handleQuot g); apply Subtype.ext
        simp only [seamInvToOnePoint, hwn.ge, ↓reduceIte, w]; congr 1; ring
      · have hk_eq : k.1 = 2 * i.1 + 1 := by dsimp only [i]; omega
        let v : ℂ := -(2 * (z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)))
        have hvn : ‖v‖ = 1 := by
          dsimp only [v]; rw [norm_neg, norm_mul]
          have hsub : ‖z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖ = 1 / 2 := by
            simpa [hk_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hnorm
          rw [hsub]; norm_num
        let u : Circle := ⟨star v, mem_sphere_zero_iff_norm.mpr (by rw [norm_star, hvn])⟩
        refine mem_handleSeamSource_iff.mpr ⟨(u : ℂ),
          ⟨by rw [Circle.norm_coe]; norm_num, by rw [Circle.norm_coe]; norm_num⟩, ?_⟩
        exact Quotient.sound (Or.inr ⟨i, u, Or.inr
          ⟨by rw [seamRightPt_def, seamRightComplex_def]
              change (z : OnePoint ℂ) = ((4 * ((2 * i.1 + 1 : ℕ) : ℝ) -
                (1 / 2 : ℂ) * star (star v) : ℂ) : OnePoint ℂ)
              rw [star_star]; congr 1; dsimp only [v]; push_cast; ring,
           by simp [seamInvToOnePoint, Circle.norm_coe, seamLeftPt_def, seamLeftComplex_def]⟩⟩)

theorem disjoint_handleSeamSource {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    Disjoint (handleSeamSource g i) (handleSeamSource g j) := by
  rw [Set.disjoint_left]
  intro q hqi hqj
  obtain ⟨w₁, hw₁, rfl⟩ := mem_handleSeamSource_iff.mp hqi
  obtain ⟨w₂, hw₂, hEq⟩ := mem_handleSeamSource_iff.mp hqj
  obtain ⟨z₁, k₁, hz₁, hc₁, _, hlt₁⟩ := seamInvToOnePoint_dist_lt_one i.1 hw₁
  obtain ⟨z₂, k₂, hz₂, hc₂, _, hlt₂⟩ := seamInvToOnePoint_dist_lt_one j.1 hw₂
  have hk_ne : k₁ ≠ k₂ := by
    have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    rcases hc₁ with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      rcases hc₂ with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
  rcases handleQuot_eq_iff.mp hEq with hsub | ⟨m, u, ⟨_, hR⟩ | ⟨hR, _⟩⟩
  · have hzeq : z₁ = z₂ := OnePoint.coe_eq_coe.mp
      (hz₁.symm.trans ((congrArg Subtype.val hsub).trans hz₂))
    exact hk_ne (eq_of_norm_sub_lt_one hlt₁ (hzeq ▸ hlt₂))
  · exact absurd hR (seamInvToOnePoint_ne_seamRightPt j.1 m.1 hw₂ u)
  · exact absurd hR (seamInvToOnePoint_ne_seamRightPt i.1 m.1 hw₁ u)

theorem disjoint_handleInftySource_handleSeamSource (g : ℕ) (i : Fin g) :
    Disjoint (handleInftySource g) (handleSeamSource g i) := by
  rw [Set.disjoint_left]
  intro q hqinf hqseam
  obtain ⟨w₁, hw₁, rfl⟩ := mem_handleInftySource_iff.mp hqinf
  obtain ⟨w₂, hw₂, hEq⟩ := mem_handleSeamSource_iff.mp hqseam
  have h1 : inftyInvToOnePoint w₁ = seamInvToOnePoint i.1 w₂ := congrArg Subtype.val
    (handleGluingRel_eq_of_mem_handleComplDisks
      (inftyInvToOnePoint_mem_handleComplDisks g hw₁) (handleQuot_eq_iff.mp hEq))
  obtain ⟨z₂, k₂, hz₂, hc₂, _, hlt₂⟩ := seamInvToOnePoint_dist_lt_one i.1 hw₂
  have hk2_lt : k₂ < 2 * g := by rcases hc₂ with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
  rw [inftyInvToOnePoint_def] at h1
  split_ifs at h1 with h0
  · exact OnePoint.coe_ne_infty z₂ (hz₂.symm.trans h1.symm)
  · have hwn : ‖w₁‖ < 1 / handleInftyRadius g := by simpa [Metric.mem_ball] using hw₁
    have hinv : handleInftyRadius g < ‖w₁⁻¹‖ := by
      rw [norm_inv, one_div] at *
      exact lt_inv_of_lt_inv₀ (norm_pos_iff.mpr h0) hwn
    have hgt := one_lt_norm_sub_of_inftyRadius hinv ⟨k₂, hk2_lt⟩
    rw [OnePoint.coe_eq_coe.mp (h1.trans hz₂)] at hgt
    linarith

instance instT2SpaceHandleSurface (g : ℕ) : T2Space (HandleSurface g) where
  t2 q₁ q₂ hne := by
    have sep_in_chart : ∀ (a b : HandleSurface g) (φ : OpenPartialHomeomorph (HandleSurface g) ℂ),
        a ∈ φ.source → b ∈ φ.source → a ≠ b →
        ∃ u v, IsOpen u ∧ IsOpen v ∧ a ∈ u ∧ b ∈ v ∧ Disjoint u v := by
      intro a b φ h1 h2 hab
      obtain ⟨U, V, hUo, hVo, hU1, hV2, hUV⟩ :=
        t2_separation (show φ a ≠ φ b from fun h ↦ hab (φ.injOn h1 h2 h))
      exact ⟨φ.source ∩ φ ⁻¹' U, φ.source ∩ φ ⁻¹' V,
        φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hUo,
        φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hVo,
        ⟨h1, hU1⟩, ⟨h2, hV2⟩, (hUV.preimage φ).mono inter_subset_right inter_subset_right⟩
    have sep_ambient_seam : ∀ (a b : HandleSurface g) (i : Fin g),
        a ∈ handleAmbientSource g → b ∈ handleSeamSource g i → a ≠ b →
        ∃ u v, IsOpen u ∧ IsOpen v ∧ a ∈ u ∧ b ∈ v ∧ Disjoint u v := by
      intro a b i ha hb hab
      by_cases hb_amb : b ∈ handleAmbientSource g
      · exact sep_in_chart a b (handleAmbientChart g) ha hb_amb hab
      · let z : ℂ := handleAmbientChart g a
        have hz : z ∈ handleAmbientTarget g := (handleAmbientChart g).map_source ha
        have h1 : (1 / 2 : ℝ) < ‖z - (4 * (2 * i.1 : ℝ) : ℂ)‖ := by
          have := hz ⟨2 * i.1, by omega⟩
          simpa [Nat.cast_mul, Nat.cast_ofNat] using this
        have h2 : (1 / 2 : ℝ) < ‖z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖ := by
          have := hz ⟨2 * i.1 + 1, by omega⟩
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using this
        let ε : ℝ := min (1 / 4) (min ((‖z - (4 * (2 * i.1 : ℝ) : ℂ)‖ - 1 / 2) / 2)
          ((‖z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖ - 1 / 2) / 2))
        have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
        have hε1 : ε < ‖z - (4 * (2 * i.1 : ℝ) : ℂ)‖ - 1 / 2 :=
          lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
        have hε2 : ε < ‖z - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖ - 1 / 2 :=
          lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
        let W_seam : Set ℂ := {w : ℂ | (1 + ε)⁻¹ < ‖w‖ ∧ ‖w‖ < 1 + ε}
        let W_amb : Set ℂ := {z' : ℂ | 1 / 2 + ε < ‖z' - (4 * (2 * i.1 : ℝ) : ℂ)‖ ∧
            1 / 2 + ε < ‖z' - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖}
        have hb_norm : ‖handleSeamChart g i b‖ = 1 := by
          set w := handleSeamChart g i b
          have hw : w ∈ seamChartTarget := (handleSeamChart g i).map_source hb
          have hbq : b = handleQuot g ⟨seamInvToOnePoint i.1 w,
              seamInvToOnePoint_mem_handleDomain g i hw⟩ := by
            have hl := ((handleSeamChart g i).left_inv hb).symm
            rwa [handleSeamChart_symm_apply g i hw] at hl
          by_contra hne1; apply hb_amb
          obtain ⟨zb, kb, hzb, hcb, _, hltb⟩ := seamInvToOnePoint_dist_lt_one i.1 hw
          have hgt_kb : (1 / 2 : ℝ) < ‖zb - (4 * (kb : ℝ) : ℂ)‖ := by
            rcases hcb with ⟨hge, _, hn⟩ | ⟨hlt, _, hn⟩
            · have : 1 < ‖w‖ := lt_of_le_of_ne hge (Ne.symm hne1); linarith
            · have : 1 < ‖w‖⁻¹ := one_lt_inv₀ (by linarith [hw.1]) |>.mpr hlt; linarith
          refine mem_handleAmbientSource_iff.mpr
            ⟨zb, fun k ↦ ?_, by rw [hbq]; congr 1; exact Subtype.ext hzb⟩
          by_cases hk : k.1 = kb
          · rw [hk]; exact hgt_kb
          · linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hk) hltb]
        refine ⟨(handleAmbientChart g).source ∩ (handleAmbientChart g) ⁻¹' W_amb,
          (handleSeamChart g i).source ∩ (handleSeamChart g i) ⁻¹' W_seam,
          (handleAmbientChart g).continuousOn_toFun.isOpen_inter_preimage
            (handleAmbientChart g).open_source
            ((isOpen_lt continuous_const
                (continuous_norm.comp (continuous_id.sub continuous_const))).inter
              (isOpen_lt continuous_const
                (continuous_norm.comp (continuous_id.sub continuous_const)))),
          (handleSeamChart g i).continuousOn_toFun.isOpen_inter_preimage
            (handleSeamChart g i).open_source
            ((isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt continuous_norm continuous_const)),
          ⟨ha, ⟨by linarith, by linarith⟩⟩,
          ⟨hb, by
            change (1 + ε)⁻¹ < ‖handleSeamChart g i b‖ ∧ ‖handleSeamChart g i b‖ < 1 + ε
            rw [hb_norm]; exact ⟨inv_lt_one_of_one_lt₀ (by linarith), by linarith⟩⟩, ?_⟩
        rw [Set.disjoint_left]; rintro x ⟨hxa, hxWa⟩ ⟨hxs, hxWs⟩
        set z' := handleAmbientChart g x
        have hz' : z' ∈ handleAmbientTarget g := (handleAmbientChart g).map_source hxa
        set w' := handleSeamChart g i x
        have hw' : w' ∈ seamChartTarget := (handleSeamChart g i).map_source hxs
        have hx_amb : x = handleQuot g ⟨(z' : OnePoint ℂ), handleComplDisks_subset_handleDomain g
            ((coe_mem_handleComplDisks_iff g z').mpr hz')⟩ := by
          have hl := ((handleAmbientChart g).left_inv hxa).symm
          rwa [handleAmbientChart_symm_apply g hz'] at hl
        have hx_seam : x = handleQuot g
            ⟨seamInvToOnePoint i.1 w', seamInvToOnePoint_mem_handleDomain g i hw'⟩ := by
          have hl := ((handleSeamChart g i).left_inv hxs).symm
          rwa [handleSeamChart_symm_apply g i hw'] at hl
        have hx_eq := hx_amb.symm.trans hx_seam
        have hz_eq : (z' : OnePoint ℂ) = seamInvToOnePoint i.1 w' := congrArg Subtype.val
          (handleGluingRel_eq_of_mem_handleComplDisks
            ((coe_mem_handleComplDisks_iff g z').mpr hz') (handleQuot_eq_iff.mp hx_eq))
        obtain ⟨z'', k'', hz'', hc'', _, _⟩ := seamInvToOnePoint_dist_lt_one i.1 hw'
        have hzz : z' = z'' := OnePoint.coe_eq_coe.mp (hz_eq.trans hz'')
        rcases hc'' with ⟨_, rfl, hnorm⟩ | ⟨_, rfl, hnorm⟩
        · rw [← hzz] at hnorm
          have hnorm' : ‖z' - (4 * (2 * i.1 : ℝ) : ℂ)‖ = 1 / 2 * ‖w'‖ := by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using hnorm
          linarith [hxWs.2, hxWa.1]
        · have hinv : ‖w'‖⁻¹ < 1 + ε :=
            (inv_lt_comm₀ (by linarith [hw'.1]) (by linarith)).mpr hxWs.1
          rw [← hzz] at hnorm
          have hnorm' : ‖z' - (4 * (2 * i.1 + 1 : ℝ) : ℂ)‖ = 1 / 2 * ‖w'‖⁻¹ := by
            simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hnorm
          linarith [hxWa.2]
    have sep_ambient_infty : ∀ (a b : HandleSurface g),
        a ∈ handleAmbientSource g → b ∈ handleInftySource g → a ≠ b →
        ∃ u v, IsOpen u ∧ IsOpen v ∧ a ∈ u ∧ b ∈ v ∧ Disjoint u v := by
      intro a b ha hb hab
      by_cases hb_amb : b ∈ handleAmbientSource g
      · exact sep_in_chart a b (handleAmbientChart g) ha hb_amb hab
      · let z : ℂ := handleAmbientChart g a
        let M : ℝ := max (‖z‖ + 1) (handleInftyRadius g + 1)
        have hM : 0 < M := lt_of_lt_of_le (by linarith [norm_nonneg z]) (le_max_left _ _)
        have hb0 : handleInftyChart g b = 0 := by
          set w := handleInftyChart g b
          have hw : w ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g) :=
            (handleInftyChart g).map_source hb
          have hbq : b = handleQuot g ⟨inftyInvToOnePoint w,
              handleComplDisks_subset_handleDomain g
                (inftyInvToOnePoint_mem_handleComplDisks g hw)⟩ := by
            have hl := ((handleInftyChart g).left_inv hb).symm
            rwa [handleInftyChart_symm_apply g hw] at hl
          by_contra hw0; apply hb_amb
          have hmem := inftyInvToOnePoint_mem_handleComplDisks g hw
          simp only [inftyInvToOnePoint_def, hw0, ↓reduceIte, coe_mem_handleComplDisks_iff] at hmem
          refine mem_handleAmbientSource_iff.mpr ⟨w⁻¹, hmem, ?_⟩
          rw [hbq]; congr 1; apply Subtype.ext; simp [inftyInvToOnePoint_def, hw0]
        refine ⟨(handleAmbientChart g).source ∩ (handleAmbientChart g) ⁻¹' Metric.ball 0 M,
          (handleInftyChart g).source ∩ (handleInftyChart g) ⁻¹' Metric.ball 0 (1 / M),
          (handleAmbientChart g).continuousOn_toFun.isOpen_inter_preimage
            (handleAmbientChart g).open_source Metric.isOpen_ball,
          (handleInftyChart g).continuousOn_toFun.isOpen_inter_preimage
            (handleInftyChart g).open_source Metric.isOpen_ball,
          ⟨ha, by
            rw [mem_preimage, Metric.mem_ball, dist_zero_right]
            linarith [le_max_left (‖z‖ + 1) (handleInftyRadius g + 1)]⟩,
          ⟨hb, by
            rw [mem_preimage, hb0, Metric.mem_ball, dist_zero_right, norm_zero]; positivity⟩, ?_⟩
        rw [Set.disjoint_left]; rintro x ⟨hxa, hxMa⟩ ⟨hxi, hxMi⟩
        set z' := handleAmbientChart g x
        have hz' : z' ∈ handleAmbientTarget g := (handleAmbientChart g).map_source hxa
        set w' := handleInftyChart g x
        have hw' : w' ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g) :=
          (handleInftyChart g).map_source hxi
        have hx_amb : x = handleQuot g ⟨(z' : OnePoint ℂ), handleComplDisks_subset_handleDomain g
            ((coe_mem_handleComplDisks_iff g z').mpr hz')⟩ := by
          have hl := ((handleAmbientChart g).left_inv hxa).symm
          rwa [handleAmbientChart_symm_apply g hz'] at hl
        have hx_inf : x = handleQuot g ⟨inftyInvToOnePoint w',
            handleComplDisks_subset_handleDomain g
              (inftyInvToOnePoint_mem_handleComplDisks g hw')⟩ := by
          have hl := ((handleInftyChart g).left_inv hxi).symm
          rwa [handleInftyChart_symm_apply g hw'] at hl
        have hx_eq := hx_amb.symm.trans hx_inf
        have hz_eq : (z' : OnePoint ℂ) = inftyInvToOnePoint w' := congrArg Subtype.val
          (handleGluingRel_eq_of_mem_handleComplDisks
            ((coe_mem_handleComplDisks_iff g z').mpr hz') (handleQuot_eq_iff.mp hx_eq))
        rw [inftyInvToOnePoint_def] at hz_eq
        split_ifs at hz_eq with h0
        · exact OnePoint.coe_ne_infty z' hz_eq
        · have hc : z' = w'⁻¹ := OnePoint.coe_eq_coe.mp hz_eq
          have h1 : ‖z'‖ < M := by simpa [Metric.mem_ball] using hxMa
          have h2 : ‖w'‖ < 1 / M := by simpa [Metric.mem_ball] using hxMi
          have h3 : M < ‖w'⁻¹‖ := by
            rw [norm_inv, one_div] at *
            exact lt_inv_of_lt_inv₀ (norm_pos_iff.mpr h0) h2
          rw [← hc] at h3; linarith
    rcases mem_atlas_cover g q₁ with h1 | h1 | ⟨i, h1⟩ <;>
    rcases mem_atlas_cover g q₂ with h2 | h2 | ⟨j, h2⟩
    · exact sep_in_chart q₁ q₂ (handleAmbientChart g) h1 h2 hne
    · exact sep_ambient_infty q₁ q₂ h1 h2 hne
    · exact sep_ambient_seam q₁ q₂ j h1 h2 hne
    · obtain ⟨u, v, hu, hv, h2u, h1v, hd⟩ := sep_ambient_infty q₂ q₁ h2 h1 hne.symm
      exact ⟨v, u, hv, hu, h1v, h2u, hd.symm⟩
    · exact sep_in_chart q₁ q₂ (handleInftyChart g) h1 h2 hne
    · exact ⟨handleInftySource g, handleSeamSource g j, isOpen_handleInftySource g,
        isOpen_handleSeamSource g j, h1, h2, disjoint_handleInftySource_handleSeamSource g j⟩
    · obtain ⟨u, v, hu, hv, h2u, h1v, hd⟩ := sep_ambient_seam q₂ q₁ i h2 h1 hne.symm
      exact ⟨v, u, hv, hu, h1v, h2u, hd.symm⟩
    · exact ⟨handleSeamSource g i, handleInftySource g, isOpen_handleSeamSource g i,
        isOpen_handleInftySource g, h1, h2, (disjoint_handleInftySource_handleSeamSource g i).symm⟩
    · by_cases hij : i = j
      · subst hij; exact sep_in_chart q₁ q₂ (handleSeamChart g i) h1 h2 hne
      · exact ⟨handleSeamSource g i, handleSeamSource g j, isOpen_handleSeamSource g i,
          isOpen_handleSeamSource g j, h1, h2, disjoint_handleSeamSource hij⟩

/-- Explicit `ChartedSpace ℂ (HandleSurface g)` structure given by the holomorphic atlas
`{handleAmbientChart g, handleInftyChart g} ∪ Set.range (handleSeamChart g)`. -/
instance instChartedSpaceHandleSurface (g : ℕ) : ChartedSpace ℂ (HandleSurface g) where
  atlas := {handleAmbientChart g, handleInftyChart g} ∪ Set.range (handleSeamChart g)
  chartAt q := by
    classical
    exact if q ∈ handleAmbientSource g then handleAmbientChart g
      else if q ∈ handleInftySource g then handleInftyChart g
      else if h : ∃ i : Fin g, q ∈ handleSeamSource g i then handleSeamChart g h.choose
      else handleAmbientChart g
  mem_chart_source q := by
    classical
    split_ifs with h1 h2 h3
    · exact h1
    · exact h2
    · exact h3.choose_spec
    · exfalso
      rcases mem_atlas_cover g q with ha | hi | hs
      · exact h1 ha
      · exact h2 hi
      · exact h3 hs
  chart_mem_atlas q := by
    classical
    split_ifs with h1 h2 h3
    · left; left; rfl
    · left; right; rfl
    · right; exact ⟨h3.choose, rfl⟩
    · left; left; rfl

end SeamAtlas

end TopologicalSpace
