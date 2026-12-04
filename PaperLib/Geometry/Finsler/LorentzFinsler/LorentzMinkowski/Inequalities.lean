module

public import PaperLib.Geometry.Finsler.LorentzFinsler.LorentzMinkowski.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv

/-!
# Segment Concavity, Reverse Triangle Inequality, and Reverse Cauchy--Schwarz

This module establishes the fundamental convex-analytic inequalities for Lorentz--Finsler conic
Lagrangians on convex open positive cones:

- **Segment `C^2` regularity and second-derivative concavity**: first and second derivatives of
  $s \mapsto F_L((1 - s) u + s v)$ on $[0, 1]$, nonpositivity of the second derivative, and strict
  negativity whenever $v \notin \mathbb{R}_{>0} u$.
- **Concavity, indicatrix convexity, and reverse inequalities**: concavity of $F_L$, convexity of
  the future indicatrix body $\mathcal{B}_C(L)$, absence of nontrivial line segments in the future
  unit indicatrix $\mathcal{S}_C(L)$, the reverse triangle inequality
  $F_L(u) + F_L(v) \le F_L(u + v)$, and the reverse Cauchy--Schwarz inequality
  $F_L(u) F_L(v) \le DL_u(v) = g_u(u, v)$ with positive-ray equality characterization.

## Main declarations

- `LorentzFinsler.IsLorentzFinslerConeLagrangian.contDiffOn_finslerLength_segment`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.hasDerivAt_finslerLength_segment`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.hasDerivAt_deriv_finslerLength_segment`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.concaveOn_finslerLength`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.convex_futureIndicatrixBody`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.finslerLength_add_le`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.finslerLength_add_eq_iff`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.finslerLength_mul_le_fderiv`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.finslerLength_mul_eq_fderiv_iff`.
-/

public section

open Set

namespace PaperLib.LorentzFinsler

/-! ### 3. Segment Concavity, Reverse Triangle Inequality, and Reverse Cauchy--Schwarz -/

section ReverseCauchySchwarz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mvt_linear_sub {φ φ' : ℝ → ℝ} (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s) :
    ContinuousOn (fun s ↦ φ s - φ 0 - s * φ' 0) (Icc 0 1) ∧
    ∀ s ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt (fun t ↦ φ t - φ 0 - t * φ' 0) (φ' s - φ' 0)
        (interior (Icc (0 : ℝ) 1)) s := by
  refine ⟨fun s hs ↦ (((hφ s hs).continuousAt.sub continuousAt_const).sub
    (continuousAt_id.mul continuousAt_const)).continuousWithinAt, ?_⟩
  rw [interior_Icc]; intro s hs
  have hd : HasDerivAt (fun t ↦ φ t - φ 0 - t * φ' 0) (φ' s - 0 - (1 * φ' 0 + s * 0)) s :=
    ((hφ s ⟨hs.1.le, hs.2.le⟩).sub (hasDerivAt_const s (φ 0))).sub
      ((hasDerivAt_id s).mul (hasDerivAt_const s (φ' 0)))
  simpa using hd.hasDerivWithinAt

private lemma mvt_nonpos_of_hasDerivAt2 {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s)
    (hnonpos : ∀ s ∈ Icc (0 : ℝ) 1, φ'' s ≤ 0) : φ 1 - φ 0 - φ' 0 ≤ 0 := by
  have hanti : ∀ s ∈ Icc (0 : ℝ) 1, φ' s ≤ φ' 0 := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs0; · exact le_rfl
    · exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s)
        (fun t ht ↦ (hφ' t ⟨ht.1, ht.2.trans hs.2⟩).continuousAt.continuousWithinAt)
        (by rw [interior_Icc]; exact fun t ht ↦
          (hφ' t ⟨ht.1.le, ht.2.le.trans hs.2⟩).hasDerivWithinAt)
        (by rw [interior_Icc]; exact fun t ht ↦ hnonpos t ⟨ht.1.le, ht.2.le.trans hs.2⟩)
        (left_mem_Icc.mpr hs0.le) (right_mem_Icc.mpr hs0.le) hs0.le
  obtain ⟨hg_cont, hg_deriv⟩ := mvt_linear_sub hφ
  simpa using antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1) hg_cont hg_deriv
    (by rw [interior_Icc]; exact fun s hs ↦ sub_nonpos.mpr (hanti s ⟨hs.1.le, hs.2.le⟩))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

private lemma mvt_neg_of_hasDerivAt2 {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s)
    (hneg : ∀ s ∈ Icc (0 : ℝ) 1, φ'' s < 0) : φ 1 - φ 0 - φ' 0 < 0 := by
  have hstrict : ∀ s ∈ Ioo (0 : ℝ) 1, φ' s < φ' 0 := fun s hs ↦
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 s)
      (fun t ht ↦ (hφ' t ⟨ht.1, ht.2.trans hs.2.le⟩).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact fun t ht ↦
        (hφ' t ⟨ht.1.le, ht.2.le.trans hs.2.le⟩).hasDerivWithinAt)
      (by rw [interior_Icc]; exact fun t ht ↦ hneg t ⟨ht.1.le, ht.2.le.trans hs.2.le⟩)
      (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
  obtain ⟨hg_cont, hg_deriv⟩ := mvt_linear_sub hφ
  simpa using strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (0 : ℝ) 1) hg_cont hg_deriv
    (by rw [interior_Icc]; exact fun s hs ↦ sub_neg.mpr (hstrict s hs))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

namespace IsLorentzFinslerConeLagrangian
variable {C : Set E} {L : E → ℝ}

private lemma hasDerivAt_segment (u v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) • u + t • v) (v - u) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • u) ((-1 : ℝ) • u) s := by
    simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const u
  refine (h1.add ((hasDerivAt_id s).smul_const v)).congr_deriv ?_
  rw [neg_one_smul, one_smul, sub_eq_neg_add]

/-- Along any closed segment `s ↦ (1 - s) • u + s • v` (`u, v ∈ C`) in a convex open positive
cone `C`, `s ↦ finslerLength L ((1 - s) • u + s • v)` is `C^2` on `Icc 0 1`. -/
theorem contDiffOn_finslerLength_segment (h : IsLorentzFinslerConeLagrangian C L)
    (hC_conv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    ContDiffOn ℝ 2 (fun s : ℝ ↦ finslerLength L ((1 - s) • u + s • v)) (Icc 0 1) :=
  h.contDiffOn_finslerLength.comp
    ((((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffOn)
    fun s hs ↦ hC_conv hu hv (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)

/-- First derivative of `s ↦ finslerLength L ((1 - s) • u + s • v)` on `[0, 1]`. -/
theorem hasDerivAt_finslerLength_segment (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ finslerLength L ((1 - t) • u + t • v))
      (fderiv ℝ L ((1 - s) • u + s • v) (v - u) / finslerLength L ((1 - s) • u + s • v)) s := by
  have hγs : (1 - s) • u + s • v ∈ C := hconv hu hv (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hFDeriv := hasFDerivAt_finslerLength (h.differentiableAt hγs).hasFDerivAt (h.pos hγs)
  refine (hFDeriv.comp_hasDerivAt s (hasDerivAt_segment u v s)).congr_deriv ?_
  simp [div_eq_inv_mul]

/-- Second derivative of `s ↦ finslerLength L ((1 - s) • u + s • v)` on `[0, 1]`. -/
theorem hasDerivAt_deriv_finslerLength_segment (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ ↦
        fderiv ℝ L ((1 - t) • u + t • v) (v - u) / finslerLength L ((1 - t) • u + t • v))
      ((2 * L ((1 - s) • u + s • v) *
          fundamentalTensor L ((1 - s) • u + s • v) (v - u) (v - u) -
          (fderiv ℝ L ((1 - s) • u + s • v) (v - u)) ^ 2) /
        (finslerLength L ((1 - s) • u + s • v)) ^ 3) s := by
  set γ : ℝ → E := fun t ↦ (1 - t) • u + t • v
  have hγs : γ s ∈ C := hconv hu hv (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ L) (γ s) :=
    ((h.contDiffOn.fderiv_of_isOpen h.isOpen (m := 1) (by norm_num)).differentiableOn one_ne_zero
      (γ s) hγs).differentiableAt (h.isOpen.mem_nhds hγs)
  have hnum_map : HasDerivAt (fun t : ℝ ↦ fderiv ℝ L (γ t)) (fundamentalTensor L (γ s) (v - u)) s :=
    hd_fderiv.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_segment u v s)
  have hnum : HasDerivAt (fun t : ℝ ↦ fderiv ℝ L (γ t) (v - u))
      (fundamentalTensor L (γ s) (v - u) (v - u)) s :=
    (ContinuousLinearMap.apply ℝ ℝ (v - u)).hasFDerivAt.comp_hasDerivAt s hnum_map
  have hFne : finslerLength L (γ s) ≠ 0 := (h.finslerLength_pos hγs).ne'
  refine (HasDerivAt.div hnum (h.hasDerivAt_finslerLength_segment hconv hu hv hs)
    hFne).congr_deriv ?_
  change (fundamentalTensor L (γ s) (v - u) (v - u) * finslerLength L (γ s) -
      fderiv ℝ L (γ s) (v - u) * (fderiv ℝ L (γ s) (v - u) / finslerLength L (γ s))) /
      finslerLength L (γ s) ^ 2 =
    (2 * L (γ s) * fundamentalTensor L (γ s) (v - u) (v - u) -
      (fderiv ℝ L (γ s) (v - u)) ^ 2) / (finslerLength L (γ s)) ^ 3
  field_simp [hFne]; rw [sq_finslerLength (h.pos hγs).le]; ring

/-- Nonpositivity of the segment second derivative on `[0, 1]`. -/
theorem segment_second_deriv_nonpos (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (2 * L ((1 - s) • u + s • v) *
        fundamentalTensor L ((1 - s) • u + s • v) (v - u) (v - u) -
        (fderiv ℝ L ((1 - s) • u + s • v) (v - u)) ^ 2) /
      (finslerLength L ((1 - s) • u + s • v)) ^ 3 ≤ 0 := by
  have hγs : (1 - s) • u + s • v ∈ C := hconv hu hv (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  exact div_nonpos_of_nonpos_of_nonneg (h.two_mul_fundamentalTensor_sub_sq_nonpos hγs (v - u))
    (pow_nonneg (finslerLength_nonneg L _) 3)

private lemma sub_mem_span_segment_imp_pos_smul (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C) {s : ℝ}
    (hmem : v - u ∈ Submodule.span ℝ {(1 - s) • u + s • v}) : ∃ c : ℝ, 0 < c ∧ v = c • u := by
  rcases Submodule.mem_span_singleton.mp hmem with ⟨μ, hμ⟩
  have hv_eq : v = u + μ • ((1 - s) • u + s • v) := eq_add_of_sub_eq' hμ.symm
  have hrel : (1 - μ * s) • v = (1 + μ * (1 - s)) • u := by
    calc
      (1 - μ * s) • v = v - (μ * s) • v := by rw [sub_smul, one_smul]
      _ = (u + μ • ((1 - s) • u + s • v)) - (μ * s) • v := by nth_rw 1 [hv_eq]
      _ = (1 + μ * (1 - s)) • u := by module
  have hcoef : 1 - μ * s ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, show 1 + μ * (1 - s) = μ by linarith] at hrel
    have hμ0 : μ = 0 := (smul_eq_zero.mp hrel.symm).resolve_right (h.ne_zero_of_mem hu)
    linarith [show μ * s = 0 by simp [hμ0]]
  set c := (1 - μ * s)⁻¹ * (1 + μ * (1 - s))
  have hvc : v = c • u := by
    simpa [c, smul_smul, inv_mul_cancel₀ hcoef] using
      congrArg (fun x : E ↦ (1 - μ * s)⁻¹ • x) hrel
  have hc0 : c ≠ 0 := fun hc0 ↦ h.ne_zero_of_mem hv (by simp [hvc, hc0])
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · exfalso
    have hden : 0 < 1 - c := by linarith
    have hcomb : (1 - (1 - c)⁻¹) • u + (1 - c)⁻¹ • v ∈ C :=
      hconv hu hv (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))
        (inv_nonneg.mpr hden.le) (sub_add_cancel 1 _)
    have hzero : (1 - (1 - c)⁻¹) • u + (1 - c)⁻¹ • v = 0 := by
      rw [hvc, smul_smul, ← add_smul,
        show 1 - (1 - c)⁻¹ + (1 - c)⁻¹ * c = 0 by field_simp [hden.ne']; ring, zero_smul]
    exact h.zero_notMem (hzero ▸ hcomb)
  · exact ⟨c, hpos, hvc⟩

/-- Strict negativity of the segment second derivative on `[0, 1]` whenever `v` is not a positive
scalar multiple of `u`. -/
theorem segment_second_deriv_neg_of_not_pos_smul (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C)
    (hnray : ¬ ∃ c : ℝ, 0 < c ∧ v = c • u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (2 * L ((1 - s) • u + s • v) *
        fundamentalTensor L ((1 - s) • u + s • v) (v - u) (v - u) -
        (fderiv ℝ L ((1 - s) • u + s • v) (v - u)) ^ 2) /
      (finslerLength L ((1 - s) • u + s • v)) ^ 3 < 0 := by
  have hγs : (1 - s) • u + s • v ∈ C := hconv hu hv (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hnot_span : v - u ∉ Submodule.span ℝ {(1 - s) • u + s • v} :=
    fun hmem ↦ hnray (h.sub_mem_span_segment_imp_pos_smul hconv hu hv hmem)
  exact div_neg_of_neg_of_pos ((h.two_mul_fundamentalTensor_sub_sq_neg_iff hγs).mpr hnot_span)
    (pow_pos (h.finslerLength_pos hγs) 3)

private lemma strictConcaveOn_segment_of_not_pos_smul (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C)
    (hnray : ¬ ∃ c : ℝ, 0 < c ∧ v = c • u) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ finslerLength L ((1 - t) • u + t • v)) := by
  set φ : ℝ → ℝ := fun t ↦ finslerLength L ((1 - t) • u + t • v)
  set φ' : ℝ → ℝ := fun t ↦
    fderiv ℝ L ((1 - t) • u + t • v) (v - u) / finslerLength L ((1 - t) • u + t • v)
  have hstrict_anti_φ' : StrictAntiOn φ' (Ioo (0 : ℝ) 1) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo 0 1)
      (fun s hs ↦ (h.hasDerivAt_deriv_finslerLength_segment hconv hu hv
        ⟨hs.1.le, hs.2.le⟩).continuousAt.continuousWithinAt)
      (by rw [isOpen_Ioo.interior_eq]; exact fun s hs ↦
        (h.hasDerivAt_deriv_finslerLength_segment hconv hu hv ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt)
      (by rw [isOpen_Ioo.interior_eq]; exact fun s hs ↦
        h.segment_second_deriv_neg_of_not_pos_smul hconv hu hv hnray ⟨hs.1.le, hs.2.le⟩)
  have hstrict_anti_deriv : StrictAntiOn (deriv φ) (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    exact hstrict_anti_φ'.congr fun s hs ↦
      (h.hasDerivAt_finslerLength_segment hconv hu hv ⟨hs.1.le, hs.2.le⟩).deriv.symm
  exact hstrict_anti_deriv.strictConcaveOn_of_deriv (convex_Icc 0 1) fun s hs ↦
    (h.hasDerivAt_finslerLength_segment hconv hu hv hs).continuousAt.continuousWithinAt

/-- **Concavity of the Finsler Proper-Time Functional.** On any convex open positive cone `C`,
`finslerLength L` is concave on `C`. -/
theorem concaveOn_finslerLength (h : IsLorentzFinslerConeLagrangian C L) (hconv : Convex ℝ C) :
    ConcaveOn ℝ C (finslerLength L) := by
  refine ⟨hconv, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  set φ : ℝ → ℝ := fun t ↦ finslerLength L ((1 - t) • u + t • v)
  have hconc := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0 : ℝ) 1)
    (fun s hs ↦ (h.hasDerivAt_finslerLength_segment hconv hu hv hs).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun s hs ↦
      (h.hasDerivAt_finslerLength_segment hconv hu hv ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt)
    (by rw [interior_Icc]; exact fun s hs ↦
      (h.hasDerivAt_deriv_finslerLength_segment hconv hu hv ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt)
    (by rw [interior_Icc]; exact fun s hs ↦
      h.segment_second_deriv_nonpos hconv hu hv ⟨hs.1.le, hs.2.le⟩)
  have hineq := hconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  rw [ha_eq] at hineq ⊢
  simpa only [φ, smul_eq_mul, mul_zero, add_zero, mul_one, sub_zero, sub_self, one_smul,
    zero_smul, zero_add] using hineq

/-- **Convexity of the Future Indicatrix Body.** On any convex open positive cone `C`,
`futureIndicatrixBody C L = {v ∈ C | 1 ≤ finslerLength L v}` is convex. -/
theorem convex_futureIndicatrixBody (h : IsLorentzFinslerConeLagrangian C L) (hconv : Convex ℝ C) :
    Convex ℝ (futureIndicatrixBody C L) :=
  fun _ ⟨hu, hFu⟩ _ ⟨hv, hFv⟩ a b ha hb hab ↦ ⟨hconv hu hv ha hb hab,
    (by linarith : 1 = a * 1 + b * 1).trans_le <|
      (add_le_add (mul_le_mul_of_nonneg_left hFu ha) (mul_le_mul_of_nonneg_left hFv hb)).trans <|
        (h.concaveOn_finslerLength hconv).2 hu hv ha hb hab⟩

/-- Strict super-unit proper time along open segments between distinct points of
`futureIndicatrix C L`. -/
theorem one_lt_finslerLength_segment (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ futureIndicatrix C L) (hv : v ∈ futureIndicatrix C L)
    (huv : u ≠ v) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 < finslerLength L ((1 - s) • u + s • v) := by
  have hnray : ¬ ∃ c : ℝ, 0 < c ∧ v = c • u := by
    rintro ⟨c, hc, rfl⟩; have hlen := hv.2
    rw [h.isPosHomogeneousOn_finslerLength hu.1 hc, Real.rpow_one, smul_eq_mul, hu.2,
      mul_one] at hlen; exact huv (by simp [hlen])
  have hlt := (h.strictConcaveOn_segment_of_not_pos_smul hconv hu.1 hv.1 hnray).2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one (sub_pos.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, sub_zero, sub_self, one_smul,
    zero_smul, zero_add] at hlt
  rw [hu.2, hv.2] at hlt; linarith

/-- **Absence of Line Segments in the Future Indicatrix.** No nontrivial open segment between
distinct points `u ≠ v` of `futureIndicatrix C L` meets `futureIndicatrix C L`. -/
theorem segment_notMem_futureIndicatrix (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ futureIndicatrix C L) (hv : v ∈ futureIndicatrix C L)
    (huv : u ≠ v) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1 - s) • u + s • v ∉ futureIndicatrix C L :=
  fun hmem ↦ (h.one_lt_finslerLength_segment hconv hu hv huv hs).ne' hmem.2

/-- **Lorentz--Finsler Reverse Triangle Inequality.** For all `u, v ∈ C` in a convex open positive
cone `C`, `finslerLength L u + finslerLength L v ≤ finslerLength L (u + v)`. -/
theorem finslerLength_add_le (h : IsLorentzFinslerConeLagrangian C L) (hconv : Convex ℝ C)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    finslerLength L u + finslerLength L v ≤ finslerLength L (u + v) := by
  have hmid : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈ C :=
    hconv hu hv (by positivity) (by positivity) (by norm_num)
  have hconc := (h.concaveOn_finslerLength hconv).2 hu hv (show (0 : ℝ) ≤ 2⁻¹ by positivity)
    (show (0 : ℝ) ≤ 2⁻¹ by positivity) (show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num)
  simp only [smul_eq_mul] at hconc
  have hscale : finslerLength L (u + v) = 2 * finslerLength L ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) := by
    rw [show u + v = (2 : ℝ) • ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) by module,
      h.isPosHomogeneousOn_finslerLength hmid two_pos, Real.rpow_one, smul_eq_mul]
  linarith

/-- Strict reverse triangle inequality holds iff `v` is not a positive scalar multiple of `u`. -/
theorem finslerLength_add_lt_iff (h : IsLorentzFinslerConeLagrangian C L) (hconv : Convex ℝ C)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    finslerLength L u + finslerLength L v < finslerLength L (u + v) ↔
      ¬ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  constructor
  · rintro hlt ⟨c, hc, rfl⟩
    have heq : finslerLength L (u + c • u) = finslerLength L u + finslerLength L (c • u) := by
      rw [show u + c • u = (1 + c) • u by rw [add_smul, one_smul],
        h.isPosHomogeneousOn_finslerLength hu (by linarith),
        h.isPosHomogeneousOn_finslerLength hu hc, Real.rpow_one, Real.rpow_one,
        smul_eq_mul, smul_eq_mul]; ring
    exact hlt.ne' heq
  · intro hnray
    have hmid : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈ C :=
      hconv hu hv (by positivity) (by positivity) (by norm_num)
    have hlt := (h.strictConcaveOn_segment_of_not_pos_smul hconv hu hv hnray).2
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one
      (show (0 : ℝ) < 2⁻¹ by positivity) (show (0 : ℝ) < 2⁻¹ by positivity)
      (show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num)
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, sub_zero, sub_self, one_smul,
      zero_smul, zero_add, show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by norm_num] at hlt
    have hscale :
        finslerLength L (u + v) = 2 * finslerLength L ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) := by
      rw [show u + v = (2 : ℝ) • ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) by module,
        h.isPosHomogeneousOn_finslerLength hmid two_pos, Real.rpow_one, smul_eq_mul]
    linarith

/-- Equality in the reverse triangle inequality holds iff `v = c • u` for some `0 < c`. -/
theorem finslerLength_add_eq_iff (h : IsLorentzFinslerConeLagrangian C L) (hconv : Convex ℝ C)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    finslerLength L u + finslerLength L v = finslerLength L (u + v) ↔ ∃ c : ℝ, 0 < c ∧ v = c • u :=
  ⟨fun heq ↦ by by_contra hnray; exact ((h.finslerLength_add_lt_iff hconv hu hv).mpr hnray).ne heq,
    fun ⟨c, hc, hvc⟩ ↦ le_antisymm (h.finslerLength_add_le hconv hu hv)
      (not_lt.mp fun hlt ↦ (h.finslerLength_add_lt_iff hconv hu hv).mp hlt ⟨c, hc, hvc⟩)⟩

/-- **Fundamental Lorentz--Finsler Reverse Cauchy--Schwarz Inequality.** For all `u, v ∈ C` in a
convex open positive cone `C`, `finslerLength L u * finslerLength L v ≤ fderiv ℝ L u v`. -/
theorem finslerLength_mul_le_fderiv (h : IsLorentzFinslerConeLagrangian C L) (hconv : Convex ℝ C)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    finslerLength L u * finslerLength L v ≤ fderiv ℝ L u v := by
  have hmvt := mvt_nonpos_of_hasDerivAt2
    (fun s hs ↦ h.hasDerivAt_finslerLength_segment hconv hu hv hs)
    (fun s hs ↦ h.hasDerivAt_deriv_finslerLength_segment hconv hu hv hs)
    (fun s hs ↦ h.segment_second_deriv_nonpos hconv hu hv hs)
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hmvt
  have hFu : 0 < finslerLength L u := h.finslerLength_pos hu
  rw [map_sub, h.fderiv_apply_self_eq hu, ← sq_finslerLength (h.pos hu).le] at hmvt
  have hmul := mul_nonpos_of_nonpos_of_nonneg hmvt hFu.le
  have hcalc : (finslerLength L v - finslerLength L u -
      (fderiv ℝ L u v - finslerLength L u ^ 2) / finslerLength L u) * finslerLength L u =
      finslerLength L u * finslerLength L v - fderiv ℝ L u v := by field_simp [hFu.ne']; ring
  linarith

/-- Fundamental tensor form of reverse Cauchy--Schwarz:
`finslerLength L u * finslerLength L v ≤ fundamentalTensor L u u v`. -/
theorem finslerLength_mul_le_fundamentalTensor (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    finslerLength L u * finslerLength L v ≤ fundamentalTensor L u u v := by
  rw [fundamentalTensor_apply_self_left_apply h.isOpen h.isPosCone h.contDiffOn
    h.isPosHomogeneousOn hu v]
  exact h.finslerLength_mul_le_fderiv hconv hu hv

/-- Strict reverse Cauchy--Schwarz inequality holds iff `v` is not a positive scalar multiple of
`u`. -/
theorem finslerLength_mul_lt_fderiv_iff (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    finslerLength L u * finslerLength L v < fderiv ℝ L u v ↔ ¬ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  constructor
  · rintro hlt ⟨c, hc, rfl⟩
    have heq : finslerLength L u * finslerLength L (c • u) = fderiv ℝ L u (c • u) := by
      rw [h.isPosHomogeneousOn_finslerLength hu hc, Real.rpow_one, smul_eq_mul,
        map_smul, h.fderiv_apply_self_eq hu, smul_eq_mul, ← sq_finslerLength (h.pos hu).le]; ring
    exact hlt.ne heq
  · intro hnray
    have hmvt := mvt_neg_of_hasDerivAt2
      (fun s hs ↦ h.hasDerivAt_finslerLength_segment hconv hu hv hs)
      (fun s hs ↦ h.hasDerivAt_deriv_finslerLength_segment hconv hu hv hs)
      (fun s hs ↦ h.segment_second_deriv_neg_of_not_pos_smul hconv hu hv hnray hs)
    simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hmvt
    have hFu : 0 < finslerLength L u := h.finslerLength_pos hu
    rw [map_sub, h.fderiv_apply_self_eq hu, ← sq_finslerLength (h.pos hu).le] at hmvt
    have hmul := mul_neg_of_neg_of_pos hmvt hFu
    have hcalc : (finslerLength L v - finslerLength L u -
        (fderiv ℝ L u v - finslerLength L u ^ 2) / finslerLength L u) * finslerLength L u =
        finslerLength L u * finslerLength L v - fderiv ℝ L u v := by field_simp [hFu.ne']; ring
    linarith

/-- Equality in the reverse Cauchy--Schwarz inequality holds iff `v = c • u` for some `0 < c`. -/
theorem finslerLength_mul_eq_fderiv_iff (h : IsLorentzFinslerConeLagrangian C L)
    (hconv : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    finslerLength L u * finslerLength L v = fderiv ℝ L u v ↔ ∃ c : ℝ, 0 < c ∧ v = c • u :=
  ⟨fun heq ↦ by
      by_contra hnray; exact ((h.finslerLength_mul_lt_fderiv_iff hconv hu hv).mpr hnray).ne heq,
    fun ⟨c, hc, hvc⟩ ↦ le_antisymm (h.finslerLength_mul_le_fderiv hconv hu hv)
      (not_lt.mp fun hlt ↦ (h.finslerLength_mul_lt_fderiv_iff hconv hu hv).mp hlt ⟨c, hc, hvc⟩)⟩

end IsLorentzFinslerConeLagrangian
end ReverseCauchySchwarz

end PaperLib.LorentzFinsler
