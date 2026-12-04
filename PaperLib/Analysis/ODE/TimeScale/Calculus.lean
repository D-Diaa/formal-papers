module

public import PaperLib.Analysis.ODE.TimeScale.DeltaDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean Value Inequality and Floor-Step Antiderivatives on Compact Time Scales

Global Banach-space increment bounds, zero-derivative rigidity, and Lebesgue floor-step
`Δ`-antiderivatives on compact `_root_.TimeScale`s under standard Lean axioms, covering compact
endpoints and restrictions (`minPoint`, `maxPoint`, `isCompact_kappaTop`, `isCompact_kappaTop2`,
`restrictIcc`), the localized and global mean value inequalities
(`norm_sub_le_of_norm_vectorDeltaDeriv_le_on_Icc`, `norm_sub_le_of_norm_vectorDeltaDeriv_le`,
`eq_of_vectorDeltaDeriv_eq_zero`), and the floor-step fundamental theorem of `Δ`-calculus
(`floorPoint`, `intervalIntegrable_comp_floorPoint`, `deltaAntideriv`,
`hasVectorDeltaDerivAt_deltaAntideriv`, `eq_add_deltaAntideriv_vectorDeltaDeriv`).

## Main declarations

* `TimeScale.minPoint`, `TimeScale.maxPoint`, `TimeScale.isCompact_kappaTop`,
  `TimeScale.isCompact_kappaTop2`, `TimeScale.restrictIcc`.
* `TimeScale.continuousOn_of_vectorDeltaDifferentiable`,
  `TimeScale.norm_sub_le_of_norm_vectorDeltaDeriv_le_on_Icc`,
  `TimeScale.norm_sub_le_of_norm_vectorDeltaDeriv_le`,
  `TimeScale.eq_of_vectorDeltaDeriv_eq_zero`.
* `TimeScale.floorPoint`, `TimeScale.floorPoint_mono`,
  `TimeScale.deltaAntideriv`, `TimeScale.intervalIntegrable_comp_floorPoint`,
  `TimeScale.hasVectorDeltaDerivAt_deltaAntideriv`, `TimeScale.vectorDeltaDeriv_deltaAntideriv`,
  `TimeScale.eq_add_deltaAntideriv_vectorDeltaDeriv`.
-/

public section

namespace TimeScale

/-! ### 1. Compact Time Scale Endpoints, Derived Compactness, and Interval Restrictions -/

/-- Lower endpoint `inf 𝕋` of a time scale (attained when `𝕋` is compact). -/
noncomputable def minPoint (𝕋 : TimeScale) : ℝ := sInf (𝕋 : Set ℝ)

/-- Definitional unfolding of `TimeScale.minPoint`. -/
theorem minPoint_def (𝕋 : TimeScale) : 𝕋.minPoint = sInf (𝕋 : Set ℝ) := by rfl

/-- Upper endpoint `sup 𝕋` of a time scale (attained when `𝕋` is compact). -/
noncomputable def maxPoint (𝕋 : TimeScale) : ℝ := sSup (𝕋 : Set ℝ)

/-- Definitional unfolding of `TimeScale.maxPoint`. -/
theorem maxPoint_def (𝕋 : TimeScale) : 𝕋.maxPoint = sSup (𝕋 : Set ℝ) := by rfl

/-- On a compact time scale `𝕋`, `𝕋.minPoint ∈ 𝕋`. -/
theorem minPoint_mem {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) : 𝕋.minPoint ∈ 𝕋 := by
  have hmem := csInf_mem_closure 𝕋.nonempty hK.bddBelow
  rwa [𝕋.isClosed.closure_eq, SetLike.mem_coe, ← minPoint_def] at hmem

/-- On a compact time scale `𝕋`, `𝕋.maxPoint ∈ 𝕋`. -/
theorem maxPoint_mem {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) : 𝕋.maxPoint ∈ 𝕋 := by
  have hmem := csSup_mem_closure 𝕋.nonempty hK.bddAbove
  rwa [𝕋.isClosed.closure_eq, SetLike.mem_coe, ← maxPoint_def] at hmem

/-- On a compact time scale `𝕋`, `𝕋.minPoint` bounds every element of `𝕋` from below. -/
theorem minPoint_le_of_mem {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.minPoint ≤ t := csInf_le hK.bddBelow ht

/-- On a compact time scale `𝕋`, `𝕋.maxPoint` bounds every element of `𝕋` from above. -/
theorem le_maxPoint_of_mem {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {t : ℝ} (ht : t ∈ 𝕋) :
    t ≤ 𝕋.maxPoint := le_csSup hK.bddAbove ht

/-- On a compact time scale `𝕋`, `𝕋.minPoint` is the least element of `𝕋`. -/
theorem isLeast_minPoint {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) :
    IsLeast (𝕋 : Set ℝ) 𝕋.minPoint := ⟨minPoint_mem hK, fun _ ht ↦ minPoint_le_of_mem hK ht⟩

/-- On a compact time scale `𝕋`, `𝕋.maxPoint` is the greatest element of `𝕋`. -/
theorem isGreatest_maxPoint {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) :
    IsGreatest (𝕋 : Set ℝ) 𝕋.maxPoint := ⟨maxPoint_mem hK, fun _ ht ↦ le_maxPoint_of_mem hK ht⟩

/-- On a compact time scale `𝕋`, `𝕋.minPoint ≤ 𝕋.maxPoint`. -/
theorem minPoint_le_maxPoint {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) :
    𝕋.minPoint ≤ 𝕋.maxPoint := minPoint_le_of_mem hK (maxPoint_mem hK)

/-- Every element `t ∈ 𝕋` strictly below `𝕋.maxPoint` belongs to `𝕋.kappaTop`. -/
theorem mem_kappaTop_of_lt_maxPoint {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {t : ℝ}
    (ht : t ∈ 𝕋) (hlt : t < 𝕋.maxPoint) : t ∈ 𝕋.kappaTop :=
  mem_kappaTop_of_lt_mem ht (maxPoint_mem hK) hlt

/-- A non-left-dense `𝕋.maxPoint` on a compact time scale `𝕋` is metric-isolated in `𝕋`. -/
theorem isolated_maxPoint_of_not_isLeftDense {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    (hnld : ¬ 𝕋.IsLeftDense 𝕋.maxPoint) :
    ∃ r > 0, ∀ s ∈ 𝕋, |s - 𝕋.maxPoint| < r → s = 𝕋.maxPoint := by
  by_cases hlow : ∃ s ∈ 𝕋, s < 𝕋.maxPoint
  · have hls : 𝕋.rho 𝕋.maxPoint < 𝕋.maxPoint := lt_of_le_of_ne (𝕋.rho_le _)
      (fun heq ↦ hnld (isLeftDense_iff.mpr ⟨maxPoint_mem hK, hlow, heq⟩))
    refine ⟨𝕋.maxPoint - 𝕋.rho 𝕋.maxPoint, sub_pos.mpr hls, fun s hsT hdist ↦ ?_⟩
    exact (le_maxPoint_of_mem hK hsT).eq_or_lt.resolve_right fun hlt ↦
      𝕋.notMem_of_rho_lt_lt (by linarith [(abs_lt.mp hdist).1]) hlt hsT
  · exact ⟨1, one_pos, fun s hsT _ ↦
      le_antisymm (le_maxPoint_of_mem hK hsT) (not_lt.mp fun hlt ↦ hlow ⟨s, hsT, hlt⟩)⟩

/-- If `𝕋` is compact, its derived set `𝕋.kappaTop` is compact. -/
theorem isCompact_kappaTop {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) :
    IsCompact 𝕋.kappaTop :=
  hK.of_isClosed_subset 𝕋.isClosed_kappaTop 𝕋.kappaTop_subset_carrier

/-- If `𝕋` is compact, its second derived set `𝕋.kappaTop2` is compact. -/
theorem isCompact_kappaTop2 {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) :
    IsCompact 𝕋.kappaTop2 := hK.of_isClosed_subset 𝕋.isClosed_kappaTop2 𝕋.kappaTop2_subset_carrier

/-- If `𝕋` is compact and `𝕋.kappaTop` is nonempty, `(𝕋.kappa hne).minPoint = 𝕋.minPoint`. -/
theorem minPoint_kappa_eq {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    (hne : 𝕋.kappaTop.Nonempty) : (𝕋.kappa hne).minPoint = 𝕋.minPoint := by
  have hK1 : IsCompact ((𝕋.kappa hne : TimeScale) : Set ℝ) := by
    rw [coe_kappa]; exact isCompact_kappaTop hK
  have hminK : 𝕋.minPoint ∈ 𝕋.kappaTop := by
    rcases hne with ⟨s, hsK⟩
    exact (minPoint_le_of_mem hK (𝕋.kappaTop_subset_carrier hsK)).eq_or_lt.elim
      (fun heq ↦ heq ▸ hsK)
      (mem_kappaTop_of_lt_mem (minPoint_mem hK) (𝕋.kappaTop_subset_carrier hsK))
  apply le_antisymm (minPoint_le_of_mem hK1 (mem_kappa.mpr hminK))
  rw [minPoint_def (𝕋.kappa hne), coe_kappa]
  exact le_csInf hne fun s hsK ↦ minPoint_le_of_mem hK (𝕋.kappaTop_subset_carrier hsK)

/-- Compact sub-interval restriction `𝕋 ∩ [a, b]` of a time scale `𝕋` given `a ∈ 𝕋` and
`a ≤ b`. -/
def restrictIcc' (𝕋 : TimeScale) {a b : ℝ} (ha : a ∈ 𝕋) (hab : a ≤ b) : TimeScale where
  carrier := (𝕋 : Set ℝ) ∩ Set.Icc a b
  nonempty' := ⟨a, ha, le_rfl, hab⟩
  isClosed' := 𝕋.isClosed.inter _root_.isClosed_Icc

/-- Coercion of `𝕋.restrictIcc ha hab` to `Set ℝ`. -/
@[simp, grind =]
theorem coe_restrictIcc (𝕋 : TimeScale) {a b : ℝ} (ha : a ∈ 𝕋) (hab : a ≤ b) :
    ((𝕋.restrictIcc' ha hab : TimeScale) : Set ℝ) = (𝕋 : Set ℝ) ∩ Set.Icc a b := by rfl

/-- Membership in `𝕋.restrictIcc ha hab`. -/
@[simp, grind =]
theorem mem_restrictIcc' {𝕋 : TimeScale} {a b : ℝ} {ha : a ∈ 𝕋} {hab : a ≤ b} {t : ℝ} :
    t ∈ 𝕋.restrictIcc' ha hab ↔ t ∈ 𝕋 ∧ t ∈ Set.Icc a b := by rfl

/-- Every interval restriction `𝕋.restrictIcc ha hab` is compact. -/
theorem isCompact_restrictIcc (𝕋 : TimeScale) {a b : ℝ} (ha : a ∈ 𝕋) (hab : a ≤ b) :
    IsCompact ((𝕋.restrictIcc' ha hab : TimeScale) : Set ℝ) :=
  CompactIccSpace.isCompact_Icc.inter_left 𝕋.isClosed

/-- The minimum point of `𝕋.restrictIcc ha hab` is `a`. -/
theorem minPoint_restrictIcc (𝕋 : TimeScale) {a b : ℝ} (ha : a ∈ 𝕋) (hab : a ≤ b) :
    (𝕋.restrictIcc' ha hab).minPoint = a :=
  IsLeast.csInf_eq ⟨⟨ha, le_rfl, hab⟩, fun _ hs ↦ hs.2.1⟩

/-- When `b ∈ 𝕋`, the maximum point of `𝕋.restrictIcc ha hab` is `b`. -/
theorem maxPoint_restrictIcc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b) :
    (𝕋.restrictIcc' ha hab).maxPoint = b :=
  IsGreatest.csSup_eq ⟨⟨hb, hab, le_rfl⟩, fun _ hs ↦ hs.2.2⟩

/-- On `[a, b)` with `a, b ∈ 𝕋`, `(𝕋.restrictIcc ha hab).sigma` agrees with `𝕋.sigma`. -/
theorem sigma_restrictIcc_eq {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hab : a ≤ b) {t : ℝ} (ht : t ∈ 𝕋) (hat : a ≤ t) (htb : t < b) :
    (𝕋.restrictIcc' ha hab).sigma t = 𝕋.sigma t := by
  let J : TimeScale := 𝕋.restrictIcc' ha hab
  have hneJ : ∃ s ∈ J, t < s := ⟨b, ⟨hb, hab, le_rfl⟩, htb⟩
  have hle_right : 𝕋.sigma t ≤ J.sigma t := by
    rw [sigma_eq_sInf_of_exists hneJ]
    exact le_csInf hneJ fun s hs ↦ sigma_le_of_mem_of_lt hs.1.1 hs.2
  rcases (𝕋.le_sigma t).eq_or_lt with heq | hlt
  · apply le_antisymm _ hle_right
    have hrdT : 𝕋.IsRightDense t := isRightDense_iff.mpr ⟨ht, ⟨b, hb, htb⟩, heq.symm⟩
    have hrdJ : J.IsRightDense t := by
      rw [isRightDense_iff_forall_exists]
      refine ⟨mem_restrictIcc'.mpr ⟨ht, hat, htb.le⟩, fun ε hε ↦ ?_⟩
      obtain ⟨u, huT, htu, hult⟩ :=
        (isRightDense_iff_forall_exists.mp hrdT).2 (min ε (b - t)) (lt_min hε (sub_pos.mpr htb))
      exact ⟨u, ⟨huT, hat.trans htu.le, by linarith [min_le_right ε (b - t)]⟩, htu,
        hult.trans_le (by linarith [min_le_left ε (b - t)])⟩
    rw [← heq, hrdJ.sigma_eq]
  · exact le_antisymm (sigma_le_of_mem_of_lt
      ⟨sigma_mem ht, hat.trans hlt.le, sigma_le_of_mem_of_lt hb htb⟩ hlt) hle_right

/-! ### 2. Automatic Continuity, Mean Value Inequality, and Zero-Derivative Rigidity -/

section MeanValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Automatic continuity on compact time scales: every `f : ℝ → E` that is `Δ`-differentiable on
`𝕋.kappaTop` is continuous on `𝕋`. -/
theorem continuousOn_of_vectorDeltaDifferentiable {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {f : ℝ → E} (hf : ∀ t ∈ 𝕋.kappaTop, 𝕋.VectorDeltaDifferentiableAt f t) :
    ContinuousOn f (𝕋 : Set ℝ) := by
  intro t ht
  by_cases htK : t ∈ 𝕋.kappaTop
  · exact (hf t htK).hasVectorDeltaDerivAt.continuousWithinAt
  · have hmax : IsGreatest (𝕋 : Set ℝ) t ∧ ¬ 𝕋.IsLeftDense t := by
      by_contra h
      exact htK (mem_kappaTop_iff_not_isGreatest.mpr ⟨ht, h⟩)
    obtain rfl : t = 𝕋.maxPoint := hmax.1.unique (isGreatest_maxPoint hK)
    obtain ⟨r, hr, Hiso⟩ := isolated_maxPoint_of_not_isLeftDense hK hmax.2
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨r, hr, fun s hsT hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist; rw [Hiso s hsT hdist, dist_self]; exact hε

/-- Interval-localized Banach-space mean value inequality: if `f` is continuous on `𝕋 ∩ [s, t]`
(`s, t ∈ 𝕋`, `s ≤ t`) and `‖f^Δ(u)‖ ≤ M` (`0 ≤ M`) on `𝕋 ∩ [s, t)`, then
`‖f t - f s‖ ≤ M * (t - s)`. -/
theorem norm_sub_le_of_norm_vectorDeltaDeriv_le_on_Icc {𝕋 : TimeScale} {f : ℝ → E} {s t M : ℝ}
    (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hst : s ≤ t)
    (hcont : ContinuousOn f ((𝕋 : Set ℝ) ∩ Set.Icc s t))
    (hdiff : ∀ u ∈ (𝕋 : Set ℝ) ∩ Set.Ico s t, 𝕋.VectorDeltaDifferentiableAt f u) (hM : 0 ≤ M)
    (hbound : ∀ u ∈ (𝕋 : Set ℝ) ∩ Set.Ico s t, ‖𝕋.vectorDeltaDeriv f u‖ ≤ M) :
    ‖f t - f s‖ ≤ M * (t - s) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  suffices h_eps : ∀ ε > 0, ‖f t - f s‖ ≤ (M + ε) * (t - s) by
    by_contra! hgt
    let d : ℝ := ‖f t - f s‖ - M * (t - s)
    have hts : 0 < t - s := sub_pos.mpr hlt
    have hle := h_eps (d / (2 * (t - s))) (div_pos (sub_pos.mpr hgt) (by positivity))
    have hcalc : (M + d / (2 * (t - s))) * (t - s) = M * (t - s) + d / 2 := by
      rw [add_mul]; congr 1; field_simp [hts.ne']
    linarith
  intro ε hε; let Mε : ℝ := M + ε
  have hMε : 0 < Mε := by dsimp [Mε]; linarith
  let V : Set ℝ := {r ∈ (𝕋 : Set ℝ) ∩ Set.Icc s t | Mε * (r - s) < ‖f r - f s‖}
  by_contra! htV_gt
  have htV : t ∈ V := ⟨⟨ht, hlt.le, le_rfl⟩, htV_gt⟩
  have hVne : V.Nonempty := ⟨t, htV⟩
  have hVbdd : BddBelow V := ⟨s, fun _ hr ↦ hr.1.2.1⟩
  let c : ℝ := sInf V
  have hc_mem : c ∈ (𝕋 : Set ℝ) ∩ Set.Icc s t :=
    ((closure_mono (fun _ (hr : _ ∈ V) ↦ hr.1)).trans
      (𝕋.isClosed.inter _root_.isClosed_Icc).closure_eq.le) (csInf_mem_closure hVne hVbdd)
  rcases hc_mem with ⟨hcT, hsc, hct⟩
  have hbelow : ∀ u ∈ (𝕋 : Set ℝ) ∩ Set.Ico s c, ‖f u - f s‖ ≤ Mε * (u - s) := fun u hu ↦
    not_lt.mp fun huV ↦ hu.2.2.not_ge (csInf_le hVbdd ⟨⟨hu.1, hu.2.1, hu.2.2.le.trans hct⟩, huV⟩)
  by_cases hcV : c ∈ V
  · have hgt_c : Mε * (c - s) < ‖f c - f s‖ := hcV.2
    have hsc_lt : s < c := lt_of_le_of_ne hsc (fun heq ↦ by rw [← heq] at hgt_c; simp at hgt_c)
    have hnld : ¬ 𝕋.IsLeftDense c := fun hld ↦ by
      let η : ℝ := ‖f c - f s‖ - Mε * (c - s)
      obtain ⟨δ, hδ, Hfc⟩ :=
        Metric.continuousWithinAt_iff.mp (hcont c ⟨hcT, hsc, hct⟩) η (sub_pos.mpr hgt_c)
      obtain ⟨u, huT, _, hult⟩ :=
        (isLeftDense_iff_forall_exists.mp hld).2 (min δ (c - s)) (lt_min hδ (sub_pos.mpr hsc_lt))
      have hus : s < u := by linarith [min_le_right δ (c - s)]
      have hdist : dist u c < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hult)]; linarith [min_le_left δ (c - s)]
      have hfuc : ‖f u - f c‖ < η := by
        simpa [dist_eq_norm] using Hfc ⟨huT, hus.le, hult.le.trans hct⟩ hdist
      have hfus := hbelow u ⟨huT, hus.le, hult⟩
      have htri : ‖f c - f s‖ ≤ ‖f u - f c‖ + ‖f u - f s‖ := by
        simpa [norm_sub_rev (f c) (f u)] using norm_sub_le_norm_sub_add_norm_sub (f c) (f u) (f s)
      linarith [mul_lt_mul_of_pos_left (by linarith : u - s < c - s) hMε]
    have hls : 𝕋.rho c < c := lt_of_le_of_ne (𝕋.rho_le c)
      (fun heq ↦ hnld (isLeftDense_iff.mpr ⟨hcT, ⟨s, hs, hsc_lt⟩, heq⟩))
    let p : ℝ := 𝕋.rho c
    have hp_Ico : p ∈ (𝕋 : Set ℝ) ∩ Set.Ico s t :=
      ⟨𝕋.rho_mem hcT, le_rho_of_mem_of_lt hs hsc_lt, hls.trans_le hct⟩
    have hfw_p : 𝕋.sigma p = c := IsLeftScattered.sigma_rho ⟨hcT, hls⟩
    have hshift : f c - f p = (c - p) • 𝕋.vectorDeltaDeriv f p := by
      have h := (hdiff p hp_Ico).sigma_eq
      rw [hfw_p, mu_def, hfw_p] at h; rw [h, add_sub_cancel_left]
    have hcp_pos : 0 < c - p := sub_pos.mpr hls
    have hfc_fp : ‖f c - f p‖ ≤ M * (c - p) := by
      rw [hshift, norm_smul, Real.norm_eq_abs, abs_of_pos hcp_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound p hp_Ico) hcp_pos.le
    have hfp_fs := hbelow p ⟨hp_Ico.1, hp_Ico.2.1, hls⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub (f c) (f p) (f s)
    linarith [mul_lt_mul_of_pos_right (by dsimp [Mε]; linarith : M < Mε) hcp_pos]
  · have hfc_fs : ‖f c - f s‖ ≤ Mε * (c - s) := not_lt.mp fun h ↦ hcV ⟨⟨hcT, hsc, hct⟩, h⟩
    have hc_Ico : c ∈ (𝕋 : Set ℝ) ∩ Set.Ico s t :=
      ⟨hcT, hsc, lt_of_le_of_ne hct (fun heq ↦ hcV (heq ▸ htV))⟩
    have hfw_c : 𝕋.sigma c = c := by
      apply le_antisymm _ (𝕋.le_sigma c); by_contra! hrs
      obtain ⟨r, hrV, hrlt⟩ := exists_lt_of_csInf_lt hVne hrs
      exact 𝕋.notMem_of_lt_lt_sigma
        (lt_of_le_of_ne (csInf_le hVbdd hrV) (fun (heq : c = r) ↦ hcV (heq ▸ hrV))) hrlt hrV.1.1
    obtain ⟨δ, hδ, Hdc⟩ := ((hasVectorDeltaDerivAt_def 𝕋 f (𝕋.vectorDeltaDeriv f c) c).mp
      (hdiff c hc_Ico).hasVectorDeltaDerivAt).2 (ε / 2) (half_pos hε)
    obtain ⟨r, hrV, hrlt⟩ := exists_lt_of_csInf_lt hVne (by linarith : sInf V < c + δ)
    have hrc_pos : 0 < r - c :=
      sub_pos.mpr (lt_of_le_of_ne (csInf_le hVbdd hrV) (fun heq ↦ hcV (heq ▸ hrV)))
    have hb := Hdc r hrV.1.1 (by rw [abs_of_pos hrc_pos]; linarith)
    rw [hfw_c, abs_sub_comm, abs_of_pos hrc_pos] at hb
    have hrew : f r - f c =
        (r - c) • 𝕋.vectorDeltaDeriv f c - (f c - f r - (c - r) • 𝕋.vectorDeltaDeriv f c) := by
      rw [sub_smul, sub_smul]; abel
    have h1 : ‖f r - f c‖ ≤ (r - c) * ‖𝕋.vectorDeltaDeriv f c‖ + ε / 2 * (r - c) := by
      rw [hrew]; refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrc_pos]; exact add_le_add le_rfl hb
    have h2 := mul_le_mul_of_nonneg_left (hbound c hc_Ico) hrc_pos.le
    have hfr_fc : ‖f r - f c‖ < Mε * (r - c) := by dsimp [Mε]; nlinarith
    linarith [norm_sub_le_norm_sub_add_norm_sub (f r) (f c) (f s), hrV.2]

/-- Interval-localized zero-derivative constancy on `𝕋 ∩ [s, t]`. -/
theorem eq_on_Icc_of_vectorDeltaDeriv_eq_zero_on_Ico {𝕋 : TimeScale} {f : ℝ → E} {s t : ℝ}
    (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hst : s ≤ t)
    (hcont : ContinuousOn f ((𝕋 : Set ℝ) ∩ Set.Icc s t))
    (hdiff : ∀ u ∈ (𝕋 : Set ℝ) ∩ Set.Ico s t, 𝕋.VectorDeltaDifferentiableAt f u)
    (hzero : ∀ u ∈ (𝕋 : Set ℝ) ∩ Set.Ico s t, 𝕋.vectorDeltaDeriv f u = 0) : f t = f s := by
  have hle := norm_sub_le_of_norm_vectorDeltaDeriv_le_on_Icc hs ht hst hcont hdiff le_rfl
    fun u hu ↦ by simp [hzero u hu]
  rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Mean value inequality on `[s, t]` for a globally `Δ`-differentiable function on compact
`𝕋`. -/
theorem norm_sub_le_of_norm_vectorDeltaDeriv_le_Ico {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {f : ℝ → E} (hf : ∀ u ∈ 𝕋.kappaTop, 𝕋.VectorDeltaDifferentiableAt f u) {s t M : ℝ}
    (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hst : s ≤ t) (hM : 0 ≤ M)
    (hbound : ∀ u ∈ 𝕋.kappaTop ∩ Set.Ico s t, ‖𝕋.vectorDeltaDeriv f u‖ ≤ M) :
    ‖f t - f s‖ ≤ M * (t - s) :=
  norm_sub_le_of_norm_vectorDeltaDeriv_le_on_Icc hs ht hst
    ((continuousOn_of_vectorDeltaDifferentiable hK hf).mono Set.inter_subset_left)
    (fun u hu ↦ hf u (mem_kappaTop_of_lt_mem hu.1 ht hu.2.2)) hM
    (fun u hu ↦ hbound u ⟨mem_kappaTop_of_lt_mem hu.1 ht hu.2.2, hu.2⟩)

/-- Global symmetric Banach-space mean value inequality `‖f t - f s‖ ≤ M * |t - s|` on compact
`𝕋`. -/
theorem norm_sub_le_of_norm_vectorDeltaDeriv_le {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {f : ℝ → E} (hf : ∀ u ∈ 𝕋.kappaTop, 𝕋.VectorDeltaDifferentiableAt f u) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u ∈ 𝕋.kappaTop, ‖𝕋.vectorDeltaDeriv f u‖ ≤ M) {s t : ℝ} (hs : s ∈ 𝕋)
    (ht : t ∈ 𝕋) : ‖f t - f s‖ ≤ M * |t - s| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact norm_sub_le_of_norm_vectorDeltaDeriv_le_Ico hK hf hs ht hst hM fun u hu ↦ hbound u hu.1
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact norm_sub_le_of_norm_vectorDeltaDeriv_le_Ico hK hf ht hs hts hM fun u hu ↦ hbound u hu.1

/-- Zero-derivative rigidity on compact `𝕋`: if `f^Δ(u) = 0` on `𝕋.kappaTop`, `f` is constant. -/
theorem eq_of_vectorDeltaDeriv_eq_zero {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {f : ℝ → E}
    (hf : ∀ u ∈ 𝕋.kappaTop, 𝕋.VectorDeltaDifferentiableAt f u)
    (hzero : ∀ u ∈ 𝕋.kappaTop, 𝕋.vectorDeltaDeriv f u = 0) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    f t = f s := by
  have hle := norm_sub_le_of_norm_vectorDeltaDeriv_le hK hf le_rfl
    (fun u hu ↦ by simp [hzero u hu]) hs ht
  rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Global constancy on compact `𝕋` when `f` is continuous on `𝕋` and `f^Δ = 0` below
`𝕋.maxPoint`. -/
theorem eq_of_continuousOn_of_vectorDeltaDeriv_eq_zero_lt_maxPoint {𝕋 : TimeScale}
    (hK : IsCompact (𝕋 : Set ℝ)) {f : ℝ → E} (hcont : ContinuousOn f (𝕋 : Set ℝ))
    (hdiff : ∀ u ∈ 𝕋, u < 𝕋.maxPoint → 𝕋.VectorDeltaDifferentiableAt f u)
    (hzero : ∀ u ∈ 𝕋, u < 𝕋.maxPoint → 𝕋.vectorDeltaDeriv f u = 0)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) : f t = f s := by
  rcases le_total s t with hst | hts
  · exact eq_on_Icc_of_vectorDeltaDeriv_eq_zero_on_Ico hs ht hst (hcont.mono Set.inter_subset_left)
      (fun u hu ↦ hdiff u hu.1 (hu.2.2.trans_le (le_maxPoint_of_mem hK ht)))
      (fun u hu ↦ hzero u hu.1 (hu.2.2.trans_le (le_maxPoint_of_mem hK ht)))
  · exact (eq_on_Icc_of_vectorDeltaDeriv_eq_zero_on_Ico ht hs hts (hcont.mono Set.inter_subset_left)
      (fun u hu ↦ hdiff u hu.1 (hu.2.2.trans_le (le_maxPoint_of_mem hK hs)))
      (fun u hu ↦ hzero u hu.1 (hu.2.2.trans_le (le_maxPoint_of_mem hK hs)))).symm

end MeanValue

/-! ### 3. Floor Projection and Fundamental Theorem of `Δ`-Calculus -/

/-- Floor projection `τ_𝕋(x) = sup {s ∈ 𝕋 | s ≤ x}`, defaulting to `𝕋.minPoint`. -/
noncomputable def floorPoint (𝕋 : TimeScale) (x : ℝ) : ℝ := by
  classical
  exact if ({s ∈ (𝕋 : Set ℝ) | s ≤ x}).Nonempty then sSup {s ∈ (𝕋 : Set ℝ) | s ≤ x}
    else 𝕋.minPoint

/-- Definitional unfolding of `TimeScale.floorPoint`. -/
theorem floorPoint_def (𝕋 : TimeScale) (x : ℝ) :
    𝕋.floorPoint x = by classical exact
      if ({s ∈ (𝕋 : Set ℝ) | s ≤ x}).Nonempty then sSup {s ∈ (𝕋 : Set ℝ) | s ≤ x}
        else 𝕋.minPoint := by rfl

private theorem bddAbove_floorSet (𝕋 : TimeScale) (x : ℝ) :
    BddAbove {s ∈ (𝕋 : Set ℝ) | s ≤ x} := ⟨x, fun _ hs ↦ hs.2⟩

/-- Characterization of `floorPoint` as `sSup {s ∈ 𝕋 | s ≤ x}` when nonempty. -/
theorem floorPoint_eq_sSup {𝕋 : TimeScale} {x : ℝ} (h : ({s ∈ (𝕋 : Set ℝ) | s ≤ x}).Nonempty) :
    𝕋.floorPoint x = sSup {s ∈ (𝕋 : Set ℝ) | s ≤ x} := by
  classical rw [floorPoint_def]; split_ifs; rfl

/-- On a compact time scale `𝕋`, `𝕋.floorPoint x ∈ 𝕋` for every `x : ℝ`. -/
theorem floorPoint_mem {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) (x : ℝ) :
    𝕋.floorPoint x ∈ 𝕋 := by
  by_cases h : ({s ∈ (𝕋 : Set ℝ) | s ≤ x}).Nonempty
  · rw [floorPoint_eq_sSup h]
    exact ((closure_mono (fun _ (hs : _ ∈ {s ∈ (𝕋 : Set ℝ) | s ≤ x}) ↦ hs.1)).trans
      𝕋.isClosed.closure_eq.le) (csSup_mem_closure h (bddAbove_floorSet 𝕋 x))
  · classical rw [floorPoint_def]; split_ifs; exact minPoint_mem hK

/-- On a compact time scale `𝕋`, `𝕋.floorPoint x ≤ x` whenever `𝕋.minPoint ≤ x`. -/
theorem floorPoint_le_of_ge_minPoint {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {x : ℝ}
    (hx : 𝕋.minPoint ≤ x) : 𝕋.floorPoint x ≤ x := by
  have h : ({s ∈ (𝕋 : Set ℝ) | s ≤ x}).Nonempty := ⟨𝕋.minPoint, minPoint_mem hK, hx⟩
  rw [floorPoint_eq_sSup h]; exact csSup_le h fun _ hs ↦ hs.2

/-- Every element `s ∈ 𝕋` with `s ≤ x` satisfies `s ≤ 𝕋.floorPoint x`. -/
theorem le_floorPoint_of_mem {𝕋 : TimeScale} {s x : ℝ} (hs : s ∈ 𝕋) (hsx : s ≤ x) :
    s ≤ 𝕋.floorPoint x := by
  rw [floorPoint_eq_sSup ⟨s, hs, hsx⟩]; exact le_csSup (bddAbove_floorSet 𝕋 x) ⟨hs, hsx⟩

/-- The floor projection fixes every point `t ∈ 𝕋`. -/
theorem floorPoint_eq_self {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) : 𝕋.floorPoint t = t := by
  apply le_antisymm _ (le_floorPoint_of_mem ht le_rfl)
  rw [floorPoint_eq_sSup ⟨t, ht, le_rfl⟩]; exact csSup_le ⟨t, ht, le_rfl⟩ fun _ hs ↦ hs.2

/-- The floor projection `𝕋.floorPoint` is monotone on `ℝ` for every time scale `𝕋`. -/
theorem floorPoint_mono (𝕋 : TimeScale) : Monotone 𝕋.floorPoint := by
  intro x y hxy
  by_cases hx : ({s ∈ (𝕋 : Set ℝ) | s ≤ x}).Nonempty
  · rcases hx with ⟨s₀, hs₀T, hs₀x⟩
    have hy : ({s ∈ (𝕋 : Set ℝ) | s ≤ y}).Nonempty := ⟨s₀, hs₀T, hs₀x.trans hxy⟩
    rw [floorPoint_eq_sSup ⟨s₀, hs₀T, hs₀x⟩, floorPoint_eq_sSup hy]
    exact csSup_le_csSup (bddAbove_floorSet 𝕋 y) ⟨s₀, hs₀T, hs₀x⟩ fun _ hs ↦ ⟨hs.1, hs.2.trans hxy⟩
  · by_cases hy : ({s ∈ (𝕋 : Set ℝ) | s ≤ y}).Nonempty
    · have hbdd : BddBelow (𝕋 : Set ℝ) :=
        ⟨x, fun s hsT ↦ le_of_lt (not_le.mp fun hsx ↦ hx ⟨s, hsT, hsx⟩)⟩
      rcases hy with ⟨s₁, hs₁T, hs₁y⟩
      have hfx : 𝕋.floorPoint x = 𝕋.minPoint := by classical rw [floorPoint_def]; split_ifs; rfl
      rw [hfx, minPoint_def]; exact (csInf_le hbdd hs₁T).trans (le_floorPoint_of_mem hs₁T hs₁y)
    · classical rw [floorPoint_def, floorPoint_def]; split_ifs; exact le_rfl

/-- On compact `𝕋`, every `x ∈ [𝕋.minPoint, 𝕋.maxPoint)` has `𝕋.floorPoint x ∈ 𝕋.kappaTop`. -/
theorem floorPoint_mem_kappaTop_of_lt_maxPoint {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {x : ℝ} (hx0 : 𝕋.minPoint ≤ x) (hx1 : x < 𝕋.maxPoint) : 𝕋.floorPoint x ∈ 𝕋.kappaTop :=
  mem_kappaTop_of_lt_maxPoint hK (floorPoint_mem hK x)
    ((floorPoint_le_of_ge_minPoint hK hx0).trans_lt hx1)

/-- Across any right-scattered gap `[t, σ(t))` (`t ∈ 𝕋`), `𝕋.floorPoint` is constantly `t`. -/
theorem floorPoint_eq_of_mem_Ico_sigma {𝕋 : TimeScale} {t x : ℝ} (ht : t ∈ 𝕋)
    (hx : x ∈ Set.Ico t (𝕋.sigma t)) : 𝕋.floorPoint x = t := by
  apply le_antisymm _ (le_floorPoint_of_mem ht hx.1); rw [floorPoint_eq_sSup ⟨t, ht, hx.1⟩]
  exact csSup_le ⟨t, ht, hx.1⟩ fun s hs ↦ not_lt.mp fun hgt ↦
    𝕋.notMem_of_lt_lt_sigma hgt (hs.2.trans_lt hx.2) hs.1

/-- Any `x ∈ [𝕋.minPoint, 𝕋.maxPoint) \ 𝕋` lies in `(𝕋.floorPoint x, σ(𝕋.floorPoint x))`. -/
theorem mem_Ioo_floorPoint_sigma_of_notMem {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {x : ℝ} (hx0 : 𝕋.minPoint ≤ x) (hx1 : x < 𝕋.maxPoint) (hxT : x ∉ 𝕋) :
    x ∈ Set.Ioo (𝕋.floorPoint x) (𝕋.sigma (𝕋.floorPoint x)) := by
  let u : ℝ := 𝕋.floorPoint x
  have huT : u ∈ 𝕋 := floorPoint_mem hK x
  have hux : u < x :=
    lt_of_le_of_ne (floorPoint_le_of_ge_minPoint hK hx0) (fun heq ↦ hxT (heq ▸ huT))
  refine ⟨hux, not_le.mp fun hfw_le ↦ ?_⟩
  rcases (𝕋.le_sigma u).eq_or_lt with hfw_eq | hfw_gt
  · have hrd : 𝕋.IsRightDense u :=
      isRightDense_iff.mpr ⟨huT, ⟨𝕋.maxPoint, maxPoint_mem hK, hux.trans hx1⟩, hfw_eq.symm⟩
    obtain ⟨s, hsT, hus, hslt⟩ :=
      (isRightDense_iff_forall_exists.mp hrd).2 (x - u) (sub_pos.mpr hux)
    exact hus.not_ge (le_floorPoint_of_mem hsT (by linarith))
  · exact hfw_gt.not_ge (le_floorPoint_of_mem (sigma_mem huT) hfw_le)

/-- Compatibility of `floorPoint` with `𝕋.kappa hne` on `[𝕋.minPoint, 𝕋.maxPoint)`. -/
theorem floorPoint_kappa_eq {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    (hne : 𝕋.kappaTop.Nonempty) {x : ℝ} (hx0 : 𝕋.minPoint ≤ x) (hx1 : x < 𝕋.maxPoint) :
    (𝕋.kappa hne).floorPoint x = 𝕋.floorPoint x := by
  have hminK := mem_kappaTop_of_lt_maxPoint hK (minPoint_mem hK) (hx0.trans_lt hx1)
  have hneK : ({s ∈ ((𝕋.kappa hne : TimeScale) : Set ℝ) | s ≤ x}).Nonempty :=
    ⟨𝕋.minPoint, SetLike.mem_coe.mpr (mem_kappa.mpr hminK), hx0⟩
  have hset : {s ∈ ((𝕋.kappa hne : TimeScale) : Set ℝ) | s ≤ x} = {s ∈ (𝕋 : Set ℝ) | s ≤ x} := by
    ext s; simp only [coe_kappa, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hsK, hsx⟩ ↦ ⟨𝕋.kappaTop_subset_carrier hsK, hsx⟩,
      fun ⟨hsT, hsx⟩ ↦ ⟨mem_kappaTop_of_lt_maxPoint hK hsT (hsx.trans_lt hx1), hsx⟩⟩
  rw [floorPoint_eq_sSup hneK, floorPoint_eq_sSup ⟨𝕋.minPoint, minPoint_mem hK, hx0⟩, hset]

/-- Compatibility of `floorPoint` with `𝕋.restrictIcc ha hab` on `[a, b]`. -/
theorem floorPoint_restrictIcc_eq {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hab : a ≤ b)
    {x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    (𝕋.restrictIcc' ha hab).floorPoint x = 𝕋.floorPoint x := by
  let J : TimeScale := 𝕋.restrictIcc' ha hab
  have haJ : a ∈ J := ⟨ha, le_rfl, hab⟩
  apply le_antisymm
  · rw [floorPoint_eq_sSup ⟨a, haJ, hax⟩]
    exact csSup_le ⟨a, haJ, hax⟩ fun s hs ↦ le_floorPoint_of_mem hs.1.1 hs.2
  · rw [floorPoint_eq_sSup ⟨a, ha, hax⟩]; refine csSup_le ⟨a, ha, hax⟩ fun s hs ↦ ?_
    exact (le_or_gt a s).elim
      (fun has ↦ le_floorPoint_of_mem (𝕋 := J) ⟨hs.1, has, hs.2.trans hxb⟩ hs.2)
      (fun hsa ↦ hsa.le.trans (le_floorPoint_of_mem haJ hax))

section Antiderivative

variable {E : Type*} [NormedAddCommGroup E]

/-- Outside the scattered points of `𝕋`, `fun y ↦ h (𝕋.floorPoint y)` is continuous on
`(𝕋.minPoint, 𝕋.maxPoint)`. -/
theorem continuousAt_comp_floorPoint {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {h : ℝ → E}
    (hcont : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt h 𝕋.kappaTop u)
    {x : ℝ} (hx0 : 𝕋.minPoint < x) (hx1 : x < 𝕋.maxPoint)
    (hnrs : x ∈ 𝕋 → ¬ 𝕋.IsRightScattered x) (hnls : x ∈ 𝕋 → ¬ 𝕋.IsLeftScattered x) :
    ContinuousAt (fun y ↦ h (𝕋.floorPoint y)) x := by
  by_cases hxT : x ∈ 𝕋
  · have hfw : 𝕋.sigma x = x :=
      le_antisymm (not_lt.mp fun hlt ↦ hnrs hxT ⟨hxT, hlt⟩) (𝕋.le_sigma x)
    have hbw : 𝕋.rho x = x :=
      le_antisymm (𝕋.rho_le x) (not_lt.mp fun hlt ↦ hnls hxT ⟨hxT, hlt⟩)
    have hld : 𝕋.IsLeftDense x :=
      isLeftDense_iff.mpr ⟨hxT, ⟨𝕋.minPoint, minPoint_mem hK, hx0⟩, hbw⟩
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₀, hδ₀, Hh⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont x (mem_kappaTop_of_lt_maxPoint hK hxT hx1) hfw) ε hε
    let η : ℝ := min δ₀ (𝕋.maxPoint - x)
    have hη : 0 < η := lt_min hδ₀ (sub_pos.mpr hx1)
    obtain ⟨u, huT, hugt, hult⟩ := (isLeftDense_iff_forall_exists.mp hld).2 η hη
    refine ⟨min (x - u) η, lt_min (sub_pos.mpr hult) hη, fun y hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    have huy : u ≤ y := by linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).1]
    have hy_lt := (abs_lt.mp (hdist.trans_le (min_le_right _ _))).2
    have hy_max : y < 𝕋.maxPoint := by linarith [min_le_right δ₀ (𝕋.maxPoint - x)]
    have hy_min : 𝕋.minPoint ≤ y := (minPoint_le_of_mem hK huT).trans huy
    have hzu : u ≤ 𝕋.floorPoint y := le_floorPoint_of_mem huT huy
    have hzy : 𝕋.floorPoint y ≤ y := floorPoint_le_of_ge_minPoint hK hy_min
    have hz_dist : dist (𝕋.floorPoint y) x < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_left δ₀ (𝕋.maxPoint - x)],
        by linarith [min_le_left δ₀ (𝕋.maxPoint - x)]⟩
    rw [floorPoint_eq_self hxT]
    exact Hh (floorPoint_mem_kappaTop_of_lt_maxPoint hK hy_min hy_max) hz_dist
  · have hx_gap := mem_Ioo_floorPoint_sigma_of_notMem hK hx0.le hx1 hxT
    have hev : (fun y ↦ h (𝕋.floorPoint y)) =ᶠ[nhds x] (fun _ ↦ h (𝕋.floorPoint x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_gap] with y hy
      rw [floorPoint_eq_of_mem_Ico_sigma (floorPoint_mem hK x) ⟨hy.1.le, hy.2⟩]
    exact continuousAt_const.congr hev.symm

/-- Bochner interval integrability of `fun x ↦ h (𝕋.floorPoint x)` between any `s, t ∈ 𝕋`. -/
theorem intervalIntegrable_comp_floorPoint {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {h : ℝ → E} (hbdd : ∃ C, ∀ u ∈ 𝕋.kappaTop, ‖h u‖ ≤ C)
    (hcont : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt h 𝕋.kappaTop u)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    IntervalIntegrable (fun x ↦ h (𝕋.floorPoint x)) MeasureTheory.volume s t := by
  wlog hle : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hle)).symm
  rcases hle.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  rcases hbdd with ⟨C, hC⟩
  let S_sc : Set ℝ := 𝕋.rightScatteredSet ∪ 𝕋.leftScatteredSet
  have hS_cnt : S_sc.Countable := 𝕋.countable_rightScatteredSet.union 𝕋.countable_leftScatteredSet
  let K : Set ℝ := S_scᶜ ∩ Set.Ioo s t
  have hcontK : ContinuousOn (fun x ↦ h (𝕋.floorPoint x)) K := fun x ⟨hxS, hxs, hxt⟩ ↦
    (continuousAt_comp_floorPoint hK hcont ((minPoint_le_of_mem hK hs).trans_lt hxs)
      (hxt.trans_le (le_maxPoint_of_mem hK ht)) (fun _ hrs ↦ hxS (Or.inl hrs))
      (fun _ hls ↦ hxS (Or.inr hls))).continuousWithinAt
  have haesm_K := hcontK.aestronglyMeasurable
    (μ := MeasureTheory.volume) (hS_cnt.measurableSet.compl.inter _root_.measurableSet_Ioo)
  have hmeas_eq :
      MeasureTheory.volume.restrict K = MeasureTheory.volume.restrict (Set.uIoc s t) := by
    rw [← MeasureTheory.Measure.restrict_restrict' _root_.measurableSet_Ioo,
      hS_cnt.measure_restrict_compl,
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc, Set.uIoc_of_le hlt.le]
  rw [hmeas_eq] at haesm_K
  refine (intervalIntegrable_const (c := max C 0)).mono_fun' haesm_K ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
    MeasureTheory.Measure.ae_ne _ t] with x hx_uIoc hx_ne
  rw [Set.uIoc_of_le hlt.le] at hx_uIoc
  exact (hC _ (floorPoint_mem_kappaTop_of_lt_maxPoint hK
    ((minPoint_le_of_mem hK hs).trans hx_uIoc.1.le)
    ((lt_of_le_of_ne hx_uIoc.2 hx_ne).trans_le (le_maxPoint_of_mem hK ht)))).trans
    (le_max_left C 0)

section NormedSpace

variable [NormedSpace ℝ E]

/-- Oriented floor-step **`Δ`-antiderivative** `∫ x in a..t, h (𝕋.floorPoint x)` on `𝕋`. -/
noncomputable def deltaAntideriv (𝕋 : TimeScale) (h : ℝ → E) (a t : ℝ) : E :=
  ∫ x in a..t, h (𝕋.floorPoint x)

/-- Definitional unfolding of `TimeScale.deltaAntideriv`. -/
theorem deltaAntideriv_def (𝕋 : TimeScale) (h : ℝ → E) (a t : ℝ) :
    𝕋.deltaAntideriv h a t = ∫ x in a..t, h (𝕋.floorPoint x) := by rfl

/-- Evaluation of `deltaAntideriv` at the basepoint `t = a` vanishes. -/
@[simp]
theorem deltaAntideriv_self (𝕋 : TimeScale) (h : ℝ → E) (a : ℝ) :
    𝕋.deltaAntideriv h a a = 0 := by simp [deltaAntideriv_def]

/-- Subtraction across basepoints: `F(t) - F(s) = ∫ x in s..t, h (𝕋.floorPoint x)`. -/
theorem deltaAntideriv_sub_deltaAntideriv {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {h : ℝ → E} (hbdd : ∃ C, ∀ u ∈ 𝕋.kappaTop, ‖h u‖ ≤ C)
    (hcont : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt h 𝕋.kappaTop u)
    {a s t : ℝ} (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.deltaAntideriv h a t - 𝕋.deltaAntideriv h a s = 𝕋.deltaAntideriv h s t :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_comp_floorPoint hK hbdd hcont ha ht)
    (intervalIntegrable_comp_floorPoint hK hbdd hcont ha hs)

/-- Global Lipschitz bound `‖F(t) - F(s)‖ ≤ C * |t - s|` for `𝕋.deltaAntideriv h a` on compact
`𝕋`. -/
theorem norm_deltaAntideriv_sub_le {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {h : ℝ → E}
    {C : ℝ} (hbound : ∀ u ∈ 𝕋.kappaTop, ‖h u‖ ≤ C)
    (hcont : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt h 𝕋.kappaTop u)
    {a s t : ℝ} (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    ‖𝕋.deltaAntideriv h a t - 𝕋.deltaAntideriv h a s‖ ≤ C * |t - s| := by
  rw [deltaAntideriv_sub_deltaAntideriv hK ⟨C, hbound⟩ hcont ha hs ht, deltaAntideriv_def]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (max s t)] with x hx_ne hx_mem
  exact hbound _ (floorPoint_mem_kappaTop_of_lt_maxPoint hK
    ((le_min (minPoint_le_of_mem hK hs) (minPoint_le_of_mem hK ht)).trans hx_mem.1.le)
    ((lt_of_le_of_ne hx_mem.2 hx_ne).trans_le
      (max_le (le_maxPoint_of_mem hK hs) (le_maxPoint_of_mem hK ht))))

/-- Continuity of `𝕋.deltaAntideriv h a` on `𝕋`. -/
theorem continuousOn_deltaAntideriv {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {h : ℝ → E}
    (hbdd : ∃ C, ∀ u ∈ 𝕋.kappaTop, ‖h u‖ ≤ C)
    (hcont : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt h 𝕋.kappaTop u)
    {a : ℝ} (ha : a ∈ 𝕋) : ContinuousOn (𝕋.deltaAntideriv h a) (𝕋 : Set ℝ) := by
  rcases hbdd with ⟨C, hC⟩
  let M : ℝ := max C 0 + 1
  have hM : 0 < M := by positivity
  intro t ht; refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨ε / M, div_pos hε hM, ?_⟩
  intro s hs hdist; rw [Real.dist_eq] at hdist; rw [dist_eq_norm]
  have hCM : C ≤ M := (le_max_left C 0).trans (by dsimp [M]; linarith)
  exact (norm_deltaAntideriv_sub_le hK hC hcont ha ht hs).trans_lt
    ((mul_le_mul_of_nonneg_right hCM (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hdist hM).trans_eq (mul_div_cancel₀ ε hM.ne')))

variable [CompleteSpace E]

/-- Exact jump increment `F(σ(t)) - F(t) = μ(t) • h(t)` across `[t, σ(t)]` for any `t ∈ 𝕋`. -/
theorem deltaAntideriv_sigma_sub {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {h : ℝ → E}
    (hbdd : ∃ C, ∀ u ∈ 𝕋.kappaTop, ‖h u‖ ≤ C)
    (hcont : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt h 𝕋.kappaTop u)
    {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.deltaAntideriv h a (𝕋.sigma t) - 𝕋.deltaAntideriv h a t = 𝕋.mu t • h t := by
  rw [deltaAntideriv_sub_deltaAntideriv hK hbdd hcont ha ht (sigma_mem ht),
    deltaAntideriv_def, intervalIntegral.integral_congr_Ioo_of_le (𝕋.le_sigma t)
      (fun x hx ↦ by rw [floorPoint_eq_of_mem_Ico_sigma ht ⟨hx.1.le, hx.2⟩]),
    intervalIntegral.integral_const, mu_def]

/-- Floor-step fundamental theorem of `Δ`-calculus: if `𝕋` is compact and `h : ℝ → E` is bounded
on `𝕋.kappaTop` and continuous within `𝕋.kappaTop` at every `u ∈ 𝕋.kappaTop` with `σ(u) = u`,
then `𝕋.deltaAntideriv h a` (`a ∈ 𝕋`) has `Δ`-derivative `h t` at every `t ∈ 𝕋.kappaTop`. -/
theorem hasVectorDeltaDerivAt_deltaAntideriv {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {h : ℝ → E} (hbdd : ∃ C, ∀ u ∈ 𝕋.kappaTop, ‖h u‖ ≤ C)
    (hcont : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt h 𝕋.kappaTop u)
    {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop) :
    𝕋.HasVectorDeltaDerivAt (𝕋.deltaAntideriv h a) (h t) t := by
  have htT : t ∈ 𝕋 := 𝕋.kappaTop_subset_carrier ht
  rcases (𝕋.le_sigma t).eq_or_lt with hfw | hrs
  · rw [hasVectorDeltaDerivAt_def]; refine ⟨ht, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, Hh⟩ := Metric.continuousWithinAt_iff.mp (hcont t ht hfw.symm) ε hε
    refine ⟨δ, hδ, fun s hsT hdist ↦ ?_⟩; rw [← hfw]
    by_cases hst : s = t
    · subst hst; simp
    · rw [deltaAntideriv_sub_deltaAntideriv hK hbdd hcont ha hsT htT, deltaAntideriv_def,
        ← intervalIntegral.integral_const (h t), ← intervalIntegral.integral_sub
          (intervalIntegrable_comp_floorPoint hK hbdd hcont hsT htT) intervalIntegrable_const]
      apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
      filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (max s t)] with x hne hmem
      have hx_lt : x < max s t := lt_of_le_of_ne hmem.2 hne
      have hpT : min s t ∈ 𝕋 := by rcases min_choice s t with h' | h' <;> rw [h'] <;> assumption
      have hqT : max s t ∈ 𝕋 := by rcases max_choice s t with h' | h' <;> rw [h'] <;> assumption
      have hx_min : 𝕋.minPoint ≤ x := (minPoint_le_of_mem hK hpT).trans hmem.1.le
      have hx_max : x < 𝕋.maxPoint := hx_lt.trans_le (le_maxPoint_of_mem hK hqT)
      have hzK := floorPoint_mem_kappaTop_of_lt_maxPoint hK hx_min hx_max
      have hzp : min s t ≤ 𝕋.floorPoint x := le_floorPoint_of_mem hpT hmem.1.le
      have hzq : 𝕋.floorPoint x ≤ max s t := (floorPoint_le_of_ge_minPoint hK hx_min).trans hx_lt.le
      have hgap : max s t - min s t = |s - t| := by rw [max_sub_min_eq_abs, abs_sub_comm]
      have hz_dist : dist (𝕋.floorPoint x) t < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_right s t, le_max_right s t],
          by linarith [min_le_right s t, le_max_right s t]⟩
      exact le_of_lt (by simpa [dist_eq_norm] using Hh hzK hz_dist)
  · have hrs' : 𝕋.IsRightScattered t := ⟨htT, hrs⟩
    rw [hasVectorDeltaDerivAt_iff_of_isRightScattered hrs']
    refine ⟨continuousOn_deltaAntideriv hK hbdd hcont ha t htT, ?_⟩
    rw [deltaAntideriv_sigma_sub hK hbdd hcont ha htT, inv_smul_smul₀ hrs'.mu_pos.ne']

/-- Evaluation `𝕋.vectorDeltaDeriv (𝕋.deltaAntideriv h a) t = h t` for every `t ∈ 𝕋.kappaTop`. -/
theorem vectorDeltaDeriv_deltaAntideriv {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {h : ℝ → E}
    (hbdd : ∃ C, ∀ u ∈ 𝕋.kappaTop, ‖h u‖ ≤ C)
    (hcont : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt h 𝕋.kappaTop u)
    {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop) :
    𝕋.vectorDeltaDeriv (𝕋.deltaAntideriv h a) t = h t :=
  (hasVectorDeltaDerivAt_deltaAntideriv hK hbdd hcont ha ht).vectorDeltaDeriv_eq

/-- Fundamental theorem of `Δ`-calculus specialized to `ContinuousOn h 𝕋.kappaTop`. -/
theorem hasVectorDeltaDerivAt_deltaAntideriv_of_continuousOn {𝕋 : TimeScale}
    (hK : IsCompact (𝕋 : Set ℝ)) {h : ℝ → E} (hcont : ContinuousOn h 𝕋.kappaTop)
    {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop) :
    𝕋.HasVectorDeltaDerivAt (𝕋.deltaAntideriv h a) (h t) t :=
  hasVectorDeltaDerivAt_deltaAntideriv hK
    ((isCompact_kappaTop hK).exists_bound_of_continuousOn hcont) (fun u hu _ ↦ hcont u hu) ha ht

/-- Integral recovery `f t = f a + 𝕋.deltaAntideriv (𝕋.vectorDeltaDeriv f) a t` on compact
`𝕋`. -/
theorem eq_add_deltaAntideriv_vectorDeltaDeriv {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {f : ℝ → E} (hf : ∀ u ∈ 𝕋.kappaTop, 𝕋.VectorDeltaDifferentiableAt f u)
    (hbdd : ∃ C, ∀ u ∈ 𝕋.kappaTop, ‖𝕋.vectorDeltaDeriv f u‖ ≤ C)
    (hcont : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u →
      ContinuousWithinAt (𝕋.vectorDeltaDeriv f) 𝕋.kappaTop u)
    {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋) :
    f t = f a + 𝕋.deltaAntideriv (𝕋.vectorDeltaDeriv f) a t := by
  let g : ℝ → E := fun s ↦ f s - 𝕋.deltaAntideriv (𝕋.vectorDeltaDeriv f) a s
  have hg : ∀ u ∈ 𝕋.kappaTop, 𝕋.HasVectorDeltaDerivAt g 0 u := fun u hu ↦ by
    simpa using (hf u hu).hasVectorDeltaDerivAt.sub
      (hasVectorDeltaDerivAt_deltaAntideriv hK hbdd hcont ha hu)
  have heq : g t = g a := eq_of_vectorDeltaDeriv_eq_zero hK
    (fun u hu ↦ (hg u hu).vectorDeltaDifferentiableAt)
    (fun u hu ↦ (hg u hu).vectorDeltaDeriv_eq) ha ht
  dsimp [g] at heq; rw [deltaAntideriv_self, sub_zero] at heq; exact eq_add_of_sub_eq heq

/-- Integral recovery specialized to `ContinuousOn (𝕋.vectorDeltaDeriv f) 𝕋.kappaTop`. -/
theorem eq_add_deltaAntideriv_vectorDeltaDeriv_of_continuousOn {𝕋 : TimeScale}
    (hK : IsCompact (𝕋 : Set ℝ)) {f : ℝ → E}
    (hf : ∀ u ∈ 𝕋.kappaTop, 𝕋.VectorDeltaDifferentiableAt f u)
    (hcont : ContinuousOn (𝕋.vectorDeltaDeriv f) 𝕋.kappaTop) {a t : ℝ} (ha : a ∈ 𝕋)
    (ht : t ∈ 𝕋) :
    f t = f a + 𝕋.deltaAntideriv (𝕋.vectorDeltaDeriv f) a t :=
  eq_add_deltaAntideriv_vectorDeltaDeriv hK hf
    ((isCompact_kappaTop hK).exists_bound_of_continuousOn hcont) (fun u hu _ ↦ hcont u hu) ha ht

end NormedSpace

end Antiderivative

end TimeScale
