module

public import PaperLib.Analysis.TimeScales.Basic

import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic.Linarith

/-!
# Hilger Time Scale Extensions: Graininess, Continuity of `σ`, and Derived Time Scales

Extensions on top of the canonical time scale carrier `_root_.TimeScale`
(`PaperLib.Analysis.TimeScales.Basic`) under standard Lean axioms:

1. **Graininess characterizations and continuity of `σ`**:
   `TimeScale.mu_pos_iff`, `TimeScale.mu_eq_zero_iff`, `TimeScale.add_mu`, and
   `TimeScale.continuousWithinAt_sigma` at non-right-scattered points.
2. **Closedness, accumulation points, and derived time scales `𝕋^κ` and `𝕋^{κ^2}`**:
   explicit endpoint characterizations of `𝕋.kappaTop`
   (`mem_kappaTop_iff_not_isGreatest`, `kappaTop_eq_self_of_isLeftDense_max`,
   `kappaTop_eq_self_of_forall_not_isGreatest`,
   `kappaTop_eq_sdiff_singleton_of_not_isLeftDense`, `kappaTop_eq_sdiff_Ioc_of_isGreatest`),
   closedness (`isClosed_kappaTop`), accumulation-point density
   (`exists_mem_ne_abs_sub_lt_of_mem_kappaTop`, `accPt_principal_of_mem_kappaTop`), the derived
   time scale `TimeScale.kappa` with `sigma_kappa_eq`, and the second derived set
   `TimeScale.kappaTop2` (`kappaTop2_eq_kappa_kappaTop`, `isClosed_kappaTop2`).

## Main declarations

* `TimeScale.mu_pos_iff`, `TimeScale.mu_eq_zero_iff`, `TimeScale.add_mu`,
  `TimeScale.continuousWithinAt_sigma`.
* `TimeScale.mem_kappaTop_iff_not_isGreatest`, `TimeScale.mem_kappaTop_of_lt_mem`,
  `TimeScale.kappaTop_eq_self_of_isLeftDense_max`,
  `TimeScale.kappaTop_eq_self_of_forall_not_isGreatest`,
  `TimeScale.kappaTop_eq_sdiff_singleton_of_not_isLeftDense`,
  `TimeScale.kappaTop_eq_sdiff_Ioc_of_isGreatest`.
* `TimeScale.isClosed_kappaTop`, `TimeScale.exists_mem_ne_abs_sub_lt_of_mem_kappaTop`,
  `TimeScale.accPt_principal_of_mem_kappaTop`, `TimeScale.kappa`, `TimeScale.sigma_kappa_eq`,
  `TimeScale.kappaTop2`, `TimeScale.kappaTop2_eq_kappa_kappaTop`,
  `TimeScale.isClosed_kappaTop2`.
-/

public section

namespace TimeScale

/-! ### 1. Graininess Characterizations and Continuity of `σ` -/

/-- Graininess is strictly positive if and only if `t < 𝕋.sigma t`. -/
@[simp, grind =]
theorem mu_pos_iff {𝕋 : TimeScale} {t : ℝ} :
    0 < 𝕋.mu t ↔ t < 𝕋.sigma t := by
  rw [mu_def, sub_pos]

/-- Graininess vanishes if and only if `𝕋.sigma t = t`. -/
@[simp, grind =]
theorem mu_eq_zero_iff {𝕋 : TimeScale} {t : ℝ} :
    𝕋.mu t = 0 ↔ 𝕋.sigma t = t := by
  rw [mu_def, sub_eq_zero]

/-- Identity `t + 𝕋.mu t = 𝕋.sigma t`. -/
@[simp]
theorem add_mu (𝕋 : TimeScale) (t : ℝ) : t + 𝕋.mu t = 𝕋.sigma t :=
  add_sub_cancel _ _

/-- Continuity of `𝕋.sigma` within `𝕋` at any non-right-scattered point `t ∈ 𝕋`. -/
theorem continuousWithinAt_sigma {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋)
    (h : 𝕋.sigma t = t) : ContinuousWithinAt 𝕋.sigma (𝕋 : Set ℝ) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hup : ∃ u ∈ 𝕋, t < u
  · obtain ⟨u, huT, htu, hult⟩ :=
      (isRightDense_iff_forall_exists.mp ⟨ht, hup, h⟩).2 ε hε
    refine ⟨min ε (u - t), lt_min hε (sub_pos.mpr htu), fun s hsT hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢; rw [h]
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hle := sigma_le_of_mem_of_lt ht hst
      have hge := 𝕋.le_sigma s
      have := (abs_lt.mp (hdist.trans_le (min_le_left _ _))).1
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · simp [h, hε]
    · have := (abs_lt.mp (hdist.trans_le (min_le_right _ _))).2
      have hle := sigma_le_of_mem_of_lt huT (by linarith : s < u)
      have hge := 𝕋.le_sigma s
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · refine ⟨ε, hε, fun s hsT hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢; rw [h]
    have hst : s ≤ t := not_lt.mp fun hts ↦ hup ⟨s, hsT, hts⟩
    rcases hst.eq_or_lt with rfl | hlt
    · simp [h, hε]
    · have hle := sigma_le_of_mem_of_lt ht hlt
      have hge := 𝕋.le_sigma s
      have := (abs_lt.mp hdist).1
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### 2. Closedness, Accumulation Points, and Derived Time Scales `𝕋^κ` and `𝕋^{κ^2}` -/

/-- Characterization of `𝕋.kappaTop` as removing a non-left-dense maximum (if one exists). -/
theorem mem_kappaTop_iff_not_isGreatest {𝕋 : TimeScale} {t : ℝ} :
    t ∈ 𝕋.kappaTop ↔ t ∈ 𝕋 ∧ ¬ (IsGreatest (𝕋 : Set ℝ) t ∧ ¬ 𝕋.IsLeftDense t) := by
  rw [mem_kappaTop_iff]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun ⟨hmax, hnld⟩ ↦ h.elim (fun ⟨s, hs, hts⟩ ↦ ?_) hnld⟩
    exact hts.not_ge (hmax.2 hs)
  · rintro ⟨ht, hnot⟩
    refine ⟨ht, ?_⟩
    by_cases hup : ∃ s ∈ 𝕋, t < s
    · exact Or.inl hup
    · right
      by_contra hnld
      exact hnot ⟨⟨ht, fun s hs ↦ not_lt.mp fun hts ↦ hup ⟨s, hs, hts⟩⟩, hnld⟩

/-- Any point `t ∈ 𝕋` strictly below another point `s ∈ 𝕋` belongs to `𝕋.kappaTop`. -/
theorem mem_kappaTop_of_lt_mem {𝕋 : TimeScale} {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋)
    (hts : t < s) : t ∈ 𝕋.kappaTop :=
  ⟨ht, Or.inl ⟨s, hs, hts⟩⟩

/-- When `𝕋` has a left-dense maximum `m`, `𝕋.kappaTop = 𝕋`. -/
theorem kappaTop_eq_self_of_isLeftDense_max {𝕋 : TimeScale} {m : ℝ}
    (hmax : IsGreatest (𝕋 : Set ℝ) m) (hld : 𝕋.IsLeftDense m) :
    𝕋.kappaTop = (𝕋 : Set ℝ) := by
  ext t
  simp only [mem_kappaTop_iff_not_isGreatest, SetLike.mem_coe]
  exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, fun ⟨htmax, hnld⟩ ↦ hnld (htmax.unique hmax ▸ hld)⟩⟩

/-- When `𝕋` has no greatest element, `𝕋.kappaTop = 𝕋`. -/
theorem kappaTop_eq_self_of_forall_not_isGreatest {𝕋 : TimeScale}
    (h : ∀ m, ¬ IsGreatest (𝕋 : Set ℝ) m) : 𝕋.kappaTop = (𝕋 : Set ℝ) := by
  ext t
  simp only [mem_kappaTop_iff_not_isGreatest, SetLike.mem_coe]
  exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, fun ⟨hm, _⟩ ↦ h t hm⟩⟩

/-- When `𝕋` has a maximum `m` that is not left-dense, `𝕋.kappaTop = 𝕋 \ {m}`. -/
theorem kappaTop_eq_sdiff_singleton_of_not_isLeftDense {𝕋 : TimeScale} {m : ℝ}
    (hmax : IsGreatest (𝕋 : Set ℝ) m) (hnld : ¬ 𝕋.IsLeftDense m) :
    𝕋.kappaTop = (𝕋 : Set ℝ) \ {m} := by
  ext t
  simp only [mem_kappaTop_iff_not_isGreatest, Set.mem_sdiff, Set.mem_singleton_iff,
    SetLike.mem_coe]
  constructor
  · rintro ⟨ht, hnot⟩
    refine ⟨ht, ?_⟩
    rintro rfl
    exact hnot ⟨hmax, hnld⟩
  · rintro ⟨ht, hne⟩
    exact ⟨ht, fun ⟨htmax, _⟩ ↦ hne (htmax.unique hmax)⟩

/-- Hilger's interval-subtraction formula: when `𝕋` has a left-scattered maximum `m`,
`𝕋.kappaTop = 𝕋 \ (ρ(m), m]`. -/
theorem kappaTop_eq_sdiff_Ioc_of_isGreatest {𝕋 : TimeScale} {m : ℝ}
    (hmax : IsGreatest (𝕋 : Set ℝ) m) (hls : 𝕋.rho m < m) :
    𝕋.kappaTop = (𝕋 : Set ℝ) \ Set.Ioc (𝕋.rho m) m := by
  rw [kappaTop_eq_sdiff_singleton_of_not_isLeftDense hmax (fun h ↦ hls.ne h.2.2)]
  ext t
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Ioc, SetLike.mem_coe]
  constructor
  · rintro ⟨ht, hne⟩
    refine ⟨ht, fun ⟨hgt, hle⟩ ↦ ?_⟩
    exact 𝕋.notMem_of_rho_lt_lt hgt (lt_of_le_of_ne hle hne) ht
  · rintro ⟨ht, hnot⟩
    refine ⟨ht, ?_⟩
    rintro rfl
    exact hnot ⟨hls, le_rfl⟩

/-- `𝕋.kappaTop` is always a closed subset of `ℝ`. -/
theorem isClosed_kappaTop (𝕋 : TimeScale) : IsClosed 𝕋.kappaTop := by
  by_cases hex : ∃ m, IsGreatest (𝕋 : Set ℝ) m ∧ ¬ 𝕋.IsLeftDense m
  · rcases hex with ⟨m, hmax, hnld⟩
    by_cases hlow : ∃ s ∈ 𝕋, s < m
    · have hls : 𝕋.rho m < m :=
        lt_of_le_of_ne (𝕋.rho_le m) (fun heq ↦ hnld ⟨hmax.1, hlow, heq⟩)
      have hEq : 𝕋.kappaTop = (𝕋 : Set ℝ) ∩ Set.Iic (𝕋.rho m) := by
        rw [kappaTop_eq_sdiff_Ioc_of_isGreatest hmax hls]
        ext t
        simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe]
        exact ⟨fun ⟨ht, hnot⟩ ↦ ⟨ht, not_lt.mp fun hgt ↦ hnot ⟨hgt, hmax.2 ht⟩⟩,
          fun ⟨ht, hle⟩ ↦ ⟨ht, fun ⟨hgt, _⟩ ↦ hgt.not_ge hle⟩⟩
      rw [hEq]
      exact 𝕋.isClosed.inter isClosed_Iic
    · have hEmpty : 𝕋.kappaTop = ∅ := by
        rw [kappaTop_eq_sdiff_singleton_of_not_isLeftDense hmax hnld]
        ext t
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and, not_not, SetLike.mem_coe]
        intro ht
        by_contra hne
        exact hlow ⟨t, ht, lt_of_le_of_ne (hmax.2 ht) hne⟩
      rw [hEmpty]
      exact isClosed_empty
  · push Not at hex
    have hEq : 𝕋.kappaTop = (𝕋 : Set ℝ) := by
      ext t
      simp only [mem_kappaTop_iff_not_isGreatest, SetLike.mem_coe]
      exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, fun ⟨hm, hnld⟩ ↦ hnld (hex t hm)⟩⟩
    rw [hEq]
    exact 𝕋.isClosed

/-- Every non-right-scattered point `t ∈ 𝕋.kappaTop` is a metric cluster point of `𝕋`. -/
theorem exists_mem_ne_abs_sub_lt_of_mem_kappaTop {𝕋 : TimeScale} {t : ℝ}
    (ht : t ∈ 𝕋.kappaTop) (hfw : 𝕋.sigma t = t) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ 𝕋, s ≠ t ∧ |s - t| < ε := by
  by_cases hup : ∃ s ∈ 𝕋, t < s
  · obtain ⟨s, hsT, hts, hslt⟩ := (isRightDense_iff_forall_exists.mp ⟨ht.1, hup, hfw⟩).2 ε hε
    exact ⟨s, hsT, hts.ne', abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have hmax : IsGreatest (𝕋 : Set ℝ) t :=
      ⟨ht.1, fun s hsT ↦ not_lt.mp fun hts ↦ hup ⟨s, hsT, hts⟩⟩
    have hld : 𝕋.IsLeftDense t := by
      by_contra hnld
      exact (mem_kappaTop_iff_not_isGreatest.mp ht).2 ⟨hmax, hnld⟩
    obtain ⟨s, hsT, hsgt, hst⟩ := (isLeftDense_iff_forall_exists.mp hld).2 ε hε
    exact ⟨s, hsT, hst.ne, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Every non-right-scattered point `t ∈ 𝕋.kappaTop` is an accumulation point (`AccPt`) of `𝕋`. -/
theorem accPt_principal_of_mem_kappaTop {𝕋 : TimeScale} {t : ℝ}
    (ht : t ∈ 𝕋.kappaTop) (hfw : 𝕋.sigma t = t) :
    AccPt t (Filter.principal (𝕋 : Set ℝ)) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s, hsT, hne, hlt⟩ := exists_mem_ne_abs_sub_lt_of_mem_kappaTop ht hfw hε
  exact ⟨s, ⟨hball (by rwa [Metric.mem_ball, Real.dist_eq]), hsT⟩, hne⟩

/-- The derived time scale `𝕋^κ` when `𝕋.kappaTop` is nonempty. -/
def kappa (𝕋 : TimeScale) (hne : 𝕋.kappaTop.Nonempty) : TimeScale where
  carrier := 𝕋.kappaTop
  nonempty' := hne
  isClosed' := 𝕋.isClosed_kappaTop

/-- Coercing `𝕋.kappa hne` yields `𝕋.kappaTop`. -/
@[simp, grind =]
theorem coe_kappa (𝕋 : TimeScale) (hne : 𝕋.kappaTop.Nonempty) :
    ((𝕋.kappa hne : TimeScale) : Set ℝ) = 𝕋.kappaTop := by rfl

/-- Membership in `𝕋.kappa hne` is membership in `𝕋.kappaTop`. -/
@[simp, grind =]
theorem mem_kappa {𝕋 : TimeScale} {hne : 𝕋.kappaTop.Nonempty} {t : ℝ} :
    t ∈ 𝕋.kappa hne ↔ t ∈ 𝕋.kappaTop := by rfl

/-- Whenever `𝕋.sigma t ∈ 𝕋.kappaTop`, `(𝕋.kappa hne).sigma t = 𝕋.sigma t`. -/
theorem sigma_kappa_eq {𝕋 : TimeScale} {hne : 𝕋.kappaTop.Nonempty} {t : ℝ}
    (hmem : 𝕋.sigma t ∈ 𝕋.kappaTop) :
    (𝕋.kappa hne).sigma t = 𝕋.sigma t := by
  rcases (𝕋.le_sigma t).eq_or_lt with heq | hlt
  · rw [← heq]
    apply le_antisymm _ ((𝕋.kappa hne).le_sigma t)
    by_cases hup : ∃ s ∈ 𝕋.kappaTop, t < s
    · rcases hup with ⟨s, hsK, hts⟩
      have htT : t ∈ 𝕋 := heq ▸ sigma_mem_of_exists ⟨s, hsK.1, hts⟩
      have hrd : 𝕋.IsRightDense t := ⟨htT, ⟨s, hsK.1, hts⟩, heq.symm⟩
      by_contra! hgt
      obtain ⟨u, huT, htu, hult⟩ :=
        (isRightDense_iff_forall_exists.mp hrd).2 ((𝕋.kappa hne).sigma t - t) (sub_pos.mpr hgt)
      have hus : u < s :=
        hult.trans_le (by linarith [sigma_le_of_mem_of_lt (𝕋 := 𝕋.kappa hne) hsK hts])
      have hK := mem_kappaTop_of_lt_mem huT hsK.1 hus
      have hle := sigma_le_of_mem_of_lt (𝕋 := 𝕋.kappa hne) hK htu
      linarith
    · exact (sigma_eq_self_of_forall_le (𝕋 := 𝕋.kappa hne) fun s hsK ↦
        not_lt.mp fun hts ↦ hup ⟨s, hsK, hts⟩).le
  · apply le_antisymm (sigma_le_of_mem_of_lt (𝕋 := 𝕋.kappa hne) hmem hlt)
    have hneK : ∃ s ∈ 𝕋.kappa hne, t < s := ⟨𝕋.sigma t, hmem, hlt⟩
    rw [sigma_eq_sInf_of_exists hneK]
    exact le_csInf hneK fun s hs ↦ sigma_le_of_mem_of_lt hs.1.1 hs.2

/-- Second derived set `𝕋^{κ^2} = (𝕋^κ)^κ` (empty if `𝕋^κ` is empty). -/
noncomputable def kappaTop2 (𝕋 : TimeScale) : Set ℝ := by
  classical
  exact if h : 𝕋.kappaTop.Nonempty then (𝕋.kappa h).kappaTop else ∅

/-- Definitional unfolding of `kappaTop2`. -/
theorem kappaTop2_def (𝕋 : TimeScale) :
    𝕋.kappaTop2 =
      by classical exact if h : 𝕋.kappaTop.Nonempty then (𝕋.kappa h).kappaTop else ∅ := by rfl

/-- Unfolding `𝕋.kappaTop2` when `𝕋.kappaTop` is nonempty. -/
@[simp]
theorem kappaTop2_eq_kappa_kappaTop {𝕋 : TimeScale} (hne : 𝕋.kappaTop.Nonempty) :
    𝕋.kappaTop2 = (𝕋.kappa hne).kappaTop := by
  classical
  rw [kappaTop2_def]
  split_ifs
  rfl

/-- Inclusion `𝕋.kappaTop2 ⊆ 𝕋.kappaTop`. -/
theorem kappaTop2_subset_kappaTop (𝕋 : TimeScale) : 𝕋.kappaTop2 ⊆ 𝕋.kappaTop := by
  classical
  rw [kappaTop2_def]
  split_ifs with h
  · exact (𝕋.kappa h).kappaTop_subset_carrier
  · exact Set.empty_subset _

/-- Inclusion `𝕋.kappaTop2 ⊆ 𝕋`. -/
theorem kappaTop2_subset_carrier (𝕋 : TimeScale) : 𝕋.kappaTop2 ⊆ (𝕋 : Set ℝ) :=
  𝕋.kappaTop2_subset_kappaTop.trans 𝕋.kappaTop_subset_carrier

/-- `𝕋.kappaTop2` is always closed in `ℝ`. -/
theorem isClosed_kappaTop2 (𝕋 : TimeScale) : IsClosed 𝕋.kappaTop2 := by
  classical
  rw [kappaTop2_def]
  split_ifs with h
  · exact (𝕋.kappa h).isClosed_kappaTop
  · exact isClosed_empty

end TimeScale
