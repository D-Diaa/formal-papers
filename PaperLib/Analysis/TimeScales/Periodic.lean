module

public import PaperLib.Analysis.TimeScales.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.Real

/-!
# Discreteness, Continuity, Time-Scale Induction, and Periodic Time Scales

This module extends the foundational time-scale calculus (`PaperLib.Analysis.TimeScales.Basic`)
with interval and jump bridge lemmas, point and time-scale classifications (`IsIsolated`,
`IsDensePt`, `IsDiscrete`, `IsContinuous`), the time-scale induction principle (`induction_Icc`),
periodic time scales (`IsPeriodic`), and canonical constructors (`scaledInt`, `ofIsCompact`,
`periodicIntervals`) under standard Lean axioms.

## Main declarations

* **Interval and jump bridges**: `TimeScale.kappaTop_eq_carrier_of_not_bddAbove`,
  `TimeScale.Ico_subset_Icc`, `TimeScale.Icc_subset_Icc_of_le`, `TimeScale.Ico_subset_Ico_of_le`,
  `TimeScale.isRightDense_or_isRightScattered`, `TimeScale.isLeftDense_or_isLeftScattered`,
  `TimeScale.sigma_rho_of_lt`, `TimeScale.le_rho_of_lt`, `TimeScale.sigma_le_of_lt`.
* **Point and time-scale classifications**: `TimeScale.IsIsolated`, `TimeScale.IsDensePt`,
  `TimeScale.IsDiscrete`, `TimeScale.isDiscrete_iff_forall_Icc_finite`,
  `TimeScale.isDiscrete_iff_forall_isIsolated`, `TimeScale.IsDiscrete.finite_Icc`,
  `TimeScale.IsDiscrete.finite_Ico`, `TimeScale.IsContinuous`.
* **Time-scale induction**: `TimeScale.induction_Icc`.
* **Periodicity**: `TimeScale.IsPeriodic`, `TimeScale.IsPeriodic.add_nat_mul_mem`,
  `TimeScale.IsPeriodic.not_bddAbove`, `TimeScale.IsPeriodic.kappaTop_eq_carrier`,
  `TimeScale.IsPeriodic.nontrivial`, `TimeScale.IsPeriodic.sigma_add_period`,
  `TimeScale.IsPeriodic.sub_period_mem_of_le`, `TimeScale.IsPeriodic.add_period_mem_iff_of_le`.
* **Canonical instances and hybrid periodic intervals**: `TimeScale.isContinuous_real`,
  `TimeScale.isPeriodic_real`, `TimeScale.not_isDiscrete_real`, `TimeScale.scaledInt`,
  `TimeScale.isDiscrete_int`, `TimeScale.isPeriodic_int`, `TimeScale.Ico_int_zero_nat`,
  `TimeScale.ncard_Ico_int_zero_nat`, `TimeScale.natCard_Ico_int_zero_nat`,
  `TimeScale.ofIsCompact`, `TimeScale.periodicIntervals`,
  `TimeScale.isPeriodic_periodicIntervals`, `TimeScale.not_isDiscrete_periodicIntervals`,
  `TimeScale.not_isContinuous_periodicIntervals`.
-/

public section

open Filter Set Topology

namespace TimeScale

/-! ### 1. Bridge Helpers for Caps, Intervals, and Jump Operators -/

section Bridges
/-- When a time scale `𝕋` is unbounded above, its upper Hilger cap coincides with `𝕋`. -/
theorem kappaTop_eq_carrier_of_not_bddAbove {𝕋 : TimeScale} (h : ¬ BddAbove (𝕋 : Set ℝ)) :
    𝕋.kappaTop = 𝕋 := by
  ext t; simp only [mem_kappaTop_iff, SetLike.mem_coe, and_iff_left_iff_imp]; intro _; left
  by_contra hne; exact h ⟨t, fun s hs ↦ not_lt.mp fun hts ↦ hne ⟨s, hs, hts⟩⟩

/-- Inclusion of `𝕋.Ico a b` into `𝕋.Icc a b`. -/
theorem Ico_subset_Icc (𝕋 : TimeScale) (a b : ℝ) : 𝕋.Ico a b ⊆ 𝕋.Icc a b :=
  Set.inter_subset_inter_left _ Set.Ico_subset_Icc_self

/-- Monotonicity of closed time-scale intervals `𝕋.Icc`. -/
theorem Icc_subset_Icc_of_le (𝕋 : TimeScale) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    𝕋.Icc a₁ b₁ ⊆ 𝕋.Icc a₂ b₂ := Set.inter_subset_inter_left _ (Set.Icc_subset_Icc ha hb)

/-- Monotonicity of half-open time-scale intervals `𝕋.Ico`. -/
theorem Ico_subset_Ico_of_le (𝕋 : TimeScale) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    𝕋.Ico a₁ b₁ ⊆ 𝕋.Ico a₂ b₂ := Set.inter_subset_inter_left _ (Set.Ico_subset_Ico ha hb)

/-- Every non-maximal point `t ∈ 𝕋` is either right-dense or right-scattered. -/
theorem isRightDense_or_isRightScattered {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋)
    (hgt : ∃ s ∈ 𝕋, t < s) : 𝕋.IsRightDense t ∨ 𝕋.IsRightScattered t := by
  rcases eq_or_lt_of_le (𝕋.le_sigma t) with h | h
  · exact Or.inl ⟨ht, hgt, h.symm⟩
  · exact Or.inr ⟨ht, h⟩

/-- Every non-minimal point `t ∈ 𝕋` is either left-dense or left-scattered. -/
theorem isLeftDense_or_isLeftScattered {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋)
    (hlt : ∃ s ∈ 𝕋, s < t) : 𝕋.IsLeftDense t ∨ 𝕋.IsLeftScattered t := by
  rcases eq_or_lt_of_le (𝕋.rho_le t) with h | h
  · exact Or.inl ⟨ht, hlt, h⟩
  · exact Or.inr ⟨ht, h⟩

/-- If `t ∈ 𝕋` and `𝕋.rho t < t`, then `𝕋.sigma (𝕋.rho t) = t`. -/
theorem sigma_rho_of_lt {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) (hlt : 𝕋.rho t < t) :
    𝕋.sigma (𝕋.rho t) = t := IsLeftScattered.sigma_rho ⟨ht, hlt⟩

/-- If `s ∈ 𝕋` and `s < t`, then `s ≤ 𝕋.rho t`. -/
theorem le_rho_of_lt {𝕋 : TimeScale} {t s : ℝ} (hs : s ∈ 𝕋) (hst : s < t) : s ≤ 𝕋.rho t :=
  le_rho_of_mem_of_lt hs hst

/-- If `s ∈ 𝕋` and `t < s`, then `𝕋.sigma t ≤ s`. -/
theorem sigma_le_of_lt {𝕋 : TimeScale} {t s : ℝ} (hs : s ∈ 𝕋) (hts : t < s) : 𝕋.sigma t ≤ s :=
  sigma_le_of_mem_of_lt hs hts
end Bridges

/-! ### 2. Point and Time-Scale Classifications -/

section Classification
/-- A point `t ∈ 𝕋` is *isolated* (in the jump-operator sense) if `𝕋.rho t < t < 𝕋.sigma t`. -/
@[expose] def IsIsolated (𝕋 : TimeScale) (t : ℝ) : Prop := t ∈ 𝕋 ∧ 𝕋.rho t < t ∧ t < 𝕋.sigma t

/-- Definitional expansion of `TimeScale.IsIsolated`. -/
theorem isIsolated_def (𝕋 : TimeScale) (t : ℝ) :
    𝕋.IsIsolated t = (t ∈ 𝕋 ∧ 𝕋.rho t < t ∧ t < 𝕋.sigma t) := rfl

/-- Characterization of `TimeScale.IsIsolated`. -/
@[simp, grind =] theorem isIsolated_iff {𝕋 : TimeScale} {t : ℝ} :
    𝕋.IsIsolated t ↔ t ∈ 𝕋 ∧ 𝕋.rho t < t ∧ t < 𝕋.sigma t := Iff.rfl

/-- A point `t ∈ 𝕋` is *two-sided dense* if `𝕋.rho t = t` and `𝕋.sigma t = t`. -/
@[expose] def IsDensePt (𝕋 : TimeScale) (t : ℝ) : Prop := t ∈ 𝕋 ∧ 𝕋.rho t = t ∧ 𝕋.sigma t = t

/-- Definitional expansion of `TimeScale.IsDensePt`. -/
theorem isDensePt_def (𝕋 : TimeScale) (t : ℝ) :
    𝕋.IsDensePt t = (t ∈ 𝕋 ∧ 𝕋.rho t = t ∧ 𝕋.sigma t = t) := rfl

/-- Characterization of `TimeScale.IsDensePt`. -/
@[simp, grind =] theorem isDensePt_iff {𝕋 : TimeScale} {t : ℝ} :
    𝕋.IsDensePt t ↔ t ∈ 𝕋 ∧ 𝕋.rho t = t ∧ 𝕋.sigma t = t := Iff.rfl

/-- A time scale `𝕋` is *discrete* if its subspace topology is discrete (`DiscreteTopology 𝕋`). -/
@[expose] def IsDiscrete (𝕋 : TimeScale) : Prop := DiscreteTopology 𝕋

/-- Definitional expansion of `TimeScale.IsDiscrete`. -/
theorem isDiscrete_def (𝕋 : TimeScale) : 𝕋.IsDiscrete = DiscreteTopology 𝕋 := rfl

/-- Characterization of `TimeScale.IsDiscrete`. -/
@[simp, grind =] theorem isDiscrete_iff {𝕋 : TimeScale} : 𝕋.IsDiscrete ↔ DiscreteTopology 𝕋 :=
  Iff.rfl

/-- A time scale `𝕋` is discrete if and only if every bounded closed interval `𝕋.Icc a b` is
finite. -/
theorem isDiscrete_iff_forall_Icc_finite {𝕋 : TimeScale} :
    𝕋.IsDiscrete ↔ ∀ a b : ℝ, (𝕋.Icc a b).Finite := by
  have hcoe : DiscreteTopology 𝕋 ↔ _root_.IsDiscrete (𝕋 : Set ℝ) :=
    isDiscrete_iff_discreteTopology.symm
  rw [isDiscrete_iff, hcoe, ← 𝕋.isClosed.tendsto_coe_cofinite_iff, tendsto_cofinite_cocompact_iff]
  constructor
  · intro h a b
    have hfin := h (Set.Icc a b) CompactIccSpace.isCompact_Icc
    have himg : Subtype.val '' (Subtype.val ⁻¹' Set.Icc a b : Set ↥(𝕋 : Set ℝ)) = 𝕋.Icc a b := by
      ext x; simp [Icc_def, and_assoc]
    rw [← himg]; exact hfin.image Subtype.val
  · intro h K hK
    by_cases hKne : K.Nonempty
    · rcases hK.bddBelow with ⟨a, ha⟩; rcases hK.bddAbove with ⟨b, hb⟩
      have hpre : (Subtype.val ⁻¹' K : Set ↥(𝕋 : Set ℝ)) ⊆ Subtype.val ⁻¹' (𝕋.Icc a b) :=
        fun x hx ↦ mem_Icc.mpr ⟨ha hx, hb hx, x.2⟩
      exact ((h a b).preimage Subtype.val_injective.injOn).subset hpre
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, preimage_empty]; exact finite_empty

/-- For a discrete time scale `𝕋`, every closed interval `𝕋.Icc a b` is finite. -/
theorem IsDiscrete.finite_Icc {𝕋 : TimeScale} (h : 𝕋.IsDiscrete) (a b : ℝ) :
    (𝕋.Icc a b).Finite := isDiscrete_iff_forall_Icc_finite.mp h a b

/-- For a discrete time scale `𝕋`, every half-open interval `𝕋.Ico a b` is finite. -/
theorem IsDiscrete.finite_Ico {𝕋 : TimeScale} (h : 𝕋.IsDiscrete) (a b : ℝ) :
    (𝕋.Ico a b).Finite := (h.finite_Icc a b).subset (𝕋.Ico_subset_Icc a b)

/-- When `𝕋` is unbounded both below and above, `𝕋` is discrete if and only if every point of `𝕋`
is isolated (`𝕋.IsIsolated t`). -/
theorem isDiscrete_iff_forall_isIsolated {𝕋 : TimeScale}
    (hbel : ¬ BddBelow (𝕋 : Set ℝ)) (habv : ¬ BddAbove (𝕋 : Set ℝ)) :
    𝕋.IsDiscrete ↔ ∀ t ∈ 𝕋, 𝕋.IsIsolated t := by
  have hcoe : DiscreteTopology 𝕋 ↔ DiscreteTopology ↥(𝕋 : Set ℝ) := Iff.rfl
  rw [isDiscrete_iff, hcoe, discreteTopology_subtype_iff']
  constructor
  · intro h t ht
    rcases h t ht with ⟨U, hUopen, hUeq⟩
    have htU : t ∈ U := (hUeq ▸ mem_singleton t : t ∈ U ∩ (𝕋 : Set ℝ)).1
    rcases Metric.isOpen_iff.mp hUopen t htU with ⟨ε, hε, hball⟩
    have hlt_ne : ∃ s ∈ 𝕋, s < t := by
      by_contra hne; exact hbel ⟨t, fun s hs ↦ not_lt.mp fun hst ↦ hne ⟨s, hs, hst⟩⟩
    have hgt_ne : ∃ s ∈ 𝕋, t < s := by
      by_contra hne; exact habv ⟨t, fun s hs ↦ not_lt.mp fun hts ↦ hne ⟨s, hs, hts⟩⟩
    refine ⟨ht, ?_, ?_⟩
    · have hle : 𝕋.rho t ≤ t - ε := by
        rw [rho_eq_sSup_of_exists hlt_ne]
        refine csSup_le hlt_ne fun s hs ↦ ?_; by_contra hgt
        have hsT : s ∈ U ∩ (𝕋 : Set ℝ) :=
          ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith),
            hs.1⟩
        rw [hUeq, mem_singleton_iff] at hsT; exact ne_of_lt hs.2 hsT
      linarith
    · have hge : t + ε ≤ 𝕋.sigma t := by
        rw [sigma_eq_sInf_of_exists hgt_ne]
        refine le_csInf hgt_ne fun s hs ↦ ?_; by_contra hlt
        have hsT : s ∈ U ∩ (𝕋 : Set ℝ) :=
          ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.2)]; linarith),
            hs.1⟩
        rw [hUeq, mem_singleton_iff] at hsT; exact ne_of_gt hs.2 hsT
      linarith
  · intro h t ht
    rcases h t ht with ⟨_, hrho, hsig⟩
    refine ⟨Set.Ioo (𝕋.rho t) (𝕋.sigma t), isOpen_Ioo, ?_⟩
    ext s; simp only [mem_inter_iff, Set.mem_Ioo, SetLike.mem_coe, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hrs, hss⟩, hsT⟩
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · exact absurd hsT (𝕋.notMem_of_rho_lt_lt hrs hlt)
      · rfl
      · exact absurd hsT (𝕋.notMem_of_lt_lt_sigma hgt hss)
    · rintro rfl; exact ⟨⟨hrho, hsig⟩, ht⟩

/-- A time scale `𝕋` is *continuous* if every point `t ∈ 𝕋` is two-sided dense (`𝕋.IsDensePt t`).
-/
@[expose] def IsContinuous (𝕋 : TimeScale) : Prop := ∀ t ∈ 𝕋, 𝕋.IsDensePt t

/-- Definitional expansion of `TimeScale.IsContinuous`. -/
theorem isContinuous_def (𝕋 : TimeScale) : 𝕋.IsContinuous = ∀ t ∈ 𝕋, 𝕋.IsDensePt t := rfl

/-- Characterization of `TimeScale.IsContinuous`. -/
@[simp, grind =] theorem isContinuous_iff {𝕋 : TimeScale} :
    𝕋.IsContinuous ↔ ∀ t ∈ 𝕋, 𝕋.IsDensePt t := Iff.rfl
end Classification

/-! ### 3. Time-Scale Induction Principle -/

section Induction
/-- Time-scale induction on `𝕋.Icc a b` (`a, b ∈ 𝕋`, `a ≤ b`): if a property `P : ℝ → Prop` holds
at `a`, propagates from right-scattered points `t` to `𝕋.sigma t`, propagates locally to the right
of right-dense points, and passes to left-dense limits from below, then `P` holds on all of
`𝕋.Icc a b`. -/
theorem induction_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b)
    {P : ℝ → Prop}
    (h0 : P a)
    (hrs : ∀ t ∈ 𝕋.Ico a b, 𝕋.IsRightScattered t → P t → P (𝕋.sigma t))
    (hrd : ∀ t ∈ 𝕋.Ico a b, 𝕋.IsRightDense t → P t →
      ∃ δ > 0, ∀ τ ∈ 𝕋.Icc a b, t < τ → τ < t + δ → P τ)
    (hld : ∀ t ∈ 𝕋.Ioc a b, 𝕋.IsLeftDense t → (∀ τ ∈ 𝕋.Ico a t, P τ) → P t) :
    ∀ t ∈ 𝕋.Icc a b, P t := by
  let U : Set ℝ := {t ∈ 𝕋.Icc a b | ∀ τ ∈ 𝕋.Icc a t, P τ}
  have haU : a ∈ U := ⟨mem_Icc.mpr ⟨le_rfl, hab, ha⟩, fun τ hτ ↦ by
    have hτ' := mem_Icc.mp hτ; exact le_antisymm hτ'.2.1 hτ'.1 ▸ h0⟩
  have hUne : U.Nonempty := ⟨a, haU⟩
  have hUbdd : BddAbove U := ⟨b, fun _ hu ↦ (mem_Icc.mp hu.1).2.1⟩
  have hs_ge_a : a ≤ sSup U := le_csSup hUbdd haU
  have hs_le_b : sSup U ≤ b := csSup_le hUne fun _ hu ↦ (mem_Icc.mp hu.1).2.1
  have hs_mem_Icc : sSup U ∈ 𝕋.Icc a b := (𝕋.isClosed_Icc a b).closure_subset
    (closure_mono (s := U) (t := 𝕋.Icc a b) (fun _ hu ↦ hu.1) (csSup_mem_closure hUne hUbdd))
  have hs_mem_T : sSup U ∈ 𝕋 := (mem_Icc.mp hs_mem_Icc).2.2
  have hbefore : ∀ τ ∈ 𝕋.Ico a (sSup U), P τ := fun τ hτ ↦ by
    have hτ' := mem_Ico.mp hτ
    rcases (lt_csSup_iff hUbdd hUne).mp hτ'.2.1 with ⟨w, hwU, hτw⟩
    exact hwU.2 τ (mem_Icc.mpr ⟨hτ'.1, le_of_lt hτw, hτ'.2.2⟩)
  have hPs : P (sSup U) := by
    rcases eq_or_lt_of_le hs_ge_a with h_eq | ha_lt_s
    · exact h_eq ▸ h0
    · rcases isLeftDense_or_isLeftScattered hs_mem_T ⟨a, ha, ha_lt_s⟩ with hld_s | hls_s
      · exact hld (sSup U) (mem_Ioc.mpr ⟨ha_lt_s, hs_le_b, hs_mem_T⟩) hld_s hbefore
      · have hrho_mem : 𝕋.rho (sSup U) ∈ 𝕋 := rho_mem hs_mem_T
        have hrho_ge_a : a ≤ 𝕋.rho (sSup U) := le_rho_of_lt ha ha_lt_s
        have hsig_rho : 𝕋.sigma (𝕋.rho (sSup U)) = sSup U := sigma_rho_of_lt hs_mem_T hls_s.2
        simpa [hsig_rho] using hrs (𝕋.rho (sSup U))
          (mem_Ico.mpr ⟨hrho_ge_a, lt_of_lt_of_le hls_s.2 hs_le_b, hrho_mem⟩)
          ⟨hrho_mem, hsig_rho.symm ▸ hls_s.2⟩
          (hbefore _ (mem_Ico.mpr ⟨hrho_ge_a, hls_s.2, hrho_mem⟩))
  have hsU : sSup U ∈ U := ⟨hs_mem_Icc, fun τ hτ ↦ by
    have hτ' := mem_Icc.mp hτ
    rcases eq_or_lt_of_le hτ'.2.1 with rfl | hlt
    · exact hPs
    · exact hbefore τ (mem_Ico.mpr ⟨hτ'.1, hlt, hτ'.2.2⟩)⟩
  rcases eq_or_lt_of_le hs_le_b with hsb | hs_lt_b
  · exact (hsb ▸ hsU).2
  · exfalso
    have hs_Ico_b : sSup U ∈ 𝕋.Ico a b := mem_Ico.mpr ⟨hs_ge_a, hs_lt_b, hs_mem_T⟩
    rcases isRightDense_or_isRightScattered hs_mem_T ⟨b, hb, hs_lt_b⟩ with hrd_s | hrs_s
    · rcases hrd (sSup U) hs_Ico_b hrd_s hPs with ⟨δ, hδ, hloc⟩
      obtain ⟨w, hwT, hsw, hw_lt⟩ := (isRightDense_iff_forall_exists.mp hrd_s).2
        (min (b - sSup U) δ) (lt_min (sub_pos.mpr hs_lt_b) hδ)
      have hw_le_b : w ≤ b := by linarith [min_le_left (b - sSup U) δ]
      have hw_lt_delta : w < sSup U + δ := by linarith [min_le_right (b - sSup U) δ]
      have hwU : w ∈ U := ⟨mem_Icc.mpr ⟨le_trans hs_ge_a hsw.le, hw_le_b, hwT⟩, fun τ hτ ↦ by
        have hτ' := mem_Icc.mp hτ
        rcases le_or_gt τ (sSup U) with hle | hgt
        · exact hsU.2 τ (mem_Icc.mpr ⟨hτ'.1, hle, hτ'.2.2⟩)
        · exact hloc τ (mem_Icc.mpr ⟨hτ'.1, hτ'.2.1.trans hw_le_b, hτ'.2.2⟩) hgt
            (hτ'.2.1.trans_lt hw_lt_delta)⟩
      exact not_le_of_gt hsw (le_csSup hUbdd hwU)
    · have hsigU : 𝕋.sigma (sSup U) ∈ U :=
        ⟨mem_Icc.mpr ⟨hs_ge_a.trans hrs_s.2.le, sigma_le_of_lt hb hs_lt_b, sigma_mem hs_mem_T⟩,
          fun τ hτ ↦ by
            have hτ' := mem_Icc.mp hτ
            rcases eq_or_lt_of_le hτ'.2.1 with rfl | hτ_lt_sig
            · exact hrs (sSup U) hs_Ico_b hrs_s hPs
            · rcases le_or_gt τ (sSup U) with hle | hgt
              · exact hsU.2 τ (mem_Icc.mpr ⟨hτ'.1, hle, hτ'.2.2⟩)
              · exact absurd hτ'.2.2 (𝕋.notMem_of_lt_lt_sigma hgt hτ_lt_sig)⟩
      exact not_le_of_gt hrs_s.2 (le_csSup hUbdd hsigU)
end Induction

/-! ### 4. Periodic Time Scales -/

section Periodic
/-- A time scale `𝕋` is *periodic* with period `P > 0` if `t + P ∈ 𝕋` and `𝕋.mu (t + P) = 𝕋.mu t`
for every `t ∈ 𝕋`. -/
@[expose] def IsPeriodic (𝕋 : TimeScale) (P : ℝ) : Prop :=
  0 < P ∧ (∀ t ∈ 𝕋, t + P ∈ 𝕋) ∧ (∀ t ∈ 𝕋, 𝕋.mu (t + P) = 𝕋.mu t)

/-- Definitional expansion of `TimeScale.IsPeriodic`. -/
theorem isPeriodic_def (𝕋 : TimeScale) (P : ℝ) :
    𝕋.IsPeriodic P = (0 < P ∧ (∀ t ∈ 𝕋, t + P ∈ 𝕋) ∧ (∀ t ∈ 𝕋, 𝕋.mu (t + P) = 𝕋.mu t)) := rfl

/-- Characterization of `TimeScale.IsPeriodic`. -/
@[simp, grind =] theorem isPeriodic_iff {𝕋 : TimeScale} {P : ℝ} :
    𝕋.IsPeriodic P ↔ 0 < P ∧ (∀ t ∈ 𝕋, t + P ∈ 𝕋) ∧ (∀ t ∈ 𝕋, 𝕋.mu (t + P) = 𝕋.mu t) := Iff.rfl

namespace IsPeriodic
/-- Positivity of the period `P`. -/
theorem pos {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P) : 0 < P := hP.1

/-- Forward translation invariance `t + P ∈ 𝕋` for `t ∈ 𝕋`. -/
theorem add_mem {𝕋 : TimeScale} {P t : ℝ} (hP : 𝕋.IsPeriodic P) (ht : t ∈ 𝕋) : t + P ∈ 𝕋 :=
  hP.2.1 t ht

/-- Periodicity of the graininess `𝕋.mu` on `𝕋`. -/
theorem mu_add_period {𝕋 : TimeScale} {P t : ℝ} (hP : 𝕋.IsPeriodic P) (ht : t ∈ 𝕋) :
    𝕋.mu (t + P) = 𝕋.mu t := hP.2.2 t ht

/-- Iterated forward translation invariance `t + k * P ∈ 𝕋` for `t ∈ 𝕋` and `k : ℕ`. -/
theorem add_nat_mul_mem {𝕋 : TimeScale} {P t : ℝ} (hP : 𝕋.IsPeriodic P) (ht : t ∈ 𝕋) (k : ℕ) :
    t + (k : ℝ) * P ∈ 𝕋 := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    have hrew : t + ((k + 1 : ℕ) : ℝ) * P = (t + (k : ℝ) * P) + P := by push_cast; ring
    exact hrew ▸ hP.add_mem ih

/-- Every periodic time scale is unbounded above. -/
theorem not_bddAbove {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P) : ¬ BddAbove (𝕋 : Set ℝ) := by
  rintro ⟨M, hM⟩; rcases 𝕋.nonempty with ⟨t₀, ht₀⟩
  rcases exists_nat_gt ((M - t₀) / P) with ⟨k, hk⟩
  have hle : t₀ + (k : ℝ) * P ≤ M := hM (hP.add_nat_mul_mem ht₀ k)
  have hgt : M - t₀ < (k : ℝ) * P := (div_lt_iff₀ hP.pos).mp hk
  linarith

/-- For every periodic time scale `𝕋`, `𝕋.kappaTop = 𝕋`. -/
theorem kappaTop_eq_carrier {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P) : 𝕋.kappaTop = 𝕋 :=
  kappaTop_eq_carrier_of_not_bddAbove hP.not_bddAbove

/-- Every periodic time scale is nontrivial (contains at least two distinct points). -/
theorem nontrivial {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P) : (𝕋 : Set ℝ).Nontrivial := by
  rcases 𝕋.nonempty with ⟨t₀, ht₀⟩; exact ⟨t₀, ht₀, t₀ + P, hP.add_mem ht₀, by linarith [hP.pos]⟩

/-- Equivariance of the forward jump operator: `𝕋.sigma (t + P) = 𝕋.sigma t + P` for `t ∈ 𝕋`. -/
theorem sigma_add_period {𝕋 : TimeScale} {P t : ℝ} (hP : 𝕋.IsPeriodic P) (ht : t ∈ 𝕋) :
    𝕋.sigma (t + P) = 𝕋.sigma t + P := by
  have h := hP.mu_add_period ht; rw [mu_def, mu_def] at h; linarith

/-- Ray surjectivity of period translation: if `t₀ ∈ 𝕋`, `u ∈ 𝕋`, and `t₀ + P ≤ u`, then
`u - P ∈ 𝕋`. -/
theorem sub_period_mem_of_le {𝕋 : TimeScale} {P t₀ u : ℝ} (hP : 𝕋.IsPeriodic P)
    (ht₀ : t₀ ∈ 𝕋) (hu : u ∈ 𝕋) (hle : t₀ + P ≤ u) : u - P ∈ 𝕋 := by
  let A : Set ℝ := 𝕋.Icc t₀ (u - P)
  have hAne : A.Nonempty := ⟨t₀, mem_Icc.mpr ⟨le_rfl, by linarith, ht₀⟩⟩
  have hAbdd : BddAbove A := (𝕋.isCompact_Icc t₀ (u - P)).bddAbove
  let s := sSup A
  have hsA' := mem_Icc.mp ((𝕋.isClosed_Icc t₀ (u - P)).csSup_mem hAne hAbdd)
  have hsT : s ∈ 𝕋 := hsA'.2.2
  rcases eq_or_lt_of_le hsA'.2.1 with hseq | hslt
  · exact hseq ▸ hsT
  · exfalso
    have hgt_s : ∃ w ∈ 𝕋, s < w := ⟨s + P, hP.add_mem hsT, by linarith [hP.pos]⟩
    rcases isRightDense_or_isRightScattered hsT hgt_s with hrd | hrs
    · obtain ⟨w, hwT, hsw, hwlt⟩ :=
        (isRightDense_iff_forall_exists.mp hrd).2 ((u - P) - s) (sub_pos.mpr hslt)
      exact not_le_of_gt hsw
        (le_csSup hAbdd (mem_Icc.mpr ⟨hsA'.1.trans hsw.le, by linarith, hwT⟩))
    · have hsig_sp_le_u : 𝕋.sigma (s + P) ≤ u := sigma_le_of_lt hu (by linarith)
      rw [hP.sigma_add_period hsT] at hsig_sp_le_u
      exact not_le_of_gt hrs.2
        (le_csSup hAbdd (mem_Icc.mpr ⟨hsA'.1.trans hrs.2.le, by linarith, sigma_mem hsT⟩))

/-- On any ray `[t₀, ∞)` starting at `t₀ ∈ 𝕋`, membership in `𝕋` after adding `P` is an exact
equivalence: `x + P ∈ 𝕋 ↔ x ∈ 𝕋`. -/
theorem add_period_mem_iff_of_le {𝕋 : TimeScale} {P t₀ x : ℝ} (hP : 𝕋.IsPeriodic P)
    (ht₀ : t₀ ∈ 𝕋) (hx : t₀ ≤ x) : x + P ∈ 𝕋 ↔ x ∈ 𝕋 :=
  ⟨fun hxp ↦ by simpa using hP.sub_period_mem_of_le ht₀ hxp (by linarith),
    fun hxT ↦ hP.add_mem hxT⟩
end IsPeriodic
end Periodic

/-! ### 5. Canonical Instances and Hybrid Periodic Intervals -/

section CanonicalInstances
/-- `TimeScale.real` is a continuous time scale. -/
theorem isContinuous_real : TimeScale.real.IsContinuous :=
  fun t _ ↦ ⟨mem_real t, real_rho t, real_sigma t⟩

/-- `TimeScale.real` is periodic with every positive period `P > 0`. -/
theorem isPeriodic_real {P : ℝ} (hP : 0 < P) : TimeScale.real.IsPeriodic P :=
  ⟨hP, fun _ _ ↦ trivial, fun _ _ ↦ by simp⟩

/-- `TimeScale.real` is not discrete. -/
theorem not_isDiscrete_real : ¬ TimeScale.real.IsDiscrete := by
  rw [isDiscrete_iff_forall_Icc_finite]; intro h
  exact Set.Infinite.not_finite (Set.Icc_infinite zero_lt_one) (by simpa [Icc_def] using h 0 1)

private lemma isClosed_range_mul_pos {h : ℝ} (hh : 0 < h) :
    IsClosed (Set.range fun k : ℤ ↦ (k : ℝ) * h) := by
  have hlcf : LocallyFinite (fun k : ℤ ↦ ({(k : ℝ) * h} : Set ℝ)) := fun x ↦ by
    refine ⟨Set.Ioo (x - h) (x + h), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    have hsub : {k : ℤ | (({(k : ℝ) * h} : Set ℝ) ∩ Set.Ioo (x - h) (x + h)).Nonempty} ⊆
        Set.Icc ⌊(x - h) / h⌋ ⌈(x + h) / h⌉ := by
      rintro k ⟨y, ⟨hy1, hy2⟩⟩; rw [mem_singleton_iff] at hy1; subst hy1
      exact ⟨Int.floor_le_iff.mpr (by linarith [(div_lt_iff₀ hh).mpr hy2.1]),
        Int.le_ceil_iff.mpr (by linarith [(lt_div_iff₀ hh).mpr hy2.2])⟩
    exact (Set.finite_Icc _ _).subset hsub
  have heq : (Set.range fun k : ℤ ↦ (k : ℝ) * h) = ⋃ k : ℤ, ({(k : ℝ) * h} : Set ℝ) := by
    ext x; simp
  exact heq ▸ hlcf.isClosed_iUnion fun _ ↦ isClosed_singleton

/-- The uniform grid time scale `hℤ = {(k : ℝ) * h | k : ℤ}` with step size `h > 0`. -/
def scaledInt (h : ℝ) (hh : 0 < h) : TimeScale where
  carrier := Set.range fun k : ℤ ↦ (k : ℝ) * h
  nonempty' := ⟨0, 0, by simp⟩
  isClosed' := isClosed_range_mul_pos hh

/-- Coercion of `scaledInt h hh` to `Set ℝ`. -/
@[simp, grind =] theorem coe_scaledInt (h : ℝ) (hh : 0 < h) :
    (scaledInt h hh : Set ℝ) = Set.range (fun k : ℤ ↦ (k : ℝ) * h) := by rfl

/-- Membership in `scaledInt h hh`. -/
@[simp, grind =] theorem mem_scaledInt {h : ℝ} {hh : 0 < h} {t : ℝ} :
    t ∈ scaledInt h hh ↔ ∃ k : ℤ, (k : ℝ) * h = t := by rfl

/-- Grid points `(k : ℝ) * h` belong to `scaledInt h hh`. -/
theorem mul_mem_scaledInt (h : ℝ) (hh : 0 < h) (k : ℤ) : (k : ℝ) * h ∈ scaledInt h hh :=
  mem_scaledInt.mpr ⟨k, rfl⟩

/-- Forward jump on `scaledInt h hh`: `σ(k * h) = (k + 1) * h`. -/
@[simp, grind =] theorem sigma_scaledInt (h : ℝ) (hh : 0 < h) (k : ℤ) :
    (scaledInt h hh).sigma ((k : ℝ) * h) = ((k + 1 : ℤ) : ℝ) * h := by
  have hk1_mem : ((k + 1 : ℤ) : ℝ) * h ∈ scaledInt h hh := mul_mem_scaledInt h hh (k + 1)
  have hk1_gt : (k : ℝ) * h < ((k + 1 : ℤ) : ℝ) * h := by push_cast; linarith
  refine le_antisymm (sigma_le_of_lt hk1_mem hk1_gt) ?_
  have hne : ∃ s ∈ scaledInt h hh, (k : ℝ) * h < s := ⟨((k + 1 : ℤ) : ℝ) * h, hk1_mem, hk1_gt⟩
  rw [sigma_eq_sInf_of_exists hne]; refine le_csInf hne ?_; rintro s ⟨hs, hlt⟩
  rcases mem_scaledInt.mp hs with ⟨j, rfl⟩
  have hkj : k + 1 ≤ j :=
    Int.add_one_le_iff.mpr (Int.cast_lt.mp ((mul_lt_mul_iff_left₀ hh).mp hlt))
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr hkj) hh.le

/-- Backward jump on `scaledInt h hh`: `ρ(k * h) = (k - 1) * h`. -/
@[simp, grind =] theorem rho_scaledInt (h : ℝ) (hh : 0 < h) (k : ℤ) :
    (scaledInt h hh).rho ((k : ℝ) * h) = ((k - 1 : ℤ) : ℝ) * h := by
  have hk1_mem : ((k - 1 : ℤ) : ℝ) * h ∈ scaledInt h hh := mul_mem_scaledInt h hh (k - 1)
  have hk1_lt : ((k - 1 : ℤ) : ℝ) * h < (k : ℝ) * h := by push_cast; linarith
  refine le_antisymm ?_ (le_rho_of_lt hk1_mem hk1_lt)
  have hne : ∃ s ∈ scaledInt h hh, s < (k : ℝ) * h := ⟨((k - 1 : ℤ) : ℝ) * h, hk1_mem, hk1_lt⟩
  rw [rho_eq_sSup_of_exists hne]; refine csSup_le hne ?_; rintro s ⟨hs, hlt⟩
  rcases mem_scaledInt.mp hs with ⟨j, rfl⟩
  have hjk : j ≤ k - 1 :=
    Int.le_sub_one_iff.mpr (Int.cast_lt.mp ((mul_lt_mul_iff_left₀ hh).mp hlt))
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr hjk) hh.le

/-- Constant graininess `μ(k * h) = h` on `scaledInt h hh`. -/
theorem mu_scaledInt (h : ℝ) (hh : 0 < h) (k : ℤ) : (scaledInt h hh).mu ((k : ℝ) * h) = h := by
  rw [mu_def, sigma_scaledInt]; push_cast; ring

/-- `scaledInt h hh` is periodic with period `m * h` for every positive natural `m > 0`. -/
theorem isPeriodic_scaledInt {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) :
    (scaledInt h hh).IsPeriodic ((m : ℝ) * h) := by
  refine ⟨mul_pos (Nat.cast_pos.mpr hm) hh, ?_, ?_⟩
  · intro t ht; rcases mem_scaledInt.mp ht with ⟨k, rfl⟩
    exact mem_scaledInt.mpr ⟨k + m, by push_cast; ring⟩
  · intro t ht; rcases mem_scaledInt.mp ht with ⟨k, rfl⟩
    have hrew : (k : ℝ) * h + (m : ℝ) * h = ((k + (m : ℤ) : ℤ) : ℝ) * h := by push_cast; ring
    rw [hrew, mu_scaledInt h hh (k + (m : ℤ)), mu_scaledInt h hh k]

/-- `scaledInt h hh` is discrete. -/
theorem isDiscrete_scaledInt (h : ℝ) (hh : 0 < h) : (scaledInt h hh).IsDiscrete := by
  have hper : (scaledInt h hh).IsPeriodic h := by
    simpa using isPeriodic_scaledInt hh (m := 1) zero_lt_one
  have hbel : ¬ BddBelow (scaledInt h hh : Set ℝ) := by
    rintro ⟨m, hm⟩; rcases exists_nat_gt ((-m) / h) with ⟨k, hk⟩
    have hle : m ≤ ((-(k : ℤ) : ℤ) : ℝ) * h := hm (mul_mem_scaledInt h hh (-(k : ℤ)))
    have hgt : -m < (k : ℝ) * h := (div_lt_iff₀ hh).mp hk
    push_cast at hle; linarith
  rw [isDiscrete_iff_forall_isIsolated hbel hper.not_bddAbove]
  intro t ht; rcases mem_scaledInt.mp ht with ⟨k, rfl⟩
  exact ⟨mul_mem_scaledInt h hh k, by rw [rho_scaledInt]; push_cast; linarith,
    by rw [sigma_scaledInt]; push_cast; linarith⟩

private lemma int_eq_scaledInt_one : TimeScale.int = scaledInt 1 zero_lt_one := by
  ext t; simp [mem_int_iff, mem_scaledInt]

/-- `TimeScale.int` is discrete. -/
theorem isDiscrete_int : TimeScale.int.IsDiscrete :=
  int_eq_scaledInt_one ▸ isDiscrete_scaledInt 1 zero_lt_one

/-- `TimeScale.int` is periodic with period `(m : ℝ)` for every `0 < m`. -/
theorem isPeriodic_int {m : ℕ} (hm : 0 < m) : TimeScale.int.IsPeriodic (m : ℝ) :=
  int_eq_scaledInt_one ▸ by simpa using isPeriodic_scaledInt zero_lt_one hm

/-- Explicit `Finset` description of `TimeScale.int.Ico 0 n`: the image of `Finset.range n` in
`ℝ`. -/
theorem Ico_int_zero_nat (n : ℕ) :
    TimeScale.int.Ico 0 (n : ℝ) = ↑((Finset.range n).image (Nat.cast : ℕ → ℝ)) := by
  ext x; simp only [mem_Ico, mem_int_iff, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
  constructor
  · rintro ⟨h0, hxn, ⟨k, rfl⟩⟩
    have hk0 : 0 ≤ k := Int.cast_nonneg_iff.mp h0
    have hkn : k < (n : ℤ) := Int.cast_lt.mp hxn
    lift k to ℕ using hk0; exact ⟨k, Int.ofNat_lt.mp hkn, by simp⟩
  · rintro ⟨j, hjn, rfl⟩; exact ⟨Nat.cast_nonneg j, Nat.cast_lt.mpr hjn, ⟨j, by simp⟩⟩

/-- Cardinality (`Set.ncard`) of the half-open integer time-scale interval `TimeScale.int.Ico 0 n`
is `n`. -/
@[simp] theorem ncard_Ico_int_zero_nat (n : ℕ) : (TimeScale.int.Ico 0 (n : ℝ)).ncard = n := by
  rw [Ico_int_zero_nat, Set.ncard_coe_finset, Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_range]

/-- Type-level `Nat.card` of `TimeScale.int.Ico 0 n` is `n`. -/
theorem natCard_Ico_int_zero_nat (n : ℕ) : Nat.card (TimeScale.int.Ico 0 (n : ℝ)) = n := by
  rw [Ico_int_zero_nat, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

/-- Constructor of a time scale from any nonempty compact subset `D ⊆ ℝ`. -/
@[expose] def ofIsCompact (D : Set ℝ) (hD : IsCompact D) (hne : D.Nonempty) : TimeScale where
  carrier := D
  nonempty' := hne
  isClosed' := hD.isClosed

/-- Coercion of `ofIsCompact D hD hne` to `Set ℝ` is `D`. -/
@[simp, grind =] theorem coe_ofIsCompact (D : Set ℝ) (hD : IsCompact D) (hne : D.Nonempty) :
    (ofIsCompact D hD hne : Set ℝ) = D := rfl

/-- Membership in `ofIsCompact D hD hne`. -/
@[simp, grind =] theorem mem_ofIsCompact {D : Set ℝ} {hD : IsCompact D} {hne : D.Nonempty}
    {t : ℝ} : t ∈ ofIsCompact D hD hne ↔ t ∈ D := Iff.rfl

private lemma locallyFinite_periodicIntervals {L P : ℝ} (hL : 0 ≤ L) (hLP : L < P) :
    LocallyFinite (fun k : ℤ ↦ Set.Icc ((k : ℝ) * P) ((k : ℝ) * P + L)) := fun x ↦ by
  have hP : 0 < P := lt_of_le_of_lt hL hLP
  refine ⟨Set.Ioo (x - P) (x + P), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  have hsub : {k : ℤ | (Set.Icc ((k : ℝ) * P) ((k : ℝ) * P + L) ∩
      Set.Ioo (x - P) (x + P)).Nonempty} ⊆ Set.Icc ⌊(x - P - L) / P⌋ ⌈(x + P) / P⌉ := by
    rintro k ⟨y, ⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩⟩
    have h1 : x - P - L < (k : ℝ) * P := by linarith
    have h2 : (k : ℝ) * P < x + P := by linarith
    exact ⟨Int.floor_le_iff.mpr (by linarith [(div_lt_iff₀ hP).mpr h1]),
      Int.le_ceil_iff.mpr (by linarith [(lt_div_iff₀ hP).mpr h2])⟩
  exact (Set.finite_Icc _ _).subset hsub

/-- The hybrid periodic-intervals time scale `⋃ k : ℤ, [k * P, k * P + L]` for `0 ≤ L < P`. -/
def periodicIntervals (L P : ℝ) (hL : 0 ≤ L) (hLP : L < P) : TimeScale where
  carrier := ⋃ k : ℤ, Set.Icc ((k : ℝ) * P) ((k : ℝ) * P + L)
  nonempty' := ⟨0, mem_iUnion.mpr ⟨0, by simp [hL]⟩⟩
  isClosed' := (locallyFinite_periodicIntervals hL hLP).isClosed_iUnion fun _ ↦ _root_.isClosed_Icc

/-- Coercion of `periodicIntervals L P hL hLP` to `Set ℝ`. -/
@[simp, grind =] theorem coe_periodicIntervals (L P : ℝ) (hL : 0 ≤ L) (hLP : L < P) :
    (periodicIntervals L P hL hLP : Set ℝ) =
      ⋃ k : ℤ, Set.Icc ((k : ℝ) * P) ((k : ℝ) * P + L) := by rfl

/-- Membership in `periodicIntervals L P hL hLP`. -/
@[simp, grind =] theorem mem_periodicIntervals {L P : ℝ} {hL : 0 ≤ L} {hLP : L < P} {t : ℝ} :
    t ∈ periodicIntervals L P hL hLP ↔
      ∃ k : ℤ, (k : ℝ) * P ≤ t ∧ t ≤ (k : ℝ) * P + L := by
  rw [← SetLike.mem_coe, coe_periodicIntervals, mem_iUnion]; simp only [Set.mem_Icc]

/-- On the half-open subinterval `[k * P, k * P + L)`, `sigma` on `periodicIntervals` is the
identity. -/
theorem sigma_periodicIntervals_of_mem_Ico {L P : ℝ} (hL : 0 ≤ L) (hLP : L < P)
    (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ico ((k : ℝ) * P) ((k : ℝ) * P + L)) :
    (periodicIntervals L P hL hLP).sigma t = t := by
  rcases ht with ⟨ht1, ht2⟩
  refine le_antisymm ?_ ((periodicIntervals L P hL hLP).le_sigma t); by_contra hgt
  have hlt : t < (periodicIntervals L P hL hLP).sigma t := lt_of_not_ge hgt
  set m := (t + min ((periodicIntervals L P hL hLP).sigma t) ((k : ℝ) * P + L)) / 2
  have hm_gt : t < m := by dsimp [m]; linarith [lt_min hlt ht2]
  have hm_lt_sig : m < (periodicIntervals L P hL hLP).sigma t := by
    dsimp [m]; linarith [min_le_left ((periodicIntervals L P hL hLP).sigma t) ((k : ℝ) * P + L)]
  have hm_le_end : m ≤ (k : ℝ) * P + L := by
    dsimp [m]; linarith [min_le_right ((periodicIntervals L P hL hLP).sigma t) ((k : ℝ) * P + L)]
  exact (periodicIntervals L P hL hLP).notMem_of_lt_lt_sigma hm_gt hm_lt_sig
    (mem_periodicIntervals.mpr ⟨k, ht1.trans hm_gt.le, hm_le_end⟩)

/-- On `[k * P, k * P + L)`, the graininess `mu` on `periodicIntervals` vanishes. -/
theorem mu_periodicIntervals_of_mem_Ico {L P : ℝ} (hL : 0 ≤ L) (hLP : L < P)
    (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ico ((k : ℝ) * P) ((k : ℝ) * P + L)) :
    (periodicIntervals L P hL hLP).mu t = 0 := by
  rw [mu_def, sigma_periodicIntervals_of_mem_Ico hL hLP k ht, sub_self]

/-- Every `t ∈ [k * P, k * P + L)` is right-dense in `periodicIntervals L P hL hLP`. -/
theorem isRightDense_periodicIntervals_of_mem_Ico {L P : ℝ} (hL : 0 ≤ L) (hLP : L < P)
    (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ico ((k : ℝ) * P) ((k : ℝ) * P + L)) :
    (periodicIntervals L P hL hLP).IsRightDense t :=
  ⟨mem_periodicIntervals.mpr ⟨k, ht.1, ht.2.le⟩,
    ⟨(k : ℝ) * P + L, mem_periodicIntervals.mpr ⟨k, by linarith, le_rfl⟩, ht.2⟩,
    sigma_periodicIntervals_of_mem_Ico hL hLP k ht⟩

/-- At each right endpoint `k * P + L`, `sigma` jumps to `(k + 1) * P`. -/
@[simp, grind =] theorem sigma_periodicIntervals_right_endpoint {L P : ℝ} (hL : 0 ≤ L) (hLP : L < P)
    (k : ℤ) : (periodicIntervals L P hL hLP).sigma ((k : ℝ) * P + L) = ((k + 1 : ℤ) : ℝ) * P := by
  have hP : 0 < P := lt_of_le_of_lt hL hLP
  have hnext_mem : ((k + 1 : ℤ) : ℝ) * P ∈ periodicIntervals L P hL hLP :=
    mem_periodicIntervals.mpr ⟨k + 1, le_rfl, by linarith⟩
  have hnext_gt : (k : ℝ) * P + L < ((k + 1 : ℤ) : ℝ) * P := by push_cast; linarith
  refine le_antisymm (sigma_le_of_lt hnext_mem hnext_gt) ?_
  have hne : ∃ s ∈ periodicIntervals L P hL hLP, (k : ℝ) * P + L < s :=
    ⟨((k + 1 : ℤ) : ℝ) * P, hnext_mem, hnext_gt⟩
  rw [sigma_eq_sInf_of_exists hne]; refine le_csInf hne ?_; rintro s ⟨hs, hgt⟩
  rcases mem_periodicIntervals.mp hs with ⟨j, hj1, hj2⟩
  have hkj_int : k + 1 ≤ j :=
    Int.add_one_le_iff.mpr (Int.cast_lt.mp ((mul_lt_mul_iff_left₀ hP).mp (by linarith)))
  exact le_trans (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hkj_int) hP.le) hj1

/-- At each right endpoint `k * P + L`, the graininess `mu` equals `P - L`. -/
@[grind =] theorem mu_periodicIntervals_right_endpoint {L P : ℝ} (hL : 0 ≤ L) (hLP : L < P)
    (k : ℤ) : (periodicIntervals L P hL hLP).mu ((k : ℝ) * P + L) = P - L := by
  rw [mu_def, sigma_periodicIntervals_right_endpoint hL hLP k]; push_cast; ring

/-- Each right endpoint `k * P + L` is right-scattered in `periodicIntervals L P hL hLP`. -/
theorem isRightScattered_periodicIntervals_right_endpoint {L P : ℝ} (hL : 0 ≤ L) (hLP : L < P)
    (k : ℤ) : (periodicIntervals L P hL hLP).IsRightScattered ((k : ℝ) * P + L) := by
  refine ⟨mem_periodicIntervals.mpr ⟨k, by linarith, le_rfl⟩, ?_⟩
  rw [sigma_periodicIntervals_right_endpoint hL hLP k]; push_cast; linarith

/-- `periodicIntervals L P hL hLP` is periodic with period `P`. -/
theorem isPeriodic_periodicIntervals (L P : ℝ) (hL : 0 ≤ L) (hLP : L < P) :
    (periodicIntervals L P hL hLP).IsPeriodic P := by
  refine ⟨lt_of_le_of_lt hL hLP, ?_, ?_⟩
  · intro t ht; rcases mem_periodicIntervals.mp ht with ⟨k, hk1, hk2⟩
    exact mem_periodicIntervals.mpr ⟨k + 1, by push_cast; linarith, by push_cast; linarith⟩
  · intro t ht; rcases mem_periodicIntervals.mp ht with ⟨k, hk1, hk2⟩
    rcases eq_or_lt_of_le hk2 with rfl | hlt
    · have hrew : (k : ℝ) * P + L + P = ((k + 1 : ℤ) : ℝ) * P + L := by push_cast; ring
      rw [hrew, mu_periodicIntervals_right_endpoint, mu_periodicIntervals_right_endpoint]
    · have htp : t + P ∈ Set.Ico (((k + 1 : ℤ) : ℝ) * P) (((k + 1 : ℤ) : ℝ) * P + L) :=
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [mu_periodicIntervals_of_mem_Ico hL hLP (k + 1) htp,
        mu_periodicIntervals_of_mem_Ico hL hLP k ⟨hk1, hlt⟩]

/-- When `0 < L`, `periodicIntervals L P hL hLP` is not discrete. -/
theorem not_isDiscrete_periodicIntervals {L P : ℝ} (hL : 0 ≤ L) (hLP : L < P) (hLpos : 0 < L) :
    ¬ (periodicIntervals L P hL hLP).IsDiscrete := by
  rw [isDiscrete_iff_forall_Icc_finite]; intro h
  have hsub : Set.Icc 0 L ⊆ (periodicIntervals L P hL hLP).Icc 0 L := fun x hx ↦
    mem_Icc.mpr ⟨hx.1, hx.2, mem_periodicIntervals.mpr ⟨0, by simpa using hx.1,
      by simpa using hx.2⟩⟩
  exact Set.Infinite.not_finite (Set.Icc_infinite hLpos) ((h 0 L).subset hsub)

/-- `periodicIntervals L P hL hLP` is never continuous (since `L < P` creates right-scattered
endpoints). -/
theorem not_isContinuous_periodicIntervals (L P : ℝ) (hL : 0 ≤ L) (hLP : L < P) :
    ¬ (periodicIntervals L P hL hLP).IsContinuous := by
  intro h
  have hmem : L ∈ periodicIntervals L P hL hLP :=
    mem_periodicIntervals.mpr ⟨0, by simpa using hL, by simp⟩
  have hdense : (periodicIntervals L P hL hLP).sigma L = L := (h L hmem).2.2
  have hrs := isRightScattered_periodicIntervals_right_endpoint hL hLP 0
  simp only [Int.cast_zero, zero_mul, zero_add] at hrs
  exact ne_of_gt hrs.2 hdense
end CanonicalInstances

end TimeScale
