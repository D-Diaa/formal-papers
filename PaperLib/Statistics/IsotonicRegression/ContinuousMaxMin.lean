module

public import PaperLib.Statistics.IsotonicRegression.ContinuousL2
public import Mathlib.Data.EReal.Basic

/-!
# Continuous $L^2((0, 1))$ Isotonic Regression: Level-Set Averages, Max–Min Formulas, and Ordering

Level-set average inequalities, continuous `sSup`–`sInf` (max–min) representations, weak and strict
ordering properties, and sharpness counterexamples for the canonical left-continuous $L^2((0, 1))$
isotonic projection `ProbabilityTheory.isotoneProjIooFun` (R. E. Barlow, D. J. Bartholomew,
J. M. Bremner, and H. D. Brunk, *Statistical Inference under Order Restrictions*, Wiley, 1972;
H. D. Brunk, *Ann. Math. Statist.* 36, 1965, 611–619).

## Main declarations

- `ProbabilityTheory.intervalAvgIoo`, `ProbabilityTheory.IsLowerSetIoo`,
  `ProbabilityTheory.IsUpperSetIoo`: Lebesgue averages and lower/upper subsets of `(0, 1)`.
- `ProbabilityTheory.setIntegral_sub_isotoneProjIooFun_le_zero_of_isUpperSetIoo`,
  `ProbabilityTheory.setIntegral_sub_isotoneProjIooFun_ge_zero_of_isLowerSetIoo`:
  polar-cone integral sign inequalities on upper and lower sets.
- `ProbabilityTheory.le_intervalAvgIoo_inter_ge`, `ProbabilityTheory.lt_intervalAvgIoo_inter_gt`,
  `ProbabilityTheory.intervalAvgIoo_inter_le_le`, `ProbabilityTheory.intervalAvgIoo_inter_lt_lt`,
  `ProbabilityTheory.exists_singleton_inter_gt_not_intervalAvg_le`,
  `ProbabilityTheory.exists_singleton_inter_ge_not_le_intervalAvg`,
  `ProbabilityTheory.exists_singleton_inter_lt_not_intervalAvg_lt`:
  level-set average inequalities and measure-zero singleton sharpness.
- `ProbabilityTheory.upperLeftNhdsIoo`, `ProbabilityTheory.lowerMemIoo`,
  `ProbabilityTheory.isotoneProjIooFun_eq_sSup_sInf_mem`,
  `ProbabilityTheory.isotoneProjIooFun_coe_eq_sSup_sInf_pos_ereal`,
  `ProbabilityTheory.isotoneProjIooFun_eq_sSup_sInf_pos_of_bddBelow`:
  continuous max–min (`sSup`–`sInf`) representations in `ℝ` and `EReal`.
- `ProbabilityTheory.isotoneProjIooFun_mono_ae`, `ProbabilityTheory.isotoneProjIooFun_mono`,
  `ProbabilityTheory.isotoneProjIooFun_lt_of_add_pos_le_ae`,
  `ProbabilityTheory.isotoneProjIooFun_lt_of_lt_of_continuousAt`,
  `ProbabilityTheory.isotoneProjIooFun_lt_of_lt_of_continuousOn`,
  `ProbabilityTheory.exists_memLp_lt_forall_isotoneProjIooFun_eq`:
  ordering theorems and discontinuous sharpness counterexample.
-/

public section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace ProbabilityTheory
private noncomputable abbrev μIoo : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private lemma vol_lt_top {S : Set ℝ} (hS : S ⊆ Ioo (0 : ℝ) 1) : volume S < ⊤ :=
  measure_lt_top_of_subset hS (by simp)

private lemma volReal_pos {S : Set ℝ} (hS : S ⊆ Ioo (0 : ℝ) 1) (h : 0 < volume S) :
    0 < volume.real S := ENNReal.toReal_pos h.ne' (vol_lt_top hS).ne

private lemma intOn_lp {l : ℝ → ℝ} (hl : MemLp l 2 μIoo) {S : Set ℝ} (hS : S ⊆ Ioo (0 : ℝ) 1) :
    IntegrableOn l S volume := IntegrableOn.mono_set (hl.integrable one_le_two) hS

private lemma intOn_sub_proj {l : ℝ → ℝ} (hl : MemLp l 2 μIoo) :
    IntegrableOn (fun s ↦ l s - isotoneProjIooFun l s) (Ioo (0 : ℝ) 1) volume :=
  (hl.sub (memLp_isotoneProjIooFun hl)).integrable one_le_two

private lemma proj_congr_ae {l₁ l₂ : ℝ → ℝ} (hl₁ : MemLp l₁ 2 μIoo) (hl₂ : MemLp l₂ 2 μIoo)
    (hae : l₁ =ᵐ[μIoo] l₂) (u : ℝ) : isotoneProjIooFun l₁ u = isotoneProjIooFun l₂ u := by
  have hto : hl₁.toLp l₁ = hl₂.toLp l₂ :=
    Lp.ext_iff.mpr (hl₁.coeFn_toLp.trans (hae.trans hl₂.coeFn_toLp.symm))
  rw [isotoneProjIooFun_def, dite_eq_left hl₁, isotoneProjIooFun_def, dite_eq_left hl₂, hto]

private lemma exists_left_gt_proj (l : ℝ → ℝ) {y a : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hya : a < isotoneProjIooFun l y) :
    ∃ u < y, 0 ≤ u ∧ ∀ s ∈ Ioo u y, a < isotoneProjIooFun l s := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (continuousWithinAt_Iio_isotoneProjIooFun l hy (Ioi_mem_nhds hya))
  rw [Real.ball_eq_Ioo] at hsub
  exact ⟨max 0 (y - δ), max_lt hy.1 (by linarith), le_max_left 0 _, fun s hs ↦
    hsub ⟨⟨(le_max_right 0 _).trans_lt hs.1, by linarith [hs.2]⟩, hs.2⟩⟩

private lemma setIntegral_split_sdiff {g : ℝ → ℝ} {X Y : Set ℝ}
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1) volume) (hY : Y ⊆ Ioo (0 : ℝ) 1)
    (hXm : MeasurableSet X) (hYm : MeasurableSet Y) :
    (∫ s in X ∩ Y, g s) + (∫ s in (Ioo (0 : ℝ) 1 \ X) ∩ Y, g s) = ∫ s in Y, g s := by
  have hdisj : Disjoint (X ∩ Y) ((Ioo (0 : ℝ) 1 \ X) ∩ Y) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1
  have hunion : (X ∩ Y) ∪ ((Ioo (0 : ℝ) 1 \ X) ∩ Y) = Y := by
    ext s; refine ⟨fun h ↦ h.elim And.right And.right, fun hs ↦ ?_⟩
    by_cases hsX : s ∈ X
    · exact Or.inl ⟨hsX, hs⟩
    · exact Or.inr ⟨⟨hY hs, hsX⟩, hs⟩
  rw [← setIntegral_union hdisj ((measurableSet_Ioo.diff hXm).inter hYm)
    (hg.mono_set (inter_subset_right.trans hY)) (hg.mono_set (inter_subset_right.trans hY)), hunion]

private lemma setIntegral_sub_pos {f g : ℝ → ℝ} {S : Set ℝ} (hSm : MeasurableSet S)
    (hf : IntegrableOn f S volume) (hg : IntegrableOn g S volume) (hp : 0 < volume S)
    (hlt : ∀ s ∈ S, g s < f s) : 0 < ∫ s in S, (f s - g s) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hSm).mpr
    (Eventually.of_forall fun s hs ↦ sub_nonneg.mpr (hlt s hs).le)) (hf.sub hg)]
  rwa [show Function.support (fun s ↦ f s - g s) ∩ S = S from
    inter_eq_right.mpr fun s hs ↦ (sub_pos.mpr (hlt s hs)).ne']

/-! ### Lebesgue set averages and lower/upper subsets of `(0, 1)` -/

/-- The Lebesgue average `(volume.real S)⁻¹ * ∫ s in S, l s` of `l` over `S ⊆ ℝ`. -/
noncomputable def intervalAvgIoo (l : ℝ → ℝ) (S : Set ℝ) : ℝ := (volume.real S)⁻¹ * ∫ s in S, l s

theorem intervalAvgIoo_def (l : ℝ → ℝ) (S : Set ℝ) :
    intervalAvgIoo l S = (volume.real S)⁻¹ * ∫ s in S, l s := by unfold intervalAvgIoo; rfl

private lemma le_avg_of_le {l : ℝ → ℝ} {S : Set ℝ} (hS : S ⊆ Ioo (0 : ℝ) 1) (hp : 0 < volume S)
    {a : ℝ} (h : volume.real S * a ≤ ∫ s in S, l s) : a ≤ intervalAvgIoo l S := by
  have hv := volReal_pos hS hp; rw [intervalAvgIoo_def]
  simpa [inv_mul_cancel_left₀ hv.ne'] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv.le)

private lemma lt_avg_of_lt {l : ℝ → ℝ} {S : Set ℝ} (hS : S ⊆ Ioo (0 : ℝ) 1) (hp : 0 < volume S)
    {a : ℝ} (h : volume.real S * a < ∫ s in S, l s) : a < intervalAvgIoo l S := by
  have hv := volReal_pos hS hp; rw [intervalAvgIoo_def]
  simpa [inv_mul_cancel_left₀ hv.ne'] using mul_lt_mul_of_pos_left h (inv_pos.mpr hv)

private lemma avg_le_of_le {l : ℝ → ℝ} {S : Set ℝ} (hS : S ⊆ Ioo (0 : ℝ) 1) (hp : 0 < volume S)
    {a : ℝ} (h : ∫ s in S, l s ≤ volume.real S * a) : intervalAvgIoo l S ≤ a := by
  have hv := volReal_pos hS hp; rw [intervalAvgIoo_def]
  simpa [inv_mul_cancel_left₀ hv.ne'] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv.le)

private lemma avg_lt_of_lt {l : ℝ → ℝ} {S : Set ℝ} (hS : S ⊆ Ioo (0 : ℝ) 1) (hp : 0 < volume S)
    {a : ℝ} (h : ∫ s in S, l s < volume.real S * a) : intervalAvgIoo l S < a := by
  have hv := volReal_pos hS hp; rw [intervalAvgIoo_def]
  simpa [inv_mul_cancel_left₀ hv.ne'] using mul_lt_mul_of_pos_left h (inv_pos.mpr hv)

private lemma const_le_avg_of_le_on {l : ℝ → ℝ} (hl : MemLp l 2 μIoo) {S : Set ℝ}
    (hS : S ⊆ Ioo (0 : ℝ) 1) (hSm : MeasurableSet S) (hp : 0 < volume S) {a : ℝ}
    (h : ∀ s ∈ S, a ≤ l s) : a ≤ intervalAvgIoo l S := by
  refine le_avg_of_le hS hp ?_
  simpa [setIntegral_const, smul_eq_mul] using
    setIntegral_mono_on (integrableOn_const (vol_lt_top hS).ne) (intOn_lp hl hS) hSm h

private lemma avg_le_const_of_le_on {l : ℝ → ℝ} (hl : MemLp l 2 μIoo) {S : Set ℝ}
    (hS : S ⊆ Ioo (0 : ℝ) 1) (hSm : MeasurableSet S) (hp : 0 < volume S) {a : ℝ}
    (h : ∀ s ∈ S, l s ≤ a) : intervalAvgIoo l S ≤ a := by
  refine avg_le_of_le hS hp ?_
  simpa [setIntegral_const, smul_eq_mul] using
    setIntegral_mono_on (intOn_lp hl hS) (integrableOn_const (vol_lt_top hS).ne) hSm h

/-- A subset `L ⊆ (0, 1)` closed downward within `(0, 1)`. -/
def IsLowerSetIoo (L : Set ℝ) : Prop :=
  L ⊆ Ioo (0 : ℝ) 1 ∧ ∀ ⦃x y : ℝ⦄, y ∈ L → x ∈ Ioo (0 : ℝ) 1 → x ≤ y → x ∈ L

theorem isLowerSetIoo_def (L : Set ℝ) : IsLowerSetIoo L ↔
    L ⊆ Ioo (0 : ℝ) 1 ∧ ∀ ⦃x y : ℝ⦄, y ∈ L → x ∈ Ioo (0 : ℝ) 1 → x ≤ y → x ∈ L := Iff.rfl

@[simp, grind =] theorem isLowerSetIoo_iff {L : Set ℝ} : IsLowerSetIoo L ↔
    L ⊆ Ioo (0 : ℝ) 1 ∧ ∀ ⦃x y : ℝ⦄, y ∈ L → x ∈ Ioo (0 : ℝ) 1 → x ≤ y → x ∈ L := Iff.rfl

/-- A subset `U ⊆ (0, 1)` closed upward within `(0, 1)`. -/
def IsUpperSetIoo (U : Set ℝ) : Prop :=
  U ⊆ Ioo (0 : ℝ) 1 ∧ ∀ ⦃x y : ℝ⦄, y ∈ U → x ∈ Ioo (0 : ℝ) 1 → y ≤ x → x ∈ U

theorem isUpperSetIoo_def (U : Set ℝ) : IsUpperSetIoo U ↔
    U ⊆ Ioo (0 : ℝ) 1 ∧ ∀ ⦃x y : ℝ⦄, y ∈ U → x ∈ Ioo (0 : ℝ) 1 → y ≤ x → x ∈ U := Iff.rfl

@[simp, grind =] theorem isUpperSetIoo_iff {U : Set ℝ} : IsUpperSetIoo U ↔
    U ⊆ Ioo (0 : ℝ) 1 ∧ ∀ ⦃x y : ℝ⦄, y ∈ U → x ∈ Ioo (0 : ℝ) 1 → y ≤ x → x ∈ U := Iff.rfl

section OrderSets
/-- The complement in `(0, 1)` of a lower set is an upper set. -/
theorem isUpperSetIoo_sdiff_of_isLowerSetIoo {L : Set ℝ} (hL : IsLowerSetIoo L) :
    IsUpperSetIoo (Ioo (0 : ℝ) 1 \ L) :=
  ⟨sdiff_subset, fun _ _ hy hx hyx ↦ ⟨hx, fun hxL ↦ hy.2 (hL.2 hxL hy.1 hyx)⟩⟩

/-- The complement in `(0, 1)` of an upper set is a lower set. -/
theorem isLowerSetIoo_sdiff_of_isUpperSetIoo {U : Set ℝ} (hU : IsUpperSetIoo U) :
    IsLowerSetIoo (Ioo (0 : ℝ) 1 \ U) :=
  ⟨sdiff_subset, fun _ _ hy hx hxy ↦ ⟨hx, fun hxU ↦ hy.2 (hU.2 hxU hy.1 hxy)⟩⟩

/-- The intersection of two upper subsets of `(0, 1)` is an upper subset of `(0, 1)`. -/
theorem IsUpperSetIoo.inter {U₁ U₂ : Set ℝ} (h₁ : IsUpperSetIoo U₁) (h₂ : IsUpperSetIoo U₂) :
    IsUpperSetIoo (U₁ ∩ U₂) :=
  ⟨inter_subset_left.trans h₁.1, fun _ _ hy hx hyx ↦ ⟨h₁.2 hy.1 hx hyx, h₂.2 hy.2 hx hyx⟩⟩

/-- The intersection of two lower subsets of `(0, 1)` is a lower subset of `(0, 1)`. -/
theorem IsLowerSetIoo.inter {L₁ L₂ : Set ℝ} (h₁ : IsLowerSetIoo L₁) (h₂ : IsLowerSetIoo L₂) :
    IsLowerSetIoo (L₁ ∩ L₂) :=
  ⟨inter_subset_left.trans h₁.1, fun _ _ hy hx hxy ↦ ⟨h₁.2 hy.1 hx hxy, h₂.2 hy.2 hx hxy⟩⟩

/-- Every weak superlevel set `{s ∈ (0, 1) | a ≤ f s}` of a monotone function is an upper set. -/
theorem isUpperSetIoo_ge_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (a : ℝ) :
    IsUpperSetIoo {s ∈ Ioo (0 : ℝ) 1 | a ≤ f s} :=
  ⟨fun _ hs ↦ hs.1, fun _ _ hy hx hyx ↦ ⟨hx, hy.2.trans (hf hy.1 hx hyx)⟩⟩

/-- Every strict superlevel set `{s ∈ (0, 1) | a < f s}` of a monotone function is an upper set. -/
theorem isUpperSetIoo_gt_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (a : ℝ) :
    IsUpperSetIoo {s ∈ Ioo (0 : ℝ) 1 | a < f s} :=
  ⟨fun _ hs ↦ hs.1, fun _ _ hy hx hyx ↦ ⟨hx, hy.2.trans_le (hf hy.1 hx hyx)⟩⟩

/-- Every weak sublevel set `{s ∈ (0, 1) | f s ≤ a}` of a monotone function is a lower set. -/
theorem isLowerSetIoo_le_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (a : ℝ) :
    IsLowerSetIoo {s ∈ Ioo (0 : ℝ) 1 | f s ≤ a} :=
  ⟨fun _ hs ↦ hs.1, fun _ _ hy hx hxy ↦ ⟨hx, (hf hx hy.1 hxy).trans hy.2⟩⟩

/-- Every strict sublevel set `{s ∈ (0, 1) | f s < a}` of a monotone function is a lower set. -/
theorem isLowerSetIoo_lt_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (a : ℝ) :
    IsLowerSetIoo {s ∈ Ioo (0 : ℝ) 1 | f s < a} :=
  ⟨fun _ hs ↦ hs.1, fun _ _ hy hx hxy ↦ ⟨hx, (hf hx hy.1 hxy).trans_lt hy.2⟩⟩

/-- Every upper subset of `(0, 1)` is order-connected and hence Borel measurable. -/
theorem measurableSet_of_isUpperSetIoo {U : Set ℝ} (hU : IsUpperSetIoo U) : MeasurableSet U :=
  (ordConnected_def.mpr fun _ hx _ hy _ hz ↦
    hU.2 hx ⟨(hU.1 hx).1.trans_le hz.1, hz.2.trans_lt (hU.1 hy).2⟩ hz.1).measurableSet

/-- Every lower subset of `(0, 1)` is order-connected and hence Borel measurable. -/
theorem measurableSet_of_isLowerSetIoo {L : Set ℝ} (hL : IsLowerSetIoo L) : MeasurableSet L :=
  (ordConnected_def.mpr fun _ hx _ hy _ hz ↦
    hL.2 hy ⟨(hL.1 hx).1.trans_le hz.1, hz.2.trans_lt (hL.1 hy).2⟩ hz.2).measurableSet

private lemma isLowerSetIoo_Ioo : IsLowerSetIoo (Ioo (0 : ℝ) 1) := ⟨Subset.rfl, fun _ _ _ h _ ↦ h⟩

private lemma isUpperSetIoo_Ioo : IsUpperSetIoo (Ioo (0 : ℝ) 1) := ⟨Subset.rfl, fun _ _ _ h _ ↦ h⟩

/-- Polar-cone sign inequality on upper sets: `∫ s in U, (l s - isotoneProjIooFun l s) ≤ 0`. -/
theorem setIntegral_sub_isotoneProjIooFun_le_zero_of_isUpperSetIoo {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) {U : Set ℝ} (hU : IsUpperSetIoo U) :
    ∫ s in U, (l s - isotoneProjIooFun l s) ≤ 0 := by
  have hUm := measurableSet_of_isUpperSetIoo hU
  have hpol := integral_sub_isotoneProjIooFun_mul_le_zero hl
    ((memLp_const (1 : ℝ)).indicator hUm.nullMeasurableSet) fun x _ y hy hxy ↦ by
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, indicator_of_mem (hU.2 hxU hy hxy)]
      · rw [indicator_of_notMem hxU]; by_cases hyU : y ∈ U
        · rw [indicator_of_mem hyU]; exact zero_le_one
        · rw [indicator_of_notMem hyU]
  have heq : (fun s ↦ (l s - isotoneProjIooFun l s) * U.indicator (fun _ ↦ (1 : ℝ)) s) =
      U.indicator (fun s ↦ l s - isotoneProjIooFun l s) := by
    ext s; by_cases hs : s ∈ U <;> simp [hs]
  rw [heq, integral_indicator hUm, Measure.restrict_restrict hUm, inter_eq_left.mpr hU.1] at hpol
  exact hpol

/-- Polar-cone sign inequality on lower sets: `0 ≤ ∫ s in L, (l s - isotoneProjIooFun l s)`. -/
theorem setIntegral_sub_isotoneProjIooFun_ge_zero_of_isLowerSetIoo {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) {L : Set ℝ} (hL : IsLowerSetIoo L) :
    0 ≤ ∫ s in L, (l s - isotoneProjIooFun l s) := by
  have hsp := setIntegral_split_sdiff (intOn_sub_proj hl) Subset.rfl
    (measurableSet_of_isLowerSetIoo hL) measurableSet_Ioo
  rw [inter_eq_left.mpr hL.1, inter_eq_left.mpr sdiff_subset] at hsp
  have hz : ∫ s in Ioo (0 : ℝ) 1, (l s - isotoneProjIooFun l s) = 0 := by
    rw [integral_sub (hl.integrable one_le_two)
      ((memLp_isotoneProjIooFun hl).integrable one_le_two),
      setIntegral_isotoneProjIooFun_eq hl, sub_self]
  linarith [setIntegral_sub_isotoneProjIooFun_le_zero_of_isUpperSetIoo hl
    (isUpperSetIoo_sdiff_of_isLowerSetIoo hL)]
end OrderSets

/-! ### Level-set average inequalities and measure-zero sharpness -/

section LevelSetAverages
private lemma setIntegral_sub_proj_preimage_eq_zero {l : ℝ → ℝ} (hl : MemLp l 2 μIoo)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ s in {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ∈ B}, (l s - isotoneProjIooFun l s) = 0 := by
  have hBpre := hB.preimage (measurable_isotoneProjIooFun l)
  have heq : (fun s ↦ (l s - isotoneProjIooFun l s) *
      B.indicator (fun _ ↦ (1 : ℝ)) (isotoneProjIooFun l s)) =
      (isotoneProjIooFun l ⁻¹' B).indicator (fun s ↦ l s - isotoneProjIooFun l s) := by
    ext s; by_cases hs : isotoneProjIooFun l s ∈ B <;> simp [hs]
  have hint : IntegrableOn (fun s ↦ (l s - isotoneProjIooFun l s) *
      B.indicator (fun _ ↦ (1 : ℝ)) (isotoneProjIooFun l s)) (Ioo (0 : ℝ) 1) := by
    rw [heq]; exact ((hl.sub (memLp_isotoneProjIooFun hl)).integrable one_le_two).indicator hBpre
  have horth := integral_sub_isotoneProjIooFun_mul_comp_eq_zero hl hint
  rw [heq, integral_indicator hBpre, Measure.restrict_restrict hBpre] at horth
  rwa [show (isotoneProjIooFun l ⁻¹' B) ∩ Ioo (0 : ℝ) 1 =
    {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ∈ B} by ext s; simp [and_comm]] at horth

private lemma int_proj_le_int_on_inter_upper {l : ℝ → ℝ} (hl : MemLp l 2 μIoo)
    {L A : Set ℝ} (hL : IsLowerSetIoo L) (hA : IsUpperSetIoo A)
    (hA0 : ∫ s in A, (l s - isotoneProjIooFun l s) = 0) :
    ∫ s in L ∩ A, isotoneProjIooFun l s ≤ ∫ s in L ∩ A, l s := by
  have hsp := setIntegral_split_sdiff (intOn_sub_proj hl) hA.1
    (measurableSet_of_isLowerSetIoo hL) (measurableSet_of_isUpperSetIoo hA)
  have hd : 0 ≤ ∫ s in L ∩ A, (l s - isotoneProjIooFun l s) := by
    linarith [setIntegral_sub_isotoneProjIooFun_le_zero_of_isUpperSetIoo hl
      ((isUpperSetIoo_sdiff_of_isLowerSetIoo hL).inter hA)]
  rw [integral_sub (intOn_lp hl (inter_subset_left.trans hL.1))
    (intOn_lp (memLp_isotoneProjIooFun hl) (inter_subset_left.trans hL.1))] at hd
  linarith

private lemma int_le_int_proj_on_inter_lower {l : ℝ → ℝ} (hl : MemLp l 2 μIoo)
    {U B : Set ℝ} (hU : IsUpperSetIoo U) (hB : IsLowerSetIoo B)
    (hB0 : ∫ s in B, (l s - isotoneProjIooFun l s) = 0) :
    ∫ s in U ∩ B, l s ≤ ∫ s in U ∩ B, isotoneProjIooFun l s := by
  have hsp := setIntegral_split_sdiff (intOn_sub_proj hl) hB.1
    (measurableSet_of_isUpperSetIoo hU) (measurableSet_of_isLowerSetIoo hB)
  have hd : ∫ s in U ∩ B, (l s - isotoneProjIooFun l s) ≤ 0 := by
    linarith [setIntegral_sub_isotoneProjIooFun_ge_zero_of_isLowerSetIoo hl
      ((isLowerSetIoo_sdiff_of_isUpperSetIoo hU).inter hB)]
  rw [integral_sub (intOn_lp hl (inter_subset_left.trans hU.1))
    (intOn_lp (memLp_isotoneProjIooFun hl) (inter_subset_left.trans hU.1))] at hd
  linarith

/-- Lower-set superlevel average bound: on any positive-measure intersection of a lower set `L`
with `{s ∈ (0, 1) | a ≤ isotoneProjIooFun l s}`, the Lebesgue average of `l` is at least `a`. -/
theorem le_intervalAvgIoo_inter_ge {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) {L : Set ℝ} (hL : IsLowerSetIoo L) (a : ℝ)
    (hpos : 0 < volume (L ∩ {s ∈ Ioo (0 : ℝ) 1 | a ≤ isotoneProjIooFun l s})) :
    a ≤ intervalAvgIoo l (L ∩ {s ∈ Ioo (0 : ℝ) 1 | a ≤ isotoneProjIooFun l s}) := by
  have hA := isUpperSetIoo_ge_of_monotoneOn (monotoneOn_isotoneProjIooFun l) a
  have hSsub : L ∩ {s ∈ Ioo (0 : ℝ) 1 | a ≤ isotoneProjIooFun l s} ⊆ Ioo (0 : ℝ) 1 :=
    inter_subset_left.trans hL.1
  refine le_avg_of_le hSsub hpos (le_trans ?_ (int_proj_le_int_on_inter_upper hl hL hA
    (setIntegral_sub_proj_preimage_eq_zero hl (B := Ici a) measurableSet_Ici)))
  simpa [setIntegral_const, smul_eq_mul] using setIntegral_mono_on
    (integrableOn_const (vol_lt_top hSsub).ne) (intOn_lp (memLp_isotoneProjIooFun hl) hSsub)
    ((measurableSet_of_isLowerSetIoo hL).inter (measurableSet_of_isUpperSetIoo hA))
    fun _ hs ↦ hs.2.2

/-- Strict lower-set superlevel average bound: by left-continuity of `isotoneProjIooFun l`, any
nonempty intersection of a lower set `L` with `{s ∈ (0, 1) | a < isotoneProjIooFun l s}` has
positive Lebesgue measure and Lebesgue average of `l` strictly exceeding `a`. -/
theorem lt_intervalAvgIoo_inter_gt {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) {L : Set ℝ} (hL : IsLowerSetIoo L) (a : ℝ)
    (hne : (L ∩ {s ∈ Ioo (0 : ℝ) 1 | a < isotoneProjIooFun l s}).Nonempty) :
    0 < volume (L ∩ {s ∈ Ioo (0 : ℝ) 1 | a < isotoneProjIooFun l s}) ∧
      a < intervalAvgIoo l (L ∩ {s ∈ Ioo (0 : ℝ) 1 | a < isotoneProjIooFun l s}) := by
  set S : Set ℝ := L ∩ {s ∈ Ioo (0 : ℝ) 1 | a < isotoneProjIooFun l s}
  have hA := isUpperSetIoo_gt_of_monotoneOn (monotoneOn_isotoneProjIooFun l) a
  have hSsub : S ⊆ Ioo (0 : ℝ) 1 := inter_subset_left.trans hL.1
  obtain ⟨y, hyL, hyIoo, hya⟩ := hne
  obtain ⟨u, huy, hu0, hu_gt⟩ := exists_left_gt_proj l hyIoo hya
  have hIoo : Ioo u y ⊆ S := fun s hs ↦
    let hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu0.trans_lt hs.1, hs.2.trans hyIoo.2⟩
    ⟨hL.2 hyL hsIoo hs.2.le, hsIoo, hu_gt s hs⟩
  have hpos : 0 < volume S := lt_of_lt_of_le (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huy)) (measure_mono hIoo)
  have hj := intOn_lp (memLp_isotoneProjIooFun hl) hSsub
  have ha : IntegrableOn (fun _ ↦ a) S volume := integrableOn_const (vol_lt_top hSsub).ne
  have hja := setIntegral_sub_pos
    ((measurableSet_of_isLowerSetIoo hL).inter (measurableSet_of_isUpperSetIoo hA))
    hj ha hpos fun _ hs ↦ hs.2.2
  rw [integral_sub hj ha, setIntegral_const, smul_eq_mul] at hja
  exact ⟨hpos, lt_avg_of_lt hSsub hpos (by
    linarith [int_proj_le_int_on_inter_upper hl hL hA
      (setIntegral_sub_proj_preimage_eq_zero hl (B := Ioi a) measurableSet_Ioi)])⟩

/-- Upper-set sublevel average bound: on any positive-measure intersection of an upper set `U`
with `{s ∈ (0, 1) | isotoneProjIooFun l s ≤ a}`, the Lebesgue average of `l` is at most `a`. -/
theorem intervalAvgIoo_inter_le_le {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) {U : Set ℝ} (hU : IsUpperSetIoo U) (a : ℝ)
    (hpos : 0 < volume (U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ≤ a})) :
    intervalAvgIoo l (U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ≤ a}) ≤ a := by
  have hB := isLowerSetIoo_le_of_monotoneOn (monotoneOn_isotoneProjIooFun l) a
  have hSsub : U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ≤ a} ⊆ Ioo (0 : ℝ) 1 :=
    inter_subset_left.trans hU.1
  refine avg_le_of_le hSsub hpos ((int_le_int_proj_on_inter_lower hl hU hB
    (setIntegral_sub_proj_preimage_eq_zero hl (B := Iic a) measurableSet_Iic)).trans ?_)
  simpa [setIntegral_const, smul_eq_mul] using setIntegral_mono_on
    (intOn_lp (memLp_isotoneProjIooFun hl) hSsub) (integrableOn_const (vol_lt_top hSsub).ne)
    ((measurableSet_of_isUpperSetIoo hU).inter (measurableSet_of_isLowerSetIoo hB))
    fun _ hs ↦ hs.2.2

/-- Strict upper-set sublevel average bound: on any positive-measure intersection of an upper set
`U` with `{s ∈ (0, 1) | isotoneProjIooFun l s < a}`, the Lebesgue average of `l` is strictly less
than `a`. -/
theorem intervalAvgIoo_inter_lt_lt {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) {U : Set ℝ} (hU : IsUpperSetIoo U) (a : ℝ)
    (hpos : 0 < volume (U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s < a})) :
    intervalAvgIoo l (U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s < a}) < a := by
  set S : Set ℝ := U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s < a}
  have hB := isLowerSetIoo_lt_of_monotoneOn (monotoneOn_isotoneProjIooFun l) a
  have hSsub : S ⊆ Ioo (0 : ℝ) 1 := inter_subset_left.trans hU.1
  have hj := intOn_lp (memLp_isotoneProjIooFun hl) hSsub
  have ha : IntegrableOn (fun _ ↦ a) S volume := integrableOn_const (vol_lt_top hSsub).ne
  have haj := setIntegral_sub_pos
    ((measurableSet_of_isUpperSetIoo hU).inter (measurableSet_of_isLowerSetIoo hB))
    ha hj hpos fun _ hs ↦ hs.2.2
  rw [integral_sub ha hj, setIntegral_const, smul_eq_mul] at haj
  exact avg_lt_of_lt hSsub hpos (by
    linarith [int_le_int_proj_on_inter_lower hl hU hB
      (setIntegral_sub_proj_preimage_eq_zero hl (B := Iio a) measurableSet_Iio)])

/-- Sharpness of the positive-measure hypothesis in `intervalAvgIoo_inter_le_le`: there exist
`l ∈ L^2((0, 1))`, an upper set `U`, and `a, x ∈ ℝ` such that
`U ∩ {s ∈ (0, 1) | isotoneProjIooFun l s ≤ a} = {x}` is a nonempty measure-zero singleton on which
`a < l x` and the average bound `≤ a` fails. -/
theorem exists_singleton_inter_gt_not_intervalAvg_le :
    ∃ (l : ℝ → ℝ) (U : Set ℝ) (a x : ℝ),
      MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧ IsUpperSetIoo U ∧
        U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ≤ a} = {x} ∧
        volume (U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ≤ a}) = 0 ∧ a < l x ∧
        ¬ intervalAvgIoo l (U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ≤ a}) ≤ a := by
  classical
  let g : ℝ → ℝ := fun s ↦ s - 1; let l : ℝ → ℝ := fun s ↦ if s = 1 / 2 then 100 else s - 1
  have hg_lp : MemLp g 2 μIoo := MemLp.of_bound
    (continuous_id.sub continuous_const).aestronglyMeasurable 1
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ hs ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  have hae : l =ᵐ[μIoo] g := by
    filter_upwards [compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ ({1 / 2} : Set ℝ)).trans_eq Real.volume_singleton))] with s hs
    have hne : s ≠ 1 / 2 := hs; simp only [l, g, hne, ↓reduceIte]
  have hl_lp : MemLp l 2 μIoo := hg_lp.ae_eq hae.symm
  have hj_eq : ∀ s ∈ Ioo (0 : ℝ) 1, isotoneProjIooFun l s = s - 1 := fun s hs ↦ by
    rw [proj_congr_ae hl_lp hg_lp hae s]
    exact isotoneProjIooFun_eq_self_of_monotoneOn hg_lp (fun _ _ _ _ hxy ↦ sub_le_sub_right hxy 1)
      (fun _ _ ↦ (continuous_id.sub continuous_const).continuousWithinAt) hs
  have hset : Ico (1 / 2 : ℝ) 1 ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ≤ -(1 / 2)} =
      {1 / 2} := by
    ext s; refine ⟨fun ⟨hsU, hsIoo, hsle⟩ ↦ ?_, ?_⟩
    · rw [hj_eq s hsIoo] at hsle; exact mem_singleton_iff.mpr (le_antisymm (by linarith) hsU.1)
    · rintro rfl; have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      refine ⟨⟨le_rfl, by norm_num⟩, hh, ?_⟩; rw [hj_eq _ hh]; norm_num
  refine ⟨l, Ico (1 / 2 : ℝ) 1, -(1 / 2 : ℝ), 1 / 2, hl_lp, ⟨fun _ hs ↦ ⟨by linarith [hs.1], hs.2⟩,
    fun _ _ hy hx hyx ↦ ⟨hy.1.trans hyx, hx.2⟩⟩, hset, by rw [hset]; exact Real.volume_singleton,
    by simp only [l, ↓reduceIte]; norm_num, ?_⟩
  rw [hset, intervalAvgIoo_def, measureReal_def, Real.volume_singleton]; simp

/-- Symmetric sharpness witness for `le_intervalAvgIoo_inter_ge`: a nonempty measure-zero
singleton `L ∩ {s ∈ (0, 1) | a ≤ isotoneProjIooFun l s} = {x}` with `l x < a` and
`¬ a ≤ intervalAvgIoo l {x}`. -/
theorem exists_singleton_inter_ge_not_le_intervalAvg :
    ∃ (l : ℝ → ℝ) (L : Set ℝ) (a x : ℝ),
      MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧ IsLowerSetIoo L ∧
        L ∩ {s ∈ Ioo (0 : ℝ) 1 | a ≤ isotoneProjIooFun l s} = {x} ∧
        volume (L ∩ {s ∈ Ioo (0 : ℝ) 1 | a ≤ isotoneProjIooFun l s}) = 0 ∧ l x < a ∧
        ¬ a ≤ intervalAvgIoo l (L ∩ {s ∈ Ioo (0 : ℝ) 1 | a ≤ isotoneProjIooFun l s}) := by
  classical
  let g : ℝ → ℝ := fun s ↦ s; let l : ℝ → ℝ := fun s ↦ if s = 1 / 2 then -100 else s
  have hg_lp : MemLp g 2 μIoo := MemLp.of_bound continuous_id.aestronglyMeasurable 1
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ hs ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  have hae : l =ᵐ[μIoo] g := by
    filter_upwards [compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ ({1 / 2} : Set ℝ)).trans_eq Real.volume_singleton))] with s hs
    have hne : s ≠ 1 / 2 := hs; simp only [l, g, hne, ↓reduceIte]
  have hl_lp : MemLp l 2 μIoo := hg_lp.ae_eq hae.symm
  have hj_eq : ∀ s ∈ Ioo (0 : ℝ) 1, isotoneProjIooFun l s = s := fun s hs ↦ by
    rw [proj_congr_ae hl_lp hg_lp hae s]
    exact isotoneProjIooFun_eq_self_of_monotoneOn hg_lp (fun _ _ _ _ hxy ↦ hxy)
      (fun _ _ ↦ continuous_id.continuousWithinAt) hs
  have hset : Ioc (0 : ℝ) (1 / 2) ∩ {s ∈ Ioo (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ isotoneProjIooFun l s} =
      {1 / 2} := by
    ext s; refine ⟨fun ⟨hsL, hsIoo, hsge⟩ ↦ ?_, ?_⟩
    · rw [hj_eq s hsIoo] at hsge; exact mem_singleton_iff.mpr (le_antisymm hsL.2 hsge)
    · rintro rfl; have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      refine ⟨⟨by norm_num, le_rfl⟩, hh, ?_⟩; rw [hj_eq _ hh]
  refine ⟨l, Ioc (0 : ℝ) (1 / 2), 1 / 2, 1 / 2, hl_lp, ⟨fun _ hs ↦ ⟨hs.1, by linarith [hs.2]⟩,
    fun _ _ hy hx hxy ↦ ⟨hx.1, hxy.trans hy.2⟩⟩, hset, by rw [hset]; exact Real.volume_singleton,
    by simp only [l, ↓reduceIte]; norm_num, ?_⟩
  rw [hset, intervalAvgIoo_def, measureReal_def, Real.volume_singleton]; simp

/-- Symmetric sharpness witness for `intervalAvgIoo_inter_lt_lt`: a nonempty measure-zero
singleton `U ∩ {s ∈ (0, 1) | isotoneProjIooFun l s < a} = {x}` with `a ≤ l x` and
`¬ intervalAvgIoo l {x} < a`. -/
theorem exists_singleton_inter_lt_not_intervalAvg_lt :
    ∃ (l : ℝ → ℝ) (U : Set ℝ) (a x : ℝ),
      MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧ IsUpperSetIoo U ∧
        U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s < a} = {x} ∧
        volume (U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s < a}) = 0 ∧ a ≤ l x ∧
        ¬ intervalAvgIoo l (U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s < a}) < a := by
  classical
  let g : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then -1 else 1
  let l : ℝ → ℝ := fun s ↦ if s = 1 / 2 then 100 else g s
  have hg_lp : MemLp g 2 μIoo := MemLp.of_bound ((Measurable.ite measurableSet_Iic
    measurable_const measurable_const).aestronglyMeasurable) 1
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ _ ↦ by
      rw [Real.norm_eq_abs]; dsimp only [g]; split_ifs <;> norm_num))
  have hae : l =ᵐ[μIoo] g := by
    filter_upwards [compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ ({1 / 2} : Set ℝ)).trans_eq Real.volume_singleton))] with s hs
    have hne : s ≠ 1 / 2 := hs; simp only [l, hne, ↓reduceIte]
  have hl_lp : MemLp l 2 μIoo := hg_lp.ae_eq hae.symm
  have hj_eq : ∀ s ∈ Ioo (0 : ℝ) 1, isotoneProjIooFun l s = g s := fun s hs ↦ by
    rw [proj_congr_ae hl_lp hg_lp hae s]
    refine isotoneProjIooFun_eq_self_of_monotoneOn hg_lp (fun x _ y _ hxy ↦ by
      dsimp only [g]; split_ifs <;> linarith) (fun v _ ↦ ?_) hs
    rcases le_or_gt v (1 / 2) with hv | hv
    · exact (continuousWithinAt_const (b := (-1 : ℝ))).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ h ↦ by
          dsimp only [g]; simp only [(le_of_lt h).trans hv, ↓reduceIte])
        (by dsimp only [g]; simp only [hv, ↓reduceIte])
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
        (by dsimp only [g]; simp only [not_le.mpr hv, ↓reduceIte])
      filter_upwards [inter_mem_nhdsWithin (Iio v) (Ioi_mem_nhds hv)] with _ h
      dsimp only [g]; simp only [not_le.mpr h.2, ↓reduceIte]
  have hset : Ico (1 / 2 : ℝ) 1 ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s < 0} = {1 / 2} := by
    ext s; refine ⟨fun ⟨hsU, hsIoo, hslt⟩ ↦ ?_, ?_⟩
    · rw [hj_eq s hsIoo] at hslt; refine mem_singleton_iff.mpr (le_antisymm ?_ hsU.1)
      by_contra hgt; dsimp only [g] at hslt; rw [ite_eq_right_iff.mpr fun h ↦ by linarith] at hslt
      norm_num at hslt
    · rintro rfl; have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      refine ⟨⟨le_rfl, by norm_num⟩, hh, ?_⟩; rw [hj_eq _ hh]; dsimp only [g]; norm_num
  refine ⟨l, Ico (1 / 2 : ℝ) 1, 0, 1 / 2, hl_lp, ⟨fun _ hs ↦ ⟨by linarith [hs.1], hs.2⟩,
    fun _ _ hy hx hyx ↦ ⟨hy.1.trans hyx, hx.2⟩⟩, hset, by rw [hset]; exact Real.volume_singleton,
    by simp only [l, ↓reduceIte]; norm_num, ?_⟩
  rw [hset, intervalAvgIoo_def, measureReal_def, Real.volume_singleton]; simp
end LevelSetAverages

/-! ### Continuous max–min (`sSup`–`sInf`) representations -/

/-- Upper subsets of `(0, 1)` containing a left neighborhood `(u, 1)` of `x`. -/
def upperLeftNhdsIoo (x : ℝ) : Set (Set ℝ) :=
  {U | IsUpperSetIoo U ∧ ∃ u < x, 0 ≤ u ∧ Ioo u 1 ⊆ U}

theorem upperLeftNhdsIoo_def (x : ℝ) :
    upperLeftNhdsIoo x = {U | IsUpperSetIoo U ∧ ∃ u < x, 0 ≤ u ∧ Ioo u 1 ⊆ U} := by
  unfold upperLeftNhdsIoo; rfl

@[simp, grind =] theorem mem_upperLeftNhdsIoo_iff {x : ℝ} {U : Set ℝ} :
    U ∈ upperLeftNhdsIoo x ↔ IsUpperSetIoo U ∧ ∃ u < x, 0 ≤ u ∧ Ioo u 1 ⊆ U := by
  rw [upperLeftNhdsIoo_def]; rfl

/-- Lower subsets of `(0, 1)` containing `x`. -/
def lowerMemIoo (x : ℝ) : Set (Set ℝ) := {L | IsLowerSetIoo L ∧ x ∈ L}

theorem lowerMemIoo_def (x : ℝ) : lowerMemIoo x = {L | IsLowerSetIoo L ∧ x ∈ L} := by
  unfold lowerMemIoo; rfl

@[simp, grind =] theorem mem_lowerMemIoo_iff {x : ℝ} {L : Set ℝ} :
    L ∈ lowerMemIoo x ↔ IsLowerSetIoo L ∧ x ∈ L := by
  rw [lowerMemIoo_def]; rfl

section MaxMin
private lemma vol_inter_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {U L : Set ℝ}
    (hU : U ∈ upperLeftNhdsIoo x) (hL : L ∈ lowerMemIoo x) :
    ∃ u < x, 0 ≤ u ∧ 0 < volume (L ∩ U) ∧ x - u ≤ volume.real (L ∩ U) := by
  obtain ⟨_, u, hux, hu0, huU⟩ := mem_upperLeftNhdsIoo_iff.mp hU
  obtain ⟨hLset, hxL⟩ := mem_lowerMemIoo_iff.mp hL
  have hsub : Ioo u x ⊆ L ∩ U := fun s hs ↦
    let hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu0.trans_lt hs.1, hs.2.trans hx.2⟩
    ⟨hLset.2 hxL hsIoo hs.2.le, huU ⟨hs.1, hs.2.trans hx.2⟩⟩
  have hle := measureReal_mono hsub (vol_lt_top (inter_subset_left.trans hLset.1)).ne
  rw [Real.volume_real_Ioo, max_eq_left (sub_pos.mpr hux).le] at hle
  exact ⟨u, hux, hu0, lt_of_lt_of_le (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hux)) (measure_mono hsub), hle⟩

private lemma upperLevel_mem_nhds (l : ℝ → ℝ) {x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l x - ε ≤ isotoneProjIooFun l s} ∈
      upperLeftNhdsIoo x := by
  obtain ⟨u, hux, hu0, hu_gt⟩ :=
    exists_left_gt_proj l hx (a := isotoneProjIooFun l x - ε) (by linarith)
  refine mem_upperLeftNhdsIoo_iff.mpr
    ⟨isUpperSetIoo_ge_of_monotoneOn (monotoneOn_isotoneProjIooFun l) _, u, hux, hu0, fun s hs ↦ ?_⟩
  have hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu0.trans_lt hs.1, hs.2⟩
  refine ⟨hsIoo, ?_⟩
  rcases lt_or_ge s x with hsx | hxs
  · exact le_of_lt (hu_gt s ⟨hs.1, hsx⟩)
  · exact (show isotoneProjIooFun l x - ε ≤ isotoneProjIooFun l x by linarith).trans
      (monotoneOn_isotoneProjIooFun l hx hsIoo hxs)

private lemma exists_lower_avg_le {l : ℝ → ℝ} (hl : MemLp l 2 μIoo) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) {U : Set ℝ} (hU : U ∈ upperLeftNhdsIoo x) :
    ∃ L ∈ lowerMemIoo x, 0 < volume (L ∩ U) ∧ intervalAvgIoo l (L ∩ U) ≤ isotoneProjIooFun l x := by
  set L₀ : Set ℝ := {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s ≤ isotoneProjIooFun l x}
  have hL₀ : L₀ ∈ lowerMemIoo x := mem_lowerMemIoo_iff.mpr
    ⟨isLowerSetIoo_le_of_monotoneOn (monotoneOn_isotoneProjIooFun l) _, hx, le_rfl⟩
  obtain ⟨_, _, _, hpos, _⟩ := vol_inter_pos hx hU hL₀
  have hle := intervalAvgIoo_inter_le_le hl (mem_upperLeftNhdsIoo_iff.mp hU).1
    (isotoneProjIooFun l x) (by rwa [inter_comm])
  rw [inter_comm] at hle; exact ⟨L₀, hL₀, hpos, hle⟩

private lemma bddBelow_avg_lowerMem {l : ℝ → ℝ} (hl : MemLp l 2 μIoo) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) {U : Set ℝ} (hU : U ∈ upperLeftNhdsIoo x) :
    BddBelow ((fun L ↦ intervalAvgIoo l (L ∩ U)) '' lowerMemIoo x) := by
  obtain ⟨_, u, hux, hu0, huU⟩ := mem_upperLeftNhdsIoo_iff.mp hU
  set M : ℝ := ∫ s in Ioo (0 : ℝ) 1, |l s|
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hxu : 0 < x - u := sub_pos.mpr hux
  refine ⟨-(x - u)⁻¹ * M, ?_⟩; rintro _ ⟨L, hL, rfl⟩; dsimp only
  obtain ⟨hLset, hxL⟩ := mem_lowerMemIoo_iff.mp hL
  have hLU : L ∩ U ⊆ Ioo (0 : ℝ) 1 := inter_subset_left.trans hLset.1
  have hIoo : Ioo u x ⊆ L ∩ U := fun s hs ↦
    let hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu0.trans_lt hs.1, hs.2.trans hx.2⟩
    ⟨hLset.2 hxL hsIoo hs.2.le, huU ⟨hs.1, hs.2.trans hx.2⟩⟩
  have hvol_le : x - u ≤ volume.real (L ∩ U) := by
    have h1 := measureReal_mono hIoo (vol_lt_top hLU).ne
    rwa [Real.volume_real_Ioo, max_eq_left hxu.le] at h1
  have hint_bd : -M ≤ ∫ s in L ∩ U, l s := by
    have hm : ∫ s in L ∩ U, |l s| ≤ M := setIntegral_mono_set (hl.integrable one_le_two).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ hs ↦ hLU hs)
    linarith [(abs_le.mp (abs_integral_le_integral_abs.trans hm)).1]
  rw [intervalAvgIoo_def]
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right (inv_anti₀ hxu hvol_le) hM])
    (mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr (hxu.trans_le hvol_le).le))

private lemma sSup_sInf_eq_of_bounds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {j : ℝ}
    {inner : Set ℝ → ℝ} (h_le : ∀ U ∈ upperLeftNhdsIoo x, inner U ≤ j)
    (h_ge : ∀ ε > (0 : ℝ), ∃ U ∈ upperLeftNhdsIoo x, j - ε ≤ inner U) :
    j = sSup (inner '' upperLeftNhdsIoo x) := by
  have hne : (upperLeftNhdsIoo x).Nonempty :=
    ⟨Ioo (0 : ℝ) 1, mem_upperLeftNhdsIoo_iff.mpr ⟨isUpperSetIoo_Ioo, 0, hx.1, le_rfl, Subset.rfl⟩⟩
  have hbdd : BddAbove (inner '' upperLeftNhdsIoo x) :=
    ⟨j, by rintro _ ⟨U, hU, rfl⟩; exact h_le U hU⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (csSup_le (hne.image inner) (by rintro _ ⟨U, hU, rfl⟩; exact h_le U hU))
  obtain ⟨U, hU, hlow⟩ := h_ge ε hε; linarith [hlow.trans (le_csSup hbdd ⟨U, hU, rfl⟩)]

/-- Unconditional continuous max–min (`sSup`–`sInf`) representation of `isotoneProjIooFun l x`
in `ℝ`, taking the infimum over lower sets containing `x` and the supremum over upper sets
containing a left neighborhood of `x`. -/
theorem isotoneProjIooFun_eq_sSup_sInf_mem {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    isotoneProjIooFun l x =
      sSup ((fun U ↦ sInf ((fun L ↦ intervalAvgIoo l (L ∩ U)) '' lowerMemIoo x)) ''
        upperLeftNhdsIoo x) :=
  sSup_sInf_eq_of_bounds hx
    (fun U hU ↦ by
      obtain ⟨L₀, hL₀, _, hle⟩ := exists_lower_avg_le hl hx hU
      exact (csInf_le (bddBelow_avg_lowerMem hl hx hU) ⟨L₀, hL₀, rfl⟩).trans hle)
    (fun ε hε ↦ by
      refine ⟨_, upperLevel_mem_nhds l hx hε, le_csInf
        ⟨_, Ioo (0 : ℝ) 1, mem_lowerMemIoo_iff.mpr ⟨isLowerSetIoo_Ioo, hx⟩, rfl⟩ ?_⟩
      rintro _ ⟨L, hL, rfl⟩
      obtain ⟨_, _, _, hpos, _⟩ := vol_inter_pos hx (upperLevel_mem_nhds l hx hε) hL
      exact le_intervalAvgIoo_inter_ge hl (mem_lowerMemIoo_iff.mp hL).1 _ hpos)

/-- Unconditional continuous max–min representation in `EReal` over all lower sets having positive
measure intersection with `U`. -/
theorem isotoneProjIooFun_coe_eq_sSup_sInf_pos_ereal {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (isotoneProjIooFun l x : EReal) =
      sSup ((fun U ↦ sInf ((fun L ↦ (intervalAvgIoo l (L ∩ U) : EReal)) ''
        {L | IsLowerSetIoo L ∧ 0 < volume (L ∩ U)})) '' upperLeftNhdsIoo x) := by
  set j := isotoneProjIooFun l
  set innerE : Set ℝ → EReal := fun U ↦
    sInf ((fun L ↦ (intervalAvgIoo l (L ∩ U) : EReal)) ''
      {L | IsLowerSetIoo L ∧ 0 < volume (L ∩ U)})
  have hle : sSup (innerE '' upperLeftNhdsIoo x) ≤ (j x : EReal) := by
    refine sSup_le ?_; rintro _ ⟨U, hU, rfl⟩
    obtain ⟨L₀, hL₀, hpos, havg⟩ := exists_lower_avg_le hl hx hU
    have hm : (intervalAvgIoo l (L₀ ∩ U) : EReal) ∈ (fun L ↦ (intervalAvgIoo l (L ∩ U) : EReal)) ''
        {L | IsLowerSetIoo L ∧ 0 < volume (L ∩ U)} :=
      ⟨L₀, ⟨(mem_lowerMemIoo_iff.mp hL₀).1, hpos⟩, rfl⟩
    exact (sInf_le hm).trans (EReal.coe_le_coe_iff.mpr havg)
  have hge : ∀ ε > (0 : ℝ), ((j x - ε : ℝ) : EReal) ≤ sSup (innerE '' upperLeftNhdsIoo x) :=
    fun ε hε ↦ by
      refine le_trans ?_ (le_sSup (mem_image_of_mem innerE (upperLevel_mem_nhds l hx hε)))
      refine le_sInf ?_; rintro _ ⟨L, ⟨hLset, hpos⟩, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (le_intervalAvgIoo_inter_ge hl hLset (j x - ε) hpos)
  refine le_antisymm ?_ hle
  generalize sSup (innerE '' upperLeftNhdsIoo x) = z at hge ⊢
  cases z with
  | bot => exact absurd (hge 1 zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [EReal.coe_le_coe_iff.mp (hge ε hε)]

/-- Real-valued continuous max–min representation over all lower sets with positive-measure
intersection when `l` is bounded below on `(0, 1)`. -/
theorem isotoneProjIooFun_eq_sSup_sInf_pos_of_bddBelow {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hbdd : BddBelow (l '' Ioo (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    isotoneProjIooFun l x =
      sSup ((fun U ↦ sInf ((fun L ↦ intervalAvgIoo l (L ∩ U)) ''
        {L | IsLowerSetIoo L ∧ 0 < volume (L ∩ U)})) '' upperLeftNhdsIoo x) := by
  obtain ⟨m, hm⟩ := hbdd
  refine sSup_sInf_eq_of_bounds hx (fun U hU ↦ ?_) (fun ε hε ↦ ?_)
  · obtain ⟨L₀, hL₀, hpos, havg⟩ := exists_lower_avg_le hl hx hU
    have hbddL : BddBelow ((fun L ↦ intervalAvgIoo l (L ∩ U)) ''
        {L | IsLowerSetIoo L ∧ 0 < volume (L ∩ U)}) := by
      refine ⟨m, ?_⟩; rintro _ ⟨L, ⟨hLset, hp⟩, rfl⟩; dsimp only
      have hsub : L ∩ U ⊆ Ioo (0 : ℝ) 1 := inter_subset_left.trans hLset.1
      exact const_le_avg_of_le_on hl hsub ((measurableSet_of_isLowerSetIoo hLset).inter
        (measurableSet_of_isUpperSetIoo (mem_upperLeftNhdsIoo_iff.mp hU).1)) hp
        fun s hs ↦ hm ⟨s, hsub hs, rfl⟩
    exact (csInf_le hbddL ⟨L₀, ⟨(mem_lowerMemIoo_iff.mp hL₀).1, hpos⟩, rfl⟩).trans havg
  · have hUε := upperLevel_mem_nhds l hx hε
    obtain ⟨_, _, _, hpos0, _⟩ :=
      vol_inter_pos hx hUε (mem_lowerMemIoo_iff.mpr ⟨isLowerSetIoo_Ioo, hx⟩)
    refine ⟨_, hUε, le_csInf ⟨_, Ioo (0 : ℝ) 1, ⟨isLowerSetIoo_Ioo, hpos0⟩, rfl⟩ ?_⟩
    rintro _ ⟨L, ⟨hLset, hpos⟩, rfl⟩; exact le_intervalAvgIoo_inter_ge hl hLset _ hpos
end MaxMin

/-! ### Ordering properties and discontinuous sharpness counterexample -/

section Ordering
/-- Weak ordering of `isotoneProjIooFun` under almost-everywhere dominance on `(0, 1)`. -/
theorem isotoneProjIooFun_mono_ae {l₁ l₂ : ℝ → ℝ}
    (hl₁ : MemLp l₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hl₂ : MemLp l₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hle : l₂ ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] l₁) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    isotoneProjIooFun l₂ x ≤ isotoneProjIooFun l₁ x := by
  rw [← EReal.coe_le_coe_iff, isotoneProjIooFun_coe_eq_sSup_sInf_pos_ereal hl₂ hx,
    isotoneProjIooFun_coe_eq_sSup_sInf_pos_ereal hl₁ hx]
  refine sSup_le ?_; rintro _ ⟨U, hU, rfl⟩
  refine le_trans ?_ (le_sSup (mem_image_of_mem _ hU))
  refine le_sInf ?_; rintro _ ⟨L, ⟨hLset, hpos⟩, rfl⟩
  have hm : (intervalAvgIoo l₂ (L ∩ U) : EReal) ∈ (fun L ↦ (intervalAvgIoo l₂ (L ∩ U) : EReal)) ''
      {L | IsLowerSetIoo L ∧ 0 < volume (L ∩ U)} := ⟨L, ⟨hLset, hpos⟩, rfl⟩
  refine (sInf_le hm).trans (EReal.coe_le_coe_iff.mpr ?_)
  have hsub : L ∩ U ⊆ Ioo (0 : ℝ) 1 := inter_subset_left.trans hLset.1
  rw [intervalAvgIoo_def, intervalAvgIoo_def]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict (intOn_lp hl₂ hsub)
    (intOn_lp hl₁ hsub) (ae_restrict_of_ae_restrict_of_subset hsub hle))
    (inv_nonneg.mpr measureReal_nonneg)

/-- Weak ordering of `isotoneProjIooFun` under pointwise dominance on `(0, 1)`. -/
theorem isotoneProjIooFun_mono {l₁ l₂ : ℝ → ℝ}
    (hl₁ : MemLp l₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hl₂ : MemLp l₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hle : ∀ s ∈ Ioo (0 : ℝ) 1, l₂ s ≤ l₁ s) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    isotoneProjIooFun l₂ x ≤ isotoneProjIooFun l₁ x :=
  isotoneProjIooFun_mono_ae hl₁ hl₂
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hle)) hx

/-- Strict ordering of `isotoneProjIooFun` under a uniform almost-everywhere gap `l₂ + c ≤ l₁`. -/
theorem isotoneProjIooFun_lt_of_add_pos_le_ae {l₁ l₂ : ℝ → ℝ}
    (hl₁ : MemLp l₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hl₂ : MemLp l₂ 2 (volume.restrict (Ioo (0 : ℝ) 1))) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), l₂ s + c ≤ l₁ s)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : isotoneProjIooFun l₂ x < isotoneProjIooFun l₁ x := by
  have hl₂c : MemLp (fun t ↦ l₂ t + c) 2 μIoo := hl₂.add (memLp_const c)
  have h := isotoneProjIooFun_mono_ae hl₁ hl₂c hle hx
  rw [isotoneProjIooFun_add_const hl₂ c hx] at h; linarith

private lemma avg_lt_of_lt_on {l₁ l₂ : ℝ → ℝ} (hl₁ : MemLp l₁ 2 μIoo) (hl₂ : MemLp l₂ 2 μIoo)
    (hlt : ∀ s ∈ Ioo (0 : ℝ) 1, l₂ s < l₁ s) {S : Set ℝ} (hSm : MeasurableSet S)
    (hSsub : S ⊆ Ioo (0 : ℝ) 1) (hpos : 0 < volume S) :
    intervalAvgIoo l₂ S < intervalAvgIoo l₁ S := by
  have h1 := intOn_lp hl₁ hSsub; have h2 := intOn_lp hl₂ hSsub
  have hd := setIntegral_sub_pos hSm h1 h2 hpos fun s hs ↦ hlt s (hSsub hs)
  rw [integral_sub h1 h2] at hd; rw [intervalAvgIoo_def, intervalAvgIoo_def]
  exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (volReal_pos hSsub hpos))

private lemma proj_le_of_strict_left {l : ℝ → ℝ} (hl : MemLp l 2 μIoo) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt l x)
    (hleft : ∀ u ∈ Ioo 0 x, isotoneProjIooFun l u < isotoneProjIooFun l x) :
    isotoneProjIooFun l x ≤ l x := by
  by_contra hnot; have hlt : l x < isotoneProjIooFun l x := not_le.mp hnot
  set a : ℝ := (l x + isotoneProjIooFun l x) / 2 with ha_def
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hc.preimage_mem_nhds (Iio_mem_nhds (by linarith))) (Ioo_mem_nhds hx.1 hx.2))
  rw [Real.ball_eq_Ioo] at hball; set u : ℝ := x - δ / 2 with hu_def
  have huIoo : u ∈ Ioo (0 : ℝ) 1 := (hball ⟨by linarith, by linarith⟩).2
  set a' : ℝ := max a (isotoneProjIooFun l u)
  set L : Set ℝ := Ioo (0 : ℝ) 1 ∩ Iic x
  have hL : IsLowerSetIoo L := ⟨inter_subset_left, fun _ _ hy hx' hxy ↦ ⟨hx', hxy.trans hy.2⟩⟩
  set S : Set ℝ := L ∩ {s ∈ Ioo (0 : ℝ) 1 | a' < isotoneProjIooFun l s}
  obtain ⟨hpos, hgt⟩ := lt_intervalAvgIoo_inter_gt hl hL a'
    ⟨x, ⟨hx, le_rfl⟩, hx, max_lt (by linarith) (hleft u ⟨huIoo.1, by linarith⟩)⟩
  have hS_sub : S ⊆ Ioo (x - δ) (x + δ) := fun s hs ↦ by
    have hus : u < s := lt_of_not_ge fun hsu ↦ by
      have h1 := monotoneOn_isotoneProjIooFun l hs.2.1 huIoo hsu
      linarith [le_max_right a (isotoneProjIooFun l u), hs.2.2]
    exact ⟨by linarith, by linarith [show s ≤ x from hs.1.2]⟩
  linarith [avg_le_const_of_le_on (a := a') hl (inter_subset_left.trans hL.1)
    ((measurableSet_of_isLowerSetIoo hL).inter (measurableSet_of_isUpperSetIoo
      (isUpperSetIoo_gt_of_monotoneOn (monotoneOn_isotoneProjIooFun l) a')))
    hpos fun s hs ↦ (show l s < a from (hball (hS_sub hs)).1).le.trans (le_max_left _ _)]

private lemma le_proj_of_strict_right {l : ℝ → ℝ} (hl : MemLp l 2 μIoo) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt l x)
    (hright : ∀ w ∈ Ioo x 1, isotoneProjIooFun l x < isotoneProjIooFun l w) :
    l x ≤ isotoneProjIooFun l x := by
  by_contra hnot; have hlt : isotoneProjIooFun l x < l x := not_le.mp hnot
  set b : ℝ := (isotoneProjIooFun l x + l x) / 2 with hb_def
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hc.preimage_mem_nhds (Ioi_mem_nhds (by linarith))) (Ioo_mem_nhds hx.1 hx.2))
  rw [Real.ball_eq_Ioo] at hball; set w : ℝ := x + δ / 2 with hw_def
  have hwIoo : w ∈ Ioo (0 : ℝ) 1 := (hball ⟨by linarith, by linarith⟩).2
  set b' : ℝ := min b (isotoneProjIooFun l w)
  have hlt_b' : isotoneProjIooFun l x < b' := lt_min (by linarith) (hright w ⟨by linarith, hwIoo.2⟩)
  set U : Set ℝ := Ioo (0 : ℝ) 1 ∩ Ici (x - δ / 2)
  have hU : IsUpperSetIoo U := ⟨inter_subset_left, fun _ _ hy hx' hyx ↦ ⟨hx', hy.2.trans hyx⟩⟩
  set S : Set ℝ := U ∩ {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s < b'}
  have hIcc : Icc (x - δ / 2) x ⊆ S := fun s hs ↦
    let hsIoo : s ∈ Ioo (0 : ℝ) 1 := (hball ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
    ⟨⟨hsIoo, hs.1⟩, hsIoo, (monotoneOn_isotoneProjIooFun l hsIoo hx hs.2).trans_lt hlt_b'⟩
  have hpos : 0 < volume S := lt_of_lt_of_le
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith)) (measure_mono hIcc)
  have hS_sub : S ⊆ Ioo (x - δ) (x + δ) := fun s hs ↦ by
    have hsw : s < w := lt_of_not_ge fun hws ↦ by
      have h1 := monotoneOn_isotoneProjIooFun l hwIoo hs.2.1 hws
      linarith [min_le_right b (isotoneProjIooFun l w), hs.2.2]
    exact ⟨by linarith [show x - δ / 2 ≤ s from hs.1.2], by linarith⟩
  linarith [intervalAvgIoo_inter_lt_lt hl hU b' hpos,
    const_le_avg_of_le_on (a := b') hl (inter_subset_left.trans hU.1)
      ((measurableSet_of_isUpperSetIoo hU).inter (measurableSet_of_isLowerSetIoo
        (isLowerSetIoo_lt_of_monotoneOn (monotoneOn_isotoneProjIooFun l) b')))
      hpos fun s hs ↦ (min_le_left _ _).trans (show b < l s from (hball (hS_sub hs)).1).le]

/-- Strict pointwise ordering of `isotoneProjIooFun` at any common continuity point `x ∈ (0, 1)`
whenever `l₂ < l₁` everywhere on `(0, 1)`. -/
theorem isotoneProjIooFun_lt_of_lt_of_continuousAt {l₁ l₂ : ℝ → ℝ}
    (hl₁ : MemLp l₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hl₂ : MemLp l₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hlt : ∀ s ∈ Ioo (0 : ℝ) 1, l₂ s < l₁ s) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hc₁ : ContinuousAt l₁ x) (hc₂ : ContinuousAt l₂ x) :
    isotoneProjIooFun l₂ x < isotoneProjIooFun l₁ x := by
  set j₁ := isotoneProjIooFun l₁; set j₂ := isotoneProjIooFun l₂
  set L₁ : Set ℝ := {s ∈ Ioo (0 : ℝ) 1 | j₁ s ≤ j₁ x}
  set U₂ : Set ℝ := {s ∈ Ioo (0 : ℝ) 1 | j₂ x ≤ j₂ s}
  have hL₁ := isLowerSetIoo_le_of_monotoneOn (monotoneOn_isotoneProjIooFun l₁) (j₁ x)
  have hU₂ := isUpperSetIoo_ge_of_monotoneOn (monotoneOn_isotoneProjIooFun l₂) (j₂ x)
  have hpos_imp : 0 < volume (L₁ ∩ U₂) → j₂ x < j₁ x := fun hpos ↦ by
    have h1 := le_intervalAvgIoo_inter_ge hl₂ hL₁ (j₂ x) hpos
    have h2 := avg_lt_of_lt_on hl₁ hl₂ hlt
      ((measurableSet_of_isLowerSetIoo hL₁).inter (measurableSet_of_isUpperSetIoo hU₂))
      (inter_subset_left.trans hL₁.1) hpos
    have h3 := intervalAvgIoo_inter_le_le hl₁ hU₂ (j₁ x) (by rwa [inter_comm])
    rw [inter_comm] at h3; exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  by_cases hleft : ∃ u ∈ Ioo (0 : ℝ) x, u ∈ U₂
  · obtain ⟨u, hu, huU₂⟩ := hleft
    have hIcc : Icc u x ⊆ L₁ ∩ U₂ := fun s hs ↦
      let hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans_le hs.1, hs.2.trans_lt hx.2⟩
      ⟨hL₁.2 ⟨hx, le_rfl⟩ hsIoo hs.2, hU₂.2 huU₂ hsIoo hs.1⟩
    exact hpos_imp (lt_of_lt_of_le (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hu.2)) (measure_mono hIcc))
  · by_cases hright : ∃ w ∈ Ioo x 1, w ∈ L₁
    · obtain ⟨w, hw, hwL₁⟩ := hright
      have hIcc : Icc x w ⊆ L₁ ∩ U₂ := fun s hs ↦
        let hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_le hs.1, hs.2.trans_lt hw.2⟩
        ⟨hL₁.2 hwL₁ hsIoo hs.2, hU₂.2 ⟨hx, le_rfl⟩ hsIoo hs.1⟩
      exact hpos_imp (lt_of_lt_of_le (by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hw.1)) (measure_mono hIcc))
    · exact (proj_le_of_strict_left hl₂ hx hc₂ fun u hu ↦ lt_of_not_ge fun hge ↦
        hleft ⟨u, hu, ⟨hu.1, hu.2.trans hx.2⟩, hge⟩).trans_lt ((hlt x hx).trans_le
          (le_proj_of_strict_right hl₁ hx hc₁ fun w hw ↦ lt_of_not_ge fun hle ↦
            hright ⟨w, hw, ⟨hx.1.trans hw.1, hw.2⟩, hle⟩))

/-- Strict pointwise ordering of `isotoneProjIooFun` on `(0, 1)` for continuous `l₁, l₂ ∈ L^2`
satisfying `l₂ < l₁` everywhere on `(0, 1)`. -/
theorem isotoneProjIooFun_lt_of_lt_of_continuousOn {l₁ l₂ : ℝ → ℝ}
    (hl₁ : MemLp l₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hl₂ : MemLp l₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hc₁ : ContinuousOn l₁ (Ioo (0 : ℝ) 1)) (hc₂ : ContinuousOn l₂ (Ioo (0 : ℝ) 1))
    (hlt : ∀ s ∈ Ioo (0 : ℝ) 1, l₂ s < l₁ s) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    isotoneProjIooFun l₂ x < isotoneProjIooFun l₁ x :=
  isotoneProjIooFun_lt_of_lt_of_continuousAt hl₁ hl₂ hlt hx
    (hc₁.continuousAt (Ioo_mem_nhds hx.1 hx.2)) (hc₂.continuousAt (Ioo_mem_nhds hx.1 hx.2))

private lemma piecewise_half_proj_eq {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let g : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then -c * (1 / 2 - s) else d
    MemLp g 2 μIoo ∧ isotoneProjIooFun g (1 / 2) = 0 := by
  classical
  intro g
  have hgp : MemLp g 2 μIoo := MemLp.of_bound ((Measurable.ite measurableSet_Iic
    (continuous_const.mul (continuous_const.sub continuous_id)).measurable
    measurable_const).aestronglyMeasurable) (c + d) ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun _ hs ↦ by
        rw [Real.norm_eq_abs]; dsimp only [g]; split_ifs
        · exact abs_le.mpr ⟨by nlinarith [hs.1], by nlinarith⟩
        · exact abs_le.mpr ⟨by linarith, by linarith⟩))
  have hlc : ∀ v ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt g (Iio v) v := fun v _ ↦ by
    rcases le_or_gt v (1 / 2) with hv | hv
    · exact (Continuous.continuousWithinAt (f := fun s : ℝ ↦ -c * (1 / 2 - s))
        (by fun_prop)).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hs ↦ by
          dsimp only [g]; simp only [(le_of_lt hs).trans hv, ↓reduceIte])
        (by dsimp only [g]; simp only [hv, ↓reduceIte])
    · refine (continuousWithinAt_const (b := d)).congr_of_eventuallyEq ?_
        (by dsimp only [g]; simp only [not_le.mpr hv, ↓reduceIte])
      filter_upwards [inter_mem_nhdsWithin (Iio v) (Ioi_mem_nhds hv)] with _ hs
      dsimp only [g]; simp only [not_le.mpr hs.2, ↓reduceIte]
  refine ⟨hgp, ?_⟩
  rw [isotoneProjIooFun_eq_self_of_monotoneOn hgp (fun _ _ _ _ _ ↦ by
    dsimp only [g]; split_ifs <;> nlinarith) hlc ⟨by norm_num, by norm_num⟩]
  dsimp only [g]; norm_num

/-- Sharpness of continuity in `isotoneProjIooFun_lt_of_lt_of_continuousAt`: there exist
`l₁, l₂ ∈ L^2((0, 1))` with `l₂ s < l₁ s` for all `s ∈ (0, 1)` whose canonical left-continuous
isotonic projections agree at `x = 1 / 2`. -/
theorem exists_memLp_lt_forall_isotoneProjIooFun_eq :
    ∃ l₁ l₂ : ℝ → ℝ, MemLp l₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        MemLp l₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, l₂ s < l₁ s) ∧
        ∃ x ∈ Ioo (0 : ℝ) 1, isotoneProjIooFun l₂ x = isotoneProjIooFun l₁ x := by
  classical
  let g₂ : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then -(1 : ℝ) * (1 / 2 - s) else 1
  let g₁ : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then -(1 / 2 : ℝ) * (1 / 2 - s) else 2
  let l₂ : ℝ → ℝ := fun s ↦ if s < 1 / 2 then -(1 / 2 - s) else if s = 1 / 2 then -1 else 1
  let l₁ : ℝ → ℝ := fun s ↦ if s < 1 / 2 then -(1 / 2) * (1 / 2 - s) else if s = 1 / 2 then 0 else 2
  obtain ⟨hg₂_lp, hg₂_0⟩ := piecewise_half_proj_eq (c := 1) (d := 1) (by norm_num) (by norm_num)
  obtain ⟨hg₁_lp, hg₁_0⟩ := piecewise_half_proj_eq (c := 1 / 2) (d := 2) (by norm_num) (by norm_num)
  have hl₁_eq : l₁ = g₁ := by
    ext s; dsimp only [l₁, g₁]; rcases lt_trichotomy s (1 / 2) with h | rfl | h
    · simp only [h, h.le, ↓reduceIte]
    · norm_num
    · simp only [not_lt.mpr h.le, h.ne', not_le.mpr h, ↓reduceIte]
  have hl₂_ae : l₂ =ᵐ[μIoo] g₂ := by
    filter_upwards [compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ ({1 / 2} : Set ℝ)).trans_eq Real.volume_singleton))] with s hs
    have hne : s ≠ 1 / 2 := hs; dsimp only [l₂, g₂]
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [h, h.le, ↓reduceIte]; ring
    · simp only [not_lt.mpr h.le, hne, not_le.mpr h, ↓reduceIte]
  have hl₁_lp : MemLp l₁ 2 μIoo := hl₁_eq ▸ hg₁_lp
  have hl₂_lp : MemLp l₂ 2 μIoo := hg₂_lp.ae_eq hl₂_ae.symm
  refine ⟨l₁, l₂, hl₁_lp, hl₂_lp, fun s _ ↦ ?_, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · dsimp only [l₁, l₂]; rcases lt_trichotomy s (1 / 2) with h | rfl | h
    · simp only [h, ↓reduceIte]; linarith
    · norm_num
    · simp only [not_lt.mpr h.le, h.ne', ↓reduceIte]; norm_num
  · rw [proj_congr_ae hl₂_lp hg₂_lp hl₂_ae (1 / 2), hl₁_eq]; exact hg₂_0.trans hg₁_0.symm
end Ordering

end ProbabilityTheory
