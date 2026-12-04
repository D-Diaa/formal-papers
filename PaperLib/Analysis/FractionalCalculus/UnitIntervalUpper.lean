module

public import PaperLib.Analysis.FractionalCalculus.UnitInterval

import PaperLib.Analysis.IntegralOperator.RegularKernel
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Power-Law Singular Value Upper Bounds for Riemann–Liouville Integration on $L^2(0, 1)$

Establishes the upper power-law singular value decay bound
$$a_n(J^\kappa) \le C (n + 1)^{-\kappa} \qquad (n \in \mathbb{N})$$
for the left-sided Riemann–Liouville fractional integral operator `MeasureTheory.rlOp` ($J^\kappa$,
$\kappa > 0$) on `MeasureTheory.L2UnitInterval`.

## Main declarations

* `MeasureTheory.singularValue_rlOp_upper`: for every $\kappa > 0$, there exists $C > 0$ such
  that $((rlOp\ \kappa\ h\kappa).\mathrm{singularValue}\ n : \mathbb{R}) \le C (n + 1)^{-\kappa}$
  for all $n \in \mathbb{N}$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace MeasureTheory

section SingularValueUpper

private theorem integral_Ico_rlKernel {κ : ℝ} (hκ : 0 < κ) {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    ∫ τ in Set.Ico a b, rlKernel κ s τ =
      (max (s - a) 0 ^ κ - max (s - b) 0 ^ κ) / Real.Gamma (κ + 1) := by
  rw [integral_Ico_eq_integral_Ioo]
  rcases le_or_gt s a with hsa | has
  · have hsb : s ≤ b := hsa.trans hab
    have h0 : ∫ τ in Set.Ioo a b, rlKernel κ s τ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
      exact rlKernel_of_le (hsa.trans hτ.1.le)
    rw [h0, max_eq_right (sub_nonpos.mpr hsa), max_eq_right (sub_nonpos.mpr hsb),
      Real.zero_rpow hκ.ne', sub_self, zero_div]
  · rcases le_or_gt s b with hsb | hbs
    · have hind : ∫ τ in Set.Ioo a b, rlKernel κ s τ =
          ∫ τ in Set.Ioo a s, (s - τ) ^ (κ - 1) / Real.Gamma κ := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        congr 1 with τ
        by_cases h1 : τ ∈ Set.Ioo a b <;> by_cases h2 : τ ∈ Set.Ioo a s
        · simp [h1, h2, rlKernel_of_lt h2.2]
        · have hle : s ≤ τ := by
            by_contra! hlt
            exact h2 ⟨h1.1, hlt⟩
          simp [h1, h2, rlKernel_of_le hle]
        · exact absurd (Set.Ioo_subset_Ioo_right hsb h2) h1
        · simp [h1, h2]
      rw [hind, integral_div, integral_Ioo_sub_rpow hκ has.le, div_div,
        ← Real.Gamma_add_one hκ.ne', max_eq_left (sub_nonneg.mpr has.le),
        max_eq_right (sub_nonpos.mpr hsb), Real.zero_rpow hκ.ne', sub_zero]
    · have hcongr : ∫ τ in Set.Ioo a b, rlKernel κ s τ =
          ∫ τ in Set.Ioo a b, (s - τ) ^ (κ - 1) / Real.Gamma κ :=
        setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ rlKernel_of_lt (hτ.2.trans hbs)
      rw [hcongr, integral_div]
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · simp
      · have hint_as : IntegrableOn (fun τ ↦ (s - τ) ^ (κ - 1)) (Set.Ioo a s) volume :=
          integrableOn_Ioo_sub_rpow hκ (hab.trans hbs.le)
        have hdisj : Disjoint (Set.Ioo a b) (Set.Ico b s) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
        have hunion := setIntegral_union hdisj measurableSet_Ico
          (hint_as.mono_set (Set.Ioo_subset_Ioo_right hbs.le))
          (hint_as.mono_set (Set.Ico_subset_Ioo_left hab_lt))
        rw [Set.Ioo_union_Ico_eq_Ioo hab_lt hbs.le, integral_Ioo_sub_rpow hκ (hab.trans hbs.le),
          integral_Ico_eq_integral_Ioo, integral_Ioo_sub_rpow hκ hbs.le] at hunion
        have hval : ∫ τ in Set.Ioo a b, (s - τ) ^ (κ - 1) =
            ((s - a) ^ κ - (s - b) ^ κ) / κ := by
          rw [sub_div]
          linarith
        rw [hval, div_div, ← Real.Gamma_add_one hκ.ne',
          max_eq_left (sub_nonneg.mpr has.le), max_eq_left (sub_nonneg.mpr hbs.le)]

private theorem integral_Ioo_abs_rlKernel_sub_of_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {t τ : ℝ} (ht0 : 0 ≤ t) (hτ1 : τ ≤ 1) (htτ : t ≤ τ) :
    ∫ s in Set.Ioo (0 : ℝ) 1, |rlKernel κ s t - rlKernel κ s τ| ≤
      2 * (τ - t) ^ κ / Real.Gamma (κ + 1) := by
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  rcases eq_or_lt_of_le htτ with rfl | htτ_lt
  · simp only [sub_self, abs_zero, integral_zero, Real.zero_rpow hκ.ne', mul_zero, zero_div,
      le_rfl]
  · let f₁ : ℝ → ℝ := (Set.Ioo t τ).indicator fun s ↦ (s - t) ^ (κ - 1) / Real.Gamma κ
    let f₂ : ℝ → ℝ := (Set.Ioo τ 1).indicator
      fun s ↦ ((s - τ) ^ (κ - 1) - (s - t) ^ (κ - 1)) / Real.Gamma κ
    have hf₁_int : Integrable f₁ (volume.restrict (Set.Ioo 0 1)) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        ((integrableOn_Ioo_rpow_sub hκ htτ).div_const _)).restrict
    have hf₂_int : Integrable f₂ (volume.restrict (Set.Ioo 0 1)) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (((integrableOn_Ioo_rpow_sub hκ hτ1).sub
          ((integrableOn_Ioo_rpow_sub hκ (htτ.trans hτ1)).mono_set
            (Set.Ioo_subset_Ioo_left htτ))).div_const _)).restrict
    have hae : (fun s ↦ |rlKernel κ s t - rlKernel κ s τ|) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        fun s ↦ f₁ s + f₂ s := by
      have hne_t : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ t :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hne_τ : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ τ :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_t, hne_τ] with s hs_ioo hst hsτ
      rcases lt_or_gt_of_ne hst with hlt_t | hgt_t
      · have hlt_τ : s < τ := hlt_t.trans htτ_lt
        simp [f₁, f₂, rlKernel_of_le hlt_t.le, rlKernel_of_le hlt_τ.le,
          not_lt.mpr hlt_t.le, not_lt.mpr hlt_τ.le]
      · rcases lt_or_gt_of_ne hsτ with hlt_τ | hgt_τ
        · have hs1 : s ∈ Set.Ioo t τ := ⟨hgt_t, hlt_τ⟩
          have hs2 : s ∉ Set.Ioo τ 1 := fun h ↦ hlt_τ.not_ge h.1.le
          simp only [f₁, f₂, Set.indicator_of_mem hs1, Set.indicator_of_notMem hs2, add_zero,
            rlKernel_of_lt hgt_t, rlKernel_of_le hlt_τ.le, sub_zero]
          exact abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hgt_t.le) _) hG.le)
        · have hs1 : s ∉ Set.Ioo t τ := fun h ↦ hgt_τ.not_ge h.2.le
          have hs2 : s ∈ Set.Ioo τ 1 := ⟨hgt_τ, hs_ioo.2⟩
          simp only [f₁, f₂, Set.indicator_of_notMem hs1, Set.indicator_of_mem hs2, zero_add,
            rlKernel_of_lt hgt_t, rlKernel_of_lt hgt_τ]
          have hle_pow : (s - t) ^ (κ - 1) ≤ (s - τ) ^ (κ - 1) :=
            Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hgt_τ) (by linarith) (by linarith)
          rw [← sub_div,
            abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_pow) hG.le)]
          ring
    rw [integral_congr_ae hae, integral_add hf₁_int hf₂_int]
    have hint1 : ∫ s in Set.Ioo (0 : ℝ) 1, f₁ s = (τ - t) ^ κ / Real.Gamma (κ + 1) := by
      have hsub : Set.Ioo t τ ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo ht0 hτ1
      rw [← integral_indicator measurableSet_Ioo, Set.indicator_indicator,
        Set.inter_eq_right.mpr hsub, integral_indicator measurableSet_Ioo,
        integral_div, integral_Ioo_rpow_sub hκ htτ, div_div, ← Real.Gamma_add_one hκ.ne']
    have hint2 : ∫ s in Set.Ioo (0 : ℝ) 1, f₂ s ≤ (τ - t) ^ κ / Real.Gamma (κ + 1) := by
      have hsub : Set.Ioo τ 1 ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_left (ht0.trans htτ)
      rw [← integral_indicator measurableSet_Ioo, Set.indicator_indicator,
        Set.inter_eq_right.mpr hsub, integral_indicator measurableSet_Ioo, integral_div]
      have hi1 : IntegrableOn (fun s ↦ (s - τ) ^ (κ - 1)) (Set.Ioo τ 1) volume :=
        integrableOn_Ioo_rpow_sub hκ hτ1
      have hi2 : IntegrableOn (fun s ↦ (s - t) ^ (κ - 1)) (Set.Ioo τ 1) volume :=
        (integrableOn_Ioo_rpow_sub hκ (htτ.trans hτ1)).mono_set (Set.Ioo_subset_Ioo_left htτ)
      rw [integral_sub hi1 hi2, integral_Ioo_rpow_sub hκ hτ1]
      have hdisj : Disjoint (Set.Ioo t τ) (Set.Ico τ 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
      have hunion := setIntegral_union hdisj measurableSet_Ico
        (integrableOn_Ioo_rpow_sub hκ htτ)
        (by rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]; exact hi2)
      rw [Set.Ioo_union_Ico_eq_Ioo htτ_lt hτ1, integral_Ioo_rpow_sub hκ (htτ.trans hτ1),
        integral_Ico_eq_integral_Ioo, integral_Ioo_rpow_sub hκ htτ] at hunion
      have hval2 : ∫ s in Set.Ioo τ 1, (s - t) ^ (κ - 1) =
          ((1 - t) ^ κ - (τ - t) ^ κ) / κ := by
        rw [sub_div]
        linarith
      rw [hval2]
      have hpow1 : (1 - τ) ^ κ ≤ (1 - t) ^ κ :=
        Real.rpow_le_rpow (sub_nonneg.mpr hτ1) (sub_le_sub_left htτ 1) hκ.le
      have hnum : (1 - τ) ^ κ / κ - ((1 - t) ^ κ - (τ - t) ^ κ) / κ ≤ (τ - t) ^ κ / κ := by
        have hle0 : (1 - τ) ^ κ / κ - (1 - t) ^ κ / κ ≤ 0 := by
          rw [← sub_div]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow1) hκ.le
        rw [sub_div]
        linarith
      calc ((1 - τ) ^ κ / κ - ((1 - t) ^ κ - (τ - t) ^ κ) / κ) / Real.Gamma κ
          ≤ ((τ - t) ^ κ / κ) / Real.Gamma κ := div_le_div_of_nonneg_right hnum hG.le
        _ = (τ - t) ^ κ / Real.Gamma (κ + 1) := by rw [div_div, ← Real.Gamma_add_one hκ.ne']
    calc (∫ s in Set.Ioo (0 : ℝ) 1, f₁ s) + ∫ s in Set.Ioo (0 : ℝ) 1, f₂ s
        = (τ - t) ^ κ / Real.Gamma (κ + 1) + ∫ s in Set.Ioo (0 : ℝ) 1, f₂ s := by rw [hint1]
      _ ≤ (τ - t) ^ κ / Real.Gamma (κ + 1) + (τ - t) ^ κ / Real.Gamma (κ + 1) :=
          add_le_add le_rfl hint2
      _ = 2 * (τ - t) ^ κ / Real.Gamma (κ + 1) := by ring

private theorem integral_Ioo_abs_rlKernel_sub {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {t τ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ s in Set.Ioo (0 : ℝ) 1, |rlKernel κ s t - rlKernel κ s τ| ≤
      2 * |t - τ| ^ κ / Real.Gamma (κ + 1) := by
  rcases le_total t τ with htτ | hτt
  · rw [abs_of_nonpos (sub_nonpos.mpr htτ), neg_sub]
    exact integral_Ioo_abs_rlKernel_sub_of_le hκ hκ1 ht0 hτ1 htτ
  · simp_rw [abs_sub_comm (rlKernel κ _ t), abs_sub_comm t τ]
    rw [abs_of_nonpos (sub_nonpos.mpr hτt), neg_sub]
    exact integral_Ioo_abs_rlKernel_sub_of_le hκ hκ1 hτ0 ht1 hτt

private def stepPt (n j : ℕ) : ℝ := (j : ℝ) / (n : ℝ)

private def stepIndFun (n j : ℕ) : ℝ → ℝ :=
  (Set.Ico (stepPt n j) (stepPt n (j + 1))).indicator (fun _ ↦ 1)

private def stepAvgFun (κ : ℝ) (n j : ℕ) : ℝ → ℝ :=
  fun s ↦ (n : ℝ) / Real.Gamma (κ + 1) *
    (max (s - stepPt n j) 0 ^ κ - max (s - stepPt n (j + 1)) 0 ^ κ)

private def stepKernel (κ : ℝ) (n : ℕ) (s t : ℝ) : ℝ :=
  ∑ j : Fin n, stepAvgFun κ n j s * stepIndFun n j t

private theorem stepPt_mono (n : ℕ) {i j : ℕ} (hij : i ≤ j) : stepPt n i ≤ stepPt n j := by
  dsimp only [stepPt]
  gcongr

private theorem memLp_stepIndFun (n j : ℕ) : MemLp (stepIndFun n j) 2 unitIntervalIooMeasure := by
  refine MemLp.of_bound
    ((measurable_const.indicator measurableSet_Ico).aestronglyMeasurable) 1 (.of_forall fun t ↦ ?_)
  dsimp only [stepIndFun]
  by_cases ht : t ∈ Set.Ico (stepPt n j) (stepPt n (j + 1)) <;> simp [ht]

private theorem memLp_stepAvgFun {κ : ℝ} (hκ : 0 < κ) (n j : ℕ) :
    MemLp (stepAvgFun κ n j) 2 unitIntervalIooMeasure := by
  refine memLp_unitIntervalIoo_of_continuousOn ?_
  have hκ_nn : 0 ≤ κ := hκ.le
  have hc : Continuous (stepAvgFun κ n j) := by
    unfold stepAvgFun
    fun_prop
  exact hc.continuousOn

private noncomputable def stepIndLp (n : ℕ) (j : Fin n) : L2UnitInterval :=
  (memLp_stepIndFun n j).toLp (stepIndFun n j)

private noncomputable def stepAvgLp {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (j : Fin n) :
    L2UnitInterval :=
  (memLp_stepAvgFun hκ n j).toLp (stepAvgFun κ n j)

private noncomputable def stepOp {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    L2UnitInterval →L[ℝ] L2UnitInterval :=
  ∑ j : Fin n, (innerSL ℝ (stepIndLp n j)).smulRight (stepAvgLp hκ n j)

private theorem rank_smulRight_le (u v : L2UnitInterval) :
    ((innerSL ℝ u).smulRight v : L2UnitInterval →L[ℝ] L2UnitInterval).rank ≤ 1 := by
  have hle : LinearMap.range ((innerSL ℝ u).smulRight v : L2UnitInterval →ₗ[ℝ] L2UnitInterval) ≤
      Submodule.span ℝ {v} := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  calc ((innerSL ℝ u).smulRight v : L2UnitInterval →L[ℝ] L2UnitInterval).rank
      = Module.rank ℝ (LinearMap.range ((innerSL ℝ u).smulRight v :
          L2UnitInterval →ₗ[ℝ] L2UnitInterval)) := rfl
    _ ≤ Module.rank ℝ (Submodule.span ℝ ({v} : Set L2UnitInterval)) :=
        Submodule.rank_mono hle
    _ = (Module.finrank ℝ (Submodule.span ℝ ({v} : Set L2UnitInterval)) : Cardinal) :=
        (Module.finrank_eq_rank _ _).symm
    _ ≤ 1 := by
        exact_mod_cast (finrank_span_le_card ({v} : Set L2UnitInterval)).trans (by simp)

private theorem rank_sum_le {ι : Type*} (s : Finset ι)
    (T : ι → L2UnitInterval →L[ℝ] L2UnitInterval) (hT : ∀ i ∈ s, (T i).rank ≤ 1) :
    (∑ i ∈ s, T i).rank ≤ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      ContinuousLinearMap.toLinearMap_add]
    have h1 : ((T a : L2UnitInterval →ₗ[ℝ] L2UnitInterval) +
        ((∑ i ∈ s, T i : L2UnitInterval →L[ℝ] L2UnitInterval) :
          L2UnitInterval →ₗ[ℝ] L2UnitInterval)).rank ≤
        (T a : L2UnitInterval →ₗ[ℝ] L2UnitInterval).rank +
          ((∑ i ∈ s, T i : L2UnitInterval →L[ℝ] L2UnitInterval) :
            L2UnitInterval →ₗ[ℝ] L2UnitInterval).rank :=
      LinearMap.rank_add_le _ _
    have h2 := hT a (Finset.mem_insert_self a s)
    have h3 := ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
    rw [ContinuousLinearMap.toLinearMap_sum] at h1 h3 ⊢
    push_cast
    rw [add_comm (s.card : Cardinal) 1]
    exact h1.trans (add_le_add h2 h3)

private theorem rank_stepOp_le {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : (stepOp hκ n).rank ≤ n := by
  unfold stepOp
  simpa using rank_sum_le Finset.univ
    (fun j : Fin n ↦ (innerSL ℝ (stepIndLp n j)).smulRight (stepAvgLp hκ n j))
    fun j _ ↦ rank_smulRight_le _ _

private theorem coeFn_finset_sum_Lp {ι : Type*} (s : Finset ι) (f : ι → L2UnitInterval) :
    ⇑(∑ i ∈ s, f i) =ᵐ[unitIntervalIooMeasure] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact Lp.coeFn_zero ℝ 2 unitIntervalIooMeasure
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    simp only [Finset.sum_insert ha]
    rw [hadd, Pi.add_apply, hsum]

private theorem integrable_finset_sum_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) unitIntervalIooMeasure) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) unitIntervalIooMeasure := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) unitIntervalIooMeasure) :
    ∫ t, (∑ i ∈ s, f i t) ∂unitIntervalIooMeasure =
      ∑ i ∈ s, ∫ t, f i t ∂unitIntervalIooMeasure := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_unit s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem coeFn_stepOp {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (x : L2UnitInterval) :
    ⇑(stepOp hκ n x) =ᵐ[unitIntervalIooMeasure]
      fun s ↦ ∫ t, stepKernel κ n s t * x t ∂unitIntervalIooMeasure := by
  have hsum_apply : stepOp hκ n x =
      ∑ j : Fin n, ⟪stepIndLp n j, x⟫_ℝ • stepAvgLp hκ n j := by
    simp [stepOp]
  rw [hsum_apply]
  have hcoe_j : ∀ j : Fin n, ⇑(⟪stepIndLp n j, x⟫_ℝ • stepAvgLp hκ n j) =ᵐ[unitIntervalIooMeasure]
      fun s ↦ ⟪stepIndLp n j, x⟫_ℝ * stepAvgFun κ n j s := fun j ↦ by
    have havg : ⇑(stepAvgLp hκ n j) =ᵐ[unitIntervalIooMeasure] stepAvgFun κ n j :=
      (memLp_stepAvgFun hκ n j).coeFn_toLp
    filter_upwards [Lp.coeFn_smul ⟪stepIndLp n j, x⟫_ℝ (stepAvgLp hκ n j), havg] with s h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hinner_j : ∀ j : Fin n,
      ⟪stepIndLp n j, x⟫_ℝ = ∫ t, stepIndFun n j t * x t ∂unitIntervalIooMeasure := fun j ↦ by
    rw [MeasureTheory.L2.inner_def]
    simp_rw [RCLike.inner_apply, conj_trivial]
    refine integral_congr_ae ?_
    have hind : ⇑(stepIndLp n j) =ᵐ[unitIntervalIooMeasure] stepIndFun n j :=
      (memLp_stepIndFun n j).coeFn_toLp
    filter_upwards [hind] with t ht
    rw [ht, mul_comm]
  filter_upwards [coeFn_finset_sum_Lp Finset.univ
    (fun j : Fin n ↦ ⟪stepIndLp n j, x⟫_ℝ • stepAvgLp hκ n j),
    ae_all_iff.mpr hcoe_j] with s hs_sum hs_j
  rw [hs_sum]
  simp_rw [hs_j, hinner_j]
  have : IsFiniteMeasure unitIntervalIooMeasure := isFiniteMeasure_restrict.2 (by simp)
  have hx_int : Integrable (⇑x) unitIntervalIooMeasure := (Lp.memLp x).integrable one_le_two
  have hint_j : ∀ j : Fin n,
      Integrable (fun t ↦ (stepAvgFun κ n j s * stepIndFun n j t) * x t) unitIntervalIooMeasure :=
    fun j ↦ by
      refine Integrable.bdd_mul hx_int
        ((measurable_const.mul (measurable_const.indicator measurableSet_Ico)).aestronglyMeasurable)
        (.of_forall fun t ↦ ?_ : ∀ᵐ t ∂unitIntervalIooMeasure,
          ‖stepAvgFun κ n j s * stepIndFun n j t‖ ≤ |stepAvgFun κ n j s|)
      dsimp only [stepIndFun]
      by_cases ht : t ∈ Set.Ico (stepPt n j) (stepPt n (j + 1))
      · simp [ht]
      · simp [ht]
  have hterm : ∀ j : Fin n,
      (∫ t, stepIndFun n j t * x t ∂unitIntervalIooMeasure) * stepAvgFun κ n j s =
        ∫ t, (stepAvgFun κ n j s * stepIndFun n j t) * x t ∂unitIntervalIooMeasure := fun j ↦ by
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    ring
  simp_rw [hterm]
  rw [← integral_finset_sum_unit Finset.univ _ fun j _ ↦ hint_j j]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [stepKernel, Finset.sum_mul]

private theorem stepKernel_eq_of_mem_Ioo {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 0 < n)
    (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let j₀ := Nat.floor ((n : ℝ) * t)
    j₀ < n ∧ t ∈ Set.Ico (stepPt n j₀) (stepPt n (j₀ + 1)) ∧
      stepKernel κ n s t = (n : ℝ) * ∫ τ in Set.Ico (stepPt n j₀) (stepPt n (j₀ + 1)),
        rlKernel κ s τ := by
  intro j₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj₀ : j₀ < n := (Nat.floor_lt (mul_nonneg hn_pos.le ht.1.le)).mpr
    (by simpa using mul_lt_of_lt_one_right hn_pos ht.2)
  have ha : stepPt n j₀ ≤ t := by
    rw [stepPt, div_le_iff₀ hn_pos, mul_comm]
    exact Nat.floor_le (mul_nonneg hn_pos.le ht.1.le)
  have hb : t < stepPt n (j₀ + 1) := by
    rw [stepPt, lt_div_iff₀ hn_pos, mul_comm]
    push_cast
    exact Nat.lt_floor_add_one ((n : ℝ) * t)
  refine ⟨hj₀, ⟨ha, hb⟩, ?_⟩
  rw [stepKernel, Finset.sum_eq_single ⟨j₀, hj₀⟩]
  · dsimp only [stepIndFun]
    rw [Set.indicator_of_mem (⟨ha, hb⟩ : t ∈ Set.Ico (stepPt n j₀) (stepPt n (j₀ + 1))),
      mul_one, integral_Ico_rlKernel hκ (stepPt_mono n (Nat.le_succ j₀)) s]
    simp only [stepAvgFun]
    ring
  · intro j _ hjne
    have hjne' : j.val ≠ j₀ := fun h ↦ hjne (Fin.ext h)
    have hnot : t ∉ Set.Ico (stepPt n j.val) (stepPt n (j.val + 1)) := by
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hjne' with hlt | hgt
      · exact not_lt_of_ge (stepPt_mono n hlt) (ha.trans_lt h2)
      · exact not_lt_of_ge (stepPt_mono n hgt) (h1.trans_lt hb)
    dsimp only [stepIndFun]
    rw [Set.indicator_of_notMem hnot, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem singularValue_rlOp_upper_of_le_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((rlOp κ hκ).singularValue n : ℝ) ≤ C * ((n : ℝ) + 1) ^ (-κ) := by
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  have hG1 : 0 < Real.Gamma (κ + 1) := Real.Gamma_pos_of_pos (by linarith)
  let C₀ : ℝ := 4 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1) + 1 / Real.Gamma κ
  have hC₀ : 0 < C₀ := by positivity
  let C : ℝ := C₀ * (2 : ℝ) ^ κ
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_add, Real.one_rpow, mul_one]
    have h0 : ((rlOp κ hκ).singularValue 0 : ℝ) ≤ 1 / Real.Gamma (κ + 1) :=
      (NNReal.coe_le_coe.mpr ((rlOp κ hκ).singularValue_le_nnnorm 0)).trans (norm_rlOp_le hκ)
    have h1 : 1 / Real.Gamma (κ + 1) ≤ C₀ := by
      have h2k : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ κ := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ κ := Real.one_le_rpow one_le_two hκ.le
        linarith
      have hdiv : 1 / Real.Gamma (κ + 1) ≤ 4 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1) :=
        div_le_div_of_nonneg_right h2k hG1.le
      linarith [show (0 : ℝ) < 1 / Real.Gamma κ by positivity]
    have h2 : C₀ ≤ C := le_mul_of_one_le_right hC₀.le (Real.one_le_rpow one_le_two hκ.le)
    exact h0.trans (h1.trans h2)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let D : ℝ → ℝ → ℝ := fun s t ↦ rlKernel κ s t - stepKernel κ n s t
    have hk_meas : Measurable (uncurry (stepKernel κ n)) := by
      refine Finset.measurable_sum Finset.univ
        (f := fun (j : Fin n) (p : ℝ × ℝ) ↦ stepAvgFun κ n j p.1 * stepIndFun n j p.2)
        fun j _ ↦ ?_
      have hκ_nn : 0 ≤ κ := hκ.le
      have h1 : Continuous fun p : ℝ × ℝ ↦ stepAvgFun κ n j p.1 := by
        unfold stepAvgFun
        fun_prop
      have h2 : Measurable fun p : ℝ × ℝ ↦ stepIndFun n j p.2 :=
        (measurable_const.indicator measurableSet_Ico).comp measurable_snd
      exact h1.measurable.mul h2
    have hD_meas : AEStronglyMeasurable (uncurry D)
        (unitIntervalIooMeasure.prod unitIntervalIooMeasure) :=
      ((measurable_uncurry_rlKernel κ).sub hk_meas).aestronglyMeasurable
    let B : ℝ≥0 := ⟨C₀ * (n : ℝ) ^ (-κ), by positivity⟩
    have hD_col : ∀ᵐ t ∂unitIntervalIooMeasure, ∫⁻ s, ‖D s t‖ₑ ∂unitIntervalIooMeasure ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      obtain ⟨hj₀, hmem_j₀, _⟩ := stepKernel_eq_of_mem_Ioo hκ hn 0 ht
      let j₀ := Nat.floor ((n : ℝ) * t)
      let a := stepPt n j₀
      let b := stepPt n (j₀ + 1)
      have ha0 : 0 ≤ a := by dsimp only [a, stepPt]; positivity
      have hb1 : b ≤ 1 := by
        dsimp only [b, stepPt]
        rw [div_le_one hn_pos]
        exact_mod_cast (hj₀ : j₀ + 1 ≤ n)
      have hba : b - a = (n : ℝ)⁻¹ := by
        dsimp only [a, b, stepPt]
        push_cast
        ring
      have hab_le : a ≤ b := hmem_j₀.1.trans hmem_j₀.2.le
      have hpoint : ∀ s, ‖D s t‖ₑ ≤
          (n : ℝ≥0∞) * ∫⁻ τ in Set.Ico a b, ENNReal.ofReal |rlKernel κ s t - rlKernel κ s τ| := by
        intro s
        obtain ⟨_, _, hstep_s⟩ := stepKernel_eq_of_mem_Ioo hκ hn s ht
        have hint_s : Integrable (rlKernel κ s) (volume.restrict (Set.Ico a b)) := by
          have hint_ioo : IntegrableOn (rlKernel κ s) (Set.Ioo a b) volume := by
            rcases le_or_gt s a with hsa | has
            · exact IntegrableOn.congr_fun integrableOn_zero
                (fun τ hτ ↦ (rlKernel_of_le (hsa.trans hτ.1.le)).symm) measurableSet_Ioo
            · rcases le_or_gt s b with hsb | hbs
              · have hsub : IntegrableOn (fun τ ↦ (s - τ) ^ (κ - 1) / Real.Gamma κ)
                    (Set.Ioo a s) volume :=
                  (integrableOn_Ioo_sub_rpow hκ has.le).div_const _
                have hind : Integrable
                    ((Set.Ioo a s).indicator fun τ ↦ (s - τ) ^ (κ - 1) / Real.Gamma κ) volume :=
                  (integrable_indicator_iff measurableSet_Ioo).mpr hsub
                refine IntegrableOn.congr_fun hind.restrict (fun τ hτ ↦ ?_) measurableSet_Ioo
                by_cases hτs : τ < s
                · have hm : τ ∈ Set.Ioo a s := ⟨hτ.1, hτs⟩
                  simp [hm, rlKernel_of_lt hτs]
                · have hnm : τ ∉ Set.Ioo a s := fun h ↦ hτs h.2
                  simp [hnm, rlKernel_of_le (not_lt.mp hτs)]
              · have hcont : ContinuousOn
                    (fun τ : ℝ ↦ (s - τ) ^ (κ - 1) / Real.Gamma κ) (Set.Icc a b) :=
                  ContinuousOn.div_const
                    ((continuousOn_const.sub continuousOn_id).rpow_const
                      fun τ (hτ : τ ∈ Set.Icc a b) ↦ Or.inl (sub_pos.mpr (hτ.2.trans_lt hbs)).ne') _
                exact IntegrableOn.congr_fun
                  (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                  (fun τ hτ ↦ (rlKernel_of_lt (hτ.2.trans hbs)).symm) measurableSet_Ioo
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
          exact hint_ioo
        have hconst_s : (n : ℝ) * ∫ _τ in Set.Ico a b, rlKernel κ s t = rlKernel κ s t := by
          rw [setIntegral_const, Real.volume_real_Ico_of_le hab_le,
            hba, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        have hint_const : IntegrableOn (fun _τ : ℝ ↦ rlKernel κ s t) (Set.Ico a b) volume :=
          (continuousOn_const : ContinuousOn (fun _τ : ℝ ↦ rlKernel κ s t)
            (Set.Icc a b)).integrableOn_Icc.mono_set Ico_subset_Icc_self
        have hDs : D s t = (n : ℝ) * ∫ τ in Set.Ico a b, (rlKernel κ s t - rlKernel κ s τ) := by
          dsimp only [D]
          rw [hstep_s]
          conv_lhs => rw [← hconst_s]
          rw [← mul_sub, ← integral_sub hint_const hint_s]
        have habs : |D s t| ≤
            (n : ℝ) * ∫ τ in Set.Ico a b, |rlKernel κ s t - rlKernel κ s τ| := by
          rw [hDs, abs_mul, abs_of_pos hn_pos]
          exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hn_pos.le
        have hint_sub_ab : IntegrableOn (fun τ ↦ |rlKernel κ s t - rlKernel κ s τ|)
            (Set.Ico a b) volume := (hint_const.sub hint_s).abs
        rw [Real.eNorm_eq_ofReal_abs]
        refine (ENNReal.ofReal_le_ofReal habs).trans ?_
        rw [ENNReal.ofReal_mul hn_pos.le, ENNReal.ofReal_natCast,
          ofReal_integral_eq_lintegral_ofReal hint_sub_ab (.of_forall fun _ ↦ abs_nonneg _)]
      have hmeas_pair : Measurable (Function.uncurry fun s τ : ℝ ↦
          ENNReal.ofReal |rlKernel κ s t - rlKernel κ s τ|) :=
        (continuous_abs.measurable.comp
          (((measurable_uncurry_rlKernel κ).comp (measurable_fst.prodMk measurable_const)).sub
            ((measurable_uncurry_rlKernel κ).comp
              (measurable_fst.prodMk measurable_snd)))).ennreal_ofReal
      calc ∫⁻ s in Set.Ioo (0 : ℝ) 1, ‖D s t‖ₑ
          ≤ ∫⁻ s in Set.Ioo (0 : ℝ) 1, (n : ℝ≥0∞) * ∫⁻ τ in Set.Ico a b,
              ENNReal.ofReal |rlKernel κ s t - rlKernel κ s τ| :=
            lintegral_mono hpoint
        _ = (n : ℝ≥0∞) * ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ τ in Set.Ico a b,
              ENNReal.ofReal |rlKernel κ s t - rlKernel κ s τ| :=
            lintegral_const_mul _ hmeas_pair.lintegral_prod_right'
        _ = (n : ℝ≥0∞) * ∫⁻ τ in Set.Ico a b, ∫⁻ s in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal |rlKernel κ s t - rlKernel κ s τ| := by
            rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
        _ ≤ (n : ℝ≥0∞) * ∫⁻ _τ in Set.Ico a b,
              ENNReal.ofReal (2 * (n : ℝ) ^ (-κ) / Real.Gamma (κ + 1)) := by
            refine mul_le_mul_of_nonneg_left (lintegral_mono_ae
              (ae_restrict_of_forall_mem measurableSet_Ico fun τ hτ ↦ ?_)) (bot_le : (0 : ℝ≥0∞) ≤ _)
            have hint_sub : IntegrableOn (fun s ↦ |rlKernel κ s t - rlKernel κ s τ|)
                (Set.Ioo (0 : ℝ) 1) volume := by
              have h1 : Integrable (fun s ↦ rlKernel κ s t) unitIntervalIooMeasure := by
                have hsub := (integrable_indicator_iff measurableSet_Ioo).mpr
                  ((integrableOn_Ioo_rpow_sub hκ ht.2.le).div_const (Real.Gamma κ))
                refine hsub.restrict.congr ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                rcases lt_or_ge t s with hts | hst
                · simp [hs.2, hts]
                · simp [not_lt.mpr hst, rlKernel_of_le hst]
              have h2 : Integrable (fun s ↦ rlKernel κ s τ) unitIntervalIooMeasure := by
                rcases eq_or_lt_of_le (hτ.2.le.trans hb1) with rfl | hτ1
                · refine (integrable_zero _ _ _).congr ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                  simp [rlKernel_of_le hs.2.le]
                · have hsub := (integrable_indicator_iff measurableSet_Ioo).mpr
                    ((integrableOn_Ioo_rpow_sub hκ hτ1.le).div_const (Real.Gamma κ))
                  refine hsub.restrict.congr ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                  rcases lt_or_ge τ s with hτs | hsτ
                  · simp [hs.2, hτs]
                  · simp [not_lt.mpr hsτ, rlKernel_of_le hsτ]
              exact (h1.sub h2).abs
            rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (.of_forall fun _ ↦ abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ((integral_Ioo_abs_rlKernel_sub hκ hκ1
              ht.1.le ht.2.le (ha0.trans hτ.1) (hτ.2.le.trans hb1)).trans ?_)
            have hdist : |t - τ| ≤ (n : ℝ)⁻¹ := by
              rw [← hba, abs_sub_le_iff]
              exact ⟨by linarith [hmem_j₀.2, hτ.1], by linarith [hmem_j₀.1, hτ.2]⟩
            have hrpow : |t - τ| ^ κ ≤ (n : ℝ) ^ (-κ) := by
              rw [Real.rpow_neg hn_pos.le, ← Real.inv_rpow hn_pos.le]
              exact Real.rpow_le_rpow (abs_nonneg _) hdist hκ.le
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow zero_le_two) hG1.le
        _ = ENNReal.ofReal (2 * (n : ℝ) ^ (-κ) / Real.Gamma (κ + 1)) := by
            rw [setLIntegral_const, Real.volume_Ico, hba,
              ← ENNReal.ofReal_natCast n, ← mul_assoc, ← ENNReal.ofReal_mul hn_pos.le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp [hn_pos.ne']
        _ ≤ B := by
            rw [← ENNReal.ofReal_coe_nnreal (p := B)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2k : 2 * (n : ℝ) ^ (-κ) / Real.Gamma (κ + 1) ≤
                4 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1) * (n : ℝ) ^ (-κ) := by
              have h1 : (2 : ℝ) ≤ 4 * (2 : ℝ) ^ κ := by
                have : (1 : ℝ) ≤ (2 : ℝ) ^ κ := Real.one_le_rpow one_le_two hκ.le
                linarith
              calc 2 * (n : ℝ) ^ (-κ) / Real.Gamma (κ + 1)
                  = (2 / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ) := by ring
                _ ≤ (4 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ) :=
                    mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right h1 hG1.le) (by positivity)
            have hB_eq : (B : ℝ) = C₀ * (n : ℝ) ^ (-κ) := rfl
            rw [hB_eq]
            dsimp only [C₀]
            have h3 : (0 : ℝ) ≤ (1 / Real.Gamma κ) * (n : ℝ) ^ (-κ) := by positivity
            linarith
    have hD_row : ∀ᵐ s ∂unitIntervalIooMeasure, ∫⁻ t, ‖D s t‖ₑ ∂unitIntervalIooMeasure ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      let I : Fin n → Set ℝ := fun j ↦ Set.Ico (stepPt n j) (stepPt n (j + 1))
      have hunion : Set.Ioo (0 : ℝ) 1 ⊆ ⋃ j : Fin n, I j := fun t ht ↦ by
        obtain ⟨hj₀, hmem, _⟩ := stepKernel_eq_of_mem_Ioo hκ hn 0 ht
        exact Set.mem_iUnion.mpr ⟨⟨Nat.floor ((n : ℝ) * t), hj₀⟩, hmem⟩
      have hsum_le : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖D s t‖ₑ ≤
          ∑ j : Fin n, ∫⁻ t in I j, ‖D s t‖ₑ := by
        calc ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖D s t‖ₑ
            ≤ ∫⁻ t in ⋃ j : Fin n, I j, ‖D s t‖ₑ := lintegral_mono_set hunion
          _ ≤ ∑' j : Fin n, ∫⁻ t in I j, ‖D s t‖ₑ := lintegral_iUnion_le _ _
          _ = ∑ j : Fin n, ∫⁻ t in I j, ‖D s t‖ₑ := tsum_fintype _
      let j₀ := Nat.floor ((n : ℝ) * s)
      have hj₀ : j₀ < n := (Nat.floor_lt (mul_nonneg hn_pos.le hs.1.le)).mpr
        (by simpa using mul_lt_of_lt_one_right hn_pos hs.2)
      have ha₀ : stepPt n j₀ ≤ s := by
        rw [stepPt, div_le_iff₀ hn_pos, mul_comm]
        exact Nat.floor_le (mul_nonneg hn_pos.le hs.1.le)
      have hb₀ : s < stepPt n (j₀ + 1) := by
        rw [stepPt, lt_div_iff₀ hn_pos, mul_comm]
        push_cast
        exact Nat.lt_floor_add_one ((n : ℝ) * s)
      have hterm_j : ∀ j : Fin n, ∫⁻ t in I j, ‖D s t‖ₑ ≤
          if j₀ < j.val then 0
          else if j.val + 1 < j₀ then
            ENNReal.ofReal ((n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j + 1)) -
              rlKernel κ s (stepPt n j)))
          else ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ)) := by
        intro j
        have hab_j : stepPt n j ≤ stepPt n (j + 1) := stepPt_mono n (Nat.le_succ j)
        have hba_j : stepPt n (j + 1) - stepPt n j = (n : ℝ)⁻¹ := by
          dsimp only [stepPt]; push_cast; ring
        have hstep_on : ∀ t ∈ I j, stepKernel κ n s t = stepAvgFun κ n j s := fun t ht ↦ by
          rw [stepKernel, Finset.sum_eq_single j]
          · dsimp only [stepIndFun]
            rw [Set.indicator_of_mem ht, mul_one]
          · intro k _ hkj
            have hkj' : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
            have hnot : t ∉ I k := by
              rintro ⟨h1, h2⟩
              rcases lt_or_gt_of_ne hkj' with hlt | hgt
              · exact not_lt_of_ge (stepPt_mono n hlt) (ht.1.trans_lt h2)
              · exact not_lt_of_ge (stepPt_mono n hgt) (h1.trans_lt ht.2)
            dsimp only [stepIndFun]
            rw [Set.indicator_of_notMem hnot, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        split_ifs with hgt hlt
        · have hsa : s < stepPt n j := hb₀.trans_le (stepPt_mono n hgt)
          refine le_of_eq (setLIntegral_eq_zero measurableSet_Ico fun t ht ↦ ?_)
          have hst : s < t := hsa.trans_le ht.1
          have havg : stepAvgFun κ n j s = 0 := by
            have hsb : s < stepPt n (j + 1) := hsa.trans_le hab_j
            simp [stepAvgFun, max_eq_right (sub_nonpos.mpr hsa.le),
              max_eq_right (sub_nonpos.mpr hsb.le), Real.zero_rpow hκ.ne']
          simp [D, hstep_on t ht, havg, rlKernel_of_le hst.le]
        · have hbs : stepPt n (j + 1) < s :=
            (div_lt_div_of_pos_right (by exact_mod_cast hlt) hn_pos).trans_le ha₀
          have hbound_t : ∀ t ∈ I j, ‖D s t‖ₑ ≤
              ENNReal.ofReal (rlKernel κ s (stepPt n (j + 1)) - rlKernel κ s (stepPt n j)) := by
            intro t ht
            have hts : t < s := ht.2.trans hbs
            have has_t : stepPt n j < s := ht.1.trans_lt hts
            have havg_eq : stepAvgFun κ n j s =
                (n : ℝ) * ∫ τ in I j, rlKernel κ s τ := by
              rw [integral_Ico_rlKernel hκ hab_j s]
              simp only [stepAvgFun]
              ring
            have havg_lo : rlKernel κ s (stepPt n j) ≤ stepAvgFun κ n j s := by
              rw [havg_eq]
              have hint_j : IntegrableOn (rlKernel κ s) (I j) volume := by
                rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
                have hcont : ContinuousOn
                    (fun τ : ℝ ↦ (s - τ) ^ (κ - 1) / Real.Gamma κ)
                    (Set.Icc (stepPt n j) (stepPt n (j + 1))) :=
                  ContinuousOn.div_const
                    ((continuousOn_const.sub continuousOn_id).rpow_const
                      fun τ (hτ : τ ∈ Set.Icc (stepPt n j) (stepPt n (j + 1))) ↦
                        Or.inl (sub_pos.mpr (hτ.2.trans_lt hbs)).ne') _
                exact IntegrableOn.congr_fun
                  (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                  (fun τ hτ ↦ (rlKernel_of_lt (hτ.2.trans hbs)).symm) measurableSet_Ioo
              have hint_c : IntegrableOn (fun _τ : ℝ ↦ rlKernel κ s (stepPt n j)) (I j) volume :=
                (continuousOn_const : ContinuousOn (fun _τ : ℝ ↦ rlKernel κ s (stepPt n j))
                  (Set.Icc (stepPt n j) (stepPt n (j + 1)))).integrableOn_Icc.mono_set
                  Ico_subset_Icc_self
              have h1 := setIntegral_mono_on hint_c hint_j measurableSet_Ico
                fun τ hτ ↦ (by
                  rw [rlKernel_of_lt has_t, rlKernel_of_lt (hτ.2.trans hbs)]
                  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
                    (sub_pos.mpr (hτ.2.trans hbs)) (by linarith [hτ.1]) (by linarith)) hG.le)
              rw [setIntegral_const, Real.volume_real_Ico_of_le hab_j, hba_j, smul_eq_mul] at h1
              calc rlKernel κ s (stepPt n j)
                  = (n : ℝ) * ((n : ℝ)⁻¹ * rlKernel κ s (stepPt n j)) := by
                    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
                _ ≤ (n : ℝ) * ∫ τ in I j, rlKernel κ s τ :=
                    mul_le_mul_of_nonneg_left h1 hn_pos.le
            have havg_hi : stepAvgFun κ n j s ≤ rlKernel κ s (stepPt n (j + 1)) := by
              rw [havg_eq]
              have hint_j : IntegrableOn (rlKernel κ s) (I j) volume := by
                rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
                have hcont : ContinuousOn
                    (fun τ : ℝ ↦ (s - τ) ^ (κ - 1) / Real.Gamma κ)
                    (Set.Icc (stepPt n j) (stepPt n (j + 1))) :=
                  ContinuousOn.div_const
                    ((continuousOn_const.sub continuousOn_id).rpow_const
                      fun τ (hτ : τ ∈ Set.Icc (stepPt n j) (stepPt n (j + 1))) ↦
                        Or.inl (sub_pos.mpr (hτ.2.trans_lt hbs)).ne') _
                exact IntegrableOn.congr_fun
                  (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                  (fun τ hτ ↦ (rlKernel_of_lt (hτ.2.trans hbs)).symm) measurableSet_Ioo
              have hint_c : IntegrableOn (fun _τ : ℝ ↦ rlKernel κ s (stepPt n (j + 1)))
                  (I j) volume :=
                (continuousOn_const : ContinuousOn
                  (fun _τ : ℝ ↦ rlKernel κ s (stepPt n (j + 1)))
                  (Set.Icc (stepPt n j) (stepPt n (j + 1)))).integrableOn_Icc.mono_set
                  Ico_subset_Icc_self
              have h1 := setIntegral_mono_on hint_j hint_c measurableSet_Ico
                fun τ hτ ↦ (by
                  rw [rlKernel_of_lt (hτ.2.trans hbs), rlKernel_of_lt hbs]
                  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
                    (sub_pos.mpr hbs) (by linarith [hτ.2]) (by linarith)) hG.le)
              rw [setIntegral_const, Real.volume_real_Ico_of_le hab_j, hba_j, smul_eq_mul] at h1
              calc (n : ℝ) * ∫ τ in I j, rlKernel κ s τ
                  ≤ (n : ℝ) * ((n : ℝ)⁻¹ * rlKernel κ s (stepPt n (j + 1))) :=
                    mul_le_mul_of_nonneg_left h1 hn_pos.le
                _ = rlKernel κ s (stepPt n (j + 1)) := by
                    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
            have hmono_t : rlKernel κ s (stepPt n j) ≤ rlKernel κ s t ∧
                rlKernel κ s t ≤ rlKernel κ s (stepPt n (j + 1)) := by
              rw [rlKernel_of_lt has_t, rlKernel_of_lt hts, rlKernel_of_lt hbs]
              refine ⟨div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
                (sub_pos.mpr hts) (by linarith [ht.1]) (by linarith)) hG.le,
                div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
                (sub_pos.mpr hbs) (by linarith [ht.2]) (by linarith)) hG.le⟩
            have habs_D : |D s t| ≤
                rlKernel κ s (stepPt n (j + 1)) - rlKernel κ s (stepPt n j) := by
              dsimp only [D]
              rw [hstep_on t ht, abs_sub_le_iff]
              exact ⟨by linarith, by linarith⟩
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal habs_D
          refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ico
            hbound_t)).trans ?_
          rw [setLIntegral_const, Real.volume_Ico, hba_j, mul_comm,
            ← ENNReal.ofReal_mul (by positivity)]
        · have hle_j : j.val ≤ j₀ := not_lt.mp hgt
          have hge_j : j₀ ≤ j.val + 1 := not_lt.mp hlt
          have havg_eq : stepAvgFun κ n j s =
              (n : ℝ) * ∫ τ in I j, rlKernel κ s τ := by
            rw [integral_Ico_rlKernel hκ hab_j s]
            simp only [stepAvgFun]
            ring
          have havg_nn : 0 ≤ stepAvgFun κ n j s := by
            rw [havg_eq]
            exact mul_nonneg hn_pos.le (setIntegral_nonneg measurableSet_Ico
              fun τ _ ↦ rlKernel_nonneg hκ s τ)
          have hint_j : IntegrableOn (rlKernel κ s) (I j) volume := by
            rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
            rcases le_or_gt s (stepPt n j) with hsa | has
            · exact IntegrableOn.congr_fun integrableOn_zero
                (fun τ hτ ↦ (rlKernel_of_le (hsa.trans hτ.1.le)).symm) measurableSet_Ioo
            · rcases le_or_gt s (stepPt n (j + 1)) with hsb | hbs
              · have hsub : IntegrableOn (fun τ ↦ (s - τ) ^ (κ - 1) / Real.Gamma κ)
                    (Set.Ioo (stepPt n j) s) volume :=
                  (integrableOn_Ioo_sub_rpow hκ has.le).div_const _
                have hind : Integrable
                    ((Set.Ioo (stepPt n j) s).indicator
                      fun τ ↦ (s - τ) ^ (κ - 1) / Real.Gamma κ) volume :=
                  (integrable_indicator_iff measurableSet_Ioo).mpr hsub
                refine IntegrableOn.congr_fun hind.restrict (fun τ hτ ↦ ?_) measurableSet_Ioo
                by_cases hτs : τ < s
                · have hm : τ ∈ Set.Ioo (stepPt n j) s := ⟨hτ.1, hτs⟩
                  simp [hm, rlKernel_of_lt hτs]
                · have hnm : τ ∉ Set.Ioo (stepPt n j) s := fun h ↦ hτs h.2
                  simp [hnm, rlKernel_of_le (not_lt.mp hτs)]
              · have hcont : ContinuousOn
                    (fun τ : ℝ ↦ (s - τ) ^ (κ - 1) / Real.Gamma κ)
                    (Set.Icc (stepPt n j) (stepPt n (j + 1))) :=
                  ContinuousOn.div_const
                    ((continuousOn_const.sub continuousOn_id).rpow_const
                      fun τ (hτ : τ ∈ Set.Icc (stepPt n j) (stepPt n (j + 1))) ↦
                        Or.inl (sub_pos.mpr (hτ.2.trans_lt hbs)).ne') _
                exact IntegrableOn.congr_fun
                  (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                  (fun τ hτ ↦ (rlKernel_of_lt (hτ.2.trans hbs)).symm) measurableSet_Ioo
          have hbound_t : ∀ t ∈ I j, ‖D s t‖ₑ ≤
              ENNReal.ofReal (rlKernel κ s t + stepAvgFun κ n j s) := by
            intro t ht
            rw [Real.eNorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [D]
            rw [hstep_on t ht]
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg (rlKernel_nonneg hκ s t), abs_of_nonneg havg_nn])
          refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ico
            hbound_t)).trans ?_
          have hint_c : IntegrableOn (fun _t : ℝ ↦ stepAvgFun κ n j s) (I j) volume :=
            (continuousOn_const : ContinuousOn (fun _t : ℝ ↦ stepAvgFun κ n j s)
              (Set.Icc (stepPt n j) (stepPt n (j + 1)))).integrableOn_Icc.mono_set
              Ico_subset_Icc_self
          have hint_sum : IntegrableOn (fun t ↦ rlKernel κ s t + stepAvgFun κ n j s)
              (I j) volume := hint_j.add hint_c
          rw [← ofReal_integral_eq_lintegral_ofReal hint_sum
            (.of_forall fun t ↦ add_nonneg (rlKernel_nonneg hκ s t) havg_nn)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hint_eq : ∫ t in I j, (rlKernel κ s t + stepAvgFun κ n j s) =
              2 * ∫ t in I j, rlKernel κ s t := by
            rw [integral_add hint_j hint_c, setIntegral_const,
              Real.volume_real_Ico_of_le hab_j, hba_j, smul_eq_mul, havg_eq,
              ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, two_mul]
          rw [hint_eq, integral_Ico_rlKernel hκ hab_j s]
          have hs_dist : s - stepPt n j ≤ 2 / (n : ℝ) := by
            have h1 : (n : ℝ) * s < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 : (j₀ : ℝ) ≤ (j.val : ℝ) + 1 := by exact_mod_cast hge_j
            rw [stepPt, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos,
              mul_comm s (n : ℝ)]
            linarith
          have hmax_le : max (s - stepPt n j) 0 ≤ 2 / (n : ℝ) :=
            max_le hs_dist (by positivity)
          have hpow_le : max (s - stepPt n j) 0 ^ κ ≤ (2 : ℝ) ^ κ * (n : ℝ) ^ (-κ) := by
            have h1 : max (s - stepPt n j) 0 ^ κ ≤ (2 / (n : ℝ)) ^ κ :=
              Real.rpow_le_rpow (le_max_right _ _) hmax_le hκ.le
            rwa [div_eq_mul_inv, Real.mul_rpow zero_le_two (by positivity),
              Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le] at h1
          have hsub_le : max (s - stepPt n j) 0 ^ κ - max (s - stepPt n (j + 1)) 0 ^ κ ≤
              (2 : ℝ) ^ κ * (n : ℝ) ^ (-κ) := by
            have : 0 ≤ max (s - stepPt n (j + 1)) 0 ^ κ :=
              Real.rpow_nonneg (le_max_right _ _) _
            linarith
          calc 2 * ((max (s - stepPt n j) 0 ^ κ - max (s - stepPt n (j + 1)) 0 ^ κ) /
                Real.Gamma (κ + 1))
              ≤ 2 * (((2 : ℝ) ^ κ * (n : ℝ) ^ (-κ)) / Real.Gamma (κ + 1)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hsub_le hG1.le) zero_le_two
            _ = (2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ) := by ring
      have hmid_le : (∑ j : Fin n, if j₀ < j.val then (0 : ℝ≥0∞)
          else if j.val + 1 < j₀ then 0
          else ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ))) ≤
          ENNReal.ofReal ((4 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ)) := by
        let S : Finset (Fin n) :=
          Finset.univ.filter fun j : Fin n ↦ ¬(j₀ < j.val) ∧ ¬(j.val + 1 < j₀)
        have hrew : (∑ j : Fin n, if j₀ < j.val then (0 : ℝ≥0∞)
            else if j.val + 1 < j₀ then 0
            else ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ))) =
            ∑ _j ∈ S, ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h1 : j₀ < j.val <;> by_cases h2 : j.val + 1 < j₀ <;> simp [h1, h2]
        rw [hrew, Finset.sum_const, nsmul_eq_mul]
        have hcard : S.card ≤ 2 := by
          have hsub : S ⊆ ({⟨j₀, hj₀⟩, ⟨j₀ - 1, by omega⟩} : Finset (Fin n)) := by
            intro j hj
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        calc (S.card : ℝ≥0∞) *
              ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ))
            ≤ (2 : ℝ≥0∞) *
              ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (bot_le : (0 : ℝ≥0∞) ≤ _)
          _ = ENNReal.ofReal ((4 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ)) := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
              congr 1
              ring
      have htel_le : (∑ j : Fin n, if j₀ < j.val then (0 : ℝ≥0∞)
          else if j.val + 1 < j₀ then
            ENNReal.ofReal ((n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j + 1)) -
              rlKernel κ s (stepPt n j)))
          else 0) ≤ ENNReal.ofReal ((1 / Real.Gamma κ) * (n : ℝ) ^ (-κ)) := by
        let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val + 1 < j₀
        have hrew : (∑ j : Fin n, if j₀ < j.val then (0 : ℝ≥0∞)
            else if j.val + 1 < j₀ then
              ENNReal.ofReal ((n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j + 1)) -
                rlKernel κ s (stepPt n j)))
            else 0) =
            ∑ j ∈ T, ENNReal.ofReal ((n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j + 1)) -
              rlKernel κ s (stepPt n j))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h1 : j₀ < j.val <;> by_cases h2 : j.val + 1 < j₀
          · omega
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [hrew]
        rcases le_or_gt j₀ 1 with hj₀_le | hj₀_gt
        · have hT_empty : T = ∅ := by
            ext j
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_lt]
            omega
          simp [hT_empty]
        · have hT_eq : ∑ j ∈ T, ENNReal.ofReal ((n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j + 1)) -
              rlKernel κ s (stepPt n j))) =
              ∑ k ∈ Finset.range (j₀ - 1), ENNReal.ofReal ((n : ℝ)⁻¹ *
                (rlKernel κ s (stepPt n (k + 1)) - rlKernel κ s (stepPt n k))) := by
            refine Finset.sum_bij'
              (fun j _ ↦ j.val)
              (fun k hk ↦ ⟨k, by have := Finset.mem_range.mp hk; omega⟩)
              (fun j hj ↦ Finset.mem_range.mpr (by
                have := (Finset.mem_filter.mp hj).2; omega))
              (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := Finset.mem_range.mp hk
                change k + 1 < j₀
                omega⟩)
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          rw [hT_eq]
          have hnn_k : ∀ k ∈ Finset.range (j₀ - 1),
              0 ≤ (n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (k + 1)) - rlKernel κ s (stepPt n k)) := by
            intro k hk
            have hk_lt : k < j₀ - 1 := Finset.mem_range.mp hk
            have hpred : stepPt n (j₀ - 1) < stepPt n j₀ := by
              rw [stepPt, stepPt]
              exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : j₀ - 1 < j₀)) hn_pos
            have hk1_s : stepPt n (k + 1) < s :=
              (stepPt_mono n (by omega : k + 1 ≤ j₀ - 1)).trans_lt (hpred.trans_le ha₀)
            have hk_s : stepPt n k < s := (stepPt_mono n (Nat.le_succ k)).trans_lt hk1_s
            rw [rlKernel_of_lt hk1_s, rlKernel_of_lt hk_s, ← sub_div]
            refine mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr ?_) hG.le)
            exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hk1_s)
              (sub_le_sub_left (stepPt_mono n (Nat.le_succ k)) s) (by linarith)
          rw [← ENNReal.ofReal_sum_of_nonneg hnn_k, ← Finset.mul_sum,
            Finset.sum_range_sub (fun k ↦ rlKernel κ s (stepPt n k))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsub0 : rlKernel κ s (stepPt n (j₀ - 1)) - rlKernel κ s (stepPt n 0) ≤
              rlKernel κ s (stepPt n (j₀ - 1)) :=
            sub_le_self _ (rlKernel_nonneg hκ _ _)
          have hpred : stepPt n (j₀ - 1) < stepPt n j₀ := by
            rw [stepPt, stepPt]
            exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : j₀ - 1 < j₀)) hn_pos
          have hlt_s : stepPt n (j₀ - 1) < s := hpred.trans_le ha₀
          have hgap : (n : ℝ)⁻¹ ≤ s - stepPt n (j₀ - 1) := by
            have h1 : (n : ℝ)⁻¹ = stepPt n j₀ - stepPt n (j₀ - 1) := by
              rw [stepPt, stepPt, Nat.cast_sub (by omega), Nat.cast_one]
              ring
            linarith
          have hpow_le : rlKernel κ s (stepPt n (j₀ - 1)) ≤
              ((n : ℝ)⁻¹) ^ (κ - 1) / Real.Gamma κ := by
            rw [rlKernel_of_lt hlt_s]
            exact div_le_div_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by positivity) hgap (by linarith)) hG.le
          calc (n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j₀ - 1)) - rlKernel κ s (stepPt n 0))
              ≤ (n : ℝ)⁻¹ * rlKernel κ s (stepPt n (j₀ - 1)) :=
                mul_le_mul_of_nonneg_left hsub0 (by positivity)
            _ ≤ (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ (κ - 1) / Real.Gamma κ) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = (1 / Real.Gamma κ) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(κ - 1))) := by
                rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le,
                  ← Real.rpow_neg_one (n : ℝ)]
                ring
            _ = (1 / Real.Gamma κ) * (n : ℝ) ^ (-κ) := by
                rw [← Real.rpow_add hn_pos]
                congr 2
                ring
      have hsplit : ∀ j : Fin n,
          (if j₀ < j.val then (0 : ℝ≥0∞)
            else if j.val + 1 < j₀ then
              ENNReal.ofReal ((n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j + 1)) -
                rlKernel κ s (stepPt n j)))
            else ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ))) =
          (if j₀ < j.val then (0 : ℝ≥0∞)
            else if j.val + 1 < j₀ then 0
            else ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ))) +
          (if j₀ < j.val then (0 : ℝ≥0∞)
            else if j.val + 1 < j₀ then
              ENNReal.ofReal ((n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j + 1)) -
                rlKernel κ s (stepPt n j)))
            else 0) := by
        intro j
        split_ifs <;> simp
      calc ∫⁻ t, ‖D s t‖ₑ ∂unitIntervalIooMeasure
          ≤ ∑ j : Fin n, ∫⁻ t in I j, ‖D s t‖ₑ := hsum_le
        _ ≤ ∑ j : Fin n, (if j₀ < j.val then (0 : ℝ≥0∞)
              else if j.val + 1 < j₀ then
                ENNReal.ofReal ((n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j + 1)) -
                  rlKernel κ s (stepPt n j)))
              else ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ))) :=
            Finset.sum_le_sum fun j _ ↦ hterm_j j
        _ = (∑ j : Fin n, if j₀ < j.val then (0 : ℝ≥0∞)
              else if j.val + 1 < j₀ then 0
              else ENNReal.ofReal ((2 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ))) +
            (∑ j : Fin n, if j₀ < j.val then (0 : ℝ≥0∞)
              else if j.val + 1 < j₀ then
                ENNReal.ofReal ((n : ℝ)⁻¹ * (rlKernel κ s (stepPt n (j + 1)) -
                  rlKernel κ s (stepPt n j)))
              else 0) := by
            simp_rw [hsplit, Finset.sum_add_distrib]
        _ ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ κ / Real.Gamma (κ + 1)) * (n : ℝ) ^ (-κ)) +
              ENNReal.ofReal ((1 / Real.Gamma κ) * (n : ℝ) ^ (-κ)) :=
            add_le_add hmid_le htel_le
        _ = B := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_coe_nnreal (p := B)]
            congr 1
            have hB_eq : (B : ℝ) = C₀ * (n : ℝ) ^ (-κ) := rfl
            rw [hB_eq]
            dsimp only [C₀]
            ring
    have hdiff_eq : rlOp κ hκ - stepOp hκ n = scalarKernelCLM D 2 hD_meas hD_row hD_col := by
      ext1 x
      refine Lp.ext ?_
      have : IsFiniteMeasure unitIntervalIooMeasure := isFiniteMeasure_restrict.2 (by simp)
      have hx_int : Integrable (⇑x) unitIntervalIooMeasure := (Lp.memLp x).integrable one_le_two
      filter_upwards [Lp.coeFn_sub (rlOp κ hκ x) (stepOp hκ n x),
        coeFn_rlOp hκ x, coeFn_stepOp hκ n x,
        coeFn_scalarKernelCLM (K := D) (p := 2) (hK := hD_meas) (hA := hD_row) (hB := hD_col) x,
        ae_integrable_scalarKernel_mul (K := D) (p := 2) hD_meas hD_row hD_col x,
        ae_restrict_mem measurableSet_Ioo]
        with s hsub hrl hst hker hintD hs_ioo
      rw [sub_apply, hsub, Pi.sub_apply, hrl, hst, hker]
      have hrl_eq : ∫ t in Set.Ioo (0 : ℝ) s, (s - t) ^ (κ - 1) / Real.Gamma κ * x t =
          ∫ t, rlKernel κ s t * x t ∂unitIntervalIooMeasure := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        congr 1 with t
        by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases ht2 : t ∈ Set.Ioo (0 : ℝ) s
        · simp [ht1, ht2, rlKernel_of_lt ht2.2]
        · have hle : s ≤ t := by
            by_contra! hlt
            exact ht2 ⟨ht1.1, hlt⟩
          simp [ht1, ht2, rlKernel_of_le hle]
        · exact absurd (Set.Ioo_subset_Ioo_right hs_ioo.2.le ht2) ht1
        · simp [ht1, ht2]
      have hint_step : Integrable (fun t ↦ stepKernel κ n s t * x t) unitIntervalIooMeasure := by
        simp_rw [stepKernel, Finset.sum_mul]
        refine integrable_finset_sum_unit Finset.univ _ fun j _ ↦ ?_
        refine Integrable.bdd_mul hx_int
          ((measurable_const.mul
            (measurable_const.indicator measurableSet_Ico)).aestronglyMeasurable)
          (.of_forall fun t ↦ ?_ : ∀ᵐ t ∂unitIntervalIooMeasure,
            ‖stepAvgFun κ n j s * stepIndFun n j t‖ ≤ |stepAvgFun κ n j s|)
        dsimp only [stepIndFun]
        by_cases ht : t ∈ Set.Ico (stepPt n j) (stepPt n (j + 1))
        · simp [ht]
        · simp [ht]
      have hint_rl : Integrable (fun t ↦ rlKernel κ s t * x t) unitIntervalIooMeasure := by
        have heq : (fun t ↦ rlKernel κ s t * x t) =
            fun t ↦ D s t * x t + stepKernel κ n s t * x t := by
          ext t
          dsimp only [D]
          ring
        rw [heq]
        exact hintD.add hint_step
      rw [hrl_eq, ← integral_sub hint_rl hint_step]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [D]
      ring
    have hsv_le : ((rlOp κ hκ).singularValue n : ℝ) ≤ C₀ * (n : ℝ) ^ (-κ) := by
      have h1 : ((rlOp κ hκ).singularValue n : ℝ) ≤ ‖rlOp κ hκ - stepOp hκ n‖ :=
        NNReal.coe_le_coe.mpr ((rlOp κ hκ).singularValue_le_nnnorm_sub (rank_stepOp_le hκ n))
      have h2 : ‖rlOp κ hκ - stepOp hκ n‖ ≤ B := by
        rw [hdiff_eq]
        simpa using (norm_scalarKernelCLM_le_max (K := D) (p := 2)
          (hK := hD_meas) (hA := hD_row) (hB := hD_col))
      exact h1.trans h2
    have hn_succ : (n : ℝ) ^ (-κ) ≤ (2 : ℝ) ^ κ * ((n : ℝ) + 1) ^ (-κ) := by
      have hle : ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hrpow : (2 * (n : ℝ)) ^ (-κ) ≤ ((n : ℝ) + 1) ^ (-κ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      rw [Real.mul_rpow zero_le_two hn_pos.le] at hrpow
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
      calc (n : ℝ) ^ (-κ)
          = (2 : ℝ) ^ κ * ((2 : ℝ) ^ (-κ) * (n : ℝ) ^ (-κ)) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ κ * ((n : ℝ) + 1) ^ (-κ) :=
            mul_le_mul_of_nonneg_left hrpow h2pos.le
    calc ((rlOp κ hκ).singularValue n : ℝ)
        ≤ C₀ * (n : ℝ) ^ (-κ) := hsv_le
      _ ≤ C₀ * ((2 : ℝ) ^ κ * ((n : ℝ) + 1) ^ (-κ)) :=
          mul_le_mul_of_nonneg_left hn_succ hC₀.le
      _ = C * ((n : ℝ) + 1) ^ (-κ) := by ring

private theorem rlOp_pow_nat {r : ℝ} (hr : 0 < r) :
    ∀ k : ℕ, (hk : 1 ≤ k) →
      (rlOp r hr ^ k : L2UnitInterval →L[ℝ] L2UnitInterval) =
        rlOp ((k : ℝ) * r) (mul_pos (Nat.cast_pos.mpr hk) hr)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have hk1 : 1 ≤ k + 1 := by omega
    rw [pow_succ, ContinuousLinearMap.mul_def, rlOp_pow_nat hr (k + 1) hk1, rlOp_comp_rlOp]
    congr 1
    push_cast
    ring

private theorem singularValue_pow_mul_le (T : L2UnitInterval →L[ℝ] L2UnitInterval) :
    ∀ k q : ℕ, ((T ^ k).singularValue (k * q) : ℝ) ≤ (T.singularValue q : ℝ) ^ k
  | 0, _ => by
    simp only [pow_zero, zero_mul]
    exact (NNReal.coe_le_coe.mpr ((1 : L2UnitInterval →L[ℝ] L2UnitInterval).singularValue_le_nnnorm
      0)).trans ContinuousLinearMap.norm_id_le
  | k + 1, q => by
    rw [pow_succ, ContinuousLinearMap.mul_def, add_mul, one_mul, pow_succ]
    have hcomp := NNReal.coe_le_coe.mpr ((T ^ k).singularValue_comp_add_le_mul T (k * q) q)
    push_cast at hcomp
    exact hcomp.trans (mul_le_mul_of_nonneg_right (singularValue_pow_mul_le T k q)
      (NNReal.coe_nonneg _))

/-- Power-law singular value upper bound for `rlOp κ hκ` on `L2UnitInterval`:
for every `0 < κ`, there exists `C > 0` such that
`(rlOp κ hκ).singularValue n ≤ C * (n + 1) ^ (-κ)` for all `n : ℕ`. -/
theorem singularValue_rlOp_upper {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((rlOp κ hκ).singularValue n : ℝ) ≤ C * ((n : ℝ) + 1) ^ (-κ) := by
  let m : ℕ := Nat.ceil κ
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hκ
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let r : ℝ := κ / (m : ℝ)
  have hr_pos : 0 < r := div_pos hκ hm_real
  have hr_le : r ≤ 1 := (div_le_one hm_real).mpr (Nat.le_ceil κ)
  obtain ⟨C_r, hC_r, hbound_r⟩ := singularValue_rlOp_upper_of_le_one hr_pos hr_le
  have hrl_eq : (rlOp r hr_pos ^ m : L2UnitInterval →L[ℝ] L2UnitInterval) = rlOp κ hκ := by
    rw [rlOp_pow_nat hr_pos m hm_pos]
    congr 1
    exact mul_div_cancel₀ κ hm_real.ne'
  let C : ℝ := C_r ^ m * (m : ℝ) ^ κ
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun n ↦ ?_⟩
  let q : ℕ := n / m
  have hmq : m * q ≤ n := Nat.mul_div_le n m
  have hanti : ((rlOp κ hκ).singularValue n : ℝ) ≤ ((rlOp κ hκ).singularValue (m * q) : ℝ) :=
    NNReal.coe_le_coe.mpr ((rlOp κ hκ).antitone_singularValue hmq)
  have hpow_le : ((rlOp κ hκ).singularValue (m * q) : ℝ) ≤ (C_r * ((q : ℝ) + 1) ^ (-r)) ^ m := by
    rw [← hrl_eq]
    exact (singularValue_pow_mul_le (rlOp r hr_pos) m q).trans
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hbound_r q) m)
  have hpow_eq : (C_r * ((q : ℝ) + 1) ^ (-r)) ^ m = C_r ^ m * ((q : ℝ) + 1) ^ (-κ) := by
    rw [mul_pow, ← Real.rpow_natCast (((q : ℝ) + 1) ^ (-r)) m,
      ← Real.rpow_mul (by positivity)]
    congr 2
    dsimp only [r]
    field_simp [hm_real.ne']
  have hn_lt : n + 1 ≤ m * (q + 1) := Nat.lt_mul_div_succ n hm_pos
  have hq_le : ((n : ℝ) + 1) / (m : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hm_real]
    exact_mod_cast (by linarith : n + 1 ≤ (q + 1) * m)
  have hrpow_q : ((q : ℝ) + 1) ^ (-κ) ≤ (m : ℝ) ^ κ * ((n : ℝ) + 1) ^ (-κ) := by
    have h1 : ((q : ℝ) + 1) ^ (-κ) ≤ (((n : ℝ) + 1) / (m : ℝ)) ^ (-κ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq_le (by linarith)
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_mul hm_real.le (-1 : ℝ) (-κ)] at h1
    simpa [mul_comm] using h1
  calc ((rlOp κ hκ).singularValue n : ℝ)
      ≤ ((rlOp κ hκ).singularValue (m * q) : ℝ) := hanti
    _ ≤ C_r ^ m * ((q : ℝ) + 1) ^ (-κ) := hpow_le.trans_eq hpow_eq
    _ ≤ C_r ^ m * ((m : ℝ) ^ κ * ((n : ℝ) + 1) ^ (-κ)) :=
        mul_le_mul_of_nonneg_left hrpow_q (by positivity)
    _ = C * ((n : ℝ) + 1) ^ (-κ) := by ring

end SingularValueUpper

end MeasureTheory
