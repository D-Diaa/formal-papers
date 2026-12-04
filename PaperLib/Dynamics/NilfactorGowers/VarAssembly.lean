module

public import PaperLib.Dynamics.NilfactorGowers.ShortStepBounds
public import PaperLib.Dynamics.NilfactorGowers.VarBlockSplit

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Variational Assembly Lemmas for Dyadic Shells and Short-Variation Levels

This module packages reusable $\ell^p(\alpha)$ assembly inequalities for oscillation,
$\lambda$-jump counting, $2$-variation on intervals and tails, and short-variation level square
functions `shortLevelSq`:

1. Subadditivity and $V^2$ / $\ell^1$ domination for `oscillationFunctional` and
   $\lambda \cdot N_\lambda^{1/2}$.
2. Interval-support reduction (`rVariationSeminorm_two_of_support_Icc_le`) and clamped
   Rademacher–Menshov $\ell^p$ bounds (`eLpNorm_rVar_two_Icc_of_strictMono_le`).
3. Tail-indicator reduction (`eLpNorm_oscillation_of_tail_zero_le`,
   `eLpNorm_jump_sqrt_of_tail_zero_le`) reducing `if K₁ ≤ k then F k else 0` on $\{k \ge K_0\}$
   to $F$ on $\{k \ge K_1\}$ plus $\|F(K_1)\|_{\ell^p}$.
4. Subadditivity, geometric-series summation, and pointwise error-sum bounds for `shortLevelSq`.
-/

@[expose] public section

open MeasureTheory Set Filter Finset
open MeasureTheory.VariationalTransfer MeasureTheory.ShortStepBounds MeasureTheory.VarBlockSplit
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.VarAssembly

/-! ### 1. Pointwise & $\ell^p$ Oscillation, Jump, and $V^2$ Helpers -/

private lemma eLpNorm_add_ennreal_le {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (u v : α → ℝ≥0∞) :
    eLpNorm (fun x ↦ u x + v x) p Measure.count ≤
      eLpNorm u p Measure.count + eLpNorm v p Measure.count :=
  eLpNorm_add_le (f := u) (g := v) hp

private lemma eLpNorm_const_mul_ennreal {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (c : ℝ≥0∞) (u : α → ℝ≥0∞) :
    eLpNorm (fun x ↦ c * u x) p Measure.count = c * eLpNorm u p Measure.count := by
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (measurable_of_countable _).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (measurable_of_countable _).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  rw [lintegral_count, lintegral_count]
  have hpow : ∀ x : α, (c * u x) ^ p.toReal = c ^ p.toReal * u x ^ p.toReal :=
    fun x ↦ ENNReal.mul_rpow_of_nonneg c (u x) hpr0.le
  simp_rw [hpow]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]

private lemma eLpNorm_ofReal_norm_eq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : ℝ≥0∞) (f : α → ℂ) :
    eLpNorm (fun x ↦ ENNReal.ofReal ‖f x‖) p Measure.count = eLpNorm f p Measure.count := by
  simp_rw [ofReal_norm]
  exact eLpNorm_eNorm f (measurable_of_countable f).aestronglyMeasurable

private lemma eLpNorm_ofReal_nonneg_eq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : ℝ≥0∞) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    eLpNorm (fun x ↦ ENNReal.ofReal (f x)) p Measure.count = eLpNorm f p Measure.count := by
  have h : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ‖f x‖ₑ := by
    ext x; rw [← ofReal_norm, Real.norm_of_nonneg (hf x)]
  rw [h]
  exact eLpNorm_eNorm f (measurable_of_countable f).aestronglyMeasurable

private lemma ennreal_sqrt_add_le (a b : ℝ≥0∞) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  have hsq : a + b ≤ (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, add_sq, ← ENNReal.rpow_two, ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
    rw [add_assoc]
    exact add_le_add_right le_add_self a
  exact (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num)

private lemma ennreal_sqrt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ (1 / 2 : ℝ) ≤ ∑ i ∈ s, f i ^ (1 / 2 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ennreal_sqrt_add_le _ _).trans (add_le_add le_rfl ih)

private lemma ennreal_sqrt_tsum_le {ι : Type*} (f : ι → ℝ≥0∞) :
    (∑' i, f i) ^ (1 / 2 : ℝ) ≤ ∑' i, f i ^ (1 / 2 : ℝ) := by
  have hsq : ∑' i, f i ≤ (∑' i, f i ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have h1 : (∑ i ∈ s, f i) ^ (1 / 2 : ℝ) ≤ ∑' i, f i ^ (1 / 2 : ℝ) :=
      (ennreal_sqrt_sum_le s f).trans (sum_le_tsum s)
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
  exact (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num)

private lemma finset_sum_union_le {ι : Type*} [DecidableEq ι] (s t : Finset ι) (g : ι → ℝ≥0∞) :
    ∑ j ∈ s ∪ t, g j ≤ (∑ j ∈ s, g j) + ∑ j ∈ t, g j := by
  rw [← Finset.sum_union_inter]
  exact le_self_add

private lemma toENNReal_mono_enat {a b : ℕ∞} (h : a ≤ b) : a.toENNReal ≤ b.toENNReal := by
  cases b with
  | top => simp
  | coe m =>
    cases a with
    | top => exact absurd h (by simp)
    | coe n => simpa using Nat.cast_le (α := ℝ≥0∞).mpr (Nat.cast_le.mp h)

/-- Subadditivity of `eLpNorm` for `oscillationFunctional`. -/
theorem eLpNorm_oscillation_add_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (Idx : Set ℕ) (J : ℕ)
    (seq : Fin (J + 1) → ℕ) (A B : ℕ → α → ℂ) :
    eLpNorm (oscillationFunctional Idx J seq (fun k x ↦ A k x + B k x)) p Measure.count ≤
      eLpNorm (oscillationFunctional Idx J seq A) p Measure.count +
      eLpNorm (oscillationFunctional Idx J seq B) p Measure.count := by
  refine (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable
    (g := fun x ↦ oscillationFunctional Idx J seq A x + oscillationFunctional Idx J seq B x)
    fun x ↦ ?_).trans (eLpNorm_add_ennreal_le hp _ _)
  rw [eNorm_eq_self, eNorm_eq_self, oscillationFunctional_apply, oscillationFunctional_apply,
    oscillationFunctional_apply]
  exact oscillationOperator_add_le Idx J seq (fun k ↦ A k x) (fun k ↦ B k x)

/-- Subadditivity of `eLpNorm` for `λ * N_λ^{1/2}`. -/
theorem eLpNorm_jump_sqrt_add_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (Idx : Set ℕ)
    {lam : ℝ} (hlam : 0 < lam) (A B : ℕ → α → ℂ) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (fun k x ↦ A k x + B k x) x).toENNReal ^ (1 / 2 : ℝ))
        p Measure.count ≤
      2 * eLpNorm (fun x ↦ ENNReal.ofReal (lam / 2) *
        (jumpCountingFunctional Idx (lam / 2) A x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count +
      2 * eLpNorm (fun x ↦ ENNReal.ofReal (lam / 2) *
        (jumpCountingFunctional Idx (lam / 2) B x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hlam2 : 0 < lam / 2 := half_pos hlam
  have hptw : ∀ x : α, ENNReal.ofReal lam *
      (jumpCountingFunctional Idx lam (fun k x ↦ A k x + B k x) x).toENNReal ^ (1 / 2 : ℝ) ≤
      2 * (ENNReal.ofReal (lam / 2) *
        (jumpCountingFunctional Idx (lam / 2) A x).toENNReal ^ (1 / 2 : ℝ)) +
      2 * (ENNReal.ofReal (lam / 2) *
        (jumpCountingFunctional Idx (lam / 2) B x).toENNReal ^ (1 / 2 : ℝ)) := fun x ↦ by
    have hadd := jumpCountingFunction_add_le Idx hlam2 (fun k ↦ A k x) (fun k ↦ B k x)
    rw [mul_div_cancel₀ lam two_ne_zero] at hadd
    have hto : (jumpCountingFunctional Idx lam (fun k x ↦ A k x + B k x) x).toENNReal ≤
        (jumpCountingFunctional Idx (lam / 2) A x).toENNReal +
        (jumpCountingFunctional Idx (lam / 2) B x).toENNReal := by
      rw [jumpCountingFunctional_apply, jumpCountingFunctional_apply, jumpCountingFunctional_apply,
        ← ENat.toENNReal_add]
      exact toENNReal_mono_enat hadd
    have hlam_eq : ENNReal.ofReal lam = 2 * ENNReal.ofReal (lam / 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        mul_div_cancel₀ lam two_ne_zero]
    calc ENNReal.ofReal lam *
            (jumpCountingFunctional Idx lam (fun k x ↦ A k x + B k x) x).toENNReal ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal lam *
            ((jumpCountingFunctional Idx (lam / 2) A x).toENNReal ^ (1 / 2 : ℝ) +
             (jumpCountingFunctional Idx (lam / 2) B x).toENNReal ^ (1 / 2 : ℝ)) := by
          gcongr
          exact (ENNReal.rpow_le_rpow hto (by norm_num)).trans (ennreal_sqrt_add_le _ _)
      _ = _ := by rw [hlam_eq]; ring
  calc eLpNorm (fun x ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional Idx lam (fun k x ↦ A k x + B k x) x).toENNReal ^ (1 / 2 : ℝ))
          p Measure.count
      ≤ eLpNorm (fun x ↦ 2 * (ENNReal.ofReal (lam / 2) *
            (jumpCountingFunctional Idx (lam / 2) A x).toENNReal ^ (1 / 2 : ℝ)) +
          2 * (ENNReal.ofReal (lam / 2) *
            (jumpCountingFunctional Idx (lam / 2) B x).toENNReal ^ (1 / 2 : ℝ))) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using hptw x
    _ ≤ eLpNorm (fun x ↦ 2 * (ENNReal.ofReal (lam / 2) *
            (jumpCountingFunctional Idx (lam / 2) A x).toENNReal ^ (1 / 2 : ℝ))) p Measure.count +
        eLpNorm (fun x ↦ 2 * (ENNReal.ofReal (lam / 2) *
            (jumpCountingFunctional Idx (lam / 2) B x).toENNReal ^ (1 / 2 : ℝ))) p Measure.count :=
        eLpNorm_add_ennreal_le hp _ _
    _ = _ := by
        rw [eLpNorm_const_mul_ennreal hp0 hpt 2, eLpNorm_const_mul_ennreal hp0 hpt 2]

/-- Domination of `oscillationFunctional` in `eLpNorm` by `rVariationSeminorm Idx 2`. -/
theorem eLpNorm_oscillation_le_rVar_two {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (Idx : Set ℕ) (J : ℕ) (seq : Fin (J + 1) → ℕ)
    (hseq : StrictMono seq) (hmem : ∀ j, seq j ∈ Idx) (A : ℕ → α → ℂ) :
    eLpNorm (oscillationFunctional Idx J seq A) p Measure.count ≤
      eLpNorm (fun x ↦ rVariationSeminorm Idx 2 (fun k ↦ A k x)) p Measure.count :=
  eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
    simpa only [eNorm_eq_self, oscillationFunctional_apply] using
      oscillationOperator_le_rVariationSeminorm_two Idx J hseq hmem (fun k ↦ A k x)

/-- Domination of `λ * N_λ^{1/2}` in `eLpNorm` by `rVariationSeminorm Idx 2`. -/
theorem eLpNorm_jump_sqrt_le_rVar_two {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (Idx : Set ℕ) {lam : ℝ} (hlam : 0 < lam)
    (A : ℕ → α → ℂ) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count ≤
      eLpNorm (fun x ↦ rVariationSeminorm Idx 2 (fun k ↦ A k x)) p Measure.count :=
  eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
    simpa only [eNorm_eq_self, jumpCountingFunctional_apply] using
      jump_sqrt_le_rVariationSeminorm_two Idx hlam (fun k ↦ A k x)

/-- Bounding `rVariationSeminorm Idx 2` in `eLpNorm` by `2 * ∑_{k ∈ Idx} ‖A k‖_p`. -/
theorem eLpNorm_rVar_two_le_two_tsum {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (Idx : Set ℕ) (A : ℕ → α → ℂ) :
    eLpNorm (fun x ↦ rVariationSeminorm Idx 2 (fun k ↦ A k x)) p Measure.count ≤
      2 * ∑' k : ℕ, @ite ℝ≥0∞ (k ∈ Idx) (Classical.propDecidable _)
        (eLpNorm (A k) p Measure.count) 0 := by
  classical
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hptw : ∀ x : α, rVariationSeminorm Idx 2 (fun k ↦ A k x) ≤
      2 * ∑' k : ℕ, if k ∈ Idx then ENNReal.ofReal ‖A k x‖ else 0 := fun x ↦ by
    calc rVariationSeminorm Idx 2 (fun k ↦ A k x)
        ≤ rVariationSeminorm Idx 1 (fun k ↦ A k x) :=
          rVariationSeminorm_mono_exp Idx zero_lt_one (by norm_num) (fun k ↦ A k x)
      _ ≤ 2 * (∑' k : ℕ, if k ∈ Idx then ENNReal.ofReal ‖A k x‖ ^ (1 : ℝ) else 0) ^ (1 / 1 : ℝ) :=
          rVariationSeminorm_le_two_mul_lr Idx le_rfl (fun k ↦ A k x)
      _ = 2 * ∑' k : ℕ, if k ∈ Idx then ENNReal.ofReal ‖A k x‖ else 0 := by
          simp
  calc eLpNorm (fun x ↦ rVariationSeminorm Idx 2 (fun k ↦ A k x)) p Measure.count
      ≤ eLpNorm (fun x ↦ 2 * ∑' k : ℕ, if k ∈ Idx then ENNReal.ofReal ‖A k x‖ else 0)
          p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using hptw x
    _ = 2 * eLpNorm (fun x ↦ ∑' k : ℕ, if k ∈ Idx then ENNReal.ofReal ‖A k x‖ else 0)
          p Measure.count := eLpNorm_const_mul_ennreal hp0 hpt 2 _
    _ ≤ 2 * ∑' k : ℕ, eLpNorm (fun x ↦ if k ∈ Idx then ENNReal.ofReal ‖A k x‖ else 0)
          p Measure.count := by gcongr; exact eLpNorm_tsum_le_count hp hpt _
    _ = 2 * ∑' k : ℕ, if k ∈ Idx then eLpNorm (A k) p Measure.count else 0 := by
        congr 1; refine tsum_congr fun k ↦ ?_
        split_ifs
        · exact eLpNorm_ofReal_norm_eq p (A k)
        · simp

/-! ### 2. Interval-Support Reduction and Clamped Rademacher–Menshov Bound -/

private lemma single_diff_le_rVar_Icc {a b m n : ℕ} (hm : m ∈ Set.Icc a b) (hn : n ∈ Set.Icc a b)
    (f : ℕ → ℂ) :
    ENNReal.ofReal ‖f n - f m‖ ≤ rVariationSeminorm (Set.Icc a b) 2 f := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · let s : Fin 2 → ℕ := ![m, n]
    have hs : StrictMono s := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [s]
    have hmem : ∀ i : Fin 2, s i ∈ Set.Icc a b := fun i ↦ by
      fin_cases i <;> simp [s, hm, hn]
    have hle : (∑ j : Fin 1, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) ≤ rVariationSeminorm (Set.Icc a b) 2 f :=
      le_iSup_of_le 1 <| le_iSup_of_le (le_refl 1) <| le_iSup_of_le s <|
        le_iSup_of_le hs <| le_iSup_of_le hmem le_rfl
    rw [Fin.sum_univ_one, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one] at hle
    exact hle
  · simp
  · rw [norm_sub_rev]
    let s : Fin 2 → ℕ := ![n, m]
    have hs : StrictMono s := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [s]
    have hmem : ∀ i : Fin 2, s i ∈ Set.Icc a b := fun i ↦ by
      fin_cases i <;> simp [s, hm, hn]
    have hle : (∑ j : Fin 1, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) ≤ rVariationSeminorm (Set.Icc a b) 2 f :=
      le_iSup_of_le 1 <| le_iSup_of_le (le_refl 1) <| le_iSup_of_le s <|
        le_iSup_of_le hs <| le_iSup_of_le hmem le_rfl
    rw [Fin.sum_univ_one, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one] at hle
    exact hle

/-- If `f : ℕ → ℂ` vanishes outside `[a, b]` (`a ≤ b`), then its `2`-variation on any index set
`Idx` is bounded by `3 * V²([a, b], f) + ‖f a‖ + ‖f b‖`. -/
theorem rVariationSeminorm_two_of_support_Icc_le (Idx : Set ℕ) {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → ℂ) (hsupp : ∀ k, k ∉ Set.Icc a b → f k = 0) :
    rVariationSeminorm Idx 2 f ≤
      3 * rVariationSeminorm (Set.Icc a b) 2 f + ENNReal.ofReal ‖f a‖ + ENNReal.ofReal ‖f b‖ := by
  classical
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun _ ↦ ?_
  let Sin : Finset (Fin K) :=
    Finset.univ.filter fun j ↦ a ≤ s j.castSucc ∧ s j.succ ≤ b
  let Senter : Finset (Fin K) :=
    Finset.univ.filter fun j ↦ s j.castSucc < a ∧ a ≤ s j.succ ∧ s j.succ ≤ b
  let Sleave : Finset (Fin K) :=
    Finset.univ.filter fun j ↦ a ≤ s j.castSucc ∧ s j.castSucc ≤ b ∧ b < s j.succ
  let g : Fin K → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)
  have hcov : ∀ j : Fin K, j ∉ Sin ∪ Senter ∪ Sleave → g j = 0 := fun j hj ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sin, Senter, Sleave,
      not_or] at hj
    have hlt : s j.castSucc < s j.succ := hs (Fin.castSucc_lt_succ)
    have h1 : s j.castSucc ∉ Set.Icc a b := by
      intro hm; rcases le_or_gt (s j.succ) b with hsb | hsb
      · exact hj.1.1 ⟨hm.1, hsb⟩
      · exact hj.2 ⟨hm.1, hm.2, hsb⟩
    have h2 : s j.succ ∉ Set.Icc a b := by
      intro hm; rcases lt_or_ge (s j.castSucc) a with hsa | hsa
      · exact hj.1.2 ⟨hsa, hm.1, hm.2⟩
      · exact hj.1.1 ⟨hsa, hm.2⟩
    simp [g, hsupp _ h1, hsupp _ h2]
  have hsum_le : ∑ j : Fin K, g j ≤
      (∑ j ∈ Sin, g j) + (∑ j ∈ Senter, g j) + (∑ j ∈ Sleave, g j) := by
    calc ∑ j : Fin K, g j
        = ∑ j ∈ Sin ∪ Senter ∪ Sleave, g j :=
          (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hcov j hj).symm
      _ ≤ (∑ j ∈ Sin ∪ Senter, g j) + ∑ j ∈ Sleave, g j :=
          finset_sum_union_le (Sin ∪ Senter) Sleave g
      _ ≤ (∑ j ∈ Sin, g j) + (∑ j ∈ Senter, g j) + ∑ j ∈ Sleave, g j :=
          add_le_add (finset_sum_union_le Sin Senter g) le_rfl
  have hSin_bd : (∑ j ∈ Sin, g j) ^ (1 / 2 : ℝ) ≤ rVariationSeminorm (Set.Icc a b) 2 f := by
    by_cases hne : Sin.Nonempty
    · let jmin := Sin.min' hne
      let jmax := Sin.max' hne
      have hjle : jmin.1 ≤ jmax.1 := Sin.min'_le jmax (Sin.max'_mem hne)
      have hjmax_lt : jmax.1 < K := jmax.2
      let M : ℕ := jmax.1 - jmin.1 + 1
      let t : Fin (M + 1) → ℕ := fun i ↦ s ⟨jmin.1 + i.1, by dsimp only [M]; omega⟩
      have ht_mono : StrictMono t := fun i₁ i₂ hi ↦ hs (Fin.mk_lt_mk.mpr (by omega))
      have ht_mem : ∀ i : Fin (M + 1), t i ∈ Set.Icc a b := fun i ↦ by
        have hmin_in := (Finset.mem_filter.mp (Sin.min'_mem hne)).2
        have hmax_in := (Finset.mem_filter.mp (Sin.max'_mem hne)).2
        have hi_le : i.1 ≤ M := Nat.le_of_lt_succ i.2
        have hlo : s jmin.castSucc ≤ t i := hs.monotone (Fin.mk_le_mk.mpr (by omega))
        have hhi : t i ≤ s jmax.succ := by
          have hv : jmin.1 + i.1 ≤ jmax.succ.1 := by
            rw [Fin.val_succ]; dsimp only [M] at hi_le; omega
          exact hs.monotone (Fin.mk_le_mk.mpr hv)
        exact ⟨hmin_in.1.trans hlo, hhi.trans hmax_in.2⟩
      have hsub_sum : ∑ j ∈ Sin, g j ≤
          ∑ i : Fin M, ENNReal.ofReal ‖f (t i.succ) - f (t i.castSucc)‖ ^ (2 : ℝ) := by
        let emb : Fin M → Fin K := fun i ↦ ⟨jmin.1 + i.1, by dsimp only [M]; omega⟩
        have hinj : Function.Injective emb := fun i₁ i₂ h ↦
          Fin.ext (by have hv := congrArg Fin.val h; dsimp only [emb] at hv; omega)
        have hsub : Sin ⊆ Finset.univ.image emb := fun j hj ↦ by
          have h1 : jmin.1 ≤ j.1 := Sin.min'_le j hj
          have h2 : j.1 ≤ jmax.1 := Sin.le_max' j hj
          exact Finset.mem_image.mpr
            ⟨⟨j.1 - jmin.1, by dsimp only [M]; omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp only [emb]; omega)⟩
        calc ∑ j ∈ Sin, g j
            ≤ ∑ j ∈ Finset.univ.image emb, g j :=
              Finset.sum_le_sum_of_subset hsub
          _ = ∑ i : Fin M, g (emb i) :=
              Finset.sum_image fun _ _ _ _ h ↦ hinj h
          _ = ∑ i : Fin M, ENNReal.ofReal ‖f (t i.succ) - f (t i.castSucc)‖ ^ (2 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have he1 : (emb i).succ = ⟨jmin.1 + i.succ.1, by dsimp only [M]; omega⟩ :=
                Fin.ext (by dsimp only [emb, Fin.val_succ]; omega)
              have he2 : (emb i).castSucc = ⟨jmin.1 + i.castSucc.1, by dsimp only [M]; omega⟩ :=
                Fin.ext (by dsimp only [emb, Fin.val_castSucc])
              dsimp only [g, t]
              rw [he1, he2]
      refine (ENNReal.rpow_le_rpow hsub_sum (by norm_num)).trans ?_
      exact le_iSup_of_le M <| le_iSup_of_le (by dsimp only [M]; omega) <| le_iSup_of_le t <|
        le_iSup_of_le ht_mono <| le_iSup_of_le ht_mem le_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hSenter_card : Senter.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : s j₁.succ ≤ s j₂.castSucc := hs.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
      omega
    · have : s j₂.succ ≤ s j₁.castSucc := hs.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
      omega
  have hSleave_card : Sleave.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : s j₁.succ ≤ s j₂.castSucc := hs.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
      omega
    · have : s j₂.succ ≤ s j₁.castSucc := hs.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
      omega
  have hSenter_bd : (∑ j ∈ Senter, g j) ^ (1 / 2 : ℝ) ≤
      rVariationSeminorm (Set.Icc a b) 2 f + ENNReal.ofReal ‖f a‖ := by
    rcases Senter.eq_empty_or_nonempty with hempty | ⟨j₀, hmem⟩
    · rw [hempty]; simp
    · have heq : Senter = {j₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hmem, fun j hj ↦ Finset.card_le_one.mp hSenter_card j hj j₀ hmem⟩
      have hj₀ := (Finset.mem_filter.mp hmem).2
      rw [heq, Finset.sum_singleton]
      dsimp only [g]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
        hsupp (s j₀.castSucc) (fun h ↦ by have := h.1; omega), sub_zero]
      have htri : ‖f (s j₀.succ)‖ ≤ ‖f (s j₀.succ) - f a‖ + ‖f a‖ := by
        simpa [sub_add_cancel] using norm_add_le (f (s j₀.succ) - f a) (f a)
      calc ENNReal.ofReal ‖f (s j₀.succ)‖
          ≤ ENNReal.ofReal ‖f (s j₀.succ) - f a‖ + ENNReal.ofReal ‖f a‖ := by
            rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal htri
        _ ≤ rVariationSeminorm (Set.Icc a b) 2 f + ENNReal.ofReal ‖f a‖ :=
            add_le_add (single_diff_le_rVar_Icc ⟨le_rfl, hab⟩ ⟨hj₀.2.1, hj₀.2.2⟩ f) le_rfl
  have hSleave_bd : (∑ j ∈ Sleave, g j) ^ (1 / 2 : ℝ) ≤
      rVariationSeminorm (Set.Icc a b) 2 f + ENNReal.ofReal ‖f b‖ := by
    rcases Sleave.eq_empty_or_nonempty with hempty | ⟨j₀, hmem⟩
    · rw [hempty]; simp
    · have heq : Sleave = {j₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hmem, fun j hj ↦ Finset.card_le_one.mp hSleave_card j hj j₀ hmem⟩
      have hj₀ := (Finset.mem_filter.mp hmem).2
      rw [heq, Finset.sum_singleton]
      dsimp only [g]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
        hsupp (s j₀.succ) (fun h ↦ by have := h.2; omega), zero_sub, norm_neg]
      have htri : ‖f (s j₀.castSucc)‖ ≤ ‖f b - f (s j₀.castSucc)‖ + ‖f b‖ := by
        have hsub : f (s j₀.castSucc) = f b - (f b - f (s j₀.castSucc)) := by ring
        calc ‖f (s j₀.castSucc)‖ = ‖f b - (f b - f (s j₀.castSucc))‖ := congrArg norm hsub
          _ ≤ ‖f b‖ + ‖f b - f (s j₀.castSucc)‖ := norm_sub_le _ _
          _ = ‖f b - f (s j₀.castSucc)‖ + ‖f b‖ := add_comm _ _
      calc ENNReal.ofReal ‖f (s j₀.castSucc)‖
          ≤ ENNReal.ofReal ‖f b - f (s j₀.castSucc)‖ + ENNReal.ofReal ‖f b‖ := by
            rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal htri
        _ ≤ rVariationSeminorm (Set.Icc a b) 2 f + ENNReal.ofReal ‖f b‖ :=
            add_le_add (single_diff_le_rVar_Icc ⟨hj₀.1, hj₀.2.1⟩ ⟨hab, le_rfl⟩ f) le_rfl
  calc (∑ j : Fin K, g j) ^ (1 / 2 : ℝ)
      ≤ ((∑ j ∈ Sin, g j) + (∑ j ∈ Senter, g j) + (∑ j ∈ Sleave, g j)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsum_le (by norm_num)
    _ ≤ (∑ j ∈ Sin, g j) ^ (1 / 2 : ℝ) + (∑ j ∈ Senter, g j) ^ (1 / 2 : ℝ) +
          (∑ j ∈ Sleave, g j) ^ (1 / 2 : ℝ) :=
        (ennreal_sqrt_add_le _ _).trans (add_le_add (ennreal_sqrt_add_le _ _) le_rfl)
    _ ≤ rVariationSeminorm (Set.Icc a b) 2 f +
          (rVariationSeminorm (Set.Icc a b) 2 f + ENNReal.ofReal ‖f a‖) +
          (rVariationSeminorm (Set.Icc a b) 2 f + ENNReal.ofReal ‖f b‖) :=
        add_le_add (add_le_add hSin_bd hSenter_bd) hSleave_bd
    _ = 3 * rVariationSeminorm (Set.Icc a b) 2 f + ENNReal.ofReal ‖f a‖ + ENNReal.ofReal ‖f b‖ := by
        ring

/-- Clamped Rademacher–Menshov `eLpNorm` bound on `[a, b]` with `b - a ≤ 2 ^ L`: reduces
`eLpNorm (V²([a, b]))` to `2 * (L + 1)` times a uniform square-function bound along strictly
monotone chains in `[a, b]`. -/
theorem eLpNorm_rVar_two_Icc_of_strictMono_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {a b L : ℕ} (hab : a ≤ b) (hL : b - a ≤ 2 ^ L)
    (A : ℕ → α → ℂ) {B E : ℝ≥0∞}
    (hchain : ∀ (M : ℕ) (ks : Fin (M + 1) → ℕ), StrictMono ks → (∀ i, a ≤ ks i ∧ ks i ≤ b) →
      eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M, ‖A (ks m.succ) x - A (ks m.castSucc) x‖ ^ 2))
        p Measure.count ≤ B * E) :
    eLpNorm (fun x ↦ rVariationSeminorm (Set.Icc a b) 2 (fun k ↦ A k x)) p Measure.count ≤
      2 * ((L + 1 : ℕ) : ℝ≥0∞) * B * E := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  obtain ⟨M, ks, hmono, hmem, hrm⟩ := exists_rVariationSeminorm_two_Icc_strictMono_levels hab hL
  have hsq_eq : ∀ (l : Fin (L + 1)) (x : α),
      (∑ m : Fin (M l), ENNReal.ofReal ‖A (ks l m.succ) x - A (ks l m.castSucc) x‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ m : Fin (M l),
        ‖A (ks l m.succ) x - A (ks l m.castSucc) x‖ ^ 2)) := fun l x ↦ by
    have hnn : ∀ m : Fin (M l), 0 ≤ ‖A (ks l m.succ) x - A (ks l m.castSucc) x‖ ^ 2 :=
      fun _ ↦ sq_nonneg _
    have hsum : ∑ m : Fin (M l),
          ENNReal.ofReal ‖A (ks l m.succ) x - A (ks l m.castSucc) x‖ ^ (2 : ℝ) =
        ENNReal.ofReal (∑ m : Fin (M l),
          ‖A (ks l m.succ) x - A (ks l m.castSucc) x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hnn m]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hsum, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun m _ ↦ hnn m)
      (by norm_num)]
  calc eLpNorm (fun x ↦ rVariationSeminorm (Set.Icc a b) 2 (fun k ↦ A k x)) p Measure.count
      ≤ eLpNorm (fun x ↦ 2 * ∑ l : Fin (L + 1),
          ENNReal.ofReal (Real.sqrt (∑ m : Fin (M l),
            ‖A (ks l m.succ) x - A (ks l m.castSucc) x‖ ^ 2))) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self, hsq_eq] using hrm (fun k ↦ A k x)
    _ = 2 * eLpNorm (fun x ↦ ∑ l : Fin (L + 1),
          ENNReal.ofReal (Real.sqrt (∑ m : Fin (M l),
            ‖A (ks l m.succ) x - A (ks l m.castSucc) x‖ ^ 2))) p Measure.count :=
        eLpNorm_const_mul_ennreal hp0 hpt 2 _
    _ ≤ 2 * ∑ l : Fin (L + 1),
          eLpNorm (fun x ↦ ENNReal.ofReal (Real.sqrt (∑ m : Fin (M l),
            ‖A (ks l m.succ) x - A (ks l m.castSucc) x‖ ^ 2))) p Measure.count := by
        gcongr
        exact eLpNorm_finset_sum_ennreal_le_count hp _ _
    _ ≤ 2 * ∑ _l : Fin (L + 1), B * E := by
        gcongr with l _
        rw [eLpNorm_ofReal_nonneg_eq p fun _ ↦ Real.sqrt_nonneg _]
        exact hchain (M l) (ks l) (hmono l) (hmem l)
    _ = 2 * ((L + 1 : ℕ) : ℝ≥0∞) * B * E := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-! ### 3. Tail-Indicator Reduction (`if K₁ ≤ k then F k else 0`) -/

private lemma rVariationSeminorm_two_step_le (Idx : Set ℕ) (K₁ : ℕ) (c : ℂ) :
    rVariationSeminorm Idx 2 (fun k ↦ if K₁ ≤ k then c else 0) ≤ ENNReal.ofReal ‖c‖ := by
  classical
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun _ ↦ ?_
  let Scross : Finset (Fin K) :=
    Finset.univ.filter fun j ↦ s j.castSucc < K₁ ∧ K₁ ≤ s j.succ
  have hzero : ∀ j : Fin K, j ∉ Scross →
      ENNReal.ofReal ‖(if K₁ ≤ s j.succ then c else 0) -
        (if K₁ ≤ s j.castSucc then c else 0)‖ ^ (2 : ℝ) = 0 := fun j hj ↦ by
    simp only [Scross, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hj
    have hlt : s j.castSucc < s j.succ := hs Fin.castSucc_lt_succ
    by_cases h1 : K₁ ≤ s j.castSucc
    · have h2 : K₁ ≤ s j.succ := h1.trans hlt.le
      simp [h1, h2]
    · have h2 : ¬ K₁ ≤ s j.succ := not_le.mpr (hj (lt_of_not_ge h1))
      simp [h1, h2]
  have hcard : Scross.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : s j₁.succ ≤ s j₂.castSucc := hs.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
      omega
    · have : s j₂.succ ≤ s j₁.castSucc := hs.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
      omega
  rw [← Finset.sum_subset (Finset.subset_univ Scross) fun j _ hj ↦ hzero j hj]
  rcases Scross.eq_empty_or_nonempty with hempty | ⟨j₀, hmem⟩
  · rw [hempty]; simp
  · have heq : Scross = {j₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hmem, fun j hj ↦ Finset.card_le_one.mp hcard j hj j₀ hmem⟩
    have hj₀ := (Finset.mem_filter.mp hmem).2
    rw [heq, Finset.sum_singleton]
    simp only [hj₀.2, not_le.mpr hj₀.1, ↓reduceIte, sub_zero, ← ENNReal.rpow_mul]
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

private lemma oscillationOperator_sub_const (Idx : Set ℕ) (J : ℕ) (seq : Fin (J + 1) → ℕ)
    (a : ℕ → ℂ) (c : ℂ) :
    oscillationOperator Idx J seq (fun k ↦ a k - c) = oscillationOperator Idx J seq a := by
  rw [oscillationOperator_def, oscillationOperator_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine iSup_congr fun m ↦ iSup_congr fun _ ↦ ?_
  rw [sub_sub_sub_cancel_right]

private lemma jumpCountingFunction_sub_const (Idx : Set ℕ) (lam : ℝ) (a : ℕ → ℂ) (c : ℂ) :
    jumpCountingFunction Idx lam (fun k ↦ a k - c) = jumpCountingFunction Idx lam a := by
  have heq : ∀ J s t,
      IsJumpChain Idx lam (fun k ↦ a k - c) J s t ↔ IsJumpChain Idx lam a J s t := fun J s t ↦ by
    simp only [isJumpChain_def, sub_sub_sub_cancel_right]
  rw [jumpCountingFunction_def, jumpCountingFunction_def]
  exact iSup_congr fun J ↦ iSup_congr fun _ ↦ iSup_congr fun s ↦ iSup_congr fun t ↦
    iSup_congr_Prop (heq J s t) fun _ ↦ rfl

/-- Reduction of `oscillationFunctional` for the tail-truncated sequence
`if K₁ ≤ k then F k else 0` on `{k | K₀ ≤ k}` (`K₀ ≤ K₁`) to `{k | K₁ ≤ k}` plus `‖F K₁‖_p`. -/
theorem eLpNorm_oscillation_of_tail_zero_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) {K₀ K₁ : ℕ} (F : ℕ → α → ℂ)
    {C_hi E : ℝ≥0∞}
    (hhi : ∀ (J' : ℕ), 1 ≤ J' → ∀ (seq' : Fin (J' + 1) → ℕ),
      StrictMono seq' → (∀ j, K₁ ≤ seq' j) →
      eLpNorm (oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' F) p Measure.count ≤ C_hi * E)
    (J : ℕ) (seq : Fin (J + 1) → ℕ) (hseq : StrictMono seq) (hge : ∀ j, K₀ ≤ seq j) :
    eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J seq
        (fun k x ↦ if K₁ ≤ k then F k x else 0)) p Measure.count ≤
      C_hi * E + eLpNorm (F K₁) p Measure.count := by
  obtain ⟨J', seq', hJ', hseq', hge', hmax⟩ :=
    exists_oscillationOperator_max_le (k₀ := K₀) (K₁ := K₁) J seq hseq
  have hptw : ∀ x : α,
      oscillationFunctional {k : ℕ | K₀ ≤ k} J seq
        (fun k x ↦ if K₁ ≤ k then F k x else 0) x ≤
      oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' F x + ENNReal.ofReal ‖F K₁ x‖ := fun x ↦ by
    have hsplit : (fun k ↦ if K₁ ≤ k then F k x else 0) =
        (fun k ↦ F (max k K₁) x - F K₁ x) + (fun k ↦ if K₁ ≤ k then F K₁ x else 0) := by
      ext k; simp only [Pi.add_apply]
      split_ifs with h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right (le_of_not_ge h), sub_self, zero_add]
    rw [oscillationFunctional_apply, hsplit]
    calc oscillationOperator {k : ℕ | K₀ ≤ k} J seq
            ((fun k ↦ F (max k K₁) x - F K₁ x) + (fun k ↦ if K₁ ≤ k then F K₁ x else 0))
        ≤ oscillationOperator {k : ℕ | K₀ ≤ k} J seq (fun k ↦ F (max k K₁) x - F K₁ x) +
          oscillationOperator {k : ℕ | K₀ ≤ k} J seq (fun k ↦ if K₁ ≤ k then F K₁ x else 0) :=
          oscillationOperator_add_le _ J seq _ _
      _ = oscillationOperator {k : ℕ | K₀ ≤ k} J seq (fun k ↦ F (max k K₁) x) +
          oscillationOperator {k : ℕ | K₀ ≤ k} J seq (fun k ↦ if K₁ ≤ k then F K₁ x else 0) := by
          rw [oscillationOperator_sub_const]
      _ ≤ oscillationOperator {k : ℕ | K₁ ≤ k} J' seq' (fun k ↦ F k x) +
          rVariationSeminorm {k : ℕ | K₀ ≤ k} 2 (fun k ↦ if K₁ ≤ k then F K₁ x else 0) :=
          add_le_add (hmax (fun k ↦ F k x))
            (oscillationOperator_le_rVariationSeminorm_two _ J hseq hge _)
      _ ≤ oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' F x + ENNReal.ofReal ‖F K₁ x‖ := by
          rw [oscillationFunctional_apply]
          exact add_le_add le_rfl (rVariationSeminorm_two_step_le _ K₁ (F K₁ x))
  calc eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J seq
          (fun k x ↦ if K₁ ≤ k then F k x else 0)) p Measure.count
      ≤ eLpNorm (fun x ↦ oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' F x +
          ENNReal.ofReal ‖F K₁ x‖) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using hptw x
    _ ≤ eLpNorm (oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' F) p Measure.count +
        eLpNorm (fun x ↦ ENNReal.ofReal ‖F K₁ x‖) p Measure.count :=
        eLpNorm_add_ennreal_le hp _ _
    _ ≤ C_hi * E + eLpNorm (F K₁) p Measure.count := by
        rw [eLpNorm_ofReal_norm_eq p (F K₁)]
        exact add_le_add (hhi J' hJ' seq' hseq' hge') le_rfl

/-- Reduction of `λ * N_λ^{1/2}` for the tail-truncated sequence `if K₁ ≤ k then F k else 0`
on `{k | K₀ ≤ k}` to `{k | K₁ ≤ k}` plus `‖F K₁‖_p`. -/
theorem eLpNorm_jump_sqrt_of_tail_zero_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {K₀ K₁ : ℕ} (F : ℕ → α → ℂ) {C_hi E : ℝ≥0∞}
    (hhi : ∀ lam : ℝ, 0 < lam →
      eLpNorm (fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional {k : ℕ | K₁ ≤ k} lam F x).toENNReal ^ (1 / 2 : ℝ))
        p Measure.count ≤ C_hi * E)
    {lam : ℝ} (hlam : 0 < lam) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional {k : ℕ | K₀ ≤ k} lam
          (fun k x ↦ if K₁ ≤ k then F k x else 0) x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count ≤
      2 * C_hi * E + 2 * eLpNorm (F K₁) p Measure.count := by
  have hlam2 : 0 < lam / 2 := half_pos hlam
  have hsplit : (fun k x ↦ if K₁ ≤ k then F k x else 0) =
      fun k x ↦ (F (max k K₁) x - F K₁ x) + (if K₁ ≤ k then F K₁ x else 0) := by
    ext k x; split_ifs with h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right (le_of_not_ge h), sub_self, zero_add]
  rw [hsplit]
  refine (eLpNorm_jump_sqrt_add_le hp hpt _ hlam _ _).trans ?_
  have h1 : eLpNorm (fun x ↦ ENNReal.ofReal (lam / 2) *
        (jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2)
          (fun k x ↦ F (max k K₁) x - F K₁ x) x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count ≤
      C_hi * E := by
    refine (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable
      (g := fun x ↦ ENNReal.ofReal (lam / 2) *
        (jumpCountingFunctional {k : ℕ | K₁ ≤ k} (lam / 2) F x).toENNReal ^ (1 / 2 : ℝ))
      fun x ↦ ?_).trans (hhi (lam / 2) hlam2)
    rw [eNorm_eq_self, eNorm_eq_self, jumpCountingFunctional_apply, jumpCountingFunctional_apply,
      jumpCountingFunction_sub_const]
    gcongr
    exact jumpCountingFunction_max_le hlam2.le (fun k ↦ F k x)
  have h2 : eLpNorm (fun x ↦ ENNReal.ofReal (lam / 2) *
        (jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2)
          (fun k x ↦ if K₁ ≤ k then F K₁ x else 0) x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count ≤
      eLpNorm (F K₁) p Measure.count := by
    refine (eLpNorm_jump_sqrt_le_rVar_two _ hlam2 _).trans ?_
    refine (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable
      (g := fun x ↦ ENNReal.ofReal ‖F K₁ x‖) fun x ↦ ?_).trans
      (eLpNorm_ofReal_norm_eq p (F K₁)).le
    simpa only [eNorm_eq_self] using rVariationSeminorm_two_step_le _ K₁ (F K₁ x)
  calc 2 * eLpNorm (fun x ↦ ENNReal.ofReal (lam / 2) *
          (jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2)
            (fun k x ↦ F (max k K₁) x - F K₁ x) x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count +
        2 * eLpNorm (fun x ↦ ENNReal.ofReal (lam / 2) *
          (jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2)
            (fun k x ↦ if K₁ ≤ k then F K₁ x else 0) x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count
      ≤ 2 * (C_hi * E) + 2 * eLpNorm (F K₁) p Measure.count := by gcongr
    _ = 2 * C_hi * E + 2 * eLpNorm (F K₁) p Measure.count := by ring

/-! ### 4. Assembly Lemmas for `shortLevelSq` -/

private lemma shortScaleLevelSq_add_le {d : ℕ}
    (A B : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (k l : ℕ)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    shortScaleLevelSq (fun N h n ↦ A N h n + B N h n) k l g m ≤
      shortScaleLevelSq A k l g m + shortScaleLevelSq B k l g m := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h21 : (1 : ℝ) ≤ 2 := by norm_num
  have hstep : ∀ j ∈ Finset.range (2 ^ l),
      ENNReal.ofReal ‖(A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m +
          B (2 ^ k + (j + 1) * 2 ^ (k - l)) g m) -
        (A (2 ^ k + j * 2 ^ (k - l)) g m + B (2 ^ k + j * 2 ^ (k - l)) g m)‖ ≤
      ENNReal.ofReal ‖A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
          A (2 ^ k + j * 2 ^ (k - l)) g m‖ +
      ENNReal.ofReal ‖B (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
          B (2 ^ k + j * 2 ^ (k - l)) g m‖ := fun j _ ↦ by
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖(A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m + B (2 ^ k + (j + 1) * 2 ^ (k - l)) g m) -
            (A (2 ^ k + j * 2 ^ (k - l)) g m + B (2 ^ k + j * 2 ^ (k - l)) g m)‖
        = ‖(A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m - A (2 ^ k + j * 2 ^ (k - l)) g m) +
            (B (2 ^ k + (j + 1) * 2 ^ (k - l)) g m - B (2 ^ k + j * 2 ^ (k - l)) g m)‖ := by
          congr 1; ring
      _ ≤ _ := norm_add_le _ _
  calc shortScaleLevelSq (fun N h n ↦ A N h n + B N h n) k l g m
      ≤ (∑ j ∈ Finset.range (2 ^ l),
          (ENNReal.ofReal ‖A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
              A (2 ^ k + j * 2 ^ (k - l)) g m‖ +
            ENNReal.ofReal ‖B (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
              B (2 ^ k + j * 2 ^ (k - l)) g m‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        change (∑ j ∈ Finset.range (2 ^ l), _) ^ (1 / 2 : ℝ) ≤ _
        refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j hj ↦
          ENNReal.rpow_le_rpow (hstep j hj) (by norm_num)) h12
    _ ≤ shortScaleLevelSq A k l g m + shortScaleLevelSq B k l g m :=
        ENNReal.Lp_add_le (Finset.range (2 ^ l)) _ _ h21

private lemma shortLevelSq_add_le {d : ℕ}
    (A B : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (S : Set ℕ) (l : ℕ)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    shortLevelSq (fun N h n ↦ A N h n + B N h n) S l g m ≤
      shortLevelSq A S l g m + shortLevelSq B S l g m := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h21 : (1 : ℝ) ≤ 2 := by norm_num
  have hpt : ∀ k : ℕ, S.indicator (fun k ↦
        shortScaleLevelSq (fun N h n ↦ A N h n + B N h n) k l g m ^ (2 : ℝ)) k ≤
      (S.indicator (fun k ↦ shortScaleLevelSq A k l g m) k +
        S.indicator (fun k ↦ shortScaleLevelSq B k l g m) k) ^ (2 : ℝ) := fun k ↦ by
    by_cases hk : k ∈ S
    · simp only [Set.indicator_of_mem hk]
      exact ENNReal.rpow_le_rpow (shortScaleLevelSq_add_le A B k l g m) (by norm_num)
    · simp [Set.indicator_of_notMem hk]
  have hmink := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure ℕ))
    (f := S.indicator fun k ↦ shortScaleLevelSq A k l g m)
    (g := S.indicator fun k ↦ shortScaleLevelSq B k l g m)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable h21
  simp only [lintegral_count, Pi.add_apply] at hmink
  have hind : ∀ (C : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (k : ℕ),
      (S.indicator (fun k ↦ shortScaleLevelSq C k l g m) k) ^ (2 : ℝ) =
        S.indicator (fun k ↦ shortScaleLevelSq C k l g m ^ (2 : ℝ)) k := fun C k ↦ by
    by_cases hk : k ∈ S <;> simp [hk]
  calc shortLevelSq (fun N h n ↦ A N h n + B N h n) S l g m
      ≤ (∑' k : ℕ, (S.indicator (fun k ↦ shortScaleLevelSq A k l g m) k +
          S.indicator (fun k ↦ shortScaleLevelSq B k l g m) k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum hpt) h12
    _ ≤ (∑' k : ℕ, (S.indicator (fun k ↦ shortScaleLevelSq A k l g m) k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        (∑' k : ℕ, (S.indicator (fun k ↦ shortScaleLevelSq B k l g m) k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        hmink
    _ = shortLevelSq A S l g m + shortLevelSq B S l g m := by
        simp_rw [hind]; rfl

/-- Subadditivity of `eLpNorm` for `shortLevelSq`. -/
theorem eLpNorm_shortLevelSq_add_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A B : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (S : Set ℕ) (l : ℕ)
    (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (shortLevelSq (fun N h n ↦ A N h n + B N h n) S l g) p Measure.count ≤
      eLpNorm (shortLevelSq A S l g) p Measure.count +
      eLpNorm (shortLevelSq B S l g) p Measure.count :=
  (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable
    (g := fun m ↦ shortLevelSq A S l g m + shortLevelSq B S l g m)
    fun m ↦ by simpa only [eNorm_eq_self] using shortLevelSq_add_le A B S l g m).trans
    (eLpNorm_add_ennreal_le hp _ _)

/-- Countable-sum geometric-decay assembly for `shortLevelSq`. -/
theorem eLpNorm_shortLevelSq_tsum_geom_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (S : Set ℕ) (l : ℕ) (hl : ∀ k ∈ S, l ≤ k)
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ))
    (B : ℕ → ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ))
    (g : (Fin d → ℤ) → ℂ)
    (hsum : ∀ k ∈ S, ∀ N ∈ Set.Icc (2 ^ k) (2 ^ (k + 1)), ∀ m : Fin d → ℤ,
      HasSum (fun s ↦ B s N g m) (A N g m))
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) {E : ℝ≥0∞}
    (hB : ∀ s : ℕ, eLpNorm (shortLevelSq (B s) S l g) p Measure.count ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) * E) :
    eLpNorm (shortLevelSq A S l g) p Measure.count ≤
      ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-c))) * E := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h21 : (1 : ℝ) ≤ 2 := by norm_num
  have hptw : ∀ m : Fin d → ℤ, shortLevelSq A S l g m ≤ ∑' s : ℕ, shortLevelSq (B s) S l g m := by
    intro m
    have hstep : ∀ k ∈ S, ∀ j ∈ Finset.range (2 ^ l),
        ENNReal.ofReal ‖A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
            A (2 ^ k + j * 2 ^ (k - l)) g m‖ ≤
          ∑' s : ℕ, ENNReal.ofReal ‖B s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
            B s (2 ^ k + j * 2 ^ (k - l)) g m‖ := fun k hk j hj ↦ by
      have hlk : l ≤ k := hl k hk
      have hjlt : j < 2 ^ l := Finset.mem_range.mp hj
      have hpow : 2 ^ l * 2 ^ (k - l) = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hlk]
      have h2k1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, mul_two]
      have hN1 : 2 ^ k + (j + 1) * 2 ^ (k - l) ∈ Set.Icc (2 ^ k) (2 ^ (k + 1)) :=
        ⟨Nat.le_add_right _ _, by
          rw [h2k1]; exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hjlt).trans_eq hpow) _⟩
      have hN0 : 2 ^ k + j * 2 ^ (k - l) ∈ Set.Icc (2 ^ k) (2 ^ (k + 1)) :=
        ⟨Nat.le_add_right _ _, by
          rw [h2k1]
          exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hjlt.le).trans_eq hpow) _⟩
      have hsub := (hsum k hk _ hN1 m).sub (hsum k hk _ hN0 m)
      by_cases hs : Summable fun s : ℕ ↦
          ‖B s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m - B s (2 ^ k + j * 2 ^ (k - l)) g m‖
      · rw [← hsub.tsum_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
        exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
      · have htop : (∑' s : ℕ, ENNReal.ofReal ‖B s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
            B s (2 ^ k + j * 2 ^ (k - l)) g m‖) = ⊤ := by
          by_contra hne
          exact hs ((ENNReal.summable_toReal hne).congr fun s ↦
            ENNReal.toReal_ofReal (norm_nonneg _))
        rw [htop]; exact le_top
    have hscale : ∀ k ∈ S, shortScaleLevelSq A k l g m ≤
        ∑' s : ℕ, shortScaleLevelSq (B s) k l g m := fun k hk ↦ by
      have hmink_j := TauCeti.lintegral_Lp_lintegral_le
        (μ := (Measure.count : Measure (Fin (2 ^ l))))
        (ν := (Measure.count : Measure ℕ))
        (f := fun (j : Fin (2 ^ l)) (s : ℕ) ↦
          ENNReal.ofReal ‖B s (2 ^ k + (j.1 + 1) * 2 ^ (k - l)) g m -
            B s (2 ^ k + j.1 * 2 ^ (k - l)) g m‖)
        (measurable_of_countable _).aemeasurable h21
      simp only [lintegral_count, tsum_fintype] at hmink_j
      have hL : (∑ x : Fin (2 ^ l),
            (∑' s : ℕ, ENNReal.ofReal ‖B s (2 ^ k + (x.1 + 1) * 2 ^ (k - l)) g m -
              B s (2 ^ k + x.1 * 2 ^ (k - l)) g m‖) ^ (2 : ℝ)) =
          ∑ j ∈ Finset.range (2 ^ l),
            (∑' s : ℕ, ENNReal.ofReal ‖B s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
              B s (2 ^ k + j * 2 ^ (k - l)) g m‖) ^ (2 : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun j ↦ (∑' s : ℕ,
          ENNReal.ofReal ‖B s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
            B s (2 ^ k + j * 2 ^ (k - l)) g m‖) ^ (2 : ℝ)) (2 ^ l)
      have hR : ∀ s : ℕ, (∑ x : Fin (2 ^ l),
            ENNReal.ofReal ‖B s (2 ^ k + (x.1 + 1) * 2 ^ (k - l)) g m -
              B s (2 ^ k + x.1 * 2 ^ (k - l)) g m‖ ^ (2 : ℝ)) =
          ∑ j ∈ Finset.range (2 ^ l),
            ENNReal.ofReal ‖B s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
              B s (2 ^ k + j * 2 ^ (k - l)) g m‖ ^ (2 : ℝ) := fun s ↦
        Fin.sum_univ_eq_sum_range (fun j ↦
          ENNReal.ofReal ‖B s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
            B s (2 ^ k + j * 2 ^ (k - l)) g m‖ ^ (2 : ℝ)) (2 ^ l)
      rw [hL] at hmink_j
      simp_rw [hR] at hmink_j
      calc shortScaleLevelSq A k l g m
          ≤ (∑ j ∈ Finset.range (2 ^ l),
              (∑' s : ℕ, ENNReal.ofReal ‖B s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
                B s (2 ^ k + j * 2 ^ (k - l)) g m‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            change (∑ j ∈ Finset.range (2 ^ l), _) ^ (1 / 2 : ℝ) ≤ _
            exact ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j hj ↦
              ENNReal.rpow_le_rpow (hstep k hk j hj) (by norm_num)) h12
        _ ≤ ∑' s : ℕ, shortScaleLevelSq (B s) k l g m := hmink_j
    have hmink_k := TauCeti.lintegral_Lp_lintegral_le
      (μ := (Measure.count : Measure ℕ)) (ν := (Measure.count : Measure ℕ))
      (f := fun k s ↦ S.indicator (fun k ↦ shortScaleLevelSq (B s) k l g m) k)
      (measurable_of_countable _).aemeasurable h21
    simp only [lintegral_count] at hmink_k
    have hind : ∀ s k, (S.indicator (fun k ↦ shortScaleLevelSq (B s) k l g m) k) ^ (2 : ℝ) =
        S.indicator (fun k ↦ shortScaleLevelSq (B s) k l g m ^ (2 : ℝ)) k := fun s k ↦ by
      by_cases hk : k ∈ S <;> simp [hk]
    calc shortLevelSq A S l g m
        ≤ (∑' k : ℕ, (∑' s : ℕ,
            S.indicator (fun k ↦ shortScaleLevelSq (B s) k l g m) k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          change (∑' k : ℕ, _) ^ (1 / 2 : ℝ) ≤ _
          refine ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦ ?_) h12
          by_cases hk : k ∈ S
          · simp only [Set.indicator_of_mem hk]
            exact ENNReal.rpow_le_rpow (hscale k hk) (by norm_num)
          · simp [Set.indicator_of_notMem hk]
      _ ≤ ∑' s : ℕ, (∑' k : ℕ,
            (S.indicator (fun k ↦ shortScaleLevelSq (B s) k l g m) k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          hmink_k
      _ = ∑' s : ℕ, shortLevelSq (B s) S l g m := by
          refine tsum_congr fun s ↦ ?_; simp_rw [hind]; rfl
  let r : ℝ := (2 : ℝ) ^ (-c)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc)
  have hgeom : ∑' s : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) =
      ENNReal.ofReal (C / (1 - r)) := by
    have hpow : ∀ s : ℕ, C * (2 : ℝ) ^ (-c * (s : ℝ)) = C * r ^ s := fun s ↦ by
      congr 1; dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    simp_rw [hpow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ by positivity)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left C),
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  calc eLpNorm (shortLevelSq A S l g) p Measure.count
      ≤ eLpNorm (fun m ↦ ∑' s : ℕ, shortLevelSq (B s) S l g m) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
          simpa only [eNorm_eq_self] using hptw m
    _ ≤ ∑' s : ℕ, eLpNorm (shortLevelSq (B s) S l g) p Measure.count :=
        eLpNorm_tsum_le_count hp hpt _
    _ ≤ ∑' s : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) * E :=
        tsum_le_tsum hB
    _ = (∑' s : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ)))) * E := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-c))) * E := by rw [hgeom]

/-- Triangle-inequality bound for `shortLevelSq` of an error operator satisfying
`‖A N g‖_p ≤ err k * E` for all `N ∈ [2^k, 2^{k+1}]`. -/
theorem eLpNorm_shortLevelSq_le_tsum_error {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (S : Set ℕ) (l : ℕ) (hl : ∀ k ∈ S, l ≤ k)
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (g : (Fin d → ℤ) → ℂ)
    {err : ℕ → ℝ≥0∞} {E : ℝ≥0∞}
    (herr : ∀ k ∈ S, ∀ N ∈ Set.Icc (2 ^ k) (2 ^ (k + 1)),
      eLpNorm (A N g) p Measure.count ≤ err k * E) :
    eLpNorm (shortLevelSq A S l g) p Measure.count ≤
      2 * ((2 ^ l : ℕ) : ℝ≥0∞) * (∑' k : ℕ, S.indicator err k) * E := by
  classical
  have hptw : ∀ m : Fin d → ℤ, shortLevelSq A S l g m ≤
      ∑' k : ℕ, S.indicator (fun k ↦ shortScaleLevelSq A k l g m) k := fun m ↦ by
    change (∑' k : ℕ, _) ^ (1 / 2 : ℝ) ≤ _
    calc (∑' k : ℕ, S.indicator (fun k ↦ shortScaleLevelSq A k l g m ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ)
        ≤ ∑' k : ℕ, (S.indicator (fun k ↦ shortScaleLevelSq A k l g m ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ) :=
          ennreal_sqrt_tsum_le _
      _ = ∑' k : ℕ, S.indicator (fun k ↦ shortScaleLevelSq A k l g m) k := by
          refine tsum_congr fun k ↦ ?_
          by_cases hk : k ∈ S
          · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, ← ENNReal.rpow_mul,
              mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
          · simp [hk]
  have hscale_bd : ∀ k : ℕ,
      eLpNorm (fun m ↦ S.indicator (fun k ↦ shortScaleLevelSq A k l g m) k) p Measure.count ≤
        2 * ((2 ^ l : ℕ) : ℝ≥0∞) * S.indicator err k * E := fun k ↦ by
    by_cases hk : k ∈ S
    · simp only [Set.indicator_of_mem hk]
      have hlk : l ≤ k := hl k hk
      have hpow : 2 ^ l * 2 ^ (k - l) = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hlk]
      have h2k1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, mul_two]
      have hsc_ptw : ∀ m : Fin d → ℤ, shortScaleLevelSq A k l g m ≤
          ∑ j ∈ Finset.range (2 ^ l),
            (ENNReal.ofReal ‖A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m‖ +
              ENNReal.ofReal ‖A (2 ^ k + j * 2 ^ (k - l)) g m‖) := fun m ↦ by
        change (∑ j ∈ Finset.range (2 ^ l), _) ^ (1 / 2 : ℝ) ≤ _
        refine (ennreal_sqrt_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      calc eLpNorm (fun m ↦ shortScaleLevelSq A k l g m) p Measure.count
          ≤ eLpNorm (fun m ↦ ∑ j ∈ Finset.range (2 ^ l),
              (ENNReal.ofReal ‖A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m‖ +
                ENNReal.ofReal ‖A (2 ^ k + j * 2 ^ (k - l)) g m‖)) p Measure.count :=
            eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
              simpa only [eNorm_eq_self] using hsc_ptw m
        _ ≤ ∑ j ∈ Finset.range (2 ^ l),
              eLpNorm (fun m ↦ ENNReal.ofReal ‖A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m‖ +
                ENNReal.ofReal ‖A (2 ^ k + j * 2 ^ (k - l)) g m‖) p Measure.count :=
            eLpNorm_finset_sum_ennreal_le_count hp _ _
        _ ≤ ∑ j ∈ Finset.range (2 ^ l), (err k * E + err k * E) := by
            refine Finset.sum_le_sum fun j hj ↦ (eLpNorm_add_ennreal_le hp _ _).trans ?_
            have hjlt : j < 2 ^ l := Finset.mem_range.mp hj
            have hN1 : 2 ^ k + (j + 1) * 2 ^ (k - l) ∈ Set.Icc (2 ^ k) (2 ^ (k + 1)) :=
              ⟨Nat.le_add_right _ _, by
                rw [h2k1]
                exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hjlt).trans_eq hpow) _⟩
            have hN0 : 2 ^ k + j * 2 ^ (k - l) ∈ Set.Icc (2 ^ k) (2 ^ (k + 1)) :=
              ⟨Nat.le_add_right _ _, by
                rw [h2k1]
                exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hjlt.le).trans_eq hpow) _⟩
            rw [eLpNorm_ofReal_norm_eq p, eLpNorm_ofReal_norm_eq p]
            exact add_le_add (herr k hk _ hN1) (herr k hk _ hN0)
        _ = 2 * ((2 ^ l : ℕ) : ℝ≥0∞) * err k * E := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · simp [Set.indicator_of_notMem hk]
  calc eLpNorm (shortLevelSq A S l g) p Measure.count
      ≤ eLpNorm (fun m ↦ ∑' k : ℕ, S.indicator (fun k ↦ shortScaleLevelSq A k l g m) k)
          p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
          simpa only [eNorm_eq_self] using hptw m
    _ ≤ ∑' k : ℕ, eLpNorm (fun m ↦ S.indicator (fun k ↦ shortScaleLevelSq A k l g m) k)
          p Measure.count := eLpNorm_tsum_le_count hp hpt _
    _ ≤ ∑' k : ℕ, 2 * ((2 ^ l : ℕ) : ℝ≥0∞) * S.indicator err k * E :=
        tsum_le_tsum hscale_bd
    _ = 2 * ((2 ^ l : ℕ) : ℝ≥0∞) * (∑' k : ℕ, S.indicator err k) * E := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

end MeasureTheory.VarAssembly
