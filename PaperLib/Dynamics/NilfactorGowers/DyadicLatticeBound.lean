module

public import PaperLib.Dynamics.NilfactorGowers.MajorArcShells

import PaperLib.Dynamics.NilfactorGowers.ContPolySquare
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic-Scale Oscillation and Jump-Counting $\ell^p(\mathbb{Z}^d)$ Bounds

This module proves `exists_arithAvg_dyadic_oscillation_jump_le`: for every $d \ge 1$,
`isPrime : Bool`, $1 < p < \infty$, and $k_0 \in \mathbb{N}$, the dyadic-scale arithmetic
averages `arithAvg d isPrime (2 ^ k) g` satisfy uniform $\ell^p(\mathbb{Z}^d)$ oscillation and
$\lambda N_\lambda^{1/2}$ jump-counting bounds on finitely supported inputs `g : (Fin d → ℤ) → ℂ`.

The proof decomposes `arithAvg d isPrime (2 ^ k) g` via
`MajorArcShells.exists_majorArc_shell_params` into:
1. Low scales $k < K_{\mathrm{hi}}$, controlled directly by the finite $\ell^1$ sum of norms.
2. High scales $k \ge K_{\mathrm{hi}}$, split into the minor-arc remainder `minorArcRem` (controlled
   in $V^2$ by $\sum_{k \ge K_{\mathrm{hi}}} k^{-2}$) and the active major-arc shells `shellMajorA`.
3. Each shell $s$ split into:
   - Intermediate scales $a_s \le k < K_{\mathrm{sw}}(s)$: controlled in $V^2$ via clamped
     Rademacher–Menshov (`VarAssembly.eLpNorm_rVar_two_Icc_of_strictMono_le`), Hilbert-valued
     Ionescu–Wainger, and `exists_contPolyMult_dyadic_diff_smoothBump_sq_le`.
   - High scales $k \ge K_{\mathrm{sw}}(s)$: controlled via
     `VarAssembly.eLpNorm_oscillation_of_tail_zero_le`,
     `VarAssembly.eLpNorm_jump_sqrt_of_tail_zero_le`, and
     `PeriodicShellModel.exists_eLpNorm_periodicPoly_dyadic_osc_jump_le`.
   - Approximation error $A - C$: controlled in $V^2$ by
     $2^{-c_s s} \sum_{k \ge K_{\mathrm{hi}}} k^{-2}$.
4. Exponentially decaying shell bounds are summed over $s \in \mathbb{N}$ via Minkowski for
   oscillation and dyadic threshold splitting $\lambda_s = \lambda(1-r)r^s$ for jump counting.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory
open MeasureTheory.VariationalTransfer MeasureTheory.ShortStepBounds MeasureTheory.VarAssembly
open MeasureTheory.ContPolyCurve MeasureTheory.GaussSampling
open MeasureTheory.MajorArcApprox MeasureTheory.IonescuWainger MeasureTheory.PolyArcBridge
open MeasureTheory.ArcParams MeasureTheory.PeriodicShellModel MeasureTheory.MajorArcShells
open MeasureTheory.LatticeTransference MeasureTheory.DiscDensity
open PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.DyadicLatticeBound

public section

/-! ### 1. Elementary Helpers for Multi-Frequency Subtraction and Countable Sums -/

private lemma multiFreqMult_sub_of_supp {d : ℕ} (Θ : Finset (Fin d → ℚ))
    {m₁ m₂ : (Fin d → ℝ) → ℂ}
    (hsupp₁ : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → m₁ ξ = 0)
    (hsupp₂ : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → m₂ ξ = 0)
    (ξ : Fin d → ℝ) :
    multiFreqMult Θ (fun η ↦ m₁ η - m₂ η) ξ = multiFreqMult Θ m₁ ξ - multiFreqMult Θ m₂ ξ := by
  change (∑ θ ∈ Θ, periodize 1 (fun η ↦ m₁ η - m₂ η) (fun i ↦ ξ i - (θ i : ℝ))) =
    (∑ θ ∈ Θ, periodize 1 m₁ (fun i ↦ ξ i - (θ i : ℝ))) -
      ∑ θ ∈ Θ, periodize 1 m₂ (fun i ↦ ξ i - (θ i : ℝ))
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun θ _ ↦ periodize_sub_of_supp zero_lt_one hsupp₁ hsupp₂ _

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

private lemma ennreal_sqrt_add_le (a b : ℝ≥0∞) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  have hsq : a + b ≤ (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, add_sq, ← ENNReal.rpow_two, ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
    rw [add_assoc]
    exact add_le_add_right le_add_self a
  exact (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num)

private lemma ennreal_sqrt_tsum_le {ι : Type*} (f : ι → ℝ≥0∞) :
    (∑' i, f i) ^ (1 / 2 : ℝ) ≤ ∑' i, f i ^ (1 / 2 : ℝ) := by
  have hsum : ∀ s : Finset ι, (∑ i ∈ s, f i) ^ (1 / 2 : ℝ) ≤ ∑ i ∈ s, f i ^ (1 / 2 : ℝ) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ennreal_sqrt_add_le _ _).trans (add_le_add le_rfl ih)
  have hsq : ∑' i, f i ≤ (∑' i, f i ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have h1 : (∑ i ∈ s, f i) ^ (1 / 2 : ℝ) ≤ ∑' i, f i ^ (1 / 2 : ℝ) :=
      (hsum s).trans (sum_le_tsum s)
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
  exact (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num)

private lemma toENNReal_mono_enat {a b : ℕ∞} (h : a ≤ b) : a.toENNReal ≤ b.toENNReal := by
  cases b with
  | top => simp
  | coe m =>
    cases a with
    | top => exact absurd h (by simp)
    | coe n => simpa using Nat.cast_le (α := ℝ≥0∞).mpr (Nat.cast_le.mp h)

private lemma natCast_le_toENNReal {n : ℕ} {x : ℕ∞} (h : (n : ℕ∞) ≤ x) :
    (n : ℝ≥0∞) ≤ x.toENNReal := by
  have := toENNReal_mono_enat h
  simpa using this

private lemma finset_sum_diff_range {α : Type*} {Idx : Set ℕ} {F : ℕ → α → ℂ}
    {F_s : ℕ → ℕ → α → ℂ} {S_k : ℕ → ℕ}
    (hF_sum : ∀ k ∈ Idx, ∀ x, F k x = ∑ s ∈ Finset.range (S_k k), F_s s k x)
    (hF_zero : ∀ k ∈ Idx, ∀ s, S_k k ≤ s → ∀ x, F_s s k x = 0)
    {k₁ k₂ M : ℕ} (hk₁ : k₁ ∈ Idx) (hk₂ : k₂ ∈ Idx)
    (hM₁ : S_k k₁ ≤ M) (hM₂ : S_k k₂ ≤ M) (x : α) :
    F k₁ x - F k₂ x = ∑ s ∈ Finset.range M, (F_s s k₁ x - F_s s k₂ x) := by
  have h1 : F k₁ x = ∑ s ∈ Finset.range M, F_s s k₁ x := by
    rw [hF_sum k₁ hk₁ x]
    exact Finset.sum_subset (Finset.range_mono hM₁) fun s _ hs ↦
      hF_zero k₁ hk₁ s (not_lt.mp (by simpa [Finset.mem_range] using hs)) x
  have h2 : F k₂ x = ∑ s ∈ Finset.range M, F_s s k₂ x := by
    rw [hF_sum k₂ hk₂ x]
    exact Finset.sum_subset (Finset.range_mono hM₂) fun s _ hs ↦
      hF_zero k₂ hk₂ s (not_lt.mp (by simpa [Finset.mem_range] using hs)) x
  rw [h1, h2, Finset.sum_sub_distrib]

/-- Countable-sum geometric-decay assembly for `oscillationFunctional`. -/
private lemma eLpNorm_oscillation_tsum_geom_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (Idx : Set ℕ) (J : ℕ) (seq : Fin (J + 1) → ℕ) (hmem : ∀ j, seq j ∈ Idx)
    (F : ℕ → α → ℂ) (F_s : ℕ → ℕ → α → ℂ) (S_k : ℕ → ℕ)
    (hF_sum : ∀ k ∈ Idx, ∀ x, F k x = ∑ s ∈ Finset.range (S_k k), F_s s k x)
    (hF_zero : ∀ k ∈ Idx, ∀ s, S_k k ≤ s → ∀ x, F_s s k x = 0)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) {E : ℝ≥0∞}
    (hF_s : ∀ s : ℕ, eLpNorm (oscillationFunctional Idx J seq (F_s s)) p Measure.count ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) * E) :
    eLpNorm (oscillationFunctional Idx J seq F) p Measure.count ≤
      ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-c))) * E := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h20 : (0 : ℝ) ≤ 2 := by norm_num
  have h21 : (1 : ℝ) ≤ 2 := by norm_num
  have hptw : ∀ x : α, oscillationFunctional Idx J seq F x ≤
      ∑' s : ℕ, oscillationFunctional Idx J seq (F_s s) x := fun x ↦ by
    let u : ℕ → Fin J → ℝ≥0∞ := fun s j ↦
      ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖F_s s N x - F_s s (seq j.castSucc) x‖
    have hsq : ∀ (s : ℕ) (j : Fin J),
        (u s j) ^ (2 : ℝ) =
          ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
            ENNReal.ofReal ‖F_s s N x - F_s s (seq j.castSucc) x‖ ^ (2 : ℝ) := fun s j ↦ by
      apply le_antisymm
      · set M := ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
            ENNReal.ofReal ‖F_s s N x - F_s s (seq j.castSucc) x‖ ^ (2 : ℝ)
        have hle : u s j ≤ M ^ (1 / 2 : ℝ) := by
          refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
          have h1 : ENNReal.ofReal ‖F_s s N x - F_s s (seq j.castSucc) x‖ ^ (2 : ℝ) ≤ M :=
            le_iSup_of_le N <| le_iSup_of_le hN le_rfl
          calc ENNReal.ofReal ‖F_s s N x - F_s s (seq j.castSucc) x‖
              = (ENNReal.ofReal ‖F_s s N x - F_s s (seq j.castSucc) x‖ ^ (2 : ℝ)) ^
                  (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
            _ ≤ M ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 h12
        calc (u s j) ^ (2 : ℝ) ≤ (M ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle h20
          _ = M := by rw [← ENNReal.rpow_mul]; norm_num
      · refine iSup_le fun N ↦ iSup_le fun hN ↦ ENNReal.rpow_le_rpow ?_ h20
        exact le_iSup_of_le N <| le_iSup_of_le hN le_rfl
    have hterm : ∀ j : Fin J,
        (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
          ENNReal.ofReal ‖F N x - F (seq j.castSucc) x‖ ^ (2 : ℝ)) ≤
        (∑' s : ℕ, u s j) ^ (2 : ℝ) := fun j ↦ by
      refine iSup_le fun N ↦ iSup_le fun hN ↦ ENNReal.rpow_le_rpow ?_ h20
      let M := max (S_k N) (S_k (seq j.castSucc))
      have hdiff := finset_sum_diff_range hF_sum hF_zero hN.2.2 (hmem j.castSucc)
        (le_max_left _ _) (le_max_right _ _) x
      calc ENNReal.ofReal ‖F N x - F (seq j.castSucc) x‖
          ≤ ENNReal.ofReal (∑ s ∈ Finset.range M, ‖F_s s N x - F_s s (seq j.castSucc) x‖) := by
            rw [hdiff]; exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
        _ = ∑ s ∈ Finset.range M, ENNReal.ofReal ‖F_s s N x - F_s s (seq j.castSucc) x‖ :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
        _ ≤ ∑ s ∈ Finset.range M, u s j :=
            Finset.sum_le_sum fun s _ ↦ le_iSup_of_le N <| le_iSup_of_le hN le_rfl
        _ ≤ ∑' s : ℕ, u s j := sum_le_tsum _
    have hmink := TauCeti.lintegral_Lp_lintegral_le
      (μ := (Measure.count : Measure (Fin J))) (ν := (Measure.count : Measure ℕ))
      (f := fun j s ↦ u s j) (measurable_of_countable _).aemeasurable h21
    simp only [lintegral_count, tsum_fintype] at hmink
    rw [oscillationFunctional_apply, oscillationOperator_def]
    calc (∑ j : Fin J, ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
            ENNReal.ofReal ‖F N x - F (seq j.castSucc) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (∑ j : Fin J, (∑' s : ℕ, u s j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ hterm j) h12
      _ ≤ ∑' s : ℕ, (∑ j : Fin J, (u s j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hmink
      _ = ∑' s : ℕ, oscillationFunctional Idx J seq (F_s s) x := by
          refine tsum_congr fun s ↦ ?_
          rw [oscillationFunctional_apply, oscillationOperator_def]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ hsq s j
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
  calc eLpNorm (oscillationFunctional Idx J seq F) p Measure.count
      ≤ eLpNorm (fun x ↦ ∑' s : ℕ, oscillationFunctional Idx J seq (F_s s) x) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using hptw x
    _ ≤ ∑' s : ℕ, eLpNorm (oscillationFunctional Idx J seq (F_s s)) p Measure.count :=
        eLpNorm_tsum_le_count hp hpt _
    _ ≤ ∑' s : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) * E := tsum_le_tsum hF_s
    _ = (∑' s : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ)))) * E := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-c))) * E := by rw [hgeom]

/-- Countable-sum geometric-decay assembly for `λ * N_λ^{1/2}` via dyadic threshold splitting
`λ_s = λ * (1 - r) * r ^ s` with `r = 2 ^ (-(c / 2))`. -/
private lemma eLpNorm_jump_sqrt_tsum_geom_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (Idx : Set ℕ) {lam : ℝ} (hlam : 0 < lam)
    (F : ℕ → α → ℂ) (F_s : ℕ → ℕ → α → ℂ) (S_k : ℕ → ℕ)
    (hF_sum : ∀ k ∈ Idx, ∀ x, F k x = ∑ s ∈ Finset.range (S_k k), F_s s k x)
    (hF_zero : ∀ k ∈ Idx, ∀ s, S_k k ≤ s → ∀ x, F_s s k x = 0)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) {E : ℝ≥0∞}
    (hF_s : ∀ s : ℕ, ∀ lam' : ℝ, 0 < lam' →
      eLpNorm (fun x ↦ ENNReal.ofReal lam' *
        (jumpCountingFunctional Idx lam' (F_s s) x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) * E) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
      (jumpCountingFunctional Idx lam F x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count ≤
      ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-(c / 2))) ^ 2) * E := by
  classical
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  let r : ℝ := (2 : ℝ) ^ (-(c / 2))
  have hr_pos : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  let lam_s : ℕ → ℝ := fun u ↦ lam * (1 - r) * r ^ u
  have hlam_s_pos : ∀ u : ℕ, 0 < lam_s u := fun u ↦ by dsimp only [lam_s]; positivity
  have hsum_lam : ∀ M : ℕ, ∑ u ∈ Finset.range M, lam_s u ≤ lam := fun M ↦ by
    have heq : ∑ u ∈ Finset.range M, lam_s u = lam * (1 - r ^ M) := by
      calc ∑ u ∈ Finset.range M, lam * (1 - r) * r ^ u
          = lam * (1 - r) * ∑ u ∈ Finset.range M, r ^ u := by rw [Finset.mul_sum]
        _ = lam * (1 - r) * ((r ^ M - 1) / (r - 1)) := by rw [geom_sum_eq hr1.ne]
        _ = lam * (1 - r ^ M) := by
            have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
            field_simp [hne]; ring
    rw [heq]
    have hnn : 0 ≤ r ^ M := by positivity
    nlinarith
  have hptw_N : ∀ x : α,
      (jumpCountingFunctional Idx lam F x).toENNReal ≤
        ∑' u : ℕ, (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal := fun x ↦ by
    set R : ℝ≥0∞ := ∑' u : ℕ, (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal
    have hchain : ∀ (J : ℕ), 1 ≤ J → ∀ (s t : Fin J → ℕ),
        IsJumpChain Idx lam (fun k ↦ F k x) J s t → (J : ℝ≥0∞) ≤ R := by
      intro J hJ s t hc_chain
      let M : ℕ := Finset.univ.sup fun j : Fin J ↦ max (S_k (s j)) (S_k (t j))
      let B : ℕ → Finset (Fin J) := fun u ↦
        Finset.univ.filter fun j ↦ lam_s u < ‖F_s u (t j) x - F_s u (s j) x‖
      have hcov : ∀ j : Fin J, ∃ u ∈ Finset.range M, j ∈ B u := fun j ↦ by
        by_contra hall; push Not at hall
        have hM_le : max (S_k (s j)) (S_k (t j)) ≤ M :=
          Finset.le_sup (f := fun i : Fin J ↦ max (S_k (s i)) (S_k (t i))) (Finset.mem_univ j)
        have hdiff := finset_sum_diff_range hF_sum hF_zero (hc_chain.1 j).2 (hc_chain.1 j).1
          ((le_max_right _ _).trans hM_le) ((le_max_left _ _).trans hM_le) x
        have hle_j : ‖F (t j) x - F (s j) x‖ ≤ lam := by
          calc ‖F (t j) x - F (s j) x‖
              ≤ ∑ u ∈ Finset.range M, ‖F_s u (t j) x - F_s u (s j) x‖ := by
                rw [hdiff]; exact norm_sum_le _ _
            _ ≤ ∑ u ∈ Finset.range M, lam_s u :=
                Finset.sum_le_sum fun u hu ↦
                  not_lt.mp (by simpa [B] using hall u hu)
            _ ≤ lam := hsum_lam M
        linarith [hc_chain.2.2.2 j]
      have hcard : J ≤ ∑ u ∈ Finset.range M, (B u).card := by
        calc J = (Finset.univ : Finset (Fin J)).card := by simp
          _ ≤ ((Finset.range M).biUnion B).card := Finset.card_le_card fun j _ ↦
              Finset.mem_biUnion.mpr (hcov j)
          _ ≤ ∑ u ∈ Finset.range M, (B u).card := Finset.card_biUnion_le
      have hB_le : ∀ u : ℕ, ((B u).card : ℝ≥0∞) ≤
          (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal := fun u ↦ by
        refine natCast_le_toENNReal ?_
        rw [jumpCountingFunctional_apply]
        rcases Nat.eq_zero_or_pos (B u).card with h0 | hpos
        · simp [h0]
        · let e : Fin (B u).card ≃o B u := (B u).orderIsoOfFin rfl
          let s' : Fin (B u).card → ℕ := fun i ↦ s (e i).1
          let t' : Fin (B u).card → ℕ := fun i ↦ t (e i).1
          have hc' : IsJumpChain Idx (lam_s u) (fun k ↦ F_s u k x) (B u).card s' t' :=
            ⟨fun i ↦ hc_chain.1 (e i).1, fun i ↦ hc_chain.2.1 (e i).1,
              fun i j hij ↦ hc_chain.2.2.1 (e i).1 (e j).1 (e.strictMono hij),
              fun i ↦ (Finset.mem_filter.mp (e i).2).2⟩
          rw [jumpCountingFunction_def]
          exact le_iSup_of_le (B u).card <| le_iSup_of_le hpos <| le_iSup_of_le s' <|
            le_iSup_of_le t' <| le_iSup_of_le hc' le_rfl
      calc (J : ℝ≥0∞) ≤ ((∑ u ∈ Finset.range M, (B u).card : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hcard
        _ = ∑ u ∈ Finset.range M, ((B u).card : ℝ≥0∞) := by push_cast; rfl
        _ ≤ ∑ u ∈ Finset.range M, (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal :=
            Finset.sum_le_sum fun u _ ↦ hB_le u
        _ ≤ R := sum_le_tsum _
    rw [jumpCountingFunctional_apply]
    rcases eq_or_ne (jumpCountingFunction Idx lam (fun k ↦ F k x)) ⊤ with htop | hne
    · rw [htop, ENat.toENNReal_top]
      by_contra hlt
      have hfin : R ≠ ⊤ := fun h ↦ hlt (by simp [h])
      obtain ⟨N, hN⟩ := exists_nat_gt R.toReal
      have hltN : (N : ℕ∞) < jumpCountingFunction Idx lam (fun k ↦ F k x) := by
        rw [htop]; exact ENat.natCast_lt_top N
      rw [jumpCountingFunction_def] at hltN
      simp only [lt_iSup_iff] at hltN
      obtain ⟨J, hJ, s, t, hc_ch, hNJ⟩ := hltN
      have hleR : (N : ℝ≥0∞) ≤ R :=
        (Nat.cast_le.mpr (Nat.cast_lt.mp hNJ).le).trans (hchain J hJ s t hc_ch)
      have hle_real := ENNReal.toReal_mono hfin hleR
      rw [ENNReal.toReal_natCast] at hle_real
      linarith
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hm, ENat.toENNReal_coe]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · have hltm : ((m - 1 : ℕ) : ℕ∞) < jumpCountingFunction Idx lam (fun k ↦ F k x) := by
          rw [← hm]; exact Nat.cast_lt.mpr (Nat.sub_lt hm_pos zero_lt_one)
        rw [jumpCountingFunction_def] at hltm
        simp only [lt_iSup_iff] at hltm
        obtain ⟨J, hJ, s, t, hc_ch, hmJ⟩ := hltm
        have hmleJ : m ≤ J := by have := Nat.cast_lt.mp hmJ; omega
        exact (Nat.cast_le.mpr hmleJ).trans (hchain J hJ s t hc_ch)
  have hptw : ∀ x : α,
      ENNReal.ofReal lam * (jumpCountingFunctional Idx lam F x).toENNReal ^ (1 / 2 : ℝ) ≤
        ∑' u : ℕ, ENNReal.ofReal (1 / ((1 - r) * r ^ u)) *
          (ENNReal.ofReal (lam_s u) *
            (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal ^ (1 / 2 : ℝ)) := fun x ↦ by
    calc ENNReal.ofReal lam * (jumpCountingFunctional Idx lam F x).toENNReal ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal lam *
            (∑' u : ℕ, (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal) ^
              (1 / 2 : ℝ) := by gcongr; exact hptw_N x
      _ ≤ ENNReal.ofReal lam *
            ∑' u : ℕ, (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal ^
              (1 / 2 : ℝ) := by gcongr; exact ennreal_sqrt_tsum_le _
      _ = ∑' u : ℕ, ENNReal.ofReal lam *
            (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal ^ (1 / 2 : ℝ) := by
          rw [ENNReal.tsum_mul_left]
      _ = ∑' u : ℕ, ENNReal.ofReal (1 / ((1 - r) * r ^ u)) *
            (ENNReal.ofReal (lam_s u) *
              (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal ^ (1 / 2 : ℝ)) := by
          refine tsum_congr fun u ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          dsimp only [lam_s]
          have hne : (1 - r) * r ^ u ≠ 0 := by positivity
          field_simp [hne]
  have hgeom : ∑' u : ℕ, ENNReal.ofReal (1 / ((1 - r) * r ^ u)) *
        ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (u : ℝ))) =
      ENNReal.ofReal (C / (1 - r) ^ 2) := by
    have hterm : ∀ u : ℕ, ENNReal.ofReal (1 / ((1 - r) * r ^ u)) *
          ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (u : ℝ))) =
        ENNReal.ofReal ((C / (1 - r)) * r ^ u) := fun u ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h2r : (2 : ℝ) ^ (-c * (u : ℝ)) = r ^ u * r ^ u := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
        congr 1; ring
      rw [h2r]
      have hru : r ^ u ≠ 0 := by positivity
      field_simp [h1mr_pos.ne', hru]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun u ↦ by positivity)
        ((summable_geometric_of_lt_one hr_pos.le hr1).mul_left (C / (1 - r))),
      tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr1]
    congr 1; field_simp [h1mr_pos.ne']
  calc eLpNorm (fun x ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional Idx lam F x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count
      ≤ eLpNorm (fun x ↦ ∑' u : ℕ, ENNReal.ofReal (1 / ((1 - r) * r ^ u)) *
          (ENNReal.ofReal (lam_s u) *
            (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal ^ (1 / 2 : ℝ)))
          p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using hptw x
    _ ≤ ∑' u : ℕ, eLpNorm (fun x ↦ ENNReal.ofReal (1 / ((1 - r) * r ^ u)) *
          (ENNReal.ofReal (lam_s u) *
            (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal ^ (1 / 2 : ℝ)))
          p Measure.count := eLpNorm_tsum_le_count hp hpt _
    _ = ∑' u : ℕ, ENNReal.ofReal (1 / ((1 - r) * r ^ u)) *
          eLpNorm (fun x ↦ ENNReal.ofReal (lam_s u) *
            (jumpCountingFunctional Idx (lam_s u) (F_s u) x).toENNReal ^ (1 / 2 : ℝ))
            p Measure.count :=
        tsum_congr fun u ↦ eLpNorm_const_mul_ennreal hp0 hpt _ _
    _ ≤ ∑' u : ℕ, ENNReal.ofReal (1 / ((1 - r) * r ^ u)) *
          (ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (u : ℝ))) * E) :=
        tsum_le_tsum fun u ↦ mul_le_mul_right (hF_s u (lam_s u) (hlam_s_pos u)) _
    _ = (∑' u : ℕ, ENNReal.ofReal (1 / ((1 - r) * r ^ u)) *
          ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (u : ℝ)))) * E := by
        simp_rw [← mul_assoc]; exact ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-(c / 2))) ^ 2) * E := by rw [hgeom]

/-! ### 2. Main Dyadic-Scale Oscillation and Jump-Counting Bound on `ℤ^d` -/

/-- **Main dyadic-scale $\ell^p(\mathbb{Z}^d)$ oscillation and jump-counting theorem**:
for any $d \ge 1$, `isPrime : Bool`, $1 < p < \infty$, and lower cutoff $k_0 \in \mathbb{N}$,
the dyadic arithmetic averages `arithAvg d isPrime (2 ^ k) g` satisfy uniform oscillation and
$\lambda N_\lambda^{1/2}$ jump-counting bounds on finitely supported inputs `g`. -/
theorem exists_arithAvg_dyadic_oscillation_jump_le (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) (k₀ : ℕ) :
    ∃ C : ℝ≥0, ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      (∀ (J : ℕ) (seq : Fin (J + 1) → ℕ), StrictMono seq → (∀ j, k₀ ≤ seq j) →
        eLpNorm (oscillationFunctional {k : ℕ | k₀ ≤ k} J seq
          (fun k ↦ arithAvg d isPrime (2 ^ k) g)) p Measure.count ≤
          (C : ℝ≥0∞) * eLpNorm g p Measure.count) ∧
      (∀ lam : ℝ, 0 < lam →
        eLpNorm (fun m ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional {k : ℕ | k₀ ≤ k} lam
            (fun k ↦ arithAvg d isPrime (2 ^ k) g) m).toENNReal ^ (1 / 2 : ℝ))
          p Measure.count ≤ (C : ℝ≥0∞) * eLpNorm g p Measure.count) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨M, K_init, K_dom, C_K, C_K0, ρ, C_r, c_s, c_G, C_err, C_G, C_single, C_iw, q₀, q₁,
    hM2, hK_init2, hρ, hMρ, hC_r, hc_s, hc_G, hC_err, hC_G, hC_single,
    hq₀, hq₀₁, hq₁, hProp1, hProp2, hProp3, hProp4, hProp5,
    hErr_min, hErr_AC_rs, hErr_AC_rbig⟩ :=
    exists_majorArc_shell_params d hd isPrime hp hpt (B_err := 2) le_rfl
  have hM1 : 1 ≤ M := by omega
  obtain ⟨C_avg, hC_avg, hAvg_bd⟩ := exists_eLpNorm_arithAvg_le isPrime
  have hq₀t : q₀ ≠ ⊤ := (lt_of_le_of_lt hq₀₁ (lt_top_iff_ne_top.mpr hq₁)).ne
  obtain ⟨C_band0, hC_band0⟩ := exists_contPolyMult_dyadic_diff_smoothBump_sq_le hd hq₀ hq₀t
  obtain ⟨C_band1, hC_band1⟩ :=
    exists_contPolyMult_dyadic_diff_smoothBump_sq_le hd (lt_of_lt_of_le hq₀ hq₀₁) hq₁
  let C_band : ℝ≥0 := max C_band0 C_band1
  obtain ⟨C_per, hC_per⟩ := exists_eLpNorm_periodicPoly_dyadic_osc_jump_le hd hp hpt
  obtain ⟨C_poly, hC_poly, hpoly_bd⟩ :=
    exists_poly_mul_two_pow_neg_le (α := c_G / 2) (by positivity) 1
  -- High-scale threshold `K_hi` and per-shell switching scales `a_sh s ≤ K_sw s`
  let K_hi : ℕ := max k₀ K_init
  have hk₀_le_Khi : k₀ ≤ K_hi := le_max_left _ _
  have hKinit_le_Khi : K_init ≤ K_hi := le_max_right _ _
  have hKhi_ge2 : 2 ≤ K_hi := hK_init2.trans hKinit_le_Khi
  have hKhi_ge1 : 1 ≤ K_hi := by omega
  let K_sw : ℕ → ℕ := fun s ↦ max K_hi (shellBigScale K_init K_dom C_K s)
  let a_sh : ℕ → ℕ := fun s ↦ max K_hi (shellStart M s)
  have ha_le_Ksw : ∀ s : ℕ, a_sh s ≤ K_sw s := fun s ↦
    max_le_max_left K_hi (hProp1 s).2.1
  have hKsw_le_pow : ∀ s : ℕ, K_sw s ≤ 2 ^ (K_hi + C_K0 + 2 * s) := fun s ↦ by
    refine max_le ?_ ?_
    · exact Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (hProp1 s).2.2.1.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
  -- Global decay exponent and constants
  let c_dec : ℝ := min (c_G / 2) c_s
  have hc_dec : 0 < c_dec := lt_min (by positivity) hc_s
  let C_mid : ℝ := 6 * ((K_hi + C_K0 + 2 : ℕ) : ℝ) * C_poly * ((C_iw * C_band : ℝ≥0) : ℝ) * C_G +
    2 * C_single
  have hC_mid_nn : 0 ≤ C_mid := by dsimp only [C_mid]; positivity
  let C_hi_sh : ℝ := 2 * (C_per : ℝ) * C_G + 2 * C_single
  have hC_hi_sh_nn : 0 ≤ C_hi_sh := by dsimp only [C_hi_sh]; positivity
  let C_err_sh : ℝ := 4 * C_err
  have hC_err_sh_nn : 0 ≤ C_err_sh := by dsimp only [C_err_sh]; positivity
  let C_sh : ℝ := 4 * C_mid + 4 * C_hi_sh + 2 * C_err_sh
  have hC_sh_nn : 0 ≤ C_sh := by dsimp only [C_sh]; positivity
  let r_osc : ℝ := (2 : ℝ) ^ (-c_dec)
  let r_jmp : ℝ := (2 : ℝ) ^ (-(c_dec / 2))
  have hr_osc_lt1 : r_osc < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr_jmp_lt1 : r_jmp < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_low : ℝ := 2 * (K_hi : ℝ) * C_avg
  let C_min_tot : ℝ := 4 * C_err
  let C_sh_osc : ℝ := C_sh / (1 - r_osc)
  let C_sh_jmp : ℝ := C_sh / (1 - r_jmp) ^ 2
  have hC_sh_osc_nn : 0 ≤ C_sh_osc := div_nonneg hC_sh_nn (sub_pos.mpr hr_osc_lt1).le
  have hC_sh_jmp_nn : 0 ≤ C_sh_jmp := div_nonneg hC_sh_nn (sq_nonneg _)
  let C_tot_r : ℝ :=
    max (C_low + (C_min_tot + C_sh_osc) + C_avg)
      (2 * C_low + 4 * (2 * C_min_tot + 2 * C_sh_jmp) + 4 * C_avg)
  have hC_tot_nn : 0 ≤ C_tot_r := by
    refine le_trans ?_ (le_max_left _ _); dsimp only [C_low, C_min_tot]; positivity
  let C_tot : ℝ≥0 := ⟨C_tot_r, hC_tot_nn⟩
  refine ⟨C_tot, fun g hg ↦ ?_⟩
  have hC_tot_coe : (C_tot : ℝ≥0∞) = ENNReal.ofReal C_tot_r :=
    (ENNReal.ofReal_eq_coe_nnreal hC_tot_nn).symm
  -- Helper: tail sum of `k ^ (-2)` for `k ≥ K_hi`
  have htail2 : (∑' k : ℕ, if K_hi ≤ k then ENNReal.ofReal ((k : ℝ) ^ (-2 : ℝ)) else 0) ≤ 2 := by
    have ht := tsum_nat_rpow_neg_tail_le hKhi_ge1 (B := 2) le_rfl
    have hnn : ∀ k : ℕ, 0 ≤ if K_hi ≤ k then (k : ℝ) ^ (-2 : ℝ) else 0 := fun k ↦ by
      split_ifs <;> positivity
    have hite : ∀ k : ℕ, (if K_hi ≤ k then ENNReal.ofReal ((k : ℝ) ^ (-2 : ℝ)) else 0) =
        ENNReal.ofReal (if K_hi ≤ k then (k : ℝ) ^ (-2 : ℝ) else 0) := fun k ↦ by
      split_ifs <;> simp
    simp_rw [hite]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn ht.1, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd := ht.2
    simp only [sub_self, neg_zero, Real.rpow_zero, mul_one] at hbd
    exact hbd
  -- Helper: single-scale decay conversion from `c_G / 2`, `c_G`, `c_s` to `c_dec`
  have hdec_cG2 : ∀ s : ℕ, (2 : ℝ) ^ (-(c_G / 2) * (s : ℝ)) ≤ (2 : ℝ) ^ (-c_dec * (s : ℝ)) :=
    fun s ↦ Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have : c_dec ≤ c_G / 2 := min_le_left _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) s])
  have hdec_cG : ∀ s : ℕ, (2 : ℝ) ^ (-c_G * (s : ℝ)) ≤ (2 : ℝ) ^ (-c_dec * (s : ℝ)) :=
    fun s ↦ Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have : c_dec ≤ c_G / 2 := min_le_left _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) s])
  have hdec_cs : ∀ s : ℕ, (2 : ℝ) ^ (-c_s * (s : ℝ)) ≤ (2 : ℝ) ^ (-c_dec * (s : ℝ)) :=
    fun s ↦ Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have : c_dec ≤ c_s := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) s])
  -- Operator pieces
  let F_all : ℕ → (Fin d → ℤ) → ℂ := fun k ↦ arithAvg d isPrime (2 ^ k) g
  let F_low : ℕ → (Fin d → ℤ) → ℂ := fun k m ↦ if k < K_hi then F_all k m else 0
  let F_high : ℕ → (Fin d → ℤ) → ℂ := fun k m ↦ if K_hi ≤ k then F_all k m else 0
  have hF_split_lh : F_all = fun k m ↦ F_low k m + F_high k m := by
    ext k m; dsimp only [F_low, F_high]; split_ifs <;> first | omega | simp
  let F_min : ℕ → (Fin d → ℤ) → ℂ := fun k ↦ discMult (minorArcRem d isPrime M ρ k (2 ^ k)) g
  let F_shSum : ℕ → (Fin d → ℤ) → ℂ := fun k m ↦
    ∑ s ∈ Finset.range (activeShell M k + 1), discMult (shellMajorA d isPrime M ρ s k (2 ^ k)) g m
  have hF_all_decomp : F_all = fun k m ↦ F_min k m + F_shSum k m := by
    ext k m
    exact arithAvg_eq_discMult_minorArcRem_add_sum_shellMajorA hd isPrime M hρ
      (Nat.one_le_pow k 2 (by decide)) hg m
  let F_sh : ℕ → ℕ → (Fin d → ℤ) → ℂ := fun s k m ↦
    if a_sh s ≤ k then discMult (shellMajorA d isPrime M ρ s k (2 ^ k)) g m else 0
  let F_mid : ℕ → ℕ → (Fin d → ℤ) → ℂ := fun s k m ↦
    if a_sh s ≤ k ∧ k < K_sw s then
      discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) (2 ^ k)) g m
    else 0
  let F_hi : ℕ → ℕ → (Fin d → ℤ) → ℂ := fun s k m ↦
    if K_sw s ≤ k then
      discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) (2 ^ k)) g m
    else 0
  let F_err : ℕ → ℕ → (Fin d → ℤ) → ℂ := fun s k m ↦
    if a_sh s ≤ k ∧ k < K_sw s then
      discMult (shellMajorA d isPrime M ρ s k (2 ^ k)) g m -
        discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) (2 ^ k)) g m
    else if K_sw s ≤ k then
      discMult (shellMajorA d isPrime M ρ s k (2 ^ k)) g m -
        discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) (2 ^ k)) g m
    else 0
  have ha_iff : ∀ s k : ℕ, K_hi ≤ k → (a_sh s ≤ k ↔ s ≤ activeShell M k) := fun s k hk ↦ by
    dsimp only [a_sh]
    rw [max_le_iff, and_iff_right hk, shellStart_le_iff_le_activeShell hM1]
  have hF_shSum_eq : ∀ k ∈ {k : ℕ | K_hi ≤ k}, ∀ m : Fin d → ℤ,
      F_shSum k m = ∑ s ∈ Finset.range (activeShell M k + 1), F_sh s k m := fun k hk m ↦ by
    dsimp only [F_shSum, F_sh]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hle : s ≤ activeShell M k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have ha : a_sh s ≤ k := (ha_iff s k hk).mpr hle
    simp only [ha, ↓reduceIte]
  have hF_sh_zero : ∀ k ∈ {k : ℕ | K_hi ≤ k}, ∀ s : ℕ, activeShell M k + 1 ≤ s →
      ∀ m : Fin d → ℤ, F_sh s k m = 0 := fun k hk s hs m ↦ by
    dsimp only [F_sh]
    have hna : ¬ a_sh s ≤ k := fun h ↦ by have := (ha_iff s k hk).mp h; omega
    simp only [hna, ↓reduceIte]
  have hF_sh_split : ∀ s : ℕ, F_sh s = fun k m ↦ (F_mid s k m + F_hi s k m) + F_err s k m := by
    intro s; ext k m
    have hle_sw := ha_le_Ksw s
    dsimp only [F_sh, F_mid, F_hi, F_err]
    by_cases h1 : a_sh s ≤ k
    · by_cases h2 : k < K_sw s
      · have hnot : ¬ K_sw s ≤ k := not_le.mpr h2
        simp [h1, h2, hnot]
      · have hge : K_sw s ≤ k := not_lt.mp h2
        simp [h1, h2, hge]
    · have hnot : ¬ K_sw s ≤ k := fun h ↦ h1 (hle_sw.trans h)
      simp [h1, hnot]
  -- (A) Low-scale `V^2` bound on `{k | k₀ ≤ k}`
  have hlow_V2 : eLpNorm (fun m ↦ rVariationSeminorm {k : ℕ | k₀ ≤ k} 2 (fun k ↦ F_low k m))
      p Measure.count ≤ ENNReal.ofReal C_low * eLpNorm g p Measure.count := by
    calc eLpNorm (fun m ↦ rVariationSeminorm {k : ℕ | k₀ ≤ k} 2 (fun k ↦ F_low k m)) p Measure.count
        ≤ 2 * ∑' k : ℕ, @ite ℝ≥0∞ (k ∈ {k : ℕ | k₀ ≤ k}) (Classical.propDecidable _)
            (eLpNorm (F_low k) p Measure.count) 0 :=
          eLpNorm_rVar_two_le_two_tsum hp1 hpt _ F_low
      _ ≤ 2 * ∑' k : ℕ,
            if k < K_hi then ENNReal.ofReal C_avg * eLpNorm g p Measure.count else 0 := by
          gcongr with k
          by_cases hk : k < K_hi
          · split_ifs
            · have hfeq : F_low k = arithAvg d isPrime (2 ^ k) g := by
                ext m; simp [F_low, F_all, hk]
              rw [hfeq]
              exact hAvg_bd d (2 ^ k) (Nat.one_le_pow k 2 (by decide)) hp1 hpt g
            · exact bot_le
          · have hfeq : F_low k = 0 := by ext m; simp [F_low, hk]
            split_ifs <;> simp [hfeq]
      _ = 2 * (∑ k ∈ Finset.range K_hi, ENNReal.ofReal C_avg * eLpNorm g p Measure.count) := by
          congr 1
          rw [tsum_eq_sum (s := Finset.range K_hi) fun k hk ↦ by
            simp [Finset.mem_range.not.mp hk]]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
      _ = ENNReal.ofReal C_low * eLpNorm g p Measure.count := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_natCast K_hi, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
  -- (B) Minor-arc `V^2` bound on `{k | K_hi ≤ k}`
  have hmin_V2 : eLpNorm (fun m ↦ rVariationSeminorm {k : ℕ | K_hi ≤ k} 2 (fun k ↦ F_min k m))
      p Measure.count ≤ ENNReal.ofReal C_min_tot * eLpNorm g p Measure.count := by
    calc eLpNorm (fun m ↦ rVariationSeminorm {k : ℕ | K_hi ≤ k} 2 (fun k ↦ F_min k m))
            p Measure.count
        ≤ 2 * ∑' k : ℕ, @ite ℝ≥0∞ (k ∈ {k : ℕ | K_hi ≤ k}) (Classical.propDecidable _)
            (eLpNorm (F_min k) p Measure.count) 0 :=
          eLpNorm_rVar_two_le_two_tsum hp1 hpt _ F_min
      _ ≤ 2 * ∑' k : ℕ, (if K_hi ≤ k then ENNReal.ofReal ((k : ℝ) ^ (-2 : ℝ)) else 0) *
            (ENNReal.ofReal C_err * eLpNorm g p Measure.count) := by
          gcongr with k
          by_cases hk : K_hi ≤ k
          · have hk' : k ∈ {k : ℕ | K_hi ≤ k} := hk
            simp only [hk, hk', ↓reduceIte]
            have hle := hErr_min k (2 ^ k) (hKinit_le_Khi.trans hk) le_rfl
              (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) g hg
            refine hle.trans_eq ?_
            rw [ENNReal.ofReal_mul hC_err.le]; ring
          · have hk' : k ∉ {k : ℕ | K_hi ≤ k} := hk
            simp [hk, hk']
      _ = 2 * ((∑' k : ℕ, if K_hi ≤ k then ENNReal.ofReal ((k : ℝ) ^ (-2 : ℝ)) else 0) *
            (ENNReal.ofReal C_err * eLpNorm g p Measure.count)) := by
          rw [ENNReal.tsum_mul_right]
      _ ≤ 2 * (2 * (ENNReal.ofReal C_err * eLpNorm g p Measure.count)) := by gcongr
      _ = ENNReal.ofReal C_min_tot * eLpNorm g p Measure.count := by
          dsimp only [C_min_tot]
          rw [← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
  -- (C) Shell error `F_err s` `V^2` bound on `{k | K_hi ≤ k}`
  have herr_V2 : ∀ s : ℕ,
      eLpNorm (fun m ↦ rVariationSeminorm {k : ℕ | K_hi ≤ k} 2 (fun k ↦ F_err s k m))
        p Measure.count ≤
      ENNReal.ofReal (C_err_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) * eLpNorm g p Measure.count := by
    intro s
    calc eLpNorm (fun m ↦ rVariationSeminorm {k : ℕ | K_hi ≤ k} 2 (fun k ↦ F_err s k m))
            p Measure.count
        ≤ 2 * ∑' k : ℕ, @ite ℝ≥0∞ (k ∈ {k : ℕ | K_hi ≤ k}) (Classical.propDecidable _)
            (eLpNorm (F_err s k) p Measure.count) 0 :=
          eLpNorm_rVar_two_le_two_tsum hp1 hpt _ (F_err s)
      _ ≤ 2 * ∑' k : ℕ, (if K_hi ≤ k then ENNReal.ofReal ((k : ℝ) ^ (-2 : ℝ)) else 0) *
            (ENNReal.ofReal (C_err * (2 : ℝ) ^ (-c_s * (s : ℝ))) * eLpNorm g p Measure.count) := by
          gcongr with k
          by_cases hk : K_hi ≤ k
          · have hk' : k ∈ {k : ℕ | K_hi ≤ k} := hk
            simp only [hk, hk', ↓reduceIte]
            have hpow_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
            have hbd_k : eLpNorm (F_err s k) p Measure.count ≤
                ENNReal.ofReal (C_err * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-2 : ℝ)) *
                  eLpNorm g p Measure.count := by
              by_cases h1 : a_sh s ≤ k ∧ k < K_sw s
              · have hfeq : F_err s k = discMult (shellMajorA d isPrime M ρ s k (2 ^ k)) g -
                    discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) (2 ^ k))
                      g := by
                  ext m; simp [F_err, h1]
                rw [hfeq]
                exact hErr_AC_rs k s (2 ^ k) (hKinit_le_Khi.trans hk)
                  ((ha_iff s k hk).mp h1.1) le_rfl hpow_le g hg
              · by_cases h2 : K_sw s ≤ k
                · have hfeq : F_err s k = discMult (shellMajorA d isPrime M ρ s k (2 ^ k)) g -
                      discMult
                        (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s)
                          (2 ^ k)) g :=
                    funext fun m ↦ by simp [F_err, h1, h2]
                  rw [hfeq]
                  exact hErr_AC_rbig k s (2 ^ k) ((le_max_right _ _).trans h2) le_rfl hpow_le g hg
                · have hfeq : F_err s k = 0 := by ext m; simp [F_err, h1, h2]
                  rw [hfeq]; simp
            refine hbd_k.trans_eq ?_
            rw [ENNReal.ofReal_mul (by positivity)]; ring
          · have hk' : k ∉ {k : ℕ | K_hi ≤ k} := hk
            simp [hk, hk']
      _ = 2 * ((∑' k : ℕ, if K_hi ≤ k then ENNReal.ofReal ((k : ℝ) ^ (-2 : ℝ)) else 0) *
            (ENNReal.ofReal (C_err * (2 : ℝ) ^ (-c_s * (s : ℝ))) * eLpNorm g p Measure.count)) := by
          rw [ENNReal.tsum_mul_right]
      _ ≤ 2 * (2 * (ENNReal.ofReal (C_err * (2 : ℝ) ^ (-c_s * (s : ℝ))) *
            eLpNorm g p Measure.count)) := by gcongr
      _ ≤ ENNReal.ofReal (C_err_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) * eLpNorm g p Measure.count := by
          rw [← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          dsimp only [C_err_sh]
          calc 4 * (C_err * (2 : ℝ) ^ (-c_s * (s : ℝ)))
              = (4 * C_err) * (2 : ℝ) ^ (-c_s * (s : ℝ)) := by ring
            _ ≤ (4 * C_err) * (2 : ℝ) ^ (-c_dec * (s : ℝ)) :=
                mul_le_mul_of_nonneg_left (hdec_cs s) (by positivity)
  -- (D) Intermediate shell `F_mid s` `V^2` bound on `{k | K_hi ≤ k}`
  have hmid_V2 : ∀ s : ℕ,
      eLpNorm (fun m ↦ rVariationSeminorm {k : ℕ | K_hi ≤ k} 2 (fun k ↦ F_mid s k m))
        p Measure.count ≤
      ENNReal.ofReal (C_mid * (2 : ℝ) ^ (-c_dec * (s : ℝ))) * eLpNorm g p Measure.count := by
    intro s
    by_cases hlt : a_sh s < K_sw s
    · let b_s : ℕ := K_sw s - 1
      have hab : a_sh s ≤ b_s := by dsimp only [b_s]; omega
      let L_s : ℕ := K_hi + C_K0 + 2 * s
      have hL : b_s - a_sh s ≤ 2 ^ L_s :=
        (Nat.sub_le _ _).trans ((Nat.sub_le _ 1).trans (hKsw_le_pow s))
      have hsupp : ∀ (m : Fin d → ℤ) (k : ℕ), k ∉ Set.Icc (a_sh s) b_s → F_mid s k m = 0 :=
        fun m k hk ↦ by
          dsimp only [F_mid]
          have hnot : ¬ (a_sh s ≤ k ∧ k < K_sw s) := fun h ↦ hk ⟨h.1, by dsimp only [b_s]; omega⟩
          simp only [hnot, ↓reduceIte]
      have hIcc_bd : eLpNorm (fun m ↦ rVariationSeminorm (Set.Icc (a_sh s) b_s) 2
            (fun k ↦ F_mid s k m)) p Measure.count ≤
          2 * ((L_s + 1 : ℕ) : ℝ≥0∞) *
            (((C_iw * C_band : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ)))) *
            eLpNorm g p Measure.count := by
        refine eLpNorm_rVar_two_Icc_of_strictMono_le hp1 hpt hab hL (F_mid s)
          (B := ((C_iw * C_band : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))))
          (E := eLpNorm g p Measure.count) ?_
        intro M_c ks hks hmem_ks
        let r_s : ℝ := shellRadius (1 / 16) C_r ρ s
        have hr_s : 0 < r_s := shellRadius_pos (by norm_num) C_r ρ s
        have h2rs_half : 2 * r_s ≤ 1 / 2 := by
          have := shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r.le (ρ := ρ) s
          dsimp only [r_s]; linarith
        let h_G : (Fin d → ℤ) → ℂ :=
          discMult (shellGaussMult d isPrime ρ s (2 * r_s)) g
        have h_G_summ : Summable fun n : Fin d → ℤ ↦ ‖h_G n‖ :=
          summable_norm_discMult_shellGaussMult isPrime ρ s (by positivity)
            (by have := shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r.le (ρ := ρ) s
                dsimp only [r_s]; linarith) hg
        let mP : ℕ → (Fin d → ℝ) → ℂ := fun k β ↦
          contPolyMult d ((2 : ℝ) ^ k) β * smoothBump d r_s β
        let mDiff : Fin M_c → (Fin d → ℝ) → ℂ := fun j β ↦
          (contPolyMult d ((2 : ℝ) ^ ks j.succ) β -
            contPolyMult d ((2 : ℝ) ^ ks j.castSucc) β) * smoothBump d r_s β
        have hsupp_sb : ∀ (c : ℂ) (β : Fin d → ℝ),
            (∃ i : Fin d, (1 / 2 : ℝ) ≤ |β i|) → c * smoothBump d r_s β = 0 :=
          fun c β ⟨i, hi⟩ ↦ by rw [smoothBump_eq_zero hr_s ⟨i, by linarith⟩, mul_zero]
        have hP_props : ∀ k : ℕ,
            AEStronglyMeasurable (multiFreqMult (iwSet d (2 ^ s) ρ) (mP k))
              (volume.restrict (unitCube d)) ∧
              ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
                ‖multiFreqMult (iwSet d (2 ^ s) ρ) (mP k) ξ‖ ≤ B := fun k ↦
          unitCube_props_of_multiFreq (iwSet d (2 ^ s) ρ)
            ((continuous_contPolyMult d _).mul (continuous_smoothBump d r_s)).aestronglyMeasurable
            (norm_contPoly_mul_smoothBump_le_one d _ r_s) (fun β h ↦ hsupp_sb _ β h)
        have hdiff_eq : ∀ (j : Fin M_c) (n : Fin d → ℤ),
            F_mid s (ks j.succ) n - F_mid s (ks j.castSucc) n =
              discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (mDiff j)) h_G n := fun j n ↦ by
          have h1 : a_sh s ≤ ks j.succ ∧ ks j.succ < K_sw s :=
            ⟨(hmem_ks j.succ).1, by have := (hmem_ks j.succ).2; dsimp only [b_s] at this; omega⟩
          have h2 : a_sh s ≤ ks j.castSucc ∧ ks j.castSucc < K_sw s :=
            ⟨(hmem_ks j.castSucc).1,
              by have := (hmem_ks j.castSucc).2; dsimp only [b_s] at this; omega⟩
          simp only [F_mid, h1, h2, and_self, ↓reduceIte]
          rw [(hProp4 s (2 ^ ks j.succ) g hg n).1, (hProp4 s (2 ^ ks j.castSucc) g hg n).1]
          have hcast : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := fun k ↦ by push_cast; rfl
          simp_rw [hcast]
          obtain ⟨B₁, hB₁⟩ := (hP_props (ks j.succ)).2
          obtain ⟨B₂, hB₂⟩ := (hP_props (ks j.castSucc)).2
          rw [← discMult_sub_mult (hP_props (ks j.succ)).1 hB₁ (hP_props (ks j.castSucc)).1 hB₂
            h_G_summ n]
          have hmeq : (fun ξ ↦ multiFreqMult (iwSet d (2 ^ s) ρ) (mP (ks j.succ)) ξ -
                multiFreqMult (iwSet d (2 ^ s) ρ) (mP (ks j.castSucc)) ξ) =
              multiFreqMult (iwSet d (2 ^ s) ρ) (mDiff j) := by
            ext ξ
            rw [← multiFreqMult_sub_of_supp (iwSet d (2 ^ s) ρ)
              (fun β h ↦ hsupp_sb _ β h) (fun β h ↦ hsupp_sb _ β h) ξ]
            congr 1; ext β; dsimp only [mP, mDiff]; ring
          rw [hmeq]
        have hfun_eq : (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M_c,
              ‖F_mid s (ks j.succ) n - F_mid s (ks j.castSucc) n‖ ^ 2)) =
            fun n ↦ Real.sqrt (∑ j : Fin M_c,
              ‖discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (mDiff j)) h_G n‖ ^ 2) := by
          ext n; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hdiff_eq j n]
        rw [hfun_eq]
        have hiw := hProp2 s (M_v := M_c) (m := mDiff) (A := C_band)
          (fun j ↦ (((continuous_contPolyMult d _).sub (continuous_contPolyMult d _)).mul
            (continuous_smoothBump d r_s)).aestronglyMeasurable)
          (fun j ↦ ⟨2, fun β ↦ by
            dsimp only [mDiff]; rw [norm_mul]
            have hsub : ‖contPolyMult d ((2 : ℝ) ^ ks j.succ) β -
                contPolyMult d ((2 : ℝ) ^ ks j.castSucc) β‖ ≤ 2 :=
              (norm_sub_le _ _).trans
                ((add_le_add (norm_contPolyMult_le_one d _ β)
                  (norm_contPolyMult_le_one d _ β)).trans_eq (by norm_num))
            exact (mul_le_mul hsub (norm_smoothBump_le_one d r_s β) (norm_nonneg _)
              (by norm_num)).trans_eq (mul_one 2)⟩)
          (fun j β hβ ↦ by
            have hex : ∃ i : Fin d, 2 * r_s < |β i| := by
              by_contra hall; push Not at hall
              exact hβ fun i _ ↦ abs_le.mp (hall i)
            obtain ⟨i, hi⟩ := hex
            dsimp only [mDiff]; rw [smoothBump_eq_zero hr_s ⟨i, hi.le⟩, mul_zero])
          (fun q' hq' F hFc hFi hFh ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
            rcases hq' with rfl | rfl
            · exact (hC_band0 hr_s M_c ks hks F hFc hFi hFh).trans
                (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _)
            · exact (hC_band1 hr_s M_c ks hks F hFc hFi hFh).trans
                (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right _ _)) _))
          h_G_summ
        calc eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M_c,
                ‖discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (mDiff j)) h_G n‖ ^ 2))
                p Measure.count
            ≤ ((C_iw * C_band : ℝ≥0) : ℝ≥0∞) * eLpNorm h_G p Measure.count := hiw
          _ ≤ ((C_iw * C_band : ℝ≥0) : ℝ≥0∞) *
                (ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
                  eLpNorm g p Measure.count) :=
              mul_le_mul_right (hProp3 s g hg).1 _
          _ = (((C_iw * C_band : ℝ≥0) : ℝ≥0∞) *
                ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ)))) *
                eLpNorm g p Measure.count := by ring
      have hbd_a : eLpNorm (F_mid s (a_sh s)) p Measure.count ≤
          ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count := by
        have heq : F_mid s (a_sh s) =
            discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) (2 ^ a_sh s)) g := by
          ext m; simp [F_mid, hlt]
        rw [heq]; exact (hProp5 s (2 ^ a_sh s) g hg).1
      have hbd_b : eLpNorm (F_mid s b_s) p Measure.count ≤
          ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count := by
        have hblt : b_s < K_sw s := by dsimp only [b_s]; omega
        have heq : F_mid s b_s =
            discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) (2 ^ b_s)) g := by
          ext m; simp [F_mid, hab, hblt]
        rw [heq]; exact (hProp5 s (2 ^ b_s) g hg).1
      have hptw_mid : ∀ m : Fin d → ℤ,
          rVariationSeminorm {k : ℕ | K_hi ≤ k} 2 (fun k ↦ F_mid s k m) ≤
            (3 * rVariationSeminorm (Set.Icc (a_sh s) b_s) 2 (fun k ↦ F_mid s k m) +
              ENNReal.ofReal ‖F_mid s (a_sh s) m‖) + ENNReal.ofReal ‖F_mid s b_s m‖ := fun m ↦
        rVariationSeminorm_two_of_support_Icc_le {k : ℕ | K_hi ≤ k} hab
          (fun k ↦ F_mid s k m) (hsupp m)
      have hadd_mid : eLpNorm (fun m ↦ rVariationSeminorm {k : ℕ | K_hi ≤ k} 2
            (fun k ↦ F_mid s k m)) p Measure.count ≤
          3 * eLpNorm (fun m ↦ rVariationSeminorm (Set.Icc (a_sh s) b_s) 2
            (fun k ↦ F_mid s k m)) p Measure.count +
          eLpNorm (F_mid s (a_sh s)) p Measure.count +
          eLpNorm (F_mid s b_s) p Measure.count := by
        calc eLpNorm (fun m ↦ rVariationSeminorm {k : ℕ | K_hi ≤ k} 2 (fun k ↦ F_mid s k m))
                p Measure.count
            ≤ eLpNorm (fun m ↦ (3 * rVariationSeminorm (Set.Icc (a_sh s) b_s) 2
                  (fun k ↦ F_mid s k m) + ENNReal.ofReal ‖F_mid s (a_sh s) m‖) +
                ENNReal.ofReal ‖F_mid s b_s m‖) p Measure.count :=
              eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
                simpa only [eNorm_eq_self] using hptw_mid m
          _ ≤ eLpNorm (fun m ↦ 3 * rVariationSeminorm (Set.Icc (a_sh s) b_s) 2
                  (fun k ↦ F_mid s k m) + ENNReal.ofReal ‖F_mid s (a_sh s) m‖) p Measure.count +
              eLpNorm (fun m ↦ ENNReal.ofReal ‖F_mid s b_s m‖) p Measure.count :=
              eLpNorm_add_le hp1
          _ ≤ (eLpNorm (fun m ↦ 3 * rVariationSeminorm (Set.Icc (a_sh s) b_s) 2
                  (fun k ↦ F_mid s k m)) p Measure.count +
                eLpNorm (fun m ↦ ENNReal.ofReal ‖F_mid s (a_sh s) m‖) p Measure.count) +
              eLpNorm (fun m ↦ ENNReal.ofReal ‖F_mid s b_s m‖) p Measure.count :=
              add_le_add (eLpNorm_add_le hp1) le_rfl
          _ = _ := by
              rw [eLpNorm_const_mul_ennreal hp0 hpt 3,
                eLpNorm_ofReal_norm_eq p (F_mid s (a_sh s)),
                eLpNorm_ofReal_norm_eq p (F_mid s b_s)]
      refine hadd_mid.trans ?_
      have hterm1 : 3 * (2 * ((L_s + 1 : ℕ) : ℝ≥0∞) *
            (((C_iw * C_band : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ)))) *
            eLpNorm g p Measure.count) +
          ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count +
          ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count ≤
          ENNReal.ofReal (C_mid * (2 : ℝ) ^ (-c_dec * (s : ℝ))) * eLpNorm g p Measure.count := by
        have hLHS_eq : 3 * (2 * ((L_s + 1 : ℕ) : ℝ≥0∞) *
              (((C_iw * C_band : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ)))) *
              eLpNorm g p Measure.count) +
            ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count +
            ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count =
            ENNReal.ofReal (6 * ((L_s + 1 : ℕ) : ℝ) * ((C_iw * C_band : ℝ≥0) : ℝ) *
                (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) +
              2 * (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ)))) * eLpNorm g p Measure.count := by
          have h32 : (3 : ℝ≥0∞) * 2 = ENNReal.ofReal 6 := by norm_num
          have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [← mul_assoc 3, ← mul_assoc 3, ← mul_assoc 3, h32,
            ← ENNReal.ofReal_natCast (L_s + 1), ← ENNReal.ofReal_coe_nnreal (p := C_iw * C_band),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            add_assoc, ← two_mul (ENNReal.ofReal (C_single * _) * _), ← mul_assoc 2, h2e,
            ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
        rw [hLHS_eq]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hL_le : ((L_s + 1 : ℕ) : ℝ) ≤ ((K_hi + C_K0 + 2 : ℕ) : ℝ) * (s + 1 : ℝ) := by
          dsimp only [L_s]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) s]
        have hpoly_s : (s + 1 : ℝ) * (2 : ℝ) ^ (-(c_G / 2) * (s : ℝ)) ≤ C_poly := by
          simpa only [pow_one] using hpoly_bd s
        have h2split : (2 : ℝ) ^ (-c_G * (s : ℝ)) =
            (2 : ℝ) ^ (-(c_G / 2) * (s : ℝ)) * (2 : ℝ) ^ (-(c_G / 2) * (s : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring
        have h1 : ((L_s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-c_G * (s : ℝ)) ≤
            ((K_hi + C_K0 + 2 : ℕ) : ℝ) * C_poly * (2 : ℝ) ^ (-c_dec * (s : ℝ)) := by
          calc ((L_s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-c_G * (s : ℝ))
              ≤ (((K_hi + C_K0 + 2 : ℕ) : ℝ) * (s + 1 : ℝ)) *
                  ((2 : ℝ) ^ (-(c_G / 2) * (s : ℝ)) * (2 : ℝ) ^ (-(c_G / 2) * (s : ℝ))) := by
                rw [h2split]; exact mul_le_mul_of_nonneg_right hL_le (by positivity)
            _ = ((K_hi + C_K0 + 2 : ℕ) : ℝ) * ((s + 1 : ℝ) * (2 : ℝ) ^ (-(c_G / 2) * (s : ℝ))) *
                  (2 : ℝ) ^ (-(c_G / 2) * (s : ℝ)) := by ring
            _ ≤ ((K_hi + C_K0 + 2 : ℕ) : ℝ) * C_poly * (2 : ℝ) ^ (-c_dec * (s : ℝ)) := by
                have := hdec_cG2 s
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left hpoly_s (Nat.cast_nonneg _)) this
                  (by positivity) (by positivity)
        have h2 : (2 : ℝ) ^ (-c_G * (s : ℝ)) ≤ (2 : ℝ) ^ (-c_dec * (s : ℝ)) := hdec_cG s
        dsimp only [C_mid]
        have hcoeff_nn : 0 ≤ 6 * ((C_iw * C_band : ℝ≥0) : ℝ) * C_G := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hcoeff_nn,
          mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * C_single by positivity)]
      exact (add_le_add (add_le_add (mul_le_mul_right hIcc_bd 3) hbd_a) hbd_b).trans hterm1
    · have hzero : F_mid s = 0 := by
        ext k m; dsimp only [F_mid]
        have hnot : ¬ (a_sh s ≤ k ∧ k < K_sw s) := fun h ↦ hlt (lt_of_le_of_lt h.1 h.2)
        simp only [hnot, ↓reduceIte]; rfl
      have hrv0 : (fun m ↦ rVariationSeminorm {k : ℕ | K_hi ≤ k} 2 (fun k ↦ F_mid s k m)) = 0 := by
        ext m; rw [hzero]
        change rVariationSeminorm {k : ℕ | K_hi ≤ k} 2 (fun _ ↦ 0) = 0
        rw [rVariationSeminorm_def]
        exact le_antisymm (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
          iSup_le fun _ ↦ iSup_le fun _ ↦ by simp) bot_le
      rw [hrv0]; simp
  -- (E) High-scale shell `F_hi s` oscillation and jump bounds on `{k | K_hi ≤ k}`
  have hhi_osc_jmp : ∀ s : ℕ,
      (∀ (J : ℕ) (seq : Fin (J + 1) → ℕ), StrictMono seq → (∀ j, K_hi ≤ seq j) →
        eLpNorm (oscillationFunctional {k : ℕ | K_hi ≤ k} J seq (F_hi s)) p Measure.count ≤
          ENNReal.ofReal (C_hi_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) * eLpNorm g p Measure.count) ∧
      (∀ lam : ℝ, 0 < lam →
        eLpNorm (fun m ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional {k : ℕ | K_hi ≤ k} lam (F_hi s) m).toENNReal ^ (1 / 2 : ℝ))
          p Measure.count ≤
          ENNReal.ofReal (C_hi_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) * eLpNorm g p Measure.count) := by
    intro s
    let Q_s : ℕ := shellQ d ρ s
    let r_big : ℝ := shellBigRadius d (1 / 16) (1 / 8) C_r ρ s
    let h_Gb : (Fin d → ℤ) → ℂ :=
      discMult (shellGaussMult d isPrime ρ s (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)) g
    have h_Gb_summ : Summable fun n : Fin d → ℤ ↦ ‖h_Gb n‖ :=
      summable_norm_discMult_shellGaussMult isPrime ρ s
        (shellGaussRadius_pos d (by norm_num) (by norm_num) C_r ρ s)
        ((min_le_left _ _).trans (by
          have := shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r.le (ρ := ρ) s; linarith)) hg
    have hKsw_r : 1 ≤ (2 : ℝ) ^ (K_sw s) * r_big := by
      have h1 := (hProp1 s).2.2.2.2
      have hle : shellBigScale K_init K_dom C_K s ≤ K_sw s := le_max_right _ _
      exact h1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two hle)
        (shellBigRadius_pos d (by norm_num) (by norm_num) C_r ρ s).le)
    have hper_s := hC_per Q_s (K_sw s) r_big (shellQ_pos d ρ s)
      (shellBigRadius_pos d (by norm_num) (by norm_num) C_r ρ s)
      (hProp1 s).2.2.2.1 hKsw_r h_Gb h_Gb_summ
    let G_s : ℕ → (Fin d → ℤ) → ℂ := fun k ↦
      discMult (shellMajorC d isPrime ρ s r_big (2 ^ k)) g
    have hG_eq : ∀ k : ℕ, G_s k =
        discMult (periodize Q_s (fun β ↦ contPolyMult d ((2 : ℝ) ^ k) β * smoothBump d r_big β))
          h_Gb := fun k ↦ by
      ext n
      have hfac := (hProp4 s (2 ^ k) g hg n).2
      have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      simpa only [G_s, Q_s, r_big, h_Gb, hcast] using hfac
    have hbd_sw : eLpNorm (G_s (K_sw s)) p Measure.count ≤
        ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count :=
      (hProp5 s (2 ^ K_sw s) g hg).2
    have hcoeff_hi : ∀ a b : ℝ≥0∞, a ≤ 2 → b ≤ 2 →
        a * ((C_per : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
          eLpNorm g p Measure.count) +
        b * (ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
          eLpNorm g p Measure.count) ≤
        ENNReal.ofReal (C_hi_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) * eLpNorm g p Measure.count := by
      intro a b ha hb
      calc _ ≤ 2 * ((C_per : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
              eLpNorm g p Measure.count) +
            2 * (ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
              eLpNorm g p Measure.count) := by gcongr
        _ = ENNReal.ofReal ((2 * (C_per : ℝ) * C_G + 2 * C_single) *
              (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count := by
            have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
            rw [← mul_assoc 2, ← mul_assoc 2, ← mul_assoc 2, h2e,
              ← ENNReal.ofReal_coe_nnreal (p := C_per),
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2; ring
        _ ≤ ENNReal.ofReal (C_hi_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
              eLpNorm g p Measure.count := by
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            exact mul_le_mul_of_nonneg_left (hdec_cG s) hC_hi_sh_nn
    constructor
    · intro J seq hseq hge
      have htail := eLpNorm_oscillation_of_tail_zero_le hp1 (K₀ := K_hi) (K₁ := K_sw s) G_s
        (C_hi := (C_per : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))))
        (E := eLpNorm g p Measure.count)
        (fun J' hJ' seq' hseq' hge' ↦ by
          have h1 := hper_s.1 J' hJ' seq' hseq' hge'
          have heq : G_s = (fun k ↦ discMult (periodize Q_s
              (fun β ↦ contPolyMult d ((2 : ℝ) ^ k) β * smoothBump d r_big β)) h_Gb) :=
            funext hG_eq
          rw [heq]
          exact h1.trans ((mul_le_mul_right (hProp3 s g hg).2 _).trans_eq (by ring)))
        J seq hseq hge
      refine htail.trans ?_
      have h1 : (C_per : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
            eLpNorm g p Measure.count + eLpNorm (G_s (K_sw s)) p Measure.count ≤
          1 * ((C_per : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
            eLpNorm g p Measure.count) +
          1 * (ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
            eLpNorm g p Measure.count) := by
        simpa only [one_mul] using add_le_add le_rfl hbd_sw
      exact h1.trans (hcoeff_hi 1 1 (by norm_num) (by norm_num))
    · intro lam hlam
      have htail := eLpNorm_jump_sqrt_of_tail_zero_le hp1 hpt (K₀ := K_hi) (K₁ := K_sw s) G_s
        (C_hi := (C_per : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))))
        (E := eLpNorm g p Measure.count)
        (fun lam' hlam' ↦ by
          have h1 := hper_s.2 lam' hlam'
          have heq : G_s = (fun k ↦ discMult (periodize Q_s
              (fun β ↦ contPolyMult d ((2 : ℝ) ^ k) β * smoothBump d r_big β)) h_Gb) :=
            funext hG_eq
          rw [heq]
          exact h1.trans ((mul_le_mul_right (hProp3 s g hg).2 _).trans_eq (by ring)))
        hlam
      refine htail.trans ?_
      have h1 : 2 * ((C_per : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ)))) *
            eLpNorm g p Measure.count + 2 * eLpNorm (G_s (K_sw s)) p Measure.count ≤
          2 * ((C_per : ℝ≥0∞) * ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
            eLpNorm g p Measure.count) +
          2 * (ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
            eLpNorm g p Measure.count) := by
        rw [mul_assoc (2 : ℝ≥0∞)]
        exact add_le_add le_rfl (mul_le_mul_right hbd_sw 2)
      exact h1.trans (hcoeff_hi 2 2 le_rfl le_rfl)
  -- (F) Assemble both conclusions (oscillation and jump counting)
  constructor
  · -- Clause 1: Oscillation on `{k | k₀ ≤ k}`
    intro J seq hseq hge
    have hosc_low : eLpNorm (oscillationFunctional {k : ℕ | k₀ ≤ k} J seq F_low) p Measure.count ≤
        ENNReal.ofReal C_low * eLpNorm g p Measure.count :=
      (eLpNorm_oscillation_le_rVar_two _ J seq hseq hge F_low).trans hlow_V2
    have hosc_hi_inner : ∀ (J' : ℕ), 1 ≤ J' → ∀ (seq' : Fin (J' + 1) → ℕ),
        StrictMono seq' → (∀ j, K_hi ≤ seq' j) →
        eLpNorm (oscillationFunctional {k : ℕ | K_hi ≤ k} J' seq' F_all) p Measure.count ≤
          ENNReal.ofReal (C_min_tot + C_sh_osc) * eLpNorm g p Measure.count := by
      intro J' _ seq' hseq' hge'
      rw [hF_all_decomp]
      refine (eLpNorm_oscillation_add_le hp1 _ J' seq' F_min F_shSum).trans ?_
      have h1 : eLpNorm (oscillationFunctional {k : ℕ | K_hi ≤ k} J' seq' F_min) p Measure.count ≤
          ENNReal.ofReal C_min_tot * eLpNorm g p Measure.count :=
        (eLpNorm_oscillation_le_rVar_two _ J' seq' hseq' hge' F_min).trans hmin_V2
      have h2 : eLpNorm (oscillationFunctional {k : ℕ | K_hi ≤ k} J' seq' F_shSum) p Measure.count ≤
          ENNReal.ofReal C_sh_osc * eLpNorm g p Measure.count := by
        refine eLpNorm_oscillation_tsum_geom_le hp1 hpt {k : ℕ | K_hi ≤ k} J' seq' hge'
          F_shSum F_sh (fun k ↦ activeShell M k + 1) hF_shSum_eq hF_sh_zero hC_sh_nn hc_dec ?_
        intro s
        rw [hF_sh_split s]
        refine (eLpNorm_oscillation_add_le hp1 _ J' seq' _ _).trans ?_
        refine (add_le_add (eLpNorm_oscillation_add_le hp1 _ J' seq' _ _) le_rfl).trans ?_
        have hm := (eLpNorm_oscillation_le_rVar_two _ J' seq' hseq' hge' (F_mid s)).trans
          (hmid_V2 s)
        have hh := (hhi_osc_jmp s).1 J' seq' hseq' hge'
        have he := (eLpNorm_oscillation_le_rVar_two _ J' seq' hseq' hge' (F_err s)).trans
          (herr_V2 s)
        calc _ ≤ (ENNReal.ofReal (C_mid * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
                eLpNorm g p Measure.count +
              ENNReal.ofReal (C_hi_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
                eLpNorm g p Measure.count) +
              ENNReal.ofReal (C_err_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
                eLpNorm g p Measure.count :=
              add_le_add (add_le_add hm hh) he
          _ = ENNReal.ofReal ((C_mid + C_hi_sh + C_err_sh) * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
                eLpNorm g p Measure.count := by
              rw [← add_mul, ← add_mul,
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 2; ring
          _ ≤ ENNReal.ofReal (C_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
                eLpNorm g p Measure.count := by
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              exact mul_le_mul_of_nonneg_right
                (by dsimp only [C_sh]; linarith) (by positivity)
      calc _ ≤ ENNReal.ofReal C_min_tot * eLpNorm g p Measure.count +
              ENNReal.ofReal C_sh_osc * eLpNorm g p Measure.count := add_le_add h1 h2
        _ = ENNReal.ofReal (C_min_tot + C_sh_osc) * eLpNorm g p Measure.count := by
            rw [← add_mul, ENNReal.ofReal_add (by dsimp only [C_min_tot]; positivity) hC_sh_osc_nn]
    have hosc_high : eLpNorm (oscillationFunctional {k : ℕ | k₀ ≤ k} J seq F_high) p Measure.count ≤
        ENNReal.ofReal (C_min_tot + C_sh_osc) * eLpNorm g p Measure.count +
          ENNReal.ofReal C_avg * eLpNorm g p Measure.count := by
      have h1 := eLpNorm_oscillation_of_tail_zero_le hp1 (K₀ := k₀) (K₁ := K_hi) F_all
        hosc_hi_inner J seq hseq hge
      exact h1.trans (add_le_add le_rfl
        (hAvg_bd d (2 ^ K_hi) (Nat.one_le_pow K_hi 2 (by decide)) hp1 hpt g))
    change eLpNorm (oscillationFunctional {k : ℕ | k₀ ≤ k} J seq F_all) p Measure.count ≤ _
    rw [hF_split_lh]
    refine (eLpNorm_oscillation_add_le hp1 _ J seq F_low F_high).trans ?_
    calc _ ≤ ENNReal.ofReal C_low * eLpNorm g p Measure.count +
            (ENNReal.ofReal (C_min_tot + C_sh_osc) * eLpNorm g p Measure.count +
              ENNReal.ofReal C_avg * eLpNorm g p Measure.count) :=
            add_le_add hosc_low hosc_high
      _ = ENNReal.ofReal (C_low + (C_min_tot + C_sh_osc) + C_avg) *
            eLpNorm g p Measure.count := by
          rw [← add_assoc, ← add_mul, ← add_mul,
            ← ENNReal.ofReal_add (by dsimp only [C_low]; positivity)
              (add_nonneg (by dsimp only [C_min_tot]; positivity) hC_sh_osc_nn),
            ← ENNReal.ofReal_add (by dsimp only [C_low, C_min_tot]; positivity) hC_avg.le]
      _ ≤ (C_tot : ℝ≥0∞) * eLpNorm g p Measure.count := by
          rw [hC_tot_coe]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  · -- Clause 2: Jump counting on `{k | k₀ ≤ k}`
    intro lam hlam
    have hjmp_low : ∀ lam' : ℝ, 0 < lam' →
        eLpNorm (fun m ↦ ENNReal.ofReal lam' *
          (jumpCountingFunctional {k : ℕ | k₀ ≤ k} lam' F_low m).toENNReal ^ (1 / 2 : ℝ))
          p Measure.count ≤ ENNReal.ofReal C_low * eLpNorm g p Measure.count := fun lam' hlam' ↦
      (eLpNorm_jump_sqrt_le_rVar_two _ hlam' F_low).trans hlow_V2
    have hjmp_hi_inner : ∀ lam' : ℝ, 0 < lam' →
        eLpNorm (fun m ↦ ENNReal.ofReal lam' *
          (jumpCountingFunctional {k : ℕ | K_hi ≤ k} lam' F_all m).toENNReal ^ (1 / 2 : ℝ))
          p Measure.count ≤
          ENNReal.ofReal (2 * C_min_tot + 2 * C_sh_jmp) * eLpNorm g p Measure.count := by
      intro lam' hlam'
      rw [hF_all_decomp]
      refine (eLpNorm_jump_sqrt_add_le hp1 hpt _ hlam' F_min F_shSum).trans ?_
      have hlam2 : 0 < lam' / 2 := half_pos hlam'
      have h1 : eLpNorm (fun m ↦ ENNReal.ofReal (lam' / 2) *
            (jumpCountingFunctional {k : ℕ | K_hi ≤ k} (lam' / 2) F_min m).toENNReal ^ (1 / 2 : ℝ))
            p Measure.count ≤ ENNReal.ofReal C_min_tot * eLpNorm g p Measure.count :=
        (eLpNorm_jump_sqrt_le_rVar_two _ hlam2 F_min).trans hmin_V2
      have h2 : eLpNorm (fun m ↦ ENNReal.ofReal (lam' / 2) *
            (jumpCountingFunctional {k : ℕ | K_hi ≤ k} (lam' / 2) F_shSum m).toENNReal ^
              (1 / 2 : ℝ)) p Measure.count ≤
            ENNReal.ofReal C_sh_jmp * eLpNorm g p Measure.count := by
        refine eLpNorm_jump_sqrt_tsum_geom_le hp1 hpt {k : ℕ | K_hi ≤ k} hlam2
          F_shSum F_sh (fun k ↦ activeShell M k + 1) hF_shSum_eq hF_sh_zero hC_sh_nn hc_dec ?_
        intro s lam₁ hlam₁
        rw [hF_sh_split s]
        refine (eLpNorm_jump_sqrt_add_le hp1 hpt _ hlam₁ _ _).trans ?_
        have hlam₁2 : 0 < lam₁ / 2 := half_pos hlam₁
        have hlam₁4 : 0 < (lam₁ / 2) / 2 := half_pos hlam₁2
        have h12 := eLpNorm_jump_sqrt_add_le hp1 hpt {k : ℕ | K_hi ≤ k} hlam₁2 (F_mid s) (F_hi s)
        have hm := (eLpNorm_jump_sqrt_le_rVar_two _ hlam₁4 (F_mid s)).trans (hmid_V2 s)
        have hh := (hhi_osc_jmp s).2 ((lam₁ / 2) / 2) hlam₁4
        have he := (eLpNorm_jump_sqrt_le_rVar_two _ hlam₁2 (F_err s)).trans (herr_V2 s)
        calc _ ≤ 2 * (2 * (ENNReal.ofReal (C_mid * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
                  eLpNorm g p Measure.count) +
                2 * (ENNReal.ofReal (C_hi_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
                  eLpNorm g p Measure.count)) +
              2 * (ENNReal.ofReal (C_err_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
                eLpNorm g p Measure.count) :=
              add_le_add (mul_le_mul_right
                (h12.trans (add_le_add (mul_le_mul_right hm 2) (mul_le_mul_right hh 2))) 2)
                (mul_le_mul_right he 2)
          _ = ENNReal.ofReal (C_sh * (2 : ℝ) ^ (-c_dec * (s : ℝ))) *
                eLpNorm g p Measure.count := by
              have h4e : (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 := by norm_num
              have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
              rw [mul_add, ← mul_assoc 2, ← mul_assoc 2, ← mul_assoc 2, h4e,
                ← mul_assoc (ENNReal.ofReal 4), ← mul_assoc (ENNReal.ofReal 4), h2e,
                ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_mul (by norm_num), ← add_mul, ← add_mul,
                ← ENNReal.ofReal_add
                  (mul_nonneg (by norm_num) (mul_nonneg hC_mid_nn (by positivity)))
                  (mul_nonneg (by norm_num) (mul_nonneg hC_hi_sh_nn (by positivity))),
                ← ENNReal.ofReal_add
                  (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hC_mid_nn (by positivity)))
                    (mul_nonneg (by norm_num) (mul_nonneg hC_hi_sh_nn (by positivity))))
                  (mul_nonneg (by norm_num) (mul_nonneg hC_err_sh_nn (by positivity)))]
              congr 2; dsimp only [C_sh]; ring
      calc _ ≤ 2 * (ENNReal.ofReal C_min_tot * eLpNorm g p Measure.count) +
              2 * (ENNReal.ofReal C_sh_jmp * eLpNorm g p Measure.count) :=
            add_le_add (mul_le_mul_right h1 2) (mul_le_mul_right h2 2)
        _ = ENNReal.ofReal (2 * C_min_tot + 2 * C_sh_jmp) * eLpNorm g p Measure.count := by
            have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
            rw [← mul_assoc 2, ← mul_assoc 2, h2e,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← add_mul, ← ENNReal.ofReal_add
                (mul_nonneg (by norm_num) (by dsimp only [C_min_tot]; positivity))
                (mul_nonneg (by norm_num) hC_sh_jmp_nn)]
    have hjmp_high : ∀ lam' : ℝ, 0 < lam' →
        eLpNorm (fun m ↦ ENNReal.ofReal lam' *
          (jumpCountingFunctional {k : ℕ | k₀ ≤ k} lam' F_high m).toENNReal ^ (1 / 2 : ℝ))
          p Measure.count ≤
          2 * ENNReal.ofReal (2 * C_min_tot + 2 * C_sh_jmp) * eLpNorm g p Measure.count +
            2 * (ENNReal.ofReal C_avg * eLpNorm g p Measure.count) := fun lam' hlam' ↦ by
      have h1 := eLpNorm_jump_sqrt_of_tail_zero_le hp1 hpt (K₀ := k₀) (K₁ := K_hi) F_all
        hjmp_hi_inner hlam'
      exact h1.trans (add_le_add le_rfl (mul_le_mul_right
        (hAvg_bd d (2 ^ K_hi) (Nat.one_le_pow K_hi 2 (by decide)) hp1 hpt g) 2))
    change eLpNorm (fun m ↦ ENNReal.ofReal lam *
      (jumpCountingFunctional {k : ℕ | k₀ ≤ k} lam F_all m).toENNReal ^ (1 / 2 : ℝ))
      p Measure.count ≤ _
    rw [hF_split_lh]
    refine (eLpNorm_jump_sqrt_add_le hp1 hpt _ hlam F_low F_high).trans ?_
    have hlam2 : 0 < lam / 2 := half_pos hlam
    calc _ ≤ 2 * (ENNReal.ofReal C_low * eLpNorm g p Measure.count) +
            2 * (2 * ENNReal.ofReal (2 * C_min_tot + 2 * C_sh_jmp) * eLpNorm g p Measure.count +
              2 * (ENNReal.ofReal C_avg * eLpNorm g p Measure.count)) :=
            add_le_add (mul_le_mul_right (hjmp_low (lam / 2) hlam2) 2)
              (mul_le_mul_right (hjmp_high (lam / 2) hlam2) 2)
      _ = ENNReal.ofReal (2 * C_low + 4 * (2 * C_min_tot + 2 * C_sh_jmp) + 4 * C_avg) *
            eLpNorm g p Measure.count := by
          have h4e : (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 := by norm_num
          have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          have h1nn : 0 ≤ 2 * C_low := by dsimp only [C_low]; positivity
          have h2nn : 0 ≤ 4 * (2 * C_min_tot + 2 * C_sh_jmp) :=
            mul_nonneg (by norm_num) (add_nonneg
              (mul_nonneg (by norm_num) (by dsimp only [C_min_tot]; positivity))
              (mul_nonneg (by norm_num) hC_sh_jmp_nn))
          have h3nn : 0 ≤ 4 * C_avg := by positivity
          rw [mul_add, ← add_assoc, ← mul_assoc (2 : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞),
            ← mul_assoc (2 : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞), h4e, ← mul_assoc (ENNReal.ofReal 4),
            h2e, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← add_mul, ← add_mul,
            ← ENNReal.ofReal_add h1nn h2nn, ← ENNReal.ofReal_add (add_nonneg h1nn h2nn) h3nn]
      _ ≤ (C_tot : ℝ≥0∞) * eLpNorm g p Measure.count := by
          rw [hC_tot_coe]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end

end MeasureTheory.DyadicLatticeBound
