module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Martingale.Basic

import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Discrete-Grid Doob Inequalities and Pure-Jump $L^4$ Burkholder–Davis–Gundy Bounds

This module proves, under standard Lean axioms:

1. **Discrete-grid Doob $L^p$ maximal inequalities** (`Martingale.integral_sup_grid_abs_rpow_le`,
   `Martingale.integral_sup_grid_sq_le`, `Martingale.integral_sup_grid_pow_four_le`) for a
   martingale indexed by any preorder restricted along a monotone grid `g : ℕ → ι`.
2. **Dittrich–Gärtner pure-jump $L^4$ Burkholder–Davis–Gundy inequalities**
   (`Martingale.integral_pow_four_le_of_quadVar_pureJump_sharp` with sharp constants
   `(128 / 9) ^ 2 = 16384 / 81` and `24`, and
   `Martingale.integral_pow_four_le_of_quadVar_pureJump` with constants `256` and `32`) for a
   uniformly bounded martingale `M` with predictable quadratic variation `Q` whose increments on
   uniform partitions exceed `2 * B + C_drift * h` with probability at most `C_jump * h ^ 2`.

## Main results

* `PaperLib.MeasureTheory.Martingale.integral_sup_grid_abs_rpow_le`
* `PaperLib.MeasureTheory.Martingale.integral_sup_grid_sq_le`
* `PaperLib.MeasureTheory.Martingale.integral_sup_grid_pow_four_le`
* `PaperLib.MeasureTheory.Martingale.integral_pow_four_le_of_quadVar_pureJump_sharp`
* `PaperLib.MeasureTheory.Martingale.integral_pow_four_le_of_quadVar_pureJump`

## References

* P. Dittrich and J. Gärtner, *A central limit theorem for the weakly asymmetric simple
  exclusion process*, Math. Nachr. 151 (1991), 75–93, Lemma 3.
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped NNReal ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Discrete-grid Doob maximal inequalities -/

section DiscreteGridDoob

/-- Discrete-grid Doob $L^p$ maximal inequality (`1 < p`) for a real-valued martingale restricted
along a monotone grid `g : ℕ → ι`. -/
theorem Martingale.integral_sup_grid_abs_rpow_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Preorder ι] {ℱ : Filtration ι mΩ} {M : ι → Ω → ℝ} (hM : Martingale M ℱ μ)
    {g : ℕ → ι} (hg : Monotone g) (N : ℕ) {p : ℝ} (hp : 1 < p)
    (hMp : MemLp (M (g N)) (ENNReal.ofReal p) μ) :
    ∫ ω, (Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one
        (fun k ↦ |M (g k) ω|)) ^ p ∂μ ≤
      (p / (p - 1)) ^ p * ∫ ω, |M (g N) ω| ^ p ∂μ := by
  let ℱ_nat : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (g k), fun _ _ h ↦ ℱ.mono (hg h), fun k ↦ ℱ.le (g k)⟩
  have hM_nat : Martingale (fun k ↦ M (g k)) ℱ_nat μ :=
    ⟨fun k ↦ hM.stronglyAdapted (g k), fun _ _ h ↦ hM.condExp_ae_eq (hg h)⟩
  have hdoob := hM_nat.integral_rpow_partialSups_norm_le N hp hMp
  simp only [Real.norm_eq_abs] at hdoob
  refine le_trans (le_of_eq ?_) hdoob
  congr 1; ext ω
  rw [Pi.partialSups_apply, partialSups_eq_sup'_range]

/-- Discrete-grid Doob $L^2$ maximal inequality for a real-valued martingale along a monotone
grid. -/
theorem Martingale.integral_sup_grid_sq_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Preorder ι] {ℱ : Filtration ι mΩ} {M : ι → Ω → ℝ} (hM : Martingale M ℱ μ)
    {g : ℕ → ι} (hg : Monotone g) (N : ℕ) (hM2 : MemLp (M (g N)) 2 μ) :
    ∫ ω, (Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one
        (fun k ↦ |M (g k) ω|)) ^ 2 ∂μ ≤
      4 * ∫ ω, (M (g N) ω) ^ 2 ∂μ := by
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have h := Martingale.integral_sup_grid_abs_rpow_le hM hg N one_lt_two (h2 ▸ hM2)
  have hconst : ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by norm_num
  rw [hconst] at h
  simpa only [Real.rpow_two, sq_abs] using h

/-- Discrete-grid Doob $L^4$ maximal inequality for a real-valued martingale along a monotone
grid. -/
theorem Martingale.integral_sup_grid_pow_four_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Preorder ι] {ℱ : Filtration ι mΩ} {M : ι → Ω → ℝ} (hM : Martingale M ℱ μ)
    {g : ℕ → ι} (hg : Monotone g) (N : ℕ) (hM4 : MemLp (M (g N)) 4 μ) :
    ∫ ω, (Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one
        (fun k ↦ |M (g k) ω|)) ^ 4 ∂μ ≤
      (256 / 81 : ℝ) * ∫ ω, (M (g N) ω) ^ 4 ∂μ := by
  have h4 : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by norm_num
  have h := Martingale.integral_sup_grid_abs_rpow_le hM hg N (by norm_num : (1 : ℝ) < 4) (h4 ▸ hM4)
  have hconst : ((4 : ℝ) / (4 - 1)) ^ (4 : ℝ) = 256 / 81 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [hconst] at h
  have hpow : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) := fun x ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa only [hpow, show ∀ x : ℝ, |x| ^ (4 : ℕ) = x ^ (4 : ℕ) by
    intro x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] using h

end DiscreteGridDoob

/-! ### Elementary integral and martingale-increment helpers -/

section Helpers

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  set A := ∫ ω, f ω ^ 2 ∂μ; set B := ∫ ω, g ω ^ 2 ∂μ; set I := ∫ ω, f ω * g ω ∂μ
  have hA : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A - 2 * c * I + B := fun c ↦ by
    have h1 : 0 ≤ ∫ ω, (c * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have h2 : (fun ω ↦ (c * f ω - g ω) ^ 2) =
        fun ω ↦ c ^ 2 * f ω ^ 2 - 2 * c * (f ω * g ω) + g ω ^ 2 := by ext ω; ring
    have hsub : Integrable (fun ω ↦ c ^ 2 * f ω ^ 2 - 2 * c * (f ω * g ω)) μ :=
      (hf2.const_mul (c ^ 2)).sub (hfg.const_mul (2 * c))
    rw [h2, integral_add hsub hg2, integral_sub (hf2.const_mul (c ^ 2)) (hfg.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  by_cases hA0 : A = 0
  · have hI0 : I = 0 := by
      by_contra hIne
      have hq := hquad ((B + 1) / (2 * I))
      rw [hA0, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((B + 1) / (2 * I)) * I = B + 1 := by field_simp [hIne]
      linarith
    rw [hI0]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have hApos : 0 < A := hA.lt_of_ne' hA0
    have hmul := mul_nonneg hApos.le (hquad (I / A))
    have hsq : I ^ 2 ≤ A * B := by
      have hsimp : A * ((I / A) ^ 2 * A - 2 * (I / A) * I + B) = A * B - I ^ 2 := by
        field_simp [hApos.ne']; ring
      linarith
    calc I ≤ |I| := le_abs_self I
      _ = Real.sqrt (I ^ 2) := (Real.sqrt_sq_eq_abs I).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

private lemma integrable_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs] using hC ω)

private lemma memLp_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {p : ℝ≥0∞}
    (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    MemLp f p μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs] using hC ω)

private lemma integrable_mul_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    {Cf Cg : ℝ} (hCf : ∀ ω, |f ω| ≤ Cf) (hCg : ∀ ω, |g ω| ≤ Cg) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  integrable_of_abs_le (hf.mul hg) (C := Cf * Cg) fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hCf ω) (hCg ω) (abs_nonneg _) ((abs_nonneg _).trans (hCf ω))

private lemma abs_pow_le_of_le {a C : ℝ} (h : |a| ≤ C) (n : ℕ) : |a ^ n| ≤ C ^ n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n

private lemma abs_sub_le_two_mul {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |a - b| ≤ 2 * C := by
  calc |a - b| ≤ |a| + |b| := abs_sub a b
    _ ≤ C + C := add_le_add ha hb
    _ = 2 * C := by ring

private lemma martingale_integral_mul_sub_eq_zero
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Preorder ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ} (hX : Martingale X ℱ μ)
    {s u : ι} (hsu : s ≤ u) {H : Ω → ℝ} (hH : StronglyMeasurable[ℱ s] H)
    (hint : Integrable (fun ω ↦ H ω * (X u ω - X s ω)) μ) :
    ∫ ω, H ω * (X u ω - X s ω) ∂μ = 0 := by
  rw [← integral_condExp (ℱ.le s)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hH hint
    ((hX.integrable u).sub (hX.integrable s)),
    condExp_sub (hX.integrable u) (hX.integrable s) (ℱ s),
    hX.condExp_ae_eq hsu,
    (condExp_of_stronglyMeasurable (ℱ.le s) (hX.stronglyMeasurable s)
      (hX.integrable s)).eventuallyEq] with ω hp hsub h1 h2
  change μ[fun x ↦ H x * (X u x - X s x) | ℱ s] ω = 0
  rw [show μ[fun x ↦ H x * (X u x - X s x) | ℱ s] ω = H ω * μ[X u - X s | ℱ s] ω from hp]
  simp only [Pi.sub_apply, hsub, h1, h2, sub_self, mul_zero]

private lemma quadVar_stronglyMeasurable
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
    {ℱ : Filtration ι mΩ} {M Q : ι → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hN : Martingale (fun s ω ↦ (M s ω) ^ 2 - Q s ω) ℱ μ) (s : ι) :
    StronglyMeasurable[ℱ s] (Q s) := by
  have heq : Q s = fun ω ↦ (M s ω) ^ 2 - ((M s ω) ^ 2 - Q s ω) := by ext ω; ring
  rw [heq]; exact ((hM.stronglyMeasurable s).pow 2).sub (hN.stronglyMeasurable s)

private lemma integral_mul_sq_sub_eq_quadVar
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Preorder ι] {ℱ : Filtration ι mΩ} {M Q : ι → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hN : Martingale (fun s ω ↦ (M s ω) ^ 2 - Q s ω) ℱ μ)
    {BM BQ : ℝ} (hBM : ∀ s ω, |M s ω| ≤ BM) (hBQ : ∀ s ω, |Q s ω| ≤ BQ)
    {s u : ι} (hsu : s ≤ u) {H : Ω → ℝ} (hH : StronglyMeasurable[ℱ s] H)
    {BH : ℝ} (hBH : ∀ ω, |H ω| ≤ BH) :
    ∫ ω, H ω * (M u ω - M s ω) ^ 2 ∂μ = ∫ ω, H ω * (Q u ω - Q s ω) ∂μ := by
  have hMs := (hM.stronglyMeasurable s).mono (ℱ.le s)
  have hMu := (hM.stronglyMeasurable u).mono (ℱ.le u)
  have hQs := (quadVar_stronglyMeasurable hM hN s).mono (ℱ.le s)
  have hQu := (quadVar_stronglyMeasurable hM hN u).mono (ℱ.le u)
  have hH' := hH.mono (ℱ.le s)
  have hN_le : ∀ r ω, |(M r ω) ^ 2 - Q r ω| ≤ BM ^ 2 + BQ := fun r ω ↦
    (abs_sub _ _).trans (add_le_add (abs_pow_le_of_le (hBM r ω) 2) (hBQ r ω))
  have hint1 : Integrable (fun ω ↦
      H ω * (((M u ω) ^ 2 - Q u ω) - ((M s ω) ^ 2 - Q s ω))) μ :=
    integrable_mul_of_abs_le hH' (((hMu.pow 2).sub hQu).sub ((hMs.pow 2).sub hQs)) hBH
      fun ω ↦ abs_sub_le_two_mul (hN_le u ω) (hN_le s ω)
  have hint2 : Integrable (fun ω ↦ (2 * H ω * M s ω) * (M u ω - M s ω)) μ :=
    integrable_mul_of_abs_le ((stronglyMeasurable_const.mul hH').mul hMs) (hMu.sub hMs)
      (Cf := 2 * BH * BM) (fun ω ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hBH_nn : 0 ≤ BH := (abs_nonneg _).trans (hBH ω)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hBH ω) (by norm_num)) (hBM s ω)
          (abs_nonneg _) (by linarith))
      fun ω ↦ abs_sub_le_two_mul (hBM u ω) (hBM s ω)
  have hint3 : Integrable (fun ω ↦ H ω * (Q u ω - Q s ω)) μ :=
    integrable_mul_of_abs_le hH' (hQu.sub hQs) hBH
      fun ω ↦ abs_sub_le_two_mul (hBQ u ω) (hBQ s ω)
  have hdecomp : (fun ω ↦ H ω * (M u ω - M s ω) ^ 2) =
      fun ω ↦ H ω * (((M u ω) ^ 2 - Q u ω) - ((M s ω) ^ 2 - Q s ω)) -
        (2 * H ω * M s ω) * (M u ω - M s ω) + H ω * (Q u ω - Q s ω) := by ext ω; ring
  have hint12 : Integrable (fun ω ↦ H ω * (((M u ω) ^ 2 - Q u ω) - ((M s ω) ^ 2 - Q s ω)) -
      (2 * H ω * M s ω) * (M u ω - M s ω)) μ := hint1.sub hint2
  rw [hdecomp, integral_add hint12 hint3, integral_sub hint1 hint2]
  have hz1 := martingale_integral_mul_sub_eq_zero hN hsu hH hint1
  have hz2 := martingale_integral_mul_sub_eq_zero hM hsu
    (H := fun ω ↦ 2 * H ω * M s ω)
    ((stronglyMeasurable_const.mul hH).mul (hM.stronglyMeasurable s)) hint2
  linarith

private def uniformGrid {T : ℝ} (t : Set.Icc (0 : ℝ) T) (N : ℕ) (k : ℕ) :
    Set.Icc (0 : ℝ) T :=
  ⟨min (t : ℝ) ((k : ℝ) * (t : ℝ) / (N : ℝ)),
    le_min t.2.1 (div_nonneg (mul_nonneg (Nat.cast_nonneg k) t.2.1) (Nat.cast_nonneg N)),
    (min_le_left _ _).trans t.2.2⟩

private lemma uniformGrid_mono {T : ℝ} (t : Set.Icc (0 : ℝ) T) (N : ℕ) :
    Monotone (uniformGrid t N) := fun i j hij ↦ by
  change min (t : ℝ) ((i : ℝ) * (t : ℝ) / (N : ℝ)) ≤ min (t : ℝ) ((j : ℝ) * (t : ℝ) / (N : ℝ))
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) t.2.1) (Nat.cast_nonneg N))

private lemma uniformGrid_zero {T : ℝ} (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) (N : ℕ) :
    uniformGrid t N 0 = ⟨0, le_rfl, hT⟩ := by
  ext; simp [uniformGrid, t.2.1]

private lemma uniformGrid_self {T : ℝ} (t : Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 0 < N) :
    uniformGrid t N N = t := by
  ext
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [uniformGrid, mul_div_cancel_left₀ _ hNne]

private lemma uniformGrid_val_of_le {T : ℝ} (t : Set.Icc (0 : ℝ) T) {N k : ℕ}
    (hN : 0 < N) (hk : k ≤ N) :
    (uniformGrid t N k : ℝ) = (k : ℝ) * (t : ℝ) / (N : ℝ) := by
  refine min_eq_right ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN), mul_comm (t : ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) t.2.1

private lemma pureJump_partition_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {M Q : Set.Icc (0 : ℝ) T → Ω → ℝ} (t : Set.Icc (0 : ℝ) T)
    (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M ⟨0, le_rfl, hT⟩ ω = 0)
    (hN : Martingale (fun s ω ↦ (M s ω) ^ 2 - Q s ω) ℱ μ)
    (hQ0 : ∀ ω, Q ⟨0, le_rfl, hT⟩ ω = 0)
    (hQ_mono : ∀ ω, Monotone (fun s ↦ Q s ω))
    {BM BQ : ℝ} (hBM : ∀ s ω, |M s ω| ≤ BM) (hBQ : ∀ s ω, |Q s ω| ≤ BQ)
    {B C_drift C_jump : ℝ}
    (hjump : ∀ (N : ℕ) (_ : 0 < N) (k : ℕ) (_ : k < N)
      (tk tk1 : Set.Icc (0 : ℝ) T),
      (tk : ℝ) = (k : ℝ) * (t : ℝ) / (N : ℝ) →
      (tk1 : ℝ) = ((k + 1 : ℕ) : ℝ) * (t : ℝ) / (N : ℝ) →
      μ.real {ω | 2 * B + C_drift * ((t : ℝ) / (N : ℝ)) < |M tk1 ω - M tk ω|} ≤
        C_jump * ((t : ℝ) / (N : ℝ)) ^ 2)
    {N : ℕ} (hNpos : 0 < N) :
    ∫ ω, (M t ω) ^ 4 ∂μ ≤
      (128 / 9 : ℝ) * Real.sqrt (∫ ω, (M t ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (Q t ω) ^ 2 ∂μ) +
      3 * (2 * B + C_drift * ((t : ℝ) / (N : ℝ))) ^ 2 * ∫ ω, Q t ω ∂μ +
      3 * (2 * BM) ^ 4 * C_jump * (t : ℝ) ^ 2 / (N : ℝ) := by
  let g := uniformGrid t N
  have hg : Monotone g := uniformGrid_mono t N
  have hg0 : g 0 = ⟨0, le_rfl, hT⟩ := uniformGrid_zero hT t N
  have hgN : g N = t := uniformGrid_self t hNpos
  let d : ℕ → Ω → ℝ := fun k ω ↦ M (g (k + 1)) ω - M (g k) ω
  let Mstar : Ω → ℝ := fun ω ↦
    Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one (fun k ↦ |M (g k) ω|)
  have hM_sm : ∀ s, StronglyMeasurable (M s) := fun s ↦ (hM.stronglyMeasurable s).mono (ℱ.le s)
  have hQ_sm : ∀ s, StronglyMeasurable (Q s) :=
    fun s ↦ (quadVar_stronglyMeasurable hM hN s).mono (ℱ.le s)
  have hd_sm : ∀ k, StronglyMeasurable (d k) := fun k ↦ (hM_sm (g (k + 1))).sub (hM_sm (g k))
  have hd_le : ∀ k ω, |d k ω| ≤ 2 * BM := fun k ω ↦ abs_sub_le_two_mul (hBM _ ω) (hBM _ ω)
  have hMstar_sm : StronglyMeasurable Mstar := by
    have heq : Mstar = Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one
        (fun k ω ↦ |M (g k) ω|) := by ext ω; simp [Mstar, Finset.sup'_apply]
    rw [heq]
    exact Finset.sup'_induction _ _ (fun _ hf _ hg' ↦ hf.sup hg')
      fun k _ ↦ continuous_abs.comp_stronglyMeasurable (hM_sm (g k))
  have hMstar_le : ∀ ω, |Mstar ω| ≤ BM := fun ω ↦ by
    have hnn : 0 ≤ Mstar ω := (abs_nonneg (M (g 0) ω)).trans
      (Finset.le_sup' (fun k ↦ |M (g k) ω|) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
    rw [abs_of_nonneg hnn]
    exact Finset.sup'_le _ _ fun k _ ↦ hBM (g k) ω
  have hint_M4 : Integrable (fun ω ↦ (M t ω) ^ 4) μ :=
    integrable_of_abs_le ((hM_sm t).pow 4) fun ω ↦ abs_pow_le_of_le (hBM t ω) 4
  have hint_Q2 : Integrable (fun ω ↦ (Q t ω) ^ 2) μ :=
    integrable_of_abs_le ((hQ_sm t).pow 2) fun ω ↦ abs_pow_le_of_le (hBQ t ω) 2
  have hint_s1 : ∀ k, Integrable (fun ω ↦ M (g k) ω ^ 3 * d k ω) μ := fun k ↦
    integrable_mul_of_abs_le ((hM_sm (g k)).pow 3) (hd_sm k)
      (fun ω ↦ abs_pow_le_of_le (hBM (g k) ω) 3) (hd_le k)
  have hint_s2 : ∀ k, Integrable (fun ω ↦ M (g k) ω ^ 2 * d k ω ^ 2) μ := fun k ↦
    integrable_mul_of_abs_le ((hM_sm (g k)).pow 2) ((hd_sm k).pow 2)
      (fun ω ↦ abs_pow_le_of_le (hBM (g k) ω) 2) (fun ω ↦ abs_pow_le_of_le (hd_le k ω) 2)
  have hint_s3 : ∀ k, Integrable (fun ω ↦ d k ω ^ 4) μ := fun k ↦
    integrable_of_abs_le ((hd_sm k).pow 4) fun ω ↦ abs_pow_le_of_le (hd_le k ω) 4
  have hint_d2 : ∀ k, Integrable (fun ω ↦ d k ω ^ 2) μ := fun k ↦
    integrable_of_abs_le ((hd_sm k).pow 2) fun ω ↦ abs_pow_le_of_le (hd_le k ω) 2
  have hstep_int : ∫ ω, (M t ω) ^ 4 ∂μ ≤
      8 * ∑ k ∈ Finset.range N, ∫ ω, M (g k) ω ^ 2 * d k ω ^ 2 ∂μ +
      3 * ∑ k ∈ Finset.range N, ∫ ω, d k ω ^ 4 ∂μ := by
    have hint_k : ∀ k, Integrable (fun ω ↦ 4 * M (g k) ω ^ 3 * d k ω +
        8 * M (g k) ω ^ 2 * d k ω ^ 2 + 3 * d k ω ^ 4) μ := fun k ↦
      ((by simpa only [mul_assoc] using (hint_s1 k).const_mul 4 :
          Integrable (fun ω ↦ 4 * M (g k) ω ^ 3 * d k ω) μ).add
        (by simpa only [mul_assoc] using (hint_s2 k).const_mul 8 :
          Integrable (fun ω ↦ 8 * M (g k) ω ^ 2 * d k ω ^ 2) μ)).add ((hint_s3 k).const_mul 3)
    have htele : ∀ ω, (M t ω) ^ 4 ≤ ∑ k ∈ Finset.range N,
        (4 * M (g k) ω ^ 3 * d k ω + 8 * M (g k) ω ^ 2 * d k ω ^ 2 + 3 * d k ω ^ 4) := fun ω ↦ by
      have hsum := Finset.sum_range_sub (fun k ↦ (M (g k) ω) ^ 4) N
      rw [hgN, hg0, hM0 ω, zero_pow (by norm_num : 4 ≠ 0), sub_zero] at hsum
      rw [← hsum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hdiff : 4 * M (g k) ω ^ 3 * d k ω + 8 * M (g k) ω ^ 2 * d k ω ^ 2 + 3 * d k ω ^ 4 -
          ((M (g (k + 1)) ω) ^ 4 - (M (g k) ω) ^ 4) =
          2 * d k ω ^ 2 * (M (g k) ω - d k ω) ^ 2 := by simp only [d]; ring
      nlinarith [sq_nonneg (d k ω), sq_nonneg (M (g k) ω - d k ω)]
    have hle := integral_mono hint_M4 (integrable_finsetSum _ fun k _ ↦ hint_k k) htele
    rw [integral_finsetSum _ fun k _ ↦ hint_k k] at hle
    have hterm : ∀ k ∈ Finset.range N,
        ∫ ω, (4 * M (g k) ω ^ 3 * d k ω + 8 * M (g k) ω ^ 2 * d k ω ^ 2 + 3 * d k ω ^ 4) ∂μ =
        8 * ∫ ω, M (g k) ω ^ 2 * d k ω ^ 2 ∂μ + 3 * ∫ ω, d k ω ^ 4 ∂μ := fun k _ ↦ by
      have h1 : Integrable (fun ω ↦ 4 * M (g k) ω ^ 3 * d k ω) μ := by
        simpa only [mul_assoc] using (hint_s1 k).const_mul 4
      have h2 : Integrable (fun ω ↦ 8 * M (g k) ω ^ 2 * d k ω ^ 2) μ := by
        simpa only [mul_assoc] using (hint_s2 k).const_mul 8
      have h12 : Integrable (fun ω ↦ 4 * M (g k) ω ^ 3 * d k ω +
          8 * M (g k) ω ^ 2 * d k ω ^ 2) μ := h1.add h2
      rw [integral_add h12 ((hint_s3 k).const_mul 3), integral_add h1 h2]
      have h1eq : ∫ ω, 4 * M (g k) ω ^ 3 * d k ω ∂μ = 0 := by
        have : (fun ω ↦ 4 * M (g k) ω ^ 3 * d k ω) = fun ω ↦ 4 * (M (g k) ω ^ 3 * d k ω) := by
          ext ω; ring
        have hzero : ∫ ω, M (g k) ω ^ 3 * d k ω ∂μ = 0 :=
          martingale_integral_mul_sub_eq_zero hM (hg (Nat.le_succ k))
            (H := fun ω ↦ M (g k) ω ^ 3) ((hM.stronglyMeasurable (g k)).pow 3) (hint_s1 k)
        rw [this, integral_const_mul, hzero, mul_zero]
      have h2eq : ∫ ω, 8 * M (g k) ω ^ 2 * d k ω ^ 2 ∂μ =
          8 * ∫ ω, M (g k) ω ^ 2 * d k ω ^ 2 ∂μ := by
        have : (fun ω ↦ 8 * M (g k) ω ^ 2 * d k ω ^ 2) =
            fun ω ↦ 8 * (M (g k) ω ^ 2 * d k ω ^ 2) := by ext ω; ring
        rw [this, integral_const_mul]
      rw [h1eq, zero_add, h2eq, integral_const_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at hle
    exact hle
  have htermA : 8 * ∑ k ∈ Finset.range N, ∫ ω, M (g k) ω ^ 2 * d k ω ^ 2 ∂μ ≤
      (128 / 9 : ℝ) * Real.sqrt (∫ ω, (M t ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (Q t ω) ^ 2 ∂μ) := by
    have hqv_eq : ∑ k ∈ Finset.range N, ∫ ω, M (g k) ω ^ 2 * d k ω ^ 2 ∂μ =
        ∑ k ∈ Finset.range N, ∫ ω, M (g k) ω ^ 2 * (Q (g (k + 1)) ω - Q (g k) ω) ∂μ :=
      Finset.sum_congr rfl fun k _ ↦
        integral_mul_sq_sub_eq_quadVar hM hN hBM hBQ (hg (Nat.le_succ k))
          ((hM.stronglyMeasurable (g k)).pow 2) fun ω ↦ abs_pow_le_of_le (hBM (g k) ω) 2
    have hint_qv : ∀ k, Integrable (fun ω ↦ M (g k) ω ^ 2 * (Q (g (k + 1)) ω - Q (g k) ω)) μ :=
      fun k ↦ integrable_mul_of_abs_le ((hM_sm (g k)).pow 2) ((hQ_sm (g (k + 1))).sub (hQ_sm (g k)))
        (fun ω ↦ abs_pow_le_of_le (hBM (g k) ω) 2) fun ω ↦ abs_sub_le_two_mul (hBQ _ ω) (hBQ _ ω)
    have hint_MstarQ : Integrable (fun ω ↦ Mstar ω ^ 2 * Q t ω) μ :=
      integrable_mul_of_abs_le (hMstar_sm.pow 2) (hQ_sm t)
        (fun ω ↦ abs_pow_le_of_le (hMstar_le ω) 2) (hBQ t)
    have hdom : ∑ k ∈ Finset.range N, ∫ ω, M (g k) ω ^ 2 * (Q (g (k + 1)) ω - Q (g k) ω) ∂μ ≤
        ∫ ω, Mstar ω ^ 2 * Q t ω ∂μ := by
      rw [← integral_finsetSum _ fun k _ ↦ hint_qv k]
      refine integral_mono (integrable_finsetSum _ fun k _ ↦ hint_qv k) hint_MstarQ fun ω ↦ ?_
      calc ∑ k ∈ Finset.range N, M (g k) ω ^ 2 * (Q (g (k + 1)) ω - Q (g k) ω)
          ≤ ∑ k ∈ Finset.range N, Mstar ω ^ 2 * (Q (g (k + 1)) ω - Q (g k) ω) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
              (by rw [← sq_abs (M (g k) ω)]
                  exact pow_le_pow_left₀ (abs_nonneg _) (Finset.le_sup' (fun j ↦ |M (g j) ω|)
                    (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))) 2)
              (sub_nonneg.mpr (hQ_mono ω (hg (Nat.le_succ k))))
        _ = Mstar ω ^ 2 * ∑ k ∈ Finset.range N, (Q (g (k + 1)) ω - Q (g k) ω) := by
            rw [← Finset.mul_sum]
        _ = Mstar ω ^ 2 * Q t ω := by
            rw [Finset.sum_range_sub (fun k ↦ Q (g k) ω) N, hgN, hg0, hQ0 ω, sub_zero]
    have hint_Mstar4 : Integrable (fun ω ↦ (Mstar ω ^ 2) ^ 2) μ :=
      integrable_of_abs_le ((hMstar_sm.pow 2).pow 2) fun ω ↦
        abs_pow_le_of_le (abs_pow_le_of_le (hMstar_le ω) 2) 2
    have hdoob4 : ∫ ω, (Mstar ω ^ 2) ^ 2 ∂μ ≤ (256 / 81 : ℝ) * ∫ ω, (M t ω) ^ 4 ∂μ := by
      rw [show (fun ω ↦ (Mstar ω ^ 2) ^ 2) = fun ω ↦ Mstar ω ^ 4 by ext ω; ring, ← hgN]
      exact Martingale.integral_sup_grid_pow_four_le hM hg N
        (memLp_of_abs_le (hM_sm (g N)) (hBM (g N)))
    have hsqrt_doob : Real.sqrt (∫ ω, (Mstar ω ^ 2) ^ 2 ∂μ) ≤
        (16 / 9 : ℝ) * Real.sqrt (∫ ω, (M t ω) ^ 4 ∂μ) := by
      calc Real.sqrt (∫ ω, (Mstar ω ^ 2) ^ 2 ∂μ)
          ≤ Real.sqrt ((256 / 81 : ℝ) * ∫ ω, (M t ω) ^ 4 ∂μ) := Real.sqrt_le_sqrt hdoob4
        _ = Real.sqrt (256 / 81 : ℝ) * Real.sqrt (∫ ω, (M t ω) ^ 4 ∂μ) :=
            Real.sqrt_mul (by norm_num) _
        _ = (16 / 9 : ℝ) * Real.sqrt (∫ ω, (M t ω) ^ 4 ∂μ) := by
            congr 1; rw [show (256 / 81 : ℝ) = (16 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hcs' : ∫ ω, Mstar ω ^ 2 * Q t ω ∂μ ≤
        (16 / 9 : ℝ) * Real.sqrt (∫ ω, (M t ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (Q t ω) ^ 2 ∂μ) :=
      (integral_mul_le_sqrt_mul_sqrt hint_Mstar4 hint_Q2 hint_MstarQ).trans
        (mul_le_mul_of_nonneg_right hsqrt_doob (Real.sqrt_nonneg _))
    rw [hqv_eq]; linarith
  have htermB : 3 * ∑ k ∈ Finset.range N, ∫ ω, d k ω ^ 4 ∂μ ≤
      3 * (2 * B + C_drift * ((t : ℝ) / (N : ℝ))) ^ 2 * ∫ ω, Q t ω ∂μ +
      3 * (2 * BM) ^ 4 * C_jump * (t : ℝ) ^ 2 / (N : ℝ) := by
    set L := 2 * B + C_drift * ((t : ℝ) / (N : ℝ))
    have hstep_d4 : ∀ k ∈ Finset.range N, ∫ ω, d k ω ^ 4 ∂μ ≤
        L ^ 2 * ∫ ω, (Q (g (k + 1)) ω - Q (g k) ω) ∂μ +
        (2 * BM) ^ 4 * (C_jump * ((t : ℝ) / (N : ℝ)) ^ 2) := fun k hk ↦ by
      have hklt : k < N := Finset.mem_range.mp hk
      let Ak : Set Ω := {ω | L < |d k ω|}
      have hAk_meas : MeasurableSet Ak :=
        measurableSet_lt measurable_const
          (continuous_abs.comp_stronglyMeasurable (hd_sm k)).measurable
      have hint_ind : Integrable (Ak.indicator (fun _ : Ω ↦ (2 * BM) ^ 4)) μ :=
        (integrable_const _).indicator hAk_meas
      have hint_sum : Integrable (fun ω ↦ L ^ 2 * d k ω ^ 2 +
          Ak.indicator (fun _ : Ω ↦ (2 * BM) ^ 4) ω) μ :=
            ((hint_d2 k).const_mul (L ^ 2)).add hint_ind
      have hpt : ∀ ω, d k ω ^ 4 ≤ L ^ 2 * d k ω ^ 2 + Ak.indicator (fun _ ↦ (2 * BM) ^ 4) ω :=
        fun ω ↦ by
          by_cases hmem : ω ∈ Ak
          · rw [Set.indicator_of_mem hmem]
            have hbd : d k ω ^ 4 ≤ (2 * BM) ^ 4 := by
              rw [show d k ω ^ 4 = |d k ω| ^ 4 by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
              exact pow_le_pow_left₀ (abs_nonneg _) (hd_le k ω) 4
            have hnn : 0 ≤ L ^ 2 * d k ω ^ 2 := by positivity
            linarith
          · rw [Set.indicator_of_notMem hmem, add_zero]
            have hsq : d k ω ^ 2 ≤ L ^ 2 := by
              rw [← sq_abs (d k ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hmem) 2
            calc d k ω ^ 4 = d k ω ^ 2 * d k ω ^ 2 := by ring
              _ ≤ L ^ 2 * d k ω ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have hmono := integral_mono (hint_s3 k) hint_sum hpt
      rw [integral_add ((hint_d2 k).const_mul (L ^ 2)) hint_ind, integral_const_mul,
        integral_indicator_const _ hAk_meas, smul_eq_mul] at hmono
      have hd2_eq : ∫ ω, d k ω ^ 2 ∂μ = ∫ ω, (Q (g (k + 1)) ω - Q (g k) ω) ∂μ := by
        simpa only [one_mul] using integral_mul_sq_sub_eq_quadVar hM hN hBM hBQ
          (hg (Nat.le_succ k)) (stronglyMeasurable_const (b := (1 : ℝ))) (BH := 1)
          fun _ ↦ by norm_num
      have hAk_le := hjump N hNpos k hklt (g k) (g (k + 1))
        (uniformGrid_val_of_le t hNpos hklt.le) (uniformGrid_val_of_le t hNpos hklt)
      have hind_le : μ.real Ak * (2 * BM) ^ 4 ≤
          (2 * BM) ^ 4 * (C_jump * ((t : ℝ) / (N : ℝ)) ^ 2) := by
        rw [mul_comm (μ.real Ak)]; exact mul_le_mul_of_nonneg_left hAk_le (by positivity)
      rw [hd2_eq] at hmono; linarith
    have hsum_le := Finset.sum_le_sum hstep_d4
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum_le
    have hint_Qdiff : ∀ k, Integrable (fun ω ↦ Q (g (k + 1)) ω - Q (g k) ω) μ := fun k ↦
      (integrable_of_abs_le (hQ_sm (g (k + 1))) (hBQ _)).sub
        (integrable_of_abs_le (hQ_sm (g k)) (hBQ _))
    have hQ_sum : ∑ k ∈ Finset.range N, ∫ ω, (Q (g (k + 1)) ω - Q (g k) ω) ∂μ =
        ∫ ω, Q t ω ∂μ := by
      rw [← integral_finsetSum _ fun k _ ↦ hint_Qdiff k]
      congr 1; ext ω
      rw [Finset.sum_range_sub (fun k ↦ Q (g k) ω) N, hgN, hg0, hQ0 ω, sub_zero]
    rw [hQ_sum] at hsum_le
    have htail_eq : 3 * ((N : ℝ) * ((2 * BM) ^ 4 * (C_jump * ((t : ℝ) / (N : ℝ)) ^ 2))) =
        3 * (2 * BM) ^ 4 * C_jump * (t : ℝ) ^ 2 / (N : ℝ) := by
      field_simp [Nat.cast_ne_zero.mpr hNpos.ne']
    linarith
  linarith

end Helpers

/-! ### Dittrich–Gärtner pure-jump $L^4$ Burkholder–Davis–Gundy inequalities -/

section PureJumpQuartic

/-- **Sharp Dittrich–Gärtner pure-jump $L^4$ Burkholder–Davis–Gundy inequality**: for a uniformly
bounded martingale `M` starting at `0` with predictable quadratic variation `Q` (`Q 0 = 0`,
`Q` nondecreasing, `M ^ 2 - Q` a martingale) whose increments on uniform partitions exceed
`2 * B + C_drift * (t / N)` with probability at most `C_jump * (t / N) ^ 2`,
`∫ (M t)^4 ≤ (16384 / 81) * ∫ (Q t)^2 + 24 * B^2 * ∫ Q t`. -/
theorem Martingale.integral_pow_four_le_of_quadVar_pureJump_sharp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {M Q : Set.Icc (0 : ℝ) T → Ω → ℝ} (t : Set.Icc (0 : ℝ) T)
    (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M ⟨0, le_rfl, hT⟩ ω = 0)
    (hN : Martingale (fun s ω ↦ (M s ω) ^ 2 - Q s ω) ℱ μ)
    (hQ0 : ∀ ω, Q ⟨0, le_rfl, hT⟩ ω = 0)
    (hQ_mono : ∀ ω, Monotone (fun s ↦ Q s ω))
    {BM BQ : ℝ} (hBM : ∀ s ω, |M s ω| ≤ BM) (hBQ : ∀ s ω, |Q s ω| ≤ BQ)
    {B C_drift C_jump : ℝ}
    (hjump : ∀ (N : ℕ) (_ : 0 < N) (k : ℕ) (_ : k < N)
      (tk tk1 : Set.Icc (0 : ℝ) T),
      (tk : ℝ) = (k : ℝ) * (t : ℝ) / (N : ℝ) →
      (tk1 : ℝ) = ((k + 1 : ℕ) : ℝ) * (t : ℝ) / (N : ℝ) →
      μ.real {ω | 2 * B + C_drift * ((t : ℝ) / (N : ℝ)) < |M tk1 ω - M tk ω|} ≤
        C_jump * ((t : ℝ) / (N : ℝ)) ^ 2) :
    ∫ ω, (M t ω) ^ 4 ∂μ ≤
      (16384 / 81 : ℝ) * ∫ ω, (Q t ω) ^ 2 ∂μ + 24 * B ^ 2 * ∫ ω, Q t ω ∂μ := by
  set a := ∫ ω, (M t ω) ^ 4 ∂μ; set q := ∫ ω, (Q t ω) ^ 2 ∂μ; set r := ∫ ω, Q t ω ∂μ
  have ha : 0 ≤ a := integral_nonneg fun ω ↦ by positivity
  have hq : 0 ≤ q := integral_nonneg fun ω ↦ sq_nonneg _
  have hbound : ∀ n : ℕ, a ≤
      (128 / 9 : ℝ) * Real.sqrt a * Real.sqrt q +
      3 * (2 * B + C_drift * ((t : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ 2 * r +
      3 * (2 * BM) ^ 4 * C_jump * (t : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) := fun n ↦
    pureJump_partition_bound hT t hM hM0 hN hQ0 hQ_mono hBM hBQ hjump (Nat.succ_pos n)
  have htend1 : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).comp (tendsto_add_atTop_nat 1)
  have htend2 : Tendsto
      (fun n : ℕ ↦ 3 * (2 * BM) ^ 4 * C_jump * (t : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  have htend_rhs : Tendsto (fun n : ℕ ↦
      (128 / 9 : ℝ) * Real.sqrt a * Real.sqrt q +
      3 * (2 * B + C_drift * ((t : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ 2 * r +
      3 * (2 * BM) ^ 4 * C_jump * (t : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 ((128 / 9 : ℝ) * Real.sqrt a * Real.sqrt q + 12 * B ^ 2 * r)) := by
    have h1 : Tendsto (fun n : ℕ ↦
        3 * (2 * B + C_drift * ((t : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ 2 * r)
        atTop (𝓝 (3 * (2 * B + C_drift * 0) ^ 2 * r)) :=
      (((tendsto_const_nhds.add (tendsto_const_nhds.mul htend1)).pow 2).const_mul 3).mul_const r
    rw [show 3 * (2 * B + C_drift * 0) ^ 2 * r = 12 * B ^ 2 * r by ring] at h1
    simpa only [add_zero] using (tendsto_const_nhds.add h1).add htend2
  have hlim : a ≤ (128 / 9 : ℝ) * Real.sqrt a * Real.sqrt q + 12 * B ^ 2 * r :=
    ge_of_tendsto' htend_rhs hbound
  have hyoung : (128 / 9 : ℝ) * Real.sqrt a * Real.sqrt q ≤
      (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * (16384 / 81 : ℝ) * q := by
    have hsq : 0 ≤ (Real.sqrt a - (128 / 9 : ℝ) * Real.sqrt q) ^ 2 := sq_nonneg _
    have hmul : (Real.sqrt a - (128 / 9 : ℝ) * Real.sqrt q) ^ 2 =
        Real.sqrt a ^ 2 - 2 * ((128 / 9 : ℝ) * Real.sqrt a * Real.sqrt q) +
        (16384 / 81 : ℝ) * Real.sqrt q ^ 2 := by ring
    rw [hmul, Real.sq_sqrt ha, Real.sq_sqrt hq] at hsq
    linarith
  linarith

/-- **Dittrich–Gärtner pure-jump $L^4$ Burkholder–Davis–Gundy inequality** with simplified
constants `256` and `32`. -/
theorem Martingale.integral_pow_four_le_of_quadVar_pureJump
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {M Q : Set.Icc (0 : ℝ) T → Ω → ℝ} (t : Set.Icc (0 : ℝ) T)
    (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M ⟨0, le_rfl, hT⟩ ω = 0)
    (hN : Martingale (fun s ω ↦ (M s ω) ^ 2 - Q s ω) ℱ μ)
    (hQ0 : ∀ ω, Q ⟨0, le_rfl, hT⟩ ω = 0)
    (hQ_mono : ∀ ω, Monotone (fun s ↦ Q s ω))
    {BM BQ : ℝ} (hBM : ∀ s ω, |M s ω| ≤ BM) (hBQ : ∀ s ω, |Q s ω| ≤ BQ)
    {B C_drift C_jump : ℝ}
    (hjump : ∀ (N : ℕ) (_ : 0 < N) (k : ℕ) (_ : k < N)
      (tk tk1 : Set.Icc (0 : ℝ) T),
      (tk : ℝ) = (k : ℝ) * (t : ℝ) / (N : ℝ) →
      (tk1 : ℝ) = ((k + 1 : ℕ) : ℝ) * (t : ℝ) / (N : ℝ) →
      μ.real {ω | 2 * B + C_drift * ((t : ℝ) / (N : ℝ)) < |M tk1 ω - M tk ω|} ≤
        C_jump * ((t : ℝ) / (N : ℝ)) ^ 2) :
    ∫ ω, (M t ω) ^ 4 ∂μ ≤
      256 * ∫ ω, (Q t ω) ^ 2 ∂μ + 32 * B ^ 2 * ∫ ω, Q t ω ∂μ := by
  have hsharp :=
    Martingale.integral_pow_four_le_of_quadVar_pureJump_sharp hT t hM hM0 hN hQ0 hQ_mono
      hBM hBQ hjump
  have hq : 0 ≤ ∫ ω, (Q t ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hr : 0 ≤ ∫ ω, Q t ω ∂μ := integral_nonneg fun ω ↦ by
    change 0 ≤ Q t ω
    rw [← hQ0 ω]; exact hQ_mono ω (show (⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) T) ≤ t from t.2.1)
  have hB2r : 0 ≤ B ^ 2 * ∫ ω, Q t ω ∂μ := mul_nonneg (sq_nonneg B) hr
  linarith

end PureJumpQuartic

/-! ### Non-vacuity witness -/

section Witnesses

-- Nontrivial two-point single-jump martingale witness on `Bool` over `[0, 1]`, demonstrating
-- strict positivity of both sides of the pure-jump $L^4$ Burkholder–Davis–Gundy inequality.
example :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool))
      (M Q : Set.Icc (0 : ℝ) 1 → Bool → ℝ),
      Martingale M ℱ μ ∧
      Martingale (fun s ω ↦ (M s ω) ^ 2 - Q s ω) ℱ μ ∧
      M ⟨1, zero_le_one, le_rfl⟩ true ≠ M ⟨1, zero_le_one, le_rfl⟩ false ∧
      0 < ∫ ω, (M ⟨1, zero_le_one, le_rfl⟩ ω) ^ 4 ∂μ ∧
      0 < ∫ ω, (Q ⟨1, zero_le_one, le_rfl⟩ ω) ^ 2 ∂μ ∧
      0 < ∫ ω, Q ⟨1, zero_le_one, le_rfl⟩ ω ∂μ ∧
      ∫ ω, (M ⟨1, zero_le_one, le_rfl⟩ ω) ^ 4 ∂μ ≤
        256 * ∫ ω, (Q ⟨1, zero_le_one, le_rfl⟩ ω) ^ 2 ∂μ +
          32 * (1 / 2 : ℝ) ^ 2 * ∫ ω, Q ⟨1, zero_le_one, le_rfl⟩ ω ∂μ := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      one_div, ENNReal.inv_two_add_inv_two]
  let mB : MeasurableSpace Bool := inferInstance
  let ℱ : Filtration (Set.Icc (0 : ℝ) 1) mB :=
    ⟨fun s ↦ if (s : ℝ) < 1 / 2 then ⊥ else mB,
     fun s u hsu ↦ by
       dsimp only
       split_ifs with hs hu hu
       · exact le_rfl
       · exact bot_le
       · exfalso; exact hs ((show (s : ℝ) ≤ (u : ℝ) from hsu).trans_lt hu)
       · exact le_rfl,
     fun s ↦ by
       split_ifs
       · exact bot_le
       · exact le_rfl⟩
  let M : Set.Icc (0 : ℝ) 1 → Bool → ℝ :=
    fun s b ↦ if (s : ℝ) < 1 / 2 then 0 else if b then 1 else -1
  let Q : Set.Icc (0 : ℝ) 1 → Bool → ℝ :=
    fun s _ ↦ if (s : ℝ) < 1 / 2 then 0 else 1
  have hint_M : ∀ s, Integrable (M s) μ := fun s ↦
    integrable_of_abs_le Measurable.of_discrete.stronglyMeasurable (C := 1) fun b ↦ by
      simp only [M]; split_ifs <;> norm_num
  have hint_M1 : ∫ b, (if b then (1 : ℝ) else -1) ∂μ = 0 := by
    have hf : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1) (Measure.dirac true) :=
      integrable_of_abs_le Measurable.of_discrete.stronglyMeasurable (C := 1) fun b ↦ by
        cases b <;> norm_num
    have hf' : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1) (Measure.dirac false) :=
      integrable_of_abs_le Measurable.of_discrete.stronglyMeasurable (C := 1) fun b ↦ by
        cases b <;> norm_num
    rw [integral_add_measure (hf.smul_measure (by norm_num)) (hf'.smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    norm_num
  have hM : Martingale M ℱ μ := by
    refine ⟨fun s ↦ ?_, fun s u hsu ↦ ?_⟩
    · by_cases hs : (s : ℝ) < 1 / 2
      · have hFs : ℱ s = ⊥ := by simp only [ℱ, hs, ↓reduceIte]
        have hMs : M s = fun _ ↦ 0 := by ext b; simp only [M, hs, ↓reduceIte]
        rw [hFs, hMs]; exact stronglyMeasurable_const
      · have hFs : ℱ s = mB := by simp only [ℱ, hs, ↓reduceIte]
        rw [hFs]; exact Measurable.of_discrete.stronglyMeasurable
    · change μ[M u | ℱ s] =ᵐ[μ] M s
      by_cases hs : (s : ℝ) < 1 / 2
      · have hFs : ℱ s = ⊥ := by simp only [ℱ, hs, ↓reduceIte]
        have hMs : M s = fun _ ↦ 0 := by ext b; simp only [M, hs, ↓reduceIte]
        rw [hFs, hMs]
        refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le (hint_M u)
          (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun A hA _ ↦ ?_)
          stronglyMeasurable_const.aestronglyMeasurable).symm
        rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
        · simp
        · simp only [integral_zero, setIntegral_univ]
          by_cases hu : (u : ℝ) < 1 / 2
          · simp only [M, hu, ↓reduceIte, integral_zero]
          · simp only [M, hu, ↓reduceIte]; exact hint_M1.symm
      · have hu : ¬ (u : ℝ) < 1 / 2 :=
          fun hlt ↦ hs ((show (s : ℝ) ≤ (u : ℝ) from hsu).trans_lt hlt)
        have hFs : ℱ s = mB := by simp only [ℱ, hs, ↓reduceIte]
        have hEq : M u = M s := by ext b; simp only [M, hs, hu, ↓reduceIte]
        rw [hEq, hFs, condExp_of_stronglyMeasurable le_rfl
          Measurable.of_discrete.stronglyMeasurable (hint_M s)]
  have hN : Martingale (fun s ω ↦ (M s ω) ^ 2 - Q s ω) ℱ μ := by
    have heq : (fun s ω ↦ (M s ω) ^ 2 - Q s ω) = fun _ _ ↦ (0 : ℝ) := by
      ext s b; simp only [M, Q]; split_ifs <;> norm_num
    rw [heq]; exact martingale_const ℱ μ (0 : ℝ)
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hM1_pow4 : (fun b : Bool ↦ (M t1 b) ^ 4) = fun _ ↦ 1 := by
    ext b; cases b <;> simp [M, t1] <;> norm_num
  have hQ1_sq : (fun b : Bool ↦ (Q t1 b) ^ 2) = fun _ ↦ 1 := by
    ext b; simp [Q, t1]; norm_num
  have hQ1 : Q t1 = fun _ ↦ 1 := by ext b; simp [Q, t1]; norm_num
  have hbdg := Martingale.integral_pow_four_le_of_quadVar_pureJump zero_le_one t1 hM
    (fun b ↦ by simp [M]) hN (fun b ↦ by simp [Q])
    (fun b s u hsu ↦ by
      simp only [Q]; split_ifs with hs hu hu
      · exact le_rfl
      · exact zero_le_one
      · exfalso; exact hs ((show (s : ℝ) ≤ (u : ℝ) from hsu).trans_lt hu)
      · exact le_rfl)
    (BM := 1) (BQ := 1)
    (fun s b ↦ by simp only [M]; split_ifs <;> norm_num)
    (fun s b ↦ by simp only [Q]; split_ifs <;> norm_num)
    (B := 1 / 2) (C_drift := 0) (C_jump := 0)
    fun N _ k _ tk tk1 _ _ ↦ by
      have hempty : {b : Bool | 2 * (1 / 2 : ℝ) + 0 * ((t1 : ℝ) / (N : ℝ)) <
          |M tk1 b - M tk b|} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, zero_mul,
          add_zero, M]
        split_ifs <;> norm_num
      rw [hempty, measureReal_empty]; norm_num
  refine ⟨μ, hprob, ℱ, M, Q, hM, hN, ?_, ?_, ?_, ?_, hbdg⟩
  · simp [M]; norm_num
  · rw [hM1_pow4, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]; norm_num
  · rw [hQ1_sq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]; norm_num
  · rw [hQ1, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]; norm_num

end Witnesses

end PaperLib.MeasureTheory
