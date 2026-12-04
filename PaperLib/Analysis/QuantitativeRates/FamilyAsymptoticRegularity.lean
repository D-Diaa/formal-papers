module

public import PaperLib.Analysis.QuantitativeRates.Basic

/-!
# Map and Family Asymptotic Regularity Rates and Product-Form Xu Lemma

This module extends `PaperLib.Analysis.QuantitativeRates.Basic` with quantitative asymptotic
regularity predicates for single mappings and families of mappings, partial-sum and nonnegative
sequence rate characterizations, and the product-form quantitative Xu recurrence lemma:

- `QuantitativeRates.IsRateOfMapAsymptoticRegularity` and
  `QuantitativeRates.IsRateOfFamilyAsymptoticRegularity`, together with their definitional
  unfoldings (`_def`), characterizations (`_iff`, `_iff_le`), monotonicity (`.mono`), topological
  convergence corollaries (`.tendsto`), and identity-map lemmas.
- Nonnegative real rate characterization (`QuantitativeRates.isRateOfConvergence_nonneg_zero_iff`)
  and `Finset.Ioc` series Cauchy modulus characterization
  (`QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc`).
- Product-form quantitative Xu lemma (`QuantitativeRates.isRateOfConvergence_zero_of_rec_prod`) and
  the `(n + d)⁻¹` and `(n + 2)⁻¹` decay rate lemmas
  (`QuantitativeRates.isRateOfConvergence_zero_of_le_div_add`,
  `QuantitativeRates.isRateOfConvergence_zero_of_le_div_add_two`).
- Concrete example and counterexamples.

## Main declarations

- `QuantitativeRates.IsRateOfMapAsymptoticRegularity`,
  `QuantitativeRates.IsRateOfFamilyAsymptoticRegularity`
- `QuantitativeRates.IsRateOfMapAsymptoticRegularity.mono`,
  `QuantitativeRates.IsRateOfMapAsymptoticRegularity.tendsto`,
  `QuantitativeRates.IsRateOfFamilyAsymptoticRegularity.mono`,
  `QuantitativeRates.IsRateOfFamilyAsymptoticRegularity.tendsto`
- `QuantitativeRates.isRateOfConvergence_nonneg_zero_iff`,
  `QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc`
- `QuantitativeRates.isRateOfConvergence_zero_of_rec_prod`,
  `QuantitativeRates.isRateOfConvergence_zero_of_le_div_add`,
  `QuantitativeRates.isRateOfConvergence_zero_of_le_div_add_two`
- Examples: `QuantitativeRates.isRateOfConvergence_xu_prod_example`,
  `QuantitativeRates.not_isRateOfMapAsymptoticRegularity_neg_id`,
  `QuantitativeRates.not_isRateOfFamilyAsymptoticRegularity_const_neg_id`
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace QuantitativeRates

/-! ### 1. Map and Family Asymptotic Regularity Predicates -/

section Predicates

/-- A function `φ : ℕ → ℕ` is a *rate of `T`-asymptotic regularity* for `x : ℕ → X` if it is a
rate of convergence of `n ↦ dist (x n) (T (x n))` to `0`. -/
@[expose]
def IsRateOfMapAsymptoticRegularity {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : ℕ → X)
    (φ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ dist (x n) (T (x n))) 0 φ

/-- A function `φ : ℕ → ℕ` is a *rate of asymptotic regularity* for a sequence of maps
`T : ℕ → X → X` along `x : ℕ → X` if it is a rate of convergence of `n ↦ dist (x n) (T n (x n))`
to `0`. -/
@[expose]
def IsRateOfFamilyAsymptoticRegularity {X : Type*} [PseudoMetricSpace X] (T : ℕ → X → X)
    (x : ℕ → X) (φ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ dist (x n) (T n (x n))) 0 φ

end Predicates

section PredicateAPI

variable {X : Type*} [PseudoMetricSpace X]

theorem isRateOfMapAsymptoticRegularity_def (T : X → X) (x : ℕ → X) (φ : ℕ → ℕ) :
    IsRateOfMapAsymptoticRegularity T x φ =
      IsRateOfConvergence (fun n ↦ dist (x n) (T (x n))) 0 φ := rfl

theorem isRateOfMapAsymptoticRegularity_iff {T : X → X} {x : ℕ → X} {φ : ℕ → ℕ} :
    IsRateOfMapAsymptoticRegularity T x φ ↔
      IsRateOfConvergence (fun n ↦ dist (x n) (T (x n))) 0 φ := Iff.rfl

theorem isRateOfMapAsymptoticRegularity_iff_le {T : X → X} {x : ℕ → X} {φ : ℕ → ℕ} :
    IsRateOfMapAsymptoticRegularity T x φ ↔
      ∀ k n, φ k ≤ n → dist (x n) (T (x n)) ≤ 1 / ((k : ℝ) + 1) := by
  constructor <;> intro h k n hn <;>
    simpa [isRateOfMapAsymptoticRegularity_iff, isRateOfConvergence_iff, Real.dist_eq,
      abs_of_nonneg (dist_nonneg : 0 ≤ dist (x n) (T (x n)))] using h k n hn

theorem isRateOfFamilyAsymptoticRegularity_def (T : ℕ → X → X) (x : ℕ → X) (φ : ℕ → ℕ) :
    IsRateOfFamilyAsymptoticRegularity T x φ =
      IsRateOfConvergence (fun n ↦ dist (x n) (T n (x n))) 0 φ := rfl

theorem isRateOfFamilyAsymptoticRegularity_iff {T : ℕ → X → X} {x : ℕ → X} {φ : ℕ → ℕ} :
    IsRateOfFamilyAsymptoticRegularity T x φ ↔
      IsRateOfConvergence (fun n ↦ dist (x n) (T n (x n))) 0 φ := Iff.rfl

theorem isRateOfFamilyAsymptoticRegularity_iff_le {T : ℕ → X → X} {x : ℕ → X} {φ : ℕ → ℕ} :
    IsRateOfFamilyAsymptoticRegularity T x φ ↔
      ∀ k n, φ k ≤ n → dist (x n) (T n (x n)) ≤ 1 / ((k : ℝ) + 1) := by
  constructor <;> intro h k n hn <;>
    simpa [isRateOfFamilyAsymptoticRegularity_iff, isRateOfConvergence_iff, Real.dist_eq,
      abs_of_nonneg (dist_nonneg : 0 ≤ dist (x n) (T n (x n)))] using h k n hn

/-- Monotonicity for rates of `T`-asymptotic regularity. -/
theorem IsRateOfMapAsymptoticRegularity.mono {T : X → X} {x : ℕ → X} {φ ψ : ℕ → ℕ}
    (hφ : IsRateOfMapAsymptoticRegularity T x φ) (hmono : ∀ k, φ k ≤ ψ k) :
    IsRateOfMapAsymptoticRegularity T x ψ :=
  fun k n hn ↦ hφ k n ((hmono k).trans hn)

/-- Monotonicity for rates of family asymptotic regularity. -/
theorem IsRateOfFamilyAsymptoticRegularity.mono {T : ℕ → X → X} {x : ℕ → X} {φ ψ : ℕ → ℕ}
    (hφ : IsRateOfFamilyAsymptoticRegularity T x φ) (hmono : ∀ k, φ k ≤ ψ k) :
    IsRateOfFamilyAsymptoticRegularity T x ψ :=
  fun k n hn ↦ hφ k n ((hmono k).trans hn)

/-- A sequence admitting a rate of `T`-asymptotic regularity satisfies
`dist (x n) (T (x n)) → 0`. -/
theorem IsRateOfMapAsymptoticRegularity.tendsto {T : X → X} {x : ℕ → X} {φ : ℕ → ℕ}
    (hφ : IsRateOfMapAsymptoticRegularity T x φ) :
    Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) :=
  tendsto_of_isRateOfConvergence hφ

/-- A sequence admitting a rate of family asymptotic regularity satisfies
`dist (x n) (T n (x n)) → 0`. -/
theorem IsRateOfFamilyAsymptoticRegularity.tendsto {T : ℕ → X → X} {x : ℕ → X} {φ : ℕ → ℕ}
    (hφ : IsRateOfFamilyAsymptoticRegularity T x φ) :
    Tendsto (fun n ↦ dist (x n) (T n (x n))) atTop (𝓝 0) :=
  tendsto_of_isRateOfConvergence hφ

/-- The identity map is asymptotically regular along every sequence `x` at every rate `φ`. -/
theorem isRateOfMapAsymptoticRegularity_id (x : ℕ → X) (φ : ℕ → ℕ) :
    IsRateOfMapAsymptoticRegularity id x φ := fun _ _ _ ↦ by
  simp only [id_eq, dist_self]
  positivity

/-- The constant family of identity maps is asymptotically regular along every sequence `x`. -/
theorem isRateOfFamilyAsymptoticRegularity_id (x : ℕ → X) (φ : ℕ → ℕ) :
    IsRateOfFamilyAsymptoticRegularity (fun _ y ↦ y) x φ := fun _ _ _ ↦ by
  simp only [dist_self]
  positivity

end PredicateAPI

/-! ### 2. Nonnegative Sequence and Series Partial-Sum Characterizations -/

section RealHelpers

/-- Characterization of `IsRateOfConvergence a 0 φ` for a nonnegative real sequence `a`. -/
theorem isRateOfConvergence_nonneg_zero_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (φ : ℕ → ℕ) :
    IsRateOfConvergence a 0 φ ↔ ∀ k n, φ k ≤ n → a n ≤ 1 / ((k : ℝ) + 1) := by
  simp only [isRateOfConvergence_iff, Real.dist_eq, sub_zero]
  exact ⟨fun h k n hn ↦ (abs_of_nonneg (ha n)) ▸ h k n hn,
    fun h k n hn ↦ (abs_of_nonneg (ha n)).symm ▸ h k n hn⟩

/-- Characterization of `IsSeriesCauchyModulus` for a nonnegative real sequence `c` in terms of
`Finset.Ioc` partial sums. -/
theorem isSeriesCauchyModulus_iff_sum_Ioc {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (χ : ℕ → ℕ) :
    IsSeriesCauchyModulus c χ ↔
      ∀ k n, χ k ≤ n → ∀ j, ∑ i ∈ Finset.Ioc n (n + j), c i ≤ 1 / ((k : ℝ) + 1) := by
  have hdiff (n j : ℕ) :
      dist (∑ i ∈ Finset.range (n + j + 1), c i) (∑ i ∈ Finset.range (n + 1), c i) =
        ∑ i ∈ Finset.Ioc n (n + j), c i := by
    have hIco : Finset.Ico (n + 1) (n + j + 1) = Finset.Ioc n (n + j) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    have hsplit :
        ∑ i ∈ Finset.range (n + j + 1), c i =
          (∑ i ∈ Finset.range (n + 1), c i) + ∑ i ∈ Finset.Ioc n (n + j), c i := by
      rw [← hIco, Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive c (Nat.zero_le (n + 1)) (by omega)).symm
    have hnonneg : 0 ≤ ∑ i ∈ Finset.Ioc n (n + j), c i :=
      Finset.sum_nonneg fun i _ ↦ hc i
    rw [Real.dist_eq, hsplit, add_sub_cancel_left, abs_of_nonneg hnonneg]
  rw [isSeriesCauchyModulus_def, isCauchyModulus_iff]
  simp_rw [hdiff]
  exact ⟨fun h k n hn j ↦ h k n j hn, fun h k n j hn ↦ h k n hn j⟩

end RealHelpers

/-! ### 3. Product-Form Quantitative Xu Lemma and `(n + d)⁻¹` Decay Rates -/

section RecurrenceLemmas

private lemma rec_prod_add_sum_Ico {s c b : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hb : ∀ n, b n ∈ Set.Icc (0 : ℝ) 1) (hrec : ∀ n, s (n + 1) ≤ b n * s n + c n)
    (N j : ℕ) :
    s (N + j) ≤
      (∏ i ∈ Finset.Ico N (N + j), b i) * s N + ∑ i ∈ Finset.Ico N (N + j), c i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hb0 : 0 ≤ b (N + j) := (hb (N + j)).1
    have hb1 : b (N + j) ≤ 1 := (hb (N + j)).2
    have hsum0 : 0 ≤ ∑ i ∈ Finset.Ico N (N + j), c i := Finset.sum_nonneg fun i _ ↦ hc i
    have hle := hrec (N + j)
    have hmul := mul_le_mul_of_nonneg_left ih hb0
    have hcmul : b (N + j) * (∑ i ∈ Finset.Ico N (N + j), c i) ≤
        ∑ i ∈ Finset.Ico N (N + j), c i := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb1 hsum0
    rw [show N + (j + 1) = (N + j) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega : N ≤ N + j),
      Finset.sum_Ico_succ_top (by omega : N ≤ N + j)]
    linarith

/-- **Quantitative Xu Lemma (product form).** Suppose `s c b : ℕ → ℝ` satisfy
`0 ≤ s n ≤ L`, `0 ≤ c n`, `b n ∈ [0, 1]`, and `s (n + 1) ≤ b n * s n + c n` for all `n`.
If `χ` is a series Cauchy modulus for `c`, `σ` is a rate of convergence of
`n ↦ ∏ i ≤ n, b i` to `0`, and `ψ₀ : ℕ → ℕ` satisfies `0 < ψ₀ k` and
`1 / (ψ₀ k : ℝ) ≤ ∏ i ∈ Finset.range (χ (3 * k + 2) + 1), b i`, then `s` converges to `0` with
rate `k ↦ max (σ (3 * L * (k + 1) * ψ₀ k - 1)) (χ (3 * k + 2) + 1) + 1`. -/
theorem isRateOfConvergence_zero_of_rec_prod
    {s c b : ℕ → ℝ} {L : ℕ} {σ χ ψ₀ : ℕ → ℕ}
    (hs_nonneg : ∀ n, 0 ≤ s n)
    (hs_le : ∀ n, s n ≤ L)
    (hc_nonneg : ∀ n, 0 ≤ c n)
    (hb : ∀ n, b n ∈ Set.Icc (0 : ℝ) 1)
    (hrec : ∀ n, s (n + 1) ≤ b n * s n + c n)
    (hχ : IsSeriesCauchyModulus c χ)
    (hσ : IsRateOfConvergence (fun n ↦ ∏ i ∈ Finset.range (n + 1), b i) 0 σ)
    (hψ₀_pos : ∀ k, 0 < ψ₀ k)
    (hψ₀ : ∀ k, 1 / (ψ₀ k : ℝ) ≤ ∏ i ∈ Finset.range (χ (3 * k + 2) + 1), b i) :
    IsRateOfConvergence s 0
      (fun k ↦ max (σ (3 * L * (k + 1) * ψ₀ k - 1)) (χ (3 * k + 2) + 1) + 1) := by
  rw [isRateOfConvergence_nonneg_zero_iff hs_nonneg]
  intro k n hn
  by_cases hL : L = 0
  · subst hL
    have hsn := hs_le n
    rw [Nat.cast_zero] at hsn
    exact hsn.trans (by positivity)
  · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
    set N : ℕ := χ (3 * k + 2) + 1
    set K : ℕ := 3 * L * (k + 1) * ψ₀ k - 1
    have hN_le : N ≤ n := by omega
    have hn_pos : 1 ≤ n := by omega
    have hσ_le : σ K ≤ n - 1 := by omega
    have hK_ge : 1 ≤ 3 * L * (k + 1) * ψ₀ k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hL_pos) (Nat.succ_pos k)) (hψ₀_pos k)
    have hK_cast : (K : ℝ) + 1 = 3 * (L : ℝ) * ((k : ℝ) + 1) * (ψ₀ k : ℝ) := by
      have hnat : K + 1 = 3 * L * (k + 1) * ψ₀ k := Nat.sub_add_cancel hK_ge
      exact_mod_cast hnat
    have hunroll := rec_prod_add_sum_Ico hc_nonneg hb hrec N (n - N)
    rw [Nat.add_sub_of_le hN_le] at hunroll
    have hprod_nonneg (m : ℕ) : 0 ≤ ∏ i ∈ Finset.range (m + 1), b i :=
      Finset.prod_nonneg fun i _ ↦ (hb i).1
    have hIco_nonneg : 0 ≤ ∏ i ∈ Finset.Ico N n, b i :=
      Finset.prod_nonneg fun i _ ↦ (hb i).1
    have hprod_n :
        ∏ i ∈ Finset.range n, b i ≤ 1 / (3 * (L : ℝ) * ((k : ℝ) + 1) * (ψ₀ k : ℝ)) := by
      have hσ_bd := (isRateOfConvergence_nonneg_zero_iff hprod_nonneg σ).1 hσ K (n - 1) hσ_le
      rw [Nat.sub_add_cancel hn_pos, hK_cast] at hσ_bd
      exact hσ_bd
    have hsplit : (∏ i ∈ Finset.range N, b i) * (∏ i ∈ Finset.Ico N n, b i) =
        ∏ i ∈ Finset.range n, b i := Finset.prod_range_mul_prod_Ico b hN_le
    have hψ_pos : (0 : ℝ) < ψ₀ k := Nat.cast_pos.2 (hψ₀_pos k)
    have hL_real : (0 : ℝ) < L := Nat.cast_pos.2 hL_pos
    have hk_real : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul_ψ :
        (1 / (ψ₀ k : ℝ)) * (∏ i ∈ Finset.Ico N n, b i) ≤
          1 / (3 * (L : ℝ) * ((k : ℝ) + 1) * (ψ₀ k : ℝ)) := by
      calc (1 / (ψ₀ k : ℝ)) * (∏ i ∈ Finset.Ico N n, b i)
          ≤ (∏ i ∈ Finset.range N, b i) * (∏ i ∈ Finset.Ico N n, b i) :=
              mul_le_mul_of_nonneg_right (hψ₀ k) hIco_nonneg
        _ = ∏ i ∈ Finset.range n, b i := hsplit
        _ ≤ 1 / (3 * (L : ℝ) * ((k : ℝ) + 1) * (ψ₀ k : ℝ)) := hprod_n
    have hIco_prod : ∏ i ∈ Finset.Ico N n, b i ≤ 1 / (3 * (L : ℝ) * ((k : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hmul_ψ hψ_pos.le
      calc ∏ i ∈ Finset.Ico N n, b i
          = (ψ₀ k : ℝ) * ((1 / (ψ₀ k : ℝ)) * (∏ i ∈ Finset.Ico N n, b i)) := by
              rw [← mul_assoc, mul_one_div_cancel hψ_pos.ne', one_mul]
        _ ≤ (ψ₀ k : ℝ) * (1 / (3 * (L : ℝ) * ((k : ℝ) + 1) * (ψ₀ k : ℝ))) := hmul
        _ = 1 / (3 * (L : ℝ) * ((k : ℝ) + 1)) := by
              rw [mul_one_div, div_mul_cancel_right₀ hψ_pos.ne', one_div]
    have hterm1 : (∏ i ∈ Finset.Ico N n, b i) * s N ≤ 1 / (3 * ((k : ℝ) + 1)) := by
      calc (∏ i ∈ Finset.Ico N n, b i) * s N
          ≤ (1 / (3 * (L : ℝ) * ((k : ℝ) + 1))) * (L : ℝ) :=
              mul_le_mul hIco_prod (hs_le N) (hs_nonneg N) (by positivity)
        _ = 1 / (3 * ((k : ℝ) + 1)) := by
              rw [one_div_mul_eq_div, mul_assoc, mul_comm (L : ℝ), ← mul_assoc,
                div_mul_cancel_right₀ hL_real.ne', one_div]
    have hterm2 : ∑ i ∈ Finset.Ico N n, c i ≤ 1 / (3 * ((k : ℝ) + 1)) := by
      have hIco_eq :
          Finset.Ico N n =
            Finset.Ioc (χ (3 * k + 2)) (χ (3 * k + 2) + (n - 1 - χ (3 * k + 2))) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_Ioc, N]
        omega
      rw [hIco_eq]
      have hbd := (isSeriesCauchyModulus_iff_sum_Ioc hc_nonneg χ).1 hχ (3 * k + 2)
        (χ (3 * k + 2)) le_rfl (n - 1 - χ (3 * k + 2))
      have hcast3 : ((3 * k + 2 : ℕ) : ℝ) + 1 = 3 * ((k : ℝ) + 1) := by push_cast; ring
      rwa [hcast3] at hbd
    have h23 : 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have hdiff_eq :
          1 / ((k : ℝ) + 1) - (1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1))) =
            1 / (3 * ((k : ℝ) + 1)) := by
        have hk_ne : (k : ℝ) + 1 ≠ 0 := hk_real.ne'
        field_simp [hk_ne]
        ring
      rw [← sub_nonneg, hdiff_eq]
      positivity
    linarith

/-- Explicit convergence rate `k ↦ C * (k + 1) - d` for any nonnegative real sequence bounded by
`C / (n + d)` with `C d : ℕ`. Handles `C = 0` and `C > 0` uniformly. -/
theorem isRateOfConvergence_zero_of_le_div_add {C d : ℕ} {s : ℕ → ℝ}
    (hs_nonneg : ∀ n, 0 ≤ s n) (hs_le : ∀ n, s n ≤ (C : ℝ) / ((n : ℝ) + (d : ℝ))) :
    IsRateOfConvergence s 0 (fun k ↦ C * (k + 1) - d) := by
  rw [isRateOfConvergence_nonneg_zero_iff hs_nonneg]
  intro k n hn
  by_cases hC : C = 0
  · subst hC
    have hsn := hs_le n
    rw [Nat.cast_zero, zero_div] at hsn
    exact hsn.trans (by positivity)
  · have hC_pos : 0 < C * (k + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hC) (Nat.succ_pos k)
    have hmul : C * (k + 1) ≤ n + d := by omega
    have hmul_real : (C : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) + (d : ℝ) := by exact_mod_cast hmul
    have hnd_pos : (0 : ℝ) < (n : ℝ) + (d : ℝ) := by exact_mod_cast hC_pos.trans_le hmul
    have hk_real : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv : (C : ℝ) / ((n : ℝ) + (d : ℝ)) ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ hnd_pos hk_real, one_mul]
      exact hmul_real
    exact (hs_le n).trans hdiv

/-- Explicit convergence rate `k ↦ C * (k + 1) - 2` for any nonnegative real sequence bounded by
`C / (n + 2)` with `C : ℕ`. Handles `C = 0` and `C > 0` uniformly. -/
theorem isRateOfConvergence_zero_of_le_div_add_two {C : ℕ} {s : ℕ → ℝ}
    (hs_nonneg : ∀ n, 0 ≤ s n) (hs_le : ∀ n, s n ≤ (C : ℝ) / ((n : ℝ) + 2)) :
    IsRateOfConvergence s 0 (fun k ↦ C * (k + 1) - 2) :=
  isRateOfConvergence_zero_of_le_div_add (d := 2) hs_nonneg fun n ↦ by
    rw [Nat.cast_ofNat]
    exact hs_le n

end RecurrenceLemmas

/-! ### 4. Examples and Counterexamples -/

section Witnesses

/-- Concrete example for `isRateOfConvergence_zero_of_rec_prod`: the sequences
`s n = 1 / ((n : ℝ) + 1)`, `b n = 1 - 1 / ((n : ℝ) + 2)`, and `c n = 0` satisfy every hypothesis
and yield a verified quantitative rate. -/
theorem isRateOfConvergence_xu_prod_example :
    ∃ φ : ℕ → ℕ, IsRateOfConvergence (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 0 φ := by
  let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let c : ℕ → ℝ := fun _ ↦ 0
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hb_mem (n : ℕ) : b n ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · simp only [b, sub_nonneg]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    · simp only [b, sub_le_self_iff]
      positivity
  have hprod_eq (n : ℕ) : ∏ i ∈ Finset.range (n + 1), b i = 1 / ((n : ℝ) + 2) := by
    induction n with
    | zero => simp [b]; norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      have hb_eq : b (n + 1) = ((n : ℝ) + 2) / (((n + 1 : ℕ) : ℝ) + 2) := by
        simp only [b]
        push_cast
        field_simp [h2]
        ring
      rw [hb_eq]
      field_simp [h1, h2]
  have hσ : IsRateOfConvergence (fun n ↦ ∏ i ∈ Finset.range (n + 1), b i) 0 id := by
    rw [isRateOfConvergence_nonneg_zero_iff fun n ↦
      Finset.prod_nonneg fun i _ ↦ (hb_mem i).1]
    intro k n hn
    change k ≤ n at hn
    rw [hprod_eq n]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : k + 1 ≤ n + 2)
    exact one_div_le_one_div_of_le hk_pos hle
  have hχ : IsSeriesCauchyModulus c (fun _ ↦ 0) := by
    intro k n _ p
    simp only [c, Finset.sum_const_zero, dist_self]
    positivity
  refine ⟨_, isRateOfConvergence_zero_of_rec_prod (L := 1) (σ := id) (χ := fun _ ↦ 0)
    (ψ₀ := fun _ ↦ 2) (fun n ↦ div_nonneg zero_le_one (by positivity) : ∀ n, 0 ≤ s n)
    (fun n ↦ by
      change s n ≤ (1 : ℕ)
      simpa [s] using div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity))
    (fun _ ↦ le_rfl) hb_mem
    (fun n ↦ ?_) hχ hσ (fun _ ↦ by positivity) (fun k ↦ ?_)⟩
  · change s (n + 1) ≤ b n * s n + c n
    simp only [s, b, c, add_zero]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    rw [show (1 - 1 / ((n : ℝ) + 2)) * (1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 2) by
      field_simp [h1, h2]; ring]
    ring_nf
    exact le_rfl
  · simp only [hprod_eq 0, Nat.cast_zero, zero_add, Nat.cast_ofNat]
    norm_num

/-- On `ℝ`, the negation map `x ↦ -x` admits no rate of `T`-asymptotic regularity along the
constant sequence `1`. -/
theorem not_isRateOfMapAsymptoticRegularity_neg_id (φ : ℕ → ℕ) :
    ¬ IsRateOfMapAsymptoticRegularity (fun x : ℝ ↦ -x) (fun _ ↦ 1) φ := by
  intro h
  have h1 := (isRateOfMapAsymptoticRegularity_iff_le.1 h) 1 (φ 1) le_rfl
  norm_num [Real.dist_eq] at h1

/-- On `ℝ`, the constant family `T _ x = -x` admits no rate of family asymptotic regularity along
the constant sequence `1`. -/
theorem not_isRateOfFamilyAsymptoticRegularity_const_neg_id (φ : ℕ → ℕ) :
    ¬ IsRateOfFamilyAsymptoticRegularity (fun (_ : ℕ) (x : ℝ) ↦ -x) (fun _ ↦ 1) φ := by
  intro h
  have h1 := (isRateOfFamilyAsymptoticRegularity_iff_le.1 h) 1 (φ 1) le_rfl
  norm_num [Real.dist_eq] at h1

end Witnesses

end QuantitativeRates
