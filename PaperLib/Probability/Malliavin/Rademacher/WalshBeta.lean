module

public import PaperLib.Probability.Malliavin.Rademacher.WalshChaos

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rademacher Indicator-Monomial Walsh Expansion and Beta-Integral Smoothing

Discrete Ornstein–Uhlenbeck pseudo-inverse `L⁻¹` and Beta-integral smoothing representation for
products of centered `0`/`1`-valued Rademacher coordinate indicators
`∏ k ∈ T, radZeroOne (fun _ ↦ p) k x - p ^ T.card`, together with `L¹`/`L²` domination by the
`(1, p)` coordinate-product envelope `rademacherPlusIndProd`.

## Main definitions

* `PaperLib.Probability.rademacherProdInd`: coordinatewise `1`-indicator `∏ k ∈ T, 1_{x k = 1}`.
* `PaperLib.Probability.rademacherPlusIndProd`: `(1, p)` coordinate-product dominating envelope.
* `PaperLib.Probability.rademacherZeroOneProd`: product of `0`/`1`-valued Rademacher indicators.
* `PaperLib.Probability.rademacherCenteredZeroOneProd`,
  `PaperLib.Probability.rademacherPseudoInvZeroOneProd`,
  `PaperLib.Probability.rademacherWalshBetaTerm`: centered indicator product, its discrete
  Ornstein–Uhlenbeck pseudo-inverse `L⁻¹`, and the Beta-integral gradient kernel.

## Main results

* `PaperLib.Probability.rademacherPseudoInvOU_centeredZeroOneProd_ae_eq`,
  `PaperLib.Probability.rademacherGrad_pseudoInvZeroOneProd`: exact Walsh-chaos `L⁻¹` formula and
  discrete gradient representation via `rademacherWalshBetaTerm`.
* `PaperLib.Probability.rademacherWalshBetaTerm_nonneg_of`,
  `PaperLib.Probability.rademacherWalshBetaTerm_le_plusIndProd_of`,
  `PaperLib.Probability.rademacherWalshBetaTerm_update_diff_nonneg_and_le`: integral positivity,
  envelope domination, and flip-difference bounds under `rademacherPlusIndProd`.

## References

* A. Röllin (2022), "Kolmogorov bounds for the normal approximation of the number of triangles in
  the Erdős–Rényi random graph", *Probab. Theory Related Fields* 184, 561–593,
  doi:10.1007/s00440-022-01134-1.
* N. Privault and G. Serafin (2020), "Normal approximation for sums of discrete U-statistics —
  application to Kolmogorov bounds in random subgraph counting", *Bernoulli* 26(1), 587–615,
  doi:10.3150/19-BEJ1139.
-/

public section

noncomputable section

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace PaperLib.Probability

/-! ### 1. Coordinatewise Indicator Products and Dominating Envelopes -/

/-- Exact indicator that every coordinate `j ∈ T` satisfies `x j = 1`. -/
def rademacherProdInd (T : Finset ℕ) (x : ℕ → ℝ) : ℝ := by
  classical exact if ∀ j ∈ T, x j = 1 then 1 else 0

/-- Pointwise evaluation of `rademacherProdInd`. -/
theorem rademacherProdInd_apply (T : Finset ℕ) (x : ℕ → ℝ) [Decidable (∀ j ∈ T, x j = 1)] :
    rademacherProdInd T x = if ∀ j ∈ T, x j = 1 then 1 else 0 := by
  unfold rademacherProdInd
  by_cases h : ∀ j ∈ T, x j = 1
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- `rademacherProdInd T x` is nonnegative. -/
theorem rademacherProdInd_nonneg (T : Finset ℕ) (x : ℕ → ℝ) : 0 ≤ rademacherProdInd T x := by
  classical unfold rademacherProdInd; split_ifs <;> norm_num

/-- `rademacherProdInd T x` is at most `1`. -/
theorem rademacherProdInd_le_one (T : Finset ℕ) (x : ℕ → ℝ) : rademacherProdInd T x ≤ 1 := by
  classical unfold rademacherProdInd; split_ifs <;> norm_num

/-- Multiplicativity of `rademacherProdInd` with respect to finset union. -/
theorem rademacherProdInd_mul (T₁ T₂ : Finset ℕ) (x : ℕ → ℝ) :
    rademacherProdInd T₁ x * rademacherProdInd T₂ x = rademacherProdInd (T₁ ∪ T₂) x := by
  classical
  simp only [rademacherProdInd]
  by_cases h1 : ∀ j ∈ T₁, x j = 1 <;> by_cases h2 : ∀ j ∈ T₂, x j = 1
  · have h12 : ∀ j ∈ T₁ ∪ T₂, x j = 1 := fun j hj ↦
      (Finset.mem_union.mp hj).elim (h1 j) (h2 j)
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h12, mul_one]
  · have h12 : ¬ ∀ j ∈ T₁ ∪ T₂, x j = 1 := fun h ↦
      h2 fun j hj ↦ h j (Finset.mem_union_right _ hj)
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h12, mul_zero]
  · have h12 : ¬ ∀ j ∈ T₁ ∪ T₂, x j = 1 := fun h ↦
      h1 fun j hj ↦ h j (Finset.mem_union_left _ hj)
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h12, zero_mul]
  · have h12 : ¬ ∀ j ∈ T₁ ∪ T₂, x j = 1 := fun h ↦
      h1 fun j hj ↦ h j (Finset.mem_union_left _ hj)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12, zero_mul]

private def rademacherPlusInd (p : ℝ) (j : ℕ) (x : ℕ → ℝ) : ℝ := by
  classical exact if x j = 1 then 1 else p

private lemma measurable_rademacherPlusInd (p : ℝ) (j : ℕ) :
    Measurable (rademacherPlusInd p j) := by
  classical
  have hm : MeasurableSet {x : ℕ → ℝ | x j = 1} :=
    (measurable_pi_apply j) (measurableSet_singleton 1)
  have heq : rademacherPlusInd p j =
      fun x ↦ if x ∈ {y : ℕ → ℝ | y j = 1} then (1 : ℝ) else p := by
    ext x; simp [rademacherPlusInd]
  rw [heq]; exact measurable_const.ite hm measurable_const

private lemma rademacherPlusInd_nonneg {p : ℝ} (hp : 0 ≤ p) (j : ℕ) (x : ℕ → ℝ) :
    0 ≤ rademacherPlusInd p j x := by
  classical unfold rademacherPlusInd; split_ifs <;> linarith

private lemma rademacherPlusInd_le_one {p : ℝ} (hp : p ≤ 1) (j : ℕ) (x : ℕ → ℝ) :
    rademacherPlusInd p j x ≤ 1 := by
  classical unfold rademacherPlusInd; split_ifs <;> linarith

private lemma rademacherPlusInd_update_ne (p : ℝ) {j k : ℕ} (h : k ≠ j) (x : ℕ → ℝ) (c : ℝ) :
    rademacherPlusInd p j (Function.update x k c) = rademacherPlusInd p j x := by
  classical simp only [rademacherPlusInd, Function.update_of_ne h.symm]

private lemma integral_rademacherPlusInd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    ∫ x, rademacherPlusInd p j x ∂(rademacherSeqLaw (fun _ ↦ p)) = p * (2 - p) := by
  classical
  have hpIcc : ∀ _ : ℕ, p ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hint : Integrable (rademacherPlusInd p j) (rademacherSeqLaw (fun _ ↦ p)) :=
    (MemLp.of_bound (measurable_rademacherPlusInd p j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (rademacherPlusInd_nonneg hp0 j x)]
        exact rademacherPlusInd_le_one hp1 j x)).integrable le_top
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc j hint]
  have h1 : ∀ x : ℕ → ℝ, rademacherPlusInd p j (Function.update x j 1) = 1 :=
    fun x ↦ by simp [rademacherPlusInd]
  have hm1 : ∀ x : ℕ → ℝ, rademacherPlusInd p j (Function.update x j (-1)) = p := fun x ↦ by
    simp only [rademacherPlusInd, Function.update_self]; rw [ite_eq_right_iff]; intro h; linarith
  simp_rw [h1, hm1, integral_const, probReal_univ, one_smul]; ring

/-- Coordinate product `∏ j ∈ T, (if x j = 1 then 1 else p)` dominating indicator products and
Beta-smoothed Rademacher kernels. -/
def rademacherPlusIndProd (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∏ j ∈ T, rademacherPlusInd p j x

/-- Pointwise evaluation of `rademacherPlusIndProd` (as a `(1, p)` coordinate product). -/
theorem rademacherPlusIndProd_apply (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherPlusIndProd p T x = ∏ j ∈ T, (if x j = 1 then (1 : ℝ) else p) := by
  classical rfl

/-- `rademacherPlusIndProd p T x` is nonnegative whenever `0 ≤ p`. -/
theorem rademacherPlusIndProd_nonneg {p : ℝ} (hp : 0 ≤ p) (T : Finset ℕ) (x : ℕ → ℝ) :
    0 ≤ rademacherPlusIndProd p T x :=
  Finset.prod_nonneg fun j _ ↦ rademacherPlusInd_nonneg hp j x

/-- `rademacherPlusIndProd p T x` is at most `1` whenever `0 ≤ p ≤ 1`. -/
theorem rademacherPlusIndProd_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset ℕ)
    (x : ℕ → ℝ) : rademacherPlusIndProd p T x ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ rademacherPlusInd_nonneg hp0 j x)
    fun j _ ↦ rademacherPlusInd_le_one hp1 j x

/-- Sub-multiplicativity of `rademacherPlusIndProd` under finset union when `0 ≤ p ≤ 1`. -/
theorem rademacherPlusIndProd_mul_le_union {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T₁ T₂ : Finset ℕ) (x : ℕ → ℝ) :
    rademacherPlusIndProd p T₁ x * rademacherPlusIndProd p T₂ x ≤
      rademacherPlusIndProd p (T₁ ∪ T₂) x := by
  dsimp only [rademacherPlusIndProd]; rw [← Finset.prod_union_inter]
  calc (∏ j ∈ T₁ ∪ T₂, rademacherPlusInd p j x) * (∏ j ∈ T₁ ∩ T₂, rademacherPlusInd p j x)
      ≤ (∏ j ∈ T₁ ∪ T₂, rademacherPlusInd p j x) * 1 :=
        mul_le_mul_of_nonneg_left (rademacherPlusIndProd_le_one hp0 hp1 _ x)
          (rademacherPlusIndProd_nonneg hp0 _ x)
    _ = ∏ j ∈ T₁ ∪ T₂, rademacherPlusInd p j x := mul_one _

/-- Pointwise domination `rademacherProdInd T x ≤ rademacherPlusIndProd p T x`. -/
theorem rademacherProdInd_le_plusIndProd {p : ℝ} (hp : 0 ≤ p) (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherProdInd T x ≤ rademacherPlusIndProd p T x := by
  classical
  by_cases h : ∀ j ∈ T, x j = 1
  · have h2 : rademacherPlusIndProd p T x = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [rademacherPlusInd, h j hj]
    unfold rademacherProdInd; rw [ite_eq_left h, h2]
  · unfold rademacherProdInd; rw [ite_eq_right h]; exact rademacherPlusIndProd_nonneg hp T x

/-- Expectation bound `∫ rademacherPlusIndProd p T ≤ (2 * p) ^ T.card` under `rademacherSeqLaw`. -/
theorem integral_rademacherPlusIndProd_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset ℕ) :
    ∫ x, rademacherPlusIndProd p T x ∂(rademacherSeqLaw (fun _ ↦ p)) ≤ (2 * p) ^ T.card := by
  have hpIcc : ∀ _ : ℕ, p ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have hprod : ∫ x, rademacherPlusIndProd p T x ∂(rademacherSeqLaw (fun _ ↦ p)) =
      ∏ j ∈ T, ∫ x, rademacherPlusInd p j x ∂(rademacherSeqLaw (fun _ ↦ p)) :=
    integral_prod_of_dependsOn_coord hpIcc T (fun j _ ↦ measurable_rademacherPlusInd p j)
      fun j _ x y hxy ↦ by classical simp only [rademacherPlusInd, hxy]
  rw [hprod]; simp_rw [integral_rademacherPlusInd hp0 hp1, Finset.prod_const]
  exact pow_le_pow_left₀ (mul_nonneg hp0 (by linarith)) (by nlinarith) T.card

/-- Integrability of `rademacherPlusIndProd p T` under `rademacherSeqLaw (fun _ ↦ p)`. -/
theorem integrable_rademacherPlusIndProd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset ℕ) :
    Integrable (rademacherPlusIndProd p T) (rademacherSeqLaw (fun _ ↦ p)) :=
  integrable_prod_of_dependsOn_coord (fun _ ↦ ⟨hp0, hp1⟩) T
    (fun j _ ↦ measurable_rademacherPlusInd p j)
    fun j _ x y hxy ↦ by classical simp only [rademacherPlusInd, hxy]

/-- Product-moment bound from pointwise `rademacherPlusIndProd` domination. -/
theorem integral_mul_le_two_mul_pow_of_le_plusIndProd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {U₁ U₂ : Finset ℕ} {A B : (ℕ → ℝ) → ℝ}
    (hAm : MemLp A 2 (rademacherSeqLaw (fun _ ↦ p)))
    (hBm : MemLp B 2 (rademacherSeqLaw (fun _ ↦ p)))
    (hA : ∀ᵐ x ∂(rademacherSeqLaw (fun _ ↦ p)), 0 ≤ A x ∧ A x ≤ rademacherPlusIndProd p U₁ x)
    (hB : ∀ᵐ x ∂(rademacherSeqLaw (fun _ ↦ p)), 0 ≤ B x ∧ B x ≤ rademacherPlusIndProd p U₂ x) :
    ∫ x, A x * B x ∂(rademacherSeqLaw (fun _ ↦ p)) ≤ (2 * p) ^ (U₁ ∪ U₂).card := by
  refine (integral_mono_ae (hAm.integrable_mul hBm)
      (integrable_rademacherPlusIndProd hp0.le hp1.le (U₁ ∪ U₂)) ?_).trans
    (integral_rademacherPlusIndProd_le hp0.le hp1.le (U₁ ∪ U₂))
  filter_upwards [hA, hB] with x ⟨_, hAle⟩ ⟨hB0, hBle⟩
  exact (mul_le_mul hAle hBle hB0 (rademacherPlusIndProd_nonneg hp0.le _ x)).trans
    (rademacherPlusIndProd_mul_le_union hp0.le hp1.le U₁ U₂ x)

/-- Power monotonicity transferring `p ^ m * (2 * p) ^ U.card` to `2 ^ (4 * e₀) * p ^ S.card`. -/
theorem pow_mul_two_mul_pow_le_quad {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {e₀ m : ℕ} {U S : Finset ℕ} (hU : U.card ≤ 4 * e₀) (hS : S.card ≤ U.card + m) :
    p ^ m * (2 * p) ^ U.card ≤ (2 : ℝ) ^ (4 * e₀) * p ^ S.card := by
  calc p ^ m * (2 * p) ^ U.card = (2 : ℝ) ^ U.card * p ^ (U.card + m) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ (2 : ℝ) ^ (4 * e₀) * p ^ S.card :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hU)
          (pow_le_pow_of_le_one hp0.le hp1.le hS) (by positivity) (by positivity)

/-! ### 2. Products of `0`/`1` Rademacher Indicators and Discrete Gradients -/

/-- Product `∏ k ∈ T, radZeroOne p k x` of `0`/`1`-valued Rademacher coordinates. -/
def rademacherZeroOneProd (p : ℕ → ℝ) (T : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∏ k ∈ T, radZeroOne p k x

/-- Pointwise evaluation of `rademacherZeroOneProd`. -/
theorem rademacherZeroOneProd_apply (p : ℕ → ℝ) (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherZeroOneProd p T x = ∏ k ∈ T, radZeroOne p k x := by rfl

/-- Measurability of `rademacherZeroOneProd p T`. -/
@[fun_prop]
theorem measurable_rademacherZeroOneProd (p : ℕ → ℝ) (T : Finset ℕ) :
    Measurable (rademacherZeroOneProd p T) :=
  Finset.measurable_prod T fun k _ ↦ measurable_radZeroOne p k

/-- On `{-1, 1}` coordinates, `rademacherZeroOneProd p T x` coincides with `rademacherProdInd`. -/
theorem rademacherZeroOneProd_eq_prodInd {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (T : Finset ℕ) {x : ℕ → ℝ} (hx : ∀ k ∈ T, x k = 1 ∨ x k = -1) :
    rademacherZeroOneProd p T x = rademacherProdInd T x := by
  classical simpa [rademacherZeroOneProd, rademacherProdInd] using prod_radZeroOne_eq_ite hp T hx

/-- Updating a coordinate outside `T` leaves `rademacherZeroOneProd p T` unchanged. -/
theorem rademacherZeroOneProd_update_of_notMem (p : ℕ → ℝ) {k : ℕ} {T : Finset ℕ} (hk : k ∉ T)
    (x : ℕ → ℝ) (c : ℝ) :
    rademacherZeroOneProd p T (Function.update x k c) = rademacherZeroOneProd p T x :=
  Finset.prod_congr rfl fun j hj ↦
    radZeroOne_update_ne p (fun h ↦ by subst h; exact hk hj) x c

/-- Setting `x k := 1` for `k ∈ T` removes `k` from `rademacherZeroOneProd p T`. -/
theorem rademacherZeroOneProd_update_one_of_mem {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1)
    {T : Finset ℕ} (hk : k ∈ T) (x : ℕ → ℝ) :
    rademacherZeroOneProd p T (Function.update x k 1) =
      rademacherZeroOneProd p (T.erase k) x := by
  rw [rademacherZeroOneProd, ← Finset.mul_prod_erase T _ hk, radZeroOne_update_one hp x, one_mul]
  exact rademacherZeroOneProd_update_of_notMem p (Finset.notMem_erase k T) x 1

/-- Setting `x k := -1` for `k ∈ T` annihilates `rademacherZeroOneProd p T`. -/
theorem rademacherZeroOneProd_update_neg_one_of_mem {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1)
    {T : Finset ℕ} (hk : k ∈ T) (x : ℕ → ℝ) :
    rademacherZeroOneProd p T (Function.update x k (-1)) = 0 :=
  Finset.prod_eq_zero hk (radZeroOne_update_neg_one hp x)

/-- Discrete gradient of `y ↦ rademacherZeroOneProd p T y - c`. -/
theorem rademacherGrad_zeroOneProd_sub_const {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (k : ℕ) (T : Finset ℕ) (c : ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k (fun y ↦ rademacherZeroOneProd p T y - c) x =
      if k ∈ T then
        Real.sqrt (p k * (1 - p k)) * rademacherZeroOneProd p (T.erase k) x
      else 0 := by
  rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]
  by_cases hk : k ∈ T
  · simp only [hk, ↓reduceIte, rademacherZeroOneProd_update_one_of_mem (hp k) hk x,
      rademacherZeroOneProd_update_neg_one_of_mem (hp k) hk x]; ring
  · simp only [hk, ↓reduceIte, rademacherZeroOneProd_update_of_notMem p hk x 1,
      rademacherZeroOneProd_update_of_notMem p hk x (-1), sub_self, mul_zero]

/-- Expectation of `rademacherZeroOneProd p T` under `rademacherSeqLaw p`. -/
theorem integral_rademacherZeroOneProd {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (T : Finset ℕ) :
    ∫ x, rademacherZeroOneProd p T x ∂(rademacherSeqLaw p) = ∏ k ∈ T, p k := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  dsimp only [rademacherZeroOneProd]
  rw [integral_prod_of_dependsOn_coord hpIcc T (fun k _ ↦ measurable_radZeroOne p k)
    fun k _ x y hxy ↦ by simp [radZeroOne_apply, radCentered_apply, rademacherStdCoord_apply, hxy]]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp_rw [radZeroOne_apply]
  rw [integral_add (integrable_const (p k)) ((memLp_radCentered hp k 1).integrable le_rfl),
    integral_const, probReal_univ, one_smul, integral_radCentered_eq_zero hp k, add_zero]

/-- `MemLp` membership of `rademacherZeroOneProd p T` for every `q : ℝ≥0∞`. -/
theorem memLp_rademacherZeroOneProd {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (T : Finset ℕ)
    (q : ℝ≥0∞) : MemLp (rademacherZeroOneProd p T) q (rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  refine MemLp.of_bound (measurable_rademacherZeroOneProd p T).aestronglyMeasurable 1 ?_
  filter_upwards [ae_all_iff.mpr fun k ↦
    ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k] with x hx
  rw [rademacherZeroOneProd_eq_prodInd hp T fun k _ ↦ hx k, Real.norm_eq_abs,
    abs_of_nonneg (rademacherProdInd_nonneg T x)]
  exact rademacherProdInd_le_one T x

/-! ### 3. Walsh Expansion, Ornstein–Uhlenbeck Pseudo-Inverse, and Beta Kernel -/

/-- Centered `0`/`1` indicator product `∑ U ⊆ T, U ≠ ∅, p ^ (T.card - U.card) * radWalshProd`. -/
def rademacherCenteredZeroOneProd (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ U ∈ T.powerset.erase ∅, p ^ (T.card - U.card) * radWalshProd (fun _ ↦ p) U x

/-- Pointwise evaluation of `rademacherCenteredZeroOneProd`. -/
theorem rademacherCenteredZeroOneProd_apply (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherCenteredZeroOneProd p T x =
      ∑ U ∈ T.powerset.erase ∅, p ^ (T.card - U.card) * radWalshProd (fun _ ↦ p) U x := by rfl

/-- Negative Ornstein–Uhlenbeck pseudo-inverse `-L⁻¹` on `rademacherCenteredZeroOneProd p T`. -/
def rademacherPseudoInvZeroOneProd (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ U ∈ T.powerset.erase ∅,
    (U.card : ℝ)⁻¹ * p ^ (T.card - U.card) * radWalshProd (fun _ ↦ p) U x

/-- Pointwise evaluation of `rademacherPseudoInvZeroOneProd`. -/
theorem rademacherPseudoInvZeroOneProd_apply (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherPseudoInvZeroOneProd p T x =
      ∑ U ∈ T.powerset.erase ∅,
        (U.card : ℝ)⁻¹ * p ^ (T.card - U.card) * radWalshProd (fun _ ↦ p) U x := by rfl

/-- Beta-smoothed Walsh kernel `∫ t in 0..1, ∏ j ∈ T, (p + t * radCentered p j x)` appearing
as the discrete gradient of `rademacherPseudoInvZeroOneProd`. -/
def rademacherWalshBetaTerm (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ U ∈ T.powerset, (U.card + 1 : ℝ)⁻¹ * p ^ (T.card - U.card) * radWalshProd (fun _ ↦ p) U x

/-- Pointwise evaluation of `rademacherWalshBetaTerm`. -/
theorem rademacherWalshBetaTerm_apply (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherWalshBetaTerm p T x =
      ∑ U ∈ T.powerset,
        (U.card + 1 : ℝ)⁻¹ * p ^ (T.card - U.card) * radWalshProd (fun _ ↦ p) U x := by rfl

/-- Exact equality `rademacherCenteredZeroOneProd p T x = rademacherZeroOneProd p T x - p^|T|`. -/
theorem rademacherCenteredZeroOneProd_eq_sub (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherCenteredZeroOneProd p T x =
      rademacherZeroOneProd (fun _ ↦ p) T x - p ^ T.card := by
  rw [rademacherZeroOneProd, prod_radZeroOne_eq_sum]
  have h0 : ∅ ∈ T.powerset := Finset.mem_powerset.mpr (Finset.empty_subset T)
  have hsplit := Finset.add_sum_erase T.powerset
    (fun U ↦ (∏ _ ∈ T \ U, p) * radWalshProd (fun _ ↦ p) U x) h0
  rw [← hsplit, Finset.sdiff_empty, Finset.prod_const, radWalshProd_empty, mul_one,
    add_sub_cancel_left]
  exact Finset.sum_congr rfl fun U hU ↦ by
    rw [Finset.prod_const, Finset.card_sdiff_of_subset
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU))]

/-- `rademacherCenteredZeroOneProd p T` has mean `0` under `rademacherSeqLaw (fun _ ↦ p)`. -/
theorem integral_rademacherCenteredZeroOneProd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : Finset ℕ) :
    ∫ x, rademacherCenteredZeroOneProd p T x ∂(rademacherSeqLaw (fun _ ↦ p)) = 0 := by
  have hp : ∀ _ : ℕ, p ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure fun _ ↦ ⟨hp0.le, hp1.le⟩
  dsimp only [rademacherCenteredZeroOneProd]
  rw [integral_finsetSum _ fun U _ ↦ ((memLp_radWalshProd hp U 1).integrable le_rfl).const_mul _]
  exact Finset.sum_eq_zero fun U hU ↦ by
    rw [integral_const_mul, integral_radWalshProd hp U]; simp [(Finset.mem_erase.mp hU).1]

/-- `rademacherCenteredZeroOneProd p T` lies in `L²(rademacherSeqLaw (fun _ ↦ p))`. -/
theorem memLp_rademacherCenteredZeroOneProd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : Finset ℕ) :
    MemLp (rademacherCenteredZeroOneProd p T) 2 (rademacherSeqLaw (fun _ ↦ p)) :=
  MeasureTheory.memLp_finsetSum _ fun U _ ↦
    (memLp_radWalshProd (fun _ ↦ ⟨hp0, hp1⟩) U 2).const_mul _

/-- Measurability of `rademacherWalshBetaTerm p T`. -/
@[fun_prop]
theorem measurable_rademacherWalshBetaTerm (p : ℝ) (T : Finset ℕ) :
    Measurable (rademacherWalshBetaTerm p T) :=
  Finset.measurable_sum T.powerset fun U _ ↦
    measurable_const.mul (measurable_radWalshProd (fun _ ↦ p) U)

/-- Updating a coordinate `k ∉ T` leaves `rademacherWalshBetaTerm p T` unchanged. -/
theorem rademacherWalshBetaTerm_update_of_notMem (p : ℝ) {k : ℕ} {T : Finset ℕ} (hk : k ∉ T)
    (x : ℕ → ℝ) (c : ℝ) :
    rademacherWalshBetaTerm p T (Function.update x k c) = rademacherWalshBetaTerm p T x :=
  Finset.sum_congr rfl fun U hU ↦ by
    rw [radWalshProd_update_of_notMem _ fun h ↦ hk (Finset.mem_powerset.mp hU h)]

/-- Linearity of `rademacherGrad` over finite sums. -/
theorem rademacherGrad_finset_sum {ι : Type*} (p : ℕ → ℝ) (k : ℕ) (s : Finset ι)
    (f : ι → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, rademacherGrad p k (f i) x := by
  rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]

/-- Closure of `InRademacherSobolev` under finite sums. -/
theorem inRademacherSobolev_finset_sum {ι : Type*} {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (s : Finset ι) (f : ι → (ℕ → ℝ) → ℝ)
    (hf : ∀ i ∈ s, InRademacherSobolev p (f i)) :
    InRademacherSobolev p (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact InRademacherSobolev.const hpIcc 0
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add hp
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Exact Ornstein–Uhlenbeck pseudo-inverse of `rademacherCenteredZeroOneProd p T`. -/
theorem rademacherPseudoInvOU_centeredZeroOneProd_ae_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : Finset ℕ) :
    rademacherPseudoInvOU (fun _ ↦ p) (rademacherCenteredZeroOneProd p T) =ᵐ[
        rademacherSeqLaw (fun _ ↦ p)]
      fun x ↦ -rademacherPseudoInvZeroOneProd p T x := by
  let p_seq : ℕ → ℝ := fun _ ↦ p
  let μ := rademacherSeqLaw p_seq
  have _ := isProbabilityMeasure_rademacherSeqMeasure fun _ ↦ ⟨hp0.le, hp1.le⟩
  have hp : ∀ _ : ℕ, p ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have htf := rademacherPseudoInvOU_sum_ae_eq_of_integral_eq_zero hp (T.powerset.erase ∅)
    (fun U x ↦ p ^ (T.card - U.card) * radWalshProd p_seq U x)
    (fun U _ ↦ (memLp_radWalshProd hp U 2).const_mul _) fun U hU ↦ by
      rw [integral_const_mul, integral_radWalshProd hp U]; simp [(Finset.mem_erase.mp hU).1]
  have hrad : ∀ U ∈ T.powerset.erase ∅,
      rademacherPseudoInvOU p_seq (fun x ↦ p ^ (T.card - U.card) * radWalshProd p_seq U x)
        =ᵐ[μ] fun x ↦ -((U.card : ℝ)⁻¹ * p ^ (T.card - U.card) * radWalshProd p_seq U x) :=
    fun U hU ↦ by
      have hU_ne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
      have h1 := rademacherPseudoInvOU_const_mul_ae_eq_of_integral_eq_zero hp
        (p ^ (T.card - U.card)) (memLp_radWalshProd hp U 2)
        (by rw [integral_radWalshProd hp U]; simp [hU_ne.ne_empty])
      filter_upwards [h1, rademacherPseudoInvOU_radWalshProd_ae_eq hp hU_ne] with x hx1 hx2
      rw [hx1, hx2]; ring
  filter_upwards [htf, (ae_ball_iff (Finset.countable_toSet _)).mpr hrad] with x hxt hxu
  change rademacherPseudoInvOU p_seq
      (fun y ↦ ∑ U ∈ T.powerset.erase ∅, p ^ (T.card - U.card) * radWalshProd p_seq U y) x = _
  rw [hxt, Finset.sum_congr rfl hxu, Finset.sum_neg_distrib]; rfl

/-- Discrete gradient of `rademacherPseudoInvZeroOneProd p T`. -/
theorem rademacherGrad_pseudoInvZeroOneProd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherGrad (fun _ ↦ p) k (rademacherPseudoInvZeroOneProd p T) x =
      if k ∈ T then Real.sqrt (p * (1 - p)) * rademacherWalshBetaTerm p (T.erase k) x else 0 := by
  have hp : ∀ _ : ℕ, p ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have hgrad : rademacherGrad (fun _ ↦ p) k (rademacherPseudoInvZeroOneProd p T) x =
      ∑ U ∈ T.powerset.erase ∅, (U.card : ℝ)⁻¹ * p ^ (T.card - U.card) *
        rademacherGrad (fun _ ↦ p) k (radWalshProd (fun _ ↦ p) U) x := by
    change rademacherGrad (fun _ ↦ p) k (fun y ↦ ∑ U ∈ T.powerset.erase ∅,
      ((U.card : ℝ)⁻¹ * p ^ (T.card - U.card)) * radWalshProd (fun _ ↦ p) U y) x = _
    rw [rademacherGrad_finset_sum]
    exact Finset.sum_congr rfl fun U _ ↦ by rw [rademacherGrad_const_mul]
  rw [hgrad]; simp_rw [rademacherGrad_radWalshProd hp k, mul_ite, mul_zero]
  by_cases hk : k ∈ T
  · rw [ite_eq_left hk]
    have hfilt : (T.powerset.erase ∅).filter (fun U ↦ k ∈ U) =
        (T.erase k).powerset.image (insert k) := by
      ext U; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_image]
      refine ⟨fun ⟨⟨_, hUT⟩, hkU⟩ ↦ ⟨U.erase k, fun j hj ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hj).1, hUT (Finset.erase_subset _ _ hj)⟩,
          Finset.insert_erase hkU⟩, ?_⟩
      rintro ⟨V, hVT, rfl⟩
      exact ⟨⟨Finset.insert_ne_empty k V, Finset.insert_subset hk
        (hVT.trans (Finset.erase_subset k T))⟩, Finset.mem_insert_self k V⟩
    rw [← Finset.sum_filter (p := fun U ↦ k ∈ U), hfilt, Finset.sum_image,
      rademacherWalshBetaTerm, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun V hV ↦ ?_
      have hkV : k ∉ V := fun h ↦ Finset.notMem_erase k T (Finset.mem_powerset.mp hV h)
      rw [Finset.card_insert_of_notMem hkV, Finset.erase_insert hkV, Finset.card_erase_of_mem hk]
      push_cast; rw [show T.card - (V.card + 1) = (T.card - 1) - V.card by omega]; ring
    · intro V₁ hV₁ V₂ hV₂ heq
      have hk₁ : k ∉ V₁ := fun h ↦ Finset.notMem_erase k T (Finset.mem_powerset.mp hV₁ h)
      have hk₂ : k ∉ V₂ := fun h ↦ Finset.notMem_erase k T (Finset.mem_powerset.mp hV₂ h)
      simpa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] using congrArg (·.erase k) heq
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun U hU ↦ ite_eq_right fun h ↦
      hk (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU) h)

private lemma intervalIntegral_finset_sum_beta {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  have hmain : ∀ t : Finset ι, (∀ i ∈ t, Continuous (f i)) →
      (∫ u in a..b, ∑ i ∈ t, f i u) = ∑ i ∈ t, ∫ u in a..b, f i u ∧
        IntervalIntegrable (fun u ↦ ∑ i ∈ t, f i u) volume a b := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp [intervalIntegral.integral_zero, continuous_const.intervalIntegrable]
    | insert i u hi ih =>
      intro hcont
      obtain ⟨hsum, hint_u⟩ := ih fun j hj ↦ hcont j (Finset.mem_insert_of_mem hj)
      have hi_int : IntervalIntegrable (f i) volume a b :=
        (hcont i (Finset.mem_insert_self i u)).intervalIntegrable a b
      refine ⟨?_, by simpa only [Finset.sum_insert hi] using hi_int.add hint_u⟩
      simp_rw [Finset.sum_insert hi]; rw [intervalIntegral.integral_add hi_int hint_u, hsum]
  exact (hmain s hf).1

private lemma walshBetaTerm_eq_intervalIntegral (p : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherWalshBetaTerm p T x =
      ∫ t in (0 : ℝ)..1, ∏ j ∈ T, (p + t * radCentered (fun _ ↦ p) j x) := by
  have hprod : ∀ t : ℝ, (∏ j ∈ T, (p + t * radCentered (fun _ ↦ p) j x)) =
      ∑ U ∈ T.powerset, (p ^ (T.card - U.card) * radWalshProd (fun _ ↦ p) U x) * t ^ U.card := by
    intro t
    rw [show (∏ j ∈ T, (p + t * radCentered (fun _ ↦ p) j x)) =
        ∏ j ∈ T, (t * radCentered (fun _ ↦ p) j x + p) from
        Finset.prod_congr rfl fun _ _ ↦ add_comm _ _, Finset.prod_add]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU), radWalshProd_apply]; ring
  simp_rw [hprod]
  rw [intervalIntegral_finset_sum_beta T.powerset
    (fun U t ↦ (p ^ (T.card - U.card) * radWalshProd (fun _ ↦ p) U x) * t ^ U.card)
    0 1 fun U _ ↦ Continuous.mul continuous_const (continuous_pow U.card)]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]; ring

private lemma betaFactor_nonneg_and_le_plusInd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {j : ℕ} {x : ℕ → ℝ} (hx : x j = 1 ∨ x j = -1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ p + t * radCentered (fun _ ↦ p) j x ∧
      p + t * radCentered (fun _ ↦ p) j x ≤ rademacherPlusInd p j x := by
  classical
  have hr := radZeroOne_eq_ite (p := fun _ ↦ p) ⟨hp0, hp1⟩ hx
  rw [show radCentered (fun _ ↦ p) j x = radZeroOne (fun _ ↦ p) j x - p from by
    rw [radZeroOne_apply]; ring, hr]
  rcases hx with h1 | hm1
  · simp only [h1, ↓reduceIte, rademacherPlusInd]; constructor <;> nlinarith [ht.1, ht.2]
  · simp only [show x j ≠ 1 by linarith, ↓reduceIte, rademacherPlusInd]
    constructor <;> nlinarith [ht.1, ht.2]

/-- Positivity of `rademacherWalshBetaTerm p T x` on `{-1, 1}` coordinates. -/
theorem rademacherWalshBetaTerm_nonneg_of {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T : Finset ℕ)
    {x : ℕ → ℝ} (hx : ∀ j ∈ T, x j = 1 ∨ x j = -1) : 0 ≤ rademacherWalshBetaTerm p T x := by
  rw [walshBetaTerm_eq_intervalIntegral]
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    Finset.prod_nonneg fun j hj ↦ (betaFactor_nonneg_and_le_plusInd hp0 hp1 (hx j hj) ht).1

/-- Domination of `rademacherWalshBetaTerm p T x` by `rademacherPlusIndProd p T x`. -/
theorem rademacherWalshBetaTerm_le_plusIndProd_of {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : Finset ℕ) {x : ℕ → ℝ} (hx : ∀ j ∈ T, x j = 1 ∨ x j = -1) :
    rademacherWalshBetaTerm p T x ≤ rademacherPlusIndProd p T x := by
  rw [walshBetaTerm_eq_intervalIntegral]
  have hint_l : IntervalIntegrable
      (fun t ↦ ∏ j ∈ T, (p + t * radCentered (fun _ ↦ p) j x)) volume 0 1 :=
    (continuous_finsetProd T fun _ _ ↦
      continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  refine (intervalIntegral.integral_mono_on zero_le_one hint_l
      ((continuous_const (y := rademacherPlusIndProd p T x)).intervalIntegrable 0 1) fun t ht ↦
    Finset.prod_le_prod₀
      (fun j hj ↦ (betaFactor_nonneg_and_le_plusInd hp0 hp1 (hx j hj) ht).1)
      fun j hj ↦ (betaFactor_nonneg_and_le_plusInd hp0 hp1 (hx j hj) ht).2).trans_eq
    (by simp [intervalIntegral.integral_const])

/-- After updating coordinate `l` to `1`, `rademacherWalshBetaTerm p S` is dominated by
`rademacherPlusIndProd p (S.erase l) x`. -/
theorem rademacherWalshBetaTerm_update_one_le_plusIndProd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S : Finset ℕ) (l : ℕ) {x : ℕ → ℝ} (hx : ∀ j ∈ S.erase l, x j = 1 ∨ x j = -1) :
    rademacherWalshBetaTerm p S (Function.update x l 1) ≤
      rademacherPlusIndProd p (S.erase l) x := by
  refine (rademacherWalshBetaTerm_le_plusIndProd_of hp0 hp1 S fun j hj ↦ by
    by_cases hjl : j = l
    · subst hjl; simp
    · rw [Function.update_of_ne hjl]; exact hx j (Finset.mem_erase.mpr ⟨hjl, hj⟩)).trans ?_
  by_cases hlS : l ∈ S
  · dsimp only [rademacherPlusIndProd]
    rw [← Finset.mul_prod_erase S _ hlS,
      show rademacherPlusInd p l (Function.update x l 1) = 1 from by
        classical simp [rademacherPlusInd], one_mul]
    exact le_of_eq (Finset.prod_congr rfl fun j hj ↦
      rademacherPlusInd_update_ne _ (Finset.ne_of_mem_erase hj).symm x 1)
  · rw [Finset.erase_eq_of_notMem hlS]
    exact le_of_eq (Finset.prod_congr rfl fun j hj ↦
      rademacherPlusInd_update_ne _ (fun h ↦ by subst h; exact hlS hj) x 1)

/-- Positivity and `rademacherPlusIndProd` domination of the discrete flip difference of
`rademacherWalshBetaTerm p T` along `l ∈ T`. -/
theorem rademacherWalshBetaTerm_update_diff_nonneg_and_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {T : Finset ℕ} {l : ℕ} (hl : l ∈ T) {x : ℕ → ℝ}
    (hx : ∀ j ∈ T.erase l, x j = 1 ∨ x j = -1) :
    0 ≤ rademacherWalshBetaTerm p T (Function.update x l 1) -
        rademacherWalshBetaTerm p T (Function.update x l (-1)) ∧
      rademacherWalshBetaTerm p T (Function.update x l 1) -
          rademacherWalshBetaTerm p T (Function.update x l (-1)) ≤
        rademacherPlusIndProd p (T.erase l) x := by
  have hcont (c : ℝ) : Continuous
      (fun t : ℝ ↦ ∏ j ∈ T, (p + t * radCentered (fun _ ↦ p) j (Function.update x l c))) :=
    continuous_finsetProd T fun _ _ ↦ continuous_const.add (continuous_id.mul continuous_const)
  rw [walshBetaTerm_eq_intervalIntegral, walshBetaTerm_eq_intervalIntegral,
    ← intervalIntegral.integral_sub ((hcont 1).intervalIntegrable 0 1)
      ((hcont (-1)).intervalIntegrable 0 1)]
  have hdiff_eq (t : ℝ) :
      ((∏ j ∈ T, (p + t * radCentered (fun _ ↦ p) j (Function.update x l 1))) -
        (∏ j ∈ T, (p + t * radCentered (fun _ ↦ p) j (Function.update x l (-1))))) =
      t * ∏ j ∈ T.erase l, (p + t * radCentered (fun _ ↦ p) j x) := by
    rw [← Finset.mul_prod_erase T _ hl, ← Finset.mul_prod_erase T _ hl,
      radCentered_update_one (p := fun _ ↦ p) ⟨hp0, hp1⟩ x,
      radCentered_update_neg_one (p := fun _ ↦ p) ⟨hp0, hp1⟩ x]
    have hpeq (c : ℝ) :
        ∏ j ∈ T.erase l, (p + t * radCentered (fun _ ↦ p) j (Function.update x l c)) =
          ∏ j ∈ T.erase l, (p + t * radCentered (fun _ ↦ p) j x) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [radCentered_update_ne _ (Finset.ne_of_mem_erase hj)]
    rw [hpeq 1, hpeq (-1)]; ring
  simp_rw [hdiff_eq]
  have hint_m : IntervalIntegrable
      (fun t : ℝ ↦ t * ∏ j ∈ T.erase l, (p + t * radCentered (fun _ ↦ p) j x)) volume 0 1 :=
    (continuous_id.mul (continuous_finsetProd (T.erase l) fun _ _ ↦
      continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ mul_nonneg ht.1
    (Finset.prod_nonneg fun j hj ↦ (betaFactor_nonneg_and_le_plusInd hp0 hp1 (hx j hj) ht).1),
    (intervalIntegral.integral_mono_on zero_le_one hint_m
      ((continuous_const (y := rademacherPlusIndProd p (T.erase l) x)).intervalIntegrable 0 1)
      fun t ht ↦ ?_).trans_eq (by simp [intervalIntegral.integral_const])⟩
  have hprod_le : ∏ j ∈ T.erase l, (p + t * radCentered (fun _ ↦ p) j x) ≤
      rademacherPlusIndProd p (T.erase l) x :=
    Finset.prod_le_prod₀
      (fun j hj ↦ (betaFactor_nonneg_and_le_plusInd hp0 hp1 (hx j hj) ht).1)
      fun j hj ↦ (betaFactor_nonneg_and_le_plusInd hp0 hp1 (hx j hj) ht).2
  exact (mul_le_mul_of_nonneg_right ht.2 (Finset.prod_nonneg fun j hj ↦
    (betaFactor_nonneg_and_le_plusInd hp0 hp1 (hx j hj) ht).1)).trans
    ((one_mul _).le.trans hprod_le)

end PaperLib.Probability

end
