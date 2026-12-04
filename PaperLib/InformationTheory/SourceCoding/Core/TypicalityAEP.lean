/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.SourceCoding.Core.KraftShannon

import PaperLib.InformationTheory.Entropy.Typicality
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Weak Typicality, the I.I.D. Asymptotic Equipartition Property, and Block Source Coding

Weakly typical sets $\mathcal{A}_\varepsilon^{(n)}(p)$ over finite alphabets via the normalized
sample surprisal $-\frac{1}{n}\log_D p^{\otimes n}(x^n)$, second-moment / Chebyshev proof of
the i.i.d. asymptotic equipartition property
(`PaperLib.InformationTheory.SourceCoding.typicalSet_shannonMcMillan_aep`), probability
concentration $\Pr\{X^n \in \mathcal{A}_\varepsilon^{(n)}(p)\} \to 1$, typical-set cardinality
sandwich $(1-\varepsilon) D^{n(H_D(p)-\varepsilon)} \le |\mathcal{A}_\varepsilon^{(n)}(p)| \le
D^{n(H_D(p)+\varepsilon)}$, and asymptotically optimal typical-set block source coding
(`PaperLib.InformationTheory.SourceCoding.blockCoding_rate_tendsto_entropy`,
`PaperLib.InformationTheory.SourceCoding.exists_typicalSet_blockCode_of_lt`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.SourceCoding.sampleSurprisal`: normalized base-$D$ sample surprisal
  $-\frac{1}{n} \log_D p^{\otimes n}(x)$ of a block `x : Fin n → X`.
* `PaperLib.InformationTheory.SourceCoding.weaklyTypicalSet`: the $\varepsilon$-weakly typical set
  $\mathcal{A}_\varepsilon^{(n)}(p)$ in base $D$.

## Main results

* `PaperLib.InformationTheory.SourceCoding.sampleSurprisal_nonneg`,
  `PaperLib.InformationTheory.SourceCoding.sampleSurprisal_expectation`,
  `PaperLib.InformationTheory.SourceCoding.sampleSurprisal_secondMoment_sub_le`: nonnegativity,
  expectation $H_D(p)$, and $O(1/n)$ second-moment concentration of sample surprisal.
* `PaperLib.InformationTheory.SourceCoding.rpow_le_toReal_pi_of_mem_weaklyTypicalSet`,
  `PaperLib.InformationTheory.SourceCoding.toReal_pi_le_rpow_of_mem_weaklyTypicalSet`: uniform
  pointwise probability bounds on $\mathcal{A}_\varepsilon^{(n)}(p)$.
* `PaperLib.InformationTheory.SourceCoding.toOuterMeasure_compl_weaklyTypicalSet_le`,
  `PaperLib.InformationTheory.SourceCoding.tendsto_toOuterMeasure_weaklyTypicalSet_one`:
  Chebyshev complement tail bound and weak-law concentration for weakly typical sets.
* `PaperLib.InformationTheory.SourceCoding.ncard_weaklyTypicalSet_le`,
  `PaperLib.InformationTheory.SourceCoding.eventually_le_ncard_weaklyTypicalSet`,
  `PaperLib.InformationTheory.SourceCoding.typicalSet_shannonMcMillan_aep`: cardinality sandwich
  and combined i.i.d. asymptotic equipartition property.
* `PaperLib.InformationTheory.SourceCoding.blockCoding_rate_tendsto_entropy`,
  `PaperLib.InformationTheory.SourceCoding.exists_typicalSet_blockCode_of_lt`: block source-coding
  rate convergence to $H_{|A|}(p)$ and typical-set prefix-free block code achievability.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][cover_thomas_2006] (2006),
  2nd ed., Wiley-Interscience, Hoboken, NJ, Chapter 3 (The Asymptotic Equipartition Property,
  Theorems 3.1.1–3.1.2) and Chapter 5 (Data Compression), doi:10.1002/047174882X,
  ISBN 978-0-471-24195-9.
* [C. E. Shannon, *A Mathematical Theory of Communication*][shannon_1948] (1948), *The Bell System
  Technical Journal* 27, no. 3, 379–423, Part I, Sections 7–9 (Theorem 3 and Theorem 9),
  doi:10.1002/j.1538-7305.1948.tb01338.x.

## Tags

typicality, asymptotic equipartition property, sample surprisal, source coding, block code
-/

public section

noncomputable section

open Filter
open scoped BigOperators ENNReal
open _root_.InformationTheory (IsPrefixFreeCode empiricalFreq_def expectedCodeLength
  expectedCodeLength_def mem_stronglyTypicalSet pmfEntropyBase pmfEntropyBase_def
  pmfEntropyBase_nonneg pmfEntropyBase_pi_const stronglyTypicalSet)
open _root_.InformationTheory.SourceCoding (kraftExist_prefixFree_of_sum_le_one
  optimalPrefixExpectedLength shannonSourceCoding_expectedLength_le)

namespace PaperLib.InformationTheory.SourceCoding

/-! ### 1. Sample Surprisal and Second-Moment Law of Large Numbers -/

section SampleSurprisal

variable {X : Type*}

/-- Normalized sample surprisal $-\frac{1}{n}\log_D p^{\otimes n}(x)$ of a block `x : Fin n → X`
under `p : PMF X` in logarithm base `D` (returning `0` when $n = 0$ or $p^{\otimes n}(x) = 0$). -/
@[expose] def sampleSurprisal (D : ℕ) (p : PMF X) {n : ℕ} (x : Fin n → X) : ℝ :=
  if n = 0 then 0 else
    -(Real.logb D (∏ i : Fin n, (p (x i)).toReal)) / (n : ℝ)

/-- Definitional unfolding of `sampleSurprisal`. -/
lemma sampleSurprisal_def (D : ℕ) (p : PMF X) {n : ℕ} (x : Fin n → X) :
    sampleSurprisal D p x =
      if n = 0 then 0 else -(Real.logb D (∏ i : Fin n, (p (x i)).toReal)) / (n : ℝ) := rfl

/-- Sample surprisal of an empty block `x : Fin 0 → X` vanishes. -/
@[simp] lemma sampleSurprisal_zero (D : ℕ) (p : PMF X) (x : Fin 0 → X) :
    sampleSurprisal D p x = 0 := by
  simp [sampleSurprisal_def]

/-- Evaluation of `sampleSurprisal` via the product probability `PMF.pi (fun _ ↦ p) x` for
`n ≥ 1`. -/
lemma sampleSurprisal_apply (D : ℕ) (p : PMF X) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    sampleSurprisal D p x =
      -(Real.logb D ((PMF.pi (fun _ : Fin n ↦ p) x).toReal)) / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  simp only [sampleSurprisal_def, hn0, ↓reduceIte, PMF.pi_apply, ENNReal.toReal_prod]

/-- On `PMF.support`, single-letter surprisal `-\log_D p(a)` is nonnegative whenever `D ≥ 2`. -/
lemma neg_logb_toReal_nonneg {D : ℕ} (hD : 2 ≤ D) {p : PMF X} {a : X} (ha : p a ≠ 0) :
    0 ≤ -Real.logb D (p a).toReal := by
  have hlogD : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hpa_pos : 0 < (p a).toReal := ENNReal.toReal_pos ha (p.apply_ne_top a)
  have hpa_le1 : (p a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
  rw [Real.logb, neg_nonneg]
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpa_pos.le hpa_le1) hlogD.le

/-- Sample surprisal is nonnegative for every `D ≥ 2` and `x : Fin n → X`. -/
theorem sampleSurprisal_nonneg {D : ℕ} (hD : 2 ≤ D) (p : PMF X) {n : ℕ} (x : Fin n → X) :
    0 ≤ sampleSurprisal D p x := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlogD : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
    simp only [sampleSurprisal_def, hn, ↓reduceIte]
    have hprod_le1 : ∏ i : Fin n, (p (x i)).toReal ≤ 1 := by
      have h : (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top ((PMF.pi fun _ : Fin n ↦ p).coe_le_one x)).trans_eq
          ENNReal.toReal_one
      simpa [PMF.pi_apply, ENNReal.toReal_prod] using h
    by_cases hprod0 : ∏ i : Fin n, (p (x i)).toReal = 0
    · simp [hprod0, Real.logb_zero]
    · have hprod_pos : 0 < ∏ i : Fin n, (p (x i)).toReal :=
        lt_of_le_of_ne (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Ne.symm hprod0)
      have hlog_np : Real.logb D (∏ i : Fin n, (p (x i)).toReal) ≤ 0 := by
        rw [Real.logb]
        exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hprod_pos.le hprod_le1) hlogD.le
      exact div_nonneg (neg_nonneg.mpr hlog_np) (Nat.cast_nonneg n)

private def letterSurprisal (D : ℕ) (p : PMF X) (a : X) : ℝ :=
  if p a = 0 then 0 else -Real.logb D (p a).toReal

private lemma letterSurprisal_expectation [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X) :
    ∑ a : X, (p a).toReal * letterSurprisal D p a = pmfEntropyBase D p := by
  have hlogD : Real.log D ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < D))).ne'
  rw [pmfEntropyBase_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp [letterSurprisal, ha]
  · simp only [letterSurprisal, ha, ↓reduceIte, Real.logb, Real.negMulLog_def]
    ring

private lemma letterSurprisal_sum_eq_sampleSurprisal {D : ℕ} (hD : 2 ≤ D) (p : PMF X) {n : ℕ}
    (hn : 1 ≤ n) {x : Fin n → X} (hx : ∀ i : Fin n, p (x i) ≠ 0) :
    sampleSurprisal D p x = (1 / (n : ℝ)) * ∑ i : Fin n, letterSurprisal D p (x i) := by
  have hlogD : Real.log D ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < D))).ne'
  have hn0 : n ≠ 0 := by omega
  have hpi_ne : ∀ i ∈ (Finset.univ : Finset (Fin n)), (p (x i)).toReal ≠ 0 :=
    fun i _ ↦ (ENNReal.toReal_pos (hx i) (p.apply_ne_top (x i))).ne'
  simp only [sampleSurprisal_def, hn0, ↓reduceIte, Real.logb, Real.log_prod hpi_ne]
  have hsum : (∑ i : Fin n, letterSurprisal D p (x i)) =
      -(∑ i : Fin n, Real.log (p (x i)).toReal) / Real.log D := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [letterSurprisal, hx i, Real.logb, neg_div]
  rw [hsum]; ring

private lemma toReal_pi_const_eq_zero_of_not_forall {p : PMF X} {n : ℕ} {x : Fin n → X}
    (hx : ¬ ∀ i : Fin n, p (x i) ≠ 0) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal = 0 := by
  push Not at hx
  obtain ⟨i₀, hi₀⟩ := hx
  rw [PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])]

private lemma sum_prod_mul_pi_const_toReal_aep [Fintype X] (p : PMF X) (n : ℕ) (f : Fin n → X → ℝ) :
    ∑ x : Fin n → X, (∏ t : Fin n, f t (x t)) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
      ∏ t : Fin n, ∑ a : X, f t a * (p a).toReal := by
  have htoReal : ∀ x : Fin n → X,
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal = ∏ t : Fin n, (p (x t)).toReal := fun x ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [htoReal, ← Finset.prod_mul_distrib]
  exact (Fintype.piFinset_univ (α := Fin n) (β := fun _ ↦ X)).symm ▸
    (Finset.prod_univ_sum (fun _ : Fin n ↦ (Finset.univ : Finset X))
      (fun t a ↦ f t a * (p a).toReal)).symm

private lemma sum_mul_pi_const_coord [Fintype X] (p : PMF X) {n : ℕ} (i : Fin n) (h : X → ℝ) :
    ∑ x : Fin n → X, h (x i) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
      ∑ a : X, h a * (p a).toReal := by
  classical
  have hterm : ∀ x : Fin n → X,
      h (x i) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
        (∏ t : Fin n, (fun t a ↦ if t = i then h a else 1) t (x t)) *
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal := fun x ↦ by
    rw [Finset.prod_ite_eq' Finset.univ i (fun t ↦ h (x t))]; simp
  simp_rw [hterm]
  rw [sum_prod_mul_pi_const_toReal_aep p n (fun t a ↦ if t = i then h a else 1)]
  have hfac : ∀ t : Fin n,
      (∑ a : X, (if t = i then h a else 1) * (p a).toReal) =
        if t = i then ∑ a : X, h a * (p a).toReal else 1 := fun t ↦ by
    split_ifs <;> [rfl; simp [p.sum_toReal_eq_one]]
  simp_rw [hfac, Finset.prod_ite_eq' Finset.univ i (fun _ ↦ ∑ a : X, h a * (p a).toReal)]
  simp

private lemma sum_mul_mul_pi_const_of_ne [Fintype X] (p : PMF X) {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (h : X → ℝ) (hmean : ∑ a : X, h a * (p a).toReal = 0) :
    ∑ x : Fin n → X, h (x i) * h (x j) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal = 0 := by
  classical
  have hprod : ∀ x : Fin n → X, h (x i) * h (x j) =
      ∏ t : Fin n, (fun t a ↦ if t = i then h a else if t = j then h a else 1) t (x t) := by
    intro x
    have h1 : (∏ t : Fin n, (if t = i then h (x t) else if t = j then h (x t) else 1)) =
        h (x i) * ∏ t ∈ Finset.univ.erase i,
          (if t = i then h (x t) else if t = j then h (x t) else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp
    rw [h1, Finset.prod_eq_single j]
    · simp [Ne.symm hij]
    · intro t ht htj; simp [Finset.ne_of_mem_erase ht, htj]
    · intro hj; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) hj
  simp_rw [hprod]
  rw [sum_prod_mul_pi_const_toReal_aep p n
    (fun t a ↦ if t = i then h a else if t = j then h a else 1)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hmean)

/-- Expected sample surprisal under the $n$-fold product $p^{\otimes n}$ equals $H_D(p)$ for all
`n ≥ 1`. -/
theorem sampleSurprisal_expectation [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x).toReal * sampleSurprisal D p x =
      pmfEntropyBase D p := by
  classical
  let g : X → ℝ := letterSurprisal D p
  have hsplit : ∀ x : Fin n → X,
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal * sampleSurprisal D p x =
        ∑ i : Fin n, (1 / (n : ℝ)) * ((PMF.pi (fun _ : Fin n ↦ p) x).toReal * g (x i)) :=
    fun x ↦ by
      by_cases hx : ∀ i : Fin n, p (x i) ≠ 0
      · rw [letterSurprisal_sum_eq_sampleSurprisal hD p hn hx, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      · rw [toReal_pi_const_eq_zero_of_not_forall hx]; simp
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hinner : ∀ i : Fin n,
      (∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x).toReal * g (x i)) =
        pmfEntropyBase D p := fun i ↦ by
    have hcomm : (∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x).toReal * g (x i)) =
        ∑ x : Fin n → X, g (x i) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, sum_mul_pi_const_coord p i g]
    have hcomm_a : ∑ a : X, g a * (p a).toReal = ∑ a : X, (p a).toReal * g a :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm_a]
    exact letterSurprisal_expectation hD p
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp [hn_pos.ne']

/-- Second-moment Chebyshev bound for sample surprisal around $H_D(p)$ under $p^{\otimes n}$:
$\mathbb{E}[(\hat{H}_n(X^n) - H_D(p))^2] \le \frac{\sigma_D^2(p)}{n}$, where
$\sigma_D^2(p) = \sum_{a : p(a) > 0} p(a) (-\log_D p(a))^2$. -/
theorem sampleSurprisal_secondMoment_sub_le [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x).toReal *
        (sampleSurprisal D p x - pmfEntropyBase D p) ^ 2 ≤
      (∑ a : X, (p a).toReal * (if p a = 0 then 0 else Real.logb D (p a).toReal) ^ 2) /
        (n : ℝ) := by
  classical
  -- Step 1: Center single-letter surprisals and bound single-letter variance by second moment.
  let g : X → ℝ := fun a ↦ letterSurprisal D p a - pmfEntropyBase D p
  have hg_mean : ∑ a : X, g a * (p a).toReal = 0 := by
    have hs1 : ∑ a : X, g a * (p a).toReal =
        (∑ a : X, (p a).toReal * letterSurprisal D p a) -
          pmfEntropyBase D p * ∑ a : X, (p a).toReal := by
      have ht : ∀ a : X, g a * (p a).toReal =
          (p a).toReal * letterSurprisal D p a - pmfEntropyBase D p * (p a).toReal := fun a ↦ by
        dsimp [g]; ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs1, letterSurprisal_expectation hD p, p.sum_toReal_eq_one, mul_one, sub_self]
  have hvar_le : ∑ a : X, (g a) ^ 2 * (p a).toReal ≤
      ∑ a : X, (p a).toReal * (if p a = 0 then 0 else Real.logb D (p a).toReal) ^ 2 := by
    have hsq_exp : ∑ a : X, (g a) ^ 2 * (p a).toReal =
        (∑ a : X, (p a).toReal * (letterSurprisal D p a) ^ 2) - (pmfEntropyBase D p) ^ 2 := by
      have hterm : ∀ a : X, (g a) ^ 2 * (p a).toReal =
          (p a).toReal * (letterSurprisal D p a) ^ 2 -
            2 * pmfEntropyBase D p * ((p a).toReal * letterSurprisal D p a) +
            (pmfEntropyBase D p) ^ 2 * (p a).toReal := fun a ↦ by
        dsimp [g]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        letterSurprisal_expectation hD p, p.sum_toReal_eq_one]
      ring
    have hsq_eq : ∑ a : X, (p a).toReal * (letterSurprisal D p a) ^ 2 =
        ∑ a : X, (p a).toReal * (if p a = 0 then 0 else Real.logb D (p a).toReal) ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ by
        by_cases ha : p a = 0 <;> simp [letterSurprisal, ha]
    rw [hsq_exp, hsq_eq]
    linarith [sq_nonneg (pmfEntropyBase D p)]
  -- Step 2: Vanishing cross-covariances across distinct coordinates `i ≠ j`.
  have hcross : ∀ i j : Fin n,
      ∑ x : Fin n → X, g (x i) * g (x j) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
        if i = j then ∑ a : X, (g a) ^ 2 * (p a).toReal else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hsq : ∀ x : Fin n → X, g (x i) * g (x i) = (g (x i)) ^ 2 := fun x ↦ (sq (g (x i))).symm
      simp_rw [hsq]
      exact sum_mul_pi_const_coord p i (fun a ↦ (g a) ^ 2)
    · simp only [hij, ↓reduceIte]
      exact sum_mul_mul_pi_const_of_ne p hij g hg_mean
  -- Step 3: Express the centered second moment of sample surprisal via coordinate sums.
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiff : ∀ x : Fin n → X, (∀ i : Fin n, p (x i) ≠ 0) →
      sampleSurprisal D p x - pmfEntropyBase D p = (1 / (n : ℝ)) * ∑ i : Fin n, g (x i) :=
    fun x hx ↦ by
      rw [letterSurprisal_sum_eq_sampleSurprisal hD p hn hx]
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_pos.ne']
  have hmain :
      ∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x).toReal *
          (sampleSurprisal D p x - pmfEntropyBase D p) ^ 2 =
        (1 / (n : ℝ)) ^ 2 *
          ∑ x : Fin n → X, (∑ i : Fin n, g (x i)) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : ∀ i : Fin n, p (x i) ≠ 0
    · rw [hdiff x hx]; ring
    · rw [toReal_pi_const_eq_zero_of_not_forall hx]; ring
  -- Step 4: Expand the square of sums and conclude by `hvar_le`.
  have hsum_sq :
      ∑ x : Fin n → X, (∑ i : Fin n, g (x i)) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
        (n : ℝ) * ∑ a : X, (g a) ^ 2 * (p a).toReal := by
    have hexp : ∀ x : Fin n → X,
        (∑ i : Fin n, g (x i)) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
          ∑ i : Fin n, ∑ j : Fin n,
            g (x i) * g (x j) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal := fun x ↦ by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        (∑ x : Fin n → X, ∑ j : Fin n,
          g (x i) * g (x j) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal) =
          ∑ a : X, (g a) ^ 2 * (p a).toReal := fun i ↦ by
      rw [Finset.sum_comm]; simp_rw [hcross]
      rw [Finset.sum_ite_eq Finset.univ i (fun _ ↦ ∑ a : X, (g a) ^ 2 * (p a).toReal)]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hmain, hsum_sq]
  calc (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * ∑ a : X, (g a) ^ 2 * (p a).toReal)
    _ ≤ (1 / (n : ℝ)) ^ 2 * ((n : ℝ) *
          ∑ a : X, (p a).toReal * (if p a = 0 then 0 else Real.logb D (p a).toReal) ^ 2) := by
        gcongr
    _ = (∑ a : X, (p a).toReal * (if p a = 0 then 0 else Real.logb D (p a).toReal) ^ 2) /
          (n : ℝ) := by
        field_simp [hn_pos.ne']

end SampleSurprisal

/-! ### 2. Weakly Typical Sets, Probability Concentration, Cardinality Bounds, and AEP -/

section WeaklyTypicalAEP

variable {X : Type*}

/-- The $\varepsilon$-weakly typical set $\mathcal{A}_\varepsilon^{(n)}(p)$ in base $D$:
blocks $x \in X^n$ having positive product probability and normalized sample surprisal within
$\varepsilon$ of $H_D(p)$. -/
@[expose] def weaklyTypicalSet [Fintype X] (D : ℕ) (p : PMF X) (n : ℕ) (ε : ℝ) :
    Set (Fin n → X) :=
  {x : Fin n → X | (∀ i : Fin n, p (x i) ≠ 0) ∧
    |sampleSurprisal D p x - pmfEntropyBase D p| ≤ ε}

/-- Definitional unfolding of `weaklyTypicalSet`. -/
lemma weaklyTypicalSet_def [Fintype X] (D : ℕ) (p : PMF X) (n : ℕ) (ε : ℝ) :
    weaklyTypicalSet D p n ε =
      {x : Fin n → X | (∀ i : Fin n, p (x i) ≠ 0) ∧
        |sampleSurprisal D p x - pmfEntropyBase D p| ≤ ε} := rfl

/-- Membership criterion for `weaklyTypicalSet`. -/
lemma mem_weaklyTypicalSet [Fintype X] {D : ℕ} {p : PMF X} {n : ℕ} {ε : ℝ}
    {x : Fin n → X} :
    x ∈ weaklyTypicalSet D p n ε ↔
      (∀ i : Fin n, p (x i) ≠ 0) ∧ |sampleSurprisal D p x - pmfEntropyBase D p| ≤ ε := Iff.rfl

/-- Every coordinate of a sequence in `weaklyTypicalSet` lies in the support of `p`. -/
lemma apply_ne_zero_of_mem_weaklyTypicalSet [Fintype X] {D : ℕ} {p : PMF X} {n : ℕ} {ε : ℝ}
    {x : Fin n → X} (hx : x ∈ weaklyTypicalSet D p n ε) (i : Fin n) : p (x i) ≠ 0 :=
  hx.1 i

/-- Every sequence in `weaklyTypicalSet` has sample surprisal within `ε` of $H_D(p)$. -/
lemma abs_sampleSurprisal_sub_le_of_mem_weaklyTypicalSet [Fintype X] {D : ℕ} {p : PMF X}
    {n : ℕ} {ε : ℝ} {x : Fin n → X} (hx : x ∈ weaklyTypicalSet D p n ε) :
    |sampleSurprisal D p x - pmfEntropyBase D p| ≤ ε :=
  hx.2

/-- For negative tolerance `ε < 0`, `weaklyTypicalSet D p n ε` is empty. -/
lemma weaklyTypicalSet_eq_empty_of_lt [Fintype X] (D : ℕ) (p : PMF X) (n : ℕ) {ε : ℝ}
    (hε : ε < 0) : weaklyTypicalSet D p n ε = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  linarith [abs_nonneg (sampleSurprisal D p x - pmfEntropyBase D p),
    abs_sampleSurprisal_sub_le_of_mem_weaklyTypicalSet hx]

/-- Monotonicity of `weaklyTypicalSet` in tolerance `ε`. -/
@[gcongr]
theorem weaklyTypicalSet_mono [Fintype X] (D : ℕ) (p : PMF X) (n : ℕ) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : weaklyTypicalSet D p n ε₁ ⊆ weaklyTypicalSet D p n ε₂ :=
  fun _ ⟨hx, hle⟩ ↦ ⟨hx, hle.trans hε⟩

private lemma pi_const_ne_zero_of_forall {p : PMF X} {n : ℕ} {x : Fin n → X}
    (hx : ∀ i : Fin n, p (x i) ≠ 0) : PMF.pi (fun _ : Fin n ↦ p) x ≠ 0 := by
  rw [PMF.pi_apply]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i

private lemma toReal_toOuterMeasure_eq_sum_finset {α : Type*} [Finite α]
    (q : PMF α) (S : Finset α) :
    (q.toOuterMeasure (S : Set α)).toReal = ∑ x ∈ S, (q x).toReal := by
  classical
  let _ := Fintype.ofFinite α
  rw [PMF.toReal_toOuterMeasure_apply_fintype, ← Finset.sum_add_sum_compl S
    (fun x ↦ (S : Set α).indicator (fun a ↦ (q a).toReal) x)]
  have h1 : ∑ x ∈ S, (S : Set α).indicator (fun a ↦ (q a).toReal) x =
      ∑ x ∈ S, (q x).toReal :=
    Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem hx _
  have h2 : ∑ x ∈ Sᶜ, (S : Set α).indicator (fun a ↦ (q a).toReal) x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Set.indicator_of_notMem (Finset.mem_compl.mp hx) _
  rw [h1, h2, add_zero]

/-- Lower probability bound on weakly typical sequences ($n \ge 1, D \ge 2$):
$D^{-n(H_D(p) + \varepsilon)} \le p^{\otimes n}(x)$. -/
theorem rpow_le_toReal_pi_of_mem_weaklyTypicalSet [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    {p : PMF X} {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {x : Fin n → X}
    (hx : x ∈ weaklyTypicalSet D p n ε) :
    (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p + ε)) ≤ (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hDne : (D : ℝ) ≠ 1 := by exact_mod_cast (by omega : D ≠ 1)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi_pos : 0 < (PMF.pi (fun _ : Fin n ↦ p) x).toReal :=
    ENNReal.toReal_pos (pi_const_ne_zero_of_forall hx.1)
      ((PMF.pi (fun _ : Fin n ↦ p)).apply_ne_top x)
  have hdev := (abs_le.mp hx.2).2
  rw [sampleSurprisal_apply D p hn x] at hdev
  have hlog_ge : -(n : ℝ) * (pmfEntropyBase D p + ε) ≤
      Real.logb D (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
    have h1 := mul_le_mul_of_nonneg_left
      (show -(Real.logb D (PMF.pi (fun _ : Fin n ↦ p) x).toReal) /
        (n : ℝ) ≤ pmfEntropyBase D p + ε by linarith) hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at h1
    linarith
  have hr := Real.rpow_le_rpow_of_exponent_le hD1 hlog_ge
  rwa [Real.rpow_logb hD_pos hDne hpi_pos] at hr

/-- Upper probability bound on weakly typical sequences ($n \ge 1, D \ge 2$):
$p^{\otimes n}(x) \le D^{-n(H_D(p) - \varepsilon)}$. -/
theorem toReal_pi_le_rpow_of_mem_weaklyTypicalSet [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    {p : PMF X} {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {x : Fin n → X}
    (hx : x ∈ weaklyTypicalSet D p n ε) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p - ε)) := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hDne : (D : ℝ) ≠ 1 := by exact_mod_cast (by omega : D ≠ 1)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi_pos : 0 < (PMF.pi (fun _ : Fin n ↦ p) x).toReal :=
    ENNReal.toReal_pos (pi_const_ne_zero_of_forall hx.1)
      ((PMF.pi (fun _ : Fin n ↦ p)).apply_ne_top x)
  have hdev := (abs_le.mp hx.2).1
  rw [sampleSurprisal_apply D p hn x] at hdev
  have hlog_le : Real.logb D (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
      -(n : ℝ) * (pmfEntropyBase D p - ε) := by
    have h1 := mul_le_mul_of_nonneg_left (show pmfEntropyBase D p - ε ≤
        -(Real.logb D (PMF.pi (fun _ : Fin n ↦ p) x).toReal) / (n : ℝ) by linarith) hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at h1
    linarith
  have hr := Real.rpow_le_rpow_of_exponent_le hD1 hlog_le
  rwa [Real.rpow_logb hD_pos hDne hpi_pos] at hr

/-- **Explicit Chebyshev complement tail**: for `D ≥ 2`, `n ≥ 1`, and `ε > 0`,
$\Pr_{p^{\otimes n}}\{X^n \notin \mathcal{A}_\varepsilon^{(n)}(p)\} \le
\frac{\sigma_D^2(p)}{n \varepsilon^2}$. -/
theorem toOuterMeasure_compl_weaklyTypicalSet_le [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    (p : PMF X) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure (weaklyTypicalSet D p n ε)ᶜ).toReal ≤
      (1 / ε ^ 2) *
        ((∑ a : X, (p a).toReal * (if p a = 0 then 0 else Real.logb D (p a).toReal) ^ 2) /
          (n : ℝ)) := by
  classical
  let laws := fun k : ℕ ↦ PMF.pi (fun _ : Fin k ↦ p)
  rw [PMF.toReal_toOuterMeasure_apply_fintype]
  have hpt : ∀ x : Fin n → X,
      (weaklyTypicalSet D p n ε)ᶜ.indicator (fun y ↦ (laws n y).toReal) x ≤
        (1 / ε ^ 2) * ((laws n x).toReal * (sampleSurprisal D p x - pmfEntropyBase D p) ^ 2) :=
    fun x ↦ by
      by_cases hx : x ∈ (weaklyTypicalSet D p n ε)ᶜ
      · rw [Set.indicator_of_mem hx]
        by_cases hsupp : ∀ i : Fin n, p (x i) ≠ 0
        · have hgt : ε < |sampleSurprisal D p x - pmfEntropyBase D p| := by
            by_contra hle; push Not at hle
            exact hx ⟨hsupp, hle⟩
          have hsq : ε ^ 2 ≤ (sampleSurprisal D p x - pmfEntropyBase D p) ^ 2 := by
            rw [← sq_abs (sampleSurprisal D p x - pmfEntropyBase D p)]
            exact sq_le_sq.mpr (by rw [abs_of_pos hε, abs_abs]; exact hgt.le)
          have h1 : 1 ≤ (1 / ε ^ 2) * (sampleSurprisal D p x - pmfEntropyBase D p) ^ 2 := by
            rw [one_div_mul_eq_div, one_le_div (sq_pos_of_pos hε)]; exact hsq
          have hmul := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg : 0 ≤ (laws n x).toReal)
          rw [mul_one, ← mul_assoc, mul_comm ((laws n x).toReal) (1 / ε ^ 2), mul_assoc] at hmul
          exact hmul
        · have hpi0 : (laws n x).toReal = 0 := toReal_pi_const_eq_zero_of_not_forall hsupp
          rw [hpi0]; positivity
      · rw [Set.indicator_of_notMem hx]; positivity
  calc ∑ x : Fin n → X,
        (weaklyTypicalSet D p n ε)ᶜ.indicator (fun y ↦ (laws n y).toReal) x
    _ ≤ ∑ x : Fin n → X, (1 / ε ^ 2) *
          ((laws n x).toReal * (sampleSurprisal D p x - pmfEntropyBase D p) ^ 2) :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = (1 / ε ^ 2) * ∑ x : Fin n → X,
          (laws n x).toReal * (sampleSurprisal D p x - pmfEntropyBase D p) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / ε ^ 2) *
          ((∑ a : X, (p a).toReal * (if p a = 0 then 0 else Real.logb D (p a).toReal) ^ 2) /
            (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sampleSurprisal_secondMoment_sub_le hD p hn) (by positivity)

/-- **Weak Law / Chebyshev AEP concentration**: for `D ≥ 2` and any `ε > 0`,
$\Pr_{p^{\otimes n}}\{X^n \in \mathcal{A}_\varepsilon^{(n)}(p)\} \to 1$ as $n \to \infty$. -/
theorem tendsto_toOuterMeasure_weaklyTypicalSet_one [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    (p : PMF X) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
        (weaklyTypicalSet D p n ε)).toReal)
      Filter.atTop (nhds 1) := by
  let laws := fun n : ℕ ↦ PMF.pi (fun _ : Fin n ↦ p)
  have heq : (fun n : ℕ ↦ ((laws n).toOuterMeasure (weaklyTypicalSet D p n ε)).toReal) =
      fun n ↦ 1 - ((laws n).toOuterMeasure (weaklyTypicalSet D p n ε)ᶜ).toReal :=
    funext fun n ↦ by rw [PMF.toReal_toOuterMeasure_compl]; ring
  rw [heq]
  set σ2 : ℝ := ∑ a : X, (p a).toReal * (if p a = 0 then 0 else Real.logb D (p a).toReal) ^ 2
  have hcheb : ∀ᶠ n : ℕ in Filter.atTop,
      ((laws n).toOuterMeasure (weaklyTypicalSet D p n ε)ᶜ).toReal ≤
        (1 / ε ^ 2) * (σ2 / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact toOuterMeasure_compl_weaklyTypicalSet_le hD p hn hε
  have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ (1 / ε ^ 2) * (σ2 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ σ2 / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := σ2)).mul h1
    simpa only [mul_zero] using (tendsto_const_nhds (x := 1 / ε ^ 2)).mul hinv
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ ((laws n).toOuterMeasure (weaklyTypicalSet D p n ε)ᶜ).toReal)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hcheb
  simpa using tendsto_const_nhds.sub hzero

/-- **Typical-set upper cardinality bound**: for `D ≥ 2` and `n ≥ 1`,
$|\mathcal{A}_\varepsilon^{(n)}(p)| \le D^{n(H_D(p) + \varepsilon)}$. -/
theorem ncard_weaklyTypicalSet_le [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X) {n : ℕ}
    (hn : 1 ≤ n) (ε : ℝ) :
    ((weaklyTypicalSet D p n ε).ncard : ℝ) ≤ (D : ℝ) ^ ((n : ℝ) * (pmfEntropyBase D p + ε)) := by
  classical
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  let A : Finset (Fin n → X) := (weaklyTypicalSet D p n ε).toFinset
  have hncard : (weaklyTypicalSet D p n ε).ncard = A.card := by
    rw [← Set.ncard_coe_finset A]; simp [A]
  have hlow : (A.card : ℝ) * (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p + ε)) ≤ 1 := by
    calc (A.card : ℝ) * (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p + ε))
      _ = ∑ _x ∈ A, (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p + ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ p) x).toReal := Finset.sum_le_sum fun x hx ↦
          rpow_le_toReal_pi_of_mem_weaklyTypicalSet hD hn (by simpa [A] using hx)
      _ ≤ ∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
      _ = 1 := (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one
  have hpow_pos : 0 < (D : ℝ) ^ ((n : ℝ) * (pmfEntropyBase D p + ε)) :=
    Real.rpow_pos_of_pos hD_pos _
  have hneg : (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p + ε)) =
      ((D : ℝ) ^ ((n : ℝ) * (pmfEntropyBase D p + ε)))⁻¹ := by
    rw [← Real.rpow_neg hD_pos.le, neg_mul]
  rw [hneg, ← div_eq_mul_inv, div_le_one hpow_pos] at hlow
  rwa [hncard]

/-- **Eventually lower typical-set cardinality bound**: for `D ≥ 2` and `ε > 0`, for all
sufficiently large `n`,
$(1 - \varepsilon) D^{n(H_D(p) - \varepsilon)} \le |\mathcal{A}_\varepsilon^{(n)}(p)|$. -/
theorem eventually_le_ncard_weaklyTypicalSet [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (D : ℝ) ^ ((n : ℝ) * (pmfEntropyBase D p - ε)) ≤
        ((weaklyTypicalSet D p n ε).ncard : ℝ) := by
  classical
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hprob := (tendsto_toOuterMeasure_weaklyTypicalSet_one hD p hε).eventually
    (lt_mem_nhds (show 1 - ε < 1 by linarith))
  filter_upwards [Filter.eventually_ge_atTop 1, hprob] with n hn hgt
  let A : Finset (Fin n → X) := (weaklyTypicalSet D p n ε).toFinset
  have hncard : (weaklyTypicalSet D p n ε).ncard = A.card := by
    rw [← Set.ncard_coe_finset A]; simp [A]
  have hsum : ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure (weaklyTypicalSet D p n ε)).toReal =
      ∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
    rw [← toReal_toOuterMeasure_eq_sum_finset (PMF.pi (fun _ : Fin n ↦ p)) A]
    congr 2; ext x; simp [A]
  have hup : 1 - ε ≤ (A.card : ℝ) * (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p - ε)) := by
    calc 1 - ε ≤ ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
            (weaklyTypicalSet D p n ε)).toReal := hgt.le
      _ = ∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ p) x).toReal := hsum
      _ ≤ ∑ _x ∈ A, (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p - ε)) :=
          Finset.sum_le_sum fun x hx ↦
            toReal_pi_le_rpow_of_mem_weaklyTypicalSet hD hn (by simpa [A] using hx)
      _ = (A.card : ℝ) * (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p - ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hpow_pos : 0 < (D : ℝ) ^ ((n : ℝ) * (pmfEntropyBase D p - ε)) :=
    Real.rpow_pos_of_pos hD_pos _
  have hneg : (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p - ε)) =
      ((D : ℝ) ^ ((n : ℝ) * (pmfEntropyBase D p - ε)))⁻¹ := by
    rw [← Real.rpow_neg hD_pos.le, neg_mul]
  rw [hncard]
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hpow_pos] at hup
  exact hup

/-- **Shannon--McMillan--Breiman Asymptotic Equipartition Property (i.i.d. finite alphabet)**:
combines probability concentration $\Pr\{X^n \in \mathcal{A}_\varepsilon^{(n)}(p)\} \to 1$,
uniform point probability sandwich $D^{-n(H_D(p)+\varepsilon)} \le p^{\otimes n}(x) \le
D^{-n(H_D(p)-\varepsilon)}$ for all $x \in \mathcal{A}_\varepsilon^{(n)}(p)$, and the
eventual cardinality sandwich $(1-\varepsilon) D^{n(H_D(p)-\varepsilon)} \le
|\mathcal{A}_\varepsilon^{(n)}(p)| \le D^{n(H_D(p)+\varepsilon)}$. -/
theorem typicalSet_shannonMcMillan_aep [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
        (fun n : ℕ ↦ ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
          (weaklyTypicalSet D p n ε)).toReal)
        Filter.atTop (nhds 1) ∧
      (∀ {n : ℕ} {x : Fin n → X}, 1 ≤ n → x ∈ weaklyTypicalSet D p n ε →
        (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p + ε)) ≤ (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ (D : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase D p - ε))) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 - ε) * (D : ℝ) ^ ((n : ℝ) * (pmfEntropyBase D p - ε)) ≤
          ((weaklyTypicalSet D p n ε).ncard : ℝ) ∧
        ((weaklyTypicalSet D p n ε).ncard : ℝ) ≤ (D : ℝ) ^ ((n : ℝ) * (pmfEntropyBase D p + ε))) :=
  ⟨tendsto_toOuterMeasure_weaklyTypicalSet_one hD p hε,
    fun hn hx ↦ ⟨rpow_le_toReal_pi_of_mem_weaklyTypicalSet hD hn hx,
      toReal_pi_le_rpow_of_mem_weaklyTypicalSet hD hn hx⟩,
    (eventually_le_ncard_weaklyTypicalSet hD p hε).mp
      ((Filter.eventually_ge_atTop 1).mono fun _ hn hlo ↦
        ⟨hlo, ncard_weaklyTypicalSet_le hD p hn ε⟩)⟩

end WeaklyTypicalAEP

/-! ### 3. Block Source Coding via Weakly Typical Sets and Rate Convergence -/

section BlockSourceCoding

variable {X A : Type*}

/-- **Asymptotic block-coding rate theorem**: for any finite source alphabet `X`, code alphabet
`A` (`|A| ≥ 2`), and arbitrary `p : PMF X`, the minimum normalized $n$-block prefix-free code rate
$\frac{1}{n} L^*(p^{\otimes n}, |A|)$ converges to $H_{|A|}(p)$ as $n \to \infty$. -/
theorem blockCoding_rate_tendsto_entropy [Fintype X] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (p : PMF X) :
    Filter.Tendsto
      (fun n : ℕ ↦ optimalPrefixExpectedLength (PMF.pi fun _ : Fin n ↦ p) (Fintype.card A) / n)
      Filter.atTop (nhds (pmfEntropyBase (Fintype.card A) p)) := by
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      pmfEntropyBase (Fintype.card A) p ≤
        optimalPrefixExpectedLength (PMF.pi fun _ : Fin n ↦ p) (Fintype.card A) / n ∧
      optimalPrefixExpectedLength (PMF.pi fun _ : Fin n ↦ p) (Fintype.card A) / n ≤
        pmfEntropyBase (Fintype.card A) p + 1 / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨hlo, hhi⟩ := shannonSourceCoding_expectedLength_le hA (PMF.pi fun _ : Fin n ↦ p)
    rw [pmfEntropyBase_pi_const] at hlo hhi
    refine ⟨(le_div_iff₀ hn_pos).mpr (by linarith), (div_le_iff₀ hn_pos).mpr ?_⟩
    calc optimalPrefixExpectedLength (PMF.pi fun _ : Fin n ↦ p) (Fintype.card A)
      _ ≤ (n : ℝ) * pmfEntropyBase (Fintype.card A) p + 1 := hhi
      _ = (pmfEntropyBase (Fintype.card A) p + 1 / (n : ℝ)) * (n : ℝ) := by
          field_simp [hn_pos.ne']
  have htend : Filter.Tendsto (fun n : ℕ ↦ pmfEntropyBase (Fintype.card A) p + 1 / (n : ℝ))
      Filter.atTop (nhds (pmfEntropyBase (Fintype.card A) p)) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr
        fun n ↦ (one_div (n : ℝ)).symm
    simpa only [add_zero] using (tendsto_const_nhds (x :=
      pmfEntropyBase (Fintype.card A) p)).add hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **AEP-guided fixed-length block coding theorem**: for any `p : PMF X`, `2 ≤ Fintype.card A`,
and tolerance `ε > 0`, for all sufficiently large `n` there exists an injective prefix-free block
code `c : (Fin n → X) → List A` built around `T = weaklyTypicalSet |A| p n (ε / 4)` such that
`Pr{X^n ∈ T} ≥ 1 - ε`, every `x ∈ T` has codeword length rate `< H_{|A|}(p) + ε`, and the
expected block rate satisfies `H_{|A|}(p) ≤ L(p^{\otimes n}, |c|) / n < H_{|A|}(p) + ε`. -/
theorem exists_typicalSet_blockCode_of_lt [Fintype X] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (p : PMF X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (c : (Fin n → X) → List A), IsPrefixFreeCode c ∧
        1 - ε ≤ ((PMF.pi fun _ : Fin n ↦ p).toOuterMeasure
          (weaklyTypicalSet (Fintype.card A) p n (ε / 4))).toReal ∧
        (∀ x ∈ weaklyTypicalSet (Fintype.card A) p n (ε / 4),
          ((c x).length : ℝ) / n < pmfEntropyBase (Fintype.card A) p + ε) ∧
        pmfEntropyBase (Fintype.card A) p ≤
          expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun x ↦ (c x).length) / n ∧
        expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun x ↦ (c x).length) / n <
          pmfEntropyBase (Fintype.card A) p + ε := by
  classical
  -- Step 1: Choose threshold blocklength `N₁` ensuring `Pr{T} ≥ 1 - ε`, `K / n < ε / 4`,
  -- and `2 / n < ε / 4`.
  let D : ℕ := Fintype.card A
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have hAEP := typicalSet_shannonMcMillan_aep hA p hδ
  have hprob := hAEP.1.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))
  set σ2 : ℝ := ∑ a : X, (p a).toReal * (if p a = 0 then 0 else Real.logb D (p a).toReal) ^ 2
  let M : ℕ := Nat.clog D (Fintype.card X)
  have hσ2_nn : 0 ≤ σ2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  let K : ℝ := (1 / δ ^ 2) * σ2 * (M + 2)
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * (K + 1)) by positivity)
  have hN₀' : ∀ n : ℕ, N₀ + 1 ≤ n → K / n < ε / 4 := fun n hn ↦ by
    have h1 : (1 : ℝ) / n ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
    have hlt : (1 : ℝ) / n < ε / (4 * (K + 1)) :=
      h1.trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hN₀)
    have hK_lt : K < K + 1 := by linarith
    calc K / n = K * ((1 : ℝ) / n) := div_eq_mul_one_div K n
      _ ≤ (K + 1) * ((1 : ℝ) / n) := mul_le_mul_of_nonneg_right hK_lt.le (by positivity)
      _ < (K + 1) * (ε / (4 * (K + 1))) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 4 := by field_simp [(by positivity : K + 1 ≠ 0)]
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (show 0 < ε / 8 by linarith)
  let N₁ := max (max (N₀ + 1) (N₂ + 1)) 1
  filter_upwards [Filter.eventually_ge_atTop N₁, hprob] with n hn hprob_gt
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h2n : (2 : ℝ) / n < ε / 4 := by
    have h1 : (1 : ℝ) / n ≤ 1 / ((N₂ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    have hlt : (1 : ℝ) / n < ε / 8 :=
      h1.trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hN₂)
    calc (2 : ℝ) / n = 2 * ((1 : ℝ) / n) := by ring
      _ < 2 * (ε / 8) := mul_lt_mul_of_pos_left hlt (by norm_num)
      _ = ε / 4 := by ring
  have hKn : K / n < ε / 4 :=
    hN₀' n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  -- Step 2: Assign two-tier codeword lengths `L_typ` on `T` and `L_atyp` on `Tᶜ`, and verify Kraft.
  let T : Finset (Fin n → X) := (weaklyTypicalSet D p n δ).toFinset
  have hT_card : (T.card : ℝ) ≤ (D : ℝ) ^ ((n : ℝ) * (pmfEntropyBase D p + δ)) := by
    have hc := ncard_weaklyTypicalSet_le hA p hn1 δ
    rwa [show (weaklyTypicalSet D p n δ).ncard = T.card from by
      rw [← Set.ncard_coe_finset T]; simp [T]] at hc
  let L0 : ℕ := ⌈(n : ℝ) * (pmfEntropyBase D p + δ)⌉₊
  let L_typ : ℕ := L0 + 1
  let L_atyp : ℕ := n * M + 2
  have hL_typ_pow : (T.card : ℝ) * (1 / (D : ℝ)) ^ L_typ ≤ 1 / (D : ℝ) := by
    have hexp_ge : (n : ℝ) * (pmfEntropyBase D p + δ) ≤ (L0 : ℝ) :=
      Nat.le_ceil ((n : ℝ) * (pmfEntropyBase D p + δ))
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
    have hpow_le : (T.card : ℝ) ≤ (D : ℝ) ^ L0 := by
      refine hT_card.trans ?_
      have hr := Real.rpow_le_rpow_of_exponent_le hD1 hexp_ge
      rwa [Real.rpow_natCast] at hr
    calc (T.card : ℝ) * (1 / (D : ℝ)) ^ L_typ
      _ = (T.card : ℝ) * ((1 / (D : ℝ)) ^ L0 * (1 / (D : ℝ))) := by
          rw [show L_typ = L0 + 1 from rfl, pow_succ]
      _ ≤ (D : ℝ) ^ L0 * ((1 / (D : ℝ)) ^ L0 * (1 / (D : ℝ))) := by gcongr
      _ = 1 / (D : ℝ) := by
          rw [← mul_assoc, one_div_pow, mul_one_div_cancel (pow_ne_zero _ hD_pos.ne'), one_mul]
  have hL_atyp_pow : ((Fintype.card X : ℝ) ^ n) * (1 / (D : ℝ)) ^ L_atyp ≤ 1 / (D : ℝ) ^ 2 := by
    have hcardX : (Fintype.card X : ℝ) ≤ (D : ℝ) ^ M := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < D) (Fintype.card X)
    have hpowX : (Fintype.card X : ℝ) ^ n ≤ (D : ℝ) ^ (n * M) := by
      calc (Fintype.card X : ℝ) ^ n
        _ ≤ ((D : ℝ) ^ M) ^ n := by gcongr
        _ = (D : ℝ) ^ (n * M) := by rw [← pow_mul, mul_comm]
    calc ((Fintype.card X : ℝ) ^ n) * (1 / (D : ℝ)) ^ L_atyp
      _ = ((Fintype.card X : ℝ) ^ n) *
            ((1 / (D : ℝ)) ^ (n * M) * (1 / (D : ℝ)) ^ 2) := by
          rw [show L_atyp = n * M + 2 from rfl, pow_add]
      _ ≤ (D : ℝ) ^ (n * M) * ((1 / (D : ℝ)) ^ (n * M) * (1 / (D : ℝ)) ^ 2) := by gcongr
      _ = 1 / (D : ℝ) ^ 2 := by
          rw [← mul_assoc, one_div_pow, mul_one_div_cancel (pow_ne_zero _ hD_pos.ne'), one_mul,
            one_div_pow]
  let ℓ : (Fin n → X) → ℕ := fun x ↦ if x ∈ T then L_typ else L_atyp
  have hKraft : ∑ x : Fin n → X, (1 / (D : ℝ)) ^ ℓ x ≤ 1 := by
    have hsplit : ∑ x : Fin n → X, (1 / (D : ℝ)) ^ ℓ x =
        (∑ x ∈ T, (1 / (D : ℝ)) ^ L_typ) + ∑ x ∈ Tᶜ, (1 / (D : ℝ)) ^ L_atyp := by
      rw [← Finset.sum_add_sum_compl T (fun x ↦ (1 / (D : ℝ)) ^ ℓ x)]
      congr 1
      · exact Finset.sum_congr rfl fun x hx ↦ by simp [ℓ, hx]
      · exact Finset.sum_congr rfl fun x hx ↦ by simp [ℓ, Finset.mem_compl.mp hx]
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    have hTc : (Tᶜ.card : ℝ) ≤ (Fintype.card X : ℝ) ^ n := by
      exact_mod_cast (Finset.card_le_univ Tᶜ).trans_eq (by simp [Fintype.card_pi])
    have h1 : (Tᶜ.card : ℝ) * (1 / (D : ℝ)) ^ L_atyp ≤ 1 / (D : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right hTc (by positivity)).trans hL_atyp_pow
    have hD2 : 1 / (D : ℝ) + 1 / (D : ℝ) ^ 2 ≤ 1 := by
      have h2le : (2 : ℝ) ≤ D := by exact_mod_cast hA
      have hsq : (4 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
      have h1_le : 1 / (D : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2le
      have h2_le : 1 / (D : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    linarith
  -- Step 3: Build prefix-free block code from Kraft and bound pointwise and expected rates.
  have instA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c, hpf, hlen⟩ := kraftExist_prefixFree_of_sum_le_one (A := A) ℓ hKraft
  have hL_typ_lt : (L_typ : ℝ) / n < pmfEntropyBase D p + ε / 2 := by
    have hceil : (L0 : ℝ) < (n : ℝ) * (pmfEntropyBase D p + δ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hn_pos.le (add_nonneg (pmfEntropyBase_nonneg D p) hδ.le))
    have hlt_n : (L_typ : ℝ) < (n : ℝ) * (pmfEntropyBase D p + δ) + 2 := by
      dsimp [L_typ]; push_cast; linarith
    rw [div_lt_iff₀ hn_pos]
    calc (L_typ : ℝ) < (n : ℝ) * (pmfEntropyBase D p + δ) + 2 := hlt_n
      _ < (n : ℝ) * (pmfEntropyBase D p + δ) + (n : ℝ) * (ε / 4) := by
          have h2' : (2 : ℝ) < (ε / 4) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp h2n
          linarith
      _ = (pmfEntropyBase D p + ε / 2) * (n : ℝ) := by dsimp [δ]; ring
  have hL_typ_lt_full : (L_typ : ℝ) / n < pmfEntropyBase D p + ε := by linarith
  have hexp_lt : expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun x ↦ (c x).length) / n <
      pmfEntropyBase D p + ε := by
    have hpi_sum := (PMF.pi fun _ : Fin n ↦ p).sum_toReal_eq_one
    have hexp_eq : expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun x ↦ (c x).length) =
        (∑ x ∈ T, (PMF.pi (fun _ : Fin n ↦ p) x).toReal) * (L_typ : ℝ) +
        (∑ x ∈ Tᶜ, (PMF.pi (fun _ : Fin n ↦ p) x).toReal) * (L_atyp : ℝ) := by
      rw [expectedCodeLength_def, ← Finset.sum_add_sum_compl T
        (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal * ((c x).length : ℝ))]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx ↦ by rw [hlen x]; simp [ℓ, hx]
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx ↦ by
          rw [hlen x]; simp [ℓ, Finset.mem_compl.mp hx]
    have hT_mass_le1 : ∑ x ∈ T, (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq hpi_sum
    have hcompl_eq : ∑ x ∈ Tᶜ, (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
        ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure (weaklyTypicalSet D p n δ)ᶜ).toReal := by
      rw [← toReal_toOuterMeasure_eq_sum_finset (PMF.pi (fun _ : Fin n ↦ p)) Tᶜ]
      congr 2; ext x; simp [T]
    have hcheb_T : ∑ x ∈ Tᶜ, (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ (1 / δ ^ 2) * (σ2 / n) := by
      rw [hcompl_eq]; exact toOuterMeasure_compl_weaklyTypicalSet_le hA p hn1 hδ
    have hLatyp_le : (L_atyp : ℝ) / n ≤ (M : ℝ) + 2 := by
      dsimp [L_atyp]; push_cast
      rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
      have h2_le : (2 : ℝ) / n ≤ 2 := by
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        exact div_le_self (by norm_num) h1n
      linarith
    have hterm1 : (∑ x ∈ T, (PMF.pi (fun _ : Fin n ↦ p) x).toReal) * ((L_typ : ℝ) / n) ≤
        (L_typ : ℝ) / n :=
      mul_le_of_le_one_left (by positivity) hT_mass_le1
    have hterm2 : (∑ x ∈ Tᶜ, (PMF.pi (fun _ : Fin n ↦ p) x).toReal) * ((L_atyp : ℝ) / n) ≤
        K / n := by
      calc (∑ x ∈ Tᶜ, (PMF.pi (fun _ : Fin n ↦ p) x).toReal) * ((L_atyp : ℝ) / n)
        _ ≤ ((1 / δ ^ 2) * (σ2 / n)) * ((M : ℝ) + 2) :=
            mul_le_mul hcheb_T hLatyp_le (by positivity) (by positivity)
        _ = K / n := by dsimp [K]; ring
    rw [hexp_eq, add_div, mul_div_assoc, mul_div_assoc]
    linarith
  refine ⟨c, hpf, hprob_gt.le, fun x hx ↦ ?_,
    hpf.pmfEntropyBase_le_blockRate hn1 hA p,
    hexp_lt⟩
  have hxT : x ∈ T := by simpa [T] using hx
  rw [hlen x]
  simpa [ℓ, hxT] using hL_typ_lt_full

end BlockSourceCoding

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma uniformFintype_bool_entropy_and_surprisal :
    pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ x : Fin n → Bool, sampleSurprisal 2 (PMF.uniformFintype Bool) x = 1 := by
  let p := PMF.uniformFintype Bool
  have hp_val : ∀ b : Bool, (p b).toReal = 1 / 2 := fun b ↦ by
    simp [p, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hH : pmfEntropyBase 2 p = 1 := by
    rw [pmfEntropyBase_def, Fintype.sum_bool, hp_val false, hp_val true, Real.negMulLog_def]
    simp only [one_div, Real.log_inv, Nat.cast_ofNat]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]; norm_num
  refine ⟨hH, fun {n} hn x ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  simp only [sampleSurprisal_def, hn0, ↓reduceIte]
  change -(Real.logb 2 (∏ i : Fin n, (p (x i)).toReal)) / (n : ℝ) = 1
  simp_rw [hp_val]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.logb, Real.log_pow,
    one_div, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  field_simp [hlog2, hnR]

-- Non-vacuity and weak-vs-strong typicality separation witnesses on the uniform binary source:
-- alternating and constant blocks both lie in `weaklyTypicalSet 2 p 2 0`, while `(0, 0)` fails
-- strong typicality `stronglyTypicalSet p 2 (1 / 4)`.
example :
    (∃ (p : PMF Bool) (x : Fin 2 → Bool),
      pmfEntropyBase 2 p = 1 ∧
      x ∈ weaklyTypicalSet 2 p 2 0 ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
          (weaklyTypicalSet 2 p n (1 / 4))).toReal)
        Filter.atTop (nhds 1)) ∧
    (∃ (p : PMF Bool) (x : Fin 2 → Bool),
      x ∈ weaklyTypicalSet 2 p 2 0 ∧ x ∉ stronglyTypicalSet p 2 (1 / 4)) := by
  let p := PMF.uniformFintype Bool
  obtain ⟨hH, hsurp⟩ := uniformFintype_bool_entropy_and_surprisal
  have hp_ne : ∀ b : Bool, p b ≠ 0 := fun b ↦ by simp [p, PMF.uniformFintype_apply]
  have hp_val : (p true).toReal = 1 / 2 := by
    simp [p, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hmem_alt : (fun i : Fin 2 ↦ decide (i = 0)) ∈ weaklyTypicalSet 2 p 2 0 :=
    ⟨fun _ ↦ hp_ne _, by rw [hsurp (by omega), hH, sub_self, abs_zero]⟩
  have hmem_const : (fun _ : Fin 2 ↦ false) ∈ weaklyTypicalSet 2 p 2 0 :=
    ⟨fun _ ↦ hp_ne _, by rw [hsurp (by omega), hH, sub_self, abs_zero]⟩
  have hnot_strong : (fun _ : Fin 2 ↦ false) ∉ stronglyTypicalSet p 2 (1 / 4) := by
    intro hmem
    have ht := (mem_stronglyTypicalSet.mp hmem) true
    have hocc : Function.occCount (fun _ : Fin 2 ↦ false) true = 0 := by
      rw [Function.occCount_eq_card_filter]; simp
    rw [empiricalFreq_def, hocc, Nat.cast_zero, zero_div, hp_val] at ht
    norm_num at ht
  exact ⟨⟨p, fun i ↦ decide (i = 0), hH, hmem_alt,
    tendsto_toOuterMeasure_weaklyTypicalSet_one (by omega : 2 ≤ 2) p (by norm_num)⟩,
    ⟨p, fun _ ↦ false, hmem_const, hnot_strong⟩⟩

end Witnesses

end PaperLib.InformationTheory.SourceCoding

end
