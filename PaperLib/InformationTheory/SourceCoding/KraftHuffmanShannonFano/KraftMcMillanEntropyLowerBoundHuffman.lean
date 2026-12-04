/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.SourceCoding.Core.HuffmanCoding

import PaperLib.InformationTheory.SourceCoding.Core.KraftShannon
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Kraft--McMillan, Shannon Source Coding, Shannon--Fano--Elias, and Huffman Optimality

Unified theory of variable-length noiseless source coding on finite alphabets, proved under
standard Lean axioms:
1. McMillan's tensor-power bound and limit $\sum_x |A|^{-|c(x)|} \le 1$, Kraft's constructive
   tree-allocation theorem, and the prefix-free $\leftrightarrow$ uniquely decodable
   $\leftrightarrow$ Kraft-sum equivalence.
2. Shannon's source-coding lower bound $H_{|A|}(p) \le L(p, |c|)$ via Gibbs's KL-divergence
   nonnegativity, exact $D$-adic equality characterization, and exact Kraft--Gibbs redundancy
   decomposition separating KL mismatch from Kraft-sum slack $-\log_D K(\ell)$.
3. Shannon--Fano ceiling code upper bound $H_D(p) \le L(p, |c|) < H_D(p) + 1$ (on full support,
   support-restricted sources, and $n$-fold block codes) together with the explicit
   cumulative-distribution Shannon--Fano--Elias binary prefix code and its $H_2(p) + 2$ bound.
4. Optimality of Huffman's bottom-up minimum-pair merging over all binary prefix-free and
   uniquely decodable codes, probability--depth monotonicity, Huffman sandwich bounds, dyadic
   exactness, and tree depth upper bound `t.maxDepth ≤ S.card - 1`.

## Main definitions

* `PaperLib.InformationTheory.SourceCoding.kraftSum`: the $D$-ary Kraft sum
  $\sum_{x \in X} D^{-\ell(x)}$.
* `PaperLib.InformationTheory.SourceCoding.codeRedundancy`: base-$D$ source-coding redundancy
  $R_D(p, \ell) = L(p, \ell) - H_D(p)$.
* `PaperLib.InformationTheory.SourceCoding.modifiedCumDist`: modified cumulative distribution
  $\bar{F}(x) = \sum_{y < x} p(y) + \tfrac{1}{2} p(x)$ on a linearly ordered finite alphabet.
* `PaperLib.InformationTheory.SourceCoding.binaryPrefixBits`: first `L` fractional binary bits
  of a real number.
* `PaperLib.InformationTheory.SourceCoding.sfeCodeword`: explicit Shannon--Fano--Elias binary
  prefix codeword.

## Main results

* `PaperLib.InformationTheory.SourceCoding.mcmillan_tensorPower_ineq`,
  `PaperLib.InformationTheory.SourceCoding.kraftMcMillan_uniquelyDecodable_sum_le_one`,
  `PaperLib.InformationTheory.SourceCoding.kraft_prefixFreeCode_exists_iff`,
  `PaperLib.InformationTheory.SourceCoding.kraftMcMillan_prefixFree_uniquelyDecodable_equiv`
  (and its positive-length variant): McMillan's tensor-power bound, Kraft existence, and
  realizability equivalences.
* `PaperLib.InformationTheory.SourceCoding.prefixCode_expectedLength_ge_shannonEntropy`,
  `PaperLib.InformationTheory.SourceCoding.uniquelyDecodableCode_expectedLength_ge_shannonEntropy`,
  `PaperLib.InformationTheory.SourceCoding.expectedCodeLength_eq_shannonEntropy_iff` (and the
  uniquely decodable characterization),
  `PaperLib.InformationTheory.SourceCoding.codeRedundancy_nonneg`,
  `PaperLib.InformationTheory.SourceCoding.codeRedundancy_mono`,
  `PaperLib.InformationTheory.SourceCoding.codeRedundancy_eq_klDiv_sub_log_kraftSum`:
  Shannon source-coding lower bound, $D$-adic equality criterion, and Kraft--Gibbs redundancy
  decomposition.
* `PaperLib.InformationTheory.SourceCoding.shannonFano_expectedLength_lt_entropy_add_one` (with
  support-restricted and block-rate variants),
  `PaperLib.InformationTheory.SourceCoding.isPrefixFreeCode_sfeCodeword`,
  `PaperLib.InformationTheory.SourceCoding.shannonFanoElias_expectedLength_lt_entropy_add_two`:
  Shannon--Fano single-symbol, support-restricted, and block-rate bounds, and explicit
  Shannon--Fano--Elias coding.
* `PaperLib.InformationTheory.SourceCoding.huffmanSiblingMerge_optimalPrefixCode`,
  `PaperLib.InformationTheory.SourceCoding.huffmanSiblingMerge_optimalUniquelyDecodableCode`,
  `PaperLib.InformationTheory.SourceCoding.huffmanTree_depth_anti_of_lt`,
  `PaperLib.InformationTheory.SourceCoding.huffmanCode_expectedLength_le_entropy_add_one`,
  `PaperLib.InformationTheory.SourceCoding.huffmanCode_expectedLength_lt_entropy_add_one`,
  `PaperLib.InformationTheory.SourceCoding.huffmanCode_expectedLength_eq_of_dyadic`,
  `PaperLib.InformationTheory.SourceCoding.huffmanTree_maxDepth_le_card_sub_one`,
  `PaperLib.InformationTheory.SourceCoding.huffmanCode_length_le_card_sub_one_of_ne_zero`,
  `PaperLib.InformationTheory.SourceCoding.exists_optimalPrefixCode_length_le_card_sub_one`:
  Huffman optimality over prefix-free and uniquely decodable codes, depth monotonicity, sandwich
  bounds, dyadic exactness, and depth cap.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][cover_thomas_2006] (2006),
  2nd ed., Wiley-Interscience, Hoboken, NJ, Chapter 5 (Data Compression),
  doi:10.1002/047174882X, ISBN 978-0-471-24195-9.
* [C. E. Shannon, *A Mathematical Theory of Communication*][shannon_1948] (1948), *The Bell System
  Technical Journal* 27, no. 3, 379–423, Part I, Section 9 (Theorem 9),
  doi:10.1002/j.1538-7305.1948.tb01338.x.

## Tags

Kraft-McMillan inequality, Shannon source coding, Shannon-Fano-Elias coding, Huffman coding,
code redundancy
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open _root_.InformationTheory (IsPrefixFreeCode IsUniquelyDecodableCode expectedCodeLength
  expectedCodeLength_def pmfEntropyBase pmfEntropyBase_def
  pmfEntropyBase_le_expectedCodeLength expectedCodeLength_eq_pmfEntropyBase_iff
  exists_isPrefixFreeCode_shannon_bounds exists_isPrefixFreeCode_restrictSupport_shannon_bounds
  exists_isPrefixFreeCode_blockRate_bounds isPrefixFreeCode_iff_forall_prefix)
open _root_.InformationTheory.SourceCoding (HuffmanTree huffmanCode isPrefixFreeCode_huffmanCode
  mcmillan_tensorPower_bound mcmillan_le_one_of_tensorPower
  exists_isPrefixFreeCode_length_iff_sum_le_one kraftMcMillan_uniquelyDecodable_iff
  kraftMcMillan_uniquelyDecodable_iff_of_pos_length expectedCodeLength_eq_pmfEntropyBase_iff_code
  exists_isPrefixFreeCode_shannon_le_base kraftExist_prefixFree_of_sum_le_one)

namespace PaperLib.InformationTheory.SourceCoding

/-! ### 1. Kraft--McMillan Inequality, Tensor-Power Bound, and Realizability Equivalence -/

section KraftMcMillanSection

/-- Kraft sum $K_D(\ell) = \sum_{x \in X} D^{-\ell(x)}$ for length profile `ℓ : X → ℕ`. -/
def kraftSum {X : Type*} [Fintype X] (D : ℕ) (ℓ : X → ℕ) : ℝ :=
  ∑ x : X, (1 / (D : ℝ)) ^ ℓ x

/-- Definitional unfolding of `kraftSum`. -/
lemma kraftSum_def {X : Type*} [Fintype X] (D : ℕ) (ℓ : X → ℕ) :
    kraftSum D ℓ = ∑ x : X, (1 / (D : ℝ)) ^ ℓ x := by
  rw [kraftSum]

/-- Pointwise evaluation / rewriting lemma for `kraftSum`. -/
lemma kraftSum_apply {X : Type*} [Fintype X] (D : ℕ) (ℓ : X → ℕ) :
    kraftSum D ℓ = ∑ x : X, (1 / (D : ℝ)) ^ ℓ x := by
  rw [kraftSum]

/-- `kraftSum D ℓ` is always nonnegative. -/
theorem kraftSum_nonneg {X : Type*} [Fintype X] (D : ℕ) (ℓ : X → ℕ) :
    0 ≤ kraftSum D ℓ :=
  Finset.sum_nonneg fun x _ ↦ pow_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg D)) (ℓ x)

/-- When `Nonempty X` and `1 ≤ D`, `kraftSum D ℓ` is strictly positive. -/
theorem kraftSum_pos {X : Type*} [Fintype X] [Nonempty X] {D : ℕ} (hD : 1 ≤ D) (ℓ : X → ℕ) :
    0 < kraftSum D ℓ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hx₀ : 0 < (1 / (D : ℝ)) ^ ℓ x₀ := pow_pos (one_div_pos.mpr hD_pos) (ℓ x₀)
  exact hx₀.trans_le (Finset.single_le_sum (fun x _ ↦
    pow_nonneg (one_div_nonneg.mpr hD_pos.le) (ℓ x)) (Finset.mem_univ x₀))

/-- **McMillan's $k$-th tensor-power bound**: for any injective uniquely decodable code `c`
over a nonempty finite alphabet `A` and any $k \ge 1$,
$(\sum_{x \in X} |A|^{-|c(x)|})^k \le k \cdot \max_{x \in X} |c(x)| + 1$. -/
theorem mcmillan_tensorPower_ineq {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]
    {c : X → List A} (hc : IsUniquelyDecodableCode c) {k : ℕ} (hk : 1 ≤ k) :
    (∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length) ^ k ≤
      (k : ℝ) * ((Finset.univ.sup fun x : X ↦ (c x).length : ℕ) : ℝ) + 1 :=
  mcmillan_tensorPower_bound hc hk

/-- **McMillan's theorem**: every injective uniquely decodable code `c : X → List A` over a
nonempty finite alphabet `A` satisfies $\sum_{x \in X} |A|^{-|c(x)|} \le 1$. -/
theorem kraftMcMillan_uniquelyDecodable_sum_le_one {X A : Type*} [Fintype X] [Fintype A]
    [Nonempty A] {c : X → List A} (hc : IsUniquelyDecodableCode c) :
    ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length ≤ 1 :=
  mcmillan_le_one_of_tensorPower hc

/-- **Kraft's constructive prefix-free tree existence theorem**: for finite `X`, nonempty finite
`A`, and `ℓ : X → ℕ`, there exists an injective prefix-free code `c : X → List A` with
`∀ x, (c x).length = ℓ x` if and only if $\sum_{x \in X} |A|^{-\ell(x)} \le 1$. -/
theorem kraft_prefixFreeCode_exists_iff {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]
    (ℓ : X → ℕ) :
    (∃ c : X → List A, IsPrefixFreeCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
      ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1 :=
  exists_isPrefixFreeCode_length_iff_sum_le_one ℓ

/-- **Full Kraft--McMillan equivalence**: for finite `X` with `|X| ≥ 2` and nonempty finite
`A`, prefix-free realizability, uniquely decodable realizability, and the Kraft inequality
$\sum_{x \in X} |A|^{-\ell(x)} \le 1$ are pairwise equivalent. -/
theorem kraftMcMillan_prefixFree_uniquelyDecodable_equiv {X A : Type*} [Fintype X] [Nontrivial X]
    [Fintype A] [Nonempty A] (ℓ : X → ℕ) :
    ((∃ c : X → List A, IsPrefixFreeCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
        (∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x)) ∧
      ((∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
        ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1) :=
  kraftMcMillan_uniquelyDecodable_iff ℓ

/-- Positive-length Kraft--McMillan equivalence on arbitrary finite `X` whenever `∀ x, 1 ≤ ℓ x`. -/
theorem kraftMcMillan_prefixFree_uniquelyDecodable_equiv_of_pos_length {X A : Type*}
    [Fintype X] [Fintype A] [Nonempty A] (ℓ : X → ℕ) (hpos : ∀ x : X, 1 ≤ ℓ x) :
    ((∃ c : X → List A, IsPrefixFreeCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
        (∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x)) ∧
      ((∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
        ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1) :=
  kraftMcMillan_uniquelyDecodable_iff_of_pos_length ℓ hpos

end KraftMcMillanSection

/-! ### 2. Shannon Lower Bound, Exact Equality Characterization, and Redundancy Decomposition -/

section EntropyLowerBoundAndRedundancy

/-- Base-$D$ source-coding redundancy $R_D(p, \ell) = L(p, \ell) - H_D(p)$. -/
def codeRedundancy {X : Type*} [Fintype X] (D : ℕ) (p : PMF X) (ℓ : X → ℕ) : ℝ :=
  expectedCodeLength p ℓ - pmfEntropyBase D p

/-- Definitional unfolding of `codeRedundancy`. -/
lemma codeRedundancy_def {X : Type*} [Fintype X] (D : ℕ) (p : PMF X) (ℓ : X → ℕ) :
    codeRedundancy D p ℓ = expectedCodeLength p ℓ - pmfEntropyBase D p := by
  rw [codeRedundancy]

/-- Pointwise evaluation / rewriting lemma for `codeRedundancy`. -/
lemma codeRedundancy_apply {X : Type*} [Fintype X] (D : ℕ) (p : PMF X) (ℓ : X → ℕ) :
    codeRedundancy D p ℓ = expectedCodeLength p ℓ - pmfEntropyBase D p := by
  rw [codeRedundancy]

/-- **Shannon's source-coding lower bound (prefix-free codes)**: for any injective prefix-free
code `c : X → List A` over an alphabet `A` with `2 ≤ Fintype.card A`,
$H_{|A|}(p) \le L(p, |c|)$. -/
theorem prefixCode_expectedLength_ge_shannonEntropy {X A : Type*} [Fintype X] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (p : PMF X) {c : X → List A} (hc : IsPrefixFreeCode c) :
    pmfEntropyBase (Fintype.card A) p ≤ expectedCodeLength p (fun x ↦ (c x).length) :=
  hc.pmfEntropyBase_le_expectedCodeLength hA p

/-- **Shannon's source-coding lower bound (uniquely decodable codes)**: for any injective
uniquely decodable code `c : X → List A` with `2 ≤ Fintype.card A`,
$H_{|A|}(p) \le L(p, |c|)$. -/
theorem uniquelyDecodableCode_expectedLength_ge_shannonEntropy {X A : Type*} [Fintype X]
    [Fintype A] (hA : 2 ≤ Fintype.card A) (p : PMF X) {c : X → List A}
    (hc : IsUniquelyDecodableCode c) :
    pmfEntropyBase (Fintype.card A) p ≤ expectedCodeLength p (fun x ↦ (c x).length) :=
  hc.pmfEntropyBase_le_expectedCodeLength hA p

/-- **Exact $D$-adic equality characterization (length profiles)**: under Kraft's inequality
$K_D(\ell) \le 1$ ($D \ge 2$), $L(p, \ell) = H_D(p)$ if and only if
$\forall x \in X,\, p(x) = D^{-\ell(x)}$. -/
theorem expectedCodeLength_eq_shannonEntropy_iff {X : Type*} [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    (p : PMF X) {ℓ : X → ℕ} (hKraft : kraftSum D ℓ ≤ 1) :
    expectedCodeLength p ℓ = pmfEntropyBase D p ↔
      ∀ x : X, (p x).toReal = (1 / (D : ℝ)) ^ ℓ x :=
  expectedCodeLength_eq_pmfEntropyBase_iff hD p (by simpa [kraftSum_def] using hKraft)

/-- **Exact $|A|$-adic equality characterization (uniquely decodable codes)**: for any
injective uniquely decodable code `c : X → List A` with `2 ≤ Fintype.card A`,
$L(p, |c|) = H_{|A|}(p) \iff \forall x \in X,\, p(x) = |A|^{-|c(x)|}$. -/
theorem uniquelyDecodableCode_expectedLength_eq_shannonEntropy_iff {X A : Type*} [Fintype X]
    [Fintype A] (hA : 2 ≤ Fintype.card A) (p : PMF X) {c : X → List A}
    (hc : IsUniquelyDecodableCode c) :
    expectedCodeLength p (fun x ↦ (c x).length) = pmfEntropyBase (Fintype.card A) p ↔
      ∀ x : X, (p x).toReal = (1 / (Fintype.card A : ℝ)) ^ (c x).length :=
  expectedCodeLength_eq_pmfEntropyBase_iff_code hA p hc

/-- Nonnegativity of code redundancy $R_D(p, \ell) \ge 0$ whenever $D \ge 2$ and
$K_D(\ell) \le 1$. -/
theorem codeRedundancy_nonneg {X : Type*} [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X)
    {ℓ : X → ℕ} (hKraft : kraftSum D ℓ ≤ 1) :
    0 ≤ codeRedundancy D p ℓ :=
  sub_nonneg.mpr (pmfEntropyBase_le_expectedCodeLength hD p (by simpa [kraftSum_def] using hKraft))

/-- Pointwise monotonicity of `codeRedundancy`: if `ℓ₁ x ≤ ℓ₂ x` for all `x`, then
`codeRedundancy D p ℓ₁ ≤ codeRedundancy D p ℓ₂`. -/
@[gcongr]
theorem codeRedundancy_mono {X : Type*} [Fintype X] (D : ℕ) (p : PMF X)
    {ℓ₁ ℓ₂ : X → ℕ} (hle : ∀ x : X, ℓ₁ x ≤ ℓ₂ x) :
    codeRedundancy D p ℓ₁ ≤ codeRedundancy D p ℓ₂ := by
  simp only [codeRedundancy_def, sub_le_sub_iff_right, expectedCodeLength_def]
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (by exact_mod_cast hle x) ENNReal.toReal_nonneg

/-- **Exact Kraft--Gibbs redundancy decomposition**: for any nonempty finite alphabet `X`,
$D \ge 2$, `p : PMF X`, and `ℓ : X → ℕ`, letting $q(x) = D^{-\ell(x)} / K_D(\ell)$,
$$R_D(p, \ell) = \frac{\sum_{x \in X} p(x) \log(p(x) / q(x)) - \log K_D(\ell)}{\log D},$$
separating the KL-divergence mismatch $D_{\mathrm{KL}}(p \| q)$ from the Kraft-sum slack
$-\log_D K_D(\ell)$. -/
theorem codeRedundancy_eq_klDiv_sub_log_kraftSum {X : Type*} [Fintype X] [Nonempty X] {D : ℕ}
    (hD : 2 ≤ D) (p : PMF X) (ℓ : X → ℕ) :
    codeRedundancy D p ℓ =
      ((∑ x : X, (p x).toReal *
          Real.log ((p x).toReal / ((1 / (D : ℝ)) ^ ℓ x / kraftSum D ℓ))) -
        Real.log (kraftSum D ℓ)) / Real.log D := by
  -- Step 1: Set normalized Kraft law `q` and expand each KL summand on `p.support`.
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hK_pos : 0 < kraftSum D ℓ := kraftSum_pos (by omega) ℓ
  let q : X → ℝ := fun x ↦ (1 / (D : ℝ)) ^ ℓ x / kraftSum D ℓ
  have hq_pos : ∀ x : X, 0 < q x := fun x ↦
    div_pos (pow_pos (one_div_pos.mpr hD_pos) (ℓ x)) hK_pos
  have hterm : ∀ x : X, (p x).toReal * Real.log ((p x).toReal / q x) =
      (p x).toReal * ((ℓ x : ℝ) * Real.log D + Real.log (kraftSum D ℓ)) -
        Real.negMulLog (p x).toReal := fun x ↦ by
    by_cases hpx : (p x).toReal = 0
    · simp [hpx]
    · have hpx_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx)
      have hlog_q : Real.log (q x) = -(ℓ x : ℝ) * Real.log D - Real.log (kraftSum D ℓ) := by
        rw [show q x = (1 / (D : ℝ)) ^ ℓ x / kraftSum D ℓ from rfl,
          Real.log_div (pow_pos (one_div_pos.mpr hD_pos) (ℓ x)).ne' hK_pos.ne',
          Real.log_pow, one_div, Real.log_inv]
        ring
      rw [Real.log_div hpx_pos.ne' (hq_pos x).ne', hlog_q, Real.negMulLog_def]
      ring
  have hkl : ∑ x : X, (p x).toReal * Real.log ((p x).toReal / q x) =
      Real.log D * codeRedundancy D p ℓ + Real.log (kraftSum D ℓ) := by
    calc ∑ x : X, (p x).toReal * Real.log ((p x).toReal / q x)
      _ = ∑ x : X, ((p x).toReal * ((ℓ x : ℝ) * Real.log D + Real.log (kraftSum D ℓ)) -
            Real.negMulLog (p x).toReal) := Finset.sum_congr rfl fun x _ ↦ hterm x
      _ = (∑ x : X, (p x).toReal * ((ℓ x : ℝ) * Real.log D)) +
            (∑ x : X, (p x).toReal) * Real.log (kraftSum D ℓ) -
            ∑ x : X, Real.negMulLog (p x).toReal := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = Real.log D * codeRedundancy D p ℓ + Real.log (kraftSum D ℓ) := by
          rw [p.sum_toReal_eq_one, codeRedundancy_def, expectedCodeLength_def, pmfEntropyBase_def,
            mul_sub, mul_div_cancel₀ _ hlogD_pos.ne', Finset.mul_sum]
          have h1 : ∑ x : X, (p x).toReal * ((ℓ x : ℝ) * Real.log D) =
              ∑ x : X, Real.log D * ((p x).toReal * (ℓ x : ℝ)) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
          rw [h1]; ring
  change codeRedundancy D p ℓ =
    ((∑ x : X, (p x).toReal * Real.log ((p x).toReal / q x)) -
      Real.log (kraftSum D ℓ)) / Real.log D
  rw [hkl, add_sub_cancel_right, mul_div_cancel_left₀ _ hlogD_pos.ne']

end EntropyLowerBoundAndRedundancy

/-! ### 3. Shannon--Fano Ceiling Upper Bound and Explicit Shannon--Fano--Elias Binary Code -/

section ShannonFanoAndElias

/-- **Shannon--Fano upper bound (full-support sources)**: for `2 ≤ D` and strictly positive
`p : PMF X`, there exists an injective $D$-ary prefix-free code `c : X → List (Fin D)` with
$H_D(p) \le L(p, |c|) < H_D(p) + 1$. -/
theorem shannonFano_expectedLength_lt_entropy_add_one {X : Type*} [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    {p : PMF X} (hp : ∀ x : X, p x ≠ 0) :
    ∃ c : X → List (Fin D), IsPrefixFreeCode c ∧
      pmfEntropyBase D p ≤ expectedCodeLength p (fun x ↦ (c x).length) ∧
      expectedCodeLength p (fun x ↦ (c x).length) < pmfEntropyBase D p + 1 := by
  obtain ⟨c, hpf, _, hlo, hhi⟩ :=
    exists_isPrefixFreeCode_shannon_bounds (A := Fin D) (by simpa using hD) hp
  exact ⟨c, hpf, by simpa using hlo, by simpa using hhi⟩

/-- **Shannon--Fano upper bound (support-restricted general sources)**: for any `2 ≤ D` and
arbitrary `p : PMF X`, restricting `p` to `p.support` admits an injective $D$-ary prefix-free
code `c : p.support → List (Fin D)` with $H_D(p) \le L(p|_{\mathrm{supp}}, |c|) < H_D(p) + 1$. -/
theorem shannonFano_restrictSupport_expectedLength_lt_entropy_add_one {X : Type*} [Fintype X]
    {D : ℕ} (hD : 2 ≤ D) (p : PMF X) [Fintype p.support] :
    ∃ c : p.support → List (Fin D), IsPrefixFreeCode c ∧
      pmfEntropyBase D p ≤ expectedCodeLength p.restrictSupport (fun x ↦ (c x).length) ∧
      expectedCodeLength p.restrictSupport (fun x ↦ (c x).length) < pmfEntropyBase D p + 1 := by
  obtain ⟨c, hpf, _, hlo, hhi⟩ :=
    exists_isPrefixFreeCode_restrictSupport_shannon_bounds (A := Fin D) (by simpa using hD) p
  exact ⟨c, hpf, by simpa using hlo, by simpa using hhi⟩

/-- **$n$-block asymptotic Shannon--Fano coding rate**: for `1 ≤ n`, `2 ≤ D`, and full-support
`p : PMF X`, there exists an injective prefix-free block code `c : (Fin n → X) → List (Fin D)`
with $H_D(p) \le \frac{1}{n} L(p^{\otimes n}, |c|) < H_D(p) + \frac{1}{n}$. -/
theorem shannonFano_blockRate_lt_entropy_add_inv {X : Type*} [Fintype X] {n D : ℕ}
    (hn : 1 ≤ n) (hD : 2 ≤ D) {p : PMF X} (hp : ∀ x : X, p x ≠ 0) :
    ∃ c : (Fin n → X) → List (Fin D), IsPrefixFreeCode c ∧
      pmfEntropyBase D p ≤
        expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (c u).length) / n ∧
      expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (c u).length) / n <
        pmfEntropyBase D p + 1 / (n : ℝ) := by
  obtain ⟨c, hpf, hlo, hhi⟩ :=
    exists_isPrefixFreeCode_blockRate_bounds (A := Fin D) hn (by simpa using hD) hp
  exact ⟨c, hpf, by simpa using hlo, by simpa using hhi⟩

/-- Modified cumulative distribution $\bar{F}(x) = \sum_{y < x} p(y) + \tfrac{1}{2} p(x)$ on a
linearly ordered finite alphabet `X`. -/
def modifiedCumDist {X : Type*} [Fintype X] [LinearOrder X] (p : PMF X) (x : X) : ℝ :=
  (∑ y ∈ Finset.univ.filter (· < x), (p y).toReal) + (p x).toReal / 2

/-- Definitional unfolding of `modifiedCumDist`. -/
lemma modifiedCumDist_def {X : Type*} [Fintype X] [LinearOrder X] (p : PMF X) (x : X) :
    modifiedCumDist p x =
      (∑ y ∈ Finset.univ.filter (· < x), (p y).toReal) + (p x).toReal / 2 := by
  rw [modifiedCumDist]

/-- Pointwise evaluation / rewriting lemma for `modifiedCumDist`. -/
lemma modifiedCumDist_apply {X : Type*} [Fintype X] [LinearOrder X] (p : PMF X) (x : X) :
    modifiedCumDist p x =
      (∑ y ∈ Finset.univ.filter (· < x), (p y).toReal) + (p x).toReal / 2 := by
  rw [modifiedCumDist]

/-- Explicit binary expansion prefix of length `L` taking the first `L` fractional binary bits
$\lfloor 2^k r \rfloor \bmod 2$ for $k = 1, \dots, L$. -/
def binaryPrefixBits (r : ℝ) : ℕ → List Bool
  | 0 => []
  | k + 1 => binaryPrefixBits r k ++ [decide (Int.natAbs ⌊(2 : ℝ) ^ (k + 1) * r⌋ % 2 = 1)]

/-- Length of `binaryPrefixBits r L` equals `L`. -/
@[simp] lemma binaryPrefixBits_length (r : ℝ) (L : ℕ) : (binaryPrefixBits r L).length = L := by
  induction L with
  | zero => rw [binaryPrefixBits]; rfl
  | succ k ih => rw [binaryPrefixBits]; simp [ih]

private def natPrefixBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => natPrefixBits k (n / 2) ++ [decide (n % 2 = 1)]

private lemma natPrefixBits_length (L n : ℕ) : (natPrefixBits L n).length = L := by
  induction L generalizing n with
  | zero => rfl
  | succ k ih => simp [natPrefixBits, ih]

private lemma natPrefixBits_eq_iff :
    ∀ {L n₁ n₂ : ℕ}, n₁ < 2 ^ L → n₂ < 2 ^ L →
      (natPrefixBits L n₁ = natPrefixBits L n₂ ↔ n₁ = n₂)
  | 0, n₁, n₂, hn₁, hn₂ => by
    simp only [pow_zero, Nat.lt_one_iff] at hn₁ hn₂; subst hn₁; subst hn₂; simp [natPrefixBits]
  | k + 1, n₁, n₂, hn₁, hn₂ => by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    have hd₁ : n₁ / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn₁)
    have hd₂ : n₂ / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn₂)
    obtain ⟨hpref, hlast⟩ := List.append_inj h (by simp [natPrefixBits_length])
    have hq : n₁ / 2 = n₂ / 2 := (natPrefixBits_eq_iff hd₁ hd₂).mp hpref
    have hr : decide (n₁ % 2 = 1) = decide (n₂ % 2 = 1) := by simpa using hlast
    have hm1 : n₁ % 2 < 2 := Nat.mod_lt n₁ (by omega)
    have hm2 : n₂ % 2 < 2 := Nat.mod_lt n₂ (by omega)
    have hmod : n₁ % 2 = n₂ % 2 := by
      by_cases h1 : n₁ % 2 = 1 <;> by_cases h2 : n₂ % 2 = 1 <;> simp [h1, h2] at hr <;> omega
    omega

private lemma natPrefixBits_prefix_add (L : ℕ) :
    ∀ (k n : ℕ), natPrefixBits L (n / 2 ^ k) <+: natPrefixBits (L + k) n
  | 0, _ => by simp
  | k + 1, n => by
    have h1 : natPrefixBits L (n / 2 ^ (k + 1)) <+: natPrefixBits (L + k) (n / 2) := by
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using natPrefixBits_prefix_add L k (n / 2)
    exact h1.trans ⟨[decide (n % 2 = 1)], rfl⟩

private lemma natPrefixBits_prefix_iff {L₁ L₂ n₁ n₂ : ℕ} (hn₁ : n₁ < 2 ^ L₁) (hn₂ : n₂ < 2 ^ L₂) :
    natPrefixBits L₁ n₁ <+: natPrefixBits L₂ n₂ ↔ L₁ ≤ L₂ ∧ n₂ / 2 ^ (L₂ - L₁) = n₁ := by
  constructor
  · intro hp
    have hle : L₁ ≤ L₂ := by simpa [natPrefixBits_length] using hp.length_le
    have hp2 : natPrefixBits L₁ (n₂ / 2 ^ (L₂ - L₁)) <+: natPrefixBits L₂ n₂ := by
      simpa [Nat.add_sub_of_le hle] using natPrefixBits_prefix_add L₁ (L₂ - L₁) n₂
    rcases hp with ⟨t₁, ht₁⟩; rcases hp2 with ⟨t₂, ht₂⟩
    have heq := (List.append_inj (ht₂.trans ht₁.symm) (by simp [natPrefixBits_length])).1
    have hlt : n₂ / 2 ^ (L₂ - L₁) < 2 ^ L₁ :=
      Nat.div_lt_of_lt_mul (by simpa [← pow_add, Nat.sub_add_cancel hle] using hn₂)
    exact ⟨hle, (natPrefixBits_eq_iff hlt hn₁).mp heq⟩
  · rintro ⟨hle, rfl⟩
    simpa [Nat.add_sub_of_le hle] using natPrefixBits_prefix_add L₁ (L₂ - L₁) n₂

private lemma natAbs_floor_cast_eq {x : ℝ} (hx : 0 ≤ x) :
    ((Int.natAbs ⌊x⌋ : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
  have h : ((Int.natAbs ⌊x⌋ : ℕ) : ℤ) = ⌊x⌋ := Int.natAbs_of_nonneg (Int.floor_nonneg.mpr hx)
  rw [← Int.cast_natCast, h]

private lemma floor_mul_two_pow_div {r : ℝ} (hr : 0 ≤ r) (k d : ℕ) :
    Int.natAbs ⌊(2 : ℝ) ^ (k + d) * r⌋ / 2 ^ d = Int.natAbs ⌊(2 : ℝ) ^ k * r⌋ := by
  set n := Int.natAbs ⌊(2 : ℝ) ^ k * r⌋
  have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k * r := mul_nonneg (pow_nonneg (by norm_num) k) hr
  have hn_cast : (n : ℝ) = (⌊(2 : ℝ) ^ k * r⌋ : ℝ) := natAbs_floor_cast_eq h2k_nn
  have hlo_k : (n : ℝ) ≤ (2 : ℝ) ^ k * r := hn_cast ▸ Int.floor_le _
  have hhi_k : (2 : ℝ) ^ k * r < (n : ℝ) + 1 := hn_cast ▸ Int.lt_floor_add_one _
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hlo_kd : ((n * 2 ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + d) * r := by
    push_cast; rw [pow_add]; nlinarith
  have hhi_kd : (2 : ℝ) ^ (k + d) * r < (((n + 1) * 2 ^ d : ℕ) : ℝ) := by
    push_cast; rw [pow_add]; nlinarith
  have hfl_ge : ((n * 2 ^ d : ℕ) : ℤ) ≤ ⌊(2 : ℝ) ^ (k + d) * r⌋ := Int.le_floor.mpr hlo_kd
  have hfl_lt : ⌊(2 : ℝ) ^ (k + d) * r⌋ < (((n + 1) * 2 ^ d : ℕ) : ℤ) := Int.floor_lt.mpr hhi_kd
  set m := Int.natAbs ⌊(2 : ℝ) ^ (k + d) * r⌋
  have h2kd_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (k + d) * r := mul_nonneg (pow_nonneg (by norm_num) _) hr
  have hm_eq : (m : ℤ) = ⌊(2 : ℝ) ^ (k + d) * r⌋ :=
    Int.natAbs_of_nonneg (Int.floor_nonneg.mpr h2kd_nn)
  have hm_lo : n * 2 ^ d ≤ m := by exact_mod_cast (hm_eq ▸ hfl_ge)
  have hm_hi : m < (n + 1) * 2 ^ d := by exact_mod_cast (hm_eq ▸ hfl_lt)
  exact Nat.div_eq_of_lt_le hm_lo hm_hi

private lemma binaryPrefixBits_eq_natPrefixBits {r : ℝ} (hr : 0 ≤ r) (L : ℕ) :
    binaryPrefixBits r L = natPrefixBits L (Int.natAbs ⌊(2 : ℝ) ^ L * r⌋) := by
  induction L with
  | zero => rw [binaryPrefixBits]; rfl
  | succ k ih =>
    rw [binaryPrefixBits, ih, natPrefixBits]
    have hdiv : Int.natAbs ⌊(2 : ℝ) ^ (k + 1) * r⌋ / 2 = Int.natAbs ⌊(2 : ℝ) ^ k * r⌋ := by
      simpa using floor_mul_two_pow_div hr k 1
    rw [hdiv]

/-- Explicit Shannon--Fano--Elias binary prefix codeword `sfeCodeword p x : List Bool` of length
$\ell_{\mathrm{SFE}}(x) = \lceil -\log p(x) / \log 2 \rceil + 1$ (for $p(x) > 0$, else `[]`),
formed by the first $\ell_{\mathrm{SFE}}(x)$ binary digits $\lfloor 2^k \bar{F}(x) \rfloor \bmod 2$
of the modified cumulative distribution $\bar{F}(x)$. -/
def sfeCodeword {X : Type*} [Fintype X] [LinearOrder X] (p : PMF X) (x : X) : List Bool := by
  classical
  exact if p x = 0 then []
  else binaryPrefixBits (modifiedCumDist p x) (⌈-Real.log (p x).toReal / Real.log 2⌉₊ + 1)

/-- Definitional unfolding of `sfeCodeword`. -/
lemma sfeCodeword_def {X : Type*} [Fintype X] [LinearOrder X] (p : PMF X) (x : X) :
    sfeCodeword p x = by
      classical
      exact if p x = 0 then []
      else binaryPrefixBits (modifiedCumDist p x)
        (⌈-Real.log (p x).toReal / Real.log 2⌉₊ + 1) := by
  rw [sfeCodeword]

/-- At zero-probability atoms `p x = 0`, `sfeCodeword p x = []`. -/
@[simp] lemma sfeCodeword_of_eq_zero {X : Type*} [Fintype X] [LinearOrder X] {p : PMF X} {x : X}
    (hx : p x = 0) : sfeCodeword p x = [] := by
  simp [sfeCodeword, hx]

/-- At positive-probability atoms `p x ≠ 0`,
`(sfeCodeword p x).length = ⌈-Real.log (p x).toReal / Real.log 2⌉₊ + 1`. -/
@[simp] lemma sfeCodeword_length_of_ne_zero {X : Type*} [Fintype X] [LinearOrder X] {p : PMF X}
    {x : X} (hx : p x ≠ 0) :
    (sfeCodeword p x).length = ⌈-Real.log (p x).toReal / Real.log 2⌉₊ + 1 := by
  simp [sfeCodeword, hx, binaryPrefixBits_length]

private lemma modifiedCumDist_nonneg {X : Type*} [Fintype X] [LinearOrder X] (p : PMF X) (x : X) :
    0 ≤ modifiedCumDist p x := by
  rw [modifiedCumDist_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (div_nonneg ENNReal.toReal_nonneg (by norm_num))

private lemma modifiedCumDist_lt_one {X : Type*} [Fintype X] [LinearOrder X] {p : PMF X}
    (hp : ∀ x : X, p x ≠ 0) (x : X) : modifiedCumDist p x < 1 := by
  rw [modifiedCumDist_def]
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
  have hsub : insert x (Finset.univ.filter (· < x)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : (∑ y ∈ Finset.univ.filter (· < x), (p y).toReal) + (p x).toReal ≤ 1 := by
    have hx_not : x ∉ Finset.univ.filter (· < x) := by simp
    have hins : ∑ y ∈ insert x (Finset.univ.filter (· < x)), (p y).toReal =
        (p x).toReal + ∑ y ∈ Finset.univ.filter (· < x), (p y).toReal :=
      Finset.sum_insert hx_not
    rw [add_comm, ← hins, ← p.sum_toReal_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
  linarith

private lemma modifiedCumDist_gap_of_lt {X : Type*} [Fintype X] [LinearOrder X] (p : PMF X)
    {x y : X} (hxy : x < y) :
    (p x).toReal / 2 + (p y).toReal / 2 ≤ modifiedCumDist p y - modifiedCumDist p x := by
  rw [modifiedCumDist_def, modifiedCumDist_def]
  have hx_mem : x ∈ Finset.univ.filter (· < y) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
  have hsub : insert x (Finset.univ.filter (· < x)) ⊆ Finset.univ.filter (· < y) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx_mem
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz').2.trans hxy⟩
  have hx_not : x ∉ Finset.univ.filter (· < x) := by simp
  have hsum_le : (∑ z ∈ Finset.univ.filter (· < x), (p z).toReal) + (p x).toReal ≤
      ∑ z ∈ Finset.univ.filter (· < y), (p z).toReal := by
    have hins : ∑ z ∈ insert x (Finset.univ.filter (· < x)), (p z).toReal =
        (p x).toReal + ∑ z ∈ Finset.univ.filter (· < x), (p z).toReal :=
      Finset.sum_insert hx_not
    rw [add_comm, ← hins]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
  linarith

private lemma two_pow_neg_sfeLength_le {X : Type*} {p : PMF X} {x : X}
    (hx : p x ≠ 0) :
    (1 / 2 : ℝ) ^ (⌈-Real.log (p x).toReal / Real.log 2⌉₊ + 1) ≤ (p x).toReal / 2 := by
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
  set k := ⌈-Real.log (p x).toReal / Real.log 2⌉₊
  have hk : -Real.logb 2 (p x).toReal ≤ (k : ℝ) := by
    rw [Real.logb, ← neg_div]; exact Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ (-(k : ℝ)) ≤ (p x).toReal := by
    calc (2 : ℝ) ^ (-(k : ℝ))
      _ ≤ (2 : ℝ) ^ Real.logb 2 (p x).toReal :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (p x).toReal := Real.rpow_logb (by norm_num) (by norm_num) hpx_pos
  have hpow : (1 / 2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (-(k : ℝ)) / 2 := by
    rw [pow_succ, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, div_eq_mul_inv]
  linarith

private lemma dyadic_interval_abs_sub_lt {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (hdiv : Int.natAbs ⌊(2 : ℝ) ^ L₂ * r₂⌋ / 2 ^ (L₂ - L₁) = Int.natAbs ⌊(2 : ℝ) ^ L₁ * r₁⌋) :
    |r₁ - r₂| < (1 / 2 : ℝ) ^ L₁ := by
  have hdiv_eq : Int.natAbs ⌊(2 : ℝ) ^ L₂ * r₁⌋ / 2 ^ (L₂ - L₁) =
      Int.natAbs ⌊(2 : ℝ) ^ L₁ * r₁⌋ := by
    simpa [Nat.add_sub_of_le hL] using floor_mul_two_pow_div hr₁ L₁ (L₂ - L₁)
  set B := 2 ^ (L₂ - L₁)
  set m := Int.natAbs ⌊(2 : ℝ) ^ L₁ * r₁⌋
  set q₁ := Int.natAbs ⌊(2 : ℝ) ^ L₂ * r₁⌋
  set q₂ := Int.natAbs ⌊(2 : ℝ) ^ L₂ * r₂⌋
  have hq₁_cast : (q₁ : ℝ) = (⌊(2 : ℝ) ^ L₂ * r₁⌋ : ℝ) :=
    natAbs_floor_cast_eq (mul_nonneg (pow_nonneg (by norm_num) L₂) hr₁)
  have hq₂_cast : (q₂ : ℝ) = (⌊(2 : ℝ) ^ L₂ * r₂⌋ : ℝ) :=
    natAbs_floor_cast_eq (mul_nonneg (pow_nonneg (by norm_num) L₂) hr₂)
  have hr₁_lo : (q₁ : ℝ) ≤ (2 : ℝ) ^ L₂ * r₁ := hq₁_cast ▸ Int.floor_le _
  have hr₁_hi : (2 : ℝ) ^ L₂ * r₁ < (q₁ : ℝ) + 1 := hq₁_cast ▸ Int.lt_floor_add_one _
  have hr₂_lo : (q₂ : ℝ) ≤ (2 : ℝ) ^ L₂ * r₂ := hq₂_cast ▸ Int.floor_le _
  have hr₂_hi : (2 : ℝ) ^ L₂ * r₂ < (q₂ : ℝ) + 1 := hq₂_cast ▸ Int.lt_floor_add_one _
  have hq_nat_diff : q₁ + 1 ≤ q₂ + B ∧ q₂ + 1 ≤ q₁ + B := by
    have hd_pos : 0 < B := pow_pos (by omega) _
    have h1 : m * B ≤ q₁ := by simpa [hdiv_eq] using Nat.div_mul_le_self q₁ B
    have h2 : q₁ < B * (m + 1) := by simpa [hdiv_eq] using Nat.lt_mul_div_succ q₁ hd_pos
    have h3 : m * B ≤ q₂ := by simpa [hdiv] using Nat.div_mul_le_self q₂ B
    have h4 : q₂ < B * (m + 1) := by simpa [hdiv] using Nat.lt_mul_div_succ q₂ hd_pos
    have hmul : B * (m + 1) = m * B + B := by ring
    omega
  have hq_real_1 : (q₁ : ℝ) - (q₂ : ℝ) ≤ (B : ℝ) - 1 := by
    have : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) + (B : ℝ) := by exact_mod_cast hq_nat_diff.1
    linarith
  have hq_real_2 : (q₂ : ℝ) - (q₁ : ℝ) ≤ (B : ℝ) - 1 := by
    have : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) + (B : ℝ) := by exact_mod_cast hq_nat_diff.2
    linarith
  have hB_cast : (B : ℝ) = (2 : ℝ) ^ (L₂ - L₁) := by simp [B]
  have h2L₂_pos : (0 : ℝ) < (2 : ℝ) ^ L₂ := pow_pos (by norm_num) L₂
  have hmul_sub_1 : (2 : ℝ) ^ L₂ * (r₁ - r₂) < (2 : ℝ) ^ (L₂ - L₁) := by linarith
  have hmul_sub_2 : (2 : ℝ) ^ L₂ * (r₂ - r₁) < (2 : ℝ) ^ (L₂ - L₁) := by linarith
  have hpow_rel : (2 : ℝ) ^ (L₂ - L₁) / (2 : ℝ) ^ L₂ = (1 / 2 : ℝ) ^ L₁ := by
    rw [show (2 : ℝ) ^ L₂ = (2 : ℝ) ^ L₁ * (2 : ℝ) ^ (L₂ - L₁) by
      rw [← pow_add, Nat.add_sub_of_le hL]]
    field_simp
    rw [← mul_pow]; norm_num
  rw [← hpow_rel, abs_lt]
  constructor
  · rw [neg_lt, lt_div_iff₀' h2L₂_pos]; linarith
  · rw [lt_div_iff₀' h2L₂_pos]; linarith

private lemma natAbs_floor_two_pow_mul_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    Int.natAbs ⌊(2 : ℝ) ^ L * r⌋ < 2 ^ L := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  have hfl_lt : (⌊(2 : ℝ) ^ L * r⌋ : ℝ) < (2 : ℝ) ^ L := (Int.floor_le _).trans_lt (by nlinarith)
  have hcast : ((Int.natAbs ⌊(2 : ℝ) ^ L * r⌋ : ℕ) : ℝ) = (⌊(2 : ℝ) ^ L * r⌋ : ℝ) :=
    natAbs_floor_cast_eq (mul_nonneg h2pos.le hr0)
  exact_mod_cast (hcast ▸ hfl_lt)

/-- **Explicit Shannon--Fano--Elias prefix-free property**: for any linearly ordered finite
alphabet `X` and full-support `p : PMF X`, `sfeCodeword p : X → List Bool` is an injective
prefix-free binary code. -/
theorem isPrefixFreeCode_sfeCodeword {X : Type*} [Fintype X] [LinearOrder X] {p : PMF X}
    (hp : ∀ x : X, p x ≠ 0) : IsPrefixFreeCode (sfeCodeword p) := by
  refine isPrefixFreeCode_iff_forall_prefix.mpr fun x y hpref ↦ ?_
  have hx0 : p x ≠ 0 := hp x; have hy0 : p y ≠ 0 := hp y
  set Lx := ⌈-Real.log (p x).toReal / Real.log 2⌉₊ + 1
  set Ly := ⌈-Real.log (p y).toReal / Real.log 2⌉₊ + 1
  set rx := modifiedCumDist p x
  set ry := modifiedCumDist p y
  have hrx_nn : 0 ≤ rx := modifiedCumDist_nonneg p x
  have hry_nn : 0 ≤ ry := modifiedCumDist_nonneg p y
  -- Step 1: Identify prefix relation on binaryPrefixBits with dyadic interval containment.
  have hnx_lt : Int.natAbs ⌊(2 : ℝ) ^ Lx * rx⌋ < 2 ^ Lx :=
    natAbs_floor_two_pow_mul_lt hrx_nn (modifiedCumDist_lt_one hp x) Lx
  have hny_lt : Int.natAbs ⌊(2 : ℝ) ^ Ly * ry⌋ < 2 ^ Ly :=
    natAbs_floor_two_pow_mul_lt hry_nn (modifiedCumDist_lt_one hp y) Ly
  have hpref' : natPrefixBits Lx (Int.natAbs ⌊(2 : ℝ) ^ Lx * rx⌋) <+:
      natPrefixBits Ly (Int.natAbs ⌊(2 : ℝ) ^ Ly * ry⌋) := by
    rw [sfeCodeword_def, sfeCodeword_def] at hpref
    simp only [hx0, hy0, ↓reduceIte] at hpref
    rwa [binaryPrefixBits_eq_natPrefixBits hrx_nn,
      binaryPrefixBits_eq_natPrefixBits hry_nn] at hpref
  obtain ⟨hLxy, hdiv⟩ := (natPrefixBits_prefix_iff hnx_lt hny_lt).mp hpref'
  have habs_lt : |rx - ry| < (1 / 2 : ℝ) ^ Lx :=
    dyadic_interval_abs_sub_lt hrx_nn hry_nn hLxy hdiv
  -- Step 2: Contrast dyadic closeness (< p x / 2) with cumulative separation (>= p x / 2).
  have hpow_le : (1 / 2 : ℝ) ^ Lx ≤ (p x).toReal / 2 := two_pow_neg_sfeLength_le hx0
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx0 (p.apply_ne_top x)
  have hpy_pos : 0 < (p y).toReal := ENNReal.toReal_pos hy0 (p.apply_ne_top y)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hgap := modifiedCumDist_gap_of_lt p hxy
    have habs_eq : |rx - ry| = ry - rx := abs_sub_comm rx ry ▸ abs_of_nonneg (by linarith)
    exfalso; linarith
  · rfl
  · have hgap := modifiedCumDist_gap_of_lt p hyx
    have habs_eq : |rx - ry| = rx - ry := abs_of_nonneg (by linarith)
    exfalso; linarith

/-- **Shannon--Fano--Elias expected codeword length sandwich**: for any linearly ordered
finite alphabet `X` and full-support `p : PMF X`, the explicit binary prefix code `sfeCodeword p`
satisfies $H_2(p) \le L(p, |\mathrm{sfeCodeword}(p)|) < H_2(p) + 2$. -/
theorem shannonFanoElias_expectedLength_lt_entropy_add_two {X : Type*} [Fintype X] [LinearOrder X]
    {p : PMF X} (hp : ∀ x : X, p x ≠ 0) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun x ↦ (sfeCodeword p x).length) ∧
      expectedCodeLength p (fun x ↦ (sfeCodeword p x).length) < pmfEntropyBase 2 p + 2 := by
  have hpf := isPrefixFreeCode_sfeCodeword hp
  have hlo : pmfEntropyBase 2 p ≤ expectedCodeLength p (fun x ↦ (sfeCodeword p x).length) := by
    simpa [Fintype.card_bool] using hpf.pmfEntropyBase_le_expectedCodeLength (by simp) p
  obtain ⟨x₀, _⟩ := p.support_nonempty
  have hsum_lt : ∑ x : X, (p x).toReal * ((sfeCodeword p x).length : ℝ) <
      ∑ x : X, (p x).toReal * (-Real.log (p x).toReal / Real.log 2 + 2) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨x₀, Finset.mem_univ x₀⟩ fun x _ ↦ ?_
    have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
    have hpx_le1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
    have hnn : 0 ≤ -Real.log (p x).toReal / Real.log 2 :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpx_pos.le hpx_le1))
        (Real.log_pos (by norm_num)).le
    have hlen_lt : ((sfeCodeword p x).length : ℝ) < -Real.log (p x).toReal / Real.log 2 + 2 := by
      rw [sfeCodeword_length_of_ne_zero (hp x), Nat.cast_add, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hnn]
    exact mul_lt_mul_of_pos_left hlen_lt hpx_pos
  have hrhs : ∑ x : X, (p x).toReal * (-Real.log (p x).toReal / Real.log 2 + 2) =
      pmfEntropyBase 2 p + 2 := by
    have hterm : ∀ x : X, (p x).toReal * (-Real.log (p x).toReal / Real.log 2 + 2) =
        Real.negMulLog (p x).toReal / Real.log 2 + 2 * (p x).toReal := fun x ↦ by
      rw [Real.negMulLog_def]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      p.sum_toReal_eq_one, pmfEntropyBase_def, mul_one]
    norm_num
  exact ⟨hlo, (expectedCodeLength_def p _ ▸ hsum_lt).trans_eq hrhs⟩

end ShannonFanoAndElias

/-! ### 4. Optimality of Huffman Coding and Structural Properties of Optimal Trees -/

section HuffmanOptimalityAndStructure

/-- **Huffman optimality over all binary prefix-free codes**: for any finite `PMF X` and any
injective binary prefix-free code `c' : X → List Bool`,
$L(p, |\mathrm{huffmanCode}(p)|) \le L(p, |c'|)$. -/
theorem huffmanSiblingMerge_optimalPrefixCode {X : Type*} [Fintype X] (p : PMF X)
    (c' : X → List Bool) (hc' : IsPrefixFreeCode c') :
    expectedCodeLength p (fun x ↦ (huffmanCode p x).length) ≤
      expectedCodeLength p (fun x ↦ (c' x).length) :=
  _root_.InformationTheory.SourceCoding.huffmanSiblingMerge_optimalPrefixCode p c' hc'

/-- **Huffman optimality over all binary uniquely decodable codes**: for any finite `PMF X` and
any injective binary uniquely decodable code `c' : X → List Bool`,
$L(p, |\mathrm{huffmanCode}(p)|) \le L(p, |c'|)$. -/
theorem huffmanSiblingMerge_optimalUniquelyDecodableCode {X : Type*} [Fintype X] (p : PMF X)
    (c' : X → List Bool) (hc' : IsUniquelyDecodableCode c') :
    expectedCodeLength p (fun x ↦ (huffmanCode p x).length) ≤
      expectedCodeLength p (fun x ↦ (c' x).length) := by
  have hKraft : ∑ x : X, (1 / (2 : ℝ)) ^ (c' x).length ≤ 1 := by
    simpa [Fintype.card_bool] using hc'.sum_one_div_card_pow_length_le_one
  obtain ⟨c_pf, hpf, hlen⟩ := kraftExist_prefixFree_of_sum_le_one (A := Bool)
    (fun x ↦ (c' x).length) (by simpa [Fintype.card_bool] using hKraft)
  have hopt := huffmanSiblingMerge_optimalPrefixCode p c_pf hpf
  simpa [funext hlen] using hopt

/-- **Order-reversal / probability--depth monotonicity**: in any optimal full binary tree
`t : HuffmanTree X` minimizing `weightedPathLength` over all valid trees on `Finset.univ`,
strictly higher symbol probability implies smaller or equal codeword length:
`(p y).toReal < (p x).toReal → t.depth x ≤ t.depth y`. -/
theorem huffmanTree_depth_anti_of_lt {X : Type*} [Fintype X] [DecidableEq X] (p : PMF X)
    {t : HuffmanTree X} (ht : t.UniqueLeavesOn Finset.univ)
    (hopt : ∀ u : HuffmanTree X, u.UniqueLeavesOn Finset.univ →
      t.weightedPathLength (fun z ↦ (p z).toReal) ≤
        u.weightedPathLength (fun z ↦ (p z).toReal))
    {x y : X} (hxy : (p y).toReal < (p x).toReal) :
    t.depth x ≤ t.depth y := by
  by_contra hlt
  push Not at hlt
  have hswap_val := HuffmanTree.uniqueLeavesOn_swapLeaves ht (Finset.mem_univ x) (Finset.mem_univ y)
  have hle_opt := hopt (t.swapLeaves x y) hswap_val
  have hdiff := HuffmanTree.weightedPathLength_swapLeaves_sub
    (fun z ↦ (p z).toReal) ht (Finset.mem_univ x) (Finset.mem_univ y)
  have hsub_pos : (0 : ℝ) < (p x).toReal - (p y).toReal := sub_pos.mpr hxy
  have hdepth_neg : (t.depth y : ℝ) - (t.depth x : ℝ) < 0 := by
    have : (t.depth y : ℝ) < (t.depth x : ℝ) := by exact_mod_cast hlt
    linarith
  have hprod_neg : ((p x).toReal - (p y).toReal) * ((t.depth y : ℝ) - (t.depth x : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg hsub_pos hdepth_neg
  linarith

private lemma isPrefixFreeCode_map_fin2_bool {X : Type*} {c : X → List (Fin 2)}
    (hc : IsPrefixFreeCode c) :
    IsPrefixFreeCode (fun x ↦ (c x).map (fun i : Fin 2 ↦ decide (i.1 = 1))) :=
  isPrefixFreeCode_iff_forall_prefix.mpr fun x₁ x₂ ⟨t, ht⟩ ↦ by
    have hinj : Function.Injective (fun i : Fin 2 ↦ decide (i.1 = 1)) := by decide
    have hcomp : ∀ l : List Bool,
        (l.map (fun b : Bool ↦ if b then (1 : Fin 2) else 0)).map
          (fun i : Fin 2 ↦ decide (i.1 = 1)) = l := fun l ↦ by
      induction l with
      | nil => rfl
      | cons b bs ih => cases b <;> simp [ih]
    have ht' := (hcomp t).symm
    rw [ht', ← List.map_append] at ht
    exact isPrefixFreeCode_iff_forall_prefix.mp hc x₁ x₂
      ⟨_, List.map_injective_iff.mpr hinj ht⟩

private lemma huffmanCode_expectedLength_le_of_fin2 {X : Type*} [Fintype X] (p : PMF X)
    {c_sh : X → List (Fin 2)} (hpf_sh : IsPrefixFreeCode c_sh) :
    expectedCodeLength p (fun x ↦ (huffmanCode p x).length) ≤
      expectedCodeLength p (fun x ↦ (c_sh x).length) := by
  let c_bool : X → List Bool := fun x ↦ (c_sh x).map (fun i : Fin 2 ↦ decide (i.1 = 1))
  have hpf_bool : IsPrefixFreeCode c_bool := isPrefixFreeCode_map_fin2_bool hpf_sh
  have hlen_bool : ∀ x, (c_bool x).length = (c_sh x).length := fun x ↦ List.length_map _
  have hopt := huffmanSiblingMerge_optimalPrefixCode p c_bool hpf_bool
  simpa only [hlen_bool] using hopt

/-- **Huffman expected-length sandwich (general sources)**: for every finite `PMF X`,
$H_2(p) \le L(p, |\mathrm{huffmanCode}(p)|) \le H_2(p) + 1$. -/
theorem huffmanCode_expectedLength_le_entropy_add_one {X : Type*} [Fintype X] (p : PMF X) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun x ↦ (huffmanCode p x).length) ∧
      expectedCodeLength p (fun x ↦ (huffmanCode p x).length) ≤ pmfEntropyBase 2 p + 1 := by
  have hpf := isPrefixFreeCode_huffmanCode p
  have hlo : pmfEntropyBase 2 p ≤ expectedCodeLength p (fun x ↦ (huffmanCode p x).length) := by
    simpa [Fintype.card_bool] using hpf.pmfEntropyBase_le_expectedCodeLength (by simp) p
  obtain ⟨c_sh, hpf_sh, _, hhi_sh⟩ := exists_isPrefixFreeCode_shannon_le_base (by omega : 2 ≤ 2) p
  exact ⟨hlo, (huffmanCode_expectedLength_le_of_fin2 p hpf_sh).trans hhi_sh⟩

/-- **Huffman expected-length strict sandwich (full-support sources)**: for any full-support
`p : PMF X`, $H_2(p) \le L(p, |\mathrm{huffmanCode}(p)|) < H_2(p) + 1$. -/
theorem huffmanCode_expectedLength_lt_entropy_add_one {X : Type*} [Fintype X] {p : PMF X}
    (hp : ∀ x : X, p x ≠ 0) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun x ↦ (huffmanCode p x).length) ∧
      expectedCodeLength p (fun x ↦ (huffmanCode p x).length) < pmfEntropyBase 2 p + 1 := by
  have hlo := (huffmanCode_expectedLength_le_entropy_add_one p).1
  obtain ⟨c_sh, hpf_sh, _, hhi_sh⟩ :=
    shannonFano_expectedLength_lt_entropy_add_one (by omega : 2 ≤ 2) hp
  exact ⟨hlo, (huffmanCode_expectedLength_le_of_fin2 p hpf_sh).trans_lt hhi_sh⟩

/-- **Dyadic exactness of Huffman coding**: if `p : PMF X` is dyadic
(`∃ ℓ : X → ℕ, ∀ x, (p x).toReal = (1 / 2 : ℝ) ^ ℓ x`), then
$L(p, |\mathrm{huffmanCode}(p)|) = H_2(p)$. -/
theorem huffmanCode_expectedLength_eq_of_dyadic {X : Type*} [Fintype X] {p : PMF X}
    (hdy : ∃ ℓ : X → ℕ, ∀ x : X, (p x).toReal = (1 / 2 : ℝ) ^ ℓ x) :
    expectedCodeLength p (fun x ↦ (huffmanCode p x).length) = pmfEntropyBase 2 p := by
  obtain ⟨ℓ, hℓ⟩ := hdy
  have hKraft : ∑ x : X, (1 / (Fintype.card Bool : ℝ)) ^ ℓ x ≤ 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat]
    simp_rw [← hℓ, p.sum_toReal_eq_one, le_rfl]
  obtain ⟨c_dy, hpf_dy, hlen_dy⟩ := kraftExist_prefixFree_of_sum_le_one (A := Bool) ℓ hKraft
  have hlo := (huffmanCode_expectedLength_le_entropy_add_one p).1
  have hopt := huffmanSiblingMerge_optimalPrefixCode p c_dy hpf_dy
  have hent_dy : expectedCodeLength p (fun x ↦ (c_dy x).length) = pmfEntropyBase 2 p := by
    rw [funext hlen_dy]
    exact (expectedCodeLength_eq_pmfEntropyBase_iff (by norm_num) p
      (by simpa [Fintype.card_bool] using hKraft)).mpr hℓ
  exact le_antisymm (hopt.trans_eq hent_dy) hlo

/-- **Huffman tree depth upper bound**: for any valid full binary tree `t` with
`UniqueLeavesOn S`, `t.maxDepth ≤ S.card - 1`. -/
theorem huffmanTree_maxDepth_le_card_sub_one {α : Type*} {t : HuffmanTree α}
    {S : Finset α} (ht : t.UniqueLeavesOn S) : t.maxDepth ≤ S.card - 1 := by
  classical
  have hS : S = t.leaves.toFinset := by ext a; simp [ht.2 a]
  rw [hS, List.toFinset_card_of_nodup ht.1]
  have haux : ∀ u : HuffmanTree α, u.leaves.Nodup → u.maxDepth + 1 ≤ u.leaves.length := by
    intro u
    induction u with
    | leaf a => intro _; simp
    | node l r ihl ihr =>
      intro hnd
      rw [HuffmanTree.leaves_node, List.nodup_append] at hnd
      have hl := ihl hnd.1
      have hr := ihr hnd.2.1
      rw [HuffmanTree.maxDepth_node, HuffmanTree.leaves_node, List.length_append]
      omega
  have h := haux t ht.1
  omega

private lemma exists_huffmanTree_dominating_huffmanCode {X : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) :
    ∃ u : HuffmanTree X, u.UniqueLeavesOn Finset.univ ∧ IsPrefixFreeCode u.codeword ∧
      (∀ z : X, (u.codeword z).length ≤ (huffmanCode p z).length) ∧
      expectedCodeLength p (fun z ↦ (u.codeword z).length) =
        expectedCodeLength p (fun z ↦ (huffmanCode p z).length) := by
  have hpf := isPrefixFreeCode_huffmanCode p
  obtain ⟨x₀, _⟩ := p.support_nonempty
  obtain ⟨u, hu_val, hu_le⟩ := HuffmanTree.exists_huffmanTree_depth_le_of_isPrefixFree
    (∑ z : X, (huffmanCode p z).length) Finset.univ (huffmanCode p) le_rfl
    ⟨x₀, Finset.mem_univ x₀⟩ (fun a _ b _ h ↦ isPrefixFreeCode_iff_forall_prefix.mp hpf a b h)
  have hpf_u : IsPrefixFreeCode u.codeword := HuffmanTree.isPrefixFreeCode_codeword hu_val
  have hlen_le : ∀ z : X, (u.codeword z).length ≤ (huffmanCode p z).length := fun z ↦ by
    rw [← HuffmanTree.depth_def]; exact hu_le z (Finset.mem_univ z)
  have hopt_le : expectedCodeLength p (fun z ↦ (huffmanCode p z).length) ≤
      expectedCodeLength p (fun z ↦ (u.codeword z).length) :=
    huffmanSiblingMerge_optimalPrefixCode p u.codeword hpf_u
  have hu_exp_le : expectedCodeLength p (fun z ↦ (u.codeword z).length) ≤
      expectedCodeLength p (fun z ↦ (huffmanCode p z).length) := by
    rw [expectedCodeLength_def, expectedCodeLength_def]
    exact Finset.sum_le_sum fun z _ ↦
      mul_le_mul_of_nonneg_left (by exact_mod_cast hlen_le z) ENNReal.toReal_nonneg
  exact ⟨u, hu_val, hpf_u, hlen_le, le_antisymm hu_exp_le hopt_le⟩

/-- Every positive-probability symbol `x` (`p x ≠ 0`) has Huffman codeword length at most
`Fintype.card X - 1`. -/
theorem huffmanCode_length_le_card_sub_one_of_ne_zero {X : Type*} [Fintype X] (p : PMF X)
    {x : X} (hx : p x ≠ 0) :
    (huffmanCode p x).length ≤ Fintype.card X - 1 := by
  classical
  obtain ⟨u, hu_val, _, hlen_le, hsum_eq⟩ := exists_huffmanTree_dominating_huffmanCode p
  have hterm_le : ∀ z : X, (p z).toReal * ((u.codeword z).length : ℝ) ≤
      (p z).toReal * ((huffmanCode p z).length : ℝ) := fun z ↦
    mul_le_mul_of_nonneg_left (by exact_mod_cast hlen_le z) ENNReal.toReal_nonneg
  have hx_eq : (p x).toReal * ((u.codeword x).length : ℝ) =
      (p x).toReal * ((huffmanCode p x).length : ℝ) := by
    by_contra hne
    have hlt : (p x).toReal * ((u.codeword x).length : ℝ) <
        (p x).toReal * ((huffmanCode p x).length : ℝ) :=
      lt_of_le_of_ne (hterm_le x) hne
    have hsum_lt : ∑ z : X, (p z).toReal * ((u.codeword z).length : ℝ) <
        ∑ z : X, (p z).toReal * ((huffmanCode p z).length : ℝ) :=
      Finset.sum_lt_sum (fun z _ ↦ hterm_le z) ⟨x, Finset.mem_univ x, hlt⟩
    rw [← expectedCodeLength_def, ← expectedCodeLength_def] at hsum_lt
    linarith
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
  have hlen_eq : (huffmanCode p x).length = u.depth x := by
    have hreal : ((u.codeword x).length : ℝ) = ((huffmanCode p x).length : ℝ) :=
      mul_left_cancel₀ hpx_pos.ne' hx_eq
    have hnat : (u.codeword x).length = (huffmanCode p x).length := by exact_mod_cast hreal
    rw [HuffmanTree.depth_def, hnat]
  rw [hlen_eq]
  exact (u.depth_le_maxDepth x).trans (by simpa using huffmanTree_maxDepth_le_card_sub_one hu_val)

/-- For every finite `PMF X` (including distributions with zero-mass atoms), there exists an
optimal binary prefix-free code attaining the Huffman expected length whose every codeword has
length at most `Fintype.card X - 1`. -/
theorem exists_optimalPrefixCode_length_le_card_sub_one {X : Type*} [Fintype X] (p : PMF X) :
    ∃ c : X → List Bool, IsPrefixFreeCode c ∧
      expectedCodeLength p (fun x ↦ (c x).length) =
        expectedCodeLength p (fun x ↦ (huffmanCode p x).length) ∧
      ∀ x : X, (c x).length ≤ Fintype.card X - 1 := by
  classical
  obtain ⟨u, hu_val, hpf_u, _, hsum_eq⟩ := exists_huffmanTree_dominating_huffmanCode p
  refine ⟨u.codeword, hpf_u, hsum_eq, fun x ↦ ?_⟩
  rw [← HuffmanTree.depth_def]
  exact (u.depth_le_maxDepth x).trans (by simpa using huffmanTree_maxDepth_le_card_sub_one hu_val)

end HuffmanOptimalityAndStructure

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

-- Concrete non-vacuity and sharpness witnesses covering Kraft tightness and impossibility,
-- Shannon--Fano--Elias prefix-freeness and `< H_2(p) + 2`, and zero-redundancy dyadic Huffman
-- optimality on `Fin 3` with distribution `(1/2, 1/4, 1/4)`.
example :
    (kraftSum 2 (![1, 2, 2] : Fin 3 → ℕ) = 1 ∧
      ¬ ∃ c : Fin 3 → List Bool, IsUniquelyDecodableCode c ∧
        ∀ i : Fin 3, (c i).length = (![1, 1, 1] : Fin 3 → ℕ) i) ∧
    (∃ p : PMF (Fin 3),
      (∀ i : Fin 3, p i ≠ 0) ∧
      modifiedCumDist p 0 = 1 / 4 ∧
      modifiedCumDist p 1 = 5 / 8 ∧
      modifiedCumDist p 2 = 7 / 8 ∧
      IsPrefixFreeCode (sfeCodeword p) ∧
      expectedCodeLength p (fun i ↦ (sfeCodeword p i).length) < pmfEntropyBase 2 p + 2 ∧
      codeRedundancy 2 p (fun i ↦ (huffmanCode p i).length) = 0) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [kraftSum_def, Fin.sum_univ_three]; norm_num
  · rintro ⟨c, hc, hlen⟩
    have hle := kraftMcMillan_uniquelyDecodable_sum_le_one hc
    simp only [Fintype.card_bool, Nat.cast_ofNat, Fin.sum_univ_three, hlen] at hle
    norm_num at hle
  · let w : Fin 3 → ℝ≥0∞ := ![2⁻¹, 4⁻¹, 4⁻¹]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp [Fin.sum_univ_three, w]) ENNReal.one_ne_top,
        Fin.sum_univ_three]
      repeat rw [ENNReal.toReal_add (by simp [w]) (by simp [w])]
      simp [w]; norm_num
    let p : PMF (Fin 3) := PMF.ofFintype w hw_sum
    have hp_ne : ∀ i : Fin 3, p i ≠ 0 := fun i ↦ by fin_cases i <;> simp [p, w]
    have hp0 : (p 0).toReal = 1 / 2 := by simp [p, w]
    have hp1 : (p 1).toReal = 1 / 4 := by change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
    have hp2 : (p 2).toReal = 1 / 4 := by change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
    have hF0 : modifiedCumDist p 0 = 1 / 4 := by
      rw [modifiedCumDist_def]
      have hfilt : (Finset.univ.filter fun y : Fin 3 ↦ y < 0) = ∅ := by decide
      rw [hfilt, Finset.sum_empty, hp0]; norm_num
    have hF1 : modifiedCumDist p 1 = 5 / 8 := by
      rw [modifiedCumDist_def]
      have hfilt : (Finset.univ.filter fun y : Fin 3 ↦ y < 1) = {0} := by decide
      rw [hfilt, Finset.sum_singleton, hp0, hp1]; norm_num
    have hF2 : modifiedCumDist p 2 = 7 / 8 := by
      rw [modifiedCumDist_def]
      have hfilt : (Finset.univ.filter fun y : Fin 3 ↦ y < 2) = {0, 1} := by decide
      rw [hfilt, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hp0, hp1, hp2]; norm_num
    have hdy : ∃ ℓ : Fin 3 → ℕ, ∀ i : Fin 3, (p i).toReal = (1 / 2 : ℝ) ^ ℓ i := by
      refine ⟨![1, 2, 2], fun i ↦ ?_⟩
      fin_cases i
      · simp [hp0]
      · simp [hp1]; norm_num
      · simp [hp2]; norm_num
    have hhuf := huffmanCode_expectedLength_eq_of_dyadic hdy
    have hred : codeRedundancy 2 p (fun i ↦ (huffmanCode p i).length) = 0 := by
      rw [codeRedundancy_def, hhuf, sub_self]
    exact ⟨p, hp_ne, hF0, hF1, hF2, isPrefixFreeCode_sfeCodeword hp_ne,
      (shannonFanoElias_expectedLength_lt_entropy_add_two hp_ne).2, hred⟩

end Witnesses

end PaperLib.InformationTheory.SourceCoding

end
