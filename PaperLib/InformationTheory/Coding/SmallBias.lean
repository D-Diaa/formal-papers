/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.Probability.Distributions.Uniform.Finite

import PaperLib.Analysis.EquiangularTightFrame.Welch

/-!
# Small-Bias Probability Spaces, Binary Linear Codes, and Welch Bounds

This module develops $\varepsilon$-biased sample spaces over $\mathbb{F}_2^n$ (represented in
$\{\pm 1\}$ sign coordinates), their equivalence with binary linear codes whose nonzero words have
Hamming weight in $[\frac{1-\varepsilon}{2}|Q|, \frac{1+\varepsilon}{2}|Q|]$, and the
Welch-bound sample-size and entropy lower bounds. All results in this module are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Binary sign/bit bridge (`InformationTheory`)**: `InformationTheory.signOfZModTwo` and
   `InformationTheory.zmodTwoOfSign`, homomorphism identities turning $\mathbb{F}_2$ addition into
   $\{\pm 1\}$ multiplication, and the Hamming-weight sum formula
   `InformationTheory.sum_signOfZModTwo_eq`.
2. **$\varepsilon$-biased random families (`ProbabilityTheory`)**: `ProbabilityTheory.IsEpsBiased`,
   projection and monotonicity API, and the finite-sum characterization on uniform probability
   spaces `ProbabilityTheory.isEpsBiased_uniformOn_univ_iff`.
3. **Binary linear code correspondence (`InformationTheory`)**: equivalence between
   $\varepsilon$-biased sets of size $|Q|$ over $\mathbb{F}_2^n$ and full-row-rank $n \times |Q|$
   binary generator matrices whose nonzero codewords all have Hamming weight in
   $[\frac{1-\varepsilon}{2}|Q|, \frac{1+\varepsilon}{2}|Q|]$, with full-rank sharpness at
   $\varepsilon = 1$.
4. **Welch lower bounds (`ProbabilityTheory`)**: applying `Matrix.welch_bound_half_dim_real` and
   `Matrix.welch_bound_real` to the $Q \times \mathbb{F}_2^n$ character matrix yields
   $1 / (2|Q|) \le \varepsilon^2$ when $2|Q| \le 2^n$, $2^n \le |Q|$ when $\varepsilon = 0$, and
   the base-$2$ entropy lower bound $\min(\log_2(1/\varepsilon), n - 1) \le \log_2 |Q|$ (together
   with its natural-logarithm left-hand-side corollary and $\varepsilon = 0$ specialization).
5. **Concrete witnesses**: the $[3, 2, 2]_2$ even-parity code as a $(1/3)$-biased space of size
   $3$, the constant-diagonal pair witnessing failure of full row rank at $\varepsilon = 1$, and
   the full $4$-dimensional binary hypercube witnessing failure of replacing $\log_2 |Q|$ with
   $\ln |Q|$ on the right-hand side.

## Main definitions

- `InformationTheory.signOfZModTwo`, `InformationTheory.zmodTwoOfSign`: binary sign/bit bridge
  between `ZMod 2` and `{1, -1} ⊂ ℝ`.
- `ProbabilityTheory.IsEpsBiased`: $\varepsilon$-biased $\{\pm 1\}$-valued random-variable family
  on a measurable space `(Ω, μ)`.
- `InformationTheory.evenParityThreeMatrix`: generator matrix of the `[3, 2, 2]₂` even-parity code.

## Main results

- `InformationTheory.sum_signOfZModTwo_eq`: Hamming-weight sum formula for `signOfZModTwo`.
- `ProbabilityTheory.isEpsBiased_uniformOn_univ_iff`: finite-sum characterization of
  `IsEpsBiased` on uniform finite discrete spaces.
- `InformationTheory.isEpsBiased_of_generatorMatrix_hammingNorm_between`,
  `InformationTheory.hammingNorm_generatedBy_of_isEpsBiased`,
  `InformationTheory.finrank_generatedBy_and_hammingNorm_of_isEpsBiased`: binary linear code
  characterization of $\varepsilon$-biased families.
- `ProbabilityTheory.welch_sq_bias_ge_of_card_le`,
  `ProbabilityTheory.pow_le_card_of_zero_biased`,
  `ProbabilityTheory.min_logb_inv_le_logb_card_of_isEpsBiased`,
  `ProbabilityTheory.min_log_inv_le_logb_card_of_isEpsBiased`,
  `ProbabilityTheory.le_logb_card_of_zero_biased`: Welch coherence and entropy lower bounds.

## References

* J. Naor and M. Naor, *Small-bias probability spaces: efficient constructions and applications*,
  Proceedings of the Twenty-Second Annual ACM Symposium on Theory of Computing (STOC '90), ACM
  Press (1990), 213–223, doi:10.1145/100216.100244.
* L. R. Welch, *Lower bounds on the maximum cross correlation of signals (Corresp.)*, IEEE
  Transactions on Information Theory (1974), doi:10.1109/tit.1974.1055219.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, Vol. 16, North-Holland, Amsterdam (1977), ISBN 0-444-85193-3,
  Zbl 0369.94008.

## Tags

small-bias probability space, binary linear code, Hamming weight, Welch bound
-/

public section

namespace InformationTheory

/-! ### Sign/bit correspondence over $\mathbb{F}_2$ -/

section SignZModTwo

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Map a binary element `b : ZMod 2` to its multiplicative sign `1` (`b = 0`) or `-1`
(`b = 1`) in `ℝ`. -/
@[expose] def signOfZModTwo (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

/-- Definitional unfolding of `InformationTheory.signOfZModTwo`. -/
theorem signOfZModTwo_def (b : ZMod 2) :
    signOfZModTwo b = if b = 0 then 1 else -1 := rfl

/-- Map a real sign `x : ℝ` to `0 : ZMod 2` when `x = 1` and `1 : ZMod 2` otherwise. -/
@[expose] noncomputable def zmodTwoOfSign (x : ℝ) : ZMod 2 :=
  if x = 1 then 0 else 1

/-- Definitional unfolding of `InformationTheory.zmodTwoOfSign`. -/
theorem zmodTwoOfSign_def (x : ℝ) :
    zmodTwoOfSign x = if x = 1 then 0 else 1 := rfl

@[simp, grind =]
theorem signOfZModTwo_zero : signOfZModTwo 0 = 1 := by
  simp [signOfZModTwo_def]

@[simp, grind =]
theorem signOfZModTwo_one : signOfZModTwo 1 = -1 := by
  simp [signOfZModTwo_def]

@[simp, grind =]
theorem zmodTwoOfSign_one : zmodTwoOfSign 1 = 0 := by
  simp [zmodTwoOfSign_def]

@[simp, grind =]
theorem zmodTwoOfSign_neg_one : zmodTwoOfSign (-1) = 1 := by
  norm_num [zmodTwoOfSign_def]

@[simp, grind =]
theorem signOfZModTwo_sq (b : ZMod 2) : signOfZModTwo b ^ 2 = 1 := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- Every output of `InformationTheory.signOfZModTwo` lies in `{1, -1}`. -/
theorem signOfZModTwo_eq_one_or_neg_one (b : ZMod 2) :
    signOfZModTwo b = 1 ∨ signOfZModTwo b = -1 := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · exact Or.inl signOfZModTwo_zero
  · exact Or.inr signOfZModTwo_one

@[simp, grind =]
theorem signOfZModTwo_add (a b : ZMod 2) :
    signOfZModTwo (a + b) = signOfZModTwo a * signOfZModTwo b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp

@[simp, grind =]
theorem signOfZModTwo_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signOfZModTwo (∑ i ∈ s, f i) = ∏ i ∈ s, signOfZModTwo (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, signOfZModTwo_add, ih]

@[simp, grind =]
theorem signOfZModTwo_zmodTwoOfSign {x : ℝ} (hx : x = 1 ∨ x = -1) :
    signOfZModTwo (zmodTwoOfSign x) = x := by
  rcases hx with rfl | rfl <;> simp

@[simp, grind =]
theorem zmodTwoOfSign_signOfZModTwo (b : ZMod 2) :
    zmodTwoOfSign (signOfZModTwo b) = b := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp

/-- Summing `InformationTheory.signOfZModTwo` across the coordinates of a binary word
`c : Q → ZMod 2` equals `card Q - 2 * hammingNorm c`. -/
theorem sum_signOfZModTwo_eq {Q : Type*} [Fintype Q] (c : Q → ZMod 2) :
    ∑ j : Q, signOfZModTwo (c j) = (Fintype.card Q : ℝ) - 2 * (hammingNorm c : ℝ) := by
  have hterm (j : Q) :
      signOfZModTwo (c j) = 1 - 2 * (if c j ≠ 0 then (1 : ℝ) else 0) := by
    rcases zmod_two_eq_zero_or_one (c j) with h | h <;> norm_num [h]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, hammingNorm, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

end SignZModTwo

end InformationTheory

namespace ProbabilityTheory

/-! ### $\varepsilon$-biased families of $\{\pm 1\}$-valued random variables -/

section EpsBiased

open MeasureTheory

/-- A family `X : ι → Ω → ℝ` on a measurable space `(Ω, μ)` is `ε`-biased if `0 ≤ ε`, each
`X i` is measurable, every `X i ω` lies in `{1, -1}`, and every nonempty finite product
`∏ i ∈ I, X i` has expectation of absolute value at most `ε`. -/
@[expose] def IsEpsBiased {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ι → Ω → ℝ)
    (ε : ℝ) : Prop :=
  0 ≤ ε ∧ (∀ i : ι, Measurable (X i)) ∧ (∀ i : ι, ∀ ω : Ω, X i ω = 1 ∨ X i ω = -1) ∧
    ∀ I : Finset ι, I.Nonempty → |∫ ω, (∏ i ∈ I, X i ω) ∂μ| ≤ ε

/-- Definitional unfolding of `ProbabilityTheory.IsEpsBiased`. -/
theorem isEpsBiased_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ι → Ω → ℝ)
    (ε : ℝ) :
    IsEpsBiased μ X ε =
      (0 ≤ ε ∧ (∀ i : ι, Measurable (X i)) ∧ (∀ i : ι, ∀ ω : Ω, X i ω = 1 ∨ X i ω = -1) ∧
        ∀ I : Finset ι, I.Nonempty → |∫ ω, (∏ i ∈ I, X i ω) ∂μ| ≤ ε) := rfl

@[simp, grind =]
theorem isEpsBiased_iff {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    {ε : ℝ} :
    IsEpsBiased μ X ε ↔
      0 ≤ ε ∧ (∀ i : ι, Measurable (X i)) ∧ (∀ i : ι, ∀ ω : Ω, X i ω = 1 ∨ X i ω = -1) ∧
        ∀ I : Finset ι, I.Nonempty → |∫ ω, (∏ i ∈ I, X i ω) ∂μ| ≤ ε := Iff.rfl

/-- Nonnegativity of the bias parameter `ε` in `ProbabilityTheory.IsEpsBiased`. -/
theorem IsEpsBiased.nonneg {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    {ε : ℝ} (h : IsEpsBiased μ X ε) : 0 ≤ ε := h.1

/-- Measurability of each coordinate random variable in `ProbabilityTheory.IsEpsBiased`. -/
theorem IsEpsBiased.measurable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {ε : ℝ} (h : IsEpsBiased μ X ε) (i : ι) : Measurable (X i) := h.2.1 i

/-- Every coordinate random variable of an `ε`-biased family takes values in `{1, -1}`. -/
theorem IsEpsBiased.sign_mem {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {ε : ℝ} (h : IsEpsBiased μ X ε) (i : ι) (ω : Ω) :
    X i ω = 1 ∨ X i ω = -1 := h.2.2.1 i ω

/-- Every nonempty character product of an `ε`-biased family has expectation bounded in absolute
value by `ε`. -/
theorem IsEpsBiased.abs_integral_prod_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {ε : ℝ} (h : IsEpsBiased μ X ε) {I : Finset ι} (hI : I.Nonempty) :
    |∫ ω, (∏ i ∈ I, X i ω) ∂μ| ≤ ε := h.2.2.2 I hI

/-- Monotonicity of `ProbabilityTheory.IsEpsBiased` in the bias bound `ε`. -/
theorem IsEpsBiased.mono {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    {ε₁ ε₂ : ℝ} (h : IsEpsBiased μ X ε₁) (hε : ε₁ ≤ ε₂) : IsEpsBiased μ X ε₂ :=
  ⟨h.nonneg.trans hε, h.measurable, h.sign_mem,
    fun _ hI ↦ (h.abs_integral_prod_le hI).trans hε⟩

/-- Expectation of a finite product under the uniform probability measure on a finite type `Q`. -/
theorem integral_uniformOn_univ_prod {Q ι : Type*} [Fintype Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (X : ι → Q → ℝ) (I : Finset ι) :
    ∫ q, (∏ i ∈ I, X i q) ∂(uniformOn (Set.univ : Set Q)) =
      (∑ q : Q, ∏ i ∈ I, X i q) / (Fintype.card Q : ℝ) := by
  rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, inv_mul_eq_div]

/-- Finite-sum characterization of `ProbabilityTheory.IsEpsBiased` under the uniform measure on
a nonempty finite discrete space `Q`. -/
theorem isEpsBiased_uniformOn_univ_iff {Q ι : Type*} [Fintype Q] [Nonempty Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] {X : ι → Q → ℝ} {ε : ℝ} :
    IsEpsBiased (uniformOn (Set.univ : Set Q)) X ε ↔
      0 ≤ ε ∧ (∀ i : ι, ∀ q : Q, X i q = 1 ∨ X i q = -1) ∧
        ∀ I : Finset ι, I.Nonempty → |∑ q : Q, ∏ i ∈ I, X i q| ≤ ε * (Fintype.card Q : ℝ) := by
  rw [isEpsBiased_iff]
  have hcard : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  refine and_congr_right fun _ ↦ ?_
  rw [iff_true_intro (fun i ↦ measurable_of_finite (X i)), true_and]
  refine and_congr_right fun _ ↦ forall₂_congr fun I _ ↦ ?_
  rw [integral_uniformOn_univ_prod, abs_div, abs_of_pos hcard, div_le_iff₀ hcard]

end EpsBiased

end ProbabilityTheory

namespace InformationTheory

/-! ### Binary linear code characterization of $\varepsilon$-biased sample spaces -/

section CodeEquiv

open Matrix

private lemma vecMul_indicator_apply {n : ℕ} {Q : Type*} (G : Matrix (Fin n) Q (ZMod 2))
    (I : Finset (Fin n)) (j : Q) :
    ((fun i : Fin n ↦ if i ∈ I then (1 : ZMod 2) else 0) ᵥ* G) j = ∑ i ∈ I, G i j := by
  simp only [Matrix.vecMul, dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter]

private lemma vecMul_eq_sum_filter {n : ℕ} {Q : Type*} (G : Matrix (Fin n) Q (ZMod 2))
    (a : Fin n → ZMod 2) (j : Q) :
    (a ᵥ* G) j = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ a i = 1), G i j := by
  have hterm (i : Fin n) : a i * G i j = if a i = 1 then G i j else 0 := by
    rcases zmod_two_eq_zero_or_one (a i) with ha | ha <;> simp [ha]
  simp only [Matrix.vecMul, dotProduct, hterm, Finset.sum_filter]

private lemma abs_sub_two_mul_le_iff {q w ε : ℝ} :
    |q - 2 * w| ≤ ε * q ↔ (1 - ε) * q / 2 ≤ w ∧ w ≤ (1 + ε) * q / 2 := by
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

private lemma ker_vecMulLinear_eq_bot_iff_finrank_generatedBy
    {n : ℕ} {Q : Type*} (G : Matrix (Fin n) Q (ZMod 2)) :
    LinearMap.ker G.vecMulLinear = ⊥ ↔ Module.finrank (ZMod 2) G.generatedBy = n := by
  have hrank := G.vecMulLinear.finrank_range_add_finrank_ker
  rw [← Matrix.generatedBy_def, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  rw [← Submodule.finrank_eq_zero (R := ZMod 2)]
  omega

/-- A full-row-rank `n × Q` binary generator matrix whose nonzero codewords all have Hamming
weight in `[(1 - ε) * card Q / 2, (1 + ε) * card Q / 2]` yields an `ε`-biased family over `Q`
under `InformationTheory.signOfZModTwo`. -/
theorem isEpsBiased_of_generatorMatrix_hammingNorm_between
    {n : ℕ} {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {G : Matrix (Fin n) Q (ZMod 2)} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hfin : Module.finrank (ZMod 2) G.generatedBy = n)
    (hwt : ∀ c ∈ G.generatedBy, c ≠ 0 →
      (1 - ε) * (Fintype.card Q : ℝ) / 2 ≤ (hammingNorm c : ℝ) ∧
        (hammingNorm c : ℝ) ≤ (1 + ε) * (Fintype.card Q : ℝ) / 2) :
    ProbabilityTheory.IsEpsBiased (ProbabilityTheory.uniformOn (Set.univ : Set Q))
      (fun i j ↦ signOfZModTwo (G i j)) ε := by
  rw [ProbabilityTheory.isEpsBiased_uniformOn_univ_iff]
  refine ⟨hε, fun i j ↦ signOfZModTwo_eq_one_or_neg_one (G i j), fun I hI ↦ ?_⟩
  let a : Fin n → ZMod 2 := fun i ↦ if i ∈ I then 1 else 0
  have ha_ne : a ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hI
    intro h0
    have h1 := congrFun h0 i₀
    simp [a, hi₀] at h1
  have hker : LinearMap.ker G.vecMulLinear = ⊥ :=
    (ker_vecMulLinear_eq_bot_iff_finrank_generatedBy G).mpr hfin
  have hc_ne : a ᵥ* G ≠ 0 := by
    intro hc0
    have hker_mem : a ∈ LinearMap.ker G.vecMulLinear := by
      simpa [LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hc0
    rw [hker, Submodule.mem_bot] at hker_mem
    exact ha_ne hker_mem
  have hc_mem : a ᵥ* G ∈ G.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
  have hprod : ∑ j : Q, ∏ i ∈ I, signOfZModTwo (G i j) =
      (Fintype.card Q : ℝ) - 2 * (hammingNorm (a ᵥ* G) : ℝ) := by
    rw [← sum_signOfZModTwo_eq (a ᵥ* G)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vecMul_indicator_apply, signOfZModTwo_sum]
  rw [hprod, abs_sub_two_mul_le_iff]
  exact hwt (a ᵥ* G) hc_mem hc_ne

/-- Every nonzero coefficient combination `a ᵥ* G` of the binary sign-lifting generator matrix of
an `ε`-biased family over `Q` has Hamming weight in
`[(1 - ε) * card Q / 2, (1 + ε) * card Q / 2]`. -/
theorem hammingNorm_generatedBy_of_isEpsBiased
    {n : ℕ} {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {x : Q → Fin n → ℝ} {ε : ℝ}
    (hbias : ProbabilityTheory.IsEpsBiased (ProbabilityTheory.uniformOn (Set.univ : Set Q))
      (fun i j ↦ x j i) ε)
    {a : Fin n → ZMod 2} (ha : a ≠ 0) :
    let G : Matrix (Fin n) Q (ZMod 2) := Matrix.of fun i j ↦ zmodTwoOfSign (x j i)
    (1 - ε) * (Fintype.card Q : ℝ) / 2 ≤ (hammingNorm (a ᵥ* G) : ℝ) ∧
      (hammingNorm (a ᵥ* G) : ℝ) ≤ (1 + ε) * (Fintype.card Q : ℝ) / 2 := by
  intro G
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ a i = 1
  have hI : I.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply ha
    ext i
    have hi : i ∉ I := hne ▸ Finset.notMem_empty i
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (zmod_two_eq_zero_or_one (a i)).resolve_right hi
  have hprod : ∑ j : Q, ∏ i ∈ I, x j i =
      (Fintype.card Q : ℝ) - 2 * (hammingNorm (a ᵥ* G) : ℝ) := by
    rw [← sum_signOfZModTwo_eq (a ᵥ* G)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vecMul_eq_sum_filter, signOfZModTwo_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [G, signOfZModTwo_zmodTwoOfSign (hbias.sign_mem i j)]
  have hbound := (ProbabilityTheory.isEpsBiased_uniformOn_univ_iff.mp hbias).2.2 I hI
  rw [hprod, abs_sub_two_mul_le_iff] at hbound
  exact hbound

/-- When `ε < 1`, the binary matrix formed from an `ε`-biased family on a nonempty finite space
`Q` has full row rank `n`, and every nonzero codeword in `G.generatedBy` has Hamming weight in
`[(1 - ε) * card Q / 2, (1 + ε) * card Q / 2]`. -/
theorem finrank_generatedBy_and_hammingNorm_of_isEpsBiased
    {n : ℕ} {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {x : Q → Fin n → ℝ} {ε : ℝ}
    (hε : ε < 1)
    (hbias : ProbabilityTheory.IsEpsBiased (ProbabilityTheory.uniformOn (Set.univ : Set Q))
      (fun i j ↦ x j i) ε) :
    let G : Matrix (Fin n) Q (ZMod 2) := Matrix.of fun i j ↦ zmodTwoOfSign (x j i)
    Module.finrank (ZMod 2) G.generatedBy = n ∧
      ∀ c ∈ G.generatedBy, c ≠ 0 →
        (1 - ε) * (Fintype.card Q : ℝ) / 2 ≤ (hammingNorm c : ℝ) ∧
          (hammingNorm c : ℝ) ≤ (1 + ε) * (Fintype.card Q : ℝ) / 2 := by
  intro G
  have hne_zero {a : Fin n → ZMod 2} (ha : a ≠ 0) : a ᵥ* G ≠ 0 := by
    have hlow := (hammingNorm_generatedBy_of_isEpsBiased hbias ha).1
    have hq : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε
    have hpos : 0 < (hammingNorm (a ᵥ* G) : ℝ) :=
      lt_of_lt_of_le (div_pos (mul_pos h1ε hq) two_pos) hlow
    intro h0
    rw [h0, hammingNorm_zero, Nat.cast_zero] at hpos
    exact lt_irrefl 0 hpos
  have hker : LinearMap.ker G.vecMulLinear = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    by_contra ha0
    exact hne_zero ha0 (by simpa [Matrix.vecMulLinear_apply] using ha)
  have hfin : Module.finrank (ZMod 2) G.generatedBy = n :=
    (ker_vecMulLinear_eq_bot_iff_finrank_generatedBy G).mp hker
  refine ⟨hfin, fun c hc hc0 ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  have ha : a ≠ 0 := by
    intro h0
    apply hc0
    rw [h0, Matrix.zero_vecMul]
  exact hammingNorm_generatedBy_of_isEpsBiased hbias ha

end CodeEquiv

end InformationTheory

namespace ProbabilityTheory

/-! ### Welch coherence and base-$2$ entropy lower bounds -/

section WelchBounds

private lemma card_fin_fun_zmod_two (n : ℕ) :
    Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma one_lt_card_fin_fun_zmod_two {n : ℕ} (hn : 1 ≤ n) :
    1 < Fintype.card (Fin n → ZMod 2) := by
  rw [card_fin_fun_zmod_two]
  exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)

private lemma zmod_two_sign_mul (u v : ZMod 2) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    (if u = 1 then y else 1) * (if v = 1 then y else 1) =
      if u + v = 1 then y else 1 := by
  rcases InformationTheory.zmod_two_eq_zero_or_one u with rfl | rfl <;>
    rcases InformationTheory.zmod_two_eq_zero_or_one v with rfl | rfl <;>
    rcases hy with rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp
  · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp

private noncomputable def welchCharMatrix {n : ℕ} {Q : Type*} [Fintype Q]
    (x : Q → Fin n → ℝ) : Matrix Q (Fin n → ZMod 2) ℝ :=
  Matrix.of fun j a ↦
    (∏ i : Fin n, if a i = 1 then x j i else 1) / Real.sqrt (Fintype.card Q)

private lemma unit_welch_matrix {n : ℕ} {Q : Type*} [Fintype Q] [Nonempty Q]
    [MeasurableSpace Q] {x : Q → Fin n → ℝ} {ε : ℝ}
    (hbias : IsEpsBiased (uniformOn (Set.univ : Set Q)) (fun i j ↦ x j i) ε)
    (a : Fin n → ZMod 2) :
    PaperLib.Matrix.vecL2NormSq (fun j ↦ welchCharMatrix x j a) = 1 := by
  rw [PaperLib.Matrix.vecL2NormSq_def]
  have hcard : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm (j : Q) :
      (welchCharMatrix x j a) ^ 2 = 1 / (Fintype.card Q : ℝ) := by
    have hprod_sq : (∏ i : Fin n, if a i = 1 then x j i else 1) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rcases hbias.sign_mem i j with h1 | h1 <;> split_ifs <;> simp [h1]
    simp only [welchCharMatrix, Matrix.of_apply, div_pow, hprod_sq,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div,
    mul_inv_cancel₀ hcard]

private lemma coh_welch_matrix {n : ℕ} {Q : Type*} [Fintype Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] {x : Q → Fin n → ℝ} {ε : ℝ}
    (hbias : IsEpsBiased (uniformOn (Set.univ : Set Q)) (fun i j ↦ x j i) ε)
    {a b : Fin n → ZMod 2} (hab : a ≠ b) :
    |dotProduct (fun j ↦ welchCharMatrix x j a) (fun j ↦ welchCharMatrix x j b)| ≤ ε := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ (a + b) i = 1
  have hI : I.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hab
    ext i
    have hi : i ∉ I := hne ▸ Finset.notMem_empty i
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases InformationTheory.zmod_two_eq_zero_or_one (a i) with ha | ha <;>
      rcases InformationTheory.zmod_two_eq_zero_or_one (b i) with hb | hb
    · rw [ha, hb]
    · exfalso; apply hi; simp [ha, hb]
    · exfalso; apply hi; simp [ha, hb]
    · rw [ha, hb]
  have hdot :
      dotProduct (fun j ↦ welchCharMatrix x j a) (fun j ↦ welchCharMatrix x j b) =
        ∫ q, (∏ i ∈ I, x q i) ∂(uniformOn (Set.univ : Set Q)) := by
    rw [integral_uniformOn_univ_prod]
    simp only [dotProduct, welchCharMatrix, Matrix.of_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), ← Finset.prod_mul_distrib]
    congr 1
    calc ∏ i : Fin n, (if a i = 1 then x j i else 1) * (if b i = 1 then x j i else 1)
        = ∏ i : Fin n, if (a + b) i = 1 then x j i else 1 := by
          refine Finset.prod_congr rfl fun i _ ↦ zmod_two_sign_mul (a i) (b i) (hbias.sign_mem i j)
      _ = ∏ i ∈ I, x j i := by
          simp only [I, Finset.prod_filter, Pi.add_apply]
  rw [hdot]
  exact hbias.abs_integral_prod_le hI

/-- **Half-dimension Welch bound for $\varepsilon$-biased sets**: if `1 ≤ n` and
`2 * Fintype.card Q ≤ 2 ^ n`, then any `ε`-biased family on `Q` over `Fin n` satisfies
`1 / (2 * Fintype.card Q) ≤ ε ^ 2`. -/
theorem welch_sq_bias_ge_of_card_le
    {n : ℕ} (hn : 1 ≤ n) {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {x : Q → Fin n → ℝ} {ε : ℝ}
    (hcard : 2 * Fintype.card Q ≤ 2 ^ n)
    (hbias : IsEpsBiased (uniformOn (Set.univ : Set Q)) (fun i j ↦ x j i) ε) :
    1 / (2 * (Fintype.card Q : ℝ)) ≤ ε ^ 2 := by
  have hdim : 2 * Fintype.card Q ≤ Fintype.card (Fin n → ZMod 2) := by
    rwa [card_fin_fun_zmod_two]
  exact Matrix.welch_bound_half_dim_real (Φ := welchCharMatrix x)
    (one_lt_card_fin_fun_zmod_two hn) hdim
    (unit_welch_matrix hbias) (fun _ _ hab ↦ coh_welch_matrix hbias hab)

/-- **Zero-bias sample-size bound**: if `1 ≤ n`, then any `0`-biased family over `Fin n` on a
nonempty finite discrete space `Q` requires `2 ^ n ≤ Fintype.card Q`. -/
theorem pow_le_card_of_zero_biased
    {n : ℕ} (hn : 1 ≤ n) {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {x : Q → Fin n → ℝ}
    (hbias : IsEpsBiased (uniformOn (Set.univ : Set Q)) (fun i j ↦ x j i) 0) :
    2 ^ n ≤ Fintype.card Q := by
  have hwb := Matrix.welch_bound_real (Φ := welchCharMatrix x) (μ := 0)
    (one_lt_card_fin_fun_zmod_two hn)
    (unit_welch_matrix hbias) (fun _ _ hab ↦ coh_welch_matrix hbias hab)
  rw [zero_pow two_ne_zero, card_fin_fun_zmod_two] at hwb
  have hden : 0 < (Fintype.card Q : ℝ) * (((2 ^ n : ℕ) : ℝ) - 1) := by
    have hq : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
    have hpow : (1 : ℝ) < (2 ^ n : ℕ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
    exact mul_pos hq (sub_pos.mpr hpow)
  have hnum : ((2 ^ n : ℕ) : ℝ) - (Fintype.card Q : ℝ) ≤ 0 := by
    rcases div_nonpos_iff.mp hwb with ⟨_, h2⟩ | ⟨h1, _⟩
    · exfalso; linarith
    · exact h1
  exact_mod_cast sub_nonpos.mp hnum

private lemma two_pow_pred_le_of_mul_le {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ^ n ≤ 2 * q) :
    (2 : ℝ) ^ ((n : ℝ) - 1) ≤ (q : ℝ) := by
  have hpow : 2 ^ (n - 1) ≤ q := by
    have h2 : 2 * 2 ^ (n - 1) = 2 ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    omega
  have hcast : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpow
  rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one] at hcast

private lemma card_ne_one_of_isEpsBiased_lt_one
    {n : ℕ} (hn : 1 ≤ n) {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {x : Q → Fin n → ℝ} {ε : ℝ}
    (hε : ε < 1)
    (hbias : IsEpsBiased (uniformOn (Set.univ : Set Q)) (fun i j ↦ x j i) ε) :
    2 ≤ Fintype.card Q := by
  by_contra hlt
  have hcard1 : Fintype.card Q = 1 := by
    have hpos := Fintype.card_pos (α := Q)
    omega
  have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let i₀ : Fin n := ⟨0, hn⟩
  have hbd := (isEpsBiased_uniformOn_univ_iff.mp hbias).2.2 {i₀} (Finset.singleton_nonempty i₀)
  have hsum : ∑ q : Q, ∏ i ∈ ({i₀} : Finset (Fin n)), x q i = x q₀ i₀ := by
    simp only [Finset.prod_singleton]
    exact Finset.sum_eq_single q₀ (fun q _ hq ↦ absurd (Subsingleton.elim q q₀) hq)
      (fun h ↦ absurd (Finset.mem_univ q₀) h)
  rw [hsum, hcard1, Nat.cast_one, mul_one] at hbd
  rcases hbias.sign_mem i₀ q₀ with h1 | h1 <;> norm_num [h1] at hbd <;> linarith

/-- **Base-$2$ entropy lower bound for $\varepsilon$-biased sets**: if `1 ≤ n`, `0 < ε`, and
`x : Q → Fin n → ℝ` is `ε`-biased under the uniform measure on `Q`, then
`min (Real.logb 2 (1 / ε)) (n - 1) ≤ Real.logb 2 (Fintype.card Q)`. -/
theorem min_logb_inv_le_logb_card_of_isEpsBiased
    {n : ℕ} (hn : 1 ≤ n) {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {x : Q → Fin n → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hbias : IsEpsBiased (uniformOn (Set.univ : Set Q)) (fun i j ↦ x j i) ε) :
    min (Real.logb 2 (1 / ε)) ((n : ℝ) - 1) ≤ Real.logb 2 (Fintype.card Q) := by
  have hinv_pos : 0 < 1 / ε := one_div_pos.mpr hε
  by_cases hε1 : 1 ≤ ε
  · have hle : 1 / ε ≤ (Fintype.card Q : ℝ) :=
      (div_le_one hε).mpr hε1 |>.trans (by exact_mod_cast Fintype.card_pos (α := Q))
    exact (min_le_left _ _).trans (Real.logb_le_logb_of_le one_lt_two hinv_pos hle)
  · push Not at hε1
    have hq2 : 2 ≤ Fintype.card Q := card_ne_one_of_isEpsBiased_lt_one hn hε1 hbias
    by_cases hεhalf : 1 / 2 ≤ ε
    · have h1 : 1 / ε ≤ (2 : ℝ) := (div_le_iff₀ hε).mpr (by linarith)
      have hle : 1 / ε ≤ (Fintype.card Q : ℝ) := h1.trans (by exact_mod_cast hq2)
      exact (min_le_left _ _).trans (Real.logb_le_logb_of_le one_lt_two hinv_pos hle)
    · push Not at hεhalf
      by_cases hcard : 2 * Fintype.card Q ≤ 2 ^ n
      · have hwelch := welch_sq_bias_ge_of_card_le hn hcard hbias
        have hstep1 : 1 / (2 * ε ^ 2) ≤ (Fintype.card Q : ℝ) := by
          rw [div_le_iff₀ (by positivity)] at hwelch ⊢
          nlinarith
        have hstep2 : 1 / ε ≤ 1 / (2 * ε ^ 2) := by
          rw [div_le_div_iff₀ hε (by positivity)]
          nlinarith
        exact (min_le_left _ _).trans
          (Real.logb_le_logb_of_le one_lt_two hinv_pos (hstep2.trans hstep1))
      · push Not at hcard
        have hpow : (2 : ℝ) ^ ((n : ℝ) - 1) ≤ (Fintype.card Q : ℝ) :=
          two_pow_pred_le_of_mul_le hn hcard.le
        have hlog : (n : ℝ) - 1 ≤ Real.logb 2 (Fintype.card Q) := by
          have h := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos two_pos _) hpow
          rwa [Real.logb_rpow two_pos (by norm_num)] at h
        exact (min_le_right _ _).trans hlog

/-- Natural-logarithm left-hand-side corollary of
`ProbabilityTheory.min_logb_inv_le_logb_card_of_isEpsBiased`:
`min (Real.log (1 / ε)) (n - 1) ≤ Real.logb 2 (Fintype.card Q)`. -/
theorem min_log_inv_le_logb_card_of_isEpsBiased
    {n : ℕ} (hn : 1 ≤ n) {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {x : Q → Fin n → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hbias : IsEpsBiased (uniformOn (Set.univ : Set Q)) (fun i j ↦ x j i) ε) :
    min (Real.log (1 / ε)) ((n : ℝ) - 1) ≤ Real.logb 2 (Fintype.card Q) := by
  by_cases hε1 : 1 ≤ ε
  · have hlog_neg : Real.log (1 / ε) ≤ 0 :=
      Real.log_nonpos (one_div_nonneg.mpr hε.le) ((div_le_one hε).mpr hε1)
    have hcard_nonneg : 0 ≤ Real.logb 2 (Fintype.card Q) := by
      have h1 : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
      simpa using Real.logb_le_logb_of_le one_lt_two zero_lt_one h1
    exact (min_le_left _ _).trans (hlog_neg.trans hcard_nonneg)
  · push Not at hε1
    have hlog_nonneg : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hε).mpr hε1.le)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by
        have h := Real.add_one_le_exp (1 / 2 : ℝ)
        have hsq := pow_le_pow_left₀ (by norm_num) h 2
        rw [← Real.exp_nat_mul] at hsq
        norm_num at hsq
        linarith
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log two_pos h2e
        _ = 1 := Real.log_exp 1
    have hle : Real.log (1 / ε) ≤ Real.logb 2 (1 / ε) := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      exact mul_le_of_le_one_right hlog_nonneg hlog2_lt.le
    exact (min_le_min_right _ hle).trans (min_logb_inv_le_logb_card_of_isEpsBiased hn hε hbias)

/-- Zero-bias base-$2$ entropy bound: any `0`-biased family over `Fin n` on a nonempty finite
discrete space `Q` satisfies `(n : ℝ) ≤ Real.logb 2 (Fintype.card Q)`. -/
theorem le_logb_card_of_zero_biased
    {n : ℕ} {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {x : Q → Fin n → ℝ}
    (hbias : IsEpsBiased (uniformOn (Set.univ : Set Q)) (fun i j ↦ x j i) 0) :
    (n : ℝ) ≤ Real.logb 2 (Fintype.card Q) := by
  by_cases hn : 1 ≤ n
  · have hpow : (2 : ℝ) ^ (n : ℝ) ≤ (Fintype.card Q : ℝ) := by
      have h := pow_le_card_of_zero_biased hn hbias
      have hc : ((2 ^ n : ℕ) : ℝ) ≤ (Fintype.card Q : ℝ) := by exact_mod_cast h
      simpa [Real.rpow_natCast] using hc
    have h := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos two_pos _) hpow
    rwa [Real.logb_rpow two_pos (by norm_num)] at h
  · have hn0 : n = 0 := by omega
    subst hn0
    have h1 : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
    simpa using Real.logb_le_logb_of_le one_lt_two zero_lt_one h1

end WelchBounds

end ProbabilityTheory

/-! ### Non-vacuity and sharpness witnesses -/

namespace InformationTheory

section Witnesses

/-- Generator matrix of the `[3, 2, 2]₂` binary even-parity code. -/
@[expose] def evenParityThreeMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    if j.val = i.val ∨ j.val = 2 then (1 : ZMod 2) else 0

/-- Definitional unfolding of `InformationTheory.evenParityThreeMatrix`. -/
theorem evenParityThreeMatrix_def :
    evenParityThreeMatrix =
      Matrix.of (fun (i : Fin 2) (j : Fin 3) ↦
        if j.val = i.val ∨ j.val = 2 then (1 : ZMod 2) else 0) := rfl

@[simp, grind =]
theorem evenParityThreeMatrix_apply (i : Fin 2) (j : Fin 3) :
    evenParityThreeMatrix i j = if j.val = i.val ∨ j.val = 2 then (1 : ZMod 2) else 0 := rfl

/-- The `[3, 2, 2]₂` even-parity generator matrix generates a `2`-dimensional binary code. -/
theorem finrank_generatedBy_evenParityThreeMatrix :
    Module.finrank (ZMod 2) evenParityThreeMatrix.generatedBy = 2 := by
  have hker : LinearMap.ker evenParityThreeMatrix.vecMulLinear = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      evenParityThreeMatrix_apply, Fin.val_zero, Fin.val_one, Pi.zero_apply] at h0 h1
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  exact (ker_vecMulLinear_eq_bot_iff_finrank_generatedBy evenParityThreeMatrix).mp hker

/-- Every nonzero codeword of the `[3, 2, 2]₂` even-parity code has Hamming weight `2`. -/
theorem hammingNorm_evenParityThreeMatrix {c : Fin 3 → ZMod 2}
    (hc : c ∈ evenParityThreeMatrix.generatedBy) (hc0 : c ≠ 0) :
    hammingNorm c = 2 := by
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  rcases zmod_two_eq_zero_or_one (a 0) with ha0 | ha0 <;>
    rcases zmod_two_eq_zero_or_one (a 1) with ha1 | ha1
  · exfalso
    apply hc0
    ext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha0, ha1]
  · have hce : Matrix.vecMul a evenParityThreeMatrix =
        fun j : Fin 3 ↦ if j.val = 1 ∨ j.val = 2 then (1 : ZMod 2) else 0 := by
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha0, ha1]
    rw [hce]; decide
  · have hce : Matrix.vecMul a evenParityThreeMatrix =
        fun j : Fin 3 ↦ if j.val = 0 ∨ j.val = 2 then (1 : ZMod 2) else 0 := by
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha0, ha1]
    rw [hce]; decide
  · have hce : Matrix.vecMul a evenParityThreeMatrix =
        fun j : Fin 3 ↦ if j.val = 0 ∨ j.val = 1 then (1 : ZMod 2) else 0 := by
      ext j
      fin_cases j <;>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, evenParityThreeMatrix_apply,
          ha0, ha1, Fin.val_zero, Fin.val_one, Fin.isValue] <;>
        decide
    rw [hce]; decide

/-- Sharpness witness for `ε = 1`: the binary generator matrix induced by the `1`-biased diagonal
pair on `Fin 2` generates a code of dimension `1 ≠ 2`. -/
theorem finrank_generatedBy_diagPair_ne_two :
    let x : Fin 2 → Fin 2 → ℝ := fun j _ ↦ if j = 0 then 1 else -1
    let G : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ zmodTwoOfSign (x j i)
    Module.finrank (ZMod 2) G.generatedBy = 1 ∧
      Module.finrank (ZMod 2) G.generatedBy ≠ 2 := by
  intro x G
  have hrange : Set.range G.row = {G.row 0} := by
    ext r
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      ext j
      fin_cases i <;> fin_cases j <;> simp [G, x]
    · rintro rfl
      exact ⟨0, rfl⟩
  have hrow0 : G.row 0 ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [G, x] at h1
  have hfin : Module.finrank (ZMod 2) G.generatedBy = 1 := by
    rw [Matrix.generatedBy_eq_span_rows, hrange, finrank_span_singleton hrow0]
  exact ⟨hfin, by simp [hfin]⟩

end Witnesses

end InformationTheory

namespace ProbabilityTheory

section Witnesses

/-- Positive non-vacuity witness: the `[3, 2, 2]₂` binary even-parity code yields a
`(1 / 3)`-biased set of size `3` over `Fin 2`. -/
theorem isEpsBiased_evenParityThree :
    IsEpsBiased (uniformOn (Set.univ : Set (Fin 3)))
      (fun i j ↦ InformationTheory.signOfZModTwo (InformationTheory.evenParityThreeMatrix i j))
      (1 / 3) := by
  refine InformationTheory.isEpsBiased_of_generatorMatrix_hammingNorm_between
    (by norm_num) InformationTheory.finrank_generatedBy_evenParityThreeMatrix
    fun c hc hc0 ↦ ?_
  have hwt := InformationTheory.hammingNorm_evenParityThreeMatrix hc hc0
  rw [hwt]
  norm_num

/-- Sharpness witness for `ε = 1`: `x j _ = if j = 0 then 1 else -1` on `Q = Fin 2` over `Fin 2`
is `1`-biased. -/
theorem isEpsBiased_diagPair_one :
    IsEpsBiased (uniformOn (Set.univ : Set (Fin 2)))
      (fun (_ : Fin 2) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else -1) 1 := by
  rw [isEpsBiased_uniformOn_univ_iff]
  refine ⟨zero_le_one, fun _ j ↦ ?_, fun I _ ↦ ?_⟩
  · fin_cases j <;> simp
  · have hsum : |∑ j : Fin 2, ∏ _i ∈ I, (if j = 0 then (1 : ℝ) else -1)| ≤ 2 := by
      simp only [Finset.prod_const, Fin.sum_univ_two]
      norm_num
      rcases Nat.even_or_odd I.card with heven | hodd
      · rw [heven.neg_one_pow]; norm_num
      · rw [hodd.neg_one_pow]; norm_num
    simpa using hsum

private lemma sum_prod_signOfZModTwo_eq_zero {n : ℕ} {I : Finset (Fin n)} (hI : I.Nonempty) :
    ∑ a : Fin n → ZMod 2, ∏ i ∈ I, InformationTheory.signOfZModTwo (a i) = 0 := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hinv : Function.LeftInverse (fun a : Fin n → ZMod 2 ↦ a + Pi.single i₀ 1)
      (fun a ↦ a + Pi.single i₀ 1) := by
    intro a
    ext i
    simp only [Pi.add_apply, add_assoc]
    by_cases hi : i = i₀
    · subst hi; simp [show (1 : ZMod 2) + 1 = 0 by decide]
    · simp [hi]
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    { toFun := fun a ↦ a + Pi.single i₀ 1
      invFun := fun a ↦ a + Pi.single i₀ 1
      left_inv := hinv
      right_inv := hinv }
  have hneg (a : Fin n → ZMod 2) :
      ∏ i ∈ I, InformationTheory.signOfZModTwo ((e a) i) =
        - ∏ i ∈ I, InformationTheory.signOfZModTwo (a i) := by
    rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀]
    have hrest :
        ∏ i ∈ I.erase i₀, InformationTheory.signOfZModTwo ((e a) i) =
          ∏ i ∈ I.erase i₀, InformationTheory.signOfZModTwo (a i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [e, hne]
    have hflip :
        InformationTheory.signOfZModTwo ((e a) i₀) =
          - InformationTheory.signOfZModTwo (a i₀) := by
      rcases InformationTheory.zmod_two_eq_zero_or_one (a i₀) with h | h <;> simp [e, h]
    rw [hrest, hflip, neg_mul]
  have hsum :
      ∑ a : Fin n → ZMod 2, ∏ i ∈ I, InformationTheory.signOfZModTwo (a i) =
        ∑ a : Fin n → ZMod 2, - ∏ i ∈ I, InformationTheory.signOfZModTwo (a i) := by
    conv_lhs => rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun a _ ↦ hneg a
  rw [Finset.sum_neg_distrib] at hsum
  linarith

/-- Positive `0`-biased witness: the full `4`-dimensional binary hypercube `Q = Fin 4 → ZMod 2`
of size `16` is `0`-biased (hence also `(1 / 100)`-biased). -/
theorem isEpsBiased_fullHypercubeFour_zero :
    IsEpsBiased (uniformOn (Set.univ : Set (Fin 4 → ZMod 2)))
      (fun (i : Fin 4) (a : Fin 4 → ZMod 2) ↦ InformationTheory.signOfZModTwo (a i)) 0 := by
  rw [isEpsBiased_uniformOn_univ_iff]
  refine ⟨le_rfl, fun i a ↦ InformationTheory.signOfZModTwo_eq_one_or_neg_one (a i),
    fun I hI ↦ ?_⟩
  rw [sum_prod_signOfZModTwo_eq_zero hI]
  norm_num

/-- Sharpness witness for replacing `Real.logb 2 (Fintype.card Q)` with `Real.log (Fintype.card Q)`
on the right-hand side: on `Q = Fin 4 → ZMod 2` (`card Q = 16`) with `n = 4` and `ε = 1 / 100`,
`Real.log (Fintype.card Q) < min (Real.log (1 / ε)) (n - 1)`. -/
theorem lt_min_log_inv_fullHypercubeFour :
    Real.log (Fintype.card (Fin 4 → ZMod 2) : ℝ) <
      min (Real.log (1 / (1 / 100 : ℝ))) ((4 : ℝ) - 1) := by
  have hcard : (Fintype.card (Fin 4 → ZMod 2) : ℝ) = 16 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  rw [hcard]
  have hlog16 : Real.log 16 < 3 := by
    have h1 : (10 / 9 : ℝ) ≤ Real.exp (1 / 9) := by
      have h := Real.add_one_le_exp (1 / 9 : ℝ)
      norm_num at h ⊢
      exact h
    have h27 : (16 : ℝ) < Real.exp 3 := by
      have hpow := pow_le_pow_left₀ (by norm_num) h1 27
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    calc Real.log 16 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) h27
      _ = 3 := Real.log_exp 3
  have hlog100 : 3 < Real.log (1 / (1 / 100 : ℝ)) := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
      have h := Real.add_one_le_exp (-1 / 6 : ℝ)
      norm_num at h ⊢
      exact h
    have h16 : Real.exp (1 / 6) ≤ 6 / 5 := by
      have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
      rw [show (-1 / 6 : ℝ) = -(1 / 6) by ring, Real.exp_neg] at h1
      rw [le_div_iff₀ (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at hmul
      linarith
    have h18 : Real.exp 3 < 100 := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h16 18
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
      _ < Real.log 100 := Real.log_lt_log (Real.exp_pos 3) h18
      _ = Real.log (1 / (1 / 100 : ℝ)) := by norm_num
  exact lt_min (hlog16.trans hlog100) (by linarith)

/-- Base-`2` entropy lower bound instantiated on the `(1 / 3)`-biased `[3, 2, 2]₂` parity witness:
`min (Real.logb 2 3) 1 ≤ Real.logb 2 3`. -/
theorem min_logb_inv_evenParityThree :
    min (Real.logb 2 (1 / (1 / 3 : ℝ))) ((2 : ℝ) - 1) ≤ Real.logb 2 (Fintype.card (Fin 3)) :=
  min_logb_inv_le_logb_card_of_isEpsBiased (by norm_num) (by norm_num) isEpsBiased_evenParityThree

/-- The full `4`-dimensional binary hypercube is also `(1 / 100)`-biased, witnessing the hypotheses
of the natural-log right-hand-side counterexample. -/
theorem isEpsBiased_fullHypercubeFour_hundredth :
    IsEpsBiased (uniformOn (Set.univ : Set (Fin 4 → ZMod 2)))
      (fun (i : Fin 4) (a : Fin 4 → ZMod 2) ↦ InformationTheory.signOfZModTwo (a i))
      (1 / 100) :=
  isEpsBiased_fullHypercubeFour_zero.mono (by norm_num)

end Witnesses

end ProbabilityTheory
