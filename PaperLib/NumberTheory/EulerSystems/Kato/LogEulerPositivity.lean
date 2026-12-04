module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Jacquet--Shalika Logarithmic Euler Positivity for Self-Conjugate Isobaric Products

Following H. Jacquet and J. A. Shalika (1981, Part I, Sections 3.3--3.5, and Part II, Section 3.6)
and F. Shahidi (1981, Section 5), we develop the algebraic, formal power-series, and analytic
positivity theory of local and global Rankin--Selberg Euler products attached to conjugate
self-dual isobaric local Satake alphabets:
* **Hermitian positivity of Satake power sums**: `powerSum`, `selfConjLogCoeff`, the norm-square
  factorization `sum_mul_conj_pow_eq_norm_sq_powerSum`, and `selfConjLogCoeff_nonneg`.
* **Jacquet--Shalika three-block and twisted two-block alphabets**: `jacquetShalikaAlphabet`
  associated to $\pi \boxplus |\mathrm{det}|^{it} \boxplus |\mathrm{det}|^{-it}$ and
  `twistedPairAlphabet` associated to $(\pi_1 \otimes |\mathrm{det}|^{it}) \boxplus \pi_2$, with
  exact power-sum formulas and nonnegativity of all logarithmic Euler coefficients.
* **Formal exponential positivity and reciprocal polynomial identity**: preservation of
  nonnegative power-series coefficients under `(PowerSeries.exp ℝ).subst`
  (`coeff_subst_exp_nonneg`), the additive exponential law `exp_subst_add_eq_mul`, and the
  reciprocal local factor identity `map_selfConjEulerSeries_eq_inv`.
* **Analytic logarithmic Euler expansion and global multiplicative positivity**: exact convergent
  logarithmic expansion `exp_tsum_selfConjLogCoeff_eq_inv_prod`, the real lower bound $\ge 1$ on
  convergent local factors (`one_le_inv_prod_selfConj_cpow`), and the multiplicative nonnegative
  global arithmetic function `selfConjDirichletArith` with $L$-series positivity
  `LSeries_selfConjDirichletArith_pos`.
* **Classical witnesses and non-self-conjugate counterexample**: concrete evaluations at $t = 0$
  and $t = \pi / \log q$, together with the rank-$1$ pair $\gamma = (1)$, $\delta = (-1)$ refuting
  positivity without conjugate self-duality.

## Main declarations

- `IsobaricMultiplicityOne.LogPositivity.powerSum`,
  `IsobaricMultiplicityOne.LogPositivity.selfConjLogCoeff`,
  `IsobaricMultiplicityOne.LogPositivity.sum_mul_conj_pow_eq_norm_sq_powerSum`,
  `IsobaricMultiplicityOne.LogPositivity.selfConjLogCoeff_nonneg`
- `IsobaricMultiplicityOne.LogPositivity.jacquetShalikaAlphabet`,
  `IsobaricMultiplicityOne.LogPositivity.powerSum_jacquetShalikaAlphabet`,
  `IsobaricMultiplicityOne.LogPositivity.twistedPairAlphabet`,
  `IsobaricMultiplicityOne.LogPositivity.powerSum_twistedPairAlphabet`
- `IsobaricMultiplicityOne.LogPositivity.coeff_subst_exp_nonneg`,
  `IsobaricMultiplicityOne.LogPositivity.selfConjLogSeries`,
  `IsobaricMultiplicityOne.LogPositivity.selfConjEulerSeries`,
  `IsobaricMultiplicityOne.LogPositivity.selfConjLocalDenom`,
  `IsobaricMultiplicityOne.LogPositivity.map_selfConjEulerSeries_eq_inv`
- `IsobaricMultiplicityOne.LogPositivity.exp_tsum_selfConjLogCoeff_eq_inv_prod`,
  `IsobaricMultiplicityOne.LogPositivity.one_le_inv_prod_selfConj_cpow`,
  `IsobaricMultiplicityOne.LogPositivity.selfConjDirichletArith`,
  `IsobaricMultiplicityOne.LogPositivity.isMultiplicative_selfConjDirichletArith`,
  `IsobaricMultiplicityOne.LogPositivity.selfConjDirichletArith_nonneg`,
  `IsobaricMultiplicityOne.LogPositivity.LSeries_selfConjDirichletArith_pos`
- `IsobaricMultiplicityOne.LogPositivity.bilinearLogCoeff`,
  `IsobaricMultiplicityOne.LogPositivity.not_nonneg_bilinearLogCoeff_one_neg_one`,
  `IsobaricMultiplicityOne.LogPositivity.not_nonneg_coeff_one_inv_bilinear_one_neg_one`

## Implementation notes

None.
-/

@[expose] public section

open Complex Finset
open scoped ComplexOrder

namespace IsobaricMultiplicityOne.LogPositivity

/-! ### 1. Hermitian Positivity of Self-Conjugate Power Sums -/

section PowerSum

/-- The $k$-th Newton power sum $\sum_{a} \gamma(a)^k$ of a finite complex Satake alphabet
$\gamma : \iota \to \mathbb{C}$. -/
def powerSum {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) : ℂ :=
  ∑ a : ι, γ a ^ k

/-- Unfolding formula for `powerSum`. -/
lemma powerSum_def {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) :
    powerSum γ k = ∑ a : ι, γ a ^ k :=
  rfl

/-- At exponent $0$, `powerSum` equals the cardinality of the index type. -/
@[simp]
lemma powerSum_zero {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    powerSum γ 0 = (Fintype.card ι : ℂ) := by
  simp [powerSum]

/-- At exponent $1$, `powerSum` is the sum of the Satake parameters. -/
@[simp]
lemma powerSum_one {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    powerSum γ 1 = ∑ a : ι, γ a := by
  simp [powerSum]

/-- Additivity of `powerSum` across a disjoint union alphabet `Sum.elim γ₁ γ₂`. -/
lemma powerSum_sumCases {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γ₁ : ι₁ → ℂ) (γ₂ : ι₂ → ℂ) (k : ℕ) :
    powerSum (Sum.elim γ₁ γ₂) k = powerSum γ₁ k + powerSum γ₂ k := by
  simp [powerSum, Fintype.sum_sum_type]

/-- The $k$-th self-conjugate logarithmic Euler coefficient of $\gamma$, equal to $0$ at $k = 0$
and $\|P_k(\gamma)\|^2 / k$ for $k \ge 1$. -/
noncomputable def selfConjLogCoeff {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ‖powerSum γ k‖ ^ 2 / (k : ℝ)

/-- Unfolding formula for `selfConjLogCoeff`. -/
lemma selfConjLogCoeff_def {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) :
    selfConjLogCoeff γ k = if k = 0 then 0 else ‖powerSum γ k‖ ^ 2 / (k : ℝ) :=
  rfl

/-- At $k = 0$, `selfConjLogCoeff` vanishes. -/
@[simp]
lemma selfConjLogCoeff_zero {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    selfConjLogCoeff γ 0 = 0 := by
  simp [selfConjLogCoeff]

/-- For $k \ne 0$, `selfConjLogCoeff γ k` equals `‖powerSum γ k‖ ^ 2 / k`. -/
lemma selfConjLogCoeff_of_ne_zero {ι : Type*} [Fintype ι] (γ : ι → ℂ) {k : ℕ} (hk : k ≠ 0) :
    selfConjLogCoeff γ k = ‖powerSum γ k‖ ^ 2 / (k : ℝ) := by
  simp [selfConjLogCoeff, hk]

/-- Double-sum factorization $\sum_{(a, b)} (\gamma(a)\overline{\gamma(b)})^k =
P_k(\gamma)\overline{P_k(\gamma)}$. -/
theorem sum_mul_conj_pow_eq_powerSum_mul_star {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) :
    ∑ p : ι × ι, (γ p.1 * star (γ p.2)) ^ k = powerSum γ k * star (powerSum γ k) := by
  rw [Fintype.sum_prod_type]
  simp_rw [mul_pow, ← star_pow]
  rw [← Finset.sum_mul_sum]
  rw [powerSum_def, star_sum]

/-- Hermitian norm-square identity $\sum_{(a, b)} (\gamma(a)\overline{\gamma(b)})^k =
\|P_k(\gamma)\|^2$ in $\mathbb{C}$. -/
theorem sum_mul_conj_pow_eq_norm_sq_powerSum {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) :
    ∑ p : ι × ι, (γ p.1 * star (γ p.2)) ^ k = ((‖powerSum γ k‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_mul_conj_pow_eq_powerSum_mul_star]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Every self-conjugate logarithmic Euler coefficient is nonnegative. -/
theorem selfConjLogCoeff_nonneg {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) :
    0 ≤ selfConjLogCoeff γ k := by
  rw [selfConjLogCoeff_def]
  split_ifs with hk
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg k)

/-- For $k \ne 0$, `(selfConjLogCoeff γ k : ℂ)` equals the divided double sum of $k$-th powers over
$\iota \times \iota$. -/
theorem ofReal_selfConjLogCoeff_of_ne_zero {ι : Type*} [Fintype ι] (γ : ι → ℂ) {k : ℕ}
    (hk : k ≠ 0) :
    (selfConjLogCoeff γ k : ℂ) = (∑ p : ι × ι, (γ p.1 * star (γ p.2)) ^ k) / (k : ℂ) := by
  rw [selfConjLogCoeff_of_ne_zero γ hk, sum_mul_conj_pow_eq_norm_sq_powerSum]
  simp

end PowerSum

/-! ### 2. Jacquet--Shalika Three-Block and Twisted Two-Block Isobaric Alphabets -/

section IsobaricAlphabets

/-- The Jacquet--Shalika three-block local Satake alphabet of size $n + 2$ attached to
$\pi \boxplus |\mathrm{det}|^{it} \boxplus |\mathrm{det}|^{-it}$ at residue cardinality $q$,
extending $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ by $q^{it}$ and $q^{-it}$. -/
noncomputable def jacquetShalikaAlphabet (q : ℝ) (t : ℝ) {n : ℕ} (α : Fin n → ℂ) :
    Fin (n + 2) → ℂ :=
  Fin.snoc (Fin.snoc α ((q : ℂ) ^ (Complex.I * (t : ℂ)))) ((q : ℂ) ^ (-Complex.I * (t : ℂ)))

/-- Unfolding formula for `jacquetShalikaAlphabet`. -/
lemma jacquetShalikaAlphabet_def (q : ℝ) (t : ℝ) {n : ℕ} (α : Fin n → ℂ) :
    jacquetShalikaAlphabet q t α =
      Fin.snoc (Fin.snoc α ((q : ℂ) ^ (Complex.I * (t : ℂ))))
        ((q : ℂ) ^ (-Complex.I * (t : ℂ))) :=
  rfl

/-- Evaluation of `jacquetShalikaAlphabet` on an original Satake index `i.castSucc.castSucc`. -/
@[simp]
lemma jacquetShalikaAlphabet_castSucc_castSucc (q : ℝ) (t : ℝ) {n : ℕ} (α : Fin n → ℂ)
    (i : Fin n) :
    jacquetShalikaAlphabet q t α i.castSucc.castSucc = α i := by
  simp [jacquetShalikaAlphabet]

/-- Evaluation of `jacquetShalikaAlphabet` at index $n$, yielding $q^{it}$. -/
@[simp]
lemma jacquetShalikaAlphabet_castSucc_last (q : ℝ) (t : ℝ) {n : ℕ} (α : Fin n → ℂ) :
    jacquetShalikaAlphabet q t α (Fin.last n).castSucc = (q : ℂ) ^ (Complex.I * (t : ℂ)) := by
  simp [jacquetShalikaAlphabet]

/-- Evaluation of `jacquetShalikaAlphabet` at index $n + 1$, yielding $q^{-it}$. -/
@[simp]
lemma jacquetShalikaAlphabet_last (q : ℝ) (t : ℝ) {n : ℕ} (α : Fin n → ℂ) :
    jacquetShalikaAlphabet q t α (Fin.last (n + 1)) = (q : ℂ) ^ (-Complex.I * (t : ℂ)) := by
  simp [jacquetShalikaAlphabet]

/-- The two-block twisted Rankin--Selberg local Satake alphabet attached to
$(\pi_1 \otimes |\mathrm{det}|^{it}) \boxplus \pi_2$ at residue cardinality $q$. -/
noncomputable def twistedPairAlphabet (q : ℝ) (t : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    Fin n ⊕ Fin m → ℂ :=
  Sum.elim (fun i ↦ α i * (q : ℂ) ^ (-Complex.I * (t : ℂ))) β

/-- Unfolding formula for `twistedPairAlphabet`. -/
lemma twistedPairAlphabet_def (q : ℝ) (t : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    twistedPairAlphabet q t α β =
      Sum.elim (fun i ↦ α i * (q : ℂ) ^ (-Complex.I * (t : ℂ))) β :=
  rfl

/-- Evaluation of `twistedPairAlphabet` on the first summand `Sum.inl i`. -/
@[simp]
lemma twistedPairAlphabet_inl (q : ℝ) (t : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (i : Fin n) :
    twistedPairAlphabet q t α β (Sum.inl i) = α i * (q : ℂ) ^ (-Complex.I * (t : ℂ)) :=
  rfl

/-- Evaluation of `twistedPairAlphabet` on the second summand `Sum.inr j`. -/
@[simp]
lemma twistedPairAlphabet_inr (q : ℝ) (t : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (j : Fin m) :
    twistedPairAlphabet q t α β (Sum.inr j) = β j :=
  rfl

/-- For $q > 0$ and $t \in \mathbb{R}$, the imaginary powers $q^{it}$ and $q^{-it}$ are inverse to
one another. -/
theorem ofReal_cpow_I_mul_mul_neg_eq_one {q : ℝ} (hq : 0 < q) (t : ℝ) :
    (q : ℂ) ^ (Complex.I * (t : ℂ)) * (q : ℂ) ^ (-Complex.I * (t : ℂ)) = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [← Complex.cpow_add _ _ hq0]
  have hsum : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
  rw [hsum, Complex.cpow_zero]

/-- For $q > 0$ and $t \in \mathbb{R}$, the complex conjugate of $q^{it}$ is $q^{-it}$. -/
theorem star_ofReal_cpow_I_mul {q : ℝ} (hq : 0 < q) (t : ℝ) :
    star ((q : ℂ) ^ (Complex.I * (t : ℂ))) = (q : ℂ) ^ (-Complex.I * (t : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.star_def, Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0,
    ← Complex.exp_conj, ← Complex.ofReal_log hq.le]
  simp

/-- For $q > 0$ and $t \in \mathbb{R}$, the imaginary power $q^{it}$ lies on the unit circle. -/
theorem norm_ofReal_cpow_I_mul {q : ℝ} (hq : 0 < q) (t : ℝ) :
    ‖(q : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  have hsq : ‖(q : ℂ) ^ (Complex.I * (t : ℂ))‖ ^ 2 = 1 := by
    have hmul := ofReal_cpow_I_mul_mul_neg_eq_one hq t
    rw [← star_ofReal_cpow_I_mul hq t, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at hmul
    exact Complex.ofReal_inj.mp (by simpa using hmul)
  nlinarith [norm_nonneg ((q : ℂ) ^ (Complex.I * (t : ℂ)))]

private lemma ofReal_cpow_I_mul_pow {q : ℝ} (hq : 0 < q) (s : ℝ) (k : ℕ) :
    ((q : ℂ) ^ (Complex.I * (s : ℂ))) ^ k = (q : ℂ) ^ (Complex.I * ((k : ℂ) * (s : ℂ))) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hq0]
  congr 1
  ring

private lemma ofReal_cpow_neg_I_mul_pow {q : ℝ} (hq : 0 < q) (s : ℝ) (k : ℕ) :
    ((q : ℂ) ^ (-Complex.I * (s : ℂ))) ^ k = (q : ℂ) ^ (-Complex.I * ((k : ℂ) * (s : ℂ))) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hq0]
  congr 1
  ring

/-- Power-sum formula for `jacquetShalikaAlphabet`:
$P_k(\mathcal{A}_{\mathrm{JS}}(q, t, \alpha)) = P_k(\alpha) + (q^{ikt} + q^{-ikt})$. -/
theorem powerSum_jacquetShalikaAlphabet {q : ℝ} (hq : 0 < q) (t : ℝ) {n : ℕ} (α : Fin n → ℂ)
    (k : ℕ) :
    powerSum (jacquetShalikaAlphabet q t α) k =
      powerSum α k +
        ((q : ℂ) ^ (Complex.I * ((k : ℂ) * (t : ℂ))) +
          (q : ℂ) ^ (-Complex.I * ((k : ℂ) * (t : ℂ)))) := by
  rw [powerSum_def, jacquetShalikaAlphabet_def]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← powerSum_def, ofReal_cpow_I_mul_pow hq t k, ofReal_cpow_neg_I_mul_pow hq t k]
  ring

/-- Explicit formula for the $k$-th self-conjugate logarithmic Euler coefficient of
`jacquetShalikaAlphabet` when $k \ne 0$. -/
theorem selfConjLogCoeff_jacquetShalikaAlphabet_of_ne_zero {q : ℝ} (hq : 0 < q) (t : ℝ) {n : ℕ}
    (α : Fin n → ℂ) {k : ℕ} (hk : k ≠ 0) :
    selfConjLogCoeff (jacquetShalikaAlphabet q t α) k =
      ‖powerSum α k +
          ((q : ℂ) ^ (Complex.I * ((k : ℂ) * (t : ℂ))) +
            (q : ℂ) ^ (-Complex.I * ((k : ℂ) * (t : ℂ))))‖ ^ 2 / (k : ℝ) := by
  rw [selfConjLogCoeff_of_ne_zero _ hk, powerSum_jacquetShalikaAlphabet hq t α k]

/-- Nonnegativity of every self-conjugate logarithmic Euler coefficient of
`jacquetShalikaAlphabet`. -/
theorem selfConjLogCoeff_jacquetShalikaAlphabet_nonneg (q : ℝ) (t : ℝ) {n : ℕ} (α : Fin n → ℂ)
    (k : ℕ) :
    0 ≤ selfConjLogCoeff (jacquetShalikaAlphabet q t α) k :=
  selfConjLogCoeff_nonneg _ k

/-- Power-sum formula for `twistedPairAlphabet`:
$P_k(\mathcal{A}_{\mathrm{tw}}(q, t, \alpha, \beta)) = P_k(\alpha) q^{-ikt} + P_k(\beta)$. -/
theorem powerSum_twistedPairAlphabet {q : ℝ} (hq : 0 < q) (t : ℝ) {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    powerSum (twistedPairAlphabet q t α β) k =
      powerSum α k * (q : ℂ) ^ (-Complex.I * ((k : ℂ) * (t : ℂ))) + powerSum β k := by
  rw [twistedPairAlphabet_def, powerSum_sumCases, powerSum_def]
  simp_rw [mul_pow]
  rw [← Finset.sum_mul, ← powerSum_def, ofReal_cpow_neg_I_mul_pow hq t k]

/-- Explicit formula for the $k$-th self-conjugate logarithmic Euler coefficient of
`twistedPairAlphabet` when $k \ne 0$. -/
theorem selfConjLogCoeff_twistedPairAlphabet_of_ne_zero {q : ℝ} (hq : 0 < q) (t : ℝ) {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) {k : ℕ} (hk : k ≠ 0) :
    selfConjLogCoeff (twistedPairAlphabet q t α β) k =
      ‖powerSum α k * (q : ℂ) ^ (-Complex.I * ((k : ℂ) * (t : ℂ))) + powerSum β k‖ ^ 2 /
        (k : ℝ) := by
  rw [selfConjLogCoeff_of_ne_zero _ hk, powerSum_twistedPairAlphabet hq t α β k]

/-- Nonnegativity of every self-conjugate logarithmic Euler coefficient of `twistedPairAlphabet`. -/
theorem selfConjLogCoeff_twistedPairAlphabet_nonneg (q : ℝ) (t : ℝ) {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    0 ≤ selfConjLogCoeff (twistedPairAlphabet q t α β) k :=
  selfConjLogCoeff_nonneg _ k

end IsobaricAlphabets

/-! ### 3. Formal Exponential Positivity and Self-Conjugate Rational Euler Factors -/

section FormalExponential

/-- Constant coefficient of `(PowerSeries.exp ℝ).subst f` equals $1$ when `constantCoeff f = 0`. -/
theorem constantCoeff_subst_exp_of_constantCoeff_eq_zero {f : PowerSeries ℝ}
    (hf₀ : PowerSeries.constantCoeff f = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst f) = 1 := by
  have hmv : MvPowerSeries.constantCoeff f = 0 := hf₀
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hmv]
  simp

private lemma coeff_pow_nonneg_of_coeff_nonneg {f : PowerSeries ℝ}
    (hf : ∀ k : ℕ, 0 ≤ PowerSeries.coeff k f) :
    ∀ (d m : ℕ), 0 ≤ PowerSeries.coeff m (f ^ d)
  | 0, m => by
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | d + 1, m => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    exact mul_nonneg (coeff_pow_nonneg_of_coeff_nonneg hf d p.1) (hf p.2)

/-- Formal exponential preservation of nonnegativity: if $f \in \mathbb{R}\llbracket X \rrbracket$
has constant coefficient $0$ and nonnegative coefficients, then every coefficient of
`(PowerSeries.exp ℝ).subst f` is nonnegative. -/
theorem coeff_subst_exp_nonneg {f : PowerSeries ℝ}
    (hf₀ : PowerSeries.constantCoeff f = 0) (hf : ∀ k : ℕ, 0 ≤ PowerSeries.coeff k f) (m : ℕ) :
    0 ≤ PowerSeries.coeff m ((PowerSeries.exp ℝ).subst f) := by
  have hsub : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf₀
  rw [PowerSeries.coeff_subst' hsub]
  have hfin := PowerSeries.coeff_subst_finite' hsub (PowerSeries.exp ℝ) m
  rw [finsum_eq_sum _ hfin]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [smul_eq_mul, PowerSeries.coeff_exp, eq_ratCast]
  refine mul_nonneg ?_ (coeff_pow_nonneg_of_coeff_nonneg hf d m)
  positivity

private lemma eq_of_derivative_eq_mul_of_field {K : Type*} [Field K] [CharZero K]
    {u₁ u₂ w : PowerSeries K} (hu₂ : PowerSeries.constantCoeff u₂ ≠ 0)
    (hd₁ : PowerSeries.derivative u₁ = u₁ * w)
    (hd₂ : PowerSeries.derivative u₂ = u₂ * w)
    (hc : PowerSeries.constantCoeff u₁ = PowerSeries.constantCoeff u₂) :
    u₁ = u₂ := by
  have hrat : HasUniqueDiv K := HasUniqueDiv.of_module_rat K
  have hmul : u₁ * u₂⁻¹ = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, PowerSeries.derivative_inv', hd₁, hd₂, PowerSeries.derivative_one]
      simp only [smul_eq_mul]
      calc
        u₁ * (-u₂⁻¹ ^ 2 * (u₂ * w)) + u₂⁻¹ * (u₁ * w)
          = u₁ * w * u₂⁻¹ * (1 - u₂ * u₂⁻¹) := by ring
        _ = 0 := by rw [PowerSeries.mul_inv_cancel u₂ hu₂, sub_self, mul_zero]
    · rw [map_mul, PowerSeries.constantCoeff_inv, hc, map_one, mul_inv_cancel₀ hu₂]
  calc
    u₁ = u₁ * (u₂⁻¹ * u₂) := by rw [PowerSeries.inv_mul_cancel u₂ hu₂, mul_one]
    _ = (u₁ * u₂⁻¹) * u₂ := by ring
    _ = u₂ := by rw [hmul, one_mul]

/-- Formal exponential of a sum: `(exp K).subst (f + g) = (exp K).subst f * (exp K).subst g` over
any field $K$ of characteristic zero whenever `constantCoeff f = 0` and `constantCoeff g = 0`. -/
theorem exp_subst_add_eq_mul {K : Type*} [Field K] [CharZero K] {f g : PowerSeries K}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp K).subst (f + g) =
      (PowerSeries.exp K).subst f * (PowerSeries.exp K).subst g := by
  have hsf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  have hsg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hsfg : PowerSeries.HasSubst (f + g) := hsf.add hsg
  have hcf : PowerSeries.constantCoeff ((PowerSeries.exp K).subst f) = 1 := by
    have hmv : MvPowerSeries.constantCoeff f = 0 := hf
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hmv]
    simp
  have hcg : PowerSeries.constantCoeff ((PowerSeries.exp K).subst g) = 1 := by
    have hmv : MvPowerSeries.constantCoeff g = 0 := hg
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hmv]
    simp
  have hcfg : PowerSeries.constantCoeff ((PowerSeries.exp K).subst (f + g)) = 1 := by
    have hmv : MvPowerSeries.constantCoeff (f + g) = 0 := by
      rw [← PowerSeries.constantCoeff_eq, map_add, hf, hg, add_zero]
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hmv]
    simp
  have hcprod :
      PowerSeries.constantCoeff
        ((PowerSeries.exp K).subst f * (PowerSeries.exp K).subst g) = 1 := by
    rw [map_mul, hcf, hcg, mul_one]
  have hcne :
      PowerSeries.constantCoeff
        ((PowerSeries.exp K).subst f * (PowerSeries.exp K).subst g) ≠ 0 := by
    rw [hcprod]
    exact one_ne_zero
  refine eq_of_derivative_eq_mul_of_field (w := PowerSeries.derivative f + PowerSeries.derivative g)
    hcne ?_ ?_ (hcfg.trans hcprod.symm)
  · rw [PowerSeries.derivative_subst hsfg, PowerSeries.derivative_exp, map_add]
  · rw [Derivation.leibniz, PowerSeries.derivative_subst hsf, PowerSeries.derivative_subst hsg,
      PowerSeries.derivative_exp]
    simp only [smul_eq_mul]
    ring

private noncomputable def negLogOneSubLinear (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else c ^ k / (k : ℂ)

private lemma constantCoeff_negLogOneSubLinear (c : ℂ) :
    PowerSeries.constantCoeff (negLogOneSubLinear c) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, negLogOneSubLinear, PowerSeries.coeff_mk]
  simp

private lemma derivative_negLogOneSubLinear (c : ℂ) :
    PowerSeries.derivative (negLogOneSubLinear c) =
      PowerSeries.C c * PowerSeries.mk (fun m ↦ c ^ m) := by
  ext m
  rw [PowerSeries.coeff_derivative, negLogOneSubLinear, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hm, pow_succ']

private lemma mk_pow_mul_one_sub_C_mul_X (c : ℂ) :
    (PowerSeries.mk fun m ↦ c ^ m) * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale c) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
  simpa [PowerSeries.rescale_mk, PowerSeries.rescale_X] using h

private lemma subst_exp_negLogOneSubLinear_mul (c : ℂ) :
    (PowerSeries.exp ℂ).subst (negLogOneSubLinear c) * (1 - PowerSeries.C c * PowerSeries.X) =
      1 := by
  have hrat : HasUniqueDiv ℂ := HasUniqueDiv.of_module_rat ℂ
  have hcc : PowerSeries.constantCoeff (negLogOneSubLinear c) = 0 :=
    constantCoeff_negLogOneSubLinear c
  have hsub : PowerSeries.HasSubst (negLogOneSubLinear c) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hcc
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp,
      derivative_negLogOneSubLinear, map_sub, PowerSeries.derivative_one,
      Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, zero_sub]
    calc
      (PowerSeries.exp ℂ).subst (negLogOneSubLinear c) * -(PowerSeries.C c) +
          (1 - PowerSeries.C c * PowerSeries.X) *
            ((PowerSeries.exp ℂ).subst (negLogOneSubLinear c) *
              (PowerSeries.C c * PowerSeries.mk fun m ↦ c ^ m))
        = (PowerSeries.exp ℂ).subst (negLogOneSubLinear c) * PowerSeries.C c *
            ((PowerSeries.mk fun m ↦ c ^ m) * (1 - PowerSeries.C c * PowerSeries.X) - 1) := by ring
      _ = 0 := by rw [mk_pow_mul_one_sub_C_mul_X c, sub_self, mul_zero]
  · have hmv : MvPowerSeries.constantCoeff (negLogOneSubLinear c) = 0 := hcc
    rw [map_mul, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hmv]
    simp

private lemma subst_exp_finset_sum {K α : Type*} [Field K] [CharZero K] (s : Finset α)
    (F : α → PowerSeries K) (hF : ∀ a ∈ s, PowerSeries.constantCoeff (F a) = 0) :
    (PowerSeries.exp K).subst (∑ a ∈ s, F a) = ∏ a ∈ s, (PowerSeries.exp K).subst (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext m
    rw [Finset.sum_empty, Finset.prod_empty,
      PowerSeries.coeff_subst' PowerSeries.HasSubst.zero', PowerSeries.coeff_one]
    cases m with
    | zero =>
      simp only [↓reduceIte]
      rw [finsum_eq_single _ 0]
      · simp
      · intro d hd
        simp [zero_pow hd]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      cases d with
      | zero => simp
      | succ d => simp [zero_pow (Nat.succ_ne_zero d)]
  | insert a s ha ih =>
    have ha0 : PowerSeries.constantCoeff (F a) = 0 := hF a (Finset.mem_insert_self a s)
    have hs0 : PowerSeries.constantCoeff (∑ b ∈ s, F b) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, exp_subst_add_eq_mul ha0 hs0,
      ih (fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))]

/-- Formal self-conjugate logarithmic Euler series $\sum_{k \ge 0} c_k^{\mathrm{log}}(\gamma) X^k$
in $\mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def selfConjLogSeries {ι : Type*} [Fintype ι] (γ : ι → ℂ) : PowerSeries ℝ :=
  PowerSeries.mk (selfConjLogCoeff γ)

/-- Unfolding formula for `selfConjLogSeries`. -/
lemma selfConjLogSeries_def {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    selfConjLogSeries γ = PowerSeries.mk (selfConjLogCoeff γ) :=
  rfl

/-- `selfConjLogSeries` has constant coefficient $0$. -/
@[simp]
lemma constantCoeff_selfConjLogSeries {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    PowerSeries.constantCoeff (selfConjLogSeries γ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, selfConjLogSeries_def, PowerSeries.coeff_mk,
    selfConjLogCoeff_zero]

/-- Coefficient formula for `selfConjLogSeries`. -/
lemma coeff_selfConjLogSeries {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) :
    PowerSeries.coeff k (selfConjLogSeries γ) = selfConjLogCoeff γ k := by
  rw [selfConjLogSeries_def, PowerSeries.coeff_mk]

/-- Every coefficient of `selfConjLogSeries` is nonnegative. -/
theorem coeff_selfConjLogSeries_nonneg {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (selfConjLogSeries γ) := by
  rw [coeff_selfConjLogSeries]
  exact selfConjLogCoeff_nonneg γ k

/-- Formal self-conjugate Euler power series $\exp(L_\gamma(X))$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def selfConjEulerSeries {ι : Type*} [Fintype ι] (γ : ι → ℂ) : PowerSeries ℝ :=
  (PowerSeries.exp ℝ).subst (selfConjLogSeries γ)

/-- Unfolding formula for `selfConjEulerSeries`. -/
lemma selfConjEulerSeries_def {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    selfConjEulerSeries γ = (PowerSeries.exp ℝ).subst (selfConjLogSeries γ) :=
  rfl

/-- `selfConjEulerSeries` has constant coefficient $1$. -/
@[simp]
lemma constantCoeff_selfConjEulerSeries {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    PowerSeries.constantCoeff (selfConjEulerSeries γ) = 1 :=
  constantCoeff_subst_exp_of_constantCoeff_eq_zero (constantCoeff_selfConjLogSeries γ)

/-- Every coefficient of `selfConjEulerSeries` is nonnegative. -/
theorem coeff_selfConjEulerSeries_nonneg {ι : Type*} [Fintype ι] (γ : ι → ℂ) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (selfConjEulerSeries γ) :=
  coeff_subst_exp_nonneg (constantCoeff_selfConjLogSeries γ) (coeff_selfConjLogSeries_nonneg γ) m

/-- Formal self-conjugate local Euler denominator
$\prod_{a, b} (1 - \gamma(a)\overline{\gamma(b)} X)$ in $\mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def selfConjLocalDenom {ι : Type*} [Fintype ι] (γ : ι → ℂ) : PowerSeries ℂ :=
  ∏ a : ι, ∏ b : ι, (1 - PowerSeries.C (γ a * star (γ b)) * PowerSeries.X)

/-- Unfolding formula for `selfConjLocalDenom`. -/
lemma selfConjLocalDenom_def {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    selfConjLocalDenom γ =
      ∏ a : ι, ∏ b : ι, (1 - PowerSeries.C (γ a * star (γ b)) * PowerSeries.X) :=
  rfl

/-- `selfConjLocalDenom` has constant coefficient $1$. -/
@[simp]
lemma constantCoeff_selfConjLocalDenom {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    PowerSeries.constantCoeff (selfConjLocalDenom γ) = 1 := by
  rw [selfConjLocalDenom_def, map_prod]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun b _ ↦ ?_
  simp

private lemma map_selfConjLogSeries_eq_sum {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    PowerSeries.map Complex.ofRealHom (selfConjLogSeries γ) =
      ∑ p : ι × ι, negLogOneSubLinear (γ p.1 * star (γ p.2)) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_selfConjLogSeries, map_sum]
  by_cases hk : k = 0
  · subst hk
    simp [negLogOneSubLinear]
  · simp only [negLogOneSubLinear, PowerSeries.coeff_mk, hk, ↓reduceIte]
    rw [← Finset.sum_div, ← ofReal_selfConjLogCoeff_of_ne_zero γ hk]
    rfl

/-- Formal reciprocal identity: `map Complex.ofRealHom (selfConjEulerSeries γ)` multiplied by
`selfConjLocalDenom γ` equals $1$ in $\mathbb{C}\llbracket X \rrbracket$. -/
theorem map_selfConjEulerSeries_mul_denom {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    PowerSeries.map Complex.ofRealHom (selfConjEulerSeries γ) * selfConjLocalDenom γ = 1 := by
  have hsub : PowerSeries.HasSubst (selfConjLogSeries γ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_selfConjLogSeries γ)
  have hmveq :
      MvPowerSeries.map Complex.ofRealHom (selfConjLogSeries γ) =
        PowerSeries.map Complex.ofRealHom (selfConjLogSeries γ) := by
    ext k
    rw [← PowerSeries.coeff_coeToMvPowerSeries, MvPowerSeries.coeff_map,
      PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_map]
  have hmap :
      PowerSeries.map Complex.ofRealHom (selfConjEulerSeries γ) =
        (PowerSeries.exp ℂ).subst (PowerSeries.map Complex.ofRealHom (selfConjLogSeries γ)) := by
    rw [selfConjEulerSeries_def]
    have hm := PowerSeries.map_subst hsub (h := Complex.ofRealHom) (PowerSeries.exp ℝ)
    have hm' :
        PowerSeries.map Complex.ofRealHom ((PowerSeries.exp ℝ).subst (selfConjLogSeries γ)) =
          (PowerSeries.exp ℂ).subst
            (MvPowerSeries.map Complex.ofRealHom (selfConjLogSeries γ)) := by
      ext k
      rw [PowerSeries.coeff_map, ← PowerSeries.coeff_coeToMvPowerSeries,
        ← MvPowerSeries.coeff_map, hm, PowerSeries.map_exp]
      rfl
    rw [hm', hmveq]
  rw [hmap, map_selfConjLogSeries_eq_sum]
  rw [subst_exp_finset_sum Finset.univ _ (fun p _ ↦ constantCoeff_negLogOneSubLinear _)]
  rw [Fintype.prod_prod_type, selfConjLocalDenom_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun b _ ↦ subst_exp_negLogOneSubLinear_mul (γ a * star (γ b))

/-- The formal exponential series `selfConjEulerSeries γ` embedded into
$\mathbb{C}\llbracket X \rrbracket$ equals the inverse of the local Euler denominator
$\prod_{a, b} (1 - \gamma(a)\overline{\gamma(b)} X)$. -/
theorem map_selfConjEulerSeries_eq_inv {ι : Type*} [Fintype ι] (γ : ι → ℂ) :
    PowerSeries.map Complex.ofRealHom (selfConjEulerSeries γ) =
      (∏ a : ι, ∏ b : ι, (1 - PowerSeries.C (γ a * star (γ b)) * PowerSeries.X))⁻¹ := by
  rw [← selfConjLocalDenom_def]
  have hne : PowerSeries.constantCoeff (selfConjLocalDenom γ) ≠ 0 := by
    rw [constantCoeff_selfConjLocalDenom]
    exact one_ne_zero
  exact (PowerSeries.eq_inv_iff_mul_eq_one hne).mpr (map_selfConjEulerSeries_mul_denom γ)

/-- Every coefficient of $(\prod_{a, b} (1 - \gamma(a)\overline{\gamma(b)} X))^{-1}$ in
$\mathbb{C}\llbracket X \rrbracket$ equals the real coefficient of `selfConjEulerSeries γ`. -/
theorem coeff_inv_selfConjLocalDenom {ι : Type*} [Fintype ι] (γ : ι → ℂ) (m : ℕ) :
    PowerSeries.coeff m
        ((∏ a : ι, ∏ b : ι, (1 - PowerSeries.C (γ a * star (γ b)) * PowerSeries.X))⁻¹) =
      ((PowerSeries.coeff m (selfConjEulerSeries γ) : ℝ) : ℂ) := by
  rw [← map_selfConjEulerSeries_eq_inv, PowerSeries.coeff_map]
  rfl

/-- Nonnegativity in `ComplexOrder` of every formal power-series coefficient of
$(\prod_{a, b} (1 - \gamma(a)\overline{\gamma(b)} X))^{-1}$. -/
theorem coeff_inv_selfConjLocalDenom_nonneg {ι : Type*} [Fintype ι] (γ : ι → ℂ) (m : ℕ) :
    0 ≤ PowerSeries.coeff m
      ((∏ a : ι, ∏ b : ι, (1 - PowerSeries.C (γ a * star (γ b)) * PowerSeries.X))⁻¹) := by
  rw [coeff_inv_selfConjLocalDenom, Complex.zero_le_real]
  exact coeff_selfConjEulerSeries_nonneg γ m

end FormalExponential

/-! ### 4. Analytic Local Logarithmic Euler Identity and Global Multiplicative Positivity -/

section AnalyticLocalEuler

private lemma norm_mul_star_mul_ofReal_lt_one {ι : Type*} (γ : ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hγ : ∀ a : ι, ‖γ a‖ * Real.sqrt r < 1) (a b : ι) :
    ‖γ a * star (γ b) * (r : ℂ)‖ < 1 := by
  rw [norm_mul, norm_mul, norm_star, Complex.norm_of_nonneg hr, ← Real.mul_self_sqrt hr]
  have h1 : ‖γ a‖ * Real.sqrt r < 1 := hγ a
  have h2 : ‖γ b‖ * Real.sqrt r < 1 := hγ b
  have hnn1 : 0 ≤ ‖γ a‖ * Real.sqrt r := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg r)
  calc
    ‖γ a‖ * ‖γ b‖ * (Real.sqrt r * Real.sqrt r)
      = (‖γ a‖ * Real.sqrt r) * (‖γ b‖ * Real.sqrt r) := by ring
    _ < 1 * 1 := mul_lt_mul'' h1 h2 hnn1 (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg r))
    _ = 1 := mul_one 1

/-- Analytic local logarithmic Euler Taylor expansion: for $r \ge 0$ with
$\|\gamma(a)\|\sqrt{r} < 1$ for all $a$, the series $\sum_{k \ge 0} c_k^{\mathrm{log}}(\gamma) r^k$
sums in $\mathbb{C}$ to $\sum_{(a, b)} -\log(1 - \gamma(a)\overline{\gamma(b)} r)$. -/
theorem hasSum_selfConjLogCoeff_mul_pow {ι : Type*} [Fintype ι] (γ : ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hγ : ∀ a : ι, ‖γ a‖ * Real.sqrt r < 1) :
    HasSum (fun k : ℕ ↦ (selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k)
      (∑ p : ι × ι, -Complex.log (1 - γ p.1 * star (γ p.2) * (r : ℂ))) := by
  have hterm : ∀ p ∈ (Finset.univ : Finset (ι × ι)),
      HasSum (fun k : ℕ ↦ (γ p.1 * star (γ p.2) * (r : ℂ)) ^ k / (k : ℂ))
        (-Complex.log (1 - γ p.1 * star (γ p.2) * (r : ℂ))) := by
    intro p _
    exact Complex.hasSum_taylorSeries_neg_log (norm_mul_star_mul_ofReal_lt_one γ hr hγ p.1 p.2)
  refine (hasSum_sum hterm).congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    simp
  · have hterm_eq : ∀ p : ι × ι,
        (γ p.1 * star (γ p.2) * (r : ℂ)) ^ k / (k : ℂ) =
          ((γ p.1 * star (γ p.2)) ^ k / (k : ℂ)) * (r : ℂ) ^ k := fun p ↦ by
      rw [mul_pow, mul_div_right_comm]
    simp_rw [hterm_eq]
    rw [← Finset.sum_mul, ← Finset.sum_div, ← ofReal_selfConjLogCoeff_of_ne_zero γ hk]

/-- Absolute convergence of the local logarithmic Euler series
$\sum_{k \ge 0} c_k^{\mathrm{log}}(\gamma) r^k$ when $r \ge 0$ and $\|\gamma(a)\|\sqrt{r} < 1$. -/
theorem summable_norm_selfConjLogCoeff_mul_pow {ι : Type*} [Fintype ι] (γ : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hγ : ∀ a : ι, ‖γ a‖ * Real.sqrt r < 1) :
    Summable fun k : ℕ ↦ ‖(selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k‖ := by
  have hsum := (hasSum_selfConjLogCoeff_mul_pow γ hr hγ).summable
  have hre : Summable fun k : ℕ ↦ ((selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k).re :=
    Complex.reCLM.summable hsum
  refine hre.congr fun k ↦ ?_
  have hnn : 0 ≤ selfConjLogCoeff γ k * r ^ k :=
    mul_nonneg (selfConjLogCoeff_nonneg γ k) (pow_nonneg hr k)
  have heq :
      (selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k = ((selfConjLogCoeff γ k * r ^ k : ℝ) : ℂ) := by
    simp
  rw [heq, Complex.ofReal_re, Complex.norm_of_nonneg hnn]

/-- The sum $\sum_{k \ge 0} c_k^{\mathrm{log}}(\gamma) r^k$ is real and nonnegative in
`ComplexOrder` when $r \ge 0$ and $\|\gamma(a)\|\sqrt{r} < 1$. -/
theorem tsum_selfConjLogCoeff_mul_pow_nonneg {ι : Type*} [Fintype ι] (γ : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) :
    0 ≤ ∑' k : ℕ, (selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k := by
  refine tsum_nonneg fun k ↦ ?_
  have hnn : 0 ≤ selfConjLogCoeff γ k * r ^ k :=
    mul_nonneg (selfConjLogCoeff_nonneg γ k) (pow_nonneg hr k)
  have heq :
      (selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k = ((selfConjLogCoeff γ k * r ^ k : ℝ) : ℂ) := by
    simp
  rw [heq, Complex.zero_le_real]
  exact hnn

/-- Analytic local Euler identity: exponentiating $\sum_{k \ge 0} c_k^{\mathrm{log}}(\gamma) r^k$
recovers $(\prod_{a, b} (1 - \gamma(a)\overline{\gamma(b)} r))^{-1}$ whenever $r \ge 0$ and
$\|\gamma(a)\|\sqrt{r} < 1$ for all $a$. -/
theorem exp_tsum_selfConjLogCoeff_eq_inv_prod {ι : Type*} [Fintype ι] (γ : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hγ : ∀ a : ι, ‖γ a‖ * Real.sqrt r < 1) :
    Complex.exp (∑' k : ℕ, (selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k) =
      (∏ a : ι, ∏ b : ι, (1 - γ a * star (γ b) * (r : ℂ)))⁻¹ := by
  rw [(hasSum_selfConjLogCoeff_mul_pow γ hr hγ).tsum_eq, Complex.exp_sum]
  have hprod :
      (∏ x : ι × ι, Complex.exp (-Complex.log (1 - γ x.1 * star (γ x.2) * (r : ℂ)))) =
        ∏ x : ι × ι, (1 - γ x.1 * star (γ x.2) * (r : ℂ))⁻¹ := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hlt : ‖γ p.1 * star (γ p.2) * (r : ℂ)‖ < 1 :=
      norm_mul_star_mul_ofReal_lt_one γ hr hγ p.1 p.2
    have hne : 1 - γ p.1 * star (γ p.2) * (r : ℂ) ≠ 0 := by
      intro h0
      have h1 : γ p.1 * star (γ p.2) * (r : ℂ) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    rw [Complex.exp_neg, Complex.exp_log hne]
  rw [hprod, Finset.prod_inv_distrib, Fintype.prod_prod_type]

/-- Real lower bound $\ge 1$ in `ComplexOrder` on the convergent self-conjugate local factor at
$r \ge 0$ when $\|\gamma(a)\|\sqrt{r} < 1$ for all $a$. -/
theorem one_le_inv_prod_selfConj_of_sqrt_lt_one {ι : Type*} [Fintype ι] (γ : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hγ : ∀ a : ι, ‖γ a‖ * Real.sqrt r < 1) :
    (1 : ℂ) ≤ (∏ a : ι, ∏ b : ι, (1 - γ a * star (γ b) * (r : ℂ)))⁻¹ := by
  rw [← exp_tsum_selfConjLogCoeff_eq_inv_prod γ hr hγ]
  have hnn := tsum_selfConjLogCoeff_mul_pow_nonneg γ hr
  have hre_eq :
      (∑' k : ℕ, (selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k) =
        (((∑' k : ℕ, (selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k).re : ℝ) : ℂ) :=
    Complex.eq_re_of_ofReal_le hnn
  have hre_nn : 0 ≤ (∑' k : ℕ, (selfConjLogCoeff γ k : ℂ) * (r : ℂ) ^ k).re :=
    (Complex.nonneg_iff.mp hnn).1
  rw [hre_eq, ← Complex.ofReal_exp]
  exact_mod_cast Real.one_le_exp hre_nn

private lemma sqrt_rpow_neg_eq {q : ℝ} (hq : 0 < q) (σ : ℝ) :
    Real.sqrt (q ^ (-σ)) = q ^ (-σ / 2) := by
  have hpos : 0 ≤ q ^ (-σ / 2) := Real.rpow_nonneg hq.le (-σ / 2)
  have hsq : (q ^ (-σ / 2)) ^ 2 = q ^ (-σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    ring
  rw [← hsq, Real.sqrt_sq hpos]

/-- At any real $\sigma$ with $q > 1$ and $\|\gamma(a)\| q^{-\sigma / 2} < 1$ for all $a$, the
local self-conjugate Euler factor
$(\prod_{a, b} (1 - \gamma(a)\overline{\gamma(b)} q^{-\sigma}))^{-1}$ is real and $\ge 1$ in
`ComplexOrder`. -/
theorem one_le_inv_prod_selfConj_cpow {ι : Type*} [Fintype ι] (γ : ι → ℂ) {q : ℝ} (hq : 1 < q)
    {σ : ℝ} (hγ : ∀ a : ι, ‖γ a‖ * q ^ (-σ / 2) < 1) :
    (1 : ℂ) ≤ (∏ a : ι, ∏ b : ι, (1 - γ a * star (γ b) * (q : ℂ) ^ (-(σ : ℂ))))⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr : 0 ≤ q ^ (-σ) := Real.rpow_nonneg hq0.le (-σ)
  have hγ' : ∀ a : ι, ‖γ a‖ * Real.sqrt (q ^ (-σ)) < 1 := by
    intro a
    rw [sqrt_rpow_neg_eq hq0 σ]
    exact hγ a
  have hcpow : ((q ^ (-σ) : ℝ) : ℂ) = (q : ℂ) ^ (-(σ : ℂ)) := by
    rw [Complex.ofReal_cpow hq0.le (-σ), Complex.ofReal_neg]
  simpa only [hcpow] using one_le_inv_prod_selfConj_of_sqrt_lt_one γ hr hγ'

/-- At any real $\sigma$ with $q > 1$ and $\|\gamma(a)\| q^{-\sigma / 2} < 1$ for all $a$, the
local self-conjugate Euler factor has zero imaginary part. -/
theorem im_inv_prod_selfConj_cpow_eq_zero {ι : Type*} [Fintype ι] (γ : ι → ℂ) {q : ℝ} (hq : 1 < q)
    {σ : ℝ} (hγ : ∀ a : ι, ‖γ a‖ * q ^ (-σ / 2) < 1) :
    ((∏ a : ι, ∏ b : ι, (1 - γ a * star (γ b) * (q : ℂ) ^ (-(σ : ℂ))))⁻¹).im = 0 := by
  have hle := one_le_inv_prod_selfConj_cpow γ hq hγ
  exact (Complex.le_def.mp hle).2.symm

/-- At any real $\sigma$ with $q > 1$ and $\|\gamma(a)\| q^{-\sigma / 2} < 1$ for all $a$, the
local self-conjugate Euler factor has real part $\ge 1$. -/
theorem one_le_re_inv_prod_selfConj_cpow {ι : Type*} [Fintype ι] (γ : ι → ℂ) {q : ℝ} (hq : 1 < q)
    {σ : ℝ} (hγ : ∀ a : ι, ‖γ a‖ * q ^ (-σ / 2) < 1) :
    1 ≤ ((∏ a : ι, ∏ b : ι, (1 - γ a * star (γ b) * (q : ℂ) ^ (-(σ : ℂ))))⁻¹).re := by
  have hle := one_le_inv_prod_selfConj_cpow γ hq hγ
  simpa using (Complex.le_def.mp hle).1

end AnalyticLocalEuler

section GlobalDirichlet

/-- Global unramified self-conjugate Dirichlet arithmetic function attached to a finite set $S$ of
excluded places and a family of finite local Satake alphabets $\gamma_p : \iota_p \to \mathbb{C}$,
mapping $0 \mapsto 0$ and $n \ge 1$ to $\prod_{p \in n.\mathrm{primeFactors}} c_p(v_p(n))$ with
$c_p(m) = 0$ for $p \in S$ and $c_p(m) = [X^m] E_{\gamma_p}(X)$ for $p \notin S$. -/
noncomputable def selfConjDirichletArith {ι : ℕ → Type*} [∀ p, Fintype (ι p)]
    (S : Finset ℕ) (γ : (p : ℕ) → ι p → ℂ) : ArithmeticFunction ℂ where
  toFun n :=
    if n = 0 then 0
    else
      ∏ p ∈ n.primeFactors,
        if p ∈ S then (0 : ℂ)
        else ((PowerSeries.coeff (n.factorization p) (selfConjEulerSeries (γ p)) : ℝ) : ℂ)
  map_zero' := by simp

/-- Evaluation formula for `selfConjDirichletArith`. -/
lemma selfConjDirichletArith_def {ι : ℕ → Type*} [∀ p, Fintype (ι p)]
    (S : Finset ℕ) (γ : (p : ℕ) → ι p → ℂ) (n : ℕ) :
    selfConjDirichletArith S γ n =
      if n = 0 then 0
      else
        ∏ p ∈ n.primeFactors,
          if p ∈ S then (0 : ℂ)
          else ((PowerSeries.coeff (n.factorization p) (selfConjEulerSeries (γ p)) : ℝ) : ℂ) :=
  rfl

/-- `selfConjDirichletArith S γ` evaluates to $1$ at $n = 1$. -/
@[simp]
lemma selfConjDirichletArith_apply_one {ι : ℕ → Type*} [∀ p, Fintype (ι p)]
    (S : Finset ℕ) (γ : (p : ℕ) → ι p → ℂ) :
    selfConjDirichletArith S γ 1 = 1 := by
  simp [selfConjDirichletArith_def]

/-- `selfConjDirichletArith S γ` is a multiplicative arithmetic function. -/
theorem isMultiplicative_selfConjDirichletArith {ι : ℕ → Type*} [∀ p, Fintype (ι p)]
    (S : Finset ℕ) (γ : (p : ℕ) → ι p → ℂ) :
    ArithmeticFunction.IsMultiplicative (selfConjDirichletArith S γ) := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨selfConjDirichletArith_apply_one S γ, fun {m n} hm hn hmn ↦ ?_⟩
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  rw [selfConjDirichletArith_def, selfConjDirichletArith_def, selfConjDirichletArith_def]
  simp only [hm, hn, hmn0, ↓reduceIte]
  rw [Nat.Coprime.primeFactors_mul hmn, Finset.prod_union hmn.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpn : p ∉ n.primeFactors := Finset.disjoint_left.mp hmn.disjoint_primeFactors hp
    have hfn : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpn
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfn, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpm : p ∉ m.primeFactors := Finset.disjoint_right.mp hmn.disjoint_primeFactors hp
    have hfm : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpm
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfm, zero_add]

/-- Pointwise nonnegativity of `selfConjDirichletArith S γ` in `ComplexOrder` (`im = 0` and
`0 ≤ re`). -/
theorem selfConjDirichletArith_nonneg {ι : ℕ → Type*} [∀ p, Fintype (ι p)]
    (S : Finset ℕ) (γ : (p : ℕ) → ι p → ℂ) (n : ℕ) :
    0 ≤ selfConjDirichletArith S γ n := by
  rw [selfConjDirichletArith_def]
  split_ifs with hn
  · exact le_rfl
  · refine Finset.prod_nonneg fun p _ ↦ ?_
    split_ifs
    · exact le_rfl
    · rw [Complex.zero_le_real]
      exact coeff_selfConjEulerSeries_nonneg (γ p) (n.factorization p)

/-- Strict positivity `0 < selfConjDirichletArith S γ 1` in `ComplexOrder`. -/
theorem selfConjDirichletArith_apply_one_pos {ι : ℕ → Type*} [∀ p, Fintype (ι p)]
    (S : Finset ℕ) (γ : (p : ℕ) → ι p → ℂ) :
    0 < selfConjDirichletArith S γ 1 := by
  rw [selfConjDirichletArith_apply_one]
  exact zero_lt_one

/-- Vanishing of `selfConjDirichletArith S γ n` whenever $n$ is divisible by an excluded prime
$p \in S$. -/
theorem selfConjDirichletArith_eq_zero_of_dvd {ι : ℕ → Type*} [∀ p, Fintype (ι p)]
    (S : Finset ℕ) (γ : (p : ℕ) → ι p → ℂ) {p n : ℕ} (hp : p.Prime) (hpS : p ∈ S)
    (hdvd : p ∣ n) :
    selfConjDirichletArith S γ n = 0 := by
  rw [selfConjDirichletArith_def]
  split_ifs with hn
  · rfl
  · refine Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩) ?_
    simp [hpS]

/-- At a prime power $p^m$ for an unramified prime $p \notin S$, `selfConjDirichletArith S γ (p^m)`
equals the $m$-th coefficient of $(\prod_{a, b} (1 - \gamma_p(a)\overline{\gamma_p(b)} X))^{-1}$. -/
theorem selfConjDirichletArith_prime_pow {ι : ℕ → Type*} [∀ p, Fintype (ι p)]
    (S : Finset ℕ) (γ : (p : ℕ) → ι p → ℂ) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) (m : ℕ) :
    selfConjDirichletArith S γ (p ^ m) =
      PowerSeries.coeff m
        ((∏ a : ι p, ∏ b : ι p, (1 - PowerSeries.C (γ p a * star (γ p b)) * PowerSeries.X))⁻¹) := by
  rw [coeff_inv_selfConjLocalDenom]
  cases m with
  | zero =>
    rw [pow_zero, selfConjDirichletArith_apply_one, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_selfConjEulerSeries (γ p)]
    simp
  | succ m =>
    have hpm : p ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hp.ne_zero
    rw [selfConjDirichletArith_def]
    simp only [hpm, ↓reduceIte]
    rw [Nat.primeFactors_pow_succ p m, hp.primeFactors, Finset.prod_singleton]
    simp [hpS, hp.factorization_self]

/-- Positivity of the global $L$-series $L(\mathrm{selfConjDirichletArith}\,S\,\gamma, x) > 0$ at
every real $x$ strictly exceeding its abscissa of absolute convergence. -/
theorem LSeries_selfConjDirichletArith_pos {ι : ℕ → Type*} [∀ p, Fintype (ι p)]
    (S : Finset ℕ) (γ : (p : ℕ) → ι p → ℂ) {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv (selfConjDirichletArith S γ) < x) :
    0 < LSeries (selfConjDirichletArith S γ) x :=
  LSeries.positive (selfConjDirichletArith_nonneg S γ) (selfConjDirichletArith_apply_one_pos S γ) hx

end GlobalDirichlet

/-! ### 5. Classical Evaluations and Non-Self-Conjugate Counterexample -/

section ClassicalWitnesses

/-- Concrete evaluation at $q = 2$, $t = 0$, and singleton parameter $\alpha = ![1]$: the first
power sum of `jacquetShalikaAlphabet 2 0 ![1]` equals $3$. -/
theorem powerSum_jacquetShalikaAlphabet_zero_one :
    powerSum (jacquetShalikaAlphabet 2 0 ![(1 : ℂ)]) 1 = 3 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [powerSum_jacquetShalikaAlphabet h2 0 ![(1 : ℂ)] 1, powerSum_one]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Complex.ofReal_zero, mul_zero,
    Complex.cpow_zero]
  norm_num

/-- Concrete evaluation at $q = 2$, $t = 0$, and $\alpha = ![1]$: the first self-conjugate
logarithmic Euler coefficient equals $9$. -/
theorem selfConjLogCoeff_jacquetShalikaAlphabet_zero_one :
    selfConjLogCoeff (jacquetShalikaAlphabet 2 0 ![(1 : ℂ)]) 1 = 9 := by
  rw [selfConjLogCoeff_of_ne_zero _ one_ne_zero, powerSum_jacquetShalikaAlphabet_zero_one]
  norm_num

private lemma ofReal_cpow_I_mul_pi_div_log {q : ℝ} (hq : 1 < q) :
    (q : ℂ) ^ (Complex.I * ((Real.pi / Real.log q : ℝ) : ℂ)) = -1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [Complex.cpow_def_of_ne_zero hqc, ← Complex.ofReal_log hq0.le]
  have hlogc : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog
  have hexp :
      (Real.log q : ℂ) * (Complex.I * ((Real.pi / Real.log q : ℝ) : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hlogc]
  rw [hexp, Complex.exp_pi_mul_I]

/-- Concrete half-period evaluation at $q > 1$, $t = \pi / \log q$, and $\alpha = ![1]$: the first
power sum equals $-1$ even though the self-conjugate logarithmic coefficient is positive. -/
theorem powerSum_jacquetShalikaAlphabet_pi_div_log_one {q : ℝ} (hq : 1 < q) :
    powerSum (jacquetShalikaAlphabet q (Real.pi / Real.log q) ![(1 : ℂ)]) 1 = -1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [powerSum_jacquetShalikaAlphabet hq0 (Real.pi / Real.log q) ![(1 : ℂ)] 1, powerSum_one]
  simp only [Nat.cast_one, one_mul, Fin.sum_univ_one, Matrix.cons_val_zero]
  have hp : (q : ℂ) ^ (Complex.I * ((Real.pi / Real.log q : ℝ) : ℂ)) = -1 :=
    ofReal_cpow_I_mul_pi_div_log hq
  have hn : (q : ℂ) ^ (-Complex.I * ((Real.pi / Real.log q : ℝ) : ℂ)) = -1 := by
    have hneg :
        -Complex.I * ((Real.pi / Real.log q : ℝ) : ℂ) =
          -(Complex.I * ((Real.pi / Real.log q : ℝ) : ℂ)) := by ring
    rw [hneg, Complex.cpow_neg, hp]
    norm_num
  rw [hp, hn]
  norm_num

/-- Concrete half-period evaluation at $q > 1$, $t = \pi / \log q$, and $\alpha = ![1]$: the first
self-conjugate logarithmic Euler coefficient equals $1 > 0$. -/
theorem selfConjLogCoeff_jacquetShalikaAlphabet_pi_div_log_one {q : ℝ} (hq : 1 < q) :
    selfConjLogCoeff (jacquetShalikaAlphabet q (Real.pi / Real.log q) ![(1 : ℂ)]) 1 = 1 := by
  rw [selfConjLogCoeff_of_ne_zero _ one_ne_zero,
    powerSum_jacquetShalikaAlphabet_pi_div_log_one hq]
  norm_num

/-- Bilinear (not necessarily Hermitian) $k$-th logarithmic Euler coefficient attached to a pair
of finite complex alphabets $\gamma : \iota_1 \to \mathbb{C}$ and
$\delta : \iota_2 \to \mathbb{C}$. -/
noncomputable def bilinearLogCoeff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γ : ι₁ → ℂ) (δ : ι₂ → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else (∑ p : ι₁ × ι₂, (γ p.1 * δ p.2) ^ k) / (k : ℂ)

/-- Unfolding formula for `bilinearLogCoeff`. -/
lemma bilinearLogCoeff_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (γ : ι₁ → ℂ) (δ : ι₂ → ℂ) (k : ℕ) :
    bilinearLogCoeff γ δ k =
      if k = 0 then 0 else (∑ p : ι₁ × ι₂, (γ p.1 * δ p.2) ^ k) / (k : ℂ) :=
  rfl

/-- Specializing `bilinearLogCoeff` to the conjugate alphabet $\delta = \bar{\gamma}$ recovers
`selfConjLogCoeff`. -/
theorem bilinearLogCoeff_star {ι : Type*} [Fintype ι] (γ : ι → ℂ) (k : ℕ) :
    bilinearLogCoeff γ (fun b ↦ star (γ b)) k = (selfConjLogCoeff γ k : ℂ) := by
  rw [bilinearLogCoeff_def]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    exact (ofReal_selfConjLogCoeff_of_ne_zero γ hk).symm

/-- Sharpness counterexample: for the non-conjugate pair $\gamma = ![1]$, $\delta = ![-1]$, the
first bilinear logarithmic Euler coefficient equals $-1$. -/
theorem bilinearLogCoeff_one_neg_one :
    bilinearLogCoeff ![(1 : ℂ)] ![(-1 : ℂ)] 1 = -1 := by
  rw [bilinearLogCoeff_def]
  simp

/-- Without conjugate self-duality, `bilinearLogCoeff` fails positivity: at $\gamma = ![1]$ and
$\delta = ![-1]$, the $k = 1$ coefficient is not $\ge 0$ in `ComplexOrder`. -/
theorem not_nonneg_bilinearLogCoeff_one_neg_one :
    ¬ (0 : ℂ) ≤ bilinearLogCoeff ![(1 : ℂ)] ![(-1 : ℂ)] 1 := by
  rw [bilinearLogCoeff_one_neg_one]
  intro h
  have hre := (Complex.le_def.mp h).1
  norm_num at hre

/-- Sharpness counterexample for formal Euler coefficients: at $\gamma = ![1]$ and $\delta = ![-1]$,
the linear coefficient of $(\prod_{a, b} (1 - \gamma(a)\delta(b) X))^{-1} = (1 + X)^{-1}$ equals
$-1$. -/
theorem coeff_one_inv_bilinear_one_neg_one :
    PowerSeries.coeff 1
      ((∏ a : Fin 1, ∏ b : Fin 1,
        (1 - PowerSeries.C ((![(1 : ℂ)] a) * (![(-1 : ℂ)] b)) * PowerSeries.X))⁻¹) = -1 := by
  have hprod :
      (∏ a : Fin 1, ∏ b : Fin 1,
        (1 - PowerSeries.C ((![(1 : ℂ)] a) * (![(-1 : ℂ)] b)) * PowerSeries.X)) =
        1 + PowerSeries.X := by
    simp [sub_eq_add_neg]
  have hinv :
      ((1 + PowerSeries.X : PowerSeries ℂ))⁻¹ = PowerSeries.mk (fun n ↦ (-1 : ℂ) ^ n) := by
    have hne : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℂ) ≠ 0 := by simp
    exact ((PowerSeries.eq_inv_iff_mul_eq_one hne).mpr
      (PowerSeries.mk_neg_one_pow_mul_one_add_eq_one ℂ)).symm
  rw [hprod, hinv, PowerSeries.coeff_mk, pow_one]

/-- Without conjugate self-duality, the degree-$1$ formal Euler coefficient at $\gamma = ![1]$,
$\delta = ![-1]$ fails nonnegativity in `ComplexOrder`. -/
theorem not_nonneg_coeff_one_inv_bilinear_one_neg_one :
    ¬ (0 : ℂ) ≤ PowerSeries.coeff 1
      ((∏ a : Fin 1, ∏ b : Fin 1,
        (1 - PowerSeries.C ((![(1 : ℂ)] a) * (![(-1 : ℂ)] b)) * PowerSeries.X))⁻¹) := by
  rw [coeff_one_inv_bilinear_one_neg_one]
  intro h
  have hre := (Complex.le_def.mp h).1
  norm_num at hre

end ClassicalWitnesses

end IsobaricMultiplicityOne.LogPositivity
