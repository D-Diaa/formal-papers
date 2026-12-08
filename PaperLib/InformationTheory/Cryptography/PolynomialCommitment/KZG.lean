module

public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Lagrange

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# KZG Polynomial Commitment Schemes (Algebraic Core)

This module formalizes the algebraic pairing core of the Kate–Zaverucha–Goldberg (KZG) polynomial
commitment scheme (ASIACRYPT 2010), its unconditionally hiding Pedersen-KZG variant (KZG10 §3.3;
Pedersen 1991), constant-size multi-point batch opening via Lagrange interpolation and vanishing
polynomials (KZG10 §3.4), random-linear-combination multi-polynomial batching bridged to
`Cslib.Crypto.Protocols.batchEvalReduction` (Chiesa–Yogev 2024), and witness-extracting evaluation
and commitment binding (`t`-SDH and `t`-DLOG polynomial-root witnesses; Boneh–Boyen 2004/2008).

For the computable uniform strict-PPT reduction from KZG evaluation binding to the asymptotic
`t`-SDH assumption over `Cslib.Crypto.PairingGroupFamily`, see
`PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZGAsymptotic`.

## Main definitions

- `SRS`, `honestSRS`, `commitPoly`, `commitPolyG₂`: degree-`t` structured reference strings (with
  `Fin (t + 2) → G₂` so `powersG₂ 0` and `powersG₂ 1` always exist even at `t = 0`, and supporting
  multi-point batch openings for `|S| ≤ t + 1`).
- `quotPoly`, `kzgScheme`: single-point quotient polynomial and deterministic KZG
  `PolyCommitScheme`.
- `vanishingPoly`, `batchRemPoly`, `batchQuotPoly`, `openBatchEval`, `verifyBatchEval`:
  constant-size single-`G₁` multi-point batch openings.
- `honestBlindingSRS`, `polyOfCoeffs`, `coeffsOfPoly`, `commitBlinding`, `pedersenKzgScheme`:
  hiding Pedersen-KZG polynomial commitment scheme.
- `IsSDHSolution`, `IsPairingSDHSolution`, `kzgExtractSDH`, `IsPolyRootWitness`: binding-break
  witness relations and algebraic extractor.

## Main results

- `commitPoly_honestSRS`, `commitPolyG₂_honestSRS`: honest SRS evaluation identities.
- `commitPoly_zero`, `commitPoly_add`, `commitPoly_smul`, `commitPoly_neg`, `commitPoly_sub`,
  `commitPoly_sum`, `commitPoly_C`: additive and scalar homomorphism for arbitrary SRS.
- `kzgScheme_evalComplete`, `kzgScheme_openValueCorrect`, `kzgOpen_add`, `kzgOpen_smul`.
- `verifyBatchEval_openBatchEval`: multi-point batch opening completeness for `p.natDegree ≤ t`
  and `|S| ≤ t + 1`.
- `pedersenKzgScheme_evalComplete`, `pedersenKzgScheme_openValueCorrect`,
  `pedersenKzg_commitDist_indep`, `pedersenKzg_tQuery_hiding`: completeness, unconditional perfect
  commitment hiding, and unconditional `t`-query joint hiding.
- `kzgScheme_evaluationBindingExtract_pair`, `kzgScheme_evaluationBindingExtract`: zero-loss
  `t`-SDH extraction deriving `α ≠ z` directly from `y₁ ≠ y₂` and `pair g₁ g₂ ≠ 0`.
- `kzgScheme_commitmentBindingExtract`, `pedersenKzg_extractDL_or_polyRoot`: polynomial-root and
  blinding discrete-logarithm extraction.
- `kzgBatchPoly_verifyEval`, `kzgBatchEvalReduction_sound`, `toOuterMeasure_kzgBatchPoly_eq`,
  `kzgBatchPoly_extractSDH_of_false`: same-point multi-polynomial batching bridged to
  `batchEvalReduction_sound`.

## References

- A. Kate, G. M. Zaverucha, and I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*, ASIACRYPT 2010, LNCS 6477, pp. 177–194, doi:10.1007/978-3-642-17373-8_11.
- D. Boneh and X. Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73, doi:10.1007/978-3-540-24676-3_4; *Journal of Cryptology* 21(2), 149–177 (2008),
  doi:10.1007/s00145-007-9005-7.
- T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing*,
  CRYPTO 1991, LNCS 576, pp. 129–140, doi:10.1007/3-540-46766-1_9.
- A. Chiesa and E. Yogev, *Building Cryptographic Proofs from Hash Functions* (2024).
- D. Boneh, J. Drake, B. Fisch, and A. Gabizon, *Efficient Polynomial Commitment Schemes for
  Multiple Points and Polynomials*, IACR ePrint 2020/081 (2020), OpenAlex:W3013234538.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG

open Polynomial Finset Cslib.Crypto.Protocols Cslib.Probability
open scoped BigOperators ENNReal

/-! ## Structured Reference Strings and Polynomial Commitments -/

/-- A KZG structured reference string (SRS) of maximum polynomial degree `t`.
Storing `t + 2` powers in `G₂` ensures both `powersG₂ 0 = g₂` and `powersG₂ 1 = α • g₂` exist even
when `t = 0`, and supports multi-point batch openings for sets `S` with `|S| ≤ t + 1`. -/
structure SRS (G₁ G₂ : Type*) (t : ℕ) where
  /-- Powers `α ^ j • g₁` in the first source group for `0 ≤ j ≤ t`. -/
  powersG₁ : Fin (t + 1) → G₁
  /-- Powers `α ^ j • g₂` in the second source group for `0 ≤ j ≤ t + 1`. -/
  powersG₂ : Fin (t + 2) → G₂

section CommitG₁

variable {F G₁ G₂ : Type*} [Field F] [AddCommGroup G₁] [Module F G₁]

/-- Commit to a polynomial `p : Polynomial F` in `G₁` using a degree-`t` SRS.
Coefficients above degree `t` are truncated; for `p.natDegree ≤ t` and an honest SRS, this equals
`p.eval α • g₁` (`commitPoly_honestSRS`). -/
def commitPoly {t : ℕ} (srs : SRS G₁ G₂ t) (p : Polynomial F) : G₁ :=
  ∑ j : Fin (t + 1), p.coeff j.1 • srs.powersG₁ j

/-- Commitment to the zero polynomial is `0`. -/
@[simp]
theorem commitPoly_zero {t : ℕ} (srs : SRS G₁ G₂ t) : commitPoly srs (0 : Polynomial F) = 0 := by
  simp [commitPoly]

/-- Commitment is additive for every SRS (without needing honesty or degree bounds). -/
theorem commitPoly_add {t : ℕ} (srs : SRS G₁ G₂ t) (p q : Polynomial F) :
    commitPoly srs (p + q) = commitPoly srs p + commitPoly srs q := by
  simp only [commitPoly, coeff_add, add_smul, Finset.sum_add_distrib]

/-- Commitment commutes with scalar multiplication for every SRS. -/
theorem commitPoly_smul {t : ℕ} (srs : SRS G₁ G₂ t) (c : F) (p : Polynomial F) :
    commitPoly srs (c • p) = c • commitPoly srs p := by
  simp only [commitPoly, Polynomial.smul_eq_C_mul, coeff_C_mul, ← smul_smul, Finset.smul_sum]

/-- Commitment commutes with negation for every SRS. -/
theorem commitPoly_neg {t : ℕ} (srs : SRS G₁ G₂ t) (p : Polynomial F) :
    commitPoly srs (-p) = -commitPoly srs p := by
  simp only [commitPoly, coeff_neg, neg_smul, Finset.sum_neg_distrib]

/-- Commitment commutes with subtraction for every SRS. -/
theorem commitPoly_sub {t : ℕ} (srs : SRS G₁ G₂ t) (p q : Polynomial F) :
    commitPoly srs (p - q) = commitPoly srs p - commitPoly srs q := by
  rw [sub_eq_add_neg, commitPoly_add, commitPoly_neg, ← sub_eq_add_neg]

/-- Commitment commutes with finite sums for every SRS. -/
theorem commitPoly_sum {ι : Type*} {t : ℕ} (srs : SRS G₁ G₂ t) (s : Finset ι)
    (f : ι → Polynomial F) :
    commitPoly srs (∑ i ∈ s, f i) = ∑ i ∈ s, commitPoly srs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, commitPoly_add, ih, sum_insert ha]

/-- Commitment to a constant polynomial `C c` is `c • srs.powersG₁ 0`. -/
theorem commitPoly_C {t : ℕ} (srs : SRS G₁ G₂ t) (c : F) :
    commitPoly srs (Polynomial.C c) = c • srs.powersG₁ 0 := by
  classical
  simp only [commitPoly, coeff_C]
  rw [Finset.sum_eq_single (0 : Fin (t + 1))]
  · simp
  · intro j _ hj
    have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    simp [hne]
  · simp

end CommitG₁

section HonestSRS

variable {F G₁ G₂ Gₜ : Type*} [Field F]
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup G₂] [Module F G₂]

/-- The honestly generated KZG structured reference string for generators `g₁, g₂`, degree bound
`t`, and trapdoor `α : F`. -/
def honestSRS (g₁ : G₁) (g₂ : G₂) (t : ℕ) (α : F) : SRS G₁ G₂ t where
  powersG₁ j := α ^ j.1 • g₁
  powersG₂ j := α ^ j.1 • g₂

@[simp]
theorem honestSRS_powersG₁ (g₁ : G₁) (g₂ : G₂) (t : ℕ) (α : F) (j : Fin (t + 1)) :
    (honestSRS g₁ g₂ t α).powersG₁ j = α ^ j.1 • g₁ := by rfl

@[simp]
theorem honestSRS_powersG₂ (g₁ : G₁) (g₂ : G₂) (t : ℕ) (α : F) (j : Fin (t + 2)) :
    (honestSRS g₁ g₂ t α).powersG₂ j = α ^ j.1 • g₂ := by rfl

private theorem fin_one_val_add_two (t : ℕ) : ((1 : Fin (t + 2)) : ℕ) = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

/-- Commit to a polynomial `p : Polynomial F` in `G₂` (up to degree `t + 1`) using a degree-`t` SRS,
used to commit to vanishing polynomials in multi-point batch verification. -/
def commitPolyG₂ {t : ℕ} (srs : SRS G₁ G₂ t) (p : Polynomial F) : G₂ :=
  ∑ j : Fin (t + 2), p.coeff j.1 • srs.powersG₂ j

/-- On an honest SRS with trapdoor `α`, committing in `G₁` to any polynomial of degree `≤ t`
yields `p.eval α • g₁`. -/
theorem commitPoly_honestSRS (g₁ : G₁) (g₂ : G₂) {t : ℕ} (α : F) {p : Polynomial F}
    (hp : p.natDegree ≤ t) :
    commitPoly (honestSRS g₁ g₂ t α) p = p.eval α • g₁ := by
  simp only [commitPoly, honestSRS_powersG₁, smul_smul, ← Finset.sum_smul]
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j * α ^ j) (t + 1),
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]

/-- On an honest SRS with trapdoor `α`, committing in `G₂` to any polynomial of degree `≤ t + 1`
yields `p.eval α • g₂`. -/
theorem commitPolyG₂_honestSRS (g₁ : G₁) (g₂ : G₂) {t : ℕ} (α : F) {p : Polynomial F}
    (hp : p.natDegree ≤ t + 1) :
    commitPolyG₂ (honestSRS g₁ g₂ t α) p = p.eval α • g₂ := by
  simp only [commitPolyG₂, honestSRS_powersG₂, smul_smul, ← Finset.sum_smul]
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j * α ^ j) (t + 2),
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]

private theorem pair_smul_smul_aux [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (a b : F) (u : G₁) (v : G₂) :
    pair (a • u) (b • v) = (a * b) • pair u v := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul]

/-- Left non-degeneracy of `pair · g₂` follows immediately whenever `g₁` generates `G₁` over `F`
and `pair g₁ g₂ ≠ 0`. -/
theorem pair_left_nondeg_of_surj [AddCommGroup Gₜ] [Module F Gₜ]
    {g₁ : G₁} {g₂ : G₂} {pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ}
    (hsurj : Function.Surjective fun a : F => a • g₁) (hpair : pair g₁ g₂ ≠ 0) :
    ∀ u : G₁, pair u g₂ = 0 → u = 0 := by
  intro u hu
  obtain ⟨a, rfl⟩ := hsurj u
  rw [LinearMap.map_smul₂, smul_eq_zero] at hu
  rcases hu with rfl | h0
  · exact zero_smul F g₁
  · exact (hpair h0).elim

end HonestSRS

/-! ## Quotient Polynomial and Standard KZG Scheme -/

section QuotientPoly

variable {F : Type*} [Field F]

/-- The KZG single-point quotient polynomial `(p(X) - p(z)) / (X - z)`. -/
noncomputable def quotPoly (p : Polynomial F) (z : F) : Polynomial F :=
  (p - Polynomial.C (p.eval z)) /ₘ (Polynomial.X - Polynomial.C z)

/-- Exact divisibility identity `quotPoly p z * (X - C z) = p - C (p.eval z)`. -/
theorem quotPoly_mul_X_sub_C (p : Polynomial F) (z : F) :
    quotPoly p z * (Polynomial.X - Polynomial.C z) = p - Polynomial.C (p.eval z) := by
  have hmod : (p - Polynomial.C (p.eval z)) %ₘ (Polynomial.X - Polynomial.C z) = 0 := by
    rw [modByMonic_X_sub_C_eq_C_eval]
    simp
  have hdiv := modByMonic_add_div (p - Polynomial.C (p.eval z)) (Polynomial.X - Polynomial.C z)
  rw [hmod, zero_add, mul_comm] at hdiv
  exact hdiv

/-- Pointwise evaluation identity for `quotPoly`. -/
theorem eval_quotPoly_mul (p : Polynomial F) (z α : F) :
    (quotPoly p z).eval α * (α - z) = p.eval α - p.eval z := by
  have h := congrArg (Polynomial.eval α) (quotPoly_mul_X_sub_C p z)
  simpa [eval_mul, eval_sub, eval_X, eval_C] using h

/-- Sharp degree bound `(quotPoly p z).natDegree ≤ p.natDegree - 1`. -/
theorem natDegree_quotPoly_le_pred (p : Polynomial F) (z : F) :
    (quotPoly p z).natDegree ≤ p.natDegree - 1 := by
  unfold quotPoly
  rw [natDegree_divByMonic _ (monic_X_sub_C z), natDegree_X_sub_C]
  refine Nat.sub_le_sub_right ?_ 1
  exact (natDegree_sub_le p (Polynomial.C (p.eval z))).trans (by simp)

/-- Degree preservation: if `p.natDegree ≤ t`, then `(quotPoly p z).natDegree ≤ t`. -/
theorem natDegree_quotPoly_le {p : Polynomial F} {t : ℕ} (z : F) (hp : p.natDegree ≤ t) :
    (quotPoly p z).natDegree ≤ t :=
  (natDegree_quotPoly_le_pred p z).trans ((Nat.sub_le _ _).trans hp)

/-- `quotPoly` is additive in the polynomial. -/
theorem quotPoly_add (p q : Polynomial F) (z : F) :
    quotPoly (p + q) z = quotPoly p z + quotPoly q z := by
  apply mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero z)
  rw [add_mul, quotPoly_mul_X_sub_C, quotPoly_mul_X_sub_C, quotPoly_mul_X_sub_C, eval_add, map_add]
  ring

/-- `quotPoly` is `F`-homogeneous in the polynomial. -/
theorem quotPoly_smul (c : F) (p : Polynomial F) (z : F) :
    quotPoly (c • p) z = c • quotPoly p z := by
  apply mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero z)
  rw [smul_mul_assoc, quotPoly_mul_X_sub_C, quotPoly_mul_X_sub_C, eval_smul, smul_eq_mul,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_mul]
  ring

end QuotientPoly

section StandardKZG

variable {F G₁ : Type} {G₂ Gₜ : Type*}
variable [Field F]
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup G₂] [Module F G₂]
variable [AddCommGroup Gₜ] [Module F Gₜ]

/-- The standard deterministic KZG polynomial commitment scheme (Kate–Zaverucha–Goldberg,
ASIACRYPT 2010, §3.2) packaged as a `Cslib.Crypto.Protocols.PolyCommitScheme`. -/
noncomputable def kzgScheme [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) :
    PolyCommitScheme (Polynomial F) Unit F F G₁ G₁ where
  eval p z := p.eval z
  ValidPoly p := p.natDegree ≤ t
  commit p _ := commitPoly srs p
  openEval p _ z := { value := p.eval z, proof := commitPoly srs (quotPoly p z) }
  verifyEval C z y π :=
    decide (pair (C - y • srs.powersG₁ 0) (srs.powersG₂ 0) =
      pair π (srs.powersG₂ 1 - z • srs.powersG₂ 0))

@[simp]
theorem kzgScheme_eval [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (p : Polynomial F) (z : F) :
    (kzgScheme srs pair).eval p z = p.eval z := by rfl

@[simp]
theorem kzgScheme_validPoly [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (p : Polynomial F) :
    (kzgScheme srs pair).ValidPoly p ↔ p.natDegree ≤ t := by rfl

@[simp]
theorem kzgScheme_commit [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (p : Polynomial F) (r : Unit) :
    (kzgScheme srs pair).commit p r = commitPoly srs p := by rfl

@[simp]
theorem kzgScheme_openEval [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (p : Polynomial F) (r : Unit) (z : F) :
    (kzgScheme srs pair).openEval p r z =
      { value := p.eval z, proof := commitPoly srs (quotPoly p z) } := by rfl

@[simp]
theorem kzgScheme_verifyEval [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (C : G₁) (z y : F) (π : G₁) :
    (kzgScheme srs pair).verifyEval C z y π =
      decide (pair (C - y • srs.powersG₁ 0) (srs.powersG₂ 0) =
        pair π (srs.powersG₂ 1 - z • srs.powersG₂ 0)) := by rfl

/-- Evaluation completeness of standard KZG on any honest SRS (including `t = 0` and `α = z`). -/
theorem kzgScheme_evalComplete [DecidableEq Gₜ] (g₁ : G₁) (g₂ : G₂) (t : ℕ) (α : F)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) :
    (kzgScheme (honestSRS g₁ g₂ t α) pair).EvalComplete := by
  intro p _ z hp
  simp only [kzgScheme_verifyEval, kzgScheme_commit, kzgScheme_eval, kzgScheme_openEval,
    decide_eq_true_eq]
  rw [commitPoly_honestSRS g₁ g₂ α hp,
    commitPoly_honestSRS g₁ g₂ α (natDegree_quotPoly_le z hp)]
  simp only [honestSRS_powersG₁, honestSRS_powersG₂, Fin.val_zero, pow_zero, one_smul,
    fin_one_val_add_two, pow_one]
  rw [← sub_smul, ← sub_smul, LinearMap.map_smul₂, pair_smul_smul_aux, eval_quotPoly_mul]

/-- Honest opening value correctness for standard KZG. -/
theorem kzgScheme_openValueCorrect [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) :
    (kzgScheme srs pair).OpenValueCorrect := by
  intro _ _ _ _; rfl

/-- Additivity of standard KZG opening proofs at the same query point. -/
theorem kzgOpen_add [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (p q : Polynomial F) (z : F) :
    ((kzgScheme srs pair).openEval (p + q) () z).proof =
      ((kzgScheme srs pair).openEval p () z).proof +
        ((kzgScheme srs pair).openEval q () z).proof := by
  simp only [kzgScheme_openEval, quotPoly_add, commitPoly_add]

/-- Scalar homogeneity of standard KZG opening proofs at the same query point. -/
theorem kzgOpen_smul [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (c : F) (p : Polynomial F) (z : F) :
    ((kzgScheme srs pair).openEval (c • p) () z).proof =
      c • ((kzgScheme srs pair).openEval p () z).proof := by
  simp only [kzgScheme_openEval, quotPoly_smul, commitPoly_smul]

end StandardKZG

/-! ## Multi-Point Batch Opening and Vanishing Polynomials -/

section BatchOpening

variable {F : Type*} [Field F]

/-- The monic vanishing polynomial `Z_S(X) = ∏_{z ∈ S} (X - z)` of a finite set `S : Finset F`. -/
noncomputable def vanishingPoly (S : Finset F) : Polynomial F :=
  ∏ z ∈ S, (Polynomial.X - Polynomial.C z)

/-- `vanishingPoly S` is always monic. -/
theorem monic_vanishingPoly (S : Finset F) : (vanishingPoly S).Monic :=
  monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z

/-- The degree of `vanishingPoly S` equals `S.card`. -/
theorem natDegree_vanishingPoly (S : Finset F) : (vanishingPoly S).natDegree = S.card := by
  unfold vanishingPoly
  rw [natDegree_prod_of_monic _ _ (fun z _ => monic_X_sub_C z)]
  simp

/-- Evaluation of `vanishingPoly S` at `x`. -/
theorem eval_vanishingPoly (S : Finset F) (x : F) :
    (vanishingPoly S).eval x = ∏ z ∈ S, (x - z) := by
  simp [vanishingPoly, eval_prod]

/-- `vanishingPoly S` vanishes at every point of `S`. -/
theorem eval_vanishingPoly_eq_zero_of_mem {S : Finset F} {z : F} (hz : z ∈ S) :
    (vanishingPoly S).eval z = 0 := by
  rw [eval_vanishingPoly]
  exact Finset.prod_eq_zero hz (sub_self z)

/-- `vanishingPoly S` is nonzero at every point outside `S`. -/
theorem eval_vanishingPoly_ne_zero_of_not_mem {S : Finset F} {α : F} (hα : α ∉ S) :
    (vanishingPoly S).eval α ≠ 0 := by
  rw [eval_vanishingPoly]
  exact Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (fun h => hα (h ▸ hz))

/-- Every polynomial vanishing on `S` is divisible by `vanishingPoly S`. -/
theorem vanishingPoly_dvd_of_eval_eq_zero {S : Finset F} {q : Polynomial F}
    (hq : ∀ z ∈ S, q.eval z = 0) : vanishingPoly S ∣ q := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty => simp [vanishingPoly]
  | insert a s ha ih =>
    have hda : Polynomial.X - Polynomial.C a ∣ q :=
      dvd_iff_isRoot.mpr (hq a (mem_insert_self a s))
    obtain ⟨q', rfl⟩ := hda
    have hqs : ∀ z ∈ s, q'.eval z = 0 := by
      intro z hz
      have hne : z - a ≠ 0 := sub_ne_zero.mpr fun h => ha (h ▸ hz)
      have hev := hq z (mem_insert_of_mem hz)
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hev
      exact hev.resolve_left hne
    rw [vanishingPoly, prod_insert ha]
    exact mul_dvd_mul_left _ (ih hqs)

/-- The Lagrange interpolation remainder polynomial agreeing with `p` on `S`. -/
noncomputable def batchRemPoly [DecidableEq F] (p : Polynomial F) (S : Finset F) : Polynomial F :=
  Lagrange.interpolate S id (fun z => p.eval z)

/-- `batchRemPoly p S` agrees with `p` on every point `z ∈ S`. -/
theorem eval_batchRemPoly [DecidableEq F] (p : Polynomial F) {S : Finset F} {z : F} (hz : z ∈ S) :
    (batchRemPoly p S).eval z = p.eval z :=
  Lagrange.eval_interpolate_at_node (fun z => p.eval z) (Set.injOn_id _) hz

/-- Degree bound `(batchRemPoly p S).natDegree ≤ S.card - 1`. -/
theorem natDegree_batchRemPoly_le [DecidableEq F] (p : Polynomial F) (S : Finset F) :
    (batchRemPoly p S).natDegree ≤ S.card - 1 :=
  natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ (Set.injOn_id _))

/-- The multi-point batch quotient polynomial `(p - batchRemPoly p S) /ₘ vanishingPoly S`. -/
noncomputable def batchQuotPoly [DecidableEq F] (p : Polynomial F) (S : Finset F) : Polynomial F :=
  (p - batchRemPoly p S) /ₘ vanishingPoly S

/-- Exact divisibility identity for multi-point KZG batch opening. -/
theorem batchQuotPoly_mul_vanishingPoly [DecidableEq F] (p : Polynomial F) (S : Finset F) :
    batchQuotPoly p S * vanishingPoly S = p - batchRemPoly p S := by
  have hdvd : vanishingPoly S ∣ p - batchRemPoly p S :=
    vanishingPoly_dvd_of_eval_eq_zero fun z hz => by
      simp [eval_batchRemPoly p hz]
  have hmod : (p - batchRemPoly p S) %ₘ vanishingPoly S = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_vanishingPoly S)).mpr hdvd
  have hdiv := modByMonic_add_div (p - batchRemPoly p S) (vanishingPoly S)
  rw [hmod, zero_add, mul_comm] at hdiv
  exact hdiv

/-- Degree bound for the multi-point batch quotient polynomial. -/
theorem natDegree_batchQuotPoly_le [DecidableEq F] {p : Polynomial F} {S : Finset F} {t : ℕ}
    (hp : p.natDegree ≤ t) (hS : S.card ≤ t + 1) :
    (batchQuotPoly p S).natDegree ≤ t := by
  unfold batchQuotPoly
  rw [natDegree_divByMonic _ (monic_vanishingPoly S)]
  refine (Nat.sub_le _ _).trans ?_
  exact (natDegree_sub_le p (batchRemPoly p S)).trans
    (max_le hp ((natDegree_batchRemPoly_le p S).trans (by omega)))

variable {G₁ G₂ Gₜ : Type*}
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup G₂] [Module F G₂]
variable [AddCommGroup Gₜ] [Module F Gₜ]

/-- Produce a single constant-size `G₁` proof attesting to the evaluations of `p` on all of `S`
(KZG10 §3.4 `CreateWitnessBatch`). -/
noncomputable def openBatchEval [DecidableEq F] {t : ℕ} (srs : SRS G₁ G₂ t)
    (p : Polynomial F) (S : Finset F) : G₁ :=
  commitPoly srs (batchQuotPoly p S)

/-- Verify a single constant-size `G₁` batch opening proof `π` against commitment `C`, query set
`S`, and claimed interpolating remainder polynomial `r` (KZG10 §3.4 `VerifyEvalBatch`). -/
noncomputable def verifyBatchEval [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (C : G₁) (S : Finset F) (r : Polynomial F) (π : G₁) : Bool :=
  decide (pair (C - commitPoly srs r) (srs.powersG₂ 0) =
    pair π (commitPolyG₂ srs (vanishingPoly S)))

/-- Completeness of constant-size multi-point KZG batch opening for all `p.natDegree ≤ t` and
`|S| ≤ t + 1` (including `S = ∅`, `t = 0`, and `α ∈ S`). -/
theorem verifyBatchEval_openBatchEval [DecidableEq F] [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) {t : ℕ} (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    {p : Polynomial F} {S : Finset F} (hp : p.natDegree ≤ t) (hS : S.card ≤ t + 1) :
    verifyBatchEval (honestSRS g₁ g₂ t α) pair
      (commitPoly (honestSRS g₁ g₂ t α) p) S (batchRemPoly p S)
      (openBatchEval (honestSRS g₁ g₂ t α) p S) = true := by
  unfold verifyBatchEval openBatchEval
  rw [decide_eq_true_eq]
  have hrem : (batchRemPoly p S).natDegree ≤ t :=
    (natDegree_batchRemPoly_le p S).trans (by omega)
  have hvan : (vanishingPoly S).natDegree ≤ t + 1 := by
    rw [natDegree_vanishingPoly]; exact hS
  rw [commitPoly_honestSRS g₁ g₂ α hp,
    commitPoly_honestSRS g₁ g₂ α hrem,
    commitPoly_honestSRS g₁ g₂ α (natDegree_batchQuotPoly_le hp hS),
    commitPolyG₂_honestSRS g₁ g₂ α hvan]
  simp only [honestSRS_powersG₂, Fin.val_zero, pow_zero, one_smul]
  rw [← sub_smul, LinearMap.map_smul₂, pair_smul_smul_aux]
  have hev := congrArg (Polynomial.eval α) (batchQuotPoly_mul_vanishingPoly p S)
  simp only [eval_mul, eval_sub] at hev
  rw [hev]

end BatchOpening

/-! ## Hiding Pedersen-KZG (KZG10 §3.3) -/

section PedersenKZG

universe u

variable {F : Type u} [Field F]

/-- Construct the degree-`≤ t` polynomial whose coefficients are `r : Fin (t + 1) → F`. -/
noncomputable def polyOfCoeffs {t : ℕ} (r : Fin (t + 1) → F) : Polynomial F :=
  ∑ j : Fin (t + 1), Polynomial.C (r j) * Polynomial.X ^ j.1

/-- Extract the coefficients of a polynomial up to degree `t`. -/
def coeffsOfPoly (t : ℕ) (p : Polynomial F) : Fin (t + 1) → F :=
  fun j => p.coeff j.1

theorem coeff_polyOfCoeffs {t : ℕ} (r : Fin (t + 1) → F) (k : ℕ) :
    (polyOfCoeffs r).coeff k = if hk : k < t + 1 then r ⟨k, hk⟩ else 0 := by
  classical
  have hsum : (polyOfCoeffs r).coeff k =
      ∑ j : Fin (t + 1), (Polynomial.C (r j) * Polynomial.X ^ j.1).coeff k := by
    simpa only [polyOfCoeffs, Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff F k)
        (fun j : Fin (t + 1) => Polynomial.C (r j) * Polynomial.X ^ j.1) Finset.univ
  rw [hsum]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (t + 1))]
    · simp
    · intro j _ hj
      have hne : k ≠ j.1 := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : k ≠ j.1 := fun h => hk (h ▸ j.2)
    simp [hne]

theorem natDegree_polyOfCoeffs_le {t : ℕ} (r : Fin (t + 1) → F) :
    (polyOfCoeffs r).natDegree ≤ t := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_polyOfCoeffs]
  simp [show ¬k < t + 1 by omega]

theorem polyOfCoeffs_injective {t : ℕ} :
    Function.Injective (polyOfCoeffs (F := F) (t := t)) := by
  intro r₁ r₂ h
  funext j
  have hc := congrArg (fun p : Polynomial F => p.coeff j.1) h
  simpa [coeff_polyOfCoeffs, j.2] using hc

theorem polyOfCoeffs_add {t : ℕ} (r₁ r₂ : Fin (t + 1) → F) :
    polyOfCoeffs (r₁ + r₂) = polyOfCoeffs r₁ + polyOfCoeffs r₂ := by
  ext k
  simp only [coeff_add, coeff_polyOfCoeffs, Pi.add_apply]
  split_ifs <;> simp

theorem polyOfCoeffs_coeffsOfPoly {t : ℕ} {p : Polynomial F} (hp : p.natDegree ≤ t) :
    polyOfCoeffs (coeffsOfPoly t p) = p := by
  ext k
  rw [coeff_polyOfCoeffs]
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

variable {G₁ : Type u} [AddCommGroup G₁] [Module F G₁]

/-- The honest blinding SRS `j ↦ α ^ j • h₁` for `0 ≤ j ≤ t`. -/
def honestBlindingSRS (h₁ : G₁) (t : ℕ) (α : F) : Fin (t + 1) → G₁ :=
  fun j => α ^ j.1 • h₁

@[simp]
theorem honestBlindingSRS_apply (h₁ : G₁) (t : ℕ) (α : F) (j : Fin (t + 1)) :
    honestBlindingSRS h₁ t α j = α ^ j.1 • h₁ := by rfl

/-- Commit to a polynomial `q` using a blinding SRS `powersH₁ : Fin (t + 1) → G₁`. -/
def commitBlinding {t : ℕ} (powersH₁ : Fin (t + 1) → G₁) (q : Polynomial F) : G₁ :=
  ∑ j : Fin (t + 1), q.coeff j.1 • powersH₁ j

/-- On an honest blinding SRS `j ↦ α ^ j • h₁`, `commitBlinding` evaluates `q` at `α` in the
exponent of `h₁` for every `q.natDegree ≤ t`. -/
theorem commitBlinding_honestBlindingSRS (h₁ : G₁) {t : ℕ} (α : F) {q : Polynomial F}
    (hq : q.natDegree ≤ t) :
    commitBlinding (honestBlindingSRS h₁ t α) q = q.eval α • h₁ := by
  simp only [commitBlinding, honestBlindingSRS_apply, smul_smul, ← Finset.sum_smul]
  rw [Fin.sum_univ_eq_sum_range (fun j => q.coeff j * α ^ j) (t + 1),
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]

variable {G₂ Gₜ : Type*}
variable [AddCommGroup G₂] [Module F G₂]
variable [AddCommGroup Gₜ] [Module F Gₜ]

/-- The unconditionally hiding Pedersen-KZG polynomial commitment scheme (KZG10 §3.3;
Pedersen 1991). Randomness is a coefficient vector `r : Fin (t + 1) → F` (finite over any finite
field `F`), and an opening proof at `z` is the pair `(r(z), π)`. -/
noncomputable def pedersenKzgScheme [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (powersH₁ : Fin (t + 1) → G₁) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) :
    PolyCommitScheme (Polynomial F) (Fin (t + 1) → F) F F G₁ (F × G₁) where
  eval p z := p.eval z
  ValidPoly p := p.natDegree ≤ t
  commit p r := commitPoly srs p + commitBlinding powersH₁ (polyOfCoeffs r)
  openEval p r z :=
    { value := p.eval z
      proof :=
        ((polyOfCoeffs r).eval z,
          commitPoly srs (quotPoly p z) + commitBlinding powersH₁ (quotPoly (polyOfCoeffs r) z)) }
  verifyEval C z y proof :=
    decide (pair (C - y • srs.powersG₁ 0 - proof.1 • powersH₁ 0) (srs.powersG₂ 0) =
      pair proof.2 (srs.powersG₂ 1 - z • srs.powersG₂ 0))

@[simp]
theorem pedersenKzgScheme_commit [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (powersH₁ : Fin (t + 1) → G₁) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (p : Polynomial F) (r : Fin (t + 1) → F) :
    (pedersenKzgScheme srs powersH₁ pair).commit p r =
      commitPoly srs p + commitBlinding powersH₁ (polyOfCoeffs r) := by rfl

@[simp]
theorem pedersenKzgScheme_openEval [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (powersH₁ : Fin (t + 1) → G₁) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (p : Polynomial F) (r : Fin (t + 1) → F) (z : F) :
    (pedersenKzgScheme srs powersH₁ pair).openEval p r z =
      { value := p.eval z
        proof :=
          ((polyOfCoeffs r).eval z,
            commitPoly srs (quotPoly p z) +
              commitBlinding powersH₁ (quotPoly (polyOfCoeffs r) z)) } := by rfl

/-- Evaluation completeness of Pedersen-KZG on any honest SRS and any blinding generator `h₁`. -/
theorem pedersenKzgScheme_evalComplete [DecidableEq Gₜ] (g₁ h₁ : G₁) (g₂ : G₂) (t : ℕ) (α : F)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) :
    (pedersenKzgScheme (honestSRS g₁ g₂ t α) (honestBlindingSRS h₁ t α) pair).EvalComplete := by
  intro p r z hp
  have hr : (polyOfCoeffs r).natDegree ≤ t := natDegree_polyOfCoeffs_le r
  simp only [pedersenKzgScheme, decide_eq_true_eq]
  rw [commitPoly_honestSRS g₁ g₂ α hp,
    commitBlinding_honestBlindingSRS h₁ α hr,
    commitPoly_honestSRS g₁ g₂ α (natDegree_quotPoly_le z hp),
    commitBlinding_honestBlindingSRS h₁ α (natDegree_quotPoly_le z hr)]
  simp only [honestSRS_powersG₁, honestSRS_powersG₂, honestBlindingSRS_apply, Fin.val_zero,
    pow_zero, one_smul, fin_one_val_add_two, pow_one]
  have hlhs : p.eval α • g₁ + (polyOfCoeffs r).eval α • h₁ - p.eval z • g₁ -
      (polyOfCoeffs r).eval z • h₁ =
      (p.eval α - p.eval z) • g₁ + ((polyOfCoeffs r).eval α - (polyOfCoeffs r).eval z) • h₁ := by
    simp only [sub_smul]
    abel
  rw [hlhs, ← sub_smul, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
    LinearMap.map_smul₂, LinearMap.map_smul₂, pair_smul_smul_aux, pair_smul_smul_aux,
    eval_quotPoly_mul, eval_quotPoly_mul]

/-- Honest opening value correctness for Pedersen-KZG. -/
theorem pedersenKzgScheme_openValueCorrect [DecidableEq Gₜ] {t : ℕ} (srs : SRS G₁ G₂ t)
    (powersH₁ : Fin (t + 1) → G₁) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) :
    (pedersenKzgScheme srs powersH₁ pair).OpenValueCorrect := by
  intro _ _ _ _; rfl

private theorem map_uniformOfFintype_comp_equiv {α β : Type*} [Fintype α] [Nonempty α]
    (e : α ≃ α) (f : α → β) :
    (PMF.uniformOfFintype α).map (f ∘ e) = (PMF.uniformOfFintype α).map f := by
  classical
  ext b
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, Function.comp_apply]
  exact e.tsum_eq (fun a => if b = f a then (Fintype.card α : ℝ≥0∞)⁻¹ else 0)

/-- **Unconditional perfect commitment hiding** for Pedersen-KZG (KZG10 §3.3; Pedersen 1991):
over any finite field `F`, when `h₁ = β • g₁` with `β ≠ 0` and randomness `r` is uniform on
`Fin (t + 1) → F`, the commitment distribution is identical for all degree-`≤ t` polynomials
`p₁, p₂`. -/
theorem pedersenKzg_commitDist_indep [Fintype F] [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) {t : ℕ} (α : F) {β : F} (hβ : β ≠ 0)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) {p₁ p₂ : Polynomial F}
    (hp₁ : p₁.natDegree ≤ t) (hp₂ : p₂.natDegree ≤ t) :
    (PMF.uniformOfFintype (Fin (t + 1) → F)).map
        (fun r => (pedersenKzgScheme (honestSRS g₁ g₂ t α)
          (honestBlindingSRS (β • g₁) t α) pair).commit p₁ r) =
      (PMF.uniformOfFintype (Fin (t + 1) → F)).map
        (fun r => (pedersenKzgScheme (honestSRS g₁ g₂ t α)
          (honestBlindingSRS (β • g₁) t α) pair).commit p₂ r) := by
  let δ : Fin (t + 1) → F := coeffsOfPoly t (Polynomial.C (β⁻¹ * (p₁.eval α - p₂.eval α)))
  have hδ : (Polynomial.C (β⁻¹ * (p₁.eval α - p₂.eval α))).natDegree ≤ t :=
    (Polynomial.natDegree_C _).le.trans (Nat.zero_le t)
  let e : (Fin (t + 1) → F) ≃ (Fin (t + 1) → F) := Equiv.addRight δ
  have hcomp :
      (fun r => (pedersenKzgScheme (honestSRS g₁ g₂ t α)
        (honestBlindingSRS (β • g₁) t α) pair).commit p₁ r) =
      (fun r => (pedersenKzgScheme (honestSRS g₁ g₂ t α)
        (honestBlindingSRS (β • g₁) t α) pair).commit p₂ r) ∘ e := by
    funext r
    simp only [Function.comp_apply, pedersenKzgScheme_commit, e, Equiv.coe_addRight]
    rw [commitPoly_honestSRS g₁ g₂ α hp₁, commitPoly_honestSRS g₁ g₂ α hp₂,
      commitBlinding_honestBlindingSRS (β • g₁) α (natDegree_polyOfCoeffs_le r),
      commitBlinding_honestBlindingSRS (β • g₁) α (natDegree_polyOfCoeffs_le (r + δ)),
      polyOfCoeffs_add, polyOfCoeffs_coeffsOfPoly hδ, eval_add, eval_C]
    simp only [smul_smul, ← add_smul]
    congr 1
    field_simp [hβ]
    ring
  rw [hcomp]
  exact map_uniformOfFintype_comp_equiv e _

/-- **Unconditional `t`-query joint hiding** for Pedersen-KZG (KZG10 §3.3): for any set `S` of at
most `t` evaluation points with `α ∉ S` and any two degree-`≤ t` polynomials `p₁, p₂` agreeing on
`S`, the joint distribution of `(commit p r, fun z : S => openEval p r z)` under uniform
`r : Fin (t + 1) → F` is identical for `p₁` and `p₂`. -/
theorem pedersenKzg_tQuery_hiding [Fintype F] [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) {t : ℕ} (α : F) {β : F} (hβ : β ≠ 0)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) {S : Finset F} (hS : S.card ≤ t) (hα : α ∉ S)
    {p₁ p₂ : Polynomial F} (hp₁ : p₁.natDegree ≤ t) (hp₂ : p₂.natDegree ≤ t)
    (hagree : ∀ z ∈ S, p₁.eval z = p₂.eval z) :
    (PMF.uniformOfFintype (Fin (t + 1) → F)).map
        (fun r =>
          let sch := pedersenKzgScheme (honestSRS g₁ g₂ t α)
            (honestBlindingSRS (β • g₁) t α) pair
          (sch.commit p₁ r, fun z : S => sch.openEval p₁ r z.1)) =
      (PMF.uniformOfFintype (Fin (t + 1) → F)).map
        (fun r =>
          let sch := pedersenKzgScheme (honestSRS g₁ g₂ t α)
            (honestBlindingSRS (β • g₁) t α) pair
          (sch.commit p₂ r, fun z : S => sch.openEval p₂ r z.1)) := by
  have hZne : (vanishingPoly S).eval α ≠ 0 := eval_vanishingPoly_ne_zero_of_not_mem hα
  let c : F := β⁻¹ * (p₁.eval α - p₂.eval α) * ((vanishingPoly S).eval α)⁻¹
  let δPoly : Polynomial F := Polynomial.C c * vanishingPoly S
  have hδDeg : δPoly.natDegree ≤ t := by
    refine (natDegree_mul_le).trans ?_
    simpa [natDegree_vanishingPoly] using hS
  let δ : Fin (t + 1) → F := coeffsOfPoly t δPoly
  let e : (Fin (t + 1) → F) ≃ (Fin (t + 1) → F) := Equiv.addRight δ
  have hδ_eval_α : δPoly.eval α * β = p₁.eval α - p₂.eval α := by
    simp only [δPoly, c, eval_mul, eval_C]
    field_simp [hβ, hZne]
  have hδ_eval_S : ∀ z ∈ S, δPoly.eval z = 0 := fun z hz => by
    simp [δPoly, eval_vanishingPoly_eq_zero_of_mem hz]
  have hcomp :
      (fun r =>
        let sch := pedersenKzgScheme (honestSRS g₁ g₂ t α)
          (honestBlindingSRS (β • g₁) t α) pair
        (sch.commit p₁ r, fun z : S => sch.openEval p₁ r z.1)) =
      (fun r =>
        let sch := pedersenKzgScheme (honestSRS g₁ g₂ t α)
          (honestBlindingSRS (β • g₁) t α) pair
        (sch.commit p₂ r, fun z : S => sch.openEval p₂ r z.1)) ∘ e := by
    funext r
    simp only [Function.comp_apply, e, Equiv.coe_addRight, Prod.mk.injEq]
    have hpoly : polyOfCoeffs (r + δ) = polyOfCoeffs r + δPoly := by
      rw [polyOfCoeffs_add, polyOfCoeffs_coeffsOfPoly hδDeg]
    constructor
    · simp only [pedersenKzgScheme_commit]
      rw [commitPoly_honestSRS g₁ g₂ α hp₁, commitPoly_honestSRS g₁ g₂ α hp₂,
        commitBlinding_honestBlindingSRS (β • g₁) α (natDegree_polyOfCoeffs_le r),
        commitBlinding_honestBlindingSRS (β • g₁) α (natDegree_polyOfCoeffs_le (r + δ)),
        hpoly, eval_add]
      simp only [smul_smul, ← add_smul]
      congr 1
      linear_combination -hδ_eval_α
    · funext ⟨z, hz⟩
      have hαz : α - z ≠ 0 := sub_ne_zero.mpr fun h => hα (h ▸ hz)
      simp only [pedersenKzgScheme_openEval, PolyCommitScheme.Opening.mk.injEq, Prod.mk.injEq]
      refine ⟨hagree z hz, ?_, ?_⟩
      · rw [hpoly, eval_add, hδ_eval_S z hz, add_zero]
      · rw [commitPoly_honestSRS g₁ g₂ α (natDegree_quotPoly_le z hp₁),
          commitPoly_honestSRS g₁ g₂ α (natDegree_quotPoly_le z hp₂),
          commitBlinding_honestBlindingSRS (β • g₁) α
            (natDegree_quotPoly_le z (natDegree_polyOfCoeffs_le r)),
          commitBlinding_honestBlindingSRS (β • g₁) α
            (natDegree_quotPoly_le z (natDegree_polyOfCoeffs_le (r + δ)))]
        simp only [smul_smul, ← add_smul]
        congr 1
        apply mul_right_cancel₀ hαz
        have h1 := eval_quotPoly_mul p₁ z α
        have h2 := eval_quotPoly_mul p₂ z α
        have h3 := eval_quotPoly_mul (polyOfCoeffs r) z α
        have h4 := eval_quotPoly_mul (polyOfCoeffs (r + δ)) z α
        rw [add_mul, add_mul, mul_right_comm ((quotPoly (polyOfCoeffs r) z).eval α) β,
          mul_right_comm ((quotPoly (polyOfCoeffs (r + δ)) z).eval α) β, h1, h2, h3, h4,
          hpoly, eval_add, eval_add, hδ_eval_S z hz, add_zero, hagree z hz]
        linear_combination -hδ_eval_α
  rw [hcomp]
  exact map_uniformOfFintype_comp_equiv e _

end PedersenKZG

/-! ## Evaluation Binding and Commitment Binding (Witness Extraction) -/

section BindingExtraction

variable {F G₁ : Type} {G₂ Gₜ : Type*}
variable [Field F]
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup G₂] [Module F G₂]
variable [AddCommGroup Gₜ] [Module F Gₜ]

/-- A solution `(c, W)` to the `t`-Strong Diffie–Hellman (`t`-SDH) problem (Boneh–Boyen 2004/2008)
relative to generator `g₁` and trapdoor `α`: `α + c ≠ 0` and `W = (α + c)⁻¹ • g₁`. -/
@[expose] def IsSDHSolution (g₁ : G₁) (α : F) (sol : F × G₁) : Prop :=
  α + sol.1 ≠ 0 ∧ sol.2 = (α + sol.1)⁻¹ • g₁

/-- The pairing-level `t`-SDH relation requiring `pair W g₂ = pair ((α + c)⁻¹ • g₁) g₂`, which
needs no left non-degeneracy hypothesis beyond `pair g₁ g₂ ≠ 0`. -/
@[expose] def IsPairingSDHSolution (g₁ : G₁) (g₂ : G₂) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (α : F)
    (sol : F × G₁) : Prop :=
  α + sol.1 ≠ 0 ∧ pair sol.2 g₂ = pair ((α + sol.1)⁻¹ • g₁) g₂

/-- Deterministic algebraic extractor mapping two conflicting KZG evaluation openings
`(z, y₁, π₁)` and `(z, y₂, π₂)` of the same commitment to `(-z, (y₂ - y₁)⁻¹ • (π₁ - π₂))`. -/
noncomputable def kzgExtractSDH (_C : G₁) (z y₁ : F) (π₁ : G₁) (y₂ : F) (π₂ : G₁) : F × G₁ :=
  (-z, (y₂ - y₁)⁻¹ • (π₁ - π₂))

@[simp]
theorem kzgExtractSDH_apply (C : G₁) (z y₁ : F) (π₁ : G₁) (y₂ : F) (π₂ : G₁) :
    kzgExtractSDH C z y₁ π₁ y₂ π₂ = (-z, (y₂ - y₁)⁻¹ • (π₁ - π₂)) := by rfl

/-- Pairing-level witness-extracting evaluation binding for standard KZG using only
`hpair : pair g₁ g₂ ≠ 0`. Crucially, `α ≠ z` is derived directly from `y₁ ≠ y₂`, `hpair`, and the
two verification equations — no `α ≠ z` assumption is needed. -/
theorem kzgScheme_evaluationBindingExtract_pair [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) (t : ℕ) (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (hpair : pair g₁ g₂ ≠ 0) :
    (kzgScheme (honestSRS g₁ g₂ t α) pair).EvaluationBindingExtract
      (IsPairingSDHSolution g₁ g₂ pair α) kzgExtractSDH := by
  intro C z y₁ π₁ y₂ π₂ hne hv₁ hv₂
  simp only [kzgScheme_verifyEval, honestSRS_powersG₁, honestSRS_powersG₂, Fin.val_zero, pow_zero,
    one_smul, fin_one_val_add_two, pow_one, decide_eq_true_eq] at hv₁ hv₂
  have hsub : pair ((y₂ - y₁) • g₁) g₂ = pair (π₁ - π₂) ((α - z) • g₂) := by
    have h := congrArg₂ (· - ·) hv₁ hv₂
    have hl : pair (C - y₁ • g₁) g₂ - pair (C - y₂ • g₁) g₂ = pair ((y₂ - y₁) • g₁) g₂ := by
      rw [← LinearMap.sub_apply, ← map_sub]
      congr 1
      rw [sub_smul]
      abel
    have hr : pair π₁ (α • g₂ - z • g₂) - pair π₂ (α • g₂ - z • g₂) =
        pair (π₁ - π₂) ((α - z) • g₂) := by
      rw [← LinearMap.sub_apply, ← map_sub, ← sub_smul]
    exact hl.symm.trans (h.trans hr)
  rw [LinearMap.map_smul₂, map_smul] at hsub
  have hy : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hαz : α + (-z) ≠ 0 := by
    intro h0
    have h0' : α - z = 0 := by simpa [sub_eq_add_neg] using h0
    rw [h0', zero_smul, smul_eq_zero] at hsub
    exact hsub.elim hy hpair
  have hαz' : α - z ≠ 0 := by simpa [sub_eq_add_neg] using hαz
  refine ⟨hαz, ?_⟩
  simp only [kzgExtractSDH_apply, LinearMap.map_smul₂]
  have hmul : (y₂ - y₁)⁻¹ • (α - z)⁻¹ • ((y₂ - y₁) • pair g₁ g₂) =
      (y₂ - y₁)⁻¹ • (α - z)⁻¹ • ((α - z) • pair (π₁ - π₂) g₂) := by
    rw [hsub]
  simp only [smul_smul] at hmul
  have hlhs : (y₂ - y₁)⁻¹ * ((α - z)⁻¹ * (y₂ - y₁)) = (α + -z)⁻¹ := by
    rw [← sub_eq_add_neg]; field_simp [hy, hαz']
  have hrhs : (y₂ - y₁)⁻¹ * ((α - z)⁻¹ * (α - z)) = (y₂ - y₁)⁻¹ := by
    field_simp [hy, hαz']
  rw [hlhs, hrhs] at hmul
  exact hmul.symm

/-- **Zero-loss witness-extracting evaluation binding** for standard KZG (KZG10 §3.2, Theorem 1):
two accepting openings `(z, y₁, π₁)` and `(z, y₂, π₂)` with `y₁ ≠ y₂` unconditionally yield a
`t`-SDH solution `(-z, (y₂ - y₁)⁻¹ • (π₁ - π₂))`, assuming left non-degeneracy of `pair · g₂`
(automatic whenever `g₁` generates `G₁` over `F`, see `pair_left_nondeg_of_surj`). -/
theorem kzgScheme_evaluationBindingExtract [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) (t : ℕ) (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (hpair : pair g₁ g₂ ≠ 0) (hleft : ∀ u : G₁, pair u g₂ = 0 → u = 0) :
    (kzgScheme (honestSRS g₁ g₂ t α) pair).EvaluationBindingExtract
      (IsSDHSolution g₁ α) kzgExtractSDH := by
  intro C z y₁ π₁ y₂ π₂ hne hv₁ hv₂
  obtain ⟨hαz, hp⟩ :=
    kzgScheme_evaluationBindingExtract_pair g₁ g₂ t α pair hpair C z y₁ π₁ y₂ π₂ hne hv₁ hv₂
  refine ⟨hαz, sub_eq_zero.mp (hleft _ ?_)⟩
  rw [map_sub, LinearMap.sub_apply, hp, sub_self]

/-- A nonzero degree-`≤ t` polynomial vanishing at the trapdoor `α` (yielding `α` by polynomial root
finding, breaking `t`-DLOG). -/
@[expose] def IsPolyRootWitness (t : ℕ) (α : F) (q : Polynomial F) : Prop :=
  q ≠ 0 ∧ q.natDegree ≤ t ∧ q.eval α = 0

/-- Any polynomial root witness contains `α` in its multiset of roots. -/
theorem mem_roots_of_isPolyRootWitness {t : ℕ} {α : F} {q : Polynomial F}
    (hq : IsPolyRootWitness t α q) : α ∈ q.roots :=
  (Polynomial.mem_roots hq.1).mpr hq.2.2

/-- **Commitment (polynomial) binding extraction** for standard KZG (KZG10 §3.2): two distinct
degree-`≤ t` polynomials with the same honest KZG commitment yield a nonzero degree-`≤ t`
polynomial `p₁ - p₂` vanishing at `α` (hence `α ∈ (p₁ - p₂).roots`). -/
theorem kzgScheme_commitmentBindingExtract [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) (t : ℕ) (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (hpair : pair g₁ g₂ ≠ 0) :
    (kzgScheme (honestSRS g₁ g₂ t α) pair).CommitmentBindingExtract
      (IsPolyRootWitness t α) (fun p₁ _ p₂ _ => p₁ - p₂) := by
  intro p₁ _ p₂ _ hp₁ hp₂ hne hcomm
  have hg₁ : g₁ ≠ 0 := fun h => hpair (by simp [h])
  simp only [kzgScheme_commit] at hcomm
  rw [commitPoly_honestSRS g₁ g₂ α hp₁, commitPoly_honestSRS g₁ g₂ α hp₂] at hcomm
  have hzero : (p₁ - p₂).eval α • g₁ = 0 := by
    rw [eval_sub, sub_smul, sub_eq_zero]
    exact hcomm
  refine ⟨sub_ne_zero.mpr hne, (natDegree_sub_le p₁ p₂).trans (max_le hp₁ hp₂),
    (smul_eq_zero.mp hzero).resolve_right hg₁⟩

/-- **Pedersen-KZG dual-opening extraction** (KZG10 §3.3): two distinct openings
`(p₁, r₁) ≠ (p₂, r₂)` of degree `≤ t` producing the same Pedersen-KZG commitment under
`h₁ = β • g₁` either extract the blinding discrete logarithm
`β = -((p₁ - p₂).eval α) * ((polyOfCoeffs r₁ - polyOfCoeffs r₂).eval α)⁻¹` (when the blinding
difference does not vanish at `α`) or yield a nonzero degree-`≤ t` polynomial vanishing at `α`. -/
theorem pedersenKzg_extractDL_or_polyRoot [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) {t : ℕ} (α β : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (hpair : pair g₁ g₂ ≠ 0) {p₁ p₂ : Polynomial F} {r₁ r₂ : Fin (t + 1) → F}
    (hp₁ : p₁.natDegree ≤ t) (hp₂ : p₂.natDegree ≤ t)
    (hne : (p₁, r₁) ≠ (p₂, r₂))
    (hcomm :
      (pedersenKzgScheme (honestSRS g₁ g₂ t α) (honestBlindingSRS (β • g₁) t α) pair).commit
        p₁ r₁ =
      (pedersenKzgScheme (honestSRS g₁ g₂ t α) (honestBlindingSRS (β • g₁) t α) pair).commit
        p₂ r₂) :
    ((polyOfCoeffs r₁ - polyOfCoeffs r₂).eval α ≠ 0 ∧
        β = -((p₁ - p₂).eval α) * ((polyOfCoeffs r₁ - polyOfCoeffs r₂).eval α)⁻¹) ∨
      IsPolyRootWitness t α (p₁ - p₂) ∨
      IsPolyRootWitness t α (polyOfCoeffs r₁ - polyOfCoeffs r₂) := by
  have hg₁ : g₁ ≠ 0 := fun h => hpair (by simp [h])
  simp only [pedersenKzgScheme_commit] at hcomm
  rw [commitPoly_honestSRS g₁ g₂ α hp₁, commitPoly_honestSRS g₁ g₂ α hp₂,
    commitBlinding_honestBlindingSRS (β • g₁) α (natDegree_polyOfCoeffs_le r₁),
    commitBlinding_honestBlindingSRS (β • g₁) α (natDegree_polyOfCoeffs_le r₂)] at hcomm
  simp only [smul_smul, ← add_smul] at hcomm
  have hrel : (p₁ - p₂).eval α + (polyOfCoeffs r₁ - polyOfCoeffs r₂).eval α * β = 0 := by
    have hsub : (p₁.eval α + (polyOfCoeffs r₁).eval α * β -
        (p₂.eval α + (polyOfCoeffs r₂).eval α * β)) • g₁ = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hcomm
    have h := (smul_eq_zero.mp hsub).resolve_right hg₁
    simp only [eval_sub]
    linear_combination h
  by_cases hdr : (polyOfCoeffs r₁ - polyOfCoeffs r₂).eval α = 0
  · have hdp : (p₁ - p₂).eval α = 0 := by
      rw [hdr, zero_mul, add_zero] at hrel; exact hrel
    by_cases hp : p₁ = p₂
    · have hr : r₁ ≠ r₂ := fun hr => hne (Prod.ext hp hr)
      right; right
      exact ⟨sub_ne_zero.mpr fun h => hr (polyOfCoeffs_injective h),
        (natDegree_sub_le _ _).trans
          (max_le (natDegree_polyOfCoeffs_le r₁) (natDegree_polyOfCoeffs_le r₂)),
        hdr⟩
    · right; left
      exact ⟨sub_ne_zero.mpr hp, (natDegree_sub_le p₁ p₂).trans (max_le hp₁ hp₂), hdp⟩
  · left
    refine ⟨hdr, ?_⟩
    apply mul_right_cancel₀ hdr
    rw [mul_assoc, inv_mul_cancel₀ hdr, mul_one]
    linear_combination hrel

/-! ## Multi-Polynomial Same-Point Batching Bridge to `batchEvalReduction` -/

/-- **Homomorphic multi-polynomial same-point batching**: combining `k` valid KZG openings
`(C i, y i, π i)` at the same point `z` with any weights `r : Fin k → F` yields a single valid
opening `(∑ i, r i • C i, ∑ i, r i * y i, ∑ i, r i • π i)` (works for every SRS). -/
theorem kzgBatchPoly_verifyEval [DecidableEq Gₜ] {t k : ℕ} (srs : SRS G₁ G₂ t)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (C : Fin k → G₁) (y : Fin k → F) (π : Fin k → G₁)
    (z : F) (r : Fin k → F)
    (hver : ∀ i, (kzgScheme srs pair).verifyEval (C i) z (y i) (π i) = true) :
    (kzgScheme srs pair).verifyEval (∑ i, r i • C i) z (∑ i, r i * y i) (∑ i, r i • π i) =
      true := by
  simp only [kzgScheme_verifyEval, decide_eq_true_eq] at hver ⊢
  have hlhs : (∑ i, r i • C i) - (∑ i, r i * y i) • srs.powersG₁ 0 =
      ∑ i, r i • (C i - y i • srs.powersG₁ 0) := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_sub, smul_smul]
  rw [hlhs, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul₂, LinearMap.map_smul₂, hver i]

/-- Direct soundness bridge to `Cslib.Crypto.Protocols.batchEvalReduction_sound`: batching `k` KZG
evaluation claims at a common point `z` over a finite field `F` has soundness error `1 / |F|`. -/
theorem kzgBatchEvalReduction_sound [Fintype F] [DecidableEq Gₜ] {t k : ℕ}
    (srs : SRS G₁ G₂ t) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (p : Fin k → Polynomial F) (z : F) :
    (batchEvalReduction (kzgScheme srs pair).eval p z).verifier.Sound
      (oP := Cslib.OracleSpec.empty) Cslib.Interactive.World.plain
      (Cslib.Interactive.language (batchEvalRelIn (kzgScheme srs pair).eval p z))
      (Cslib.Interactive.language (batchEvalRelOut (kzgScheme srs pair).eval p z))
      (1 / (Fintype.card F : ℝ≥0∞)) :=
  batchEvalReduction_sound (kzgScheme srs pair).eval p z

/-- If any single claimed evaluation `y i₀` differs from `(p i₀).eval z`, the random linear
combination polynomial `∑ i, r i • p i` agrees with `∑ i, r i * y i` at `z` with exact probability
`1 / |F|` over uniform `r : Fin k → F`. -/
theorem toOuterMeasure_kzgBatchPoly_eq [Fintype F] {k : ℕ} (p : Fin k → Polynomial F)
    (z : F) (y : Fin k → F) {i₀ : Fin k} (hne : (p i₀).eval z ≠ y i₀) :
    (PMF.uniformOfFintype (Fin k → F)).toOuterMeasure
        {r | (∑ i, r i • p i).eval z = ∑ i, r i * y i} =
      1 / (Fintype.card F : ℝ≥0∞) := by
  have hset : {r : Fin k → F | (∑ i, r i • p i).eval z = ∑ i, r i * y i} =
      {r : Fin k → F | ∑ i, r i * (p i).eval z = ∑ i, r i * y i} := by
    ext r
    have hev : (∑ i, r i • p i).eval z = ∑ i, r i * (p i).eval z := by
      calc (∑ i, r i • p i).eval z
          = Polynomial.evalRingHom z (∑ i, r i • p i) := rfl
        _ = ∑ i, Polynomial.evalRingHom z (r i • p i) := map_sum _ _ _
        _ = ∑ i, r i * (p i).eval z := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Polynomial.smul_eq_C_mul]
    simp only [Set.mem_ofPred_eq, hev]
  rw [hset]
  exact toOuterMeasure_batchEval_eq (fun q x => q.eval x) p z y hne

/-- Whenever a batched claim disagrees with the honest combined polynomial `∑ i, r i • p i` at `z`
(which occurs with probability `1 - 1 / |F|` if any claim is false), an accepting KZG proof `π` on
the combined commitment extracts a `t`-SDH solution. -/
theorem kzgBatchPoly_extractSDH_of_false [DecidableEq Gₜ] {t k : ℕ}
    (g₁ : G₁) (g₂ : G₂) (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (hpair : pair g₁ g₂ ≠ 0) (hleft : ∀ u : G₁, pair u g₂ = 0 → u = 0)
    (p : Fin k → Polynomial F) (hp : ∀ i, (p i).natDegree ≤ t)
    (z : F) (y : Fin k → F) (r : Fin k → F) {π : G₁}
    (hne : (∑ i, r i * y i) ≠ (∑ i, r i • p i).eval z)
    (hver : (kzgScheme (honestSRS g₁ g₂ t α) pair).verifyEval
      (∑ i, r i • commitPoly (honestSRS g₁ g₂ t α) (p i)) z (∑ i, r i * y i) π = true) :
    IsSDHSolution g₁ α
      (kzgExtractSDH (commitPoly (honestSRS g₁ g₂ t α) (∑ i, r i • p i)) z
        (∑ i, r i * y i) π ((∑ i, r i • p i).eval z)
        ((kzgScheme (honestSRS g₁ g₂ t α) pair).openEval (∑ i, r i • p i) () z).proof) := by
  have hcomb : ∑ i, r i • commitPoly (honestSRS g₁ g₂ t α) (p i) =
      commitPoly (honestSRS g₁ g₂ t α) (∑ i, r i • p i) := by
    rw [commitPoly_sum]
    refine Finset.sum_congr rfl fun i _ => (commitPoly_smul _ _ _).symm
  have hdeg : (∑ i, r i • p i).natDegree ≤ t :=
    (natDegree_sum_le _ _).trans
      (Finset.sup_le fun i _ => (natDegree_smul_le _ _).trans (hp i))
  rw [hcomb] at hver
  exact kzgScheme_evaluationBindingExtract g₁ g₂ t α pair hpair hleft
    _ z _ π _ _ hne hver (kzgScheme_evalComplete g₁ g₂ t α pair _ () z hdeg)

end BindingExtraction

/-! ## Concrete Algebraic Non-Vacuity Witness -/

section ConcreteAlgebraicWitness

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Algebraic non-vacuity witness over `ZMod 11` with self-pairing
`LinearMap.mul (ZMod 11) (ZMod 11)`, `g₁ = 1`, `g₂ = 1`, `t = 3`, `α = 5`: jointly exercises
standard KZG completeness, Pedersen-KZG completeness and perfect commitment hiding (`h₁ = 3`),
`t`-query hiding on `S = {1, 2}`, multi-point batch opening on `S = {1, 2}`, multi-polynomial
batching, zero-loss evaluation-binding extraction, and commitment-collision root extraction. -/
example :
    let pair := LinearMap.mul (ZMod 11) (ZMod 11)
    let srs := honestSRS (1 : ZMod 11) (1 : ZMod 11) 3 (5 : ZMod 11)
    let hSrs := honestBlindingSRS (3 • (1 : ZMod 11)) 3 (5 : ZMod 11)
    let S : Finset (ZMod 11) := {1, 2}
    let p₁ : Polynomial (ZMod 11) := Polynomial.X
    let p₂ : Polynomial (ZMod 11) := Polynomial.C 5
    (kzgScheme srs pair).EvalComplete ∧
      (pedersenKzgScheme srs hSrs pair).EvalComplete ∧
      ((PMF.uniformOfFintype (Fin 4 → ZMod 11)).map
          (fun r => (pedersenKzgScheme srs hSrs pair).commit p₁ r) =
        (PMF.uniformOfFintype (Fin 4 → ZMod 11)).map
          (fun r => (pedersenKzgScheme srs hSrs pair).commit p₂ r)) ∧
      ((PMF.uniformOfFintype (Fin 4 → ZMod 11)).map
          (fun r =>
            let sch := pedersenKzgScheme srs hSrs pair
            (sch.commit 0 r, fun z : S => sch.openEval 0 r z.1)) =
        (PMF.uniformOfFintype (Fin 4 → ZMod 11)).map
          (fun r =>
            let sch := pedersenKzgScheme srs hSrs pair
            (sch.commit (vanishingPoly S) r, fun z : S => sch.openEval (vanishingPoly S) r z.1))) ∧
      verifyBatchEval srs pair (commitPoly srs p₁) S (batchRemPoly p₁ S)
        (openBatchEval srs p₁ S) = true ∧
      (∀ (C : Fin 2 → ZMod 11) (y : Fin 2 → ZMod 11) (π : Fin 2 → ZMod 11)
          (z : ZMod 11) (r : Fin 2 → ZMod 11),
        (∀ i, (kzgScheme srs pair).verifyEval (C i) z (y i) (π i) = true) →
        (kzgScheme srs pair).verifyEval (∑ i, r i • C i) z (∑ i, r i * y i)
          (∑ i, r i • π i) = true) ∧
      (kzgScheme srs pair).EvaluationBindingExtract (IsSDHSolution (1 : ZMod 11) 5)
        kzgExtractSDH ∧
      ((kzgScheme srs pair).commit p₁ () = (kzgScheme srs pair).commit p₂ () ∧
        IsPolyRootWitness 3 (5 : ZMod 11) (p₁ - p₂) ∧
        (5 : ZMod 11) ∈ (p₁ - p₂).roots) := by
  intro pair srs hSrs S p₁ p₂
  have hpair : pair 1 1 ≠ 0 := by decide
  have hleft : ∀ u : ZMod 11, pair u 1 = 0 → u = 0 := fun u hu => by
    simpa [pair] using hu
  have hβ : (3 : ZMod 11) ≠ 0 := by decide
  have hp₁ : p₁.natDegree ≤ 3 := by simp [p₁]
  have hp₂ : p₂.natDegree ≤ 3 := by simp [p₂]
  have hS3 : S.card ≤ 3 := by decide
  have hS : S.card ≤ 4 := by decide
  have hαS : (5 : ZMod 11) ∉ S := by decide
  have hvanDeg : (vanishingPoly S).natDegree ≤ 3 := by
    rw [natDegree_vanishingPoly]; exact hS3
  have hagree : ∀ z ∈ S, (0 : Polynomial (ZMod 11)).eval z = (vanishingPoly S).eval z :=
    fun z hz => by rw [eval_zero, eval_vanishingPoly_eq_zero_of_mem hz]
  have hcomm : (kzgScheme srs pair).commit p₁ () = (kzgScheme srs pair).commit p₂ () := by
    simp only [kzgScheme_commit, srs]
    rw [commitPoly_honestSRS 1 1 5 hp₁, commitPoly_honestSRS 1 1 5 hp₂]
    simp [p₁, p₂]
  have hne : p₁ ≠ p₂ := fun h => by
    have hev := congrArg (Polynomial.eval (0 : ZMod 11)) h
    rw [eval_X, eval_C] at hev
    exact absurd hev (by decide)
  have hroot : IsPolyRootWitness 3 (5 : ZMod 11) (p₁ - p₂) :=
    kzgScheme_commitmentBindingExtract 1 1 3 5 pair hpair p₁ () p₂ () hp₁ hp₂ hne hcomm
  exact ⟨kzgScheme_evalComplete 1 1 3 5 pair,
    pedersenKzgScheme_evalComplete 1 (3 • 1) 1 3 5 pair,
    pedersenKzg_commitDist_indep 1 1 5 hβ pair hp₁ hp₂,
    pedersenKzg_tQuery_hiding 1 1 5 hβ pair hS3 hαS (by simp) hvanDeg hagree,
    verifyBatchEval_openBatchEval 1 1 5 pair hp₁ hS,
    fun C y π z r hv => kzgBatchPoly_verifyEval srs pair C y π z r hv,
    kzgScheme_evaluationBindingExtract 1 1 3 5 pair hpair hleft,
    hcomm, hroot, mem_roots_of_isPolyRootWitness hroot⟩

end ConcreteAlgebraicWitness

end PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG
