module

public import PaperLib.Meta.Linters
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kottwitz Signature Polynomials and Pappas Exterior-Power Wedge Equations

In the integral theory of unitary Shimura varieties of signature `(n - 1, 1)` associated with an
imaginary quadratic extension (Kottwitz 1992, Pappas 2000 Theorem 4.5, and
Bruinier-Howard-Kudla-Rapoport-Yang 2020 Sections 2.1-2.2), Kottwitz's characteristic-polynomial
condition alone fails to cut out a flat local model over ramified primes when `n ≥ 3`. Pappas
proved that adjoining the exterior-square wedge equation `⋀²(J - α I_n) = 0` yields the flat
integral Lie condition, with smooth unramified fibers and isolated superspecial points `J = α I_n`
on ramified fibers.

This module develops the commutative-algebraic and linear-algebraic core of the signature
`(n - 1, 1)` Kottwitz-Pappas Lie condition over commutative rings `R` and fields `K` for `n ≥ 2`:

1. **Quadratic CM conjugate pairs and guarded signature `(n - 1, 1)` polynomials**:
   `KottwitzPair`, `KottwitzUnitPair`, conjugation swap, trace, norm, separation, discriminant,
   ramification, and guarded degree-`n` polynomials `kottwitzSignaturePoly` and `kottwitzConjPoly`.
2. **Pappas `2 × 2` minors, Cauchy-Binet invariance, and multiplicity-rank duality**:
   `pappasTwoMinor`, `PappasWedgeZero`, the `2 × 2` Cauchy-Binet formula, `GL_n(R)` similarity
   invariance, rank-one outer products (`PappasRankOneFactor`), `M * M = M.trace • M`, quadratic
   annihilation `(J - α I_n)(J - α_bar I_n) = 0`, and swap duality with `PappasConjEndo`.
3. **Unramified smoothness and idempotent `(n - 1, 1)` Hodge-Lie splitting**:
   projectors `kottwitzPlusProj` and `kottwitzMinusProj` (`KottwitzHodgeSplitting`), spectral
   decomposition `J = α P_+ + α_bar P_-`, trace laws, `IsCompl`, and eigenspace dimensions.
4. **Ramified fibers, universal square-zero nilpotency, and superspecial stratification**:
   universal `(J - α I_n)² = 0` at `α = α_bar`, `PappasSuperspecial` vs `PappasSmoothRamified`,
   ground realizations over `ℚ`, `ZMod 5`, `ZMod 3`, and sharpness counterexamples.

## Main declarations

* `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.KottwitzPair`,
  `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.KottwitzUnitPair`,
  `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.kottwitzSignaturePoly`,
  `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.pappasTwoMinor_mul_cauchyBinet`.
* `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.PappasSignatureEndo`,
  `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.pappasSignatureEndo_quad_zero`,
  `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.KottwitzHodgeSplitting`,
  `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.kottwitzSplit_finranks`,
  `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.pappasRamified_sq_eq_zero`,
  `AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit.pappasJordanNilpotent_sharp_rat`.
-/

@[expose] public section

namespace AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit

open scoped Matrix

/-! ### Quadratic CM Conjugate Pairs and Signature `(n - 1, 1)` Polynomials -/

/-- A quadratic conjugate scalar pair `(α, α_bar)` in `R`, representing the two embeddings of a CM
generator into the base ring of a unitary PEL moduli problem. -/
structure KottwitzPair (R : Type*) where
  /-- Primary CM eigenvalue `α` (of generic multiplicity `n - 1` in signature `(n - 1, 1)`). -/
  alpha : R
  /-- Conjugate CM eigenvalue `α_bar` (of generic multiplicity `1` in signature `(n - 1, 1)`). -/
  alphaBar : R

/-- Extensionality for `KottwitzPair`. -/
@[scoped ext]
theorem kottwitzPair_ext {R : Type*} {P Q : KottwitzPair R}
    (h1 : P.alpha = Q.alpha) (h2 : P.alphaBar = Q.alphaBar) : P = Q := by
  cases P
  cases Q
  congr

/-- Scoped zero instance `(0, 0)` on `KottwitzPair R`. -/
scoped instance instKottwitzPairZero {R : Type*} [Zero R] : Zero (KottwitzPair R) where
  zero := { alpha := 0, alphaBar := 0 }

/-- Coordinates of the zero `KottwitzPair`. -/
theorem kottwitzPair_zero_coords {R : Type*} [Zero R] :
    (0 : KottwitzPair R).alpha = 0 ∧ (0 : KottwitzPair R).alphaBar = 0 := ⟨rfl, rfl⟩

/-- Galois conjugation involution swapping `(α, α_bar)` to `(α_bar, α)`. -/
def kottwitzSwap {R : Type*} (P : KottwitzPair R) : KottwitzPair R :=
  { alpha := P.alphaBar, alphaBar := P.alpha }

/-- Applying `kottwitzSwap` twice acts as the identity on `KottwitzPair R`. -/
@[scoped simp]
theorem kottwitzSwap_involutive {R : Type*} :
    ∀ P : KottwitzPair R, kottwitzSwap (kottwitzSwap P) = P
  | ⟨_, _⟩ => rfl

/-- Quadratic trace `α + α_bar` of a `KottwitzPair`. -/
def kottwitzTrace {R : Type*} [Add R] (P : KottwitzPair R) : R := P.alpha + P.alphaBar

/-- Quadratic norm `α * α_bar` of a `KottwitzPair`. -/
def kottwitzNorm {R : Type*} [Mul R] (P : KottwitzPair R) : R := P.alpha * P.alphaBar

/-- Eigenvalue separation `α - α_bar` of a `KottwitzPair`. -/
def kottwitzSep {R : Type*} [Sub R] (P : KottwitzPair R) : R := P.alpha - P.alphaBar

/-- Quadratic discriminant `(α - α_bar) ^ 2` of a `KottwitzPair`. -/
def kottwitzDisc {R : Type*} [CommRing R] (P : KottwitzPair R) : R := (P.alpha - P.alphaBar) ^ 2

/-- Conjugation swap preserves trace, norm, and discriminant while negating separation. -/
theorem kottwitzInvariants_swap {R : Type*} [CommRing R] (P : KottwitzPair R) :
    kottwitzTrace (kottwitzSwap P) = kottwitzTrace P ∧
      kottwitzNorm (kottwitzSwap P) = kottwitzNorm P ∧
      kottwitzDisc (kottwitzSwap P) = kottwitzDisc P ∧
      kottwitzSep (kottwitzSwap P) = -kottwitzSep P := by
  refine ⟨add_comm P.alphaBar P.alpha, mul_comm P.alphaBar P.alpha, ?_, ?_⟩
  · unfold kottwitzDisc kottwitzSwap
    dsimp only
    ring
  · unfold kottwitzSep kottwitzSwap
    dsimp only
    ring

/-- Fundamental quadratic identity `(α - α_bar)^2 = (α + α_bar)^2 - 4 α α_bar`. -/
theorem kottwitzDisc_eq_trace_sq_sub {R : Type*} [CommRing R] (P : KottwitzPair R) :
    kottwitzDisc P = kottwitzTrace P ^ 2 - 4 * kottwitzNorm P := by
  unfold kottwitzDisc kottwitzTrace kottwitzNorm
  ring

/-- Predicate characterizing ramified specialization `α = α_bar` of a `KottwitzPair`. -/
def KottwitzRamified {R : Type*} (P : KottwitzPair R) : Prop := P.alpha = P.alphaBar

/-- Ramification `α = α_bar` is equivalent to vanishing of the separation `α - α_bar = 0`. -/
theorem kottwitzRamified_iff_sep_zero {R : Type*} [CommRing R] (P : KottwitzPair R) :
    KottwitzRamified P ↔ kottwitzSep P = 0 := sub_eq_zero.symm

/-- Canonical ramified scalar pair `(α, α)` attached to `α : R`. -/
def kottwitzRamifiedPair {R : Type*} (α : R) : KottwitzPair R := { alpha := α, alphaBar := α }

/-- Every `kottwitzRamifiedPair α` satisfies `KottwitzRamified`, and any ramified pair has zero
discriminant. -/
theorem kottwitzRamifiedPair_and_disc {R : Type*} [CommRing R] (α : R) {P : KottwitzPair R}
    (hP : KottwitzRamified P) :
    KottwitzRamified (kottwitzRamifiedPair α) ∧ kottwitzDisc P = 0 := by
  refine ⟨rfl, ?_⟩
  unfold kottwitzDisc
  rw [hP, sub_self, zero_pow (by omega)]

/-- An unramified CM scalar pair `(α, α_bar)` packaged by its primary scalar `α : R` and its
invertible unit separation `sepUnit : Rˣ` satisfying `(sepUnit : R) = α - α_bar`. -/
structure KottwitzUnitPair (R : Type*) [CommRing R] where
  /-- Primary CM scalar `α`. -/
  alpha : R
  /-- Invertible separation unit `u ∈ Rˣ` with `(u : R) = α - α_bar`. -/
  sepUnit : Rˣ

/-- Extensionality for `KottwitzUnitPair`. -/
@[scoped ext]
theorem kottwitzUnitPair_ext {R : Type*} [CommRing R] {U V : KottwitzUnitPair R}
    (h1 : U.alpha = V.alpha) (h2 : U.sepUnit = V.sepUnit) : U = V := by
  cases U
  cases V
  congr

/-- Conjugate scalar `α_bar = α - u` determined by an unramified `KottwitzUnitPair`. -/
def kottwitzUnitAlphaBar {R : Type*} [CommRing R] (U : KottwitzUnitPair R) : R :=
  U.alpha - (U.sepUnit : R)

/-- Underlying `KottwitzPair` `(α, α - u)` of an unramified `KottwitzUnitPair`. -/
def kottwitzUnitToPair {R : Type*} [CommRing R] (U : KottwitzUnitPair R) : KottwitzPair R :=
  { alpha := U.alpha, alphaBar := kottwitzUnitAlphaBar U }

/-- The separation `α - α_bar` of `kottwitzUnitToPair U` recovers `(U.sepUnit : R)` exactly. -/
@[scoped simp]
theorem kottwitzSep_unitToPair {R : Type*} [CommRing R] (U : KottwitzUnitPair R) :
    kottwitzSep (kottwitzUnitToPair U) = (U.sepUnit : R) := by
  unfold kottwitzSep kottwitzUnitToPair kottwitzUnitAlphaBar
  dsimp only
  ring

/-- For an unramified `KottwitzUnitPair`, the discriminant is a unit and (over nontrivial `R`) the
underlying pair is never ramified. -/
theorem kottwitzUnitToPair_unramified {R : Type*} [CommRing R] [Nontrivial R]
    (U : KottwitzUnitPair R) :
    IsUnit (kottwitzDisc (kottwitzUnitToPair U)) ∧ ¬ KottwitzRamified (kottwitzUnitToPair U) := by
  refine ⟨?_, ?_⟩
  · have heq : kottwitzDisc (kottwitzUnitToPair U) = ((U.sepUnit ^ 2 : Rˣ) : R) := by
      unfold kottwitzDisc kottwitzUnitToPair kottwitzUnitAlphaBar
      dsimp only
      rw [Units.val_pow_eq_pow_val]
      ring
    exact heq ▸ Units.isUnit (U.sepUnit ^ 2)
  · rw [kottwitzRamified_iff_sep_zero, kottwitzSep_unitToPair]
    exact Units.ne_zero U.sepUnit

/-- Guarded Kottwitz characteristic polynomial `(X - C α)^(n - 1) * (X - C α_bar)` for unitary
signature `(n - 1, 1)` when `2 ≤ n` (and `0` outside `2 ≤ n`). -/
noncomputable def kottwitzSignaturePoly (R : Type*) [CommRing R] (n : ℕ) (α α_bar : R) :
    Polynomial R :=
  if 2 ≤ n then (Polynomial.X - Polynomial.C α) ^ (n - 1) * (Polynomial.X - Polynomial.C α_bar)
  else 0

/-- Guarded conjugate-transpose Kottwitz characteristic polynomial
`(X - C α) * (X - C α_bar)^(n - 1)` for signature `(1, n - 1)` when `2 ≤ n`. -/
noncomputable def kottwitzConjPoly (R : Type*) [CommRing R] (n : ℕ) (α α_bar : R) :
    Polynomial R :=
  if 2 ≤ n then (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C α_bar) ^ (n - 1)
  else 0

private theorem kottwitzSignaturePoly_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (α α_bar : R) : kottwitzSignaturePoly R n α α_bar =
      (Polynomial.X - Polynomial.C α) ^ (n - 1) * (Polynomial.X - Polynomial.C α_bar) := by
  unfold kottwitzSignaturePoly
  simp only [hn, ↓reduceIte]

/-- Exact conjugation symmetry between `kottwitzConjPoly` and `kottwitzSignaturePoly` under swap. -/
theorem kottwitzConjPoly_eq_swap {R : Type*} [CommRing R] (n : ℕ) (α α_bar : R) :
    kottwitzConjPoly R n α α_bar = kottwitzSignaturePoly R n α_bar α := by
  unfold kottwitzConjPoly kottwitzSignaturePoly
  by_cases hn : 2 ≤ n
  · simp only [hn, ↓reduceIte]
    exact mul_comm _ _
  · simp only [hn, ↓reduceIte]

/-- For `2 ≤ n`, `kottwitzSignaturePoly` is monic and vanishes at both `α` and `α_bar`. -/
theorem kottwitzSignaturePoly_monic_roots {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (α α_bar : R) :
    (kottwitzSignaturePoly R n α α_bar).Monic ∧
      (kottwitzSignaturePoly R n α α_bar).eval α = 0 ∧
      (kottwitzSignaturePoly R n α α_bar).eval α_bar = 0 := by
  rw [kottwitzSignaturePoly_of_two_le hn]
  refine ⟨((Polynomial.monic_X_sub_C α).pow (n - 1)).mul (Polynomial.monic_X_sub_C α_bar), ?_, ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
  · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, mul_zero]

private theorem natDegree_X_sub_C_pow {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    ∀ k : ℕ, ((Polynomial.X - Polynomial.C a) ^ k).natDegree = k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ((Polynomial.monic_X_sub_C a).pow k).natDegree_mul (Polynomial.monic_X_sub_C a),
      natDegree_X_sub_C_pow a k, Polynomial.natDegree_X_sub_C]

/-- Over a nontrivial commutative ring `R` and `2 ≤ n`, `kottwitzSignaturePoly` has degree `n`. -/
theorem kottwitzSignaturePoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 2 ≤ n) (α α_bar : R) : (kottwitzSignaturePoly R n α α_bar).natDegree = n := by
  rw [kottwitzSignaturePoly_of_two_le hn,
    ((Polynomial.monic_X_sub_C α).pow (n - 1)).natDegree_mul (Polynomial.monic_X_sub_C α_bar),
    natDegree_X_sub_C_pow α (n - 1), Polynomial.natDegree_X_sub_C]
  omega

private theorem nextCoeff_X_sub_C_pow {R : Type*} [CommRing R] (a : R) :
    ∀ k : ℕ, ((Polynomial.X - Polynomial.C a) ^ k).nextCoeff = -(k : R) * a
  | 0 => by simp [Polynomial.nextCoeff]
  | k + 1 => by
    rw [pow_succ, ((Polynomial.monic_X_sub_C a).pow k).nextCoeff_mul (Polynomial.monic_X_sub_C a),
      nextCoeff_X_sub_C_pow a k, Polynomial.nextCoeff_X_sub_C]
    push_cast
    ring

/-- Trace and determinant coefficient laws for `kottwitzSignaturePoly` when `2 ≤ n`:
`-nextCoeff = ((n : R) - 1) * α + α_bar` and `(-1)^n * coeff 0 = α ^ (n - 1) * α_bar`. -/
theorem kottwitzSignaturePoly_coeffs {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (α α_bar : R) :
    -(kottwitzSignaturePoly R n α α_bar).nextCoeff = ((n : R) - 1) * α + α_bar ∧
      (-1 : R) ^ n * (kottwitzSignaturePoly R n α α_bar).coeff 0 = α ^ (n - 1) * α_bar := by
  refine ⟨?_, ?_⟩
  · rw [kottwitzSignaturePoly_of_two_le hn,
      ((Polynomial.monic_X_sub_C α).pow (n - 1)).nextCoeff_mul (Polynomial.monic_X_sub_C α_bar),
      nextCoeff_X_sub_C_pow α (n - 1), Polynomial.nextCoeff_X_sub_C,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  · rw [Polynomial.coeff_zero_eq_eval_zero, kottwitzSignaturePoly_of_two_le hn,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    have hsplit : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    have hneg1 : (-1 : R) ^ (n - 1) * (-α) ^ (n - 1) = α ^ (n - 1) := by
      rw [← mul_pow]
      congr 1
      ring
    calc
      (-1 : R) ^ (n - 1) * (-1) * ((-α) ^ (n - 1) * -α_bar)
          = ((-1 : R) ^ (n - 1) * (-α) ^ (n - 1)) * ((-1) * -α_bar) := by ring
      _ = α ^ (n - 1) * α_bar := by
        rw [hneg1]
        ring

/-- At a ramified place `α = α_bar` (`2 ≤ n`), `kottwitzSignaturePoly R n α α = (X - C α) ^ n`. -/
theorem kottwitzSignaturePoly_ramified {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (α : R) :
    kottwitzSignaturePoly R n α α = (Polynomial.X - Polynomial.C α) ^ n := by
  rw [kottwitzSignaturePoly_of_two_le hn, ← pow_succ]
  congr 1
  omega

/-! ### Pappas `2 × 2` Exterior Minors, Cauchy-Binet Invariance, and Multiplicity-Rank Duality -/

/-- Pappas's `2 × 2` minor on rows `(i₁, i₂)` and columns `(j₁, j₂)` of an `n × n` matrix `M`,
representing a coordinate component of the exterior square `⋀² M`. -/
def pappasTwoMinor {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i₁ i₂ j₁ j₂ : Fin n) : R :=
  M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁

/-- Alternating skew-symmetry and repeated-index vanishing of `pappasTwoMinor`. -/
theorem pappasTwoMinor_alt {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i₁ i₂ j₁ j₂ : Fin n) :
    pappasTwoMinor M i₂ i₁ j₁ j₂ = -pappasTwoMinor M i₁ i₂ j₁ j₂ ∧
      pappasTwoMinor M i₁ i₂ j₂ j₁ = -pappasTwoMinor M i₁ i₂ j₁ j₂ ∧
      pappasTwoMinor M i₁ i₁ j₁ j₂ = 0 ∧
      pappasTwoMinor M i₁ i₂ j₁ j₁ = 0 := by
  unfold pappasTwoMinor
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Transposing `M` exchanges row and column index pairs in `pappasTwoMinor`. -/
theorem pappasTwoMinor_transpose {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i₁ i₂ j₁ j₂ : Fin n) :
    pappasTwoMinor Mᵀ i₁ i₂ j₁ j₂ = pappasTwoMinor M j₁ j₂ i₁ i₂ := by
  unfold pappasTwoMinor
  simp only [Matrix.transpose_apply]
  ring

/-- Characteristic-free `2 × 2` Cauchy-Binet identity over `Fin n`: every `2 × 2` minor of `A * B`
expands over strictly ordered pairs `k₁ < k₂` as the sum of products of `2 × 2` minors. -/
theorem pappasTwoMinor_mul_cauchyBinet {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (i₁ i₂ j₁ j₂ : Fin n) :
    pappasTwoMinor (A * B) i₁ i₂ j₁ j₂ =
      ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂),
        pappasTwoMinor A i₁ i₂ k₁ k₂ * pappasTwoMinor B k₁ k₂ j₁ j₂ := by
  let g (k₁ k₂ : Fin n) : R := A i₁ k₁ * A i₂ k₂ * pappasTwoMinor B k₁ k₂ j₁ j₂
  have hraw : pappasTwoMinor (A * B) i₁ i₂ j₁ j₂ = ∑ k₁ : Fin n, ∑ k₂ : Fin n, g k₁ k₂ := by
    dsimp only [g, pappasTwoMinor, Matrix.mul_apply]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
  have hsplit : ∀ k₁ : Fin n, ∑ k₂ : Fin n, g k₁ k₂ =
      ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂), g k₁ k₂ +
        ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₂ < k₁), g k₁ k₂ := by
    intro k₁
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k₂ : Fin n ↦ k₁ < k₂) (g k₁)]
    congr 1
    have hnot : Finset.univ.filter (fun k₂ : Fin n ↦ ¬ k₁ < k₂) =
        Finset.univ.filter (fun k₂ : Fin n ↦ k₂ = k₁) ∪
          Finset.univ.filter (fun k₂ : Fin n ↦ k₂ < k₁) := by
      ext k₂
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, not_lt,
        le_iff_eq_or_lt]
    have hdisj : Disjoint (Finset.univ.filter (fun k₂ : Fin n ↦ k₂ = k₁))
        (Finset.univ.filter (fun k₂ : Fin n ↦ k₂ < k₁)) :=
      Finset.disjoint_filter.mpr fun _ _ heq hlt ↦ ne_of_lt hlt heq
    rw [hnot, Finset.sum_union hdisj]
    have hzero : ∑ k₂ ∈ Finset.univ.filter (fun k₂ : Fin n ↦ k₂ = k₁), g k₁ k₂ = 0 := by
      refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
      dsimp only [g]
      rw [(Finset.mem_filter.mp hk₂).2, (pappasTwoMinor_alt B k₁ k₁ j₁ j₂).2.2.1, mul_zero]
    rw [hzero, zero_add]
  rw [hraw, Finset.sum_congr rfl fun k₁ _ ↦ hsplit k₁, Finset.sum_add_distrib]
  have hswap : ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₂ < k₁), g k₁ k₂ =
      ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂), g k₂ k₁ := by
    have h1 (k₁ : Fin n) := Finset.sum_filter (s := Finset.univ) (fun k₂ ↦ k₂ < k₁) (g k₁)
    have h2 (k₁ : Fin n) :=
      Finset.sum_filter (s := Finset.univ) (fun k₂ ↦ k₁ < k₂) (fun k₂ ↦ g k₂ k₁)
    rw [Finset.sum_congr rfl fun k₁ _ ↦ h1 k₁, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k₁ _ ↦ (h2 k₁).symm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  dsimp only [g]
  rw [(pappasTwoMinor_alt B k₁ k₂ j₁ j₂).1]
  unfold pappasTwoMinor
  ring

/-- Pappas's exterior-wedge vanishing predicate `⋀² M = 0`: every `2 × 2` minor of `M` vanishes. -/
def PappasWedgeZero {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i₁ i₂ j₁ j₂ : Fin n, pappasTwoMinor M i₁ i₂ j₁ j₂ = 0

/-- The zero matrix satisfies `PappasWedgeZero`. -/
theorem pappasWedgeZero_zero {R : Type*} [CommRing R] (n : ℕ) :
    PappasWedgeZero (0 : Matrix (Fin n) (Fin n) R) := by
  intro i₁ i₂ j₁ j₂
  simp [pappasTwoMinor]

private theorem pappasWedgeZero_smul {R : Type*} [CommRing R] {n : ℕ} (c : R)
    {M : Matrix (Fin n) (Fin n) R} (hM : PappasWedgeZero M) : PappasWedgeZero (c • M) := by
  intro i₁ i₂ j₁ j₂
  have hsm : pappasTwoMinor (c • M) i₁ i₂ j₁ j₂ = c ^ 2 * pappasTwoMinor M i₁ i₂ j₁ j₂ := by
    unfold pappasTwoMinor
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsm, hM i₁ i₂ j₁ j₂, mul_zero]

/-- Matrix transposition preserves `PappasWedgeZero`. -/
theorem pappasWedgeZero_transpose_iff {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : PappasWedgeZero Mᵀ ↔ PappasWedgeZero M :=
  ⟨fun h i₁ i₂ j₁ j₂ ↦ pappasTwoMinor_transpose M j₁ j₂ i₁ i₂ ▸ h j₁ j₂ i₁ i₂,
    fun h i₁ i₂ j₁ j₂ ↦ pappasTwoMinor_transpose M i₁ i₂ j₁ j₂ ▸ h j₁ j₂ i₁ i₂⟩

private theorem pappasWedgeZero_mul_left {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {B : Matrix (Fin n) (Fin n) R} (hB : PappasWedgeZero B) :
    PappasWedgeZero (A * B) := by
  intro i₁ i₂ j₁ j₂
  rw [pappasTwoMinor_mul_cauchyBinet]
  refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_
  rw [hB k₁ k₂ j₁ j₂, mul_zero]

private theorem pappasWedgeZero_mul_right {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : PappasWedgeZero A) (B : Matrix (Fin n) (Fin n) R) :
    PappasWedgeZero (A * B) := by
  intro i₁ i₂ j₁ j₂
  rw [pappasTwoMinor_mul_cauchyBinet]
  refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_
  rw [hA i₁ i₂ k₁ k₂, zero_mul]

/-- Exact `GL_n(R)` conjugation invariance of `PappasWedgeZero` via `2 × 2` Cauchy-Binet. -/
theorem pappasWedgeZero_conj_gl {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    PappasWedgeZero (g.1 * M * (g⁻¹).1) ↔ PappasWedgeZero M := by
  constructor
  · intro hconj
    have hrew : M = (g⁻¹).1 * (g.1 * M * (g⁻¹).1) * g.1 := by
      have hleft : (g⁻¹).1 * g.1 = 1 := Units.inv_mul g
      calc
        M = 1 * M * 1 := by simp
        _ = ((g⁻¹).1 * g.1) * M * ((g⁻¹).1 * g.1) := by rw [hleft]
        _ = (g⁻¹).1 * (g.1 * M * (g⁻¹).1) * g.1 := by simp only [Matrix.mul_assoc]
    rw [hrew]
    exact pappasWedgeZero_mul_right (pappasWedgeZero_mul_left (g⁻¹).1 hconj) g.1
  · exact fun hM ↦ pappasWedgeZero_mul_right (pappasWedgeZero_mul_left g.1 hM) (g⁻¹).1

/-- Concrete rank-at-most-one outer-product factorization `(colVec, rowVec)` representing the
`n × n` matrix `M_{ij} = colVec i * rowVec j`. -/
structure PappasRankOneFactor (R : Type*) (n : ℕ) where
  /-- Column vector factor `u : Fin n → R`. -/
  colVec : Fin n → R
  /-- Row covector factor `v : Fin n → R`. -/
  rowVec : Fin n → R

/-- Extensionality for `PappasRankOneFactor`. -/
@[scoped ext]
theorem pappasRankOneFactor_ext {R : Type*} {n : ℕ} {F G : PappasRankOneFactor R n}
    (h1 : F.colVec = G.colVec) (h2 : F.rowVec = G.rowVec) : F = G := by
  cases F
  cases G
  congr

/-- Scoped zero instance `(0, 0)` on `PappasRankOneFactor R n`. -/
scoped instance instPappasRankOneZero {R : Type*} [Zero R] {n : ℕ} :
    Zero (PappasRankOneFactor R n) where
  zero := { colVec := 0, rowVec := 0 }

/-- Coordinates of the zero `PappasRankOneFactor`. -/
theorem pappasRankOneFactor_zero_coords {R : Type*} [Zero R] {n : ℕ} :
    (0 : PappasRankOneFactor R n).colVec = 0 ∧ (0 : PappasRankOneFactor R n).rowVec = 0 :=
  ⟨rfl, rfl⟩

/-- Outer-product matrix `(u vᵀ)_{ij} = u_i v_j` associated to `F : PappasRankOneFactor R n`. -/
def pappasOuterMatrix {R : Type*} [Mul R] {n : ℕ} (F : PappasRankOneFactor R n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ F.colVec i * F.rowVec j

/-- Rank-at-most-one outer-product sufficiency and trace law: every `pappasOuterMatrix F` satisfies
`PappasWedgeZero` and has trace `∑ i, colVec i * rowVec i`. -/
theorem pappasOuterMatrix_wedge_and_trace {R : Type*} [CommRing R] {n : ℕ}
    (F : PappasRankOneFactor R n) :
    PappasWedgeZero (pappasOuterMatrix F) ∧
      (pappasOuterMatrix F).trace = ∑ i : Fin n, F.colVec i * F.rowVec i := by
  refine ⟨fun i₁ i₂ j₁ j₂ ↦ ?_, by simp [Matrix.trace, Matrix.diag, pappasOuterMatrix]⟩
  unfold pappasTwoMinor pappasOuterMatrix
  simp only [Matrix.of_apply]
  ring

/-- Universal entrywise wedge-trace identity over any commutative ring `R`:
`(M²)_{ij} - tr(M) M_{ij} = ∑ k, pappasTwoMinor M i k k j`. -/
theorem pappasWedge_entry_sq_sub_trace {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (M * M) i j - M.trace * M i j = ∑ k : Fin n, pappasTwoMinor M i k k j := by
  unfold pappasTwoMinor
  simp only [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Universal wedge-trace Cayley-Hamilton law over every commutative ring `R`: any matrix `M`
satisfying `PappasWedgeZero M` satisfies `M * M = M.trace • M`. -/
theorem pappasWedgeZero_mul_self {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : PappasWedgeZero M) : M * M = M.trace • M := by
  ext i j
  have hentry := pappasWedge_entry_sq_sub_trace M i j
  rw [Finset.sum_eq_zero fun k _ ↦ hM i k k j, sub_eq_zero] at hentry
  simpa [Matrix.smul_apply, smul_eq_mul] using hentry

/-- Scalar-shifted endomorphism `J - c I_n` used in Pappas's exterior-wedge equations. -/
def pappasShiftMatrix {R : Type*} [CommRing R] (n : ℕ) (c : R)
    (J : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  J - Matrix.scalar (Fin n) c

private theorem scalar_eq_smul_one {R : Type*} [CommRing R] {n : ℕ} (c : R) :
    Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private theorem mul_scalar_comm {R : Type*} [CommRing R] {n : ℕ} (c : R)
    (M : Matrix (Fin n) (Fin n) R) :
    M * Matrix.scalar (Fin n) c = Matrix.scalar (Fin n) c * M := by
  rw [scalar_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- Kottwitz's signature `(n - 1, 1)` characteristic-polynomial condition
`charpoly(J) = (X - α)^(n - 1) (X - α_bar)`. -/
def KottwitzPolyEndo {R : Type*} [CommRing R] {n : ℕ} (P : KottwitzPair R)
    (J : Matrix (Fin n) (Fin n) R) : Prop :=
  J.charpoly = kottwitzSignaturePoly R n P.alpha P.alphaBar

/-- Over any nontrivial commutative ring `R`, `KottwitzPolyEndo P J` forces `2 ≤ n` because
`J.charpoly` is monic whereas `kottwitzSignaturePoly` vanishes below `n = 2`. -/
theorem kottwitzPolyEndo_two_le {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    {P : KottwitzPair R} {J : Matrix (Fin n) (Fin n) R} (hJ : KottwitzPolyEndo P J) : 2 ≤ n := by
  by_contra hlt
  have hzero : kottwitzSignaturePoly R n P.alpha P.alphaBar = 0 := by
    unfold kottwitzSignaturePoly
    simp only [hlt, ↓reduceIte]
  rw [KottwitzPolyEndo, hzero] at hJ
  exact (Matrix.charpoly_monic J).ne_zero hJ

/-- Any matrix satisfying `KottwitzPolyEndo P J` (`2 ≤ n`) has trace `(n - 1) α + α_bar`,
determinant `α ^ (n - 1) * α_bar`, and shifted trace `tr(J - α I_n) = α_bar - α`. -/
theorem kottwitzPolyEndo_trace_det {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    {P : KottwitzPair R} {J : Matrix (Fin n) (Fin n) R} (hJ : KottwitzPolyEndo P J) :
    J.trace = ((n : R) - 1) * P.alpha + P.alphaBar ∧
      J.det = P.alpha ^ (n - 1) * P.alphaBar ∧
      (pappasShiftMatrix n P.alpha J).trace = P.alphaBar - P.alpha := by
  have htr : J.trace = ((n : R) - 1) * P.alpha + P.alphaBar := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, hJ]
    exact (kottwitzSignaturePoly_coeffs hn P.alpha P.alphaBar).1
  refine ⟨htr, ?_, ?_⟩
  · rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, hJ]
    exact (kottwitzSignaturePoly_coeffs hn P.alpha P.alphaBar).2
  · unfold pappasShiftMatrix
    rw [Matrix.trace_sub, htr, scalar_eq_smul_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    ring

/-- Any matrix satisfying `KottwitzPolyEndo P J` (`2 ≤ n`) satisfies both `det(J - α I_n) = 0` and
`det(J - α_bar I_n) = 0`. -/
theorem kottwitzPolyEndo_det_shifts {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    {P : KottwitzPair R} {J : Matrix (Fin n) (Fin n) R} (hJ : KottwitzPolyEndo P J) :
    (pappasShiftMatrix n P.alpha J).det = 0 ∧ (pappasShiftMatrix n P.alphaBar J).det = 0 := by
  have haux : ∀ c : R, J.charpoly.eval c = 0 → (pappasShiftMatrix n c J).det = 0 := by
    intro c hc
    rw [Matrix.eval_charpoly] at hc
    have hneg : pappasShiftMatrix n c J = -(Matrix.scalar (Fin n) c - J) := by
      ext i j
      simp [pappasShiftMatrix]
    rw [hneg, Matrix.det_neg, hc, mul_zero]
  have hmr := kottwitzSignaturePoly_monic_roots hn P.alpha P.alphaBar
  rw [← hJ] at hmr
  exact ⟨haux P.alpha hmr.2.1, haux P.alphaBar hmr.2.2⟩

/-- Pappas's integral PEL Lie condition for unitary signature `(n - 1, 1)` (Pappas 2000, Thm. 4.5):
`charpoly(J) = (X - α)^(n - 1)(X - α_bar)`, `⋀²(J - α I_n) = 0`, and `det(J - α_bar I_n) = 0`. -/
def PappasSignatureEndo {R : Type*} [CommRing R] {n : ℕ} (P : KottwitzPair R)
    (J : Matrix (Fin n) (Fin n) R) : Prop :=
  KottwitzPolyEndo P J ∧
    PappasWedgeZero (pappasShiftMatrix n P.alpha J) ∧
    (pappasShiftMatrix n P.alphaBar J).det = 0

/-- Conjugate signature `(1, n - 1)` integral PEL Lie condition (BHKRY 2020, Sec. 2.1-2.2):
`charpoly(J) = (X - α)(X - α_bar)^(n - 1)`, `det(J - α I_n) = 0`, and `⋀²(J - α_bar I_n) = 0`. -/
def PappasConjEndo {R : Type*} [CommRing R] {n : ℕ} (P : KottwitzPair R)
    (J : Matrix (Fin n) (Fin n) R) : Prop :=
  J.charpoly = kottwitzConjPoly R n P.alpha P.alphaBar ∧
    (pappasShiftMatrix n P.alpha J).det = 0 ∧
    PappasWedgeZero (pappasShiftMatrix n P.alphaBar J)

private theorem pappasSignatureEndo_of_poly_wedge {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    {P : KottwitzPair R} {J : Matrix (Fin n) (Fin n) R}
    (hpoly : KottwitzPolyEndo P J) (hwedge : PappasWedgeZero (pappasShiftMatrix n P.alpha J)) :
    PappasSignatureEndo P J :=
  ⟨hpoly, hwedge, (kottwitzPolyEndo_det_shifts hn hpoly).2⟩

/-- Exact multiplicity-rank involution equivalence between `PappasConjEndo P J` and
`PappasSignatureEndo (kottwitzSwap P) J`. -/
theorem pappasConjEndo_iff_swap {R : Type*} [CommRing R] {n : ℕ} (P : KottwitzPair R)
    (J : Matrix (Fin n) (Fin n) R) :
    PappasConjEndo P J ↔ PappasSignatureEndo (kottwitzSwap P) J := by
  unfold PappasConjEndo PappasSignatureEndo KottwitzPolyEndo kottwitzSwap
  rw [kottwitzConjPoly_eq_swap]
  dsimp only
  tauto

/-- `GL_n(R)` conjugation invariance of `PappasSignatureEndo` under lattice change of basis. -/
theorem pappasSignatureEndo_conj_gl {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (P : KottwitzPair R)
    (J : Matrix (Fin n) (Fin n) R) :
    PappasSignatureEndo P (g.1 * J * (g⁻¹).1) ↔ PappasSignatureEndo P J := by
  have hchar : (g.1 * J * (g⁻¹).1).charpoly = J.charpoly := by
    rw [Matrix.charpoly_mul_comm (g.1 * J) (g⁻¹).1, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul]
  have hshift (c : R) :
      pappasShiftMatrix n c (g.1 * J * (g⁻¹).1) = g.1 * pappasShiftMatrix n c J * (g⁻¹).1 := by
    unfold pappasShiftMatrix
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    rw [mul_scalar_comm c g.1, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hdet : (pappasShiftMatrix n P.alphaBar (g.1 * J * (g⁻¹).1)).det =
      (pappasShiftMatrix n P.alphaBar J).det := by
    rw [hshift P.alphaBar, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      Units.mul_inv, Matrix.det_one, one_mul]
  unfold PappasSignatureEndo KottwitzPolyEndo
  rw [hchar, hshift P.alpha, pappasWedgeZero_conj_gl g, hdet]

/-- Standard diagonal vector `(α_bar, α, …, α)` realizing signature `(n - 1, 1)` on `Fin n`. -/
def pappasStdDiagVec {R : Type*} (P : KottwitzPair R) (n : ℕ) : Fin n → R :=
  fun i ↦ if i.val = 0 then P.alphaBar else P.alpha

/-- Standard diagonal signature `(n - 1, 1)` matrix `diag(α_bar, α, …, α)`. -/
def pappasDiagPelMatrix {R : Type*} [CommRing R] (P : KottwitzPair R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (pappasStdDiagVec P n)

/-- Diagonal entry of `pappasDiagPelMatrix`. -/
@[scoped simp]
theorem pappasDiagPelMatrix_apply_eq {R : Type*} [CommRing R] (P : KottwitzPair R) (n : ℕ)
    (i : Fin n) : pappasDiagPelMatrix P n i i = pappasStdDiagVec P n i :=
  Matrix.diagonal_apply_eq (pappasStdDiagVec P n) i

/-- For `2 ≤ n`, `pappasDiagPelMatrix P n` satisfies `KottwitzPolyEndo P` and
`PappasSignatureEndo P`, while its swap satisfies `PappasConjEndo P` over any `CommRing`. -/
theorem pappasSignatureEndo_diagPelMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (P : KottwitzPair R) :
    KottwitzPolyEndo P (pappasDiagPelMatrix P n) ∧
      PappasSignatureEndo P (pappasDiagPelMatrix P n) ∧
      PappasConjEndo P (pappasDiagPelMatrix (kottwitzSwap P) n) := by
  have hmain (Q : KottwitzPair R) : PappasSignatureEndo Q (pappasDiagPelMatrix Q n) := by
    have hpoly : KottwitzPolyEndo Q (pappasDiagPelMatrix Q n) := by
      unfold KottwitzPolyEndo pappasDiagPelMatrix pappasStdDiagVec
      rw [Matrix.charpoly_diagonal, kottwitzSignaturePoly_of_two_le hn]
      let i0 : Fin n := ⟨0, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hi0 : i0.val = 0 := rfl
      simp only [hi0, ↓reduceIte]
      have htail : ∏ i ∈ Finset.univ.erase i0,
            (Polynomial.X - Polynomial.C (if i.val = 0 then Q.alphaBar else Q.alpha)) =
          ∏ _i ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C Q.alpha) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hval : i.val ≠ 0 := fun hv ↦ (Finset.ne_of_mem_erase hi) (Fin.ext hv)
        simp only [hval, ↓reduceIte]
      rw [htail, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, mul_comm]
    refine pappasSignatureEndo_of_poly_wedge hn hpoly ?_
    let F : PappasRankOneFactor R n :=
      { colVec := fun i ↦ if i.val = 0 then Q.alphaBar - Q.alpha else 0
        rowVec := fun j ↦ if j.val = 0 then 1 else 0 }
    have hshift : pappasShiftMatrix n Q.alpha (pappasDiagPelMatrix Q n) = pappasOuterMatrix F := by
      ext i j
      unfold pappasShiftMatrix pappasDiagPelMatrix pappasStdDiagVec pappasOuterMatrix F
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.val = 0
        · simp only [Matrix.diagonal_apply_eq, hi, ↓reduceIte, mul_one]
        · simp only [Matrix.diagonal_apply_eq, hi, ↓reduceIte, sub_self, mul_zero]
      · simp only [Matrix.diagonal_apply_ne _ hij, sub_zero]
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := fun hv ↦ hij (Fin.ext (hi.trans hv.symm))
          simp only [hi, hj, ↓reduceIte, mul_zero]
        · simp only [hi, ↓reduceIte, zero_mul]
    rw [hshift]
    exact (pappasOuterMatrix_wedge_and_trace F).1
  exact ⟨(hmain P).1, hmain P, (pappasConjEndo_iff_swap P _).mpr (hmain (kottwitzSwap P))⟩

private theorem wedge_shift_annihilate {R : Type*} [CommRing R] {n : ℕ} (a b : R)
    {J : Matrix (Fin n) (Fin n) R} (hW : PappasWedgeZero (pappasShiftMatrix n a J))
    (htr : (pappasShiftMatrix n a J).trace = b - a) :
    pappasShiftMatrix n a J * pappasShiftMatrix n b J = 0 := by
  have hrel : pappasShiftMatrix n b J =
      pappasShiftMatrix n a J - (b - a) • (1 : Matrix (Fin n) (Fin n) R) := by
    ext i j
    unfold pappasShiftMatrix
    rw [scalar_eq_smul_one, scalar_eq_smul_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hrel, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, pappasWedgeZero_mul_self hW, htr,
    sub_self]

/-- Universal quadratic minimal-polynomial annihilation over ANY commutative ring `R`: every
`J ∈ M_n(R)` (`2 ≤ n`) satisfying `PappasSignatureEndo P J` satisfies
`(J - α I_n) * (J - α_bar I_n) = 0` and `(J - α_bar I_n) * (J - α I_n) = 0`. -/
theorem pappasSignatureEndo_quad_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    {P : KottwitzPair R} {J : Matrix (Fin n) (Fin n) R} (hJ : PappasSignatureEndo P J) :
    pappasShiftMatrix n P.alpha J * pappasShiftMatrix n P.alphaBar J = 0 ∧
      pappasShiftMatrix n P.alphaBar J * pappasShiftMatrix n P.alpha J = 0 := by
  have h1 := wedge_shift_annihilate P.alpha P.alphaBar hJ.2.1
    (kottwitzPolyEndo_trace_det hn hJ.1).2.2
  refine ⟨h1, ?_⟩
  have hcomm : pappasShiftMatrix n P.alphaBar J * pappasShiftMatrix n P.alpha J =
      pappasShiftMatrix n P.alpha J * pappasShiftMatrix n P.alphaBar J := by
    unfold pappasShiftMatrix
    simp only [Matrix.sub_mul, Matrix.mul_sub, mul_scalar_comm P.alpha J,
      mul_scalar_comm P.alphaBar J, mul_scalar_comm P.alpha (Matrix.scalar (Fin n) P.alphaBar)]
    ext i j
    simp only [Matrix.sub_apply]
    ring
  rw [hcomm, h1]

/-- Direct rank-one outer-product quadratic annihilation: if `tr(u vᵀ) = α_bar - α`, then
`J = α I_n + u vᵀ` satisfies `(J - α I_n)(J - α_bar I_n) = 0` for any `n` and `CommRing R`. -/
theorem pappasOuter_pel_quad_zero {R : Type*} [CommRing R] {n : ℕ} (P : KottwitzPair R)
    (F : PappasRankOneFactor R n) (htr : (pappasOuterMatrix F).trace = P.alphaBar - P.alpha) :
    pappasShiftMatrix n P.alpha (Matrix.scalar (Fin n) P.alpha + pappasOuterMatrix F) *
      pappasShiftMatrix n P.alphaBar (Matrix.scalar (Fin n) P.alpha + pappasOuterMatrix F) = 0 := by
  have hshift : pappasShiftMatrix n P.alpha (Matrix.scalar (Fin n) P.alpha + pappasOuterMatrix F) =
      pappasOuterMatrix F := by
    ext i j
    simp [pappasShiftMatrix]
  refine wedge_shift_annihilate P.alpha P.alphaBar ?_ ?_
  · rw [hshift]
    exact (pappasOuterMatrix_wedge_and_trace F).1
  · rw [hshift, htr]

/-! ### Unramified Smoothness and Idempotent `(n - 1, 1)` Hodge-Lie Splitting -/

/-- Complementary `(n - 1, 1)` projector pair `(P_+, P_-)` in `M_n(R)`. -/
structure KottwitzHodgeSplitting (R : Type*) (n : ℕ) where
  /-- Rank-`(n - 1)` primary eigenspace projector `P_+`. -/
  projPlus : Matrix (Fin n) (Fin n) R
  /-- Rank-`1` conjugate eigenspace projector `P_-`. -/
  projMinus : Matrix (Fin n) (Fin n) R

/-- Extensionality for `KottwitzHodgeSplitting`. -/
@[scoped ext]
theorem kottwitzHodgeSplitting_ext {R : Type*} {n : ℕ} {S T : KottwitzHodgeSplitting R n}
    (h1 : S.projPlus = T.projPlus) (h2 : S.projMinus = T.projMinus) : S = T := by
  cases S
  cases T
  congr

/-- Canonical rank-`1` projector `P_- = (α_bar - α)⁻¹ (J - α I_n) = -u⁻¹ (J - α I_n)` for an
unramified `KottwitzUnitPair U` (`(U.sepUnit : R) = α - α_bar`). -/
def kottwitzMinusProj {R : Type*} [CommRing R] {n : ℕ} (U : KottwitzUnitPair R)
    (J : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (-U.sepUnit.inv) • pappasShiftMatrix n U.alpha J

/-- Canonical complementary rank-`(n - 1)` projector `P_+ = I_n - P_-`. -/
def kottwitzPlusProj {R : Type*} [CommRing R] {n : ℕ} (U : KottwitzUnitPair R)
    (J : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (1 : Matrix (Fin n) (Fin n) R) - kottwitzMinusProj U J

/-- Canonical `KottwitzHodgeSplitting` `(P_+, P_-)` attached to `(U, J)`. -/
def kottwitzMakeSplitting {R : Type*} [CommRing R] {n : ℕ} (U : KottwitzUnitPair R)
    (J : Matrix (Fin n) (Fin n) R) : KottwitzHodgeSplitting R n :=
  { projPlus := kottwitzPlusProj U J, projMinus := kottwitzMinusProj U J }

/-- Projector fields of `kottwitzMakeSplitting`. -/
theorem kottwitzMakeSplitting_projs {R : Type*} [CommRing R] {n : ℕ} (U : KottwitzUnitPair R)
    (J : Matrix (Fin n) (Fin n) R) :
    (kottwitzMakeSplitting U J).projPlus = kottwitzPlusProj U J ∧
      (kottwitzMakeSplitting U J).projMinus = kottwitzMinusProj U J := ⟨rfl, rfl⟩

/-- Partition of unity `P_+ + P_- = I_n`. -/
@[scoped simp]
theorem kottwitzPlus_add_minus {R : Type*} [CommRing R] {n : ℕ} (U : KottwitzUnitPair R)
    (J : Matrix (Fin n) (Fin n) R) : kottwitzPlusProj U J + kottwitzMinusProj U J = 1 :=
  sub_add_cancel 1 (kottwitzMinusProj U J)

/-- Exact spectral reconstruction `J = α P_+ + α_bar P_-` over any commutative ring `R`. -/
theorem kottwitzSpectral_decomp {R : Type*} [CommRing R] {n : ℕ} (U : KottwitzUnitPair R)
    (J : Matrix (Fin n) (Fin n) R) :
    U.alpha • kottwitzPlusProj U J + kottwitzUnitAlphaBar U • kottwitzMinusProj U J = J := by
  ext i j
  unfold kottwitzPlusProj kottwitzMinusProj kottwitzUnitAlphaBar pappasShiftMatrix
  rw [scalar_eq_smul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  let d : R := (1 : Matrix (Fin n) (Fin n) R) i j
  calc
    U.alpha * (d - -U.sepUnit.inv * (J i j - U.alpha * d)) +
        (U.alpha - U.sepUnit.val) * (-U.sepUnit.inv * (J i j - U.alpha * d))
        = U.alpha * d + (U.sepUnit.val * U.sepUnit.inv) * (J i j - U.alpha * d) := by ring
    _ = J i j := by
      rw [U.sepUnit.val_inv]
      ring

/-- For `2 ≤ n` and `PappasSignatureEndo (kottwitzUnitToPair U) J`, `tr(P_-) = 1` and
`tr(P_+) = (n : R) - 1`. -/
theorem kottwitzSplit_traces {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (U : KottwitzUnitPair R) {J : Matrix (Fin n) (Fin n) R}
    (hJ : PappasSignatureEndo (kottwitzUnitToPair U) J) :
    (kottwitzMinusProj U J).trace = 1 ∧ (kottwitzPlusProj U J).trace = (n : R) - 1 := by
  have hm : (kottwitzMinusProj U J).trace = 1 := by
    unfold kottwitzMinusProj
    rw [Matrix.trace_smul, smul_eq_mul]
    have htr := (kottwitzPolyEndo_trace_det hn hJ.1).2.2
    simp only [kottwitzUnitToPair, kottwitzUnitAlphaBar] at htr
    rw [htr]
    calc
      -U.sepUnit.inv * (U.alpha - U.sepUnit.val - U.alpha)
          = U.sepUnit.inv * U.sepUnit.val := by ring
      _ = 1 := U.sepUnit.inv_val
  refine ⟨hm, ?_⟩
  unfold kottwitzPlusProj
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hm]

private theorem pappasWedgeZero_minusProj {R : Type*} [CommRing R] {n : ℕ} (U : KottwitzUnitPair R)
    {J : Matrix (Fin n) (Fin n) R} (hJ : PappasSignatureEndo (kottwitzUnitToPair U) J) :
    PappasWedgeZero (kottwitzMinusProj U J) :=
  pappasWedgeZero_smul (-U.sepUnit.inv) hJ.2.1

/-- Idempotency and mutual orthogonality of `(P_+, P_-)` over any commutative ring `R`:
`P_-² = P_-`, `P_+² = P_+`, `P_+ P_- = 0`, and `P_- P_+ = 0`. -/
theorem kottwitzSplit_idem_orthog {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (U : KottwitzUnitPair R) {J : Matrix (Fin n) (Fin n) R}
    (hJ : PappasSignatureEndo (kottwitzUnitToPair U) J) :
    kottwitzMinusProj U J * kottwitzMinusProj U J = kottwitzMinusProj U J ∧
      kottwitzPlusProj U J * kottwitzPlusProj U J = kottwitzPlusProj U J ∧
      kottwitzPlusProj U J * kottwitzMinusProj U J = 0 ∧
      kottwitzMinusProj U J * kottwitzPlusProj U J = 0 := by
  have hm : kottwitzMinusProj U J * kottwitzMinusProj U J = kottwitzMinusProj U J := by
    rw [pappasWedgeZero_mul_self (pappasWedgeZero_minusProj U hJ),
      (kottwitzSplit_traces hn U hJ).1, one_smul]
  have hpm : kottwitzPlusProj U J * kottwitzMinusProj U J = 0 := by
    unfold kottwitzPlusProj
    rw [Matrix.sub_mul, Matrix.one_mul, hm, sub_self]
  have hmp : kottwitzMinusProj U J * kottwitzPlusProj U J = 0 := by
    unfold kottwitzPlusProj
    rw [Matrix.mul_sub, Matrix.mul_one, hm, sub_self]
  refine ⟨hm, ?_, hpm, hmp⟩
  calc
    kottwitzPlusProj U J * kottwitzPlusProj U J
        = kottwitzPlusProj U J * (1 - kottwitzMinusProj U J) := rfl
    _ = kottwitzPlusProj U J := by rw [Matrix.mul_sub, Matrix.mul_one, hpm, sub_zero]

/-- Master rank-one wedge theorem over a field `K`: every nonzero matrix `M ∈ M_n(K)` satisfying
`PappasWedgeZero M` has linear range of exact dimension `1`. -/
theorem pappasWedgeZero_finrank_range {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hW : PappasWedgeZero M) (hM : M ≠ 0) :
    Module.finrank K (LinearMap.range (Matrix.toLin' M)) = 1 := by
  have hex : ∃ i₀ j₀ : Fin n, M i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hM (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  let w : Fin n → K := Matrix.toLin' M (Pi.single j₀ 1)
  have hw_apply (i : Fin n) : w i = M i j₀ := by simp [w, Matrix.toLin'_apply]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h0 : w i₀ = 0 := congrFun hw0 i₀
    rw [hw_apply i₀] at h0
    exact hij₀ h0
  have hspan : LinearMap.range (Matrix.toLin' M) = Submodule.span K {w} := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨(M i₀ j₀)⁻¹ * (Matrix.toLin' M x) i₀, ?_⟩
      ext i
      rw [Pi.smul_apply, smul_eq_mul, hw_apply i]
      have hsum : (Matrix.toLin' M x) i * M i₀ j₀ = M i j₀ * (Matrix.toLin' M x) i₀ := by
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmin : M i k * M i₀ j₀ = M i j₀ * M i₀ k := sub_eq_zero.mp (hW i i₀ k j₀)
        calc
          M i k * x k * M i₀ j₀ = (M i k * M i₀ j₀) * x k := by ring
          _ = M i j₀ * (M i₀ k * x k) := by
            rw [hmin]
            ring
      calc
        (M i₀ j₀)⁻¹ * (Matrix.toLin' M x) i₀ * M i j₀
            = (M i₀ j₀)⁻¹ * (M i j₀ * (Matrix.toLin' M x) i₀) := by ring
        _ = (M i₀ j₀)⁻¹ * ((Matrix.toLin' M x) i * M i₀ j₀) := by rw [← hsum]
        _ = ((M i₀ j₀)⁻¹ * M i₀ j₀) * (Matrix.toLin' M x) i := by ring
        _ = (Matrix.toLin' M x) i := by rw [inv_mul_cancel₀ hij₀, one_mul]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨Pi.single j₀ 1, rfl⟩
  rw [hspan]
  exact finrank_span_singleton hw_ne

/-- Over a field `K`, the ranges of `kottwitzPlusProj U J` and `kottwitzMinusProj U J` form an
internal direct-sum decomposition `IsCompl` of `K^n`. -/
theorem kottwitzPlusMinus_isCompl {K : Type*} [Field K] {n : ℕ}
    (U : KottwitzUnitPair K) {J : Matrix (Fin n) (Fin n) K}
    (hJ : PappasSignatureEndo (kottwitzUnitToPair U) J) :
    IsCompl
      (LinearMap.range (Matrix.toLin' (kottwitzPlusProj U J)))
      (LinearMap.range (Matrix.toLin' (kottwitzMinusProj U J))) := by
  have hio := kottwitzSplit_idem_orthog (kottwitzPolyEndo_two_le hJ.1) U hJ
  constructor
  · rw [Submodule.disjoint_def]
    rintro z ⟨u, rfl⟩ ⟨v, hv⟩
    have h1 :
        Matrix.toLin' (kottwitzMinusProj U J) (Matrix.toLin' (kottwitzPlusProj U J) u) = 0 := by
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hio.2.2.2,
        Matrix.zero_mulVec]
    have h2 : Matrix.toLin' (kottwitzMinusProj U J) (Matrix.toLin' (kottwitzMinusProj U J) v) =
        Matrix.toLin' (kottwitzMinusProj U J) v := by
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hio.1]
    rw [← hv, h2] at h1
    rw [← hv, h1]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    rw [Submodule.mem_sup]
    refine ⟨Matrix.toLin' (kottwitzPlusProj U J) x, ⟨x, rfl⟩,
      Matrix.toLin' (kottwitzMinusProj U J) x, ⟨x, rfl⟩, ?_⟩
    rw [← LinearMap.add_apply, ← map_add, kottwitzPlus_add_minus, Matrix.toLin'_one,
      LinearMap.id_apply]

/-- Over a field `K`, the unramified Hodge-Lie projectors `kottwitzMinusProj U J` and
`kottwitzPlusProj U J` have exact range dimensions `1` and `n - 1` (with `2 ≤ n` deduced). -/
theorem kottwitzSplit_finranks {K : Type*} [Field K] {n : ℕ}
    (U : KottwitzUnitPair K) {J : Matrix (Fin n) (Fin n) K}
    (hJ : PappasSignatureEndo (kottwitzUnitToPair U) J) :
    2 ≤ n ∧
      Module.finrank K (LinearMap.range (Matrix.toLin' (kottwitzMinusProj U J))) = 1 ∧
      Module.finrank K (LinearMap.range (Matrix.toLin' (kottwitzPlusProj U J))) = n - 1 := by
  have hn : 2 ≤ n := kottwitzPolyEndo_two_le hJ.1
  have htr : (kottwitzMinusProj U J).trace = 1 := (kottwitzSplit_traces hn U hJ).1
  have hminus : Module.finrank K (LinearMap.range (Matrix.toLin' (kottwitzMinusProj U J))) = 1 := by
    refine pappasWedgeZero_finrank_range (pappasWedgeZero_minusProj U hJ) fun h0 ↦ ?_
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  refine ⟨hn, hminus, ?_⟩
  have hsum := Submodule.finrank_add_eq_of_isCompl (kottwitzPlusMinus_isCompl U hJ)
  rw [hminus, Module.finrank_fin_fun K] at hsum
  omega

/-! ### Ramified Fibers (`α = α_bar`), Universal Nilpotency, and Superspecial Stratification -/

/-- Ramified nilpotent endomorphism `N = J - α I_n` attached to `J` at a ramified scalar `α`. -/
def pappasRamifiedNilpotent {R : Type*} [CommRing R] (n : ℕ) (α : R)
    (J : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  pappasShiftMatrix n α J

/-- Universal traceless-wedge nilpotency law over EVERY commutative ring `R`: any `n × n` matrix
`N` satisfying `PappasWedgeZero N` and `N.trace = 0` satisfies `N * N = 0`. -/
theorem pappasTracelessWedge_sq_zero {R : Type*} [CommRing R] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hW : PappasWedgeZero N) (htr : N.trace = 0) : N * N = 0 := by
  rw [pappasWedgeZero_mul_self hW, htr, zero_smul]

/-- Universal ramified square-zero theorem over EVERY commutative ring `R` (Pappas 2000, Thm. 4.5):
at `α = α_bar` (`2 ≤ n`), `N = J - α I_n` has `N.trace = 0`, `N * N = 0`, and `range N ≤ ker N`. -/
theorem pappasRamified_sq_eq_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (α : R)
    {J : Matrix (Fin n) (Fin n) R} (hJ : PappasSignatureEndo (kottwitzRamifiedPair α) J) :
    (pappasRamifiedNilpotent n α J).trace = 0 ∧
      pappasRamifiedNilpotent n α J * pappasRamifiedNilpotent n α J = 0 ∧
      LinearMap.range (Matrix.toLin' (pappasRamifiedNilpotent n α J)) ≤
        LinearMap.ker (Matrix.toLin' (pappasRamifiedNilpotent n α J)) := by
  have htr : (pappasRamifiedNilpotent n α J).trace = 0 := by
    unfold pappasRamifiedNilpotent
    have ht := (kottwitzPolyEndo_trace_det hn hJ.1).2.2
    simp only [kottwitzRamifiedPair, sub_self] at ht
    exact ht
  have hsq : pappasRamifiedNilpotent n α J * pappasRamifiedNilpotent n α J = 0 :=
    pappasTracelessWedge_sq_zero hJ.2.1 htr
  refine ⟨htr, hsq, ?_⟩
  rintro y ⟨x, rfl⟩
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hsq,
    Matrix.zero_mulVec]

/-- Pappas's ramified superspecial locus (`N = J - α I_n = 0`, scalar action `J = α I_n`). -/
def PappasSuperspecial {R : Type*} [CommRing R] {n : ℕ} (α : R)
    (J : Matrix (Fin n) (Fin n) R) : Prop :=
  pappasRamifiedNilpotent n α J = 0

/-- Pappas's smooth ramified locus (`PappasSignatureEndo (α, α) J` with `J - α I_n ≠ 0`). -/
def PappasSmoothRamified {R : Type*} [CommRing R] {n : ℕ} (α : R)
    (J : Matrix (Fin n) (Fin n) R) : Prop :=
  PappasSignatureEndo (kottwitzRamifiedPair α) J ∧ pappasRamifiedNilpotent n α J ≠ 0

/-- `PappasSuperspecial α J` holds if and only if `J` is the scalar matrix `α I_n`. -/
theorem pappasSuperspecial_iff_scalar {R : Type*} [CommRing R] {n : ℕ} (α : R)
    (J : Matrix (Fin n) (Fin n) R) : PappasSuperspecial α J ↔ J = Matrix.scalar (Fin n) α :=
  sub_eq_zero

/-- For `2 ≤ n`, the scalar matrix `α I_n` lies in `PappasSuperspecial α` and satisfies
`PappasSignatureEndo (α, α)`. -/
theorem pappasSuperspecial_scalar_endo {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (α : R) :
    PappasSuperspecial α (Matrix.scalar (Fin n) α) ∧
      PappasSignatureEndo (kottwitzRamifiedPair α) (Matrix.scalar (Fin n) α) := by
  refine ⟨sub_self (Matrix.scalar (Fin n) α), ?_⟩
  have heq : Matrix.scalar (Fin n) α = pappasDiagPelMatrix (kottwitzRamifiedPair α) n := by
    ext i j
    simp only [Matrix.scalar_apply, pappasDiagPelMatrix]
    by_cases hij : i = j
    · subst hij
      simp [pappasStdDiagVec, kottwitzRamifiedPair]
    · simp [hij]
  rw [heq]
  exact (pappasSignatureEndo_diagPelMatrix hn (kottwitzRamifiedPair α)).2.1

/-- On the superspecial locus `PappasSuperspecial α J` over a field `K`, `range(J - α I_n)` has
dimension `0` and `ker(J - α I_n)` jumps to full ambient dimension `n`. -/
theorem pappasSuperspecial_finranks {K : Type*} [Field K] {n : ℕ} (α : K)
    {J : Matrix (Fin n) (Fin n) K} (hS : PappasSuperspecial α J) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (pappasRamifiedNilpotent n α J))) = 0 ∧
      Module.finrank K (LinearMap.ker (Matrix.toLin' (pappasRamifiedNilpotent n α J))) = n := by
  rw [hS, map_zero, LinearMap.range_zero, LinearMap.ker_zero, finrank_bot, finrank_top,
    Module.finrank_fin_fun K]
  exact ⟨rfl, rfl⟩

/-- On the smooth ramified locus `PappasSmoothRamified α J` over a field `K`, `range(J - α I_n)`
has dimension `1` and `ker(J - α I_n)` has dimension `n - 1`, matching the generic fiber. -/
theorem pappasSmoothRamified_finranks {K : Type*} [Field K] {n : ℕ} {α : K}
    {J : Matrix (Fin n) (Fin n) K} (hSm : PappasSmoothRamified α J) :
    2 ≤ n ∧
      Module.finrank K (LinearMap.range (Matrix.toLin' (pappasRamifiedNilpotent n α J))) = 1 ∧
      Module.finrank K (LinearMap.ker (Matrix.toLin' (pappasRamifiedNilpotent n α J))) = n - 1 := by
  have hrng :
      Module.finrank K (LinearMap.range (Matrix.toLin' (pappasRamifiedNilpotent n α J))) = 1 :=
    pappasWedgeZero_finrank_range hSm.1.2.1 hSm.2
  refine ⟨kottwitzPolyEndo_two_le hSm.1.1, hrng, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' (pappasRamifiedNilpotent n α J))
  rw [hrng, Module.finrank_fin_fun K] at hrn
  omega

/-- Elementary smooth ramified model `α I_n + E_{0, n-1}` on `Fin n` (`2 ≤ n`). -/
def pappasElemRamMatrix {R : Type*} [CommRing R] (n : ℕ) (α : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (if i = j then α else 0) + (if i.val = 0 ∧ j.val + 1 = n then 1 else 0)

/-- Over any nontrivial commutative ring `R` and `2 ≤ n`, `pappasElemRamMatrix n α` lies on the
smooth ramified locus `PappasSmoothRamified α`. -/
theorem pappasSmoothRamified_elemMatrix {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 2 ≤ n) (α : R) : PappasSmoothRamified α (pappasElemRamMatrix n α) := by
  have hut : (pappasElemRamMatrix n α).IsUpperTriangular := by
    intro i j hij
    have hij' : j.val < i.val := hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ (i.val = 0 ∧ j.val + 1 = n) := fun ⟨hi0, _⟩ ↦ by omega
    simp only [pappasElemRamMatrix, Matrix.of_apply, hne, hnot, ↓reduceIte, add_zero]
  have hpoly : KottwitzPolyEndo (kottwitzRamifiedPair α) (pappasElemRamMatrix n α) := by
    unfold KottwitzPolyEndo kottwitzRamifiedPair
    rw [Matrix.charpoly_of_isUpperTriangular _ hut, kottwitzSignaturePoly_ramified hn α]
    have hdiag (i : Fin n) : pappasElemRamMatrix n α i i = α := by
      have hnot : ¬ (i.val = 0 ∧ i.val + 1 = n) := fun ⟨hi0, hin⟩ ↦ by omega
      simp only [pappasElemRamMatrix, Matrix.of_apply, hnot, ↓reduceIte, add_zero]
    simp only [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let F : PappasRankOneFactor R n :=
    { colVec := fun i ↦ if i.val = 0 then 1 else 0
      rowVec := fun j ↦ if j.val + 1 = n then 1 else 0 }
  have hshift : pappasRamifiedNilpotent n α (pappasElemRamMatrix n α) = pappasOuterMatrix F := by
    ext i j
    unfold pappasRamifiedNilpotent pappasShiftMatrix pappasElemRamMatrix pappasOuterMatrix F
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.scalar_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ (i.val = 0 ∧ i.val + 1 = n) := fun ⟨hi0, hin⟩ ↦ by omega
      simp only [hnot, ↓reduceIte, Matrix.diagonal_apply_eq]
      by_cases hi : i.val = 0
      · have h1n : ¬ (1 = n) := by omega
        simp only [hi, h1n, ↓reduceIte]
        ring
      · simp only [hi, ↓reduceIte]
        ring
    · simp only [hij, ↓reduceIte, zero_add, Matrix.diagonal_apply_ne _ hij, sub_zero]
      by_cases hi : i.val = 0
      · by_cases hj : j.val + 1 = n
        · simp only [hi, hj, and_self, ↓reduceIte, mul_one]
        · simp only [hi, hj, and_false, ↓reduceIte, mul_zero]
      · simp only [hi, false_and, ↓reduceIte, zero_mul]
  refine ⟨pappasSignatureEndo_of_poly_wedge hn hpoly ?_, ?_⟩
  · change PappasWedgeZero (pappasRamifiedNilpotent n α (pappasElemRamMatrix n α))
    rw [hshift]
    exact (pappasOuterMatrix_wedge_and_trace F).1
  · rw [hshift]
    intro h0
    let i0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨n - 1, by omega⟩
    have hentry : pappasOuterMatrix F i0 j1 = 0 := congrFun (congrFun h0 i0) j1
    have hi0 : i0.val = 0 := rfl
    have hj1 : j1.val + 1 = n := by
      dsimp only [j1]
      omega
    simp only [pappasOuterMatrix, Matrix.of_apply, F, hi0, hj1, ↓reduceIte, mul_one] at hentry
    exact one_ne_zero hentry

/-! ### Closed Ground Realizations and Sharpness Counterexamples -/

private theorem matrix2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h : (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1) ∧ (A 1 0 = B 1 0 ∧ A 1 1 = B 1 1)) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h.1.1, h.1.2]
  · fin_cases j
    exacts [h.2.1, h.2.2]

private theorem matrix3_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h0 : A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2)
    (h1 : A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2)
    (h2 : A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h0.1, h0.2.1, h0.2.2]
  · fin_cases j
    exacts [h1.1, h1.2.1, h1.2.2]
  · fin_cases j
    exacts [h2.1, h2.2.1, h2.2.2]

/-- Closed ground `KottwitzPair` `(3, 1)` over `ℚ`. -/
def kottwitzGroundPairRat : KottwitzPair ℚ := { alpha := 3, alphaBar := 1 }

/-- Closed `0`-binder verification of coordinates, trace, norm, and separation on
`kottwitzGroundPairRat`. -/
theorem kottwitzGroundPairRat_invariants :
    (kottwitzGroundPairRat : KottwitzPair ℚ).alpha = 3 ∧
      kottwitzGroundPairRat.alphaBar = 1 ∧
      kottwitzTrace kottwitzGroundPairRat = 4 ∧
      kottwitzNorm kottwitzGroundPairRat + kottwitzSep kottwitzGroundPairRat = 5 :=
  ⟨rfl, rfl, by norm_num [kottwitzTrace, kottwitzGroundPairRat],
    by norm_num [kottwitzNorm, kottwitzSep, kottwitzGroundPairRat]⟩

/-- Closed ground ramified `KottwitzPair` `(2, 2)` over `ZMod 3`. -/
def kottwitzGroundRamPairMod3 : KottwitzPair (ZMod 3) := { alpha := 2, alphaBar := 2 }

/-- Closed `0`-binder verification of fields and ramification for `kottwitzGroundRamPairMod3`. -/
theorem kottwitzGroundRamPairMod3_ramified :
    (kottwitzGroundRamPairMod3 : KottwitzPair (ZMod 3)).alpha = 2 ∧
      kottwitzGroundRamPairMod3.alphaBar = 2 ∧
      KottwitzRamified kottwitzGroundRamPairMod3 ∧
      kottwitzDisc kottwitzGroundRamPairMod3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Closed ground unramified `KottwitzUnitPair` over `ℚ` with `α = 3`, `u = 2`, `α_bar = 1`. -/
def kottwitzGroundUnitRat : KottwitzUnitPair ℚ where
  alpha := 3
  sepUnit :=
    { val := 2, inv := 2⁻¹,
      val_inv := mul_inv_cancel₀ two_ne_zero, inv_val := inv_mul_cancel₀ two_ne_zero }

/-- Closed `0`-binder verification of every field of `kottwitzGroundUnitRat`. -/
theorem kottwitzGroundUnitRat_fields :
    (kottwitzGroundUnitRat : KottwitzUnitPair ℚ).alpha = 3 ∧
      (kottwitzGroundUnitRat.sepUnit : ℚ) = 2 ∧
      kottwitzGroundUnitRat.sepUnit.inv = 1 / 2 ∧
      kottwitzUnitAlphaBar kottwitzGroundUnitRat = 1 :=
  ⟨rfl, rfl, by norm_num [kottwitzGroundUnitRat],
    by norm_num [kottwitzUnitAlphaBar, kottwitzGroundUnitRat]⟩

/-- Closed ground unramified `KottwitzUnitPair` over `ZMod 5` with `α = 4`, `u = 3`, `α_bar = 1`. -/
def kottwitzGroundUnitMod5 : KottwitzUnitPair (ZMod 5) where
  alpha := 4
  sepUnit := { val := 3, inv := 2, val_inv := rfl, inv_val := rfl }

/-- Closed `0`-binder verification of every field of `kottwitzGroundUnitMod5`. -/
theorem kottwitzGroundUnitMod5_fields :
    (kottwitzGroundUnitMod5 : KottwitzUnitPair (ZMod 5)).alpha = 4 ∧
      (kottwitzGroundUnitMod5.sepUnit : ZMod 5) = 3 ∧
      kottwitzGroundUnitMod5.sepUnit.inv = 2 ∧
      kottwitzUnitAlphaBar kottwitzGroundUnitMod5 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Non-diagonal rank-one factor `c = (1, 1, 0)ᵀ`, `r = (-2, 0, 2)` in `ℚ³`. -/
def pappasGroundFactorRat3 : PappasRankOneFactor ℚ 3 :=
  { colVec := ![1, 1, 0], rowVec := ![-2, 0, 2] }

/-- Closed `0`-binder verification of `colVec`, `rowVec`, and trace of `pappasGroundFactorRat3`. -/
theorem pappasGroundFactorRat3_fields :
    (pappasGroundFactorRat3 : PappasRankOneFactor ℚ 3).colVec 0 = 1 ∧
      pappasGroundFactorRat3.colVec 1 = 1 ∧
      pappasGroundFactorRat3.rowVec 2 = 2 ∧
      (pappasOuterMatrix pappasGroundFactorRat3).trace = -2 := by
  refine ⟨rfl, rfl, by norm_num [pappasGroundFactorRat3], ?_⟩
  rw [(pappasOuterMatrix_wedge_and_trace pappasGroundFactorRat3).2, Fin.sum_univ_three]
  norm_num [pappasGroundFactorRat3]

/-- Non-diagonal signature `(2, 1)` PEL operator `3 I_3 + c rᵀ` over `ℚ`. -/
def pappasGroundPelRat3 : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.scalar (Fin 3) (3 : ℚ) + pappasOuterMatrix pappasGroundFactorRat3

private theorem pappasGroundPelRat3_eq_conj :
    ∃ g : Matrix.GeneralLinearGroup (Fin 3) ℚ,
      pappasGroundPelRat3 = g.1 *
        pappasDiagPelMatrix (kottwitzUnitToPair kottwitzGroundUnitRat) 3 * (g⁻¹).1 := by
  refine ⟨{ val := Matrix.of ![![1, 0, 1], ![1, 1, 1], ![0, 0, 1]]
            inv := Matrix.of ![![1, 0, -1], ![-1, 1, 0], ![0, 0, 1]]
            val_inv := matrix3_ext (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
              (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
              (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
            inv_val := matrix3_ext (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
              (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
              (by norm_num [Matrix.mul_apply, Fin.sum_univ_three]) }, ?_⟩
  refine matrix3_ext ?_ ?_ ?_
  · norm_num [pappasGroundPelRat3, pappasOuterMatrix, pappasGroundFactorRat3, pappasDiagPelMatrix,
      pappasStdDiagVec, kottwitzUnitToPair, kottwitzUnitAlphaBar, kottwitzGroundUnitRat,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · norm_num [pappasGroundPelRat3, pappasOuterMatrix, pappasGroundFactorRat3, pappasDiagPelMatrix,
      pappasStdDiagVec, kottwitzUnitToPair, kottwitzUnitAlphaBar, kottwitzGroundUnitRat,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · norm_num [pappasGroundPelRat3, pappasOuterMatrix, pappasGroundFactorRat3, pappasDiagPelMatrix,
      pappasStdDiagVec, kottwitzUnitToPair, kottwitzUnitAlphaBar, kottwitzGroundUnitRat,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- Closed `0`-binder verification that `pappasGroundPelRat3` is non-diagonal and satisfies
`KottwitzPolyEndo`, `PappasSignatureEndo`, and quadratic minimal-polynomial annihilation. -/
theorem pappasGroundPelRat3_verified :
    pappasGroundPelRat3 1 0 = -2 ∧
      KottwitzPolyEndo (kottwitzUnitToPair kottwitzGroundUnitRat) pappasGroundPelRat3 ∧
      PappasSignatureEndo (kottwitzUnitToPair kottwitzGroundUnitRat) pappasGroundPelRat3 ∧
      pappasShiftMatrix 3 3 pappasGroundPelRat3 *
        pappasShiftMatrix 3 1 pappasGroundPelRat3 = 0 := by
  have hpel :
      PappasSignatureEndo (kottwitzUnitToPair kottwitzGroundUnitRat) pappasGroundPelRat3 := by
    obtain ⟨g, hg⟩ := pappasGroundPelRat3_eq_conj
    rw [hg, pappasSignatureEndo_conj_gl]
    exact (pappasSignatureEndo_diagPelMatrix (by omega)
      (kottwitzUnitToPair kottwitzGroundUnitRat)).2.1
  refine ⟨by norm_num [pappasGroundPelRat3, pappasOuterMatrix, pappasGroundFactorRat3],
    hpel.1, hpel, ?_⟩
  have hquad := (pappasSignatureEndo_quad_zero (by omega) hpel).1
  have ha : (kottwitzUnitToPair kottwitzGroundUnitRat).alpha = 3 := rfl
  have hb : (kottwitzUnitToPair kottwitzGroundUnitRat).alphaBar = 1 :=
    kottwitzGroundUnitRat_fields.2.2.2
  rw [ha, hb] at hquad
  exact hquad

/-- Closed ground `KottwitzHodgeSplitting` on `ℚ³` for `pappasGroundPelRat3`. -/
def kottwitzGroundSplitRat3 : KottwitzHodgeSplitting ℚ 3 :=
  kottwitzMakeSplitting kottwitzGroundUnitRat pappasGroundPelRat3

/-- Closed `0`-binder verification of `projPlus`, `projMinus`, and `(2, 1)` eigenspace dimensions
for `kottwitzGroundSplitRat3`. -/
theorem kottwitzGroundSplitRat3_verified :
    (kottwitzGroundSplitRat3 : KottwitzHodgeSplitting ℚ 3).projMinus 0 2 = -1 ∧
      kottwitzGroundSplitRat3.projPlus 0 2 = 1 ∧
      Module.finrank ℚ (LinearMap.range (Matrix.toLin' kottwitzGroundSplitRat3.projPlus)) = 2 ∧
      Module.finrank ℚ (LinearMap.range (Matrix.toLin' kottwitzGroundSplitRat3.projMinus)) = 1 := by
  have hfr := kottwitzSplit_finranks kottwitzGroundUnitRat pappasGroundPelRat3_verified.2.2.1
  refine ⟨?_, ?_, hfr.2.2, hfr.2.1⟩
  · norm_num [kottwitzGroundSplitRat3, kottwitzMakeSplitting, kottwitzMinusProj,
      kottwitzGroundUnitRat, pappasShiftMatrix, pappasGroundPelRat3, pappasOuterMatrix,
      pappasGroundFactorRat3]
  · norm_num [kottwitzGroundSplitRat3, kottwitzMakeSplitting, kottwitzPlusProj, kottwitzMinusProj,
      kottwitzGroundUnitRat, pappasShiftMatrix, pappasGroundPelRat3, pappasOuterMatrix,
      pappasGroundFactorRat3]

/-- Non-diagonal swap PEL operator with rows `(0, 1)` and `(1, 0)` over `ZMod 5`. -/
def pappasGroundPelMod5 : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![0, 1], ![1, 0]]

/-- Closed ground `KottwitzHodgeSplitting` over `ZMod 5` at `n = 2` for `pappasGroundPelMod5`. -/
def kottwitzGroundSplitMod5 : KottwitzHodgeSplitting (ZMod 5) 2 :=
  kottwitzMakeSplitting kottwitzGroundUnitMod5 pappasGroundPelMod5

/-- Closed `0`-binder verification of `PappasSignatureEndo` and `kottwitzGroundSplitMod5` fields
(`projPlus`, `projMinus`, and spectral reconstruction) over `ZMod 5`. -/
theorem kottwitzGroundSplitMod5_verified :
    PappasSignatureEndo (kottwitzUnitToPair kottwitzGroundUnitMod5) pappasGroundPelMod5 ∧
      (kottwitzGroundSplitMod5 : KottwitzHodgeSplitting (ZMod 5) 2).projMinus 0 1 = 3 ∧
      kottwitzGroundSplitMod5.projPlus 0 1 = 2 ∧
      (4 : ZMod 5) • kottwitzGroundSplitMod5.projPlus +
        (1 : ZMod 5) • kottwitzGroundSplitMod5.projMinus = pappasGroundPelMod5 := by
  let g5 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) :=
    { val := Matrix.of ![![1, 1], ![1, 4]]
      inv := Matrix.of ![![3, 3], ![3, 2]]
      val_inv := matrix2_ext (by
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
        exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
      inv_val := matrix2_ext (by
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
        exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) }
  have hconj : pappasGroundPelMod5 =
      g5.1 * pappasDiagPelMatrix (kottwitzUnitToPair kottwitzGroundUnitMod5) 2 * (g5⁻¹).1 :=
    matrix2_ext (by
      norm_num [g5, pappasGroundPelMod5, pappasDiagPelMatrix, pappasStdDiagVec,
        kottwitzUnitToPair, kottwitzUnitAlphaBar, kottwitzGroundUnitMod5, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
  have hpel :
      PappasSignatureEndo (kottwitzUnitToPair kottwitzGroundUnitMod5) pappasGroundPelMod5 := by
    rw [hconj, pappasSignatureEndo_conj_gl]
    exact (pappasSignatureEndo_diagPelMatrix (by omega)
      (kottwitzUnitToPair kottwitzGroundUnitMod5)).2.1
  have hspec := kottwitzSpectral_decomp kottwitzGroundUnitMod5 pappasGroundPelMod5
  have ha : kottwitzGroundUnitMod5.alpha = 4 := rfl
  rw [ha, kottwitzGroundUnitMod5_fields.2.2.2] at hspec
  exact ⟨hpel, rfl, rfl, hspec⟩

/-- Non-zero ramified rank-one factor `c = (1, 2)ᵀ`, `r = (1, 1)` over `ZMod 3` at `n = 2`. -/
def pappasGroundRamFactorMod3 : PappasRankOneFactor (ZMod 3) 2 :=
  { colVec := ![1, 2], rowVec := ![1, 1] }

/-- Non-diagonal smooth ramified PEL operator `2 I_2 + c rᵀ` over `ZMod 3` at `α = α_bar = 2`. -/
def pappasGroundRamPelMod3 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.scalar (Fin 2) (2 : ZMod 3) + pappasOuterMatrix pappasGroundRamFactorMod3

/-- Closed `0`-binder verification that `pappasGroundRamPelMod3` lies on `PappasSmoothRamified`
with square-zero nilpotent shift over `ZMod 3`. -/
theorem pappasGroundRamPelMod3_verified :
    (pappasGroundRamFactorMod3 : PappasRankOneFactor (ZMod 3) 2).colVec 1 = 2 ∧
      pappasGroundRamFactorMod3.rowVec 0 = 1 ∧
      PappasSmoothRamified (2 : ZMod 3) pappasGroundRamPelMod3 ∧
      pappasRamifiedNilpotent 2 2 pappasGroundRamPelMod3 *
        pappasRamifiedNilpotent 2 2 pappasGroundRamPelMod3 = 0 := by
  let g3 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    { val := Matrix.of ![![1, 1], ![2, 0]]
      inv := Matrix.of ![![0, 2], ![1, 1]]
      val_inv := matrix2_ext (by
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
        exact ⟨rfl, rfl⟩)
      inv_val := matrix2_ext (by
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
        exact ⟨rfl, rfl⟩) }
  have hconj : pappasGroundRamPelMod3 = g3.1 * pappasElemRamMatrix 2 (2 : ZMod 3) * (g3⁻¹).1 :=
    matrix2_ext (by
      norm_num [g3, pappasGroundRamPelMod3, pappasOuterMatrix, pappasGroundRamFactorMod3,
        pappasElemRamMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail]
      exact ⟨rfl, rfl⟩)
  have hne : pappasRamifiedNilpotent 2 2 pappasGroundRamPelMod3 ≠ 0 := by
    intro h0
    have hentry : pappasRamifiedNilpotent 2 2 pappasGroundRamPelMod3 0 1 = 0 :=
      congrFun (congrFun h0 0) 1
    norm_num [pappasRamifiedNilpotent, pappasShiftMatrix, pappasGroundRamPelMod3,
      pappasOuterMatrix, pappasGroundRamFactorMod3] at hentry
  have hsm : PappasSmoothRamified (2 : ZMod 3) pappasGroundRamPelMod3 := by
    refine ⟨?_, hne⟩
    rw [hconj, pappasSignatureEndo_conj_gl]
    exact (pappasSmoothRamified_elemMatrix (by omega) (2 : ZMod 3)).1
  exact ⟨rfl, rfl, hsm, (pappasRamified_sq_eq_zero (by omega) (2 : ZMod 3) hsm.1).2.1⟩

/-- Regular `3 × 3` nilpotent Jordan block with superdiagonal ones, witnessing failure of
Kottwitz's naive characteristic-polynomial condition to force `N² = 0` or `⋀² N = 0` at `n = 3`. -/
def pappasJordanNilpotent (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]

private theorem pappasJordanNilpotent_upper {R : Type*} [CommRing R] :
    (pappasJordanNilpotent R).IsUpperTriangular := by
  intro i j hij
  fin_cases i
  · exact (Nat.not_lt_zero j.val hij).elim
  · fin_cases j
    exacts [rfl, (lt_irrefl _ hij).elim, (Nat.not_lt.mpr (by omega : 1 ≤ 2) hij).elim]
  · fin_cases j
    exacts [rfl, rfl, (lt_irrefl _ hij).elim]

/-- Over EVERY nontrivial commutative ring `R`, `pappasJordanNilpotent R` satisfies
`KottwitzPolyEndo` (`charpoly = X³`), yet `pappasTwoMinor J 0 1 1 2 = 1` and `J² ≠ 0`. -/
theorem kottwitzPolyEndo_jordanNilpotent (R : Type*) [CommRing R] [Nontrivial R] :
    KottwitzPolyEndo (kottwitzRamifiedPair (0 : R)) (pappasJordanNilpotent R) ∧
      pappasTwoMinor (pappasJordanNilpotent R) 0 1 1 2 = 1 ∧
      pappasJordanNilpotent R * pappasJordanNilpotent R ≠ 0 := by
  have hpoly : KottwitzPolyEndo (kottwitzRamifiedPair (0 : R)) (pappasJordanNilpotent R) := by
    unfold KottwitzPolyEndo kottwitzRamifiedPair
    rw [Matrix.charpoly_of_isUpperTriangular _ pappasJordanNilpotent_upper,
      kottwitzSignaturePoly_ramified (by omega) (0 : R), map_zero, sub_zero]
    have hdiag (i : Fin 3) : pappasJordanNilpotent R i i = 0 := by
      fin_cases i
      exacts [rfl, rfl, rfl]
    simp only [hdiag, map_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmin : pappasTwoMinor (pappasJordanNilpotent R) 0 1 1 2 = 1 := by
    norm_num [pappasTwoMinor, pappasJordanNilpotent]
  refine ⟨hpoly, hmin, fun h0 ↦ ?_⟩
  have hentry : (pappasJordanNilpotent R * pappasJordanNilpotent R) 0 2 = 0 :=
    congrFun (congrFun h0 0) 2
  norm_num [pappasJordanNilpotent, Matrix.mul_apply, Fin.sum_univ_three] at hentry

/-- Sharpness Counterexample 1a (over `ℚ`): at `n = 3` and `α = α_bar = 0`, the Jordan block
`pappasJordanNilpotent ℚ` satisfies `KottwitzPolyEndo`, yet `J² ≠ 0`,
`pappasTwoMinor J 0 1 1 2 = 1`, and `¬ PappasSignatureEndo (0, 0) J`. -/
theorem pappasJordanNilpotent_sharp_rat :
    KottwitzPolyEndo (kottwitzRamifiedPair (0 : ℚ)) (pappasJordanNilpotent ℚ) ∧
      pappasJordanNilpotent ℚ * pappasJordanNilpotent ℚ ≠ 0 ∧
      pappasTwoMinor (pappasJordanNilpotent ℚ) 0 1 1 2 = 1 ∧
      ¬ PappasSignatureEndo (kottwitzRamifiedPair (0 : ℚ)) (pappasJordanNilpotent ℚ) := by
  have hj := kottwitzPolyEndo_jordanNilpotent ℚ
  refine ⟨hj.1, hj.2.2, hj.2.1, fun hpel ↦ ?_⟩
  have h0 := hpel.2.1 0 1 1 2
  have hshift : pappasShiftMatrix 3 (0 : ℚ) (pappasJordanNilpotent ℚ) = pappasJordanNilpotent ℚ :=
    matrix3_ext (by norm_num [pappasShiftMatrix, pappasJordanNilpotent])
      (by norm_num [pappasShiftMatrix, pappasJordanNilpotent])
      (by norm_num [pappasShiftMatrix, pappasJordanNilpotent])
  rw [kottwitzRamifiedPair, hshift, hj.2.1] at h0
  exact one_ne_zero h0

/-- Sharpness Counterexample 1b (over `ZMod 3`): `pappasJordanNilpotent (ZMod 3)` satisfies
`KottwitzPolyEndo` (`charpoly = X³`), yet `J² ≠ 0` and violates `PappasWedgeZero`. -/
theorem pappasJordanNilpotent_sharp_mod3 :
    KottwitzPolyEndo (kottwitzRamifiedPair (0 : ZMod 3)) (pappasJordanNilpotent (ZMod 3)) ∧
      pappasJordanNilpotent (ZMod 3) * pappasJordanNilpotent (ZMod 3) ≠ 0 ∧
      pappasTwoMinor (pappasJordanNilpotent (ZMod 3)) 0 1 1 2 = 1 ∧
      ¬ PappasWedgeZero (pappasJordanNilpotent (ZMod 3)) := by
  have hj := kottwitzPolyEndo_jordanNilpotent (ZMod 3)
  exact ⟨hj.1, hj.2.2, hj.2.1, fun hw ↦ one_ne_zero (hj.2.1 ▸ hw 0 1 1 2)⟩

/-- Sharpness Counterexample 2 (Superspecial Kernel-Dimension Jump at `J = α I_3`): at `n = 3` and
`α = α_bar = 2` over `ℚ`, the smooth ramified point `pappasElemRamMatrix 3 2` has kernel dimension
`2 = n - 1`, whereas at the superspecial point `J = 2 I_3` the kernel dimension jumps to `3`. -/
theorem pappasSuperspecial_jump_rat :
    PappasSuperspecial (2 : ℚ) (Matrix.scalar (Fin 3) (2 : ℚ)) ∧
      Module.finrank ℚ
        (LinearMap.ker
          (Matrix.toLin' (pappasRamifiedNilpotent 3 (2 : ℚ) (pappasElemRamMatrix 3 (2 : ℚ))))) =
        2 ∧
      Module.finrank ℚ
        (LinearMap.ker
          (Matrix.toLin' (pappasRamifiedNilpotent 3 (2 : ℚ) (Matrix.scalar (Fin 3) (2 : ℚ))))) =
        3 ∧
      ¬ PappasSmoothRamified (2 : ℚ) (Matrix.scalar (Fin 3) (2 : ℚ)) := by
  have hse := pappasSuperspecial_scalar_endo (by omega : 2 ≤ 3) (2 : ℚ)
  have hsm := pappasSmoothRamified_elemMatrix (by omega : 2 ≤ 3) (2 : ℚ)
  exact ⟨hse.1, (pappasSmoothRamified_finranks hsm).2.2,
    (pappasSuperspecial_finranks (2 : ℚ) hse.1).2, fun hs ↦ hs.2 hse.1⟩

/-- Wrong-signature `(1, 2)` diagonal matrix `diag(1, -1, -1)` over `ℚ` for `(1, -1)`. -/
def pappasWrongSigMatrix : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, -1, -1]

/-- Sharpness Counterexample 3 (Wrong Signature `(1, 2)` Rejection at `n = 3`): for `P = (1, -1)`
over `ℚ`, `pappasWrongSigMatrix = diag(1, -1, -1)` satisfies `PappasConjEndo P`, yet
`pappasTwoMinor (J - I_3) 1 2 1 2 = 4 ≠ 0`, violating `PappasWedgeZero`. -/
theorem pappasWrongSig_rejected_rat :
    PappasConjEndo ({ alpha := (1 : ℚ), alphaBar := -1 } : KottwitzPair ℚ) pappasWrongSigMatrix ∧
      pappasTwoMinor (pappasShiftMatrix 3 (1 : ℚ) pappasWrongSigMatrix) 1 2 1 2 = 4 ∧
      ¬ PappasWedgeZero (pappasShiftMatrix 3 (1 : ℚ) pappasWrongSigMatrix) ∧
      ¬ PappasSignatureEndo ({ alpha := (1 : ℚ), alphaBar := -1 } : KottwitzPair ℚ)
          pappasWrongSigMatrix := by
  let P : KottwitzPair ℚ := { alpha := 1, alphaBar := -1 }
  have heq : pappasWrongSigMatrix = pappasDiagPelMatrix (kottwitzSwap P) 3 :=
    matrix3_ext
      (by norm_num [pappasWrongSigMatrix, pappasDiagPelMatrix, pappasStdDiagVec, kottwitzSwap, P])
      (by norm_num [pappasWrongSigMatrix, pappasDiagPelMatrix, pappasStdDiagVec, kottwitzSwap, P])
      (by norm_num [pappasWrongSigMatrix, pappasDiagPelMatrix, pappasStdDiagVec, kottwitzSwap, P])
  have hconj : PappasConjEndo P pappasWrongSigMatrix :=
    heq.symm ▸ (pappasSignatureEndo_diagPelMatrix (by omega) P).2.2
  have hmin : pappasTwoMinor (pappasShiftMatrix 3 (1 : ℚ) pappasWrongSigMatrix) 1 2 1 2 = 4 := by
    norm_num [pappasTwoMinor, pappasShiftMatrix, pappasWrongSigMatrix]
  have hnw : ¬ PappasWedgeZero (pappasShiftMatrix 3 (1 : ℚ) pappasWrongSigMatrix) := fun hw ↦ by
    have h0 := hw 1 2 1 2
    rw [hmin] at h0
    norm_num at h0
  exact ⟨hconj, hmin, hnw, fun hsig ↦ hnw hsig.2.1⟩

end AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit

end
