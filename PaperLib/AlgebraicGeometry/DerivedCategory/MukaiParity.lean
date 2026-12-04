module

public import PaperLib.AlgebraicGeometry.RiemannRoch.ToddPolynomial
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Square Root of Todd Class, Mukai Vectors, GRR Compatibility, and Parity Equivalences

Under standard Lean axioms, algebraic infrastructure for truncated square-root Todd classes,
rational Mukai vectors,
Grothendieck–Riemann–Roch Mukai-correspondence compatibility, and parity-preserving cohomology
equivalences on surfaces:

1. **Truncated Todd class and its square root**: `toddTrunc2`, `sqrtToddTrunc2`, the exact
   remainder formula `sqrtToddTrunc2_sq_sub_toddTrunc2`, and
   `(sqrtToddTrunc2 c₁ c₂) ^ 2 = toddTrunc2 c₁ c₂` under degree-`> 2` vanishing (including on
   `2`-dimensional graded rational Chow algebras `IsGradedRatChow`).
2. **Mukai vectors and GRR correspondence compatibility**: `mukaiVector`, the exact degree-`1`
   formula `c₁ - (1/4) • (r • k₁)` (`mukaiVector_deg1_eq`), torsion-canonical simplification
   (`mukaiVector_deg1_eq_of_torsion_canonical`), separation from the naive `-(1/2)` coefficient
   (`mukaiVector_deg1_ne_half_coeff`, `mukaiVector_deg1_erratum_witness`), GRR compatibility
   (`mukaiCorrespondence_comp_eq_of_grr`), and degree-`1` correspondence invariance under torsion
   canonical class (`mukaiCorrespondence_deg1_eq_of_torsion_canonical`).
3. **Graded parity submodules and surface Betti-number invariance**: `gradedEvenSubmodule`,
   `gradedOddSubmodule`, `IsParityPreserving`, `evenLinearEquivOfParityPreserving`,
   `oddLinearEquivOfParityPreserving`, `even_odd_linearEquiv_of_evenParity`, and
   `surface_betti_eq_of_evenParity`.

## Main declarations

- `AlgebraicGeometry.toddTrunc2`, `AlgebraicGeometry.sqrtToddTrunc2`,
  `AlgebraicGeometry.sqrtToddTrunc2_sq_sub_toddTrunc2`,
  `AlgebraicGeometry.sqrtToddTrunc2_sq_eq_toddTrunc2`,
  `AlgebraicGeometry.IsGradedRatChow.sqrtToddTrunc2_sq_eq_toddTrunc2`.
- `AlgebraicGeometry.mukaiVector`, `AlgebraicGeometry.mukaiVector_deg1_eq`,
  `AlgebraicGeometry.mukaiVector_deg1_eq_of_torsion_canonical`,
  `AlgebraicGeometry.mukaiVector_deg1_ne_half_coeff`,
  `AlgebraicGeometry.mukaiVector_deg1_erratum_witness`,
  `AlgebraicGeometry.mukaiCorrespondence_comp_eq_of_grr`,
  `AlgebraicGeometry.mukaiCorrespondence_deg1_eq_of_torsion_canonical`.
- `AlgebraicGeometry.gradedEvenSubmodule`, `AlgebraicGeometry.gradedOddSubmodule`,
  `AlgebraicGeometry.IsParityPreserving`, `AlgebraicGeometry.evenLinearEquivOfParityPreserving`,
  `AlgebraicGeometry.oddLinearEquivOfParityPreserving`,
  `AlgebraicGeometry.even_odd_linearEquiv_of_evenParity`,
  `AlgebraicGeometry.surface_betti_eq_of_evenParity`.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### 1. Square Root of Todd Class, Mukai Vectors, and GRR Compatibility -/

section SqrtToddAndMukai

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- Degree-`≤ 2` truncated Todd class `1 + (1/2) c₁ + (1/12)(c₁^2 + c₂)`. -/
def toddTrunc2 (c₁ c₂ : A) : A := 1 + toddPoly1 c₁ + toddPoly2 c₁ c₂

/-- Definitional unfolding of `toddTrunc2`. -/
theorem toddTrunc2_def (c₁ c₂ : A) : toddTrunc2 c₁ c₂ = 1 + toddPoly1 c₁ + toddPoly2 c₁ c₂ := rfl

/-- Evaluation of `toddTrunc2` at `(0, 0)`. -/
@[simp, grind =] theorem toddTrunc2_zero : toddTrunc2 (0 : A) 0 = 1 := by simp [toddTrunc2]

/-- Functoriality of `toddTrunc2` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_toddTrunc2 (φ : A →ₐ[ℚ] B) (c₁ c₂ : A) :
    φ (toddTrunc2 c₁ c₂) = toddTrunc2 (φ c₁) (φ c₂) := by simp [toddTrunc2]

/-- Degree-`≤ 2` square root of the Todd class `1 + (1/4) c₁ + ((1/96) c₁^2 + (1/24) c₂)`. -/
def sqrtToddTrunc2 (c₁ c₂ : A) : A :=
  1 + (1 / 4 : ℚ) • c₁ + ((1 / 96 : ℚ) • c₁ ^ 2 + (1 / 24 : ℚ) • c₂)

/-- Definitional unfolding of `sqrtToddTrunc2`. -/
theorem sqrtToddTrunc2_def (c₁ c₂ : A) :
    sqrtToddTrunc2 c₁ c₂ = 1 + (1 / 4 : ℚ) • c₁ + ((1 / 96 : ℚ) • c₁ ^ 2 + (1 / 24 : ℚ) • c₂) :=
  rfl

/-- Evaluation of `sqrtToddTrunc2` at `(0, 0)`. -/
@[simp, grind =] theorem sqrtToddTrunc2_zero : sqrtToddTrunc2 (0 : A) 0 = 1 := by
  simp [sqrtToddTrunc2]

/-- Functoriality of `sqrtToddTrunc2` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_sqrtToddTrunc2 (φ : A →ₐ[ℚ] B) (c₁ c₂ : A) :
    φ (sqrtToddTrunc2 c₁ c₂) = sqrtToddTrunc2 (φ c₁) (φ c₂) := by simp [sqrtToddTrunc2]

/-- Exact remainder identity for `(sqrtToddTrunc2 c₁ c₂) ^ 2 - toddTrunc2 c₁ c₂`. -/
theorem sqrtToddTrunc2_sq_sub_toddTrunc2 (c₁ c₂ : A) :
    (sqrtToddTrunc2 c₁ c₂) ^ 2 - toddTrunc2 c₁ c₂ =
      (1 / 192 : ℚ) • c₁ ^ 3 + (1 / 48 : ℚ) • (c₁ * c₂) +
        (1 / 9216 : ℚ) • c₁ ^ 4 + (1 / 1152 : ℚ) • (c₁ ^ 2 * c₂) + (1 / 576 : ℚ) • c₂ ^ 2 := by
  rw [sqrtToddTrunc2, toddTrunc2, toddPoly1_def, toddPoly2_def]; simp only [Algebra.smul_def]
  let s : A := algebraMap ℚ A (1 / 96)
  have hs : (96 : A) * s = 1 := by rw [← map_ofNat (algebraMap ℚ A) 96, ← map_mul]; norm_num
  have hq : ∀ (q : ℚ) (k : ℕ), q = (k : ℚ) * (1 / 96) → algebraMap ℚ A q = k * s := fun q k h ↦ by
    rw [h, map_mul, map_natCast]
  have hq2 : ∀ (q : ℚ) (k : ℕ), q = (k : ℚ) * (1 / 96) ^ 2 → algebraMap ℚ A q = k * s ^ 2 :=
    fun q k h ↦ by rw [h, map_mul, map_natCast, map_pow]
  rw [hq (1 / 4) 24 (by norm_num), hq (1 / 24) 4 (by norm_num), hq (1 / 2) 48 (by norm_num),
    hq (1 / 12) 8 (by norm_num), hq2 (1 / 192) 48 (by norm_num), hq2 (1 / 48) 192 (by norm_num),
    hq2 (1 / 9216) 1 (by norm_num), hq2 (1 / 1152) 8 (by norm_num), hq2 (1 / 576) 16 (by norm_num)]
  change (1 + 24 * s * c₁ + (s * c₁ ^ 2 + 4 * s * c₂)) ^ 2 -
      (1 + 48 * s * c₁ + 8 * s * (c₁ ^ 2 + c₂)) = _
  have hzero : 6 * s * c₁ ^ 2 * (96 * s - 1) = 0 := by rw [hs, sub_self, mul_zero]
  apply sub_eq_zero.mp
  calc _ = 6 * s * c₁ ^ 2 * (96 * s - 1) := by ring
    _ = 0 := hzero

/-- **Square-root Todd identity**: `(sqrtToddTrunc2 c₁ c₂) ^ 2 = toddTrunc2 c₁ c₂` whenever
`c₁ ^ 3 = 0`, `c₁ * c₂ = 0`, `c₂ ^ 2 = 0`. -/
theorem sqrtToddTrunc2_sq_eq_toddTrunc2 {c₁ c₂ : A}
    (hc₁₃ : c₁ ^ 3 = 0) (hc₁₂ : c₁ * c₂ = 0) (hc₂₂ : c₂ ^ 2 = 0) :
    (sqrtToddTrunc2 c₁ c₂) ^ 2 = toddTrunc2 c₁ c₂ := by
  have hc₁₄ : c₁ ^ 4 = 0 := by rw [pow_succ, hc₁₃, zero_mul]
  have hc₁₂₂ : c₁ ^ 2 * c₂ = 0 := by rw [sq, mul_assoc, hc₁₂, mul_zero]
  have hdiff := sqrtToddTrunc2_sq_sub_toddTrunc2 c₁ c₂
  rw [hc₁₃, hc₁₂, hc₁₄, hc₁₂₂, hc₂₂] at hdiff; simp only [smul_zero, add_zero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- On any `2`-dimensional graded rational Chow algebra with `∀ k > 2, C k = ⊥`,
`(sqrtToddTrunc2 c₁ c₂) ^ 2 = toddTrunc2 c₁ c₂` for all `c₁ ∈ C 1`, `c₂ ∈ C 2`. -/
theorem IsGradedRatChow.sqrtToddTrunc2_sq_eq_toddTrunc2 {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow 2 C deg) (hbdd : ∀ k > 2, C k = ⊥)
    {c₁ c₂ : A} (hc₁ : c₁ ∈ C 1) (hc₂ : c₂ ∈ C 2) :
    (sqrtToddTrunc2 c₁ c₂) ^ 2 = toddTrunc2 c₁ c₂ :=
  AlgebraicGeometry.sqrtToddTrunc2_sq_eq_toddTrunc2
    (by have hm := h.pow_mem_of_mem_one hc₁ 3; rwa [hbdd 3 (by decide), Submodule.mem_bot] at hm)
    (by have hm := h.mul_mem hc₁ hc₂; rwa [hbdd 3 (by decide), Submodule.mem_bot] at hm)
    (by have hm : c₂ ^ 2 ∈ C 4 := by simpa [sq] using h.mul_mem hc₂ hc₂
        rwa [hbdd 4 (by decide), Submodule.mem_bot] at hm)

private lemma xbar_pow_ne_zero_in_quot_X_cube {k : ℕ} (hk : k < 3) :
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}) Polynomial.X) ^ k ≠ 0 := by
  intro h0
  have hmem : (Polynomial.X : Polynomial ℚ) ^ k ∈
      Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]; exact h0
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hq0 : q ≠ 0 := by
    rintro rfl; simp only [mul_zero] at hq
    exact pow_ne_zero k (Polynomial.X_ne_zero (R := ℚ)) hq
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_X_pow,
    Polynomial.natDegree_mul (pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℚ))) hq0,
    Polynomial.natDegree_X_pow] at hdeg
  omega

/-- Positive and negative `[Nontrivial]` witnesses for `sqrtToddTrunc2_sq_eq_toddTrunc2`. -/
theorem sqrtToddTrunc2_sq_witness :
    let Q := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}
    let xbar : Q := Ideal.Quotient.mk _ Polynomial.X
    (xbar ^ 2 ≠ 0 ∧ (sqrtToddTrunc2 xbar 0) ^ 2 = toddTrunc2 xbar 0) ∧
      (sqrtToddTrunc2 (Polynomial.X : Polynomial ℚ) 0) ^ 2 ≠ toddTrunc2 Polynomial.X 0 := by
  refine ⟨⟨xbar_pow_ne_zero_in_quot_X_cube (by decide), ?_⟩, fun h ↦ ?_⟩
  · refine sqrtToddTrunc2_sq_eq_toddTrunc2 ?_ (mul_zero _) (zero_pow (by decide))
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_singleton _)
  · have hdiff := sqrtToddTrunc2_sq_sub_toddTrunc2 (Polynomial.X : Polynomial ℚ) 0
    rw [h, sub_self, mul_zero, smul_zero, add_zero, zero_pow (by decide), smul_zero,
      add_zero, mul_zero, smul_zero, add_zero] at hdiff
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 3) hdiff
    simp [Polynomial.coeff_X_pow] at hc

/-- The Mukai vector `v(E) = ch(E) * sqrtTd` in a commutative ring `R`. -/
def mukaiVector {R : Type*} [CommRing R] (ch sqrtTd : R) : R := ch * sqrtTd

/-- Definitional unfolding of `mukaiVector`. -/
theorem mukaiVector_def {R : Type*} [CommRing R] (ch sqrtTd : R) :
    mukaiVector ch sqrtTd = ch * sqrtTd := rfl

/-- Left zero law for `mukaiVector`. -/
@[simp, grind =] theorem mukaiVector_zero_left {R : Type*} [CommRing R] (sqrtTd : R) :
    mukaiVector (0 : R) sqrtTd = 0 := zero_mul sqrtTd

/-- Left additivity of `mukaiVector`. -/
@[simp, grind =] theorem mukaiVector_add_left {R : Type*} [CommRing R] (ch₁ ch₂ sqrtTd : R) :
    mukaiVector (ch₁ + ch₂) sqrtTd = mukaiVector ch₁ sqrtTd + mukaiVector ch₂ sqrtTd :=
  add_mul ch₁ ch₂ sqrtTd

/-- Functoriality of `mukaiVector` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_mukaiVector (φ : A →ₐ[ℚ] B) (ch sqrtTd : A) :
    φ (mukaiVector ch sqrtTd) = mukaiVector (φ ch) (φ sqrtTd) := map_mul φ ch sqrtTd

/-- **Exact degree-`1` Mukai vector formula**: since `c₁(T_X) = -K_X`, `(√td)_1 = -(1/4) K_X`, so
the degree-`1` part of `mukaiVector (r • 1 + c₁ + ch₂) (sqrtToddTrunc2 (-k₁) c₂)` is
`c₁ - (1/4) • (r • k₁)`. -/
theorem mukaiVector_deg1_eq {C : ℕ → Submodule ℚ A}
    (h1 : (1 : A) ∈ C 0) (hmul : ∀ ⦃p q : ℕ⦄ ⦃x y : A⦄, x ∈ C p → y ∈ C q → x * y ∈ C (p + q))
    (proj₁ : A →ₗ[ℚ] A) (hproj₁_id : ∀ ⦃x : A⦄, x ∈ C 1 → proj₁ x = x)
    (hproj₁_zero : ∀ ⦃k : ℕ⦄ ⦃x : A⦄, k ≠ 1 → x ∈ C k → proj₁ x = 0)
    (r : ℚ) {c₁ ch₂ k₁ c₂ : A} (hc₁ : c₁ ∈ C 1) (hch₂ : ch₂ ∈ C 2)
    (hk₁ : k₁ ∈ C 1) (hc₂ : c₂ ∈ C 2) :
    proj₁ (mukaiVector (r • (1 : A) + c₁ + ch₂) (sqrtToddTrunc2 (-k₁) c₂)) =
      c₁ - (1 / 4 : ℚ) • (r • k₁) := by
  have htd₁ : (1 / 4 : ℚ) • (-k₁) ∈ C 1 := Submodule.smul_mem _ _ (neg_mem hk₁)
  have htd₂ : (1 / 96 : ℚ) • (-k₁) ^ 2 + (1 / 24 : ℚ) • c₂ ∈ C 2 :=
    add_mem (Submodule.smul_mem _ _ (by simpa [neg_sq, sq] using hmul hk₁ hk₁))
      (Submodule.smul_mem _ _ hc₂)
  have hexp : mukaiVector (r • (1 : A) + c₁ + ch₂) (sqrtToddTrunc2 (-k₁) c₂) =
      r • (1 : A) + (c₁ + (r • (1 : A)) * ((1 / 4 : ℚ) • (-k₁))) +
        (ch₂ + c₁ * ((1 / 4 : ℚ) • (-k₁)) +
          (r • (1 : A)) * ((1 / 96 : ℚ) • (-k₁) ^ 2 + (1 / 24 : ℚ) • c₂)) +
        (c₁ * ((1 / 96 : ℚ) • (-k₁) ^ 2 + (1 / 24 : ℚ) • c₂) + ch₂ * ((1 / 4 : ℚ) • (-k₁))) +
        ch₂ * ((1 / 96 : ℚ) • (-k₁) ^ 2 + (1 / 24 : ℚ) • c₂) := by
    rw [mukaiVector, sqrtToddTrunc2]; ring
  rw [hexp, map_add, map_add, map_add, map_add,
    hproj₁_zero (by decide) (Submodule.smul_mem _ r h1),
    hproj₁_zero (by decide) (add_mem (add_mem hch₂ (hmul hc₁ htd₁))
      (by simpa [zero_add] using hmul (Submodule.smul_mem _ r h1) htd₂)),
    hproj₁_zero (k := 3) (by decide)
      (add_mem (show _ ∈ C 3 from hmul hc₁ htd₂) (show _ ∈ C 3 from hmul hch₂ htd₁)),
    hproj₁_zero (by decide) (hmul hch₂ htd₂),
    hproj₁_id (add_mem hc₁ (by simpa [zero_add] using hmul (Submodule.smul_mem _ r h1) htd₁))]
  rw [zero_add, add_zero, add_zero, add_zero, smul_mul_assoc, one_mul, smul_neg, smul_neg,
    smul_comm r, ← sub_eq_add_neg]

/-- **Torsion canonical vanishing**: when `k₁` is torsion in a `ℚ`-algebra, the degree-`1` Mukai
component reduces to `c₁`. -/
theorem mukaiVector_deg1_eq_of_torsion_canonical {C : ℕ → Submodule ℚ A}
    (h1 : (1 : A) ∈ C 0) (hmul : ∀ ⦃p q : ℕ⦄ ⦃x y : A⦄, x ∈ C p → y ∈ C q → x * y ∈ C (p + q))
    (proj₁ : A →ₗ[ℚ] A) (hproj₁_id : ∀ ⦃x : A⦄, x ∈ C 1 → proj₁ x = x)
    (hproj₁_zero : ∀ ⦃k : ℕ⦄ ⦃x : A⦄, k ≠ 1 → x ∈ C k → proj₁ x = 0)
    (r : ℚ) {c₁ ch₂ k₁ c₂ : A} (hc₁ : c₁ ∈ C 1) (hch₂ : ch₂ ∈ C 2)
    (hk₁ : k₁ ∈ C 1) (hc₂ : c₂ ∈ C 2) (htors : ∃ n : ℕ, 0 < n ∧ n • k₁ = 0) :
    proj₁ (mukaiVector (r • (1 : A) + c₁ + ch₂) (sqrtToddTrunc2 (-k₁) c₂)) = c₁ := by
  obtain ⟨n, hn_pos, hn_zero⟩ := htors
  have hk0 : k₁ = 0 := by
    have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    have hsm : (n : ℚ) • k₁ = 0 := by simpa [Nat.cast_smul_eq_nsmul] using hn_zero
    calc k₁ = (n : ℚ)⁻¹ • ((n : ℚ) • k₁) := (inv_smul_smul₀ hq k₁).symm
      _ = 0 := by rw [hsm, smul_zero]
  rw [mukaiVector_deg1_eq h1 hmul proj₁ hproj₁_id hproj₁_zero r hc₁ hch₂ hk₁ hc₂, hk0]; simp

/-- In any `ℚ`-module `V`, the exact degree-`1` Mukai coefficient `-(1/4)` differs from `-(1/2)`
whenever `r ≠ 0` and `k₁ ≠ 0`. -/
theorem mukaiVector_deg1_ne_half_coeff {V : Type*} [AddCommGroup V] [Module ℚ V]
    {r : ℚ} {c₁ k₁ : V} (hr : r ≠ 0) (hk₁ : k₁ ≠ 0) :
    c₁ - (1 / 4 : ℚ) • (r • k₁) ≠ c₁ - (1 / 2 : ℚ) • (r • k₁) := by
  intro h
  have h1 : (1 / 4 : ℚ) • (r • k₁) = (1 / 2 : ℚ) • (r • k₁) := sub_right_inj.mp h
  have h2 : ((1 / 2 - 1 / 4 : ℚ) * r) • k₁ = 0 := by
    rw [sub_mul, sub_smul, mul_smul, mul_smul, h1, sub_self]
  exact hk₁ ((smul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hr))

/-- Concrete `[Nontrivial]` witness in `ℚ[X]/(X^3)` showing that the degree-`1` Mukai component of
`1` with canonical class `k₁ = xbar ≠ 0` equals `-(1/4) • xbar` and differs from `-(1/2) • xbar`. -/
theorem mukaiVector_deg1_erratum_witness :
    let Q := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}
    let xbar : Q := Ideal.Quotient.mk _ Polynomial.X
    ∃ proj₁ : Q →ₗ[ℚ] Q,
      proj₁ 1 = 0 ∧ proj₁ xbar = xbar ∧ proj₁ (xbar ^ 2) = 0 ∧
        xbar ≠ 0 ∧
        proj₁ (mukaiVector (1 : Q) (sqrtToddTrunc2 (-xbar) 0)) = -((1 / 4 : ℚ) • xbar) ∧
        proj₁ (mukaiVector (1 : Q) (sqrtToddTrunc2 (-xbar) 0)) ≠ -((1 / 2 : ℚ) • xbar) := by
  let I : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}
  let Q := Polynomial ℚ ⧸ I
  let xbar : Q := Ideal.Quotient.mk I Polynomial.X
  have hle : I.restrictScalars ℚ ≤ LinearMap.ker (Polynomial.lcoeff ℚ 1) := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    change ((Polynomial.X : Polynomial ℚ) ^ 3 * q).coeff 1 = 0
    rw [Polynomial.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr (by omega)
  let coeff1 : Q →ₗ[ℚ] ℚ := (I.restrictScalars ℚ).liftQ (Polynomial.lcoeff ℚ 1) hle
  let proj₁ : Q →ₗ[ℚ] Q := (LinearMap.toSpanSingleton ℚ Q xbar).comp coeff1
  have hproj_mk : ∀ p : Polynomial ℚ, proj₁ (Ideal.Quotient.mk I p) = p.coeff 1 • xbar :=
    fun _ ↦ rfl
  have h1 : proj₁ 1 = 0 := by simpa [map_one, Polynomial.coeff_one] using hproj_mk 1
  have hx : proj₁ xbar = xbar := by simpa using hproj_mk Polynomial.X
  have hx2 : proj₁ (xbar ^ 2) = 0 := by
    have h := hproj_mk (Polynomial.X ^ 2)
    rw [map_pow, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by decide), zero_smul] at h
    exact h
  have hxne : xbar ≠ 0 := by
    simpa [pow_one] using xbar_pow_ne_zero_in_quot_X_cube (k := 1) (by decide)
  have hval : proj₁ (mukaiVector (1 : Q) (sqrtToddTrunc2 (-xbar) 0)) = -((1 / 4 : ℚ) • xbar) := by
    rw [mukaiVector, one_mul, sqrtToddTrunc2, neg_sq xbar, smul_zero, add_zero, map_add, map_add,
      map_smul, map_smul, map_neg, h1, hx, hx2, smul_zero, add_zero, zero_add, smul_neg]
  have hne : -((1 / 4 : ℚ) • xbar) ≠ -((1 / 2 : ℚ) • xbar) := by
    simpa [zero_sub, one_smul] using
      mukaiVector_deg1_ne_half_coeff (r := (1 : ℚ)) (c₁ := (0 : Q)) one_ne_zero hxne
  exact ⟨proj₁, h1, hx, hx2, hxne, hval, hval.symm ▸ hne⟩

/-- **Mukai-correspondence compatibility from Grothendieck–Riemann–Roch**:
`pr₂_*(pr₁^*(v(a)) * v(P)) = v(Φ_P(a))`. -/
theorem mukaiCorrespondence_comp_eq_of_grr
    {K0X K0Y K0XY AX AY AXY : Type*}
    [CommRing AX] [Algebra ℚ AX] [CommRing AY] [Algebra ℚ AY] [CommRing AXY] [Algebra ℚ AXY]
    (pr₁Pull : AX →ₐ[ℚ] AXY) (pr₂Pull : AY →ₐ[ℚ] AXY) (pr₂Push : AXY →ₗ[ℚ] AY)
    (chX : K0X → AX) (chY : K0Y → AY) (chXY : K0XY → AXY)
    (pr₁PullK : K0X → K0XY) (tensorK : K0XY → K0XY → K0XY) (Phi : K0X → K0Y)
    (tdX sqrtTdX : AX) (sqrtTdY : AY) (sqrtTdXY : AXY)
    (hproj : ∀ (β : AY) (α : AXY), pr₂Push (pr₂Pull β * α) = β * pr₂Push α)
    (hsqrtX : sqrtTdX ^ 2 = tdX)
    (hsqrtXY : sqrtTdXY = pr₁Pull sqrtTdX * pr₂Pull sqrtTdY)
    (P : K0XY) (a : K0X)
    (hch_mul : chXY (tensorK (pr₁PullK a) P) = pr₁Pull (chX a) * chXY P)
    (hgrr : pr₂Push (chXY (tensorK (pr₁PullK a) P) * pr₁Pull tdX) = chY (Phi a)) :
    pr₂Push (pr₁Pull (mukaiVector (chX a) sqrtTdX) * mukaiVector (chXY P) sqrtTdXY) =
      mukaiVector (chY (Phi a)) sqrtTdY := by
  have hrearr :
      pr₁Pull (mukaiVector (chX a) sqrtTdX) * mukaiVector (chXY P) sqrtTdXY =
        pr₂Pull sqrtTdY * ((pr₁Pull (chX a) * chXY P) * pr₁Pull (sqrtTdX ^ 2)) := by
    rw [mukaiVector, mukaiVector, map_mul, hsqrtXY, map_pow, sq]; ring
  rw [hrearr, hproj, hsqrtX, ← hch_mul, hgrr, mul_comm, mukaiVector]

/-- **Degree-`1` Mukai correspondence invariance under torsion canonical class**: in a GRR Mukai
correspondence where `√td_Y = sqrtToddTrunc2 (-k₁) c₂` with torsion `k₁`, any two classes `a, b`
with equal Mukai vectors induce equal degree-`1` Chern classes `c₁_a = c₁_b` on `Phi a` and
`Phi b`. -/
theorem mukaiCorrespondence_deg1_eq_of_torsion_canonical
    {K0X K0Y K0XY AX AY AXY : Type*}
    [CommRing AX] [Algebra ℚ AX] [CommRing AY] [Algebra ℚ AY] [CommRing AXY] [Algebra ℚ AXY]
    (pr₁Pull : AX →ₐ[ℚ] AXY) (pr₂Pull : AY →ₐ[ℚ] AXY) (pr₂Push : AXY →ₗ[ℚ] AY)
    (chX : K0X → AX) (chY : K0Y → AY) (chXY : K0XY → AXY)
    (pr₁PullK : K0X → K0XY) (tensorK : K0XY → K0XY → K0XY) (Phi : K0X → K0Y)
    (tdX sqrtTdX : AX) (sqrtTdXY : AXY)
    {CY : ℕ → Submodule ℚ AY}
    (h1Y : (1 : AY) ∈ CY 0)
    (hmulY : ∀ ⦃p q : ℕ⦄ ⦃x y : AY⦄, x ∈ CY p → y ∈ CY q → x * y ∈ CY (p + q))
    (proj₁Y : AY →ₗ[ℚ] AY) (hproj₁Y_id : ∀ ⦃x : AY⦄, x ∈ CY 1 → proj₁Y x = x)
    (hproj₁Y_zero : ∀ ⦃k : ℕ⦄ ⦃x : AY⦄, k ≠ 1 → x ∈ CY k → proj₁Y x = 0)
    {k₁ c₂ : AY} (hk₁ : k₁ ∈ CY 1) (hc₂ : c₂ ∈ CY 2)
    (htors : ∃ n : ℕ, 0 < n ∧ n • k₁ = 0)
    (hproj : ∀ (β : AY) (α : AXY), pr₂Push (pr₂Pull β * α) = β * pr₂Push α)
    (hsqrtX : sqrtTdX ^ 2 = tdX)
    (hsqrtXY : sqrtTdXY = pr₁Pull sqrtTdX * pr₂Pull (sqrtToddTrunc2 (-k₁) c₂))
    (P : K0XY) {a b : K0X}
    (hch_mul_a : chXY (tensorK (pr₁PullK a) P) = pr₁Pull (chX a) * chXY P)
    (hch_mul_b : chXY (tensorK (pr₁PullK b) P) = pr₁Pull (chX b) * chXY P)
    (hgrr_a : pr₂Push (chXY (tensorK (pr₁PullK a) P) * pr₁Pull tdX) = chY (Phi a))
    (hgrr_b : pr₂Push (chXY (tensorK (pr₁PullK b) P) * pr₁Pull tdX) = chY (Phi b))
    (r_a r_b : ℚ) {c₁_a c₁_b ch₂_a ch₂_b : AY}
    (hc₁_a : c₁_a ∈ CY 1) (hch₂_a : ch₂_a ∈ CY 2)
    (hc₁_b : c₁_b ∈ CY 1) (hch₂_b : ch₂_b ∈ CY 2)
    (hchY_a : chY (Phi a) = r_a • (1 : AY) + c₁_a + ch₂_a)
    (hchY_b : chY (Phi b) = r_b • (1 : AY) + c₁_b + ch₂_b)
    (hv : mukaiVector (chX a) sqrtTdX = mukaiVector (chX b) sqrtTdX) :
    c₁_a = c₁_b := by
  have ha := mukaiCorrespondence_comp_eq_of_grr pr₁Pull pr₂Pull pr₂Push chX chY chXY
    pr₁PullK tensorK Phi tdX sqrtTdX (sqrtToddTrunc2 (-k₁) c₂) sqrtTdXY
    hproj hsqrtX hsqrtXY P a hch_mul_a hgrr_a
  have hb := mukaiCorrespondence_comp_eq_of_grr pr₁Pull pr₂Pull pr₂Push chX chY chXY
    pr₁PullK tensorK Phi tdX sqrtTdX (sqrtToddTrunc2 (-k₁) c₂) sqrtTdXY
    hproj hsqrtX hsqrtXY P b hch_mul_b hgrr_b
  have hPhi : mukaiVector (chY (Phi a)) (sqrtToddTrunc2 (-k₁) c₂) =
      mukaiVector (chY (Phi b)) (sqrtToddTrunc2 (-k₁) c₂) := by
    rw [← ha, ← hb, hv]
  have h1 := congrArg proj₁Y hPhi
  rw [hchY_a, hchY_b,
    mukaiVector_deg1_eq_of_torsion_canonical h1Y hmulY proj₁Y hproj₁Y_id hproj₁Y_zero
      r_a hc₁_a hch₂_a hk₁ hc₂ htors,
    mukaiVector_deg1_eq_of_torsion_canonical h1Y hmulY proj₁Y hproj₁Y_id hproj₁Y_zero
      r_b hc₁_b hch₂_b hk₁ hc₂ htors] at h1
  exact h1

end SqrtToddAndMukai

/-! ### 2. Graded Parity Submodules and Surface Betti-Number Invariance -/

section GradedParity

section LinearEquiv

variable {K HX HY : Type*} [CommSemiring K]
variable [AddCommMonoid HX] [Module K HX] [AddCommMonoid HY] [Module K HY]

/-- Even-degree submodule `⨆ n, G (2 * n)` of an `ℕ`-graded module `G`. -/
def gradedEvenSubmodule (G : ℕ → Submodule K HX) : Submodule K HX := ⨆ n : ℕ, G (2 * n)

/-- Definitional unfolding of `gradedEvenSubmodule`. -/
theorem gradedEvenSubmodule_def (G : ℕ → Submodule K HX) :
    gradedEvenSubmodule G = ⨆ n : ℕ, G (2 * n) := rfl

/-- Odd-degree submodule `⨆ n, G (2 * n + 1)` of an `ℕ`-graded module `G`. -/
def gradedOddSubmodule (G : ℕ → Submodule K HX) : Submodule K HX := ⨆ n : ℕ, G (2 * n + 1)

/-- Definitional unfolding of `gradedOddSubmodule`. -/
theorem gradedOddSubmodule_def (G : ℕ → Submodule K HX) :
    gradedOddSubmodule G = ⨆ n : ℕ, G (2 * n + 1) := rfl

/-- Each even summand `G (2 * n)` lies in `gradedEvenSubmodule G`. -/
theorem le_gradedEvenSubmodule (G : ℕ → Submodule K HX) (n : ℕ) :
    G (2 * n) ≤ gradedEvenSubmodule G := le_iSup (fun m ↦ G (2 * m)) n

/-- Each odd summand `G (2 * n + 1)` lies in `gradedOddSubmodule G`. -/
theorem le_gradedOddSubmodule (G : ℕ → Submodule K HX) (n : ℕ) :
    G (2 * n + 1) ≤ gradedOddSubmodule G := le_iSup (fun m ↦ G (2 * m + 1)) n

/-- A `K`-linear map `f` is *parity-preserving* if it preserves even and odd submodules. -/
def IsParityPreserving (GX : ℕ → Submodule K HX) (GY : ℕ → Submodule K HY)
    (f : HX →ₗ[K] HY) : Prop :=
  (∀ n : ℕ, (GX (2 * n)).map f ≤ gradedEvenSubmodule GY) ∧
    (∀ n : ℕ, (GX (2 * n + 1)).map f ≤ gradedOddSubmodule GY)

/-- Definitional unfolding of `IsParityPreserving`. -/
theorem isParityPreserving_def (GX : ℕ → Submodule K HX) (GY : ℕ → Submodule K HY)
    (f : HX →ₗ[K] HY) :
    IsParityPreserving GX GY f ↔
      (∀ n : ℕ, (GX (2 * n)).map f ≤ gradedEvenSubmodule GY) ∧
        (∀ n : ℕ, (GX (2 * n + 1)).map f ≤ gradedOddSubmodule GY) := Iff.rfl

/-- Characterization of `IsParityPreserving` on the full even and odd submodules. -/
@[simp, grind =] theorem isParityPreserving_iff_map_le (GX : ℕ → Submodule K HX)
    (GY : ℕ → Submodule K HY) (f : HX →ₗ[K] HY) :
    IsParityPreserving GX GY f ↔
      (gradedEvenSubmodule GX).map f ≤ gradedEvenSubmodule GY ∧
        (gradedOddSubmodule GX).map f ≤ gradedOddSubmodule GY :=
  ⟨fun ⟨he, ho⟩ ↦ ⟨by rw [gradedEvenSubmodule, Submodule.map_iSup]; exact iSup_le he,
      by rw [gradedOddSubmodule, Submodule.map_iSup]; exact iSup_le ho⟩,
    fun ⟨he, ho⟩ ↦ ⟨fun n ↦ (Submodule.map_mono (le_gradedEvenSubmodule GX n)).trans he,
      fun n ↦ (Submodule.map_mono (le_gradedOddSubmodule GX n)).trans ho⟩⟩

/-- Restriction of mutually inverse parity-preserving linear maps to the even submodules. -/
def evenLinearEquivOfParityPreserving {GX : ℕ → Submodule K HX} {GY : ℕ → Submodule K HY}
    {f : HX →ₗ[K] HY} {g : HY →ₗ[K] HX}
    (hf : IsParityPreserving GX GY f) (hg : IsParityPreserving GY GX g)
    (hgf : g.comp f = LinearMap.id) (hfg : f.comp g = LinearMap.id) :
    gradedEvenSubmodule GX ≃ₗ[K] gradedEvenSubmodule GY :=
  LinearEquiv.ofLinearMap
    (f.restrict fun _ hx ↦ ((isParityPreserving_iff_map_le GX GY f).mp hf).1 ⟨_, hx, rfl⟩)
    (g.restrict fun _ hy ↦ ((isParityPreserving_iff_map_le GY GX g).mp hg).1 ⟨_, hy, rfl⟩)
    (by ext y; exact DFunLike.congr_fun hfg y.1) (by ext x; exact DFunLike.congr_fun hgf x.1)

/-- Forward evaluation of `evenLinearEquivOfParityPreserving`. -/
@[simp, grind =] theorem evenLinearEquivOfParityPreserving_apply
    {GX : ℕ → Submodule K HX} {GY : ℕ → Submodule K HY}
    {f : HX →ₗ[K] HY} {g : HY →ₗ[K] HX}
    (hf : IsParityPreserving GX GY f) (hg : IsParityPreserving GY GX g)
    (hgf : g.comp f = LinearMap.id) (hfg : f.comp g = LinearMap.id)
    (x : gradedEvenSubmodule GX) :
    (evenLinearEquivOfParityPreserving hf hg hgf hfg x : HY) = f x := rfl

/-- Inverse evaluation of `evenLinearEquivOfParityPreserving`. -/
@[simp, grind =] theorem evenLinearEquivOfParityPreserving_symm_apply
    {GX : ℕ → Submodule K HX} {GY : ℕ → Submodule K HY}
    {f : HX →ₗ[K] HY} {g : HY →ₗ[K] HX}
    (hf : IsParityPreserving GX GY f) (hg : IsParityPreserving GY GX g)
    (hgf : g.comp f = LinearMap.id) (hfg : f.comp g = LinearMap.id)
    (y : gradedEvenSubmodule GY) :
    ((evenLinearEquivOfParityPreserving hf hg hgf hfg).symm y : HX) = g y := rfl

/-- Restriction of mutually inverse parity-preserving linear maps to the odd submodules. -/
def oddLinearEquivOfParityPreserving {GX : ℕ → Submodule K HX} {GY : ℕ → Submodule K HY}
    {f : HX →ₗ[K] HY} {g : HY →ₗ[K] HX}
    (hf : IsParityPreserving GX GY f) (hg : IsParityPreserving GY GX g)
    (hgf : g.comp f = LinearMap.id) (hfg : f.comp g = LinearMap.id) :
    gradedOddSubmodule GX ≃ₗ[K] gradedOddSubmodule GY :=
  LinearEquiv.ofLinearMap
    (f.restrict fun _ hx ↦ ((isParityPreserving_iff_map_le GX GY f).mp hf).2 ⟨_, hx, rfl⟩)
    (g.restrict fun _ hy ↦ ((isParityPreserving_iff_map_le GY GX g).mp hg).2 ⟨_, hy, rfl⟩)
    (by ext y; exact DFunLike.congr_fun hfg y.1) (by ext x; exact DFunLike.congr_fun hgf x.1)

/-- Forward evaluation of `oddLinearEquivOfParityPreserving`. -/
@[simp, grind =] theorem oddLinearEquivOfParityPreserving_apply
    {GX : ℕ → Submodule K HX} {GY : ℕ → Submodule K HY}
    {f : HX →ₗ[K] HY} {g : HY →ₗ[K] HX}
    (hf : IsParityPreserving GX GY f) (hg : IsParityPreserving GY GX g)
    (hgf : g.comp f = LinearMap.id) (hfg : f.comp g = LinearMap.id)
    (x : gradedOddSubmodule GX) :
    (oddLinearEquivOfParityPreserving hf hg hgf hfg x : HY) = f x := rfl

/-- Inverse evaluation of `oddLinearEquivOfParityPreserving`. -/
@[simp, grind =] theorem oddLinearEquivOfParityPreserving_symm_apply
    {GX : ℕ → Submodule K HX} {GY : ℕ → Submodule K HY}
    {f : HX →ₗ[K] HY} {g : HY →ₗ[K] HX}
    (hf : IsParityPreserving GX GY f) (hg : IsParityPreserving GY GX g)
    (hgf : g.comp f = LinearMap.id) (hfg : f.comp g = LinearMap.id)
    (y : gradedOddSubmodule GY) :
    ((oddLinearEquivOfParityPreserving hf hg hgf hfg).symm y : HX) = g y := rfl

end LinearEquiv

section SurfaceBetti

variable {K HX HY : Type*} [Field K]
variable [AddCommGroup HX] [Module K HX] [AddCommGroup HY] [Module K HY]

/-- **Graded parity isomorphism theorem**: mutually inverse parity-preserving `K`-linear maps
preserve `finrank` of both even and odd submodules. -/
theorem even_odd_linearEquiv_of_evenParity {GX : ℕ → Submodule K HX} {GY : ℕ → Submodule K HY}
    {f : HX →ₗ[K] HY} {g : HY →ₗ[K] HX}
    (hf : IsParityPreserving GX GY f) (hg : IsParityPreserving GY GX g)
    (hgf : g.comp f = LinearMap.id) (hfg : f.comp g = LinearMap.id) :
    Module.finrank K (gradedEvenSubmodule GX) = Module.finrank K (gradedEvenSubmodule GY) ∧
      Module.finrank K (gradedOddSubmodule GX) = Module.finrank K (gradedOddSubmodule GY) :=
  ⟨(evenLinearEquivOfParityPreserving hf hg hgf hfg).finrank_eq,
    (oddLinearEquivOfParityPreserving hf hg hgf hfg).finrank_eq⟩

private lemma finrank_gradedEven_surface {G : ℕ → Submodule K HX}
    (hint : DirectSum.IsInternal G) (hbdd : ∀ k > 4, G k = ⊥) [∀ k, FiniteDimensional K (G k)] :
    Module.finrank K (gradedEvenSubmodule G) =
      Module.finrank K (G 0) + Module.finrank K (G 2) + Module.finrank K (G 4) := by
  have heq : gradedEvenSubmodule G = G 0 ⊔ G 2 ⊔ G 4 := by
    refine le_antisymm (iSup_le fun n ↦ ?_) (sup_le (sup_le
      (le_gradedEvenSubmodule G 0) (le_gradedEvenSubmodule G 1)) (le_gradedEvenSubmodule G 2))
    match n with
    | 0 => exact le_sup_of_le_left le_sup_left
    | 1 => exact le_sup_of_le_left le_sup_right
    | 2 => exact le_sup_right
    | n + 3 => rw [hbdd (2 * (n + 3)) (by omega)]; exact bot_le
  have hind := hint.submodule_iSupIndep
  have hd02 : Disjoint (G 0) (G 2) := hind.pairwiseDisjoint (by decide : (0 : ℕ) ≠ 2)
  have hd024 : Disjoint (G 0 ⊔ G 2) (G 4) := Disjoint.mono_left
    (sup_le (le_iSup₂_of_le 0 (by decide) le_rfl) (le_iSup₂_of_le 2 (by decide) le_rfl))
    (hind 4).symm
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (G 0 ⊔ G 2) (G 4)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (G 0) (G 2)
  rw [hd024.eq_bot, finrank_bot, add_zero] at h1
  rw [hd02.eq_bot, finrank_bot, add_zero] at h2
  rw [heq, h1, h2]

private lemma finrank_gradedOdd_surface {G : ℕ → Submodule K HX}
    (hint : DirectSum.IsInternal G) (hbdd : ∀ k > 4, G k = ⊥) [∀ k, FiniteDimensional K (G k)] :
    Module.finrank K (gradedOddSubmodule G) = Module.finrank K (G 1) + Module.finrank K (G 3) := by
  have heq : gradedOddSubmodule G = G 1 ⊔ G 3 := by
    refine le_antisymm (iSup_le fun n ↦ ?_)
      (sup_le (le_gradedOddSubmodule G 0) (le_gradedOddSubmodule G 1))
    match n with
    | 0 => exact le_sup_left
    | 1 => exact le_sup_right
    | n + 2 => rw [hbdd (2 * (n + 2) + 1) (by omega)]; exact bot_le
  have hd13 : Disjoint (G 1) (G 3) :=
    hint.submodule_iSupIndep.pairwiseDisjoint (by decide : (1 : ℕ) ≠ 3)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (G 1) (G 3)
  rw [hd13.eq_bot, finrank_bot, add_zero] at h; rw [heq, h]

/-- **Surface Betti-number invariance under parity-preserving correspondences**: if two `ℕ`-graded
vector spaces supported in degrees `0..4` satisfy surface Poincaré duality (`b₀ = b₄ = 1`,
`b₁ = b₃`), mutually inverse parity-preserving maps force `b₁(X) = b₁(Y)` and `b₂(X) = b₂(Y)`. -/
theorem surface_betti_eq_of_evenParity {GX : ℕ → Submodule K HX} {GY : ℕ → Submodule K HY}
    (hintX : DirectSum.IsInternal GX) (hintY : DirectSum.IsInternal GY)
    (hbddX : ∀ k > 4, GX k = ⊥) (hbddY : ∀ k > 4, GY k = ⊥)
    [∀ k, FiniteDimensional K (GX k)] [∀ k, FiniteDimensional K (GY k)]
    (hb0X : Module.finrank K (GX 0) = 1) (hb4X : Module.finrank K (GX 4) = 1)
    (hpdX : Module.finrank K (GX 1) = Module.finrank K (GX 3))
    (hb0Y : Module.finrank K (GY 0) = 1) (hb4Y : Module.finrank K (GY 4) = 1)
    (hpdY : Module.finrank K (GY 1) = Module.finrank K (GY 3))
    {f : HX →ₗ[K] HY} {g : HY →ₗ[K] HX}
    (hf : IsParityPreserving GX GY f) (hg : IsParityPreserving GY GX g)
    (hgf : g.comp f = LinearMap.id) (hfg : f.comp g = LinearMap.id) :
    Module.finrank K (GX 1) = Module.finrank K (GY 1) ∧
      Module.finrank K (GX 2) = Module.finrank K (GY 2) := by
  obtain ⟨heven, hodd⟩ := even_odd_linearEquiv_of_evenParity hf hg hgf hfg
  rw [finrank_gradedEven_surface hintX hbddX, finrank_gradedEven_surface hintY hbddY,
    hb0X, hb4X, hb0Y, hb4Y] at heven
  rw [finrank_gradedOdd_surface hintX hbddX, finrank_gradedOdd_surface hintY hbddY,
    hpdX, hpdY] at hodd
  omega

/-- Positive and negative `[Nontrivial]` witnesses for `IsParityPreserving` on `Polynomial ℚ`. -/
theorem isParityPreserving_polyHyperplane_witness :
    IsParityPreserving polyHyperplaneCodim polyHyperplaneCodim
      (LinearMap.id (R := ℚ) (M := Polynomial ℚ)) ∧
    ¬ IsParityPreserving polyHyperplaneCodim polyHyperplaneCodim
      (LinearMap.mulLeft ℚ (Polynomial.X : Polynomial ℚ)) := by
  refine ⟨⟨fun n ↦ by simpa using le_gradedEvenSubmodule polyHyperplaneCodim n,
      fun n ↦ by simpa using le_gradedOddSubmodule polyHyperplaneCodim n⟩, fun h ↦ ?_⟩
  have hX : (Polynomial.X : Polynomial ℚ) ∈ gradedEvenSubmodule polyHyperplaneCodim :=
    by simpa using h.1 0 ⟨1, by simpa using X_pow_mem_polyHyperplaneCodim 0, rfl⟩
  have hker : gradedEvenSubmodule polyHyperplaneCodim ≤ LinearMap.ker (Polynomial.lcoeff ℚ 1) := by
    refine iSup_le fun n p hp ↦ ?_
    rcases mem_polyHyperplaneCodim_iff.mp hp with ⟨q, rfl⟩
    change (q • (Polynomial.X : Polynomial ℚ) ^ (2 * n)).coeff 1 = 0
    rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (by omega), smul_zero]
  have h0 : (Polynomial.X : Polynomial ℚ).coeff 1 = 0 := hker hX
  simp at h0

end SurfaceBetti
end GradedParity
end AlgebraicGeometry
