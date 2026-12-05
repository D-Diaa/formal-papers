module

public import PaperLib.Dynamics.Polynomial.HomogeneousResultant

/-!
# Dynamical Belyi Types and Normalized Padé–Jacobi Belyi Maps

This module formalizes combinatorial Belyi types $(d; e_1, e_2, e_3)$, the genus-$0$ single-cycle
Riemann–Hurwitz relation $2d + 1 = e_1 + e_2 + e_3$, abstract Belyi types
$2 \le e_1 \le e_2 \le e_3 \le d$, explicit Padé–Jacobi polynomials
(`PaperLib.Polynomial.padeJacobiQ` and `PaperLib.Polynomial.padeJacobiF1`), the canonical
normalized Belyi rational map pair `(T.belyiP, T.belyiQ)` over $\mathbb{Q}[X]$ satisfying
`T.belyiP = X ^ T.e₁ * T.belyiF1` and `T.belyiP - T.belyiQ = (X - 1) ^ T.e₂ * T.belyiF2`, its
Wronskian differential identity, `Polynomial.IsRationalMapPair`, branch-point normalization on
$\mathbb{P}^1$, uniqueness up to scalar over characteristic-$0$ fields, and explicit formulas for
the polynomial and symmetric Belyi families.

## Main definitions

- `PaperLib.BelyiType`, `PaperLib.BelyiType.IsGenusZeroSingleCycle`,
  `PaperLib.BelyiType.IsAbstractBelyiType`: combinatorial Belyi types, the genus-$0$ single-cycle
  condition, and ordered abstract Belyi types.
- `PaperLib.Polynomial.padeJacobiQ`, `PaperLib.Polynomial.padeJacobiF1`: explicit Padé–Jacobi
  polynomials over any commutative ring.
- `PaperLib.BelyiType.belyiF1`, `PaperLib.BelyiType.belyiF2`, `PaperLib.BelyiType.belyiP`,
  `PaperLib.BelyiType.belyiQ`, `PaperLib.BelyiType.belyiLeadCoeff`: normalized Belyi polynomials
  over $\mathbb{Q}[X]$ with $P(1) = Q(1) = 1$.
- `PaperLib.BelyiType.IsNormalizedBelyiPair`, `PaperLib.BelyiType.polynomialFamilyType`,
  `PaperLib.BelyiType.symmetricFamilyType`, `PaperLib.BelyiType.symmetricFamilyCoeff`: normalized
  Belyi pairs and explicit polynomial/symmetric dynamical Belyi families.

## Main results

- `PaperLib.BelyiType.dvd_X_pow_mul_padeJacobiF1_sub_padeJacobiQ`,
  `PaperLib.BelyiType.wronskian_X_pow_mul_padeJacobiF1_padeJacobiQ`,
  `PaperLib.BelyiType.X_pow_mul_padeJacobiF1_sub_padeJacobiQ_eq`,
  `PaperLib.BelyiType.wronskian_belyiP_belyiQ`,
  `PaperLib.BelyiType.isRationalMapPair_belyiP_belyiQ`,
  `PaperLib.BelyiType.evalP1_belyi_zero`, `PaperLib.BelyiType.evalP1_belyi_one`,
  `PaperLib.BelyiType.evalP1_belyi_infty`: divisibility, Wronskian, and branch-point normalization.
- `PaperLib.BelyiType.IsNormalizedBelyiPair.eq_C_mul_belyiP`,
  `PaperLib.BelyiType.IsNormalizedBelyiPair.eq_C_mul_belyiQ`,
  `PaperLib.BelyiType.IsNormalizedBelyiPair.evalP1_eq`: uniqueness of normalized Belyi pairs.
- `PaperLib.BelyiType.belyiP_polynomialFamilyType`,
  `PaperLib.BelyiType.belyiLeadCoeff_polynomialFamilyType`,
  `PaperLib.BelyiType.evalP1_finite_symmetricFamilyType`: polynomial and symmetric family formulas.

## References

- G. V. Belyi, *On Galois extensions of a maximal cyclotomic field*, Math. USSR-Izv. **14** (1980),
  no. 2, 247–256, `doi:10.1070/im1980v014n02abeh001096`.
- S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia Math.
  Sci. **141**, Springer, Berlin, 2004, `doi:10.1007/978-3-540-38361-1`.
- G. Szegő, *Orthogonal Polynomials*, AMS Colloq. Publ. **23**, Amer. Math. Soc., Providence, RI,
  1939, `doi:10.1090/coll/023`.
- R. L. Benedetto et al., *Current trends and open problems in arithmetic dynamics*, Bull. Amer.
  Math. Soc. **56** (2019), no. 4, 611–685, `doi:10.1090/bull/1665`.
-/

public section

open scoped Polynomial

namespace PaperLib

section BelyiTypeDefs

/-- A combinatorial Belyi type $(d; e_1, e_2, e_3)$ recording degree $d$ and ramification indices
$e_1, e_2, e_3$ above $0, 1, \infty$. -/
@[ext]
structure BelyiType where
  /-- Degree $d$ of the Belyi map. -/
  d : ℕ
  /-- Ramification index $e_1$ at $0$ above $0$. -/
  e₁ : ℕ
  /-- Ramification index $e_2$ at $1$ above $1$. -/
  e₂ : ℕ
  /-- Ramification index $e_3$ at $\infty$ above $\infty$. -/
  e₃ : ℕ
  deriving DecidableEq

namespace BelyiType

/-- Complementary numerator degree $k_1 := d - e_1$. -/
@[expose] def k₁ (T : BelyiType) : ℕ := T.d - T.e₁

lemma k₁_def (T : BelyiType) : T.k₁ = T.d - T.e₁ := rfl

/-- Complementary branch-$1$ degree $k_2 := d - e_2$. -/
@[expose] def k₂ (T : BelyiType) : ℕ := T.d - T.e₂

lemma k₂_def (T : BelyiType) : T.k₂ = T.d - T.e₂ := rfl

/-- Complementary denominator degree $k_3 := d - e_3$. -/
@[expose] def k₃ (T : BelyiType) : ℕ := T.d - T.e₃

lemma k₃_def (T : BelyiType) : T.k₃ = T.d - T.e₃ := rfl

/-- Swapping $(d; e_1, e_2, e_3) \mapsto (d; e_2, e_1, e_3)$, corresponding to $x \mapsto 1 - x$. -/
@[expose] def swapE₁E₂ (T : BelyiType) : BelyiType := ⟨T.d, T.e₂, T.e₁, T.e₃⟩

@[simp, grind =] lemma swapE₁E₂_d (T : BelyiType) : T.swapE₁E₂.d = T.d := rfl

@[simp, grind =] lemma swapE₁E₂_e₁ (T : BelyiType) : T.swapE₁E₂.e₁ = T.e₂ := rfl

@[simp, grind =] lemma swapE₁E₂_e₂ (T : BelyiType) : T.swapE₁E₂.e₂ = T.e₁ := rfl

@[simp, grind =] lemma swapE₁E₂_e₃ (T : BelyiType) : T.swapE₁E₂.e₃ = T.e₃ := rfl

@[simp, grind =] lemma swapE₁E₂_k₁ (T : BelyiType) : T.swapE₁E₂.k₁ = T.k₂ := rfl

@[simp, grind =] lemma swapE₁E₂_k₂ (T : BelyiType) : T.swapE₁E₂.k₂ = T.k₁ := rfl

@[simp, grind =] lemma swapE₁E₂_k₃ (T : BelyiType) : T.swapE₁E₂.k₃ = T.k₃ := rfl

@[simp] lemma swapE₁E₂_swapE₁E₂ (T : BelyiType) : T.swapE₁E₂.swapE₁E₂ = T := rfl

/-- Genus-$0$ single-cycle combinatorial Belyi type: $1 \le e_i \le d$ and
$2d + 1 = e_1 + e_2 + e_3$. -/
def IsGenusZeroSingleCycle (T : BelyiType) : Prop :=
  1 ≤ T.d ∧ 1 ≤ T.e₁ ∧ 1 ≤ T.e₂ ∧ 1 ≤ T.e₃ ∧
    T.e₁ ≤ T.d ∧ T.e₂ ≤ T.d ∧ T.e₃ ≤ T.d ∧ 2 * T.d + 1 = T.e₁ + T.e₂ + T.e₃

@[grind =] lemma isGenusZeroSingleCycle_iff (T : BelyiType) :
    T.IsGenusZeroSingleCycle ↔
      1 ≤ T.d ∧ 1 ≤ T.e₁ ∧ 1 ≤ T.e₂ ∧ 1 ≤ T.e₃ ∧
        T.e₁ ≤ T.d ∧ T.e₂ ≤ T.d ∧ T.e₃ ≤ T.d ∧ 2 * T.d + 1 = T.e₁ + T.e₂ + T.e₃ := by rfl

namespace IsGenusZeroSingleCycle
variable {T : BelyiType}
lemma one_le_d (h : T.IsGenusZeroSingleCycle) : 1 ≤ T.d := h.1

lemma one_le_e₁ (h : T.IsGenusZeroSingleCycle) : 1 ≤ T.e₁ := h.2.1

lemma one_le_e₂ (h : T.IsGenusZeroSingleCycle) : 1 ≤ T.e₂ := h.2.2.1

lemma one_le_e₃ (h : T.IsGenusZeroSingleCycle) : 1 ≤ T.e₃ := h.2.2.2.1

lemma e₁_le_d (h : T.IsGenusZeroSingleCycle) : T.e₁ ≤ T.d := h.2.2.2.2.1

lemma e₂_le_d (h : T.IsGenusZeroSingleCycle) : T.e₂ ≤ T.d := h.2.2.2.2.2.1

lemma e₃_le_d (h : T.IsGenusZeroSingleCycle) : T.e₃ ≤ T.d := h.2.2.2.2.2.2.1

lemma two_mul_d_add_one (h : T.IsGenusZeroSingleCycle) : 2 * T.d + 1 = T.e₁ + T.e₂ + T.e₃ :=
  h.2.2.2.2.2.2.2

lemma k₁_add_k₃_add_one_eq_e₂ (h : T.IsGenusZeroSingleCycle) : T.k₁ + T.k₃ + 1 = T.e₂ := by
  have := h.e₁_le_d; have := h.e₃_le_d; have := h.two_mul_d_add_one; rw [k₁_def, k₃_def]; omega

lemma k₁_add_k₂_add_one_eq_e₃ (h : T.IsGenusZeroSingleCycle) : T.k₁ + T.k₂ + 1 = T.e₃ := by
  have := h.e₁_le_d; have := h.e₂_le_d; have := h.two_mul_d_add_one; rw [k₁_def, k₂_def]; omega

lemma k₂_add_k₃_add_one_eq_e₁ (h : T.IsGenusZeroSingleCycle) : T.k₂ + T.k₃ + 1 = T.e₁ := by
  have := h.e₂_le_d; have := h.e₃_le_d; have := h.two_mul_d_add_one; rw [k₂_def, k₃_def]; omega

lemma k₃_lt_e₁ (h : T.IsGenusZeroSingleCycle) : T.k₃ < T.e₁ := by
  have := h.k₂_add_k₃_add_one_eq_e₁; omega

lemma k₁_lt_e₃ (h : T.IsGenusZeroSingleCycle) : T.k₁ < T.e₃ := by
  have := h.k₁_add_k₂_add_one_eq_e₃; omega

lemma swapE₁E₂ (h : T.IsGenusZeroSingleCycle) : T.swapE₁E₂.IsGenusZeroSingleCycle := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [isGenusZeroSingleCycle_iff]; simp only [swapE₁E₂_d, swapE₁E₂_e₁, swapE₁E₂_e₂, swapE₁E₂_e₃]
  exact ⟨h1, h3, h2, h4, h6, h5, h7, by omega⟩
end IsGenusZeroSingleCycle

private lemma exists_isGenusZeroSingleCycle : ∃ T : BelyiType, T.IsGenusZeroSingleCycle :=
  ⟨⟨3, 2, 2, 3⟩, by rw [isGenusZeroSingleCycle_iff]; decide⟩

private lemma exists_not_isGenusZeroSingleCycle : ∃ T : BelyiType, ¬ T.IsGenusZeroSingleCycle :=
  ⟨⟨3, 2, 2, 2⟩, by rw [isGenusZeroSingleCycle_iff]; decide⟩

/-- Abstract Belyi type: $2 \le e_1 \le e_2 \le e_3 \le d$ and $2d + 1 = e_1 + e_2 + e_3$. -/
def IsAbstractBelyiType (T : BelyiType) : Prop :=
  2 ≤ T.e₁ ∧ T.e₁ ≤ T.e₂ ∧ T.e₂ ≤ T.e₃ ∧ T.e₃ ≤ T.d ∧ 2 * T.d + 1 = T.e₁ + T.e₂ + T.e₃

@[grind =] lemma isAbstractBelyiType_iff (T : BelyiType) :
    T.IsAbstractBelyiType ↔
      2 ≤ T.e₁ ∧ T.e₁ ≤ T.e₂ ∧ T.e₂ ≤ T.e₃ ∧ T.e₃ ≤ T.d ∧
        2 * T.d + 1 = T.e₁ + T.e₂ + T.e₃ := by rfl

namespace IsAbstractBelyiType
variable {T : BelyiType}
lemma two_le_e₁ (h : T.IsAbstractBelyiType) : 2 ≤ T.e₁ := h.1

lemma e₁_le_e₂ (h : T.IsAbstractBelyiType) : T.e₁ ≤ T.e₂ := h.2.1

lemma e₂_le_e₃ (h : T.IsAbstractBelyiType) : T.e₂ ≤ T.e₃ := h.2.2.1

lemma e₃_le_d (h : T.IsAbstractBelyiType) : T.e₃ ≤ T.d := h.2.2.2.1

lemma two_mul_d_add_one (h : T.IsAbstractBelyiType) : 2 * T.d + 1 = T.e₁ + T.e₂ + T.e₃ :=
  h.2.2.2.2

/-- Every abstract Belyi type is a genus-$0$ single-cycle Belyi type. -/
lemma isGenusZeroSingleCycle (h : T.IsAbstractBelyiType) : T.IsGenusZeroSingleCycle := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, h4, h5⟩

lemma three_le_d (h : T.IsAbstractBelyiType) : 3 ≤ T.d := by rcases h with ⟨_, _, _, _, _⟩; omega

lemma e₂_lt_d (h : T.IsAbstractBelyiType) : T.e₂ < T.d := by rcases h with ⟨_, _, _, _, _⟩; omega
end IsAbstractBelyiType

private lemma exists_isAbstractBelyiType : ∃ T : BelyiType, T.IsAbstractBelyiType :=
  ⟨⟨3, 2, 2, 3⟩, by rw [isAbstractBelyiType_iff]; decide⟩

private lemma exists_not_isAbstractBelyiType : ∃ T : BelyiType, ¬ T.IsAbstractBelyiType :=
  ⟨⟨3, 3, 2, 2⟩, by rw [isAbstractBelyiType_iff]; decide⟩

end BelyiType

end BelyiTypeDefs

section PadeJacobiPolynomials

namespace Polynomial

open _root_.Polynomial

variable {R S : Type*} [CommRing R]

/-- The Padé–Jacobi denominator polynomial
$Q_{d, k_1, k_3}(X) = \sum_{i = 0}^{k_3} (-1)^{k_3 - i} \binom{d}{i}
\binom{d - 1 - k_1 - i}{k_3 - i} X^i \in R[X]$. -/
noncomputable def padeJacobiQ (d k₁ k₃ : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (k₃ + 1),
    C ((-1 : R) ^ (k₃ - i) * (d.choose i : R) * ((d - 1 - k₁ - i).choose (k₃ - i) : R)) * X ^ i

/-- The Padé–Jacobi numerator cofactor polynomial
$F_{1; d, k_1, k_3}(X) = \sum_{i = 0}^{k_1} (-1)^{k_1 - i} \binom{d}{i}
\binom{d - 1 - k_3 - i}{k_1 - i} X^{k_1 - i} \in R[X]$. -/
noncomputable def padeJacobiF1 (d k₁ k₃ : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (k₁ + 1),
    C ((-1 : R) ^ (k₁ - i) * (d.choose i : R) * ((d - 1 - k₃ - i).choose (k₁ - i) : R)) *
      X ^ (k₁ - i)

lemma map_padeJacobiQ [CommRing S] (φ : R →+* S) (d k₁ k₃ : ℕ) :
    (padeJacobiQ (R := R) d k₁ k₃).map φ = padeJacobiQ (R := S) d k₁ k₃ := by
  simp [padeJacobiQ, _root_.Polynomial.map_sum]

lemma map_padeJacobiF1 [CommRing S] (φ : R →+* S) (d k₁ k₃ : ℕ) :
    (padeJacobiF1 (R := R) d k₁ k₃).map φ = padeJacobiF1 (R := S) d k₁ k₃ := by
  simp [padeJacobiF1, _root_.Polynomial.map_sum]

lemma coeff_padeJacobiQ (d k₁ k₃ j : ℕ) :
    (padeJacobiQ (R := R) d k₁ k₃).coeff j =
      if j ≤ k₃ then
        (-1 : R) ^ (k₃ - j) * (d.choose j : R) * ((d - 1 - k₁ - j).choose (k₃ - j) : R)
      else 0 := by
  rw [padeJacobiQ, ← lcoeff_apply, map_sum]; simp only [lcoeff_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro i _ hij; rw [coeff_C_mul, coeff_X_pow, ite_eq_right hij.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hmem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : j ≠ i := by have := Finset.mem_range.mp hi; omega
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hij, mul_zero]

lemma coeff_padeJacobiF1 (d k₁ k₃ j : ℕ) :
    (padeJacobiF1 (R := R) d k₁ k₃).coeff j =
      if j ≤ k₁ then
        (-1 : R) ^ j * (d.choose (k₁ - j) : R) * ((d - 1 - k₃ - (k₁ - j)).choose j : R)
      else 0 := by
  rw [padeJacobiF1, ← lcoeff_apply, map_sum]; simp only [lcoeff_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single (k₁ - j)]
    · rw [Nat.sub_sub_self hj, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro i hi hij
      have := Finset.mem_range.mp hi
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : j ≠ k₁ - i), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : j ≠ k₁ - i), mul_zero]

lemma natDegree_padeJacobiQ_le (d k₁ k₃ : ℕ) :
    (padeJacobiQ (R := R) d k₁ k₃).natDegree ≤ k₃ :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [coeff_padeJacobiQ, ite_eq_right (not_le.mpr hj)]

lemma natDegree_padeJacobiF1_le (d k₁ k₃ : ℕ) :
    (padeJacobiF1 (R := R) d k₁ k₃).natDegree ≤ k₁ :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [coeff_padeJacobiF1, ite_eq_right (not_le.mpr hj)]

/-- Reflection symmetry: $F_{1; d, k_1, k_3} = \mathcal{R}_{k_1}(Q_{d, k_3, k_1})$. -/
lemma padeJacobiF1_eq_reflect (d k₁ k₃ : ℕ) :
    padeJacobiF1 (R := R) d k₁ k₃ = reflect k₁ (padeJacobiQ (R := R) d k₃ k₁) := by
  ext j; rw [coeff_padeJacobiF1, coeff_reflect]
  split_ifs with hj
  · rw [revAt_le hj, coeff_padeJacobiQ, ite_eq_left (Nat.sub_le k₁ j), Nat.sub_sub_self hj]
  · rw [revAt_eq_self_of_lt (not_le.mp hj), coeff_padeJacobiQ, ite_eq_right hj]

@[simp, grind =] lemma padeJacobiQ_zero_right (d k₁ : ℕ) :
    padeJacobiQ (R := R) d k₁ 0 = 1 := by simp [padeJacobiQ]

lemma coeff_k₃_padeJacobiQ (d k₁ k₃ : ℕ) :
    (padeJacobiQ (R := R) d k₁ k₃).coeff k₃ = (d.choose k₃ : R) := by simp [coeff_padeJacobiQ]

lemma eval_zero_padeJacobiQ (d k₁ k₃ : ℕ) :
    (padeJacobiQ (R := R) d k₁ k₃).eval 0 = (-1 : R) ^ k₃ * ((d - 1 - k₁).choose k₃ : R) := by
  rw [← coeff_zero_eq_eval_zero, coeff_padeJacobiQ]; simp

lemma coeff_k₁_padeJacobiF1 (d k₁ k₃ : ℕ) :
    (padeJacobiF1 (R := R) d k₁ k₃).coeff k₁ = (-1 : R) ^ k₁ * ((d - 1 - k₃).choose k₁ : R) := by
  simp [coeff_padeJacobiF1]

lemma eval_zero_padeJacobiF1 (d k₁ k₃ : ℕ) :
    (padeJacobiF1 (R := R) d k₁ k₃).eval 0 = (d.choose k₁ : R) := by
  rw [← coeff_zero_eq_eval_zero, coeff_padeJacobiF1]; simp

end Polynomial

end PadeJacobiPolynomials

section PadeJacobiIdentities

open _root_.Polynomial
open PaperLib.Polynomial

private lemma neg_one_pow_sub {R : Type*} [Ring R] {k i : ℕ} (hi : i ≤ k) :
    (-1 : R) ^ (k - i) = (-1 : R) ^ k * (-1 : R) ^ i := by
  have hsq : (-1 : R) ^ i * (-1 : R) ^ i = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ (k - i)
      = (-1 : R) ^ (k - i) * ((-1 : R) ^ i * (-1 : R) ^ i) := by rw [hsq, mul_one]
    _ = ((-1 : R) ^ (k - i) * (-1 : R) ^ i) * (-1 : R) ^ i := by rw [mul_assoc]
    _ = (-1 : R) ^ k * (-1 : R) ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]

private lemma alt_chu_vandermonde (n m K : ℕ) :
    ∑ i ∈ Finset.range (K + 1),
      (-1 : ℤ) ^ (K - i) * ((m + n + 1).choose i : ℤ) * ((n + (K - i)).choose (K - i) : ℤ) =
      (m.choose K : ℤ) := by
  induction n generalizing m K with
  | zero =>
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.add_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hshift :
          ∑ i ∈ Finset.range (K + 1), (-1 : ℤ) ^ (K + 1 - i) * ((m + 0 + 1).choose i : ℤ) *
              ((0 + (K + 1 - i)).choose (K + 1 - i) : ℤ) =
          -(∑ i ∈ Finset.range (K + 1), (-1 : ℤ) ^ (K - i) * ((m + 0 + 1).choose i : ℤ) *
              ((0 + (K - i)).choose (K - i) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show K + 1 - i = (K - i) + 1 by omega, pow_succ, zero_add, zero_add,
          Nat.choose_self, Nat.choose_self]; ring
      rw [hshift, ih, show m + 0 + 1 = m + 1 by omega, Nat.choose_succ_succ]; push_cast; ring
  | succ n ihn =>
    induction K with
    | zero => simp
    | succ K ihK =>
      have hsplit :
          ∑ i ∈ Finset.range (K + 2), (-1 : ℤ) ^ (K + 1 - i) * ((m + (n + 1) + 1).choose i : ℤ) *
              (((n + 1) + (K + 1 - i)).choose (K + 1 - i) : ℤ) =
          (∑ i ∈ Finset.range (K + 2), (-1 : ℤ) ^ (K + 1 - i) * (((m + 1) + n + 1).choose i : ℤ) *
              ((n + (K + 1 - i)).choose (K + 1 - i) : ℤ)) -
          (∑ i ∈ Finset.range (K + 1), (-1 : ℤ) ^ (K - i) * ((m + (n + 1) + 1).choose i : ℤ) *
              (((n + 1) + (K - i)).choose (K - i) : ℤ)) := by
        rw [Finset.sum_range_succ (n := K + 1), Finset.sum_range_succ (n := K + 1)]
        have htop : (-1 : ℤ) ^ (K + 1 - (K + 1)) * ((m + (n + 1) + 1).choose (K + 1) : ℤ) *
              (((n + 1) + (K + 1 - (K + 1))).choose (K + 1 - (K + 1)) : ℤ) =
            (-1 : ℤ) ^ (K + 1 - (K + 1)) * (((m + 1) + n + 1).choose (K + 1) : ℤ) *
              ((n + (K + 1 - (K + 1))).choose (K + 1 - (K + 1)) : ℤ) := by
          simp [show m + (n + 1) + 1 = (m + 1) + n + 1 by omega]
        rw [htop, show ∀ a b c : ℤ, a + c - b = (a - b) + c from fun _ _ _ ↦ by ring]
        congr 1; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : K + 1 - i = (K - i) + 1 := by omega
        have hch : ((n + 1) + (K + 1 - i)).choose (K + 1 - i) =
            (n + (K + 1 - i)).choose (K + 1 - i) + ((n + 1) + (K - i)).choose (K - i) := by
          rw [hsub, show (n + 1) + (K - i + 1) = (n + (K - i + 1)) + 1 by omega,
            Nat.choose_succ_succ, show n + (K - i + 1) = (n + 1) + (K - i) by omega, add_comm]
        rw [hch, show m + (n + 1) + 1 = (m + 1) + n + 1 by omega, hsub, pow_succ]
        push_cast; ring
      rw [hsplit, ihn (m + 1) (K + 1), ihK, Nat.choose_succ_succ]; push_cast; ring

private lemma choose_mul_choose_sub (d i m : ℕ) :
    d.choose i * (d - i).choose m = d.choose m * (d - m).choose i := by
  have h1 := Nat.choose_mul (n := d) (k := i + m) (s := i) (Nat.le_add_right i m)
  have h2 := Nat.choose_mul (n := d) (k := i + m) (s := m) (Nat.le_add_left m i)
  have hsym : (i + m).choose i = (i + m).choose m := by
    rw [← Nat.choose_symm (Nat.le_add_right i m), Nat.add_sub_cancel_left]
  rw [Nat.add_sub_cancel_left, hsym] at h1; rw [Nat.add_sub_cancel] at h2; linarith

private lemma coeff_taylor_one_sum_int (f : ℤ[X]) (N m : ℕ) (hf : f.natDegree ≤ N) :
    (taylor 1 f).coeff m = ∑ i ∈ Finset.range (N + 1), f.coeff i * (i.choose m : ℤ) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)]
  rw [map_sum, ← lcoeff_apply, map_sum]; simp only [lcoeff_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, taylor_X_pow, coeff_C_mul,
    show (X + C 1 : ℤ[X]) = X + 1 by simp, coeff_X_add_one_pow]

private lemma coeff_comp_neg_X (p : ℤ[X]) (m : ℕ) :
    (p.comp (-X)).coeff m = (-1 : ℤ) ^ m * p.coeff m := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [monomial_comp, neg_pow, show (-1 : ℤ[X]) ^ n = C ((-1 : ℤ) ^ n) by simp,
      ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
    rcases eq_or_ne m n with rfl | hmn
    · rw [ite_eq_left rfl, mul_one, coeff_monomial_same, mul_comm]
    · rw [ite_eq_right hmn, mul_zero, coeff_monomial_of_ne a hmn, mul_zero]

private lemma coeff_derivative_mul_top {P Q : ℤ[X]} {d k : ℕ} (hd : 1 ≤ d)
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ k) :
    (derivative P * Q).coeff (d + k - 1) = (d : ℤ) * P.coeff d * Q.coeff k := by
  rw [coeff_mul, Finset.sum_eq_single (d - 1, k)]
  · rw [coeff_derivative, show d - 1 + 1 = d by omega, Nat.cast_sub hd]; push_cast; ring
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : d - 1 < x.1
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_derivative_le P).trans_lt (by omega)), zero_mul]
    · have hx2 : k < x.2 := by by_contra hle; exact hne (Prod.ext (by omega) (by omega))
      rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hx2), mul_zero]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot

namespace BelyiType

/-- The positive integer Wronskian constant $c_W := e_3 \binom{e_3 - 1}{k_1} \binom{d}{k_3}$. -/
@[expose] def wronskianConst (T : BelyiType) : ℕ := T.e₃ * (T.e₃ - 1).choose T.k₁ * T.d.choose T.k₃

lemma wronskianConst_def (T : BelyiType) :
    T.wronskianConst = T.e₃ * (T.e₃ - 1).choose T.k₁ * T.d.choose T.k₃ := rfl

lemma wronskianConst_pos {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    0 < T.wronskianConst := by
  rw [wronskianConst_def]
  have h1 : 0 < T.e₃ := h.one_le_e₃
  have h2 : 0 < (T.e₃ - 1).choose T.k₁ := Nat.choose_pos (by have := h.k₁_lt_e₃; omega)
  have h3 : 0 < T.d.choose T.k₃ := Nat.choose_pos (Nat.sub_le _ _)
  positivity

/-- The normalization constant $c_{\mathrm{norm}} := \binom{e_2 - 1}{k_1} = Q_{d, k_1, k_3}(1)$. -/
@[expose] def belyiNormConst (T : BelyiType) : ℕ := (T.e₂ - 1).choose T.k₁

lemma belyiNormConst_def (T : BelyiType) : T.belyiNormConst = (T.e₂ - 1).choose T.k₁ := rfl

lemma belyiNormConst_pos {T : BelyiType} (h : T.IsGenusZeroSingleCycle) : 0 < T.belyiNormConst :=
  Nat.choose_pos (by have := h.k₁_add_k₃_add_one_eq_e₂; omega)

lemma belyiNormConst_of_e₃_eq_d {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (he₃ : T.e₃ = T.d) :
    T.belyiNormConst = 1 := by
  have hk₃ : T.k₃ = 0 := by rw [k₃_def, he₃, Nat.sub_self]
  have hk₁ : T.k₁ = T.e₂ - 1 := by have := h.k₁_add_k₃_add_one_eq_e₂; omega
  rw [belyiNormConst_def, hk₁, Nat.choose_self]

private lemma coeff_taylor_one_padeJacobiQ_int {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (m : ℕ) :
    (taylor 1 (padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃)).coeff m =
      if m ≤ T.k₃ then (T.d.choose m : ℤ) * ((T.e₂ - 1 - m).choose (T.k₃ - m) : ℤ) else 0 := by
  rw [coeff_taylor_one_sum_int _ T.k₃ m (natDegree_padeJacobiQ_le T.d T.k₁ T.k₃)]
  split_ifs with hm
  · have h1 :
        ∑ i ∈ Finset.range (T.k₃ + 1),
          (padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃).coeff i * (i.choose m : ℤ) =
        ∑ i ∈ Finset.Ico m (T.k₃ + 1),
          (padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃).coeff i * (i.choose m : ℤ) := by
      symm; refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) ?_
      intro i hi hnot
      have hlt : i < m := by
        have := Finset.mem_range.mp hi
        simp only [Finset.mem_Ico, not_and_or, not_le] at hnot; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [h1, Finset.sum_Ico_eq_sum_range, show T.k₃ + 1 - m = T.k₃ - m + 1 by omega]
    have hN : T.d - m = (T.e₂ - 1 - m) + (T.d - T.e₂) + 1 := by
      have := h.k₁_add_k₃_add_one_eq_e₂; have := h.e₂_le_d; omega
    have hsum :
        ∑ r ∈ Finset.range (T.k₃ - m + 1),
          (padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃).coeff (m + r) * ((m + r).choose m : ℤ) =
        (T.d.choose m : ℤ) * ∑ r ∈ Finset.range (T.k₃ - m + 1),
          (-1 : ℤ) ^ (T.k₃ - m - r) * (((T.e₂ - 1 - m) + (T.d - T.e₂) + 1).choose r : ℤ) *
            (((T.d - T.e₂) + (T.k₃ - m - r)).choose (T.k₃ - m - r) : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ T.k₃ - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [coeff_padeJacobiQ, ite_eq_left (by omega : m + r ≤ T.k₃)]
      have hch := Nat.choose_mul (n := T.d) (k := m + r) (s := m) (Nat.le_add_right m r)
      rw [Nat.add_sub_cancel_left] at hch
      have hchZ : (T.d.choose (m + r) : ℤ) * ((m + r).choose m : ℤ) =
          (T.d.choose m : ℤ) * ((T.d - m).choose r : ℤ) := by exact_mod_cast hch
      have hidx2 : T.d - 1 - T.k₁ - (m + r) = (T.d - T.e₂) + (T.k₃ - m - r) := by
        have := h.k₁_add_k₃_add_one_eq_e₂; have := h.e₁_le_d; have := h.e₂_le_d
        rw [k₁_def, k₃_def] at *; omega
      rw [show T.k₃ - (m + r) = T.k₃ - m - r by omega, hidx2, ← hN]
      linear_combination (-1 : ℤ) ^ (T.k₃ - m - r) *
        (((T.d - T.e₂) + (T.k₃ - m - r)).choose (T.k₃ - m - r) : ℤ) * hchZ
    rw [hsum, alt_chu_vandermonde]
  · exact Finset.sum_eq_zero fun i hi ↦ by
      simp [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hi; omega : i < m)]

private lemma coeff_taylor_one_X_pow_mul_padeJacobiF1_int {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) {m : ℕ} (hm : m ≤ T.e₂ - 1) :
    (taylor 1 (X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃)).coeff m =
      (T.d.choose m : ℤ) * ((T.e₂ - 1 - m).choose T.k₁ : ℤ) := by
  have hdeg : (X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃).natDegree ≤ T.d := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_padeJacobiF1_le (R := ℤ) T.d T.k₁ T.k₃
    have := h.e₁_le_d; rw [natDegree_X_pow, k₁_def] at *; omega
  rw [coeff_taylor_one_sum_int _ T.d m hdeg]
  have h1 :
      ∑ j ∈ Finset.range (T.d + 1),
        (X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃).coeff j * (j.choose m : ℤ) =
      ∑ j ∈ Finset.Ico T.e₁ (T.d + 1),
        (X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃).coeff j * (j.choose m : ℤ) := by
    symm; refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
    intro j hj hnot
    have hlt : j < T.e₁ := by
      have := Finset.mem_range.mp hj
      simp only [Finset.mem_Ico, not_and_or, not_le] at hnot; omega
    rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), zero_mul]
  rw [h1, Finset.sum_Ico_eq_sum_range, show T.d + 1 - T.e₁ = T.k₁ + 1 by
    have := h.e₁_le_d; rw [k₁_def]; omega, ← Finset.sum_range_reflect]
  have hN : T.d - m = (T.e₂ - 1 - m) + (T.d - T.e₂) + 1 := by
    have := h.e₂_le_d; have := h.one_le_e₂; omega
  have hfact :
      ∑ i ∈ Finset.range (T.k₁ + 1),
        (X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃).coeff (T.e₁ + (T.k₁ - i)) *
          ((T.e₁ + (T.k₁ - i)).choose m : ℤ) =
      (T.d.choose m : ℤ) * ∑ i ∈ Finset.range (T.k₁ + 1),
        (-1 : ℤ) ^ (T.k₁ - i) * (((T.e₂ - 1 - m) + (T.d - T.e₂) + 1).choose i : ℤ) *
          (((T.d - T.e₂) + (T.k₁ - i)).choose (T.k₁ - i) : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ T.k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum_eq : T.e₁ + (T.k₁ - i) = T.d - i := by have := h.e₁_le_d; rw [k₁_def] at *; omega
    rw [coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      coeff_padeJacobiF1, ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hi_le, hsum_eq]
    have hidx : T.d - 1 - T.k₃ - i = (T.d - T.e₂) + (T.k₁ - i) := by
      have := h.k₁_add_k₃_add_one_eq_e₂; have := h.e₁_le_d; have := h.e₂_le_d; have := h.e₃_le_d
      rw [k₁_def, k₃_def] at *; omega
    have hchZ : (T.d.choose i : ℤ) * ((T.d - i).choose m : ℤ) =
        (T.d.choose m : ℤ) * ((T.d - m).choose i : ℤ) := by
      exact_mod_cast choose_mul_choose_sub T.d i m
    rw [hidx, ← hN]
    linear_combination (-1 : ℤ) ^ (T.k₁ - i) *
      (((T.d - T.e₂) + (T.k₁ - i)).choose (T.k₁ - i) : ℤ) * hchZ
  simpa only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] using
    hfact.trans (by rw [alt_chu_vandermonde])

/-- For a genus-$0$ single-cycle type, $Q_{d, k_1, k_3}(1) = \binom{e_2 - 1}{k_1}$. -/
lemma eval_one_padeJacobiQ {R : Type*} [CommRing R] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) :
    (padeJacobiQ (R := R) T.d T.k₁ T.k₃).eval 1 = (T.belyiNormConst : R) := by
  have hint : (padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃).eval 1 = (T.belyiNormConst : ℤ) := by
    have h0 := coeff_taylor_one_padeJacobiQ_int h 0
    rw [taylor_coeff_zero, ite_eq_left (Nat.zero_le _), Nat.choose_zero_right, Nat.sub_zero,
      Nat.sub_zero, Nat.cast_one, one_mul] at h0
    rw [h0, belyiNormConst_def]
    congr 1; rw [← Nat.choose_symm (by have := h.k₁_add_k₃_add_one_eq_e₂; omega : T.k₁ ≤ T.e₂ - 1)]
    congr 1; have := h.k₁_add_k₃_add_one_eq_e₂; omega
  rw [← map_padeJacobiQ (Int.castRingHom R), ← map_one (Int.castRingHom R), eval_map,
    eval₂_hom, hint, eq_intCast, Int.cast_natCast]

/-- Divisibility of $X^{e_1} F_{1; d, k_1, k_3} - Q_{d, k_1, k_3}$ by $(X - 1)^{e_2}$ over any
commutative ring $R$. -/
theorem dvd_X_pow_mul_padeJacobiF1_sub_padeJacobiQ {R : Type*} [CommRing R] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) :
    ((X - 1 : R[X]) ^ T.e₂) ∣
      (X ^ T.e₁ * padeJacobiF1 (R := R) T.d T.k₁ T.k₃ - padeJacobiQ (R := R) T.d T.k₁ T.k₃) := by
  have hint :
      ((X - 1 : ℤ[X]) ^ T.e₂) ∣
        (X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃ - padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃) := by
    set D : ℤ[X] :=
      X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃ - padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃
    have hzero : ∀ m < T.e₂, (taylor 1 D).coeff m = 0 := by
      intro m hm
      rw [map_sub, coeff_sub, coeff_taylor_one_X_pow_mul_padeJacobiF1_int h (by omega),
        coeff_taylor_one_padeJacobiQ_int h m]
      split_ifs with hmk₃
      · have hsymm : (T.e₂ - 1 - m).choose T.k₁ = (T.e₂ - 1 - m).choose (T.k₃ - m) := by
          have hk := h.k₁_add_k₃_add_one_eq_e₂
          rw [← Nat.choose_symm (by omega : T.k₁ ≤ T.e₂ - 1 - m)]; congr 1; omega
        rw [hsymm, sub_self]
      · rw [Nat.choose_eq_zero_of_lt (n := T.e₂ - 1 - m) (k := T.k₁)
          (by have := h.k₁_add_k₃_add_one_eq_e₂; omega), Nat.cast_zero, mul_zero, sub_zero]
    rcases X_pow_dvd_iff.mpr hzero with ⟨U, hU⟩
    refine ⟨U.comp (X - 1), ?_⟩
    have hcomp := congrArg (fun p : ℤ[X] ↦ p.comp (X - 1)) hU
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, map_one, sub_add_cancel, comp_X,
      mul_comp, pow_comp, X_comp] at hcomp
    exact hcomp
  simpa [map_padeJacobiF1, map_padeJacobiQ] using _root_.Polynomial.map_dvd (Int.castRingHom R) hint

/-- Wronskian differential identity for Padé–Jacobi polynomials over any commutative ring $R$:
$W(X^{e_1} F_{1; d, k_1, k_3}, Q_{d, k_1, k_3}) = (-1)^{k_1 + 1} c_W X^{e_1 - 1} (X - 1)^{e_2 - 1}$
(using Mathlib's convention $W(a, b) = a b' - a' b$). -/
theorem wronskian_X_pow_mul_padeJacobiF1_padeJacobiQ {R : Type*} [CommRing R] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) :
    wronskian (X ^ T.e₁ * padeJacobiF1 (R := R) T.d T.k₁ T.k₃)
        (padeJacobiQ (R := R) T.d T.k₁ T.k₃) =
      C ((-1 : R) ^ (T.k₁ + 1) * (T.wronskianConst : R)) *
        X ^ (T.e₁ - 1) * (X - 1) ^ (T.e₂ - 1) := by
  have hint :
      wronskian (X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃)
          (padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃) =
        C ((-1 : ℤ) ^ (T.k₁ + 1) * (T.wronskianConst : ℤ)) * X ^ (T.e₁ - 1) *
          (X - 1) ^ (T.e₂ - 1) := by
    set P : ℤ[X] := X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃
    set Q : ℤ[X] := padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃
    set W : ℤ[X] := wronskian P Q
    have hX_dvd : (X : ℤ[X]) ^ (T.e₁ - 1) ∣ W := by
      have hXe : (X : ℤ[X]) ^ T.e₁ = X ^ (T.e₁ - 1) * X := by
        rw [← pow_succ, Nat.sub_add_cancel h.one_le_e₁]
      dsimp [W, P]; rw [wronskian, derivative_mul, derivative_X_pow, C_eq_natCast, hXe]
      exact ⟨X * padeJacobiF1 T.d T.k₁ T.k₃ * derivative Q -
        ((T.e₁ : ℤ[X]) * padeJacobiF1 T.d T.k₁ T.k₃ +
          X * derivative (padeJacobiF1 T.d T.k₁ T.k₃)) * Q, by ring⟩
    have hX1_dvd : (X - 1 : ℤ[X]) ^ (T.e₂ - 1) ∣ W := by
      rcases dvd_X_pow_mul_padeJacobiF1_sub_padeJacobiQ (R := ℤ) h with ⟨H, hH⟩
      have hP_eq : P = Q + (X - 1) ^ T.e₂ * H := by linear_combination hH
      have hm_eq : (X - 1 : ℤ[X]) ^ T.e₂ = (X - 1) ^ (T.e₂ - 1) * (X - 1) := by
        rw [← pow_succ, Nat.sub_add_cancel h.one_le_e₂]
      dsimp [W]
      rw [hP_eq, wronskian, derivative_add, derivative_mul, derivative_pow, derivative_sub,
        derivative_X, derivative_one, sub_zero, mul_one, C_eq_natCast, hm_eq]
      exact ⟨(X - 1) * H * derivative Q - ((T.e₂ : ℤ[X]) * H + (X - 1) * derivative H) * Q, by ring⟩
    rcases (IsCoprime.pow ⟨1, -1, by ring⟩).mul_dvd hX_dvd hX1_dvd with ⟨U, hU⟩
    set M : ℤ[X] := X ^ (T.e₁ - 1) * (X - 1) ^ (T.e₂ - 1)
    have hM_monic : M.Monic := (monic_X_pow _).mul ((monic_X_sub_C 1).pow _)
    have hM_deg : M.natDegree = T.d + T.k₃ - 1 := by
      have := h.one_le_e₁; have := h.one_le_e₂; have := h.e₃_le_d; have := h.two_mul_d_add_one
      rw [show T.d + T.k₃ - 1 = T.e₁ - 1 + (T.e₂ - 1) by rw [k₃_def]; omega]
      dsimp [M]; compute_degree!
    have hP_deg : P.natDegree ≤ T.d := natDegree_mul_le.trans (by
      have := natDegree_padeJacobiF1_le (R := ℤ) T.d T.k₁ T.k₃
      have := h.e₁_le_d; rw [natDegree_X_pow, k₁_def] at *; omega)
    have hQ_deg : Q.natDegree ≤ T.k₃ := natDegree_padeJacobiQ_le T.d T.k₁ T.k₃
    have hW_deg : W.natDegree ≤ T.d + T.k₃ - 1 := by
      dsimp [W]; rw [wronskian]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rcases eq_or_ne Q.natDegree 0 with hQ0 | hQ0
        · rw [eq_C_of_natDegree_eq_zero hQ0, derivative_C, mul_zero, natDegree_zero]
          exact Nat.zero_le _
        · exact natDegree_mul_le.trans (by
            have := natDegree_derivative_lt hQ0; have := h.one_le_d; omega)
      · exact natDegree_mul_le.trans (by
          have := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP_deg 1)
          have := h.one_le_d; omega)
    have hU_eq : U = C (U.coeff 0) := eq_C_of_natDegree_eq_zero <| by
      by_cases hU0 : U = 0
      · simp [hU0]
      · have hdeg := congrArg natDegree hU; rw [hM_monic.natDegree_mul' hU0, hM_deg] at hdeg; omega
    have hP_d : P.coeff T.d = (-1 : ℤ) ^ T.k₁ * ((T.e₃ - 1).choose T.k₁ : ℤ) := by
      have hd_eq : T.d = T.k₁ + T.e₁ := by have := h.e₁_le_d; rw [k₁_def]; omega
      rw [show P.coeff T.d = (X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃).coeff (T.k₁ + T.e₁)
        by congr 1, coeff_X_pow_mul, coeff_k₁_padeJacobiF1,
        show T.d - 1 - T.k₃ = T.e₃ - 1 by have := h.e₃_le_d; rw [k₃_def]; omega]
    have h1 := coeff_derivative_mul_top h.one_le_d hP_deg hQ_deg
    have h2 : (P * derivative Q).coeff (T.d + T.k₃ - 1) =
        (T.k₃ : ℤ) * Q.coeff T.k₃ * P.coeff T.d := by
      rcases eq_or_ne T.k₃ 0 with hk₃ | hk₃
      · rw [hk₃, Nat.cast_zero, zero_mul, zero_mul,
          eq_C_of_natDegree_eq_zero (p := Q) (Nat.eq_zero_of_le_zero (hk₃ ▸ hQ_deg)),
          derivative_C, mul_zero, coeff_zero]
      · rw [mul_comm, show T.d + T.k₃ - 1 = T.k₃ + T.d - 1 by omega]
        exact coeff_derivative_mul_top (by omega) hQ_deg hP_deg
    have hcoeff_W : W.coeff (T.d + T.k₃ - 1) = (-1 : ℤ) ^ (T.k₁ + 1) * (T.wronskianConst : ℤ) := by
      dsimp [W]; rw [wronskian, coeff_sub, h1, h2, hP_d, coeff_k₃_padeJacobiQ, wronskianConst_def]
      have hsub : (T.k₃ : ℤ) - (T.d : ℤ) = -(T.e₃ : ℤ) := by have := h.e₃_le_d; rw [k₃_def]; omega
      rw [pow_succ]; push_cast
      linear_combination
        ((-1 : ℤ) ^ T.k₁ * ((T.e₃ - 1).choose T.k₁ : ℤ) * (T.d.choose T.k₃ : ℤ)) * hsub
    have hU0 : U.coeff 0 = (-1 : ℤ) ^ (T.k₁ + 1) * (T.wronskianConst : ℤ) := by
      have hMU := congrArg (fun p : ℤ[X] ↦ p.coeff (T.d + T.k₃ - 1)) hU
      rw [hU_eq, mul_comm, coeff_C_mul, ← hM_deg, coeff_natDegree, hM_monic.leadingCoeff,
        mul_one, hM_deg] at hMU
      exact hMU.symm.trans hcoeff_W
    rw [hU, hU_eq, hU0, mul_comm]; dsimp [M]; ring
  rw [wronskian] at hint ⊢
  have hmap := congrArg (_root_.Polynomial.map (Int.castRingHom R)) hint
  rw [_root_.Polynomial.map_sub, _root_.Polynomial.map_mul, _root_.Polynomial.map_mul,
    _root_.Polynomial.map_mul, _root_.Polynomial.map_mul, _root_.Polynomial.map_mul,
    _root_.Polynomial.map_pow, _root_.Polynomial.map_pow, _root_.Polynomial.map_pow,
    _root_.Polynomial.map_sub, _root_.Polynomial.map_X, _root_.Polynomial.map_one,
    _root_.Polynomial.map_C, ← derivative_map, ← derivative_map, _root_.Polynomial.map_mul,
    _root_.Polynomial.map_pow, _root_.Polynomial.map_X, map_padeJacobiF1, map_padeJacobiQ] at hmap
  simpa only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] using hmap

/-- Symmetry under $X \mapsto 1 - X$: $Q_{d, k_1, k_3}(1 - X) = (-1)^{k_3} Q_{d, k_2, k_3}(X)$. -/
lemma padeJacobiQ_comp_one_sub_X {R : Type*} [CommRing R] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) :
    (padeJacobiQ (R := R) T.d T.k₁ T.k₃).comp (1 - X) =
      C ((-1 : R) ^ T.k₃) * padeJacobiQ (R := R) T.d T.k₂ T.k₃ := by
  have hint :
      (padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃).comp (1 - X) =
        C ((-1 : ℤ) ^ T.k₃) * padeJacobiQ (R := ℤ) T.d T.k₂ T.k₃ := by
    have hcomp : (padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃).comp (1 - X) =
        (taylor 1 (padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃)).comp (-X) := by
      rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, map_one, sub_eq_add_neg, add_comm]
    rw [hcomp]; ext m
    rw [coeff_comp_neg_X, coeff_taylor_one_padeJacobiQ_int h m, coeff_C_mul, coeff_padeJacobiQ]
    split_ifs with hm
    · have hsub : T.d - 1 - T.k₂ - m = T.e₂ - 1 - m := by have := h.e₂_le_d; rw [k₂_def]; omega
      have hsq : (-1 : ℤ) ^ T.k₃ * (-1 : ℤ) ^ T.k₃ = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hsub, neg_one_pow_sub hm]
      linear_combination (T.d.choose m : ℤ) * ((T.e₂ - 1 - m).choose (T.k₃ - m) : ℤ) *
        (-1 : ℤ) ^ m * hsq.symm
    · simp
  have hmap := congrArg (_root_.Polynomial.map (Int.castRingHom R)) hint
  rw [_root_.Polynomial.map_comp, _root_.Polynomial.map_sub, _root_.Polynomial.map_one,
    _root_.Polynomial.map_X, _root_.Polynomial.map_mul, _root_.Polynomial.map_C,
    map_padeJacobiQ, map_padeJacobiQ] at hmap
  simpa only [eq_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one] using hmap

/-- Exact polynomial factorization over any commutative ring $R$:
$X^{e_1} F_{1; d, k_1, k_3} - Q_{d, k_1, k_3} = (X - 1)^{e_2} (-1)^{k_1}
F_{1; d, k_2, k_3}(1 - X)$. -/
theorem X_pow_mul_padeJacobiF1_sub_padeJacobiQ_eq {R : Type*} [CommRing R] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) :
    X ^ T.e₁ * padeJacobiF1 (R := R) T.d T.k₁ T.k₃ - padeJacobiQ (R := R) T.d T.k₁ T.k₃ =
      (X - 1) ^ T.e₂ *
        (C ((-1 : R) ^ T.k₁) * (padeJacobiF1 (R := R) T.d T.k₂ T.k₃).comp (1 - X)) := by
  have hint :
      X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃ -
          padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃ =
        (X - 1) ^ T.e₂ *
          (C ((-1 : ℤ) ^ T.k₁) * (padeJacobiF1 (R := ℤ) T.d T.k₂ T.k₃).comp (1 - X)) := by
    set T' := T.swapE₁E₂
    have h' : T'.IsGenusZeroSingleCycle := h.swapE₁E₂
    set P : ℤ[X] := X ^ T.e₁ * padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃
    set Q : ℤ[X] := padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃
    set P' : ℤ[X] := X ^ T.e₂ * padeJacobiF1 (R := ℤ) T.d T.k₂ T.k₃
    set Q' : ℤ[X] := padeJacobiQ (R := ℤ) T.d T.k₂ T.k₃
    set A : ℤ[X] := C ((-1 : ℤ) ^ T.k₃) * (Q.comp (1 - X) - P.comp (1 - X))
    have hCsq : C ((-1 : ℤ) ^ T.k₃) * C ((-1 : ℤ) ^ T.k₃) = 1 := by
      rw [← C_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, C_1]
    have hA_sub : A - Q' = -C ((-1 : ℤ) ^ T.k₃) * P.comp (1 - X) := by
      dsimp [A]; rw [padeJacobiQ_comp_one_sub_X h]; linear_combination Q' * hCsq
    have hH_dvd_X : (X : ℤ[X]) ^ T.e₂ ∣ (A - P') := by
      refine dvd_sub ?_ ⟨padeJacobiF1 T.d T.k₂ T.k₃, rfl⟩
      rcases dvd_X_pow_mul_padeJacobiF1_sub_padeJacobiQ (R := ℤ) h with ⟨U, hU⟩
      have hUc : P.comp (1 - X) - Q.comp (1 - X) = (-X) ^ T.e₂ * U.comp (1 - X) := by
        have hc := congrArg (fun p : ℤ[X] ↦ p.comp (1 - X)) hU
        simpa [P, Q, sub_comp, mul_comp, pow_comp, show (1 - X - 1 : ℤ[X]) = -X by ring] using hc
      rw [neg_pow] at hUc
      refine ⟨-C ((-1 : ℤ) ^ T.k₃) * (-1) ^ T.e₂ * U.comp (1 - X), ?_⟩
      dsimp only [A]; linear_combination -C ((-1 : ℤ) ^ T.k₃) * hUc
    have hdvd_T' : (X - 1 : ℤ[X]) ^ T.e₁ ∣ (P' - Q') := by
      have h0 := dvd_X_pow_mul_padeJacobiF1_sub_padeJacobiQ (R := ℤ) h'
      rwa [swapE₁E₂_e₂, swapE₁E₂_e₁, swapE₁E₂_d, swapE₁E₂_k₁, swapE₁E₂_k₃] at h0
    have hH_dvd_X1 : (X - 1 : ℤ[X]) ^ T.e₁ ∣ (A - P') := by
      rw [show A - P' = (A - Q') - (P' - Q') by ring]
      refine dvd_sub ?_ hdvd_T'
      rw [hA_sub]; dsimp only [P]; rw [mul_comp, pow_comp, X_comp,
        show (1 - X : ℤ[X]) ^ T.e₁ = (-1) ^ T.e₁ * (X - 1) ^ T.e₁ by
          rw [show (1 - X : ℤ[X]) = -(X - 1) by ring, neg_pow]]
      exact ⟨-C ((-1 : ℤ) ^ T.k₃) * (-1) ^ T.e₁ * (padeJacobiF1 T.d T.k₁ T.k₃).comp (1 - X),
        by ring⟩
    have hdvd : (X : ℤ[X]) ^ T.e₂ * (X - 1) ^ T.e₁ ∣ (A - P') :=
      (IsCoprime.pow ⟨1, -1, by ring⟩).mul_dvd hH_dvd_X hH_dvd_X1
    have hA_deg : A.natDegree ≤ T.d := by
      have hP_deg : P.natDegree ≤ T.d := natDegree_mul_le.trans (by
        have := natDegree_padeJacobiF1_le (R := ℤ) T.d T.k₁ T.k₃
        have := h.e₁_le_d; rw [natDegree_X_pow, k₁_def] at *; omega)
      have hQ_deg : Q.natDegree ≤ T.d :=
        (natDegree_padeJacobiQ_le T.d T.k₁ T.k₃).trans (Nat.sub_le _ _)
      have h1X_deg : (1 - X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
      exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le
        (natDegree_comp_le.trans (by nlinarith)) (natDegree_comp_le.trans (by nlinarith))))
    have hP'_deg : P'.natDegree ≤ T.d := natDegree_mul_le.trans (by
      have := natDegree_padeJacobiF1_le (R := ℤ) T.d T.k₂ T.k₃
      have := h.e₂_le_d; rw [natDegree_X_pow, k₂_def] at *; omega)
    have hAP : A = P' := sub_eq_zero.mp <| by
      by_contra hne
      have hle := natDegree_le_of_dvd hdvd hne
      have hdeg_div : ((X : ℤ[X]) ^ T.e₂ * (X - 1) ^ T.e₁).natDegree = T.e₂ + T.e₁ := by
        compute_degree!
      have hdeg_sub : (A - P').natDegree ≤ T.d :=
        (natDegree_sub_le _ _).trans (max_le hA_deg hP'_deg)
      have := h.two_mul_d_add_one; have := h.e₃_le_d; omega
    have hcomp2 := congrArg (fun p : ℤ[X] ↦ p.comp (1 - X)) hAP
    have h11 : (1 - (1 - X) : ℤ[X]) = X := by ring
    dsimp [A, P'] at hcomp2
    rw [mul_comp, C_comp, sub_comp, comp_assoc, comp_assoc, sub_comp, one_comp, X_comp, h11,
      comp_X, comp_X, mul_comp, pow_comp, X_comp] at hcomp2
    have hQP : Q - P = C ((-1 : ℤ) ^ T.k₃) * ((1 - X) ^ T.e₂ *
        (padeJacobiF1 (R := ℤ) T.d T.k₂ T.k₃).comp (1 - X)) := by
      have hmul := congrArg (fun p : ℤ[X] ↦ C ((-1 : ℤ) ^ T.k₃) * p) hcomp2
      rwa [← mul_assoc, hCsq, one_mul] at hmul
    have h1X2 : (1 - X : ℤ[X]) ^ T.e₂ = C ((-1 : ℤ) ^ T.e₂) * (X - 1) ^ T.e₂ := by
      rw [show (1 - X : ℤ[X]) = -(X - 1) by ring, neg_pow, map_pow, map_neg, map_one]
    have hsign_eq : (-1 : ℤ) ^ T.k₃ * (-1 : ℤ) ^ T.e₂ = -((-1 : ℤ) ^ T.k₁) := by
      have hk := h.k₁_add_k₃_add_one_eq_e₂
      rw [← pow_add, show T.k₃ + T.e₂ = (T.k₁ + 1) + 2 * T.k₃ by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one, pow_succ]; ring
    calc P - Q = -(Q - P) := by ring
      _ = (X - 1) ^ T.e₂ * (C (-((-1 : ℤ) ^ T.k₃ * (-1 : ℤ) ^ T.e₂)) *
            (padeJacobiF1 (R := ℤ) T.d T.k₂ T.k₃).comp (1 - X)) := by
          rw [hQP, h1X2, C_neg, C_mul]; ring
      _ = (X - 1) ^ T.e₂ * (C ((-1 : ℤ) ^ T.k₁) *
            (padeJacobiF1 (R := ℤ) T.d T.k₂ T.k₃).comp (1 - X)) := by
          rw [hsign_eq, neg_neg]
  have hmap := congrArg (_root_.Polynomial.map (Int.castRingHom R)) hint
  rw [_root_.Polynomial.map_sub, _root_.Polynomial.map_mul, _root_.Polynomial.map_pow,
    _root_.Polynomial.map_X, map_padeJacobiF1, map_padeJacobiQ, _root_.Polynomial.map_mul,
    _root_.Polynomial.map_pow, _root_.Polynomial.map_sub, _root_.Polynomial.map_X,
    _root_.Polynomial.map_one, _root_.Polynomial.map_mul, _root_.Polynomial.map_C,
    _root_.Polynomial.map_comp, _root_.Polynomial.map_sub, _root_.Polynomial.map_one,
    _root_.Polynomial.map_X, map_padeJacobiF1] at hmap
  simpa only [eq_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one] using hmap

/-- Over any field $K$ where $c_W$, $Q(0)$, and $Q(1)$ do not vanish,
$X^{e_1} F_{1; d, k_1, k_3}$ and $Q_{d, k_1, k_3}$ are coprime in $K[X]$. -/
lemma isCoprime_X_pow_mul_padeJacobiF1_padeJacobiQ {K : Type*} [Field K] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) (hcW : (T.wronskianConst : K) ≠ 0)
    (hQ0 : (padeJacobiQ (R := K) T.d T.k₁ T.k₃).eval 0 ≠ 0)
    (hQ1 : (padeJacobiQ (R := K) T.d T.k₁ T.k₃).eval 1 ≠ 0) :
    IsCoprime (X ^ T.e₁ * padeJacobiF1 (R := K) T.d T.k₁ T.k₃)
      (padeJacobiQ (R := K) T.d T.k₁ T.k₃) := by
  classical
  set P : K[X] := X ^ T.e₁ * padeJacobiF1 (R := K) T.d T.k₁ T.k₃
  set Q : K[X] := padeJacobiQ (R := K) T.d T.k₁ T.k₃
  rw [← EuclideanDomain.gcd_isUnit_iff]
  set G := EuclideanDomain.gcd P Q
  have hGP : G ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hGQ : G ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hGW : G ∣ wronskian P Q := by
    rw [wronskian]; exact dvd_sub (dvd_mul_of_dvd_left hGP _) (dvd_mul_of_dvd_right hGQ _)
  rw [wronskian_X_pow_mul_padeJacobiF1_padeJacobiQ h] at hGW
  have hc_ne : (-1 : K) ^ (T.k₁ + 1) * (T.wronskianConst : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcW
  have hGW' : G ∣ X ^ (T.e₁ - 1) * (X - 1) ^ (T.e₂ - 1) := by
    rcases hGW with ⟨U, hU⟩
    refine ⟨C ((-1 : K) ^ (T.k₁ + 1) * (T.wronskianConst : K))⁻¹ * U, ?_⟩
    have hinv : C ((-1 : K) ^ (T.k₁ + 1) * (T.wronskianConst : K))⁻¹ *
        C ((-1 : K) ^ (T.k₁ + 1) * (T.wronskianConst : K)) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hc_ne, C_1]
    linear_combination C ((-1 : K) ^ (T.k₁ + 1) * (T.wronskianConst : K))⁻¹ * hU -
      (X ^ (T.e₁ - 1) * (X - 1) ^ (T.e₂ - 1)) * hinv
  have hcopX : IsCoprime G (X : K[X]) :=
    (isCoprime_X_of_eval_zero_ne_zero fun hG0 ↦
      hQ0 (eval_eq_zero_of_dvd_of_eval_eq_zero hGQ hG0)).symm
  have hcopX1 : IsCoprime G (X - 1 : K[X]) := by
    have hG1 : G.eval 1 ≠ 0 := fun h0 ↦ hQ1 (eval_eq_zero_of_dvd_of_eval_eq_zero hGQ h0)
    rcases (dvd_iff_isRoot (p := G - C (G.eval 1)) (a := (1 : K))).mpr (by simp) with ⟨U, hU⟩
    rw [C_1] at hU
    refine ⟨C (G.eval 1)⁻¹, -C (G.eval 1)⁻¹ * U, ?_⟩
    have hinv : C (G.eval 1)⁻¹ * C (G.eval 1) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hG1, C_1]
    linear_combination C (G.eval 1)⁻¹ * hU + hinv
  exact isUnit_of_dvd_one
    (((hcopX.pow_right).mul_right hcopX1.pow_right).dvd_of_dvd_mul_left (by simpa using hGW'))

end BelyiType

end PadeJacobiIdentities

section NormalizedBelyiOverRat

open _root_.Polynomial
open PaperLib.Polynomial

namespace BelyiType

/-- Normalized numerator cofactor $F_1 \in \mathbb{Q}[X]$ scaled so $P(1) = Q(1) = 1$. -/
noncomputable def belyiF1 (T : BelyiType) : ℚ[X] :=
  C ((T.belyiNormConst : ℚ)⁻¹) * padeJacobiF1 (R := ℚ) T.d T.k₁ T.k₃

lemma belyiF1_def (T : BelyiType) :
    T.belyiF1 = C ((T.belyiNormConst : ℚ)⁻¹) * padeJacobiF1 (R := ℚ) T.d T.k₁ T.k₃ := by rfl

/-- Normalized denominator polynomial $Q \in \mathbb{Q}[X]$ scaled so $Q(1) = 1$. -/
noncomputable def belyiQ (T : BelyiType) : ℚ[X] :=
  C ((T.belyiNormConst : ℚ)⁻¹) * padeJacobiQ (R := ℚ) T.d T.k₁ T.k₃

lemma belyiQ_def (T : BelyiType) :
    T.belyiQ = C ((T.belyiNormConst : ℚ)⁻¹) * padeJacobiQ (R := ℚ) T.d T.k₁ T.k₃ := by rfl

/-- Normalized numerator polynomial $P = X^{e_1} F_1 \in \mathbb{Q}[X]$. -/
noncomputable def belyiP (T : BelyiType) : ℚ[X] := X ^ T.e₁ * T.belyiF1

/-- Normalized branch-$1$ cofactor $F_2 \in \mathbb{Q}[X]$ satisfying
$P - Q = (X - 1)^{e_2} F_2$. -/
noncomputable def belyiF2 (T : BelyiType) : ℚ[X] :=
  C ((-1 : ℚ) ^ T.k₁ * (T.belyiNormConst : ℚ)⁻¹) *
    (padeJacobiF1 (R := ℚ) T.d T.k₂ T.k₃).comp (1 - X)

lemma belyiF2_def (T : BelyiType) :
    T.belyiF2 = C ((-1 : ℚ) ^ T.k₁ * (T.belyiNormConst : ℚ)⁻¹) *
      (padeJacobiF1 (R := ℚ) T.d T.k₂ T.k₃).comp (1 - X) := by rfl

/-- Leading coefficient $\ell(f) := \ell(P) \in \mathbb{Q}$ of `T.belyiP`. -/
noncomputable def belyiLeadCoeff (T : BelyiType) : ℚ := T.belyiP.leadingCoeff

lemma belyiLeadCoeff_def (T : BelyiType) : T.belyiLeadCoeff = T.belyiP.leadingCoeff := by rfl

/-- Factorization at $0$: `T.belyiP = X ^ T.e₁ * T.belyiF1`. -/
lemma belyiP_eq_X_pow_mul_belyiF1 (T : BelyiType) : T.belyiP = X ^ T.e₁ * T.belyiF1 := by rfl

/-- Factorization at $1$: `T.belyiP - T.belyiQ = (X - 1) ^ T.e₂ * T.belyiF2`. -/
theorem belyiP_sub_belyiQ_eq {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiP - T.belyiQ = (X - 1) ^ T.e₂ * T.belyiF2 := by
  rw [belyiP_eq_X_pow_mul_belyiF1, belyiF1_def, belyiQ_def, belyiF2_def]
  have hraw := X_pow_mul_padeJacobiF1_sub_padeJacobiQ_eq (R := ℚ) h
  calc X ^ T.e₁ * (C (T.belyiNormConst : ℚ)⁻¹ * padeJacobiF1 T.d T.k₁ T.k₃) -
          C (T.belyiNormConst : ℚ)⁻¹ * padeJacobiQ T.d T.k₁ T.k₃
      = C (T.belyiNormConst : ℚ)⁻¹ *
          (X ^ T.e₁ * padeJacobiF1 T.d T.k₁ T.k₃ - padeJacobiQ T.d T.k₁ T.k₃) := by ring
    _ = (X - 1) ^ T.e₂ * (C ((-1 : ℚ) ^ T.k₁ * (T.belyiNormConst : ℚ)⁻¹) *
          (padeJacobiF1 T.d T.k₂ T.k₃).comp (1 - X)) := by rw [hraw, C_mul]; ring

lemma natDegree_belyiF1 {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiF1.natDegree = T.k₁ := by
  have hnorm : (T.belyiNormConst : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h)))
  rw [belyiF1_def, natDegree_C_mul hnorm]
  refine le_antisymm (natDegree_padeJacobiF1_le T.d T.k₁ T.k₃) (le_natDegree_of_ne_zero ?_)
  rw [coeff_k₁_padeJacobiF1,
    show T.d - 1 - T.k₃ = T.e₃ - 1 by have := h.e₃_le_d; rw [k₃_def]; omega]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by have := h.k₁_lt_e₃; omega))))

lemma natDegree_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiQ.natDegree = T.k₃ := by
  have hnorm : (T.belyiNormConst : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h)))
  rw [belyiQ_def, natDegree_C_mul hnorm]
  refine le_antisymm (natDegree_padeJacobiQ_le T.d T.k₁ T.k₃) (le_natDegree_of_ne_zero ?_)
  rw [coeff_k₃_padeJacobiQ]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.sub_le _ _)))

lemma natDegree_belyiP {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiP.natDegree = T.d := by
  have hF1_ne : T.belyiF1 ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff T.k₁) h0
    rw [belyiF1_def, coeff_C_mul, coeff_k₁_padeJacobiF1, coeff_zero,
      show T.d - 1 - T.k₃ = T.e₃ - 1 by have := h.e₃_le_d; rw [k₃_def]; omega] at hcoeff
    have hnorm : (T.belyiNormConst : ℚ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h)))
    have hch : ((T.e₃ - 1).choose T.k₁ : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by have := h.k₁_lt_e₃; omega)))
    exact mul_ne_zero hnorm (mul_ne_zero (pow_ne_zero _ (by norm_num)) hch) hcoeff
  rw [belyiP_eq_X_pow_mul_belyiF1, natDegree_mul (pow_ne_zero _ X_ne_zero) hF1_ne, natDegree_X_pow,
    natDegree_belyiF1 h, k₁_def, Nat.add_sub_of_le h.e₁_le_d]

/-- Closed-form formula for the leading coefficient $\ell(P)$ of `T.belyiP`. -/
theorem belyiLeadCoeff_eq {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiLeadCoeff =
      (-1 : ℚ) ^ T.k₁ * ((T.e₃ - 1).choose T.k₁ : ℚ) / (T.belyiNormConst : ℚ) := by
  have hd_eq : T.d = T.k₁ + T.e₁ := by have := h.e₁_le_d; rw [k₁_def]; omega
  rw [belyiLeadCoeff_def, ← coeff_natDegree, natDegree_belyiP h,
    show T.belyiP.coeff T.d = T.belyiP.coeff (T.k₁ + T.e₁) by congr 1,
    belyiP_eq_X_pow_mul_belyiF1, belyiF1_def, coeff_X_pow_mul, coeff_C_mul, coeff_k₁_padeJacobiF1,
    show T.d - 1 - T.k₃ = T.e₃ - 1 by have := h.e₃_le_d; rw [k₃_def]; omega]
  ring

lemma eval_zero_belyiP {T : BelyiType} (h : T.IsGenusZeroSingleCycle) : T.belyiP.eval 0 = 0 := by
  rw [belyiP_eq_X_pow_mul_belyiF1, eval_mul, eval_pow, eval_X,
    zero_pow (Nat.ne_of_gt h.one_le_e₁), zero_mul]

lemma eval_one_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle) : T.belyiQ.eval 1 = 1 := by
  have hnorm : (T.belyiNormConst : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h))
  rw [belyiQ_def, eval_mul, eval_C, eval_one_padeJacobiQ h, inv_mul_cancel₀ hnorm]

lemma eval_one_belyiP {T : BelyiType} (h : T.IsGenusZeroSingleCycle) : T.belyiP.eval 1 = 1 := by
  have h1 := congrArg (eval 1) (belyiP_sub_belyiQ_eq h)
  rw [eval_sub, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self,
    zero_pow (Nat.ne_of_gt h.one_le_e₂), zero_mul] at h1
  exact (sub_eq_zero.mp h1).trans (eval_one_belyiQ h)

lemma eval_zero_belyiQ_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiQ.eval 0 ≠ 0 := by
  have hnorm : (T.belyiNormConst : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h)))
  rw [belyiQ_def, eval_mul, eval_C, eval_zero_padeJacobiQ,
    show T.d - 1 - T.k₁ = T.e₁ - 1 by have := h.e₁_le_d; rw [k₁_def]; omega]
  exact mul_ne_zero hnorm (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by have := h.k₃_lt_e₁; omega)))))

/-- Wronskian differential identity for `(T.belyiP, T.belyiQ)` over $\mathbb{Q}[X]$. -/
theorem wronskian_belyiP_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    wronskian T.belyiP T.belyiQ =
      C ((-1 : ℚ) ^ (T.k₁ + 1) * (T.wronskianConst : ℚ) / (T.belyiNormConst : ℚ) ^ 2) *
        X ^ (T.e₁ - 1) * (X - 1) ^ (T.e₂ - 1) := by
  rw [belyiP_eq_X_pow_mul_belyiF1, belyiF1_def, belyiQ_def,
    show X ^ T.e₁ * (C (T.belyiNormConst : ℚ)⁻¹ * padeJacobiF1 T.d T.k₁ T.k₃) =
      C (T.belyiNormConst : ℚ)⁻¹ * (X ^ T.e₁ * padeJacobiF1 T.d T.k₁ T.k₃) by ring,
    wronskian_C_mul_left, wronskian_C_mul_right, wronskian_X_pow_mul_padeJacobiF1_padeJacobiQ h]
  simp only [← mul_assoc, ← C_mul]; congr 2; congr 1; ring

lemma isCoprime_belyiP_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    IsCoprime T.belyiP T.belyiQ := by
  have hnorm : (T.belyiNormConst : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h)))
  have hcW : (T.wronskianConst : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (wronskianConst_pos h))
  have hQ0 : (padeJacobiQ (R := ℚ) T.d T.k₁ T.k₃).eval 0 ≠ 0 := by
    rw [eval_zero_padeJacobiQ,
      show T.d - 1 - T.k₁ = T.e₁ - 1 by have := h.e₁_le_d; rw [k₁_def]; omega]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by have := h.k₃_lt_e₁; omega))))
  have hQ1 : (padeJacobiQ (R := ℚ) T.d T.k₁ T.k₃).eval 1 ≠ 0 := by
    rw [eval_one_padeJacobiQ h]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h))
  have hcop := isCoprime_X_pow_mul_padeJacobiF1_padeJacobiQ h hcW hQ0 hQ1
  rw [belyiP_eq_X_pow_mul_belyiF1, belyiF1_def, belyiQ_def,
    show X ^ T.e₁ * (C (T.belyiNormConst : ℚ)⁻¹ * padeJacobiF1 T.d T.k₁ T.k₃) =
      C (T.belyiNormConst : ℚ)⁻¹ * (X ^ T.e₁ * padeJacobiF1 T.d T.k₁ T.k₃) by ring]
  exact (isCoprime_mul_unit_left_left (isUnit_C.mpr hnorm.isUnit) _ _).mpr
    ((isCoprime_mul_unit_left_right (isUnit_C.mpr hnorm.isUnit) _ _).mpr hcop)

/-- `(T.belyiP, T.belyiQ)` is a rational map pair of formal degree `T.d` over $\mathbb{Q}$. -/
theorem isRationalMapPair_belyiP_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    IsRationalMapPair T.d T.belyiP T.belyiQ := by
  have hP0 : T.belyiP ≠ 0 := fun h0 ↦ by
    have := natDegree_belyiP h; rw [h0, natDegree_zero] at this; have := h.one_le_d; omega
  refine ⟨Or.inl hP0, ?_, isCoprime_belyiP_belyiQ h⟩
  rw [natDegree_belyiP h, natDegree_belyiQ h, k₃_def]; exact max_eq_left (Nat.sub_le _ _)

/-- Over any characteristic-$0$ field $L$, the normalized Belyi map fixes $0 \in \mathbb{P}^1(L)$.
-/
theorem evalP1_belyi_zero (L : Type*) [Field L] [Algebra ℚ L] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) :
    _root_.Polynomial.evalP1 L T.d T.belyiP T.belyiQ (P1.finite 0) = P1.finite 0 := by
  have hP := (isRationalMapPair_belyiP_belyiQ h).natDegree_left_le
  have hQ := (isRationalMapPair_belyiP_belyiQ h).natDegree_right_le
  rw [evalP1_finite hP hQ 0]
  have h0P : aeval (0 : L) T.belyiP = 0 := by
    rw [show (0 : L) = algebraMap ℚ L 0 from (map_zero _).symm, aeval_algebraMap_apply,
      coe_aeval_eq_eval, eval_zero_belyiP h, map_zero]
  have h0Q : aeval (0 : L) T.belyiQ ≠ 0 := by
    rw [show (0 : L) = algebraMap ℚ L 0 from (map_zero _).symm, aeval_algebraMap_apply,
      coe_aeval_eq_eval, map_zero]
    exact (map_ne_zero_iff (algebraMap ℚ L) (algebraMap ℚ L).injective).mpr
      (eval_zero_belyiQ_ne_zero h)
  rw [h0P, P1.mkHom_of_ne_zero 0 h0Q, zero_div]

/-- Over any characteristic-$0$ field $L$, the normalized Belyi map fixes $1 \in \mathbb{P}^1(L)$.
-/
theorem evalP1_belyi_one (L : Type*) [Field L] [Algebra ℚ L] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) :
    _root_.Polynomial.evalP1 L T.d T.belyiP T.belyiQ (P1.finite 1) = P1.finite 1 := by
  have hP := (isRationalMapPair_belyiP_belyiQ h).natDegree_left_le
  have hQ := (isRationalMapPair_belyiP_belyiQ h).natDegree_right_le
  rw [evalP1_finite hP hQ 1]
  have h1P : aeval (1 : L) T.belyiP = 1 := by
    rw [show (1 : L) = algebraMap ℚ L 1 from (map_one _).symm, aeval_algebraMap_apply,
      coe_aeval_eq_eval, eval_one_belyiP h, map_one]
  have h1Q : aeval (1 : L) T.belyiQ = 1 := by
    rw [show (1 : L) = algebraMap ℚ L 1 from (map_one _).symm, aeval_algebraMap_apply,
      coe_aeval_eq_eval, eval_one_belyiQ h, map_one]
  rw [h1P, h1Q, P1.mkHom_one]

/-- Over any characteristic-$0$ field $L$, the normalized Belyi map fixes
$\infty \in \mathbb{P}^1(L)$. -/
theorem evalP1_belyi_infty (L : Type*) [Field L] [Algebra ℚ L] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) :
    _root_.Polynomial.evalP1 L T.d T.belyiP T.belyiQ P1.infty = P1.infty := by
  rw [evalP1_infty]
  have hQd : T.belyiQ.coeff T.d = 0 := coeff_eq_zero_of_natDegree_lt <| by
    rw [natDegree_belyiQ h, k₃_def]; have := h.one_le_d; have := h.one_le_e₃; omega
  rw [hQd, map_zero, P1.mkHom_zero_right]

end BelyiType

end NormalizedBelyiOverRat

section NormalizedBelyiUniqueness

open _root_.Polynomial

namespace BelyiType

/-- A polynomial pair $(P, Q) \in K[X]^2$ is a normalized Belyi pair of type $(d; e_1, e_2, e_3)$
if $P, Q$ are coprime, $\deg P = d$, $\deg Q = d - e_3$, $X^{e_1} \mid P$,
$(X - 1)^{e_2} \mid (P - Q)$, and $Q(1) \neq 0$. -/
def IsNormalizedBelyiPair {K : Type*} [Field K] (T : BelyiType) (P Q : K[X]) : Prop :=
  IsCoprime P Q ∧ P.natDegree = T.d ∧ Q.natDegree = T.k₃ ∧
    (X : K[X]) ^ T.e₁ ∣ P ∧ (X - 1 : K[X]) ^ T.e₂ ∣ (P - Q) ∧ Q.eval 1 ≠ 0

@[grind =] lemma isNormalizedBelyiPair_iff {K : Type*} [Field K] (T : BelyiType)
    (P Q : K[X]) :
    T.IsNormalizedBelyiPair P Q ↔
      IsCoprime P Q ∧ P.natDegree = T.d ∧ Q.natDegree = T.k₃ ∧
        (X : K[X]) ^ T.e₁ ∣ P ∧ (X - 1 : K[X]) ^ T.e₂ ∣ (P - Q) ∧ Q.eval 1 ≠ 0 := by rfl

lemma IsNormalizedBelyiPair.isRationalMapPair {K : Type*} [Field K] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) {P Q : K[X]} (hPQ : T.IsNormalizedBelyiPair P Q) :
    IsRationalMapPair T.d P Q := by
  rcases hPQ with ⟨hcop, hdegP, hdegQ, _, _, _⟩
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdegP; have := h.one_le_d; omega
  refine ⟨Or.inl hP0, ?_, hcop⟩
  rw [hdegP, hdegQ, k₃_def]; exact max_eq_left (Nat.sub_le _ _)

/-- Over any characteristic-$0$ field $K$, the mapped canonical pair `(T.belyiP, T.belyiQ)` is a
normalized Belyi pair of type `T`. -/
theorem isNormalizedBelyiPair_belyiP_belyiQ {K : Type*} [Field K] [CharZero K] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) :
    T.IsNormalizedBelyiPair
      (T.belyiP.map (algebraMap ℚ K)) (T.belyiQ.map (algebraMap ℚ K)) := by
  set φ := algebraMap ℚ K
  have hinj : Function.Injective φ := φ.injective
  refine ⟨(isCoprime_belyiP_belyiQ h).map (_root_.Polynomial.mapRingHom φ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_map_eq_of_injective hinj, natDegree_belyiP h]
  · rw [natDegree_map_eq_of_injective hinj, natDegree_belyiQ h]
  · exact ⟨T.belyiF1.map φ, by simp [belyiP_eq_X_pow_mul_belyiF1]⟩
  · exact ⟨T.belyiF2.map φ, by
      simpa using congrArg (_root_.Polynomial.map φ) (belyiP_sub_belyiQ_eq h)⟩
  · rw [← map_one φ, eval_map, eval₂_hom, eval_one_belyiQ h, map_one]; exact one_ne_zero

private lemma eq_C_mul_belyiPQ_aux {K : Type*} [Field K] [CharZero K] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) {P Q : K[X]} (hPQ : T.IsNormalizedBelyiPair P Q) :
    P * T.belyiQ.map (algebraMap ℚ K) = T.belyiP.map (algebraMap ℚ K) * Q := by
  set P₀ : K[X] := T.belyiP.map (algebraMap ℚ K)
  set Q₀ : K[X] := T.belyiQ.map (algebraMap ℚ K)
  have h0 : T.IsNormalizedBelyiPair P₀ Q₀ := isNormalizedBelyiPair_belyiP_belyiQ h
  set H : K[X] := P * Q₀ - P₀ * Q
  have hdvdX : (X : K[X]) ^ T.e₁ ∣ H :=
    dvd_sub (dvd_mul_of_dvd_left hPQ.2.2.2.1 _) (dvd_mul_of_dvd_left h0.2.2.2.1 _)
  have hdvdX1 : (X - 1 : K[X]) ^ T.e₂ ∣ H := by
    rw [show H = (P - Q) * Q₀ - (P₀ - Q₀) * Q by dsimp [H]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hPQ.2.2.2.2.1 _) (dvd_mul_of_dvd_left h0.2.2.2.2.1 _)
  have hdvd : (X : K[X]) ^ T.e₁ * (X - 1) ^ T.e₂ ∣ H :=
    (IsCoprime.pow ⟨1, -1, by ring⟩).mul_dvd hdvdX hdvdX1
  refine sub_eq_zero.mp ?_
  by_contra hne
  have hle := natDegree_le_of_dvd hdvd hne
  have hdeg_div : ((X : K[X]) ^ T.e₁ * (X - 1) ^ T.e₂).natDegree = T.e₁ + T.e₂ := by compute_degree!
  have hdegH : H.natDegree ≤ T.d + T.k₃ :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [hPQ.2.1, h0.2.2.1]))
      (natDegree_mul_le.trans (by rw [h0.2.1, hPQ.2.2.1])))
  have := h.two_mul_d_add_one; have := h.e₃_le_d; rw [k₃_def] at hdegH; omega

/-- Uniqueness of the denominator up to scalar over characteristic $0$:
$Q = Q(1) \cdot Q_{\mathrm{can}}$. -/
theorem IsNormalizedBelyiPair.eq_C_mul_belyiQ {K : Type*} [Field K] [CharZero K] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) {P Q : K[X]} (hPQ : T.IsNormalizedBelyiPair P Q) :
    Q = C (Q.eval 1) * T.belyiQ.map (algebraMap ℚ K) := by
  set Q₀ : K[X] := T.belyiQ.map (algebraMap ℚ K)
  have h0 := isNormalizedBelyiPair_belyiP_belyiQ (K := K) h
  have hdvd : Q₀ ∣ Q :=
    h0.1.symm.dvd_of_dvd_mul_left ⟨P, (eq_C_mul_belyiPQ_aux h hPQ).symm.trans (mul_comm _ _)⟩
  rcases hdvd with ⟨U, hU⟩
  have hQ₀_ne : Q₀ ≠ 0 := fun hzero ↦ h0.2.2.2.2.2 (by dsimp [Q₀] at hzero; simp [hzero])
  have hU_ne : U ≠ 0 := fun hzero ↦ hPQ.2.2.2.2.2 (by simp [hU, hzero])
  have hU_eq : U = C (U.coeff 0) := eq_C_of_natDegree_eq_zero <| by
    have hdeg := congrArg natDegree hU
    rw [natDegree_mul hQ₀_ne hU_ne, h0.2.2.1, hPQ.2.2.1] at hdeg; omega
  have hQ₀1 : Q₀.eval 1 = 1 := by
    dsimp [Q₀]; rw [← map_one (algebraMap ℚ K), eval_map, eval₂_hom, eval_one_belyiQ h, map_one]
  have hcoeff : Q.eval 1 = U.coeff 0 := by
    have := congrArg (eval 1) hU
    rw [hU_eq, eval_mul, hQ₀1, one_mul, eval_C] at this; exact this
  calc Q = Q₀ * U := hU
    _ = C (Q.eval 1) * Q₀ := by rw [hU_eq, ← hcoeff, mul_comm]

/-- Uniqueness of the numerator up to scalar over characteristic $0$:
$P = Q(1) \cdot P_{\mathrm{can}}$. -/
theorem IsNormalizedBelyiPair.eq_C_mul_belyiP {K : Type*} [Field K] [CharZero K] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) {P Q : K[X]} (hPQ : T.IsNormalizedBelyiPair P Q) :
    P = C (Q.eval 1) * T.belyiP.map (algebraMap ℚ K) := by
  have h0 := isNormalizedBelyiPair_belyiP_belyiQ (K := K) h
  have hQ₀_ne : T.belyiQ.map (algebraMap ℚ K) ≠ 0 := fun hzero ↦ h0.2.2.2.2.2 (by simp [hzero])
  have hcross := eq_C_mul_belyiPQ_aux h hPQ
  rw [hPQ.eq_C_mul_belyiQ h] at hcross
  exact mul_right_cancel₀ hQ₀_ne (by linear_combination hcross)

/-- Rigidity over characteristic $0$: every normalized Belyi pair $(P, Q)$ of type `T` induces the
same rational map on $\mathbb{P}^1(K)$ as `(T.belyiP, T.belyiQ)`. -/
theorem IsNormalizedBelyiPair.evalP1_eq {K : Type*} [Field K] [CharZero K] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) {P Q : K[X]} (hPQ : T.IsNormalizedBelyiPair P Q) :
    _root_.Polynomial.evalP1 K T.d P Q =
      _root_.Polynomial.evalP1 K T.d
        (T.belyiP.map (algebraMap ℚ K)) (T.belyiQ.map (algebraMap ℚ K)) := by
  ext z
  set c : K := Q.eval 1
  have hP : P = C c * T.belyiP.map (algebraMap ℚ K) := hPQ.eq_C_mul_belyiP h
  have hQ : Q = C c * T.belyiQ.map (algebraMap ℚ K) := hPQ.eq_C_mul_belyiQ h
  rw [hP, hQ, evalP1_C_mul T.d _ _ hPQ.2.2.2.2.2 z]

private lemma exists_isNormalizedBelyiPair :
    ∃ (T : BelyiType) (P Q : ℚ[X]), T.IsNormalizedBelyiPair P Q :=
  ⟨⟨3, 2, 2, 3⟩, _, _,
    isNormalizedBelyiPair_belyiP_belyiQ (by rw [isGenusZeroSingleCycle_iff]; decide)⟩

private lemma exists_not_isNormalizedBelyiPair :
    ∃ (T : BelyiType) (P Q : ℚ[X]), ¬ T.IsNormalizedBelyiPair P Q :=
  ⟨⟨3, 2, 2, 3⟩, 0, 0, fun h ↦ by simpa using h.2.2.2.2.2⟩

end BelyiType

end NormalizedBelyiUniqueness

section ExplicitBelyiFamilies

open _root_.Polynomial
open PaperLib.Polynomial

private lemma factorial_mul_choose_eq_prod_range (n r : ℕ) :
    r.factorial * n.choose r = ∏ j ∈ Finset.range r, (n - j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    have h := Nat.choose_succ_right_eq n r
    calc (r + 1) * r.factorial * n.choose (r + 1)
        = r.factorial * (n.choose (r + 1) * (r + 1)) := by ring
      _ = r.factorial * n.choose r * (n - r) := by rw [h]; ring

private lemma prod_Icc_sub_eq_prod_range (d k i : ℕ) :
    ∏ j ∈ Finset.Icc (k + i + 1) (2 * k), (d - j) =
      ∏ r ∈ Finset.range (k - i), (d - k - 1 - i - r) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one,
    show 2 * k + 1 - (k + i + 1) = k - i by omega]
  exact Finset.prod_congr rfl fun r _ ↦ by omega

namespace BelyiType

/-- For any polynomial Belyi type ($e_3 = d$), `T.belyiQ = 1`. -/
lemma belyiQ_of_e₃_eq_d {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (he₃ : T.e₃ = T.d) :
    T.belyiQ = 1 := by
  have hk₃ : T.k₃ = 0 := by rw [k₃_def, he₃, Nat.sub_self]
  rw [belyiQ_def, belyiNormConst_of_e₃_eq_d h he₃, hk₃, padeJacobiQ_zero_right]; simp

/-- The polynomial dynamical Belyi family $(d; d - k, k + 1, d)$. -/
@[expose] def polynomialFamilyType (d k : ℕ) : BelyiType := ⟨d, d - k, k + 1, d⟩

lemma polynomialFamilyType_def (d k : ℕ) :
    polynomialFamilyType d k = ⟨d, d - k, k + 1, d⟩ := rfl

lemma isGenusZeroSingleCycle_polynomialFamilyType {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d - 1) :
    (polynomialFamilyType d k).IsGenusZeroSingleCycle := by
  rw [isGenusZeroSingleCycle_iff, polynomialFamilyType_def]; dsimp only
  exact ⟨hd, by omega, by omega, hd, by omega, by omega, le_rfl, by omega⟩

lemma isAbstractBelyiType_polynomialFamilyType {d k : ℕ} (hkd1 : k + 2 ≤ d)
    (hkd2 : d ≤ 2 * k + 1) : (polynomialFamilyType d k).IsAbstractBelyiType := by
  rw [isAbstractBelyiType_iff, polynomialFamilyType_def]; dsimp only
  exact ⟨by omega, by omega, by omega, le_rfl, by omega⟩

@[simp] lemma belyiQ_polynomialFamilyType {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d - 1) :
    (polynomialFamilyType d k).belyiQ = 1 :=
  belyiQ_of_e₃_eq_d (isGenusZeroSingleCycle_polynomialFamilyType hd hkd) rfl

/-- Leading coefficient formula for `polynomialFamilyType d k`:
$\ell(f) = (-1)^k \binom{d - 1}{k}$. -/
theorem belyiLeadCoeff_polynomialFamilyType {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d - 1) :
    (polynomialFamilyType d k).belyiLeadCoeff = (-1 : ℚ) ^ k * ((d - 1).choose k : ℚ) := by
  have h := isGenusZeroSingleCycle_polynomialFamilyType hd hkd
  have hk₁ : (polynomialFamilyType d k).k₁ = k := by
    rw [k₁_def, polynomialFamilyType_def]; dsimp only; omega
  rw [belyiLeadCoeff_eq h, belyiNormConst_of_e₃_eq_d h rfl, hk₁]
  simp [polynomialFamilyType_def]

/-- Explicit closed-form formula for the polynomial Belyi family $(d; d - k, k + 1, d)$:
$f(X) = c X^{d - k} \sum_{i = 0}^{k} a_i X^{k - i}$ where
$c = \frac{1}{k!} \prod_{j = 0}^{k} (d - j)$ and $a_i = \frac{(-1)^{k - i}}{d - i} \binom{k}{i}$. -/
theorem belyiP_polynomialFamilyType {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d - 1) :
    (polynomialFamilyType d k).belyiP =
      C ((∏ j ∈ Finset.range (k + 1), ((d : ℚ) - (j : ℚ))) / (k.factorial : ℚ)) *
        X ^ (d - k) *
        ∑ i ∈ Finset.range (k + 1),
          C ((-1 : ℚ) ^ (k - i) / ((d : ℚ) - (i : ℚ)) * (k.choose i : ℚ)) *
            X ^ (k - i) := by
  have h := isGenusZeroSingleCycle_polynomialFamilyType hd hkd
  have hk₁ : (polynomialFamilyType d k).k₁ = k := by
    rw [k₁_def, polynomialFamilyType_def]; dsimp only; omega
  have hk₃ : (polynomialFamilyType d k).k₃ = 0 := by
    rw [k₃_def, polynomialFamilyType_def]; dsimp only; exact Nat.sub_self d
  rw [belyiP_eq_X_pow_mul_belyiF1, belyiF1_def, belyiNormConst_of_e₃_eq_d h rfl, hk₁, hk₃,
    polynomialFamilyType_def, padeJacobiF1]
  simp only [Nat.cast_one, inv_one, C_1, one_mul, Nat.sub_zero]
  rw [mul_comm (C _), mul_assoc]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← mul_assoc, ← C_mul]; congr 2
  have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdi_ne : (d : ℚ) - (i : ℚ) ≠ 0 := by
    have : (i : ℚ) < (d : ℚ) := Nat.cast_lt.mpr (by omega); linarith
  have hprod : ∏ j ∈ Finset.range (k + 1), ((d : ℚ) - (j : ℚ)) =
      ((k + 1).factorial * d.choose (k + 1) : ℕ) := by
    rw [factorial_mul_choose_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j hj ↦
      (Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)).symm
  have hcomb : k.factorial * (d - i) * (d.choose i * (d - 1 - i).choose (k - i)) =
      (k + 1).factorial * d.choose (k + 1) * k.choose i := by
    have h1 := Nat.choose_mul (n := d) (k := k + 1) (s := i) (by omega)
    have h2 : (d - i) * (d - 1 - i).choose (k - i) = (k + 1 - i) * (d - i).choose (k + 1 - i) := by
      have hsucc := Nat.add_one_mul_choose_eq (d - 1 - i) (k - i)
      rw [show d - 1 - i + 1 = d - i by omega, show k - i + 1 = k + 1 - i by omega] at hsucc
      linarith
    have h3 : (k + 1) * k.choose i = (k + 1 - i) * (k + 1).choose i := by
      have hch := Nat.add_one_mul_choose_eq k (k - i)
      rw [Nat.choose_symm hi_le] at hch
      have hsym : (k + 1).choose (k - i + 1) = (k + 1).choose i := by
        rw [← Nat.choose_symm (by omega : i ≤ k + 1), show k + 1 - i = k - i + 1 by omega]
      rw [hsym, show k - i + 1 = k + 1 - i by omega] at hch; linarith
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1 - i)
    calc (k + 1 - i) * (k.factorial * (d - i) * (d.choose i * (d - 1 - i).choose (k - i)))
        = k.factorial * (k + 1 - i) * (d.choose i * ((d - i) * (d - 1 - i).choose (k - i))) := by
            ring
      _ = k.factorial * (k + 1 - i) * (k + 1 - i) *
            (d.choose i * (d - i).choose (k + 1 - i)) := by rw [h2]; ring
      _ = k.factorial * (k + 1 - i) * d.choose (k + 1) * ((k + 1 - i) * (k + 1).choose i) := by
            rw [← h1]; ring
      _ = (k + 1 - i) * ((k + 1).factorial * d.choose (k + 1) * k.choose i) := by
            rw [← h3, Nat.factorial_succ]; ring
  have hcombQ : (k.factorial : ℚ) * ((d : ℚ) - (i : ℚ)) *
      ((d.choose i : ℚ) * ((d - 1 - i).choose (k - i) : ℚ)) =
      (((k + 1).factorial * d.choose (k + 1) : ℕ) : ℚ) * (k.choose i : ℚ) := by
    have hcast :
        (((k.factorial * (d - i) * (d.choose i * (d - 1 - i).choose (k - i)) : ℕ)) : ℚ) =
        (((k + 1).factorial * d.choose (k + 1) * k.choose i : ℕ) : ℚ) := by exact_mod_cast hcomb
    push_cast [Nat.cast_sub (by omega : i ≤ d)] at hcast ⊢; linarith
  rw [hprod]; field_simp [hfac_ne, hdi_ne]; linear_combination hcombQ

/-- For $d \ge 2$ and $k = 1$, `(polynomialFamilyType d 1).belyiP = -(d - 1) X^d + d X^{d - 1}`. -/
theorem belyiP_polynomialFamilyType_one {d : ℕ} (hd : 2 ≤ d) :
    (polynomialFamilyType d 1).belyiP =
      C (-((d : ℚ) - 1)) * X ^ d + C (d : ℚ) * X ^ (d - 1) := by
  have h := isGenusZeroSingleCycle_polynomialFamilyType
    (by omega : 1 ≤ d) (by omega : 1 ≤ d - 1)
  have hk₁ : (polynomialFamilyType d 1).k₁ = 1 := by
    rw [k₁_def, polynomialFamilyType_def]; dsimp only; omega
  have hk₃ : (polynomialFamilyType d 1).k₃ = 0 := by
    rw [k₃_def, polynomialFamilyType_def]; dsimp only; exact Nat.sub_self d
  rw [belyiP_eq_X_pow_mul_belyiF1, belyiF1_def, belyiNormConst_of_e₃_eq_d h rfl, hk₁, hk₃,
    polynomialFamilyType_def, padeJacobiF1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_one, inv_one, C_1, one_mul, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_one_right, mul_one, Nat.cast_sub (by omega : 1 ≤ d)]
  have hXd : (X : ℚ[X]) ^ (d - 1) * X = X ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  calc (X : ℚ[X]) ^ (d - 1) * (C ((-1 : ℚ) * ((d : ℚ) - 1)) * X + C (d : ℚ))
      = C (-((d : ℚ) - 1)) * ((X : ℚ[X]) ^ (d - 1) * X) + C (d : ℚ) * X ^ (d - 1) := by
          rw [neg_one_mul]; ring
    _ = C (-((d : ℚ) - 1)) * X ^ d + C (d : ℚ) * X ^ (d - 1) := by rw [hXd]

/-- The symmetric dynamical Belyi family $(d; d - k, 2k + 1, d - k)$. -/
@[expose] def symmetricFamilyType (d k : ℕ) : BelyiType := ⟨d, d - k, 2 * k + 1, d - k⟩

lemma symmetricFamilyType_def (d k : ℕ) :
    symmetricFamilyType d k = ⟨d, d - k, 2 * k + 1, d - k⟩ := rfl

lemma isGenusZeroSingleCycle_symmetricFamilyType {d k : ℕ} (hd : 1 ≤ d)
    (hkd : 2 * k ≤ d - 1) : (symmetricFamilyType d k).IsGenusZeroSingleCycle := by
  rw [isGenusZeroSingleCycle_iff, symmetricFamilyType_def]; dsimp only
  exact ⟨hd, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma isAbstractBelyiType_symmetricFamilyType {d k : ℕ} (hk : 1 ≤ k) (hkd : d = 3 * k + 1) :
    (symmetricFamilyType d k).IsAbstractBelyiType := by
  rw [isAbstractBelyiType_iff, symmetricFamilyType_def]; dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- The unsigned coefficient
$a_i := \binom{k}{i} \left(\prod_{j = k + i + 1}^{2k} (d - j)\right)
\left(\prod_{j = 0}^{i - 1} (d - j)\right)$
for the symmetric Belyi family $(d; d - k, 2k + 1, d - k)$. -/
@[expose] def symmetricFamilyCoeff (d k i : ℕ) : ℕ :=
  k.choose i * (∏ j ∈ Finset.Icc (k + i + 1) (2 * k), (d - j)) *
    (∏ j ∈ Finset.range i, (d - j))

/-- Combinatorial identity: for $i \le k$,
$a_i = k! \binom{d}{i} \binom{d - k - i - 1}{k - i}$. -/
theorem symmetricFamilyCoeff_eq_factorial_mul_choose {d k i : ℕ} (hi : i ≤ k) :
    symmetricFamilyCoeff d k i =
      k.factorial * d.choose i * (d - k - i - 1).choose (k - i) := by
  rw [symmetricFamilyCoeff, prod_Icc_sub_eq_prod_range]
  have hfac := (Nat.choose_mul_factorial_mul_factorial hi).symm
  have h1 := factorial_mul_choose_eq_prod_range d i
  have h2 := factorial_mul_choose_eq_prod_range (d - k - i - 1) (k - i)
  have hsub : d - k - 1 - i = d - k - i - 1 := by omega
  calc k.choose i * (∏ r ∈ Finset.range (k - i), (d - k - 1 - i - r)) *
          (∏ j ∈ Finset.range i, (d - j))
      = k.choose i * ((k - i).factorial * (d - k - i - 1).choose (k - i)) *
          (i.factorial * d.choose i) := by rw [hsub, ← h1, ← h2]
    _ = (k.choose i * i.factorial * (k - i).factorial) * d.choose i *
          (d - k - i - 1).choose (k - i) := by ring
    _ = k.factorial * d.choose i * (d - k - i - 1).choose (k - i) := by rw [← hfac]

/-- For the symmetric Belyi family $(d; d - k, 2k + 1, d - k)$, $Q(0) = \ell(P)$. -/
theorem eval_zero_belyiQ_symmetricFamilyType_eq_leadCoeff {d k : ℕ} (hd : 1 ≤ d)
    (hkd : 2 * k ≤ d - 1) :
    (symmetricFamilyType d k).belyiQ.eval 0 = (symmetricFamilyType d k).belyiLeadCoeff := by
  have h := isGenusZeroSingleCycle_symmetricFamilyType hd hkd
  have hk₁ : (symmetricFamilyType d k).k₁ = k := by
    rw [k₁_def, symmetricFamilyType_def]; dsimp only; omega
  have hk₃ : (symmetricFamilyType d k).k₃ = k := by
    rw [k₃_def, symmetricFamilyType_def]; dsimp only; omega
  rw [belyiLeadCoeff_eq h, belyiQ_def, eval_mul, eval_C, eval_zero_padeJacobiQ, hk₁, hk₃]
  simp only [symmetricFamilyType_def, div_eq_inv_mul]
  rw [show d - 1 - k = d - k - 1 by omega]

/-- Explicit evaluation formula for the symmetric Belyi family $(d; d - k, 2k + 1, d - k)$:
at any $x \in \mathbb{Q}$ with $Q(x) \neq 0$,
$f(x) = x^{d - k} \frac{\sum_{i = 0}^{k} (-1)^i a_i x^{k - i}}{\sum_{i = 0}^{k} (-1)^i a_i x^i}$.
-/
theorem evalP1_finite_symmetricFamilyType {d k : ℕ} (hd : 1 ≤ d) (hkd : 2 * k ≤ d - 1)
    {x : ℚ} (hQ : (symmetricFamilyType d k).belyiQ.eval x ≠ 0) :
    _root_.Polynomial.evalP1 ℚ d (symmetricFamilyType d k).belyiP (symmetricFamilyType d k).belyiQ
        (P1.finite x) =
      P1.finite (x ^ (d - k) *
        ((∑ i ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ i * (symmetricFamilyCoeff d k i : ℚ) * x ^ (k - i)) /
          (∑ i ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ i * (symmetricFamilyCoeff d k i : ℚ) * x ^ i))) := by
  set T := symmetricFamilyType d k
  have h := isGenusZeroSingleCycle_symmetricFamilyType hd hkd
  have hk₁ : T.k₁ = k := by rw [k₁_def]; dsimp [T, symmetricFamilyType]; omega
  have hk₃ : T.k₃ = k := by rw [k₃_def]; dsimp [T, symmetricFamilyType]; omega
  have hP_le : T.belyiP.natDegree ≤ d := (natDegree_belyiP h).le
  have hQ_le : T.belyiQ.natDegree ≤ d := (natDegree_belyiQ h).trans_le (Nat.sub_le _ _)
  rw [evalP1_finite hP_le hQ_le x, coe_aeval_eq_eval, P1.mkHom_of_ne_zero _ hQ, P1.finite_inj]
  have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnorm_ne : (T.belyiNormConst : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h))
  set scale : ℚ := (-1 : ℚ) ^ k / ((T.belyiNormConst : ℚ) * (k.factorial : ℚ))
  have hscale_ne : scale ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hnorm_ne hfac_ne)
  have hF1 : T.belyiF1.eval x =
      scale * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ i * (symmetricFamilyCoeff d k i : ℚ) * x ^ (k - i) := by
    rw [belyiF1_def, hk₁, hk₃, show T.d = d from rfl, padeJacobiF1, eval_mul, eval_C,
      eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [eval_mul, eval_C, eval_pow, eval_X, symmetricFamilyCoeff_eq_factorial_mul_choose hi_le,
      neg_one_pow_sub hi_le, show d - 1 - k - i = d - k - i - 1 by omega]
    dsimp [scale]; push_cast; field_simp [hfac_ne, hnorm_ne]
  have hQeval : T.belyiQ.eval x =
      scale * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ i * (symmetricFamilyCoeff d k i : ℚ) * x ^ i := by
    rw [belyiQ_def, hk₁, hk₃, show T.d = d from rfl, padeJacobiQ, eval_mul, eval_C,
      eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [eval_mul, eval_C, eval_pow, eval_X, symmetricFamilyCoeff_eq_factorial_mul_choose hi_le,
      neg_one_pow_sub hi_le, show d - 1 - k - i = d - k - i - 1 by omega]
    dsimp [scale]; push_cast; field_simp [hfac_ne, hnorm_ne]
  rw [belyiP_eq_X_pow_mul_belyiF1, eval_mul, eval_pow, eval_X,
    show T.e₁ = d - k from rfl, hF1, hQeval,
    mul_div_assoc, mul_div_mul_left _ _ hscale_ne]

end BelyiType

end ExplicitBelyiFamilies

end PaperLib
