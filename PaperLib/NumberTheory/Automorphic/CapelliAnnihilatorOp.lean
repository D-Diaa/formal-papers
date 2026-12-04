module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Archimedean Central Capelli-Casimir Annihilator Operator for Unitary Dual Pairs

For an archimedean reductive unitary dual pair `(U(p, q), U(r, r))` with Hermitian dimension
`m = p + q` and split Witt rank `r ≥ 2` in the complementary Siegel-Weil range `r < m ≤ 2 * r`,
singular boundary strata of rank `0 ≤ j < 2 * r - m` produce super-critical degenerate
principal-series exponents exceeding Weil's convergence threshold. Following S. S. Kudla and
S. Rallis (1994, Proposition 5.1.2 and Theorem 5.5.1) and A. Ichino (2004, Section 2.2 and
Proposition 3.1), we construct the central enveloping operator `z` via Harish-Chandra's isomorphism
as `capelliOperator T D = Polynomial.aeval T (capelliPoly D)` for a genuine Casimir endomorphism
`T : W →ₗ[ℂ] W`, prove strict separation `harishChandraSpec D ≠ boundaryCasimir D j`, establish
boundary eigenspace and Jordan filtration annihilation alongside strict nonvanishing
`capelliEigenvalue D ≠ 0`, prove equivariant intertwiner invariance under auxiliary polynomial
factors `Q` with `Q(μ(s₀)) ≠ 0`, and construct concrete differential, Jordan, and multi-mode jet
realizations (`CapelliSpectralJet`) at distinct ranks together with sharpness obstructions.

## Main declarations

- `UnitaryDualPair`, `negSignature`, `boundaryCount`, `IsComplementaryDualPair`,
  `criticalExponent`, `dualCriticalExponent`, `boundaryExponent`, `leviExponent`
- `harishChandraCasimir`, `harishChandraSpec`, `boundaryCasimir`,
  `harishChandraSpec_ne_boundaryCasimir`
- `boundaryFinset`, `capelliPoly`, `iteratedCapelliPoly`, `augmentedCapelliPoly`,
  `capelliEigenvalue`, `capelliEigenvalue_ne_zero`, `capelliOperator`,
  `iteratedCapelliOperator`, `augmentedCapelliOperator`, `normalizedCapelliOp`,
  `normalizedAugmentedOp`
- `IsCasimirIntertwiner`, `regularizedQuotient_poly_invariant`, `regularizedQuotient_augmented_eq`
- `polyEulerCasimir`, `polyDualCasimir`, `diagonalCasimirEnd`, `jordanBoundaryEnd`,
  `CapelliSpectralJet`, `IsRegularizableJet`, `unitaryDualRankTwo`, `unitaryDualRankThree`,
  `quadraticDualRankFour`, `subcriticalDualRankSix`, `spectralJetRankTwo`, `spectralJetRankThree`

## References

- S. S. Kudla and S. Rallis, *A regularized Siegel-Weil formula: the first term identity*,
  Ann. of Math. (2) **140** (1994), no. 1, 1-80, Proposition 5.1.2 and Theorem 5.5.1.
- A. Ichino, *A regularized Siegel-Weil formula for unitary groups*, Math. Z. **247** (2004),
  no. 2, 241-277, Section 2.2 and Proposition 3.1.
-/

@[expose] public section

namespace NumberTheory.Automorphic.CapelliAnnihilatorOp

open scoped BigOperators Polynomial

/-! ### 1. Unitary Dual-Pair Signatures and Critical Boundary Exponents -/

section DualPairSignature

/-- Numerical signature invariants `(r, m, p)` and archimedean splitting-character half-weight `κ`
of a reductive unitary dual pair `(U(p, q), U(r, r))` with `m = p + q`. -/
structure UnitaryDualPair where
  /-- Split skew-Hermitian Witt rank `r` of `U(r, r)`. -/
  splitRank : ℕ
  /-- Total complex dimension `m = p + q` of the Hermitian space `V`. -/
  ambientDim : ℕ
  /-- Positive definite Hermitian index `p` of `V`. -/
  posSignature : ℕ
  /-- Archimedean splitting-character half-weight `κ = (p - q) / 2` in `ℂ`. -/
  characterShift : ℂ
/-- Componentwise extensionality theorem for unitary dual-pair signatures `UnitaryDualPair`. -/
@[scoped ext]
theorem UnitaryDualPair.ext {D₁ D₂ : UnitaryDualPair}
    (hr : D₁.splitRank = D₂.splitRank) (hm : D₁.ambientDim = D₂.ambientDim)
    (hp : D₁.posSignature = D₂.posSignature) (hκ : D₁.characterShift = D₂.characterShift) :
    D₁ = D₂ := by
  rcases D₁ with ⟨r₁, m₁, p₁, κ₁⟩
  rcases D₂ with ⟨r₂, m₂, p₂, κ₂⟩
  dsimp at hr hm hp hκ
  subst hr hm hp hκ
  rfl
/-- Negative definite Hermitian signature index `q = m - p` of a unitary dual pair. -/
def negSignature (D : UnitaryDualPair) : ℕ := D.ambientDim - D.posSignature
/-- When `p ≤ m`, the positive and negative Hermitian indices sum to the ambient dimension `m`. -/
theorem posSignature_add_negSignature {D : UnitaryDualPair} (hp : D.posSignature ≤ D.ambientDim) :
    D.posSignature + negSignature D = D.ambientDim := Nat.add_sub_of_le hp
/-- Number `2 * r - m` of super-critical singular boundary strata in the complementary range. -/
def boundaryCount (D : UnitaryDualPair) : ℕ := 2 * D.splitRank - D.ambientDim
/-- Definitional equation for `boundaryCount D`. -/
theorem boundaryCount_eq (D : UnitaryDualPair) :
    boundaryCount D = 2 * D.splitRank - D.ambientDim := rfl
/-- Exact recovery `m + boundaryCount D = 2 * r` across the complementary range `m ≤ 2 * r`. -/
theorem ambientDim_add_boundaryCount {D : UnitaryDualPair}
    (hm : D.ambientDim ≤ 2 * D.splitRank) :
    D.ambientDim + boundaryCount D = 2 * D.splitRank := Nat.add_sub_of_le hm
/-- Hermitian signature-character calibration `p ≤ m` and `2 * κ = 2 * p - m` on `D`. -/
def HasCalibratedSignature (D : UnitaryDualPair) : Prop :=
  D.posSignature ≤ D.ambientDim ∧
    2 * D.characterShift = 2 * (D.posSignature : ℂ) - (D.ambientDim : ℂ)
/-- A unitary dual pair `D` lies in the Kudla-Rallis-Ichino complementary range when `2 ≤ r`,
`r < m ≤ 2 * r`, and `HasCalibratedSignature D`. -/
def IsComplementaryDualPair (D : UnitaryDualPair) : Prop :=
  2 ≤ D.splitRank ∧
    D.splitRank < D.ambientDim ∧
    D.ambientDim ≤ 2 * D.splitRank ∧
    HasCalibratedSignature D
/-- Explicit four-condition unfolding characterization of `IsComplementaryDualPair D`. -/
theorem isComplementaryDualPair_iff (D : UnitaryDualPair) :
    IsComplementaryDualPair D ↔
      2 ≤ D.splitRank ∧ D.splitRank < D.ambientDim ∧ D.ambientDim ≤ 2 * D.splitRank ∧
        HasCalibratedSignature D := Iff.rfl
/-- In any complementary unitary dual pair, `2 * κ = (p : ℂ) - (q : ℂ)` holds with `q = m - p`. -/
theorem IsComplementaryDualPair.two_mul_shift_eq_sub {D : UnitaryDualPair}
    (hD : IsComplementaryDualPair D) :
    2 * D.characterShift = (D.posSignature : ℂ) - (negSignature D : ℂ) := by
  rcases hD with ⟨_, _, _, hp, hκ⟩
  have hcast : (negSignature D : ℂ) = (D.ambientDim : ℂ) - (D.posSignature : ℂ) := by
    rw [negSignature, Nat.cast_sub hp]
  rw [hcast, hκ]
  ring
/-- Every complementary unitary dual pair has strictly positive Witt rank `0 < r`. -/
theorem IsComplementaryDualPair.splitRank_pos {D : UnitaryDualPair}
    (hD : IsComplementaryDualPair D) : 0 < D.splitRank :=
  Nat.lt_of_lt_of_le (by norm_num) hD.1
/-- In the strict interior `m < 2 * r` of the complementary range, `0 < boundaryCount D`. -/
theorem boundaryCount_pos_of_lt {D : UnitaryDualPair}
    (hm : D.ambientDim < 2 * D.splitRank) : 0 < boundaryCount D :=
  Nat.sub_pos_of_lt hm
/-- Critical Siegel-Weil spectral parameter `s₀(m, r) = ((m : ℂ) - (r : ℂ)) / 2`. -/
noncomputable def criticalExponent (m r : ℕ) : ℂ := ((m : ℂ) - (r : ℂ)) / 2
/-- Definitional equation for `criticalExponent m r`. -/
theorem criticalExponent_eq (m r : ℕ) :
    criticalExponent m r = ((m : ℂ) - (r : ℂ)) / 2 := rfl
/-- Critical Siegel-Weil exponent `s₀(D)` attached to a `UnitaryDualPair`. -/
noncomputable def dualCriticalExponent (D : UnitaryDualPair) : ℂ :=
  criticalExponent D.ambientDim D.splitRank
/-- Definitional equation for `dualCriticalExponent D`. -/
theorem dualCriticalExponent_eq (D : UnitaryDualPair) :
    dualCriticalExponent D = criticalExponent D.ambientDim D.splitRank := rfl
/-- Boundary degenerate principal-series spectral parameter `((r : ℂ) - (j : ℂ)) / 2`
associated with singular Hermitian frames of rank `j`. -/
noncomputable def boundaryExponent (r j : ℕ) : ℂ := ((r : ℂ) - (j : ℂ)) / 2
/-- Unnormalized Siegel-Levi character exponent `s + (r : ℂ) / 2` on `GL_r(ℂ) ⊂ U(r, r)`. -/
noncomputable def leviExponent (r : ℕ) (s : ℂ) : ℂ := s + (r : ℂ) / 2
/-- At `s₀(m, r)`, the unnormalized Siegel-Levi exponent equals Weil's weight `(m : ℂ) / 2`. -/
@[scoped simp]
theorem leviExponent_criticalExponent (m r : ℕ) :
    leviExponent r (criticalExponent m r) = (m : ℂ) / 2 := by
  rw [leviExponent, criticalExponent]
  ring
/-- At `boundaryExponent r j`, the Siegel-Levi exponent equals `(r : ℂ) - (j : ℂ) / 2`. -/
@[scoped simp]
theorem leviExponent_boundaryExponent (r j : ℕ) :
    leviExponent r (boundaryExponent r j) = (r : ℂ) - (j : ℂ) / 2 := by
  rw [leviExponent, boundaryExponent]
  ring
/-- Real part of `criticalExponent m r` equals `((m : ℝ) - (r : ℝ)) / 2`. -/
theorem re_criticalExponent (m r : ℕ) :
    (criticalExponent m r).re = ((m : ℝ) - (r : ℝ)) / 2 := by
  rw [criticalExponent]
  simp [sub_div]
/-- Real part of `boundaryExponent r j` equals `((r : ℝ) - (j : ℝ)) / 2`. -/
theorem re_boundaryExponent (r j : ℕ) :
    (boundaryExponent r j).re = ((r : ℝ) - (j : ℝ)) / 2 := by
  rw [boundaryExponent]
  simp [sub_div]
/-- Whenever `r < m`, the critical Siegel-Weil exponent has strictly positive real part. -/
theorem re_criticalExponent_pos {m r : ℕ} (hrm : r < m) :
    0 < (criticalExponent m r).re := by
  rw [re_criticalExponent]
  have hcast : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hrm
  linarith
/-- Whenever `r < m`, the critical Siegel-Weil exponent `s₀(m, r)` is nonzero. -/
theorem criticalExponent_ne_zero {m r : ℕ} (hrm : r < m) : criticalExponent m r ≠ 0 := by
  intro hzero
  have hre : (criticalExponent m r).re = 0 := by rw [hzero, Complex.zero_re]
  linarith [re_criticalExponent_pos hrm]
/-- For `m ≤ 2 * r` and every boundary stratum `j < 2 * r - m`, the boundary spectral parameter
has real part strictly exceeding `(criticalExponent m r).re`. -/
theorem re_criticalExponent_lt_re_boundaryExponent {m r j : ℕ}
    (hm : m ≤ 2 * r) (hj : j < 2 * r - m) :
    (criticalExponent m r).re < (boundaryExponent r j).re := by
  rw [re_criticalExponent, re_boundaryExponent]
  have hnat : m + j < 2 * r := by omega
  have hreal : (m : ℝ) + (j : ℝ) < 2 * (r : ℝ) := by exact_mod_cast hnat
  linarith
/-- Strict separation `s₀(m, r) ≠ boundaryExponent r j` across all super-critical boundary strata
`0 ≤ j < 2 * r - m` when `m ≤ 2 * r`. -/
theorem criticalExponent_ne_boundaryExponent {m r j : ℕ}
    (hm : m ≤ 2 * r) (hj : j < 2 * r - m) :
    criticalExponent m r ≠ boundaryExponent r j := by
  intro heq
  have hre := congrArg Complex.re heq
  linarith [re_criticalExponent_lt_re_boundaryExponent hm hj]
/-- Anti-Weyl-collision inequality: in the complementary range `r < m ≤ 2 * r`, every boundary
stratum `0 ≤ j < 2 * r - m` satisfies `s₀(m, r) + boundaryExponent r j ≠ 0`. -/
theorem criticalExponent_add_boundaryExponent_ne_zero {m r j : ℕ}
    (hrm : r < m) (hm : m ≤ 2 * r) (hj : j < 2 * r - m) :
    criticalExponent m r + boundaryExponent r j ≠ 0 := by
  intro hsum
  have hre : (criticalExponent m r + boundaryExponent r j).re = 0 := by
    rw [hsum, Complex.zero_re]
  rw [Complex.add_re, re_criticalExponent, re_boundaryExponent] at hre
  have hj_lt_m : j < m := by omega
  have hreal : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj_lt_m
  linarith

end DualPairSignature

/-! ### 2. Harish-Chandra Infinitesimal Casimir Character on `U(r, r)` -/

section HarishChandraCasimir

/-- Harish-Chandra infinitesimal eigenvalue `2 * r * (s ^ 2 - r ^ 2 / 4 + κ ^ 2)` of the quadratic
Casimir element of `𝔲(r, r)_ℂ ≅ 𝔤𝔩_{2r}(ℂ)` on the degenerate principal series `I_r(s, χ_V)`. -/
noncomputable def harishChandraCasimir (D : UnitaryDualPair) (s : ℂ) : ℂ :=
  2 * (D.splitRank : ℂ) * (s ^ 2 - (D.splitRank : ℂ) ^ 2 / 4 + D.characterShift ^ 2)
/-- Weyl functional symmetry `s ↦ -s` of the Harish-Chandra Casimir eigenvalue on `I_r(s, χ_V)`. -/
@[scoped simp]
theorem harishChandraCasimir_neg (D : UnitaryDualPair) (s : ℂ) :
    harishChandraCasimir D (-s) = harishChandraCasimir D s := by
  rw [harishChandraCasimir, harishChandraCasimir, neg_sq]
/-- Exact factorization of the difference of two Harish-Chandra Casimir eigenvalues. -/
theorem harishChandraCasimir_sub (D : UnitaryDualPair) (s₁ s₂ : ℂ) :
    harishChandraCasimir D s₁ - harishChandraCasimir D s₂ =
      2 * (D.splitRank : ℂ) * (s₁ - s₂) * (s₁ + s₂) := by
  rw [harishChandraCasimir, harishChandraCasimir]
  ring
/-- For `0 < r`, two spectral parameters share the same Harish-Chandra Casimir eigenvalue if and
only if they lie in the same `{±1}` Weyl orbit (`s₁ = s₂ ∨ s₁ = -s₂`). -/
theorem harishChandraCasimir_eq_iff {D : UnitaryDualPair}
    (hr : 0 < D.splitRank) (s₁ s₂ : ℂ) :
    harishChandraCasimir D s₁ = harishChandraCasimir D s₂ ↔ s₁ = s₂ ∨ s₁ = -s₂ := by
  constructor
  · intro heq
    have hsub : harishChandraCasimir D s₁ - harishChandraCasimir D s₂ = 0 := sub_eq_zero.mpr heq
    rw [harishChandraCasimir_sub] at hsub
    have hr_ne : (2 : ℂ) * (D.splitRank : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hr.ne')
    rcases mul_eq_zero.mp hsub with hleft | hplus
    · rcases mul_eq_zero.mp hleft with hconst | hminus
      · exact False.elim (hr_ne hconst)
      · exact Or.inl (sub_eq_zero.mp hminus)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hplus)
  · rintro (rfl | rfl)
    · rfl
    · exact harishChandraCasimir_neg D s₂
/-- Critical Siegel-Weil Casimir scalar `harishChandraCasimir D (dualCriticalExponent D)`. -/
noncomputable def harishChandraSpec (D : UnitaryDualPair) : ℂ :=
  harishChandraCasimir D (dualCriticalExponent D)
/-- Howe-Capelli polynomial expansion of the critical Siegel-Weil Casimir scalar in `(r, m, κ)`:
`harishChandraSpec D = (r / 2) * (m ^ 2 - 2 * m * r + 4 * κ ^ 2)`. -/
theorem harishChandraSpec_eq_capelliShift (D : UnitaryDualPair) :
    harishChandraSpec D =
      ((D.splitRank : ℂ) / 2) *
        ((D.ambientDim : ℂ) ^ 2 - 2 * (D.ambientDim : ℂ) * (D.splitRank : ℂ) +
          4 * D.characterShift ^ 2) := by
  rw [harishChandraSpec, dualCriticalExponent, criticalExponent, harishChandraCasimir]
  ring
/-- Boundary Harish-Chandra Casimir scalar on the `j`-th singular boundary stratum. -/
noncomputable def boundaryCasimir (D : UnitaryDualPair) (j : ℕ) : ℂ :=
  harishChandraCasimir D (boundaryExponent D.splitRank j)
/-- Explicit algebraic formula for `boundaryCasimir D j`:
`((r : ℂ) / 2) * ((j : ℂ) ^ 2 - 2 * r * j + 4 * κ ^ 2)`. -/
theorem boundaryCasimir_eq_formula (D : UnitaryDualPair) (j : ℕ) :
    boundaryCasimir D j =
      ((D.splitRank : ℂ) / 2) *
        ((j : ℂ) ^ 2 - 2 * (D.splitRank : ℂ) * (j : ℂ) + 4 * D.characterShift ^ 2) := by
  rw [boundaryCasimir, boundaryExponent, harishChandraCasimir]
  ring
/-- Distinct boundary strata `j₁, j₂ ≤ r` carry distinct Casimir scalars whenever `0 < r`. -/
theorem boundaryCasimir_injective_on_le {D : UnitaryDualPair}
    (hr : 0 < D.splitRank) {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ D.splitRank) (hj₂ : j₂ ≤ D.splitRank)
    (heq : boundaryCasimir D j₁ = boundaryCasimir D j₂) : j₁ = j₂ := by
  rw [boundaryCasimir, boundaryCasimir, harishChandraCasimir_eq_iff hr] at heq
  rcases heq with hsame | hopp
  · have hre := congrArg Complex.re hsame
    rw [re_boundaryExponent, re_boundaryExponent] at hre
    exact Nat.cast_injective (by linarith : (j₁ : ℝ) = (j₂ : ℝ))
  · have hre := congrArg Complex.re hopp
    rw [Complex.neg_re, re_boundaryExponent, re_boundaryExponent] at hre
    have hr₁ : (j₁ : ℝ) ≤ (D.splitRank : ℝ) := Nat.cast_le.mpr hj₁
    have hr₂ : (j₂ : ℝ) ≤ (D.splitRank : ℝ) := Nat.cast_le.mpr hj₂
    have hj₁_eq : j₁ = D.splitRank := Nat.cast_injective (by linarith : (j₁ : ℝ) = D.splitRank)
    have hj₂_eq : j₂ = D.splitRank := Nat.cast_injective (by linarith : (j₂ : ℝ) = D.splitRank)
    exact hj₁_eq.trans hj₂_eq.symm
/-- **Fundamental Harish-Chandra Casimir Separation Theorem**: In the complementary range
`0 < r`, `r < m ≤ 2 * r`, the critical Siegel-Weil Casimir eigenvalue `harishChandraSpec D` is
strictly distinct from `boundaryCasimir D j` for every boundary index `j < boundaryCount D`. -/
theorem harishChandraSpec_ne_boundaryCasimir {D : UnitaryDualPair}
    (hr : 0 < D.splitRank) (hrm : D.splitRank < D.ambientDim)
    (hm : D.ambientDim ≤ 2 * D.splitRank) {j : ℕ} (hj : j < boundaryCount D) :
    harishChandraSpec D ≠ boundaryCasimir D j := by
  rw [boundaryCount] at hj
  intro heq
  rw [harishChandraSpec, boundaryCasimir, harishChandraCasimir_eq_iff hr,
    dualCriticalExponent] at heq
  rcases heq with hsame | hopp
  · exact criticalExponent_ne_boundaryExponent hm hj hsame
  · exact criticalExponent_add_boundaryExponent_ne_zero hrm hm hj (add_eq_zero_iff_eq_neg.mpr hopp)

end HarishChandraCasimir

/-! ### 3. Boundary-Annihilating Capelli Polynomial and Genuine Central Operators -/

section CapelliPolynomial

/-- Finite index set `{0, 1, ..., 2 * r - m - 1}` of super-critical singular boundary strata. -/
def boundaryFinset (D : UnitaryDualPair) : Finset ℕ := Finset.range (boundaryCount D)
/-- Membership in `boundaryFinset D` is equivalent to `j < boundaryCount D`. -/
@[scoped simp]
theorem mem_boundaryFinset_iff {D : UnitaryDualPair} {j : ℕ} :
    j ∈ boundaryFinset D ↔ j < boundaryCount D := Finset.mem_range
/-- Cardinality of `boundaryFinset D` equals `boundaryCount D`. -/
@[scoped simp]
theorem card_boundaryFinset (D : UnitaryDualPair) :
    (boundaryFinset D).card = boundaryCount D := Finset.card_range (boundaryCount D)
/-- **Kudla-Rallis-Ichino Boundary-Annihilating Polynomial**
`P_D(X) = ∏_{j ∈ boundaryFinset D} (X - C (boundaryCasimir D j))` in `Polynomial ℂ`. -/
noncomputable def capelliPoly (D : UnitaryDualPair) : Polynomial ℂ :=
  ∏ j ∈ boundaryFinset D, (Polynomial.X - Polynomial.C (boundaryCasimir D j))
/-- Iterated multiplicity-`e` boundary-annihilating polynomial `(capelliPoly D) ^ e` killing
logarithmic generalized boundary eigenspaces of Jordan nilpotency index at most `e`. -/
noncomputable def iteratedCapelliPoly (D : UnitaryDualPair) (e : ℕ) : Polynomial ℂ :=
  (capelliPoly D) ^ e
/-- Augmented regularizing Capelli polynomial `(X - C ξ) * capelliPoly D` incorporating an
auxiliary linear factor at spectral shift `ξ ∈ ℂ` (Ichino 2004, Section 2.2). -/
noncomputable def augmentedCapelliPoly (D : UnitaryDualPair) (ξ : ℂ) : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C ξ) * capelliPoly D
/-- `capelliPoly D` is monic for every `UnitaryDualPair`. -/
theorem monic_capelliPoly (D : UnitaryDualPair) : (capelliPoly D).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (boundaryCasimir D j)
/-- `capelliPoly D` is nonzero in `Polynomial ℂ`. -/
theorem capelliPoly_ne_zero (D : UnitaryDualPair) : capelliPoly D ≠ 0 :=
  (monic_capelliPoly D).ne_zero
/-- `iteratedCapelliPoly D e` is monic for every multiplicity `e : ℕ`. -/
theorem monic_iteratedCapelliPoly (D : UnitaryDualPair) (e : ℕ) :
    (iteratedCapelliPoly D e).Monic := (monic_capelliPoly D).pow e
/-- `augmentedCapelliPoly D ξ` is monic for every auxiliary parameter `ξ : ℂ`. -/
theorem monic_augmentedCapelliPoly (D : UnitaryDualPair) (ξ : ℂ) :
    (augmentedCapelliPoly D ξ).Monic := (Polynomial.monic_X_sub_C ξ).mul (monic_capelliPoly D)
/-- The polynomial degree of `capelliPoly D` in `WithBot ℕ` equals `boundaryCount D`. -/
theorem degree_capelliPoly (D : UnitaryDualPair) :
    (capelliPoly D).degree = (boundaryCount D : WithBot ℕ) := by
  rw [capelliPoly, Polynomial.degree_prod_of_monic (h := fun j _ =>
    Polynomial.monic_X_sub_C (boundaryCasimir D j))]
  have hdeg : ∀ j : ℕ, (Polynomial.X - Polynomial.C (boundaryCasimir D j)).degree = 1 :=
    fun j => Polynomial.degree_X_sub_C (boundaryCasimir D j)
  simp [hdeg, boundaryFinset]
/-- Pointwise evaluation formula for `capelliPoly D` at any complex scalar `z : ℂ`. -/
theorem eval_capelliPoly (D : UnitaryDualPair) (z : ℂ) :
    Polynomial.eval z (capelliPoly D) =
      ∏ j ∈ boundaryFinset D, (z - boundaryCasimir D j) := by
  rw [capelliPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp
/-- Every boundary Casimir scalar `boundaryCasimir D j` (`j ∈ boundaryFinset D`) is a root of
`capelliPoly D`. -/
theorem eval_capelliPoly_boundaryCasimir {D : UnitaryDualPair} {j : ℕ}
    (hj : j ∈ boundaryFinset D) : Polynomial.eval (boundaryCasimir D j) (capelliPoly D) = 0 := by
  rw [eval_capelliPoly]
  exact Finset.prod_eq_zero hj (sub_self (boundaryCasimir D j))
/-- Linear factor `(X - C (boundaryCasimir D j))` divides `capelliPoly D` whenever
`j ∈ boundaryFinset D`. -/
theorem X_sub_C_dvd_capelliPoly {D : UnitaryDualPair} {j : ℕ} (hj : j ∈ boundaryFinset D) :
    (Polynomial.X - Polynomial.C (boundaryCasimir D j)) ∣ capelliPoly D :=
  Polynomial.dvd_iff_isRoot.mpr (eval_capelliPoly_boundaryCasimir hj)
/-- Power `(X - C (boundaryCasimir D j)) ^ e` divides `iteratedCapelliPoly D e` whenever
`j ∈ boundaryFinset D`. -/
theorem X_sub_C_pow_dvd_iteratedCapelliPoly {D : UnitaryDualPair} {j : ℕ}
    (hj : j ∈ boundaryFinset D) (e : ℕ) :
    (Polynomial.X - Polynomial.C (boundaryCasimir D j)) ^ e ∣ iteratedCapelliPoly D e :=
  pow_dvd_pow_of_dvd (X_sub_C_dvd_capelliPoly hj) e
/-- Critical eigenvalue `P_D(μ(s₀))` of the central Capelli operator on `I_r(s₀, χ_V)`. -/
noncomputable def capelliEigenvalue (D : UnitaryDualPair) : ℂ :=
  Polynomial.eval (harishChandraSpec D) (capelliPoly D)
/-- Explicit finite-product formula for the critical eigenvalue `capelliEigenvalue D`. -/
theorem capelliEigenvalue_eq_prod (D : UnitaryDualPair) :
    capelliEigenvalue D =
      ∏ j ∈ boundaryFinset D, (harishChandraSpec D - boundaryCasimir D j) :=
  eval_capelliPoly D (harishChandraSpec D)
/-- **Nonvanishing Siegel-Weil Eigenvalue Theorem (Kudla-Rallis Thm. 5.5.1, Ichino Sec. 2.2)**:
For every unitary dual pair in the complementary range `2 ≤ r` and `r < m ≤ 2 * r`, the central
Capelli eigenvalue `capelliEigenvalue D` on `I_r(s₀, χ_V)` is strictly nonzero. -/
theorem capelliEigenvalue_ne_zero {D : UnitaryDualPair}
    (hr : 2 ≤ D.splitRank) (hrm : D.splitRank < D.ambientDim)
    (hm : D.ambientDim ≤ 2 * D.splitRank) : capelliEigenvalue D ≠ 0 := by
  rw [capelliEigenvalue_eq_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
  exact harishChandraSpec_ne_boundaryCasimir
    (Nat.lt_of_lt_of_le (by norm_num) hr) hrm hm (mem_boundaryFinset_iff.mp hj)
/-- Corollary for `IsComplementaryDualPair D`: `capelliEigenvalue D ≠ 0`. -/
theorem IsComplementaryDualPair.eigenvalue_ne_zero {D : UnitaryDualPair}
    (hD : IsComplementaryDualPair D) : capelliEigenvalue D ≠ 0 :=
  capelliEigenvalue_ne_zero hD.1 hD.2.1 hD.2.2.1
/-- Evaluation of `augmentedCapelliPoly D ξ` at `harishChandraSpec D`. -/
theorem eval_augmentedCapelliPoly_spec (D : UnitaryDualPair) (ξ : ℂ) :
    Polynomial.eval (harishChandraSpec D) (augmentedCapelliPoly D ξ) =
      (harishChandraSpec D - ξ) * capelliEigenvalue D := by
  rw [augmentedCapelliPoly, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, capelliEigenvalue]
/-- Whenever `IsComplementaryDualPair D` and `ξ ≠ harishChandraSpec D`, the augmented Capelli
polynomial has nonzero eigenvalue at `harishChandraSpec D`. -/
theorem eval_augmentedCapelliPoly_ne_zero {D : UnitaryDualPair} {ξ : ℂ}
    (hD : IsComplementaryDualPair D) (hξ : ξ ≠ harishChandraSpec D) :
    Polynomial.eval (harishChandraSpec D) (augmentedCapelliPoly D ξ) ≠ 0 := by
  rw [eval_augmentedCapelliPoly_spec]
  exact mul_ne_zero (sub_ne_zero.mpr hξ.symm) hD.eigenvalue_ne_zero
/-- **Genuine Central Capelli-Casimir Linear Operator** `P_D(T) : W →ₗ[ℂ] W` induced via
Harish-Chandra polynomial evaluation `Polynomial.aeval T (capelliPoly D)` on a `ℂ`-module `W`
equipped with an infinitesimal Casimir endomorphism `T : W →ₗ[ℂ] W`. -/
noncomputable def capelliOperator {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) : W →ₗ[ℂ] W :=
  Polynomial.aeval T (capelliPoly D)
/-- Iterated multiplicity-`e` central Capelli operator `(P_D(T)) ^ e : W →ₗ[ℂ] W`. -/
noncomputable def iteratedCapelliOperator {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) (e : ℕ) : W →ₗ[ℂ] W :=
  Polynomial.aeval T (iteratedCapelliPoly D e)
/-- `iteratedCapelliOperator T D e` equals the `e`-th power `(capelliOperator T D) ^ e`. -/
theorem iteratedCapelliOperator_eq_pow {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) (e : ℕ) :
    iteratedCapelliOperator T D e = (capelliOperator T D) ^ e := by
  rw [iteratedCapelliOperator, iteratedCapelliPoly, map_pow, capelliOperator]
/-- Augmented central Capelli operator `((T - ξ • id) * P_D(T)) : W →ₗ[ℂ] W`. -/
noncomputable def augmentedCapelliOperator {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) (ξ : ℂ) : W →ₗ[ℂ] W :=
  Polynomial.aeval T (augmentedCapelliPoly D ξ)
/-- Factorization of `augmentedCapelliOperator T D ξ` into `(T - ξ • 1)` composed with
`capelliOperator T D`. -/
theorem augmentedCapelliOperator_eq_mul {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) (ξ : ℂ) :
    augmentedCapelliOperator T D ξ =
      (T - ξ • (1 : W →ₗ[ℂ] W)) * capelliOperator T D := by
  rw [augmentedCapelliOperator, augmentedCapelliPoly, map_mul, capelliOperator,
    map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
/-- Normalized Capelli projector `(capelliEigenvalue D)⁻¹ • capelliOperator T D` onto the
critical Siegel-Weil eigenspace modulo boundary strata. -/
noncomputable def normalizedCapelliOp {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) : W →ₗ[ℂ] W :=
  (capelliEigenvalue D)⁻¹ • capelliOperator T D
/-- Normalized augmented Capelli projector incorporating an auxiliary factor `(X - C ξ)`. -/
noncomputable def normalizedAugmentedOp {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) (ξ : ℂ) : W →ₗ[ℂ] W :=
  (Polynomial.eval (harishChandraSpec D) (augmentedCapelliPoly D ξ))⁻¹ •
    augmentedCapelliOperator T D ξ
/-- Centrality in the polynomial enveloping algebra: `capelliOperator T D` commutes with
`Polynomial.aeval T Q` for every polynomial `Q ∈ ℂ[X]`. -/
theorem capelliOperator_comm_aeval {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) (Q : Polynomial ℂ) :
    capelliOperator T D * Polynomial.aeval T Q =
      Polynomial.aeval T Q * capelliOperator T D := by
  rw [capelliOperator, ← map_mul, mul_comm, map_mul]
/-- In particular, `capelliOperator T D` commutes with the infinitesimal Casimir operator `T`. -/
theorem capelliOperator_comm_casimir {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) :
    (capelliOperator T D).comp T = T.comp (capelliOperator T D) := by
  have h := capelliOperator_comm_aeval T D Polynomial.X
  rw [Polynomial.aeval_X] at h
  exact h

end CapelliPolynomial

/-! ### 4. Boundary Annihilation, Filtrations, and Siegel-Weil Eigensection Action -/

section BoundaryAnnihilation

private theorem end_mul_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f g : W →ₗ[ℂ] W) (v : W) : (f * g) v = f (g v) := rfl

private theorem end_one_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (v : W) :
    (1 : W →ₗ[ℂ] W) v = v := rfl

/-- Polynomial evaluation on any Casimir eigenvector `T v = μ • v` acts by `P(μ) • v`. -/
theorem aeval_casimir_eigenvector {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) {μ : ℂ} {v : W} (hv : T v = μ • v) (P : Polynomial ℂ) :
    (Polynomial.aeval T P) v = Polynomial.eval μ P • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : ∀ k : ℕ, (T ^ k) v = (μ ^ k) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', end_mul_apply, ih, map_smul, hv, smul_smul, pow_succ', mul_comm]
    rw [end_mul_apply, LinearMap.smul_apply, end_one_apply, hpow n, smul_smul]
/-- **Siegel-Weil Eigensection Action**: On any standard Siegel-Weil section `v ∈ W` satisfying
`T v = harishChandraSpec D • v`, `capelliOperator T D` acts by `capelliEigenvalue D • v`. -/
theorem capelliOperator_apply_siegelWeil {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) {v : W} (hv : T v = harishChandraSpec D • v) :
    capelliOperator T D v = capelliEigenvalue D • v := by
  rw [capelliOperator, aeval_casimir_eigenvector T hv, capelliEigenvalue]
/-- **Normalized Siegel-Weil Identity**: In the complementary range `IsComplementaryDualPair D`,
`normalizedCapelliOp T D` acts as the identity on every Siegel-Weil eigensection `v`. -/
theorem normalizedCapelliOp_apply_siegelWeil {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) {D : UnitaryDualPair} (hD : IsComplementaryDualPair D) {v : W}
    (hv : T v = harishChandraSpec D • v) : normalizedCapelliOp T D v = v := by
  rw [normalizedCapelliOp, LinearMap.smul_apply, capelliOperator_apply_siegelWeil T D hv,
    smul_smul, inv_mul_cancel₀ hD.eigenvalue_ne_zero, one_smul]
/-- **Simple Boundary Annihilation (Kudla-Rallis Prop. 5.1.2, Ichino Prop. 3.1)**: Every boundary
eigenvector `T v = boundaryCasimir D j • v` with `j ∈ boundaryFinset D` is killed by
`capelliOperator T D`. -/
theorem capelliOperator_apply_boundary_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) {D : UnitaryDualPair} {j : ℕ} (hj : j ∈ boundaryFinset D) {v : W}
    (hv : T v = boundaryCasimir D j • v) : capelliOperator T D v = 0 := by
  rw [capelliOperator, aeval_casimir_eigenvector T hv,
    eval_capelliPoly_boundaryCasimir hj, zero_smul]
/-- **Generalized Boundary Eigenspace Annihilation**: If `v ∈ W` lies in the `e`-th generalized
eigenspace `((T - boundaryCasimir D j • id) ^ e) v = 0` for `j ∈ boundaryFinset D`, then
`iteratedCapelliOperator T D e v = 0`. -/
theorem iteratedCapelliOperator_generalized_eq_zero
    {W : Type*} [AddCommGroup W] [Module ℂ W] (T : W →ₗ[ℂ] W) {D : UnitaryDualPair} {j e : ℕ}
    (hj : j ∈ boundaryFinset D) {v : W}
    (hv : ((T - boundaryCasimir D j • (1 : W →ₗ[ℂ] W)) ^ e) v = 0) :
    iteratedCapelliOperator T D e v = 0 := by
  obtain ⟨Q, hQ⟩ := X_sub_C_pow_dvd_iteratedCapelliPoly hj e
  have hshift :
      Polynomial.aeval T ((Polynomial.X - Polynomial.C (boundaryCasimir D j)) ^ e) =
        (T - boundaryCasimir D j • (1 : W →ₗ[ℂ] W)) ^ e := by
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hcomm :
      iteratedCapelliOperator T D e =
        Polynomial.aeval T Q * ((T - boundaryCasimir D j • (1 : W →ₗ[ℂ] W)) ^ e) := by
    rw [iteratedCapelliOperator, hQ, mul_comm, map_mul, hshift]
  rw [hcomm, end_mul_apply, hv, map_zero]
/-- **Multi-Stratum Boundary Sum Annihilation**: If `b : ℕ → W` assigns to each super-critical
stratum `j ∈ boundaryFinset D` a boundary eigenvector `T (b j) = boundaryCasimir D j • b j`, then
`capelliOperator T D` annihilates the total boundary sum `∑ j ∈ boundaryFinset D, b j`. -/
theorem capelliOperator_sum_boundary_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) (b : ℕ → W)
    (hb : ∀ j ∈ boundaryFinset D, T (b j) = boundaryCasimir D j • b j) :
    capelliOperator T D (∑ j ∈ boundaryFinset D, b j) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun j hj => capelliOperator_apply_boundary_eq_zero T hj (hb j hj)
/-- **Regularized Projection of Mixed Rapid-Growth Decompositions**: Given a mixed decomposition
`w = v_SW + ∑ j ∈ boundaryFinset D, b j` where `T v_SW = harishChandraSpec D • v_SW` and each `b j`
is a `j`-th boundary eigenvector, `normalizedCapelliOp T D w = v_SW` recovers the pure Siegel-Weil
component when `IsComplementaryDualPair D`. -/
theorem normalizedCapelliOp_mixed_sum {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) {D : UnitaryDualPair} (hD : IsComplementaryDualPair D)
    {v_SW : W} (hv : T v_SW = harishChandraSpec D • v_SW)
    (b : ℕ → W) (hb : ∀ j ∈ boundaryFinset D, T (b j) = boundaryCasimir D j • b j) :
    normalizedCapelliOp T D (v_SW + ∑ j ∈ boundaryFinset D, b j) = v_SW := by
  rw [map_add, normalizedCapelliOp_apply_siegelWeil T hD hv, normalizedCapelliOp,
    LinearMap.smul_apply, capelliOperator_sum_boundary_eq_zero T D b hb, smul_zero, add_zero]
/-- **Multi-Step Filtered Boundary Annihilation**: Suppose `F : ℕ → W` is a finite boundary
filtration with `F 0 = 0` such that at each step `i < k`, `(T - boundaryCasimir D (idx i) • id)`
maps `F (i + 1)` to `F i` for some `idx i ∈ boundaryFinset D`. Then `(capelliOperator T D) ^ k`
annihilates `F k`. -/
theorem pow_capelliOperator_filtered_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) (D : UnitaryDualPair) {k : ℕ}
    (F : ℕ → W) (idx : ℕ → ℕ) (hF0 : F 0 = 0) (hidx : ∀ i < k, idx i ∈ boundaryFinset D)
    (hstep : ∀ i < k,
      (T - boundaryCasimir D (idx i) • (1 : W →ₗ[ℂ] W)) (F (i + 1)) = F i) :
    ((capelliOperator T D) ^ k) (F k) = 0 := by
  induction k with
  | zero => rw [pow_zero, hF0, end_one_apply]
  | succ k ih =>
    have hk_lt : k < k + 1 := Nat.lt_succ_self k
    have hu := hstep k hk_lt
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_capelliPoly (hidx k hk_lt)
    have hfac :
        capelliOperator T D =
          Polynomial.aeval T Q *
            (T - boundaryCasimir D (idx k) • (1 : W →ₗ[ℂ] W)) := by
      rw [capelliOperator, hQ, mul_comm, map_mul, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    have hcomm_pow :
        ((capelliOperator T D) ^ k) * Polynomial.aeval T Q =
          Polynomial.aeval T Q * ((capelliOperator T D) ^ k) := by
      rw [← iteratedCapelliOperator_eq_pow, iteratedCapelliOperator, ← map_mul, mul_comm, map_mul]
    calc
      ((capelliOperator T D) ^ (k + 1)) (F (k + 1))
          = (((capelliOperator T D) ^ k) * capelliOperator T D) (F (k + 1)) := by rw [pow_succ]
      _ = (((capelliOperator T D) ^ k) * Polynomial.aeval T Q)
            ((T - boundaryCasimir D (idx k) • (1 : W →ₗ[ℂ] W)) (F (k + 1))) := by
            rw [hfac, ← mul_assoc, end_mul_apply]
      _ = Polynomial.aeval T Q (((capelliOperator T D) ^ k) (F k)) := by
            rw [hcomm_pow, hu, end_mul_apply]
      _ = 0 := by
            rw [ih (fun i hi => hidx i (Nat.lt_succ_of_lt hi))
              (fun i hi => hstep i (Nat.lt_succ_of_lt hi)), map_zero]
/-- **Strict Non-Scalarity Criterion for Mixed-Spectrum Modules**: Whenever a module `W` admits a
nonzero Siegel-Weil eigenvector `v_SW ≠ 0` and a nonzero `j`-th boundary eigenvector `v_bdry ≠ 0`
(`j ∈ boundaryFinset D`) for a complementary dual pair `D`, `capelliOperator T D` is genuinely
non-scalar (`¬ ∃ c : ℂ, capelliOperator T D = c • 1`). -/
theorem capelliOperator_not_scalar_smul_id {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : W →ₗ[ℂ] W) {D : UnitaryDualPair} (hD : IsComplementaryDualPair D)
    {j : ℕ} (hj : j ∈ boundaryFinset D)
    {v_SW v_bdry : W} (hv_SW_ne : v_SW ≠ 0) (hv_bdry_ne : v_bdry ≠ 0)
    (hv_SW : T v_SW = harishChandraSpec D • v_SW)
    (hv_bdry : T v_bdry = boundaryCasimir D j • v_bdry) :
    ¬ ∃ c : ℂ, capelliOperator T D = c • (1 : W →ₗ[ℂ] W) := by
  rintro ⟨c, hc⟩
  have h1 : capelliOperator T D v_bdry = c • v_bdry := by
    rw [hc, LinearMap.smul_apply, end_one_apply]
  rw [capelliOperator_apply_boundary_eq_zero T hj hv_bdry] at h1
  have hc0 : c = 0 := (smul_eq_zero.mp h1.symm).resolve_right hv_bdry_ne
  have h2 : capelliOperator T D v_SW = c • v_SW := by
    rw [hc, LinearMap.smul_apply, end_one_apply]
  rw [capelliOperator_apply_siegelWeil T D hv_SW, hc0, zero_smul] at h2
  exact hD.eigenvalue_ne_zero ((smul_eq_zero.mp h2).resolve_right hv_SW_ne)

end BoundaryAnnihilation

/-! ### 5. Equivariant Casimir Intertwiners and Auxiliary-Factor Independence -/

section CasimirIntertwiner

/-- Equivariance predicate `ω ∘ₗ T₁ = T₂ ∘ₗ ω` modeling an archimedean `U(V)(ℝ) × U(r, r)`-theta
intertwiner `ω : W₁ →ₗ[ℂ] W₂` between Casimir modules `(W₁, T₁)` and `(W₂, T₂)`. -/
def IsCasimirIntertwiner {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (T₁ : W₁ →ₗ[ℂ] W₁) (T₂ : W₂ →ₗ[ℂ] W₂) (ω : W₁ →ₗ[ℂ] W₂) : Prop :=
  ω.comp T₁ = T₂.comp ω
/-- Pointwise intertwining characterization of `IsCasimirIntertwiner T₁ T₂ ω` on vectors. -/
theorem isCasimirIntertwiner_iff {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (T₁ : W₁ →ₗ[ℂ] W₁) (T₂ : W₂ →ₗ[ℂ] W₂) (ω : W₁ →ₗ[ℂ] W₂) :
    IsCasimirIntertwiner T₁ T₂ ω ↔ ∀ x : W₁, ω (T₁ x) = T₂ (ω x) := LinearMap.ext_iff
/-- Any `IsCasimirIntertwiner` intertwines polynomial operators `Polynomial.aeval T₁ P` and
`Polynomial.aeval T₂ P` for every `P ∈ ℂ[X]`. -/
theorem IsCasimirIntertwiner.aeval_comm {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {T₁ : W₁ →ₗ[ℂ] W₁} {T₂ : W₂ →ₗ[ℂ] W₂} {ω : W₁ →ₗ[ℂ] W₂}
    (hω : IsCasimirIntertwiner T₁ T₂ ω) (P : Polynomial ℂ) (x : W₁) :
    ω ((Polynomial.aeval T₁ P) x) = (Polynomial.aeval T₂ P) (ω x) := by
  have hpt := (isCasimirIntertwiner_iff T₁ T₂ ω).mp hω
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      end_mul_apply, LinearMap.smul_apply, end_one_apply, map_smul,
      end_mul_apply, LinearMap.smul_apply, end_one_apply]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', end_mul_apply, hpt, ih, pow_succ', end_mul_apply]
/-- Equivariance of `capelliOperator` under any `IsCasimirIntertwiner`: `ω (z · φ) = z · ω(φ)`. -/
theorem IsCasimirIntertwiner.capelliOperator_comm {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {T₁ : W₁ →ₗ[ℂ] W₁} {T₂ : W₂ →ₗ[ℂ] W₂} {ω : W₁ →ₗ[ℂ] W₂}
    (hω : IsCasimirIntertwiner T₁ T₂ ω) (D : UnitaryDualPair) (φ : W₁) :
    ω (capelliOperator T₁ D φ) = capelliOperator T₂ D (ω φ) :=
  hω.aeval_comm (capelliPoly D) φ
/-- Equivariance of `augmentedCapelliOperator` under any `IsCasimirIntertwiner`. -/
theorem IsCasimirIntertwiner.augmentedOperator_comm {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {T₁ : W₁ →ₗ[ℂ] W₁} {T₂ : W₂ →ₗ[ℂ] W₂} {ω : W₁ →ₗ[ℂ] W₂}
    (hω : IsCasimirIntertwiner T₁ T₂ ω) (D : UnitaryDualPair) (ξ : ℂ) (φ : W₁) :
    ω (augmentedCapelliOperator T₁ D ξ φ) = augmentedCapelliOperator T₂ D ξ (ω φ) :=
  hω.aeval_comm (augmentedCapelliPoly D ξ) φ
/-- **General Polynomial Auxiliary-Factor Invariance**: Multiplying `capelliPoly D` by any
auxiliary `Q ∈ ℂ[X]` with `Q(μ(s₀)) ≠ 0` preserves the normalized intertwined projection `f_SW`. -/
theorem regularizedQuotient_poly_invariant {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {T₁ : W₁ →ₗ[ℂ] W₁} {T₂ : W₂ →ₗ[ℂ] W₂} {ω : W₁ →ₗ[ℂ] W₂}
    (hω : IsCasimirIntertwiner T₁ T₂ ω) {D : UnitaryDualPair} (hD : IsComplementaryDualPair D)
    {Q : Polynomial ℂ} (hQ : Polynomial.eval (harishChandraSpec D) Q ≠ 0)
    {φ : W₁} {f_SW f_bdry : W₂} (hdecomp : ω φ = f_SW + f_bdry)
    (hSW : T₂ f_SW = harishChandraSpec D • f_SW) (hbdry : capelliOperator T₂ D f_bdry = 0) :
    (Polynomial.eval (harishChandraSpec D) (Q * capelliPoly D))⁻¹ •
        ω ((Polynomial.aeval T₁ (Q * capelliPoly D)) φ) =
      (capelliEigenvalue D)⁻¹ • ω (capelliOperator T₁ D φ) ∧
      (capelliEigenvalue D)⁻¹ • ω (capelliOperator T₁ D φ) = f_SW := by
  have hbase : (capelliEigenvalue D)⁻¹ • ω (capelliOperator T₁ D φ) = f_SW := by
    rw [hω.capelliOperator_comm, hdecomp, map_add, hbdry, add_zero,
      capelliOperator_apply_siegelWeil T₂ D hSW, smul_smul,
      inv_mul_cancel₀ hD.eigenvalue_ne_zero, one_smul]
  refine ⟨?_, hbase⟩
  rw [hω.aeval_comm (Q * capelliPoly D) φ, hdecomp, map_add, map_mul, capelliOperator] at *
  have hbdryQ : (Polynomial.aeval T₂ Q * Polynomial.aeval T₂ (capelliPoly D)) f_bdry = 0 := by
    rw [end_mul_apply, hbdry, map_zero]
  have hSWQ :
      (Polynomial.aeval T₂ Q * Polynomial.aeval T₂ (capelliPoly D)) f_SW =
        Polynomial.eval (harishChandraSpec D) (Q * capelliPoly D) • f_SW := by
    rw [← map_mul, aeval_casimir_eigenvector T₂ hSW]
  have hprod_ne : Polynomial.eval (harishChandraSpec D) (Q * capelliPoly D) ≠ 0 := by
    rw [Polynomial.eval_mul]
    exact mul_ne_zero hQ hD.eigenvalue_ne_zero
  rw [hbdryQ, add_zero, hSWQ, smul_smul, inv_mul_cancel₀ hprod_ne, one_smul, hbase]
/-- **Intertwined Regularization and Independence of Auxiliary Linear Factors (Ichino Sec. 2.2)**:
Specializing `regularizedQuotient_poly_invariant` to `Q = X - C ξ` (`ξ ≠ harishChandraSpec D`)
proves that `normalizedAugmentedOp` agrees with `normalizedCapelliOp` on `ω φ = f_SW + f_bdry`. -/
theorem regularizedQuotient_augmented_eq {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {T₁ : W₁ →ₗ[ℂ] W₁} {T₂ : W₂ →ₗ[ℂ] W₂} {ω : W₁ →ₗ[ℂ] W₂}
    (hω : IsCasimirIntertwiner T₁ T₂ ω) {D : UnitaryDualPair} (hD : IsComplementaryDualPair D)
    {ξ : ℂ} (hξ : ξ ≠ harishChandraSpec D) {φ : W₁} {f_SW f_bdry : W₂}
    (hdecomp : ω φ = f_SW + f_bdry) (hSW : T₂ f_SW = harishChandraSpec D • f_SW)
    (hbdry : capelliOperator T₂ D f_bdry = 0) :
    ω (normalizedAugmentedOp T₁ D ξ φ) = ω (normalizedCapelliOp T₁ D φ) ∧
      ω (normalizedCapelliOp T₁ D φ) = f_SW := by
  have hlin_ne : Polynomial.eval (harishChandraSpec D) (Polynomial.X - Polynomial.C ξ) ≠ 0 := by
    simp [sub_ne_zero, hξ.symm]
  simp only [normalizedAugmentedOp, normalizedCapelliOp, LinearMap.smul_apply, map_smul,
    augmentedCapelliOperator, augmentedCapelliPoly]
  exact regularizedQuotient_poly_invariant hω hD hlin_ne hdecomp hSW hbdry

end CasimirIntertwiner

/-! ### 6. Concrete Non-Scalar Realizations: Differential Euler, Jordan, and Spectral Jets -/

section ConcreteRealizations

/-- Genuine first-order differential Euler-Casimir operator `α • (X * d/dX) + β • id` acting on
`Polynomial ℂ` without scalar-identity proxies. -/
noncomputable def polyEulerCasimir (α β : ℂ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  α • (LinearMap.mulLeft ℂ Polynomial.X).comp Polynomial.derivative +
    β • (1 : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
/-- Monomial eigenfunction law `(polyEulerCasimir α β) (X ^ n) = (α * n + β) • X ^ n`. -/
theorem polyEulerCasimir_X_pow (α β : ℂ) (n : ℕ) :
    polyEulerCasimir α β (Polynomial.X ^ n) = (α * (n : ℂ) + β) • Polynomial.X ^ n := by
  cases n with
  | zero => simp [polyEulerCasimir]
  | succ k =>
    rw [polyEulerCasimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Polynomial.derivative_X_pow, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      end_one_apply]
    simp only [Nat.add_sub_cancel]
    have hmul :
        Polynomial.X * (Polynomial.C ((k : ℂ) + 1) * Polynomial.X ^ k) =
          ((k : ℂ) + 1) • Polynomial.X ^ (k + 1) := by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq, pow_succ']
      ring
    rw [Nat.cast_succ, hmul, smul_smul, ← add_smul]
/-- Canonical polynomial differential Casimir operator attached to `D : UnitaryDualPair`, sending
`1` to `harishChandraSpec D • 1` and `X` to `boundaryCasimir D 0 • X`. -/
noncomputable def polyDualCasimir (D : UnitaryDualPair) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  polyEulerCasimir (boundaryCasimir D 0 - harishChandraSpec D) (harishChandraSpec D)
/-- On `1 : Polynomial ℂ`, `polyDualCasimir D` acts by `harishChandraSpec D`. -/
@[scoped simp]
theorem polyDualCasimir_one (D : UnitaryDualPair) :
    polyDualCasimir D 1 = harishChandraSpec D • (1 : Polynomial ℂ) := by
  rw [polyDualCasimir]
  simpa using polyEulerCasimir_X_pow
    (boundaryCasimir D 0 - harishChandraSpec D) (harishChandraSpec D) 0
/-- On `Polynomial.X`, `polyDualCasimir D` acts by `boundaryCasimir D 0`. -/
@[scoped simp]
theorem polyDualCasimir_X (D : UnitaryDualPair) :
    polyDualCasimir D Polynomial.X = boundaryCasimir D 0 • Polynomial.X := by
  rw [polyDualCasimir]
  have h := polyEulerCasimir_X_pow
    (boundaryCasimir D 0 - harishChandraSpec D) (harishChandraSpec D) 1
  simp only [pow_one, Nat.cast_one, mul_one, sub_add_cancel] at h
  exact h
/-- In the strict interior `m < 2 * r` of the complementary range, `capelliOperator` for
`polyDualCasimir D` on `Polynomial ℂ` kills `X`, scales `1` by `capelliEigenvalue D ≠ 0`, and is
genuinely non-scalar. -/
theorem capelliOperator_polyDualCasimir_nonscalar {D : UnitaryDualPair}
    (hD : IsComplementaryDualPair D) (hm : D.ambientDim < 2 * D.splitRank) :
    capelliOperator (polyDualCasimir D) D Polynomial.X = 0 ∧
      capelliOperator (polyDualCasimir D) D 1 = capelliEigenvalue D • (1 : Polynomial ℂ) ∧
      ¬ ∃ c : ℂ,
        capelliOperator (polyDualCasimir D) D = c • (1 : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) := by
  have hj0 : 0 ∈ boundaryFinset D := mem_boundaryFinset_iff.mpr (boundaryCount_pos_of_lt hm)
  exact ⟨capelliOperator_apply_boundary_eq_zero (polyDualCasimir D) hj0 (polyDualCasimir_X D),
    capelliOperator_apply_siegelWeil (polyDualCasimir D) D (polyDualCasimir_one D),
    capelliOperator_not_scalar_smul_id (polyDualCasimir D) hD hj0
      one_ne_zero Polynomial.X_ne_zero (polyDualCasimir_one D) (polyDualCasimir_X D)⟩
/-- Genuine coordinatewise Casimir operator on `Fin d → ℂ` with spectral weight profile `w`. -/
def diagonalCasimirEnd {d : ℕ} (w : Fin d → ℂ) : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun v i := w i * v i
  map_add' u v := funext fun i => mul_add (w i) (u i) (v i)
  map_smul' c v := funext fun i => mul_left_comm (w i) c (v i)
/-- Explicit coordinate evaluation formula for the diagonal operator `diagonalCasimirEnd w`. -/
@[scoped simp]
theorem diagonalCasimirEnd_apply {d : ℕ} (w : Fin d → ℂ) (v : Fin d → ℂ) (i : Fin d) :
    diagonalCasimirEnd w v i = w i * v i := rfl
/-- Polynomial evaluation of `diagonalCasimirEnd w` acts coordinatewise by `eval (w i) P`. -/
theorem aeval_diagonalCasimirEnd_apply {d : ℕ} (w : Fin d → ℂ) (P : Polynomial ℂ)
    (v : Fin d → ℂ) (i : Fin d) :
    (Polynomial.aeval (diagonalCasimirEnd w) P) v i = Polynomial.eval (w i) P * v i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, Polynomial.eval_add, add_mul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      end_mul_apply, LinearMap.smul_apply, end_one_apply, Pi.smul_apply, smul_eq_mul]
    have hpow : ∀ k : ℕ, ((diagonalCasimirEnd w) ^ k) v i = (w i) ^ k * v i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', end_mul_apply, diagonalCasimirEnd_apply, ih, pow_succ', mul_assoc]
    rw [hpow n, mul_assoc]
/-- Non-diagonal rank-3 Casimir endomorphism with a size-2 Jordan block at boundary scalar `b₀`
modeling a logarithmic boundary constant-term derivative `(T - b₀ • id)² = 0` alongside `μ₀`. -/
def jordanBoundaryEnd (μ₀ b₀ : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.pi ![μ₀ • LinearMap.proj 0, b₀ • LinearMap.proj 1 + LinearMap.proj 2,
    b₀ • LinearMap.proj 2]
/-- Sharpness of Jordan nilpotency order on logarithmic boundary states: for complementary `D`
with `boundaryCount D = 1`, `capelliOperator` does NOT kill `![0, 0, 1]`, whereas
`iteratedCapelliOperator ... 2` kills `![0, 0, 1]` and scales `![1, 0, 0]` by
`(capelliEigenvalue D) ^ 2 ≠ 0`. -/
theorem jordanBoundaryEnd_iterated_sharpness {D : UnitaryDualPair}
    (hD : IsComplementaryDualPair D) (hc : boundaryCount D = 1) :
    capelliOperator (jordanBoundaryEnd (harishChandraSpec D) (boundaryCasimir D 0)) D
        (![0, 0, 1] : Fin 3 → ℂ) ≠ 0 ∧
      iteratedCapelliOperator (jordanBoundaryEnd (harishChandraSpec D) (boundaryCasimir D 0)) D 2
        (![0, 0, 1] : Fin 3 → ℂ) = 0 ∧
      iteratedCapelliOperator (jordanBoundaryEnd (harishChandraSpec D) (boundaryCasimir D 0)) D 2
        (![1, 0, 0] : Fin 3 → ℂ) = ((capelliEigenvalue D) ^ 2) • (![1, 0, 0] : Fin 3 → ℂ) ∧
      (capelliEigenvalue D) ^ 2 ≠ 0 := by
  have hpoly1 : capelliPoly D = Polynomial.X - Polynomial.C (boundaryCasimir D 0) := by
    rw [capelliPoly, boundaryFinset, hc, Finset.prod_range_one]
  have hop1 :
      capelliOperator (jordanBoundaryEnd (harishChandraSpec D) (boundaryCasimir D 0)) D =
        jordanBoundaryEnd (harishChandraSpec D) (boundaryCasimir D 0) -
          boundaryCasimir D 0 • (1 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) := by
    rw [capelliOperator, hpoly1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
  have hstep1 :
      capelliOperator (jordanBoundaryEnd (harishChandraSpec D) (boundaryCasimir D 0)) D
          (![0, 0, 1] : Fin 3 → ℂ) = (![0, 1, 0] : Fin 3 → ℂ) := by
    rw [hop1]
    ext i
    fin_cases i
    · simp [jordanBoundaryEnd]
    · simp [jordanBoundaryEnd]
    · simp [jordanBoundaryEnd]
  have hne1 : (![0, 1, 0] : Fin 3 → ℂ) ≠ 0 := fun hz => by
    have h1 := congrFun hz 1
    norm_num at h1
  have hkill2 :
      iteratedCapelliOperator (jordanBoundaryEnd (harishChandraSpec D) (boundaryCasimir D 0)) D 2
          (![0, 0, 1] : Fin 3 → ℂ) = 0 := by
    rw [iteratedCapelliOperator_eq_pow, sq, end_mul_apply, hstep1, hop1]
    ext i
    fin_cases i
    · simp [jordanBoundaryEnd]
    · simp [jordanBoundaryEnd]
    · simp [jordanBoundaryEnd]
  have hsw_eig :
      jordanBoundaryEnd (harishChandraSpec D) (boundaryCasimir D 0) (![1, 0, 0] : Fin 3 → ℂ) =
        harishChandraSpec D • (![1, 0, 0] : Fin 3 → ℂ) := by
    ext i
    fin_cases i
    · simp [jordanBoundaryEnd]
    · simp [jordanBoundaryEnd]
    · simp [jordanBoundaryEnd]
  have hsw2 :
      iteratedCapelliOperator (jordanBoundaryEnd (harishChandraSpec D) (boundaryCasimir D 0)) D 2
          (![1, 0, 0] : Fin 3 → ℂ) = ((capelliEigenvalue D) ^ 2) • (![1, 0, 0] : Fin 3 → ℂ) := by
    rw [iteratedCapelliOperator_eq_pow, sq, end_mul_apply,
      capelliOperator_apply_siegelWeil _ D hsw_eig, map_smul,
      capelliOperator_apply_siegelWeil _ D hsw_eig, smul_smul, ← sq]
  exact ⟨hstep1.symm ▸ hne1, hkill2, hsw2, pow_ne_zero 2 hD.eigenvalue_ne_zero⟩
/-- Pure-data three-mode archimedean Weil-Schwartz spectral jet over `ℂ` pairing a unitary dual
pair with its three-mode Casimir diagonal spectrum, an initial rapid-growth state vector, and an
auxiliary regularizing spectral shift `ξ`. -/
structure CapelliSpectralJet where
  /-- Underlying unitary dual-pair signature invariants attached to the spectral jet. -/
  dualPair : UnitaryDualPair
  /-- Three-mode Casimir diagonal eigenvalues `(μ_SW, λ_bdry, ξ_aux)` in `Fin 3 → ℂ`. -/
  casimirWeights : Fin 3 → ℂ
  /-- Initial unregularized Weil-Schwartz state vector `(v_SW, v_bdry, v_aux)` in `Fin 3 → ℂ`. -/
  initialVector : Fin 3 → ℂ
  /-- Auxiliary regularizing spectral parameter `ξ ∈ ℂ`. -/
  auxiliaryShift : ℂ
/-- Componentwise extensionality theorem for three-mode spectral jets `CapelliSpectralJet`. -/
@[scoped ext]
theorem CapelliSpectralJet.ext {J₁ J₂ : CapelliSpectralJet}
    (hd : J₁.dualPair = J₂.dualPair) (hw : J₁.casimirWeights = J₂.casimirWeights)
    (hv : J₁.initialVector = J₂.initialVector) (hξ : J₁.auxiliaryShift = J₂.auxiliaryShift) :
    J₁ = J₂ := by
  rcases J₁ with ⟨d₁, w₁, v₁, ξ₁⟩
  rcases J₂ with ⟨d₂, w₂, v₂, ξ₂⟩
  dsimp at hd hw hv hξ
  subst hd hw hv hξ
  rfl

/-- Canonical three-mode Casimir weight profile `![harishChandraSpec D, boundaryCasimir D 0, ξ]`. -/
noncomputable def canonicalJetWeights (D : UnitaryDualPair) (ξ : ℂ) : Fin 3 → ℂ :=
  ![harishChandraSpec D, boundaryCasimir D 0, ξ]

/-- Zeroth mode projection of `canonicalJetWeights` onto `harishChandraSpec D`. -/
@[scoped simp]
theorem canonicalJetWeights_zero (D : UnitaryDualPair) (ξ : ℂ) :
    canonicalJetWeights D ξ 0 = harishChandraSpec D := rfl

/-- Nonzero Siegel-Weil amplitude `J.initialVector 0 ≠ 0` and non-resonant shift
`J.auxiliaryShift ≠ harishChandraSpec J.dualPair`. -/
def HasRegularJetShift (J : CapelliSpectralJet) : Prop :=
  J.initialVector 0 ≠ 0 ∧ J.auxiliaryShift ≠ harishChandraSpec J.dualPair

/-- Compatibility predicate for `CapelliSpectralJet`: `J.dualPair` lies in the strict complementary
range `r < m < 2 * r`, `J.casimirWeights = canonicalJetWeights`, and `HasRegularJetShift J`. -/
def IsRegularizableJet (J : CapelliSpectralJet) : Prop :=
  IsComplementaryDualPair J.dualPair ∧
    J.dualPair.ambientDim < 2 * J.dualPair.splitRank ∧
    J.casimirWeights = canonicalJetWeights J.dualPair J.auxiliaryShift ∧
    HasRegularJetShift J

/-- Extraction of `HasRegularJetShift` from `IsRegularizableJet`. -/
theorem IsRegularizableJet.regularJetShift {J : CapelliSpectralJet}
    (hJ : IsRegularizableJet J) : HasRegularJetShift J := hJ.2.2.2

/-- Casimir linear endomorphism on `Fin 3 → ℂ` attached to `J : CapelliSpectralJet`. -/
def jetCasimirEnd (J : CapelliSpectralJet) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  diagonalCasimirEnd J.casimirWeights

/-- Central Capelli operator on `Fin 3 → ℂ` attached to `J : CapelliSpectralJet`. -/
noncomputable def jetCapelliOp (J : CapelliSpectralJet) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  capelliOperator (jetCasimirEnd J) J.dualPair

/-- Siegel-Weil mode scaling law for `jetCapelliOp J` on `![1, 0, 0]`. -/
theorem jetCapelliOp_siegelWeil_basis {J : CapelliSpectralJet} (hJ : IsRegularizableJet J) :
    jetCapelliOp J ![1, 0, 0] = capelliEigenvalue J.dualPair • (![1, 0, 0] : Fin 3 → ℂ) := by
  refine capelliOperator_apply_siegelWeil (jetCasimirEnd J) J.dualPair ?_
  ext i
  fin_cases i
  · simp [jetCasimirEnd, hJ.2.2.1, canonicalJetWeights]
  · simp [jetCasimirEnd]
  · simp [jetCasimirEnd]

/-- Normalized augmented Capelli operator on `Fin 3 → ℂ` attached to `J : CapelliSpectralJet`. -/
noncomputable def jetNormalizedAugmentedOp (J : CapelliSpectralJet) :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  normalizedAugmentedOp (jetCasimirEnd J) J.dualPair J.auxiliaryShift

/-- Non-constant diagonal equivariant intertwiner on `Fin 3 → ℂ` scaling mode `i` by
`J.casimirWeights i + J.auxiliaryShift + (i.val + 1 : ℂ)`. -/
def jetIntertwiner (J : CapelliSpectralJet) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  diagonalCasimirEnd fun i => J.casimirWeights i + J.auxiliaryShift + ((i.val + 1 : ℕ) : ℂ)

/-- `jetIntertwiner J` is a genuine `IsCasimirIntertwiner` for `jetCasimirEnd J`. -/
theorem isCasimirIntertwiner_jetIntertwiner (J : CapelliSpectralJet) :
    IsCasimirIntertwiner (jetCasimirEnd J) (jetCasimirEnd J) (jetIntertwiner J) := by
  rw [isCasimirIntertwiner_iff]
  intro v
  ext i
  simp [jetCasimirEnd, jetIntertwiner, mul_left_comm]

/-- **Spectral Jet Regularization Theorem**: For every `J` satisfying `IsRegularizableJet J`,
`jetCapelliOp J` is genuinely non-scalar, kills mode `1` (`boundaryCasimir`), and
`jetNormalizedAugmentedOp J` projects `J.initialVector` onto its pure Siegel-Weil component
`![J.initialVector 0, 0, 0] ≠ 0`. -/
theorem IsRegularizableJet.regularized_projection {J : CapelliSpectralJet}
    (hJ : IsRegularizableJet J) :
    (¬ ∃ c : ℂ, jetCapelliOp J = c • (1 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))) ∧
      jetCapelliOp J ![0, J.initialVector 1, 0] = 0 ∧
      jetNormalizedAugmentedOp J J.initialVector = ![J.initialVector 0, 0, 0] ∧
      (![J.initialVector 0, 0, 0] : Fin 3 → ℂ) ≠ 0 := by
  rcases hJ with ⟨hD, hm, hw, hv0, hξ⟩
  have hj0 : 0 ∈ boundaryFinset J.dualPair :=
    mem_boundaryFinset_iff.mpr (boundaryCount_pos_of_lt hm)
  have heig0 :
      jetCasimirEnd J (![1, 0, 0] : Fin 3 → ℂ) =
        harishChandraSpec J.dualPair • (![1, 0, 0] : Fin 3 → ℂ) := by
    ext i
    fin_cases i
    · simp [jetCasimirEnd, hw, canonicalJetWeights]
    · simp [jetCasimirEnd]
    · simp [jetCasimirEnd]
  have heig1 :
      jetCasimirEnd J (![0, 1, 0] : Fin 3 → ℂ) =
        boundaryCasimir J.dualPair 0 • (![0, 1, 0] : Fin 3 → ℂ) := by
    ext i
    fin_cases i
    · simp [jetCasimirEnd]
    · simp [jetCasimirEnd, hw, canonicalJetWeights]
    · simp [jetCasimirEnd]
  have he0_ne : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := fun hz => by
    have h0 := congrFun hz 0
    norm_num at h0
  have he1_ne : (![0, 1, 0] : Fin 3 → ℂ) ≠ 0 := fun hz => by
    have h1 := congrFun hz 1
    norm_num at h1
  have hnonscalar : ¬ ∃ c : ℂ, jetCapelliOp J = c • (1 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :=
    capelliOperator_not_scalar_smul_id (jetCasimirEnd J) hD hj0 he0_ne he1_ne heig0 heig1
  have hkill1 : jetCapelliOp J ![0, J.initialVector 1, 0] = 0 := by
    have hsmul : (![0, J.initialVector 1, 0] : Fin 3 → ℂ) =
        J.initialVector 1 • (![0, 1, 0] : Fin 3 → ℂ) := by
      ext i
      fin_cases i
      · simp
      · simp
      · simp
    rw [hsmul, map_smul, jetCapelliOp,
      capelliOperator_apply_boundary_eq_zero (jetCasimirEnd J) hj0 heig1, smul_zero]
  have hproj : jetNormalizedAugmentedOp J J.initialVector = ![J.initialVector 0, 0, 0] := by
    have hden_ne := eval_augmentedCapelliPoly_ne_zero hD hξ
    ext i
    simp only [jetNormalizedAugmentedOp, normalizedAugmentedOp, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, augmentedCapelliOperator, jetCasimirEnd]
    rw [aeval_diagonalCasimirEnd_apply]
    fin_cases i
    · simp only [Fin.zero_eta, hw, canonicalJetWeights, Matrix.cons_val_zero]
      rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
    · simp only [Fin.mk_one, hw, canonicalJetWeights, Matrix.cons_val_one, Matrix.cons_val_zero,
        augmentedCapelliPoly, Polynomial.eval_mul, eval_capelliPoly_boundaryCasimir hj0,
        mul_zero, zero_mul]
    · simp [hw, canonicalJetWeights, augmentedCapelliPoly]
  exact ⟨hnonscalar, hkill1, hproj, fun hz => hv0 (congrFun hz 0)⟩

end ConcreteRealizations

/-! ### 7. Ground Producers at `(r = 2, m = 3)`, `(r = 3, m = 5)`, `(r = 4, m = 6)` and Sharpness -/

section GroundEvaluations

/-- Ground unitary dual-pair producer 1: `(U(1, 2), U(2, 2))` (`r = 2, m = 3, p = 1, q = 2`,
archimedean character half-weight `κ = -1 / 2`). -/
noncomputable def unitaryDualRankTwo : UnitaryDualPair where
  splitRank := 2
  ambientDim := 3
  posSignature := 1
  characterShift := (-1 : ℂ) / 2

/-- Ground unitary dual-pair producer 2: `(U(4, 1), U(3, 3))` (`r = 3, m = 5, p = 4, q = 1`,
archimedean character half-weight `κ = 3 / 2`). -/
noncomputable def unitaryDualRankThree : UnitaryDualPair where
  splitRank := 3
  ambientDim := 5
  posSignature := 4
  characterShift := (3 : ℂ) / 2

/-- Multi-stratum quadratic-Capelli producer: `(U(5, 1), U(4, 4))` (`r = 4, m = 6, p = 5, q = 1`,
`boundaryCount = 2`, `κ = 2`), where `capelliPoly` is quadratic of degree `2`. -/
noncomputable def quadraticDualRankFour : UnitaryDualPair where
  splitRank := 4
  ambientDim := 6
  posSignature := 5
  characterShift := 2

/-- Subcritical unitary dual-pair producer outside the complementary range (`m < r`):
`(U(3, 1), U(6, 6))` (`r = 6, m = 4, p = 3, q = 1, κ = 1`). -/
noncomputable def subcriticalDualRankSix : UnitaryDualPair where
  splitRank := 6
  ambientDim := 4
  posSignature := 3
  characterShift := 1

/-- Ground three-mode spectral jet producer 1 over `unitaryDualRankTwo` (`r = 2, m = 3`). -/
noncomputable def spectralJetRankTwo : CapelliSpectralJet where
  dualPair := unitaryDualRankTwo
  casimirWeights := ![-2, 1, 4 + Complex.I]
  initialVector := ![3 + Complex.I, -2 + Complex.I, 5 - Complex.I]
  auxiliaryShift := 4 + Complex.I

/-- Ground three-mode spectral jet producer 2 over `unitaryDualRankThree` (`r = 3, m = 5`). -/
noncomputable def spectralJetRankThree : CapelliSpectralJet where
  dualPair := unitaryDualRankThree
  casimirWeights := ![6, (27 : ℂ) / 2, -5 + 2 * Complex.I]
  initialVector := ![7 - Complex.I, 4 + 3 * Complex.I, -6 + Complex.I]
  auxiliaryShift := -5 + 2 * Complex.I

/-- Concrete mixed-spectrum Casimir endomorphism on `Fin 2 → ℂ` for `(r = 2, m = 3)` with
Siegel-Weil eigenvalue `-2` and boundary eigenvalue `1`. -/
noncomputable def mixedCasimirRankTwo : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  diagonalCasimirEnd ![-2, 1]

/-- Concrete mixed-spectrum state vector `v = v_SW + v_bdry ∈ ℂ^2` at `(r = 2, m = 3)`. -/
noncomputable def mixedVectorRankTwo : Fin 2 → ℂ :=
  ![2 + Complex.I, -3 + 2 * Complex.I]

/-- Exact Casimir action of `mixedCasimirRankTwo` on `mixedVectorRankTwo`. -/
theorem mixedCasimirRankTwo_apply_mixedVector :
    mixedCasimirRankTwo mixedVectorRankTwo = ![-4 - 2 * Complex.I, -3 + 2 * Complex.I] := by
  ext i
  fin_cases i
  · simp [mixedCasimirRankTwo, mixedVectorRankTwo]
    ring
  · simp [mixedCasimirRankTwo, mixedVectorRankTwo]

/-- `subcriticalDualRankSix` satisfies `HasCalibratedSignature` with `negSignature = 1`. -/
theorem hasCalibratedSignature_subcriticalRankSix :
    negSignature subcriticalDualRankSix = 1 ∧ HasCalibratedSignature subcriticalDualRankSix :=
  ⟨rfl, ⟨by norm_num [subcriticalDualRankSix], by norm_num [subcriticalDualRankSix]⟩⟩

/-- `unitaryDualRankTwo` satisfies `IsComplementaryDualPair` with `q = 2`, `boundaryCount = 1`. -/
theorem isComplementaryDualPair_rankTwo :
    negSignature unitaryDualRankTwo = 2 ∧
      boundaryCount unitaryDualRankTwo = 1 ∧
      IsComplementaryDualPair unitaryDualRankTwo := by
  refine ⟨rfl, rfl, ⟨by norm_num [unitaryDualRankTwo], by norm_num [unitaryDualRankTwo],
    by norm_num [unitaryDualRankTwo], by norm_num [unitaryDualRankTwo], ?_⟩⟩
  norm_num [unitaryDualRankTwo]

/-- `unitaryDualRankThree` satisfies `IsComplementaryDualPair` with `q = 1`, `boundaryCount = 1`. -/
theorem isComplementaryDualPair_rankThree :
    negSignature unitaryDualRankThree = 1 ∧
      boundaryCount unitaryDualRankThree = 1 ∧
      IsComplementaryDualPair unitaryDualRankThree := by
  refine ⟨rfl, rfl, ⟨by norm_num [unitaryDualRankThree], by norm_num [unitaryDualRankThree],
    by norm_num [unitaryDualRankThree], by norm_num [unitaryDualRankThree], ?_⟩⟩
  norm_num [unitaryDualRankThree]

/-- Degree-2 multi-stratum evaluation on `quadraticDualRankFour` (`r = 4, m = 6, p = 5, κ = 2`):
`boundaryCount = 2`, `(capelliPoly).degree = 2`, and `capelliEigenvalue = 240 ≠ 0`. -/
theorem quadraticDualRankFour_eval :
    boundaryCount quadraticDualRankFour = 2 ∧
      (capelliPoly quadraticDualRankFour).degree = 2 ∧
      capelliEigenvalue quadraticDualRankFour = 240 ∧
      IsComplementaryDualPair quadraticDualRankFour := by
  have hcomp : IsComplementaryDualPair quadraticDualRankFour := by
    refine ⟨by norm_num [quadraticDualRankFour], by norm_num [quadraticDualRankFour],
      by norm_num [quadraticDualRankFour], by norm_num [quadraticDualRankFour], ?_⟩
    norm_num [quadraticDualRankFour]
  have hbc : boundaryCount quadraticDualRankFour = 2 := rfl
  have hdeg : (capelliPoly quadraticDualRankFour).degree = 2 := by
    rw [degree_capelliPoly, hbc]
    rfl
  have heig : capelliEigenvalue quadraticDualRankFour = 240 := by
    rw [capelliEigenvalue_eq_prod, boundaryFinset, hbc, Finset.prod_range_succ,
      Finset.prod_range_one]
    norm_num [harishChandraSpec, dualCriticalExponent, criticalExponent, boundaryCasimir,
      boundaryExponent, harishChandraCasimir, quadraticDualRankFour]
  exact ⟨hbc, hdeg, heig, hcomp⟩

/-- Exact closed Capelli polynomial evaluations `P(X) = X - 1` on `unitaryDualRankTwo` and
`P(X) = X - C (27 / 2)` on `unitaryDualRankThree`. -/
theorem capelliPoly_rankTwo_and_rankThree :
    capelliPoly unitaryDualRankTwo = Polynomial.X - 1 ∧
      capelliPoly unitaryDualRankThree = Polynomial.X - Polynomial.C ((27 : ℂ) / 2) := by
  have hb2 : boundaryCasimir unitaryDualRankTwo 0 = 1 := by
    norm_num [boundaryCasimir, boundaryExponent, harishChandraCasimir, unitaryDualRankTwo]
  have hb3 : boundaryCasimir unitaryDualRankThree 0 = (27 : ℂ) / 2 := by
    norm_num [boundaryCasimir, boundaryExponent, harishChandraCasimir, unitaryDualRankThree]
  refine ⟨?_, ?_⟩
  · rw [capelliPoly, boundaryFinset, isComplementaryDualPair_rankTwo.2.1,
      Finset.prod_range_one, hb2, Polynomial.C_1]
  · rw [capelliPoly, boundaryFinset, isComplementaryDualPair_rankThree.2.1,
      Finset.prod_range_one, hb3]

/-- Exact closed spectral evaluations for `unitaryDualRankTwo` (`r = 2, m = 3`):
`s₀ = 1 / 2`, `μ(s₀) = -2`, `λ₀ = 1`, and `capelliEigenvalue = -3 ≠ 0`. -/
theorem capelliSpectralEval_rankTwo :
    dualCriticalExponent unitaryDualRankTwo = (1 : ℂ) / 2 ∧
      harishChandraSpec unitaryDualRankTwo = -2 ∧
      boundaryCasimir unitaryDualRankTwo 0 = 1 ∧
      capelliEigenvalue unitaryDualRankTwo = -3 := by
  have hs0 : dualCriticalExponent unitaryDualRankTwo = (1 : ℂ) / 2 := by
    norm_num [dualCriticalExponent, criticalExponent, unitaryDualRankTwo]
  have hspec : harishChandraSpec unitaryDualRankTwo = -2 := by
    norm_num [harishChandraSpec, dualCriticalExponent, criticalExponent,
      harishChandraCasimir, unitaryDualRankTwo]
  have hbdry : boundaryCasimir unitaryDualRankTwo 0 = 1 := by
    norm_num [boundaryCasimir, boundaryExponent, harishChandraCasimir, unitaryDualRankTwo]
  have heig : capelliEigenvalue unitaryDualRankTwo = -3 := by
    rw [capelliEigenvalue, hspec, capelliPoly_rankTwo_and_rankThree.1]
    simp
    norm_num
  exact ⟨hs0, hspec, hbdry, heig⟩

/-- Exact closed spectral evaluations for `unitaryDualRankThree` (`r = 3, m = 5`):
`s₀ = 1`, `μ(s₀) = 6`, `λ₀ = 27 / 2`, and `capelliEigenvalue = -15 / 2 ≠ 0`. -/
theorem capelliSpectralEval_rankThree :
    dualCriticalExponent unitaryDualRankThree = 1 ∧
      harishChandraSpec unitaryDualRankThree = 6 ∧
      boundaryCasimir unitaryDualRankThree 0 = (27 : ℂ) / 2 ∧
      capelliEigenvalue unitaryDualRankThree = (-15 : ℂ) / 2 := by
  have hs0 : dualCriticalExponent unitaryDualRankThree = 1 := by
    norm_num [dualCriticalExponent, criticalExponent, unitaryDualRankThree]
  have hspec : harishChandraSpec unitaryDualRankThree = 6 := by
    norm_num [harishChandraSpec, dualCriticalExponent, criticalExponent,
      harishChandraCasimir, unitaryDualRankThree]
  have hbdry : boundaryCasimir unitaryDualRankThree 0 = (27 : ℂ) / 2 := by
    norm_num [boundaryCasimir, boundaryExponent, harishChandraCasimir, unitaryDualRankThree]
  have heig : capelliEigenvalue unitaryDualRankThree = (-15 : ℂ) / 2 := by
    rw [capelliEigenvalue, hspec, capelliPoly_rankTwo_and_rankThree.2]
    simp
    norm_num
  exact ⟨hs0, hspec, hbdry, heig⟩

/-- Pairwise distinctness of every field across `unitaryDualRankTwo` and `unitaryDualRankThree`. -/
theorem unitaryDualProducers_pairwise_distinct :
    unitaryDualRankTwo.splitRank ≠ unitaryDualRankThree.splitRank ∧
      unitaryDualRankTwo.ambientDim ≠ unitaryDualRankThree.ambientDim ∧
      unitaryDualRankTwo.posSignature ≠ unitaryDualRankThree.posSignature ∧
      unitaryDualRankTwo.characterShift ≠ unitaryDualRankThree.characterShift := by
  refine ⟨by norm_num [unitaryDualRankTwo, unitaryDualRankThree],
    by norm_num [unitaryDualRankTwo, unitaryDualRankThree],
    by norm_num [unitaryDualRankTwo, unitaryDualRankThree], ?_⟩
  norm_num [unitaryDualRankTwo, unitaryDualRankThree]

/-- Sibling integer invariants `(splitRank, ambientDim, posSignature)` are pairwise distinct inside
each ground unitary dual-pair producer. -/
theorem unitaryDualProducers_sibling_distinct :
    unitaryDualRankTwo.splitRank ≠ unitaryDualRankTwo.ambientDim ∧
      unitaryDualRankTwo.splitRank ≠ unitaryDualRankTwo.posSignature ∧
      unitaryDualRankThree.splitRank ≠ unitaryDualRankThree.posSignature :=
  ⟨by norm_num [unitaryDualRankTwo],
    by norm_num [unitaryDualRankTwo],
    by norm_num [unitaryDualRankThree]⟩

/-- Ground admissibility of `spectralJetRankTwo` (`r = 2, m = 3`) and exact regularized projection
of `spectralJetRankTwo.initialVector` onto `![3 + Complex.I, 0, 0]`. -/
theorem isRegularizableJet_rankTwo :
    jetNormalizedAugmentedOp spectralJetRankTwo spectralJetRankTwo.initialVector =
        ![3 + Complex.I, 0, 0] ∧
      spectralJetRankTwo.initialVector 1 ≠ 0 ∧
      spectralJetRankTwo.initialVector 2 ≠ 0 ∧
      IsRegularizableJet spectralJetRankTwo := by
  have hreg : IsRegularizableJet spectralJetRankTwo := by
    refine ⟨isComplementaryDualPair_rankTwo.2.2,
      by norm_num [spectralJetRankTwo, unitaryDualRankTwo], ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp [spectralJetRankTwo, canonicalJetWeights, capelliSpectralEval_rankTwo.2.1]
      · simp [spectralJetRankTwo, canonicalJetWeights, capelliSpectralEval_rankTwo.2.2.1]
      · simp [spectralJetRankTwo, canonicalJetWeights]
    · intro h0
      have hre := congrArg Complex.re h0
      norm_num [spectralJetRankTwo] at hre
    · intro hξ
      have hre := congrArg Complex.re hξ
      dsimp [spectralJetRankTwo] at hre
      rw [capelliSpectralEval_rankTwo.2.1] at hre
      norm_num at hre
  have hproj := hreg.regularized_projection.2.2.1
  have hv1 : spectralJetRankTwo.initialVector 1 ≠ 0 := fun hz => by
    have hre := congrArg Complex.re hz
    norm_num [spectralJetRankTwo] at hre
  have hv2 : spectralJetRankTwo.initialVector 2 ≠ 0 := fun hz => by
    have hre := congrArg Complex.re hz
    norm_num [spectralJetRankTwo] at hre
  exact ⟨hproj, hv1, hv2, hreg⟩

/-- Ground admissibility of `spectralJetRankThree` (`r = 3, m = 5`) and exact regularized
projection of `spectralJetRankThree.initialVector` onto `![7 - Complex.I, 0, 0]`. -/
theorem isRegularizableJet_rankThree :
    jetNormalizedAugmentedOp spectralJetRankThree spectralJetRankThree.initialVector =
        ![7 - Complex.I, 0, 0] ∧
      spectralJetRankThree.initialVector 1 ≠ 0 ∧
      spectralJetRankThree.initialVector 2 ≠ 0 ∧
      IsRegularizableJet spectralJetRankThree := by
  have hreg : IsRegularizableJet spectralJetRankThree := by
    refine ⟨isComplementaryDualPair_rankThree.2.2,
      by norm_num [spectralJetRankThree, unitaryDualRankThree], ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp [spectralJetRankThree, canonicalJetWeights, capelliSpectralEval_rankThree.2.1]
      · simp [spectralJetRankThree, canonicalJetWeights, capelliSpectralEval_rankThree.2.2.1]
      · simp [spectralJetRankThree, canonicalJetWeights]
    · intro h0
      have hre := congrArg Complex.re h0
      norm_num [spectralJetRankThree] at hre
    · intro hξ
      have hre := congrArg Complex.re hξ
      dsimp [spectralJetRankThree] at hre
      rw [capelliSpectralEval_rankThree.2.1] at hre
      norm_num at hre
  have hproj := hreg.regularized_projection.2.2.1
  have hv1 : spectralJetRankThree.initialVector 1 ≠ 0 := fun hz => by
    have hre := congrArg Complex.re hz
    norm_num [spectralJetRankThree] at hre
  have hv2 : spectralJetRankThree.initialVector 2 ≠ 0 := fun hz => by
    have hre := congrArg Complex.re hz
    norm_num [spectralJetRankThree] at hre
  exact ⟨hproj, hv1, hv2, hreg⟩

/-- Ground `IsCasimirIntertwiner` verification for both `spectralJetRankTwo` and
`spectralJetRankThree`. -/
theorem spectralJetProducers_intertwined :
    IsCasimirIntertwiner (jetCasimirEnd spectralJetRankTwo)
        (jetCasimirEnd spectralJetRankTwo) (jetIntertwiner spectralJetRankTwo) ∧
      IsCasimirIntertwiner (jetCasimirEnd spectralJetRankThree)
        (jetCasimirEnd spectralJetRankThree) (jetIntertwiner spectralJetRankThree) :=
  ⟨isCasimirIntertwiner_jetIntertwiner spectralJetRankTwo,
    isCasimirIntertwiner_jetIntertwiner spectralJetRankThree⟩

/-- Pairwise distinctness of every field across `spectralJetRankTwo` and `spectralJetRankThree`. -/
theorem spectralJetProducers_distinct_and_intertwined :
    spectralJetRankTwo.dualPair ≠ spectralJetRankThree.dualPair ∧
      spectralJetRankTwo.casimirWeights ≠ spectralJetRankThree.casimirWeights ∧
      spectralJetRankTwo.initialVector ≠ spectralJetRankThree.initialVector ∧
      spectralJetRankTwo.auxiliaryShift ≠ spectralJetRankThree.auxiliaryShift := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hd
    have h := congrArg UnitaryDualPair.splitRank hd
    norm_num [spectralJetRankTwo, spectralJetRankThree,
      unitaryDualRankTwo, unitaryDualRankThree] at h
  · intro hw
    have h0 := congrFun hw 0
    norm_num [spectralJetRankTwo, spectralJetRankThree] at h0
  · intro hv
    have hre := congrArg Complex.re (congrFun hv 0)
    norm_num [spectralJetRankTwo, spectralJetRankThree] at hre
  · intro hξ
    have hre := congrArg Complex.re hξ
    norm_num [spectralJetRankTwo, spectralJetRankThree] at hre

/-- **Sharpness Obstruction (a1 -- Below Complementary Range `m < r`)**: Whenever `m < r`, the
stratum `j₀ = m` lies in `boundaryFinset D`, its boundary exponent equals `-s₀(m, r)`, and
`capelliEigenvalue D = 0` vanishes identically, obstructing division by `capelliEigenvalue D`. -/
theorem subcritical_capelliEigenvalue_eq_zero {D : UnitaryDualPair}
    (hmr : D.ambientDim < D.splitRank) :
    D.ambientDim ∈ boundaryFinset D ∧
      boundaryCasimir D D.ambientDim = harishChandraSpec D ∧
      capelliEigenvalue D = 0 := by
  have hmem : D.ambientDim ∈ boundaryFinset D := by
    rw [mem_boundaryFinset_iff, boundaryCount]
    omega
  have hcas : boundaryCasimir D D.ambientDim = harishChandraSpec D := by
    rw [boundaryCasimir, harishChandraSpec, dualCriticalExponent]
    have hneg : boundaryExponent D.splitRank D.ambientDim =
        -criticalExponent D.ambientDim D.splitRank := by
      rw [boundaryExponent, criticalExponent]
      ring
    rw [hneg, harishChandraCasimir_neg]
  have heig : capelliEigenvalue D = 0 := by
    rw [capelliEigenvalue, ← hcas]
    exact eval_capelliPoly_boundaryCasimir hmem
  exact ⟨hmem, hcas, heig⟩

/-- Closed `0`-binder ground sharpness theorem on `subcriticalDualRankSix` (`r = 6, m = 4`):
`subcriticalDualRankSix` lies outside `IsComplementaryDualPair` and its Siegel-Weil eigenvalue
`capelliEigenvalue subcriticalDualRankSix = 0` vanishes. -/
theorem subcriticalDualRankSix_obstruction :
    ¬ IsComplementaryDualPair subcriticalDualRankSix ∧
      HasCalibratedSignature subcriticalDualRankSix ∧
      subcriticalDualRankSix.splitRank = 6 ∧
      capelliEigenvalue subcriticalDualRankSix = 0 := by
  have hnot : ¬ IsComplementaryDualPair subcriticalDualRankSix := fun hcomp => by
    have hlt := hcomp.2.1
    norm_num [subcriticalDualRankSix] at hlt
  have hcal : HasCalibratedSignature subcriticalDualRankSix :=
    ⟨by norm_num [subcriticalDualRankSix], by norm_num [subcriticalDualRankSix]⟩
  have hzero : capelliEigenvalue subcriticalDualRankSix = 0 :=
    (subcritical_capelliEigenvalue_eq_zero (D := subcriticalDualRankSix)
      (by norm_num [subcriticalDualRankSix])).2.2
  exact ⟨hnot, hcal, rfl, hzero⟩

/-- **Sharpness Obstruction (a2 -- Boundary Collision and `m = r` Weyl Degeneracy)**:
(1) Evaluating `capelliPoly D` at the Casimir scalar of any boundary exponent `j ∈ boundaryFinset D`
yields `0`, so no scalar inverse exists at boundary parameters.
(2) At the middle-range boundary `m = r`, `criticalExponent r r = 0` collides with the rank-`r`
boundary exponent `boundaryExponent r r = 0` and is fixed by Weyl reflection `s ↦ -s`. -/
theorem boundaryCollision_and_middleRange_degeneracy (D : UnitaryDualPair) (r : ℕ) :
    (∀ j ∈ boundaryFinset D,
      ¬ IsUnit (Polynomial.eval (harishChandraCasimir D (boundaryExponent D.splitRank j))
        (capelliPoly D))) ∧
      criticalExponent r r = 0 ∧
      criticalExponent r r = boundaryExponent r r ∧
      -criticalExponent r r = criticalExponent r r := by
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · change ¬ IsUnit (Polynomial.eval (boundaryCasimir D j) (capelliPoly D))
    rw [eval_capelliPoly_boundaryCasimir hj]
    exact not_isUnit_zero
  · rw [criticalExponent, sub_self, zero_div]
  · rw [criticalExponent, boundaryExponent]
  · rw [criticalExponent, sub_self, zero_div, neg_zero]

/-- **Sharpness Obstruction (b -- Mixed-Spectrum Non-Scalarity on `ℂ^2` at `r = 2, m = 3`)**:
On `mixedVectorRankTwo = ![2 + I, -3 + 2 * I] ∈ ℂ^2` under `mixedCasimirRankTwo`,
`capelliOperator` is genuinely non-scalar, kills the boundary vector `![0, -3 + 2 * I]`, scales the
Siegel-Weil vector `![2 + I, 0]` by `-3 ≠ 0`, and sends `mixedVectorRankTwo` to
`![-6 - 3 * I, 0]`. -/
theorem mixedSpectrumRankTwo_sharpness :
    (¬ ∃ c : ℂ,
        capelliOperator mixedCasimirRankTwo unitaryDualRankTwo =
          c • (1 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))) ∧
      capelliOperator mixedCasimirRankTwo unitaryDualRankTwo ![0, -3 + 2 * Complex.I] = 0 ∧
      capelliOperator mixedCasimirRankTwo unitaryDualRankTwo ![2 + Complex.I, 0] =
        (-3 : ℂ) • (![2 + Complex.I, 0] : Fin 2 → ℂ) ∧
      capelliOperator mixedCasimirRankTwo unitaryDualRankTwo mixedVectorRankTwo =
        ![-6 - 3 * Complex.I, 0] := by
  have hj0 : 0 ∈ boundaryFinset unitaryDualRankTwo := by
    rw [mem_boundaryFinset_iff, isComplementaryDualPair_rankTwo.2.1]
    norm_num
  have hSW_vec :
      mixedCasimirRankTwo ![2 + Complex.I, 0] =
        harishChandraSpec unitaryDualRankTwo • (![2 + Complex.I, 0] : Fin 2 → ℂ) := by
    ext i
    fin_cases i
    · simp [mixedCasimirRankTwo, capelliSpectralEval_rankTwo.2.1]
    · simp [mixedCasimirRankTwo]
  have hbdry_vec :
      mixedCasimirRankTwo ![0, -3 + 2 * Complex.I] =
        boundaryCasimir unitaryDualRankTwo 0 • (![0, -3 + 2 * Complex.I] : Fin 2 → ℂ) := by
    ext i
    fin_cases i
    · simp [mixedCasimirRankTwo]
    · simp [mixedCasimirRankTwo, capelliSpectralEval_rankTwo.2.2.1]
  have hvSW_ne : (![2 + Complex.I, 0] : Fin 2 → ℂ) ≠ 0 := fun hz => by
    have hre := congrArg Complex.re (congrFun hz 0)
    norm_num at hre
  have hvbdry_ne : (![0, -3 + 2 * Complex.I] : Fin 2 → ℂ) ≠ 0 := fun hz => by
    have hre := congrArg Complex.re (congrFun hz 1)
    norm_num at hre
  have hnonscalar :=
    capelliOperator_not_scalar_smul_id mixedCasimirRankTwo isComplementaryDualPair_rankTwo.2.2 hj0
      hvSW_ne hvbdry_ne hSW_vec hbdry_vec
  have hkill := capelliOperator_apply_boundary_eq_zero mixedCasimirRankTwo hj0 hbdry_vec
  have hscale :
      capelliOperator mixedCasimirRankTwo unitaryDualRankTwo ![2 + Complex.I, 0] =
        (-3 : ℂ) • (![2 + Complex.I, 0] : Fin 2 → ℂ) := by
    rw [capelliOperator_apply_siegelWeil mixedCasimirRankTwo unitaryDualRankTwo hSW_vec,
      capelliSpectralEval_rankTwo.2.2.2]
  have hsum :
      mixedVectorRankTwo = (![2 + Complex.I, 0] : Fin 2 → ℂ) + ![0, -3 + 2 * Complex.I] := by
    ext i
    fin_cases i
    · simp [mixedVectorRankTwo]
    · simp [mixedVectorRankTwo]
  have hfull :
      capelliOperator mixedCasimirRankTwo unitaryDualRankTwo mixedVectorRankTwo =
        ![-6 - 3 * Complex.I, 0] := by
    rw [hsum, map_add, hscale, hkill, add_zero]
    ext i
    fin_cases i
    · simp
      ring
    · simp
  exact ⟨hnonscalar, hkill, hscale, hfull⟩

end GroundEvaluations

end NumberTheory.Automorphic.CapelliAnnihilatorOp
