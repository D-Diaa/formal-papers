module

public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum

/-!
# The Paley Seidel Adjacency Matrix and Its Spectral Norm

For a finite field `F`, this module defines the Paley Seidel matrix
`FiniteField.paleySeidelMatrix F : Matrix F F ℝ` with entries $C_{x, y} = -\chi_F(x - y)$,
establishes its adjacency-matrix relation to `FiniteField.paleyGraph`, proves its row/column sum
vanishing and quadratic conference identities $C^{\mathsf{T}} C = q I - J$ (in odd characteristic)
and $C^2 = q I - J$ (when $|F| \equiv 1 \pmod{4}$), and determines its exact Euclidean operator
norm $\|C\|_{2 \to 2} = \sqrt{|F|}$.

1. **Definition and Seidel structure**: `FiniteField.paleySeidelMatrix`, entrywise API,
   ring-isomorphism invariance, symmetry and Hermiticity for $|F| \equiv 1 \pmod{4}$,
   skew-symmetry for $|F| \equiv 3 \pmod{4}$, and identification with the Seidel adjacency matrix
   $J - I - 2 A(P(F))$ of `FiniteField.paleyGraph`.
2. **Character-sum correlation and conference identities**: vanishing row and column sums
   $C \mathbf{1} = 0$ and $\mathbf{1}^{\mathsf{T}} C = 0$ (equivalently $C J = J C = 0$),
   off-diagonal quadratic-character correlation $\sum_{z \in F} \chi_F(x - z)\chi_F(y - z) = -1$
   for $x \neq y$, the odd-characteristic Gram identity $C^{\mathsf{T}} C = q I - J$, the symmetric
   quadratic identity $C^2 = q I - J$ and cubic relation $C^3 = q C$ for $|F| \equiv 1 \pmod{4}$,
   and the skew-symmetric identity $C^2 = J - q I$ for $|F| \equiv 3 \pmod{4}$.
3. **Spectral norm $\|C\|_{2 \to 2} = \sqrt{q}$**: the exact quadratic norm formula
   $\|C x\|_2^2 = q \|x\|_2^2 - (\sum_{y \in F} x_y)^2$ for every $x \in \ell^2(F)$, the upper
   bound $\|C x\|_2 \le \sqrt{q}\,\|x\|_2$, attainment on mean-zero vectors (witnessed by
   $e_a - e_b$ for $a \neq b$), and exact Euclidean operator norm
   `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix F)‖ = Real.sqrt (Fintype.card F)` (and
   equivalently in `Matrix.Norms.L2Operator` scope and via `LinearMap.toContinuousLinearMap`).
4. **Concrete `[Nontrivial]` and sharpness witnesses**: verification of $C^2 = 5 I - J$ and
   $\|C\|_{2 \to 2} = \sqrt{5}$ on `ZMod 5`, symmetry-failure sharpness on `ZMod 3` (where
   $|F| \equiv 3 \pmod{4}$ yet $\|C\|_{2 \to 2} = \sqrt{3}$ still holds), and characteristic-$2$
   sharpness on `ZMod 2` (where $C \mathbf{1} \neq 0$ and $\|C\|_{2 \to 2} = 1 \neq \sqrt{2}$).

## Main declarations

- `FiniteField.paleySeidelMatrix`, `FiniteField.paleySeidelMatrix_def`,
  `FiniteField.paleySeidelMatrix_apply`, `FiniteField.paleySeidelMatrix_diag`,
  `FiniteField.paleySeidelMatrix_ringEquiv`, `FiniteField.isSymm_paleySeidelMatrix`,
  `FiniteField.isHermitian_paleySeidelMatrix`,
  `FiniteField.paleySeidelMatrix_transpose_of_card_mod_four_eq_three`,
  `FiniteField.paleySeidelMatrix_eq_neg_one_of_adj`,
  `FiniteField.paleySeidelMatrix_eq_one_of_ne_not_adj`, `FiniteField.paleySeidelMatrix_eq_ite`,
  `FiniteField.paleySeidelMatrix_eq_sub_adjMatrix`: definition, symmetry/skew-symmetry, and
  Seidel adjacency characterization.
- `FiniteField.sum_paleySeidelMatrix_row`, `FiniteField.sum_paleySeidelMatrix_col`,
  `FiniteField.paleySeidelMatrix_mulVec_one`, `FiniteField.one_vecMul_paleySeidelMatrix`,
  `FiniteField.paleySeidelMatrix_mul_of_one`, `FiniteField.of_one_mul_paleySeidelMatrix`,
  `FiniteField.sum_quadraticChar_sub_mul_sub`, `FiniteField.paleySeidelMatrix_transpose_mul_self`,
  `FiniteField.paleySeidelMatrix_mul_self`,
  `FiniteField.paleySeidelMatrix_mul_self_of_card_mod_four_eq_three`,
  `FiniteField.paleySeidelMatrix_pow_three`: row/column sums, character correlation, and
  quadratic/cubic conference identities.
- `FiniteField.norm_sq_toEuclideanLin_paleySeidelMatrix`,
  `FiniteField.norm_toEuclideanLin_paleySeidelMatrix_apply_le`,
  `FiniteField.norm_toEuclideanLin_paleySeidelMatrix_apply_eq_of_sum_eq_zero`,
  `FiniteField.norm_toEuclideanCLM_paleySeidelMatrix_le`,
  `FiniteField.norm_toEuclideanCLM_paleySeidelMatrix`,
  `FiniteField.norm_toContinuousLinearMap_toEuclideanLin_paleySeidelMatrix`,
  `FiniteField.l2_opNorm_paleySeidelMatrix`: exact Euclidean norm identity and spectral operator
  norm $\sqrt{|F|}$.
- `FiniteField.paleySeidelMatrix_zmod_five_mul_self`,
  `FiniteField.norm_toEuclideanCLM_paleySeidelMatrix_zmod_five`,
  `FiniteField.not_isSymm_paleySeidelMatrix_zmod_three`,
  `FiniteField.norm_toEuclideanCLM_paleySeidelMatrix_zmod_three`,
  `FiniteField.paleySeidelMatrix_zmod_two_mulVec_one_ne_zero`,
  `FiniteField.norm_toEuclideanCLM_paleySeidelMatrix_zmod_two`: concrete witnesses on `ZMod 5`,
  `ZMod 3`, and `ZMod 2`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace FiniteField

/-! ### 1. Definition, Symmetry, and Seidel Adjacency Structure -/

section Definition

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- The **Paley Seidel matrix** on a finite field `F`: the real matrix indexed by `F` with entries
`C x y = -(quadraticChar F (x - y) : ℝ)`. When `Fintype.card F % 4 = 1`, it coincides with the
Seidel adjacency matrix `J - I - 2 A` of `FiniteField.paleyGraph F hF`. -/
noncomputable def paleySeidelMatrix : Matrix F F ℝ :=
  Matrix.of fun x y ↦ -(quadraticChar F (x - y) : ℝ)

/-- Definitional expansion of `FiniteField.paleySeidelMatrix`. -/
theorem paleySeidelMatrix_def :
    paleySeidelMatrix F = Matrix.of fun x y ↦ -(quadraticChar F (x - y) : ℝ) := rfl

/-- Entrywise evaluation of `FiniteField.paleySeidelMatrix`. -/
@[simp, grind =]
theorem paleySeidelMatrix_apply (x y : F) :
    paleySeidelMatrix F x y = -(quadraticChar F (x - y) : ℝ) := rfl

/-- Every diagonal entry of `FiniteField.paleySeidelMatrix` is zero. -/
theorem paleySeidelMatrix_diag (x : F) : paleySeidelMatrix F x x = 0 := by
  simp

/-- Any ring isomorphism `e : F ≃+* E` between finite fields preserves the entries of
`FiniteField.paleySeidelMatrix`. -/
theorem paleySeidelMatrix_ringEquiv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (e : F ≃+* E) (x y : F) :
    paleySeidelMatrix E (e x) (e y) = paleySeidelMatrix F x y := by
  rw [paleySeidelMatrix_apply, paleySeidelMatrix_apply, ← map_sub, quadraticChar_ringEquiv]

private lemma quadraticChar_neg_one_of_card_mod_four_eq_one (hF : Fintype.card F % 4 = 1) :
    quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (isSquare_neg_one_iff.mpr (by omega))

/-- When `Fintype.card F % 4 = 1`, `FiniteField.paleySeidelMatrix F` is symmetric. -/
theorem isSymm_paleySeidelMatrix (hF : Fintype.card F % 4 = 1) :
    (paleySeidelMatrix F).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, paleySeidelMatrix_apply, paleySeidelMatrix_apply,
    show y - x = (-1 : F) * (x - y) by ring, map_mul,
    quadraticChar_neg_one_of_card_mod_four_eq_one hF, one_mul]

/-- When `Fintype.card F % 4 = 1`, `FiniteField.paleySeidelMatrix F` is Hermitian. -/
theorem isHermitian_paleySeidelMatrix (hF : Fintype.card F % 4 = 1) :
    (paleySeidelMatrix F).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_paleySeidelMatrix hF

/-- When `Fintype.card F % 4 = 3`, `FiniteField.paleySeidelMatrix F` is skew-symmetric:
`Cᵀ = -C`. -/
theorem paleySeidelMatrix_transpose_of_card_mod_four_eq_three (hF : Fintype.card F % 4 = 3) :
    (paleySeidelMatrix F)ᵀ = -paleySeidelMatrix F := by
  ext x y
  rw [Matrix.transpose_apply, Matrix.neg_apply, paleySeidelMatrix_apply, paleySeidelMatrix_apply,
    show y - x = (-1 : F) * (x - y) by ring, map_mul,
    quadraticChar_neg_one_of_card_mod_four_eq_three hF, neg_one_mul, Int.cast_neg, neg_neg]

/-- On adjacent vertices of `FiniteField.paleyGraph F hF`, `paleySeidelMatrix F` takes the value
`-1`. -/
theorem paleySeidelMatrix_eq_neg_one_of_adj (hF : Fintype.card F % 4 = 1) {x y : F}
    (hadj : (paleyGraph F hF).Adj x y) :
    paleySeidelMatrix F x y = -1 := by
  rw [paleySeidelMatrix_apply, (paleyGraph_adj_iff_quadraticChar_eq_one hF).mp hadj, Int.cast_one]

/-- On distinct non-adjacent vertices of `FiniteField.paleyGraph F hF`, `paleySeidelMatrix F`
takes the value `1`. -/
theorem paleySeidelMatrix_eq_one_of_ne_not_adj (hF : Fintype.card F % 4 = 1) {x y : F}
    (hne : x ≠ y) (hnadj : ¬ (paleyGraph F hF).Adj x y) :
    paleySeidelMatrix F x y = 1 := by
  have hcompl : (paleyGraph F hF)ᶜ.Adj x y := ⟨hne, hnadj⟩
  rw [paleySeidelMatrix_apply, (paleyGraph_compl_adj_iff_quadraticChar_eq_neg_one hF).mp hcompl,
    Int.cast_neg, Int.cast_one, neg_neg]

/-- Piecewise evaluation of `FiniteField.paleySeidelMatrix F` in terms of `paleyGraph F hF`:
`0` on the diagonal, `-1` on edges, and `1` on distinct non-edges. -/
theorem paleySeidelMatrix_eq_ite (hF : Fintype.card F % 4 = 1) (x y : F)
    [Decidable ((paleyGraph F hF).Adj x y)] :
    paleySeidelMatrix F x y = if x = y then 0 else if (paleyGraph F hF).Adj x y then -1 else 1 := by
  split_ifs with hxy hadj
  · subst hxy; exact paleySeidelMatrix_diag x
  · exact paleySeidelMatrix_eq_neg_one_of_adj hF hadj
  · exact paleySeidelMatrix_eq_one_of_ne_not_adj hF hxy hadj

/-- Identification of `FiniteField.paleySeidelMatrix F` with the Seidel adjacency matrix
`J - I - 2 • A` of `FiniteField.paleyGraph F hF`. -/
theorem paleySeidelMatrix_eq_sub_adjMatrix (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] :
    paleySeidelMatrix F =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1 - (2 : ℝ) • (paleyGraph F hF).adjMatrix ℝ := by
  ext x y
  rw [paleySeidelMatrix_eq_ite hF x y, Matrix.sub_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp
  · by_cases hadj : (paleyGraph F hF).Adj x y
    · simp only [hxy, hadj, ite_false, ite_true]
      ring
    · simp only [hxy, hadj, ite_false]
      ring

end Definition

/-! ### 2. Row Sums, Character Correlation, and Conference Identities -/

section ConferenceIdentities

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Every row sum of `FiniteField.paleySeidelMatrix F` vanishes in odd characteristic. -/
theorem sum_paleySeidelMatrix_row (hF : ringChar F ≠ 2) (x : F) :
    ∑ y : F, paleySeidelMatrix F x y = 0 := by
  simp_rw [paleySeidelMatrix_apply]
  have hsum : ∑ y : F, quadraticChar F (x - y) = ∑ u : F, quadraticChar F u :=
    Equiv.sum_comp (Equiv.subLeft x) (fun u : F ↦ quadraticChar F u)
  rw [Finset.sum_neg_distrib, ← Int.cast_sum, hsum, quadraticChar_sum_zero hF, Int.cast_zero,
    neg_zero]

/-- Every column sum of `FiniteField.paleySeidelMatrix F` vanishes in odd characteristic. -/
theorem sum_paleySeidelMatrix_col (hF : ringChar F ≠ 2) (y : F) :
    ∑ x : F, paleySeidelMatrix F x y = 0 := by
  simp_rw [paleySeidelMatrix_apply]
  have hsum : ∑ x : F, quadraticChar F (x - y) = ∑ u : F, quadraticChar F u :=
    Equiv.sum_comp (Equiv.subRight y) (fun u : F ↦ quadraticChar F u)
  rw [Finset.sum_neg_distrib, ← Int.cast_sum, hsum, quadraticChar_sum_zero hF, Int.cast_zero,
    neg_zero]

/-- The all-ones vector lies in the right kernel of `FiniteField.paleySeidelMatrix F` in odd
characteristic: `C *ᵥ 1 = 0`. -/
theorem paleySeidelMatrix_mulVec_one (hF : ringChar F ≠ 2) :
    (paleySeidelMatrix F).mulVec (fun _ ↦ 1) = 0 := by
  ext x
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  exact sum_paleySeidelMatrix_row hF x

/-- The all-ones vector lies in the left kernel of `FiniteField.paleySeidelMatrix F` in odd
characteristic: `1 ᵥ* C = 0`. -/
theorem one_vecMul_paleySeidelMatrix (hF : ringChar F ≠ 2) :
    (fun _ ↦ 1) ᵥ* paleySeidelMatrix F = 0 := by
  ext y
  simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply]
  exact sum_paleySeidelMatrix_col hF y

/-- Right multiplication of `FiniteField.paleySeidelMatrix F` by the all-ones matrix vanishes in
odd characteristic: `C * J = 0`. -/
theorem paleySeidelMatrix_mul_of_one (hF : ringChar F ≠ 2) :
    paleySeidelMatrix F * Matrix.of (fun _ _ ↦ (1 : ℝ)) = 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.zero_apply]
  exact sum_paleySeidelMatrix_row hF x

/-- Left multiplication of `FiniteField.paleySeidelMatrix F` by the all-ones matrix vanishes in
odd characteristic: `J * C = 0`. -/
theorem of_one_mul_paleySeidelMatrix (hF : ringChar F ≠ 2) :
    Matrix.of (fun _ _ ↦ (1 : ℝ)) * paleySeidelMatrix F = 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply]
  exact sum_paleySeidelMatrix_col hF y

/-- Off-diagonal quadratic-character correlation over any finite field `F` of odd characteristic:
for `x ≠ y`, `∑ z : F, (quadraticChar F (x - z) : ℝ) * (quadraticChar F (y - z) : ℝ) = -1`. -/
theorem sum_quadraticChar_sub_mul_sub (hF : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    ∑ z : F, (quadraticChar F (x - z) : ℝ) * (quadraticChar F (y - z) : ℝ) = -1 := by
  have hint : ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) = -1 := by
    have hcomp :
        ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) =
          ∑ u : F, quadraticChar F (u * (1 * u + (y - x))) := by
      rw [← Equiv.sum_comp (Equiv.subLeft x) (fun u : F ↦ quadraticChar F (u * (1 * u + (y - x))))]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Equiv.subLeft_apply, ← map_mul]
      congr 1
      ring
    rw [hcomp, sum_quadraticChar_mul_linear_of_ne_zero hF 1 (sub_ne_zero.mpr hxy.symm), map_one]
  exact_mod_cast hint

/-- Odd-characteristic Gram identity for `FiniteField.paleySeidelMatrix`:
`Cᵀ * C = |F| • I - J` whenever `ringChar F ≠ 2`. -/
theorem paleySeidelMatrix_transpose_mul_self (hF : ringChar F ≠ 2) :
    (paleySeidelMatrix F)ᵀ * paleySeidelMatrix F =
      (Fintype.card F : ℝ) • (1 : Matrix F F ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul]
  have hsum :
      ∑ z : F, (paleySeidelMatrix F)ᵀ x z * paleySeidelMatrix F z y =
        ∑ z : F, (quadraticChar F (x - z) : ℝ) * (quadraticChar F (y - z) : ℝ) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Matrix.transpose_apply, paleySeidelMatrix_apply, paleySeidelMatrix_apply, neg_mul_neg,
      show z - x = (-1 : F) * (x - z) by ring, show z - y = (-1 : F) * (y - z) by ring,
      map_mul, map_mul, Int.cast_mul, Int.cast_mul]
    have hsq : (quadraticChar F (-1) : ℝ) * (quadraticChar F (-1) : ℝ) = 1 := by
      have h1 : quadraticChar F (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
      rw [sq] at h1
      exact_mod_cast h1
    calc
      (quadraticChar F (-1) : ℝ) * (quadraticChar F (x - z) : ℝ) *
          ((quadraticChar F (-1) : ℝ) * (quadraticChar F (y - z) : ℝ))
        = ((quadraticChar F (-1) : ℝ) * (quadraticChar F (-1) : ℝ)) *
            ((quadraticChar F (x - z) : ℝ) * (quadraticChar F (y - z) : ℝ)) := by ring
      _ = (quadraticChar F (x - z) : ℝ) * (quadraticChar F (y - z) : ℝ) := by rw [hsq, one_mul]
  rw [hsum]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true, mul_one]
    have hint : ∑ z : F, quadraticChar F (x - z) * quadraticChar F (x - z) =
        (Fintype.card F : ℤ) - 1 := by
      have hcomp :
          ∑ z : F, quadraticChar F (x - z) * quadraticChar F (x - z) =
            ∑ u : F, quadraticChar F (u * (1 * u)) := by
        rw [← Equiv.sum_comp (Equiv.subLeft x) (fun u : F ↦ quadraticChar F (u * (1 * u)))]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Equiv.subLeft_apply, one_mul, map_mul]
      rw [hcomp, sum_quadraticChar_mul_self_mul 1, map_one, mul_one]
    exact_mod_cast hint
  · simp only [hxy, ite_false, mul_zero, zero_sub]
    exact sum_quadraticChar_sub_mul_sub hF hxy

/-- **Paley Seidel quadratic identity**: for any finite field `F` with `Fintype.card F % 4 = 1`,
`C * C = |F| • I - J`. -/
theorem paleySeidelMatrix_mul_self (hF : Fintype.card F % 4 = 1) :
    paleySeidelMatrix F * paleySeidelMatrix F =
      (Fintype.card F : ℝ) • (1 : Matrix F F ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  simpa only [(isSymm_paleySeidelMatrix hF).eq] using paleySeidelMatrix_transpose_mul_self hodd

/-- Skew-symmetric quadratic identity: for any finite field `F` with `Fintype.card F % 4 = 3`,
`C * C = J - |F| • I`. -/
theorem paleySeidelMatrix_mul_self_of_card_mod_four_eq_three (hF : Fintype.card F % 4 = 3) :
    paleySeidelMatrix F * paleySeidelMatrix F =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) - (Fintype.card F : ℝ) • (1 : Matrix F F ℝ) := by
  have hodd : ringChar F ≠ 2 := by
    intro h2
    have heven : Fintype.card F % 2 = 0 := even_card_of_char_two h2
    omega
  have hgram := paleySeidelMatrix_transpose_mul_self hodd
  rw [paleySeidelMatrix_transpose_of_card_mod_four_eq_three hF, neg_mul] at hgram
  have hneg := congrArg Neg.neg hgram
  simpa only [neg_neg, neg_sub] using hneg

/-- Cubic minimal-polynomial identity for `FiniteField.paleySeidelMatrix` when
`Fintype.card F % 4 = 1`: `C ^ 3 = |F| • C`. -/
theorem paleySeidelMatrix_pow_three (hF : Fintype.card F % 4 = 1) :
    paleySeidelMatrix F ^ 3 = (Fintype.card F : ℝ) • paleySeidelMatrix F := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  calc
    paleySeidelMatrix F ^ 3
      = paleySeidelMatrix F * (paleySeidelMatrix F * paleySeidelMatrix F) := by
          rw [pow_succ, pow_two, Matrix.mul_assoc]
    _ = paleySeidelMatrix F *
          ((Fintype.card F : ℝ) • (1 : Matrix F F ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
          rw [paleySeidelMatrix_mul_self hF]
    _ = (Fintype.card F : ℝ) • paleySeidelMatrix F -
          paleySeidelMatrix F * Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    _ = (Fintype.card F : ℝ) • paleySeidelMatrix F := by
          rw [paleySeidelMatrix_mul_of_one hodd, sub_zero]

end ConferenceIdentities

/-! ### 3. Spectral Norm `‖C‖ = √q` -/

section SpectralNorm

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Exact Euclidean norm-squared formula for the action of `FiniteField.paleySeidelMatrix F` in
odd characteristic: `‖C x‖² = |F| * ‖x‖² - (∑ y, x y)²`. -/
theorem norm_sq_toEuclideanLin_paleySeidelMatrix (hF : ringChar F ≠ 2)
    (x : EuclideanSpace ℝ F) :
    ‖Matrix.toEuclideanLin (paleySeidelMatrix F) x‖ ^ 2 =
      (Fintype.card F : ℝ) * ‖x‖ ^ 2 - (∑ y : F, x.ofLp y) ^ 2 := by
  let C : Matrix F F ℝ := paleySeidelMatrix F
  let T := Matrix.toEuclideanCLM (n := F) (𝕜 := ℝ)
  have hinner : ⟪T C x, T C x⟫ = ⟪x, T (Cᵀ * C) x⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star T, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul T]
    rfl
  rw [← real_inner_self_eq_norm_sq]
  change ⟪T C x, T C x⟫ = _
  rw [hinner, paleySeidelMatrix_transpose_mul_self hF, Matrix.inner_toEuclideanCLM,
    Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]
  have hxx : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hJx : x.ofLp ⬝ᵥ (Matrix.of (fun _ _ ↦ (1 : ℝ)) *ᵥ x.ofLp) = (∑ y : F, x.ofLp y) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
  rw [hxx, hJx]

/-- Pointwise Euclidean operator bound for `FiniteField.paleySeidelMatrix F` in odd
characteristic: `‖C x‖ ≤ √|F| * ‖x‖`. -/
theorem norm_toEuclideanLin_paleySeidelMatrix_apply_le (hF : ringChar F ≠ 2)
    (x : EuclideanSpace ℝ F) :
    ‖Matrix.toEuclideanLin (paleySeidelMatrix F) x‖ ≤ Real.sqrt (Fintype.card F) * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_toEuclideanLin_paleySeidelMatrix hF x, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg (Fintype.card F))]
  linarith [sq_nonneg (∑ y : F, x.ofLp y)]

/-- On any mean-zero vector `x` (`∑ y, x y = 0`), `FiniteField.paleySeidelMatrix F` scales the
Euclidean norm by exactly `√|F|`. -/
theorem norm_toEuclideanLin_paleySeidelMatrix_apply_eq_of_sum_eq_zero (hF : ringChar F ≠ 2)
    {x : EuclideanSpace ℝ F} (hx : ∑ y : F, x.ofLp y = 0) :
    ‖Matrix.toEuclideanLin (paleySeidelMatrix F) x‖ = Real.sqrt (Fintype.card F) * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_toEuclideanLin_paleySeidelMatrix hF x, hx, zero_pow two_ne_zero, sub_zero, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg (Fintype.card F))]

/-- Upper bound on the Euclidean operator norm of `FiniteField.paleySeidelMatrix F` in odd
characteristic: `‖toEuclideanCLM (paleySeidelMatrix F)‖ ≤ √|F|`. -/
theorem norm_toEuclideanCLM_paleySeidelMatrix_le (hF : ringChar F ≠ 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix F)‖ ≤ Real.sqrt (Fintype.card F) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦
    norm_toEuclideanLin_paleySeidelMatrix_apply_le hF x

/-- Exact Euclidean operator norm of `FiniteField.paleySeidelMatrix F` in odd characteristic:
`‖toEuclideanCLM (paleySeidelMatrix F)‖ = √|F|`, attained on `e_a - e_b` for any `a ≠ b`. -/
theorem norm_toEuclideanCLM_paleySeidelMatrix (hF : ringChar F ≠ 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix F)‖ = Real.sqrt (Fintype.card F) := by
  refine le_antisymm (norm_toEuclideanCLM_paleySeidelMatrix_le hF) ?_
  let v : EuclideanSpace ℝ F :=
    EuclideanSpace.single (1 : F) (1 : ℝ) - EuclideanSpace.single (0 : F) (1 : ℝ)
  have hv_sum : ∑ y : F, v.ofLp y = 0 := by
    simp only [v, WithLp.ofLp_sub, Pi.sub_apply, Finset.sum_sub_distrib, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ y : F, ‖v.ofLp y‖ ^ 2 = (if y = 1 then (1 : ℝ) else 0) +
        (if y = 0 then (1 : ℝ) else 0) := fun y ↦ by
      simp only [v, WithLp.ofLp_sub, Pi.sub_apply, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply]
      by_cases hy1 : y = 1
      · subst hy1; simp [one_ne_zero]
      · by_cases hy0 : y = 0
        · subst hy0; simp [zero_ne_one]
        · simp [hy1, hy0]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hv_pos : 0 < ‖v‖ := by
    by_contra! hle
    have hv0 : ‖v‖ = 0 := le_antisymm hle (norm_nonneg v)
    rw [hv0] at hv_norm_sq
    norm_num at hv_norm_sq
  have hact : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix F) v‖ =
      Real.sqrt (Fintype.card F) * ‖v‖ :=
    norm_toEuclideanLin_paleySeidelMatrix_apply_eq_of_sum_eq_zero hF hv_sum
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix F)).le_opNorm v
  rw [hact] at hle
  exact le_of_mul_le_mul_right hle hv_pos

/-- Exact operator norm of `(Matrix.toEuclideanLin (paleySeidelMatrix F)).toContinuousLinearMap`
in odd characteristic. -/
theorem norm_toContinuousLinearMap_toEuclideanLin_paleySeidelMatrix (hF : ringChar F ≠ 2) :
    ‖(Matrix.toEuclideanLin (paleySeidelMatrix F)).toContinuousLinearMap‖ =
      Real.sqrt (Fintype.card F) :=
  norm_toEuclideanCLM_paleySeidelMatrix hF

open scoped Matrix.Norms.L2Operator in
/-- Exact `ℓ²` operator norm of `FiniteField.paleySeidelMatrix F` in `Matrix.Norms.L2Operator`
scope in odd characteristic: `‖paleySeidelMatrix F‖ = √|F|`. -/
theorem l2_opNorm_paleySeidelMatrix (hF : ringChar F ≠ 2) :
    ‖paleySeidelMatrix F‖ = Real.sqrt (Fintype.card F) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact norm_toEuclideanCLM_paleySeidelMatrix hF

end SpectralNorm

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `ZMod 5`: the Paley Seidel matrix satisfies
`C * C = 5 • I - J`. -/
theorem paleySeidelMatrix_zmod_five_mul_self :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    paleySeidelMatrix (ZMod 5) * paleySeidelMatrix (ZMod 5) =
      (5 : ℝ) • (1 : Matrix (ZMod 5) (ZMod 5) ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  simpa only [ZMod.card, Nat.cast_ofNat] using
    paleySeidelMatrix_mul_self (F := ZMod 5) (by simp)

/-- Concrete `[Nontrivial]` witness on `ZMod 5`: the Paley Seidel matrix has Euclidean operator
norm `√5`. -/
theorem norm_toEuclideanCLM_paleySeidelMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix (ZMod 5))‖ = Real.sqrt 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hodd : ringChar (ZMod 5) ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one (by simp)
  simpa only [ZMod.card, Nat.cast_ofNat] using
    norm_toEuclideanCLM_paleySeidelMatrix (F := ZMod 5) hodd

/-- Sharpness witness on `ZMod 3` (`|F| ≡ 3 (mod 4)`): `paleySeidelMatrix (ZMod 3)` is not
symmetric (it is skew-symmetric). -/
theorem not_isSymm_paleySeidelMatrix_zmod_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ¬ (paleySeidelMatrix (ZMod 3)).IsSymm := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  intro hsymm
  have h10 : (paleySeidelMatrix (ZMod 3))ᵀ 0 1 = paleySeidelMatrix (ZMod 3) 0 1 :=
    congrArg (fun M : Matrix (ZMod 3) (ZMod 3) ℝ ↦ M 0 1) hsymm
  rw [Matrix.transpose_apply, paleySeidelMatrix_apply, paleySeidelMatrix_apply] at h10
  have hq1 : quadraticChar (ZMod 3) ((1 : ZMod 3) - 0) = 1 := by
    rw [sub_zero, map_one]
  have hq2 : quadraticChar (ZMod 3) ((0 : ZMod 3) - 1) = -1 := by
    rw [zero_sub]
    exact quadraticChar_neg_one_of_card_mod_four_eq_three (by simp)
  rw [hq1, hq2] at h10
  norm_num at h10

/-- Concrete witness on `ZMod 3`: even when `|F| ≡ 3 (mod 4)` (skew-symmetric case), the Euclidean
operator norm of `paleySeidelMatrix (ZMod 3)` equals `√3`. -/
theorem norm_toEuclideanCLM_paleySeidelMatrix_zmod_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix (ZMod 3))‖ = Real.sqrt 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  simpa only [ZMod.card, Nat.cast_ofNat] using
    norm_toEuclideanCLM_paleySeidelMatrix (F := ZMod 3) hodd

private lemma sum_zmod_two (f : ZMod 2 → ℝ) : ∑ y : ZMod 2, f y = f 0 + f 1 :=
  Fintype.sum_eq_add (0 : ZMod 2) (1 : ZMod 2) zero_ne_one fun a ⟨ha0, ha1⟩ ↦ by
    fin_cases a
    · exact (ha0 rfl).elim
    · exact (ha1 rfl).elim

/-- Sharpness witness in characteristic `2` (`ZMod 2`): the row sums of `paleySeidelMatrix (ZMod 2)`
do not vanish. -/
theorem paleySeidelMatrix_zmod_two_mulVec_one_ne_zero :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (paleySeidelMatrix (ZMod 2)).mulVec (fun _ ↦ 1) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  intro h0
  have hzero := congrFun h0 (0 : ZMod 2)
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, paleySeidelMatrix_apply] at hzero
  rw [sum_zmod_two] at hzero
  have hq : quadraticChar (ZMod 2) ((0 : ZMod 2) - 1) = 1 := by
    rw [show (0 : ZMod 2) - 1 = 1 by rfl, map_one]
  rw [sub_self, quadraticChar_zero, hq] at hzero
  norm_num at hzero

/-- Sharpness witness in characteristic `2` (`ZMod 2`): `paleySeidelMatrix (ZMod 2)` has Euclidean
operator norm `1 ≠ √2`. -/
theorem norm_toEuclideanCLM_paleySeidelMatrix_zmod_two :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix (ZMod 2))‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix (ZMod 2))‖ ≠ Real.sqrt 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hisom : ∀ x : EuclideanSpace ℝ (ZMod 2),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix (ZMod 2)) x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hq1 : quadraticChar (ZMod 2) ((0 : ZMod 2) - 1) = 1 := by
      rw [show (0 : ZMod 2) - 1 = 1 by rfl, map_one]
    have hq2 : quadraticChar (ZMod 2) ((1 : ZMod 2) - 0) = 1 := by
      rw [sub_zero, map_one]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, paleySeidelMatrix_apply]
    rw [sum_zmod_two, sum_zmod_two, sum_zmod_two, sum_zmod_two]
    simp only [sub_self, quadraticChar_zero, hq1, hq2, Int.cast_zero, Int.cast_one, neg_zero,
      zero_mul, zero_add, add_zero, neg_one_mul, norm_neg]
    ring
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix (ZMod 2))‖ = 1 := by
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [hisom, one_mul]) ?_
    let e : EuclideanSpace ℝ (ZMod 2) := EuclideanSpace.single (0 : ZMod 2) (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (paleySeidelMatrix (ZMod 2))).le_opNorm e
    simpa only [hisom, he, mul_one] using hle
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  intro hsq
  have h2 : (1 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) hsq
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
  norm_num at h2

end Witnesses

end FiniteField
