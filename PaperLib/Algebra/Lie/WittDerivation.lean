/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# The Witt Derivation Lie Algebras $U_1$ and $W_1$

This module develops the concrete derivation Lie algebras of univariate Laurent polynomials
`Derivation R (LaurentPolynomial R) (LaurentPolynomial R)` ($U_1$) and univariate polynomials
`Derivation R (Polynomial R) (Polynomial R)` ($W_1$) over an arbitrary commutative ring `R`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Laurent polynomial derivations $U_1(R)$**:
   - The standard coordinate derivative `d/dt` (`Derivation.laurentDeriv`) on `R[T;T⁻¹]`,
     characterizing every `R`-derivation `D` as `D (T 1) • d/dt` and giving an `R`-linear
     equivalence `Derivation R R[T;T⁻¹] R[T;T⁻¹] ≃ₗ[R] R[T;T⁻¹]`.
   - The Witt basis `e_n = T (n + 1) • d/dt` (`n : ℤ`) with bracket
     `⁅e_i, e_j⁆ = (j - i) • e_{i + j}` and internal `GradedLieAlgebra` `ℤ`-grading of rank `1`
     over any field `K` (full support `ℤ`).
2. **Polynomial derivations $W_1(R)$**:
   - Every `R`-derivation `D` of `R[X]` is `D X • d/dX`
     (`Derivation R R[X] R[X] ≃ₗ[R] R[X]`).
   - The Witt basis `f_n = X^(n + 1) • d/dX` (`n ≥ -1`, `0` for `n ≤ -2`) with Witt bracket and
     internal `ℤ`-grading supported on `{i : ℤ | -1 ≤ i}` of rank `≤ 1` over any field `K`.
   - Canonical injective graded Lie embedding
     `Derivation.polyToLaurentDerHom : Derivation R R[X] R[X] →ₗ⁅R⁆ Derivation R R[T;T⁻¹] R[T;T⁻¹]`.

## Main definitions

* `Derivation.laurentDeriv`, `Derivation.laurentDerivLinear`, `Derivation.laurentDerivEquiv`:
  coordinate derivative on `R[T;T⁻¹]` and evaluation isomorphism at `T 1`.
* `Derivation.wittGen`, `Derivation.wittBasis`, `Derivation.wittGrading`,
  `Derivation.instGradedLieAlgebraWittGrading`: Witt basis and internal `ℤ`-grading on $U_1(R)$.
* `Derivation.polyDeriv`, `Derivation.polyDerivEquiv`: coordinate derivative on `R[X]` and
  evaluation isomorphism at `X`.
* `Derivation.polyWittGen`, `Derivation.polyWittGrading`,
  `Derivation.instGradedLieAlgebraPolyWittGrading`: Witt generators and internal `ℤ`-grading on
  $W_1(R)$.
* `Derivation.polyToLaurentDerHom`: canonical graded Lie embedding $W_1(R) \hookrightarrow U_1(R)$.

## Main results

* `Derivation.laurentDeriv_T`, `Derivation.laurentDeriv_T_one`, `Derivation.eq_smul_laurentDeriv`,
  `Derivation.lie_wittGen`, `Derivation.wittBasis_apply`, `Derivation.wittGen_ne_zero`,
  `Derivation.isInternal_wittGrading`, `Derivation.rank_wittGrading_eq_one`,
  `Derivation.wittGrading_ne_bot`.
* `Derivation.polyDeriv_apply`, `Derivation.eq_smul_polyDeriv`, `Derivation.lie_polyWittGen`,
  `Derivation.polyWittGen_ne_zero`, `Derivation.polyWittGrading_ne_bot_iff`,
  `Derivation.isInternal_polyWittGrading`, `Derivation.rank_polyWittGrading_le_one`.
* `Derivation.polyToLaurentDerHom_polyWittGen`, `Derivation.polyToLaurentDerHom_mem_wittGrading`,
  `Derivation.polyToLaurentDerHom_injective`.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge University Press, Cambridge,
  1990, `doi:10.1017/cbo9780511626234`.
* V. G. Kac, *Simple irreducible graded Lie algebras of finite growth*, Mathematics of the
  USSR-Izvestiya **2** (1968), no. 6, 1271–1311, `doi:10.1070/im1968v002n06abeh000729`.
* R. K. Amayo and I. Stewart, *Infinite-dimensional Lie algebras*, Noordhoff International
  Publishing, Leyden, 1974, `doi:10.1007/978-94-010-2305-4`.
-/

public section

open scoped LaurentPolynomial Polynomial DirectSum

namespace Derivation

/-! ### 1. Derivations of `LaurentPolynomial R` ($U_1$) -/

section LaurentDeriv

variable (R : Type*) [CommRing R]

/-- The standard coordinate derivation `d/dt` on `R[T;T⁻¹]`. -/
@[expose]
noncomputable def laurentDeriv : Derivation R R[T;T⁻¹] R[T;T⁻¹] :=
  LaurentPolynomial.derivative' R

/-- The `R`-linear coordinate derivative `d/dt : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹]` sending
`T n ↦ (n : R) • T (n - 1)`. -/
@[expose]
noncomputable def laurentDerivLinear : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  (laurentDeriv R).toLinearMap

private theorem laurent_C_mul_eq_smul (c : R) (f : R[T;T⁻¹]) :
    LaurentPolynomial.C c * f = c • f := by
  rw [LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]

/-- Evaluation of `Derivation.laurentDeriv R` on `T n`. -/
@[simp]
theorem laurentDeriv_T (n : ℤ) :
    laurentDeriv R (LaurentPolynomial.T n) = (n : R) • LaurentPolynomial.T (n - 1) := by
  simp [laurentDeriv, LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_T,
    Algebra.smul_def]

/-- Evaluation of `Derivation.laurentDeriv R` on `T 1` is `1`. -/
theorem laurentDeriv_T_one : laurentDeriv R (LaurentPolynomial.T 1) = 1 := by
  rw [laurentDeriv_T]; simp

private theorem smul_laurentDeriv_lie (p q : R[T;T⁻¹]) :
    ⁅p • laurentDeriv R, q • laurentDeriv R⁆ =
      (p * LaurentPolynomial.derivative q - LaurentPolynomial.derivative p * q) •
        laurentDeriv R := by
  ext f
  simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul, laurentDeriv,
    LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_mul]
  ring_nf

/-- Any derivation `D` of `R[T;T⁻¹]` is completely determined by `D (T 1)`:
`D = D (T 1) • laurentDeriv R`. -/
theorem eq_smul_laurentDeriv (D : Derivation R R[T;T⁻¹] R[T;T⁻¹]) :
    D = D (LaurentPolynomial.T 1) • laurentDeriv R := by
  -- Step 1: evaluate `D` on nonnegative powers `T k = (T 1) ^ k`.
  have hT_nat : ∀ k : ℕ, D (LaurentPolynomial.T (k : ℤ)) =
      (k : R) • (LaurentPolynomial.T ((k : ℤ) - 1) * D (LaurentPolynomial.T 1)) := by
    intro k
    have hpow : (LaurentPolynomial.T (k : ℤ) : R[T;T⁻¹]) = LaurentPolynomial.T 1 ^ k := by
      rw [LaurentPolynomial.T_pow, mul_one]
    rw [hpow, D.leibniz_pow]
    cases k with
    | zero => simp
    | succ m =>
      have hpow' : (LaurentPolynomial.T 1 : R[T;T⁻¹]) ^ m = LaurentPolynomial.T (m : ℤ) := by
        rw [LaurentPolynomial.T_pow, mul_one]
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [Nat.succ_sub_one, hpow', hsub, smul_eq_mul, ← Nat.cast_smul_eq_nsmul R]
  -- Step 2: evaluate `D` on `T (-1)` and nonpositive powers `T (-k) = (T (-1)) ^ k`.
  have hT_neg1 : D (LaurentPolynomial.T (-1)) =
      -(LaurentPolynomial.T (-2) * D (LaurentPolynomial.T 1)) := by
    have hprod : (LaurentPolynomial.T 1 : R[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have h0 := congrArg D hprod
    rw [D.map_one_eq_zero, D.leibniz, smul_eq_mul, smul_eq_mul] at h0
    have hsolve := eq_neg_of_add_eq_zero_left h0
    have hmul := congrArg (fun x ↦ LaurentPolynomial.T (-1) * x) hsolve
    have hinv : (LaurentPolynomial.T (-1) : R[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    rw [← mul_assoc, hinv, one_mul, mul_neg, ← mul_assoc, ← LaurentPolynomial.T_add] at hmul
    simpa [show (-1 : ℤ) + (-1 : ℤ) = -2 by omega] using hmul
  have hT_neg : ∀ k : ℕ, D (LaurentPolynomial.T (-(k : ℤ))) =
      ((-(k : ℤ) : ℤ) : R) • (LaurentPolynomial.T (-(k : ℤ) - 1) * D (LaurentPolynomial.T 1)) := by
    intro k
    have hpow : (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) = LaurentPolynomial.T (-1) ^ k := by
      rw [LaurentPolynomial.T_pow, mul_neg_one]
    rw [hpow, D.leibniz_pow]
    cases k with
    | zero => simp
    | succ m =>
      have hpow' : (LaurentPolynomial.T (-1) : R[T;T⁻¹]) ^ m =
          LaurentPolynomial.T (-(m : ℤ)) := by
        rw [LaurentPolynomial.T_pow, mul_neg_one]
      have hexp : -(m : ℤ) + -2 = -((m + 1 : ℕ) : ℤ) - 1 := by omega
      rw [Nat.succ_sub_one, hpow', hT_neg1, smul_eq_mul, mul_neg, ← mul_assoc,
        ← LaurentPolynomial.T_add, hexp, ← Nat.cast_smul_eq_nsmul R, Int.cast_neg,
        Int.cast_natCast, neg_smul, smul_neg]
  -- Step 3: extend from monomials `T n` to all Laurent polynomials by linearity.
  have hT : ∀ n : ℤ, D (LaurentPolynomial.T n) =
      (D (LaurentPolynomial.T 1) • laurentDeriv R) (LaurentPolynomial.T n) := by
    intro n
    rw [smul_apply, laurentDeriv_T, smul_eq_mul, Algebra.mul_smul_comm, mul_comm (D _)]
    cases n with
    | ofNat k => simpa using hT_nat k
    | negSucc k => exact hT_neg (k + 1)
  refine Derivation.ext fun f ↦ ?_
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a => rw [laurent_C_mul_eq_smul, map_smul, map_smul, hT n]

/-- Canonical `R`-linear equivalence `Derivation R R[T;T⁻¹] R[T;T⁻¹] ≃ₗ[R] R[T;T⁻¹]`
evaluating a derivation at `T 1`. -/
@[expose]
noncomputable def laurentDerivEquiv :
    Derivation R R[T;T⁻¹] R[T;T⁻¹] ≃ₗ[R] R[T;T⁻¹] where
  toFun D := D (LaurentPolynomial.T 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := f • laurentDeriv R
  left_inv D := (eq_smul_laurentDeriv R D).symm
  right_inv f := by simp [smul_eq_mul]

/-- The `n`-th Witt basis derivation `e_n = t^{n + 1} d/dt` in `Derivation R R[T;T⁻¹] R[T;T⁻¹]`. -/
@[expose]
noncomputable def wittGen (n : ℤ) : Derivation R R[T;T⁻¹] R[T;T⁻¹] :=
  (LaurentPolynomial.T (n + 1) : R[T;T⁻¹]) • laurentDeriv R

/-- Applying `wittGen R n` to `T k` yields `k • T (n + k)`. -/
@[simp]
theorem wittGen_apply_T (n k : ℤ) :
    wittGen R n (LaurentPolynomial.T k) = (k : R) • LaurentPolynomial.T (n + k) := by
  rw [wittGen, smul_apply, laurentDeriv_T, smul_eq_mul, Algebra.mul_smul_comm,
    ← LaurentPolynomial.T_add]
  congr 2; omega

/-- Evaluating `laurentDerivEquiv R` on `wittGen R n` yields `T (n + 1)`. -/
@[simp]
theorem laurentDerivEquiv_wittGen (n : ℤ) :
    laurentDerivEquiv R (wittGen R n) = LaurentPolynomial.T (n + 1) := by
  change (wittGen R n) (LaurentPolynomial.T 1) = LaurentPolynomial.T (n + 1)
  simp

/-- **Witt bracket identity**: `⁅e_i, e_j⁆ = (j - i) • e_{i + j}` in
`Derivation R R[T;T⁻¹] R[T;T⁻¹]`. -/
theorem lie_wittGen (i j : ℤ) :
    ⁅wittGen R i, wittGen R j⁆ = ((j - i : ℤ) : R) • wittGen R (i + j) := by
  rw [wittGen, wittGen, smul_laurentDeriv_lie, LaurentPolynomial.derivative_T,
    LaurentPolynomial.derivative_T]
  have h1 : (LaurentPolynomial.T (i + 1) : R[T;T⁻¹]) *
      (((j + 1 : ℤ) : R[T;T⁻¹]) * LaurentPolynomial.T (j + 1 - 1)) =
      ((j + 1 : ℤ) : R[T;T⁻¹]) * LaurentPolynomial.T (i + j + 1) := by
    rw [mul_left_comm, ← LaurentPolynomial.T_add]
    congr 2; omega
  have h2 : (((i + 1 : ℤ) : R[T;T⁻¹]) * LaurentPolynomial.T (i + 1 - 1)) *
      LaurentPolynomial.T (j + 1) =
      ((i + 1 : ℤ) : R[T;T⁻¹]) * LaurentPolynomial.T (i + j + 1) := by
    rw [mul_assoc, ← LaurentPolynomial.T_add]
    congr 2; omega
  rw [h1, h2, ← sub_mul,
    show ((j + 1 : ℤ) : R[T;T⁻¹]) - ((i + 1 : ℤ) : R[T;T⁻¹]) =
      LaurentPolynomial.C ((j - i : ℤ) : R) by simp [LaurentPolynomial.C_eq_algebraMap],
    laurent_C_mul_eq_smul, smul_assoc]
  rfl

/-- The Witt basis `{e_n | n ∈ ℤ}` of `Derivation R R[T;T⁻¹] R[T;T⁻¹]`. -/
@[expose]
noncomputable def wittBasis : Module.Basis ℤ R (Derivation R R[T;T⁻¹] R[T;T⁻¹]) :=
  ((AddMonoidAlgebra.basis ℤ R).reindex (Equiv.addRight (-1 : ℤ))).map (laurentDerivEquiv R).symm

/-- The `n`-th vector of `wittBasis R` is `wittGen R n`. -/
@[simp]
theorem wittBasis_apply (n : ℤ) : wittBasis R n = wittGen R n := by
  simp only [wittBasis, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.addRight_symm,
    AddMonoidAlgebra.basis_apply]
  have h1 : n + -(-1 : ℤ) = n + 1 := by omega
  change (LaurentPolynomial.T (n + -(-1 : ℤ)) : R[T;T⁻¹]) • laurentDeriv R =
    (LaurentPolynomial.T (n + 1) : R[T;T⁻¹]) • laurentDeriv R
  rw [h1]

/-- Over a nontrivial ring `R`, `wittGen R n ≠ 0`. -/
theorem wittGen_ne_zero [Nontrivial R] (n : ℤ) : wittGen R n ≠ 0 := by
  rw [← wittBasis_apply]
  exact (wittBasis R).ne_zero n

/-- The canonical `ℤ`-grading on `U₁(R) = Derivation R R[T;T⁻¹] R[T;T⁻¹]`:
the `n`-th component is the 1-dimensional `R`-span of `e_n = wittGen R n`. -/
@[expose]
noncomputable def wittGrading (n : ℤ) : Submodule R (Derivation R R[T;T⁻¹] R[T;T⁻¹]) :=
  Submodule.span R {wittGen R n}

/-- Characterization of membership in `wittGrading R n`. -/
theorem mem_wittGrading_iff {n : ℤ} {D : Derivation R R[T;T⁻¹] R[T;T⁻¹]} :
    D ∈ wittGrading R n ↔ ∃ r : R, r • wittGen R n = D :=
  Submodule.mem_span_singleton

/-- `wittGen R n` lies in `wittGrading R n`. -/
@[simp]
theorem wittGen_mem_wittGrading (n : ℤ) : wittGen R n ∈ wittGrading R n :=
  Submodule.subset_span (Set.mem_singleton _)

/-- `wittGrading R` satisfies `SetLike.GradedBracket`. -/
instance instGradedBracketWittGrading :
    SetLike.GradedBracket (wittGrading R) (wittGrading R) where
  bracket_mem := by
    intro i j x y hx hy
    obtain ⟨r, rfl⟩ := (mem_wittGrading_iff R).mp hx
    obtain ⟨s, rfl⟩ := (mem_wittGrading_iff R).mp hy
    rw [smul_lie, lie_smul, lie_wittGen, smul_smul, smul_smul, vadd_eq_add]
    exact (mem_wittGrading_iff R).mpr ⟨_, rfl⟩

/-- `wittGrading R` is an internal direct-sum decomposition of `Derivation R R[T;T⁻¹] R[T;T⁻¹]`. -/
theorem isInternal_wittGrading : DirectSum.IsInternal (wittGrading R) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · have hli := (wittBasis R).linearIndependent
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum i hi
    have hex : ∀ j : ℤ, ∃ c : R, (if j ∈ s then v j else 0) = c • wittBasis R j := by
      intro j
      by_cases hj : j ∈ s
      · obtain ⟨c, hc⟩ := (mem_wittGrading_iff R).mp (hv j hj)
        exact ⟨c, by simp [hj, hc]⟩
      · exact ⟨0, by simp [hj]⟩
    choose c hc using hex
    have hsum' : ∑ j ∈ s, c j • wittBasis R j = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simpa [hj] using (hc j).symm
    have hci : c i = 0 := (linearIndependent_iff'.mp hli) s c hsum' i hi
    have hvi : v i = c i • wittBasis R i := by simpa [hi] using hc i
    rw [hvi, hci, zero_smul]
  · apply top_unique
    rw [← (wittBasis R).span_eq, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [wittBasis_apply]
    exact le_iSup (wittGrading R) n (wittGen_mem_wittGrading R n)

/-- Internal `GradedLieAlgebra` instance on `Derivation R R[T;T⁻¹] R[T;T⁻¹]` for `wittGrading R`. -/
noncomputable instance instGradedLieAlgebraWittGrading :
    GradedLieAlgebra (wittGrading R) where
  toGradedBracket := inferInstance
  toDecomposition := (isInternal_wittGrading R).chooseDecomposition

/-- Over a field `K`, every homogeneous component `wittGrading K n` has rank `1`. -/
theorem rank_wittGrading_eq_one (K : Type*) [Field K] (n : ℤ) :
    Module.rank K (wittGrading K n) = 1 := by
  have hli : LinearIndepOn K id ({wittGen K n} : Set _) := by
    rw [linearIndepOn_iff']
    intro s g hsub hsum i hi
    have hsi : s = {wittGen K n} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ hsub hx, fun hx ↦ hx.trans (hsub hi : i = wittGen K n).symm ▸ hi⟩
    subst hsi
    simp only [Finset.sum_singleton, id_eq, smul_eq_zero] at hsum
    rw [Finset.mem_singleton.mp hi]
    exact hsum.resolve_right (wittGen_ne_zero K n)
  rw [wittGrading, rank_span_set hli, Cardinal.mk_singleton]

/-- Over a field `K`, every homogeneous component `wittGrading K n` has rank `≤ 1`. -/
theorem rank_wittGrading_le_one (K : Type*) [Field K] (n : ℤ) :
    Module.rank K (wittGrading K n) ≤ 1 :=
  (rank_wittGrading_eq_one K n).le

/-- Over a nontrivial ring `R`, `wittGrading R n ≠ ⊥` for all `n : ℤ` (full support). -/
theorem wittGrading_ne_bot [Nontrivial R] (n : ℤ) : wittGrading R n ≠ ⊥ := by
  intro hbot
  have hmem := wittGen_mem_wittGrading R n
  rw [hbot, Submodule.mem_bot] at hmem
  exact wittGen_ne_zero R n hmem

end LaurentDeriv

/-! ### 2. Derivations of `Polynomial R` ($W_1$) -/

section PolyDeriv

variable (R : Type*) [CommRing R]

private theorem poly_C_mul_eq_smul (c : R) (f : R[X]) :
    Polynomial.C c * f = c • f := by
  rw [Polynomial.C_eq_algebraMap, Algebra.smul_def]

/-- The standard coordinate derivation `d/dX : Derivation R R[X] R[X]` given by
`Polynomial.derivative'`. -/
@[expose]
noncomputable def polyDeriv : Derivation R R[X] R[X] :=
  Polynomial.derivative'

/-- Applying `polyDeriv R` agrees with `Polynomial.derivative`. -/
@[simp]
theorem polyDeriv_apply (f : R[X]) : polyDeriv R f = Polynomial.derivative f := rfl

private theorem smul_polyDeriv_lie (p q : R[X]) :
    ⁅p • polyDeriv R, q • polyDeriv R⁆ =
      (p * Polynomial.derivative q - Polynomial.derivative p * q) • polyDeriv R := by
  ext f
  simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul, polyDeriv_apply,
    Polynomial.derivative_mul]
  ring_nf

/-- Any derivation `D` of `R[X]` satisfies `D = D Polynomial.X • polyDeriv R`. -/
theorem eq_smul_polyDeriv (D : Derivation R R[X] R[X]) :
    D = D Polynomial.X • polyDeriv R := by
  have hXpow : ∀ k : ℕ, D (Polynomial.X ^ k) =
      (D Polynomial.X • polyDeriv R) (Polynomial.X ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, D.leibniz, ih]
      simp only [smul_apply, polyDeriv_apply, Polynomial.derivative_mul,
        Polynomial.derivative_X, smul_eq_mul, mul_one]
      ring
  refine Derivation.ext fun f ↦ ?_
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, poly_C_mul_eq_smul, map_smul, map_smul, hXpow k]

/-- Canonical `R`-linear equivalence `Derivation R R[X] R[X] ≃ₗ[R] R[X]` evaluating a derivation
at `Polynomial.X`. -/
@[expose]
noncomputable def polyDerivEquiv : Derivation R R[X] R[X] ≃ₗ[R] R[X] where
  toFun D := D Polynomial.X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := f • polyDeriv R
  left_inv D := (eq_smul_polyDeriv R D).symm
  right_inv f := by simp [smul_eq_mul]

/-- The `n`-th Witt basis element `e_n = X^(n + 1) d/dX` of `W₁(R) = Derivation R R[X] R[X]`,
defined for `n : ℤ` with `n ≥ -1` (and `0` for `n ≤ -2`). -/
@[expose]
noncomputable def polyWittGen (n : ℤ) : Derivation R R[X] R[X] :=
  if -1 ≤ n then ((Polynomial.X : R[X]) ^ (n + 1).toNat) • polyDeriv R else 0

/-- For `n ≥ -1`, `polyDerivEquiv R (polyWittGen R n) = X ^ (n + 1).toNat`. -/
@[simp]
theorem polyDerivEquiv_polyWittGen_of_ge {n : ℤ} (hn : -1 ≤ n) :
    polyDerivEquiv R (polyWittGen R n) = Polynomial.X ^ (n + 1).toNat := by
  change (polyWittGen R n) Polynomial.X = Polynomial.X ^ (n + 1).toNat
  simp [polyWittGen, hn, smul_eq_mul]

/-- For `n ≤ -2`, `polyWittGen R n = 0`. -/
@[simp]
theorem polyWittGen_of_le {n : ℤ} (hn : n ≤ -2) : polyWittGen R n = 0 := by
  have hnot : ¬ (-1 ≤ n) := by omega
  simp [polyWittGen, hnot]

/-- Applying `polyWittGen R n` (for `n ≥ -1`) to `X ^ k` gives `k • X ^ (n + k)`. -/
theorem polyWittGen_apply_X_pow {n : ℤ} (hn : -1 ≤ n) (k : ℕ) :
    polyWittGen R n (Polynomial.X ^ k) =
      if k = 0 then 0 else (k : R) • Polynomial.X ^ ((n + 1).toNat + k - 1) := by
  simp only [polyWittGen, hn, ↓reduceIte, smul_apply, polyDeriv_apply,
    Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, smul_eq_mul]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [poly_C_mul_eq_smul, Algebra.mul_smul_comm, ← pow_add]
    have hexp : (n + 1).toNat + (m + 1 - 1) = (n + 1).toNat + (m + 1) - 1 := by omega
    rw [hexp]

private theorem toNat_cast_ring {k : ℤ} (hk : -1 ≤ k) : ((k + 1).toNat : R) = (k : R) + 1 := by
  have hcast : ((k + 1).toNat : ℤ) = k + 1 := Int.toNat_of_nonneg (by omega)
  have h1 := congrArg (Int.cast (R := R)) hcast
  rw [Int.cast_natCast, Int.cast_add, Int.cast_one] at h1
  exact h1

/-- **Witt bracket identity in `W₁(R)`**: for `i, j ≥ -1`,
`⁅polyWittGen R i, polyWittGen R j⁆ = (j - i) • polyWittGen R (i + j)`. -/
theorem lie_polyWittGen {i j : ℤ} (hi : -1 ≤ i) (hj : -1 ≤ j) :
    ⁅polyWittGen R i, polyWittGen R j⁆ = ((j - i : ℤ) : R) • polyWittGen R (i + j) := by
  by_cases hij : -1 ≤ i + j
  · simp only [polyWittGen, hi, hj, hij, ↓reduceIte, smul_polyDeriv_lie,
      Polynomial.derivative_X_pow]
    have hmul_r : ∀ (a b : ℕ), a ≠ 0 → (Polynomial.X : R[X]) ^ b *
        (Polynomial.C (a : R) * Polynomial.X ^ (a - 1)) =
        (a : R) • (Polynomial.X : R[X]) ^ (b + a - 1) := by
      intro a b ha
      rw [mul_left_comm, poly_C_mul_eq_smul, ← pow_add]
      congr 2; omega
    have hmul_l : ∀ (a b : ℕ), a ≠ 0 →
        (Polynomial.C (a : R) * Polynomial.X ^ (a - 1)) * (Polynomial.X : R[X]) ^ b =
        (a : R) • (Polynomial.X : R[X]) ^ (a + b - 1) := by
      intro a b ha
      rw [mul_assoc, poly_C_mul_eq_smul, ← pow_add]
      congr 2; omega
    by_cases hj0 : (j + 1).toNat = 0
    · have hj_eq : j = -1 := by omega
      subst hj_eq
      rw [hj0, pow_zero, Nat.cast_zero, map_zero, zero_mul, mul_zero, zero_sub,
        mul_one, poly_C_mul_eq_smul, neg_smul, smul_assoc, toNat_cast_ring R hi]
      have hexp : (i + 1).toNat - 1 = (i + -1 + 1).toNat := by omega
      rw [hexp, ← neg_smul]
      congr 1; push_cast; ring
    · by_cases hi0 : (i + 1).toNat = 0
      · have hi_eq : i = -1 := by omega
        subst hi_eq
        rw [hi0, pow_zero, Nat.cast_zero, map_zero, zero_mul, zero_mul, sub_zero,
          one_mul, poly_C_mul_eq_smul, smul_assoc, toNat_cast_ring R hj]
        have hexp : (j + 1).toNat - 1 = (-1 + j + 1).toNat := by omega
        rw [hexp]
        congr 1; push_cast; ring
      · rw [hmul_r _ _ hj0, hmul_l _ _ hi0]
        have hexp1 : (i + 1).toNat + (j + 1).toNat - 1 = (i + j + 1).toNat := by omega
        rw [hexp1, ← sub_smul, smul_assoc, toNat_cast_ring R hi, toNat_cast_ring R hj]
        congr 1; push_cast; ring
  · have hi_eq : i = -1 := by omega
    have hj_eq : j = -1 := by omega
    subst hi_eq; subst hj_eq
    simp

/-- The canonical `ℤ`-grading on `W₁(R) = Derivation R R[X] R[X]`:
`R ∙ polyWittGen R n` for `n ≥ -1`, and `⊥` for `n ≤ -2`. -/
@[expose]
noncomputable def polyWittGrading (n : ℤ) : Submodule R (Derivation R R[X] R[X]) :=
  Submodule.span R {polyWittGen R n}

/-- Membership in `polyWittGrading R n`. -/
theorem mem_polyWittGrading_iff {n : ℤ} {D : Derivation R R[X] R[X]} :
    D ∈ polyWittGrading R n ↔ ∃ r : R, r • polyWittGen R n = D :=
  Submodule.mem_span_singleton

/-- `polyWittGen R n` lies in `polyWittGrading R n`. -/
@[simp]
theorem polyWittGen_mem_polyWittGrading (n : ℤ) : polyWittGen R n ∈ polyWittGrading R n :=
  Submodule.subset_span (Set.mem_singleton _)

/-- For `n ≤ -2`, `polyWittGrading R n = ⊥`. -/
@[simp]
theorem polyWittGrading_eq_bot_of_le {n : ℤ} (hn : n ≤ -2) : polyWittGrading R n = ⊥ := by
  simp [polyWittGrading, polyWittGen_of_le R hn]

/-- Over a nontrivial ring `R`, `polyWittGen R n ≠ 0` whenever `-1 ≤ n`. -/
theorem polyWittGen_ne_zero [Nontrivial R] {n : ℤ} (hn : -1 ≤ n) : polyWittGen R n ≠ 0 := by
  intro h0
  have h := congrArg (polyDerivEquiv R) h0
  rw [map_zero, polyDerivEquiv_polyWittGen_of_ge R hn] at h
  exact (Polynomial.monic_X_pow (n + 1).toNat).ne_zero h

/-- Over a nontrivial ring `R`, `polyWittGrading R n ≠ ⊥` if and only if `-1 ≤ n`. -/
theorem polyWittGrading_ne_bot_iff [Nontrivial R] (n : ℤ) :
    polyWittGrading R n ≠ ⊥ ↔ -1 ≤ n := by
  constructor
  · intro hne
    by_contra hlt
    exact hne (polyWittGrading_eq_bot_of_le R (by omega))
  · intro hn hbot
    have hmem := polyWittGen_mem_polyWittGrading R n
    rw [hbot, Submodule.mem_bot] at hmem
    exact polyWittGen_ne_zero R hn hmem

/-- `polyWittGrading R` satisfies `SetLike.GradedBracket`. -/
instance instGradedBracketPolyWittGrading :
    SetLike.GradedBracket (polyWittGrading R) (polyWittGrading R) where
  bracket_mem := by
    intro i j x y hx hy
    obtain ⟨r, rfl⟩ := (mem_polyWittGrading_iff R).mp hx
    obtain ⟨s, rfl⟩ := (mem_polyWittGrading_iff R).mp hy
    by_cases hi : -1 ≤ i
    · by_cases hj : -1 ≤ j
      · rw [smul_lie, lie_smul, lie_polyWittGen R hi hj, smul_smul, smul_smul, vadd_eq_add]
        exact (mem_polyWittGrading_iff R).mpr ⟨_, rfl⟩
      · rw [polyWittGen_of_le R (n := j) (by omega), smul_zero, lie_zero]
        exact (polyWittGrading R _).zero_mem
    · rw [polyWittGen_of_le R (n := i) (by omega), smul_zero, zero_lie]
      exact (polyWittGrading R _).zero_mem

/-- `polyWittGrading R` is an internal direct-sum decomposition of `Derivation R R[X] R[X]`. -/
theorem isInternal_polyWittGrading : DirectSum.IsInternal (polyWittGrading R) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum i hi
    by_cases hi_ge : -1 ≤ i
    · obtain ⟨c, hc⟩ := (mem_polyWittGrading_iff R).mp (hv i hi)
      have hsum_poly : (∑ j ∈ s, polyDerivEquiv R (v j)) = 0 := by
        rw [← map_sum, hsum, map_zero]
      have hcoeff := congrArg (Polynomial.lcoeff R (i + 1).toNat) hsum_poly
      rw [map_sum, map_zero] at hcoeff
      have hsingle : (∑ j ∈ s, (polyDerivEquiv R (v j)).coeff (i + 1).toNat) = c := by
        rw [Finset.sum_eq_single i]
        · rw [← hc, LinearEquiv.map_smul, polyDerivEquiv_polyWittGen_of_ge R hi_ge,
            AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
        · intro j hj hne
          obtain ⟨cj, hcj⟩ := (mem_polyWittGrading_iff R).mp (hv j hj)
          rw [← hcj, LinearEquiv.map_smul]
          by_cases hj_ge : -1 ≤ j
          · rw [polyDerivEquiv_polyWittGen_of_ge R hj_ge, AddMonoidAlgebra.coeff_smul_apply,
              Polynomial.coeff_X_pow]
            have hne_nat : (i + 1).toNat ≠ (j + 1).toNat := by omega
            simp [hne_nat]
          · rw [polyWittGen_of_le R (by omega), map_zero, smul_zero, Polynomial.coeff_zero]
        · intro h; exact absurd hi h
      simp only [Polynomial.lcoeff_apply] at hcoeff
      rw [hsingle] at hcoeff
      rw [← hc, hcoeff, zero_smul]
    · have hvi := hv i hi
      rw [polyWittGrading_eq_bot_of_le R (by omega), Submodule.mem_bot] at hvi
      exact hvi
  · apply top_unique
    intro D _
    rw [← (polyDerivEquiv R).symm_apply_apply D]
    generalize polyDerivEquiv R D = p
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add]
      exact Submodule.add_mem _ hf hg
    | monomial k a =>
      have hEq : (polyDerivEquiv R).symm (Polynomial.monomial k a) =
          a • polyWittGen R ((k : ℤ) - 1) := by
        apply (polyDerivEquiv R).injective
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul,
          polyDerivEquiv_polyWittGen_of_ge R (by omega)]
        have hk : (((k : ℤ) - 1) + 1).toNat = k := by omega
        rw [hk, ← Polynomial.C_mul_X_pow_eq_monomial, poly_C_mul_eq_smul]
      rw [hEq]
      exact Submodule.smul_mem _ a
        (le_iSup (polyWittGrading R) ((k : ℤ) - 1) (polyWittGen_mem_polyWittGrading R _))

/-- Internal `GradedLieAlgebra` instance on `Derivation R R[X] R[X]` for `polyWittGrading R`. -/
noncomputable instance instGradedLieAlgebraPolyWittGrading :
    GradedLieAlgebra (polyWittGrading R) where
  toGradedBracket := inferInstance
  toDecomposition := (isInternal_polyWittGrading R).chooseDecomposition

/-- Over a field `K`, every homogeneous component `polyWittGrading K n` has rank `≤ 1`. -/
theorem rank_polyWittGrading_le_one (K : Type*) [Field K] (n : ℤ) :
    Module.rank K (polyWittGrading K n) ≤ 1 := by
  calc Module.rank K (polyWittGrading K n)
      ≤ Cardinal.mk ({polyWittGen K n} : Set _) := rank_span_le {polyWittGen K n}
    _ = 1 := Cardinal.mk_singleton _

private theorem toLaurent_smul (c : R) (f : R[X]) :
    Polynomial.toLaurent (c • f) = c • Polynomial.toLaurent f := by
  rw [← poly_C_mul_eq_smul, map_mul, Polynomial.toLaurent_C, laurent_C_mul_eq_smul]

/-- Canonical graded Lie algebra embedding `W₁(R) →ₗ⁅R⁆ U₁(R)` induced by `Polynomial.toLaurent`. -/
@[expose]
noncomputable def polyToLaurentDerHom :
    Derivation R R[X] R[X] →ₗ⁅R⁆ Derivation R R[T;T⁻¹] R[T;T⁻¹] where
  toFun D := (Polynomial.toLaurent (D Polynomial.X)) • laurentDeriv R
  map_add' D₁ D₂ := by
    change (Polynomial.toLaurent (D₁ Polynomial.X + D₂ Polynomial.X)) • laurentDeriv R = _
    rw [map_add, add_smul]
  map_smul' r D := by
    change (Polynomial.toLaurent (r • D Polynomial.X)) • laurentDeriv R = _
    rw [toLaurent_smul, smul_assoc]
    rfl
  map_lie' {D₁ D₂} := by
    have hD1 : D₁ = D₁ Polynomial.X • polyDeriv R := eq_smul_polyDeriv R D₁
    have hD2 : D₂ = D₂ Polynomial.X • polyDeriv R := eq_smul_polyDeriv R D₂
    conv_lhs => rw [hD1, hD2]
    rw [smul_polyDeriv_lie, smul_apply, polyDeriv_apply, Polynomial.derivative_X, smul_eq_mul,
      mul_one, map_sub, map_mul, map_mul, ← LaurentPolynomial.derivative_toLaurent,
      ← LaurentPolynomial.derivative_toLaurent, ← smul_laurentDeriv_lie]

/-- `polyToLaurentDerHom R` sends `polyWittGen R n` to `wittGen R n` for every `n ≥ -1`. -/
@[simp]
theorem polyToLaurentDerHom_polyWittGen {n : ℤ} (hn : -1 ≤ n) :
    polyToLaurentDerHom R (polyWittGen R n) = wittGen R n := by
  change Polynomial.toLaurent (polyWittGen R n Polynomial.X) • laurentDeriv R = wittGen R n
  have hX : polyWittGen R n Polynomial.X = Polynomial.X ^ (n + 1).toNat :=
    polyDerivEquiv_polyWittGen_of_ge R hn
  rw [hX, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one,
    Int.toNat_of_nonneg (by omega)]
  rfl

/-- `polyToLaurentDerHom R` preserves the `ℤ`-grading. -/
theorem polyToLaurentDerHom_mem_wittGrading {n : ℤ} {D : Derivation R R[X] R[X]}
    (hD : D ∈ polyWittGrading R n) : polyToLaurentDerHom R D ∈ wittGrading R n := by
  obtain ⟨r, rfl⟩ := (mem_polyWittGrading_iff R).mp hD
  have hsmul : polyToLaurentDerHom R (r • polyWittGen R n) =
      r • polyToLaurentDerHom R (polyWittGen R n) :=
    (polyToLaurentDerHom R).toLinearMap.map_smul r (polyWittGen R n)
  rw [hsmul]
  by_cases hn : -1 ≤ n
  · rw [polyToLaurentDerHom_polyWittGen R hn]
    exact (wittGrading R n).smul_mem r (wittGen_mem_wittGrading R n)
  · rw [polyWittGen_of_le R (by omega), map_zero, smul_zero]
    exact (wittGrading R n).zero_mem

/-- `polyToLaurentDerHom R` is injective. -/
theorem polyToLaurentDerHom_injective : Function.Injective (polyToLaurentDerHom R) := by
  intro D₁ D₂ h
  have h1 := congrArg (laurentDerivEquiv R) h
  simp only [polyToLaurentDerHom, laurentDerivEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, LieHom.coe_mk, smul_apply, laurentDeriv_T_one, smul_eq_mul, mul_one] at h1
  have hX : D₁ Polynomial.X = D₂ Polynomial.X := Polynomial.toLaurent_injective h1
  exact (polyDerivEquiv R).injective hX

/-! ### 3. Concrete `[Nontrivial]` witnesses over `ℚ` and `ZMod 3` -/

/-- Over `ℚ`, `⁅wittGen ℚ 0, wittGen ℚ 1⁆ = wittGen ℚ 1 ≠ 0`. -/
theorem wittGen_bracket_rat_witness :
    ⁅wittGen ℚ 0, wittGen ℚ 1⁆ = wittGen ℚ 1 ∧ ⁅wittGen ℚ 0, wittGen ℚ 1⁆ ≠ 0 := by
  have h : ⁅wittGen ℚ 0, wittGen ℚ 1⁆ = wittGen ℚ 1 := by
    rw [lie_wittGen]; norm_num
  refine ⟨h, ?_⟩
  rw [h]
  exact wittGen_ne_zero ℚ 1

/-- Over `ZMod 3`, `⁅wittGen (ZMod 3) 0, wittGen (ZMod 3) 3⁆ = 0`, illustrating characteristic-$p$
commuting homogeneous components of distinct `ℤ`-degrees. -/
theorem wittGen_bracket_zmod3_zero :
    ⁅wittGen (ZMod 3) 0, wittGen (ZMod 3) 3⁆ = 0 := by
  rw [lie_wittGen]
  have h3 : ((3 - 0 : ℤ) : ZMod 3) = 0 := by decide
  rw [h3, zero_smul]

/-- Over `ℚ`, `polyWittGrading ℚ (-2) = ⊥` while `polyWittGrading ℚ (-1) ≠ ⊥`. -/
theorem polyWittGrading_cutoff_rat_witness :
    polyWittGrading ℚ (-2) = ⊥ ∧ polyWittGrading ℚ (-1) ≠ ⊥ :=
  ⟨polyWittGrading_eq_bot_of_le ℚ le_rfl, (polyWittGrading_ne_bot_iff ℚ (-1)).mpr le_rfl⟩

end PolyDeriv

end Derivation
