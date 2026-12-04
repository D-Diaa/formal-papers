module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Algebra.MvPolynomial.PDeriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capelli Regularizers, Singular Slot Annihilation, and Siegel Theta Rapid Decay

Formalizes the archimedean Capelli and shifted central regularizing operators for the unitary dual
pair `(U(V), U(m, m))` following Kudla and Rallis (1994, Sections 5.1 and 5.2, Proposition 5.1.2
and Corollary 5.2.3) and Ichino (2001, Section 1):

1. **Siegel Degenerate Principal Series Eigenvalue Polynomials**:
   Defines the critical Siegel–Weil evaluation point `siegelWeilPoint K n m = (n - m) / 2`, the
   half-integer singular root locus `capelliRootSet K m`, the monic degree-`m` Capelli–Bernstein
   eigenvalue polynomial `capelliEigenPoly K m`, and Ichino's shifted central regularizer polynomial
   `shiftedCentralPoly K singSet χ₀`. Proves resonant vanishing on `capelliRootSet K m`, strict
   nonvanishing outside `capelliRootSet K m` (in particular for `2 * m ≤ n`, `2 * m < n`, and
   `Odd n`), and strict nonvanishing of Ichino's shifted central regularizer across complementary
   and low-rank unitary ranges (`m ≤ n` on `rankSingSet K m` and arbitrary `singSet`).
2. **Singular Rank-`< m` Orbit and Fourier-Slot Annihilation**:
   Defines algebraic and Hermitian Gram matrices (`gramMatrix`, `hermitianGram`), proves determinant
   vanishing for all configurations factoring through rank `r < m` or ambient dimension `n < m`,
   constructs the twisted exponential-polynomial Capelli differential operator `capelliDiffOp` via
   `MvPolynomial.pderiv` together with its archimedean specialization `archCapelliOp`, and proves
   both exact multiplication by `((2 * π * I) ^ m * det β) ^ d` on nonsingular Fourier slots and
   identical annihilation of every singular slot with `det β = 0`.
3. **Siegel-Domain Regularized Theta Rapid Decay and Period Recovery**:
   Introduces `ThetaOrbitalKernel m k`, decomposes `thetaTotal = thetaSing + thetaReg`, proves that
   Capelli regularization `capelliRegKernel d K` annihilates `thetaSing` identically, establishes
   polynomial rapid decay `t ^ N * ‖thetaTotal (capelliRegKernel d K) t‖ ≤ C_N` on `1 ≤ t` via
   `Real.exp` domination alongside unregularized cusp-decay failure when `zeroSlotAmp K ≠ 0`, and
   derives algebraic and Bochner-integral period recovery identities.
4. **Concrete Ground Producers**:
   Exhibits explicit `Fin 2` and `Fin 3` Hermitian slot matrices, two distinct ground orbital
   kernels (`genusTwoMixedKernel`, `genusTwoCuspKernel`), and concrete critical-point and
   three-mode Casimir period recovery evaluations at `(n, m) = (5, 2)`, `(4, 2)`, and `(4, 3)`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace RepresentationTheory.WeilRepresentation.RegularizedSlotVanish

/-! ### 1. Siegel Principal Series Eigenvalue Polynomials and Shifted Central Regularizers -/

/-- The critical Kudla–Rallis and Ichino Siegel–Weil point `s₀(n, m) = (n - m) / 2` in a
characteristic-zero field `K` associated to `dim V = n` and unitary Siegel genus `m`. -/
noncomputable def siegelWeilPoint (K : Type*) [Field K] [CharZero K] (n m : ℕ) : K :=
  ((n : K) - (m : K)) * ⅟(2 : K)

/-- Definitional formula for `siegelWeilPoint`. -/
theorem siegelWeilPoint_def (K : Type*) [Field K] [CharZero K] (n m : ℕ) :
    siegelWeilPoint K n m = ((n : K) - (m : K)) / 2 := by
  simp [siegelWeilPoint, invOf_eq_inv, div_eq_mul_inv]

/-- At equal dimension and Siegel genus `n = m`, the critical Siegel–Weil point is `0`. -/
@[scoped simp] theorem siegelWeilPoint_self (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    siegelWeilPoint K m m = 0 := by
  simp [siegelWeilPoint]

/-- The `j`-th singular Capelli half-integer root `j - m / 2` in a characteristic-zero field `K`. -/
noncomputable def capelliSingRoot (K : Type*) [Field K] [CharZero K] (m j : ℕ) : K :=
  (j : K) - (m : K) * ⅟(2 : K)

/-- Definitional formula for `capelliSingRoot`. -/
theorem capelliSingRoot_def (K : Type*) [Field K] [CharZero K] (m j : ℕ) :
    capelliSingRoot K m j = (j : K) - (m : K) / 2 := by
  simp [capelliSingRoot, invOf_eq_inv, div_eq_mul_inv]

/-- At index `j = 0`, `capelliSingRoot K m 0` equals `-(m / 2)`. -/
@[scoped simp] theorem capelliSingRoot_zero (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    capelliSingRoot K m 0 = -((m : K) / 2) := by
  simp [capelliSingRoot, invOf_eq_inv, div_eq_mul_inv]

/-- The finite set `R_m = {j - m / 2 : 0 ≤ j < m}` of singular half-integer roots of the genus-`m`
Capelli–Bernstein polynomial. -/
noncomputable def capelliRootSet (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (m : ℕ) : Finset K :=
  (Finset.range m).image (capelliSingRoot K m)

/-- Membership characterization for `capelliRootSet`. -/
theorem mem_capelliRootSet_iff {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {m : ℕ} {s : K} :
    s ∈ capelliRootSet K m ↔ ∃ j < m, capelliSingRoot K m j = s := by
  simp [capelliRootSet]

/-- The singular root locus `capelliRootSet K m` has cardinality at most `m`. -/
theorem card_capelliRootSet_le (K : Type*) [Field K] [CharZero K] [DecidableEq K] (m : ℕ) :
    (capelliRootSet K m).card ≤ m := by
  calc
    (capelliRootSet K m).card ≤ (Finset.range m).card := Finset.card_image_le
    _ = m := Finset.card_range m

/-- Exact cardinality `card (capelliRootSet K m) = m` in characteristic zero. -/
theorem card_capelliRootSet (K : Type*) [Field K] [CharZero K] [DecidableEq K] (m : ℕ) :
    (capelliRootSet K m).card = m := by
  rw [capelliRootSet, Finset.card_image_of_injective]
  · exact Finset.card_range m
  · intro a b hab
    simp only [capelliSingRoot, sub_left_inj, Nat.cast_inj] at hab
    exact hab

/-- The monic degree-`m` Capelli–Bernstein eigenvalue polynomial
`b_m(X) = ∏_{j=0}^{m-1} (X - (j - m / 2))` governing the scalar action of the Capelli operator on
the Siegel degenerate principal series `I_m(s, χ_V)`. -/
noncomputable def capelliEigenPoly (K : Type*) [Field K] [CharZero K] (m : ℕ) : K[X] :=
  ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (capelliSingRoot K m j))

/-- Descending Pochhammer representation `b_m(X) = ∏_{j=0}^{m-1} (X + (m / 2 - j))`. -/
theorem capelliEigenPoly_eq_add (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    capelliEigenPoly K m =
      ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C ((m : K) / 2 - (j : K))) := by
  unfold capelliEigenPoly
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [capelliSingRoot_def, sub_eq_add_neg, ← Polynomial.C_neg, neg_sub]

/-- At genus `m = 0`, `capelliEigenPoly K 0 = 1`. -/
@[scoped simp] theorem capelliEigenPoly_zero (K : Type*) [Field K] [CharZero K] :
    capelliEigenPoly K 0 = 1 := by
  simp [capelliEigenPoly]

/-- At genus `m = 2` in characteristic zero, `capelliEigenPoly K 2 = (X + 1) * X`. -/
theorem capelliEigenPoly_two (K : Type*) [Field K] [CharZero K] :
    capelliEigenPoly K 2 = (Polynomial.X + 1) * Polynomial.X := by
  rw [capelliEigenPoly, Finset.prod_range_succ, Finset.prod_range_one]
  simp [capelliSingRoot_def]

/-- `capelliEigenPoly K m` is monic of degree `m`. -/
theorem monic_capelliEigenPoly (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    (capelliEigenPoly K m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- Exact degree `natDegree (capelliEigenPoly K m) = m`. -/
theorem natDegree_capelliEigenPoly (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    (capelliEigenPoly K m).natDegree = m := by
  rw [capelliEigenPoly, Polynomial.natDegree_prod_of_monic]
  · simp
  · intro _ _
    exact Polynomial.monic_X_sub_C _

/-- `capelliEigenPoly K m` is nonzero as a polynomial in `K[X]`. -/
theorem capelliEigenPoly_ne_zero (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    capelliEigenPoly K m ≠ 0 :=
  (monic_capelliEigenPoly K m).ne_zero

/-- Pointwise evaluation formula `b_m(s) = ∏_{j=0}^{m-1} (s + m / 2 - j)`. -/
theorem eval_capelliEigenPoly (K : Type*) [Field K] [CharZero K] (m : ℕ) (s : K) :
    (capelliEigenPoly K m).eval s =
      ∏ j ∈ Finset.range m, (s + (m : K) / 2 - (j : K)) := by
  rw [capelliEigenPoly_eq_add, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [add_sub_assoc]

/-- Exact vanishing characterization: `b_m(s) = 0` if and only if `s ∈ capelliRootSet K m`. -/
theorem eval_capelliPoly_eq_zero_iff {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {m : ℕ} {s : K} :
    (capelliEigenPoly K m).eval s = 0 ↔ s ∈ capelliRootSet K m := by
  rw [capelliEigenPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff, mem_capelliRootSet_iff]
  constructor
  · rintro ⟨j, hj, hzero⟩
    rw [Finset.mem_range] at hj
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzero
    exact ⟨j, hj, hzero.symm⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
    simp

/-- Outside the finite half-integer locus `capelliRootSet K m`, `b_m(s)` is strictly nonzero. -/
theorem eval_capelliPoly_ne_zero {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {m : ℕ} {s : K} (hs : s ∉ capelliRootSet K m) :
    (capelliEigenPoly K m).eval s ≠ 0 := by
  intro hzero
  exact hs (eval_capelliPoly_eq_zero_iff.mp hzero)

/-- Resonant sharpness: `capelliEigenPoly K m` vanishes at every half-integer root
`capelliSingRoot K m j` for `j < m`. -/
theorem eval_capelliPoly_singRoot {K : Type*} [Field K] [CharZero K] {m j : ℕ} (hj : j < m) :
    (capelliEigenPoly K m).eval (capelliSingRoot K m j) = 0 := by
  classical
  exact eval_capelliPoly_eq_zero_iff.mpr (mem_capelliRootSet_iff.mpr ⟨j, hj, rfl⟩)

/-- Evaluation of `capelliEigenPoly K m` at `s₀ = (n - m) / 2` simplifies to
`∏_{j=0}^{m-1} (n / 2 - j)`. -/
theorem eval_capelliPoly_weilPoint (K : Type*) [Field K] [CharZero K] (n m : ℕ) :
    (capelliEigenPoly K m).eval (siegelWeilPoint K n m) =
      ∏ j ∈ Finset.range m, ((n : K) / 2 - (j : K)) := by
  rw [eval_capelliEigenPoly]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [siegelWeilPoint_def]
  ring

/-- When `2 * m ≤ n`, the critical Siegel–Weil point `s₀ = (n - m) / 2` lies outside
`capelliRootSet K m`. -/
theorem weilPoint_notMem_rootSet {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n m : ℕ} (hnm : 2 * m ≤ n) :
    siegelWeilPoint K n m ∉ capelliRootSet K m := by
  rw [mem_capelliRootSet_iff]
  rintro ⟨j, hj, hroot⟩
  rw [capelliSingRoot_def, siegelWeilPoint_def] at hroot
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hlin : (2 : K) * (j : K) - (m : K) = (n : K) - (m : K) := by
    have hmul := congrArg ((2 : K) * ·) hroot
    rw [mul_sub, mul_div_cancel₀ _ htwo, mul_div_cancel₀ _ htwo] at hmul
    exact hmul
  have hcast : ((2 * j : ℕ) : K) = (n : K) := by
    push_cast
    exact sub_left_inj.mp hlin
  have hnat : 2 * j = n := Nat.cast_injective hcast
  omega

/-- Strict nonvanishing `b_m(s₀) ≠ 0` at `s₀ = (n - m) / 2` throughout `2 * m ≤ n` (covering both
the boundary `n = 2 * m` and the convergent Weil range `2 * m < n`). -/
theorem eval_capelli_weil_ne_zero {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hnm : 2 * m ≤ n) :
    (capelliEigenPoly K m).eval (siegelWeilPoint K n m) ≠ 0 := by
  classical
  exact eval_capelliPoly_ne_zero (weilPoint_notMem_rootSet hnm)

/-- Strict nonvanishing `b_m(s₀) ≠ 0` in the Kudla–Rallis convergent Weil range `2 * m < n`. -/
theorem eval_capelli_convergent_ne {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hnm : 2 * m < n) :
    (capelliEigenPoly K m).eval (siegelWeilPoint K n m) ≠ 0 :=
  eval_capelli_weil_ne_zero (Nat.le_of_lt hnm)

/-- Strict nonvanishing `b_m(s₀) ≠ 0` for every odd Hermitian dimension `Odd n` regardless of `m`
(including odd dimensions in the complementary range `n < 2 * m`). -/
theorem eval_capelli_odd_ne_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : Odd n) (m : ℕ) :
    (capelliEigenPoly K m).eval (siegelWeilPoint K n m) ≠ 0 := by
  rw [eval_capelliPoly_weilPoint, Finset.prod_ne_zero_iff]
  intro j _ hzero
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hsub : (n : K) / 2 = (j : K) := sub_eq_zero.mp hzero
  have hcast : (n : K) = ((2 * j : ℕ) : K) := by
    calc
      (n : K) = (n : K) / 2 * 2 := (div_mul_cancel₀ (n : K) htwo).symm
      _ = (j : K) * 2 := by rw [hsub]
      _ = ((2 * j : ℕ) : K) := by
        push_cast
        ring
  have hnat : n = 2 * j := Nat.cast_injective hcast
  obtain ⟨k, hk⟩ := hn
  omega

/-- Singular principal-series parameter `s_sing(m, r) = (r - m) / 2` attached to a rank-`r`
singular Hermitian Gram orbit (`0 ≤ r < m`). -/
noncomputable def rankSingPoint (K : Type*) [Field K] [CharZero K] (m r : ℕ) : K :=
  ((r : K) - (m : K)) * ⅟(2 : K)

/-- Finite locus `{ (r - m) / 2 : 0 ≤ r < m }` of singular rank parameters for `0 ≤ r < m`. -/
noncomputable def rankSingSet (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (m : ℕ) : Finset K :=
  (Finset.range m).image (rankSingPoint K m)

/-- Membership characterization for `rankSingSet`. -/
theorem mem_rankSingSet_iff {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {m : ℕ} {s : K} :
    s ∈ rankSingSet K m ↔ ∃ r < m, rankSingPoint K m r = s := by
  simp [rankSingSet]

/-- Throughout `m ≤ n` (including Ichino's complementary range `m < n ≤ 2 * m` and `n = m`), the
critical point `s₀ = (n - m) / 2` never belongs to `rankSingSet K m`. -/
theorem weilPoint_notMem_rankSingSet {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n m : ℕ} (hmn : m ≤ n) :
    siegelWeilPoint K n m ∉ rankSingSet K m := by
  rw [mem_rankSingSet_iff]
  rintro ⟨r, hr, heq⟩
  simp only [rankSingPoint, siegelWeilPoint, invOf_eq_inv] at heq
  have htwo : ((2 : K)⁻¹ : K) ≠ 0 := inv_ne_zero two_ne_zero
  have hsub : (r : K) - (m : K) = (n : K) - (m : K) := mul_right_cancel₀ htwo heq
  have hcast : (r : K) = (n : K) := sub_left_inj.mp hsub
  have hnat : r = n := Nat.cast_injective hcast
  omega

/-- Ichino's shifted central regularizing polynomial `∏_{μ ∈ singSet \ {χ₀}} (X - μ)`, killing every
singular infinitesimal-character eigenvalue `μ ∈ singSet` distinct from the target principal-series
character `χ₀` while preserving invertibility at `χ₀`. -/
noncomputable def shiftedCentralPoly (K : Type*) [Field K] [DecidableEq K]
    (singSet : Finset K) (χ₀ : K) : K[X] :=
  ∏ μ ∈ singSet.erase χ₀, (Polynomial.X - Polynomial.C μ)

/-- `shiftedCentralPoly K singSet χ₀` is monic. -/
theorem monic_shiftedCentralPoly (K : Type*) [Field K] [DecidableEq K]
    (singSet : Finset K) (χ₀ : K) :
    (shiftedCentralPoly K singSet χ₀).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- When `χ₀ ∉ singSet`, `shiftedCentralPoly K singSet χ₀` coincides with the full unpunctured
product `∏_{μ ∈ singSet} (X - μ)`. -/
theorem shiftedPoly_of_notMem {K : Type*} [Field K] [DecidableEq K]
    {singSet : Finset K} {χ₀ : K} (hχ : χ₀ ∉ singSet) :
    shiftedCentralPoly K singSet χ₀ = ∏ μ ∈ singSet, (Polynomial.X - Polynomial.C μ) := by
  rw [shiftedCentralPoly, Finset.erase_eq_of_notMem hχ]

/-- Strict nonvanishing `(shiftedCentralPoly K singSet χ₀).eval χ₀ ≠ 0` at every target parameter
`χ₀` (including `s₀ = (n - m) / 2` across `1 ≤ n ≤ m`, `m < n ≤ 2 * m`, and `2 * m < n`). -/
theorem eval_shiftedPoly_ne_zero {K : Type*} [Field K] [DecidableEq K]
    (singSet : Finset K) (χ₀ : K) :
    (shiftedCentralPoly K singSet χ₀).eval χ₀ ≠ 0 := by
  rw [shiftedCentralPoly, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro μ hμ
  have hne : χ₀ ≠ μ := (Finset.ne_of_mem_erase hμ).symm
  simp [sub_eq_zero, hne]

/-- `shiftedCentralPoly K singSet χ₀` vanishes at every singular character `μ ∈ singSet` with
`μ ≠ χ₀`. -/
theorem eval_shiftedPoly_eq_zero {K : Type*} [Field K] [DecidableEq K]
    {singSet : Finset K} {χ₀ μ : K} (hμ : μ ∈ singSet) (hne : μ ≠ χ₀) :
    (shiftedCentralPoly K singSet χ₀).eval μ = 0 := by
  rw [shiftedCentralPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  refine ⟨μ, Finset.mem_erase.mpr ⟨hne, hμ⟩, ?_⟩
  simp

/-- On Ichino's range `m ≤ n`, `shiftedCentralPoly` over `rankSingSet K m` at `s₀ = (n - m) / 2`
requires no factor removal and acts by a strictly nonzero scalar at `s₀`. -/
theorem shiftedPoly_weil_ne_zero {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n m : ℕ} (hmn : m ≤ n) :
    shiftedCentralPoly K (rankSingSet K m) (siegelWeilPoint K n m) =
        (∏ μ ∈ rankSingSet K m, (Polynomial.X - Polynomial.C μ)) ∧
      (shiftedCentralPoly K (rankSingSet K m) (siegelWeilPoint K n m)).eval
        (siegelWeilPoint K n m) ≠ 0 :=
  ⟨shiftedPoly_of_notMem (weilPoint_notMem_rankSingSet hmn),
    eval_shiftedPoly_ne_zero (rankSingSet K m) (siegelWeilPoint K n m)⟩

/-- Polynomial operator evaluation `(Polynomial.aeval C P) v = P.eval μ • v` on any eigenvector `v`
of a `K`-linear operator `C : M →ₗ[K] M` with eigenvalue `μ`. -/
theorem aeval_smul_of_eigenvec {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (C : M →ₗ[K] M) (P : K[X]) {v : M} {μ : K} (hv : C v = μ • v) :
    (Polynomial.aeval C P) v = P.eval μ • v := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, LinearMap.add_apply, ihp, ihq, Polynomial.eval_add, add_smul]
  | monomial d a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def,
      LinearMap.smul_apply]
    have hpow : ∀ r : ℕ, (C ^ r) v = (μ ^ r) • v := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ', mul_apply_eq_comp, ihr, map_smul, hv, smul_smul, pow_succ', mul_comm]
    rw [hpow d, smul_smul]

/-- Operator annihilation of singular eigenspaces: `Polynomial.aeval C (shiftedCentralPoly ...)`
kills every eigenvector `v` of `C` whose singular eigenvalue `μ ∈ singSet` satisfies `μ ≠ χ₀`. -/
theorem aeval_shiftedPoly_kill {K : Type*} [Field K] [DecidableEq K]
    {M : Type*} [AddCommGroup M] [Module K M] (C : M →ₗ[K] M)
    {singSet : Finset K} {χ₀ μ : K} {v : M}
    (hμ : μ ∈ singSet) (hne : μ ≠ χ₀) (hv : C v = μ • v) :
    (Polynomial.aeval C (shiftedCentralPoly K singSet χ₀)) v = 0 := by
  rw [aeval_smul_of_eigenvec C _ hv, eval_shiftedPoly_eq_zero hμ hne, zero_smul]

/-- Scalar action of `Polynomial.aeval C (shiftedCentralPoly K singSet χ₀)` on any principal-series
eigenvector `φ` with eigenvalue `χ₀`. -/
theorem aeval_shiftedPoly_eigenvec {K : Type*} [Field K] [DecidableEq K]
    {M : Type*} [AddCommGroup M] [Module K M] (C : M →ₗ[K] M)
    (singSet : Finset K) (χ₀ : K) {φ : M} (hφ : C φ = χ₀ • φ) :
    (Polynomial.aeval C (shiftedCentralPoly K singSet χ₀)) φ =
      (shiftedCentralPoly K singSet χ₀).eval χ₀ • φ :=
  aeval_smul_of_eigenvec C _ hφ

/-! ### 2. Rank-`< m` Gram Vanishing and Twisted `MvPolynomial.pderiv` Capelli Operators -/

/-- Algebraic `m × m` Gram matrix `Xᵀ * J * X` of a configuration `X ∈ M_{n × m}(R)` with respect
to `J ∈ M_n(R)`. -/
def gramMatrix {n m : ℕ} {R : Type*} [CommRing R]
    (J : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Xᵀ * J * X

/-- Archimedean `m × m` Hermitian Gram matrix `Xᴴ * J * X` for `J ∈ M_n(ℂ)` and `X ∈ M_{n × m}(ℂ)`.
-/
def hermitianGram {n m : ℕ}
    (J : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Xᴴ * J * X

/-- If `J` is Hermitian, then `hermitianGram J X = Xᴴ * J * X` is Hermitian. -/
theorem isHermitian_hermitianGram {n m : ℕ}
    {J : Matrix (Fin n) (Fin n) ℂ} (hJ : J.IsHermitian) (X : Matrix (Fin n) (Fin m) ℂ) :
    (hermitianGram J X).IsHermitian := by
  unfold hermitianGram Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hJ.eq, Matrix.mul_assoc]

/-- Any product `P * Q` of an `m × r` matrix and an `r × m` matrix with `r < m` has determinant `0`.
-/
theorem det_mul_zero_of_rank_lt {r m : ℕ} {R : Type*} [CommRing R] (hr : r < m)
    (P : Matrix (Fin m) (Fin r) R) (Q : Matrix (Fin r) (Fin m) R) :
    (P * Q).det = 0 := by
  let Ppad : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i k ↦ if hk : k.val < r then P i ⟨k.val, hk⟩ else 0
  let Qpad : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun k j ↦ if hk : k.val < r then Q ⟨k.val, hk⟩ j else 0
  have hmul : P * Q = Ppad * Qpad := by
    ext i j
    simp only [Matrix.mul_apply, Ppad, Qpad, Matrix.of_apply]
    let emb : Fin r ↪ Fin m :=
      ⟨fun k ↦ ⟨k.val, Nat.lt_trans k.isLt hr⟩, fun a b hab ↦ by
        ext
        exact Fin.mk.inj hab⟩
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (emb k).val < r := k.isLt
      have hfin : (⟨(emb k).val, hk⟩ : Fin r) = k := Fin.ext rfl
      simp only [hk, ↓reduceDIte, hfin]
    · intro k _ hnot
      have hge : ¬ k.val < r := by
        intro hlt
        apply hnot
        rw [Finset.mem_map]
        exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, rfl⟩
      simp [hge]
  have hQdet : Qpad.det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero ⟨r, hr⟩ fun j ↦ ?_
    simp [Qpad]
  rw [hmul, Matrix.det_mul, hQdet, mul_zero]

/-- Every configuration `X = A * B` factoring through rank `r < m` yields a singular algebraic Gram
matrix `det (gramMatrix J (A * B)) = 0`. -/
theorem det_gramMatrix_rank_lt {n m r : ℕ} {R : Type*} [CommRing R] (hr : r < m)
    (J : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin n) (Fin r) R) (B : Matrix (Fin r) (Fin m) R) :
    (gramMatrix J (A * B)).det = 0 := by
  have hfact : gramMatrix J (A * B) = (Bᵀ * Aᵀ * J * A) * B := by
    unfold gramMatrix
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hfact]
  exact det_mul_zero_of_rank_lt hr (Bᵀ * Aᵀ * J * A) B

/-- Whenever `n < m`, every configuration `X ∈ M_{n × m}(R)` has `det (gramMatrix J X) = 0`. -/
theorem det_gramMatrix_of_lt {n m : ℕ} {R : Type*} [CommRing R] (hnm : n < m)
    (J : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    (gramMatrix J X).det = 0 :=
  det_mul_zero_of_rank_lt hnm (Xᵀ * J) X

/-- Every complex configuration `X = A * B` factoring through rank `r < m` yields a singular
Hermitian Gram matrix `det (hermitianGram J (A * B)) = 0`. -/
theorem det_hermitianGram_rank_lt {n m r : ℕ} (hr : r < m)
    (J : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin r) ℂ) (B : Matrix (Fin r) (Fin m) ℂ) :
    (hermitianGram J (A * B)).det = 0 := by
  have hfact : hermitianGram J (A * B) = (Bᴴ * Aᴴ * J * A) * B := by
    unfold hermitianGram
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hfact]
  exact det_mul_zero_of_rank_lt hr (Bᴴ * Aᴴ * J * A) B

/-- Whenever ambient Hermitian dimension satisfies `n < m`, every `X ∈ M_{n × m}(ℂ)` has
`det (hermitianGram J X) = 0`. -/
theorem det_hermitianGram_of_lt {n m : ℕ} (hnm : n < m)
    (J : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin m) ℂ) :
    (hermitianGram J X).det = 0 :=
  det_mul_zero_of_rank_lt hnm (Xᴴ * J) X

/-- Predicate marking singular orbital Fourier slots `det β = 0`. -/
def IsSingularSlot {m : ℕ} {R : Type*} [CommRing R] (β : Matrix (Fin m) (Fin m) R) : Prop :=
  β.det = 0

/-- Predicate marking nonsingular full-rank orbital Fourier slots `det β ≠ 0`. -/
def IsNonsingularSlot {m : ℕ} {R : Type*} [CommRing R] (β : Matrix (Fin m) (Fin m) R) : Prop :=
  β.det ≠ 0

/-- Twisted `(p, q)`-partial differential operator `∂_{p, q} + α β_{q, p}` acting on
`MvPolynomial (Fin m × Fin m) R`, modeling differentiation of `P(U) exp(α tr(β U))` with respect to
`U_{p, q}`. -/
noncomputable def twistedPderiv {m : ℕ} {R : Type*} [CommRing R]
    (α : R) (β : Matrix (Fin m) (Fin m) R) (p q : Fin m) :
    MvPolynomial (Fin m × Fin m) R →ₗ[R] MvPolynomial (Fin m × Fin m) R where
  toFun P := MvPolynomial.pderiv (p, q) P + MvPolynomial.C (α * β q p) * P
  map_add' P Q := by
    rw [map_add, mul_add]
    abel
  map_smul' r P := by
    dsimp only [RingHom.id_apply]
    rw [Derivation.map_smul, smul_add, mul_smul_comm]

/-- At zero frequency `α = 0`, `twistedPderiv` reduces to `MvPolynomial.pderiv (p, q)`. -/
@[scoped simp] theorem twistedPderiv_zero_freq {m : ℕ} {R : Type*} [CommRing R]
    (β : Matrix (Fin m) (Fin m) R) (p q : Fin m) (P : MvPolynomial (Fin m × Fin m) R) :
    twistedPderiv 0 β p q P = MvPolynomial.pderiv (p, q) P := by
  simp [twistedPderiv]

/-- Action of `twistedPderiv α β p q` on a constant polynomial `MvPolynomial.C c`. -/
theorem twistedPderiv_C {m : ℕ} {R : Type*} [CommRing R]
    (α : R) (β : Matrix (Fin m) (Fin m) R) (p q : Fin m) (c : R) :
    twistedPderiv α β p q (MvPolynomial.C c) = MvPolynomial.C (α * β q p * c) := by
  change MvPolynomial.pderiv (p, q) (MvPolynomial.C c) +
      MvPolynomial.C (α * β q p) * MvPolynomial.C c = MvPolynomial.C (α * β q p * c)
  rw [MvPolynomial.pderiv_C, zero_add, ← MvPolynomial.C_mul]

/-- Action of `twistedPderiv α β p q` on its own matrix coordinate `MvPolynomial.X (p, q)`. -/
theorem twistedPderiv_X_self {m : ℕ} {R : Type*} [CommRing R]
    (α : R) (β : Matrix (Fin m) (Fin m) R) (p q : Fin m) :
    twistedPderiv α β p q (MvPolynomial.X (p, q)) =
      1 + MvPolynomial.C (α * β q p) * MvPolynomial.X (p, q) := by
  change MvPolynomial.pderiv (p, q) (MvPolynomial.X (p, q)) +
      MvPolynomial.C (α * β q p) * MvPolynomial.X (p, q) =
    1 + MvPolynomial.C (α * β q p) * MvPolynomial.X (p, q)
  rw [MvPolynomial.pderiv_X_self]

/-- The genus-`m` twisted Cayley–Capelli matrix differential operator
`Ω_m^{(α, β)} = ∑_{σ ∈ S_m} sign(σ) ∏_{i=0}^{m-1} D^{(α, β)}_{σ(i), i}` on
`MvPolynomial (Fin m × Fin m) R`. -/
noncomputable def capelliDiffOp {m : ℕ} {R : Type*} [CommRing R]
    (α : R) (β : Matrix (Fin m) (Fin m) R) :
    MvPolynomial (Fin m × Fin m) R →ₗ[R] MvPolynomial (Fin m × Fin m) R :=
  ∑ σ : Equiv.Perm (Fin m),
    Equiv.Perm.sign σ • ((List.finRange m).map fun i ↦ twistedPderiv α β (σ i) i).prod

/-- Archimedean `(2πi)`-normalized Capelli differential operator on the `β`-Fourier mode. -/
noncomputable def archCapelliOp {m : ℕ} (β : Matrix (Fin m) (Fin m) ℂ) :
    MvPolynomial (Fin m × Fin m) ℂ →ₗ[ℂ] MvPolynomial (Fin m × Fin m) ℂ :=
  capelliDiffOp (2 * ↑Real.pi * Complex.I) β

/-- Scalar action of the `d`-th iterate `Ω_m^d` on a Fourier-slot amplitude `a ∈ ℂ` at slot `β`. -/
noncomputable def fourierSlotAct {m : ℕ} (d : ℕ) (β : Matrix (Fin m) (Fin m) ℂ) (a : ℂ) : ℂ :=
  ((2 * ↑Real.pi * Complex.I) ^ m * β.det) ^ d * a

private theorem listProd_twisted_C {m : ℕ} {R : Type*} [CommRing R]
    (α : R) (β : Matrix (Fin m) (Fin m) R) (σ : Equiv.Perm (Fin m))
    (L : List (Fin m)) (c : R) :
    ((L.map fun i ↦ twistedPderiv α β (σ i) i).prod) (MvPolynomial.C c) =
      MvPolynomial.C ((L.map fun i ↦ α * β i (σ i)).prod * c) := by
  induction L with
  | nil => simp
  | cons a tail ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih, twistedPderiv_C]
    congr 1
    ring

/-- Exact action of `capelliDiffOp α β` on constants:
`Ω_m^{(α, β)}(C c) = C (α^m * det β * c)`. -/
theorem capelliDiffOp_C {m : ℕ} {R : Type*} [CommRing R]
    (α : R) (β : Matrix (Fin m) (Fin m) R) (c : R) :
    capelliDiffOp α β (MvPolynomial.C c) = MvPolynomial.C (α ^ m * β.det * c) := by
  unfold capelliDiffOp
  rw [LinearMap.sum_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ • ((List.finRange m).map fun i ↦ twistedPderiv α β (σ i) i).prod)
          (MvPolynomial.C c) =
        MvPolynomial.C ((Equiv.Perm.sign σ • ∏ i : Fin m, βᵀ (σ i) i) * α ^ m * c) := by
    intro σ
    rw [LinearMap.smul_apply, listProd_twisted_C, ← Fin.prod_univ_def]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have htr : (∏ x : Fin m, β x (σ x)) = ∏ x : Fin m, βᵀ (σ x) x := by
      rfl
    rw [htr, Units.smul_def, Units.smul_def, ← map_zsmul MvPolynomial.C]
    congr 1
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring
  simp_rw [hterm, ← map_sum, ← Finset.sum_mul, ← Matrix.det_apply, Matrix.det_transpose]
  congr 1
  ring

/-- Action of `capelliDiffOp α β` on the unit polynomial `1` (pure exponential mode
`exp(α tr(β U))`) equals `C (α^m * det β)`. -/
theorem capelliDiffOp_one {m : ℕ} {R : Type*} [CommRing R]
    (α : R) (β : Matrix (Fin m) (Fin m) R) :
    capelliDiffOp α β 1 = MvPolynomial.C (α ^ m * β.det) := by
  simpa using capelliDiffOp_C α β 1

/-- Iterated action `((capelliDiffOp α β) ^ d) 1 = C ((α^m * det β)^d)` for all `d : ℕ`. -/
theorem capelliDiffOp_pow_one {m : ℕ} {R : Type*} [CommRing R]
    (α : R) (β : Matrix (Fin m) (Fin m) R) (d : ℕ) :
    ((capelliDiffOp α β) ^ d) 1 = MvPolynomial.C ((α ^ m * β.det) ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, capelliDiffOp_C, pow_succ']

/-- Pure differential Cayley identity in genus `2`: `det(∂_{p, q})` sends the generic `2 × 2`
determinant `X_{(0,0)} X_{(1,1)} - X_{(0,1)} X_{(1,0)}` to `2`. -/
theorem capelliDiffOp_det_two {R : Type*} [CommRing R] :
    capelliDiffOp (0 : R) (0 : Matrix (Fin 2) (Fin 2) R)
      (Matrix.of fun p q : Fin 2 ↦
        (MvPolynomial.X (p, q) : MvPolynomial (Fin 2 × Fin 2) R)).det =
      MvPolynomial.C 2 := by
  rw [Matrix.det_fin_two]
  unfold capelliDiffOp
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hmem : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
    decide
  rw [huniv, Finset.sum_insert hmem, Finset.sum_singleton]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, twistedPderiv_zero_freq, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), one_smul, Units.neg_smul,
    LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp, Equiv.Perm.coe_one, id_eq,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.succ_zero_eq_one]
  simp only [Fin.isValue, Matrix.of_apply, map_sub, Derivation.leibniz, MvPolynomial.pderiv_X,
    Pi.single_eq_same, smul_eq_mul, mul_one, ne_eq, Prod.mk.injEq, zero_ne_one, and_self,
    not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, and_false, and_true, sub_zero,
    one_ne_zero, zero_add, zero_sub, map_neg, neg_neg]
  rw [← map_one MvPolynomial.C, ← map_add, one_add_one_eq_two]

/-- Pure differential rank-1 annihilation in genus `2`: `det(∂_{p, q})` annihilates the singular
column-replicated quadratic monomial `X_{(0,0)} X_{(1,0)}` via `MvPolynomial.pderiv`. -/
theorem capelliDiffOp_rankOne_poly {R : Type*} [CommRing R] :
    capelliDiffOp (0 : R) (0 : Matrix (Fin 2) (Fin 2) R)
      ((MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) : MvPolynomial (Fin 2 × Fin 2) R) *
        MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))) = 0 := by
  have _htot := MvPolynomial.totalDegree_pderiv_le ((1 : Fin 2), (1 : Fin 2))
    ((MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) : MvPolynomial (Fin 2 × Fin 2) R) *
      MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)))
  have hp11 : MvPolynomial.pderiv ((1 : Fin 2), (1 : Fin 2))
      ((MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) : MvPolynomial (Fin 2 × Fin 2) R) *
        MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))) = 0 := by
    have h1 : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1) := by decide
    have h2 : ((1 : Fin 2), (0 : Fin 2)) ≠ (1, 1) := by decide
    simp [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2]
  have hp01 : MvPolynomial.pderiv ((0 : Fin 2), (1 : Fin 2))
      ((MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) : MvPolynomial (Fin 2 × Fin 2) R) *
        MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))) = 0 := by
    have h1 : ((0 : Fin 2), (0 : Fin 2)) ≠ (0, 1) := by decide
    have h2 : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 1) := by decide
    simp [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2]
  unfold capelliDiffOp
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hmem : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
    decide
  rw [huniv, Finset.sum_insert hmem, Finset.sum_singleton]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, twistedPderiv_zero_freq,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, Equiv.Perm.coe_one, id_eq,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.succ_zero_eq_one,
    hp11, hp01, map_zero, smul_zero, add_zero]

/-- Archimedean Capelli eigenvalue formula `archCapelliOp β 1 = C ((2πi)^m * det β)`. -/
theorem archCapelliOp_one {m : ℕ} (β : Matrix (Fin m) (Fin m) ℂ) :
    archCapelliOp β 1 = MvPolynomial.C ((2 * ↑Real.pi * Complex.I) ^ m * β.det) := by
  rw [archCapelliOp, capelliDiffOp_one]

/-- Iterated `capelliDiffOp` annihilates every singular slot `IsSingularSlot β` for `1 ≤ d`. -/
theorem capelliDiffOp_kill_sing {m d : ℕ} {R : Type*} [CommRing R]
    (α : R) {β : Matrix (Fin m) (Fin m) R} (hβ : IsSingularSlot β) (hd : 1 ≤ d) :
    ((capelliDiffOp α β) ^ d) 1 = 0 := by
  rw [capelliDiffOp_pow_one, hβ, mul_zero, zero_pow (Nat.pos_iff_ne_zero.mp hd), map_zero]

/-- `archCapelliOp` identically annihilates every singular Fourier slot `IsSingularSlot β`. -/
theorem archCapelliOp_kill_sing {m : ℕ} {β : Matrix (Fin m) (Fin m) ℂ} (hβ : IsSingularSlot β) :
    archCapelliOp β 1 = 0 := by
  rw [archCapelliOp_one, hβ, mul_zero, map_zero]

/-- `archCapelliOp` annihilates the Hermitian Gram slot of every configuration `X = A * B`
factoring through rank `r < m`. -/
theorem archCapelliOp_kill_gram {n m r : ℕ} (hr : r < m)
    (J : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin r) ℂ) (B : Matrix (Fin r) (Fin m) ℂ) :
    archCapelliOp (hermitianGram J (A * B)) 1 = 0 :=
  archCapelliOp_kill_sing (det_hermitianGram_rank_lt hr J A B)

/-- `fourierSlotAct d β a = 0` for every singular slot `IsSingularSlot β` and iterate `1 ≤ d`. -/
theorem fourierSlotAct_kill_sing {m d : ℕ} {β : Matrix (Fin m) (Fin m) ℂ}
    (hβ : IsSingularSlot β) (hd : 1 ≤ d) (a : ℂ) :
    fourierSlotAct d β a = 0 := by
  unfold fourierSlotAct
  rw [hβ, mul_zero, zero_pow (Nat.pos_iff_ne_zero.mp hd), zero_mul]

/-- `fourierSlotAct d` annihilates every rank-`< m` Hermitian Gram slot `hermitianGram J (A * B)`.
-/
theorem fourierSlotAct_kill_gram {n m r d : ℕ} (hr : r < m) (hd : 1 ≤ d)
    (J : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin m) ℂ) (a : ℂ) :
    fourierSlotAct d (hermitianGram J (A * B)) a = 0 :=
  fourierSlotAct_kill_sing (det_hermitianGram_rank_lt hr J A B) hd a

private theorem two_pi_I_ne_zero : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- Nonsingular sharpness: on every full-rank slot `IsNonsingularSlot β`, `archCapelliOp β 1 ≠ 0`.
-/
theorem archCapelliOp_ne_zero {m : ℕ} {β : Matrix (Fin m) (Fin m) ℂ}
    (hβ : IsNonsingularSlot β) :
    archCapelliOp β 1 ≠ 0 := by
  rw [archCapelliOp_one]
  intro hzero
  have hscalar : (2 * ↑Real.pi * Complex.I) ^ m * β.det = 0 :=
    (MvPolynomial.C_eq_zero).mp hzero
  exact mul_ne_zero (pow_ne_zero m two_pi_I_ne_zero) hβ hscalar

/-- Nonsingular sharpness on Fourier amplitudes: if `IsNonsingularSlot β` and `a ≠ 0`, then
`fourierSlotAct d β a ≠ 0` for every iterate `d`. -/
theorem fourierSlotAct_ne_zero {m d : ℕ} {β : Matrix (Fin m) (Fin m) ℂ} {a : ℂ}
    (hβ : IsNonsingularSlot β) (ha : a ≠ 0) :
    fourierSlotAct d β a ≠ 0 :=
  mul_ne_zero (pow_ne_zero d (mul_ne_zero (pow_ne_zero m two_pi_I_ne_zero) hβ)) ha

/-! ### 3. Siegel-Domain Regularized Theta Kernel, Rapid Decay, and Period Recovery -/

/-- Finite-slot archimedean Siegel theta kernel expansion of genus `m` with `k` orbital slots
`slotMat : Fin k → M_m(ℂ)`, Schwartz orbital amplitudes `slotAmp : Fin k → ℂ`, and Gaussian
majorant rate `decayRate : ℝ`. -/
structure ThetaOrbitalKernel (m k : ℕ) where
  /-- Orbital `m × m` complex matrices indexing the Fourier slots. -/
  slotMat : Fin k → Matrix (Fin m) (Fin m) ℂ
  /-- Schwartz orbital slot amplitudes `O_β(ψ) ∈ ℂ`. -/
  slotAmp : Fin k → ℂ
  /-- Positive-definite Siegel Gaussian decay rate `c ∈ ℝ`. -/
  decayRate : ℝ

/-- Extensionality for `ThetaOrbitalKernel`. -/
@[scoped ext] theorem thetaOrbitalKernel_ext {m k : ℕ} {K₁ K₂ : ThetaOrbitalKernel m k}
    (hmat : K₁.slotMat = K₂.slotMat) (hamp : K₁.slotAmp = K₂.slotAmp)
    (hrate : K₁.decayRate = K₂.decayRate) :
    K₁ = K₂ := by
  cases K₁
  cases K₂
  congr

/-- Positivity predicate for Siegel-domain theta kernels (`1 ≤ m` and `0 < decayRate`). -/
def IsSiegelPositive {m k : ℕ} (K : ThetaOrbitalKernel m k) : Prop :=
  1 ≤ m ∧ 0 < K.decayRate

/-- Hilbert–Schmidt squared Frobenius energy `∑_{p, q} ‖β_{p, q}‖²` of an `m × m` matrix `β`. -/
noncomputable def matrixEnergy {m : ℕ} (β : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ p : Fin m, ∑ q : Fin m, Complex.normSq (β p q)

/-- The zero matrix has `matrixEnergy 0 = 0`. -/
@[scoped simp] theorem matrixEnergy_zero (m : ℕ) :
    matrixEnergy (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
  simp [matrixEnergy]

/-- `matrixEnergy β` is nonnegative for every `β`. -/
theorem matrixEnergy_nonneg {m : ℕ} (β : Matrix (Fin m) (Fin m) ℂ) :
    0 ≤ matrixEnergy β :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Every nonzero matrix `β ≠ 0` has strictly positive `matrixEnergy β > 0`. -/
theorem matrixEnergy_pos_of_ne_zero {m : ℕ} {β : Matrix (Fin m) (Fin m) ℂ} (hβ : β ≠ 0) :
    0 < matrixEnergy β := by
  have hex : ∃ p q : Fin m, β p q ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hβ
    ext p q
    exact hall p q
  obtain ⟨p₀, q₀, hpq⟩ := hex
  have hpos : 0 < Complex.normSq (β p₀ q₀) := Complex.normSq_pos.mpr hpq
  have hle1 : Complex.normSq (β p₀ q₀) ≤ ∑ q : Fin m, Complex.normSq (β p₀ q) :=
    Finset.single_le_sum (fun q _ ↦ Complex.normSq_nonneg (β p₀ q)) (Finset.mem_univ q₀)
  have hle2 : (∑ q : Fin m, Complex.normSq (β p₀ q)) ≤ matrixEnergy β :=
    Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ Complex.normSq_nonneg (β p q))
      (Finset.mem_univ p₀)
  linarith

/-- For `1 ≤ m`, every nonsingular matrix `IsNonsingularSlot β` automatically satisfies
`0 < matrixEnergy β`. -/
theorem matrixEnergy_pos_of_nonsing {m : ℕ} (hm : 1 ≤ m)
    {β : Matrix (Fin m) (Fin m) ℂ} (hβ : IsNonsingularSlot β) :
    0 < matrixEnergy β := by
  refine matrixEnergy_pos_of_ne_zero fun hzero ↦ hβ ?_
  rw [hzero]
  exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hm⟩ fun _ ↦ rfl

/-- Total Siegel-height theta kernel `θ(t, K) = ∑_i slotAmp_i exp(-c t² ‖β_i‖²)`. -/
noncomputable def thetaTotal {m k : ℕ} (K : ThetaOrbitalKernel m k) (t : ℝ) : ℂ :=
  ∑ i : Fin k, K.slotAmp i * ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i)))

/-- Singular orbital subseries `θ_sing(t, K)` summing over singular slots `det β_i = 0`. -/
noncomputable def thetaSing {m k : ℕ} (K : ThetaOrbitalKernel m k) (t : ℝ) : ℂ := by
  classical
  exact ∑ i : Fin k,
    if (K.slotMat i).det = 0 then
      K.slotAmp i * ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i)))
    else 0

/-- Nonsingular regular orbital subseries `θ_reg(t, K)` summing over full-rank slots
`det β_i ≠ 0`. -/
noncomputable def thetaReg {m k : ℕ} (K : ThetaOrbitalKernel m k) (t : ℝ) : ℂ := by
  classical
  exact ∑ i : Fin k,
    if (K.slotMat i).det = 0 then 0
    else K.slotAmp i * ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i)))

/-- Total constant-term amplitude attached to the zero slot `β_i = 0`. -/
noncomputable def zeroSlotAmp {m k : ℕ} (K : ThetaOrbitalKernel m k) : ℂ := by
  classical
  exact ∑ i : Fin k, if K.slotMat i = 0 then K.slotAmp i else 0

/-- Capelli-regularized orbital theta kernel `ω(Ω_m^d) K` obtained by acting on each Fourier slot by
`fourierSlotAct d`. -/
noncomputable def capelliRegKernel {m k : ℕ} (d : ℕ)
    (K : ThetaOrbitalKernel m k) : ThetaOrbitalKernel m k where
  slotMat := K.slotMat
  slotAmp i := fourierSlotAct d (K.slotMat i) (K.slotAmp i)
  decayRate := K.decayRate

/-- Exact Siegel-domain decomposition `thetaTotal K t = thetaSing K t + thetaReg K t`. -/
theorem thetaTotal_eq_sing_add_reg {m k : ℕ} (K : ThetaOrbitalKernel m k) (t : ℝ) :
    thetaTotal K t = thetaSing K t + thetaReg K t := by
  classical
  unfold thetaTotal thetaSing thetaReg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (K.slotMat i).det = 0
  · simp [h]
  · simp [h]

/-- `capelliRegKernel d K` preserves `IsSiegelPositive`. -/
theorem isSiegelPositive_capelliReg {m k : ℕ} (d : ℕ)
    {K : ThetaOrbitalKernel m k} (hK : IsSiegelPositive K) :
    IsSiegelPositive (capelliRegKernel d K) :=
  hK

/-- Capelli regularization (`1 ≤ d`) identically annihilates `thetaSing`:
`thetaSing (capelliRegKernel d K) t = 0` for all `t ∈ ℝ`. -/
theorem thetaSing_capelliReg_zero {m k d : ℕ} (hd : 1 ≤ d)
    (K : ThetaOrbitalKernel m k) (t : ℝ) :
    thetaSing (capelliRegKernel d K) t = 0 := by
  classical
  unfold thetaSing capelliRegKernel
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h : (K.slotMat i).det = 0
  · simp [h, fourierSlotAct_kill_sing h hd]
  · simp [h]

/-- After Capelli regularization (`1 ≤ d`), `thetaTotal` equals its purely nonsingular component
`thetaReg`. -/
theorem thetaTotal_capelliReg_eq_reg {m k d : ℕ} (hd : 1 ≤ d)
    (K : ThetaOrbitalKernel m k) (t : ℝ) :
    thetaTotal (capelliRegKernel d K) t = thetaReg (capelliRegKernel d K) t := by
  rw [thetaTotal_eq_sing_add_reg, thetaSing_capelliReg_zero hd, zero_add]

/-- Uniform Gaussian-polynomial domination on Siegel rays: for `0 < α` and every degree `N : ℕ`,
there exists `0 ≤ C` such that `t ^ N * Real.exp (-α * t ^ 2) ≤ C` for all `1 ≤ t`. -/
theorem exp_poly_domination {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → t ^ N * Real.exp (-α * t ^ 2) ≤ C := by
  cases N with
  | zero =>
    refine ⟨1, zero_le_one, fun t _ ↦ ?_⟩
    have hexp : Real.exp (-α * t ^ 2) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    simpa using hexp
  | succ n =>
    let M : ℕ := n + 1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    refine ⟨((M : ℝ) / α) ^ M, by positivity, fun t ht ↦ ?_⟩
    have hu_le : α / (M : ℝ) * t ^ 2 ≤ Real.exp (α / (M : ℝ) * t ^ 2) := by
      have h1 := Real.add_one_le_exp (α / (M : ℝ) * t ^ 2)
      linarith
    have hpow_le : (α / (M : ℝ) * t ^ 2) ^ M ≤ (Real.exp (α / (M : ℝ) * t ^ 2)) ^ M :=
      pow_le_pow_left₀ (by positivity) hu_le M
    have hexp_mul : (Real.exp (α / (M : ℝ) * t ^ 2)) ^ M = Real.exp (α * t ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hMne]
    have ht_pow : t ^ M ≤ (t ^ 2) ^ M := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ ht (by omega)
    have hprod_le : (α / (M : ℝ)) ^ M * t ^ M ≤ Real.exp (α * t ^ 2) := by
      calc
        (α / (M : ℝ)) ^ M * t ^ M ≤ (α / (M : ℝ)) ^ M * (t ^ 2) ^ M :=
          mul_le_mul_of_nonneg_left ht_pow (by positivity)
        _ = (α / (M : ℝ) * t ^ 2) ^ M := (mul_pow _ _ _).symm
        _ ≤ Real.exp (α * t ^ 2) := hpow_le.trans_eq hexp_mul
    have hdiv_pos : 0 < (α / (M : ℝ)) ^ M := by positivity
    have hstep : t ^ M * Real.exp (-α * t ^ 2) * (α / (M : ℝ)) ^ M ≤ 1 := by
      calc
        t ^ M * Real.exp (-α * t ^ 2) * (α / (M : ℝ)) ^ M =
            ((α / (M : ℝ)) ^ M * t ^ M) * Real.exp (-α * t ^ 2) := by ring
        _ ≤ Real.exp (α * t ^ 2) * Real.exp (-α * t ^ 2) :=
          mul_le_mul_of_nonneg_right hprod_le (Real.exp_nonneg _)
        _ = Real.exp (α * t ^ 2 + (-α * t ^ 2)) := (Real.exp_add _ _).symm
        _ = 1 := by simp
    have hinv : ((α / (M : ℝ)) ^ M)⁻¹ = ((M : ℝ) / α) ^ M := by
      rw [← inv_pow, inv_div]
    calc
      t ^ M * Real.exp (-α * t ^ 2) =
          (t ^ M * Real.exp (-α * t ^ 2) * (α / (M : ℝ)) ^ M) * ((α / (M : ℝ)) ^ M)⁻¹ := by
        field_simp [ne_of_gt hdiv_pos]
      _ ≤ 1 * ((α / (M : ℝ)) ^ M)⁻¹ :=
        mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr (le_of_lt hdiv_pos))
      _ = ((M : ℝ) / α) ^ M := by rw [one_mul, hinv]

/-- Rapid polynomial decay of the Capelli-regularized theta kernel across Siegel rays `[1, ∞)`: for
every `IsSiegelPositive K`, `1 ≤ d`, and `N : ℕ`, there exists `0 ≤ C` bounding
`t ^ N * ‖thetaTotal (capelliRegKernel d K) t‖ ≤ C` on `1 ≤ t`. -/
theorem theta_capelliReg_rapid_decay {m k d : ℕ}
    {K : ThetaOrbitalKernel m k} (hK : IsSiegelPositive K) (hd : 1 ≤ d) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → t ^ N * ‖thetaTotal (capelliRegKernel d K) t‖ ≤ C := by
  classical
  have hslot : ∀ i : Fin k, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t →
      t ^ N * ‖if (K.slotMat i).det = 0 then (0 : ℂ)
        else fourierSlotAct d (K.slotMat i) (K.slotAmp i) *
          ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i)))‖ ≤ B := by
    intro i
    by_cases hdet : (K.slotMat i).det = 0
    · refine ⟨0, le_rfl, fun t _ ↦ ?_⟩
      simp [hdet]
    · have henergy : 0 < matrixEnergy (K.slotMat i) :=
        matrixEnergy_pos_of_nonsing hK.1 hdet
      have hrate : 0 < K.decayRate * matrixEnergy (K.slotMat i) :=
        mul_pos hK.2 henergy
      obtain ⟨D, hD0, hD⟩ := exp_poly_domination hrate N
      let A : ℝ := ‖fourierSlotAct d (K.slotMat i) (K.slotAmp i)‖
      refine ⟨A * D, mul_nonneg (norm_nonneg _) hD0, fun t ht ↦ ?_⟩
      simp only [hdet, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hexp_eq : -K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i) =
          -(K.decayRate * matrixEnergy (K.slotMat i)) * t ^ 2 := by ring
      rw [hexp_eq]
      calc
        t ^ N * (A * Real.exp (-(K.decayRate * matrixEnergy (K.slotMat i)) * t ^ 2)) =
            A * (t ^ N * Real.exp (-(K.decayRate * matrixEnergy (K.slotMat i)) * t ^ 2)) := by
          ring
        _ ≤ A * D := mul_le_mul_of_nonneg_left (hD t ht) (norm_nonneg _)
  choose B hB0 hB using hslot
  refine ⟨∑ i : Fin k, B i, Finset.sum_nonneg fun i _ ↦ hB0 i, fun t ht ↦ ?_⟩
  rw [thetaTotal_capelliReg_eq_reg hd]
  unfold thetaReg capelliRegKernel
  have ht0 : 0 ≤ t ^ N := pow_nonneg (le_trans zero_le_one ht) N
  calc
    t ^ N * ‖∑ i : Fin k,
        if (K.slotMat i).det = 0 then (0 : ℂ)
        else fourierSlotAct d (K.slotMat i) (K.slotAmp i) *
          ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i)))‖ ≤
        t ^ N * ∑ i : Fin k,
          ‖if (K.slotMat i).det = 0 then (0 : ℂ)
            else fourierSlotAct d (K.slotMat i) (K.slotAmp i) *
              ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i)))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht0
    _ = ∑ i : Fin k, t ^ N *
          ‖if (K.slotMat i).det = 0 then (0 : ℂ)
            else fourierSlotAct d (K.slotMat i) (K.slotAmp i) *
              ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i)))‖ :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin k, B i := Finset.sum_le_sum fun i _ ↦ hB i t ht

/-- Cusp sharpness: when `0 < K.decayRate` and the zero-slot constant term `zeroSlotAmp K` is
nonzero, unregularized `thetaTotal K` fails polynomial decay of every positive order `1 ≤ N`. -/
theorem not_rapid_decay_of_zeroSlot {m k N : ℕ} {K : ThetaOrbitalKernel m k}
    (hrate : 0 < K.decayRate) (hzero : zeroSlotAmp K ≠ 0) (hN : 1 ≤ N) :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → t ^ N * ‖thetaTotal K t‖ ≤ C := by
  classical
  rintro ⟨C, hC⟩
  have htail : ∀ i : Fin k, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t →
      t * ‖if K.slotMat i = 0 then (0 : ℂ)
        else K.slotAmp i *
          ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i)))‖ ≤ B := by
    intro i
    by_cases hmat : K.slotMat i = 0
    · refine ⟨0, le_rfl, fun t _ ↦ ?_⟩
      simp [hmat]
    · have henergy : 0 < matrixEnergy (K.slotMat i) := matrixEnergy_pos_of_ne_zero hmat
      obtain ⟨D, hD0, hD⟩ := exp_poly_domination (mul_pos hrate henergy) 1
      refine ⟨‖K.slotAmp i‖ * D, mul_nonneg (norm_nonneg _) hD0, fun t ht ↦ ?_⟩
      simp only [hmat, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hexp_eq : -K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i) =
          -(K.decayRate * matrixEnergy (K.slotMat i)) * t ^ 2 := by ring
      rw [hexp_eq]
      calc
        t * (‖K.slotAmp i‖ * Real.exp (-(K.decayRate * matrixEnergy (K.slotMat i)) * t ^ 2)) =
            ‖K.slotAmp i‖ *
              (t ^ 1 * Real.exp (-(K.decayRate * matrixEnergy (K.slotMat i)) * t ^ 2)) := by
          ring
        _ ≤ ‖K.slotAmp i‖ * D := mul_le_mul_of_nonneg_left (hD t ht) (norm_nonneg _)
  choose B hB0 hB using htail
  let Bsum : ℝ := ∑ i : Fin k, B i
  have _hBsum0 : 0 ≤ Bsum := Finset.sum_nonneg fun i _ ↦ hB0 i
  let δ : ℝ := ‖zeroSlotAmp K‖
  have hδ : 0 < δ := norm_pos_iff.mpr hzero
  let t₀ : ℝ := max 1 (max (2 * Bsum / δ + 1) (2 * max C 0 / δ + 1))
  have ht1 : 1 ≤ t₀ := le_max_left _ _
  have htpos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht1
  have htB : 2 * Bsum / δ + 1 ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have htC : 2 * max C 0 / δ + 1 ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  let rem : ℂ := ∑ i : Fin k,
    if K.slotMat i = 0 then (0 : ℂ)
    else K.slotAmp i * ↑(Real.exp (-K.decayRate * t₀ ^ 2 * matrixEnergy (K.slotMat i)))
  have hsplit : thetaTotal K t₀ = zeroSlotAmp K + rem := by
    unfold thetaTotal zeroSlotAmp rem
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : K.slotMat i = 0
    · simp [h]
    · simp [h]
  have hrem_mul : t₀ * ‖rem‖ ≤ Bsum := by
    calc
      t₀ * ‖rem‖ ≤ t₀ * ∑ i : Fin k,
          ‖if K.slotMat i = 0 then (0 : ℂ)
            else K.slotAmp i *
              ↑(Real.exp (-K.decayRate * t₀ ^ 2 * matrixEnergy (K.slotMat i)))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt htpos)
      _ = ∑ i : Fin k, t₀ *
          ‖if K.slotMat i = 0 then (0 : ℂ)
            else K.slotAmp i *
              ↑(Real.exp (-K.decayRate * t₀ ^ 2 * matrixEnergy (K.slotMat i)))‖ :=
        Finset.mul_sum _ _ _
      _ ≤ Bsum := Finset.sum_le_sum fun i _ ↦ hB i t₀ ht1
  have hrem_half : ‖rem‖ ≤ δ / 2 := by
    have hmulδ : 2 * Bsum < t₀ * δ := by
      have hdiv := (div_lt_iff₀ hδ).mp (by linarith : 2 * Bsum / δ < t₀)
      linarith
    nlinarith
  have hnorm_low : δ / 2 ≤ ‖thetaTotal K t₀‖ := by
    have htri : ‖zeroSlotAmp K‖ ≤ ‖thetaTotal K t₀‖ + ‖rem‖ := by
      have hsub : zeroSlotAmp K = thetaTotal K t₀ - rem := eq_sub_of_add_eq hsplit.symm
      calc
        ‖zeroSlotAmp K‖ = ‖thetaTotal K t₀ - rem‖ := congrArg norm hsub
        _ ≤ ‖thetaTotal K t₀‖ + ‖rem‖ := norm_sub_le _ _
    linarith
  have htpow : t₀ ≤ t₀ ^ N := by
    simpa using pow_le_pow_right₀ ht1 hN
  have hlow_prod : t₀ * (δ / 2) ≤ t₀ ^ N * ‖thetaTotal K t₀‖ := by
    calc
      t₀ * (δ / 2) ≤ t₀ ^ N * (δ / 2) := mul_le_mul_of_nonneg_right htpow (by positivity)
      _ ≤ t₀ ^ N * ‖thetaTotal K t₀‖ :=
        mul_le_mul_of_nonneg_left hnorm_low (pow_nonneg (le_of_lt htpos) N)
  have hgtC : max C 0 < t₀ * (δ / 2) := by
    have hdiv := (div_lt_iff₀ hδ).mp (by linarith : 2 * max C 0 / δ < t₀)
    linarith
  have hub := hC t₀ ht1
  have hCmax : C ≤ max C 0 := le_max_left C 0
  linarith

/-- Continuity of `thetaTotal K` on `ℝ`. -/
theorem continuous_thetaTotal {m k : ℕ} (K : ThetaOrbitalKernel m k) :
    Continuous (thetaTotal K) := by
  classical
  have hsum : ∀ s : Finset (Fin k),
      Continuous fun t : ℝ ↦
        ∑ i ∈ s, K.slotAmp i * ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
    | insert a s ha ih =>
      have hterm : Continuous fun t : ℝ ↦
          K.slotAmp a * ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat a))) := by
        refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
        refine Real.continuous_exp.comp ?_
        exact (continuous_const.mul (continuous_pow 2)).mul continuous_const
      have hcongr : (fun t : ℝ ↦
          ∑ i ∈ insert a s,
            K.slotAmp i * ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i)))) =
          fun t : ℝ ↦
            K.slotAmp a * ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat a))) +
              ∑ i ∈ s,
                K.slotAmp i *
                  ↑(Real.exp (-K.decayRate * t ^ 2 * matrixEnergy (K.slotMat i))) := by
        ext t
        exact Finset.sum_insert ha
      rw [hcongr]
      exact hterm.add ih
  exact hsum Finset.univ

/-- Local Bochner integrability of `thetaTotal K` on every compact Siegel height interval `[1, T]`.
-/
theorem integrableOn_thetaTotal_Icc {m k : ℕ} (K : ThetaOrbitalKernel m k) (T : ℝ) :
    MeasureTheory.IntegrableOn (thetaTotal K) (Set.Icc 1 T) MeasureTheory.volume :=
  (continuous_thetaTotal K).integrableOn_Icc

/-- Identical vanishing and local Bochner integrability of the truncated singular Siegel integral
after Capelli regularization (`1 ≤ d`). -/
theorem integral_thetaSing_eq_zero {m k d : ℕ} (hd : 1 ≤ d)
    (K : ThetaOrbitalKernel m k) (T : ℝ) :
    MeasureTheory.IntegrableOn (thetaSing (capelliRegKernel d K))
        (Set.Icc 1 T) MeasureTheory.volume ∧
      (∫ t in Set.Icc 1 T, thetaSing (capelliRegKernel d K) t) = 0 := by
  have h0 : thetaSing (capelliRegKernel d K) = fun _ ↦ 0 :=
    funext (thetaSing_capelliReg_zero hd K)
  rw [h0]
  exact ⟨MeasureTheory.integrableOn_zero, MeasureTheory.integral_zero _ _⟩

/-- On every compact Siegel height interval `[1, T]`, both `thetaTotal` and `thetaReg` for
`capelliRegKernel d K` (`1 ≤ d`) are Bochner integrable and have equal integrals. -/
theorem integral_thetaTotal_eq_reg {m k d : ℕ} (hd : 1 ≤ d)
    (K : ThetaOrbitalKernel m k) (T : ℝ) :
    MeasureTheory.IntegrableOn (thetaTotal (capelliRegKernel d K))
        (Set.Icc 1 T) MeasureTheory.volume ∧
      MeasureTheory.IntegrableOn (thetaReg (capelliRegKernel d K))
        (Set.Icc 1 T) MeasureTheory.volume ∧
      (∫ t in Set.Icc 1 T, thetaTotal (capelliRegKernel d K) t) =
        ∫ t in Set.Icc 1 T, thetaReg (capelliRegKernel d K) t := by
  have htot := integrableOn_thetaTotal_Icc (capelliRegKernel d K) T
  have heq : thetaReg (capelliRegKernel d K) = thetaTotal (capelliRegKernel d K) :=
    funext fun t ↦ (thetaTotal_capelliReg_eq_reg hd K t).symm
  rw [heq]
  exact ⟨htot, htot, rfl⟩

/-- Linear period functional `I_reg ∘ P(C)` regularized by a central polynomial `P ∈ K[X]` acting
via a linear operator `C : V →ₗ[K] V`. -/
noncomputable def regularizedPeriod {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (Ireg : V →ₗ[K] K) (C : V →ₗ[K] V) (P : K[X]) : V →ₗ[K] K :=
  Ireg.comp (Polynomial.aeval C P)

/-- Eigenvalue factorization `regularizedPeriod Ireg C P φ = P.eval μ * Ireg φ` whenever
`C φ = μ • φ`. -/
theorem regularizedPeriod_eigenvec {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (Ireg : V →ₗ[K] K) (C : V →ₗ[K] V) (P : K[X]) {φ : V} {μ : K} (hφ : C φ = μ • φ) :
    regularizedPeriod Ireg C P φ = P.eval μ * Ireg φ := by
  rw [regularizedPeriod, LinearMap.comp_apply, aeval_smul_of_eigenvec C P hφ, map_smul,
    smul_eq_mul]

/-- Kudla–Rallis Capelli period recovery at `s₀ = (n - m) / 2` for `2 * m ≤ n`: `b_m(s₀) ≠ 0` and
`Ireg φ = b_m(s₀)⁻¹ * regularizedPeriod Ireg C (capelliEigenPoly K m) φ`. -/
theorem period_recovery_capelli {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] {n m : ℕ} (hnm : 2 * m ≤ n)
    (Ireg : V →ₗ[K] K) (C : V →ₗ[K] V) {φ : V}
    (hφ : C φ = siegelWeilPoint K n m • φ) :
    (capelliEigenPoly K m).eval (siegelWeilPoint K n m) ≠ 0 ∧
      regularizedPeriod Ireg C (capelliEigenPoly K m) φ =
        (capelliEigenPoly K m).eval (siegelWeilPoint K n m) * Ireg φ ∧
      Ireg φ =
        ((capelliEigenPoly K m).eval (siegelWeilPoint K n m))⁻¹ *
          regularizedPeriod Ireg C (capelliEigenPoly K m) φ := by
  have hne := eval_capelli_weil_ne_zero (K := K) hnm
  have hfac := regularizedPeriod_eigenvec Ireg C (capelliEigenPoly K m) hφ
  refine ⟨hne, hfac, ?_⟩
  rw [hfac, inv_mul_cancel_left₀ hne]

/-- Ichino shifted central period recovery at any principal-series character `χ₀`: the shifted
regularizer acts invertibly on `C φ = χ₀ • φ` and recovers `Ireg φ`. -/
theorem period_recovery_shifted {K : Type*} [Field K] [DecidableEq K]
    {V : Type*} [AddCommGroup V] [Module K V] (singSet : Finset K) (χ₀ : K)
    (Ireg : V →ₗ[K] K) (C : V →ₗ[K] V) {φ : V} (hφ : C φ = χ₀ • φ) :
    (shiftedCentralPoly K singSet χ₀).eval χ₀ ≠ 0 ∧
      regularizedPeriod Ireg C (shiftedCentralPoly K singSet χ₀) φ =
        (shiftedCentralPoly K singSet χ₀).eval χ₀ * Ireg φ ∧
      Ireg φ =
        ((shiftedCentralPoly K singSet χ₀).eval χ₀)⁻¹ *
          regularizedPeriod Ireg C (shiftedCentralPoly K singSet χ₀) φ := by
  have hne := eval_shiftedPoly_ne_zero singSet χ₀
  have hfac := regularizedPeriod_eigenvec Ireg C (shiftedCentralPoly K singSet χ₀) hφ
  refine ⟨hne, hfac, ?_⟩
  rw [hfac, inv_mul_cancel_left₀ hne]

/-- Measure-theoretic Bochner period recovery at `s₀ = (n - m) / 2` for `2 * m ≤ n`. -/
theorem bochner_period_recovery {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {n m : ℕ} (hnm : 2 * m ≤ n) {F : X → ℂ} (hF : MeasureTheory.Integrable F μ) :
    (capelliEigenPoly ℂ m).eval (siegelWeilPoint ℂ n m) ≠ 0 ∧
      MeasureTheory.Integrable
        (fun x ↦ (capelliEigenPoly ℂ m).eval (siegelWeilPoint ℂ n m) * F x) μ ∧
      (∫ x, (capelliEigenPoly ℂ m).eval (siegelWeilPoint ℂ n m) * F x ∂μ) =
        (capelliEigenPoly ℂ m).eval (siegelWeilPoint ℂ n m) * ∫ x, F x ∂μ ∧
      (∫ x, F x ∂μ) =
        ((capelliEigenPoly ℂ m).eval (siegelWeilPoint ℂ n m))⁻¹ *
          ∫ x, (capelliEigenPoly ℂ m).eval (siegelWeilPoint ℂ n m) * F x ∂μ := by
  have hne := eval_capelli_weil_ne_zero (K := ℂ) hnm
  have hint := MeasureTheory.integral_const_mul
    ((capelliEigenPoly ℂ m).eval (siegelWeilPoint ℂ n m)) F (μ := μ)
  refine ⟨hne, hF.const_mul _, hint, ?_⟩
  rw [hint, inv_mul_cancel_left₀ hne]

/-! ### 4. Concrete `Fin 2` and `Fin 3` Ground Producers and Evaluations -/

/-- Rank-1 singular `2 × 2` Hermitian matrix `diag(1, 0)` over `ℂ`. -/
def singDiagSlot : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Nonsingular positive-definite `2 × 2` Hermitian matrix `[[2, 1], [1, 2]]` with `det = 3`. -/
def nonsingPosSlot : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![2, 1], ![1, 2]]

/-- Nonsingular complex `2 × 2` Hermitian matrix `[[3, i], [-i, 2]]` with `det = 5`. -/
def nonsingHermSlot : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![3, Complex.I], ![-Complex.I, 2]]

/-- Standalone witness that `singDiagSlot` is a singular slot (`det = 0`). -/
theorem isSingular_singDiagSlot : IsSingularSlot singDiagSlot := by
  unfold IsSingularSlot singDiagSlot
  rw [Matrix.det_fin_two]
  norm_num

/-- Standalone witness that `nonsingHermSlot` is Hermitian. -/
theorem isHerm_nonsingHermSlot : nonsingHermSlot.IsHermitian := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [nonsingHermSlot]
    · simp [nonsingHermSlot]
  · fin_cases j
    · simp [nonsingHermSlot]
    · simp [nonsingHermSlot]

/-- Standalone witness that `nonsingHermSlot` is a nonsingular slot (`det = 5 ≠ 0`). -/
theorem isNonsing_nonsingHerm : IsNonsingularSlot nonsingHermSlot := by
  unfold IsNonsingularSlot nonsingHermSlot
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring_nf
  rw [Complex.I_sq]
  norm_num

/-- Ground verification of singularity, nonsingularity, determinant `3`, and Hermitian symmetry for
`singDiagSlot`, `nonsingPosSlot`, and `nonsingHermSlot`. -/
theorem slot_matrices_ground :
    IsSingularSlot singDiagSlot ∧
      IsNonsingularSlot nonsingPosSlot ∧
      nonsingPosSlot.det = 3 ∧
      nonsingHermSlot.IsHermitian := by
  refine ⟨isSingular_singDiagSlot, ?_, ?_, isHerm_nonsingHermSlot⟩
  · unfold IsNonsingularSlot nonsingPosSlot
    rw [Matrix.det_fin_two]
    norm_num
  · unfold nonsingPosSlot
    rw [Matrix.det_fin_two]
    norm_num

/-- Ground evaluation of `archCapelliOp` and `fourierSlotAct` on `singDiagSlot` and
`nonsingPosSlot`. -/
theorem capelli_slot_ground :
    archCapelliOp singDiagSlot 1 = 0 ∧
      archCapelliOp nonsingPosSlot 1 ≠ 0 ∧
      fourierSlotAct 1 singDiagSlot 1 = 0 ∧
      fourierSlotAct 1 nonsingPosSlot 1 = -12 * (Real.pi : ℂ) ^ 2 := by
  have hmat := slot_matrices_ground
  refine ⟨archCapelliOp_kill_sing hmat.1, archCapelliOp_ne_zero hmat.2.1,
    fourierSlotAct_kill_sing hmat.1 (le_refl 1) 1, ?_⟩
  unfold fourierSlotAct
  rw [hmat.2.2.1, pow_one, mul_one]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- First ground `ThetaOrbitalKernel 2 2` mixing the rank-1 singular slot `singDiagSlot` and the
rank-2 nonsingular slot `nonsingPosSlot` with distinct amplitudes `![2, 5]` and rate `1 / 2`. -/
noncomputable def genusTwoMixedKernel : ThetaOrbitalKernel 2 2 where
  slotMat := ![singDiagSlot, nonsingPosSlot]
  slotAmp := ![2, 5]
  decayRate := 1 / 2

/-- Standalone Siegel-positivity witness for `genusTwoMixedKernel`. -/
theorem isSiegelPos_mixedKernel : IsSiegelPositive genusTwoMixedKernel := by
  refine ⟨by omega, ?_⟩
  simp [genusTwoMixedKernel]

/-- Ground verification exercising every field of `genusTwoMixedKernel`. -/
theorem genusTwoMixedKernel_ground :
    IsSiegelPositive genusTwoMixedKernel ∧
      (genusTwoMixedKernel.slotMat 0).det = 0 ∧
      (genusTwoMixedKernel.slotMat 1).det = 3 ∧
      genusTwoMixedKernel.slotAmp 0 ≠ genusTwoMixedKernel.slotAmp 1 := by
  have hmat := slot_matrices_ground
  refine ⟨isSiegelPos_mixedKernel, hmat.1, hmat.2.2.1, ?_⟩
  simp [genusTwoMixedKernel]

/-- Ground verification of singular theta annihilation and Siegel rapid decay for
`capelliRegKernel 1 genusTwoMixedKernel`. -/
theorem genusTwoMixed_reg_ground :
    thetaSing (capelliRegKernel 1 genusTwoMixedKernel) 1 = 0 ∧
      ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ t : ℝ, 1 ≤ t → t ^ N * ‖thetaTotal (capelliRegKernel 1 genusTwoMixedKernel) t‖ ≤ C :=
  ⟨thetaSing_capelliReg_zero (le_refl 1) genusTwoMixedKernel 1,
    theta_capelliReg_rapid_decay genusTwoMixedKernel_ground.1 (le_refl 1)⟩

/-- Second ground `ThetaOrbitalKernel 2 3` combining the zero slot `0`, rank-1 `singDiagSlot`, and
rank-2 `nonsingHermSlot` with distinct amplitudes `![1, 3, -2]` and rate `1`. -/
noncomputable def genusTwoCuspKernel : ThetaOrbitalKernel 2 3 where
  slotMat := ![0, singDiagSlot, nonsingHermSlot]
  slotAmp := ![1, 3, -2]
  decayRate := 1

/-- Ground verification exercising every field of `genusTwoCuspKernel`. -/
theorem genusTwoCuspKernel_ground :
    IsSiegelPositive genusTwoCuspKernel ∧
      zeroSlotAmp genusTwoCuspKernel = 1 ∧
      genusTwoCuspKernel.slotAmp 1 = 3 ∧
      (genusTwoCuspKernel.slotMat 2).det = 5 := by
  refine ⟨⟨by omega, by simp [genusTwoCuspKernel]⟩, ?_, rfl, ?_⟩
  · classical
    unfold zeroSlotAmp genusTwoCuspKernel
    rw [Fin.sum_univ_three]
    have h1 : singDiagSlot ≠ 0 := by
      intro h
      have h00 := congrFun (congrFun h 0) 0
      simp [singDiagSlot] at h00
    have h2 : nonsingHermSlot ≠ 0 := by
      intro h
      have h00 := congrFun (congrFun h 0) 0
      simp [nonsingHermSlot] at h00
    simp [h1, h2]
  · simp only [genusTwoCuspKernel, Matrix.cons_val, nonsingHermSlot, Matrix.det_fin_two,
      Matrix.of_apply]
    ring_nf
    rw [Complex.I_sq]
    norm_num

/-- Ground cusp-obstruction and regularization contrast on `genusTwoCuspKernel`: unregularized
`thetaTotal` fails rapid decay while `capelliRegKernel 1` kills the singular theta sum. -/
theorem genusTwoCusp_obstruction :
    (¬ ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → t ^ 1 * ‖thetaTotal genusTwoCuspKernel t‖ ≤ C) ∧
      thetaSing (capelliRegKernel 1 genusTwoCuspKernel) 2 = 0 := by
  have hg := genusTwoCuspKernel_ground
  refine ⟨not_rapid_decay_of_zeroSlot hg.1.2 ?_ (le_refl 1),
    thetaSing_capelliReg_zero (le_refl 1) genusTwoCuspKernel 2⟩
  rw [hg.2.1]
  exact one_ne_zero

/-- Concrete evaluation of `siegelWeilPoint` and `capelliEigenPoly` at `(n, m) = (5, 2)`
(`s₀ = 3 / 2`, `b₂(3 / 2) = 15 / 4`) and `(n, m) = (4, 2)` (`s₀ = 1`, `b₂(1) = 2`). -/
theorem weilPoint_five_four_two :
    siegelWeilPoint ℚ 5 2 = 3 / 2 ∧
      (capelliEigenPoly ℚ 2).eval (siegelWeilPoint ℚ 5 2) = 15 / 4 ∧
      siegelWeilPoint ℚ 4 2 = 1 ∧
      (capelliEigenPoly ℚ 2).eval (siegelWeilPoint ℚ 4 2) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold siegelWeilPoint
    simp only [invOf_eq_inv]
    norm_num
  · rw [eval_capelliPoly_weilPoint, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  · unfold siegelWeilPoint
    simp only [invOf_eq_inv]
    norm_num
  · rw [eval_capelliPoly_weilPoint, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num

/-- Concrete Ichino complementary-range evaluation at `(n, m) = (4, 3)` (`s₀ = 1 / 2`): the pure
Capelli polynomial vanishes resonantly whereas Ichino's shifted central regularizer over
`rankSingSet ℚ 3` evaluates to `3 ≠ 0`. -/
theorem ichino_four_three_ground :
    siegelWeilPoint ℚ 4 3 = 1 / 2 ∧
      (capelliEigenPoly ℚ 3).eval (siegelWeilPoint ℚ 4 3) = 0 ∧
      (shiftedCentralPoly ℚ (rankSingSet ℚ 3) (siegelWeilPoint ℚ 4 3)).eval
        (siegelWeilPoint ℚ 4 3) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold siegelWeilPoint
    simp only [invOf_eq_inv]
    norm_num
  · rw [eval_capelliPoly_weilPoint, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
    norm_num
  · have hnot : siegelWeilPoint ℚ 4 3 ∉ rankSingSet ℚ 3 :=
      weilPoint_notMem_rankSingSet (by omega)
    rw [shiftedPoly_of_notMem hnot, rankSingSet, Finset.prod_image]
    · rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
      unfold siegelWeilPoint rankSingPoint
      simp only [invOf_eq_inv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      norm_num
    · intro a _ b _ hab
      simp only [rankSingPoint, invOf_eq_inv] at hab
      have hsub : (a : ℚ) - (3 : ℚ) = (b : ℚ) - (3 : ℚ) :=
        mul_right_cancel₀ (inv_ne_zero (two_ne_zero (α := ℚ))) hab
      exact Nat.cast_injective (sub_left_inj.mp hsub)

/-- Non-scalar three-mode Casimir operator on `Fin 3 → ℚ` with singular eigenvalues `-1, 0` and
Siegel principal-series eigenvalue `3 / 2` corresponding to `(n, m) = (5, 2)`. -/
def threeModeCasimir : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![-v 0, 0, (3 / 2 : ℚ) * v 2]
  map_add' u w := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
    · simp
      ring
  map_smul' r u := by
    ext i
    fin_cases i
    · simp
    · simp
    · simp
      ring

/-- Three-mode linear period functional `v ↦ v 0 + 2 * v 1 + 4 * v 2` on `Fin 3 → ℚ`. -/
def threeModePeriod : (Fin 3 → ℚ) →ₗ[ℚ] ℚ where
  toFun v := v 0 + 2 * v 1 + 4 * v 2
  map_add' u w := by
    dsimp
    ring
  map_smul' r u := by
    dsimp
    ring

/-- Ground period recovery on `Fin 3 → ℚ`: `capelliEigenPoly ℚ 2` evaluates to `15 / 4 ≠ 0` at
`s₀(5, 2)`, kills singular modes `![7, -3, 0]`, scales `![0, 0, 1]` by `15 / 4`, and recovers
`4 = threeModePeriod ![0, 0, 1]` from `![7, -3, 1]`. -/
theorem threeMode_period_ground :
    (capelliEigenPoly ℚ 2).eval (siegelWeilPoint ℚ 5 2) ≠ 0 ∧
      regularizedPeriod threeModePeriod threeModeCasimir (capelliEigenPoly ℚ 2) ![7, -3, 0] = 0 ∧
      regularizedPeriod threeModePeriod threeModeCasimir (capelliEigenPoly ℚ 2) ![0, 0, 1] = 15 ∧
      ((capelliEigenPoly ℚ 2).eval (siegelWeilPoint ℚ 5 2))⁻¹ *
          regularizedPeriod threeModePeriod threeModeCasimir (capelliEigenPoly ℚ 2) ![7, -3, 1] =
        4 := by
  have hpoly : Polynomial.aeval threeModeCasimir (capelliEigenPoly ℚ 2) =
      (threeModeCasimir + 1) * threeModeCasimir := by
    rw [capelliEigenPoly_two, map_mul, map_add, Polynomial.aeval_X, map_one]
  have hne52 : (capelliEigenPoly ℚ 2).eval (siegelWeilPoint ℚ 5 2) ≠ 0 := by
    rw [weilPoint_five_four_two.2.1]
    norm_num
  refine ⟨hne52, ?_, ?_, ?_⟩
  · rw [regularizedPeriod, LinearMap.comp_apply, hpoly, mul_apply_eq_comp,
      LinearMap.add_apply, one_apply_eq_self]
    simp [threeModeCasimir, threeModePeriod]
  · rw [regularizedPeriod, LinearMap.comp_apply, hpoly, mul_apply_eq_comp,
      LinearMap.add_apply, one_apply_eq_self]
    simp [threeModeCasimir, threeModePeriod]
    norm_num
  · rw [weilPoint_five_four_two.2.1, regularizedPeriod, LinearMap.comp_apply, hpoly,
      mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self]
    simp [threeModeCasimir, threeModePeriod]
    norm_num

end RepresentationTheory.WeilRepresentation.RegularizedSlotVanish
