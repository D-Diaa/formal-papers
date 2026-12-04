module

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Algebra.Group.ForwardDiff

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Off-Node Fornberg Formulas, Symmetric-Pair Stencils, and Interpolatory Cell Quadrature

This module extends `PaperLib.NumericalAnalysis.FiniteDifference.Stencil` and
`PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation` with:

1. **Off-node Fornberg weights and operators**: evaluation of the `k`-th derivative of the
   nodal Lagrange interpolant at an arbitrary evaluation point `y : K` (not necessarily a stencil
   node), polynomial exactness for degrees `< Fintype.card ι`, uniqueness by polynomial exactness,
   row-sum identities, and affine covariance in `(x, y)`.
2. **Symmetric-pair uniform stencils**: the `2 * p`-node stencil `{-p + 1, ..., p}` indexed by
   `Fin (2 * p)`, with uniform weights `uniformDiffWeight p k q j` (`\gamma^{k,q}_{p,j}`), the
   step-scaled difference operator `uniformDiffOp`, explicit weights for `p = 1`, and the
   exact top-order `(2 * p - 1)` binomial/forward-difference identity.
3. **Interpolatory subcell quadrature on symmetric-pair stencils**: shift- and step-independent
   weights `uniformCellQuadWeight p j l` integrating Lagrange basis polynomials over cell
   `[j - 1, j]`, bridging to `Quadrature.interpolatoryUnitRule`, polynomial exactness on
   `[x₀ + (j - 1) h, x₀ + j h]`, and closed-form rational weights for `p = 1` (trapezoidal) and
   `p = 2` (fourth-order subcell rules).
4. **Nontriviality and sharpness witnesses**: separation at degree `2 * p` and explicit `p = 1, 2`
   witnesses.

## Main declarations

* `NumericalAnalysis.fornbergWeight`, `NumericalAnalysis.fornbergEval`,
  `NumericalAnalysis.fornbergEval_linearMap`, `NumericalAnalysis.eq_fornbergWeight_of_eval_poly`,
  `NumericalAnalysis.fornbergEval_poly`, `NumericalAnalysis.sum_fornbergWeight_zero`,
  `NumericalAnalysis.sum_fornbergWeight_pos`, `NumericalAnalysis.fornbergWeight_affine`.
* `NumericalAnalysis.symmStencilOffset`, `NumericalAnalysis.symmStencilNodes`,
  `NumericalAnalysis.uniformDiffWeight`, `NumericalAnalysis.uniformDiffOp`,
  `NumericalAnalysis.uniformDiffOp_poly`, `NumericalAnalysis.uniformDiffWeight_one_zero_half`,
  `NumericalAnalysis.uniformDiffWeight_one_one`, `NumericalAnalysis.uniformDiffWeight_topOrder`,
  `NumericalAnalysis.uniformDiffOp_topOrder_eq_fwdDiff_iter`.
* `NumericalAnalysis.uniformCellQuadWeight`, `NumericalAnalysis.uniformCellQuadOp`,
  `NumericalAnalysis.uniformCellQuadWeight_eq_interpolatoryUnitRule`,
  `NumericalAnalysis.sum_uniformCellQuadWeight`, `NumericalAnalysis.uniformCellQuadOp_poly`,
  `NumericalAnalysis.uniformCellQuadWeight_one_one`,
  `NumericalAnalysis.uniformCellQuadWeight_two_zero`,
  `NumericalAnalysis.uniformCellQuadWeight_two_one`,
  `NumericalAnalysis.uniformCellQuadWeight_two_two`.
-/

@[expose] public section

open scoped Matrix Polynomial fwdDiff

namespace NumericalAnalysis

private theorem derivative_iterate_eq_zero_of_degree_lt' {R : Type*} [CommSemiring R] :
    ∀ {k : ℕ} {p : R[X]}, p.degree < (k : ℕ) → Polynomial.derivative^[k] p = 0
  | 0, p, hp => by
      have hp0 : p = 0 := Polynomial.degree_eq_bot.mp (by
        rcases eq_or_ne p.degree ⊥ with hbot | hne
        · exact hbot
        · exfalso; rcases WithBot.ne_bot_iff_exists.mp hne with ⟨d, hd⟩; simp [← hd] at hp)
      simp [hp0]
  | k + 1, p, hp => by
      rw [Function.iterate_succ_apply]
      by_cases hp0 : p = 0
      · subst hp0; exact derivative_iterate_eq_zero_of_degree_lt' (k := k) (by simp)
      · have hdeg_le : p.degree ≤ (k : ℕ) := by
          rcases WithBot.ne_bot_iff_exists.mp (Polynomial.degree_ne_bot.mpr hp0) with ⟨d, hd⟩
          rw [← hd] at hp ⊢
          exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp))
        exact derivative_iterate_eq_zero_of_degree_lt'
          (lt_of_lt_of_le (Polynomial.degree_derivative_lt hp0) hdeg_le)

private theorem derivative_iterate_comp_affine' {R : Type*} [CommSemiring R] (a b : R) :
    ∀ (k : ℕ) (p : R[X]),
      Polynomial.derivative^[k] (p.comp (Polynomial.C b + Polynomial.C a * Polynomial.X)) =
        Polynomial.C (a ^ k) *
          (Polynomial.derivative^[k] p).comp (Polynomial.C b + Polynomial.C a * Polynomial.X)
  | 0, p => by simp
  | k + 1, p => by
      rw [Function.iterate_succ_apply', derivative_iterate_comp_affine' a b k p,
        Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_C, Polynomial.derivative_C_mul, Polynomial.derivative_X,
        mul_one, zero_add, Function.iterate_succ_apply', pow_succ, map_mul]
      ring

private theorem basis_affine_comp' {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → F) (c : F) {h : F} (hh : h ≠ 0) (j : ι) :
    (Lagrange.basis s (fun i ↦ c + h * x i) j).comp
        (Polynomial.C c + Polynomial.C h * Polynomial.X) =
      Lagrange.basis s x j := by
  simp only [Lagrange.basis, Lagrange.basisDivisor]
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  have hsub : (c + h * x j) - (c + h * x i) = h * (x j - x i) := by ring
  have hpoly : Polynomial.C c + Polynomial.C h * Polynomial.X - Polynomial.C (c + h * x i) =
      Polynomial.C h * (Polynomial.X - Polynomial.C (x i)) := by
    simp only [map_add, map_mul, mul_sub]; ring
  rw [hsub, hpoly, mul_inv_rev, map_mul, ← mul_assoc, mul_assoc (Polynomial.C (x j - x i)⁻¹),
    ← map_mul, inv_mul_cancel₀ hh, map_one, mul_one]

private theorem derivative_iterate_eq_factorial_mul_coeff {R : Type*} [CommRing R] :
    ∀ (n : ℕ) {p : R[X]}, p.natDegree ≤ n → ∀ y : R,
      (Polynomial.derivative^[n] p).eval y = (n.factorial : R) * p.coeff n
  | 0, p, hp, y => by
      rw [Function.iterate_zero_apply, Polynomial.eq_C_of_natDegree_le_zero hp, Polynomial.eval_C,
        Nat.factorial_zero, Nat.cast_one, one_mul, Polynomial.coeff_C_zero]
  | n + 1, p, hp, y => by
      have hderiv_deg : p.derivative.natDegree ≤ n :=
        (Polynomial.natDegree_derivative_le p).trans (by omega)
      rw [Function.iterate_succ_apply,
        derivative_iterate_eq_factorial_mul_coeff n hderiv_deg y,
        Polynomial.coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      ring

/-! ### Off-Node Fornberg Weights and Evaluation Operators -/

section OffNodeFornberg

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Off-node Fornberg weight for the `k`-th derivative at an arbitrary evaluation point `y : K`
on stencil `x : ι → K`. -/
noncomputable def fornbergWeight (x : ι → K) (k : ℕ) (y : K) (j : ι) : K :=
  (Polynomial.derivative^[k] (Lagrange.basis Finset.univ x j)).eval y

theorem fornbergWeight_def (x : ι → K) (k : ℕ) (y : K) (j : ι) :
    fornbergWeight x k y j =
      (Polynomial.derivative^[k] (Lagrange.basis Finset.univ x j)).eval y :=
  rfl

@[simp, grind =]
theorem fornbergWeight_apply (x : ι → K) (k : ℕ) (y : K) (j : ι) :
    fornbergWeight x k y j =
      (Polynomial.derivative^[k] (Lagrange.basis Finset.univ x j)).eval y :=
  rfl

/-- Evaluating `fornbergWeight` at a stencil node `x i` recovers the `(i, j)`-entry of
`fornbergDiffMatrix x k`. -/
theorem fornbergWeight_node (x : ι → K) (k : ℕ) (i j : ι) :
    fornbergWeight x k (x i) j = fornbergDiffMatrix x k i j :=
  rfl

/-- Zeroth-order Fornberg weight equals the Lagrange basis value at `y`. -/
theorem fornbergWeight_zero (x : ι → K) (y : K) (j : ι) :
    fornbergWeight x 0 y j = (Lagrange.basis Finset.univ x j).eval y :=
  rfl

/-- On an injective stencil, zeroth-order weights at stencil nodes form the Kronecker delta. -/
theorem fornbergWeight_zero_node {x : ι → K} (hx : Function.Injective x) (i j : ι) :
    fornbergWeight x 0 (x i) j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ i)]
  · simp [hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]

/-- Linear finite-difference / interpolation operator `∑ j, fornbergWeight x k y j • u j` acting
on module-valued nodal data `u : ι → E`. -/
noncomputable def fornbergEval {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (k : ℕ) (y : K) (u : ι → E) : E :=
  ∑ j : ι, fornbergWeight x k y j • u j

theorem fornbergEval_def {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (k : ℕ) (y : K) (u : ι → E) :
    fornbergEval x k y u = ∑ j : ι, fornbergWeight x k y j • u j :=
  rfl

@[simp, grind =]
theorem fornbergEval_apply {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (k : ℕ) (y : K) (u : ι → E) :
    fornbergEval x k y u = ∑ j : ι, fornbergWeight x k y j • u j :=
  rfl

theorem fornbergEval_zero_vec {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (k : ℕ) (y : K) :
    fornbergEval x k y (0 : ι → E) = 0 := by
  simp

theorem fornbergEval_add {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (k : ℕ) (y : K) (u v : ι → E) :
    fornbergEval x k y (u + v) = fornbergEval x k y u + fornbergEval x k y v := by
  simp only [fornbergEval_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem fornbergEval_sub {E : Type*} [AddCommGroup E] [Module K E]
    (x : ι → K) (k : ℕ) (y : K) (u v : ι → E) :
    fornbergEval x k y (u - v) = fornbergEval x k y u - fornbergEval x k y v := by
  simp only [fornbergEval_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem fornbergEval_smul {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (k : ℕ) (y : K) (c : K) (u : ι → E) :
    fornbergEval x k y (c • u) = c • fornbergEval x k y u := by
  simp only [fornbergEval_def, Pi.smul_apply, Finset.smul_sum, smul_comm c]

/-- Linear maps commute with `fornbergEval`. -/
theorem fornbergEval_linearMap {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module K E] [Module K F] (L : E →ₗ[K] F) (x : ι → K) (k : ℕ) (y : K) (u : ι → E) :
    L (fornbergEval x k y u) = fornbergEval x k y (fun j ↦ L (u j)) := by
  simp only [fornbergEval_def, map_sum, map_smul]

/-- For scalar nodal data, evaluating `fornbergEval` at stencil node `x i` agrees with matrix
multiplication by `fornbergDiffMatrix x k`. -/
theorem fornbergEval_node_eq_mulVec (x : ι → K) (k : ℕ) (u : ι → K) (i : ι) :
    fornbergEval x k (x i) u = (fornbergDiffMatrix x k *ᵥ u) i := by
  simp only [fornbergEval_apply, fornbergWeight_node, Matrix.mulVec, dotProduct, smul_eq_mul]

/-- Evaluating `fornbergEval x k y u` on scalar data equals the `k`-th derivative at `y` of the
Lagrange interpolant `lagrangeInterpLinearMap x u`. -/
theorem fornbergEval_eq_derivative_lagrangeInterp (x : ι → K) (k : ℕ) (y : K) (u : ι → K) :
    fornbergEval x k y u = (Polynomial.derivative^[k] (lagrangeInterpLinearMap x u).1).eval y := by
  rw [lagrangeInterpLinearMap_derivative_iterate_eval, fornbergEval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fornbergWeight_apply, smul_eq_mul, mul_comm]

/-- **Uniqueness of off-node Fornberg weights**: any weight family differentiating every polynomial
of degree `< Fintype.card ι` to order `k` at `y` must equal `fornbergWeight x k y`. -/
theorem eq_fornbergWeight_of_eval_poly {x : ι → K} (hx : Function.Injective x) {k : ℕ} {y : K}
    {w : ι → K}
    (hw : ∀ p : K[X], p.degree < Fintype.card ι →
      ∑ j : ι, w j * p.eval (x j) = (Polynomial.derivative^[k] p).eval y) :
    w = fornbergWeight x k y := by
  ext j
  let ℓ : K[X] := (lagrangeInterpLinearMap x (Pi.single j 1)).1
  have hdeg : ℓ.degree < Fintype.card ι :=
    Polynomial.mem_degreeLT.mp (lagrangeInterpLinearMap x (Pi.single j 1)).2
  have hℓ : ℓ = Lagrange.basis Finset.univ x j := lagrangeInterpLinearMap_single x j
  have hsum := hw ℓ hdeg
  rw [hℓ] at hsum
  have hnode : ∀ i : ι, (Lagrange.basis Finset.univ x j).eval (x i) = if i = j then 1 else 0 :=
    fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ i)]
      · simp [hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
  simp only [hnode, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at hsum
  exact hsum

/-- **Polynomial exactness at an arbitrary evaluation point `y`**: on an injective stencil `x`,
`fornbergEval x k y` differentiates every polynomial of degree `< Fintype.card ι` exactly at `y`.
-/
theorem fornbergEval_poly {x : ι → K} (hx : Function.Injective x) (k : ℕ) (y : K)
    {p : K[X]} (hp : p.degree < Fintype.card ι) :
    fornbergEval x k y (fun j ↦ p.eval (x j)) = (Polynomial.derivative^[k] p).eval y := by
  let q : Polynomial.degreeLT K (Fintype.card ι) := ⟨p, Polynomial.mem_degreeLT.mpr hp⟩
  rw [fornbergEval_eq_derivative_lagrangeInterp]
  have hq : lagrangeInterpLinearMap x (polyEvalLinearMap x q) = q :=
    lagrangeInterpLinearMap_polyEval hx q
  change (Polynomial.derivative^[k] (lagrangeInterpLinearMap x (polyEvalLinearMap x q)).1).eval y =
    (Polynomial.derivative^[k] p).eval y
  rw [hq]

/-- Module-valued polynomial exactness for `fornbergEval`. -/
theorem fornbergEval_smul_poly {E : Type*} [AddCommMonoid E] [Module K E]
    {x : ι → K} (hx : Function.Injective x) (k : ℕ) (y : K)
    {p : K[X]} (hp : p.degree < Fintype.card ι) (c : E) :
    fornbergEval x k y (fun j ↦ p.eval (x j) • c) =
      (Polynomial.derivative^[k] p).eval y • c := by
  have hlin : (fun j ↦ p.eval (x j) • c) =
      (fun j ↦ LinearMap.toSpanSingleton K E c (p.eval (x j))) := rfl
  rw [hlin, ← fornbergEval_linearMap, fornbergEval_poly hx k y hp,
    LinearMap.toSpanSingleton_apply]

/-- Zeroth-order weight sum equals `1` on any nonempty injective stencil. -/
theorem sum_fornbergWeight_zero [Nonempty ι] {x : ι → K} (hx : Function.Injective x) (y : K) :
    ∑ j : ι, fornbergWeight x 0 y j = 1 := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hdeg : (1 : K[X]).degree < Fintype.card ι := by
    simpa [Polynomial.degree_one] using WithBot.coe_lt_coe.mpr hpos
  simpa [fornbergEval_apply] using fornbergEval_poly hx 0 y hdeg

/-- Positive-order weight sum equals `0` on any nonempty injective stencil. -/
theorem sum_fornbergWeight_pos [Nonempty ι] {x : ι → K} (hx : Function.Injective x)
    {k : ℕ} (hk : 0 < k) (y : K) :
    ∑ j : ι, fornbergWeight x k y j = 0 := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hdeg : (1 : K[X]).degree < Fintype.card ι := by
    simpa [Polynomial.degree_one] using WithBot.coe_lt_coe.mpr hpos
  have hev := fornbergEval_poly hx k y hdeg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hzero : Polynomial.derivative^[m + 1] (1 : K[X]) = 0 := by
    rw [Function.iterate_succ_apply, Polynomial.derivative_one]
    exact derivative_iterate_eq_zero_of_degree_lt' (by simp)
  simpa [fornbergEval_apply, hzero] using hev

/-- Constant vectors are annihilated by positive-order `fornbergEval`. -/
theorem fornbergEval_const [Nonempty ι] {E : Type*} [AddCommMonoid E] [Module K E]
    {x : ι → K} (hx : Function.Injective x) {k : ℕ} (hk : 0 < k) (y : K) (c : E) :
    fornbergEval x k y (fun _ ↦ c) = 0 := by
  rw [fornbergEval_apply, ← Finset.sum_smul, sum_fornbergWeight_pos hx hk y, zero_smul]

/-- Constant vectors are reproduced by zeroth-order `fornbergEval`. -/
theorem fornbergEval_zero_const [Nonempty ι] {E : Type*} [AddCommMonoid E] [Module K E]
    {x : ι → K} (hx : Function.Injective x) (y : K) (c : E) :
    fornbergEval x 0 y (fun _ ↦ c) = c := by
  rw [fornbergEval_apply, ← Finset.sum_smul, sum_fornbergWeight_zero hx y, one_smul]

/-- **Affine covariance of off-node Fornberg weights**: under `t ↦ c + h * t` (`h ≠ 0`),
weights of derivative order `k` scale by `h⁻¹ ^ k`. -/
theorem fornbergWeight_affine (x : ι → K) (c : K) {h : K} (hh : h ≠ 0) (k : ℕ) (y : K) (j : ι) :
    fornbergWeight (fun i ↦ c + h * x i) k (c + h * y) j =
      (h⁻¹ ^ k) * fornbergWeight x k y j := by
  have hcomp := congrArg Polynomial.derivative^[k] (basis_affine_comp' Finset.univ x c hh j)
  rw [derivative_iterate_comp_affine' h c k] at hcomp
  have hev := congrArg (Polynomial.eval y) hcomp
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X] at hev
  rw [fornbergWeight_apply, fornbergWeight_apply, ← hev, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hh, one_pow, one_mul]

/-- Affine scaling identity for `fornbergEval` under `t ↦ c + h * t` (`h ≠ 0`). -/
theorem fornbergEval_affine {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (c : K) {h : K} (hh : h ≠ 0) (k : ℕ) (y : K) (u : ι → E) :
    fornbergEval (fun i ↦ c + h * x i) k (c + h * y) u = (h⁻¹ ^ k) • fornbergEval x k y u := by
  simp only [fornbergEval_apply, fornbergWeight_affine x c hh k y, Finset.smul_sum, smul_smul]

/-- Reindexing invariance of off-node Fornberg weights under a bijection `e : ι' ≃ ι`. -/
theorem fornbergWeight_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (x : ι → K) (e : ι' ≃ ι) (k : ℕ) (y : K) (j : ι') :
    fornbergWeight (x ∘ e) k y j = fornbergWeight x k y (e j) := by
  have hbasis : Lagrange.basis Finset.univ (x ∘ e) j = Lagrange.basis Finset.univ x (e j) := by
    simp only [Lagrange.basis, Function.comp_apply]
    refine Finset.prod_bij (fun a _ ↦ e a) ?_ ?_ ?_ ?_
    · intro a ha; exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp ha).1 (e.injective h), Finset.mem_univ _⟩
    · intro a₁ _ a₂ _ h; exact e.injective h
    · intro b hb
      refine ⟨e.symm b, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 ?_,
        Finset.mem_univ _⟩, e.apply_symm_apply b⟩
      simpa using congrArg e h
    · intro _ _; rfl
  simp [fornbergWeight_apply, hbasis]

end OffNodeFornberg

/-! ### Symmetric-Pair Uniform Stencils and Undivided Differences -/

section SymmetricUniformStencil

/-- Integer offset `(j : ℤ) + 1 - p` mapping `j : Fin (2 * p)` bijectively onto `{-p + 1, ..., p}`.
-/
def symmStencilOffset (p : ℕ) (j : Fin (2 * p)) : ℤ :=
  (j : ℤ) + 1 - p

theorem symmStencilOffset_def (p : ℕ) (j : Fin (2 * p)) :
    symmStencilOffset p j = (j : ℤ) + 1 - p :=
  rfl

@[simp, grind =]
theorem symmStencilOffset_apply (p : ℕ) (j : Fin (2 * p)) :
    symmStencilOffset p j = (j : ℤ) + 1 - p :=
  rfl

theorem symmStencilOffset_mem_Icc (p : ℕ) (j : Fin (2 * p)) :
    -(p : ℤ) + 1 ≤ symmStencilOffset p j ∧ symmStencilOffset p j ≤ p := by
  rw [symmStencilOffset_apply]
  omega

theorem injective_symmStencilOffset (p : ℕ) : Function.Injective (symmStencilOffset p) := by
  intro j₁ j₂ h
  rw [symmStencilOffset_apply, symmStencilOffset_apply] at h
  exact Fin.ext (by omega)

theorem symmStencilOffset_one_zero : symmStencilOffset 1 0 = 0 := by
  simp [symmStencilOffset_apply]

theorem symmStencilOffset_one_one : symmStencilOffset 1 1 = 1 := by
  simp [symmStencilOffset_apply]

/-- Normalized stencil nodes `j ↦ ((j : ℤ) + 1 - p : K)` in any ring `K`. -/
def symmStencilNodes {K : Type*} [Ring K] (p : ℕ) (j : Fin (2 * p)) : K :=
  (symmStencilOffset p j : K)

theorem symmStencilNodes_def {K : Type*} [Ring K] (p : ℕ) (j : Fin (2 * p)) :
    symmStencilNodes (K := K) p j = (symmStencilOffset p j : K) :=
  rfl

@[simp, grind =]
theorem symmStencilNodes_apply {K : Type*} [Ring K] (p : ℕ) (j : Fin (2 * p)) :
    symmStencilNodes (K := K) p j = (symmStencilOffset p j : K) :=
  rfl

theorem injective_symmStencilNodes {K : Type*} [Ring K] [CharZero K] (p : ℕ) :
    Function.Injective (symmStencilNodes (K := K) p) := by
  intro j₁ j₂ h
  exact injective_symmStencilOffset p (Int.cast_injective h)

theorem symmStencilNodes_one_zero {K : Type*} [Ring K] :
    symmStencilNodes (K := K) 1 0 = 0 := by
  simp [symmStencilNodes_apply]

theorem symmStencilNodes_one_one {K : Type*} [Ring K] :
    symmStencilNodes (K := K) 1 1 = 1 := by
  simp [symmStencilNodes_apply]

/-- Uniform Fornberg weight `\gamma^{k,q}_{p,j}` for the `2 * p`-node symmetric-pair stencil
`{-p + 1, ..., p}` at relative offset `q : K`. -/
noncomputable def uniformDiffWeight {K : Type*} [Field K] (p k : ℕ) (q : K)
    (j : Fin (2 * p)) : K :=
  fornbergWeight (symmStencilNodes (K := K) p) k q j

theorem uniformDiffWeight_def {K : Type*} [Field K] (p k : ℕ) (q : K) (j : Fin (2 * p)) :
    uniformDiffWeight p k q j = fornbergWeight (symmStencilNodes (K := K) p) k q j :=
  rfl

@[simp, grind =]
theorem uniformDiffWeight_apply {K : Type*} [Field K] (p k : ℕ) (q : K) (j : Fin (2 * p)) :
    uniformDiffWeight p k q j = fornbergWeight (symmStencilNodes (K := K) p) k q j :=
  rfl

/-- Uniform step-scaled finite-difference / interpolation operator `A^{k, q}_p(u, h)` given by
`h⁻¹ ^ k • ∑ j, uniformDiffWeight p k q j • u j`. -/
noncomputable def uniformDiffOp {K E : Type*} [Field K] [AddCommMonoid E] [Module K E]
    (p k : ℕ) (q h : K) (u : Fin (2 * p) → E) : E :=
  (h⁻¹ ^ k) • fornbergEval (symmStencilNodes (K := K) p) k q u

theorem uniformDiffOp_def {K E : Type*} [Field K] [AddCommMonoid E] [Module K E]
    (p k : ℕ) (q h : K) (u : Fin (2 * p) → E) :
    uniformDiffOp p k q h u = (h⁻¹ ^ k) • fornbergEval (symmStencilNodes (K := K) p) k q u :=
  rfl

@[simp, grind =]
theorem uniformDiffOp_apply {K E : Type*} [Field K] [AddCommMonoid E] [Module K E]
    (p k : ℕ) (q h : K) (u : Fin (2 * p) → E) :
    uniformDiffOp p k q h u = (h⁻¹ ^ k) • ∑ j : Fin (2 * p), uniformDiffWeight p k q j • u j :=
  rfl

theorem uniformDiffOp_zero_order {K E : Type*} [Field K] [AddCommMonoid E] [Module K E]
    (p : ℕ) (q h : K) (u : Fin (2 * p) → E) :
    uniformDiffOp p 0 q h u = ∑ j : Fin (2 * p), uniformDiffWeight p 0 q j • u j := by
  simp [uniformDiffOp_apply]

theorem uniformDiffOp_add {K E : Type*} [Field K] [AddCommMonoid E] [Module K E]
    (p k : ℕ) (q h : K) (u v : Fin (2 * p) → E) :
    uniformDiffOp p k q h (u + v) = uniformDiffOp p k q h u + uniformDiffOp p k q h v := by
  simp only [uniformDiffOp_def, fornbergEval_add, smul_add]

theorem uniformDiffOp_sub {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (p k : ℕ) (q h : K) (u v : Fin (2 * p) → E) :
    uniformDiffOp p k q h (u - v) = uniformDiffOp p k q h u - uniformDiffOp p k q h v := by
  simp only [uniformDiffOp_def, fornbergEval_sub, smul_sub]

theorem uniformDiffOp_smul {K E : Type*} [Field K] [AddCommMonoid E] [Module K E]
    (p k : ℕ) (q h c : K) (u : Fin (2 * p) → E) :
    uniformDiffOp p k q h (c • u) = c • uniformDiffOp p k q h u := by
  simp only [uniformDiffOp_def, fornbergEval_smul, smul_comm c]

theorem uniformDiffOp_linearMap {K E F : Type*} [Field K] [AddCommMonoid E] [AddCommMonoid F]
    [Module K E] [Module K F] (L : E →ₗ[K] F) (p k : ℕ) (q h : K) (u : Fin (2 * p) → E) :
    L (uniformDiffOp p k q h u) = uniformDiffOp p k q h (fun j ↦ L (u j)) := by
  simp only [uniformDiffOp_def, map_smul, fornbergEval_linearMap]

/-- For nonzero step size `h`, `uniformDiffOp p k q h u` equals off-node `fornbergEval` on the
physical uniform grid `j ↦ x₀ + h * symmStencilNodes p j` evaluated at `x₀ + h * q`. -/
theorem uniformDiffOp_eq_fornbergEval_affine {K E : Type*} [Field K] [AddCommMonoid E]
    [Module K E] (p k : ℕ) (x₀ q : K) {h : K} (hh : h ≠ 0) (u : Fin (2 * p) → E) :
    uniformDiffOp p k q h u =
      fornbergEval (fun j ↦ x₀ + h * symmStencilNodes (K := K) p j) k (x₀ + h * q) u := by
  rw [fornbergEval_affine (symmStencilNodes (K := K) p) x₀ hh k q u, uniformDiffOp_def]

/-- Polynomial uniqueness for `uniformDiffWeight` in characteristic zero. -/
theorem eq_uniformDiffWeight_of_eval_poly {K : Type*} [Field K] [CharZero K]
    {p k : ℕ} {q : K} {w : Fin (2 * p) → K}
    (hw : ∀ r : K[X], r.degree < 2 * p →
      ∑ j : Fin (2 * p), w j * r.eval (symmStencilNodes (K := K) p j) =
        (Polynomial.derivative^[k] r).eval q) :
    w = uniformDiffWeight p k q := by
  refine eq_fornbergWeight_of_eval_poly (injective_symmStencilNodes (K := K) p) ?_
  intro r hr
  rw [Fintype.card_fin] at hr
  exact hw r hr

/-- Polynomial exactness of `uniformDiffOp`: exact `k`-th derivative at `x₀ + h * q` for every
polynomial `r` of degree `< 2 * p` when `h ≠ 0`. -/
theorem uniformDiffOp_poly {K : Type*} [Field K] [CharZero K]
    (p k : ℕ) (x₀ q : K) {h : K} (hh : h ≠ 0) {r : K[X]} (hr : r.degree < 2 * p) :
    uniformDiffOp p k q h (fun j ↦ r.eval (x₀ + h * symmStencilNodes (K := K) p j)) =
      (Polynomial.derivative^[k] r).eval (x₀ + h * q) := by
  have hinj : Function.Injective (fun j : Fin (2 * p) ↦ x₀ + h * symmStencilNodes (K := K) p j) :=
    fun j₁ j₂ hj ↦ injective_symmStencilNodes (K := K) p
      (mul_left_cancel₀ hh (add_left_cancel hj))
  rw [uniformDiffOp_eq_fornbergEval_affine p k x₀ q hh]
  exact fornbergEval_poly hinj k (x₀ + h * q) (by simpa [Fintype.card_fin] using hr)

/-- Partition of unity: zeroth-order `uniformDiffWeight` sums to `1` for `p > 0`. -/
theorem sum_uniformDiffWeight_zero {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : 0 < p) (q : K) :
    ∑ j : Fin (2 * p), uniformDiffWeight p 0 q j = 1 := by
  have : Nonempty (Fin (2 * p)) := ⟨⟨0, by omega⟩⟩
  exact sum_fornbergWeight_zero (injective_symmStencilNodes (K := K) p) q

/-- Positive-order cancellation: `∑ j, uniformDiffWeight p k q j = 0` for `p > 0`, `k > 0`. -/
theorem sum_uniformDiffWeight_pos {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : 0 < p) {k : ℕ} (hk : 0 < k) (q : K) :
    ∑ j : Fin (2 * p), uniformDiffWeight p k q j = 0 := by
  have : Nonempty (Fin (2 * p)) := ⟨⟨0, by omega⟩⟩
  exact sum_fornbergWeight_pos (injective_symmStencilNodes (K := K) p) hk q

theorem uniformDiffOp_zero_const {K E : Type*} [Field K] [CharZero K] [AddCommMonoid E]
    [Module K E] {p : ℕ} (hp : 0 < p) (q h : K) (c : E) :
    uniformDiffOp p 0 q h (fun _ ↦ c) = c := by
  rw [uniformDiffOp_zero_order, ← Finset.sum_smul, sum_uniformDiffWeight_zero hp q, one_smul]

theorem uniformDiffOp_pos_const {K E : Type*} [Field K] [CharZero K] [AddCommMonoid E]
    [Module K E] {p : ℕ} (hp : 0 < p) {k : ℕ} (hk : 0 < k) (q h : K) (c : E) :
    uniformDiffOp p k q h (fun _ ↦ c) = 0 := by
  rw [uniformDiffOp_apply, ← Finset.sum_smul, sum_uniformDiffWeight_pos hp hk q, zero_smul,
    smul_zero]

/-- Explicit midpoint interpolation weights for `p = 1`: `\gamma^{0, 1/2}_{1, j} = 1/2`. -/
theorem uniformDiffWeight_one_zero_half {K : Type*} [Field K] [CharZero K] (j : Fin 2) :
    uniformDiffWeight 1 0 (1 / 2 : K) j = 1 / 2 := by
  have hwt : (fun _ : Fin (2 * 1) ↦ (1 / 2 : K)) = uniformDiffWeight 1 0 (1 / 2 : K) := by
    refine eq_uniformDiffWeight_of_eval_poly (K := K) (p := 1) fun r hr ↦ ?_
    have hnat : r.natDegree ≤ 1 := by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hr' : r.degree < ((2 : ℕ) : WithBot ℕ) := by simpa using hr
        rw [Polynomial.degree_eq_natDegree hr0] at hr'
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hr')
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hnat]
    change ∑ j : Fin 2, (1 / 2 : K) * _ = _
    simp only [Fin.sum_univ_two, symmStencilNodes_one_zero, symmStencilNodes_one_one,
      Function.iterate_zero_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, zero_add, mul_one]
    ring
  exact (congrFun hwt j).symm

/-- Explicit first-derivative weights for `p = 1`: `(-1, 1)` for every `q : K`. -/
theorem uniformDiffWeight_one_one {K : Type*} [Field K] [CharZero K] (q : K) :
    uniformDiffWeight 1 1 q = ![(-1 : K), 1] := by
  refine (eq_uniformDiffWeight_of_eval_poly (K := K) (p := 1) (w := ![(-1 : K), 1])
    fun r hr ↦ ?_).symm
  have hnat : r.natDegree ≤ 1 := by
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr' : r.degree < ((2 : ℕ) : WithBot ℕ) := by simpa using hr
      rw [Polynomial.degree_eq_natDegree hr0] at hr'
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hr')
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hnat]
  change ∑ j : Fin 2, ![(-1 : K), 1] j * _ = _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    symmStencilNodes_one_zero, symmStencilNodes_one_one, Function.iterate_one, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, Polynomial.derivative_X,
    mul_one, zero_add, add_zero, mul_zero]
  ring

theorem uniformDiffWeight_one_one_zero {K : Type*} [Field K] [CharZero K] (q : K) :
    uniformDiffWeight 1 1 q 0 = -1 := by
  rw [uniformDiffWeight_one_one]; rfl

theorem uniformDiffWeight_one_one_one {K : Type*} [Field K] [CharZero K] (q : K) :
    uniformDiffWeight 1 1 q 1 = 1 := by
  rw [uniformDiffWeight_one_one]; rfl

theorem uniformDiffOp_one_zero_half {K E : Type*} [Field K] [CharZero K] [AddCommMonoid E]
    [Module K E] (h : K) (u : Fin 2 → E) :
    uniformDiffOp 1 0 (1 / 2 : K) h u = (1 / 2 : K) • (u 0 + u 1) := by
  rw [uniformDiffOp_zero_order]
  change (∑ j : Fin 2, uniformDiffWeight 1 0 (1 / 2 : K) j • u j) = _
  rw [Fin.sum_univ_two, uniformDiffWeight_one_zero_half, uniformDiffWeight_one_zero_half,
    ← smul_add]

theorem uniformDiffOp_one_one {K E : Type*} [Field K] [CharZero K] [AddCommGroup E]
    [Module K E] (q h : K) (u : Fin 2 → E) :
    uniformDiffOp 1 1 q h u = h⁻¹ • (u 1 - u 0) := by
  rw [uniformDiffOp_apply, pow_one]
  change h⁻¹ • (∑ j : Fin 2, uniformDiffWeight 1 1 q j • u j) = _
  rw [Fin.sum_univ_two, uniformDiffWeight_one_one_zero, uniformDiffWeight_one_one_one,
    neg_smul, one_smul, one_smul, neg_add_eq_sub]

/-- **Exact top-order uniform Fornberg weight formula**: for `p > 0` and any `q : K`, the
`(2 * p - 1)`-st order Fornberg weights equal the alternating binomial coefficients
`(-1) ^ (2 * p - 1 - j) * C(2 * p - 1, j)` (already incorporating the `(2 * p - 1)!`
factorial normalization of the `(2 * p - 1)`-st derivative). -/
theorem uniformDiffWeight_topOrder {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : 0 < p) (q : K) (j : Fin (2 * p)) :
    uniformDiffWeight p (2 * p - 1) q j =
      (-1 : K) ^ (2 * p - 1 - j.1) * ((2 * p - 1).choose j.1 : K) := by
  let n : ℕ := 2 * p - 1
  let w : Fin (2 * p) → K := fun l ↦ (-1 : K) ^ (n - l.1) * (n.choose l.1 : K)
  have hw : w = uniformDiffWeight p n q := by
    refine eq_uniformDiffWeight_of_eval_poly fun r hr ↦ ?_
    have hn_succ : n + 1 = 2 * p := by omega
    let g : K[X] := r.comp (Polynomial.X + Polynomial.C ((1 : K) - p))
    have hr_deg : r.natDegree ≤ n := by
      by_cases h0 : r = 0
      · subst h0; simp
      · have hr' : r.degree < ((2 * p : ℕ) : WithBot ℕ) := by simpa using hr
        rw [Polynomial.degree_eq_natDegree h0] at hr'
        have hlt : r.natDegree < 2 * p := WithBot.coe_lt_coe.mp hr'
        omega
    have hg_deg : g.natDegree ≤ n := by
      refine Polynomial.natDegree_comp_le.trans ?_
      rw [Polynomial.natDegree_X_add_C, mul_one]
      exact hr_deg
    have hshift : ∀ (l : ℕ) (hl : l < 2 * p),
        r.eval (symmStencilNodes (K := K) p ⟨l, hl⟩) = g.eval (l : K) := fun l hl ↦ by
      simp only [g, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, symmStencilNodes_apply, symmStencilOffset_apply]
      push_cast
      ring_nf
    have hfwd : ∑ l : Fin (2 * p), w l * r.eval (symmStencilNodes (K := K) p l) =
        Δ_[(1 : K)]^[n] g.eval 0 := by
      rw [fwdDiff_iter_eq_sum_shift, Finset.sum_fin_eq_sum_range]
      conv_rhs => rw [hn_succ]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : l < 2 * p := Finset.mem_range.mp hl
      rw [dite_eq_left hl', hshift l hl']
      simp [w, mul_assoc]
    rw [hfwd]
    have hg_diff : Δ_[(1 : K)]^[n] g.eval 0 = (n.factorial : K) * g.coeff n := by
      rcases lt_or_eq_of_le hg_deg with hlt | heq
      · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt, Pi.zero_apply,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      · have hd := congrFun g.fwdDiff_iter_degree_eq_factorial 0
        rw [heq, Pi.smul_apply, smul_eq_mul, mul_comm, Polynomial.leadingCoeff, heq] at hd
        exact hd
    have hcoeff : g.coeff n = r.coeff n := by
      by_cases hnat : r.natDegree = n
      · have hdeg_lin : (Polynomial.X + Polynomial.C ((1 : K) - p)).natDegree = 1 :=
          Polynomial.natDegree_X_add_C _
        have hg_nat : g.natDegree = n := by
          rw [Polynomial.natDegree_comp, hdeg_lin, mul_one, hnat]
        have hlc : g.leadingCoeff = r.leadingCoeff := by
          rw [Polynomial.leadingCoeff_comp (by rw [hdeg_lin]; exact one_ne_zero)]
          rw [(Polynomial.monic_X_add_C ((1 : K) - p)).leadingCoeff, one_pow, mul_one]
        simpa [Polynomial.leadingCoeff, hg_nat, hnat] using hlc
      · have hlt_r : r.natDegree < n := Nat.lt_of_le_of_ne hr_deg hnat
        have hlt_g : g.natDegree < n := lt_of_le_of_lt Polynomial.natDegree_comp_le (by
          rw [Polynomial.natDegree_X_add_C, mul_one]; exact hlt_r)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_g,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt_r]
    rw [hg_diff, hcoeff, ← derivative_iterate_eq_factorial_mul_coeff n hr_deg q]
  exact (congrFun hw j).symm

/-- **Top-order undivided difference identity**: summing `uniformDiffWeight p (2 * p - 1) q j •
u (i + symmStencilOffset p j)` over the `2 * p`-node stencil equals the `(2 * p - 1)`-st iterated
forward difference of `u` starting at `i + 1 - p` (with unit prefactor `1`). -/
theorem uniformDiffOp_topOrder_eq_fwdDiff_iter {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] {p : ℕ} (hp : 0 < p) (q : K) (u : ℤ → E) (i : ℤ) :
    (∑ j : Fin (2 * p), uniformDiffWeight p (2 * p - 1) q j • u (i + symmStencilOffset p j)) =
      Δ_[(1 : ℤ)]^[2 * p - 1] u (i + 1 - p) := by
  let n : ℕ := 2 * p - 1
  have hn_succ : 2 * p - 1 + 1 = 2 * p := by omega
  rw [Finset.sum_fin_eq_sum_range, fwdDiff_iter_eq_sum_shift, hn_succ]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m < 2 * p := Finset.mem_range.mp hm
  rw [dite_eq_left hm', uniformDiffWeight_topOrder hp q ⟨m, hm'⟩]
  have hcast : (((-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) : ℤ) : K) =
      (-1 : K) ^ (2 * p - 1 - m) * ((2 * p - 1).choose m : K) := by
    push_cast; rfl
  rw [← hcast, Int.cast_smul_eq_zsmul K]
  congr 2
  simp only [symmStencilOffset_apply, nsmul_eq_mul, mul_one]
  omega

end SymmetricUniformStencil

/-! ### Interpolatory Subcell Quadrature on Symmetric-Pair Uniform Stencils -/

section UniformCellQuadrature

/-- Interpolatory subcell quadrature weight `a^j_{p, l}` approximating `h⁻¹ ∫_{x_{i+j-1}}^{x_{i+j}}`
from nodal values at `x_{i+l}` (`l : Fin (2 * p)`), independent of the base cell `i` and step `h`.
-/
noncomputable def uniformCellQuadWeight (p : ℕ) (j : ℤ) (l : Fin (2 * p)) : ℝ :=
  ∫ t in ((j : ℝ) - 1)..(j : ℝ), (Lagrange.basis Finset.univ (symmStencilNodes (K := ℝ) p) l).eval t

theorem uniformCellQuadWeight_def (p : ℕ) (j : ℤ) (l : Fin (2 * p)) :
    uniformCellQuadWeight p j l =
      ∫ t in ((j : ℝ) - 1)..(j : ℝ),
        (Lagrange.basis Finset.univ (symmStencilNodes (K := ℝ) p) l).eval t :=
  rfl

@[simp, grind =]
theorem uniformCellQuadWeight_apply (p : ℕ) (j : ℤ) (l : Fin (2 * p)) :
    uniformCellQuadWeight p j l =
      ∫ t in ((j : ℝ) - 1)..(j : ℝ),
        (Lagrange.basis Finset.univ (symmStencilNodes (K := ℝ) p) l).eval t :=
  rfl

/-- Uniform subcell quadrature operator `h • ∑ l, uniformCellQuadWeight p j l • u l` acting on
normed-space nodal values `u : Fin (2 * p) → E`. -/
noncomputable def uniformCellQuadOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (j : ℤ) (h : ℝ) (u : Fin (2 * p) → E) : E :=
  h • ∑ l : Fin (2 * p), uniformCellQuadWeight p j l • u l

theorem uniformCellQuadOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (j : ℤ) (h : ℝ) (u : Fin (2 * p) → E) :
    uniformCellQuadOp p j h u = h • ∑ l : Fin (2 * p), uniformCellQuadWeight p j l • u l :=
  rfl

@[simp, grind =]
theorem uniformCellQuadOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (j : ℤ) (h : ℝ) (u : Fin (2 * p) → E) :
    uniformCellQuadOp p j h u = h • ∑ l : Fin (2 * p), uniformCellQuadWeight p j l • u l :=
  rfl

theorem uniformCellQuadOp_zero_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (j : ℤ) (h : ℝ) :
    uniformCellQuadOp p j h (0 : Fin (2 * p) → E) = 0 := by
  simp

theorem uniformCellQuadOp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (j : ℤ) (h : ℝ) (u v : Fin (2 * p) → E) :
    uniformCellQuadOp p j h (u + v) = uniformCellQuadOp p j h u + uniformCellQuadOp p j h v := by
  simp only [uniformCellQuadOp_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem uniformCellQuadOp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (j : ℤ) (h : ℝ) (u v : Fin (2 * p) → E) :
    uniformCellQuadOp p j h (u - v) = uniformCellQuadOp p j h u - uniformCellQuadOp p j h v := by
  simp only [uniformCellQuadOp_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem uniformCellQuadOp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (j : ℤ) (h c : ℝ) (u : Fin (2 * p) → E) :
    uniformCellQuadOp p j h (c • u) = c • uniformCellQuadOp p j h u := by
  simp only [uniformCellQuadOp_def, Pi.smul_apply, Finset.smul_sum, smul_comm c]

theorem uniformCellQuadOp_linearMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) (p : ℕ) (j : ℤ) (h : ℝ)
    (u : Fin (2 * p) → E) :
    L (uniformCellQuadOp p j h u) = uniformCellQuadOp p j h (fun l ↦ L (u l)) := by
  simp only [uniformCellQuadOp_def, map_smul, map_sum]

/-- **Bridge to `Quadrature.interpolatoryUnitRule`**: after shifting by `j - 1`,
`uniformCellQuadWeight p j` equals the weight vector of the interpolatory unit quadrature rule on
`l ↦ symmStencilNodes p l - (j - 1)`. -/
theorem uniformCellQuadWeight_eq_interpolatoryUnitRule {p : ℕ} (hp : 0 < p) (j : ℤ) :
    uniformCellQuadWeight p j =
      (Quadrature.interpolatoryUnitRule
        (fun l : Fin ((2 * p - 1) + 1) ↦
          symmStencilNodes (K := ℝ) p (Fin.cast (by omega) l) - ((j : ℝ) - 1))).weights ∘
        Fin.cast (by omega) := by
  ext l
  rw [uniformCellQuadWeight_apply, Function.comp_apply,
    Quadrature.interpolatoryUnitRule_weights]
  have heq : (2 * p - 1) + 1 = 2 * p := by omega
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun t ↦ (Lagrange.basis Finset.univ (symmStencilNodes (K := ℝ) p) l).eval t)
    ((j : ℝ) - 1) (a := (0 : ℝ)) (b := 1)
  simp only [zero_add, add_sub_cancel] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have haff : (Lagrange.basis Finset.univ (symmStencilNodes (K := ℝ) p) l).eval
      (((j : ℝ) - 1) + 1 * τ) =
      (Lagrange.basis Finset.univ
        (fun m : Fin (2 * p) ↦ symmStencilNodes (K := ℝ) p m - ((j : ℝ) - 1)) l).eval τ := by
    have hnodes : symmStencilNodes (K := ℝ) p =
        fun m ↦ ((j : ℝ) - 1) + 1 * (symmStencilNodes (K := ℝ) p m - ((j : ℝ) - 1)) := by
      ext m; ring
    conv_lhs => rw [hnodes]
    exact Lagrange.eval_basis_affine (one_ne_zero' ℝ) l τ
  simp only [one_mul] at haff
  rw [add_comm τ ((j : ℝ) - 1), haff]
  have hbasis :
      Lagrange.basis Finset.univ
          (fun m : Fin (2 * p) ↦ symmStencilNodes (K := ℝ) p m - ((j : ℝ) - 1)) l =
        Lagrange.basis Finset.univ
          (fun m : Fin ((2 * p - 1) + 1) ↦
            symmStencilNodes (K := ℝ) p (Fin.cast heq m) - ((j : ℝ) - 1))
          (Fin.cast heq.symm l) := by
    simp only [Lagrange.basis]
    refine Finset.prod_bij (fun a _ ↦ Fin.cast heq.symm a) ?_ ?_ ?_ ?_
    · intro a ha
      refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp ha).1 ?_, Finset.mem_univ _⟩
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b hb
      refine ⟨Fin.cast heq b, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 ?_,
        Finset.mem_univ _⟩, by ext; simp⟩
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro _ _
      simp
  rw [hbasis]

/-- Exact affine-interval polynomial integration on `[x₀ + (j - 1) * h, x₀ + j * h]` for every
polynomial of degree `< 2 * p`. -/
theorem uniformCellQuadOp_poly {p : ℕ} (hp : 0 < p) (j : ℤ) (x₀ h : ℝ) {q : ℝ[X]}
    (hq : q.degree < 2 * p) :
    uniformCellQuadOp p j h (fun l ↦ q.eval (x₀ + h * symmStencilNodes (K := ℝ) p l)) =
      ∫ x in (x₀ + ((j : ℝ) - 1) * h)..(x₀ + (j : ℝ) * h), q.eval x := by
  have heq : (2 * p - 1) + 1 = 2 * p := by omega
  let ξ : Fin ((2 * p - 1) + 1) → ℝ :=
    fun l ↦ symmStencilNodes (K := ℝ) p (Fin.cast heq l) - ((j : ℝ) - 1)
  have hξ : Function.Injective ξ := fun l₁ l₂ hl ↦
    Fin.ext (by
      have hinj := injective_symmStencilNodes (K := ℝ) p (sub_left_injective hl)
      simpa using congrArg Fin.val hinj)
  let Q := Quadrature.interpolatoryUnitRule ξ
  have hQ_exact : Q.IsExactOfDegree (2 * p - 1) :=
    Quadrature.isExactOfDegree_interpolatoryUnitRule hξ
  have hq_nat : q.natDegree ≤ 2 * p - 1 := by
    by_cases h0 : q = 0
    · subst h0; simp
    · have hq' : q.degree < ((2 * p : ℕ) : WithBot ℕ) := by simpa using hq
      rw [Polynomial.degree_eq_natDegree h0] at hq'
      have hlt : q.natDegree < 2 * p := WithBot.coe_lt_coe.mp hq'
      omega
  have hev := hQ_exact.evalInterval_poly (x₀ + ((j : ℝ) - 1) * h) h hq_nat
  have hbound : x₀ + ((j : ℝ) - 1) * h + h = x₀ + (j : ℝ) * h := by ring
  rw [hbound] at hev
  rw [← hev, uniformCellQuadOp_apply, Quadrature.UnitRule.evalInterval_apply,
    uniformCellQuadWeight_eq_interpolatoryUnitRule hp j]
  simp only [Function.comp_apply, smul_eq_mul]
  let e : Fin (2 * p) ≃ Fin ((2 * p - 1) + 1) :=
    ⟨Fin.cast heq.symm, Fin.cast heq, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  refine congrArg (h * ·) (Finset.sum_equiv e (fun _ ↦ by simp) fun l _ ↦ ?_)
  have hcast : Fin.cast heq (Fin.cast heq.symm l) = l := Fin.ext rfl
  have hpt : x₀ + ((j : ℝ) - 1) * h + h * ξ (e l) =
      x₀ + h * symmStencilNodes (K := ℝ) p l := by
    change x₀ + ((j : ℝ) - 1) * h +
        h * (symmStencilNodes (K := ℝ) p (Fin.cast heq (Fin.cast heq.symm l)) - ((j : ℝ) - 1)) =
      x₀ + h * symmStencilNodes (K := ℝ) p l
    rw [hcast]
    ring
  change Q.weights (Fin.cast heq.symm l) * q.eval (x₀ + h * symmStencilNodes (K := ℝ) p l) =
    Q.weights (e l) * q.eval (x₀ + ((j : ℝ) - 1) * h + h * ξ (e l))
  rw [hpt]
  rfl

/-- Partition of unity for subcell quadrature weights: `∑ l, uniformCellQuadWeight p j l = 1`. -/
theorem sum_uniformCellQuadWeight {p : ℕ} (hp : 0 < p) (j : ℤ) :
    ∑ l : Fin (2 * p), uniformCellQuadWeight p j l = 1 := by
  have hdeg : (1 : ℝ[X]).degree < 2 * p := by
    simpa [Polynomial.degree_one] using WithBot.coe_lt_coe.mpr (by omega : 0 < 2 * p)
  have hev := uniformCellQuadOp_poly hp j 0 1 hdeg
  simpa [uniformCellQuadOp_apply] using hev

/-- Constant vectors integrate to `h • c` under `uniformCellQuadOp`. -/
theorem uniformCellQuadOp_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 0 < p) (j : ℤ) (h : ℝ) (c : E) :
    uniformCellQuadOp p j h (fun _ ↦ c) = h • c := by
  rw [uniformCellQuadOp_apply, ← Finset.sum_smul, sum_uniformCellQuadWeight hp j, one_smul]

/-- Uniqueness of interpolatory subcell quadrature weights from exact polynomial integration over
`[j - 1, j]`. -/
theorem eq_uniformCellQuadWeight_of_eval_poly {p : ℕ} (j : ℤ) {w : Fin (2 * p) → ℝ}
    (hw : ∀ q : ℝ[X], q.degree < 2 * p →
      ∑ l : Fin (2 * p), w l * q.eval (symmStencilNodes (K := ℝ) p l) =
        ∫ t in ((j : ℝ) - 1)..(j : ℝ), q.eval t) :
    w = uniformCellQuadWeight p j := by
  ext l
  let ℓ : ℝ[X] := (lagrangeInterpLinearMap (symmStencilNodes (K := ℝ) p) (Pi.single l 1)).1
  have hdeg : ℓ.degree < 2 * p := by
    simpa [ℓ, Fintype.card_fin] using
      Polynomial.mem_degreeLT.mp
        (lagrangeInterpLinearMap (symmStencilNodes (K := ℝ) p) (Pi.single l 1)).2
  have hℓ : ℓ = Lagrange.basis Finset.univ (symmStencilNodes (K := ℝ) p) l :=
    lagrangeInterpLinearMap_single _ l
  have hsum := hw ℓ hdeg
  rw [hℓ] at hsum
  have hinj := injective_symmStencilNodes (K := ℝ) p
  have hnode : ∀ i : Fin (2 * p),
      (Lagrange.basis Finset.univ (symmStencilNodes (K := ℝ) p) l).eval
        (symmStencilNodes (K := ℝ) p i) = if i = l then 1 else 0 := fun i ↦ by
    by_cases hil : i = l
    · subst hil
      rw [ite_eq_left rfl, Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i)]
    · rw [ite_eq_right hil, Lagrange.eval_basis_of_ne (Ne.symm hil) (Finset.mem_univ i)]
  simp only [hnode, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at hsum
  rw [hsum, uniformCellQuadWeight_apply]

private theorem poly_eval_eq_sum_range_le {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) (t : ℝ) :
    q.eval t = ∑ m ∈ Finset.range n, q.coeff m * t ^ m := by
  by_cases h0 : q = 0
  · subst h0; simp
  · have hnat : q.natDegree < n := by
      rw [Polynomial.degree_eq_natDegree h0] at hq
      exact WithBot.coe_lt_coe.mp hq
    exact Polynomial.eval_eq_sum_range' hnat t

private theorem eq_uniformCellQuadWeight_of_monomials {p : ℕ} (j : ℤ)
    {w : Fin (2 * p) → ℝ}
    (hm : ∀ m < 2 * p,
      ∑ l : Fin (2 * p), w l * symmStencilNodes (K := ℝ) p l ^ m =
        ((j : ℝ) ^ (m + 1) - ((j : ℝ) - 1) ^ (m + 1)) / ((m : ℝ) + 1)) :
    w = uniformCellQuadWeight p j := by
  refine eq_uniformCellQuadWeight_of_eval_poly j fun q hq ↦ ?_
  have hlhs : ∑ l : Fin (2 * p), w l * q.eval (symmStencilNodes (K := ℝ) p l) =
      ∑ m ∈ Finset.range (2 * p), q.coeff m *
        ∑ l : Fin (2 * p), w l * symmStencilNodes (K := ℝ) p l ^ m := by
    simp_rw [poly_eval_eq_sum_range_le hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : ∫ t in ((j : ℝ) - 1)..(j : ℝ), q.eval t =
      ∑ m ∈ Finset.range (2 * p), q.coeff m * ∫ t in ((j : ℝ) - 1)..(j : ℝ), t ^ m := by
    simp_rw [poly_eval_eq_sum_range_le hq]
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ q.coeff m * t ^ m).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
  rw [hm m (Finset.mem_range.mp hm_mem), integral_pow]

/-- For `p = 1`, `j = 1`, the uniform subcell quadrature reduces to the closed Newton–Cotes
trapezoidal rule `![1/2, 1/2]`. -/
theorem uniformCellQuadWeight_one_one :
    uniformCellQuadWeight 1 1 = ![(1 / 2 : ℝ), 1 / 2] := by
  refine (eq_uniformCellQuadWeight_of_monomials 1 fun m hm ↦ ?_).symm
  interval_cases m <;>
    · change ∑ l : Fin 2, ![(1 / 2 : ℝ), 1 / 2] l * _ = _
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        symmStencilNodes_one_zero, symmStencilNodes_one_one]
      norm_num

/-- Explicit `p = 2, j = 0` fourth-order subcell weights on `[-1, 0]`:
`(3/8, 19/24, -5/24, 1/24)`. -/
theorem uniformCellQuadWeight_two_zero :
    uniformCellQuadWeight 2 0 = ![(3 / 8 : ℝ), 19 / 24, -5 / 24, 1 / 24] := by
  refine (eq_uniformCellQuadWeight_of_monomials 0 fun m hm ↦ ?_).symm
  interval_cases m <;>
    · change ∑ l : Fin 4, ![(3 / 8 : ℝ), 19 / 24, -5 / 24, 1 / 24] l * _ = _
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, symmStencilNodes_apply, symmStencilOffset_apply]
      norm_num

/-- Explicit `p = 2, j = 1` fourth-order subcell weights on `[0, 1]`:
`(-1/24, 13/24, 13/24, -1/24)`. -/
theorem uniformCellQuadWeight_two_one :
    uniformCellQuadWeight 2 1 = ![(-1 / 24 : ℝ), 13 / 24, 13 / 24, -1 / 24] := by
  refine (eq_uniformCellQuadWeight_of_monomials 1 fun m hm ↦ ?_).symm
  interval_cases m <;>
    · change ∑ l : Fin 4, ![(-1 / 24 : ℝ), 13 / 24, 13 / 24, -1 / 24] l * _ = _
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, symmStencilNodes_apply, symmStencilOffset_apply]
      norm_num

/-- Explicit `p = 2, j = 2` fourth-order subcell weights on `[1, 2]`:
`(1/24, -5/24, 19/24, 3/8)`. -/
theorem uniformCellQuadWeight_two_two :
    uniformCellQuadWeight 2 2 = ![(1 / 24 : ℝ), -5 / 24, 19 / 24, 3 / 8] := by
  refine (eq_uniformCellQuadWeight_of_monomials 2 fun m hm ↦ ?_).symm
  interval_cases m <;>
    · change ∑ l : Fin 4, ![(1 / 24 : ℝ), -5 / 24, 19 / 24, 3 / 8] l * _ = _
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, symmStencilNodes_apply, symmStencilOffset_apply]
      norm_num

end UniformCellQuadrature

/-! ### Nontriviality and Degree-Sharpness Witnesses -/

section Witnesses

/-- Nonvanishing of top-order `p = 2` undivided difference on the cubic monomial `j ↦ (j - 1)^3`:
equals `6 = 3!`, strictly separating `uniformDiffWeight 2 3` from the nilpotent order `k = 4`
and from any scaled `(2 * p - 1)! * ...` expression (`36`). -/
theorem uniformDiffOp_two_cubic_witness :
    uniformDiffOp (K := ℝ) 2 3 (1 / 2) 1 (fun j ↦ symmStencilNodes (K := ℝ) 2 j ^ 3) = 6 ∧
      uniformDiffOp (K := ℝ) 2 4 (1 / 2) 1 (fun j ↦ symmStencilNodes (K := ℝ) 2 j ^ 3) = 0 := by
  have hdeg3 : (Polynomial.X ^ 3 : ℝ[X]).degree < 2 * 2 := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (by decide : 3 < 4)
  constructor
  · have hev := uniformDiffOp_poly 2 3 (0 : ℝ) (1 / 2) one_ne_zero hdeg3
    have hderiv : (Polynomial.derivative^[3] (Polynomial.X ^ 3 : ℝ[X])).eval (1 / 2) = 6 := by
      rw [derivative_iterate_eq_factorial_mul_coeff 3 (by simp) (1 / 2)]
      norm_num
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, zero_add, one_mul, hderiv] using hev
  · have hev := uniformDiffOp_poly 2 4 (0 : ℝ) (1 / 2) one_ne_zero hdeg3
    have hderiv : Polynomial.derivative^[4] (Polynomial.X ^ 3 : ℝ[X]) = 0 :=
      derivative_iterate_eq_zero_of_degree_lt' (by
        rw [Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (by decide : 3 < 4))
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, zero_add, one_mul, hderiv,
      Polynomial.eval_zero] using hev

/-- Quadrature degree-sharpness witness for `p = 1`: exact on affine polynomials (`deg < 2`)
yet strictly inexact on quadratic `t ^ 2` over `[0, 1]` (`1 / 2 ≠ 1 / 3`). -/
theorem not_exact_quadratic_uniformCellQuadOp_one :
    uniformCellQuadOp 1 1 1 (fun l ↦ symmStencilNodes (K := ℝ) 1 l ^ 2) ≠
      ∫ t in (0 : ℝ)..1, t ^ 2 := by
  rw [uniformCellQuadOp_apply, uniformCellQuadWeight_one_one]
  change 1 • (∑ l : Fin 2, ![(1 / 2 : ℝ), 1 / 2] l • symmStencilNodes (K := ℝ) 1 l ^ 2) ≠
    ∫ t in (0 : ℝ)..1, t ^ 2
  rw [Fin.sum_univ_two, integral_pow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, symmStencilNodes_one_zero,
    symmStencilNodes_one_one]
  norm_num

end Witnesses

end NumericalAnalysis
