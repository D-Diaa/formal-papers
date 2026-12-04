module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Hyperspecial Unramified Doubling Zeta Integrals on Unitary Groups

Let `F_v` be a non-archimedean local field of residue cardinality `q ≥ 2`, and let `E_v` be an
unramified quadratic `F_v`-algebra (`E_v ≃ F_v × F_v` in the split case with `ω_v(ϖ_v) = +1`
and `q_E = q`, or an unramified quadratic field extension in the inert case with `ω_v(ϖ_v) = -1`
and `q_E = q²`). For an unramified smooth representation `π_v` of `U_n(F_v)` relative to a
hyperspecial maximal compact subgroup `K_v` and an unramified Kudla splitting character `χ_v`
satisfying `χ_v|_{F_vˣ} = ω_{E_v/F_v}^n`, Piatetski-Shapiro and Rallis defined the local doubling
zeta integral `Z_v(s, c_v^0, Φ_v^0, χ_v)` against the normalized `K_{2n}`-spherical Siegel
section on `U(n, n)(F_v)`.

This module develops six concrete components of the hyperspecial doubling zeta integral:
1. Local place signs (`PlaceSign`), Kudla splitting character values, reciprocal Hecke–Tate
   polynomials `D_{n, ε}(q) ∈ ℂ[X]`, normalizing Euler products `N_{n, ε}(q, s)`, and local
   base-change Euler factors `L_v(s + 1/2, BC(π_v) ⊗ χ_v)`.
2. Infinite bilateral Cartan–Iwasawa `HasSum` evaluation in rank `n = 1` split (`U_1(F_v) ≃ F_vˣ`)
   and single-coset compact cancellation in rank `n = 1` inert (`U_1(F_v) = E_v^1`).
3. Infinite Cartan–Macdonald `HasSum` evaluation on quasi-split `U(1, 1)(F_v)` (`n = 2` inert)
   via `Finset.antidiagonal` symmetric polynomials, proving Weyl symmetry, `c_q^0 = 1`, and
   Euler-factor summation.
4. General rank-`n` parabolic doubling stage factors and Gindikin–Karpelevich filtration ratios
   (`Fin n → ℂˣ`), proving `doublingStageProd_eq_ratio`, Weyl symmetries, trivial-representation
   specialization `α_k = q_E^{(n - 1 - 2k)/2}`, and Ramanujan half-plane nonvanishing (`Re(s) > 0`).
5. Rallis's spherical Hecke convolution reduction on `V_π^{K_v} = ℂ v_0` and `2 × 2` matrix
   realizations.
6. Closed rational and Gaussian-rational evaluations at `q = 3, 5` across ranks `n = 1, 2, 3`,
   together with three sharpness obstructions.

## Main declarations

* `PlaceSign`, `quadSign`, `residueCard`, `kudlaSplitVal`, `normalizingPoly`, `heckeTateFactor`,
  `normalizingEulerProd`, `singleEulerRecip`, `baseChangeRecip`, `baseChangeEulerFactor`.
* `splitRankOneTerm`, `hasSum_splitRankOneTerm`, `inertRankOneZeta`,
  `inertRankOne_euler_ratio_eq_one`.
* `symHomog`, `inertRankTwoVol`, `inertRankTwoWeightedCoeff`, `inertRankTwoMatrixCoeff`,
  `hasSum_inertRankTwo_cartan`, `inertRankTwo_cartan_eq_euler_ratio`.
* `gkFiltrationWeight`, `doublingStageFactor`, `doublingStageProd`, `doublingZeta`,
  `doublingStageProd_eq_ratio`, `trivRepSatake`, `doublingZeta_tempered_ne_zero`.
* `sphericalMatrixCoeff`, `heckeConvOp`, `heckeEigenScalar`, `proj_heckeConvOp_eq_smul`.

## References

* J.-S. Li, *Nonvanishing theorems for the cohomology of certain arithmetic quotients*,
  J. Reine Angew. Math. **428** (1992), 177–217, Section 3.
* M. Harris, S. S. Kudla, and W. J. Sweet, *Theta dichotomy for unitary groups*,
  J. Reine Angew. Math. **483** (1997), 125–180, Section 3.
* I. Piatetski-Shapiro and S. Rallis, *L-functions for the classical groups*,
  Lecture Notes in Mathematics **1254**, Springer, 1987, Part A.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace RepresentationTheory.PadicGroups.HyperspecialDoublingZeta

/-! ### 1. Quadratic Place Dichotomy, Unramified Splitting Characters, and Local Euler Factors -/

/-- Unramified local quadratic extension dichotomy for `E_v / F_v`: `split` (`ω_v(ϖ_v) = +1`,
`q_E = q`) versus `inert` (`ω_v(ϖ_v) = -1`, `q_E = q²`). -/
inductive PlaceSign : Type
  | split : PlaceSign
  | inert : PlaceSign

/-- Value `ω_{E_v/F_v}(ϖ_v) ∈ {+1, -1} ⊂ ℂ` of the quadratic character on a uniformizer `ϖ_v`. -/
def quadSign (eps : PlaceSign) : ℂ :=
  match eps with
  | .split => 1
  | .inert => -1

@[scoped simp] theorem quadSign_split : quadSign PlaceSign.split = 1 := rfl

@[scoped simp] theorem quadSign_inert : quadSign PlaceSign.inert = -1 := rfl

/-- The split and inert quadratic uniformizer signs are opposite and sum to zero. -/
theorem quadSign_split_add_inert :
    quadSign (PlaceSign.split : PlaceSign) + quadSign PlaceSign.inert = 0 := by
  rw [quadSign_split, quadSign_inert]
  ring

/-- The quadratic character value `ω_{E_v/F_v}(ϖ_v)` squares to `1` for both local signs. -/
theorem quadSign_sq (eps : PlaceSign) : quadSign eps ^ 2 = 1 := by
  cases eps with
  | split =>
    rw [quadSign_split]
    ring
  | inert =>
    rw [quadSign_inert]
    ring

/-- The quadratic character sign `quadSign eps` is nonzero and has complex norm `1`. -/
theorem norm_quadSign (eps : PlaceSign) : ‖quadSign eps‖ = 1 ∧ quadSign eps ≠ 0 := by
  cases eps with
  | split =>
    rw [quadSign_split, norm_one]
    exact ⟨rfl, one_ne_zero⟩
  | inert =>
    rw [quadSign_inert, norm_neg, norm_one]
    exact ⟨rfl, neg_ne_zero.mpr one_ne_zero⟩

/-- Norm of any natural power `quadSign eps ^ m` equals `1`. -/
theorem norm_quadSign_pow (eps : PlaceSign) (m : ℕ) : ‖quadSign eps ^ m‖ = 1 := by
  rw [norm_pow, (norm_quadSign eps).1, one_pow]

/-- Residue field cardinality `q_{E_v}` of `E_v` over `F_v`: `q` (split) or `q²` (inert). -/
def residueCard (eps : PlaceSign) (q : ℕ) : ℕ :=
  match eps with
  | .split => q
  | .inert => q ^ 2

@[scoped simp] theorem residueCard_split (q : ℕ) : residueCard PlaceSign.split q = q := rfl

@[scoped simp] theorem residueCard_inert (q : ℕ) : residueCard PlaceSign.inert q = q ^ 2 := rfl

/-- When `2 ≤ q`, `residueCard eps q` satisfies `2 ≤ q_E` and casts to a nonzero complex scalar. -/
theorem two_le_residueCard (eps : PlaceSign) {q : ℕ} (hq : 2 ≤ q) :
    2 ≤ residueCard eps q ∧ (residueCard eps q : ℂ) ≠ 0 := by
  cases eps with
  | split =>
    rw [residueCard_split]
    exact ⟨hq, Nat.cast_ne_zero.mpr (by omega)⟩
  | inert =>
    rw [residueCard_inert]
    have hq2 : 2 ≤ q ^ 2 := by nlinarith
    exact ⟨hq2, Nat.cast_ne_zero.mpr (by omega)⟩

/-- At `q = 3`, the inert extension residue cardinality `9` exceeds the split value `3` by `6`. -/
theorem residueCard_inert_sub_split_three :
    (residueCard PlaceSign.inert 3 : ℤ) - (residueCard PlaceSign.split 3 : ℤ) = 6 := by
  rw [residueCard_inert, residueCard_split]
  norm_num

/-- Kudla's unramified splitting character value `χ_v(ϖ_v) = ω_{E_v/F_v}(ϖ_v)^n` in rank `n`. -/
def kudlaSplitVal (eps : PlaceSign) (n : ℕ) : ℂ :=
  quadSign eps ^ n

@[scoped simp] theorem kudlaSplitVal_split (n : ℕ) : kudlaSplitVal PlaceSign.split n = 1 := by
  unfold kudlaSplitVal
  rw [quadSign_split, one_pow]

theorem kudlaSplitVal_inert (n : ℕ) : kudlaSplitVal PlaceSign.inert n = (-1 : ℂ) ^ n := rfl

/-- Parity dichotomy for Kudla's splitting character at an unramified inert place: `+1` in even
rank `2 * m` and `-1` in odd rank `2 * m + 1`. -/
theorem kudlaSplitVal_inert_parity (m : ℕ) :
    kudlaSplitVal PlaceSign.inert (2 * m) = 1 ∧
      kudlaSplitVal PlaceSign.inert (2 * m + 1) = -1 := by
  unfold kudlaSplitVal
  rw [quadSign_inert, pow_add, pow_mul]
  norm_num

/-- Kudla splitting-character twist law: because `ω_v(ϖ_v)^2 = 1`, multiplying `χ_v(ϖ_v) = ω_v^n`
by `ω_v^{n - j}` recovers `ω_v^j` for every `j ≤ n`. -/
theorem kudlaSplitVal_mul_pow_sub (eps : PlaceSign) {n j : ℕ} (hjn : j ≤ n) :
    kudlaSplitVal eps n * quadSign eps ^ (n - j) = quadSign eps ^ j := by
  unfold kudlaSplitVal
  set d : ℕ := n - j
  rw [(Nat.sub_add_cancel hjn).symm, pow_add]
  have hsq : quadSign eps ^ d * quadSign eps ^ d = 1 := by
    rw [← sq, ← pow_mul, mul_comm d 2, pow_mul, quadSign_sq, one_pow]
  calc
    (quadSign eps ^ d * quadSign eps ^ j) * quadSign eps ^ d
        = (quadSign eps ^ d * quadSign eps ^ d) * quadSign eps ^ j := by ring
    _ = quadSign eps ^ j := by rw [hsq, one_mul]

/-- Reciprocal Hecke–Tate normalizing polynomial
`D_{n, ε}(q, X) = ∏_{k=0}^{n-1} (1 - ε^{k+1} q^{-(k+1)} X) ∈ ℂ[X]`. -/
noncomputable def normalizingPoly (eps : PlaceSign) (q n : ℕ) : Polynomial ℂ :=
  ∏ k ∈ Finset.range n,
    (1 - Polynomial.C (quadSign eps ^ (k + 1) * ((q : ℂ) ^ (k + 1))⁻¹) * Polynomial.X)

/-- Evaluating `normalizingPoly` at `u = 0` yields `1` for all `eps`, `q`, and `n`. -/
theorem normalizingPoly_eval_zero (eps : PlaceSign) (q n : ℕ) :
    (normalizingPoly eps q n).eval 0 = 1 := by
  unfold normalizingPoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_one (fun _ _ ↦ by simp)

/-- Pointwise evaluation formula for `normalizingPoly eps q n` at `u ∈ ℂ`. -/
theorem normalizingPoly_eval (eps : PlaceSign) (q n : ℕ) (u : ℂ) :
    (normalizingPoly eps q n).eval u =
      ∏ k ∈ Finset.range n, (1 - quadSign eps ^ (k + 1) * ((q : ℂ) ^ (k + 1))⁻¹ * u) := by
  unfold normalizingPoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl (fun _ _ ↦ by simp [mul_assoc])

/-- Stepwise recurrence for `normalizingPoly` from rank `n` to rank `n + 1`. -/
theorem normalizingPoly_succ_eval (eps : PlaceSign) (q n : ℕ) (u : ℂ) :
    (normalizingPoly eps q (n + 1)).eval u =
      (normalizingPoly eps q n).eval u *
        (1 - quadSign eps ^ (n + 1) * ((q : ℂ) ^ (n + 1))⁻¹ * u) := by
  rw [normalizingPoly_eval, normalizingPoly_eval, Finset.prod_range_succ]

/-- Local Hecke–Tate Euler factor `L_v(s, ω_{E_v/F_v}^j) = (1 - ε^j q^{-s})⁻¹`. -/
noncomputable def heckeTateFactor (eps : PlaceSign) (q j : ℕ) (s : ℂ) : ℂ :=
  (1 - quadSign eps ^ j * (q : ℂ) ^ (-s))⁻¹

/-- Under `1 - ε^j q^{-s} ≠ 0`, `heckeTateFactor` is nonzero and inverts `1 - ε^j q^{-s}`. -/
theorem heckeTateFactor_mul_cancel (eps : PlaceSign) (q j : ℕ) (s : ℂ)
    (hden : 1 - quadSign eps ^ j * (q : ℂ) ^ (-s) ≠ 0) :
    heckeTateFactor eps q j s * (1 - quadSign eps ^ j * (q : ℂ) ^ (-s)) = 1 ∧
      heckeTateFactor eps q j s ≠ 0 :=
  ⟨inv_mul_cancel₀ hden, inv_ne_zero hden⟩

/-- Normalizing Hecke–Tate Euler product `N_{n, ε}(q, s) = D_{n, ε}(q, q^{-2s})⁻¹`. -/
noncomputable def normalizingEulerProd (eps : PlaceSign) (q n : ℕ) (s : ℂ) : ℂ :=
  ((normalizingPoly eps q n).eval ((q : ℂ) ^ (-2 * s)))⁻¹

/-- At rank `0`, the normalizing Euler product equals `1`. -/
theorem normalizingEulerProd_zero (eps : PlaceSign) (q : ℕ) (s : ℂ) :
    normalizingEulerProd eps q 0 s = 1 := by
  unfold normalizingEulerProd normalizingPoly
  simp

private theorem cpow_inv_nat_mul_neg_two {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (s : ℂ) :
    ((q : ℂ) ^ m)⁻¹ * (q : ℂ) ^ (-2 * s) = (q : ℂ) ^ (-(2 * s + (m : ℂ))) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show -(2 * s + (m : ℂ)) = -(m : ℂ) + (-2 * s) by ring,
    Complex.cpow_add _ _ hq0, Complex.cpow_neg, Complex.cpow_natCast]

/-- Evaluation of `normalizingPoly` at `u = q^{-2s}` as `∏_{j=1}^n (1 - ε^j q^{-(2s + j)})`. -/
theorem normalizingPoly_eval_cpow (eps : PlaceSign) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (s : ℂ) :
    (normalizingPoly eps q n).eval ((q : ℂ) ^ (-2 * s)) =
      ∏ k ∈ Finset.range n,
        (1 - quadSign eps ^ (k + 1) * (q : ℂ) ^ (-(2 * s + ((k + 1 : ℕ) : ℂ)))) := by
  rw [normalizingPoly_eval]
  exact Finset.prod_congr rfl (fun k _ ↦ by rw [mul_assoc, cpow_inv_nat_mul_neg_two hq (k + 1) s])

/-- When `2 ≤ q` and `D_{n, ε}(q, q^{-2s}) ≠ 0`, `N_{n, ε}(q, s)` equals
`∏_{j=1}^n L_v(2s + j, ω_{E_v/F_v}^j)` and is nonzero. -/
theorem normalizingEulerProd_eq_prod (eps : PlaceSign) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) (s : ℂ) (hD : (normalizingPoly eps q n).eval ((q : ℂ) ^ (-2 * s)) ≠ 0) :
    normalizingEulerProd eps q n s =
      (∏ k ∈ Finset.range n, heckeTateFactor eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ))) ∧
      normalizingEulerProd eps q n s ≠ 0 := by
  refine ⟨?_, inv_ne_zero hD⟩
  unfold normalizingEulerProd heckeTateFactor
  rw [normalizingPoly_eval_cpow eps hq n s, ← Finset.prod_inv_distrib]

/-- Single-coordinate reciprocal base-change factor at rank `n`:
`(1 - α q^{-(s + 1/2)})(1 - α⁻¹ q^{-(s + 1/2)})` (split) or `1 - (-1)^n α q^{-(2s + 1)}` (inert). -/
noncomputable def singleEulerRecip (eps : PlaceSign) (q n : ℕ) (α : ℂˣ) (s : ℂ) : ℂ :=
  match eps with
  | .split =>
    let t : ℂ := (q : ℂ) ^ (-(s + 1 / 2))
    (1 - (α : ℂ) * t) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * t)
  | .inert =>
    1 - kudlaSplitVal PlaceSign.inert n * (α : ℂ) * (q : ℂ) ^ (-(2 * s + 1))

@[scoped simp] theorem singleEulerRecip_inert (q n : ℕ) (α : ℂˣ) (s : ℂ) :
    singleEulerRecip PlaceSign.inert q n α s =
      1 - (-1 : ℂ) ^ n * (α : ℂ) * (q : ℂ) ^ (-(2 * s + 1)) := rfl

/-- Reciprocal polynomial `L_v(s + 1/2, BC(π_v) ⊗ χ_v)⁻¹` for `α : Fin n → ℂˣ`. -/
noncomputable def baseChangeRecip (eps : PlaceSign) (q n : ℕ) (α : Fin n → ℂˣ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, singleEulerRecip eps q n (α i) s

/-- Local base-change Euler factor `L_v(s + 1/2, BC(π_v) ⊗ χ_v) = (baseChangeRecip)⁻¹`. -/
noncomputable def baseChangeEulerFactor (eps : PlaceSign) (q n : ℕ)
    (α : Fin n → ℂˣ) (s : ℂ) : ℂ :=
  (baseChangeRecip eps q n α s)⁻¹

/-- Stepwise factorization of `singleEulerRecip` products from `Fin n` to `Fin (n + 1)`. -/
theorem baseChangeRecip_prod_castSucc (eps : PlaceSign) (q m n : ℕ)
    (α : Fin (n + 1) → ℂˣ) (s : ℂ) :
    (∏ i : Fin (n + 1), singleEulerRecip eps q m (α i) s) =
      (∏ i : Fin n, singleEulerRecip eps q m (α (Fin.castSucc i)) s) *
        singleEulerRecip eps q m (α (Fin.last n)) s :=
  Fin.prod_univ_castSucc (fun i ↦ singleEulerRecip eps q m (α i) s)

/-- In the inert case (`2 ≤ q`), `q_E^{-(s + 1/2)} = (q²)^{-(s + 1/2)}` equals `q^{-(2s + 1)}`. -/
theorem inert_extension_cpow_eq {q : ℕ} (hq : 2 ≤ q) (s : ℂ) :
    (residueCard PlaceSign.inert q : ℂ) ^ (-(s + 1 / 2)) = (q : ℂ) ^ (-(2 * s + 1)) := by
  rw [residueCard_inert]
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 0 ≤ q)
  have hcast : ((q ^ 2 : ℕ) : ℂ) = ((q : ℝ) : ℂ) * ((q : ℝ) : ℂ) := by
    push_cast
    ring
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcast, Complex.mul_cpow_ofReal_nonneg hq_nn hq_nn,
    show -(2 * s + 1) = -(s + 1 / 2) + -(s + 1 / 2) by ring, Complex.cpow_add _ _ hq0]
  simp

/-- Nonvanishing cancellation law for `baseChangeEulerFactor` when `baseChangeRecip ≠ 0`. -/
theorem baseChangeEulerFactor_mul_cancel (eps : PlaceSign) (q n : ℕ)
    (α : Fin n → ℂˣ) (s : ℂ) (hBC : baseChangeRecip eps q n α s ≠ 0) :
    baseChangeEulerFactor eps q n α s * baseChangeRecip eps q n α s = 1 ∧
      baseChangeEulerFactor eps q n α s ≠ 0 :=
  ⟨inv_mul_cancel₀ hBC, inv_ne_zero hBC⟩

/-! ### 2. Direct Infinite-Series Cartan–Iwasawa `HasSum` Evaluations in Rank `n = 1` -/

/-- Bilateral `k`-th Cartan–Iwasawa summand (`k ∈ ℤ`) on `U_1(F_v) ≃ F_vˣ` in the split case:
`c_α^0(ϖ^k) χ_1(ϖ^k) |a(ι(ϖ^k, 1))|_v^{s + 1/2} = α^k χ_1^k t^{|k|}`. -/
noncomputable def splitRankOneTerm (α χ₁ : ℂˣ) (t : ℂ) (k : ℤ) : ℂ :=
  (α : ℂ) ^ k * (χ₁ : ℂ) ^ k * t ^ k.natAbs

@[scoped simp] theorem splitRankOneTerm_zero (α χ₁ : ℂˣ) (t : ℂ) :
    splitRankOneTerm α χ₁ t 0 = 1 := by
  unfold splitRankOneTerm
  simp

/-- On positive Cartan cosets `k = m + 1` (`m : ℕ`), `splitRankOneTerm` equals `(α χ₁ t)^{m+1}`. -/
theorem splitRankOneTerm_pos (α χ₁ : ℂˣ) (t : ℂ) (m : ℕ) :
    splitRankOneTerm α χ₁ t ((m : ℤ) + 1) = ((α : ℂ) * (χ₁ : ℂ) * t) ^ (m + 1) := by
  unfold splitRankOneTerm
  rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast,
    Int.natAbs_natCast]
  ring

/-- On negative Cartan cosets `k = -(m + 1)` (`m : ℕ`), `splitRankOneTerm` equals
`(α⁻¹ χ₁⁻¹ t)^{m+1}`. -/
theorem splitRankOneTerm_neg (α χ₁ : ℂˣ) (t : ℂ) (m : ℕ) :
    splitRankOneTerm α χ₁ t (-((m : ℤ) + 1)) =
      (((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t) ^ (m + 1) := by
  unfold splitRankOneTerm
  rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, zpow_neg,
    zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, ← inv_pow, ← inv_pow]
  ring

private theorem one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  rw [(sub_eq_zero.mp h).symm, norm_one] at hz
  exact lt_irrefl 1 hz

private theorem hasSum_geom_shift_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1)) (z * (1 - z)⁻¹) :=
  ((hasSum_geometric_of_norm_lt_one hz).mul_left z).congr_fun (fun m ↦ pow_succ' z m)

private theorem bilateral_geom_algebra (α χ₁ : ℂˣ) (t : ℂ)
    (h1 : 1 - (α : ℂ) * (χ₁ : ℂ) * t ≠ 0)
    (h2 : 1 - ((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t ≠ 0) :
    ((α : ℂ) * (χ₁ : ℂ) * t) * (1 - (α : ℂ) * (χ₁ : ℂ) * t)⁻¹ + 1 +
      (((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t) *
        (1 - ((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t)⁻¹ =
      (1 - t ^ 2) /
        ((1 - (α : ℂ) * (χ₁ : ℂ) * t) *
          (1 - ((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t)) := by
  set x : ℂ := (α : ℂ) * (χ₁ : ℂ) * t
  set y : ℂ := ((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t
  have hxy : x * y = t ^ 2 := by
    calc
      x * y = ((α : ℂ) * ((α⁻¹ : ℂˣ) : ℂ)) * ((χ₁ : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ)) * t ^ 2 := by ring
      _ = t ^ 2 := by rw [Units.mul_inv, Units.mul_inv, one_mul, one_mul]
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  have hx1 : x * (1 - x)⁻¹ * (1 - x) = x := by rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
  have hy1 : y * (1 - y)⁻¹ * (1 - y) = y := by rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  calc
    (x * (1 - x)⁻¹ + 1 + y * (1 - y)⁻¹) * ((1 - x) * (1 - y))
        = (x * (1 - x)⁻¹ * (1 - x)) * (1 - y) + (1 - x) * (1 - y) +
            (y * (1 - y)⁻¹ * (1 - y)) * (1 - x) := by ring
    _ = x * (1 - y) + (1 - x) * (1 - y) + y * (1 - x) := by rw [hx1, hy1]
    _ = 1 - t ^ 2 := by linear_combination -hxy

/-- Exact bilateral `ℤ`-indexed Cartan–Iwasawa `HasSum` in rank-one split: when
`‖α χ₁ t‖ < 1` and `‖α⁻¹ χ₁⁻¹ t‖ < 1`, the sum over `k ∈ ℤ` equals
`(1 - t²) / ((1 - α χ₁ t)(1 - α⁻¹ χ₁⁻¹ t))`. -/
theorem hasSum_splitRankOneTerm (α χ₁ : ℂˣ) (t : ℂ)
    (hpos : ‖(α : ℂ) * (χ₁ : ℂ) * t‖ < 1)
    (hneg : ‖((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t‖ < 1) :
    HasSum (splitRankOneTerm α χ₁ t)
      ((1 - t ^ 2) /
        ((1 - (α : ℂ) * (χ₁ : ℂ) * t) *
          (1 - ((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t))) := by
  have hp := (hasSum_geom_shift_one hpos).congr_fun (splitRankOneTerm_pos α χ₁ t)
  have hn := (hasSum_geom_shift_one hneg).congr_fun (splitRankOneTerm_neg α χ₁ t)
  have hbilat := HasSum.of_add_one_of_neg_add_one hp hn
  rw [splitRankOneTerm_zero] at hbilat
  rwa [bilateral_geom_algebra α χ₁ t (one_sub_ne_zero_of_norm_lt_one hpos)
    (one_sub_ne_zero_of_norm_lt_one hneg)] at hbilat

/-- Three-piece ray decomposition `1 + ∑_{k=1}^∞ (α χ₁ t)^k + ∑_{k=1}^∞ (α⁻¹ χ₁⁻¹ t)^k`,
explicit summability of both rays, and identification with
`L_v(s + 1/2, BC(π_v) ⊗ χ_v) / L_v(2s + 1, 1)` at `t = q^{-(s + 1/2)}`. -/
theorem splitRankOne_rays_eq_euler_ratio {q : ℕ} (hq : 2 ≤ q) (α χ₁ : ℂˣ) (s : ℂ)
    (hpos : ‖(α : ℂ) * (χ₁ : ℂ) * (q : ℂ) ^ (-(s + 1 / 2))‖ < 1)
    (hneg : ‖((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-(s + 1 / 2))‖ < 1)
    (hLdenom : 1 - (q : ℂ) ^ (-(2 * s + 1)) ≠ 0) :
    Summable (fun m : ℕ ↦ ((α : ℂ) * (χ₁ : ℂ) * (q : ℂ) ^ (-(s + 1 / 2))) ^ (m + 1)) ∧
      Summable (fun m : ℕ ↦
        (((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-(s + 1 / 2))) ^ (m + 1)) ∧
      1 + (∑' m : ℕ, ((α : ℂ) * (χ₁ : ℂ) * (q : ℂ) ^ (-(s + 1 / 2))) ^ (m + 1)) +
          (∑' m : ℕ, (((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) *
            (q : ℂ) ^ (-(s + 1 / 2))) ^ (m + 1)) =
        (singleEulerRecip PlaceSign.split q 1 (α * χ₁) s)⁻¹ /
          heckeTateFactor PlaceSign.split q 1 (2 * s + 1) := by
  set t : ℂ := (q : ℂ) ^ (-(s + 1 / 2))
  refine ⟨(hasSum_geom_shift_one hpos).summable, (hasSum_geom_shift_one hneg).summable, ?_⟩
  rw [(hasSum_geom_shift_one hpos).tsum_eq, (hasSum_geom_shift_one hneg).tsum_eq]
  have halg : 1 + ((α : ℂ) * (χ₁ : ℂ) * t) * (1 - (α : ℂ) * (χ₁ : ℂ) * t)⁻¹ +
      (((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t) *
        (1 - ((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t)⁻¹ =
      (1 - t ^ 2) / ((1 - (α : ℂ) * (χ₁ : ℂ) * t) *
        (1 - ((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t)) := by
    rw [← bilateral_geom_algebra α χ₁ t (one_sub_ne_zero_of_norm_lt_one hpos)
      (one_sub_ne_zero_of_norm_lt_one hneg)]
    ring
  have ht2 : t ^ 2 = (q : ℂ) ^ (-(2 * s + 1)) := by
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show -(2 * s + 1) = -(s + 1 / 2) + -(s + 1 / 2) by ring, Complex.cpow_add _ _ hq0]
    ring
  have hht_nz : heckeTateFactor PlaceSign.split q 1 (2 * s + 1) ≠ 0 := by
    unfold heckeTateFactor
    rw [quadSign_split, one_pow, one_mul]
    exact inv_ne_zero hLdenom
  rw [halg, eq_div_iff hht_nz]
  unfold singleEulerRecip heckeTateFactor
  simp only [quadSign_split, one_pow, one_mul, Units.val_mul]
  have hcomm : (((α * χ₁)⁻¹ : ℂˣ) : ℂ) = ((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) := by
    rw [mul_inv_rev, Units.val_mul]
    ring
  change ((1 - t ^ 2) /
      ((1 - (α : ℂ) * (χ₁ : ℂ) * t) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * ((χ₁⁻¹ : ℂˣ) : ℂ) * t))) *
      (1 - (q : ℂ) ^ (-(2 * s + 1)))⁻¹ =
    ((1 - (α : ℂ) * (χ₁ : ℂ) * t) * (1 - (((α * χ₁)⁻¹ : ℂˣ) : ℂ) * t))⁻¹
  rw [ht2, hcomm, div_eq_mul_inv, mul_comm (1 - (q : ℂ) ^ (-(2 * s + 1))), mul_assoc,
    mul_inv_cancel₀ hLdenom, mul_one]

/-- Single-coset local doubling integral on compact `U_1(F_v) = E_v^1 = K_1` (`n = 1` inert). -/
def inertRankOneZeta : ℂ := 1

/-- Kudla splitting-character cancellation in rank `n = 1` inert: because `n = 1` is odd,
`χ_v(ϖ_{E_v}) = -1` and `q_E = q²`, so both `L_v(s + 1/2, BC(1_{U_1}) ⊗ χ_v)` and
`L_v(2s + 1, ω_{E_v/F_v})` equal `(1 + q^{-(2s + 1)})⁻¹` and their ratio is `1`. -/
theorem inertRankOne_euler_ratio_eq_one (q : ℕ) (s : ℂ)
    (hpunc : 1 + (q : ℂ) ^ (-(2 * s + 1)) ≠ 0) :
    (singleEulerRecip PlaceSign.inert q 1 1 s)⁻¹ = (1 + (q : ℂ) ^ (-(2 * s + 1)))⁻¹ ∧
      heckeTateFactor PlaceSign.inert q 1 (2 * s + 1) = (1 + (q : ℂ) ^ (-(2 * s + 1)))⁻¹ ∧
      (singleEulerRecip PlaceSign.inert q 1 1 s)⁻¹ /
        heckeTateFactor PlaceSign.inert q 1 (2 * s + 1) = inertRankOneZeta := by
  have hnum : singleEulerRecip PlaceSign.inert q 1 1 s = 1 + (q : ℂ) ^ (-(2 * s + 1)) := by
    rw [singleEulerRecip_inert, pow_one, Units.val_one]
    ring
  have hden : heckeTateFactor PlaceSign.inert q 1 (2 * s + 1) =
      (1 + (q : ℂ) ^ (-(2 * s + 1)))⁻¹ := by
    unfold heckeTateFactor
    rw [quadSign_inert, pow_one]
    congr 1
    ring
  rw [hnum, hden]
  exact ⟨rfl, rfl, div_self (inv_ne_zero hpunc)⟩

/-! ### 3. Direct Infinite-Series Cartan–Macdonald `HasSum` on Quasi-Split `U(1, 1)(F_v)` -/

/-- Complete homogeneous symmetric polynomial `h_k(α, α⁻¹) = ∑_{i + j = k} α^i (α⁻¹)^j`
defined over `Finset.antidiagonal k` without natural-number subtraction. -/
def symHomog (α : ℂˣ) (k : ℕ) : ℂ :=
  ∑ p ∈ Finset.antidiagonal k, (α : ℂ) ^ p.1 * ((α⁻¹ : ℂˣ) : ℂ) ^ p.2

@[scoped simp] theorem symHomog_zero (α : ℂˣ) : symHomog α 0 = 1 := by
  unfold symHomog
  rw [Finset.Nat.antidiagonal_zero]
  simp

/-- Weyl inversion symmetry `h_k(α⁻¹, α) = h_k(α, α⁻¹)` for all `k ∈ ℕ`. -/
theorem symHomog_inv (α : ℂˣ) (k : ℕ) : symHomog α⁻¹ k = symHomog α k := by
  unfold symHomog
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
  · intro p
    rw [Finset.mem_antidiagonal, Finset.mem_antidiagonal, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap, add_comm]
  · intro p _
    rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, inv_inv, mul_comm]

/-- One-step recurrence `h_{k+1}(α, α⁻¹) = α^{k+1} + α⁻¹ h_k(α, α⁻¹)`. -/
theorem symHomog_succ (α : ℂˣ) (k : ℕ) :
    symHomog α (k + 1) = (α : ℂ) ^ (k + 1) + ((α⁻¹ : ℂˣ) : ℂ) * symHomog α k := by
  unfold symHomog
  rw [Finset.Nat.antidiagonal_succ', Finset.sum_cons, Finset.sum_map, Finset.mul_sum]
  simp only [pow_zero, mul_one, add_right_inj]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  dsimp [Function.Embedding.prodMap]
  rw [Function.Embedding.refl_apply, pow_succ']
  ring

/-- Degree-one complete homogeneous polynomial `h_1(α, α⁻¹) = α + α⁻¹`. -/
theorem symHomog_one (α : ℂˣ) : symHomog α 1 = (α : ℂ) + ((α⁻¹ : ℂˣ) : ℂ) := by
  rw [symHomog_succ α 0, symHomog_zero]
  ring

/-- Two-step symmetric recurrence `h_{k+2}(α, α⁻¹) = α^{k+2} + (α⁻¹)^{k+2} + h_k(α, α⁻¹)`. -/
theorem symHomog_add_two (α : ℂˣ) (k : ℕ) :
    symHomog α (k + 2) = (α : ℂ) ^ (k + 2) + ((α⁻¹ : ℂˣ) : ℂ) ^ (k + 2) + symHomog α k := by
  unfold symHomog
  rw [Finset.Nat.antidiagonal_succ_succ', Finset.sum_cons, Finset.sum_cons, Finset.sum_map]
  simp only [pow_zero, one_mul, mul_one]
  have htail :
      (∑ p ∈ Finset.antidiagonal k, (α : ℂ) ^ (p.1 + 1) * ((α⁻¹ : ℂˣ) : ℂ) ^ (p.2 + 1)) =
        ∑ p ∈ Finset.antidiagonal k, (α : ℂ) ^ p.1 * ((α⁻¹ : ℂˣ) : ℂ) ^ p.2 := by
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [pow_succ', pow_succ']
    calc
      ((α : ℂ) * (α : ℂ) ^ p.1) * (((α⁻¹ : ℂˣ) : ℂ) * ((α⁻¹ : ℂˣ) : ℂ) ^ p.2)
          = ((α : ℂ) * ((α⁻¹ : ℂˣ) : ℂ)) * ((α : ℂ) ^ p.1 * ((α⁻¹ : ℂˣ) : ℂ) ^ p.2) := by ring
      _ = (α : ℂ) ^ p.1 * ((α⁻¹ : ℂˣ) : ℂ) ^ p.2 := by rw [Units.mul_inv, one_mul]
  dsimp [Function.Embedding.prodMap]
  rw [htail]
  ring

/-- Cauchy-product generating series `HasSum` for `h_k(α, α⁻¹) X^k` when `‖α X‖ < 1` and
`‖α⁻¹ X‖ < 1`. -/
theorem hasSum_symHomog (α : ℂˣ) (X : ℂ)
    (h1 : ‖(α : ℂ) * X‖ < 1) (h2 : ‖((α⁻¹ : ℂˣ) : ℂ) * X‖ < 1) :
    HasSum (fun k : ℕ ↦ symHomog α k * X ^ k)
      (((1 - (α : ℂ) * X) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * X))⁻¹) := by
  set f : ℕ → ℂ := fun i ↦ ((α : ℂ) * X) ^ i
  set g : ℕ → ℂ := fun j ↦ (((α⁻¹ : ℂˣ) : ℂ) * X) ^ j
  have hf_norm : Summable (fun i : ℕ ↦ ‖f i‖) := by
    simp_rw [f, norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) h1
  have hg_norm : Summable (fun j : ℕ ↦ ‖g j‖) := by
    simp_rw [g, norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) h2
  have hterm : ∀ k : ℕ,
      (∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2) = symHomog α k * X ^ k := by
    intro k
    unfold symHomog
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    simp only [f, g, mul_pow]
    calc
      ((α : ℂ) ^ p.1 * X ^ p.1) * (((α⁻¹ : ℂˣ) : ℂ) ^ p.2 * X ^ p.2)
          = (α : ℂ) ^ p.1 * ((α⁻¹ : ℂˣ) : ℂ) ^ p.2 * (X ^ p.1 * X ^ p.2) := by ring
      _ = (α : ℂ) ^ p.1 * ((α⁻¹ : ℂˣ) : ℂ) ^ p.2 * X ^ k := by rw [← pow_add, hpk]
  have hsum_anti : Summable (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm).of_norm
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  rw [(hasSum_geometric_of_norm_lt_one h1).tsum_eq,
    (hasSum_geometric_of_norm_lt_one h2).tsum_eq, ← mul_inv] at htsum
  have hh := hsum_anti.hasSum
  rw [← htsum] at hh
  exact hh.congr_fun (fun k ↦ (hterm k).symm)

/-- Cartan double-coset Haar volume `V_k = vol(K m(ϖ^k) K)` on quasi-split `U(1, 1)(F_v)`:
`V_0 = 1` and `V_{m+1} = q^{2(m+1)}(1 + q⁻¹)`. -/
noncomputable def inertRankTwoVol (q : ℕ) : ℕ → ℂ
  | 0 => 1
  | m + 1 => (q : ℂ) ^ (2 * (m + 1)) * (1 + (q : ℂ)⁻¹)

@[scoped simp] theorem inertRankTwoVol_zero (q : ℕ) : inertRankTwoVol q 0 = 1 := rfl

/-- For `2 ≤ q`, the positive Cartan double-coset volume simplifies without division to
`q^{2m + 1}(q + 1)`. -/
theorem inertRankTwoVol_succ {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    inertRankTwoVol q (m + 1) = (q : ℂ) ^ (2 * m + 1) * ((q : ℂ) + 1) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold inertRankTwoVol
  field_simp [hq0]
  ring

/-- When `2 ≤ q`, every Cartan double-coset volume `inertRankTwoVol q k` is nonzero. -/
theorem inertRankTwoVol_ne_zero {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : inertRankTwoVol q k ≠ 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases k with
  | zero => exact one_ne_zero
  | succ m =>
    rw [inertRankTwoVol_succ hq m]
    refine mul_ne_zero (pow_ne_zero _ hq0) (fun hsum ↦ ?_)
    have hq_real : (q : ℝ) + 1 = 0 := by exact_mod_cast hsum
    have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith

/-- Volume-weighted Macdonald spherical coefficient `W_k(q, α) = V_k c_α^0(m(ϖ^k))` on
quasi-split `U(1, 1)(F_v)`. -/
noncomputable def inertRankTwoWeightedCoeff (q : ℕ) (α : ℂˣ) : ℕ → ℂ
  | 0 => 1
  | 1 => (q : ℂ) * (symHomog α 1 + (1 - (q : ℂ)⁻¹) * symHomog α 0)
  | m + 2 =>
    (q : ℂ) ^ (m + 2) *
      (symHomog α (m + 2) + (1 - (q : ℂ)⁻¹) * symHomog α (m + 1) - (q : ℂ)⁻¹ * symHomog α m)

@[scoped simp] theorem inertRankTwoWeightedCoeff_zero (q : ℕ) (α : ℂˣ) :
    inertRankTwoWeightedCoeff q α 0 = 1 := rfl

/-- Normalized Macdonald `K_v`-spherical matrix coefficient `c_α^0(m(ϖ^k)) = W_k / V_k`. -/
noncomputable def inertRankTwoMatrixCoeff (q : ℕ) (α : ℂˣ) (k : ℕ) : ℂ :=
  inertRankTwoWeightedCoeff q α k / inertRankTwoVol q k

/-- Volume-weighted factorization `W_k(q, α) = V_k · c_α^0(m(ϖ^k))`, identity normalization
`c_α^0(1) = 1`, and Weyl inversion symmetry `c_{α⁻¹}^0 = c_α^0` when `2 ≤ q`. -/
theorem inertRankTwoMatrixCoeff_symm {q : ℕ} (hq : 2 ≤ q) (α : ℂˣ) (k : ℕ) :
    inertRankTwoMatrixCoeff q α 0 = 1 ∧
      inertRankTwoWeightedCoeff q α k = inertRankTwoVol q k * inertRankTwoMatrixCoeff q α k ∧
      inertRankTwoMatrixCoeff q α⁻¹ k = inertRankTwoMatrixCoeff q α k := by
  have hz : inertRankTwoMatrixCoeff q α 0 = 1 := by
    unfold inertRankTwoMatrixCoeff
    rw [inertRankTwoWeightedCoeff_zero, inertRankTwoVol_zero, div_one]
  refine ⟨hz, (mul_div_cancel₀ _ (inertRankTwoVol_ne_zero hq k)).symm, ?_⟩
  unfold inertRankTwoMatrixCoeff
  congr 1
  match k with
  | 0 => rfl
  | 1 => simp only [inertRankTwoWeightedCoeff, symHomog_inv]
  | m + 2 => simp only [inertRankTwoWeightedCoeff, symHomog_inv]

/-- Trivial-representation Macdonald specialization on `U(1, 1)(F_v)`: at Satake parameter
`α = q` (`2 ≤ q`), `c_q^0(m(ϖ^k)) = 1` identically for every `k ∈ ℕ`. -/
theorem inertRankTwoMatrixCoeff_trivRep {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    inertRankTwoMatrixCoeff q (Units.mk0 (q : ℂ) (Nat.cast_ne_zero.mpr (by omega))) k = 1 := by
  set qU : ℂˣ := Units.mk0 (q : ℂ) (Nat.cast_ne_zero.mpr (by omega))
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqU_inv : ((qU⁻¹ : ℂˣ) : ℂ) = (q : ℂ)⁻¹ := Units.val_inv_eq_inv_val qU
  have hstep : ∀ r : ℕ, symHomog qU (r + 1) - (q : ℂ)⁻¹ * symHomog qU r = (q : ℂ) ^ (r + 1) := by
    intro r
    rw [symHomog_succ, show (qU : ℂ) = (q : ℂ) from rfl, hqU_inv]
    ring
  unfold inertRankTwoMatrixCoeff
  rw [div_eq_one_iff_eq (inertRankTwoVol_ne_zero hq k)]
  match k with
  | 0 => rfl
  | 1 =>
    simp only [inertRankTwoWeightedCoeff]
    rw [inertRankTwoVol_succ hq 0, symHomog_one, symHomog_zero,
      show (qU : ℂ) = (q : ℂ) from rfl, hqU_inv]
    field_simp [hq0]
    ring
  | m + 2 =>
    simp only [inertRankTwoWeightedCoeff, inertRankTwoVol]
    rw [show symHomog qU (m + 2) + (1 - (q : ℂ)⁻¹) * symHomog qU (m + 1) -
        (q : ℂ)⁻¹ * symHomog qU m = (q : ℂ) ^ (m + 2) + (q : ℂ) ^ (m + 1) by
      linear_combination hstep (m + 1) + hstep m]
    field_simp [hq0]
    ring

private def shiftOneSeq (b : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => b * a k

private def shiftTwoSeq (c : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | m + 2 => c * a m

private theorem hasSum_shiftOneSeq (b : ℂ) {a : ℕ → ℂ} {S : ℂ} (ha : HasSum a S) :
    HasSum (shiftOneSeq b a) (b * S) := by
  have h1 : HasSum (fun k : ℕ ↦ shiftOneSeq b a (k + 1)) (b * S) := ha.mul_left b
  simpa [shiftOneSeq] using h1.zero_add

private theorem hasSum_shiftTwoSeq (c : ℂ) {a : ℕ → ℂ} {S : ℂ} (ha : HasSum a S) :
    HasSum (shiftTwoSeq c a) (c * S) := by
  have hstep := hasSum_shiftOneSeq 1 (hasSum_shiftOneSeq c ha)
  rw [one_mul] at hstep
  refine hstep.congr_fun (fun k ↦ ?_)
  match k with
  | 0 => rfl
  | 1 => simp [shiftTwoSeq, shiftOneSeq]
  | m + 2 => simp [shiftTwoSeq, shiftOneSeq]

/-- Direct infinite-series Cartan–Macdonald `HasSum` on quasi-split `U(1, 1)(F_v)`:
for `2 ≤ q`, `‖α X‖ < 1`, and `‖α⁻¹ X‖ < 1`,
`∑_{k=0}^∞ V_k c_α^0(m(ϖ^k)) (q⁻¹ X)^k = (1 + X)(1 - q⁻¹ X) / ((1 - α X)(1 - α⁻¹ X))`. -/
theorem hasSum_inertRankTwo_cartan {q : ℕ} (hq : 2 ≤ q) (α : ℂˣ) (X : ℂ)
    (h1 : ‖(α : ℂ) * X‖ < 1) (h2 : ‖((α⁻¹ : ℂˣ) : ℂ) * X‖ < 1) :
    HasSum
      (fun k : ℕ ↦ inertRankTwoVol q k * inertRankTwoMatrixCoeff q α k * ((q : ℂ)⁻¹ * X) ^ k)
      (((1 + X) * (1 - (q : ℂ)⁻¹ * X)) / ((1 - (α : ℂ) * X) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * X))) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set a : ℕ → ℂ := fun k ↦ symHomog α k * X ^ k
  set S : ℂ := ((1 - (α : ℂ) * X) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * X))⁻¹
  have ha : HasSum a S := hasSum_symHomog α X h1 h2
  have hcomb := (ha.add (hasSum_shiftOneSeq ((1 - (q : ℂ)⁻¹) * X) ha)).add
    (hasSum_shiftTwoSeq (-(q : ℂ)⁻¹ * X ^ 2) ha)
  rw [show S + (1 - (q : ℂ)⁻¹) * X * S + -(q : ℂ)⁻¹ * X ^ 2 * S =
      ((1 + X) * (1 - (q : ℂ)⁻¹ * X)) / ((1 - (α : ℂ) * X) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * X)) by
    rw [div_eq_mul_inv]
    ring] at hcomb
  refine hcomb.congr_fun (fun k ↦ ?_)
  rw [← (inertRankTwoMatrixCoeff_symm hq α k).2.1]
  match k with
  | 0 => simp [a, shiftOneSeq, shiftTwoSeq]
  | 1 =>
    simp only [inertRankTwoWeightedCoeff, shiftOneSeq, shiftTwoSeq, a, pow_zero, pow_one, mul_one]
    have hq_inv : (q : ℂ) * ((q : ℂ)⁻¹ * X) = X := by rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
    calc
      (q : ℂ) * (symHomog α 1 + (1 - (q : ℂ)⁻¹) * symHomog α 0) * ((q : ℂ)⁻¹ * X)
          = (symHomog α 1 + (1 - (q : ℂ)⁻¹) * symHomog α 0) * ((q : ℂ) * ((q : ℂ)⁻¹ * X)) := by
            ring
      _ = symHomog α 1 * X + (1 - (q : ℂ)⁻¹) * X * symHomog α 0 + 0 := by
            rw [hq_inv]
            ring
  | m + 2 =>
    simp only [inertRankTwoWeightedCoeff, shiftOneSeq, shiftTwoSeq, a]
    have hqk : (q : ℂ) ^ (m + 2) * ((q : ℂ)⁻¹ * X) ^ (m + 2) = X ^ (m + 2) := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_mul]
    calc
      (q : ℂ) ^ (m + 2) * (symHomog α (m + 2) + (1 - (q : ℂ)⁻¹) * symHomog α (m + 1) -
            (q : ℂ)⁻¹ * symHomog α m) * ((q : ℂ)⁻¹ * X) ^ (m + 2)
          = (symHomog α (m + 2) + (1 - (q : ℂ)⁻¹) * symHomog α (m + 1) -
              (q : ℂ)⁻¹ * symHomog α m) * ((q : ℂ) ^ (m + 2) * ((q : ℂ)⁻¹ * X) ^ (m + 2)) := by
            ring
      _ = symHomog α (m + 2) * X ^ (m + 2) + (1 - (q : ℂ)⁻¹) * X * (symHomog α (m + 1) *
            X ^ (m + 1)) + -(q : ℂ)⁻¹ * X ^ 2 * (symHomog α m * X ^ m) := by
          rw [hqk]
          ring

/-- Identification of the infinite Cartan–Macdonald `HasSum` on `U(1, 1)(F_v)` at
`X = q^{-(2s + 1)}` with `L_v(s + 1/2, BC(π_v) ⊗ χ_v) / (L_v(2s + 1, ω_v) L_v(2s + 2, 1))`. -/
theorem inertRankTwo_cartan_eq_euler_ratio {q : ℕ} (hq : 2 ≤ q) (α : ℂˣ) (s : ℂ)
    (h1 : ‖(α : ℂ) * (q : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (h2 : ‖((α⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (hL1 : 1 + (q : ℂ) ^ (-(2 * s + 1)) ≠ 0)
    (hL2 : 1 - (q : ℂ) ^ (-(2 * s + 2)) ≠ 0) :
    HasSum
      (fun k : ℕ ↦ inertRankTwoVol q k * inertRankTwoMatrixCoeff q α k *
        ((q : ℂ)⁻¹ * (q : ℂ) ^ (-(2 * s + 1))) ^ k)
      (baseChangeEulerFactor PlaceSign.inert q 2 ![α, α⁻¹] s /
        (heckeTateFactor PlaceSign.inert q 1 (2 * s + 1) *
          heckeTateFactor PlaceSign.inert q 2 (2 * s + 2))) := by
  set X : ℂ := (q : ℂ) ^ (-(2 * s + 1))
  suffices hval :
      ((1 + X) * (1 - (q : ℂ)⁻¹ * X)) / ((1 - (α : ℂ) * X) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * X)) =
        baseChangeEulerFactor PlaceSign.inert q 2 ![α, α⁻¹] s /
          (heckeTateFactor PlaceSign.inert q 1 (2 * s + 1) *
            heckeTateFactor PlaceSign.inert q 2 (2 * s + 2)) by
    rw [← hval]
    exact hasSum_inertRankTwo_cartan hq α X h1 h2
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqX : (q : ℂ)⁻¹ * X = (q : ℂ) ^ (-(2 * s + 2)) := by
    rw [show -(2 * s + 2) = -(1 : ℂ) + -(2 * s + 1) by ring,
      Complex.cpow_add _ _ hq0, Complex.cpow_neg, Complex.cpow_one]
  unfold baseChangeEulerFactor baseChangeRecip heckeTateFactor
  rw [Fin.prod_univ_two, singleEulerRecip_inert, singleEulerRecip_inert]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, quadSign_inert]
  rw [hqX, show 1 - (-1 : ℂ) ^ 1 * (q : ℂ) ^ (-(2 * s + 1)) = 1 + X by ring,
    show 1 - (-1 : ℂ) ^ 2 * (q : ℂ) ^ (-(2 * s + 2)) = 1 - (q : ℂ) ^ (-(2 * s + 2)) by ring,
    show 1 - (-1 : ℂ) ^ 2 * (α : ℂ) * X = 1 - (α : ℂ) * X by ring,
    show 1 - (-1 : ℂ) ^ 2 * ((α⁻¹ : ℂˣ) : ℂ) * X = 1 - ((α⁻¹ : ℂˣ) : ℂ) * X by ring,
    eq_div_iff (mul_ne_zero (inv_ne_zero hL1) (inv_ne_zero hL2)), div_eq_mul_inv]
  calc
    (1 + X) * (1 - (q : ℂ) ^ (-(2 * s + 2))) *
        ((1 - (α : ℂ) * X) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * X))⁻¹ *
        ((1 + X)⁻¹ * (1 - (q : ℂ) ^ (-(2 * s + 2)))⁻¹)
        = ((1 + X) * (1 + X)⁻¹) *
            ((1 - (q : ℂ) ^ (-(2 * s + 2))) * (1 - (q : ℂ) ^ (-(2 * s + 2)))⁻¹) *
            ((1 - (α : ℂ) * X) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * X))⁻¹ := by ring
    _ = ((1 - (α : ℂ) * X) * (1 - ((α⁻¹ : ℂˣ) : ℂ) * X))⁻¹ := by
          rw [mul_inv_cancel₀ hL1, mul_inv_cancel₀ hL2]
          ring

/-- Trivial-representation Euler-factor cancellation on `U(1, 1)(F_v)`: at `α = q`, the
`(1 - q⁻¹ X)` factor cancels identically whenever `1 - q^{-2s} ≠ 0` and `1 - q^{-(2s + 2)} ≠ 0`. -/
theorem inertRankTwo_trivRep_euler_eq {q : ℕ} (hq : 2 ≤ q) (s : ℂ)
    (hden0 : 1 - (q : ℂ) ^ (-2 * s) ≠ 0) (hden2 : 1 - (q : ℂ) ^ (-(2 * s + 2)) ≠ 0) :
    let X : ℂ := (q : ℂ) ^ (-(2 * s + 1))
    ((1 + X) * (1 - (q : ℂ)⁻¹ * X)) / ((1 - (q : ℂ) * X) * (1 - (q : ℂ)⁻¹ * X)) =
        (1 + (q : ℂ) ^ (-(2 * s + 1))) / (1 - (q : ℂ) ^ (-2 * s)) ∧
      ((1 + (q : ℂ) ^ (-(2 * s + 1))) / (1 - (q : ℂ) ^ (-2 * s))) *
        (1 - (q : ℂ) ^ (-2 * s)) = 1 + (q : ℂ) ^ (-(2 * s + 1)) := by
  intro X
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqX_mul : (q : ℂ) * X = (q : ℂ) ^ (-2 * s) := by
    rw [show -2 * s = (1 : ℂ) + -(2 * s + 1) by ring, Complex.cpow_add _ _ hq0, Complex.cpow_one]
  have hqX_inv : (q : ℂ)⁻¹ * X = (q : ℂ) ^ (-(2 * s + 2)) := by
    rw [show -(2 * s + 2) = -(1 : ℂ) + -(2 * s + 1) by ring,
      Complex.cpow_add _ _ hq0, Complex.cpow_neg, Complex.cpow_one]
  exact ⟨by rw [hqX_mul, hqX_inv, mul_div_mul_right _ _ hden2], div_mul_cancel₀ _ hden0⟩

/-! ### 4. General Rank-`n` Gindikin–Karpelevich Telescoping Doubling Formula -/

/-- Level-`m` Gindikin–Karpelevich filtration weight `C_m(s) = ∏_{j=1}^m L_v(2s + j, ω_v^j)`. -/
noncomputable def gkFiltrationWeight (eps : PlaceSign) (q m : ℕ) (s : ℂ) : ℂ :=
  ∏ k ∈ Finset.range m, heckeTateFactor eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ))

@[scoped simp] theorem gkFiltrationWeight_zero (eps : PlaceSign) (q : ℕ) (s : ℂ) :
    gkFiltrationWeight eps q 0 s = 1 := by
  unfold gkFiltrationWeight
  simp

/-- Stepwise recurrence `C_{m+1}(s) = C_m(s) · L_v(2s + m + 1, ω_v^{m+1})`. -/
theorem gkFiltrationWeight_succ (eps : PlaceSign) (q m : ℕ) (s : ℂ) :
    gkFiltrationWeight eps q (m + 1) s =
      gkFiltrationWeight eps q m s *
        heckeTateFactor eps q (m + 1) (2 * s + ((m + 1 : ℕ) : ℂ)) :=
  Finset.prod_range_succ _ m

/-- Nonvanishing of `gkFiltrationWeight eps q m s` under punctured denominator guards. -/
theorem gkFiltrationWeight_ne_zero (eps : PlaceSign) (q m : ℕ) (s : ℂ)
    (hD : ∀ k ∈ Finset.range m,
      1 - quadSign eps ^ (k + 1) * (q : ℂ) ^ (-(2 * s + ((k + 1 : ℕ) : ℂ))) ≠ 0) :
    gkFiltrationWeight eps q m s ≠ 0 := by
  unfold gkFiltrationWeight
  exact Finset.prod_ne_zero_iff.mpr (fun k hk ↦ inv_ne_zero (hD k hk))

/-- Parabolic doubling stage factor at filtration index `k` (`0 ≤ k < n`): combines
`(singleEulerRecip eps q n α_k s)⁻¹` with the Gindikin–Karpelevich ratio `C_k(s) / C_{k+1}(s)`. -/
noncomputable def doublingStageFactor (eps : PlaceSign) (q n : ℕ)
    (αk : ℂˣ) (k : ℕ) (s : ℂ) : ℂ :=
  (singleEulerRecip eps q n αk s)⁻¹ *
    (gkFiltrationWeight eps q k s / gkFiltrationWeight eps q (k + 1) s)

/-- Clearing the `(k + 1)`-st Hecke–Tate factor from `doublingStageFactor` recovers
`(singleEulerRecip eps q n α_k s)⁻¹`. -/
theorem doublingStageFactor_mul_heckeTate (eps : PlaceSign) (q n : ℕ)
    (αk : ℂˣ) (k : ℕ) (s : ℂ)
    (hD : ∀ j ∈ Finset.range (k + 1),
      1 - quadSign eps ^ (j + 1) * (q : ℂ) ^ (-(2 * s + ((j + 1 : ℕ) : ℂ))) ≠ 0) :
    doublingStageFactor eps q n αk k s *
        heckeTateFactor eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ)) =
      (singleEulerRecip eps q n αk s)⁻¹ := by
  have hDk : ∀ j ∈ Finset.range k,
      1 - quadSign eps ^ (j + 1) * (q : ℂ) ^ (-(2 * s + ((j + 1 : ℕ) : ℂ))) ≠ 0 := by
    intro j hj
    apply hD j
    rw [Finset.mem_range] at hj ⊢
    omega
  have hCk : gkFiltrationWeight eps q k s ≠ 0 := gkFiltrationWeight_ne_zero eps q k s hDk
  have hht : heckeTateFactor eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ)) ≠ 0 :=
    inv_ne_zero (hD k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  unfold doublingStageFactor
  rw [gkFiltrationWeight_succ, mul_assoc, div_mul_eq_mul_div, mul_comm (gkFiltrationWeight _ _ _ _),
    mul_div_mul_left _ _ hht, div_self hCk, mul_one]

/-- Product of parabolic doubling stage factors across an `n`-step filtration `α : Fin n → ℂˣ`. -/
noncomputable def doublingStageProd (eps : PlaceSign) (q n : ℕ) (α : Fin n → ℂˣ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, doublingStageFactor eps q n (α i) i.val s

/-- Normalized hyperspecial unramified doubling zeta value
`Z_v(s, c_v^0, Φ_v^0, χ_v) = L_v(s + 1/2, BC(π_v) ⊗ χ_v) / ∏_{j=1}^n L_v(2s + j, ω_v^j)`. -/
noncomputable def doublingZeta (eps : PlaceSign) (q n : ℕ) (α : Fin n → ℂˣ) (s : ℂ) : ℂ :=
  baseChangeEulerFactor eps q n α s / gkFiltrationWeight eps q n s

/-- Identification of `doublingZeta` with `baseChangeEulerFactor / normalizingEulerProd` when
`2 ≤ q` and `D_{n, ε}(q, q^{-2s}) ≠ 0`. -/
theorem doublingZeta_eq_div_eulerProd (eps : PlaceSign) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) (α : Fin n → ℂˣ) (s : ℂ)
    (hD : (normalizingPoly eps q n).eval ((q : ℂ) ^ (-2 * s)) ≠ 0) :
    doublingZeta eps q n α s =
      baseChangeEulerFactor eps q n α s / normalizingEulerProd eps q n s := by
  unfold doublingZeta gkFiltrationWeight
  rw [(normalizingEulerProd_eq_prod eps hq n s hD).1]

private theorem stage_prod_aux (eps : PlaceSign) (q N m : ℕ) (α : Fin m → ℂˣ) (s : ℂ)
    (hD : ∀ k ∈ Finset.range m,
      1 - quadSign eps ^ (k + 1) * (q : ℂ) ^ (-(2 * s + ((k + 1 : ℕ) : ℂ))) ≠ 0) :
    (∏ i : Fin m, doublingStageFactor eps q N (α i) i.val s) =
      (∏ i : Fin m, singleEulerRecip eps q N (α i) s)⁻¹ / gkFiltrationWeight eps q m s := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero, gkFiltrationWeight_zero, inv_one, div_one]
  | succ m ih =>
    have hDm : ∀ k ∈ Finset.range m,
        1 - quadSign eps ^ (k + 1) * (q : ℂ) ^ (-(2 * s + ((k + 1 : ℕ) : ℂ))) ≠ 0 := by
      intro k hk
      apply hD k
      rw [Finset.mem_range] at hk ⊢
      omega
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hcast :
        (∏ i : Fin m, doublingStageFactor eps q N (α (Fin.castSucc i)) (Fin.castSucc i).val s) =
          (∏ i : Fin m, doublingStageFactor eps q N (α (Fin.castSucc i)) i.val s) :=
      Finset.prod_congr rfl (fun i _ ↦ by rw [Fin.val_castSucc])
    rw [hcast, ih (fun i ↦ α (Fin.castSucc i)) hDm]
    unfold doublingStageFactor
    rw [Fin.val_last, mul_inv]
    have hCm : gkFiltrationWeight eps q m s ≠ 0 := gkFiltrationWeight_ne_zero eps q m s hDm
    calc
      ((∏ i : Fin m, singleEulerRecip eps q N (α (Fin.castSucc i)) s)⁻¹ /
          gkFiltrationWeight eps q m s) *
          ((singleEulerRecip eps q N (α (Fin.last m)) s)⁻¹ *
            (gkFiltrationWeight eps q m s / gkFiltrationWeight eps q (m + 1) s))
          = ((∏ i : Fin m, singleEulerRecip eps q N (α (Fin.castSucc i)) s)⁻¹ *
              (singleEulerRecip eps q N (α (Fin.last m)) s)⁻¹) *
              (gkFiltrationWeight eps q m s * (gkFiltrationWeight eps q m s)⁻¹) *
              (gkFiltrationWeight eps q (m + 1) s)⁻¹ := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
      _ = ((∏ i : Fin m, singleEulerRecip eps q N (α (Fin.castSucc i)) s)⁻¹ *
            (singleEulerRecip eps q N (α (Fin.last m)) s)⁻¹) /
            gkFiltrationWeight eps q (m + 1) s := by
          rw [mul_inv_cancel₀ hCm, div_eq_mul_inv]
          ring

/-- **General Rank-`n` Gindikin–Karpelevich / Li–Harris–Kudla–Sweet Telescoping Formula**:
when every normalizing denominator `1 - ε^{k+1} q^{-(2s + k + 1)}` (`k < n`) is nonzero, the
`n`-stage parabolic doubling product telescopes to `doublingZeta eps q n α s`. -/
theorem doublingStageProd_eq_ratio (eps : PlaceSign) (q n : ℕ) (α : Fin n → ℂˣ) (s : ℂ)
    (hD : ∀ k ∈ Finset.range n,
      1 - quadSign eps ^ (k + 1) * (q : ℂ) ^ (-(2 * s + ((k + 1 : ℕ) : ℂ))) ≠ 0) :
    doublingStageProd eps q n α s = doublingZeta eps q n α s :=
  stage_prod_aux eps q n n α s hD

/-- Consistency of `doublingZeta` at `n = 2` inert (`![α, α⁻¹]`) with the Cartan–Macdonald
infinite `HasSum` on `U(1, 1)(F_v)`. -/
theorem doublingZeta_inert_two_eq_tsum {q : ℕ} (hq : 2 ≤ q) (α : ℂˣ) (s : ℂ)
    (h1 : ‖(α : ℂ) * (q : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (h2 : ‖((α⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (hL1 : 1 + (q : ℂ) ^ (-(2 * s + 1)) ≠ 0)
    (hL2 : 1 - (q : ℂ) ^ (-(2 * s + 2)) ≠ 0) :
    HasSum
      (fun k : ℕ ↦ inertRankTwoVol q k * inertRankTwoMatrixCoeff q α k *
        ((q : ℂ)⁻¹ * (q : ℂ) ^ (-(2 * s + 1))) ^ k)
      (doublingZeta PlaceSign.inert q 2 ![α, α⁻¹] s) := by
  have heq : doublingZeta PlaceSign.inert q 2 ![α, α⁻¹] s =
      baseChangeEulerFactor PlaceSign.inert q 2 ![α, α⁻¹] s /
        (heckeTateFactor PlaceSign.inert q 1 (2 * s + 1) *
          heckeTateFactor PlaceSign.inert q 2 (2 * s + 2)) := by
    unfold doublingZeta gkFiltrationWeight
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num
  rw [heq]
  exact inertRankTwo_cartan_eq_euler_ratio hq α s h1 h2 hL1 hL2

/-- Weyl-group permutation invariance under any `σ : Equiv.Perm (Fin n)`. -/
theorem doublingZeta_perm (eps : PlaceSign) (q n : ℕ)
    (α : Fin n → ℂˣ) (σ : Equiv.Perm (Fin n)) (s : ℂ) :
    baseChangeRecip eps q n (α ∘ σ) s = baseChangeRecip eps q n α s ∧
      doublingZeta eps q n (α ∘ σ) s = doublingZeta eps q n α s := by
  have hrec : baseChangeRecip eps q n (α ∘ σ) s = baseChangeRecip eps q n α s :=
    Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)
  refine ⟨hrec, ?_⟩
  unfold doublingZeta baseChangeEulerFactor
  rw [hrec]

/-- Split Weyl inversion invariance: `α_i ↦ α_i⁻¹` leaves `doublingZeta PlaceSign.split`
unconditionally invariant. -/
theorem doublingZeta_split_inv (q n : ℕ) (α : Fin n → ℂˣ) (s : ℂ) :
    baseChangeRecip PlaceSign.split q n (fun i ↦ (α i)⁻¹) s =
        baseChangeRecip PlaceSign.split q n α s ∧
      doublingZeta PlaceSign.split q n (fun i ↦ (α i)⁻¹) s =
        doublingZeta PlaceSign.split q n α s := by
  have hrec : baseChangeRecip PlaceSign.split q n (fun i ↦ (α i)⁻¹) s =
      baseChangeRecip PlaceSign.split q n α s := by
    unfold baseChangeRecip singleEulerRecip
    exact Finset.prod_congr rfl (fun _ _ ↦ by rw [inv_inv, mul_comm])
  refine ⟨hrec, ?_⟩
  unfold doublingZeta baseChangeEulerFactor
  rw [hrec]

/-- Inert Weyl inversion invariance for conjugate self-dual Satake tuples
(`∀ i, α_i⁻¹ = α_{σ i}`). -/
theorem doublingZeta_inert_inv_selfDual (q n : ℕ) (α : Fin n → ℂˣ)
    (σ : Equiv.Perm (Fin n)) (hdual : ∀ i : Fin n, (α i)⁻¹ = α (σ i)) (s : ℂ) :
    doublingZeta PlaceSign.inert q n (fun i ↦ (α i)⁻¹) s =
      doublingZeta PlaceSign.inert q n α s := by
  rw [show (fun i : Fin n ↦ (α i)⁻¹) = α ∘ σ from funext hdual]
  exact (doublingZeta_perm PlaceSign.inert q n α σ s).2

/-- Unified trivial-representation Satake tuple `α_k = q_E^{(n - 1 - 2k)/2} ∈ ℂˣ` (`0 ≤ k < n`)
for `U_n(F_v)` at any unramified split or inert place with `2 ≤ q`. -/
noncomputable def trivRepSatake (eps : PlaceSign) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (i : Fin n) : ℂˣ :=
  Units.mk0 ((residueCard eps q : ℂ) ^ (((n : ℂ) - 1 - 2 * (i.val : ℂ)) / 2))
    (by
      rw [Complex.cpow_def_of_ne_zero (two_le_residueCard eps hq).2]
      exact Complex.exp_ne_zero _)

/-- Conjugate self-duality of `trivRepSatake` under order reversal `Fin.rev`. -/
theorem trivRepSatake_inv_eq_rev (eps : PlaceSign) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (i : Fin n) :
    (trivRepSatake eps hq n i)⁻¹ = trivRepSatake eps hq n (Fin.rev i) := by
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  unfold trivRepSatake
  simp only [Units.val_mk0, Fin.val_rev]
  have hi_le : i.val + 1 ≤ n := i.isLt
  have hcast : ((n - (i.val + 1) : ℕ) : ℂ) = (n : ℂ) - ((i.val : ℂ) + 1) := by
    rw [Nat.cast_sub hi_le, Nat.cast_add, Nat.cast_one]
  rw [hcast, ← Complex.cpow_neg]
  congr 1
  ring

/-- In rank `n = 2` inert (`q_E = q²`), `trivRepSatake` specializes to `(q, q⁻¹)` and
`doublingZeta` reduces to `(1 + q^{-(2s + 1)}) / (1 - q^{-2s})`. -/
theorem doublingZeta_inert_trivRep_two {q : ℕ} (hq : 2 ≤ q) (s : ℂ)
    (hden0 : 1 - (q : ℂ) ^ (-2 * s) ≠ 0)
    (hL1 : 1 + (q : ℂ) ^ (-(2 * s + 1)) ≠ 0)
    (hL2 : 1 - (q : ℂ) ^ (-(2 * s + 2)) ≠ 0) :
    (trivRepSatake PlaceSign.inert hq 2 0 : ℂ) = (q : ℂ) ∧
      (trivRepSatake PlaceSign.inert hq 2 1 : ℂ) = (q : ℂ)⁻¹ ∧
      doublingZeta PlaceSign.inert q 2 (trivRepSatake PlaceSign.inert hq 2) s =
        (1 + (q : ℂ) ^ (-(2 * s + 1))) / (1 - (q : ℂ) ^ (-2 * s)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 0 ≤ q)
  have hsq : ((residueCard PlaceSign.inert q : ℂ)) = ((q : ℝ) : ℂ) * ((q : ℝ) : ℂ) := by
    rw [residueCard_inert]
    push_cast
    ring
  have hc0 : (trivRepSatake PlaceSign.inert hq 2 0 : ℂ) = (q : ℂ) := by
    unfold trivRepSatake
    simp only [Units.val_mk0, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
    rw [show (((2 : ℕ) : ℂ) - 1) / 2 = (1 / 2 : ℂ) by norm_num, hsq,
      Complex.mul_cpow_ofReal_nonneg hq_nn hq_nn,
      ← Complex.cpow_add _ _ (by exact_mod_cast hq0),
      show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by ring, Complex.cpow_one]
    simp
  have hc1 : (trivRepSatake PlaceSign.inert hq 2 1 : ℂ) = (q : ℂ)⁻¹ := by
    rw [show (1 : Fin 2) = Fin.rev (0 : Fin 2) by decide, ← trivRepSatake_inv_eq_rev,
      Units.val_inv_eq_inv_val, hc0]
  refine ⟨hc0, hc1, ?_⟩
  unfold doublingZeta baseChangeEulerFactor baseChangeRecip gkFiltrationWeight heckeTateFactor
  rw [Fin.prod_univ_two, singleEulerRecip_inert, singleEulerRecip_inert, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hc0, hc1, quadSign_inert]
  set X : ℂ := (q : ℂ) ^ (-(2 * s + 1))
  have hden1 : 1 - (-1 : ℂ) ^ (0 + 1) * (q : ℂ) ^ (-(2 * s + ((0 + 1 : ℕ) : ℂ))) = 1 + X := by
    push_cast
    ring
  have hden2 : 1 - (-1 : ℂ) ^ (1 + 1) * (q : ℂ) ^ (-(2 * s + ((1 + 1 : ℕ) : ℂ))) =
      1 - (q : ℂ) ^ (-(2 * s + 2)) := by
    push_cast
    ring
  have hqX : (q : ℂ)⁻¹ * X = (q : ℂ) ^ (-(2 * s + 2)) := by
    rw [show -(2 * s + 2) = -(1 : ℂ) + -(2 * s + 1) by ring,
      Complex.cpow_add _ _ hq0, Complex.cpow_neg, Complex.cpow_one]
  rw [hden1, hden2, show 1 - (-1 : ℂ) ^ 2 * (q : ℂ) * X = 1 - (q : ℂ) * X by ring,
    show 1 - (-1 : ℂ) ^ 2 * (q : ℂ)⁻¹ * X = 1 - (q : ℂ)⁻¹ * X by ring]
  have hrewrite :
      ((1 - (q : ℂ) * X) * (1 - (q : ℂ)⁻¹ * X))⁻¹ /
        ((1 + X)⁻¹ * (1 - (q : ℂ) ^ (-(2 * s + 2)))⁻¹) =
      ((1 + X) * (1 - (q : ℂ)⁻¹ * X)) / ((1 - (q : ℂ) * X) * (1 - (q : ℂ)⁻¹ * X)) := by
    rw [hqX, eq_comm, eq_div_iff (mul_ne_zero (inv_ne_zero hL1) (inv_ne_zero hL2)), div_eq_mul_inv]
    calc
      (1 + X) * (1 - (q : ℂ) ^ (-(2 * s + 2))) *
          ((1 - (q : ℂ) * X) * (1 - (q : ℂ) ^ (-(2 * s + 2))))⁻¹ *
          ((1 + X)⁻¹ * (1 - (q : ℂ) ^ (-(2 * s + 2)))⁻¹)
          = ((1 + X) * (1 + X)⁻¹) *
              ((1 - (q : ℂ) ^ (-(2 * s + 2))) * (1 - (q : ℂ) ^ (-(2 * s + 2)))⁻¹) *
              ((1 - (q : ℂ) * X) * (1 - (q : ℂ) ^ (-(2 * s + 2))))⁻¹ := by ring
      _ = ((1 - (q : ℂ) * X) * (1 - (q : ℂ) ^ (-(2 * s + 2))))⁻¹ := by
            rw [mul_inv_cancel₀ hL1, mul_inv_cancel₀ hL2]
            ring
  rw [hrewrite]
  exact (inertRankTwo_trivRep_euler_eq hq s hden0 hL2).1

private theorem norm_cpow_lt_one_of_re_neg {q : ℕ} (hq : 2 ≤ q) {z : ℂ} (hz : z.re < 0) :
    ‖(q : ℂ) ^ z‖ < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
  exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 hz

/-- Tempered Ramanujan half-plane nonvanishing and telescoping law: for `2 ≤ q`, `0 < s.re`,
and any tempered Satake tuple (`∀ i, ‖(α i : ℂ)‖ = 1`), both `baseChangeRecip` and
`normalizingPoly(q^{-2s})` are nonzero, `doublingZeta` is nonzero, and `doublingStageProd`
equals `doublingZeta` unconditionally. -/
theorem doublingZeta_tempered_ne_zero {q : ℕ} (hq : 2 ≤ q) (eps : PlaceSign) (n : ℕ)
    (α : Fin n → ℂˣ) (hα : ∀ i : Fin n, ‖(α i : ℂ)‖ = 1) {s : ℂ} (hs : 0 < s.re) :
    baseChangeRecip eps q n α s ≠ 0 ∧
      (normalizingPoly eps q n).eval ((q : ℂ) ^ (-2 * s)) ≠ 0 ∧
      doublingZeta eps q n α s ≠ 0 ∧
      doublingStageProd eps q n α s = doublingZeta eps q n α s := by
  have hD_each : ∀ k ∈ Finset.range n,
      1 - quadSign eps ^ (k + 1) * (q : ℂ) ^ (-(2 * s + ((k + 1 : ℕ) : ℂ))) ≠ 0 := by
    intro k _
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, norm_quadSign_pow, one_mul]
    apply norm_cpow_lt_one_of_re_neg hq
    have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [show (-(2 * s + ((k + 1 : ℕ) : ℂ))).re = -(2 * s.re + ((k + 1 : ℕ) : ℝ)) by simp]
    linarith
  have hD : (normalizingPoly eps q n).eval ((q : ℂ) ^ (-2 * s)) ≠ 0 := by
    rw [normalizingPoly_eval_cpow eps hq n s, Finset.prod_ne_zero_iff]
    exact hD_each
  have hBC : baseChangeRecip eps q n α s ≠ 0 := by
    unfold baseChangeRecip
    rw [Finset.prod_ne_zero_iff]
    intro i _
    cases eps with
    | split =>
      unfold singleEulerRecip
      have ht : ‖(q : ℂ) ^ (-(s + 1 / 2))‖ < 1 := by
        apply norm_cpow_lt_one_of_re_neg hq
        rw [show (-(s + 1 / 2)).re = -(s.re + 1 / 2) by simp]
        linarith
      refine mul_ne_zero (one_sub_ne_zero_of_norm_lt_one ?_) (one_sub_ne_zero_of_norm_lt_one ?_)
      · rwa [norm_mul, hα i, one_mul]
      · rwa [norm_mul, Units.val_inv_eq_inv_val, norm_inv, hα i, inv_one, one_mul]
    | inert =>
      unfold singleEulerRecip kudlaSplitVal
      apply one_sub_ne_zero_of_norm_lt_one
      rw [norm_mul, norm_mul, norm_quadSign_pow, hα i, one_mul, one_mul]
      apply norm_cpow_lt_one_of_re_neg hq
      rw [show (-(2 * s + 1)).re = -(2 * s.re + 1) by simp]
      linarith
  have hgk : gkFiltrationWeight eps q n s ≠ 0 := gkFiltrationWeight_ne_zero eps q n s hD_each
  exact ⟨hBC, hD, div_ne_zero (inv_ne_zero hBC) hgk, doublingStageProd_eq_ratio eps q n α s hD_each⟩

/-! ### 5. Hecke Eigenvalue Convolution Action on `K_v`-Spherical Vectors -/

/-- Normalized `K_v`-spherical matrix coefficient `c_{v_0}(g) = φ(π(g) v_0)`. -/
def sphericalMatrixCoeff {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : G → (V →ₗ[ℂ] V)) (φ : V →ₗ[ℂ] ℂ) (v₀ : V) (g : G) : ℂ :=
  φ (π g v₀)

/-- Finite-support Hecke / Siegel convolution operator `∑_{g ∈ S} Φ(g) π(g) : V →ₗ[ℂ] V`. -/
def heckeConvOp {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset G) (Φ : G → ℂ) (π : G → (V →ₗ[ℂ] V)) : V →ₗ[ℂ] V :=
  ∑ g ∈ S, Φ g • π g

/-- Scalar Hecke eigenvalue `∑_{g ∈ S} Φ(g) c_{v_0}(g)` paired against `sphericalMatrixCoeff`. -/
def heckeEigenScalar {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset G) (Φ : G → ℂ) (π : G → (V →ₗ[ℂ] V)) (φ : V →ₗ[ℂ] ℂ) (v₀ : V) : ℂ :=
  ∑ g ∈ S, Φ g * sphericalMatrixCoeff π φ v₀ g

/-- A rank-one `K_v`-projection `P(v) = φ(v) • v_0` normalized by `φ(v_0) = 1` satisfies
`P * P = P` and `P v_0 = v_0`. -/
theorem rankOneProj_idem_and_fix {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) (v₀ : V)
    (hP : ∀ v : V, P v = φ v • v₀) (hφ : φ v₀ = 1) :
    P * P = P ∧ P v₀ = v₀ := by
  have hfix : P v₀ = v₀ := by rw [hP v₀, hφ, one_smul]
  refine ⟨?_, hfix⟩
  ext v
  change P (P v) = P v
  rw [hP v, map_smul, hfix]

/-- **Rallis's Spherical Convolution Reduction**: projecting `(∑_{g ∈ S} Φ(g) π(g)) v_0` onto
`V_π^{K_v} = ℂ v_0` via `P(v) = φ(v) • v_0` acts by `∑_{g ∈ S} Φ(g) c_{v_0}(g)`. -/
theorem proj_heckeConvOp_eq_smul {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset G) (Φ : G → ℂ) (π : G → (V →ₗ[ℂ] V))
    (P : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) (v₀ : V) (hP : ∀ v : V, P v = φ v • v₀) :
    P (heckeConvOp S Φ π v₀) = heckeEigenScalar S Φ π φ v₀ • v₀ := by
  rw [hP]
  congr 1
  unfold heckeConvOp heckeEigenScalar sphericalMatrixCoeff
  rw [LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by rw [LinearMap.smul_apply, map_smul, smul_eq_mul])

/-- When `heckeConvOp S Φ π` commutes with `P` and `P v_0 = v_0`, `heckeConvOp S Φ π v_0`
equals `(∑_{g ∈ S} Φ(g) c_{v_0}(g)) • v_0` directly. -/
theorem heckeConvOp_spherical_eq_smul {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset G) (Φ : G → ℂ) (π : G → (V →ₗ[ℂ] V))
    (P : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) (v₀ : V)
    (hP : ∀ v : V, P v = φ v • v₀) (hfix : P v₀ = v₀)
    (hcomm : P ∘ₗ heckeConvOp S Φ π = heckeConvOp S Φ π ∘ₗ P) :
    heckeConvOp S Φ π v₀ = heckeEigenScalar S Φ π φ v₀ • v₀ := by
  have hinvar : P (heckeConvOp S Φ π v₀) = heckeConvOp S Φ π v₀ := by
    simpa [LinearMap.comp_apply, hfix] using LinearMap.congr_fun hcomm v₀
  rw [← hinvar, proj_heckeConvOp_eq_smul S Φ π P φ v₀ hP]

/-- Multiplicativity of spherical Hecke eigenvalues under composition on `v_0`. -/
theorem heckeConvOp_comp_spherical {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (S₁ S₂ : Finset G) (Φ₁ Φ₂ : G → ℂ) (π : G → (V →ₗ[ℂ] V))
    (P : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) (v₀ : V)
    (hP : ∀ v : V, P v = φ v • v₀) (hfix : P v₀ = v₀)
    (hc₁ : P ∘ₗ heckeConvOp S₁ Φ₁ π = heckeConvOp S₁ Φ₁ π ∘ₗ P)
    (hc₂ : P ∘ₗ heckeConvOp S₂ Φ₂ π = heckeConvOp S₂ Φ₂ π ∘ₗ P) :
    (heckeConvOp S₁ Φ₁ π * heckeConvOp S₂ Φ₂ π) v₀ =
      (heckeEigenScalar S₁ Φ₁ π φ v₀ * heckeEigenScalar S₂ Φ₂ π φ v₀) • v₀ := by
  change heckeConvOp S₁ Φ₁ π (heckeConvOp S₂ Φ₂ π v₀) =
    (heckeEigenScalar S₁ Φ₁ π φ v₀ * heckeEigenScalar S₂ Φ₂ π φ v₀) • v₀
  rw [heckeConvOp_spherical_eq_smul S₂ Φ₂ π P φ v₀ hP hfix hc₂, map_smul,
    heckeConvOp_spherical_eq_smul S₁ Φ₁ π P φ v₀ hP hfix hc₁, smul_smul, mul_comm]

/-- Non-identity rank-one `2 × 2` complex matrix projecting `Fin 2 → ℂ` onto `ℂ ![1, 0]`. -/
def firstCoordProjMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Concrete `2 × 2` upper-triangular operator family `k ↦ [[a_k, b_k], [0, d_k]]` on
`Fin 2 → ℂ`. -/
noncomputable def upperTriOp (a b d : ℕ → ℂ) (k : ℕ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  Matrix.toLin' (Matrix.of ![![a k, b k], ![0, d k]])

/-- Concrete `2 × 2` matrix realization of Rallis's spherical convolution reduction on
`Fin 2 → ℂ`: `firstCoordProjMat` annihilates `![0, 1]` while projecting
`heckeConvOp S Φ (upperTriOp a b d) ![1, 0]` to `(∑_{k ∈ S} Φ_k a_k) • ![1, 0]`. -/
theorem upperTriOp_spherical_reduction (S : Finset ℕ) (Φ a b d : ℕ → ℂ) :
    Matrix.toLin' firstCoordProjMat ![0, 1] = 0 ∧
      sphericalMatrixCoeff (upperTriOp a b d) (LinearMap.proj 0) ![1, 0] 0 = a 0 ∧
      heckeEigenScalar S Φ (upperTriOp a b d) (LinearMap.proj 0) ![1, 0] =
        ∑ k ∈ S, Φ k * a k ∧
      Matrix.toLin' firstCoordProjMat (heckeConvOp S Φ (upperTriOp a b d) ![1, 0]) =
        (∑ k ∈ S, Φ k * a k) • (![1, 0] : Fin 2 → ℂ) := by
  have hproj_zero : Matrix.toLin' firstCoordProjMat ![0, 1] = 0 := by
    ext i
    fin_cases i
    · simp [firstCoordProjMat, Matrix.toLin'_apply]
    · simp [firstCoordProjMat, Matrix.toLin'_apply]
  have hP_rank1 : ∀ v : Fin 2 → ℂ,
      Matrix.toLin' firstCoordProjMat v = (LinearMap.proj (R := ℂ) 0 v) • ![1, 0] := by
    intro v
    ext i
    fin_cases i
    · simp [firstCoordProjMat, Matrix.toLin'_apply]
      rfl
    · simp [firstCoordProjMat, Matrix.toLin'_apply]
  have hcoeff : ∀ k : ℕ,
      sphericalMatrixCoeff (upperTriOp a b d) (LinearMap.proj 0) ![1, 0] k = a k := by
    intro k
    unfold sphericalMatrixCoeff upperTriOp
    simp [Matrix.toLin'_apply]
  have heigen : heckeEigenScalar S Φ (upperTriOp a b d) (LinearMap.proj 0) ![1, 0] =
      ∑ k ∈ S, Φ k * a k := Finset.sum_congr rfl (fun k _ ↦ by rw [hcoeff k])
  refine ⟨hproj_zero, hcoeff 0, heigen, ?_⟩
  rw [proj_heckeConvOp_eq_smul S Φ (upperTriOp a b d)
    (Matrix.toLin' firstCoordProjMat) (LinearMap.proj 0) ![1, 0] hP_rank1, heigen]

/-! ### 6. Closed Ground Evaluations (`q = 3, 5`, Ranks `n = 1, 2, 3`) and Sharpness Obstructions -/

/-- The unit imaginary Satake parameter `i ∈ ℂˣ` (`‖i‖ = 1`, `i⁻¹ = -i`). -/
noncomputable def imagUnit : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

/-- Explicit complex value, inverse, and unit norm of `imagUnit`. -/
theorem imagUnit_props :
    (imagUnit : ℂ) = Complex.I ∧
      ((imagUnit⁻¹ : ℂˣ) : ℂ) = -Complex.I ∧ ‖(imagUnit : ℂ)‖ = 1 := by
  have hval : (imagUnit : ℂ) = Complex.I := rfl
  have hinv : ((imagUnit⁻¹ : ℂˣ) : ℂ) = -Complex.I := by
    rw [Units.val_inv_eq_inv_val, hval, Complex.inv_I]
  exact ⟨hval, hinv, by rw [hval, Complex.norm_I]⟩

private theorem cpow_neg_nat_eq {q m : ℕ} :
    (q : ℂ) ^ (-((m : ℕ) : ℂ)) = ((q : ℂ) ^ m)⁻¹ := by
  rw [Complex.cpow_neg, Complex.cpow_natCast]

private theorem split_half_sq {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℂ) ^ (-((1 : ℂ) + 1 / 2))) ^ 2 = ((q : ℂ) ^ 3)⁻¹ := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sq, ← Complex.cpow_add _ _ hq0,
    show -((1 : ℂ) + 1 / 2) + -((1 : ℂ) + 1 / 2) = -((3 : ℕ) : ℂ) by norm_num, cpow_neg_nat_eq]

private theorem split_recip_imag {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    singleEulerRecip PlaceSign.split q n imagUnit 1 = 1 + ((q : ℂ) ^ 3)⁻¹ := by
  unfold singleEulerRecip
  rw [imagUnit_props.1, imagUnit_props.2.1]
  set t : ℂ := (q : ℂ) ^ (-((1 : ℂ) + 1 / 2))
  rw [show (1 - Complex.I * t) * (1 - (-Complex.I) * t) = 1 - Complex.I ^ 2 * t ^ 2 by ring,
    Complex.I_sq, split_half_sq hq]
  ring

private theorem split_recip_pm_one {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    singleEulerRecip PlaceSign.split q n 1 1 * singleEulerRecip PlaceSign.split q n (-1) 1 =
      (1 - ((q : ℂ) ^ 3)⁻¹) ^ 2 := by
  unfold singleEulerRecip
  have hm1 : (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) = -1 := by norm_num
  simp only [Units.val_one, inv_one, Units.val_neg, hm1]
  set t : ℂ := (q : ℂ) ^ (-((1 : ℂ) + 1 / 2))
  rw [show ((1 - 1 * t) * (1 - 1 * t)) * ((1 - -1 * t) * (1 - -1 * t)) = (1 - t ^ 2) ^ 2 by ring,
    split_half_sq hq]

private theorem inert_recip_at_one (q n : ℕ) (α : ℂˣ) :
    singleEulerRecip PlaceSign.inert q n α 1 =
      1 - (-1 : ℂ) ^ n * (α : ℂ) * ((q : ℂ) ^ 3)⁻¹ := by
  rw [singleEulerRecip_inert, show -(2 * (1 : ℂ) + 1) = -((3 : ℕ) : ℂ) by norm_num, cpow_neg_nat_eq]

private theorem inert_triple_imag_one (q : ℕ) :
    baseChangeRecip PlaceSign.inert q 3 ![imagUnit, 1, imagUnit⁻¹] 1 =
      (1 + ((q : ℂ) ^ 3)⁻¹) * (1 + (((q : ℂ) ^ 3)⁻¹) ^ 2) := by
  unfold baseChangeRecip
  rw [Fin.prod_univ_three, Matrix.cons_val_zero,
    show (![imagUnit, 1, imagUnit⁻¹] : Fin 3 → ℂˣ) 1 = 1 from rfl,
    show (![imagUnit, 1, imagUnit⁻¹] : Fin 3 → ℂˣ) 2 = imagUnit⁻¹ from rfl,
    inert_recip_at_one, inert_recip_at_one, inert_recip_at_one,
    imagUnit_props.1, imagUnit_props.2.1, Units.val_one]
  rw [show (1 - (-1 : ℂ) ^ 3 * Complex.I * ((q : ℂ) ^ 3)⁻¹) *
      (1 - (-1 : ℂ) ^ 3 * 1 * ((q : ℂ) ^ 3)⁻¹) *
      (1 - (-1 : ℂ) ^ 3 * (-Complex.I) * ((q : ℂ) ^ 3)⁻¹) =
      (1 + ((q : ℂ) ^ 3)⁻¹) * (1 - Complex.I ^ 2 * (((q : ℂ) ^ 3)⁻¹) ^ 2) by ring, Complex.I_sq]
  ring

private theorem gk_eval_at_one (eps : PlaceSign) (q m : ℕ) :
    gkFiltrationWeight eps q m 1 =
      ∏ k ∈ Finset.range m, (1 - quadSign eps ^ (k + 1) * ((q : ℂ) ^ (k + 3))⁻¹)⁻¹ := by
  unfold gkFiltrationWeight heckeTateFactor
  refine Finset.prod_congr rfl (fun k _ ↦ ?_)
  have hexp : -(2 * (1 : ℂ) + ((k + 1 : ℕ) : ℂ)) = -(((k + 3 : ℕ) : ℂ)) := by
    push_cast
    ring
  rw [hexp, cpow_neg_nat_eq]

/-- Closed rational ground evaluations of `doublingZeta` in the **split** case at `q = 3`,
`s = 1` across ranks `n = 1, 2, 3`. -/
theorem ground_eval_split_three :
    doublingZeta PlaceSign.split 3 1 (fun _ ↦ imagUnit) 1 = 13 / 14 ∧
      doublingZeta PlaceSign.split 3 2 ![1, -1] 1 = 40 / 39 ∧
      doublingZeta PlaceSign.split 3 2 ![imagUnit, imagUnit⁻¹] 1 = 130 / 147 ∧
      doublingZeta PlaceSign.split 3 3 ![1, -1, imagUnit] 1 = 2420 / 2457 := by
  have hq : 2 ≤ 3 := by omega
  have himagInv : singleEulerRecip PlaceSign.split 3 2 imagUnit⁻¹ 1 = 1 + ((3 : ℂ) ^ 3)⁻¹ := by
    have hsym := (doublingZeta_split_inv 3 1 (fun _ ↦ imagUnit) 1).1
    unfold baseChangeRecip at hsym
    rw [Fintype.prod_unique, Fintype.prod_unique] at hsym
    unfold singleEulerRecip at hsym ⊢
    simpa using hsym.trans (split_recip_imag hq 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fintype.prod_unique, split_recip_imag hq 1, gk_eval_at_one,
      Finset.prod_range_succ, Finset.prod_range_zero, quadSign_split]
    norm_num
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      split_recip_pm_one hq 2, gk_eval_at_one, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, quadSign_split]
    norm_num
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      split_recip_imag hq 2, himagInv, gk_eval_at_one, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, quadSign_split]
    norm_num
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      show (![1, -1, imagUnit] : Fin 3 → ℂˣ) 2 = imagUnit from rfl,
      split_recip_pm_one hq 3, split_recip_imag hq 3, gk_eval_at_one,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, quadSign_split]
    norm_num

/-- Closed rational and Gaussian-rational ground evaluations of `doublingZeta` in the
**inert** case at `q = 3`, `s = 1` across ranks `n = 1, 2, 3`. -/
theorem ground_eval_inert_three :
    doublingZeta PlaceSign.inert 3 1 (fun _ ↦ 1) 1 = 1 ∧
      doublingZeta PlaceSign.inert 3 1 (fun _ ↦ imagUnit) 1 =
        (378 - 14 * Complex.I) / 365 ∧
      doublingZeta PlaceSign.inert 3 2 ![imagUnit, imagUnit⁻¹] 1 = 224 / 219 ∧
      doublingZeta PlaceSign.inert 3 3 ![imagUnit, 1, imagUnit⁻¹] 1 = 1952 / 1971 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fintype.prod_unique, inert_recip_at_one, Units.val_one, gk_eval_at_one,
      Finset.prod_range_succ, Finset.prod_range_zero, quadSign_inert]
    norm_num
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fintype.prod_unique, inert_recip_at_one, imagUnit_props.1, gk_eval_at_one,
      Finset.prod_range_succ, Finset.prod_range_zero, quadSign_inert]
    have h27i : (27 : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have him := congr_arg Complex.im h
      norm_num at him
    have hnum : 1 - (-1 : ℂ) ^ 1 * Complex.I * (((3 : ℕ) : ℂ) ^ 3)⁻¹ = (27 + Complex.I) / 27 := by
      push_cast
      ring
    have hden : (1 : ℂ) * (1 - (-1 : ℂ) ^ (0 + 1) * (((3 : ℕ) : ℂ) ^ (0 + 3))⁻¹)⁻¹ = 27 / 28 := by
      norm_num
    rw [hnum, hden, inv_div, show ((27 : ℂ) / (27 + Complex.I)) / (27 / 28) =
        28 / (27 + Complex.I) by field_simp [h27i], div_eq_div_iff h27i (by norm_num),
      show (378 - 14 * Complex.I) * (27 + Complex.I) = 10206 - 14 * Complex.I ^ 2 by ring,
      Complex.I_sq]
    norm_num
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      inert_recip_at_one, inert_recip_at_one, imagUnit_props.1, imagUnit_props.2.1,
      gk_eval_at_one, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero,
      quadSign_inert]
    push_cast
    rw [show (1 - (-1 : ℂ) ^ 2 * Complex.I * ((3 : ℂ) ^ 3)⁻¹) *
        (1 - (-1 : ℂ) ^ 2 * (-Complex.I) * ((3 : ℂ) ^ 3)⁻¹) =
        1 - Complex.I ^ 2 * (((3 : ℂ) ^ 3)⁻¹) ^ 2 by ring, Complex.I_sq]
    norm_num
  · unfold doublingZeta baseChangeEulerFactor
    rw [inert_triple_imag_one, gk_eval_at_one, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, quadSign_inert]
    norm_num

/-- Closed rational ground evaluations of `doublingZeta` at `q = 5`, `s = 1` across ranks
`n = 1, 2, 3` in both the split and unramified inert cases. -/
theorem ground_eval_five :
    doublingZeta PlaceSign.split 5 1 (fun _ ↦ imagUnit) 1 = 62 / 63 ∧
      doublingZeta PlaceSign.split 5 2 ![1, -1] 1 = 156 / 155 ∧
      doublingZeta PlaceSign.inert 5 2 ![1, 1] 1 = 4914 / 4805 ∧
      doublingZeta PlaceSign.inert 5 3 ![imagUnit, 1, imagUnit⁻¹] 1 = 75024 / 75125 := by
  have hq : 2 ≤ 5 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fintype.prod_unique, split_recip_imag hq 1, gk_eval_at_one,
      Finset.prod_range_succ, Finset.prod_range_zero, quadSign_split]
    norm_num
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      split_recip_pm_one hq 2, gk_eval_at_one, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, quadSign_split]
    norm_num
  · unfold doublingZeta baseChangeEulerFactor baseChangeRecip
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      inert_recip_at_one, Units.val_one, gk_eval_at_one,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, quadSign_inert]
    norm_num
  · unfold doublingZeta baseChangeEulerFactor
    rw [inert_triple_imag_one, gk_eval_at_one, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, quadSign_inert]
    norm_num

/-- **Sharpness Obstruction 1 (Necessity of Kudla's Splitting Character in Rank `1` Inert)**:
replacing `χ_v(ϖ_v) = (-1)^1 = -1` by `+1` at `q = 3, s = 1` shifts the Euler ratio to
`14 / 13 ≠ 1 = inertRankOneZeta`. -/
theorem inert_rankOne_unsplit_ne_zeta :
    (1 - (1 : ℂ) * ((3 : ℕ) : ℂ) ^ (-(2 * (1 : ℂ) + 1)))⁻¹ /
        heckeTateFactor PlaceSign.inert 3 1 (2 * (1 : ℂ) + 1) = 14 / 13 ∧
      ((14 / 13 : ℂ) ≠ inertRankOneZeta) := by
  unfold heckeTateFactor inertRankOneZeta
  rw [quadSign_inert, show -(2 * (1 : ℂ) + 1) = -((3 : ℕ) : ℂ) by norm_num, cpow_neg_nat_eq]
  norm_num

/-- **Sharpness Obstruction 2 (Punctured Normalizing-Denominator Boundary at `u = q`)**:
for every `2 ≤ q` and rank `m + 1 ≥ 1`, `normalizingPoly PlaceSign.split q (m + 1)` vanishes at
`u = q` (`s = -1 / 2`), showing the necessity of punctured denominator guards. -/
theorem normalizingPoly_split_eval_self {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (normalizingPoly PlaceSign.split q (m + 1)).eval (q : ℂ) = 0 ∧
      (normalizingPoly PlaceSign.split q (m + 1)).eval ((q : ℂ) ^ (-2 * (-1 / 2 : ℂ))) = 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heval : (normalizingPoly PlaceSign.split q (m + 1)).eval (q : ℂ) = 0 := by
    rw [normalizingPoly_eval]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    rw [quadSign_split, one_pow, one_mul, pow_one, inv_mul_cancel₀ hq0, sub_self]
  refine ⟨heval, ?_⟩
  rw [show -2 * (-1 / 2 : ℂ) = 1 by ring, Complex.cpow_one]
  exact heval

/-- **Sharpness Obstruction 3 (Non-Tempered Pole Obstruction on `Re(s) ≥ 0` and `Re(s) > 0`)**:
on `U(1, 1)(ℚ_3)` (`q = 3`, `n = 2` inert), `α = 3` creates a zero of `baseChangeRecip` at
`s = 0`, while `α = 9` creates a zero at `s = 1 / 2` (`Re(s) = 1/2 > 0`). -/
theorem inert_rankTwo_nontempered_poles :
    let u3 : ℂˣ := Units.mk0 (3 : ℂ) (by norm_num)
    let u9 : ℂˣ := Units.mk0 (9 : ℂ) (by norm_num)
    baseChangeRecip PlaceSign.inert 3 2 ![u3, u3⁻¹] 0 = 0 ∧
      (0 : ℝ) < (1 / 2 : ℂ).re ∧
      baseChangeRecip PlaceSign.inert 3 2 ![u9, u9⁻¹] (1 / 2) = 0 := by
  intro u3 u9
  refine ⟨?_, by norm_num, ?_⟩
  · unfold baseChangeRecip
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, singleEulerRecip_inert,
      show (u3 : ℂ) = 3 from rfl, show -(2 * (0 : ℂ) + 1) = -((1 : ℕ) : ℂ) by norm_num,
      cpow_neg_nat_eq]
    norm_num
  · unfold baseChangeRecip
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, singleEulerRecip_inert,
      show (u9 : ℂ) = 9 from rfl, show -(2 * (1 / 2 : ℂ) + 1) = -((2 : ℕ) : ℂ) by norm_num,
      cpow_neg_nat_eq]
    norm_num

end RepresentationTheory.PadicGroups.HyperspecialDoublingZeta
