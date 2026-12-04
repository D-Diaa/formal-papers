module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import PaperLib.Analysis.Real.GeomSumRoot
public import PaperLib.NumberTheory.Diophantine.KStepFibonacci.Basic
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# $k$-Step Fibonacci Constants, Pisot Numbers, and Dominant-Root Asymptotics

This module develops the real-analytic, Galois-conjugate, and asymptotic theory of the $k$-step
Fibonacci constants `PaperLib.Real.kStepFibConst k = (Real.geomSumRoot k)⁻¹` ($\phi_k \in [1, 2)$)
and the $k$-step Fibonacci sequences `PaperLib.Nat.kStepFib k` ($k \ge 1$).

For $k = 1$, $\phi_1 = 1$ and $F_{1,n} = 1$ for all $n$. For every $k \ge 2$, $\phi_k \in (1, 2)$
is an algebraic integer solving `PaperLib.Polynomial.kStepFibPoly ℤ k`, every complex root
$z \ne \phi_k$ of `PaperLib.Polynomial.kStepFibPoly ℂ k` lies strictly inside the open unit disk
(`‖z‖ < 1`), $\phi_k$ has root multiplicity `1`, $\phi_k$ is a Pisot number
(`PaperLib.Real.isPisot_kStepFibConst k`), `PaperLib.Polynomial.kStepFibPoly ℤ k` is irreducible
over `ℤ` and is a Pisot polynomial (`PaperLib.Polynomial.IsPisotPolynomial`), and
`PaperLib.Real.kStepFibConst k` is the unique simple dominant root of `PaperLib.Nat.kStepFib k`
with strictly positive dominant coefficient `LinearRecurrence.dominantCoeff`, yielding both the
ratio limit `F_{k,n} / φ_k ^ n → dominantCoeff` and the $n$-th root growth rate
`F_{k,n+1} ^ (1 / n) → φ_k` for all $k \ge 1$.

## Main definitions

* `PaperLib.Real.kStepFibConst`: the $k$-step Fibonacci constant
  $\phi_k = (\mathrm{geomSumRoot}\ k)^{-1}$.
* `PaperLib.Polynomial.IsPisotPolynomial`: predicate asserting that an integer polynomial is
  monic, irreducible over `ℤ`, and has a real Pisot root.

## Main results

* `PaperLib.Real.kStepFibConst_pos`, `PaperLib.Real.kStepFibConst_one`,
  `PaperLib.Real.kStepFibConst_two`, `PaperLib.Real.one_le_kStepFibConst`,
  `PaperLib.Real.one_lt_kStepFibConst`, `PaperLib.Real.kStepFibConst_lt_two`,
  `PaperLib.Real.kStepFibConst_mem_Ioo`, `PaperLib.Real.kStepFibConst_pow_eq_sum`,
  `PaperLib.Real.aeval_kStepFibPoly_kStepFibConst`,
  `PaperLib.Real.eval_kStepFibPoly_kStepFibConst`,
  `PaperLib.Real.eval_kStepFibPoly_complex_kStepFibConst`,
  `PaperLib.Real.isIntegral_kStepFibConst`, `PaperLib.Real.kStepFibConst_strictMono`,
  `PaperLib.Real.tendsto_kStepFibConst_atTop`: bounds in $[1, 2)$, polynomial annihilation,
  algebraic integrality, strict monotonicity on `Set.Ici 1`, and limit $\phi_k \to 2$.
* `PaperLib.Polynomial.norm_lt_one_of_isRoot_kStepFibPoly_ne`,
  `PaperLib.Polynomial.rootMultiplicity_kStepFibPoly_kStepFibConst`,
  `PaperLib.Polynomial.isUniqueSimpleDominantRoot_kStepFibPoly`,
  `PaperLib.Polynomial.hasUniqueSimpleDominantRealRoot_kStepFibPoly`: open-unit-disk bound for all
  subdominant complex roots, simplicity of $\phi_k$, and unique simple dominant root properties
  over `ℂ` and `ℚ`.
* `PaperLib.Real.isPisot_kStepFibConst`, `PaperLib.Real.not_isPisot_kStepFibConst_one`: Pisot
  property of `PaperLib.Real.kStepFibConst k` for $k \ge 2$ and sharpness at $k = 1$.
* `PaperLib.Polynomial.isPisotPolynomial_minpoly`, `PaperLib.Polynomial.irreducible_kStepFibPoly`,
  `PaperLib.Polynomial.isPisotPolynomial_kStepFibPoly`,
  `PaperLib.Polynomial.isPisotPolynomial_X_sq_sub_X_sub_one`,
  `PaperLib.Polynomial.not_isPisotPolynomial_X_sq_sub_C_two`: irreducibility and Pisot-polynomial
  property of `kStepFibPoly ℤ k` for $k \ge 2$, and positive/negative quadratic witnesses.
* `PaperLib.LinearRecurrence.hasUniqueSimpleDominantRoot_kStepFib`,
  `PaperLib.LinearRecurrence.dominantCoeff_kStepFib_pos`, `PaperLib.Real.tendsto_kStepFib_div_pow`,
  `PaperLib.Real.tendsto_kStepFib_rpow`: unique simple dominant root and positive dominant
  coefficient for `PaperLib.Nat.kStepFib k`, Binet ratio convergence, and $n$-th root growth rate
  for all $k \ge 1$.

## References

* A. Brauer, *On algebraic equations with all but one root in the interior of the unit circle*,
  Math. Nachr. 4 (1950), 250–257, doi:10.1002/mana.3210040123.
* E. P. Miles, *Generalized Fibonacci Numbers and Associated Matrices*, Amer. Math. Monthly 67
  (1960), 745–752, doi:10.1080/00029890.1960.11989593.
* M. D. Miller, *On Generalized Fibonacci Numbers*, Amer. Math. Monthly 78 (1971), 1108–1109,
  doi:10.1080/00029890.1971.11992952.
* M. J. Bertin, A. Decomps-Guilloux, M. Grandet-Hugot, M. Pathiaux-Delefosse, and
  J. P. Schreiber, *Pisot and Salem Numbers*, Birkhäuser, 1992, doi:10.1007/978-3-0348-8632-1.
* D. A. Wolfram, *Solving Generalized Fibonacci Recurrences*, Fibonacci Quart. 36 (1998),
  129–145, doi:10.1080/00150517.1998.12428948.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  doi:10.1002/9781118033067.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs 104, AMS, 2003, doi:10.1090/surv/104.
-/

public section

open Filter _root_.Polynomial Topology

/-! ### $k$-step Fibonacci constants $\phi_k$ -/

namespace PaperLib.Real

open _root_.Real

/-- The `k`-step Fibonacci constant `φ_k = (Real.geomSumRoot k)⁻¹`, the unique positive real root
of `X ^ k - ∑ i : Fin k, X ^ i` for `1 ≤ k` (totalized to `0` at `k = 0`). -/
@[expose]
noncomputable def kStepFibConst (k : ℕ) : ℝ :=
  (_root_.Real.geomSumRoot k)⁻¹

/-- Definitional formula for `PaperLib.Real.kStepFibConst`. -/
theorem kStepFibConst_def (k : ℕ) :
    kStepFibConst k = (_root_.Real.geomSumRoot k)⁻¹ :=
  rfl

/-- For `1 ≤ k`, `PaperLib.Real.kStepFibConst k` is strictly positive. -/
theorem kStepFibConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < kStepFibConst k :=
  inv_pos.mpr (geomSumRoot_pos hk)

/-- The `1`-step Fibonacci constant is `1`. -/
@[simp]
theorem kStepFibConst_one : kStepFibConst 1 = 1 := by
  rw [kStepFibConst_def, geomSumRoot_one, inv_one]

/-- The `2`-step Fibonacci constant is the golden ratio `Real.goldenRatio`. -/
theorem kStepFibConst_two : kStepFibConst 2 = _root_.Real.goldenRatio :=
  inv_geomSumRoot_two

/-- Lower bound `1 ≤ PaperLib.Real.kStepFibConst k` for every `1 ≤ k`. -/
theorem one_le_kStepFibConst {k : ℕ} (hk : 1 ≤ k) : 1 ≤ kStepFibConst k :=
  one_le_inv_geomSumRoot hk

/-- Strict lower bound `1 < PaperLib.Real.kStepFibConst k` for every `2 ≤ k`. -/
theorem one_lt_kStepFibConst {k : ℕ} (hk : 2 ≤ k) : 1 < kStepFibConst k :=
  one_lt_inv_geomSumRoot hk

/-- Strict upper bound `PaperLib.Real.kStepFibConst k < 2` for every `1 ≤ k`. -/
theorem kStepFibConst_lt_two {k : ℕ} (hk : 1 ≤ k) : kStepFibConst k < 2 :=
  inv_geomSumRoot_lt_two hk

/-- For every `2 ≤ k`, `PaperLib.Real.kStepFibConst k` lies in the open interval `(1, 2)`. -/
theorem kStepFibConst_mem_Ioo {k : ℕ} (hk : 2 ≤ k) :
    kStepFibConst k ∈ Set.Ioo (1 : ℝ) 2 :=
  ⟨one_lt_kStepFibConst hk, kStepFibConst_lt_two (by omega)⟩

/-- Defining power-sum identity `φ_k ^ k = ∑ j ∈ Finset.range k, φ_k ^ j` for `1 ≤ k`. -/
theorem kStepFibConst_pow_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    kStepFibConst k ^ k = ∑ j ∈ Finset.range k, kStepFibConst k ^ j :=
  inv_geomSumRoot_pow_eq_sum hk

/-- For `1 ≤ k`, `PaperLib.Real.kStepFibConst k` annihilates `PaperLib.Polynomial.kStepFibPoly R k`
in any commutative `ℝ`-algebra `R`. -/
theorem aeval_kStepFibPoly_kStepFibConst {R : Type*} [CommRing R] [Algebra ℝ R]
    {k : ℕ} (hk : 1 ≤ k) :
    _root_.Polynomial.aeval (algebraMap ℝ R (kStepFibConst k))
      (PaperLib.Polynomial.kStepFibPoly R k) = 0 := by
  simp only [PaperLib.Polynomial.kStepFibPoly_def, map_sub, map_pow, _root_.Polynomial.aeval_X,
    map_sum]
  have hsum : ∑ i : Fin k, (algebraMap ℝ R (kStepFibConst k)) ^ (i : ℕ) =
      algebraMap ℝ R (∑ j ∈ Finset.range k, kStepFibConst k ^ j) := by
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow]
  rw [← map_pow, hsum, ← map_sub, kStepFibConst_pow_eq_sum hk, sub_self, map_zero]

/-- Specialization of `PaperLib.Real.aeval_kStepFibPoly_kStepFibConst` to `eval` over `ℝ`. -/
theorem eval_kStepFibPoly_kStepFibConst {k : ℕ} (hk : 1 ≤ k) :
    (PaperLib.Polynomial.kStepFibPoly ℝ k).eval (kStepFibConst k) = 0 := by
  have h := aeval_kStepFibPoly_kStepFibConst (R := ℝ) hk
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, _root_.Polynomial.aeval_def,
    _root_.Polynomial.eval₂_eq_eval_map, _root_.Polynomial.map_id] using h

/-- Specialization of `PaperLib.Real.aeval_kStepFibPoly_kStepFibConst` to `eval` over `ℂ`. -/
theorem eval_kStepFibPoly_complex_kStepFibConst {k : ℕ} (hk : 1 ≤ k) :
    (PaperLib.Polynomial.kStepFibPoly ℂ k).eval (kStepFibConst k : ℂ) = 0 := by
  rw [PaperLib.Polynomial.kStepFibPoly_eval, Fin.sum_univ_eq_sum_range]
  have hsum : ∑ j ∈ Finset.range k, (kStepFibConst k : ℂ) ^ j =
      ((∑ j ∈ Finset.range k, kStepFibConst k ^ j : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum, ← Complex.ofReal_pow, kStepFibConst_pow_eq_sum hk, sub_self]

private lemma aeval_int_kStepFibPoly_kStepFibConst {k : ℕ} (hk : 1 ≤ k) :
    _root_.Polynomial.aeval (kStepFibConst k) (PaperLib.Polynomial.kStepFibPoly ℤ k) = 0 := by
  have hmap : (PaperLib.Polynomial.kStepFibPoly ℤ k).map (algebraMap ℤ ℝ) =
      PaperLib.Polynomial.kStepFibPoly ℝ k :=
    PaperLib.Polynomial.kStepFibPoly_map (algebraMap ℤ ℝ) k
  rw [_root_.Polynomial.aeval_def, _root_.Polynomial.eval₂_eq_eval_map, hmap]
  exact eval_kStepFibPoly_kStepFibConst hk

/-- For every `1 ≤ k`, `PaperLib.Real.kStepFibConst k` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_kStepFibConst {k : ℕ} (hk : 1 ≤ k) :
    IsIntegral ℤ (kStepFibConst k) :=
  ⟨PaperLib.Polynomial.kStepFibPoly ℤ k, PaperLib.Polynomial.kStepFibPoly_monic k,
    aeval_int_kStepFibPoly_kStepFibConst hk⟩

/-- The sequence `PaperLib.Real.kStepFibConst` is strictly increasing on `Set.Ici 1`. -/
theorem kStepFibConst_strictMono : StrictMonoOn kStepFibConst (Set.Ici 1) :=
  inv_geomSumRoot_strictMono

/-- The $k$-step Fibonacci constants `PaperLib.Real.kStepFibConst k` converge to `2` as
`k → ∞`. -/
theorem tendsto_kStepFibConst_atTop :
    Filter.Tendsto kStepFibConst Filter.atTop (nhds (2 : ℝ)) :=
  tendsto_inv_geomSumRoot_atTop

end PaperLib.Real

/-! ### Complex root distribution, simplicity, and unique simple dominant root -/

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma pow_mul_geomSum_eq_sum_fin {r : ℝ} (hr : r ≠ 0) (k : ℕ) :
    r ^ k * _root_.Real.geomSum k r⁻¹ = ∑ i : Fin k, r ^ (i : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.Real.geomSum_succ, mul_add, pow_succ' r k, mul_assoc, ih, ← pow_succ', ← mul_pow,
      mul_inv_cancel₀ hr, one_pow, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']

private lemma complex_eq_ofReal_norm_of_norm_add_one {w : ℂ} (hw : ‖w + 1‖ = ‖w‖ + 1) :
    w = (‖w‖ : ℂ) := by
  have hsq : ‖w + 1‖ ^ 2 = (‖w‖ + 1) ^ 2 := by rw [hw]
  have h1 : ‖w + 1‖ ^ 2 = ‖w‖ ^ 2 + 2 * w.re + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    ring
  have hre : w.re = ‖w‖ := by linarith
  have him_sq : w.im * w.im = 0 := by
    have hnsq : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_apply, Complex.sq_norm]
    rw [hre] at hnsq
    nlinarith
  have him : w.im = 0 := mul_self_eq_zero.mp him_sq
  exact Complex.ext (by simpa using hre) (by simpa using him)

/-- **Root-circle separation for $k$-step Fibonacci polynomials.** For every `2 ≤ k`, every
complex root `z ≠ PaperLib.Real.kStepFibConst k` of `PaperLib.Polynomial.kStepFibPoly ℂ k` lies
strictly inside the open unit disk (`‖z‖ < 1`). -/
theorem norm_lt_one_of_isRoot_kStepFibPoly_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kStepFibPoly ℂ k).IsRoot z) (hne : z ≠ (PaperLib.Real.kStepFibConst k : ℂ)) :
    ‖z‖ < 1 := by
  by_contra! hge
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hge
  have hz_eval : (kStepFibPoly ℂ k).eval z = 0 := hz.eq_zero
  have hz_sum : z ^ k = ∑ i : Fin k, z ^ (i : ℕ) := by
    have h := hz_eval
    rw [kStepFibPoly_eval, sub_eq_zero] at h
    exact h
  have hr_le_sum : r ^ k ≤ ∑ i : Fin k, r ^ (i : ℕ) := by
    calc
      r ^ k = ‖z ^ k‖ := (norm_pow z k).symm
      _ = ‖∑ i : Fin k, z ^ (i : ℕ)‖ := by rw [hz_sum]
      _ ≤ ∑ i : Fin k, ‖z ^ (i : ℕ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin k, r ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ norm_pow z (i : ℕ)
  have hr_eval_nonpos : (kStepFibPoly ℝ k).eval r ≤ 0 := by
    rw [kStepFibPoly_eval]
    linarith
  have hr_mul_nonpos : r ^ (k + 1) - 2 * r ^ k + 1 ≤ 0 := by
    rw [← eval_X_sub_one_mul_kStepFibPoly k r]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) hr_eval_nonpos
  have hz_tel : 2 * z ^ k = z ^ (k + 1) + 1 := by
    have h := eval_X_sub_one_mul_kStepFibPoly k z
    rw [hz_eval, mul_zero] at h
    linear_combination h
  have hr_mul_ge : 2 * r ^ k ≤ r ^ (k + 1) + 1 := by
    calc
      2 * r ^ k = ‖(2 : ℂ)‖ * ‖z ^ k‖ := by rw [Complex.norm_ofNat, norm_pow]
      _ = ‖2 * z ^ k‖ := (norm_mul (2 : ℂ) (z ^ k)).symm
      _ = ‖z ^ (k + 1) + 1‖ := by rw [hz_tel]
      _ ≤ ‖z ^ (k + 1)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = r ^ (k + 1) + 1 := by rw [norm_pow, norm_one]
  have hnorm_add : ‖z ^ (k + 1) + 1‖ = ‖z ^ (k + 1)‖ + 1 := by
    have hle : ‖z ^ (k + 1) + 1‖ ≤ ‖z ^ (k + 1)‖ + 1 := by
      simpa only [norm_one] using norm_add_le (z ^ (k + 1)) 1
    have hge' : ‖z ^ (k + 1)‖ + 1 ≤ ‖z ^ (k + 1) + 1‖ := by
      rw [norm_pow, ← hz_tel, norm_mul, Complex.norm_ofNat, norm_pow]
      linarith
    exact le_antisymm hle hge'
  have hz_pow_succ : z ^ (k + 1) = (r : ℂ) ^ (k + 1) := by
    have h := complex_eq_ofReal_norm_of_norm_add_one hnorm_add
    simpa only [norm_pow, Complex.ofReal_pow] using h
  have hr_eq : 2 * r ^ k = r ^ (k + 1) + 1 := by linarith
  have hz_pow_k : z ^ k = (r : ℂ) ^ k := by
    have h2 : (2 : ℂ) * z ^ k = (2 : ℂ) * (r : ℂ) ^ k := by
      calc
        (2 : ℂ) * z ^ k = z ^ (k + 1) + 1 := hz_tel
        _ = ((r ^ (k + 1) + 1 : ℝ) : ℂ) := by push_cast [hz_pow_succ]; rfl
        _ = ((2 * r ^ k : ℝ) : ℂ) := by rw [hr_eq]
        _ = (2 : ℂ) * (r : ℂ) ^ k := by push_cast; rfl
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2
  have hz_eq_r : z = (r : ℂ) := by
    have hrk_ne : (r : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hmul : (r : ℂ) ^ k * z = (r : ℂ) ^ k * (r : ℂ) := by
      calc
        (r : ℂ) ^ k * z = z ^ k * z := by rw [hz_pow_k]
        _ = z ^ (k + 1) := (pow_succ z k).symm
        _ = (r : ℂ) ^ (k + 1) := hz_pow_succ
        _ = (r : ℂ) ^ k * (r : ℂ) := (pow_succ (r : ℂ) k).symm
    exact mul_left_cancel₀ hrk_ne hmul
  have hr_poly : (kStepFibPoly ℝ k).eval r = 0 := by
    have hc : (((kStepFibPoly ℝ k).eval r : ℝ) : ℂ) = 0 := by
      have h : (kStepFibPoly ℂ k).eval (r : ℂ) = 0 := by
        rw [← hz_eq_r]
        exact hz_eval
      rw [kStepFibPoly_eval] at h
      rw [kStepFibPoly_eval]
      push_cast
      exact h
    exact Complex.ofReal_eq_zero.mp hc
  have hgeom : _root_.Real.geomSum k r⁻¹ = 1 := by
    have hprod : r ^ k * (1 - _root_.Real.geomSum k r⁻¹) = 0 := by
      rw [mul_sub, mul_one, pow_mul_geomSum_eq_sum_fin hr_pos.ne', ← kStepFibPoly_eval, hr_poly]
    have hsub : 1 - _root_.Real.geomSum k r⁻¹ = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero k hr_pos.ne')
    linarith
  have hinv_eq : r⁻¹ = _root_.Real.geomSumRoot k :=
    (_root_.Real.eq_geomSumRoot_iff (by omega) (inv_pos.mpr hr_pos)).mpr hgeom
  have hr_const : r = PaperLib.Real.kStepFibConst k := by
    rw [PaperLib.Real.kStepFibConst_def, ← hinv_eq, inv_inv]
  exact hne (hz_eq_r.trans (congrArg Complex.ofReal hr_const))

/-- For every `2 ≤ k`, `PaperLib.Real.kStepFibConst k` is a simple root of
`PaperLib.Polynomial.kStepFibPoly ℂ k` (with root multiplicity `1`). -/
theorem rootMultiplicity_kStepFibPoly_kStepFibConst {k : ℕ} (hk : 2 ≤ k) :
    (kStepFibPoly ℂ k).rootMultiplicity (PaperLib.Real.kStepFibConst k : ℂ) = 1 := by
  set φ : ℝ := PaperLib.Real.kStepFibConst k
  set P : ℂ[X] := kStepFibPoly ℂ k
  have hP_ne : P ≠ 0 := (kStepFibPoly_monic (R := ℂ) k).ne_zero
  have hP_root : P.IsRoot (φ : ℂ) :=
    PaperLib.Real.eval_kStepFibPoly_complex_kStepFibConst (by omega)
  have hpos : 0 < P.rootMultiplicity (φ : ℂ) := (rootMultiplicity_pos hP_ne).mpr hP_root
  by_contra hne1
  have htwo : 2 ≤ P.rootMultiplicity (φ : ℂ) := by omega
  have hdvd_P : (X - C (φ : ℂ)) ^ 2 ∣ P := (le_rootMultiplicity_iff hP_ne).mp htwo
  have hdvd_tel : (X - C (φ : ℂ)) ^ 2 ∣ (X ^ (k + 1) - 2 * X ^ k + 1 : ℂ[X]) := by
    rw [← X_sub_one_mul_kStepFibPoly k]
    exact dvd_mul_of_dvd_right hdvd_P (X - 1)
  obtain ⟨Q, hQ⟩ := hdvd_tel
  have heval_rhs :
      (_root_.Polynomial.derivative (X ^ (k + 1) - 2 * X ^ k + 1 : ℂ[X])).eval (φ : ℂ) = 0 := by
    rw [hQ, derivative_mul, derivative_pow, derivative_X_sub_C]
    simp [sub_self, zero_pow (by omega : 2 ≠ 0)]
  have heval_lhs :
      (_root_.Polynomial.derivative (X ^ (k + 1) - 2 * X ^ k + 1 : ℂ[X])).eval (φ : ℂ) =
        ((k + 1 : ℕ) : ℂ) * (φ : ℂ) ^ k - 2 * ((k : ℕ) : ℂ) * (φ : ℂ) ^ (k - 1) := by
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, derivative_one, add_zero,
      eval_sub, eval_mul, eval_C, eval_X_pow, eval_ofNat, Nat.add_sub_cancel]
    ring
  have heval_zero :
      ((k + 1 : ℕ) : ℂ) * (φ : ℂ) ^ k - 2 * ((k : ℕ) : ℂ) * (φ : ℂ) ^ (k - 1) = 0 :=
    heval_lhs.symm.trans heval_rhs
  have hpow_split : (φ : ℂ) ^ (k - 1) * (φ : ℂ) = (φ : ℂ) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow_ne : (φ : ℂ) ^ (k - 1) ≠ 0 :=
    pow_ne_zero (k - 1)
      (Complex.ofReal_ne_zero.mpr (PaperLib.Real.kStepFibConst_pos (by omega)).ne')
  have hlin_C : ((k + 1 : ℕ) : ℂ) * (φ : ℂ) - 2 * ((k : ℕ) : ℂ) = 0 := by
    have hprod :
        (φ : ℂ) ^ (k - 1) * (((k + 1 : ℕ) : ℂ) * (φ : ℂ) - 2 * ((k : ℕ) : ℂ)) = 0 := by
      calc
        (φ : ℂ) ^ (k - 1) * (((k + 1 : ℕ) : ℂ) * (φ : ℂ) - 2 * ((k : ℕ) : ℂ))
            = ((k + 1 : ℕ) : ℂ) * ((φ : ℂ) ^ (k - 1) * (φ : ℂ)) -
                2 * ((k : ℕ) : ℂ) * (φ : ℂ) ^ (k - 1) := by ring
        _ = 0 := by rw [hpow_split]; exact heval_zero
    exact (mul_eq_zero.mp hprod).resolve_left hpow_ne
  have hlin_R : (k + 1 : ℝ) * φ = 2 * (k : ℝ) := by
    have hc : (((k + 1 : ℝ) * φ - 2 * (k : ℝ) : ℝ) : ℂ) = 0 := by
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one] using hlin_C
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hc)
  have hq_int : IsIntegral ℤ ((2 * (k : ℚ)) / ((k : ℚ) + 1)) := by
    rw [← isIntegral_algebraMap_iff (B := ℝ)]
    have hq_real : (algebraMap ℚ ℝ) ((2 * (k : ℚ)) / ((k : ℚ) + 1)) = φ := by
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add,
        Rat.cast_natCast, Rat.cast_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      exact div_eq_of_eq_mul hk1 (by linarith)
    rw [hq_real]
    exact PaperLib.Real.isIntegral_kStepFibConst (by omega)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  have hmul_Q : ((k : ℚ) + 1) * (n : ℚ) = 2 * (k : ℚ) := by
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    rw [eq_intCast] at hn
    rw [hn]
    exact mul_div_cancel₀ _ hk1
  have hmul_Z : ((k : ℤ) + 1) * n = 2 * (k : ℤ) := by exact_mod_cast hmul_Q
  have hprod_two : ((k : ℤ) + 1) * (2 - n) = 2 := by linarith
  rcases le_or_gt (2 - n) 0 with hn_le | hn_gt
  · have h1 : ((k : ℤ) + 1) * (2 - n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hn_le
    omega
  · have h1 : (3 : ℤ) ≤ ((k : ℤ) + 1) * (2 - n) := by nlinarith
    omega

/-- For every `2 ≤ k`, `PaperLib.Real.kStepFibConst k` is the unique simple dominant complex root
of `PaperLib.Polynomial.kStepFibPoly ℂ k`. -/
theorem isUniqueSimpleDominantRoot_kStepFibPoly {k : ℕ} (hk : 2 ≤ k) :
    (kStepFibPoly ℂ k).IsUniqueSimpleDominantRoot (PaperLib.Real.kStepFibConst k : ℂ) := by
  rw [isUniqueSimpleDominantRoot_iff]
  refine ⟨(kStepFibPoly_monic (R := ℂ) k).ne_zero,
    rootMultiplicity_kStepFibPoly_kStepFibConst hk, fun w hw hne ↦ ?_⟩
  have hw_root : (kStepFibPoly ℂ k).IsRoot w := by
    have hmem := (mem_rootSet_of_ne (kStepFibPoly_monic (R := ℂ) k).ne_zero).mp hw
    rw [aeval_def, eval₂_eq_eval_map] at hmem
    change ((kStepFibPoly ℂ k).map (RingHom.id ℂ)).eval w = 0 at hmem
    rwa [_root_.Polynomial.map_id, ← IsRoot.def] at hmem
  have hw_lt : ‖w‖ < 1 := norm_lt_one_of_isRoot_kStepFibPoly_ne hk hw_root hne
  have hnorm_const : ‖(PaperLib.Real.kStepFibConst k : ℂ)‖ = PaperLib.Real.kStepFibConst k := by
    rw [Complex.norm_real, _root_.Real.norm_eq_abs,
      abs_of_pos (PaperLib.Real.kStepFibConst_pos (by omega))]
  rw [hnorm_const]
  exact hw_lt.trans (PaperLib.Real.one_lt_kStepFibConst hk)

/-- For every `2 ≤ k`, `PaperLib.Real.kStepFibConst k` is the unique simple dominant real root of
`PaperLib.Polynomial.kStepFibPoly ℚ k`. -/
theorem hasUniqueSimpleDominantRealRoot_kStepFibPoly {k : ℕ} (hk : 2 ≤ k) :
    (kStepFibPoly ℚ k).HasUniqueSimpleDominantRealRoot (PaperLib.Real.kStepFibConst k) := by
  rw [hasUniqueSimpleDominantRealRoot_iff, kStepFibPoly_map]
  exact isUniqueSimpleDominantRoot_kStepFibPoly hk

end PaperLib.Polynomial

/-! ### Pisot property of $k$-step Fibonacci constants -/

namespace PaperLib.Real

open _root_.Real

/-- For every `2 ≤ k`, the $k$-step Fibonacci constant `PaperLib.Real.kStepFibConst k` is a Pisot
number. -/
theorem isPisot_kStepFibConst {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.IsPisot (kStepFibConst k) := by
  refine TauCeti.IsPisot.of_monic (PaperLib.Polynomial.kStepFibPoly_monic (R := ℤ) k)
    (aeval_int_kStepFibPoly_kStepFibConst (by omega)) (one_lt_kStepFibConst hk)
    fun z hz hne ↦ ?_
  rw [_root_.Polynomial.aroots_def, PaperLib.Polynomial.kStepFibPoly_map] at hz
  have hz_root : (PaperLib.Polynomial.kStepFibPoly ℂ k).IsRoot z :=
    _root_.Polynomial.isRoot_of_mem_roots hz
  exact PaperLib.Polynomial.norm_lt_one_of_isRoot_kStepFibPoly_ne hk hz_root hne

/-- Sharpness witness at `k = 1`: `PaperLib.Real.kStepFibConst 1 = 1` is not a Pisot number. -/
theorem not_isPisot_kStepFibConst_one : ¬ TauCeti.IsPisot (kStepFibConst 1) := by
  intro h
  have h1 := h.one_lt
  rw [kStepFibConst_one] at h1
  exact lt_irrefl 1 h1

end PaperLib.Real

/-! ### Pisot polynomials in `ℤ[X]` -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- An integer polynomial `P : ℤ[X]` is a *Pisot polynomial* if it is monic, irreducible over `ℤ`,
and has a real Pisot root `θ : ℝ` (`TauCeti.IsPisot θ`). -/
@[expose]
def IsPisotPolynomial (P : ℤ[X]) : Prop :=
  P.Monic ∧ Irreducible P ∧ ∃ θ : ℝ, TauCeti.IsPisot θ ∧ aeval θ P = 0

/-- Definitional expansion of `PaperLib.Polynomial.IsPisotPolynomial`. -/
theorem isPisotPolynomial_def (P : ℤ[X]) :
    IsPisotPolynomial P =
      (P.Monic ∧ Irreducible P ∧ ∃ θ : ℝ, TauCeti.IsPisot θ ∧ aeval θ P = 0) :=
  rfl

/-- Characterization of `PaperLib.Polynomial.IsPisotPolynomial`. -/
theorem isPisotPolynomial_iff (P : ℤ[X]) :
    IsPisotPolynomial P ↔
      P.Monic ∧ Irreducible P ∧ ∃ θ : ℝ, TauCeti.IsPisot θ ∧ aeval θ P = 0 :=
  Iff.rfl

/-- The integer minimal polynomial `minpoly ℤ θ` of any Pisot number `θ` is a Pisot
polynomial. -/
theorem isPisotPolynomial_minpoly {θ : ℝ} (hθ : TauCeti.IsPisot θ) :
    IsPisotPolynomial (minpoly ℤ θ) :=
  ⟨minpoly.monic hθ.isIntegral, minpoly.irreducible hθ.isIntegral, θ, hθ, minpoly.aeval ℤ θ⟩

private lemma multiset_prod_lt_one {s : Multiset ℝ} (hs_ne : s ≠ 0)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < 1) : s.prod < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs_ne
  | @cons a t ih =>
    rw [Multiset.prod_cons]
    have ha := hs a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · rw [ht, Multiset.prod_zero, mul_one]
      exact ha.2
    · have ht_prod : t.prod < 1 := ih ht fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      calc
        a * t.prod ≤ a * 1 := mul_le_mul_of_nonneg_left ht_prod.le ha.1
        _ < 1 := by linarith

private lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma natDegree_eq_zero_of_dvd_kStepFibPoly_of_not_isRoot {k : ℕ} (hk : 2 ≤ k)
    {q : ℤ[X]} (hdvd : q ∣ kStepFibPoly ℤ k) (hunit : IsUnit q.leadingCoeff)
    (hnot : (q.map (algebraMap ℤ ℂ)).eval (PaperLib.Real.kStepFibConst k : ℂ) ≠ 0) :
    q.natDegree = 0 := by
  by_contra hdeg0
  have hdeg_pos : 1 ≤ q.natDegree := Nat.pos_of_ne_zero hdeg0
  set qℂ : ℂ[X] := q.map (algebraMap ℤ ℂ)
  have hqℂ_deg : qℂ.natDegree = q.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) q
  have hsplits : qℂ.Splits := IsAlgClosed.splits qℂ
  have hroots_ne : qℂ.roots ≠ 0 := by
    intro h0
    have hcard := hsplits.natDegree_eq_card_roots
    rw [h0, Multiset.card_zero, hqℂ_deg] at hcard
    omega
  have hprod_eq : qℂ = C qℂ.leadingCoeff * (qℂ.roots.map fun z ↦ X - C z).prod :=
    hsplits.eq_prod_roots
  have hqℂ_lead : ‖qℂ.leadingCoeff‖ = 1 := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℂ))]
    rcases Int.isUnit_iff.mp hunit with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have heval_zero : qℂ.eval 0 = qℂ.leadingCoeff * (qℂ.roots.map fun z ↦ -z).prod := by
    conv_lhs => rw [hprod_eq]
    simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
      eval_sub, eval_X, zero_sub]
  have hnorm_eval : ‖qℂ.eval 0‖ = (qℂ.roots.map norm).prod := by
    rw [heval_zero, norm_mul, hqℂ_lead, one_mul, norm_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ ↦ norm_neg z
  have hnorm_lt : ‖qℂ.eval 0‖ < 1 := by
    rw [hnorm_eval]
    refine multiset_prod_lt_one (mt Multiset.map_eq_zero.mp hroots_ne) ?_
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨z, hz_mem, rfl⟩ := hx
    refine ⟨norm_nonneg z, ?_⟩
    have hz_q : qℂ.IsRoot z := isRoot_of_mem_roots hz_mem
    have hz_P : (kStepFibPoly ℂ k).IsRoot z := by
      obtain ⟨r, hr⟩ := hdvd
      have hrℂ : kStepFibPoly ℂ k = qℂ * r.map (algebraMap ℤ ℂ) := by
        rw [← kStepFibPoly_map (algebraMap ℤ ℂ) k, hr, _root_.Polynomial.map_mul]
      rw [IsRoot.def, hrℂ, eval_mul, hz_q.eq_zero, zero_mul]
    have hne : z ≠ (PaperLib.Real.kStepFibConst k : ℂ) := by
      rintro rfl
      exact hnot hz_q.eq_zero
    exact norm_lt_one_of_isRoot_kStepFibPoly_ne hk hz_P hne
  have hcoeff0_abs : |(q.coeff 0 : ℝ)| < 1 := by
    have h0 : qℂ.eval 0 = (q.coeff 0 : ℂ) := by
      rw [← coeff_zero_eq_eval_zero, coeff_map, eq_intCast]
    rwa [h0, Complex.norm_intCast] at hnorm_lt
  have hcoeff0 : q.coeff 0 = 0 := by
    rw [← Int.cast_abs] at hcoeff0_abs
    have habs_lt : |q.coeff 0| < 1 := by exact_mod_cast hcoeff0_abs
    exact Int.abs_lt_one_iff.mp habs_lt
  obtain ⟨r, hr⟩ := hdvd
  have hP0 : (kStepFibPoly ℤ k).coeff 0 = 0 := by
    rw [hr, mul_coeff_zero, hcoeff0, zero_mul]
  have hP0_neg : (kStepFibPoly ℤ k).coeff 0 = -1 := kStepFibPoly_coeff_zero (by omega)
  omega

/-- For every `2 ≤ k`, `PaperLib.Polynomial.kStepFibPoly ℤ k` is irreducible over `ℤ`. -/
theorem irreducible_kStepFibPoly {k : ℕ} (hk : 2 ≤ k) :
    Irreducible (kStepFibPoly ℤ k) := by
  refine ⟨fun hunit ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg := natDegree_eq_zero_of_isUnit hunit
    rw [kStepFibPoly_natDegree k] at hdeg
    omega
  · have hmon : (kStepFibPoly ℤ k).Monic := kStepFibPoly_monic k
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, hmon.leadingCoeff]
    have ha_unit : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlead⟩
    have hb_unit : IsUnit b.leadingCoeff :=
      isUnit_iff_exists_inv.mpr
        ⟨a.leadingCoeff, (mul_comm a.leadingCoeff b.leadingCoeff).symm.trans hlead⟩
    set φℂ : ℂ := (PaperLib.Real.kStepFibConst k : ℂ)
    set aℂ : ℂ[X] := a.map (algebraMap ℤ ℂ)
    set bℂ : ℂ[X] := b.map (algebraMap ℤ ℂ)
    have habℂ : kStepFibPoly ℂ k = aℂ * bℂ := by
      rw [← kStepFibPoly_map (algebraMap ℤ ℂ) k, hab, _root_.Polynomial.map_mul]
    have hnot_both : aℂ.eval φℂ ≠ 0 ∨ bℂ.eval φℂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have ha_dvd : X - C φℂ ∣ aℂ := dvd_iff_isRoot.mpr hboth.1
      have hb_dvd : X - C φℂ ∣ bℂ := dvd_iff_isRoot.mpr hboth.2
      have hsq_dvd : (X - C φℂ) ^ 2 ∣ kStepFibPoly ℂ k := by
        rw [habℂ, sq]
        exact mul_dvd_mul ha_dvd hb_dvd
      have hmult : 2 ≤ (kStepFibPoly ℂ k).rootMultiplicity φℂ :=
        (le_rootMultiplicity_iff (kStepFibPoly_monic (R := ℂ) k).ne_zero).mpr hsq_dvd
      rw [rootMultiplicity_kStepFibPoly_kStepFibConst hk] at hmult
      omega
    rcases hnot_both with ha_ne | hb_ne
    · left
      have ha_deg : a.natDegree = 0 :=
        natDegree_eq_zero_of_dvd_kStepFibPoly_of_not_isRoot hk ⟨b, hab⟩ ha_unit ha_ne
      have ha0_unit : IsUnit (a.coeff 0) := by rwa [← ha_deg, coeff_natDegree]
      rw [eq_C_of_natDegree_eq_zero ha_deg]
      exact isUnit_C.mpr ha0_unit
    · right
      have hb_deg : b.natDegree = 0 :=
        natDegree_eq_zero_of_dvd_kStepFibPoly_of_not_isRoot hk ⟨a, hab.trans (mul_comm a b)⟩
          hb_unit hb_ne
      have hb0_unit : IsUnit (b.coeff 0) := by rwa [← hb_deg, coeff_natDegree]
      rw [eq_C_of_natDegree_eq_zero hb_deg]
      exact isUnit_C.mpr hb0_unit

/-- For every `2 ≤ k`, `PaperLib.Polynomial.kStepFibPoly ℤ k` is a Pisot polynomial. -/
theorem isPisotPolynomial_kStepFibPoly {k : ℕ} (hk : 2 ≤ k) :
    IsPisotPolynomial (kStepFibPoly ℤ k) :=
  ⟨kStepFibPoly_monic k, irreducible_kStepFibPoly hk, PaperLib.Real.kStepFibConst k,
    PaperLib.Real.isPisot_kStepFibConst hk,
    PaperLib.Real.aeval_int_kStepFibPoly_kStepFibConst (by omega)⟩

/-- Positive witness: `X ^ 2 - X - 1 : ℤ[X]` is a Pisot polynomial. -/
theorem isPisotPolynomial_X_sq_sub_X_sub_one :
    IsPisotPolynomial (X ^ 2 - X - 1) := by
  rw [← kStepFibPoly_two]
  exact isPisotPolynomial_kStepFibPoly le_rfl

/-- Negative witness: `X ^ 2 - C 2 : ℤ[X]` is monic and irreducible over `ℤ` with real root
`√2 > 1`, yet is not a Pisot polynomial because its conjugate `-√2` has modulus `√2 > 1`. -/
theorem not_isPisotPolynomial_X_sq_sub_C_two :
    ¬ IsPisotPolynomial (X ^ 2 - C 2) := by
  rintro ⟨_, _, θ, hθ, haeval⟩
  have hsq : θ ^ 2 = 2 := by
    simp only [map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero] at haeval
    exact haeval
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ.one_lt
  have hθ_eq : θ = _root_.Real.sqrt 2 :=
    (_root_.Real.sqrt_sq hθ_pos.le).symm.trans (congrArg _root_.Real.sqrt hsq)
  have hintQ : IsIntegral ℚ θ := hθ.isIntegral.tower_top
  set Q : ℚ[X] := X ^ 2 - C 2
  have hQ_monic : Q.Monic := monic_X_pow_sub_C 2 (by omega)
  have hQ_aeval : aeval θ Q = 0 := by
    simp [Q, hsq]
  have hdvd : minpoly ℚ θ ∣ Q := minpoly.dvd ℚ θ hQ_aeval
  have hmin_monic : (minpoly ℚ θ).Monic := minpoly.monic hintQ
  have hmin_deg_le : (minpoly ℚ θ).natDegree ≤ 2 := by
    have h := natDegree_le_of_dvd hdvd hQ_monic.ne_zero
    simpa [Q] using h
  have hmin_deg_ne_zero : (minpoly ℚ θ).natDegree ≠ 0 := by
    intro h0
    have h1 : minpoly ℚ θ = 1 := eq_one_of_monic_natDegree_zero hmin_monic h0
    have ha := minpoly.aeval ℚ θ
    rw [h1, map_one] at ha
    exact one_ne_zero ha
  have hmin_deg_ne_one : (minpoly ℚ θ).natDegree ≠ 1 := by
    intro h1
    have hdeg_le : (minpoly ℚ θ).degree ≤ 1 := by
      rw [degree_eq_natDegree hmin_monic.ne_zero, h1]
      rfl
    have hform := eq_X_add_C_of_degree_le_one hdeg_le
    have hlead1 : (minpoly ℚ θ).coeff 1 = 1 := by
      rw [← h1]
      exact hmin_monic.coeff_natDegree
    rw [hlead1, map_one, one_mul] at hform
    have ha := minpoly.aeval ℚ θ
    rw [hform, map_add, aeval_X, aeval_C, eq_ratCast] at ha
    have hrat : θ = ((-((minpoly ℚ θ).coeff 0) : ℚ) : ℝ) := by
      push_cast
      exact eq_neg_of_add_eq_zero_left ha
    exact irrational_sqrt_two.ne_rat (-((minpoly ℚ θ).coeff 0)) (hθ_eq.symm.trans hrat)
  have hmin_deg : (minpoly ℚ θ).natDegree = 2 := by omega
  have hmin_eq : minpoly ℚ θ = Q := by
    refine (eq_of_monic_of_dvd_of_natDegree_le hmin_monic hQ_monic hdvd ?_).symm
    simp [Q, hmin_deg]
  have hneg_mem : (-θ : ℂ) ∈ (minpoly ℚ θ).aroots ℂ := by
    rw [hmin_eq, mem_aroots]
    refine ⟨hQ_monic.ne_zero, ?_⟩
    have hsqC : (θ : ℂ) ^ 2 = 2 := by exact_mod_cast hsq
    simp [Q, hsqC]
  have hneg_ne : (-θ : ℂ) ≠ (θ : ℂ) := by
    intro heq
    have hR : -θ = θ := Complex.ofReal_injective (by simpa using heq)
    linarith
  have hlt := (TauCeti.isPisot_iff_minpoly_rat.mp hθ).2.2 (-θ : ℂ) hneg_mem hneg_ne
  rw [norm_neg, Complex.norm_real, _root_.Real.norm_eq_abs, abs_of_pos hθ_pos] at hlt
  exact lt_asymm hθ.one_lt hlt

end PaperLib.Polynomial

/-! ### Unique simple dominant root and Binet asymptotics of $k$-step Fibonacci sequences -/

namespace PaperLib.LinearRecurrence

open _root_.LinearRecurrence

/-- For every `2 ≤ k`, `PaperLib.Real.kStepFibConst k` is the unique simple dominant root of the
rational $k$-step Fibonacci sequence `m ↦ (PaperLib.Nat.kStepFib k m : ℚ)`. -/
theorem hasUniqueSimpleDominantRoot_kStepFib {k : ℕ} (hk : 2 ≤ k) :
    HasUniqueSimpleDominantRoot (fun m ↦ (PaperLib.Nat.kStepFib k m : ℚ))
      (PaperLib.Real.kStepFibConst k) := by
  rw [hasUniqueSimpleDominantRoot_iff, minCharPoly_kStepFib (by omega)]
  exact PaperLib.Polynomial.hasUniqueSimpleDominantRealRoot_kStepFibPoly hk

/-- For every `2 ≤ k`, the dominant asymptotic coefficient of `PaperLib.Nat.kStepFib k` with
respect to `PaperLib.Real.kStepFibConst k` is strictly positive. -/
theorem dominantCoeff_kStepFib_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < dominantCoeff (fun m ↦ (PaperLib.Nat.kStepFib k m : ℚ))
      (PaperLib.Real.kStepFibConst k) := by
  set u : ℕ → ℚ := fun m ↦ (PaperLib.Nat.kStepFib k m : ℚ)
  set φ : ℝ := PaperLib.Real.kStepFibConst k
  have hu : HasUniqueSimpleDominantRoot u φ := hasUniqueSimpleDominantRoot_kStepFib hk
  have hφ_pos : 0 < φ := PaperLib.Real.kStepFibConst_pos (by omega)
  have hne : dominantCoeff u φ ≠ 0 := dominantCoeff_ne_zero hu hφ_pos.ne'
  have htend : Tendsto (fun n : ℕ ↦ (u n : ℝ) / φ ^ n) atTop (nhds (dominantCoeff u φ)) :=
    tendsto_div_pow_dominantCoeff hu hφ_pos.ne'
  have hnonneg : 0 ≤ dominantCoeff u φ := by
    refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hun : (0 : ℝ) ≤ (u n : ℝ) := by
      simp only [u, Rat.cast_natCast]
      exact Nat.cast_nonneg _
    exact div_nonneg hun (pow_pos hφ_pos n).le
  exact lt_of_le_of_ne hnonneg hne.symm

end PaperLib.LinearRecurrence

namespace PaperLib.Real

open _root_.Real

/-- **Generalized Binet ratio limit for $k$-step Fibonacci sequences.** For every `2 ≤ k`,
`PaperLib.Nat.kStepFib k n / kStepFibConst k ^ n` converges to the positive dominant coefficient
`LinearRecurrence.dominantCoeff (fun m ↦ (PaperLib.Nat.kStepFib k m : ℚ)) (kStepFibConst k)`. -/
theorem tendsto_kStepFib_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ (PaperLib.Nat.kStepFib k n : ℝ) / kStepFibConst k ^ n)
      Filter.atTop
      (nhds (_root_.LinearRecurrence.dominantCoeff (fun m ↦ (PaperLib.Nat.kStepFib k m : ℚ))
        (kStepFibConst k))) := by
  have htend := _root_.LinearRecurrence.tendsto_div_pow_dominantCoeff
    (PaperLib.LinearRecurrence.hasUniqueSimpleDominantRoot_kStepFib hk)
    (kStepFibConst_pos (by omega)).ne'
  simpa only [Rat.cast_natCast] using htend

/-- **$n$-th root asymptotic growth rate of $k$-step Fibonacci sequences.** For every `1 ≤ k`,
`((PaperLib.Nat.kStepFib k (n + 1) : ℝ)) ^ (1 / (n : ℝ))` converges to
`PaperLib.Real.kStepFibConst k` as `n → ∞`. -/
theorem tendsto_kStepFib_rpow {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ ((PaperLib.Nat.kStepFib k (n + 1) : ℝ)) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (kStepFibConst k)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [kStepFibConst_one]
    have hconst :
        (fun n : ℕ ↦ ((PaperLib.Nat.kStepFib 1 (n + 1) : ℝ)) ^ (1 / (n : ℝ))) = fun _ ↦ 1 := by
      ext n
      rw [PaperLib.Nat.kStepFib_one_left (n + 1), Nat.cast_one, _root_.Real.one_rpow]
    rw [hconst]
    exact tendsto_const_nhds
  · set φ : ℝ := kStepFibConst k
    set c : ℝ :=
      _root_.LinearRecurrence.dominantCoeff (fun m ↦ (PaperLib.Nat.kStepFib k m : ℚ)) φ
    have hφ_pos : 0 < φ := kStepFibConst_pos hk
    have hc_pos : 0 < c := PaperLib.LinearRecurrence.dominantCoeff_kStepFib_pos hk2
    have hdiv1 : Tendsto (fun n : ℕ ↦ (PaperLib.Nat.kStepFib k (n + 1) : ℝ) / φ ^ (n + 1))
        atTop (nhds c) :=
      (tendsto_kStepFib_div_pow hk2).comp (tendsto_add_atTop_nat 1)
    have hdiv0 : Tendsto (fun n : ℕ ↦ (PaperLib.Nat.kStepFib k (n + 1) : ℝ) / φ ^ n)
        atTop (nhds (c * φ)) := by
      have hmul := hdiv1.mul_const φ
      refine hmul.congr fun n ↦ ?_
      rw [pow_succ, ← div_div, div_mul_cancel₀ _ hφ_pos.ne']
    have hexp : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds (0 : ℝ)) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hrpow : Tendsto
        (fun n : ℕ ↦ ((PaperLib.Nat.kStepFib k (n + 1) : ℝ) / φ ^ n) ^ (1 / (n : ℝ)) * φ)
        atTop (nhds (1 * φ)) := by
      have h := (hdiv0.rpow hexp (Or.inl (mul_pos hc_pos hφ_pos).ne')).mul_const φ
      rwa [_root_.Real.rpow_zero] at h
    rw [one_mul] at hrpow
    refine hrpow.congr' ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    dsimp only
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [_root_.Real.div_rpow (Nat.cast_nonneg _) (pow_pos hφ_pos n).le,
      ← _root_.Real.rpow_natCast φ n, ← _root_.Real.rpow_mul hφ_pos.le,
      mul_one_div_cancel hn_ne, _root_.Real.rpow_one, div_mul_cancel₀ _ hφ_pos.ne']

end PaperLib.Real
