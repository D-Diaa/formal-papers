module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalized Local Bessel Matrix-Coefficient Functionals

Algebraic and analytic theory of the local normalizing $L$-ratio prefactor
`localNormalizingFactor`, its reciprocal `(localNormalizingFactor n q α β)⁻¹`, and finite-group
Hermitian Bessel matrix-coefficient pairings
$$\alpha_v^\sharp =
  \frac{L_v(1, \Pi_{1,v}, \mathrm{As}^{+-}) \, L_v(1, \Pi_{0,v}, \mathrm{As}^{-+})}
       {\Delta_{\mathrm{U}_{n+1}, v} \, L_v(1/2, \Pi_{1,v} \times \Pi_{0,v})} \, \alpha_v$$
for unramified tempered conjugate-self-dual Satake parameters $(\alpha, \beta)$ of
$\mathrm{U}(V_{1,v}) \times \mathrm{U}(V_{0,v})$ of rank $n \ge 1$ over an unramified quadratic
extension $E_v / F_v$ of residue cardinality $q_E = q^2$ ($1 < q$).

All results in this module hold under standard Lean axioms.

## Main declarations

* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.IsTemperedSatake`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.IsConjSelfDualSatake`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.IsConjInvariantSatake`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.`
  `isConjInvariantSatake_of_isTemperedSatake`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.unitaryGroupFactor`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.localAsaiFactor`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.centralRankinSelberg`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.localNormalizingFactor`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.inv_localNormalizingFactor_eq`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.re_localNormalizingFactor_pos`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.re_inv_localNormalizingFactor_pos`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.normalizedLocalBessel`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.normalizedLocalBessel_fixed_unit`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.normalizedLocalBessel_inv_scale_eq_one`
* `PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel.exists_pos_normalizedLocalBessel_iff`

## References

* Y. Liu (2016), *Refined global Gan-Gross-Prasad conjecture for Bessel periods*, J. Reine Angew.
  Math. 717, 133-194, Section 2.
* R. Beuzart-Plessis, Y. Liu, W. Zhang, and X. Zhu (2021), *Isolation of cuspidal spectra, with
  application to the Gan-Gross-Prasad conjecture*, Ann. of Math. (2) 194, 519-584, Section 1.3 and
  Theorem 3.6.
* M. Furusawa and K. Morimoto (2021), *Refined global Gross-Prasad conjecture on special Bessel
  periods and Bocherer's conjecture*, J. Eur. Math. Soc. 23, 1295-1331.
-/

public section

open Complex Finset Matrix Polynomial

namespace PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel

/-! ### 1. Unramified Satake Parameters, Diagonal Unitary Matrices, and Euler Denominators -/

section SatakeParameters

/-- An unramified Satake parameter family `α : Fin m → ℂ` is tempered if `‖α i‖ = 1` for all `i`. -/
@[expose] def IsTemperedSatake {m : ℕ} (α : Fin m → ℂ) : Prop := ∀ i : Fin m, ‖α i‖ = 1

/-- Conjugate-self-duality of `α : Fin m → ℂ` via an index permutation realizing inversion. -/
@[expose] def IsConjSelfDualSatake {m : ℕ} (α : Fin m → ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, α (σ i) = (α i)⁻¹

/-- Conjugation invariance of `α : Fin m → ℂ` via an index permutation realizing conjugation. -/
@[expose] def IsConjInvariantSatake {m : ℕ} (α : Fin m → ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, α (σ i) = starRingEnd ℂ (α i)

/-- Every coordinate of a tempered Satake family is nonzero with inverse equal to its conjugate. -/
theorem ne_zero_and_inv_of_isTemperedSatake {m : ℕ} {α : Fin m → ℂ}
    (hα : IsTemperedSatake α) (i : Fin m) : α i ≠ 0 ∧ (α i)⁻¹ = starRingEnd ℂ (α i) := by
  refine ⟨fun h0 ↦ zero_ne_one (α := ℝ) (by simpa [h0] using hα i), ?_⟩
  have hns : Complex.normSq (α i) = 1 := by rw [Complex.normSq_eq_norm_sq, hα i, one_pow]
  simp [Complex.inv_def, hns]

/-- Tempered conjugate-self-dual Satake parameters are conjugation-invariant. -/
theorem isConjInvariantSatake_of_isTemperedSatake {m : ℕ} {α : Fin m → ℂ}
    (hα : IsTemperedSatake α) (hsd : IsConjSelfDualSatake α) : IsConjInvariantSatake α := by
  rcases hsd with ⟨σ, hσ⟩
  exact ⟨σ, fun i ↦ (hσ i).trans (ne_zero_and_inv_of_isTemperedSatake hα i).2⟩

/-- Determinant and characteristic Euler determinant `det(I - z diag(α))`. -/
theorem det_and_char_diagonal_satake {m : ℕ} (α : Fin m → ℂ) (z : ℂ) :
    (Matrix.diagonal α).det = (∏ i : Fin m, α i) ∧
      (1 - z • Matrix.diagonal α).det = ∏ i : Fin m, (1 - z * α i) := by
  refine ⟨Matrix.det_diagonal, ?_⟩
  rw [show (1 : Matrix (Fin m) (Fin m) ℂ) - z • Matrix.diagonal α =
    Matrix.diagonal (fun i ↦ 1 - z * α i) by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij], Matrix.det_diagonal]

/-- A Satake parameter family is tempered if and only if `Matrix.diagonal α` is unitary. -/
theorem isTemperedSatake_iff_mul_conjTranspose {m : ℕ} (α : Fin m → ℂ) :
    IsTemperedSatake α ↔ Matrix.diagonal α * (Matrix.diagonal α)ᴴ = 1 := by
  refine ⟨fun hα ↦ ?_, fun hU i ↦ ?_⟩
  · ext i j
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα i, one_pow,
        Complex.ofReal_one]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · have hii := congr_fun (congr_fun hU i) i
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at hii
    have hre : (‖α i‖ ^ 2 : ℝ) = 1 := by exact_mod_cast hii
    nlinarith [norm_nonneg (α i)]

/-- Generic inverse Euler product `∏ p, (1 - ω p * x)` over a finite index type at `x : ℝ`. -/
@[expose] def eulerFactorDenom {ι : Type*} [Fintype ι] (ω : ι → ℂ) (x : ℝ) : ℂ :=
  ∏ p : ι, (1 - ω p * (x : ℂ))

/-- At `x = 0`, `eulerFactorDenom ω 0 = 1`. -/
@[scoped simp] theorem eulerFactorDenom_zero {ι : Type*} [Fintype ι] (ω : ι → ℂ) :
    eulerFactorDenom ω 0 = 1 := by simp [eulerFactorDenom]

private theorem eq_ofReal_re_of_im_zero {z : ℂ} (hi : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl (by simpa using hi)

private theorem one_sub_unit_mul_real_ne_zero {z : ℂ} {x : ℝ} (hz : ‖z‖ = 1) (hx : |x| < 1) :
    1 - z * (x : ℂ) ≠ 0 := fun h0 ↦ by
  have hnorm : ‖z * (x : ℂ)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
  linarith

private theorem inv_re_pos_and_im_zero {z : ℂ} (hp : 0 < z.re) (hi : z.im = 0) :
    0 < (z⁻¹).re ∧ (z⁻¹).im = 0 := by
  rw [eq_ofReal_re_of_im_zero hi, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨inv_pos.mpr hp, rfl⟩

/-- Nonvanishing of `eulerFactorDenom ω x` for unit-modulus coefficients and `|x| < 1`. -/
theorem eulerFactorDenom_ne_zero {ι : Type*} [Fintype ι] {ω : ι → ℂ} {x : ℝ}
    (hω : ∀ p : ι, ‖ω p‖ = 1) (hx : |x| < 1) : eulerFactorDenom ω x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ ↦ one_sub_unit_mul_real_ne_zero (hω p) hx)

/-- Conjugation symmetry of `eulerFactorDenom ω x` under a conjugation permutation `σ`. -/
theorem conj_eulerFactorDenom_eq {ι : Type*} [Fintype ι] {ω : ι → ℂ}
    (σ : Equiv.Perm ι) (hσ : ∀ p : ι, ω (σ p) = starRingEnd ℂ (ω p)) (x : ℝ) :
    starRingEnd ℂ (eulerFactorDenom ω x) = eulerFactorDenom ω x := by
  rw [eulerFactorDenom, map_prod]
  simp_rw [show ∀ p : ι, (starRingEnd ℂ) (1 - ω p * (x : ℂ)) = 1 - ω (σ p) * (x : ℂ) from
    fun p ↦ by rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← hσ p]]
  exact Equiv.prod_comp σ (fun p ↦ 1 - ω p * (x : ℂ))

private theorem eulerFactorDenom_eq_ofReal_re {ι : Type*} [Fintype ι] {ω : ι → ℂ}
    (σ : Equiv.Perm ι) (hσ : ∀ p : ι, ω (σ p) = starRingEnd ℂ (ω p)) (x : ℝ) :
    eulerFactorDenom ω x = ((eulerFactorDenom ω x).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (conj_eulerFactorDenom_eq σ hσ x)).symm

private theorem continuous_finset_prod_complex {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      rw [show (fun t : ℝ ↦ ∏ i ∈ insert a s, f i t) =
        (fun t : ℝ ↦ f a t * ∏ i ∈ s, f i t) from funext (fun _ ↦ Finset.prod_insert ha)]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Strict real positivity and zero imaginary part of `eulerFactorDenom ω x` for `|x| < 1`. -/
theorem re_eulerFactorDenom_pos {ι : Type*} [Fintype ι] {ω : ι → ℂ} {x : ℝ}
    (hω : ∀ p : ι, ‖ω p‖ = 1) (σ : Equiv.Perm ι)
    (hσ : ∀ p : ι, ω (σ p) = starRingEnd ℂ (ω p)) (hx : |x| < 1) :
    0 < (eulerFactorDenom ω x).re ∧ (eulerFactorDenom ω x).im = 0 := by
  classical
  refine ⟨?_, Complex.conj_eq_iff_im.mp (conj_eulerFactorDenom_eq σ hσ x)⟩
  let g : ℝ → ℝ := fun t ↦ (eulerFactorDenom ω (t * x)).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (continuous_finset_prod_complex Finset.univ (fun _ _ ↦
      continuous_const.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))
  have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht hgt0 ↦ by
    have htx : |t * x| < 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      linarith [mul_le_mul_of_nonneg_right ht.2 (abs_nonneg x)]
    refine eulerFactorDenom_ne_zero hω htx ?_
    rw [eulerFactorDenom_eq_ofReal_re σ hσ (t * x),
      (show (eulerFactorDenom ω (t * x)).re = 0 from hgt0), Complex.ofReal_zero]
  by_contra hle
  push Not at hle
  have hg1_lt : g 1 < 0 := lt_of_le_of_ne (by simpa [g] using hle) (hg_ne 1 ⟨zero_le_one, le_rfl⟩)
  have hg0 : (0 : ℝ) ≤ g 0 := by simp [g, eulerFactorDenom_zero]
  rcases intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨hg1_lt.le, hg0⟩ with ⟨t, ht, h0⟩
  exact hg_ne t ht h0

end SatakeParameters

/-! ### 2. Local Unitary, Alternating Asai, and Central Rankin-Selberg Factors -/

section LocalFactors

private theorem sq_rpow_neg_half {q : ℝ} (hq : 0 < q) : (q ^ 2) ^ (-(1 / 2 : ℝ)) = q⁻¹ := by
  rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq.le,
    show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private theorem rpow_neg_pos_and_lt_one {q s : ℝ} (hq : 1 < q) (hs : 0 < s) :
    0 < q ^ (-s) ∧ |q ^ (-s)| < 1 := by
  have hq0 : 0 < q := by linarith
  have hp : 0 < q ^ (-s) := Real.rpow_pos_of_pos hq0 (-s)
  refine ⟨hp, ?_⟩
  rw [abs_of_pos hp, Real.rpow_neg hq0.le]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq hs)

/-- Local unitary group factor `Δ_{U_{n+1}, v} = (∏_{j=1}^{n+1} (1 - (-1)^j q^{-j}))⁻¹`. -/
@[expose] noncomputable def unitaryGroupFactor (n : ℕ) (q : ℝ) : ℂ :=
  (∏ j : Fin (n + 1),
    (1 - (-1 : ℂ) ^ (j.val + 1) * ((q ^ (-((j.val + 1 : ℕ) : ℝ)) : ℝ) : ℂ)))⁻¹

private theorem real_unitaryTerm_pos {q : ℝ} (hq : 1 < q) (k : ℕ) (hk : 1 ≤ k) :
    0 < 1 - (-1 : ℝ) ^ k * q ^ (-(k : ℝ)) := by
  obtain ⟨_, hlt⟩ := rpow_neg_pos_and_lt_one hq (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk)
  have habs : |(-1 : ℝ) ^ k * q ^ (-(k : ℝ))| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hlt
  linarith [le_abs_self ((-1 : ℝ) ^ k * q ^ (-(k : ℝ)))]

/-- Strict positivity and real-valuedness of `unitaryGroupFactor n q` for `1 < q`. -/
theorem re_unitaryGroupFactor_pos (n : ℕ) {q : ℝ} (hq : 1 < q) :
    0 < (unitaryGroupFactor n q).re ∧ (unitaryGroupFactor n q).im = 0 := by
  let P : ℝ :=
    ∏ j : Fin (n + 1), (1 - (-1 : ℝ) ^ (j.val + 1) * q ^ (-((j.val + 1 : ℕ) : ℝ)))
  have hcast : (∏ j : Fin (n + 1),
      (1 - (-1 : ℂ) ^ (j.val + 1) * ((q ^ (-((j.val + 1 : ℕ) : ℝ)) : ℝ) : ℂ))) = (P : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl (fun _ _ ↦ by push_cast; rfl)
  unfold unitaryGroupFactor
  rw [hcast, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨inv_pos.mpr
    (Finset.prod_pos (fun j _ ↦ real_unitaryTerm_pos hq (j.val + 1) (Nat.succ_pos j.val))), rfl⟩

/-- Nonvanishing of `unitaryGroupFactor n q` for `1 < q`. -/
theorem unitaryGroupFactor_ne_zero (n : ℕ) {q : ℝ} (hq : 1 < q) :
    unitaryGroupFactor n q ≠ 0 := fun h0 ↦
  lt_irrefl 0 (by simpa [h0] using (re_unitaryGroupFactor_pos n hq).1)

/-- Stepwise rank recurrence for `unitaryGroupFactor`. -/
theorem unitaryGroupFactor_succ (n : ℕ) (q : ℝ) :
    unitaryGroupFactor (n + 1) q = unitaryGroupFactor n q *
      (1 - (-1 : ℂ) ^ (n + 2) * ((q ^ (-((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹ := by
  unfold unitaryGroupFactor
  rw [Fin.prod_univ_castSucc, mul_inv]
  simp [Nat.add_assoc]

/-- Alternating parity sign `(-1)^m` selecting `As^+` for even `m` and `As^-` for odd `m`. -/
@[expose] def asaiSign (m : ℕ) : ℂ := (-1 : ℂ) ^ m

/-- Involutive square identity `asaiSign m ^ 2 = 1`. -/
@[scoped simp] theorem asaiSign_sq (m : ℕ) : asaiSign m ^ 2 = 1 := by
  unfold asaiSign
  rw [← pow_mul, mul_comm m 2, pow_mul]
  norm_num

/-- Strictly upper-triangular index pairs `(i, j)` with `i < j` in `Fin m × Fin m`. -/
@[expose] def offDiagPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)

/-- Explicit upper-triangular pair set `offDiagPairs 2 = {(0, 1)}` on `Fin 2`. -/
@[scoped simp] theorem offDiagPairs_two : offDiagPairs 2 = {(0, 1)} := by decide

private theorem offDiagPairs_three : offDiagPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide

private theorem offDiagPairs_four :
    offDiagPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide

/-- Inverse Asai Euler polynomial `∏_i (1 - ε α_i X) * ∏_{i < j} (1 - α_i α_j X^2)` over `ℂ[X]`. -/
@[expose] noncomputable def asaiEulerPoly {m : ℕ} (ε : ℂ) (α : Fin m → ℂ) : Polynomial ℂ :=
  (∏ i : Fin m, (1 - Polynomial.C (ε * α i) * Polynomial.X)) *
    (∏ p ∈ offDiagPairs m, (1 - Polynomial.C (α p.1 * α p.2) * Polynomial.X ^ 2))

/-- Inverse Rankin-Selberg Euler polynomial `∏_i ∏_j (1 - α_i β_j X)` over `ℂ[X]`. -/
@[expose] noncomputable def rankinSelbergPoly {m₁ m₀ : ℕ} (α : Fin m₁ → ℂ) (β : Fin m₀ → ℂ) :
    Polynomial ℂ :=
  ∏ i : Fin m₁, ∏ j : Fin m₀, (1 - Polynomial.C (α i * β j) * Polynomial.X)

/-- Evaluation formula for `asaiEulerPoly ε α` at `z : ℂ`. -/
theorem eval_asaiEulerPoly_eq {m : ℕ} (ε : ℂ) (α : Fin m → ℂ) (z : ℂ) :
    (asaiEulerPoly ε α).eval z = (∏ i : Fin m, (1 - ε * α i * z)) *
      (∏ p ∈ offDiagPairs m, (1 - α p.1 * α p.2 * z ^ 2)) := by
  unfold asaiEulerPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]

/-- Evaluation formula for `rankinSelbergPoly α β` at `z : ℂ`. -/
theorem eval_rankinSelbergPoly_eq {m₁ m₀ : ℕ} (α : Fin m₁ → ℂ) (β : Fin m₀ → ℂ) (z : ℂ) :
    (rankinSelbergPoly α β).eval z = ∏ i : Fin m₁, ∏ j : Fin m₀, (1 - α i * β j * z) := by
  unfold rankinSelbergPoly
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- Constant term `(asaiEulerPoly ε α).eval 0 = 1`. -/
@[scoped simp] theorem eval_zero_asaiEulerPoly {m : ℕ} (ε : ℂ) (α : Fin m → ℂ) :
    (asaiEulerPoly ε α).eval 0 = 1 := by simp [eval_asaiEulerPoly_eq]

/-- Constant term `(rankinSelbergPoly α β).eval 0 = 1`. -/
@[scoped simp] theorem eval_zero_rankinSelbergPoly {m₁ m₀ : ℕ} (α : Fin m₁ → ℂ) (β : Fin m₀ → ℂ) :
    (rankinSelbergPoly α β).eval 0 = 1 := by simp [eval_rankinSelbergPoly_eq]

/-- Alternating local Asai factor `L_v(1, Π_v, As^{(-1)^m})` on `U_m`. -/
@[expose] noncomputable def localAsaiFactor (m : ℕ) (q : ℝ) (α : Fin m → ℂ) : ℂ :=
  ((asaiEulerPoly (asaiSign m) α).eval ((q ^ (-1 : ℝ) : ℝ) : ℂ))⁻¹

/-- Inverse local Rankin-Selberg factor `(rankinSelbergPoly α β).eval ((q ^ 2) ^ (-s))`. -/
@[expose] noncomputable def rankinSelbergDenom {m₁ m₀ : ℕ} (q s : ℝ)
    (α : Fin m₁ → ℂ) (β : Fin m₀ → ℂ) : ℂ :=
  (rankinSelbergPoly α β).eval (((q ^ 2) ^ (-s) : ℝ) : ℂ)

/-- Central local Rankin-Selberg factor `L_v(1/2, Π_{1,v} × Π_{0,v})` at `s = 1 / 2`. -/
@[expose] noncomputable def centralRankinSelberg (n : ℕ) (q : ℝ)
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) : ℂ :=
  (rankinSelbergDenom q (1 / 2) α β)⁻¹

private def offDiagPermFun {m : ℕ} (σ : Equiv.Perm (Fin m))
    (p : {p : Fin m × Fin m // p ∈ offDiagPairs m}) :
    {p : Fin m × Fin m // p ∈ offDiagPairs m} :=
  if h : σ p.1.1 < σ p.1.2 then
    ⟨(σ p.1.1, σ p.1.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  else
    ⟨(σ p.1.2, σ p.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne (ne_of_lt (Finset.mem_filter.mp p.2).2)).symm⟩⟩

private theorem offDiagPermFun_inv {m : ℕ} (σ : Equiv.Perm (Fin m))
    (p : {p : Fin m × Fin m // p ∈ offDiagPairs m}) :
    offDiagPermFun σ.symm (offDiagPermFun σ p) = p := by
  have hp : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
  unfold offDiagPermFun
  split_ifs with h1 h2 h3
  · exact Subtype.ext (by simp)
  · simp only [Equiv.symm_apply_apply] at h2; exact (h2 hp).elim
  · simp only [Equiv.symm_apply_apply] at h3; exact (lt_asymm hp h3).elim
  · exact Subtype.ext (by simp)

private def offDiagPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm {p : Fin m × Fin m // p ∈ offDiagPairs m} :=
  ⟨offDiagPermFun σ, offDiagPermFun σ.symm, offDiagPermFun_inv σ,
    fun p ↦ by simpa using offDiagPermFun_inv σ.symm p⟩

private theorem asaiEval_eq_eulerFactorDenom_mul {m : ℕ} (q : ℝ) (α : Fin m → ℂ) :
    (asaiEulerPoly (asaiSign m) α).eval ((q ^ (-1 : ℝ) : ℝ) : ℂ) =
      eulerFactorDenom α ((-1 : ℝ) ^ m * q ^ (-1 : ℝ)) *
        eulerFactorDenom (fun p : {p : Fin m × Fin m // p ∈ offDiagPairs m} ↦ α p.1.1 * α p.1.2)
          ((q ^ (-1 : ℝ)) ^ 2) := by
  rw [eval_asaiEulerPoly_eq]
  congr 1
  · unfold eulerFactorDenom asaiSign
    exact Finset.prod_congr rfl (fun _ _ ↦ by push_cast; ring)
  · unfold eulerFactorDenom
    rw [← Finset.prod_coe_sort (offDiagPairs m)]
    exact Finset.prod_congr rfl (fun _ _ ↦ by push_cast; ring)

/-- Strict positivity and real-valuedness of `localAsaiFactor m q α`. -/
theorem re_localAsaiFactor_pos (m : ℕ) {q : ℝ} {α : Fin m → ℂ}
    (hq : 1 < q) (hα : IsTemperedSatake α) (hconj : IsConjSelfDualSatake α) :
    0 < (localAsaiFactor m q α).re ∧ (localAsaiFactor m q α).im = 0 := by
  rcases isConjInvariantSatake_of_isTemperedSatake hα hconj with ⟨σ, hσ⟩
  obtain ⟨_, hqs_lt⟩ := rpow_neg_pos_and_lt_one hq zero_lt_one
  have hx₁ : |(-1 : ℝ) ^ m * q ^ (-1 : ℝ)| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hqs_lt
  have hx₂ : |(q ^ (-1 : ℝ)) ^ 2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg (q ^ (-1 : ℝ))]
  let ω₂ : {p : Fin m × Fin m // p ∈ offDiagPairs m} → ℂ := fun p ↦ α p.1.1 * α p.1.2
  have hω₂_norm : ∀ p, ‖ω₂ p‖ = 1 := fun p ↦ by simp only [ω₂, norm_mul, hα _, mul_one]
  have hω₂_conj : ∀ p, ω₂ (offDiagPerm σ p) = starRingEnd ℂ (ω₂ p) := fun p ↦ by
    change α (offDiagPermFun σ p).1.1 * α (offDiagPermFun σ p).1.2 =
      starRingEnd ℂ (α p.1.1 * α p.1.2)
    unfold offDiagPermFun
    split_ifs <;> simp only [map_mul, hσ p.1.1, hσ p.1.2]
    ring
  have hden : 0 < ((asaiEulerPoly (asaiSign m) α).eval ((q ^ (-1 : ℝ) : ℝ) : ℂ)).re ∧
      ((asaiEulerPoly (asaiSign m) α).eval ((q ^ (-1 : ℝ) : ℝ) : ℂ)).im = 0 := by
    rw [asaiEval_eq_eulerFactorDenom_mul, eulerFactorDenom_eq_ofReal_re σ hσ,
      eulerFactorDenom_eq_ofReal_re (offDiagPerm σ) hω₂_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_pos (re_eulerFactorDenom_pos hα σ hσ hx₁).1
      (re_eulerFactorDenom_pos hω₂_norm (offDiagPerm σ) hω₂_conj hx₂).1, rfl⟩
  exact inv_re_pos_and_im_zero hden.1 hden.2

/-- Nonvanishing of `localAsaiFactor m q α` for `1 < q` and tempered `α`. -/
theorem localAsaiFactor_ne_zero (m : ℕ) {q : ℝ} {α : Fin m → ℂ}
    (hq : 1 < q) (hα : IsTemperedSatake α) : localAsaiFactor m q α ≠ 0 := by
  obtain ⟨_, hqs_lt⟩ := rpow_neg_pos_and_lt_one hq zero_lt_one
  unfold localAsaiFactor
  refine inv_ne_zero ?_
  rw [asaiEval_eq_eulerFactorDenom_mul]
  refine mul_ne_zero (eulerFactorDenom_ne_zero hα ?_) (eulerFactorDenom_ne_zero
    (fun p ↦ by simp only [norm_mul, hα _, mul_one]) ?_)
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hqs_lt
  · rw [abs_pow]; nlinarith [abs_nonneg (q ^ (-1 : ℝ))]

private theorem rankinSelbergDenom_eq_eulerFactorDenom {m₁ m₀ : ℕ} (q s : ℝ)
    (α : Fin m₁ → ℂ) (β : Fin m₀ → ℂ) :
    rankinSelbergDenom q s α β =
      eulerFactorDenom (fun p : Fin m₁ × Fin m₀ ↦ α p.1 * β p.2) ((q ^ 2) ^ (-s)) := by
  unfold rankinSelbergDenom eulerFactorDenom
  rw [eval_rankinSelbergPoly_eq]
  exact (Fintype.prod_prod_type (fun p : Fin m₁ × Fin m₀ ↦
    1 - (α p.1 * β p.2) * (((q ^ 2) ^ (-s) : ℝ) : ℂ))).symm

private theorem rankinSelbergDenom_ne_zero {m₁ m₀ : ℕ} {q s : ℝ}
    {α : Fin m₁ → ℂ} {β : Fin m₀ → ℂ}
    (hq : 1 < q) (hs : 0 < s) (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    rankinSelbergDenom q s α β ≠ 0 := by
  have hqE : 1 < q ^ 2 := by nlinarith
  rw [rankinSelbergDenom_eq_eulerFactorDenom]
  exact eulerFactorDenom_ne_zero (fun p ↦ by simp only [norm_mul, hα p.1, hβ p.2, mul_one])
    (rpow_neg_pos_and_lt_one hqE hs).2

/-- Strict real positivity and zero imaginary part of `rankinSelbergDenom q s α β`. -/
theorem re_rankinSelbergDenom_pos {m₁ m₀ : ℕ} {q s : ℝ} {α : Fin m₁ → ℂ} {β : Fin m₀ → ℂ}
    (hq : 1 < q) (hs : 0 < s) (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β) :
    0 < (rankinSelbergDenom q s α β).re ∧ (rankinSelbergDenom q s α β).im = 0 := by
  rcases isConjInvariantSatake_of_isTemperedSatake hα hconjα with ⟨σ₁, hσ₁⟩
  rcases isConjInvariantSatake_of_isTemperedSatake hβ hconjβ with ⟨σ₀, hσ₀⟩
  have hqE : 1 < q ^ 2 := by nlinarith
  rw [rankinSelbergDenom_eq_eulerFactorDenom]
  exact re_eulerFactorDenom_pos (fun p ↦ by simp only [norm_mul, hα p.1, hβ p.2, mul_one])
    (Equiv.prodCongr σ₁ σ₀) (fun p ↦ by
      change α (σ₁ p.1) * β (σ₀ p.2) = starRingEnd ℂ (α p.1 * β p.2)
      rw [map_mul, hσ₁ p.1, hσ₀ p.2]) (rpow_neg_pos_and_lt_one hqE hs).2

/-- Strict positivity and real-valuedness of `centralRankinSelberg n q α β`. -/
theorem re_centralRankinSelberg_pos (n : ℕ) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hq : 1 < q) (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β) :
    0 < (centralRankinSelberg n q α β).re ∧ (centralRankinSelberg n q α β).im = 0 :=
  inv_re_pos_and_im_zero
    (re_rankinSelbergDenom_pos hq (by norm_num : (0 : ℝ) < 1 / 2) hα hconjα hβ hconjβ).1
    (re_rankinSelbergDenom_pos hq (by norm_num : (0 : ℝ) < 1 / 2) hα hconjα hβ hconjβ).2

/-- Nonvanishing of `centralRankinSelberg n q α β` for `1 < q` and tempered `α, β`. -/
theorem centralRankinSelberg_ne_zero (n : ℕ) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hq : 1 < q) (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    centralRankinSelberg n q α β ≠ 0 :=
  inv_ne_zero (rankinSelbergDenom_ne_zero hq (by norm_num : (0 : ℝ) < 1 / 2) hα hβ)

end LocalFactors

/-! ### 3. Local Normalizing L-Ratio Prefactor and Its Inverse -/

section NormalizingRatio

/-- Local normalizing `L`-ratio prefactor `L_v(1, As^{+-}) L_v(1, As^{-+}) / (Δ L_v(1/2))`. -/
@[expose] noncomputable def localNormalizingFactor (n : ℕ) (q : ℝ)
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) : ℂ :=
  (localAsaiFactor (n + 1) q α * localAsaiFactor n q β) /
    (unitaryGroupFactor n q * centralRankinSelberg n q α β)

/-- Strict nonvanishing of `localNormalizingFactor n q α β` for `1 < q` and tempered `α, β`. -/
theorem localNormalizingFactor_ne_zero (n : ℕ) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hq : 1 < q) (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    localNormalizingFactor n q α β ≠ 0 :=
  div_ne_zero
    (mul_ne_zero (localAsaiFactor_ne_zero (n + 1) hq hα) (localAsaiFactor_ne_zero n hq hβ))
    (mul_ne_zero (unitaryGroupFactor_ne_zero n hq) (centralRankinSelberg_ne_zero n hq hα hβ))

/-- Strict positivity and real-valuedness of `localNormalizingFactor n q α β`. -/
theorem re_localNormalizingFactor_pos (n : ℕ) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hq : 1 < q) (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β) :
    0 < (localNormalizingFactor n q α β).re ∧ (localNormalizingFactor n q α β).im = 0 := by
  obtain ⟨hpA1, hiA1⟩ := re_localAsaiFactor_pos (n + 1) hq hα hconjα
  obtain ⟨hpA0, hiA0⟩ := re_localAsaiFactor_pos n hq hβ hconjβ
  obtain ⟨hpU, hiU⟩ := re_unitaryGroupFactor_pos n hq
  obtain ⟨hpRS, hiRS⟩ := re_centralRankinSelberg_pos n hq hα hconjα hβ hconjβ
  unfold localNormalizingFactor
  rw [eq_ofReal_re_of_im_zero hiA1, eq_ofReal_re_of_im_zero hiA0, eq_ofReal_re_of_im_zero hiU,
    eq_ofReal_re_of_im_zero hiRS, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_pos (mul_pos hpA1 hpA0) (mul_pos hpU hpRS), rfl⟩

/-- Algebraic reciprocal formula for `(localNormalizingFactor n q α β)⁻¹`. -/
theorem inv_localNormalizingFactor_eq (n : ℕ) (q : ℝ) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) :
    (localNormalizingFactor n q α β)⁻¹ =
      (unitaryGroupFactor n q * centralRankinSelberg n q α β) /
        (localAsaiFactor (n + 1) q α * localAsaiFactor n q β) := by
  unfold localNormalizingFactor
  rw [inv_div]

/-- Strict positivity and real-valuedness of `(localNormalizingFactor n q α β)⁻¹`. -/
theorem re_inv_localNormalizingFactor_pos (n : ℕ) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hq : 1 < q) (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β) :
    0 < ((localNormalizingFactor n q α β)⁻¹).re ∧ ((localNormalizingFactor n q α β)⁻¹).im = 0 := by
  obtain ⟨hpL, hiL⟩ := re_localNormalizingFactor_pos n hq hα hconjα hβ hconjβ
  exact inv_re_pos_and_im_zero hpL hiL

end NormalizingRatio

/-! ### 4. Hermitian Sesquilinear Local Bessel Pairings and Multiplicity-One Criterion -/

section HermitianPairing

/-- Standard Hermitian inner product `∑ i, u i * conj (v i)` on `Fin d → ℂ`. -/
@[expose] def hermitianInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, u i * starRingEnd ℂ (v i)

/-- Conjugate-symmetry and positive self-pairing formula for `hermitianInner`. -/
theorem hermitianInner_conj_and_self {d : ℕ} (u v : Fin d → ℂ) :
    hermitianInner v u = starRingEnd ℂ (hermitianInner u v) ∧
      (hermitianInner u u).re = ∑ i : Fin d, ‖u i‖ ^ 2 ∧ (hermitianInner u u).im = 0 := by
  refine ⟨?_, ?_⟩
  · unfold hermitianInner
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by rw [map_mul, Complex.conj_conj, mul_comm])
  · have heq : hermitianInner u u = ((∑ i : Fin d, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      unfold hermitianInner
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])
    rw [heq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨rfl, rfl⟩

private theorem hermitianInner_smul_right {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    hermitianInner u (c • v) = starRingEnd ℂ c * hermitianInner u v := by
  unfold hermitianInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- Unitary group representation predicate on `Fin d → ℂ`. -/
@[expose] def IsUnitaryAction {H : Type*} [Group H] {d : ℕ}
    (ρ : H → (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) : Prop :=
  (∀ v : Fin d → ℂ, ρ 1 v = v) ∧
    (∀ (g h : H) (v : Fin d → ℂ), ρ (g * h) v = ρ g (ρ h v)) ∧
    (∀ (h : H) (u v : Fin d → ℂ), hermitianInner (ρ h u) (ρ h v) = hermitianInner u v)

private theorem hermitianInner_unitary_shift {H : Type*} [Group H] {d : ℕ}
    {ρ : H → (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)} (hρ : IsUnitaryAction ρ)
    (h₁ h₂ : H) (u v : Fin d → ℂ) :
    hermitianInner (ρ h₁ u) (ρ h₂ v) = hermitianInner (ρ (h₂⁻¹ * h₁) u) v := by
  rw [← hρ.2.2 h₂ (ρ (h₂⁻¹ * h₁) u) v, ← hρ.2.1 h₂ (h₂⁻¹ * h₁) u, mul_inv_cancel_left]

private theorem card_group_complex_ne_zero (H : Type*) [Group H] [Fintype H] :
    (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Submodule `Hom_H(W₁ ⊗ W₀, ℂ)` of `H`-invariant complex bilinear forms. -/
@[expose] def invariantBilinearSubmodule {H : Type*} {d₁ d₀ : ℕ}
    (ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) (ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ)) :
    Submodule ℂ ((Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ) →ₗ[ℂ] ℂ) :=
  ⟨⟨⟨{B | ∀ (h : H) (v₁ : Fin d₁ → ℂ) (w₀ : Fin d₀ → ℂ), B (ρ₁ h v₁) (ρ₀ h w₀) = B v₁ w₀},
    fun hB₁ hB₂ h v₁ w₀ ↦ by simp [hB₁ h v₁ w₀, hB₂ h v₁ w₀]⟩,
    fun _ _ _ ↦ by simp⟩,
    fun _ _ hB h v₁ w₀ ↦ by simp [hB h v₁ w₀]⟩

/-- Reynolds-averaged coordinate bilinear form on `(Fin d₁ → ℂ) × (Fin d₀ → ℂ)`. -/
@[expose] noncomputable def reynoldsCoordForm {H : Type*} [Fintype H] {d₁ d₀ : ℕ}
    (ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) (ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ))
    (i : Fin d₁) (j : Fin d₀) : (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ) →ₗ[ℂ] ℂ where
  toFun v₁ :=
    { toFun := fun w₀ ↦ (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (ρ₁ h v₁ i) * (ρ₀ h w₀ j)
      map_add' := fun _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (∑ h : H, ρ₁ h v₁ i * (c * ρ₀ h u j)) = c * ∑ h : H, ρ₁ h v₁ i * ρ₀ h u j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)]; ring }
  map_add' _ _ := LinearMap.ext (fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Pi.add_apply,
      add_mul, Finset.sum_add_distrib, mul_add])
  map_smul' c u := LinearMap.ext (fun w₀ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [show (∑ h : H, c * ρ₁ h u i * ρ₀ h w₀ j) = c * ∑ h : H, ρ₁ h u i * ρ₀ h w₀ j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)]; ring)

/-- Pointwise evaluation formula for `reynoldsCoordForm`. -/
@[scoped simp] theorem reynoldsCoordForm_apply {H : Type*} [Fintype H] {d₁ d₀ : ℕ}
    (ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) (ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ))
    (i : Fin d₁) (j : Fin d₀) (v₁ : Fin d₁ → ℂ) (w₀ : Fin d₀ → ℂ) :
    reynoldsCoordForm ρ₁ ρ₀ i j v₁ w₀ =
      (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (ρ₁ h v₁ i) * (ρ₀ h w₀ j) := rfl

/-- Raw local matrix-coefficient pairing with Haar volume scale `μ : ℝ`. -/
@[expose] noncomputable def rawLocalBessel {H : Type*} [Fintype H] {d₁ d₀ : ℕ}
    (ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) (ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ))
    (μ : ℝ) (v₁ v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ) : ℂ :=
  ((μ : ℂ) / (Fintype.card H : ℂ)) *
    ∑ h : H, hermitianInner (ρ₁ h v₁) v₁' * hermitianInner (ρ₀ h w₀) w₀'

/-- Liu-normalized local Bessel matrix-coefficient functional. -/
@[expose] noncomputable def normalizedLocalBessel {H : Type*} [Fintype H] {d₁ d₀ : ℕ}
    (n : ℕ) (q : ℝ) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) (μ : ℝ)
    (ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) (ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ))
    (v₁ v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ) : ℂ :=
  localNormalizingFactor n q α β * rawLocalBessel ρ₁ ρ₀ μ v₁ v₁' w₀ w₀'

/-- Left linearity of `normalizedLocalBessel` in `v₁`, packaged as a complex `LinearMap`. -/
@[expose] noncomputable def normalizedLocalBesselLinV1 {H : Type*} [Fintype H] {d₁ d₀ : ℕ}
    (n : ℕ) (q : ℝ) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) (μ : ℝ)
    (ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) (ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ))
    (v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ) : (Fin d₁ → ℂ) →ₗ[ℂ] ℂ where
  toFun v₁ := normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀'
  map_add' x y := by
    unfold normalizedLocalBessel rawLocalBessel hermitianInner
    have hadd : ∀ h : H, (∑ i : Fin d₁, (ρ₁ h x + ρ₁ h y) i * starRingEnd ℂ (v₁' i)) =
        (∑ i : Fin d₁, ρ₁ h x i * starRingEnd ℂ (v₁' i)) +
          ∑ i : Fin d₁, ρ₁ h y i * starRingEnd ℂ (v₁' i) := fun h ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ ↦ by simp [add_mul])
    simp only [map_add, hadd, add_mul, Finset.sum_add_distrib]; ring
  map_smul' c u := by
    unfold normalizedLocalBessel rawLocalBessel hermitianInner
    have hsmul : ∀ h : H, (∑ i : Fin d₁, (c • ρ₁ h u) i * starRingEnd ℂ (v₁' i)) =
        c * ∑ i : Fin d₁, ρ₁ h u i * starRingEnd ℂ (v₁' i) := fun h ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by simp [mul_assoc])
    simp only [map_smul, hsmul, RingHom.id_apply, smul_eq_mul]
    rw [show (∑ h : H, c * (∑ i : Fin d₁, ρ₁ h u i * starRingEnd ℂ (v₁' i)) *
        ∑ j : Fin d₀, ρ₀ h w₀ j * starRingEnd ℂ (w₀' j)) =
      c * ∑ h : H, (∑ i : Fin d₁, ρ₁ h u i * starRingEnd ℂ (v₁' i)) *
        ∑ j : Fin d₀, ρ₀ h w₀ j * starRingEnd ℂ (w₀' j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)]; ring

/-- Evaluation of `normalizedLocalBesselLinV1` agrees with `normalizedLocalBessel`. -/
@[scoped simp] theorem normalizedLocalBesselLinV1_apply {H : Type*} [Fintype H] {d₁ d₀ : ℕ}
    (n : ℕ) (q : ℝ) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) (μ : ℝ)
    (ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) (ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ))
    (v₁ v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ) :
    normalizedLocalBesselLinV1 n q α β μ ρ₁ ρ₀ v₁' w₀ w₀' v₁ =
      normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀' := rfl

/-- Conjugate-linearity of `normalizedLocalBessel` in `v₁'`. -/
theorem normalizedLocalBessel_smul_v1' {H : Type*} [Fintype H] {d₁ d₀ : ℕ}
    (n : ℕ) (q : ℝ) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) (μ : ℝ)
    (ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) (ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ))
    (c : ℂ) (v₁ v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ) :
    normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ (c • v₁') w₀ w₀' =
      starRingEnd ℂ c * normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀' := by
  unfold normalizedLocalBessel rawLocalBessel
  simp only [hermitianInner_smul_right]
  rw [show (∑ h : H, starRingEnd ℂ c * hermitianInner (ρ₁ h v₁) v₁' *
      hermitianInner (ρ₀ h w₀) w₀') =
    starRingEnd ℂ c * ∑ h : H, hermitianInner (ρ₁ h v₁) v₁' * hermitianInner (ρ₀ h w₀) w₀' by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)]; ring

/-- Equivariance of `normalizedLocalBessel` under Haar rescaling `μ ↦ c * μ`. -/
theorem normalizedLocalBessel_scale_measure {H : Type*} [Fintype H] {d₁ d₀ : ℕ}
    (n : ℕ) (q : ℝ) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) (μ : ℝ)
    (ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) (ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ))
    (c : ℝ) (v₁ v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ) :
    normalizedLocalBessel n q α β (c * μ) ρ₁ ρ₀ v₁ v₁' w₀ w₀' =
      (c : ℂ) * normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀' ∧
      (c ≠ 0 → (c : ℂ)⁻¹ * normalizedLocalBessel n q α β (c * μ) ρ₁ ρ₀ v₁ v₁' w₀ w₀' =
        normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀') := by
  have hsc : normalizedLocalBessel n q α β (c * μ) ρ₁ ρ₀ v₁ v₁' w₀ w₀' =
      (c : ℂ) * normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀' := by
    unfold normalizedLocalBessel rawLocalBessel; push_cast; ring
  exact ⟨hsc, fun hc ↦ by rw [hsc, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc)]⟩

private theorem vec_eq_sum_single {d : ℕ} (u : Fin d → ℂ) :
    u = ∑ i : Fin d, u i • Pi.single i (1 : ℂ) := by
  ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp [Pi.single_eq_same]
  · exact fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik.symm]
  · exact fun hk ↦ (hk (Finset.mem_univ k)).elim

private theorem complex_cauchy_schwarz_sum {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ k : ι, a k * starRingEnd ℂ (b k)‖ ^ 2 ≤ (∑ k : ι, ‖a k‖ ^ 2) * (∑ k : ι, ‖b k‖ ^ 2) := by
  let x : ι → ℝ := fun k ↦ ‖a k‖
  let y : ι → ℝ := fun k ↦ ‖b k‖
  have hlagr : 0 ≤ ∑ k : ι, ∑ j : ι, (x k * y j - x j * y k) ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hsub : ∀ k j : ι, (x k * y j - x j * y k) ^ 2 =
      (x k ^ 2) * (y j ^ 2) - 2 * ((x k * y k) * (x j * y j)) + (y k ^ 2) * (x j ^ 2) :=
    fun _ _ ↦ by ring
  simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at hlagr
  have htri : ‖∑ k : ι, a k * starRingEnd ℂ (b k)‖ ≤ ∑ k : ι, x k * y k :=
    (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun k _ ↦ by
      dsimp only [x, y]; rw [norm_mul, Complex.norm_conj]))
  nlinarith [norm_nonneg (∑ k : ι, a k * starRingEnd ℂ (b k))]

private theorem single_le_double_sum_sq {n₁ n₀ : ℕ} (f : Fin n₁ → Fin n₀ → ℂ)
    (i₀ : Fin n₁) (j₀ : Fin n₀) :
    ‖f i₀ j₀‖ ^ 2 ≤ ∑ i : Fin n₁, ∑ j : Fin n₀, ‖f i j‖ ^ 2 :=
  (Finset.single_le_sum (f := fun j ↦ ‖f i₀ j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j₀)).trans (Finset.single_le_sum
      (f := fun i ↦ ∑ j : Fin n₀, ‖f i j‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ i₀))

section UnitaryGroupTheory

variable {H : Type*} [Group H] [Fintype H] {d₁ d₀ : ℕ}
variable {ρ₁ : H → (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)} {ρ₀ : H → (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ)}

/-- Every `reynoldsCoordForm ρ₁ ρ₀ i j` is an `H`-invariant bilinear form. -/
theorem reynoldsCoordForm_mem_invariant (hρ₁ : IsUnitaryAction ρ₁) (hρ₀ : IsUnitaryAction ρ₀)
    (i : Fin d₁) (j : Fin d₀) :
    reynoldsCoordForm ρ₁ ρ₀ i j ∈ invariantBilinearSubmodule ρ₁ ρ₀ := by
  intro g v₁ w₀
  rw [reynoldsCoordForm_apply, reynoldsCoordForm_apply]
  congr 1
  simp_rw [show ∀ h : H,
      (ρ₁ h (ρ₁ g v₁) i) * (ρ₀ h (ρ₀ g w₀) j) = (ρ₁ (h * g) v₁ i) * (ρ₀ (h * g) w₀ j) from
    fun h ↦ by rw [← hρ₁.2.1 h g v₁, ← hρ₀.2.1 h g w₀]]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h ↦ (ρ₁ h v₁ i) * (ρ₀ h w₀ j))

/-- Every `H`-invariant bilinear form expands in the spanning family `reynoldsCoordForm`. -/
theorem eq_sum_reynoldsCoordForm_of_mem {B : (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ) →ₗ[ℂ] ℂ}
    (hB : B ∈ invariantBilinearSubmodule ρ₁ ρ₀) (v₁ : Fin d₁ → ℂ) (w₀ : Fin d₀ → ℂ) :
    B v₁ w₀ = ∑ i : Fin d₁, ∑ j : Fin d₀,
      B (Pi.single i 1) (Pi.single j 1) * reynoldsCoordForm ρ₁ ρ₀ i j v₁ w₀ := by
  have hterm : ∀ h : H, B v₁ w₀ = ∑ i : Fin d₁, ∑ j : Fin d₀,
      B (Pi.single i 1) (Pi.single j 1) * ((ρ₁ h v₁ i) * (ρ₀ h w₀ j)) := fun h ↦ by
    rw [← hB h v₁ w₀]
    conv_lhs => rw [vec_eq_sum_single (ρ₁ h v₁), vec_eq_sum_single (ρ₀ h w₀)]
    rw [map_sum B, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_smul B, LinearMap.smul_apply, smul_eq_mul, map_sum (B (Pi.single i 1)), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by rw [map_smul, smul_eq_mul]; ring)
  calc B v₁ w₀ = (Fintype.card H : ℂ)⁻¹ * ∑ _h : H, B v₁ w₀ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ (card_group_complex_ne_zero H)]
    _ = (Fintype.card H : ℂ)⁻¹ * ∑ h : H, ∑ i : Fin d₁, ∑ j : Fin d₀,
          B (Pi.single i 1) (Pi.single j 1) * ((ρ₁ h v₁ i) * (ρ₀ h w₀ j)) :=
        congr_arg ((Fintype.card H : ℂ)⁻¹ * ·) (Finset.sum_congr rfl (fun h _ ↦ hterm h))
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ ↦ ?_)
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ ↦ ?_)
        rw [reynoldsCoordForm_apply, ← Finset.mul_sum]; ring

/-- `invariantBilinearSubmodule ρ₁ ρ₀ ≠ ⊥` iff some `reynoldsCoordForm` is nonzero. -/
theorem invariantBilinear_ne_bot_iff (hρ₁ : IsUnitaryAction ρ₁) (hρ₀ : IsUnitaryAction ρ₀) :
    invariantBilinearSubmodule ρ₁ ρ₀ ≠ ⊥ ↔
      ∃ (i : Fin d₁) (j : Fin d₀), reynoldsCoordForm ρ₁ ρ₀ i j ≠ 0 := by
  refine ⟨fun hne ↦ ?_, fun ⟨i, j, hij⟩ hbot ↦ ?_⟩
  · by_contra hall; push Not at hall; apply hne; rw [Submodule.eq_bot_iff]; intro B hB
    refine LinearMap.ext (fun v₁ ↦ LinearMap.ext (fun w₀ ↦ ?_))
    rw [eq_sum_reynoldsCoordForm_of_mem hB v₁ w₀]
    exact Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (fun j _ ↦ by rw [hall i j]; simp))
  · have hmem := reynoldsCoordForm_mem_invariant hρ₁ hρ₀ i j
    rw [hbot, Submodule.mem_bot] at hmem; exact hij hmem

/-- Positive-semidefinite Gram-Reynolds factorization of `rawLocalBessel`. -/
theorem rawLocalBessel_eq_reynolds_gram (μ : ℝ)
    (hρ₁ : IsUnitaryAction ρ₁) (hρ₀ : IsUnitaryAction ρ₀)
    (v₁ v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ) :
    rawLocalBessel ρ₁ ρ₀ μ v₁ v₁' w₀ w₀' =
      (μ : ℂ) * ∑ i : Fin d₁, ∑ j : Fin d₀,
        reynoldsCoordForm ρ₁ ρ₀ i j v₁ w₀ *
          starRingEnd ℂ (reynoldsCoordForm ρ₁ ρ₀ i j v₁' w₀') := by
  have hcard : (Fintype.card H : ℂ) ≠ 0 := card_group_complex_ne_zero H
  have hconj_inv : starRingEnd ℂ ((Fintype.card H : ℂ)⁻¹) = (Fintype.card H : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_natCast]
  let F : (Fin d₁ × Fin d₀) → (H × H) → ℂ := fun p q ↦
    (ρ₁ q.1 v₁ p.1 * starRingEnd ℂ (ρ₁ q.2 v₁' p.1)) *
      (ρ₀ q.1 w₀ p.2 * starRingEnd ℂ (ρ₀ q.2 w₀' p.2))
  have hexp : (∑ i : Fin d₁, ∑ j : Fin d₀, reynoldsCoordForm ρ₁ ρ₀ i j v₁ w₀ *
        starRingEnd ℂ (reynoldsCoordForm ρ₁ ρ₀ i j v₁' w₀')) =
      ((Fintype.card H : ℂ)⁻¹ * (Fintype.card H : ℂ)⁻¹) *
        ∑ p : Fin d₁ × Fin d₀, ∑ q : H × H, F p q := by
    rw [← Fintype.sum_prod_type (fun p : Fin d₁ × Fin d₀ ↦ reynoldsCoordForm ρ₁ ρ₀ p.1 p.2 v₁ w₀ *
      starRingEnd ℂ (reynoldsCoordForm ρ₁ ρ₀ p.1 p.2 v₁' w₀')), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [reynoldsCoordForm_apply, reynoldsCoordForm_apply, map_mul, hconj_inv, map_sum,
      mul_mul_mul_comm, Fintype.sum_prod_type, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by
      dsimp only [F]; rw [map_mul]; ring))
  have hswap : (∑ p : Fin d₁ × Fin d₀, ∑ q : H × H, F p q) = ∑ h₁ : H, ∑ h₂ : H,
      hermitianInner (ρ₁ h₁ v₁) (ρ₁ h₂ v₁') * hermitianInner (ρ₀ h₁ w₀) (ρ₀ h₂ w₀') := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ ?_))
    rw [Fintype.sum_prod_type]; unfold hermitianInner; rw [Finset.sum_mul_sum]
  have hdouble : (∑ h₁ : H, ∑ h₂ : H,
      hermitianInner (ρ₁ h₁ v₁) (ρ₁ h₂ v₁') * hermitianInner (ρ₀ h₁ w₀) (ρ₀ h₂ w₀')) =
      (Fintype.card H : ℂ) *
        ∑ h : H, hermitianInner (ρ₁ h v₁) v₁' * hermitianInner (ρ₀ h w₀) w₀' := by
    rw [Finset.sum_comm]
    have hinner : ∀ h₂ : H, (∑ h₁ : H, hermitianInner (ρ₁ h₁ v₁) (ρ₁ h₂ v₁') *
        hermitianInner (ρ₀ h₁ w₀) (ρ₀ h₂ w₀')) =
        ∑ h : H, hermitianInner (ρ₁ h v₁) v₁' * hermitianInner (ρ₀ h w₀) w₀' := fun h₂ ↦ by
      simp_rw [hermitianInner_unitary_shift hρ₁ _ h₂, hermitianInner_unitary_shift hρ₀ _ h₂]
      rw [← Equiv.sum_comp (Equiv.mulLeft h₂)]; exact Finset.sum_congr rfl (fun _ _ ↦ by simp)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, hswap, hdouble]; unfold rawLocalBessel; field_simp [hcard]

section ImplicitMeasure

variable (n : ℕ) {q μ : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}

/-- Hermitian conjugate-symmetry of `normalizedLocalBessel`. -/
theorem normalizedLocalBessel_conj_symm (hq : 1 < q)
    (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β)
    (hρ₁ : IsUnitaryAction ρ₁) (hρ₀ : IsUnitaryAction ρ₀)
    (v₁ v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ) :
    normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁' v₁ w₀' w₀ =
      starRingEnd ℂ (normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀') := by
  have hconjL : starRingEnd ℂ (localNormalizingFactor n q α β) = localNormalizingFactor n q α β :=
    Complex.conj_eq_iff_im.mpr (re_localNormalizingFactor_pos n hq hα hconjα hβ hconjβ).2
  unfold normalizedLocalBessel
  rw [rawLocalBessel_eq_reynolds_gram μ hρ₁ hρ₀ v₁' v₁ w₀' w₀,
    rawLocalBessel_eq_reynolds_gram μ hρ₁ hρ₀ v₁ v₁' w₀ w₀',
    map_mul, map_mul, hconjL, Complex.conj_ofReal, map_sum]
  congr 2; refine Finset.sum_congr rfl (fun _ _ ↦ ?_); rw [map_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by rw [map_mul, Complex.conj_conj, mul_comm])

/-- Diagonal evaluation formula for `normalizedLocalBessel` as a sum of squared Reynolds norms. -/
theorem re_normalizedLocalBessel_diag_eq (hq : 1 < q)
    (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β)
    (hρ₁ : IsUnitaryAction ρ₁) (hρ₀ : IsUnitaryAction ρ₀)
    (v₁ : Fin d₁ → ℂ) (w₀ : Fin d₀ → ℂ) :
    (normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁ w₀ w₀).re =
      (localNormalizingFactor n q α β).re * μ *
        ∑ i : Fin d₁, ∑ j : Fin d₀, ‖reynoldsCoordForm ρ₁ ρ₀ i j v₁ w₀‖ ^ 2 ∧
      (normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁ w₀ w₀).im = 0 := by
  have heL := eq_ofReal_re_of_im_zero (re_localNormalizingFactor_pos n hq hα hconjα hβ hconjβ).2
  have heq : normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁ w₀ w₀ =
      (((localNormalizingFactor n q α β).re * μ *
        ∑ i : Fin d₁, ∑ j : Fin d₀, ‖reynoldsCoordForm ρ₁ ρ₀ i j v₁ w₀‖ ^ 2 : ℝ) : ℂ) := by
    unfold normalizedLocalBessel
    rw [rawLocalBessel_eq_reynolds_gram μ hρ₁ hρ₀ v₁ v₁ w₀ w₀, heL, Complex.ofReal_mul,
      Complex.ofReal_mul, mul_assoc]
    congr 2; rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl (fun _ _ ↦ ?_)
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])
  rw [heq, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨rfl, rfl⟩

/-- Cauchy-Schwarz inequality for `normalizedLocalBessel`. -/
theorem norm_sq_normalizedLocalBessel_le (hq : 1 < q) (hμ : 0 ≤ μ)
    (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β)
    (hρ₁ : IsUnitaryAction ρ₁) (hρ₀ : IsUnitaryAction ρ₀)
    (v₁ v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ) :
    ‖normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀'‖ ^ 2 ≤
      (normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁ w₀ w₀).re *
        (normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁' v₁' w₀' w₀').re := by
  obtain ⟨hpL, hiL⟩ := re_localNormalizingFactor_pos n hq hα hconjα hβ hconjβ
  rw [(re_normalizedLocalBessel_diag_eq n hq hα hconjα hβ hconjβ hρ₁ hρ₀ v₁ w₀).1,
    (re_normalizedLocalBessel_diag_eq n hq hα hconjα hβ hconjβ hρ₁ hρ₀ v₁' w₀').1]
  let a : Fin d₁ × Fin d₀ → ℂ := fun p ↦ reynoldsCoordForm ρ₁ ρ₀ p.1 p.2 v₁ w₀
  let b : Fin d₁ × Fin d₀ → ℂ := fun p ↦ reynoldsCoordForm ρ₁ ρ₀ p.1 p.2 v₁' w₀'
  have hval : normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀' =
      (((localNormalizingFactor n q α β).re * μ : ℝ) : ℂ) *
        ∑ p : Fin d₁ × Fin d₀, a p * starRingEnd ℂ (b p) := by
    unfold normalizedLocalBessel
    rw [rawLocalBessel_eq_reynolds_gram μ hρ₁ hρ₀ v₁ v₁' w₀ w₀',
      (Fintype.sum_prod_type (fun p : Fin d₁ × Fin d₀ ↦ a p * starRingEnd ℂ (b p))).symm,
      Complex.ofReal_mul]
    nth_rw 1 [eq_ofReal_re_of_im_zero hiL]; ring
  rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hpL.le hμ), mul_pow,
    (Fintype.sum_prod_type (fun p : Fin d₁ × Fin d₀ ↦ ‖a p‖ ^ 2)).symm,
    (Fintype.sum_prod_type (fun p : Fin d₁ × Fin d₀ ↦ ‖b p‖ ^ 2)).symm]
  linarith [mul_le_mul_of_nonneg_left (complex_cauchy_schwarz_sum a b)
    (sq_nonneg ((localNormalizingFactor n q α β).re * μ))]

end ImplicitMeasure

section FixedUnitVectors

variable (n : ℕ) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}

/-- Evaluation of `normalizedLocalBessel` on `H`-fixed unit vectors. -/
theorem normalizedLocalBessel_fixed_unit (μ : ℝ) {v₀ : Fin d₁ → ℂ} {w₀ : Fin d₀ → ℂ}
    (hv_fix : ∀ h : H, ρ₁ h v₀ = v₀) (hw_fix : ∀ h : H, ρ₀ h w₀ = w₀)
    (hv_norm : hermitianInner v₀ v₀ = 1) (hw_norm : hermitianInner w₀ w₀ = 1) :
    normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₀ v₀ w₀ w₀ =
      localNormalizingFactor n q α β * (μ : ℂ) := by
  unfold normalizedLocalBessel rawLocalBessel
  simp_rw [hv_fix, hw_fix, hv_norm, hw_norm, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [div_mul_cancel₀ _ (card_group_complex_ne_zero H)]

/-- Scaling `μ` by `((localNormalizingFactor n q α β)⁻¹).re` normalizes fixed unit pairings. -/
theorem normalizedLocalBessel_inv_scale_eq_one (hq : 1 < q)
    (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β)
    {v₀ : Fin d₁ → ℂ} {w₀ : Fin d₀ → ℂ}
    (hv_fix : ∀ h : H, ρ₁ h v₀ = v₀) (hw_fix : ∀ h : H, ρ₀ h w₀ = w₀)
    (hv_norm : hermitianInner v₀ v₀ = 1) (hw_norm : hermitianInner w₀ w₀ = 1) :
    normalizedLocalBessel n q α β ((localNormalizingFactor n q α β)⁻¹).re ρ₁ ρ₀ v₀ v₀ w₀ w₀ =
      1 := by
  rw [normalizedLocalBessel_fixed_unit n (((localNormalizingFactor n q α β)⁻¹).re)
    hv_fix hw_fix hv_norm hw_norm,
    (eq_ofReal_re_of_im_zero (re_inv_localNormalizingFactor_pos n hq hα hconjα hβ hconjβ).2).symm,
    mul_inv_cancel₀ (localNormalizingFactor_ne_zero n hq hα hβ)]

end FixedUnitVectors

variable (n : ℕ) {q μ : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}

/-- Local multiplicity-one factorization when `B₀` spans `invariantBilinearSubmodule ρ₁ ρ₀`. -/
theorem normalizedLocalBessel_of_span_singleton (hq : 1 < q) (hμ : 0 < μ)
    (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β)
    (hρ₁ : IsUnitaryAction ρ₁) (hρ₀ : IsUnitaryAction ρ₀)
    {B₀ : (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ) →ₗ[ℂ] ℂ}
    (hspan : Submodule.span ℂ {B₀} = invariantBilinearSubmodule ρ₁ ρ₀) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ (B₀ ≠ 0 → 0 < c₀) ∧
      ∀ (v₁ v₁' : Fin d₁ → ℂ) (w₀ w₀' : Fin d₀ → ℂ),
        normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁' w₀ w₀' =
          (c₀ : ℂ) * B₀ v₁ w₀ * starRingEnd ℂ (B₀ v₁' w₀') := by
  classical
  choose coeff hcoeff using fun (i : Fin d₁) (j : Fin d₀) ↦
    Submodule.mem_span_singleton.mp (hspan.symm ▸ reynoldsCoordForm_mem_invariant hρ₁ hρ₀ i j)
  obtain ⟨hpL, hiL⟩ := re_localNormalizingFactor_pos n hq hα hconjα hβ hconjβ
  let c₀ : ℝ := (localNormalizingFactor n q α β).re * μ *
    ∑ i : Fin d₁, ∑ j : Fin d₀, ‖coeff i j‖ ^ 2
  refine ⟨c₀, mul_nonneg (mul_nonneg hpL.le hμ.le)
    (Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))), fun hB0 ↦ ?_, ?_⟩
  · have hne_bot : invariantBilinearSubmodule ρ₁ ρ₀ ≠ ⊥ := by rw [← hspan]; simp [hB0]
    obtain ⟨i₀, j₀, hij₀⟩ := (invariantBilinear_ne_bot_iff hρ₁ hρ₀).mp hne_bot
    have hcij : coeff i₀ j₀ ≠ 0 := fun hc0 ↦ hij₀ (by rw [← hcoeff i₀ j₀, hc0, zero_smul])
    exact mul_pos (mul_pos hpL hμ) (lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hcij))
      (single_le_double_sum_sq coeff i₀ j₀))
  · intro v₁ v₁' w₀ w₀'
    unfold normalizedLocalBessel
    rw [rawLocalBessel_eq_reynolds_gram μ hρ₁ hρ₀ v₁ v₁' w₀ w₀', eq_ofReal_re_of_im_zero hiL]
    have hterm : ∀ (i : Fin d₁) (j : Fin d₀), reynoldsCoordForm ρ₁ ρ₀ i j v₁ w₀ *
        starRingEnd ℂ (reynoldsCoordForm ρ₁ ρ₀ i j v₁' w₀') =
        ((‖coeff i j‖ ^ 2 : ℝ) : ℂ) * (B₀ v₁ w₀ * starRingEnd ℂ (B₀ v₁' w₀')) := fun i j ↦ by
      rw [← hcoeff i j]; simp only [LinearMap.smul_apply, smul_eq_mul, map_mul]
      rw [show coeff i j * B₀ v₁ w₀ * (starRingEnd ℂ (coeff i j) * starRingEnd ℂ (B₀ v₁' w₀')) =
        (coeff i j * starRingEnd ℂ (coeff i j)) * (B₀ v₁ w₀ * starRingEnd ℂ (B₀ v₁' w₀')) by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Finset.sum_mul]; dsimp only [c₀]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum,
      show (∑ x : Fin d₁, ((∑ j : Fin d₀, ‖coeff x j‖ ^ 2 : ℝ) : ℂ)) =
        ∑ x : Fin d₁, ∑ j : Fin d₀, ((‖coeff x j‖ ^ 2 : ℝ) : ℂ) from
          Finset.sum_congr rfl (fun _ _ ↦ Complex.ofReal_sum _ _)]
    ring

/-- Strict Hermitian positivity criterion for `normalizedLocalBessel` via `Hom_H ≠ ⊥`. -/
theorem exists_pos_normalizedLocalBessel_iff (hq : 1 < q) (hμ : 0 < μ)
    (hα : IsTemperedSatake α) (hconjα : IsConjSelfDualSatake α)
    (hβ : IsTemperedSatake β) (hconjβ : IsConjSelfDualSatake β)
    (hρ₁ : IsUnitaryAction ρ₁) (hρ₀ : IsUnitaryAction ρ₀) :
    (∃ (v₁ : Fin d₁ → ℂ) (w₀ : Fin d₀ → ℂ),
      0 < (normalizedLocalBessel n q α β μ ρ₁ ρ₀ v₁ v₁ w₀ w₀).re) ↔
      invariantBilinearSubmodule ρ₁ ρ₀ ≠ ⊥ := by
  obtain ⟨hpL, _⟩ := re_localNormalizingFactor_pos n hq hα hconjα hβ hconjβ
  rw [invariantBilinear_ne_bot_iff hρ₁ hρ₀]
  refine ⟨fun ⟨v₁, w₀, hpos⟩ ↦ ?_, fun ⟨i₀, j₀, hij₀⟩ ↦ ?_⟩
  · rw [(re_normalizedLocalBessel_diag_eq n hq hα hconjα hβ hconjβ hρ₁ hρ₀ v₁ w₀).1] at hpos
    by_contra hall; push Not at hall
    have hsum0 : (∑ i : Fin d₁, ∑ j : Fin d₀, ‖reynoldsCoordForm ρ₁ ρ₀ i j v₁ w₀‖ ^ 2) = 0 :=
      Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (fun j _ ↦ by rw [hall i j]; simp))
    rw [hsum0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  · have hex_v : ∃ (v₁ : Fin d₁ → ℂ) (w₀ : Fin d₀ → ℂ),
        reynoldsCoordForm ρ₁ ρ₀ i₀ j₀ v₁ w₀ ≠ 0 := by
      by_contra hzero; push Not at hzero
      exact hij₀ (LinearMap.ext (fun v₁ ↦ LinearMap.ext (fun w₀ ↦ hzero v₁ w₀)))
    rcases hex_v with ⟨v₁, w₀, hvw⟩; refine ⟨v₁, w₀, ?_⟩
    rw [(re_normalizedLocalBessel_diag_eq n hq hα hconjα hβ hconjβ hρ₁ hρ₀ v₁ w₀).1]
    exact mul_pos (mul_pos hpL hμ) (lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hvw))
      (single_le_double_sum_sq (fun i j ↦ reynoldsCoordForm ρ₁ ρ₀ i j v₁ w₀) i₀ j₀))

end UnitaryGroupTheory

end HermitianPairing

/-! ### 5. Closed Multi-Rank Ground Realizations at Ranks 1, 2, and 3 -/

section MultiRankRealizations

private theorem mk_tempered_conj {m : ℕ} {α : Fin m → ℂ} (σ : Equiv.Perm (Fin m))
    (h : ∀ i : Fin m, ‖α i‖ = 1 ∧ α (σ i) = (α i)⁻¹) :
    IsTemperedSatake α ∧ IsConjSelfDualSatake α :=
  ⟨fun i ↦ (h i).1, σ, fun i ↦ (h i).2⟩

/-- Rank-`1` and rank-`2` tempered conjugate-self-dual Satake parameters `![I, -I]` on `Fin 2`. -/
@[expose] def rankOneAlpha : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Rank-`2` tempered conjugate-self-dual Satake parameters `![1, -1, 1]` on `Fin 3`. -/
@[expose] def rankTwoAlpha : Fin 3 → ℂ := ![1, -1, 1]

/-- Rank-`3` tempered conjugate-self-dual Satake parameters `![I, -I, 1, -1]` on `Fin 4`. -/
@[expose] def rankThreeAlpha : Fin 4 → ℂ := ![Complex.I, -Complex.I, 1, -1]

/-- Rank-`3` tempered conjugate-self-dual Satake parameters `![I, 1, -I]` on `Fin 3`. -/
@[expose] def rankThreeBeta : Fin 3 → ℂ := ![Complex.I, 1, -Complex.I]

/-- `rankOneAlpha` is tempered and conjugate-self-dual on `Fin 2`. -/
theorem isTempered_and_conj_rankOneAlpha :
    IsTemperedSatake rankOneAlpha ∧ IsConjSelfDualSatake rankOneAlpha :=
  mk_tempered_conj (Equiv.swap 0 1) (fun i ↦ by fin_cases i <;> simp [rankOneAlpha])

/-- `rankTwoAlpha` is tempered and conjugate-self-dual on `Fin 3`. -/
theorem isTempered_and_conj_rankTwoAlpha :
    IsTemperedSatake rankTwoAlpha ∧ IsConjSelfDualSatake rankTwoAlpha :=
  mk_tempered_conj (Equiv.refl (Fin 3)) (fun i ↦ by fin_cases i <;> simp [rankTwoAlpha])

/-- `rankThreeAlpha` is tempered and conjugate-self-dual on `Fin 4`. -/
theorem isTempered_and_conj_rankThreeAlpha :
    IsTemperedSatake rankThreeAlpha ∧ IsConjSelfDualSatake rankThreeAlpha :=
  mk_tempered_conj (Equiv.swap 0 1)
    (fun i ↦ by fin_cases i <;> simp [rankThreeAlpha, Equiv.swap_apply_of_ne_of_ne])

/-- `rankThreeBeta` is tempered and conjugate-self-dual on `Fin 3`. -/
theorem isTempered_and_conj_rankThreeBeta :
    IsTemperedSatake rankThreeBeta ∧ IsConjSelfDualSatake rankThreeBeta :=
  mk_tempered_conj (Equiv.swap 0 2)
    (fun i ↦ by fin_cases i <;> simp [rankThreeBeta, Equiv.swap_apply_of_ne_of_ne])

/-- Closed unitary group factor `Δ_{U_2}` at rank `n = 1` and `q = 2`. -/
@[expose] noncomputable def rankOneDeltaVal : ℂ := unitaryGroupFactor 1 2

/-- Closed unitary group factor `Δ_{U_3}` at rank `n = 2` and `q = 2`. -/
@[expose] noncomputable def rankTwoDeltaVal : ℂ := unitaryGroupFactor 2 2

/-- Closed unitary group factor `Δ_{U_4}` at rank `n = 3` and `q = 2`. -/
@[expose] noncomputable def rankThreeDeltaVal : ℂ := unitaryGroupFactor 3 2

private theorem two_rpow_neg_nat (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = ((2 : ℝ) ^ k)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- Exact rational evaluation `rankOneDeltaVal = 8 / 9`. -/
@[scoped simp] theorem rankOneDeltaVal_eq : rankOneDeltaVal = 8 / 9 := by
  unfold rankOneDeltaVal unitaryGroupFactor
  rw [Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, two_rpow_neg_nat]
  norm_num

/-- Exact rational evaluation `rankTwoDeltaVal = 64 / 81`. -/
@[scoped simp] theorem rankTwoDeltaVal_eq : rankTwoDeltaVal = 64 / 81 := by
  unfold rankTwoDeltaVal; rw [unitaryGroupFactor_succ 1 2]
  change rankOneDeltaVal * (1 - (-1 : ℂ) ^ 3 * (((2 : ℝ) ^ (-((3 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹ = 64 / 81
  rw [rankOneDeltaVal_eq, two_rpow_neg_nat]; norm_num

/-- Exact rational evaluation `rankThreeDeltaVal = 1024 / 1215`. -/
@[scoped simp] theorem rankThreeDeltaVal_eq : rankThreeDeltaVal = 1024 / 1215 := by
  unfold rankThreeDeltaVal; rw [unitaryGroupFactor_succ 2 2]
  change rankTwoDeltaVal * (1 - (-1 : ℂ) ^ 4 * (((2 : ℝ) ^ (-((4 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹ =
    1024 / 1215
  rw [rankTwoDeltaVal_eq, two_rpow_neg_nat]; norm_num

/-- Closed rank-`1` Asai factor `L_v(1, Π₁, As^{+-})` for `rankOneAlpha` at `q = 2`. -/
@[expose] noncomputable def rankOneAsaiVal : ℂ := localAsaiFactor 2 2 rankOneAlpha

/-- Closed rank-`2` normalizing ratio for `(rankTwoAlpha, rankOneAlpha)` at `q = 2`. -/
@[expose] noncomputable def rankTwoNormalizingVal : ℂ :=
  localNormalizingFactor 2 2 rankTwoAlpha rankOneAlpha

/-- Closed rank-`3` normalizing ratio for `(rankThreeAlpha, rankThreeBeta)` at `q = 2`. -/
@[expose] noncomputable def rankThreeNormalizingVal : ℂ :=
  localNormalizingFactor 3 2 rankThreeAlpha rankThreeBeta

private theorem complex_I_pair_eq (x : ℂ) :
    (1 - Complex.I * x) * (1 + Complex.I * x) = 1 + x ^ 2 := by
  rw [show (1 - Complex.I * x) * (1 + Complex.I * x) = 1 - Complex.I ^ 2 * x ^ 2 by ring,
    Complex.I_sq]; ring

private theorem complex_I_sq_simp (x : ℂ) :
    1 - Complex.I * -Complex.I * x = 1 - x := by
  rw [show 1 - Complex.I * -Complex.I * x = 1 + Complex.I ^ 2 * x by ring, Complex.I_sq]; ring

/-- Exact rational evaluation `rankOneAsaiVal = 16 / 15` at rank `n = 1`, `q = 2`. -/
@[scoped simp] theorem rankOneAsaiVal_eq : rankOneAsaiVal = 16 / 15 := by
  unfold rankOneAsaiVal localAsaiFactor
  rw [eval_asaiEulerPoly_eq, Fin.prod_univ_two, offDiagPairs_two, Finset.prod_singleton,
    Real.rpow_neg_one]
  simp only [asaiSign, rankOneAlpha, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  have h1 : (1 - (-1 : ℂ) ^ 2 * Complex.I * (2 : ℂ)⁻¹) *
      (1 - (-1 : ℂ) ^ 2 * -Complex.I * (2 : ℂ)⁻¹) = 5 / 4 := by
    rw [show (1 - (-1 : ℂ) ^ 2 * Complex.I * (2 : ℂ)⁻¹) *
        (1 - (-1 : ℂ) ^ 2 * -Complex.I * (2 : ℂ)⁻¹) =
      (1 - Complex.I * (2 : ℂ)⁻¹) * (1 + Complex.I * (2 : ℂ)⁻¹) by ring, complex_I_pair_eq]
    norm_num
  have h2 : (1 - Complex.I * -Complex.I * ((2 : ℂ)⁻¹) ^ 2) = 3 / 4 := by
    rw [complex_I_sq_simp]; norm_num
  rw [h1, h2]; norm_num

/-- Exact integer evaluation `rankTwoNormalizingVal = 2` at rank `n = 2`, `q = 2`. -/
@[scoped simp] theorem rankTwoNormalizingVal_eq : rankTwoNormalizingVal = 2 := by
  unfold rankTwoNormalizingVal localNormalizingFactor
  have ha1 : localAsaiFactor 3 2 rankTwoAlpha = 512 / 675 := by
    unfold localAsaiFactor
    rw [eval_asaiEulerPoly_eq, Real.rpow_neg_one, Fin.prod_univ_three, offDiagPairs_three,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      show rankTwoAlpha 0 = 1 from rfl, show rankTwoAlpha 1 = -1 from rfl,
      show rankTwoAlpha 2 = 1 from rfl]
    simp only [asaiSign]; push_cast; norm_num
  have hrs : centralRankinSelberg 2 2 rankTwoAlpha rankOneAlpha = 64 / 125 := by
    unfold centralRankinSelberg rankinSelbergDenom
    rw [sq_rpow_neg_half (by norm_num), eval_rankinSelbergPoly_eq, Fin.prod_univ_three]
    simp only [Fin.prod_univ_two]
    rw [show rankTwoAlpha 0 = 1 from rfl, show rankTwoAlpha 1 = -1 from rfl,
      show rankTwoAlpha 2 = 1 from rfl, show rankOneAlpha 0 = Complex.I from rfl,
      show rankOneAlpha 1 = -Complex.I from rfl]
    push_cast
    have hpair (s : ℂ) (hs : s ^ 2 = 1) :
        (1 - s * Complex.I * (2 : ℂ)⁻¹) * (1 - s * -Complex.I * (2 : ℂ)⁻¹) = 5 / 4 := by
      rw [show (1 - s * Complex.I * (2 : ℂ)⁻¹) * (1 - s * -Complex.I * (2 : ℂ)⁻¹) =
        1 - s ^ 2 * Complex.I ^ 2 * ((2 : ℂ)⁻¹) ^ 2 by ring, hs, Complex.I_sq]; norm_num
    rw [hpair 1 (by norm_num), hpair (-1) (by norm_num)]; norm_num
  rw [show unitaryGroupFactor 2 2 = 64 / 81 from rankTwoDeltaVal_eq, ha1,
    show localAsaiFactor 2 2 rankOneAlpha = 16 / 15 from rankOneAsaiVal_eq, hrs]; norm_num

/-- Exact rational evaluation `rankThreeNormalizingVal = 3240 / 4913` at rank `n = 3`, `q = 2`. -/
@[scoped simp] theorem rankThreeNormalizingVal_eq : rankThreeNormalizingVal = 3240 / 4913 := by
  unfold rankThreeNormalizingVal localNormalizingFactor
  have hhalf : (1 - Complex.I * (2 : ℂ)⁻¹) * (1 + Complex.I * (2 : ℂ)⁻¹) = 5 / 4 := by
    rw [complex_I_pair_eq]; norm_num
  have hqtr : (1 - Complex.I * ((2 : ℂ)⁻¹) ^ 2) * (1 + Complex.I * ((2 : ℂ)⁻¹) ^ 2) = 17 / 16 := by
    rw [complex_I_pair_eq]; norm_num
  have ha1 : localAsaiFactor 4 2 rankThreeAlpha = 65536 / 65025 := by
    unfold localAsaiFactor
    rw [eval_asaiEulerPoly_eq, Real.rpow_neg_one, Fin.prod_univ_four, offDiagPairs_four,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      show rankThreeAlpha 0 = Complex.I from rfl, show rankThreeAlpha 1 = -Complex.I from rfl,
      show rankThreeAlpha 2 = 1 from rfl, show rankThreeAlpha 3 = -1 from rfl]
    simp only [asaiSign]; push_cast
    rw [show ((-1 : ℂ) ^ 4) = 1 by norm_num]
    rw [show (1 - 1 * Complex.I * (2 : ℂ)⁻¹) * (1 - 1 * -Complex.I * (2 : ℂ)⁻¹) *
        (1 - 1 * 1 * (2 : ℂ)⁻¹) * (1 - 1 * -1 * (2 : ℂ)⁻¹) =
      ((1 - Complex.I * (2 : ℂ)⁻¹) * (1 + Complex.I * (2 : ℂ)⁻¹)) *
        ((1 - (2 : ℂ)⁻¹) * (1 + (2 : ℂ)⁻¹)) by ring, hhalf]
    rw [show (1 - Complex.I * -Complex.I * ((2 : ℂ)⁻¹) ^ 2) *
        ((1 - Complex.I * 1 * ((2 : ℂ)⁻¹) ^ 2) * ((1 - Complex.I * -1 * ((2 : ℂ)⁻¹) ^ 2) *
        ((1 - -Complex.I * 1 * ((2 : ℂ)⁻¹) ^ 2) * ((1 - -Complex.I * -1 * ((2 : ℂ)⁻¹) ^ 2) *
        (1 - 1 * -1 * ((2 : ℂ)⁻¹) ^ 2))))) =
      (1 - Complex.I * -Complex.I * ((2 : ℂ)⁻¹) ^ 2) *
        ((1 - Complex.I * ((2 : ℂ)⁻¹) ^ 2) * (1 + Complex.I * ((2 : ℂ)⁻¹) ^ 2)) ^ 2 *
        (1 + ((2 : ℂ)⁻¹) ^ 2) by ring, complex_I_sq_simp, hqtr]
    norm_num
  have ha0 : localAsaiFactor 3 2 rankThreeBeta = 512 / 765 := by
    unfold localAsaiFactor
    rw [eval_asaiEulerPoly_eq, Real.rpow_neg_one, Fin.prod_univ_three, offDiagPairs_three,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      show rankThreeBeta 0 = Complex.I from rfl, show rankThreeBeta 1 = 1 from rfl,
      show rankThreeBeta 2 = -Complex.I from rfl]
    simp only [asaiSign]; push_cast
    rw [show ((-1 : ℂ) ^ 3) = -1 by norm_num]
    rw [show (1 - -1 * Complex.I * (2 : ℂ)⁻¹) * (1 - -1 * 1 * (2 : ℂ)⁻¹) *
        (1 - -1 * -Complex.I * (2 : ℂ)⁻¹) =
      ((1 - Complex.I * (2 : ℂ)⁻¹) * (1 + Complex.I * (2 : ℂ)⁻¹)) * (1 + (2 : ℂ)⁻¹) by ring,
      hhalf]
    rw [show (1 - Complex.I * 1 * ((2 : ℂ)⁻¹) ^ 2) * ((1 - Complex.I * -Complex.I *
        ((2 : ℂ)⁻¹) ^ 2) * (1 - 1 * -Complex.I * ((2 : ℂ)⁻¹) ^ 2)) =
      ((1 - Complex.I * ((2 : ℂ)⁻¹) ^ 2) * (1 + Complex.I * ((2 : ℂ)⁻¹) ^ 2)) *
        (1 - Complex.I * -Complex.I * ((2 : ℂ)⁻¹) ^ 2) by ring, hqtr, complex_I_sq_simp]
    norm_num
  have hrs : centralRankinSelberg 3 2 rankThreeAlpha rankThreeBeta = 4096 / 3375 := by
    unfold centralRankinSelberg rankinSelbergDenom
    rw [sq_rpow_neg_half (by norm_num), eval_rankinSelbergPoly_eq, Fin.prod_univ_four]
    simp only [Fin.prod_univ_three]
    rw [show rankThreeAlpha 0 = Complex.I from rfl, show rankThreeAlpha 1 = -Complex.I from rfl,
      show rankThreeAlpha 2 = 1 from rfl, show rankThreeAlpha 3 = -1 from rfl,
      show rankThreeBeta 0 = Complex.I from rfl, show rankThreeBeta 1 = 1 from rfl,
      show rankThreeBeta 2 = -Complex.I from rfl]
    push_cast
    rw [show ((1 - Complex.I * Complex.I * (2 : ℂ)⁻¹) * (1 - Complex.I * 1 * (2 : ℂ)⁻¹) *
        (1 - Complex.I * -Complex.I * (2 : ℂ)⁻¹)) *
        ((1 - -Complex.I * Complex.I * (2 : ℂ)⁻¹) * (1 - -Complex.I * 1 * (2 : ℂ)⁻¹) *
        (1 - -Complex.I * -Complex.I * (2 : ℂ)⁻¹)) *
        ((1 - 1 * Complex.I * (2 : ℂ)⁻¹) * (1 - 1 * 1 * (2 : ℂ)⁻¹) *
        (1 - 1 * -Complex.I * (2 : ℂ)⁻¹)) *
        ((1 - -1 * Complex.I * (2 : ℂ)⁻¹) * (1 - -1 * 1 * (2 : ℂ)⁻¹) *
        (1 - -1 * -Complex.I * (2 : ℂ)⁻¹)) =
      (1 - Complex.I ^ 2 * (2 : ℂ)⁻¹) ^ 2 * (1 - Complex.I * -Complex.I * (2 : ℂ)⁻¹) ^ 2 *
        ((1 - Complex.I * (2 : ℂ)⁻¹) * (1 + Complex.I * (2 : ℂ)⁻¹)) ^ 3 *
        ((1 - (2 : ℂ)⁻¹) * (1 + (2 : ℂ)⁻¹)) by ring,
      Complex.I_sq, complex_I_sq_simp, hhalf]
    norm_num
  rw [show unitaryGroupFactor 3 2 = 1024 / 1215 from rankThreeDeltaVal_eq, ha1, ha0, hrs]
  norm_num

/-- Coordinate-permutation unitary action of `Equiv.Perm (Fin d)` on `Fin d → ℂ`. -/
@[expose] def permCoordAction (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  ⟨⟨fun v i ↦ v (σ.symm i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- `permCoordAction d` is a unitary group representation for every `d : ℕ`. -/
theorem isUnitaryAction_permCoordAction (d : ℕ) : IsUnitaryAction (permCoordAction d) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun h u v ↦
    Equiv.sum_comp h.symm (fun i ↦ u i * starRingEnd ℂ (v i))⟩

/-- Ground unit test vector `![1, 0]` in `Fin 2 → ℂ`. -/
@[expose] def groundTestVec : Fin 2 → ℂ := ![1, 0]

/-- Unit norm identity `hermitianInner groundTestVec groundTestVec = 1`. -/
@[scoped simp] theorem hermitianInner_groundTestVec_self :
    hermitianInner groundTestVec groundTestVec = 1 := by
  unfold hermitianInner groundTestVec; rw [Fin.sum_univ_two]; simp

/-- Ground normalized local Bessel pairing at rank `n = 2`, `q = 2`, `μ = 1` on `groundTestVec`. -/
@[expose] noncomputable def rankTwoPairingVal : ℂ :=
  normalizedLocalBessel 2 2 rankTwoAlpha rankOneAlpha 1 (permCoordAction 2) (permCoordAction 2)
    groundTestVec groundTestVec groundTestVec groundTestVec

/-- Closed evaluation `rankTwoPairingVal = 1` on `Fin 2 → ℂ`. -/
@[scoped simp] theorem rankTwoPairingVal_eq : rankTwoPairingVal = 1 := by
  unfold rankTwoPairingVal normalizedLocalBessel
  change rankTwoNormalizingVal * rawLocalBessel (permCoordAction 2) (permCoordAction 2) 1
    groundTestVec groundTestVec groundTestVec groundTestVec = 1
  rw [rankTwoNormalizingVal_eq]; unfold rawLocalBessel
  rw [show Fintype.card (Equiv.Perm (Fin 2)) = 2 by decide,
    show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    show permCoordAction 2 1 groundTestVec = groundTestVec from rfl,
    hermitianInner_groundTestVec_self]
  have hswap : hermitianInner (permCoordAction 2 (Equiv.swap 0 1) groundTestVec) groundTestVec =
      0 := by unfold hermitianInner permCoordAction groundTestVec; rw [Fin.sum_univ_two]; simp
  rw [hswap]; norm_num

end MultiRankRealizations

/-! ### 6. Sharpness Examples: Conjugate-Duality Separation, Poles, Vanishing, and Drift -/

section SharpnessExamples

/-- Non-tempered Arthur-type Satake family `![q^{1/2}, q^{-1/2}, 1]` on `U_3`. -/
@[expose] noncomputable def nonTemperedAlpha (q : ℝ) : Fin 3 → ℂ :=
  ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), 1]

/-- Non-tempered Satake family `![q^{1/2}, q^{-1/2}]` on `U_2`. -/
@[expose] noncomputable def nonTemperedPoleBeta (q : ℝ) : Fin 2 → ℂ :=
  ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]

/-- Real Satake tuple `![2, 1]` that is conjugation-invariant without being conjugate-self-dual. -/
@[expose] def nonSelfDualRealTuple : Fin 2 → ℂ := ![2, 1]

/-- Leading modulus `‖nonTemperedAlpha q 0‖ = q ^ (1 / 2)` and failure of temperedness (`1 < q`). -/
theorem norm_nonTemperedAlpha_zero {q : ℝ} (hq : 0 < q) :
    ‖nonTemperedAlpha q 0‖ = q ^ (1 / 2 : ℝ) ∧
      (1 < q → ¬ IsTemperedSatake (nonTemperedAlpha q)) := by
  have hn : ‖nonTemperedAlpha q 0‖ = q ^ (1 / 2 : ℝ) := by
    simp only [nonTemperedAlpha, Matrix.cons_val_zero, Complex.norm_real]
    exact Real.norm_of_nonneg (Real.rpow_pos_of_pos hq _).le
  refine ⟨hn, fun hq1 htemp ↦ ?_⟩
  have h0 := htemp 0; rw [hn] at h0
  linarith [Real.one_lt_rpow hq1 (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Pole breakdown for `|α 0| = |β 0| = q^{1/2}`: `rankinSelbergDenom = 0` at `s = 1 / 2`. -/
theorem nonTemperedPole_breakdown {q : ℝ} (hq : 0 < q) :
    ‖nonTemperedPoleBeta q 0‖ = q ^ (1 / 2 : ℝ) ∧
      rankinSelbergDenom q (1 / 2) (nonTemperedAlpha q) (nonTemperedPoleBeta q) = 0 := by
  refine ⟨by
    simp only [nonTemperedPoleBeta, Matrix.cons_val_zero, Complex.norm_real]
    exact Real.norm_of_nonneg (Real.rpow_pos_of_pos hq _).le, ?_⟩
  unfold rankinSelbergDenom
  rw [sq_rpow_neg_half hq, eval_rankinSelbergPoly_eq, Fin.prod_univ_three, Fin.prod_univ_two]
  have hadd : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hzero : 1 - (nonTemperedAlpha q 0) * (nonTemperedPoleBeta q 0) * ((q⁻¹ : ℝ) : ℂ) = 0 := by
    simp only [nonTemperedAlpha, nonTemperedPoleBeta, Matrix.cons_val_zero]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hq, hadd,
      Real.rpow_one, mul_inv_cancel₀ hq.ne', Complex.ofReal_one, sub_self]
  rw [hzero, zero_mul, zero_mul, zero_mul]

/-- Off the tempered locus, `nonSelfDualRealTuple` separates conjugation-invariance from
conjugate-self-duality. -/
theorem conjInvariant_not_conjSelfDual_realTuple :
    IsConjInvariantSatake nonSelfDualRealTuple ∧ ¬ IsConjSelfDualSatake nonSelfDualRealTuple := by
  refine ⟨⟨Equiv.refl (Fin 2), fun i ↦ ?_⟩, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · fin_cases i
    · change (2 : ℂ) = starRingEnd ℂ 2; exact (Complex.conj_natCast 2).symm
    · simp [nonSelfDualRealTuple]
  · have h0 := hσ 0; revert h0; generalize σ 0 = j
    fin_cases j <;> norm_num [nonSelfDualRealTuple]

/-- The non-tempered hyperbolic pair `nonTemperedPoleBeta q` is still conjugate-self-dual for
`0 < q`. -/
theorem isConjSelfDual_nonTemperedPoleBeta {q : ℝ} (hq : 0 < q) :
    IsConjSelfDualSatake (nonTemperedPoleBeta q) := by
  refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
  fin_cases i
  · change nonTemperedPoleBeta q 1 = (nonTemperedPoleBeta q 0)⁻¹
    simp only [nonTemperedPoleBeta, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.rpow_neg hq.le, Complex.ofReal_inv]
  · change nonTemperedPoleBeta q 0 = (nonTemperedPoleBeta q 1)⁻¹
    simp only [nonTemperedPoleBeta, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.rpow_neg hq.le, Complex.ofReal_inv, inv_inv]

/-- Signed coordinate action of `Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)` on `Fin 2 → ℂ`. -/
@[expose] def signedKleinAction (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :
    (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v i := ((Equiv.Perm.sign g.2 : ℤ) : ℂ) * v (g.1.symm i)
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Unsigned coordinate action of `Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)` via the first factor. -/
@[expose] def unsignedKleinAction (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :
    (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := permCoordAction 2 g.1

/-- `signedKleinAction` and `unsignedKleinAction` are unitary representations on `Fin 2 → ℂ`. -/
theorem isUnitaryAction_klein_pair :
    IsUnitaryAction signedKleinAction ∧ IsUnitaryAction unsignedKleinAction := by
  refine ⟨⟨fun v ↦ ?_, fun g h v ↦ ?_, fun h u v ↦ ?_⟩,
    ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun h u v ↦ (isUnitaryAction_permCoordAction 2).2.2 h.1 u v⟩⟩
  · ext i; change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : ℂ) * v i = v i; simp
  · ext i
    change ((Equiv.Perm.sign (g.2 * h.2) : ℤ) : ℂ) * v (h.1.symm (g.1.symm i)) =
      ((Equiv.Perm.sign g.2 : ℤ) : ℂ) *
        (((Equiv.Perm.sign h.2 : ℤ) : ℂ) * v (h.1.symm (g.1.symm i)))
    rw [map_mul, Units.val_mul, Int.cast_mul]; ring
  · unfold hermitianInner signedKleinAction
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_intCast]
    have hsq : (((Equiv.Perm.sign h.2 : ℤ) : ℂ) * ((Equiv.Perm.sign h.2 : ℤ) : ℂ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign h.2) with hs | hs <;> (rw [hs]; norm_num)
    simp_rw [show ∀ i : Fin 2, ((Equiv.Perm.sign h.2 : ℤ) : ℂ) * u (h.1.symm i) *
        (((Equiv.Perm.sign h.2 : ℤ) : ℂ) * starRingEnd ℂ (v (h.1.symm i))) =
        u (h.1.symm i) * starRingEnd ℂ (v (h.1.symm i)) from fun i ↦ by
      rw [show ((Equiv.Perm.sign h.2 : ℤ) : ℂ) * u (h.1.symm i) *
          (((Equiv.Perm.sign h.2 : ℤ) : ℂ) * starRingEnd ℂ (v (h.1.symm i))) =
        (((Equiv.Perm.sign h.2 : ℤ) : ℂ) * ((Equiv.Perm.sign h.2 : ℤ) : ℂ)) *
          (u (h.1.symm i) * starRingEnd ℂ (v (h.1.symm i))) by ring, hsq, one_mul]]
    exact Equiv.sum_comp h.1.symm (fun i ↦ u i * starRingEnd ℂ (v i))

/-- Vanishing invariant `Hom`-space (`= ⊥`) forces `normalizedLocalBessel` to vanish identically. -/
theorem invariantBilinear_and_bessel_klein_zero (n : ℕ) (q : ℝ)
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) (μ : ℝ)
    (v₁ v₁' : Fin 2 → ℂ) (w₀ w₀' : Fin 2 → ℂ) :
    invariantBilinearSubmodule signedKleinAction unsignedKleinAction = ⊥ ∧
      normalizedLocalBessel n q α β μ signedKleinAction unsignedKleinAction v₁ v₁' w₀ w₀' = 0 := by
  have hbot : invariantBilinearSubmodule signedKleinAction unsignedKleinAction = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro B hB
    refine LinearMap.ext (fun u ↦ LinearMap.ext (fun w ↦ ?_))
    have hinv := hB (1, Equiv.swap 0 1) u w
    have hs : signedKleinAction (1, Equiv.swap 0 1) u = -u := by
      ext i; change ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℂ) * u i = -u i
      rw [show Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 by decide]; simp
    rw [hs, show unsignedKleinAction (1, Equiv.swap 0 1) w = w from rfl,
      map_neg, LinearMap.neg_apply] at hinv
    have htwo : (2 : ℂ) * B u w = 0 := by
      calc (2 : ℂ) * B u w = B u w + B u w := two_mul _
        _ = -B u w + B u w := congr_arg (· + B u w) hinv.symm
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  refine ⟨hbot, ?_⟩; unfold normalizedLocalBessel
  rw [rawLocalBessel_eq_reynolds_gram μ isUnitaryAction_klein_pair.1 isUnitaryAction_klein_pair.2]
  have hall : ∀ (i j : Fin 2),
      reynoldsCoordForm signedKleinAction unsignedKleinAction i j = 0 := fun i j ↦ by
    have hmem := reynoldsCoordForm_mem_invariant
      isUnitaryAction_klein_pair.1 isUnitaryAction_klein_pair.2 i j
    rw [hbot, Submodule.mem_bot] at hmem; exact hmem
  simp [hall]

/-- Trivial-eigenvalue tempered Satake family `![1, 1, 1]` on `U_3`. -/
@[expose] def unifAlpha : Fin 3 → ℂ := ![1, 1, 1]

/-- Trivial-eigenvalue tempered Satake family `![1, 1]` on `U_2`. -/
@[expose] def unifBeta : Fin 2 → ℂ := ![1, 1]

/-- Two-place prime residue norm family `![2, 3]`. -/
@[expose] def twoPrimeNorms : Fin 2 → ℝ := ![2, 3]

/-- Reciprocal normalizing product over `q ∈ {2, 3}` at rank `n = 2`. -/
@[expose] noncomputable def invTwoPlaceNormalizingProd : ℂ :=
  ∏ r : Fin 2, (localNormalizingFactor 2 (twoPrimeNorms r) unifAlpha unifBeta)⁻¹

/-- Two-place normalizing product over `q ∈ {2, 3}` at rank `n = 2`. -/
@[expose] noncomputable def twoPlaceNormalizingProd : ℂ :=
  ∏ r : Fin 2, localNormalizingFactor 2 (twoPrimeNorms r) unifAlpha unifBeta

/-- `unifAlpha` and `unifBeta` are tempered, and every entry of `twoPrimeNorms` exceeds `1`. -/
theorem isTempered_unif_and_twoPrimeNorms :
    IsTemperedSatake unifAlpha ∧ IsTemperedSatake unifBeta ∧ ∀ r : Fin 2, 1 < twoPrimeNorms r :=
  ⟨fun i ↦ by fin_cases i <;> simp [unifAlpha],
   fun j ↦ by fin_cases j <;> simp [unifBeta],
   fun r ↦ by fin_cases r <;> simp [twoPrimeNorms]⟩

/-- Rational formula `(1 + q⁻¹)^4 / ((1 - q⁻¹)(1 - q⁻¹ + q⁻²))` for
`(localNormalizingFactor 2 q unifAlpha unifBeta)⁻¹`. -/
theorem inv_localNormalizingFactor_unif_eq_rat {q : ℝ} (hq : 1 < q) :
    (localNormalizingFactor 2 q unifAlpha unifBeta)⁻¹ =
      (((1 + q⁻¹) ^ 4 / ((1 - q⁻¹) * (1 - q⁻¹ + (q⁻¹) ^ 2)) : ℝ) : ℂ) := by
  have hq0 : 0 < q := by linarith
  rw [inv_localNormalizingFactor_eq]
  unfold unitaryGroupFactor centralRankinSelberg rankinSelbergDenom localAsaiFactor
  rw [sq_rpow_neg_half hq0, eval_rankinSelbergPoly_eq,
    eval_asaiEulerPoly_eq, eval_asaiEulerPoly_eq, Real.rpow_neg_one,
    Fin.prod_univ_three, offDiagPairs_three, Fin.prod_univ_two, offDiagPairs_two,
    Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  have hn2 : q ^ (-((2 : ℕ) : ℝ)) = (q⁻¹) ^ 2 := by
    rw [Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]
  have hn3 : q ^ (-((3 : ℕ) : ℝ)) = (q⁻¹) ^ 3 := by
    rw [Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
    show q ^ (-((1 : ℕ) : ℝ)) = q⁻¹ by simp [Real.rpow_neg_one], hn2, hn3, asaiSign]
  have hua : ∀ i : Fin 3, unifAlpha i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hub : ∀ j : Fin 2, unifBeta j = 1 := fun j ↦ by fin_cases j <;> rfl
  simp_rw [hua, hub, Finset.prod_const, Finset.card_fin]
  set x : ℝ := q⁻¹
  have hx_lt : x < 1 := inv_lt_one_of_one_lt₀ hq
  have h1mxC : (1 : ℂ) - (x : ℂ) ≠ 0 := by exact_mod_cast (show 1 - x ≠ 0 by linarith)
  have h1pxC : (1 : ℂ) + (x : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + x ≠ 0 by linarith [inv_pos.mpr hq0])
  have hquadC : (1 : ℂ) - (x : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show 1 - x + x ^ 2 ≠ 0 by nlinarith)
  have h1mx2C : (1 : ℂ) - (x : ℂ) ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) - (x : ℂ) ^ 2 = (1 - (x : ℂ)) * (1 + (x : ℂ)) by ring]
    exact mul_ne_zero h1mxC h1pxC
  have h1px3C : (1 : ℂ) + (x : ℂ) ^ 3 ≠ 0 := by
    rw [show (1 : ℂ) + (x : ℂ) ^ 3 = (1 + (x : ℂ)) * (1 - (x : ℂ) + (x : ℂ) ^ 2) by ring]
    exact mul_ne_zero h1pxC hquadC
  push_cast; field_simp [h1mxC, h1pxC, hquadC, h1mx2C, h1px3C]; ring

/-- Two-place reciprocal normalizing drift `invTwoPlaceNormalizingProd = 576 / 7` and
`twoPlaceNormalizingProd = 7 / 576`. -/
theorem invTwoPlaceNormalizingProd_eq :
    invTwoPlaceNormalizingProd = 576 / 7 ∧
      1 < invTwoPlaceNormalizingProd.re ∧
      twoPlaceNormalizingProd = 7 / 576 := by
  have heval : invTwoPlaceNormalizingProd = 576 / 7 := by
    unfold invTwoPlaceNormalizingProd
    rw [Fin.prod_univ_two, show twoPrimeNorms 0 = 2 from rfl, show twoPrimeNorms 1 = 3 from rfl,
      inv_localNormalizingFactor_unif_eq_rat (by norm_num),
      inv_localNormalizingFactor_unif_eq_rat (by norm_num)]
    push_cast; norm_num
  have hre : 1 < invTwoPlaceNormalizingProd.re := by rw [heval]; norm_num
  have hprod : twoPlaceNormalizingProd = 7 / 576 := by
    have hinv : twoPlaceNormalizingProd = invTwoPlaceNormalizingProd⁻¹ := by
      unfold twoPlaceNormalizingProd invTwoPlaceNormalizingProd
      rw [Finset.prod_inv_distrib, inv_inv]
    rw [hinv, heval]; norm_num
  exact ⟨heval, hre, hprod⟩

/-- Harmonic lower bound and divergence of the reciprocal normalizing Euler product. -/
theorem tendsto_invLocalNormalizingProd_atTop :
    (∀ q : ℝ, 1 < q → 1 + 6 * q⁻¹ < ((localNormalizingFactor 2 q unifAlpha unifBeta)⁻¹).re) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          ∏ k ∈ Finset.range N,
            ((localNormalizingFactor 2 ((k : ℝ) + 2) unifAlpha unifBeta)⁻¹).re)
        Filter.atTop Filter.atTop := by
  have hstep : ∀ q : ℝ, 1 < q →
      1 + 6 * q⁻¹ < ((localNormalizingFactor 2 q unifAlpha unifBeta)⁻¹).re := fun q hq ↦ by
    rw [inv_localNormalizingFactor_unif_eq_rat hq, Complex.ofReal_re]
    set x : ℝ := q⁻¹
    have hx_pos : 0 < x := inv_pos.mpr (by linarith)
    have hx_lt : x < 1 := inv_lt_one_of_one_lt₀ hq
    rw [lt_div_iff₀ (mul_pos (by linarith) (by nlinarith))]
    have hdiff : (1 + x) ^ 4 - (1 + 6 * x) * ((1 - x) * (1 - x + x ^ 2)) =
        x ^ 2 * (9 + 7 * (1 - x) + 7 * x ^ 2) := by ring
    nlinarith
  refine ⟨hstep, ?_⟩
  have hlow : ∀ N : ℕ, ((N : ℝ) + 2) / 2 ≤
      ∏ k ∈ Finset.range N,
        ((localNormalizingFactor 2 ((k : ℝ) + 2) unifAlpha unifBeta)⁻¹).re := by
    intro N; induction N with
    | zero => norm_num
    | succ m ih =>
        rw [Finset.prod_range_succ]
        have hm_pos : 0 < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hgt := hstep ((m : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have htele : (((m : ℝ) + 2) / 2) * (1 + ((m : ℝ) + 2)⁻¹) =
            (((m + 1 : ℕ) : ℝ) + 2) / 2 := by push_cast; field_simp [hm_pos.ne']; ring
        have hfac : 1 + ((m : ℝ) + 2)⁻¹ ≤
            ((localNormalizingFactor 2 ((m : ℝ) + 2) unifAlpha unifBeta)⁻¹).re := by
          linarith [inv_pos.mpr hm_pos]
        calc (((m + 1 : ℕ) : ℝ) + 2) / 2
            = (((m : ℝ) + 2) / 2) * (1 + ((m : ℝ) + 2)⁻¹) := htele.symm
          _ ≤ _ := mul_le_mul ih hfac (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine Filter.tendsto_atTop_mono hlow ?_
  refine Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) ?_
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

end SharpnessExamples

end PaperLib.NumberTheory.Automorphic.NormalizedLocalBessel
