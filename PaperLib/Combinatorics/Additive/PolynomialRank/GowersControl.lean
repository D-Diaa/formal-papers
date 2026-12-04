/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.PolynomialRank.AnalyticBias
public import PaperLib.Combinatorics.Additive.PolynomialRank.DiscreteDiff
public import PaperLib.Combinatorics.Additive.TensorAnalyticRank
public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import PaperLib.RingTheory.MvPolynomial.SchmidtRank

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators

/-!
# Gowers Uniformity Bounds and Directional-Derivative Bias Control

For multivariate polynomials `P : MvPolynomial (Fin n) F` over a finite field `F` and complex
additive characters `ψ : AddChar F ℂ`, this module connects the additive phase
`x ↦ ψ (MvPolynomial.eval x P)` to the Gowers uniformity norms `AddCommGroup.gowersNorm d`,
discrete directional derivatives `discreteDiff` / `iterDiscreteDiff`, and the symmetric
top-degree tensor `PaperLib.MvPolynomial.polyToTensor d P`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Gowers uniformity bound and directional-derivative recurrence**:
   `‖polyBias ψ P‖ = gowersNorm 1 (fun x ↦ ψ (eval x P)) ≤ gowersNorm d (fun x ↦ ψ (eval x P))`
   for `d ≥ 1`, exact identification of multiplicative derivatives `AddCommGroup.mulDeriv` /
   `AddCommGroup.iterMulDeriv` with `discreteDiff` / `iterDiscreteDiff`, the recursive `U^{d+1}`
   derivative identity, exact box-diagonal expectation of iterated discrete differences, and
   `gowersNorm d (fun x ↦ ψ (eval x P)) = 1` whenever `P.totalDegree < d`.
2. **Top-degree multilinear identity and tensor analytic rank bridge**:
   over any commutative ring `R`, when `P.totalDegree ≤ d`, the `d`-th iterated discrete
   difference `eval x (iterDiscreteDiff h P)` is independent of `x` and coincides with the
   multilinear form `TensorRank.toMultilinearMap (PaperLib.MvPolynomial.polyToTensor d P) h`.
   Over a finite field `F` with a nontrivial additive character `ψ ≠ 1`, this yields the exact
   characteristic-free identity
   `gowersNorm d (fun x ↦ ψ (eval x P)) ^ (2 ^ d) = piTensorBias (polyToTensor d P)`
   and the analytic-rank comparison
   `piAnalyticRank (polyToTensor d P) ≤ 2 ^ d * polyAnalyticRank ψ P`.

## Main results

* `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_eq_gowersNorm_one`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_le_gowersNorm`.
* `PaperLib.Combinatorics.PolynomialRank.mulDeriv_addChar_eval`,
  `PaperLib.Combinatorics.PolynomialRank.iterMulDeriv_addChar_eval`.
* `PaperLib.Combinatorics.PolynomialRank.gowersNorm_succ_pow_eq_expect_discreteDiff`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_sq_eq_expect_polyBias_discreteDiff`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_sq_le_expect_norm_polyBias_discreteDiff`,
  `PaperLib.Combinatorics.PolynomialRank.gowersBoxDiag_eq_expect_polyBias_iterDiscreteDiff`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_pow_two_pow_le_expect_iterDiscreteDiff`,
  `PaperLib.Combinatorics.PolynomialRank.gowersNorm_eq_one_of_totalDegree_lt`.
* `PaperLib.Combinatorics.PolynomialRank.eval_iterDiscreteDiff_eq_toMultilinearMap`,
  `PaperLib.Combinatorics.PolynomialRank.gowersBoxDiag_eq_piTensorBias_polyToTensor`,
  `PaperLib.Combinatorics.PolynomialRank.gowersNorm_pow_two_pow_eq_piTensorBias`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_pow_two_pow_le_piTensorBias`,
  `PaperLib.Combinatorics.PolynomialRank.piAnalyticRank_polyToTensor_le`.

## References

* W. T. Gowers and J. Wolf, *Linear forms and higher-degree uniformity for functions on
  `𝔽_p^n`*, Geom. Funct. Anal. 21(1) (2011), 36–69,
  doi:10.1007/s00039-010-0106-3.
* B. Green and T. Tao, *The distribution of polynomials over finite fields, with applications to
  the Gowers norms*, Contributions to Discrete Mathematics 4(2) (2009), 1–36,
  doi:10.11575/cdm.v4i2.62086.
* S. Lovett, *Analytic rank of tensors and its applications*, Discrete Analysis 2019:7, 10 pp.,
  doi:10.19086/da.8654.
-/

public section

open MvPolynomial Finset
open scoped BigOperators

namespace PaperLib.Combinatorics.PolynomialRank

/-! ### 1. Gowers Uniformity Bound and Directional-Derivative Recurrence -/

section GowersDerivRecurrence

private lemma addChar_conj_eq_neg {G : Type*} [AddGroup G] [Finite G]
    (ψ : AddChar G ℂ) (x : G) :
    starRingEnd ℂ (ψ x) = ψ (-x) := by
  have h1 : ψ x * starRingEnd ℂ (ψ x) = 1 := by
    rw [Complex.mul_conj', AddChar.norm_apply]
    simp
  have h2 : ψ x * ψ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)

private lemma aeval_shift_comm {n : ℕ} {R : Type*} [CommRing R] (u v : Fin n → R)
    (P : MvPolynomial (Fin n) R) :
    aeval (fun i ↦ X i + C (u i)) (aeval (fun i ↦ X i + C (v i)) P) =
      aeval (fun i ↦ X i + C (v i)) (aeval (fun i ↦ X i + C (u i)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, map_add, aeval_C, MvPolynomial.algebraMap_eq, hp]
    ring

private lemma discreteDiff_eq {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R)
    (P : MvPolynomial (Fin n) R) :
    discreteDiff y P = aeval (fun i ↦ X i + C (y i)) P - P := rfl

private lemma iterDiscreteDiff_zero_len {n : ℕ} {R : Type*} [CommRing R]
    (h : Fin 0 → Fin n → R) (P : MvPolynomial (Fin n) R) :
    iterDiscreteDiff h P = P := rfl

private lemma iterDiscreteDiff_succ_len {n k : ℕ} {R : Type*} [CommRing R]
    (h : Fin (k + 1) → Fin n → R) (P : MvPolynomial (Fin n) R) :
    iterDiscreteDiff h P = discreteDiff (h 0) (iterDiscreteDiff (Fin.tail h) P) := rfl

private lemma discreteDiff_comm {n : ℕ} {R : Type*} [CommRing R] (u v : Fin n → R)
    (P : MvPolynomial (Fin n) R) :
    discreteDiff u (discreteDiff v P) = discreteDiff v (discreteDiff u P) := by
  simp only [discreteDiff_eq, map_sub]
  rw [aeval_shift_comm]
  abel

private lemma iterDiscreteDiff_comm_discreteDiff {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (h : Fin k → Fin n → R) (u : Fin n → R) (P : MvPolynomial (Fin n) R),
      iterDiscreteDiff h (discreteDiff u P) = discreteDiff u (iterDiscreteDiff h P)
  | 0, _, _, _ => rfl
  | _ + 1, h, u, P => by
    simp only [iterDiscreteDiff_succ_len, iterDiscreteDiff_comm_discreteDiff, discreteDiff_comm]

private lemma iterDiscreteDiff_succ_last {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (h : Fin (k + 1) → Fin n → R) (P : MvPolynomial (Fin n) R),
      iterDiscreteDiff h P = discreteDiff (h (Fin.last k)) (iterDiscreteDiff (Fin.init h) P)
  | 0, h, P => by
    simp only [iterDiscreteDiff_succ_len, iterDiscreteDiff_zero_len]
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0]
  | k + 1, h, P => by
    change discreteDiff (h 0) (iterDiscreteDiff (Fin.tail h) P) =
      discreteDiff (h (Fin.last (k + 1))) (iterDiscreteDiff (Fin.init h) P)
    rw [iterDiscreteDiff_succ_last (Fin.tail h) P, discreteDiff_comm]
    have hlast : Fin.tail h (Fin.last k) = h (Fin.last (k + 1)) := by
      simp [Fin.tail, Fin.succ_last]
    have hinit : Fin.init (Fin.tail h) = Fin.tail (Fin.init h) := by
      funext i
      simp [Fin.init, Fin.tail, Fin.castSucc_succ]
    have hzero : Fin.init h 0 = h 0 := by
      simp [Fin.init]
    rw [hlast, hinit]
    change discreteDiff (h (Fin.last (k + 1)))
        (discreteDiff (h 0) (iterDiscreteDiff (Fin.tail (Fin.init h)) P)) =
      discreteDiff (h (Fin.last (k + 1)))
        (discreteDiff (Fin.init h 0) (iterDiscreteDiff (Fin.tail (Fin.init h)) P))
    rw [hzero]

private lemma norm_expect_le_expect_norm {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖𝔼 i ∈ s, g i‖ ≤ 𝔼 i ∈ s, ‖g i‖ := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  simpa only [norm_div, Complex.norm_natCast] using
    div_le_div_of_nonneg_right (norm_sum_le s g) (Nat.cast_nonneg s.card)

private lemma parityConj_ofReal (k : ℕ) (r : ℝ) :
    AddCommGroup.parityConj k (r : ℂ) = (r : ℂ) := by
  rw [AddCommGroup.parityConj_def]
  split_ifs <;> simp

private lemma re_expect {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    (𝔼 i ∈ s, g i).re = 𝔼 i ∈ s, (g i).re := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Complex.div_natCast_re, Complex.re_sum]

/-- The modulus of `polyBias ψ P` equals the Gowers `U¹` norm of `x ↦ ψ (eval x P)`. -/
theorem norm_polyBias_eq_gowersNorm_one {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] (ψ : AddChar F ℂ) (P : MvPolynomial σ F) :
    ‖polyBias ψ P‖ = AddCommGroup.gowersNorm 1 (fun x : σ → F ↦ ψ (eval x P)) := by
  rw [AddCommGroup.gowersNorm_one_eq_norm_expect, polyBias_def]

/-- **Gowers uniformity bound**: `‖polyBias ψ P‖ ≤ ‖fun x ↦ ψ (eval x P)‖_{U^d}` for every
`d ≥ 1`. -/
theorem norm_polyBias_le_gowersNorm {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] (ψ : AddChar F ℂ) (P : MvPolynomial σ F) {d : ℕ} (hd : 1 ≤ d) :
    ‖polyBias ψ P‖ ≤ AddCommGroup.gowersNorm d (fun x : σ → F ↦ ψ (eval x P)) := by
  rw [norm_polyBias_eq_gowersNorm_one]
  exact AddCommGroup.gowersNorm_one_le hd _

/-- Multiplicative derivative of `x ↦ ψ (eval x P)` along shift `h` equals
`ψ (eval x (discreteDiff h P))`. -/
theorem mulDeriv_addChar_eval {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (ψ : AddChar R ℂ) (P : MvPolynomial (Fin n) R) (h x : Fin n → R) :
    AddCommGroup.mulDeriv h (fun y ↦ ψ (eval y P)) x = ψ (eval x (discreteDiff h P)) := by
  rw [AddCommGroup.mulDeriv_apply, addChar_conj_eq_neg, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, eval_discreteDiff]

/-- Iterated `k`-fold multiplicative derivative of `x ↦ ψ (eval x P)` along `h : Fin k → Fin n → R`
equals `ψ (eval x (iterDiscreteDiff h P))`. -/
theorem iterMulDeriv_addChar_eval {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (ψ : AddChar R ℂ) :
    ∀ {k : ℕ} (P : MvPolynomial (Fin n) R) (h : Fin k → Fin n → R) (x : Fin n → R),
      AddCommGroup.iterMulDeriv h (fun y ↦ ψ (eval y P)) x =
        ψ (eval x (iterDiscreteDiff h P))
  | 0, _, _, _ => rfl
  | k + 1, P, h, x => by
    rw [AddCommGroup.iterMulDeriv_succ, AddCommGroup.mulDeriv_apply,
      iterMulDeriv_addChar_eval ψ P (Fin.init h) (x + h (Fin.last k)),
      iterMulDeriv_addChar_eval ψ P (Fin.init h) x,
      ← AddCommGroup.mulDeriv_apply (f := fun y ↦ ψ (eval y (iterDiscreteDiff (Fin.init h) P))),
      mulDeriv_addChar_eval, ← iterDiscreteDiff_succ_last]

/-- Recursive Gowers uniformity identity in terms of discrete directional derivatives: for every
`d ≥ 1`, `‖f_P‖_{U^{d+1}}^{2^{d+1}} = 𝔼 h, ‖f_{Δ_h P}‖_{U^d}^{2^d}`. -/
theorem gowersNorm_succ_pow_eq_expect_discreteDiff {n : ℕ} {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (P : MvPolynomial (Fin n) R) {d : ℕ} (hd : 1 ≤ d) :
    (AddCommGroup.gowersNorm (d + 1) (fun x : Fin n → R ↦ ψ (eval x P))) ^ (2 ^ (d + 1)) =
      𝔼 h : Fin n → R,
        (AddCommGroup.gowersNorm d (fun x : Fin n → R ↦ ψ (eval x (discreteDiff h P)))) ^
          (2 ^ d) := by
  rw [AddCommGroup.gowersNorm_pow_two_pow (by omega),
    AddCommGroup.gowersBoxDiag_succ_eq_expect_mulDeriv hd, re_expect]
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  have hfun : AddCommGroup.mulDeriv h (fun x : Fin n → R ↦ ψ (eval x P)) =
      fun x : Fin n → R ↦ ψ (eval x (discreteDiff h P)) :=
    funext fun x ↦ mulDeriv_addChar_eval ψ P h x
  rw [hfun, AddCommGroup.gowersNorm_pow_two_pow hd]

/-- Exact `k`-fold box-diagonal formula: for every `k ≥ 1`,
`gowersBoxDiag k (fun x ↦ ψ (eval x P))` equals
`𝔼 h : Fin k → Fin n → F, polyBias ψ (iterDiscreteDiff h P)`. -/
theorem gowersBoxDiag_eq_expect_polyBias_iterDiscreteDiff {n k : ℕ} (hk : 1 ≤ k)
    {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (P : MvPolynomial (Fin n) F) :
    AddCommGroup.gowersBoxDiag k (fun x : Fin n → F ↦ ψ (eval x P)) =
      𝔼 h : Fin k → Fin n → F, polyBias ψ (iterDiscreteDiff h P) := by
  let f : (Fin n → F) → ℂ := fun x ↦ ψ (eval x P)
  have hreal : AddCommGroup.parityConj k (AddCommGroup.gowersBoxDiag k f) =
      AddCommGroup.gowersBoxDiag k f := by
    rw [← AddCommGroup.ofReal_gowersBoxDiag_re hk f, parityConj_ofReal]
  rw [← hreal, ← AddCommGroup.expect_iterMulDeriv_eq_parityConj_gowersBoxDiag f,
    Finset.expect_comm]
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  rw [polyBias_def]
  exact Finset.expect_congr rfl fun x _ ↦ iterMulDeriv_addChar_eval ψ P h x

/-- Exact squared-bias identity: `‖polyBias ψ P‖ ^ 2 = 𝔼 h, polyBias ψ (discreteDiff h P)` in `ℂ`.
-/
theorem norm_polyBias_sq_eq_expect_polyBias_discreteDiff {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (P : MvPolynomial (Fin n) F) :
    ((‖polyBias ψ P‖ ^ 2 : ℝ) : ℂ) = 𝔼 h : Fin n → F, polyBias ψ (discreteDiff h P) := by
  have h1 : ((‖polyBias ψ P‖ ^ 2 : ℝ) : ℂ) =
      AddCommGroup.gowersBoxDiag 1 (fun x : Fin n → F ↦ ψ (eval x P)) := by
    have hnorm := AddCommGroup.gowersNorm_pow_two_pow (d := 1) le_rfl
      (fun x : Fin n → F ↦ ψ (eval x P))
    rw [← norm_polyBias_eq_gowersNorm_one ψ P, pow_one] at hnorm
    rw [← AddCommGroup.ofReal_gowersBoxDiag_re (d := 1) le_rfl, ← hnorm]
  rw [h1, gowersBoxDiag_eq_expect_polyBias_iterDiscreteDiff (k := 1) le_rfl ψ P]
  let e : (Fin n → F) ≃ (Fin 1 → Fin n → F) := (Equiv.funUnique (Fin 1) (Fin n → F)).symm
  symm
  refine Fintype.expect_equiv e _ _ fun h ↦ ?_
  rfl

/-- Cauchy–Schwarz / van der Corput bias control:
`‖polyBias ψ P‖ ^ 2 ≤ 𝔼 h, ‖polyBias ψ (discreteDiff h P)‖`. -/
theorem norm_polyBias_sq_le_expect_norm_polyBias_discreteDiff {n : ℕ} {F : Type*}
    [Field F] [Fintype F] (ψ : AddChar F ℂ) (P : MvPolynomial (Fin n) F) :
    ‖polyBias ψ P‖ ^ 2 ≤ 𝔼 h : Fin n → F, ‖polyBias ψ (discreteDiff h P)‖ := by
  have h := norm_polyBias_sq_eq_expect_polyBias_discreteDiff ψ P
  have hnorm : ‖polyBias ψ P‖ ^ 2 = ‖𝔼 h : Fin n → F, polyBias ψ (discreteDiff h P)‖ := by
    rw [← h, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [hnorm]
  exact norm_expect_le_expect_norm Finset.univ _

/-- Iterated `k`-fold directional-derivative bias control: for every `k ≥ 1`,
`‖polyBias ψ P‖ ^ (2 ^ k) ≤ 𝔼 h : Fin k → Fin n → F, ‖polyBias ψ (iterDiscreteDiff h P)‖`. -/
theorem norm_polyBias_pow_two_pow_le_expect_iterDiscreteDiff {n k : ℕ} (hk : 1 ≤ k)
    {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (P : MvPolynomial (Fin n) F) :
    ‖polyBias ψ P‖ ^ (2 ^ k) ≤
      𝔼 h : Fin k → Fin n → F, ‖polyBias ψ (iterDiscreteDiff h P)‖ := by
  calc
    ‖polyBias ψ P‖ ^ (2 ^ k)
      ≤ (AddCommGroup.gowersNorm k (fun x : Fin n → F ↦ ψ (eval x P))) ^ (2 ^ k) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_polyBias_le_gowersNorm ψ P hk) _
    _ = (AddCommGroup.gowersBoxDiag k (fun x : Fin n → F ↦ ψ (eval x P))).re :=
        AddCommGroup.gowersNorm_pow_two_pow hk _
    _ = (𝔼 h : Fin k → Fin n → F, polyBias ψ (iterDiscreteDiff h P)).re := by
        rw [gowersBoxDiag_eq_expect_polyBias_iterDiscreteDiff hk ψ P]
    _ ≤ ‖𝔼 h : Fin k → Fin n → F, polyBias ψ (iterDiscreteDiff h P)‖ :=
        Complex.re_le_norm _
    _ ≤ 𝔼 h : Fin k → Fin n → F, ‖polyBias ψ (iterDiscreteDiff h P)‖ :=
        norm_expect_le_expect_norm Finset.univ _

/-- Every polynomial of total degree `< d` (`d ≥ 1`) has unit Gowers `U^d` norm. -/
theorem gowersNorm_eq_one_of_totalDegree_lt {n d : ℕ} (hd : 1 ≤ d)
    {R : Type*} [CommRing R] [Fintype R] (ψ : AddChar R ℂ)
    {P : MvPolynomial (Fin n) R} (hdeg : P.totalDegree < d) :
    AddCommGroup.gowersNorm d (fun x : Fin n → R ↦ ψ (eval x P)) = 1 := by
  let f : (Fin n → R) → ℂ := fun x ↦ ψ (eval x P)
  have hdiag : AddCommGroup.gowersBoxDiag d f = 1 := by
    have hreal : AddCommGroup.parityConj d (AddCommGroup.gowersBoxDiag d f) =
        AddCommGroup.gowersBoxDiag d f := by
      rw [← AddCommGroup.ofReal_gowersBoxDiag_re hd f, parityConj_ofReal]
    rw [← hreal, ← AddCommGroup.expect_iterMulDeriv_eq_parityConj_gowersBoxDiag f]
    have h1 : ∀ x : Fin n → R, ∀ h : Fin d → Fin n → R,
        AddCommGroup.iterMulDeriv h f x = 1 := fun x h ↦ by
      rw [iterMulDeriv_addChar_eval ψ P h x,
        iterDiscreteDiff_eq_zero_of_totalDegree_lt h hdeg, map_zero, AddChar.map_zero_eq_one]
    simp only [h1, Finset.expect_const, Finset.univ_nonempty]
  rw [AddCommGroup.gowersNorm_def, hdiag, Complex.one_re, Real.one_rpow]

end GowersDerivRecurrence

/-! ### 2. Top-Degree Multilinear Identity and Tensor Analytic Rank Bridge -/

section TopDegreeTensorBridge

private lemma discreteDiff_mul {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R)
    (P Q : MvPolynomial (Fin n) R) :
    discreteDiff y (P * Q) =
      discreteDiff y P * Q + P * discreteDiff y Q + discreteDiff y P * discreteDiff y Q := by
  simp only [discreteDiff_eq, map_mul]
  ring

private lemma discreteDiff_X {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (u : Fin n) :
    discreteDiff y (X u : MvPolynomial (Fin n) R) = C (y u) := by
  simp [discreteDiff_eq]

private lemma iterDiscreteDiff_zero {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (h : Fin k → Fin n → R), iterDiscreteDiff h (0 : MvPolynomial (Fin n) R) = 0
  | 0, _ => rfl
  | _ + 1, h => by simp [iterDiscreteDiff_succ_len, iterDiscreteDiff_zero]

private lemma iterDiscreteDiff_add {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (h : Fin k → Fin n → R) (P Q : MvPolynomial (Fin n) R),
      iterDiscreteDiff h (P + Q) = iterDiscreteDiff h P + iterDiscreteDiff h Q
  | 0, _, _, _ => rfl
  | _ + 1, h, P, Q => by
    simp [iterDiscreteDiff_succ_len, iterDiscreteDiff_add, discreteDiff_add]

private lemma iterDiscreteDiff_C_mul {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (h : Fin k → Fin n → R) (c : R) (P : MvPolynomial (Fin n) R),
      iterDiscreteDiff h (C c * P) = C c * iterDiscreteDiff h P
  | 0, _, _, _ => rfl
  | _ + 1, h, c, P => by
    simp [iterDiscreteDiff_succ_len, iterDiscreteDiff_C_mul, discreteDiff_C_mul]

private lemma discreteDiff_eq_zero_of_totalDegree_lt_one {n : ℕ} {R : Type*} [CommRing R]
    (y : Fin n → R) {Q : MvPolynomial (Fin n) R} (hQ : Q.totalDegree < 1) :
    discreteDiff y Q = 0 := by
  simpa [iterDiscreteDiff_succ_len, iterDiscreteDiff_zero_len] using
    iterDiscreteDiff_eq_zero_of_totalDegree_lt (k := 1) (fun _ ↦ y) hQ

private lemma eval_iterDiscreteDiff_X_mul {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {d : ℕ} (u : Fin n) {Q : MvPolynomial (Fin n) R}, Q.totalDegree ≤ d →
      ∀ (h : Fin (d + 1) → Fin n → R) (x : Fin n → R),
        eval x (iterDiscreteDiff h (X u * Q)) =
          ∑ k : Fin (d + 1), h k u * eval x (iterDiscreteDiff (h ∘ k.succAbove) Q)
  | 0, u, Q, hQ, h, x => by
    have hDQ : discreteDiff (h 0) Q = 0 :=
      discreteDiff_eq_zero_of_totalDegree_lt_one (h 0) (by omega)
    have hstep : iterDiscreteDiff h (X u * Q) = C (h 0 u) * Q := by
      simp only [iterDiscreteDiff_succ_len, iterDiscreteDiff_zero_len, discreteDiff_mul,
        discreteDiff_X, hDQ, mul_zero, add_zero]
    rw [hstep]
    simp [iterDiscreteDiff_zero_len]
  | d + 1, u, Q, hQ, h, x => by
    have hcomm : iterDiscreteDiff h (X u * Q) =
        iterDiscreteDiff (Fin.tail h) (discreteDiff (h 0) (X u * Q)) := by
      rw [iterDiscreteDiff_succ_len, ← iterDiscreteDiff_comm_discreteDiff]
    rw [hcomm, discreteDiff_mul, discreteDiff_X, iterDiscreteDiff_add, iterDiscreteDiff_add,
      iterDiscreteDiff_C_mul, iterDiscreteDiff_C_mul]
    have hdegDQ : (discreteDiff (h 0) Q).totalDegree ≤ d := by
      have := totalDegree_discreteDiff_le (h 0) Q
      omega
    have hvanish : iterDiscreteDiff (Fin.tail h) (discreteDiff (h 0) Q) = 0 :=
      iterDiscreteDiff_eq_zero_of_totalDegree_lt (Fin.tail h) (by omega)
    rw [hvanish, mul_zero, add_zero, map_add, map_mul, eval_C]
    rw [eval_iterDiscreteDiff_X_mul u hdegDQ (Fin.tail h) x]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htail : Fin.tail h j = h j.succ := rfl
    rw [htail, iterDiscreteDiff_comm_discreteDiff]
    congr 2
    have h0 : (h ∘ j.succ.succAbove) 0 = h 0 := by
      simp [Fin.succAbove]
    have htl : Fin.tail (h ∘ j.succ.succAbove) = Fin.tail h ∘ j.succAbove := by
      funext i
      change h (j.succ.succAbove i.succ) = h (j.succAbove i).succ
      congr 1
      by_cases hij : i.castSucc < j
      · have hij' : i.succ.castSucc < j.succ := by
          simpa [Fin.lt_def] using hij
        rw [Fin.succAbove_of_castSucc_lt _ _ hij, Fin.succAbove_of_castSucc_lt _ _ hij']
        ext
        simp
      · have hle : j ≤ i.castSucc := not_lt.mp hij
        have hle' : j.succ ≤ i.succ.castSucc := by
          simpa [Fin.le_def] using hle
        rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ hle']
    change discreteDiff (h 0) (iterDiscreteDiff (Fin.tail h ∘ j.succAbove) Q) =
      discreteDiff ((h ∘ j.succ.succAbove) 0)
        (iterDiscreteDiff (Fin.tail (h ∘ j.succ.succAbove)) Q)
    rw [h0, htl]

private lemma tupleDeg_eq_single_add_succAbove {n d : ℕ} (j : Fin (d + 1) → Fin n)
    (k : Fin (d + 1)) :
    PaperLib.MvPolynomial.tupleDeg j =
      Finsupp.single (j k) 1 + PaperLib.MvPolynomial.tupleDeg (j ∘ k.succAbove) := by
  simp only [PaperLib.MvPolynomial.tupleDeg_def, Fin.sum_univ_succAbove _ k, Function.comp_apply]

private lemma tupleDeg_apply_eq_card_filter {n d : ℕ} (j : Fin d → Fin n) (u : Fin n) :
    PaperLib.MvPolynomial.tupleDeg j u = #{k : Fin d | j k = u} := by
  rw [PaperLib.MvPolynomial.tupleDeg_def, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]

private lemma coeff_X_mul_eq_ite {n : ℕ} {R : Type*} [CommRing R] (u : Fin n)
    (Q : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) :
    (X u * Q).coeff m = if m u = 0 then 0 else Q.coeff (m - Finsupp.single u 1) := by
  rw [mul_comm, MvPolynomial.coeff_mul_X']
  by_cases h : m u = 0 <;> simp [h]

private lemma polyToTensor_X_mul_apply {n d : ℕ} {R : Type*} [CommRing R] (u : Fin n)
    (Q : MvPolynomial (Fin n) R) (j : Fin (d + 1) → Fin n) :
    PaperLib.MvPolynomial.polyToTensor (d + 1) (X u * Q) j =
      ∑ k : Fin (d + 1),
        if j k = u then PaperLib.MvPolynomial.polyToTensor d Q (j ∘ k.succAbove) else 0 := by
  rw [PaperLib.MvPolynomial.polyToTensor_apply, coeff_X_mul_eq_ite]
  set m := PaperLib.MvPolynomial.tupleDeg j
  by_cases hmu : m u = 0
  · simp only [hmu, ↓reduceIte, mul_zero]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : j k ≠ u := by
      intro hjk
      have hcard : #{r : Fin (d + 1) | j r = u} = 0 := by
        rw [← tupleDeg_apply_eq_card_filter, hmu]
      have hmem : k ∈ Finset.univ.filter (fun r : Fin (d + 1) ↦ j r = u) := by
        simp [hjk]
      rw [Finset.card_eq_zero.mp hcard] at hmem
      simp at hmem
    simp [hne]
  · simp only [hmu, ↓reduceIte]
    set m' := m - Finsupp.single u 1
    have hterm : ∀ k : Fin (d + 1), j k = u →
        PaperLib.MvPolynomial.polyToTensor d Q (j ∘ k.succAbove) =
          (∏ v : Fin n, ((m' v).factorial : R)) * Q.coeff m' := fun k hjk ↦ by
      rw [PaperLib.MvPolynomial.polyToTensor_apply]
      have htd : PaperLib.MvPolynomial.tupleDeg (j ∘ k.succAbove) = m' := by
        have hadd := tupleDeg_eq_single_add_succAbove j k
        rw [hjk] at hadd
        change PaperLib.MvPolynomial.tupleDeg (j ∘ k.succAbove) = m - Finsupp.single u 1
        ext v
        have hv : m v =
            Finsupp.single u 1 v + PaperLib.MvPolynomial.tupleDeg (j ∘ k.succAbove) v := by
          simpa [m] using congrArg (fun f : Fin n →₀ ℕ ↦ f v) hadd
        simp only [Finsupp.tsub_apply]
        omega
      rw [htd]
    have hrhs :
        (∑ k : Fin (d + 1),
          if j k = u then PaperLib.MvPolynomial.polyToTensor d Q (j ∘ k.succAbove) else 0) =
        (m u : R) * ((∏ v : Fin n, ((m' v).factorial : R)) * Q.coeff m') := by
      have hcongr :
          (∑ k : Fin (d + 1),
            if j k = u then PaperLib.MvPolynomial.polyToTensor d Q (j ∘ k.succAbove) else 0) =
          ∑ k : Fin (d + 1),
            if j k = u then (∏ v : Fin n, ((m' v).factorial : R)) * Q.coeff m' else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hjk
        · exact hterm k hjk
        · rfl
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← tupleDeg_apply_eq_card_filter j u]
    rw [hrhs, ← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), ← mul_assoc]
    congr 1
    · have hmu_eq : m u = m' u + 1 := by
        have : m' u = m u - 1 := by simp [m']
        omega
      rw [hmu_eq, Nat.factorial_succ, Nat.cast_mul]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvu : v ≠ u := Finset.ne_of_mem_erase hv
      have hmv : m' v = m v := by
        simp [m', Finsupp.tsub_apply, hvu.symm]
      rw [hmv]

private lemma toMultilinearMap_polyToTensor_X_mul {n d : ℕ} {R : Type*} [CommRing R]
    (u : Fin n) (Q : MvPolynomial (Fin n) R) (h : Fin (d + 1) → Fin n → R) :
    TensorRank.toMultilinearMap (PaperLib.MvPolynomial.polyToTensor (d + 1) (X u * Q)) h =
      ∑ k : Fin (d + 1),
        h k u * TensorRank.toMultilinearMap (PaperLib.MvPolynomial.polyToTensor d Q)
          (h ∘ k.succAbove) := by
  simp only [TensorRank.toMultilinearMap_apply, polyToTensor_X_mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let e : (Fin n × (Fin d → Fin n)) ≃ (Fin (d + 1) → Fin n) :=
    { toFun := fun p ↦ k.insertNth p.1 p.2
      invFun := fun j ↦ (j k, j ∘ k.succAbove)
      left_inv := fun ⟨a, j'⟩ ↦ by
        ext
        · simp
        · simp
      right_inv := fun j ↦ by
        funext i
        refine k.succAboveCases ?_ ?_ i
        · simp
        · intro r
          simp }
  have hsum :
      (∑ p : Fin n × (Fin d → Fin n),
          (if p.1 = u then PaperLib.MvPolynomial.polyToTensor d Q p.2 else 0) *
            (h k p.1 * ∏ r : Fin d, h (k.succAbove r) (p.2 r))) =
        ∑ j : Fin (d + 1) → Fin n,
          (if j k = u then PaperLib.MvPolynomial.polyToTensor d Q (j ∘ k.succAbove) else 0) *
            ∏ i : Fin (d + 1), h i (j i) := by
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    have he : e p = k.insertNth (α := fun _ ↦ Fin n) p.1 p.2 := rfl
    rw [he]
    have h1 : k.insertNth (α := fun _ ↦ Fin n) p.1 p.2 k = p.1 := by simp
    have h2 : k.insertNth (α := fun _ ↦ Fin n) p.1 p.2 ∘ k.succAbove = p.2 := by
      funext r
      simp
    rw [h1, h2, Fin.prod_univ_succAbove _ k]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [← hsum, Fintype.sum_prod_type_right]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  dsimp only [Function.comp_apply]
  ring

private lemma toMultilinearMap_polyToTensor_add {n d : ℕ} {R : Type*} [CommRing R]
    (P Q : MvPolynomial (Fin n) R) (h : Fin d → Fin n → R) :
    TensorRank.toMultilinearMap (PaperLib.MvPolynomial.polyToTensor d (P + Q)) h =
      TensorRank.toMultilinearMap (PaperLib.MvPolynomial.polyToTensor d P) h +
        TensorRank.toMultilinearMap (PaperLib.MvPolynomial.polyToTensor d Q) h := by
  rw [PaperLib.MvPolynomial.polyToTensor_add, TensorRank.toMultilinearMap_add]
  rfl

private lemma eval_iterDiscreteDiff_monomial_eq_toMultilinearMap {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {d : ℕ} {m : Fin n →₀ ℕ}, m.degree ≤ d →
      ∀ (c : R) (h : Fin d → Fin n → R) (x : Fin n → R),
        eval x (iterDiscreteDiff h (monomial m c)) =
          TensorRank.toMultilinearMap (PaperLib.MvPolynomial.polyToTensor d (monomial m c)) h
  | 0, m, hm, c, h, x => by
    have hm0 : m = 0 := by
      have hdeg0 : m.degree = 0 := by omega
      ext u
      have hle : m u ≤ m.degree := by
        by_cases hu : u ∈ m.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
        · simp [Finsupp.notMem_support_iff.mp hu]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hm0
    simp only [iterDiscreteDiff_zero_len, eval_monomial, Finsupp.prod_zero_index, mul_one,
      TensorRank.toMultilinearMap_apply, Fintype.sum_unique, Finset.univ_eq_empty,
      Finset.prod_empty, PaperLib.MvPolynomial.polyToTensor_apply]
    have htd : PaperLib.MvPolynomial.tupleDeg (default : Fin 0 → Fin n) = 0 := by
      simp [PaperLib.MvPolynomial.tupleDeg_def]
    simp [htd]
  | d + 1, m, hm, c, h, x => by
    by_cases hm0 : m = 0
    · subst hm0
      have hdeg0 : (monomial (0 : Fin n →₀ ℕ) c).totalDegree < d + 1 := by
        have := MvPolynomial.totalDegree_monomial_le (s := (0 : Fin n →₀ ℕ)) (c := c)
        simp only [Finsupp.sum_zero_index] at this
        omega
      rw [iterDiscreteDiff_eq_zero_of_totalDegree_lt h hdeg0, map_zero]
      symm
      rw [TensorRank.toMultilinearMap_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [PaperLib.MvPolynomial.polyToTensor_apply]
      have hne : PaperLib.MvPolynomial.tupleDeg j ≠ 0 := by
        intro h0
        have hdeg := PaperLib.MvPolynomial.degree_tupleDeg j
        rw [h0] at hdeg
        simp at hdeg
      simp [Ne.symm hne]
    · obtain ⟨u, hu⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
      have hmu_pos : 1 ≤ m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
      set m' : Fin n →₀ ℕ := m - Finsupp.single u 1
      have hadd : Finsupp.single u 1 + m' = m := by
        ext v
        by_cases hv : v = u
        · subst hv
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, m', Finsupp.tsub_apply]
          omega
        · simp [m', Finsupp.add_apply, Finsupp.tsub_apply, Ne.symm hv]
      have hmon : monomial m c = X u * monomial m' c := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd]
      have hm'_deg : m'.degree ≤ d := by
        have hdeg_add : (Finsupp.single u 1 + m').degree = 1 + m'.degree := by
          simp [map_add]
        rw [hadd] at hdeg_add
        omega
      have htot' : (monomial m' c).totalDegree ≤ d := by
        have hle := MvPolynomial.totalDegree_monomial_le (s := m') (c := c)
        exact le_trans hle hm'_deg
      rw [hmon, eval_iterDiscreteDiff_X_mul u htot' h x, toMultilinearMap_polyToTensor_X_mul u]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eval_iterDiscreteDiff_monomial_eq_toMultilinearMap hm'_deg c (h ∘ k.succAbove) x]

/-- **Iterated discrete difference multilinearity**: over any commutative ring `R`, for any
polynomial `P : MvPolynomial (Fin n) R` of total degree at most `d`, every `d`-th iterated
discrete difference `eval x (iterDiscreteDiff h P)` is independent of `x` and coincides with the
multilinear form of `PaperLib.MvPolynomial.polyToTensor d P` evaluated at `h`. -/
theorem eval_iterDiscreteDiff_eq_toMultilinearMap {n d : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin n) R} (hP : P.totalDegree ≤ d)
    (h : Fin d → Fin n → R) (x : Fin n → R) :
    eval x (iterDiscreteDiff h P) =
      TensorRank.toMultilinearMap (PaperLib.MvPolynomial.polyToTensor d P) h := by
  have hdecomp : P = ∑ m ∈ P.support, monomial m (P.coeff m) := P.as_sum
  have haux : ∀ s : Finset (Fin n →₀ ℕ), (∀ m ∈ s, m.degree ≤ d) →
      eval x (iterDiscreteDiff h (∑ m ∈ s, monomial m (P.coeff m))) =
        TensorRank.toMultilinearMap
          (PaperLib.MvPolynomial.polyToTensor d (∑ m ∈ s, monomial m (P.coeff m))) h := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [iterDiscreteDiff_zero]
    | @insert m s hm ih =>
      intro hdeg
      rw [Finset.sum_insert hm, iterDiscreteDiff_add, map_add,
        toMultilinearMap_polyToTensor_add,
        eval_iterDiscreteDiff_monomial_eq_toMultilinearMap
          (hdeg m (Finset.mem_insert_self m s)) (P.coeff m) h x,
        ih fun m' hm' ↦ hdeg m' (Finset.mem_insert_of_mem hm')]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  refine haux P.support fun m hm ↦ ?_
  exact (MvPolynomial.le_totalDegree hm).trans hP

/-- Exact Gowers box-diagonal to tensor bias identity: for `d ≥ 1`, a nontrivial additive
character `ψ ≠ 1`, and `P.totalDegree ≤ d`,
`gowersBoxDiag d (fun x ↦ ψ (eval x P)) = piTensorBias (polyToTensor d P)` in `ℂ`. -/
theorem gowersBoxDiag_eq_piTensorBias_polyToTensor {n d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) :
    AddCommGroup.gowersBoxDiag d (fun x : Fin n → F ↦ ψ (eval x P)) =
      (TensorRank.piTensorBias (PaperLib.MvPolynomial.polyToTensor d P) : ℂ) := by
  rw [gowersBoxDiag_eq_expect_polyBias_iterDiscreteDiff hd ψ P,
    ← TensorRank.tensorBiasChar_eq_piTensorBias hd hψ, TensorRank.tensorBiasChar_def]
  rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [polyBias_def]
  have hconst : ∀ x : Fin n → F,
      ψ (eval x (iterDiscreteDiff h P)) =
        ψ (TensorRank.toMultilinearMap (PaperLib.MvPolynomial.polyToTensor d P) h) := fun x ↦ by
    rw [eval_iterDiscreteDiff_eq_toMultilinearMap hP h x]
  simp only [hconst, Finset.expect_const, Finset.univ_nonempty]

/-- Exact Gowers `U^d` norm to tensor bias identity (characteristic-free): for `d ≥ 1`, `ψ ≠ 1`,
and `P.totalDegree ≤ d`,
`gowersNorm d (fun x ↦ ψ (eval x P)) ^ (2 ^ d) = piTensorBias (polyToTensor d P)`. -/
theorem gowersNorm_pow_two_pow_eq_piTensorBias {n d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) :
    (AddCommGroup.gowersNorm d (fun x : Fin n → F ↦ ψ (eval x P))) ^ (2 ^ d) =
      TensorRank.piTensorBias (PaperLib.MvPolynomial.polyToTensor d P) := by
  rw [AddCommGroup.gowersNorm_pow_two_pow hd,
    gowersBoxDiag_eq_piTensorBias_polyToTensor hd hψ hP, Complex.ofReal_re]

/-- Polynomial bias to tensor bias inequality: for `d ≥ 1`, `ψ ≠ 1`, and `P.totalDegree ≤ d`,
`‖polyBias ψ P‖ ^ (2 ^ d) ≤ piTensorBias (polyToTensor d P)`. -/
theorem norm_polyBias_pow_two_pow_le_piTensorBias {n d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) :
    ‖polyBias ψ P‖ ^ (2 ^ d) ≤
      TensorRank.piTensorBias (PaperLib.MvPolynomial.polyToTensor d P) := by
  rw [← gowersNorm_pow_two_pow_eq_piTensorBias hd hψ hP]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_polyBias_le_gowersNorm ψ P hd) _

/-- Gowers–Wolf tensor analytic rank comparison: for `d ≥ 2`, `ψ ≠ 1`, `P.totalDegree ≤ d`, and
`polyBias ψ P ≠ 0`, `piAnalyticRank (polyToTensor d P) ≤ 2 ^ d * polyAnalyticRank ψ P`. -/
theorem piAnalyticRank_polyToTensor_le {n d : ℕ} (hd : 2 ≤ d)
    {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) (hbias : polyBias ψ P ≠ 0) :
    TensorRank.piAnalyticRank (PaperLib.MvPolynomial.polyToTensor d P) ≤
      (2 ^ d : ℝ) * polyAnalyticRank ψ P := by
  rw [TensorRank.piAnalyticRank_def, polyAnalyticRank_def]
  have hcard : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have hpos_bias : 0 < ‖polyBias ψ P‖ := norm_pos_iff.mpr hbias
  have hpos_pow : 0 < ‖polyBias ψ P‖ ^ (2 ^ d) := pow_pos hpos_bias _
  have hle : ‖polyBias ψ P‖ ^ (2 ^ d) ≤
      TensorRank.piTensorBias (PaperLib.MvPolynomial.polyToTensor d P) :=
    norm_polyBias_pow_two_pow_le_piTensorBias (by omega) hψ hP
  have hlog : Real.logb (Fintype.card F) (‖polyBias ψ P‖ ^ (2 ^ d)) ≤
      Real.logb (Fintype.card F)
        (TensorRank.piTensorBias (PaperLib.MvPolynomial.polyToTensor d P)) :=
    Real.logb_le_logb_of_le hcard hpos_pow hle
  rw [Real.logb_pow, Nat.cast_pow, Nat.cast_ofNat] at hlog
  linarith

end TopDegreeTensorBridge

/-! ### 3. Concrete Non-Vacuity Example -/

section Examples

private instance instFactPrimeThreeGowersControl : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete non-vacuity example on `ZMod 3` with `P = X 0 * X 1` of degree `2`, exercising the
Gowers-to-tensor bias identity and analytic-rank inequality with nontrivial `ZMod.stdAddChar`. -/
example :
    let P : MvPolynomial (Fin 2) (ZMod 3) := X 0 * X 1
    let ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar (N := 3)
    (AddCommGroup.gowersNorm 2 (fun x : Fin 2 → ZMod 3 ↦ ψ (eval x P))) ^ 4 =
      TensorRank.piTensorBias (PaperLib.MvPolynomial.polyToTensor 2 P) ∧
    TensorRank.piAnalyticRank (PaperLib.MvPolynomial.polyToTensor 2 P) ≤
      4 * polyAnalyticRank ψ P := by
  intro P ψ
  have hψ : ψ ≠ 1 := by
    intro h
    have hstd := AddChar.FiniteField.stdAddChar_ne_one (ZMod 3)
    apply hstd
    ext x
    rw [AddChar.FiniteField.stdAddChar_zmod_apply]
    exact congrArg (fun χ : AddChar (ZMod 3) ℂ ↦ χ x) h
  have hdeg : P.totalDegree ≤ 2 := by
    calc
      (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 3)).totalDegree
        ≤ (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 3)).totalDegree +
            (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 3)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = 1 + 1 := by simp [MvPolynomial.totalDegree_X]
      _ = 2 := rfl
  have hbias_val : polyBias ψ P = (3 : ℂ)⁻¹ := by
    rw [polyBias_def, Finset.expect_eq_sum_div_card]
    let e : (ZMod 3 × ZMod 3) ≃ (Fin 2 → ZMod 3) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun x ↦ (x 0, x 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun x ↦ by
          funext i
          fin_cases i <;> rfl }
    have hsum : (∑ x : Fin 2 → ZMod 3, ψ (eval x P)) =
        ∑ p : ZMod 3 × ZMod 3, ψ (p.1 * p.2) := by
      symm
      exact Fintype.sum_equiv e _ _ fun p ↦ by simp [e, P]
    rw [hsum, Fintype.sum_prod_type]
    have hinner : ∀ a : ZMod 3,
        (∑ b : ZMod 3, ψ (a * b)) = if a = 0 then (Fintype.card (ZMod 3) : ℂ) else 0 :=
      fun a ↦ sum_addChar_mul_eq_ite hψ a
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hbias : polyBias ψ P ≠ 0 := by
    rw [hbias_val]
    norm_num
  refine ⟨?_, ?_⟩
  · simpa using gowersNorm_pow_two_pow_eq_piTensorBias (d := 2) (by omega) hψ hdeg
  · have h := piAnalyticRank_polyToTensor_le (d := 2) le_rfl hψ hdeg hbias
    norm_num at h
    exact h

end Examples

end PaperLib.Combinatorics.PolynomialRank
