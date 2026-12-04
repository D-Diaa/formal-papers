/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SpherePacking.DelsarteBound
public import PaperLib.Optimization.BurerMonteiro.FactorizedSDP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Gram/$LDL^\top$ PSD Certificates, Dual SDP Verification, and Delsarte Bounds

Exact rational certificates for positive semidefinite matrices, semidefinite-programming weak
duality, and Delsarte linear-programming kissing-number bounds under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Rational Gram and $LDL^\top$ PSD certificates (`PaperLib.Optimization`)**:
   `PaperLib.Optimization.RatGramCert`, `PaperLib.Optimization.RatLDLCert`, unconditional
   `PaperLib.Optimization.RatGramCert.posSemidef_real`,
   `PaperLib.Optimization.RatLDLCert.posSemidef_real`, and
   `PaperLib.Optimization.RatLDLCert.posDef_real_of_pos`.
2. **Rational dual-SDP verifier and matrix-free SOS duality (`PaperLib.Optimization`)**:
   `PaperLib.Optimization.RatDualSDPCert`,
   `PaperLib.Optimization.RatDualSDPCert.mem_dualSDPFeasible_real`,
   `PaperLib.Optimization.RatDualSDPCert.dual_le_primal_sdpObj`, matrix-free SOS gap identities
   (`PaperLib.Optimization.RatDualSDPCert.dotProduct_mulVec_sub_eq_sos`,
   `PaperLib.Optimization.RatDualSDPCert.bmObj_sub_dual_eq_sos`), and $2 \times 2$ positive and
   negative sharpness witnesses.
3. **Rational Delsarte spherical-code verifier (`PaperLib.EuclideanGeometry`)**:
   `PaperLib.EuclideanGeometry.ratTraceFreeCoeff`, `PaperLib.EuclideanGeometry.ratTraceFreePoly`,
   `PaperLib.EuclideanGeometry.ratNormalizedTraceFreePoly`,
   `PaperLib.EuclideanGeometry.RatDelsarteCert`,
   `PaperLib.EuclideanGeometry.kissingNumber_le_of_ratDelsarteCert`, verified bounds
   `PaperLib.EuclideanGeometry.kissingNumber_two_le_six_via_ratCert` ($\tau_2 \le 6$) and
   `PaperLib.EuclideanGeometry.kissingNumber_sixteen_le_8384_via_ratCert` ($\tau_{16} \le 8384$),
   and dimension-$2$ sharpness witnesses.

## Main definitions

* `PaperLib.Optimization.RatGramCert`, `PaperLib.Optimization.RatGramCert.evalRat`:
  exact rational Gram factorization $B \,\mathrm{diag}(w)\, B^\top$ with $w \ge 0$.
* `PaperLib.Optimization.RatLDLCert`, `PaperLib.Optimization.RatLDLCert.toRatGramCert`,
  `PaperLib.Optimization.RatLDLCert.evalRat`: unit lower-triangular rational $LDL^\top$
  certificate with $d \ge 0$.
* `PaperLib.Optimization.RatDualSDPCert`, `PaperLib.Optimization.RatDualSDPCert.ofLDL`:
  exact rational dual-SDP certificate $C - \sum_k \mu_k A_k = B \,\mathrm{diag}(w)\, B^\top$.
* `PaperLib.Optimization.twoByTwoSDPMatrices`, `PaperLib.Optimization.twoByTwoSDPCost`,
  `PaperLib.Optimization.twoByTwoSDPRHS`, `PaperLib.Optimization.twoByTwoDualCert`:
  explicit $2 \times 2$ SDP optimality witness.
* `PaperLib.EuclideanGeometry.ratTraceFreeCoeff`,
  `PaperLib.EuclideanGeometry.ratTraceFreePoly`,
  `PaperLib.EuclideanGeometry.ratNormalizedTraceFreePoly`,
  `PaperLib.EuclideanGeometry.evalWeightedSOS`,
  `PaperLib.EuclideanGeometry.RatDelsarteCert`,
  `PaperLib.EuclideanGeometry.RatDelsarteCert.evalPoly`:
  rational Gegenbauer polynomials and weighted SOS Delsarte certificates.
* `PaperLib.EuclideanGeometry.dimTwoDelsarteCert`,
  `PaperLib.EuclideanGeometry.odlyzkoSloane16Q`,
  `PaperLib.EuclideanGeometry.odlyzkoSloane16Coeffs`,
  `PaperLib.EuclideanGeometry.dimSixteenDelsarteCert`:
  explicit rational Delsarte certificates in dimensions $2$ and $16$.

## Main results

* `PaperLib.Optimization.RatGramCert.posSemidef_real`,
  `PaperLib.Optimization.RatLDLCert.posSemidef_real`,
  `PaperLib.Optimization.RatLDLCert.posDef_real_of_pos`:
  unconditional PSD and strict PD over $\mathbb{R}$ from rational Gram / $LDL^\top$ data.
* `PaperLib.Optimization.RatDualSDPCert.mem_dualSDPFeasible_real`,
  `PaperLib.Optimization.RatDualSDPCert.dual_le_primal_sdpObj`,
  `PaperLib.Optimization.RatDualSDPCert.dotProduct_mulVec_sub_eq_sos`,
  `PaperLib.Optimization.RatDualSDPCert.dual_quadratic_le`,
  `PaperLib.Optimization.RatDualSDPCert.bmObj_sub_dual_eq_sos`:
  dual feasibility, weak duality, and matrix-free / Burer--Monteiro SOS duality gaps.
* `PaperLib.Optimization.twoByTwoDualCert_opt`,
  `PaperLib.Optimization.not_posSemidef_of_neg_ldl_diag`,
  `PaperLib.Optimization.not_mem_dualSDPFeasible_twoByTwo_infeasible`:
  $2 \times 2$ SDP strong-duality witness and negative sharpness witnesses.
* `PaperLib.EuclideanGeometry.map_ratTraceFreePoly`,
  `PaperLib.EuclideanGeometry.map_ratNormalizedTraceFreePoly`,
  `PaperLib.EuclideanGeometry.kissingNumber_le_of_ratDelsarteCert`,
  `PaperLib.EuclideanGeometry.kissingNumber_le_of_ratDelsarteCert_of_lt`:
  rational-to-real Gegenbauer correspondence and certified kissing-number upper bounds.
* `PaperLib.EuclideanGeometry.kissingNumber_two_le_six_via_ratCert`,
  `PaperLib.EuclideanGeometry.kissingNumber_sixteen_le_8384_via_ratCert`,
  `PaperLib.EuclideanGeometry.not_ratDelsarteCert_dim2_coeffSum_lt_six`,
  `PaperLib.EuclideanGeometry.not_nonpos_on_interval_of_linear_dim2_combo`:
  verified bounds $\tau_2 \le 6$ and $\tau_{16} \le 8384$ and dimension-$2$ sharpness witnesses.

## References

* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004),
  Cambridge University Press, Sections 4.6.2 and 5.9, ISBN 978-0-521-83378-3.
* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][horn_johnson_2013] (2013), 2nd ed.,
  Cambridge University Press, Chapters 3 and 7, ISBN 978-0-521-54823-6.
* P. Delsarte, J.-M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geometriae
  Dedicata **6** (1977), no. 3, 363–388, Section 4.
* A. M. Odlyzko and N. J. A. Sloane, *New bounds on the number of unit spheres that can touch a
  unit sphere in $n$ dimensions*, Journal of Combinatorial Theory, Series A **26** (1979),
  no. 2, 210–214, Theorem 1 and Table 1 ($d = 16$).

## Tags

rational SDP certificate, Gram factorization, LDL factorization, Delsarte bound, kissing number
-/

public section

open Matrix Polynomial Finset
open scoped BigOperators

namespace PaperLib.Optimization

open _root_.Optimization (bmManifold bmObj bmObj_def bmObj_eq_sdpObj_mul_transpose
  dualSDPFeasible mem_bmManifold_iff mem_dualSDPFeasible_iff mul_transpose_mem_sdpFeasible
  sdpAdjoint sdpAdjoint_def sdpFeasible sdpLinearMap_apply sdpObj)

/-! ### 1. Exact Rational Gram and $LDL^\top$ PSD Certificates -/

section RationalPSD

/-- Exact rational Gram certificate for $B D_w B^\top$ with $B \in \mathbb{Q}^{n \times r}$ and
$w \in \mathbb{Q}_{\ge 0}^r$. -/
@[ext]
structure RatGramCert (n r : ℕ) where
  /-- Rational factor matrix `B ∈ ℚ^{n × r}`. -/
  factors : Matrix (Fin n) (Fin r) ℚ
  /-- Nonnegative rational column weights `w : Fin r → ℚ`. -/
  weights : Fin r → ℚ
  /-- Nonnegativity proof for every rational weight. -/
  weights_nonneg : ∀ k, 0 ≤ weights k

/-- Rational matrix `B * diagonal w * Bᵀ` represented by a `RatGramCert`. -/
@[expose] def RatGramCert.evalRat {n r : ℕ} (cert : RatGramCert n r) :
    Matrix (Fin n) (Fin n) ℚ :=
  cert.factors * Matrix.diagonal cert.weights * cert.factorsᵀ

/-- Definitional expansion of `PaperLib.Optimization.RatGramCert.evalRat`. -/
theorem RatGramCert.evalRat_def {n r : ℕ} (cert : RatGramCert n r) :
    cert.evalRat = cert.factors * Matrix.diagonal cert.weights * cert.factorsᵀ := by rfl

/-- Entrywise weighted-Gram formula for `PaperLib.Optimization.RatGramCert.evalRat`. -/
@[simp, grind =]
theorem RatGramCert.evalRat_apply {n r : ℕ} (cert : RatGramCert n r) (i j : Fin n) :
    cert.evalRat i j = ∑ k : Fin r, cert.weights k * cert.factors i k * cert.factors j k := by
  rw [RatGramCert.evalRat_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

/-- Symmetry of the rational matrix certified by `RatGramCert`. -/
theorem RatGramCert.isSymm_evalRat {n r : ℕ} (cert : RatGramCert n r) : cert.evalRat.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, RatGramCert.evalRat_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact sum-of-squares quadratic form identity for `cert.evalRat` cast to `ℝ`. -/
theorem RatGramCert.dotProduct_mulVec_evalRat_real {n r : ℕ} (cert : RatGramCert n r)
    (x : Fin n → ℝ) :
    x ⬝ᵥ ((cert.evalRat).map (Rat.cast : ℚ → ℝ)) *ᵥ x =
      ∑ k : Fin r, (cert.weights k : ℝ) * (∑ i : Fin n, (cert.factors i k : ℝ) * x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, RatGramCert.evalRat_apply]
  -- Step 1: expand the double sum over `(i, j)` into a triple sum over `(i, j, k)`.
  have hexpand :
      ∑ i : Fin n, x i * ∑ j : Fin n,
          ((∑ k : Fin r, cert.weights k * cert.factors i k * cert.factors j k : ℚ) : ℝ) * x j =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin r, (cert.weights k : ℝ) *
          ((cert.factors i k : ℝ) * x i) * ((cert.factors j k : ℝ) * x j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  -- Step 2: swap `k` to the outermost sum and factor each `k`-slice as a square.
  rw [hexpand]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Unconditional positive semidefiniteness of a rational Gram certificate over `ℝ`. -/
theorem RatGramCert.posSemidef_real {n r : ℕ} (cert : RatGramCert n r) :
    ((cert.evalRat).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    exact cert.isSymm_evalRat.map (Rat.cast : ℚ → ℝ)
  · rw [star_trivial, cert.dotProduct_mulVec_evalRat_real]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Rat.cast_nonneg.mpr (cert.weights_nonneg k)) (sq_nonneg _)

/-- Exact rational $LDL^\top$ certificate: unit lower-triangular `L` and `diag ≥ 0`. -/
@[ext]
structure RatLDLCert (n : ℕ) where
  /-- Unit lower-triangular rational matrix `L`. -/
  L : Matrix (Fin n) (Fin n) ℚ
  /-- Strict upper triangle of `L` vanishes. -/
  isUnitLower : ∀ i j, i < j → L i j = 0
  /-- Diagonal entries of `L` are `1`. -/
  diag_one : ∀ i, L i i = 1
  /-- Nonnegative rational diagonal entries `d : Fin n → ℚ`. -/
  diag : Fin n → ℚ
  /-- Nonnegativity proof for every diagonal entry. -/
  diag_nonneg : ∀ i, 0 ≤ diag i

/-- Canonical embedding of a `RatLDLCert n` as a `RatGramCert n n`. -/
@[expose] def RatLDLCert.toRatGramCert {n : ℕ} (cert : RatLDLCert n) : RatGramCert n n :=
  ⟨cert.L, cert.diag, cert.diag_nonneg⟩

/-- Definitional expansion of `PaperLib.Optimization.RatLDLCert.toRatGramCert`. -/
theorem RatLDLCert.toRatGramCert_def {n : ℕ} (cert : RatLDLCert n) :
    cert.toRatGramCert = ⟨cert.L, cert.diag, cert.diag_nonneg⟩ := by rfl

/-- Factor matrix projection of `PaperLib.Optimization.RatLDLCert.toRatGramCert`. -/
@[simp] theorem RatLDLCert.toRatGramCert_factors {n : ℕ} (cert : RatLDLCert n) :
    cert.toRatGramCert.factors = cert.L := by rfl

/-- Weight vector projection of `PaperLib.Optimization.RatLDLCert.toRatGramCert`. -/
@[simp] theorem RatLDLCert.toRatGramCert_weights {n : ℕ} (cert : RatLDLCert n) :
    cert.toRatGramCert.weights = cert.diag := by rfl

/-- Rational matrix `L * diagonal diag * Lᵀ` represented by a `RatLDLCert`. -/
@[expose] def RatLDLCert.evalRat {n : ℕ} (cert : RatLDLCert n) : Matrix (Fin n) (Fin n) ℚ :=
  cert.toRatGramCert.evalRat

/-- Definitional expansion of `PaperLib.Optimization.RatLDLCert.evalRat`. -/
theorem RatLDLCert.evalRat_def {n : ℕ} (cert : RatLDLCert n) :
    cert.evalRat = cert.L * Matrix.diagonal cert.diag * cert.Lᵀ := by rfl

/-- Entrywise weighted-Gram formula for `PaperLib.Optimization.RatLDLCert.evalRat`. -/
@[simp, grind =]
theorem RatLDLCert.evalRat_apply {n : ℕ} (cert : RatLDLCert n) (i j : Fin n) :
    cert.evalRat i j = ∑ k : Fin n, cert.diag k * cert.L i k * cert.L j k :=
  cert.toRatGramCert.evalRat_apply i j

/-- Symmetry of the rational matrix certified by `RatLDLCert`. -/
theorem RatLDLCert.isSymm_evalRat {n : ℕ} (cert : RatLDLCert n) : cert.evalRat.IsSymm :=
  cert.toRatGramCert.isSymm_evalRat

/-- Unconditional positive semidefiniteness of a rational $LDL^\top$ certificate over `ℝ`. -/
theorem RatLDLCert.posSemidef_real {n : ℕ} (cert : RatLDLCert n) :
    ((cert.evalRat).map (Rat.cast : ℚ → ℝ)).PosSemidef := cert.toRatGramCert.posSemidef_real

/-- Strict positive definiteness of a rational $LDL^\top$ certificate when `0 < diag i`. -/
theorem RatLDLCert.posDef_real_of_pos {n : ℕ} (cert : RatLDLCert n) (hpos : ∀ i, 0 < cert.diag i) :
    ((cert.evalRat).map (Rat.cast : ℚ → ℝ)).PosDef := by
  have hpsd := cert.posSemidef_real
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) (fun hzero ↦ hx ?_)
  rw [star_trivial, RatLDLCert.evalRat, cert.toRatGramCert.dotProduct_mulVec_evalRat_real] at hzero
  simp only [RatLDLCert.toRatGramCert_factors, RatLDLCert.toRatGramCert_weights] at hzero
  -- Step 1: positive diagonal weights force `(Lᵀ x)_k = 0` for every `k`.
  have hcol0 : ∀ k : Fin n, ∑ i : Fin n, (cert.L i k : ℝ) * x i = 0 := fun k ↦ by
    have hd_nn : 0 ≤ (cert.diag k : ℝ) * (∑ i : Fin n, (cert.L i k : ℝ) * x i) ^ 2 :=
      mul_nonneg (Rat.cast_nonneg.mpr (cert.diag_nonneg k)) (sq_nonneg _)
    have hle := Finset.single_le_sum (f := fun j : Fin n ↦
        (cert.diag j : ℝ) * (∑ i : Fin n, (cert.L i j : ℝ) * x i) ^ 2)
      (fun j _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (cert.diag_nonneg j)) (sq_nonneg _))
      (Finset.mem_univ k)
    rw [← hzero] at hle
    rcases mul_eq_zero.mp (le_antisymm hle hd_nn) with hdk | hsq
    · exact absurd hdk (Rat.cast_pos.mpr (hpos k)).ne'
    · exact sq_eq_zero_iff.mp hsq
  -- Step 2: backward substitution from `k = n - 1` down to `k = 0` yields `x = 0`.
  have hback : ∀ m : ℕ, ∀ k : Fin n, n - k.val ≤ m → x k = 0 := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      have hsum := hcol0 k
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · rw [cert.isUnitLower i k hlt, Rat.cast_zero, zero_mul]
        · rw [ih i (by omega), mul_zero])
        (fun hk' ↦ absurd (Finset.mem_univ k) hk')] at hsum
      simpa [cert.diag_one k] using hsum
  exact funext fun k ↦ hback n k (by omega)

end RationalPSD

/-! ### 2. Exact Rational Dual-SDP Verifier and Matrix-Free SOS Duality -/

section RationalDualSDP

/-- Exact rational dual-SDP certificate proving `C - ∑ k, dualVar k • A k = slackCert.evalRat`. -/
@[ext]
structure RatDualSDPCert {κ : Type*} [Fintype κ] {n : ℕ}
    (A : κ → Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (r : ℕ) where
  /-- Rational dual variables `μ : κ → ℚ`. -/
  dualVar : κ → ℚ
  /-- Rational Gram PSD certificate for the dual slack `C - ∑ k, μ k • A k`. -/
  slackCert : RatGramCert n r
  /-- Exact rational slack equality. -/
  slack_eq : C - ∑ k : κ, dualVar k • A k = slackCert.evalRat

/-- Construct a `RatDualSDPCert` directly from a `RatLDLCert`. -/
@[expose] def RatDualSDPCert.ofLDL {κ : Type*} [Fintype κ] {n : ℕ}
    {A : κ → Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin n) (Fin n) ℚ}
    (dualVar : κ → ℚ) (slackLDL : RatLDLCert n)
    (slack_eq : C - ∑ k : κ, dualVar k • A k = slackLDL.evalRat) : RatDualSDPCert A C n :=
  ⟨dualVar, slackLDL.toRatGramCert, slack_eq⟩

private lemma slack_map_real {κ : Type*} [Fintype κ] {n r : ℕ}
    {A : κ → Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin n) (Fin n) ℚ}
    (cert : RatDualSDPCert A C r) :
    C.map (Rat.cast : ℚ → ℝ) - sdpAdjoint (fun k ↦ (A k).map Rat.cast)
        (fun k ↦ (cert.dualVar k : ℝ)) =
      (cert.slackCert.evalRat).map (Rat.cast : ℚ → ℝ) := by
  rw [sdpAdjoint_def, ← cert.slack_eq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  rfl

/-- Unconditional dual feasibility over `ℝ` certified by a `RatDualSDPCert`. -/
theorem RatDualSDPCert.mem_dualSDPFeasible_real {κ : Type*} [Fintype κ] {n r : ℕ}
    {A : κ → Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin n) (Fin n) ℚ}
    (cert : RatDualSDPCert A C r) :
    (fun k ↦ (cert.dualVar k : ℝ)) ∈
      dualSDPFeasible (fun k ↦ (A k).map Rat.cast) (C.map Rat.cast) := by
  rw [mem_dualSDPFeasible_iff, slack_map_real cert]
  exact cert.slackCert.posSemidef_real

/-- Exact rational weak duality: for symmetric `C`, any primal feasible `X` over `ℝ` with
right-hand side `(b k : ℝ)` satisfies `((b ⬝ᵥ cert.dualVar : ℚ) : ℝ) ≤ sdpObj (C.map Rat.cast) X`.
-/
theorem RatDualSDPCert.dual_le_primal_sdpObj {κ : Type*} [Fintype κ] {n r : ℕ}
    {A : κ → Matrix (Fin n) (Fin n) ℚ} {b : κ → ℚ} {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : C.IsSymm) (cert : RatDualSDPCert A C r) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ sdpFeasible (fun k ↦ (A k).map Rat.cast) (fun k ↦ (b k : ℝ))) :
    ((b ⬝ᵥ cert.dualVar : ℚ) : ℝ) ≤ sdpObj (C.map Rat.cast) X := by
  have hdot :
      ((b ⬝ᵥ cert.dualVar : ℚ) : ℝ) = (fun k ↦ (b k : ℝ)) ⬝ᵥ (fun k ↦ (cert.dualVar k : ℝ)) := by
    simp only [dotProduct]
    push_cast
    rfl
  rw [hdot]
  exact (_root_.Optimization.dual_le_primal_sdpObj
    (hC.map (Rat.cast : ℚ → ℝ)) hX cert.mem_dualSDPFeasible_real).1

/-- Matrix-free SOS identity for any vector `x : Fin n → ℝ`: the dual slack quadratic form
equals the weighted sum of squares of linear forms `(cert.slackCert.factors · m) ⬝ᵥ x`. -/
theorem RatDualSDPCert.dotProduct_mulVec_sub_eq_sos {κ : Type*} [Fintype κ] {n r : ℕ}
    {A : κ → Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin n) (Fin n) ℚ}
    (cert : RatDualSDPCert A C r) (x : Fin n → ℝ) :
    x ⬝ᵥ (C.map (Rat.cast : ℚ → ℝ)) *ᵥ x -
        ∑ k : κ, (cert.dualVar k : ℝ) * (x ⬝ᵥ ((A k).map (Rat.cast : ℚ → ℝ)) *ᵥ x) =
      ∑ m : Fin r, (cert.slackCert.weights m : ℝ) *
        (∑ i : Fin n, (cert.slackCert.factors i m : ℝ) * x i) ^ 2 := by
  rw [← cert.slackCert.dotProduct_mulVec_evalRat_real x, ← cert.slack_eq]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  -- Step 1: cast each slack entrywise difference to `ℝ`.
  have hexp : ∀ i j : Fin n,
      ((C i j - ∑ k : κ, cert.dualVar k * A k i j : ℚ) : ℝ) * x j =
        (C i j : ℝ) * x j - ∑ k : κ, (cert.dualVar k : ℝ) * ((A k i j : ℝ) * x j) := fun i j ↦ by
    push_cast
    rw [sub_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  -- Step 2: commute summation over `i, j, k` to group the dual quadratic forms.
  have hsum :
      ∑ i : Fin n, x i * ∑ j : Fin n, ∑ k : κ, (cert.dualVar k : ℝ) * ((A k i j : ℝ) * x j) =
        ∑ k : κ, (cert.dualVar k : ℝ) *
          (∑ i : Fin n, x i * ∑ j : Fin n, (A k i j : ℝ) * x j) := by
    conv_lhs => arg 2; ext i; rw [Finset.mul_sum]; arg 2; ext j; rw [Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  symm
  calc
    ∑ i : Fin n, x i * ∑ j : Fin n, ((C i j - ∑ k : κ, cert.dualVar k * A k i j : ℚ) : ℝ) * x j
      = ∑ i : Fin n, x i * ∑ j : Fin n, ((C i j : ℝ) * x j -
          ∑ k : κ, (cert.dualVar k : ℝ) * ((A k i j : ℝ) * x j)) :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (x i * ·) (Finset.sum_congr rfl fun j _ ↦ hexp i j)
    _ = (∑ i : Fin n, x i * ∑ j : Fin n, (C i j : ℝ) * x j) -
          ∑ i : Fin n, x i * ∑ j : Fin n, ∑ k : κ,
            (cert.dualVar k : ℝ) * ((A k i j : ℝ) * x j) := by
        simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    _ = _ := by rw [hsum]

/-- Matrix-free quadratic inequality implied by a `RatDualSDPCert`. -/
theorem RatDualSDPCert.dual_quadratic_le {κ : Type*} [Fintype κ] {n r : ℕ}
    {A : κ → Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin n) (Fin n) ℚ}
    (cert : RatDualSDPCert A C r) (x : Fin n → ℝ) :
    ∑ k : κ, (cert.dualVar k : ℝ) * (x ⬝ᵥ ((A k).map (Rat.cast : ℚ → ℝ)) *ᵥ x) ≤
      x ⬝ᵥ (C.map (Rat.cast : ℚ → ℝ)) *ᵥ x := by
  have hnn : 0 ≤ ∑ m : Fin r, (cert.slackCert.weights m : ℝ) *
      (∑ i : Fin n, (cert.slackCert.factors i m : ℝ) * x i) ^ 2 :=
    Finset.sum_nonneg fun m _ ↦
      mul_nonneg (Rat.cast_nonneg.mpr (cert.slackCert.weights_nonneg m)) (sq_nonneg _)
  linarith [cert.dotProduct_mulVec_sub_eq_sos x]

/-- Factorized Burer–Monteiro SOS duality witness: for `Y ∈ bmManifold A b τ`, the duality gap
`bmObj C Y - b ⬝ᵥ cert.dualVar` equals an explicit nonnegative sum of squares over `τ × Fin r`,
hence `b ⬝ᵥ cert.dualVar ≤ bmObj C Y`. -/
theorem RatDualSDPCert.bmObj_sub_dual_eq_sos {κ τ : Type*} [Fintype κ] [Fintype τ] {n r : ℕ}
    {A : κ → Matrix (Fin n) (Fin n) ℚ} {b : κ → ℚ} {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : C.IsSymm) (cert : RatDualSDPCert A C r) {Y : Matrix (Fin n) τ ℝ}
    (hY : Y ∈ bmManifold (fun k ↦ (A k).map Rat.cast) (fun k ↦ (b k : ℝ)) τ) :
    bmObj (C.map (Rat.cast : ℚ → ℝ)) Y - ((b ⬝ᵥ cert.dualVar : ℚ) : ℝ) =
        ∑ t : τ, ∑ m : Fin r, (cert.slackCert.weights m : ℝ) *
          (∑ i : Fin n, (cert.slackCert.factors i m : ℝ) * Y i t) ^ 2 ∧
      ((b ⬝ᵥ cert.dualVar : ℚ) : ℝ) ≤ bmObj (C.map (Rat.cast : ℚ → ℝ)) Y := by
  have hC_real := hC.map (Rat.cast : ℚ → ℝ)
  have hdual := _root_.Optimization.dual_le_primal_sdpObj
    hC_real (mul_transpose_mem_sdpFeasible hY).1 cert.mem_dualSDPFeasible_real
  have hdot :
      ((b ⬝ᵥ cert.dualVar : ℚ) : ℝ) = (fun k ↦ (b k : ℝ)) ⬝ᵥ (fun k ↦ (cert.dualVar k : ℝ)) := by
    simp only [dotProduct]
    push_cast
    rfl
  -- Step 1: decompose the slack trace `tr(S (Y Yᵀ))` columnwise over `t : τ`.
  have htrace : (((cert.slackCert.evalRat).map (Rat.cast : ℚ → ℝ)) * (Y * Yᵀ)).trace =
      ∑ t : τ, ∑ m : Fin r, (cert.slackCert.weights m : ℝ) *
        (∑ i : Fin n, (cert.slackCert.factors i m : ℝ) * Y i t) ^ 2 := by
    have htrace_cols : (((cert.slackCert.evalRat).map (Rat.cast : ℚ → ℝ)) * (Y * Yᵀ)).trace =
        ∑ t : τ, (fun i ↦ Y i t) ⬝ᵥ
          ((cert.slackCert.evalRat).map (Rat.cast : ℚ → ℝ)) *ᵥ (fun i ↦ Y i t) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec]
      conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [htrace_cols]
    exact Finset.sum_congr rfl fun t _ ↦
      cert.slackCert.dotProduct_mulVec_evalRat_real (fun i ↦ Y i t)
  -- Step 2: combine weak duality's trace gap identity with the columnwise SOS formula.
  have hgap : bmObj (C.map (Rat.cast : ℚ → ℝ)) Y - ((b ⬝ᵥ cert.dualVar : ℚ) : ℝ) =
      ∑ t : τ, ∑ m : Fin r, (cert.slackCert.weights m : ℝ) *
        (∑ i : Fin n, (cert.slackCert.factors i m : ℝ) * Y i t) ^ 2 := by
    rw [bmObj_eq_sdpObj_mul_transpose hC_real, hdot, hdual.2, slack_map_real cert, htrace]
  exact ⟨hgap, by rw [bmObj_eq_sdpObj_mul_transpose hC_real, hdot]; exact hdual.1⟩

/-- Constraint matrices for the `2 × 2` rational SDP witness (`A₀ = E₁₁`, `A₁ = E₂₂`). -/
def twoByTwoSDPMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![0, 1]]]

/-- Definitional expansion of `PaperLib.Optimization.twoByTwoSDPMatrices`. -/
theorem twoByTwoSDPMatrices_def : twoByTwoSDPMatrices =
    ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![0, 1]]] := by rfl

/-- Symmetric cost matrix `!![2, 1; 1, 2]` for the `2 × 2` rational SDP witness. -/
def twoByTwoSDPCost : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![1, 2]]

/-- Definitional expansion of `PaperLib.Optimization.twoByTwoSDPCost`. -/
theorem twoByTwoSDPCost_def : twoByTwoSDPCost = Matrix.of ![![2, 1], ![1, 2]] := by rfl

/-- Right-hand side `![1, 1]` for the `2 × 2` rational SDP witness. -/
def twoByTwoSDPRHS : Fin 2 → ℚ := ![1, 1]

/-- Definitional expansion of `PaperLib.Optimization.twoByTwoSDPRHS`. -/
theorem twoByTwoSDPRHS_def : twoByTwoSDPRHS = ![1, 1] := by rfl

/-- Exact rational $LDL^\top$ dual certificate for `twoByTwoSDPMatrices`, `twoByTwoSDPCost`,
with `μ = ![1, 1]`, `L = !![1, 0; 1, 1]`, and `diag = ![1, 0]`. -/
def twoByTwoDualCert : RatDualSDPCert twoByTwoSDPMatrices twoByTwoSDPCost 2 :=
  RatDualSDPCert.ofLDL ![1, 1]
    { L := Matrix.of ![![1, 0], ![1, 1]]
      isUnitLower := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
      diag_one := fun i ↦ by fin_cases i <;> simp
      diag := ![1, 0]
      diag_nonneg := fun i ↦ by fin_cases i <;> norm_num }
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [twoByTwoSDPMatrices, twoByTwoSDPCost, RatLDLCert.evalRat_apply,
          Fin.sum_univ_two] <;> norm_num)

/-- Positive optimality witness for the nontrivial `2 × 2` SDP: `twoByTwoDualCert` certifies
the lower bound `2` for all primal feasible matrices, and `Y⋆ = !![1; -1]` attains `2`. -/
theorem twoByTwoDualCert_opt :
    twoByTwoSDPRHS ⬝ᵥ twoByTwoDualCert.dualVar = 2 ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℝ,
        X ∈ sdpFeasible (fun k ↦ (twoByTwoSDPMatrices k).map Rat.cast)
          (fun k ↦ (twoByTwoSDPRHS k : ℝ)) →
        (2 : ℝ) ≤ sdpObj (twoByTwoSDPCost.map Rat.cast) X) ∧
      ∃ Y : Matrix (Fin 2) (Fin 1) ℝ,
        Y ∈ bmManifold (fun k ↦ (twoByTwoSDPMatrices k).map Rat.cast)
          (fun k ↦ (twoByTwoSDPRHS k : ℝ)) (Fin 1) ∧
        bmObj (twoByTwoSDPCost.map Rat.cast) Y = 2 ∧
        sdpObj (twoByTwoSDPCost.map Rat.cast) (Y * Yᵀ) = 2 := by
  have hval : twoByTwoSDPRHS ⬝ᵥ twoByTwoDualCert.dualVar = 2 := by
    simp [twoByTwoSDPRHS, twoByTwoDualCert, RatDualSDPCert.ofLDL, dotProduct, Fin.sum_univ_two]
    norm_num
  have hC_symm : twoByTwoSDPCost.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoByTwoSDPCost]
  have hlb : ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
      X ∈ sdpFeasible (fun k ↦ (twoByTwoSDPMatrices k).map Rat.cast)
        (fun k ↦ (twoByTwoSDPRHS k : ℝ)) →
      (2 : ℝ) ≤ sdpObj (twoByTwoSDPCost.map Rat.cast) X := fun X hX ↦ by
    have h := twoByTwoDualCert.dual_le_primal_sdpObj hC_symm hX
    rw [hval] at h
    exact_mod_cast h
  let Ystar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  have hYstar_mem : Ystar ∈ bmManifold (fun k ↦ (twoByTwoSDPMatrices k).map Rat.cast)
      (fun k ↦ (twoByTwoSDPRHS k : ℝ)) (Fin 1) := by
    rw [mem_bmManifold_iff]
    ext k
    fin_cases k <;>
      simp only [sdpLinearMap_apply, twoByTwoSDPMatrices, twoByTwoSDPRHS, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Ystar, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue] <;> norm_num
  have hbm : bmObj (twoByTwoSDPCost.map Rat.cast) Ystar = 2 := by
    simp only [bmObj_def, twoByTwoSDPCost, Ystar, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  exact ⟨hval, hlb, Ystar, hYstar_mem, hbm, by
    rw [← bmObj_eq_sdpObj_mul_transpose (hC_symm.map (Rat.cast : ℚ → ℝ)) Ystar, hbm]⟩

/-- Negative sharpness witness for $LDL^\top$: `L = !![1, 0; 1, 1]` with negative diagonal entry
`diag = ![1, -1]` fails positive semidefiniteness. -/
theorem not_posSemidef_of_neg_ldl_diag :
    let L : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![1, 1]]
    let d : Fin 2 → ℚ := ![1, -1]
    (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧ d 1 < 0 ∧
      ¬ ((L * Matrix.diagonal d * Lᵀ).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  intro L d
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [L],
    fun i ↦ by fin_cases i <;> simp [L], by norm_num [d], fun hpsd ↦ ?_⟩
  have hnn := hpsd.dotProduct_mulVec_nonneg (![-1, 1] : Fin 2 → ℝ)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, L, d, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hnn
  norm_num at hnn

/-- Negative sharpness witness for dual SDP feasibility: `μ' = ![3 / 2, 3 / 2]` achieves dual value
`3 > 2` and violates `dualSDPFeasible`. -/
theorem not_mem_dualSDPFeasible_twoByTwo_infeasible :
    let μ' : Fin 2 → ℚ := ![3 / 2, 3 / 2]
    twoByTwoSDPRHS ⬝ᵥ μ' = 3 ∧ (fun k ↦ (μ' k : ℝ)) ∉
      dualSDPFeasible (fun k ↦ (twoByTwoSDPMatrices k).map Rat.cast)
        (twoByTwoSDPCost.map Rat.cast) := by
  intro μ'
  refine ⟨by simp [twoByTwoSDPRHS, μ', dotProduct, Fin.sum_univ_two], fun hmem ↦ ?_⟩
  rw [mem_dualSDPFeasible_iff, sdpAdjoint_def] at hmem
  have hnn := hmem.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℝ)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.map_apply, twoByTwoSDPCost, twoByTwoSDPMatrices, μ', Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hnn
  norm_num at hnn

end RationalDualSDP

end PaperLib.Optimization

namespace PaperLib.EuclideanGeometry

open scoped InnerProductSpace
open _root_.EuclideanGeometry (card_le_of_delsarte_poly kissingNumber kissingNumber_le_of_unitSphere
  le_kissingNumber_of_unitSphere mul_card_partialMatchings normalizedTraceFreePoly
  normalizedTraceFreePoly_def partialMatchings traceFreeCoeff traceFreeCoeff_def traceFreePoly
  traceFreePoly_def traceFreePoly_eval_one_pos)

/-! ### 3. Exact Rational Delsarte Spherical-Code Verifier and Dimension-16 Certificate -/

section RationalDelsarte

/-- Rational Gegenbauer contraction coefficient `(-1)^r / ∏_{j<r} (d + 2k - 4 - 2j)` over `ℚ`. -/
def ratTraceFreeCoeff (d k r : ℕ) : ℚ :=
  (-1 : ℚ) ^ r / ∏ j ∈ Finset.range r, ((d : ℚ) + 2 * (k : ℚ) - 4 - 2 * (j : ℚ))

/-- Definitional expansion of `PaperLib.EuclideanGeometry.ratTraceFreeCoeff`. -/
theorem ratTraceFreeCoeff_def (d k r : ℕ) : ratTraceFreeCoeff d k r =
    (-1 : ℚ) ^ r / ∏ j ∈ Finset.range r, ((d : ℚ) + 2 * (k : ℚ) - 4 - 2 * (j : ℚ)) := by rfl

/-- Zeroth contraction coefficient `ratTraceFreeCoeff d k 0 = 1`. -/
@[simp, grind =]
theorem ratTraceFreeCoeff_zero (d k : ℕ) : ratTraceFreeCoeff d k 0 = 1 := by
  simp [ratTraceFreeCoeff_def]

/-- Exact cast compatibility between `ratTraceFreeCoeff` and `traceFreeCoeff`. -/
theorem rat_cast_ratTraceFreeCoeff (d k r : ℕ) :
    ((ratTraceFreeCoeff d k r : ℚ) : ℝ) = traceFreeCoeff d k r := by
  rw [ratTraceFreeCoeff_def, traceFreeCoeff_def]
  push_cast
  rfl

/-- Rational trace-free Gegenbauer polynomial over `ℚ`, using `k! / (2^r * r! * (k - 2r)!)`. -/
noncomputable def ratTraceFreePoly (d k : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (k / 2 + 1),
    Polynomial.C (ratTraceFreeCoeff d k r * ((Nat.factorial k : ℚ) /
      ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℚ))) *
      Polynomial.X ^ (k - 2 * r)

/-- Definitional expansion of `PaperLib.EuclideanGeometry.ratTraceFreePoly`. -/
theorem ratTraceFreePoly_def (d k : ℕ) : ratTraceFreePoly d k =
    ∑ r ∈ Finset.range (k / 2 + 1), Polynomial.C (ratTraceFreeCoeff d k r *
      ((Nat.factorial k : ℚ) /
        ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℚ))) *
      Polynomial.X ^ (k - 2 * r) := by rfl

/-- Exact polynomial bridge identifying `(ratTraceFreePoly d k).map (Rat.castHom ℝ)` with
`traceFreePoly d k` via `mul_card_partialMatchings`. -/
theorem map_ratTraceFreePoly (d k : ℕ) :
    (ratTraceFreePoly d k).map (Rat.castHom ℝ) = traceFreePoly d k := by
  rw [ratTraceFreePoly_def, traceFreePoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : 2 * r ≤ (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have := Finset.mem_range.mp hr
    omega
  have hmul_r : ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) *
      ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) = (Nat.factorial k : ℝ) := by
    have h := mul_card_partialMatchings r (Finset.univ : Finset (Fin k)) hr_le
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hcard : ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) =
      (Nat.factorial k : ℝ) / ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) :=
    eq_div_of_mul_eq (by positivity) (by linarith)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Rat.coe_castHom, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, rat_cast_ratTraceFreeCoeff,
      hcard]

/-- Rational-to-real evaluation compatibility for `ratTraceFreePoly`. -/
theorem rat_cast_eval_ratTraceFreePoly (d k : ℕ) (t : ℚ) :
    (((ratTraceFreePoly d k).eval t : ℚ) : ℝ) = (traceFreePoly d k).eval (t : ℝ) := by
  rw [← map_ratTraceFreePoly d k]
  simpa only [Rat.coe_castHom] using
    (Polynomial.eval_map_apply (p := ratTraceFreePoly d k) (f := Rat.castHom ℝ) t).symm

/-- Strict positivity of `(ratTraceFreePoly d k).eval 1` whenever `2 ≤ d`. -/
theorem ratTraceFreePoly_eval_one_pos {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    0 < (ratTraceFreePoly d k).eval 1 := by
  rw [← Rat.cast_pos (K := ℝ), rat_cast_eval_ratTraceFreePoly, Rat.cast_one]
  exact traceFreePoly_eval_one_pos hd k

/-- Normalized rational Gegenbauer polynomial `P_k^{(d)}(t) = Q_k(t) / Q_k(1)` over `ℚ`. -/
noncomputable def ratNormalizedTraceFreePoly (d k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((ratTraceFreePoly d k).eval 1)⁻¹ * ratTraceFreePoly d k

/-- Definitional expansion of `PaperLib.EuclideanGeometry.ratNormalizedTraceFreePoly`. -/
theorem ratNormalizedTraceFreePoly_def (d k : ℕ) : ratNormalizedTraceFreePoly d k =
    Polynomial.C ((ratTraceFreePoly d k).eval 1)⁻¹ * ratTraceFreePoly d k := by rfl

/-- Exact polynomial bridge identifying `(ratNormalizedTraceFreePoly d k).map (Rat.castHom ℝ)`
with `normalizedTraceFreePoly d k`. -/
theorem map_ratNormalizedTraceFreePoly (d k : ℕ) :
    (ratNormalizedTraceFreePoly d k).map (Rat.castHom ℝ) = normalizedTraceFreePoly d k := by
  rw [ratNormalizedTraceFreePoly_def, normalizedTraceFreePoly_def, Polynomial.map_mul,
    Polynomial.map_C, map_ratTraceFreePoly, Rat.coe_castHom, Rat.cast_inv,
    rat_cast_eval_ratTraceFreePoly, Rat.cast_one]

/-- Unit evaluation `(ratNormalizedTraceFreePoly d k).eval 1 = 1` for `2 ≤ d`. -/
@[simp]
theorem ratNormalizedTraceFreePoly_eval_one {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    (ratNormalizedTraceFreePoly d k).eval 1 = 1 := by
  rw [ratNormalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C]
  exact inv_mul_cancel₀ (ratTraceFreePoly_eval_one_pos hd k).ne'

/-- Weighted sum-of-squares polynomial `∑ (w, p) ∈ terms, C w * p ^ 2` over `ℚ`. -/
noncomputable def evalWeightedSOS (terms : List (ℚ × Polynomial ℚ)) : Polynomial ℚ :=
  (terms.map fun wp ↦ Polynomial.C wp.1 * wp.2 ^ 2).sum

/-- Definitional expansion of `PaperLib.EuclideanGeometry.evalWeightedSOS`. -/
theorem evalWeightedSOS_def (terms : List (ℚ × Polynomial ℚ)) :
    evalWeightedSOS terms = (terms.map fun wp ↦ Polynomial.C wp.1 * wp.2 ^ 2).sum := by rfl

/-- Empty weighted sum-of-squares polynomial evaluates to `0`. -/
@[simp] theorem evalWeightedSOS_nil : evalWeightedSOS [] = 0 := by rfl

/-- Cons step for `PaperLib.EuclideanGeometry.evalWeightedSOS`. -/
@[simp] theorem evalWeightedSOS_cons (wp : ℚ × Polynomial ℚ) (terms : List (ℚ × Polynomial ℚ)) :
    evalWeightedSOS (wp :: terms) = Polynomial.C wp.1 * wp.2 ^ 2 + evalWeightedSOS terms := by rfl

/-- Nonnegativity of `evalWeightedSOS` cast to `ℝ` whenever every weight is nonnegative. -/
theorem evalWeightedSOS_eval_real_nonneg (terms : List (ℚ × Polynomial ℚ))
    (hnn : ∀ wp ∈ terms, 0 ≤ wp.1) (t : ℝ) :
    0 ≤ ((evalWeightedSOS terms).map (Rat.castHom ℝ)).eval t := by
  induction terms with
  | nil => simp
  | cons wp rest ih =>
    rw [evalWeightedSOS_cons, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Rat.coe_castHom]
    exact add_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (hnn wp (by simp))) (sq_nonneg _))
      (ih fun q hq ↦ hnn q (by simp [hq]))

/-- Exact rational Delsarte certificate for spherical codes with inner products in `[-1, 1/2]`
in ambient dimension `d` using polynomials of degree at most `m`. -/
@[ext]
structure RatDelsarteCert (d m : ℕ) where
  /-- Nonnegative Gegenbauer coefficients `c_0, ..., c_m`. -/
  coeffs : Fin (m + 1) → ℚ
  /-- Strict positivity of `c_0 > 0`. -/
  coeff0_pos : 0 < coeffs 0
  /-- Nonnegativity of all coefficients `c_k ≥ 0`. -/
  coeffs_nonneg : ∀ k, 0 ≤ coeffs k
  /-- Weighted SOS terms multiplied by `X - 1/2`. -/
  halfLinSOS : List (ℚ × Polynomial ℚ)
  /-- Nonnegativity of weights in `halfLinSOS`. -/
  halfLinSOS_nonneg : ∀ wp ∈ halfLinSOS, 0 ≤ wp.1
  /-- Weighted SOS terms multiplied by `(X + 1) * (X - 1/2)`. -/
  intervalSOS : List (ℚ × Polynomial ℚ)
  /-- Nonnegativity of weights in `intervalSOS`. -/
  intervalSOS_nonneg : ∀ wp ∈ intervalSOS, 0 ≤ wp.1
  /-- Optional negative SOS terms `- ∑ w * p^2`. -/
  constSOS : List (ℚ × Polynomial ℚ) := []
  /-- Nonnegativity of weights in `constSOS`. -/
  constSOS_nonneg : ∀ wp ∈ constSOS, 0 ≤ wp.1 := by simp
  /-- Exact rational polynomial identity certifying `f(t) ≤ 0` on `[-1, 1/2]`. -/
  poly_eq :
    ∑ k : Fin (m + 1), Polynomial.C (coeffs k) * ratNormalizedTraceFreePoly d k.val =
      (Polynomial.X - Polynomial.C (1 / 2)) * evalWeightedSOS halfLinSOS +
        (Polynomial.X + 1) * (Polynomial.X - Polynomial.C (1 / 2)) *
          evalWeightedSOS intervalSOS -
        evalWeightedSOS constSOS

/-- The rational Delsarte polynomial `∑ k, c_k * P_k^{(d)}(t)` attached to `cert`. -/
noncomputable def RatDelsarteCert.evalPoly {d m : ℕ} (cert : RatDelsarteCert d m) : Polynomial ℚ :=
  ∑ k : Fin (m + 1), Polynomial.C (cert.coeffs k) * ratNormalizedTraceFreePoly d k.val

/-- Definitional expansion of `PaperLib.EuclideanGeometry.RatDelsarteCert.evalPoly`. -/
theorem RatDelsarteCert.evalPoly_def {d m : ℕ} (cert : RatDelsarteCert d m) : cert.evalPoly =
    ∑ k : Fin (m + 1), Polynomial.C (cert.coeffs k) * ratNormalizedTraceFreePoly d k.val := by rfl

/-- Evaluation of `cert.evalPoly` at `t = 1` equals `∑ k, cert.coeffs k` when `2 ≤ d`. -/
@[simp]
theorem RatDelsarteCert.evalPoly_eval_one {d m : ℕ} (hd : 2 ≤ d) (cert : RatDelsarteCert d m) :
    cert.evalPoly.eval 1 = ∑ k : Fin (m + 1), cert.coeffs k := by
  rw [RatDelsarteCert.evalPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp [Polynomial.coe_evalRingHom, ratNormalizedTraceFreePoly_eval_one hd]

/-- Real evaluation of `cert.evalPoly` agrees with the real `normalizedTraceFreePoly` sum. -/
theorem RatDelsarteCert.evalPoly_map_real_eval {d m : ℕ} (cert : RatDelsarteCert d m) (t : ℝ) :
    (cert.evalPoly.map (Rat.castHom ℝ)).eval t =
      ∑ k : Fin (m + 1), (cert.coeffs k : ℝ) * (normalizedTraceFreePoly d k.val).eval t := by
  rw [RatDelsarteCert.evalPoly_def, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C,
    map_ratNormalizedTraceFreePoly, Polynomial.eval_mul, Polynomial.eval_C, Rat.coe_castHom]

/-- Certified nonpositivity of `cert.evalPoly` on `Set.Icc (-1 : ℝ) (1 / 2)`. -/
theorem RatDelsarteCert.evalPoly_eval_real_nonpos {d m : ℕ} (cert : RatDelsarteCert d m)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (1 / 2)) :
    (cert.evalPoly.map (Rat.castHom ℝ)).eval t ≤ 0 := by
  rw [RatDelsarteCert.evalPoly_def, cert.poly_eq]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Rat.coe_castHom]
  have hcast : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  rw [hcast]
  have ht1 : 0 ≤ t + 1 := by linarith [ht.1]
  have ht2 : t - 1 / 2 ≤ 0 := by linarith [ht.2]
  have hs1 := evalWeightedSOS_eval_real_nonneg cert.halfLinSOS cert.halfLinSOS_nonneg t
  have hs2 := evalWeightedSOS_eval_real_nonneg cert.intervalSOS cert.intervalSOS_nonneg t
  have hs3 := evalWeightedSOS_eval_real_nonneg cert.constSOS cert.constSOS_nonneg t
  linarith [mul_nonpos_of_nonpos_of_nonneg ht2 hs1,
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht1 ht2) hs2]

/-- Unconditional Delsarte floor upper bound certified by a `RatDelsarteCert`. -/
theorem kissingNumber_le_of_ratDelsarteCert {d m : ℕ} (hd : 2 ≤ d) (cert : RatDelsarteCert d m) :
    kissingNumber d ≤ ⌊(∑ k : Fin (m + 1), cert.coeffs k) / cert.coeffs 0⌋₊ := by
  refine kissingNumber_le_of_unitSphere fun F hnorm hinner ↦ ?_
  let f : ℝ → ℝ := fun t ↦ (cert.evalPoly.map (Rat.castHom ℝ)).eval t
  have hcard := card_le_of_delsarte_poly hd (fun k ↦ (cert.coeffs k : ℝ))
    (Rat.cast_pos.mpr cert.coeff0_pos) (fun k ↦ Rat.cast_nonneg.mpr (cert.coeffs_nonneg k))
    f (fun t ↦ (cert.evalPoly_map_real_eval t).symm)
    (fun t ht ↦ cert.evalPoly_eval_real_nonpos ht) F hnorm hinner
  have hf1 : f 1 = ((∑ k : Fin (m + 1), cert.coeffs k : ℚ) : ℝ) := by
    dsimp only [f]
    rw [← map_one (Rat.castHom ℝ), Polynomial.eval_map_apply, cert.evalPoly_eval_one hd,
      Rat.coe_castHom]
  rw [hf1, ← Rat.cast_div] at hcard
  exact Nat.le_floor (by exact_mod_cast hcard)

/-- Strict rational comparison form of `kissingNumber_le_of_ratDelsarteCert`. -/
theorem kissingNumber_le_of_ratDelsarteCert_of_lt {d m B : ℕ} (hd : 2 ≤ d)
    (cert : RatDelsarteCert d m)
    (hlt : ∑ k : Fin (m + 1), cert.coeffs k < ((B + 1 : ℕ) : ℚ) * cert.coeffs 0) :
    kissingNumber d ≤ B := by
  have hfloor := kissingNumber_le_of_ratDelsarteCert hd cert
  have hq_nn : 0 ≤ (∑ k : Fin (m + 1), cert.coeffs k) / cert.coeffs 0 :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ cert.coeffs_nonneg k) cert.coeff0_pos.le
  have hfl_lt : ⌊(∑ k : Fin (m + 1), cert.coeffs k) / cert.coeffs 0⌋₊ < B + 1 :=
    (Nat.floor_lt hq_nn).mpr ((div_lt_iff₀ cert.coeff0_pos).mpr hlt)
  omega

private lemma ratTraceFreePoly_eval_eq (d k : ℕ) (t : ℚ) :
    (ratTraceFreePoly d k).eval t =
      ∑ r ∈ Finset.range (k / 2 + 1),
        ratTraceFreeCoeff d k r * ((Nat.factorial k : ℚ) /
          ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℚ)) *
          t ^ (k - 2 * r) := by
  rw [ratTraceFreePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [Polynomial.coe_evalRingHom]

/-- Degree-4 rational Delsarte certificate in dimension `2` giving `kissingNumber 2 ≤ 6`. -/
noncomputable def dimTwoDelsarteCert : RatDelsarteCert 2 4 where
  coeffs := ![3 / 8, 3 / 4, 5 / 8, 3 / 8, 1 / 8]
  coeff0_pos := by norm_num
  coeffs_nonneg := fun k ↦ by fin_cases k <;> norm_num
  halfLinSOS := []
  halfLinSOS_nonneg := by simp
  intervalSOS := [(1, Polynomial.X + Polynomial.C (1 / 2))]
  intervalSOS_nonneg := by simp
  poly_eq := by
    refine Polynomial.funext fun t ↦ ?_
    rw [← Polynomial.coe_evalRingHom, map_sum, Fin.sum_univ_five]
    simp only [Polynomial.coe_evalRingHom, ratNormalizedTraceFreePoly_def,
      ratTraceFreePoly_eval_eq, ratTraceFreeCoeff_def, evalWeightedSOS_nil, evalWeightedSOS_cons,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, mul_zero, sub_zero, add_zero,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
    ring

/-- Proof of `kissingNumber 2 ≤ 6` via the exact rational certificate `dimTwoDelsarteCert`. -/
theorem kissingNumber_two_le_six_via_ratCert : kissingNumber 2 ≤ 6 := by
  refine kissingNumber_le_of_ratDelsarteCert_of_lt (by norm_num) dimTwoDelsarteCert ?_
  rw [Fin.sum_univ_five]
  norm_num [dimTwoDelsarteCert]

/-- Degree-4 SOS factor `q(t) = -7/576 - (11/288)t + (59/144)t^2 + (11/8)t^3 + t^4` in the
Odlyzko–Sloane degree-9 certificate for dimension `16`. -/
noncomputable def odlyzkoSloane16Q : Polynomial ℚ :=
  Polynomial.C (-7 / 576) + Polynomial.C (-11 / 288) * Polynomial.X +
    Polynomial.C (59 / 144) * Polynomial.X ^ 2 + Polynomial.C (11 / 8) * Polynomial.X ^ 3 +
    Polynomial.X ^ 4

/-- Definitional expansion of `PaperLib.EuclideanGeometry.odlyzkoSloane16Q`. -/
theorem odlyzkoSloane16Q_def : odlyzkoSloane16Q =
    Polynomial.C (-7 / 576) + Polynomial.C (-11 / 288) * Polynomial.X +
      Polynomial.C (59 / 144) * Polynomial.X ^ 2 + Polynomial.C (11 / 8) * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 := by rfl

/-- Exact Odlyzko–Sloane Gegenbauer coefficients `c_0, ..., c_9` for dimension `16`. -/
def odlyzkoSloane16Coeffs : Fin 10 → ℚ :=
  ![4339 / 9732096, 22097 / 3649536, 349537 / 9732096, 395215 / 2965248, 109259 / 319488,
    5090939 / 7907328, 80427 / 90112, 2358223 / 2635776, 43605 / 73216, 323 / 1664]

/-- Definitional expansion of `PaperLib.EuclideanGeometry.odlyzkoSloane16Coeffs`. -/
theorem odlyzkoSloane16Coeffs_def : odlyzkoSloane16Coeffs =
    ![4339 / 9732096, 22097 / 3649536, 349537 / 9732096, 395215 / 2965248, 109259 / 319488,
      5090939 / 7907328, 80427 / 90112, 2358223 / 2635776, 43605 / 73216, 323 / 1664] := by rfl

private lemma ratNorm16_eval_0_to_4 (t : ℚ) :
    (ratNormalizedTraceFreePoly 16 0).eval t = 1 ∧
    (ratNormalizedTraceFreePoly 16 1).eval t = t ∧
    (ratNormalizedTraceFreePoly 16 2).eval t = (16 * t ^ 2 - 1) / 15 ∧
    (ratNormalizedTraceFreePoly 16 3).eval t = (6 * t ^ 3 - t) / 5 ∧
    (ratNormalizedTraceFreePoly 16 4).eval t = (120 * t ^ 4 - 36 * t ^ 2 + 1) / 85 := by
  simp only [ratNormalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    ratTraceFreePoly_eval_eq, ratTraceFreeCoeff_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  · norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  · norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]; ring
  · norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]; ring
  · norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]; ring

private lemma ratNorm16_eval_5_to_9 (t : ℚ) :
    (ratNormalizedTraceFreePoly 16 5).eval t = (88 * t ^ 5 - 40 * t ^ 3 + 3 * t) / 51 ∧
    (ratNormalizedTraceFreePoly 16 6).eval t =
      (704 * t ^ 6 - 440 * t ^ 4 + 60 * t ^ 2 - 1) / 323 ∧
    (ratNormalizedTraceFreePoly 16 7).eval t =
      (4576 * t ^ 7 - 3696 * t ^ 5 + 770 * t ^ 3 - 35 * t) / 1615 ∧
    (ratNormalizedTraceFreePoly 16 8).eval t =
      (18304 * t ^ 8 - 18304 * t ^ 6 + 5280 * t ^ 4 - 440 * t ^ 2 + 5) / 4845 ∧
    (ratNormalizedTraceFreePoly 16 9).eval t =
      (8320 * t ^ 9 - 9984 * t ^ 7 + 3744 * t ^ 5 - 480 * t ^ 3 + 15 * t) / 1615 := by
  simp only [ratNormalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    ratTraceFreePoly_eval_eq, ratTraceFreeCoeff_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]; ring)

/-- Degree-9 Odlyzko–Sloane rational Delsarte certificate in dimension `16` certifying
`kissingNumber 16 ≤ 8384`. -/
noncomputable def dimSixteenDelsarteCert : RatDelsarteCert 16 9 where
  coeffs := odlyzkoSloane16Coeffs
  coeff0_pos := by norm_num [odlyzkoSloane16Coeffs]
  coeffs_nonneg := fun k ↦ by fin_cases k <;> norm_num [odlyzkoSloane16Coeffs]
  halfLinSOS := [(1, odlyzkoSloane16Q)]
  halfLinSOS_nonneg := by simp
  intervalSOS := []
  intervalSOS_nonneg := by simp
  poly_eq := by
    refine Polynomial.funext fun t ↦ ?_
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Fin.val_zero, Fin.val_succ, add_zero, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, evalWeightedSOS_nil,
      evalWeightedSOS_cons, mul_zero, sub_zero]
    rcases ratNorm16_eval_0_to_4 t with ⟨h0, h1, h2, h3, h4⟩
    rcases ratNorm16_eval_5_to_9 t with ⟨h5, h6, h7, h8, h9⟩
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    simp only [odlyzkoSloane16Coeffs, odlyzkoSloane16Q, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring

/-- **Odlyzko–Sloane Bound in Dimension 16**: `kissingNumber 16 ≤ 8384` verified via the exact
rational certificate `dimSixteenDelsarteCert` (`∑ c / c₀ = 36382500 / 4339 < 8385`). -/
theorem kissingNumber_sixteen_le_8384_via_ratCert : kissingNumber 16 ≤ 8384 := by
  refine kissingNumber_le_of_ratDelsarteCert_of_lt (by norm_num) dimSixteenDelsarteCert ?_
  simp only [dimSixteenDelsarteCert, odlyzkoSloane16Coeffs, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  norm_num

/-- Negative sharpness witness in dimension `2`: the regular hexagon gives `6 ≤ kissingNumber 2`,
so no `RatDelsarteCert 2 m` can satisfy `∑ k, cert.coeffs k < 6 * cert.coeffs 0`. -/
theorem not_ratDelsarteCert_dim2_coeffSum_lt_six :
    ¬ ∃ (m : ℕ) (cert : RatDelsarteCert 2 m),
      ∑ k : Fin (m + 1), cert.coeffs k < 6 * cert.coeffs 0 := by
  rintro ⟨m, cert, hlt⟩
  have hle : kissingNumber 2 ≤ 5 :=
    kissingNumber_le_of_ratDelsarteCert_of_lt (by norm_num) cert (by simpa using hlt)
  -- Step 1: construct the six unit vertices of a regular hexagon in `ℝ^2`.
  let s : ℝ := Real.sqrt 3 / 2
  have hs2 : s * s = 3 / 4 := by
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    dsimp only [s]
    linarith [show (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) =
      (Real.sqrt 3 * Real.sqrt 3) / 4 by ring]
  let hexPts : Fin 6 → Fin 2 → ℝ :=
    ![![1, 0], ![1 / 2, s], ![-1 / 2, s], ![-1, 0], ![-1 / 2, -s], ![1 / 2, -s]]
  let hex : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 (hexPts k)
  -- Step 2: check unit norms and pairwise inner products `≤ 1 / 2` to obtain `6 ≤ kissingNumber 2`.
  have hnorm : ∀ i : Fin 6, ‖hex i‖ = 1 := fun i ↦ by
    have hsq : ‖hex i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> simp [hex, hexPts, Real.norm_eq_abs, sq]
      all_goals nlinarith [hs2]
    nlinarith [norm_nonneg (hex i)]
  have hinner : ∀ i j : Fin 6, i ≠ j → ⟪hex i, hex j⟫_ℝ ≤ 1 / 2 := fun i j hij ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [hex, hexPts]
    all_goals linarith [hs2]
  have hge6 : 6 ≤ kissingNumber 2 := by
    simpa using le_kissingNumber_of_unitSphere hex hnorm hinner
  omega

/-- Negative sharpness witness for interval nonpositivity: `c = ![1, 1]` in dimension `2`
satisfies `0 < c 0`, `∀ k, 0 ≤ c k`, and `(∑ k, c k) / c 0 = 2 < 6`, yet fails `f(t) ≤ 0` on
`[-1, 1/2]` since its value at `t = 0` is `1 > 0`. -/
theorem not_nonpos_on_interval_of_linear_dim2_combo :
    let c : Fin 2 → ℚ := ![1, 1]
    0 < c 0 ∧ (∀ k, 0 ≤ c k) ∧ (∑ k : Fin 2, c k) / c 0 = 2 ∧
      (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (1 / 2) ∧
      (0 : ℝ) < ∑ k : Fin 2, (c k : ℝ) * (normalizedTraceFreePoly 2 k.val).eval 0 := by
  intro c
  refine ⟨by norm_num [c], fun k ↦ by fin_cases k <;> norm_num [c],
    by rw [Fin.sum_univ_two]; norm_num [c], ⟨by norm_num, by norm_num⟩, ?_⟩
  have h0 : (normalizedTraceFreePoly 2 0).eval 0 = 1 := by
    rw [← map_ratNormalizedTraceFreePoly 2 0, ← map_zero (Rat.castHom ℝ),
      Polynomial.eval_map_apply]
    simp [ratNormalizedTraceFreePoly_def, ratTraceFreePoly_eval_eq, ratTraceFreeCoeff_def]
  have h1 : (normalizedTraceFreePoly 2 1).eval 0 = 0 := by
    rw [← map_ratNormalizedTraceFreePoly 2 1, ← map_zero (Rat.castHom ℝ),
      Polynomial.eval_map_apply]
    simp [ratNormalizedTraceFreePoly_def, ratTraceFreePoly_eval_eq, ratTraceFreeCoeff_def]
  rw [Fin.sum_univ_two]
  simp [c, h0, h1]

end RationalDelsarte

end PaperLib.EuclideanGeometry
