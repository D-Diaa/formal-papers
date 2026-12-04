/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Complex-Analytic Convergence of the Rankin-Selberg Cauchy Identity

Complex-analytic convergence of the Schur-polynomial Cauchy identity over `ℂ` on the open spectral
polydisc `max_{i,j} ‖αᵢ βⱼ X‖ < 1`, both grouped by homogeneous degree `d : ℕ` and summed
unconditionally over the countable cone `{μ : YoungDiagram // μ.colLen 0 ≤ min n m}` of row-bounded
Young diagrams.

In the local unramified Rankin-Selberg theory for `GL_n × GL_m`, evaluating spherical Whittaker
functions on dominant coweights via the Casselman-Shalika formula expresses the local zeta integral
as the Schur series `∑_μ s_μ(α) s_μ(β) X^{|μ|}` at `X = q_v^{-s}` for complex Satake tuples `α`
and `β`. Using the semistandard-tableau expansion of `TauCeti.diagramSchurPoly`, we prove Kostka
nonnegativity over `ℝ≥0`, complex norm majorization `‖s_μ(α)‖ ≤ s_μ(‖α‖)`, degree-`|μ|` scaling,
and conjugation equivariance, then establish finite-product geometric summation for complete
homogeneous symmetric polynomials `MvPolynomial.hsymm`, the degree-grouped complex Cauchy identity,
unconditional diagram-indexed summability and Euler-product evaluation, Hermitian self-pairing
positivity, explicit `GL_2 × GL_2` and `GL_3 × GL_2` unitary Satake witnesses, and divergence
sharpness on the boundary of the spectral polydisc under standard Lean axioms.

## Main declarations

- `Automorphic.AnalyticCauchyConvergence.IsInCauchyPolydisc`: open spectral polydisc condition
  `∀ i j, ‖alpha i * beta j * X‖ < 1`.
- `Automorphic.AnalyticCauchyConvergence.cauchyEulerDenom`,
  `Automorphic.AnalyticCauchyConvergence.cauchySchurTerm`,
  `Automorphic.AnalyticCauchyConvergence.cauchySchurMajorant`: local Rankin-Selberg Euler
  denominator, complex Cauchy-Schur summand, and nonnegative real majorant.
- `Automorphic.AnalyticCauchyConvergence.eval_diagramSchurPoly_nonneg`,
  `Automorphic.AnalyticCauchyConvergence.norm_eval_diagramSchurPoly_le`,
  `Automorphic.AnalyticCauchyConvergence.eval_const_mul_diagramSchurPoly`,
  `Automorphic.AnalyticCauchyConvergence.norm_eval_diagramSchurPoly_mul_le`: Kostka-tableau
  positivity, triangle-inequality majorization, and homogeneity scaling.
- `Automorphic.AnalyticCauchyConvergence.summable_eval_hsymm_of_norm_lt_one`,
  `Automorphic.AnalyticCauchyConvergence.tsum_eval_hsymm_eq_inv_prod`,
  `Automorphic.AnalyticCauchyConvergence.tsum_degreeCauchy_eq_inv_prod`: finite-product geometric
  `tsum` for `MvPolynomial.hsymm` and degree-grouped analytic Cauchy identity.
- `Automorphic.AnalyticCauchyConvergence.boundedColLenSigmaEquiv`,
  `Automorphic.AnalyticCauchyConvergence.summable_cauchySchurTerm`,
  `Automorphic.AnalyticCauchyConvergence.tsum_cauchySchur_eq_inv_prod`: countable fiber equivalence
  and unconditional diagram-indexed analytic Cauchy identity over
  `{μ : YoungDiagram // μ.colLen 0 ≤ min n m}`.
- `Automorphic.AnalyticCauchyConvergence.one_le_re_inv_prod_hermitian`,
  `Automorphic.AnalyticCauchyConvergence.tsum_cauchySchur_gl2_witness`,
  `Automorphic.AnalyticCauchyConvergence.tsum_cauchySchur_gl3_gl2_witness`,
  `Automorphic.AnalyticCauchyConvergence.boundary_ones_denom_zero_and_not_summable`: Hermitian
  positivity, explicit `GL_2 × GL_2` and `GL_3 × GL_2` witnesses, and polydisc boundary sharpness.

## References

- D. Bump (1997), *Automorphic Forms and Representations*, Cambridge Studies in Advanced
  Mathematics 55, Cambridge University Press, §4.7.
- H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika (1983), "Rankin-Selberg convolutions",
  *Amer. J. Math.* 105, 367-464.
- I. G. Macdonald (1995), *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University
  Press, Ch. I, §4.
-/

public section

namespace PaperLib.Automorphic.AnalyticCauchyConvergence

open Finset Filter MvPolynomial
open scoped Topology

/-! ### 1. Open Cauchy Spectral Polydisc and Basic Invariance -/

/-- Open spectral polydisc condition for the complex `GL_n × GL_m` Rankin-Selberg Cauchy series:
every pairwise Satake-eigenvalue product `alpha i * beta j * X` has complex norm strictly less
than `1`. -/
@[expose]
def IsInCauchyPolydisc {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ) : Prop :=
  ∀ (i : Fin n) (j : Fin m), ‖alpha i * beta j * X‖ < 1

/-- Definitional unfolding of `IsInCauchyPolydisc`. -/
theorem isInCauchyPolydisc_def {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ) :
    IsInCauchyPolydisc alpha beta X ↔ ∀ (i : Fin n) (j : Fin m), ‖alpha i * beta j * X‖ < 1 :=
  Iff.rfl

theorem isInCauchyPolydisc_iff {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ} :
    IsInCauchyPolydisc alpha beta X ↔ ∀ (i : Fin n) (j : Fin m), ‖alpha i * beta j * X‖ < 1 :=
  Iff.rfl

/-- Local Rankin-Selberg Euler denominator `∏_{i, j} (1 - α_i β_j X)`. -/
@[expose]
noncomputable def cauchyEulerDenom {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ)
    (X : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - alpha i * beta j * X)

/-- Definitional unfolding of `cauchyEulerDenom`. -/
theorem cauchyEulerDenom_def {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ) :
    cauchyEulerDenom alpha beta X = ∏ i : Fin n, ∏ j : Fin m, (1 - alpha i * beta j * X) :=
  rfl

/-- Complex Cauchy-Schur summand `s_μ(α) s_μ(β) X^{|μ|}` attached to a Young diagram `μ`. -/
@[expose]
noncomputable def cauchySchurTerm {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ)
    (μ : YoungDiagram) : ℂ :=
  MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ) *
    MvPolynomial.eval beta (TauCeti.diagramSchurPoly m ℂ μ) *
    X ^ μ.card

/-- Definitional unfolding of `cauchySchurTerm`. -/
theorem cauchySchurTerm_def {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ)
    (μ : YoungDiagram) :
    cauchySchurTerm alpha beta X μ =
      MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ) *
        MvPolynomial.eval beta (TauCeti.diagramSchurPoly m ℂ μ) *
        X ^ μ.card :=
  rfl

private lemma card_bot_youngDiagram : (⊥ : YoungDiagram).card = 0 := by
  rw [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty]

private lemma colLen_bot_zero : (⊥ : YoungDiagram).colLen 0 = 0 := by
  by_contra hne
  have hpos : 0 < (⊥ : YoungDiagram).colLen 0 := Nat.pos_of_ne_zero hne
  have hmem : (0, 0) ∈ (⊥ : YoungDiagram) := YoungDiagram.mem_iff_lt_colLen.mpr hpos
  rw [← YoungDiagram.mem_cells, YoungDiagram.cells_bot] at hmem
  exact Finset.notMem_empty (0, 0) hmem

@[simp]
theorem cauchySchurTerm_bot {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ) :
    cauchySchurTerm alpha beta X (⊥ : YoungDiagram) = 1 := by
  simp [cauchySchurTerm, card_bot_youngDiagram]

/-- Nonnegative real majorant `s_μ(‖α‖) s_μ(‖β‖) ‖X‖^{|μ|}` of `cauchySchurTerm`. -/
@[expose]
noncomputable def cauchySchurMajorant {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ)
    (μ : YoungDiagram) : ℝ :=
  MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ) *
    MvPolynomial.eval (fun j ↦ ‖beta j‖) (TauCeti.diagramSchurPoly m ℝ μ) *
    ‖X‖ ^ μ.card

/-- Definitional unfolding of `cauchySchurMajorant`. -/
theorem cauchySchurMajorant_def {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ)
    (μ : YoungDiagram) :
    cauchySchurMajorant alpha beta X μ =
      MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ) *
        MvPolynomial.eval (fun j ↦ ‖beta j‖) (TauCeti.diagramSchurPoly m ℝ μ) *
        ‖X‖ ^ μ.card :=
  rfl

@[simp]
theorem cauchySchurMajorant_bot {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ) :
    cauchySchurMajorant alpha beta X (⊥ : YoungDiagram) = 1 := by
  simp [cauchySchurMajorant, card_bot_youngDiagram]

/-- Setting the auxiliary complex variable `X = 0` places any Satake pair inside the open Cauchy
spectral polydisc. -/
theorem isInCauchyPolydisc_zero_right {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) :
    IsInCauchyPolydisc alpha beta 0 := by
  intro i j
  simp

/-- Setting the first Satake tuple to `0` places `(0, beta, X)` inside the open Cauchy spectral
polydisc for every `X`. -/
theorem isInCauchyPolydisc_zero_left {n m : ℕ} (beta : Fin m → ℂ) (X : ℂ) :
    IsInCauchyPolydisc (0 : Fin n → ℂ) beta X := by
  intro i j
  simp

/-- Swapping the two Satake tuples preserves `IsInCauchyPolydisc`. -/
theorem IsInCauchyPolydisc.symm {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (h : IsInCauchyPolydisc alpha beta X) :
    IsInCauchyPolydisc beta alpha X := by
  intro j i
  have hij := h i j
  have heq : beta j * alpha i * X = alpha i * beta j * X := by
    ring
  rw [heq]
  exact hij

/-- Simultaneous complex conjugation of `(alpha, beta, X)` preserves `IsInCauchyPolydisc`. -/
theorem IsInCauchyPolydisc.conj {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (h : IsInCauchyPolydisc alpha beta X) :
    IsInCauchyPolydisc (fun i ↦ starRingEnd ℂ (alpha i)) (fun j ↦ starRingEnd ℂ (beta j))
      (starRingEnd ℂ X) := by
  intro i j
  have hij := h i j
  rw [← map_mul, ← map_mul, Complex.norm_conj]
  exact hij

/-- Shrinking the spectral variable in complex modulus preserves `IsInCauchyPolydisc`. -/
theorem IsInCauchyPolydisc.of_norm_le {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ}
    {X Y : ℂ} (h : IsInCauchyPolydisc alpha beta X) (hYX : ‖Y‖ ≤ ‖X‖) :
    IsInCauchyPolydisc alpha beta Y := by
  intro i j
  calc
    ‖alpha i * beta j * Y‖ = ‖alpha i * beta j‖ * ‖Y‖ := norm_mul _ _
    _ ≤ ‖alpha i * beta j‖ * ‖X‖ :=
      mul_le_mul_of_nonneg_left hYX (norm_nonneg _)
    _ = ‖alpha i * beta j * X‖ := (norm_mul _ _).symm
    _ < 1 := h i j

/-- Uniform archimedean bounds `‖alpha i‖ ≤ A`, `‖beta j‖ ≤ B`, and `A * B * ‖X‖ < 1` imply
membership in `IsInCauchyPolydisc`. -/
theorem isInCauchyPolydisc_of_norm_bound {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ}
    {X : ℂ} {A B : ℝ} (hA : ∀ i, ‖alpha i‖ ≤ A) (hB : ∀ j, ‖beta j‖ ≤ B)
    (hABX : A * B * ‖X‖ < 1) :
    IsInCauchyPolydisc alpha beta X := by
  intro i j
  have hA0 : 0 ≤ A := (norm_nonneg (alpha i)).trans (hA i)
  have h1 : ‖alpha i‖ * ‖beta j‖ ≤ A * B :=
    mul_le_mul (hA i) (hB j) (norm_nonneg (beta j)) hA0
  calc
    ‖alpha i * beta j * X‖ = ‖alpha i‖ * ‖beta j‖ * ‖X‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ A * B * ‖X‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg X)
    _ < 1 := hABX

/-- A complex number of norm strictly less than `1` satisfies `1 - w ≠ 0`. -/
private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro hsub
  have hw1 : w = 1 := (sub_eq_zero.mp hsub).symm
  rw [hw1, norm_one] at hw
  exact lt_irrefl (1 : ℝ) hw

/-- Every pairwise Euler factor `1 - alpha i * beta j * X` is nonzero on the open spectral
polydisc. -/
theorem IsInCauchyPolydisc.one_sub_ne_zero {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ}
    {X : ℂ} (h : IsInCauchyPolydisc alpha beta X) (i : Fin n) (j : Fin m) :
    1 - alpha i * beta j * X ≠ 0 :=
  one_sub_ne_zero_of_norm_lt_one (h i j)

/-- The local Rankin-Selberg Euler denominator `∏ i, ∏ j, (1 - alpha i * beta j * X)` is nonzero
everywhere on `IsInCauchyPolydisc`. -/
theorem IsInCauchyPolydisc.prod_one_sub_ne_zero {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ}
    {X : ℂ} (h : IsInCauchyPolydisc alpha beta X) :
    (∏ i : Fin n, ∏ j : Fin m, (1 - alpha i * beta j * X)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i _
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j _
  exact h.one_sub_ne_zero i j

/-- The reciprocal Euler factor `(∏ i, ∏ j, (1 - alpha i * beta j * X))⁻¹` is non-vanishing
everywhere on `IsInCauchyPolydisc`. -/
theorem IsInCauchyPolydisc.inv_prod_one_sub_ne_zero {n m : ℕ} {alpha : Fin n → ℂ}
    {beta : Fin m → ℂ} {X : ℂ} (h : IsInCauchyPolydisc alpha beta X) :
    (∏ i : Fin n, ∏ j : Fin m, (1 - alpha i * beta j * X))⁻¹ ≠ 0 :=
  inv_ne_zero h.prod_one_sub_ne_zero

/-! ### 2. Kostka-Tableau Positivity, Homogeneity, and Norm Majorization -/

/-- Evaluating a diagram-indexed Schur polynomial at nonnegative real parameters yields a
nonnegative real number, since every semistandard tableau contributes a nonnegative monomial. -/
theorem eval_diagramSchurPoly_nonneg {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (μ : YoungDiagram) :
    0 ≤ MvPolynomial.eval r (TauCeti.diagramSchurPoly n ℝ μ) := by
  rw [TauCeti.eval_diagramSchurPoly]
  refine Finset.sum_nonneg ?_
  intro T _
  refine Finset.prod_nonneg ?_
  intro i _
  exact pow_nonneg (hr i) _

/-- Evaluating a partition-indexed Schur polynomial on any finite alphabet at nonnegative real
parameters yields a nonnegative real number. -/
theorem eval_schurPoly_nonneg {σ : Type*} [Fintype σ] {d : ℕ} {r : σ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (μ : d.Partition) :
    0 ≤ MvPolynomial.eval r (TauCeti.schurPoly σ ℝ μ) := by
  rw [TauCeti.schurPoly_eq_rename, MvPolynomial.eval_rename]
  refine eval_diagramSchurPoly_nonneg ?_ (YoungDiagram.ofPartition μ)
  intro i
  exact hr ((Fintype.equivFin σ).symm i)

/-- Triangle-inequality majorization for diagram-indexed Schur polynomials: for any complex tuple
`alpha : Fin n → ℂ`, `‖s_μ(alpha)‖ ≤ s_μ(fun i ↦ ‖alpha i‖)`. -/
theorem norm_eval_diagramSchurPoly_le {n : ℕ} (alpha : Fin n → ℂ) (μ : YoungDiagram) :
    ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ)‖ ≤
      MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ) := by
  rw [TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro T _
  rw [norm_prod]
  refine le_of_eq ?_
  refine Finset.prod_congr rfl ?_
  intro i _
  exact norm_pow (alpha i) (TauCeti.BoundedSSYT.weight T i)

/-- Triangle-inequality majorization for partition-indexed Schur polynomials on any finite
alphabet. -/
theorem norm_eval_schurPoly_le {σ : Type*} [Fintype σ] {d : ℕ} (alpha : σ → ℂ)
    (μ : d.Partition) :
    ‖MvPolynomial.eval alpha (TauCeti.schurPoly σ ℂ μ)‖ ≤
      MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.schurPoly σ ℝ μ) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.schurPoly_eq_rename, MvPolynomial.eval_rename,
    MvPolynomial.eval_rename]
  exact norm_eval_diagramSchurPoly_le (alpha ∘ (Fintype.equivFin σ).symm)
    (YoungDiagram.ofPartition μ)

/-- Degree-`μ.card` homogeneity scaling of a complex diagram-indexed Schur polynomial. -/
theorem eval_const_mul_diagramSchurPoly {n : ℕ} (c : ℂ) (alpha : Fin n → ℂ)
    (μ : YoungDiagram) :
    MvPolynomial.eval (fun i ↦ c * alpha i) (TauCeti.diagramSchurPoly n ℂ μ) =
      c ^ μ.card * MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ) := by
  simpa only [Pi.smul_def, smul_eq_mul] using
    (TauCeti.isHomogeneous_diagramSchurPoly (N := n) (R := ℂ) (μ := μ)).eval_smul c alpha

/-- Complex conjugation commutes with evaluation of diagram-indexed Schur polynomials because every
Kostka coefficient is a natural number. -/
theorem star_eval_diagramSchurPoly {n : ℕ} (alpha : Fin n → ℂ) (μ : YoungDiagram) :
    starRingEnd ℂ (MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ)) =
      MvPolynomial.eval (fun i ↦ starRingEnd ℂ (alpha i)) (TauCeti.diagramSchurPoly n ℂ μ) := by
  rw [TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly, map_sum]
  refine Finset.sum_congr rfl ?_
  intro T _
  rw [map_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  exact map_pow (starRingEnd ℂ) (alpha i) (TauCeti.BoundedSSYT.weight T i)

/-- Embedding `ℝ ↪ ℂ` commutes with evaluation of diagram-indexed Schur polynomials. -/
theorem ofReal_eval_diagramSchurPoly {n : ℕ} (r : Fin n → ℝ) (μ : YoungDiagram) :
    ((MvPolynomial.eval r (TauCeti.diagramSchurPoly n ℝ μ) : ℝ) : ℂ) =
      MvPolynomial.eval (fun i ↦ (r i : ℂ)) (TauCeti.diagramSchurPoly n ℂ μ) := by
  rw [TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly, Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro T _
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  exact Complex.ofReal_pow (r i) (TauCeti.BoundedSSYT.weight T i)

/-- Every real Cauchy-Schur majorant `s_μ(‖α‖) s_μ(‖β‖) ‖X‖^{|μ|}` is nonnegative. -/
theorem cauchySchurMajorant_nonneg {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ) (X : ℂ)
    (μ : YoungDiagram) :
    0 ≤ cauchySchurMajorant alpha beta X μ := by
  rw [cauchySchurMajorant_def]
  have h1 : 0 ≤ MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ) :=
    eval_diagramSchurPoly_nonneg (fun i ↦ norm_nonneg (alpha i)) μ
  have h2 : 0 ≤ MvPolynomial.eval (fun j ↦ ‖beta j‖) (TauCeti.diagramSchurPoly m ℝ μ) :=
    eval_diagramSchurPoly_nonneg (fun j ↦ norm_nonneg (beta j)) μ
  exact mul_nonneg (mul_nonneg h1 h2) (pow_nonneg (norm_nonneg X) μ.card)

/-- Pointwise norm majorization of the complex Cauchy-Schur summand `s_μ(α) s_μ(β) X^{|μ|}` by
its nonnegative real counterpart `s_μ(‖α‖) s_μ(‖β‖) ‖X‖^{|μ|}`. -/
theorem norm_eval_diagramSchurPoly_mul_le {n m : ℕ} (alpha : Fin n → ℂ) (beta : Fin m → ℂ)
    (X : ℂ) (μ : YoungDiagram) :
    ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ) *
        MvPolynomial.eval beta (TauCeti.diagramSchurPoly m ℂ μ) *
        X ^ μ.card‖ ≤
      MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ) *
        MvPolynomial.eval (fun j ↦ ‖beta j‖) (TauCeti.diagramSchurPoly m ℝ μ) *
        ‖X‖ ^ μ.card := by
  have hα := norm_eval_diagramSchurPoly_le alpha μ
  have hβ := norm_eval_diagramSchurPoly_le beta μ
  have hα0 : 0 ≤ MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ) :=
    eval_diagramSchurPoly_nonneg (fun i ↦ norm_nonneg (alpha i)) μ
  have hmul :
      ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ)‖ *
          ‖MvPolynomial.eval beta (TauCeti.diagramSchurPoly m ℂ μ)‖ ≤
        MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ) *
          MvPolynomial.eval (fun j ↦ ‖beta j‖) (TauCeti.diagramSchurPoly m ℝ μ) :=
    mul_le_mul hα hβ (norm_nonneg _) hα0
  rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right hmul (pow_nonneg (norm_nonneg X) μ.card)

/-! ### 3. Finite-Product Geometric Series and Degree-Grouped Cauchy Identity -/

/-- Degree-`d` homogeneous monomial sum restricted to a finite subset `s : Finset ι`. -/
private def finsetHsymmSum {ι R : Type*} [DecidableEq ι] [CommSemiring R] (s : Finset ι)
    (z : ι → R) (d : ℕ) : R :=
  ∑ γ ∈ s.piAntidiag d, ∏ p ∈ s, z p ^ γ p

private lemma finsetHsymmSum_empty {ι R : Type*} [DecidableEq ι] [CommSemiring R] (z : ι → R)
    (d : ℕ) :
    finsetHsymmSum (∅ : Finset ι) z d = if d = 0 then 1 else 0 := by
  unfold finsetHsymmSum
  split_ifs with hd
  · subst hd
    rw [Finset.piAntidiag_empty_zero, Finset.sum_singleton, Finset.prod_empty]
  · rw [Finset.piAntidiag_empty_of_ne_zero hd, Finset.sum_empty]

private lemma finsetHsymmSum_cons {ι R : Type*} [DecidableEq ι] [CommSemiring R] {a : ι}
    {s : Finset ι} (ha : a ∉ s) (z : ι → R) (d : ℕ) :
    finsetHsymmSum (Finset.cons a s ha) z d =
      ∑ kl ∈ Finset.antidiagonal d, z a ^ kl.1 * finsetHsymmSum s z kl.2 := by
  unfold finsetHsymmSum
  rw [Finset.piAntidiag_cons ha d, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hγa : γ a = 0 := by
    by_contra hne
    exact ha ((Finset.mem_piAntidiag.mp hγ).2 a hne)
  rw [Finset.prod_cons]
  simp only [addRightEmbedding_apply, Pi.add_apply, hγa, zero_add, ↓reduceIte]
  refine congrArg (z a ^ kl.1 * ·) (Finset.prod_congr rfl fun p hp ↦ ?_)
  have hpa : p ≠ a := fun heq ↦ ha (heq ▸ hp)
  simp [hpa]

private lemma eval_hsymm_eq_finsetHsymmSum_univ {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (z : ι → R) (d : ℕ) :
    MvPolynomial.eval z (MvPolynomial.hsymm ι R d) =
      finsetHsymmSum (Finset.univ : Finset ι) z d := by
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
  unfold finsetHsymmSum
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [map_pow, MvPolynomial.eval_X]

private lemma summable_norm_geometric_complex {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun k : ℕ ↦ ‖w ^ k‖) := by
  simp only [norm_pow]
  refine summable_geometric_iff_norm_lt_one.mpr ?_
  rwa [Real.norm_of_nonneg (norm_nonneg w)]

private lemma summable_and_tsum_finsetHsymmSum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {z : ι → ℂ} (hz : ∀ p ∈ s, ‖z p‖ < 1) :
    Summable (fun d : ℕ ↦ ‖finsetHsymmSum s z d‖) ∧
      ∑' d : ℕ, finsetHsymmSum s z d = ∏ p ∈ s, (1 - z p)⁻¹ := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun d hd ↦ ?_, ?_⟩
    · have hd0 : d ≠ 0 := Finset.notMem_singleton.mp hd
      simp [finsetHsymmSum_empty, hd0]
    · rw [tsum_eq_single 0]
      · simp [finsetHsymmSum_empty]
      · intro d hd
        simp [finsetHsymmSum_empty, hd]
  | cons a s ha ih =>
    have hza : ‖z a‖ < 1 := hz a (Finset.mem_cons_self a s)
    obtain ⟨hsum_s, htsum_s⟩ := ih fun p hp ↦ hz p (Finset.mem_cons.mpr (Or.inr hp))
    have hgeom : Summable (fun k : ℕ ↦ ‖z a ^ k‖) := summable_norm_geometric_complex hza
    have hstep := finsetHsymmSum_cons ha z
    constructor
    · simp only [hstep]
      exact summable_norm_sum_mul_antidiagonal_of_summable_norm hgeom hsum_s
    · simp only [hstep]
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hgeom hsum_s]
      rw [tsum_geometric_of_norm_lt_one hza, htsum_s, Finset.prod_cons]

/-- For any finite index type `ι` and complex family `z : ι → ℂ` inside the open unit polydisc
`∀ p, ‖z p‖ < 1`, the norms `‖eval z (hsymm ι ℂ d)‖` form a summable series over `d : ℕ`. -/
theorem summable_norm_eval_hsymm_of_norm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℂ} (hz : ∀ p : ι, ‖z p‖ < 1) :
    Summable (fun d : ℕ ↦ ‖MvPolynomial.eval z (MvPolynomial.hsymm ι ℂ d)‖) := by
  simp only [eval_hsymm_eq_finsetHsymmSum_univ]
  exact (summable_and_tsum_finsetHsymmSum Finset.univ (fun p _ ↦ hz p)).1

/-- For any finite index type `ι` and complex family `z : ι → ℂ` with `∀ p, ‖z p‖ < 1`, the
series `d ↦ eval z (hsymm ι ℂ d)` is unconditionally summable in `ℂ`. -/
theorem summable_eval_hsymm_of_norm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℂ} (hz : ∀ p : ι, ‖z p‖ < 1) :
    Summable (fun d : ℕ ↦ MvPolynomial.eval z (MvPolynomial.hsymm ι ℂ d)) :=
  (summable_norm_eval_hsymm_of_norm_lt_one hz).of_norm

/-- Generating-series evaluation of complete homogeneous symmetric polynomials on the open unit
polydisc: `∑' d : ℕ, eval z (hsymm ι ℂ d) = ∏ p : ι, (1 - z p)⁻¹`. -/
theorem tsum_eval_hsymm_eq_prod_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℂ} (hz : ∀ p : ι, ‖z p‖ < 1) :
    ∑' d : ℕ, MvPolynomial.eval z (MvPolynomial.hsymm ι ℂ d) =
      ∏ p : ι, (1 - z p)⁻¹ := by
  simp only [eval_hsymm_eq_finsetHsymmSum_univ]
  exact (summable_and_tsum_finsetHsymmSum Finset.univ (fun p _ ↦ hz p)).2

/-- Generating-series evaluation of complete homogeneous symmetric polynomials written as the
reciprocal of the finite Euler product `(∏ p : ι, (1 - z p))⁻¹`. -/
theorem tsum_eval_hsymm_eq_inv_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℂ} (hz : ∀ p : ι, ‖z p‖ < 1) :
    ∑' d : ℕ, MvPolynomial.eval z (MvPolynomial.hsymm ι ℂ d) =
      (∏ p : ι, (1 - z p))⁻¹ := by
  rw [tsum_eval_hsymm_eq_prod_inv hz, Finset.prod_inv_distrib]

private lemma ofReal_eval_hsymm {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) (d : ℕ) :
    ((MvPolynomial.eval r (MvPolynomial.hsymm ι ℝ d) : ℝ) : ℂ) =
      MvPolynomial.eval (fun p ↦ (r p : ℂ)) (MvPolynomial.hsymm ι ℂ d) := by
  rw [TauCeti.eval_hsymm, TauCeti.eval_hsymm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change Complex.ofRealHom ((Multiset.map r ↑s).prod) = _
  rw [map_multiset_prod, Multiset.map_map]
  rfl

private lemma summable_eval_hsymm_real_of_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p < 1) :
    Summable (fun d : ℕ ↦ MvPolynomial.eval r (MvPolynomial.hsymm ι ℝ d)) := by
  have hz : ∀ p : ι, ‖(r p : ℂ)‖ < 1 := fun p ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr0 p)]
    exact hr1 p
  have hc : Summable (fun d : ℕ ↦ ((MvPolynomial.eval r (MvPolynomial.hsymm ι ℝ d) : ℝ) : ℂ)) := by
    simp only [ofReal_eval_hsymm]
    exact summable_eval_hsymm_of_norm_lt_one hz
  exact Complex.summable_ofReal.mp hc

private lemma tsum_eval_hsymm_real_eq_inv_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p < 1) :
    ∑' d : ℕ, MvPolynomial.eval r (MvPolynomial.hsymm ι ℝ d) =
      (∏ p : ι, (1 - r p))⁻¹ := by
  have hz : ∀ p : ι, ‖(r p : ℂ)‖ < 1 := fun p ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr0 p)]
    exact hr1 p
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_tsum]
  simp only [ofReal_eval_hsymm]
  rw [tsum_eval_hsymm_eq_inv_prod hz, Complex.ofReal_inv, Complex.ofReal_prod]
  simp

/-- Homogeneous-degree `d` algebraic Cauchy identity scaled by `X ^ d` over any commutative
semiring `R`: `(∑_{μ ⊢ d} s_μ(f) s_μ(g)) X^d = h_d(f_i g_j X)`. -/
theorem sum_eval_schurPoly_mul_eq_eval_hsymm {n m : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → R) (g : Fin m → R) (X : R) (d : ℕ) :
    (∑ μ : d.Partition,
        MvPolynomial.eval f (TauCeti.schurPoly (Fin n) R μ) *
          MvPolynomial.eval g (TauCeti.schurPoly (Fin m) R μ)) * X ^ d =
      MvPolynomial.eval (fun p : Fin n × Fin m ↦ f p.1 * g p.2 * X)
        (MvPolynomial.hsymm (Fin n × Fin m) R d) := by
  have hbase :=
    TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly (R := R) (S := R) f g d
  simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] at hbase
  rw [hbase]
  have hscale :=
    (MvPolynomial.isHomogeneous_hsymm (σ := Fin n × Fin m) (R := R) d).eval_smul X
      (fun p : Fin n × Fin m ↦ f p.1 * g p.2)
  simp only [Pi.smul_def, smul_eq_mul] at hscale
  have hfun :
      (fun p : Fin n × Fin m ↦ f p.1 * g p.2 * X) =
        (fun p : Fin n × Fin m ↦ X * (f p.1 * g p.2)) := funext fun p ↦ by ring
  rw [hfun, hscale, mul_comm]

/-- Absolute summability of the degree-grouped complex Cauchy-Schur series on the open Cauchy
spectral polydisc. -/
theorem summable_norm_degreeCauchy {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (hP : IsInCauchyPolydisc alpha beta X) :
    Summable (fun d : ℕ ↦
      ‖(∑ μ : d.Partition,
          MvPolynomial.eval alpha (TauCeti.schurPoly (Fin n) ℂ μ) *
            MvPolynomial.eval beta (TauCeti.schurPoly (Fin m) ℂ μ)) * X ^ d‖) := by
  simp only [sum_eval_schurPoly_mul_eq_eval_hsymm]
  exact summable_norm_eval_hsymm_of_norm_lt_one fun p ↦ hP p.1 p.2

/-- Summability of the degree-grouped complex Cauchy-Schur series on `IsInCauchyPolydisc`. -/
theorem summable_degreeCauchy {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (hP : IsInCauchyPolydisc alpha beta X) :
    Summable (fun d : ℕ ↦
      (∑ μ : d.Partition,
          MvPolynomial.eval alpha (TauCeti.schurPoly (Fin n) ℂ μ) *
            MvPolynomial.eval beta (TauCeti.schurPoly (Fin m) ℂ μ)) * X ^ d) :=
  (summable_norm_degreeCauchy hP).of_norm

/-- **Degree-Grouped Analytic Cauchy Identity**: throughout `IsInCauchyPolydisc alpha beta X`,
summing `(∑_{μ ⊢ d} s_μ(alpha) s_μ(beta)) * X ^ d` over all degrees `d : ℕ` converges to the
local Rankin-Selberg Euler factor `(∏ i, ∏ j, (1 - alpha i * beta j * X))⁻¹`. -/
theorem tsum_degreeCauchy_eq_inv_prod {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (hP : IsInCauchyPolydisc alpha beta X) :
    ∑' d : ℕ,
        (∑ μ : d.Partition,
            MvPolynomial.eval alpha (TauCeti.schurPoly (Fin n) ℂ μ) *
              MvPolynomial.eval beta (TauCeti.schurPoly (Fin m) ℂ μ)) * X ^ d =
      (∏ i : Fin n, ∏ j : Fin m, (1 - alpha i * beta j * X))⁻¹ := by
  simp only [sum_eval_schurPoly_mul_eq_eval_hsymm]
  rw [tsum_eval_hsymm_eq_inv_prod (fun p : Fin n × Fin m ↦ hP p.1 p.2)]
  rw [Fintype.prod_prod_type]

/-! ### 4. Countable Diagram Cone and Unconditional `tsum` Cauchy Identity -/

/-- `YoungDiagram` is countable because `YoungDiagram.cells` embeds it injectively into the
countable type `Finset (ℕ × ℕ)`. -/
theorem countable_youngDiagram : Countable YoungDiagram := by
  have hinj : Function.Injective YoungDiagram.cells := by
    intro μ ν h
    exact YoungDiagram.ext h
  exact hinj.countable

/-- For every row bound `k : ℕ`, the subtype `{μ : YoungDiagram // μ.colLen 0 ≤ k}` of Young
diagrams with at most `k` rows is countable. -/
theorem countable_boundedColLen (k : ℕ) : Countable {μ : YoungDiagram // μ.colLen 0 ≤ k} := by
  have hY : Countable YoungDiagram := countable_youngDiagram
  exact Subtype.coe_injective.countable

/-- Bijection partitioning `{μ : YoungDiagram // μ.colLen 0 ≤ k}` by cell count `d = μ.1.card`
into row-bounded partitions of `d`. -/
@[expose]
def boundedColLenSigmaEquiv (k : ℕ) :
    {μ : YoungDiagram // μ.colLen 0 ≤ k} ≃
      Σ d : ℕ, {π : d.Partition // (YoungDiagram.ofPartition π).colLen 0 ≤ k} :=
  ((Equiv.sigmaFiberEquiv (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ k} ↦ μ.1.card)).symm).trans
    (Equiv.sigmaCongrRight fun d ↦
      { toFun := fun x ↦
          ⟨YoungDiagram.toPartition x.1.1 x.2, by
            rw [YoungDiagram.ofPartition_toPartition]
            exact x.1.2⟩
        invFun := fun y ↦ ⟨⟨YoungDiagram.ofPartition y.1, y.2⟩, YoungDiagram.card_ofPartition y.1⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (YoungDiagram.ofPartition_toPartition x.2))
        right_inv := fun _ ↦ Subtype.ext YoungDiagram.toPartition_ofPartition })

@[simp]
theorem boundedColLenSigmaEquiv_apply_fst (k : ℕ)
    (μ : {μ : YoungDiagram // μ.colLen 0 ≤ k}) :
    (boundedColLenSigmaEquiv k μ).1 = μ.1.card :=
  rfl

@[simp]
theorem boundedColLenSigmaEquiv_symm_apply (k d : ℕ)
    (π : {π : d.Partition // (YoungDiagram.ofPartition π).colLen 0 ≤ k}) :
    (boundedColLenSigmaEquiv k).symm ⟨d, π⟩ = ⟨YoungDiagram.ofPartition π.1, π.2⟩ :=
  rfl

/-- On the canonical alphabet `Fin N`, `TauCeti.schurPoly` of a partition agrees directly with
`TauCeti.diagramSchurPoly` of its Young diagram. -/
theorem schurPoly_fin_eq_diagramSchurPoly (N : ℕ) (R : Type*) [CommSemiring R] {d : ℕ}
    (π : d.Partition) :
    TauCeti.schurPoly (Fin N) R π =
      TauCeti.diagramSchurPoly N R (YoungDiagram.ofPartition π) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

/-- A Cauchy-Schur product `s_μ(f) * s_μ(g)` over any commutative semiring vanishes whenever `μ`
has strictly more than `min n m` rows. -/
private lemma eval_diagramSchurPoly_mul_eq_zero_of_lt_colLen {n m : ℕ} {R : Type*}
    [CommSemiring R] (f : Fin n → R) (g : Fin m → R) {μ : YoungDiagram}
    (hμ : min n m < μ.colLen 0) :
    MvPolynomial.eval f (TauCeti.diagramSchurPoly n R μ) *
      MvPolynomial.eval g (TauCeti.diagramSchurPoly m R μ) = 0 := by
  by_cases hn : n < μ.colLen 0
  · rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hn, map_zero, zero_mul]
  · have hm : m < μ.colLen 0 := by
      omega
    rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hm, map_zero, mul_zero]

/-- On degree `d`, restricting partitions `π : d.Partition` to those with at most `min n m` rows
preserves the sum `∑ π, s_π(f) s_π(g)`, since taller shapes vanish in at least one factor. -/
theorem sum_boundedColLen_diagramSchurPoly_mul {n m : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → R) (g : Fin m → R) (d : ℕ) :
    (∑ π : {π : d.Partition // (YoungDiagram.ofPartition π).colLen 0 ≤ min n m},
        MvPolynomial.eval f (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition π.1)) *
          MvPolynomial.eval g (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition π.1))) =
      ∑ π : d.Partition,
        MvPolynomial.eval f (TauCeti.schurPoly (Fin n) R π) *
          MvPolynomial.eval g (TauCeti.schurPoly (Fin m) R π) := by
  classical
  symm
  simp only [schurPoly_fin_eq_diagramSchurPoly]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun π : d.Partition ↦ (YoungDiagram.ofPartition π).colLen 0 ≤ min n m)]
  have hzero :
      (∑ π : {π : d.Partition // ¬ (YoungDiagram.ofPartition π).colLen 0 ≤ min n m},
        MvPolynomial.eval f (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition π.1)) *
          MvPolynomial.eval g (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition π.1))) =
        0 := by
    refine Fintype.sum_eq_zero _ ?_
    intro π
    exact eval_diagramSchurPoly_mul_eq_zero_of_lt_colLen f g (not_le.mp π.2)
  rw [hzero, add_zero]

private lemma fiber_tsum_cauchySchur {n m : ℕ} {R : Type*} [CommSemiring R]
    [TopologicalSpace R] (f : Fin n → R) (g : Fin m → R) (X : R) (d : ℕ) :
    (∑' π : {π : d.Partition // (YoungDiagram.ofPartition π).colLen 0 ≤ min n m},
        MvPolynomial.eval f (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition π.1)) *
          MvPolynomial.eval g (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition π.1)) *
          X ^ (YoungDiagram.ofPartition π.1).card) =
      MvPolynomial.eval (fun p : Fin n × Fin m ↦ f p.1 * g p.2 * X)
        (MvPolynomial.hsymm (Fin n × Fin m) R d) := by
  rw [tsum_fintype]
  have hcard :
      (∑ π : {π : d.Partition // (YoungDiagram.ofPartition π).colLen 0 ≤ min n m},
          MvPolynomial.eval f (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition π.1)) *
            MvPolynomial.eval g (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition π.1)) *
            X ^ (YoungDiagram.ofPartition π.1).card) =
        (∑ π : {π : d.Partition // (YoungDiagram.ofPartition π).colLen 0 ≤ min n m},
          MvPolynomial.eval f (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition π.1)) *
            MvPolynomial.eval g (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition π.1))) *
          X ^ d := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro π _
    rw [YoungDiagram.card_ofPartition]
  rw [hcard, sum_boundedColLen_diagramSchurPoly_mul, sum_eval_schurPoly_mul_eq_eval_hsymm]

/-- Under `IsInCauchyPolydisc alpha beta X`, the nonnegative real majorant
`μ ↦ s_μ(‖alpha‖) s_μ(‖beta‖) ‖X‖^{|μ|}` is unconditionally summable over
`{μ : YoungDiagram // μ.colLen 0 ≤ min n m}`. -/
theorem summable_cauchySchurMajorant {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (hP : IsInCauchyPolydisc alpha beta X) :
    Summable (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} ↦
      MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ.1) *
        MvPolynomial.eval (fun j ↦ ‖beta j‖) (TauCeti.diagramSchurPoly m ℝ μ.1) *
        ‖X‖ ^ μ.1.card) := by
  let F : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} → ℝ := fun μ ↦
    MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ.1) *
      MvPolynomial.eval (fun j ↦ ‖beta j‖) (TauCeti.diagramSchurPoly m ℝ μ.1) *
      ‖X‖ ^ μ.1.card
  rw [← (boundedColLenSigmaEquiv (min n m)).symm.summable_iff (f := F)]
  refine (summable_sigma_of_nonneg ?_).mpr ?_
  · intro p
    exact cauchySchurMajorant_nonneg alpha beta X ((boundedColLenSigmaEquiv (min n m)).symm p).1
  · constructor
    · intro d
      exact Summable.of_finite
    · have hfib :
          (fun d : ℕ ↦ ∑' π : {π : d.Partition // (YoungDiagram.ofPartition π).colLen 0 ≤ min n m},
            (F ∘ (boundedColLenSigmaEquiv (min n m)).symm) ⟨d, π⟩) =
          (fun d : ℕ ↦ MvPolynomial.eval
            (fun p : Fin n × Fin m ↦ ‖alpha p.1‖ * ‖beta p.2‖ * ‖X‖)
            (MvPolynomial.hsymm (Fin n × Fin m) ℝ d)) := by
        funext d
        dsimp only [Function.comp_def, boundedColLenSigmaEquiv_symm_apply, F]
        exact fiber_tsum_cauchySchur (fun i ↦ ‖alpha i‖) (fun j ↦ ‖beta j‖) ‖X‖ d
      rw [hfib]
      refine summable_eval_hsymm_real_of_lt_one
        (fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) ?_
      intro p
      have hp := hP p.1 p.2
      rwa [norm_mul, norm_mul] at hp

private lemma tsum_cauchySchurMajorant_eq_inv_prod {n m : ℕ} {alpha : Fin n → ℂ}
    {beta : Fin m → ℂ} {X : ℂ} (hP : IsInCauchyPolydisc alpha beta X) :
    ∑' μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n m},
        MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ.1) *
          MvPolynomial.eval (fun j ↦ ‖beta j‖) (TauCeti.diagramSchurPoly m ℝ μ.1) *
          ‖X‖ ^ μ.1.card =
      (∏ i : Fin n, ∏ j : Fin m, (1 - ‖alpha i‖ * ‖beta j‖ * ‖X‖))⁻¹ := by
  let F : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} → ℝ := fun μ ↦
    MvPolynomial.eval (fun i ↦ ‖alpha i‖) (TauCeti.diagramSchurPoly n ℝ μ.1) *
      MvPolynomial.eval (fun j ↦ ‖beta j‖) (TauCeti.diagramSchurPoly m ℝ μ.1) *
      ‖X‖ ^ μ.1.card
  have hsumSig : Summable (F ∘ (boundedColLenSigmaEquiv (min n m)).symm) :=
    (boundedColLenSigmaEquiv (min n m)).symm.summable_iff.mpr (summable_cauchySchurMajorant hP)
  change ∑' μ, F μ = _
  rw [← (boundedColLenSigmaEquiv (min n m)).symm.tsum_eq F]
  change ∑' p, (F ∘ (boundedColLenSigmaEquiv (min n m)).symm) p = _
  rw [hsumSig.tsum_sigma]
  have hfib :
      (fun d : ℕ ↦ ∑' π : {π : d.Partition // (YoungDiagram.ofPartition π).colLen 0 ≤ min n m},
        (F ∘ (boundedColLenSigmaEquiv (min n m)).symm) ⟨d, π⟩) =
      (fun d : ℕ ↦ MvPolynomial.eval
        (fun p : Fin n × Fin m ↦ ‖alpha p.1‖ * ‖beta p.2‖ * ‖X‖)
        (MvPolynomial.hsymm (Fin n × Fin m) ℝ d)) := by
    funext d
    dsimp only [Function.comp_def, boundedColLenSigmaEquiv_symm_apply, F]
    exact fiber_tsum_cauchySchur (fun i ↦ ‖alpha i‖) (fun j ↦ ‖beta j‖) ‖X‖ d
  rw [hfib, tsum_eval_hsymm_real_eq_inv_prod
    (fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (fun p ↦ by
      have hp := hP p.1 p.2
      rwa [norm_mul, norm_mul] at hp), Fintype.prod_prod_type]

/-- Under `IsInCauchyPolydisc alpha beta X`, the norms of the diagram-indexed Cauchy-Schur terms
`‖s_μ(alpha) s_μ(beta) X^{|μ|}‖` form an unconditionally summable family over
`{μ : YoungDiagram // μ.colLen 0 ≤ min n m}`. -/
theorem summable_norm_cauchySchurTerm {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (hP : IsInCauchyPolydisc alpha beta X) :
    Summable (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} ↦
      ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ.1) *
        MvPolynomial.eval beta (TauCeti.diagramSchurPoly m ℂ μ.1) *
        X ^ μ.1.card‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (summable_cauchySchurMajorant hP)
  intro μ
  exact norm_eval_diagramSchurPoly_mul_le alpha beta X μ.1

/-- **Unconditional Summability of the Diagram-Indexed Cauchy-Schur Series**: under
`IsInCauchyPolydisc alpha beta X`, the complex family
`μ ↦ eval alpha (diagramSchurPoly n ℂ μ.1) * eval beta (diagramSchurPoly m ℂ μ.1) * X ^ μ.1.card`
on `{μ : YoungDiagram // μ.colLen 0 ≤ min n m}` is unconditionally summable in `ℂ`. -/
theorem summable_cauchySchurTerm {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (hP : IsInCauchyPolydisc alpha beta X) :
    Summable (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} ↦
      MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ.1) *
        MvPolynomial.eval beta (TauCeti.diagramSchurPoly m ℂ μ.1) *
        X ^ μ.1.card) :=
  (summable_norm_cauchySchurTerm hP).of_norm

/-- **Unconditional Diagram-Indexed Analytic Cauchy Identity**: under
`IsInCauchyPolydisc alpha beta X`, summing `s_μ(alpha) s_μ(beta) X^{|μ|}` unconditionally over
`{μ : YoungDiagram // μ.colLen 0 ≤ min n m}` converges to the reciprocal Euler product
`(∏ i, ∏ j, (1 - alpha i * beta j * X))⁻¹`. -/
theorem tsum_cauchySchur_eq_inv_prod {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (hP : IsInCauchyPolydisc alpha beta X) :
    ∑' μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n m},
        MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ.1) *
          MvPolynomial.eval beta (TauCeti.diagramSchurPoly m ℂ μ.1) *
          X ^ μ.1.card =
      (∏ i : Fin n, ∏ j : Fin m, (1 - alpha i * beta j * X))⁻¹ := by
  let F : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} → ℂ := fun μ ↦
    MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ.1) *
      MvPolynomial.eval beta (TauCeti.diagramSchurPoly m ℂ μ.1) *
      X ^ μ.1.card
  have hsumSig : Summable (F ∘ (boundedColLenSigmaEquiv (min n m)).symm) :=
    (boundedColLenSigmaEquiv (min n m)).symm.summable_iff.mpr (summable_cauchySchurTerm hP)
  change ∑' μ, F μ = _
  rw [← (boundedColLenSigmaEquiv (min n m)).symm.tsum_eq F]
  change ∑' p, (F ∘ (boundedColLenSigmaEquiv (min n m)).symm) p = _
  rw [hsumSig.tsum_sigma]
  have hfib :
      (fun d : ℕ ↦ ∑' π : {π : d.Partition // (YoungDiagram.ofPartition π).colLen 0 ≤ min n m},
        (F ∘ (boundedColLenSigmaEquiv (min n m)).symm) ⟨d, π⟩) =
      (fun d : ℕ ↦ MvPolynomial.eval
        (fun p : Fin n × Fin m ↦ alpha p.1 * beta p.2 * X)
        (MvPolynomial.hsymm (Fin n × Fin m) ℂ d)) := by
    funext d
    dsimp only [Function.comp_def, boundedColLenSigmaEquiv_symm_apply, F]
    exact fiber_tsum_cauchySchur alpha beta X d
  rw [hfib, tsum_eval_hsymm_eq_inv_prod (fun p : Fin n × Fin m ↦ hP p.1 p.2),
    Fintype.prod_prod_type]

/-- Because `s_μ(alpha) s_μ(beta)` vanishes whenever `min n m < μ.colLen 0`, the complex
Cauchy-Schur family is also unconditionally summable over the full type `YoungDiagram`. -/
theorem summable_cauchySchurTerm_univ {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (hP : IsInCauchyPolydisc alpha beta X) :
    Summable (cauchySchurTerm alpha beta X) := by
  refine (Subtype.coe_injective
    (p := fun μ : YoungDiagram ↦ μ.colLen 0 ≤ min n m)).summable_iff ?_ |>.mp
      (summable_cauchySchurTerm hP)
  intro μ hnot
  have hlt : min n m < μ.colLen 0 := by
    have hle : ¬ μ.colLen 0 ≤ min n m := by
      intro hμ
      exact hnot ⟨⟨μ, hμ⟩, rfl⟩
    exact not_le.mp hle
  rw [cauchySchurTerm_def, eval_diagramSchurPoly_mul_eq_zero_of_lt_colLen alpha beta hlt, zero_mul]

/-- Unconditional Cauchy identity summed over all `μ : YoungDiagram`: shapes taller than
`min n m` contribute zero, leaving `(cauchyEulerDenom alpha beta X)⁻¹`. -/
theorem tsum_cauchySchur_univ_eq_inv_prod {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ}
    {X : ℂ} (hP : IsInCauchyPolydisc alpha beta X) :
    ∑' μ : YoungDiagram, cauchySchurTerm alpha beta X μ =
      (cauchyEulerDenom alpha beta X)⁻¹ := by
  have hsupp :
      Function.support (cauchySchurTerm alpha beta X) ⊆
        Set.range (Subtype.val : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} → YoungDiagram) := by
    intro μ hμ
    rw [Function.mem_support] at hμ
    refine ⟨⟨μ, ?_⟩, rfl⟩
    by_contra hnot
    refine hμ ?_
    rw [cauchySchurTerm_def,
      eval_diagramSchurPoly_mul_eq_zero_of_lt_colLen alpha beta (not_le.mp hnot), zero_mul]
  rw [← Subtype.coe_injective.tsum_eq hsupp, cauchyEulerDenom_def]
  exact tsum_cauchySchur_eq_inv_prod hP

/-- Quantitative archimedean bound on the reciprocal Rankin-Selberg Euler factor across the open
spectral polydisc. -/
theorem norm_inv_prod_le_inv_prod_norm {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ} {X : ℂ}
    (hP : IsInCauchyPolydisc alpha beta X) :
    ‖(∏ i : Fin n, ∏ j : Fin m, (1 - alpha i * beta j * X))⁻¹‖ ≤
      (∏ i : Fin n, ∏ j : Fin m, (1 - ‖alpha i‖ * ‖beta j‖ * ‖X‖))⁻¹ := by
  rw [← tsum_cauchySchur_eq_inv_prod hP, ← tsum_cauchySchurMajorant_eq_inv_prod hP]
  refine tsum_of_norm_bounded (summable_cauchySchurMajorant hP).hasSum ?_
  intro μ
  exact norm_eval_diagramSchurPoly_mul_le alpha beta X μ.1

/-! ### 5. Hermitian Self-Pairing Positivity -/

/-- Hermitian self-pairing condition: if `0 ≤ r` and `‖alpha i‖ ^ 2 * r < 1` for every `i`, then
`(alpha, conj alpha, r)` lies inside `IsInCauchyPolydisc`. -/
theorem isInCauchyPolydisc_hermitian {n : ℕ} {alpha : Fin n → ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : ∀ i : Fin n, ‖alpha i‖ ^ 2 * r < 1) :
    IsInCauchyPolydisc alpha (fun i ↦ starRingEnd ℂ (alpha i)) (r : ℂ) := by
  intro i j
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr0]
  rcases le_total ‖alpha i‖ ‖alpha j‖ with hij | hji
  · have hmul : ‖alpha i‖ * ‖alpha j‖ ≤ ‖alpha j‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hij (norm_nonneg (alpha j))
    exact (mul_le_mul_of_nonneg_right hmul hr0).trans_lt (hr1 j)
  · have hmul : ‖alpha i‖ * ‖alpha j‖ ≤ ‖alpha i‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hji (norm_nonneg (alpha i))
    exact (mul_le_mul_of_nonneg_right hmul hr0).trans_lt (hr1 i)

/-- Under Hermitian self-pairing `beta = conj alpha` and real `X = r`, each Cauchy-Schur summand
equals the nonnegative real quantity `‖s_μ(alpha)‖ ^ 2 * r ^ μ.card` embedded in `ℂ`. -/
theorem cauchySchurTerm_hermitian_eq_ofReal {n : ℕ} (alpha : Fin n → ℂ) (r : ℝ)
    (μ : YoungDiagram) :
    cauchySchurTerm alpha (fun i ↦ starRingEnd ℂ (alpha i)) (r : ℂ) μ =
      ((‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ)‖ ^ 2 * r ^ μ.card : ℝ) : ℂ) := by
  rw [cauchySchurTerm_def, ← star_eval_diagramSchurPoly]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul]

/-- In the Hermitian self-pairing regime `0 ≤ r` and `∀ i, ‖alpha i‖ ^ 2 * r < 1`, the real part
of the reciprocal Rankin-Selberg Euler factor is at least `1`. -/
theorem one_le_re_inv_prod_hermitian {n : ℕ} {alpha : Fin n → ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : ∀ i : Fin n, ‖alpha i‖ ^ 2 * r < 1) :
    1 ≤ ((∏ i : Fin n, ∏ j : Fin n,
          (1 - alpha i * starRingEnd ℂ (alpha j) * (r : ℂ)))⁻¹).re := by
  have hP := isInCauchyPolydisc_hermitian hr0 hr1
  rw [← tsum_cauchySchur_eq_inv_prod hP]
  rw [Complex.re_tsum (summable_cauchySchurTerm hP)]
  have hterm :
      (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n n} ↦
        (MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ.1) *
          MvPolynomial.eval (fun i ↦ starRingEnd ℂ (alpha i)) (TauCeti.diagramSchurPoly n ℂ μ.1) *
          (r : ℂ) ^ μ.1.card).re) =
      (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n n} ↦
        ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ.1)‖ ^ 2 * r ^ μ.1.card) := by
    funext μ
    have heq := cauchySchurTerm_hermitian_eq_ofReal alpha r μ.1
    rw [cauchySchurTerm_def] at heq
    rw [heq, Complex.ofReal_re]
  have hsum_re :
      Summable (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n n} ↦
        ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ.1)‖ ^ 2 * r ^ μ.1.card) := by
    rw [← hterm]
    exact Complex.hasSum_re (summable_cauchySchurTerm hP).hasSum |>.summable
  rw [hterm]
  let μ0 : {μ : YoungDiagram // μ.colLen 0 ≤ min n n} :=
    ⟨⊥, by
      rw [colLen_bot_zero]
      exact Nat.zero_le _⟩
  have hbot :
      ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ0.1)‖ ^ 2 * r ^ μ0.1.card = 1 := by
    simp [μ0, card_bot_youngDiagram]
  rw [← hbot]
  refine hsum_re.le_tsum μ0 fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)

/-- Strict positivity `0 < Re((∏_{i,j} (1 - α_i conj(α_j) r))⁻¹)` in the Hermitian self-pairing
polydisc. -/
theorem pos_re_inv_prod_hermitian {n : ℕ} {alpha : Fin n → ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : ∀ i : Fin n, ‖alpha i‖ ^ 2 * r < 1) :
    0 < ((∏ i : Fin n, ∏ j : Fin n,
          (1 - alpha i * starRingEnd ℂ (alpha j) * (r : ℂ)))⁻¹).re :=
  zero_lt_one.trans_le (one_le_re_inv_prod_hermitian hr0 hr1)

/-- Vanishing imaginary part `Im((∏_{i,j} (1 - α_i conj(α_j) r))⁻¹) = 0` in the Hermitian
self-pairing polydisc. -/
theorem im_inv_prod_hermitian_eq_zero {n : ℕ} {alpha : Fin n → ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : ∀ i : Fin n, ‖alpha i‖ ^ 2 * r < 1) :
    ((∏ i : Fin n, ∏ j : Fin n,
      (1 - alpha i * starRingEnd ℂ (alpha j) * (r : ℂ)))⁻¹).im = 0 := by
  have hP := isInCauchyPolydisc_hermitian hr0 hr1
  rw [← tsum_cauchySchur_eq_inv_prod hP, Complex.im_tsum (summable_cauchySchurTerm hP)]
  have hzero :
      (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n n} ↦
        (MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ.1) *
          MvPolynomial.eval (fun i ↦ starRingEnd ℂ (alpha i)) (TauCeti.diagramSchurPoly n ℂ μ.1) *
          (r : ℂ) ^ μ.1.card).im) = fun _ ↦ 0 := by
    funext μ
    have heq := cauchySchurTerm_hermitian_eq_ofReal alpha r μ.1
    rw [cauchySchurTerm_def] at heq
    rw [heq, Complex.ofReal_im]
  rw [hzero, tsum_zero]

/-! ### 6. Concrete Unitary Satake Witnesses (`GL_2 × GL_2` and `GL_3 × GL_2`) -/

/-- Unitary `GL_2` Satake tuple `(1, i)`. -/
@[expose]
def gl2SatakeAlpha : Fin 2 → ℂ := ![1, Complex.I]

/-- Conjugate unitary `GL_2` Satake tuple `(1, -i)`. -/
@[expose]
def gl2SatakeBeta : Fin 2 → ℂ := ![1, -Complex.I]

/-- Unitary `GL_3` Satake tuple `(1, i, -1)`. -/
@[expose]
def gl3SatakeAlpha : Fin 3 → ℂ := ![1, Complex.I, -1]

private lemma norm_gl2SatakeAlpha_le_one (i : Fin 2) : ‖gl2SatakeAlpha i‖ ≤ 1 := by
  fin_cases i
  · simp [gl2SatakeAlpha]
  · simp [gl2SatakeAlpha]

private lemma norm_gl2SatakeBeta_le_one (j : Fin 2) : ‖gl2SatakeBeta j‖ ≤ 1 := by
  fin_cases j
  · simp [gl2SatakeBeta]
  · simp [gl2SatakeBeta]

private lemma norm_gl3SatakeAlpha_le_one (i : Fin 3) : ‖gl3SatakeAlpha i‖ ≤ 1 := by
  fin_cases i
  · simp [gl3SatakeAlpha]
  · simp [gl3SatakeAlpha]
  · simp [gl3SatakeAlpha]

/-- The unitary `GL_2 × GL_2` pair `(![1, I], ![1, -I])` at `X = 1 / 2` inhabits
`IsInCauchyPolydisc`. -/
private theorem isInCauchyPolydisc_gl2_witness :
    IsInCauchyPolydisc gl2SatakeAlpha gl2SatakeBeta (1 / 2 : ℂ) := by
  refine isInCauchyPolydisc_of_norm_bound norm_gl2SatakeAlpha_le_one norm_gl2SatakeBeta_le_one ?_
  norm_num

/-- Exact unconditional evaluation of the `GL_2 × GL_2` Cauchy-Schur series at
`(![1, I], ![1, -I], 1 / 2)`: the sum over `{μ : YoungDiagram // μ.colLen 0 ≤ min 2 2}` equals
`16 / 5`. -/
private theorem tsum_cauchySchur_gl2_witness :
    ∑' μ : {μ : YoungDiagram // μ.colLen 0 ≤ min 2 2},
        MvPolynomial.eval gl2SatakeAlpha (TauCeti.diagramSchurPoly 2 ℂ μ.1) *
          MvPolynomial.eval gl2SatakeBeta (TauCeti.diagramSchurPoly 2 ℂ μ.1) *
          (1 / 2 : ℂ) ^ μ.1.card =
      (16 / 5 : ℂ) := by
  rw [tsum_cauchySchur_eq_inv_prod isInCauchyPolydisc_gl2_witness]
  simp only [Fin.prod_univ_two, Fin.isValue, gl2SatakeAlpha, gl2SatakeBeta,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hI : Complex.I * -Complex.I = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hprod :
      ((1 - 1 * 1 * (1 / 2 : ℂ)) * (1 - 1 * -Complex.I * (1 / 2 : ℂ))) *
        ((1 - Complex.I * 1 * (1 / 2 : ℂ)) * (1 - Complex.I * -Complex.I * (1 / 2 : ℂ))) =
      (5 / 16 : ℂ) := by
    rw [hI]
    calc
      ((1 - 1 * 1 * (1 / 2 : ℂ)) * (1 - 1 * -Complex.I * (1 / 2 : ℂ))) *
          ((1 - Complex.I * 1 * (1 / 2 : ℂ)) * (1 - 1 * (1 / 2 : ℂ)))
        = (1 / 4 : ℂ) * (1 - (Complex.I ^ 2) / 4) := by ring
      _ = (5 / 16 : ℂ) := by
          rw [Complex.I_sq]
          norm_num
  rw [hprod]
  norm_num

/-- The unitary `GL_3 × GL_2` pair `(![1, I, -1], ![1, -I])` at `X = 1 / 2` inhabits
`IsInCauchyPolydisc`. -/
private theorem isInCauchyPolydisc_gl3_gl2_witness :
    IsInCauchyPolydisc gl3SatakeAlpha gl2SatakeBeta (1 / 2 : ℂ) := by
  refine isInCauchyPolydisc_of_norm_bound norm_gl3SatakeAlpha_le_one norm_gl2SatakeBeta_le_one ?_
  norm_num

/-- Exact unconditional evaluation of the `GL_3 × GL_2` Cauchy-Schur series at
`(![1, I, -1], ![1, -I], 1 / 2)`: the sum over `{μ : YoungDiagram // μ.colLen 0 ≤ min 3 2}`
equals `(128 / 75) * (1 + I / 2)`. -/
private theorem tsum_cauchySchur_gl3_gl2_witness :
    ∑' μ : {μ : YoungDiagram // μ.colLen 0 ≤ min 3 2},
        MvPolynomial.eval gl3SatakeAlpha (TauCeti.diagramSchurPoly 3 ℂ μ.1) *
          MvPolynomial.eval gl2SatakeBeta (TauCeti.diagramSchurPoly 2 ℂ μ.1) *
          (1 / 2 : ℂ) ^ μ.1.card =
      (128 / 75 : ℂ) * (1 + Complex.I / 2) := by
  rw [tsum_cauchySchur_eq_inv_prod isInCauchyPolydisc_gl3_gl2_witness]
  simp only [Fin.prod_univ_three, Fin.prod_univ_two, Fin.isValue, gl3SatakeAlpha, gl2SatakeBeta,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hI : Complex.I * -Complex.I = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hprod :
      ((1 - 1 * 1 * (1 / 2 : ℂ)) * (1 - 1 * -Complex.I * (1 / 2 : ℂ))) *
        ((1 - Complex.I * 1 * (1 / 2 : ℂ)) * (1 - Complex.I * -Complex.I * (1 / 2 : ℂ))) *
        ((1 - (-1 : ℂ) * 1 * (1 / 2 : ℂ)) * (1 - (-1 : ℂ) * -Complex.I * (1 / 2 : ℂ))) =
      (15 / 32 : ℂ) * (1 - Complex.I / 2) := by
    rw [hI]
    calc
      ((1 - 1 * 1 * (1 / 2 : ℂ)) * (1 - 1 * -Complex.I * (1 / 2 : ℂ))) *
          ((1 - Complex.I * 1 * (1 / 2 : ℂ)) * (1 - 1 * (1 / 2 : ℂ))) *
          ((1 - (-1 : ℂ) * 1 * (1 / 2 : ℂ)) * (1 - (-1 : ℂ) * -Complex.I * (1 / 2 : ℂ)))
        = (3 / 8 : ℂ) * (1 - (Complex.I ^ 2) / 4) * (1 - Complex.I / 2) := by ring
      _ = (15 / 32 : ℂ) * (1 - Complex.I / 2) := by
          rw [Complex.I_sq]
          ring
  rw [hprod]
  have hmul :
      ((15 / 32 : ℂ) * (1 - Complex.I / 2)) * ((128 / 75 : ℂ) * (1 + Complex.I / 2)) = 1 := by
    calc
      ((15 / 32 : ℂ) * (1 - Complex.I / 2)) * ((128 / 75 : ℂ) * (1 + Complex.I / 2))
        = (4 / 5 : ℂ) * (1 - (Complex.I ^ 2) / 4) := by ring
      _ = 1 := by
          rw [Complex.I_sq]
          norm_num
  exact inv_eq_of_mul_eq_one_right hmul

/-- Rectangular rank-truncation witness on `GL_3 × GL_2`: at the three-row column shape
`μ = ofPartition (ones 3)`, `s_μ(gl3SatakeAlpha) = -I ≠ 0`, whereas `s_μ(gl2SatakeBeta) = 0`
and hence `cauchySchurTerm gl3SatakeAlpha gl2SatakeBeta (1 / 2) μ = 0`. -/
theorem cauchySchurTerm_gl3_gl2_three_rows_eq_zero :
    let μ := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)
    MvPolynomial.eval gl3SatakeAlpha (TauCeti.diagramSchurPoly 3 ℂ μ) = -Complex.I ∧
      MvPolynomial.eval gl2SatakeBeta (TauCeti.diagramSchurPoly 2 ℂ μ) = 0 ∧
      cauchySchurTerm gl3SatakeAlpha gl2SatakeBeta (1 / 2 : ℂ) μ = 0 := by
  intro μ
  have hcol : μ.colLen 0 = 3 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  have hval3 : MvPolynomial.eval gl3SatakeAlpha (TauCeti.diagramSchurPoly 3 ℂ μ) = -Complex.I := by
    rw [← schurPoly_fin_eq_diagramSchurPoly, TauCeti.schurPoly_ones, MvPolynomial.esymm, map_sum]
    have hpow : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {Finset.univ} := by
      ext s
      simp only [Finset.mem_powersetCard_univ, Finset.mem_singleton]
      exact Finset.card_eq_iff_eq_univ s
    rw [hpow, Finset.sum_singleton, map_prod]
    simp only [MvPolynomial.eval_X, Fin.prod_univ_three, Fin.isValue, gl3SatakeAlpha,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hval2 : MvPolynomial.eval gl2SatakeBeta (TauCeti.diagramSchurPoly 2 ℂ μ) = 0 := by
    have hlt : 2 < μ.colLen 0 := by
      omega
    rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hlt, map_zero]
  refine ⟨hval3, hval2, ?_⟩
  rw [cauchySchurTerm_def, hval2, mul_zero, zero_mul]

/-! ### 7. Polydisc Boundary Vanishing and Divergence Sharpness -/

/-- Whenever a single eigenvalue triple satisfies `alpha i₀ * beta j₀ * X = 1`, the parameters
lie outside `IsInCauchyPolydisc`. -/
theorem not_isInCauchyPolydisc_of_mul_eq_one {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ}
    {X : ℂ} (i₀ : Fin n) (j₀ : Fin m) (h1 : alpha i₀ * beta j₀ * X = 1) :
    ¬ IsInCauchyPolydisc alpha beta X := by
  intro hP
  have hij := hP i₀ j₀
  rw [h1, norm_one] at hij
  exact lt_irrefl (1 : ℝ) hij

/-- Whenever `alpha i₀ * beta j₀ * X = 1`, the Rankin-Selberg Euler denominator
`∏ i, ∏ j, (1 - alpha i * beta j * X)` vanishes. -/
theorem prod_one_sub_eq_zero_of_mul_eq_one {n m : ℕ} {alpha : Fin n → ℂ} {beta : Fin m → ℂ}
    {X : ℂ} (i₀ : Fin n) (j₀ : Fin m) (h1 : alpha i₀ * beta j₀ * X = 1) :
    ∏ i : Fin n, ∏ j : Fin m, (1 - alpha i * beta j * X) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  rw [h1, sub_self]

/-- Injective embedding `d ↦ ofPartition (indiscrete d)` of one-row Young diagrams into
`{μ : YoungDiagram // μ.colLen 0 ≤ min n m}` whenever `1 ≤ n` and `1 ≤ m`. -/
private def oneRowBounded (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (d : ℕ) :
    {μ : YoungDiagram // μ.colLen 0 ≤ min n m} :=
  ⟨YoungDiagram.ofPartition (Nat.Partition.indiscrete d),
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one d).trans (le_min hn hm)⟩

private lemma injective_oneRowBounded {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Function.Injective (oneRowBounded n m hn hm) := by
  intro d₁ d₂ h
  have h1 : (oneRowBounded n m hn hm d₁).1.card = d₁ :=
    YoungDiagram.card_ofPartition (Nat.Partition.indiscrete d₁)
  have h2 : (oneRowBounded n m hn hm d₂).1.card = d₂ :=
    YoungDiagram.card_ofPartition (Nat.Partition.indiscrete d₂)
  rw [← h1, ← h2, h]

private lemma one_le_card_boundedSSYT_of_colLen_le {N : ℕ} {μ : YoungDiagram}
    (h : μ.colLen 0 ≤ N) :
    1 ≤ Nat.card (TauCeti.BoundedSSYT N μ) := by
  by_contra hlt
  have hzero : Nat.card (TauCeti.BoundedSSYT N μ) = 0 := by
    omega
  have heval := TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT (R := ℂ) N μ
  rw [hzero, Nat.cast_zero] at heval
  have hne : TauCeti.diagramSchurPoly N ℂ μ ≠ 0 := TauCeti.diagramSchurPoly_ne_zero h
  have hnonempty : Nonempty (TauCeti.BoundedSSYT N μ) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (by simp [TauCeti.diagramSchurPoly_eq_sum])
  have hpos : 0 < Nat.card (TauCeti.BoundedSSYT N μ) := Nat.card_pos
  omega

/-- At the all-ones boundary `alpha = 1`, `beta = 1`, `X = 1` for `1 ≤ n` and `1 ≤ m`, every
one-row diagram `μ_d = ofPartition (indiscrete d)` has Cauchy-Schur norm at least `1`. -/
theorem norm_cauchySchurTerm_ones_oneRow_ge_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (d : ℕ) :
    1 ≤ ‖MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℂ))
          (TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofPartition (Nat.Partition.indiscrete d))) *
        MvPolynomial.eval (fun _ : Fin m ↦ (1 : ℂ))
          (TauCeti.diagramSchurPoly m ℂ (YoungDiagram.ofPartition (Nat.Partition.indiscrete d))) *
        (1 : ℂ) ^ (YoungDiagram.ofPartition (Nat.Partition.indiscrete d)).card‖ := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.indiscrete d)
  have hμn : μ.colLen 0 ≤ n :=
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one d).trans hn
  have hμm : μ.colLen 0 ≤ m :=
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one d).trans hm
  have hc1 : (1 : ℝ) ≤ (Nat.card (TauCeti.BoundedSSYT n μ) : ℝ) := by
    exact_mod_cast one_le_card_boundedSSYT_of_colLen_le hμn
  have hc2 : (1 : ℝ) ≤ (Nat.card (TauCeti.BoundedSSYT m μ) : ℝ) := by
    exact_mod_cast one_le_card_boundedSSYT_of_colLen_le hμm
  rw [TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT,
    TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT, one_pow, mul_one, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast]
  nlinarith

private lemma not_summable_of_norm_ge_one {g : ℕ → ℂ} (hg : ∀ d : ℕ, 1 ≤ ‖g d‖) :
    ¬ Summable g := by
  intro hsum
  have htend : Tendsto g atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hsum.tendsto_cofinite_zero
  have hnorm : Tendsto (fun d : ℕ ↦ ‖g d‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using htend.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm 1 zero_lt_one
  have hlt : ‖g N‖ < 1 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (g N))] using hN N le_rfl
  exact (not_lt_of_ge (hg N)) hlt

/-- At the trivial-character boundary `alpha = 1`, `beta = 1`, `X = 1` (`1 ≤ n`, `1 ≤ m`), the
diagram-indexed Cauchy-Schur family over `{μ : YoungDiagram // μ.colLen 0 ≤ min n m}` is not
summable in `ℂ`. -/
theorem not_summable_cauchySchurTerm_ones {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ¬ Summable (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} ↦
        MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℂ)) (TauCeti.diagramSchurPoly n ℂ μ.1) *
          MvPolynomial.eval (fun _ : Fin m ↦ (1 : ℂ)) (TauCeti.diagramSchurPoly m ℂ μ.1) *
          (1 : ℂ) ^ μ.1.card) := by
  intro hsum
  have hsub := hsum.comp_injective (injective_oneRowBounded hn hm)
  refine not_summable_of_norm_ge_one ?_ hsub
  intro d
  exact norm_cauchySchurTerm_ones_oneRow_ge_one hn hm d

/-- **Polydisc Boundary Sharpness Theorem**: at `alpha = 1`, `beta = 1`, `X = 1` for `1 ≤ n` and
`1 ≤ m`, the local Rankin-Selberg Euler denominator vanishes AND the diagram-indexed Cauchy-Schur
series over `{μ : YoungDiagram // μ.colLen 0 ≤ min n m}` diverges. -/
theorem boundary_ones_denom_zero_and_not_summable {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (∏ _i : Fin n, ∏ _j : Fin m, (1 - (1 : ℂ) * (1 : ℂ) * (1 : ℂ)) = 0) ∧
      ¬ Summable (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} ↦
          MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℂ)) (TauCeti.diagramSchurPoly n ℂ μ.1) *
            MvPolynomial.eval (fun _ : Fin m ↦ (1 : ℂ)) (TauCeti.diagramSchurPoly m ℂ μ.1) *
            (1 : ℂ) ^ μ.1.card) := by
  refine ⟨?_, not_summable_cauchySchurTerm_ones hn hm⟩
  exact prod_one_sub_eq_zero_of_mul_eq_one ⟨0, hn⟩ ⟨0, hm⟩ (by ring)

private lemma eval_single_hsymm_eq_pow {N : ℕ} (i₀ : Fin N) (a : ℂ) (d : ℕ) :
    MvPolynomial.eval (Pi.single i₀ a) (MvPolynomial.hsymm (Fin N) ℂ d) = a ^ d := by
  rw [eval_hsymm_eq_finsetHsymmSum_univ]
  unfold finsetHsymmSum
  let g0 : Fin N → ℕ := Pi.single i₀ d
  rw [Finset.sum_eq_single g0]
  · rw [Finset.prod_eq_single i₀]
    · simp [g0]
    · intro i _ hi
      simp [g0, hi]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i₀))
  · intro γ hγ hne
    have hsum : ∑ i : Fin N, γ i = d := (Finset.mem_piAntidiag.mp hγ).1
    have hex : ∃ i : Fin N, i ≠ i₀ ∧ γ i ≠ 0 := by
      by_contra! hall
      refine hne ?_
      ext i
      by_cases hi : i = i₀
      · subst hi
        dsimp only [g0]
        rw [Pi.single_eq_same, ← hsum]
        exact (Finset.sum_eq_single i (fun j _ hj ↦ hall j hj)
          fun hi' ↦ False.elim (hi' (Finset.mem_univ i))).symm
      · dsimp only [g0]
        rw [Pi.single_eq_of_ne hi]
        exact hall i hi
    obtain ⟨i, hii₀, hγi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Pi.single_eq_of_ne hii₀, zero_pow hγi]
  · intro hnot
    refine False.elim (hnot (Finset.mem_piAntidiag.mpr ⟨?_, fun i _ ↦ Finset.mem_univ i⟩))
    simp [g0]

/-- **Single-Channel Boundary Divergence**: for `1 ≤ n`, `1 ≤ m`, and any `a, b, X : ℂ` with
`1 ≤ ‖a * b * X‖` (in particular whenever `a * b * X = 1` on the boundary while all other
eigenvalues vanish), setting `alpha = Pi.single ⟨0, hn⟩ a` and `beta = Pi.single ⟨0, hm⟩ b` makes
the diagram-indexed Cauchy-Schur family non-summable over
`{μ : YoungDiagram // μ.colLen 0 ≤ min n m}`. -/
theorem not_summable_cauchySchurTerm_single_boundary {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {a b X : ℂ} (habX : 1 ≤ ‖a * b * X‖) :
    ¬ Summable (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ min n m} ↦
        MvPolynomial.eval (Pi.single ⟨0, hn⟩ a) (TauCeti.diagramSchurPoly n ℂ μ.1) *
          MvPolynomial.eval (Pi.single ⟨0, hm⟩ b) (TauCeti.diagramSchurPoly m ℂ μ.1) *
          X ^ μ.1.card) := by
  intro hsum
  have hsub := hsum.comp_injective (injective_oneRowBounded hn hm)
  refine not_summable_of_norm_ge_one ?_ hsub
  intro d
  dsimp only [Function.comp_def, oneRowBounded]
  rw [← schurPoly_fin_eq_diagramSchurPoly, ← schurPoly_fin_eq_diagramSchurPoly]
  rw [TauCeti.schurPoly_indiscrete, TauCeti.schurPoly_indiscrete]
  rw [eval_single_hsymm_eq_pow, eval_single_hsymm_eq_pow, YoungDiagram.card_ofPartition]
  have hpow : a ^ d * b ^ d * X ^ d = (a * b * X) ^ d := by
    ring
  rw [hpow, norm_pow]
  exact one_le_pow₀ habX

end PaperLib.Automorphic.AnalyticCauchyConvergence
