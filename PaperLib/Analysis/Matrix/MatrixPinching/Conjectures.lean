module

public import PaperLib.Analysis.Matrix.MatrixPinching.Pinching
public import PaperLib.Analysis.Matrix.MatrixPinching.WordTrace

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# BMV Trace Inequalities, Spectral-Pinching Refinements, and Open Conjectures

Between the Lie–Trotter matrix exponential trace $\mathrm{tr}\exp(n \log A + m \log B)$ and the
clustered Golden–Thompson upper bound $\mathrm{tr}(A^n B^m)$, several structural inequalities
compare the normalized two-letter word-trace average $\mathcal{A}_{n,m}(A, B)$
(`PaperLib.Matrix.wordTraceAvg`) with exponential and pinched counterparts:

1. **Hägele's / Open Quantum Problem 40 exponential lower-bound conjecture**
   (`PaperLib.Matrix.RefinedBMVLowerConjectureAt`, `PaperLib.Matrix.RefinedBMVLowerConjecture`),
   asserting $\mathrm{tr}\exp(n \log A + m \log B) \le \mathcal{A}_{n,m}(A, B)$ for positive
   definite matrices $A, B > 0$.
2. **Clustered word-trace upper-bound property** (`PaperLib.Matrix.ClusteredBMVUpperBoundAt`),
   comparing $\mathcal{A}_{n,m}(A, B) \le \mathrm{tr}(A^n B^m)$ for positive semidefinite matrices
   $A, B \ge 0$ (which holds for $m \le 2$ and $n \le 2$, and fails at $d = 3, n = m = 5$ by
   Cha 2026).
3. **Dinh's spectral-pinching lower-bound conjecture**
   (`PaperLib.Matrix.PinchingBMVConjectureAt`, `PaperLib.Matrix.PinchingBMVConjecture`), asserting
   $\mathcal{A}_{n,m}(A, E_A(B)) \le \mathcal{A}_{n,m}(A, B)$ for positive semidefinite matrices
   $A, B \ge 0$.

This module defines these canonical `Prop` predicates under standard Lean axioms (following the
`RiemannHypothesis` pattern), establishes their `ComplexOrder`-to-`ℝ` bridges and finite-index
transfer equivalences, proves the collapse
$\mathcal{A}_{n,m}(A, E_A(B)) = \mathrm{tr}(A^n E_A(B)^m)$ and its nonnegativity (yielding
conditional Bessis–Moussa–Villani word-trace positivity from Dinh's pinching conjecture), proves
unconditional commuting equalities for both pinched and exponential traces, and resolves the
unconditional low-degree regimes $m \le 1$, $n \le 1$, and Bhatia's pinching trace power
inequality $\mathrm{tr}(E_A(B)^m) \le \mathrm{tr}(B^m)$ ($n = 0$, arbitrary $m \in \mathbb{N}$).

## Main declarations

- **Canonical open conjectures & refinement predicates**:
  `PaperLib.Matrix.RefinedBMVLowerConjectureAt`, `PaperLib.Matrix.RefinedBMVLowerConjecture`,
  `PaperLib.Matrix.ClusteredBMVUpperBoundAt`, `PaperLib.Matrix.PinchingBMVConjectureAt`,
  `PaperLib.Matrix.PinchingBMVConjecture`, and `PaperLib.Matrix.IsHermitian.cfc_exp_eq_exp` (with
  `_def`, `@[grind =] *_iff`, `*_iff_re`, `*_congr`, and `at_fintype` transfers).
- **Pinched collapse & conditional BMV positivity**:
  `PaperLib.Matrix.IsHermitian.wordSum_pinch`, `PaperLib.Matrix.IsHermitian.wordAvg_pinch`,
  `PaperLib.Matrix.IsHermitian.wordTraceAvg_pinch`,
  `PaperLib.Matrix.PosSemidef.wordTraceAvg_pinch_nonneg`,
  `PaperLib.Matrix.PinchingBMVConjectureAt.wordTraceAvg_nonneg`,
  `PaperLib.Matrix.PinchingBMVConjecture.wordTraceAvg_nonneg_real`,
  `PaperLib.Matrix.PinchingBMVConjecture.wordTraceAvg_nonneg_complex`.
- **Commuting & low-degree unconditional cases**:
  `PaperLib.Matrix.IsHermitian.wordTraceAvg_pinch_eq_of_commute`,
  `PaperLib.Matrix.PosDef.trace_exp_nsmul_cfc_log_add_eq_of_commute`,
  `PaperLib.Matrix.wordTraceAvg_pinch_zero_right`,
  `PaperLib.Matrix.IsHermitian.wordTraceAvg_pinch_one_right`,
  `PaperLib.Matrix.IsHermitian.re_trace_pinch_pow_le`,
  `PaperLib.Matrix.IsHermitian.trace_pinch_pow_le`,
  `PaperLib.Matrix.pinchingBMVConjectureAt_zero_right`,
  `PaperLib.Matrix.pinchingBMVConjectureAt_one_right`,
  `PaperLib.Matrix.pinchingBMVConjectureAt_zero_left`,
  `PaperLib.Matrix.clusteredBMVUpperBoundAt_of_le_one`,
  `PaperLib.Matrix.refinedBMVLowerConjectureAt_zero_right`,
  `PaperLib.Matrix.refinedBMVLowerConjectureAt_zero_left`.

## References

- D. Bessis, P. Moussa, M. Villani, *Monotonic converging variational approximations to the
  functional integrals in quantum statistical mechanics*, J. Math. Phys. 16 (1975), 2318–2325.
- E. H. Lieb, R. Seiringer, *Equivalent forms of the Bessis–Moussa–Villani conjecture*, J. Stat.
  Phys. 115 (2004), 185–190.
- D. Hägele, *Proof of the cases $p \le 7$ of the Lieb–Seiringer formulation of the
  Bessis–Moussa–Villani conjecture*, J. Stat. Phys. 127 (2007), 1167–1171; IQOQI Open Quantum
  Problem 40.
- H. R. Stahl, *Proof of the BMV conjecture*, Acta Math. 211 (2013), 255–290.
- R. Bhatia, *Pinching, trimming, truncating, and averaging of matrices*, Amer. Math. Monthly 107
  (2000), 602–608.
- J. Cha, *Counterexample to a clustered BMV upper bound*, arXiv:2603.19927 (2026).
- T. H. Dinh, *Spectral pinching and the Bessis–Moussa–Villani trace inequality*, arXiv:2605.17782
  (2026).
-/

public section

open Polynomial
open scoped ComplexOrder InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Internal Helpers for Reality, Functional Calculus, and Reindexing -/

section Helpers

private lemma isHermitian_im_trace_eq_zero {d 𝕜 : Type*} [Fintype d] [RCLike 𝕜]
    {H : Matrix d d 𝕜} (hH : H.IsHermitian) :
    RCLike.im H.trace = 0 := by
  rw [← RCLike.conj_eq_iff_im, ← RCLike.star_def, ← trace_conjTranspose, hH.eq]

private lemma le_iff_re_le_of_im_eq_zero {𝕜 : Type*} [RCLike 𝕜] {z w : 𝕜}
    (hz : RCLike.im z = 0) (hw : RCLike.im w = 0) :
    z ≤ w ↔ RCLike.re z ≤ RCLike.re w := by
  rw [RCLike.le_iff_re_im, hz, hw]
  simp

private lemma isHermitian_cfc {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (f : ℝ → ℝ) (A : Matrix d d 𝕜) :
    (cfc f A).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f A)

private lemma isHermitian_natCast_smul_cfc_log_add {d 𝕜 : Type*} [Fintype d] [DecidableEq d]
    [RCLike 𝕜] (n m : ℕ) (A B : Matrix d d 𝕜) :
    (((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B) : Matrix d d 𝕜).IsHermitian := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have hnsmul : ∀ (k : ℕ) {H : Matrix d d 𝕜}, H.IsHermitian → (k • H).IsHermitian := by
    intro k H hH
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul]; exact ih.add hH
  exact (hnsmul n (isHermitian_cfc Real.log A)).add (hnsmul m (isHermitian_cfc Real.log B))

/-- For any Hermitian matrix $H$, the continuous functional calculus exponential `cfc Real.exp H`
coincides with the Banach-algebra exponential `NormedSpace.exp H`. -/
theorem IsHermitian.cfc_exp_eq_exp {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
    {H : Matrix d d 𝕜} (hH : H.IsHermitian) :
    cfc Real.exp H = NormedSpace.exp H := by
  open scoped _root_.Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix d d 𝕜) := _root_.Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint

private lemma trace_reindex {d₁ d₂ 𝕜 : Type*} [Fintype d₁] [Fintype d₂] [RCLike 𝕜]
    (e : d₁ ≃ d₂) (M : Matrix d₁ d₁ 𝕜) :
    (reindex e e M).trace = M.trace := by
  simp only [trace, diag_apply, reindex_apply, submatrix_apply]
  exact Equiv.sum_comp e.symm fun i ↦ M i i

private lemma posSemidef_reindex_iff {d₁ d₂ 𝕜 : Type*} [RCLike 𝕜]
    (e : d₁ ≃ d₂) (M : Matrix d₁ d₁ 𝕜) :
    (reindex e e M).PosSemidef ↔ M.PosSemidef :=
  posSemidef_submatrix_equiv e.symm

private lemma posDef_reindex_iff {d₁ d₂ 𝕜 : Type*} [RCLike 𝕜]
    (e : d₁ ≃ d₂) (M : Matrix d₁ d₁ 𝕜) :
    (reindex e e M).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa [reindex_apply] using h.submatrix e.injective,
   fun h ↦ h.submatrix e.symm.injective⟩

private lemma exp_reindex_of_isHermitian {d₁ d₂ 𝕜 : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [RCLike 𝕜] (e : d₁ ≃ d₂) {H : Matrix d₁ d₁ 𝕜}
    (hH : H.IsHermitian) :
    NormedSpace.exp (reindex e e H) = reindex e e (NormedSpace.exp H) := by
  have hH' : (reindex e e H).IsHermitian := (isHermitian_reindex_iff e).mpr hH
  rw [← IsHermitian.cfc_exp_eq_exp hH', ← IsHermitian.cfc_exp_eq_exp hH, cfc_reindex]

private lemma pinch_reindex {d₁ d₂ 𝕜 : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] [RCLike 𝕜] (e : d₁ ≃ d₂) (A B : Matrix d₁ d₁ 𝕜) :
    pinch (reindex e e A) (reindex e e B) = reindex e e (pinch A B) := by
  classical
  set s : Finset ℝ :=
    (finite_real_spectrum (A := A)).toFinset ∪
      (finite_real_spectrum (A := reindex e e A)).toFinset
  rw [pinch_eq_sum_of_subset_spectrum (reindex e e A) (reindex e e B) (s := s)
      (fun x hx ↦ Finset.mem_union_right _ (by simpa using hx)),
    pinch_eq_sum_of_subset_spectrum A B (s := s)
      (fun x hx ↦ Finset.mem_union_left _ (by simpa using hx))]
  change _ = (reindexAlgEquiv 𝕜 𝕜 e) (∑ μ ∈ s, eigenspaceProj A μ * B * eigenspaceProj A μ)
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, map_mul]
  simp only [coe_reindexAlgEquiv, eigenspaceProj_def, cfc_reindex]

private lemma wordTraceAvg_reindex {d₁ d₂ 𝕜 : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] [RCLike 𝕜] (e : d₁ ≃ d₂) (n m : ℕ) (A B : Matrix d₁ d₁ 𝕜) :
    wordTraceAvg n m (reindex e e A) (reindex e e B) = wordTraceAvg n m A B := by
  rw [wordTraceAvg_eq_inv_choose_mul_trace_wordSum, wordTraceAvg_eq_inv_choose_mul_trace_wordSum]
  congr 1
  have hsum : wordSum n m (reindex e e A) (reindex e e B) = reindex e e (wordSum n m A B) := by
    change _ = (reindexAlgEquiv 𝕜 𝕜 e) (wordSum n m A B)
    rw [wordSum_def, wordSum_def, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    exact (PaperLib.List.map_evalWord (reindexAlgEquiv 𝕜 𝕜 e) w A B).symm
  rw [hsum, trace_reindex]

end Helpers

/-! ### 1. Canonical BMV Refinement Properties and Open Conjectures -/

section Conjectures

/-- **Hägele's / Open Quantum Problem 40 lower-bound conjecture** at `(d, 𝕜, n, m)`:
for all positive definite matrices $A, B \in \mathbb{K}^{d \times d}$,
$$\mathrm{tr}\bigl(\exp(n \log A + m \log B)\bigr) \le \mathcal{A}_{n,m}(A, B)$$
in `ComplexOrder` (equivalently in `ℝ` via `PaperLib.Matrix.refinedBMVLowerConjectureAt_iff_re`,
since both traces have zero imaginary part).

Proposed by D. Hägele, *Proof of the cases $p \le 7$ of the Lieb–Seiringer formulation of the
Bessis–Moussa–Villani conjecture*, J. Stat. Phys. 127 (2007), 1167–1171 (IQOQI Open Quantum
Problem 40); see also D. Bessis, P. Moussa, M. Villani (1975), E. H. Lieb, R. Seiringer (2004),
and H. R. Stahl (2013). -/
def RefinedBMVLowerConjectureAt (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) : Prop :=
  ∀ A B : Matrix d d 𝕜, A.PosDef → B.PosDef →
    (NormedSpace.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace ≤
      wordTraceAvg n m A B

/-- Definitional unfolding of `PaperLib.Matrix.RefinedBMVLowerConjectureAt`. -/
theorem refinedBMVLowerConjectureAt_def (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) :
    RefinedBMVLowerConjectureAt d 𝕜 n m =
      ∀ A B : Matrix d d 𝕜, A.PosDef → B.PosDef →
        (NormedSpace.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace ≤
          wordTraceAvg n m A B := by rfl

/-- Logical characterization of `PaperLib.Matrix.RefinedBMVLowerConjectureAt`. -/
@[grind =]
theorem refinedBMVLowerConjectureAt_iff (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) :
    RefinedBMVLowerConjectureAt d 𝕜 n m ↔
      ∀ A B : Matrix d d 𝕜, A.PosDef → B.PosDef →
        (NormedSpace.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace ≤
          wordTraceAvg n m A B := by rfl

/-- Real-part formulation of `PaperLib.Matrix.RefinedBMVLowerConjectureAt`: since
$n \log A + m \log B$ is Hermitian, its exponential is positive definite (hence Hermitian with real
trace), and $\mathcal{A}_{n,m}(A, B)$ has zero imaginary part for Hermitian $A, B$. -/
theorem refinedBMVLowerConjectureAt_iff_re (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) :
    RefinedBMVLowerConjectureAt d 𝕜 n m ↔
      ∀ A B : Matrix d d 𝕜, A.PosDef → B.PosDef →
        RCLike.re (NormedSpace.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace ≤
          RCLike.re (wordTraceAvg n m A B) := by
  rw [refinedBMVLowerConjectureAt_iff]
  refine forall₄_congr fun A B hA hB ↦ ?_
  have hH := isHermitian_natCast_smul_cfc_log_add n m A B
  exact le_iff_re_le_of_im_eq_zero (isHermitian_im_trace_eq_zero hH.posDef_exp.isHermitian)
    (IsHermitian.im_wordTraceAvg_eq_zero hA.isHermitian hB.isHermitian n m)

/-- Equivalent formulation of `PaperLib.Matrix.RefinedBMVLowerConjectureAt` using `cfc Real.exp` in
place of `NormedSpace.exp`. -/
theorem refinedBMVLowerConjectureAt_iff_cfc_exp (d 𝕜 : Type*) [Fintype d] [DecidableEq d]
    [RCLike 𝕜] (n m : ℕ) :
    RefinedBMVLowerConjectureAt d 𝕜 n m ↔
      ∀ A B : Matrix d d 𝕜, A.PosDef → B.PosDef →
        RCLike.re (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace ≤
          RCLike.re (wordTraceAvg n m A B) := by
  rw [refinedBMVLowerConjectureAt_iff_re]
  refine forall₄_congr fun A B _ _ ↦ ?_
  rw [IsHermitian.cfc_exp_eq_exp (isHermitian_natCast_smul_cfc_log_add n m A B)]

private lemma refinedBMVLowerConjectureAt_of_equiv {d₁ d₂ 𝕜 : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [RCLike 𝕜] (e : d₁ ≃ d₂) {n m : ℕ}
    (h : RefinedBMVLowerConjectureAt d₁ 𝕜 n m) :
    RefinedBMVLowerConjectureAt d₂ 𝕜 n m := by
  rw [refinedBMVLowerConjectureAt_iff] at h ⊢
  intro A B hA hB
  have hA' : (reindex e.symm e.symm A).PosDef := (posDef_reindex_iff e.symm A).mpr hA
  have hB' : (reindex e.symm e.symm B).PosDef := (posDef_reindex_iff e.symm B).mpr hB
  have hstep := h (reindex e.symm e.symm A) (reindex e.symm e.symm B) hA' hB'
  have hlin : (n : ℝ) • cfc Real.log (reindex e.symm e.symm A) +
      (m : ℝ) • cfc Real.log (reindex e.symm e.symm B) =
      reindex e.symm e.symm ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B) := by
    rw [cfc_reindex, cfc_reindex]
    ext i j
    simp [reindex_apply, submatrix_apply]
  rw [hlin, exp_reindex_of_isHermitian e.symm (isHermitian_natCast_smul_cfc_log_add n m A B),
    trace_reindex, wordTraceAvg_reindex] at hstep
  exact hstep

/-- Invariance of `PaperLib.Matrix.RefinedBMVLowerConjectureAt` under finite index-type
equivalences. -/
theorem refinedBMVLowerConjectureAt_congr {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    RefinedBMVLowerConjectureAt d₁ 𝕜 n m ↔ RefinedBMVLowerConjectureAt d₂ 𝕜 n m :=
  ⟨refinedBMVLowerConjectureAt_of_equiv e, refinedBMVLowerConjectureAt_of_equiv e.symm⟩

/-- **Universal Hägele / Open Quantum Problem 40 lower-bound conjecture**:
`PaperLib.Matrix.RefinedBMVLowerConjectureAt` holds across all matrix dimensions $d \in \mathbb{N}$,
both scalar fields $\mathbb{R}$ and $\mathbb{C}$, and all word degrees $n, m \in \mathbb{N}$
(Hägele 2007; IQOQI Open Quantum Problem 40). -/
def RefinedBMVLowerConjecture : Prop :=
  ∀ (d n m : ℕ),
    RefinedBMVLowerConjectureAt (Fin d) ℝ n m ∧ RefinedBMVLowerConjectureAt (Fin d) ℂ n m

/-- Definitional unfolding of `PaperLib.Matrix.RefinedBMVLowerConjecture`. -/
theorem refinedBMVLowerConjecture_def :
    RefinedBMVLowerConjecture =
      ∀ (d n m : ℕ),
        RefinedBMVLowerConjectureAt (Fin d) ℝ n m ∧
          RefinedBMVLowerConjectureAt (Fin d) ℂ n m := by rfl

/-- Logical characterization of `PaperLib.Matrix.RefinedBMVLowerConjecture`. -/
@[grind =]
theorem refinedBMVLowerConjecture_iff :
    RefinedBMVLowerConjecture ↔
      ∀ (d n m : ℕ),
        RefinedBMVLowerConjectureAt (Fin d) ℝ n m ∧
          RefinedBMVLowerConjectureAt (Fin d) ℂ n m := by rfl

/-- Transfer of `PaperLib.Matrix.RefinedBMVLowerConjecture` to any finite index type `d` over `ℝ`
and `ℂ`. -/
theorem RefinedBMVLowerConjecture.at_fintype {d : Type*} [Fintype d] [DecidableEq d]
    (h : RefinedBMVLowerConjecture) (n m : ℕ) :
    RefinedBMVLowerConjectureAt d ℝ n m ∧ RefinedBMVLowerConjectureAt d ℂ n m := by
  rw [refinedBMVLowerConjecture_iff] at h
  have hfin := h (Fintype.card d) n m
  exact ⟨(refinedBMVLowerConjectureAt_congr (Fintype.equivFin d) ℝ n m).mpr hfin.1,
    (refinedBMVLowerConjectureAt_congr (Fintype.equivFin d) ℂ n m).mpr hfin.2⟩

/-- Real specialization of `PaperLib.Matrix.RefinedBMVLowerConjecture` on an arbitrary finite index
type. -/
theorem RefinedBMVLowerConjecture.at_fintype_real {d : Type*} [Fintype d] [DecidableEq d]
    (h : RefinedBMVLowerConjecture) (n m : ℕ) :
    RefinedBMVLowerConjectureAt d ℝ n m :=
  (h.at_fintype n m).1

/-- Complex specialization of `PaperLib.Matrix.RefinedBMVLowerConjecture` on an arbitrary finite
index type. -/
theorem RefinedBMVLowerConjecture.at_fintype_complex {d : Type*} [Fintype d] [DecidableEq d]
    (h : RefinedBMVLowerConjecture) (n m : ℕ) :
    RefinedBMVLowerConjectureAt d ℂ n m :=
  (h.at_fintype n m).2

/-- Universe-polymorphic characterization of `PaperLib.Matrix.RefinedBMVLowerConjecture` over
arbitrary finite index types `d : Type u`. -/
theorem refinedBMVLowerConjecture_iff_fintype.{u} :
    RefinedBMVLowerConjecture ↔
      ∀ (d : Type u) [Fintype d] [DecidableEq d] (n m : ℕ),
        RefinedBMVLowerConjectureAt d ℝ n m ∧ RefinedBMVLowerConjectureAt d ℂ n m := by
  refine ⟨fun h d _ _ n m ↦ h.at_fintype n m, fun h ↦ ?_⟩
  rw [refinedBMVLowerConjecture_iff]
  intro d n m
  have hu := h (ULift.{u} (Fin d)) n m
  exact ⟨(refinedBMVLowerConjectureAt_congr Equiv.ulift.{u} ℝ n m).mp hu.1,
    (refinedBMVLowerConjectureAt_congr Equiv.ulift.{u} ℂ n m).mp hu.2⟩

/-- **Clustered word-trace upper-bound property** at `(d, 𝕜, n, m)`:
for all positive semidefinite matrices $A, B \in \mathbb{K}^{d \times d}$,
$$\mathcal{A}_{n,m}(A, B) \le \mathrm{tr}(A^n B^m).$$

Studied alongside IQOQI Open Quantum Problem 40 (true unconditionally when $\min(n, m) \le 2$, and
disproved in general at $d = 3, n = m = 5$ by J. Cha, *Counterexample to a clustered BMV upper
bound*, arXiv:2603.19927, 2026). -/
def ClusteredBMVUpperBoundAt (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) : Prop :=
  ∀ A B : Matrix d d 𝕜, A.PosSemidef → B.PosSemidef →
    wordTraceAvg n m A B ≤ (A ^ n * B ^ m).trace

/-- Definitional unfolding of `PaperLib.Matrix.ClusteredBMVUpperBoundAt`. -/
theorem clusteredBMVUpperBoundAt_def (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) :
    ClusteredBMVUpperBoundAt d 𝕜 n m =
      ∀ A B : Matrix d d 𝕜, A.PosSemidef → B.PosSemidef →
        wordTraceAvg n m A B ≤ (A ^ n * B ^ m).trace := by rfl

/-- Logical characterization of `PaperLib.Matrix.ClusteredBMVUpperBoundAt`. -/
@[grind =]
theorem clusteredBMVUpperBoundAt_iff (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) :
    ClusteredBMVUpperBoundAt d 𝕜 n m ↔
      ∀ A B : Matrix d d 𝕜, A.PosSemidef → B.PosSemidef →
        wordTraceAvg n m A B ≤ (A ^ n * B ^ m).trace := by rfl

/-- Real-part formulation of `PaperLib.Matrix.ClusteredBMVUpperBoundAt`. -/
theorem clusteredBMVUpperBoundAt_iff_re (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) :
    ClusteredBMVUpperBoundAt d 𝕜 n m ↔
      ∀ A B : Matrix d d 𝕜, A.PosSemidef → B.PosSemidef →
        RCLike.re (wordTraceAvg n m A B) ≤ RCLike.re (A ^ n * B ^ m).trace := by
  rw [clusteredBMVUpperBoundAt_iff]
  exact forall₄_congr fun A B hA hB ↦
    IsHermitian.wordTraceAvg_le_trace_pow_mul_pow_iff_re hA.isHermitian hB.isHermitian

private lemma clusteredBMVUpperBoundAt_of_equiv {d₁ d₂ 𝕜 : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [RCLike 𝕜] (e : d₁ ≃ d₂) {n m : ℕ}
    (h : ClusteredBMVUpperBoundAt d₁ 𝕜 n m) :
    ClusteredBMVUpperBoundAt d₂ 𝕜 n m := by
  rw [clusteredBMVUpperBoundAt_iff] at h ⊢
  intro A B hA hB
  have hstep := h (reindex e.symm e.symm A) (reindex e.symm e.symm B)
    ((posSemidef_reindex_iff e.symm A).mpr hA) ((posSemidef_reindex_iff e.symm B).mpr hB)
  have hpow : (reindex e.symm e.symm A) ^ n * (reindex e.symm e.symm B) ^ m =
      reindex e.symm e.symm (A ^ n * B ^ m) := by
    change (reindexAlgEquiv 𝕜 𝕜 e.symm A) ^ n * (reindexAlgEquiv 𝕜 𝕜 e.symm B) ^ m =
      reindexAlgEquiv 𝕜 𝕜 e.symm (A ^ n * B ^ m)
    rw [← map_pow, ← map_pow, ← map_mul]
  rw [wordTraceAvg_reindex, hpow, trace_reindex] at hstep
  exact hstep

/-- Invariance of `PaperLib.Matrix.ClusteredBMVUpperBoundAt` under finite index-type
equivalences. -/
theorem clusteredBMVUpperBoundAt_congr {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    ClusteredBMVUpperBoundAt d₁ 𝕜 n m ↔ ClusteredBMVUpperBoundAt d₂ 𝕜 n m :=
  ⟨clusteredBMVUpperBoundAt_of_equiv e, clusteredBMVUpperBoundAt_of_equiv e.symm⟩

/-- **Dinh's spectral-pinching lower-bound conjecture** at `(d, 𝕜, n, m)`:
for all positive semidefinite matrices $A, B \in \mathbb{K}^{d \times d}$,
$$\mathcal{A}_{n,m}\bigl(A, E_A(B)\bigr) \le \mathcal{A}_{n,m}(A, B).$$

Formulated by T. H. Dinh, *Spectral pinching and the Bessis–Moussa–Villani trace inequality*,
arXiv:2605.17782 (2026); see also Bessis–Moussa–Villani (1975), Lieb–Seiringer (2004), and
Stahl (2013). -/
def PinchingBMVConjectureAt (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) : Prop :=
  ∀ A B : Matrix d d 𝕜, A.PosSemidef → B.PosSemidef →
    wordTraceAvg n m A (pinch A B) ≤ wordTraceAvg n m A B

/-- Definitional unfolding of `PaperLib.Matrix.PinchingBMVConjectureAt`. -/
theorem pinchingBMVConjectureAt_def (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) :
    PinchingBMVConjectureAt d 𝕜 n m =
      ∀ A B : Matrix d d 𝕜, A.PosSemidef → B.PosSemidef →
        wordTraceAvg n m A (pinch A B) ≤ wordTraceAvg n m A B := by rfl

/-- Logical characterization of `PaperLib.Matrix.PinchingBMVConjectureAt`. -/
@[grind =]
theorem pinchingBMVConjectureAt_iff (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) :
    PinchingBMVConjectureAt d 𝕜 n m ↔
      ∀ A B : Matrix d d 𝕜, A.PosSemidef → B.PosSemidef →
        wordTraceAvg n m A (pinch A B) ≤ wordTraceAvg n m A B := by rfl

/-- Real-part formulation of `PaperLib.Matrix.PinchingBMVConjectureAt`. -/
theorem pinchingBMVConjectureAt_iff_re (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (n m : ℕ) :
    PinchingBMVConjectureAt d 𝕜 n m ↔
      ∀ A B : Matrix d d 𝕜, A.PosSemidef → B.PosSemidef →
        RCLike.re (wordTraceAvg n m A (pinch A B)) ≤ RCLike.re (wordTraceAvg n m A B) := by
  rw [pinchingBMVConjectureAt_iff]
  refine forall₄_congr fun A B hA hB ↦ ?_
  exact le_iff_re_le_of_im_eq_zero
    (IsHermitian.im_wordTraceAvg_eq_zero hA.isHermitian (isHermitian_pinch A hB.isHermitian) n m)
    (IsHermitian.im_wordTraceAvg_eq_zero hA.isHermitian hB.isHermitian n m)

private lemma pinchingBMVConjectureAt_of_equiv {d₁ d₂ 𝕜 : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [RCLike 𝕜] (e : d₁ ≃ d₂) {n m : ℕ}
    (h : PinchingBMVConjectureAt d₁ 𝕜 n m) :
    PinchingBMVConjectureAt d₂ 𝕜 n m := by
  rw [pinchingBMVConjectureAt_iff] at h ⊢
  intro A B hA hB
  have hstep := h (reindex e.symm e.symm A) (reindex e.symm e.symm B)
    ((posSemidef_reindex_iff e.symm A).mpr hA) ((posSemidef_reindex_iff e.symm B).mpr hB)
  rw [pinch_reindex, wordTraceAvg_reindex, wordTraceAvg_reindex] at hstep
  exact hstep

/-- Invariance of `PaperLib.Matrix.PinchingBMVConjectureAt` under finite index-type
equivalences. -/
theorem pinchingBMVConjectureAt_congr {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    PinchingBMVConjectureAt d₁ 𝕜 n m ↔ PinchingBMVConjectureAt d₂ 𝕜 n m :=
  ⟨pinchingBMVConjectureAt_of_equiv e, pinchingBMVConjectureAt_of_equiv e.symm⟩

/-- **Universal Dinh spectral-pinching lower-bound conjecture**:
`PaperLib.Matrix.PinchingBMVConjectureAt` holds across all matrix dimensions $d \in \mathbb{N}$,
both scalar fields $\mathbb{R}$ and $\mathbb{C}$, and all word degrees $n, m \in \mathbb{N}$
(Dinh 2026, arXiv:2605.17782). -/
def PinchingBMVConjecture : Prop :=
  ∀ (d n m : ℕ),
    PinchingBMVConjectureAt (Fin d) ℝ n m ∧ PinchingBMVConjectureAt (Fin d) ℂ n m

/-- Definitional unfolding of `PaperLib.Matrix.PinchingBMVConjecture`. -/
theorem pinchingBMVConjecture_def :
    PinchingBMVConjecture =
      ∀ (d n m : ℕ),
        PinchingBMVConjectureAt (Fin d) ℝ n m ∧
          PinchingBMVConjectureAt (Fin d) ℂ n m := by rfl

/-- Logical characterization of `PaperLib.Matrix.PinchingBMVConjecture`. -/
@[grind =]
theorem pinchingBMVConjecture_iff :
    PinchingBMVConjecture ↔
      ∀ (d n m : ℕ),
        PinchingBMVConjectureAt (Fin d) ℝ n m ∧
          PinchingBMVConjectureAt (Fin d) ℂ n m := by rfl

/-- Transfer of `PaperLib.Matrix.PinchingBMVConjecture` to any finite index type `d` over `ℝ` and
`ℂ`. -/
theorem PinchingBMVConjecture.at_fintype {d : Type*} [Fintype d] [DecidableEq d]
    (h : PinchingBMVConjecture) (n m : ℕ) :
    PinchingBMVConjectureAt d ℝ n m ∧ PinchingBMVConjectureAt d ℂ n m := by
  rw [pinchingBMVConjecture_iff] at h
  have hfin := h (Fintype.card d) n m
  exact ⟨(pinchingBMVConjectureAt_congr (Fintype.equivFin d) ℝ n m).mpr hfin.1,
    (pinchingBMVConjectureAt_congr (Fintype.equivFin d) ℂ n m).mpr hfin.2⟩

/-- Real specialization of `PaperLib.Matrix.PinchingBMVConjecture` on an arbitrary finite index
type. -/
theorem PinchingBMVConjecture.at_fintype_real {d : Type*} [Fintype d] [DecidableEq d]
    (h : PinchingBMVConjecture) (n m : ℕ) :
    PinchingBMVConjectureAt d ℝ n m :=
  (h.at_fintype n m).1

/-- Complex specialization of `PaperLib.Matrix.PinchingBMVConjecture` on an arbitrary finite index
type. -/
theorem PinchingBMVConjecture.at_fintype_complex {d : Type*} [Fintype d] [DecidableEq d]
    (h : PinchingBMVConjecture) (n m : ℕ) :
    PinchingBMVConjectureAt d ℂ n m :=
  (h.at_fintype n m).2

/-- Universe-polymorphic characterization of `PaperLib.Matrix.PinchingBMVConjecture` over arbitrary
finite index types `d : Type u`. -/
theorem pinchingBMVConjecture_iff_fintype.{u} :
    PinchingBMVConjecture ↔
      ∀ (d : Type u) [Fintype d] [DecidableEq d] (n m : ℕ),
        PinchingBMVConjectureAt d ℝ n m ∧ PinchingBMVConjectureAt d ℂ n m := by
  refine ⟨fun h d _ _ n m ↦ h.at_fintype n m, fun h ↦ ?_⟩
  rw [pinchingBMVConjecture_iff]
  intro d n m
  have hu := h (ULift.{u} (Fin d)) n m
  exact ⟨(pinchingBMVConjectureAt_congr Equiv.ulift.{u} ℝ n m).mp hu.1,
    (pinchingBMVConjectureAt_congr Equiv.ulift.{u} ℂ n m).mp hu.2⟩

end Conjectures

/-! ### 2. Pinched Word-Trace Collapse and Unconditional Elementary Cases -/

section Elementary

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-! #### (i) Pinched word-trace collapse -/

/-- Because $E_A(B)$ commutes with a Hermitian matrix $A$, the noncommutative word sum
$S_{n,m}(A, E_A(B))$ collapses to $\binom{n+m}{n} A^n E_A(B)^m$. -/
theorem IsHermitian.wordSum_pinch {A : Matrix d d 𝕜} (hA : A.IsHermitian) (B : Matrix d d 𝕜)
    (n m : ℕ) :
    PaperLib.Matrix.wordSum n m A (pinch A B) = (n + m).choose n • (A ^ n * (pinch A B) ^ m) :=
  PaperLib.Commute.wordSum_eq (IsHermitian.commute_pinch hA B) n m

/-- For a Hermitian matrix $A$, the normalized word average $\overline{S}_{n,m}(A, E_A(B))$
collapses to the single commuting product $A^n E_A(B)^m$. -/
theorem IsHermitian.wordAvg_pinch {A : Matrix d d 𝕜} (hA : A.IsHermitian) (B : Matrix d d 𝕜)
    (n m : ℕ) :
    wordAvg n m A (pinch A B) = A ^ n * (pinch A B) ^ m := by
  have hne : ((n + m).choose n : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n m)).ne'
  rw [wordAvg_def, IsHermitian.wordSum_pinch hA, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- For a Hermitian matrix $A$, the normalized word-trace average $\mathcal{A}_{n,m}(A, E_A(B))$
collapses to $\mathrm{tr}(A^n E_A(B)^m)$. -/
theorem IsHermitian.wordTraceAvg_pinch {A : Matrix d d 𝕜} (hA : A.IsHermitian) (B : Matrix d d 𝕜)
    (n m : ℕ) :
    wordTraceAvg n m A (pinch A B) = (A ^ n * (pinch A B) ^ m).trace :=
  PaperLib.Commute.wordTraceAvg_eq (IsHermitian.commute_pinch hA B) n m

/-- Real-part form of the pinched word-trace identity
$\mathrm{Re}\,\mathcal{A}_{n,m}(A, E_A(B)) = \mathrm{Re}\,\mathrm{tr}(A^n E_A(B)^m)$ for Hermitian
$A$. -/
theorem IsHermitian.re_wordTraceAvg_pinch {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (B : Matrix d d 𝕜) (n m : ℕ) :
    RCLike.re (wordTraceAvg n m A (pinch A B)) = RCLike.re (A ^ n * (pinch A B) ^ m).trace :=
  congrArg RCLike.re (IsHermitian.wordTraceAvg_pinch hA B n m)

/-- When both $A$ and $B$ are Hermitian, $\mathrm{tr}(A^n E_A(B)^m)$ is real and equals
$\mathcal{A}_{n,m}(A, E_A(B))$. -/
theorem IsHermitian.coe_re_trace_pow_mul_pinch_pow {A B : Matrix d d 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (n m : ℕ) :
    ((RCLike.re (A ^ n * (pinch A B) ^ m).trace : ℝ) : 𝕜) = wordTraceAvg n m A (pinch A B) := by
  rw [← IsHermitian.wordTraceAvg_pinch hA B n m]
  exact IsHermitian.coe_re_wordTraceAvg hA (isHermitian_pinch A hB) n m

/-! #### (ii) Nonnegativity of the pinched lower bound and conditional BMV positivity -/

/-- If $A \ge 0$ and $B \ge 0$, then $E_A(B) \ge 0$ and $\mathrm{tr}(A^n E_A(B)^m) \ge 0$ in
`ComplexOrder`. -/
theorem PosSemidef.trace_pow_mul_pinch_pow_nonneg {A B : Matrix d d 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (n m : ℕ) :
    0 ≤ (A ^ n * (pinch A B) ^ m).trace :=
  PosSemidef.trace_pow_mul_pow_nonneg hA (posSemidef_pinch A hB) n m

/-- Real-part nonnegativity $0 \le \mathrm{Re}\,\mathrm{tr}(A^n E_A(B)^m)$ for $A \ge 0$ and
$B \ge 0$. -/
theorem PosSemidef.re_trace_pow_mul_pinch_pow_nonneg {A B : Matrix d d 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (n m : ℕ) :
    0 ≤ RCLike.re (A ^ n * (pinch A B) ^ m).trace :=
  PosSemidef.re_trace_pow_mul_pow_nonneg hA (posSemidef_pinch A hB) n m

/-- Nonnegativity $0 \le \mathcal{A}_{n,m}(A, E_A(B))$ of the pinched word-trace average for
positive semidefinite $A, B \ge 0$. -/
theorem PosSemidef.wordTraceAvg_pinch_nonneg {A B : Matrix d d 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (n m : ℕ) :
    0 ≤ wordTraceAvg n m A (pinch A B) := by
  rw [IsHermitian.wordTraceAvg_pinch hA.isHermitian]
  exact PosSemidef.trace_pow_mul_pinch_pow_nonneg hA hB n m

/-- Real-part nonnegativity $0 \le \mathrm{Re}\,\mathcal{A}_{n,m}(A, E_A(B))$ for positive
semidefinite $A, B \ge 0$. -/
theorem PosSemidef.re_wordTraceAvg_pinch_nonneg {A B : Matrix d d 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (n m : ℕ) :
    0 ≤ RCLike.re (wordTraceAvg n m A (pinch A B)) := by
  rw [IsHermitian.re_wordTraceAvg_pinch hA.isHermitian]
  exact PosSemidef.re_trace_pow_mul_pinch_pow_nonneg hA hB n m

/-- Conditional BMV positivity at `(d, 𝕜, n, m)`: if
`PaperLib.Matrix.PinchingBMVConjectureAt d 𝕜 n m` holds, then every positive semidefinite pair
$A, B \ge 0$ satisfies $\mathcal{A}_{n,m}(A, B) \ge 0$ by transitivity through
$\mathcal{A}_{n,m}(A, E_A(B)) \ge 0$. -/
theorem PinchingBMVConjectureAt.wordTraceAvg_nonneg {n m : ℕ}
    (h : PinchingBMVConjectureAt d 𝕜 n m) {A B : Matrix d d 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    0 ≤ wordTraceAvg n m A B := by
  rw [pinchingBMVConjectureAt_iff] at h
  exact (PosSemidef.wordTraceAvg_pinch_nonneg hA hB n m).trans (h A B hA hB)

/-- Real-part conditional BMV positivity at `(d, 𝕜, n, m)` from
`PaperLib.Matrix.PinchingBMVConjectureAt`. -/
theorem PinchingBMVConjectureAt.re_wordTraceAvg_nonneg {n m : ℕ}
    (h : PinchingBMVConjectureAt d 𝕜 n m) {A B : Matrix d d 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    0 ≤ RCLike.re (wordTraceAvg n m A B) :=
  (RCLike.nonneg_iff.mp (h.wordTraceAvg_nonneg hA hB)).1

/-- Conditional BMV word-trace positivity over `ℝ` deduced from
`PaperLib.Matrix.PinchingBMVConjecture`. -/
theorem PinchingBMVConjecture.wordTraceAvg_nonneg_real (h : PinchingBMVConjecture)
    {A B : Matrix d d ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (n m : ℕ) :
    0 ≤ wordTraceAvg n m A B :=
  (h.at_fintype_real n m).wordTraceAvg_nonneg hA hB

/-- Conditional BMV word-trace positivity over `ℂ` deduced from
`PaperLib.Matrix.PinchingBMVConjecture`. -/
theorem PinchingBMVConjecture.wordTraceAvg_nonneg_complex (h : PinchingBMVConjecture)
    {A B : Matrix d d ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (n m : ℕ) :
    0 ≤ wordTraceAvg n m A B :=
  (h.at_fintype_complex n m).wordTraceAvg_nonneg hA hB

/-! #### (iii) Unconditional commuting equalities -/

/-- When $A$ is Hermitian and commutes with $B$, pinching fixes $B$ and both
$\mathcal{A}_{n,m}(A, E_A(B))$ and $\mathcal{A}_{n,m}(A, B)$ coincide with
$\mathrm{tr}(A^n B^m)$. -/
theorem IsHermitian.wordTraceAvg_pinch_eq_of_commute {A B : Matrix d d 𝕜} (hA : A.IsHermitian)
    (hcomm : Commute A B) (n m : ℕ) :
    wordTraceAvg n m A (pinch A B) = wordTraceAvg n m A B ∧
      wordTraceAvg n m A B = (A ^ n * B ^ m).trace := by
  rw [(IsHermitian.pinch_eq_self_iff_commute hA).mpr hcomm]
  exact ⟨rfl, PaperLib.Commute.wordTraceAvg_eq hcomm n m⟩

/-- For a positive definite matrix $P > 0$ and $k \in \mathbb{N}$,
$\exp(k \log P) = P^k$. -/
theorem PosDef.exp_natCast_smul_cfc_log {P : Matrix d d 𝕜} (hP : P.PosDef) (k : ℕ) :
    NormedSpace.exp ((k : ℝ) • cfc Real.log P) = P ^ k := by
  rw [Nat.cast_smul_eq_nsmul, _root_.Matrix.exp_nsmul, hP.exp_cfc_log]

/-- For commuting positive definite matrices $A, B > 0$,
$\exp(n \log A + m \log B) = A^n B^m$. -/
theorem PosDef.exp_nsmul_cfc_log_add_eq_of_commute {A B : Matrix d d 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hcomm : Commute A B) (n m : ℕ) :
    NormedSpace.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B) = A ^ n * B ^ m := by
  have hlog : Commute (cfc Real.log A) (cfc Real.log B) :=
    ((hcomm.cfc_real Real.log).symm.cfc_real Real.log).symm
  have hsmul : Commute ((n : ℝ) • cfc Real.log A) ((m : ℝ) • cfc Real.log B) :=
    Commute.smul_right (Commute.smul_left hlog (n : ℝ)) (m : ℝ)
  rw [_root_.Matrix.exp_add_of_commute _ _ hsmul, PosDef.exp_natCast_smul_cfc_log hA n,
    PosDef.exp_natCast_smul_cfc_log hB m]

/-- Unconditional commuting equality for Hägele's trace functional: if $A, B > 0$ commute, then
$\mathrm{tr}\exp(n \log A + m \log B) = \mathcal{A}_{n,m}(A, B)$. -/
theorem PosDef.trace_exp_nsmul_cfc_log_add_eq_of_commute {A B : Matrix d d 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hcomm : Commute A B) (n m : ℕ) :
    (NormedSpace.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace =
      wordTraceAvg n m A B := by
  rw [PosDef.exp_nsmul_cfc_log_add_eq_of_commute hA hB hcomm n m,
    PaperLib.Commute.wordTraceAvg_eq hcomm]

/-- Real-part form of `PaperLib.Matrix.PosDef.trace_exp_nsmul_cfc_log_add_eq_of_commute`. -/
theorem PosDef.re_trace_exp_nsmul_cfc_log_add_eq_of_commute {A B : Matrix d d 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hcomm : Commute A B) (n m : ℕ) :
    RCLike.re (NormedSpace.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace =
      RCLike.re (wordTraceAvg n m A B) :=
  congrArg RCLike.re (PosDef.trace_exp_nsmul_cfc_log_add_eq_of_commute hA hB hcomm n m)

/-! #### (iv)(a) Unconditional $m = 0$ and $m = 1$ pinching equalities -/

/-- At $m = 0$, $\mathcal{A}_{n,0}(A, E_A(B)) = \mathcal{A}_{n,0}(A, B) = \mathrm{tr}(A^n)$ for
all matrices $A, B$. -/
theorem wordTraceAvg_pinch_zero_right (A B : Matrix d d 𝕜) (n : ℕ) :
    wordTraceAvg n 0 A (pinch A B) = wordTraceAvg n 0 A B := by
  rw [wordTraceAvg_zero_right, wordTraceAvg_zero_right]

/-- At $m = 1$, Hilbert–Schmidt orthogonality of $B - E_A(B)$ to $A^n \in \{A\}'$ yields exact
equality $\mathcal{A}_{n,1}(A, E_A(B)) = \mathcal{A}_{n,1}(A, B) = \mathrm{tr}(A^n B)$ for every
Hermitian $A$ and arbitrary $B$. -/
theorem IsHermitian.wordTraceAvg_pinch_one_right {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (B : Matrix d d 𝕜) (n : ℕ) :
    wordTraceAvg n 1 A (pinch A B) = wordTraceAvg n 1 A B := by
  rw [wordTraceAvg_one_right, wordTraceAvg_one_right]
  have hzero :=
    IsHermitian.trace_mul_sub_pinch_eq_zero_of_commute hA ((Commute.refl A).pow_right n) B
  rw [mul_sub, trace_sub, sub_eq_zero] at hzero
  exact hzero.symm

variable (d 𝕜) in
/-- Dinh's spectral-pinching inequality holds unconditionally with equality at $m = 0$. -/
theorem pinchingBMVConjectureAt_zero_right (n : ℕ) :
    PinchingBMVConjectureAt d 𝕜 n 0 := by
  rw [pinchingBMVConjectureAt_iff]
  exact fun A B _ _ ↦ (wordTraceAvg_pinch_zero_right A B n).le

variable (d 𝕜) in
/-- Dinh's spectral-pinching inequality holds unconditionally with equality at $m = 1$. -/
theorem pinchingBMVConjectureAt_one_right (n : ℕ) :
    PinchingBMVConjectureAt d 𝕜 n 1 := by
  rw [pinchingBMVConjectureAt_iff]
  exact fun _ B hA _ ↦ (IsHermitian.wordTraceAvg_pinch_one_right hA.isHermitian B n).le

/-! #### (iv)(b) Unconditional $m \le 1$ and $n \le 1$ clustered equalities -/

/-- Whenever $n \le 1$ or $m \le 1$, cyclic invariance of the trace collapses
$\mathcal{A}_{n,m}(A, B)$ unconditionally to $\mathrm{tr}(A^n B^m)$ for arbitrary matrices
$A, B$. -/
theorem wordTraceAvg_eq_trace_pow_mul_pow_of_le_one (A B : Matrix d d 𝕜) {n m : ℕ}
    (h : n ≤ 1 ∨ m ≤ 1) :
    wordTraceAvg n m A B = (A ^ n * B ^ m).trace := by
  rcases h with hn | hm
  · interval_cases n <;> simp
  · interval_cases m <;> simp

variable (d 𝕜) in
/-- The clustered BMV upper bound holds unconditionally with equality at $m = 0$. -/
theorem clusteredBMVUpperBoundAt_zero_right (n : ℕ) :
    ClusteredBMVUpperBoundAt d 𝕜 n 0 := by
  rw [clusteredBMVUpperBoundAt_iff]
  exact fun A B _ _ ↦ (wordTraceAvg_eq_trace_pow_mul_pow_of_le_one A B (Or.inr (Nat.zero_le 1))).le

variable (d 𝕜) in
/-- The clustered BMV upper bound holds unconditionally with equality at $m = 1$. -/
theorem clusteredBMVUpperBoundAt_one_right (n : ℕ) :
    ClusteredBMVUpperBoundAt d 𝕜 n 1 := by
  rw [clusteredBMVUpperBoundAt_iff]
  exact fun A B _ _ ↦ (wordTraceAvg_eq_trace_pow_mul_pow_of_le_one A B (Or.inr le_rfl)).le

variable (d 𝕜) in
/-- The clustered BMV upper bound holds unconditionally with equality at $n = 0$. -/
theorem clusteredBMVUpperBoundAt_zero_left (m : ℕ) :
    ClusteredBMVUpperBoundAt d 𝕜 0 m := by
  rw [clusteredBMVUpperBoundAt_iff]
  exact fun A B _ _ ↦ (wordTraceAvg_eq_trace_pow_mul_pow_of_le_one A B (Or.inl (Nat.zero_le 1))).le

variable (d 𝕜) in
/-- The clustered BMV upper bound holds unconditionally with equality at $n = 1$. -/
theorem clusteredBMVUpperBoundAt_one_left (m : ℕ) :
    ClusteredBMVUpperBoundAt d 𝕜 1 m := by
  rw [clusteredBMVUpperBoundAt_iff]
  exact fun A B _ _ ↦ (wordTraceAvg_eq_trace_pow_mul_pow_of_le_one A B (Or.inl le_rfl)).le

variable (d 𝕜) in
/-- Combined low-degree clustered BMV upper bound for $n \le 1$ or $m \le 1$. -/
theorem clusteredBMVUpperBoundAt_of_le_one {n m : ℕ} (h : n ≤ 1 ∨ m ≤ 1) :
    ClusteredBMVUpperBoundAt d 𝕜 n m := by
  rw [clusteredBMVUpperBoundAt_iff]
  exact fun A B _ _ ↦ (wordTraceAvg_eq_trace_pow_mul_pow_of_le_one A B h).le

/-! #### (iv)(c) Bhatia's pinching trace power inequality ($n = 0$, arbitrary $m$) -/

private lemma scalar_young_pow_succ_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    ((m : ℝ) + 1) * (x ^ m * y) ≤ (m : ℝ) * x ^ (m + 1) + y ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, zero_mul, pow_one]
    linarith
  | succ m ih =>
    have h1 : ((m : ℝ) + 1) * (x ^ (m + 1) * y) ≤ (m : ℝ) * x ^ (m + 2) + x * y ^ (m + 1) := calc
      ((m : ℝ) + 1) * (x ^ (m + 1) * y)
        = x * (((m : ℝ) + 1) * (x ^ m * y)) := by rw [pow_succ']; ring
      _ ≤ x * ((m : ℝ) * x ^ (m + 1) + y ^ (m + 1)) := mul_le_mul_of_nonneg_left ih hx
      _ = (m : ℝ) * x ^ (m + 2) + x * y ^ (m + 1) := by rw [pow_succ' x (m + 1)]; ring
    have hreord : (0 : ℝ) ≤ (x - y) * (x ^ (m + 1) - y ^ (m + 1)) := by
      rcases le_total y x with hyx | hxy
      · exact mul_nonneg (sub_nonneg.mpr hyx)
          (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx (m + 1)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy (m + 1)))
    have h2 : x * y ^ (m + 1) + x ^ (m + 1) * y ≤ x ^ (m + 2) + y ^ (m + 2) := by
      have hsub : 0 ≤ x ^ (m + 2) + y ^ (m + 2) - (x * y ^ (m + 1) + x ^ (m + 1) * y) := calc
        0 ≤ (x - y) * (x ^ (m + 1) - y ^ (m + 1)) := hreord
        _ = x ^ (m + 2) + y ^ (m + 2) - (x * y ^ (m + 1) + x ^ (m + 1) * y) := by
              rw [pow_succ' x (m + 1), pow_succ' y (m + 1)]; ring
      linarith
    push_cast
    linarith

private lemma re_trace_pow_eq_sum_eigenvalues_pow {H : Matrix d d 𝕜} (hH : H.IsHermitian)
    (k : ℕ) :
    RCLike.re (H ^ k).trace = ∑ i, (hH.eigenvalues i) ^ k := by
  have hcfc : cfc (fun x : ℝ ↦ x ^ k) H = H ^ k := cfc_pow_id (R := ℝ) H k hH.isSelfAdjoint
  rw [← hcfc, hH.trace_cfc]
  simp only [map_sum, RCLike.ofReal_re]

/-- **Bhatia's Pinching Trace Power Inequality** (real-part form): for every Hermitian matrix $A$,
every positive semidefinite matrix $B \ge 0$, and every $m \in \mathbb{N}$,
$$\mathrm{Re}\,\mathrm{tr}\bigl(E_A(B)^m\bigr) \le \mathrm{Re}\,\mathrm{tr}(B^m).$$ -/
theorem IsHermitian.re_trace_pinch_pow_le {A B : Matrix d d 𝕜} (hA : A.IsHermitian)
    (hB : B.PosSemidef) (m : ℕ) :
    RCLike.re ((pinch A B) ^ m).trace ≤ RCLike.re (B ^ m).trace := by
  cases m with
  | zero => simp
  | succ m =>
    set E : Matrix d d 𝕜 := pinch A B
    have hE_psd : E.PosSemidef := posSemidef_pinch A hB
    have hE : E.IsHermitian := hE_psd.isHermitian
    have hB_herm : B.IsHermitian := hB.isHermitian
    have htr_eq : (E ^ (m + 1)).trace = (E ^ m * B).trace := by
      have hzero :=
        IsHermitian.trace_mul_sub_pinch_eq_zero_of_commute hA
          ((IsHermitian.commute_pinch hA B).pow_right m) B
      rw [mul_sub, trace_sub, sub_eq_zero] at hzero
      rw [pow_succ, ← hzero]
    have hcross : RCLike.re (E ^ (m + 1)).trace =
        ∑ i, ∑ j, (hE.eigenvalues i) ^ m * hB_herm.eigenvalues j *
          ‖⟪hE.eigenvectorBasis i, hB_herm.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
      rw [htr_eq, ← cfc_pow_id (R := ℝ) E m hE.isSelfAdjoint]
      conv_lhs => rw [← cfc_id' ℝ B hB_herm.isSelfAdjoint]
      exact hE.re_trace_cfc_mul_cfc hB_herm (fun x : ℝ ↦ x ^ m) (fun x : ℝ ↦ x)
    set w : d → d → ℝ := fun i j ↦
      ‖⟪hE.eigenvectorBasis i, hB_herm.eigenvectorBasis j⟫_𝕜‖ ^ 2
    have hw_nonneg : ∀ i j, 0 ≤ w i j := fun _ _ ↦ sq_nonneg _
    have hw_row : ∀ i, ∑ j, w i j = 1 := fun i ↦ by
      simp only [w, hB_herm.eigenvectorBasis.sum_sq_norm_inner_left,
        hE.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hw_col : ∀ j, ∑ i, w i j = 1 := fun j ↦ by
      simp only [w, hE.eigenvectorBasis.sum_sq_norm_inner_right,
        hB_herm.eigenvectorBasis.orthonormal.1 j, one_pow]
    have hpoint : ∀ i j,
        ((m : ℝ) + 1) * ((hE.eigenvalues i) ^ m * hB_herm.eigenvalues j * w i j) ≤
          (m : ℝ) * (hE.eigenvalues i) ^ (m + 1) * w i j +
            (hB_herm.eigenvalues j) ^ (m + 1) * w i j := fun i j ↦ by
      have hyoung := scalar_young_pow_succ_le (hE_psd.eigenvalues_nonneg i)
        (hB.eigenvalues_nonneg j) m
      have hmul := mul_le_mul_of_nonneg_right hyoung (hw_nonneg i j)
      linarith
    have hsum_le :
        ((m : ℝ) + 1) * ∑ i, ∑ j, (hE.eigenvalues i) ^ m * hB_herm.eigenvalues j * w i j ≤
          (m : ℝ) * (∑ i, (hE.eigenvalues i) ^ (m + 1)) +
            ∑ j, (hB_herm.eigenvalues j) ^ (m + 1) := by
      calc
        ((m : ℝ) + 1) * ∑ i, ∑ j, (hE.eigenvalues i) ^ m * hB_herm.eigenvalues j * w i j
          = ∑ i, ∑ j,
              ((m : ℝ) + 1) * ((hE.eigenvalues i) ^ m * hB_herm.eigenvalues j * w i j) := by
              simp_rw [Finset.mul_sum]
        _ ≤ ∑ i, ∑ j, ((m : ℝ) * (hE.eigenvalues i) ^ (m + 1) * w i j +
              (hB_herm.eigenvalues j) ^ (m + 1) * w i j) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
        _ = (∑ i, ∑ j, (m : ℝ) * (hE.eigenvalues i) ^ (m + 1) * w i j) +
              ∑ i, ∑ j, (hB_herm.eigenvalues j) ^ (m + 1) * w i j := by
              simp_rw [Finset.sum_add_distrib]
        _ = (m : ℝ) * (∑ i, (hE.eigenvalues i) ^ (m + 1)) +
              ∑ j, (hB_herm.eigenvalues j) ^ (m + 1) := by
              have h1 : (∑ i, ∑ j, (m : ℝ) * (hE.eigenvalues i) ^ (m + 1) * w i j) =
                  (m : ℝ) * ∑ i, (hE.eigenvalues i) ^ (m + 1) := by
                simp_rw [← Finset.mul_sum, hw_row, mul_one, ← Finset.mul_sum]
              have h2 : (∑ i, ∑ j, (hB_herm.eigenvalues j) ^ (m + 1) * w i j) =
                  ∑ j, (hB_herm.eigenvalues j) ^ (m + 1) := by
                rw [Finset.sum_comm]
                simp_rw [← Finset.mul_sum, hw_col, mul_one]
              rw [h1, h2]
    rw [← hcross, ← re_trace_pow_eq_sum_eigenvalues_pow hE (m + 1),
      ← re_trace_pow_eq_sum_eigenvalues_pow hB_herm (m + 1)] at hsum_le
    linarith

/-- **Bhatia's Pinching Trace Power Inequality** in `ComplexOrder`: for every Hermitian matrix $A$,
every positive semidefinite matrix $B \ge 0$, and every $m \in \mathbb{N}$,
$\mathrm{tr}(E_A(B)^m) \le \mathrm{tr}(B^m)$. -/
theorem IsHermitian.trace_pinch_pow_le {A B : Matrix d d 𝕜} (hA : A.IsHermitian)
    (hB : B.PosSemidef) (m : ℕ) :
    ((pinch A B) ^ m).trace ≤ (B ^ m).trace := by
  have hE : ((pinch A B) ^ m).IsHermitian := (isHermitian_pinch A hB.isHermitian).pow m
  have hBm : (B ^ m).IsHermitian := hB.isHermitian.pow m
  exact (le_iff_re_le_of_im_eq_zero (isHermitian_im_trace_eq_zero hE)
    (isHermitian_im_trace_eq_zero hBm)).mpr (IsHermitian.re_trace_pinch_pow_le hA hB m)

/-- Unconditional $n = 0$ pinching word-trace inequality
$\mathcal{A}_{0,m}(A, E_A(B)) \le \mathcal{A}_{0,m}(A, B)$ for every Hermitian $A$ and positive
semidefinite $B \ge 0$. -/
theorem IsHermitian.wordTraceAvg_pinch_zero_left_le {A B : Matrix d d 𝕜} (hA : A.IsHermitian)
    (hB : B.PosSemidef) (m : ℕ) :
    wordTraceAvg 0 m A (pinch A B) ≤ wordTraceAvg 0 m A B := by
  rw [wordTraceAvg_zero_left, wordTraceAvg_zero_left]
  exact IsHermitian.trace_pinch_pow_le hA hB m

variable (d 𝕜) in
/-- Dinh's spectral-pinching conjecture holds unconditionally at $n = 0$ for all $m \in \mathbb{N}$
by Bhatia's pinching trace power inequality. -/
theorem pinchingBMVConjectureAt_zero_left (m : ℕ) :
    PinchingBMVConjectureAt d 𝕜 0 m := by
  rw [pinchingBMVConjectureAt_iff]
  exact fun _ _ hA hB ↦ IsHermitian.wordTraceAvg_pinch_zero_left_le hA.isHermitian hB m

/-! #### (iv)(d) Unconditional $m = 0$ and $n = 0$ Hägele exponential equalities -/

/-- At $m = 0$, Hägele's trace functional equals $\mathcal{A}_{n,0}(A, B) = \mathrm{tr}(A^n)$ for
every positive definite $A > 0$ and arbitrary $B$. -/
theorem PosDef.trace_exp_nsmul_cfc_log_zero_right {A : Matrix d d 𝕜} (hA : A.PosDef)
    (B : Matrix d d 𝕜) (n : ℕ) :
    (NormedSpace.exp ((n : ℝ) • cfc Real.log A + ((0 : ℕ) : ℝ) • cfc Real.log B)).trace =
      wordTraceAvg n 0 A B := by
  rw [Nat.cast_zero, zero_smul, add_zero, PosDef.exp_natCast_smul_cfc_log hA n,
    wordTraceAvg_zero_right]

/-- At $n = 0$, Hägele's trace functional equals $\mathcal{A}_{0,m}(A, B) = \mathrm{tr}(B^m)$ for
arbitrary $A$ and every positive definite $B > 0$. -/
theorem PosDef.trace_exp_nsmul_cfc_log_zero_left (A : Matrix d d 𝕜) {B : Matrix d d 𝕜}
    (hB : B.PosDef) (m : ℕ) :
    (NormedSpace.exp (((0 : ℕ) : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace =
      wordTraceAvg 0 m A B := by
  rw [Nat.cast_zero, zero_smul, zero_add, PosDef.exp_natCast_smul_cfc_log hB m,
    wordTraceAvg_zero_left]

variable (d 𝕜) in
/-- Hägele's lower-bound conjecture holds unconditionally (with equality) at $m = 0$. -/
theorem refinedBMVLowerConjectureAt_zero_right (n : ℕ) :
    RefinedBMVLowerConjectureAt d 𝕜 n 0 := by
  rw [refinedBMVLowerConjectureAt_iff]
  exact fun _ B hA _ ↦ (PosDef.trace_exp_nsmul_cfc_log_zero_right hA B n).le

variable (d 𝕜) in
/-- Hägele's lower-bound conjecture holds unconditionally (with equality) at $n = 0$. -/
theorem refinedBMVLowerConjectureAt_zero_left (m : ℕ) :
    RefinedBMVLowerConjectureAt d 𝕜 0 m := by
  rw [refinedBMVLowerConjectureAt_iff]
  exact fun A _ _ hB ↦ (PosDef.trace_exp_nsmul_cfc_log_zero_left A hB m).le

end Elementary

end PaperLib.Matrix
