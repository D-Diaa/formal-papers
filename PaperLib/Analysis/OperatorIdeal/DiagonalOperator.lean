/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Diagonal Sequence Operators on $\ell^p$ and $\ell^2$ Spaces

Bounded diagonal multiplication operators on sequence spaces $\ell^p(\iota, \mathbb{K})$ and the
complex Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{C})$:

1. **Cross-exponent diagonal operators and finite-support truncations**:
   `PaperLib.lp.diagonalMapCLM p q d hd : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^q(ι, 𝕜)` for arbitrary index types `ι`,
   `[RCLike 𝕜]`, and `1 ≤ p, q ≤ ∞`, constructed via the closed graph theorem, with Hölder and
   `ℓ^∞` constructors (`PaperLib.lp.diagonalCLMOfLe`, `PaperLib.lp.diagonalCLMOfMemℓpTop`), exact
   operator norms, automatic `ℓ^s`-summability for `1 ≤ q < p < ∞`, and finite-support truncations
   `PaperLib.lp.diagonalMapTruncation`.
2. **Pitt's compactness equivalence for diagonal operators**: exact characterization of compactness
   across `1 ≤ q < p < ∞`, `1 ≤ p < q ≤ ∞`, and `1 ≤ p = q ≤ ∞`.
3. **Hilbert-space $\ell^2(\mathbb{N}, \mathbb{C})$ diagonal $*$-representation and spectral
   calculus**: standard orthonormal basis (`PaperLib.OperatorTheory.stdBasisVec`,
   `PaperLib.OperatorTheory.stdHilbertBasis`), the isometric unital $*$-algebra homomorphism
   `PaperLib.OperatorTheory.diagOpInfty` built on `lp.diagonalCLM (p := 2)`, guarded diagonal
   operators `PaperLib.OperatorTheory.diagOp`, unitary, polynomial, initial-span, positivity, and
   continuous functional calculus square-root API, exact spectrum
   $\sigma(M_w) = \overline{\{w_n : n \in \mathbb{N}\}}$, and compactness and Riesz--Schauder
   spectrum $\{0\} \cup \{w_n : n \in \mathbb{N}\}$ for null sequences.

## Main definitions

* `PaperLib.lp.diagonalMapCLM`, `PaperLib.lp.diagonalCLMOfLe`,
  `PaperLib.lp.diagonalCLMOfMemℓpTop`, `PaperLib.lp.diagonalCLMOfBound`,
  `PaperLib.lp.diagonalMapTruncation`: cross-exponent and bounded-coefficient diagonal
  operators on `ℓ^p(ι, 𝕜)` and their finite-support truncations.
* `PaperLib.OperatorTheory.stdBasisVec`, `PaperLib.OperatorTheory.stdHilbertBasis`: the standard
  orthonormal basis vectors and canonical `HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)`.
* `PaperLib.OperatorTheory.diagOpInfty`, `PaperLib.OperatorTheory.diagOp`: the isometric unital
  $*$-algebra homomorphism `ℓ^∞(ℕ, ℂ) →⋆ₐ[ℂ] (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))` and guarded diagonal
  operators on `ℓ²(ℕ, ℂ)`.

## Main results

* `PaperLib.lp.norm_diagonalCLMOfLe`, `PaperLib.lp.norm_diagonalCLMOfMemℓpTop`,
  `PaperLib.lp.norm_diagonalCLMOfBound_le`, `PaperLib.lp.memℓp_of_diagonalMapCLM_of_lt`,
  `PaperLib.lp.tendsto_diagonalMapTruncation_of_le`: exact operator norms, norm bounds,
  automatic `ℓ^s`-summability, and finite-rank approximation of diagonal operators.
* `PaperLib.lp.isCompactOperator_diagonalMapCLM_iff_of_lt`,
  `PaperLib.lp.isCompactOperator_diagonalMapCLM_iff_of_gt`,
  `PaperLib.lp.isCompactOperator_diagonalCLM_iff`: Pitt's compactness equivalence for diagonal
  operators.
* `PaperLib.OperatorTheory.isometry_diagOpInfty`,
  `PaperLib.OperatorTheory.diagOpInfty_mem_unitary_of_norm_eq_one`,
  `PaperLib.OperatorTheory.aeval_diagOp`, `PaperLib.OperatorTheory.diagOp_ofReal_nonneg`,
  `PaperLib.OperatorTheory.cfc_sqrt_diagOp_ofReal`: isometric $*$-homomorphism, unitary,
  polynomial, positivity, and `CFC.sqrt` properties of diagonal operators on `ℓ²(ℕ, ℂ)`.
* `PaperLib.OperatorTheory.spectrum_diagOp_eq_closure_range`,
  `PaperLib.OperatorTheory.spectrum_diagOpInfty_eq_closure_range`,
  `PaperLib.OperatorTheory.isCompactOperator_diagOp_of_tendsto_zero`,
  `PaperLib.OperatorTheory.spectrum_diagOp_of_tendsto_zero`: exact spectra and compactness for
  bounded and null-sequence diagonal operators on `ℓ²(ℕ, ℂ)`.

## References

* J. B. Conway, *A Course in Functional Analysis*, Graduate Texts in Mathematics, Springer, New
  York, 1985, DOI `10.1007/978-1-4757-3828-5`.
* R. G. Douglas, *Banach Algebra Techniques in Operator Theory*, Graduate Texts in Mathematics,
  Springer, New York, 1998, DOI `10.1007/978-1-4612-1656-8`.
* Y. Abramovich and C. Aliprantis, *An Invitation to Operator Theory*, Graduate Studies in
  Mathematics, vol. 50, American Mathematical Society, 2002, DOI `10.1090/gsm/050`.
* J. B. Conway, *A Course in Operator Theory*, Graduate Studies in Mathematics, vol. 21, American
  Mathematical Society, 1999, DOI `10.1090/gsm/021`.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI `10.1007/978-1-4612-0603-3`.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos Santalucía, J. Pelant, and V. Zizler,
  *Functional Analysis and Infinite-Dimensional Geometry*, Springer, 2001,
  DOI `10.1007/978-1-4757-3480-5`.
* J. Diestel, H. Jarchow, and A. Tonge, *Absolutely Summing Operators*, Cambridge University Press,
  1995, DOI `10.1017/cbo9780511526138`.
* A. Defant and K. Floret, *Tensor Norms and Operator Ideals*, Elsevier, 1993,
  DOI `10.1016/s0304-0208(08)x7019-7`.
* J. Lindenstrauss and A. Pełczyński, *Absolutely summing operators in $L_p$-spaces and their
  applications*, Studia Mathematica **29** (1968), 275–326, DOI `10.4064/sm-29-3-275-326`.

## Tags

diagonal operator, sequence space, Pitt compactness theorem, Hilbert space, spectrum, functional
calculus
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators ENNReal NNReal Topology lp

namespace PaperLib.lp

/-! ### Section 1: Cross-exponent diagonal bounded linear operators and finite truncations -/

section DiagonalMap

variable {ι 𝕜 : Type*} [RCLike 𝕜]

private def diagonalLinearMap (p q : ℝ≥0∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    lp (fun _ : ι ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) q where
  toFun x := ⟨fun i ↦ d i * x i, hd x⟩
  map_add' x y := by ext i; simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    ext i
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]

private theorem diagonalLinearMap_seqClosedGraph (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (d : ι → 𝕜) (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (u : ℕ → lp (fun _ : ι ↦ 𝕜) p) (x : lp (fun _ : ι ↦ 𝕜) p) (y : lp (fun _ : ι ↦ 𝕜) q)
    (hux : Tendsto u atTop (𝓝 x))
    (huy : Tendsto (diagonalLinearMap p q d hd ∘ u) atTop (𝓝 y)) :
    y = diagonalLinearMap p q d hd x := by
  ext i
  have h1 : Tendsto (fun n ↦ d i * u n i) atTop (𝓝 (d i * x i)) :=
    tendsto_const_nhds.mul ((lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i).continuous.tendsto x |>.comp hux)
  have h2 : Tendsto (fun n ↦ d i * u n i) atTop (𝓝 (y i)) :=
    ((lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) q i).continuous.tendsto y |>.comp huy).congr fun _ ↦ rfl
  exact tendsto_nhds_unique h2 h1

/-- Cross-exponent diagonal bounded linear operator `ℓ^p(ι, 𝕜) →L[𝕜] ℓ^q(ι, 𝕜)` associated to a
weight `d : ι → 𝕜` mapping `ℓ^p(ι, 𝕜)` into `ℓ^q(ι, 𝕜)` via the closed graph theorem. -/
def diagonalMapCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) q :=
  ContinuousLinearMap.ofSeqClosedGraph (diagonalLinearMap_seqClosedGraph p q d hd)

private lemma diagonalMapCLM_apply_aux (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (x : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    diagonalMapCLM p q d hd x i = d i * x i := rfl

/-- Coordinatewise evaluation of `PaperLib.lp.diagonalMapCLM`. -/
@[simp, grind =]
theorem diagonalMapCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (x : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    diagonalMapCLM p q d hd x i = d i * x i :=
  diagonalMapCLM_apply_aux p q d hd x i

/-- Defining formula for `PaperLib.lp.diagonalMapCLM`. -/
theorem diagonalMapCLM_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    ⇑(diagonalMapCLM p q d hd) = fun x ↦ ⟨fun i ↦ d i * x i, hd x⟩ := by
  ext x i
  exact diagonalMapCLM_apply p q d hd x i

/-- Action of `PaperLib.lp.diagonalMapCLM` on single-coordinate basis vectors. -/
@[simp, grind =]
theorem diagonalMapCLM_single [DecidableEq ι] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (d : ι → 𝕜) (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (i : ι) (a : 𝕜) :
    diagonalMapCLM p q d hd (lp.single p i a) = lp.single q i (d i * a) := by
  ext j; rcases eq_or_ne j i with rfl | hji <;> simp [lp.single_apply, *]

/-- For `p = q` and `d : ℓ^∞(ι, 𝕜)`, `PaperLib.lp.diagonalMapCLM` coincides with `lp.diagonalCLM`.
-/
theorem diagonalMapCLM_eq_diagonalCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℓ^∞(ι, 𝕜))
    (hd : ∀ x : ℓ^p(ι, 𝕜), Memℓp (fun i ↦ d i * x i) p) :
    diagonalMapCLM p p d hd = lp.diagonalCLM (p := p) d := by ext x i; simp

private lemma holderTriple_of_le {p q s : ℝ≥0∞} (hqp : q ≤ p) (hs : 1 / s = 1 / q - 1 / p) :
    s.HolderTriple p q := by
  refine ⟨?_⟩; simp only [one_div] at hs
  rw [hs, tsub_add_cancel_of_le (ENNReal.inv_le_inv.2 hqp)]

private lemma one_le_of_inv_eq_sub {p q s : ℝ≥0∞} [Fact (1 ≤ q)]
    (hs : 1 / s = 1 / q - 1 / p) : 1 ≤ s := by
  simp only [one_div] at hs
  have hs_inv : s⁻¹ ≤ 1 := hs ▸ tsub_le_self.trans (ENNReal.inv_le_one.2 Fact.out)
  simpa using ENNReal.inv_le_inv.2 hs_inv

private lemma memℓp_mul_of_le {p q s : ℝ≥0∞} (hqp : q ≤ p) (hs : 1 / s = 1 / q - 1 / p)
    {d : ι → 𝕜} (hd : Memℓp d s) (x : lp (fun _ : ι ↦ 𝕜) p) : Memℓp (fun i ↦ d i * x i) q := by
  have : s.HolderTriple p q := holderTriple_of_le hqp hs
  exact Memℓp.holder q hd (lp.memℓp x) (fun _ ↦ ContinuousLinearMap.mul 𝕜 𝕜)
    (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜)

/-- Constructor for `PaperLib.lp.diagonalMapCLM` when `q ≤ p` and `Memℓp d s` with
`1 / s = 1 / q - 1 / p`. -/
def diagonalCLMOfLe (p q s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p)
    (hs : 1 / s = 1 / q - 1 / p) (d : ι → 𝕜) (hd : Memℓp d s) :
    lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) q :=
  diagonalMapCLM p q d (memℓp_mul_of_le hqp hs hd)

/-- Coordinatewise evaluation of `PaperLib.lp.diagonalCLMOfLe`. -/
@[simp, grind =]
theorem diagonalCLMOfLe_apply (p q s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p)
    (hs : 1 / s = 1 / q - 1 / p) (d : ι → 𝕜) (hd : Memℓp d s)
    (x : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    diagonalCLMOfLe p q s hqp hs d hd x i = d i * x i := by
  rw [diagonalCLMOfLe, diagonalMapCLM_apply]

/-- Action of `PaperLib.lp.diagonalCLMOfLe` on single-coordinate basis vectors. -/
@[simp, grind =]
theorem diagonalCLMOfLe_single [DecidableEq ι] (p q s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (hs : 1 / s = 1 / q - 1 / p) (d : ι → 𝕜) (hd : Memℓp d s)
    (i : ι) (a : 𝕜) :
    diagonalCLMOfLe p q s hqp hs d hd (lp.single p i a) = lp.single q i (d i * a) :=
  diagonalMapCLM_single p q d (memℓp_mul_of_le hqp hs hd) i a

private lemma memℓp_mul_of_le_top {p q : ℝ≥0∞} (hpq : p ≤ q) {d : ι → 𝕜} (hd : Memℓp d ∞)
    (x : lp (fun _ : ι ↦ 𝕜) p) : Memℓp (fun i ↦ d i * x i) q :=
  hd.bilin_of_top_left (fun _ ↦ ContinuousLinearMap.mul 𝕜 𝕜)
    (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) ((lp.memℓp x).of_exponent_ge hpq)

/-- Constructor for `PaperLib.lp.diagonalMapCLM` when `p ≤ q` and `Memℓp d ∞`. -/
def diagonalCLMOfMemℓpTop (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (d : ι → 𝕜) (hd : Memℓp d ∞) :
    lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) q :=
  diagonalMapCLM p q d (memℓp_mul_of_le_top hpq hd)

/-- Coordinatewise evaluation of `PaperLib.lp.diagonalCLMOfMemℓpTop`. -/
@[simp, grind =]
theorem diagonalCLMOfMemℓpTop_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (d : ι → 𝕜) (hd : Memℓp d ∞) (x : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    diagonalCLMOfMemℓpTop p q hpq d hd x i = d i * x i := by
  rw [diagonalCLMOfMemℓpTop, diagonalMapCLM_apply]

/-- Action of `PaperLib.lp.diagonalCLMOfMemℓpTop` on single-coordinate basis vectors. -/
@[simp, grind =]
theorem diagonalCLMOfMemℓpTop_single [DecidableEq ι] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (d : ι → 𝕜) (hd : Memℓp d ∞) (i : ι) (a : 𝕜) :
    diagonalCLMOfMemℓpTop p q hpq d hd (lp.single p i a) = lp.single q i (d i * a) :=
  diagonalMapCLM_single p q d (memℓp_mul_of_le_top hpq hd) i a

/-- Every entry norm `‖d i‖` is bounded above by `‖PaperLib.lp.diagonalMapCLM p q d hd‖`. -/
theorem norm_apply_le_norm_diagonalMapCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (d : ι → 𝕜) (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) (i : ι) :
    ‖d i‖ ≤ ‖diagonalMapCLM p q d hd‖ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  simpa [lp.norm_single hp0, lp.norm_single hq0] using
    (diagonalMapCLM p q d hd).le_opNorm (lp.single p i (1 : 𝕜))

/-- Every weight `d : ι → 𝕜` defining a bounded diagonal map `PaperLib.lp.diagonalMapCLM p q d hd`
belongs to `Memℓp d ∞`. -/
theorem memℓp_top_of_diagonalMapCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) : Memℓp d ∞ :=
  memℓp_infty ⟨‖diagonalMapCLM p q d hd‖, fun _ ⟨i, hi⟩ ↦
    hi ▸ norm_apply_le_norm_diagonalMapCLM p q d hd i⟩

private lemma norm_holder_mul_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [p.HolderTriple q r] (a : lp (fun _ : ι ↦ 𝕜) p) (b : lp (fun _ : ι ↦ 𝕜) q) :
    ‖lp.holder r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (K := 1)
      (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hmul : ∀ _ : ι, ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : NNReal) : ℝ) := fun _ ↦ by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜
  have hB : ‖lp.holderL (p := p) (q := q) r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul‖ ≤
      1 := by
    simpa using lp.norm_holderL_le r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul
  have hop := (lp.holderL (p := p) (q := q) r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜)
    hmul).le_opNorm₂ a b
  have heq : lp.holder r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (K := 1)
      (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) a b =
      lp.holderL (p := p) (q := q) r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul a b := rfl
  rw [heq]
  simpa using hop.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (norm_nonneg a)) (norm_nonneg b))

/-- Exact operator norm of `PaperLib.lp.diagonalCLMOfMemℓpTop` for `p ≤ q`. -/
theorem norm_diagonalCLMOfMemℓpTop (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (d : ι → 𝕜) (hd : Memℓp d ∞) :
    ‖diagonalCLMOfMemℓpTop p q hpq d hd‖ = ‖(⟨d, hd⟩ : ℓ^∞(ι, 𝕜))‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  let dInf : ℓ^∞(ι, 𝕜) := ⟨d, hd⟩
  refine le_antisymm ?_ (lp.norm_le_of_forall_le (norm_nonneg _)
    (norm_apply_le_norm_diagonalMapCLM p q d _))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg dInf) fun x ↦ ?_
  let xq : ℓ^q(ι, 𝕜) := ⟨x, (lp.memℓp x).of_exponent_ge hpq⟩
  calc
    ‖diagonalCLMOfMemℓpTop p q hpq d hd x‖
        ≤ ‖‖dInf‖ • lp.toNorm xq‖ := by
          refine lp.norm_mono hq0 fun i ↦ ?_
          rw [diagonalCLMOfMemℓpTop_apply, norm_mul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          change ‖d i‖ * ‖x i‖ ≤ ‖‖dInf‖ * ‖xq i‖‖
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg dInf),
            abs_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right
            (lp.norm_apply_le_norm ENNReal.top_ne_zero dInf i) (norm_nonneg _)
    _ = ‖dInf‖ * ‖xq‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg dInf), lp.norm_toNorm]
    _ ≤ ‖dInf‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left (lp.norm_le_norm_of_exponent_le hp0 hpq fun _ ↦ rfl)
            (norm_nonneg _)

private lemma toReal_inv_eq_sub_of_lt {p q s : ℝ≥0∞} [Fact (1 ≤ q)] (hqp : q < p)
    (hs : 1 / s = 1 / q - 1 / p) : 1 / s.toReal = 1 / q.toReal - 1 / p.toReal := by
  have h1 : (1 / s).toReal = (1 / q - 1 / p).toReal := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_sub_of_le (ENNReal.div_le_div_left hqp.le 1)
      (ENNReal.div_ne_top ENNReal.one_ne_top (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'),
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_one] at h1
  exact h1

private lemma finset_sum_rpow_le_norm_diagonalMapCLM {p q s : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hqp : q < p) (hp_top : p ≠ ∞) (hs : 1 / s = 1 / q - 1 / p)
    (d : ι → 𝕜) (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (F : Finset ι) :
    ∑ i ∈ F, ‖d i‖ ^ s.toReal ≤ ‖diagonalMapCLM p q d hd‖ ^ s.toReal := by
  classical
  have hq_top : q ≠ ∞ := ne_top_of_lt hqp
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  have hq0 : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top
  have hs_inv : 1 / s.toReal = 1 / q.toReal - 1 / p.toReal := toReal_inv_eq_sub_of_lt hqp hs
  have hs0 : 0 < s.toReal := by
    rw [← one_div_one_div s.toReal, hs_inv]
    exact one_div_pos.2 (sub_pos.2 (one_div_lt_one_div_of_lt hq0
      ((ENNReal.toReal_lt_toReal hq_top hp_top).2 hqp)))
  let xF : lp (fun _ : ι ↦ 𝕜) p :=
    ∑ i ∈ F, lp.single p i (((‖d i‖ ^ (s.toReal / p.toReal) : ℝ) : 𝕜))
  set S := ∑ i ∈ F, ‖d i‖ ^ s.toReal
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hxF_pow : ‖xF‖ ^ p.toReal = S := by
    rw [lp.norm_sum_single hp0]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hp0.ne']
  have hDF_pow : ‖diagonalMapCLM p q d hd xF‖ ^ q.toReal = S := by
    have heq : diagonalMapCLM p q d hd xF =
        ∑ i ∈ F, lp.single q i (d i * ((‖d i‖ ^ (s.toReal / p.toReal) : ℝ) : 𝕜)) := by
      simp [xF, map_sum]
    rw [heq, lp.norm_sum_single hq0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases eq_or_ne (d i) 0 with hdi | hdi
    · simp [hdi, Real.zero_rpow hs0.ne', Real.zero_rpow hq0.ne']
    · have hpos : 0 < ‖d i‖ := norm_pos_iff.2 hdi
      rw [← Real.rpow_one_add' hpos.le (by positivity), ← Real.rpow_mul hpos.le]
      congr 1
      have hs0' : s.toReal ≠ 0 := hs0.ne'
      have hp0' : p.toReal ≠ 0 := hp0.ne'
      have hq0' : q.toReal ≠ 0 := hq0.ne'
      calc
        (1 + s.toReal / p.toReal) * q.toReal
            = s.toReal * (q.toReal * (1 / s.toReal) + q.toReal / p.toReal) := by
              field_simp [hs0', hp0']
        _ = s.toReal * (q.toReal * (1 / q.toReal - 1 / p.toReal) + q.toReal / p.toReal) := by
              rw [hs_inv]
        _ = s.toReal := by field_simp [hq0', hp0']; ring
  rcases hS0.eq_or_lt with hS_zero | hS_pos
  · rw [← hS_zero]; positivity
  have hxF_norm : ‖xF‖ = S ^ (1 / p.toReal) := by
    rw [← hxF_pow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hDF_norm : ‖diagonalMapCLM p q d hd xF‖ = S ^ (1 / q.toReal) := by
    rw [← hDF_pow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hop := (diagonalMapCLM p q d hd).le_opNorm xF
  rw [hDF_norm, hxF_norm] at hop
  have hdiv : S ^ (1 / s.toReal) ≤ ‖diagonalMapCLM p q d hd‖ := by
    rw [hs_inv, Real.rpow_sub hS_pos]
    exact div_le_of_le_mul₀ (Real.rpow_nonneg hS0 _) (norm_nonneg _) hop
  exact (Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hdiv hs0.le).trans_eq' (by
    rw [← Real.rpow_mul hS0, one_div_mul_cancel hs0.ne', Real.rpow_one])

/-- Exact operator norm of `PaperLib.lp.diagonalCLMOfLe` for `q ≤ p` and `1 / s = 1 / q - 1 / p`.
-/
theorem norm_diagonalCLMOfLe (p q s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p)
    (hs : 1 / s = 1 / q - 1 / p) (d : ι → 𝕜) (hd : Memℓp d s) :
    ‖diagonalCLMOfLe p q s hqp hs d hd‖ = ‖(⟨d, hd⟩ : lp (fun _ : ι ↦ 𝕜) s)‖ := by
  have : Fact (1 ≤ s) := ⟨one_le_of_inv_eq_sub hs⟩
  have : s.HolderTriple p q := holderTriple_of_le hqp hs
  let dS : lp (fun _ : ι ↦ 𝕜) s := ⟨d, hd⟩
  have hupp : ‖diagonalCLMOfLe p q s hqp hs d hd‖ ≤ ‖dS‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg dS) fun x ↦ ?_
    have heq : diagonalCLMOfLe p q s hqp hs d hd x =
        lp.holder q (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (K := 1)
          (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) dS x := by
      ext i
      simp [diagonalCLMOfLe_apply, dS, ContinuousLinearMap.mul_apply']
    rw [heq]; exact norm_holder_mul_le dS x
  refine le_antisymm hupp ?_
  rcases eq_or_ne s ∞ with rfl | hs_top
  · exact lp.norm_le_of_forall_le (norm_nonneg _) (norm_apply_le_norm_diagonalMapCLM p q d _)
  have hs0 : 0 < s.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne' hs_top
  refine lp.norm_le_of_forall_sum_le hs0 (norm_nonneg _) fun F ↦ ?_
  classical
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hsq : s = q := by
      rw [ENNReal.div_top, tsub_zero, one_div, one_div, inv_inj] at hs
      exact hs
    subst hsq
    let xF : lp (fun _ : ι ↦ 𝕜) ∞ := ∑ i ∈ F, lp.single ∞ i (1 : 𝕜)
    have hxF_norm : ‖xF‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun i ↦ by
      simp only [xF, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
      split_ifs <;> simp
    have hsub : ∑ i ∈ F, ‖d i‖ ^ s.toReal ≤
        ‖diagonalCLMOfLe ∞ s s hqp hs d hd xF‖ ^ s.toReal := by
      calc
        ∑ i ∈ F, ‖d i‖ ^ s.toReal
            = ∑ i ∈ F, ‖diagonalCLMOfLe ∞ s s hqp hs d hd xF i‖ ^ s.toReal :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hcoord : diagonalCLMOfLe ∞ s s hqp hs d hd xF i = d i := by
                  simp only [diagonalCLMOfLe_apply, xF, lp.coeFn_sum, Finset.sum_apply,
                    lp.coeFn_single]
                  rw [Finset.sum_pi_single, ite_eq_left_iff.2 fun h ↦ absurd hi h, mul_one]
                rw [hcoord]
        _ ≤ ‖diagonalCLMOfLe ∞ s s hqp hs d hd xF‖ ^ s.toReal :=
              lp.sum_rpow_le_norm_rpow hs0 _ F
    have hle1 : (∑ i ∈ F, ‖d i‖ ^ s.toReal) ^ (1 / s.toReal) ≤
        ‖diagonalCLMOfLe ∞ s s hqp hs d hd‖ :=
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsub
        (one_div_nonneg.2 hs0.le)).trans_eq (by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hs0.ne',
            Real.rpow_one]) |>.trans
        ((diagonalCLMOfLe ∞ s s hqp hs d hd).le_opNorm xF |>.trans
          (mul_le_of_le_one_right (norm_nonneg _) hxF_norm))
    exact (Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
      hle1 hs0.le).trans_eq' (by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          one_div_mul_cancel hs0.ne', Real.rpow_one])
  · have hqp_lt : q < p := lt_of_le_of_ne hqp fun h ↦ by
      rw [h, tsub_self, one_div, ENNReal.inv_eq_zero] at hs
      exact hs_top hs
    exact finset_sum_rpow_le_norm_diagonalMapCLM hqp_lt hp_top hs d _ F

/-- When `1 ≤ q < p < ∞`, any weight `d` defining `PaperLib.lp.diagonalMapCLM p q d hd` satisfies
`Memℓp d s` with `1 / s = 1 / q - 1 / p`. -/
theorem memℓp_of_diagonalMapCLM_of_lt {p q s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q < p) (hp_top : p ≠ ∞) (hs : 1 / s = 1 / q - 1 / p) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) : Memℓp d s :=
  memℓp_gen' (C := ‖diagonalMapCLM p q d hd‖ ^ s.toReal)
    (finset_sum_rpow_le_norm_diagonalMapCLM hqp hp_top hs d hd)

/-! ### Finite-support truncations of `PaperLib.lp.diagonalMapCLM` -/

section Truncation

variable [DecidableEq ι]

private lemma memℓp_ite_mul (p q : ℝ≥0∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) (s : Finset ι)
    (x : lp (fun _ : ι ↦ 𝕜) p) : Memℓp (fun i ↦ (if i ∈ s then d i else 0) * x i) q :=
  ((hd x).norm.mono fun i ↦ by
    by_cases hi : i ∈ s
    · simp [hi]
    · simpa [hi] using norm_nonneg (d i * x i)).of_norm

/-- Finite-support coordinate truncation of `PaperLib.lp.diagonalMapCLM p q d hd` on a finite set
`s`. -/
def diagonalMapTruncation (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) (s : Finset ι) :
    lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) q :=
  diagonalMapCLM p q (fun i ↦ if i ∈ s then d i else 0) (memℓp_ite_mul p q d hd s)

/-- Coordinatewise evaluation of `PaperLib.lp.diagonalMapTruncation`. -/
@[simp, grind =]
theorem diagonalMapTruncation_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) (s : Finset ι)
    (x : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    diagonalMapTruncation p q d hd s x i = if i ∈ s then d i * x i else 0 := by
  rw [diagonalMapTruncation, diagonalMapCLM_apply]
  split_ifs <;> simp

/-- Action of `PaperLib.lp.diagonalMapTruncation` on single-coordinate basis vectors. -/
@[simp, grind =]
theorem diagonalMapTruncation_single (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) (s : Finset ι)
    (i : ι) (a : 𝕜) :
    diagonalMapTruncation p q d hd s (lp.single p i a) =
      if i ∈ s then lp.single q i (d i * a) else 0 := by
  ext j
  by_cases his : i ∈ s <;> by_cases hji : j = i <;> simp [his, hji, lp.single_apply]

/-- Rank-one sum decomposition of `PaperLib.lp.diagonalMapTruncation`. -/
theorem diagonalMapTruncation_eq_sum_smulRight (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (d : ι → 𝕜) (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (s : Finset ι) :
    diagonalMapTruncation p q d hd s =
      ∑ i ∈ s, (d i • lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i).smulRight (lp.single q i 1) := by
  ext x j
  simp only [diagonalMapTruncation_apply, FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum,
    ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, lp.evalCLM_apply,
    smul_eq_mul, lp.coeFn_smul, lp.coeFn_single, Pi.single_apply, mul_boole, Finset.sum_ite_eq]

/-- `PaperLib.lp.diagonalMapTruncation` has finite range and is therefore compact. -/
theorem isCompactOperator_diagonalMapTruncation (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (d : ι → 𝕜) (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (s : Finset ι) : IsCompactOperator (diagonalMapTruncation p q d hd s) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have coe_add : ∀ A B : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) q,
      ⇑(A + B) = ⇑A + ⇑B := fun _ _ ↦ rfl
  rw [diagonalMapTruncation_eq_sum_smulRight]
  induction s using Finset.cons_induction with
  | empty => simpa using isCompactOperator_zero
  | cons a s _ ih =>
    rw [Finset.sum_cons, coe_add]
    refine IsCompactOperator.add ?_ ih
    exact (isCompactOperator_of_locallyCompactSpace_dom
      (d a • lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p a)).continuous_comp
      (continuous_id.smul continuous_const)

/-- `PaperLib.lp.diagonalMapTruncation` has rank at most `s.card`. -/
theorem rank_diagonalMapTruncation_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) (s : Finset ι) :
    (diagonalMapTruncation p q d hd s).rank ≤ s.card := by
  classical
  let v : ι → lp (fun _ : ι ↦ 𝕜) q := fun i ↦ lp.single q i 1
  have hrange : LinearMap.range (diagonalMapTruncation p q d hd s).toLinearMap ≤
      Submodule.span 𝕜 (v '' (s : Set ι)) := by
    rintro _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.coe_coe]
    have hsum : diagonalMapTruncation p q d hd s x = ∑ i ∈ s, (d i * x i) • v i := by
      ext j
      simp only [diagonalMapTruncation_apply, v, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
        Pi.smul_apply, lp.coeFn_single, smul_eq_mul, Pi.single_apply, mul_boole,
        Finset.sum_ite_eq]
    rw [hsum]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  exact (Submodule.rank_mono hrange).trans (by
    rw [← Finset.coe_image]
    exact (rank_span_finset_le _).trans (by exact_mod_cast Finset.card_image_le))

/-- Operator-norm error bound for `diagonalMapCLM - diagonalMapTruncation` when `p ≤ q`. -/
theorem norm_diagonalMapCLM_sub_diagonalMapTruncation_le_of_le (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) (s : Finset ι)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i ∉ s, ‖d i‖ ≤ C) :
    ‖diagonalMapCLM p q d hd - diagonalMapTruncation p q d hd s‖ ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  let xq : ℓ^q(ι, 𝕜) := ⟨x, (lp.memℓp x).of_exponent_ge hpq⟩
  calc
    ‖(diagonalMapCLM p q d hd - diagonalMapTruncation p q d hd s) x‖
        ≤ ‖C • lp.toNorm xq‖ := by
          refine lp.norm_mono hq0 fun i ↦ ?_
          by_cases hi : i ∈ s
          · simpa [hi] using norm_nonneg ((C • lp.toNorm xq) i)
          · simpa [hi, norm_mul, abs_of_nonneg hC] using
              mul_le_mul_of_nonneg_right (hbound i hi) (norm_nonneg (x i))
    _ = C * ‖xq‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, lp.norm_toNorm]
    _ ≤ C * ‖x‖ :=
          mul_le_mul_of_nonneg_left (lp.norm_le_norm_of_exponent_le hp0 hpq fun _ ↦ rfl) hC

/-- When `p ≤ q` and `‖d i‖ → 0` along `cofinite`, finite truncations converge to
`PaperLib.lp.diagonalMapCLM` in operator norm. -/
theorem tendsto_diagonalMapTruncation_of_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (h0 : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0)) :
    Tendsto (diagonalMapTruncation p q d hd) atTop (𝓝 (diagonalMapCLM p q d hd)) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hs : {i | ¬‖d i‖ < ε / 2}.Finite :=
    eventually_cofinite.mp (h0.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨hs.toFinset, fun s hsub ↦ ?_⟩
  rw [dist_eq_norm']
  refine (norm_diagonalMapCLM_sub_diagonalMapTruncation_le_of_le p q hpq d hd s (half_pos hε).le
    fun i hi ↦ ?_).trans_lt (half_lt_self hε)
  exact le_of_lt (by by_contra h; exact hi (hsub (hs.mem_toFinset.2 h)))

end Truncation

end DiagonalMap


/-! ### Section 2: Diagonal Compactness Equivalence (Pitt's Theorem for Diagonal Operators) -/

section PittDiagonal

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- **Pitt's Theorem for diagonal operators (`1 ≤ q < p < ∞`)**:
`IsCompactOperator (diagonalMapCLM p q d hd) ↔ Summable (fun i ↦ ‖d i‖ ^ s)` where
`s = 1 / (1 / q.toReal - 1 / p.toReal)`. -/
theorem isCompactOperator_diagonalMapCLM_iff_of_lt (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q < p) (hp_top : p ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    IsCompactOperator (diagonalMapCLM p q d hd) ↔
      Summable (fun i ↦ ‖d i‖ ^ (1 / (1 / q.toReal - 1 / p.toReal))) := by
  classical
  have hq_top : q ≠ ∞ := ne_top_of_lt hqp
  have hq0 : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top
  let s : ℝ≥0∞ := (1 / q - 1 / p)⁻¹
  have hs : 1 / s = 1 / q - 1 / p := by simp [s]
  have hs_real : s.toReal = 1 / (1 / q.toReal - 1 / p.toReal) := by
    rw [← one_div_one_div s.toReal, toReal_inv_eq_sub_of_lt hqp hs]
  have hs0 : 0 < s.toReal := by
    rw [hs_real]
    exact one_div_pos.2 (sub_pos.2 (one_div_lt_one_div_of_lt hq0
      ((ENNReal.toReal_lt_toReal hq_top hp_top).2 hqp)))
  constructor
  · intro _
    simpa [hs_real] using (memℓp_gen_iff hs0).1 (memℓp_of_diagonalMapCLM_of_lt hqp hp_top hs d hd)
  · intro hsum
    have hmem : Memℓp d s := (memℓp_gen_iff hs0).2 (by simpa [hs_real] using hsum)
    have htend : Tendsto (diagonalMapTruncation p q d hd) atTop
        (𝓝 (diagonalMapCLM p q d hd)) := by
      refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
      have hsum_s : Summable (fun i ↦ ‖d i‖ ^ s.toReal) := by simpa [hs_real] using hsum
      obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.1 hsum_s.hasSum (ε ^ s.toReal)
        (Real.rpow_pos_of_pos hε _)
      refine ⟨F₀, fun F hF ↦ ?_⟩
      rw [dist_eq_norm']
      have htail_mem : Memℓp (fun i ↦ if i ∈ F then 0 else d i) s :=
        (hmem.norm.mono fun i ↦ by by_cases hi : i ∈ F <;> simp [hi]).of_norm
      have hdiff_eq : diagonalMapCLM p q d hd - diagonalMapTruncation p q d hd F =
          diagonalCLMOfLe p q s hqp.le hs (fun i ↦ if i ∈ F then 0 else d i) htail_mem := by
        ext x i; by_cases hi : i ∈ F <;> simp [hi]
      let tail : lp (fun _ : ι ↦ 𝕜) s := ⟨fun i ↦ if i ∈ F then 0 else d i, htail_mem⟩
      rw [hdiff_eq, norm_diagonalCLMOfLe]
      have htail_sum : Summable (fun i ↦ ‖if i ∈ F then (0 : 𝕜) else d i‖ ^ s.toReal) :=
        (memℓp_gen_iff hs0).1 htail_mem
      have htsum_eq : ∑' i, ‖if i ∈ F then (0 : 𝕜) else d i‖ ^ s.toReal =
          ∑' i, ‖d i‖ ^ s.toReal - ∑ i ∈ F, ‖d i‖ ^ s.toReal := by
        have hfin : ∑ i ∈ F, ‖d i‖ ^ s.toReal =
            ∑' i, if i ∈ F then ‖d i‖ ^ s.toReal else 0 :=
          (Finset.sum_congr rfl fun i hi ↦
            (ite_eq_left_iff.2 fun h ↦ absurd hi h).symm).trans
            (tsum_eq_sum (s := F) fun i hi ↦ ite_eq_right_iff.2 fun h ↦ absurd h hi).symm
        have hadd : (∑' i, ‖if i ∈ F then (0 : 𝕜) else d i‖ ^ s.toReal) +
            ∑ i ∈ F, ‖d i‖ ^ s.toReal = ∑' i, ‖d i‖ ^ s.toReal := by
          rw [hfin, ← htail_sum.tsum_add (summable_of_ne_finset_zero
            (f := fun i ↦ if i ∈ F then ‖d i‖ ^ s.toReal else 0) (s := F)
            fun i hi ↦ by simp [hi])]
          exact tsum_congr fun i ↦ by by_cases hi : i ∈ F <;> simp [hi, Real.zero_rpow hs0.ne']
        linarith
      have hlt : ∑' i, ‖d i‖ ^ s.toReal - ∑ i ∈ F, ‖d i‖ ^ s.toReal < ε ^ s.toReal := by
        linarith [(abs_lt.1 (hF₀ F hF)).1]
      have htail_eq : ‖tail‖ = (‖tail‖ ^ s.toReal) ^ (1 / s.toReal) := by
        rw [one_div]
        exact (Real.rpow_rpow_inv (lp.norm_nonneg' tail) hs0.ne').symm
      have heps_eq : (ε ^ s.toReal) ^ (1 / s.toReal) = ε := by
        rw [← Real.rpow_mul hε.le, mul_one_div_cancel hs0.ne', Real.rpow_one]
      calc
        ‖tail‖ = (‖tail‖ ^ s.toReal) ^ (1 / s.toReal) := htail_eq
        _ = (∑' i, ‖d i‖ ^ s.toReal - ∑ i ∈ F, ‖d i‖ ^ s.toReal) ^ (1 / s.toReal) := by
          rw [lp.norm_rpow_eq_tsum hs0 tail, ← htsum_eq]
        _ < (ε ^ s.toReal) ^ (1 / s.toReal) :=
          Real.rpow_lt_rpow (sub_nonneg.2 (hsum_s.sum_le_tsum F fun _ _ ↦ by positivity))
            hlt (one_div_pos.2 hs0)
        _ = ε := heps_eq
    exact isCompactOperator_of_tendsto htend
      (Eventually.of_forall (isCompactOperator_diagonalMapTruncation p q d hd))

private theorem isCompactOperator_diagonalMapCLM_iff_of_le (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    IsCompactOperator (diagonalMapCLM p q d hd) ↔ Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := by
  classical
  refine ⟨fun hcomp ↦ ?_, fun h0 ↦ isCompactOperator_of_tendsto
    (tendsto_diagonalMapTruncation_of_le p q hpq d hd h0)
    (Eventually.of_forall (isCompactOperator_diagonalMapTruncation p q d hd))⟩
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hS_inf : {i : ι | ε ≤ ‖d i‖}.Infinite := fun hfin ↦
    hfreq (eventually_cofinite.2 (by simpa [dist_eq_norm] using hfin))
  let S := {i : ι | ε ≤ ‖d i‖}
  have : Infinite S := hS_inf.to_subtype
  obtain ⟨K, hK_cpt, hK_nhds⟩ := hcomp
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 hK_nhds
  have htb : TotallyBounded (diagonalMapCLM p q d hd '' Metric.closedBall 0 (r / 2)) :=
    hK_cpt.totallyBounded.subset fun _ ⟨x, hx, hy⟩ ↦
      hy ▸ hrK (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt (half_lt_self hr)))
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.1 htb (ε * (r / 2) / 2) (by positivity)
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  have hin : ∀ i : S, ∃ y ∈ t, diagonalMapCLM p q d hd (lp.single p i.1 ((r / 2 : ℝ) : 𝕜)) ∈
      Metric.ball y (ε * (r / 2) / 2) := by
    intro i
    have hx : lp.single p i.1 ((r / 2 : ℝ) : 𝕜) ∈
        Metric.closedBall (0 : lp (fun _ : ι ↦ 𝕜) p) (r / 2) := by
      simp [Metric.mem_closedBall, lp.norm_single hp0, abs_of_pos hr]
    simpa [Set.mem_iUnion₂] using ht_cov ⟨lp.single p i.1 ((r / 2 : ℝ) : 𝕜), hx, rfl⟩
  choose g hg_mem hg_ball using hin
  have : Finite t := ht_fin
  obtain ⟨i₁, i₂, hi_ne, hgeq⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun i : S ↦ (⟨g i, hg_mem i⟩ : t)
  have hg_eq : g i₁ = g i₂ := Subtype.ext_iff.1 hgeq
  have hg2 : g i₁ ∈ Metric.ball (diagonalMapCLM p q d hd (lp.single p i₂.1 ((r / 2 : ℝ) : 𝕜)))
      (ε * (r / 2) / 2) :=
    hg_eq ▸ Metric.mem_ball_comm.1 (hg_ball i₂)
  have hdist_lt : dist (diagonalMapCLM p q d hd (lp.single p i₁.1 ((r / 2 : ℝ) : 𝕜)))
      (diagonalMapCLM p q d hd (lp.single p i₂.1 ((r / 2 : ℝ) : 𝕜))) < ε * (r / 2) :=
    (dist_triangle _ (g i₁) _).trans_lt (by
      simpa [add_halves] using add_lt_add (Metric.mem_ball.1 (hg_ball i₁)) (Metric.mem_ball.1 hg2))
  have hdist_ge : ε * (r / 2) ≤
      dist (diagonalMapCLM p q d hd (lp.single p i₁.1 ((r / 2 : ℝ) : 𝕜)))
        (diagonalMapCLM p q d hd (lp.single p i₂.1 ((r / 2 : ℝ) : 𝕜))) := by
    rw [dist_eq_norm]
    have hne_val : i₁.1 ≠ i₂.1 := fun h ↦ hi_ne (Subtype.ext h)
    have hcoord : (diagonalMapCLM p q d hd (lp.single p i₁.1 ((r / 2 : ℝ) : 𝕜)) -
        diagonalMapCLM p q d hd (lp.single p i₂.1 ((r / 2 : ℝ) : 𝕜))) i₁.1 =
        d i₁.1 * ((r / 2 : ℝ) : 𝕜) := by
      simp [lp.single_apply, Pi.single_eq_of_ne hne_val]
    calc
      ε * (r / 2) ≤ ‖d i₁.1‖ * (r / 2) :=
        mul_le_mul_of_nonneg_right i₁.2 (half_pos hr).le
      _ = ‖(diagonalMapCLM p q d hd (lp.single p i₁.1 ((r / 2 : ℝ) : 𝕜)) -
          diagonalMapCLM p q d hd (lp.single p i₂.1 ((r / 2 : ℝ) : 𝕜))) i₁.1‖ := by
        rw [hcoord, norm_mul, RCLike.norm_ofReal, abs_of_pos (half_pos hr)]
      _ ≤ ‖diagonalMapCLM p q d hd (lp.single p i₁.1 ((r / 2 : ℝ) : 𝕜)) -
          diagonalMapCLM p q d hd (lp.single p i₂.1 ((r / 2 : ℝ) : 𝕜))‖ :=
            lp.norm_apply_le_norm hq0.ne' _ i₁.1
  linarith

/-- **Pitt's Theorem for diagonal operators (`1 ≤ p < q ≤ ∞`)**:
`IsCompactOperator (diagonalMapCLM p q d hd) ↔ Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0)`. -/
theorem isCompactOperator_diagonalMapCLM_iff_of_gt (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p < q) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    IsCompactOperator (diagonalMapCLM p q d hd) ↔ Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) :=
  isCompactOperator_diagonalMapCLM_iff_of_le p q hpq.le d hd

/-- Compactness equivalence for `TauCeti`'s same-exponent `lp.diagonalCLM`:
`IsCompactOperator (lp.diagonalCLM (p := p) d) ↔ Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0)`. -/
theorem isCompactOperator_diagonalCLM_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℓ^∞(ι, 𝕜)) :
    IsCompactOperator (lp.diagonalCLM (p := p) d) ↔ Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := by
  have hd : ∀ x : ℓ^p(ι, 𝕜), Memℓp (fun i ↦ d i * x i) p := memℓp_mul_of_le_top le_rfl (lp.memℓp d)
  rw [← diagonalMapCLM_eq_diagonalCLM p d hd]
  exact isCompactOperator_diagonalMapCLM_iff_of_le p p le_rfl d hd

end PittDiagonal


section DiagonalCLMOfBound

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (d : ι → 𝕜) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j, ‖d j‖ ≤ C)

/-- Bounded-coefficient same-exponent diagonal operator `ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜)` wrapping
`lp.diagonalCLM` from an explicit uniform coefficient bound `‖d j‖ ≤ C`. -/
def diagonalCLMOfBound : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜) :=
  _root_.lp.diagonalCLM (p := p)
    ⟨d, memℓp_infty ⟨(⟨C, hC⟩ : NNReal), by rintro _ ⟨j, rfl⟩; exact hd j⟩⟩

/-- Unfolding identity identifying `PaperLib.lp.diagonalCLMOfBound` with `lp.diagonalCLM`. -/
lemma diagonalCLMOfBound_def :
    diagonalCLMOfBound p d hC hd =
      _root_.lp.diagonalCLM (p := p)
        ⟨d, memℓp_infty ⟨(⟨C, hC⟩ : NNReal), by rintro _ ⟨j, rfl⟩; exact hd j⟩⟩ := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.lp.diagonalCLMOfBound`. -/
@[simp, grind =]
lemma diagonalCLMOfBound_apply (v : ℓ^p(ι, 𝕜)) (j : ι) :
    diagonalCLMOfBound p d hC hd v j = d j * v j := by
  rw [diagonalCLMOfBound_def, _root_.lp.diagonalCLM_apply]

/-- Action of `PaperLib.lp.diagonalCLMOfBound` on single-coordinate basis vectors. -/
@[simp]
lemma diagonalCLMOfBound_single [DecidableEq ι] (j : ι) (a : 𝕜) :
    diagonalCLMOfBound p d hC hd (_root_.lp.single p j a) = _root_.lp.single p j (d j * a) := by
  ext k
  rcases eq_or_ne k j with rfl | hkj <;> simp [_root_.lp.single_apply, *]

/-- Operator norm bound `‖diagonalCLMOfBound p d hC hd‖ ≤ C`. -/
theorem norm_diagonalCLMOfBound_le :
    ‖diagonalCLMOfBound p d hC hd‖ ≤ C := by
  rw [diagonalCLMOfBound_def, _root_.lp.norm_diagonalCLM]
  change (⨆ j, ‖d j‖) ≤ C
  exact Real.iSup_le hd hC

end DiagonalCLMOfBound

end PaperLib.lp


/-! ### Section 3: Hilbert-Space $\ell^2(\mathbb{N}, \mathbb{C})$ Diagonal $*$-Representation and
Spectral Calculus -/

namespace PaperLib.OperatorTheory

section StandardBasis

open scoped InnerProductSpace ENNReal

/-- The $n$-th standard orthonormal basis vector of `ℓ²(ℕ, ℂ)`, equal to `1` at coordinate `n`
and `0` elsewhere. -/
def stdBasisVec (n : ℕ) : ℓ²(ℕ, ℂ) :=
  lp.single 2 n (1 : ℂ)

/-- The canonical Hilbert basis of `ℓ²(ℕ, ℂ)` induced by the identity isometric isomorphism. -/
def stdHilbertBasis : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ²(ℕ, ℂ))

/-- Coercion of `stdHilbertBasis` to a function is `stdBasisVec`. -/
@[simp]
lemma coe_stdHilbertBasis : ⇑stdHilbertBasis = stdBasisVec := by
  ext n : 1
  exact stdHilbertBasis.repr_self n

/-- The $n$-th vector of `stdHilbertBasis` is `stdBasisVec n`. -/
lemma stdHilbertBasis_apply (n : ℕ) : stdHilbertBasis n = stdBasisVec n := by
  rw [coe_stdHilbertBasis]

/-- Evaluating `stdBasisVec n` at `m` gives `if m = n then 1 else 0`. -/
lemma stdBasisVec_apply (n m : ℕ) :
    stdBasisVec n m = if m = n then (1 : ℂ) else 0 := by
  rw [stdBasisVec, lp.single_apply, Pi.single_apply]

/-- Evaluating `stdBasisVec n` at `n` gives `1`. -/
@[simp]
lemma stdBasisVec_apply_self (n : ℕ) : stdBasisVec n n = 1 := by
  simp [stdBasisVec_apply]

/-- Evaluating `stdBasisVec n` at `m ≠ n` gives `0`. -/
lemma stdBasisVec_apply_ne {n m : ℕ} (h : m ≠ n) : stdBasisVec n m = 0 := by
  simp [stdBasisVec_apply, h]

/-- Each standard basis vector has norm `1`. -/
@[simp]
lemma norm_stdBasisVec (n : ℕ) : ‖stdBasisVec n‖ = 1 := by
  simp [stdBasisVec]

/-- A standard basis vector is nonzero. -/
lemma stdBasisVec_ne_zero (n : ℕ) : stdBasisVec n ≠ 0 := by
  intro h
  have h1 : ‖stdBasisVec n‖ = 0 := by simp [h]
  rw [norm_stdBasisVec] at h1
  exact one_ne_zero h1

/-- The family `stdBasisVec` is orthonormal in `ℓ²(ℕ, ℂ)`. -/
lemma orthonormal_stdBasisVec : Orthonormal ℂ stdBasisVec := by
  rw [← coe_stdHilbertBasis]
  exact stdHilbertBasis.orthonormal

/-- Inner product of `stdBasisVec n` with `x : ℓ²(ℕ, ℂ)` extracts the $n$-th coordinate `x n`. -/
@[simp]
lemma inner_stdBasisVec_left (n : ℕ) (x : ℓ²(ℕ, ℂ)) : ⟪stdBasisVec n, x⟫_ℂ = x n := by
  rw [stdBasisVec, lp.inner_single_left]
  simp

/-- Inner product of `x : ℓ²(ℕ, ℂ)` with `stdBasisVec n` is `star (x n)`. -/
@[simp]
lemma inner_stdBasisVec_right (x : ℓ²(ℕ, ℂ)) (n : ℕ) : ⟪x, stdBasisVec n⟫_ℂ = star (x n) := by
  rw [stdBasisVec, lp.inner_single_right]
  simp

/-- Inner product of two standard basis vectors. -/
lemma inner_stdBasisVec (n m : ℕ) :
    ⟪stdBasisVec n, stdBasisVec m⟫_ℂ = if n = m then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_stdBasisVec n m

end StandardBasis


section BoundednessHelpers

open Filter
open scoped Topology ENNReal

/-- A complex sequence whose coordinates are uniformly bounded in norm belongs to `ℓ^∞(ℕ, ℂ)`. -/
lemma memℓp_infty_of_norm_le {w : ℕ → ℂ} {C : ℝ} (hw : ∀ n, ‖w n‖ ≤ C) :
    Memℓp w ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hw n

private lemma memℓp_infty_of_tendsto {w : ℕ → ℂ} {c : ℂ} (hw : Tendsto w atTop (𝓝 c)) :
    Memℓp w ∞ := by
  rw [memℓp_infty_iff]
  have hcof : Tendsto (fun n ↦ ‖w n‖) cofinite (𝓝 ‖c‖) := by
    simpa [Nat.cofinite_eq_atTop] using hw.norm
  exact hcof.bddAbove_range_of_cofinite

/-- A complex sequence tending to `0` along `atTop` belongs to `ℓ^∞(ℕ, ℂ)`. -/
lemma memℓp_infty_of_tendsto_zero {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 0)) :
    Memℓp w ∞ :=
  memℓp_infty_of_tendsto hw

/-- A nonnegative real sequence is bounded in `ℓ^∞(ℕ, ℂ)` if and only if its pointwise square root
is bounded in `ℓ^∞(ℕ, ℂ)`. -/
lemma memℓp_infty_sqrt_iff {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) :
    Memℓp (fun n ↦ (Real.sqrt (lam n) : ℂ)) ∞ ↔ Memℓp (fun n ↦ (lam n : ℂ)) ∞ := by
  simp only [memℓp_infty_iff, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max 0 C ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [abs_of_nonneg (hlam n), ← Real.mul_self_sqrt (hlam n), ← sq]
    have hn : Real.sqrt (lam n) ≤ max 0 C := by
      have hCn : |Real.sqrt (lam n)| ≤ C := hC ⟨n, rfl⟩
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hCn
      exact hCn.trans (le_max_right 0 C)
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
  · rintro ⟨C, hC⟩
    refine ⟨Real.sqrt C, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hCn : |lam n| ≤ C := hC ⟨n, rfl⟩
    rwa [abs_of_nonneg (hlam n)] at hCn

end BoundednessHelpers


section DiagonalStarAlgHom

open scoped InnerProductSpace ENNReal

/-- The diagonal multiplication operator on `ℓ²(ℕ, ℂ)` associated with `w : ℓ^∞(ℕ, ℂ)`, bundled
as a unital star-algebra homomorphism `ℓ^∞(ℕ, ℂ) →⋆ₐ[ℂ] (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))` wrapping
`lp.diagonalCLM (p := 2)`. -/
def diagOpInfty : ℓ^∞(ℕ, ℂ) →⋆ₐ[ℂ] (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) where
  toFun w := lp.diagonalCLM (p := 2) w
  map_one' := lp.diagonalCLM_one
  map_mul' u v := lp.diagonalCLM_mul u v
  map_zero' := lp.diagonalCLM_zero
  map_add' u v := lp.diagonalCLM_add u v
  commutes' c := by
    ext x n
    rw [lp.diagonalCLM_apply, ContinuousLinearMap.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one, lp.coeFn_smul, lp.infty_coeFn_one, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  map_star' w := by
    ext x : 1
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    ext n
    simp only [lp.diagonalCLM_apply]
    change ⟪y n, (star w) n * x n⟫_ℂ = ⟪w n * y n, x n⟫_ℂ
    simp [RCLike.inner_apply, mul_comm, mul_left_comm]

/-- `diagOpInfty w` coincides with `TauCeti`'s `lp.diagonalCLM (p := 2) w`. -/
lemma diagOpInfty_eq_diagonalCLM (w : ℓ^∞(ℕ, ℂ)) :
    diagOpInfty w = lp.diagonalCLM (p := 2) w := by
  rfl

/-- Coordinate evaluation of `diagOpInfty w x`. -/
@[simp]
lemma diagOpInfty_apply (w : ℓ^∞(ℕ, ℂ)) (x : ℓ²(ℕ, ℂ)) (n : ℕ) :
    diagOpInfty w x n = w n * x n := by
  rw [diagOpInfty_eq_diagonalCLM, lp.diagonalCLM_apply]

/-- Action of `diagOpInfty w` on the $n$-th standard basis vector. -/
@[simp]
lemma diagOpInfty_stdBasisVec (w : ℓ^∞(ℕ, ℂ)) (n : ℕ) :
    diagOpInfty w (stdBasisVec n) = w n • stdBasisVec n := by
  ext m
  simp only [diagOpInfty_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, stdBasisVec_apply]
  split_ifs with hmn
  · subst hmn; ring
  · ring

/-- `diagOpInfty` is norm-preserving: `‖diagOpInfty w‖ = ‖w‖`. -/
@[simp]
lemma norm_diagOpInfty (w : ℓ^∞(ℕ, ℂ)) : ‖diagOpInfty w‖ = ‖w‖ :=
  lp.norm_diagonalCLM w

/-- `diagOpInfty` is an isometry from `ℓ^∞(ℕ, ℂ)` into `ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)`. -/
lemma isometry_diagOpInfty : Isometry diagOpInfty :=
  AddMonoidHomClass.isometry_of_norm diagOpInfty norm_diagOpInfty

/-- Every diagonal operator `diagOpInfty w` is a normal operator. -/
instance isStarNormal_diagOpInfty (w : ℓ^∞(ℕ, ℂ)) : IsStarNormal (diagOpInfty w) where
  star_comm_self := by
    rw [Commute, SemiconjBy, ← map_star, ← map_mul, ← map_mul, mul_comm]

/-- If every coordinate of `w : ℓ^∞(ℕ, ℂ)` has norm `1`, then `diagOpInfty w` belongs to the
unitary group `unitary (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))`. -/
theorem diagOpInfty_mem_unitary_of_norm_eq_one (w : ℓ^∞(ℕ, ℂ)) (h1 : ∀ n, ‖w n‖ = 1) :
    diagOpInfty w ∈ unitary (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) := by
  have hstar_mul : star w * w = 1 := by
    ext n
    rw [lp.infty_coeFn_mul, lp.coeFn_star, lp.infty_coeFn_one, Pi.mul_apply, Pi.star_apply,
      Pi.one_apply, RCLike.star_def, Complex.conj_mul', h1 n, Complex.ofReal_one, one_pow]
  rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, mul_comm w (star w), hstar_mul, map_one]
  exact ⟨rfl, rfl⟩

/-- The diagonal continuous linear operator on `ℓ²(ℕ, ℂ)` associated with a bounded sequence
`w : ℕ → ℂ` and its explicit boundedness proof `hw : Memℓp w ∞`. -/
def diagOp (w : ℕ → ℂ) (hw : Memℓp w ∞) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  diagOpInfty ⟨w, hw⟩

/-- Unfolding identity `diagOp w hw = diagOpInfty ⟨w, hw⟩`. -/
lemma diagOp_def {w : ℕ → ℂ} (hw : Memℓp w ∞) :
    diagOp w hw = diagOpInfty ⟨w, hw⟩ := by
  rfl

/-- Coordinate evaluation of `diagOp w hw x`. -/
@[simp]
lemma diagOp_apply {w : ℕ → ℂ} (hw : Memℓp w ∞) (x : ℓ²(ℕ, ℂ)) (n : ℕ) :
    diagOp w hw x n = w n * x n := by
  rw [diagOp_def, diagOpInfty_apply]

/-- Action of `diagOp w hw` on the $n$-th standard basis vector `stdBasisVec n`. -/
@[simp]
lemma diagOp_stdBasisVec {w : ℕ → ℂ} (hw : Memℓp w ∞) (n : ℕ) :
    diagOp w hw (stdBasisVec n) = w n • stdBasisVec n :=
  diagOpInfty_stdBasisVec ⟨w, hw⟩ n

/-- Whenever `k ≤ n`, `diagOp w hw (stdBasisVec k)` belongs to the span of the initial standard
basis vectors `{stdBasisVec m | m ≤ n}`. -/
lemma diagOp_stdBasisVec_mem_span_Iic {w : ℕ → ℂ} (hw : Memℓp w ∞) {k n : ℕ} (hkn : k ≤ n) :
    diagOp w hw (stdBasisVec k) ∈ Submodule.span ℂ (stdBasisVec '' Set.Iic n) := by
  rw [diagOp_stdBasisVec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hkn, rfl⟩)

/-- Whenever `k ≤ n`, `diagOp w hw (stdHilbertBasis k)` belongs to the span of the initial
vectors `{stdHilbertBasis m | m ≤ n}`. -/
lemma diagOp_stdHilbertBasis_mem_span_Iic {w : ℕ → ℂ} (hw : Memℓp w ∞) {k n : ℕ} (hkn : k ≤ n) :
    diagOp w hw (stdHilbertBasis k) ∈
      Submodule.span ℂ ((fun m : ℕ ↦ stdHilbertBasis m) '' Set.Iic n) := by
  simpa only [coe_stdHilbertBasis] using diagOp_stdBasisVec_mem_span_Iic hw hkn

/-- For each `n`, `‖w n‖ ≤ ‖diagOp w hw‖`. -/
lemma norm_apply_le_norm_diagOp {w : ℕ → ℂ} (hw : Memℓp w ∞) (n : ℕ) :
    ‖w n‖ ≤ ‖diagOp w hw‖ := by
  rw [diagOp_def, norm_diagOpInfty]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero ⟨w, hw⟩ n

/-- The operator norm of `diagOp w hw` is the supremum `⨆ n, ‖w n‖`. -/
lemma norm_diagOp {w : ℕ → ℂ} (hw : Memℓp w ∞) : ‖diagOp w hw‖ = ⨆ n, ‖w n‖ := by
  rw [diagOp_def, norm_diagOpInfty]
  rfl

/-- If `‖w n‖ ≤ C` for all `n`, then `‖diagOp w hw‖ ≤ C`. -/
lemma norm_diagOp_le_of_forall_le {w : ℕ → ℂ} (hw : Memℓp w ∞) {C : ℝ} (hC : ∀ n, ‖w n‖ ≤ C) :
    ‖diagOp w hw‖ ≤ C := by
  rw [norm_diagOp]
  exact ciSup_le hC

/-- The diagonal operator of the zero sequence is `0`. -/
@[simp]
lemma diagOp_zero (h0 : Memℓp (0 : ℕ → ℂ) ∞) : diagOp 0 h0 = 0 :=
  map_zero diagOpInfty

/-- The diagonal operator of the constant one sequence is `1`. -/
@[simp]
lemma diagOp_one (h1 : Memℓp (1 : ℕ → ℂ) ∞) : diagOp 1 h1 = 1 :=
  map_one diagOpInfty

/-- The diagonal operator of `fun _ ↦ c` is `algebraMap ℂ _ c`. -/
@[simp]
lemma diagOp_const (c : ℂ) (hc : Memℓp (fun _ : ℕ ↦ c) ∞) :
    diagOp (fun _ ↦ c) hc = algebraMap ℂ (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) c := by
  have h : (⟨fun _ : ℕ ↦ c, hc⟩ : ℓ^∞(ℕ, ℂ)) = algebraMap ℂ ℓ^∞(ℕ, ℂ) c := by
    ext n
    rw [Algebra.algebraMap_eq_smul_one, lp.coeFn_smul, lp.infty_coeFn_one, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one]
  rw [diagOp_def, h]
  exact diagOpInfty.commutes c

/-- Addition of diagonal operators for bounded sequences. -/
lemma diagOp_add {u v : ℕ → ℂ} (hu : Memℓp u ∞) (hv : Memℓp v ∞) :
    diagOp (u + v) (hu.add hv) = diagOp u hu + diagOp v hv :=
  map_add diagOpInfty ⟨u, hu⟩ ⟨v, hv⟩

/-- Negation of a diagonal operator. -/
lemma diagOp_neg {w : ℕ → ℂ} (hw : Memℓp w ∞) :
    diagOp (-w) hw.neg = -diagOp w hw :=
  map_neg diagOpInfty ⟨w, hw⟩

/-- Subtraction of diagonal operators for bounded sequences. -/
lemma diagOp_sub {u v : ℕ → ℂ} (hu : Memℓp u ∞) (hv : Memℓp v ∞) :
    diagOp (u - v) (hu.sub hv) = diagOp u hu - diagOp v hv :=
  map_sub diagOpInfty ⟨u, hu⟩ ⟨v, hv⟩

/-- Scalar multiplication of a diagonal operator. -/
lemma diagOp_smul (c : ℂ) {w : ℕ → ℂ} (hw : Memℓp w ∞) :
    diagOp (c • w) (hw.const_smul c) = c • diagOp w hw :=
  map_smul diagOpInfty c ⟨w, hw⟩

/-- Multiplication of diagonal operators for bounded sequences. -/
lemma diagOp_mul {u v : ℕ → ℂ} (hu : Memℓp u ∞) (hv : Memℓp v ∞) :
    diagOp (u * v) (hu.infty_mul hv) = diagOp u hu * diagOp v hv :=
  map_mul diagOpInfty ⟨u, hu⟩ ⟨v, hv⟩

/-- Powers of a diagonal operator for a bounded sequence. -/
lemma diagOp_pow {w : ℕ → ℂ} (hw : Memℓp w ∞) (k : ℕ) :
    diagOp (w ^ k) (hw.infty_pow k) = diagOp w hw ^ k :=
  map_pow diagOpInfty ⟨w, hw⟩ k

/-- Any two bounded diagonal operators commute. -/
lemma commute_diagOp {u v : ℕ → ℂ} (hu : Memℓp u ∞) (hv : Memℓp v ∞) :
    Commute (diagOp u hu) (diagOp v hv) := by
  rw [Commute, SemiconjBy, ← diagOp_mul hu hv, ← diagOp_mul hv hu]
  congr 1
  exact mul_comm u v

/-- The Hilbert space adjoint (`star`) of `diagOp w hw` is `diagOp (star w) hw.star_mem`. -/
@[simp]
lemma star_diagOp {w : ℕ → ℂ} (hw : Memℓp w ∞) :
    star (diagOp w hw) = diagOp (star w) hw.star_mem :=
  (map_star diagOpInfty ⟨w, hw⟩).symm

/-- Every bounded diagonal operator `diagOp w hw` is a normal operator. -/
instance isStarNormal_diagOp {w : ℕ → ℂ} (hw : Memℓp w ∞) : IsStarNormal (diagOp w hw) :=
  isStarNormal_diagOpInfty ⟨w, hw⟩

/-- If every entry of a bounded sequence `w : ℕ → ℂ` has norm `1`, then `diagOp w hw` belongs to
the unitary group `unitary (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))`. -/
theorem diagOp_mem_unitary_of_norm_eq_one {w : ℕ → ℂ} (hw : Memℓp w ∞) (h1 : ∀ n, ‖w n‖ = 1) :
    diagOp w hw ∈ unitary (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) :=
  diagOpInfty_mem_unitary_of_norm_eq_one ⟨w, hw⟩ h1

private lemma aeval_lp_infty_apply (u : ℓ^∞(ℕ, ℂ)) (p : Polynomial ℂ) (n : ℕ) :
    (Polynomial.aeval u p : ℓ^∞(ℕ, ℂ)) n = Polynomial.aeval (u n) p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, lp.coeFn_add, Pi.add_apply, ih₁, ih₂]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      lp.coeFn_smul, Pi.smul_apply, lp.infty_coeFn_pow, Pi.pow_apply]

/-- Pointwise evaluation of a complex polynomial on a bounded sequence remains in `ℓ^∞(ℕ, ℂ)`. -/
lemma memℓp_infty_aeval {w : ℕ → ℂ} (hw : Memℓp w ∞) (p : Polynomial ℂ) :
    Memℓp (fun n ↦ Polynomial.aeval (w n) p) ∞ := by
  have hcoe :
      (fun n ↦ Polynomial.aeval (w n) p) =
        ((Polynomial.aeval (⟨w, hw⟩ : ℓ^∞(ℕ, ℂ)) p : ℓ^∞(ℕ, ℂ)) : ℕ → ℂ) := by
    ext n
    exact (aeval_lp_infty_apply ⟨w, hw⟩ p n).symm
  rw [hcoe]
  exact lp.memℓp _

/-- Polynomial evaluation at a bounded diagonal operator `diagOp w hw` acts coordinatewise by
`Polynomial.aeval (w n) p`. -/
lemma aeval_diagOp {w : ℕ → ℂ} (hw : Memℓp w ∞) (p : Polynomial ℂ) :
    Polynomial.aeval (diagOp w hw) p =
      diagOp (fun n ↦ Polynomial.aeval (w n) p) (memℓp_infty_aeval hw p) := by
  let u : ℓ^∞(ℕ, ℂ) := ⟨w, hw⟩
  have heq :
      (⟨fun n ↦ Polynomial.aeval (w n) p, memℓp_infty_aeval hw p⟩ : ℓ^∞(ℕ, ℂ)) =
        Polynomial.aeval u p := by
    ext n
    exact (aeval_lp_infty_apply u p n).symm
  rw [diagOp_def, diagOp_def, heq]
  exact Polynomial.aeval_algHom_apply diagOpInfty.toAlgHom u p

end DiagonalStarAlgHom


section PositiveAndSqrt

open scoped ENNReal

/-- Real scalar multiplication commutes with operator composition on `ℓ²(ℕ, ℂ)`. -/
local instance instSMulCommClassRealL2Op :
    SMulCommClass ℝ (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) :=
  @Algebra.to_smulCommClass ℝ (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) _ _ _

/-- Real scalar multiplication is associative with operator composition on `ℓ²(ℕ, ℂ)`. -/
local instance instIsScalarTowerRealL2Op :
    IsScalarTower ℝ (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) :=
  @IsScalarTower.right ℝ (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) _ _ _

/-- Real non-unital continuous functional calculus for self-adjoint operators on `ℓ²(ℕ, ℂ)`. -/
local instance instNonUnitalCFCRealL2Op :
    NonUnitalContinuousFunctionalCalculus ℝ (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) IsSelfAdjoint :=
  @IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) _ _ _ _ _ _ _

/-- For a bounded real-valued sequence `lam : ℕ → ℝ`, `diagOp (fun n ↦ (lam n : ℂ)) hlam` is
self-adjoint. -/
lemma isSelfAdjoint_diagOp_ofReal {lam : ℕ → ℝ} (hlam : Memℓp (fun n ↦ (lam n : ℂ)) ∞) :
    IsSelfAdjoint (diagOp (fun n ↦ (lam n : ℂ)) hlam) := by
  rw [diagOp_def, diagOpInfty_eq_diagonalCLM, lp.isSelfAdjoint_diagonalCLM_iff]
  intro n
  simp

private lemma diagOp_sqrt_mul_self {lam : ℕ → ℝ} (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hlam : Memℓp (fun n ↦ (lam n : ℂ)) ∞) :
    diagOp (fun n ↦ (Real.sqrt (lam n) : ℂ)) ((memℓp_infty_sqrt_iff hlam_nonneg).mpr hlam) *
      diagOp (fun n ↦ (Real.sqrt (lam n) : ℂ)) ((memℓp_infty_sqrt_iff hlam_nonneg).mpr hlam) =
        diagOp (fun n ↦ (lam n : ℂ)) hlam := by
  have hsqrt := (memℓp_infty_sqrt_iff hlam_nonneg).mpr hlam
  rw [← diagOp_mul hsqrt hsqrt]
  congr 1
  ext n
  dsimp only [Pi.mul_apply]
  exact_mod_cast Real.mul_self_sqrt (hlam_nonneg n)

/-- For a bounded nonnegative real sequence `lam : ℕ → ℝ`, `diagOp (fun n ↦ (lam n : ℂ)) hlam`
is nonnegative in the canonical Loewner order on `ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)`. -/
lemma diagOp_ofReal_nonneg {lam : ℕ → ℝ} (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hlam : Memℓp (fun n ↦ (lam n : ℂ)) ∞) :
    0 ≤ diagOp (fun n ↦ (lam n : ℂ)) hlam := by
  rw [← diagOp_sqrt_mul_self hlam_nonneg hlam]
  have hsa := isSelfAdjoint_diagOp_ofReal ((memℓp_infty_sqrt_iff hlam_nonneg).mpr hlam)
  nth_rw 1 [← hsa.star_eq]
  exact star_mul_self_nonneg _

/-- For a bounded nonnegative real sequence `lam : ℕ → ℝ`, the continuous functional calculus
square root of `diagOp (fun n ↦ (lam n : ℂ)) hlam` is
`diagOp (fun n ↦ (Real.sqrt (lam n) : ℂ)) _`. -/
theorem cfc_sqrt_diagOp_ofReal {lam : ℕ → ℝ} (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hlam : Memℓp (fun n ↦ (lam n : ℂ)) ∞) :
    CFC.sqrt (diagOp (fun n ↦ (lam n : ℂ)) hlam) =
      diagOp (fun n ↦ (Real.sqrt (lam n) : ℂ)) ((memℓp_infty_sqrt_iff hlam_nonneg).mpr hlam) := by
  have h1 : 0 ≤ diagOp (fun n ↦ (lam n : ℂ)) hlam := diagOp_ofReal_nonneg hlam_nonneg hlam
  have h2 : 0 ≤ diagOp (fun n ↦ (Real.sqrt (lam n) : ℂ))
      ((memℓp_infty_sqrt_iff hlam_nonneg).mpr hlam) :=
    diagOp_ofReal_nonneg (fun n ↦ Real.sqrt_nonneg (lam n)) _
  rw [CFC.sqrt_eq_iff _ _ h1 h2]
  exact diagOp_sqrt_mul_self hlam_nonneg hlam

end PositiveAndSqrt


section CompactAndSpectrum

open Filter
open scoped Topology ENNReal

/-- For any `w : ℓ^∞(ℕ, ℂ)`, the spectrum of `diagOpInfty w` equals the closure
`closure (Set.range w)` of its coordinates. -/
theorem spectrum_diagOpInfty_eq_closure_range (w : ℓ^∞(ℕ, ℂ)) :
    spectrum ℂ (diagOpInfty w) = closure (Set.range w) := by
  rw [diagOpInfty_eq_diagonalCLM, lp.spectrum_diagonalCLM]

/-- For any bounded sequence `w : ℕ → ℂ` with `hw : Memℓp w ∞`, the spectrum of `diagOp w hw`
equals the closure `closure (Set.range w)` of its diagonal entries. -/
theorem spectrum_diagOp_eq_closure_range {w : ℕ → ℂ} (hw : Memℓp w ∞) :
    spectrum ℂ (diagOp w hw) = closure (Set.range w) :=
  spectrum_diagOpInfty_eq_closure_range ⟨w, hw⟩

/-- Each diagonal entry `w n` belongs to the spectrum of `diagOp w hw`. -/
lemma mem_spectrum_diagOp_self {w : ℕ → ℂ} (hw : Memℓp w ∞) (n : ℕ) :
    w n ∈ spectrum ℂ (diagOp w hw) := by
  rw [spectrum_diagOp_eq_closure_range hw]
  exact subset_closure ⟨n, rfl⟩

/-- If `Tendsto w atTop (𝓝 0)`, then `diagOp w (memℓp_infty_of_tendsto_zero hw)` is a compact
operator on `ℓ²(ℕ, ℂ)`. -/
theorem isCompactOperator_diagOp_of_tendsto_zero {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 0)) :
    IsCompactOperator (diagOp w (memℓp_infty_of_tendsto_zero hw)) := by
  rw [diagOp_def, diagOpInfty_eq_diagonalCLM]
  exact lp.isCompactOperator_diagonalCLM (p := 2) ⟨w, memℓp_infty_of_tendsto_zero hw⟩
    (by simpa [Nat.cofinite_eq_atTop] using hw.norm)

/-- If `Tendsto w atTop (𝓝 0)`, then the spectrum of `diagOp w (memℓp_infty_of_tendsto_zero hw)`
equals `insert 0 (Set.range w)`. -/
theorem spectrum_diagOp_of_tendsto_zero {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 0)) :
    spectrum ℂ (diagOp w (memℓp_infty_of_tendsto_zero hw)) = insert 0 (Set.range w) := by
  rw [spectrum_diagOp_eq_closure_range]
  refine Set.Subset.antisymm ?_ (Set.insert_subset ?_ subset_closure)
  · exact hw.isCompact_insert_range.isClosed.closure_subset_iff.mpr (Set.subset_insert 0 _)
  · exact mem_closure_of_tendsto hw (Eventually.of_forall fun n ↦ ⟨n, rfl⟩)

end CompactAndSpectrum

end PaperLib.OperatorTheory
