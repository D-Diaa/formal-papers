/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import PaperLib.Analysis.MicrolocalRadialPropagation.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import PaperLib.Analysis.Microlocal.MicrolocalRadialPropagation.LaurentBCalculus

/-!
# Conic Boundary Coordinates and Singular Commutator Elimination

This module formalizes algebraic, weight-graded, homogeneous, and semiclassical conic boundary
coordinate charts over Melrose's $\mathrm{b}$-calculus and Vasy's semiclassical boundary
$\mathrm{b}$-calculus, and proves singular $x^{-1}$ and normal-derivative
($D_x = x^{-1}(x D_x)$, $h D_x = x^{-1}(h x D_x)$) commutator elimination from primitive
calculus axioms (conjugation invariance, boundary restriction vanishing on $\ker N$, and dense
interior symbol cancellation) under standard Lean axioms:

- **Ring-general and weight-graded singular operators**: `PaperLib.Microlocal.conicDerivOp`,
  `PaperLib.Microlocal.leftDivCoordCommOp`, `PaperLib.Microlocal.rightDivCoordCommOp`,
  `PaperLib.Microlocal.divEulerCommOp`, `PaperLib.Microlocal.semiclassicalConicDerivOp` over a ring
  `R` with unit `x : Rˣ`, plus weight-graded `conicDerivGraded`, `leftDivCoordCommGraded`,
  `rightDivCoordCommGraded`, and `divEulerCommGraded` on `W α ≃ₗ[R] W (α + 1)`.
- **Homogeneous and semiclassical conic charts**: `PaperLib.Microlocal.ConicBCalculusChart` and
  `PaperLib.Microlocal.SemiclassicalConicChart`, with continuous symbol subalgebras,
  $\mathbb{C}$-linear derivations `derivCoord`/`derivFreq`, weight-shifted $\mathrm{b}$-Sobolev
  bounds, and derived $x$-divided commutator elimination and principal-symbol theorems.
- **Non-commutative Laurent $\mathrm{b}$-calculus realization**: concrete model on
  $\mathbb{C}[x, x^{-1}]$ (`ℤ →₀ ℂ`) verifying consistency and nonvanishing commutators.

## References

- [R. B. Melrose, *The Atiyah–Patodi–Singer Index Theorem*][melrose_1993_aps] (1993), Research Notes
  in Mathematics, vol. 4, A K Peters, Chapters 4–5, doi:10.1201/9781439864609.
- A. Vasy, *Microlocal analysis of asymptotically hyperbolic and Kerr–de Sitter spaces (with an
  appendix by S. Dyatlov)*, Invent. Math. **194** (2013), 381–513, §§2–3.
- R. B. Melrose, A. Vasy, and J. Wunsch, *Diffraction of singularities for the wave equation on
  manifolds with corners*, Astérisque **351** (2013).
-/

public section

open _root_.Microlocal (MelroseBCalculus SemiclassicalBCalculus)

namespace PaperLib.Microlocal

section AlgebraicConicOperators

/-- Converts `e : M ≃ₗ[S] M` into a unit in `Module.End S M`. -/
@[expose] def linearEquivToEndUnit {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    (e : M ≃ₗ[S] M) : (Module.End S M)ˣ where
  val := e.toLinearMap
  inv := e.symm.toLinearMap
  val_inv := by ext u; simp
  inv_val := by ext u; simp

@[simp] lemma coe_linearEquivToEndUnit {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] (e : M ≃ₗ[S] M) :
    ((linearEquivToEndUnit e : (Module.End S M)ˣ) : Module.End S M) = e.toLinearMap := rfl

@[simp] lemma coe_inv_linearEquivToEndUnit {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] (e : M ≃ₗ[S] M) :
    (((linearEquivToEndUnit e)⁻¹ : (Module.End S M)ˣ) : Module.End S M) =
      e.symm.toLinearMap := rfl

variable {R : Type*} [Ring R]

/-- Singular conic normal derivative $D_x = x^{-1} E$ in a ring `R`. -/
def conicDerivOp (x : Rˣ) (E : R) : R := ↑x⁻¹ * E
/-- Left-divided coordinate commutator $x^{-1}(A x - x A)$ in a ring `R`. -/
def leftDivCoordCommOp (x : Rˣ) (A : R) : R := ↑x⁻¹ * (A * ↑x - ↑x * A)
/-- Right-divided coordinate commutator $(A x - x A) x^{-1}$ in a ring `R`. -/
def rightDivCoordCommOp (x : Rˣ) (A : R) : R := (A * ↑x - ↑x * A) * ↑x⁻¹
/-- Left-divided radial commutator $x^{-1}(E A - A E)$ in a ring `R`. -/
def divEulerCommOp (x : Rˣ) (E A : R) : R := ↑x⁻¹ * (E * A - A * E)
/-- Parameterized semiclassical singular normal derivative $h D_x = x^{-1} E_h$. -/
def semiclassicalConicDerivOp {ι : Type*} (x : Rˣ) (E : ι → R) (h : ι) : R := ↑x⁻¹ * E h

@[simp] lemma mul_conicDerivOp (x : Rˣ) (E : R) : ↑x * conicDerivOp x E = E := by
  simp [conicDerivOp, ← mul_assoc]
@[simp] lemma mul_leftDivCoordCommOp (x : Rˣ) (A : R) :
    ↑x * leftDivCoordCommOp x A = A * ↑x - ↑x * A := by simp [leftDivCoordCommOp, ← mul_assoc]
@[simp] lemma rightDivCoordCommOp_mul (x : Rˣ) (A : R) :
    rightDivCoordCommOp x A * ↑x = A * ↑x - ↑x * A := by simp [rightDivCoordCommOp, mul_assoc]
@[simp] lemma mul_divEulerCommOp (x : Rˣ) (E A : R) :
    ↑x * divEulerCommOp x E A = E * A - A * E := by simp [divEulerCommOp, ← mul_assoc]
@[simp] lemma mul_semiclassicalConicDerivOp {ι : Type*} (x : Rˣ) (E : ι → R) (h : ι) :
    ↑x * semiclassicalConicDerivOp x E h = E h := by simp [semiclassicalConicDerivOp, ← mul_assoc]

lemma conj_leftDivCoordCommOp (x : Rˣ) (A : R) :
    ↑x * leftDivCoordCommOp x A * ↑x⁻¹ = rightDivCoordCommOp x A := by
  rw [mul_leftDivCoordCommOp, rightDivCoordCommOp]
lemma inv_conj_rightDivCoordCommOp (x : Rˣ) (A : R) :
    ↑x⁻¹ * rightDivCoordCommOp x A * ↑x = leftDivCoordCommOp x A := by
  rw [mul_assoc, rightDivCoordCommOp_mul, leftDivCoordCommOp]
lemma leftDivCoordCommOp_mul_inv (x : Rˣ) (A : R) :
    leftDivCoordCommOp x A * ↑x⁻¹ = ↑x⁻¹ * rightDivCoordCommOp x A := by
  simp [leftDivCoordCommOp, rightDivCoordCommOp, mul_assoc]

@[simp] lemma leftDivCoordCommOp_coe (x : Rˣ) : leftDivCoordCommOp x (↑x : R) = 0 := by
  simp [leftDivCoordCommOp]

/-- Ring-general left-factor commutator identity $[x^{-1}, A] = (x^{-1}[A, x]) x^{-1}$. -/
theorem mulCoord_symm_comm_left (x : Rˣ) (A : R) :
    (↑x⁻¹ : R) * A - A * ↑x⁻¹ = leftDivCoordCommOp x A * ↑x⁻¹ := by
  simp [leftDivCoordCommOp, mul_sub, sub_mul, mul_assoc]

/-- Ring-general right-factor commutator identity $[x^{-1}, A] = x^{-1}([A, x] x^{-1})$. -/
theorem mulCoord_symm_comm_right (x : Rˣ) (A : R) :
    (↑x⁻¹ : R) * A - A * ↑x⁻¹ = ↑x⁻¹ * rightDivCoordCommOp x A := by
  rw [mulCoord_symm_comm_left, leftDivCoordCommOp_mul_inv]

/-- Ring-general algebraic Leibniz decomposition
$[x^{-1} E, A] = x^{-1}[E, A] + (x^{-1}[A, x])(x^{-1} E)$. -/
theorem conicDerivOp_comm_eq (x : Rˣ) (E A : R) :
    conicDerivOp x E * A - A * conicDerivOp x E =
      divEulerCommOp x E A + leftDivCoordCommOp x A * conicDerivOp x E := by
  have hL := mulCoord_symm_comm_left x A
  simp only [conicDerivOp, divEulerCommOp]
  calc
    (↑x⁻¹ : R) * E * A - A * (↑x⁻¹ * E)
      = ↑x⁻¹ * (E * A - A * E) + (↑x⁻¹ * A - A * ↑x⁻¹) * E := by
          simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = ↑x⁻¹ * (E * A - A * E) + (leftDivCoordCommOp x A * ↑x⁻¹) * E := by rw [hL]
    _ = ↑x⁻¹ * (E * A - A * E) + leftDivCoordCommOp x A * (↑x⁻¹ * E) := by rw [mul_assoc]

/-- Ring-general semiclassical Leibniz decomposition
$[x^{-1} E_h, A] = x^{-1}[E_h, A] + [x^{-1}, A] E_h$. -/
theorem semiclassicalConicDerivOp_comm {ι : Type*} (x : Rˣ) (E : ι → R) (h : ι) (A : R) :
    semiclassicalConicDerivOp x E h * A - A * semiclassicalConicDerivOp x E h =
      ↑x⁻¹ * (E h * A - A * E h) + (↑x⁻¹ * A - A * ↑x⁻¹) * E h := by
  simp only [semiclassicalConicDerivOp, mul_sub, sub_mul, mul_assoc]; abel

end AlgebraicConicOperators

section WeightGradedConicOperators

variable {R : Type*} [Ring R] {W : ℤ → Type*}
  [∀ α, AddCommGroup (W α)] [∀ α, Module R (W α)]

/-- Weight-shifted singular normal derivative $D_x : W_{\alpha + 1} \to W_\alpha$. -/
def conicDerivGraded (x : ∀ α, W α ≃ₗ[R] W (α + 1)) (E : ∀ α, W α →ₗ[R] W α) (α : ℤ) :
    W (α + 1) →ₗ[R] W α := (x α).symm.toLinearMap.comp (E (α + 1))
/-- Weight-graded left-divided coordinate commutator on `W α`. -/
def leftDivCoordCommGraded (x : ∀ α, W α ≃ₗ[R] W (α + 1))
    (A : ∀ α, W α →ₗ[R] W α) (α : ℤ) : W α →ₗ[R] W α :=
  (x α).symm.toLinearMap.comp ((A (α + 1)).comp (x α).toLinearMap - (x α).toLinearMap.comp (A α))
/-- Weight-graded right-divided coordinate commutator on `W (α + 1)`. -/
def rightDivCoordCommGraded (x : ∀ α, W α ≃ₗ[R] W (α + 1))
    (A : ∀ α, W α →ₗ[R] W α) (α : ℤ) : W (α + 1) →ₗ[R] W (α + 1) :=
  ((A (α + 1)).comp (x α).toLinearMap - (x α).toLinearMap.comp (A α)).comp (x α).symm.toLinearMap
/-- Weight-graded left-divided Euler commutator $W_{\alpha + 1} \to W_\alpha$. -/
def divEulerCommGraded (x : ∀ α, W α ≃ₗ[R] W (α + 1))
    (E A : ∀ α, W α →ₗ[R] W α) (α : ℤ) : W (α + 1) →ₗ[R] W α :=
  (x α).symm.toLinearMap.comp ((E (α + 1)).comp (A (α + 1)) - (A (α + 1)).comp (E (α + 1)))

@[simp] lemma mul_comp_conicDerivGraded (x : ∀ α, W α ≃ₗ[R] W (α + 1))
    (E : ∀ α, W α →ₗ[R] W α) (α : ℤ) :
    (x α).toLinearMap.comp (conicDerivGraded x E α) = E (α + 1) := by
  ext u; simp [conicDerivGraded]

/-- Weight-graded left-factor inverse-coordinate commutator identity. -/
theorem graded_inv_comm_left (x : ∀ α, W α ≃ₗ[R] W (α + 1))
    (A : ∀ α, W α →ₗ[R] W α) (α : ℤ) :
    (x α).symm.toLinearMap.comp (A (α + 1)) - (A α).comp (x α).symm.toLinearMap =
      (leftDivCoordCommGraded x A α).comp (x α).symm.toLinearMap := by
  ext u; simp [leftDivCoordCommGraded]

/-- Weight-graded right-factor inverse-coordinate commutator identity. -/
theorem graded_inv_comm_right (x : ∀ α, W α ≃ₗ[R] W (α + 1))
    (A : ∀ α, W α →ₗ[R] W α) (α : ℤ) :
    (x α).symm.toLinearMap.comp (A (α + 1)) - (A α).comp (x α).symm.toLinearMap =
      (x α).symm.toLinearMap.comp (rightDivCoordCommGraded x A α) := by
  ext u; simp [rightDivCoordCommGraded]

/-- Weight-graded Leibniz decomposition
$D_{x, \alpha} A_{\alpha + 1} - A_\alpha D_{x, \alpha} =
B_\alpha(A) + C_{L, \alpha}(A) \circ D_{x, \alpha}$. -/
theorem conicDerivGraded_comm_eq (x : ∀ α, W α ≃ₗ[R] W (α + 1))
    (E A : ∀ α, W α →ₗ[R] W α) (α : ℤ) :
    (conicDerivGraded x E α).comp (A (α + 1)) - (A α).comp (conicDerivGraded x E α) =
      divEulerCommGraded x E A α +
        (leftDivCoordCommGraded x A α).comp (conicDerivGraded x E α) := by
  ext u; simp [conicDerivGraded, divEulerCommGraded, leftDivCoordCommGraded, sub_eq_add_neg]

end WeightGradedConicOperators

private noncomputable def symbolDerivFun {Phase : Type*}
    (S : Subalgebra ℂ (Phase → ℂ)) (D : Derivation ℂ S S) (f : Phase → ℂ) : Phase → ℂ :=
  let _ : Decidable (f ∈ S) := Classical.propDecidable _
  if hf : f ∈ S then (D ⟨f, hf⟩).1 else 0

private lemma symbolDerivFun_of_mem {Phase : Type*} {S : Subalgebra ℂ (Phase → ℂ)}
    (D : Derivation ℂ S S) {f : Phase → ℂ} (hf : f ∈ S) :
    symbolDerivFun S D f = (D ⟨f, hf⟩).1 := by classical simp [symbolDerivFun, hf]

private lemma eq_of_mul_symbolCoord_dense {Phase : Type*} [TopologicalSpace Phase]
    {x f g : Phase → ℂ} (hdense : Dense {q : Phase | x q ≠ 0})
    (hf : Continuous f) (hg : Continuous g)
    (hmul : ∀ p : Phase, x p * f p = x p * g p) (q : Phase) : f q = g q :=
  congrFun (Continuous.ext_on hdense hf hg fun p hp ↦ mul_left_cancel₀ hp (hmul p)) q

section HomogeneousConicChart

/-- Bundled homogeneous conic boundary coordinate chart on a `MelroseBCalculus` `M`:
packages coordinate multiplication $x$ with weight-shifted $\mathrm{b}$-Sobolev bounds, the
radial Euler $\mathrm{b}$-derivative $x D_x$, a continuous symbol subalgebra `symbolAlg` with
$\mathbb{C}$-derivations `derivCoord`/`derivFreq`, dense interior nonvanishing of $x$,
$\mathrm{b}$-Poisson brackets, normal-operator compatibility, conjugation invariance, and the
primitive $x$-division ideal property on $\ker N$. -/
structure ConicBCalculusChart {X Phase Dist BdryDist : Type*}
    [TopologicalSpace Phase] [AddCommGroup Dist] [Module ℂ Dist]
    [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) where
  /-- Invertible multiplication by the conic defining coordinate $x$. -/
  mulCoord : Dist ≃ₗ[ℂ] Dist
  /-- Radial Euler $\mathrm{b}$-derivative $x D_x$. -/
  bEulerDeriv : Dist →ₗ[ℂ] Dist
  /-- Subalgebra of continuous complex-valued symbols on `Phase`. -/
  symbolAlg : Subalgebra ℂ (Phase → ℂ)
  /-- Principal symbol of coordinate multiplication $x$. -/
  symbolCoord : Phase → ℂ
  /-- Principal symbol of the Euler $\mathrm{b}$-derivative $x D_x$. -/
  symbolFreq : Phase → ℂ
  /-- Coordinate differentiation $\partial_x$ as a $\mathbb{C}$-derivation on `symbolAlg`. -/
  derivCoord : Derivation ℂ symbolAlg symbolAlg
  /-- Dual radial-frequency differentiation $\partial_\xi$ as a $\mathbb{C}$-derivation. -/
  derivFreq : Derivation ℂ symbolAlg symbolAlg
  /-- Continuity of every symbol in `symbolAlg`. -/
  symbolAlg_continuous : ∀ f ∈ symbolAlg, Continuous f
  /-- Principal symbols of $\Psi_{\mathrm{b}}^m$ operators lie in `symbolAlg`. -/
  principalSymbol_mem_symbolAlg : ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄,
    A ∈ M.psiBOp m → M.principalSymbol m A ∈ symbolAlg
  /-- Coordinate symbol membership $x \in \mathrm{symbolAlg}$. -/
  symbolCoord_mem_symbolAlg : symbolCoord ∈ symbolAlg
  /-- Radial-frequency symbol membership $\xi \in \mathrm{symbolAlg}$. -/
  symbolFreq_mem_symbolAlg : symbolFreq ∈ symbolAlg
  /-- Density of the interior locus $\{q \mid x(q) \neq 0\}$ in `Phase`. -/
  dense_symbolCoord_ne_zero : Dense {q : Phase | symbolCoord q ≠ 0}
  /-- Weight-increasing $\mathrm{b}$-Sobolev bound for multiplication by $x$. -/
  bSobolevNorm_mulCoord_le : ∀ (s : Phase → ℝ) (ℓ : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Dist, M.bSobolevNorm s (ℓ + 1) (mulCoord u) ≤ C * M.bSobolevNorm s ℓ u
  /-- Weight-decreasing $\mathrm{b}$-Sobolev bound for division by $x$. -/
  bSobolevNorm_mulCoord_symm_le : ∀ (s : Phase → ℝ) (ℓ : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Dist,
      M.bSobolevNorm s (ℓ - 1) (mulCoord.symm u) ≤ C * M.bSobolevNorm s ℓ u
  /-- Scalar-symbol membership $x \in \Psi_{\mathrm{b}, \mathrm{sc}}^0$. -/
  mulCoord_mem_scalarSymbolOps : mulCoord.toLinearMap ∈ M.scalarSymbolOps 0
  /-- Principal symbol identity $\sigma_{\mathrm{b}, 0}(x) = x$. -/
  principalSymbol_mulCoord : ∀ q : Phase,
    M.principalSymbol 0 mulCoord.toLinearMap q = symbolCoord q
  /-- Scalar-symbol membership $x D_x \in \Psi_{\mathrm{b}, \mathrm{sc}}^1$. -/
  bEulerDeriv_mem_scalarSymbolOps : bEulerDeriv ∈ M.scalarSymbolOps 1
  /-- Principal symbol identity $\sigma_{\mathrm{b}, 1}(x D_x) = \xi$. -/
  principalSymbol_bEulerDeriv : ∀ q : Phase, M.principalSymbol 1 bEulerDeriv q = symbolFreq q
  /-- $\mathrm{b}$-Poisson bracket law $\{a, x\}_{\mathrm{b}} = x \partial_\xi a$. -/
  bPoissonBracket_symbolCoord :
    ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄ (hA : A ∈ M.scalarSymbolOps m),
      ∀ q : Phase, M.bPoissonBracket (M.principalSymbol m A) symbolCoord q =
        symbolCoord q *
          (derivFreq ⟨M.principalSymbol m A,
            principalSymbol_mem_symbolAlg (M.scalarSymbolOps_le_psiBOp m hA)⟩).1 q
  /-- $\mathrm{b}$-Poisson bracket law $\{\xi, a\}_{\mathrm{b}} = x \partial_x a$. -/
  bPoissonBracket_symbolFreq :
    ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄ (hA : A ∈ M.scalarSymbolOps m),
      ∀ q : Phase, M.bPoissonBracket symbolFreq (M.principalSymbol m A) q =
        symbolCoord q *
          (derivCoord ⟨M.principalSymbol m A,
            principalSymbol_mem_symbolAlg (M.scalarSymbolOps_le_psiBOp m hA)⟩).1 q
  /-- Subtractivity of the boundary normal operator on $\Psi_{\mathrm{b}}^m$. -/
  normalOp_sub : ∀ ⦃m : ℝ⦄ ⦃A B : Dist →ₗ[ℂ] Dist⦄,
    A ∈ M.psiBOp m → B ∈ M.psiBOp m → M.normalOp (A - B) = M.normalOp A - M.normalOp B
  /-- Boundary vanishing $N(x) = 0$ of coordinate multiplication. -/
  normalOp_mulCoord : M.normalOp mulCoord.toLinearMap = 0
  /-- Dilation invariance $[N(x D_x), N(A)] = 0$ on scalar-symbol operators. -/
  normalOp_bEulerDeriv_comm :
    ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ M.scalarSymbolOps m →
      (M.normalOp bEulerDeriv).comp (M.normalOp A) =
        (M.normalOp A).comp (M.normalOp bEulerDeriv)
  /-- Conjugation invariance $x B x^{-1} \in \Psi_{\mathrm{b}}^k$ of the $\mathrm{b}$-calculus. -/
  conj_mulCoord_mem_psiBOp :
    ∀ ⦃k : ℝ⦄ ⦃B : Dist →ₗ[ℂ] Dist⦄, B ∈ M.psiBOp k →
      mulCoord.toLinearMap.comp (B.comp mulCoord.symm.toLinearMap) ∈ M.psiBOp k
  /-- Primitive $x$-division ideal property on $\ker N \cap \Psi_{\mathrm{b}}^k$. -/
  div_mulCoord_mem_psiBOp_of_normalOp_eq_zero :
    ∀ ⦃k : ℝ⦄ ⦃R : Dist →ₗ[ℂ] Dist⦄, R ∈ M.psiBOp k → M.normalOp R = 0 →
      mulCoord.symm.toLinearMap.comp R ∈ M.psiBOp k

namespace ConicBCalculusChart

variable {X Phase Dist BdryDist : Type*} [TopologicalSpace Phase] [AddCommGroup Dist]
  [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
  {M : MelroseBCalculus X Phase Dist BdryDist} (C : ConicBCalculusChart M)

/-- Coordinate multiplication viewed as a unit in `Module.End ℂ Dist`. -/
def coordUnit : (Module.End ℂ Dist)ˣ := linearEquivToEndUnit C.mulCoord
/-- Singular normal derivative $D_x = x^{-1}(x D_x)$. -/
def conicDeriv : Dist →ₗ[ℂ] Dist := conicDerivOp C.coordUnit C.bEulerDeriv
/-- Left-divided coordinate commutator $x^{-1}[A, x]$. -/
def leftDivCoordComm (A : Dist →ₗ[ℂ] Dist) : Dist →ₗ[ℂ] Dist :=
  leftDivCoordCommOp C.coordUnit A
/-- Right-divided coordinate commutator $[A, x] x^{-1}$. -/
def rightDivCoordComm (A : Dist →ₗ[ℂ] Dist) : Dist →ₗ[ℂ] Dist :=
  rightDivCoordCommOp C.coordUnit A
/-- Left-divided radial Euler commutator $x^{-1}[x D_x, A]$. -/
def divEulerComm (A : Dist →ₗ[ℂ] Dist) : Dist →ₗ[ℂ] Dist :=
  divEulerCommOp C.coordUnit C.bEulerDeriv A
/-- Extension of `C.derivCoord` to all functions `Phase → ℂ` (zero outside `C.symbolAlg`). -/
noncomputable def derivCoordFun (f : Phase → ℂ) : Phase → ℂ :=
  symbolDerivFun C.symbolAlg C.derivCoord f
/-- Extension of `C.derivFreq` to all functions `Phase → ℂ` (zero outside `C.symbolAlg`). -/
noncomputable def derivFreqFun (f : Phase → ℂ) : Phase → ℂ :=
  symbolDerivFun C.symbolAlg C.derivFreq f

@[simp] lemma derivCoordFun_of_mem {f : Phase → ℂ} (hf : f ∈ C.symbolAlg) :
    C.derivCoordFun f = (C.derivCoord ⟨f, hf⟩).1 := symbolDerivFun_of_mem C.derivCoord hf
@[simp] lemma derivFreqFun_of_mem {f : Phase → ℂ} (hf : f ∈ C.symbolAlg) :
    C.derivFreqFun f = (C.derivFreq ⟨f, hf⟩).1 := symbolDerivFun_of_mem C.derivFreq hf
lemma continuous_derivCoordFun {f : Phase → ℂ} (hf : f ∈ C.symbolAlg) :
    Continuous (C.derivCoordFun f) := by
  rw [C.derivCoordFun_of_mem hf]; exact C.symbolAlg_continuous _ (C.derivCoord ⟨f, hf⟩).2
lemma continuous_derivFreqFun {f : Phase → ℂ} (hf : f ∈ C.symbolAlg) :
    Continuous (C.derivFreqFun f) := by
  rw [C.derivFreqFun_of_mem hf]; exact C.symbolAlg_continuous _ (C.derivFreq ⟨f, hf⟩).2

@[simp] lemma mulCoord_comp_conicDeriv :
    C.mulCoord.toLinearMap.comp C.conicDeriv = C.bEulerDeriv :=
  mul_conicDerivOp C.coordUnit C.bEulerDeriv
@[simp] lemma mulCoord_comp_leftDivCoordComm (A : Dist →ₗ[ℂ] Dist) :
    C.mulCoord.toLinearMap.comp (C.leftDivCoordComm A) =
      A.comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp A :=
  mul_leftDivCoordCommOp C.coordUnit A
@[simp] lemma rightDivCoordComm_comp_mulCoord (A : Dist →ₗ[ℂ] Dist) :
    (C.rightDivCoordComm A).comp C.mulCoord.toLinearMap =
      A.comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp A :=
  rightDivCoordCommOp_mul C.coordUnit A
@[simp] lemma mulCoord_comp_divEulerComm (A : Dist →ₗ[ℂ] Dist) :
    C.mulCoord.toLinearMap.comp (C.divEulerComm A) =
      C.bEulerDeriv.comp A - A.comp C.bEulerDeriv :=
  mul_divEulerCommOp C.coordUnit C.bEulerDeriv A

/-- Weight- and order-shifted Sobolev mapping bound for $D_x = x^{-1}(x D_x)$:
`C.conicDeriv` maps $H_{\mathrm{b}}^{s, \ell}$ into $H_{\mathrm{b}}^{s - 1, \ell - 1}$. -/
theorem bSobolevNorm_conicDeriv_le (s : Phase → ℝ) (ℓ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Dist,
      M.bSobolevNorm (fun q ↦ s q - 1) (ℓ - 1) (C.conicDeriv u) ≤ K * M.bSobolevNorm s ℓ u := by
  obtain ⟨C₁, hC₁, hmul⟩ := C.bSobolevNorm_mulCoord_symm_le (fun q ↦ s q - 1) ℓ
  obtain ⟨C₂, hC₂, heul⟩ := M.bSobolevNorm_op_le
    (M.scalarSymbolOps_le_psiBOp 1 C.bEulerDeriv_mem_scalarSymbolOps) s ℓ
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun u ↦ ?_⟩
  change M.bSobolevNorm (fun q ↦ s q - 1) (ℓ - 1) (C.mulCoord.symm (C.bEulerDeriv u)) ≤ _
  calc
    M.bSobolevNorm (fun q ↦ s q - 1) (ℓ - 1) (C.mulCoord.symm (C.bEulerDeriv u))
      ≤ C₁ * M.bSobolevNorm (fun q ↦ s q - 1) ℓ (C.bEulerDeriv u) := hmul (C.bEulerDeriv u)
    _ ≤ C₁ * (C₂ * M.bSobolevNorm s ℓ u) := mul_le_mul_of_nonneg_left (heul u) hC₁
    _ = (C₁ * C₂) * M.bSobolevNorm s ℓ u := (mul_assoc _ _ _).symm

theorem mulCoord_symm_comm_left (A : Dist →ₗ[ℂ] Dist) :
    C.mulCoord.symm.toLinearMap.comp A - A.comp C.mulCoord.symm.toLinearMap =
      (C.leftDivCoordComm A).comp C.mulCoord.symm.toLinearMap :=
  PaperLib.Microlocal.mulCoord_symm_comm_left C.coordUnit A
theorem mulCoord_symm_comm_right (A : Dist →ₗ[ℂ] Dist) :
    C.mulCoord.symm.toLinearMap.comp A - A.comp C.mulCoord.symm.toLinearMap =
      C.mulCoord.symm.toLinearMap.comp (C.rightDivCoordComm A) :=
  PaperLib.Microlocal.mulCoord_symm_comm_right C.coordUnit A
theorem conicDeriv_comm_eq (A : Dist →ₗ[ℂ] Dist) :
    C.conicDeriv.comp A - A.comp C.conicDeriv =
      C.divEulerComm A + (C.leftDivCoordComm A).comp C.conicDeriv :=
  conicDerivOp_comm_eq C.coordUnit C.bEulerDeriv A
theorem conicDeriv_comm_mulCoord :
    C.conicDeriv.comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp C.conicDeriv =
      C.divEulerComm C.mulCoord.toLinearMap := by
  have h := C.conicDeriv_comm_eq C.mulCoord.toLinearMap
  have hL : C.leftDivCoordComm C.mulCoord.toLinearMap = 0 := leftDivCoordCommOp_coe C.coordUnit
  simpa [hL] using h
theorem principalSymbol_comm_mulCoord_eq {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) (q : Phase) :
    M.principalSymbol (m - 1)
        (A.comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp A) q =
      -Complex.I * (C.symbolCoord q * C.derivFreqFun (M.principalSymbol m A) q) := by
  have hcomm := M.principalSymbol_comm hA C.mulCoord_mem_scalarSymbolOps q
  have hA_sym := C.principalSymbol_mem_symbolAlg (M.scalarSymbolOps_le_psiBOp m hA)
  simp only [add_zero] at hcomm
  change Complex.I * M.principalSymbol (m - 1)
      (A.comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp A) q =
    M.bPoissonBracket (M.principalSymbol m A)
      (M.principalSymbol 0 C.mulCoord.toLinearMap) q at hcomm
  rw [funext C.principalSymbol_mulCoord, C.bPoissonBracket_symbolCoord hA q,
    ← C.derivFreqFun_of_mem hA_sym] at hcomm
  simpa [← mul_assoc] using congrArg (-Complex.I * ·) hcomm
theorem principalSymbol_comm_bEulerDeriv_eq {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) (q : Phase) :
    M.principalSymbol m (C.bEulerDeriv.comp A - A.comp C.bEulerDeriv) q =
      -Complex.I * (C.symbolCoord q * C.derivCoordFun (M.principalSymbol m A) q) := by
  have hcomm := M.principalSymbol_comm C.bEulerDeriv_mem_scalarSymbolOps hA q
  have hA_sym := C.principalSymbol_mem_symbolAlg (M.scalarSymbolOps_le_psiBOp m hA)
  have hord : (1 : ℝ) + m - 1 = m := by ring
  rw [hord] at hcomm
  rw [funext C.principalSymbol_bEulerDeriv, C.bPoissonBracket_symbolFreq hA q,
    ← C.derivCoordFun_of_mem hA_sym] at hcomm
  simpa [← mul_assoc] using congrArg (-Complex.I * ·) hcomm
theorem leftDivCoordComm_mem_psiBOp {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) : C.leftDivCoordComm A ∈ M.psiBOp (m - 1) := by
  have hA_psi := M.scalarSymbolOps_le_psiBOp m hA
  have hx_psi : C.mulCoord.toLinearMap ∈ M.psiBOp 0 :=
    M.scalarSymbolOps_le_psiBOp 0 C.mulCoord_mem_scalarSymbolOps
  have hcomm_psi : A.comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp A ∈
      M.psiBOp (m - 1) := by
    simpa only [add_zero] using M.comm_mem_psiBOp hA C.mulCoord_mem_scalarSymbolOps
  have hAx_psi : A.comp C.mulCoord.toLinearMap ∈ M.psiBOp m := by
    simpa only [add_zero] using M.comp_mem_psiBOp hA_psi hx_psi
  have hxA_psi : C.mulCoord.toLinearMap.comp A ∈ M.psiBOp m := by
    simpa only [zero_add] using M.comp_mem_psiBOp hx_psi hA_psi
  have hN : M.normalOp (A.comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp A) = 0 := by
    rw [C.normalOp_sub hAx_psi hxA_psi, M.normalOp_mul hA_psi hx_psi,
      M.normalOp_mul hx_psi hA_psi, C.normalOp_mulCoord]; simp
  exact C.div_mulCoord_mem_psiBOp_of_normalOp_eq_zero hcomm_psi hN
theorem rightDivCoordComm_mem_psiBOp {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) : C.rightDivCoordComm A ∈ M.psiBOp (m - 1) := by
  have hconj := C.conj_mulCoord_mem_psiBOp (C.leftDivCoordComm_mem_psiBOp hA)
  have h_eq : C.mulCoord.toLinearMap.comp
      ((C.leftDivCoordComm A).comp C.mulCoord.symm.toLinearMap) = C.rightDivCoordComm A := by
    ext u; exact congrArg (fun f : Dist →ₗ[ℂ] Dist ↦ f u) (conj_leftDivCoordCommOp C.coordUnit A)
  rwa [h_eq] at hconj
theorem divEulerComm_mem_psiBOp {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) : C.divEulerComm A ∈ M.psiBOp m := by
  have hA_psi := M.scalarSymbolOps_le_psiBOp m hA
  have hE_psi : C.bEulerDeriv ∈ M.psiBOp 1 :=
    M.scalarSymbolOps_le_psiBOp 1 C.bEulerDeriv_mem_scalarSymbolOps
  have hcomm_psi : C.bEulerDeriv.comp A - A.comp C.bEulerDeriv ∈ M.psiBOp m := by
    have h := M.comm_mem_psiBOp C.bEulerDeriv_mem_scalarSymbolOps hA
    rwa [show (1 : ℝ) + m - 1 = m by ring] at h
  have hEA_psi := M.comp_mem_psiBOp hE_psi hA_psi
  have hAE_psi : A.comp C.bEulerDeriv ∈ M.psiBOp (1 + m) := by
    simpa only [add_comm] using M.comp_mem_psiBOp hA_psi hE_psi
  have hN : M.normalOp (C.bEulerDeriv.comp A - A.comp C.bEulerDeriv) = 0 := by
    rw [C.normalOp_sub hEA_psi hAE_psi, M.normalOp_mul hE_psi hA_psi,
      M.normalOp_mul hA_psi hE_psi, C.normalOp_bEulerDeriv_comm hA, sub_self]
  exact C.div_mulCoord_mem_psiBOp_of_normalOp_eq_zero hcomm_psi hN

theorem principalSymbol_leftDivCoordComm {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) (q : Phase) :
    M.principalSymbol (m - 1) (C.leftDivCoordComm A) q =
      -Complex.I * C.derivFreqFun (M.principalSymbol m A) q := by
  have hL_psi := C.leftDivCoordComm_mem_psiBOp hA
  have hA_psi := M.scalarSymbolOps_le_psiBOp m hA
  have hx_psi : C.mulCoord.toLinearMap ∈ M.psiBOp 0 :=
    M.scalarSymbolOps_le_psiBOp 0 C.mulCoord_mem_scalarSymbolOps
  refine eq_of_mul_symbolCoord_dense C.dense_symbolCoord_ne_zero
    (C.symbolAlg_continuous _ (C.principalSymbol_mem_symbolAlg hL_psi))
    (continuous_const.mul (C.continuous_derivFreqFun (C.principalSymbol_mem_symbolAlg hA_psi)))
    (fun p ↦ ?_) q
  have hmul := M.principalSymbol_comp hx_psi hL_psi p
  rw [zero_add, C.mulCoord_comp_leftDivCoordComm, C.principalSymbol_mulCoord p,
    C.principalSymbol_comm_mulCoord_eq hA p] at hmul
  rw [← hmul]; simp only [Pi.mul_apply]; ring

theorem principalSymbol_rightDivCoordComm {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) (q : Phase) :
    M.principalSymbol (m - 1) (C.rightDivCoordComm A) q =
      -Complex.I * C.derivFreqFun (M.principalSymbol m A) q := by
  have hR_psi := C.rightDivCoordComm_mem_psiBOp hA
  have hA_psi := M.scalarSymbolOps_le_psiBOp m hA
  have hx_psi : C.mulCoord.toLinearMap ∈ M.psiBOp 0 :=
    M.scalarSymbolOps_le_psiBOp 0 C.mulCoord_mem_scalarSymbolOps
  refine eq_of_mul_symbolCoord_dense C.dense_symbolCoord_ne_zero
    (C.symbolAlg_continuous _ (C.principalSymbol_mem_symbolAlg hR_psi))
    (continuous_const.mul (C.continuous_derivFreqFun (C.principalSymbol_mem_symbolAlg hA_psi)))
    (fun p ↦ ?_) q
  have hmul := M.principalSymbol_comp hR_psi hx_psi p
  rw [add_zero, C.rightDivCoordComm_comp_mulCoord, C.principalSymbol_mulCoord p,
    C.principalSymbol_comm_mulCoord_eq hA p] at hmul
  simp only [Pi.mul_apply]
  rw [mul_comm (C.symbolCoord p), ← hmul]; ring

theorem principalSymbol_divEulerComm {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) (q : Phase) :
    M.principalSymbol m (C.divEulerComm A) q =
      -Complex.I * C.derivCoordFun (M.principalSymbol m A) q := by
  have hB_psi := C.divEulerComm_mem_psiBOp hA
  have hA_psi := M.scalarSymbolOps_le_psiBOp m hA
  have hx_psi : C.mulCoord.toLinearMap ∈ M.psiBOp 0 :=
    M.scalarSymbolOps_le_psiBOp 0 C.mulCoord_mem_scalarSymbolOps
  refine eq_of_mul_symbolCoord_dense C.dense_symbolCoord_ne_zero
    (C.symbolAlg_continuous _ (C.principalSymbol_mem_symbolAlg hB_psi))
    (continuous_const.mul (C.continuous_derivCoordFun (C.principalSymbol_mem_symbolAlg hA_psi)))
    (fun p ↦ ?_) q
  have hmul := M.principalSymbol_comp hx_psi hB_psi p
  rw [zero_add, C.mulCoord_comp_divEulerComm, C.principalSymbol_mulCoord p,
    C.principalSymbol_comm_bEulerDeriv_eq hA p] at hmul
  rw [← hmul]; simp only [Pi.mul_apply]; ring

/-- Conic inverse-coordinate commutator elimination. -/
theorem exists_mulCoord_symm_comm {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) :
    ∃ C_L ∈ M.psiBOp (m - 1), ∃ C_R ∈ M.psiBOp (m - 1),
      C.mulCoord.symm.toLinearMap.comp A - A.comp C.mulCoord.symm.toLinearMap =
        C_L.comp C.mulCoord.symm.toLinearMap ∧
      C.mulCoord.symm.toLinearMap.comp A - A.comp C.mulCoord.symm.toLinearMap =
        C.mulCoord.symm.toLinearMap.comp C_R ∧
      (∀ q : Phase, M.principalSymbol (m - 1) C_L q =
        -Complex.I * C.derivFreqFun (M.principalSymbol m A) q) ∧
      (∀ q : Phase, M.principalSymbol (m - 1) C_R q =
        -Complex.I * C.derivFreqFun (M.principalSymbol m A) q) :=
  ⟨C.leftDivCoordComm A, C.leftDivCoordComm_mem_psiBOp hA,
    C.rightDivCoordComm A, C.rightDivCoordComm_mem_psiBOp hA,
    C.mulCoord_symm_comm_left A, C.mulCoord_symm_comm_right A,
    C.principalSymbol_leftDivCoordComm hA, C.principalSymbol_rightDivCoordComm hA⟩

/-- Conic normal-derivative commutator elimination. -/
theorem exists_conicDeriv_comm {m : ℝ} {A : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.scalarSymbolOps m) :
    ∃ B ∈ M.psiBOp m, ∃ C_L ∈ M.psiBOp (m - 1),
      C.mulCoord.symm.toLinearMap.comp A - A.comp C.mulCoord.symm.toLinearMap =
        C_L.comp C.mulCoord.symm.toLinearMap ∧
      C.conicDeriv.comp A - A.comp C.conicDeriv = B + C_L.comp C.conicDeriv ∧
      (∀ q : Phase, M.principalSymbol m B q =
        -Complex.I * C.derivCoordFun (M.principalSymbol m A) q) ∧
      (∀ q : Phase, M.principalSymbol (m - 1) C_L q =
        -Complex.I * C.derivFreqFun (M.principalSymbol m A) q) :=
  ⟨C.divEulerComm A, C.divEulerComm_mem_psiBOp hA,
    C.leftDivCoordComm A, C.leftDivCoordComm_mem_psiBOp hA,
    C.mulCoord_symm_comm_left A, C.conicDeriv_comm_eq A,
    C.principalSymbol_divEulerComm hA, C.principalSymbol_leftDivCoordComm hA⟩

theorem symbolCoord_ne_zero_of_principalSymbol_ne_zero {q : Phase}
    (hq : M.principalSymbol 0 C.mulCoord.toLinearMap q ≠ 0) : C.symbolCoord q ≠ 0 := by
  rwa [← C.principalSymbol_mulCoord q]

theorem symbolFreq_ne_zero_of_principalSymbol_ne_zero {q : Phase}
    (hq : M.principalSymbol 1 C.bEulerDeriv q ≠ 0) : C.symbolFreq q ≠ 0 := by
  rwa [← C.principalSymbol_bEulerDeriv q]

end ConicBCalculusChart

end HomogeneousConicChart

section SemiclassicalConicChartSection

/-- Bundled semiclassical conic boundary coordinate chart on a `SemiclassicalBCalculus` `S` over
$(0, h_0)$: packages coordinate multiplication $x$ with weight-shifted Sobolev norms, $h x D_x$,
a continuous symbol subalgebra `symbolAlg` with derivations `derivCoord`/`derivFreq`, dense
interior nonvanishing of $x$, $\mathrm{b}$-Poisson brackets, boundary homomorphism vanishing,
conjugation invariance, and the primitive $x$-division ideal property. -/
structure SemiclassicalConicChart {X Phase Dist BdryAlg : Type*}
    [TopologicalSpace Phase] [AddCommGroup Dist] [Module ℂ Dist]
    [Ring BdryAlg] [Algebra ℂ BdryAlg]
    (S : SemiclassicalBCalculus X Phase Dist) where
  /-- Invertible multiplication by the conic defining coordinate $x$. -/
  mulCoord : Dist ≃ₗ[ℂ] Dist
  /-- Semiclassical radial Euler $\mathrm{b}$-derivative $h x D_x$. -/
  semiclassicalEulerDeriv : ℝ → (Dist →ₗ[ℂ] Dist)
  /-- Subalgebra of continuous complex-valued symbols on `Phase`. -/
  symbolAlg : Subalgebra ℂ (Phase → ℂ)
  /-- Principal symbol of coordinate multiplication $x$. -/
  symbolCoord : Phase → ℂ
  /-- Principal symbol of the semiclassical Euler $\mathrm{b}$-derivative $h x D_x$. -/
  symbolFreq : Phase → ℂ
  /-- Coordinate differentiation $\partial_x$ as a $\mathbb{C}$-derivation on `symbolAlg`. -/
  derivCoord : Derivation ℂ symbolAlg symbolAlg
  /-- Dual radial-frequency differentiation $\partial_\xi$ as a $\mathbb{C}$-derivation. -/
  derivFreq : Derivation ℂ symbolAlg symbolAlg
  /-- Weight-graded semiclassical $\mathrm{b}$-Sobolev seminorm family. -/
  weightNorm : ℝ → (Phase → ℝ) → ℝ → Seminorm ℂ Dist
  /-- Agreement of `weightNorm` at weight $0$ with `S.bSobolevNorm`. -/
  weightNorm_zero : ∀ (h : ℝ) (s : Phase → ℝ), weightNorm h s 0 = S.bSobolevNorm h s
  /-- Uniform weight-increasing Sobolev bound for multiplication by $x$. -/
  weightNorm_mulCoord_le : ∀ (s : Phase → ℝ) (ℓ : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
      weightNorm h s (ℓ + 1) (mulCoord u) ≤ C * weightNorm h s ℓ u
  /-- Uniform weight-decreasing Sobolev bound for division by $x$. -/
  weightNorm_mulCoord_symm_le : ∀ (s : Phase → ℝ) (ℓ : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
      weightNorm h s (ℓ - 1) (mulCoord.symm u) ≤ C * weightNorm h s ℓ u
  /-- Uniform order-$1$ weight-preserving Sobolev bound for $h x D_x$. -/
  weightNorm_euler_le : ∀ (s : Phase → ℝ) (ℓ : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
      weightNorm h (fun q ↦ s q - 1) ℓ (semiclassicalEulerDeriv h u) ≤ C * weightNorm h s ℓ u
  /-- Continuity of every symbol in `symbolAlg`. -/
  symbolAlg_continuous : ∀ f ∈ symbolAlg, Continuous f
  /-- Semiclassical principal symbols of $\Psi_{\mathrm{b}, h}^m$ lie in `symbolAlg`. -/
  principalSymbol_mem_symbolAlg : ∀ ⦃m : ℝ⦄ ⦃A : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
    A ∈ S.psiBhOp m → S.principalSymbol m A ∈ symbolAlg
  /-- Coordinate symbol membership $x \in \mathrm{symbolAlg}$. -/
  symbolCoord_mem_symbolAlg : symbolCoord ∈ symbolAlg
  /-- Radial-frequency symbol membership $\xi \in \mathrm{symbolAlg}$. -/
  symbolFreq_mem_symbolAlg : symbolFreq ∈ symbolAlg
  /-- Density of the interior locus $\{q \mid x(q) \neq 0\}$ in `Phase`. -/
  dense_symbolCoord_ne_zero : Dense {q : Phase | symbolCoord q ≠ 0}
  /-- Scalar-symbol membership $x \in \Psi_{\mathrm{b}, h, \mathrm{sc}}^0$. -/
  mulCoord_mem_scalarSymbolOps : (fun _ ↦ mulCoord.toLinearMap) ∈ S.scalarSymbolOps 0
  /-- Principal symbol identity $\sigma_{\mathrm{b}, h, 0}(x) = x$. -/
  principalSymbol_mulCoord : ∀ q : Phase,
    S.principalSymbol 0 (fun _ ↦ mulCoord.toLinearMap) q = symbolCoord q
  /-- Scalar-symbol membership $h x D_x \in \Psi_{\mathrm{b}, h, \mathrm{sc}}^1$. -/
  semiclassicalEulerDeriv_mem_scalarSymbolOps : semiclassicalEulerDeriv ∈ S.scalarSymbolOps 1
  /-- Principal symbol identity $\sigma_{\mathrm{b}, h, 1}(h x D_x) = \xi$. -/
  principalSymbol_semiclassicalEulerDeriv : ∀ q : Phase,
    S.principalSymbol 1 semiclassicalEulerDeriv q = symbolFreq q
  /-- Semiclassical $\mathrm{b}$-Poisson bracket law
  $\{a, x\}_{\mathrm{b}, h} = x \partial_\xi a$. -/
  bPoissonBracket_symbolCoord :
    ∀ ⦃m : ℝ⦄ ⦃A : ℝ → (Dist →ₗ[ℂ] Dist)⦄ (hA : A ∈ S.scalarSymbolOps m),
      ∀ q : Phase, S.bPoissonBracket (S.principalSymbol m A) symbolCoord q =
        symbolCoord q *
          (derivFreq ⟨S.principalSymbol m A,
            principalSymbol_mem_symbolAlg (S.scalarSymbolOps_le_psiBhOp m hA)⟩).1 q
  /-- Semiclassical $\mathrm{b}$-Poisson bracket law
  $\{\xi, a\}_{\mathrm{b}, h} = x \partial_x a$. -/
  bPoissonBracket_symbolFreq :
    ∀ ⦃m : ℝ⦄ ⦃A : ℝ → (Dist →ₗ[ℂ] Dist)⦄ (hA : A ∈ S.scalarSymbolOps m),
      ∀ q : Phase, S.bPoissonBracket symbolFreq (S.principalSymbol m A) q =
        symbolCoord q *
          (derivCoord ⟨S.principalSymbol m A,
            principalSymbol_mem_symbolAlg (S.scalarSymbolOps_le_psiBhOp m hA)⟩).1 q
  /-- $\mathbb{C}$-linear boundary restriction homomorphism into `BdryAlg`. -/
  bdryHom : (Dist →ₗ[ℂ] Dist) →ₗ[ℂ] BdryAlg
  /-- Multiplicativity of `bdryHom` on operator compositions in $\Psi_{\mathrm{b}, h}$. -/
  bdryHom_comp : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃P Q : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
    P ∈ S.psiBhOp m₁ → Q ∈ S.psiBhOp m₂ → ∀ h ∈ Set.Ioo 0 S.hMax,
      bdryHom ((P h).comp (Q h)) = bdryHom (P h) * bdryHom (Q h)
  /-- Boundary vanishing of coordinate multiplication under `bdryHom`. -/
  bdryHom_mulCoord : bdryHom mulCoord.toLinearMap = 0
  /-- Commutativity of `bdryHom` values for $h x D_x$ and scalar-symbol operators. -/
  bdryHom_semiclassicalEulerDeriv_comm :
    ∀ ⦃m : ℝ⦄ ⦃A : ℝ → (Dist →ₗ[ℂ] Dist)⦄, A ∈ S.scalarSymbolOps m →
      ∀ h ∈ Set.Ioo 0 S.hMax,
        bdryHom (semiclassicalEulerDeriv h) * bdryHom (A h) =
          bdryHom (A h) * bdryHom (semiclassicalEulerDeriv h)
  /-- Conjugation invariance $x Q_h x^{-1} \in \Psi_{\mathrm{b}, h}^k$. -/
  conj_mulCoord_mem_psiBhOp :
    ∀ ⦃k : ℝ⦄ ⦃Q : ℝ → (Dist →ₗ[ℂ] Dist)⦄, Q ∈ S.psiBhOp k →
      (fun h ↦ mulCoord.toLinearMap.comp ((Q h).comp mulCoord.symm.toLinearMap)) ∈ S.psiBhOp k
  /-- Primitive $x$-division ideal property on
  $\ker(\mathrm{bdryHom}) \cap \Psi_{\mathrm{b}, h}^k$. -/
  div_mulCoord_mem_psiBhOp_of_bdryHom_eq_zero :
    ∀ ⦃k : ℝ⦄ ⦃D : ℝ → (Dist →ₗ[ℂ] Dist)⦄, D ∈ S.psiBhOp k →
      (∀ h ∈ Set.Ioo 0 S.hMax, bdryHom (D h) = 0) →
      (fun h ↦ mulCoord.symm.toLinearMap.comp (D h)) ∈ S.psiBhOp k

namespace SemiclassicalConicChart

variable {X Phase Dist BdryAlg : Type*} [TopologicalSpace Phase] [AddCommGroup Dist]
  [Module ℂ Dist] [Ring BdryAlg] [Algebra ℂ BdryAlg]
  {S : SemiclassicalBCalculus X Phase Dist} (C : SemiclassicalConicChart S (BdryAlg := BdryAlg))

/-- Coordinate multiplication viewed as a unit in `Module.End ℂ Dist`. -/
def coordUnit : (Module.End ℂ Dist)ˣ := linearEquivToEndUnit C.mulCoord
/-- Semiclassical singular normal derivative $h D_x = x^{-1}(h x D_x)$. -/
def semiclassicalConicDeriv (h : ℝ) : Dist →ₗ[ℂ] Dist :=
  semiclassicalConicDerivOp C.coordUnit C.semiclassicalEulerDeriv h
/-- Extension of `C.derivCoord` to all functions `Phase → ℂ` (zero outside `C.symbolAlg`). -/
noncomputable def derivCoordFun (f : Phase → ℂ) : Phase → ℂ :=
  symbolDerivFun C.symbolAlg C.derivCoord f
/-- Extension of `C.derivFreq` to all functions `Phase → ℂ` (zero outside `C.symbolAlg`). -/
noncomputable def derivFreqFun (f : Phase → ℂ) : Phase → ℂ :=
  symbolDerivFun C.symbolAlg C.derivFreq f

@[simp] lemma derivCoordFun_of_mem {f : Phase → ℂ} (hf : f ∈ C.symbolAlg) :
    C.derivCoordFun f = (C.derivCoord ⟨f, hf⟩).1 := symbolDerivFun_of_mem C.derivCoord hf
@[simp] lemma derivFreqFun_of_mem {f : Phase → ℂ} (hf : f ∈ C.symbolAlg) :
    C.derivFreqFun f = (C.derivFreq ⟨f, hf⟩).1 := symbolDerivFun_of_mem C.derivFreq hf
lemma continuous_derivCoordFun {f : Phase → ℂ} (hf : f ∈ C.symbolAlg) :
    Continuous (C.derivCoordFun f) := by
  rw [C.derivCoordFun_of_mem hf]; exact C.symbolAlg_continuous _ (C.derivCoord ⟨f, hf⟩).2
lemma continuous_derivFreqFun {f : Phase → ℂ} (hf : f ∈ C.symbolAlg) :
    Continuous (C.derivFreqFun f) := by
  rw [C.derivFreqFun_of_mem hf]; exact C.symbolAlg_continuous _ (C.derivFreq ⟨f, hf⟩).2

@[simp] lemma mulCoord_comp_semiclassicalConicDeriv (h : ℝ) :
    C.mulCoord.toLinearMap.comp (C.semiclassicalConicDeriv h) = C.semiclassicalEulerDeriv h :=
  mul_semiclassicalConicDerivOp C.coordUnit C.semiclassicalEulerDeriv h

/-- Uniform weight- and order-shifted Sobolev mapping bound for $h D_x$. -/
theorem weightNorm_semiclassicalConicDeriv_le (s : Phase → ℝ) (ℓ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
      C.weightNorm h (fun q ↦ s q - 1) (ℓ - 1) (C.semiclassicalConicDeriv h u) ≤
        K * C.weightNorm h s ℓ u := by
  obtain ⟨C₁, hC₁, hmul⟩ := C.weightNorm_mulCoord_symm_le (fun q ↦ s q - 1) ℓ
  obtain ⟨C₂, hC₂, heul⟩ := C.weightNorm_euler_le s ℓ
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun h hh u ↦ ?_⟩
  change C.weightNorm h (fun q ↦ s q - 1) (ℓ - 1)
    (C.mulCoord.symm (C.semiclassicalEulerDeriv h u)) ≤ _
  calc
    C.weightNorm h (fun q ↦ s q - 1) (ℓ - 1)
        (C.mulCoord.symm (C.semiclassicalEulerDeriv h u))
      ≤ C₁ * C.weightNorm h (fun q ↦ s q - 1) ℓ (C.semiclassicalEulerDeriv h u) :=
          hmul h hh (C.semiclassicalEulerDeriv h u)
    _ ≤ C₁ * (C₂ * C.weightNorm h s ℓ u) := mul_le_mul_of_nonneg_left (heul h hh u) hC₁
    _ = (C₁ * C₂) * C.weightNorm h s ℓ u := (mul_assoc _ _ _).symm

theorem semiclassicalConicDeriv_comm (h : ℝ) (A : Dist →ₗ[ℂ] Dist) :
    (C.semiclassicalConicDeriv h).comp A - A.comp (C.semiclassicalConicDeriv h) =
      C.mulCoord.symm.toLinearMap.comp
        ((C.semiclassicalEulerDeriv h).comp A - A.comp (C.semiclassicalEulerDeriv h)) +
      (C.mulCoord.symm.toLinearMap.comp A - A.comp C.mulCoord.symm.toLinearMap).comp
        (C.semiclassicalEulerDeriv h) :=
  semiclassicalConicDerivOp_comm C.coordUnit C.semiclassicalEulerDeriv h A

theorem exists_comm_mulCoord_eq {m : ℝ} {A : ℝ → (Dist →ₗ[ℂ] Dist)}
    (hA : A ∈ S.scalarSymbolOps m) :
    ∃ D ∈ S.psiBhOp (m - 1),
      (∀ h ∈ Set.Ioo 0 S.hMax,
        (A h).comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp (A h) = (h : ℂ) • D h) ∧
      ∀ q : Phase, S.principalSymbol (m - 1) D q =
        -Complex.I * (C.symbolCoord q * C.derivFreqFun (S.principalSymbol m A) q) := by
  obtain ⟨D, hD, hcomm, hsym⟩ := S.scalar_commutator hA C.mulCoord_mem_scalarSymbolOps
  have hA_sym := C.principalSymbol_mem_symbolAlg (S.scalarSymbolOps_le_psiBhOp m hA)
  rw [add_zero] at hD hsym
  refine ⟨D, hD, hcomm, fun q ↦ ?_⟩
  have hq := hsym q
  rw [funext C.principalSymbol_mulCoord, C.bPoissonBracket_symbolCoord hA q,
    ← C.derivFreqFun_of_mem hA_sym] at hq
  simpa [← mul_assoc] using congrArg (-Complex.I * ·) hq

theorem exists_comm_semiclassicalEulerDeriv_eq {m : ℝ} {A : ℝ → (Dist →ₗ[ℂ] Dist)}
    (hA : A ∈ S.scalarSymbolOps m) :
    ∃ D ∈ S.psiBhOp m,
      (∀ h ∈ Set.Ioo 0 S.hMax,
        (C.semiclassicalEulerDeriv h).comp (A h) - (A h).comp (C.semiclassicalEulerDeriv h) =
          (h : ℂ) • D h) ∧
      ∀ q : Phase, S.principalSymbol m D q =
        -Complex.I * (C.symbolCoord q * C.derivCoordFun (S.principalSymbol m A) q) := by
  obtain ⟨D, hD, hcomm, hsym⟩ :=
    S.scalar_commutator C.semiclassicalEulerDeriv_mem_scalarSymbolOps hA
  have hA_sym := C.principalSymbol_mem_symbolAlg (S.scalarSymbolOps_le_psiBhOp m hA)
  have hord : (1 : ℝ) + m - 1 = m := by ring
  rw [hord] at hD hsym
  refine ⟨D, hD, hcomm, fun q ↦ ?_⟩
  have hq := hsym q
  rw [funext C.principalSymbol_semiclassicalEulerDeriv, C.bPoissonBracket_symbolFreq hA q,
    ← C.derivCoordFun_of_mem hA_sym] at hq
  simpa [← mul_assoc] using congrArg (-Complex.I * ·) hq

theorem exists_mulCoord_symm_comm {m : ℝ} {A : ℝ → (Dist →ₗ[ℂ] Dist)}
    (hA : A ∈ S.scalarSymbolOps m) :
    ∃ C_L ∈ S.psiBhOp (m - 1), ∃ C_R ∈ S.psiBhOp (m - 1),
      (∀ h ∈ Set.Ioo 0 S.hMax,
        C.mulCoord.symm.toLinearMap.comp (A h) - (A h).comp C.mulCoord.symm.toLinearMap =
          (h : ℂ) • ((C_L h).comp C.mulCoord.symm.toLinearMap)) ∧
      (∀ h ∈ Set.Ioo 0 S.hMax,
        C.mulCoord.symm.toLinearMap.comp (A h) - (A h).comp C.mulCoord.symm.toLinearMap =
          (h : ℂ) • (C.mulCoord.symm.toLinearMap.comp (C_R h))) ∧
      (∀ q : Phase, S.principalSymbol (m - 1) C_L q =
        -Complex.I * C.derivFreqFun (S.principalSymbol m A) q) ∧
      (∀ q : Phase, S.principalSymbol (m - 1) C_R q =
        -Complex.I * C.derivFreqFun (S.principalSymbol m A) q) := by
  obtain ⟨D, hD, hcomm, hsymD⟩ := C.exists_comm_mulCoord_eq hA
  have hA_psi := S.scalarSymbolOps_le_psiBhOp m hA
  have hA_sym := C.principalSymbol_mem_symbolAlg hA_psi
  have hx_psi : (fun _ ↦ C.mulCoord.toLinearMap) ∈ S.psiBhOp 0 :=
    S.scalarSymbolOps_le_psiBhOp 0 C.mulCoord_mem_scalarSymbolOps
  have hbdryD : ∀ h ∈ Set.Ioo 0 S.hMax, C.bdryHom (D h) = 0 := fun h hh ↦ by
    have hsub : (h : ℂ) • C.bdryHom (D h) = 0 := by
      rw [← C.bdryHom.map_smul, ← hcomm h hh, C.bdryHom.map_sub,
        C.bdryHom_comp hA_psi hx_psi h hh, C.bdryHom_comp hx_psi hA_psi h hh,
        C.bdryHom_mulCoord, mul_zero, zero_mul, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr hh.1.ne')
  let C_L : ℝ → (Dist →ₗ[ℂ] Dist) := fun h ↦ C.mulCoord.symm.toLinearMap.comp (D h)
  have hCL_psi := C.div_mulCoord_mem_psiBhOp_of_bdryHom_eq_zero hD hbdryD
  let C_R : ℝ → (Dist →ₗ[ℂ] Dist) :=
    fun h ↦ C.mulCoord.toLinearMap.comp ((C_L h).comp C.mulCoord.symm.toLinearMap)
  have hCR_psi := C.conj_mulCoord_mem_psiBhOp hCL_psi
  have hCR_eq : ∀ h, C_R h = (D h).comp C.mulCoord.symm.toLinearMap := fun h ↦ by
    ext u; simp [C_R, C_L]
  have hmulL : (fun h ↦ C.mulCoord.toLinearMap.comp (C_L h)) = D := by
    funext h; ext u; simp [C_L]
  have hmulR : (fun h ↦ (C_R h).comp C.mulCoord.toLinearMap) = D := by
    funext h; ext u; simp [C_R, C_L]
  have hsymCL : ∀ q : Phase, S.principalSymbol (m - 1) C_L q =
      -Complex.I * C.derivFreqFun (S.principalSymbol m A) q := fun q ↦
    eq_of_mul_symbolCoord_dense C.dense_symbolCoord_ne_zero
      (C.symbolAlg_continuous _ (C.principalSymbol_mem_symbolAlg hCL_psi))
      (continuous_const.mul (C.continuous_derivFreqFun hA_sym))
      (fun p ↦ by
        have hmul := S.principalSymbol_comp hx_psi hCL_psi p
        rw [zero_add, hmulL, C.principalSymbol_mulCoord p, hsymD p] at hmul
        rw [← hmul]; simp only [Pi.mul_apply]; ring) q
  have hsymCR : ∀ q : Phase, S.principalSymbol (m - 1) C_R q =
      -Complex.I * C.derivFreqFun (S.principalSymbol m A) q := fun q ↦
    eq_of_mul_symbolCoord_dense C.dense_symbolCoord_ne_zero
      (C.symbolAlg_continuous _ (C.principalSymbol_mem_symbolAlg hCR_psi))
      (continuous_const.mul (C.continuous_derivFreqFun hA_sym))
      (fun p ↦ by
        have hmul := S.principalSymbol_comp hCR_psi hx_psi p
        rw [add_zero, hmulR, C.principalSymbol_mulCoord p, hsymD p] at hmul
        simp only [Pi.mul_apply]
        rw [mul_comm (C.symbolCoord p), ← hmul]; ring) q
  refine ⟨C_L, hCL_psi, C_R, hCR_psi, fun h hh ↦ ?_, fun h hh ↦ ?_, hsymCL, hsymCR⟩
  · have halg := PaperLib.Microlocal.mulCoord_symm_comm_left C.coordUnit (A h)
    have hL : leftDivCoordCommOp C.coordUnit (A h) = (h : ℂ) • C_L h := by
      change C.mulCoord.symm.toLinearMap.comp
          ((A h).comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp (A h)) =
        (h : ℂ) • C_L h
      rw [hcomm h hh, LinearMap.comp_smul]
    change (↑C.coordUnit⁻¹ : Module.End ℂ Dist) * A h - A h * ↑C.coordUnit⁻¹ =
      (h : ℂ) • ((C_L h).comp C.mulCoord.symm.toLinearMap)
    rw [halg, hL]
    change ((h : ℂ) • C_L h) * (↑C.coordUnit⁻¹ : Module.End ℂ Dist) = _
    rw [smul_mul_assoc]; rfl
  · have halg := PaperLib.Microlocal.mulCoord_symm_comm_right C.coordUnit (A h)
    have hR : rightDivCoordCommOp C.coordUnit (A h) = (h : ℂ) • C_R h := by
      change ((A h).comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp (A h)).comp
          C.mulCoord.symm.toLinearMap = (h : ℂ) • C_R h
      rw [hcomm h hh, LinearMap.smul_comp, hCR_eq h]
    change (↑C.coordUnit⁻¹ : Module.End ℂ Dist) * A h - A h * ↑C.coordUnit⁻¹ =
      (h : ℂ) • (C.mulCoord.symm.toLinearMap.comp (C_R h))
    rw [halg, hR, mul_smul_comm]; rfl

theorem exists_divEulerComm {m : ℝ} {A : ℝ → (Dist →ₗ[ℂ] Dist)}
    (hA : A ∈ S.scalarSymbolOps m) :
    ∃ B ∈ S.psiBhOp m,
      (∀ h ∈ Set.Ioo 0 S.hMax, C.mulCoord.symm.toLinearMap.comp
          ((C.semiclassicalEulerDeriv h).comp (A h) - (A h).comp (C.semiclassicalEulerDeriv h)) =
          (h : ℂ) • B h) ∧
      ∀ q : Phase, S.principalSymbol m B q =
        -Complex.I * C.derivCoordFun (S.principalSymbol m A) q := by
  obtain ⟨D, hD, hcomm, hsymD⟩ := C.exists_comm_semiclassicalEulerDeriv_eq hA
  have hA_psi := S.scalarSymbolOps_le_psiBhOp m hA
  have hA_sym := C.principalSymbol_mem_symbolAlg hA_psi
  have hE_psi : C.semiclassicalEulerDeriv ∈ S.psiBhOp 1 :=
    S.scalarSymbolOps_le_psiBhOp 1 C.semiclassicalEulerDeriv_mem_scalarSymbolOps
  have hx_psi : (fun _ ↦ C.mulCoord.toLinearMap) ∈ S.psiBhOp 0 :=
    S.scalarSymbolOps_le_psiBhOp 0 C.mulCoord_mem_scalarSymbolOps
  have hbdryD : ∀ h ∈ Set.Ioo 0 S.hMax, C.bdryHom (D h) = 0 := fun h hh ↦ by
    have hsub : (h : ℂ) • C.bdryHom (D h) = 0 := by
      rw [← C.bdryHom.map_smul, ← hcomm h hh, C.bdryHom.map_sub,
        C.bdryHom_comp hE_psi hA_psi h hh, C.bdryHom_comp hA_psi hE_psi h hh,
        C.bdryHom_semiclassicalEulerDeriv_comm hA h hh, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr hh.1.ne')
  let B : ℝ → (Dist →ₗ[ℂ] Dist) := fun h ↦ C.mulCoord.symm.toLinearMap.comp (D h)
  have hB_psi := C.div_mulCoord_mem_psiBhOp_of_bdryHom_eq_zero hD hbdryD
  have hmulB : (fun h ↦ C.mulCoord.toLinearMap.comp (B h)) = D := by
    funext h; ext u; simp [B]
  have hsymB : ∀ q : Phase, S.principalSymbol m B q =
      -Complex.I * C.derivCoordFun (S.principalSymbol m A) q := fun q ↦
    eq_of_mul_symbolCoord_dense C.dense_symbolCoord_ne_zero
      (C.symbolAlg_continuous _ (C.principalSymbol_mem_symbolAlg hB_psi))
      (continuous_const.mul (C.continuous_derivCoordFun hA_sym))
      (fun p ↦ by
        have hmul := S.principalSymbol_comp hx_psi hB_psi p
        rw [zero_add, hmulB, C.principalSymbol_mulCoord p, hsymD p] at hmul
        rw [← hmul]; simp only [Pi.mul_apply]; ring) q
  refine ⟨B, hB_psi, fun h hh ↦ ?_, hsymB⟩
  rw [hcomm h hh, LinearMap.comp_smul]

theorem semiclassicalConicDeriv_comm_eq {m : ℝ} {A : ℝ → (Dist →ₗ[ℂ] Dist)}
    (hA : A ∈ S.scalarSymbolOps m) :
    ∃ B ∈ S.psiBhOp m, ∃ C_L ∈ S.psiBhOp (m - 1),
      (∀ h ∈ Set.Ioo 0 S.hMax,
        C.mulCoord.symm.toLinearMap.comp (A h) - (A h).comp C.mulCoord.symm.toLinearMap =
          (h : ℂ) • ((C_L h).comp C.mulCoord.symm.toLinearMap)) ∧
      (∀ h ∈ Set.Ioo 0 S.hMax,
        ((h⁻¹ : ℝ) : ℂ) •
            ((C.semiclassicalConicDeriv h).comp (A h) -
              (A h).comp (C.semiclassicalConicDeriv h)) =
          B h + (C_L h).comp (C.semiclassicalConicDeriv h)) ∧
      (∀ q : Phase, S.principalSymbol m B q =
        -Complex.I * C.derivCoordFun (S.principalSymbol m A) q) ∧
      (∀ q : Phase, S.principalSymbol (m - 1) C_L q =
        -Complex.I * C.derivFreqFun (S.principalSymbol m A) q) := by
  obtain ⟨B, hB, hEuler, hsymB⟩ := C.exists_divEulerComm hA
  obtain ⟨C_L, hCL, _, _, hinvL, _, hsymCL, _⟩ := C.exists_mulCoord_symm_comm hA
  refine ⟨B, hB, C_L, hCL, hinvL, fun h hh ↦ ?_, hsymB, hsymCL⟩
  rw [C.semiclassicalConicDeriv_comm h (A h), hEuler h hh, hinvL h hh, LinearMap.smul_comp,
    LinearMap.comp_assoc]
  change ((h⁻¹ : ℝ) : ℂ) •
    ((h : ℂ) • B h + (h : ℂ) • ((C_L h).comp (C.semiclassicalConicDeriv h))) = _
  rw [← smul_add, Complex.ofReal_inv, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh.1.ne'), one_smul]

theorem conicDeriv_comm_zero {A : ℝ → (Dist →ₗ[ℂ] Dist)}
    (hA : A ∈ S.scalarSymbolOps 0) :
    ∃ B ∈ S.psiBhOp 0, ∃ C_L ∈ S.psiBhOp (-1),
      (∀ h ∈ Set.Ioo 0 S.hMax,
        C.mulCoord.symm.toLinearMap.comp (A h) - (A h).comp C.mulCoord.symm.toLinearMap =
          (h : ℂ) • ((C_L h).comp C.mulCoord.symm.toLinearMap)) ∧
      (∀ h ∈ Set.Ioo 0 S.hMax,
        ((h⁻¹ : ℝ) : ℂ) •
            ((C.semiclassicalConicDeriv h).comp (A h) -
              (A h).comp (C.semiclassicalConicDeriv h)) =
          B h + (C_L h).comp (C.semiclassicalConicDeriv h)) ∧
      (∀ q : Phase, S.principalSymbol 0 B q =
        -Complex.I * C.derivCoordFun (S.principalSymbol 0 A) q) ∧
      (∀ q : Phase, S.principalSymbol (-1) C_L q =
        -Complex.I * C.derivFreqFun (S.principalSymbol 0 A) q) := by
  simpa only [zero_sub] using C.semiclassicalConicDeriv_comm_eq hA

theorem symbolCoord_ne_zero_of_principalSymbol_ne_zero {q : Phase}
    (hq : S.principalSymbol 0 (fun _ ↦ C.mulCoord.toLinearMap) q ≠ 0) :
    C.symbolCoord q ≠ 0 := by
  rwa [← C.principalSymbol_mulCoord q]

theorem symbolFreq_ne_zero_of_principalSymbol_ne_zero {q : Phase}
    (hq : S.principalSymbol 1 C.semiclassicalEulerDeriv q ≠ 0) :
    C.symbolFreq q ≠ 0 := by
  rwa [← C.principalSymbol_semiclassicalEulerDeriv q]

end SemiclassicalConicChart

end SemiclassicalConicChartSection

section LaurentConicRealizations

private lemma laurentHomSlice_zero_X : laurentHomSlice 0 Polynomial.X = Polynomial.X := by
  ext j r; rw [coeff_laurentHomSlice, Polynomial.coeff_X]; split_ifs <;> simp

private lemma laurentHomSlice_one_C_X :
    laurentHomSlice 1 (Polynomial.C Polynomial.X) = Polynomial.C Polynomial.X := by
  ext j r; rw [coeff_laurentHomSlice, Polynomial.coeff_C]; split_ifs <;> simp

/-- Concrete non-commutative homogeneous conic chart on `laurentBCalculus`. -/
private noncomputable def laurentConicChart : ConicBCalculusChart laurentBCalculus where
  mulCoord := laurentShift
  bEulerDeriv := laurentEuler
  symbolAlg := laurentSymAlg
  symbolCoord := laurentSymbolCoord
  symbolFreq := laurentSymbolFreq
  derivCoord := laurentDerivCoord
  derivFreq := laurentDerivFreq
  symbolAlg_continuous := laurentSymAlg_continuous
  principalSymbol_mem_symbolAlg m A _ := laurentBCalculus_principalSymbol_mem_symAlg m A
  symbolCoord_mem_symbolAlg := laurentSymbolCoord_mem_symAlg
  symbolFreq_mem_symbolAlg := laurentSymbolFreq_mem_symAlg
  dense_symbolCoord_ne_zero := dense_laurentCoord_ne_zero
  bSobolevNorm_mulCoord_le s ℓ := ⟨(2 : ℝ) ^ |s (0, 0)|, by positivity, by
    simpa only [laurentBCalculus_bSobolevNorm] using
      laurentWeightSeminorm_shift_le (h := 1) (by norm_num) s ℓ⟩
  bSobolevNorm_mulCoord_symm_le s ℓ := ⟨(2 : ℝ) ^ |s (0, 0)|, by positivity, by
    simpa only [laurentBCalculus_bSobolevNorm] using
      laurentWeightSeminorm_shift_symm_le (h := 1) (by norm_num) s ℓ⟩
  mulCoord_mem_scalarSymbolOps := by
    rw [laurentBCalculus_scalarSymbolOps, ← laurentOpEval_X]
    exact laurentOpEval_mem_psiBOp le_rfl fun j ↦ by rw [Polynomial.coeff_X]; split_ifs <;> simp
  principalSymbol_mulCoord q := by
    rw [← laurentOpEval_X, show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp,
      laurentBCalculus_principalSymbol_nat, laurentHomSlice_zero_X, laurentEvalSymbol_X]
  bEulerDeriv_mem_scalarSymbolOps := by
    rw [laurentBCalculus_scalarSymbolOps, ← laurentOpEval_C_X]
    exact laurentOpEval_mem_psiBOp (m := 1) (by norm_num) fun j ↦ by
      rw [Polynomial.coeff_C]; split_ifs <;> simp
  principalSymbol_bEulerDeriv q := by
    rw [← laurentOpEval_C_X, show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp,
      laurentBCalculus_principalSymbol_nat, laurentHomSlice_one_C_X, laurentEvalSymbol_C_X]
  bPoissonBracket_symbolCoord _ _ _ q := by
    rw [laurentBCalculus_bPoissonBracket]
    exact laurentBPoissonBracket_coord (laurentBCalculus_principalSymbol_mem_symAlg _ _) q
  bPoissonBracket_symbolFreq _ _ _ q := by
    rw [laurentBCalculus_bPoissonBracket]
    exact laurentBPoissonBracket_freq (laurentBCalculus_principalSymbol_mem_symAlg _ _) q
  normalOp_sub _ _ _ _ _ := laurentBCalculus_normalOp_sub _ _
  normalOp_mulCoord := by
    rw [← laurentOpEval_X, laurentBCalculus_normalOp_opEval]; ext f; simp
  normalOp_bEulerDeriv_comm _ _ _ := laurentBCalculus_normalOp_comm _ _
  conj_mulCoord_mem_psiBOp _ _ := laurentBCalculus_conj_mem_psiBOp
  div_mulCoord_mem_psiBOp_of_normalOp_eq_zero _ _ := laurentBCalculus_div_mem_psiBOp

private noncomputable def semPolyEval (h : ℝ) : Polynomial LaurentOpPoly →ₗ[ℂ] LaurentOpPoly where
  toFun F := F.sum fun d p ↦ ((h : ℂ) ^ d) • p
  map_add' F G := Polynomial.sum_add_index F G _ (fun _ ↦ smul_zero _) fun _ _ _ ↦ smul_add _ _ _
  map_smul' c F := by
    change (c • F).sum _ = c • F.sum _
    rw [Polynomial.sum_def, Polynomial.sum_def, Finset.smul_sum]
    refine (Finset.sum_subset (Polynomial.support_smul c F) fun d _ hd ↦ by
      have h0 : c • F.coeff d = 0 := by simpa using Polynomial.notMem_support_iff.mp hd
      rw [AddMonoidAlgebra.coeff_smul_apply, h0, smul_zero]).trans (Finset.sum_congr rfl fun d _ ↦
      by rw [AddMonoidAlgebra.coeff_smul_apply, smul_comm])

private noncomputable def semEval (F : Polynomial LaurentOpPoly) (h : ℝ) :
    LaurentDist →ₗ[ℂ] LaurentDist :=
  laurentOpEval (semPolyEval h F)

private lemma semEval_zero : semEval 0 = 0 := by ext h u n; simp [semEval]
private lemma semEval_add (F G : Polynomial LaurentOpPoly) :
    semEval (F + G) = semEval F + semEval G := by ext h u n; simp [semEval]
private lemma semEval_smul (c : ℂ) (F : Polynomial LaurentOpPoly) :
    semEval (c • F) = c • semEval F := by ext h u n; simp [semEval]
private lemma semEval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial LaurentOpPoly) (h : ℝ) :
    semEval (∑ i ∈ s, f i) h = ∑ i ∈ s, semEval (f i) h := by simp [semEval, map_sum]
private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (j : ℕ) : (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl
private lemma semEval_monomial (d : ℕ) (p : LaurentOpPoly) (h : ℝ) :
    semEval (Polynomial.monomial d p) h = ((h : ℂ) ^ d) • laurentOpEval p := by
  have hsum : semPolyEval h (Polynomial.monomial d p) = ((h : ℂ) ^ d) • p :=
    Polynomial.sum_monomial_index p (fun k q ↦ ((h : ℂ) ^ k) • q) (smul_zero _)
  rw [semEval, hsum, map_smul]
private lemma coeff_semPolyEval (F : Polynomial LaurentOpPoly) (h : ℝ) (j r : ℕ) :
    ((semPolyEval h F).coeff j).coeff r =
      (F.sum fun d p ↦ Polynomial.C ((p.coeff j).coeff r) * Polynomial.X ^ d).eval (h : ℂ) := by
  change ((F.sum fun d p ↦ ((h : ℂ) ^ d) • p).coeff j).coeff r = _
  rw [Polynomial.sum_def, Polynomial.sum_def, coeff_finset_sum, coeff_finset_sum,
    show Polynomial.eval (h : ℂ) = Polynomial.evalRingHom (h : ℂ) from rfl, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
private lemma coeff_eq_zero_of_semPolyEval_Ioo {F : Polynomial LaurentOpPoly} {j r : ℕ}
    (hF : ∀ h ∈ Set.Ioo (0 : ℝ) 1, ((semPolyEval h F).coeff j).coeff r = 0) (d : ℕ) :
    ((F.coeff d).coeff j).coeff r = 0 := by
  let g : Polynomial ℂ := F.sum fun k p ↦ Polynomial.C ((p.coeff j).coeff r) * Polynomial.X ^ k
  have hg : g = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    (((Set.Ioo_infinite zero_lt_one).image Complex.ofReal_injective.injOn).mono fun _ ↦ by
      rintro ⟨h, hh, rfl⟩; change g.eval (h : ℂ) = 0; rw [← coeff_semPolyEval, hF h hh])
  have hcg : g.coeff d = ((F.coeff d).coeff j).coeff r := by
    rw [show g = _ from rfl, Polynomial.coeff_sum, Polynomial.sum_def]
    simp_rw [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]
    split_ifs with hd; · rfl
    · rw [Polynomial.notMem_support_iff.mp hd]; simp
  rw [← hcg, hg]; simp
private lemma semEval_injective : Function.Injective semEval := fun F G hFG ↦ by
  suffices hsub : F - G = 0 from sub_eq_zero.mp hsub
  ext d j r; refine coeff_eq_zero_of_semPolyEval_Ioo (fun h _ ↦ ?_) d
  have h0 : semEval (F - G) h = 0 := by
    rw [semEval, map_sub, map_sub]; exact sub_eq_zero.mpr (congrFun hFG h)
  have hp : semPolyEval h (F - G) = 0 := laurentOpEval_injective (by simpa [semEval] using h0)
  rw [hp]; simp
private noncomputable def semMul (F G : Polynomial LaurentOpPoly) : Polynomial LaurentOpPoly :=
  F.sum fun d₁ p ↦ G.sum fun d₂ q ↦ Polynomial.monomial (d₁ + d₂) (starOp p q)
private lemma semEval_semMul_eq (F G : Polynomial LaurentOpPoly) (h : ℝ) :
    semEval (semMul F G) h = ∑ d₁ ∈ F.support, ∑ d₂ ∈ G.support,
      ((h : ℂ) ^ (d₁ + d₂)) • laurentOpEval (starOp (F.coeff d₁) (G.coeff d₂)) := by
  rw [semMul, Polynomial.sum_def, semEval_sum]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Polynomial.sum_def, semEval_sum]
  exact Finset.sum_congr rfl fun d₂ _ ↦ semEval_monomial _ _ _
private lemma semEval_semMul (F G : Polynomial LaurentOpPoly) (h : ℝ) :
    semEval (semMul F G) h = (semEval F h).comp (semEval G h) := by
  rw [semEval_semMul_eq]; change _ = (laurentOpEval (F.sum _)).comp (laurentOpEval (G.sum _))
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum, map_sum]; refine LinearMap.ext fun u ↦ ?_
  simp only [LinearMap.coe_sum, LinearMap.comp_apply, Finset.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, laurentOpEval_starOp, pow_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun d₁ _ ↦ by rw [smul_smul, mul_comm]
private noncomputable def semCommDivH (F G : Polynomial LaurentOpPoly) : Polynomial LaurentOpPoly :=
  F.sum fun d₁ p ↦ G.sum fun d₂ q ↦
    if d₁ + d₂ = 0 then 0 else Polynomial.monomial (d₁ + d₂ - 1) (starOp p q - starOp q p)
private lemma h_smul_semEval_semCommDivH {F G : Polynomial LaurentOpPoly}
    (hF : ∀ d j, ((F.coeff d).coeff j).natDegree ≤ d)
    (hG : ∀ d j, ((G.coeff d).coeff j).natDegree ≤ d) (h : ℝ) :
    (h : ℂ) • semEval (semCommDivH F G) h =
      (semEval F h).comp (semEval G h) - (semEval G h).comp (semEval F h) := by
  rw [semCommDivH, Polynomial.sum_def, semEval_sum, Finset.smul_sum, ← semEval_semMul,
    ← semEval_semMul, semEval_semMul_eq F G, semEval_semMul_eq G F,
    Finset.sum_comm (s := G.support), ← Finset.sum_sub_distrib (s := F.support)]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Polynomial.sum_def, semEval_sum, Finset.smul_sum, ← Finset.sum_sub_distrib (s := G.support)]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  rw [add_comm d₂ d₁, ← smul_sub, ← map_sub laurentOpEval]
  by_cases h0 : d₁ + d₂ = 0
  · obtain ⟨rfl, rfl⟩ : d₁ = 0 ∧ d₂ = 0 := by omega
    simp only [Nat.add_zero, ↓reduceIte, semEval_zero, Pi.zero_apply, smul_zero,
      starOp_comm_eq_zero_of_deg_zero (hF 0) (hG 0), map_zero]
  · simp only [h0, ↓reduceIte, semEval_monomial, smul_smul, ← pow_succ',
      Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
private noncomputable def semSym : Polynomial LaurentOpPoly →ₗ[ℂ] LaurentOpPoly where
  toFun F := F.sum fun d p ↦ laurentHomSlice d p
  map_add' F G := Polynomial.sum_add_index F G _ (fun _ ↦ by ext j r; simp [coeff_laurentHomSlice])
    fun d p q ↦ laurentHomSlice_add d p q
  map_smul' c F := by
    change (c • F).sum _ = c • F.sum _
    rw [Polynomial.sum_def, Polynomial.sum_def, Finset.smul_sum]
    refine (Finset.sum_subset (Polynomial.support_smul c F) fun d _ hd ↦ by
      have h0 : c • F.coeff d = 0 := by simpa using Polynomial.notMem_support_iff.mp hd
      rw [AddMonoidAlgebra.coeff_smul_apply, h0]; ext j r; simp [coeff_laurentHomSlice]).trans
      (Finset.sum_congr rfl fun d _ ↦ by
        ext j r; simp only [coeff_laurentHomSlice, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          Polynomial.coeff_C_mul_X_pow]; split_ifs <;> simp)
private lemma semSym_monomial (d : ℕ) (p : LaurentOpPoly) :
    semSym (Polynomial.monomial d p) = laurentHomSlice d p :=
  Polynomial.sum_monomial_index p (fun k q ↦ laurentHomSlice k q)
    (by ext j r; simp [coeff_laurentHomSlice])
private lemma semSym_semMul {F G : Polynomial LaurentOpPoly}
    (hF : ∀ d j, ((F.coeff d).coeff j).natDegree ≤ d)
    (hG : ∀ d j, ((G.coeff d).coeff j).natDegree ≤ d) :
    semSym (semMul F G) = semSym F * semSym G := by
  rw [semMul, Polynomial.sum_def, map_sum]; change _ = (F.sum _) * (G.sum _)
  rw [Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Polynomial.sum_def, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d₂ _ ↦ by
    rw [semSym_monomial, laurentHomSlice_starOp (hF d₁) (hG d₂)]
private lemma partialXiOp_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentOpPoly) :
    partialXiOp (∑ i ∈ s, f i) = ∑ i ∈ s, partialXiOp (f i) := by
  ext j r
  rw [coeff_partialXiOp, coeff_finset_sum, map_sum, coeff_finset_sum, coeff_finset_sum,
    coeff_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [coeff_partialXiOp]
private lemma semSym_semCommDivH {F G : Polynomial LaurentOpPoly}
    (hF : ∀ d j, ((F.coeff d).coeff j).natDegree ≤ d)
    (hG : ∀ d j, ((G.coeff d).coeff j).natDegree ≤ d) (q : LaurentPhase) :
    Complex.I * laurentEvalSymbol (semSym (semCommDivH F G)) q =
      laurentBPoissonBracket (laurentEvalSymbol (semSym F)) (laurentEvalSymbol (semSym G)) q := by
  rw [laurentBPoissonBracket_evalSymbol]
  have hpoly : Complex.I • semSym (semCommDivH F G) =
      Polynomial.X * (partialXiOp (semSym F) * (semSym G).derivative -
        (semSym F).derivative * partialXiOp (semSym G)) := by
    rw [semCommDivH, Polynomial.sum_def, map_sum, Finset.smul_sum]
    have hFsum : semSym F = ∑ d₁ ∈ F.support, laurentHomSlice d₁ (F.coeff d₁) :=
      Polynomial.sum_def F _
    have hGsum : semSym G = ∑ d₂ ∈ G.support, laurentHomSlice d₂ (G.coeff d₂) :=
      Polynomial.sum_def G _
    rw [hFsum, hGsum, partialXiOp_sum, partialXiOp_sum, map_sum, map_sum, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Polynomial.sum_def, map_sum, Finset.smul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    by_cases h0 : d₁ + d₂ = 0
    · obtain ⟨rfl, rfl⟩ : d₁ = 0 ∧ d₂ = 0 := by omega
      have hp0 : ∀ p, partialXiOp (laurentHomSlice 0 p) = 0 := fun p ↦ by
        ext j r; rw [coeff_partialXiOp, coeff_laurentHomSlice]; simp
      simp only [Nat.add_zero, ↓reduceIte, map_zero, smul_zero, hp0, zero_mul, mul_zero, sub_self]
    · simp only [h0, ↓reduceIte, semSym_monomial,
        laurentHomSlice_starOp_comm (hF d₁) (hG d₂) (Nat.pos_of_ne_zero h0), smul_smul]; simp
  rw [← hpoly, map_smul]; rfl
private noncomputable def laurentSemPsiBhOp (m : ℝ) :
    Submodule ℂ (ℝ → (LaurentDist →ₗ[ℂ] LaurentDist)) where
  carrier := {A | ∃ F : Polynomial LaurentOpPoly, (∀ d ∈ F.support, (d : ℝ) ≤ m) ∧
    (∀ d j, ((F.coeff d).coeff j).natDegree ≤ d) ∧ A = semEval F}
  zero_mem' := ⟨0, by simp, fun _ _ ↦ by simp, semEval_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨F, hFm, hFd, rfl⟩ ⟨G, hGm, hGd, rfl⟩
    refine ⟨F + G, fun d hd ↦ ?_, fun d j ↦ ?_, (semEval_add F G).symm⟩
    · rcases Finset.mem_union.mp (Polynomial.support_add hd) with h | h
      · exact hFm d h
      · exact hGm d h
    · rw [Polynomial.coeff_add, Polynomial.coeff_add]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (hFd d j) (hGd d j))
  smul_mem' := by
    rintro c _ ⟨F, hFm, hFd, rfl⟩
    refine ⟨c • F, fun d hd ↦ hFm d (Polynomial.support_smul c F hd), fun d j ↦ ?_,
      (semEval_smul c F).symm⟩
    rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.smul_eq_C_mul]; exact (Polynomial.natDegree_C_mul_le _ _).trans (hFd d j)
private noncomputable def laurentSemSymbol (_ : ℝ) (A : ℝ → (LaurentDist →ₗ[ℂ] LaurentDist)) :
    LaurentPhase → ℂ :=
  let _ : Decidable (∃ F : Polynomial LaurentOpPoly, A = semEval F) := Classical.propDecidable _
  if h : ∃ F : Polynomial LaurentOpPoly, A = semEval F then laurentEvalSymbol (semSym h.choose)
  else 0
private lemma laurentSemSymbol_semEval (m : ℝ) (F : Polynomial LaurentOpPoly) :
    laurentSemSymbol m (semEval F) = laurentEvalSymbol (semSym F) := by
  have hex : ∃ G : Polynomial LaurentOpPoly, semEval F = semEval G := ⟨F, rfl⟩
  simp only [laurentSemSymbol, hex, ↓reduceDIte]
  rw [show hex.choose = F from (semEval_injective hex.choose_spec).symm]
private lemma semDoubleSum_mem {F G : Polynomial LaurentOpPoly} {M : ℝ}
    {t : ℕ → ℕ → LaurentOpPoly → LaurentOpPoly → Polynomial LaurentOpPoly}
    (hord : ∀ d₁ ∈ F.support, ∀ d₂ ∈ G.support, ∀ d,
      (t d₁ d₂ (F.coeff d₁) (G.coeff d₂)).coeff d ≠ 0 → (d : ℝ) ≤ M)
    (hdeg : ∀ d₁ ∈ F.support, ∀ d₂ ∈ G.support, ∀ d j,
      (((t d₁ d₂ (F.coeff d₁) (G.coeff d₂)).coeff d).coeff j).natDegree ≤ d) :
    let H := F.sum fun d₁ p ↦ G.sum fun d₂ q ↦ t d₁ d₂ p q
    (∀ d ∈ H.support, (d : ℝ) ≤ M) ∧ (∀ d j, ((H.coeff d).coeff j).natDegree ≤ d) := by
  intro H
  have hcoeff : ∀ d, H.coeff d =
      ∑ d₁ ∈ F.support, ∑ d₂ ∈ G.support, (t d₁ d₂ (F.coeff d₁) (G.coeff d₂)).coeff d := fun d ↦ by
    rw [show H = _ from rfl, Polynomial.coeff_sum, Polynomial.sum_def]
    exact Finset.sum_congr rfl fun d₁ _ ↦ by rw [Polynomial.coeff_sum, Polynomial.sum_def]
  refine ⟨fun d hd ↦ ?_, fun d j ↦ ?_⟩
  · have hne := Polynomial.mem_support_iff.mp hd; rw [hcoeff] at hne
    obtain ⟨d₁, hd₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨d₂, hd₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    exact hord d₁ hd₁ d₂ hd₂ d h2
  · rw [hcoeff, coeff_finset_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d₁ hd₁ ↦ ?_)
    dsimp only [Function.comp_apply]; rw [coeff_finset_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d₂ hd₂ ↦ ?_)
    exact hdeg d₁ hd₁ d₂ hd₂ d j
private lemma semMul_mem_psiBhOp {m₁ m₂ : ℝ} {F G : Polynomial LaurentOpPoly}
    (hFm : ∀ d ∈ F.support, (d : ℝ) ≤ m₁) (hFd : ∀ d j, ((F.coeff d).coeff j).natDegree ≤ d)
    (hGm : ∀ d ∈ G.support, (d : ℝ) ≤ m₂) (hGd : ∀ d j, ((G.coeff d).coeff j).natDegree ≤ d) :
    (∀ d ∈ (semMul F G).support, (d : ℝ) ≤ m₁ + m₂) ∧
      (∀ d j, (((semMul F G).coeff d).coeff j).natDegree ≤ d) :=
  semDoubleSum_mem (fun d₁ hd₁ d₂ hd₂ d hne ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hne
      have heq : d₁ + d₂ = d := by by_contra h; exact hne (by simp [h])
      subst heq; push_cast; linarith [hFm d₁ hd₁, hGm d₂ hd₂])
    (fun d₁ _ d₂ _ d j ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs with heq
      · subst heq; exact xiDeg_starOp_le (hFd d₁) (hGd d₂) j
      · simp)
private lemma semCommDivH_mem_psiBhOp {m₁ m₂ : ℝ} {F G : Polynomial LaurentOpPoly}
    (hFm : ∀ d ∈ F.support, (d : ℝ) ≤ m₁) (hFd : ∀ d j, ((F.coeff d).coeff j).natDegree ≤ d)
    (hGm : ∀ d ∈ G.support, (d : ℝ) ≤ m₂) (hGd : ∀ d j, ((G.coeff d).coeff j).natDegree ≤ d) :
    (∀ d ∈ (semCommDivH F G).support, (d : ℝ) ≤ m₁ + m₂ - 1) ∧
      (∀ d j, (((semCommDivH F G).coeff d).coeff j).natDegree ≤ d) :=
  semDoubleSum_mem (fun d₁ hd₁ d₂ hd₂ d hne ↦ by
      by_cases h0 : d₁ + d₂ = 0; · simp [h0] at hne
      · simp only [h0, ↓reduceIte, Polynomial.coeff_monomial, Finsupp.single_apply] at hne
        have heq : d₁ + d₂ - 1 = d := by by_contra h; exact hne (by simp [h])
        subst heq; rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_add, Nat.cast_one]
        linarith [hFm d₁ hd₁, hGm d₂ hd₂])
    (fun d₁ _ d₂ _ d j ↦ by
      by_cases h0 : d₁ + d₂ = 0; · simp [h0]
      · simp only [h0, ↓reduceIte, Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with heq
        · subst heq; exact xiDeg_starOp_comm_le (hFd d₁) (hGd d₂) j
        · simp)

/-- Concrete non-commutative Vasy semiclassical boundary $\mathrm{b}$-calculus on `LaurentDist`. -/
private noncomputable def laurentSemiclassicalBCalculus :
    SemiclassicalBCalculus ℝ LaurentPhase LaurentDist where
  hMax := 1
  baseProj q := q.1
  boundaryDefFun x := |x|
  psiBhOp := laurentSemPsiBhOp
  scalarSymbolOps := laurentSemPsiBhOp
  principalSymbol := laurentSemSymbol
  bPoissonBracket := laurentBPoissonBracket
  operatorMicrosupport _ := Set.univ
  bSobolevNorm h s := laurentWeightSeminorm h s 0
  bWavefrontSet _ _ := ∅
  hMax_pos := zero_lt_one
  boundaryDefFun_nonneg x := abs_nonneg x
  id_mem_psiBhOp := ⟨Polynomial.monomial 0 1, fun d hd ↦ by
    rw [Polynomial.support_monomial 0 (one_ne_zero : (1 : LaurentOpPoly) ≠ 0)] at hd
    rw [Finset.mem_singleton.mp hd]; simp, fun d j ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs
      · rw [Polynomial.coeff_one]; split_ifs <;> simp
      · simp, funext fun h ↦ by rw [semEval_monomial, pow_zero, one_smul, laurentOpEval_one]⟩
  psiBhOp_mono := by
    rintro m m' hmm' _ ⟨F, hFm, hFd, rfl⟩; exact ⟨F, fun d hd ↦ (hFm d hd).trans hmm', hFd, rfl⟩
  comp_mem_psiBhOp := by
    rintro m₁ m₂ _ _ ⟨F, hFm, hFd, rfl⟩ ⟨G, hGm, hGd, rfl⟩
    obtain ⟨hm, hd⟩ := semMul_mem_psiBhOp hFm hFd hGm hGd
    exact ⟨semMul F G, hm, hd, funext fun h ↦ (semEval_semMul F G h).symm⟩
  scalarSymbolOps_le_psiBhOp _ := le_rfl
  principalSymbol_id q := by
    rw [show (fun _ : ℝ ↦ (LinearMap.id : LaurentDist →ₗ[ℂ] LaurentDist)) =
        semEval (Polynomial.monomial 0 1) from
        funext fun h ↦ by rw [semEval_monomial, pow_zero, one_smul, laurentOpEval_one],
      laurentSemSymbol_semEval, semSym_monomial, show laurentHomSlice 0 1 = 1 by
        ext j r; rw [coeff_laurentHomSlice, Polynomial.coeff_one]; split_ifs <;> simp, map_one]; rfl
  principalSymbol_comp := by
    rintro m₁ m₂ _ _ ⟨F, _, hFd, rfl⟩ ⟨G, _, hGd, rfl⟩ q
    rw [show (fun h ↦ (semEval F h).comp (semEval G h)) = semEval (semMul F G) from
      funext fun h ↦ (semEval_semMul F G h).symm, laurentSemSymbol_semEval,
      laurentSemSymbol_semEval, laurentSemSymbol_semEval, semSym_semMul hFd hGd, map_mul]; rfl
  scalar_commutator := by
    rintro m₁ m₂ _ _ ⟨F, hFm, hFd, rfl⟩ ⟨G, hGm, hGd, rfl⟩
    obtain ⟨hm, hd⟩ := semCommDivH_mem_psiBhOp hFm hFd hGm hGd
    refine ⟨semEval (semCommDivH F G), ⟨semCommDivH F G, hm, hd, rfl⟩,
      fun h _ ↦ (h_smul_semEval_semCommDivH hFd hGd h).symm, fun q ↦ ?_⟩
    rw [laurentSemSymbol_semEval, laurentSemSymbol_semEval, laurentSemSymbol_semEval]
    exact semSym_semCommDivH hFd hGd q
  operatorMicrosupport_comp_subset _ _ _ _ _ _ := by simp
  bSobolevNorm_mono _ _ _ _ hs := laurentWeightSeminorm_mono hs le_rfl
  bSobolevNorm_op_le := by
    rintro m _ ⟨F, hFm, hFd, rfl⟩ s
    choose C hC hbd using fun d (hd : d ∈ F.support) ↦
      laurentWeightSeminorm_op_le (hFd d) (hFm d hd) s 0
    refine ⟨∑ d ∈ F.support.attach, C d.1 d.2, Finset.sum_nonneg fun d _ ↦ hC d.1 d.2,
      fun h hh u ↦ ?_⟩
    change laurentWeightSeminorm h (fun q ↦ s q - m) 0 (laurentOpEval (F.sum _) u) ≤ _
    rw [Polynomial.sum_def, map_sum, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_mul,
      ← Finset.sum_attach F.support fun d ↦ laurentOpEval (((h : ℂ) ^ d) • F.coeff d) u]
    have hsum : ∀ (t : Finset {x // x ∈ F.support}) (f : {x // x ∈ F.support} → LaurentDist),
        laurentWeightSeminorm h (fun q ↦ s q - m) 0 (∑ i ∈ t, f i) ≤
          ∑ i ∈ t, laurentWeightSeminorm h (fun q ↦ s q - m) 0 (f i) := fun t f ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (map_add_le_add (laurentWeightSeminorm h (fun q ↦ s q - m) 0) _ _).trans
            (add_le_add le_rfl ih)
    refine (hsum _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [map_smul, LinearMap.smul_apply]; exact hbd d.1 d.2 h hh.1 hh.2.le u
  bWavefrontSet_zero _ := rfl
  mem_bWavefrontSet_mono _ _ _ _ _ h := h
  bWavefrontSet_op_subset _ _ _ _ _ _ _ _ h := h.elim

private lemma semMap_coeff_supp {f : LaurentOpPoly → LaurentOpPoly} (hf0 : f 0 = 0)
    (F : Polynomial LaurentOpPoly) :
    (∀ d, (F.sum fun k p ↦ Polynomial.monomial k (f p)).coeff d = f (F.coeff d)) ∧
      (∀ d ∈ (F.sum fun k p ↦ Polynomial.monomial k (f p)).support, d ∈ F.support) := by
  have hc : ∀ d, (F.sum fun k p ↦ Polynomial.monomial k (f p)).coeff d = f (F.coeff d) := fun d ↦ by
    rw [Polynomial.coeff_sum, Polynomial.sum_def]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]; rw [Finset.sum_ite_eq']
    split_ifs with hd; · rfl
    · rw [Polynomial.notMem_support_iff.mp hd, hf0]
  refine ⟨hc, fun d hd ↦ ?_⟩; by_contra hnot
  exact Polynomial.mem_support_iff.mp hd (by rw [hc, Polynomial.notMem_support_iff.mp hnot, hf0])

/-- Concrete non-commutative semiclassical conic chart on `laurentSemiclassicalBCalculus`. -/
private noncomputable def laurentSemiclassicalConicChart :
    SemiclassicalConicChart (BdryAlg := Polynomial ℂ) laurentSemiclassicalBCalculus where
  mulCoord := laurentShift
  semiclassicalEulerDeriv h := (h : ℂ) • laurentEuler
  symbolAlg := laurentSymAlg
  symbolCoord := laurentSymbolCoord
  symbolFreq := laurentSymbolFreq
  derivCoord := laurentDerivCoord
  derivFreq := laurentDerivFreq
  weightNorm := laurentWeightSeminorm
  weightNorm_zero _ _ := rfl
  weightNorm_mulCoord_le s ℓ := ⟨(2 : ℝ) ^ |s (0, 0)|, by positivity, fun h hh u ↦
    laurentWeightSeminorm_shift_le (by rw [abs_of_pos hh.1]; exact hh.2.le) s ℓ u⟩
  weightNorm_mulCoord_symm_le s ℓ := ⟨(2 : ℝ) ^ |s (0, 0)|, by positivity, fun h hh u ↦
    laurentWeightSeminorm_shift_symm_le (by rw [abs_of_pos hh.1]; exact hh.2.le) s ℓ u⟩
  weightNorm_euler_le s ℓ := by
    have hdeg : ∀ j, ((Polynomial.C Polynomial.X : LaurentOpPoly).coeff j).natDegree ≤ 1 := fun j ↦
      by rw [Polynomial.coeff_C]; split_ifs <;> simp
    obtain ⟨C, hC, hbd⟩ := laurentWeightSeminorm_op_le hdeg le_rfl s ℓ
    exact ⟨C, hC, fun h hh u ↦ by simpa [laurentOpEval_C_X] using hbd h hh.1 hh.2.le u⟩
  symbolAlg_continuous := laurentSymAlg_continuous
  principalSymbol_mem_symbolAlg := by
    rintro m _ ⟨F, _, _, rfl⟩
    rw [show laurentSemiclassicalBCalculus.principalSymbol m (semEval F) =
      laurentEvalSymbol (semSym F) from laurentSemSymbol_semEval m F]
    exact laurentEvalSymbol_mem_symAlg _
  symbolCoord_mem_symbolAlg := laurentSymbolCoord_mem_symAlg
  symbolFreq_mem_symbolAlg := laurentSymbolFreq_mem_symAlg
  dense_symbolCoord_ne_zero := dense_laurentCoord_ne_zero
  mulCoord_mem_scalarSymbolOps :=
    ⟨Polynomial.monomial 0 Polynomial.X, fun d hd ↦ by
      rw [Polynomial.support_monomial 0 Polynomial.X_ne_zero] at hd
      rw [Finset.mem_singleton.mp hd]; simp, fun d j ↦ by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs
        · rw [Polynomial.coeff_X]; split_ifs <;> simp
        · simp, funext fun h ↦ by rw [semEval_monomial, pow_zero, one_smul, laurentOpEval_X]⟩
  principalSymbol_mulCoord q := by
    rw [show (fun _ : ℝ ↦ laurentShift.toLinearMap) = semEval (Polynomial.monomial 0 Polynomial.X)
        from funext fun h ↦ by rw [semEval_monomial, pow_zero, one_smul, laurentOpEval_X],
      show laurentSemiclassicalBCalculus.principalSymbol 0 _ = _ from
        laurentSemSymbol_semEval 0 _,
      semSym_monomial, laurentHomSlice_zero_X, laurentEvalSymbol_X]
  semiclassicalEulerDeriv_mem_scalarSymbolOps :=
    ⟨Polynomial.monomial 1 (Polynomial.C Polynomial.X), fun d hd ↦ by
      rw [Polynomial.support_monomial 1 (by simp : (Polynomial.C Polynomial.X : LaurentOpPoly) ≠ 0)]
        at hd; rw [Finset.mem_singleton.mp hd]; norm_num, fun d j ↦ by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs with h1
        · subst h1; rw [Polynomial.coeff_C]; split_ifs <;> simp
        · simp, funext fun h ↦ by rw [semEval_monomial, pow_one, laurentOpEval_C_X]⟩
  principalSymbol_semiclassicalEulerDeriv q := by
    rw [show (fun h : ℝ ↦ (h : ℂ) • laurentEuler) =
        semEval (Polynomial.monomial 1 (Polynomial.C Polynomial.X)) from
        funext fun h ↦ by rw [semEval_monomial, pow_one, laurentOpEval_C_X],
      show laurentSemiclassicalBCalculus.principalSymbol 1 _ = _ from
        laurentSemSymbol_semEval 1 _,
      semSym_monomial, laurentHomSlice_one_C_X, laurentEvalSymbol_C_X]
  bPoissonBracket_symbolCoord := by
    rintro m _ ⟨F, _, _, rfl⟩ q
    exact laurentBPoissonBracket_coord
      (by rw [show laurentSemiclassicalBCalculus.principalSymbol m (semEval F) = _ from
        laurentSemSymbol_semEval m F]; exact laurentEvalSymbol_mem_symAlg _) q
  bPoissonBracket_symbolFreq := by
    rintro m _ ⟨F, _, _, rfl⟩ q
    exact laurentBPoissonBracket_freq
      (by rw [show laurentSemiclassicalBCalculus.principalSymbol m (semEval F) = _ from
        laurentSemSymbol_semEval m F]; exact laurentEvalSymbol_mem_symAlg _) q
  bdryHom := laurentBdryHom
  bdryHom_comp := by
    rintro m₁ m₂ _ _ ⟨F, _, _, rfl⟩ ⟨G, _, _, rfl⟩ h _
    rw [semEval, semEval, ← laurentOpEval_starOp, laurentBdryHom_opEval, laurentBdryHom_opEval,
      laurentBdryHom_opEval, coeff_zero_starOp]
  bdryHom_mulCoord := by rw [← laurentOpEval_X, laurentBdryHom_opEval]; simp
  bdryHom_semiclassicalEulerDeriv_comm _ _ _ _ _ := mul_comm _ _
  conj_mulCoord_mem_psiBhOp := by
    rintro k _ ⟨F, hFm, hFd, rfl⟩
    have hconj0 : laurentConjOp 0 = 0 := laurentOpEval_injective (by
      rw [← laurentOpEval_conjOp, map_zero, LinearMap.zero_comp, LinearMap.comp_zero])
    obtain ⟨hc, hs⟩ := semMap_coeff_supp hconj0 F
    refine ⟨F.sum fun d p ↦ Polynomial.monomial d (laurentConjOp p), fun d hd ↦ hFm d (hs d hd),
      fun d j ↦ by rw [hc]; exact (xiDeg_laurentConjOp_le _ j).trans (hFd d j), funext fun h ↦ ?_⟩
    rw [Polynomial.sum_def, semEval_sum]
    change laurentShift.toLinearMap.comp ((laurentOpEval (F.sum _)).comp _) = _
    rw [Polynomial.sum_def, map_sum]; ext u n
    simp only [LinearMap.coe_sum, LinearMap.comp_apply, Finset.sum_apply, map_sum, semEval_monomial,
      map_smul, LinearMap.smul_apply, ← laurentOpEval_conjOp]
  div_mulCoord_mem_psiBhOp_of_bdryHom_eq_zero := by
    rintro k _ ⟨F, hFm, hFd, rfl⟩ hN
    have hcoeff0 : ∀ d : ℕ, (F.coeff d).coeff 0 = 0 := fun d ↦ by
      ext r; refine coeff_eq_zero_of_semPolyEval_Ioo (fun h hh ↦ ?_) d
      have h0 : (semPolyEval h F).coeff 0 = 0 := by
        simpa [semEval, laurentBdryHom_opEval] using hN h hh
      rw [h0]; simp
    have hdiv0 : laurentDivX 0 = 0 := by ext j r; simp [coeff_laurentDivX]
    obtain ⟨hc, hs⟩ := semMap_coeff_supp hdiv0 F
    refine ⟨F.sum fun d p ↦ Polynomial.monomial d (laurentDivX p), fun d hd ↦ hFm d (hs d hd),
      fun d j ↦ by rw [hc, coeff_laurentDivX]; exact hFd d (j + 1), funext fun h ↦ ?_⟩
    rw [Polynomial.sum_def, semEval_sum]
    change laurentShift.symm.toLinearMap.comp (laurentOpEval (F.sum _)) = _
    rw [Polynomial.sum_def, map_sum]; refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.coe_sum, LinearMap.comp_apply, Finset.sum_apply, map_sum, semEval_monomial,
      map_smul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← laurentOpEval_divX (hcoeff0 d)]; rfl

private lemma xiDeg_starOp_X_CX (j : ℕ) :
    ((starOp Polynomial.X (Polynomial.C Polynomial.X)).coeff j).natDegree ≤ 1 :=
  xiDeg_starOp_le (m₁ := 0) (m₂ := 1)
    (fun k ↦ by rw [Polynomial.coeff_X]; split_ifs <;> simp)
    (fun k ↦ by rw [Polynomial.coeff_C]; split_ifs <;> simp) j

/-- Non-vacuity witness for `ConicBCalculusChart`: the Laurent $\mathrm{b}$-calculus realization
has strictly nonvanishing coordinate/frequency symbols and genuinely non-commuting
`leftDivCoordComm`, `rightDivCoordComm`, `divEulerComm`, and `[D_x, A]` on $A = x \circ x D_x$. -/
private theorem exists_nontrivial_conicBCalculusChart :
    ∃ (C : ConicBCalculusChart laurentBCalculus) (A : LaurentDist →ₗ[ℂ] LaurentDist),
      A ∈ laurentBCalculus.scalarSymbolOps 1 ∧
      C.symbolCoord (1, 1) ≠ 0 ∧ C.symbolFreq (1, 1) ≠ 0 ∧
      C.leftDivCoordComm A ≠ 0 ∧ C.rightDivCoordComm A ≠ 0 ∧ C.divEulerComm A ≠ 0 ∧
      C.conicDeriv.comp A - A.comp C.conicDeriv ≠ 0 := by
  let A : LaurentDist →ₗ[ℂ] LaurentDist := laurentShift.toLinearMap.comp laurentEuler
  have hA : A ∈ laurentBCalculus.scalarSymbolOps 1 := by
    rw [laurentBCalculus_scalarSymbolOps,
      show A = laurentOpEval (starOp Polynomial.X (Polynomial.C Polynomial.X)) by
        rw [laurentOpEval_starOp, laurentOpEval_X, laurentOpEval_C_X]]
    exact laurentOpEval_mem_psiBOp (m := 1) (by norm_num) (by simpa using xiDeg_starOp_X_CX)
  refine ⟨laurentConicChart, A, hA, by simp [laurentConicChart], by simp [laurentConicChart],
    fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h1 := congrArg (fun T : LaurentDist →ₗ[ℂ] LaurentDist ↦ T (Finsupp.single 0 (1 : ℂ)) 1) h0
    simp [laurentConicChart, ConicBCalculusChart.leftDivCoordComm, leftDivCoordCommOp,
      ConicBCalculusChart.coordUnit, A] at h1
  · have h1 := congrArg (fun T : LaurentDist →ₗ[ℂ] LaurentDist ↦ T (Finsupp.single 1 (1 : ℂ)) 2) h0
    simp [laurentConicChart, ConicBCalculusChart.rightDivCoordComm, rightDivCoordCommOp,
      ConicBCalculusChart.coordUnit, A] at h1
  · have h1 := congrArg (fun T : LaurentDist →ₗ[ℂ] LaurentDist ↦ T (Finsupp.single 1 (1 : ℂ)) 1) h0
    have h2 : Complex.I * 2 * Complex.I + 1 = 0 := by
      simpa [laurentConicChart, ConicBCalculusChart.divEulerComm, divEulerCommOp,
        ConicBCalculusChart.coordUnit, A] using h1
    rw [mul_right_comm, Complex.I_mul_I] at h2; norm_num at h2
  · have h1 := congrArg (fun T : LaurentDist →ₗ[ℂ] LaurentDist ↦ T (Finsupp.single 1 (1 : ℂ)) 1) h0
    simp [laurentConicChart, ConicBCalculusChart.conicDeriv, conicDerivOp,
      ConicBCalculusChart.coordUnit, A] at h1

/-- Sharpness: a homogeneous conic chart cannot have identically vanishing coordinate symbol on a
nonempty phase space (density of $\{q \mid x(q) \neq 0\}$ fails). -/
private theorem not_exists_conicBCalculusChart_zeroSymbol {X Phase Dist BdryDist : Type*}
    [TopologicalSpace Phase] [Nonempty Phase] [AddCommGroup Dist] [Module ℂ Dist]
    [AddCommGroup BdryDist] [Module ℂ BdryDist] (M : MelroseBCalculus X Phase Dist BdryDist) :
    ¬ ∃ C : ConicBCalculusChart M, C.symbolCoord = 0 := by
  rintro ⟨C, h0⟩
  rcases C.dense_symbolCoord_ne_zero.nonempty with ⟨q, hq⟩
  exact hq (by simp [h0])

/-- Non-vacuity witness for `SemiclassicalConicChart`: the semiclassical Laurent realization has
strictly nonvanishing coordinate/frequency symbols and non-commuting $[A_h, x]$ and $[h D_x, A_h]$
for every $h \in (0, 1)$ on $A_h = h (x \circ x D_x)$. -/
private theorem exists_nontrivial_semiclassicalConicChart :
    ∃ (C : SemiclassicalConicChart (BdryAlg := Polynomial ℂ) laurentSemiclassicalBCalculus)
      (A : ℝ → (LaurentDist →ₗ[ℂ] LaurentDist)),
      A ∈ laurentSemiclassicalBCalculus.scalarSymbolOps 1 ∧
      C.symbolCoord (1, 1) ≠ 0 ∧ C.symbolFreq (1, 1) ≠ 0 ∧
      (∀ h ∈ Set.Ioo 0 laurentSemiclassicalBCalculus.hMax,
        (A h).comp C.mulCoord.toLinearMap - C.mulCoord.toLinearMap.comp (A h) ≠ 0) ∧
      (∀ h ∈ Set.Ioo 0 laurentSemiclassicalBCalculus.hMax,
        (C.semiclassicalConicDeriv h).comp (A h) - (A h).comp (C.semiclassicalConicDeriv h) ≠ 0) :=
  by
  let pA : LaurentOpPoly := starOp Polynomial.X (Polynomial.C Polynomial.X)
  let A : ℝ → (LaurentDist →ₗ[ℂ] LaurentDist) :=
    fun h ↦ (h : ℂ) • laurentShift.toLinearMap.comp laurentEuler
  have hA : A ∈ laurentSemiclassicalBCalculus.scalarSymbolOps 1 := by
    refine ⟨Polynomial.monomial 1 pA, fun d hd ↦ ?_, fun d j ↦ ?_, funext fun h ↦ ?_⟩
    · have hpne : pA ≠ 0 := fun h0 ↦ by
        have hcomp : laurentShift.toLinearMap.comp laurentEuler = 0 := by
          rw [← laurentOpEval_X, ← laurentOpEval_C_X, ← laurentOpEval_starOp]
          change laurentOpEval pA = 0; rw [h0, map_zero]
        have h1 := congrArg (fun T : LaurentDist →ₗ[ℂ] LaurentDist ↦
          T (Finsupp.single 1 (1 : ℂ)) 2) hcomp
        simp at h1
      rw [Polynomial.support_monomial 1 hpne] at hd; rw [Finset.mem_singleton.mp hd]; norm_num
    · rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs with h1
      · subst h1; exact xiDeg_starOp_X_CX j
      · simp
    · rw [semEval_monomial, pow_one, laurentOpEval_starOp, laurentOpEval_X, laurentOpEval_C_X]
  refine ⟨laurentSemiclassicalConicChart, A, hA, by simp [laurentSemiclassicalConicChart],
    by simp [laurentSemiclassicalConicChart], fun h hh h0 ↦ ?_, fun h hh h0 ↦ ?_⟩
  · have h1 := congrArg (fun T : LaurentDist →ₗ[ℂ] LaurentDist ↦ T (Finsupp.single 0 (1 : ℂ)) 2) h0
    simp [laurentSemiclassicalConicChart, A, Complex.ofReal_ne_zero.mpr (ne_of_gt hh.1)] at h1
  · have h1 := congrArg (fun T : LaurentDist →ₗ[ℂ] LaurentDist ↦ T (Finsupp.single 1 (1 : ℂ)) 1) h0
    simp [laurentSemiclassicalConicChart, SemiclassicalConicChart.semiclassicalConicDeriv,
      semiclassicalConicDerivOp, SemiclassicalConicChart.coordUnit, A,
      Complex.ofReal_ne_zero.mpr (ne_of_gt hh.1)] at h1

/-- Sharpness: a semiclassical conic chart cannot have identically vanishing coordinate symbol on a
nonempty phase space. -/
private theorem not_exists_semiclassicalConicChart_zeroSymbol {X Phase Dist BdryAlg : Type*}
    [TopologicalSpace Phase] [Nonempty Phase] [AddCommGroup Dist] [Module ℂ Dist]
    [Ring BdryAlg] [Algebra ℂ BdryAlg] (S : SemiclassicalBCalculus X Phase Dist) :
    ¬ ∃ C : SemiclassicalConicChart S (BdryAlg := BdryAlg), C.symbolCoord = 0 := by
  rintro ⟨C, h0⟩
  rcases C.dense_symbolCoord_ne_zero.nonempty with ⟨q, hq⟩
  exact hq (by simp [h0])

end LaurentConicRealizations
end PaperLib.Microlocal
end
