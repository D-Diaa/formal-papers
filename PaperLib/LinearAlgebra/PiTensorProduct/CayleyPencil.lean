module

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cayley's $2 \times 2 \times 2$ Hyperdeterminant Pencil and Smooth Summand Recovery

This module develops coordinate multilinear dual contractions, Cayley's $2 \times 2 \times 2$
hyperdeterminant quadratic pencil, its alternating bilinear discriminant factorization, and smooth
rational-and-square-root summand recovery for higher-order rank-two coordinate tensors:

1. Coordinate multilinear dual contractions `PiTensorProduct.coordDualEval` together with
   single-slot, two-slot, and three-slot specializations `PiTensorProduct.slotProjEval`,
   `PiTensorProduct.twoSlotProjEval`, and `PiTensorProduct.cayleyDual`, their exact evaluation on
   `PiTensorProduct.coordSegreMap`, and their $C^\infty$ smoothness.
2. Cayley's $2 \times 2 \times 2$ quadratic pencil coefficients `PiTensorProduct.cayleyQuadA`,
   `PiTensorProduct.cayleyQuadB`, `PiTensorProduct.cayleyQuadC`, discriminant
   `PiTensorProduct.cayleyDisc`, and alternating branch bilinear form
   `PiTensorProduct.cayleyBranchBilin`, satisfying skew-symmetry
   (`PiTensorProduct.cayleyBranchBilin_swap`) and the discriminant square identity
   $\Delta(P(x) + P(y)) = B(P(x), P(y))^2$ (`PiTensorProduct.cayleyDisc_add_coordSegreMap`).
3. Signed square-root decoupling roots (`PiTensorProduct.cayleyQuadSqrt`,
   `PiTensorProduct.cayleyRootLeft`, `PiTensorProduct.cayleyRootRight`,
   `PiTensorProduct.cayleyRootSlotOne`), slice contractions (`PiTensorProduct.cayleySliceVX`,
   `PiTensorProduct.cayleySliceWX`, `PiTensorProduct.cayleyNormZX`), recovered rank-one summands
   `PiTensorProduct.cayleyRecLeft` and `PiTensorProduct.cayleyRecRight`, the open domain
   `PiTensorProduct.cayleyValidSet` (`PiTensorProduct.isOpen_cayleyValidSet`), $C^\infty$
   smoothness on `cayleyValidSet` (`PiTensorProduct.contDiffOn_cayleyRecLeft`,
   `PiTensorProduct.contDiffOn_cayleyRecRight`), exact summand recovery
   (`PiTensorProduct.cayleyRecover_coordSegreMap`), and basepoint validity at biorthogonal anchors
   (`PiTensorProduct.cayleyBasepoint_valid`).

## Main declarations

* `PiTensorProduct.coordDualEval`, `PiTensorProduct.slotProjEval`,
  `PiTensorProduct.twoSlotProjEval`, `PiTensorProduct.cayleyDual`: coordinate multilinear dual
  contractions and their single-slot, two-slot, and three-slot specializations.
* `PiTensorProduct.cayleyQuadA`, `PiTensorProduct.cayleyQuadB`, `PiTensorProduct.cayleyQuadC`,
  `PiTensorProduct.cayleyDisc`, `PiTensorProduct.cayleyBranchBilin`,
  `PiTensorProduct.cayleyBranchBilin_swap`, `PiTensorProduct.cayleyDisc_add_coordSegreMap`:
  Cayley's $2 \times 2 \times 2$ pencil coefficients, discriminant, and alternating bilinear square
  factorization.
* `PiTensorProduct.cayleyQuadSqrt`, `PiTensorProduct.cayleyRootLeft`,
  `PiTensorProduct.cayleyRootRight`, `PiTensorProduct.cayleyNumX1`, `PiTensorProduct.cayleyDenX1`,
  `PiTensorProduct.cayleyRootSlotOne`, `PiTensorProduct.cayleySliceVX`,
  `PiTensorProduct.cayleySliceWX`, `PiTensorProduct.cayleyNormZX`: signed quadratic roots and
  decoupled slice contractions.
* `PiTensorProduct.cayleyRecLeft`, `PiTensorProduct.cayleyRecRight`,
  `PiTensorProduct.cayleyValidSet`, `PiTensorProduct.isOpen_cayleyValidSet`,
  `PiTensorProduct.contDiffOn_cayleyRecLeft`, `PiTensorProduct.contDiffOn_cayleyRecRight`,
  `PiTensorProduct.cayleyRecover_coordSegreMap`, `PiTensorProduct.cayleyBasepoint_valid`,
  `PiTensorProduct.exists_nontrivial_cayleyValidSet`: smooth summand recovery maps, open validity
  locus, exact algebraic recovery, basepoint regularity, and nontriviality witness.
-/

@[expose] public section

open Set
open scoped ContDiff ENNReal Topology

namespace PiTensorProduct

/-! ### Algebraic identities for Cayley's $2 \times 2 \times 2$ pencil -/

section CayleyAlgebraicIdentities

private lemma cayley_quad_qA (a0 b0 a1 b1 a2 c0 d0 c1 d1 c2 : ℝ) :
    (a0 * (a1 * a2) + c0 * (c1 * c2)) * (b0 * (b1 * a2) + d0 * (d1 * c2)) -
      (a0 * (b1 * a2) + c0 * (d1 * c2)) * (b0 * (a1 * a2) + d0 * (c1 * c2)) =
    a2 * c2 * ((a0 * d0 - b0 * c0) * (a1 * d1 - b1 * c1)) := by ring

private lemma cayley_quad_qB (a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2 d2 : ℝ) :
    (a0 * (a1 * a2) + c0 * (c1 * c2)) * (b0 * (b1 * b2) + d0 * (d1 * d2)) +
      (a0 * (a1 * b2) + c0 * (c1 * d2)) * (b0 * (b1 * a2) + d0 * (d1 * c2)) -
      (a0 * (b1 * a2) + c0 * (d1 * c2)) * (b0 * (a1 * b2) + d0 * (c1 * d2)) -
      (a0 * (b1 * b2) + c0 * (d1 * d2)) * (b0 * (a1 * a2) + d0 * (c1 * c2)) =
    (a2 * d2 + b2 * c2) * ((a0 * d0 - b0 * c0) * (a1 * d1 - b1 * c1)) := by ring

private lemma cayley_quad_qC (a0 b0 a1 b1 b2 c0 d0 c1 d1 d2 : ℝ) :
    (a0 * (a1 * b2) + c0 * (c1 * d2)) * (b0 * (b1 * b2) + d0 * (d1 * d2)) -
      (a0 * (b1 * b2) + c0 * (d1 * d2)) * (b0 * (a1 * b2) + d0 * (c1 * d2)) =
    b2 * d2 * ((a0 * d0 - b0 * c0) * (a1 * d1 - b1 * c1)) := by ring

private lemma cayley_branch_bilin (a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2 d2 : ℝ) :
    (a0 * (a1 * a2)) * (d0 * (d1 * d2)) - (a0 * (a1 * b2)) * (d0 * (d1 * c2)) -
      (a0 * (b1 * a2)) * (d0 * (c1 * d2)) + (a0 * (b1 * b2)) * (d0 * (c1 * c2)) -
      (b0 * (a1 * a2)) * (c0 * (d1 * d2)) + (b0 * (a1 * b2)) * (c0 * (d1 * c2)) +
      (b0 * (b1 * a2)) * (c0 * (c1 * d2)) - (b0 * (b1 * b2)) * (c0 * (c1 * c2)) =
    (a2 * d2 - b2 * c2) * ((a0 * d0 - b0 * c0) * (a1 * d1 - b1 * c1)) := by ring

private lemma cayley_quad_disc {a2 b2 c2 d2 D01 qA qB qC : ℝ}
    (hqA : qA = a2 * c2 * D01)
    (hqB : qB = (a2 * d2 + b2 * c2) * D01)
    (hqC : qC = b2 * d2 * D01) :
    qB ^ 2 - 4 * qA * qC = ((a2 * d2 - b2 * c2) * D01) ^ 2 := by
  rw [hqA, hqB, hqC]; ring

private lemma cayley_decouple_left {a2 b2 c2 d2 D01 qA qB qS : ℝ}
    (hqA : qA = a2 * c2 * D01)
    (hqB : qB = (a2 * d2 + b2 * c2) * D01)
    (hqS : qS = (a2 * d2 - b2 * c2) * D01)
    (hden : qB + qS ≠ 0) :
    c2 + (-2 * qA / (qB + qS)) * d2 = 0 := by
  have hsum : qB + qS = 2 * a2 * d2 * D01 := by rw [hqB, hqS]; ring
  have ha2 : a2 ≠ 0 := fun h0 ↦ hden (by rw [hsum, h0]; ring)
  have hd2 : d2 ≠ 0 := fun h0 ↦ hden (by rw [hsum, h0]; ring)
  have hD01 : D01 ≠ 0 := fun h0 ↦ hden (by rw [hsum, h0]; ring)
  rw [hqA, hsum]; field_simp; ring

private lemma cayley_decouple_right {a2 b2 c2 d2 D01 qB qC qS : ℝ}
    (hqB : qB = (a2 * d2 + b2 * c2) * D01)
    (hqC : qC = b2 * d2 * D01)
    (hqS : qS = (a2 * d2 - b2 * c2) * D01)
    (hden : qB + qS ≠ 0) :
    (-2 * qC / (qB + qS)) * a2 + b2 = 0 := by
  have hsum : qB + qS = 2 * a2 * d2 * D01 := by rw [hqB, hqS]; ring
  have ha2 : a2 ≠ 0 := fun h0 ↦ hden (by rw [hsum, h0]; ring)
  have hd2 : d2 ≠ 0 := fun h0 ↦ hden (by rw [hsum, h0]; ring)
  have hD01 : D01 ≠ 0 := fun h0 ↦ hden (by rw [hsum, h0]; ring)
  rw [hqC, hsum]; field_simp; ring

private lemma sqrt_sq_eq_of_sgn_mul_pos {x sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hpos : 0 < sgn * x) :
    sgn * √(x ^ 2) = x := by
  rw [Real.sqrt_sq_eq_abs]
  rcases hsgn with rfl | rfl
  · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
  · have hx_neg : x < 0 := by linarith
    rw [abs_of_neg hx_neg]; ring

end CayleyAlgebraicIdentities

/-! ### Coordinate multilinear dual contractions and single/two/three-slot specializations -/

section CayleyDualContractions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
/-- Coordinate multilinear dual contraction $\langle \bigotimes_i \psi_i, T \rangle$ on
`(∀ i, κ i) → ℝ`. -/
def coordDualEval (ψ : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ) : ((∀ i, κ i) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ p : ∀ i, κ i, (∏ i : ι, ψ i (Pi.single (p i) (1 : ℝ))) • LinearMap.proj p

/-- Application formula for `PiTensorProduct.coordDualEval`. -/
@[simp, grind =]
theorem coordDualEval_apply (ψ : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ) (T : (∀ i, κ i) → ℝ) :
    coordDualEval ψ T = ∑ p : ∀ i, κ i, (∏ i : ι, ψ i (Pi.single (p i) (1 : ℝ))) * T p := by
  simp [coordDualEval]

/-- Unfolding definition of `PiTensorProduct.coordDualEval`. -/
theorem coordDualEval_def (ψ : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ) :
    coordDualEval ψ =
      ∑ p : ∀ i, κ i, (∏ i : ι, ψ i (Pi.single (p i) (1 : ℝ))) • LinearMap.proj p := rfl

/-- Evaluation of `PiTensorProduct.coordDualEval` on `PiTensorProduct.coordSegreMap`. -/
theorem coordDualEval_coordSegreMap (ψ : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ) (z : ∀ i, κ i → ℝ) :
    coordDualEval ψ (coordSegreMap ℝ κ z) = ∏ i, ψ i (z i) := by
  simp only [coordDualEval_apply, coordSegreMap_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i c ↦ ψ i (Pi.single c (1 : ℝ)) * z i c)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hz_eq : z i = ∑ c : κ i, z i c • Pi.single c (1 : ℝ) := by
    ext c'; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hz_eq, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Smoothness ($C^\infty$) of `PiTensorProduct.coordDualEval`. -/
theorem contDiff_coordDualEval (ψ : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun T : (∀ i, κ i) → ℝ ↦ coordDualEval ψ T) :=
  (LinearMap.toContinuousLinearMap (coordDualEval ψ)).contDiff

/-- Single-slot coordinate contraction placing `ψ` at slot `j` and point evaluation `p i` at all
other slots. -/
def slotProjEval (j : ι) (ψ : (κ j → ℝ) →ₗ[ℝ] ℝ) (p : ∀ i, κ i) : ((∀ i, κ i) → ℝ) →ₗ[ℝ] ℝ :=
  coordDualEval (Function.update (fun i ↦ LinearMap.proj (p i)) j ψ)

/-- Application formula for `PiTensorProduct.slotProjEval`. -/
@[simp, grind =]
theorem slotProjEval_apply (j : ι) (ψ : (κ j → ℝ) →ₗ[ℝ] ℝ) (p : ∀ i, κ i) (T : (∀ i, κ i) → ℝ) :
    slotProjEval j ψ p T = coordDualEval (Function.update (fun i ↦ LinearMap.proj (p i)) j ψ) T :=
  rfl

/-- Unfolding definition of `PiTensorProduct.slotProjEval`. -/
theorem slotProjEval_def (j : ι) (ψ : (κ j → ℝ) →ₗ[ℝ] ℝ) (p : ∀ i, κ i) :
    slotProjEval j ψ p = coordDualEval (Function.update (fun i ↦ LinearMap.proj (p i)) j ψ) := rfl

/-- Evaluation of `PiTensorProduct.slotProjEval` on `PiTensorProduct.coordSegreMap`. -/
theorem slotProjEval_coordSegreMap (j : ι) (ψ : (κ j → ℝ) →ₗ[ℝ] ℝ) (p : ∀ i, κ i)
    (z : ∀ i, κ i → ℝ) :
    slotProjEval j ψ p (coordSegreMap ℝ κ z) =
      ψ (z j) * ∏ i ∈ Finset.univ.erase j, z i (p i) := by
  rw [slotProjEval_def, coordDualEval_coordSegreMap,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]; rfl

/-- Smoothness ($C^\infty$) of `PiTensorProduct.slotProjEval`. -/
theorem contDiff_slotProjEval (j : ι) (ψ : (κ j → ℝ) →ₗ[ℝ] ℝ) (p : ∀ i, κ i) :
    ContDiff ℝ ∞ (fun T : (∀ i, κ i) → ℝ ↦ slotProjEval j ψ p T) :=
  contDiff_coordDualEval (κ := κ) _

/-- Two-slot coordinate contraction placing `ψ₁, ψ₂` at slots `i₁, i₂` and point evaluation `p i`
at all other slots. -/
def twoSlotProjEval (i₁ i₂ : ι) (ψ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (ψ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
    (p : ∀ i, κ i) : ((∀ i, κ i) → ℝ) →ₗ[ℝ] ℝ :=
  coordDualEval (Function.update (Function.update (fun i ↦ LinearMap.proj (p i)) i₁ ψ₁) i₂ ψ₂)

/-- Application formula for `PiTensorProduct.twoSlotProjEval`. -/
@[simp, grind =]
theorem twoSlotProjEval_apply (i₁ i₂ : ι) (ψ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (ψ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
    (p : ∀ i, κ i) (T : (∀ i, κ i) → ℝ) :
    twoSlotProjEval i₁ i₂ ψ₁ ψ₂ p T =
      coordDualEval
        (Function.update (Function.update (fun i ↦ LinearMap.proj (p i)) i₁ ψ₁) i₂ ψ₂) T := rfl

/-- Unfolding definition of `PiTensorProduct.twoSlotProjEval`. -/
theorem twoSlotProjEval_def (i₁ i₂ : ι) (ψ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (ψ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
    (p : ∀ i, κ i) :
    twoSlotProjEval i₁ i₂ ψ₁ ψ₂ p =
      coordDualEval
        (Function.update (Function.update (fun i ↦ LinearMap.proj (p i)) i₁ ψ₁) i₂ ψ₂) := rfl

/-- Evaluation of `PiTensorProduct.twoSlotProjEval` on `PiTensorProduct.coordSegreMap` for
`i₁ ≠ i₂`. -/
theorem twoSlotProjEval_coordSegreMap {i₁ i₂ : ι} (h12 : i₁ ≠ i₂)
    (ψ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (ψ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ) (p : ∀ i, κ i)
    (z : ∀ i, κ i → ℝ) :
    twoSlotProjEval i₁ i₂ ψ₁ ψ₂ p (coordSegreMap ℝ κ z) =
      ψ₂ (z i₂) * (ψ₁ (z i₁) * ∏ i ∈ (Finset.univ.erase i₂).erase i₁, z i (p i)) := by
  rw [twoSlotProjEval_def, coordDualEval_coordSegreMap,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₂), Function.update_self,
    ← Finset.mul_prod_erase (Finset.univ.erase i₂) _
      (Finset.mem_erase.mpr ⟨h12, Finset.mem_univ i₁⟩),
    Function.update_of_ne h12, Function.update_self]
  congr 2
  exact Finset.prod_congr rfl fun i hi ↦ by
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [Function.update_of_ne hi2, Function.update_of_ne hi1]; rfl

/-- Smoothness ($C^\infty$) of `PiTensorProduct.twoSlotProjEval`. -/
theorem contDiff_twoSlotProjEval (i₁ i₂ : ι) (ψ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ)
    (ψ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ) (p : ∀ i, κ i) :
    ContDiff ℝ ∞ (fun T : (∀ i, κ i) → ℝ ↦ twoSlotProjEval i₁ i₂ ψ₁ ψ₂ p T) :=
  contDiff_coordDualEval (κ := κ) _

/-- Three-slot coordinate contraction placing `φ₀, φ₁, φ₂` at slots `i₀, i₁, i₂` and `fn i` at all
remaining slots. -/
def cayleyDual {i₀ i₁ i₂ : ι} (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
    (φ₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (φ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (φ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ) :
    ((∀ i, κ i) → ℝ) →ₗ[ℝ] ℝ :=
  coordDualEval fun i ↦
    if h_0 : i = i₀ then h_0 ▸ φ₀
    else if h_1 : i = i₁ then h_1 ▸ φ₁
    else if h_2 : i = i₂ then h_2 ▸ φ₂
    else fn i

/-- Application formula for `PiTensorProduct.cayleyDual`. -/
@[simp, grind =]
theorem cayleyDual_apply {i₀ i₁ i₂ : ι} (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
    (φ₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (φ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (φ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
    (T : (∀ i, κ i) → ℝ) :
    cayleyDual fn φ₀ φ₁ φ₂ T =
      coordDualEval (fun i ↦
        if h_0 : i = i₀ then h_0 ▸ φ₀
        else if h_1 : i = i₁ then h_1 ▸ φ₁
        else if h_2 : i = i₂ then h_2 ▸ φ₂
        else fn i) T := rfl

/-- Unfolding definition of `PiTensorProduct.cayleyDual`. -/
theorem cayleyDual_def {i₀ i₁ i₂ : ι} (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
    (φ₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (φ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (φ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ) :
    cayleyDual fn φ₀ φ₁ φ₂ =
      coordDualEval fun i ↦
        if h_0 : i = i₀ then h_0 ▸ φ₀
        else if h_1 : i = i₁ then h_1 ▸ φ₁
        else if h_2 : i = i₂ then h_2 ▸ φ₂
        else fn i := rfl

/-- Evaluation of `PiTensorProduct.cayleyDual` on `PiTensorProduct.coordSegreMap` for pairwise
distinct slots `i₀, i₁, i₂`. -/
theorem cayleyDual_coordSegreMap {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
    (φ₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (φ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (φ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
    (z : ∀ i, κ i → ℝ) :
    cayleyDual fn φ₀ φ₁ φ₂ (coordSegreMap ℝ κ z) =
      φ₀ (z i₀) * (φ₁ (z i₁) * (φ₂ (z i₂) *
        ∏ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, fn i (z i))) := by
  rw [cayleyDual_def, coordDualEval_coordSegreMap,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
      (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
    ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase i₁) _
      (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i₂⟩⟩)]
  simp only [↓reduceDIte, h01.symm, h02.symm, h12.symm]
  congr 3
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
  have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
  simp [hi0, hi1, hi2]

/-- Smoothness ($C^\infty$) of `PiTensorProduct.cayleyDual`. -/
theorem contDiff_cayleyDual {i₀ i₁ i₂ : ι} (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
    (φ₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (φ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (φ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun T : (∀ i, κ i) → ℝ ↦ cayleyDual fn φ₀ φ₁ φ₂ T) :=
  contDiff_coordDualEval (κ := κ) _

end CayleyDualContractions

/-! ### Cayley's $2 \times 2 \times 2$ pencil, discriminant factorization, and summand recovery -/

section CayleyPencilAndRecovery

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {i₀ i₁ i₂ : ι} (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
  (α₀ β₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (α₁ β₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (α₂ β₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
/-- Leading quadratic coefficient $q_A(T) = m_{000}(T) m_{110}(T) - m_{010}(T) m_{100}(T)$ of
Cayley's $2 \times 2 \times 2$ hyperdeterminant pencil. -/
def cayleyQuadA (T : (∀ i, κ i) → ℝ) : ℝ :=
  cayleyDual fn α₀ α₁ α₂ T * cayleyDual fn β₀ β₁ α₂ T -
    cayleyDual fn α₀ β₁ α₂ T * cayleyDual fn β₀ α₁ α₂ T

/-- Unfolding definition of `PiTensorProduct.cayleyQuadA`. -/
theorem cayleyQuadA_def (T : (∀ i, κ i) → ℝ) :
    cayleyQuadA fn α₀ β₀ α₁ β₁ α₂ T =
      cayleyDual fn α₀ α₁ α₂ T * cayleyDual fn β₀ β₁ α₂ T -
        cayleyDual fn α₀ β₁ α₂ T * cayleyDual fn β₀ α₁ α₂ T := rfl

/-- Linear coefficient $q_B(T) = m_{000} m_{111} + m_{001} m_{110} - m_{010} m_{101} -
m_{011} m_{100}$ of Cayley's $2 \times 2 \times 2$ hyperdeterminant pencil. -/
def cayleyQuadB (T : (∀ i, κ i) → ℝ) : ℝ :=
  cayleyDual fn α₀ α₁ α₂ T * cayleyDual fn β₀ β₁ β₂ T +
    cayleyDual fn α₀ α₁ β₂ T * cayleyDual fn β₀ β₁ α₂ T -
    cayleyDual fn α₀ β₁ α₂ T * cayleyDual fn β₀ α₁ β₂ T -
    cayleyDual fn α₀ β₁ β₂ T * cayleyDual fn β₀ α₁ α₂ T

/-- Unfolding definition of `PiTensorProduct.cayleyQuadB`. -/
theorem cayleyQuadB_def (T : (∀ i, κ i) → ℝ) :
    cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T =
      cayleyDual fn α₀ α₁ α₂ T * cayleyDual fn β₀ β₁ β₂ T +
        cayleyDual fn α₀ α₁ β₂ T * cayleyDual fn β₀ β₁ α₂ T -
        cayleyDual fn α₀ β₁ α₂ T * cayleyDual fn β₀ α₁ β₂ T -
        cayleyDual fn α₀ β₁ β₂ T * cayleyDual fn β₀ α₁ α₂ T := rfl

/-- Constant coefficient $q_C(T) = m_{001}(T) m_{111}(T) - m_{011}(T) m_{101}(T)$ of Cayley's
$2 \times 2 \times 2$ hyperdeterminant pencil. -/
def cayleyQuadC (T : (∀ i, κ i) → ℝ) : ℝ :=
  cayleyDual fn α₀ α₁ β₂ T * cayleyDual fn β₀ β₁ β₂ T -
    cayleyDual fn α₀ β₁ β₂ T * cayleyDual fn β₀ α₁ β₂ T

/-- Unfolding definition of `PiTensorProduct.cayleyQuadC`. -/
theorem cayleyQuadC_def (T : (∀ i, κ i) → ℝ) :
    cayleyQuadC fn α₀ β₀ α₁ β₁ β₂ T =
      cayleyDual fn α₀ α₁ β₂ T * cayleyDual fn β₀ β₁ β₂ T -
        cayleyDual fn α₀ β₁ β₂ T * cayleyDual fn β₀ α₁ β₂ T := rfl

/-- Cayley's $2 \times 2 \times 2$ hyperdeterminant discriminant
$\Delta(T) = q_B(T)^2 - 4 q_A(T) q_C(T)$. -/
def cayleyDisc (T : (∀ i, κ i) → ℝ) : ℝ :=
  cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T ^ 2 -
    4 * cayleyQuadA fn α₀ β₀ α₁ β₁ α₂ T * cayleyQuadC fn α₀ β₀ α₁ β₁ β₂ T

/-- Unfolding definition of `PiTensorProduct.cayleyDisc`. -/
theorem cayleyDisc_def (T : (∀ i, κ i) → ℝ) :
    cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂ T =
      cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T ^ 2 -
        4 * cayleyQuadA fn α₀ β₀ α₁ β₁ α₂ T * cayleyQuadC fn α₀ β₀ α₁ β₁ β₂ T := rfl

/-- Alternating branch bilinear form $B(X, Y)$ whose square equals `cayleyDisc` on rank-two sums
`P(x) + P(y)`. -/
def cayleyBranchBilin (X Y : (∀ i, κ i) → ℝ) : ℝ :=
  cayleyDual fn α₀ α₁ α₂ X * cayleyDual fn β₀ β₁ β₂ Y -
    cayleyDual fn α₀ α₁ β₂ X * cayleyDual fn β₀ β₁ α₂ Y -
    cayleyDual fn α₀ β₁ α₂ X * cayleyDual fn β₀ α₁ β₂ Y +
    cayleyDual fn α₀ β₁ β₂ X * cayleyDual fn β₀ α₁ α₂ Y -
    cayleyDual fn β₀ α₁ α₂ X * cayleyDual fn α₀ β₁ β₂ Y +
    cayleyDual fn β₀ α₁ β₂ X * cayleyDual fn α₀ β₁ α₂ Y +
    cayleyDual fn β₀ β₁ α₂ X * cayleyDual fn α₀ α₁ β₂ Y -
    cayleyDual fn β₀ β₁ β₂ X * cayleyDual fn α₀ α₁ α₂ Y

/-- Unfolding definition of `PiTensorProduct.cayleyBranchBilin`. -/
theorem cayleyBranchBilin_def (X Y : (∀ i, κ i) → ℝ) :
    cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ X Y =
      cayleyDual fn α₀ α₁ α₂ X * cayleyDual fn β₀ β₁ β₂ Y -
        cayleyDual fn α₀ α₁ β₂ X * cayleyDual fn β₀ β₁ α₂ Y -
        cayleyDual fn α₀ β₁ α₂ X * cayleyDual fn β₀ α₁ β₂ Y +
        cayleyDual fn α₀ β₁ β₂ X * cayleyDual fn β₀ α₁ α₂ Y -
        cayleyDual fn β₀ α₁ α₂ X * cayleyDual fn α₀ β₁ β₂ Y +
        cayleyDual fn β₀ α₁ β₂ X * cayleyDual fn α₀ β₁ α₂ Y +
        cayleyDual fn β₀ β₁ α₂ X * cayleyDual fn α₀ α₁ β₂ Y -
        cayleyDual fn β₀ β₁ β₂ X * cayleyDual fn α₀ α₁ α₂ Y := rfl

/-- Smoothness ($C^\infty$) of `PiTensorProduct.cayleyQuadA`. -/
theorem contDiff_cayleyQuadA : ContDiff ℝ ∞ (cayleyQuadA fn α₀ β₀ α₁ β₁ α₂) :=
  ((contDiff_cayleyDual _ _ _ _).mul (contDiff_cayleyDual _ _ _ _)).sub
    ((contDiff_cayleyDual _ _ _ _).mul (contDiff_cayleyDual _ _ _ _))

/-- Smoothness ($C^\infty$) of `PiTensorProduct.cayleyQuadB`. -/
theorem contDiff_cayleyQuadB : ContDiff ℝ ∞ (cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂) :=
  ((((contDiff_cayleyDual _ _ _ _).mul (contDiff_cayleyDual _ _ _ _)).add
    ((contDiff_cayleyDual _ _ _ _).mul (contDiff_cayleyDual _ _ _ _))).sub
    ((contDiff_cayleyDual _ _ _ _).mul (contDiff_cayleyDual _ _ _ _))).sub
    ((contDiff_cayleyDual _ _ _ _).mul (contDiff_cayleyDual _ _ _ _))

/-- Smoothness ($C^\infty$) of `PiTensorProduct.cayleyQuadC`. -/
theorem contDiff_cayleyQuadC : ContDiff ℝ ∞ (cayleyQuadC fn α₀ β₀ α₁ β₁ β₂) :=
  ((contDiff_cayleyDual _ _ _ _).mul (contDiff_cayleyDual _ _ _ _)).sub
    ((contDiff_cayleyDual _ _ _ _).mul (contDiff_cayleyDual _ _ _ _))

/-- Smoothness ($C^\infty$) of `PiTensorProduct.cayleyDisc`. -/
theorem contDiff_cayleyDisc : ContDiff ℝ ∞ (cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂) :=
  ((contDiff_cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂).pow 2).sub
    ((contDiff_const.mul (contDiff_cayleyQuadA fn α₀ β₀ α₁ β₁ α₂)).mul
      (contDiff_cayleyQuadC fn α₀ β₀ α₁ β₁ β₂))

/-- Domain-restricted smoothness ($C^\infty$) of `cayleyBranchBilin` composed with `ContDiffOn`
maps. -/
theorem contDiffOn_cayleyBranchBilin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ((∀ i, κ i) → ℝ)} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x ↦ cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ (f x) (g x)) s := by
  have hmL : ∀ (φ₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (φ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (φ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ),
      ContDiffOn ℝ ∞ (fun x ↦ cayleyDual fn φ₀ φ₁ φ₂ (f x)) s :=
    fun φ₀ φ₁ φ₂ ↦ (contDiff_cayleyDual fn φ₀ φ₁ φ₂).comp_contDiffOn hf
  have hmR : ∀ (φ₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (φ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (φ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ),
      ContDiffOn ℝ ∞ (fun x ↦ cayleyDual fn φ₀ φ₁ φ₂ (g x)) s :=
    fun φ₀ φ₁ φ₂ ↦ (contDiff_cayleyDual fn φ₀ φ₁ φ₂).comp_contDiffOn hg
  dsimp only [cayleyBranchBilin]
  exact ((((((((hmL _ _ _).mul (hmR _ _ _)).sub ((hmL _ _ _).mul (hmR _ _ _))).sub
    ((hmL _ _ _).mul (hmR _ _ _))).add ((hmL _ _ _).mul (hmR _ _ _))).sub
    ((hmL _ _ _).mul (hmR _ _ _))).add ((hmL _ _ _).mul (hmR _ _ _))).add
    ((hmL _ _ _).mul (hmR _ _ _))).sub ((hmL _ _ _).mul (hmR _ _ _))

/-- Smoothness ($C^\infty$) of `cayleyBranchBilin` composed with smooth maps. -/
theorem contDiff_cayleyBranchBilin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ((∀ i, κ i) → ℝ)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ (f x) (g x)) :=
  contDiffOn_univ.mp
    (contDiffOn_cayleyBranchBilin_comp fn α₀ β₀ α₁ β₁ α₂ β₂ hf.contDiffOn hg.contDiffOn)

/-- Smoothness ($C^\infty$) of `PiTensorProduct.cayleyBranchBilin` on the product space. -/
theorem contDiff_cayleyBranchBilin :
    ContDiff ℝ ∞ (fun p : ((∀ i, κ i) → ℝ) × ((∀ i, κ i) → ℝ) ↦
      cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ p.1 p.2) :=
  contDiff_cayleyBranchBilin_comp fn α₀ β₀ α₁ β₁ α₂ β₂ contDiff_fst contDiff_snd

/-- Continuity of `cayleyBranchBilin` composed with `ContinuousOn` maps. -/
theorem continuousOn_cayleyBranchBilin_comp {α : Type*} [TopologicalSpace α]
    {f g : α → ((∀ i, κ i) → ℝ)} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ (f x) (g x)) s := by
  have hm : ∀ (φ₀ ψ₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (φ₁ ψ₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ)
      (φ₂ ψ₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ),
      ContinuousOn (fun x ↦ cayleyDual fn φ₀ φ₁ φ₂ (f x) * cayleyDual fn ψ₀ ψ₁ ψ₂ (g x)) s :=
    fun _ _ _ _ _ _ ↦ ((contDiff_cayleyDual _ _ _ _).continuous.comp_continuousOn hf).mul
      ((contDiff_cayleyDual _ _ _ _).continuous.comp_continuousOn hg)
  dsimp only [cayleyBranchBilin]
  exact (((((((hm _ _ _ _ _ _).sub (hm _ _ _ _ _ _)).sub (hm _ _ _ _ _ _)).add
    (hm _ _ _ _ _ _)).sub (hm _ _ _ _ _ _)).add (hm _ _ _ _ _ _)).add
    (hm _ _ _ _ _ _)).sub (hm _ _ _ _ _ _)

/-- Skew-symmetry $B(Y, X) = -B(X, Y)$ of `PiTensorProduct.cayleyBranchBilin`. -/
theorem cayleyBranchBilin_swap (X Y : (∀ i, κ i) → ℝ) :
    cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ Y X =
      -cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ X Y := by
  dsimp only [cayleyBranchBilin]; ring

private lemma cayley_pencil_eval_add_coordSegreMap
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x y : ∀ i, κ i → ℝ) :
    let Cx := ∏ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, fn i (x i)
    let Cy := ∏ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, fn i (y i)
    let a2x := α₂ (x i₂) * Cx
    let b2x := β₂ (x i₂) * Cx
    let c2y := α₂ (y i₂) * Cy
    let d2y := β₂ (y i₂) * Cy
    let D01 := (α₀ (x i₀) * β₀ (y i₀) - β₀ (x i₀) * α₀ (y i₀)) *
      (α₁ (x i₁) * β₁ (y i₁) - β₁ (x i₁) * α₁ (y i₁))
    let X := coordSegreMap ℝ κ x
    let Y := coordSegreMap ℝ κ y
    cayleyQuadA fn α₀ β₀ α₁ β₁ α₂ (X + Y) = a2x * c2y * D01 ∧
      cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ (X + Y) = (a2x * d2y + b2x * c2y) * D01 ∧
      cayleyQuadC fn α₀ β₀ α₁ β₁ β₂ (X + Y) = b2x * d2y * D01 ∧
      cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ X Y = (a2x * d2y - b2x * c2y) * D01 := by
  intro Cx Cy a2x b2x c2y d2y D01 X Y
  have hm : ∀ φ₀ φ₁ φ₂, cayleyDual fn φ₀ φ₁ φ₂ (X + Y) =
      φ₀ (x i₀) * (φ₁ (x i₁) * (φ₂ (x i₂) * Cx)) +
        φ₀ (y i₀) * (φ₁ (y i₁) * (φ₂ (y i₂) * Cy)) := fun φ₀ φ₁ φ₂ ↦ by
    rw [map_add, cayleyDual_coordSegreMap h01 h02 h12, cayleyDual_coordSegreMap h01 h02 h12]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [cayleyQuadA]; rw [hm, hm, hm, hm]
    exact cayley_quad_qA _ _ _ _ a2x _ _ _ _ c2y
  · dsimp only [cayleyQuadB]; rw [hm, hm, hm, hm, hm, hm, hm, hm]
    exact cayley_quad_qB _ _ _ _ a2x b2x _ _ _ _ c2y d2y
  · dsimp only [cayleyQuadC]; rw [hm, hm, hm, hm]
    exact cayley_quad_qC _ _ _ _ b2x _ _ _ _ d2y
  · dsimp only [cayleyBranchBilin]
    simp only [X, Y, cayleyDual_coordSegreMap h01 h02 h12]
    exact cayley_branch_bilin _ _ _ _ a2x b2x _ _ _ _ c2y d2y

/-- Discriminant factorization $\Delta(P(x) + P(y)) = B(P(x), P(y))^2$ on sums of two pure
coordinate tensors when `i₀, i₁, i₂` are pairwise distinct. -/
theorem cayleyDisc_add_coordSegreMap (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x y : ∀ i, κ i → ℝ) :
    cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂ (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y) =
      (cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂
        (coordSegreMap ℝ κ x) (coordSegreMap ℝ κ y)) ^ 2 := by
  obtain ⟨hqA_eq, hqB_eq, hqC_eq, hbr_eq⟩ :=
    cayley_pencil_eval_add_coordSegreMap fn α₀ β₀ α₁ β₁ α₂ β₂ h01 h02 h12 x y
  rw [cayleyDisc_def, hbr_eq]
  exact cayley_quad_disc hqA_eq hqB_eq hqC_eq

/-- Signed square root $q_S(T) = \sigma_0 \sqrt{\Delta(T)}$ of Cayley's discriminant. -/
noncomputable def cayleyQuadSqrt (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) : ℝ :=
  sgn₀ * √(cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂ T)

/-- Unfolding definition of `PiTensorProduct.cayleyQuadSqrt`. -/
theorem cayleyQuadSqrt_def (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T = sgn₀ * √(cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂ T) := rfl

/-- Left decoupling root $t_X(T) = -2 q_A(T) / (q_B(T) + q_S(T))$ annihilating $y_{i_2}$. -/
noncomputable def cayleyRootLeft (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) : ℝ :=
  -2 * cayleyQuadA fn α₀ β₀ α₁ β₁ α₂ T /
    (cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T + cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T)

/-- Unfolding definition of `PiTensorProduct.cayleyRootLeft`. -/
theorem cayleyRootLeft_def (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T =
      -2 * cayleyQuadA fn α₀ β₀ α₁ β₁ α₂ T /
        (cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T + cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T) := rfl

/-- Right decoupling root $s_Y(T) = -2 q_C(T) / (q_B(T) + q_S(T))$ annihilating $x_{i_2}$. -/
noncomputable def cayleyRootRight (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) : ℝ :=
  -2 * cayleyQuadC fn α₀ β₀ α₁ β₁ β₂ T /
    (cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T + cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T)

/-- Unfolding definition of `PiTensorProduct.cayleyRootRight`. -/
theorem cayleyRootRight_def (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyRootRight fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T =
      -2 * cayleyQuadC fn α₀ β₀ α₁ β₁ β₂ T /
        (cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T + cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T) := rfl

/-- Slot-`i₁` denominator contraction $N_{X,1}(T)$ at anchor `b` after annihilating $P(x)$ at
slot `i₂`. -/
noncomputable def cayleyNumX1 (b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) : ℝ :=
  cayleyRootRight fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * twoSlotProjEval i₁ i₂ β₁ α₂ b T +
    twoSlotProjEval i₁ i₂ β₁ β₂ b T

/-- Unfolding definition of `PiTensorProduct.cayleyNumX1`. -/
theorem cayleyNumX1_def (b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T =
      cayleyRootRight fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * twoSlotProjEval i₁ i₂ β₁ α₂ b T +
        twoSlotProjEval i₁ i₂ β₁ β₂ b T := rfl

/-- Slot-`i₁` numerator contraction $D_{X,1}(T)$ at anchor `b` after annihilating $P(x)$ at
slot `i₂`. -/
noncomputable def cayleyDenX1 (b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) : ℝ :=
  cayleyRootRight fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * twoSlotProjEval i₁ i₂ α₁ α₂ b T +
    twoSlotProjEval i₁ i₂ α₁ β₂ b T

/-- Unfolding definition of `PiTensorProduct.cayleyDenX1`. -/
theorem cayleyDenX1_def (b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyDenX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T =
      cayleyRootRight fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * twoSlotProjEval i₁ i₂ α₁ α₂ b T +
        twoSlotProjEval i₁ i₂ α₁ β₂ b T := rfl

/-- Slot-`i₁` decoupling ratio $t_{X,1}(T) = -D_{X,1}(T) / N_{X,1}(T)$ annihilating $y_{i_1}$. -/
noncomputable def cayleyRootSlotOne (b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) : ℝ :=
  -cayleyDenX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T / cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T

/-- Unfolding definition of `PiTensorProduct.cayleyRootSlotOne`. -/
theorem cayleyRootSlotOne_def (b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyRootSlotOne fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T =
      -cayleyDenX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T /
        cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T := rfl

/-- Single-slot `i₂` contraction $V_X(T)_p$ annihilating $P(y)$ via $\alpha_2 + t_X(T) \beta_2$. -/
noncomputable def cayleySliceVX (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) (p : ∀ i, κ i) : ℝ :=
  slotProjEval i₂ α₂ p T + cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * slotProjEval i₂ β₂ p T

/-- Unfolding definition of `PiTensorProduct.cayleySliceVX`. -/
theorem cayleySliceVX_def (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) (p : ∀ i, κ i) :
    cayleySliceVX fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T p =
      slotProjEval i₂ α₂ p T +
        cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * slotProjEval i₂ β₂ p T := rfl

/-- Single-slot `i₁` contraction $W_X(T)_p$ annihilating $P(y)$ via
$\alpha_1 + t_{X,1}(T) \beta_1$. -/
noncomputable def cayleySliceWX (b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ)
    (p : ∀ i, κ i) : ℝ :=
  slotProjEval i₁ α₁ p T +
    cayleyRootSlotOne fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T * slotProjEval i₁ β₁ p T

/-- Unfolding definition of `PiTensorProduct.cayleySliceWX`. -/
theorem cayleySliceWX_def (b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) (p : ∀ i, κ i) :
    cayleySliceWX fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T p =
      slotProjEval i₁ α₁ p T +
        cayleyRootSlotOne fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T * slotProjEval i₁ β₁ p T := rfl

/-- Two-slot `(i₁, i₂)` normalizing scalar contraction $Z_X(T)$ at anchor `a`. -/
noncomputable def cayleyNormZX (a b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) : ℝ :=
  (twoSlotProjEval i₁ i₂ α₁ α₂ a T +
      cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * twoSlotProjEval i₁ i₂ α₁ β₂ a T) +
    cayleyRootSlotOne fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T *
      (twoSlotProjEval i₁ i₂ β₁ α₂ a T +
        cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * twoSlotProjEval i₁ i₂ β₁ β₂ a T)

/-- Unfolding definition of `PiTensorProduct.cayleyNormZX`. -/
theorem cayleyNormZX_def (a b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T =
      (twoSlotProjEval i₁ i₂ α₁ α₂ a T +
          cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * twoSlotProjEval i₁ i₂ α₁ β₂ a T) +
        cayleyRootSlotOne fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T *
          (twoSlotProjEval i₁ i₂ β₁ α₂ a T +
            cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T * twoSlotProjEval i₁ i₂ β₁ β₂ a T) := rfl

/-- Recovered first rank-one summand
$X_{\mathrm{rec}}(T)_p = V_X(T)_p \, W_X(T)_{a[i_2 \mapsto p_{i_2}]} / Z_X(T)$. -/
noncomputable def cayleyRecLeft (a b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) : (∀ i, κ i) → ℝ :=
  fun p ↦
    cayleySliceVX fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T p *
      cayleySliceWX fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T (Function.update a i₂ (p i₂)) /
      cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T

/-- Unfolding definition of `PiTensorProduct.cayleyRecLeft`. -/
theorem cayleyRecLeft_def (a b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T =
      fun p ↦
        cayleySliceVX fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T p *
          cayleySliceWX fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T (Function.update a i₂ (p i₂)) /
          cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T := rfl

/-- Recovered second rank-one summand $Y_{\mathrm{rec}}(T) = T - X_{\mathrm{rec}}(T)$. -/
noncomputable def cayleyRecRight (a b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    (∀ i, κ i) → ℝ := T - cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T

/-- Unfolding definition of `PiTensorProduct.cayleyRecRight`. -/
theorem cayleyRecRight_def (a b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T =
      T - cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T := rfl

/-- Decomposition identity $X_{\mathrm{rec}}(T) + Y_{\mathrm{rec}}(T) = T$. -/
@[simp, grind =]
theorem cayleyRecLeft_add_cayleyRecRight (a b : ∀ i, κ i) (sgn₀ : ℝ) (T : (∀ i, κ i) → ℝ) :
    cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T +
      cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T = T := add_sub_cancel _ _

/-- Open validity set on which $\Delta(T) > 0$ and all decoupling denominators are nonzero. -/
def cayleyValidSet (a b : ∀ i, κ i) (sgn₀ : ℝ) : Set ((∀ i, κ i) → ℝ) :=
  {T | 0 < cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂ T ∧
    cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T + cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T ≠ 0 ∧
    cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T ≠ 0 ∧
    cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T ≠ 0}

/-- Unfolding definition of `PiTensorProduct.cayleyValidSet`. -/
theorem cayleyValidSet_def (a b : ∀ i, κ i) (sgn₀ : ℝ) :
    cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ =
      {T | 0 < cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂ T ∧
        cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T + cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T ≠ 0 ∧
        cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T ≠ 0 ∧
        cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T ≠ 0} := rfl

/-- Membership characterization of `PiTensorProduct.cayleyValidSet`. -/
@[grind =]
theorem mem_cayleyValidSet_iff {a b : ∀ i, κ i} {sgn₀ : ℝ} {T : (∀ i, κ i) → ℝ} :
    T ∈ cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ ↔
      0 < cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂ T ∧
      cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T + cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T ≠ 0 ∧
      cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T ≠ 0 ∧
      cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T ≠ 0 := Iff.rfl

/-- Openness of `PiTensorProduct.cayleyValidSet` in `(∀ i, κ i) → ℝ`. -/
theorem isOpen_cayleyValidSet (a b : ∀ i, κ i) (sgn₀ : ℝ) :
    IsOpen (cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀) := by
  let discF := cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂
  let qAF := cayleyQuadA fn α₀ β₀ α₁ β₁ α₂
  let qBF := cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂
  let qCF := cayleyQuadC fn α₀ β₀ α₁ β₁ β₂
  let qSF := cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀
  let tXF := cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀
  let sYF := cayleyRootRight fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀
  let numF := cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀
  let denF := cayleyDenX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀
  let tX1F := cayleyRootSlotOne fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀
  let ZXF := cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
  have hdisc_d := contDiff_cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂
  have hqA_d := contDiff_cayleyQuadA fn α₀ β₀ α₁ β₁ α₂
  have hqB_d := contDiff_cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂
  have hqC_d := contDiff_cayleyQuadC fn α₀ β₀ α₁ β₁ β₂
  have hqS_c : Continuous qSF :=
    continuous_const.mul (Real.continuous_sqrt.comp hdisc_d.continuous)
  have h1 : IsOpen {T | 0 < discF T} := isOpen_lt continuous_const hdisc_d.continuous
  have h2 : IsOpen {T | qBF T + qSF T ≠ 0} :=
    isOpen_compl_singleton.preimage (hqB_d.continuous.add hqS_c)
  have hsY_c : ContinuousOn sYF {T | qBF T + qSF T ≠ 0} :=
    (continuousOn_const.mul hqC_d.continuous.continuousOn).div
      (hqB_d.continuous.add hqS_c).continuousOn fun _ h ↦ h
  have htX_c : ContinuousOn tXF {T | qBF T + qSF T ≠ 0} :=
    (continuousOn_const.mul hqA_d.continuous.continuousOn).div
      (hqB_d.continuous.add hqS_c).continuousOn fun _ h ↦ h
  have hnum_c : ContinuousOn numF {T | qBF T + qSF T ≠ 0} :=
    (hsY_c.mul (contDiff_twoSlotProjEval _ _ _ _ _).continuous.continuousOn).add
      (contDiff_twoSlotProjEval _ _ _ _ _).continuous.continuousOn
  have hden_c : ContinuousOn denF {T | qBF T + qSF T ≠ 0} :=
    (hsY_c.mul (contDiff_twoSlotProjEval _ _ _ _ _).continuous.continuousOn).add
      (contDiff_twoSlotProjEval _ _ _ _ _).continuous.continuousOn
  have h3 : IsOpen ({T | qBF T + qSF T ≠ 0} ∩ numF ⁻¹' {0}ᶜ) :=
    hnum_c.isOpen_inter_preimage h2 isOpen_compl_singleton
  have htX1_c : ContinuousOn tX1F ({T | qBF T + qSF T ≠ 0} ∩ numF ⁻¹' {0}ᶜ) :=
    (hden_c.mono inter_subset_left).neg.div (hnum_c.mono inter_subset_left) fun _ h ↦ h.2
  have hZX_c : ContinuousOn ZXF ({T | qBF T + qSF T ≠ 0} ∩ numF ⁻¹' {0}ᶜ) :=
    ((contDiff_twoSlotProjEval _ _ _ _ _).continuous.continuousOn.add
      ((htX_c.mono inter_subset_left).mul
        (contDiff_twoSlotProjEval _ _ _ _ _).continuous.continuousOn)).add
      (htX1_c.mul ((contDiff_twoSlotProjEval _ _ _ _ _).continuous.continuousOn.add
        ((htX_c.mono inter_subset_left).mul
          (contDiff_twoSlotProjEval _ _ _ _ _).continuous.continuousOn)))
  have h4 : IsOpen (({T | qBF T + qSF T ≠ 0} ∩ numF ⁻¹' {0}ᶜ) ∩ ZXF ⁻¹' {0}ᶜ) :=
    hZX_c.isOpen_inter_preimage h3 isOpen_compl_singleton
  have heq : cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ =
      {T | 0 < discF T} ∩ (({T | qBF T + qSF T ≠ 0} ∩ numF ⁻¹' {0}ᶜ) ∩ ZXF ⁻¹' {0}ᶜ) := by
    ext T
    simp only [cayleyValidSet, discF, qBF, qSF, numF, ZXF, mem_inter_iff, mem_preimage,
      mem_compl_singleton_iff, mem_ofPred_eq]
    tauto
  rw [heq]
  exact h1.inter h4

/-- Smoothness ($C^\infty$) of `PiTensorProduct.cayleyRecLeft` on
`PiTensorProduct.cayleyValidSet`. -/
theorem contDiffOn_cayleyRecLeft (a b : ∀ i, κ i) (sgn₀ : ℝ) :
    ContDiffOn ℝ ∞ (cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀)
      (cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀) := by
  let Vset := cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
  have hqS : ContDiffOn ℝ ∞ (cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀) Vset :=
    contDiffOn_const.mul
      ((contDiff_cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂).contDiffOn.sqrt fun _ h ↦ ne_of_gt h.1)
  have htX : ContDiffOn ℝ ∞ (cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀) Vset :=
    (contDiffOn_const.mul (contDiff_cayleyQuadA fn α₀ β₀ α₁ β₁ α₂).contDiffOn).div
      ((contDiff_cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂).contDiffOn.add hqS) fun _ h ↦ h.2.1
  have hsY : ContDiffOn ℝ ∞ (cayleyRootRight fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀) Vset :=
    (contDiffOn_const.mul (contDiff_cayleyQuadC fn α₀ β₀ α₁ β₁ β₂).contDiffOn).div
      ((contDiff_cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂).contDiffOn.add hqS) fun _ h ↦ h.2.1
  have hnum : ContDiffOn ℝ ∞ (cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀) Vset :=
    (hsY.mul (contDiff_twoSlotProjEval _ _ _ _ _).contDiffOn).add
      (contDiff_twoSlotProjEval _ _ _ _ _).contDiffOn
  have hden : ContDiffOn ℝ ∞ (cayleyDenX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀) Vset :=
    (hsY.mul (contDiff_twoSlotProjEval _ _ _ _ _).contDiffOn).add
      (contDiff_twoSlotProjEval _ _ _ _ _).contDiffOn
  have htX1 : ContDiffOn ℝ ∞ (cayleyRootSlotOne fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀) Vset :=
    hden.neg.div hnum fun _ h ↦ h.2.2.1
  have hVX : ∀ p, ContDiffOn ℝ ∞ (fun T ↦ cayleySliceVX fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T p) Vset :=
    fun p ↦ (contDiff_slotProjEval _ _ _).contDiffOn.add
      (htX.mul (contDiff_slotProjEval _ _ _).contDiffOn)
  have hWX : ∀ p, ContDiffOn ℝ ∞ (fun T ↦ cayleySliceWX fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T p) Vset :=
    fun p ↦ (contDiff_slotProjEval _ _ _).contDiffOn.add
      (htX1.mul (contDiff_slotProjEval _ _ _).contDiffOn)
  have hZX : ContDiffOn ℝ ∞ (cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀) Vset :=
    ((contDiff_twoSlotProjEval _ _ _ _ _).contDiffOn.add
      (htX.mul (contDiff_twoSlotProjEval _ _ _ _ _).contDiffOn)).add
      (htX1.mul ((contDiff_twoSlotProjEval _ _ _ _ _).contDiffOn.add
        (htX.mul (contDiff_twoSlotProjEval _ _ _ _ _).contDiffOn)))
  exact contDiffOn_pi.mpr fun p ↦ ((hVX p).mul (hWX _)).div hZX fun _ h ↦ h.2.2.2

/-- Smoothness ($C^\infty$) of `PiTensorProduct.cayleyRecRight` on
`PiTensorProduct.cayleyValidSet`. -/
theorem contDiffOn_cayleyRecRight (a b : ∀ i, κ i) (sgn₀ : ℝ) :
    ContDiffOn ℝ ∞ (cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀)
      (cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀) :=
  contDiffOn_id.sub (contDiffOn_cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀)

/-- Exact algebraic summand recovery: whenever $T = P(x) + P(y)$ satisfies
$\sigma_0 B(P(x), P(y)) > 0$ and has nonvanishing decoupling denominators, `cayleyRecLeft` and
`cayleyRecRight` recover $P(x)$ and $P(y)$ respectively. -/
theorem cayleyRecover_coordSegreMap {a b : ∀ i, κ i} {sgn₀ : ℝ}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hsgn : sgn₀ = 1 ∨ sgn₀ = -1)
    (x y : ∀ i, κ i → ℝ)
    (hbr : 0 < sgn₀ * cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂
      (coordSegreMap ℝ κ x) (coordSegreMap ℝ κ y))
    (hqBS : cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y) +
      cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y) ≠ 0)
    (hnumX1 : cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀
      (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y) ≠ 0)
    (hZX : cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
      (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y) ≠ 0) :
    cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
        (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y) = coordSegreMap ℝ κ x ∧
      cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
        (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y) = coordSegreMap ℝ κ y := by
  let X := coordSegreMap ℝ κ x
  let Y := coordSegreMap ℝ κ y
  let T := X + Y
  let Cx : ℝ := ∏ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, fn i (x i)
  let Cy : ℝ := ∏ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, fn i (y i)
  obtain ⟨hqA_eq, hqB_eq, hqC_eq, hbr_eq⟩ :=
    cayley_pencil_eval_add_coordSegreMap fn α₀ β₀ α₁ β₁ α₂ β₂ h01 h02 h12 x y
  have hqS_eq : cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T =
      cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ X Y := by
    dsimp only [cayleyQuadSqrt, T, X, Y]
    rw [cayleyDisc_add_coordSegreMap fn α₀ β₀ α₁ β₁ α₂ β₂ h01 h02 h12]
    exact sqrt_sq_eq_of_sgn_mul_pos hsgn hbr
  rw [hbr_eq] at hqS_eq
  have hCy_ne : Cy ≠ 0 := fun h0 ↦ by
    have h0b : cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ X Y = 0 := by
      rw [hbr_eq]; dsimp only [Cy] at h0; rw [h0]; ring
    rw [h0b, mul_zero] at hbr; exact lt_irrefl 0 hbr
  have hCx_ne : Cx ≠ 0 := fun h0 ↦ by
    have h0b : cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ X Y = 0 := by
      rw [hbr_eq]; dsimp only [Cx] at h0; rw [h0]; ring
    rw [h0b, mul_zero] at hbr; exact lt_irrefl 0 hbr
  let tXT := cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T
  let sYT := cayleyRootRight fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T
  let tX1T := cayleyRootSlotOne fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T
  have htX_y : α₂ (y i₂) + tXT * β₂ (y i₂) = 0 := by
    have h1 := cayley_decouple_left hqA_eq hqB_eq hqS_eq hqBS
    have hmul : (α₂ (y i₂) + tXT * β₂ (y i₂)) * Cy = 0 := by
      dsimp only [tXT, cayleyRootLeft, T, X, Y, Cy]; linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_right hCy_ne
  have hsY_x : sYT * α₂ (x i₂) + β₂ (x i₂) = 0 := by
    have h1 := cayley_decouple_right hqB_eq hqC_eq hqS_eq hqBS
    have hmul : (sYT * α₂ (x i₂) + β₂ (x i₂)) * Cx = 0 := by
      dsimp only [sYT, cayleyRootRight, T, X, Y, Cx]; linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_right hCx_ne
  have hVX_eq : ∀ p, cayleySliceVX fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T p =
      (α₂ (x i₂) + tXT * β₂ (x i₂)) * ∏ i ∈ Finset.univ.erase i₂, x i (p i) := fun p ↦ by
    dsimp only [cayleySliceVX, tXT, T, X, Y]
    rw [map_add, map_add, slotProjEval_coordSegreMap, slotProjEval_coordSegreMap,
      slotProjEval_coordSegreMap, slotProjEval_coordSegreMap]
    have hy_part : (α₂ (y i₂) + tXT * β₂ (y i₂)) *
        (∏ i ∈ Finset.univ.erase i₂, y i (p i)) = 0 := by rw [htX_y, zero_mul]
    linear_combination hy_part
  have hnumX1_eq : cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T =
      (sYT * α₂ (y i₂) + β₂ (y i₂)) *
        (β₁ (y i₁) * ∏ i ∈ (Finset.univ.erase i₂).erase i₁, y i (b i)) := by
    dsimp only [cayleyNumX1, sYT, T, X, Y]
    rw [map_add, map_add, twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12,
      twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12]
    have hx_part : (sYT * α₂ (x i₂) + β₂ (x i₂)) *
        (β₁ (x i₁) * ∏ i ∈ (Finset.univ.erase i₂).erase i₁, x i (b i)) = 0 := by
      rw [hsY_x, zero_mul]
    linear_combination hx_part
  have hdenX1_eq : cayleyDenX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T =
      (sYT * α₂ (y i₂) + β₂ (y i₂)) *
        (α₁ (y i₁) * ∏ i ∈ (Finset.univ.erase i₂).erase i₁, y i (b i)) := by
    dsimp only [cayleyDenX1, sYT, T, X, Y]
    rw [map_add, map_add, twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12,
      twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12]
    have hx_part : (sYT * α₂ (x i₂) + β₂ (x i₂)) *
        (α₁ (x i₁) * ∏ i ∈ (Finset.univ.erase i₂).erase i₁, x i (b i)) = 0 := by
      rw [hsY_x, zero_mul]
    linear_combination hx_part
  have htX1_y : α₁ (y i₁) + tX1T * β₁ (y i₁) = 0 := by
    have hs1_ne : sYT * α₂ (y i₂) + β₂ (y i₂) ≠ 0 := fun z ↦
      hnumX1 (by rw [hnumX1_eq, z, zero_mul])
    have hs2_ne : (∏ i ∈ (Finset.univ.erase i₂).erase i₁, y i (b i)) ≠ 0 := fun z ↦
      hnumX1 (by rw [hnumX1_eq, z, mul_zero, mul_zero])
    have hb1_ne : β₁ (y i₁) ≠ 0 := fun z ↦ hnumX1 (by rw [hnumX1_eq, z]; ring)
    dsimp only [tX1T, cayleyRootSlotOne]
    rw [hdenX1_eq, hnumX1_eq]
    have hdiv : -((sYT * α₂ (y i₂) + β₂ (y i₂)) *
          (α₁ (y i₁) * ∏ i ∈ (Finset.univ.erase i₂).erase i₁, y i (b i))) /
        ((sYT * α₂ (y i₂) + β₂ (y i₂)) *
          (β₁ (y i₁) * ∏ i ∈ (Finset.univ.erase i₂).erase i₁, y i (b i))) =
        -α₁ (y i₁) / β₁ (y i₁) := by
      field_simp [hs1_ne, hs2_ne, hb1_ne]
    rw [hdiv, div_mul_cancel₀ _ hb1_ne]; ring
  have hWX_eq : ∀ p, cayleySliceWX fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T p =
      (α₁ (x i₁) + tX1T * β₁ (x i₁)) * ∏ i ∈ Finset.univ.erase i₁, x i (p i) := fun p ↦ by
    dsimp only [cayleySliceWX, tX1T, T, X, Y]
    rw [map_add, map_add, slotProjEval_coordSegreMap, slotProjEval_coordSegreMap,
      slotProjEval_coordSegreMap, slotProjEval_coordSegreMap]
    have hy_part : (α₁ (y i₁) + tX1T * β₁ (y i₁)) *
        (∏ i ∈ Finset.univ.erase i₁, y i (p i)) = 0 := by rw [htX1_y, zero_mul]
    linear_combination hy_part
  have hZX_eq : cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T =
      (α₂ (x i₂) + tXT * β₂ (x i₂)) * (α₁ (x i₁) + tX1T * β₁ (x i₁)) *
        ∏ i ∈ (Finset.univ.erase i₂).erase i₁, x i (a i) := by
    dsimp only [cayleyNormZX, tXT, tX1T, T, X, Y]
    rw [map_add, map_add, map_add, map_add,
      twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12,
      twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12,
      twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12,
      twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12]
    have hy_part : (α₂ (y i₂) + tXT * β₂ (y i₂)) *
        ((α₁ (y i₁) + tX1T * β₁ (y i₁)) *
          ∏ i ∈ (Finset.univ.erase i₂).erase i₁, y i (a i)) = 0 := by
      rw [htX_y, zero_mul]
    linear_combination hy_part
  have hxRec_eq : cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T = X := by
    ext p
    dsimp only [cayleyRecLeft, X]
    rw [hVX_eq, hWX_eq, div_eq_iff hZX, hZX_eq, coordSegreMap_apply]
    have hupd_prod : (∏ i ∈ Finset.univ.erase i₁, x i (Function.update a i₂ (p i₂) i)) =
        x i₂ (p i₂) * ∏ i ∈ (Finset.univ.erase i₂).erase i₁, x i (a i) := by
      have hmem2 : i₂ ∈ Finset.univ.erase i₁ :=
        Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hmem2, Function.update_self]
      congr 1
      have hset_eq : (Finset.univ.erase i₁).erase i₂ = (Finset.univ.erase i₂).erase i₁ := by
        ext k; simp [and_comm]
      rw [hset_eq]
      exact Finset.prod_congr rfl fun i hi ↦ by
        have hi2 : i ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [Function.update_of_ne hi2]
    rw [hupd_prod]
    have hfull_prod : x i₂ (p i₂) * (∏ i ∈ Finset.univ.erase i₂, x i (p i)) =
        ∏ i, x i (p i) := Finset.mul_prod_erase Finset.univ (fun i ↦ x i (p i)) (Finset.mem_univ _)
    rw [← hfull_prod]; ring
  exact ⟨hxRec_eq, by dsimp only [cayleyRecRight, T]; rw [hxRec_eq, add_sub_cancel_left]⟩

/-- Basepoint validity and exact summand recovery at a biorthogonal rank-two basepoint
$T_0 = P(h_0) + P(g_0)$. -/
theorem cayleyBasepoint_valid {a b : ∀ i, κ i} {sgn₀ : ℝ}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hsgn : sgn₀ = 1 ∨ sgn₀ = -1)
    {h₀ g₀ : ∀ i, κ i → ℝ}
    (ha_nz : ∀ i, h₀ i (a i) ≠ 0) (hb_nz : ∀ i, g₀ i (b i) ≠ 0)
    (hfn_h : ∀ i, fn i (h₀ i) ≠ 0) (hfn_g : ∀ i, fn i (g₀ i) ≠ 0)
    (hα₀h : α₀ (h₀ i₀) = 1) (hα₀g : α₀ (g₀ i₀) = 0)
    (hβ₀h : β₀ (h₀ i₀) = 0) (hβ₀g : β₀ (g₀ i₀) = 1)
    (hα₁h : α₁ (h₀ i₁) = 1) (hα₁g : α₁ (g₀ i₁) = 0)
    (hβ₁h : β₁ (h₀ i₁) = 0) (hβ₁g : β₁ (g₀ i₁) = 1)
    (hα₂h : α₂ (h₀ i₂) = 1) (hα₂g : α₂ (g₀ i₂) = 0)
    (hβ₂h : β₂ (h₀ i₂) = 0) (hβ₂g : β₂ (g₀ i₂) = 1)
    (hsgn_pos : 0 < sgn₀ *
      ((∏ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, fn i (h₀ i)) *
        (∏ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, fn i (g₀ i)))) :
    let T₀ := coordSegreMap ℝ κ h₀ + coordSegreMap ℝ κ g₀
    T₀ ∈ cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ ∧
      cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T₀ = coordSegreMap ℝ κ h₀ ∧
      cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T₀ = coordSegreMap ℝ κ g₀ ∧
      0 < sgn₀ * cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂
        (coordSegreMap ℝ κ h₀) (coordSegreMap ℝ κ g₀) := by
  let Rset : Finset ι := ((Finset.univ.erase i₀).erase i₁).erase i₂
  let Ch₀ : ℝ := ∏ i ∈ Rset, fn i (h₀ i)
  let Cg₀ : ℝ := ∏ i ∈ Rset, fn i (g₀ i)
  have hChg₀_ne : Ch₀ * Cg₀ ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfn_h i)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfn_g i)
  let T₀ : (∀ i, κ i) → ℝ := coordSegreMap ℝ κ h₀ + coordSegreMap ℝ κ g₀
  obtain ⟨hqA0, hqB0, hqC0, hbr_h0g0⟩ :=
    cayley_pencil_eval_add_coordSegreMap fn α₀ β₀ α₁ β₁ α₂ β₂ h01 h02 h12 h₀ g₀
  simp only [hα₀h, hα₀g, hβ₀h, hβ₀g, hα₁h, hα₁g, hβ₁h, hβ₁g, hα₂h, hα₂g, hβ₂h, hβ₂g,
    one_mul, zero_mul, mul_one, mul_zero, sub_zero, add_zero] at hqA0 hqB0 hqC0 hbr_h0g0
  have hdisc0 : cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂ T₀ = (Ch₀ * Cg₀) ^ 2 := by
    dsimp only [cayleyDisc, T₀, Ch₀, Cg₀, Rset]; rw [hqB0, hqA0, hqC0]; ring
  have hdisc0_pos : 0 < cayleyDisc fn α₀ β₀ α₁ β₁ α₂ β₂ T₀ := by
    rw [hdisc0]; exact sq_pos_of_ne_zero hChg₀_ne
  have hqS0 : cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T₀ = Ch₀ * Cg₀ := by
    dsimp only [cayleyQuadSqrt]; rw [hdisc0]; exact sqrt_sq_eq_of_sgn_mul_pos hsgn hsgn_pos
  have hqBS0 :
      cayleyQuadB fn α₀ β₀ α₁ β₁ α₂ β₂ T₀ + cayleyQuadSqrt fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T₀ ≠ 0 := by
    rw [hqB0, hqS0, ← two_mul]; exact mul_ne_zero two_ne_zero hChg₀_ne
  have htX0 : cayleyRootLeft fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T₀ = 0 := by
    dsimp only [cayleyRootLeft]; rw [hqA0]; simp
  have hsY0 : cayleyRootRight fn α₀ β₀ α₁ β₁ α₂ β₂ sgn₀ T₀ = 0 := by
    dsimp only [cayleyRootRight]; rw [hqC0]; simp
  have hnumX1_0 : cayleyNumX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T₀ ≠ 0 := by
    dsimp only [cayleyNumX1, T₀]
    rw [hsY0, zero_mul, zero_add, map_add,
      twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12,
      hβ₂h, zero_mul, zero_add, hβ₂g, hβ₁g, one_mul, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb_nz i
  have hdenX1_0 : cayleyDenX1 fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T₀ = 0 := by
    dsimp only [cayleyDenX1, T₀]
    rw [hsY0, zero_mul, zero_add, map_add,
      twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12, hβ₂h, hα₁g]
    ring
  have htX1_0 : cayleyRootSlotOne fn α₀ β₀ α₁ β₁ α₂ β₂ b sgn₀ T₀ = 0 := by
    dsimp only [cayleyRootSlotOne]; rw [hdenX1_0]; simp
  have hZX_0 : cayleyNormZX fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T₀ ≠ 0 := by
    dsimp only [cayleyNormZX, T₀]
    rw [htX0, htX1_0, zero_mul, add_zero, zero_mul, add_zero, map_add,
      twoSlotProjEval_coordSegreMap h12, twoSlotProjEval_coordSegreMap h12,
      hα₂g, zero_mul, add_zero, hα₂h, hα₁h, one_mul, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_nz i
  have hbr_pos : 0 < sgn₀ *
      cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ (coordSegreMap ℝ κ h₀) (coordSegreMap ℝ κ g₀) := by
    rwa [hbr_h0g0]
  have hrec0 := cayleyRecover_coordSegreMap fn α₀ β₀ α₁ β₁ α₂ β₂ h01 h02 h12 hsgn h₀ g₀
    hbr_pos hqBS0 hnumX1_0 hZX_0
  exact ⟨⟨hdisc0_pos, hqBS0, hnumX1_0, hZX_0⟩, hrec0.1, hrec0.2, hbr_pos⟩

end CayleyPencilAndRecovery

/-! ### Nontriviality witness for `cayleyValidSet` on $2 \times 2 \times 2$ tensors -/

section NonVacuityWitness

/-- On $2 \times 2 \times 2$ coordinate tensors `(Fin 3 → Fin 2) → ℝ`, the standard rank-two tensor
`stdRankTwo ℝ (fun _ : Fin 3 ↦ Fin 2) (fun _ ↦ 0) (fun _ ↦ 1)` belongs to
`cayleyValidSet` while `0` does not, witnessing both nonemptiness and non-tautology. -/
theorem exists_nontrivial_cayleyValidSet :
    ∃ (fn : ∀ _ : Fin 3, (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (α β : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (a b : Fin 3 → Fin 2),
      Nontrivial ((Fin 3 → Fin 2) → ℝ) ∧
      stdRankTwo ℝ (fun _ : Fin 3 ↦ Fin 2) a b ∈
        cayleyValidSet (i₀ := (0 : Fin 3)) (i₁ := (1 : Fin 3)) (i₂ := (2 : Fin 3))
          fn α β α β α β a b 1 ∧
      (0 : (Fin 3 → Fin 2) → ℝ) ∉
        cayleyValidSet (i₀ := (0 : Fin 3)) (i₁ := (1 : Fin 3)) (i₂ := (2 : Fin 3))
          fn α β α β α β a b 1 := by
  let α : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin 2)
  let β : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 2)
  let fn : ∀ _ : Fin 3, (Fin 2 → ℝ) →ₗ[ℝ] ℝ := fun _ ↦ α + β
  let a : Fin 3 → Fin 2 := fun _ ↦ 0
  let b : Fin 3 → Fin 2 := fun _ ↦ 1
  let h₀ : Fin 3 → Fin 2 → ℝ := fun _ ↦ Pi.single (0 : Fin 2) 1
  let g₀ : Fin 3 → Fin 2 → ℝ := fun _ ↦ Pi.single (1 : Fin 2) 1
  refine ⟨fn, α, β, a, b, inferInstance, ?_, ?_⟩
  · have hmem := (cayleyBasepoint_valid (i₀ := (0 : Fin 3)) (i₁ := (1 : Fin 3)) (i₂ := (2 : Fin 3))
      fn α β α β α β (a := a) (b := b) (sgn₀ := 1)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (h₀ := h₀) (g₀ := g₀)
      (fun _ ↦ by simp [h₀, a]) (fun _ ↦ by simp [g₀, b])
      (fun _ ↦ by simp [fn, α, β, h₀]) (fun _ ↦ by simp [fn, α, β, g₀])
      (by simp [α, h₀]) (by simp [α, g₀])
      (by simp [β, h₀]) (by simp [β, g₀])
      (by simp [α, h₀]) (by simp [α, g₀])
      (by simp [β, h₀]) (by simp [β, g₀])
      (by simp [α, h₀]) (by simp [α, g₀])
      (by simp [β, h₀]) (by simp [β, g₀])
      (by
        have hempty : (((Finset.univ : Finset (Fin 3)).erase 0).erase 1).erase 2 = ∅ := by decide
        rw [hempty]; norm_num)).1
    rwa [← stdRankTwo_def] at hmem
  · rw [mem_cayleyValidSet_iff]
    rintro ⟨hdisc, _⟩
    have h0 : cayleyDisc (i₀ := (0 : Fin 3)) (i₁ := (1 : Fin 3)) (i₂ := (2 : Fin 3))
        fn α β α β α β 0 = 0 := by
      simp [cayleyDisc, cayleyQuadA, cayleyQuadB, cayleyQuadC]
    linarith

end NonVacuityWitness

end PiTensorProduct
