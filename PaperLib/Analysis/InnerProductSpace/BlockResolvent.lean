/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Orthogonal Block Projections, Schur Resolvents, and Neumann Series on Hilbert Direct Sums

Orthogonal coordinate projections on `WithLp 2 (E₁ × E₂)`, commutator characterization of
off-diagonal decoupling, operator Schur-complement resolvent and renewal identities,
norm-convergent Banach-algebra Neumann series for perturbed invertible operators, and coordinate
inclusions and projections on `PiLp 2 H`, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ContinuousLinearMap.proj1L`, `PaperLib.ContinuousLinearMap.proj2L`: complementary
  orthogonal projections onto the two summands of `WithLp 2 (E₁ × E₂)`.
* `PaperLib.PiLp.singleL`, `PaperLib.PiLp.projCoordL`: continuous coordinate inclusions and
  coordinate projections on `PiLp 2 H`.

## Main results

* `PaperLib.ContinuousLinearMap.proj1L_add_proj2L`,
  `PaperLib.ContinuousLinearMap.isIdempotentElem_proj1L`,
  `PaperLib.ContinuousLinearMap.isIdempotentElem_proj2L`,
  `PaperLib.ContinuousLinearMap.isSelfAdjoint_proj1L`,
  `PaperLib.ContinuousLinearMap.isSelfAdjoint_proj2L`,
  `PaperLib.ContinuousLinearMap.commute_blockOp_proj1L_iff`: algebraic properties,
  self-adjointness, and commutator characterization of off-diagonal block decoupling.
* `PaperLib.ContinuousLinearMap.blockOp_inv_eq_opSchurInv22`,
  `PaperLib.ContinuousLinearMap.opSchurInv22_renewal_left`,
  `PaperLib.ContinuousLinearMap.opSchurInv22_renewal_right`,
  `PaperLib.ContinuousLinearMap.blockEntry12_opSchurInv22`: two-sided uniqueness of the
  Schur-complement block inverse and operator-valued renewal identities for its upper blocks.
* `PaperLib.ContinuousLinearMap.summable_neumann_add_inv`,
  `PaperLib.ContinuousLinearMap.hasSum_neumann_add_inv`: absolute norm convergence and exact sum
  of the alternating Neumann series `∑' n, (-1)^n • ((D_inv ∘L V)^n * D_inv)` for `(D + V)⁻¹`
  when `‖D_inv ∘L V‖ < 1`.
* `PaperLib.PiLp.sum_projCoordL`, `PaperLib.PiLp.projCoordL_mul_projCoordL_of_ne`,
  `PaperLib.PiLp.isIdempotentElem_projCoordL`: finite resolution of the identity, mutual
  annihilation, and idempotence of coordinate projections on `PiLp 2 H`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Classics in Mathematics, Springer, 1995,
  Ch. I & III, doi:10.1007/978-3-642-66282-9.

## Tags

block operator, orthogonal projection, Schur complement, renewal identity, Neumann series,
Hilbert direct sum
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace

namespace PaperLib

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section BlockProjections

variable (𝕜 E₁ E₂ : Type*) [Semiring 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [Module 𝕜 E₁] [Module 𝕜 E₂]

/-- Orthogonal coordinate projection `(x₁, x₂) ↦ (x₁, 0)` on `WithLp 2 (E₁ × E₂)`. -/
@[expose] def proj1L : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂) :=
  WithLp.inlL 2 𝕜 E₁ E₂ ∘L WithLp.fstL 2 𝕜 E₁ E₂

/-- Orthogonal coordinate projection `(x₁, x₂) ↦ (0, x₂)` on `WithLp 2 (E₁ × E₂)`. -/
@[expose] def proj2L : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂) :=
  WithLp.inrL 2 𝕜 E₁ E₂ ∘L WithLp.sndL 2 𝕜 E₁ E₂

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.proj1L`. -/
theorem proj1L_def :
    proj1L 𝕜 E₁ E₂ = WithLp.inlL 2 𝕜 E₁ E₂ ∘L WithLp.fstL 2 𝕜 E₁ E₂ := rfl

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.proj2L`. -/
theorem proj2L_def :
    proj2L 𝕜 E₁ E₂ = WithLp.inrL 2 𝕜 E₁ E₂ ∘L WithLp.sndL 2 𝕜 E₁ E₂ := rfl

/-- Coordinate evaluation of `PaperLib.ContinuousLinearMap.proj1L`. -/
@[simp, grind =] theorem proj1L_apply (x : WithLp 2 (E₁ × E₂)) :
    proj1L 𝕜 E₁ E₂ x = WithLp.toLp 2 (x.fst, 0) := rfl

/-- Coordinate evaluation of `PaperLib.ContinuousLinearMap.proj2L`. -/
@[simp, grind =] theorem proj2L_apply (x : WithLp 2 (E₁ × E₂)) :
    proj2L 𝕜 E₁ E₂ x = WithLp.toLp 2 (0, x.snd) := rfl

/-- The two coordinate projections sum to the identity operator. -/
@[simp, grind =] theorem proj1L_add_proj2L :
    proj1L 𝕜 E₁ E₂ + proj2L 𝕜 E₁ E₂ = 1 := by
  rw [proj1L_def, proj2L_def, WithLp.inlL_comp_fstL_add_inrL_comp_sndL, one_def]

/-- `proj1L` squares to itself under operator multiplication. -/
@[simp, grind =] theorem proj1L_mul_proj1L :
    proj1L 𝕜 E₁ E₂ * proj1L 𝕜 E₁ E₂ = proj1L 𝕜 E₁ E₂ := by
  ext x; simp

/-- `proj2L` squares to itself under operator multiplication. -/
@[simp, grind =] theorem proj2L_mul_proj2L :
    proj2L 𝕜 E₁ E₂ * proj2L 𝕜 E₁ E₂ = proj2L 𝕜 E₁ E₂ := by
  ext x; simp

/-- Product of `proj1L` and `proj2L` vanishes. -/
@[simp, grind =] theorem proj1L_mul_proj2L :
    proj1L 𝕜 E₁ E₂ * proj2L 𝕜 E₁ E₂ = 0 := by
  ext x; simp

/-- Product of `proj2L` and `proj1L` vanishes. -/
@[simp, grind =] theorem proj2L_mul_proj1L :
    proj2L 𝕜 E₁ E₂ * proj1L 𝕜 E₁ E₂ = 0 := by
  ext x; simp

/-- `proj1L` is idempotent. -/
theorem isIdempotentElem_proj1L : IsIdempotentElem (proj1L 𝕜 E₁ E₂) :=
  proj1L_mul_proj1L 𝕜 E₁ E₂

/-- `proj2L` is idempotent. -/
theorem isIdempotentElem_proj2L : IsIdempotentElem (proj2L 𝕜 E₁ E₂) :=
  proj2L_mul_proj2L 𝕜 E₁ E₂

/-- Block form of `proj1L`: `[[1, 0], [0, 0]]`. -/
theorem proj1L_eq_blockOp :
    proj1L 𝕜 E₁ E₂ = blockOp (.id 𝕜 E₁) 0 0 (0 : E₂ →L[𝕜] E₂) := by
  ext x; simp

/-- Block form of `proj2L`: `[[0, 0], [0, 1]]`. -/
theorem proj2L_eq_blockOp :
    proj2L 𝕜 E₁ E₂ = blockOp (0 : E₁ →L[𝕜] E₁) 0 0 (.id 𝕜 E₂) := by
  ext x; simp

/-- A `2 × 2` block operator commutes with `proj1L` iff both off-diagonal blocks vanish. -/
theorem commute_blockOp_proj1L_iff
    {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₁} {C : E₁ →L[𝕜] E₂} {D : E₂ →L[𝕜] E₂} :
    Commute (blockOp A B C D) (proj1L 𝕜 E₁ E₂) ↔ B = 0 ∧ C = 0 := by
  simp [Commute, SemiconjBy, proj1L_eq_blockOp, blockOp_mul_blockOp, blockOp_eq_iff, eq_comm]

end BlockProjections

section BlockProjectionAdjoint

variable (𝕜 E₁ E₂ : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

/-- `proj1L` is self-adjoint on a Hilbert direct sum. -/
theorem isSelfAdjoint_proj1L : IsSelfAdjoint (proj1L 𝕜 E₁ E₂) := by
  rw [IsSelfAdjoint, _root_.ContinuousLinearMap.star_eq_adjoint, proj1L_def, adjoint_comp,
    WithLp.adjoint_fstL, WithLp.adjoint_inlL]

/-- `proj2L` is self-adjoint on a Hilbert direct sum. -/
theorem isSelfAdjoint_proj2L : IsSelfAdjoint (proj2L 𝕜 E₁ E₂) := by
  rw [IsSelfAdjoint, _root_.ContinuousLinearMap.star_eq_adjoint, proj2L_def, adjoint_comp,
    WithLp.adjoint_sndL, WithLp.adjoint_inrL]

end BlockProjectionAdjoint

section SchurRenewal

variable {𝕜 E₁ E₂ : Type*} [Ring 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [Module 𝕜 E₁] [Module 𝕜 E₂]

/-- Uniqueness of the two-sided inverse of `blockOp A B C D` as `opSchurInv22 B C D_inv Δ_inv`. -/
theorem blockOp_inv_eq_opSchurInv22
    {A Δ_inv : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₁} {C : E₁ →L[𝕜] E₂}
    {D D_inv : E₂ →L[𝕜] E₂} {R : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂)}
    (hD₁ : D ∘L D_inv = 1) (hΔ₁ : opSchurComplement22 A B C D_inv ∘L Δ_inv = 1)
    (hR : R ∘L blockOp A B C D = 1) :
    R = opSchurInv22 B C D_inv Δ_inv := by
  calc
    R = R ∘L (1 : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂)) := by rw [one_def, comp_id]
    _ = R ∘L (blockOp A B C D ∘L opSchurInv22 B C D_inv Δ_inv) := by
      rw [blockOp_comp_opSchurInv22 hD₁ hΔ₁]
    _ = (R ∘L blockOp A B C D) ∘L opSchurInv22 B C D_inv Δ_inv := by rw [comp_assoc]
    _ = opSchurInv22 B C D_inv Δ_inv := by rw [hR, one_def, id_comp]

/-- Left operator-valued renewal identity `Δ_inv = A_inv + A_inv ∘L B ∘L D_inv ∘L C ∘L Δ_inv`
for the upper-left Schur resolvent block. -/
theorem opSchurInv22_renewal_left
    {A A_inv Δ_inv : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₁} {C : E₁ →L[𝕜] E₂} {D_inv : E₂ →L[𝕜] E₂}
    (hA₂ : A_inv ∘L A = 1) (hΔ₁ : opSchurComplement22 A B C D_inv ∘L Δ_inv = 1) :
    Δ_inv = A_inv + A_inv ∘L B ∘L D_inv ∘L C ∘L Δ_inv := by
  have h1 : A ∘L Δ_inv - B ∘L D_inv ∘L C ∘L Δ_inv = 1 := by
    simpa [opSchurComplement22_def, sub_comp, comp_assoc] using hΔ₁
  have h2 : A ∘L Δ_inv = 1 + B ∘L D_inv ∘L C ∘L Δ_inv := eq_add_of_sub_eq h1
  calc
    Δ_inv = (A_inv ∘L A) ∘L Δ_inv := by rw [hA₂, one_def, id_comp]
    _ = A_inv ∘L (A ∘L Δ_inv) := by rw [comp_assoc]
    _ = A_inv ∘L (1 + B ∘L D_inv ∘L C ∘L Δ_inv) := by rw [h2]
    _ = A_inv + A_inv ∘L B ∘L D_inv ∘L C ∘L Δ_inv := by
      simp only [comp_add, one_def, comp_id]

/-- Right operator-valued renewal identity `Δ_inv = A_inv + Δ_inv ∘L B ∘L D_inv ∘L C ∘L A_inv`
for the upper-left Schur resolvent block. -/
theorem opSchurInv22_renewal_right
    {A A_inv Δ_inv : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₁} {C : E₁ →L[𝕜] E₂} {D_inv : E₂ →L[𝕜] E₂}
    (hA₁ : A ∘L A_inv = 1) (hΔ₂ : Δ_inv ∘L opSchurComplement22 A B C D_inv = 1) :
    Δ_inv = A_inv + Δ_inv ∘L B ∘L D_inv ∘L C ∘L A_inv := by
  have h1 : Δ_inv ∘L A - Δ_inv ∘L B ∘L D_inv ∘L C = 1 := by
    simpa [opSchurComplement22_def, comp_sub, comp_assoc] using hΔ₂
  have h2 : Δ_inv ∘L A = 1 + Δ_inv ∘L B ∘L D_inv ∘L C := eq_add_of_sub_eq h1
  calc
    Δ_inv = Δ_inv ∘L (A ∘L A_inv) := by rw [hA₁, one_def, comp_id]
    _ = (Δ_inv ∘L A) ∘L A_inv := by rw [← comp_assoc]
    _ = (1 + Δ_inv ∘L B ∘L D_inv ∘L C) ∘L A_inv := by rw [h2]
    _ = A_inv + Δ_inv ∘L B ∘L D_inv ∘L C ∘L A_inv := by
      simp only [add_comp, one_def, id_comp, comp_assoc]

/-- Upper-right block entry of `opSchurInv22`:
`(opSchurInv22 B C D_inv Δ_inv).blockEntry12 = -(Δ_inv ∘L B ∘L D_inv)`. -/
@[simp, grind =] theorem blockEntry12_opSchurInv22
    (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (D_inv : E₂ →L[𝕜] E₂) (Δ_inv : E₁ →L[𝕜] E₁) :
    (opSchurInv22 B C D_inv Δ_inv).blockEntry12 = -(Δ_inv ∘L B ∘L D_inv) := by
  rw [opSchurInv22_def, blockEntry12_blockOp]

end SchurRenewal

section NeumannSeries

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Norm summability of the alternating Neumann series `(-1)^n • ((D_inv ∘L V)^n * D_inv)`
when `‖D_inv ∘L V‖ < 1`. -/
theorem summable_neumann_add_inv (D_inv V : E →L[𝕜] E) (hnorm : ‖D_inv ∘L V‖ < 1) :
    Summable (fun n : ℕ ↦ (-1 : 𝕜) ^ n • ((D_inv ∘L V) ^ n * D_inv)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hnorm).mul_right ‖D_inv‖) fun n ↦ ?_
  have hpow : ‖(D_inv ∘L V) ^ n‖ ≤ ‖D_inv ∘L V‖ ^ n := by
    cases n with
    | zero => simpa only [pow_zero, one_def] using _root_.ContinuousLinearMap.norm_id_le
    | succ k => exact norm_pow_le' _ (Nat.succ_pos k)
  calc
    ‖(-1 : 𝕜) ^ n • ((D_inv ∘L V) ^ n * D_inv)‖
        = ‖(-1 : 𝕜) ^ n‖ * ‖(D_inv ∘L V) ^ n * D_inv‖ := norm_smul _ _
    _ = ‖(D_inv ∘L V) ^ n * D_inv‖ := by simp
    _ ≤ ‖(D_inv ∘L V) ^ n‖ * ‖D_inv‖ := opNorm_comp_le _ _
    _ ≤ ‖D_inv ∘L V‖ ^ n * ‖D_inv‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

/-- Exact sum of the alternating Neumann series for `(D + V)⁻¹`: when `D_inv` is a right
inverse of `D`, `R` is a left inverse of `D + V`, and `‖D_inv ∘L V‖ < 1`, the series
`∑' n, (-1)^n • ((D_inv ∘L V)^n * D_inv)` converges to `R`. -/
theorem hasSum_neumann_add_inv
    {D D_inv V R : E →L[𝕜] E}
    (hD₁ : D ∘L D_inv = 1) (hR : R ∘L (D + V) = 1) (hnorm : ‖D_inv ∘L V‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n • ((D_inv ∘L V) ^ n * D_inv)) R := by
  set f : ℕ → E →L[𝕜] E := fun n ↦ (-1 : 𝕜) ^ n • ((D_inv ∘L V) ^ n * D_inv)
  have hsum : Summable f := summable_neumann_add_inv D_inv V hnorm
  set S : E →L[𝕜] E := ∑' n : ℕ, f n
  have hS : HasSum f S := hsum.hasSum
  have hshift : HasSum (fun n : ℕ ↦ f (n + 1)) (S - f 0) := by
    have h := (hasSum_nat_add_iff' 1).mpr hS
    simpa [Finset.range_one] using h
  have hstep : ∀ n : ℕ, f (n + 1) = -((D_inv ∘L V) ∘L f n) := by
    intro n
    simp only [f, pow_succ', neg_one_mul, neg_smul, comp_smul, mul_def, comp_assoc]
  let L : (E →L[𝕜] E) →L[𝕜] (E →L[𝕜] E) :=
    _root_.ContinuousLinearMap.compL 𝕜 E E E (D_inv ∘L V)
  have hmulL : HasSum (fun n : ℕ ↦ -((D_inv ∘L V) ∘L f n)) (-((D_inv ∘L V) ∘L S)) := by
    simpa [L, compL_apply] using (hS.map L L.continuous).neg
  have hmulL' : HasSum (fun n : ℕ ↦ f (n + 1)) (-((D_inv ∘L V) ∘L S)) := by
    simp only [hstep]
    exact hmulL
  have hS_eq : S - f 0 = -((D_inv ∘L V) ∘L S) := hshift.unique hmulL'
  have hf0 : f 0 = D_inv := by simp [f]
  have hDS : (D + V) ∘L S = 1 := by
    have h1 : S + (D_inv ∘L V) ∘L S = D_inv := by
      rw [← neg_neg ((D_inv ∘L V) ∘L S), ← hS_eq, hf0]
      abel
    calc
      (D + V) ∘L S = D ∘L S + V ∘L S := add_comp D V S
      _ = D ∘L S + (D ∘L D_inv) ∘L (V ∘L S) := by rw [hD₁, one_def, id_comp]
      _ = D ∘L (S + (D_inv ∘L V) ∘L S) := by rw [comp_add, comp_assoc, comp_assoc]
      _ = D ∘L D_inv := by rw [h1]
      _ = 1 := hD₁
  have hRS : S = R := by
    calc
      S = (1 : E →L[𝕜] E) ∘L S := by rw [one_def, id_comp]
      _ = (R ∘L (D + V)) ∘L S := by rw [hR]
      _ = R ∘L ((D + V) ∘L S) := by rw [comp_assoc]
      _ = R := by rw [hDS, one_def, comp_id]
  rwa [← hRS]

end NeumannSeries

end ContinuousLinearMap

namespace PiLp

open _root_.ContinuousLinearMap

section CoordProjections

variable (𝕜 : Type*) {ι : Type*} [DecidableEq ι]
  (H : ι → Type*) [Semiring 𝕜]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, Module 𝕜 (H i)]

/-- Continuous linear coordinate inclusion `H i →L[𝕜] PiLp 2 H` sending `v` to the vector
supported at `i`. -/
@[expose] def singleL (i : ι) : H i →L[𝕜] PiLp 2 H :=
  (_root_.PiLp.continuousLinearEquiv 2 𝕜 H).symm.toContinuousLinearMap ∘L
    _root_.ContinuousLinearMap.single 𝕜 H i

/-- Coordinate projection `PiLp 2 H →L[𝕜] PiLp 2 H` onto the `i`-th summand. -/
@[expose] def projCoordL (i : ι) : PiLp 2 H →L[𝕜] PiLp 2 H :=
  singleL 𝕜 H i ∘L _root_.PiLp.proj 2 H i

/-- Definitional unfolding of `PaperLib.PiLp.singleL`. -/
theorem singleL_def (i : ι) :
    singleL 𝕜 H i =
      (_root_.PiLp.continuousLinearEquiv 2 𝕜 H).symm.toContinuousLinearMap ∘L
        _root_.ContinuousLinearMap.single 𝕜 H i := rfl

/-- Definitional unfolding of `PaperLib.PiLp.projCoordL`. -/
theorem projCoordL_def (i : ι) :
    projCoordL 𝕜 H i = singleL 𝕜 H i ∘L _root_.PiLp.proj 2 H i := rfl

/-- Coordinate evaluation of `PaperLib.PiLp.singleL`. -/
@[simp, grind =] theorem singleL_apply (i : ι) (v : H i) :
    singleL 𝕜 H i v = WithLp.toLp 2 (Pi.single i v) := rfl

/-- Coordinate evaluation of `PaperLib.PiLp.projCoordL`. -/
@[simp, grind =] theorem projCoordL_apply (i : ι) (x : PiLp 2 H) :
    projCoordL 𝕜 H i x = WithLp.toLp 2 (Pi.single i (x.ofLp i)) := rfl

/-- The coordinate projections on `PiLp 2 H` form a resolution of the identity when `ι` is
finite. -/
@[simp, grind =] theorem sum_projCoordL [Fintype ι] :
    (∑ i : ι, projCoordL 𝕜 H i) = 1 := by
  ext x j
  simp only [sum_apply, projCoordL_apply, WithLp.ofLp_sum, Finset.sum_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Coordinate projections onto distinct indices annihilate each other. -/
theorem projCoordL_mul_projCoordL_of_ne {i j : ι} (hij : i ≠ j) :
    projCoordL 𝕜 H i * projCoordL 𝕜 H j = 0 := by
  ext x k
  simp [projCoordL_apply, Pi.single_eq_of_ne hij]

/-- Each coordinate projection `projCoordL 𝕜 H i` is idempotent. -/
theorem isIdempotentElem_projCoordL (i : ι) :
    IsIdempotentElem (projCoordL 𝕜 H i) := by
  ext x k
  simp [projCoordL_apply]

end CoordProjections

end PiLp

end PaperLib
