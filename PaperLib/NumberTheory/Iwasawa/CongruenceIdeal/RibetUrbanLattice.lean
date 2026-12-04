/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

import Mathlib.Tactic.Ring

/-!
# Ribet's Lattice Rescaling, Block Trace Congruences, and Parahoric `H¹` Cocycles

This module formalizes the block-matrix lattice rescaling, pseudorepresentation cross-trace
congruence, and parahoric twisted 1-cocycle infrastructure underlying Ribet's non-split extension
lemma (K. A. Ribet, *Invent. Math.* 34 (1976), 151–162, Proposition 2.1) and the higher-depth
lattice construction of Urban and Skinner–Urban (E. Urban, *Duke Math. J.* 106 (2001), 485–525;
C. Skinner and E. Urban, *Invent. Math.* 195 (2014), 1–277, Part I, §4, Proposition 4.2 and
Theorem 4.3) on block matrix group representations `G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) K)ˣ` over a
discrete valuation ring `(R, π)` with fraction field `K`.

## Mathematical overview

1. **Block matrix decomposition and Ribet diagonal gauge conjugation**: for arbitrary finite index
   types `ι₁, ι₂` (covering `(1 + 1) = 2`-dimensional `GL₂` representations via `Unit ⊕ Unit` and
   `(2 + 2) = 4`-dimensional unitary `U(2, 2)` Galois representations via `Fin 2 ⊕ Fin 2`), we
   construct the diagonal block gauge group homomorphism `ribetGaugeHom : Kˣ →* GL(ι₁ ⊕ ι₂, K)`
   sending `u` to `fromBlocks 1 0 0 (u • 1)`, prove the exact conjugation law transforming
   `fromBlocks A B C D` into `fromBlocks A (u • B) (u⁻¹ • C) D`, lift `K`-representations
   stabilizing the standard `R`-lattice to `GL(ι₁ ⊕ ι₂, R)`, and establish minimal `π`-valuation
   lattice normalization over any discrete valuation ring `(R, π)`.
2. **Block trace congruence, separating elements, and generic irreducibility**: we prove the block
   trace identity (`trace_fromBlocks`, `trace_fromBlocks_mul_sub_diag`, `trace_rep_mul_sub_diag`)
   `trace (ρ(g * h)) - trace (A g * A h) - trace (D g * D h) = trace (B g * C h) +
   trace (B h * C g)`, gauge invariance (`gauge_rescaled_offDiag_mul_eq`) of `B g * C h`,
   extraction of individual block traces and asymmetric cross-traces
   `trace (B g * C h) ∈ Ideal.span {π ^ m}` via a block-separating element `g₀ ∈ G`,
   characterization of invariant subspaces `K^ι₁ ⊕ 0` and `0 ⊕ K^ι₂` by vanishing of `C` or `B`,
   and propagation of `trace (B₀ g * C h) ∈ Ideal.span {π ^ m}` to entrywise divisibility
   `π ^ m ∣ C h i j`.
3. **Parahoric reduction modulo `π^m`, twisted bimodule cocycles, and `groupCohomology.H1`**: inside
   the depth-`m` parahoric congruence subgroup `lowerCongruentSubgroup`, the diagonal blocks reduce
   modulo `Ideal.span {π ^ m}` to group homomorphisms `diagUpperModHom` and `diagLowerModHom`, the
   upper-right block satisfies `B(g * h) ≡ A(g) B(h) + B(g) D(h) (mod π^m)`, and right-multiplying
   by `D(g)⁻¹` identifies twisted cocycles and coboundaries with `groupCohomology.cocycles₁` and
   `groupCohomology.coboundaries₁` of `Hom(V₂, V₁)` in `groupCohomology.H1`.

## References

* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), no. 1, 1–277.
* H. Hida, *Elementary Theory of $L$-functions and Eisenstein Series*, London Mathematical
  Society Student Texts **26**, Cambridge University Press (1993).
-/

public noncomputable section

open Matrix IsLocalRing

namespace PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.Lattice

/-! ### 1. Block Matrix Decomposition, Ribet Gauge Rescaling, and DVR Lattice Normalization -/

section GaugeAndLattice

/-- Diagonal block gauge element `diag(1, u • 1)` in `(Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) A)ˣ` attached to a
unit `u : Aˣ` over any commutative ring `A`, bundled as a group homomorphism. -/
@[expose]
def ribetGaugeHom {ι₁ ι₂ A : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [CommRing A] : Aˣ →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) A)ˣ where
  toFun u :=
    { val := fromBlocks 1 0 0 (u.val • (1 : Matrix ι₂ ι₂ A))
      inv := fromBlocks 1 0 0 (u.inv • (1 : Matrix ι₂ ι₂ A))
      val_inv := by
        rw [fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, smul_smul, u.val_inv, one_smul, fromBlocks_one]
      inv_val := by
        rw [fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, smul_smul, u.inv_val, one_smul, fromBlocks_one] }
  map_one' := by
    apply Units.ext
    change fromBlocks 1 0 0 ((1 : A) • (1 : Matrix ι₂ ι₂ A)) = 1
    rw [one_smul, fromBlocks_one]
  map_mul' u v := by
    apply Units.ext
    change fromBlocks 1 0 0 ((u.val * v.val) • (1 : Matrix ι₂ ι₂ A)) =
      fromBlocks 1 0 0 (u.val • (1 : Matrix ι₂ ι₂ A)) *
        fromBlocks 1 0 0 (v.val • (1 : Matrix ι₂ ι₂ A))
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem val_ribetGaugeHom {ι₁ ι₂ A : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [CommRing A] (u : Aˣ) :
    (ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u).val =
      fromBlocks 1 0 0 (u.val • (1 : Matrix ι₂ ι₂ A)) :=
  rfl

theorem val_ribetGaugeHom_inv {ι₁ ι₂ A : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [CommRing A] (u : Aˣ) :
    ((ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u)⁻¹).val =
      fromBlocks 1 0 0 ((u⁻¹).val • (1 : Matrix ι₂ ι₂ A)) :=
  rfl

/-- Conjugating `fromBlocks A₁₁ B₁₂ C₂₁ D₂₂` on the right by `diag(1, u)` and on the left by
`diag(1, u)⁻¹` rescales the upper-right block by `u` and the lower-left block by `u⁻¹`. -/
theorem ribetGaugeHom_inv_conj_fromBlocks {ι₁ ι₂ A : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing A] (u : Aˣ)
    (A₁₁ : Matrix ι₁ ι₁ A) (B₁₂ : Matrix ι₁ ι₂ A)
    (C₂₁ : Matrix ι₂ ι₁ A) (D₂₂ : Matrix ι₂ ι₂ A) :
    ((ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u)⁻¹).val *
        fromBlocks A₁₁ B₁₂ C₂₁ D₂₂ *
        (ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u).val =
      fromBlocks A₁₁ (u.val • B₁₂) ((u⁻¹).val • C₂₁) D₂₂ := by
  rw [val_ribetGaugeHom, val_ribetGaugeHom_inv, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmul : u.val * (u⁻¹).val = 1 := Units.mul_inv u
  rw [hmul, one_smul]

/-- Conjugating `fromBlocks A₁₁ B₁₂ C₂₁ D₂₂` on the left by `diag(1, u)` and on the right by
`diag(1, u)⁻¹` rescales the upper-right block by `u⁻¹` and the lower-left block by `u`. -/
theorem ribetGaugeHom_conj_fromBlocks {ι₁ ι₂ A : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing A] (u : Aˣ)
    (A₁₁ : Matrix ι₁ ι₁ A) (B₁₂ : Matrix ι₁ ι₂ A)
    (C₂₁ : Matrix ι₂ ι₁ A) (D₂₂ : Matrix ι₂ ι₂ A) :
    (ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u).val *
        fromBlocks A₁₁ B₁₂ C₂₁ D₂₂ *
        ((ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u)⁻¹).val =
      fromBlocks A₁₁ ((u⁻¹).val • B₁₂) (u.val • C₂₁) D₂₂ := by
  have h := ribetGaugeHom_inv_conj_fromBlocks (ι₁ := ι₁) (ι₂ := ι₂) u⁻¹ A₁₁ B₁₂ C₂₁ D₂₂
  rw [map_inv, inv_inv] at h
  exact h

/-- Over a commutative ring `R` with fraction field `K`, any nonzero element `π ≠ 0` defines an
invertible scalar `uniformizerUnit K hπ : Kˣ` in `K`. -/
@[expose]
def uniformizerUnit {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {π : R} (hπ : π ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap R K π) (by
    intro h0
    exact hπ ((IsFractionRing.to_map_eq_zero_iff (R := R) (K := K)).mp h0))

theorem val_uniformizerUnit {R : Type*} [CommRing R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] {π : R} (hπ : π ≠ 0) :
    (uniformizerUnit K hπ).val = algebraMap R K π :=
  rfl

/-- Ribet's `diag(1, π^k)` lattice-rescaling gauge element in `(Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) K)ˣ`
for `k : ℤ` and a uniformizer (or nonzero element) `π` of `R`. -/
@[expose]
def ribetUniformizerGauge {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [CommRing R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] {π : R} (hπ : π ≠ 0) (k : ℤ) :
    (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) K)ˣ :=
  ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) (uniformizerUnit K hπ ^ k)

/-- Conjugating an `R`-block matrix over `K` by `ribetUniformizerGauge K hπ k` rescales `B` by
`π ^ k` and `C` by `(π ^ k)⁻¹`. -/
theorem ribetUniformizerGauge_inv_conj_map {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] {π : R} (hπ : π ≠ 0) (k : ℕ)
    (A₁₁ : Matrix ι₁ ι₁ R) (B₁₂ : Matrix ι₁ ι₂ R)
    (C₂₁ : Matrix ι₂ ι₁ R) (D₂₂ : Matrix ι₂ ι₂ R) :
    ((ribetUniformizerGauge (ι₁ := ι₁) (ι₂ := ι₂) K hπ (k : ℤ))⁻¹).val *
        (fromBlocks A₁₁ B₁₂ C₂₁ D₂₂).map (algebraMap R K) *
        (ribetUniformizerGauge (ι₁ := ι₁) (ι₂ := ι₂) K hπ (k : ℤ)).val =
      fromBlocks (A₁₁.map (algebraMap R K))
        ((algebraMap R K π ^ k) • B₁₂.map (algebraMap R K))
        (((algebraMap R K π)⁻¹ ^ k) • C₂₁.map (algebraMap R K))
        (D₂₂.map (algebraMap R K)) := by
  rw [ribetUniformizerGauge, zpow_natCast, fromBlocks_map, ribetGaugeHom_inv_conj_fromBlocks]
  simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, val_uniformizerUnit, inv_pow]

/-- Exact integral multiplicativity of lower-rescaled block matrices: when `C₁ = π ^ k • C₁₀` and
`C₂ = π ^ k • C₂₀`, rescaling `(Bᵢ, Cᵢ) ↦ (π ^ k • Bᵢ, Cᵢ₀)` commutes with matrix multiplication
directly over any commutative ring `R`. -/
theorem fromBlocks_lowerRescaled_mul {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [CommRing R]
    (π : R) (k : ℕ) (A₁ A₂ : Matrix ι₁ ι₁ R) (B₁ B₂ : Matrix ι₁ ι₂ R)
    (C₁₀ C₂₀ : Matrix ι₂ ι₁ R) (D₁ D₂ : Matrix ι₂ ι₂ R) :
    fromBlocks A₁ ((π ^ k) • B₁) C₁₀ D₁ * fromBlocks A₂ ((π ^ k) • B₂) C₂₀ D₂ =
      fromBlocks
        (A₁ * A₂ + (B₁ * ((π ^ k) • C₂₀)))
        ((π ^ k) • (A₁ * B₂ + B₁ * D₂))
        (C₁₀ * A₂ + D₁ * C₂₀)
        (((π ^ k) • C₁₀) * B₂ + D₁ * D₂) := by
  rw [fromBlocks_multiply]
  congr 1
  · rw [Matrix.smul_mul, Matrix.mul_smul]
  · rw [Matrix.mul_smul, Matrix.smul_mul, smul_add]
  · rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Symmetric exact integral multiplicativity of upper-rescaled block matrices: when
`B₁ = π ^ k • B₁₀` and `B₂ = π ^ k • B₂₀`, rescaling `(Bᵢ, Cᵢ) ↦ (Bᵢ₀, π ^ k • Cᵢ)` commutes with
matrix multiplication directly over `R`. -/
theorem fromBlocks_upperRescaled_mul {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [CommRing R]
    (π : R) (k : ℕ) (A₁ A₂ : Matrix ι₁ ι₁ R) (B₁₀ B₂₀ : Matrix ι₁ ι₂ R)
    (C₁ C₂ : Matrix ι₂ ι₁ R) (D₁ D₂ : Matrix ι₂ ι₂ R) :
    fromBlocks A₁ B₁₀ ((π ^ k) • C₁) D₁ * fromBlocks A₂ B₂₀ ((π ^ k) • C₂) D₂ =
      fromBlocks
        (A₁ * A₂ + (((π ^ k) • B₁₀) * C₂))
        (A₁ * B₂₀ + B₁₀ * D₂)
        ((π ^ k) • (C₁ * A₂ + D₁ * C₂))
        (C₁ * ((π ^ k) • B₂₀) + D₁ * D₂) := by
  rw [fromBlocks_multiply]
  congr 1
  · rw [Matrix.mul_smul, Matrix.smul_mul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_add]
  · rw [Matrix.smul_mul, Matrix.mul_smul]

/-- Any group representation `ρ_K : G →* (Matrix n n K)ˣ` over the fraction field `K` of `R` whose
matrix entries lie in `algebraMap R K` for every `g : G` lifts to an integral representation
`G →* (Matrix n n R)ˣ`. -/
@[expose]
def liftIntegralMatrixRep {G R K n : Type*} [Group G] [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Fintype n] [DecidableEq n]
    (ρ_K : G →* (Matrix n n K)ˣ)
    (hInt : ∀ g : G, ∃ M : Matrix n n R, (ρ_K g).val = M.map (algebraMap R K)) :
    G →* (Matrix n n R)ˣ where
  toFun g :=
    { val := (hInt g).choose
      inv := (hInt g⁻¹).choose
      val_inv := by
        apply Matrix.map_injective (f := algebraMap R K) (IsFractionRing.injective R K)
        change ((hInt g).choose * (hInt g⁻¹).choose).map (algebraMap R K) =
          (1 : Matrix n n R).map (algebraMap R K)
        rw [Matrix.map_mul, ← (hInt g).choose_spec, ← (hInt g⁻¹).choose_spec, ← Units.val_mul,
          ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        exact (Matrix.map_one (algebraMap R K) (map_zero _) (map_one _)).symm
      inv_val := by
        apply Matrix.map_injective (f := algebraMap R K) (IsFractionRing.injective R K)
        change ((hInt g⁻¹).choose * (hInt g).choose).map (algebraMap R K) =
          (1 : Matrix n n R).map (algebraMap R K)
        rw [Matrix.map_mul, ← (hInt g⁻¹).choose_spec, ← (hInt g).choose_spec, ← Units.val_mul,
          ← map_mul, inv_mul_cancel, map_one, Units.val_one]
        exact (Matrix.map_one (algebraMap R K) (map_zero _) (map_one _)).symm }
  map_one' := by
    apply Units.ext
    apply Matrix.map_injective (f := algebraMap R K) (IsFractionRing.injective R K)
    change ((hInt 1).choose).map (algebraMap R K) =
      (1 : Matrix n n R).map (algebraMap R K)
    rw [← (hInt 1).choose_spec, map_one, Units.val_one]
    exact (Matrix.map_one (algebraMap R K) (map_zero _) (map_one _)).symm
  map_mul' g h := by
    apply Units.ext
    apply Matrix.map_injective (f := algebraMap R K) (IsFractionRing.injective R K)
    change ((hInt (g * h)).choose).map (algebraMap R K) =
      ((hInt g).choose * (hInt h).choose).map (algebraMap R K)
    rw [Matrix.map_mul, ← (hInt (g * h)).choose_spec,
      ← (hInt g).choose_spec, ← (hInt h).choose_spec, map_mul, Units.val_mul]

theorem map_val_liftIntegralMatrixRep {G R K n : Type*} [Group G] [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Fintype n] [DecidableEq n]
    (ρ_K : G →* (Matrix n n K)ˣ)
    (hInt : ∀ g : G, ∃ M : Matrix n n R, (ρ_K g).val = M.map (algebraMap R K))
    (g : G) :
    ((liftIntegralMatrixRep ρ_K hInt g).val).map (algebraMap R K) = (ρ_K g).val := by
  have hval : (liftIntegralMatrixRep ρ_K hInt g).val = (hInt g).choose := rfl
  rw [hval, ← (hInt g).choose_spec]

/-- Rescaled block matrix `fromBlocks A (B₀) (π ^ k • C) D` attached to `ρ(g)` and `B₀(g)`. -/
@[expose]
def rescaleUpperBlockMat {G R ι₁ ι₂ : Type*} [CommRing R]
    (π : R) (k : ℕ) (ρ : G → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) (B₀ : G → Matrix ι₁ ι₂ R) (g : G) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  fromBlocks (ρ g).toBlocks₁₁ (B₀ g) ((π ^ k) • (ρ g).toBlocks₂₁) (ρ g).toBlocks₂₂

private theorem rescaleUpperBlockMat_mul {G R ι₁ ι₂ : Type*} [Group G] [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (π : R) (k : ℕ)
    (ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ) (B₀ : G → Matrix ι₁ ι₂ R)
    (hB : ∀ g : G, (ρ g).val.toBlocks₁₂ = (π ^ k) • B₀ g)
    (h_mul : ∀ g h : G,
      B₀ (g * h) = (ρ g).val.toBlocks₁₁ * B₀ h + B₀ g * (ρ h).val.toBlocks₂₂)
    (x y : G) :
    rescaleUpperBlockMat π k (fun g ↦ (ρ g).val) B₀ x *
        rescaleUpperBlockMat π k (fun g ↦ (ρ g).val) B₀ y =
      rescaleUpperBlockMat π k (fun g ↦ (ρ g).val) B₀ (x * y) := by
  have hxy : (ρ (x * y)).val = (ρ x).val * (ρ y).val := by
    rw [map_mul, Units.val_mul]
  have hprod : (ρ x).val * (ρ y).val =
      fromBlocks
        ((ρ x).val.toBlocks₁₁ * (ρ y).val.toBlocks₁₁ +
          (((π ^ k) • B₀ x) * (ρ y).val.toBlocks₂₁))
        ((ρ x).val.toBlocks₁₁ * ((π ^ k) • B₀ y) +
          ((π ^ k) • B₀ x) * (ρ y).val.toBlocks₂₂)
        ((ρ x).val.toBlocks₂₁ * (ρ y).val.toBlocks₁₁ +
          (ρ x).val.toBlocks₂₂ * (ρ y).val.toBlocks₂₁)
        ((ρ x).val.toBlocks₂₁ * ((π ^ k) • B₀ y) +
          (ρ x).val.toBlocks₂₂ * (ρ y).val.toBlocks₂₂) := by
    conv_lhs =>
      rw [← fromBlocks_toBlocks (ρ x).val, ← fromBlocks_toBlocks (ρ y).val, hB x, hB y,
        fromBlocks_multiply]
  dsimp only [rescaleUpperBlockMat]
  rw [fromBlocks_upperRescaled_mul, ← h_mul x y]
  have h₁₁ := congrArg Matrix.toBlocks₁₁ (hxy.trans hprod)
  have h₂₁ := congrArg Matrix.toBlocks₂₁ (hxy.trans hprod)
  have h₂₂ := congrArg Matrix.toBlocks₂₂ (hxy.trans hprod)
  simp only [toBlocks_fromBlocks₁₁] at h₁₁
  simp only [toBlocks_fromBlocks₂₁] at h₂₁
  simp only [toBlocks_fromBlocks₂₂] at h₂₂
  rw [← h₁₁, ← h₂₁, ← h₂₂]

private theorem rescaleUpperBlockMat_one {G R ι₁ ι₂ : Type*} [Group G] [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (π : R) (k : ℕ)
    (ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ) (B₀ : G → Matrix ι₁ ι₂ R)
    (h_one : B₀ 1 = 0) :
    rescaleUpperBlockMat π k (fun g ↦ (ρ g).val) B₀ 1 = 1 := by
  dsimp only [rescaleUpperBlockMat]
  rw [map_one, Units.val_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, h_one, smul_zero]

/-- Given an integral block representation `ρ : G →* GL(ι₁ ⊕ ι₂, R)` whose upper-right block
satisfies `(ρ g).val.toBlocks₁₂ = π ^ k • B₀ g` for all `g : G`, rescaling `(B, C)` to
`(B₀, π ^ k • C)` produces a new integral group representation `G →* GL(ι₁ ⊕ ι₂, R)`. -/
@[expose]
def rescaleUpperBlockRep {G R ι₁ ι₂ : Type*} [Group G] [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (π : R) (k : ℕ)
    (ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ) (B₀ : G → Matrix ι₁ ι₂ R)
    (hB : ∀ g : G, (ρ g).val.toBlocks₁₂ = (π ^ k) • B₀ g)
    (h_one : B₀ 1 = 0)
    (h_mul : ∀ g h : G,
      B₀ (g * h) = (ρ g).val.toBlocks₁₁ * B₀ h + B₀ g * (ρ h).val.toBlocks₂₂) :
    G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ where
  toFun g :=
    { val := rescaleUpperBlockMat π k (fun x ↦ (ρ x).val) B₀ g
      inv := rescaleUpperBlockMat π k (fun x ↦ (ρ x).val) B₀ g⁻¹
      val_inv := by
        rw [rescaleUpperBlockMat_mul π k ρ B₀ hB h_mul, mul_inv_cancel,
          rescaleUpperBlockMat_one π k ρ B₀ h_one]
      inv_val := by
        rw [rescaleUpperBlockMat_mul π k ρ B₀ hB h_mul, inv_mul_cancel,
          rescaleUpperBlockMat_one π k ρ B₀ h_one] }
  map_one' := by
    apply Units.ext
    exact rescaleUpperBlockMat_one π k ρ B₀ h_one
  map_mul' g h := by
    apply Units.ext
    exact (rescaleUpperBlockMat_mul π k ρ B₀ hB h_mul g h).symm

/-- Over an integral domain `R`, the hypotheses `B₀ 1 = 0` and `B₀(g * h) = A(g) B₀(h) + B₀(g) D(h)`
in `rescaleUpperBlockRep` hold automatically whenever `π ≠ 0` and `B(g) = π ^ k • B₀(g)`. -/
@[expose]
def rescaleUpperBlockRepOfDomain {G R ι₁ ι₂ : Type*} [Group G] [CommRing R] [IsDomain R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {π : R}
    (hπ : π ≠ 0) (k : ℕ) (ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ)
    (B₀ : G → Matrix ι₁ ι₂ R)
    (hB : ∀ g : G, (ρ g).val.toBlocks₁₂ = (π ^ k) • B₀ g) :
    G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ :=
  rescaleUpperBlockRep π k ρ B₀ hB
    (by
      ext i j
      apply mul_left_cancel₀ (pow_ne_zero k hπ)
      have h1 : (ρ 1).val.toBlocks₁₂ = 0 := by
        rw [map_one, Units.val_one, ← fromBlocks_one, toBlocks_fromBlocks₁₂]
      have hij := congrFun (congrFun (hB 1) i) j
      rw [h1] at hij
      simpa only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, mul_zero] using hij.symm)
    (by
      intro g h
      ext i j
      apply mul_left_cancel₀ (pow_ne_zero k hπ)
      have hgh : (ρ (g * h)).val.toBlocks₁₂ =
          (ρ g).val.toBlocks₁₁ * (ρ h).val.toBlocks₁₂ +
            (ρ g).val.toBlocks₁₂ * (ρ h).val.toBlocks₂₂ := by
        rw [map_mul, Units.val_mul]
        conv_lhs =>
          rw [← fromBlocks_toBlocks (ρ g).val, ← fromBlocks_toBlocks (ρ h).val,
            fromBlocks_multiply, toBlocks_fromBlocks₁₂]
      rw [hB (g * h), hB g, hB h, Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at hgh
      simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hgh i) j)

theorem val_rescaleUpperBlockRepOfDomain {G R ι₁ ι₂ : Type*} [Group G] [CommRing R] [IsDomain R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {π : R}
    (hπ : π ≠ 0) (k : ℕ) (ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ)
    (B₀ : G → Matrix ι₁ ι₂ R)
    (hB : ∀ g : G, (ρ g).val.toBlocks₁₂ = (π ^ k) • B₀ g) (g : G) :
    (rescaleUpperBlockRepOfDomain hπ k ρ B₀ hB g).val =
      fromBlocks (ρ g).val.toBlocks₁₁ (B₀ g) ((π ^ k) • (ρ g).val.toBlocks₂₁)
        (ρ g).val.toBlocks₂₂ :=
  rfl

/-- Minimal `π`-valuation rescaling theorem over a discrete valuation ring `(R, π)`: if an integral
representation `ρ : G →* GL(ι₁ ⊕ ι₂, R)` has a non-vanishing upper-right block `B(g) ≠ 0` for some
`g ∈ G`, there exists a natural number `r` and an integral representation `ρ' : G →* GL(ι₁ ⊕ ι₂, R)`
conjugate to `ρ` over `K` via `ribetUniformizerGauge` whose upper-right block `B₀` has minimal
`π`-valuation `0` (`∃ g₁ i₀ j₀, ¬ (π ∣ B₀ g₁ i₀ j₀)`) and lower-left block equals `π ^ r • C`. -/
theorem exists_minimal_upperValuation_rescaling {G R K ι₁ ι₂ : Type*} [Group G] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {π : R}
    (hπ : Irreducible π) (ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ)
    (hB_ne : ∃ g : G, (ρ g).val.toBlocks₁₂ ≠ 0) :
    ∃ (r : ℕ) (B₀ : G → Matrix ι₁ ι₂ R)
      (hB : ∀ g : G, (ρ g).val.toBlocks₁₂ = (π ^ r) • B₀ g),
      (∃ (g₁ : G) (i₀ : ι₁) (j₀ : ι₂), ¬ (π ∣ B₀ g₁ i₀ j₀)) ∧
      (∀ g : G,
        ((rescaleUpperBlockRepOfDomain hπ.ne_zero r ρ B₀ hB g).val).map (algebraMap R K) =
          (ribetUniformizerGauge (ι₁ := ι₁) (ι₂ := ι₂) K hπ.ne_zero (r : ℤ)).val *
            ((ρ g).val.map (algebraMap R K)) *
            ((ribetUniformizerGauge (ι₁ := ι₁) (ι₂ := ι₂) K hπ.ne_zero (r : ℤ))⁻¹).val) := by
  classical
  have hex : ∃ n : ℕ, ∃ (g : G) (i : ι₁) (j : ι₂),
      (ρ g).val.toBlocks₁₂ i j ≠ 0 ∧
        IsDiscreteValuationRing.addVal R ((ρ g).val.toBlocks₁₂ i j) = (n : ℕ∞) := by
    obtain ⟨g, hg⟩ := hB_ne
    have hne_entry : ∃ (i : ι₁) (j : ι₂), (ρ g).val.toBlocks₁₂ i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hg
      ext i j
      exact hall i j
    obtain ⟨i, j, hij⟩ := hne_entry
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hij hπ
    refine ⟨n, g, i, j, hij, ?_⟩
    rw [hu, IsDiscreteValuationRing.addVal_def' u hπ n]
  let r : ℕ := Nat.find hex
  have hr_spec := Nat.find_spec hex
  have hdvd_all : ∀ (g : G) (i : ι₁) (j : ι₂), π ^ r ∣ (ρ g).val.toBlocks₁₂ i j := by
    intro g i j
    by_cases hij : (ρ g).val.toBlocks₁₂ i j = 0
    · rw [hij]
      exact dvd_zero _
    · obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hij hπ
      have hval : IsDiscreteValuationRing.addVal R ((ρ g).val.toBlocks₁₂ i j) = (n : ℕ∞) := by
        rw [hu, IsDiscreteValuationRing.addVal_def' u hπ n]
      have hr_le : r ≤ n := Nat.find_min' hex ⟨g, i, j, hij, hval⟩
      rw [hu]
      exact dvd_mul_of_dvd_right (pow_dvd_pow π hr_le) u.val
  let B₀ : G → Matrix ι₁ ι₂ R := fun g ↦ Matrix.of fun i j ↦ (hdvd_all g i j).choose
  have hB : ∀ g : G, (ρ g).val.toBlocks₁₂ = (π ^ r) • B₀ g := by
    intro g
    ext i j
    exact (hdvd_all g i j).choose_spec
  refine ⟨r, B₀, hB, ?_, ?_⟩
  · obtain ⟨g₁, i₀, j₀, _, hval₁⟩ := hr_spec
    refine ⟨g₁, i₀, j₀, ?_⟩
    rintro ⟨q, hq⟩
    have hentry : (ρ g₁).val.toBlocks₁₂ i₀ j₀ = π ^ (r + 1) * q := by
      have hb := congrFun (congrFun (hB g₁) i₀) j₀
      simp only [Matrix.smul_apply, smul_eq_mul] at hb
      rw [hb, hq, pow_succ, mul_assoc]
    have hle : ((r + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal R ((ρ g₁).val.toBlocks₁₂ i₀ j₀) := by
      rw [← TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
        hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨q, hentry⟩
    rw [hval₁, Nat.cast_le] at hle
    omega
  · intro g
    have hconj :
        (ribetUniformizerGauge (ι₁ := ι₁) (ι₂ := ι₂) K hπ.ne_zero (r : ℤ)).val *
          ((ρ g).val.map (algebraMap R K)) *
          ((ribetUniformizerGauge (ι₁ := ι₁) (ι₂ := ι₂) K hπ.ne_zero (r : ℤ))⁻¹).val =
        fromBlocks ((ρ g).val.toBlocks₁₁.map (algebraMap R K))
          (((algebraMap R K π)⁻¹ ^ r) • (ρ g).val.toBlocks₁₂.map (algebraMap R K))
          ((algebraMap R K π ^ r) • (ρ g).val.toBlocks₂₁.map (algebraMap R K))
          ((ρ g).val.toBlocks₂₂.map (algebraMap R K)) := by
      conv_lhs => rw [← fromBlocks_toBlocks (ρ g).val]
      rw [ribetUniformizerGauge, zpow_natCast, fromBlocks_map, ribetGaugeHom_conj_fromBlocks]
      simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, val_uniformizerUnit, inv_pow]
    rw [hconj, val_rescaleUpperBlockRepOfDomain, fromBlocks_map]
    rw [fromBlocks_inj]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · rw [hB g]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
      have hπK : algebraMap R K π ≠ 0 := by
        intro h0
        exact hπ.ne_zero ((IsFractionRing.to_map_eq_zero_iff (R := R) (K := K)).mp h0)
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero r hπK), one_mul]
    · ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]

end GaugeAndLattice

/-! ### 2. Block Trace Identity, Separating Elements, and Generic Irreducibility -/

section TraceAndIrreducibility

/-- Additivity of matrix trace across `fromBlocks A B C D`: the trace equals `trace A + trace D`. -/
theorem trace_fromBlocks {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [AddCommMonoid R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    Matrix.trace (fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂]

/-- Block trace identity for a product of two block matrices: subtracting the diagonal block
product traces leaves the sum of the two off-diagonal cross-traces `trace (B₁ * C₂) +
trace (C₁ * B₂)`. -/
theorem trace_fromBlocks_mul_sub_diag {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Ring R]
    (A₁ A₂ : Matrix ι₁ ι₁ R) (B₁ B₂ : Matrix ι₁ ι₂ R)
    (C₁ C₂ : Matrix ι₂ ι₁ R) (D₁ D₂ : Matrix ι₂ ι₂ R) :
    Matrix.trace (fromBlocks A₁ B₁ C₁ D₁ * fromBlocks A₂ B₂ C₂ D₂) -
        Matrix.trace (A₁ * A₂) - Matrix.trace (D₁ * D₂) =
      Matrix.trace (B₁ * C₂) + Matrix.trace (C₁ * B₂) := by
  rw [fromBlocks_multiply, trace_fromBlocks, Matrix.trace_add, Matrix.trace_add]
  abel

/-- Block trace identity for any multiplicative block representation `ρ(g * h) = ρ(g) * ρ(h)` over
a commutative ring `R`, rewriting `trace (C g * B h) = trace (B h * C g)`. -/
theorem trace_rep_mul_sub_diag {G R ι₁ ι₂ : Type*} [Mul G] [CommRing R]
    [Fintype ι₁] [Fintype ι₂]
    (A : G → Matrix ι₁ ι₁ R) (B : G → Matrix ι₁ ι₂ R)
    (C : G → Matrix ι₂ ι₁ R) (D : G → Matrix ι₂ ι₂ R)
    (hmul : ∀ g h : G,
      fromBlocks (A (g * h)) (B (g * h)) (C (g * h)) (D (g * h)) =
        fromBlocks (A g) (B g) (C g) (D g) * fromBlocks (A h) (B h) (C h) (D h))
    (g h : G) :
    Matrix.trace (fromBlocks (A (g * h)) (B (g * h)) (C (g * h)) (D (g * h))) -
        Matrix.trace (A g * A h) - Matrix.trace (D g * D h) =
      Matrix.trace (B g * C h) + Matrix.trace (B h * C g) := by
  rw [hmul g h, trace_fromBlocks_mul_sub_diag, Matrix.trace_mul_comm (C g) (B h)]

/-- Gauge invariance of the off-diagonal block product `B g * C h` under conjugation by
`ribetGaugeHom u` for any unit `u : Aˣ`. -/
theorem gauge_rescaled_offDiag_mul_eq {ι₁ ι₂ A : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing A] (u : Aˣ)
    (M N : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) A) :
    (((ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u)⁻¹).val * M *
        (ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u).val).toBlocks₁₂ *
      (((ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u)⁻¹).val * N *
        (ribetGaugeHom (ι₁ := ι₁) (ι₂ := ι₂) u).val).toBlocks₂₁ =
      M.toBlocks₁₂ * N.toBlocks₂₁ := by
  conv_lhs =>
    rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N,
      ribetGaugeHom_inv_conj_fromBlocks, ribetGaugeHom_inv_conj_fromBlocks,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul]

/-- Predicate that a distinguished element `g₀ ∈ G` (such as complex conjugation in unitary Galois
representations) acts block-diagonally with scalar eigenvalues `α₁, α₂ ∈ R` whose difference
`α₁ - α₂` is a unit in `R`. -/
structure IsBlockSeparatingElem {G R ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [CommRing R]
    (M : G → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) (g₀ : G) (α₁ α₂ : R) : Prop where
  /-- Upper-left block at `g₀` is `α₁ • 1`. -/
  toBlocks₁₁_eq : (M g₀).toBlocks₁₁ = α₁ • (1 : Matrix ι₁ ι₁ R)
  /-- Upper-right block vanishes at `g₀`. -/
  toBlocks₁₂_eq : (M g₀).toBlocks₁₂ = 0
  /-- Lower-left block vanishes at `g₀`. -/
  toBlocks₂₁_eq : (M g₀).toBlocks₂₁ = 0
  /-- Lower-right block at `g₀` is `α₂ • 1`. -/
  toBlocks₂₂_eq : (M g₀).toBlocks₂₂ = α₂ • (1 : Matrix ι₂ ι₂ R)
  /-- Residual Schur separation: `α₁ - α₂` is invertible in `R`. -/
  isUnit_sub : IsUnit (α₁ - α₂)

/-- Individual block trace extraction from `trace (M g)` and `trace (M (g₀ * g))` using a
block-separating element `g₀`. -/
theorem sepElem_mul_trace_blocks {G R ι₁ ι₂ : Type*} [Mul G] [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M : G → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (hmul : ∀ x y : G, M (x * y) = M x * M y)
    {g₀ : G} {α₁ α₂ : R} (hsep : IsBlockSeparatingElem M g₀ α₁ α₂) (g : G) :
    (α₁ - α₂) * Matrix.trace (M g).toBlocks₁₁ =
        Matrix.trace (M (g₀ * g)) - α₂ * Matrix.trace (M g) ∧
      (α₁ - α₂) * Matrix.trace (M g).toBlocks₂₂ =
        α₁ * Matrix.trace (M g) - Matrix.trace (M (g₀ * g)) := by
  have hg₀ : M g₀ = fromBlocks (α₁ • 1) 0 0 (α₂ • 1) := by
    rw [← fromBlocks_toBlocks (M g₀), hsep.toBlocks₁₁_eq, hsep.toBlocks₁₂_eq,
      hsep.toBlocks₂₁_eq, hsep.toBlocks₂₂_eq]
  have hprod : M (g₀ * g) =
      fromBlocks (α₁ • (M g).toBlocks₁₁) (α₁ • (M g).toBlocks₁₂)
        (α₂ • (M g).toBlocks₂₁) (α₂ • (M g).toBlocks₂₂) := by
    rw [hmul g₀ g, hg₀]
    conv_lhs => rw [← fromBlocks_toBlocks (M g)]
    rw [fromBlocks_multiply]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
  have htr1 : Matrix.trace (M g) =
      Matrix.trace (M g).toBlocks₁₁ + Matrix.trace (M g).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (M g), trace_fromBlocks]
  have htr2 : Matrix.trace (M (g₀ * g)) =
      α₁ * Matrix.trace (M g).toBlocks₁₁ + α₂ * Matrix.trace (M g).toBlocks₂₂ := by
    rw [hprod, trace_fromBlocks, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  rw [htr1, htr2]
  constructor
  · ring
  · ring

/-- Asymmetric cross-trace isolation: if `g₀` is a block-separating element and the symmetrized
cross-trace `trace (B x * C y) + trace (C x * B y)` lies in an ideal `I` (such as
`Ideal.span {π ^ m}`) for all `x, y ∈ G`, then every individual cross-trace `trace (B g * C h)`
lies in `I`. -/
theorem trace_upper_mul_lower_mem_of_symm {G R ι₁ ι₂ : Type*} [Mul G] [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M : G → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (hmul : ∀ x y : G, M (x * y) = M x * M y)
    {g₀ : G} {α₁ α₂ : R} (hsep : IsBlockSeparatingElem M g₀ α₁ α₂)
    {I : Ideal R}
    (hsymm : ∀ x y : G,
      Matrix.trace ((M x).toBlocks₁₂ * (M y).toBlocks₂₁) +
        Matrix.trace ((M x).toBlocks₂₁ * (M y).toBlocks₁₂) ∈ I)
    (g h : G) :
    Matrix.trace ((M g).toBlocks₁₂ * (M h).toBlocks₂₁) ∈ I := by
  have hg₀ : M g₀ = fromBlocks (α₁ • 1) 0 0 (α₂ • 1) := by
    rw [← fromBlocks_toBlocks (M g₀), hsep.toBlocks₁₁_eq, hsep.toBlocks₁₂_eq,
      hsep.toBlocks₂₁_eq, hsep.toBlocks₂₂_eq]
  have hprod : M (g₀ * g) =
      fromBlocks (α₁ • (M g).toBlocks₁₁) (α₁ • (M g).toBlocks₁₂)
        (α₂ • (M g).toBlocks₂₁) (α₂ • (M g).toBlocks₂₂) := by
    rw [hmul g₀ g, hg₀]
    conv_lhs => rw [← fromBlocks_toBlocks (M g)]
    rw [fromBlocks_multiply]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
  have hB : (M (g₀ * g)).toBlocks₁₂ = α₁ • (M g).toBlocks₁₂ := by
    rw [hprod, toBlocks_fromBlocks₁₂]
  have hC : (M (g₀ * g)).toBlocks₂₁ = α₂ • (M g).toBlocks₂₁ := by
    rw [hprod, toBlocks_fromBlocks₂₁]
  have h1 := hsymm g h
  have h2 := hsymm (g₀ * g) h
  rw [hB, hC, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul] at h2
  have hdiff : (α₁ - α₂) * Matrix.trace ((M g).toBlocks₁₂ * (M h).toBlocks₂₁) ∈ I := by
    have hmem := I.sub_mem h2 (I.mul_mem_left α₂ h1)
    convert hmem using 1
    ring
  obtain ⟨u, hu⟩ := hsep.isUnit_sub
  rw [← hu] at hdiff
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using I.mul_mem_left (u⁻¹).val hdiff

/-- Rank `(1 + 1)` Eisenstein character-sum trace congruence theorem: if `ι₁, ι₂` are singletons,
`g₀` separates blocks with eigenvalues `(α₁, α₂)`, and `trace (M x) - χ₁ x - χ₂ x ∈ I` for two
multiplicative characters `χ₁, χ₂ : G →* R` agreeing with `(α₁, α₂)` at `g₀`, then `A g - χ₁ g • 1`,
`D g - χ₂ g • 1`, and every cross-trace `trace (B g * C h)` lie in `I`. -/
theorem rankOne_traceCongruence_cross_mem {G R ι₁ ι₂ : Type*} [Monoid G] [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Unique ι₁] [Unique ι₂]
    (M : G → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (hmul : ∀ x y : G, M (x * y) = M x * M y)
    {g₀ : G} {α₁ α₂ : R} (hsep : IsBlockSeparatingElem M g₀ α₁ α₂)
    (χ₁ χ₂ : G →* R) (I : Ideal R)
    (hχ₁ : χ₁ g₀ = α₁) (hχ₂ : χ₂ g₀ = α₂)
    (htr : ∀ x : G, Matrix.trace (M x) - (χ₁ x + χ₂ x) ∈ I) :
    (∀ g : G, (M g).toBlocks₁₁ default default - χ₁ g ∈ I) ∧
      (∀ g : G, (M g).toBlocks₂₂ default default - χ₂ g ∈ I) ∧
      (∀ g h : G, Matrix.trace ((M g).toBlocks₁₂ * (M h).toBlocks₂₁) ∈ I) := by
  have htr₁₁ : ∀ X : Matrix ι₁ ι₁ R, Matrix.trace X = X default default := by
    intro X
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Finset.sum_singleton]
  have htr₂₂ : ∀ Y : Matrix ι₂ ι₂ R, Matrix.trace Y = Y default default := by
    intro Y
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Finset.sum_singleton]
  obtain ⟨u, hu⟩ := hsep.isUnit_sub
  have ha : ∀ g : G, (M g).toBlocks₁₁ default default - χ₁ g ∈ I := by
    intro g
    have hsep_g := (sepElem_mul_trace_blocks M hmul hsep g).1
    rw [htr₁₁] at hsep_g
    have h1 := htr g
    have h2 := htr (g₀ * g)
    rw [map_mul, map_mul, hχ₁, hχ₂] at h2
    have hcomb : (α₁ - α₂) * ((M g).toBlocks₁₁ default default - χ₁ g) ∈ I := by
      have hm := I.sub_mem h2 (I.mul_mem_left α₂ h1)
      have heq : (Matrix.trace (M (g₀ * g)) - (α₁ * χ₁ g + α₂ * χ₂ g)) -
          α₂ * (Matrix.trace (M g) - (χ₁ g + χ₂ g)) =
          (Matrix.trace (M (g₀ * g)) - α₂ * Matrix.trace (M g)) - (α₁ - α₂) * χ₁ g := by ring
      rw [heq, ← hsep_g, ← mul_sub] at hm
      exact hm
    rw [← hu] at hcomb
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using I.mul_mem_left (u⁻¹).val hcomb
  have hd : ∀ g : G, (M g).toBlocks₂₂ default default - χ₂ g ∈ I := by
    intro g
    have hsep_g := (sepElem_mul_trace_blocks M hmul hsep g).2
    rw [htr₂₂] at hsep_g
    have h1 := htr g
    have h2 := htr (g₀ * g)
    rw [map_mul, map_mul, hχ₁, hχ₂] at h2
    have hcomb : (α₁ - α₂) * ((M g).toBlocks₂₂ default default - χ₂ g) ∈ I := by
      have hm := I.sub_mem (I.mul_mem_left α₁ h1) h2
      have heq : α₁ * (Matrix.trace (M g) - (χ₁ g + χ₂ g)) -
          (Matrix.trace (M (g₀ * g)) - (α₁ * χ₁ g + α₂ * χ₂ g)) =
          (α₁ * Matrix.trace (M g) - Matrix.trace (M (g₀ * g))) - (α₁ - α₂) * χ₂ g := by ring
      rw [heq, ← hsep_g, ← mul_sub] at hm
      exact hm
    rw [← hu] at hcomb
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using I.mul_mem_left (u⁻¹).val hcomb
  refine ⟨ha, hd, ?_⟩
  intro g h
  apply trace_upper_mul_lower_mem_of_symm M hmul hsep ?_ g h
  intro x y
  have hid := trace_fromBlocks_mul_sub_diag (M x).toBlocks₁₁ (M y).toBlocks₁₁
    (M x).toBlocks₁₂ (M y).toBlocks₁₂ (M x).toBlocks₂₁ (M y).toBlocks₂₁
    (M x).toBlocks₂₂ (M y).toBlocks₂₂
  rw [fromBlocks_toBlocks, fromBlocks_toBlocks, ← hmul x y] at hid
  rw [← hid, htr₁₁, htr₂₂]
  have hmul₁₁ : ((M x).toBlocks₁₁ * (M y).toBlocks₁₁) default default =
      (M x).toBlocks₁₁ default default * (M y).toBlocks₁₁ default default := by
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
  have hmul₂₂ : ((M x).toBlocks₂₂ * (M y).toBlocks₂₂) default default =
      (M x).toBlocks₂₂ default default * (M y).toBlocks₂₂ default default := by
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
  rw [hmul₁₁, hmul₂₂]
  have hxy := htr (x * y)
  rw [map_mul, map_mul] at hxy
  have hprod_a : (M x).toBlocks₁₁ default default * (M y).toBlocks₁₁ default default -
      χ₁ x * χ₁ y ∈ I := by
    have hsplit : (M x).toBlocks₁₁ default default * (M y).toBlocks₁₁ default default -
        χ₁ x * χ₁ y =
        ((M x).toBlocks₁₁ default default - χ₁ x) * (M y).toBlocks₁₁ default default +
          χ₁ x * ((M y).toBlocks₁₁ default default - χ₁ y) := by ring
    rw [hsplit]
    exact I.add_mem (I.mul_mem_right _ (ha x)) (I.mul_mem_left _ (ha y))
  have hprod_d : (M x).toBlocks₂₂ default default * (M y).toBlocks₂₂ default default -
      χ₂ x * χ₂ y ∈ I := by
    have hsplit : (M x).toBlocks₂₂ default default * (M y).toBlocks₂₂ default default -
        χ₂ x * χ₂ y =
        ((M x).toBlocks₂₂ default default - χ₂ x) * (M y).toBlocks₂₂ default default +
          χ₂ x * ((M y).toBlocks₂₂ default default - χ₂ y) := by ring
    rw [hsplit]
    exact I.add_mem (I.mul_mem_right _ (hd x)) (I.mul_mem_left _ (hd y))
  have htot := I.sub_mem (I.sub_mem hxy hprod_a) hprod_d
  convert htot using 1
  ring

/-- The standard upper coordinate subspace `K^ι₁ ⊕ 0` inside `(ι₁ ⊕ ι₂) → K`. -/
@[expose]
def upperBlockSubspace (K : Type*) [Semiring K] (ι₁ ι₂ : Type*) :
    Submodule K (ι₁ ⊕ ι₂ → K) where
  carrier := {v | ∀ j : ι₂, v (Sum.inr j) = 0}
  add_mem' ha hb j := by simp only [Pi.add_apply, ha j, hb j, add_zero]
  zero_mem' _ := rfl
  smul_mem' c _ hv j := by simp only [Pi.smul_apply, hv j, smul_zero]

/-- The standard lower coordinate subspace `0 ⊕ K^ι₂` inside `(ι₁ ⊕ ι₂) → K`. -/
@[expose]
def lowerBlockSubspace (K : Type*) [Semiring K] (ι₁ ι₂ : Type*) :
    Submodule K (ι₁ ⊕ ι₂ → K) where
  carrier := {v | ∀ i : ι₁, v (Sum.inl i) = 0}
  add_mem' ha hb i := by simp only [Pi.add_apply, ha i, hb i, add_zero]
  zero_mem' _ := rfl
  smul_mem' c _ hv i := by simp only [Pi.smul_apply, hv i, smul_zero]

/-- When `ι₁` and `ι₂` are nonempty over a nontrivial semiring `K`, both `upperBlockSubspace` and
`lowerBlockSubspace` are proper nonzero submodules. -/
theorem bot_lt_and_lt_top_blockSubspaces {K ι₁ ι₂ : Type*} [Semiring K] [Nontrivial K]
    [Nonempty ι₁] [Nonempty ι₂] :
    (⊥ < upperBlockSubspace K ι₁ ι₂ ∧ upperBlockSubspace K ι₁ ι₂ < ⊤) ∧
      (⊥ < lowerBlockSubspace K ι₁ ι₂ ∧ lowerBlockSubspace K ι₁ ι₂ < ⊤) := by
  let v₁ : ι₁ ⊕ ι₂ → K := Sum.elim (fun _ ↦ (1 : K)) (fun _ ↦ (0 : K))
  let v₂ : ι₁ ⊕ ι₂ → K := Sum.elim (fun _ ↦ (0 : K)) (fun _ ↦ (1 : K))
  obtain ⟨i₀⟩ := ‹Nonempty ι₁›
  obtain ⟨j₀⟩ := ‹Nonempty ι₂›
  have hv₁_mem : v₁ ∈ upperBlockSubspace K ι₁ ι₂ := fun _ ↦ rfl
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inl i₀))
  have hv₂_mem : v₂ ∈ lowerBlockSubspace K ι₁ ι₂ := fun _ ↦ rfl
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inr j₀))
  refine ⟨⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩,
    ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩⟩
  · intro hbot
    rw [hbot, Submodule.mem_bot] at hv₁_mem
    exact hv₁_ne hv₁_mem
  · intro htop
    have hmem : v₂ ∈ upperBlockSubspace K ι₁ ι₂ := by
      rw [htop]
      trivial
    exact one_ne_zero (hmem j₀)
  · intro hbot
    rw [hbot, Submodule.mem_bot] at hv₂_mem
    exact hv₂_ne hv₂_mem
  · intro htop
    have hmem : v₁ ∈ lowerBlockSubspace K ι₁ ι₂ := by
      rw [htop]
      trivial
    exact one_ne_zero (hmem i₀)

/-- Vanishing of the upper-right block `B` for all `g ∈ G` is equivalent to `G`-invariance of the
lower coordinate subspace `0 ⊕ K^ι₂`, and vanishing of `C` is equivalent to `G`-invariance of
`K^ι₁ ⊕ 0`. -/
theorem block_zero_iff_subspace_invariant {G K ι₁ ι₂ : Type*} [CommRing K]
    [Fintype ι₁] [Fintype ι₂]
    (M : G → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) K) :
    ((∀ g : G, (M g).toBlocks₁₂ = 0) ↔
      ∀ g : G, ∀ v ∈ lowerBlockSubspace K ι₁ ι₂,
        (M g).mulVec v ∈ lowerBlockSubspace K ι₁ ι₂) ∧
    ((∀ g : G, (M g).toBlocks₂₁ = 0) ↔
      ∀ g : G, ∀ v ∈ upperBlockSubspace K ι₁ ι₂,
        (M g).mulVec v ∈ upperBlockSubspace K ι₁ ι₂) := by
  classical
  constructor
  · constructor
    · intro hB g v hv i
      conv_lhs => rw [← fromBlocks_toBlocks (M g)]
      rw [fromBlocks_mulVec]
      have hv1 : v ∘ Sum.inl = 0 := funext hv
      simp only [Sum.elim_inl, hv1, mulVec_zero, zero_add, hB g, zero_mulVec, Pi.zero_apply]
    · intro hinv g
      ext i j
      let ej : ι₁ ⊕ ι₂ → K := Sum.elim (fun _ ↦ 0) (Pi.single j (1 : K))
      have hv : ej ∈ lowerBlockSubspace K ι₁ ι₂ := fun _ ↦ rfl
      have hres := hinv g ej hv i
      conv_lhs at hres => rw [← fromBlocks_toBlocks (M g)]
      rw [fromBlocks_mulVec] at hres
      have hv1 : ej ∘ Sum.inl = 0 := rfl
      have hv2 : ej ∘ Sum.inr = Pi.single j (1 : K) := rfl
      simp only [Sum.elim_inl, hv1, mulVec_zero, zero_add, hv2, mulVec_single,
        MulOpposite.op_one, one_smul] at hres
      exact hres
  · constructor
    · intro hC g v hv j
      conv_lhs => rw [← fromBlocks_toBlocks (M g)]
      rw [fromBlocks_mulVec]
      have hv2 : v ∘ Sum.inr = 0 := funext hv
      simp only [Sum.elim_inr, hv2, mulVec_zero, add_zero, hC g, zero_mulVec, Pi.zero_apply]
    · intro hinv g
      ext j i
      let ei : ι₁ ⊕ ι₂ → K := Sum.elim (Pi.single i (1 : K)) (fun _ ↦ 0)
      have hv : ei ∈ upperBlockSubspace K ι₁ ι₂ := fun _ ↦ rfl
      have hres := hinv g ei hv j
      conv_lhs at hres => rw [← fromBlocks_toBlocks (M g)]
      rw [fromBlocks_mulVec] at hres
      have hv1 : ei ∘ Sum.inl = Pi.single i (1 : K) := rfl
      have hv2 : ei ∘ Sum.inr = 0 := rfl
      simp only [Sum.elim_inr, hv2, mulVec_zero, add_zero, hv1, mulVec_single,
        MulOpposite.op_one, one_smul] at hres
      exact hres

/-- Generic irreducibility over a field `K` (absence of proper nonzero `G`-invariant subspaces of
`(ι₁ ⊕ ι₂) → K`) forces both `∃ g₁, B g₁ ≠ 0` and `∃ h₁, C h₁ ≠ 0`. -/
theorem exists_offDiag_ne_zero_of_irreducible {G K ι₁ ι₂ : Type*} [Field K]
    [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (M : G → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) K)
    (hirr : ∀ W : Submodule K (ι₁ ⊕ ι₂ → K),
      (∀ g : G, ∀ v ∈ W, (M g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    (∃ g₁ : G, (M g₁).toBlocks₁₂ ≠ 0) ∧ (∃ h₁ : G, (M h₁).toBlocks₂₁ ≠ 0) := by
  have hproper := bot_lt_and_lt_top_blockSubspaces (K := K) (ι₁ := ι₁) (ι₂ := ι₂)
  have hiff := block_zero_iff_subspace_invariant (G := G) (K := K) (ι₁ := ι₁) (ι₂ := ι₂) M
  constructor
  · by_contra hB0
    push Not at hB0
    have hinv := hiff.1.mp hB0
    rcases hirr (lowerBlockSubspace K ι₁ ι₂) hinv with hbot | htop
    · exact hproper.2.1.ne' hbot
    · exact hproper.2.2.ne htop
  · by_contra hC0
    push Not at hC0
    have hinv := hiff.2.mp hC0
    rcases hirr (upperBlockSubspace K ι₁ ι₂) hinv with hbot | htop
    · exact hproper.1.1.ne' hbot
    · exact hproper.1.2.ne htop

/-- In rank `(1 + 1)`, any domain-valued representation with `∃ g₁, B g₁ ≠ 0` and `∃ h₁, C h₁ ≠ 0`
satisfies `∃ g₁ h₁, B g₁ * C h₁ ≠ 0`. -/
theorem exists_mul_offDiag_ne_zero_of_unique {G R ι₁ ι₂ : Type*} [CommRing R] [IsDomain R]
    [Fintype ι₂] [Unique ι₁] [Unique ι₂]
    (B : G → Matrix ι₁ ι₂ R) (C : G → Matrix ι₂ ι₁ R)
    (hB : ∃ g₁ : G, B g₁ ≠ 0) (hC : ∃ h₁ : G, C h₁ ≠ 0) :
    ∃ g₁ h₁ : G, B g₁ * C h₁ ≠ 0 := by
  obtain ⟨g₁, hg₁⟩ := hB
  obtain ⟨h₁, hh₁⟩ := hC
  refine ⟨g₁, h₁, ?_⟩
  intro hprod
  have hb_ne : B g₁ default default ≠ 0 := by
    intro h0
    apply hg₁
    ext i j
    rw [Unique.eq_default i, Unique.eq_default j, h0, Matrix.zero_apply]
  have hc_ne : C h₁ default default ≠ 0 := by
    intro h0
    apply hh₁
    ext i j
    rw [Unique.eq_default i, Unique.eq_default j, h0, Matrix.zero_apply]
  have hentry := congrFun (congrFun hprod default) default
  simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.zero_apply]
    at hentry
  exact mul_ne_zero hb_ne hc_ne hentry

/-- Inductive propagation from cross-trace congruence `trace (B₀ g * C h) ∈ Ideal.span {π ^ m}` to
entrywise divisibility `π ^ m ∣ C h i j` for general block sizes `(ι₁, ι₂)` whenever the `R`-span of
`{B₀ g}` generates `Matrix ι₁ ι₂ R` modulo `π`. -/
theorem dvd_lowerBlock_of_trace_mem_span_pow {G R ι₁ ι₂ : Type*} [CommRing R]
    [Fintype ι₁] [Fintype ι₂] (π : R) (m : ℕ)
    (B₀ : G → Matrix ι₁ ι₂ R) (C : G → Matrix ι₂ ι₁ R)
    (hspan : ∀ X : Matrix ι₁ ι₂ R, ∃ (s : Finset G) (r : G → R) (Y : Matrix ι₁ ι₂ R),
      X = (∑ g ∈ s, r g • B₀ g) + π • Y)
    (htr : ∀ g h : G, Matrix.trace (B₀ g * C h) ∈ Ideal.span {π ^ m}) :
    ∀ (h : G) (i : ι₂) (j : ι₁), π ^ m ∣ C h i j := by
  classical
  have hind : ∀ t : ℕ, t ≤ m → ∀ (h : G) (i : ι₂) (j : ι₁), π ^ t ∣ C h i j := by
    intro t
    induction t with
    | zero =>
      intro _ _ _ _
      rw [pow_zero]
      exact one_dvd _
    | succ t ih =>
      intro htm h i j
      have iht := ih (Nat.le_of_succ_le htm) h
      let C_t : Matrix ι₂ ι₁ R := Matrix.of fun i' j' ↦ (iht i' j').choose
      have hCt : C h = (π ^ t) • C_t := by
        ext i' j'
        exact (iht i' j').choose_spec
      obtain ⟨s, r, Y, hE⟩ := hspan (Matrix.single j i (1 : R))
      have heval : C h i j = Matrix.trace (Matrix.single j i (1 : R) * C h) := by
        rw [Matrix.trace_single_mul, one_smul]
      rw [heval, hE, Matrix.add_mul, Matrix.trace_add, Matrix.sum_mul, Matrix.trace_sum]
      have hterm1 : π ^ (t + 1) ∣ ∑ x ∈ s, Matrix.trace ((r x • B₀ x) * C h) := by
        apply Finset.dvd_sum
        intro g _
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        have hgm : π ^ m ∣ Matrix.trace (B₀ g * C h) :=
          Ideal.mem_span_singleton.mp (htr g h)
        exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow π htm) hgm) (r g)
      have hterm2 : π ^ (t + 1) ∣ Matrix.trace ((π • Y) * C h) := by
        rw [hCt, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
          ← pow_succ']
        exact dvd_mul_right (π ^ (t + 1)) (Matrix.trace (Y * C_t))
      exact dvd_add hterm1 hterm2
  exact hind m le_rfl

/-- Unconditional rank `(1 + 1)` corollary over any discrete valuation ring `(R, π)`: if `B₀` has a
primitive entry `¬ (π ∣ B₀ g₁ default default)` and `trace (B₀ g * C h) ∈ Ideal.span {π ^ m}` for
all `g, h ∈ G`, then `π ^ m ∣ C h i j` for all `h, i, j`. -/
theorem dvd_lowerBlock_of_trace_mem_span_pow_unique {G R ι₁ ι₂ : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Fintype ι₁] [Fintype ι₂] [Unique ι₁] [Unique ι₂]
    {π : R} (hπ : Irreducible π) (m : ℕ)
    (B₀ : G → Matrix ι₁ ι₂ R) (C : G → Matrix ι₂ ι₁ R)
    (hprim : ∃ g₁ : G, ¬ (π ∣ B₀ g₁ default default))
    (htr : ∀ g h : G, Matrix.trace (B₀ g * C h) ∈ Ideal.span {π ^ m}) :
    ∀ (h : G) (i : ι₂) (j : ι₁), π ^ m ∣ C h i j := by
  obtain ⟨g₁, hg₁⟩ := hprim
  have hu : IsUnit (B₀ g₁ default default) := by
    by_contra hnu
    have hmem : B₀ g₁ default default ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hnu
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    exact hg₁ hmem
  apply dvd_lowerBlock_of_trace_mem_span_pow π m B₀ C _ htr
  intro X
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨{g₁}, fun _ ↦ X default default * (u⁻¹).val, 0, ?_⟩
  ext i j
  rw [Unique.eq_default i, Unique.eq_default j]
  simp only [Finset.sum_singleton, smul_zero, add_zero, Matrix.smul_apply, smul_eq_mul]
  rw [← hu_eq, mul_assoc, Units.inv_mul, mul_one]

end TraceAndIrreducibility

/-! ### 3. Parahoric Subgroup, Reduction Modulo `π^m`, and `groupCohomology.H1` Bridge -/

section ReductionAndCohomology

/-- Depth-`m` upper-block parahoric congruence subgroup of `(Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ`,
consisting of invertible block matrices `u` such that both `u` and `u⁻¹` have lower-left blocks
entrywise divisible by `π ^ m`. -/
@[expose]
def lowerCongruentSubgroup {R ι₁ ι₂ : Type*} [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (π : R) (m : ℕ) :
    Subgroup (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ where
  carrier := {u | (∀ (i : ι₂) (j : ι₁), π ^ m ∣ u.val.toBlocks₂₁ i j) ∧
    (∀ (i : ι₂) (j : ι₁), π ^ m ∣ (u⁻¹).val.toBlocks₂₁ i j)}
  mul_mem' {u v} hu hv := by
    have hmul_dvd : ∀ (X Y : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R),
        (∀ i j, π ^ m ∣ X.toBlocks₂₁ i j) → (∀ i j, π ^ m ∣ Y.toBlocks₂₁ i j) →
        ∀ i j, π ^ m ∣ (X * Y).toBlocks₂₁ i j := by
      intro X Y hX hY i j
      have hbl : (X * Y).toBlocks₂₁ =
          X.toBlocks₂₁ * Y.toBlocks₁₁ + X.toBlocks₂₂ * Y.toBlocks₂₁ := by
        conv_lhs =>
          rw [← fromBlocks_toBlocks X, ← fromBlocks_toBlocks Y, fromBlocks_multiply,
            toBlocks_fromBlocks₂₁]
      rw [hbl, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      refine dvd_add (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hX i k) _)
        (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hY k j) _)
    refine ⟨hmul_dvd u.val v.val hu.1 hv.1, ?_⟩
    rw [_root_.mul_inv_rev, Units.val_mul]
    exact hmul_dvd (v⁻¹).val (u⁻¹).val hv.2 hu.2
  one_mem' := by
    have h0 : (1 : (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ).val.toBlocks₂₁ = 0 := by
      rw [Units.val_one, ← fromBlocks_one, toBlocks_fromBlocks₂₁]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [h0, Matrix.zero_apply]
      exact dvd_zero _
    · rw [inv_one, h0, Matrix.zero_apply]
      exact dvd_zero _
  inv_mem' {u} hu := ⟨hu.2, by simpa only [inv_inv] using hu.1⟩

/-- Predicate that an integral block representation `ρ : G →* GL(ι₁ ⊕ ι₂, R)` is upper-block
triangular modulo `π ^ m`, i.e., every entry of its lower-left block `C(g)` is divisible by
`π ^ m`. -/
@[expose]
def IsLowerCongruentModPow {G R ι₁ ι₂ : Type*} [Group G] [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ) (π : R) (m : ℕ) : Prop :=
  ∀ (g : G) (i : ι₂) (j : ι₁), π ^ m ∣ (ρ g).val.toBlocks₂₁ i j

theorem isLowerCongruentModPow_of_mem_subgroup {G R ι₁ ι₂ : Type*} [Group G] [CommRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ) (π : R) (m : ℕ)
    (hmem : ∀ g : G, ρ g ∈ lowerCongruentSubgroup π m) :
    IsLowerCongruentModPow ρ π m :=
  fun g i j ↦ (hmem g).1 i j

section ModReduction

variable {G R ι₁ ι₂ : Type*} [Group G] [CommRing R]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

private theorem map_toBlocks₂₁_eq_zero {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ}
    {π : R} {m : ℕ} (hcong : IsLowerCongruentModPow ρ π m) (g : G) :
    ((ρ g).val.toBlocks₂₁).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) = 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact hcong g i j

private theorem map_toBlocks₁₁_mul {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ}
    {π : R} {m : ℕ} (hcong : IsLowerCongruentModPow ρ π m) (g h : G) :
    ((ρ (g * h)).val.toBlocks₁₁).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) =
      ((ρ g).val.toBlocks₁₁).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) *
        ((ρ h).val.toBlocks₁₁).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) := by
  have hgh : (ρ (g * h)).val.toBlocks₁₁ =
      (ρ g).val.toBlocks₁₁ * (ρ h).val.toBlocks₁₁ +
        (ρ g).val.toBlocks₁₂ * (ρ h).val.toBlocks₂₁ := by
    rw [map_mul, Units.val_mul]
    conv_lhs =>
      rw [← fromBlocks_toBlocks (ρ g).val, ← fromBlocks_toBlocks (ρ h).val,
        fromBlocks_multiply, toBlocks_fromBlocks₁₁]
  rw [hgh, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
    map_toBlocks₂₁_eq_zero hcong h, Matrix.mul_zero, add_zero]

private theorem map_toBlocks₂₂_mul {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ}
    {π : R} {m : ℕ} (hcong : IsLowerCongruentModPow ρ π m) (g h : G) :
    ((ρ (g * h)).val.toBlocks₂₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) =
      ((ρ g).val.toBlocks₂₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) *
        ((ρ h).val.toBlocks₂₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) := by
  have hgh : (ρ (g * h)).val.toBlocks₂₂ =
      (ρ g).val.toBlocks₂₁ * (ρ h).val.toBlocks₁₂ +
        (ρ g).val.toBlocks₂₂ * (ρ h).val.toBlocks₂₂ := by
    rw [map_mul, Units.val_mul]
    conv_lhs =>
      rw [← fromBlocks_toBlocks (ρ g).val, ← fromBlocks_toBlocks (ρ h).val,
        fromBlocks_multiply, toBlocks_fromBlocks₂₂]
  rw [hgh, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
    map_toBlocks₂₁_eq_zero hcong g, Matrix.zero_mul, zero_add]

/-- Modulo `Ideal.span {π ^ m}`, the upper-left block `A(g)` of a lower-congruent representation
`ρ` reduces to an honest invertible matrix representation `G →* GL(ι₁, R / (π^m))`. -/
@[expose]
def diagUpperModHom {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ} {π : R} {m : ℕ}
    (hcong : IsLowerCongruentModPow ρ π m) :
    G →* (Matrix ι₁ ι₁ (R ⧸ Ideal.span {π ^ m}))ˣ where
  toFun g :=
    { val := ((ρ g).val.toBlocks₁₁).map (Ideal.Quotient.mk (Ideal.span {π ^ m}))
      inv := ((ρ g⁻¹).val.toBlocks₁₁).map (Ideal.Quotient.mk (Ideal.span {π ^ m}))
      val_inv := by
        rw [← map_toBlocks₁₁_mul hcong g g⁻¹, mul_inv_cancel, map_one, Units.val_one,
          ← fromBlocks_one, toBlocks_fromBlocks₁₁]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      inv_val := by
        rw [← map_toBlocks₁₁_mul hcong g⁻¹ g, inv_mul_cancel, map_one, Units.val_one,
          ← fromBlocks_one, toBlocks_fromBlocks₁₁]
        exact Matrix.map_one _ (map_zero _) (map_one _) }
  map_one' := by
    apply Units.ext
    change ((ρ 1).val.toBlocks₁₁).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) = 1
    rw [map_one, Units.val_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' g h := by
    apply Units.ext
    exact map_toBlocks₁₁_mul hcong g h

/-- Modulo `Ideal.span {π ^ m}`, the lower-right block `D(g)` of a lower-congruent representation
`ρ` reduces to an honest invertible matrix representation `G →* GL(ι₂, R / (π^m))`. -/
@[expose]
def diagLowerModHom {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ} {π : R} {m : ℕ}
    (hcong : IsLowerCongruentModPow ρ π m) :
    G →* (Matrix ι₂ ι₂ (R ⧸ Ideal.span {π ^ m}))ˣ where
  toFun g :=
    { val := ((ρ g).val.toBlocks₂₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m}))
      inv := ((ρ g⁻¹).val.toBlocks₂₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m}))
      val_inv := by
        rw [← map_toBlocks₂₂_mul hcong g g⁻¹, mul_inv_cancel, map_one, Units.val_one,
          ← fromBlocks_one, toBlocks_fromBlocks₂₂]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      inv_val := by
        rw [← map_toBlocks₂₂_mul hcong g⁻¹ g, inv_mul_cancel, map_one, Units.val_one,
          ← fromBlocks_one, toBlocks_fromBlocks₂₂]
        exact Matrix.map_one _ (map_zero _) (map_one _) }
  map_one' := by
    apply Units.ext
    change ((ρ 1).val.toBlocks₂₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) = 1
    rw [map_one, Units.val_one, ← fromBlocks_one, toBlocks_fromBlocks₂₂]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' g h := by
    apply Units.ext
    exact map_toBlocks₂₂_mul hcong g h

theorem val_diagUpperModHom {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ} {π : R} {m : ℕ}
    (hcong : IsLowerCongruentModPow ρ π m) (g : G) :
    (diagUpperModHom hcong g).val =
      ((ρ g).val.toBlocks₁₁).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) :=
  rfl

theorem val_diagLowerModHom {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ} {π : R} {m : ℕ}
    (hcong : IsLowerCongruentModPow ρ π m) (g : G) :
    (diagLowerModHom hcong g).val =
      ((ρ g).val.toBlocks₂₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m})) :=
  rfl

/-- Reduction of the upper-right block `B(g)` modulo `Ideal.span {π ^ m}`. -/
@[expose]
def upperBlockMod (ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ) (π : R) (m : ℕ) (g : G) :
    Matrix ι₁ ι₂ (R ⧸ Ideal.span {π ^ m}) :=
  ((ρ g).val.toBlocks₁₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m}))

/-- Exact twisted 1-cocycle law modulo `π^m`: when `π ^ m ∣ C(g)`, the reduced upper-right block
satisfies `upperBlockMod (g * h) = A_bar(g) * upperBlockMod(h) + upperBlockMod(g) * D_bar(h)`. -/
theorem upperBlockMod_mul {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ} {π : R} {m : ℕ}
    (hcong : IsLowerCongruentModPow ρ π m) (g h : G) :
    upperBlockMod ρ π m (g * h) =
      (diagUpperModHom hcong g).val * upperBlockMod ρ π m h +
        upperBlockMod ρ π m g * (diagLowerModHom hcong h).val := by
  have hgh : (ρ (g * h)).val.toBlocks₁₂ =
      (ρ g).val.toBlocks₁₁ * (ρ h).val.toBlocks₁₂ +
        (ρ g).val.toBlocks₁₂ * (ρ h).val.toBlocks₂₂ := by
    rw [map_mul, Units.val_mul]
    conv_lhs =>
      rw [← fromBlocks_toBlocks (ρ g).val, ← fromBlocks_toBlocks (ρ h).val,
        fromBlocks_multiply, toBlocks_fromBlocks₁₂]
  dsimp only [upperBlockMod]
  rw [val_diagUpperModHom, val_diagLowerModHom, hgh, Matrix.map_add _ (map_add _), Matrix.map_mul,
    Matrix.map_mul]

end ModReduction

section GroupCohomologyBridge

universe u

variable {R G ι₁ ι₂ : Type u} [CommRing R] [Group G]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- The `R`-linear representation of `G` on `Hom(V₂, V₁) = Matrix ι₁ ι₂ S` (for any commutative
`R`-algebra `S`, such as `R ⧸ Ideal.span {π ^ m}`) defined by `g • X = α(g) * X * δ(g)⁻¹`. -/
@[simps, expose]
def homMatrixRepresentation {S : Type u} [CommRing S] [Algebra R S]
    (α : G →* (Matrix ι₁ ι₁ S)ˣ) (δ : G →* (Matrix ι₂ ι₂ S)ˣ) :
    Representation R G (Matrix ι₁ ι₂ S) where
  toFun g :=
    { toFun X := (α g).val * X * ((δ g)⁻¹).val
      map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' r X := by
        simp only [RingHom.id_apply]
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  map_one' := by
    apply LinearMap.ext
    intro X
    simp only [one_apply_eq_self, LinearMap.coe_mk, AddHom.coe_mk, map_one, inv_one,
      Units.val_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
      _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- Bundled `Rep R G` object for `Hom(V₂, V₁) = Matrix ι₁ ι₂ S` with action `α(g) * X * δ(g)⁻¹`. -/
abbrev homMatrixRep {S : Type u} [CommRing S] [Algebra R S]
    (α : G →* (Matrix ι₁ ι₁ S)ˣ) (δ : G →* (Matrix ι₂ ι₂ S)ˣ) : Rep R G :=
  Rep.of (homMatrixRepresentation (R := R) α δ)

theorem homMatrixRep_rho_apply {S : Type u} [CommRing S] [Algebra R S]
    (α : G →* (Matrix ι₁ ι₁ S)ˣ) (δ : G →* (Matrix ι₂ ι₂ S)ˣ) (g : G) (X : Matrix ι₁ ι₂ S) :
    ((homMatrixRep (R := R) α δ).ρ g) X = (α g).val * X * ((δ g)⁻¹).val :=
  rfl

/-- Right-multiplying a twisted `(α, δ)`-cocycle `u : G → Matrix ι₁ ι₂ S` (satisfying
`u(g * h) = α(g) * u(h) + u(g) * δ(h)`) by `δ(g)⁻¹` produces an inhomogeneous 1-cocycle in
`groupCohomology.cocycles₁ (homMatrixRep α δ)`. -/
@[expose]
def untwistToCocycle1 {S : Type u} [CommRing S] [Algebra R S]
    (α : G →* (Matrix ι₁ ι₁ S)ˣ) (δ : G →* (Matrix ι₂ ι₂ S)ˣ)
    (u : G → Matrix ι₁ ι₂ S)
    (hu : ∀ g h : G, u (g * h) = (α g).val * u h + u g * (δ h).val) :
    groupCohomology.cocycles₁ (homMatrixRep (R := R) α δ) :=
  ⟨fun g ↦ u g * ((δ g)⁻¹).val,
    (groupCohomology.mem_cocycles₁_iff _).mpr fun g h ↦ by
      rw [homMatrixRep_rho_apply, hu g h, map_mul, _root_.mul_inv_rev, Units.val_mul,
        Matrix.add_mul]
      congr 1
      · simp only [Matrix.mul_assoc]
      · rw [Matrix.mul_assoc (u g) (δ h).val, ← Matrix.mul_assoc (δ h).val,
          Units.mul_inv, Matrix.one_mul]⟩

theorem untwistToCocycle1_apply {S : Type u} [CommRing S] [Algebra R S]
    (α : G →* (Matrix ι₁ ι₁ S)ˣ) (δ : G →* (Matrix ι₂ ι₂ S)ˣ)
    (u : G → Matrix ι₁ ι₂ S)
    (hu : ∀ g h : G, u (g * h) = (α g).val * u h + u g * (δ h).val) (g : G) :
    untwistToCocycle1 (R := R) α δ u hu g = u g * ((δ g)⁻¹).val :=
  rfl

/-- Exact coboundary dictionary: for any twisted `(α, δ)`-cocycle `u` and scalar `r : R`, the
cohomology class `r • H1π (untwistToCocycle1 α δ u hu)` vanishes in `groupCohomology.H1` if and
only if there exists `X : Matrix ι₁ ι₂ S` such that `α(g) * X - X * δ(g) = r • u(g)` for all
`g : G`. -/
theorem smul_H1pi_untwist_eq_zero_iff {S : Type u} [CommRing S] [Algebra R S]
    (α : G →* (Matrix ι₁ ι₁ S)ˣ) (δ : G →* (Matrix ι₂ ι₂ S)ˣ)
    (u : G → Matrix ι₁ ι₂ S)
    (hu : ∀ g h : G, u (g * h) = (α g).val * u h + u g * (δ h).val)
    (r : R) :
    r • groupCohomology.H1π (homMatrixRep (R := R) α δ) (untwistToCocycle1 α δ u hu) = 0 ↔
      ∃ X : Matrix ι₁ ι₂ S, ∀ g : G,
        (α g).val * X - X * (δ g).val = r • u g := by
  rw [← map_smul, groupCohomology.H1π_eq_zero_iff]
  have hsmul_apply : ∀ g : G, (r • untwistToCocycle1 (R := R) α δ u hu) g =
      r • (u g * ((δ g)⁻¹).val) := fun _ ↦ rfl
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X, fun g ↦ ?_⟩
    have hg := congrFun hX g
    rw [groupCohomology.d₀₁_hom_apply, homMatrixRep_rho_apply] at hg
    have hg'' : (α g).val * X * ((δ g)⁻¹).val - X = r • (u g * ((δ g)⁻¹).val) :=
      hg.trans (hsmul_apply g)
    have hg' := congrArg (fun M ↦ M * (δ g).val) hg''
    dsimp only at hg'
    rw [Matrix.sub_mul, Matrix.mul_assoc ((α g).val * X), Units.inv_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_assoc (u g), Units.inv_mul, Matrix.mul_one] at hg'
    exact hg'
  · rintro ⟨X, hX⟩
    refine ⟨X, funext fun g ↦ ?_⟩
    rw [groupCohomology.d₀₁_hom_apply, homMatrixRep_rho_apply]
    change (α g).val * X * ((δ g)⁻¹).val - X = (r • untwistToCocycle1 (R := R) α δ u hu) g
    rw [hsmul_apply g]
    have hg' := congrArg (fun M ↦ M * ((δ g)⁻¹).val) (hX g)
    rw [Matrix.sub_mul, Matrix.mul_assoc X, Units.mul_inv, Matrix.mul_one,
      Matrix.smul_mul] at hg'
    exact hg'

/-- The Ribet–Urban 1-cocycle attached to a lower-congruent integral representation `ρ` modulo
`Ideal.span {π ^ m}`. -/
@[expose]
def ribetUrbanCocycle1 {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ} {π : R} {m : ℕ}
    (hcong : IsLowerCongruentModPow ρ π m) :
    groupCohomology.cocycles₁
      (homMatrixRep (R := R) (diagUpperModHom hcong) (diagLowerModHom hcong)) :=
  untwistToCocycle1 (diagUpperModHom hcong) (diagLowerModHom hcong)
    (upperBlockMod ρ π m) (upperBlockMod_mul hcong)

/-- The Ribet–Urban cohomology class in `groupCohomology.H1` over `R ⧸ Ideal.span {π ^ m}` cut out
by the upper-right block of `ρ`. -/
@[expose]
def ribetUrbanH1Class {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ} {π : R} {m : ℕ}
    (hcong : IsLowerCongruentModPow ρ π m) :
    groupCohomology.H1
      (homMatrixRep (R := R) (diagUpperModHom hcong) (diagLowerModHom hcong)) :=
  groupCohomology.H1π _ (ribetUrbanCocycle1 hcong)

/-- Entrywise divisibility characterization of `r • ribetUrbanH1Class = 0` in `R`: the `r`-multiple
of the Ribet–Urban cohomology class vanishes if and only if there is an integral matrix
`M : Matrix ι₁ ι₂ R` such that `π ^ m` divides every entry of `A(g) * M - M * D(g) - r • B(g)`. -/
theorem smul_ribetUrbanH1Class_eq_zero_iff {ρ : G →* (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ}
    {π : R} {m : ℕ} (hcong : IsLowerCongruentModPow ρ π m) (r : R) :
    r • ribetUrbanH1Class hcong = 0 ↔
      ∃ M : Matrix ι₁ ι₂ R, ∀ (g : G) (i : ι₁) (j : ι₂),
        π ^ m ∣ ((ρ g).val.toBlocks₁₁ * M -
          M * (ρ g).val.toBlocks₂₂ -
          r • (ρ g).val.toBlocks₁₂) i j := by
  rw [ribetUrbanH1Class, ribetUrbanCocycle1, smul_H1pi_untwist_eq_zero_iff]
  constructor
  · rintro ⟨X, hX⟩
    let M : Matrix ι₁ ι₂ R := Matrix.of fun i j ↦ Quotient.out (X i j)
    have hM_map : M.map (Ideal.Quotient.mk (Ideal.span {π ^ m})) = X := by
      ext i j
      exact Quotient.out_eq (X i j)
    refine ⟨M, fun g i j ↦ ?_⟩
    have hg := hX g
    rw [← hM_map] at hg
    have hE :
        (((ρ g).val.toBlocks₁₁ * M - M * (ρ g).val.toBlocks₂₂ -
            r • (ρ g).val.toBlocks₁₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m}))) =
          (diagUpperModHom hcong g).val * M.map (Ideal.Quotient.mk (Ideal.span {π ^ m})) -
            M.map (Ideal.Quotient.mk (Ideal.span {π ^ m})) * (diagLowerModHom hcong g).val -
            r • upperBlockMod ρ π m g := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul,
        Matrix.map_mul, val_diagUpperModHom, val_diagLowerModHom]
      congr 1
    have hij := congrFun (congrFun hE i) j
    rw [hg, sub_self, Matrix.zero_apply, Matrix.map_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hij
    exact hij
  · rintro ⟨M, hM⟩
    refine ⟨M.map (Ideal.Quotient.mk (Ideal.span {π ^ m})), fun g ↦ ?_⟩
    ext i j
    have hE :
        (((ρ g).val.toBlocks₁₁ * M - M * (ρ g).val.toBlocks₂₂ -
            r • (ρ g).val.toBlocks₁₂).map (Ideal.Quotient.mk (Ideal.span {π ^ m}))) =
          (diagUpperModHom hcong g).val * M.map (Ideal.Quotient.mk (Ideal.span {π ^ m})) -
            M.map (Ideal.Quotient.mk (Ideal.span {π ^ m})) * (diagLowerModHom hcong g).val -
            r • upperBlockMod ρ π m g := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul,
        Matrix.map_mul, val_diagUpperModHom, val_diagLowerModHom]
      congr 1
    have hzero : Ideal.Quotient.mk (Ideal.span {π ^ m})
        (((ρ g).val.toBlocks₁₁ * M - M * (ρ g).val.toBlocks₂₂ -
          r • (ρ g).val.toBlocks₁₂) i j) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hM g i j
    have hij := congrFun (congrFun hE i) j
    rw [Matrix.map_apply, hzero, Matrix.sub_apply] at hij
    exact sub_eq_zero.mp hij.symm

attribute [scoped simp] val_ribetGaugeHom val_uniformizerUnit val_rescaleUpperBlockRepOfDomain
attribute [scoped simp] val_diagUpperModHom val_diagLowerModHom untwistToCocycle1_apply

end GroupCohomologyBridge

end ReductionAndCohomology

end PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.Lattice
