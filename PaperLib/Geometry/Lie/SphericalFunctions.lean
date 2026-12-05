/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SecondKindCoordinates
public import PaperLib.Geometry.Lie.SymmetricPair
public import PaperLib.Geometry.Lie.SymmetricTriad
public import PaperLib.Geometry.Lie.SymmetricSpace.RankOne
public import PaperLib.RepresentationTheory.Compact.GelfandPair
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Cartan Involutions, Restricted Roots, and Elementary Spherical Integrals

This module develops the Lie-algebraic, root-theoretic, and compact-integral foundations of
Harish-Chandra elementary spherical functions on noncompact semisimple Lie groups:

1. **Cartan involutions and `𝔰𝔩₂(ℝ)` Killing positivity**:
   `LieEquiv.IsCartanInvolution` characterizes involutive real Lie algebra automorphisms whose
   Killing form is negative-definite on the `+1`-eigenspace `𝔨` and positive-definite on the
   `-1`-eigenspace `𝔰`, so `(Y, Z) ↦ -B(Y, Θ Z) = +B(Y, Z)` is positive-definite on `𝔰`. We verify
   `IsCartanInvolution` concretely for negative-transpose `sl2NegTranspose` on `𝔰𝔩₂(ℝ)` with
   `B(diag(1, -1), diag(1, -1)) = 8 > 0`.
2. **Real restricted root spaces, multiplicities, Weyl chambers, and `ρ`**:
   `LieAlgebra.restrictedRootSpace`, `LieAlgebra.IsRestrictedRoot`,
   `LieAlgebra.restrictedRootMult`, `LieAlgebra.IsReducedRoot`, `LieAlgebra.IsPositiveRootSystem`
   (including hyperplane separation `∃ X₀ : 𝔞, ∀ α ∈ posRoots, 0 < α X₀`),
   `LieAlgebra.closedWeylChamber`, `LieAlgebra.openWeylChamber`, `LieAlgebra.weylVector`, and
   `LieAlgebra.reducedPosRootCount`, together with Jacobi additivity `[𝔤_α, 𝔤_β] ⊆ 𝔤_{α + β}` and
   `reducedPosRootCount = 1` for rank-one `A₁` / `BC₁` positive systems.
3. **Analytical Weyl group and Iwasawa / Cartan projections**:
   `LieGroup.weylNormalizer`, `LieGroup.weylCentralizer`, `LieGroup.AnalyticalWeylGroup`,
   `LieGroup.weylLinearEquiv`, `LieGroup.weylComplexDualAct`, `LieGroup.IsIwasawaProjection`
   (coupling `N` to `posRoots` via `exp(𝔤_α) ⊆ N` and `exp(𝔤_{-α} \ {0}) ∩ N = ∅`, with derived
   right-`K` and left-`N` invariance), and `LieGroup.IsCartanProjection`.
4. **Canonical rank-one root multiplicities and monotonicity exponents**:
   `TauCeti.RankOneHyperbolicType.shortRootMult`, `longRootMult`, and `monotonicityKappa`, proving
   `1 + m_α + m_{2α} = dim X`, `m_α + 2 m_{2α} = Q`, and `κ(ℍ²_𝕆, 14) = 18`, `κ(ℍ²_𝕆, 15) = 20`.
5. **Harish-Chandra elementary spherical integrals, log-convexity, and rank-one interpolation**:
   `LieGroup.realElementarySpherical` and `LieGroup.complexElementarySpherical` in
   Gangolli–Varadarajan `NAK` normalization `∫_K exp((λ + ρ)(H(kg))) ∂haarProb K`, proving
   bi-`K`-invariance, evaluation `= 1` at `g = 1` and `λ = -ρ`, strict positivity, imaginary-axis
   domination by `φ₀`, general convexity of `μ ↦ log φ_μ(g)` on `𝔞*`, rank-one
   complementary-series interpolation between `0` and `-ρ`, and sharpness of the multiplicative
   constant `C ≥ 1` at `t = 0` under Weyl-evenness.

## Main declarations

* `LieEquiv.IsCartanInvolution`, `LieAlgebra.SpecialLinear.sl2NegTranspose`,
  `LieAlgebra.SpecialLinear.isCartanInvolution_sl2NegTranspose`,
  `LieAlgebra.SpecialLinear.killingForm_sl2Diag_eq_eight`.
* `LieAlgebra.restrictedRootSpace`, `LieAlgebra.IsRestrictedRoot`,
  `LieAlgebra.restrictedRootMult`, `LieAlgebra.IsReducedRoot`, `LieAlgebra.IsPositiveRootSystem`,
  `LieAlgebra.closedWeylChamber`, `LieAlgebra.openWeylChamber`, `LieAlgebra.weylVector`,
  `LieAlgebra.reducedPosRootCount`.
* `LieGroup.AnalyticalWeylGroup`, `LieGroup.weylLinearEquiv`, `LieGroup.weylComplexDualAct`,
  `LieGroup.IsIwasawaProjection`, `LieGroup.IsCartanProjection`.
* `TauCeti.RankOneHyperbolicType.shortRootMult`, `TauCeti.RankOneHyperbolicType.longRootMult`,
  `TauCeti.RankOneHyperbolicType.monotonicityKappa`.
* `LieGroup.realElementarySpherical`, `LieGroup.complexElementarySpherical`,
  `LieGroup.isBiInvariant_complexElementarySpherical`,
  `LieGroup.convexOn_log_realElementarySpherical`,
  `LieGroup.norm_complexElementarySpherical_le_of_rankOne_bound`,
  `LieGroup.exists_pos_gt_rankOne_decay_of_even_differentiableAt`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Set Topology TauCeti
open scoped ContDiff LieGroup Manifold Topology

/-! ### 1. Cartan involutions on real Lie algebras and `𝔰𝔩₂(ℝ)` Killing positivity -/

namespace LieEquiv

/-- A Lie algebra automorphism `Θ : L ≃ₗ⁅ℝ⁆ L` is a **Cartan involution** if `Θ² = id`, the
Killing form `killingForm ℝ L` is strictly negative-definite on the fixed Lie subalgebra
`𝔨 = Θ.toLieHom.fixedSubalgebra`, and strictly positive-definite on the anti-fixed submodule
`𝔰 = Θ.antiFixedSubmodule`. -/
def IsCartanInvolution {L : Type*} [LieRing L] [LieAlgebra ℝ L] (Θ : L ≃ₗ⁅ℝ⁆ L) : Prop :=
  Θ.IsInvolutive ∧
    (∀ X ∈ Θ.toLieHom.fixedSubalgebra, X ≠ 0 → killingForm ℝ L X X < 0) ∧
    (∀ Y ∈ Θ.antiFixedSubmodule, Y ≠ 0 → 0 < killingForm ℝ L Y Y)

theorem isCartanInvolution_def {L : Type*} [LieRing L] [LieAlgebra ℝ L] (Θ : L ≃ₗ⁅ℝ⁆ L) :
    Θ.IsCartanInvolution ↔
      Θ.IsInvolutive ∧
        (∀ X ∈ Θ.toLieHom.fixedSubalgebra, X ≠ 0 → killingForm ℝ L X X < 0) ∧
        (∀ Y ∈ Θ.antiFixedSubmodule, Y ≠ 0 → 0 < killingForm ℝ L Y Y) :=
  Iff.rfl

@[simp]
theorem isCartanInvolution_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L] {Θ : L ≃ₗ⁅ℝ⁆ L} :
    Θ.IsCartanInvolution ↔
      Θ.IsInvolutive ∧
        (∀ X ∈ Θ.toLieHom.fixedSubalgebra, X ≠ 0 → killingForm ℝ L X X < 0) ∧
        (∀ Y ∈ Θ.antiFixedSubmodule, Y ≠ 0 → 0 < killingForm ℝ L Y Y) :=
  Iff.rfl

/-- Every Cartan involution on a real Lie algebra induces a symmetric Cartan decomposition
`L = 𝔨 ⊕ 𝔰`. -/
theorem IsCartanInvolution.isSymmetricDecomposition {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {Θ : L ≃ₗ⁅ℝ⁆ L} (hΘ : Θ.IsCartanInvolution) :
    LieAlgebra.IsSymmetricDecomposition Θ.toLieHom.fixedSubalgebra Θ.antiFixedSubmodule :=
  hΘ.1.isSymmetricDecomposition (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- On `𝔰 = {Y | Θ Y = -Y}`, the Cartan-twisted Killing form `-B(Y, Θ Z)` agrees with `+B(Y, Z)`
and is strictly positive on nonzero elements. -/
theorem IsCartanInvolution.neg_killingForm_apply_theta_pos {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {Θ : L ≃ₗ⁅ℝ⁆ L} (hΘ : Θ.IsCartanInvolution) {Y : L}
    (hY : Y ∈ Θ.antiFixedSubmodule) (hY0 : Y ≠ 0) :
    -killingForm ℝ L Y (Θ Y) = killingForm ℝ L Y Y ∧ 0 < -killingForm ℝ L Y (Θ Y) := by
  have heq : -killingForm ℝ L Y (Θ Y) = killingForm ℝ L Y Y := by
    rw [mem_antiFixedSubmodule_iff.mp hY, map_neg, neg_neg]
  exact ⟨heq, heq.symm ▸ hΘ.2.2 Y hY hY0⟩

end LieEquiv

namespace LieAlgebra.SpecialLinear

section Sl2Cartan

attribute [local instance 100] LieRing.ofAssociativeRing

theorem mem_sl2_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ∈ sl (Fin 2) ℝ ↔ M.trace = 0 := Iff.rfl

/-- The diagonal Cartan generator `H₀ = diag(1, -1)` in `𝔰𝔩₂(ℝ)`. -/
def sl2Diag : sl (Fin 2) ℝ :=
  ⟨!![(1 : ℝ), 0; 0, -1], (mem_sl2_iff _).mpr (by simp [Matrix.trace_fin_two])⟩

/-- The symmetric off-diagonal generator `E₁ = !![0, 1; 1, 0]` in `𝔰𝔩₂(ℝ)`. -/
def sl2SymOff : sl (Fin 2) ℝ :=
  ⟨!![(0 : ℝ), 1; 1, 0], (mem_sl2_iff _).mpr (by simp [Matrix.trace_fin_two])⟩

/-- The skew-symmetric compact generator `K₀ = !![0, 1; -1, 0]` in `𝔰𝔩₂(ℝ)`. -/
def sl2Skew : sl (Fin 2) ℝ :=
  ⟨!![(0 : ℝ), 1; -1, 0], (mem_sl2_iff _).mpr (by simp [Matrix.trace_fin_two])⟩

/-- The Cartan involution `A ↦ -Aᵀ` restricted to `𝔰𝔩₂(ℝ)`. -/
def sl2NegTranspose : sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ sl (Fin 2) ℝ where
  toFun A := ⟨-A.1ᵀ, (mem_sl2_iff _).mpr (by
    rw [Matrix.trace_neg, Matrix.trace_transpose, (mem_sl2_iff _).mp A.2, neg_zero])⟩
  invFun A := ⟨-A.1ᵀ, (mem_sl2_iff _).mpr (by
    rw [Matrix.trace_neg, Matrix.trace_transpose, (mem_sl2_iff _).mp A.2, neg_zero])⟩
  map_add' A B := Subtype.ext (by
    change -(A.1 + B.1)ᵀ = -A.1ᵀ + -B.1ᵀ
    rw [Matrix.transpose_add, neg_add])
  map_smul' r A := Subtype.ext (by simp [Matrix.transpose_smul])
  map_lie' {A B} := Subtype.ext (by
    change -(A.1 * B.1 - B.1 * A.1)ᵀ = (-A.1ᵀ) * (-B.1ᵀ) - (-B.1ᵀ) * (-A.1ᵀ)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
    simp [sub_eq_add_neg])
  left_inv A := Subtype.ext (by simp)
  right_inv A := Subtype.ext (by simp)

@[simp]
theorem sl2NegTranspose_val (A : sl (Fin 2) ℝ) :
    (sl2NegTranspose A).1 = -A.1ᵀ := rfl

theorem sl2Diag_mem_antiFixedSubmodule :
    sl2Diag ∈ sl2NegTranspose.antiFixedSubmodule := by
  rw [LieEquiv.mem_antiFixedSubmodule_iff]
  apply Subtype.ext
  rw [sl2NegTranspose_val, NegMemClass.coe_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Diag]

theorem sl2Diag_ne_zero : sl2Diag ≠ 0 := by
  intro h
  have := congrArg (fun A : sl (Fin 2) ℝ ↦ A.1 0 0) h
  norm_num [sl2Diag] at this

private def sl2LinearEquiv : sl (Fin 2) ℝ ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![A.1 0 0, (A.1 0 1 + A.1 1 0) / 2, (A.1 0 1 - A.1 1 0) / 2]
  invFun c := ⟨!![c 0, c 1 + c 2; c 1 - c 2, -c 0],
    (mem_sl2_iff _).mpr (by simp [Matrix.trace_fin_two])⟩
  map_add' A B := by
    ext k
    fin_cases k <;> simp <;> ring
  map_smul' r A := by
    ext k
    fin_cases k <;> simp <;> ring
  left_inv A := by
    apply Subtype.ext
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      simpa [Matrix.trace_fin_two] using (mem_sl2_iff _).mp A.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  right_inv c := by
    ext k
    fin_cases k <;> simp

private def sl2Basis : Module.Basis (Fin 3) ℝ (sl (Fin 2) ℝ) :=
  Module.Basis.ofRepr (sl2LinearEquiv.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)).symm)

private lemma sl2Basis_apply (k : Fin 3) :
    sl2Basis k = sl2LinearEquiv.symm (Pi.single k 1) := by
  change (sl2LinearEquiv.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)).symm).symm
      (Finsupp.single k 1) = _
  rw [LinearEquiv.symm_trans_apply]
  congr 1
  ext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

private lemma sl2Basis_repr_apply (A : sl (Fin 2) ℝ) (k : Fin 3) :
    sl2Basis.repr A k = sl2LinearEquiv A k := rfl

private lemma sl2Basis_zero : sl2Basis 0 = sl2Diag := by
  rw [sl2Basis_apply]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2LinearEquiv, sl2Diag]

private lemma sl2Basis_one : sl2Basis 1 = sl2SymOff := by
  rw [sl2Basis_apply]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2LinearEquiv, sl2SymOff]

private lemma sl2Basis_two : sl2Basis 2 = sl2Skew := by
  rw [sl2Basis_apply]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2LinearEquiv, sl2Skew]

private lemma lie_sl2_val (A B : sl (Fin 2) ℝ) :
    (⁅A, B⁆ : sl (Fin 2) ℝ).1 = A.1 * B.1 - B.1 * A.1 := rfl

/-- Explicit Killing form formula on `𝔰𝔩₂(ℝ)` in coordinates `c = sl2LinearEquiv X`:
`B(X, X) = 8 (c₀² + c₁² - c₂²)`. -/
theorem killingForm_sl2_self (X : sl (Fin 2) ℝ) :
    killingForm ℝ (sl (Fin 2) ℝ) X X =
      8 * (X.1 0 0) ^ 2 + 2 * (X.1 0 1 + X.1 1 0) ^ 2 - 2 * (X.1 0 1 - X.1 1 0) ^ 2 := by
  have htr : X.1 1 1 = -X.1 0 0 := by
    have h : X.1 0 0 + X.1 1 1 = 0 := by
      simpa [Matrix.trace_fin_two] using (mem_sl2_iff _).mp X.2
    linarith
  change LinearMap.trace ℝ (sl (Fin 2) ℝ)
      (LieAlgebra.ad ℝ (sl (Fin 2) ℝ) X ∘ₗ LieAlgebra.ad ℝ (sl (Fin 2) ℝ) X) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ sl2Basis]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, LieAlgebra.ad_apply]
  rw [sl2Basis_zero, sl2Basis_one, sl2Basis_two]
  simp only [sl2Basis_repr_apply, sl2LinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [lie_sl2_val, sl2Diag, sl2SymOff, sl2Skew, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, htr]
  ring

/-- The Killing form of `H₀ = diag(1, -1) ∈ 𝔰` in `𝔰𝔩₂(ℝ)` equals `+8` (hence `+B(H₀, H₀) > 0`
while `-B(H₀, H₀) = -8 < 0`). -/
theorem killingForm_sl2Diag_eq_eight :
    killingForm ℝ (sl (Fin 2) ℝ) sl2Diag sl2Diag = 8 := by
  rw [killingForm_sl2_self]
  norm_num [sl2Diag]

/-- Negative transpose `sl2NegTranspose` (`A ↦ -Aᵀ`) is a genuine Cartan involution on `𝔰𝔩₂(ℝ)`. -/
theorem isCartanInvolution_sl2NegTranspose : sl2NegTranspose.IsCartanInvolution := by
  refine ⟨fun A ↦ Subtype.ext (by simp [sl2NegTranspose_val]), fun X hX hX0 ↦ ?_,
    fun Y hY hY0 ↦ ?_⟩
  · have hskew : X.1ᵀ = -X.1 := by
      have h := LieHom.mem_fixedSubalgebra.mp hX
      have hv := congrArg Subtype.val h
      simpa [sl2NegTranspose_val, neg_eq_iff_eq_neg] using hv
    have h00 : X.1 0 0 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hskew
      simp at this; linarith
    have h11 : X.1 1 1 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hskew
      simp at this; linarith
    have h10 : X.1 1 0 = -X.1 0 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hskew
      simp at this; linarith
    have h01_ne : X.1 0 1 ≠ 0 := by
      intro h01
      apply hX0
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h11, h10, h01]
    rw [killingForm_sl2_self, h00, h10]
    have hsq : 0 < (X.1 0 1) ^ 2 := sq_pos_of_ne_zero h01_ne
    nlinarith
  · have hsym : Y.1ᵀ = Y.1 := by
      have hv := congrArg Subtype.val (LieEquiv.mem_antiFixedSubmodule_iff.mp hY)
      simpa [sl2NegTranspose_val, NegMemClass.coe_neg, neg_inj] using hv
    have h10 : Y.1 1 0 = Y.1 0 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hsym
      simpa using this
    have htr : Y.1 1 1 = -Y.1 0 0 := by
      have h : Y.1 0 0 + Y.1 1 1 = 0 := by
        simpa [Matrix.trace_fin_two] using (mem_sl2_iff _).mp Y.2
      linarith
    have hne : Y.1 0 0 ≠ 0 ∨ Y.1 0 1 ≠ 0 := by
      by_contra hboth
      rw [not_or, Classical.not_not, Classical.not_not] at hboth
      apply hY0
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hboth.1, hboth.2, h10, htr]
    rw [killingForm_sl2_self, h10]
    rcases hne with h0 | h1
    · have hsq : 0 < (Y.1 0 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (Y.1 0 1)]
    · have hsq : 0 < (Y.1 0 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (Y.1 0 0)]

end Sl2Cartan

end LieAlgebra.SpecialLinear

/-! ### 2. Real restricted root spaces, multiplicities, Weyl chambers, and `ρ` -/

namespace LieAlgebra

section RestrictedRoots

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The real restricted root space `𝔤_α = {Y ∈ L | ∀ H : 𝔞, ⁅(H : L), Y⁆ = α H • Y}` attached to a
submodule `𝔞` of `L` and linear functional `α : 𝔞 →ₗ[ℝ] ℝ`. -/
def restrictedRootSpace (𝔞 : Submodule ℝ L) (α : 𝔞 →ₗ[ℝ] ℝ) : Submodule ℝ L where
  carrier := {Y : L | ∀ H : 𝔞, ⁅(H : L), Y⁆ = α H • Y}
  zero_mem' H := by simp
  add_mem' {Y₁ Y₂} h₁ h₂ H := by rw [lie_add, h₁ H, h₂ H, smul_add]
  smul_mem' c {Y} hY H := by rw [lie_smul, hY H, smul_comm]

theorem restrictedRootSpace_def (𝔞 : Submodule ℝ L) (α : 𝔞 →ₗ[ℝ] ℝ) :
    (restrictedRootSpace 𝔞 α : Set L) = {Y : L | ∀ H : 𝔞, ⁅(H : L), Y⁆ = α H • Y} := rfl

@[simp]
theorem mem_restrictedRootSpace_iff {𝔞 : Submodule ℝ L} {α : 𝔞 →ₗ[ℝ] ℝ} {Y : L} :
    Y ∈ restrictedRootSpace 𝔞 α ↔ ∀ H : 𝔞, ⁅(H : L), Y⁆ = α H • Y := Iff.rfl

/-- Jacobi identity implies `[𝔤_α, 𝔤_β] ⊆ 𝔤_{α + β}`. -/
theorem lie_mem_restrictedRootSpace_add {𝔞 : Submodule ℝ L} {α β : 𝔞 →ₗ[ℝ] ℝ} {X Y : L}
    (hX : X ∈ restrictedRootSpace 𝔞 α) (hY : Y ∈ restrictedRootSpace 𝔞 β) :
    ⁅X, Y⁆ ∈ restrictedRootSpace 𝔞 (α + β) := fun H ↦ by
  rw [leibniz_lie, hX H, hY H, smul_lie, lie_smul, ← add_smul, LinearMap.add_apply]

/-- A nonzero functional `α : 𝔞 →ₗ[ℝ] ℝ` is a **restricted root** if `𝔤_α ≠ ⊥`. -/
def IsRestrictedRoot (𝔞 : Submodule ℝ L) (α : 𝔞 →ₗ[ℝ] ℝ) : Prop :=
  α ≠ 0 ∧ restrictedRootSpace 𝔞 α ≠ ⊥

@[simp]
theorem isRestrictedRoot_iff {𝔞 : Submodule ℝ L} {α : 𝔞 →ₗ[ℝ] ℝ} :
    IsRestrictedRoot 𝔞 α ↔ α ≠ 0 ∧ restrictedRootSpace 𝔞 α ≠ ⊥ := Iff.rfl

/-- Multiplicity `m_α = dim_ℝ 𝔤_α` of a restricted root functional `α`. -/
def restrictedRootMult (𝔞 : Submodule ℝ L) (α : 𝔞 →ₗ[ℝ] ℝ) : ℕ :=
  Module.finrank ℝ (restrictedRootSpace 𝔞 α)

theorem restrictedRootMult_def (𝔞 : Submodule ℝ L) (α : 𝔞 →ₗ[ℝ] ℝ) :
    restrictedRootMult 𝔞 α = Module.finrank ℝ (restrictedRootSpace 𝔞 α) := rfl

/-- A restricted root `α` is **reduced** if `(1/2) α` is not a restricted root. -/
def IsReducedRoot (𝔞 : Submodule ℝ L) (α : 𝔞 →ₗ[ℝ] ℝ) : Prop :=
  IsRestrictedRoot 𝔞 α ∧ ¬ IsRestrictedRoot 𝔞 ((2⁻¹ : ℝ) • α)

@[simp]
theorem isReducedRoot_iff {𝔞 : Submodule ℝ L} {α : 𝔞 →ₗ[ℝ] ℝ} :
    IsReducedRoot 𝔞 α ↔ IsRestrictedRoot 𝔞 α ∧ ¬ IsRestrictedRoot 𝔞 ((2⁻¹ : ℝ) • α) := Iff.rfl

/-- For any restricted root `α`, `2 α` is never reduced since `(1/2)(2 α) = α` is a root. -/
theorem not_isReducedRoot_two_smul {𝔞 : Submodule ℝ L} {α : 𝔞 →ₗ[ℝ] ℝ}
    (hα : IsRestrictedRoot 𝔞 α) : ¬ IsReducedRoot 𝔞 ((2 : ℝ) • α) := by
  rintro ⟨_, hnot⟩
  refine hnot ?_
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `posRoots` is a **positive system of restricted roots** if its elements are restricted roots,
every restricted root lies in `posRoots` or `-posRoots`, `posRoots` is disjoint from `-posRoots`,
and there exists a hyperplane-separating vector `X₀ : 𝔞` on which every `α ∈ posRoots` is strictly
positive (`X₀ ∈ openWeylChamber posRoots`). -/
def IsPositiveRootSystem (𝔞 : Submodule ℝ L) (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) : Prop :=
  (∀ α ∈ posRoots, IsRestrictedRoot 𝔞 α) ∧
    (∀ α : 𝔞 →ₗ[ℝ] ℝ, IsRestrictedRoot 𝔞 α ↔ α ∈ posRoots ∨ -α ∈ posRoots) ∧
    (∀ α ∈ posRoots, -α ∉ posRoots) ∧
    (∃ X₀ : 𝔞, ∀ α ∈ posRoots, 0 < α X₀)

@[simp]
theorem isPositiveRootSystem_iff {𝔞 : Submodule ℝ L} {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)} :
    IsPositiveRootSystem 𝔞 posRoots ↔
      (∀ α ∈ posRoots, IsRestrictedRoot 𝔞 α) ∧
        (∀ α : 𝔞 →ₗ[ℝ] ℝ, IsRestrictedRoot 𝔞 α ↔ α ∈ posRoots ∨ -α ∈ posRoots) ∧
        (∀ α ∈ posRoots, -α ∉ posRoots) ∧
        (∃ X₀ : 𝔞, ∀ α ∈ posRoots, 0 < α X₀) := Iff.rfl

/-- The closed (nonnegative) Weyl chamber `𝔞⁺ = {X ∈ 𝔞 | ∀ α ∈ Φ⁺, 0 ≤ α(X)}`. -/
def closedWeylChamber {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) : Set 𝔞 :=
  {X : 𝔞 | ∀ α ∈ posRoots, 0 ≤ α X}

@[simp]
theorem mem_closedWeylChamber_iff {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)} {X : 𝔞} :
    X ∈ closedWeylChamber posRoots ↔ ∀ α ∈ posRoots, 0 ≤ α X := Iff.rfl

/-- The open positive Weyl chamber `𝔞⁺⁺ = {X ∈ 𝔞 | ∀ α ∈ Φ⁺, 0 < α(X)}`. -/
def openWeylChamber {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) : Set 𝔞 :=
  {X : 𝔞 | ∀ α ∈ posRoots, 0 < α X}

@[simp]
theorem mem_openWeylChamber_iff {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)} {X : 𝔞} :
    X ∈ openWeylChamber posRoots ↔ ∀ α ∈ posRoots, 0 < α X := Iff.rfl

/-- Hyperplane separation guarantees that the open positive Weyl chamber `openWeylChamber posRoots`
is nonempty for every `IsPositiveRootSystem`. -/
theorem IsPositiveRootSystem.openWeylChamber_nonempty {𝔞 : Submodule ℝ L}
    {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)} (hpos : IsPositiveRootSystem 𝔞 posRoots) :
    (openWeylChamber posRoots).Nonempty :=
  hpos.2.2.2

/-- Half-sum of positive restricted roots `ρ = (1/2) ∑_{α ∈ Φ⁺} m_α α`. -/
def weylVector (𝔞 : Submodule ℝ L) (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) : 𝔞 →ₗ[ℝ] ℝ :=
  (2⁻¹ : ℝ) • ∑ α ∈ posRoots, (restrictedRootMult 𝔞 α : ℝ) • α

theorem weylVector_def (𝔞 : Submodule ℝ L) (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) :
    weylVector 𝔞 posRoots = (2⁻¹ : ℝ) • ∑ α ∈ posRoots, (restrictedRootMult 𝔞 α : ℝ) • α := rfl

/-- Number `d` of reduced positive roots counted without multiplicity. -/
def reducedPosRootCount (𝔞 : Submodule ℝ L) (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) : ℕ := by
  classical
  exact {α ∈ posRoots | IsReducedRoot 𝔞 α}.card

theorem reducedPosRootCount_le_card (𝔞 : Submodule ℝ L) (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) :
    reducedPosRootCount 𝔞 posRoots ≤ posRoots.card := by
  classical
  simpa [reducedPosRootCount] using Finset.card_filter_le posRoots (IsReducedRoot 𝔞)

/-- In any rank-one positive root system (`Φ⁺ ⊆ {α, 2α}` with `α ∈ Φ⁺` reduced), the number of
reduced positive roots equals `1`. -/
theorem reducedPosRootCount_eq_one_of_rankOne {𝔞 : Submodule ℝ L}
    {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)} {α : 𝔞 →ₗ[ℝ] ℝ}
    (hα_mem : α ∈ posRoots) (hα_red : IsReducedRoot 𝔞 α)
    (hsub : ∀ β ∈ posRoots, β = α ∨ β = (2 : ℝ) • α) :
    reducedPosRootCount 𝔞 posRoots = 1 := by
  classical
  have hflt : {β ∈ posRoots | IsReducedRoot 𝔞 β} = {α} := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hβ, hred⟩ ↦ ?_, fun h ↦ h ▸ ⟨hα_mem, hα_red⟩⟩
    rcases hsub β hβ with rfl | rfl
    · rfl
    · exact absurd hred (not_isReducedRoot_two_smul hα_red.1)
  simp only [reducedPosRootCount, hflt, Finset.card_singleton]

/-- In a rank-one `BC₁` positive root system `Φ⁺ = {α, 2α}`, the Weyl vector is
`ρ = (m_α / 2 + m_{2α}) α`. -/
theorem weylVector_eq_of_rankOne_pair {𝔞 : Submodule ℝ L} {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)}
    {α : 𝔞 →ₗ[ℝ] ℝ} (hα0 : α ≠ 0)
    (hpair : ∀ β : 𝔞 →ₗ[ℝ] ℝ, β ∈ posRoots ↔ β = α ∨ β = (2 : ℝ) • α) :
    weylVector 𝔞 posRoots =
      ((restrictedRootMult 𝔞 α : ℝ) / 2 + (restrictedRootMult 𝔞 ((2 : ℝ) • α) : ℝ)) • α := by
  classical
  have hpair' : posRoots = {α, (2 : ℝ) • α} := by
    ext β
    simp [hpair]
  have hne : α ≠ (2 : ℝ) • α := fun h ↦ by
    have hzero : ((1 : ℝ) - 2) • α = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact hα0 ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
  rw [weylVector_def, hpair', Finset.sum_pair hne]
  ext X
  simp only [LinearMap.smul_apply, LinearMap.add_apply]
  ring

end RestrictedRoots

end LieAlgebra

/-! ### 3. Analytical Weyl group and `NAK` Iwasawa / `KA⁺K` Cartan projections -/

namespace LieGroup

section WeylAndIwasawa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-- Normalizer `N_K(𝔞) = {k ∈ K | Ad(k)(𝔞) = 𝔞}` of `𝔞` inside `K`. -/
def weylNormalizer (K : Subgroup G) (𝔞 : Submodule ℝ (LeftInvariantDerivation I G)) :
    Subgroup K where
  carrier := {k : K | 𝔞.map (TauCeti.Lie.Ad (I := I) (k : G)).toLinearMap = 𝔞}
  one_mem' := by
    ext X
    simp [TauCeti.Lie.Ad_one]
  mul_mem' {k₁ k₂} hk₁ hk₂ := by
    change 𝔞.map (TauCeti.Lie.Ad (I := I) ((k₁ : G) * (k₂ : G))).toLinearMap = 𝔞
    have hmul : (TauCeti.Lie.Ad (I := I) ((k₁ : G) * (k₂ : G))).toLinearMap =
        (TauCeti.Lie.Ad (I := I) (k₁ : G)).toLinearMap.comp
          (TauCeti.Lie.Ad (I := I) (k₂ : G)).toLinearMap := by
      ext X; simp [TauCeti.Lie.Ad_mul]
    rw [hmul, Submodule.map_comp]
    exact (congrArg (Submodule.map (TauCeti.Lie.Ad (I := I) (k₁ : G)).toLinearMap) hk₂).trans hk₁
  inv_mem' {k} hk := by
    change 𝔞.map (TauCeti.Lie.Ad (I := I) (k : G)⁻¹).toLinearMap = 𝔞
    have h1 := congrArg (Submodule.map (TauCeti.Lie.Ad (I := I) (k : G)⁻¹).toLinearMap) hk.symm
    rw [← Submodule.map_comp] at h1
    have hid : (TauCeti.Lie.Ad (I := I) (k : G)⁻¹).toLinearMap.comp
        (TauCeti.Lie.Ad (I := I) (k : G)).toLinearMap = LinearMap.id :=
      LinearMap.ext fun X ↦ by
        change TauCeti.Lie.Ad (I := I) (k : G)⁻¹ (TauCeti.Lie.Ad (I := I) (k : G) X) = X
        simp [← LieEquiv.trans_apply]
    rw [hid, Submodule.map_id] at h1
    exact h1

/-- Centralizer `Z_K(𝔞) = {k ∈ N_K(𝔞) | ∀ X ∈ 𝔞, Ad(k)(X) = X}`. -/
def weylCentralizer (K : Subgroup G) (𝔞 : Submodule ℝ (LeftInvariantDerivation I G)) :
    Subgroup (weylNormalizer I K 𝔞) where
  carrier := {k | ∀ X : 𝔞,
    TauCeti.Lie.Ad (I := I) ((k : K) : G) (X : LeftInvariantDerivation I G) = X}
  one_mem' X := by simp [TauCeti.Lie.Ad_one]
  mul_mem' {k₁ k₂} hk₁ hk₂ X := by
    change TauCeti.Lie.Ad (I := I) (((k₁ : K) : G) * ((k₂ : K) : G)) X.1 = X.1
    rw [TauCeti.Lie.Ad_mul, LieEquiv.trans_apply, hk₂ X, hk₁ X]
  inv_mem' {k} hk X := by
    change TauCeti.Lie.Ad (I := I) ((k : K) : G)⁻¹ X.1 = X.1
    have h := congrArg (TauCeti.Lie.Ad (I := I) ((k : K) : G)⁻¹) (hk X)
    simpa [← LieEquiv.trans_apply, ← TauCeti.Lie.Ad_mul] using h.symm

instance instNormalWeylCentralizer (K : Subgroup G)
    (𝔞 : Submodule ℝ (LeftInvariantDerivation I G)) :
    (weylCentralizer I K 𝔞).Normal where
  conj_mem n hn g X := by
    have hg_inv_mem : TauCeti.Lie.Ad (I := I) ((g⁻¹ : weylNormalizer I K 𝔞).1 : G) X.1 ∈ 𝔞 :=
      (Submodule.ext_iff.mp (g⁻¹ : weylNormalizer I K 𝔞).2 _).mp (Submodule.mem_map_of_mem X.2)
    let Y : 𝔞 := ⟨_, hg_inv_mem⟩
    change TauCeti.Lie.Ad (I := I) (((g : K) : G) * ((n : K) : G) * ((g : K) : G)⁻¹) X.1 = X.1
    rw [TauCeti.Lie.Ad_mul, TauCeti.Lie.Ad_mul, LieEquiv.trans_apply, LieEquiv.trans_apply]
    change TauCeti.Lie.Ad (I := I) ((g : K) : G)
      (TauCeti.Lie.Ad (I := I) ((n : K) : G) Y.1) = X.1
    rw [hn Y]
    change TauCeti.Lie.Ad (I := I) ((g : K) : G)
      (TauCeti.Lie.Ad (I := I) ((g : K) : G)⁻¹ X.1) = X.1
    simp [← LieEquiv.trans_apply]

/-- The analytical Weyl group `W = N_K(𝔞) / Z_K(𝔞)`. -/
abbrev AnalyticalWeylGroup (K : Subgroup G) (𝔞 : Submodule ℝ (LeftInvariantDerivation I G)) :=
  weylNormalizer I K 𝔞 ⧸ weylCentralizer I K 𝔞

/-- Linear equivalence on `𝔞` induced by an element of `weylNormalizer I K 𝔞`. -/
def normalizerLinearEquiv {K : Subgroup G} {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
    (n : weylNormalizer I K 𝔞) : 𝔞 ≃ₗ[ℝ] 𝔞 where
  toFun X := ⟨TauCeti.Lie.Ad (I := I) ((n : K) : G) X.1,
    (Submodule.ext_iff.mp n.2 _).mp (Submodule.mem_map_of_mem X.2)⟩
  invFun X := ⟨TauCeti.Lie.Ad (I := I) ((n⁻¹ : weylNormalizer I K 𝔞).1 : G) X.1,
    (Submodule.ext_iff.mp (n⁻¹ : weylNormalizer I K 𝔞).2 _).mp (Submodule.mem_map_of_mem X.2)⟩
  map_add' X Y := Subtype.ext (map_add _ X.1 Y.1)
  map_smul' r X := Subtype.ext (map_smul _ r X.1)
  left_inv X := Subtype.ext (by
    change TauCeti.Lie.Ad (I := I) ((n : K) : G)⁻¹ (TauCeti.Lie.Ad (I := I) ((n : K) : G) X.1) = X.1
    simp [← LieEquiv.trans_apply])
  right_inv X := Subtype.ext (by
    change TauCeti.Lie.Ad (I := I) ((n : K) : G) (TauCeti.Lie.Ad (I := I) ((n : K) : G)⁻¹ X.1) = X.1
    simp [← LieEquiv.trans_apply])

/-- Canonical linear representation of `AnalyticalWeylGroup I K 𝔞` on `𝔞`. -/
def weylLinearEquiv (K : Subgroup G) (𝔞 : Submodule ℝ (LeftInvariantDerivation I G)) :
    AnalyticalWeylGroup I K 𝔞 →* (𝔞 ≃ₗ[ℝ] 𝔞) :=
  QuotientGroup.lift (weylCentralizer I K 𝔞)
    { toFun := normalizerLinearEquiv I
      map_one' := LinearEquiv.ext fun X ↦
        Subtype.ext (by simp [normalizerLinearEquiv, TauCeti.Lie.Ad_one])
      map_mul' := fun n₁ n₂ ↦ LinearEquiv.ext fun X ↦ Subtype.ext (by
        change TauCeti.Lie.Ad (I := I) (((n₁ : K) : G) * ((n₂ : K) : G)) X.1 = _
        simp [normalizerLinearEquiv, TauCeti.Lie.Ad_mul]) }
    fun n hn ↦ LinearEquiv.ext fun X ↦ Subtype.ext (hn X)

omit [I.Boundaryless] [T2Space G] in
/-- Contragredient Weyl action `(w • lam)(X) = lam (w⁻¹(X))` on complex linear functionals
`𝔞 →ₗ[ℝ] ℂ`. -/
def weylComplexDualAct (K : Subgroup G) (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (w : AnalyticalWeylGroup I K 𝔞) (lam : 𝔞 →ₗ[ℝ] ℂ) : 𝔞 →ₗ[ℝ] ℂ :=
  lam.comp (weylLinearEquiv I K 𝔞 w⁻¹).toLinearMap

omit [I.Boundaryless] [T2Space G] in
@[simp]
theorem weylComplexDualAct_apply (K : Subgroup G) (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (w : AnalyticalWeylGroup I K 𝔞) (lam : 𝔞 →ₗ[ℝ] ℂ) (X : 𝔞) :
    weylComplexDualAct I K 𝔞 w lam X = lam (weylLinearEquiv I K 𝔞 w⁻¹ X) := rfl

omit [I.Boundaryless] [T2Space G] in
@[simp]
theorem weylComplexDualAct_one (K : Subgroup G) (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (lam : 𝔞 →ₗ[ℝ] ℂ) :
    weylComplexDualAct I K 𝔞 1 lam = lam := by
  ext X
  simp [weylComplexDualAct_apply]

omit [I.Boundaryless] [T2Space G] in
@[simp]
theorem weylComplexDualAct_mul (K : Subgroup G) (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (w₁ w₂ : AnalyticalWeylGroup I K 𝔞) (lam : 𝔞 →ₗ[ℝ] ℂ) :
    weylComplexDualAct I K 𝔞 (w₁ * w₂) lam =
      weylComplexDualAct I K 𝔞 w₁ (weylComplexDualAct I K 𝔞 w₂ lam) := by
  ext X
  simp [weylComplexDualAct_apply, _root_.mul_inv_rev]

omit [I.Boundaryless] [T2Space G] in
/-- When `w ∈ W` acts by `-id` on `𝔞`, `weylComplexDualAct` sends `t • α` to `(-t) • α`. -/
theorem weylComplexDualAct_of_neg {K : Subgroup G} {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
    {w : AnalyticalWeylGroup I K 𝔞} (hw : ∀ X : 𝔞, weylLinearEquiv I K 𝔞 w X = -X)
    (α : 𝔞 →ₗ[ℝ] ℝ) (t : ℝ) :
    weylComplexDualAct I K 𝔞 w (Complex.ofRealCLM.toLinearMap.comp (t • α)) =
      Complex.ofRealCLM.toLinearMap.comp ((-t) • α) := by
  have hw_inv : ∀ X : 𝔞, weylLinearEquiv I K 𝔞 w⁻¹ X = -X := fun X ↦ by
    apply (weylLinearEquiv I K 𝔞 w).injective
    have h1 : weylLinearEquiv I K 𝔞 w (weylLinearEquiv I K 𝔞 w⁻¹ X) = X := by
      have hmw : (weylLinearEquiv I K 𝔞 w * weylLinearEquiv I K 𝔞 w⁻¹) X =
          (1 : 𝔞 ≃ₗ[ℝ] 𝔞) X := by
        rw [← map_mul, mul_inv_cancel, map_one]
      exact hmw
    have hneg : weylLinearEquiv I K 𝔞 w (-X) = -weylLinearEquiv I K 𝔞 w X :=
      LinearMap.map_neg (weylLinearEquiv I K 𝔞 w).toLinearMap X
    rw [h1, hneg, hw X, neg_neg]
  ext X
  rw [weylComplexDualAct_apply, hw_inv X]
  simp

/-- `H : C(G, 𝔞)` is the **`NAK` Iwasawa coordinate projection** associated to
`(N, 𝔞, posRoots, K)` if every `g : G` decomposes uniquely as `g = n * lieExp X * k` with
`n : N`, `X : 𝔞`, `k : K`, `H(n * lieExp X * k) = X`, `N` contains the exponential image of every
positive restricted root space `𝔤_α` (`α ∈ posRoots`), and `N` excludes the exponential image of
every nonzero element of every negative restricted root space `𝔤_{-α}` (`α ∈ posRoots`). -/
def IsIwasawaProjection (K N : Subgroup G) (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) (H : C(G, 𝔞)) : Prop :=
  (∀ g : G, ∃! p : N × 𝔞 × K,
    (p.1 : G) * lieExp (I := I) (G := G) (p.2.1 : LeftInvariantDerivation I G) * (p.2.2 : G) = g) ∧
    (∀ (n : N) (X : 𝔞) (k : K),
      H ((n : G) * lieExp (I := I) (G := G) (X : LeftInvariantDerivation I G) * (k : G)) = X) ∧
    (∀ α ∈ posRoots, ∀ Y ∈ LieAlgebra.restrictedRootSpace 𝔞 α,
      lieExp (I := I) (G := G) Y ∈ N) ∧
    (∀ α ∈ posRoots, ∀ Y ∈ LieAlgebra.restrictedRootSpace 𝔞 (-α), Y ≠ 0 →
      lieExp (I := I) (G := G) Y ∉ N)

variable {I} in
theorem IsIwasawaProjection.eval_lieExp {K N : Subgroup G}
    {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)}
    {H : C(G, 𝔞)} (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H) (X : 𝔞) :
    H (lieExp (I := I) (G := G) (X : LeftInvariantDerivation I G)) = X := by
  simpa using hIwa.2.1 1 X 1

variable {I} in
theorem IsIwasawaProjection.map_one {K N : Subgroup G}
    {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)}
    {H : C(G, 𝔞)} (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H) : H 1 = 0 := by
  simpa using hIwa.eval_lieExp 0

variable {I} in
/-- Every `NAK` Iwasawa coordinate projection `H : C(G, 𝔞)` is right-`K`-invariant. -/
theorem IsIwasawaProjection.mul_right {K N : Subgroup G}
    {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)}
    {H : C(G, 𝔞)} (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H) (g : G) (k : K) :
    H (g * (k : G)) = H g := by
  obtain ⟨⟨n, X, k₀⟩, hdecomp, -⟩ := hIwa.1 g
  dsimp only at hdecomp
  rw [← hdecomp, mul_assoc, ← Subgroup.coe_mul, hIwa.2.1 n X (k₀ * k), hIwa.2.1 n X k₀]

variable {I} in
/-- Every `NAK` Iwasawa coordinate projection `H : C(G, 𝔞)` is left-`N`-invariant. -/
theorem IsIwasawaProjection.mul_left {K N : Subgroup G}
    {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)}
    {H : C(G, 𝔞)} (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H) (n : N) (g : G) :
    H ((n : G) * g) = H g := by
  obtain ⟨⟨n₀, X, k₀⟩, hdecomp, -⟩ := hIwa.1 g
  dsimp only at hdecomp
  have hassoc : (n : G) * ((n₀ : G) * lieExp (I := I) (G := G) X.1 * (k₀ : G)) =
      ((n * n₀ : N) : G) * lieExp (I := I) (G := G) X.1 * (k₀ : G) := by
    simp [mul_assoc]
  rw [← hdecomp, hassoc, hIwa.2.1 (n * n₀) X k₀, hIwa.2.1 n₀ X k₀]

variable {I} in
theorem IsIwasawaProjection.lieExp_mem_of_posRoot {K N : Subgroup G}
    {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)}
    {H : C(G, 𝔞)} (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H)
    {α : 𝔞 →ₗ[ℝ] ℝ} (hα : α ∈ posRoots) {Y : LeftInvariantDerivation I G}
    (hY : Y ∈ LieAlgebra.restrictedRootSpace 𝔞 α) :
    lieExp (I := I) (G := G) Y ∈ N :=
  hIwa.2.2.1 α hα Y hY

variable {I} in
theorem IsIwasawaProjection.lieExp_notMem_of_neg_posRoot {K N : Subgroup G}
    {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)}
    {H : C(G, 𝔞)} (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H)
    {α : 𝔞 →ₗ[ℝ] ℝ} (hα : α ∈ posRoots) {Y : LeftInvariantDerivation I G}
    (hY : Y ∈ LieAlgebra.restrictedRootSpace 𝔞 (-α)) (hY0 : Y ≠ 0) :
    lieExp (I := I) (G := G) Y ∉ N :=
  hIwa.2.2.2 α hα Y hY hY0

/-- `cartanProj : C(G, 𝔞)` is a **`KA⁺K` Cartan coordinate projection** relative to `posRoots` if
`cartanProj g ∈ closedWeylChamber posRoots`, `g ∈ K * lieExp (cartanProj g) * K` for all `g : G`,
and `cartanProj (lieExp X) = X` on `closedWeylChamber posRoots`. -/
def IsCartanProjection (K : Subgroup G) {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) (cartanProj : C(G, 𝔞)) : Prop :=
  (∀ g : G, cartanProj g ∈ LieAlgebra.closedWeylChamber posRoots) ∧
    (∀ g : G, ∃ k₁ k₂ : K,
      g = (k₁ : G) * lieExp (I := I) (G := G) (cartanProj g : LeftInvariantDerivation I G) *
        (k₂ : G)) ∧
    (∀ X ∈ LieAlgebra.closedWeylChamber posRoots,
      cartanProj (lieExp (I := I) (G := G) (X : LeftInvariantDerivation I G)) = X)

end WeylAndIwasawa

end LieGroup

/-! ### 4. Canonical rank-one root multiplicities and monotonicity exponents -/

namespace TauCeti.RankOneHyperbolicType

open PaperLib.SymmetricSpace (RankOneHyperbolicType)
open PaperLib.SymmetricSpace.RankOneHyperbolicType

/-- Multiplicity `m_α` of the simple positive root `α` in a rank-one symmetric space (`q - 1` for
`ℍ^q_ℝ`, `2q - 2` for `ℍ^q_ℂ`, `4q - 4` for `ℍ^q_ℍ`, `8` for `ℍ²_𝕆`). -/
def shortRootMult : RankOneHyperbolicType → ℕ
  | .real q _ => q - 1
  | .complex q _ => 2 * q - 2
  | .quaternionic q _ => 4 * q - 4
  | .octonionic => 8

/-- Multiplicity `m_{2α}` of the double positive root `2α` in a rank-one symmetric space (`0` for
`ℍ^q_ℝ`, `1` for `ℍ^q_ℂ`, `3` for `ℍ^q_ℍ`, `7` for `ℍ²_𝕆`). -/
def longRootMult : RankOneHyperbolicType → ℕ
  | .real _ _ => 0
  | .complex _ _ => 1
  | .quaternionic _ _ => 3
  | .octonionic => 7

@[simp]
theorem shortRootMult_real {q : ℕ} (hq : 2 ≤ q) : shortRootMult (real q hq) = q - 1 := rfl

@[simp]
theorem shortRootMult_complex {q : ℕ} (hq : 2 ≤ q) :
    shortRootMult (complex q hq) = 2 * q - 2 := rfl

@[simp]
theorem shortRootMult_quaternionic {q : ℕ} (hq : 2 ≤ q) :
    shortRootMult (quaternionic q hq) = 4 * q - 4 := rfl

@[simp] theorem shortRootMult_octonionic : shortRootMult octonionic = 8 := rfl

@[simp] theorem longRootMult_real {q : ℕ} (hq : 2 ≤ q) : longRootMult (real q hq) = 0 := rfl

@[simp] theorem longRootMult_complex {q : ℕ} (hq : 2 ≤ q) : longRootMult (complex q hq) = 1 := rfl

@[simp] theorem longRootMult_quaternionic {q : ℕ} (hq : 2 ≤ q) :
    longRootMult (quaternionic q hq) = 3 := rfl

@[simp] theorem longRootMult_octonionic : longRootMult octonionic = 7 := rfl

/-- Rank-one Iwasawa dimension identity `1 + m_α + m_{2α} = dim X`. -/
theorem one_add_shortRootMult_add_longRootMult (T : RankOneHyperbolicType) :
    1 + shortRootMult T + longRootMult T = T.dim := by
  cases T with
  | real q hq => simp; omega
  | complex q hq => simp; omega
  | quaternionic q hq => simp; omega
  | octonionic => decide

/-- Rank-one conformal boundary dimension / `2ρ` identity `m_α + 2 m_{2α} = Q`. -/
theorem shortRootMult_add_two_mul_longRootMult (T : RankOneHyperbolicType) :
    shortRootMult T + 2 * longRootMult T = T.conformalDim := by
  cases T with
  | real q hq => simp
  | complex q hq => simp; omega
  | quaternionic q hq => simp; omega
  | octonionic => decide

/-- Improved rank-one stationary `k`-varifold monotonicity exponent `κ(T, k)` under sectional
curvature in `[-4, -1]` / `[-1, -1/4]` normalization (`k - 1` for `k ≤ m_α + 1` and
`m_α + 2 i` for `k = m_α + 1 + i`). -/
def monotonicityKappa (T : RankOneHyperbolicType) (k : ℕ) : ℕ :=
  (k - 1) + (k - (shortRootMult T + 1))

theorem monotonicityKappa_def (T : RankOneHyperbolicType) (k : ℕ) :
    monotonicityKappa T k = (k - 1) + (k - (shortRootMult T + 1)) :=
  rfl

@[simp]
theorem monotonicityKappa_of_le_shortRootMult_succ (T : RankOneHyperbolicType) {k : ℕ}
    (hk : k ≤ shortRootMult T + 1) :
    monotonicityKappa T k = k - 1 := by
  rw [monotonicityKappa, Nat.sub_eq_zero_of_le hk, add_zero]

@[simp]
theorem monotonicityKappa_shortRootMult_succ_add (T : RankOneHyperbolicType) (i : ℕ) :
    monotonicityKappa T (shortRootMult T + 1 + i) = shortRootMult T + 2 * i := by
  simp only [monotonicityKappa]
  omega

@[simp]
theorem monotonicityKappa_real {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : k ≤ q) :
    monotonicityKappa (real q hq) k = k - 1 := by
  apply monotonicityKappa_of_le_shortRootMult_succ
  simp; omega

@[simp] theorem monotonicityKappa_octonionic_fourteen : monotonicityKappa octonionic 14 = 18 := rfl

@[simp] theorem monotonicityKappa_octonionic_fifteen : monotonicityKappa octonionic 15 = 20 := rfl

@[simp]
theorem monotonicityKappa_dim (T : RankOneHyperbolicType) :
    monotonicityKappa T T.dim = T.conformalDim := by
  rw [← one_add_shortRootMult_add_longRootMult T, ← shortRootMult_add_two_mul_longRootMult T,
    monotonicityKappa]
  omega

end TauCeti.RankOneHyperbolicType

/-! ### 5. Harish-Chandra elementary spherical integrals and log-convexity -/

namespace LieGroup

section ElementarySpherical

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] [TopologicalSpace 𝔞]

/-- Real Harish-Chandra elementary spherical integral in `NAK` Iwasawa coordinates
(Gangolli–Varadarajan 1988, Prop. 3.1.4 eq. (3.1.14), p. 102, via `H_KAN(g⁻¹ k) = -H_NAK(k⁻¹ g)`):
`φ_μ(g) = ∫_{k : K} exp((μ + ρ)(H(k g))) ∂haarProb K` for `ρ, μ : 𝔞 →ₗ[ℝ] ℝ`. -/
def realElementarySpherical (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (ρ μ : 𝔞 →ₗ[ℝ] ℝ) (g : G) : ℝ :=
  ∫ k : K, Real.exp ((μ + ρ) (H ((k : G) * g))) ∂haarProb K

/-- Complex Harish-Chandra elementary spherical integral in `NAK` Iwasawa coordinates
(Gangolli–Varadarajan 1988, Prop. 3.1.4 eq. (3.1.14), p. 102):
`φ_λ(g) = ∫_{k : K} exp(λ(H(k g)) + ρ(H(k g))) ∂haarProb K` for `λ : 𝔞 →ₗ[ℝ] ℂ`. -/
def complexElementarySpherical (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (ρ : 𝔞 →ₗ[ℝ] ℝ) (lam : 𝔞 →ₗ[ℝ] ℂ) (g : G) : ℂ :=
  ∫ k : K, Complex.exp (lam (H ((k : G) * g)) + (ρ (H ((k : G) * g)) : ℂ)) ∂haarProb K

theorem realElementarySpherical_def (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (ρ μ : 𝔞 →ₗ[ℝ] ℝ) (g : G) :
    realElementarySpherical K H ρ μ g =
      ∫ k : K, Real.exp ((μ + ρ) (H ((k : G) * g))) ∂haarProb K := rfl

theorem complexElementarySpherical_def (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (ρ : 𝔞 →ₗ[ℝ] ℝ) (lam : 𝔞 →ₗ[ℝ] ℂ) (g : G) :
    complexElementarySpherical K H ρ lam g =
      ∫ k : K, Complex.exp (lam (H ((k : G) * g)) + (ρ (H ((k : G) * g)) : ℂ)) ∂haarProb K := rfl

omit [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_realIntegrand {K : Subgroup G} (H : C(G, 𝔞))
    {μ : 𝔞 →ₗ[ℝ] ℝ} (hμ : Continuous μ) (g : G) :
    Continuous fun k : K ↦ Real.exp (μ (H ((k : G) * g))) :=
  Real.continuous_exp.comp (hμ.comp (H.continuous.comp
    (continuous_subtype_val.mul continuous_const)))

private lemma integrable_realIntegrand (K : Subgroup G) [CompactSpace K] (H : C(G, 𝔞))
    {μ : 𝔞 →ₗ[ℝ] ℝ} (hμ : Continuous μ) (g : G) :
    Integrable (fun k : K ↦ Real.exp (μ (H ((k : G) * g)))) (haarProb K) :=
  integrable_continuousMap K ⟨_, continuous_realIntegrand H hμ g⟩

omit [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_complexIntegrand {K : Subgroup G} (H : C(G, 𝔞))
    {ρ : 𝔞 →ₗ[ℝ] ℝ} (hρ : Continuous ρ) {lam : 𝔞 →ₗ[ℝ] ℂ} (hlam : Continuous lam) (g : G) :
    Continuous fun k : K ↦ Complex.exp (lam (H ((k : G) * g)) + (ρ (H ((k : G) * g)) : ℂ)) := by
  have hc : Continuous fun k : K ↦ H ((k : G) * g) :=
    H.continuous.comp (continuous_subtype_val.mul continuous_const)
  exact Complex.continuous_exp.comp
    ((hlam.comp hc).add (Complex.continuous_ofReal.comp (hρ.comp hc)))

/-- Compatibility of `complexElementarySpherical` and `realElementarySpherical` on real linear
functionals `μ : 𝔞 →ₗ[ℝ] ℝ`. -/
theorem complexElementarySpherical_ofReal (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (ρ μ : 𝔞 →ₗ[ℝ] ℝ) (g : G) :
    complexElementarySpherical K H ρ (Complex.ofRealCLM.toLinearMap.comp μ) g =
      (realElementarySpherical K H ρ μ g : ℂ) := by
  rw [complexElementarySpherical_def, realElementarySpherical_def]
  have hcongr : (fun k : K ↦
        Complex.exp ((Complex.ofRealCLM.toLinearMap.comp μ) (H ((k : G) * g)) +
          (ρ (H ((k : G) * g)) : ℂ))) =
      fun k : K ↦ ((Real.exp ((μ + ρ) (H ((k : G) * g))) : ℝ) : ℂ) := by
    ext k
    simp [Complex.ofReal_exp, LinearMap.add_apply]
  rw [hcongr]
  exact integral_ofReal

/-- When `H` is right-`K`-invariant, `complexElementarySpherical K H ρ lam` is `K`-bi-invariant. -/
theorem isBiInvariant_complexElementarySpherical (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (hH : ∀ (g : G) (k : K), H (g * (k : G)) = H g)
    (ρ : 𝔞 →ₗ[ℝ] ℝ) (lam : 𝔞 →ₗ[ℝ] ℂ) :
    TauCeti.IsBiInvariant K (complexElementarySpherical K H ρ lam) := by
  rw [TauCeti.isBiInvariant_iff]
  intro g k₁ k₂
  rw [complexElementarySpherical_def, complexElementarySpherical_def]
  have hcongr : (fun k : K ↦
        Complex.exp (lam (H ((k : G) * ((k₁ : G) * g * (k₂ : G)))) +
          (ρ (H ((k : G) * ((k₁ : G) * g * (k₂ : G)))) : ℂ))) =
      fun k : K ↦
        Complex.exp (lam (H (((k * k₁ : K) : G) * g)) +
          (ρ (H (((k * k₁ : K) : G) * g)) : ℂ)) := by
    ext k
    have heq : (k : G) * ((k₁ : G) * g * (k₂ : G)) = (((k * k₁ : K) : G) * g) * (k₂ : G) := by
      simp [mul_assoc]
    rw [heq, hH _ k₂]
  rw [hcongr]
  exact integral_mul_right_eq_self
    (fun u : K ↦ Complex.exp (lam (H ((u : G) * g)) + (ρ (H ((u : G) * g)) : ℂ))) k₁

/-- When `H` is right-`K`-invariant, `realElementarySpherical K H ρ μ` is `K`-bi-invariant. -/
theorem isBiInvariant_realElementarySpherical (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (hH : ∀ (g : G) (k : K), H (g * (k : G)) = H g)
    (ρ μ : 𝔞 →ₗ[ℝ] ℝ) :
    TauCeti.IsBiInvariant K (realElementarySpherical K H ρ μ) := by
  rw [TauCeti.isBiInvariant_iff]
  intro g k₁ k₂
  have h := (isBiInvariant_complexElementarySpherical K H hH ρ
    (Complex.ofRealCLM.toLinearMap.comp μ)).apply g k₁ k₂
  rw [complexElementarySpherical_ofReal, complexElementarySpherical_ofReal] at h
  exact Complex.ofReal_injective h

/-- At `μ = -ρ`, `realElementarySpherical K H ρ (-ρ) g = 1` for every `g : G`. -/
@[simp]
theorem realElementarySpherical_neg_rho (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (ρ : 𝔞 →ₗ[ℝ] ℝ) (g : G) :
    realElementarySpherical K H ρ (-ρ) g = 1 := by
  simp [realElementarySpherical_def]

/-- At `λ = -ρ`, `complexElementarySpherical K H ρ (-ρ)_ℂ g = 1` for every `g : G`. -/
theorem complexElementarySpherical_neg_rho (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (ρ : 𝔞 →ₗ[ℝ] ℝ) (g : G) :
    complexElementarySpherical K H ρ (Complex.ofRealCLM.toLinearMap.comp (-ρ)) g = 1 := by
  rw [complexElementarySpherical_ofReal, realElementarySpherical_neg_rho, Complex.ofReal_one]

/-- When `H 1 = 0` and `H` is right-`K`-invariant, `complexElementarySpherical K H ρ lam 1 = 1`. -/
@[simp]
theorem complexElementarySpherical_one (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (hH : ∀ (g : G) (k : K), H (g * (k : G)) = H g) (hH1 : H 1 = 0)
    (ρ : 𝔞 →ₗ[ℝ] ℝ) (lam : 𝔞 →ₗ[ℝ] ℂ) :
    complexElementarySpherical K H ρ lam 1 = 1 := by
  rw [complexElementarySpherical_def]
  have hk : ∀ k : K, H (k : G) = 0 := fun k ↦ by
    rw [← one_mul (k : G), hH 1 k, hH1]
  simp [hk]

/-- When `H 1 = 0` and `H` is right-`K`-invariant, `realElementarySpherical K H ρ μ 1 = 1`. -/
@[simp]
theorem realElementarySpherical_one (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) (hH : ∀ (g : G) (k : K), H (g * (k : G)) = H g) (hH1 : H 1 = 0)
    (ρ μ : 𝔞 →ₗ[ℝ] ℝ) :
    realElementarySpherical K H ρ μ 1 = 1 := by
  have h := complexElementarySpherical_one K H hH hH1 ρ (Complex.ofRealCLM.toLinearMap.comp μ)
  rw [complexElementarySpherical_ofReal] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Strict positivity `0 < realElementarySpherical K H ρ μ g` when `μ + ρ` is continuous. -/
theorem realElementarySpherical_pos (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) {ρ μ : 𝔞 →ₗ[ℝ] ℝ} (hμρ : Continuous (μ + ρ)) (g : G) :
    0 < realElementarySpherical K H ρ μ g := by
  let f : K → ℝ := fun k ↦ Real.exp ((μ + ρ) (H ((k : G) * g)))
  have hf_cont : Continuous f := continuous_realIntegrand H hμρ g
  obtain ⟨k₀, -, hk₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := K)) hf_cont.continuousOn
  have hm_pos : 0 < f k₀ := Real.exp_pos _
  have hconst_int : Integrable (fun _ : K ↦ f k₀) (haarProb K) := integrable_const (f k₀)
  have hf_int : Integrable f (haarProb K) := integrable_realIntegrand K H hμρ g
  have hle : ∫ _ : K, f k₀ ∂haarProb K ≤ ∫ k : K, f k ∂haarProb K :=
    integral_mono hconst_int hf_int fun k ↦ hk₀ (mem_univ k)
  have hc : ∫ _ : K, f k₀ ∂haarProb K = f k₀ := by simp
  rw [realElementarySpherical_def]
  linarith

/-- Modulus bound `‖φ_λ(g)‖ ≤ φ_{Re λ}(g)` for every continuous `λ : 𝔞 →ₗ[ℝ] ℂ`. -/
theorem norm_complexElementarySpherical_le_real_re (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) {ρ : 𝔞 →ₗ[ℝ] ℝ} (hρ : Continuous ρ)
    {lam : 𝔞 →ₗ[ℝ] ℂ} (hlam : Continuous lam) (g : G) :
    ‖complexElementarySpherical K H ρ lam g‖ ≤
      realElementarySpherical K H ρ (Complex.reCLM.toLinearMap.comp lam) g := by
  rw [complexElementarySpherical_def, realElementarySpherical_def]
  have hre_cont : Continuous (Complex.reCLM.toLinearMap.comp lam + ρ) :=
    (Complex.continuous_re.comp hlam).add hρ
  calc ‖∫ k : K, Complex.exp (lam (H ((k : G) * g)) + (ρ (H ((k : G) * g)) : ℂ)) ∂haarProb K‖
      ≤ ∫ k : K, ‖Complex.exp (lam (H ((k : G) * g)) + (ρ (H ((k : G) * g)) : ℂ))‖ ∂haarProb K :=
        norm_integral_le_integral_norm _
    _ = ∫ k : K, Real.exp ((Complex.reCLM.toLinearMap.comp lam + ρ) (H ((k : G) * g)))
          ∂haarProb K := by
        refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
        dsimp only
        rw [Complex.norm_exp]
        simp [LinearMap.add_apply]

/-- For purely imaginary `λ ∈ i 𝔞*` (`∀ X, (lam X).re = 0`), `‖φ_λ(g)‖ ≤ φ₀(g)`. -/
theorem norm_complexElementarySpherical_le_zero_of_re_eq_zero (K : Subgroup G) [CompactSpace K]
    (H : C(G, 𝔞)) {ρ : 𝔞 →ₗ[ℝ] ℝ} (hρ : Continuous ρ)
    {lam : 𝔞 →ₗ[ℝ] ℂ} (hlam : Continuous lam) (hre : ∀ X : 𝔞, (lam X).re = 0) (g : G) :
    ‖complexElementarySpherical K H ρ lam g‖ ≤ realElementarySpherical K H ρ 0 g := by
  have hcomp : Complex.reCLM.toLinearMap.comp lam = 0 := by ext X; exact hre X
  simpa only [hcomp] using norm_complexElementarySpherical_le_real_re K H hρ hlam g

end ElementarySpherical

section NormedElementarySpherical

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Log-Convexity of Real Elementary Spherical Functions** (on any finite-dimensional / normed
`𝔞` where linear functionals are continuous): for every `g : G`, the function
`μ ↦ log (realElementarySpherical K H ρ μ g)` is convex on `𝔞*`. -/
theorem convexOn_log_realElementarySpherical
    {𝔞 : Type*} [NormedAddCommGroup 𝔞] [NormedSpace ℝ 𝔞] [FiniteDimensional ℝ 𝔞]
    (K : Subgroup G) [CompactSpace K] (H : C(G, 𝔞)) (ρ : 𝔞 →ₗ[ℝ] ℝ) (g : G) :
    ConvexOn ℝ Set.univ (fun μ : 𝔞 →ₗ[ℝ] ℝ ↦ Real.log (realElementarySpherical K H ρ μ g)) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ a b ha hb hab ↦ ?_⟩
  have hcont : ∀ ν : 𝔞 →ₗ[ℝ] ℝ, Continuous ν := fun ν ↦ ν.continuous_of_finiteDimensional
  set I₁ : ℝ := realElementarySpherical K H ρ μ₁ g
  set I₂ : ℝ := realElementarySpherical K H ρ μ₂ g
  set Iab : ℝ := realElementarySpherical K H ρ (a • μ₁ + b • μ₂) g
  have hI₁_pos : 0 < I₁ := realElementarySpherical_pos K H (hcont (μ₁ + ρ)) g
  have hI₂_pos : 0 < I₂ := realElementarySpherical_pos K H (hcont (μ₂ + ρ)) g
  have hIab_pos : 0 < Iab := realElementarySpherical_pos K H (hcont (a • μ₁ + b • μ₂ + ρ)) g
  let f₁ : K → ℝ := fun k ↦ Real.exp ((μ₁ + ρ) (H ((k : G) * g)))
  let f₂ : K → ℝ := fun k ↦ Real.exp ((μ₂ + ρ) (H ((k : G) * g)))
  let fab : K → ℝ := fun k ↦ Real.exp ((a • μ₁ + b • μ₂ + ρ) (H ((k : G) * g)))
  let L : ℝ := a * Real.log I₁ + b * Real.log I₂
  have hpt : ∀ k : K, fab k * Real.exp (-L) ≤ a * (f₁ k / I₁) + b * (f₂ k / I₂) := fun k ↦ by
    let t₁ : ℝ := (μ₁ + ρ) (H ((k : G) * g)) - Real.log I₁
    let t₂ : ℝ := (μ₂ + ρ) (H ((k : G) * g)) - Real.log I₂
    let s₀ : ℝ := a * t₁ + b * t₂
    have hexp_conv : Real.exp s₀ ≤ a * Real.exp t₁ + b * Real.exp t₂ := by
      have h1 := Real.add_one_le_exp (t₁ - s₀)
      have h2 := Real.add_one_le_exp (t₂ - s₀)
      have hlin : 1 ≤ a * Real.exp (t₁ - s₀) + b * Real.exp (t₂ - s₀) := by
        have hsum : a * (t₁ - s₀ + 1) + b * (t₂ - s₀ + 1) = 1 := by
          calc a * (t₁ - s₀ + 1) + b * (t₂ - s₀ + 1)
              = (a * t₁ + b * t₂) - (a + b) * s₀ + (a + b) := by ring
            _ = s₀ - 1 * s₀ + 1 := by rw [hab]
            _ = 1 := by ring
        nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
      have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg s₀)
      calc Real.exp s₀
          = 1 * Real.exp s₀ := (one_mul _).symm
        _ ≤ (a * Real.exp (t₁ - s₀) + b * Real.exp (t₂ - s₀)) * Real.exp s₀ := hmul
        _ = a * (Real.exp (t₁ - s₀) * Real.exp s₀) +
              b * (Real.exp (t₂ - s₀) * Real.exp s₀) := by ring
        _ = a * Real.exp t₁ + b * Real.exp t₂ := by
              rw [← Real.exp_add, ← Real.exp_add, sub_add_cancel, sub_add_cancel]
    have hlhs : Real.exp s₀ = fab k * Real.exp (-L) := by
      dsimp only [s₀]
      rw [← Real.exp_add]
      congr 1
      dsimp only [t₁, t₂, L]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have hρ_id : ρ (H ((k : G) * g)) = (a + b) * ρ (H ((k : G) * g)) := by rw [hab, one_mul]
      linarith
    have hrhs1 : Real.exp t₁ = f₁ k / I₁ := by
      dsimp only [t₁, f₁]
      rw [Real.exp_sub, Real.exp_log hI₁_pos]
    have hrhs2 : Real.exp t₂ = f₂ k / I₂ := by
      dsimp only [t₂, f₂]
      rw [Real.exp_sub, Real.exp_log hI₂_pos]
    simpa only [hlhs, hrhs1, hrhs2] using hexp_conv
  have hf₁_int : Integrable f₁ (haarProb K) := integrable_realIntegrand K H (hcont (μ₁ + ρ)) g
  have hf₂_int : Integrable f₂ (haarProb K) := integrable_realIntegrand K H (hcont (μ₂ + ρ)) g
  have hfab_int : Integrable fab (haarProb K) :=
    integrable_realIntegrand K H (hcont (a • μ₁ + b • μ₂ + ρ)) g
  have hint_le : ∫ k : K, fab k * Real.exp (-L) ∂haarProb K ≤
      ∫ k : K, (a * (f₁ k / I₁) + b * (f₂ k / I₂)) ∂haarProb K :=
    integral_mono (hfab_int.mul_const _)
      (((hf₁_int.div_const I₁).const_mul a).add ((hf₂_int.div_const I₂).const_mul b)) hpt
  rw [integral_mul_const, integral_add ((hf₁_int.div_const I₁).const_mul a)
      ((hf₂_int.div_const I₂).const_mul b),
    integral_const_mul, integral_const_mul, integral_div, integral_div] at hint_le
  have hI₁_eq : ∫ k : K, f₁ k ∂haarProb K = I₁ := rfl
  have hI₂_eq : ∫ k : K, f₂ k ∂haarProb K = I₂ := rfl
  have hIab_eq : ∫ k : K, fab k ∂haarProb K = Iab := rfl
  rw [hI₁_eq, hI₂_eq, hIab_eq, div_self hI₁_pos.ne', div_self hI₂_pos.ne', mul_one, mul_one,
    hab] at hint_le
  have hle_exp : Iab ≤ Real.exp L := by
    have hmul := mul_le_mul_of_nonneg_right hint_le (Real.exp_nonneg L)
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact (Real.log_le_iff_le_exp hIab_pos).mpr hle_exp

/-- **Rank-One Complementary-Series Interpolation via Log-Convexity.**
Given `2 ≤ m_{2α}`, `ρ = (m_α / 2 + m_{2α}) α`, `1 ≤ C`, `0 ≤ α X`, and Harish-Chandra's `φ₀`
bound `φ₀(expX) ≤ C exp(-ρ(X)) (1 + ‖X‖)`, any `λ : 𝔞 →ₗ[ℝ] ℂ` that is either purely imaginary or
real `t • α` with `|t| ≤ m_α / 2 + 1` and Weyl-even `φ_{-tα}(expX) = φ_{tα}(expX)` satisfies
`‖φ_λ(k₁ * expX * k₂)‖ ≤ C * exp((1 - m_{2α}) α(X)) * (1 + ‖X‖)`. -/
theorem norm_complexElementarySpherical_le_of_rankOne_bound
    {𝔞 : Type*} [NormedAddCommGroup 𝔞] [NormedSpace ℝ 𝔞] [FiniteDimensional ℝ 𝔞]
    (K : Subgroup G) [CompactSpace K] (H : C(G, 𝔞))
    (hH : ∀ (g : G) (k : K), H (g * (k : G)) = H g)
    (α : 𝔞 →ₗ[ℝ] ℝ) {m_α m_2α : ℕ} (hm2 : 2 ≤ m_2α)
    {ρ : 𝔞 →ₗ[ℝ] ℝ} (hρ : ρ = ((m_α : ℝ) / 2 + (m_2α : ℝ)) • α)
    {C : ℝ} (hC : 1 ≤ C) {X : 𝔞} (hX : 0 ≤ α X) {expX : G}
    (hφ0 : realElementarySpherical K H ρ 0 expX ≤ C * Real.exp (-ρ X) * (1 + ‖X‖))
    {lam : 𝔞 →ₗ[ℝ] ℂ}
    (hlam : (∀ Y : 𝔞, (lam Y).re = 0) ∨
      ∃ t : ℝ, |t| ≤ (m_α : ℝ) / 2 + 1 ∧
        lam = Complex.ofRealCLM.toLinearMap.comp (t • α) ∧
        realElementarySpherical K H ρ ((-t) • α) expX =
          realElementarySpherical K H ρ (t • α) expX)
    (k₁ k₂ : K) :
    ‖complexElementarySpherical K H ρ lam ((k₁ : G) * expX * (k₂ : G))‖ ≤
      C * Real.exp ((1 - (m_2α : ℝ)) * α X) * (1 + ‖X‖) := by
  rw [(isBiInvariant_complexElementarySpherical K H hH ρ lam).apply expX k₁ k₂]
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have h1X_ge : 1 ≤ 1 + ‖X‖ := le_add_of_nonneg_right (norm_nonneg X)
  have h1X_pos : 0 < 1 + ‖X‖ := zero_lt_one.trans_le h1X_ge
  rcases hlam with him | ⟨t, ht_le, rfl, hweyl⟩
  · have h0 := norm_complexElementarySpherical_le_zero_of_re_eq_zero K H
      ρ.continuous_of_finiteDimensional lam.continuous_of_finiteDimensional him expX
    have hexp_le : Real.exp (-ρ X) ≤ Real.exp ((1 - (m_2α : ℝ)) * α X) := by
      apply Real.exp_le_exp.mpr
      rw [hρ, LinearMap.smul_apply, smul_eq_mul]
      have hm2_cast : (2 : ℝ) ≤ (m_2α : ℝ) := by exact_mod_cast hm2
      have hmα_nn : (0 : ℝ) ≤ (m_α : ℝ) := Nat.cast_nonneg m_α
      nlinarith
    calc ‖complexElementarySpherical K H ρ lam expX‖
        ≤ realElementarySpherical K H ρ 0 expX := h0
      _ ≤ C * Real.exp (-ρ X) * (1 + ‖X‖) := hφ0
      _ ≤ C * Real.exp ((1 - (m_2α : ℝ)) * α X) * (1 + ‖X‖) := by
          gcongr
  · rw [complexElementarySpherical_ofReal]
    set s : ℝ := |t|
    have hs_eq : realElementarySpherical K H ρ (t • α) expX =
        realElementarySpherical K H ρ ((-s) • α) expX := by
      dsimp only [s]
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0, hweyl]
      · rw [abs_of_neg ht0, neg_neg]
    have hpos_t : 0 < realElementarySpherical K H ρ (t • α) expX :=
      realElementarySpherical_pos K H ((t • α + ρ).continuous_of_finiteDimensional) expX
    rw [Complex.norm_real, Real.norm_of_nonneg hpos_t.le, hs_eq]
    set R : ℝ := (m_α : ℝ) / 2 + (m_2α : ℝ)
    have hm2_cast : (2 : ℝ) ≤ (m_2α : ℝ) := by exact_mod_cast hm2
    have hmα_nn : (0 : ℝ) ≤ (m_α : ℝ) := Nat.cast_nonneg m_α
    have hR_pos : 0 < R := by dsimp only [R]; linarith
    have hs_nn : 0 ≤ s := abs_nonneg t
    have hs_le_R : s ≤ R := by dsimp only [R]; linarith
    let a : ℝ := 1 - s / R
    let b : ℝ := s / R
    have ha_nn : 0 ≤ a := sub_nonneg.mpr ((div_le_one hR_pos).mpr hs_le_R)
    have hb_nn : 0 ≤ b := div_nonneg hs_nn hR_pos.le
    have hab : a + b = 1 := sub_add_cancel 1 (s / R)
    have ha_le_one : a ≤ 1 := by dsimp only [a]; linarith
    have hcomb : a • (0 : 𝔞 →ₗ[ℝ] ℝ) + b • (-ρ) = (-s) • α := by
      rw [smul_zero, zero_add, hρ, smul_neg, smul_smul, ← neg_smul]
      congr 1
      dsimp only [b, R]
      rw [div_mul_cancel₀ s hR_pos.ne']
    have hconv := (convexOn_log_realElementarySpherical K H ρ expX).2
      (mem_univ 0) (mem_univ (-ρ)) ha_nn hb_nn hab
    dsimp only at hconv
    rw [hcomb, realElementarySpherical_neg_rho, Real.log_one, smul_zero, add_zero,
      smul_eq_mul] at hconv
    have hφ0_pos : 0 < realElementarySpherical K H ρ 0 expX :=
      realElementarySpherical_pos K H ((0 + ρ).continuous_of_finiteDimensional) expX
    have hpos_ns : 0 < realElementarySpherical K H ρ ((-s) • α) expX :=
      realElementarySpherical_pos K H (((-s) • α + ρ).continuous_of_finiteDimensional) expX
    have hlog_φ0 : Real.log (realElementarySpherical K H ρ 0 expX) ≤
        Real.log C - R * α X + Real.log (1 + ‖X‖) := by
      have h1 := Real.log_le_log hφ0_pos hφ0
      have hρX : -ρ X = -(R * α X) := by rw [hρ, LinearMap.smul_apply, smul_eq_mul]
      rw [Real.log_mul (mul_pos hC_pos (Real.exp_pos _)).ne' h1X_pos.ne',
        Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hρX] at h1
      linarith
    have haR : -(a * R) ≤ 1 - (m_2α : ℝ) := by
      have h1 : -(a * R) = s - R := by
        dsimp only [a]
        field_simp [hR_pos.ne']
        ring
      rw [h1]
      dsimp only [R]
      linarith
    have hlog_C_nn : 0 ≤ Real.log C := Real.log_nonneg hC
    have hlog_1X_nn : 0 ≤ Real.log (1 + ‖X‖) := Real.log_nonneg h1X_ge
    have hlog_le : Real.log (realElementarySpherical K H ρ ((-s) • α) expX) ≤
        Real.log (C * Real.exp ((1 - (m_2α : ℝ)) * α X) * (1 + ‖X‖)) := by
      rw [Real.log_mul (mul_pos hC_pos (Real.exp_pos _)).ne' h1X_pos.ne',
        Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hmul1 := mul_le_mul_of_nonneg_left hlog_φ0 ha_nn
      have hmulC : a * Real.log C ≤ Real.log C := mul_le_of_le_one_left hlog_C_nn ha_le_one
      have hmulX : a * Real.log (1 + ‖X‖) ≤ Real.log (1 + ‖X‖) :=
        mul_le_of_le_one_left hlog_1X_nn ha_le_one
      have hmulα : -(a * R) * α X ≤ (1 - (m_2α : ℝ)) * α X :=
        mul_le_mul_of_nonneg_right haR hX
      linarith
    exact (Real.log_le_log_iff hpos_ns
      (mul_pos (mul_pos hC_pos (Real.exp_pos _)) h1X_pos)).mp hlog_le

/-- **Sharpness of `C ≥ 1` at `t = 0` under Weyl-Evenness.**
Any real-valued function `F : ℝ → ℝ` with `F 0 = 1`, `F (-t) = F t`, and `DifferentiableAt ℝ F 0`
has `HasDerivAt F 0 0`; consequently, whenever `(m_2α - 1) * c > 1` (for instance `m_2α = 7` and
`c ∈ {1/2, 1}` in curvature-`(-1)` octonionic hyperbolic normalization), there exists `t > 0` such
that `exp((1 - m_2α) * c * t) * (1 + t) < F t`, so the unscaled `C = 1` bound cannot hold. -/
theorem exists_pos_gt_rankOne_decay_of_even_differentiableAt
    {F : ℝ → ℝ} (hF0 : F 0 = 1) (heven : ∀ t : ℝ, F (-t) = F t)
    (hdiff : DifferentiableAt ℝ F 0) {m_2α : ℕ} {c : ℝ}
    (hc : 1 < ((m_2α : ℝ) - 1) * c) :
    ∃ t : ℝ, 0 < t ∧ Real.exp ((1 - (m_2α : ℝ)) * (c * t)) * (1 + t) < F t := by
  have hd0 : HasDerivAt F 0 0 := by
    have hd := hdiff.hasDerivAt
    have hneg : HasDerivAt (fun t : ℝ ↦ F (-t)) (deriv F 0 * (-1)) 0 :=
      HasDerivAt.comp (0 : ℝ) (by simpa using hd) (hasDerivAt_neg (0 : ℝ))
    have hcongr : HasDerivAt F (deriv F 0 * (-1)) 0 :=
      hneg.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (heven x).symm)
    have heq : deriv F 0 = deriv F 0 * (-1) := hd.unique hcongr
    have hz : deriv F 0 = 0 := by linarith
    rw [hz] at hd
    exact hd
  let G_rhs : ℝ → ℝ := fun t ↦ Real.exp ((1 - (m_2α : ℝ)) * c * t) * (1 + t)
  have hG0 : G_rhs 0 = 1 := by simp [G_rhs]
  have hG_deriv : HasDerivAt G_rhs ((1 - (m_2α : ℝ)) * c + 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - (m_2α : ℝ)) * c * t) ((1 - (m_2α : ℝ)) * c) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ((1 - (m_2α : ℝ)) * c)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp ((1 - (m_2α : ℝ)) * c * t))
        ((1 - (m_2α : ℝ)) * c) 0 := by
      simpa using h1.exp
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add 1
    exact (hexp.mul hlin).congr_deriv (by simp only [mul_zero, Real.exp_zero]; ring)
  set slope0 : ℝ := ((m_2α : ℝ) - 1) * c - 1
  have hslope_pos : 0 < slope0 := by dsimp only [slope0]; linarith
  have hdiff_FG : HasDerivAt (fun t ↦ F t - G_rhs t) slope0 0 := by
    refine (hd0.sub hG_deriv).congr_deriv ?_
    dsimp only [slope0]
    ring
  rw [hasDerivAt_iff_tendsto_slope] at hdiff_FG
  have hev := (tendsto_order.mp hdiff_FG).1 (slope0 / 2) (half_lt_self hslope_pos)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have ht_pos : 0 < δ / 2 := half_pos hδ_pos
  have ht_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  have hsl := hball ht_dist (mem_compl_singleton_iff.mpr ht_pos.ne')
  rw [slope_def_field, hF0, hG0, sub_self, sub_zero, sub_zero, lt_div_iff₀ ht_pos] at hsl
  have hpos_prod : 0 < slope0 / 2 * (δ / 2) := mul_pos (half_pos hslope_pos) ht_pos
  have hFG_pos : 0 < F (δ / 2) - G_rhs (δ / 2) := hpos_prod.trans hsl
  have hG_eq : G_rhs (δ / 2) = Real.exp ((1 - (m_2α : ℝ)) * (c * (δ / 2))) * (1 + δ / 2) := by
    dsimp only [G_rhs]; ring_nf
  linarith

end NormedElementarySpherical

end LieGroup
