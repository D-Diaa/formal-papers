/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Connected Graph Laplacian Factorizations, Left Inverses, and Kronecker Pseudoinverses

Injective square-root factorizations `Z : Matrix V κ ℝ` of the graph Laplacian `G.lapMatrix ℝ`
(`Z * Zᵀ = G.lapMatrix ℝ` and `Function.Injective Z.mulVec`), explicit reduced-basis
construction via `Matrix.IsDisagreementBasis`, Gram positive definiteness and centering-projection
identities for `Matrix.laplacianLeftInv Z`, and closed-range Moore–Penrose pseudoinverses for the
Kronecker lift `Matrix.kronIdCLM Z` on `PiLp 2 fun _ : V ↦ E` over any real Hilbert space `E`
(including infinite-dimensional spaces). All results in this module are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.IsLaplacianFactor`: predicate asserting `Z * Zᵀ = G.lapMatrix ℝ` and
  `Function.Injective Z.mulVec`.
* `Matrix.laplacianFactor`: canonical reduced-basis factor
  `R * CFC.sqrt (Rᵀ * G.lapMatrix ℝ * R)`.
* `Matrix.laplacianLeftInv`: Gram left inverse `(Zᵀ * Z)⁻¹ * Zᵀ`.

## Main results

* **Existence and reduced-basis realization**: `Matrix.laplacianFactor_mul_transpose`,
  `Matrix.isLaplacianFactor_laplacianFactor`, `Matrix.exists_isLaplacianFactor`.
* **Gram invertibility and centering projection**:
  `Matrix.IsLaplacianFactor.posDef_transpose_mul_self`,
  `Matrix.IsLaplacianFactor.laplacianLeftInv_mul_self`,
  `Matrix.IsLaplacianFactor.mul_laplacianLeftInv`,
  `Matrix.IsLaplacianFactor.transpose_mulVec_const_one`,
  `Matrix.IsLaplacianFactor.transpose_mulVec_eq_zero_iff`,
  `Matrix.IsLaplacianFactor.sum_mulVec_eq_zero`.
* **Hilbert-space Kronecker lift and Moore–Penrose pseudoinverse**: `Matrix.kronIdCLM_adjoint`,
  `Matrix.IsLaplacianFactor.injective_kronIdCLM`,
  `Matrix.IsLaplacianFactor.surjective_kronIdCLM_transpose`,
  `Matrix.IsLaplacianFactor.isClosed_range_kronIdCLM`,
  `Matrix.IsLaplacianFactor.moorePenrose_kronIdCLM`,
  `Matrix.IsLaplacianFactor.mem_ker_kronIdCLM_transpose_iff`,
  `Matrix.IsLaplacianFactor.mem_range_kronIdCLM_iff`.
* **Path-graph realization and sharpness witnesses**: `Matrix.isLaplacianFactor_pathThree_witness`,
  `Matrix.moorePenrose_kronIdCLM_pathThree_witness`,
  `Matrix.not_exists_isLaplacianFactor_bot_fin_two`,
  `Matrix.padded_pathThree_not_isLaplacianFactor`.

## Implementation notes

* `Matrix.laplacianFactor` uses `Classical.decEq κ` internally so callers need not carry
  `[DecidableEq κ]` in the definition signature.
* `Matrix.laplacianLeftInv` uses Mathlib's totalized matrix inverse `(Zᵀ * Z)⁻¹`, which equals
  the true inverse whenever `Z` is an injective Laplacian factor (`(Zᵀ * Z).PosDef`).

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics **92**,
  American Mathematical Society, Providence, RI, 1997, `doi:10.1090/cbms/092`,
  `ISBN 978-0-8218-0315-8`.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  `doi:10.1007/978-1-4614-1939-6`, `ISBN 978-1-4614-1938-9`.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, `doi:10.1007/b97366`, `ISBN 978-0-387-00293-4`.

## Tags

graph Laplacian, matrix factorization, Gram matrix, Kronecker product, Moore-Penrose pseudoinverse
-/

public section

namespace Matrix

open scoped InnerProductSpace MatrixOrder

/-! ### 1. Connected Laplacian Factorization Predicate and Construction -/

private lemma mulVec_eq_zero_of_sqrt_mulVec_eq_zero_classical {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℝ} (hM : M.PosDef) {w : κ → ℝ}
    (hw : (have : DecidableEq κ := Classical.decEq κ; CFC.sqrt M) *ᵥ w = 0) :
    w = 0 := by
  dsimp only at hw
  have : DecidableEq κ := Classical.decEq κ
  have hMw : M *ᵥ w = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, ← mulVec_mulVec, hw, mulVec_zero]
  exact hM.mulVec_injective (by simpa only [mulVec_zero] using hMw)

section LaplacianFactorDef

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]

/-- A matrix `Z : Matrix V κ ℝ` is an injective Laplacian factor of `G` when `Z * Zᵀ = L_G` and
`Z.mulVec` is injective. -/
@[expose] def IsLaplacianFactor (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Matrix V κ ℝ) : Prop :=
  Z * Zᵀ = G.lapMatrix ℝ ∧ Function.Injective Z.mulVec

/-- Unfolding characterization of `Matrix.IsLaplacianFactor`. -/
theorem isLaplacianFactor_def (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Matrix V κ ℝ) :
    IsLaplacianFactor G Z ↔ Z * Zᵀ = G.lapMatrix ℝ ∧ Function.Injective Z.mulVec := Iff.rfl

/-- Characterization of `Matrix.IsLaplacianFactor` as `Z * Zᵀ = G.lapMatrix ℝ` and injectivity of
`Z.mulVec`. -/
@[simp, grind =]
theorem isLaplacianFactor_iff (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Matrix V κ ℝ) :
    IsLaplacianFactor G Z ↔ Z * Zᵀ = G.lapMatrix ℝ ∧ Function.Injective Z.mulVec := Iff.rfl

namespace IsLaplacianFactor

variable {G : SimpleGraph V} [DecidableRel G.Adj] {Z : Matrix V κ ℝ} (hZ : IsLaplacianFactor G Z)
include hZ

/-- The outer product `Z * Zᵀ` of a Laplacian factor recovers `G.lapMatrix ℝ`. -/
theorem mul_transpose : Z * Zᵀ = G.lapMatrix ℝ := hZ.1

/-- Multiplication by a Laplacian factor is injective. -/
theorem mulVec_injective : Function.Injective Z.mulVec := hZ.2

end IsLaplacianFactor

/-- Canonical reduced-basis Laplacian factor `R * CFC.sqrt (Rᵀ * G.lapMatrix ℝ * R)`. -/
@[expose] noncomputable def laplacianFactor (R : Matrix V κ ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V κ ℝ :=
  have : DecidableEq κ := Classical.decEq κ
  R * CFC.sqrt (Rᵀ * G.lapMatrix ℝ * R)

/-- Explicit square-root formula for `Matrix.laplacianFactor`. -/
theorem laplacianFactor_def (R : Matrix V κ ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    have : DecidableEq κ := Classical.decEq κ
    laplacianFactor R G = R * CFC.sqrt (Rᵀ * G.lapMatrix ℝ * R) := rfl

private lemma lapMatrix_mulVec_const_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ *ᵥ (fun _ ↦ 1) = 0 :=
  G.lapMatrix_mulVec_one_eq_zero ℝ

private lemma lapMatrix_mul_vecMulVec_consensusUnitVec (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ * vecMulVec (consensusUnitVec V) (consensusUnitVec V) = 0 := by
  have hLv : G.lapMatrix ℝ *ᵥ consensusUnitVec V = 0 := by
    rw [consensusUnitVec_def, mulVec_smul, lapMatrix_mulVec_const_one, smul_zero]
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply]
  calc ∑ k, G.lapMatrix ℝ i k * (consensusUnitVec V k * consensusUnitVec V j)
      = (∑ k, G.lapMatrix ℝ i k * consensusUnitVec V k) * consensusUnitVec V j := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
    _ = (G.lapMatrix ℝ *ᵥ consensusUnitVec V) i * consensusUnitVec V j := rfl
    _ = 0 := by rw [hLv, Pi.zero_apply, zero_mul]

private lemma vecMulVec_consensusUnitVec_mul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    vecMulVec (consensusUnitVec V) (consensusUnitVec V) * G.lapMatrix ℝ = 0 := by
  have hLv : G.lapMatrix ℝ *ᵥ consensusUnitVec V = 0 := by
    rw [consensusUnitVec_def, mulVec_smul, lapMatrix_mulVec_const_one, smul_zero]
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply]
  calc ∑ k, consensusUnitVec V i * consensusUnitVec V k * G.lapMatrix ℝ k j
      = consensusUnitVec V i * ∑ k, G.lapMatrix ℝ j k * consensusUnitVec V k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(G.isSymm_lapMatrix ℝ).apply k j]
        ring
    _ = consensusUnitVec V i * (G.lapMatrix ℝ *ᵥ consensusUnitVec V) j := rfl
    _ = 0 := by rw [hLv, Pi.zero_apply, mul_zero]

private lemma consensusProjMatrix_mul_lapMatrix_mul_consensusProjMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    consensusProjMatrix V * G.lapMatrix ℝ * consensusProjMatrix V = G.lapMatrix ℝ := by
  rw [consensusProjMatrix_eq_one_sub_vecMulVec, Matrix.sub_mul, Matrix.one_mul,
    vecMulVec_consensusUnitVec_mul_lapMatrix, sub_zero, Matrix.mul_sub, Matrix.mul_one,
    lapMatrix_mul_vecMulVec_consensusUnitVec, sub_zero]

/-- For every orthonormal disagreement basis `R` and any graph `G`,
`laplacianFactor R G * (laplacianFactor R G)ᵀ = G.lapMatrix ℝ`. -/
theorem laplacianFactor_mul_transpose [DecidableEq κ] {R : Matrix V κ ℝ}
    (hR : IsDisagreementBasis R) (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianFactor R G * (laplacianFactor R G)ᵀ = G.lapMatrix ℝ := by
  have hL_psd : (G.lapMatrix ℝ).PosSemidef := G.posSemidef_lapMatrix ℝ
  have hM_psd : (Rᵀ * G.lapMatrix ℝ * R).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hL_psd.conjTranspose_mul_mul_same R
  have hsqrt := hM_psd.sqrt_mul_transpose_sqrt
  have hdef := laplacianFactor_def R G
  dsimp only at hdef
  rw [hdef, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc R, hsqrt]
  calc R * (Rᵀ * G.lapMatrix ℝ * R) * Rᵀ
      = (R * Rᵀ) * G.lapMatrix ℝ * (R * Rᵀ) := by simp only [Matrix.mul_assoc]
    _ = consensusProjMatrix V * G.lapMatrix ℝ * consensusProjMatrix V := by rw [hR.mul_transpose]
    _ = G.lapMatrix ℝ := consensusProjMatrix_mul_lapMatrix_mul_consensusProjMatrix G

/-- When `G` is connected and `R` is an orthonormal disagreement basis, `laplacianFactor R G` is
an injective Laplacian factor of `G`. -/
theorem isLaplacianFactor_laplacianFactor [DecidableEq κ] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {R : Matrix V κ ℝ} (hR : IsDisagreementBasis R) :
    IsLaplacianFactor G (laplacianFactor R G) := by
  refine (isLaplacianFactor_iff G _).mpr ⟨laplacianFactor_mul_transpose hR G, ?_⟩
  have hL_psd : (G.lapMatrix ℝ).PosSemidef := G.posSemidef_lapMatrix ℝ
  have hM_pd : (Rᵀ * G.lapMatrix ℝ * R).PosDef :=
    posDef_reducedMatrix hL_psd (lapMatrix_mulVec_const_one G)
      (fun x hx i j ↦ G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hx i j
        (hG.preconnected i j)) hR
  intro w₁ w₂ h
  have hsub : laplacianFactor R G *ᵥ (w₁ - w₂) = 0 := by
    rw [mulVec_sub, h, sub_self]
  have hdef := laplacianFactor_def R G
  dsimp only at hdef
  rw [hdef, ← mulVec_mulVec] at hsub
  have hsq := hR.mulVec_injective (hsub.trans (mulVec_zero R).symm)
  exact sub_eq_zero.mp (mulVec_eq_zero_of_sqrt_mulVec_eq_zero_classical hM_pd hsq)

end LaplacianFactorDef

/-- Every connected finite simple graph admits an injective Laplacian factor of size
`|V| × (|V| - 1)`. -/
theorem exists_isLaplacianFactor {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ Z : Matrix V (Fin (Fintype.card V - 1)) ℝ, IsLaplacianFactor G Z := by
  obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := V)
  exact ⟨laplacianFactor R G, isLaplacianFactor_laplacianFactor hG hR⟩

/-! ### 2. Matrix-Level Gram Invertibility, Left Inverse, and Projections -/

section LeftInverse

variable {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]

/-- Canonical Moore–Penrose left inverse `(Zᵀ * Z)⁻¹ * Zᵀ` of a tall matrix `Z : Matrix V κ ℝ`. -/
@[expose] noncomputable def laplacianLeftInv (Z : Matrix V κ ℝ) : Matrix κ V ℝ :=
  (Zᵀ * Z)⁻¹ * Zᵀ

/-- Definitional unfolding of `Matrix.laplacianLeftInv`. -/
theorem laplacianLeftInv_def (Z : Matrix V κ ℝ) :
    laplacianLeftInv Z = (Zᵀ * Z)⁻¹ * Zᵀ := rfl

end LeftInverse

namespace IsLaplacianFactor

section MatrixProperties

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Z : Matrix V κ ℝ} (hZ : IsLaplacianFactor G Z)
include hZ

/-- The Gram matrix `Zᵀ * Z` of any injective Laplacian factor is positive definite. -/
theorem posDef_transpose_mul_self : (Zᵀ * Z).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self Z hZ.mulVec_injective

/-- Every column of `Z` sums to `0`, i.e., `Zᵀ *ᵥ 1 = 0`. -/
theorem transpose_mulVec_const_one : Zᵀ *ᵥ (fun _ ↦ 1) = 0 := by
  have hdot : (Zᵀ *ᵥ (fun _ ↦ (1 : ℝ))) ⬝ᵥ (Zᵀ *ᵥ (fun _ ↦ (1 : ℝ))) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
      hZ.mul_transpose, lapMatrix_mulVec_const_one G, zero_dotProduct]
  exact dotProduct_self_eq_zero.mp hdot

/-- Every vector in the column space of `Z` has zero coordinate sum. -/
theorem sum_mulVec_eq_zero (w : κ → ℝ) : ∑ i, (Z *ᵥ w) i = 0 := by
  calc ∑ i, (Z *ᵥ w) i = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (Z *ᵥ w) := by simp [dotProduct]
    _ = (Zᵀ *ᵥ fun _ ↦ 1) ⬝ᵥ w := by rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = 0 := by rw [hZ.transpose_mulVec_const_one, zero_dotProduct]

/-- For connected `G`, `Zᵀ *ᵥ x = 0` holds if and only if `x` is constant. -/
theorem transpose_mulVec_eq_zero_iff (hG : G.Connected) (x : V → ℝ) :
    Zᵀ *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hLx : G.lapMatrix ℝ *ᵥ x = 0 := by
      rw [← hZ.mul_transpose, ← mulVec_mulVec, hx, mulVec_zero]
    have hreach := G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hLx
    obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨x v₀, funext fun i ↦ hreach i v₀ (hG.preconnected i v₀)⟩
  · rintro ⟨c, rfl⟩
    have hc : (fun _ : V ↦ c) = c • fun _ ↦ (1 : ℝ) := by ext; simp
    calc Zᵀ *ᵥ (fun _ ↦ c) = Zᵀ *ᵥ (c • fun _ ↦ (1 : ℝ)) := by rw [hc]
      _ = c • (Zᵀ *ᵥ fun _ ↦ 1) := mulVec_smul Zᵀ c _
      _ = 0 := by rw [hZ.transpose_mulVec_const_one, smul_zero]

section DecidableKappa

variable [DecidableEq κ]

/-- `laplacianLeftInv Z` is a left inverse of `Z`: `laplacianLeftInv Z * Z = 1`. -/
theorem laplacianLeftInv_mul_self : laplacianLeftInv Z * Z = 1 := by
  have hunit : IsUnit (Zᵀ * Z) := hZ.posDef_transpose_mul_self.isUnit
  rw [laplacianLeftInv_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit)]

/-- For connected `G`, `Z * laplacianLeftInv Z` is the centering projection
`Matrix.consensusProjMatrix V`. -/
theorem mul_laplacianLeftInv (hG : G.Connected) :
    Z * laplacianLeftInv Z = consensusProjMatrix V := by
  have hunit : IsUnit (Zᵀ * Z) := hZ.posDef_transpose_mul_self.isUnit
  have hmul_inv : (Zᵀ * Z) * (Zᵀ * Z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)
  have hmulVec : ∀ x : V → ℝ, (Z * laplacianLeftInv Z) *ᵥ x = consensusProjMatrix V *ᵥ x := by
    intro x
    -- Step 1: show `x - (Z * laplacianLeftInv Z) *ᵥ x ∈ ker Zᵀ`, hence constant.
    have hker : Zᵀ *ᵥ (x - (Z * laplacianLeftInv Z) *ᵥ x) = 0 := by
      rw [mulVec_sub]
      calc Zᵀ *ᵥ x - Zᵀ *ᵥ ((Z * laplacianLeftInv Z) *ᵥ x)
          = Zᵀ *ᵥ x - (Zᵀ * (Z * ((Zᵀ * Z)⁻¹ * Zᵀ))) *ᵥ x := by
              rw [laplacianLeftInv_def, mulVec_mulVec]
        _ = Zᵀ *ᵥ x - ((Zᵀ * Z) * (Zᵀ * Z)⁻¹ * Zᵀ) *ᵥ x := by
              simp only [Matrix.mul_assoc]
        _ = Zᵀ *ᵥ x - ((1 : Matrix κ κ ℝ) * Zᵀ) *ᵥ x := by rw [hmul_inv]
        _ = 0 := by rw [Matrix.one_mul, sub_self]
    obtain ⟨c, hc⟩ := (hZ.transpose_mulVec_eq_zero_iff hG (x - (Z * laplacianLeftInv Z) *ᵥ x)).mp
      hker
    -- Step 2: apply `consensusProjMatrix V` using column-sum zero of `Z`.
    have hpi_sub : consensusProjMatrix V *ᵥ (x - (Z * laplacianLeftInv Z) *ᵥ x) = 0 := by
      rw [hc, consensusProjMatrix_mulVec_const]
    have hpi_proj : consensusProjMatrix V *ᵥ ((Z * laplacianLeftInv Z) *ᵥ x) =
        (Z * laplacianLeftInv Z) *ᵥ x := by
      rw [← mulVec_mulVec]
      ext i
      rw [consensusProjMatrix_mulVec_apply, hZ.sum_mulVec_eq_zero, zero_div, sub_zero]
    rw [mulVec_sub, hpi_proj, sub_eq_zero] at hpi_sub
    exact hpi_sub.symm
  ext i j
  have hij := congrFun (hmulVec (Pi.single j 1)) i
  simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hij

end DecidableKappa

end MatrixProperties

/-! ### 3. Hilbert-Space Kronecker Lift and Closed-Range Moore–Penrose API -/

end IsLaplacianFactor

section HilbertKron

/-- The Hilbert-space adjoint of `kronIdCLM A` is `kronIdCLM Aᵀ`. -/
theorem kronIdCLM_adjoint {E ι ι' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype ι] [Fintype ι'] (A : Matrix ι' ι ℝ) :
    (kronIdCLM (E := E) A).adjoint = kronIdCLM Aᵀ := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (kronIdCLM (E := E) Aᵀ) (kronIdCLM A)).mpr ?_
  intro x y
  simp only [kronIdCLM_apply]
  simpa only [transpose_transpose] using inner_kronIdMap_left Aᵀ x y

end HilbertKron

namespace IsLaplacianFactor

section KronAPI

variable {V κ E : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Z : Matrix V κ ℝ} (hZ : IsLaplacianFactor G Z)
include hZ

/-- The Kronecker lift `kronIdCLM (E := E) Z` is injective for any inner product space `E`. -/
theorem injective_kronIdCLM : Function.Injective (kronIdCLM (E := E) Z) := by
  classical
  intro w₁ w₂ h
  have hsub : kronIdMap (E := E) Z (w₁ - w₂) = 0 := by
    rw [map_sub, ← kronIdCLM_apply, ← kronIdCLM_apply, h, sub_self]
  have hw : w₁ - w₂ = 0 := by
    calc w₁ - w₂ = kronIdMap (E := E) (1 : Matrix κ κ ℝ) (w₁ - w₂) := by
          rw [kronIdMap_id, LinearMap.id_apply]
      _ = kronIdMap (laplacianLeftInv Z * Z) (w₁ - w₂) := by rw [hZ.laplacianLeftInv_mul_self]
      _ = kronIdMap (laplacianLeftInv Z) (kronIdMap Z (w₁ - w₂)) := by
          rw [kronIdMap_mul, LinearMap.comp_apply]
      _ = 0 := by rw [hsub, map_zero]
  exact sub_eq_zero.mp hw

/-- The transposed Kronecker lift `kronIdCLM (E := E) Zᵀ` is surjective for any inner product
space `E`. -/
theorem surjective_kronIdCLM_transpose : Function.Surjective (kronIdCLM (E := E) Zᵀ) := by
  classical
  intro w
  refine ⟨kronIdCLM (E := E) (laplacianLeftInv Z)ᵀ w, ?_⟩
  have hmul : Zᵀ * (laplacianLeftInv Z)ᵀ = 1 := by
    rw [← transpose_mul, hZ.laplacianLeftInv_mul_self, transpose_one]
  rw [kronIdCLM_apply, kronIdCLM_apply, ← LinearMap.comp_apply, ← kronIdMap_mul, hmul,
    kronIdMap_id, LinearMap.id_apply]

/-- The range of `kronIdCLM (E := E) Z` is closed in `PiLp 2 fun _ : V ↦ E` for every inner
product space `E` (without requiring finite dimensionality of `E`). -/
theorem isClosed_range_kronIdCLM :
    IsClosed (((kronIdCLM (E := E) Z).range : Set (PiLp 2 fun _ : V ↦ E))) := by
  classical
  let P : (PiLp 2 fun _ : V ↦ E) →L[ℝ] (PiLp 2 fun _ : V ↦ E) :=
    kronIdCLM (Z * laplacianLeftInv Z)
  have hset : ((kronIdCLM (E := E) Z).range : Set (PiLp 2 fun _ : V ↦ E)) =
      ((1 : (PiLp 2 fun _ : V ↦ E) →L[ℝ] (PiLp 2 fun _ : V ↦ E)) - P) ⁻¹' {0} := by
    ext y
    rw [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_preimage, Set.mem_singleton_iff]
    rw [show ((1 : (PiLp 2 fun _ : V ↦ E) →L[ℝ] (PiLp 2 fun _ : V ↦ E)) - P) y = y - P y from rfl,
      sub_eq_zero]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨w, rfl⟩
      dsimp only [P]
      rw [kronIdCLM_apply, kronIdCLM_apply, ← LinearMap.comp_apply, ← kronIdMap_mul,
        Matrix.mul_assoc, hZ.laplacianLeftInv_mul_self, Matrix.mul_one]
    · refine ⟨kronIdCLM (E := E) (laplacianLeftInv Z) y, ?_⟩
      dsimp only [P] at hy
      rw [kronIdCLM_apply, kronIdCLM_apply, ← LinearMap.comp_apply, ← kronIdMap_mul,
        ← kronIdCLM_apply]
      exact hy.symm
  rw [hset]
  exact isClosed_singleton.preimage
    ((1 : (PiLp 2 fun _ : V ↦ E) →L[ℝ] (PiLp 2 fun _ : V ↦ E)) - P).continuous

/-- Explicit Moore–Penrose pseudoinverse of `kronIdCLM (E := E) Z` on any real Hilbert space `E`:
`(kronIdCLM Z)⁺ = kronIdCLM (laplacianLeftInv Z)`. -/
theorem moorePenrose_kronIdCLM [CompleteSpace E] [DecidableEq κ]
    (hclosed : IsClosed (((kronIdCLM (E := E) Z).range : Set (PiLp 2 fun _ : V ↦ E)))) :
    (kronIdCLM (E := E) Z).moorePenrose hclosed = kronIdCLM (laplacianLeftInv Z) := by
  symm
  refine ((kronIdCLM (E := E) Z).eq_moorePenrose_iff_isMoorePenroseInverse hclosed
    (kronIdCLM (laplacianLeftInv Z))).mp ?_
  -- Step 1: verify symmetry of `Z * laplacianLeftInv Z`.
  have hsymm_proj : (Z * laplacianLeftInv Z)ᵀ = Z * laplacianLeftInv Z := by
    have hinv_symm : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hZ.posDef_transpose_mul_self.inv.isHermitian.eq
    rw [laplacianLeftInv_def, transpose_mul, transpose_mul, transpose_transpose, hinv_symm,
      Matrix.mul_assoc]
  -- Step 2: check the four Penrose identities for `kronIdCLM (laplacianLeftInv Z)`.
  refine
    { comp_comp_self := ?_
      comp_comp_self' := ?_
      isSymmetric_comp := ?_
      isSymmetric_comp' := ?_ }
  · simp only [coe_kronIdCLM, ← kronIdMap_mul, hZ.laplacianLeftInv_mul_self, Matrix.mul_one]
  · simp only [coe_kronIdCLM, ← kronIdMap_mul, ← Matrix.mul_assoc, hZ.laplacianLeftInv_mul_self,
      Matrix.one_mul]
  · simp only [coe_kronIdCLM, ← kronIdMap_mul]
    intro x y
    rw [inner_kronIdMap_left, hsymm_proj]
  · simp only [coe_kronIdCLM, ← kronIdMap_mul, hZ.laplacianLeftInv_mul_self, kronIdMap_id]
    exact LinearMap.IsSymmetric.id

/-- For connected `G`, the kernel of `kronIdCLM (E := E) Zᵀ` consists precisely of constant
configurations `∀ i j, x i = x j`. -/
theorem mem_ker_kronIdCLM_transpose_iff (hG : G.Connected) (x : PiLp 2 fun _ : V ↦ E) :
    x ∈ (kronIdCLM (E := E) Zᵀ).ker ↔ ∀ i j : V, x i = x j := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, kronIdCLM_apply]
  refine ⟨fun hx i j ↦ ?_, fun hx ↦ ?_⟩
  · let u : E := x i - x j
    let f : V → ℝ := fun k ↦ ⟪u, x k⟫_ℝ
    have hf : Zᵀ *ᵥ f = 0 := by
      ext m
      have hxm : (kronIdMap (E := E) Zᵀ x) m = 0 := by rw [hx, PiLp.zero_apply]
      calc (Zᵀ *ᵥ f) m = ∑ k, Zᵀ m k * ⟪u, x k⟫_ℝ := rfl
        _ = ⟪u, ∑ k, Zᵀ m k • x k⟫_ℝ := by simp [inner_sum, real_inner_smul_right]
        _ = ⟪u, (kronIdMap (E := E) Zᵀ x) m⟫_ℝ := rfl
        _ = 0 := by rw [hxm, inner_zero_right]
    obtain ⟨c, hc⟩ := (hZ.transpose_mulVec_eq_zero_iff hG f).mp hf
    have hinner : ⟪u, x i - x j⟫_ℝ = 0 := by
      rw [inner_sub_right]
      have hi : f i = c := congrFun hc i
      have hj : f j = c := congrFun hc j
      change f i - f j = 0
      linarith
    have hu : u = 0 := inner_self_eq_zero.mp hinner
    exact sub_eq_zero.mp hu
  · obtain ⟨v₀⟩ := hG.nonempty
    ext m
    rw [kronIdMap_apply, PiLp.zero_apply]
    have hsum : ∑ k : V, Zᵀ m k = 0 := by
      simpa [mulVec, dotProduct] using congrFun hZ.transpose_mulVec_const_one m
    calc ∑ k : V, Zᵀ m k • x k = ∑ k : V, Zᵀ m k • x v₀ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hx k v₀]
      _ = (∑ k : V, Zᵀ m k) • x v₀ := (Finset.sum_smul).symm
      _ = 0 := by rw [hsum, zero_smul]

/-- For connected `G`, the range of `kronIdCLM (E := E) Z` consists precisely of zero-sum vectors
`∑ i, y i = 0`. -/
theorem mem_range_kronIdCLM_iff (hG : G.Connected) (y : PiLp 2 fun _ : V ↦ E) :
    y ∈ (kronIdCLM (E := E) Z).range ↔ ∑ i, y i = 0 := by
  classical
  rw [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    simp only [kronIdCLM_apply, kronIdMap_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcol : ∑ i : V, Z i j = 0 := by
      simpa [mulVec, dotProduct] using congrFun hZ.transpose_mulVec_const_one j
    rw [← Finset.sum_smul, hcol, zero_smul]
  · refine ⟨kronIdCLM (E := E) (laplacianLeftInv Z) y, ?_⟩
    rw [kronIdCLM_apply, kronIdCLM_apply, ← LinearMap.comp_apply, ← kronIdMap_mul,
      hZ.mul_laplacianLeftInv hG]
    ext i
    rw [kronIdMap_apply]
    have hsum_y : ∑ j : V, (Fintype.card V : ℝ)⁻¹ • y j = 0 := by
      rw [← Finset.smul_sum, hy, smul_zero]
    simp only [consensusProjMatrix_apply, sub_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_y, sub_zero]

end KronAPI

end IsLaplacianFactor

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private instance instDecidableRelPathThreeGraphAdj : DecidableRel pathThreeGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def pathThreeIncidence : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then 1 else if i = 1 then -1 else 0)
    else (if i = 1 then 1 else if i = 2 then -1 else 0)

private noncomputable def pathThreeLeftInvExplicit : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun j i ↦
    if j = 0 then (if i = 0 then 2 / 3 else -(1 / 3))
    else (if i = 2 then -(2 / 3) else 1 / 3)

private lemma pathThreeGraph_connected : pathThreeGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : pathThreeGraph.Adj 0 1 := by simp [pathThreeGraph]
  have h12 : pathThreeGraph.Adj 1 2 := by simp [pathThreeGraph]
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl 1
  · exact h12.reachable
  · exact h12.symm.reachable.trans h01.symm.reachable
  · exact h12.symm.reachable
  · exact SimpleGraph.Reachable.refl 2

private lemma pathThreeIncidence_isLaplacianFactor :
    IsLaplacianFactor pathThreeGraph pathThreeIncidence := by
  rw [isLaplacianFactor_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, pathThreeIncidence, pathThreeGraph]
  · intro w₁ w₂ h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp only [Matrix.mulVec, dotProduct, pathThreeIncidence, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Fin.reduceEq, one_mul]
      at h0 h2
    have hw0 : w₁ 0 = w₂ 0 := by linarith
    have hw1 : w₁ 1 = w₂ 1 := by linarith
    ext k
    fin_cases k
    · exact hw0
    · exact hw1

private lemma pathThreeIncidence_laplacianLeftInv :
    laplacianLeftInv pathThreeIncidence = pathThreeLeftInvExplicit := by
  let invGram : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun j k ↦ if j = k then (2 / 3 : ℝ) else 1 / 3
  have hgram : invGram * (pathThreeIncidenceᵀ * pathThreeIncidence) = 1 := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply, Function.swap, invGram, pathThreeIncidence,
        Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_num
  have hinv : (pathThreeIncidenceᵀ * pathThreeIncidence)⁻¹ = invGram :=
    Matrix.inv_eq_left_inv hgram
  rw [laplacianLeftInv_def, hinv]
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.mul_apply, Function.swap, invGram, pathThreeIncidence, pathThreeLeftInvExplicit,
      Fin.sum_univ_two] <;>
    norm_num

/-- Positive witness on the 3-vertex path graph `0 - 1 - 2`: the edge-incidence matrix
`Z₃ : Matrix (Fin 3) (Fin 2) ℝ` is an injective Laplacian factor with explicit left inverse
`[[2/3, -1/3, -1/3], [1/3, 1/3, -2/3]]`. -/
theorem isLaplacianFactor_pathThree_witness :
    let G : SimpleGraph (Fin 3) :=
      { Adj := fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
        symm := ⟨fun _ _ ↦ Or.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ }
    let Z : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then 1 else if i = 1 then -1 else 0)
        else (if i = 1 then 1 else if i = 2 then -1 else 0)
    G.Connected ∧ IsLaplacianFactor G Z ∧
      laplacianLeftInv Z =
        Matrix.of fun (j : Fin 2) (i : Fin 3) ↦
          if j = 0 then (if i = 0 then 2 / 3 else -(1 / 3))
          else (if i = 2 then -(2 / 3) else 1 / 3) :=
  ⟨pathThreeGraph_connected, pathThreeIncidence_isLaplacianFactor,
    pathThreeIncidence_laplacianLeftInv⟩

/-- Hilbert-space Moore–Penrose witness on the 3-vertex path graph `0 - 1 - 2` over any complete
real inner product space `E`: `(kronIdCLM (E := E) Z₃).moorePenrose hclosed` equals the explicit
Kronecker lift of `[[2/3, -1/3, -1/3], [1/3, 1/3, -2/3]]`. -/
theorem moorePenrose_kronIdCLM_pathThree_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    let Z : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then 1 else if i = 1 then -1 else 0)
        else (if i = 1 then 1 else if i = 2 then -1 else 0)
    ∃ (hclosed : IsClosed
        (((kronIdCLM (E := E) Z).range : Set (PiLp 2 fun _ : Fin 3 ↦ E)))),
      (kronIdCLM (E := E) Z).moorePenrose hclosed =
        kronIdCLM (Matrix.of fun (j : Fin 2) (i : Fin 3) ↦
          if j = 0 then (if i = 0 then 2 / 3 else -(1 / 3))
          else (if i = 2 then -(2 / 3) else 1 / 3)) := by
  change ∃ (hclosed : IsClosed (((kronIdCLM (E := E) pathThreeIncidence).range :
      Set (PiLp 2 fun _ : Fin 3 ↦ E)))),
    (kronIdCLM (E := E) pathThreeIncidence).moorePenrose hclosed =
      kronIdCLM pathThreeLeftInvExplicit
  have hclosed : IsClosed (((kronIdCLM (E := E) pathThreeIncidence).range :
      Set (PiLp 2 fun _ : Fin 3 ↦ E))) :=
    pathThreeIncidence_isLaplacianFactor.isClosed_range_kronIdCLM
  refine ⟨hclosed, ?_⟩
  rw [pathThreeIncidence_isLaplacianFactor.moorePenrose_kronIdCLM hclosed,
    pathThreeIncidence_laplacianLeftInv]

/-- Negative witness (a): the disconnected 2-vertex graph `⊥ : SimpleGraph (Fin 2)` admits no
injective Laplacian factor `Z : Matrix (Fin 2) (Fin 1) ℝ`. -/
theorem not_exists_isLaplacianFactor_bot_fin_two :
    ¬ ∃ Z : Matrix (Fin 2) (Fin 1) ℝ, IsLaplacianFactor (⊥ : SimpleGraph (Fin 2)) Z := by
  rintro ⟨Z, hZ⟩
  have hmul : Z * Zᵀ = 0 := hZ.mul_transpose.trans (SimpleGraph.lapMatrix_bot ℝ)
  have h00 : Z 0 0 = 0 := by
    have h := congrFun (congrFun hmul 0) 0
    simp only [Matrix.mul_apply, transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.zero_apply, mul_self_eq_zero] at h
    exact h
  have h10 : Z 1 0 = 0 := by
    have h := congrFun (congrFun hmul 1) 1
    simp only [Matrix.mul_apply, transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.zero_apply, mul_self_eq_zero] at h
    exact h
  have hZ0 : Z = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10]
  have h01 : (0 : Fin 1 → ℝ) = fun _ ↦ 1 := hZ.mulVec_injective (by simp [hZ0])
  have hbad := congrFun h01 0
  norm_num at hbad

/-- Negative witness (b): padding the path-graph incidence matrix `Z₃` with a zero third column
produces a matrix `Z' : Matrix (Fin 3) (Fin 3) ℝ` satisfying `Z' * Z'ᵀ = L` yet failing
`IsLaplacianFactor`. -/
theorem padded_pathThree_not_isLaplacianFactor :
    let G : SimpleGraph (Fin 3) :=
      { Adj := fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
        symm := ⟨fun _ _ ↦ Or.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ }
    let Z' : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then 1 else if i = 1 then -1 else 0)
        else if j = 1 then (if i = 1 then 1 else if i = 2 then -1 else 0)
        else 0
    Z' * Z'ᵀ = G.lapMatrix ℝ ∧ ¬ IsLaplacianFactor G Z' := by
  intro G Z'
  refine ⟨?_, fun hZ' ↦ ?_⟩
  · ext i j
    rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Z', G]
  · have hmul : Z' *ᵥ Pi.single (2 : Fin 3) (1 : ℝ) = Z' *ᵥ 0 := by
      ext i
      fin_cases i <;> simp [Z', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have heq := hZ'.mulVec_injective hmul
    have h2 := congrFun heq 2
    simp at h2

end Witnesses

end Matrix
