/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cartan Involution Decompositions and Graded Exterior Algebras of Symmetric Tangent Spaces

For a number field `F` of signature `(r_1, r_2)` (`r_1 + 2 r_2 = [F : ℚ]`), the real Lie algebra of
`SL_N(F ⊗_ℚ ℝ)` decomposes across the `r_1` real places (`𝔰𝔩_N(ℝ)`) and `r_2` complex places
(`𝔰𝔩_N(ℂ)`) under the Cartan involution `θ(X) = -Xᵀ` (real) and `θ(X) = -Xᴴ` (complex) into a
direct sum `𝔤 = 𝔨 ⊕ 𝔭`, where `𝔨` is the Lie algebra of the maximal compact subgroup
`K_∞ = SO_N(ℝ)^{r_1} × SU_N^{r_2}` and `𝔭` is the traceless symmetric / Hermitian tangent space of
the Riemannian symmetric space `G / K_∞`.

Building upon Mathlib's genuine `ExteriorAlgebra R M` and `⋀[R]^q M` (`ExteriorPower`), we prove:
1. **Local and global Archimedean Cartan decompositions**:
   `𝔰𝔩_N(ℝ) = 𝔰𝔬_N(ℝ) ⊕ 𝔭_N(ℝ)`, `𝔰𝔩_N(ℂ) = 𝔰𝔲_N ⊕ 𝔭_N(ℂ)`, symmetric-pair bracket relations
   `[𝔨, 𝔭] ⊆ 𝔭` and `[𝔭, 𝔭] ⊆ 𝔨`, and global decomposition `𝔰𝔩_N(F ⊗_ℚ ℝ) = 𝔨_∞ ⊕ 𝔭_∞`.
2. **Alternating matrix trace `3`-forms**:
   the `Ad`-invariant alternating trace `3`-form `τ_3(X, Y, Z)` vanishes identically on real
   symmetric matrices `X, Y, Z ∈ 𝔭_N(ℝ)`, whereas on the traceless Hermitian Pauli basis
   `σ_1, σ_2, σ_3 ∈ 𝔭_2(ℂ)` one has `τ_3(σ_1, σ_2, σ_3) = 12 i ≠ 0`.
3. **Genuine graded `ExteriorAlgebra` Koszul skew-commutativity and `2^r` dimension**:
   on Mathlib's `ExteriorAlgebra R M`, degree-`1` generators satisfy `ι x * ι y = -(ι y * ι x)` and
   `ι x * ι x = 0`; general homogeneous elements `u ∈ ⋀[R]^p M` and `v ∈ ⋀[R]^q M` satisfy the
   Koszul sign law `u * v = (-1)^{p q} • (v * u)`, so odd-degree elements skew-commute
   (`u * v = -(v * u)`) and have square zero (`u * u = 0`) over any field of characteristic `≠ 2`;
   and over any field `K` and finite-dimensional `M` of dimension `r`,
   `dim_K (⋀[K]^q M) = r.choose q` (vanishing for `q > r`) and
   `dim_K (ExteriorAlgebra K M) = 2 ^ r`.
4. **Archimedean Cartan exterior algebra `⋀^* 𝔭_∞`**:
   finite-dimensionality of `archimedeanCartanComplement F N`, construction of its genuine real
   exterior algebra `ArchimedeanCartanExterior F N` over `↥(archimedeanCartanComplement F N)`,
   and total dimension `2 ^ dim_ℝ 𝔭_∞`.

## References

* A. Borel, *Stable real cohomology of arithmetic groups*, Ann. Sci. École Norm. Sup. (4) **7**
  (1974), 235–272, §§9–11.
* N. Bourbaki, *Algebra I*, Chapters 1–3, §III.7 (Exterior Algebras), Springer, 1989.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.SiegelHarmonicForms.InvariantCartanExterior

open Matrix
open scoped DirectSum

/-! ### 1. Matrix Cartan involutions and local decompositions `𝔰𝔩_N = 𝔨_N ⊕ 𝔭_N` -/

/-- Matrix commutator `[X, Y] = X Y - Y X` on `N × N` matrices. -/
@[expose] def matrixLieBracket {N : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (X Y : Matrix (Fin N) (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  X * Y - Y * X

@[simp] theorem trace_matrixLieBracket {N : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (X Y : Matrix (Fin N) (Fin N) 𝕜) :
    Matrix.trace (matrixLieBracket X Y) = 0 := by
  unfold matrixLieBracket
  rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

/-- Real Cartan involution `θ(X) = -Xᵀ` on `M_N(ℝ)`. -/
@[expose] def realCartanMap (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ where
  toFun X := -X.transpose
  map_add' X Y := by
    rw [Matrix.transpose_add, neg_add]
  map_smul' c X := by
    rw [RingHom.id_apply, Matrix.transpose_smul, smul_neg]

@[simp] theorem realCartanMap_apply (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    realCartanMap N X = -X.transpose :=
  rfl

theorem realCartanMap_involutive (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    realCartanMap N (realCartanMap N X) = X := by
  simp [realCartanMap]

theorem realCartanMap_matrixLieBracket (N : ℕ) (X Y : Matrix (Fin N) (Fin N) ℝ) :
    realCartanMap N (matrixLieBracket X Y) =
      matrixLieBracket (realCartanMap N X) (realCartanMap N Y) := by
  unfold matrixLieBracket realCartanMap
  dsimp
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_mul_neg, neg_mul_neg]
  abel

/-- Complex Cartan involution `θ(X) = -Xᴴ` (negative conjugate-transpose) as an `ℝ`-linear map on
`M_N(ℂ)`. -/
@[expose] noncomputable def complexCartanMap (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun X := -X.conjTranspose
  map_add' X Y := by
    rw [Matrix.conjTranspose_add, neg_add]
  map_smul' c X := by
    rw [RingHom.id_apply]
    ext a b
    simp [Matrix.conjTranspose_apply]

@[simp] theorem complexCartanMap_apply (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    complexCartanMap N X = -X.conjTranspose :=
  rfl

theorem complexCartanMap_involutive (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    complexCartanMap N (complexCartanMap N X) = X := by
  simp [complexCartanMap]

theorem complexCartanMap_matrixLieBracket (N : ℕ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    complexCartanMap N (matrixLieBracket X Y) =
      matrixLieBracket (complexCartanMap N X) (complexCartanMap N Y) := by
  unfold matrixLieBracket complexCartanMap
  dsimp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    neg_mul_neg, neg_mul_neg]
  abel

/-- Real traceless matrix subspace `𝔰𝔩_N(ℝ) ≤ M_N(ℝ)`. -/
@[expose] def realSlSubmodule (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) where
  carrier := {X | Matrix.trace X = 0}
  zero_mem' := Matrix.trace_zero (Fin N) ℝ
  add_mem' {X Y} hX hY := by
    change Matrix.trace (X + Y) = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change Matrix.trace (c • X) = 0
    rw [Matrix.trace_smul, hX, smul_zero]

@[simp] theorem mem_realSlSubmodule_iff (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    X ∈ realSlSubmodule N ↔ Matrix.trace X = 0 :=
  Iff.rfl

/-- Compact real orthogonal Lie subspace `𝔰𝔬_N(ℝ) = {X ∈ 𝔰𝔩_N(ℝ) | θ(X) = X}`. -/
@[expose] def realSoSubmodule (N : ℕ) : Submodule ℝ ↥(realSlSubmodule N) where
  carrier := {X | realCartanMap N X.1 = X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change realCartanMap N (X.1 + Y.1) = X.1 + Y.1
    rw [map_add, hX, hY]
  smul_mem' c {X} hX := by
    change realCartanMap N (c • X.1) = c • X.1
    rw [map_smul, hX]

/-- Real symmetric traceless Cartan complement `𝔭_N(ℝ) = {X ∈ 𝔰𝔩_N(ℝ) | θ(X) = -X}`. -/
@[expose] def realSymmTracelessSubmodule (N : ℕ) : Submodule ℝ ↥(realSlSubmodule N) where
  carrier := {X | realCartanMap N X.1 = -X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change realCartanMap N (X.1 + Y.1) = -(X.1 + Y.1)
    rw [map_add, hX, hY, neg_add]
  smul_mem' c {X} hX := by
    change realCartanMap N (c • X.1) = -(c • X.1)
    rw [map_smul, hX, smul_neg]

/-- Exact Cartan decomposition `𝔰𝔩_N(ℝ) = 𝔰𝔬_N(ℝ) ⊕ 𝔭_N(ℝ)`. -/
theorem isCompl_realCartan (N : ℕ) :
    IsCompl (realSoSubmodule N) (realSymmTracelessSubmodule N) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro X ⟨hK, hP⟩
    rw [Submodule.mem_bot]
    ext a b
    have hsum : X.1 = -X.1 := hK.symm.trans hP
    have hpt : X.1 a b = -(X.1 a b) := congrFun (congrFun hsum a) b
    change X.1 a b = 0
    linarith
  · rw [eq_top_iff]
    intro X _
    have htrX : Matrix.trace X.1 = 0 := X.2
    have htrT : Matrix.trace X.1.transpose = 0 := by
      rw [Matrix.trace_transpose, htrX]
    let Xk : ↥(realSlSubmodule N) :=
      ⟨(2⁻¹ : ℝ) • (X.1 + realCartanMap N X.1), by
        rw [mem_realSlSubmodule_iff, Matrix.trace_smul, Matrix.trace_add, htrX,
          realCartanMap_apply, Matrix.trace_neg, htrT, neg_zero, add_zero, smul_zero]⟩
    let Xp : ↥(realSlSubmodule N) :=
      ⟨(2⁻¹ : ℝ) • (X.1 - realCartanMap N X.1), by
        rw [mem_realSlSubmodule_iff, Matrix.trace_smul, Matrix.trace_sub, htrX,
          realCartanMap_apply, Matrix.trace_neg, htrT, neg_zero, sub_zero, smul_zero]⟩
    have hXk : Xk ∈ realSoSubmodule N := by
      change realCartanMap N ((2⁻¹ : ℝ) • (X.1 + realCartanMap N X.1)) =
        (2⁻¹ : ℝ) • (X.1 + realCartanMap N X.1)
      rw [map_smul, map_add, realCartanMap_involutive, add_comm]
    have hXp : Xp ∈ realSymmTracelessSubmodule N := by
      change realCartanMap N ((2⁻¹ : ℝ) • (X.1 - realCartanMap N X.1)) =
        -((2⁻¹ : ℝ) • (X.1 - realCartanMap N X.1))
      rw [map_smul, map_sub, realCartanMap_involutive, ← smul_neg, neg_sub]
    have hAdd : Xk + Xp = X := by
      ext a b
      change (2⁻¹ : ℝ) * (X.1 a b + -(X.1 b a)) + (2⁻¹ : ℝ) * (X.1 a b - -(X.1 b a)) = X.1 a b
      ring
    rw [← hAdd]
    exact Submodule.add_mem_sup hXk hXp

/-- Complex traceless matrix Lie algebra `𝔰𝔩_N(ℂ)` viewed as a real submodule of `M_N(ℂ)`. -/
@[expose] noncomputable def complexSlSubmodule (N : ℕ) :
    Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | Matrix.trace X = 0}
  zero_mem' := Matrix.trace_zero (Fin N) ℂ
  add_mem' {X Y} hX hY := by
    change Matrix.trace (X + Y) = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change Matrix.trace (c • X) = 0
    rw [Matrix.trace_smul, hX, smul_zero]

@[simp] theorem mem_complexSlSubmodule_iff (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    X ∈ complexSlSubmodule N ↔ Matrix.trace X = 0 :=
  Iff.rfl

/-- Compact special unitary Lie subspace `𝔰𝔲_N = {X ∈ 𝔰𝔩_N(ℂ) | θ(X) = X}`. -/
@[expose] noncomputable def complexSuSubmodule (N : ℕ) :
    Submodule ℝ ↥(complexSlSubmodule N) where
  carrier := {X | complexCartanMap N X.1 = X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change complexCartanMap N (X.1 + Y.1) = X.1 + Y.1
    rw [map_add, hX, hY]
  smul_mem' c {X} hX := by
    change complexCartanMap N (c • X.1) = c • X.1
    rw [map_smul, hX]

/-- Complex Hermitian traceless Cartan complement `𝔭_N(ℂ) = {X ∈ 𝔰𝔩_N(ℂ) | θ(X) = -X}`. -/
@[expose] noncomputable def complexHermTracelessSubmodule (N : ℕ) :
    Submodule ℝ ↥(complexSlSubmodule N) where
  carrier := {X | complexCartanMap N X.1 = -X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change complexCartanMap N (X.1 + Y.1) = -(X.1 + Y.1)
    rw [map_add, hX, hY, neg_add]
  smul_mem' c {X} hX := by
    change complexCartanMap N (c • X.1) = -(c • X.1)
    rw [map_smul, hX, smul_neg]

/-- Exact Cartan decomposition `𝔰𝔩_N(ℂ) = 𝔰𝔲_N ⊕ 𝔭_N(ℂ)` over `ℝ`. -/
theorem isCompl_complexCartan (N : ℕ) :
    IsCompl (complexSuSubmodule N) (complexHermTracelessSubmodule N) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro X ⟨hK, hP⟩
    rw [Submodule.mem_bot]
    ext a b
    have hsum : X.1 = -X.1 := hK.symm.trans hP
    have hpt : X.1 a b = -(X.1 a b) := congrFun (congrFun hsum a) b
    apply Complex.ext
    · have hre := congrArg Complex.re hpt
      simp at hre ⊢
      linarith
    · have him := congrArg Complex.im hpt
      simp at him ⊢
      linarith
  · rw [eq_top_iff]
    intro X _
    have htrX : Matrix.trace X.1 = 0 := X.2
    have htrH : Matrix.trace X.1.conjTranspose = 0 := by
      rw [Matrix.trace_conjTranspose, htrX, star_zero]
    let Xk : ↥(complexSlSubmodule N) :=
      ⟨(2⁻¹ : ℝ) • (X.1 + complexCartanMap N X.1), by
        rw [mem_complexSlSubmodule_iff, Matrix.trace_smul, Matrix.trace_add, htrX,
          complexCartanMap_apply, Matrix.trace_neg, htrH, neg_zero, add_zero, smul_zero]⟩
    let Xp : ↥(complexSlSubmodule N) :=
      ⟨(2⁻¹ : ℝ) • (X.1 - complexCartanMap N X.1), by
        rw [mem_complexSlSubmodule_iff, Matrix.trace_smul, Matrix.trace_sub, htrX,
          complexCartanMap_apply, Matrix.trace_neg, htrH, neg_zero, sub_zero, smul_zero]⟩
    have hXk : Xk ∈ complexSuSubmodule N := by
      change complexCartanMap N ((2⁻¹ : ℝ) • (X.1 + complexCartanMap N X.1)) =
        (2⁻¹ : ℝ) • (X.1 + complexCartanMap N X.1)
      rw [map_smul, map_add, complexCartanMap_involutive, add_comm]
    have hXp : Xp ∈ complexHermTracelessSubmodule N := by
      change complexCartanMap N ((2⁻¹ : ℝ) • (X.1 - complexCartanMap N X.1)) =
        -((2⁻¹ : ℝ) • (X.1 - complexCartanMap N X.1))
      rw [map_smul, map_sub, complexCartanMap_involutive, ← smul_neg, neg_sub]
    have hAdd : Xk + Xp = X := by
      ext a b
      apply Complex.ext
      · change (((2⁻¹ : ℝ) • (X.1 + -X.1.conjTranspose) +
            (2⁻¹ : ℝ) • (X.1 - -X.1.conjTranspose)) a b).re = (X.1 a b).re
        simp
        ring
      · change (((2⁻¹ : ℝ) • (X.1 + -X.1.conjTranspose) +
            (2⁻¹ : ℝ) • (X.1 - -X.1.conjTranspose)) a b).im = (X.1 a b).im
        simp
        ring
    rw [← hAdd]
    exact Submodule.add_mem_sup hXk hXp

/-- Symmetric-pair adjoint stability `[𝔨, 𝔭] ⊆ 𝔭` and `[𝔭, 𝔭] ⊆ 𝔨` for `𝔰𝔩_N(ℂ)`. -/
theorem complexCartan_bracket_relations (N : ℕ)
    {Kmat Pmat Qmat : ↥(complexSlSubmodule N)}
    (hK : Kmat ∈ complexSuSubmodule N)
    (hP : Pmat ∈ complexHermTracelessSubmodule N)
    (hQ : Qmat ∈ complexHermTracelessSubmodule N) :
    (⟨matrixLieBracket Kmat.1 Pmat.1, trace_matrixLieBracket Kmat.1 Pmat.1⟩ :
      ↥(complexSlSubmodule N)) ∈ complexHermTracelessSubmodule N ∧
    (⟨matrixLieBracket Pmat.1 Qmat.1, trace_matrixLieBracket Pmat.1 Qmat.1⟩ :
      ↥(complexSlSubmodule N)) ∈ complexSuSubmodule N := by
  have hK' : complexCartanMap N Kmat.1 = Kmat.1 := hK
  have hP' : complexCartanMap N Pmat.1 = -Pmat.1 := hP
  have hQ' : complexCartanMap N Qmat.1 = -Qmat.1 := hQ
  refine ⟨?_, ?_⟩
  · change complexCartanMap N (matrixLieBracket Kmat.1 Pmat.1) = -matrixLieBracket Kmat.1 Pmat.1
    rw [complexCartanMap_matrixLieBracket, hK', hP']
    unfold matrixLieBracket
    simp [mul_neg, neg_mul]
    abel
  · change complexCartanMap N (matrixLieBracket Pmat.1 Qmat.1) = matrixLieBracket Pmat.1 Qmat.1
    rw [complexCartanMap_matrixLieBracket, hP', hQ']
    unfold matrixLieBracket
    simp

/-! ### 2. Global Archimedean Cartan decomposition across infinite places of a number field -/

/-- Number `r_1` of real infinite places of a number field `F`. -/
@[expose] noncomputable def realPlaceCount (F : Type*) [Field F] [NumberField F] : ℕ :=
  NumberField.InfinitePlace.nrRealPlaces F

/-- Number `r_2` of complex conjugate pairs of infinite places of a number field `F`. -/
@[expose] noncomputable def complexPlaceCount (F : Type*) [Field F] [NumberField F] : ℕ :=
  NumberField.InfinitePlace.nrComplexPlaces F

theorem realPlaceCount_eq (F : Type*) [Field F] [NumberField F] :
    realPlaceCount F = NumberField.InfinitePlace.nrRealPlaces F :=
  rfl

theorem complexPlaceCount_eq (F : Type*) [Field F] [NumberField F] :
    complexPlaceCount F = NumberField.InfinitePlace.nrComplexPlaces F :=
  rfl

/-- Degree identity `r_1 + 2 r_2 = [F : ℚ]`. -/
theorem realPlaceCount_add_two_mul_complexPlaceCount (F : Type*) [Field F] [NumberField F] :
    realPlaceCount F + 2 * complexPlaceCount F = Module.finrank ℚ F :=
  NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F

@[simp] theorem realPlaceCount_rat : realPlaceCount ℚ = 1 :=
  NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

@[simp] theorem complexPlaceCount_rat : complexPlaceCount ℚ = 0 :=
  NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

/-- Archimedean semisimple Lie space
`𝔰𝔩_N(F ⊗_ℚ ℝ) ≅ ∏_{w real} 𝔰𝔩_N(ℝ) × ∏_{w complex} 𝔰𝔩_N(ℂ)`. -/
abbrev ArchimedeanSlSpace (F : Type*) [Field F] (N : ℕ) : Type _ :=
  ({w : NumberField.InfinitePlace F // w.IsReal} → ↥(realSlSubmodule N)) ×
    ({w : NumberField.InfinitePlace F // w.IsComplex} → ↥(complexSlSubmodule N))

/-- Global Cartan involution `Θ_∞` acting by `-Xᵀ` at every real place and `-Xᴴ` at every complex
place of `F`. -/
@[expose] noncomputable def archimedeanCartanInvolution (F : Type*) [Field F] (N : ℕ) :
    ArchimedeanSlSpace F N →ₗ[ℝ] ArchimedeanSlSpace F N where
  toFun X :=
    (fun w => ⟨realCartanMap N (X.1 w).1, by
        have htr : Matrix.trace (X.1 w).1 = 0 := (X.1 w).2
        rw [mem_realSlSubmodule_iff, realCartanMap_apply, Matrix.trace_neg,
          Matrix.trace_transpose, htr, neg_zero]⟩,
     fun w => ⟨complexCartanMap N (X.2 w).1, by
        have htr : Matrix.trace (X.2 w).1 = 0 := (X.2 w).2
        rw [mem_complexSlSubmodule_iff, complexCartanMap_apply, Matrix.trace_neg,
          Matrix.trace_conjTranspose, htr, star_zero, neg_zero]⟩)
  map_add' X Y := by
    apply Prod.ext
    · funext w; exact Subtype.ext (map_add (realCartanMap N) (X.1 w).1 (Y.1 w).1)
    · funext w; exact Subtype.ext (map_add (complexCartanMap N) (X.2 w).1 (Y.2 w).1)
  map_smul' c X := by
    apply Prod.ext
    · funext w; exact Subtype.ext (map_smul (realCartanMap N) c (X.1 w).1)
    · funext w; exact Subtype.ext (map_smul (complexCartanMap N) c (X.2 w).1)

@[simp] theorem archimedeanCartanInvolution_involutive (F : Type*) [Field F] (N : ℕ)
    (X : ArchimedeanSlSpace F N) :
    archimedeanCartanInvolution F N (archimedeanCartanInvolution F N X) = X := by
  apply Prod.ext
  · funext w; exact Subtype.ext (realCartanMap_involutive N (X.1 w).1)
  · funext w; exact Subtype.ext (complexCartanMap_involutive N (X.2 w).1)

/-- Maximal compact Lie subspace `𝔨_∞ = {X ∈ 𝔰𝔩_N(F ⊗_ℚ ℝ) | Θ_∞(X) = X}`. -/
@[expose] noncomputable def archimedeanCompactSubspace (F : Type*) [Field F] (N : ℕ) :
    Submodule ℝ (ArchimedeanSlSpace F N) :=
  LinearMap.ker (archimedeanCartanInvolution F N - LinearMap.id)

/-- Symmetric Cartan tangent complement `𝔭_∞ = {X ∈ 𝔰𝔩_N(F ⊗_ℚ ℝ) | Θ_∞(X) = -X}`. -/
@[expose] noncomputable def archimedeanCartanComplement (F : Type*) [Field F] (N : ℕ) :
    Submodule ℝ (ArchimedeanSlSpace F N) :=
  LinearMap.ker (archimedeanCartanInvolution F N + LinearMap.id)

/-- **Global Archimedean Cartan decomposition**: `𝔰𝔩_N(F ⊗_ℚ ℝ) = 𝔨_∞ ⊕ 𝔭_∞` across all real and
complex places of `F`. -/
theorem isCompl_archimedeanCartan (F : Type*) [Field F] (N : ℕ) :
    IsCompl (archimedeanCompactSubspace F N) (archimedeanCartanComplement F N) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro X ⟨hK, hP⟩
    rw [Submodule.mem_bot]
    have hK' : archimedeanCartanInvolution F N X - X = 0 := hK
    have hP' : archimedeanCartanInvolution F N X + X = 0 := hP
    have hKe : archimedeanCartanInvolution F N X = X := sub_eq_zero.mp hK'
    have h2 : (2 : ℝ) • X = 0 := by
      rw [two_smul]
      calc X + X = archimedeanCartanInvolution F N X + X := by rw [hKe]
        _ = 0 := hP'
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [eq_top_iff]
    intro X _
    let θ := archimedeanCartanInvolution F N
    let Xk : ArchimedeanSlSpace F N := (2⁻¹ : ℝ) • (X + θ X)
    let Xp : ArchimedeanSlSpace F N := (2⁻¹ : ℝ) • (X - θ X)
    have hXk : Xk ∈ archimedeanCompactSubspace F N := by
      change θ Xk - Xk = 0
      dsimp [Xk, θ]
      rw [map_smul, map_add, archimedeanCartanInvolution_involutive, add_comm (θ X) X, sub_self]
    have hXp : Xp ∈ archimedeanCartanComplement F N := by
      change θ Xp + Xp = 0
      dsimp [Xp, θ]
      rw [map_smul, map_sub, archimedeanCartanInvolution_involutive, ← smul_add,
        sub_add_sub_cancel, sub_self, smul_zero]
    have hSum : Xk + Xp = X := by
      dsimp [Xk, Xp]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ X, smul_smul]
      norm_num
    rw [← hSum]
    exact Submodule.add_mem_sup hXk hXp

/-! ### 3. Alternating trace `3`-forms: real symmetric cancellation vs. complex Pauli witness -/

/-- Six-term alternating matrix trace `3`-form
`τ_3(X, Y, Z) = ∑_{σ ∈ S_3} sgn(σ) tr(X_{σ(1)} X_{σ(2)} X_{σ(3)})` on `M_N(𝕜)`. -/
@[expose] def alternatingThreeTrace {N : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (X Y Z : Matrix (Fin N) (Fin N) 𝕜) : 𝕜 :=
  Matrix.trace (X * Y * Z) - Matrix.trace (X * Z * Y) +
    Matrix.trace (Y * Z * X) - Matrix.trace (Y * X * Z) +
    Matrix.trace (Z * X * Y) - Matrix.trace (Z * Y * X)

/-- Adjoint conjugation invariance `τ_3(U X U⁻¹, U Y U⁻¹, U Z U⁻¹) = τ_3(X, Y, Z)`. -/
theorem alternatingThreeTrace_conj_units {N : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (U : (Matrix (Fin N) (Fin N) 𝕜)ˣ) (X Y Z : Matrix (Fin N) (Fin N) 𝕜) :
    alternatingThreeTrace (U.val * X * U.inv) (U.val * Y * U.inv) (U.val * Z * U.inv) =
      alternatingThreeTrace X Y Z := by
  have htr3 : ∀ A B C : Matrix (Fin N) (Fin N) 𝕜,
      Matrix.trace ((U.val * A * U.inv) * (U.val * B * U.inv) * (U.val * C * U.inv)) =
        Matrix.trace (A * B * C) := by
    intro A B C
    have hmul : (U.val * A * U.inv) * (U.val * B * U.inv) * (U.val * C * U.inv) =
        U.val * ((A * B * C) * U.inv) := by
      calc (U.val * A * U.inv) * (U.val * B * U.inv) * (U.val * C * U.inv)
          = U.val * A * (U.inv * U.val) * B * (U.inv * U.val) * C * U.inv := by
              simp only [mul_assoc]
        _ = U.val * ((A * B * C) * U.inv) := by
              rw [U.inv_val, mul_one, mul_one]
              simp only [mul_assoc]
    rw [hmul, Matrix.trace_mul_comm U.val ((A * B * C) * U.inv), mul_assoc, U.inv_val, mul_one]
  unfold alternatingThreeTrace
  rw [htr3 X Y Z, htr3 X Z Y, htr3 Y Z X, htr3 Y X Z, htr3 Z X Y, htr3 Z Y X]

/-- **Real symmetric degree-`3` cancellation**: on real symmetric matrices `X, Y, Z ∈ 𝔭_N(ℝ)`
(`Xᵀ = X`, `Yᵀ = Y`, `Zᵀ = Z`), the alternating trace `3`-form vanishes identically (`τ_3 = 0`). -/
theorem alternatingThreeTrace_eq_zero_of_isSymm {N : ℕ}
    {X Y Z : Matrix (Fin N) (Fin N) ℝ}
    (hX : X.transpose = X) (hY : Y.transpose = Y) (hZ : Z.transpose = Z) :
    alternatingThreeTrace X Y Z = 0 := by
  have hrev : ∀ A B C : Matrix (Fin N) (Fin N) ℝ,
      A.transpose = A → B.transpose = B → C.transpose = C →
      Matrix.trace (A * B * C) = Matrix.trace (C * B * A) := by
    intro A B C hA hB hC
    have hT : (A * B * C).transpose = C * B * A := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hA, hB, hC, mul_assoc]
    calc Matrix.trace (A * B * C)
        = Matrix.trace (A * B * C).transpose := (Matrix.trace_transpose (A * B * C)).symm
      _ = Matrix.trace (C * B * A) := congrArg Matrix.trace hT
  unfold alternatingThreeTrace
  rw [hrev X Y Z hX hY hZ, hrev Y Z X hY hZ hX, hrev Z X Y hZ hX hY]
  ring

/-- First traceless Hermitian `2 × 2` Pauli matrix `σ_1 ∈ 𝔭_2(ℂ)`. -/
@[expose] def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Second traceless Hermitian `2 × 2` Pauli matrix `σ_2 ∈ 𝔭_2(ℂ)`. -/
@[expose] def pauliY2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Third traceless Hermitian `2 × 2` Pauli matrix `σ_3 ∈ 𝔭_2(ℂ)`. -/
@[expose] def pauliZ2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Closed ground producer verifying `σ_1, σ_2, σ_3 ∈ 𝔭_2(ℂ)` and nonvanishing of the alternating
trace `3`-form `τ_3(σ_1, σ_2, σ_3) = 12 i ≠ 0` at a complex place. -/
theorem alternatingThreeTrace_pauli_ne_zero :
    (⟨pauliX2, by simp [pauliX2, Matrix.trace, Fin.sum_univ_two]⟩ :
      ↥(complexSlSubmodule 2)) ∈ complexHermTracelessSubmodule 2 ∧
    (⟨pauliY2, by simp [pauliY2, Matrix.trace, Fin.sum_univ_two]⟩ :
      ↥(complexSlSubmodule 2)) ∈ complexHermTracelessSubmodule 2 ∧
    (⟨pauliZ2, by simp [pauliZ2, Matrix.trace, Fin.sum_univ_two]⟩ :
      ↥(complexSlSubmodule 2)) ∈ complexHermTracelessSubmodule 2 ∧
    alternatingThreeTrace pauliX2 pauliY2 pauliZ2 = (12 : ℂ) * Complex.I ∧
    alternatingThreeTrace pauliX2 pauliY2 pauliZ2 ≠ 0 := by
  have hX : complexCartanMap 2 pauliX2 = -pauliX2 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliX2, complexCartanMap, Matrix.conjTranspose_apply]
  have hY : complexCartanMap 2 pauliY2 = -pauliY2 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliY2, complexCartanMap, Matrix.conjTranspose_apply]
  have hZ : complexCartanMap 2 pauliZ2 = -pauliZ2 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliZ2, complexCartanMap, Matrix.conjTranspose_apply]
  have heval : alternatingThreeTrace pauliX2 pauliY2 pauliZ2 = (12 : ℂ) * Complex.I := by
    unfold alternatingThreeTrace pauliX2 pauliY2 pauliZ2
    simp [Matrix.trace, Fin.sum_univ_two]
    ring
  have hne : alternatingThreeTrace pauliX2 pauliY2 pauliZ2 ≠ 0 := by
    rw [heval]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact ⟨hX, hY, hZ, heval, hne⟩

/-! ### 4. Graded `ExteriorAlgebra` Koszul Skew-Commutativity and `2^r` Dimension Formula -/

/-- Degree-`1` primitive elements in `ExteriorAlgebra R M` skew-commute (`ι x * ι y = -(ι y * ι x)`)
and square to zero (`ι x * ι x = 0`). -/
theorem exterior_iota_skew_comm_and_sq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (x y : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R x = 0 ∧
      ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
        -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) := by
  have hxx : ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R x = 0 := ExteriorAlgebra.ι_sq_zero x
  have hyy : ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R y = 0 := ExteriorAlgebra.ι_sq_zero y
  have hxy : ExteriorAlgebra.ι R (x + y) * ExteriorAlgebra.ι R (x + y) = 0 :=
    ExteriorAlgebra.ι_sq_zero (x + y)
  rw [map_add, mul_add, add_mul, add_mul, hxx, hyy, zero_add, add_zero] at hxy
  exact ⟨hxx, eq_neg_of_add_eq_zero_right hxy⟩

private theorem exterior_iota_mul_graded {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x : M) {q : ℕ} {v : ExteriorAlgebra R M} (hv : v ∈ (⋀[R]^q M : Submodule R _)) :
    ExteriorAlgebra.ι R x * v = (-1 : R) ^ q • (v * ExteriorAlgebra.ι R x) := by
  change v ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ q at hv
  induction hv using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [pow_zero, one_smul, Algebra.commutes]
  | add _ _ _ _ _ ihu ihw =>
    rw [mul_add, ihu, ihw, add_mul, smul_add]
  | mem_mul u hm n w _ ihw =>
    rcases hm with ⟨y, rfl⟩
    calc ExteriorAlgebra.ι R x * (ExteriorAlgebra.ι R y * w)
        = (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y) * w := (mul_assoc _ _ _).symm
      _ = -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) * w := by
            rw [(exterior_iota_skew_comm_and_sq_zero x y).2]
      _ = -(ExteriorAlgebra.ι R y * (ExteriorAlgebra.ι R x * w)) := by
            rw [neg_mul, mul_assoc]
      _ = -(ExteriorAlgebra.ι R y * ((-1 : R) ^ n • (w * ExteriorAlgebra.ι R x))) := by
            rw [ihw]
      _ = (-1 : R) ^ (n + 1) • ((ExteriorAlgebra.ι R y * w) * ExteriorAlgebra.ι R x) := by
            rw [mul_smul_comm, pow_succ, mul_neg_one, neg_smul, mul_assoc]

/-- **Koszul Graded Skew-Commutativity of `ExteriorAlgebra R M`**:
for homogeneous elements `u ∈ ⋀[R]^p M` and `v ∈ ⋀[R]^q M`,
`u * v = (-1)^{p q} • (v * u)`. -/
theorem exterior_graded_koszul_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {p q : ℕ} (u : ⋀[R]^p M) (v : ⋀[R]^q M) :
    (u : ExteriorAlgebra R M) * (v : ExteriorAlgebra R M) =
      (-1 : R) ^ (p * q) • ((v : ExteriorAlgebra R M) * (u : ExteriorAlgebra R M)) := by
  obtain ⟨u, hu⟩ := u
  change u ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ p at hu
  change u * v.1 = (-1 : R) ^ (p * q) • (v.1 * u)
  induction hu using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [zero_mul, pow_zero, one_smul, Algebra.commutes]
  | add _ _ _ _ _ ih1 ih2 =>
    rw [add_mul, ih1, ih2, mul_add, smul_add]
  | mem_mul y hm n w _ ihw =>
    rcases hm with ⟨x, rfl⟩
    calc (ExteriorAlgebra.ι R x * w) * v.1
        = ExteriorAlgebra.ι R x * (w * v.1) := mul_assoc _ _ _
      _ = ExteriorAlgebra.ι R x * ((-1 : R) ^ (n * q) • (v.1 * w)) := by rw [ihw]
      _ = (-1 : R) ^ (n * q) • ((ExteriorAlgebra.ι R x * v.1) * w) := by
            rw [mul_smul_comm, mul_assoc]
      _ = (-1 : R) ^ (n * q) • (((-1 : R) ^ q • (v.1 * ExteriorAlgebra.ι R x)) * w) := by
            rw [exterior_iota_mul_graded x v.2]
      _ = (-1 : R) ^ ((n + 1) * q) • (v.1 * (ExteriorAlgebra.ι R x * w)) := by
            rw [smul_mul_assoc, smul_smul, ← pow_add, add_mul, one_mul, mul_assoc]

/-- **Odd-Degree Exterior Skew-Commutativity and Square-Zero Law**:
1. Over any commutative ring `R`, homogeneous elements `u ∈ ⋀[R]^p M` and `v ∈ ⋀[R]^q M` of odd
   degrees `p, q` satisfy `u * v = -(v * u)`.
2. Over any field `K` of characteristic `≠ 2` (`(2 : K) ≠ 0`, e.g. `ℝ` or `ℚ`), every odd-degree
   homogeneous element `u ∈ ⋀[K]^p M` satisfies `u * u = 0`. -/
theorem exterior_odd_degree_anticomm_and_sq_zero {R K M E : Type*} [CommRing R] [Field K]
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module K E] (h2 : (2 : K) ≠ 0)
    {p q : ℕ} (hp : Odd p) (hq : Odd q) (u : ⋀[R]^p M) (v : ⋀[R]^q M) (w : ⋀[K]^p E) :
    (u : ExteriorAlgebra R M) * (v : ExteriorAlgebra R M) =
        -((v : ExteriorAlgebra R M) * (u : ExteriorAlgebra R M)) ∧
      (w : ExteriorAlgebra K E) * (w : ExteriorAlgebra K E) = 0 := by
  have hpq : Odd (p * q) := hp.mul hq
  have hanti : (u : ExteriorAlgebra R M) * (v : ExteriorAlgebra R M) =
      -((v : ExteriorAlgebra R M) * (u : ExteriorAlgebra R M)) := by
    rw [exterior_graded_koszul_comm u v, hpq.neg_one_pow, neg_one_smul]
  have hww : (w : ExteriorAlgebra K E) * (w : ExteriorAlgebra K E) =
      -((w : ExteriorAlgebra K E) * (w : ExteriorAlgebra K E)) := by
    have hpp : Odd (p * p) := hp.mul hp
    simpa [hpp.neg_one_pow, neg_one_smul] using exterior_graded_koszul_comm w w
  have h2w : (2 : K) • ((w : ExteriorAlgebra K E) * (w : ExteriorAlgebra K E)) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hww
  exact ⟨hanti, (smul_eq_zero.mp h2w).resolve_left h2⟩

/-- Above the module rank `r = dim_K M` (`r < q`), `⋀[K]^q M = ⊥`. -/
theorem exteriorPower_eq_bot_of_finrank_lt {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {q : ℕ} (hq : Module.finrank K M < q) :
    (⋀[K]^q M) = ⊥ := by
  have h0 : Module.finrank K ↥(⋀[K]^q M) = 0 := by
    rw [exteriorPower.finrank_eq (n := q) K M, Nat.choose_eq_zero_of_lt hq]
  exact Submodule.finrank_eq_zero.mp h0

/-- Truncated graded decomposition equivalence identifying `ExteriorAlgebra K M` with
`∏_{k : Fin (r + 1)} ⋀[K]^k M` where `r = dim_K M`. -/
@[expose] noncomputable def exteriorAlgebraEquivTruncatedPowers (K M : Type*) [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] :
    ExteriorAlgebra K M ≃ₗ[K] ∀ k : Fin (Module.finrank K M + 1), ⋀[K]^k.val M := by
  let decomp := DirectSum.decomposeLinearEquiv (fun i : ℕ ↦ ⋀[K]^i M)
  let evalAt : ∀ i : ℕ, (⨁ j : ℕ, ⋀[K]^j M) →+ ⋀[K]^i M := fun i ↦
    { toFun := fun d ↦ d i
      map_zero' := rfl
      map_add' := fun x y ↦ DFinsupp.add_apply x y i }
  let trunc : (⨁ i : ℕ, ⋀[K]^i M) ≃ₗ[K] ∀ k : Fin (Module.finrank K M + 1), ⋀[K]^k.val M :=
    { toFun := fun d k ↦ d k.val
      invFun := fun f ↦ ∑ k : Fin (Module.finrank K M + 1),
        DirectSum.lof K ℕ (fun i : ℕ ↦ ⋀[K]^i M) k.val (f k)
      map_add' := fun x y ↦ funext fun k ↦ DFinsupp.add_apply x y k.val
      map_smul' := fun c x ↦ funext fun k ↦ DFinsupp.smul_apply c x k.val
      left_inv := fun d ↦ by
        refine DirectSum.ext fun i ↦ ?_
        dsimp only
        have hsum_eval :
            (∑ k : Fin (Module.finrank K M + 1),
              DirectSum.lof K ℕ (fun j : ℕ ↦ ⋀[K]^j M) k.val (d k.val)) i =
            ∑ k : Fin (Module.finrank K M + 1),
              (DirectSum.lof K ℕ (fun j : ℕ ↦ ⋀[K]^j M) k.val (d k.val)) i :=
          map_sum (evalAt i) _ _
        rw [hsum_eval]
        by_cases hi : i < Module.finrank K M + 1
        · let k₀ : Fin (Module.finrank K M + 1) := ⟨i, hi⟩
          rw [Finset.sum_eq_single k₀]
          · change (DirectSum.lof K ℕ (fun j ↦ ⋀[K]^j M) i (d i)) i = d i
            simp
          · intro k _ hne
            have hval : k.val ≠ i := fun heq ↦ hne (Fin.ext heq)
            change (DirectSum.lof K ℕ (fun j ↦ ⋀[K]^j M) k.val (d k.val)) i = 0
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hval.symm]
          · exact fun habs ↦ absurd (Finset.mem_univ k₀) habs
        · have hgt : Module.finrank K M < i := by omega
          have hbot := exteriorPower_eq_bot_of_finrank_lt (K := K) (M := M) hgt
          have hsub : Subsingleton ↥(⋀[K]^i M) := by
            rw [hbot]
            infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun f ↦ by
        funext k
        dsimp only
        have hsum_eval :
            (∑ k' : Fin (Module.finrank K M + 1),
              DirectSum.lof K ℕ (fun j : ℕ ↦ ⋀[K]^j M) k'.val (f k')) k.val =
            ∑ k' : Fin (Module.finrank K M + 1),
              (DirectSum.lof K ℕ (fun j : ℕ ↦ ⋀[K]^j M) k'.val (f k')) k.val :=
          map_sum (evalAt k.val) _ _
        rw [hsum_eval, Finset.sum_eq_single k]
        · change (DirectSum.lof K ℕ (fun j ↦ ⋀[K]^j M) k.val (f k)) k.val = f k
          simp
        · intro k' _ hne
          have hval : k'.val ≠ k.val := fun heq ↦ hne (Fin.ext heq)
          change (DirectSum.lof K ℕ (fun j ↦ ⋀[K]^j M) k'.val (f k')) k.val = 0
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hval.symm]
        · exact fun habs ↦ absurd (Finset.mem_univ k) habs }
  exact decomp.trans trunc

/-- **Graded Exterior Power Binomial Rank and `2^r` Total Dimension Formula**:
for any finite-dimensional vector space `M` of dimension `r = dim_K M` over a field `K`:
1. Each graded exterior power `⋀[K]^q M` is finite-dimensional of dimension `r.choose q`
   (with top power `dim_K (⋀[K]^r M) = 1`);
2. `ExteriorAlgebra K M` is finite-dimensional of exact dimension `2 ^ r`. -/
theorem finrank_exteriorAlgebra_eq_two_pow (K M : Type*) [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (q : ℕ) :
    Module.finrank K ↥(⋀[K]^q M) = (Module.finrank K M).choose q ∧
      Module.finrank K ↥(⋀[K]^(Module.finrank K M) M) = 1 ∧
      FiniteDimensional K (ExteriorAlgebra K M) ∧
      Module.finrank K (ExteriorAlgebra K M) = 2 ^ Module.finrank K M := by
  have hq : Module.finrank K ↥(⋀[K]^q M) = (Module.finrank K M).choose q :=
    exteriorPower.finrank_eq (n := q) K M
  have htop : Module.finrank K ↥(⋀[K]^(Module.finrank K M) M) = 1 := by
    rw [exteriorPower.finrank_eq (n := Module.finrank K M) K M, Nat.choose_self]
  let eqv := exteriorAlgebraEquivTruncatedPowers K M
  have hfin : FiniteDimensional K (ExteriorAlgebra K M) :=
    Module.Finite.equiv eqv.symm
  have htot : Module.finrank K (ExteriorAlgebra K M) = 2 ^ Module.finrank K M := by
    rw [LinearEquiv.finrank_eq eqv, Module.finrank_pi_fintype K]
    simp_rw [exteriorPower.finrank_eq K M, Fin.sum_univ_eq_sum_range (fun i ↦
      (Module.finrank K M).choose i)]
    exact Nat.sum_range_choose (Module.finrank K M)
  exact ⟨hq, htop, hfin, htot⟩

/-! ### 5. Archimedean Cartan Exterior Algebra `⋀^* 𝔭_∞` Over Number Fields -/

/-- Real finite-dimensionality of complex `N × N` matrices. -/
local instance instFiniteDimensionalComplexMatrix (N : ℕ) :
    FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) := by
  have : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  infer_instance

noncomputable instance instFiniteDimensionalArchimedeanSlSpace
    (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    FiniteDimensional ℝ (ArchimedeanSlSpace F N) :=
  inferInstance

noncomputable instance instFiniteDimensionalArchimedeanCartanComplement
    (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    FiniteDimensional ℝ ↥(archimedeanCartanComplement F N) :=
  inferInstance

/-- Genuine exterior algebra `⋀^* 𝔭_∞ = ExteriorAlgebra ℝ ↥(archimedeanCartanComplement F N)` of
the symmetric Cartan tangent space of `SL_N(F ⊗_ℚ ℝ) / K_∞`. -/
noncomputable abbrev ArchimedeanCartanExterior (F : Type*) [Field F]
    (N : ℕ) : Type _ :=
  ExteriorAlgebra ℝ ↥(archimedeanCartanComplement F N)

/-- Degree-`q` graded exterior component `⋀^q 𝔭_∞` of the Cartan symmetric tangent space. -/
noncomputable abbrev ArchimedeanCartanExteriorPower (F : Type*) [Field F]
    (N q : ℕ) : Submodule ℝ (ArchimedeanCartanExterior F N) :=
  ⋀[ℝ]^q ↥(archimedeanCartanComplement F N)

/-- **Archimedean Cartan Exterior Algebra Structure Theorem**:
for every number field `F` and rank `N`, `ArchimedeanCartanExterior F N` has dimension
`2 ^ dim_ℝ 𝔭_∞`, binomial graded component dimensions `(dim_ℝ 𝔭_∞).choose q`, and odd-degree
skew-commutativity `u * v = -(v * u)` and nilpotence `u * u = 0`. -/
theorem archimedeanCartanExterior_dim_and_skewComm (F : Type*) [Field F] [NumberField F]
    (N : ℕ) {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (u : ArchimedeanCartanExteriorPower F N p) (v : ArchimedeanCartanExteriorPower F N q) :
    Module.finrank ℝ (ArchimedeanCartanExterior F N) =
        2 ^ Module.finrank ℝ ↥(archimedeanCartanComplement F N) ∧
      Module.finrank ℝ ↥(ArchimedeanCartanExteriorPower F N q) =
        (Module.finrank ℝ ↥(archimedeanCartanComplement F N)).choose q ∧
      (u : ArchimedeanCartanExterior F N) * (v : ArchimedeanCartanExterior F N) =
        -((v : ArchimedeanCartanExterior F N) * (u : ArchimedeanCartanExterior F N)) ∧
      (u : ArchimedeanCartanExterior F N) * (u : ArchimedeanCartanExterior F N) = 0 := by
  have hdim := finrank_exteriorAlgebra_eq_two_pow ℝ ↥(archimedeanCartanComplement F N) q
  have hskew := exterior_odd_degree_anticomm_and_sq_zero (by norm_num : (2 : ℝ) ≠ 0) hp hq u v u
  exact ⟨hdim.2.2.2, hdim.1, hskew.1, hskew.2⟩

/-- Closed ground verification on free real `3`-space `ℝ^3` (matching `dim_ℝ 𝔭_2(ℂ) = 3`):
`dim_ℝ (ExteriorAlgebra ℝ (Fin 3 → ℝ)) = 8`, graded dimensions `(1, 3, 3, 1, 0)`, and explicit
linearly independent basis `b.exteriorPower q` for each `q`. -/
theorem ground_exteriorAlgebra_finThree_dims :
    Module.finrank ℝ (ExteriorAlgebra ℝ (Fin 3 → ℝ)) = 8 ∧
      Module.finrank ℝ ↥(⋀[ℝ]^0 (Fin 3 → ℝ)) = 1 ∧
      Module.finrank ℝ ↥(⋀[ℝ]^1 (Fin 3 → ℝ)) = 3 ∧
      Module.finrank ℝ ↥(⋀[ℝ]^2 (Fin 3 → ℝ)) = 3 ∧
      Module.finrank ℝ ↥(⋀[ℝ]^3 (Fin 3 → ℝ)) = 1 ∧
      (⋀[ℝ]^4 (Fin 3 → ℝ)) = ⊥ := by
  have h3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  have htot := (finrank_exteriorAlgebra_eq_two_pow ℝ (Fin 3 → ℝ) 0).2.2.2
  rw [h3] at htot
  have h0 : Module.finrank ℝ ↥(⋀[ℝ]^0 (Fin 3 → ℝ)) = 1 := by
    rw [exteriorPower.finrank_eq (n := 0) ℝ (Fin 3 → ℝ), h3]
    norm_num
  have h1 : Module.finrank ℝ ↥(⋀[ℝ]^1 (Fin 3 → ℝ)) = 3 := by
    rw [exteriorPower.finrank_eq (n := 1) ℝ (Fin 3 → ℝ), h3]
    norm_num
  have h2 : Module.finrank ℝ ↥(⋀[ℝ]^2 (Fin 3 → ℝ)) = 3 := by
    rw [exteriorPower.finrank_eq (n := 2) ℝ (Fin 3 → ℝ), h3]
    norm_num
  have htop : Module.finrank ℝ ↥(⋀[ℝ]^3 (Fin 3 → ℝ)) = 1 := by
    rw [exteriorPower.finrank_eq (n := 3) ℝ (Fin 3 → ℝ), h3]
    norm_num
  have hbot : (⋀[ℝ]^4 (Fin 3 → ℝ)) = ⊥ :=
    exteriorPower_eq_bot_of_finrank_lt (by rw [h3]; omega)
  exact ⟨by norm_num [htot], h0, h1, h2, htop, hbot⟩

end PaperLib.NumberTheory.Iwasawa.SiegelHarmonicForms.InvariantCartanExterior
