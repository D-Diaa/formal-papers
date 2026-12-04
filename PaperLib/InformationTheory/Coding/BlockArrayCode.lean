/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ArrayCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Array Codes, Block Flattening, and the Systematic Cauchy Criterion for MDS Array Codes

This module develops the algebraic theory of linear array codes with sub-packetization $J$ over
arbitrary rings and fields under standard Lean axioms:

1. **Block flattening and scalar/array code bridge (`ArrayCode.blockFlatten`,
   `ArrayCode.toLinearCode`, `ArrayCode.toLinearArrayCode`)**: flattening an $m \times n$ block
   matrix with $J_1 \times J_2$ matrix entries into an $(m \times J_1) \times (n \times J_2)$
   scalar matrix, compatibility with matrix algebra, submatrices, transposes, and left Kronecker
   products $I_m \otimes P$, and realization of an array generator matrix both as a scalar
   `TauCeti.LinearCode` of block length $n \times J$ and as a canonical `TauCeti.LinearArrayCode`.
2. **Maximum Distance Separable array codes (`ArrayCode.IsMDSArrayCode`)**: characterization of
   MDS array generator matrices via full rank $k J$, invertibility, and nonvanishing determinant
   of every $k \times k$ block submatrix (both for order embeddings and arbitrary injective column
   selections), dimension formula $\dim_F C = k J$, exact equivalence with
   `TauCeti.IsMDSArrayCode`, and exact specialization at sub-packetization $J = 1$ to
   `TauCeti.IsMDS`.
3. **Systematic and weakly systematic array codes (`ArrayCode.IsSystematicArrayCode`,
   `ArrayCode.IsWeaklySystematicArrayCode`, `ArrayCode.systematicGenerator`)**: systematic array
   encoding $[I \mid P]$, parity-block encoding formulas, and the block-Cauchy submatrix criterion
   identifying `IsMDSArrayCode (systematicGenerator P)` with invertibility of every square block
   submatrix of the parity array $P$, together with explicit $t = 1$, $r = 1$, and $r = 2$
   (including constant-first-column block row reduction) specializations and concrete witnesses
   over $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}/3\mathbb{Z}$ at sub-packetization $J = 2$.

## Main declarations

* `ArrayCode.blockFlatten`, `ArrayCode.blockFlatten_def`, `ArrayCode.blockFlatten_apply`,
  `ArrayCode.blockFlatten_mul`, `ArrayCode.blockFlatten_submatrix`,
  `ArrayCode.blockFlatten_kronecker_one_left`.
* `ArrayCode.toLinearCode`, `ArrayCode.toLinearCode_def`, `ArrayCode.mem_toLinearCode_iff`,
  `ArrayCode.isGeneratorMatrix_blockFlatten`, `ArrayCode.finrank_toLinearCode`,
  `ArrayCode.toLinearArrayCode`, `ArrayCode.toLinearArrayCode_def`,
  `ArrayCode.mem_toLinearArrayCode_iff`, `ArrayCode.finrank_toLinearArrayCode`.
* `ArrayCode.IsMDSArrayCode`, `ArrayCode.isMDSArrayCode_def`,
  `ArrayCode.isMDSArrayCode_iff_forall_injective`, `ArrayCode.isMDSArrayCode_iff_isUnit`,
  `ArrayCode.isMDSArrayCode_iff_det_ne_zero`, `ArrayCode.IsMDSArrayCode.finrank_toLinearCode`,
  `ArrayCode.isMDSArrayCode_iff_tauCeti_isMDSArrayCode`,
  `ArrayCode.isMDSArrayCode_iff_isMDS_and_finrank`,
  `ArrayCode.isMDSArrayCode_iff_isMDS_of_finrank_eq`.
* `ArrayCode.IsSystematicArrayCode`, `ArrayCode.IsWeaklySystematicArrayCode`,
  `ArrayCode.IsSystematicArrayCode.isWeaklySystematicArrayCode`,
  `ArrayCode.systematicGenerator`, `ArrayCode.isMDSArrayCode_systematicGenerator_iff`,
  `ArrayCode.isMDSArrayCode_systematicGenerator_fin_one_iff`,
  `ArrayCode.isMDSArrayCode_systematicGenerator_fin_two_iff`,
  `ArrayCode.isMDSArrayCode_systematicGenerator_fin_two_const_iff`.
* `ArrayCode.exists_isMDSArrayCode_zmod_two_fin_two`,
  `ArrayCode.exists_isMDSArrayCode_zmod_three_fin_two`,
  `ArrayCode.exists_not_isMDSArrayCode_zmod_two_fin_two`: concrete positive and negative array
  code witnesses at sub-packetization $J = 2$.

## Formalization notes

None.
-/

public section

open scoped Matrix Kronecker

namespace ArrayCode

/-! ### Block flattening and linear code bridge -/

/-- Flatten an `m × n` block matrix with `J₁ × J₂` matrix entries into an
`(m × J₁) × (n × J₂)` scalar matrix. -/
def blockFlatten {m n J₁ J₂ R : Type*} (K : Matrix m n (Matrix J₁ J₂ R)) :
    Matrix (m × J₁) (n × J₂) R :=
  Matrix.of fun p q ↦ K p.1 q.1 p.2 q.2

/-- Unapplied defining equation for `blockFlatten`. -/
theorem blockFlatten_def {m n J₁ J₂ R : Type*} (K : Matrix m n (Matrix J₁ J₂ R)) :
    blockFlatten K = Matrix.of fun p q ↦ K p.1 q.1 p.2 q.2 := by
  rfl

/-- Entrywise evaluation of `blockFlatten`. -/
@[simp, grind =]
theorem blockFlatten_apply {m n J₁ J₂ R : Type*} (K : Matrix m n (Matrix J₁ J₂ R))
    (p : m × J₁) (q : n × J₂) :
    blockFlatten K p q = K p.1 q.1 p.2 q.2 := by
  rfl

/-- Block flattening sends the zero block matrix to the zero scalar matrix. -/
@[simp]
theorem blockFlatten_zero {m n J₁ J₂ R : Type*} [Zero R] :
    blockFlatten (0 : Matrix m n (Matrix J₁ J₂ R)) = 0 := by
  ext
  rfl

/-- Block flattening sends the identity block matrix to the identity scalar matrix. -/
@[simp]
theorem blockFlatten_one {m J₁ R : Type*} [DecidableEq m] [DecidableEq J₁] [Zero R] [One R] :
    blockFlatten (1 : Matrix m m (Matrix J₁ J₁ R)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [hij, hab, Matrix.one_apply, Prod.ext_iff]

/-- Block flattening is additive. -/
@[simp]
theorem blockFlatten_add {m n J₁ J₂ R : Type*} [Add R]
    (A B : Matrix m n (Matrix J₁ J₂ R)) :
    blockFlatten (A + B) = blockFlatten A + blockFlatten B := by
  ext
  rfl

/-- Block flattening commutes with negation. -/
@[simp]
theorem blockFlatten_neg {m n J₁ J₂ R : Type*} [Neg R]
    (A : Matrix m n (Matrix J₁ J₂ R)) :
    blockFlatten (-A) = -blockFlatten A := by
  ext
  rfl

/-- Block flattening commutes with subtraction. -/
@[simp]
theorem blockFlatten_sub {m n J₁ J₂ R : Type*} [Sub R]
    (A B : Matrix m n (Matrix J₁ J₂ R)) :
    blockFlatten (A - B) = blockFlatten A - blockFlatten B := by
  ext
  rfl

/-- Block flattening commutes with matrix multiplication. -/
@[simp]
theorem blockFlatten_mul {m n p J R : Type*} [Fintype n] [Fintype J]
    [NonUnitalNonAssocSemiring R]
    (A : Matrix m n (Matrix J J R)) (B : Matrix n p (Matrix J J R)) :
    blockFlatten (A * B) = blockFlatten A * blockFlatten B := by
  ext ⟨i, a⟩ ⟨l, c⟩
  simp only [blockFlatten_apply, Matrix.mul_apply, Matrix.sum_apply]
  exact (Fintype.sum_prod_type fun x : n × J ↦ A i x.1 a x.2 * B x.1 l x.2 c).symm

/-- Transpose of a flattened block matrix equals flattening after transposing outer and inner
indices. -/
theorem blockFlatten_transpose {m n J₁ J₂ R : Type*} (K : Matrix m n (Matrix J₁ J₂ R)) :
    (blockFlatten K)ᵀ = blockFlatten (Kᵀ.map Matrix.transpose) := by
  ext ⟨q₁, q₂⟩ ⟨p₁, p₂⟩
  rfl

/-- Block flattening commutes with taking outer submatrices via `Prod.map · id`. -/
theorem blockFlatten_submatrix {m n m' n' J₁ J₂ R : Type*}
    (K : Matrix m n (Matrix J₁ J₂ R)) (f : m' → m) (g : n' → n) :
    blockFlatten (K.submatrix f g) =
      (blockFlatten K).submatrix (Prod.map f id) (Prod.map g id) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

/-- Block flattening a scalar-diagonal block matrix with diagonal block `P` yields the Kronecker
product `(1 : Matrix m m R) ⊗ₖ P`. -/
theorem blockFlatten_kronecker_one_left {m J₁ J₂ R : Type*} [DecidableEq m]
    [MulZeroOneClass R] (P : Matrix J₁ J₂ R) :
    blockFlatten (Matrix.of fun i j : m ↦ if i = j then P else 0) =
      (1 : Matrix m m R) ⊗ₖ P := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The scalar linear code of block length `n × J` over `R` generated by the flattened rows of an
array generator matrix `K`. -/
def toLinearCode {k n J : Type*} [Fintype k] [Fintype J] {R : Type*} [Semiring R]
    (K : Matrix k n (Matrix J J R)) : TauCeti.LinearCode R (n × J) :=
  LinearMap.range (blockFlatten K).vecMulLinear

/-- Unapplied defining equation for `toLinearCode`. -/
theorem toLinearCode_def {k n J : Type*} [Fintype k] [Fintype J] {R : Type*} [Semiring R]
    (K : Matrix k n (Matrix J J R)) :
    toLinearCode K = LinearMap.range (blockFlatten K).vecMulLinear := by
  rfl

/-- Over a field, `toLinearCode K` agrees with `(blockFlatten K).generatedBy`. -/
theorem toLinearCode_eq_generatedBy {k n J : Type*} [Fintype k] [Fintype J] {F : Type*} [Field F]
    (K : Matrix k n (Matrix J J F)) :
    toLinearCode K = (blockFlatten K).generatedBy :=
  (Matrix.generatedBy_def (blockFlatten K)).symm

/-- Membership in `toLinearCode K` is witnessed by vector-matrix encoding with
`blockFlatten K`. -/
@[simp, grind =]
theorem mem_toLinearCode_iff {k n J : Type*} [Fintype k] [Fintype J] {R : Type*} [Semiring R]
    {K : Matrix k n (Matrix J J R)} {x : n × J → R} :
    x ∈ toLinearCode K ↔ ∃ a : k × J → R, a ᵥ* blockFlatten K = x :=
  LinearMap.mem_range

/-- Over a field, `blockFlatten K` is a generator matrix for `toLinearCode K`. -/
theorem isGeneratorMatrix_blockFlatten {k n J : Type*} [Fintype k] [Fintype J]
    {F : Type*} [Field F] (K : Matrix k n (Matrix J J F)) :
    (toLinearCode K).IsGeneratorMatrix (blockFlatten K) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, toLinearCode_eq_generatedBy]

/-- Over a field and finite outer coordinate set, the dimension of `toLinearCode K` equals the
rank of `blockFlatten K`. -/
theorem finrank_toLinearCode {k n J : Type*} [Fintype k] [Fintype n] [Fintype J]
    {F : Type*} [Field F] (K : Matrix k n (Matrix J J F)) :
    Module.finrank F (toLinearCode K) = (blockFlatten K).rank := by
  rw [toLinearCode_eq_generatedBy, Matrix.finrank_generatedBy]

/-- The `TauCeti.LinearArrayCode` on nodes `n` with subpacket coordinates `J` over `R`
corresponding to the array generator matrix `K`. -/
def toLinearArrayCode {k n J : Type*} [Fintype k] [Fintype J] {R : Type*} [Semiring R]
    (K : Matrix k n (Matrix J J R)) : TauCeti.LinearArrayCode R n J :=
  (toLinearCode K).comap (TauCeti.arrayFlattenLinearEquiv R n J).toLinearMap

/-- Unapplied defining equation for `toLinearArrayCode`. -/
theorem toLinearArrayCode_def {k n J : Type*} [Fintype k] [Fintype J] {R : Type*} [Semiring R]
    (K : Matrix k n (Matrix J J R)) :
    toLinearArrayCode K =
      (toLinearCode K).comap (TauCeti.arrayFlattenLinearEquiv R n J).toLinearMap := by
  rfl

/-- Membership in `toLinearArrayCode K` is witnessed by vector-matrix encoding with
`blockFlatten K`. -/
@[simp, grind =]
theorem mem_toLinearArrayCode_iff {k n J : Type*} [Fintype k] [Fintype J] {R : Type*}
    [Semiring R] {K : Matrix k n (Matrix J J R)} {c : n → (J → R)} :
    c ∈ toLinearArrayCode K ↔
      ∃ a : k × J → R, ∀ j b, (a ᵥ* blockFlatten K) (j, b) = c j b := by
  rw [toLinearArrayCode_def, Submodule.mem_comap, LinearEquiv.coe_coe, mem_toLinearCode_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun j b ↦ congrFun ha (j, b)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, funext fun ⟨j, b⟩ ↦ ha j b⟩

/-- Over a field and finite outer coordinate set, the dimension of `toLinearArrayCode K` equals
the rank of `blockFlatten K`. -/
theorem finrank_toLinearArrayCode {k n J : Type*} [Fintype k] [Fintype n] [Fintype J]
    {F : Type*} [Field F] (K : Matrix k n (Matrix J J F)) :
    Module.finrank F (toLinearArrayCode K) = (blockFlatten K).rank := by
  have hmap : (toLinearArrayCode K).map (TauCeti.arrayFlattenLinearEquiv F n J).toLinearMap =
      toLinearCode K :=
    Submodule.map_comap_eq_of_surjective (TauCeti.arrayFlattenLinearEquiv F n J).surjective _
  rw [← finrank_toLinearCode, ← hmap, LinearEquiv.finrank_map_eq]

/-! ### Maximum Distance Separable array codes -/

/-- A `k × n` array generator matrix `K` with sub-packetization `J` over a field `F` defines an
**MDS array code** (`IsMDSArrayCode`) if every `k × k` block submatrix selected by an order
embedding `l : Fin k ↪o Fin n` has full scalar rank `k * J`. -/
def IsMDSArrayCode {k n J : ℕ} {F : Type*} [Field F]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)) : Prop :=
  ∀ l : Fin k ↪o Fin n, (blockFlatten (K.submatrix id l)).rank = k * J

/-- Defining equivalence for `IsMDSArrayCode`. -/
theorem isMDSArrayCode_def {k n J : ℕ} {F : Type*} [Field F]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)) :
    IsMDSArrayCode K ↔
      ∀ l : Fin k ↪o Fin n, (blockFlatten (K.submatrix id l)).rank = k * J := by
  rfl

/-- Simp/grind characterization of `IsMDSArrayCode`. -/
@[simp, grind =]
theorem isMDSArrayCode_iff {k n J : ℕ} {F : Type*} [Field F]
    {K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)} :
    IsMDSArrayCode K ↔
      ∀ l : Fin k ↪o Fin n, (blockFlatten (K.submatrix id l)).rank = k * J := by
  rfl

private lemma rank_submatrix_equiv_right {m n n' F : Type*} [Fintype n] [Fintype n']
    [Field F] (A : Matrix m n F) (e : n' ≃ n) :
    (A.submatrix id e).rank = A.rank := by
  have hrange : LinearMap.range (A.submatrix id e).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v ∘ e.symm, ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      simpa using e.symm.sum_comp fun j' ↦ A i (e j') * v j'
    · rintro ⟨w, rfl⟩
      refine ⟨w ∘ e, ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact e.sum_comp fun j ↦ A i j * w j
  rw [Matrix.rank, Matrix.rank, hrange]

private lemma square_rank_eq_card_iff_det_ne_zero {α F : Type*} [Fintype α] [DecidableEq α]
    [Field F] (A : Matrix α α F) :
    A.rank = Fintype.card α ↔ A.det ≠ 0 := by
  have hfin : A.rank = Fintype.card α ↔ LinearMap.range A.mulVecLin = ⊤ := by
    rw [Matrix.rank]
    constructor
    · intro h
      apply Submodule.eq_top_of_finrank_eq
      rw [h, Module.finrank_fintype_fun_eq_card]
    · intro h
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
  rw [hfin, LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective]
  change Function.Injective A.mulVec ↔ A.det ≠ 0
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Characterization of `IsMDSArrayCode` over all injective `k`-column selections `Fin k → Fin n`
(by sorting the image via `Finset.orderEmbOfFin`). -/
theorem isMDSArrayCode_iff_forall_injective {k n J : ℕ} {F : Type*} [Field F]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)) :
    IsMDSArrayCode K ↔
      ∀ l : Fin k → Fin n, Function.Injective l →
        (blockFlatten (K.submatrix id l)).rank = k * J := by
  rw [isMDSArrayCode_iff]
  constructor
  · intro h l hl
    let s : Finset (Fin n) := Finset.univ.image l
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ hl, Finset.card_fin]
    let l₀ : Fin k ↪o Fin n := s.orderEmbOfFin hs
    have hmem : ∀ i : Fin k, l i ∈ Set.range l₀ := by
      intro i
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem l (Finset.mem_univ i))
    let f : Fin k → Fin k := fun i ↦ (hmem i).choose
    have hf_eq : ∀ i, l₀ (f i) = l i := fun i ↦ (hmem i).choose_spec
    have hf_inj : Function.Injective f := fun i₁ i₂ h12 ↦
      hl (by rw [← hf_eq i₁, ← hf_eq i₂, h12])
    let σ : Fin k ≃ Fin k :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    have hsub : K.submatrix id l = (K.submatrix id l₀).submatrix id σ := by
      ext i j a b
      change K i (l j) a b = K i (l₀ (f j)) a b
      rw [hf_eq]
    rw [hsub, blockFlatten_submatrix]
    let eProd : Fin k × Fin J ≃ Fin k × Fin J := Equiv.prodCongr σ (Equiv.refl (Fin J))
    change ((blockFlatten (K.submatrix id l₀)).submatrix id eProd).rank = k * J
    rw [rank_submatrix_equiv_right, h l₀]
  · intro h l
    exact h l l.injective

/-- Square-matrix invertibility characterization of `IsMDSArrayCode`. -/
theorem isMDSArrayCode_iff_isUnit {k n J : ℕ} {F : Type*} [Field F]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)) :
    IsMDSArrayCode K ↔ ∀ l : Fin k ↪o Fin n, IsUnit (blockFlatten (K.submatrix id l)) := by
  rw [isMDSArrayCode_iff]
  refine forall_congr' fun l ↦ ?_
  have hcard : k * J = Fintype.card (Fin k × Fin J) := by
    simp
  rw [hcard, square_rank_eq_card_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- Nonvanishing-determinant characterization of `IsMDSArrayCode`. -/
theorem isMDSArrayCode_iff_det_ne_zero {k n J : ℕ} {F : Type*} [Field F]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)) :
    IsMDSArrayCode K ↔ ∀ l : Fin k ↪o Fin n, (blockFlatten (K.submatrix id l)).det ≠ 0 := by
  rw [isMDSArrayCode_iff_isUnit]
  refine forall_congr' fun l ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- When `k ≤ n`, every MDS array code has scalar `F`-dimension `k * J`. -/
theorem IsMDSArrayCode.finrank_toLinearCode {k n J : ℕ} {F : Type*} [Field F]
    {K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)}
    (h : IsMDSArrayCode K) (hkn : k ≤ n) :
    Module.finrank F (toLinearCode K) = k * J := by
  rw [ArrayCode.finrank_toLinearCode]
  let l : Fin k ↪o Fin n := Fin.castLEOrderEmb hkn
  have hl_rk : (blockFlatten (K.submatrix id l)).rank = k * J := isMDSArrayCode_iff.mp h l
  have hle_top : (blockFlatten K).rank ≤ k * J := by
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
    exact LinearMap.finrank_range_le (blockFlatten K).vecMulLinear |>.trans (by simp)
  have hge : k * J ≤ (blockFlatten K).rank := by
    rw [← hl_rk, blockFlatten_submatrix, ← Matrix.rank_transpose,
      ← Matrix.rank_transpose (blockFlatten K),
      Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono (Submodule.span_mono fun v ⟨p, hp⟩ ↦ ⟨Prod.map l id p, hp⟩)
  omega

/-- Scalar specialization (`J = 1`): when `J = 1`, `1 ≤ k`, and `k ≤ n`, `IsMDSArrayCode K` holds
if and only if `toLinearCode K` is a scalar MDS linear code (`TauCeti.IsMDS`) of dimension
`k * J`. -/
theorem isMDSArrayCode_iff_isMDS_and_finrank {k n J : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hJ : J = 1) (hk : 1 ≤ k) (hkn : k ≤ n)
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)) :
    IsMDSArrayCode K ↔
      TauCeti.IsMDS (toLinearCode K) ∧ Module.finrank F (toLinearCode K) = k * J := by
  subst hJ
  have hk1 : k * 1 = k := Nat.mul_one k
  let G := blockFlatten K
  have hG : (toLinearCode K).IsGeneratorMatrix G := isGeneratorMatrix_blockFlatten K
  constructor
  · intro hmds
    have hdim : Module.finrank F (toLinearCode K) = k * 1 := hmds.finrank_toLinearCode hkn
    have hbot : toLinearCode K ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hdim
      omega
    have hli : LinearIndependent F G.row := by
      have hrk : G.rank = Fintype.card (Fin k × Fin 1) := by
        rw [← finrank_toLinearCode, hdim]
        simp
      rw [Matrix.rank_eq_finrank_span_row] at hrk
      exact linearIndependent_iff_card_eq_finrank_span.mpr (by simpa [Set.finrank] using hrk.symm)
    refine ⟨(TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hbot hG hli).mpr ?_, hdim⟩
    intro s hs
    rw [hdim, hk1] at hs
    classical
    let sf : Finset (Fin n × Fin 1) := s.toFinset
    have hsf : sf.card = k := by rwa [← Set.ncard_eq_toFinset_card']
    let eSf : Fin k ≃ sf := (finCongr hsf.symm).trans sf.equivFin.symm
    let eEmb : Fin k → Fin n × Fin 1 := fun i ↦ (eSf i).1
    have heEmb_inj : Function.Injective eEmb := Subtype.val_injective.comp eSf.injective
    let l : Fin k → Fin n := fun i ↦ (eEmb i).1
    have hl_inj : Function.Injective l := fun i₁ i₂ h12 ↦
      heEmb_inj (Prod.ext h12 (Subsingleton.elim _ _))
    have hrk_sub : (blockFlatten (K.submatrix id l)).rank = k * 1 :=
      (isMDSArrayCode_iff_forall_injective K).mp hmds l hl_inj
    have heq_sub : blockFlatten (K.submatrix id l) =
        G.submatrix id (fun p : Fin k × Fin 1 ↦ eEmb p.1) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      have hb : b = (eEmb j).2 := Subsingleton.elim _ _
      simp [G, l, hb]
    rw [heq_sub, ← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row] at hrk_sub
    have hrow_sub : (G.submatrix id (fun p : Fin k × Fin 1 ↦ eEmb p.1))ᵀ.row =
        fun p : Fin k × Fin 1 ↦ G.col (eEmb p.1) := rfl
    rw [hrow_sub, ← Set.finrank] at hrk_sub
    have hli_sub : LinearIndependent F (fun p : Fin k × Fin 1 ↦ G.col (eEmb p.1)) :=
      linearIndependent_iff_card_eq_finrank_span.mpr (by simpa using hrk_sub.symm)
    let eFin1 : Fin k ≃ Fin k × Fin 1 :=
      { toFun := fun i ↦ (i, 0)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, b⟩ ↦ Prod.ext rfl (Subsingleton.elim _ b) }
    have hli_k : LinearIndependent F (G.col ∘ eEmb) :=
      hli_sub.comp eFin1 eFin1.injective
    have hs_eq : s = Set.range eEmb := by
      ext x
      constructor
      · intro hx
        have hxsf : x ∈ sf := Set.mem_toFinset.mpr hx
        exact ⟨eSf.symm ⟨x, hxsf⟩, by simp [eEmb]⟩
      · rintro ⟨i, rfl⟩
        exact Set.mem_toFinset.mp (eSf i).2
    rw [hs_eq]
    exact (linearIndepOn_range_iff heEmb_inj G.col).mpr hli_k
  · rintro ⟨hmds, hdim⟩
    rw [isMDSArrayCode_iff]
    intro l
    have hli : LinearIndependent F G.row := by
      have hrk : G.rank = Fintype.card (Fin k × Fin 1) := by
        rw [← finrank_toLinearCode, hdim]
        simp
      rw [Matrix.rank_eq_finrank_span_row] at hrk
      exact linearIndependent_iff_card_eq_finrank_span.mpr (by simpa [Set.finrank] using hrk.symm)
    have hcols := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hmds.ne_bot hG hli).mp hmds
    let g : Fin k × Fin 1 → Fin n × Fin 1 := Prod.map l id
    have hg_inj : Function.Injective g := fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h ↦
      Prod.ext (l.injective (congrArg Prod.fst h)) (congrArg Prod.snd h : a₁ = a₂)
    have hncard : (Set.range g).ncard = Module.finrank F (toLinearCode K) := by
      rw [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, hdim]
      simp
    have hli_g : LinearIndependent F (G.col ∘ g) :=
      (linearIndepOn_range_iff hg_inj G.col).mp (hcols (Set.range g) hncard)
    rw [blockFlatten_submatrix, Prod.map_id, ← Matrix.rank_transpose,
      Matrix.rank_eq_finrank_span_row]
    have hrow_eq : (G.submatrix id g)ᵀ.row = G.col ∘ g := rfl
    rw [hrow_eq, ← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp hli_g]
    simp

/-- At sub-packetization `J = 1` with `1 ≤ k ≤ n`, every MDS array code generates a scalar MDS
linear code (`TauCeti.IsMDS`). -/
theorem IsMDSArrayCode.isMDS_toLinearCode {k n J : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)}
    (h : IsMDSArrayCode K) (hJ : J = 1) (hk : 1 ≤ k) (hkn : k ≤ n) :
    TauCeti.IsMDS (toLinearCode K) :=
  ((isMDSArrayCode_iff_isMDS_and_finrank hJ hk hkn K).mp h).1

/-- Scalar specialization (`J = 1`) for full-row-rank array generator matrices: when `J = 1`,
`1 ≤ k ≤ n`, and `Module.finrank F (toLinearCode K) = k * J`, `IsMDSArrayCode K` is equivalent to
`TauCeti.IsMDS (toLinearCode K)`. -/
theorem isMDSArrayCode_iff_isMDS_of_finrank_eq {k n J : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hJ : J = 1) (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)}
    (hdim : Module.finrank F (toLinearCode K) = k * J) :
    IsMDSArrayCode K ↔ TauCeti.IsMDS (toLinearCode K) := by
  rw [isMDSArrayCode_iff_isMDS_and_finrank hJ hk hkn K, and_iff_left hdim]

/-- When `k ≤ n`, `IsMDSArrayCode K` is equivalent to `TauCeti.IsMDSArrayCode` for the
associated array code `toLinearArrayCode K`. -/
theorem isMDSArrayCode_iff_tauCeti_isMDSArrayCode {k n J : ℕ} {F : Type*} [Field F]
    (hkn : k ≤ n) (K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)) :
    IsMDSArrayCode K ↔ TauCeti.IsMDSArrayCode (toLinearArrayCode K) k := by
  classical
  constructor
  · intro h
    rw [TauCeti.isMDSArrayCode_iff_finrank_and_erase_zero]
    refine ⟨by simpa using hkn, ?_, fun Fset hF c hc hc0 ↦ ?_⟩
    · rw [finrank_toLinearArrayCode, ← finrank_toLinearCode, h.finrank_toLinearCode hkn,
        Fintype.card_fin]
    · have hk_compl : Fsetᶜ.ncard = k := by
        have hsum := Set.ncard_add_ncard_compl Fset
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
        rw [Fintype.card_fin] at hF
        omega
      let sc : Finset (Fin n) := Fsetᶜ.toFinset
      have hsc : sc.card = k := by
        simpa [sc, Set.ncard_eq_toFinset_card'] using hk_compl
      let l : Fin k ↪o Fin n := sc.orderEmbOfFin hsc
      obtain ⟨a, ha⟩ := mem_toLinearArrayCode_iff.mp hc
      have hsub_zero : a ᵥ* blockFlatten (K.submatrix id l) = 0 := by
        ext ⟨r, b⟩
        have hmem : l r ∈ Fsetᶜ :=
          Set.mem_toFinset.mp (Finset.orderEmbOfFin_mem sc hsc r)
        have hr0 : c (l r) b = 0 := congrFun (hc0 (l r) hmem) b
        have hvec : (a ᵥ* blockFlatten (K.submatrix id l)) (r, b) =
            (a ᵥ* blockFlatten K) (l r, b) := by
          simp only [Matrix.vecMul, dotProduct, blockFlatten_apply, Matrix.submatrix_apply, id_eq]
        rw [hvec, ha, hr0]
        rfl
      obtain ⟨u, hu_eq⟩ := (isMDSArrayCode_iff_isUnit K).mp h l
      have ha0 : a = 0 := by
        rw [← Matrix.vecMul_one a, ← u.mul_inv, hu_eq, ← Matrix.vecMul_vecMul, hsub_zero,
          Matrix.zero_vecMul]
      ext j b
      rw [← ha, ha0, Matrix.zero_vecMul]
      rfl
  · intro h
    have hdim_arr : Module.finrank F (toLinearArrayCode K) = k * J := by
      simpa using h.finrank_eq
    have hdim_range : Module.finrank F (LinearMap.range (blockFlatten K).vecMulLinear) = k * J := by
      rw [← toLinearCode_def, finrank_toLinearCode, ← finrank_toLinearArrayCode, hdim_arr]
    have hker : LinearMap.ker (blockFlatten K).vecMulLinear = ⊥ := by
      have hrk := (blockFlatten K).vecMulLinear.finrank_range_add_finrank_ker
      rw [hdim_range, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin] at hrk
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hvec_inj : Function.Injective (blockFlatten K).vecMulLinear :=
      LinearMap.ker_eq_bot.mp hker
    rw [isMDSArrayCode_iff]
    intro l
    let M : Matrix (Fin k × Fin J) (Fin k × Fin J) F := blockFlatten (K.submatrix id l)
    have hM_inj : Function.Injective Mᵀ.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have ha_vec : a ᵥ* M = 0 := by
        simpa [Matrix.mulVec_transpose] using ha
      let c : Fin n → (Fin J → F) := fun j b ↦ (a ᵥ* blockFlatten K) (j, b)
      have hc : c ∈ toLinearArrayCode K := mem_toLinearArrayCode_iff.mpr ⟨a, fun _ _ ↦ rfl⟩
      have hs : (Set.range l).ncard = k := by
        rw [Set.ncard_range_of_injective l.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hres : (fun i : Set.range l ↦ (⟨c, hc⟩ : toLinearArrayCode K).1 i.1) =
          (fun i : Set.range l ↦ (0 : toLinearArrayCode K).1 i.1) := by
        ext ⟨j, r, rfl⟩ b
        exact congrFun ha_vec (r, b)
      have hc0 : (⟨c, hc⟩ : toLinearArrayCode K) = 0 := (h.bijective_restrict hs).1 hres
      exact hvec_inj (funext fun ⟨j, b⟩ ↦ by
        simpa [c] using congrFun (congrFun (congrArg Subtype.val hc0) j) b)
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hM_inj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-! ### Systematic and weakly systematic array codes and the block-Cauchy criterion -/

/-- A `k × (k + r)` array generator matrix `K` is **systematic** (`IsSystematicArrayCode`) if its
first `k` block columns form the `k × k` block identity matrix. -/
def IsSystematicArrayCode {k r J : ℕ} {R : Type*} [Zero R] [One R]
    (K : Matrix (Fin k) (Fin (k + r)) (Matrix (Fin J) (Fin J) R)) : Prop :=
  K.submatrix id (Fin.castAdd r) = 1

/-- Defining equivalence for `IsSystematicArrayCode`. -/
theorem isSystematicArrayCode_def {k r J : ℕ} {R : Type*} [Zero R] [One R]
    (K : Matrix (Fin k) (Fin (k + r)) (Matrix (Fin J) (Fin J) R)) :
    IsSystematicArrayCode K ↔ K.submatrix id (Fin.castAdd r) = 1 := by
  rfl

/-- Grind characterization of `IsSystematicArrayCode`. -/
@[grind =]
theorem isSystematicArrayCode_iff {k r J : ℕ} {R : Type*} [Zero R] [One R]
    {K : Matrix (Fin k) (Fin (k + r)) (Matrix (Fin J) (Fin J) R)} :
    IsSystematicArrayCode K ↔ K.submatrix id (Fin.castAdd r) = 1 := by
  rfl

/-- A `k × n` array generator matrix `K` is **weakly systematic** (`IsWeaklySystematicArrayCode`)
if some injection of `k × J` scalar columns into `n × J` extracts the `(k × J) × (k × J)` scalar
identity submatrix from `blockFlatten K`. -/
def IsWeaklySystematicArrayCode {k n J : ℕ} {R : Type*} [Zero R] [One R]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) R)) : Prop :=
  ∃ c : (Fin k × Fin J) ↪ (Fin n × Fin J), (blockFlatten K).submatrix id c = 1

/-- Defining equivalence for `IsWeaklySystematicArrayCode`. -/
theorem isWeaklySystematicArrayCode_def {k n J : ℕ} {R : Type*} [Zero R] [One R]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) R)) :
    IsWeaklySystematicArrayCode K ↔
      ∃ c : (Fin k × Fin J) ↪ (Fin n × Fin J), (blockFlatten K).submatrix id c = 1 := by
  rfl

/-- Simp/grind characterization of `IsWeaklySystematicArrayCode`. -/
@[simp, grind =]
theorem isWeaklySystematicArrayCode_iff {k n J : ℕ} {R : Type*} [Zero R] [One R]
    {K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) R)} :
    IsWeaklySystematicArrayCode K ↔
      ∃ c : (Fin k × Fin J) ↪ (Fin n × Fin J), (blockFlatten K).submatrix id c = 1 := by
  rfl

/-- Every systematic array code is weakly systematic. -/
theorem IsSystematicArrayCode.isWeaklySystematicArrayCode {k r J : ℕ} {R : Type*}
    [Zero R] [One R] {K : Matrix (Fin k) (Fin (k + r)) (Matrix (Fin J) (Fin J) R)}
    (h : IsSystematicArrayCode K) :
    IsWeaklySystematicArrayCode K := by
  refine ⟨⟨Prod.map (Fin.castAdd r) id, fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h12 ↦
    Prod.ext (Fin.castAdd_injective k r (congrArg Prod.fst h12))
      (congrArg Prod.snd h12 : a₁ = a₂)⟩, ?_⟩
  rw [← Prod.map_id]
  change (blockFlatten K).submatrix (Prod.map id id) (Prod.map (Fin.castAdd r) id) = 1
  rw [← blockFlatten_submatrix, isSystematicArrayCode_iff.mp h, blockFlatten_one]

/-- Every weakly systematic array code over a field has full scalar dimension `k * J`. -/
theorem IsWeaklySystematicArrayCode.finrank_toLinearCode {k n J : ℕ} {F : Type*} [Field F]
    {K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)}
    (h : IsWeaklySystematicArrayCode K) :
    Module.finrank F (toLinearCode K) = k * J := by
  obtain ⟨c, hc⟩ := isWeaklySystematicArrayCode_iff.mp h
  rw [ArrayCode.finrank_toLinearCode]
  have hle : (blockFlatten K).rank ≤ k * J := by
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
    exact LinearMap.finrank_range_le (blockFlatten K).vecMulLinear |>.trans (by simp)
  have hge : k * J ≤ (blockFlatten K).rank := by
    have hrk1 : ((blockFlatten K).submatrix id c).rank = k * J := by
      rw [hc, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← hrk1, ← Matrix.rank_transpose, ← Matrix.rank_transpose (blockFlatten K),
      Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono (Submodule.span_mono (by rintro v ⟨p, rfl⟩; exact ⟨c p, rfl⟩))
  omega

/-- For weakly systematic array codes at sub-packetization `J = 1` with `1 ≤ k ≤ n`,
`IsMDSArrayCode K` is unconditionally equivalent to `TauCeti.IsMDS (toLinearCode K)`. -/
theorem IsWeaklySystematicArrayCode.isMDSArrayCode_iff_isMDS {k n J : ℕ} {F : Type*}
    [Field F] [DecidableEq F] {K : Matrix (Fin k) (Fin n) (Matrix (Fin J) (Fin J) F)}
    (h : IsWeaklySystematicArrayCode K) (hJ : J = 1) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsMDSArrayCode K ↔ TauCeti.IsMDS (toLinearCode K) :=
  isMDSArrayCode_iff_isMDS_of_finrank_eq hJ hk hkn h.finrank_toLinearCode

/-- Construct the systematic `k × (k + r)` array generator matrix `[1 | P]` from a `k × r` parity
block matrix `P`. -/
def systematicGenerator {k r J : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) R)) :
    Matrix (Fin k) (Fin (k + r)) (Matrix (Fin J) (Fin J) R) :=
  Matrix.of fun i ↦ Fin.addCases (fun i' ↦ if i = i' then 1 else 0) (P i)

/-- Unapplied defining equation for `systematicGenerator`. -/
theorem systematicGenerator_def {k r J : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) R)) :
    systematicGenerator P =
      Matrix.of fun i ↦ Fin.addCases (fun i' ↦ if i = i' then 1 else 0) (P i) := by
  rfl

/-- Evaluation of `systematicGenerator P` on a systematic column `Fin.castAdd r i'`. -/
@[simp]
theorem systematicGenerator_castAdd {k r J : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) R)) (i i' : Fin k) :
    systematicGenerator P i (Fin.castAdd r i') = if i = i' then 1 else 0 := by
  simp [systematicGenerator_def]

/-- Evaluation of `systematicGenerator P` on a parity column `Fin.natAdd k j`. -/
@[simp]
theorem systematicGenerator_natAdd {k r J : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) R)) (i : Fin k) (j : Fin r) :
    systematicGenerator P i (Fin.natAdd k j) = P i j := by
  simp [systematicGenerator_def]

/-- For every parity block matrix `P`, `systematicGenerator P` is a systematic array code. -/
@[simp]
theorem isSystematicArrayCode_systematicGenerator {k r J : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) R)) :
    IsSystematicArrayCode (systematicGenerator P) := by
  rw [isSystematicArrayCode_iff]
  ext i i' a b
  by_cases h : i = i' <;> simp [h, Matrix.one_apply]

/-- Encoding a message `u` with `blockFlatten (systematicGenerator P)` reproduces `u` verbatim on
the systematic coordinates `Fin.castAdd r i`. -/
@[simp]
theorem vecMul_blockFlatten_systematicGenerator_castAdd {k r J : ℕ} {R : Type*}
    [NonAssocSemiring R] (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) R))
    (u : Fin k × Fin J → R) (i : Fin k) (b : Fin J) :
    (u ᵥ* blockFlatten (systematicGenerator P)) (Fin.castAdd r i, b) = u (i, b) := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (i, b)]
  · simp
  · rintro ⟨i', a⟩ _ hne
    rw [blockFlatten_apply, systematicGenerator_castAdd]
    by_cases hi : i' = i
    · subst hi
      have ha : a ≠ b := fun h ↦ hne (Prod.ext rfl h)
      simp [ha]
    · simp [hi]
  · simp

/-- Encoding a message `u` with `blockFlatten (systematicGenerator P)` evaluates the parity
coordinates `Fin.natAdd k j` via `u ᵥ* blockFlatten P`. -/
@[simp]
theorem vecMul_blockFlatten_systematicGenerator_natAdd {k r J : ℕ} {R : Type*}
    [NonAssocSemiring R] (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) R))
    (u : Fin k × Fin J → R) (j : Fin r) (b : Fin J) :
    (u ᵥ* blockFlatten (systematicGenerator P)) (Fin.natAdd k j, b) =
      (u ᵥ* blockFlatten P) (j, b) := by
  simp [Matrix.vecMul, dotProduct]

/-- Blockwise parity encoding vector formula: the `j`-th parity sub-vector of
`u ᵥ* blockFlatten (systematicGenerator P)` is the sum `∑ i, (fun a ↦ u (i, a)) ᵥ* P i j`. -/
theorem parityBlock_vecMul_systematicGenerator {k r J : ℕ} {R : Type*}
    [NonAssocSemiring R] (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) R))
    (u : Fin k × Fin J → R) (j : Fin r) :
    (fun b : Fin J ↦ (u ᵥ* blockFlatten (systematicGenerator P)) (Fin.natAdd k j, b)) =
      ∑ i : Fin k, (fun a : Fin J ↦ u (i, a)) ᵥ* P i j := by
  ext b
  rw [vecMul_blockFlatten_systematicGenerator_natAdd]
  simp only [Matrix.vecMul, dotProduct, blockFlatten_apply, Finset.sum_apply]
  exact Fintype.sum_prod_type fun p : Fin k × Fin J ↦ u p * P p.1 j p.2 b

private lemma isUnit_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (A : Matrix β β R) (e₁ e₂ : α ≃ β) :
    IsUnit (A.submatrix e₁ e₂) ↔ IsUnit A := by
  let σ : α ≃ α := e₂.trans e₁.symm
  have hsub : A.submatrix e₁ e₂ = (Matrix.reindex e₁.symm e₁.symm A).submatrix id σ := by
    ext x y
    simp [σ]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hsub, ← Matrix.det_transpose]
  have htr : ((Matrix.reindex e₁.symm e₁.symm A).submatrix id σ)ᵀ =
      (Matrix.reindex e₁.symm e₁.symm A)ᵀ.submatrix σ id := rfl
  rw [htr, Matrix.det_permute, Matrix.det_transpose, Matrix.det_reindex_self]
  let uSign : Rˣ := Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign σ)
  change IsUnit (↑uSign * A.det) ↔ IsUnit A.det
  exact Units.isUnit_units_mul uSign A.det

private lemma isUnit_systematicGenerator_submatrix_iff {k r J s t : ℕ} {F : Type*} [Field F]
    (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) F))
    (hst : s + t = k)
    {rowsS : Fin s → Fin k} {rows : Fin t → Fin k} {cols : Fin t → Fin r}
    {l : Fin k → Fin (k + r)}
    (hrowsS : Function.Injective rowsS) (hrows : Function.Injective rows)
    (hcols : Function.Injective cols)
    (hdisj : ∀ a b, rowsS a ≠ rows b)
    (hmemS : ∀ a, Fin.castAdd r (rowsS a) ∈ Set.range l)
    (hmemT : ∀ b, Fin.natAdd k (cols b) ∈ Set.range l) :
    IsUnit (blockFlatten ((systematicGenerator P).submatrix id l)) ↔
      IsUnit (blockFlatten (P.submatrix rows cols)) := by
  have hcard : Fintype.card (Fin s ⊕ Fin t) = Fintype.card (Fin k) := by
    simp [hst]
  let rowFun : Fin s ⊕ Fin t → Fin k := Sum.elim rowsS rows
  have hrow_inj : Function.Injective rowFun := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (hrowsS h)
    · exact absurd h (hdisj a₁ b₂)
    · exact absurd h.symm (hdisj a₂ b₁)
    · exact congrArg Sum.inr (hrows h)
  let eRow : Fin s ⊕ Fin t ≃ Fin k :=
    Equiv.ofBijective rowFun ((Fintype.bijective_iff_injective_and_card rowFun).mpr
      ⟨hrow_inj, hcard⟩)
  let colTarget : Fin s ⊕ Fin t → Fin (k + r) :=
    Sum.elim (fun a ↦ Fin.castAdd r (rowsS a)) (fun b ↦ Fin.natAdd k (cols b))
  have hcolTarget_mem : ∀ x, colTarget x ∈ Set.range l := by
    rintro (a | b)
    · exact hmemS a
    · exact hmemT b
  let colFun : Fin s ⊕ Fin t → Fin k := fun x ↦ (hcolTarget_mem x).choose
  have hcolFun_eq : ∀ x, l (colFun x) = colTarget x := fun x ↦ (hcolTarget_mem x).choose_spec
  have hcolTarget_inj : Function.Injective colTarget := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (hrowsS (Fin.castAdd_injective k r h))
    · exfalso
      change Fin.castAdd r (rowsS a₁) = Fin.natAdd k (cols b₂) at h
      have h1 : (Fin.castAdd r (rowsS a₁)).val < k := (rowsS a₁).isLt
      have h2 : k ≤ (Fin.natAdd k (cols b₂)).val := Nat.le_add_right k _
      rw [h] at h1
      omega
    · exfalso
      change Fin.natAdd k (cols b₁) = Fin.castAdd r (rowsS a₂) at h
      have h1 : (Fin.castAdd r (rowsS a₂)).val < k := (rowsS a₂).isLt
      have h2 : k ≤ (Fin.natAdd k (cols b₁)).val := Nat.le_add_right k _
      rw [← h] at h1
      omega
    · exact congrArg Sum.inr (hcols (Fin.natAdd_injective r k h))
  have hcolFun_inj : Function.Injective colFun := fun x₁ x₂ h12 ↦
    hcolTarget_inj (by rw [← hcolFun_eq x₁, ← hcolFun_eq x₂, h12])
  let eCol : Fin s ⊕ Fin t ≃ Fin k :=
    Equiv.ofBijective colFun ((Fintype.bijective_iff_injective_and_card colFun).mpr
      ⟨hcolFun_inj, hcard⟩)
  let eRowProd : (Fin s × Fin J) ⊕ (Fin t × Fin J) ≃ Fin k × Fin J :=
    (Equiv.sumProdDistrib (Fin s) (Fin t) (Fin J)).symm.trans
      (Equiv.prodCongr eRow (Equiv.refl (Fin J)))
  let eColProd : (Fin s × Fin J) ⊕ (Fin t × Fin J) ≃ Fin k × Fin J :=
    (Equiv.sumProdDistrib (Fin s) (Fin t) (Fin J)).symm.trans
      (Equiv.prodCongr eCol (Equiv.refl (Fin J)))
  rw [← isUnit_submatrix_equiv _ eRowProd eColProd]
  let B : Matrix (Fin s × Fin J) (Fin t × Fin J) F :=
    blockFlatten (P.submatrix rowsS cols)
  have hblocks : (blockFlatten ((systematicGenerator P).submatrix id l)).submatrix
      eRowProd eColProd =
      Matrix.fromBlocks (1 : Matrix (Fin s × Fin J) (Fin s × Fin J) F) B 0
        (blockFlatten (P.submatrix rows cols)) := by
    ext (⟨a₁, j₁⟩ | ⟨b₁, j₁⟩) (⟨a₂, j₂⟩ | ⟨b₂, j₂⟩)
    · change systematicGenerator P (rowsS a₁) (l (colFun (Sum.inl a₂))) j₁ j₂ = _
      rw [hcolFun_eq]
      change systematicGenerator P (rowsS a₁) (Fin.castAdd r (rowsS a₂)) j₁ j₂ = _
      rw [systematicGenerator_castAdd]
      by_cases ha : a₁ = a₂
      · subst ha
        simp [Matrix.one_apply]
      · have hne : rowsS a₁ ≠ rowsS a₂ := fun h ↦ ha (hrowsS h)
        simp [ha, hne, Prod.ext_iff]
    · change systematicGenerator P (rowsS a₁) (l (colFun (Sum.inr b₂))) j₁ j₂ = _
      rw [hcolFun_eq]
      change systematicGenerator P (rowsS a₁) (Fin.natAdd k (cols b₂)) j₁ j₂ = _
      simp [B]
    · change systematicGenerator P (rows b₁) (l (colFun (Sum.inl a₂))) j₁ j₂ = _
      rw [hcolFun_eq]
      change systematicGenerator P (rows b₁) (Fin.castAdd r (rowsS a₂)) j₁ j₂ = _
      have hne : rows b₁ ≠ rowsS a₂ := (hdisj a₂ b₁).symm
      simp [hne]
    · change systematicGenerator P (rows b₁) (l (colFun (Sum.inr b₂))) j₁ j₂ = _
      rw [hcolFun_eq]
      change systematicGenerator P (rows b₁) (Fin.natAdd k (cols b₂)) j₁ j₂ = _
      simp
  rw [hblocks, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul, ← Matrix.isUnit_iff_isUnit_det]

/-- **Block-Cauchy submatrix criterion for systematic MDS array codes**: `systematicGenerator P`
is an MDS array code if and only if for every `t : ℕ` and every pair of row/column order
embeddings `rows : Fin t ↪o Fin k` and `cols : Fin t ↪o Fin r`, the flattened `t × t` block
submatrix `blockFlatten (P.submatrix rows cols)` is invertible. -/
theorem isMDSArrayCode_systematicGenerator_iff {k r J : ℕ} {F : Type*} [Field F]
    (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) F)) :
    IsMDSArrayCode (systematicGenerator P) ↔
      ∀ (t : ℕ) (rows : Fin t ↪o Fin k) (cols : Fin t ↪o Fin r),
        IsUnit (blockFlatten (P.submatrix rows cols)) := by
  rw [isMDSArrayCode_iff_isUnit]
  constructor
  · intro h t rows cols
    let Rset : Finset (Fin k) := Finset.univ.image rows
    have hRcard : Rset.card = t := by
      rw [Finset.card_image_of_injective _ rows.injective, Finset.card_fin]
    let S : Finset (Fin k) := Rsetᶜ
    have hst : S.card + t = k := by
      have hc := Finset.card_add_card_compl Rset
      rw [Fintype.card_fin, hRcard] at hc
      dsimp only [S]
      omega
    let rowsS : Fin S.card ↪o Fin k := S.orderEmbOfFin rfl
    let T : Finset (Fin r) := Finset.univ.image cols
    have hTcard : T.card = t := by
      rw [Finset.card_image_of_injective _ cols.injective, Finset.card_fin]
    let L₁ : Finset (Fin (k + r)) := S.image (Fin.castAdd r)
    let L₂ : Finset (Fin (k + r)) := T.image (Fin.natAdd k)
    have hdisjL : Disjoint L₁ L₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hx2
      have h1 : (Fin.castAdd r i).val < k := i.isLt
      have h2 : k ≤ (Fin.natAdd k j).val := Nat.le_add_right k _
      omega
    let L : Finset (Fin (k + r)) := L₁ ∪ L₂
    have hLcard : L.card = k := by
      rw [Finset.card_union_of_disjoint hdisjL,
        Finset.card_image_of_injective _ (Fin.castAdd_injective k r),
        Finset.card_image_of_injective _ (Fin.natAdd_injective r k), hTcard, hst]
    let l : Fin k ↪o Fin (k + r) := L.orderEmbOfFin hLcard
    have hmemS : ∀ a : Fin S.card, Fin.castAdd r (rowsS a) ∈ Set.range l := by
      intro a
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem S rfl a)))
    have hmemT : ∀ b : Fin t, Fin.natAdd k (cols b) ∈ Set.range l := by
      intro b
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem cols (Finset.mem_univ b))))
    have hdisj : ∀ a b, rowsS a ≠ rows b := by
      intro a b hab
      have ha : rowsS a ∈ S := Finset.orderEmbOfFin_mem S rfl a
      have hb : rows b ∈ Rset := Finset.mem_image_of_mem rows (Finset.mem_univ b)
      rw [hab] at ha
      exact Finset.mem_compl.mp ha hb
    exact (isUnit_systematicGenerator_submatrix_iff P hst rowsS.injective rows.injective
      cols.injective hdisj hmemS hmemT).mp (h l)
  · intro h l
    let L : Finset (Fin (k + r)) := Finset.univ.image l
    have hLcard : L.card = k := by
      rw [Finset.card_image_of_injective _ l.injective, Finset.card_fin]
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ Fin.castAdd r i ∈ L
    let T : Finset (Fin r) := Finset.univ.filter fun j ↦ Fin.natAdd k j ∈ L
    have hL_eq : L = S.image (Fin.castAdd r) ∪ T.image (Fin.natAdd k) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, S, T, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · exact Fin.addCases
          (motive := fun y ↦ y ∈ L →
            (∃ i, Fin.castAdd r i ∈ L ∧ Fin.castAdd r i = y) ∨
              ∃ j, Fin.natAdd k j ∈ L ∧ Fin.natAdd k j = y)
          (fun i hi ↦ Or.inl ⟨i, hi, rfl⟩)
          (fun j hj ↦ Or.inr ⟨j, hj, rfl⟩) x
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    have hdisjL : Disjoint (S.image (Fin.castAdd r)) (T.image (Fin.natAdd k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hx2
      have h1 : (Fin.castAdd r i).val < k := i.isLt
      have h2 : k ≤ (Fin.natAdd k j).val := Nat.le_add_right k _
      omega
    have hLcard2 : L.card = S.card + T.card := by
      rw [hL_eq, Finset.card_union_of_disjoint hdisjL,
        Finset.card_image_of_injective _ (Fin.castAdd_injective k r),
        Finset.card_image_of_injective _ (Fin.natAdd_injective r k)]
    have hST : S.card + T.card = k := by omega
    have hSc : Sᶜ.card = T.card := by
      have hc := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at hc
      omega
    let rowsS : Fin S.card ↪o Fin k := S.orderEmbOfFin rfl
    let rows : Fin T.card ↪o Fin k := Sᶜ.orderEmbOfFin hSc
    let cols : Fin T.card ↪o Fin r := T.orderEmbOfFin rfl
    have hdisj : ∀ a b, rowsS a ≠ rows b := by
      intro a b hab
      have ha : rowsS a ∈ S := Finset.orderEmbOfFin_mem S rfl a
      have hb : rows b ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ hSc b
      rw [hab] at ha
      exact Finset.mem_compl.mp hb ha
    have hmemS : ∀ a, Fin.castAdd r (rowsS a) ∈ Set.range l := by
      intro a
      have ha : rowsS a ∈ S := Finset.orderEmbOfFin_mem S rfl a
      have hmemL : Fin.castAdd r (rowsS a) ∈ L := (Finset.mem_filter.mp ha).2
      simpa [L] using hmemL
    have hmemT : ∀ b, Fin.natAdd k (cols b) ∈ Set.range l := by
      intro b
      have hb : cols b ∈ T := Finset.orderEmbOfFin_mem T rfl b
      have hmemL : Fin.natAdd k (cols b) ∈ L := (Finset.mem_filter.mp hb).2
      simpa [L] using hmemL
    exact (isUnit_systematicGenerator_submatrix_iff P hST rowsS.injective rows.injective
      cols.injective hdisj hmemS hmemT).mpr (h T.card rows cols)

/-! ### Specializations for `t = 1`, `r = 1`, and `r = 2` -/

private lemma isUnit_blockFlatten_fin_one_iff {J : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin 1) (Fin 1) (Matrix (Fin J) (Fin J) R)) :
    IsUnit (blockFlatten M) ↔ IsUnit (M 0 0) := by
  let e : Fin J ≃ Fin 1 × Fin J :=
    { toFun := fun a ↦ (0, a)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, _⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl }
  have hsub : (blockFlatten M).submatrix e e = M 0 0 := by
    ext a b
    rfl
  rw [← isUnit_submatrix_equiv (blockFlatten M) e e, hsub]

/-- Specialization of the block-Cauchy condition at order `t = 1`: all `1 × 1` flattened block
submatrices of `P` are invertible if and only if every individual parity block `P i j` is
invertible. -/
theorem forall_fin_one_isUnit_blockFlatten_iff {k r J : ℕ} {F : Type*} [Field F]
    (P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) F)) :
    (∀ (rows : Fin 1 ↪o Fin k) (cols : Fin 1 ↪o Fin r),
      IsUnit (blockFlatten (P.submatrix rows cols))) ↔
      ∀ (i : Fin k) (j : Fin r), IsUnit (P i j) := by
  constructor
  · intro h i j
    let rEmb : Fin 1 ↪o Fin k :=
      OrderEmbedding.ofStrictMono (fun _ ↦ i) (fun a b hab ↦ by omega)
    let cEmb : Fin 1 ↪o Fin r :=
      OrderEmbedding.ofStrictMono (fun _ ↦ j) (fun a b hab ↦ by omega)
    exact (isUnit_blockFlatten_fin_one_iff (P.submatrix rEmb cEmb)).mp (h rEmb cEmb)
  · intro h rows cols
    exact (isUnit_blockFlatten_fin_one_iff (P.submatrix rows cols)).mpr (h (rows 0) (cols 0))

/-- In any systematic MDS array code, every individual `J × J` parity block `P i j` is
invertible. -/
theorem IsMDSArrayCode.isUnit_entry {k r J : ℕ} {F : Type*} [Field F]
    {P : Matrix (Fin k) (Fin r) (Matrix (Fin J) (Fin J) F)}
    (h : IsMDSArrayCode (systematicGenerator P)) (i : Fin k) (j : Fin r) :
    IsUnit (P i j) :=
  (forall_fin_one_isUnit_blockFlatten_iff P).mp
    ((isMDSArrayCode_systematicGenerator_iff P).mp h 1) i j

/-- Single-parity specialization (`r = 1`): `systematicGenerator P` is MDS if and only if every
parity block `P i 0` (`i : Fin k`) is invertible. -/
theorem isMDSArrayCode_systematicGenerator_fin_one_iff {k J : ℕ} {F : Type*} [Field F]
    (P : Matrix (Fin k) (Fin 1) (Matrix (Fin J) (Fin J) F)) :
    IsMDSArrayCode (systematicGenerator P) ↔ ∀ i : Fin k, IsUnit (P i 0) := by
  rw [isMDSArrayCode_systematicGenerator_iff]
  constructor
  · intro h i
    exact (forall_fin_one_isUnit_blockFlatten_iff P).mp (h 1) i 0
  · intro h t rows cols
    have ht : t ≤ 1 := by
      have hcard := Fintype.card_le_of_injective cols cols.injective
      simpa using hcard
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · rw [Matrix.isUnit_iff_isUnit_det]
      simp
    · refine (forall_fin_one_isUnit_blockFlatten_iff P).mpr (fun i j ↦ ?_) rows cols
      rw [Subsingleton.elim j 0]
      exact h i

/-- Double-parity specialization (`r = 2`): `systematicGenerator P` is MDS if and only if every
individual parity block `P i j` is invertible and every `2 × 2` parity block submatrix for
`i₁ < i₂` flattens to an invertible scalar matrix. -/
theorem isMDSArrayCode_systematicGenerator_fin_two_iff {k J : ℕ} {F : Type*} [Field F]
    (P : Matrix (Fin k) (Fin 2) (Matrix (Fin J) (Fin J) F)) :
    IsMDSArrayCode (systematicGenerator P) ↔
      (∀ (i : Fin k) (j : Fin 2), IsUnit (P i j)) ∧
        ∀ i₁ i₂ : Fin k, i₁ < i₂ →
          IsUnit (blockFlatten (Matrix.of ![![P i₁ 0, P i₁ 1], ![P i₂ 0, P i₂ 1]])) := by
  rw [isMDSArrayCode_systematicGenerator_iff]
  constructor
  · intro h
    refine ⟨(forall_fin_one_isUnit_blockFlatten_iff P).mp (h 1), fun i₁ i₂ hi ↦ ?_⟩
    let rows : Fin 2 ↪o Fin k :=
      OrderEmbedding.ofStrictMono ![i₁, i₂] (fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact absurd hab (lt_irrefl _)
        · exact hi
        · exact absurd hab (not_lt_of_gt Fin.zero_lt_one)
        · exact absurd hab (lt_irrefl _))
    let cols : Fin 2 ↪o Fin 2 := (OrderIso.refl (Fin 2)).toOrderEmbedding
    have hsub : P.submatrix rows cols = Matrix.of ![![P i₁ 0, P i₁ 1], ![P i₂ 0, P i₂ 1]] := by
      ext a b x y
      change P (![i₁, i₂] a) b x y =
        Matrix.of ![![P i₁ 0, P i₁ 1], ![P i₂ 0, P i₂ 1]] a b x y
      fin_cases a <;> fin_cases b <;> rfl
    rw [← hsub]
    exact h 2 rows cols
  · rintro ⟨h1, h2⟩ t rows cols
    have ht : t ≤ 2 := by
      have hcard := Fintype.card_le_of_injective cols cols.injective
      simpa using hcard
    match t with
    | 0 =>
      rw [Matrix.isUnit_iff_isUnit_det]
      simp
    | 1 =>
      exact (forall_fin_one_isUnit_blockFlatten_iff P).mpr h1 rows cols
    | 2 =>
      have hc01 : cols 0 < cols 1 := cols.strictMono Fin.zero_lt_one
      have hc0 : cols 0 = 0 := by ext; omega
      have hc1 : cols 1 = 1 := by ext; omega
      have hsub : P.submatrix rows cols =
          Matrix.of ![![P (rows 0) 0, P (rows 0) 1], ![P (rows 1) 0, P (rows 1) 1]] := by
        ext a b x y
        fin_cases a <;> fin_cases b <;> simp [hc0, hc1]
      rw [hsub]
      exact h2 (rows 0) (rows 1) (rows.strictMono Fin.zero_lt_one)
    | t + 3 => omega

/-- Block row reduction for a `2 × 2` block matrix whose first column repeats an invertible block
`P₀`: `![![P₀, A], ![P₀, B]]` flattens to an invertible matrix if and only if `B - A` is
invertible. -/
theorem isUnit_blockFlatten_pair_const_left_iff {J : ℕ} {R : Type*} [CommRing R]
    {P₀ : Matrix (Fin J) (Fin J) R} (hP₀ : IsUnit P₀) (A B : Matrix (Fin J) (Fin J) R) :
    IsUnit (blockFlatten (Matrix.of ![![P₀, A], ![P₀, B]])) ↔ IsUnit (B - A) := by
  let L : Matrix (Fin 2) (Fin 2) (Matrix (Fin J) (Fin J) R) := Matrix.of ![![1, 0], ![-1, 1]]
  let Linv : Matrix (Fin 2) (Fin 2) (Matrix (Fin J) (Fin J) R) := Matrix.of ![![1, 0], ![1, 1]]
  have hLL : L * Linv = 1 := by
    ext i j a b
    fin_cases i <;> fin_cases j <;> simp [L, Linv]
  have hLinvL : Linv * L = 1 := by
    ext i j a b
    fin_cases i <;> fin_cases j <;> simp [L, Linv]
  let uL : (Matrix (Fin 2 × Fin J) (Fin 2 × Fin J) R)ˣ :=
    { val := blockFlatten L
      inv := blockFlatten Linv
      val_inv := by rw [← blockFlatten_mul, hLL, blockFlatten_one]
      inv_val := by rw [← blockFlatten_mul, hLinvL, blockFlatten_one] }
  let M : Matrix (Fin 2) (Fin 2) (Matrix (Fin J) (Fin J) R) := Matrix.of ![![P₀, A], ![P₀, B]]
  have hLM : L * M = Matrix.of ![![P₀, A], ![0, B - A]] := by
    ext i j a b
    fin_cases i <;> fin_cases j <;> simp [L, M, sub_eq_add_neg, add_comm]
  have hu : IsUnit (blockFlatten M) ↔ IsUnit (blockFlatten (L * M)) := by
    rw [blockFlatten_mul]
    exact (Units.isUnit_units_mul uL (blockFlatten M)).symm
  rw [hu, hLM]
  let e : Fin J ⊕ Fin J ≃ Fin 2 × Fin J :=
    { toFun := Sum.elim (fun a ↦ (0, a)) (fun a ↦ (1, a))
      invFun := fun ⟨i, a⟩ ↦ if i = 0 then Sum.inl a else Sum.inr a
      left_inv := by rintro (a | a) <;> simp
      right_inv := by rintro ⟨i, a⟩; fin_cases i <;> simp }
  rw [← isUnit_submatrix_equiv _ e e]
  have hfb : (blockFlatten (Matrix.of ![![P₀, A], ![0, B - A]])).submatrix e e =
      Matrix.fromBlocks P₀ A 0 (B - A) := by
    ext (a₁ | a₁) (a₂ | a₂) <;> rfl
  have hdet0 : IsUnit P₀.det := (Matrix.isUnit_iff_isUnit_det P₀).mp hP₀
  rw [hfb, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, ← hdet0.unit_spec,
    Units.isUnit_units_mul hdet0.unit (B - A).det, ← Matrix.isUnit_iff_isUnit_det]

/-- Constant-first-column double-parity criterion (`r = 2`, `1 ≤ k`, `P i 0 = P₀`):
`systematicGenerator P` is MDS if and only if `P₀` is invertible, every `P i 1` is invertible, and
every difference `P i₂ 1 - P i₁ 1` (`i₁ < i₂`) is invertible. -/
theorem isMDSArrayCode_systematicGenerator_fin_two_const_iff {k J : ℕ} {F : Type*} [Field F]
    (hk : 1 ≤ k) {P : Matrix (Fin k) (Fin 2) (Matrix (Fin J) (Fin J) F)}
    {P₀ : Matrix (Fin J) (Fin J) F} (hP₀ : ∀ i : Fin k, P i 0 = P₀) :
    IsMDSArrayCode (systematicGenerator P) ↔
      IsUnit P₀ ∧ (∀ i : Fin k, IsUnit (P i 1)) ∧
        ∀ i₁ i₂ : Fin k, i₁ < i₂ → IsUnit (P i₂ 1 - P i₁ 1) := by
  rw [isMDSArrayCode_systematicGenerator_fin_two_iff]
  let i₀ : Fin k := ⟨0, hk⟩
  have hfirst : (∀ (i : Fin k) (j : Fin 2), IsUnit (P i j)) ↔
      IsUnit P₀ ∧ ∀ i : Fin k, IsUnit (P i 1) := by
    constructor
    · intro h
      exact ⟨hP₀ i₀ ▸ h i₀ 0, fun i ↦ h i 1⟩
    · rintro ⟨hu0, hu1⟩ i j
      fin_cases j
      · simpa [hP₀ i] using hu0
      · exact hu1 i
  rw [hfirst]
  constructor
  · rintro ⟨⟨hu0, hu1⟩, h2⟩
    refine ⟨hu0, hu1, fun i₁ i₂ hi ↦ ?_⟩
    have h2' := h2 i₁ i₂ hi
    rw [hP₀ i₁, hP₀ i₂, isUnit_blockFlatten_pair_const_left_iff hu0] at h2'
    exact h2'
  · rintro ⟨hu0, hu1, h2⟩
    refine ⟨⟨hu0, hu1⟩, fun i₁ i₂ hi ↦ ?_⟩
    rw [hP₀ i₁, hP₀ i₂, isUnit_blockFlatten_pair_const_left_iff hu0]
    exact h2 i₁ i₂ hi

/-! ### Concrete positive and negative array code witnesses (`J = 2`) -/

/-- Binary companion block `![![0, 1], ![1, 1]]` of `X^2 + X + 1` over `ZMod 2`, generating a
systematic `k = 2, r = 2` (`n = 4`) MDS array code at sub-packetization `J = 2`. -/
def binaryCompanionParity : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  Matrix.of ![![1, 1], ![1, Matrix.of ![![(0 : ZMod 2), 1], ![1, 1]]]]

/-- `systematicGenerator binaryCompanionParity` is a genuine `k = 2, n = 4, J = 2` MDS array code
over `ZMod 2`. -/
theorem isMDSArrayCode_binaryCompanionParity :
    IsMDSArrayCode (systematicGenerator binaryCompanionParity) := by
  have hP₀ : ∀ i : Fin 2, binaryCompanionParity i 0 = 1 := by
    intro i
    fin_cases i <;> rfl
  rw [isMDSArrayCode_systematicGenerator_fin_two_const_iff (by omega) hP₀]
  refine ⟨isUnit_one, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isUnit_one
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      decide
  · intro i₁ i₂ hi
    fin_cases i₁ <;> fin_cases i₂
    · simp at hi
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      decide
    · simp at hi
    · simp at hi

/-- Non-vacuity witness over `ZMod 2` at sub-packetization `J = 2`: there exists a systematic
`2 × 4` MDS array code over `ZMod 2` (even though no `[4, 2, 3]_2` scalar MDS code exists). -/
theorem exists_isMDSArrayCode_zmod_two_fin_two :
    ∃ K : Matrix (Fin 2) (Fin (2 + 2)) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsSystematicArrayCode K ∧ IsMDSArrayCode K :=
  ⟨systematicGenerator binaryCompanionParity,
    isSystematicArrayCode_systematicGenerator _,
    isMDSArrayCode_binaryCompanionParity⟩

/-- Non-vacuity witness over `ZMod 3` at sub-packetization `J = 2`: there exists a systematic
`2 × 4` MDS array code over `ZMod 3` with non-scalar parity blocks. -/
theorem exists_isMDSArrayCode_zmod_three_fin_two :
    ∃ K : Matrix (Fin 2) (Fin (2 + 2)) (Matrix (Fin 2) (Fin 2) (ZMod 3)),
      IsSystematicArrayCode K ∧ IsMDSArrayCode K := by
  let R₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![0, -1], ![1, 0]]
  let P : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    Matrix.of ![![1, 1], ![1, R₂]]
  refine ⟨systematicGenerator P, isSystematicArrayCode_systematicGenerator P, ?_⟩
  have hP₀ : ∀ i : Fin 2, P i 0 = 1 := by
    intro i
    fin_cases i <;> rfl
  rw [isMDSArrayCode_systematicGenerator_fin_two_const_iff (by omega) hP₀]
  refine ⟨isUnit_one, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isUnit_one
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      decide
  · intro i₁ i₂ hi
    fin_cases i₁ <;> fin_cases i₂
    · simp at hi
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      decide
    · simp at hi
    · simp at hi

/-- Non-tautology witness over `ZMod 2` at sub-packetization `J = 2`: a systematic `2 × 4` array
code whose individual `2 × 2` parity blocks are all invertible (`= 1`) can still fail to be
MDS. -/
theorem exists_not_isMDSArrayCode_zmod_two_fin_two :
    ∃ P : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      (∀ i j, IsUnit (P i j)) ∧ ¬ IsMDSArrayCode (systematicGenerator P) := by
  let P : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Matrix.of ![![1, 1], ![1, 1]]
  refine ⟨P, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> exact isUnit_one
  · have hP₀ : ∀ i : Fin 2, P i 0 = 1 := by
      intro i
      fin_cases i <;> rfl
    rw [isMDSArrayCode_systematicGenerator_fin_two_const_iff (by omega) hP₀]
    rintro ⟨-, -, hdiff⟩
    have h01 := hdiff 0 1 Fin.zero_lt_one
    have hzero : P 1 1 - P 0 1 = 0 := by
      change (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - 1 = 0
      exact sub_self 1
    rw [hzero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h01
    exact h01 (by decide)

end ArrayCode
