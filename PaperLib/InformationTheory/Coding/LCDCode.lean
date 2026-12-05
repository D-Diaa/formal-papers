/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.GaloisCyclic
public import PaperLib.InformationTheory.Coding.HermitianDual
public import TauCeti.InformationTheory.Coding.Reindex

import PaperLib.InformationTheory.EntanglementAssistedCode.LinearCodeHull

/-!
# Linear Complementary Dual (LCD) Codes: Euclidean, Galois, and Hermitian

This module develops Linear Complementary Dual (LCD) linear codes over commutative semirings and
fields unconditionally under standard Lean axioms on top of the canonical `Submodule.IsLCD`,
`Submodule.IsGaloisLCD`, `FiniteField.qFrobeniusEquiv`, and `Submodule.hermitianDual` APIs:

1. **Canonical quadratic Frobenius conjugation**: for any finite field `K` of cardinality `q ^ 2`,
   `CodingTheory.frobeniusQuadEquiv hK : K ≃+* K` wraps `FiniteField.qFrobeniusEquiv K q hK`
   with implicit `q`, together with `frobeniusQuadEquiv_apply`, `frobeniusQuadEquiv_involutive`,
   `frobeniusQuadEquiv_symm`, `pow_sq_eq_self_of_natCard_eq_sq`, and `add_pow_of_natCard_eq_sq`.
2. **Hermitian matrix duality**: `Submodule.hermitianDual_range_vecMulLinear` and
   `Submodule.range_vecMulLinear_eq_iff_ker_map_eq_hermitianDual` link generator matrices to
   `Submodule.hermitianDual q hK`.
3. **Galois, Euclidean, and Hermitian LCD codes**: Gram determinant criteria
   `(G * (G.map σ)ᵀ).det ≠ 0` on `Submodule.IsGaloisLCD`, the Euclidean predicate
   `Submodule.IsEuclideanLCD` bridged to `Submodule.IsLCD` (plus parity-check Gram and subfield
   lifting), and the Hermitian predicate `Submodule.IsHermitianLCD` over `𝔽_{q²}` (plus Gram
   criteria without prior row-independence assumptions).
4. **Equivalence invariance and repetition-code witnesses**: permutation-equivalence invariance for
   Galois, Euclidean, and Hermitian LCD codes, constant-norm monomial scaling invariance, and
   repetition-code characterizations with positive and negative witnesses over `ZMod 3` and
   `GaloisField 2 2`.

## Main definitions

* `CodingTheory.frobeniusQuadEquiv`: canonical quadratic Frobenius conjugation `x ↦ x ^ q` on a
  finite field of cardinality `q ^ 2`.
* `Submodule.IsEuclideanLCD`: Euclidean Linear Complementary Dual predicate (`C.IsLCD`).
* `Submodule.IsHermitianLCD`: Hermitian Linear Complementary Dual predicate over `𝔽_{q²}`.

## Main results

* `Submodule.hermitianDual_range_vecMulLinear`,
  `Submodule.range_vecMulLinear_eq_iff_ker_map_eq_hermitianDual`: generator--parity-check duality
  for Hermitian dual codes.
* `Submodule.isGaloisLCD_iff_galoisDual_of_involutive`,
  `Submodule.isGaloisLCD_iff_det_mul_transpose_map_ne_zero`,
  `Submodule.linearIndependent_and_isGaloisLCD_of_det_mul_transpose_map_ne_zero`: twisted Gram
  determinant criteria for Galois LCD codes.
* `Submodule.isEuclideanLCD_iff_isCompl`,
  `Submodule.isEuclideanLCD_iff_det_mul_transpose_ne_zero`,
  `Submodule.isEuclideanLCD_iff_det_parityCheck_mul_transpose_ne_zero`,
  `Submodule.isEuclideanLCD_generatedBy_map_of_det_ne_zero`: complementarity, Massey's Gram
  determinant criteria, and subfield lifting for Euclidean LCD codes.
* `Submodule.isHermitianLCD_iff_isCompl`,
  `Submodule.isHermitianLCD_iff_det_mul_transpose_pow_ne_zero`,
  `Submodule.linearIndependent_and_isHermitianLCD_of_det_mul_transpose_pow_ne_zero`:
  complementarity and Gram determinant criteria for Hermitian LCD codes.
* `TauCeti.IsPermutationEquivalent.isGaloisLCD_iff`,
  `TauCeti.IsPermutationEquivalent.isEuclideanLCD_iff`,
  `TauCeti.IsPermutationEquivalent.isHermitianLCD_iff`,
  `CodingTheory.isGaloisLCD_map_monomialEquiv_iff_of_const`,
  `CodingTheory.isEuclideanLCD_repetitionCode_iff`,
  `CodingTheory.isHermitianLCD_repetitionCode_iff`: invariance and repetition-code criteria.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7, Zbl 1099.94030.
* J. L. Massey, *Linear codes with complementary duals*, Discrete Mathematics 106–107 (1992),
  337–342, doi:10.1016/0012-365x(92)90563-u.
* C. Carlet, S. Mesnager, C. Tang, Y. Qi, and R. Pellikaan, *Linear Codes Over `𝔽_q` Are
  Equivalent to LCD Codes for `q > 3`*, IEEE Transactions on Information Theory 64 (2018), no. 4,
  3010–3017, doi:10.1109/tit.2018.2789347, arXiv:1707.08856.
* J. Qian and L. Zhang, *On MDS linear complementary dual codes and entanglement-assisted quantum
  codes*, Designs, Codes and Cryptography 86 (2018), 1565–1572, doi:10.1007/s10623-017-0413-x.

## Tags

LCD codes, Galois dual, Hermitian dual, Gram matrix, coding theory
-/

public section

noncomputable section

open Matrix Module

/-! ### Canonical quadratic Frobenius conjugation on `𝔽_{q²}` -/

namespace CodingTheory

open TauCeti

section FrobeniusQuad

/-- The canonical Frobenius conjugation automorphism `x ↦ x ^ q` on a finite field `K` of
cardinality `q ^ 2`. -/
def frobeniusQuadEquiv {K : Type*} [Field K] [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2) :
    K ≃+* K :=
  FiniteField.qFrobeniusEquiv K q hK

/-- Evaluation formula `frobeniusQuadEquiv hK x = x ^ q`. -/
@[simp, grind =]
theorem frobeniusQuadEquiv_apply {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) (x : K) : frobeniusQuadEquiv hK x = x ^ q :=
  FiniteField.qFrobeniusEquiv_apply hK x

/-- The quadratic Frobenius conjugation `frobeniusQuadEquiv hK` is involutive. -/
theorem frobeniusQuadEquiv_involutive {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) : Function.Involutive (frobeniusQuadEquiv hK) :=
  FiniteField.qFrobeniusEquiv_involutive hK

/-- The inverse of `frobeniusQuadEquiv hK` is itself. -/
@[simp]
theorem frobeniusQuadEquiv_symm {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) : (frobeniusQuadEquiv hK).symm = frobeniusQuadEquiv hK :=
  FiniteField.qFrobeniusEquiv_symm_eq hK

/-- Raising to the `q`-th power in a finite field of order `q ^ 2` is an involution. -/
theorem pow_sq_eq_self_of_natCard_eq_sq {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) (x : K) : (x ^ q) ^ q = x :=
  calc (x ^ q) ^ q
      = frobeniusQuadEquiv hK (frobeniusQuadEquiv hK x) := by simp
    _ = x := frobeniusQuadEquiv_involutive hK x

/-- Raising to the `q`-th power in a finite field of order `q ^ 2` is additive. -/
theorem add_pow_of_natCard_eq_sq {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) (x y : K) : (x + y) ^ q = x ^ q + y ^ q := by
  simpa only [frobeniusQuadEquiv_apply] using (frobeniusQuadEquiv hK).map_add x y

end FrobeniusQuad

end CodingTheory

/-! ### Hermitian generator–kernel duality and Galois, Euclidean, and Hermitian LCD criteria -/

namespace Submodule

open TauCeti CodingTheory

section HermitianDual

variable {K ι : Type*} [Field K] [Finite K] [Fintype ι] {q : ℕ}

/-- The Hermitian dual of the row space of `G` is the kernel of `G.map (· ^ q)`. -/
theorem hermitianDual_range_vecMulLinear (hK : Nat.card K = q ^ 2)
    {ρ : Type*} [Fintype ρ] (G : Matrix ρ ι K) :
    hermitianDual q hK (LinearMap.range G.vecMulLinear) =
      LinearMap.ker (G.map (frobeniusQuadEquiv hK)).mulVecLin := by
  rw [hermitianDual_def]
  exact RingEquiv.galoisDual_range_vecMulLinear_of_involutive _ (frobeniusQuadEquiv_involutive hK) G

/-- A matrix `G` generates `C` exactly when its entrywise conjugate checks `hermitianDual q hK C`.
-/
theorem range_vecMulLinear_eq_iff_ker_map_eq_hermitianDual (hK : Nat.card K = q ^ 2)
    {ρ : Type*} [Fintype ρ] (G : Matrix ρ ι K) (C : Submodule K (ι → K)) :
    LinearMap.range G.vecMulLinear = C ↔
      LinearMap.ker (G.map (frobeniusQuadEquiv hK)).mulVecLin = hermitianDual q hK C := by
  rw [hermitianDual_def]
  exact RingEquiv.range_vecMulLinear_eq_iff_ker_map_eq_galoisDual_of_involutive
    _ (frobeniusQuadEquiv_involutive hK) G C

end HermitianDual

section GaloisSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- Unfolded membership criterion for `Submodule.IsGaloisLCD`. -/
theorem isGaloisLCD_iff (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    IsGaloisLCD σ C ↔ ∀ x ∈ C, x ∈ σ.galoisDual C → x = 0 := by
  rw [isGaloisLCD_iff_inf_eq_bot, Submodule.eq_bot_iff]
  exact ⟨fun h x hx1 hx2 ↦ h x ⟨hx1, hx2⟩, fun h x ⟨hx1, hx2⟩ ↦ h x hx1 hx2⟩

end GaloisSemiring

section GaloisField

variable {K ι : Type*} [Field K] [Fintype ι]

/-- For an involutive automorphism `σ`, `C` is `σ`-Galois LCD if and only if its dual
`σ.galoisDual C` is `σ`-Galois LCD. -/
theorem isGaloisLCD_iff_galoisDual_of_involutive (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (C : Submodule K (ι → K)) :
    IsGaloisLCD σ C ↔ IsGaloisLCD σ (σ.galoisDual C) := by
  have hsymm : σ.symm = σ := DFunLike.coe_injective (hσ.leftInverse_iff.mp σ.left_inv)
  simpa only [hsymm] using isGaloisLCD_galoisDual_iff (σ := σ) (C := C).symm

private lemma mulVec_mul_transpose_map_apply {κ : Type*} [Fintype κ]
    (σ : K ≃+* K) (G : Matrix κ ι K) (b : κ → K) (r : κ) :
    ((G * (G.map σ)ᵀ) *ᵥ (σ ∘ b)) r = ∑ i, G r i * σ ((b ᵥ* G) i) := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Matrix.vecMul_apply, Matrix.col_apply,
    Function.comp_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma det_ne_zero_iff_forall_mulVec_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ K) : M.det ≠ 0 ↔ ∀ v : κ → K, M *ᵥ v = 0 → v = 0 := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨fun h v hv ↦ by by_contra hv0; exact h ⟨v, hv0, hv⟩,
    fun h ⟨v, hv0, hv⟩ ↦ hv0 (h v hv)⟩

private lemma vecMul_mem_galoisDual_iff {κ : Type*} [Fintype κ]
    (σ : K ≃+* K) (G : Matrix κ ι K) (b : κ → K) :
    b ᵥ* G ∈ σ.galoisDual G.generatedBy ↔ (G * (G.map σ)ᵀ) *ᵥ (σ ∘ b) = 0 := by
  rw [RingEquiv.mem_galoisDual]
  constructor
  · intro h
    ext r
    have hrow := h (G.row r) (G.row_mem_generatedBy r)
    simpa only [mulVec_mul_transpose_map_apply, Pi.zero_apply, Matrix.row_apply] using hrow
  · intro h x hx
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    have hcol : ∀ r, ∑ i, G r i * σ ((b ᵥ* G) i) = 0 := fun r ↦ by
      rw [← mulVec_mul_transpose_map_apply σ G b r]
      exact congrFun h r
    calc ∑ i, (a ᵥ* G) i * σ ((b ᵥ* G) i)
        = ∑ i, ∑ r, a r * (G r i * σ ((b ᵥ* G) i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r, a r * ∑ i, G r i * σ ((b ᵥ* G) i) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = 0 := by simp [hcol]

/-- **Matrix criterion for Galois LCD codes**: if `G` is a full-row-rank generator matrix of `C`,
then `C` is `σ`-Galois LCD if and only if the `κ × κ` twisted Gram matrix `G * (G.map σ)ᵀ` has
nonzero determinant. -/
theorem isGaloisLCD_iff_det_mul_transpose_map_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : K ≃+* K) {C : TauCeti.LinearCode K ι} {G : Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent K G.row) :
    IsGaloisLCD σ C ↔ (G * (G.map σ)ᵀ).det ≠ 0 := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  subst hG
  rw [isGaloisLCD_iff, det_ne_zero_iff_forall_mulVec_eq_zero]
  constructor
  · intro h v hv
    let b : κ → K := σ.symm ∘ v
    have hσb : σ ∘ b = v := by ext r; simp [b]
    rw [← hσb] at hv
    have hmem : b ᵥ* G ∈ σ.galoisDual G.generatedBy :=
      (vecMul_mem_galoisDual_iff σ G b).mpr hv
    have hb0 : b ᵥ* G = 0 := h (b ᵥ* G) (Matrix.mem_generatedBy_iff.mpr ⟨b, rfl⟩) hmem
    have hinv : b = 0 := (Matrix.vecMul_injective_iff.mpr hli) (by simpa using hb0)
    rw [← hσb, hinv]
    ext r
    simp
  · intro h x hx hxdual
    obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    have hmul : (G * (G.map σ)ᵀ) *ᵥ (σ ∘ b) = 0 :=
      (vecMul_mem_galoisDual_iff σ G b).mp hxdual
    have hσb0 : σ ∘ b = 0 := h (σ ∘ b) hmul
    have hb0 : b = 0 := by
      ext r
      exact σ.injective (by simpa using congrFun hσb0 r)
    simp [hb0]

/-- Sufficient Gram determinant criterion without a separate row-independence assumption: if `G`
generates `C` and `(G * (G.map σ)ᵀ).det ≠ 0`, then the rows of `G` are linearly independent and `C`
is `σ`-Galois LCD. -/
theorem linearIndependent_and_isGaloisLCD_of_det_mul_transpose_map_ne_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : K ≃+* K) {C : TauCeti.LinearCode K ι}
    {G : Matrix κ ι K} (hG : C.IsGeneratorMatrix G)
    (hdet : (G * (G.map σ)ᵀ).det ≠ 0) :
    LinearIndependent K G.row ∧ IsGaloisLCD σ C := by
  have hmul : ∀ v : κ → K, (G * (G.map σ)ᵀ) *ᵥ v = 0 → v = 0 :=
    (det_ne_zero_iff_forall_mulVec_eq_zero _).mp hdet
  have hli : LinearIndependent K G.row := by
    rw [← Matrix.vecMul_injective_iff, Function.Injective]
    intro b₁ b₂ hb
    have hsub : (b₁ - b₂) ᵥ* G = 0 := by
      rw [Matrix.sub_vecMul, hb, sub_self]
    have h0 : (G * (G.map σ)ᵀ) *ᵥ (σ ∘ (b₁ - b₂)) = 0 := by
      ext r
      rw [mulVec_mul_transpose_map_apply, hsub]
      simp
    have hσb := hmul (σ ∘ (b₁ - b₂)) h0
    ext r
    exact sub_eq_zero.mp (σ.injective (by simpa using congrFun hσb r))
  exact ⟨hli, (isGaloisLCD_iff_det_mul_transpose_map_ne_zero σ hG hli).mpr hdet⟩

/-- Sufficient Gram determinant criterion: if `G` generates `C` and `(G * (G.map σ)ᵀ).det ≠ 0`,
then `C` is `σ`-Galois LCD. -/
theorem isGaloisLCD_of_det_mul_transpose_map_ne_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : K ≃+* K) {C : TauCeti.LinearCode K ι}
    {G : Matrix κ ι K} (hG : C.IsGeneratorMatrix G)
    (hdet : (G * (G.map σ)ᵀ).det ≠ 0) :
    IsGaloisLCD σ C :=
  (linearIndependent_and_isGaloisLCD_of_det_mul_transpose_map_ne_zero σ hG hdet).2

end GaloisField

section EuclideanSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- A linear code `C ≤ ι → R` is **Euclidean Linear Complementary Dual (`IsEuclideanLCD`)** when
it is Euclidean LCD (`C.IsLCD`, i.e., `C ⊓ C.euclideanDual = ⊥`). -/
def IsEuclideanLCD (C : Submodule R (ι → R)) : Prop :=
  C.IsLCD

/-- Equivalence between `Submodule.IsEuclideanLCD` and `Submodule.IsLCD`. -/
theorem isEuclideanLCD_iff_isLCD (C : Submodule R (ι → R)) :
    IsEuclideanLCD C ↔ C.IsLCD :=
  Iff.rfl

/-- Defining equality for `Submodule.IsEuclideanLCD`. -/
theorem isEuclideanLCD_def (C : Submodule R (ι → R)) :
    IsEuclideanLCD C ↔ C ⊓ C.euclideanDual = ⊥ :=
  isLCD_iff_inf_eq_bot

/-- `C.IsEuclideanLCD` coincides with `Submodule.IsGaloisLCD (RingEquiv.refl R) C`. -/
theorem isEuclideanLCD_iff_isGaloisLCD_refl (C : Submodule R (ι → R)) :
    IsEuclideanLCD C ↔ IsGaloisLCD (RingEquiv.refl R) C :=
  isGaloisLCD_refl_iff.symm

/-- Unfolded dot-product criterion for `Submodule.IsEuclideanLCD`. -/
theorem isEuclideanLCD_iff (C : Submodule R (ι → R)) :
    IsEuclideanLCD C ↔ ∀ x ∈ C, (∀ y ∈ C, x ⬝ᵥ y = 0) → x = 0 := by
  rw [isEuclideanLCD_iff_isLCD, isLCD_iff_forall]
  simp_rw [dotProduct_comm]

/-- The zero code is Euclidean LCD. -/
@[simp]
theorem isEuclideanLCD_bot : IsEuclideanLCD (⊥ : Submodule R (ι → R)) :=
  isLCD_bot

/-- The whole word space is Euclidean LCD. -/
@[simp]
theorem isEuclideanLCD_top : IsEuclideanLCD (⊤ : Submodule R (ι → R)) :=
  isLCD_top

end EuclideanSemiring

section EuclideanField

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field, a code is Euclidean LCD if and only if `C ⊔ C.euclideanDual = ⊤`. -/
theorem isEuclideanLCD_iff_sup_eq_top (C : Submodule K (ι → K)) :
    IsEuclideanLCD C ↔ C ⊔ C.euclideanDual = ⊤ :=
  isLCD_iff_sup_euclideanDual_eq_top

/-- Over a field, a code is Euclidean LCD if and only if `IsCompl C C.euclideanDual`. -/
theorem isEuclideanLCD_iff_isCompl (C : Submodule K (ι → K)) :
    IsEuclideanLCD C ↔ IsCompl C C.euclideanDual :=
  isLCD_iff_isCompl

/-- A code is Euclidean LCD if and only if its Euclidean dual is Euclidean LCD. -/
theorem isEuclideanLCD_iff_isEuclideanLCD_euclideanDual (C : Submodule K (ι → K)) :
    IsEuclideanLCD C ↔ IsEuclideanLCD C.euclideanDual :=
  isLCD_euclideanDual_iff.symm

/-- **Massey's Euclidean LCD criterion (generator matrix)**: for a full-row-rank generator matrix
`G` of `C`, `C` is Euclidean LCD if and only if `(G * Gᵀ).det ≠ 0`. -/
theorem isEuclideanLCD_iff_det_mul_transpose_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : LinearCode K ι} {G : Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent K G.row) :
    IsEuclideanLCD C ↔ (G * Gᵀ).det ≠ 0 :=
  TauCeti.LinearCode.isLCD_iff_det_mul_transpose_ne_zero hG hli

/-- Sufficient Euclidean Gram determinant criterion: if `G` generates `C` and `(G * Gᵀ).det ≠ 0`,
then `G` has linearly independent rows and `C` is Euclidean LCD. -/
theorem linearIndependent_and_isEuclideanLCD_of_det_mul_transpose_ne_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ] {C : LinearCode K ι} {G : Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hdet : (G * Gᵀ).det ≠ 0) :
    LinearIndependent K G.row ∧ IsEuclideanLCD C := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  subst hG
  exact (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G).mp hdet

/-- Sufficient Euclidean Gram determinant criterion: if `G` generates `C` and `(G * Gᵀ).det ≠ 0`,
then `C` is Euclidean LCD. -/
theorem isEuclideanLCD_of_det_mul_transpose_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : LinearCode K ι} {G : Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hdet : (G * Gᵀ).det ≠ 0) :
    IsEuclideanLCD C :=
  (linearIndependent_and_isEuclideanLCD_of_det_mul_transpose_ne_zero hG hdet).2

/-- **Massey's Euclidean LCD criterion (parity-check matrix)**: for a full-row-rank parity-check
matrix `H` of `C`, `C` is Euclidean LCD if and only if `(H * Hᵀ).det ≠ 0`. -/
theorem isEuclideanLCD_iff_det_parityCheck_mul_transpose_ne_zero
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {C : LinearCode K ι} {H : Matrix ρ ι K}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent K H.row) :
    IsEuclideanLCD C ↔ (H * Hᵀ).det ≠ 0 := by
  rw [isEuclideanLCD_iff_isEuclideanLCD_euclideanDual]
  exact isEuclideanLCD_iff_det_mul_transpose_ne_zero
    (TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH) hli

/-- **Subfield lifting of Euclidean LCD matrices**: if a matrix `G` over `K` has `(G * Gᵀ).det ≠ 0`,
then under any field embedding `φ : K →+* L` the lifted matrix generates a Euclidean LCD code over
`L`. -/
theorem isEuclideanLCD_generatedBy_map_of_det_ne_zero {L : Type*} [Field L]
    (φ : K →+* L) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ ι K} (hdet : (G * Gᵀ).det ≠ 0) :
    IsEuclideanLCD (G.map φ).generatedBy := by
  apply isEuclideanLCD_of_det_mul_transpose_ne_zero (G.map φ).isGeneratorMatrix_generatedBy
  have hmul : (G.map φ) * (G.map φ)ᵀ = (G * Gᵀ).map φ := by
    ext r s
    simp [Matrix.mul_apply]
  have hmap : (G * Gᵀ).map φ = φ.mapMatrix (G * Gᵀ) := rfl
  rw [hmul, hmap, ← RingHom.map_det φ (G * Gᵀ)]
  exact fun h ↦ hdet ((map_eq_zero φ).mp h)

end EuclideanField

section Hermitian

variable {K ι : Type*} [Field K] [Finite K] [Fintype ι] {q : ℕ}

/-- A linear code `C ≤ ι → K` over a finite field `K` of cardinality `q ^ 2` is **Hermitian
Linear Complementary Dual (`IsHermitianLCD`)** when it is `(frobeniusQuadEquiv hK)`-Galois LCD
(i.e., `C ⊓ hermitianDual q hK C = ⊥`). -/
def IsHermitianLCD (hK : Nat.card K = q ^ 2) (C : Submodule K (ι → K)) : Prop :=
  C.IsGaloisLCD (frobeniusQuadEquiv hK)

/-- Defining equality for `Submodule.IsHermitianLCD`. -/
theorem isHermitianLCD_def (hK : Nat.card K = q ^ 2) (C : Submodule K (ι → K)) :
    IsHermitianLCD hK C ↔ C ⊓ hermitianDual q hK C = ⊥ := by
  rw [IsHermitianLCD, hermitianDual_def]
  exact isGaloisLCD_iff_inf_eq_bot

/-- `C.IsHermitianLCD hK` is Galois LCD for `CodingTheory.frobeniusQuadEquiv hK`. -/
theorem isHermitianLCD_iff_isGaloisLCD (hK : Nat.card K = q ^ 2) (C : Submodule K (ι → K)) :
    IsHermitianLCD hK C ↔ IsGaloisLCD (frobeniusQuadEquiv hK) C :=
  Iff.rfl

/-- Unfolded membership criterion for `Submodule.IsHermitianLCD`. -/
theorem isHermitianLCD_iff (hK : Nat.card K = q ^ 2) (C : Submodule K (ι → K)) :
    IsHermitianLCD hK C ↔ ∀ x ∈ C, (∀ y ∈ C, ∑ i, y i * x i ^ q = 0) → x = 0 := by
  rw [isHermitianLCD_iff_isGaloisLCD, isGaloisLCD_iff]
  simp only [RingEquiv.mem_galoisDual, frobeniusQuadEquiv_apply]

/-- The zero code is Hermitian LCD. -/
@[simp]
theorem isHermitianLCD_bot (hK : Nat.card K = q ^ 2) :
    IsHermitianLCD hK (⊥ : Submodule K (ι → K)) :=
  isGaloisLCD_bot _

/-- The whole word space is Hermitian LCD. -/
@[simp]
theorem isHermitianLCD_top (hK : Nat.card K = q ^ 2) :
    IsHermitianLCD hK (⊤ : Submodule K (ι → K)) :=
  isGaloisLCD_top _

/-- A code over `𝔽_{q²}` is Hermitian LCD if and only if `C ⊔ hermitianDual q hK C = ⊤`. -/
theorem isHermitianLCD_iff_sup_eq_top (hK : Nat.card K = q ^ 2) (C : Submodule K (ι → K)) :
    IsHermitianLCD hK C ↔ C ⊔ hermitianDual q hK C = ⊤ := by
  rw [isHermitianLCD_iff_isGaloisLCD, hermitianDual_def]
  exact isGaloisLCD_iff_sup_galoisDual_eq_top

/-- A code over `𝔽_{q²}` is Hermitian LCD if and only if `IsCompl C (hermitianDual q hK C)`. -/
theorem isHermitianLCD_iff_isCompl (hK : Nat.card K = q ^ 2) (C : Submodule K (ι → K)) :
    IsHermitianLCD hK C ↔ IsCompl C (hermitianDual q hK C) := by
  rw [isHermitianLCD_iff_isGaloisLCD, hermitianDual_def]
  exact isGaloisLCD_iff_isCompl

/-- A code over `𝔽_{q²}` is Hermitian LCD if and only if its Hermitian dual is Hermitian LCD. -/
theorem isHermitianLCD_iff_isHermitianLCD_hermitianDual (hK : Nat.card K = q ^ 2)
    (C : Submodule K (ι → K)) :
    IsHermitianLCD hK C ↔ IsHermitianLCD hK (hermitianDual q hK C) := by
  rw [isHermitianLCD_iff_isGaloisLCD, isHermitianLCD_iff_isGaloisLCD, hermitianDual_def]
  exact isGaloisLCD_iff_galoisDual_of_involutive _ (frobeniusQuadEquiv_involutive hK) C

/-- **Hermitian LCD criterion (generator matrix)**: for a full-row-rank generator matrix `G` of `C`,
`C` is Hermitian LCD if and only if `(G * (G.map (frobeniusQuadEquiv hK))ᵀ).det ≠ 0`
(equivalently `(G * (G.map (· ^ q))ᵀ).det ≠ 0`). -/
theorem isHermitianLCD_iff_det_mul_transpose_map_ne_zero (hK : Nat.card K = q ^ 2)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {C : LinearCode K ι} {G : Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent K G.row) :
    IsHermitianLCD hK C ↔ (G * (G.map (frobeniusQuadEquiv hK))ᵀ).det ≠ 0 :=
  isGaloisLCD_iff_det_mul_transpose_map_ne_zero _ hG hli

omit [Fintype ι] in
private lemma map_frobeniusQuadEquiv {κ : Type*} (hK : Nat.card K = q ^ 2)
    (G : Matrix κ ι K) :
    G.map (frobeniusQuadEquiv hK) = G.map (· ^ q) := by
  ext r i
  simp

/-- Entrywise power spelling of `Submodule.isHermitianLCD_iff_det_mul_transpose_map_ne_zero`. -/
theorem isHermitianLCD_iff_det_mul_transpose_pow_ne_zero (hK : Nat.card K = q ^ 2)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {C : LinearCode K ι} {G : Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent K G.row) :
    IsHermitianLCD hK C ↔ (G * (G.map (· ^ q))ᵀ).det ≠ 0 := by
  rw [isHermitianLCD_iff_det_mul_transpose_map_ne_zero hK hG hli, map_frobeniusQuadEquiv]

/-- Sufficient Hermitian Gram determinant criterion: if `G` generates `C` and
`(G * (G.map (· ^ q))ᵀ).det ≠ 0`, then `G` has linearly independent rows and `C` is Hermitian
LCD. -/
theorem linearIndependent_and_isHermitianLCD_of_det_mul_transpose_pow_ne_zero
    (hK : Nat.card K = q ^ 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : LinearCode K ι} {G : Matrix κ ι K} (hG : C.IsGeneratorMatrix G)
    (hdet : (G * (G.map (· ^ q))ᵀ).det ≠ 0) :
    LinearIndependent K G.row ∧ IsHermitianLCD hK C := by
  rw [← map_frobeniusQuadEquiv hK G] at hdet
  exact linearIndependent_and_isGaloisLCD_of_det_mul_transpose_map_ne_zero _ hG hdet

/-- Sufficient Hermitian Gram determinant criterion: if `G` generates `C` and
`(G * (G.map (· ^ q))ᵀ).det ≠ 0`, then `C` is Hermitian LCD. -/
theorem isHermitianLCD_of_det_mul_transpose_pow_ne_zero (hK : Nat.card K = q ^ 2)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {C : LinearCode K ι} {G : Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hdet : (G * (G.map (· ^ q))ᵀ).det ≠ 0) :
    IsHermitianLCD hK C :=
  (linearIndependent_and_isHermitianLCD_of_det_mul_transpose_pow_ne_zero hK hG hdet).2

end Hermitian

end Submodule

/-! ### Permutation invariance and isometric monomial scaling -/

namespace TauCeti.IsPermutationEquivalent

open CodingTheory

section PermutationInvariance

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]

/-- Permutation equivalence preserves the `σ`-Galois LCD property for every ring automorphism
`σ`. -/
theorem isGaloisLCD_iff (σ : R ≃+* R)
    {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : TauCeti.IsPermutationEquivalent C D) :
    Submodule.IsGaloisLCD σ C ↔ Submodule.IsGaloisLCD σ D := by
  rw [TauCeti.isPermutationEquivalent_iff] at h
  obtain ⟨e, rfl⟩ := h
  rw [Submodule.isGaloisLCD_iff_inf_eq_bot, Submodule.isGaloisLCD_iff_inf_eq_bot,
    PaperLib.LinearCode.galoisDual_map_funCongrLeft,
    ← Submodule.map_inf (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))
      (LinearEquiv.funCongrLeft R R e.symm).injective]
  exact (Submodule.map_eq_bot_iff (e := LinearEquiv.funCongrLeft R R e.symm)).symm

/-- Permutation equivalence preserves the Euclidean LCD property. -/
theorem isEuclideanLCD_iff
    {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : TauCeti.IsPermutationEquivalent C D) :
    C.IsEuclideanLCD ↔ D.IsEuclideanLCD := by
  rw [Submodule.isEuclideanLCD_iff_isGaloisLCD_refl,
    Submodule.isEuclideanLCD_iff_isGaloisLCD_refl]
  exact h.isGaloisLCD_iff (RingEquiv.refl R)

/-- Permutation equivalence preserves the Hermitian LCD property over `𝔽_{q²}`. -/
theorem isHermitianLCD_iff {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) {C : Submodule K (ι → K)} {D : Submodule K (κ → K)}
    (h : TauCeti.IsPermutationEquivalent C D) :
    C.IsHermitianLCD hK ↔ D.IsHermitianLCD hK :=
  h.isGaloisLCD_iff (frobeniusQuadEquiv hK)

end PermutationInvariance

end TauCeti.IsPermutationEquivalent

namespace CodingTheory

open TauCeti

section MonomialInvariance

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]

/-- Coordinate reindexing preserves the Euclidean LCD property. -/
@[simp]
theorem isEuclideanLCD_reindex_iff (C : LinearCode K ι) (e : κ ≃ ι) :
    (reindex C e).IsEuclideanLCD ↔ C.IsEuclideanLCD :=
  (isPermutationEquivalent_reindex C e).isEuclideanLCD_iff

private theorem galoisDual_map_monomialEquiv_of_const
    (σ : K ≃+* K) (C : Submodule K (ι → K)) (u : ι → Kˣ) (e : ι ≃ κ) {c : K} (hc : c ≠ 0)
    (hu : ∀ i, (u i : K) * σ (u i : K) = c) :
    σ.galoisDual (C.map (monomialEquiv u e : (ι → K) →ₗ[K] (κ → K))) =
      (σ.galoisDual C).map (monomialEquiv u e : (ι → K) →ₗ[K] (κ → K)) := by
  ext y
  rw [RingEquiv.mem_galoisDual, Submodule.mem_map_equiv, RingEquiv.mem_galoisDual]
  constructor
  · intro hy x hx
    have h0 := hy (monomialEquiv u e x) (Submodule.mem_map_of_mem hx)
    have hsum : c * ∑ i, x i * σ ((monomialEquiv u e).symm y i) =
        ∑ j, (monomialEquiv u e x) j * σ (y j) := by
      rw [← Equiv.sum_comp e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [monomialEquiv_apply, monomialEquiv_symm_apply, Equiv.symm_apply_apply]
      calc c * (x i * σ (↑(u i)⁻¹ * y (e i)))
          = ((u i : K) * σ (u i : K)) * (x i * (σ ↑(u i)⁻¹ * σ (y (e i)))) := by
            rw [hu i, map_mul]
        _ = (u i : K) * x i * (σ (u i : K) * σ ↑(u i)⁻¹) * σ (y (e i)) := by ring
        _ = (u i : K) * x i * σ ((u i : K) * ↑(u i)⁻¹) * σ (y (e i)) := by rw [← map_mul]
        _ = (u i : K) * x i * σ (y (e i)) := by simp
    exact mul_left_cancel₀ hc (hsum.trans h0 |>.trans (mul_zero c).symm)
  · intro hy x' hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    have h0 := hy x hx
    rw [← Equiv.sum_comp e]
    calc ∑ i, (monomialEquiv u e x) (e i) * σ (y (e i))
        = ∑ i, ((u i : K) * σ (u i : K)) * (x i * σ ((monomialEquiv u e).symm y i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [monomialEquiv_apply, monomialEquiv_symm_apply, Equiv.symm_apply_apply, map_mul]
          have hmul : σ (u i : K) * σ ↑(u i)⁻¹ = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          calc (u i : K) * x i * σ (y (e i))
              = (u i : K) * (σ (u i : K) * σ ↑(u i)⁻¹) * x i * σ (y (e i)) := by
                rw [hmul, mul_one]
            _ = ((u i : K) * σ (u i : K)) * (x i * (σ ↑(u i)⁻¹ * σ (y (e i)))) := by ring
      _ = c * ∑ i, x i * σ ((monomialEquiv u e).symm y i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hu i]
      _ = 0 := by rw [h0, mul_zero]

/-- **Isometric monomial scaling preserves Galois LCD**: a monomial transformation `monomialEquiv
u e` satisfying `(u i : K) * σ (u i : K) = c` for a nonzero constant `c` preserves
`Submodule.IsGaloisLCD σ`. In particular, signed coordinate changes (`u i = ±1`) preserve Euclidean
LCD. -/
theorem isGaloisLCD_map_monomialEquiv_iff_of_const (σ : K ≃+* K)
    {C : Submodule K (ι → K)} (u : ι → Kˣ) (e : ι ≃ κ) {c : K} (hc : c ≠ 0)
    (hu : ∀ i, (u i : K) * σ (u i : K) = c) :
    Submodule.IsGaloisLCD σ (C.map (monomialEquiv u e : (ι → K) →ₗ[K] (κ → K))) ↔
      Submodule.IsGaloisLCD σ C := by
  rw [Submodule.isGaloisLCD_iff_inf_eq_bot, Submodule.isGaloisLCD_iff_inf_eq_bot,
    galoisDual_map_monomialEquiv_of_const σ C u e hc hu,
    ← Submodule.map_inf (monomialEquiv u e : (ι → K) →ₗ[K] (κ → K))
      (monomialEquiv u e).injective]
  exact Submodule.map_eq_bot_iff (e := monomialEquiv u e)

end MonomialInvariance

/-! ### Repetition-code criteria and concrete positive/negative witnesses -/

section RepetitionAndWitnesses

/-- Over a nonempty coordinate set, `repetitionCode K ι` is Euclidean LCD if and only if the length
`Fintype.card ι` is nonzero in `K`. -/
theorem isEuclideanLCD_repetitionCode_iff {K ι : Type*} [Field K] [Fintype ι] [Nonempty ι] :
    (repetitionCode K ι).IsEuclideanLCD ↔ (Fintype.card ι : K) ≠ 0 :=
  TauCeti.isLCD_repetitionCode_iff

/-- Over a nonempty coordinate set, `repetitionCode K ι` is Hermitian LCD over `𝔽_{q²}` if and
only if the length `Fintype.card ι` is nonzero in `K`. -/
theorem isHermitianLCD_repetitionCode_iff {K ι : Type*} [Field K] [Finite K] [Fintype ι]
    [Nonempty ι] {q : ℕ} (hK : Nat.card K = q ^ 2) :
    (repetitionCode K ι).IsHermitianLCD hK ↔ (Fintype.card ι : K) ≠ 0 := by
  rw [Submodule.isHermitianLCD_iff]
  constructor
  · intro h hcard
    have h1 : Function.const ι (1 : K) ∈ repetitionCode K ι :=
      (mem_repetitionCode K ι).mpr ⟨1, rfl⟩
    have hbot : Function.const ι (1 : K) = 0 := h _ h1 fun y hy ↦ by
      obtain ⟨c, rfl⟩ := (mem_repetitionCode K ι).mp hy
      simp [hcard]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact one_ne_zero (congrFun hbot i₀)
  · intro hcard x hx hxorth
    obtain ⟨a, rfl⟩ := (mem_repetitionCode K ι).mp hx
    have hdot := hxorth (Function.const ι (1 : K)) ((mem_repetitionCode K ι).mpr ⟨1, rfl⟩)
    have haq : a ^ q * (Fintype.card ι : K) = 0 := by
      simpa [mul_comm] using hdot
    have haq0 : a ^ q = 0 := (mul_eq_zero.mp haq).resolve_right hcard
    have ha0 : a = 0 := eq_zero_of_pow_eq_zero haq0
    simp [ha0]

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Positive Euclidean LCD witness: the `[2, 1]_3` repetition code over `𝔽_3` is Euclidean
LCD. -/
theorem isEuclideanLCD_repetitionCode_zmod_three_fin_two :
    (repetitionCode (ZMod 3) (Fin 2)).IsEuclideanLCD :=
  isEuclideanLCD_repetitionCode_iff.mpr (by decide)

/-- Negative Euclidean LCD witness: the `[3, 1]_3` repetition code over `𝔽_3` is not Euclidean
LCD (it is self-orthogonal). -/
theorem not_isEuclideanLCD_repetitionCode_zmod_three_fin_three :
    ¬ (repetitionCode (ZMod 3) (Fin 3)).IsEuclideanLCD := by
  rw [isEuclideanLCD_repetitionCode_iff]
  decide

/-- Positive Hermitian LCD witness: the `[3, 1]_4` repetition code over `𝔽_4` is Hermitian LCD. -/
theorem isHermitianLCD_repetitionCode_gf4_fin_three :
    (repetitionCode (GaloisField 2 2) (Fin 3)).IsHermitianLCD
      (GaloisField.card 2 2 (by omega)) := by
  rw [isHermitianLCD_repetitionCode_iff]
  simp only [Fintype.card_fin, ne_eq]
  change ((2 + 1 : ℕ) : GaloisField 2 2) ≠ 0
  rw [Nat.cast_add, CharP.cast_eq_zero (GaloisField 2 2) 2, zero_add, Nat.cast_one]
  exact one_ne_zero

/-- Negative Hermitian LCD witness: the `[2, 1]_4` repetition code over `𝔽_4` is not Hermitian
LCD. -/
theorem not_isHermitianLCD_repetitionCode_gf4_fin_two :
    ¬ (repetitionCode (GaloisField 2 2) (Fin 2)).IsHermitianLCD
      (GaloisField.card 2 2 (by omega)) := by
  rw [isHermitianLCD_repetitionCode_iff]
  simp only [Fintype.card_fin, ne_eq, not_not]
  exact CharP.cast_eq_zero (GaloisField 2 2) 2

end RepetitionAndWitnesses

end CodingTheory
