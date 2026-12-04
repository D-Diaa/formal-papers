/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Conway
public import TauCeti.RingTheory.FittingIdeal.Basic

import PaperLib.RingTheory.FittingIdeal.Basic
import TauCeti.KnotTheory.SeifertMatrix.FittingIdeal
import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# The Seifert Alexander Module and Higher Alexander Fitting Ideals

Given a square matrix `V` indexed by a finite type `ι` over a commutative ring `R`, its Alexander
presentation matrix `alexanderMatrix V = T • V - Vᵀ` over `Λ = R[T;T⁻¹]` presents the finitely
generated `Λ`-module `SeifertAlexanderModule V = (ι → R[T;T⁻¹]) ⧸ LinearMap.range
(alexanderMatrix V).mulVecLin`, whose Fitting ideals `alexanderFittingIdeal V k` form the sequence
of higher Alexander (elementary) ideals `E_k(V) ⊆ R[T;T⁻¹]`. This module establishes their
determinantal, Künneth, duality, enlargement, and `S`-equivalence invariance properties, and
exhibits genus-two knot Seifert matrices separating `E₁` and `SEquivalent` from `alexander` and
`conwayPolynomial`, all proved under standard Lean axioms.

## Main definitions

* `TauCeti.KnotTheory.SeifertAlexanderModule`: cokernel of `alexanderMatrix V` over `R[T;T⁻¹]`.
* `TauCeti.KnotTheory.alexanderFittingIdeal`: the `k`-th Alexander Fitting ideal `E_k(V)`.
* `TauCeti.KnotTheory.seifertAlexanderModuleSubmatrixEquiv`,
  `TauCeti.KnotTheory.seifertAlexanderModuleCongrEquiv`,
  `TauCeti.KnotTheory.seifertAlexanderModuleNegEquiv`,
  `TauCeti.KnotTheory.seifertAlexanderModuleFromBlocksEquiv`,
  `TauCeti.KnotTheory.seifertAlexanderModuleEnlargeColumnEquiv`,
  `TauCeti.KnotTheory.seifertAlexanderModuleEnlargeRowEquiv`: `R[T;T⁻¹]`-linear equivalences
  under reindexing, invertible congruence, negation, block sum, and elementary enlargements.
* `TauCeti.KnotTheory.trefoilSumSeifertMatrix`, `TauCeti.KnotTheory.trefoilSumFinMatrix`,
  `TauCeti.KnotTheory.cyclicTrefoilSquareMatrix`: explicit genus-two Seifert matrices for
  `3₁ # 3₁` and Levine's cyclic module realization.

## Main results

* `TauCeti.KnotTheory.alexanderFittingIdeal_eq_span_det_submatrix`: characterization of `E_k(V)`
  by `(|ι| - k) × (|ι| - k)` minors of `alexanderMatrix V`.
* `TauCeti.KnotTheory.exists_isUnit_det_mul_alexanderMatrix_enlargeColumn_mul`,
  `TauCeti.KnotTheory.exists_isUnit_det_mul_alexanderMatrix_enlargeRow_mul`: Smith block
  reductions `L * A_{Ṽ} * R' = A_V ⊕ I₂` of elementary enlargements over `R[T;T⁻¹]`.
* `TauCeti.KnotTheory.alexanderFittingIdeal_fromBlocks_zero`: Künneth formula for `E_k(V ⊕ W)`.
* `TauCeti.KnotTheory.map_invert_alexanderFittingIdeal`,
  `TauCeti.KnotTheory.alexanderFittingIdeal_transpose`,
  `TauCeti.KnotTheory.alexanderFittingIdeal_neg`: Laurent inversion, transpose, and negation
  symmetries for all `k : ℕ`.
* `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.nonempty_seifertAlexanderModule_linearEquiv`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.alexanderFittingIdeal_eq`: `S`-equivalence
  invariance of Seifert Alexander modules and all higher Fitting ideals.
* `TauCeti.KnotTheory.not_sEquivalent_trefoilSum_cyclicTrefoil`: genus-two separation of `E₁` and
  `SEquivalent` from `alexander` and `conwayPolynomial`.

## References

* H. Fitting, *Die Determinantenideale eines Moduls*,
  Jahresbericht der Deutschen Mathematiker-Vereinigung (1936).
* H. F. Trotter, *Homology of Group Systems with Applications to Knot Theory*,
  Annals of Mathematics (1962), doi:10.2307/1970369.
* D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**,
  Publish or Perish (1976), ISBN 0-914098-16-0.
* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*,
  Graduate Texts in Mathematics **57**, Springer-Verlag (1977), doi:10.1007/978-1-4612-9935-6.
* J. Levine, *Knot Modules. I*, Transactions of the American Mathematical Society (1977),
  doi:10.1090/s0002-9947-1977-0461518-0.
* W. B. R. Lickorish, *An Introduction to Knot Theory*,
  Graduate Texts in Mathematics **175**, Springer-Verlag (1997),
  doi:10.1007/978-1-4612-0691-0, ISBN 0-387-98254-X.

## Tags

Seifert matrix, Alexander module, Fitting ideal, S-equivalence, knot theory
-/

public section

noncomputable section

open Matrix LaurentPolynomial TauCeti
open scoped Polynomial

namespace TauCeti.KnotTheory

/-! ### Smith block reductions of elementary enlargements and private cokernel helpers -/

section Helpers

private def quotientProdEquiv {S M N : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (P : Submodule S M) (Q : Submodule S N) :
    ((M × N) ⧸ P.prod Q) ≃ₗ[S] (M ⧸ P) × (N ⧸ Q) :=
  let φ : (M × N) →ₗ[S] (M ⧸ P) × (N ⧸ Q) := P.mkQ.prodMap Q.mkQ
  have hker : P.prod Q = LinearMap.ker φ := by
    ext ⟨x, y⟩
    simp [φ, Submodule.mem_prod]
  (Submodule.quotEquivOfEq _ _ hker).trans
    (φ.quotKerEquivOfSurjective (P.mkQ_surjective.prodMap Q.mkQ_surjective))

private def cokerFromBlocksZeroEquiv {S ι κ : Type*} [CommRing S] [Fintype ι] [Fintype κ]
    (A : Matrix ι ι S) (B : Matrix κ κ S) :
    ((ι ⊕ κ → S) ⧸ LinearMap.range (fromBlocks A 0 0 B).mulVecLin) ≃ₗ[S]
      ((ι → S) ⧸ LinearMap.range A.mulVecLin) × ((κ → S) ⧸ LinearMap.range B.mulVecLin) := by
  let eSum : (ι ⊕ κ → S) ≃ₗ[S] (ι → S) × (κ → S) :=
    LinearEquiv.sumArrowLequivProdArrow ι κ S S
  have hmap : (LinearMap.range (fromBlocks A 0 0 B).mulVecLin).map (eSum : (ι ⊕ κ → S) →ₗ[S]
      (ι → S) × (κ → S)) =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin) := by
    ext ⟨x, y⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, mulVecLin_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, heq⟩
      refine ⟨⟨u ∘ Sum.inl, funext fun i ↦ ?_⟩, ⟨u ∘ Sum.inr, funext fun j ↦ ?_⟩⟩
      · simpa [eSum, LinearEquiv.sumArrowLequivProdArrow, fromBlocks_mulVec] using
          congrFun (congrArg Prod.fst heq) i
      · simpa [eSum, LinearEquiv.sumArrowLequivProdArrow, fromBlocks_mulVec] using
          congrFun (congrArg Prod.snd heq) j
    · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
      refine ⟨fromBlocks A 0 0 B *ᵥ Sum.elim u v, ⟨Sum.elim u v, rfl⟩, ?_⟩
      ext i <;> simp [eSum, LinearEquiv.sumArrowLequivProdArrow, fromBlocks_mulVec]
  exact (Submodule.Quotient.equiv _ _ eSum hmap).trans (quotientProdEquiv _ _)

private def cokerFromBlocksOneEquiv {R ι : Type*} [CommRing R] [Fintype ι]
    (A : Matrix ι ι R[T;T⁻¹]) :
    ((ι ⊕ Fin 2 → R[T;T⁻¹]) ⧸
      LinearMap.range (fromBlocks A 0 0 (1 : Matrix (Fin 2) (Fin 2) R[T;T⁻¹])).mulVecLin)
      ≃ₗ[R[T;T⁻¹]] ((ι → R[T;T⁻¹]) ⧸ LinearMap.range A.mulVecLin) := by
  have htop : LinearMap.range (1 : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]).mulVecLin = ⊤ :=
    Submodule.eq_top_iff'.mpr fun v ↦ ⟨v, by simp⟩
  have : Subsingleton
      ((Fin 2 → R[T;T⁻¹]) ⧸ LinearMap.range (1 : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]).mulVecLin) :=
    Submodule.Quotient.subsingleton_iff.2 htop
  have : Unique
      ((Fin 2 → R[T;T⁻¹]) ⧸ LinearMap.range (1 : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]).mulVecLin) :=
    uniqueOfSubsingleton 0
  exact (cokerFromBlocksZeroEquiv A (1 : Matrix (Fin 2) (Fin 2) R[T;T⁻¹])).trans
    LinearEquiv.prodUnique

private def cokerMulEquiv {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {A B L R' : Matrix ι ι R[T;T⁻¹]}
    (hL : IsUnit L.det) (hR : IsUnit R'.det) (hAB : L * A * R' = B) :
    ((ι → R[T;T⁻¹]) ⧸ LinearMap.range A.mulVecLin) ≃ₗ[R[T;T⁻¹]]
      ((ι → R[T;T⁻¹]) ⧸ LinearMap.range B.mulVecLin) := by
  let eL : (ι → R[T;T⁻¹]) ≃ₗ[R[T;T⁻¹]] (ι → R[T;T⁻¹]) :=
    LinearEquiv.ofLinearMap L.mulVecLin L⁻¹.mulVecLin
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL])
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL])
  refine Submodule.Quotient.equiv _ _ eL ?_
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨R'⁻¹ *ᵥ u, ?_⟩
    change B *ᵥ (R'⁻¹ *ᵥ u) = L *ᵥ (A *ᵥ u)
    rw [← hAB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R' hR, Matrix.mul_one]
  · rintro ⟨v, rfl⟩
    refine ⟨A *ᵥ (R' *ᵥ v), ⟨R' *ᵥ v, rfl⟩, ?_⟩
    change L *ᵥ (A *ᵥ (R' *ᵥ v)) = B *ᵥ v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB]

private def enlargeShearL {R ι : Type*} [CommRing R] [DecidableEq ι] (ξ : ι → R) :
    Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) R[T;T⁻¹] :=
  fromBlocks 1 (Matrix.of fun i ↦ ![0, T 1 * C (ξ i)]) 0 (Matrix.of ![![0, -1], ![1, 0]])

private def enlargeShearR {R ι : Type*} [CommRing R] [DecidableEq ι] (ξ : ι → R) :
    Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) R[T;T⁻¹] :=
  fromBlocks 1 0 (Matrix.of ![fun _ ↦ 0, fun j ↦ T (-1) * C (ξ j)])
    (Matrix.of ![![1, 0], ![0, T (-1)]])

private lemma isUnit_det_enlargeShearL {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (ξ : ι → R) : IsUnit (enlargeShearL ξ).det := by
  rw [enlargeShearL, det_fromBlocks_zero₂₁, det_one, one_mul, det_fin_two_of]
  simp

private lemma isUnit_det_enlargeShearR {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (ξ : ι → R) : IsUnit (enlargeShearR ξ).det := by
  have hswap : (enlargeShearR ξ)ᵀ =
      fromBlocks 1 (Matrix.of ![fun _ ↦ 0, fun j ↦ T (-1) * C (ξ j)])ᵀ 0
        (Matrix.of ![![1, 0], ![0, T (-1)]])ᵀ := by
    rw [enlargeShearR, fromBlocks_transpose, transpose_one, transpose_zero]
  rw [← det_transpose, hswap, det_fromBlocks_zero₂₁, det_one, one_mul, det_transpose,
    det_fin_two_of]
  simpa using isUnit_T (R := R) (-1)

private lemma mul_alexanderMatrix_enlargeColumn_mul {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (V : Matrix ι ι R) (ξ : ι → R) :
    enlargeShearL ξ * alexanderMatrix (enlargeColumn V ξ) * enlargeShearR ξ =
      fromBlocks (alexanderMatrix V) 0 0 1 := by
  have hT : (T 1 : R[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; norm_num
  have hleft_mul : enlargeShearL ξ * alexanderMatrix (enlargeColumn V ξ) =
      fromBlocks (alexanderMatrix V) 0
        (Matrix.of ![fun _ ↦ 0, fun j ↦ -C (ξ j)]) (Matrix.of ![![1, 0], ![0, T 1]]) := by
    rw [enlargeShearL, alexanderMatrix_enlargeColumn, fromBlocks_multiply]
    congr 1
    · exact Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]
    · refine Matrix.ext fun i j ↦ ?_; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.zero_mul, zero_add]; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  rw [hleft_mul, enlargeShearR, fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · rw [Matrix.mul_one]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    · simp
    · simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_add]
      rw [← mul_assoc, hT, one_mul, neg_add_cancel]
  · refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [hT]

private lemma mul_alexanderMatrix_enlargeRow_mul {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (V : Matrix ι ι R) (η : ι → R) :
    (enlargeShearR η)ᵀ * alexanderMatrix (enlargeRow V η) * (enlargeShearL η)ᵀ =
      fromBlocks (alexanderMatrix V) 0 0 1 := by
  have htr := congrArg Matrix.transpose (mul_alexanderMatrix_enlargeColumn_mul Vᵀ η)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, transpose_alexanderMatrix, ← enlargeRow_def,
    fromBlocks_transpose, transpose_alexanderMatrix, transpose_transpose, transpose_zero,
    transpose_zero, transpose_one, ← Matrix.mul_assoc] at htr

/-- **Presentation equivalence of elementary column enlargements**: over `R[T;T⁻¹]`,
`alexanderMatrix (enlargeColumn V ξ)` reduces via two-sided invertible multiplication to the
block-diagonal stabilization `alexanderMatrix V ⊕ I₂`. -/
theorem exists_isUnit_det_mul_alexanderMatrix_enlargeColumn_mul {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) (ξ : ι → R) :
    ∃ L R' : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) R[T;T⁻¹],
      IsUnit L.det ∧ IsUnit R'.det ∧
        L * alexanderMatrix (enlargeColumn V ξ) * R' = fromBlocks (alexanderMatrix V) 0 0 1 :=
  ⟨enlargeShearL ξ, enlargeShearR ξ, isUnit_det_enlargeShearL ξ, isUnit_det_enlargeShearR ξ,
    mul_alexanderMatrix_enlargeColumn_mul V ξ⟩

/-- **Presentation equivalence of elementary row enlargements**: over `R[T;T⁻¹]`,
`alexanderMatrix (enlargeRow V η)` reduces via two-sided invertible multiplication to the
block-diagonal stabilization `alexanderMatrix V ⊕ I₂`. -/
theorem exists_isUnit_det_mul_alexanderMatrix_enlargeRow_mul {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) (η : ι → R) :
    ∃ L R' : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) R[T;T⁻¹],
      IsUnit L.det ∧ IsUnit R'.det ∧
        L * alexanderMatrix (enlargeRow V η) * R' = fromBlocks (alexanderMatrix V) 0 0 1 :=
  ⟨(enlargeShearR η)ᵀ, (enlargeShearL η)ᵀ, by simpa using isUnit_det_enlargeShearR η,
    by simpa using isUnit_det_enlargeShearL η, mul_alexanderMatrix_enlargeRow_mul V η⟩

end Helpers

/-! ### 1. Seifert Alexander module, direct sums, and higher Alexander Fitting ideals -/

section FittingIdeals

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]

/-- The **Seifert Alexander module** of a square matrix `V` over `R`: the finitely presented
`R[T;T⁻¹]`-module `(ι → R[T;T⁻¹]) ⧸ range(T • V - Vᵀ)` presented by `alexanderMatrix V`. -/
abbrev SeifertAlexanderModule (V : Matrix ι ι R) : Type _ :=
  (ι → R[T;T⁻¹]) ⧸ LinearMap.range (alexanderMatrix V).mulVecLin

/-- The `k`-th **Alexander Fitting ideal** (or `k`-th elementary ideal) `E_k(V)` of a square
matrix `V` over `R`, defined as the `k`-th Fitting ideal of `SeifertAlexanderModule V`. -/
@[expose] def alexanderFittingIdeal (V : Matrix ι ι R) (k : ℕ) : Ideal R[T;T⁻¹] :=
  TauCeti.fittingIdeal R[T;T⁻¹] (SeifertAlexanderModule V) k

/-- Defining expression of `alexanderFittingIdeal` via `TauCeti.fittingIdeal`. -/
theorem alexanderFittingIdeal_def (V : Matrix ι ι R) (k : ℕ) :
    alexanderFittingIdeal V k = TauCeti.fittingIdeal R[T;T⁻¹] (SeifertAlexanderModule V) k :=
  rfl

/-- The `k`-th Alexander Fitting ideal of `V` equals the `(|ι| - k)`-th minors ideal of the
column space of `alexanderMatrix V`. -/
theorem alexanderFittingIdeal_eq_minorsIdeal_range (V : Matrix ι ι R) (k : ℕ) :
    alexanderFittingIdeal V k =
      (LinearMap.range (alexanderMatrix V).mulVecLin).minorsIdeal (Fintype.card ι - k) := by
  nontriviality R[T;T⁻¹]
  rw [alexanderFittingIdeal_def,
    TauCeti.fittingIdeal_eq_minorsIdeal_ker (Submodule.mkQ_surjective _),
    Submodule.ker_mkQ, Module.finrank_fintype_fun_eq_card]

/-- **Determinantal characterization of higher Alexander Fitting ideals**: for every `k : ℕ`,
`alexanderFittingIdeal V k` is generated by all `(|ι| - k) × (|ι| - k)` submatrix determinants
of `alexanderMatrix V`. -/
theorem alexanderFittingIdeal_eq_span_det_submatrix (V : Matrix ι ι R) (k : ℕ) :
    alexanderFittingIdeal V k = Ideal.span
      (Set.range fun rc : (Fin (Fintype.card ι - k) → ι) × (Fin (Fintype.card ι - k) → ι) ↦
        ((alexanderMatrix V).submatrix rc.1 rc.2).det) := by
  rw [alexanderFittingIdeal_eq_minorsIdeal_range, Matrix.minorsIdeal_range_eq_span_det_submatrix]

/-- Once `k` is at least the matrix size `|ι|`, `alexanderFittingIdeal V k = ⊤`. -/
@[simp]
theorem alexanderFittingIdeal_eq_top_of_card_le (V : Matrix ι ι R) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    alexanderFittingIdeal V k = ⊤ := by
  rw [alexanderFittingIdeal_eq_minorsIdeal_range, Nat.sub_eq_zero_of_le hk,
    Submodule.minorsIdeal_zero]

/-- The zeroth Alexander Fitting ideal `E₀(V)` is the principal ideal generated by the
Conway-normalized Alexander Laurent polynomial `alexander V`. -/
@[simp]
theorem alexanderFittingIdeal_zero [DecidableEq ι] (V : Matrix ι ι R) :
    alexanderFittingIdeal V 0 = Ideal.span {alexander V} :=
  V.fittingIdeal_coker_alexanderMatrix_zero_eq_span_alexander

/-- The higher Alexander Fitting ideals form an ascending chain `E₀(V) ≤ E₁(V) ≤ ⋯`. -/
theorem alexanderFittingIdeal_monotone (V : Matrix ι ι R) :
    Monotone (alexanderFittingIdeal V) :=
  TauCeti.fittingIdeal_monotone R[T;T⁻¹] (SeifertAlexanderModule V)

/-- Every Alexander Fitting ideal of an empty matrix is `⊤`. -/
theorem alexanderFittingIdeal_of_isEmpty [IsEmpty ι] (V : Matrix ι ι R) (k : ℕ) :
    alexanderFittingIdeal V k = ⊤ :=
  alexanderFittingIdeal_eq_top_of_card_le V (by simp)

/-- Canonical `R[T;T⁻¹]`-linear isomorphism decomposing the Seifert Alexander module of a
block-diagonal sum `fromBlocks V 0 0 W` as a direct product. -/
def seifertAlexanderModuleFromBlocksEquiv (V : Matrix ι ι R) (W : Matrix κ κ R) :
    SeifertAlexanderModule (fromBlocks V 0 0 W) ≃ₗ[R[T;T⁻¹]]
      SeifertAlexanderModule V × SeifertAlexanderModule W :=
  (Submodule.quotEquivOfEq _ _ (by rw [alexanderMatrix_fromBlocks_zero])).trans
    (cokerFromBlocksZeroEquiv (alexanderMatrix V) (alexanderMatrix W))

/-- Evaluation of `seifertAlexanderModuleFromBlocksEquiv` on a quotient class. -/
@[simp]
theorem seifertAlexanderModuleFromBlocksEquiv_mk (V : Matrix ι ι R) (W : Matrix κ κ R)
    (z : ι ⊕ κ → R[T;T⁻¹]) :
    seifertAlexanderModuleFromBlocksEquiv V W (Submodule.Quotient.mk z) =
      (Submodule.Quotient.mk (z ∘ Sum.inl), Submodule.Quotient.mk (z ∘ Sum.inr)) := by
  rfl

/-- **Künneth convolution of Alexander Fitting ideals (`Finset.sup` form)**: for a block-diagonal
sum `fromBlocks V 0 0 W`, `E_k(V ⊕ W)` is the supremum of `E_i(V) * E_j(W)` over `i + j = k`. -/
theorem alexanderFittingIdeal_fromBlocks_zero_eq_sup (V : Matrix ι ι R) (W : Matrix κ κ R)
    (k : ℕ) :
    alexanderFittingIdeal (fromBlocks V 0 0 W) k =
      (Finset.antidiagonal k).sup fun p ↦
        alexanderFittingIdeal V p.1 * alexanderFittingIdeal W p.2 :=
  (TauCeti.fittingIdeal_congr (seifertAlexanderModuleFromBlocksEquiv V W) k).trans
    (TauCeti.fittingIdeal_prod k)

/-- **Künneth convolution of Alexander Fitting ideals**: for any `V`, `W`, and `k : ℕ`,
`E_k(V ⊕ W) = ⨆ p ∈ Finset.antidiagonal k, E_{p.1}(V) * E_{p.2}(W)`. -/
theorem alexanderFittingIdeal_fromBlocks_zero (V : Matrix ι ι R) (W : Matrix κ κ R) (k : ℕ) :
    alexanderFittingIdeal (fromBlocks V 0 0 W) k =
      ⨆ p ∈ Finset.antidiagonal k, alexanderFittingIdeal V p.1 * alexanderFittingIdeal W p.2 := by
  rw [alexanderFittingIdeal_fromBlocks_zero_eq_sup, Finset.sup_eq_iSup]

/-- At degree `0`, the Alexander Fitting ideal of a block-diagonal sum is the product of the
zeroth Alexander Fitting ideals of the blocks. -/
theorem alexanderFittingIdeal_fromBlocks_zero_zero (V : Matrix ι ι R) (W : Matrix κ κ R) :
    alexanderFittingIdeal (fromBlocks V 0 0 W) 0 =
      alexanderFittingIdeal V 0 * alexanderFittingIdeal W 0 := by
  rw [alexanderFittingIdeal_fromBlocks_zero_eq_sup]
  exact Finset.sup_singleton

/-- Transposing a matrix preserves all of its higher Alexander Fitting ideals. -/
@[simp]
theorem alexanderFittingIdeal_transpose (V : Matrix ι ι R) (k : ℕ) :
    alexanderFittingIdeal Vᵀ k = alexanderFittingIdeal V k := by
  rw [alexanderFittingIdeal_eq_span_det_submatrix, alexanderFittingIdeal_eq_span_det_submatrix,
    ← transpose_alexanderMatrix]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨r, c⟩, rfl⟩
    change ((alexanderMatrix V)ᵀ.submatrix r c).det ∈ _
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    exact Ideal.subset_span ⟨(c, r), rfl⟩
  · rintro _ ⟨⟨r, c⟩, rfl⟩
    change ((alexanderMatrix V).submatrix r c).det ∈ _
    have hsub : ((alexanderMatrix V).submatrix r c).det =
        ((alexanderMatrix V)ᵀ.submatrix c r).det := by
      rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    rw [hsub]
    exact Ideal.subset_span ⟨(c, r), rfl⟩

/-- Negating a matrix leaves the relation submodule `range (alexanderMatrix V).mulVecLin`
unchanged. -/
theorem range_alexanderMatrix_neg (V : Matrix ι ι R) :
    LinearMap.range (alexanderMatrix (-V)).mulVecLin =
      LinearMap.range (alexanderMatrix V).mulVecLin := by
  have hneg : alexanderMatrix (-V) = -alexanderMatrix V :=
    Matrix.ext fun i j ↦ by simp only [alexanderMatrix_apply, Matrix.neg_apply, map_neg]; ring
  have hlin : (-alexanderMatrix V).mulVecLin = -(alexanderMatrix V).mulVecLin := by ext v i; simp
  rw [hneg, hlin, LinearMap.range_neg]

/-- Canonical `R[T;T⁻¹]`-linear isomorphism between `SeifertAlexanderModule (-V)` and
`SeifertAlexanderModule V`. -/
def seifertAlexanderModuleNegEquiv (V : Matrix ι ι R) :
    SeifertAlexanderModule (-V) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V :=
  Submodule.quotEquivOfEq _ _ (range_alexanderMatrix_neg V)

/-- Evaluation of `seifertAlexanderModuleNegEquiv` on a quotient class. -/
@[simp]
theorem seifertAlexanderModuleNegEquiv_mk (V : Matrix ι ι R) (x : ι → R[T;T⁻¹]) :
    seifertAlexanderModuleNegEquiv V (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  rfl

/-- Evaluation of the inverse of `seifertAlexanderModuleNegEquiv` on a quotient class. -/
@[simp]
theorem seifertAlexanderModuleNegEquiv_symm_mk (V : Matrix ι ι R) (x : ι → R[T;T⁻¹]) :
    (seifertAlexanderModuleNegEquiv V).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x := by
  rfl

/-- Negating a matrix preserves all of its higher Alexander Fitting ideals. -/
@[simp]
theorem alexanderFittingIdeal_neg (V : Matrix ι ι R) (k : ℕ) :
    alexanderFittingIdeal (-V) k = alexanderFittingIdeal V k :=
  TauCeti.fittingIdeal_congr (seifertAlexanderModuleNegEquiv V) k

/-- **Blanchfield–Fox Laurent involution symmetry**: every Alexander Fitting ideal `E_k(V)` is
invariant under `invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]` (`T ↦ T⁻¹`), for arbitrary matrix size. -/
@[simp]
theorem map_invert_alexanderFittingIdeal (V : Matrix ι ι R) (k : ℕ) :
    (alexanderFittingIdeal V k).map (↑(invert (R := R)) : R[T;T⁻¹] →+* R[T;T⁻¹]) =
      alexanderFittingIdeal V k := by
  have hRHS := (alexanderFittingIdeal_transpose V k).symm.trans
    (alexanderFittingIdeal_eq_span_det_submatrix Vᵀ k)
  conv_lhs => rw [alexanderFittingIdeal_eq_span_det_submatrix, Ideal.map_span]
  rw [hRHS]
  have hu : IsUnit ((-T (-1) : R[T;T⁻¹]) ^ (Fintype.card ι - k)) :=
    ((isUnit_T (R := R) (-1)).neg).pow _
  have hdet_inv (r c : Fin (Fintype.card ι - k) → ι) :
      invert (((alexanderMatrix V).submatrix r c).det) =
        (-T (-1) : R[T;T⁻¹]) ^ (Fintype.card ι - k) *
          ((alexanderMatrix Vᵀ).submatrix r c).det := by
    rw [AlgEquiv.map_det, AlgEquiv.mapMatrix_apply, ← Matrix.submatrix_map,
      map_invert_alexanderMatrix, transpose_alexanderMatrix]
    have hsm : ((-T (-1) : R[T;T⁻¹]) • alexanderMatrix Vᵀ).submatrix r c =
        (-T (-1) : R[T;T⁻¹]) • (alexanderMatrix Vᵀ).submatrix r c := by ext a b; simp
    rw [hsm, Matrix.det_smul, Fintype.card_fin]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨_, ⟨⟨r, c⟩, rfl⟩, rfl⟩
    change invert (((alexanderMatrix V).submatrix r c).det) ∈ _
    rw [hdet_inv r c]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(r, c), rfl⟩)
  · rintro _ ⟨⟨r, c⟩, rfl⟩
    obtain ⟨u, hu_eq⟩ := hu
    have hmem : invert (((alexanderMatrix V).submatrix r c).det) ∈
        Ideal.span ((↑(invert (R := R)) : R[T;T⁻¹] →+* R[T;T⁻¹]) '' Set.range fun rc :
          (Fin (Fintype.card ι - k) → ι) × (Fin (Fintype.card ι - k) → ι) ↦
            ((alexanderMatrix V).submatrix rc.1 rc.2).det) :=
      Ideal.subset_span ⟨_, ⟨(r, c), rfl⟩, rfl⟩
    rw [hdet_inv r c, ← hu_eq] at hmem
    have hmul := Ideal.mul_mem_left _ (↑u⁻¹ : R[T;T⁻¹]) hmem
    rwa [← mul_assoc, Units.inv_mul, one_mul] at hmul

end FittingIdeals

/-! ### 2. Module equivalences under reindexing, congruence, and elementary enlargements -/

section ModuleEquivalences

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]

/-- Simultaneous bijective reindexing along `e : κ ≃ ι` induces an `R[T;T⁻¹]`-linear isomorphism
`SeifertAlexanderModule (V.submatrix e e) ≃ₗ SeifertAlexanderModule V`. -/
def seifertAlexanderModuleSubmatrixEquiv (V : Matrix ι ι R) (e : κ ≃ ι) :
    SeifertAlexanderModule (V.submatrix e e) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V := by
  let φ : (κ → R[T;T⁻¹]) ≃ₗ[R[T;T⁻¹]] (ι → R[T;T⁻¹]) :=
    LinearEquiv.funCongrLeft R[T;T⁻¹] R[T;T⁻¹] e.symm
  refine Submodule.Quotient.equiv _ _ φ ?_
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply,
    Matrix.alexanderMatrix_submatrix]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨φ u, funext fun i ↦ ?_⟩
    change ∑ j : ι, alexanderMatrix V i j * u (e.symm j) =
      ∑ x : κ, alexanderMatrix V (e (e.symm i)) (e x) * u x
    rw [Equiv.apply_symm_apply, ← e.sum_comp (fun j ↦ alexanderMatrix V i j * u (e.symm j))]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Equiv.symm_apply_apply]
  · rintro ⟨v, rfl⟩
    refine ⟨(alexanderMatrix V).submatrix e e *ᵥ (v ∘ e), ⟨v ∘ e, rfl⟩, funext fun i ↦ ?_⟩
    change ∑ x : κ, alexanderMatrix V (e (e.symm i)) (e x) * v (e x) =
      ∑ j : ι, alexanderMatrix V i j * v j
    rw [Equiv.apply_symm_apply]
    exact e.sum_comp (fun j ↦ alexanderMatrix V i j * v j)

/-- Evaluation of `seifertAlexanderModuleSubmatrixEquiv` on a quotient class. -/
@[simp]
theorem seifertAlexanderModuleSubmatrixEquiv_mk (V : Matrix ι ι R) (e : κ ≃ ι)
    (x : κ → R[T;T⁻¹]) :
    seifertAlexanderModuleSubmatrixEquiv V e (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x ∘ e.symm) := by
  rfl

/-- Evaluation of the inverse of `seifertAlexanderModuleSubmatrixEquiv` on a quotient class. -/
@[simp]
theorem seifertAlexanderModuleSubmatrixEquiv_symm_mk (V : Matrix ι ι R) (e : κ ≃ ι)
    (y : ι → R[T;T⁻¹]) :
    (seifertAlexanderModuleSubmatrixEquiv V e).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (y ∘ e) := by
  rfl

/-- Simultaneous bijective reindexing preserves all higher Alexander Fitting ideals. -/
@[simp]
theorem alexanderFittingIdeal_submatrix_equiv_self (V : Matrix ι ι R) (e : κ ≃ ι) (k : ℕ) :
    alexanderFittingIdeal (V.submatrix e e) k = alexanderFittingIdeal V k :=
  TauCeti.fittingIdeal_congr (seifertAlexanderModuleSubmatrixEquiv V e) k

/-- Congruence `V ↦ P * V * Pᵀ` by an invertible matrix `P` (`IsUnit P.det`) induces an explicit
`R[T;T⁻¹]`-linear isomorphism on Seifert Alexander modules. -/
def seifertAlexanderModuleCongrEquiv [DecidableEq ι] (V : Matrix ι ι R) {P : Matrix ι ι R}
    (hP : IsUnit P.det) :
    SeifertAlexanderModule (P * V * Pᵀ) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V :=
  (cokerMulEquiv
    (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hP.map C)
    (by rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hP.map C)
    (alexanderMatrix_congruence P V).symm).symm

/-- Evaluation of the inverse of `seifertAlexanderModuleCongrEquiv` on a quotient class. -/
@[simp]
theorem seifertAlexanderModuleCongrEquiv_symm_mk [DecidableEq ι] (V : Matrix ι ι R)
    {P : Matrix ι ι R} (hP : IsUnit P.det) (x : ι → R[T;T⁻¹]) :
    (seifertAlexanderModuleCongrEquiv V hP).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (P.map C *ᵥ x) := by
  rfl

/-- Congruence by any matrix `P` with unit determinant preserves all higher Alexander Fitting
ideals. -/
@[simp]
theorem alexanderFittingIdeal_congr_of_isUnit_det [DecidableEq ι] (V : Matrix ι ι R)
    {P : Matrix ι ι R} (hP : IsUnit P.det) (k : ℕ) :
    alexanderFittingIdeal (P * V * Pᵀ) k = alexanderFittingIdeal V k :=
  TauCeti.fittingIdeal_congr (seifertAlexanderModuleCongrEquiv V hP) k

/-- Explicit `R[T;T⁻¹]`-linear isomorphism between the Seifert Alexander module of an elementary
column enlargement `enlargeColumn V ξ` and that of `V`. -/
def seifertAlexanderModuleEnlargeColumnEquiv [DecidableEq ι] (V : Matrix ι ι R) (ξ : ι → R) :
    SeifertAlexanderModule (enlargeColumn V ξ) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V :=
  (cokerMulEquiv (isUnit_det_enlargeShearL ξ) (isUnit_det_enlargeShearR ξ)
    (mul_alexanderMatrix_enlargeColumn_mul V ξ)).trans
    (cokerFromBlocksOneEquiv (alexanderMatrix V))

/-- Elementary column enlargement preserves all higher Alexander Fitting ideals. -/
@[simp]
theorem alexanderFittingIdeal_enlargeColumn (V : Matrix ι ι R) (ξ : ι → R) (k : ℕ) :
    alexanderFittingIdeal (enlargeColumn V ξ) k = alexanderFittingIdeal V k := by
  classical
  exact TauCeti.fittingIdeal_congr (seifertAlexanderModuleEnlargeColumnEquiv V ξ) k

/-- Explicit `R[T;T⁻¹]`-linear isomorphism between the Seifert Alexander module of an elementary
row enlargement `enlargeRow V η` and that of `V`. -/
def seifertAlexanderModuleEnlargeRowEquiv [DecidableEq ι] (V : Matrix ι ι R) (η : ι → R) :
    SeifertAlexanderModule (enlargeRow V η) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V :=
  (cokerMulEquiv (L := (enlargeShearR η)ᵀ) (R' := (enlargeShearL η)ᵀ)
    (by simpa using isUnit_det_enlargeShearR η)
    (by simpa using isUnit_det_enlargeShearL η)
    (mul_alexanderMatrix_enlargeRow_mul V η)).trans
    (cokerFromBlocksOneEquiv (alexanderMatrix V))

/-- Elementary row enlargement preserves all higher Alexander Fitting ideals. -/
@[simp]
theorem alexanderFittingIdeal_enlargeRow (V : Matrix ι ι R) (η : ι → R) (k : ℕ) :
    alexanderFittingIdeal (enlargeRow V η) k = alexanderFittingIdeal V k := by
  classical
  exact TauCeti.fittingIdeal_congr (seifertAlexanderModuleEnlargeRowEquiv V η) k

/-- Canonically reindexed column enlargement `enlargeColumnFin V ξ` induces an `R[T;T⁻¹]`-linear
isomorphism on Seifert Alexander modules. -/
def seifertAlexanderModuleEnlargeColumnFinEquiv {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (ξ : Fin n → R) :
    SeifertAlexanderModule (enlargeColumnFin V ξ) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V := by
  rw [enlargeColumnFin_def]
  exact (seifertAlexanderModuleSubmatrixEquiv (enlargeColumn V ξ) finSumFinEquiv.symm).trans
    (seifertAlexanderModuleEnlargeColumnEquiv V ξ)

/-- Canonically reindexed column enlargement preserves all higher Alexander Fitting ideals. -/
@[simp]
theorem alexanderFittingIdeal_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (ξ : Fin n → R) (k : ℕ) :
    alexanderFittingIdeal (enlargeColumnFin V ξ) k = alexanderFittingIdeal V k :=
  TauCeti.fittingIdeal_congr (seifertAlexanderModuleEnlargeColumnFinEquiv V ξ) k

/-- Canonically reindexed row enlargement `enlargeRowFin V η` induces an `R[T;T⁻¹]`-linear
isomorphism on Seifert Alexander modules. -/
def seifertAlexanderModuleEnlargeRowFinEquiv {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (η : Fin n → R) :
    SeifertAlexanderModule (enlargeRowFin V η) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V := by
  rw [enlargeRowFin_def]
  exact (seifertAlexanderModuleSubmatrixEquiv (enlargeRow V η) finSumFinEquiv.symm).trans
    (seifertAlexanderModuleEnlargeRowEquiv V η)

/-- Canonically reindexed row enlargement preserves all higher Alexander Fitting ideals. -/
@[simp]
theorem alexanderFittingIdeal_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (η : Fin n → R) (k : ℕ) :
    alexanderFittingIdeal (enlargeRowFin V η) k = alexanderFittingIdeal V k :=
  TauCeti.fittingIdeal_congr (seifertAlexanderModuleEnlargeRowFinEquiv V η) k

end ModuleEquivalences

/-! ### 3. S-equivalence invariance on integral square matrices -/

section SEquivalence

/-- **S-equivalence invariance of the Seifert Alexander module**: S-equivalent integral square
matrices have `ℤ[T;T⁻¹]`-linearly isomorphic Seifert Alexander modules. -/
theorem IntegralSquareMatrix.SEquivalent.nonempty_seifertAlexanderModule_linearEquiv
    {V W : IntegralSquareMatrix} (h : V.SEquivalent W) :
    Nonempty (SeifertAlexanderModule V.2 ≃ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule W.2) := by
  refine IntegralSquareMatrix.SEquivalent.induction
    (motive := fun A B ↦
      Nonempty (SeifertAlexanderModule A.2 ≃ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule B.2))
    (fun hmove ↦ ?_) (fun _ ↦ ⟨LinearEquiv.refl _ _⟩)
    (fun _ ⟨e⟩ ↦ ⟨e.symm⟩) (fun _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩) h
  cases hmove with
  | congr M P hP => exact ⟨(seifertAlexanderModuleCongrEquiv M hP).symm⟩
  | enlargeColumn M ξ => exact ⟨(seifertAlexanderModuleEnlargeColumnFinEquiv M ξ).symm⟩
  | enlargeRow M η => exact ⟨(seifertAlexanderModuleEnlargeRowFinEquiv M η).symm⟩

/-- **S-equivalence invariance of all higher Alexander Fitting ideals**: if `V` and `W` are
S-equivalent integral square matrices, then `alexanderFittingIdeal V.2 k =
alexanderFittingIdeal W.2 k` for every `k : ℕ`. -/
theorem IntegralSquareMatrix.SEquivalent.alexanderFittingIdeal_eq
    {V W : IntegralSquareMatrix} (h : V.SEquivalent W) (k : ℕ) :
    alexanderFittingIdeal V.2 k = alexanderFittingIdeal W.2 k := by
  obtain ⟨e⟩ := h.nonempty_seifertAlexanderModule_linearEquiv
  exact TauCeti.fittingIdeal_congr e k

end SEquivalence

/-! ### 4. Genus-two separation of `E₁` and S-equivalence from Alexander and Conway polynomials -/

section Separation

private lemma finSumFinEquiv_two_two (x : Fin 2 ⊕ Fin 2) :
    (finSumFinEquiv x : Fin 4) =
      match x with | .inl 0 => 0 | .inl 1 => 1 | .inr 0 => 2 | .inr 1 => 3 := by
  rcases x with x | x <;> fin_cases x <;> decide

/-- The block-diagonal connected-sum Seifert matrix `V_{3₁} ⊕ V_{3₁}` of two right-handed
trefoils on `Fin 2 ⊕ Fin 2`. -/
@[expose] def trefoilSumSeifertMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks trefoilSeifertMatrix 0 0 trefoilSeifertMatrix

/-- Defining block formula for `trefoilSumSeifertMatrix`. -/
theorem trefoilSumSeifertMatrix_def :
    trefoilSumSeifertMatrix = fromBlocks trefoilSeifertMatrix 0 0 trefoilSeifertMatrix :=
  rfl

/-- The connected-sum trefoil Seifert matrix `V_{3₁} ⊕ V_{3₁}`, reindexed onto `Fin 4` via
`finSumFinEquiv`. -/
@[expose] def trefoilSumFinMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  trefoilSumSeifertMatrix.submatrix (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm

/-- Defining reindexing formula for `trefoilSumFinMatrix`. -/
theorem trefoilSumFinMatrix_def :
    trefoilSumFinMatrix =
      trefoilSumSeifertMatrix.submatrix (finSumFinEquiv (m := 2) (n := 2)).symm
        (finSumFinEquiv (m := 2) (n := 2)).symm :=
  rfl

/-- Entrywise evaluation of `trefoilSumFinMatrix`. -/
@[simp]
theorem trefoilSumFinMatrix_apply (i j : Fin 4) :
    trefoilSumFinMatrix i j =
      trefoilSumSeifertMatrix ((finSumFinEquiv (m := 2) (n := 2)).symm i)
        ((finSumFinEquiv (m := 2) (n := 2)).symm j) :=
  rfl

/-- Levine's `4 × 4` integral knot Seifert matrix realizing `(1 + X²)²` with a cyclic Seifert
Alexander module `ℤ[T;T⁻¹] ⧸ ((T - 1 + T⁻¹)²)`. -/
@[expose] def cyclicTrefoilSquareMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![1, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 2, 0], ![0, 0, 0, -1]]

/-- Defining matrix literal for `cyclicTrefoilSquareMatrix`. -/
theorem cyclicTrefoilSquareMatrix_def :
    cyclicTrefoilSquareMatrix =
      Matrix.of ![![1, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 2, 0], ![0, 0, 0, -1]] :=
  rfl

/-- Entrywise evaluation of `cyclicTrefoilSquareMatrix`. -/
@[simp]
theorem cyclicTrefoilSquareMatrix_apply (i j : Fin 4) :
    cyclicTrefoilSquareMatrix i j =
      Matrix.of ![![1, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 2, 0], ![0, 0, 0, -1]] i j :=
  rfl

private lemma cyclicTrefoil_val (i j : Fin 4) :
    C (cyclicTrefoilSquareMatrix i j) =
      (Matrix.of ![![(1 : ℤ[T;T⁻¹]), 0, 1, 0], ![0, 0, 1, 1],
        ![0, 1, 2, 0], ![0, 0, 0, -1]] : Matrix (Fin 4) (Fin 4) ℤ[T;T⁻¹]) i j := by
  fin_cases i <;> fin_cases j <;> simp [cyclicTrefoilSquareMatrix_apply]

/-- `trefoilSumSeifertMatrix` has unimodular intersection determinant `det(V₁ - V₁ᵀ) = 1`. -/
theorem det_sub_transpose_trefoilSumSeifertMatrix :
    (trefoilSumSeifertMatrix - trefoilSumSeifertMatrixᵀ).det = 1 := by
  have hsub : trefoilSumSeifertMatrix - trefoilSumSeifertMatrixᵀ =
      fromBlocks (trefoilSeifertMatrix - trefoilSeifertMatrixᵀ) 0 0
        (trefoilSeifertMatrix - trefoilSeifertMatrixᵀ) := by
    rw [trefoilSumSeifertMatrix_def, fromBlocks_transpose, transpose_zero, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  have ht : (trefoilSeifertMatrix - trefoilSeifertMatrixᵀ).det = 1 := by rw [det_fin_two]; simp
  rw [hsub, det_fromBlocks_zero₂₁, ht, one_mul]

/-- `trefoilSumFinMatrix` is an integral knot Seifert matrix: `det(V₁ - V₁ᵀ) = 1`. -/
theorem det_sub_transpose_trefoilSumFinMatrix :
    (trefoilSumFinMatrix - trefoilSumFinMatrixᵀ).det = 1 := by
  let e := (finSumFinEquiv (m := 2) (n := 2)).symm
  have hsub : trefoilSumFinMatrix - trefoilSumFinMatrixᵀ =
      (trefoilSumSeifertMatrix - trefoilSumSeifertMatrixᵀ).submatrix e e := by
    ext i j; simp [e, trefoilSumFinMatrix_apply]
  rw [hsub, det_submatrix_equiv_self, det_sub_transpose_trefoilSumSeifertMatrix]

/-- `cyclicTrefoilSquareMatrix` is an integral knot Seifert matrix: `det(V₂ - V₂ᵀ) = 1`. -/
theorem det_sub_transpose_cyclicTrefoilSquareMatrix :
    (cyclicTrefoilSquareMatrix - cyclicTrefoilSquareMatrixᵀ).det = 1 := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let I₂ : Matrix (Fin 2) (Fin 2) ℤ := 1
  have hblk : (cyclicTrefoilSquareMatrix - cyclicTrefoilSquareMatrixᵀ).submatrix e e =
      fromBlocks 0 I₂ (-I₂) 0 := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> decide
  have hQmul : fromBlocks I₂ (-I₂) 0 I₂ * (fromBlocks I₂ 0 I₂ I₂ *
      (fromBlocks I₂ (-I₂) 0 I₂ * fromBlocks 0 I₂ (-I₂) 0)) = fromBlocks I₂ 0 0 I₂ := by
    simp [I₂, fromBlocks_multiply]
  have hdet_eq := congrArg det hQmul
  rw [det_mul, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁, ← hblk, det_submatrix_equiv_self] at hdet_eq
  simpa [I₂] using hdet_eq

/-- The Alexander polynomial of `trefoilSumSeifertMatrix` is `(T - 1 + T⁻¹)²`. -/
theorem alexander_trefoilSumSeifertMatrix :
    alexander trefoilSumSeifertMatrix = (T 1 - 1 + T (-1)) ^ 2 := by
  rw [trefoilSumSeifertMatrix_def, alexander_fromBlocks_zero (g := 1) _ _ (by simp),
    alexander_trefoilSeifertMatrix, sq]

/-- The Alexander polynomial of `trefoilSumFinMatrix` is `(T - 1 + T⁻¹)²`. -/
theorem alexander_trefoilSumFinMatrix :
    alexander trefoilSumFinMatrix = (T 1 - 1 + T (-1)) ^ 2 := by
  rw [trefoilSumFinMatrix_def, Matrix.alexander_submatrix_equiv_self,
    alexander_trefoilSumSeifertMatrix]

/-- The Alexander polynomial of `cyclicTrefoilSquareMatrix` is `(T - 1 + T⁻¹)²`, agreeing with
that of `trefoilSumSeifertMatrix` and `trefoilSumFinMatrix`. -/
theorem alexander_cyclicTrefoilSquareMatrix :
    alexander cyclicTrefoilSquareMatrix = (T 1 - 1 + T (-1)) ^ 2 := by
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; norm_num
  have hTneg2 : (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 := by rw [sq, ← T_add]; norm_num
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let I₂ : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := 1
  let A₁₁ : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := Matrix.of ![![T 1 - 1, 0], ![0, 0]]
  let A₁₂ : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := Matrix.of ![![T 1, 0], ![T 1 - 1, T 1]]
  let A₂₁ : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := Matrix.of ![![-1, T 1 - 1], ![0, -1]]
  let A₂₂ : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := Matrix.of ![![2 * T 1 - 2, 0], ![0, 1 - T 1]]
  have hblk : (alexanderMatrix cyclicTrefoilSquareMatrix).submatrix e e =
      fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [e, submatrix_apply, finSumFinEquiv_two_two, alexanderMatrix_apply,
        cyclicTrefoil_val, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, A₁₁, A₁₂, A₂₁, A₂₂, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  let A₂₁_inv : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := Matrix.of ![![-1, 1 - T 1], ![0, -1]]
  have hinv : A₂₁_inv * A₂₁ = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [A₂₁_inv, A₂₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero] <;> ring
  let S : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := A₁₂ - A₁₁ * A₂₁_inv * A₂₂
  have hS : S = Matrix.of ![![2 * T 1 ^ 2 - 3 * T 1 + 2, -(T 1 - 1) ^ 3], ![T 1 - 1, T 1]] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [S, A₁₁, A₁₂, A₂₁_inv, A₂₂, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ[T;T⁻¹] :=
    fromBlocks I₂ (-(A₁₁ * A₂₁_inv)) 0 I₂
  have hLA : L * fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ = fromBlocks 0 S A₂₁ A₂₂ := by
    simp [L, I₂, S, fromBlocks_multiply, Matrix.mul_assoc, hinv, sub_eq_add_neg]
  have hQLA :
      fromBlocks I₂ (-I₂) 0 I₂ * (fromBlocks I₂ 0 I₂ I₂ *
        (fromBlocks I₂ (-I₂) 0 I₂ * (L * fromBlocks A₁₁ A₁₂ A₂₁ A₂₂))) =
      fromBlocks (-A₂₁) (-A₂₂) 0 S := by rw [hLA]; simp [I₂, fromBlocks_multiply]
  have hdetA : (alexanderMatrix cyclicTrefoilSquareMatrix).det =
      (T 1 ^ 2 - T 1 + 1) ^ 2 := by
    have hdet_eq := congrArg det hQLA
    rw [det_mul, det_mul, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, ← hblk, det_submatrix_equiv_self,
      det_neg, Fintype.card_fin] at hdet_eq
    have hdetI : I₂.det = 1 := det_one
    have hdetA₂₁ : A₂₁.det = 1 := by simp only [A₂₁, det_fin_two_of]; ring
    have hdetS : S.det = (T 1 ^ 2 - T 1 + 1) ^ 2 := by rw [hS, det_fin_two_of]; ring
    rw [hdetI, hdetA₂₁, hdetS] at hdet_eq
    linear_combination hdet_eq
  have hfac : (T (-1) : ℤ[T;T⁻¹]) * (T 1 ^ 2 - T 1 + 1) = T 1 - 1 + T (-1) := by
    linear_combination (T 1 - 1) * hT
  rw [alexander_eq_of_card (g := 2) _ (by simp), Nat.cast_ofNat, hTneg2, hdetA]
  linear_combination (T (-1) * (T 1 ^ 2 - T 1 + 1) + (T 1 - 1 + T (-1))) * hfac

/-- The zeroth Alexander Fitting ideals of `trefoilSumSeifertMatrix` and
`cyclicTrefoilSquareMatrix` coincide. -/
theorem alexanderFittingIdeal_trefoilSumSeifertMatrix_zero_eq_cyclicTrefoil :
    alexanderFittingIdeal trefoilSumSeifertMatrix 0 =
      alexanderFittingIdeal cyclicTrefoilSquareMatrix 0 := by
  rw [alexanderFittingIdeal_zero, alexanderFittingIdeal_zero,
    alexander_trefoilSumSeifertMatrix, alexander_cyclicTrefoilSquareMatrix]

/-- The canonical Conway polynomial of `trefoilSumSeifertMatrix` is `(1 + X²)²`. -/
theorem conwayPolynomial_trefoilSumSeifertMatrix :
    trefoilSumSeifertMatrix.conwayPolynomial = (1 + Polynomial.X ^ 2) ^ 2 := by
  apply Eq.symm
  rw [trefoilSumSeifertMatrix.conwayPolynomial_eq_iff]
  have hdet : trefoilSumSeifertMatrix.seifertConwayDeterminant =
      trefoilSeifertMatrix.seifertConwayDeterminant ^ 2 := by
    rw [seifertConwayDeterminant_def, trefoilSumSeifertMatrix_def]
    have hblk : (fromBlocks trefoilSeifertMatrix 0 0 trefoilSeifertMatrix).seifertConwayMatrix =
        fromBlocks trefoilSeifertMatrix.seifertConwayMatrix 0 0
          trefoilSeifertMatrix.seifertConwayMatrix := by ext (i | i) (j | j) <;> simp
    rw [hblk, det_fromBlocks_zero₂₁, seifertConwayDeterminant_def, sq]
  rw [hdet, Polynomial.eval₂_pow, ← conwayPolynomial_trefoilSeifertMatrix,
    eval₂_C_conwayPolynomial]

/-- The canonical Conway polynomial of `trefoilSumFinMatrix` is `(1 + X²)²`. -/
theorem conwayPolynomial_trefoilSumFinMatrix :
    trefoilSumFinMatrix.conwayPolynomial = (1 + Polynomial.X ^ 2) ^ 2 := by
  rw [trefoilSumFinMatrix_def, conwayPolynomial_submatrix_equiv_self,
    conwayPolynomial_trefoilSumSeifertMatrix]

/-- The canonical Conway polynomial of `cyclicTrefoilSquareMatrix` is `(1 + X²)²`, matching
`trefoilSumSeifertMatrix` and `trefoilSumFinMatrix`. -/
theorem conwayPolynomial_cyclicTrefoilSquareMatrix :
    cyclicTrefoilSquareMatrix.conwayPolynomial = (1 + Polynomial.X ^ 2) ^ 2 := by
  rw [cyclicTrefoilSquareMatrix.conwayPolynomial_eq_of_alexander_eq trefoilSumFinMatrix rfl
    (alexander_cyclicTrefoilSquareMatrix.trans alexander_trefoilSumFinMatrix.symm),
    conwayPolynomial_trefoilSumFinMatrix]

private lemma alexanderFittingIdeal_eq_top_of_isUnit_det_submatrix {R ι : Type*}
    [CommRing R] [Fintype ι] (V : Matrix ι ι R) (k m : ℕ)
    (hm : Fintype.card ι - k = m) (r c : Fin m → ι)
    (hu : IsUnit ((alexanderMatrix V).submatrix r c).det) :
    alexanderFittingIdeal V k = ⊤ := by
  subst hm
  rw [alexanderFittingIdeal_eq_span_det_submatrix, Ideal.eq_top_iff_one]
  obtain ⟨u, hu_eq⟩ := hu
  have hmem : (u : R[T;T⁻¹]) ∈ Ideal.span (Set.range fun rc :
      (Fin (Fintype.card ι - k) → ι) × (Fin (Fintype.card ι - k) → ι) ↦
        ((alexanderMatrix V).submatrix rc.1 rc.2).det) :=
    Ideal.subset_span ⟨(r, c), hu_eq.symm⟩
  simpa using Ideal.mul_mem_left _ (↑u⁻¹ : R[T;T⁻¹]) hmem

/-- The first Alexander Fitting ideal of the right-handed trefoil Seifert matrix is `⊤`. -/
@[simp]
theorem alexanderFittingIdeal_trefoilSeifertMatrix_one :
    alexanderFittingIdeal trefoilSeifertMatrix 1 = ⊤ := by
  refine alexanderFittingIdeal_eq_top_of_isUnit_det_submatrix trefoilSeifertMatrix 1 1 rfl
    (fun _ ↦ 1) (fun _ ↦ 0) ?_
  have hdet : ((alexanderMatrix trefoilSeifertMatrix).submatrix (fun _ : Fin 1 ↦ (1 : Fin 2))
      (fun _ : Fin 1 ↦ (0 : Fin 2))).det = -1 := by
    rw [det_fin_one, submatrix_apply, alexanderMatrix_apply]
    simp
  rw [hdet]
  exact isUnit_one.neg

/-- The first Alexander Fitting ideal of `trefoilSumSeifertMatrix` is the principal ideal
generated by `T - 1 + T⁻¹`. -/
theorem alexanderFittingIdeal_trefoilSumSeifertMatrix_one :
    alexanderFittingIdeal trefoilSumSeifertMatrix 1 = Ideal.span {T 1 - 1 + T (-1)} := by
  rw [trefoilSumSeifertMatrix_def, alexanderFittingIdeal_fromBlocks_zero_eq_sup]
  have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [hant, Finset.sup_insert, Finset.sup_singleton]
  simp [alexander_trefoilSeifertMatrix]

/-- The first Alexander Fitting ideal of `trefoilSumFinMatrix` is the principal ideal generated by
`T - 1 + T⁻¹`. -/
theorem alexanderFittingIdeal_trefoilSumFinMatrix_one :
    alexanderFittingIdeal trefoilSumFinMatrix 1 = Ideal.span {T 1 - 1 + T (-1)} := by
  rw [trefoilSumFinMatrix_def, alexanderFittingIdeal_submatrix_equiv_self,
    alexanderFittingIdeal_trefoilSumSeifertMatrix_one]

/-- The first Alexander Fitting ideal of `trefoilSumSeifertMatrix` is a proper ideal of
`ℤ[T;T⁻¹]` (witnessed by evaluating at `T = -1`, which maps `T - 1 + T⁻¹ ↦ -3`). -/
theorem alexanderFittingIdeal_trefoilSumSeifertMatrix_one_ne_top :
    alexanderFittingIdeal trefoilSumSeifertMatrix 1 ≠ ⊤ := by
  rw [alexanderFittingIdeal_trefoilSumSeifertMatrix_one]
  intro htop
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
  obtain ⟨q, hq⟩ := htop
  have hev := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) hq
  simp only [map_one, map_mul, map_add, map_sub, eval₂_T, Units.val_neg, Units.val_one,
    zpow_one, zpow_neg_one, inv_neg, inv_one] at hev
  omega

/-- The first Alexander Fitting ideal of `trefoilSumFinMatrix` is a proper ideal of `ℤ[T;T⁻¹]`. -/
theorem alexanderFittingIdeal_trefoilSumFinMatrix_one_ne_top :
    alexanderFittingIdeal trefoilSumFinMatrix 1 ≠ ⊤ := by
  rw [trefoilSumFinMatrix_def, alexanderFittingIdeal_submatrix_equiv_self]
  exact alexanderFittingIdeal_trefoilSumSeifertMatrix_one_ne_top

/-- Deleting row `0` and column `2` of `alexanderMatrix cyclicTrefoilSquareMatrix` yields a
`3 × 3` minor equal to the unit `T 1`, giving `E₁(cyclicTrefoilSquareMatrix) = ⊤`. -/
@[simp]
theorem alexanderFittingIdeal_cyclicTrefoilSquareMatrix_one :
    alexanderFittingIdeal cyclicTrefoilSquareMatrix 1 = ⊤ := by
  let r : Fin 3 → Fin 4 := ![1, 2, 3]
  let c : Fin 3 → Fin 4 := ![0, 1, 3]
  refine alexanderFittingIdeal_eq_top_of_isUnit_det_submatrix cyclicTrefoilSquareMatrix 1 3 rfl
    r c ?_
  have hsub : (alexanderMatrix cyclicTrefoilSquareMatrix).submatrix r c =
      Matrix.of ![![0, 0, T 1], ![-1, T 1 - 1, 0], ![0, -1, -(T 1 - 1)]] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [r, c, submatrix_apply, alexanderMatrix_apply, cyclicTrefoil_val,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  have hdet : ((alexanderMatrix cyclicTrefoilSquareMatrix).submatrix r c).det = T 1 := by
    rw [hsub, det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  rw [hdet]
  exact isUnit_T 1

/-- The first Alexander Fitting ideals of `trefoilSumSeifertMatrix` and
`cyclicTrefoilSquareMatrix` are distinct. -/
theorem alexanderFittingIdeal_trefoilSumSeifertMatrix_one_ne_cyclicTrefoil :
    alexanderFittingIdeal trefoilSumSeifertMatrix 1 ≠
      alexanderFittingIdeal cyclicTrefoilSquareMatrix 1 := by
  rw [alexanderFittingIdeal_cyclicTrefoilSquareMatrix_one]
  exact alexanderFittingIdeal_trefoilSumSeifertMatrix_one_ne_top

/-- The first Alexander Fitting ideals of `trefoilSumFinMatrix` and `cyclicTrefoilSquareMatrix`
are distinct. -/
theorem alexanderFittingIdeal_trefoilSumFinMatrix_one_ne_cyclicTrefoil :
    alexanderFittingIdeal trefoilSumFinMatrix 1 ≠
      alexanderFittingIdeal cyclicTrefoilSquareMatrix 1 := by
  rw [alexanderFittingIdeal_cyclicTrefoilSquareMatrix_one]
  exact alexanderFittingIdeal_trefoilSumFinMatrix_one_ne_top

/-- The Seifert Alexander modules of `trefoilSumFinMatrix` and `cyclicTrefoilSquareMatrix` are
not `ℤ[T;T⁻¹]`-linearly isomorphic. -/
theorem isEmpty_seifertAlexanderModule_trefoilSumFin_equiv_cyclicTrefoil :
    IsEmpty (SeifertAlexanderModule trefoilSumFinMatrix ≃ₗ[ℤ[T;T⁻¹]]
      SeifertAlexanderModule cyclicTrefoilSquareMatrix) :=
  ⟨fun e ↦ alexanderFittingIdeal_trefoilSumFinMatrix_one_ne_cyclicTrefoil
    (TauCeti.fittingIdeal_congr e 1)⟩

/-- **Strict refinement of S-equivalence by the first Alexander Fitting ideal**: the `4 × 4`
integral knot Seifert matrices `trefoilSumFinMatrix` (`V_{3₁} ⊕ V_{3₁}`) and
`cyclicTrefoilSquareMatrix` share the same Alexander polynomial, zeroth Fitting ideal, and
canonical Conway polynomial, yet are not S-equivalent. -/
theorem not_sEquivalent_trefoilSum_cyclicTrefoil :
    ¬ IntegralSquareMatrix.SEquivalent ⟨4, trefoilSumFinMatrix⟩
        ⟨4, cyclicTrefoilSquareMatrix⟩ :=
  fun h ↦ alexanderFittingIdeal_trefoilSumFinMatrix_one_ne_cyclicTrefoil
    (h.alexanderFittingIdeal_eq 1)

end Separation

end TauCeti.KnotTheory
