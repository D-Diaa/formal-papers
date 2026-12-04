module

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Hamming

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases

/-!
# Calderbank–Shor–Steane (CSS) Quantum Error-Correcting Codes

This module develops the foundational linear-algebraic and operator-theoretic infrastructure for
binary Calderbank–Shor–Steane (CSS) quantum error-correcting codes on canonical `TauCeti` linear
codes (`Matrix.generatedBy`, `Matrix.checkedBy`, `Submodule.euclideanDual`) and multi-qubit
Hilbert spaces (`QuantumInformation.QubitSpace`, `QuantumInformation.pauliXOp`,
`QuantumInformation.pauliZOp`):

1. **CSS Orthogonality Pairs (`PaperLib.QuantumCoding.IsCSSPair`)**: pairs of binary parity-check
   matrices $(H_X, H_Z)$ over $\mathrm{ZMod}\,2$ satisfying $H_X H_Z^{\mathsf{T}} = 0$,
   equivalently $H_X.\mathrm{generatedBy} \le H_Z.\mathrm{checkedBy}$, symmetry, and dot-product
   orthogonality between $X$-stabilizers ($H_X.\mathrm{generatedBy}$) and $Z$-stabilizers
   ($H_Z.\mathrm{generatedBy}$), as well as between logical normalizers ($H.\mathrm{checkedBy}$)
   and stabilizers ($H.\mathrm{generatedBy}$).
2. **Multi-Qubit Pauli Word Commutation (`PaperLib.QuantumCoding.pauliXWord`,
   `PaperLib.QuantumCoding.pauliZWord`)**: multi-qubit Pauli-$X$ and Pauli-$Z$ operators on
   `QuantumInformation.QubitSpace n`, the exact Weyl commutation relation
   $X^a Z^b = (-1)^{a \cdot b} Z^b X^a$, equivalence of operator commutation $[X^a, Z^b] = 0$
   with $a \cdot b = 0$, and CSS stabilizer and normalizer commutation.
3. **Logical Quotient Space (`PaperLib.QuantumCoding.cssLogicalQuotient`)**: the logical
   $X$-operator quotient $H_Z.\mathrm{checkedBy} / (H_X.\mathrm{generatedBy} \cap
   H_Z.\mathrm{checkedBy})$ and its exact dimension formula
   $\dim_{\mathbb{F}_2}(\mathrm{cssLogicalQuotient}\,H_X\,H_Z) = |Q| - \mathrm{rank}(H_X) -
   \mathrm{rank}(H_Z)$.
4. **Logical $X$ Bases & Coset Decomposition (`PaperLib.QuantumCoding.IsLogicalXBasis`,
   `PaperLib.QuantumCoding.cssCosetEquiv`)**: matrices $L_X$ whose rows represent a basis of
   `cssLogicalQuotient H_X H_Z`, unconditional existence of a logical $X$ basis, coset
   representatives `cssCosetRep e₀ L_X lam`, explicit bijection between
   $(K \to \mathrm{ZMod}\,2) \times H_X.\mathrm{generatedBy}$ and the syndrome fiber
   $\{e : Q \to \mathrm{ZMod}\,2 \mid H_Z e = s\}$, and fiberwise summation identities.
5. **Redundant-Row Multiplicity Theorem (`PaperLib.QuantumCoding.card_vecMul_fiber_eq`)**: exact
   $2^{|C_X| - \mathrm{rank}(H_X)}$ fiber multiplicity for $u \mapsto H_X^{\mathsf{T}} u$ over
   $H_X.\mathrm{generatedBy}$ and the corresponding weighted summation identity.
6. **Concrete Benchmark Witnesses**: the $[[4, 2, 2]]$ CSS code and the Steane $[[7, 1, 3]]$
   CSS code (including explicit logical $X$ bases), together with non-CSS separation witnesses.

## Main declarations

* `PaperLib.QuantumCoding.IsCSSPair`, `PaperLib.QuantumCoding.isCSSPair_def`,
  `PaperLib.QuantumCoding.isCSSPair_iff`, `PaperLib.QuantumCoding.isCSSPair_iff_dotProduct`,
  `PaperLib.QuantumCoding.IsCSSPair.symm`, `PaperLib.QuantumCoding.isCSSPair_comm`,
  `PaperLib.QuantumCoding.IsCSSPair.generatedBy_le_checkedBy`,
  `PaperLib.QuantumCoding.isCSSPair_iff_generatedBy_le_checkedBy`,
  `PaperLib.QuantumCoding.IsCSSPair.generatedBy_le_euclideanDual`,
  `PaperLib.QuantumCoding.IsCSSPair.dotProduct_eq_zero`,
  `PaperLib.QuantumCoding.dotProduct_eq_zero_of_mem_checkedBy`,
  `PaperLib.QuantumCoding.dotProduct_eq_zero_right_of_mem_checkedBy`.
* `PaperLib.QuantumCoding.pauliXWord`, `PaperLib.QuantumCoding.pauliXWord_def`,
  `PaperLib.QuantumCoding.pauliXWord_apply`, `PaperLib.QuantumCoding.pauliZWord`,
  `PaperLib.QuantumCoding.pauliZWord_def`, `PaperLib.QuantumCoding.pauliZWord_apply`,
  `PaperLib.QuantumCoding.pauliXWord_comp_pauliZWord`,
  `PaperLib.QuantumCoding.commutatorOp_pauliXWord_pauliZWord_eq_zero_iff`,
  `PaperLib.QuantumCoding.IsCSSPair.pauli_commute`,
  `PaperLib.QuantumCoding.pauli_commute_of_mem_checkedBy`,
  `PaperLib.QuantumCoding.pauli_commute_right_of_mem_checkedBy`.
* `PaperLib.QuantumCoding.cssLogicalQuotient`, `PaperLib.QuantumCoding.cssLogicalQuotient_def`,
  `PaperLib.QuantumCoding.finrank_cssLogicalQuotient_eq`,
  `PaperLib.QuantumCoding.rank_add_rank_le_card_of_isCSSPair`.
* `PaperLib.QuantumCoding.IsLogicalXBasis`, `PaperLib.QuantumCoding.isLogicalXBasis_def`,
  `PaperLib.QuantumCoding.IsLogicalXBasis.row_mem_checkedBy`,
  `PaperLib.QuantumCoding.IsLogicalXBasis.basis`,
  `PaperLib.QuantumCoding.IsLogicalXBasis.basis_apply`,
  `PaperLib.QuantumCoding.IsLogicalXBasis.card_eq_finrank`,
  `PaperLib.QuantumCoding.IsLogicalXBasis.linearIndependent_row`,
  `PaperLib.QuantumCoding.IsLogicalXBasis.disjoint_generatedBy`,
  `PaperLib.QuantumCoding.IsLogicalXBasis.sup_generatedBy_eq_checkedBy`,
  `PaperLib.QuantumCoding.exists_isLogicalXBasis`,
  `PaperLib.QuantumCoding.exists_isLogicalXBasis_of_isCSSPair`.
* `PaperLib.QuantumCoding.cssCosetRep`, `PaperLib.QuantumCoding.cssCosetRep_def`,
  `PaperLib.QuantumCoding.cssCosetRep_apply`, `PaperLib.QuantumCoding.cssCosetRep_eq_add_vecMul`,
  `PaperLib.QuantumCoding.mulVec_cssCosetRep_eq`, `PaperLib.QuantumCoding.cssCosetEquiv`,
  `PaperLib.QuantumCoding.cssCosetEquiv_apply`,
  `PaperLib.QuantumCoding.cssCosetEquiv_symm_fst_apply`,
  `PaperLib.QuantumCoding.cssCosetEquiv_symm_snd_coe`,
  `PaperLib.QuantumCoding.sum_syndromeFiber_eq_sum_cosets`.
* `PaperLib.QuantumCoding.card_vecMul_fiber_eq`,
  `PaperLib.QuantumCoding.sum_vecMul_eq_two_pow_mul_sum_generatedBy`.
* `PaperLib.QuantumCoding.fourTwoTwoCheckMatrix`, `PaperLib.QuantumCoding.isCSSPair_fourTwoTwo`,
  `PaperLib.QuantumCoding.finrank_cssLogicalQuotient_fourTwoTwo`,
  `PaperLib.QuantumCoding.fourTwoTwoLogicalX`,
  `PaperLib.QuantumCoding.isLogicalXBasis_fourTwoTwo`,
  `PaperLib.QuantumCoding.steaneCheckMatrix`, `PaperLib.QuantumCoding.isCSSPair_steane`,
  `PaperLib.QuantumCoding.finrank_cssLogicalQuotient_steane`,
  `PaperLib.QuantumCoding.steaneLogicalX`, `PaperLib.QuantumCoding.isLogicalXBasis_steane`,
  `PaperLib.QuantumCoding.not_isCSSPair_nonCSS`.
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib.QuantumCoding

/-! ### 1. CSS Parity-Check Pairs and Algebraic Orthogonality -/

section CSSPair

/-- A pair of binary parity-check matrices `(H_X, H_Z)` over `ZMod 2` forms a Calderbank–Shor–Steane
(CSS) code pair when `H_X * H_Zᵀ = 0`, meaning every $X$-stabilizer row is orthogonal to every
$Z$-stabilizer row. -/
def IsCSSPair {C_X C_Z Q : Type*} [Fintype Q]
    (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2)) : Prop :=
  H_X * H_Zᵀ = 0

/-- Definitional characterization of `IsCSSPair`. -/
theorem isCSSPair_def {C_X C_Z Q : Type*} [Fintype Q]
    (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2)) :
    IsCSSPair H_X H_Z ↔ H_X * H_Zᵀ = 0 := by
  rfl

/-- Simp/grind characterization of `IsCSSPair`: `H_X * H_Zᵀ = 0`. -/
@[simp, grind =]
theorem isCSSPair_iff {C_X C_Z Q : Type*} [Fintype Q]
    (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2)) :
    IsCSSPair H_X H_Z ↔ H_X * H_Zᵀ = 0 := by
  rfl

section CSSPairVar

variable {C_X C_Z Q : Type*} [Fintype Q]

/-- Row-wise dot-product characterization of `IsCSSPair`: every row of `H_X` has zero dot product
with every row of `H_Z`. -/
theorem isCSSPair_iff_dotProduct (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2)) :
    IsCSSPair H_X H_Z ↔ ∀ i : C_X, ∀ j : C_Z, H_X i ⬝ᵥ H_Z j = 0 := by
  rw [isCSSPair_def, ← ext_iff]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, dotProduct]

/-- Symmetry of the CSS orthogonality condition: if `(H_X, H_Z)` is a CSS pair, then so is
`(H_Z, H_X)`. -/
theorem IsCSSPair.symm {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)}
    (h : IsCSSPair H_X H_Z) : IsCSSPair H_Z H_X := by
  rw [isCSSPair_def] at h ⊢
  calc
    H_Z * H_Xᵀ = (H_Zᵀ)ᵀ * H_Xᵀ := by rw [Matrix.transpose_transpose]
    _ = (H_X * H_Zᵀ)ᵀ := (Matrix.transpose_mul H_X H_Zᵀ).symm
    _ = (0 : Matrix C_X C_Z (ZMod 2))ᵀ := by rw [h]
    _ = 0 := Matrix.transpose_zero

/-- Commutativity equivalence for `IsCSSPair`. -/
theorem isCSSPair_comm (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2)) :
    IsCSSPair H_X H_Z ↔ IsCSSPair H_Z H_X :=
  ⟨IsCSSPair.symm, IsCSSPair.symm⟩

/-- In a CSS pair `(H_X, H_Z)`, the $X$-stabilizer row code `H_X.generatedBy` is contained in the
$Z$-check kernel `H_Z.checkedBy`. -/
theorem IsCSSPair.generatedBy_le_checkedBy [Fintype C_X] {H_X : Matrix C_X Q (ZMod 2)}
    {H_Z : Matrix C_Z Q (ZMod 2)} (h : IsCSSPair H_X H_Z) :
    H_X.generatedBy ≤ H_Z.checkedBy :=
  Matrix.generatedBy_le_checkedBy_iff.mpr h.symm

/-- Submodule inclusion characterization of `IsCSSPair`: `H_X.generatedBy ≤ H_Z.checkedBy`. -/
theorem isCSSPair_iff_generatedBy_le_checkedBy [Fintype C_X] (H_X : Matrix C_X Q (ZMod 2))
    (H_Z : Matrix C_Z Q (ZMod 2)) :
    IsCSSPair H_X H_Z ↔ H_X.generatedBy ≤ H_Z.checkedBy :=
  ⟨IsCSSPair.generatedBy_le_checkedBy,
    fun h ↦ IsCSSPair.symm (Matrix.generatedBy_le_checkedBy_iff.mp h)⟩

/-- Every $X$-stabilizer `a ∈ H_X.generatedBy` and every $Z$-stabilizer `b ∈ H_Z.generatedBy`
satisfy `a ⬝ᵥ b = 0`. -/
theorem IsCSSPair.dotProduct_eq_zero [Fintype C_X] [Fintype C_Z]
    {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)} (h : IsCSSPair H_X H_Z)
    {a b : Q → ZMod 2} (ha : a ∈ H_X.generatedBy) (hb : b ∈ H_Z.generatedBy) :
    a ⬝ᵥ b = 0 := by
  have haZ : a ∈ H_Z.checkedBy := h.generatedBy_le_checkedBy ha
  rw [Matrix.checkedBy_eq_orthogonal_generatedBy, LinearMap.BilinForm.mem_orthogonal_iff] at haZ
  simpa [dotProduct_comm] using haZ b hb

/-- In a CSS pair `(H_X, H_Z)`, `H_X.generatedBy` lies in the Euclidean dual of
`H_Z.generatedBy`. -/
theorem IsCSSPair.generatedBy_le_euclideanDual [Fintype C_X] [Fintype C_Z]
    {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)} (h : IsCSSPair H_X H_Z) :
    H_X.generatedBy ≤ Submodule.euclideanDual H_Z.generatedBy := by
  intro a ha
  rw [Submodule.mem_euclideanDual']
  intro b hb
  exact h.dotProduct_eq_zero ha hb

/-- Every normalizer vector `a ∈ H.checkedBy` and every stabilizer vector `b ∈ H.generatedBy` of a
binary check matrix `H` satisfy `a ⬝ᵥ b = 0`. -/
theorem dotProduct_eq_zero_of_mem_checkedBy {C : Type*} [Fintype C]
    {H : Matrix C Q (ZMod 2)} {a b : Q → ZMod 2}
    (ha : a ∈ H.checkedBy) (hb : b ∈ H.generatedBy) :
    a ⬝ᵥ b = 0 := by
  rw [Matrix.checkedBy_eq_orthogonal_generatedBy, LinearMap.BilinForm.mem_orthogonal_iff] at ha
  simpa [dotProduct_comm] using ha b hb

/-- Every stabilizer vector `a ∈ H.generatedBy` and every normalizer vector `b ∈ H.checkedBy` of a
binary check matrix `H` satisfy `a ⬝ᵥ b = 0`. -/
theorem dotProduct_eq_zero_right_of_mem_checkedBy {C : Type*} [Fintype C]
    {H : Matrix C Q (ZMod 2)} {a b : Q → ZMod 2}
    (ha : a ∈ H.generatedBy) (hb : b ∈ H.checkedBy) :
    a ⬝ᵥ b = 0 := by
  rw [Matrix.checkedBy_eq_orthogonal_generatedBy, LinearMap.BilinForm.mem_orthogonal_iff] at hb
  simpa using hb a ha

end CSSPairVar

end CSSPair

/-! ### 2. Multi-Qubit Pauli Word Commutation on `QubitSpace n` -/

section PauliOperators

private lemma zmod_two_cases (P : ZMod 2 → Prop) (h0 : P 0) (h1 : P 1) (x : ZMod 2) : P x := by
  rcases x with ⟨x, hx⟩
  interval_cases x
  · exact h0
  · exact h1

private def bitFlipList {n : ℕ} (a : Fin n → ZMod 2) :
    List (Fin n) → (Fin n → Bool) → (Fin n → Bool)
  | [], x => x
  | i :: l, x => if a i = 1 then QuantumInformation.bitFlip i (bitFlipList a l x)
      else bitFlipList a l x

private lemma bitFlipList_bitFlip_comm {n : ℕ} (a : Fin n → ZMod 2) (l : List (Fin n))
    (i : Fin n) (x : Fin n → Bool) :
    bitFlipList a l (QuantumInformation.bitFlip i x) =
      QuantumInformation.bitFlip i (bitFlipList a l x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [bitFlipList]
    by_cases haj : a j = 1
    · simp only [haj, ↓reduceIte, ih, QuantumInformation.bitFlip_comm]
    · simp only [haj, ↓reduceIte, ih]

private lemma bitFlipList_eval {n : ℕ} (a : Fin n → ZMod 2) {l : List (Fin n)} (hl : l.Nodup)
    (x : Fin n → Bool) (j : Fin n) :
    bitFlipList a l x j = if j ∈ l ∧ a j = 1 then !(x j) else x j := by
  induction l with
  | nil => simp [bitFlipList]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hil, hl'⟩
    simp only [bitFlipList, List.mem_cons]
    by_cases hji : j = i
    · subst hji
      have hjnot : j ∉ l := hil
      by_cases haj : a j = 1
      · simp [haj, ih hl', hjnot]
      · simp [haj, ih hl', hjnot]
    · by_cases hai : a i = 1
      · simp [hai, QuantumInformation.bitFlip_ne _ hji, ih hl', hji]
      · simp [hai, ih hl', hji]

private lemma list_prod_pauliX_apply {n : ℕ} (a : Fin n → ZMod 2) (l : List (Fin n))
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (((l.map fun i ↦
      if a i = 1 then QuantumInformation.pauliXOp i else LinearMap.id).prod) ψ).ofLp x =
      ψ.ofLp (bitFlipList a l x) := by
  induction l generalizing ψ x with
  | nil => simp [bitFlipList]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, bitFlipList]
    by_cases hai : a i = 1
    · simp only [hai, ↓reduceIte, QuantumInformation.pauliXOp_apply]
      rw [ih ψ (QuantumInformation.bitFlip i x), bitFlipList_bitFlip_comm]
    · simp only [hai, ↓reduceIte, LinearMap.id_apply]
      exact ih ψ x

private lemma list_prod_pauliZ_apply {n : ℕ} (b : Fin n → ZMod 2) (l : List (Fin n))
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (((l.map fun i ↦
      if b i = 1 then QuantumInformation.pauliZOp i else LinearMap.id).prod) ψ).ofLp x =
      (l.map fun i ↦ if b i = 1 then (QuantumInformation.bitSpin (x i) : ℂ) else 1).prod *
        ψ.ofLp x := by
  induction l generalizing ψ with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    by_cases hbi : b i = 1
    · simp only [hbi, ↓reduceIte, QuantumInformation.pauliZOp_apply]
      rw [ih ψ]
      ring
    · simp only [hbi, ↓reduceIte, LinearMap.id_apply, one_mul]
      exact ih ψ

/-- Multi-qubit Pauli-$X$ operator $X^a = \prod_{i \in \mathrm{Fin}\,n} X_i^{a_i}$ on
`QuantumInformation.QubitSpace n` associated with a binary vector $a : \mathrm{Fin}\,n \to
\mathrm{ZMod}\,2$. -/
def pauliXWord {n : ℕ} (a : Fin n → ZMod 2) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((List.finRange n).map fun i ↦
    if a i = 1 then QuantumInformation.pauliXOp i else LinearMap.id).prod

/-- Definitional formula for `pauliXWord`. -/
theorem pauliXWord_def {n : ℕ} (a : Fin n → ZMod 2) :
    pauliXWord a = ((List.finRange n).map fun i ↦
      if a i = 1 then QuantumInformation.pauliXOp i else LinearMap.id).prod := by
  rfl

/-- Computational-basis evaluation of `pauliXWord a`: flips bit $i$ precisely where $a_i = 1$. -/
@[simp, grind =]
theorem pauliXWord_apply {n : ℕ} (a : Fin n → ZMod 2)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (pauliXWord a ψ).ofLp x = ψ.ofLp (fun i ↦ if a i = 1 then !(x i) else x i) := by
  rw [pauliXWord_def, list_prod_pauliX_apply]
  have hfn : bitFlipList a (List.finRange n) x = fun i ↦ if a i = 1 then !(x i) else x i := by
    funext i
    rw [bitFlipList_eval a (List.nodup_finRange n)]
    simp
  rw [hfn]

/-- Multi-qubit Pauli-$Z$ operator $Z^b = \prod_{i \in \mathrm{Fin}\,n} Z_i^{b_i}$ on
`QuantumInformation.QubitSpace n` associated with a binary vector $b : \mathrm{Fin}\,n \to
\mathrm{ZMod}\,2$. -/
def pauliZWord {n : ℕ} (b : Fin n → ZMod 2) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((List.finRange n).map fun i ↦
    if b i = 1 then QuantumInformation.pauliZOp i else LinearMap.id).prod

/-- Definitional formula for `pauliZWord`. -/
theorem pauliZWord_def {n : ℕ} (b : Fin n → ZMod 2) :
    pauliZWord b = ((List.finRange n).map fun i ↦
      if b i = 1 then QuantumInformation.pauliZOp i else LinearMap.id).prod := by
  rfl

/-- Computational-basis evaluation of `pauliZWord b`: multiplies $\psi(x)$ by $\prod_i
\mathrm{bitSpin}(x_i)^{b_i}$. -/
@[simp, grind =]
theorem pauliZWord_apply {n : ℕ} (b : Fin n → ZMod 2)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (pauliZWord b ψ).ofLp x =
      (∏ i : Fin n, if b i = 1 then (QuantumInformation.bitSpin (x i) : ℂ) else 1) *
        ψ.ofLp x := by
  rw [pauliZWord_def, list_prod_pauliZ_apply, ← Fin.prod_univ_def]

private lemma zmod_two_val_one : (1 : ZMod 2).val = 1 := by decide

private lemma neg_one_pow_zmod_two_add (u v : ZMod 2) :
    (-1 : ℂ) ^ (u + v).val = (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val := by
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  induction u using zmod_two_cases <;> induction v using zmod_two_cases <;>
    simp [zmod_two_val_one, h2]

private lemma prod_neg_one_pow_zmod_two {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    (∏ i : ι, (-1 : ℂ) ^ (f i).val) = (-1 : ℂ) ^ (∑ i : ι, f i).val := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, neg_one_pow_zmod_two_add, ih]

private lemma bitSpin_ite_eq_neg_one_pow (u v : ZMod 2) (bit : Bool) :
    (if v = 1 then (QuantumInformation.bitSpin (if u = 1 then !bit else bit) : ℂ) else 1) =
      (-1 : ℂ) ^ (u * v).val *
        (if v = 1 then (QuantumInformation.bitSpin bit : ℂ) else 1) := by
  induction u using zmod_two_cases <;> induction v using zmod_two_cases <;> cases bit <;>
    simp [zmod_two_val_one]

/-- Weyl commutation law for multi-qubit Pauli words on `QuantumInformation.QubitSpace n`:
$X^a \circ Z^b = (-1)^{(a \cdot b).\mathrm{val}} \, (Z^b \circ X^a)$. -/
theorem pauliXWord_comp_pauliZWord {n : ℕ} (a b : Fin n → ZMod 2) :
    pauliXWord a ∘ₗ pauliZWord b =
      ((-1 : ℂ) ^ (a ⬝ᵥ b).val) • (pauliZWord b ∘ₗ pauliXWord a) := by
  ext ψ x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    pauliXWord_apply, pauliZWord_apply]
  have hprod :
      (∏ i : Fin n,
        if b i = 1 then (QuantumInformation.bitSpin (if a i = 1 then !x i else x i) : ℂ) else 1) =
        (-1 : ℂ) ^ (a ⬝ᵥ b).val *
          (∏ i : Fin n, if b i = 1 then (QuantumInformation.bitSpin (x i) : ℂ) else 1) := by
    calc
      (∏ i : Fin n,
        if b i = 1 then (QuantumInformation.bitSpin (if a i = 1 then !x i else x i) : ℂ) else 1)
        = ∏ i : Fin n, ((-1 : ℂ) ^ (a i * b i).val *
            (if b i = 1 then (QuantumInformation.bitSpin (x i) : ℂ) else 1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ bitSpin_ite_eq_neg_one_pow (a i) (b i) (x i)
      _ = (∏ i : Fin n, (-1 : ℂ) ^ (a i * b i).val) *
            (∏ i : Fin n, if b i = 1 then (QuantumInformation.bitSpin (x i) : ℂ) else 1) :=
          Finset.prod_mul_distrib
      _ = (-1 : ℂ) ^ (a ⬝ᵥ b).val *
            (∏ i : Fin n, if b i = 1 then (QuantumInformation.bitSpin (x i) : ℂ) else 1) := by
          rw [prod_neg_one_pow_zmod_two (fun i ↦ a i * b i), dotProduct]
  rw [hprod, mul_assoc]

/-- Two multi-qubit Pauli operators $X^a$ and $Z^b$ on `QuantumInformation.QubitSpace n` commute
if and only if their binary support vectors satisfy $a \cdot b = 0$. -/
@[simp]
theorem commutatorOp_pauliXWord_pauliZWord_eq_zero_iff {n : ℕ} (a b : Fin n → ZMod 2) :
    QuantumInformation.commutatorOp (pauliXWord a) (pauliZWord b) = 0 ↔ a ⬝ᵥ b = 0 := by
  rw [QuantumInformation.commutatorOp_def, pauliXWord_comp_pauliZWord]
  constructor
  · intro h
    have hval := congr_arg
      (fun T : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n ↦
        (T (QuantumInformation.ket (fun _ : Fin n ↦ false))).ofLp
          (fun i : Fin n ↦ if a i = 1 then true else false)) h
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply,
      smul_eq_mul, pauliZWord_apply, pauliXWord_apply, QuantumInformation.ket_apply] at hval
    have hket : (fun i : Fin n ↦ if a i = 1 then !(if a i = 1 then true else false)
        else (if a i = 1 then true else false)) = (fun _ : Fin n ↦ false) := by
      ext i; by_cases hai : a i = 1 <;> simp [hai]
    have hspin : (∏ i : Fin n, if b i = 1 then
        (QuantumInformation.bitSpin (if a i = 1 then true else false) : ℂ) else 1) =
        (-1 : ℂ) ^ (a ⬝ᵥ b).val := by
      have hsub : (∏ i : Fin n,
          if b i = 1 then
            (QuantumInformation.bitSpin (if a i = 1 then true else false) : ℂ)
          else 1) = ∏ i : Fin n, (-1 : ℂ) ^ (a i * b i).val := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        generalize a i = u
        generalize b i = v
        induction u using zmod_two_cases <;> induction v using zmod_two_cases <;>
          simp [zmod_two_val_one]
      rw [hsub, prod_neg_one_pow_zmod_two, dotProduct]
    rw [hket] at hval
    simp only [↓reduceIte, mul_one] at hval
    rw [hspin, ← mul_sub_one, mul_eq_zero] at hval
    have hlt : (a ⬝ᵥ b).val < 2 := ZMod.val_lt _
    rcases hval with hpow | hpow
    · have : (-1 : ℂ) ^ (a ⬝ᵥ b).val ≠ 0 := pow_ne_zero _ (by norm_num)
      exact absurd hpow this
    · interval_cases hv : (a ⬝ᵥ b).val
      · exact (ZMod.val_eq_zero _).mp hv
      · norm_num at hpow
  · intro hab
    have hval : (a ⬝ᵥ b).val = 0 := (ZMod.val_eq_zero _).mpr hab
    rw [hval, pow_zero, one_smul, sub_self]

/-- In a CSS code `(H_X, H_Z)` on $n$ qubits, every $X$-stabilizer operator $X^a$
($a \in H_X.\mathrm{generatedBy}$) commutes with every $Z$-stabilizer operator $Z^b$
($b \in H_Z.\mathrm{generatedBy}$): $[X^a, Z^b] = 0$. -/
theorem IsCSSPair.pauli_commute {C_X C_Z : Type*} [Fintype C_X] [Fintype C_Z] {n : ℕ}
    {H_X : Matrix C_X (Fin n) (ZMod 2)} {H_Z : Matrix C_Z (Fin n) (ZMod 2)}
    (h : IsCSSPair H_X H_Z) {a b : Fin n → ZMod 2}
    (ha : a ∈ H_X.generatedBy) (hb : b ∈ H_Z.generatedBy) :
    QuantumInformation.commutatorOp (pauliXWord a) (pauliZWord b) = 0 :=
  (commutatorOp_pauliXWord_pauliZWord_eq_zero_iff a b).mpr (h.dotProduct_eq_zero ha hb)

/-- Every $X$-normalizer operator $X^a$ ($a \in H.\mathrm{checkedBy}$) commutes with every
$Z$-stabilizer operator $Z^b$ ($b \in H.\mathrm{generatedBy}$): $[X^a, Z^b] = 0$. -/
theorem pauli_commute_of_mem_checkedBy {C : Type*} [Fintype C]
    {n : ℕ} {H : Matrix C (Fin n) (ZMod 2)} {a b : Fin n → ZMod 2}
    (ha : a ∈ H.checkedBy) (hb : b ∈ H.generatedBy) :
    QuantumInformation.commutatorOp (pauliXWord a) (pauliZWord b) = 0 :=
  (commutatorOp_pauliXWord_pauliZWord_eq_zero_iff a b).mpr
    (dotProduct_eq_zero_of_mem_checkedBy ha hb)

/-- Every $X$-stabilizer operator $X^a$ ($a \in H.\mathrm{generatedBy}$) commutes with every
$Z$-normalizer operator $Z^b$ ($b \in H.\mathrm{checkedBy}$): $[X^a, Z^b] = 0$. -/
theorem pauli_commute_right_of_mem_checkedBy {C : Type*} [Fintype C]
    {n : ℕ} {H : Matrix C (Fin n) (ZMod 2)} {a b : Fin n → ZMod 2}
    (ha : a ∈ H.generatedBy) (hb : b ∈ H.checkedBy) :
    QuantumInformation.commutatorOp (pauliXWord a) (pauliZWord b) = 0 :=
  (commutatorOp_pauliXWord_pauliZWord_eq_zero_iff a b).mpr
    (dotProduct_eq_zero_right_of_mem_checkedBy ha hb)

end PauliOperators

/-! ### 3. Logical Quotient Space and Dimension Formula -/

section LogicalQuotient

variable {C_X C_Z Q : Type*} [Fintype C_X] [Fintype Q]

/-- The logical $X$-operator quotient space
$H_Z.\mathrm{checkedBy} / (H_X.\mathrm{generatedBy} \cap H_Z.\mathrm{checkedBy})$ of a CSS pair
`(H_X, H_Z)`. -/
abbrev cssLogicalQuotient (H_X : Matrix C_X Q (ZMod 2))
    (H_Z : Matrix C_Z Q (ZMod 2)) : Type _ :=
  H_Z.checkedBy ⧸ (H_X.generatedBy.comap H_Z.checkedBy.subtype)

/-- Definitional expansion of `cssLogicalQuotient`. -/
theorem cssLogicalQuotient_def (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2)) :
    cssLogicalQuotient H_X H_Z =
      (H_Z.checkedBy ⧸ (H_X.generatedBy.comap H_Z.checkedBy.subtype)) := by
  rfl

private lemma mkQ_eq_zero_iff (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2))
    {w : Q → ZMod 2} (hw : w ∈ H_Z.checkedBy) :
    (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ ⟨w, hw⟩ = 0 ↔ w ∈ H_X.generatedBy := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype]

/-- Dimension formula for a CSS code: for any CSS pair `(H_X, H_Z)` on qubit set `Q`, the
$\mathbb{F}_2$-dimension of `cssLogicalQuotient H_X H_Z` equals
`Fintype.card Q - H_X.rank - H_Z.rank`. -/
theorem finrank_cssLogicalQuotient_eq
    {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)} (h : IsCSSPair H_X H_Z) :
    Module.finrank (ZMod 2) (cssLogicalQuotient H_X H_Z) =
      Fintype.card Q - H_X.rank - H_Z.rank := by
  have hle : H_X.generatedBy ≤ H_Z.checkedBy := h.generatedBy_le_checkedBy
  have hquot := Submodule.finrank_quotient_add_finrank
    (H_X.generatedBy.comap H_Z.checkedBy.subtype)
  have hcomap : Module.finrank (ZMod 2) (H_X.generatedBy.comap H_Z.checkedBy.subtype) =
      H_X.rank := by
    rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, Matrix.finrank_generatedBy]
  have hchk : Module.finrank (ZMod 2) H_Z.checkedBy = Fintype.card Q - H_Z.rank :=
    Matrix.finrank_checkedBy H_Z
  have hrZ : H_Z.rank ≤ Fintype.card Q := Matrix.rank_le_card_width H_Z
  rw [hcomap, hchk] at hquot
  dsimp [cssLogicalQuotient]
  rw [Nat.sub_right_comm]
  omega

omit [Fintype C_X] in
/-- Rank compatibility inequality for a CSS pair: `H_X.rank + H_Z.rank ≤ Fintype.card Q`. -/
theorem rank_add_rank_le_card_of_isCSSPair [Finite C_X] [Finite C_Z]
    {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)} (h : IsCSSPair H_X H_Z) :
    H_X.rank + H_Z.rank ≤ Fintype.card Q := by
  let _ := Fintype.ofFinite C_X
  let _ := Fintype.ofFinite C_Z
  have hle : H_X.generatedBy ≤ H_Z.checkedBy := h.generatedBy_le_checkedBy
  have hmono : Module.finrank (ZMod 2) H_X.generatedBy ≤ Module.finrank (ZMod 2) H_Z.checkedBy :=
    Submodule.finrank_mono hle
  rw [Matrix.finrank_generatedBy, Matrix.finrank_checkedBy] at hmono
  have hrZ : H_Z.rank ≤ Fintype.card Q := Matrix.rank_le_card_width H_Z
  omega

end LogicalQuotient

/-! ### 4. Logical $X$ Bases (`IsLogicalXBasis`) -/

section LogicalXBasis

variable {C_X C_Z Q K : Type*} [Fintype C_X] [Fintype Q]

/-- A matrix `L_X : Matrix K Q (ZMod 2)` is a *logical $X$ basis* for `(H_X, H_Z)` if every row
`L_X i` belongs to `H_Z.checkedBy` and the quotient images of its rows form a basis of
`cssLogicalQuotient H_X H_Z`. -/
def IsLogicalXBasis (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2))
    (L_X : Matrix K Q (ZMod 2)) : Prop :=
  ∃ hrow : ∀ i : K, L_X i ∈ H_Z.checkedBy,
    LinearIndependent (ZMod 2)
      (fun i : K ↦ (Submodule.Quotient.mk ⟨L_X i, hrow i⟩ : cssLogicalQuotient H_X H_Z)) ∧
    Submodule.span (ZMod 2) (Set.range fun i : K ↦
      (Submodule.Quotient.mk ⟨L_X i, hrow i⟩ : cssLogicalQuotient H_X H_Z)) = ⊤

/-- Definitional characterization of `IsLogicalXBasis`. -/
theorem isLogicalXBasis_def (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2))
    (L_X : Matrix K Q (ZMod 2)) :
    IsLogicalXBasis H_X H_Z L_X ↔
      ∃ hrow : ∀ i : K, L_X i ∈ H_Z.checkedBy,
        LinearIndependent (ZMod 2)
          (fun i : K ↦ (Submodule.Quotient.mk ⟨L_X i, hrow i⟩ : cssLogicalQuotient H_X H_Z)) ∧
        Submodule.span (ZMod 2) (Set.range fun i : K ↦
          (Submodule.Quotient.mk ⟨L_X i, hrow i⟩ : cssLogicalQuotient H_X H_Z)) = ⊤ := by
  rfl

/-- Every row of a logical $X$ basis belongs to `H_Z.checkedBy`. -/
theorem IsLogicalXBasis.row_mem_checkedBy {H_X : Matrix C_X Q (ZMod 2)}
    {H_Z : Matrix C_Z Q (ZMod 2)} {L_X : Matrix K Q (ZMod 2)}
    (h : IsLogicalXBasis H_X H_Z L_X) (i : K) : L_X i ∈ H_Z.checkedBy :=
  h.choose i

/-- The bundled `Module.Basis` of `cssLogicalQuotient H_X H_Z` induced by a logical $X$ basis
`L_X`. -/
noncomputable def IsLogicalXBasis.basis {H_X : Matrix C_X Q (ZMod 2)}
    {H_Z : Matrix C_Z Q (ZMod 2)} {L_X : Matrix K Q (ZMod 2)}
    (h : IsLogicalXBasis H_X H_Z L_X) :
    Module.Basis K (ZMod 2) (cssLogicalQuotient H_X H_Z) :=
  Module.Basis.mk h.choose_spec.1 h.choose_spec.2.ge

/-- Evaluation of `IsLogicalXBasis.basis` at index `i` is the quotient class of row `L_X i`. -/
@[simp]
theorem IsLogicalXBasis.basis_apply {H_X : Matrix C_X Q (ZMod 2)}
    {H_Z : Matrix C_Z Q (ZMod 2)} {L_X : Matrix K Q (ZMod 2)}
    (h : IsLogicalXBasis H_X H_Z L_X) (i : K) :
    h.basis i = Submodule.Quotient.mk ⟨L_X i, h.row_mem_checkedBy i⟩ := by
  simp [IsLogicalXBasis.basis]

/-- The number of rows of a finite logical $X$ basis equals `Module.finrank (ZMod 2)
(cssLogicalQuotient H_X H_Z)`. -/
theorem IsLogicalXBasis.card_eq_finrank [Fintype K] {H_X : Matrix C_X Q (ZMod 2)}
    {H_Z : Matrix C_Z Q (ZMod 2)} {L_X : Matrix K Q (ZMod 2)}
    (h : IsLogicalXBasis H_X H_Z L_X) :
    Fintype.card K = Module.finrank (ZMod 2) (cssLogicalQuotient H_X H_Z) :=
  (Module.finrank_eq_card_basis h.basis).symm

/-- The rows of a logical $X$ basis are linearly independent in `Q → ZMod 2`. -/
theorem IsLogicalXBasis.linearIndependent_row {H_X : Matrix C_X Q (ZMod 2)}
    {H_Z : Matrix C_Z Q (ZMod 2)} {L_X : Matrix K Q (ZMod 2)}
    (h : IsLogicalXBasis H_X H_Z L_X) :
    LinearIndependent (ZMod 2) L_X.row := by
  rw [linearIndependent_iff']
  intro s c hc i his
  have hsub : (∑ j ∈ s, c j • (⟨L_X j, h.row_mem_checkedBy j⟩ : H_Z.checkedBy)) = 0 := by
    ext q
    have hq := congrFun hc q
    simpa using hq
  have hmk : (∑ j ∈ s, c j • h.basis j) = 0 := by
    have hmap := congrArg (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ hsub
    rw [map_sum, map_zero] at hmap
    convert hmap using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Submodule.mkQ_apply, h.basis_apply]
  exact linearIndependent_iff'.mp h.basis.linearIndependent s c hmk i his

/-- In a CSS pair `(H_X, H_Z)`, the code generated by a logical $X$ basis `L_X` is disjoint from
`H_X.generatedBy`. -/
theorem IsLogicalXBasis.disjoint_generatedBy [Fintype K]
    {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)} {L_X : Matrix K Q (ZMod 2)}
    (hcss : IsCSSPair H_X H_Z) (hbasis : IsLogicalXBasis H_X H_Z L_X) :
    Disjoint L_X.generatedBy H_X.generatedBy := by
  rw [Submodule.disjoint_def]
  intro v hvL hvX
  rw [Matrix.mem_generatedBy_iff] at hvL
  obtain ⟨lam, rfl⟩ := hvL
  have hvZ : lam ᵥ* L_X ∈ H_Z.checkedBy := hcss.generatedBy_le_checkedBy hvX
  have hmk : (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ ⟨lam ᵥ* L_X, hvZ⟩ = 0 :=
    (mkQ_eq_zero_iff H_X H_Z hvZ).mpr hvX
  have hsum : (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ ⟨lam ᵥ* L_X, hvZ⟩ =
      ∑ i : K, lam i • hbasis.basis i := by
    have hvec : (⟨lam ᵥ* L_X, hvZ⟩ : H_Z.checkedBy) =
        ∑ i : K, lam i • ⟨L_X i, hbasis.row_mem_checkedBy i⟩ := by
      ext q
      simp [Matrix.vecMul_eq_sum]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Submodule.mkQ_apply, hbasis.basis_apply]
  rw [hmk] at hsum
  have hlam : ∀ i : K, lam i = 0 :=
    fun i ↦ linearIndependent_iff'.mp hbasis.basis.linearIndependent Finset.univ lam hsum.symm i
      (Finset.mem_univ i)
  simp [Matrix.vecMul_eq_sum, hlam]

/-- In a CSS pair `(H_X, H_Z)`, the supremum `L_X.generatedBy ⊔ H_X.generatedBy` equals
`H_Z.checkedBy`. -/
theorem IsLogicalXBasis.sup_generatedBy_eq_checkedBy [Fintype K]
    {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)} {L_X : Matrix K Q (ZMod 2)}
    (hcss : IsCSSPair H_X H_Z) (hbasis : IsLogicalXBasis H_X H_Z L_X) :
    L_X.generatedBy ⊔ H_X.generatedBy = H_Z.checkedBy := by
  refine le_antisymm (sup_le (Matrix.generatedBy_le_iff.mpr hbasis.row_mem_checkedBy)
    hcss.generatedBy_le_checkedBy) fun w hw ↦ ?_
  let q : cssLogicalQuotient H_X H_Z :=
    (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ ⟨w, hw⟩
  let lam : K → ZMod 2 := hbasis.basis.repr q
  have hq : q = ∑ i : K, lam i • hbasis.basis i := (hbasis.basis.sum_repr q).symm
  have hLmem : lam ᵥ* L_X ∈ H_Z.checkedBy :=
    Matrix.generatedBy_le_iff.mpr hbasis.row_mem_checkedBy
      (Matrix.mem_generatedBy_iff.mpr ⟨lam, rfl⟩)
  have hqL : (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ ⟨lam ᵥ* L_X, hLmem⟩ =
      ∑ i : K, lam i • hbasis.basis i := by
    have hvec : (⟨lam ᵥ* L_X, hLmem⟩ : H_Z.checkedBy) =
        ∑ i : K, lam i • ⟨L_X i, hbasis.row_mem_checkedBy i⟩ := by
      ext x
      simp [Matrix.vecMul_eq_sum]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Submodule.mkQ_apply, hbasis.basis_apply]
  have hdiff_mk : (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ
      ⟨w - lam ᵥ* L_X, H_Z.checkedBy.sub_mem hw hLmem⟩ = 0 := by
    have hsub : (⟨w - lam ᵥ* L_X, H_Z.checkedBy.sub_mem hw hLmem⟩ : H_Z.checkedBy) =
        ⟨w, hw⟩ - ⟨lam ᵥ* L_X, hLmem⟩ := rfl
    rw [hsub, map_sub]
    change q - (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ ⟨lam ᵥ* L_X, hLmem⟩ = 0
    rw [hq, hqL, sub_self]
  have hXmem : w - lam ᵥ* L_X ∈ H_X.generatedBy :=
    (mkQ_eq_zero_iff H_X H_Z (H_Z.checkedBy.sub_mem hw hLmem)).mp hdiff_mk
  have hdecomp : w = lam ᵥ* L_X + (w - lam ᵥ* L_X) := by abel
  rw [hdecomp]
  exact Submodule.add_mem_sup (Matrix.mem_generatedBy_iff.mpr ⟨lam, rfl⟩) hXmem

/-- Existence of a logical $X$ basis indexed by `Fin (Module.finrank (ZMod 2)
(cssLogicalQuotient H_X H_Z))`. -/
theorem exists_isLogicalXBasis (H_X : Matrix C_X Q (ZMod 2)) (H_Z : Matrix C_Z Q (ZMod 2)) :
    ∃ L_X : Matrix (Fin (Module.finrank (ZMod 2) (cssLogicalQuotient H_X H_Z))) Q (ZMod 2),
      IsLogicalXBasis H_X H_Z L_X := by
  let b := Module.finBasis (ZMod 2) (cssLogicalQuotient H_X H_Z)
  have hsurj : ∀ i, ∃ v : H_Z.checkedBy, Submodule.Quotient.mk v = b i :=
    fun i ↦ Submodule.Quotient.mk_surjective _ (b i)
  choose v hv using hsurj
  refine ⟨Matrix.of fun i q ↦ (v i : Q → ZMod 2) q, fun i ↦ (v i).2, ?_⟩
  have hmk : (fun i ↦ (Submodule.Quotient.mk
      ⟨(Matrix.of fun i q ↦ (v i : Q → ZMod 2) q) i, (v i).2⟩ :
      cssLogicalQuotient H_X H_Z)) = b := by
    ext i
    have hvi : (⟨(Matrix.of fun i q ↦ (v i : Q → ZMod 2) q) i, (v i).2⟩ : H_Z.checkedBy) =
        v i := by
      ext q
      rfl
    rw [hvi, hv i]
  rw [hmk]
  exact ⟨b.linearIndependent, b.span_eq⟩

/-- Existence of a logical $X$ basis of row size `Fintype.card Q - H_X.rank - H_Z.rank` for any
CSS pair `(H_X, H_Z)`. -/
theorem exists_isLogicalXBasis_of_isCSSPair
    {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)} (h : IsCSSPair H_X H_Z) :
    ∃ L_X : Matrix (Fin (Fintype.card Q - H_X.rank - H_Z.rank)) Q (ZMod 2),
      IsLogicalXBasis H_X H_Z L_X := by
  rw [← finrank_cssLogicalQuotient_eq h]
  exact exists_isLogicalXBasis H_X H_Z

end LogicalXBasis

/-! ### 5. Coset Representatives and Syndrome-Fiber Coset Decomposition -/

section CosetDecomposition

/-- Coset representative `e₀ + L_Xᵀ *ᵥ lam` of the logical sector `lam : K → ZMod 2` inside the
syndrome coset of `e₀ : Q → ZMod 2`. -/
def cssCosetRep {Q K : Type*} [Fintype K] (e₀ : Q → ZMod 2)
    (L_X : Matrix K Q (ZMod 2)) (lam : K → ZMod 2) : Q → ZMod 2 :=
  e₀ + L_Xᵀ *ᵥ lam

/-- Definitional formula for `cssCosetRep`. -/
theorem cssCosetRep_def {Q K : Type*} [Fintype K] (e₀ : Q → ZMod 2)
    (L_X : Matrix K Q (ZMod 2)) (lam : K → ZMod 2) :
    cssCosetRep e₀ L_X lam = e₀ + L_Xᵀ *ᵥ lam := by
  rfl

/-- Coordinate evaluation of `cssCosetRep`. -/
@[simp]
theorem cssCosetRep_apply {Q K : Type*} [Fintype K] (e₀ : Q → ZMod 2)
    (L_X : Matrix K Q (ZMod 2)) (lam : K → ZMod 2) (q : Q) :
    cssCosetRep e₀ L_X lam q = e₀ q + (L_Xᵀ *ᵥ lam) q := by
  rfl

/-- Row-combination form of `cssCosetRep`: `e₀ + lam ᵥ* L_X`. -/
theorem cssCosetRep_eq_add_vecMul {Q K : Type*} [Fintype K] (e₀ : Q → ZMod 2)
    (L_X : Matrix K Q (ZMod 2)) (lam : K → ZMod 2) :
    cssCosetRep e₀ L_X lam = e₀ + lam ᵥ* L_X := by
  rw [cssCosetRep_def, Matrix.mulVec_transpose]

/-- Adding a logical $X$ combination `L_Xᵀ *ᵥ lam` preserves the $Z$-syndrome when every row of
`L_X` lies in `H_Z.checkedBy`. -/
theorem mulVec_cssCosetRep_eq {C_Z Q K : Type*} [Fintype Q] [Fintype K]
    {H_Z : Matrix C_Z Q (ZMod 2)} (e₀ : Q → ZMod 2)
    {L_X : Matrix K Q (ZMod 2)} (hL : ∀ i : K, L_X i ∈ H_Z.checkedBy) (lam : K → ZMod 2) :
    H_Z *ᵥ cssCosetRep e₀ L_X lam = H_Z *ᵥ e₀ := by
  rw [cssCosetRep_eq_add_vecMul, Matrix.mulVec_add]
  have hzero : H_Z *ᵥ (lam ᵥ* L_X) = 0 :=
    Matrix.mem_checkedBy_iff.mp
      (Matrix.generatedBy_le_iff.mpr hL (Matrix.mem_generatedBy_iff.mpr ⟨lam, rfl⟩))
  rw [hzero, add_zero]

private lemma cssCosetEquiv_aux {C_X C_Z Q K : Type*} [Fintype C_X] [Fintype Q] [Fintype K]
    {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)}
    {L_X : Matrix K Q (ZMod 2)} (hbasis : IsLogicalXBasis H_X H_Z L_X)
    (lam : K → ZMod 2) :
    ∃ hLmem : L_Xᵀ *ᵥ lam ∈ H_Z.checkedBy,
      (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ ⟨L_Xᵀ *ᵥ lam, hLmem⟩ =
        ∑ i : K, lam i • hbasis.basis i := by
  have hLmem : L_Xᵀ *ᵥ lam ∈ H_Z.checkedBy := by
    rw [Matrix.mulVec_transpose]
    exact Matrix.generatedBy_le_iff.mpr hbasis.row_mem_checkedBy
      (Matrix.mem_generatedBy_iff.mpr ⟨lam, rfl⟩)
  refine ⟨hLmem, ?_⟩
  have hvec : (⟨L_Xᵀ *ᵥ lam, hLmem⟩ : H_Z.checkedBy) =
      ∑ i : K, lam i • ⟨L_X i, hbasis.row_mem_checkedBy i⟩ := by
    ext q
    simp [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Submodule.mkQ_apply, hbasis.basis_apply]

private lemma mulVec_congr_fintype {m n α : Type*} [NonUnitalNonAssocSemiring α]
    (inst1 inst2 : Fintype n) (M : Matrix m n α) (v : n → α) :
    @Matrix.mulVec m n α _ inst1 M v = @Matrix.mulVec m n α _ inst2 M v := by
  cases Subsingleton.elim inst1 inst2
  rfl

/-- **CSS Syndrome-Fiber Coset Decomposition**: for a CSS pair `(H_X, H_Z)`, a syndrome
representative `e₀` with `H_Z *ᵥ e₀ = s`, and a logical $X$ basis `L_X`, the map
`(lam, x) ↦ cssCosetRep e₀ L_X lam + x` is an equivalence from
`(K → ZMod 2) × H_X.generatedBy` onto the syndrome fiber `{e : Q → ZMod 2 // H_Z *ᵥ e = s}`. -/
noncomputable def cssCosetEquiv {C_X C_Z Q K : Type*} [Fintype C_X] [Fintype Q]
    [Finite K] {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)}
    (hcss : IsCSSPair H_X H_Z) {e₀ : Q → ZMod 2} {s : C_Z → ZMod 2} (he₀ : H_Z *ᵥ e₀ = s)
    {L_X : Matrix K Q (ZMod 2)} (hbasis : IsLogicalXBasis H_X H_Z L_X) :
    (K → ZMod 2) × H_X.generatedBy ≃ {e : Q → ZMod 2 // H_Z *ᵥ e = s} :=
  let _ := Fintype.ofFinite K
  { toFun := fun p ↦ ⟨cssCosetRep e₀ L_X p.1 + p.2.1,
      by
        rw [Matrix.mulVec_add, mulVec_cssCosetRep_eq e₀ hbasis.row_mem_checkedBy p.1, he₀,
          Matrix.mem_checkedBy_iff.mp (hcss.generatedBy_le_checkedBy p.2.2), add_zero]⟩
    invFun := fun e ↦
      let hw : e.1 - e₀ ∈ H_Z.checkedBy := by
        rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, e.2, he₀, sub_self]
      let lam : K → ZMod 2 := hbasis.basis.repr (Submodule.Quotient.mk ⟨e.1 - e₀, hw⟩)
      let hx : e.1 - e₀ - L_Xᵀ *ᵥ lam ∈ H_X.generatedBy := by
        obtain ⟨hLmem, hqL⟩ := cssCosetEquiv_aux hbasis lam
        have hq : (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ ⟨e.1 - e₀, hw⟩ =
            ∑ i : K, lam i • hbasis.basis i :=
          (hbasis.basis.sum_repr (Submodule.Quotient.mk ⟨e.1 - e₀, hw⟩)).symm
        rw [← mkQ_eq_zero_iff H_X H_Z (H_Z.checkedBy.sub_mem hw hLmem)]
        have hsub : (⟨e.1 - e₀ - L_Xᵀ *ᵥ lam, H_Z.checkedBy.sub_mem hw hLmem⟩ : H_Z.checkedBy) =
            ⟨e.1 - e₀, hw⟩ - ⟨L_Xᵀ *ᵥ lam, hLmem⟩ := rfl
        rw [hsub, map_sub, hq, hqL, sub_self]
      (lam, ⟨e.1 - e₀ - L_Xᵀ *ᵥ lam, hx⟩)
    left_inv := fun p ↦ by
      rcases p with ⟨lam, ⟨x, hx⟩⟩
      obtain ⟨hLmem, hqL⟩ := cssCosetEquiv_aux hbasis lam
      have hXmem : x ∈ H_Z.checkedBy := hcss.generatedBy_le_checkedBy hx
      have hmkX : (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ ⟨x, hXmem⟩ = 0 :=
        (mkQ_eq_zero_iff H_X H_Z hXmem).mpr hx
      have hsub : cssCosetRep e₀ L_X lam + x - e₀ = L_Xᵀ *ᵥ lam + x := by
        rw [cssCosetRep_def]; abel
      have hmk : (H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ
          ⟨cssCosetRep e₀ L_X lam + x - e₀,
            by rw [hsub]; exact H_Z.checkedBy.add_mem hLmem hXmem⟩ =
          ∑ i : K, lam i • hbasis.basis i := by
        have heq : (⟨cssCosetRep e₀ L_X lam + x - e₀,
            by rw [hsub]; exact H_Z.checkedBy.add_mem hLmem hXmem⟩ : H_Z.checkedBy) =
            ⟨L_Xᵀ *ᵥ lam, hLmem⟩ + ⟨x, hXmem⟩ := by
          ext q
          simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply, cssCosetRep_apply]
          abel
        rw [heq, map_add, hqL, hmkX, add_zero]
      have hlam_fun : (hbasis.basis.repr (Submodule.Quotient.mk
          ⟨cssCosetRep e₀ L_X lam + x - e₀,
            by rw [hsub]; exact H_Z.checkedBy.add_mem hLmem hXmem⟩) : K → ZMod 2) = lam := by
        change (hbasis.basis.repr ((H_X.generatedBy.comap H_Z.checkedBy.subtype).mkQ
          ⟨cssCosetRep e₀ L_X lam + x - e₀,
            by rw [hsub]; exact H_Z.checkedBy.add_mem hLmem hXmem⟩) : K → ZMod 2) = lam
        rw [hmk]
        ext i
        change (Finsupp.lapply (R := ZMod 2) i)
          (hbasis.basis.repr (∑ j : K, lam j • hbasis.basis j)) = lam i
        rw [map_sum, map_sum, Finset.sum_eq_single i]
        · rw [map_smul, map_smul, hbasis.basis.repr_self]
          simp
        · intro j _ hji
          rw [map_smul, map_smul, hbasis.basis.repr_self]
          simp [hji]
        · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
      ext1
      · exact hlam_fun
      · apply Subtype.ext
        dsimp only
        rw [hlam_fun, cssCosetRep_def]
        abel
    right_inv := fun e ↦ by
      apply Subtype.ext
      dsimp only
      rw [cssCosetRep_def]
      abel }

/-- Forward evaluation of `cssCosetEquiv`. -/
@[simp]
theorem cssCosetEquiv_apply {C_X C_Z Q K : Type*} [Fintype C_X] [Fintype Q]
    [Fintype K] {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)}
    (hcss : IsCSSPair H_X H_Z) {e₀ : Q → ZMod 2} {s : C_Z → ZMod 2} (he₀ : H_Z *ᵥ e₀ = s)
    {L_X : Matrix K Q (ZMod 2)} (hbasis : IsLogicalXBasis H_X H_Z L_X)
    (p : (K → ZMod 2) × H_X.generatedBy) :
    (cssCosetEquiv hcss he₀ hbasis p).1 = cssCosetRep e₀ L_X p.1 + p.2.1 := by
  simp only [cssCosetEquiv, cssCosetRep, Equiv.coe_fn_mk]
  congr 1
  exact congrArg (e₀ + ·) (mulVec_congr_fintype _ _ L_Xᵀ p.1)

/-- First projection of the inverse of `cssCosetEquiv`. -/
@[simp]
theorem cssCosetEquiv_symm_fst_apply {C_X C_Z Q K : Type*} [Fintype C_X] [Fintype Q]
    [Finite K] {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)}
    (hcss : IsCSSPair H_X H_Z) {e₀ : Q → ZMod 2} {s : C_Z → ZMod 2} (he₀ : H_Z *ᵥ e₀ = s)
    {L_X : Matrix K Q (ZMod 2)} (hbasis : IsLogicalXBasis H_X H_Z L_X)
    (e : {e : Q → ZMod 2 // H_Z *ᵥ e = s}) :
    ((cssCosetEquiv hcss he₀ hbasis).symm e).1 =
      hbasis.basis.repr (Submodule.Quotient.mk ⟨e.1 - e₀, by
        rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, e.2, he₀, sub_self]⟩) := by
  rfl

/-- Second projection of the inverse of `cssCosetEquiv`. -/
@[simp]
theorem cssCosetEquiv_symm_snd_coe {C_X C_Z Q K : Type*} [Fintype C_X] [Fintype Q]
    [Fintype K] {H_X : Matrix C_X Q (ZMod 2)} {H_Z : Matrix C_Z Q (ZMod 2)}
    (hcss : IsCSSPair H_X H_Z) {e₀ : Q → ZMod 2} {s : C_Z → ZMod 2} (he₀ : H_Z *ᵥ e₀ = s)
    {L_X : Matrix K Q (ZMod 2)} (hbasis : IsLogicalXBasis H_X H_Z L_X)
    (e : {e : Q → ZMod 2 // H_Z *ᵥ e = s}) :
    (((cssCosetEquiv hcss he₀ hbasis).symm e).2 : Q → ZMod 2) =
      e.1 - e₀ - L_Xᵀ *ᵥ ((cssCosetEquiv hcss he₀ hbasis).symm e).1 := by
  simp only [cssCosetEquiv, Equiv.coe_fn_symm_mk]
  congr 1
  exact mulVec_congr_fintype _ _ L_Xᵀ _

/-- Summation over a syndrome fiber `{e : Q → ZMod 2 // H_Z *ᵥ e = s}` decomposes into a double
sum over logical cosets `lam : K → ZMod 2` and $X$-stabilizers `x : H_X.generatedBy`. -/
theorem sum_syndromeFiber_eq_sum_cosets {C_X C_Z Q K : Type*} [Fintype C_X]
    [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K] {M : Type*} [AddCommMonoid M]
    (H_X : Matrix C_X Q (ZMod 2)) [Fintype H_X.generatedBy]
    {H_Z : Matrix C_Z Q (ZMod 2)} {s : C_Z → ZMod 2}
    [DecidablePred fun e : Q → ZMod 2 ↦ H_Z *ᵥ e = s]
    (hcss : IsCSSPair H_X H_Z) {e₀ : Q → ZMod 2} (he₀ : H_Z *ᵥ e₀ = s)
    {L_X : Matrix K Q (ZMod 2)} (hbasis : IsLogicalXBasis H_X H_Z L_X)
    (f : (Q → ZMod 2) → M) :
    ∑ e : {e : Q → ZMod 2 // H_Z *ᵥ e = s}, f e.1 =
      ∑ lam : K → ZMod 2, ∑ x : H_X.generatedBy, f (cssCosetRep e₀ L_X lam + x.1) :=
  (Fintype.sum_equiv (cssCosetEquiv hcss he₀ hbasis)
    (fun p ↦ f (cssCosetRep e₀ L_X p.1 + p.2.1)) (fun e ↦ f e.1)
    fun p ↦ (congrArg f (cssCosetEquiv_apply hcss he₀ hbasis p)).symm).symm.trans
    (Fintype.sum_prod_type _)

end CosetDecomposition

/-! ### 6. Redundant-Row Multiplicity Theorem -/

section RowMultiplicity

variable {C_X Q : Type*} [Fintype C_X] [Fintype Q]

/-- **Redundant-Row Fiber Cardinality**: for every $X$-stabilizer $y \in H_X.\mathrm{generatedBy}$,
the fiber $\{u : C_X \to \mathrm{ZMod}\,2 \mid H_X^{\mathsf{T}} u = y\}$ has cardinality
$2^{|C_X| - \mathrm{rank}(H_X)}$. -/
theorem card_vecMul_fiber_eq [DecidableEq C_X] (H_X : Matrix C_X Q (ZMod 2))
    {y : Q → ZMod 2} [DecidablePred fun u : C_X → ZMod 2 ↦ H_Xᵀ *ᵥ u = y]
    (hy : y ∈ H_X.generatedBy) :
    Fintype.card {u : C_X → ZMod 2 // H_Xᵀ *ᵥ u = y} =
      2 ^ (Fintype.card C_X - H_X.rank) := by
  classical
  obtain ⟨u₀, hu₀⟩ := Matrix.mem_generatedBy_iff.mp hy
  rw [← Matrix.mulVec_transpose] at hu₀
  let kerSub : Submodule (ZMod 2) (C_X → ZMod 2) := LinearMap.ker H_Xᵀ.mulVecLin
  have hequiv : kerSub ≃ {u : C_X → ZMod 2 // H_Xᵀ *ᵥ u = y} :=
    { toFun := fun k ↦ ⟨u₀ + k.1, by
        have hk : H_Xᵀ *ᵥ k.1 = 0 := LinearMap.mem_ker.mp k.2
        rw [Matrix.mulVec_add, hu₀, hk, add_zero]⟩
      invFun := fun u ↦ ⟨u.1 - u₀, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, u.2, hu₀, sub_self]⟩
      left_inv := fun k ↦ Subtype.ext (by simp)
      right_inv := fun u ↦ Subtype.ext (by simp) }
  have hcard_eq : Fintype.card {u : C_X → ZMod 2 // H_Xᵀ *ᵥ u = y} = Fintype.card kerSub :=
    (Fintype.card_congr hequiv).symm
  have hnat : (Fintype.card kerSub : ℕ) = 2 ^ Module.finrank (ZMod 2) kerSub := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := kerSub),
      Nat.card_zmod]
  have hrk : Module.finrank (ZMod 2) (LinearMap.range H_Xᵀ.mulVecLin) = H_X.rank := by
    have hrange : LinearMap.range H_Xᵀ.mulVecLin = H_X.generatedBy := by
      ext z
      simp [Matrix.mem_generatedBy_iff]
    rw [hrange, Matrix.finrank_generatedBy]
  have hrn := H_Xᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, hrk] at hrn
  change H_X.rank + Module.finrank (ZMod 2) kerSub = Fintype.card C_X at hrn
  have hfin : Module.finrank (ZMod 2) kerSub = Fintype.card C_X - H_X.rank := by omega
  rw [hcard_eq, hnat, hfin]

/-- **Redundant-Row Summation Identity**: summing $f(r + H_X^{\mathsf{T}} u)$ over all check
indicator vectors $u : C_X \to \mathrm{ZMod}\,2$ equals
$2^{|C_X| - \mathrm{rank}(H_X)} \sum_{x \in H_X.\mathrm{generatedBy}} f(r + x)$. -/
theorem sum_vecMul_eq_two_pow_mul_sum_generatedBy [DecidableEq C_X]
    (H_X : Matrix C_X Q (ZMod 2)) [Fintype H_X.generatedBy] (r : Q → ZMod 2)
    (f : (Q → ZMod 2) → ℝ) :
    ∑ u : C_X → ZMod 2, f (r + H_Xᵀ *ᵥ u) =
      (2 ^ (Fintype.card C_X - H_X.rank) : ℝ) *
        ∑ x : H_X.generatedBy, f (r + x.1) := by
  classical
  let φ : (C_X → ZMod 2) → H_X.generatedBy := fun u ↦
    ⟨H_Xᵀ *ᵥ u, by rw [Matrix.mulVec_transpose]; exact Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩⟩
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv φ), Fintype.sum_sigma]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hconst : ∀ u : {u : C_X → ZMod 2 // φ u = x},
      f (r + H_Xᵀ *ᵥ (Equiv.sigmaFiberEquiv φ ⟨x, u⟩)) = f (r + x.1) := by
    rintro ⟨u, hu⟩
    have hux : H_Xᵀ *ᵥ u = x.1 := congrArg Subtype.val hu
    simp [hux]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfib : Fintype.card {u : C_X → ZMod 2 // φ u = x} =
      Fintype.card {u : C_X → ZMod 2 // H_Xᵀ *ᵥ u = x.1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun u ↦ Subtype.ext_iff)
  rw [hfib, card_vecMul_fiber_eq H_X x.2]
  push_cast
  rfl

end RowMultiplicity

/-! ### 7. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Parity-check matrix of the $[[4, 2, 2]]$ CSS code: single all-ones check on 4 qubits. -/
def fourTwoTwoCheckMatrix : Matrix (Fin 1) (Fin 4) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- The $[[4, 2, 2]]$ parity-check matrix forms a CSS pair with itself. -/
theorem isCSSPair_fourTwoTwo : IsCSSPair fourTwoTwoCheckMatrix fourTwoTwoCheckMatrix := by
  rw [isCSSPair_iff_dotProduct]
  intro i j
  fin_cases i; fin_cases j
  decide

/-- The $[[4, 2, 2]]$ CSS code encodes $4 - 1 - 1 = 2$ logical qubits. -/
theorem finrank_cssLogicalQuotient_fourTwoTwo :
    Module.finrank (ZMod 2)
      (cssLogicalQuotient fourTwoTwoCheckMatrix fourTwoTwoCheckMatrix) = 2 := by
  rw [finrank_cssLogicalQuotient_eq isCSSPair_fourTwoTwo]
  have hrk : fourTwoTwoCheckMatrix.rank = 1 := by
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_eq_span_rows]
    have hli : LinearIndependent (ZMod 2) fourTwoTwoCheckMatrix.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      have h0 := congrFun hc 0
      simpa [fourTwoTwoCheckMatrix] using h0
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  rw [hrk, Fintype.card_fin]

/-- Explicit $2 \times 4$ logical $X$ basis matrix for the $[[4, 2, 2]]$ CSS code. -/
def fourTwoTwoLogicalX : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ (j.val = 0 ∨ j.val = 1)) ∨ (i.val = 1 ∧ (j.val = 0 ∨ j.val = 2))
    then 1 else 0

/-- `fourTwoTwoLogicalX` is a valid logical $X$ basis for the $[[4, 2, 2]]$ CSS code. -/
theorem isLogicalXBasis_fourTwoTwo :
    IsLogicalXBasis fourTwoTwoCheckMatrix fourTwoTwoCheckMatrix fourTwoTwoLogicalX := by
  have hrow : ∀ i : Fin 2, fourTwoTwoLogicalX i ∈ fourTwoTwoCheckMatrix.checkedBy := by
    intro i
    rw [Matrix.mem_checkedBy_iff]
    ext k
    fin_cases k; fin_cases i <;> decide
  refine ⟨hrow, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmem : (∑ j : Fin 2, c j • fourTwoTwoLogicalX j) ∈ fourTwoTwoCheckMatrix.generatedBy := by
      have hsum_eq : (⟨∑ j : Fin 2, c j • fourTwoTwoLogicalX j,
          fourTwoTwoCheckMatrix.checkedBy.sum_mem fun j _ ↦
            fourTwoTwoCheckMatrix.checkedBy.smul_mem (c j) (hrow j)⟩ :
          fourTwoTwoCheckMatrix.checkedBy) =
          ∑ j : Fin 2, c j • ⟨fourTwoTwoLogicalX j, hrow j⟩ := by
        ext q; simp
      have hmk : (fourTwoTwoCheckMatrix.generatedBy.comap
          fourTwoTwoCheckMatrix.checkedBy.subtype).mkQ
          ⟨∑ j : Fin 2, c j • fourTwoTwoLogicalX j,
            fourTwoTwoCheckMatrix.checkedBy.sum_mem fun j _ ↦
              fourTwoTwoCheckMatrix.checkedBy.smul_mem (c j) (hrow j)⟩ = 0 := by
        rw [hsum_eq, map_sum]
        convert hc using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        rfl
      exact (mkQ_eq_zero_iff fourTwoTwoCheckMatrix fourTwoTwoCheckMatrix _).mp hmk
    rw [Matrix.mem_generatedBy_iff] at hmem
    obtain ⟨u, hu⟩ := hmem
    have h3 : u 0 = 0 := by
      simpa [fourTwoTwoCheckMatrix, fourTwoTwoLogicalX, Matrix.vecMul_eq_sum]
        using congrFun hu 3
    have h1 : c 0 = 0 := by
      simpa [fourTwoTwoCheckMatrix, fourTwoTwoLogicalX, Matrix.vecMul_eq_sum, h3]
        using (congrFun hu 1).symm
    have h2 : c 1 = 0 := by
      simpa [fourTwoTwoCheckMatrix, fourTwoTwoLogicalX, Matrix.vecMul_eq_sum, h3]
        using (congrFun hu 2).symm
    fin_cases i
    · exact h1
    · exact h2
  · rw [eq_top_iff]
    intro q _
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hw0 : fourTwoTwoCheckMatrix *ᵥ w = 0 := Matrix.mem_checkedBy_iff.mp hw
    have hwsum : w 0 + w 1 + w 2 + w 3 = 0 := by
      have := congrFun hw0 0
      simpa [fourTwoTwoCheckMatrix, Matrix.mulVec_eq_sum, Fin.sum_univ_four, add_assoc] using this
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i : Fin 2 ↦ if i = 0 then w 1 + w 3 else w 2 + w 3, ?_⟩
    symm
    have heq : (Submodule.Quotient.mk ⟨w, hw⟩ :
        cssLogicalQuotient fourTwoTwoCheckMatrix fourTwoTwoCheckMatrix) -
        ∑ i : Fin 2, (if i = 0 then w 1 + w 3 else w 2 + w 3) •
          Submodule.Quotient.mk ⟨fourTwoTwoLogicalX i, hrow i⟩ = 0 := by
      have hvec : w - ((w 1 + w 3) • fourTwoTwoLogicalX 0 + (w 2 + w 3) • fourTwoTwoLogicalX 1) ∈
          fourTwoTwoCheckMatrix.generatedBy := by
        rw [Matrix.mem_generatedBy_iff]
        refine ⟨fun _ ↦ w 3, ?_⟩
        have h0 : w 0 = w 1 + w 2 + w 3 := by
          have := congrArg (· + (w 1 + w 2 + w 3)) hwsum
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this
        have hvec : (fun _ : Fin 1 ↦ w 3) ᵥ* fourTwoTwoCheckMatrix = fun _ ↦ w 3 := by
          ext q
          simp [Matrix.vecMul_eq_sum, fourTwoTwoCheckMatrix]
        rw [hvec]
        generalize hw1 : w 1 = z1
        generalize hw2 : w 2 = z2
        generalize hw3 : w 3 = z3
        have h0' : w 0 = z1 + z2 + z3 := by rw [h0, hw1, hw2, hw3]
        ext j
        induction z1 using zmod_two_cases <;>
          induction z2 using zmod_two_cases <;>
          induction z3 using zmod_two_cases <;>
          fin_cases j <;>
          simp [fourTwoTwoLogicalX, h0', hw1, hw2, hw3]
      have hmk : (Submodule.Quotient.mk ⟨w, hw⟩ :
          cssLogicalQuotient fourTwoTwoCheckMatrix fourTwoTwoCheckMatrix) -
          ∑ i : Fin 2, (if i = 0 then w 1 + w 3 else w 2 + w 3) •
            Submodule.Quotient.mk ⟨fourTwoTwoLogicalX i, hrow i⟩ =
          (fourTwoTwoCheckMatrix.generatedBy.comap
            fourTwoTwoCheckMatrix.checkedBy.subtype).mkQ
            ⟨w - ((w 1 + w 3) • fourTwoTwoLogicalX 0 + (w 2 + w 3) • fourTwoTwoLogicalX 1),
              fourTwoTwoCheckMatrix.checkedBy.sub_mem hw
                (fourTwoTwoCheckMatrix.checkedBy.add_mem
                  (fourTwoTwoCheckMatrix.checkedBy.smul_mem _ (hrow 0))
                  (fourTwoTwoCheckMatrix.checkedBy.smul_mem _ (hrow 1)))⟩ := by
        simp only [Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq, Submodule.mkQ_apply]
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_sub]
        rfl
      rw [hmk, mkQ_eq_zero_iff]
      exact hvec
    exact sub_eq_zero.mp heq

/-- Standard $3 \times 7$ parity-check matrix of the $[7, 4, 3]$ Hamming code, defining both the
$X$-checks and $Z$-checks of the Steane $[[7, 1, 3]]$ CSS code. -/
def steaneCheckMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ (j.val = 0 ∨ j.val = 2 ∨ j.val = 4 ∨ j.val = 6)) ∨
       (i.val = 1 ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 5 ∨ j.val = 6)) ∨
       (i.val = 2 ∧ (j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6))
    then 1 else 0

/-- The Steane $[[7, 1, 3]]$ parity-check matrix forms a CSS pair with itself. -/
theorem isCSSPair_steane : IsCSSPair steaneCheckMatrix steaneCheckMatrix := by
  rw [isCSSPair_iff_dotProduct]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The Steane $[[7, 1, 3]]$ CSS code encodes $7 - 3 - 3 = 1$ logical qubit. -/
theorem finrank_cssLogicalQuotient_steane :
    Module.finrank (ZMod 2) (cssLogicalQuotient steaneCheckMatrix steaneCheckMatrix) = 1 := by
  rw [finrank_cssLogicalQuotient_eq isCSSPair_steane]
  have hrk : steaneCheckMatrix.rank = 3 := by
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_eq_span_rows]
    have hli : LinearIndependent (ZMod 2) steaneCheckMatrix.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : c 0 = 0 := by
        simpa [steaneCheckMatrix, Fin.sum_univ_three] using congrFun hc 0
      have h1 : c 1 = 0 := by
        simpa [steaneCheckMatrix, Fin.sum_univ_three] using congrFun hc 1
      have h2 : c 2 = 0 := by
        simpa [steaneCheckMatrix, Fin.sum_univ_three] using congrFun hc 3
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  rw [hrk, Fintype.card_fin]

/-- Explicit $1 \times 7$ logical $X$ basis matrix for the Steane $[[7, 1, 3]]$ CSS code, with
weight-3 logical $X$ representative $(1, 1, 1, 0, 0, 0, 0)$. -/
def steaneLogicalX : Matrix (Fin 1) (Fin 7) (ZMod 2) :=
  Matrix.of fun _ j ↦ if j.val < 3 then 1 else 0

/-- `steaneLogicalX` is a valid logical $X$ basis for the Steane $[[7, 1, 3]]$ CSS code. -/
theorem isLogicalXBasis_steane :
    IsLogicalXBasis steaneCheckMatrix steaneCheckMatrix steaneLogicalX := by
  have hrow : ∀ i : Fin 1, steaneLogicalX i ∈ steaneCheckMatrix.checkedBy := by
    intro i
    rw [Matrix.mem_checkedBy_iff]
    ext k
    fin_cases i; fin_cases k <;> decide
  have hne : (steaneCheckMatrix.generatedBy.comap steaneCheckMatrix.checkedBy.subtype).mkQ
      ⟨steaneLogicalX 0, hrow 0⟩ ≠ 0 := by
    intro h0
    rw [mkQ_eq_zero_iff, Matrix.mem_generatedBy_iff] at h0
    obtain ⟨u, hu⟩ := h0
    have h0' : u 0 = 1 := by
      simpa [steaneCheckMatrix, steaneLogicalX, Matrix.vecMul_eq_sum, Fin.sum_univ_three]
        using congrFun hu 0
    have h1' : u 1 = 1 := by
      simpa [steaneCheckMatrix, steaneLogicalX, Matrix.vecMul_eq_sum, Fin.sum_univ_three]
        using congrFun hu 1
    have h2' : u 0 + u 1 = 1 := by
      simpa [steaneCheckMatrix, steaneLogicalX, Matrix.vecMul_eq_sum, Fin.sum_univ_three]
        using congrFun hu 2
    rw [h0', h1'] at h2'
    exact absurd h2' (by decide)
  refine ⟨hrow, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have hc0 : c 0 • (steaneCheckMatrix.generatedBy.comap steaneCheckMatrix.checkedBy.subtype).mkQ
        ⟨steaneLogicalX 0, hrow 0⟩ = 0 := by
      simpa [Submodule.mkQ_apply] using hc
    rcases smul_eq_zero.mp hc0 with hc_zero | hq_zero
    · exact hc_zero
    · exact absurd hq_zero hne
  · have hdim : Module.finrank (ZMod 2)
        (cssLogicalQuotient steaneCheckMatrix steaneCheckMatrix) = 1 :=
      finrank_cssLogicalQuotient_steane
    have hspan_le : Submodule.span (ZMod 2) (Set.range fun i : Fin 1 ↦
        (Submodule.Quotient.mk ⟨steaneLogicalX i, hrow i⟩ :
          cssLogicalQuotient steaneCheckMatrix steaneCheckMatrix)) ≤ ⊤ := le_top
    refine Submodule.eq_of_le_of_finrank_le hspan_le ?_
    rw [Submodule.topEquiv.finrank_eq, hdim, Set.range_unique]
    exact (finrank_span_singleton hne).ge

/-- Negative separation witness: two weight-1 single-qubit checks on the same qubit fail the CSS
orthogonality condition `IsCSSPair`. -/
theorem not_isCSSPair_nonCSS :
    ¬ IsCSSPair (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)) := by
  rw [isCSSPair_iff_dotProduct]
  push Not
  exact ⟨0, 0, by decide⟩

end Witnesses

end PaperLib.QuantumCoding
