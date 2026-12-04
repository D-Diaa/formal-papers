module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases

/-!
# BCH Power-Sum Syndromes, Vandermonde Parity Extension, and Key-Equation Decoding

Algebraic foundations of narrow-sense Bose--Chaudhuri--Hocquenghem (BCH) and Reed--Solomon syndrome
encoding and decoding over arbitrary fields under standard Lean axioms:

1. **Power-sum syndromes (`powerSyndrome`, `IsBCHSyndromeCodeword`)**: For distinct nonzero
   evaluation points `α : ι → F`, words whose power-sum syndromes `∑ i, w i * (α i) ^ m` vanish for
   `1 ≤ m < d` form a linear subspace of minimum Hamming distance at least `d` (the BCH/Vandermonde
   distance bound).
2. **Systematic Vandermonde parity extension (`existsUnique_bch_parity_extension`)**: Given any
   message values outside `d - 1` distinct nonzero check locations `γ : Fin r → ι`, the Vandermonde
   linear system uniquely determines parity symbols on `γ` producing a valid syndrome codeword.
3. **Error locator, error evaluator, key congruence, and Forney's formula**: For an error vector `p`
   supported on `M : Finset ι` (`#M ≤ e`), the error locator polynomial
   `σ(X) = ∏ i ∈ M, (1 - α_i X)` and error evaluator polynomial
   `ω(X) = ∑ i ∈ M, p_i α_i X ∏_{j ∈ M \ {i}} (1 - α_j X)` are coprime, satisfy the key congruence
   `X ^ d ∣ (S(X) σ(X) - ω(X))`, identify error locations via `σ(α_i⁻¹) = 0 ↔ i ∈ M`, recover error
   values via Forney's formula, and are uniquely determined by the `2t × 2t` key-equation linear
   system at the exact error weight `t = #M` while making larger `2m × 2m` systems (`t < m ≤ e`)
   singular.

## Main definitions

* `PaperLib.Coding.powerSyndrome`: the `m`-th power-sum syndrome `∑ i, w i * (α i) ^ m`.
* `PaperLib.Coding.IsBCHSyndromeCodeword`: vanishing of `powerSyndrome α w m` for `1 ≤ m < d`.
* `PaperLib.Coding.bchParityMatrix`: the transposed Vandermonde matrix governing parity extension.
* `PaperLib.Coding.syndromeGenPoly`: the syndrome generating polynomial `∑ l ∈ Ico 1 d, s_l X^l`.
* `PaperLib.Coding.errorLocatorPoly`: the BCH error locator polynomial `∏ i ∈ M, (1 - α_i X)`.
* `PaperLib.Coding.errorEvaluatorPoly`: the BCH error evaluator polynomial.
* `PaperLib.Coding.bchKeyMatrix`, `PaperLib.Coding.bchKeyRhs`: the `2m × 2m` linear system for the
  key congruence `S(X) σ(X) ≡ ω(X) (mod X^{2m+1})`.

## Main results

* `PaperLib.Coding.le_hammingDist_of_isBCHSyndromeCodeword`: distinct words with vanishing first
  `d - 1` power-sum syndromes have Hamming distance at least `d`.
* `PaperLib.Coding.det_bchParityMatrix_ne_zero`,
  `PaperLib.Coding.existsUnique_bch_parity_extension`: unique systematic parity extension at any
  `r` distinct nonzero check locations.
* `PaperLib.Coding.key_equation_dvd`: `X ^ d ∣ (S(X) * σ(X) - ω(X))`.
* `PaperLib.Coding.errorLocatorPoly_eval_inv_eq_zero_iff`: `σ((α i)⁻¹) = 0 ↔ i ∈ M`.
* `PaperLib.Coding.forney_error_value`: Forney's closed-form recovery of `p i` for `i ∈ M`.
* `PaperLib.Coding.isCoprime_errorLocatorPoly_errorEvaluatorPoly`: coprimality of `σ` and `ω`.
* `PaperLib.Coding.eq_of_key_equation_at_card`: uniqueness of `(σ, ω)` at degree bound `#M`.
* `PaperLib.Coding.det_bchKeySquareMatrix_eq_zero_of_card_lt`,
  `PaperLib.Coding.det_bchKeySquareMatrix_ne_zero_and_unique`: exact rank transition of the
  `2m × 2m` key-equation linear system at `m = #M`.

## References

* R. C. Bose and D. K. Ray-Chaudhuri, *On a class of error correcting binary group codes*,
  Information and Control **3** (1960), no. 1, 68--79, `doi:10.1016/S0019-9958(60)90287-4`.
* A. Hocquenghem, *Codes correcteurs d'erreurs*, Chiffres **2** (1959), 147--156.
* G. D. Forney Jr., *On decoding BCH codes*, IEEE Transactions on Information Theory **11** (1965),
  no. 4, 549--557, `doi:10.1109/TIT.1965.1053825`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland Mathematical Library, vol. 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
-/

public section

namespace PaperLib.Coding

open Finset Polynomial
open scoped Matrix

section PowerSyndrome

/-- The `m`-th **power-sum syndrome** `∑ i : ι, w i * (α i) ^ m` of a word `w : ι → R` with respect
to evaluation points `α : ι → R`. -/
def powerSyndrome {R ι : Type*} [CommSemiring R] [Fintype ι]
    (α : ι → R) (w : ι → R) (m : ℕ) : R :=
  ∑ i : ι, w i * (α i) ^ m

/-- Explicit sum expansion of `powerSyndrome`. -/
theorem powerSyndrome_eq_sum {R ι : Type*} [CommSemiring R] [Fintype ι]
    (α : ι → R) (w : ι → R) (m : ℕ) :
    powerSyndrome α w m = ∑ i : ι, w i * (α i) ^ m := by
  rfl

/-- A word `w : ι → R` is a **BCH syndrome codeword** of designed distance `d` with respect to `α`
if its `m`-th power-sum syndrome vanishes for all `1 ≤ m < d`. -/
@[expose] def IsBCHSyndromeCodeword {R ι : Type*} [CommSemiring R] [Fintype ι]
    (α : ι → R) (d : ℕ) (w : ι → R) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < d → powerSyndrome α w m = 0

/-- The power-sum syndrome of the zero word vanishes. -/
@[simp]
theorem powerSyndrome_zero {R ι : Type*} [CommSemiring R] [Fintype ι] (α : ι → R) (m : ℕ) :
    powerSyndrome α (0 : ι → R) m = 0 := by
  simp [powerSyndrome]

/-- `powerSyndrome` is additive in the word `w`. -/
theorem powerSyndrome_add {R ι : Type*} [CommSemiring R] [Fintype ι]
    (α : ι → R) (w₁ w₂ : ι → R) (m : ℕ) :
    powerSyndrome α (w₁ + w₂) m = powerSyndrome α w₁ m + powerSyndrome α w₂ m := by
  simp only [powerSyndrome, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `powerSyndrome` commutes with subtraction over a commutative ring. -/
theorem powerSyndrome_sub {R ι : Type*} [CommRing R] [Fintype ι]
    (α : ι → R) (w₁ w₂ : ι → R) (m : ℕ) :
    powerSyndrome α (w₁ - w₂) m = powerSyndrome α w₁ m - powerSyndrome α w₂ m := by
  simp only [powerSyndrome, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Adding a BCH syndrome codeword `c` to an error vector `p` preserves the first `d - 1` power-sum
syndromes: `powerSyndrome α (c + p) m = powerSyndrome α p m` for `1 ≤ m < d`. -/
theorem powerSyndrome_add_of_isBCHSyndromeCodeword {R ι : Type*} [CommSemiring R] [Fintype ι]
    {α : ι → R} {d : ℕ} {c : ι → R} (hc : IsBCHSyndromeCodeword α d c) (p : ι → R)
    {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m < d) :
    powerSyndrome α (c + p) m = powerSyndrome α p m := by
  rw [powerSyndrome_add, hc m hm₁ hm₂, zero_add]

/-- **BCH minimum-distance bound**: over a field `F`, if `α : ι → F` is injective and nowhere zero,
then any two distinct BCH syndrome codewords `c₁ ≠ c₂` of designed distance `d` satisfy
`d ≤ hammingDist c₁ c₂`. -/
theorem le_hammingDist_of_isBCHSyndromeCodeword {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {α : ι → F} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    {d : ℕ} {c₁ c₂ : ι → F} (hc₁ : IsBCHSyndromeCodeword α d c₁)
    (hc₂ : IsBCHSyndromeCodeword α d c₂) (hne : c₁ ≠ c₂) :
    d ≤ hammingDist c₁ c₂ := by
  classical
  let E : Finset ι := Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i
  have hE_card : E.card = hammingDist c₁ c₂ := by simp [E, hammingDist]
  rw [← hE_card]
  by_contra hlt
  push Not at hlt
  have hE_nonempty : E.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext i
    by_contra hci
    have : i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
    rw [hempty] at this
    exact Finset.notMem_empty i this
  let r := E.card
  have hr_pos : 0 < r := Finset.Nonempty.card_pos hE_nonempty
  let eqv : Fin r ≃ E := E.equivFin.symm
  let emb : Fin r → ι := fun k ↦ (eqv k).1
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    eqv.injective (Subtype.ext hab)
  let V : Matrix (Fin r) (Fin r) F := (Matrix.vandermonde fun k ↦ α (emb k))ᵀ
  let u : Fin r → F := fun k ↦ (c₁ (emb k) - c₂ (emb k)) * α (emb k)
  have hVu : V.mulVec u = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.vandermonde_apply, u,
      Pi.zero_apply]
    have hpow : ∑ k : Fin r, (α (emb k)) ^ (j : ℕ) * ((c₁ (emb k) - c₂ (emb k)) * α (emb k)) =
        ∑ k : Fin r, (c₁ (emb k) - c₂ (emb k)) * (α (emb k)) ^ ((j : ℕ) + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hpow]
    have hsumE : ∑ k : Fin r, (c₁ (emb k) - c₂ (emb k)) * (α (emb k)) ^ ((j : ℕ) + 1) =
        ∑ x : E, (c₁ x.1 - c₂ x.1) * (α x.1) ^ ((j : ℕ) + 1) :=
      Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
    rw [hsumE, Finset.sum_coe_sort E fun i ↦ (c₁ i - c₂ i) * (α i) ^ ((j : ℕ) + 1)]
    have hfull : ∑ i ∈ E, (c₁ i - c₂ i) * (α i) ^ ((j : ℕ) + 1) =
        powerSyndrome α (c₁ - c₂) ((j : ℕ) + 1) := by
      unfold powerSyndrome
      refine Finset.sum_subset (Finset.subset_univ E) fun i _ hiE ↦ ?_
      have heq : c₁ i = c₂ i := by
        by_contra hci
        exact hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
      simp [heq]
    rw [hfull, powerSyndrome_sub, hc₁ ((j : ℕ) + 1) (by omega) (by omega),
      hc₂ ((j : ℕ) + 1) (by omega) (by omega), sub_self]
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hα_inj.comp hemb_inj
  have hu0 : u = 0 := by
    have hunit : IsUnit V.det := Ne.isUnit hdet
    have hmul := congrArg V⁻¹.mulVec hVu
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  let k₀ : Fin r := ⟨0, hr_pos⟩
  have hk₀ := congrFun hu0 k₀
  simp only [u, Pi.zero_apply, mul_eq_zero] at hk₀
  rcases hk₀ with hsub0 | hα0
  · have hmem : emb k₀ ∈ E := (eqv k₀).2
    exact (Finset.mem_filter.mp hmem).2 (sub_eq_zero.mp hsub0)
  · exact hα_ne (emb k₀) hα0

end PowerSyndrome

section ParityExtension

/-- The `r × r` matrix `M_{m, j} = (α_j)^{m + 1}` governing systematic BCH parity extension at check
evaluation points `β : Fin r → R`. -/
def bchParityMatrix {R : Type*} [CommSemiring R] {r : ℕ} (β : Fin r → R) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun m j ↦ (β j) ^ ((m : ℕ) + 1)

/-- Entry evaluation of `bchParityMatrix`. -/
theorem bchParityMatrix_apply {R : Type*} [CommSemiring R] {r : ℕ} (β : Fin r → R)
    (m j : Fin r) :
    bchParityMatrix β m j = (β j) ^ ((m : ℕ) + 1) := by
  rfl

/-- When the check evaluation points `β : Fin r → F` over a field `F` are pairwise distinct and
nonzero, `bchParityMatrix β` has nonzero determinant. -/
theorem det_bchParityMatrix_ne_zero {F : Type*} [Field F] {r : ℕ} {β : Fin r → F}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ j, β j ≠ 0) :
    (bchParityMatrix β).det ≠ 0 := by
  classical
  have hfac : bchParityMatrix β = (Matrix.vandermonde β)ᵀ * Matrix.diagonal β := by
    ext m j
    simp [bchParityMatrix, Matrix.mul_apply, Matrix.diagonal_apply, pow_succ]
  rw [hfac, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  refine mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hβ_inj) ?_
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hβ_ne j

/-- **Systematic BCH Vandermonde parity extension**: for any base word `w₀ : ι → F` and any `r`
check coordinates `γ : Fin r → ι` whose evaluation points `α (γ j)` are pairwise distinct and
nonzero, there exists a unique parity vector `p : Fin r → F` such that the adjusted word
`i ↦ w₀ i + ∑_{γ j = i} p j` satisfies `IsBCHSyndromeCodeword α (r + 1)` (in particular, when
`w₀` is supported outside the range of `γ`, this extends `w₀` to a systematic codeword). -/
theorem existsUnique_bch_parity_extension {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {α : ι → F} {r : ℕ} {γ : Fin r → ι}
    (hα_inj : Function.Injective (α ∘ γ)) (hα_ne : ∀ j, α (γ j) ≠ 0) (w₀ : ι → F) :
    ∃! p : Fin r → F,
      IsBCHSyndromeCodeword α (r + 1)
        (fun i ↦ w₀ i + ∑ j ∈ Finset.univ.filter (fun j ↦ γ j = i), p j) := by
  let M := bchParityMatrix (α ∘ γ)
  have hdet : M.det ≠ 0 := det_bchParityMatrix_ne_zero hα_inj hα_ne
  have hunit : IsUnit M.det := Ne.isUnit hdet
  let rhs : Fin r → F := fun m ↦ -(powerSyndrome α w₀ ((m : ℕ) + 1))
  have hsys : ∀ p : Fin r → F,
      IsBCHSyndromeCodeword α (r + 1)
        (fun i ↦ w₀ i + ∑ j ∈ Finset.univ.filter (fun j ↦ γ j = i), p j) ↔
      M.mulVec p = rhs := by
    intro p
    have hsyn : ∀ m : Fin r,
        powerSyndrome α (fun i ↦ w₀ i + ∑ j ∈ Finset.univ.filter (fun j ↦ γ j = i), p j)
          ((m : ℕ) + 1) = powerSyndrome α w₀ ((m : ℕ) + 1) + (M.mulVec p) m := by
      intro m
      rw [show (fun i ↦ w₀ i + ∑ j ∈ Finset.univ.filter (fun j ↦ γ j = i), p j) =
          w₀ + (fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ γ j = i), p j) from rfl,
        powerSyndrome_add]
      congr 1
      unfold powerSyndrome
      simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [M, bchParityMatrix, mul_comm]
    constructor
    · intro hcode
      ext m
      have hm := hcode ((m : ℕ) + 1) (by omega) (by omega)
      rw [hsyn m] at hm
      simp only [rhs]
      exact eq_neg_of_add_eq_zero_right hm
    · intro hmul m hm₁ hm₂
      let m' : Fin r := ⟨m - 1, by omega⟩
      have hm_eq : (m' : ℕ) + 1 = m := by dsimp [m']; omega
      rw [← hm_eq, hsyn m', congrFun hmul m']
      simp [rhs]
  refine ⟨M⁻¹.mulVec rhs, (hsys _).mpr ?_, fun p hp ↦ ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  · have hmp : M.mulVec p = rhs := (hsys p).mp hp
    have hinv := congrArg M⁻¹.mulVec hmp
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hinv

end ParityExtension

section KeyEquationAndForney

/-- The **syndrome generating polynomial** `S(X) = ∑_{l=1}^{d-1} s_l X^l`. -/
noncomputable def syndromeGenPoly {R : Type*} [CommSemiring R] (s : ℕ → R) (d : ℕ) : R[X] :=
  ∑ l ∈ Finset.Ico 1 d, C (s l) * X ^ l

/-- Explicit sum expansion of `syndromeGenPoly`. -/
theorem syndromeGenPoly_eq_sum {R : Type*} [CommSemiring R] (s : ℕ → R) (d : ℕ) :
    syndromeGenPoly s d = ∑ l ∈ Finset.Ico 1 d, C (s l) * X ^ l := by
  rfl

/-- The constant coefficient of `syndromeGenPoly s d` is `0`. -/
@[simp]
theorem coeff_zero_syndromeGenPoly {R : Type*} [CommSemiring R] (s : ℕ → R) (d : ℕ) :
    (syndromeGenPoly s d).coeff 0 = 0 := by
  unfold syndromeGenPoly
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl_ne : (0 : ℕ) ≠ l := by
    have := (Finset.mem_Ico.mp hl).1
    omega
  rw [coeff_C_mul, coeff_X_pow]
  simp only [hl_ne, ↓reduceIte, mul_zero]

/-- For `1 ≤ l < d`, the `l`-th coefficient of `syndromeGenPoly s d` is `s l`. -/
theorem coeff_syndromeGenPoly_of_mem {R : Type*} [CommSemiring R] (s : ℕ → R) {d l : ℕ}
    (hl₁ : 1 ≤ l) (hl₂ : l < d) :
    (syndromeGenPoly s d).coeff l = s l := by
  unfold syndromeGenPoly
  rw [finsetSum_coeff]
  have hmem : l ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨hl₁, hl₂⟩
  rw [Finset.sum_eq_single l]
  · rw [coeff_C_mul, coeff_X_pow]
    simp only [↓reduceIte, mul_one]
  · intro b _ hbl
    have hlb : l ≠ b := hbl.symm
    rw [coeff_C_mul, coeff_X_pow]
    simp only [hlb, ↓reduceIte, mul_zero]
  · intro hnot
    exact absurd hmem hnot

/-- The **BCH error locator polynomial** `σ(X) = ∏_{i ∈ M} (1 - α_i X)`. -/
noncomputable def errorLocatorPoly {R ι : Type*} [CommRing R] (α : ι → R) (M : Finset ι) : R[X] :=
  ∏ i ∈ M, (1 - C (α i) * X)

/-- The **BCH error evaluator polynomial**
`ω(X) = ∑_{i ∈ M} p_i α_i X ∏_{j ∈ M \ {i}} (1 - α_j X)`. -/
noncomputable def errorEvaluatorPoly {R ι : Type*} [CommRing R] [DecidableEq ι]
    (α p : ι → R) (M : Finset ι) : R[X] :=
  ∑ i ∈ M, C (p i * α i) * X * ∏ j ∈ M.erase i, (1 - C (α j) * X)

/-- The constant term of `errorLocatorPoly α M` is `1`. -/
@[simp]
theorem coeff_zero_errorLocatorPoly {R ι : Type*} [CommRing R] (α : ι → R) (M : Finset ι) :
    (errorLocatorPoly α M).coeff 0 = 1 := by
  unfold errorLocatorPoly
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp

/-- The constant term of `errorEvaluatorPoly α p M` is `0`. -/
@[simp]
theorem coeff_zero_errorEvaluatorPoly {R ι : Type*} [CommRing R] [DecidableEq ι]
    (α p : ι → R) (M : Finset ι) :
    (errorEvaluatorPoly α p M).coeff 0 = 0 := by
  unfold errorEvaluatorPoly
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, map_sum]
  simp

/-- The degree of `errorLocatorPoly α M` is at most `#M`. -/
theorem natDegree_errorLocatorPoly_le {R ι : Type*} [CommRing R] (α : ι → R) (M : Finset ι) :
    (errorLocatorPoly α M).natDegree ≤ M.card := by
  classical
  unfold errorLocatorPoly
  induction M using Finset.induction_on with
  | empty => simp
  | @insert a S haS ih =>
    rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS]
    refine (natDegree_mul_le (p := 1 - C (α a) * X) (q := ∏ i ∈ S, (1 - C (α i) * X))).trans ?_
    have hlin : (1 - C (α a) * X).natDegree ≤ 1 := by
      refine (natDegree_sub_le 1 (C (α a) * X)).trans ?_
      by_cases ha0 : α a = 0
      · simp [ha0]
      · simp [natDegree_C_mul_X _ ha0]
    omega

/-- Over a domain, if `α i ≠ 0` for all `i ∈ M`, then `errorLocatorPoly α M` has exact degree
`#M`. -/
theorem natDegree_errorLocatorPoly_eq {R ι : Type*} [CommRing R] [IsDomain R]
    {α : ι → R} {M : Finset ι} (hα : ∀ i ∈ M, α i ≠ 0) :
    (errorLocatorPoly α M).natDegree = M.card := by
  classical
  induction M using Finset.induction_on with
  | empty => simp [errorLocatorPoly]
  | @insert a S haS ih =>
    have ha0 : α a ≠ 0 := hα a (Finset.mem_insert_self a S)
    have hS : ∀ i ∈ S, α i ≠ 0 := fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    have hlin_deg : (1 - C (α a) * X).natDegree = 1 := by
      have hsub : (1 - C (α a) * X : R[X]) = -(C (α a) * X) + C 1 := by
        simp [sub_eq_add_neg, add_comm]
      rw [hsub, natDegree_add_C, natDegree_neg, natDegree_C_mul_X _ ha0]
    have hlin_ne : (1 - C (α a) * X : R[X]) ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hlin_deg
      exact zero_ne_one hlin_deg
    have hprod_ne : errorLocatorPoly α S ≠ 0 := by
      intro h0
      have hc := coeff_zero_errorLocatorPoly α S
      rw [h0, coeff_zero] at hc
      exact zero_ne_one hc
    have hins : errorLocatorPoly α (insert a S) = (1 - C (α a) * X) * errorLocatorPoly α S := by
      unfold errorLocatorPoly
      exact Finset.prod_insert haS
    rw [hins, Finset.card_insert_of_notMem haS, natDegree_mul hlin_ne hprod_ne, hlin_deg,
      ih hS, add_comm]

/-- The degree of `errorEvaluatorPoly α p M` is at most `#M`. -/
theorem natDegree_errorEvaluatorPoly_le {R ι : Type*} [CommRing R] [DecidableEq ι]
    (α p : ι → R) (M : Finset ι) :
    (errorEvaluatorPoly α p M).natDegree ≤ M.card := by
  unfold errorEvaluatorPoly
  refine natDegree_sum_le_of_forall_le M _ fun i hi ↦ ?_
  have hcard : (M.erase i).card + 1 = M.card := Finset.card_erase_add_one hi
  refine (natDegree_mul_le (p := C (p i * α i) * X)
    (q := errorLocatorPoly α (M.erase i))).trans ?_
  have h1 : (C (p i * α i) * X).natDegree ≤ 1 := by
    by_cases h0 : p i * α i = 0
    · simp [h0]
    · rw [natDegree_C_mul_X _ h0]
  have h2 := natDegree_errorLocatorPoly_le α (M.erase i)
  omega

private lemma telescoping_geom_mul_one_sub {R : Type*} [CommRing R] (a : R) {d : ℕ}
    (hd : 1 ≤ d) :
    (∑ l ∈ Finset.Ico 1 d, C (a ^ l) * X ^ l) * (1 - C a * X) =
      C a * X - C (a ^ d) * X ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega), add_mul, ih]
    have hpow : C (a ^ (m + 1)) * X ^ (m + 1) * (1 - C a * X) =
        C (a ^ (m + 1)) * X ^ (m + 1) - C (a ^ (m + 2)) * X ^ (m + 2) := by
      rw [mul_sub, mul_one, show a ^ (m + 2) = a ^ (m + 1) * a from pow_succ a (m + 1),
        map_mul, pow_succ X (m + 1)]
      ring
    rw [hpow]
    ring

/-- **BCH key congruence**: if the error vector `p : ι → R` vanishes outside `M : Finset ι`, then
for every `d ≥ 1`,
`X ^ d ∣ (syndromeGenPoly (powerSyndrome α p) d * errorLocatorPoly α M - errorEvaluatorPoly α p M)`.
-/
theorem key_equation_dvd {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (α p : ι → R) (M : Finset ι) (hp : ∀ i, i ∉ M → p i = 0) {d : ℕ} (hd : 1 ≤ d) :
    X ^ d ∣
      syndromeGenPoly (powerSyndrome α p) d * errorLocatorPoly α M -
        errorEvaluatorPoly α p M := by
  have hS : syndromeGenPoly (powerSyndrome α p) d =
      ∑ i ∈ M, C (p i) * ∑ l ∈ Finset.Ico 1 d, C ((α i) ^ l) * X ^ l := by
    unfold syndromeGenPoly powerSyndrome
    have htrim : ∀ l : ℕ, (∑ i : ι, p i * (α i) ^ l) = ∑ i ∈ M, p i * (α i) ^ l := by
      intro l
      symm
      refine Finset.sum_subset (Finset.subset_univ M) fun i _ hiM ↦ ?_
      simp [hp i hiM]
    simp_rw [htrim, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, mul_assoc]
  rw [hS, Finset.sum_mul]
  have hterm : ∀ i ∈ M,
      C (p i) * (∑ l ∈ Finset.Ico 1 d, C ((α i) ^ l) * X ^ l) * errorLocatorPoly α M =
        C (p i * α i) * X * (∏ j ∈ M.erase i, (1 - C (α j) * X)) -
          X ^ d * (C (p i * (α i) ^ d) * ∏ j ∈ M.erase i, (1 - C (α j) * X)) := by
    intro i hi
    have hsplit : errorLocatorPoly α M =
        (1 - C (α i) * X) * ∏ j ∈ M.erase i, (1 - C (α j) * X) := by
      unfold errorLocatorPoly
      rw [← Finset.mul_prod_erase M _ hi]
    rw [hsplit]
    have htele := telescoping_geom_mul_one_sub (α i) hd
    calc C (p i) * (∑ l ∈ Finset.Ico 1 d, C ((α i) ^ l) * X ^ l) *
            ((1 - C (α i) * X) * ∏ j ∈ M.erase i, (1 - C (α j) * X))
        = C (p i) * ((∑ l ∈ Finset.Ico 1 d, C ((α i) ^ l) * X ^ l) * (1 - C (α i) * X)) *
            ∏ j ∈ M.erase i, (1 - C (α j) * X) := by ring
      _ = C (p i) * (C (α i) * X - C ((α i) ^ d) * X ^ d) *
            ∏ j ∈ M.erase i, (1 - C (α j) * X) := by rw [htele]
      _ = C (p i * α i) * X * (∏ j ∈ M.erase i, (1 - C (α j) * X)) -
            X ^ d * (C (p i * (α i) ^ d) * ∏ j ∈ M.erase i, (1 - C (α j) * X)) := by
          simp only [map_mul]
          ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine ⟨-(∑ i ∈ M, C (p i * (α i) ^ d) * ∏ j ∈ M.erase i, (1 - C (α j) * X)), ?_⟩
  unfold errorEvaluatorPoly
  ring

/-- **Error location via inverse roots**: over a field `F`, if `α : ι → F` is injective and nowhere
zero, then `(errorLocatorPoly α M).eval ((α i)⁻¹) = 0 ↔ i ∈ M`. -/
theorem errorLocatorPoly_eval_inv_eq_zero_iff {F ι : Type*} [Field F]
    {α : ι → F} (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0)
    (M : Finset ι) (i : ι) :
    (errorLocatorPoly α M).eval ((α i)⁻¹) = 0 ↔ i ∈ M := by
  unfold errorLocatorPoly
  rw [eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hjM, hj0⟩
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hj0
    have hij : α j = α i := by
      have hmul := congrArg (· * α i) hj0.symm
      simpa [mul_assoc, inv_mul_cancel₀ (hα_ne i)] using hmul
    exact hα_inj hij ▸ hjM
  · intro hiM
    refine ⟨i, hiM, ?_⟩
    simp [mul_inv_cancel₀ (hα_ne i)]

/-- **Forney's error-value formula**: over a field `F` with injective nonzero evaluation points `α`,
every `i ∈ M` satisfies `∏_{j ∈ M \ {i}} (1 - α_j α_i⁻¹) ≠ 0` and
`p i = (errorEvaluatorPoly α p M).eval ((α i)⁻¹) * (∏_{j ∈ M \ {i}} (1 - α_j (α i)⁻¹))⁻¹`. -/
theorem forney_error_value {F ι : Type*} [Field F] [DecidableEq ι]
    {α : ι → F} (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0)
    (p : ι → F) {M : Finset ι} {i : ι} (hi : i ∈ M) :
    (∏ j ∈ M.erase i, (1 - α j * (α i)⁻¹)) ≠ 0 ∧
      p i = (errorEvaluatorPoly α p M).eval ((α i)⁻¹) *
        (∏ j ∈ M.erase i, (1 - α j * (α i)⁻¹))⁻¹ := by
  have hprod_ne : (∏ j ∈ M.erase i, (1 - α j * (α i)⁻¹)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    intro h0
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have heq : α j * (α i)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have hmul := congrArg (· * α i) heq
    simp only [one_mul, inv_mul_cancel_right₀ (hα_ne i)] at hmul
    exact hne (hα_inj hmul)
  refine ⟨hprod_ne, ?_⟩
  have heval : (errorEvaluatorPoly α p M).eval ((α i)⁻¹) =
      p i * ∏ j ∈ M.erase i, (1 - α j * (α i)⁻¹) := by
    unfold errorEvaluatorPoly
    rw [← coe_evalRingHom, map_sum, Finset.sum_eq_single i]
    · simp only [coe_evalRingHom, eval_mul, eval_C, eval_X, eval_prod, eval_sub, eval_one,
        mul_assoc, mul_inv_cancel_left₀ (hα_ne i)]
    · intro k _ hki
      have hi_mem : i ∈ M.erase k := Finset.mem_erase.mpr ⟨hki.symm, hi⟩
      rw [coe_evalRingHom, eval_mul, eval_prod, Finset.prod_eq_zero hi_mem]
      · simp
      · simp [mul_inv_cancel₀ (hα_ne i)]
    · intro hnot
      exact absurd hi hnot
  rw [heval, mul_inv_cancel_right₀ hprod_ne]

/-- **Coprimality of `errorLocatorPoly` and `errorEvaluatorPoly`**: when `α` is injective and
nowhere zero on `M` and `p i ≠ 0` for all `i ∈ M`, `errorLocatorPoly α M` and
`errorEvaluatorPoly α p M` are coprime in `F[X]`. -/
theorem isCoprime_errorLocatorPoly_errorEvaluatorPoly {F ι : Type*} [Field F] [DecidableEq ι]
    {α p : ι → F} (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0)
    {M : Finset ι} (hp : ∀ i ∈ M, p i ≠ 0) :
    IsCoprime (errorLocatorPoly α M) (errorEvaluatorPoly α p M) := by
  unfold errorLocatorPoly
  refine IsCoprime.prod_left fun i hi ↦ ?_
  set ω := errorEvaluatorPoly α p M
  set c := ω.eval ((α i)⁻¹)
  have hc_ne : c ≠ 0 := by
    obtain ⟨_, hforney⟩ := forney_error_value hα_inj hα_ne p hi
    intro hc0
    dsimp only [c, ω] at hc0
    rw [hc0, zero_mul] at hforney
    exact hp i hi hforney
  have hdvd : (X - C ((α i)⁻¹)) ∣ (ω - C c) := by
    rw [Polynomial.dvd_iff_isRoot]
    simp [Polynomial.IsRoot, c]
  rcases hdvd with ⟨q, hq⟩
  have hlin : C (-((α i)⁻¹)) * (1 - C (α i) * X) = X - C ((α i)⁻¹) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel₀ (hα_ne i)]
    simp only [map_neg, map_one]
    ring
  refine ⟨-(C (c⁻¹) * C (-((α i)⁻¹)) * q), C (c⁻¹), ?_⟩
  have hsub : ω - (X - C ((α i)⁻¹)) * q = C c := by
    rw [← hq]
    ring
  calc -(C (c⁻¹) * C (-((α i)⁻¹)) * q) * (1 - C (α i) * X) + C (c⁻¹) * ω
      = C (c⁻¹) * (ω - (C (-((α i)⁻¹)) * (1 - C (α i) * X)) * q) := by ring
    _ = C (c⁻¹) * (ω - (X - C ((α i)⁻¹)) * q) := by rw [hlin]
    _ = C (c⁻¹) * C c := by rw [hsub]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]

/-- **Cross-multiplication identity for key-equation solutions**: if `#M ≤ e` and `(σ', ω')` satisfy
`σ'.natDegree ≤ e`, `ω'.natDegree ≤ e`, and
`X ^ (2 * e + 1) ∣ syndromeGenPoly (powerSyndrome α p) (2 * e + 1) * σ' - ω'`, then
`errorEvaluatorPoly α p M * σ' = errorLocatorPoly α M * ω'`. -/
theorem key_equation_cross_mul_eq {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {α p : ι → F} {M : Finset ι} (hp : ∀ i, i ∉ M → p i = 0) {e : ℕ} (hM : M.card ≤ e)
    {σ' ω' : F[X]} (hσ' : σ'.natDegree ≤ e) (hω' : ω'.natDegree ≤ e)
    (hdvd' : X ^ (2 * e + 1) ∣
      syndromeGenPoly (powerSyndrome α p) (2 * e + 1) * σ' - ω') :
    errorEvaluatorPoly α p M * σ' = errorLocatorPoly α M * ω' := by
  set S := syndromeGenPoly (powerSyndrome α p) (2 * e + 1)
  set σ := errorLocatorPoly α M
  set ω := errorEvaluatorPoly α p M
  have hdvd : X ^ (2 * e + 1) ∣ S * σ - ω := key_equation_dvd α p M hp (by omega)
  have hcomb : ω * σ' - σ * ω' = σ * (S * σ' - ω') - σ' * (S * σ - ω) := by ring
  have hdvd_diff : X ^ (2 * e + 1) ∣ ω * σ' - σ * ω' := by
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd' σ) (dvd_mul_of_dvd_right hdvd σ')
  by_contra hne
  have hsub_ne : ω * σ' - σ * ω' ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_ge : 2 * e + 1 ≤ (ω * σ' - σ * ω').natDegree := by
    have hmon := natDegree_le_of_dvd hdvd_diff hsub_ne
    simpa [natDegree_X_pow] using hmon
  have hdeg_le : (ω * σ' - σ * ω').natDegree ≤ 2 * e := by
    have hω_deg : ω.natDegree ≤ M.card := natDegree_errorEvaluatorPoly_le α p M
    have hσ_deg : σ.natDegree ≤ M.card := natDegree_errorLocatorPoly_le α M
    refine (natDegree_sub_le (ω * σ') (σ * ω')).trans (max_le ?_ ?_)
    · have := natDegree_mul_le (p := ω) (q := σ')
      omega
    · have := natDegree_mul_le (p := σ) (q := ω')
      omega
  omega

/-- **Uniqueness of the key-equation solution at exact error weight**: if `M = {i | p i ≠ 0}` and
`(σ', ω')` satisfy `σ'.coeff 0 = 1`, `σ'.natDegree ≤ #M`, `ω'.natDegree ≤ #M`, and
`X ^ (2 * #M + 1) ∣ syndromeGenPoly (powerSyndrome α p) (2 * #M + 1) * σ' - ω'`, then
`σ' = errorLocatorPoly α M` and `ω' = errorEvaluatorPoly α p M`. -/
theorem eq_of_key_equation_at_card {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {α p : ι → F} (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0)
    {M : Finset ι} (hp_out : ∀ i, i ∉ M → p i = 0) (hp_in : ∀ i ∈ M, p i ≠ 0)
    {σ' ω' : F[X]} (hσ'_zero : σ'.coeff 0 = 1) (hσ'_deg : σ'.natDegree ≤ M.card)
    (hω'_deg : ω'.natDegree ≤ M.card)
    (hdvd' : X ^ (2 * M.card + 1) ∣
      syndromeGenPoly (powerSyndrome α p) (2 * M.card + 1) * σ' - ω') :
    σ' = errorLocatorPoly α M ∧ ω' = errorEvaluatorPoly α p M := by
  have hcross : errorEvaluatorPoly α p M * σ' = errorLocatorPoly α M * ω' :=
    key_equation_cross_mul_eq hp_out le_rfl hσ'_deg hω'_deg hdvd'
  have hcop : IsCoprime (errorLocatorPoly α M) (errorEvaluatorPoly α p M) :=
    isCoprime_errorLocatorPoly_errorEvaluatorPoly hα_inj hα_ne hp_in
  have hdvd_σ : errorLocatorPoly α M ∣ σ' := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [hcross]
    exact dvd_mul_right _ _
  rcases hdvd_σ with ⟨q, hq⟩
  have hσ'_ne : σ' ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hσ'_zero
    exact zero_ne_one hσ'_zero
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hσ'_ne)
  have hσ_ne : errorLocatorPoly α M ≠ 0 := left_ne_zero_of_mul (hq ▸ hσ'_ne)
  have hq_deg : q.natDegree = 0 := by
    have hmul_deg : σ'.natDegree = (errorLocatorPoly α M).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hσ_ne hq_ne]
    have hσ_deg := natDegree_errorLocatorPoly_eq (M := M) (fun i _ ↦ hα_ne i)
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg] at hq
  have hq0 : q.coeff 0 = 1 := by
    have hc := congrArg (fun r : F[X] ↦ r.coeff 0) hq
    rw [coeff_mul_C, coeff_zero_errorLocatorPoly, one_mul] at hc
    exact (hσ'_zero.symm.trans hc).symm
  have hσ_eq : σ' = errorLocatorPoly α M := by
    rw [hq, hq0, map_one, mul_one]
  refine ⟨hσ_eq, ?_⟩
  rw [hσ_eq, mul_comm (errorEvaluatorPoly α p M)] at hcross
  exact (mul_right_inj' hσ_ne).mp hcross.symm

end KeyEquationAndForney

section KeyLinearSystem

/-- The `2m × 2m` linear-system matrix for the BCH key congruence
`S(X) (1 + ∑_{u=1}^m σ_u X^u) ≡ ∑_{u=1}^m ω_u X^u (mod X^{2m+1})`, ordering unknowns as
`(σ_1, …, σ_m, ω_1, …, ω_m)` via `Fin m ⊕ Fin m` and equations by powers `X^{r+1}` for
`r : Fin (2 * m)`. -/
def bchKeyMatrix {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin m ⊕ Fin m) R :=
  Matrix.of fun r col ↦
    match col with
    | Sum.inl u => if (u : ℕ) + 1 ≤ (r : ℕ) then s ((r : ℕ) - (u : ℕ)) else 0
    | Sum.inr u => if (r : ℕ) = (u : ℕ) then -1 else 0

/-- Left-block (`σ`-column) entry of `bchKeyMatrix`. -/
theorem bchKeyMatrix_apply_inl {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ)
    (r : Fin (2 * m)) (u : Fin m) :
    bchKeyMatrix s m r (Sum.inl u) =
      if (u : ℕ) + 1 ≤ (r : ℕ) then s ((r : ℕ) - (u : ℕ)) else 0 := by
  rfl

/-- Right-block (`ω`-column) entry of `bchKeyMatrix`. -/
theorem bchKeyMatrix_apply_inr {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ)
    (r : Fin (2 * m)) (u : Fin m) :
    bchKeyMatrix s m r (Sum.inr u) = if (r : ℕ) = (u : ℕ) then -1 else 0 := by
  rfl

/-- The right-hand side vector `r ↦ -s_{r+1}` of the `2m × 2m` BCH key-equation linear system. -/
def bchKeyRhs {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ) : Fin (2 * m) → R :=
  fun r ↦ -s ((r : ℕ) + 1)

/-- Entry evaluation of `bchKeyRhs`. -/
theorem bchKeyRhs_apply {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ) (r : Fin (2 * m)) :
    bchKeyRhs s m r = -s ((r : ℕ) + 1) := by
  rfl

/-- Convert a candidate unknown vector `v : Fin m ⊕ Fin m → R` into the polynomial pair
`(1 + ∑_{u : Fin m} v (.inl u) X^{u+1}, ∑_{u : Fin m} v (.inr u) X^{u+1})`. -/
noncomputable def bchKeyPolys {R : Type*} [CommRing R] {m : ℕ} (v : Fin m ⊕ Fin m → R) :
    R[X] × R[X] :=
  (1 + ∑ u : Fin m, C (v (Sum.inl u)) * X ^ ((u : ℕ) + 1),
    ∑ u : Fin m, C (v (Sum.inr u)) * X ^ ((u : ℕ) + 1))

/-- Evaluation of the first (error-locator) polynomial `(bchKeyPolys v).1` at `z`. -/
theorem bchKeyPolys_fst_eval {R : Type*} [CommRing R] {m : ℕ} (v : Fin m ⊕ Fin m → R) (z : R) :
    (bchKeyPolys v).1.eval z = 1 + ∑ u : Fin m, v (Sum.inl u) * z ^ ((u : ℕ) + 1) := by
  dsimp only [bchKeyPolys]
  rw [eval_add, eval_one]
  congr 1
  change evalRingHom z (∑ u : Fin m, C (v (Sum.inl u)) * X ^ ((u : ℕ) + 1)) = _
  rw [map_sum]
  simp

/-- Evaluation of the second (error-evaluator) polynomial `(bchKeyPolys v).2` at `z`. -/
theorem bchKeyPolys_snd_eval {R : Type*} [CommRing R] {m : ℕ} (v : Fin m ⊕ Fin m → R) (z : R) :
    (bchKeyPolys v).2.eval z = ∑ u : Fin m, v (Sum.inr u) * z ^ ((u : ℕ) + 1) := by
  dsimp only [bchKeyPolys]
  change evalRingHom z (∑ u : Fin m, C (v (Sum.inr u)) * X ^ ((u : ℕ) + 1)) = _
  rw [map_sum]
  simp

private lemma coeff_bchKeyPolys_fst_zero {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m ⊕ Fin m → R) :
    (bchKeyPolys v).1.coeff 0 = 1 := by
  simp only [bchKeyPolys, coeff_add, ← C_1, coeff_C_zero, finsetSum_coeff]
  have h0 : ∑ u : Fin m, (C (v (Sum.inl u)) * X ^ ((u : ℕ) + 1)).coeff 0 = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by
      have hne : (0 : ℕ) ≠ (u : ℕ) + 1 := by omega
      rw [coeff_C_mul, coeff_X_pow]
      simp only [hne, ↓reduceIte, mul_zero]
  rw [h0, add_zero]

private lemma coeff_bchKeyPolys_fst_succ {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m ⊕ Fin m → R) (u : Fin m) :
    (bchKeyPolys v).1.coeff ((u : ℕ) + 1) = v (Sum.inl u) := by
  simp only [bchKeyPolys, coeff_add, ← C_1, coeff_C_succ, zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single u]
  · rw [coeff_C_mul, coeff_X_pow]
    simp only [↓reduceIte, mul_one]
  · intro b _ hbu
    have hne : (u : ℕ) + 1 ≠ (b : ℕ) + 1 := fun heq ↦ hbu (Fin.ext (by omega)).symm
    rw [coeff_C_mul, coeff_X_pow]
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ u) hnot

private lemma coeff_bchKeyPolys_snd_zero {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m ⊕ Fin m → R) :
    (bchKeyPolys v).2.coeff 0 = 0 := by
  simp only [bchKeyPolys, finsetSum_coeff]
  exact Finset.sum_eq_zero fun u _ ↦ by
    have hne : (0 : ℕ) ≠ (u : ℕ) + 1 := by omega
    rw [coeff_C_mul, coeff_X_pow]
    simp only [hne, ↓reduceIte, mul_zero]

private lemma coeff_bchKeyPolys_snd_succ {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m ⊕ Fin m → R) (u : Fin m) :
    (bchKeyPolys v).2.coeff ((u : ℕ) + 1) = v (Sum.inr u) := by
  simp only [bchKeyPolys, finsetSum_coeff]
  rw [Finset.sum_eq_single u]
  · rw [coeff_C_mul, coeff_X_pow]
    simp only [↓reduceIte, mul_one]
  · intro b _ hbu
    have hne : (u : ℕ) + 1 ≠ (b : ℕ) + 1 := fun heq ↦ hbu (Fin.ext (by omega)).symm
    rw [coeff_C_mul, coeff_X_pow]
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ u) hnot

private lemma natDegree_bchKeyPolys_fst_le {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m ⊕ Fin m → R) :
    (bchKeyPolys v).1.natDegree ≤ m := by
  simp only [bchKeyPolys]
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

private lemma natDegree_bchKeyPolys_snd_le {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m ⊕ Fin m → R) :
    (bchKeyPolys v).2.natDegree ≤ m := by
  simp only [bchKeyPolys]
  refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

private lemma bchKeyPolys_injective {R : Type*} [CommRing R] {m : ℕ} :
    Function.Injective (bchKeyPolys (R := R) (m := m)) := by
  intro v₁ v₂ h
  ext col
  rcases col with u | u
  · rw [← coeff_bchKeyPolys_fst_succ v₁ u, ← coeff_bchKeyPolys_fst_succ v₂ u, congrArg Prod.fst h]
  · rw [← coeff_bchKeyPolys_snd_succ v₁ u, ← coeff_bchKeyPolys_snd_succ v₂ u, congrArg Prod.snd h]

private lemma exists_bchKeyPolys_eq {R : Type*} [CommRing R] {m : ℕ} {σ' ω' : R[X]}
    (hσ'_zero : σ'.coeff 0 = 1) (hσ'_deg : σ'.natDegree ≤ m)
    (hω'_zero : ω'.coeff 0 = 0) (hω'_deg : ω'.natDegree ≤ m) :
    ∃ v : Fin m ⊕ Fin m → R, bchKeyPolys v = (σ', ω') := by
  let v : Fin m ⊕ Fin m → R := fun col ↦
    match col with
    | Sum.inl u => σ'.coeff ((u : ℕ) + 1)
    | Sum.inr u => ω'.coeff ((u : ℕ) + 1)
  refine ⟨v, Prod.ext ?_ ?_⟩
  · ext k
    rcases k with _ | k
    · rw [coeff_bchKeyPolys_fst_zero, hσ'_zero]
    · by_cases hk : k < m
      · exact coeff_bchKeyPolys_fst_succ v ⟨k, hk⟩
      · have hgt : m < k + 1 := by omega
        rw [coeff_eq_zero_of_natDegree_lt ((natDegree_bchKeyPolys_fst_le v).trans_lt hgt),
          coeff_eq_zero_of_natDegree_lt (hσ'_deg.trans_lt hgt)]
  · ext k
    rcases k with _ | k
    · rw [coeff_bchKeyPolys_snd_zero, hω'_zero]
    · by_cases hk : k < m
      · exact coeff_bchKeyPolys_snd_succ v ⟨k, hk⟩
      · have hgt : m < k + 1 := by omega
        rw [coeff_eq_zero_of_natDegree_lt ((natDegree_bchKeyPolys_snd_le v).trans_lt hgt),
          coeff_eq_zero_of_natDegree_lt (hω'_deg.trans_lt hgt)]

/-- A vector `v : Fin m ⊕ Fin m → R` solves `(bchKeyMatrix s m).mulVec v = bchKeyRhs s m` if and
only if its associated polynomials `(σ', ω') = bchKeyPolys v` satisfy the key congruence
`X ^ (2 * m + 1) ∣ syndromeGenPoly s (2 * m + 1) * σ' - ω'`. -/
theorem bchKeyMatrix_mulVec_eq_iff {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ)
    (v : Fin m ⊕ Fin m → R) :
    (bchKeyMatrix s m).mulVec v = bchKeyRhs s m ↔
      X ^ (2 * m + 1) ∣
        syndromeGenPoly s (2 * m + 1) * (bchKeyPolys v).1 - (bchKeyPolys v).2 := by
  rw [Polynomial.X_pow_dvd_iff]
  have hcoeff_eq : ∀ r : Fin (2 * m),
      (syndromeGenPoly s (2 * m + 1) * (bchKeyPolys v).1 - (bchKeyPolys v).2).coeff
        ((r : ℕ) + 1) =
      s ((r : ℕ) + 1) + ((bchKeyMatrix s m).mulVec v) r := by
    intro r
    set S := syndromeGenPoly s (2 * m + 1)
    have hS0 : S.coeff 0 = 0 := coeff_zero_syndromeGenPoly s (2 * m + 1)
    have hSr : ∀ k : ℕ, 1 ≤ k → k ≤ (r : ℕ) + 1 → S.coeff k = s k := fun k hk₁ hk₂ ↦
      coeff_syndromeGenPoly_of_mem s hk₁ (by omega)
    simp only [bchKeyPolys, mul_add, mul_one, Finset.mul_sum, coeff_sub, coeff_add,
      finsetSum_coeff, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, bchKeyMatrix,
      Matrix.of_apply]
    have h1 : S.coeff ((r : ℕ) + 1) = s ((r : ℕ) + 1) := hSr ((r : ℕ) + 1) (by omega) le_rfl
    have h2 : ∑ u : Fin m, (S * (C (v (Sum.inl u)) * X ^ ((u : ℕ) + 1))).coeff ((r : ℕ) + 1) =
        ∑ u : Fin m, (if (u : ℕ) + 1 ≤ (r : ℕ) then s ((r : ℕ) - (u : ℕ)) else 0) *
          v (Sum.inl u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hcomm : S * (C (v (Sum.inl u)) * X ^ ((u : ℕ) + 1)) =
          C (v (Sum.inl u)) * (S * X ^ ((u : ℕ) + 1)) := by ring
      rw [hcomm, coeff_C_mul, coeff_mul_X_pow']
      by_cases hle : (u : ℕ) + 1 ≤ (r : ℕ)
      · have hle' : (u : ℕ) + 1 ≤ (r : ℕ) + 1 := by omega
        simp only [hle, hle', ↓reduceIte]
        rw [show (r : ℕ) + 1 - ((u : ℕ) + 1) = (r : ℕ) - (u : ℕ) by omega,
          hSr ((r : ℕ) - (u : ℕ)) (by omega) (by omega), mul_comm]
      · by_cases heq : (u : ℕ) + 1 = (r : ℕ) + 1
        · have hle' : (u : ℕ) + 1 ≤ (r : ℕ) + 1 := heq.le
          simp only [hle, hle', ↓reduceIte]
          rw [show (r : ℕ) + 1 - ((u : ℕ) + 1) = 0 by omega, hS0, mul_zero, zero_mul]
        · have hnot : ¬ ((u : ℕ) + 1 ≤ (r : ℕ) + 1) := by omega
          simp only [hle, hnot, ↓reduceIte, mul_zero, zero_mul]
    have h3 : ∑ u : Fin m, (C (v (Sum.inr u)) * X ^ ((u : ℕ) + 1)).coeff ((r : ℕ) + 1) =
        ∑ u : Fin m, if (r : ℕ) = (u : ℕ) then v (Sum.inr u) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [coeff_C_mul, coeff_X_pow]
      by_cases hru : (r : ℕ) = (u : ℕ)
      · simp [hru]
      · have hne : (r : ℕ) + 1 ≠ (u : ℕ) + 1 := by omega
        simp only [hru, hne, ↓reduceIte, mul_zero]
    rw [h1, h2, h3]
    have h4 : ∑ u : Fin m, (if (r : ℕ) = (u : ℕ) then (-1 : R) else 0) * v (Sum.inr u) =
        -(∑ u : Fin m, if (r : ℕ) = (u : ℕ) then v (Sum.inr u) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> ring
    rw [h4]
    ring
  constructor
  · intro hmul d hd
    rcases d with _ | d
    · rw [coeff_sub, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        coeff_zero_syndromeGenPoly, zero_mul, zero_sub, coeff_bchKeyPolys_snd_zero, neg_zero]
    · let r : Fin (2 * m) := ⟨d, by omega⟩
      have hr := hcoeff_eq r
      have hm := congrFun hmul r
      simp only [bchKeyRhs] at hm
      change (syndromeGenPoly s (2 * m + 1) * (bchKeyPolys v).1 - (bchKeyPolys v).2).coeff
        ((r : ℕ) + 1) = 0
      rw [hr, hm, add_neg_cancel]
  · intro hcoeff
    ext r
    have hr := hcoeff ((r : ℕ) + 1) (by omega)
    rw [hcoeff_eq r] at hr
    simp only [bchKeyRhs]
    exact eq_neg_of_add_eq_zero_right hr

/-- Reindexing `Fin m ⊕ Fin m` to `Fin (2 * m)` yields a square matrix over `Fin (2 * m)`. -/
def bchKeySquareMatrix {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  (bchKeyMatrix s m).submatrix id ((Fin.castOrderIso (two_mul m)).toEquiv.trans finSumFinEquiv.symm)

/-- Entry evaluation of `bchKeySquareMatrix`. -/
theorem bchKeySquareMatrix_apply {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ)
    (r c : Fin (2 * m)) :
    bchKeySquareMatrix s m r c =
      bchKeyMatrix s m r
        (((Fin.castOrderIso (two_mul m)).toEquiv.trans finSumFinEquiv.symm) c) := by
  rfl

/-- Matrix-vector multiplication by `bchKeySquareMatrix` matches `bchKeyMatrix` under the canonical
column reindexing `Fin (2 * m) ≃ Fin m ⊕ Fin m`. -/
theorem bchKeySquareMatrix_mulVec {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ)
    (v : Fin m ⊕ Fin m → R) :
    (bchKeySquareMatrix s m).mulVec
        (v ∘ ((Fin.castOrderIso (two_mul m)).toEquiv.trans finSumFinEquiv.symm)) =
      (bchKeyMatrix s m).mulVec v := by
  ext row
  simp only [Matrix.mulVec, dotProduct, bchKeySquareMatrix, Matrix.submatrix_apply, id_eq,
    Function.comp_apply]
  exact Fintype.sum_equiv ((Fin.castOrderIso (two_mul m)).toEquiv.trans finSumFinEquiv.symm)
    _ _ fun _ ↦ rfl

/-- Equivalent form of `bchKeySquareMatrix_mulVec` for vectors indexed by `Fin (2 * m)`. -/
theorem bchKeySquareMatrix_mulVec_eq {R : Type*} [CommRing R] (s : ℕ → R) (m : ℕ)
    (u : Fin (2 * m) → R) :
    (bchKeySquareMatrix s m).mulVec u =
      (bchKeyMatrix s m).mulVec
        (u ∘ ((Fin.castOrderIso (two_mul m)).toEquiv.trans finSumFinEquiv.symm).symm) := by
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
    (Fin.castOrderIso (two_mul m)).toEquiv.trans finSumFinEquiv.symm
  have hu : (u ∘ e.symm) ∘ e = u := by
    ext c
    simp [Function.comp_apply]
  calc (bchKeySquareMatrix s m).mulVec u
      = (bchKeySquareMatrix s m).mulVec ((u ∘ e.symm) ∘ e) := by rw [hu]
    _ = (bchKeyMatrix s m).mulVec (u ∘ e.symm) := bchKeySquareMatrix_mulVec s m (u ∘ e.symm)

/-- **Singularity above the true error count**: when `M = {i | p i ≠ 0}` has `#M < m`, the
`2m × 2m` key-equation matrix `bchKeySquareMatrix (powerSyndrome α p) m` has determinant `0`. -/
theorem det_bchKeySquareMatrix_eq_zero_of_card_lt {F ι : Type*} [Field F] [Fintype ι]
    {α p : ι → F} {M : Finset ι} (hp_out : ∀ i, i ∉ M → p i = 0)
    {m : ℕ} (hM : M.card < m) :
    (bchKeySquareMatrix (powerSyndrome α p) m).det = 0 := by
  classical
  set s := powerSyndrome α p
  set σ := errorLocatorPoly α M
  set ω := errorEvaluatorPoly α p M
  have hσ_deg : σ.natDegree ≤ M.card := natDegree_errorLocatorPoly_le α M
  have hω_deg : ω.natDegree ≤ M.card := natDegree_errorEvaluatorPoly_le α p M
  have hdvd₁ : X ^ (2 * m + 1) ∣ syndromeGenPoly s (2 * m + 1) * σ - ω :=
    key_equation_dvd α p M hp_out (by omega)
  have hdvd₂ : X ^ (2 * m + 1) ∣
      syndromeGenPoly s (2 * m + 1) * ((1 + X) * σ) - ((1 + X) * ω) := by
    have hmul : syndromeGenPoly s (2 * m + 1) * ((1 + X) * σ) - ((1 + X) * ω) =
        (1 + X) * (syndromeGenPoly s (2 * m + 1) * σ - ω) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_right hdvd₁ (1 + X)
  obtain ⟨v₁, hv₁⟩ := exists_bchKeyPolys_eq (m := m) (coeff_zero_errorLocatorPoly α M)
    (hσ_deg.trans hM.le) (coeff_zero_errorEvaluatorPoly α p M) (hω_deg.trans hM.le)
  have h1X_deg : (1 + X : F[X]).natDegree ≤ 1 :=
    (natDegree_add_le 1 X).trans (by simp)
  obtain ⟨v₂, hv₂⟩ := exists_bchKeyPolys_eq (m := m)
    (σ' := (1 + X) * σ) (ω' := (1 + X) * ω)
    (by
      rw [coeff_zero_eq_eval_zero, eval_mul, eval_add, eval_one, eval_X, add_zero, one_mul,
        ← coeff_zero_eq_eval_zero]
      exact coeff_zero_errorLocatorPoly α M)
    ((natDegree_mul_le (p := 1 + X) (q := σ)).trans (by omega))
    (by
      rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero (errorEvaluatorPoly α p M),
        coeff_zero_errorEvaluatorPoly α p M, mul_zero])
    ((natDegree_mul_le (p := 1 + X) (q := ω)).trans (by omega))
  have hv_ne : v₁ ≠ v₂ := by
    intro hveq
    have hp_eq : (σ, ω) = ((1 + X) * σ, (1 + X) * ω) := hv₁.symm.trans (hveq ▸ hv₂)
    have hσ_eq : σ = (1 + X) * σ := congrArg Prod.fst hp_eq
    have hXσ : X * σ = 0 := by
      have : (1 + X) * σ - σ = 0 := sub_eq_zero.mpr hσ_eq.symm
      have hr : (1 + X) * σ - σ = X * σ := by ring
      rwa [← hr]
    have hσ0 : σ = 0 := (mul_eq_zero.mp hXσ).resolve_left X_ne_zero
    have hc : σ.coeff 0 = 1 := coeff_zero_errorLocatorPoly α M
    rw [hσ0, coeff_zero] at hc
    exact zero_ne_one hc
  have hsol₁ : (bchKeyMatrix s m).mulVec v₁ = bchKeyRhs s m :=
    (bchKeyMatrix_mulVec_eq_iff s m v₁).mpr (by rw [hv₁]; exact hdvd₁)
  have hsol₂ : (bchKeyMatrix s m).mulVec v₂ = bchKeyRhs s m :=
    (bchKeyMatrix_mulVec_eq_iff s m v₂).mpr (by rw [hv₂]; exact hdvd₂)
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
    (Fin.castOrderIso (two_mul m)).toEquiv.trans finSumFinEquiv.symm
  let w : Fin (2 * m) → F := fun k ↦ v₁ (e k) - v₂ (e k)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    ext col
    have hk := congrFun hw0 (e.symm col)
    simp only [w, Equiv.apply_symm_apply, Pi.zero_apply, sub_eq_zero] at hk
    exact hk
  have hMw : (bchKeySquareMatrix s m).mulVec w = 0 := by
    have hsub : (bchKeyMatrix s m).mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hsol₁, hsol₂, sub_self]
    ext r
    have hr := congrFun hsub r
    simp only [Pi.zero_apply] at hr ⊢
    rw [← hr]
    simp only [Matrix.mulVec, dotProduct, bchKeySquareMatrix, Matrix.submatrix_apply, id_eq, w,
      Pi.sub_apply]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  by_contra hdet_ne
  have hunit : IsUnit (bchKeySquareMatrix s m).det := Ne.isUnit hdet_ne
  have hinv := congrArg (bchKeySquareMatrix s m)⁻¹.mulVec hMw
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  exact hw_ne hinv

/-- **Nonsingularity and exact solution at the true error count**: when `M = {i | p i ≠ 0}` over a
field `F` with injective nonzero evaluation points `α`, the `2 #M × 2 #M` matrix
`bchKeySquareMatrix (powerSyndrome α p) M.card` has nonzero determinant, and its unique solution
yields `(errorLocatorPoly α M, errorEvaluatorPoly α p M)`. -/
theorem det_bchKeySquareMatrix_ne_zero_and_unique {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] {α p : ι → F} (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0)
    {M : Finset ι} (hp_out : ∀ i, i ∉ M → p i = 0) (hp_in : ∀ i ∈ M, p i ≠ 0) :
    (bchKeySquareMatrix (powerSyndrome α p) M.card).det ≠ 0 ∧
      ∃! v : Fin M.card ⊕ Fin M.card → F,
        (bchKeyMatrix (powerSyndrome α p) M.card).mulVec v =
          bchKeyRhs (powerSyndrome α p) M.card ∧
        bchKeyPolys v = (errorLocatorPoly α M, errorEvaluatorPoly α p M) := by
  set s := powerSyndrome α p
  set m := M.card
  obtain ⟨v₀, hv₀⟩ := exists_bchKeyPolys_eq (m := m) (coeff_zero_errorLocatorPoly α M)
    (natDegree_errorLocatorPoly_le α M)
    (coeff_zero_errorEvaluatorPoly α p M) (natDegree_errorEvaluatorPoly_le α p M)
  have hsol₀ : (bchKeyMatrix s m).mulVec v₀ = bchKeyRhs s m :=
    (bchKeyMatrix_mulVec_eq_iff s m v₀).mpr (by
      rw [hv₀]
      exact key_equation_dvd α p M hp_out (by omega))
  have huniq : ∀ v : Fin m ⊕ Fin m → F,
      (bchKeyMatrix s m).mulVec v = bchKeyRhs s m → v = v₀ := by
    intro v hv
    have hdvd := (bchKeyMatrix_mulVec_eq_iff s m v).mp hv
    obtain ⟨hσ, hω⟩ := eq_of_key_equation_at_card hα_inj hα_ne hp_out hp_in
      (coeff_bchKeyPolys_fst_zero v) (natDegree_bchKeyPolys_fst_le v)
      (natDegree_bchKeyPolys_snd_le v) hdvd
    apply bchKeyPolys_injective
    exact (Prod.ext hσ hω).trans hv₀.symm
  refine ⟨?_, v₀, ⟨hsol₀, hv₀⟩, fun v hv ↦ huniq v hv.1⟩
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
    (Fin.castOrderIso (two_mul m)).toEquiv.trans finSumFinEquiv.symm
  have hinj : Function.Injective (bchKeySquareMatrix s m).mulVec := by
    intro u₁ u₂ hu
    have hv_eq : (bchKeyMatrix s m).mulVec (v₀ + (u₁ - u₂) ∘ e.symm) = bchKeyRhs s m := by
      rw [Matrix.mulVec_add, hsol₀]
      have hzero : (bchKeyMatrix s m).mulVec ((u₁ - u₂) ∘ e.symm) = 0 := by
        ext r
        have hr : ((bchKeySquareMatrix s m).mulVec (u₁ - u₂)) r = 0 := by
          rw [Matrix.mulVec_sub, hu, sub_self]
          rfl
        simp only [Pi.zero_apply]
        rw [← hr]
        simp only [Matrix.mulVec, dotProduct, bchKeySquareMatrix, Matrix.submatrix_apply, id_eq,
          Function.comp_apply]
        refine Fintype.sum_equiv e.symm _ _ fun x ↦ ?_
        change bchKeyMatrix s m r x * (u₁ - u₂) (e.symm x) =
          bchKeyMatrix s m r (e (e.symm x)) * (u₁ - u₂) (e.symm x)
        rw [e.apply_symm_apply]
      rw [hzero, add_zero]
    have hzero_fn := huniq (v₀ + (u₁ - u₂) ∘ e.symm) hv_eq
    ext k
    have hk := congrFun hzero_fn (e k)
    simp only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply, Pi.sub_apply] at hk
    have hsub0 : u₁ k - u₂ k = 0 := by
      have hsub := congrArg (fun x ↦ x - v₀ (e k)) hk
      simpa using hsub
    exact sub_eq_zero.mp hsub0
  have hunit_mat : IsUnit (bchKeySquareMatrix s m) :=
    Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact (Matrix.isUnit_iff_isUnit_det _).mp hunit_mat |>.ne_zero

private example :
    let α : Fin 3 → ℚ := ![1, 2, 3]
    let p : Fin 3 → ℚ := ![5, 0, 0]
    let M : Finset (Fin 3) := {0}
    (errorLocatorPoly α M).eval ((α 0)⁻¹) = 0 ∧
      (bchKeySquareMatrix (powerSyndrome α p) 1).det ≠ 0 := by
  have hinj : Function.Injective (![1, 2, 3] : Fin 3 → ℚ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hne : ∀ j : Fin 3, (![1, 2, 3] : Fin 3 → ℚ) j ≠ 0 := by
    intro j
    fin_cases j <;> simp
  refine ⟨(errorLocatorPoly_eval_inv_eq_zero_iff hinj hne {0} 0).mpr (Finset.mem_singleton_self 0),
    ?_⟩
  exact (det_bchKeySquareMatrix_ne_zero_and_unique hinj hne
    (p := (![5, 0, 0] : Fin 3 → ℚ)) (M := {0})
    (fun i hi ↦ by fin_cases i <;> simp_all)
    (fun i hi ↦ by fin_cases i <;> simp_all)).1

end KeyLinearSystem

end PaperLib.Coding
