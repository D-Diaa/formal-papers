module

public import PaperLib.InformationTheory.Coding.ProjectiveGRS
public import PaperLib.InformationTheory.Coding.TwistedReedSolomon.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Vandermonde

import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Single-Twist Reed–Solomon Evaluation Codes and Subfield-Lifting MDS Optimality

This module formalizes single-twist Reed–Solomon evaluation codes over commutative semirings,
commutative rings, and fields, their twisted Vandermonde generator matrices, their projective
extensions over `Option R` (`R ∪ {∞}`), their dimension and row-independence theory, their
maximal-minor MDS criterion, and the Beelen–Puchinger–Rosenkilde subfield-lifting MDS construction,
proved under standard Lean axioms:

1. **Single-twist polynomials**: for dimension `k : ℕ`, twist `t : ℕ`, hook `h : ℕ`, twist scalar
   `η : R`, and `f : Polynomial.degreeLT R k`, `PaperLib.CodingTheory.twistedPoly k t h η f` forms
   `f.1 + C (η * f.1.coeff h) * X ^ (k - 1 + t)` (bundled linearly as
   `PaperLib.CodingTheory.twistedPolyLinearMap`). When `1 ≤ t`, `twistedPoly k t h η` injects into
   `Polynomial.degreeLT R (k + t)`.
2. **Affine and projective evaluation codes and twisted Vandermonde matrices**:
   `PaperLib.CodingTheory.twistedEvalLinearMap`, `PaperLib.CodingTheory.twistedReedSolomonCode`,
   and `PaperLib.CodingTheory.twistedVandermonde` present affine single-twist Reed–Solomon codes,
   while `PaperLib.CodingTheory.extTwistedPolyEval`,
   `PaperLib.CodingTheory.extTwistedEvalLinearMap`,
   `PaperLib.CodingTheory.extTwistedReedSolomonCode`, and
   `PaperLib.CodingTheory.extTwistedVandermonde` extend them to evaluation loci in `Option R`,
   recovering the affine construction along `Option.some ∘ α` and ordinary Reed–Solomon codes at
   `η = 0`.
3. **Degree-bound dimension, row independence, and minimum-distance bound**: when `α : ι → F` is
   injective, `1 ≤ t`, and `k + t ≤ Fintype.card ι`, `twistedEvalLinearMap` is injective, the code
   has exact dimension `k`, the rows of `twistedVandermonde` are linearly independent, and for
   `1 ≤ k` the minimum Hamming distance is at least `Fintype.card ι - (k + t) + 1`.
4. **Maximal-minor determinant expansion and subfield-lifting MDS theorem**: expanding any `k × k`
   column minor of `twistedVandermonde α k t h η` along hook row `⟨h, hh⟩` decomposes its
   determinant as `det V + η * det V'`. Whenever `α` takes distinct values in a subfield
   `K : Subfield F` (or the range of `φ : L →+* F`) and `η ∉ K`, every `k × k` column minor is
   nonzero for all `k ≤ Fintype.card ι` (without requiring `k + t ≤ Fintype.card ι`), yielding row
   independence, exact dimension `k`, and `TauCeti.IsMDS` optimality, together with the projective
   `h = k - 1` extension to `Option F` of length up to `|K| + 1`.
5. **Concrete positive and negative witnesses**: explicit MDS twisted Reed–Solomon codes over the
   quadratic extension `GaloisField 3 2` above `ZMod 3` and over `ZMod 5`, paired with negative
   witnesses over `ZMod 5` demonstrating that `η ∉ K` cannot be omitted.

## Main definitions

* `PaperLib.CodingTheory.twistedPoly`, `PaperLib.CodingTheory.twistedPolyLinearMap`:
  single-twist polynomial map on `Polynomial.degreeLT R k`.
* `PaperLib.CodingTheory.twistedEvalLinearMap`, `PaperLib.CodingTheory.twistedReedSolomonCode`,
  `PaperLib.CodingTheory.twistedVandermonde`: affine single-twist Reed–Solomon evaluation map,
  code, and twisted Vandermonde generator matrix.
* `PaperLib.CodingTheory.extTwistedPolyEval`, `PaperLib.CodingTheory.extTwistedEvalLinearMap`,
  `PaperLib.CodingTheory.extTwistedReedSolomonCode`, `PaperLib.CodingTheory.extTwistedVandermonde`:
  projective extension to `Option R`.
* `PaperLib.CodingTheory.twistedEncodingEquiv`: linear encoding isomorphism in the degree-bound
  regime.
* `PaperLib.CodingTheory.zmodFivePosLocus`, `PaperLib.CodingTheory.zmodFiveNegLocus`: concrete
  evaluation loci in `ZMod 5`.

## Main results

* `PaperLib.CodingTheory.injective_twistedPoly`, `PaperLib.CodingTheory.twistedPoly_mem_degreeLT`:
  injectivity and degree bound for single-twist polynomials.
* `PaperLib.CodingTheory.generatedBy_twistedVandermonde`,
  `PaperLib.CodingTheory.isGeneratorMatrix_twistedVandermonde`,
  `PaperLib.CodingTheory.map_twistedVandermonde`,
  `PaperLib.CodingTheory.extTwistedReedSolomonCode_some`,
  `PaperLib.CodingTheory.twistedPoly_eq_twistedPolyLinearMap`,
  `PaperLib.CodingTheory.twistedReedSolomonCode_eq_trsCode`,
  `PaperLib.CodingTheory.twistedVandermonde_eq_trsGeneratorMatrix`: generator presentations and
  bridges to `PaperLib.InformationTheory.Coding.trsCode`.
* `PaperLib.CodingTheory.injective_twistedEvalLinearMap`,
  `PaperLib.CodingTheory.finrank_twistedReedSolomonCode`,
  `PaperLib.CodingTheory.linearIndependent_row_twistedVandermonde`,
  `PaperLib.CodingTheory.le_hammingMinDist_twistedReedSolomonCode`: dimension, row independence,
  and minimum distance lower bound in the `k + t ≤ Fintype.card ι` regime.
* `PaperLib.CodingTheory.finrank_eq_and_isMDS_twistedReedSolomonCode_iff`,
  `PaperLib.CodingTheory.isMDS_twistedReedSolomonCode_iff_det_ne_zero`,
  `PaperLib.CodingTheory.det_submatrix_twistedVandermonde`,
  `PaperLib.CodingTheory.det_submatrix_twistedVandermonde_ne_zero_of_mem_subfield`: maximal-minor
  MDS characterization and row-multilinearity determinant decomposition.
* `PaperLib.CodingTheory.linearIndependent_row_twistedVandermonde_of_mem_subfield`,
  `PaperLib.CodingTheory.finrank_twistedReedSolomonCode_of_mem_subfield`,
  `PaperLib.CodingTheory.isMDS_twistedReedSolomonCode_of_mem_subfield`,
  `PaperLib.CodingTheory.hammingMinDist_twistedReedSolomonCode_of_mem_subfield`,
  `PaperLib.CodingTheory.isMDS_twistedReedSolomonCode_map_of_notMem_range`,
  `PaperLib.CodingTheory.isMDS_extTwistedReedSolomonCode_sub_one_of_mem_subfield`: subfield-lifting
  MDS theorems for affine and projective evaluation loci.
* `PaperLib.CodingTheory.exists_isMDS_twistedReedSolomonCode_gf9`,
  `PaperLib.CodingTheory.isMDS_twistedReedSolomonCode_zmod_five_pos`,
  `PaperLib.CodingTheory.not_isMDS_twistedReedSolomonCode_zmod_five_id`: concrete positive and
  negative MDS witnesses.

## References

* P. Beelen, S. Puchinger, and J. Rosenkilde, "Twisted reed-solomon codes", *IEEE International
  Symposium on Information Theory (ISIT)* (2017), 336–340, doi:10.1109/isit.2017.8006545.
* P. Beelen, S. Puchinger, and J. Rosenkilde, "Twisted Reed–Solomon codes", *IEEE Trans. Inform.
  Theory* 68 (2022), 3047–3061, doi:10.1109/tit.2022.3146254.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7.
* S. Lin and D. J. Costello, *Error Control Coding*, 2nd ed., Pearson Prentice Hall, 2004,
  ISBN 978-0-13-042672-7.
* H. Liu and S. Liu, "Construction of MDS twisted Reed–Solomon codes and LCD MDS codes",
  *Des. Codes Cryptogr.* (2021), doi:10.1007/s10623-021-00899-z.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace PaperLib.CodingTheory

open TauCeti _root_.CodingTheory

/-! ### Single-twist polynomials and degree / injectivity properties -/

section TwistedPolynomial

variable {R : Type*} [CommSemiring R]

private lemma coeff_eq_zero_of_mem_degreeLT_of_le {k m : ℕ} {p : R[X]}
    (hp : p ∈ Polynomial.degreeLT R k) (hkm : k ≤ m) :
    p.coeff m = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt
    ((Polynomial.mem_degreeLT.mp hp).trans_le (Nat.cast_le.mpr hkm))

private lemma eq_zero_of_mem_degreeLT_zero {p : R[X]} (hp : p ∈ Polynomial.degreeLT R 0) :
    p = 0 := by
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hp
  cases hdeg : p.degree with
  | bot => exact Polynomial.degree_eq_bot.mp hdeg
  | coe d =>
    rw [hdeg] at hp
    exact absurd hp (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d)))

/-- The **single-twist polynomial** attached to dimension bound `k : ℕ`, twist `t : ℕ`, hook
`h : ℕ`, twist coefficient `η : R`, and `f : Polynomial.degreeLT R k`, given by
`f.1 + C (η * f.1.coeff h) * X ^ (k - 1 + t)`. -/
def twistedPoly (k t h : ℕ) (η : R) (f : Polynomial.degreeLT R k) : R[X] :=
  f.1 + Polynomial.C (η * f.1.coeff h) * Polynomial.X ^ (k - 1 + t)

/-- Defining formula for `twistedPoly`. -/
theorem twistedPoly_def (k t h : ℕ) (η : R) (f : Polynomial.degreeLT R k) :
    twistedPoly k t h η f =
      f.1 + Polynomial.C (η * f.1.coeff h) * Polynomial.X ^ (k - 1 + t) := (rfl)

/-- When `k ≤ h`, `twistedPoly k t h η f` reduces to `f.1`. -/
@[simp, grind =]
theorem twistedPoly_of_le {k t h : ℕ} (hkh : k ≤ h) (η : R) (f : Polynomial.degreeLT R k) :
    twistedPoly k t h η f = f.1 := by
  rw [twistedPoly_def, coeff_eq_zero_of_mem_degreeLT_of_le f.2 hkh, mul_zero, map_zero, zero_mul,
    add_zero]

/-- Conditional `h < k` guard presentation of `twistedPoly`. -/
theorem twistedPoly_eq_ite (k t h : ℕ) (η : R) (f : Polynomial.degreeLT R k) :
    twistedPoly k t h η f =
      f.1 + if h < k then Polynomial.C (η * f.1.coeff h) * Polynomial.X ^ (k - 1 + t) else 0 := by
  by_cases hhk : h < k
  · simp [twistedPoly_def, hhk]
  · simp [hhk, twistedPoly_of_le (Nat.le_of_not_lt hhk)]

/-- At zero twist scalar `η = 0`, `twistedPoly` is the untwisted inclusion `f.1`. -/
@[simp, grind =]
theorem twistedPoly_eta_zero (k t h : ℕ) (f : Polynomial.degreeLT R k) :
    twistedPoly k t h (0 : R) f = f.1 := by
  simp [twistedPoly_def]

/-- `twistedPoly` maps `0` to `0`. -/
@[simp]
theorem twistedPoly_zero (k t h : ℕ) (η : R) :
    twistedPoly k t h η (0 : Polynomial.degreeLT R k) = 0 := by
  simp [twistedPoly_def]

/-- At dimension `k = 0`, `twistedPoly 0 t h η f = 0`. -/
theorem twistedPoly_zero_left (t h : ℕ) (η : R) (f : Polynomial.degreeLT R 0) :
    twistedPoly 0 t h η f = 0 := by
  have hf : f = 0 := Subtype.ext (eq_zero_of_mem_degreeLT_zero f.2)
  rw [hf, twistedPoly_zero]

/-- Additivity of `twistedPoly` in the message polynomial `f`. -/
theorem twistedPoly_add (k t h : ℕ) (η : R) (f g : Polynomial.degreeLT R k) :
    twistedPoly k t h η (f + g) = twistedPoly k t h η f + twistedPoly k t h η g := by
  simp only [twistedPoly_def, Submodule.coe_add, Polynomial.coeff_add, mul_add, map_add, add_mul]
  abel

/-- Scalar-multiplication compatibility of `twistedPoly`. -/
theorem twistedPoly_smul (k t h : ℕ) (η c : R) (f : Polynomial.degreeLT R k) :
    twistedPoly k t h η (c • f) = c • twistedPoly k t h η f := by
  rw [twistedPoly_def, twistedPoly_def, Submodule.coe_smul_of_tower,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul]
  simp only [map_mul]
  ring

variable (R) in
/-- Bundled `R`-linear map sending `f : Polynomial.degreeLT R k` to `twistedPoly k t h η f`. -/
def twistedPolyLinearMap (k t h : ℕ) (η : R) :
    Polynomial.degreeLT R k →ₗ[R] R[X] where
  toFun := twistedPoly k t h η
  map_add' := twistedPoly_add k t h η
  map_smul' := twistedPoly_smul k t h η

/-- Applying `twistedPolyLinearMap` yields `twistedPoly`. -/
@[simp, grind =]
theorem twistedPolyLinearMap_apply (k t h : ℕ) (η : R) (f : Polynomial.degreeLT R k) :
    twistedPolyLinearMap R k t h η f = twistedPoly k t h η f := (rfl)

/-- Explicit monomial-sum expansion of `twistedPoly` on a coefficient vector `a : Fin k → R` via
`(Polynomial.degreeLTEquiv R k).symm a`. -/
theorem twistedPoly_degreeLTEquiv_symm (k t h : ℕ) (η : R) (a : Fin k → R) :
    twistedPoly k t h η ((Polynomial.degreeLTEquiv R k).symm a) =
      (∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) +
        if hh : h < k then Polynomial.C (η * a ⟨h, hh⟩) * Polynomial.X ^ (k - 1 + t) else 0 := by
  let f := (Polynomial.degreeLTEquiv R k).symm a
  have hf_sum : f.1 = ∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ) := by
    ext m
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m < k
    · have hcoeff : f.1.coeff m = a ⟨m, hm⟩ :=
        congrFun ((Polynomial.degreeLTEquiv R k).apply_symm_apply a) ⟨m, hm⟩
      rw [hcoeff, Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro r _ hrm
        have hne : m ≠ (r : ℕ) := fun heq ↦ hrm (Fin.ext heq.symm)
        simp [hne]
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    · rw [coeff_eq_zero_of_mem_degreeLT_of_le f.2 (Nat.le_of_not_lt hm), Finset.sum_eq_zero]
      intro r _
      have hne : m ≠ (r : ℕ) := fun heq ↦ hm (heq ▸ r.2)
      simp [hne]
  rw [twistedPoly_eq_ite]
  refine congrArg₂ (· + ·) hf_sum ?_
  split_ifs with hh
  · have hcoeff : f.1.coeff h = a ⟨h, hh⟩ :=
      congrFun ((Polynomial.degreeLTEquiv R k).apply_symm_apply a) ⟨h, hh⟩
    rw [hcoeff]
  · rfl

/-- Pointwise polynomial evaluation of `twistedPoly k t h η f` at `x : R`. -/
@[simp, grind =]
theorem eval_twistedPoly (k t h : ℕ) (η x : R) (f : Polynomial.degreeLT R k) :
    (twistedPoly k t h η f).eval x = f.1.eval x + η * f.1.coeff h * x ^ (k - 1 + t) := by
  simp [twistedPoly_def]

/-- Coefficient formula for `twistedPoly k t h η f` at degree `r : ℕ`. -/
theorem coeff_twistedPoly (k t h : ℕ) (η : R) (f : Polynomial.degreeLT R k) (r : ℕ) :
    (twistedPoly k t h η f).coeff r =
      f.1.coeff r + if r = k - 1 + t then η * f.1.coeff h else 0 := by
  rw [twistedPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]

/-- When `1 ≤ t`, `twistedPoly k t h η f` preserves all message coefficients in `{0, ..., k - 1}`.
-/
theorem coeff_twistedPoly_of_lt {k t h r : ℕ} (ht : 1 ≤ t) (hr : r < k) (η : R)
    (f : Polynomial.degreeLT R k) :
    (twistedPoly k t h η f).coeff r = f.1.coeff r := by
  have hne : r ≠ k - 1 + t := by omega
  simp [coeff_twistedPoly, hne]

/-- When `1 ≤ t`, the `(k - 1 + t)`-th coefficient of `twistedPoly k t h η f` is `η * f.1.coeff h`.
-/
theorem coeff_twistedPoly_twist {k t h : ℕ} (ht : 1 ≤ t) (η : R)
    (f : Polynomial.degreeLT R k) :
    (twistedPoly k t h η f).coeff (k - 1 + t) = η * f.1.coeff h := by
  cases k with
  | zero =>
    have hf0 : f.1 = 0 := eq_zero_of_mem_degreeLT_zero f.2
    simp [hf0]
  | succ m =>
    have h0 : f.1.coeff (m + t) = 0 := coeff_eq_zero_of_mem_degreeLT_of_le f.2 (by omega)
    simp [coeff_twistedPoly, h0]

/-- Whenever `1 ≤ t`, `twistedPoly k t h η` is injective over any commutative semiring `R`. -/
theorem injective_twistedPoly {k t h : ℕ} (ht : 1 ≤ t) (η : R) :
    Function.Injective (twistedPoly k t h η : Polynomial.degreeLT R k → R[X]) := by
  intro f g hfg
  ext1
  ext r
  by_cases hr : r < k
  · rw [← coeff_twistedPoly_of_lt ht hr η f, ← coeff_twistedPoly_of_lt ht hr η g, hfg]
  · rw [coeff_eq_zero_of_mem_degreeLT_of_le f.2 (Nat.le_of_not_lt hr),
      coeff_eq_zero_of_mem_degreeLT_of_le g.2 (Nat.le_of_not_lt hr)]

/-- Every `twistedPoly k t h η f` belongs to `Polynomial.degreeLT R (k + t)`. -/
theorem twistedPoly_mem_degreeLT (k t h : ℕ) (η : R) (f : Polynomial.degreeLT R k) :
    twistedPoly k t h η f ∈ Polynomial.degreeLT R (k + t) := by
  cases k with
  | zero =>
    rw [twistedPoly_zero_left]
    exact Submodule.zero_mem _
  | succ m =>
    rw [twistedPoly_def]
    refine Submodule.add_mem _ (Polynomial.degreeLT_mono (Nat.le_add_right _ _) f.2) ?_
    rw [Polynomial.mem_degreeLT]
    refine (Polynomial.degree_C_mul_X_pow_le (m + t) (η * f.1.coeff h)).trans_lt ?_
    exact Nat.cast_lt.mpr (by omega)

/-- For `1 ≤ k`, `natDegree (twistedPoly k t h η f) ≤ k - 1 + t`. -/
theorem natDegree_twistedPoly_le {k t h : ℕ} (hk : 1 ≤ k) (η : R)
    (f : Polynomial.degreeLT R k) :
    (twistedPoly k t h η f).natDegree ≤ k - 1 + t := by
  have hmem := Polynomial.mem_degreeLT.mp (twistedPoly_mem_degreeLT k t h η f)
  by_cases hp : twistedPoly k t h η f = 0
  · simp [hp]
  · rw [Polynomial.degree_eq_natDegree hp] at hmem
    have hlt : (twistedPoly k t h η f).natDegree < k + t := Nat.cast_lt.mp hmem
    omega

end TwistedPolynomial

/-! ### Affine and projective single-twist evaluation codes and Vandermonde matrices -/

section CodesAndMatrices

variable {R ι : Type*} [CommSemiring R]

/-- Affine single-twist evaluation map `Polynomial.degreeLT R k →ₗ[R] (ι → R)`. -/
def twistedEvalLinearMap (α : ι → R) (k t h : ℕ) (η : R) :
    Polynomial.degreeLT R k →ₗ[R] (ι → R) where
  toFun f j := (twistedPoly k t h η f).eval (α j)
  map_add' f g := by ext j; simp [twistedPoly_add]
  map_smul' c f := by ext j; simp [twistedPoly_smul]

/-- Explicit linear-map constructor equation for `twistedEvalLinearMap`. -/
theorem twistedEvalLinearMap_def (α : ι → R) (k t h : ℕ) (η : R) :
    twistedEvalLinearMap α k t h η =
      { toFun := fun f j ↦ (twistedPoly k t h η f).eval (α j)
        map_add' := fun f g ↦ by ext j; simp [twistedPoly_add]
        map_smul' := fun c f ↦ by ext j; simp [twistedPoly_smul] } := (rfl)

/-- Pointwise evaluation formula for `twistedEvalLinearMap`. -/
@[simp, grind =]
theorem twistedEvalLinearMap_apply (α : ι → R) (k t h : ℕ) (η : R)
    (f : Polynomial.degreeLT R k) (j : ι) :
    twistedEvalLinearMap α k t h η f j = (twistedPoly k t h η f).eval (α j) := (rfl)

/-- The **single-twist Reed–Solomon code** `twistedReedSolomonCode α k t h η ≤ ι → R`. -/
def twistedReedSolomonCode (α : ι → R) (k t h : ℕ) (η : R) : LinearCode R ι :=
  LinearMap.range (twistedEvalLinearMap α k t h η)

/-- `twistedReedSolomonCode α k t h η` is the range of `twistedEvalLinearMap α k t h η`. -/
theorem twistedReedSolomonCode_def (α : ι → R) (k t h : ℕ) (η : R) :
    twistedReedSolomonCode α k t h η = LinearMap.range (twistedEvalLinearMap α k t h η) := (rfl)

/-- Membership in `twistedReedSolomonCode α k t h η`. -/
@[simp, grind =]
theorem mem_twistedReedSolomonCode {α : ι → R} {k t h : ℕ} {η : R} {x : ι → R} :
    x ∈ twistedReedSolomonCode α k t h η ↔
      ∃ f : Polynomial.degreeLT R k, ∀ j, (twistedPoly k t h η f).eval (α j) = x j := by
  rw [twistedReedSolomonCode_def, LinearMap.mem_range]
  exact ⟨fun ⟨f, hfx⟩ ↦ ⟨f, congrFun hfx⟩, fun ⟨f, hfx⟩ ↦ ⟨f, funext hfx⟩⟩

/-- The **single-twist Vandermonde generator matrix** of size `Fin k × ι`. -/
def twistedVandermonde (α : ι → R) (k t h : ℕ) (η : R) : Matrix (Fin k) ι R :=
  Matrix.of fun r : Fin k ↦ fun j : ι ↦
    α j ^ (r : ℕ) + if (r : ℕ) = h then η * α j ^ (k - 1 + t) else 0

/-- Constructor equation for `twistedVandermonde`. -/
theorem twistedVandermonde_def (α : ι → R) (k t h : ℕ) (η : R) :
    twistedVandermonde α k t h η =
      Matrix.of fun r : Fin k ↦ fun j : ι ↦
        α j ^ (r : ℕ) + if (r : ℕ) = h then η * α j ^ (k - 1 + t) else 0 := (rfl)

/-- Entry formula for `twistedVandermonde`. -/
@[simp, grind =]
theorem twistedVandermonde_apply (α : ι → R) (k t h : ℕ) (η : R) (r : Fin k) (j : ι) :
    twistedVandermonde α k t h η r j =
      α j ^ (r : ℕ) + if (r : ℕ) = h then η * α j ^ (k - 1 + t) else 0 := (rfl)

/-- Ring homomorphisms commute with `twistedVandermonde`. -/
@[simp]
theorem map_twistedVandermonde {S : Type*} [CommSemiring S] (φ : R →+* S) (α : ι → R)
    (k t h : ℕ) (η : R) :
    (twistedVandermonde α k t h η).map φ = twistedVandermonde (φ ∘ α) k t h (φ η) := by
  ext r j
  simp only [Matrix.map_apply, twistedVandermonde_apply, Function.comp_apply, map_add, map_pow]
  split_ifs <;> simp

private lemma sum_degreeLTEquiv_ite_eq {k m : ℕ} (f : Polynomial.degreeLT R k) :
    (∑ r : Fin k, if (r : ℕ) = m then Polynomial.degreeLTEquiv R k f r else 0) =
      f.1.coeff m := by
  by_cases hm : m < k
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp only [↓reduceIte]
      rfl
    · intro r _ hrm
      have hne : (r : ℕ) ≠ m := fun heq ↦ hrm (Fin.ext heq)
      simp [hne]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · rw [coeff_eq_zero_of_mem_degreeLT_of_le f.2 (Nat.le_of_not_lt hm), Finset.sum_eq_zero]
    intro r _
    have hne : (r : ℕ) ≠ m := fun heq ↦ hm (heq ▸ r.2)
    simp [hne]

/-- Multiplying `Polynomial.degreeLTEquiv R k f` against `twistedVandermonde α k t h η` computes
`twistedEvalLinearMap α k t h η f` for all `k, t, h : ℕ`. -/
theorem vecMul_twistedVandermonde (α : ι → R) (k t h : ℕ) (η : R)
    (f : Polynomial.degreeLT R k) :
    Polynomial.degreeLTEquiv R k f ᵥ* twistedVandermonde α k t h η =
      twistedEvalLinearMap α k t h η f := by
  ext j
  rw [Matrix.vecMul_apply, dotProduct, twistedEvalLinearMap_apply, eval_twistedPoly,
    Polynomial.eval_eq_sum_degreeLTEquiv f.2]
  simp only [Matrix.col_apply, twistedVandermonde_apply, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero]
  congr 1
  have hsum :
      (∑ x : Fin k,
          if (x : ℕ) = h then Polynomial.degreeLTEquiv R k f x * (η * α j ^ (k - 1 + t)) else 0) =
        (∑ x : Fin k, if (x : ℕ) = h then Polynomial.degreeLTEquiv R k f x else 0) *
          (η * α j ^ (k - 1 + t)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, sum_degreeLTEquiv_ite_eq]
  ring

/-- Projective evaluation of `p : R[X]` at `a : Option R` relative to twisted degree `k - 1 + t`. -/
def extTwistedPolyEval (a : Option R) (k t : ℕ) (p : R[X]) : R :=
  Option.elim a (p.coeff (k - 1 + t)) p.eval

/-- Projective twisted evaluation at `some x` agrees with `Polynomial.eval`. -/
@[simp, grind =]
theorem extTwistedPolyEval_some (x : R) (k t : ℕ) (p : R[X]) :
    extTwistedPolyEval (some x) k t p = p.eval x := (rfl)

/-- Projective twisted evaluation at `none` (`∞`) extracts `p.coeff (k - 1 + t)`. -/
@[simp, grind =]
theorem extTwistedPolyEval_none (k t : ℕ) (p : R[X]) :
    extTwistedPolyEval none k t p = p.coeff (k - 1 + t) := (rfl)

private lemma extTwistedPolyEval_add (a : Option R) (k t : ℕ) (p q : R[X]) :
    extTwistedPolyEval a k t (p + q) = extTwistedPolyEval a k t p + extTwistedPolyEval a k t q := by
  cases a <;> simp

private lemma extTwistedPolyEval_smul (a : Option R) (k t : ℕ) (c : R) (p : R[X]) :
    extTwistedPolyEval a k t (c • p) = c * extTwistedPolyEval a k t p := by
  cases a <;> simp [smul_eq_mul]

/-- Extended single-twist evaluation map `Polynomial.degreeLT R k →ₗ[R] (ι → R)` on `Option R`. -/
def extTwistedEvalLinearMap (α : ι → Option R) (k t h : ℕ) (η : R) :
    Polynomial.degreeLT R k →ₗ[R] (ι → R) where
  toFun f j := extTwistedPolyEval (α j) k t (twistedPoly k t h η f)
  map_add' f g := by ext j; simp [twistedPoly_add, extTwistedPolyEval_add]
  map_smul' c f := by ext j; simp [twistedPoly_smul, extTwistedPolyEval_smul]

/-- Pointwise evaluation formula for `extTwistedEvalLinearMap`. -/
@[simp, grind =]
theorem extTwistedEvalLinearMap_apply (α : ι → Option R) (k t h : ℕ) (η : R)
    (f : Polynomial.degreeLT R k) (j : ι) :
    extTwistedEvalLinearMap α k t h η f j =
      extTwistedPolyEval (α j) k t (twistedPoly k t h η f) := (rfl)

/-- Along `Option.some ∘ α`, `extTwistedEvalLinearMap` coincides with `twistedEvalLinearMap`. -/
@[simp]
theorem extTwistedEvalLinearMap_some (α : ι → R) (k t h : ℕ) (η : R) :
    extTwistedEvalLinearMap (Option.some ∘ α) k t h η = twistedEvalLinearMap α k t h η := by
  ext f j
  rfl

/-- The **extended single-twist Reed–Solomon code** on a projective locus `α : ι → Option R`. -/
def extTwistedReedSolomonCode (α : ι → Option R) (k t h : ℕ) (η : R) : LinearCode R ι :=
  LinearMap.range (extTwistedEvalLinearMap α k t h η)

/-- `extTwistedReedSolomonCode α k t h η` is the range of `extTwistedEvalLinearMap α k t h η`. -/
theorem extTwistedReedSolomonCode_def (α : ι → Option R) (k t h : ℕ) (η : R) :
    extTwistedReedSolomonCode α k t h η =
      LinearMap.range (extTwistedEvalLinearMap α k t h η) := (rfl)

/-- Membership in `extTwistedReedSolomonCode α k t h η`. -/
@[simp, grind =]
theorem mem_extTwistedReedSolomonCode {α : ι → Option R} {k t h : ℕ} {η : R} {x : ι → R} :
    x ∈ extTwistedReedSolomonCode α k t h η ↔
      ∃ f : Polynomial.degreeLT R k,
        ∀ j, extTwistedPolyEval (α j) k t (twistedPoly k t h η f) = x j := by
  rw [extTwistedReedSolomonCode_def, LinearMap.mem_range]
  exact ⟨fun ⟨f, hfx⟩ ↦ ⟨f, congrFun hfx⟩, fun ⟨f, hfx⟩ ↦ ⟨f, funext hfx⟩⟩

/-- Along `Option.some ∘ α`, `extTwistedReedSolomonCode` coincides with `twistedReedSolomonCode`. -/
@[simp]
theorem extTwistedReedSolomonCode_some (α : ι → R) (k t h : ℕ) (η : R) :
    extTwistedReedSolomonCode (Option.some ∘ α) k t h η =
      twistedReedSolomonCode α k t h η := by
  rw [extTwistedReedSolomonCode_def, twistedReedSolomonCode_def, extTwistedEvalLinearMap_some]

/-- The **extended single-twist Vandermonde matrix** of size `Fin k × ι` on `Option R`. -/
def extTwistedVandermonde (α : ι → Option R) (k t h : ℕ) (η : R) : Matrix (Fin k) ι R :=
  Matrix.of fun r : Fin k ↦ fun j : ι ↦
    Option.elim (α j)
      ((if (r : ℕ) = k - 1 + t then 1 else 0) + if (r : ℕ) = h then η else 0)
      (fun x ↦ x ^ (r : ℕ) + if (r : ℕ) = h then η * x ^ (k - 1 + t) else 0)

/-- Constructor equation for `extTwistedVandermonde`. -/
theorem extTwistedVandermonde_def (α : ι → Option R) (k t h : ℕ) (η : R) :
    extTwistedVandermonde α k t h η =
      Matrix.of fun r : Fin k ↦ fun j : ι ↦
        Option.elim (α j)
          ((if (r : ℕ) = k - 1 + t then 1 else 0) + if (r : ℕ) = h then η else 0)
          (fun x ↦ x ^ (r : ℕ) + if (r : ℕ) = h then η * x ^ (k - 1 + t) else 0) := (rfl)

/-- Entry formula for `extTwistedVandermonde`. -/
@[simp, grind =]
theorem extTwistedVandermonde_apply (α : ι → Option R) (k t h : ℕ) (η : R) (r : Fin k) (j : ι) :
    extTwistedVandermonde α k t h η r j =
      Option.elim (α j)
        ((if (r : ℕ) = k - 1 + t then 1 else 0) + if (r : ℕ) = h then η else 0)
        (fun x ↦ x ^ (r : ℕ) + if (r : ℕ) = h then η * x ^ (k - 1 + t) else 0) := (rfl)

/-- When `1 ≤ t` and `α j = none`, column `j` of `extTwistedVandermonde` has `η` in row `h` and `0`
elsewhere. -/
theorem extTwistedVandermonde_apply_of_eq_none {α : ι → Option R} {k t h : ℕ} (ht : 1 ≤ t)
    (η : R) (r : Fin k) {j : ι} (hj : α j = none) :
    extTwistedVandermonde α k t h η r j = if (r : ℕ) = h then η else 0 := by
  have hlt : (r : ℕ) ≠ k - 1 + t := by omega
  simp [hj, hlt]

/-- Along `Option.some ∘ α`, `extTwistedVandermonde` coincides with `twistedVandermonde`. -/
@[simp]
theorem extTwistedVandermonde_some (α : ι → R) (k t h : ℕ) (η : R) :
    extTwistedVandermonde (Option.some ∘ α) k t h η = twistedVandermonde α k t h η := by
  ext r j
  rfl

/-- Ring homomorphisms commute with `extTwistedVandermonde`. -/
@[simp]
theorem map_extTwistedVandermonde {S : Type*} [CommSemiring S] (φ : R →+* S) (α : ι → Option R)
    (k t h : ℕ) (η : R) :
    (extTwistedVandermonde α k t h η).map φ =
      extTwistedVandermonde (Option.map φ ∘ α) k t h (φ η) := by
  ext r j
  simp only [Matrix.map_apply, extTwistedVandermonde_apply, Function.comp_apply]
  cases α j with
  | none =>
    simp only [Option.map_none, Option.elim_none, map_add]
    split_ifs <;> simp
  | some x =>
    simp only [Option.map_some, Option.elim_some, map_add, map_pow]
    split_ifs <;> simp

/-- Multiplying `Polynomial.degreeLTEquiv R k f` against `extTwistedVandermonde α k t h η` computes
`extTwistedEvalLinearMap α k t h η f` for all `k, t, h : ℕ`. -/
theorem vecMul_extTwistedVandermonde (α : ι → Option R) (k t h : ℕ) (η : R)
    (f : Polynomial.degreeLT R k) :
    Polynomial.degreeLTEquiv R k f ᵥ* extTwistedVandermonde α k t h η =
      extTwistedEvalLinearMap α k t h η f := by
  ext j
  cases hj : α j with
  | some x =>
    have h := congrFun (vecMul_twistedVandermonde (fun _ : Unit ↦ x) k t h η f) ()
    simpa [Matrix.vecMul_apply, dotProduct, hj] using h
  | none =>
    rw [Matrix.vecMul_apply, dotProduct, extTwistedEvalLinearMap_apply, hj,
      extTwistedPolyEval_none, coeff_twistedPoly]
    simp only [↓reduceIte, Matrix.col_apply, extTwistedVandermonde_apply, hj, Option.elim_none,
      mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    congr 1
    · exact sum_degreeLTEquiv_ite_eq f
    · rw [← sum_degreeLTEquiv_ite_eq f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring

/-- Permuting the evaluation locus by `e : κ ≃ ι` yields a permutation-equivalent code. -/
theorem isPermutationEquivalent_twistedReedSolomonCode_comp {κ : Type*} (α : ι → R)
    (k t h : ℕ) (η : R) (e : κ ≃ ι) :
    IsPermutationEquivalent
      (twistedReedSolomonCode (α ∘ e) k t h η) (twistedReedSolomonCode α k t h η) := by
  refine isPermutationEquivalent_iff.mpr ⟨e, ?_⟩
  ext x
  rw [Submodule.mem_map_equiv]
  simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Equiv.symm_symm, mem_twistedReedSolomonCode, Function.comp_apply]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun i ↦ by simpa using hf (e.symm i)⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, fun j ↦ hf (e j)⟩⟩

/-- Permuting the projective locus by `e : κ ≃ ι` yields a permutation-equivalent extended code. -/
theorem isPermutationEquivalent_extTwistedReedSolomonCode_comp {κ : Type*} (α : ι → Option R)
    (k t h : ℕ) (η : R) (e : κ ≃ ι) :
    IsPermutationEquivalent
      (extTwistedReedSolomonCode (α ∘ e) k t h η) (extTwistedReedSolomonCode α k t h η) := by
  refine isPermutationEquivalent_iff.mpr ⟨e, ?_⟩
  ext x
  rw [Submodule.mem_map_equiv]
  simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Equiv.symm_symm, mem_extTwistedReedSolomonCode, Function.comp_apply]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun i ↦ by simpa using hf (e.symm i)⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, fun j ↦ hf (e j)⟩⟩

end CodesAndMatrices

/-! ### Generator-matrix presentations, untwisted specializations, and reindexing over fields -/

section FieldPresentations

variable {F ι : Type*} [Field F]

/-- **Twisted Vandermonde generator presentation**: `(twistedVandermonde α k t h η).generatedBy`
equals `twistedReedSolomonCode α k t h η`. -/
@[simp]
theorem generatedBy_twistedVandermonde (α : ι → F) (k t h : ℕ) (η : F) :
    (twistedVandermonde α k t h η).generatedBy = twistedReedSolomonCode α k t h η := by
  ext x
  rw [Matrix.mem_generatedBy_iff, twistedReedSolomonCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(Polynomial.degreeLTEquiv F k).symm a, ?_⟩
    simpa using (vecMul_twistedVandermonde α k t h η ((Polynomial.degreeLTEquiv F k).symm a)).symm
  · rintro ⟨f, rfl⟩
    exact ⟨Polynomial.degreeLTEquiv F k f, vecMul_twistedVandermonde α k t h η f⟩

/-- `twistedVandermonde α k t h η` is a generator matrix for `twistedReedSolomonCode α k t h η`. -/
theorem isGeneratorMatrix_twistedVandermonde (α : ι → F) (k t h : ℕ) (η : F) :
    (twistedReedSolomonCode α k t h η).IsGeneratorMatrix (twistedVandermonde α k t h η) := by
  rw [LinearCode.isGeneratorMatrix_def, generatedBy_twistedVandermonde]

/-- **Extended twisted Vandermonde generator presentation**. -/
@[simp]
theorem generatedBy_extTwistedVandermonde (α : ι → Option F) (k t h : ℕ) (η : F) :
    (extTwistedVandermonde α k t h η).generatedBy = extTwistedReedSolomonCode α k t h η := by
  ext x
  rw [Matrix.mem_generatedBy_iff, extTwistedReedSolomonCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(Polynomial.degreeLTEquiv F k).symm a, ?_⟩
    simpa using
      (vecMul_extTwistedVandermonde α k t h η ((Polynomial.degreeLTEquiv F k).symm a)).symm
  · rintro ⟨f, rfl⟩
    exact ⟨Polynomial.degreeLTEquiv F k f, vecMul_extTwistedVandermonde α k t h η f⟩

/-- `extTwistedVandermonde α k t h η` is a generator matrix for
`extTwistedReedSolomonCode α k t h η`. -/
theorem isGeneratorMatrix_extTwistedVandermonde (α : ι → Option F) (k t h : ℕ) (η : F) :
    (extTwistedReedSolomonCode α k t h η).IsGeneratorMatrix (extTwistedVandermonde α k t h η) := by
  rw [LinearCode.isGeneratorMatrix_def, generatedBy_extTwistedVandermonde]

/-- Over a field, `twistedPoly` with a unit twist scalar `η : Fˣ` coincides with the single-twist
(`ℓ = 1`) specialization of `PaperLib.InformationTheory.Coding.twistedPolyLinearMap`. -/
theorem twistedPoly_eq_twistedPolyLinearMap (k t h : ℕ) (η : Fˣ)
    (f : Polynomial.degreeLT F k) :
    twistedPoly k t h (η : F) f =
      PaperLib.InformationTheory.Coding.twistedPolyLinearMap k (fun _ : Fin 1 ↦ t)
        (fun _ : Fin 1 ↦ h) (fun _ : Fin 1 ↦ η) f := by
  rw [twistedPoly_def, PaperLib.InformationTheory.Coding.twistedPolyLinearMap_apply,
    Fin.sum_univ_one, Polynomial.C_mul_X_pow_eq_monomial]

/-- Over a field, `twistedVandermonde` with a unit twist scalar `η : Fˣ` coincides with the
single-twist (`ℓ = 1`) specialization of `PaperLib.InformationTheory.Coding.trsGeneratorMatrix`. -/
theorem twistedVandermonde_eq_trsGeneratorMatrix (α : ι → F) (k t h : ℕ) (η : Fˣ) :
    twistedVandermonde α k t h (η : F) =
      PaperLib.InformationTheory.Coding.trsGeneratorMatrix α k (fun _ : Fin 1 ↦ t)
        (fun _ : Fin 1 ↦ h) (fun _ : Fin 1 ↦ η) := by
  ext r i
  simp [eq_comm]

/-- Over a field, `twistedReedSolomonCode` with a unit twist scalar `η : Fˣ` coincides with the
single-twist (`ℓ = 1`) specialization of `PaperLib.InformationTheory.Coding.trsCode`. -/
theorem twistedReedSolomonCode_eq_trsCode (α : ι → F) (k t h : ℕ) (η : Fˣ) :
    twistedReedSolomonCode α k t h (η : F) =
      PaperLib.InformationTheory.Coding.trsCode α k (fun _ : Fin 1 ↦ t) (fun _ : Fin 1 ↦ h)
        (fun _ : Fin 1 ↦ η) := by
  ext x
  simp [mem_twistedReedSolomonCode, PaperLib.InformationTheory.Coding.mem_trsCode,
    twistedPoly_eq_twistedPolyLinearMap]

/-- Over a field, `twistedReedSolomonCode` with a nonzero scalar `η ≠ 0` coincides with
`PaperLib.InformationTheory.Coding.trsCode` for `Units.mk0 η hη`. -/
theorem twistedReedSolomonCode_eq_trsCode_of_ne_zero (α : ι → F) (k t h : ℕ) {η : F}
    (hη : η ≠ 0) :
    twistedReedSolomonCode α k t h η =
      PaperLib.InformationTheory.Coding.trsCode α k (fun _ : Fin 1 ↦ t) (fun _ : Fin 1 ↦ h)
        (fun _ : Fin 1 ↦ Units.mk0 η hη) :=
  twistedReedSolomonCode_eq_trsCode α k t h (Units.mk0 η hη)

/-- At `η = 0`, `twistedVandermonde α k t h 0` agrees with `grsVandermonde α 1 k`. -/
@[simp]
theorem twistedVandermonde_eta_zero (α : ι → F) (k t h : ℕ) :
    twistedVandermonde α k t h (0 : F) = grsVandermonde α 1 k := by
  ext r j; simp

/-- At `η = 0`, `twistedEvalLinearMap α k t h 0` agrees with `grsEvalLinearMap α 1 k`. -/
@[simp]
theorem twistedEvalLinearMap_eta_zero (α : ι → F) (k t h : ℕ) :
    twistedEvalLinearMap α k t h (0 : F) = grsEvalLinearMap α 1 k := by
  ext f j; simp

/-- At `η = 0`, `twistedReedSolomonCode α k t h 0` recovers `reedSolomonCode α k`. -/
@[simp]
theorem twistedReedSolomonCode_eta_zero (α : ι → F) (k t h : ℕ) :
    twistedReedSolomonCode α k t h (0 : F) = reedSolomonCode α k := by
  rw [twistedReedSolomonCode_def, reedSolomonCode_def, grsCode_def, twistedEvalLinearMap_eta_zero]

/-- When `k ≤ h`, `twistedReedSolomonCode α k t h η` reduces to `reedSolomonCode α k`. -/
@[simp]
theorem twistedReedSolomonCode_of_le (α : ι → F) {k t h : ℕ} (hkh : k ≤ h) (η : F) :
    twistedReedSolomonCode α k t h η = reedSolomonCode α k := by
  ext x
  simp [mem_twistedReedSolomonCode, mem_reedSolomonCode, twistedPoly_of_le hkh]

/-- At `t = 0`, `extTwistedPolyEval` agrees with `extPolyEval`. -/
@[simp]
theorem extTwistedPolyEval_zero (a : Option F) (k : ℕ) (p : F[X]) :
    extTwistedPolyEval a k 0 p = extPolyEval a k p := by
  cases a <;> simp

/-- At `t = 0` and `η = 0`, `extTwistedReedSolomonCode` recovers `extReedSolomonCode`. -/
@[simp]
theorem extTwistedReedSolomonCode_zero_eta_zero (α : ι → Option F) (k h : ℕ) :
    extTwistedReedSolomonCode α k 0 h (0 : F) = extReedSolomonCode α k := by
  ext x
  simp [mem_extTwistedReedSolomonCode, mem_extReedSolomonCode]

/-- At dimension `k = 0`, `twistedReedSolomonCode α 0 t h η` is the zero code `⊥`. -/
theorem twistedReedSolomonCode_zero (α : ι → F) (t h : ℕ) (η : F) :
    twistedReedSolomonCode α 0 t h η = ⊥ := by
  simp

/-- At dimension `k = 0`, `extTwistedReedSolomonCode α 0 t h η` is the zero code `⊥`. -/
@[simp]
theorem extTwistedReedSolomonCode_zero (α : ι → Option F) (t h : ℕ) (η : F) :
    extTwistedReedSolomonCode α 0 t h η = ⊥ := by
  rw [← generatedBy_extTwistedVandermonde]
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  ext j
  simp [Matrix.vecMul_apply, dotProduct]

/-- Coordinate `reindex` transports `twistedReedSolomonCode α k t h η` to `α ∘ e`. -/
theorem twistedReedSolomonCode_reindex {κ : Type*} (α : ι → F) (k t h : ℕ) (η : F) (e : κ ≃ ι) :
    reindex (twistedReedSolomonCode α k t h η) e =
      twistedReedSolomonCode (α ∘ e) k t h η := by
  ext y
  simp only [mem_reindex, mem_twistedReedSolomonCode, Function.comp_apply]
  exact ⟨fun ⟨x, ⟨f, hfx⟩, hyx⟩ ↦ ⟨f, fun j ↦ by rw [← hyx j, hfx (e j)]⟩,
    fun ⟨f, hfy⟩ ↦ ⟨fun i ↦ (twistedPoly k t h η f).eval (α i), ⟨f, fun _ ↦ rfl⟩, hfy⟩⟩

/-- Coordinate `reindex` transports `extTwistedReedSolomonCode α k t h η` to `α ∘ e`. -/
theorem extTwistedReedSolomonCode_reindex {κ : Type*} (α : ι → Option F) (k t h : ℕ) (η : F)
    (e : κ ≃ ι) :
    reindex (extTwistedReedSolomonCode α k t h η) e =
      extTwistedReedSolomonCode (α ∘ e) k t h η := by
  ext y
  simp only [mem_reindex, mem_extTwistedReedSolomonCode, Function.comp_apply]
  exact ⟨fun ⟨x, ⟨f, hfx⟩, hyx⟩ ↦ ⟨f, fun j ↦ by rw [← hyx j, hfx (e j)]⟩,
    fun ⟨f, hfy⟩ ↦
      ⟨fun i ↦ extTwistedPolyEval (α i) k t (twistedPoly k t h η f), ⟨f, fun _ ↦ rfl⟩, hfy⟩⟩

end FieldPresentations

/-! ### Degree-bound dimension, row independence, and minimum-distance bound (`k + t ≤ |ι|`) -/

section DegreeBoundRegime

variable {F ι : Type*} [Field F] [Fintype ι]

/-- When `α : ι → F` is injective, `1 ≤ t`, and `k + t ≤ Fintype.card ι`,
`twistedEvalLinearMap α k t h η` is injective. -/
theorem injective_twistedEvalLinearMap {α : ι → F} (hα : Function.Injective α)
    {k t h : ℕ} {η : F} (ht : 1 ≤ t) (hcard : k + t ≤ Fintype.card ι) :
    Function.Injective (twistedEvalLinearMap α k t h η) := by
  rw [injective_iff_map_eq_zero]
  intro f hf0
  have hmem := Polynomial.mem_degreeLT.mp (twistedPoly_mem_degreeLT k t h η f)
  have hdeg : (twistedPoly k t h η f).degree < ↑(Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    exact hmem.trans_le (Nat.cast_le.mpr hcard)
  have hp0 : twistedPoly k t h η f = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hdeg
      (fun j _ ↦ congrFun hf0 j)
  exact injective_twistedPoly ht η (hp0.trans (twistedPoly_zero k t h η).symm)

/-- Bundled `F`-linear encoding isomorphism
`Polynomial.degreeLT F k ≃ₗ[F] twistedReedSolomonCode α k t h η`. -/
def twistedEncodingEquiv {α : ι → F} (hα : Function.Injective α) (k t h : ℕ) (η : F)
    (ht : 1 ≤ t) (hcard : k + t ≤ Fintype.card ι) :
    Polynomial.degreeLT F k ≃ₗ[F] twistedReedSolomonCode α k t h η :=
  LinearEquiv.ofInjective (twistedEvalLinearMap α k t h η)
    (injective_twistedEvalLinearMap hα ht hcard)

/-- Coercing `twistedEncodingEquiv` to a word yields `twistedEvalLinearMap`. -/
@[simp]
theorem coe_twistedEncodingEquiv_apply {α : ι → F} (hα : Function.Injective α)
    (k t h : ℕ) (η : F) (ht : 1 ≤ t) (hcard : k + t ≤ Fintype.card ι)
    (f : Polynomial.degreeLT F k) :
    (twistedEncodingEquiv hα k t h η ht hcard f : ι → F) =
      twistedEvalLinearMap α k t h η f := (rfl)

/-- Exact dimension `Module.finrank F (twistedReedSolomonCode α k t h η) = k` when `α` is
injective, `1 ≤ t`, and `k + t ≤ Fintype.card ι`. -/
theorem finrank_twistedReedSolomonCode {α : ι → F} (hα : Function.Injective α)
    {k t h : ℕ} {η : F} (ht : 1 ≤ t) (hcard : k + t ≤ Fintype.card ι) :
    Module.finrank F (twistedReedSolomonCode α k t h η) = k := by
  rw [← (twistedEncodingEquiv hα k t h η ht hcard).finrank_eq,
    (Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]

/-- Linear independence of the rows of `twistedVandermonde α k t h η` when `α` is injective,
`1 ≤ t`, and `k + t ≤ Fintype.card ι`. -/
theorem linearIndependent_row_twistedVandermonde {α : ι → F} (hα : Function.Injective α)
    {k t h : ℕ} {η : F} (ht : 1 ≤ t) (hcard : k + t ≤ Fintype.card ι) :
    LinearIndependent F (twistedVandermonde α k t h η).row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← Matrix.generatedBy_eq_span_rows, generatedBy_twistedVandermonde,
    finrank_twistedReedSolomonCode hα ht hcard, Fintype.card_fin]

/-- When `α` is injective, `1 ≤ k`, `1 ≤ t`, and `k + t ≤ Fintype.card ι`,
`twistedReedSolomonCode α k t h η ≠ ⊥`. -/
theorem twistedReedSolomonCode_ne_bot {α : ι → F} (hα : Function.Injective α)
    {k t h : ℕ} {η : F} (hk : 1 ≤ k) (ht : 1 ≤ t) (hcard : k + t ≤ Fintype.card ι) :
    twistedReedSolomonCode α k t h η ≠ ⊥ := by
  intro hbot
  have hdim := finrank_twistedReedSolomonCode (η := η) (h := h) hα ht hcard
  rw [hbot, finrank_bot] at hdim
  omega

/-- General degree-bound minimum-distance lower bound: for injective `α : ι → F`, `1 ≤ k`, `1 ≤ t`,
and `k + t ≤ Fintype.card ι`, `Fintype.card ι - (k + t) + 1 ≤ hammingMinDist`. -/
theorem le_hammingMinDist_twistedReedSolomonCode [DecidableEq F] {α : ι → F}
    (hα : Function.Injective α) {k t h : ℕ} {η : F} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hcard : k + t ≤ Fintype.card ι) :
    Fintype.card ι - (k + t) + 1 ≤
      (twistedReedSolomonCode α k t h η : Set (ι → F)).hammingMinDist := by
  have hbot := twistedReedSolomonCode_ne_bot (η := η) (h := h) hα hk ht hcard
  have hC' : (twistedReedSolomonCode α k t h η).toAddSubgroup ≠ ⊥ :=
    fun h0 ↦ hbot (Submodule.toAddSubgroup_injective h0)
  rw [show (twistedReedSolomonCode α k t h η : Set (ι → F)) =
      ((twistedReedSolomonCode α k t h η).toAddSubgroup : Set (ι → F)) from rfl,
    Set.le_hammingMinDist_iff_hammingNorm hC']
  intro x hx hx0
  obtain ⟨f, hfx⟩ := mem_twistedReedSolomonCode.mp hx
  let p := twistedPoly k t h η f
  have hp0 : p ≠ 0 := by
    intro hp
    apply hx0
    ext j
    simpa [p, hp] using (hfx j).symm
  classical
  let Z : Finset ι := Finset.univ.filter fun j ↦ x j = 0
  have hZ_roots : Finset.image α Z ⊆ p.roots.toFinset := by
    intro a ha
    obtain ⟨j, hjZ, rfl⟩ := Finset.mem_image.mp ha
    have hxj : x j = 0 := (Finset.mem_filter.mp hjZ).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hfx j, hxj]
  have hZ_card : Z.card ≤ k - 1 + t := by
    calc Z.card
        = (Finset.image α Z).card := (Finset.card_image_of_injective Z hα).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hZ_roots
      _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le p.roots
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ k - 1 + t := natDegree_twistedPoly_le hk η f
  have hpart : hammingNorm x + Z.card = Fintype.card ι := by
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun j ↦ x j ≠ 0)
    simpa [Z, hammingNorm] using hcompl
  omega

end DegreeBoundRegime

/-! ### Maximal-minor MDS criterion and the Beelen–Puchinger–Rosenkilde subfield-lifting theorem -/

section SubfieldLiftingMDS

private lemma det_ne_zero_of_linearIndependent_col {F : Type*} [Field F] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) F} (hcol : LinearIndependent F A.col) :
    A.det ≠ 0 := by
  have hrow : LinearIndependent F Aᵀ.row := hcol
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hrow
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
  have hsub : Aᵀ.submatrix id e = (A.submatrix σ id)ᵀ := rfl
  rw [hsub, Matrix.det_transpose, Matrix.det_permute σ A] at he
  intro hdet0
  exact he (by rw [hdet0, mul_zero])

private lemma finrank_eq_and_isMDS_of_isGeneratorMatrix_of_det_ne_zero
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {C : LinearCode F ι} {G : Matrix (Fin k) ι F}
    (hG : C.IsGeneratorMatrix G)
    (hminor : ∀ e : Fin k ↪ ι, (G.submatrix id e).det ≠ 0) :
    Module.finrank F C = k ∧ IsMDS C := by
  have hcard_fin : Fintype.card (Fin k) ≤ Fintype.card ι := by simpa using hk
  obtain ⟨e₀⟩ := Function.Embedding.nonempty_of_card_le hcard_fin
  have hli : LinearIndependent F G.row :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨e₀, hminor e₀⟩
  have hdim : Module.finrank F C = k := by
    have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
    simpa using h.symm
  have hbot : C ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hdim
    omega
  refine ⟨hdim, (LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hbot hG hli).mpr ?_⟩
  intro s hs
  classical
  let _ := Fintype.ofFinite s
  have hs_card : Fintype.card s = Fintype.card (Fin k) := by
    rw [Set.fintypeCard_eq_ncard, hs, hdim, Fintype.card_fin]
  let φ : Fin k ≃ s := (Fintype.equivOfCardEq hs_card).symm
  let e : Fin k ↪ ι := φ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hcol : LinearIndependent F (G.submatrix id e).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero (hminor e)
  have hfun : ((G.submatrix id e).col ∘ φ.symm) = fun x : s ↦ G.col x := by
    ext x r
    simp [e]
  change LinearIndependent F (fun x : s ↦ G.col x)
  exact hfun ▸ hcol.comp φ.symm φ.symm.injective

/-- **Maximal-minor characterization of `k`-dimensional MDS single-twist Reed–Solomon codes**:
for `1 ≤ k` and `k ≤ Fintype.card ι`, `twistedReedSolomonCode α k t h η` has dimension `k` and is
MDS if and only if every `k × k` column minor of `twistedVandermonde α k t h η` is nonzero. -/
theorem finrank_eq_and_isMDS_twistedReedSolomonCode_iff {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] (α : ι → F) {k : ℕ} (hk1 : 1 ≤ k) (t h : ℕ) (η : F)
    (hk : k ≤ Fintype.card ι) :
    (Module.finrank F (twistedReedSolomonCode α k t h η) = k ∧
        IsMDS (twistedReedSolomonCode α k t h η)) ↔
      ∀ e : Fin k ↪ ι, ((twistedVandermonde α k t h η).submatrix id e).det ≠ 0 := by
  let G := twistedVandermonde α k t h η
  let C := twistedReedSolomonCode α k t h η
  have hG : C.IsGeneratorMatrix G := isGeneratorMatrix_twistedVandermonde α k t h η
  refine ⟨?_, finrank_eq_and_isMDS_of_isGeneratorMatrix_of_det_ne_zero hk1 hk hG⟩
  rintro ⟨hdim, hmds⟩ e
  have hli : LinearIndependent F G.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.generatedBy_eq_span_rows, generatedBy_twistedVandermonde, hdim, Fintype.card_fin]
  have hcols :=
    (LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hmds.ne_bot hG hli).mp hmds
  have hs_card : (Set.range e).ncard = Module.finrank F C := by
    rw [Set.ncard_range_of_injective e.injective, Nat.card_eq_fintype_card, Fintype.card_fin, hdim]
  have hli_s : LinearIndependent F (fun x : Set.range e ↦ G.col x) := hcols (Set.range e) hs_card
  let φ : Fin k ≃ Set.range e := Equiv.ofInjective e e.injective
  exact det_ne_zero_of_linearIndependent_col (hli_s.comp φ φ.injective)

/-- In the degree-bound regime (`Function.Injective α`, `1 ≤ k`, `1 ≤ t`, `k + t ≤ Fintype.card ι`),
`twistedReedSolomonCode α k t h η` is MDS if and only if every `k × k` column minor of
`twistedVandermonde α k t h η` has nonzero determinant. -/
theorem isMDS_twistedReedSolomonCode_iff_det_ne_zero {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {α : ι → F} (hα : Function.Injective α) {k t h : ℕ} {η : F}
    (hk1 : 1 ≤ k) (ht : 1 ≤ t) (hcard : k + t ≤ Fintype.card ι) :
    IsMDS (twistedReedSolomonCode α k t h η) ↔
      ∀ e : Fin k ↪ ι, ((twistedVandermonde α k t h η).submatrix id e).det ≠ 0 := by
  have hdim := finrank_twistedReedSolomonCode (η := η) (h := h) hα ht hcard
  rw [← finrank_eq_and_isMDS_twistedReedSolomonCode_iff α hk1 t h η (by omega),
    and_iff_right hdim]

/-- **Row-multilinearity determinant decomposition of twisted Vandermonde minors**. -/
theorem det_submatrix_twistedVandermonde {R ι : Type*} [CommRing R] (α : ι → R)
    {k : ℕ} (t : ℕ) {h : ℕ} (hh : h < k) (η : R) (e : Fin k → ι) :
    ((twistedVandermonde α k t h η).submatrix id e).det =
      (Matrix.vandermonde (α ∘ e)).det +
        η * ((Matrix.vandermonde (α ∘ e))ᵀ.updateRow ⟨h, hh⟩
          (fun c ↦ α (e c) ^ (k - 1 + t))).det := by
  let V : Matrix (Fin k) (Fin k) R := (Matrix.vandermonde (α ∘ e))ᵀ
  let h₀ : Fin k := ⟨h, hh⟩
  let w : Fin k → R := fun c ↦ α (e c) ^ (k - 1 + t)
  have hsub : (twistedVandermonde α k t h η).submatrix id e = V.updateRow h₀ (V h₀ + η • w) := by
    ext r c
    by_cases hr : r = h₀
    · subst hr
      simp [V, h₀, w, Matrix.vandermonde]
    · have hrn : (r : ℕ) ≠ h := fun heq ↦ hr (Fin.ext heq)
      simp [V, hr, hrn, Matrix.vandermonde]
  rw [hsub, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    Matrix.det_transpose]

private lemma det_mem_subfield {F : Type*} [Field F] {m : Type*} [Fintype m] [DecidableEq m]
    (K : Subfield F) {A : Matrix m m F} (hA : ∀ i j, A i j ∈ K) :
    A.det ∈ K := by
  let B : Matrix m m K := Matrix.of fun i j ↦ ⟨A i j, hA i j⟩
  have hmap : K.subtype.mapMatrix B = A := by
    ext i j
    rfl
  rw [← hmap, ← RingHom.map_det]
  exact B.det.2

/-- **Subfield-lifting nonvanishing of twisted Vandermonde minors**: if `α : ι → F` is injective
with `∀ i, α i ∈ K` for a subfield `K : Subfield F`, `η ∉ K`, and `hh : h < k`, then every `k × k`
column minor of `twistedVandermonde α k t h η` is nonzero. -/
theorem det_submatrix_twistedVandermonde_ne_zero_of_mem_subfield {F ι : Type*} [Field F]
    {K : Subfield F} {α : ι → F} (hα : Function.Injective α) (hαK : ∀ i, α i ∈ K)
    {k : ℕ} (t : ℕ) {h : ℕ} (hh : h < k) {η : F} (hη : η ∉ K) (e : Fin k ↪ ι) :
    ((twistedVandermonde α k t h η).submatrix id e).det ≠ 0 := by
  rw [det_submatrix_twistedVandermonde α t hh η e]
  set d₀ := (Matrix.vandermonde (α ∘ e)).det
  set d₁ := ((Matrix.vandermonde (α ∘ e))ᵀ.updateRow ⟨h, hh⟩
    (fun c ↦ α (e c) ^ (k - 1 + t))).det
  have hd₀_ne : d₀ ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (hα.comp e.injective)
  have hd₀_mem : d₀ ∈ K := det_mem_subfield K fun i j ↦ by
    simpa [Matrix.vandermonde] using K.pow_mem (hαK (e i)) (j : ℕ)
  have hd₁_mem : d₁ ∈ K := det_mem_subfield K fun i j ↦ by
    by_cases hi : i = ⟨h, hh⟩
    · subst hi
      simpa using K.pow_mem (hαK (e j)) (k - 1 + t)
    · simpa [hi, Matrix.vandermonde] using K.pow_mem (hαK (e j)) (i : ℕ)
  intro hsum
  by_cases hd₁ : d₁ = 0
  · rw [hd₁, mul_zero, add_zero] at hsum
    exact hd₀_ne hsum
  · apply hη
    have hη_eq : η = -d₀ * d₁⁻¹ := by
      have hmul : η * d₁ = -d₀ := eq_neg_of_add_eq_zero_right hsum
      calc η = η * d₁ * d₁⁻¹ := (mul_inv_cancel_right₀ hd₁ η).symm
        _ = -d₀ * d₁⁻¹ := by rw [hmul]
    rw [hη_eq]
    exact K.mul_mem (K.neg_mem hd₀_mem) (K.inv_mem hd₁_mem)

/-- Under subfield lifting (`∀ i, α i ∈ K`, `η ∉ K`, `hh : h < k`, `k ≤ Fintype.card ι`), the rows
of `twistedVandermonde α k t h η` are linearly independent without requiring `k + t ≤ |ι|`. -/
theorem linearIndependent_row_twistedVandermonde_of_mem_subfield {F ι : Type*} [Field F]
    [Fintype ι] {K : Subfield F} {α : ι → F} (hα : Function.Injective α)
    (hαK : ∀ i, α i ∈ K) {k : ℕ} (t : ℕ) {h : ℕ} (hh : h < k) {η : F} (hη : η ∉ K)
    (hk : k ≤ Fintype.card ι) :
    LinearIndependent F (twistedVandermonde α k t h η).row := by
  have hcard_fin : Fintype.card (Fin k) ≤ Fintype.card ι := by simpa using hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard_fin
  exact Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr
    ⟨e, det_submatrix_twistedVandermonde_ne_zero_of_mem_subfield hα hαK t hh hη e⟩

/-- Under subfield lifting (`∀ i, α i ∈ K`, `η ∉ K`, `hh : h < k`, `k ≤ Fintype.card ι`),
`twistedReedSolomonCode α k t h η` has exact dimension `k`. -/
theorem finrank_twistedReedSolomonCode_of_mem_subfield {F ι : Type*} [Field F] [Fintype ι]
    {K : Subfield F} {α : ι → F} (hα : Function.Injective α) (hαK : ∀ i, α i ∈ K)
    {k : ℕ} (t : ℕ) {h : ℕ} (hh : h < k) {η : F} (hη : η ∉ K) (hk : k ≤ Fintype.card ι) :
    Module.finrank F (twistedReedSolomonCode α k t h η) = k := by
  have hli := linearIndependent_row_twistedVandermonde_of_mem_subfield hα hαK t hh hη hk
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_twistedVandermonde α k t h η) hli
  simpa using h.symm

/-- **Beelen–Puchinger–Rosenkilde subfield-lifting MDS theorem**: if `α : ι → F` is injective with
values in a subfield `K : Subfield F`, `η ∉ K`, `1 ≤ k`, `h < k`, and `k ≤ Fintype.card ι`, then
`twistedReedSolomonCode α k t h η` is Maximum Distance Separable (`IsMDS`). -/
theorem isMDS_twistedReedSolomonCode_of_mem_subfield {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {K : Subfield F} {α : ι → F} (hα : Function.Injective α)
    (hαK : ∀ i, α i ∈ K) {k : ℕ} (hk1 : 1 ≤ k) (t : ℕ) {h : ℕ} (hh : h < k)
    {η : F} (hη : η ∉ K) (hk : k ≤ Fintype.card ι) :
    IsMDS (twistedReedSolomonCode α k t h η) :=
  ((finrank_eq_and_isMDS_twistedReedSolomonCode_iff α hk1 t h η hk).mpr
    (det_submatrix_twistedVandermonde_ne_zero_of_mem_subfield hα hαK t hh hη)).2

/-- Exact minimum Hamming distance `Fintype.card ι - k + 1` under the subfield-lifting hypotheses.
-/
theorem hammingMinDist_twistedReedSolomonCode_of_mem_subfield {F ι : Type*} [Field F]
    [DecidableEq F] [Fintype ι] {K : Subfield F} {α : ι → F} (hα : Function.Injective α)
    (hαK : ∀ i, α i ∈ K) {k : ℕ} (hk1 : 1 ≤ k) (t : ℕ) {h : ℕ} (hh : h < k)
    {η : F} (hη : η ∉ K) (hk : k ≤ Fintype.card ι) :
    (twistedReedSolomonCode α k t h η : Set (ι → F)).hammingMinDist =
      Fintype.card ι - k + 1 := by
  rw [(isMDS_twistedReedSolomonCode_of_mem_subfield hα hαK hk1 t hh hη hk).hammingMinDist_eq,
    finrank_twistedReedSolomonCode_of_mem_subfield hα hαK t hh hη hk]

/-- Ring-homomorphism formulation of row independence under subfield lifting (`η ∉ Set.range φ`).
-/
theorem linearIndependent_row_twistedVandermonde_map_of_notMem_range {L F ι : Type*}
    [Field L] [Field F] [Fintype ι] (φ : L →+* F) {α₀ : ι → L} (hα₀ : Function.Injective α₀)
    {k : ℕ} (t : ℕ) {h : ℕ} (hh : h < k) {η : F} (hη : η ∉ Set.range φ)
    (hk : k ≤ Fintype.card ι) :
    LinearIndependent F (twistedVandermonde (φ ∘ α₀) k t h η).row :=
  linearIndependent_row_twistedVandermonde_of_mem_subfield (K := φ.fieldRange)
    (φ.injective.comp hα₀) (fun i ↦ ⟨α₀ i, rfl⟩) t hh hη hk

/-- Ring-homomorphism formulation of exact dimension `k` under subfield lifting
(`η ∉ Set.range φ`). -/
theorem finrank_twistedReedSolomonCode_map_of_notMem_range {L F ι : Type*} [Field L] [Field F]
    [Fintype ι] (φ : L →+* F) {α₀ : ι → L} (hα₀ : Function.Injective α₀)
    {k : ℕ} (t : ℕ) {h : ℕ} (hh : h < k) {η : F} (hη : η ∉ Set.range φ)
    (hk : k ≤ Fintype.card ι) :
    Module.finrank F (twistedReedSolomonCode (φ ∘ α₀) k t h η) = k :=
  finrank_twistedReedSolomonCode_of_mem_subfield (K := φ.fieldRange) (φ.injective.comp hα₀)
    (fun i ↦ ⟨α₀ i, rfl⟩) t hh hη hk

/-- Ring-homomorphism formulation of the Beelen–Puchinger–Rosenkilde subfield-lifting MDS theorem:
for `φ : L →+* F`, injective `α₀ : ι → L`, `η ∉ Set.range φ`, `1 ≤ k`, `h < k`, and
`k ≤ Fintype.card ι`, `twistedReedSolomonCode (φ ∘ α₀) k t h η` is MDS. -/
theorem isMDS_twistedReedSolomonCode_map_of_notMem_range {L F ι : Type*} [Field L] [Field F]
    [DecidableEq F] [Fintype ι] (φ : L →+* F) {α₀ : ι → L} (hα₀ : Function.Injective α₀)
    {k : ℕ} (hk1 : 1 ≤ k) (t : ℕ) {h : ℕ} (hh : h < k) {η : F} (hη : η ∉ Set.range φ)
    (hk : k ≤ Fintype.card ι) :
    IsMDS (twistedReedSolomonCode (φ ∘ α₀) k t h η) :=
  isMDS_twistedReedSolomonCode_of_mem_subfield (K := φ.fieldRange) (φ.injective.comp hα₀)
    (fun i ↦ ⟨α₀ i, rfl⟩) hk1 t hh hη hk

/-- Ring-homomorphism formulation of exact minimum distance `Fintype.card ι - k + 1` under subfield
lifting (`η ∉ Set.range φ`). -/
theorem hammingMinDist_twistedReedSolomonCode_map_of_notMem_range {L F ι : Type*} [Field L]
    [Field F] [DecidableEq F] [Fintype ι] (φ : L →+* F) {α₀ : ι → L}
    (hα₀ : Function.Injective α₀) {k : ℕ} (hk1 : 1 ≤ k) (t : ℕ) {h : ℕ} (hh : h < k)
    {η : F} (hη : η ∉ Set.range φ) (hk : k ≤ Fintype.card ι) :
    (twistedReedSolomonCode (φ ∘ α₀) k t h η : Set (ι → F)).hammingMinDist =
      Fintype.card ι - k + 1 :=
  hammingMinDist_twistedReedSolomonCode_of_mem_subfield (K := φ.fieldRange) (φ.injective.comp hα₀)
    (fun i ↦ ⟨α₀ i, rfl⟩) hk1 t hh hη hk

/-- Projective subfield-lifting MDS theorem at leading hook `h = k - 1`: if `α : ι → Option F` is
injective, every affine point of `α` lies in `K : Subfield F`, `η ∉ K`, `1 ≤ k`, `1 ≤ t`, and
`k ≤ Fintype.card ι`, then `extTwistedReedSolomonCode α k t (k - 1) η` is MDS. -/
theorem isMDS_extTwistedReedSolomonCode_sub_one_of_mem_subfield {F ι : Type*} [Field F]
    [DecidableEq F] [Fintype ι] {K : Subfield F} {α : ι → Option F}
    (hα : Function.Injective α) (hαK : ∀ i x, α i = some x → x ∈ K)
    {k : ℕ} (hk1 : 1 ≤ k) {t : ℕ} (ht : 1 ≤ t) {η : F} (hη : η ∉ K)
    (hk : k ≤ Fintype.card ι) :
    IsMDS (extTwistedReedSolomonCode α k t (k - 1) η) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Nat.add_sub_cancel]
  have hG := isGeneratorMatrix_extTwistedVandermonde α (m + 1) t m η
  have hη0 : η ≠ 0 := fun h0 ↦ hη (h0 ▸ K.zero_mem)
  refine (finrank_eq_and_isMDS_of_isGeneratorMatrix_of_det_ne_zero hk1 hk hG fun e ↦ ?_).2
  let G := extTwistedVandermonde α (m + 1) t m η
  by_cases hnone : ∃ c₀ : Fin (m + 1), α (e c₀) = none
  · obtain ⟨c₀, hc₀⟩ := hnone
    have hsome : ∀ c : Fin m, ∃ x : F, α (e (c₀.succAbove c)) = some x := by
      intro c
      cases hval : α (e (c₀.succAbove c)) with
      | some x => exact ⟨x, rfl⟩
      | none =>
        have heq := e.injective (hα (hval.trans hc₀.symm))
        exact absurd heq (Fin.succAbove_ne c₀ c)
    choose β hβ using hsome
    have hβ_inj : Function.Injective β := by
      intro c₁ c₂ hb
      have h1 : α (e (c₀.succAbove c₁)) = α (e (c₀.succAbove c₂)) := by rw [hβ c₁, hβ c₂, hb]
      exact Fin.succAbove_right_injective (e.injective (hα h1))
    have hcol_c₀ : ∀ r : Fin (m + 1), G r (e c₀) = if r = Fin.last m then η else 0 := by
      intro r
      simpa [G, Fin.ext_iff] using extTwistedVandermonde_apply_of_eq_none (h := m) ht η r hc₀
    change (G.submatrix id e).det ≠ 0
    rw [Matrix.det_succ_column _ c₀, Finset.sum_eq_single (Fin.last m)]
    · have hlast : (G.submatrix id e) (Fin.last m) c₀ = η := by
        simpa using hcol_c₀ (Fin.last m)
      have hsub : (G.submatrix id e).submatrix (Fin.last m).succAbove c₀.succAbove =
          (Matrix.vandermonde β)ᵀ := by
        ext r c
        have hr_ne : (r : ℕ) ≠ m := ne_of_lt r.2
        simp [G, extTwistedVandermonde_apply, hβ c, Fin.succAbove_last, hr_ne, Matrix.vandermonde]
      rw [hlast, hsub, Matrix.det_transpose]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hη0) ?_
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hβ_inj
    · intro r _ hr
      have hr0 : (G.submatrix id e) r c₀ = 0 := by simpa [hr] using hcol_c₀ r
      rw [hr0, mul_zero, zero_mul]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · push Not at hnone
    have hsome : ∀ c : Fin (m + 1), ∃ x : F, α (e c) = some x :=
      fun c ↦ Option.ne_none_iff_exists'.mp (hnone c)
    choose β hβ using hsome
    have hβ_inj : Function.Injective β := by
      intro c₁ c₂ hb
      have h1 : α (e c₁) = α (e c₂) := by rw [hβ c₁, hβ c₂, hb]
      exact e.injective (hα h1)
    have hβK : ∀ c, β c ∈ K := fun c ↦ hαK (e c) (β c) (hβ c)
    have hsub : (extTwistedVandermonde α (m + 1) t m η).submatrix id e =
        (twistedVandermonde β (m + 1) t m η).submatrix id (Function.Embedding.refl _) := by
      ext r c
      simp [extTwistedVandermonde_apply, hβ c, twistedVandermonde_apply]
    rw [hsub]
    exact det_submatrix_twistedVandermonde_ne_zero_of_mem_subfield hβ_inj hβK t
      (Nat.lt_succ_self m) hη (Function.Embedding.refl _)

end SubfieldLiftingMDS

/-! ### Concrete positive and negative MDS witnesses over finite fields -/

section ConcreteWitnesses

local instance instFactPrimeThreeTRS : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance instFactPrimeFiveTRS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Over `GaloisField 3 2`, every twist scalar `η` outside `Set.range (algebraMap (ZMod 3) _)`
yields an MDS single-twist Reed–Solomon code on `ZMod 3` for all `1 ≤ k ≤ 3` and `h < k`. -/
theorem isMDS_twistedReedSolomonCode_gf9
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (t : ℕ) {h : ℕ} (hh : h < k)
    {η : GaloisField 3 2} (hη : η ∉ Set.range (algebraMap (ZMod 3) (GaloisField 3 2))) :
    @IsMDS (GaloisField 3 2) (ZMod 3) _ (Classical.decEq _) _
      (twistedReedSolomonCode (algebraMap (ZMod 3) (GaloisField 3 2)) k t h η) := by
  let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
  exact isMDS_twistedReedSolomonCode_map_of_notMem_range
    (algebraMap (ZMod 3) (GaloisField 3 2)) Function.injective_id hk1 t hh hη
    (by simpa [ZMod.card] using hk3)

/-- Existence of a `[3, 2, 2]_9` MDS single-twist Reed–Solomon code over `GaloisField 3 2` with
evaluation locus `ZMod 3`, twist `t = 2` (`k + t = 4 > 3`), hook `h = 0`, and twist scalar outside
`ZMod 3`. -/
theorem exists_isMDS_twistedReedSolomonCode_gf9 :
    ∃ η : GaloisField 3 2,
      η ∉ Set.range (algebraMap (ZMod 3) (GaloisField 3 2)) ∧
        @IsMDS (GaloisField 3 2) (ZMod 3) _ (Classical.decEq _) _
          (twistedReedSolomonCode (algebraMap (ZMod 3) (GaloisField 3 2)) 2 2 0 η) := by
  have hlt :
      Nat.card (Set.range (algebraMap (ZMod 3) (GaloisField 3 2))) <
        Nat.card (GaloisField 3 2) := by
    calc Nat.card (Set.range (algebraMap (ZMod 3) (GaloisField 3 2)))
        ≤ Nat.card (ZMod 3) :=
          Nat.card_le_card_of_surjective
            (Set.rangeFactorization (algebraMap (ZMod 3) (GaloisField 3 2)))
            Set.rangeFactorization_surjective
      _ = 3 := Nat.card_zmod 3
      _ < 3 ^ 2 := by norm_num
      _ = Nat.card (GaloisField 3 2) := (GaloisField.card 3 2 (by omega)).symm
  have hne : Set.range (algebraMap (ZMod 3) (GaloisField 3 2)) ≠ Set.univ := by
    intro hall
    rw [hall, Nat.card_coe_set_eq, Set.ncard_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨η, hη⟩ := Set.nonempty_compl.mpr hne
  exact ⟨η, hη, isMDS_twistedReedSolomonCode_gf9 (by omega) (by omega) 2 (by omega) hη⟩

/-- Four-point affine locus `[0, 1, 2, 4]` in `ZMod 5` whose distinct pairwise products avoid `1`.
-/
def zmodFivePosLocus : Fin 4 → ZMod 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4

/-- Four-point affine locus `[0, 1, 2, 3]` in `ZMod 5` containing `2` and `3` with `2 * 3 = 1`. -/
def zmodFiveNegLocus : Fin 4 → ZMod 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3

/-- Positive prime-field witness: `twistedReedSolomonCode zmodFivePosLocus 2 1 0 1` is a
`[4, 2, 3]_5` MDS single-twist Reed–Solomon code over `ZMod 5`. -/
theorem isMDS_twistedReedSolomonCode_zmod_five_pos :
    IsMDS (twistedReedSolomonCode zmodFivePosLocus 2 1 0 (1 : ZMod 5)) := by
  have hinj : Function.Injective zmodFivePosLocus := by decide
  rw [isMDS_twistedReedSolomonCode_iff_det_ne_zero hinj (by omega) (by omega) (by decide)]
  intro e
  rw [Matrix.det_fin_two]
  have hcheck : ∀ i j : Fin 4, i ≠ j →
      (zmodFivePosLocus i ^ 0 + 1 * zmodFivePosLocus i ^ 2) * zmodFivePosLocus j ^ 1 -
        (zmodFivePosLocus j ^ 0 + 1 * zmodFivePosLocus j ^ 2) * zmodFivePosLocus i ^ 1 ≠ 0 := by
    decide
  simpa [twistedVandermonde_apply] using hcheck (e 0) (e 1) (e.injective.ne (by decide))

/-- Negative prime-field witness (hypothesis sharpness of `η ∉ K`): on `zmodFiveNegLocus` with
`η = 1 ∈ ZMod 5`, `twistedReedSolomonCode zmodFiveNegLocus 2 1 0 1` is **not** MDS. -/
theorem not_isMDS_twistedReedSolomonCode_zmod_five_neg :
    ¬ IsMDS (twistedReedSolomonCode zmodFiveNegLocus 2 1 0 (1 : ZMod 5)) := by
  have hinj : Function.Injective zmodFiveNegLocus := by decide
  rw [isMDS_twistedReedSolomonCode_iff_det_ne_zero hinj (by omega) (by omega) (by decide)]
  push Not
  refine ⟨⟨fun i ↦ if i = 0 then 2 else 3, by decide⟩, ?_⟩
  rw [Matrix.det_fin_two]
  decide

/-- Full-field negative witness: `twistedReedSolomonCode (id : ZMod 5 → ZMod 5) 2 1 0 1` is **not**
MDS. -/
theorem not_isMDS_twistedReedSolomonCode_zmod_five_id :
    ¬ IsMDS (twistedReedSolomonCode (id : ZMod 5 → ZMod 5) 2 1 0 (1 : ZMod 5)) := by
  rw [isMDS_twistedReedSolomonCode_iff_det_ne_zero Function.injective_id
    (by omega) (by omega) (by decide)]
  push Not
  refine ⟨⟨fun i ↦ if i = 0 then 2 else 3, by decide⟩, ?_⟩
  rw [Matrix.det_fin_two]
  decide

end ConcreteWitnesses

end PaperLib.CodingTheory
