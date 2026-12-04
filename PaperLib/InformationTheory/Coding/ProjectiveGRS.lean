module

public import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.LinearAlgebra.Vandermonde

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Extended Generalized Reed–Solomon Codes over the Projective Line `F ∪ {∞}`

This module extends `PaperLib.InformationTheory.Coding.ReedSolomon` to evaluation loci taking
values in `Option F` (`some a ↦ a`, `none ↦ ∞`), matching the standard coding-theoretic definition
of (doubly) extended Generalized Reed–Solomon codes `GRS_k(α, v)` of lengths up to `|F| + 1`,
together with the predicates `CodingTheory.IsGeneralizedReedSolomonCode` and
`CodingTheory.IsNonReedSolomonCode`, and bridges to `TauCeti.extendedGRSCode`:

1. **Extended evaluation codes**: `CodingTheory.extPolyEval`, `CodingTheory.extGrsEvalLinearMap`,
   `CodingTheory.extGrsCode`, `CodingTheory.extReedSolomonCode`, and their weighted generator
   matrix `CodingTheory.extGrsVandermonde`, whose transpose for `v = 1` coincides with
   `Matrix.rectVandermonde`.
2. **Boundary coincidence, parameters, and MDS optimality**: when `α` takes only affine values
   `some ∘ α₀`, `extGrsCode` reduces to `grsCode`; along `Option.map α` it equals
   `TauCeti.extendedGRSCode`. For injective `α : ι → Option F`, we prove injectivity for
   `k ≤ Fintype.card ι`, surjectivity `⊤` for `Fintype.card ι ≤ k`, exact dimension `k`, minimum
   distance `Fintype.card ι - k + 1`, and `TauCeti.IsMDS` (including length `|F| + 1`).
3. **Explicit Euclidean duality**: `CodingTheory.extGrsDualMultiplier` unifies the affine
   barycentric weights and the `-1` weight at `∞`, proving `(extGrsCode α v k).euclideanDual =
   extGrsCode α (extGrsDualMultiplier hα v) (Fintype.card ι - k)` across all `0 ≤ k ≤ n`.
4. **Möbius reduction and GRS / non-RS classification**: whenever a point `β : F` is omitted from
   `Set.range α`, `extGrsCode α v k` equals an affine `grsCode` via `x ↦ (x - β)⁻¹`. We define
   `CodingTheory.IsGeneralizedReedSolomonCode` and `CodingTheory.IsNonReedSolomonCode`, establish
   monomial and dual invariance, characterize equivalence to affine Reed–Solomon codes when
   `|ι| ≤ |F|`, and construct the `[6, 3, 4]_5` extended Reed–Solomon MDS witness on
   `Option (ZMod 5)`.

## Main declarations

* `CodingTheory.extPolyEval`, `CodingTheory.extGrsEvalLinearMap`, `CodingTheory.extGrsCode`,
  `CodingTheory.extReedSolomonCode`, `CodingTheory.extGrsVandermonde`: extended polynomial
  evaluation at `Option F`, extended GRS/RS codes, and weighted Vandermonde matrix.
* `CodingTheory.extGrsEvalLinearMap_optionMap_eq_extendedGRSEvalLinearMap`,
  `CodingTheory.extGrsCode_optionMap_eq_extendedGRSCode`,
  `CodingTheory.extReedSolomonCode_optionMap_eq_extendedReedSolomonCode`,
  `CodingTheory.isGeneralizedReedSolomonCode_extendedGRSCode`: bridges to `TauCeti.extendedGRSCode`.
* `CodingTheory.extGrsCode_zero`, `CodingTheory.extGrsCode_eq_top_of_card_le`,
  `CodingTheory.extGrsEncodingEquiv`, `CodingTheory.finrank_extGrsCode`,
  `CodingTheory.hammingMinDist_extGrsCode`, `CodingTheory.isMDS_extGrsCode`: exact dimension,
  minimum distance, and MDS theorem for lengths up to `|F| + 1`.
* `CodingTheory.extGrsNodalUnit`, `CodingTheory.extGrsDualMultiplier`,
  `CodingTheory.euclideanDual_extGrsCode`: explicit Euclidean dual of every extended GRS code.
* `CodingTheory.extGrsMobiusCoord`, `CodingTheory.extGrsMobiusUnit`,
  `CodingTheory.extGrsCode_eq_grsCode_mobius`, `CodingTheory.IsGeneralizedReedSolomonCode`,
  `CodingTheory.IsNonReedSolomonCode`: Möbius reduction and GRS/non-RS predicates.
* `CodingTheory.isMDS_extReedSolomonCode_option_zmod_five`,
  `CodingTheory.euclideanDual_extReedSolomonCode_option_zmod_five`: concrete `[6, 3, 4]_5` witness.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace CodingTheory

open TauCeti

/-! ### Extended polynomial evaluation, `extGrsCode`, and `rectVandermonde` generator matrices -/

section Definitions

variable {F ι : Type*} [Field F]

/-- Evaluation of a polynomial `f : F[X]` at an extended point `a : Option F` relative to degree
bound `k`: `f.eval x` when `a = some x`, and the coefficient `f.coeff (k - 1)` at `a = none`
(`∞`). -/
def extPolyEval (a : Option F) (k : ℕ) (f : F[X]) : F :=
  Option.elim a (f.coeff (k - 1)) f.eval

/-- Evaluation at `some x` agrees with `Polynomial.eval`. -/
@[simp, grind =]
theorem extPolyEval_some (x : F) (k : ℕ) (f : F[X]) :
    extPolyEval (some x) k f = f.eval x := (rfl)

/-- Evaluation at `none` (`∞`) extracts `f.coeff (k - 1)`. -/
@[simp, grind =]
theorem extPolyEval_none (k : ℕ) (f : F[X]) :
    extPolyEval none k f = f.coeff (k - 1) := (rfl)

private lemma extPolyEval_add (a : Option F) (k : ℕ) (f g : F[X]) :
    extPolyEval a k (f + g) = extPolyEval a k f + extPolyEval a k g := by cases a <;> simp

private lemma extPolyEval_smul (a : Option F) (k : ℕ) (c : F) (f : F[X]) :
    extPolyEval a k (c • f) = c * extPolyEval a k f := by cases a <;> simp [smul_eq_mul]

/-- Weighted extended polynomial evaluation map `Polynomial.degreeLT F k →ₗ[F] (ι → F)` sending
`f` to `fun i ↦ (v i : F) * extPolyEval (α i) k f.1`. -/
def extGrsEvalLinearMap (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) :
    Polynomial.degreeLT F k →ₗ[F] (ι → F) where
  toFun f i := (v i : F) * extPolyEval (α i) k f.1
  map_add' f g := by ext i; simp [extPolyEval_add, mul_add]
  map_smul' c f := by ext i; simp [extPolyEval_smul, mul_left_comm]

/-- Pointwise evaluation formula for `extGrsEvalLinearMap`. -/
@[simp, grind =]
theorem extGrsEvalLinearMap_apply (α : ι → Option F) (v : ι → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) (i : ι) :
    extGrsEvalLinearMap α v k f i = (v i : F) * extPolyEval (α i) k f.1 := (rfl)

/-- On an affine locus `some ∘ α₀`, `extGrsEvalLinearMap` coincides with `grsEvalLinearMap`. -/
@[simp]
theorem extGrsEvalLinearMap_some (α₀ : ι → F) (v : ι → Fˣ) (k : ℕ) :
    extGrsEvalLinearMap (Option.some ∘ α₀) v k = grsEvalLinearMap α₀ v k := by
  ext f i
  simp [extGrsEvalLinearMap_apply, grsEvalLinearMap_apply]

/-- The **extended Generalized Reed–Solomon (GRS) code** `extGrsCode α v k ≤ ι → F` of degree
bound `k`, evaluation locus `α : ι → Option F`, and nonzero column multipliers `v : ι → Fˣ`. -/
def extGrsCode (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) : LinearCode F ι :=
  LinearMap.range (extGrsEvalLinearMap α v k)

/-- `extGrsCode α v k` is the range of `extGrsEvalLinearMap α v k`. -/
theorem extGrsCode_def (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) :
    extGrsCode α v k = LinearMap.range (extGrsEvalLinearMap α v k) := (rfl)

/-- Membership in `extGrsCode α v k`. -/
@[simp, grind =]
theorem mem_extGrsCode {α : ι → Option F} {v : ι → Fˣ} {k : ℕ} {x : ι → F} :
    x ∈ extGrsCode α v k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        ∀ i, (v i : F) * extPolyEval (α i) k f = x i := by
  rw [extGrsCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ ↦ rfl⟩
  · rintro ⟨f, hf, hfx⟩
    exact ⟨⟨f, hf⟩, funext hfx⟩

/-- On an affine locus `some ∘ α₀`, `extGrsCode` agrees with `grsCode`. -/
@[simp]
theorem extGrsCode_some (α₀ : ι → F) (v : ι → Fˣ) (k : ℕ) :
    extGrsCode (Option.some ∘ α₀) v k = grsCode α₀ v k := by
  rw [extGrsCode_def, grsCode_def, extGrsEvalLinearMap_some]

/-- The **extended Reed–Solomon code** `extReedSolomonCode α k := extGrsCode α 1 k`. -/
def extReedSolomonCode (α : ι → Option F) (k : ℕ) : LinearCode F ι :=
  extGrsCode α 1 k

/-- `extReedSolomonCode α k` is `extGrsCode α 1 k`. -/
theorem extReedSolomonCode_def (α : ι → Option F) (k : ℕ) :
    extReedSolomonCode α k = extGrsCode α 1 k := (rfl)

/-- Membership in `extReedSolomonCode α k`. -/
@[simp, grind =]
theorem mem_extReedSolomonCode {α : ι → Option F} {k : ℕ} {x : ι → F} :
    x ∈ extReedSolomonCode α k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        ∀ i, extPolyEval (α i) k f = x i := by
  simp [extReedSolomonCode_def]

/-- On an affine locus `some ∘ α₀`, `extReedSolomonCode` agrees with `reedSolomonCode`. -/
@[simp]
theorem extReedSolomonCode_some (α₀ : ι → F) (k : ℕ) :
    extReedSolomonCode (Option.some ∘ α₀) k = reedSolomonCode α₀ k := by
  rw [extReedSolomonCode_def, extGrsCode_some, reedSolomonCode_def]

/-- Along `Option.map α` and `Option.elim o 1 v`, `extGrsEvalLinearMap` coincides with
`TauCeti.extendedGRSEvalLinearMap`. -/
theorem extGrsEvalLinearMap_optionMap_eq_extendedGRSEvalLinearMap (α : ι → F) (v : ι → Fˣ)
    (k : ℕ) :
    extGrsEvalLinearMap (Option.map α) (fun o ↦ Option.elim o 1 v) k =
      extendedGRSEvalLinearMap α v k := by
  ext f (_ | i) <;> simp

/-- Along `Option.map α` and `Option.elim o 1 v`, `extGrsCode` coincides with
`TauCeti.extendedGRSCode`. -/
theorem extGrsCode_optionMap_eq_extendedGRSCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    extGrsCode (Option.map α) (fun o ↦ Option.elim o 1 v) k = extendedGRSCode α v k := by
  rw [extGrsCode_def, extendedGRSCode_def,
    extGrsEvalLinearMap_optionMap_eq_extendedGRSEvalLinearMap]

/-- Along `Option.map α`, `extReedSolomonCode` coincides with `TauCeti.extendedReedSolomonCode`. -/
theorem extReedSolomonCode_optionMap_eq_extendedReedSolomonCode (α : ι → F) (k : ℕ) :
    extReedSolomonCode (Option.map α) k = extendedReedSolomonCode α k := by
  have hv : (fun o : Option ι ↦ Option.elim o (1 : Fˣ) (1 : ι → Fˣ)) = 1 := by
    ext (_ | i) <;> rfl
  rw [extReedSolomonCode_def, extendedReedSolomonCode_def,
    ← extGrsCode_optionMap_eq_extendedGRSCode α 1 k, hv]

/-- `extGrsCode α v k` is the image of `extReedSolomonCode α k` under `monomialEquiv v id`. -/
theorem extGrsCode_eq_map_extReedSolomonCode (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) :
    extGrsCode α v k =
      (extReedSolomonCode α k).map (monomialEquiv v (Equiv.refl ι)).toLinearMap := by
  ext x
  rw [Submodule.mem_map_equiv, mem_extReedSolomonCode, mem_extGrsCode]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [monomialEquiv_symm_apply, Equiv.refl_apply]
  exact ⟨fun h ↦ by rw [← h, ← mul_assoc, Units.inv_mul, one_mul],
    fun h ↦ by rw [h, ← mul_assoc, Units.mul_inv, one_mul]⟩

/-- Every extended GRS code `extGrsCode α v k` is monomially equivalent to `extReedSolomonCode α k`.
-/
theorem isMonomialEquivalent_extGrsCode_extReedSolomonCode
    (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) :
    IsMonomialEquivalent (extGrsCode α v k) (extReedSolomonCode α k) :=
  (isMonomialEquivalent_iff.mpr
    ⟨v, Equiv.refl ι, (extGrsCode_eq_map_extReedSolomonCode α v k).symm⟩).symm

/-- Reindexing coordinates transports `extGrsCode`. -/
theorem extGrsCode_reindex {κ : Type*} (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) (e : κ ≃ ι) :
    reindex (extGrsCode α v k) e = extGrsCode (α ∘ e) (v ∘ e) k := by
  ext y
  simp only [mem_reindex, mem_extGrsCode]
  constructor
  · rintro ⟨x, ⟨f, hf, hfx⟩, hyx⟩
    exact ⟨f, hf, fun j ↦ by simpa only [Function.comp_apply, hyx j] using hfx (e j)⟩
  · rintro ⟨f, hf, hfy⟩
    exact ⟨fun i ↦ (v i : F) * extPolyEval (α i) k f, ⟨f, hf, fun _ ↦ rfl⟩,
      fun j ↦ hfy j⟩

/-- Reindexing coordinates transports `extReedSolomonCode`. -/
theorem extReedSolomonCode_reindex {κ : Type*} (α : ι → Option F) (k : ℕ) (e : κ ≃ ι) :
    reindex (extReedSolomonCode α k) e = extReedSolomonCode (α ∘ e) k :=
  extGrsCode_reindex α 1 k e

/-- The **extended weighted Vandermonde generator matrix** of size `Fin k × ι`: finite columns
`(v i : F) * a ^ r`, and `[0, ..., 0, v i]ᵀ` at infinity (`α i = none`). -/
def extGrsVandermonde (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) : Matrix (Fin k) ι F :=
  Matrix.of fun r : Fin k ↦ fun i : ι ↦
    (v i : F) * Option.elim (α i) (if (r : ℕ) = k - 1 then 1 else 0) (fun a ↦ a ^ (r : ℕ))

/-- Entry formula for `extGrsVandermonde`. -/
@[simp, grind =]
theorem extGrsVandermonde_apply (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) (r : Fin k) (i : ι) :
    extGrsVandermonde α v k r i =
      (v i : F) * Option.elim (α i) (if (r : ℕ) = k - 1 then 1 else 0) (fun a ↦ a ^ (r : ℕ)) :=
  (rfl)

/-- On an affine locus `some ∘ α₀`, `extGrsVandermonde` coincides with `grsVandermonde`. -/
@[simp]
theorem extGrsVandermonde_some (α₀ : ι → F) (v : ι → Fˣ) (k : ℕ) :
    extGrsVandermonde (Option.some ∘ α₀) v k = grsVandermonde α₀ v k := by
  ext r i
  simp

/-- Transpose presentation of `extGrsVandermonde α 1 k` as `Matrix.rectVandermonde`. -/
theorem transpose_extGrsVandermonde_one_eq_rectVandermonde (α : ι → Option F) (k : ℕ) :
    (extGrsVandermonde α 1 k)ᵀ =
      Matrix.rectVandermonde (fun i ↦ Option.elim (α i) 1 id)
        (fun i ↦ Option.elim (α i) 0 (fun _ ↦ 1)) k := by
  cases k with
  | zero =>
    ext i r
    exact Fin.elim0 r
  | succ m =>
    ext i r
    simp only [Matrix.transpose_apply, extGrsVandermonde_apply, Pi.one_apply, Units.val_one,
      one_mul, Matrix.rectVandermonde_apply]
    cases hαi : α i with
    | none =>
      simp only [Option.elim_none, one_pow, one_mul, Nat.add_sub_cancel]
      by_cases hr : (r : ℕ) = m
      · have hre : r = Fin.last m := Fin.ext hr
        simp [hre]
      · have hlt : (r : ℕ) < m := lt_of_le_of_ne (Nat.le_of_lt_succ r.2) hr
        have hrev : (r.rev : ℕ) = m - (r : ℕ) := by simp [Fin.val_rev]
        have hne : m - (r : ℕ) ≠ 0 := by omega
        rw [hrev]
        simp [hr, zero_pow hne]
    | some a =>
      simp

/-- The row space `(extGrsVandermonde α v k).generatedBy` equals `extGrsCode α v k`. -/
@[simp]
theorem generatedBy_extGrsVandermonde (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) :
    (extGrsVandermonde α v k).generatedBy = extGrsCode α v k := by
  ext x
  rw [Matrix.mem_generatedBy_iff, mem_extGrsCode]
  have hsum_eq (a : Fin k → F) (i : ι) :
      (a ᵥ* extGrsVandermonde α v k) i =
        (v i : F) * extPolyEval (α i) k ((Polynomial.degreeLTEquiv F k).symm a).1 := by
    let f := (Polynomial.degreeLTEquiv F k).symm a
    have ha : Polynomial.degreeLTEquiv F k f = a := LinearEquiv.apply_symm_apply _ a
    cases hαi : α i with
    | none =>
      simp only [Matrix.vecMul_apply, dotProduct, extGrsVandermonde_apply, Matrix.col_apply,
        hαi, Option.elim_none, mul_ite, mul_one, mul_zero, extPolyEval_none]
      cases k with
      | zero =>
        have hf0 : ((Polynomial.degreeLTEquiv F 0).symm a).1 = 0 := by
          have hlt := Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F 0).symm a).2
          rw [Nat.cast_zero] at hlt
          exact Polynomial.degree_eq_bot.mp
            (by cases hdeg : ((Polynomial.degreeLTEquiv F 0).symm a).1.degree <;> simp_all)
        simp [hf0]
      | succ m =>
        have hc : ((Polynomial.degreeLTEquiv F (m + 1)).symm a).1.coeff m =
            a ⟨m, Nat.lt_succ_self m⟩ :=
          congrFun ha ⟨m, Nat.lt_succ_self m⟩
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_eq_single (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))]
        · simp [hc, mul_comm]
        · intro r _ hr; simp [show (r : ℕ) ≠ m from fun h ↦ hr (Fin.ext h)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    | some z =>
      have heval : f.1.eval z = ∑ r : Fin k, a r * z ^ (r : ℕ) := by
        rw [Polynomial.eval_eq_sum_degreeLTEquiv f.2, ha]
      simp only [Matrix.vecMul_apply, dotProduct, extGrsVandermonde_apply, Matrix.col_apply,
        hαi, Option.elim_some, extPolyEval_some]
      rw [heval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
  constructor
  · rintro ⟨a, rfl⟩
    let f := (Polynomial.degreeLTEquiv F k).symm a
    exact ⟨f.1, f.2, fun i ↦ (hsum_eq a i).symm⟩
  · rintro ⟨f, hf, hfx⟩
    refine ⟨Polynomial.degreeLTEquiv F k ⟨f, hf⟩, ?_⟩
    ext i
    rw [← hfx i, hsum_eq]
    simp

/-- `extGrsVandermonde α v k` is a generator matrix for `extGrsCode α v k`. -/
theorem isGeneratorMatrix_extGrsVandermonde (α : ι → Option F) (v : ι → Fˣ) (k : ℕ) :
    (extGrsCode α v k).IsGeneratorMatrix (extGrsVandermonde α v k) := by
  rw [LinearCode.isGeneratorMatrix_def, generatedBy_extGrsVandermonde]

/-- `extGrsVandermonde α 1 k` is a generator matrix for `extReedSolomonCode α k`. -/
theorem isGeneratorMatrix_extReedSolomonCode (α : ι → Option F) (k : ℕ) :
    (extReedSolomonCode α k).IsGeneratorMatrix (extGrsVandermonde α 1 k) :=
  isGeneratorMatrix_extGrsVandermonde α 1 k

/-- At degree bound `k = 0`, `extGrsCode α v 0` is `⊥`. -/
@[simp]
theorem extGrsCode_zero (α : ι → Option F) (v : ι → Fˣ) : extGrsCode α v 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨f, hf, hfx⟩ := mem_extGrsCode.mp hx
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
  have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by cases hdeg : f.degree <;> simp_all)
  ext i
  cases hαi : α i <;> simpa [hf0, hαi] using (hfx i).symm

/-- At degree bound `k = 0`, `extReedSolomonCode α 0` is `⊥`. -/
@[simp]
theorem extReedSolomonCode_zero (α : ι → Option F) : extReedSolomonCode α 0 = ⊥ := by
  rw [extReedSolomonCode_def, extGrsCode_zero]

private lemma exists_some_comp_of_forall_ne_none {α : ι → Option F}
    (hα : Function.Injective α) (hinf : ∀ i : ι, α i ≠ none) :
    ∃ α₀ : ι → F, Function.Injective α₀ ∧ α = Option.some ∘ α₀ := by
  refine ⟨fun i ↦ Option.getD (α i) 0, fun i j hij ↦ hα ?_, funext fun i ↦ ?_⟩
  · cases hai : α i <;> cases haj : α j <;> simp_all
  · cases hai : α i <;> simp_all

end Definitions

/-! ### Parameters, MDS optimality, nodal weights, and extended Lagrange duality -/

section ParametersAndDuality

variable {F ι : Type*} [Field F] [Fintype ι]

private lemma degree_lt_sub_one_of_coeff_eq_zero {f : F[X]} {k : ℕ}
    (hf : f ∈ Polynomial.degreeLT F k) (hcoeff : f.coeff (k - 1) = 0) :
    f.degree < ↑(k - 1) := by
  by_cases hf0 : f = 0
  · rw [hf0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hnat : f.natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
    have hne : f.natDegree ≠ k - 1 := fun h ↦ by
      rw [← h] at hcoeff
      exact Polynomial.leadingCoeff_ne_zero.mpr hf0 hcoeff
    have hlt : f.natDegree < k - 1 := by omega
    exact (Polynomial.natDegree_lt_iff_degree_lt hf0).mp hlt

private lemma injOn_optionGetD_erase [DecidableEq ι] {α : ι → Option F}
    (hα : Function.Injective α) {i₀ : ι} (hi₀ : α i₀ = none) :
    (∀ i ∈ Finset.univ.erase i₀, α i = some (Option.getD (α i) 0)) ∧
      Set.InjOn (fun i ↦ Option.getD (α i) 0) (Finset.univ.erase i₀) ∧
      (Finset.univ.erase i₀ : Finset ι).card = Fintype.card ι - 1 := by
  have hβ_eq : ∀ i ∈ Finset.univ.erase i₀, α i = some (Option.getD (α i) 0) := fun i hi ↦ by
    have hne : α i ≠ none := fun h ↦ (Finset.mem_erase.mp hi).1 (hα (h.trans hi₀.symm))
    cases hai : α i with
    | none => exact absurd hai hne
    | some a => simp
  have hβ_inj : Set.InjOn (fun i ↦ Option.getD (α i) 0) (Finset.univ.erase i₀) :=
    fun i hi j hj hij ↦ by
      dsimp only at hij
      exact hα (by rw [hβ_eq i hi, hβ_eq j hj, hij])
  exact ⟨hβ_eq, hβ_inj, by simp [Finset.card_erase_of_mem]⟩

/-- When `α : ι → Option F` is injective and `Fintype.card ι ≤ k`, Lagrange interpolation shows
that `extGrsCode α v k = ⊤`. -/
theorem extGrsCode_eq_top_of_card_le {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : Fintype.card ι ≤ k) : extGrsCode α v k = ⊤ := by
  classical
  by_cases hinf : ∃ i₀ : ι, α i₀ = none
  · obtain ⟨i₀, hi₀⟩ := hinf
    have hk1 : 1 ≤ k := Nat.le_trans (Finset.card_pos.mpr ⟨i₀, Finset.mem_univ i₀⟩) hk
    let s : Finset ι := Finset.univ.erase i₀
    let β : ι → F := fun i ↦ Option.getD (α i) 0
    obtain ⟨hβ_eq, hβ_inj, hs_card⟩ := injOn_optionGetD_erase hα hi₀
    refine top_unique fun x _ ↦ mem_extGrsCode.mpr ?_
    let c : F := (↑(v i₀)⁻¹ : F) * x i₀
    let p₁ : F[X] := Polynomial.C c * Polynomial.X ^ (k - 1)
    let r : ι → F := fun i ↦ (↑(v i)⁻¹ : F) * x i - p₁.eval (β i)
    let g : F[X] := Lagrange.interpolate s β r
    have hg_deg : g.degree < ↑(k - 1) := by
      refine (Lagrange.degree_interpolate_lt r hβ_inj).trans_le (Nat.cast_le.mpr ?_)
      omega
    have hp₁_deg : p₁.degree < ↑k := by
      refine (Polynomial.degree_C_mul_X_pow_le (k - 1) c).trans_lt (Nat.cast_lt.mpr ?_)
      omega
    refine ⟨g + p₁, Polynomial.mem_degreeLT.mpr ((Polynomial.degree_add_le g p₁).trans_lt
      (max_lt (hg_deg.trans (Nat.cast_lt.mpr (by omega))) hp₁_deg)), fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      have hg_coeff : g.coeff (k - 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hg_deg
      have hp₁_coeff : p₁.coeff (k - 1) = c := by simp [p₁]
      rw [hi₀, extPolyEval_none, Polynomial.coeff_add, hg_coeff, zero_add, hp₁_coeff]
      simp [c]
    · have his : i ∈ s := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hge : g.eval (β i) = r i := Lagrange.eval_interpolate_at_node r hβ_inj his
      rw [hβ_eq i his, extPolyEval_some, Polynomial.eval_add, hge]
      change (v i : F) * ((↑(v i)⁻¹ * x i - p₁.eval (β i)) + p₁.eval (β i)) = x i
      rw [sub_add_cancel, ← mul_assoc, Units.mul_inv, one_mul]
  · push Not at hinf
    obtain ⟨α₀, hα₀, hα_eq⟩ := exists_some_comp_of_forall_ne_none hα hinf
    rw [hα_eq, extGrsCode_some]
    exact grsCode_eq_top_of_card_le hα₀ v hk

/-- When `α : ι → Option F` is injective and `k ≤ Fintype.card ι`, `extGrsEvalLinearMap α v k`
is injective. -/
theorem injective_extGrsEvalLinearMap {α : ι → Option F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Function.Injective (extGrsEvalLinearMap α v k) := by
  classical
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  have hzero : ∀ i : ι, extPolyEval (α i) k f = 0 := fun i ↦
    (Units.mul_right_eq_zero (v i)).mp (congrFun h0 i)
  by_cases hinf : ∃ i₀ : ι, α i₀ = none
  · obtain ⟨i₀, hi₀⟩ := hinf
    have hcoeff : f.coeff (k - 1) = 0 := by
      have hz := hzero i₀
      rwa [hi₀, extPolyEval_none] at hz
    have hdeg_lt : f.degree < ↑(k - 1) := degree_lt_sub_one_of_coeff_eq_zero hf hcoeff
    let s : Finset ι := Finset.univ.erase i₀
    let β : ι → F := fun i ↦ Option.getD (α i) 0
    obtain ⟨hβ_eq, hβ_inj, hs_card⟩ := injOn_optionGetD_erase hα hi₀
    have hdeg_s : f.degree < ↑s.card :=
      hdeg_lt.trans_le (Nat.cast_le.mpr (by rw [hs_card]; omega))
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hβ_inj hdeg_s fun i hi ↦ ?_
    have hz := hzero i
    rwa [hβ_eq i hi, extPolyEval_some] at hz
  · push Not at hinf
    obtain ⟨α₀, hα₀, hα_eq⟩ := exists_some_comp_of_forall_ne_none hα hinf
    have hdeg : f.degree < ↑(Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]
      exact (Polynomial.mem_degreeLT.mp hf).trans_le (Nat.cast_le.mpr hk)
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα₀.injOn hdeg ?_
    intro i _
    have hz := hzero i
    rwa [hα_eq, Function.comp_apply, extPolyEval_some] at hz

/-- Bundled linear encoding equivalence `Polynomial.degreeLT F k ≃ₗ[F] extGrsCode α v k`. -/
def extGrsEncodingEquiv {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Polynomial.degreeLT F k ≃ₗ[F] extGrsCode α v k :=
  LinearEquiv.ofInjective (extGrsEvalLinearMap α v k) (injective_extGrsEvalLinearMap hα v hk)

/-- When `α` is injective and `k ≤ Fintype.card ι`, `extGrsCode α v k` has dimension `k`. -/
@[simp]
theorem finrank_extGrsCode {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Module.finrank F (extGrsCode α v k) = k := by
  rw [← (extGrsEncodingEquiv hα v hk).finrank_eq, (Polynomial.degreeLTEquiv F k).finrank_eq,
    Module.finrank_fin_fun]

/-- When `α` is injective and `k ≤ Fintype.card ι`, `extReedSolomonCode α k` has dimension `k`.
-/
@[simp]
theorem finrank_extReedSolomonCode {α : ι → Option F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Module.finrank F (extReedSolomonCode α k) = k := by
  rw [extReedSolomonCode_def, finrank_extGrsCode hα 1 hk]

/-- When `α` is injective and `k ≤ Fintype.card ι`, the rows of `extGrsVandermonde α v k` are
linearly independent. -/
theorem linearIndependent_row_extGrsVandermonde {α : ι → Option F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    LinearIndependent F (extGrsVandermonde α v k).row := by
  have hrk : (extGrsVandermonde α v k).rank = k := by
    rw [← Matrix.finrank_generatedBy, generatedBy_extGrsVandermonde, finrank_extGrsCode hα v hk]
  rw [Matrix.rank_eq_finrank_span_row] at hrk
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  exact hrk.symm

/-- For `1 ≤ k ≤ Fintype.card ι` and `α` injective, `extGrsCode α v k ≠ ⊥`. -/
theorem extGrsCode_ne_bot {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    extGrsCode α v k ≠ ⊥ := by
  intro h
  have hdim := finrank_extGrsCode hα v hk
  rw [h, finrank_bot] at hdim
  omega

/-- Every nonzero polynomial `f ∈ Polynomial.degreeLT F k` (`1 ≤ k ≤ Fintype.card ι`) evaluates
under `extGrsEvalLinearMap α v k` to a codeword of Hamming weight at least
`Fintype.card ι - k + 1`. -/
theorem card_sub_add_one_le_hammingNorm_extGrsEvalLinearMap [DecidableEq F]
    {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (_hk : k ≤ Fintype.card ι)
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    Fintype.card ι - k + 1 ≤ hammingNorm (extGrsEvalLinearMap α v k f) := by
  classical
  have hf_val : f.1 ≠ 0 := Subtype.coe_injective.ne hf0
  have hdeg : f.1.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_val).mpr (Polynomial.mem_degreeLT.mp f.2)
  let Z : Finset ι := Finset.univ.filter fun i ↦ extGrsEvalLinearMap α v k f i = 0
  let β : ι → F := fun i ↦ Option.getD (α i) 0
  have hZ_fin_sub : ∀ s : Finset ι, (∀ i ∈ s, α i ≠ none) → ∀ i ∈ s, i ∈ Z →
      β i ∈ f.1.roots.toFinset := fun s hs i his hiZ ↦ by
    have hnone := hs i his
    cases hai : α i with
    | none => exact absurd hai hnone
    | some a =>
      have hev : extGrsEvalLinearMap α v k f i = 0 := (Finset.mem_filter.mp hiZ).2
      rw [extGrsEvalLinearMap_apply, hai, extPolyEval_some, Units.mul_right_eq_zero] at hev
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_val, Polynomial.IsRoot.def]
      simpa [β, hai] using hev
  have hZ_card : Z.card ≤ k - 1 := by
    by_cases hinfZ : ∃ i₀ ∈ Z, α i₀ = none
    · obtain ⟨i₀, hi₀Z, hi₀⟩ := hinfZ
      have hc0 : f.1.coeff (k - 1) = 0 := by
        have hev := (Finset.mem_filter.mp hi₀Z).2
        simpa [hi₀] using hev
      have hdeg' : f.1.natDegree < k - 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt hf_val).mpr
          (degree_lt_sub_one_of_coeff_eq_zero f.2 hc0)
      let Z' := Z.erase i₀
      have hZ'_none : ∀ i ∈ Z', α i ≠ none := fun i hi h ↦
        (Finset.mem_erase.mp hi).1 (hα (h.trans hi₀.symm))
      have hβ_inj : Set.InjOn β Z' := fun i hi j hj hij ↦ by
        apply hα
        cases hai : α i with
        | none => exact absurd hai (hZ'_none i hi)
        | some a =>
          cases haj : α j with
          | none => exact absurd haj (hZ'_none j hj)
          | some b =>
            have hab : a = b := by simpa [β, hai, haj] using hij
            rw [hab]
      have hZ'_img : Finset.image β Z' ⊆ f.1.roots.toFinset := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact hZ_fin_sub Z' hZ'_none i hi (Finset.erase_subset i₀ Z hi)
      have hZ'_card : Z'.card ≤ k - 2 := by
        calc Z'.card = (Finset.image β Z').card := (Finset.card_image_of_injOn hβ_inj).symm
          _ ≤ f.1.roots.toFinset.card := Finset.card_le_card hZ'_img
          _ ≤ Multiset.card f.1.roots := Multiset.toFinset_card_le _
          _ ≤ f.1.natDegree := Polynomial.card_roots' f.1
          _ ≤ k - 2 := by omega
      have hZe : Z.card = Z'.card + 1 := (Finset.card_erase_add_one hi₀Z).symm
      omega
    · push Not at hinfZ
      have hZ_none : ∀ i ∈ Z, α i ≠ none := hinfZ
      have hβ_inj : Set.InjOn β Z := fun i hi j hj hij ↦ by
        apply hα
        cases hai : α i with
        | none => exact absurd hai (hZ_none i hi)
        | some a =>
          cases haj : α j with
          | none => exact absurd haj (hZ_none j hj)
          | some b =>
            have hab : a = b := by simpa [β, hai, haj] using hij
            rw [hab]
      have hZ_img : Finset.image β Z ⊆ f.1.roots.toFinset := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact hZ_fin_sub Z hZ_none i hi hi
      calc Z.card = (Finset.image β Z).card := (Finset.card_image_of_injOn hβ_inj).symm
        _ ≤ f.1.roots.toFinset.card := Finset.card_le_card hZ_img
        _ ≤ Multiset.card f.1.roots := Multiset.toFinset_card_le _
        _ ≤ f.1.natDegree := Polynomial.card_roots' f.1
        _ ≤ k - 1 := by omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ extGrsEvalLinearMap α v k f i = 0)
  rw [Finset.card_univ] at hpart
  have hwt : hammingNorm (extGrsEvalLinearMap α v k f) =
      (Finset.univ.filter fun i ↦ ¬ extGrsEvalLinearMap α v k f i = 0).card := (rfl)
  rw [← hwt] at hpart
  change Z.card + hammingNorm (extGrsEvalLinearMap α v k f) = Fintype.card ι at hpart
  omega

/-- When `1 ≤ k ≤ Fintype.card ι` and `α` is injective, `extGrsCode α v k` has exact minimum
Hamming distance `Fintype.card ι - k + 1`. -/
@[simp]
theorem hammingMinDist_extGrsCode [DecidableEq F]
    {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    (extGrsCode α v k : Set (ι → F)).hammingMinDist = Fintype.card ι - k + 1 := by
  have hne : extGrsCode α v k ≠ ⊥ := extGrsCode_ne_bot hα v hk1 hk
  have hub := finrank_add_hammingMinDist_le_card_add_one hne
  rw [finrank_extGrsCode hα v hk] at hub
  apply le_antisymm (by omega)
  have hne_add : (extGrsCode α v k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb :
      Fintype.card ι - k + 1 ≤
        ((extGrsCode α v k).toAddSubgroup : Set (ι → F)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup, extGrsCode_def, LinearMap.mem_range] at hx
    obtain ⟨f, rfl⟩ := hx
    have hf0 : f ≠ 0 := fun h ↦ hx0 (by simp [h])
    exact card_sub_add_one_le_hammingNorm_extGrsEvalLinearMap hα v hk1 hk hf0
  simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- **Extended GRS codes are MDS**: when `1 ≤ k ≤ Fintype.card ι` and `α` is injective,
`extGrsCode α v k` is Maximum Distance Separable. -/
theorem isMDS_extGrsCode [DecidableEq F]
    {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsMDS (extGrsCode α v k) := by
  have hne : extGrsCode α v k ≠ ⊥ := extGrsCode_ne_bot hα v hk1 hk
  rw [isMDS_iff_of_ne_bot hne, finrank_extGrsCode hα v hk, hammingMinDist_extGrsCode hα v hk1 hk]
  omega

/-- Minimum Hamming distance of `extReedSolomonCode α k`. -/
@[simp]
theorem hammingMinDist_extReedSolomonCode [DecidableEq F]
    {α : ι → Option F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    (extReedSolomonCode α k : Set (ι → F)).hammingMinDist = Fintype.card ι - k + 1 := by
  rw [extReedSolomonCode_def, hammingMinDist_extGrsCode hα 1 hk1 hk]

/-- **Extended Reed–Solomon codes are MDS**. -/
theorem isMDS_extReedSolomonCode [DecidableEq F]
    {α : ι → Option F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsMDS (extReedSolomonCode α k) := by
  rw [extReedSolomonCode_def]
  exact isMDS_extGrsCode hα 1 hk1 hk

/-- The **extended barycentric nodal weight unit**: `-1` at `α i = none` (`∞`), and
`∏_{j ≠ i, α j ≠ ∞} (α i - α j)⁻¹` at finite coordinates. -/
def extGrsNodalUnit {α : ι → Option F} (hα : Function.Injective α) (i : ι) : Fˣ :=
  let _ := Classical.decEq ι
  match h : α i with
  | none => -1
  | some a =>
    Units.mk0
      (∏ j ∈ (Finset.univ.erase i).filter (fun m ↦ (α m).isSome),
        (a - Option.getD (α j) 0)⁻¹)
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
        have hsome : (α j).isSome = true := (Finset.mem_filter.mp hj).2
        cases haj : α j with
        | none => simp [haj] at hsome
        | some b =>
          have hab : a ≠ b := fun heq ↦ hji (hα (haj.trans (heq ▸ h.symm)))
          simpa [haj] using inv_ne_zero (sub_ne_zero.mpr hab))

/-- At `α i = none`, `extGrsNodalUnit hα i = -1`. -/
@[simp]
theorem extGrsNodalUnit_of_eq_none {α : ι → Option F} (hα : Function.Injective α)
    {i : ι} (hi : α i = none) : extGrsNodalUnit hα i = -1 := by
  dsimp [extGrsNodalUnit]
  split <;> simp_all

/-- At `α i = some a`, `(extGrsNodalUnit hα i : F)` equals the affine nodal weight over all other
finite coordinates. -/
theorem coe_extGrsNodalUnit_of_eq_some [DecidableEq ι] {α : ι → Option F}
    (hα : Function.Injective α) {i : ι} {a : F} (hi : α i = some a) :
    (extGrsNodalUnit hα i : F) =
      ∏ j ∈ (Finset.univ.erase i).filter (fun m ↦ (α m).isSome),
        (a - Option.getD (α j) 0)⁻¹ := by
  simp only [extGrsNodalUnit]
  split
  · simp_all
  · next a' h =>
    obtain rfl : a' = a := Option.some.inj (h.symm.trans hi)
    simpa [Units.val_mk0] using Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl

/-- The **extended dual column multiplier** `v_i⁻¹ * w_i(α) ∈ Fˣ`. -/
def extGrsDualMultiplier {α : ι → Option F} (hα : Function.Injective α)
    (v : ι → Fˣ) (i : ι) : Fˣ :=
  (v i)⁻¹ * extGrsNodalUnit hα i

/-- Defining product formula for `extGrsDualMultiplier`. -/
theorem extGrsDualMultiplier_def {α : ι → Option F} (hα : Function.Injective α)
    (v : ι → Fˣ) (i : ι) :
    extGrsDualMultiplier hα v i = (v i)⁻¹ * extGrsNodalUnit hα i := (rfl)

/-- Coercing `extGrsDualMultiplier hα v i` to `F`. -/
@[simp, grind =]
theorem coe_extGrsDualMultiplier {α : ι → Option F} (hα : Function.Injective α)
    (v : ι → Fˣ) (i : ι) :
    (extGrsDualMultiplier hα v i : F) = (↑(v i)⁻¹ : F) * (extGrsNodalUnit hα i : F) := (rfl)

private lemma coeff_mul_add_top {f g : F[X]} {a b : ℕ}
    (hf : f ∈ Polynomial.degreeLT F (a + 1)) (hg : g ∈ Polynomial.degreeLT F (b + 1)) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  rw [Polynomial.coeff_mul]
  refine (Finset.sum_eq_single (a, b) ?_ ?_).trans (by rfl)
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    have hcoeff0 : f.coeff p = 0 ∨ g.coeff q = 0 := by
      rcases lt_trichotomy p a with hlt | heq | hgt
      · right
        have hqb : b < q := by omega
        by_cases hg0 : g = 0
        · simp [hg0]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (by have := (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr
                  (Polynomial.mem_degreeLT.mp hg); omega)
      · subst heq
        have hqb : q = b := by omega
        exact absurd (by ext <;> simp [hqb]) hne
      · left
        by_cases hf0 : f = 0
        · simp [hf0]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (by have := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr
                  (Polynomial.mem_degreeLT.mp hf); omega)
    rcases hcoeff0 with h | h <;> simp [h]
  · intro hab
    exfalso
    exact hab (Finset.mem_antidiagonal.mpr rfl)

/-- **Explicit Euclidean dual of an extended Generalized Reed–Solomon code**: for every
`k ≤ Fintype.card ι` (including lengths `|F| + 1`), `(extGrsCode α v k).euclideanDual =
extGrsCode α (extGrsDualMultiplier hα v) (Fintype.card ι - k)`. -/
@[simp]
theorem euclideanDual_extGrsCode {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Submodule.euclideanDual (extGrsCode α v k) =
      extGrsCode α (extGrsDualMultiplier hα v) (Fintype.card ι - k) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    rw [extGrsCode_zero, Submodule.euclideanDual_bot_eq_top, Nat.sub_zero,
      extGrsCode_eq_top_of_card_le hα _ le_rfl]
  · by_cases hkn : k = Fintype.card ι
    · subst hkn
      rw [extGrsCode_eq_top_of_card_le hα v le_rfl, Submodule.euclideanDual_top_eq_bot,
        Nat.sub_self, extGrsCode_zero]
    · by_cases hinf : ∃ i₀ : ι, α i₀ = none
      · obtain ⟨i₀, hi₀⟩ := hinf
        have hk1 : 1 ≤ k := by omega
        have hnk1 : 1 ≤ Fintype.card ι - k := by omega
        have hle : extGrsCode α (extGrsDualMultiplier hα v) (Fintype.card ι - k) ≤
            Submodule.euclideanDual (extGrsCode α v k) := by
          intro y hy
          rw [Submodule.mem_euclideanDual]
          intro x hx
          obtain ⟨f, hf, hfx⟩ := mem_extGrsCode.mp hx
          obtain ⟨g, hg, hgy⟩ := mem_extGrsCode.mp hy
          let s : Finset ι := Finset.univ.erase i₀
          let β : ι → F := fun i ↦ Option.getD (α i) 0
          obtain ⟨hβ_eq, hβ_inj, hs_card⟩ := injOn_optionGetD_erase hα hi₀
          have hfilter_eq : ∀ i ∈ s,
              (Finset.univ.erase i).filter (fun m ↦ (α m).isSome) = s.erase i := fun i _ ↦ by
            ext m
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, s]
            constructor
            · rintro ⟨hmi, hmsome⟩
              exact ⟨hmi, fun hm0 ↦ by simp [hm0, hi₀] at hmsome⟩
            · rintro ⟨hmi, hm0⟩
              refine ⟨hmi, ?_⟩
              cases ham : α m with
              | none => exact absurd (hα (ham.trans hi₀.symm)) hm0
              | some _ => rfl
          have hdot_split : x ⬝ᵥ y = -(f.coeff (k - 1) * g.coeff (Fintype.card ι - k - 1)) +
              ∑ i ∈ s, (extGrsNodalUnit hα i : F) * (f * g).eval (β i) := by
            rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            congr 1
            · rw [← hfx i₀, ← hgy i₀, hi₀, extPolyEval_none, extPolyEval_none,
                coe_extGrsDualMultiplier, extGrsNodalUnit_of_eq_none hα hi₀]
              have hv : (v i₀ : F) * (↑(v i₀)⁻¹ : F) = 1 := Units.mul_inv (v i₀)
              simp only [Units.val_neg, Units.val_one]
              calc ((v i₀ : F) * f.coeff (k - 1)) * (((↑(v i₀)⁻¹ : F) * -1) *
                    g.coeff (Fintype.card ι - k - 1))
                  = -(((v i₀ : F) * (↑(v i₀)⁻¹ : F)) *
                      (f.coeff (k - 1) * g.coeff (Fintype.card ι - k - 1))) := by ring
                _ = -(f.coeff (k - 1) * g.coeff (Fintype.card ι - k - 1)) := by rw [hv, one_mul]
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [← hfx i, ← hgy i, hβ_eq i hi, extPolyEval_some, extPolyEval_some,
                coe_extGrsDualMultiplier, Polynomial.eval_mul]
              have hv : (v i : F) * (↑(v i)⁻¹ : F) = 1 := Units.mul_inv (v i)
              calc ((v i : F) * f.eval (β i)) *
                    (((↑(v i)⁻¹ : F) * (extGrsNodalUnit hα i : F)) * g.eval (β i))
                  = ((v i : F) * (↑(v i)⁻¹ : F)) *
                      ((extGrsNodalUnit hα i : F) * (f.eval (β i) * g.eval (β i))) := by ring
                _ = (extGrsNodalUnit hα i : F) * (f.eval (β i) * g.eval (β i)) := by
                    rw [hv, one_mul]
          have hfg_deg : (f * g).degree < ↑s.card := by
            by_cases hfg0 : f * g = 0
            · rw [hfg0, Polynomial.degree_zero]
              exact WithBot.bot_lt_coe _
            · have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg0
              have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg0
              have hdf : f.natDegree < k :=
                (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
              have hdg : g.natDegree < Fintype.card ι - k :=
                (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
              rw [Polynomial.degree_eq_natDegree hfg0, Polynomial.natDegree_mul hf0 hg0, hs_card]
              exact Nat.cast_lt.mpr (by omega)
          have hlag := Lagrange.coeff_eq_sum (s := s) hβ_inj hfg_deg
          have hsum_eq : ∑ i ∈ s, (extGrsNodalUnit hα i : F) * (f * g).eval (β i) =
              (f * g).coeff (s.card - 1) := by
            rw [hlag]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [coe_extGrsNodalUnit_of_eq_some hα (hβ_eq i hi), hfilter_eq i hi, div_eq_mul_inv,
              mul_comm, Finset.prod_inv_distrib]
          have hcoeff_eq : (f * g).coeff (s.card - 1) =
              f.coeff (k - 1) * g.coeff (Fintype.card ι - k - 1) := by
            have hkm : (k - 1) + (Fintype.card ι - k - 1) = s.card - 1 := by
              rw [hs_card]; omega
            rw [← hkm]
            exact coeff_mul_add_top (a := k - 1) (b := Fintype.card ι - k - 1)
              (by simpa [Nat.sub_add_cancel hk1] using hf)
              (by simpa [Nat.sub_add_cancel hnk1] using hg)
          rw [hdot_split, hsum_eq, hcoeff_eq, neg_add_cancel]
        refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
        have hdim := Submodule.finrank_add_finrank_euclideanDual (extGrsCode α v k)
        rw [finrank_extGrsCode hα v hk] at hdim
        rw [finrank_extGrsCode hα _ (Nat.sub_le _ _)]
        omega
      · push Not at hinf
        obtain ⟨α₀, hα₀, hα_eq⟩ := exists_some_comp_of_forall_ne_none hα hinf
        have hnodal : extGrsNodalUnit hα = grsNodalUnit hα₀ := by
          ext1 i
          apply Units.ext
          have hai : α i = some (α₀ i) := by rw [hα_eq, Function.comp_apply]
          rw [coe_extGrsNodalUnit_of_eq_some hα hai, coe_grsNodalUnit hα₀ i]
          have hfilt : (Finset.univ.erase i).filter (fun m ↦ (α m).isSome) =
              Finset.univ.erase i := by
            ext m
            simp [hα_eq]
          rw [hfilt]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [hα_eq]
        have hmult : extGrsDualMultiplier hα v = grsDualMultiplier hα₀ v := by
          ext i
          simp [extGrsDualMultiplier_def, grsDualMultiplier_def, hnodal]
        calc Submodule.euclideanDual (extGrsCode α v k)
            = Submodule.euclideanDual (grsCode α₀ v k) := by rw [hα_eq, extGrsCode_some]
          _ = grsCode α₀ (grsDualMultiplier hα₀ v) (Fintype.card ι - k) :=
              euclideanDual_grsCode hα₀ v hk
          _ = extGrsCode α (extGrsDualMultiplier hα v) (Fintype.card ι - k) := by
              rw [← hmult]
              exact ((congrArg (fun α' ↦ extGrsCode α' (extGrsDualMultiplier hα v)
                (Fintype.card ι - k)) hα_eq).trans (extGrsCode_some _ _ _)).symm

end ParametersAndDuality

/-! ### Möbius transformation and GRS / non-Reed–Solomon code predicates -/

section MobiusAndClassification

variable {F ι : Type*} [Field F]

/-- The affine Möbius coordinate map `α'(i) := (α i - β)⁻¹` (`none ↦ 0`) relative to a base point
`β : F`. -/
def extGrsMobiusCoord (α : ι → Option F) (β : F) (i : ι) : F :=
  Option.elim (α i) 0 (fun a ↦ (a - β)⁻¹)

/-- When `some β ∉ Set.range α` and `α` is injective, `extGrsMobiusCoord α β` is injective. -/
theorem injective_extGrsMobiusCoord {α : ι → Option F} (hα : Function.Injective α) {β : F}
    (hβ : some β ∉ Set.range α) : Function.Injective (extGrsMobiusCoord α β) := by
  intro i j hij
  cases hai : α i with
  | none =>
    cases haj : α j with
    | none => exact hα (hai.trans haj.symm)
    | some b =>
      have h0 : 0 = (b - β)⁻¹ := by simpa [extGrsMobiusCoord, hai, haj] using hij
      have hsub : b - β = 0 := inv_eq_zero.mp h0.symm
      have hb : b = β := sub_eq_zero.mp hsub
      exact absurd ⟨j, haj.trans (congrArg Option.some hb)⟩ hβ
  | some a =>
    cases haj : α j with
    | none =>
      have h0 : (a - β)⁻¹ = 0 := by simpa [extGrsMobiusCoord, hai, haj] using hij
      have hsub : a - β = 0 := inv_eq_zero.mp h0
      have ha : a = β := sub_eq_zero.mp hsub
      exact absurd ⟨i, hai.trans (congrArg Option.some ha)⟩ hβ
    | some b =>
      have hinv : (a - β)⁻¹ = (b - β)⁻¹ := by simpa [extGrsMobiusCoord, hai, haj] using hij
      have hab : a = b := sub_left_inj.mp (inv_injective hinv)
      exact hα (hai.trans (congrArg Option.some hab) |>.trans haj.symm)

/-- Möbius column multiplier unit `v_i` at `∞` (`none`) and `v_i * (a - β)^{k - 1}` at
`α i = some a`. -/
def extGrsMobiusUnit {α : ι → Option F} {β : F} (hβ : some β ∉ Set.range α)
    (v : ι → Fˣ) (k : ℕ) (i : ι) : Fˣ :=
  match h : α i with
  | none => v i
  | some a =>
    v i * Units.mk0 ((a - β) ^ (k - 1))
      (pow_ne_zero _ (sub_ne_zero.mpr fun hab ↦ hβ ⟨i, h.trans (congrArg some hab)⟩))

/-- At `α i = none`, `extGrsMobiusUnit hβ v k i = v i`. -/
@[simp]
theorem extGrsMobiusUnit_of_eq_none {α : ι → Option F} {β : F} (hβ : some β ∉ Set.range α)
    (v : ι → Fˣ) (k : ℕ) {i : ι} (hi : α i = none) :
    extGrsMobiusUnit hβ v k i = v i := by
  dsimp [extGrsMobiusUnit]
  split <;> simp_all

/-- At `α i = some a`, `(extGrsMobiusUnit hβ v k i : F)` equals `(v i : F) * (a - β) ^ (k - 1)`. -/
@[simp]
theorem coe_extGrsMobiusUnit_of_eq_some {α : ι → Option F} {β : F} (hβ : some β ∉ Set.range α)
    (v : ι → Fˣ) (k : ℕ) {i : ι} {a : F} (hi : α i = some a) :
    (extGrsMobiusUnit hβ v k i : F) = (v i : F) * (a - β) ^ (k - 1) := by
  dsimp [extGrsMobiusUnit]
  split
  · simp_all
  · next a' h => obtain rfl : a' = a := Option.some.inj (h.symm.trans hi); rfl

private noncomputable def polyRecip (m : ℕ) (f : F[X]) : F[X] :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (f.coeff (m - j)) * Polynomial.X ^ j

private lemma degree_polyRecip_lt (m : ℕ) (f : F[X]) :
    (polyRecip m f).degree < ↑(m + 1) := by
  rw [polyRecip, Polynomial.mem_degreeLT.symm]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [Polynomial.mem_degreeLT]
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (by omega))

private lemma coeff_polyRecip_of_le {m j : ℕ} (hj : j ≤ m) (f : F[X]) :
    (polyRecip m f).coeff j = f.coeff (m - j) := by
  rw [polyRecip, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    simp [hbj.symm]
  · intro hjmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjmem

private lemma eval_zero_polyRecip (m : ℕ) (f : F[X]) :
    (polyRecip m f).eval 0 = f.coeff m := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_polyRecip_of_le (Nat.zero_le m) f, Nat.sub_zero]

private lemma mul_pow_eval_inv_polyRecip {m : ℕ} (f : F[X]) (hf : f ∈ Polynomial.degreeLT F (m + 1))
    {z : F} (hz : z ≠ 0) :
    z ^ m * (polyRecip m f).eval z⁻¹ = f.eval z := by
  have hnd : f.natDegree < m + 1 := by
    by_cases hf0 : f = 0
    · simp [hf0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
  have hsum : f.eval z = ∑ j ∈ Finset.range (m + 1), f.coeff j * z ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' f hnd]
    simp [Polynomial.eval_finsetSum]
  have hev : (polyRecip m f).eval z⁻¹ =
      ∑ j ∈ Finset.range (m + 1), f.coeff (m - j) * (z⁻¹) ^ j := by
    simp [polyRecip, Polynomial.eval_finsetSum]
  rw [hev, Finset.mul_sum, hsum, ← Finset.sum_range_reflect (fun j ↦ f.coeff j * z ^ j) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hadd : (m - j) + j = m := Nat.sub_add_cancel hjle
  have hexp : z ^ m * (z⁻¹) ^ j = z ^ (m - j) := by
    conv_lhs => rw [← hadd, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  rw [mul_left_comm, hexp]

private lemma coeff_comp_X_add_C_top {f : F[X]} {m : ℕ}
    (hf : f ∈ Polynomial.degreeLT F (m + 1)) (β : F) :
    (f.comp (Polynomial.X + Polynomial.C β)).coeff m = f.coeff m := by
  have hnd : f.natDegree < m + 1 := by
    by_cases hf0 : f = 0
    · simp [hf0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
  have hf_sum : f = ∑ j ∈ Finset.range (m + 1), Polynomial.C (f.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' f hnd
  conv_lhs => rw [hf_sum]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ((Polynomial.C (f.coeff j) * Polynomial.X ^ j).comp
        (Polynomial.X + Polynomial.C β)).coeff m = if j = m then f.coeff m else 0 := by
    intro j hj
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    by_cases hjm : j = m
    · subst hjm
      simp only [↓reduceIte, Polynomial.coeff_C_mul]
      have hlc : ((Polynomial.X + Polynomial.C β : F[X]) ^ j).coeff j = 1 := by
        have hnat : ((Polynomial.X + Polynomial.C β : F[X]) ^ j).natDegree = j := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        nth_rw 2 [← hnat]
        exact ((Polynomial.monic_X_add_C β).pow j).leadingCoeff
      rw [hlc, mul_one]
    · simp only [hjm, ↓reduceIte]
      have hlt : j < m := lt_of_le_of_ne hjle hjm
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hdeg : (Polynomial.C (f.coeff j) * (Polynomial.X + Polynomial.C β) ^ j).natDegree ≤ j :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one])
      omega
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma comp_X_add_C_mem_degreeLT {f : F[X]} {n : ℕ}
    (hf : f ∈ Polynomial.degreeLT F n) (β : F) :
    f.comp (Polynomial.X + Polynomial.C β) ∈ Polynomial.degreeLT F n := by
  rw [Polynomial.mem_degreeLT] at hf ⊢
  by_cases hn : n = 0
  · subst hn
    have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by cases hdeg : f.degree <;> simp_all)
    simp [hf0]
  · rw [Polynomial.degree_comp, Polynomial.degree_X_add_C, mul_one]
    · exact hf
    · rw [Polynomial.degree_X_add_C]; exact zero_lt_one

private lemma polyRecip_polyRecip {m : ℕ} {f : F[X]} (hf : f ∈ Polynomial.degreeLT F (m + 1)) :
    polyRecip m (polyRecip m f) = f := by
  ext j
  by_cases hj : j ≤ m
  · rw [coeff_polyRecip_of_le hj, coeff_polyRecip_of_le (Nat.sub_le m j),
      Nat.sub_sub_self hj]
  · have hdeg1 : (polyRecip m (polyRecip m f)).degree < ↑(m + 1) :=
      degree_polyRecip_lt m _
    have h1 : (polyRecip m (polyRecip m f)).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (hdeg1.trans_le (Nat.cast_le.mpr (by omega)))
    have h2 : f.coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hf).trans_le (Nat.cast_le.mpr (by omega)))
    rw [h1, h2]

/-- **Möbius invariance of extended GRS codes**: if `some β ∉ Set.range α`, then applying the
affine Möbius map `α'(i) = (α i - β)⁻¹` (`none ↦ 0`) identifies `extGrsCode α v k` with the
affine Generalized Reed–Solomon code `grsCode (extGrsMobiusCoord α β) (extGrsMobiusUnit hβ v k) k`.
-/
theorem extGrsCode_eq_grsCode_mobius {α : ι → Option F} {v : ι → Fˣ} {β : F}
    (hβ : some β ∉ Set.range α) (k : ℕ) :
    extGrsCode α v k = grsCode (extGrsMobiusCoord α β) (extGrsMobiusUnit hβ v k) k := by
  cases k with
  | zero =>
    rw [extGrsCode_zero, grsCode_zero]
  | succ m =>
    ext x
    rw [mem_extGrsCode, mem_grsCode]
    constructor
    · rintro ⟨f, hf, hfx⟩
      let g₁ : F[X] := f.comp (Polynomial.X + Polynomial.C β)
      have hg₁ : g₁ ∈ Polynomial.degreeLT F (m + 1) := comp_X_add_C_mem_degreeLT hf β
      refine ⟨polyRecip m g₁, Polynomial.mem_degreeLT.mpr (degree_polyRecip_lt m g₁),
        fun i ↦ ?_⟩
      cases hai : α i with
      | none =>
        have htop := coeff_comp_X_add_C_top hf β
        have hcoord : extGrsMobiusCoord α β i = 0 := by simp [extGrsMobiusCoord, hai]
        have hunit : (extGrsMobiusUnit hβ v (m + 1) i : F) = (v i : F) := by
          rw [extGrsMobiusUnit_of_eq_none hβ v (m + 1) hai]
        rw [hcoord, hunit, eval_zero_polyRecip]
        simpa [hai, extPolyEval_none, g₁, htop] using hfx i
      | some a =>
        have hab : a - β ≠ 0 := sub_ne_zero.mpr fun h ↦ hβ ⟨i, hai.trans (congrArg some h)⟩
        have hcoord : extGrsMobiusCoord α β i = (a - β)⁻¹ := by
          simp [extGrsMobiusCoord, hai]
        have hunit : (extGrsMobiusUnit hβ v (m + 1) i : F) = (v i : F) * (a - β) ^ m := by
          simpa using coe_extGrsMobiusUnit_of_eq_some hβ v (m + 1) hai
        rw [hcoord, hunit, mul_assoc, mul_pow_eval_inv_polyRecip g₁ hg₁ hab]
        have hev : g₁.eval (a - β) = f.eval a := by simp [g₁, Polynomial.eval_comp]
        rw [hev]
        simpa [hai, extPolyEval_some] using hfx i
    · rintro ⟨h, hh, hhx⟩
      let g₁ : F[X] := polyRecip m h
      let f : F[X] := g₁.comp (Polynomial.X - Polynomial.C β)
      have hg₁ : g₁ ∈ Polynomial.degreeLT F (m + 1) :=
        Polynomial.mem_degreeLT.mpr (degree_polyRecip_lt m h)
      have hf : f ∈ Polynomial.degreeLT F (m + 1) := by
        simpa [f, sub_eq_add_neg, Polynomial.C_neg] using comp_X_add_C_mem_degreeLT hg₁ (-β)
      refine ⟨f, hf, fun i ↦ ?_⟩
      cases hai : α i with
      | none =>
        have htop : f.coeff m = (f.comp (Polynomial.X + Polynomial.C β)).coeff m :=
          (coeff_comp_X_add_C_top hf β).symm
        have hcomp : f.comp (Polynomial.X + Polynomial.C β) = g₁ := by
          dsimp only [f]
          rw [Polynomial.comp_assoc]
          simp
        have hcoeff : f.coeff m = h.eval 0 := by
          rw [htop, hcomp]
          dsimp only [g₁]
          rw [coeff_polyRecip_of_le le_rfl h, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
        have hcoord : extGrsMobiusCoord α β i = 0 := by simp [extGrsMobiusCoord, hai]
        have hunit : (extGrsMobiusUnit hβ v (m + 1) i : F) = (v i : F) := by
          rw [extGrsMobiusUnit_of_eq_none hβ v (m + 1) hai]
        rw [extPolyEval_none, Nat.add_sub_cancel, hcoeff]
        simpa [hcoord, hunit] using hhx i
      | some a =>
        have hab : a - β ≠ 0 := sub_ne_zero.mpr fun h' ↦ hβ ⟨i, hai.trans (congrArg some h')⟩
        have hev : f.eval a = g₁.eval (a - β) := by simp [f, Polynomial.eval_comp]
        have hcoord : extGrsMobiusCoord α β i = (a - β)⁻¹ := by
          simp [extGrsMobiusCoord, hai]
        have hunit : (extGrsMobiusUnit hβ v (m + 1) i : F) = (v i : F) * (a - β) ^ m := by
          simpa using coe_extGrsMobiusUnit_of_eq_some hβ v (m + 1) hai
        have hev_h : (a - β) ^ m * h.eval (a - β)⁻¹ = g₁.eval (a - β) := by
          dsimp only [g₁]
          conv_lhs => rw [← polyRecip_polyRecip hh]
          exact mul_pow_eval_inv_polyRecip (polyRecip m h) hg₁ hab
        rw [extPolyEval_some, hev, ← hev_h]
        have hcalc : (v i : F) * ((a - β) ^ m * h.eval (a - β)⁻¹) =
            (extGrsMobiusUnit hβ v (m + 1) i : F) * h.eval (extGrsMobiusCoord α β i) := by
          rw [hcoord, hunit, mul_assoc]
        rw [hcalc]
        exact hhx i

/-- Over a finite field, any extended GRS code of length `Fintype.card ι ≤ Fintype.card F` agrees
with an affine `grsCode α₀ u k` with injective `α₀ : ι → F`. -/
theorem exists_grsCode_eq_extGrsCode_of_card_le [Fintype ι] [Fintype F]
    {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ) (k : ℕ)
    (hcard : Fintype.card ι ≤ Fintype.card F) :
    ∃ (α₀ : ι → F) (u : ι → Fˣ), Function.Injective α₀ ∧ extGrsCode α v k = grsCode α₀ u k := by
  classical
  by_cases hinf : ∃ i₀ : ι, α i₀ = none
  · obtain ⟨i₀, hi₀⟩ := hinf
    let s : Finset F := (Finset.univ.erase i₀).image fun i ↦ Option.getD (α i) 0
    have hs_card : s.card < (Finset.univ : Finset F).card := by
      have hle : s.card ≤ (Finset.univ.erase i₀ : Finset ι).card := Finset.card_image_le
      have hlt : (Finset.univ.erase i₀ : Finset ι).card < Fintype.card ι := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
        have hpos := Fintype.card_pos_iff.mpr ⟨i₀⟩
        omega
      rw [Finset.card_univ]
      omega
    obtain ⟨β, -, hβs⟩ := Finset.exists_mem_notMem_of_card_lt_card hs_card
    have hβ : some β ∉ Set.range α := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i = i₀
      · subst hi0; simp [hi₀] at hi
      · apply hβs
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩, by simp [hi]⟩
    exact ⟨extGrsMobiusCoord α β, extGrsMobiusUnit hβ v k,
      injective_extGrsMobiusCoord hα hβ, extGrsCode_eq_grsCode_mobius hβ k⟩
  · push Not at hinf
    obtain ⟨α₀, hα₀, hα_eq⟩ := exists_some_comp_of_forall_ne_none hα hinf
    exact ⟨α₀, v, hα₀, by rw [hα_eq, extGrsCode_some]⟩

/-- A linear code `C : LinearCode F ι` is a **Generalized Reed–Solomon (GRS) code** when it equals
`extGrsCode α v k` for some injective evaluation locus `α : ι → Option F`, column multipliers
`v : ι → Fˣ`, and `1 ≤ k ≤ Fintype.card ι`. -/
def IsGeneralizedReedSolomonCode [Fintype ι] (C : LinearCode F ι) : Prop :=
  ∃ (α : ι → Option F) (v : ι → Fˣ) (k : ℕ),
    Function.Injective α ∧ 1 ≤ k ∧ k ≤ Fintype.card ι ∧ C = extGrsCode α v k

/-- Unfolded characterization of `CodingTheory.IsGeneralizedReedSolomonCode`. -/
theorem isGeneralizedReedSolomonCode_def [Fintype ι] (C : LinearCode F ι) :
    IsGeneralizedReedSolomonCode C ↔
      ∃ (α : ι → Option F) (v : ι → Fˣ) (k : ℕ),
        Function.Injective α ∧ 1 ≤ k ∧ k ≤ Fintype.card ι ∧ C = extGrsCode α v k :=
  Iff.rfl

/-- A linear code `C : LinearCode F ι` is a **non-Reed–Solomon code** (code of non-Reed–Solomon
type) when it is not a Generalized Reed–Solomon code (`¬ IsGeneralizedReedSolomonCode C`). -/
def IsNonReedSolomonCode [Fintype ι] (C : LinearCode F ι) : Prop :=
  ¬ IsGeneralizedReedSolomonCode C

/-- Unfolded characterization of `CodingTheory.IsNonReedSolomonCode`. -/
theorem isNonReedSolomonCode_def [Fintype ι] (C : LinearCode F ι) :
    IsNonReedSolomonCode C ↔ ¬ IsGeneralizedReedSolomonCode C := Iff.rfl

/-- Every extended GRS code `extGrsCode α v k` (`α` injective, `1 ≤ k ≤ |ι|`) satisfies
`IsGeneralizedReedSolomonCode`. -/
theorem isGeneralizedReedSolomonCode_extGrsCode [Fintype ι]
    {α : ι → Option F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsGeneralizedReedSolomonCode (extGrsCode α v k) :=
  ⟨α, v, k, hα, hk1, hk, rfl⟩

/-- Every affine GRS code `grsCode α₀ v k` (`α₀` injective, `1 ≤ k ≤ |ι|`) satisfies
`IsGeneralizedReedSolomonCode`. -/
theorem isGeneralizedReedSolomonCode_grsCode [Fintype ι]
    {α₀ : ι → F} (hα : Function.Injective α₀) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsGeneralizedReedSolomonCode (grsCode α₀ v k) := by
  refine ⟨Option.some ∘ α₀, v, k, Option.some_injective F |>.comp hα, hk1, hk, ?_⟩
  rw [extGrsCode_some]

/-- Every extended Reed–Solomon code `extReedSolomonCode α k` (`α` injective, `1 ≤ k ≤ |ι|`)
satisfies `IsGeneralizedReedSolomonCode`. -/
theorem isGeneralizedReedSolomonCode_extReedSolomonCode [Fintype ι]
    {α : ι → Option F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsGeneralizedReedSolomonCode (extReedSolomonCode α k) :=
  isGeneralizedReedSolomonCode_extGrsCode hα 1 hk1 hk

/-- Every affine Reed–Solomon code `reedSolomonCode α₀ k` (`α₀` injective, `1 ≤ k ≤ |ι|`) satisfies
`IsGeneralizedReedSolomonCode`. -/
theorem isGeneralizedReedSolomonCode_reedSolomonCode [Fintype ι]
    {α₀ : ι → F} (hα : Function.Injective α₀)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsGeneralizedReedSolomonCode (reedSolomonCode α₀ k) := by
  rw [reedSolomonCode_def]
  exact isGeneralizedReedSolomonCode_grsCode hα 1 hk1 hk

/-- Every `TauCeti.extendedGRSCode α v k` (`α` injective, `1 ≤ k ≤ Fintype.card (Option ι)`)
satisfies `IsGeneralizedReedSolomonCode`. -/
theorem isGeneralizedReedSolomonCode_extendedGRSCode [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card (Option ι)) :
    IsGeneralizedReedSolomonCode (extendedGRSCode α v k) := by
  rw [← extGrsCode_optionMap_eq_extendedGRSCode]
  exact isGeneralizedReedSolomonCode_extGrsCode (Option.map_injective hα) _ hk1 hk

/-- Every Generalized Reed–Solomon code is MDS. -/
theorem IsGeneralizedReedSolomonCode.isMDS [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (h : IsGeneralizedReedSolomonCode C) : IsMDS C := by
  obtain ⟨α, v, k, hα, hk1, hk, rfl⟩ := h
  exact isMDS_extGrsCode hα v hk1 hk

/-- Every Generalized Reed–Solomon code has dimension `1 ≤ finrank F C`. -/
theorem IsGeneralizedReedSolomonCode.ne_bot [Fintype ι] {C : LinearCode F ι}
    (h : IsGeneralizedReedSolomonCode C) : C ≠ ⊥ := by
  obtain ⟨α, v, k, hα, hk1, hk, rfl⟩ := h
  exact extGrsCode_ne_bot hα v hk1 hk

/-- A code is GRS if and only if it is monomially equivalent to an extended Reed–Solomon code. -/
theorem isGeneralizedReedSolomonCode_iff_exists_isMonomialEquivalent_extReedSolomonCode
    [Fintype ι] (C : LinearCode F ι) :
    IsGeneralizedReedSolomonCode C ↔
      ∃ (α : ι → Option F) (k : ℕ),
        Function.Injective α ∧ 1 ≤ k ∧ k ≤ Fintype.card ι ∧
          IsMonomialEquivalent C (extReedSolomonCode α k) := by
  constructor
  · rintro ⟨α, v, k, hα, hk1, hk, rfl⟩
    exact ⟨α, k, hα, hk1, hk, isMonomialEquivalent_extGrsCode_extReedSolomonCode α v k⟩
  · rintro ⟨α, k, hα, hk1, hk, hme⟩
    rw [isMonomialEquivalent_iff] at hme
    obtain ⟨u, e, hmap⟩ := hme
    let invEquiv : (ι → F) ≃ₗ[F] (ι → F) := monomialEquiv u e
    have hC : C = (extReedSolomonCode α k).map invEquiv.symm.toLinearMap := by
      rw [← hmap]
      ext x
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.symm_apply_apply]
    have hmap_ext : (extReedSolomonCode α k).map invEquiv.symm.toLinearMap =
        extGrsCode (α ∘ e) (fun i ↦ (u i)⁻¹) k := by
      ext x
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem_extReedSolomonCode, mem_extGrsCode]
      refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
      constructor
      · intro h i
        have hi := h (e i)
        simp only [invEquiv, monomialEquiv_apply, Equiv.symm_apply_apply] at hi
        dsimp only [Function.comp_apply]
        rw [hi, ← mul_assoc, Units.inv_mul, one_mul]
      · intro h j
        have hi := h (e.symm j)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
        simp only [invEquiv, monomialEquiv_apply]
        rw [← hi, ← mul_assoc, Units.mul_inv, one_mul]
    exact ⟨α ∘ e, fun i ↦ (u i)⁻¹, k, hα.comp e.injective, hk1, hk, hC.trans hmap_ext⟩

end MobiusAndClassification

end CodingTheory

namespace TauCeti.IsMonomialEquivalent

open CodingTheory

section MonomialEquivalenceGRS

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]

private lemma isGeneralizedReedSolomonCode_of_isMonomialEquivalent
    {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (hab : TauCeti.IsMonomialEquivalent C D) (hC : IsGeneralizedReedSolomonCode C) :
    IsGeneralizedReedSolomonCode D := by
  obtain ⟨α, v, k, hα, hk1, hk, rfl⟩ := hC
  rw [TauCeti.isMonomialEquivalent_iff] at hab
  obtain ⟨u, e, rfl⟩ := hab
  have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
  have hmap : (extGrsCode α v k).map (TauCeti.monomialEquiv u e).toLinearMap =
      extGrsCode (α ∘ e.symm) (fun j ↦ u (e.symm j) * v (e.symm j)) k := by
    ext x
    rw [Submodule.mem_map_equiv, mem_extGrsCode, mem_extGrsCode]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro hf j
      have hj := hf (e.symm j)
      simp only [TauCeti.monomialEquiv_symm_apply, Equiv.apply_symm_apply] at hj
      rw [Function.comp_apply, Units.val_mul, mul_assoc, hj, ← mul_assoc, Units.mul_inv, one_mul]
    · intro hf i
      have hi := hf (e i)
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Units.val_mul,
        TauCeti.monomialEquiv_symm_apply] at hi ⊢
      rw [← hi, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  exact ⟨α ∘ e.symm, fun j ↦ u (e.symm j) * v (e.symm j), k,
    hα.comp e.symm.injective, hk1, hcard ▸ hk, hmap⟩

/-- Monomial equivalence preserves `IsGeneralizedReedSolomonCode`. -/
theorem isGeneralizedReedSolomonCode_iff
    {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (h : TauCeti.IsMonomialEquivalent C D) :
    IsGeneralizedReedSolomonCode C ↔ IsGeneralizedReedSolomonCode D :=
  ⟨isGeneralizedReedSolomonCode_of_isMonomialEquivalent h,
    isGeneralizedReedSolomonCode_of_isMonomialEquivalent h.symm⟩

/-- Monomial equivalence preserves `IsNonReedSolomonCode`. -/
theorem isNonReedSolomonCode_iff
    {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (h : TauCeti.IsMonomialEquivalent C D) :
    IsNonReedSolomonCode C ↔ IsNonReedSolomonCode D :=
  not_congr h.isGeneralizedReedSolomonCode_iff

end MonomialEquivalenceGRS

end TauCeti.IsMonomialEquivalent

namespace CodingTheory

open TauCeti

section ClassificationAndDual

variable {F ι : Type*} [Field F]

/-- Over a finite field with `Fintype.card ι ≤ Fintype.card F`, `C` is GRS if and only if it equals
an affine `grsCode` (equivalently, is monomially equivalent to an affine `reedSolomonCode`). -/
theorem isGeneralizedReedSolomonCode_iff_exists_grsCode_of_card_le [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (hcard : Fintype.card ι ≤ Fintype.card F) :
    IsGeneralizedReedSolomonCode C ↔
      ∃ (α₀ : ι → F) (v : ι → Fˣ) (k : ℕ),
        Function.Injective α₀ ∧ 1 ≤ k ∧ k ≤ Fintype.card ι ∧ C = grsCode α₀ v k := by
  constructor
  · rintro ⟨α, v, k, hα, hk1, hk, rfl⟩
    obtain ⟨α₀, u, hα₀, hgrs⟩ := exists_grsCode_eq_extGrsCode_of_card_le hα v k hcard
    exact ⟨α₀, u, k, hα₀, hk1, hk, hgrs⟩
  · rintro ⟨α₀, v, k, hα₀, hk1, hk, rfl⟩
    exact isGeneralizedReedSolomonCode_grsCode hα₀ v hk1 hk

/-- Over a finite field with `Fintype.card ι ≤ Fintype.card F`, `C` is GRS if and only if it is
monomially equivalent to an affine `reedSolomonCode`. -/
theorem isGeneralizedReedSolomonCode_iff_exists_isMonomialEquivalent_reedSolomonCode_of_card_le
    [Fintype ι] [Fintype F] (C : LinearCode F ι) (hcard : Fintype.card ι ≤ Fintype.card F) :
    IsGeneralizedReedSolomonCode C ↔
      ∃ (α₀ : ι → F) (k : ℕ),
        Function.Injective α₀ ∧ 1 ≤ k ∧ k ≤ Fintype.card ι ∧
          IsMonomialEquivalent C (reedSolomonCode α₀ k) := by
  rw [isGeneralizedReedSolomonCode_iff_exists_grsCode_of_card_le C hcard]
  constructor
  · rintro ⟨α₀, v, k, hα₀, hk1, hk, rfl⟩
    exact ⟨α₀, k, hα₀, hk1, hk, isMonomialEquivalent_grsCode_reedSolomonCode α₀ v k⟩
  · rintro ⟨α₀, k, hα₀, hk1, hk, hme⟩
    have hgrs : IsGeneralizedReedSolomonCode (reedSolomonCode α₀ k) :=
      isGeneralizedReedSolomonCode_reedSolomonCode hα₀ hk1 hk
    exact (isGeneralizedReedSolomonCode_iff_exists_grsCode_of_card_le C hcard).mp
      (hme.isGeneralizedReedSolomonCode_iff.mpr hgrs)

private lemma isGeneralizedReedSolomonCode_euclideanDual_of_ne_top [Fintype ι]
    {D : LinearCode F ι} (hDtop : D ≠ ⊤) (hD : IsGeneralizedReedSolomonCode D) :
    IsGeneralizedReedSolomonCode D.euclideanDual := by
  obtain ⟨α, v, k, hα, hk1, hk, rfl⟩ := hD
  have hk_lt : k < Fintype.card ι := lt_of_le_of_ne hk fun heq ↦ by
    subst heq
    exact hDtop (extGrsCode_eq_top_of_card_le hα v le_rfl)
  rw [euclideanDual_extGrsCode hα v hk]
  exact isGeneralizedReedSolomonCode_extGrsCode hα (extGrsDualMultiplier hα v) (by omega)
    (Nat.sub_le _ _)

/-- Euclidean duality preserves `IsGeneralizedReedSolomonCode` on proper codes (`C ≠ ⊤`). -/
theorem isGeneralizedReedSolomonCode_euclideanDual_iff [Fintype ι] {C : LinearCode F ι}
    (htop : C ≠ ⊤) (hdual_top : C.euclideanDual ≠ ⊤) :
    IsGeneralizedReedSolomonCode C.euclideanDual ↔ IsGeneralizedReedSolomonCode C :=
  ⟨fun h ↦ by
      simpa [Submodule.euclideanDual_euclideanDual] using
        isGeneralizedReedSolomonCode_euclideanDual_of_ne_top hdual_top h,
    isGeneralizedReedSolomonCode_euclideanDual_of_ne_top htop⟩

end ClassificationAndDual

/-! ### Concrete `[6, 3, 4]_5` extended Reed–Solomon MDS witness -/

section ConcreteWitness

local instance instFactPrimeFiveExt : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Coordinate locus embedding `Option (ZMod 5)` projectively as `𝔽_5 ∪ {∞}`. -/
def optionZModFiveLocus : Option (ZMod 5) → Option (ZMod 5) := id

/-- `optionZModFiveLocus` is injective. -/
theorem injective_optionZModFiveLocus : Function.Injective optionZModFiveLocus :=
  Function.injective_id

/-- Concrete `[6, 3, 4]_5` doubly-extended Reed–Solomon MDS code over `ZMod 5` at length
`|F| + 1 = 6`. -/
theorem isMDS_extReedSolomonCode_option_zmod_five :
    IsMDS (extReedSolomonCode optionZModFiveLocus 3) :=
  isMDS_extReedSolomonCode injective_optionZModFiveLocus (by norm_num) (by decide)

/-- The concrete `[6, 3, 4]_5` extended Reed–Solomon code is a Generalized Reed–Solomon code. -/
theorem isGeneralizedReedSolomonCode_extReedSolomonCode_option_zmod_five :
    IsGeneralizedReedSolomonCode (extReedSolomonCode optionZModFiveLocus 3) :=
  isGeneralizedReedSolomonCode_extReedSolomonCode injective_optionZModFiveLocus
    (by norm_num) (by decide)

/-- Exact Euclidean dual of the `[6, 3, 4]_5` extended Reed–Solomon code. -/
theorem euclideanDual_extReedSolomonCode_option_zmod_five :
    Submodule.euclideanDual (extReedSolomonCode optionZModFiveLocus 3) =
      extGrsCode optionZModFiveLocus (extGrsDualMultiplier injective_optionZModFiveLocus 1) 3 := by
  rw [extReedSolomonCode_def]
  simpa using euclideanDual_extGrsCode injective_optionZModFiveLocus 1 (k := 3) (by decide)

end ConcreteWitness

end CodingTheory

