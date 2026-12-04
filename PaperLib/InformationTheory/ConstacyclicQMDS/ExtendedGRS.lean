/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ReedSolomon

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.ConstacyclicQMDS.GaloisDescent

/-!
# Projectively Extended Generalized Reed–Solomon Codes and Vandermonde Check Duality

This module formalizes projectively extended Generalized Reed–Solomon
(`PaperLib.InformationTheory.extGrsCode`) and extended Reed–Solomon
(`PaperLib.InformationTheory.extReedSolomonCode`) evaluation codes on `Option ι` obtained by
adjoining an extra coordinate `none : Option ι` (the point at infinity of the projective line)
storing the weighted `(k - 1)`-th polynomial coefficient `(v none : K) * f.coeff (k - 1)`, together
with truncated and extended Vandermonde parity-check matrices and explicit Lagrange Euclidean
duality. All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.extGrsEvalLinearMap`: extended weighted polynomial evaluation map
  `Polynomial.degreeLT K k →ₗ[K] (Option ι → K)` sending `f` to `(v none : K) * f.1.coeff (k - 1)`
  at `none` and `(v (some i) : K) * f.1.eval (α i)` at `some i`.
* `PaperLib.InformationTheory.extGrsCode`, `PaperLib.InformationTheory.extReedSolomonCode`:
  extended Generalized Reed–Solomon and extended Reed–Solomon linear codes on `Option ι`.
* `PaperLib.InformationTheory.extGrsEncodingEquiv`: bundled `K`-linear encoding isomorphism
  `Polynomial.degreeLT K k ≃ₗ[K] PaperLib.InformationTheory.extGrsCode α v k` when `α` is injective
  and `k ≤ Fintype.card ι + 1`.
* `PaperLib.InformationTheory.vandermondeCheck`, `PaperLib.InformationTheory.extVandermondeCheck`,
  `PaperLib.InformationTheory.extNodalUnit`: truncated `(n - 1) × n` and extended `n × (n + 1)`
  Vandermonde parity-check matrices and the extended barycentric nodal weight unit.

## Main results

* `PaperLib.InformationTheory.isMonomialEquivalent_extGrsCode_extReedSolomonCode`,
  `PaperLib.InformationTheory.grsCode_mul_const`, `PaperLib.InformationTheory.extGrsCode_mul_const`,
  `PaperLib.InformationTheory.not_extReedSolomonCode_mono_one_two`: monomial equivalence between
  extended GRS and extended RS codes, invariance under global nonzero multiplier scaling, and
  non-monotonicity in the degree bound `k`.
* `PaperLib.InformationTheory.extGrsCode_zero`,
  `PaperLib.InformationTheory.extReedSolomonCode_zero`,
  `PaperLib.InformationTheory.extGrsCode_eq_top_of_card_add_one_le`,
  `PaperLib.InformationTheory.extGrsCode_eq_top_of_card_add_one`,
  `PaperLib.InformationTheory.extReedSolomonCode_eq_top_of_card_add_one_le`,
  `PaperLib.InformationTheory.injective_extGrsEvalLinearMap`,
  `PaperLib.InformationTheory.finrank_extGrsCode`,
  `PaperLib.InformationTheory.finrank_extReedSolomonCode`,
  `PaperLib.InformationTheory.extGrsCode_ne_bot`,
  `PaperLib.InformationTheory.card_add_two_sub_le_hammingNorm_extGrsEvalLinearMap`,
  `PaperLib.InformationTheory.hammingMinDist_extGrsCode`,
  `PaperLib.InformationTheory.hammingMinDist_extReedSolomonCode`,
  `PaperLib.InformationTheory.isMDS_extGrsCode`,
  `PaperLib.InformationTheory.isMDS_extReedSolomonCode`: boundary regimes, injective encoding,
  exact dimension `k`, nonzero evaluation weight bound, minimum distance `Fintype.card ι + 2 - k`,
  and MDS optimality across `1 ≤ k ≤ Fintype.card ι + 1`.
* `PaperLib.InformationTheory.reindex_puncture_extGrsCode`,
  `PaperLib.InformationTheory.reindex_shorten_extGrsCode`,
  `PaperLib.InformationTheory.reindex_puncture_extReedSolomonCode`,
  `PaperLib.InformationTheory.reindex_shorten_extReedSolomonCode`: exact puncturing and shortening
  bridges back to `grsCode` and `reedSolomonCode`.
* `PaperLib.InformationTheory.ker_vandermondeCheck_eq_span`,
  `PaperLib.InformationTheory.finrank_ker_vandermondeCheck`,
  `PaperLib.InformationTheory.eq_smul_grsNodalUnit_of_vandermondeCheck_mulVec_eq_zero`,
  `PaperLib.InformationTheory.coord_ne_zero_of_vandermondeCheck_mulVec_eq_zero`,
  `PaperLib.InformationTheory.euclideanDual_grsCode_of_vandermondeCheck_ker`,
  `PaperLib.InformationTheory.sum_grsNodalUnit_mul_pow_card_sub_one`,
  `PaperLib.InformationTheory.extVandermondeCheck_mulVec_extNodalUnit`,
  `PaperLib.InformationTheory.ker_extVandermondeCheck_eq_span`,
  `PaperLib.InformationTheory.finrank_ker_extVandermondeCheck`,
  `PaperLib.InformationTheory.eq_smul_extNodalUnit_of_extVandermondeCheck_mulVec_eq_zero`,
  `PaperLib.InformationTheory.coord_ne_zero_of_extVandermondeCheck_mulVec_eq_zero`,
  `PaperLib.InformationTheory.euclideanDual_extGrsCode_of_extVandermondeCheck_ker`: `1`-dimensional
  Vandermonde check kernels with nowhere-vanishing coordinates and explicit Euclidean duality.
* `PaperLib.InformationTheory.exists_linearCode_isMDS_of_card_eq`,
  `PaperLib.InformationTheory.exists_linearCode_isMDS_of_isPrimePow`: existence of MDS linear codes
  of length `d ≤ q + 1` and minimum distance `1 ≤ ρ ≤ d` over every finite field of order `q` and
  every prime power `q`.
* `PaperLib.InformationTheory.isMDS_extReedSolomonCode_zmod_id`,
  `PaperLib.InformationTheory.isMDS_extReedSolomonCode_zmod_three`,
  `PaperLib.InformationTheory.finrank_extReedSolomonCode_zmod_three`,
  `PaperLib.InformationTheory.hammingMinDist_extReedSolomonCode_zmod_three`,
  `PaperLib.InformationTheory.injective_extGrsEvalLinearMap_zero_zero_two`,
  `PaperLib.InformationTheory.hammingMinDist_extReedSolomonCode_zero_zero_two`,
  `PaperLib.InformationTheory.not_isMDS_extReedSolomonCode_zero_zero_two`,
  `PaperLib.InformationTheory.not_injective_extGrsEvalLinearMap_zero_zero_three`,
  `PaperLib.InformationTheory.finrank_extReedSolomonCode_zero_zero_three_lt`: prime-field
  `[p + 1, k, p + 2 - k]_p` family, `[4, 2, 3]_3` extended RS evaluation over `ZMod 3`, and
  non-injective evaluation locus sharpness evaluations.

## References

* I. S. Reed and G. Solomon, *Polynomial Codes Over Certain Finite Fields*, *J. Soc. Ind. Appl.
  Math.* 8(2), 300–304, 1960, doi:10.1137/0108018.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, Amsterdam, 1977, doi:10.1016/s0924-6509(08)x7030-8,
  ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, Cambridge, 2006,
  doi:10.1017/cbo9780511808968, ISBN 0-521-84504-1.
* W. Fang and F.-W. Fu, *New Constructions of MDS Euclidean Self-Dual Codes From GRS Codes and
  Extended GRS Codes*, *IEEE Trans. Inf. Theory* 65(9), 5574–5579, 2019,
  doi:10.1109/tit.2019.2916367.

## Tags

coding theory, extended Reed–Solomon code, generalized Reed–Solomon code, MDS code,
Vandermonde check matrix, Euclidean dual
-/

public section

noncomputable section

namespace PaperLib.InformationTheory

open Finset Matrix Polynomial TauCeti

section DegreeLTAPI

variable {K : Type*} [Field K]

/-- A polynomial in `Polynomial.degreeLT K 0` is identically zero. -/
theorem eq_zero_of_mem_degreeLT_zero {f : K[X]} (hf : f ∈ Polynomial.degreeLT K 0) : f = 0 := by
  by_contra hf0
  exact Nat.not_lt_zero f.natDegree
    ((Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf))

/-- Every polynomial in `Polynomial.degreeLT K k` with `1 ≤ k` has `natDegree < k`. -/
theorem natDegree_lt_of_mem_degreeLT {f : K[X]} {k : ℕ} (hf : f ∈ Polynomial.degreeLT K k)
    (hk : 1 ≤ k) : f.natDegree < k := by
  by_cases hf0 : f = 0
  · simp [hf0]; omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)

/-- Every polynomial in `Polynomial.degreeLT K (d + 1)` has `degree ≤ (d : WithBot ℕ)`. -/
theorem degree_le_of_mem_degreeLT_succ {f : K[X]} {d : ℕ}
    (hf : f ∈ Polynomial.degreeLT K (d + 1)) : f.degree ≤ (d : WithBot ℕ) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_le]
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
    omega

private lemma mem_degreeLT_sub_one_of_coeff_eq_zero {f : K[X]} {k : ℕ}
    (hf : f ∈ Polynomial.degreeLT K k) (hc : f.coeff (k - 1) = 0) :
    f ∈ Polynomial.degreeLT K (k - 1) := by
  by_cases hk0 : k = 0
  · simpa [hk0] using hf
  · rw [Polynomial.mem_degreeLT] at hf ⊢
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hnat : f.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf
      have hne : f.natDegree ≠ k - 1 := fun heq ↦ Polynomial.leadingCoeff_ne_zero.mpr hf0
        (by rw [Polynomial.leadingCoeff, heq, hc])
      rw [Polynomial.degree_eq_natDegree hf0]
      exact Nat.cast_lt.mpr (by omega)

private lemma eq_C_add_C_mul_X_of_degree_lt_two {f : K[X]}
    (hf : f.degree < (2 : ℕ)) : f = C (f.coeff 0) + C (f.coeff 1) * X := by
  ext m
  rcases m with _ | _ | m
  · simp
  · simp
  · have hm : f.coeff (m + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (hf.trans_le (Nat.cast_le.mpr (Nat.le_add_left 2 m)))
    simp [hm]

end DegreeLTAPI

/-! ### Extended weighted evaluation, extended GRS / RS codes, and non-monotonicity -/

section ExtendedGRSDefs

variable {K ι : Type*} [Field K]

/-- Extended weighted polynomial evaluation map `K[X]_{< k} →ₗ[K] (Option ι → K)` sending
`f ∈ Polynomial.degreeLT K k` to `(v none : K) * f.1.coeff (k - 1)` at `none` and
`(v (some i) : K) * f.1.eval (α i)` at `some i`. -/
def extGrsEvalLinearMap (α : ι → K) (v : Option ι → Kˣ) (k : ℕ) :
    Polynomial.degreeLT K k →ₗ[K] (Option ι → K) where
  toFun f j :=
    j.elim ((v none : K) * f.1.coeff (k - 1)) fun i ↦ (v (some i) : K) * f.1.eval (α i)
  map_add' f g := by ext j; cases j <;> simp [mul_add]
  map_smul' c f := by ext j; cases j <;> simp [mul_left_comm]

/-- Explicit linear-map constructor equation for `extGrsEvalLinearMap`. -/
theorem extGrsEvalLinearMap_def (α : ι → K) (v : Option ι → Kˣ) (k : ℕ) :
    extGrsEvalLinearMap α v k =
      { toFun := fun f j ↦
          j.elim ((v none : K) * f.1.coeff (k - 1)) fun i ↦ (v (some i) : K) * f.1.eval (α i)
        map_add' := fun f g ↦ by ext j; cases j <;> simp [mul_add]
        map_smul' := fun c f ↦ by ext j; cases j <;> simp [mul_left_comm] } := (rfl)

/-- Pointwise evaluation of `extGrsEvalLinearMap α v k` at the extended coordinate `none`. -/
@[simp, grind =]
theorem extGrsEvalLinearMap_apply_none (α : ι → K) (v : Option ι → Kˣ) (k : ℕ)
    (f : Polynomial.degreeLT K k) :
    extGrsEvalLinearMap α v k f none = (v none : K) * f.1.coeff (k - 1) := (rfl)

/-- Pointwise evaluation of `extGrsEvalLinearMap α v k` at a standard coordinate `some i`. -/
@[simp, grind =]
theorem extGrsEvalLinearMap_apply_some (α : ι → K) (v : Option ι → Kˣ) (k : ℕ)
    (f : Polynomial.degreeLT K k) (i : ι) :
    extGrsEvalLinearMap α v k f (some i) = (v (some i) : K) * f.1.eval (α i) := (rfl)

/-- Evaluating `extGrsEvalLinearMap α v k` at `0` yields `0`. -/
@[simp]
theorem extGrsEvalLinearMap_zero (α : ι → K) (v : Option ι → Kˣ) (k : ℕ) :
    extGrsEvalLinearMap α v k 0 = 0 :=
  map_zero _

/-- The **extended Generalized Reed–Solomon (extended GRS) code**
`extGrsCode α v k ≤ Option ι → K` of degree bound `k` associated to evaluation locus `α : ι → K`
and nonzero column multipliers `v : Option ι → Kˣ`. -/
def extGrsCode (α : ι → K) (v : Option ι → Kˣ) (k : ℕ) : LinearCode K (Option ι) :=
  LinearMap.range (extGrsEvalLinearMap α v k)

/-- `extGrsCode α v k` is the range of `extGrsEvalLinearMap α v k`. -/
theorem extGrsCode_def (α : ι → K) (v : Option ι → Kˣ) (k : ℕ) :
    extGrsCode α v k = LinearMap.range (extGrsEvalLinearMap α v k) := (rfl)

/-- A word belongs to `extGrsCode α v k` if and only if it is the extended `v`-weighted evaluation
on `α` of a polynomial of degree strictly less than `k`. -/
@[simp, grind =]
theorem mem_extGrsCode {α : ι → K} {v : Option ι → Kˣ} {k : ℕ} {y : Option ι → K} :
    y ∈ extGrsCode α v k ↔
      ∃ f : K[X], f ∈ Polynomial.degreeLT K k ∧
        (v none : K) * f.coeff (k - 1) = y none ∧
        ∀ i : ι, (v (some i) : K) * f.eval (α i) = y (some i) := by
  rw [extGrsCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩; exact ⟨f, hf, rfl, fun _ ↦ rfl⟩
  · rintro ⟨f, hf, hnone, hsome⟩
    refine ⟨⟨f, hf⟩, funext fun j ↦ ?_⟩
    cases j with | none => exact hnone | some i => exact hsome i

/-- The **extended Reed–Solomon evaluation code** `extReedSolomonCode α k ≤ Option ι → K`,
defined as the extended GRS code `extGrsCode α 1 k` with unit column multipliers `1`. -/
def extReedSolomonCode (α : ι → K) (k : ℕ) : LinearCode K (Option ι) := extGrsCode α 1 k

/-- `extReedSolomonCode α k` is `extGrsCode α 1 k`. -/
theorem extReedSolomonCode_def (α : ι → K) (k : ℕ) :
    extReedSolomonCode α k = extGrsCode α 1 k := (rfl)

/-- A word belongs to `extReedSolomonCode α k` if and only if its `none` coordinate is the
`(k - 1)`-th coefficient and its `some i` coordinates are the evaluations at `α i` of a
polynomial of degree strictly less than `k`. -/
@[simp, grind =]
theorem mem_extReedSolomonCode {α : ι → K} {k : ℕ} {y : Option ι → K} :
    y ∈ extReedSolomonCode α k ↔
      ∃ f : K[X], f ∈ Polynomial.degreeLT K k ∧
        f.coeff (k - 1) = y none ∧ ∀ i : ι, f.eval (α i) = y (some i) := by
  simp [extReedSolomonCode_def]

/-- `extGrsCode α v k` is the image of `extReedSolomonCode α k` under the coordinatewise
rescaling monomial equivalence `monomialEquiv v (Equiv.refl (Option ι))`. -/
theorem extGrsCode_eq_map_extReedSolomonCode (α : ι → K) (v : Option ι → Kˣ) (k : ℕ) :
    extGrsCode α v k =
      (extReedSolomonCode α k).map (monomialEquiv v (Equiv.refl (Option ι))).toLinearMap := by
  ext x
  rw [Submodule.mem_map_equiv, mem_extReedSolomonCode, mem_extGrsCode]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  simp only [monomialEquiv_symm_apply, Equiv.refl_apply, Units.inv_mul_eq_iff_eq_mul, eq_comm]

/-- Every extended Generalized Reed–Solomon code `extGrsCode α v k` is monomially equivalent to
the unweighted extended Reed–Solomon code `extReedSolomonCode α k` on the same locus. -/
theorem isMonomialEquivalent_extGrsCode_extReedSolomonCode (α : ι → K) (v : Option ι → Kˣ)
    (k : ℕ) :
    IsMonomialEquivalent (extGrsCode α v k) (extReedSolomonCode α k) :=
  (isMonomialEquivalent_iff.mpr
    ⟨v, Equiv.refl (Option ι), (extGrsCode_eq_map_extReedSolomonCode α v k).symm⟩).symm

/-- At degree bound `k = 0`, `extGrsCode α v 0` is the zero code `⊥`. -/
@[simp]
theorem extGrsCode_zero (α : ι → K) (v : Option ι → Kˣ) : extGrsCode α v 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨f, hf, hnone, hsome⟩ := mem_extGrsCode.mp hx
  have hf0 := eq_zero_of_mem_degreeLT_zero hf
  ext j; cases j with
  | none => simpa [hf0] using hnone.symm
  | some i => simpa [hf0] using (hsome i).symm

/-- At degree bound `k = 0`, `extReedSolomonCode α 0` is the zero code `⊥`. -/
@[simp]
theorem extReedSolomonCode_zero (α : ι → K) : extReedSolomonCode α 0 = ⊥ := by
  rw [extReedSolomonCode_def, extGrsCode_zero]

/-- Scaling all column multipliers `v` by a nonzero scalar `c : Kˣ` leaves `grsCode α v k`
unchanged. -/
theorem grsCode_mul_const (α : ι → K) (v : ι → Kˣ) (c : Kˣ) (k : ℕ) :
    grsCode α (fun i ↦ c * v i) k = grsCode α v k := by
  ext y
  simp only [mem_grsCode]
  constructor
  · rintro ⟨f, hf, hfy⟩
    refine ⟨(c : K) • f, Submodule.smul_mem _ _ hf, fun i ↦ ?_⟩
    simpa [Polynomial.eval_smul, smul_eq_mul, Units.val_mul, mul_left_comm, mul_assoc] using hfy i
  · rintro ⟨f, hf, hfy⟩
    refine ⟨((c⁻¹ : Kˣ) : K) • f, Submodule.smul_mem _ _ hf, fun i ↦ ?_⟩
    have hmul : (c : K) * ((c⁻¹ : Kˣ) : K) = 1 := Units.mul_inv c
    calc ((c * v i : Kˣ) : K) * (((c⁻¹ : Kˣ) : K) • f).eval (α i)
        = ((c : K) * ((c⁻¹ : Kˣ) : K)) * ((v i : K) * f.eval (α i)) := by
            simp only [Polynomial.eval_smul, smul_eq_mul, Units.val_mul]
            ring
      _ = y i := by rw [hmul, one_mul, hfy i]

/-- Scaling all extended multipliers `v` by `c : Kˣ` leaves `extGrsCode α v k` unchanged. -/
theorem extGrsCode_mul_const (α : ι → K) (v : Option ι → Kˣ) (c : Kˣ) (k : ℕ) :
    extGrsCode α (fun p ↦ c * v p) k = extGrsCode α v k := by
  ext y
  simp only [mem_extGrsCode]
  constructor
  · rintro ⟨f, hf, hnone, hsome⟩
    refine ⟨(c : K) • f, Submodule.smul_mem _ _ hf, ?_, fun i ↦ ?_⟩
    · simpa [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Units.val_mul, mul_left_comm,
        mul_assoc] using hnone
    · simpa [Polynomial.eval_smul, smul_eq_mul, Units.val_mul, mul_left_comm, mul_assoc]
        using hsome i
  · rintro ⟨f, hf, hnone, hsome⟩
    have hmul : (c : K) * ((c⁻¹ : Kˣ) : K) = 1 := Units.mul_inv c
    refine ⟨((c⁻¹ : Kˣ) : K) • f, Submodule.smul_mem _ _ hf, ?_, fun i ↦ ?_⟩
    · calc ((c * v none : Kˣ) : K) * (((c⁻¹ : Kˣ) : K) • f).coeff (k - 1)
          = ((c : K) * ((c⁻¹ : Kˣ) : K)) * ((v none : K) * f.coeff (k - 1)) := by
              simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Units.val_mul]; ring
        _ = y none := by rw [hmul, one_mul, hnone]
    · calc ((c * v (some i) : Kˣ) : K) * (((c⁻¹ : Kˣ) : K) • f).eval (α i)
          = ((c : K) * ((c⁻¹ : Kˣ) : K)) * ((v (some i) : K) * f.eval (α i)) := by
              simp only [Polynomial.eval_smul, smul_eq_mul, Units.val_mul]; ring
        _ = y (some i) := by rw [hmul, one_mul, hsome i]

end ExtendedGRSDefs

/-! ### Parameters and MDS optimality up to length `n + 1` -/

section ParametersAndMDS

variable {K ι : Type*} [Field K] [Fintype ι]

/-- When `Fintype.card ι + 1 ≤ k` and `α` is injective, Lagrange interpolation augmented by a
scaled vanishing polynomial `c * X ^ (k - 1 - Fintype.card ι) * ∏ i, (X - C (α i))` shows that
`extGrsCode α v k` fills the entire ambient word space `⊤`. -/
theorem extGrsCode_eq_top_of_card_add_one_le {α : ι → K} (hα : Function.Injective α)
    (v : Option ι → Kˣ) {k : ℕ} (hk : Fintype.card ι + 1 ≤ k) : extGrsCode α v k = ⊤ := by
  classical
  refine top_unique fun x _ ↦ mem_extGrsCode.mpr ?_
  let r : ι → K := fun i ↦ (↑(v (some i))⁻¹ : K) * x (some i)
  let g : K[X] := Lagrange.interpolate Finset.univ α r
  let p : K[X] := Lagrange.nodal Finset.univ α
  have hp_monic : p.Monic := Lagrange.nodal_monic
  have hp_deg : p.natDegree = Fintype.card ι := by
    rw [Lagrange.natDegree_nodal, Finset.card_univ]
  let q : K[X] := X ^ (k - 1 - Fintype.card ι) * p
  have hq_monic : q.Monic := (Polynomial.monic_X_pow _).mul hp_monic
  have hq_deg : q.natDegree = k - 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow _).ne_zero hp_monic.ne_zero,
      Polynomial.natDegree_X_pow, hp_deg]
    omega
  have hq_coeff : q.coeff (k - 1) = 1 := by
    rw [← hq_deg, ← Polynomial.leadingCoeff]; exact hq_monic.leadingCoeff
  let c : K := (↑(v none)⁻¹ : K) * x none - g.coeff (k - 1)
  refine ⟨g + C c * q, ?_, ?_, fun i ↦ ?_⟩
  · rw [Polynomial.mem_degreeLT]
    have hg_deg : g.degree < ↑k := by
      refine (Lagrange.degree_interpolate_lt r hα.injOn).trans_le ?_
      rw [Finset.card_univ]; exact Nat.cast_le.mpr (by omega)
    have hcq_deg : (C c * q).degree < ↑k := by
      refine (Polynomial.degree_mul_le (C c) q).trans_lt ?_
      have hq_eq : q.degree = ↑(k - 1) := by
        rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_deg]
      refine (add_le_add_left Polynomial.degree_C_le q.degree).trans_lt ?_
      rw [hq_eq, zero_add]; exact_mod_cast (by omega : k - 1 < k)
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hg_deg hcq_deg)
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hq_coeff, mul_one]; simp [c]
  · have hq_eval : q.eval (α i) = 0 := by
      simp [q, p, Lagrange.eval_nodal_at_node (Finset.mem_univ i)]
    rw [Polynomial.eval_add, Polynomial.eval_mul, hq_eval, mul_zero, add_zero,
      Lagrange.eval_interpolate_at_node r hα.injOn (Finset.mem_univ i)]
    simp [r]

/-- At `k = Fintype.card ι + 1`, `extGrsCode α v (Fintype.card ι + 1) = ⊤`. -/
theorem extGrsCode_eq_top_of_card_add_one {α : ι → K} (hα : Function.Injective α)
    (v : Option ι → Kˣ) : extGrsCode α v (Fintype.card ι + 1) = ⊤ :=
  extGrsCode_eq_top_of_card_add_one_le hα v le_rfl

/-- When `Fintype.card ι + 1 ≤ k` and `α` is injective, `extReedSolomonCode α k = ⊤`. -/
theorem extReedSolomonCode_eq_top_of_card_add_one_le {α : ι → K} (hα : Function.Injective α)
    {k : ℕ} (hk : Fintype.card ι + 1 ≤ k) : extReedSolomonCode α k = ⊤ := by
  rw [extReedSolomonCode_def]; exact extGrsCode_eq_top_of_card_add_one_le hα 1 hk

/-- When `α` is injective and `k ≤ Fintype.card ι + 1`, the extended weighted evaluation map
`extGrsEvalLinearMap α v k` is injective. -/
theorem injective_extGrsEvalLinearMap {α : ι → K} (hα : Function.Injective α)
    (v : Option ι → Kˣ) {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Function.Injective (extGrsEvalLinearMap α v k) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  by_cases hk0 : k = 0
  · subst hk0; exact eq_zero_of_mem_degreeLT_zero hf
  · have hcoeff0 : f.coeff (k - 1) = 0 :=
      (Units.mul_right_eq_zero (v none)).mp (congrFun h0 none)
    have hdeg_lt := Polynomial.mem_degreeLT.mp (mem_degreeLT_sub_one_of_coeff_eq_zero hf hcoeff0)
    have hdeg : f.degree < ↑(Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]; exact hdeg_lt.trans_le (Nat.cast_le.mpr (by omega))
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hdeg ?_
    exact fun i _ ↦ (Units.mul_right_eq_zero (v (some i))).mp (congrFun h0 (some i))

/-- Bundled `K`-linear encoding isomorphism
`Polynomial.degreeLT K k ≃ₗ[K] extGrsCode α v k` when `α` is injective and
`k ≤ Fintype.card ι + 1`. -/
def extGrsEncodingEquiv {α : ι → K} (hα : Function.Injective α) (v : Option ι → Kˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Polynomial.degreeLT K k ≃ₗ[K] extGrsCode α v k :=
  LinearEquiv.ofInjective (extGrsEvalLinearMap α v k) (injective_extGrsEvalLinearMap hα v hk)

/-- Coercing `extGrsEncodingEquiv hα v hk f` to a word yields `extGrsEvalLinearMap α v k f`. -/
@[simp]
theorem coe_extGrsEncodingEquiv_apply {α : ι → K} (hα : Function.Injective α)
    (v : Option ι → Kˣ) {k : ℕ} (hk : k ≤ Fintype.card ι + 1) (f : Polynomial.degreeLT K k) :
    (extGrsEncodingEquiv hα v hk f : Option ι → K) = extGrsEvalLinearMap α v k f := (rfl)

/-- Applying `extGrsEvalLinearMap α v k` to the inverse encoding of a codeword
`x ∈ extGrsCode α v k` recovers the underlying word `x.1`. -/
@[simp]
theorem extGrsEvalLinearMap_extGrsEncodingEquiv_symm {α : ι → K} (hα : Function.Injective α)
    (v : Option ι → Kˣ) {k : ℕ} (hk : k ≤ Fintype.card ι + 1) (x : extGrsCode α v k) :
    extGrsEvalLinearMap α v k ((extGrsEncodingEquiv hα v hk).symm x) = x.1 := by
  rw [← coe_extGrsEncodingEquiv_apply hα v hk, LinearEquiv.apply_symm_apply]

/-- When `α` is injective and `k ≤ Fintype.card ι + 1`, `extGrsCode α v k` has exact dimension
`k`. -/
@[simp]
theorem finrank_extGrsCode {α : ι → K} (hα : Function.Injective α) (v : Option ι → Kˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Module.finrank K (extGrsCode α v k) = k := by
  rw [← (extGrsEncodingEquiv hα v hk).finrank_eq, (Polynomial.degreeLTEquiv K k).finrank_eq,
    Module.finrank_fin_fun]

/-- When `α` is injective and `k ≤ Fintype.card ι + 1`, `extReedSolomonCode α k` has exact
dimension `k`. -/
@[simp]
theorem finrank_extReedSolomonCode {α : ι → K} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Module.finrank K (extReedSolomonCode α k) = k := by
  rw [extReedSolomonCode_def, finrank_extGrsCode hα 1 hk]

/-- For `1 ≤ k ≤ Fintype.card ι + 1` and `α` injective, `extGrsCode α v k` is nonzero (`≠ ⊥`). -/
theorem extGrsCode_ne_bot {α : ι → K} (hα : Function.Injective α) (v : Option ι → Kˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) : extGrsCode α v k ≠ ⊥ := by
  intro h; have hdim := finrank_extGrsCode hα v hk; rw [h, finrank_bot] at hdim; omega

/-- Every nonzero polynomial `f ∈ Polynomial.degreeLT K k` (`1 ≤ k ≤ Fintype.card ι + 1`)
evaluates under `extGrsEvalLinearMap α v k` to a codeword of Hamming weight at least
`Fintype.card ι + 2 - k`. -/
theorem card_add_two_sub_le_hammingNorm_extGrsEvalLinearMap [DecidableEq K]
    {α : ι → K} (hα : Function.Injective α) (v : Option ι → Kˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1)
    {f : Polynomial.degreeLT K k} (hf0 : f ≠ 0) :
    Fintype.card ι + 2 - k ≤ hammingNorm (extGrsEvalLinearMap α v k f) := by
  classical
  have hf_val : f.1 ≠ 0 := Subtype.coe_injective.ne hf0
  have hdeg : f.1.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_val).mpr (Polynomial.mem_degreeLT.mp f.2)
  let Z : Finset (Option ι) := Finset.univ.filter fun j ↦ extGrsEvalLinearMap α v k f j = 0
  let Zι : Finset ι := Finset.univ.filter fun i ↦ f.1.eval (α i) = 0
  have hZι_img : Finset.image α Zι ⊆ f.1.roots.toFinset := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    simp only [Zι, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_val, Polynomial.IsRoot.def]
    exact hi
  have hZι_card : Zι.card ≤ f.1.natDegree := by
    calc Zι.card = (Finset.image α Zι).card := (Finset.card_image_of_injective Zι hα).symm
      _ ≤ f.1.roots.toFinset.card := Finset.card_le_card hZι_img
      _ ≤ Multiset.card f.1.roots := Multiset.toFinset_card_le _
      _ ≤ f.1.natDegree := Polynomial.card_roots' f.1
  have hsome_mem : ∀ i, extGrsEvalLinearMap α v k f (some i) = 0 → i ∈ Zι := fun i hi ↦ by
    simp only [Zι, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [extGrsEvalLinearMap_apply_some, Units.mul_right_eq_zero] at hi
  have hZ_card : Z.card ≤ k - 1 := by
    by_cases hc : f.1.coeff (k - 1) = 0
    · have hnat_lt : f.1.natDegree < k - 1 := (Polynomial.natDegree_lt_iff_degree_lt hf_val).mpr
        (Polynomial.mem_degreeLT.mp (mem_degreeLT_sub_one_of_coeff_eq_zero f.2 hc))
      have hsub : Z ⊆ insert none (Zι.image Option.some) := by
        intro j hj; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases j with
        | none => exact Finset.mem_insert_self none _
        | some i => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hsome_mem i hj, rfl⟩)
      calc Z.card ≤ (insert none (Zι.image Option.some)).card := Finset.card_le_card hsub
        _ ≤ (Zι.image Option.some).card + 1 := Finset.card_insert_le _ _
        _ ≤ Zι.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ f.1.natDegree + 1 := Nat.add_le_add_right hZι_card 1
        _ ≤ k - 1 := by omega
    · have hsub : Z ⊆ Zι.image Option.some := by
        intro j hj; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases j with
        | none =>
          rw [extGrsEvalLinearMap_apply_none, Units.mul_right_eq_zero] at hj
          exact absurd hj hc
        | some i => exact Finset.mem_image.mpr ⟨i, hsome_mem i hj, rfl⟩
      calc Z.card ≤ (Zι.image Option.some).card := Finset.card_le_card hsub
        _ ≤ Zι.card := Finset.card_image_le
        _ ≤ f.1.natDegree := hZι_card
        _ ≤ k - 1 := by omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Option ι))) (fun j ↦ extGrsEvalLinearMap α v k f j = 0)
  rw [Finset.card_univ, Fintype.card_option] at hpart
  have hwt : hammingNorm (extGrsEvalLinearMap α v k f) =
      (Finset.univ.filter fun j ↦ ¬ extGrsEvalLinearMap α v k f j = 0).card := (rfl)
  rw [← hwt] at hpart
  change Z.card + hammingNorm (extGrsEvalLinearMap α v k f) = Fintype.card ι + 1 at hpart
  omega

/-- When `1 ≤ k ≤ Fintype.card ι + 1` and `α` is injective, `extGrsCode α v k` has exact minimum
Hamming distance `Fintype.card ι + 2 - k`. -/
@[simp]
theorem hammingMinDist_extGrsCode [DecidableEq K]
    {α : ι → K} (hα : Function.Injective α) (v : Option ι → Kˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    (extGrsCode α v k : Set (Option ι → K)).hammingMinDist = Fintype.card ι + 2 - k := by
  have hne : extGrsCode α v k ≠ ⊥ := extGrsCode_ne_bot hα v hk1 hk
  have hub := finrank_add_hammingMinDist_le_card_add_one hne
  rw [finrank_extGrsCode hα v hk, Fintype.card_option] at hub
  apply le_antisymm (by omega)
  have hne_add : (extGrsCode α v k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb : Fintype.card ι + 2 - k ≤
      ((extGrsCode α v k).toAddSubgroup : Set (Option ι → K)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup, extGrsCode_def, LinearMap.mem_range] at hx
    obtain ⟨f, rfl⟩ := hx
    have hf0 : f ≠ 0 := fun h ↦ hx0 (by simp [h])
    exact card_add_two_sub_le_hammingNorm_extGrsEvalLinearMap hα v hk1 hk hf0
  simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- When `1 ≤ k ≤ Fintype.card ι + 1` and `α` is injective, `extReedSolomonCode α k` has exact
minimum Hamming distance `Fintype.card ι + 2 - k`. -/
@[simp]
theorem hammingMinDist_extReedSolomonCode [DecidableEq K]
    {α : ι → K} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    (extReedSolomonCode α k : Set (Option ι → K)).hammingMinDist = Fintype.card ι + 2 - k := by
  rw [extReedSolomonCode_def, hammingMinDist_extGrsCode hα 1 hk1 hk]

/-- **Extended Generalized Reed–Solomon codes are MDS**: when `1 ≤ k ≤ Fintype.card ι + 1` and `α`
is injective, `extGrsCode α v k` is Maximum Distance Separable over `K`. -/
theorem isMDS_extGrsCode [DecidableEq K]
    {α : ι → K} (hα : Function.Injective α) (v : Option ι → Kˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    IsMDS (extGrsCode α v k) := by
  have hne : extGrsCode α v k ≠ ⊥ := extGrsCode_ne_bot hα v hk1 hk
  rw [isMDS_iff_of_ne_bot hne, finrank_extGrsCode hα v hk,
    hammingMinDist_extGrsCode hα v hk1 hk, Fintype.card_option]
  omega

/-- **Extended Reed–Solomon codes are MDS**: when `1 ≤ k ≤ Fintype.card ι + 1` and `α` is
injective, `extReedSolomonCode α k` is Maximum Distance Separable over `K`. -/
theorem isMDS_extReedSolomonCode [DecidableEq K]
    {α : ι → K} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    IsMDS (extReedSolomonCode α k) := by
  rw [extReedSolomonCode_def]
  exact isMDS_extGrsCode hα 1 hk1 hk

end ParametersAndMDS

/-! ### Puncturing and shortening bridges to `grsCode` -/

section PunctureAndShorten

variable {K ι : Type*} [Field K]

/-- Puncturing `extGrsCode α v k` onto `Set.range Option.some` (deleting the extended coordinate
`none`) and reindexing via `Equiv.ofInjective Option.some (Option.some_injective ι)` recovers
`grsCode α (fun i ↦ v (some i)) k` for every `k : ℕ`. -/
theorem reindex_puncture_extGrsCode (α : ι → K) (v : Option ι → Kˣ) (k : ℕ) :
    reindex (puncture (extGrsCode α v k) (Set.range Option.some))
        (Equiv.ofInjective Option.some (Option.some_injective ι)) =
      grsCode α (fun i ↦ v (some i)) k := by
  ext y
  rw [mem_reindex, mem_grsCode]
  simp only [mem_puncture, mem_extGrsCode]
  constructor
  · rintro ⟨z, ⟨x, ⟨f, hf, -, hsome⟩, hxz⟩, hzy⟩
    refine ⟨f, hf, fun i ↦ ?_⟩
    rw [hsome i, hxz ⟨some i, Set.mem_range_self i⟩, ← hzy i]
    simp
  · rintro ⟨f, hf, hfy⟩
    let x : Option ι → K := extGrsEvalLinearMap α v k ⟨f, hf⟩
    refine ⟨fun j ↦ x j.1, ⟨x, ⟨f, hf, rfl, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩, fun i ↦ ?_⟩
    simpa [x] using hfy i

/-- Shortening `extGrsCode α v k` onto `Set.range Option.some` (imposing zero at `none` and
deleting `none`) and reindexing via `Equiv.ofInjective Option.some (Option.some_injective ι)`
recovers `grsCode α (fun i ↦ v (some i)) (k - 1)` for every `k : ℕ`. -/
theorem reindex_shorten_extGrsCode (α : ι → K) (v : Option ι → Kˣ) (k : ℕ) :
    reindex (shorten (extGrsCode α v k) (Set.range Option.some))
        (Equiv.ofInjective Option.some (Option.some_injective ι)) =
      grsCode α (fun i ↦ v (some i)) (k - 1) := by
  ext y
  rw [mem_reindex, mem_grsCode]
  simp only [mem_shorten, mem_extGrsCode]
  constructor
  · rintro ⟨z, ⟨x, ⟨f, hf, hnone, hsome⟩, hx0, hxz⟩, hzy⟩
    have hcoeff0 : f.coeff (k - 1) = 0 :=
      (Units.mul_right_eq_zero (v none)).mp ((hx0 none (by simp)).symm.trans hnone.symm).symm
    refine ⟨f, mem_degreeLT_sub_one_of_coeff_eq_zero hf hcoeff0, fun i ↦ ?_⟩
    rw [hsome i, hxz ⟨some i, Set.mem_range_self i⟩, ← hzy i]
    simp
  · rintro ⟨f, hf', hfy⟩
    have hf : f ∈ Polynomial.degreeLT K k :=
      Polynomial.mem_degreeLT.mpr ((Polynomial.mem_degreeLT.mp hf').trans_le
        (Nat.cast_le.mpr (Nat.sub_le k 1)))
    have hcoeff0 : f.coeff (k - 1) = 0 := by
      by_cases hk0 : k = 0
      · subst hk0; simp [eq_zero_of_mem_degreeLT_zero hf']
      · exact Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hf')
    let x : Option ι → K := extGrsEvalLinearMap α v k ⟨f, hf⟩
    refine ⟨fun j ↦ x j.1, ⟨x, ⟨f, hf, rfl, fun _ ↦ rfl⟩, fun j hj ↦ ?_, fun _ ↦ rfl⟩,
      fun i ↦ ?_⟩
    · cases j with
      | none => simp [x, hcoeff0]
      | some i => exact absurd (Set.mem_range_self i) hj
    · simpa [x] using hfy i

/-- Puncturing `extReedSolomonCode α k` onto `Set.range Option.some` and reindexing recovers
`reedSolomonCode α k`. -/
theorem reindex_puncture_extReedSolomonCode (α : ι → K) (k : ℕ) :
    reindex (puncture (extReedSolomonCode α k) (Set.range Option.some))
        (Equiv.ofInjective Option.some (Option.some_injective ι)) =
      reedSolomonCode α k := by
  rw [extReedSolomonCode_def, reedSolomonCode_def]
  exact reindex_puncture_extGrsCode α 1 k

/-- Shortening `extReedSolomonCode α k` onto `Set.range Option.some` and reindexing recovers
`reedSolomonCode α (k - 1)`. -/
theorem reindex_shorten_extReedSolomonCode (α : ι → K) (k : ℕ) :
    reindex (shorten (extReedSolomonCode α k) (Set.range Option.some))
        (Equiv.ofInjective Option.some (Option.some_injective ι)) =
      reedSolomonCode α (k - 1) := by
  rw [extReedSolomonCode_def, reedSolomonCode_def]
  exact reindex_shorten_extGrsCode α 1 k

end PunctureAndShorten

/-! ### Vandermonde parity-check matrices and Euclidean duality -/

section VandermondeChecksAndEuclideanDual

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Truncated `(n - 1) × n` Vandermonde parity-check matrix `A(α)` with entries `α_i ^ r`
(`0 ≤ r < Fintype.card ι - 1`). -/
def vandermondeCheck (α : ι → K) : Matrix (Fin (Fintype.card ι - 1)) ι K :=
  fun r i ↦ α i ^ (r : ℕ)

/-- Entry evaluation of `vandermondeCheck`. -/
@[simp, grind =]
theorem vandermondeCheck_apply (α : ι → K) (r : Fin (Fintype.card ι - 1)) (i : ι) :
    vandermondeCheck α r i = α i ^ (r : ℕ) := by
  rfl

/-- Extended `n × (n + 1)` Vandermonde parity-check matrix `A_∞(α)` with entries `α_i ^ r` on
`Option.some i` and `δ_{r, n - 1}` on `Option.none`. -/
def extVandermondeCheck (α : ι → K) : Matrix (Fin (Fintype.card ι)) (Option ι) K :=
  fun r p ↦ match p with
    | some i => α i ^ (r : ℕ)
    | none => if (r : ℕ) = Fintype.card ι - 1 then 1 else 0

/-- Entry of `extVandermondeCheck` at `Option.some i`. -/
@[simp, grind =]
theorem extVandermondeCheck_apply_some (α : ι → K) (r : Fin (Fintype.card ι)) (i : ι) :
    extVandermondeCheck α r (some i) = α i ^ (r : ℕ) := by
  rfl

/-- Entry of `extVandermondeCheck` at `Option.none`. -/
@[simp, grind =]
theorem extVandermondeCheck_apply_none (α : ι → K) (r : Fin (Fintype.card ι)) :
    extVandermondeCheck α r none = if (r : ℕ) = Fintype.card ι - 1 then 1 else 0 := by
  rfl

/-- Extended nodal weight unit `extNodalUnit hα : Option ι → Kˣ` equal to `grsNodalUnit hα i` on
`Option.some i` and `-1` on `Option.none`. -/
def extNodalUnit {α : ι → K} (hα : Function.Injective α) : Option ι → Kˣ
  | some i => grsNodalUnit hα i
  | none => -1

/-- Evaluation of `extNodalUnit` at `Option.some i`. -/
@[simp]
theorem extNodalUnit_some {α : ι → K} (hα : Function.Injective α) (i : ι) :
    extNodalUnit hα (some i) = grsNodalUnit hα i := by
  rfl

/-- Evaluation of `extNodalUnit` at `Option.none`. -/
@[simp]
theorem extNodalUnit_none {α : ι → K} (hα : Function.Injective α) :
    extNodalUnit hα none = -1 := by
  rfl

/-- `vandermondeCheck α` equals `grsVandermonde α 1 (Fintype.card ι - 1)`. -/
theorem vandermondeCheck_eq_grsVandermonde (α : ι → K) :
    vandermondeCheck α = grsVandermonde α 1 (Fintype.card ι - 1) := by
  ext r i
  simp [vandermondeCheck, grsVandermonde_apply]

/-- Right kernel of `vandermondeCheck α` (`1 ≤ Fintype.card ι`) is spanned by `grsNodalUnit hα`. -/
theorem ker_vandermondeCheck_eq_span {α : ι → K} (hα : Function.Injective α)
    (hn : 1 ≤ Fintype.card ι) :
    LinearMap.ker (vandermondeCheck α).mulVecLin =
      Submodule.span K {fun i ↦ (grsNodalUnit hα i : K)} := by
  rw [Matrix.ker_mulVecLin_eq_euclideanDual_range, vandermondeCheck_eq_grsVandermonde,
    ← Matrix.generatedBy_def, generatedBy_grsVandermonde, ← reedSolomonCode_def,
    euclideanDual_reedSolomonCode hα (Nat.sub_le _ 1)]
  have hsub : Fintype.card ι - (Fintype.card ι - 1) = 1 := by omega
  rw [hsub]
  ext x
  rw [mem_grsCode, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨f, hf, hfx⟩
    have hdeg0 : f = Polynomial.C (f.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (degree_le_of_mem_degreeLT_succ hf)
    refine ⟨f.coeff 0, ?_⟩
    ext i
    have hi := hfx i
    rw [hdeg0, Polynomial.eval_C, mul_comm] at hi
    exact hi
  · rintro ⟨c, rfl⟩
    refine ⟨Polynomial.C c, ?_, fun i ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT, Nat.cast_one]
      exact (Polynomial.degree_C_le).trans_lt (by decide)
    · simp [mul_comm]

/-- When `1 ≤ Fintype.card ι`, `LinearMap.ker (vandermondeCheck α).mulVecLin` has dimension `1`. -/
theorem finrank_ker_vandermondeCheck {α : ι → K} (hα : Function.Injective α)
    (hn : 1 ≤ Fintype.card ι) :
    Module.finrank K (LinearMap.ker (vandermondeCheck α).mulVecLin) = 1 := by
  rw [ker_vandermondeCheck_eq_span hα hn]
  have ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp hn
  refine finrank_span_singleton fun h0 ↦ (grsNodalUnit hα i₀).ne_zero (congrFun h0 i₀)

/-- Every nonzero vector `c` in `ker (vandermondeCheck α)` has all coordinates nonzero and equals a
nonzero scalar multiple of `grsNodalUnit hα`. -/
theorem eq_smul_grsNodalUnit_of_vandermondeCheck_mulVec_eq_zero {α : ι → K}
    (hα : Function.Injective α) {c : ι → K} (hc_ne : c ≠ 0)
    (hc_ker : vandermondeCheck α *ᵥ c = 0) :
    ∃ μ : Kˣ, ∀ i : ι, c i = (μ : K) * (grsNodalUnit hα i : K) := by
  have hn : 1 ≤ Fintype.card ι := by
    by_contra h0
    have he : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    exact hc_ne (Subsingleton.elim _ _)
  have hmem : c ∈ LinearMap.ker (vandermondeCheck α).mulVecLin := by
    rwa [LinearMap.mem_ker, mulVecLin_apply]
  rw [ker_vandermondeCheck_eq_span hα hn, Submodule.mem_span_singleton] at hmem
  obtain ⟨m, rfl⟩ := hmem
  have hm : m ≠ 0 := fun h ↦ hc_ne (by simp [h])
  exact ⟨Units.mk0 m hm, fun _ ↦ rfl⟩

/-- Every nonzero vector `c` solving `vandermondeCheck α *ᵥ c = 0` has `c i ≠ 0` for all `i`. -/
theorem coord_ne_zero_of_vandermondeCheck_mulVec_eq_zero {α : ι → K} (hα : Function.Injective α)
    {c : ι → K} (hc_ne : c ≠ 0) (hc_ker : vandermondeCheck α *ᵥ c = 0) (i : ι) :
    c i ≠ 0 := by
  obtain ⟨μ, hμ⟩ := eq_smul_grsNodalUnit_of_vandermondeCheck_mulVec_eq_zero hα hc_ne hc_ker
  rw [hμ i]
  exact mul_ne_zero μ.ne_zero (grsNodalUnit hα i).ne_zero

/-- **Euclidean dual of `grsCode` from any nonzero `vandermondeCheck` solution**: if `c ≠ 0` solves
`vandermondeCheck α *ᵥ c = 0` and `u : ι → Kˣ` satisfies `(u i : K) = (v i : K)⁻¹ * c i`, then
`(grsCode α v k).euclideanDual = grsCode α u (Fintype.card ι - k)`. -/
theorem euclideanDual_grsCode_of_vandermondeCheck_ker {α : ι → K} (hα : Function.Injective α)
    (v u : ι → Kˣ) {c : ι → K} (hc_ne : c ≠ 0) (hc_ker : vandermondeCheck α *ᵥ c = 0)
    (hu : ∀ i, (u i : K) = ((v i)⁻¹ : Kˣ) * c i) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Submodule.euclideanDual (grsCode α v k) = grsCode α u (Fintype.card ι - k) := by
  obtain ⟨μ, hμ⟩ := eq_smul_grsNodalUnit_of_vandermondeCheck_mulVec_eq_zero hα hc_ne hc_ker
  have hu_eq : u = fun i ↦ μ * grsDualMultiplier hα v i := by
    ext i
    rw [hu i, hμ i, Units.val_mul, coe_grsDualMultiplier]
    ring
  rw [euclideanDual_grsCode hα v hk, hu_eq, grsCode_mul_const]

/-- Top-degree Lagrange identity: for injective `α : ι → K` and `1 ≤ Fintype.card ι`,
`∑ i : ι, (grsNodalUnit hα i : K) * α i ^ (Fintype.card ι - 1) = 1`. -/
theorem sum_grsNodalUnit_mul_pow_card_sub_one {α : ι → K} (hα : Function.Injective α)
    (hn : 1 ≤ Fintype.card ι) :
    ∑ i : ι, (grsNodalUnit hα i : K) * α i ^ (Fintype.card ι - 1) = 1 := by
  classical
  let m := Fintype.card ι - 1
  have hlt : (X ^ m : K[X]).degree < ↑(Finset.univ : Finset ι).card := by
    rw [Finset.card_univ, Polynomial.degree_X_pow]
    exact_mod_cast (by omega : m < Fintype.card ι)
  have hsum := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn hlt
  rw [Finset.card_univ] at hsum
  change (X ^ m : K[X]).coeff m = _ at hsum
  rw [Polynomial.coeff_X_pow_self] at hsum
  refine Eq.trans ?_ hsum.symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_grsNodalUnit, div_eq_mul_inv, Polynomial.eval_pow, Polynomial.eval_X, mul_comm,
    Finset.prod_inv_distrib]

/-- `extNodalUnit hα` belongs to the right kernel of `extVandermondeCheck α`. -/
theorem extVandermondeCheck_mulVec_extNodalUnit {α : ι → K} (hα : Function.Injective α) :
    extVandermondeCheck α *ᵥ (fun p ↦ (extNodalUnit hα p : K)) = 0 := by
  ext ⟨r, hr⟩
  simp only [mulVec, dotProduct, Fintype.sum_option, extVandermondeCheck_apply_none,
    extNodalUnit_none, Units.val_neg, Units.val_one, extVandermondeCheck_apply_some,
    extNodalUnit_some, Pi.zero_apply]
  have hn : 1 ≤ Fintype.card ι := by omega
  by_cases htop : r = Fintype.card ι - 1
  · subst htop
    simp only [↓reduceIte, one_mul]
    have h1 := sum_grsNodalUnit_mul_pow_card_sub_one hα hn
    have hcomm : (∑ x : ι, α x ^ (Fintype.card ι - 1) * (grsNodalUnit hα x : K)) =
        ∑ x : ι, (grsNodalUnit hα x : K) * α x ^ (Fintype.card ι - 1) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, h1, neg_add_cancel]
  · simp only [htop, ↓reduceIte, zero_mul, zero_add]
    have hdeg : (X ^ r : K[X]).degree < ↑(Fintype.card ι - 1) := by
      rw [Polynomial.degree_X_pow]
      exact_mod_cast (by omega : r < Fintype.card ι - 1)
    have h0 := sum_grsNodalUnit_mul_eval_eq_zero hα hdeg
    simpa [Polynomial.eval_pow, Polynomial.eval_X, mul_comm] using h0

/-- Right kernel of `extVandermondeCheck α` is spanned by `extNodalUnit hα`. -/
theorem ker_extVandermondeCheck_eq_span {α : ι → K} (hα : Function.Injective α) :
    LinearMap.ker (extVandermondeCheck α).mulVecLin =
      Submodule.span K {fun p ↦ (extNodalUnit hα p : K)} := by
  refine le_antisymm ?_ ?_
  · intro c hc
    rw [LinearMap.mem_ker, mulVecLin_apply] at hc
    let μ : K := -c none
    let w : Option ι → K := fun p ↦ (extNodalUnit hα p : K)
    suffices hc_eq : c = μ • w by
      rw [hc_eq]
      exact Submodule.mem_span_singleton.mpr ⟨μ, rfl⟩
    have hdiff_ker : extVandermondeCheck α *ᵥ (c - μ • w) = 0 := by
      rw [mulVec_sub, mulVec_smul, hc, extVandermondeCheck_mulVec_extNodalUnit hα, smul_zero,
        sub_zero]
    have hnone0 : (c - μ • w) none = 0 := by simp [μ, w]
    let d : ι → K := fun i ↦ (c - μ • w) (some i)
    have hd_orth : d ∈ Submodule.euclideanDual (reedSolomonCode α (Fintype.card ι)) := by
      rw [reedSolomonCode_def, ← generatedBy_grsVandermonde, Matrix.generatedBy_def,
        ← Matrix.ker_mulVecLin_eq_euclideanDual_range, LinearMap.mem_ker, mulVecLin_apply]
      ext r
      have hr := congrFun hdiff_ker r
      simp only [mulVec, dotProduct, Fintype.sum_option, hnone0, mul_zero, zero_add,
        extVandermondeCheck_apply_some, grsVandermonde_apply, Pi.one_apply, Units.val_one, one_mul,
        Pi.zero_apply] at hr ⊢
      exact hr
    rw [reedSolomonCode_eq_top_of_card_le hα le_rfl, Submodule.euclideanDual_top_eq_bot,
      Submodule.mem_bot] at hd_orth
    ext (_ | i)
    · exact sub_eq_zero.mp hnone0
    · exact sub_eq_zero.mp (congrFun hd_orth i)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, mulVecLin_apply]
    exact extVandermondeCheck_mulVec_extNodalUnit hα

/-- `LinearMap.ker (extVandermondeCheck α).mulVecLin` has dimension `1`. -/
theorem finrank_ker_extVandermondeCheck {α : ι → K} (hα : Function.Injective α) :
    Module.finrank K (LinearMap.ker (extVandermondeCheck α).mulVecLin) = 1 := by
  rw [ker_extVandermondeCheck_eq_span hα]
  refine finrank_span_singleton fun h0 ↦ ?_
  have hnone := congrFun h0 none
  simp at hnone

/-- Every nonzero vector `c` solving `extVandermondeCheck α *ᵥ c = 0` is a nonzero scalar multiple
of `extNodalUnit hα`. -/
theorem eq_smul_extNodalUnit_of_extVandermondeCheck_mulVec_eq_zero {α : ι → K}
    (hα : Function.Injective α) {c : Option ι → K} (hc_ne : c ≠ 0)
    (hc_ker : extVandermondeCheck α *ᵥ c = 0) :
    ∃ μ : Kˣ, ∀ p : Option ι, c p = (μ : K) * (extNodalUnit hα p : K) := by
  have hmem : c ∈ LinearMap.ker (extVandermondeCheck α).mulVecLin := by
    rwa [LinearMap.mem_ker, mulVecLin_apply]
  rw [ker_extVandermondeCheck_eq_span hα, Submodule.mem_span_singleton] at hmem
  obtain ⟨m, rfl⟩ := hmem
  have hm : m ≠ 0 := fun h ↦ hc_ne (by simp [h])
  exact ⟨Units.mk0 m hm, fun _ ↦ rfl⟩

/-- Every nonzero vector `c` solving `extVandermondeCheck α *ᵥ c = 0` has `c p ≠ 0` for all `p`. -/
theorem coord_ne_zero_of_extVandermondeCheck_mulVec_eq_zero {α : ι → K}
    (hα : Function.Injective α) {c : Option ι → K} (hc_ne : c ≠ 0)
    (hc_ker : extVandermondeCheck α *ᵥ c = 0) (p : Option ι) :
    c p ≠ 0 := by
  obtain ⟨μ, hμ⟩ := eq_smul_extNodalUnit_of_extVandermondeCheck_mulVec_eq_zero hα hc_ne hc_ker
  rw [hμ p]
  exact mul_ne_zero μ.ne_zero (extNodalUnit hα p).ne_zero

/-- **Euclidean dual of `extGrsCode` from an `extVandermondeCheck` solution**: if `c`
solves `extVandermondeCheck α *ᵥ c = 0` and `(u p : K) = (v p : K)⁻¹ * c p`, then
`(extGrsCode α v k).euclideanDual = extGrsCode α u (Fintype.card ι + 1 - k)`. -/
theorem euclideanDual_extGrsCode_of_extVandermondeCheck_ker {α : ι → K}
    (hα : Function.Injective α) (v u : Option ι → Kˣ) {c : Option ι → K}
    (hc_ker : extVandermondeCheck α *ᵥ c = 0)
    (hu : ∀ p, (u p : K) = ((v p)⁻¹ : Kˣ) * c p) {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Submodule.euclideanDual (extGrsCode α v k) = extGrsCode α u (Fintype.card ι + 1 - k) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [extGrsCode_zero, Submodule.euclideanDual_bot_eq_top, Nat.sub_zero,
      extGrsCode_eq_top_of_card_add_one hα u]
  · by_cases hktop : k = Fintype.card ι + 1
    · subst hktop
      rw [extGrsCode_eq_top_of_card_add_one hα v, Submodule.euclideanDual_top_eq_bot,
        Nat.sub_self, extGrsCode_zero]
    · have hk1 : 1 ≤ k := by omega
      have hnk1 : 1 ≤ Fintype.card ι + 1 - k := by omega
      have hn1 : 1 ≤ Fintype.card ι := by omega
      have hle : extGrsCode α u (Fintype.card ι + 1 - k) ≤
          Submodule.euclideanDual (extGrsCode α v k) := by
        intro y hy
        rw [Submodule.mem_euclideanDual]
        intro x hx
        rw [mem_extGrsCode] at hx hy
        obtain ⟨f, hf, hfn, hfs⟩ := hx
        obtain ⟨g, hg, hgn, hgs⟩ := hy
        have hdot : x ⬝ᵥ y = ∑ i : ι, c (some i) * (f * g).eval (α i) +
            c none * (f.coeff (k - 1) * g.coeff (Fintype.card ι - k)) := by
          simp only [dotProduct, Fintype.sum_option]
          have h0 : x none * y none =
              c none * (f.coeff (k - 1) * g.coeff (Fintype.card ι - k)) := by
            have hsub : Fintype.card ι + 1 - k - 1 = Fintype.card ι - k := by omega
            rw [hsub] at hgn
            rw [← hfn, ← hgn, hu none]
            have hv0 : (v none : K) * ((v none)⁻¹ : Kˣ) = 1 := Units.mul_inv (v none)
            calc ((v none : K) * f.coeff (k - 1)) * ((((v none)⁻¹ : Kˣ) * c none) *
                  g.coeff (Fintype.card ι - k))
                = ((v none : K) * ((v none)⁻¹ : Kˣ)) * c none *
                  (f.coeff (k - 1) * g.coeff (Fintype.card ι - k)) := by ring
              _ = c none * (f.coeff (k - 1) * g.coeff (Fintype.card ι - k)) := by
                  rw [hv0, one_mul]
          have hs : (∑ i : ι, x (some i) * y (some i)) =
              ∑ i : ι, c (some i) * (f * g).eval (α i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← hfs i, ← hgs i, hu (some i), Polynomial.eval_mul]
            have hvi : (v (some i) : K) * ((v (some i))⁻¹ : Kˣ) = 1 := Units.mul_inv (v (some i))
            calc ((v (some i) : K) * f.eval (α i)) * ((((v (some i))⁻¹ : Kˣ) * c (some i)) *
                  g.eval (α i))
                = ((v (some i) : K) * ((v (some i))⁻¹ : Kˣ)) * c (some i) *
                  (f.eval (α i) * g.eval (α i)) := by ring
              _ = c (some i) * (f.eval (α i) * g.eval (α i)) := by rw [hvi, one_mul]
          rw [h0, hs, add_comm]
        have hfg_deg : f * g ∈ Polynomial.degreeLT K (Fintype.card ι) := by
          rw [Polynomial.mem_degreeLT] at hf hg ⊢
          by_cases hfg0 : f * g = 0
          · rw [hfg0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg0
            have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg0
            rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hf
            rw [Polynomial.degree_eq_natDegree hg0, Nat.cast_lt] at hg
            rw [Polynomial.degree_eq_natDegree hfg0, Polynomial.natDegree_mul hf0 hg0, Nat.cast_lt]
            omega
        have htop_coeff : (f * g).coeff (Fintype.card ι - 1) =
            f.coeff (k - 1) * g.coeff (Fintype.card ι - k) := by
          have heq_idx : Fintype.card ι - 1 = (k - 1) + (Fintype.card ι - k) := by omega
          rw [heq_idx, Polynomial.coeff_mul]
          rw [Finset.sum_eq_single (k - 1, Fintype.card ι - k)]
          · rintro ⟨a, b⟩ hab hne
            rw [Finset.mem_antidiagonal] at hab
            by_cases ha : k ≤ a
            · have hf_zero : f.coeff a = 0 := Polynomial.coeff_eq_zero_of_degree_lt
                ((Polynomial.mem_degreeLT.mp hf).trans_le (Nat.cast_le.mpr ha))
              rw [hf_zero, zero_mul]
            · have hb : Fintype.card ι + 1 - k ≤ b := by
                have hne' : a ≠ k - 1 := fun h ↦ hne (Prod.ext h (by omega))
                omega
              have hg_zero : g.coeff b = 0 := Polynomial.coeff_eq_zero_of_degree_lt
                ((Polynomial.mem_degreeLT.mp hg).trans_le (Nat.cast_le.mpr hb))
              rw [hg_zero, mul_zero]
          · simp
        have hpoly_sum : ∑ i : ι, c (some i) * (f * g).eval (α i) =
            ∑ r : Fin (Fintype.card ι), (f * g).coeff r * ∑ i : ι, α i ^ (r : ℕ) * c (some i) := by
          have heval : ∀ i : ι, (f * g).eval (α i) =
              ∑ r ∈ range (Fintype.card ι), (f * g).coeff r * α i ^ r := by
            intro i
            rw [Polynomial.eval_eq_sum_range' (natDegree_lt_of_mem_degreeLT hfg_deg hn1)]
          simp_rw [heval, Finset.mul_sum]
          rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hdot, hpoly_sum, ← htop_coeff]
        let r_last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
        have hker_row : ∀ r : Fin (Fintype.card ι),
            (if (r : ℕ) = Fintype.card ι - 1 then 1 else 0) * c none +
              ∑ i : ι, α i ^ (r : ℕ) * c (some i) = 0 := by
          intro r
          have hr := congrFun hc_ker r
          simpa [mulVec, dotProduct, Fintype.sum_option] using hr
        calc (∑ r : Fin (Fintype.card ι), (f * g).coeff r * ∑ i : ι, α i ^ (r : ℕ) * c (some i)) +
              c none * (f * g).coeff (Fintype.card ι - 1)
            = ∑ r : Fin (Fintype.card ι), (f * g).coeff r *
                ((if (r : ℕ) = Fintype.card ι - 1 then 1 else 0) * c none +
                  ∑ i : ι, α i ^ (r : ℕ) * c (some i)) := by
                rw [Finset.sum_congr rfl fun r _ ↦ mul_add _ _ _, Finset.sum_add_distrib, add_comm]
                congr 1
                rw [Finset.sum_eq_single r_last]
                · simp [r_last, mul_comm]
                · intro r _ hne
                  have hr_ne : (r : ℕ) ≠ Fintype.card ι - 1 := fun h ↦ hne (Fin.ext h)
                  simp [hr_ne]
                · simp
          _ = 0 := by simp only [hker_row, mul_zero, Finset.sum_const_zero]
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hsum_dual := Submodule.finrank_add_finrank_euclideanDual (extGrsCode α v k)
      rw [finrank_extGrsCode hα v hk, Fintype.card_option] at hsum_dual
      rw [finrank_extGrsCode hα u (by omega)]
      omega

end VandermondeChecksAndEuclideanDual

/-! ### Existence of MDS codes up to length `q + 1` -/

section MDSExistence

/-- Over any finite field `K` of cardinality `q`, for all parameters `1 ≤ ρ ≤ d ≤ q + 1`, there
exists an MDS linear code `C : LinearCode K (Fin d)` with minimum Hamming distance `ρ`. -/
theorem exists_linearCode_isMDS_of_card_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q d ρ : ℕ}
    (hq : Fintype.card K = q) (hρ : 1 ≤ ρ) (hρd : ρ ≤ d) (hdq : d ≤ q + 1) :
    ∃ C : LinearCode K (Fin d), IsMDS C ∧ (C : Set (Fin d → K)).hammingMinDist = ρ := by
  let k : ℕ := d + 1 - ρ
  have hk1 : 1 ≤ k := by omega
  by_cases hd_le : d ≤ q
  · let α : Fin d → K := (Fintype.equivFin K).symm ∘ Fin.castLE (by omega : d ≤ Fintype.card K)
    have hα : Function.Injective α :=
      (Fintype.equivFin K).symm.injective.comp (Fin.castLE_injective _)
    have hk : k ≤ Fintype.card (Fin d) := by
      rw [Fintype.card_fin]
      omega
    refine ⟨reedSolomonCode α k, isMDS_reedSolomonCode hα hk1 hk, ?_⟩
    rw [hammingMinDist_reedSolomonCode hα hk1 hk, Fintype.card_fin]
    omega
  · have hd_eq : d = q + 1 := by omega
    have hk : k ≤ Fintype.card K + 1 := by omega
    let e : Fin d ≃ Option K := Fintype.equivOfCardEq (by simp [hq, hd_eq])
    refine ⟨reindex (extReedSolomonCode (id : K → K) k) e, ?_, ?_⟩
    · rw [isMDS_reindex_iff]
      exact isMDS_extReedSolomonCode Function.injective_id hk1 hk
    · rw [hammingMinDist_reindex, hammingMinDist_extReedSolomonCode Function.injective_id hk1 hk]
      omega

/-- For every prime power `q` and all `1 ≤ ρ ≤ d ≤ q + 1`, there exist a finite field `K` of
cardinality `q` and an MDS linear code `C : LinearCode K (Fin d)` of minimum distance `ρ`. -/
theorem exists_linearCode_isMDS_of_isPrimePow {q d ρ : ℕ}
    (hq : IsPrimePow q) (hρ : 1 ≤ ρ) (hρd : ρ ≤ d) (hdq : d ≤ q + 1) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (C : LinearCode K (Fin d)),
      Fintype.card K = q ∧ IsMDS C ∧ (C : Set (Fin d → K)).hammingMinDist = ρ := by
  classical
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  let _ : DecidableEq (GaloisField p n) := Classical.decEq (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  obtain ⟨C, hMDS, hdist⟩ := exists_linearCode_isMDS_of_card_eq hcard hρ hρd hdq
  exact ⟨GaloisField p n, inferInstance, inferInstance, inferInstance, C, hcard, hMDS, hdist⟩

end MDSExistence

/-! ### Concrete positive, non-monotonicity, and sharpness evaluations -/

section ConcreteEvaluations

section ZModPrime

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Full-alphabet extended Reed–Solomon code over `ZMod p` for any prime `p` and `1 ≤ k ≤ p + 1`
is MDS. -/
theorem isMDS_extReedSolomonCode_zmod_id {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ p + 1) :
    IsMDS (extReedSolomonCode (id : ZMod p → ZMod p) k) :=
  isMDS_extReedSolomonCode Function.injective_id hk1 (by simpa using hk)

end ZModPrime

section ZModTwo

/-- Local primality fact for `2` for the non-monotonicity counterexample. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Extended Reed–Solomon codes are **not** monotone in the degree bound `k`: over `ZMod 2` with
`α = id : Fin 2 → ZMod 2`, the all-ones word belongs to `extReedSolomonCode id 1` but not to
`extReedSolomonCode id 2`. -/
theorem not_extReedSolomonCode_mono_one_two :
    ¬ (extReedSolomonCode (@id (ZMod 2) : Fin 2 → ZMod 2) 1 ≤
        extReedSolomonCode (@id (ZMod 2) : Fin 2 → ZMod 2) 2) := by
  intro hle
  let x : Option (Fin 2) → ZMod 2 := fun _ ↦ 1
  have hx1 : x ∈ extReedSolomonCode (@id (ZMod 2) : Fin 2 → ZMod 2) 1 := by
    refine mem_extReedSolomonCode.mpr ⟨1, ?_, by simp [x], fun _ ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr (by omega)
    · rw [Polynomial.eval_one]
  obtain ⟨g, hg, hgnone, hgsome⟩ := mem_extReedSolomonCode.mp (hle hx1)
  have hg_eq := eq_C_add_C_mul_X_of_degree_lt_two (Polynomial.mem_degreeLT.mp hg)
  have hc1 : g.coeff 1 = 1 := by simpa [x] using hgnone
  have h0 : g.eval (0 : ZMod 2) = 1 := hgsome 0
  have h1 : g.eval (1 : ZMod 2) = 1 := hgsome 1
  have hc0 : g.coeff 0 = 1 := by rw [hg_eq] at h0; simpa using h0
  rw [hg_eq, hc0, hc1] at h1
  simp at h1

end ZModTwo

section ZModThree

/-- Local primality fact for `3` for concrete `[4, 2, 3]_3` and non-injective sharpness
evaluations over `ZMod 3`. -/
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Positive evaluation: the `[4, 2, 3]_3` extended Reed–Solomon code
`extReedSolomonCode (id : ZMod 3 → ZMod 3) 2` over `𝔽_3` is Maximum Distance Separable. -/
theorem isMDS_extReedSolomonCode_zmod_three :
    IsMDS (extReedSolomonCode (id : ZMod 3 → ZMod 3) 2) :=
  isMDS_extReedSolomonCode_zmod_id (by omega) (by omega)

/-- The `[4, 2, 3]_3` extended Reed–Solomon code `extReedSolomonCode (id : ZMod 3 → ZMod 3) 2` has
dimension `2` over `ZMod 3`. -/
theorem finrank_extReedSolomonCode_zmod_three :
    Module.finrank (ZMod 3) (extReedSolomonCode (id : ZMod 3 → ZMod 3) 2) = 2 :=
  finrank_extReedSolomonCode Function.injective_id (by simp)

/-- The `[4, 2, 3]_3` extended Reed–Solomon code `extReedSolomonCode (id : ZMod 3 → ZMod 3) 2` has
minimum Hamming distance `3`. -/
theorem hammingMinDist_extReedSolomonCode_zmod_three :
    (extReedSolomonCode (id : ZMod 3 → ZMod 3) 2 : Set (Option (ZMod 3) → ZMod 3)).hammingMinDist =
      3 :=
  hammingMinDist_extReedSolomonCode Function.injective_id (by omega) (by simp)

/-- Sharpness evaluation (injective encoding without MDS optimality): for the non-injective locus
`α = ![0, 0] : Fin 2 → ZMod 3` at `k = 2`, the evaluation map `extGrsEvalLinearMap α 1 2` is still
injective. -/
theorem injective_extGrsEvalLinearMap_zero_zero_two :
    Function.Injective (extGrsEvalLinearMap (![0, 0] : Fin 2 → ZMod 3) 1 2) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  have hfeq := eq_C_add_C_mul_X_of_degree_lt_two (Polynomial.mem_degreeLT.mp hf)
  have hc1 : f.coeff 1 = 0 := by simpa using congrFun h0 none
  have hc0 : f.coeff 0 = 0 := by
    have hs := congrFun h0 (some 0)
    simp only [extGrsEvalLinearMap_apply_some, Units.val_one, one_mul, Pi.one_apply,
      Pi.zero_apply] at hs
    rw [hfeq] at hs; simpa using hs
  change f = 0; rw [hfeq, hc0, hc1]; simp

/-- Sharpness evaluation (failure of MDS optimality under non-injective locus): for
`α = ![0, 0] : Fin 2 → ZMod 3`, `extReedSolomonCode α 2` has minimum Hamming distance `1` (instead
of `2`), attested by `f = X`. -/
theorem hammingMinDist_extReedSolomonCode_zero_zero_two :
    (extReedSolomonCode (![0, 0] : Fin 2 → ZMod 3) 2 :
      Set (Option (Fin 2) → ZMod 3)).hammingMinDist = 1 := by
  let C := extReedSolomonCode (![0, 0] : Fin 2 → ZMod 3) 2
  have hX_mem : (X : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) 2 :=
    Polynomial.mem_degreeLT.mpr
      ((Polynomial.degree_X (R := ZMod 3)).trans_lt (WithBot.coe_lt_coe.mpr (by omega)))
  let x : Option (Fin 2) → ZMod 3 := extGrsEvalLinearMap (![0, 0] : Fin 2 → ZMod 3) 1 2 ⟨X, hX_mem⟩
  have hxC : x ∈ C := ⟨⟨X, hX_mem⟩, rfl⟩
  have hx0 : x ≠ 0 := by
    intro h; have hnone : x none = 1 := by simp [x]
    rw [h, Pi.zero_apply] at hnone; exact zero_ne_one hnone
  have hxwt : hammingNorm x = 1 := by
    rw [hammingNorm]
    have hflt : (Finset.univ.filter fun j : Option (Fin 2) ↦ x j ≠ 0) = {none} := by
      ext j; cases j with | none => simp [x] | some i => fin_cases i <;> simp [x]
    rw [hflt, Finset.card_singleton]
  exact Nat.le_antisymm ((Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0).trans_eq hxwt)
    (Set.hammingMinDist_pos_iff.mpr ⟨0, C.zero_mem, x, hxC, hx0.symm⟩)

/-- Sharpness evaluation: `extReedSolomonCode (![0, 0] : Fin 2 → ZMod 3) 2` has dimension `2` and
minimum distance `1 ≠ 2`, so it is **not** MDS. -/
theorem not_isMDS_extReedSolomonCode_zero_zero_two :
    ¬ IsMDS (extReedSolomonCode (![0, 0] : Fin 2 → ZMod 3) 2) := by
  intro hmds
  have hdim :
      Module.finrank (ZMod 3) (extReedSolomonCode (![0, 0] : Fin 2 → ZMod 3) 2) = 2 := by
    rw [extReedSolomonCode_def, extGrsCode_def,
      LinearMap.finrank_range_of_inj injective_extGrsEvalLinearMap_zero_zero_two,
      (Polynomial.degreeLTEquiv (ZMod 3) 2).finrank_eq, Module.finrank_fin_fun]
  have hsum := hmds.finrank_add_hammingMinDist
  rw [hdim, hammingMinDist_extReedSolomonCode_zero_zero_two, Fintype.card_option,
    Fintype.card_fin] at hsum
  omega

/-- Sharpness evaluation (loss of injectivity at `k = n + 1`): for the non-injective locus
`α = ![0, 0] : Fin 2 → ZMod 3`, `extGrsEvalLinearMap α 1 3` annihilates `X` and is not
injective. -/
theorem not_injective_extGrsEvalLinearMap_zero_zero_three :
    ¬ Function.Injective (extGrsEvalLinearMap (![0, 0] : Fin 2 → ZMod 3) 1 3) := by
  intro hinj
  have hX_mem : (X : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) 3 :=
    Polynomial.mem_degreeLT.mpr
      ((Polynomial.degree_X (R := ZMod 3)).trans_lt (WithBot.coe_lt_coe.mpr (by omega)))
  have hmap : extGrsEvalLinearMap (![0, 0] : Fin 2 → ZMod 3) 1 3 ⟨X, hX_mem⟩ = 0 := by
    ext j; cases j with | none => simp [Polynomial.coeff_X] | some i => fin_cases i <;> simp
  exact Polynomial.X_ne_zero (congrArg Subtype.val (hinj (hmap.trans (map_zero _).symm)))

/-- Sharpness evaluation (rank collapse at `k = n + 1`): for `α = ![0, 0] : Fin 2 → ZMod 3`,
`extReedSolomonCode α 3` has dimension strictly less than `3`. -/
theorem finrank_extReedSolomonCode_zero_zero_three_lt :
    Module.finrank (ZMod 3) (extReedSolomonCode (![0, 0] : Fin 2 → ZMod 3) 3) < 3 := by
  have hlt : extReedSolomonCode (![0, 0] : Fin 2 → ZMod 3) 3 < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hmem : Pi.single (some (0 : Fin 2)) (1 : ZMod 3) ∈
        extReedSolomonCode (![0, 0] : Fin 2 → ZMod 3) 3 := by rw [htop]; trivial
    obtain ⟨f, -, -, hsome⟩ := mem_extReedSolomonCode.mp hmem
    have h0 : f.eval 0 = 1 := by simpa using hsome 0
    have h1 : f.eval 0 = 0 := by simpa using hsome 1
    exact one_ne_zero (h0.symm.trans h1)
  have hfin := Submodule.finrank_lt_finrank_of_lt hlt
  rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option,
    Fintype.card_fin] at hfin

end ZModThree

end ConcreteEvaluations

end PaperLib.InformationTheory
