/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Nonnegative Gauss Norm on Polynomials over Ultrametric Fields

This module defines the nonnegative-real-valued Gauss norm `polyGaussNNNorm` on `Polynomial K` for
a normed field `K` and establishes its basic properties, ultrametric triangle inequality,
attainment on the support, multiplicativity over ultrametric normed fields (Gauss's lemma), and
unit bound for polynomials with coefficients in a unit-bounded subring, all proved under standard
Lean axioms.

## Main definitions

* `PaperLib.NormedField.polyGaussNNNorm`: the `ℝ≥0`-valued Gauss norm
  `P.support.sup fun i ↦ ‖P.coeff i‖₊` on `Polynomial K`.

## Main results

* `PaperLib.NormedField.polyGaussNNNorm_zero`, `PaperLib.NormedField.polyGaussNNNorm_one`,
  `PaperLib.NormedField.polyGaussNNNorm_X`: values on `0`, `1`, and `X`.
* `PaperLib.NormedField.polyGaussNNNorm_coeff_le`, `PaperLib.NormedField.polyGaussNNNorm_le_iff`,
  `PaperLib.NormedField.polyGaussNNNorm_eq_zero_iff`: coefficient bounds and nondegeneracy.
* `PaperLib.NormedField.polyGaussNNNorm_neg`, `PaperLib.NormedField.polyGaussNNNorm_add_le`:
  negation invariance and the ultrametric triangle inequality.
* `PaperLib.NormedField.polyGaussNNNorm_exists_coeff`: attainment of the Gauss norm at a
  coefficient in `P.support` when `P ≠ 0`.
* `PaperLib.NormedField.polyGaussNNNorm_mul`: Gauss's lemma,
  `polyGaussNNNorm (P * Q) = polyGaussNNNorm P * polyGaussNNNorm Q`.
* `PaperLib.NormedField.polyGaussNNNorm_map_le_one`: unit Gauss norm bound for polynomials mapped
  from a subring `R ≤ K` contained in the closed unit ball.

## References

* S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis*, Grundlehren der
  mathematischen Wissenschaften 261, Springer, 1984, DOI `10.1007/978-3-642-52229-1`.
-/

public section

noncomputable section

open scoped NNReal

namespace PaperLib.NormedField

universe u

section NormedField

variable {K : Type u} [NormedField K]

/-- The nonnegative Gauss norm of a polynomial `P : Polynomial K` over a normed field, defined as
the supremum of `‖P.coeff i‖₊` over `i ∈ P.support`. -/
@[expose] def polyGaussNNNorm (P : Polynomial K) : ℝ≥0 :=
  P.support.sup fun i ↦ ‖P.coeff i‖₊

/-- The Gauss norm of the zero polynomial is `0`. -/
@[simp]
theorem polyGaussNNNorm_zero : polyGaussNNNorm (0 : Polynomial K) = 0 := by
  simp [polyGaussNNNorm]

/-- Every coefficient norm `‖P.coeff i‖₊` is bounded above by `polyGaussNNNorm P`. -/
theorem polyGaussNNNorm_coeff_le (P : Polynomial K) (i : ℕ) :
    ‖P.coeff i‖₊ ≤ polyGaussNNNorm P := by
  by_cases hi : i ∈ P.support
  · exact Finset.le_sup (f := fun j ↦ ‖P.coeff j‖₊) hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    simp

/-- `polyGaussNNNorm P ≤ c` holds if and only if every coefficient norm `‖P.coeff i‖₊` is at
most `c`. -/
theorem polyGaussNNNorm_le_iff (P : Polynomial K) (c : ℝ≥0) :
    polyGaussNNNorm P ≤ c ↔ ∀ i : ℕ, ‖P.coeff i‖₊ ≤ c :=
  ⟨fun h i ↦ (polyGaussNNNorm_coeff_le P i).trans h, fun h ↦ Finset.sup_le fun i _ ↦ h i⟩

/-- The Gauss norm of the constant polynomial `1` is `1`. -/
@[simp]
theorem polyGaussNNNorm_one : polyGaussNNNorm (1 : Polynomial K) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [polyGaussNNNorm_le_iff]
    intro i
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  · simpa using polyGaussNNNorm_coeff_le (1 : Polynomial K) 0

/-- The Gauss norm of the indeterminate `Polynomial.X` is `1`. -/
theorem polyGaussNNNorm_X : polyGaussNNNorm (Polynomial.X : Polynomial K) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [polyGaussNNNorm_le_iff]
    intro i
    rw [Polynomial.coeff_X]
    split_ifs <;> simp
  · simpa using polyGaussNNNorm_coeff_le (Polynomial.X : Polynomial K) 1

/-- The Gauss norm of `P` vanishes if and only if `P = 0`. -/
theorem polyGaussNNNorm_eq_zero_iff (P : Polynomial K) :
    polyGaussNNNorm P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_),
    fun h ↦ h ▸ polyGaussNNNorm_zero⟩
  have hle : ‖P.coeff i‖₊ ≤ 0 := h ▸ polyGaussNNNorm_coeff_le P i
  exact nnNorm_eq_zero.mp (nonpos_iff_eq_zero.mp hle)

/-- Negating a polynomial preserves its Gauss norm. -/
@[simp]
theorem polyGaussNNNorm_neg (P : Polynomial K) :
    polyGaussNNNorm (-P) = polyGaussNNNorm P := by
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
  · simpa using polyGaussNNNorm_coeff_le P i
  · simpa using polyGaussNNNorm_coeff_le (-P) i

/-- Every nonzero polynomial attains its Gauss norm at some coefficient index in `P.support`. -/
theorem polyGaussNNNorm_exists_coeff {P : Polynomial K} (hP : P ≠ 0) :
    ∃ i ∈ P.support, ‖P.coeff i‖₊ = polyGaussNNNorm P := by
  obtain ⟨i, hi, heq⟩ :=
    Finset.exists_mem_eq_sup P.support (Polynomial.support_nonempty.mpr hP) fun j ↦ ‖P.coeff j‖₊
  exact ⟨i, hi, heq.symm⟩

/-- Any polynomial over a subring `R ≤ K` whose elements all have norm at most `1` maps to a
polynomial over `K` with Gauss norm at most `1`. -/
theorem polyGaussNNNorm_map_le_one (R : Subring K) (hR : ∀ x ∈ R, ‖x‖ ≤ 1)
    (P : Polynomial R) :
    polyGaussNNNorm (P.map R.subtype) ≤ 1 := by
  rw [polyGaussNNNorm_le_iff]
  intro i
  rw [Polynomial.coeff_map]
  exact_mod_cast hR (P.coeff i : K) (P.coeff i).property

private lemma exists_min_index_polyGaussNNNorm {P : Polynomial K} (hP : P ≠ 0) :
    ∃ i₀ ∈ P.support,
      ‖P.coeff i₀‖₊ = polyGaussNNNorm P ∧ ∀ i < i₀, ‖P.coeff i‖₊ < polyGaussNNNorm P := by
  classical
  let s : Finset ℕ := P.support.filter fun i ↦ ‖P.coeff i‖₊ = polyGaussNNNorm P
  have hs_ne : s.Nonempty := by
    obtain ⟨i, hi, heq⟩ := polyGaussNNNorm_exists_coeff hP
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq⟩⟩
  let i₀ := s.min' hs_ne
  have hi₀_mem : i₀ ∈ s := Finset.min'_mem s hs_ne
  have hi₀_supp : i₀ ∈ P.support := (Finset.mem_filter.mp hi₀_mem).1
  have hi₀_eq : ‖P.coeff i₀‖₊ = polyGaussNNNorm P := (Finset.mem_filter.mp hi₀_mem).2
  refine ⟨i₀, hi₀_supp, hi₀_eq, fun i hi ↦ ?_⟩
  refine lt_of_le_of_ne (polyGaussNNNorm_coeff_le P i) fun h_eq ↦ ?_
  have hP_pos : polyGaussNNNorm P ≠ 0 := (polyGaussNNNorm_eq_zero_iff P).not.mpr hP
  have hi_supp : i ∈ P.support := Polynomial.mem_support_iff.mpr fun h0 ↦ by
    rw [h0, nnNorm_zero] at h_eq
    exact hP_pos h_eq.symm
  have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨hi_supp, h_eq⟩
  exact absurd (Finset.min'_le s i hi_mem) (not_le_of_gt hi)

end NormedField

section Ultrametric

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

/-- Strong triangle inequality for the Gauss norm:
`polyGaussNNNorm (P + Q) ≤ max (polyGaussNNNorm P) (polyGaussNNNorm Q)`. -/
theorem polyGaussNNNorm_add_le (P Q : Polynomial K) :
    polyGaussNNNorm (P + Q) ≤ max (polyGaussNNNorm P) (polyGaussNNNorm Q) := by
  rw [polyGaussNNNorm_le_iff]
  intro i
  rw [Polynomial.coeff_add]
  have hadd : ‖P.coeff i + Q.coeff i‖₊ ≤ max ‖P.coeff i‖₊ ‖Q.coeff i‖₊ := by
    exact_mod_cast IsUltrametricDist.norm_add_le_max (P.coeff i) (Q.coeff i)
  exact hadd.trans (max_le_max (polyGaussNNNorm_coeff_le P i) (polyGaussNNNorm_coeff_le Q i))

private lemma nnnorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    ‖∑ i ∈ s, f i‖₊ ≤ s.sup fun i ↦ ‖f i‖₊ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    have hadd : ‖f a + ∑ i ∈ s, f i‖₊ ≤ max ‖f a‖₊ ‖∑ i ∈ s, f i‖₊ := by
      exact_mod_cast IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)
    exact hadd.trans (max_le_max le_rfl ih)

private lemma nnnorm_finset_sum_lt {ι : Type*} (s : Finset ι) (f : ι → K) {c : ℝ≥0}
    (hc : 0 < c) (hf : ∀ i ∈ s, ‖f i‖₊ < c) :
    ‖∑ i ∈ s, f i‖₊ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hadd : ‖f a + ∑ i ∈ s, f i‖₊ ≤ max ‖f a‖₊ ‖∑ i ∈ s, f i‖₊ := by
      exact_mod_cast IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)
    refine hadd.trans_lt (max_lt ?_ (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
    exact hf a (Finset.mem_insert_self a s)

/-- Gauss's lemma: the nonnegative Gauss norm is multiplicative on `Polynomial K`. -/
theorem polyGaussNNNorm_mul (P Q : Polynomial K) :
    polyGaussNNNorm (P * Q) = polyGaussNNNorm P * polyGaussNNNorm Q := by
  classical
  by_cases hP : P = 0
  · subst hP; simp
  by_cases hQ : Q = 0
  · subst hQ; simp
  have hle : polyGaussNNNorm (P * Q) ≤ polyGaussNNNorm P * polyGaussNNNorm Q := by
    rw [polyGaussNNNorm_le_iff]
    intro k
    rw [Polynomial.coeff_mul]
    refine (nnnorm_finset_sum_le _ _).trans (Finset.sup_le fun ij _ ↦ ?_)
    rw [nnNorm_mul]
    exact mul_le_mul' (polyGaussNNNorm_coeff_le P ij.fst) (polyGaussNNNorm_coeff_le Q ij.snd)
  refine le_antisymm hle ?_
  obtain ⟨i₀, _, hi₀_eq, hi₀_min⟩ := exists_min_index_polyGaussNNNorm hP
  obtain ⟨j₀, _, hj₀_eq, hj₀_min⟩ := exists_min_index_polyGaussNNNorm hQ
  have hP_pos : 0 < polyGaussNNNorm P :=
    pos_iff_ne_zero.mpr ((polyGaussNNNorm_eq_zero_iff P).not.mpr hP)
  have hQ_pos : 0 < polyGaussNNNorm Q :=
    pos_iff_ne_zero.mpr ((polyGaussNNNorm_eq_zero_iff Q).not.mpr hQ)
  have hPQ_pos : 0 < polyGaussNNNorm P * polyGaussNNNorm Q := mul_pos hP_pos hQ_pos
  have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) :=
    Finset.mem_antidiagonal.mpr rfl
  let tail : K :=
    ∑ ij ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), P.coeff ij.fst * Q.coeff ij.snd
  have hcoeff : (P * Q).coeff (i₀ + j₀) = P.coeff i₀ * Q.coeff j₀ + tail := by
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have htail_lt : ‖tail‖₊ < polyGaussNNNorm P * polyGaussNNNorm Q := by
    refine nnnorm_finset_sum_lt _ _ hPQ_pos fun ij hij ↦ ?_
    rw [Finset.mem_erase, Finset.mem_antidiagonal] at hij
    rcases hij with ⟨hne, hsum⟩
    have hlt_or : ij.fst < i₀ ∨ ij.snd < j₀ := by
      by_contra hnot
      push Not at hnot
      have hfst : ij.fst = i₀ := by omega
      have hsnd : ij.snd = j₀ := by omega
      exact hne (Prod.ext hfst hsnd)
    rw [nnNorm_mul]
    rcases hlt_or with hi | hj
    · exact (mul_le_mul' (le_refl _) (polyGaussNNNorm_coeff_le Q ij.snd)).trans_lt
        (mul_lt_mul_of_pos_right (hi₀_min ij.fst hi) hQ_pos)
    · exact (mul_le_mul' (polyGaussNNNorm_coeff_le P ij.fst) (le_refl _)).trans_lt
        (mul_lt_mul_of_pos_left (hj₀_min ij.snd hj) hP_pos)
  have hlead_norm : ‖P.coeff i₀ * Q.coeff j₀‖₊ = polyGaussNNNorm P * polyGaussNNNorm Q := by
    rw [nnNorm_mul, hi₀_eq, hj₀_eq]
  have hge : polyGaussNNNorm P * polyGaussNNNorm Q ≤ ‖(P * Q).coeff (i₀ + j₀)‖₊ := by
    rw [← hlead_norm]
    have htri : ‖P.coeff i₀ * Q.coeff j₀‖₊ ≤
        max ‖P.coeff i₀ * Q.coeff j₀ + tail‖₊ ‖tail‖₊ := by
      have hsub : P.coeff i₀ * Q.coeff j₀ = (P.coeff i₀ * Q.coeff j₀ + tail) - tail := by
        ring
      have hultra_raw : ‖(P.coeff i₀ * Q.coeff j₀ + tail) + (-tail)‖₊ ≤
          max ‖P.coeff i₀ * Q.coeff j₀ + tail‖₊ ‖-tail‖₊ := by
        exact_mod_cast IsUltrametricDist.norm_add_le_max
          (P.coeff i₀ * Q.coeff j₀ + tail) (-tail)
      have hultra : ‖(P.coeff i₀ * Q.coeff j₀ + tail) - tail‖₊ ≤
          max ‖P.coeff i₀ * Q.coeff j₀ + tail‖₊ ‖-tail‖₊ := by
        simpa [sub_eq_add_neg] using hultra_raw
      rw [nnNorm_neg] at hultra
      simpa [← hsub] using hultra
    rw [← hcoeff] at htri
    exact (le_max_iff.mp htri).resolve_right (not_le_of_gt (htail_lt.trans_eq hlead_norm.symm))
  exact hge.trans (polyGaussNNNorm_coeff_le (P * Q) (i₀ + j₀))

end Ultrametric

end PaperLib.NormedField
