/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
public import PaperLib.NumberTheory.Height.ProjectiveNorthcott
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.MvPolynomial

import Mathlib.RingTheory.Nullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous Nullstellensatz Cofactors and Unconditional Canonical Heights on Projective Space

This module develops Hilbert's homogeneous Nullstellensatz for geometrically basepoint-free
homogeneous polynomial families over an algebraically closed extension `L / K`, induced projective
morphisms `Projectivization.algClosedHomogEvalMap`, unconditional two-sided Weil height bounds, and
Call–Silverman dynamical canonical heights `Projectivization.canonicalAlgClosedHomogHeight` under
standard Lean axioms:
1. `MvPolynomial.IsAlgClosedBasePointFreeHomogeneous`,
   `MvPolynomial.IsAlgClosedBasePointFreeHomogeneous.eval_ne_zero`,
   `MvPolynomial.IsAlgClosedBasePointFreeHomogeneous.exists_homogeneous_nullstellensatz_cofactors`,
   and `MvPolynomial.IsAlgClosedBasePointFreeHomogeneous.of_exists_homogeneous_nullstellensatz`:
   Hilbert's homogeneous Nullstellensatz characterizes geometric basepoint-freeness via uniform
   degree-`m` homogeneous cofactor polynomials `Q (i, j)` satisfying
   `∑ j, Q (i, j) * P j = X i ^ (m + d)`.
2. `Projectivization.algClosedHomogEvalMap`, `Projectivization.mulHeight_algClosedHomogEvalMap_le`,
   `Projectivization.logHeight_algClosedHomogEvalMap_le`,
   `Projectivization.exists_logHeight_algClosedHomogEvalMap_ge`,
   `Projectivization.exists_abs_logHeight_algClosedHomogEvalMap_sub_le`, and
   `Projectivization.exists_mulHeight_algClosedHomogEvalMap_twoSided`: cofactor-free two-sided
   Weil height bounds for geometrically basepoint-free homogeneous morphisms
   `ℙ K (ι → K) → ℙ K (ι' → K)`.
3. `Projectivization.canonicalAlgClosedHomogHeight`,
   `Projectivization.canonicalAlgClosedHomogHeight_algClosedHomogEvalMap`,
   `Projectivization.canonicalAlgClosedHomogHeight_iterate`,
   `Projectivization.canonicalAlgClosedHomogHeight_nonneg`,
   `Projectivization.exists_abs_canonicalAlgClosedHomogHeight_sub_logHeight_le`,
   `Projectivization.eq_canonicalAlgClosedHomogHeight_iff`,
   `Projectivization.northcott_canonicalAlgClosedHomogHeight`, and
   `Projectivization.canonicalAlgClosedHomogHeight_eq_zero_iff_preperiodic`: cofactor-free
   Call–Silverman dynamical canonical height theory for basepoint-free homogeneous endomorphisms of
   degree `d ≥ 2`.
4. `Projectivization.nonDiagQuadFamily`,
   `Projectivization.nonDiagQuadFamily_isAlgClosedBasePointFree`,
   `Projectivization.nonDiagQuadFamily_nullstellensatz_identity`, and
   `Projectivization.nonDiagQuadFamily_canonicalAlgClosedHomogHeight_witness`: concrete
   non-diagonal quadratic endomorphism `[X₀ : X₁] ↦ [X₀² : X₀² + X₁²]` on `ℙ¹(ℚ)`.
-/

open scoped LinearAlgebra.Projectivization

namespace MvPolynomial

public section

section AlgClosedBasePointFree

variable (K L : Type*) [Field K] [Field L] [Algebra K L] {ι ι' : Type*}

/-- Geometric basepoint-freeness over an extension `L / K`: every `P j` is homogeneous of
degree `d` over `K` and `P` has no nontrivial common zero in `(ι → L) \ {0}`. -/
@[expose] def IsAlgClosedBasePointFreeHomogeneous (d : ℕ) (P : ι' → MvPolynomial ι K) : Prop :=
  (∀ j, (P j).IsHomogeneous d) ∧ ∀ x : ι → L, x ≠ 0 → (fun j ↦ aeval x (P j)) ≠ 0

/-- Definitional unfolding of `IsAlgClosedBasePointFreeHomogeneous`. -/
theorem isAlgClosedBasePointFreeHomogeneous_def (d : ℕ) (P : ι' → MvPolynomial ι K) :
    IsAlgClosedBasePointFreeHomogeneous K L d P =
      ((∀ j, (P j).IsHomogeneous d) ∧ ∀ x : ι → L, x ≠ 0 → (fun j ↦ aeval x (P j)) ≠ 0) := rfl

/-- Equivalence characterizing `IsAlgClosedBasePointFreeHomogeneous`. -/
@[simp, grind =] theorem isAlgClosedBasePointFreeHomogeneous_iff
    (d : ℕ) (P : ι' → MvPolynomial ι K) :
    IsAlgClosedBasePointFreeHomogeneous K L d P ↔
      (∀ j, (P j).IsHomogeneous d) ∧ ∀ x : ι → L, x ≠ 0 → (fun j ↦ aeval x (P j)) ≠ 0 :=
  Iff.rfl

variable {K L}

/-- Each coordinate polynomial in a geometrically basepoint-free family is homogeneous of
degree `d`. -/
theorem IsAlgClosedBasePointFreeHomogeneous.isHomogeneous
    {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) (j : ι') : (P j).IsHomogeneous d :=
  hP.1 j

/-- Evaluating a geometrically basepoint-free homogeneous family at any nonzero vector over the base
field `K` yields a nonzero tuple. -/
theorem IsAlgClosedBasePointFreeHomogeneous.eval_ne_zero
    {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) {x : ι → K} (hx : x ≠ 0) :
    (fun j ↦ (P j).eval x) ≠ 0 := by
  intro hPx
  have hxL : (fun i ↦ algebraMap K L (x i)) ≠ 0 := by
    intro h
    apply hx
    ext i
    exact (algebraMap K L).injective (by simpa using congrFun h i)
  refine hP.2 (fun i ↦ algebraMap K L (x i)) hxL (funext fun j ↦ ?_)
  have hj : (P j).eval x = 0 := congrFun hPx j
  exact (MvPolynomial.hom_eval₂ (P j) (RingHom.id K) (algebraMap K L) x).symm.trans
    (by simpa using congrArg (algebraMap K L) hj)

/-- **Homogeneous Hilbert Nullstellensatz cofactor identity**: if `P : ι' → MvPolynomial ι K` is
geometrically basepoint-free of degree `d` over an algebraically closed extension `L / K`, there
exist `m : ℕ` and homogeneous cofactors `Q : ι × ι' → MvPolynomial ι K` of degree `m` such that
`∑ j, Q (i, j) * P j = X i ^ (m + d)` for every `i : ι`. -/
theorem IsAlgClosedBasePointFreeHomogeneous.exists_homogeneous_nullstellensatz_cofactors
    [IsAlgClosed L] [Finite ι] [Fintype ι'] {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) :
    ∃ (m : ℕ) (Q : ι × ι' → MvPolynomial ι K),
      (∀ a, (Q a).IsHomogeneous m) ∧
      ∀ i : ι, ∑ j, Q (i, j) * P j = X i ^ (m + d) := by
  let _ := Fintype.ofFinite ι
  have hrad (i : ι) : (X i : MvPolynomial ι K) ∈ (Ideal.span (Set.range P)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    refine mem_vanishingIdeal_iff.mpr fun x hx ↦ ?_
    by_cases hx0 : x = 0
    · subst hx0; simp
    · exfalso; refine hP.2 x hx0 (funext fun j ↦ ?_)
      rw [zeroLocus_span] at hx; exact hx (P j) ⟨j, rfl⟩
  choose r hr using fun i ↦ Ideal.mem_radical_iff.mp (hrad i)
  let m : ℕ := Finset.univ.sup r
  have hmem (i : ι) : (X i : MvPolynomial ι K) ^ (m + d) ∈ Ideal.span (Set.range P) := by
    have hle : r i ≤ m + d :=
      (Finset.le_sup (f := r) (Finset.mem_univ i)).trans (Nat.le_add_right m d)
    rw [← Nat.add_sub_of_le hle, pow_add]; exact Ideal.mul_mem_right _ _ (hr i)
  have hsum_mem (i : ι) : ∃ c : ι' → MvPolynomial ι K, ∑ j, c j * P j = X i ^ (m + d) := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hmem i)
    exact ⟨fun j ↦ c j, by simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hc⟩
  choose c hc using hsum_mem
  refine ⟨m, fun a ↦ homogeneousComponent m (c a.1 a.2),
    fun a ↦ homogeneousComponent_isHomogeneous m _, fun i ↦ ?_⟩
  have hcomp := congrArg (homogeneousComponent (m + d)) (hc i)
  have hX : homogeneousComponent (m + d) ((X i : MvPolynomial ι K) ^ (m + d)) =
      X i ^ (m + d) :=
    homogeneousComponent_eq_self (by simpa using (isHomogeneous_X K i).pow (m + d))
  rw [map_sum, hX] at hcomp
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hcomp
  rw [IsHomogeneous.homogeneousComponent_mul_right (hP.1 j) (c i j) (m + d),
    ite_eq_left (Nat.le_add_left d m), Nat.add_sub_cancel]

/-- Converse to the homogeneous Nullstellensatz: a degree-`d` homogeneous family admitting cofactor
identities `∑ j, Q (i, j) * P j = X i ^ (m + d)` is geometrically basepoint-free over every
extension `L / K`. -/
theorem IsAlgClosedBasePointFreeHomogeneous.of_exists_homogeneous_nullstellensatz
    [Fintype ι'] {m d : ℕ} {P : ι' → MvPolynomial ι K} (hP : ∀ j, (P j).IsHomogeneous d)
    {Q : ι × ι' → MvPolynomial ι K} (hPQ : ∀ i : ι, ∑ j, Q (i, j) * P j = X i ^ (m + d)) :
    IsAlgClosedBasePointFreeHomogeneous K L d P := by
  refine ⟨hP, fun x hx hPx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hev := congrArg (aeval x) (hPQ i)
  simp only [map_sum, map_mul, map_pow, aeval_X] at hev
  have h0 : ∑ j, (aeval x) (Q (i, j)) * (aeval x) (P j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hj : aeval x (P j) = 0 := congrFun hPx j
      rw [hj, mul_zero]
  exact pow_ne_zero (m + d) hi (hev.symm.trans h0)

end AlgClosedBasePointFree

end

end MvPolynomial

namespace Projectivization

public section

open MvPolynomial Height

section AlgClosedHomogMorphism

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι ι' : Type*}

/-- The homogeneous projective morphism `ℙ K (ι → K) → ℙ K (ι' → K)` induced by a geometrically
basepoint-free homogeneous polynomial family `P` of degree `d` over `L / K`. -/
noncomputable def algClosedHomogEvalMap {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) : ℙ K (ι → K) → ℙ K (ι' → K) :=
  Projectivization.lift
    (fun x : { v : ι → K // v ≠ 0 } ↦
      mk K (fun j ↦ (P j).eval x.val) (hP.eval_ne_zero x.prop))
    (by rintro ⟨-, hx⟩ ⟨y, hy⟩ t rfl
        refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨t ^ d, funext fun j ↦ ?_⟩
        simpa [smul_eq_mul] using (IsHomogeneous.eval_smul (hP.isHomogeneous j) t y).symm)

/-- Unfolding formula for `algClosedHomogEvalMap` on the chosen representative `p.rep`. -/
theorem algClosedHomogEvalMap_def {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) (p : ℙ K (ι → K)) :
    algClosedHomogEvalMap hP p =
      mk K (fun j ↦ (P j).eval p.rep) (hP.eval_ne_zero p.rep_ne_zero) := by
  (conv_lhs => rw [← p.mk_rep]); rfl

/-- Evaluation of `algClosedHomogEvalMap` on a projective class `mk K x hx`. -/
@[simp, grind =] theorem algClosedHomogEvalMap_mk {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) {x : ι → K} (hx : x ≠ 0) :
    algClosedHomogEvalMap hP (mk K x hx) =
      mk K (fun j ↦ (P j).eval x) (hP.eval_ne_zero hx) := by rfl

end AlgClosedHomogMorphism

section UnconditionalWeilBounds

private theorem exists_nullstellensatz_eval_cofactors
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    {ι ι' : Type*} [Finite ι] [Fintype ι'] {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) :
    ∃ (m : ℕ) (Q : ι × ι' → MvPolynomial ι K),
      (∀ a, (Q a).IsHomogeneous m) ∧
      (∀ i : ι, ∑ j, Q (i, j) * P j = X i ^ (m + d)) ∧
      ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d) := by
  obtain ⟨m, Q, hQ, hPQ⟩ := hP.exists_homogeneous_nullstellensatz_cofactors
  refine ⟨m, Q, hQ, hPQ, fun x i ↦ ?_⟩
  have hev := congrArg (eval x) (hPQ i)
  simpa only [eval_sum, eval_mul, eval_pow, eval_X] using hev

private theorem logHeight_algClosedHomogEvalMap_ge_of_cofactors
    {K L : Type*} [Field K] [AdmissibleAbsValues K] [Field L] [Algebra K L]
    {ι ι' : Type*} [Finite ι] [Fintype ι'] {m d : ℕ}
    {P : ι' → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    {Q : ι × ι' → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    (p : ℙ K (ι → K)) :
    -(totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1)) +
        d * p.logHeight ≤
      (algClosedHomogEvalMap hP p).logHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [algClosedHomogEvalMap_mk, logHeight_mk, logHeight_mk]
  have hge := logHeight_eval_ge hQ P (hPQ x)
  obtain ⟨j₀, -⟩ := Function.ne_iff.mp (hP.eval_ne_zero hx)
  have : Nonempty ι' := ⟨j₀⟩
  have hcard : (Nat.card ι' : ℝ) ^ totalWeight K ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hlog : Real.log ((Nat.card ι' : ℝ) ^ totalWeight K * max (mulHeightBound Q) 1) =
      totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1) := by
    rw [Real.log_mul hcard (by positivity), Real.log_pow]
  linarith

private theorem abs_logHeight_algClosedHomogEvalMap_sub_le_of_cofactors
    {K L : Type*} [Field K] [AdmissibleAbsValues K] [Field L] [Algebra K L]
    {ι ι' : Type*} [Finite ι] [Fintype ι'] {m d : ℕ}
    {P : ι' → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    {Q : ι × ι' → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    (p : ℙ K (ι → K)) :
    |(algClosedHomogEvalMap hP p).logHeight - d * p.logHeight| ≤
      max (Real.log (max (mulHeightBound P) 1))
        (totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1)) := by
  have h1 : (algClosedHomogEvalMap hP p).logHeight ≤
      Real.log (max (mulHeightBound P) 1) + d * p.logHeight := by
    induction p using Projectivization.ind with | h x hx => ?_
    rw [algClosedHomogEvalMap_mk, logHeight_mk, logHeight_mk]
    exact logHeight_eval_le hP.isHomogeneous x
  have h2 := logHeight_algClosedHomogEvalMap_ge_of_cofactors hP hQ hPQ p
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [le_max_left (Real.log (max (mulHeightBound P) 1))
      (totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1))]
  · linarith [le_max_right (Real.log (max (mulHeightBound P) 1))
      (totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1))]

variable {K L : Type*} [Field K] [AdmissibleAbsValues K] [Field L] [Algebra K L]
  {ι ι' : Type*} [Finite ι] [Finite ι']

/-- Explicit multiplicative Weil height upper bound for a geometrically basepoint-free homogeneous
morphism of degree `d`. -/
theorem mulHeight_algClosedHomogEvalMap_le {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) (p : ℙ K (ι → K)) :
    (algClosedHomogEvalMap hP p).mulHeight ≤ max (mulHeightBound P) 1 * p.mulHeight ^ d := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [algClosedHomogEvalMap_mk, mulHeight_mk, mulHeight_mk]
  exact mulHeight_eval_le hP.isHomogeneous x

/-- Explicit logarithmic Weil height upper bound for a geometrically basepoint-free homogeneous
morphism of degree `d`. -/
theorem logHeight_algClosedHomogEvalMap_le {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) (p : ℙ K (ι → K)) :
    (algClosedHomogEvalMap hP p).logHeight ≤
      Real.log (max (mulHeightBound P) 1) + d * p.logHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [algClosedHomogEvalMap_mk, logHeight_mk, logHeight_mk]
  exact logHeight_eval_le hP.isHomogeneous x

variable [IsAlgClosed L]

/-- **Unconditional logarithmic height lower bound** from geometric basepoint-freeness: if `P` is
basepoint-free over an algebraically closed extension `L / K`, there exists `C₂ : ℝ` such that
`d * p.logHeight - C₂ ≤ (algClosedHomogEvalMap hP p).logHeight` for all `p`. -/
theorem exists_logHeight_algClosedHomogEvalMap_ge {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) :
    ∃ C₂ : ℝ, ∀ p : ℙ K (ι → K),
      (d : ℝ) * p.logHeight - C₂ ≤ (algClosedHomogEvalMap hP p).logHeight := by
  let _ := Fintype.ofFinite ι'
  obtain ⟨m, Q, hQ, _, hPQ⟩ := exists_nullstellensatz_eval_cofactors (K := K) (L := L) hP
  refine ⟨totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1), fun p ↦ ?_⟩
  linarith [logHeight_algClosedHomogEvalMap_ge_of_cofactors hP hQ hPQ p]

/-- **Unconditional two-sided logarithmic Weil height bound** for a geometrically basepoint-free
homogeneous morphism `ℙ K (ι → K) → ℙ K (ι' → K)`. -/
theorem exists_abs_logHeight_algClosedHomogEvalMap_sub_le {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℙ K (ι → K),
      |(algClosedHomogEvalMap hP p).logHeight - (d : ℝ) * p.logHeight| ≤ C := by
  let _ := Fintype.ofFinite ι'
  obtain ⟨m, Q, hQ, _, hPQ⟩ := exists_nullstellensatz_eval_cofactors (K := K) (L := L) hP
  refine ⟨max (Real.log (max (mulHeightBound P) 1))
      (totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1)), ?_,
    abs_logHeight_algClosedHomogEvalMap_sub_le_of_cofactors hP hQ hPQ⟩
  exact le_max_of_le_left (Real.log_nonneg (le_max_right _ _))

/-- **Unconditional two-sided multiplicative Weil height bound** for a geometrically basepoint-free
homogeneous morphism: there exist `A₁, A₂ > 0` such that
`A₂ * p.mulHeight ^ d ≤ (algClosedHomogEvalMap hP p).mulHeight ≤ A₁ * p.mulHeight ^ d`. -/
theorem exists_mulHeight_algClosedHomogEvalMap_twoSided {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) :
    ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ ∀ p : ℙ K (ι → K),
      A₂ * p.mulHeight ^ d ≤ (algClosedHomogEvalMap hP p).mulHeight ∧
      (algClosedHomogEvalMap hP p).mulHeight ≤ A₁ * p.mulHeight ^ d := by
  let _ := Fintype.ofFinite ι'
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    obtain ⟨m, Q, hQ, hPQ_poly, hPQ⟩ := exists_nullstellensatz_eval_cofactors (K := K) (L := L) hP
    have hι' : Nonempty ι' := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have hev := congrArg (eval (fun _ : ι ↦ (1 : K))) (hPQ_poly i₀)
      simp [Finset.univ_eq_empty] at hev
    let A₁ : ℝ := max (mulHeightBound P) 1
    let A₂ : ℝ := (Nat.card ι' ^ totalWeight K * max (mulHeightBound Q) 1)⁻¹
    have hA₁ : 0 < A₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hcard : (0 : ℝ) < Nat.card ι' := Nat.cast_pos.mpr Nat.card_pos
    have hA₂ : 0 < A₂ :=
      inv_pos.mpr (mul_pos (pow_pos hcard _) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
    refine ⟨A₁, A₂, hA₁, hA₂, fun p ↦ ⟨?_, mulHeight_algClosedHomogEvalMap_le hP p⟩⟩
    induction p using Projectivization.ind with | h x hx => ?_
    rw [algClosedHomogEvalMap_mk, mulHeight_mk, mulHeight_mk]
    exact mulHeight_eval_ge hQ P (hPQ x)
  · rw [not_nonempty_iff] at hι
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun p ↦
      False.elim (p.rep_ne_zero (Subsingleton.elim p.rep 0))⟩

end UnconditionalWeilBounds

section UnconditionalCanonicalHeight

variable {K L : Type*} [Field K] [AdmissibleAbsValues K] [Field L] [Algebra K L]
  {ι : Type*} [Finite ι]

/-- The Call–Silverman dynamical canonical height on `ℙ K (ι → K)` associated to a geometrically
basepoint-free homogeneous endomorphism `algClosedHomogEvalMap hP` of degree `d`. -/
noncomputable def canonicalAlgClosedHomogHeight {d : ℕ} {P : ι → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) (p : ℙ K (ι → K)) : ℝ :=
  dynamicalHeight (algClosedHomogEvalMap hP) (d : ℝ) logHeight p

/-- Definitional unfolding of `canonicalAlgClosedHomogHeight`. -/
theorem canonicalAlgClosedHomogHeight_def {d : ℕ} {P : ι → MvPolynomial ι K}
    (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) (p : ℙ K (ι → K)) :
    canonicalAlgClosedHomogHeight hP p =
      dynamicalHeight (algClosedHomogEvalMap hP) (d : ℝ) logHeight p := by rfl

private theorem isQuasiScalingHeight_of_algClosed [IsAlgClosed L] {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) :
    IsQuasiScalingHeight (algClosedHomogEvalMap hP) (d : ℝ) logHeight := by
  obtain ⟨C, -, hC⟩ := exists_abs_logHeight_algClosedHomogEvalMap_sub_le hP
  rw [isQuasiScalingHeight_iff]
  exact ⟨by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hd, C, hC⟩

variable [IsAlgClosed L]

/-- Exact degree-`d` scaling of `canonicalAlgClosedHomogHeight` for any geometrically
basepoint-free homogeneous endomorphism of degree `d ≥ 2`. -/
theorem canonicalAlgClosedHomogHeight_algClosedHomogEvalMap {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (p : ℙ K (ι → K)) :
    canonicalAlgClosedHomogHeight hP (algClosedHomogEvalMap hP p) =
      (d : ℝ) * canonicalAlgClosedHomogHeight hP p :=
  dynamicalHeight_apply_map (isQuasiScalingHeight_of_algClosed hd hP) p

/-- Exact iterate scaling of `canonicalAlgClosedHomogHeight` along
`(algClosedHomogEvalMap hP)^[n]` for `d ≥ 2`. -/
theorem canonicalAlgClosedHomogHeight_iterate {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (n : ℕ) (p : ℙ K (ι → K)) :
    canonicalAlgClosedHomogHeight hP ((algClosedHomogEvalMap hP)^[n] p) =
      (d : ℝ) ^ n * canonicalAlgClosedHomogHeight hP p :=
  dynamicalHeight_iterate (isQuasiScalingHeight_of_algClosed hd hP) n p

/-- Nonnegativity of `canonicalAlgClosedHomogHeight` for any geometrically basepoint-free
homogeneous endomorphism of degree `d ≥ 2`. -/
theorem canonicalAlgClosedHomogHeight_nonneg {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (p : ℙ K (ι → K)) :
    0 ≤ canonicalAlgClosedHomogHeight hP p := by
  refine dynamicalHeight_nonneg_of_bddBelow (isQuasiScalingHeight_of_algClosed hd hP) ⟨0, ?_⟩ p
  rintro _ ⟨q, rfl⟩
  exact q.logHeight_nonneg

/-- Uniform bounded difference between `canonicalAlgClosedHomogHeight` and `logHeight` for any
geometrically basepoint-free homogeneous endomorphism of degree `d ≥ 2`. -/
theorem exists_abs_canonicalAlgClosedHomogHeight_sub_logHeight_le {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℙ K (ι → K),
      |canonicalAlgClosedHomogHeight hP p - p.logHeight| ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_logHeight_algClosedHomogEvalMap_sub_le hP
  have hd1 : (1 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hd
  refine ⟨C / ((d : ℝ) - 1), div_nonneg hC0 (by linarith), fun p ↦ ?_⟩
  exact abs_dynamicalHeight_sub_le hd1 hC p

/-- Call–Silverman uniqueness characterization for `canonicalAlgClosedHomogHeight`. -/
theorem eq_canonicalAlgClosedHomogHeight_iff {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    {H : ℙ K (ι → K) → ℝ} :
    H = canonicalAlgClosedHomogHeight hP ↔
      (∀ p, H (algClosedHomogEvalMap hP p) = (d : ℝ) * H p) ∧
      ∃ M : ℝ, ∀ p, |H p - p.logHeight| ≤ M :=
  eq_dynamicalHeight_iff (isQuasiScalingHeight_of_algClosed hd hP)

/-- Northcott finiteness for `canonicalAlgClosedHomogHeight`. -/
theorem northcott_canonicalAlgClosedHomogHeight {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    [Northcott (mulHeight₁ (K := K))] :
    Northcott (canonicalAlgClosedHomogHeight hP) :=
  (northcott_dynamicalHeight_iff (isQuasiScalingHeight_of_algClosed hd hP)).mpr inferInstance

/-- Northcott–Call–Silverman preperiodicity characterization (`canonicalAlgClosedHomogHeight = 0 ↔`
finite forward orbit). -/
theorem canonicalAlgClosedHomogHeight_eq_zero_iff_preperiodic {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    [Northcott (mulHeight₁ (K := K))] (p : ℙ K (ι → K)) :
    canonicalAlgClosedHomogHeight hP p = 0 ↔
      ∃ r s : ℕ, r < s ∧
        (algClosedHomogEvalMap hP)^[r] p = (algClosedHomogEvalMap hP)^[s] p :=
  dynamicalHeight_eq_zero_iff_exists_iterate_eq (isQuasiScalingHeight_of_algClosed hd hP) p

end UnconditionalCanonicalHeight

section NonDiagonalWitness

/-- Non-diagonal quadratic homogeneous family `![X 0 ^ 2, X 0 ^ 2 + X 1 ^ 2]` on `ℙ¹(ℚ)`. -/
@[expose] noncomputable def nonDiagQuadFamily : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![X 0 ^ 2, X 0 ^ 2 + X 1 ^ 2]

/-- Explicit degree-`0` Nullstellensatz cofactor matrix for `nonDiagQuadFamily`:
`1 * X₀² + 0 * (X₀² + X₁²) = X₀²` and `(-1) * X₀² + 1 * (X₀² + X₁²) = X₁²`. -/
theorem nonDiagQuadFamily_nullstellensatz_identity :
    ∃ Q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ,
      (∀ a, (Q a).IsHomogeneous 0) ∧
      ∀ i : Fin 2, ∑ j, Q (i, j) * nonDiagQuadFamily j = X i ^ (0 + 2) := by
  let Q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ := fun a ↦
    if a.1 = 0 then (if a.2 = 0 then 1 else 0) else (if a.2 = 0 then -1 else 1)
  refine ⟨Q, fun a ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [Q]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ 0
    · exact (isHomogeneous_one _ _).neg
    · exact isHomogeneous_one _ _
  · fin_cases i <;> simp [Q, nonDiagQuadFamily]

/-- Geometric basepoint-freeness of `nonDiagQuadFamily` over `AlgebraicClosure ℚ`. -/
theorem nonDiagQuadFamily_isAlgClosedBasePointFree :
    IsAlgClosedBasePointFreeHomogeneous ℚ (AlgebraicClosure ℚ) 2 nonDiagQuadFamily := by
  have hhom : ∀ j : Fin 2, (nonDiagQuadFamily j).IsHomogeneous 2 := fun j ↦ by
    fin_cases j
    · simpa [nonDiagQuadFamily] using (isHomogeneous_X ℚ (0 : Fin 2)).pow 2
    · exact ((isHomogeneous_X ℚ (0 : Fin 2)).pow 2).add
        ((isHomogeneous_X ℚ (1 : Fin 2)).pow 2)
  obtain ⟨Q, -, hPQ⟩ := nonDiagQuadFamily_nullstellensatz_identity
  exact IsAlgClosedBasePointFreeHomogeneous.of_exists_homogeneous_nullstellensatz hhom hPQ

/-- Non-vacuity witness on `ℙ¹(ℚ)` for the non-diagonal quadratic morphism
`[X₀ : X₁] ↦ [X₀² : X₀² + X₁²]`: degree-`2` canonical height scaling, nonnegativity, and
preperiodicity characterization. -/
theorem nonDiagQuadFamily_canonicalAlgClosedHomogHeight_witness :
    let hP := nonDiagQuadFamily_isAlgClosedBasePointFree
    (∀ p : ℙ ℚ (Fin 2 → ℚ),
      canonicalAlgClosedHomogHeight hP (algClosedHomogEvalMap hP p) =
        2 * canonicalAlgClosedHomogHeight hP p) ∧
    (∀ p : ℙ ℚ (Fin 2 → ℚ), 0 ≤ canonicalAlgClosedHomogHeight hP p) ∧
    (∀ p : ℙ ℚ (Fin 2 → ℚ),
      canonicalAlgClosedHomogHeight hP p = 0 ↔
        ∃ r s : ℕ, r < s ∧
          (algClosedHomogEvalMap hP)^[r] p = (algClosedHomogEvalMap hP)^[s] p) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · simpa using canonicalAlgClosedHomogHeight_algClosedHomogEvalMap
      (by decide : 2 ≤ 2) nonDiagQuadFamily_isAlgClosedBasePointFree p
  · exact canonicalAlgClosedHomogHeight_nonneg
      (by decide : 2 ≤ 2) nonDiagQuadFamily_isAlgClosedBasePointFree p
  · exact canonicalAlgClosedHomogHeight_eq_zero_iff_preperiodic
      (by decide : 2 ≤ 2) nonDiagQuadFamily_isAlgClosedBasePointFree p

end NonDiagonalWitness

end

end Projectivization
