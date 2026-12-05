/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.MvPolynomial.HermannSeidenberg.MonicShear
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cramer Reduction and Effective Linear Systems over Polynomial Rings

This module formalizes Cramer and null-space reduction over an integral domain and the inductive
Hermann–Seidenberg effective degree bound for linear systems `M x = b` over
`MvPolynomial (Fin n) K`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Cramer and null-space identities over an integral domain**: row-reduction equivalence,
   the Cramer vector `cramerVector` (`M * cramerVector = Δ • b'`), and null-space vectors
   `nullVector` (`M * nullVector = 0`) attached to a nonzero `r × r` minor `Δ`.
2. **Linear-system degree bound `B_n(r, d, D')`**: recursive definition `linearSystemBound`,
   monotonicity, closed-form sum identity, and doubly-exponential estimates linking
   `B_{k-1}(2 * D, D, D') + D - 1` to `D' + 2 * (2 * D) ^ (2 ^ (k - 1))`.
3. **Effective degree bound for linear systems**: for `n ≥ 1`, `d ≥ 1`, matrix `M` of degree
   at most `d` and normal rank `r`, and right-hand side `b` of degree at most `D'`, solvability of
   `M x = b` over `K[X_1, ..., X_n]` implies existence of a solution of total degree at most
   `linearSystemBound n r d D'`.

## Main definitions

* `PaperLib.RingTheory.MvPolynomial.cramerVector`: integral-domain Cramer solution vector attached
  to a nonzero `r × r` minor.
* `PaperLib.RingTheory.MvPolynomial.nullVector`: integral-domain null-space vector attached to a
  nonzero `r × r` minor and a non-pivot column.
* `PaperLib.RingTheory.MvPolynomial.iteratedRank`: iterated rank sequence
  `r_0(r, d) = r`, `r_{j+1}(r, d) = r_j * (r_j + 1) * d`.
* `PaperLib.RingTheory.MvPolynomial.linearSystemBound`: recursive effective degree bound
  `B_n(r, d, D')` for linear systems over polynomial rings.

## Main results

* `PaperLib.RingTheory.MvPolynomial.mulVec_eq_of_submatrix_row_eq`,
  `PaperLib.RingTheory.MvPolynomial.mulVec_eq_zero_of_submatrix_row_eq_zero`,
  `PaperLib.RingTheory.MvPolynomial.mulVec_cramerVector`,
  `PaperLib.RingTheory.MvPolynomial.mulVec_nullVector_eq_zero`,
  `PaperLib.RingTheory.MvPolynomial.det_mul_apply_eq_cramerVector_add_sum_nullVector`:
  Cramer and null-space identities over an integral domain.
* `PaperLib.RingTheory.MvPolynomial.linearSystemBound_mono`,
  `PaperLib.RingTheory.MvPolynomial.add_mul_le_linearSystemBound`,
  `PaperLib.RingTheory.MvPolynomial.linearSystemBound_eq_closed_form`,
  `PaperLib.RingTheory.MvPolynomial.iteratedRank_two_mul_le`,
  `PaperLib.RingTheory.MvPolynomial.two_mul_iteratedRank_mul_le`,
  `PaperLib.RingTheory.MvPolynomial.linearSystemBound_pred_add_sub_one_le`:
  monotonicity, closed form, and doubly-exponential bounds for `linearSystemBound`.
* `PaperLib.RingTheory.MvPolynomial.exists_mulVec_totalDegree_le_linearSystemBound`:
  Hermann–Seidenberg effective degree bound for linear systems over `K[X_1, ..., X_n]`.

## References

* Grete Hermann, *Die Frage der endlich vielen Schritte in der Theorie der Polynomideale*,
  Math. Ann. **95** (1926), 736–788, DOI `10.1007/BF01206635`.
* Abraham Seidenberg, *Constructions in algebra*, Trans. Amer. Math. Soc. **197** (1974),
  273–313, DOI `10.1090/S0002-9947-1974-0349648-2`.

## Tags

Hermann-Seidenberg, Cramer rule, linear system, polynomial matrix, effective degree bound
-/

public section

namespace PaperLib.RingTheory.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Cramer and Null-Space Reduction over an Integral Domain -/

section CramerReduction

/-- **Row-reduction equivalence over an integral domain**: if `M : Matrix α β R` has rank `r`
over `FractionRing R`, `I : Fin r ↪ α`, `J : Fin r ↪ β` have `(M.submatrix I J).det ≠ 0`, and
`M x' = b'` is solvable over `FractionRing R`, then any `z : β → R` satisfying `M z = b'` on rows
`I` satisfies `M z = b'` everywhere. -/
theorem mulVec_eq_of_submatrix_row_eq {R α β : Type*} [CommRing R] [IsDomain R]
    [Finite α] [Fintype β] {r : ℕ} {M : Matrix α β R}
    (hrank : (M.map (algebraMap R (FractionRing R))).rank = r)
    {I : Fin r ↪ α} {J : Fin r ↪ β} (hΔ : (M.submatrix I J).det ≠ 0)
    {b' : α → R}
    (hsol : ∃ x' : β → FractionRing R,
      (M.map (algebraMap R (FractionRing R))).mulVec x' = algebraMap R (FractionRing R) ∘ b')
    {z : β → R} (hz : ∀ a : Fin r, M.mulVec z (I a) = b' (I a)) :
    M.mulVec z = b' := by
  let _ : Fintype α := Fintype.ofFinite α
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have hinj : Function.Injective ι := IsFractionRing.injective R F
  let MF : Matrix α β F := M.map ι
  have hdet_F : (MF.submatrix I J).det ≠ 0 := by
    have hdet_eq : (MF.submatrix I J).det = ι (M.submatrix I J).det :=
      (RingHom.map_det ι (M.submatrix I J)).symm
    rw [hdet_eq]
    exact fun h0 ↦ hΔ (hinj (by simpa using h0))
  have hlin_row : LinearIndependent F (fun a : Fin r ↦ MF (I a)) := by
    have hli_sub : LinearIndependent F (MF.submatrix I J).row :=
      Matrix.linearIndependent_rows_of_det_ne_zero (A := MF.submatrix I J) hdet_F
    refine LinearIndependent.of_comp (LinearMap.funLeft F F J) ?_
    have hcomp : LinearMap.funLeft F F J ∘ (fun a : Fin r ↦ MF (I a)) =
        (MF.submatrix I J).row := by
      ext a j; rfl
    rw [hcomp]
    exact hli_sub
  have hfinrank : Module.finrank F (Submodule.span F (Set.range MF.row)) = r := by
    rw [← hrank, Matrix.rank_eq_finrank_span_row]
  have hle_span : Submodule.span F (Set.range (fun a : Fin r ↦ MF (I a))) =
      Submodule.span F (Set.range MF.row) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨I a, rfl⟩
    · rw [hfinrank, finrank_span_eq_card hlin_row, Fintype.card_fin]
  obtain ⟨x', hx'⟩ := hsol
  ext i
  apply hinj
  have hi_mem : MF.row i ∈ Submodule.span F (Set.range (fun a : Fin r ↦ MF (I a))) := by
    rw [hle_span]
    exact Submodule.subset_span ⟨i, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hi_mem
  obtain ⟨lam, hlam⟩ := hi_mem
  have hrow_eq : MF i = ∑ a : Fin r, lam a • MF (I a) := hlam.symm
  have hLHS : ι (M.mulVec z i) = ∑ a : Fin r, lam a * ι (b' (I a)) := by
    have hmap : ι (M.mulVec z i) = MF.mulVec (ι ∘ z) i := by
      simp [MF, Matrix.mulVec, dotProduct]
    rw [hmap, Matrix.mulVec, dotProduct, hrow_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hza : MF.mulVec (ι ∘ z) (I a) = ι (M.mulVec z (I a)) := by
      simp [MF, Matrix.mulVec, dotProduct]
    rw [← hz a, ← hza, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hRHS : ι (b' i) = ∑ a : Fin r, lam a * ι (b' (I a)) := by
    have hi_sol : ι (b' i) = MF.mulVec x' i := (congr_fun hx' i).symm
    rw [hi_sol, Matrix.mulVec, dotProduct, hrow_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hxa : MF.mulVec x' (I a) = ι (b' (I a)) := congr_fun hx' (I a)
    rw [← hxa, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact hLHS.trans hRHS.symm

/-- Homogeneous specialization of `mulVec_eq_of_submatrix_row_eq`: if `M w = 0` on rows `I`,
then `M w = 0` everywhere. -/
theorem mulVec_eq_zero_of_submatrix_row_eq_zero {R α β : Type*} [CommRing R] [IsDomain R]
    [Finite α] [Fintype β] {r : ℕ} {M : Matrix α β R}
    (hrank : (M.map (algebraMap R (FractionRing R))).rank = r)
    {I : Fin r ↪ α} {J : Fin r ↪ β} (hΔ : (M.submatrix I J).det ≠ 0)
    {w : β → R} (hw : ∀ a : Fin r, M.mulVec w (I a) = 0) :
    M.mulVec w = 0 :=
  mulVec_eq_of_submatrix_row_eq hrank hΔ ⟨0, by simp⟩ hw

/-- The Cramer vector attached to an `r × r` minor `(I, J)` and right-hand side `b'`: equals
`(M.submatrix I J).adjugate.mulVec (b' ∘ I)` on `J` and `0` outside `Set.range J`. -/
@[expose] noncomputable def cramerVector {R α β : Type*} [CommRing R] {r : ℕ}
    (M : Matrix α β R) (I : Fin r ↪ α) (J : Fin r ↪ β) (b' : α → R) : β → R :=
  Function.extend J ((M.submatrix I J).adjugate.mulVec (b' ∘ I)) (0 : β → R)

@[simp]
lemma cramerVector_apply_emb {R α β : Type*} [CommRing R] {r : ℕ}
    (M : Matrix α β R) (I : Fin r ↪ α) (J : Fin r ↪ β) (b' : α → R) (a : Fin r) :
    cramerVector M I J b' (J a) = ((M.submatrix I J).adjugate.mulVec (b' ∘ I)) a :=
  J.injective.extend_apply _ _ a

lemma cramerVector_apply_notMem {R α β : Type*} [CommRing R] {r : ℕ}
    (M : Matrix α β R) (I : Fin r ↪ α) (J : Fin r ↪ β) (b' : α → R) {j : β}
    (hj : j ∉ Set.range J) :
    cramerVector M I J b' j = 0 :=
  Function.extend_apply' _ _ _ hj

/-- **Cramer vector identity**: if `M x' = b'` is solvable over `FractionRing R`, then
`M.mulVec (cramerVector M I J b') = (M.submatrix I J).det • b'`. -/
theorem mulVec_cramerVector {R α β : Type*} [CommRing R] [IsDomain R]
    [Finite α] [Fintype β] {r : ℕ} {M : Matrix α β R}
    (hrank : (M.map (algebraMap R (FractionRing R))).rank = r)
    {I : Fin r ↪ α} {J : Fin r ↪ β} (hΔ : (M.submatrix I J).det ≠ 0)
    {b' : α → R}
    (hsol : ∃ x' : β → FractionRing R,
      (M.map (algebraMap R (FractionRing R))).mulVec x' = algebraMap R (FractionRing R) ∘ b') :
    M.mulVec (cramerVector M I J b') = (M.submatrix I J).det • b' := by
  classical
  refine mulVec_eq_of_submatrix_row_eq hrank hΔ ?_ ?_
  · obtain ⟨x', hx'⟩ := hsol
    refine ⟨(M.submatrix I J).det • x', ?_⟩
    rw [Matrix.mulVec_smul, hx']
    ext i
    simp [Algebra.smul_def]
  · intro a
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ j : β, M (I a) j * cramerVector M I J b' j) =
        ∑ k : Fin r, M (I a) (J k) * cramerVector M I J b' (J k) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image J))]
      · rw [Finset.sum_image (fun x _ y _ h ↦ J.injective h)]
      · intro j _ hj
        have hnot : j ∉ Set.range J := by
          rintro ⟨k, rfl⟩
          exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        simp [cramerVector_apply_notMem M I J b' hnot]
    rw [hsum]
    simp_rw [cramerVector_apply_emb]
    have hmul : (∑ k : Fin r, M (I a) (J k) * ((M.submatrix I J).adjugate.mulVec (b' ∘ I)) k) =
        ((M.submatrix I J) * (M.submatrix I J).adjugate).mulVec (b' ∘ I) a := by
      rw [← Matrix.mulVec_mulVec]
      rfl
    rw [hmul, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

/-- The null-space vector attached to a column `j : β` and nonzero `r × r` minor `(I, J)`:
takes value `-((M.submatrix I J).adjugate.mulVec (fun a ↦ M (I a) j)) a` at `J a`,
`(M.submatrix I J).det` at `j` (when `j ∉ Set.range J`), and `0` elsewhere. -/
@[expose] noncomputable def nullVector {R α β : Type*} [CommRing R] [DecidableEq β] {r : ℕ}
    (M : Matrix α β R) (I : Fin r ↪ α) (J : Fin r ↪ β) (j : β) : β → R :=
  Function.extend J (fun a ↦ -((M.submatrix I J).adjugate.mulVec (fun a' ↦ M (I a') j)) a)
    (Pi.single j (M.submatrix I J).det)

@[simp]
lemma nullVector_apply_emb {R α β : Type*} [CommRing R] [DecidableEq β] {r : ℕ}
    (M : Matrix α β R) (I : Fin r ↪ α) (J : Fin r ↪ β) (j : β) (a : Fin r) :
    nullVector M I J j (J a) =
      -((M.submatrix I J).adjugate.mulVec (fun a' ↦ M (I a') j)) a :=
  J.injective.extend_apply _ _ a

lemma nullVector_apply_self {R α β : Type*} [CommRing R] [DecidableEq β] {r : ℕ}
    (M : Matrix α β R) (I : Fin r ↪ α) (J : Fin r ↪ β) {j : β} (hj : j ∉ Set.range J) :
    nullVector M I J j j = (M.submatrix I J).det := by
  rw [nullVector, Function.extend_apply' _ _ _ hj, Pi.single_eq_same]

lemma nullVector_apply_of_ne {R α β : Type*} [CommRing R] [DecidableEq β] {r : ℕ}
    (M : Matrix α β R) (I : Fin r ↪ α) (J : Fin r ↪ β) {j j' : β}
    (hj' : j' ∉ Set.range J) (hne : j' ≠ j) :
    nullVector M I J j j' = 0 := by
  rw [nullVector, Function.extend_apply' _ _ _ hj', Pi.single_eq_of_ne hne]

/-- For every `j ∉ Set.range J`, `M.mulVec (nullVector M I J j) = 0`. -/
theorem mulVec_nullVector_eq_zero {R α β : Type*} [CommRing R] [IsDomain R]
    [Finite α] [Fintype β] [DecidableEq β] {r : ℕ} {M : Matrix α β R}
    (hrank : (M.map (algebraMap R (FractionRing R))).rank = r)
    {I : Fin r ↪ α} {J : Fin r ↪ β} (hΔ : (M.submatrix I J).det ≠ 0)
    {j : β} (hj : j ∉ Set.range J) :
    M.mulVec (nullVector M I J j) = 0 := by
  classical
  refine mulVec_eq_zero_of_submatrix_row_eq_zero hrank hΔ fun a ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  let S : Finset β := insert j (Finset.univ.image J)
  have hS : (∑ j' : β, M (I a) j' * nullVector M I J j j') =
      ∑ j' ∈ S, M (I a) j' * nullVector M I J j j' := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro j' _ hj'
    have hnotJ : j' ∉ Set.range J := by
      rintro ⟨k, rfl⟩
      exact hj' (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have hne : j' ≠ j := fun h ↦ hj' (h ▸ Finset.mem_insert_self _ _)
    simp [nullVector_apply_of_ne M I J hnotJ hne]
  have hj_not_im : j ∉ Finset.univ.image J := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨k, _, hk⟩ := hmem
    exact hj ⟨k, hk⟩
  rw [hS, Finset.sum_insert hj_not_im, Finset.sum_image (fun x _ y _ h ↦ J.injective h)]
  rw [nullVector_apply_self M I J hj]
  simp_rw [nullVector_apply_emb, mul_neg, Finset.sum_neg_distrib]
  have hmul : (∑ k : Fin r, M (I a) (J k) *
      ((M.submatrix I J).adjugate.mulVec (fun a' ↦ M (I a') j)) k) =
      ((M.submatrix I J) * (M.submatrix I J).adjugate).mulVec (fun a' ↦ M (I a') j) a := by
    rw [← Matrix.mulVec_mulVec]
    rfl
  rw [hmul, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [mul_comm]

/-- **Null-vector decomposition**: for any `x' : β → R` satisfying `M.mulVec x' = b'`,
`(M.submatrix I J).det * x' (J a)` equals
`cramerVector M I J b' (J a) + ∑ j ∉ range J, x' j * nullVector M I J j (J a)`. -/
theorem det_mul_apply_eq_cramerVector_add_sum_nullVector {R α β : Type*} [CommRing R]
    [IsDomain R] [Finite α] [Fintype β] [DecidableEq β] {r : ℕ} {M : Matrix α β R}
    (hrank : (M.map (algebraMap R (FractionRing R))).rank = r)
    {I : Fin r ↪ α} {J : Fin r ↪ β} (hΔ : (M.submatrix I J).det ≠ 0)
    {b' : α → R} {x' : β → R} (hx' : M.mulVec x' = b') (a : Fin r) :
    (M.submatrix I J).det * x' (J a) = cramerVector M I J b' (J a) +
      ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range J),
        x' j * nullVector M I J j (J a) := by
  classical
  let Δ := (M.submatrix I J).det
  let y := cramerVector M I J b'
  let z : β → R := fun i ↦ Δ * x' i - y i -
    ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range J), x' j * nullVector M I J j i
  have hsol : ∃ x₀ : β → FractionRing R,
      (M.map (algebraMap R (FractionRing R))).mulVec x₀ = algebraMap R (FractionRing R) ∘ b' :=
    ⟨algebraMap R (FractionRing R) ∘ x', by
      ext i; simp [Matrix.mulVec, dotProduct, ← hx']⟩
  have hMz : M.mulVec z = 0 := by
    have hz_eq : z = Δ • x' - y -
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range J), x' j • nullVector M I J j := by
      ext i; simp [z, Finset.sum_apply, smul_eq_mul]
    rw [hz_eq, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, hx',
      mulVec_cramerVector hrank hΔ hsol, sub_self, zero_sub, neg_eq_zero]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [Matrix.mulVec_smul, mulVec_nullVector_eq_zero hrank hΔ hj.2, smul_zero]
  have hz_not : ∀ j' : β, j' ∉ Set.range J → z j' = 0 := by
    intro j' hj'
    dsimp [z, y]
    rw [cramerVector_apply_notMem M I J b' hj', sub_zero]
    have hsum : (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range J),
        x' j * nullVector M I J j j') = x' j' * Δ := by
      rw [Finset.sum_eq_single j']
      · rw [nullVector_apply_self M I J hj']
      · intro j _ hne
        rw [nullVector_apply_of_ne M I J hj' hne.symm, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩)).elim
    rw [hsum, mul_comm Δ (x' j'), sub_self]
  have hsub : (M.submatrix I J).mulVec (z ∘ J) = 0 := by
    ext a'
    have ha' := congr_fun hMz (I a')
    rw [Pi.zero_apply] at ha' ⊢
    rw [← ha', Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image J))]
    · rw [Finset.sum_image (fun x _ y _ h ↦ J.injective h)]
      rfl
    · intro j' _ hj'
      have hnotJ : j' ∉ Set.range J := by
        rintro ⟨k, rfl⟩
        exact hj' (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      rw [hz_not j' hnotJ, mul_zero]
  have hΔz : Δ • (z ∘ J) = 0 := by
    calc
      Δ • (z ∘ J) = ((M.submatrix I J).adjugate * (M.submatrix I J)).mulVec (z ∘ J) := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M.submatrix I J).adjugate.mulVec ((M.submatrix I J).mulVec (z ∘ J)) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hsub, Matrix.mulVec_zero]
  have hza : z (J a) = 0 := by
    have h0 := congr_fun hΔz a
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left hΔ
  dsimp [z] at hza
  linear_combination hza

end CramerReduction

/-! ### 2. Linear-System Degree Bound and Doubly-Exponential Estimates -/

section BoundArithmetic

/-- The iterated rank sequence `r_0(r, d) = r`, `r_{j+1}(r, d) = r_j * (r_j + 1) * d`. -/
@[expose] def iteratedRank (r d : ℕ) : ℕ → ℕ
  | 0 => r
  | j + 1 => iteratedRank r d j * (iteratedRank r d j + 1) * d

/-- The Hermann–Seidenberg recursive linear-system degree bound `B_n(r, d, D')` for `n ≥ 1`
(with `B_0 = D'`). -/
@[expose] def linearSystemBound : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, D' => D'
  | 1, r, d, D' => D' + r * d
  | n + 2, r, d, D' =>
    linearSystemBound (n + 1) (r * (r + 1) * d) d (D' + r * d) + r * d

private lemma linearSystemBound_succ_succ (n r d D' : ℕ) :
    linearSystemBound (n + 2) r d D' =
      linearSystemBound (n + 1) (r * (r + 1) * d) d (D' + r * d) + r * d :=
  rfl

/-- Monotonicity of `linearSystemBound` in `r`, `d`, and `D'`. -/
theorem linearSystemBound_mono {n r₁ r₂ d₁ d₂ D'₁ D'₂ : ℕ}
    (hr : r₁ ≤ r₂) (hd : d₁ ≤ d₂) (hD' : D'₁ ≤ D'₂) :
    linearSystemBound n r₁ d₁ D'₁ ≤ linearSystemBound n r₂ d₂ D'₂ := by
  induction n generalizing r₁ r₂ d₁ d₂ D'₁ D'₂ with
  | zero => exact hD'
  | succ n ih =>
    cases n with
    | zero => exact Nat.add_le_add hD' (Nat.mul_le_mul hr hd)
    | succ m =>
      rw [linearSystemBound_succ_succ, linearSystemBound_succ_succ]
      have hmul : r₁ * d₁ ≤ r₂ * d₂ := Nat.mul_le_mul hr hd
      have hr' : r₁ * (r₁ + 1) * d₁ ≤ r₂ * (r₂ + 1) * d₂ :=
        Nat.mul_le_mul (Nat.mul_le_mul hr (Nat.add_le_add_right hr 1)) hd
      exact Nat.add_le_add (ih hr' hd (Nat.add_le_add hD' hmul)) hmul

/-- For `1 ≤ n`, `D' + r * d ≤ linearSystemBound n r d D'`. -/
theorem add_mul_le_linearSystemBound {n : ℕ} (hn : 1 ≤ n) (r d D' : ℕ) :
    D' + r * d ≤ linearSystemBound n r d D' := by
  induction n generalizing r d D' with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact le_rfl
    | succ m =>
      rw [linearSystemBound_succ_succ]
      have h := ih (Nat.succ_pos _) (r * (r + 1) * d) d (D' + r * d)
      omega

private lemma iteratedRank_succ_eq (r d j : ℕ) :
    iteratedRank (r * (r + 1) * d) d j = iteratedRank r d (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [iteratedRank, ih]

/-- Closed-form sum formula for `linearSystemBound n r d D'` (`1 ≤ n`). -/
theorem linearSystemBound_eq_closed_form {n : ℕ} (hn : 1 ≤ n) (r d D' : ℕ) :
    linearSystemBound n r d D' =
      D' + 2 * (∑ j ∈ Finset.range (n - 1), iteratedRank r d j * d) +
        iteratedRank r d (n - 1) * d := by
  induction n generalizing r d D' with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [linearSystemBound, iteratedRank]
    | succ m =>
      rw [linearSystemBound_succ_succ, ih (Nat.succ_pos _) (r * (r + 1) * d) d (D' + r * d)]
      simp only [Nat.add_sub_cancel]
      have hsum : (∑ j ∈ Finset.range (m + 1), iteratedRank r d j * d) =
          r * d + ∑ j ∈ Finset.range m, iteratedRank r d (j + 1) * d := by
        rw [Finset.sum_range_succ']
        simp [iteratedRank, add_comm]
      have hshift : (∑ j ∈ Finset.range m, iteratedRank (r * (r + 1) * d) d j * d) =
          ∑ j ∈ Finset.range m, iteratedRank r d (j + 1) * d := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [iteratedRank_succ_eq]
      rw [hshift, iteratedRank_succ_eq, hsum]
      omega

/-- Doubly-exponential upper bound on `iteratedRank (2 * D) D j` for `1 ≤ D`. -/
theorem iteratedRank_two_mul_le {D : ℕ} (hD : 1 ≤ D) (j : ℕ) :
    iteratedRank (2 * D) D j ≤ 2 ^ (2 ^ (j + 1) - 1) * D ^ (2 ^ (j + 1) - 1) := by
  induction j with
  | zero => simp [iteratedRank]
  | succ j ih =>
    rw [iteratedRank]
    set m : ℕ := 2 ^ (j + 1) - 1
    have hm_pos : 1 ≤ m := by
      have : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 2
      omega
    have h2m : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_pos
    have hD_pow : 1 ≤ D ^ m := Nat.one_le_pow m D hD
    have hplus : iteratedRank (2 * D) D j + 1 ≤ 2 ^ (m + 1) * D ^ m := by
      calc
        iteratedRank (2 * D) D j + 1 ≤ 2 ^ m * D ^ m + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ m * D ^ m + D ^ m := Nat.add_le_add_left hD_pow _
        _ = (2 ^ m + 1) * D ^ m := by ring
        _ ≤ (2 ^ m + 2 ^ m) * D ^ m := Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega) _)
        _ = 2 ^ (m + 1) * D ^ m := by rw [pow_succ]; ring
    have hmul1 : iteratedRank (2 * D) D j * (iteratedRank (2 * D) D j + 1) * D ≤
        (2 ^ m * D ^ m) * (2 ^ (m + 1) * D ^ m) * D :=
      Nat.mul_le_mul_right D (Nat.mul_le_mul ih hplus)
    have hexp : 2 * m + 1 = 2 ^ (j + 2) - 1 := by
      have hpow : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
      omega
    calc
      iteratedRank (2 * D) D j * (iteratedRank (2 * D) D j + 1) * D ≤
          (2 ^ m * D ^ m) * (2 ^ (m + 1) * D ^ m) * D := hmul1
      _ = 2 ^ (2 * m + 1) * D ^ (2 * m + 1) := by
        rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add 2 m (m + 1), pow_add D m (m + 1),
          pow_succ 2 m, pow_succ D m]
        ring
      _ = 2 ^ (2 ^ (j + 2) - 1) * D ^ (2 ^ (j + 2) - 1) := by rw [hexp]

/-- Consequent bound `2 * iteratedRank (2 * D) D j * D ≤ (2 * D) ^ (2 ^ (j + 1))`. -/
theorem two_mul_iteratedRank_mul_le {D : ℕ} (hD : 1 ≤ D) (j : ℕ) :
    2 * iteratedRank (2 * D) D j * D ≤ (2 * D) ^ (2 ^ (j + 1)) := by
  have h1 := iteratedRank_two_mul_le hD j
  have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
  calc
    2 * iteratedRank (2 * D) D j * D ≤
        2 * (2 ^ (2 ^ (j + 1) - 1) * D ^ (2 ^ (j + 1) - 1)) * D :=
      Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 h1)
    _ = (2 ^ (2 ^ (j + 1) - 1) * 2) * (D ^ (2 ^ (j + 1) - 1) * D) := by ring
    _ = 2 ^ (2 ^ (j + 1)) * D ^ (2 ^ (j + 1)) := by
      rw [← pow_succ 2, ← pow_succ D, Nat.sub_add_cancel hpos]
    _ = (2 * D) ^ (2 ^ (j + 1)) := (mul_pow 2 D _).symm

private lemma two_mul_sum_pow_two_pow_le {x : ℕ} (hx : 2 ≤ x) (m : ℕ) :
    2 * (∑ j ∈ Finset.range (m + 1), x ^ (2 ^ (j + 1))) ≤ x ^ (2 ^ (m + 2)) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.reducePow]
    have hx4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    have h2 : 2 ≤ x ^ 2 := by nlinarith
    rw [hx4]
    nlinarith
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hbig : 3 ≤ x ^ (2 ^ (m + 2)) := by
      have hpow : 4 ≤ 2 ^ (m + 2) := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      calc
        3 ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (2 ^ (m + 2)) := Nat.pow_le_pow_right (by omega) hpow
        _ ≤ x ^ (2 ^ (m + 2)) := Nat.pow_le_pow_left hx _
    have hexp : x ^ (2 ^ (m + 3)) = x ^ (2 ^ (m + 2)) * x ^ (2 ^ (m + 2)) := by
      rw [← pow_add, show 2 ^ (m + 2) + 2 ^ (m + 2) = 2 ^ (m + 3) by rw [pow_succ]; ring]
    calc
      2 * (∑ j ∈ Finset.range (m + 1), x ^ (2 ^ (j + 1))) + 2 * x ^ (2 ^ (m + 2)) ≤
          x ^ (2 ^ (m + 2)) + 2 * x ^ (2 ^ (m + 2)) := Nat.add_le_add_right ih _
      _ = 3 * x ^ (2 ^ (m + 2)) := by ring
      _ ≤ x ^ (2 ^ (m + 2)) * x ^ (2 ^ (m + 2)) := Nat.mul_le_mul_right _ hbig
      _ = x ^ (2 ^ (m + 3)) := hexp.symm

/-- Key arithmetic estimate connecting `B_{k-1}(2D, D, D') + D - 1` to `D' + 2 * (2D)^{2^{k-1}}`
for `k ≥ 2` and `D ≥ 1`. -/
theorem linearSystemBound_pred_add_sub_one_le {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) (D' : ℕ) :
    linearSystemBound (k - 1) (2 * D) D D' + D - 1 ≤ D' + 2 * (2 * D) ^ (2 ^ (k - 1)) := by
  have hk1 : 1 ≤ k - 1 := by omega
  rw [linearSystemBound_eq_closed_form hk1 (2 * D) D D']
  by_cases hk2 : k = 2
  · subst hk2
    simp only [Nat.reduceSub, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
      iteratedRank, pow_one]
    have h1 : 2 * D * D = 2 * (D * D) := by ring
    have h2 : 2 * (2 * D) ^ 2 = 8 * (D * D) := by ring
    have hD2 : D ≤ D * D := Nat.le_mul_self D
    rw [h1, h2]
    omega
  · have hk3 : 3 ≤ k := by omega
    have hsub : k - 1 - 1 = (k - 3) + 1 := by omega
    set S₁ : ℕ := ∑ j ∈ Finset.range (k - 1 - 1), iteratedRank (2 * D) D j * D
    set S₂ : ℕ := iteratedRank (2 * D) D (k - 1 - 1) * D
    have hsum1 : 4 * S₁ ≤ (2 * D) ^ (2 ^ (k - 1)) := by
      calc
        4 * S₁ = 2 * (∑ j ∈ Finset.range (k - 1 - 1), 2 * iteratedRank (2 * D) D j * D) := by
          simp only [S₁, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ 2 * (∑ j ∈ Finset.range ((k - 3) + 1), (2 * D) ^ (2 ^ (j + 1))) := by
          rw [hsub]
          exact Nat.mul_le_mul_left 2
            (Finset.sum_le_sum fun j _ ↦ two_mul_iteratedRank_mul_le hD j)
        _ ≤ (2 * D) ^ (2 ^ ((k - 3) + 2)) := two_mul_sum_pow_two_pow_le (by omega) (k - 3)
        _ = (2 * D) ^ (2 ^ (k - 1)) := by
          have : k - 3 + 2 = k - 1 := by omega
          rw [this]
    have hlast : 2 * S₂ ≤ (2 * D) ^ (2 ^ (k - 1)) := by
      have := two_mul_iteratedRank_mul_le hD (k - 1 - 1)
      have hexp : k - 1 - 1 + 1 = k - 1 := by omega
      rw [hexp] at this
      simpa [S₂, mul_assoc] using this
    have htail : 2 * (D - 1) ≤ (2 * D) ^ (2 ^ (k - 1)) := by
      have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      calc
        2 * (D - 1) ≤ 2 * D := by omega
        _ = (2 * D) ^ 1 := (pow_one _).symm
        _ ≤ (2 * D) ^ (2 ^ (k - 1)) := Nat.pow_le_pow_right (by omega) hpow
    have : 1 ≤ D := hD
    omega

end BoundArithmetic

/-! ### 3. Effective Degree Bound for Linear Systems over Polynomial Rings -/

section LinearSystems

private lemma infinite_ratFunc (K : Type*) [Field K] : Infinite (RatFunc K) := by
  refine Infinite.of_injective
    (fun k : ℕ ↦ algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ k)) ?_
  intro a b hab
  have hpoly : (Polynomial.X ^ a : Polynomial K) = Polynomial.X ^ b :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) hab
  have hdeg := congr_arg Polynomial.natDegree hpoly
  simpa [Polynomial.natDegree_X_pow] using hdeg

private lemma rank_map_algebraMap_mvPolynomial {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m t n : ℕ} (M : Matrix (Fin m) (Fin t) (MvPolynomial (Fin n) K)) :
    ((M.map (MvPolynomial.map (algebraMap K L))).map
      (algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L)))).rank =
    (M.map (algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)))).rank := by
  let RK := MvPolynomial (Fin n) K
  let RL := MvPolynomial (Fin n) L
  let FK := FractionRing RK
  let FL := FractionRing RL
  let mapKL : RK →+* RL := _root_.MvPolynomial.map (algebraMap K L)
  have hinj_KL : Function.Injective mapKL :=
    MvPolynomial.map_injective (algebraMap K L) (RingHom.injective (algebraMap K L))
  let g : RK →+* FL := (algebraMap RL FL).comp mapKL
  have hg_unit : ∀ y : nonZeroDivisors RK, IsUnit (g y) := by
    intro ⟨y, hy⟩
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    have hy0 : mapKL y = 0 := IsFractionRing.injective RL FL (by simpa [g] using h0)
    have hyz : y = 0 := hinj_KL (by simpa using hy0)
    rw [hyz] at hy
    exact nonZeroDivisors.coe_ne_zero ⟨0, hy⟩ rfl
  let φ : FK →+* FL := IsLocalization.lift hg_unit
  have hφ_eq : ∀ p : RK, φ (algebraMap RK FK p) = algebraMap RL FL (mapKL p) :=
    fun p ↦ IsLocalization.lift_eq hg_unit p
  have hM_eq : (M.map (MvPolynomial.map (algebraMap K L))).map (algebraMap RL FL) =
      (M.map (algebraMap RK FK)).map φ := by
    ext i j
    simp [Matrix.map_apply, hφ_eq, mapKL]
  rw [hM_eq]
  have hiff : ∀ p : ℕ, p ≤ ((M.map (algebraMap RK FK)).map φ).rank ↔
      p ≤ (M.map (algebraMap RK FK)).rank := by
    intro p
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero,
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    constructor
    · rintro ⟨I, J, hdet⟩
      refine ⟨I, J, ?_⟩
      rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
      exact fun h0 ↦ hdet (by rw [h0, map_zero])
    · rintro ⟨I, J, hdet⟩
      refine ⟨I, J, ?_⟩
      rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact fun h0 ↦ hdet (φ.injective (by simpa using h0))
  exact Nat.le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma rank_map_algEquiv_mvPolynomial {L : Type*} [Field L] {m t n : ℕ}
    (Φ : MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin n) L)
    (M : Matrix (Fin m) (Fin t) (MvPolynomial (Fin n) L)) :
    ((M.map Φ).map (algebraMap (MvPolynomial (Fin n) L)
      (FractionRing (MvPolynomial (Fin n) L)))).rank =
    (M.map (algebraMap (MvPolynomial (Fin n) L)
      (FractionRing (MvPolynomial (Fin n) L)))).rank := by
  let RL := MvPolynomial (Fin n) L
  let FL := FractionRing RL
  let g : RL →+* FL := (algebraMap RL FL).comp Φ.toRingHom
  have hg_unit : ∀ y : nonZeroDivisors RL, IsUnit (g y) := by
    intro ⟨y, hy⟩
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    have hy0 : Φ y = 0 := IsFractionRing.injective RL FL (by simpa [g] using h0)
    have hyz : y = 0 := Φ.injective (by simpa using hy0)
    rw [hyz] at hy
    exact nonZeroDivisors.coe_ne_zero ⟨0, hy⟩ rfl
  let φ : FL →+* FL := IsLocalization.lift hg_unit
  have hφ_eq : ∀ p : RL, φ (algebraMap RL FL p) = algebraMap RL FL (Φ p) :=
    fun p ↦ IsLocalization.lift_eq hg_unit p
  have hM_eq : (M.map Φ).map (algebraMap RL FL) = (M.map (algebraMap RL FL)).map φ := by
    ext i j
    simp [Matrix.map_apply, hφ_eq]
  rw [hM_eq]
  have hiff : ∀ p : ℕ, p ≤ ((M.map (algebraMap RL FL)).map φ).rank ↔
      p ≤ (M.map (algebraMap RL FL)).rank := by
    intro p
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero,
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    constructor
    · rintro ⟨I, J, hdet⟩
      refine ⟨I, J, ?_⟩
      rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
      exact fun h0 ↦ hdet (by rw [h0, map_zero])
    · rintro ⟨I, J, hdet⟩
      refine ⟨I, J, ?_⟩
      rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact fun h0 ↦ hdet (φ.injective (by simpa using h0))
  exact Nat.le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma totalDegree_finset_sum_le' {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i ↦ (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (totalDegree_add _ _).trans (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private lemma totalDegree_finset_prod_le' {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_map_le' {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun e he ↦ ?_
  have hc : (MvPolynomial.map φ p).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [coeff_map] at hc
  have hpe : p.coeff e ≠ 0 := fun h0 ↦ hc (by simp [h0])
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ k ↦ k)
    (MvPolynomial.mem_support_iff.mpr hpe)

private lemma totalDegree_det_le_sum {R σ : Type*} [CommRing R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial σ R)) (bound : Fin r → ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ bound i) :
    A.det.totalDegree ≤ ∑ i : Fin r, bound i := by
  classical
  rw [Matrix.det_apply]
  refine (totalDegree_finset_sum_le' Finset.univ _).trans (Finset.sup_le fun π _ ↦ ?_)
  have hsmul : ∀ (c : ℤ) (p : MvPolynomial σ R), (c • p).totalDegree ≤ p.totalDegree := by
    intro c p
    rw [zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial σ R) c]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])
  refine (hsmul (Equiv.Perm.sign π : ℤ) _).trans ?_
  refine (totalDegree_finset_prod_le' Finset.univ _).trans ?_
  exact (Finset.sum_le_sum fun i _ ↦ hA (π i) i).trans (Equiv.sum_comp π bound).le

private lemma totalDegree_det_le {R σ : Type*} [CommRing R] {r d : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial σ R)) (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ r * d := by
  simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul] using
    totalDegree_det_le_sum A (fun _ ↦ d) hA

private lemma totalDegree_adjugate_apply_le {R σ : Type*} [CommRing R] {r d : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial σ R)) (hA : ∀ i j, (A i j).totalDegree ≤ d)
    (i j : Fin r) :
    (A.adjugate i j).totalDegree ≤ (r - 1) * d := by
  classical
  rw [Matrix.adjugate_apply]
  let bound : Fin r → ℕ := Function.update (fun _ ↦ d) j 0
  have hupd : ∀ k l, ((A.updateRow j (Pi.single i 1)) k l).totalDegree ≤ bound k := by
    intro k l
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateRow_self]
      dsimp [bound]
      rw [Function.update_self]
      by_cases hl : l = i
      · subst hl; simp
      · simp [Pi.single_eq_of_ne hl]
    · rw [Matrix.updateRow_ne hk]
      dsimp [bound]
      rw [Function.update_of_ne hk]
      exact hA k l
  have hsum : (∑ k : Fin r, bound k) = (r - 1) * d := by
    rw [← Finset.add_sum_erase Finset.univ bound (Finset.mem_univ j)]
    have h0 : bound j = 0 := Function.update_self _ _ _
    have herase : (∑ k ∈ Finset.univ.erase j, bound k) = ∑ _k ∈ Finset.univ.erase j, d :=
      Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
    rw [h0, zero_add, herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin, smul_eq_mul]
  exact (totalDegree_det_le_sum (A.updateRow j (Pi.single i 1)) bound hupd).trans hsum.le

private lemma natDegree_det_le_sum {S : Type*} [CommRing S] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (Polynomial S)) (bound : Fin r → ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ bound i) :
    A.det.natDegree ≤ ∑ i : Fin r, bound i := by
  classical
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun π _ ↦ ?_)
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
  exact (Finset.sum_le_sum fun i _ ↦ hA (π i) i).trans (Equiv.sum_comp π bound).le

private lemma natDegree_adjugate_apply_le {S : Type*} [CommRing S] {r d : ℕ}
    (A : Matrix (Fin r) (Fin r) (Polynomial S)) (hA : ∀ i j, (A i j).natDegree ≤ d)
    (i j : Fin r) :
    (A.adjugate i j).natDegree ≤ (r - 1) * d := by
  classical
  rw [Matrix.adjugate_apply]
  let bound : Fin r → ℕ := Function.update (fun _ ↦ d) j 0
  have hupd : ∀ k l, ((A.updateRow j (Pi.single i 1)) k l).natDegree ≤ bound k := by
    intro k l
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateRow_self]
      dsimp [bound]
      rw [Function.update_self]
      by_cases hl : l = i
      · subst hl; simp
      · simp [Pi.single_eq_of_ne hl]
    · rw [Matrix.updateRow_ne hk]
      dsimp [bound]
      rw [Function.update_of_ne hk]
      exact hA k l
  have hsum : (∑ k : Fin r, bound k) = (r - 1) * d := by
    rw [← Finset.add_sum_erase Finset.univ bound (Finset.mem_univ j)]
    have h0 : bound j = 0 := Function.update_self _ _ _
    have herase : (∑ k ∈ Finset.univ.erase j, bound k) = ∑ _k ∈ Finset.univ.erase j, d :=
      Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
    rw [h0, zero_add, herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin, smul_eq_mul]
  exact (natDegree_det_le_sum (A.updateRow j (Pi.single i 1)) bound hupd).trans hsum.le

private lemma natDegree_lastVarEquiv_adjugate_apply_le {L : Type*} [CommRing L] {n r d : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (n + 1)) L))
    (hA : ∀ i j, (lastVarEquiv L n (A i j)).natDegree ≤ d) (i j : Fin r) :
    (lastVarEquiv L n (A.adjugate i j)).natDegree ≤ (r - 1) * d := by
  have heq : (lastVarEquiv L n) (A.adjugate i j) =
      (A.map (lastVarEquiv L n : _ →+* _)).adjugate i j := by
    have hmat := congr_fun (congr_fun (RingHom.map_adjugate
      (lastVarEquiv L n : MvPolynomial (Fin (n + 1)) L →+* Polynomial (MvPolynomial (Fin n) L)) A)
      i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hmat
    exact hmat
  rw [heq]
  exact natDegree_adjugate_apply_le _ (fun a b ↦ hA a b) i j

private lemma coeff_finset_sum' {S ι : Type*} [Semiring S]
    (s : Finset ι) (f : ι → Polynomial S) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- **Hermann–Seidenberg effective degree bound for linear systems over polynomial rings**:
if `n ≥ 1`, `d ≥ 1`, `M : Matrix (Fin m) (Fin t) (MvPolynomial (Fin n) K)` has entries of total
degree at most `d` and normal rank `r`, and `b` has entries of total degree at most `D'`, then
any solution of `M.mulVec x = b` yields a solution with every entry of total degree at most
`linearSystemBound n r d D'`. -/
theorem exists_mulVec_totalDegree_le_linearSystemBound {K : Type*} [Field K]
    {n d m t D' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {M : Matrix (Fin m) (Fin t) (MvPolynomial (Fin n) K)}
    (hM : ∀ i j, (M i j).totalDegree ≤ d)
    {b : Fin m → MvPolynomial (Fin n) K}
    (hb : ∀ i, (b i).totalDegree ≤ D')
    (hsol : ∃ x : Fin t → MvPolynomial (Fin n) K, M.mulVec x = b) :
    ∃ xstar : Fin t → MvPolynomial (Fin n) K,
      M.mulVec xstar = b ∧
      ∀ j, (xstar j).totalDegree ≤
        linearSystemBound n
          (M.map (algebraMap (MvPolynomial (Fin n) K)
            (FractionRing (MvPolynomial (Fin n) K)))).rank d D' := by
  induction n generalizing K d m t D' with
  | zero => omega
  | succ n ih =>
    let L := RatFunc K
    have : Infinite L := infinite_ratFunc K
    let RL := MvPolynomial (Fin (n + 1)) L
    let FL := FractionRing RL
    let ι : MvPolynomial (Fin (n + 1)) K →+* RL :=
      _root_.MvPolynomial.map (algebraMap K L)
    let ML : Matrix (Fin m) (Fin t) RL := M.map ι
    let bL : Fin m → RL := fun i ↦ ι (b i)
    let r : ℕ :=
      (M.map (algebraMap (MvPolynomial (Fin (n + 1)) K)
        (FractionRing (MvPolynomial (Fin (n + 1)) K)))).rank
    have hr_L : (ML.map (algebraMap RL FL)).rank = r :=
      rank_map_algebraMap_mvPolynomial (L := L) M
    suffices hL : ∃ xL : Fin t → RL,
        ML.mulVec xL = bL ∧ ∀ j, (xL j).totalDegree ≤ linearSystemBound (n + 1) r d D' by
      exact exists_mulVec_totalDegree_le_of_fieldExtension hL
    have hML_deg : ∀ i j, (ML i j).totalDegree ≤ d := fun i j ↦
      (totalDegree_map_le' _ _).trans (hM i j)
    have hbL_deg : ∀ i, (bL i).totalDegree ≤ D' := fun i ↦
      (totalDegree_map_le' _ _).trans (hb i)
    obtain ⟨x₀, hx₀⟩ := hsol
    have hsol_L : ∃ xL : Fin t → RL, ML.mulVec xL = bL := by
      refine ⟨fun j ↦ ι (x₀ j), ?_⟩
      refine funext fun i ↦ ?_
      have hi := congr_arg ι (congr_fun hx₀ i)
      simpa [ML, bL, Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
    by_cases hr0 : r = 0
    · rw [hr0]
      have hML0 : ML = 0 := by
        refine Matrix.ext fun i j ↦ ?_
        by_contra hne
        let I1 : Fin 1 ↪ Fin m := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        let J1 : Fin 1 ↪ Fin t := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        have hdet : ((ML.map (algebraMap RL FL)).submatrix I1 J1).det ≠ 0 := by
          have : ((ML.map (algebraMap RL FL)).submatrix I1 J1).det =
              algebraMap RL FL (ML i j) := by
            simp [I1, J1]
            rfl
          rw [this]
          exact fun h0 ↦ hne (IsFractionRing.injective RL FL (by simpa using h0))
        have hge : 1 ≤ (ML.map (algebraMap RL FL)).rank :=
          Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨I1, J1, hdet⟩
        omega
      obtain ⟨xL, hxL⟩ := hsol_L
      have hbL0 : bL = 0 := by
        rw [← hxL, hML0, Matrix.zero_mulVec]
      refine ⟨0, ?_, fun j ↦ by simp⟩
      rw [Matrix.mulVec_zero, hbL0]
    · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hle_rank : r ≤ (ML.map (algebraMap RL FL)).rank := hr_L.symm.le
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero] at hle_rank
      obtain ⟨I, J, hΔF⟩ := hle_rank
      have hΔ0 : (ML.submatrix I J).det ≠ 0 := by
        intro h0
        apply hΔF
        rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
      let Δ₀ : RL := (ML.submatrix I J).det
      let δ : ℕ := Δ₀.totalDegree
      have hδ_le : δ ≤ r * d := totalDegree_det_le (ML.submatrix I J) (fun a b ↦ hML_deg _ _)
      obtain ⟨Φ, c, hc_ne, hΦ_deg, hΔ_monic, hΔ_nat, hΔ_tot⟩ := exists_monic_lastVar_shear hΔ0
      let Δ : RL := C c⁻¹ * Φ Δ₀
      let Mt : Matrix (Fin m) (Fin t) RL := ML.map Φ
      let bt : Fin m → RL := fun i ↦ Φ (bL i)
      have hMt_deg : ∀ i j, (Mt i j).totalDegree ≤ d := fun i j ↦
        (hΦ_deg (ML i j)).symm ▸ hML_deg i j
      have hbt_deg : ∀ i, (bt i).totalDegree ≤ D' := fun i ↦
        (hΦ_deg (bL i)).symm ▸ hbL_deg i
      have hr_Mt : (Mt.map (algebraMap RL FL)).rank = r :=
        (rank_map_algEquiv_mvPolynomial Φ ML).trans hr_L
      obtain ⟨xt₀, hxt₀⟩ : ∃ xt : Fin t → RL, Mt.mulVec xt = bt := by
        obtain ⟨xL, hxL⟩ := hsol_L
        refine ⟨fun j ↦ Φ (xL j), ?_⟩
        refine funext fun i ↦ ?_
        have hi := congr_arg Φ (congr_fun hxL i)
        simpa [Mt, bt, Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
      have hdet_Mt : (Mt.submatrix I J).det = Φ Δ₀ := by
        dsimp [Mt, Δ₀]
        exact (RingHom.map_det (Φ : RL →+* RL) (ML.submatrix I J)).symm
      have hdet_Mt_eq : (Mt.submatrix I J).det = C c * Δ := by
        rw [hdet_Mt]
        dsimp [Δ]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
      have hdet_Mt_ne : (Mt.submatrix I J).det ≠ 0 := by
        rw [hdet_Mt]
        exact fun h0 ↦ hΔ0 (Φ.injective (by simpa using h0))
      have hsol_Mt_F : ∃ xtF : Fin t → FL,
          (Mt.map (algebraMap RL FL)).mulVec xtF = algebraMap RL FL ∘ bt := by
        refine ⟨algebraMap RL FL ∘ xt₀, ?_⟩
        refine funext fun i ↦ ?_
        simp [Matrix.mulVec, dotProduct, ← hxt₀]
      let y : Fin t → RL := fun j ↦ C c⁻¹ * cramerVector Mt I J bt j
      have hMy : Mt.mulVec y = Δ • bt := by
        have hcram := mulVec_cramerVector hr_Mt hdet_Mt_ne hsol_Mt_F
        have hsmul : y = (C c⁻¹ : RL) • cramerVector Mt I J bt := by
          refine funext fun j ↦ ?_; simp [y, smul_eq_mul]
        rw [hsmul, Matrix.mulVec_smul, hcram, hdet_Mt_eq]
        refine funext fun i ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
      have hy_deg : ∀ j, (y j).totalDegree ≤ D' + (r - 1) * d := by
        intro j
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        by_cases hj : j ∈ Set.range J
        · obtain ⟨a, rfl⟩ := hj
          rw [cramerVector_apply_emb, Matrix.mulVec, dotProduct]
          refine (totalDegree_finset_sum_le' Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)
          refine (totalDegree_mul _ _).trans ?_
          have hadj := totalDegree_adjugate_apply_le (Mt.submatrix I J)
            (fun u v ↦ hMt_deg _ _) a k
          have hbk : ((bt ∘ I) k).totalDegree ≤ D' := hbt_deg (I k)
          omega
        · rw [cramerVector_apply_notMem _ _ _ _ hj, totalDegree_zero]
          exact Nat.zero_le _
      suffices htilde : ∃ xtstar : Fin t → RL,
          Mt.mulVec xtstar = bt ∧
          ∀ j, (xtstar j).totalDegree ≤ linearSystemBound (n + 1) r d D' by
        obtain ⟨xtstar, hxt_eq, hxt_deg⟩ := htilde
        refine ⟨fun j ↦ Φ.symm (xtstar j), ?_, fun j ↦ ?_⟩
        · refine funext fun i ↦ ?_
          apply Φ.injective
          have hi := congr_fun hxt_eq i
          simpa [Mt, bt, Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
        · have hdeg := hΦ_deg (Φ.symm (xtstar j))
          rw [AlgEquiv.apply_symm_apply] at hdeg
          rw [← hdeg]
          exact hxt_deg j
      by_cases hδ0 : δ = 0
      · have hΔ_one : Δ = 1 := by
          have h1 : lastVarEquiv L n Δ = 1 :=
            Polynomial.eq_one_of_monic_natDegree_zero hΔ_monic (hΔ_nat.trans hδ0)
          exact (lastVarEquiv L n).injective (by simpa using h1)
        refine ⟨y, ?_, fun j ↦ ?_⟩
        · rw [hMy, hΔ_one, one_smul]
        · have h1 : D' + (r - 1) * d ≤ D' + r * d := by
            gcongr
            exact Nat.sub_le r 1
          exact (hy_deg j).trans (h1.trans (add_mul_le_linearSystemBound (Nat.succ_pos n) r d D'))
      · have hδ_pos : 1 ≤ δ := Nat.pos_of_ne_zero hδ0
        have hΔ_tot' : Δ.totalDegree = δ := hΔ_tot
        have hΔ_monic' : (lastVarEquiv L n Δ).Monic := hΔ_monic
        have hΔ_nat' : (lastVarEquiv L n Δ).natDegree = δ := hΔ_nat
        let q' : Fin t → RL := fun j ↦ Classical.choose
          (exists_div_monic_lastVar_totalDegree_le hΔ_tot' hΔ_monic' hΔ_nat' (y j))
        have hdivY := fun j ↦ Classical.choose_spec
          (exists_div_monic_lastVar_totalDegree_le hΔ_tot' hΔ_monic' hΔ_nat' (y j))
        let y' : Fin t → RL := fun j ↦ Classical.choose (hdivY j)
        have hy'spec : ∀ j, y j = q' j * Δ + y' j ∧
            (lastVarEquiv L n (y' j)).natDegree < δ ∧
            (y' j).totalDegree ≤ (y j).totalDegree ∧
            (δ ≤ (y j).totalDegree → (q' j).totalDegree ≤ (y j).totalDegree - δ) ∧
            ((y j).totalDegree < δ → q' j = 0 ∧ y' j = y j) := by
          intro j
          have hs := Classical.choose_spec (hdivY j)
          exact ⟨hs.1, hs.2.1 hδ_pos, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
        have hq'_deg : ∀ j, (q' j).totalDegree ≤ D' + (r - 1) * d := fun j ↦ by
          by_cases hge : δ ≤ (y j).totalDegree
          · exact ((hy'spec j).2.2.2.1 hge).trans (Nat.sub_le_of_le_add ((hy_deg j).trans
              (Nat.le_add_right _ _)))
          · rw [((hy'spec j).2.2.2.2 (Nat.lt_of_not_le hge)).1, totalDegree_zero]
            exact Nat.zero_le _
        have hMq'_deg : ∀ i j, (Mt i j * q' j).totalDegree ≤ D' + r * d := fun i j ↦ by
          refine (totalDegree_mul _ _).trans ?_
          by_cases hge : δ ≤ (y j).totalDegree
          · have h1 := (hy'spec j).2.2.2.1 hge
            have h2 := hMt_deg i j
            have h3 := hy_deg j
            have hr_eq : (r - 1) * d + d = r * d := by
              calc
                (r - 1) * d + d = (r - 1 + 1) * d := by ring
                _ = r * d := by rw [Nat.sub_add_cancel hr_pos]
            omega
          · rw [((hy'spec j).2.2.2.2 (Nat.lt_of_not_le hge)).1, totalDegree_zero, add_zero]
            exact (hMt_deg i j).trans (by
              calc
                d = 1 * d := (one_mul d).symm
                _ ≤ r * d := Nat.mul_le_mul_right d hr_pos
                _ ≤ D' + r * d := Nat.le_add_left _ _)
        let b' : Fin m → RL := bt - Mt.mulVec q'
        let x' : Fin t → RL := xt₀ - q'
        have hx'eq : Mt.mulVec x' = b' := by
          simp [x', b', Matrix.mulVec_sub, hxt₀]
        have hb'_deg : ∀ i, (b' i).totalDegree ≤ D' + r * d := fun i ↦ by
          dsimp [b']
          refine (totalDegree_sub _ _).trans (max_le ((hbt_deg i).trans (Nat.le_add_right _ _)) ?_)
          rw [Matrix.mulVec, dotProduct]
          exact (totalDegree_finset_sum_le' Finset.univ _).trans
            (Finset.sup_le fun j _ ↦ hMq'_deg i j)
        have hΔb' : Δ • b' = Mt.mulVec y' := by
          have hy'_eq : y' = y - Δ • q' := by
            refine funext fun j ↦ ?_
            have h := (hy'spec j).1
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [h]; ring
          rw [hy'_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hMy]
          refine funext fun i ↦ ?_
          simp [b', mul_sub]
        have hb'_nat : ∀ i, (lastVarEquiv L n (b' i)).natDegree ≤ d - 1 := fun i ↦ by
          by_cases hb0 : lastVarEquiv L n (b' i) = 0
          · simp [hb0]
          · have hmul_nat : (lastVarEquiv L n (Δ * b' i)).natDegree ≤ δ + d - 1 := by
              have hi := congr_fun hΔb' i
              rw [Pi.smul_apply, smul_eq_mul] at hi
              rw [hi, Matrix.mulVec, dotProduct, map_sum]
              refine (Polynomial.natDegree_sum_le Finset.univ _).trans
                (Finset.sup_le fun j _ ↦ ?_)
              dsimp only [Function.comp_apply]
              rw [map_mul]
              refine Polynomial.natDegree_mul_le.trans ?_
              have hMnat : (lastVarEquiv L n (Mt i j)).natDegree ≤ d :=
                (natDegree_lastVarEquiv_le _).trans (hMt_deg i j)
              have hy'nat : (lastVarEquiv L n (y' j)).natDegree ≤ δ - 1 :=
                Nat.le_pred_of_lt (hy'spec j).2.1
              omega
            rw [map_mul, hΔ_monic'.natDegree_mul' hb0, hΔ_nat'] at hmul_nat
            omega
        have hsol_b'_F : ∃ xF : Fin t → FL,
            (Mt.map (algebraMap RL FL)).mulVec xF = algebraMap RL FL ∘ b' := by
          refine ⟨algebraMap RL FL ∘ x', ?_⟩
          refine funext fun i ↦ ?_
          simp [Matrix.mulVec, dotProduct, ← hx'eq]
        let y'' : Fin t → RL := fun j ↦ C c⁻¹ * cramerVector Mt I J b' j
        let w : Fin t → Fin t → RL := fun j j' ↦ C c⁻¹ * nullVector Mt I J j j'
        have hMy'' : Mt.mulVec y'' = Δ • b' := by
          have hcram := mulVec_cramerVector hr_Mt hdet_Mt_ne hsol_b'_F
          have hsmul : y'' = (C c⁻¹ : RL) • cramerVector Mt I J b' := by
            refine funext fun j ↦ ?_; simp [y'', smul_eq_mul]
          rw [hsmul, Matrix.mulVec_smul, hcram, hdet_Mt_eq]
          refine funext fun i ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
        have hy''_nat : ∀ a : Fin r, (lastVarEquiv L n (y'' (J a))).natDegree ≤ r * d - 1 := by
          intro a
          dsimp [y'']
          rw [cramerVector_apply_emb, map_mul, lastVarEquiv_C]
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [Matrix.mulVec, dotProduct, map_sum]
          refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)
          dsimp only [Function.comp_apply]
          rw [map_mul]
          refine Polynomial.natDegree_mul_le.trans ?_
          have hadj := natDegree_lastVarEquiv_adjugate_apply_le (Mt.submatrix I J)
            (fun u v ↦ (natDegree_lastVarEquiv_le _).trans (hMt_deg _ _)) a k
          have hbk := hb'_nat (I k)
          have hr_eq : (r - 1) * d + (d - 1) = r * d - 1 := by
            have hrd : 1 ≤ r * d := Nat.mul_pos hr_pos hd
            have : (r - 1) * d + d = r * d := by
              calc
                (r - 1) * d + d = (r - 1 + 1) * d := by ring
                _ = r * d := by rw [Nat.sub_add_cancel hr_pos]
            omega
          omega
        have hw_zero : ∀ j, j ∉ Set.range J → Mt.mulVec (w j) = 0 := fun j hj ↦ by
          refine funext fun i ↦ ?_
          have h0 := congr_fun (mulVec_nullVector_eq_zero hr_Mt hdet_Mt_ne hj) i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
          calc
            ∑ j' : Fin t, Mt i j' * w j j' =
                C c⁻¹ * ∑ j' : Fin t, Mt i j' * nullVector Mt I J j j' := by
              dsimp only [w]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              ring
            _ = C c⁻¹ * 0 := by rw [h0]
            _ = 0 := mul_zero _
        have hw_self : ∀ j, j ∉ Set.range J → w j j = Δ := fun j hj ↦ by
          dsimp [w]
          rw [nullVector_apply_self Mt I J hj, hdet_Mt_eq, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hc_ne, map_one, one_mul]
        have hw_not : ∀ j j', j ∉ Set.range J → j' ∉ Set.range J → j' ≠ j → w j j' = 0 :=
          fun j j' _ hj' hne ↦ by
            dsimp [w]
            rw [nullVector_apply_of_ne Mt I J hj' hne, mul_zero]
        have hw_nat : ∀ j (a : Fin r), (lastVarEquiv L n (w j (J a))).natDegree ≤ r * d := by
          intro j a
          dsimp [w]
          rw [nullVector_apply_emb, map_mul, lastVarEquiv_C, map_neg]
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [Polynomial.natDegree_neg, Matrix.mulVec, dotProduct, map_sum]
          refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)
          dsimp only [Function.comp_apply]
          rw [map_mul]
          refine Polynomial.natDegree_mul_le.trans ?_
          have hadj := natDegree_lastVarEquiv_adjugate_apply_le (Mt.submatrix I J)
            (fun u v ↦ (natDegree_lastVarEquiv_le _).trans (hMt_deg _ _)) a k
          have hMk : (lastVarEquiv L n (Mt (I k) j)).natDegree ≤ d :=
            (natDegree_lastVarEquiv_le _).trans (hMt_deg (I k) j)
          have hr_eq : (r - 1) * d + d = r * d := by
            calc
              (r - 1) * d + d = (r - 1 + 1) * d := by ring
              _ = r * d := by rw [Nat.sub_add_cancel hr_pos]
          omega
        let u_div : Fin t → RL := fun j ↦ Classical.choose
          (exists_div_monic_lastVar_totalDegree_le hΔ_tot' hΔ_monic' hΔ_nat' (x' j))
        have hdivX := fun j ↦ Classical.choose_spec
          (exists_div_monic_lastVar_totalDegree_le hΔ_tot' hΔ_monic' hΔ_nat' (x' j))
        let remX : Fin t → RL := fun j ↦ Classical.choose (hdivX j)
        have hremX : ∀ j, x' j = u_div j * Δ + remX j ∧
            (lastVarEquiv L n (remX j)).natDegree < δ := fun j ↦ by
          have hs := Classical.choose_spec (hdivX j)
          exact ⟨hs.1, hs.2.1 hδ_pos⟩
        let xhat : Fin t → RL := x' -
          ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range J), u_div j • w j
        have hxhat_eq : Mt.mulVec xhat = b' := by
          dsimp only [xhat]
          rw [Matrix.mulVec_sub, hx'eq]
          have hzero : Mt.mulVec (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range J),
              u_div j • w j) = 0 := by
            rw [Matrix.mulVec_sum]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_filter] at hj
            rw [Matrix.mulVec_smul, hw_zero j hj.2, smul_zero]
          rw [hzero, sub_zero]
        have hxhat_notJ : ∀ j, j ∉ Set.range J →
            (lastVarEquiv L n (xhat j)).natDegree < δ := by
          intro j hj
          have hxj : xhat j = remX j := by
            dsimp [xhat]
            rw [Finset.sum_apply]
            have hsum : (∑ j' ∈ Finset.univ.filter (fun j' ↦ j' ∉ Set.range J),
                (u_div j' • w j') j) = u_div j * Δ := by
              rw [Finset.sum_eq_single j]
              · simp [hw_self j hj]
              · intro j' hj' hne
                rw [Finset.mem_filter] at hj'
                simp [hw_not j' j hj'.2 hj hne.symm]
              · intro hnot
                exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim
            rw [hsum, (hremX j).1]
            ring
          rw [hxj]
          exact (hremX j).2
        have hxhat_J : ∀ a : Fin r,
            (lastVarEquiv L n (xhat (J a))).natDegree ≤ r * d - 1 := by
          intro a
          have hdet_eq := det_mul_apply_eq_cramerVector_add_sum_nullVector
            hr_Mt hdet_Mt_ne hxhat_eq a
          have hΔxhat : Δ * xhat (J a) = y'' (J a) +
              ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range J),
                xhat j * w j (J a) := by
            have hscaled := congr_arg (fun z ↦ C c⁻¹ * z) hdet_eq
            rw [← mul_assoc, hdet_Mt_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne,
              map_one, one_mul, mul_add, Finset.mul_sum] at hscaled
            rw [hscaled]
            dsimp only [y'', w]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          have hmul_nat : (lastVarEquiv L n (Δ * xhat (J a))).natDegree ≤ δ + (r * d - 1) := by
            rw [hΔxhat, map_add]
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (hy''_nat a).trans (Nat.le_add_left _ _)
            · rw [map_sum]
              refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
              rw [Finset.mem_filter] at hj
              dsimp only [Function.comp_apply]
              rw [map_mul]
              refine Polynomial.natDegree_mul_le.trans ?_
              have hx_nat : (lastVarEquiv L n (xhat j)).natDegree ≤ δ - 1 :=
                Nat.le_pred_of_lt (hxhat_notJ j hj.2)
              have hw_n := hw_nat j a
              have hrd : 1 ≤ r * d := Nat.mul_pos hr_pos hd
              omega
          by_cases hx0 : lastVarEquiv L n (xhat (J a)) = 0
          · simp [hx0]
          · rw [map_mul, hΔ_monic'.natDegree_mul' hx0, hΔ_nat'] at hmul_nat
            omega
        have hxhat_nat : ∀ j : Fin t, (lastVarEquiv L n (xhat j)).natDegree ≤ r * d - 1 := by
          intro j
          by_cases hj : j ∈ Set.range J
          · obtain ⟨a, rfl⟩ := hj
            exact hxhat_J a
          · have hlt := hxhat_notJ j hj
            have : δ ≤ r * d := hδ_le
            omega
        cases n with
        | zero =>
          have hxhat_deg : ∀ j, (xhat j).totalDegree ≤ r * d - 1 := fun j ↦ by
            rw [totalDegree_finOne_eq_natDegree]
            exact hxhat_nat j
          let xtstar : Fin t → RL := xhat + q'
          refine ⟨xtstar, ?_, fun j ↦ ?_⟩
          · rw [Matrix.mulVec_add, hxhat_eq]
            dsimp [b']
            ring
          · dsimp [xtstar]
            refine (totalDegree_add _ _).trans (max_le ?_ ?_)
            · have hrd : r * d - 1 ≤ D' + r * d := Nat.sub_le _ _ |>.trans (Nat.le_add_left _ _)
              exact (hxhat_deg j).trans hrd
            · have hr1 : D' + (r - 1) * d ≤ D' + r * d := by
                gcongr
                exact Nat.sub_le r 1
              exact (hq'_deg j).trans hr1
        | succ n' =>
          let A := MvPolynomial (Fin (n' + 1)) L
          let M' : Matrix (Fin (r * ((r + 1) * d))) (Fin (t * (r * d))) A :=
            fun p q ↦
              let a := (finProdFinEquiv.symm p).fst
              let ν := (finProdFinEquiv.symm p).snd
              let j := (finProdFinEquiv.symm q).fst
              let ℓ := (finProdFinEquiv.symm q).snd
              if (ℓ : ℕ) ≤ (ν : ℕ) then
                (lastVarEquiv L (n' + 1) (Mt (I a) j)).coeff ((ν : ℕ) - (ℓ : ℕ))
              else 0
          let b'' : Fin (r * ((r + 1) * d)) → A := fun p ↦
            let a := (finProdFinEquiv.symm p).fst
            let ν := (finProdFinEquiv.symm p).snd
            (lastVarEquiv L (n' + 1) (b' (I a))).coeff (ν : ℕ)
          let reassemble : (Fin (t * (r * d)) → A) → (Fin t → RL) := fun u j ↦
            (lastVarEquiv L (n' + 1)).symm
              (∑ ℓ : Fin (r * d), Polynomial.C (u (finProdFinEquiv (j, ℓ))) *
                Polynomial.X ^ (ℓ : ℕ))
          have hM'_deg : ∀ p q, (M' p q).totalDegree ≤ d := fun p q ↦ by
            dsimp [M']
            split_ifs
            · exact (totalDegree_coeff_lastVarEquiv_le _ _).trans (hMt_deg _ _)
            · simp
          have hb''_deg : ∀ p, (b'' p).totalDegree ≤ D' + r * d := fun p ↦ by
            dsimp [b'']
            exact (totalDegree_coeff_lastVarEquiv_le _ _).trans (hb'_deg _)
          have hcoeff_reassemble : ∀ (u : Fin (t * (r * d)) → A) (a : Fin r) (ν : ℕ),
              (lastVarEquiv L (n' + 1) (Mt.mulVec (reassemble u) (I a))).coeff ν =
                ∑ j : Fin t, ∑ ℓ : Fin (r * d),
                  (if (ℓ : ℕ) ≤ ν then
                    (lastVarEquiv L (n' + 1) (Mt (I a) j)).coeff (ν - (ℓ : ℕ)) *
                      u (finProdFinEquiv (j, ℓ))
                  else 0) := by
            intro u a ν
            rw [Matrix.mulVec, dotProduct, map_sum, coeff_finset_sum']
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul]
            dsimp [reassemble]
            rw [AlgEquiv.apply_symm_apply, Finset.mul_sum, coeff_finset_sum']
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [← mul_assoc, mul_comm (lastVarEquiv L (n' + 1) (Mt (I a) j)) _, mul_assoc,
              Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
            split_ifs <;> ring
          have hiff : ∀ u : Fin (t * (r * d)) → A,
              M'.mulVec u = b'' ↔ ∀ a : Fin r, Mt.mulVec (reassemble u) (I a) = b' (I a) := by
            intro u
            constructor
            · intro hu a
              apply (lastVarEquiv L (n' + 1)).injective
              ext ν : 2
              rw [hcoeff_reassemble]
              by_cases hν : ν < (r + 1) * d
              · have hrow := congr_fun hu (finProdFinEquiv (a, ⟨ν, hν⟩))
                rw [Matrix.mulVec, dotProduct] at hrow
                have hsum_prod : (∑ q : Fin (t * (r * d)),
                    M' (finProdFinEquiv (a, ⟨ν, hν⟩)) q * u q) =
                    ∑ j : Fin t, ∑ ℓ : Fin (r * d),
                      M' (finProdFinEquiv (a, ⟨ν, hν⟩)) (finProdFinEquiv (j, ℓ)) *
                        u (finProdFinEquiv (j, ℓ)) := by
                  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
                rw [hsum_prod] at hrow
                dsimp only [M', b''] at hrow
                simp only [Equiv.symm_apply_apply, ite_mul, zero_mul] at hrow
                exact hrow
              · have hν_ge : (r + 1) * d ≤ ν := Nat.le_of_not_lt hν
                have hRHS : (lastVarEquiv L (n' + 1) (b' (I a))).coeff ν = 0 := by
                  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
                  have hnat_b := hb'_nat (I a)
                  have hd_le : d ≤ r * d := Nat.le_mul_of_pos_left d hr_pos
                  have hmul : (r + 1) * d = r * d + d := by ring
                  omega
                rw [hRHS, Finset.sum_eq_zero]
                intro j _
                refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
                split_ifs with hℓ
                · have hdegM : (lastVarEquiv L (n' + 1) (Mt (I a) j)).natDegree ≤ d :=
                    (natDegree_lastVarEquiv_le _).trans (hMt_deg _ _)
                  have hlt : d < ν - (ℓ : ℕ) := by
                    have hℓlt : (ℓ : ℕ) < r * d := ℓ.isLt
                    have hmul : (r + 1) * d = r * d + d := by ring
                    omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegM.trans_lt hlt), zero_mul]
                · rfl
            · intro hM
              refine funext fun p ↦ ?_
              rcases hpf : finProdFinEquiv.symm p with ⟨a, ν⟩
              rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
                Fintype.sum_prod_type]
              have ha := congr_arg (fun z ↦ (lastVarEquiv L (n' + 1) z).coeff (ν : ℕ)) (hM a)
              rw [hcoeff_reassemble] at ha
              dsimp only [M', b'']
              simp only [hpf, Equiv.symm_apply_apply, ite_mul, zero_mul]
              exact ha
          let uhat : Fin (t * (r * d)) → A := fun q ↦
            let j := (finProdFinEquiv.symm q).fst
            let ℓ := (finProdFinEquiv.symm q).snd
            (lastVarEquiv L (n' + 1) (xhat j)).coeff (ℓ : ℕ)
          have hreassemble_uhat : reassemble uhat = xhat := by
            refine funext fun j ↦ ?_
            apply (lastVarEquiv L (n' + 1)).injective
            dsimp [reassemble]
            rw [AlgEquiv.apply_symm_apply]
            have hnat : (lastVarEquiv L (n' + 1) (xhat j)).natDegree < r * d := by
              have hrd : 1 ≤ r * d := Nat.mul_pos hr_pos hd
              have := hxhat_nat j
              omega
            dsimp only [uhat]
            simp only [Equiv.symm_apply_apply]
            rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
              Polynomial.C ((lastVarEquiv L (n' + 1) (xhat j)).coeff i) * Polynomial.X ^ i)]
            simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
            exact ((lastVarEquiv L (n' + 1) (xhat j)).as_sum_range' (r * d) hnat).symm
          have huhat_sol : M'.mulVec uhat = b'' := (hiff uhat).mpr fun a ↦ by
            rw [hreassemble_uhat, hxhat_eq]
          obtain ⟨ustar, hustar_sol, hustar_deg⟩ :=
            ih (Nat.succ_pos n') hd hM'_deg hb''_deg ⟨uhat, huhat_sol⟩
          let r' :=
            (M'.map (algebraMap A (FractionRing A))).rank
          have hr'_le : r' ≤ r * (r + 1) * d := by
            calc
              r' ≤ Fintype.card (Fin (r * ((r + 1) * d))) := Matrix.rank_le_card_height _
              _ = r * (r + 1) * d := by rw [Fintype.card_fin]; ring
          let B' := linearSystemBound (n' + 1) (r * (r + 1) * d) d (D' + r * d)
          have hustar_deg' : ∀ q, (ustar q).totalDegree ≤ B' := fun q ↦
            (hustar_deg q).trans (linearSystemBound_mono hr'_le le_rfl le_rfl)
          let xstar' : Fin t → RL := reassemble ustar
          have hxstar'_eq : Mt.mulVec xstar' = b' :=
            mulVec_eq_of_submatrix_row_eq hr_Mt hdet_Mt_ne hsol_b'_F ((hiff ustar).mp hustar_sol)
          have hxstar'_deg : ∀ j, (xstar' j).totalDegree ≤ B' + (r * d - 1) := by
            intro j
            let Pj : Polynomial A :=
              ∑ ℓ : Fin (r * d), Polynomial.C (ustar (finProdFinEquiv (j, ℓ))) *
                Polynomial.X ^ (ℓ : ℕ)
            have hPj_nat : Pj.natDegree ≤ r * d - 1 := by
              refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun ℓ _ ↦ ?_)
              dsimp only [Function.comp_apply]
              refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
              refine (Polynomial.natDegree_X_pow_le _).trans ?_
              exact Nat.le_pred_of_lt ℓ.isLt
            refine totalDegree_lastVarEquiv_symm_le hPj_nat fun ν hν ↦ ?_
            have hν_lt : ν < r * d := by
              have hrd : 1 ≤ r * d := Nat.mul_pos hr_pos hd
              omega
            have hcoeff : Pj.coeff ν = ustar (finProdFinEquiv (j, ⟨ν, hν_lt⟩)) := by
              dsimp [Pj]
              rw [coeff_finset_sum']
              rw [Finset.sum_eq_single ⟨ν, hν_lt⟩]
              · simp
              · intro ℓ _ hne
                have hne_val : (ℓ : ℕ) ≠ ν := fun h ↦ hne (Fin.ext h)
                simp [hne_val.symm]
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
            rw [hcoeff]
            exact hustar_deg' _
          let xtstar : Fin t → RL := xstar' + q'
          refine ⟨xtstar, ?_, fun j ↦ ?_⟩
          · rw [Matrix.mulVec_add, hxstar'_eq]
            dsimp [b']
            ring
          · dsimp [xtstar]
            refine (totalDegree_add _ _).trans (max_le ?_ ?_)
            · have hle : B' + (r * d - 1) ≤ B' + r * d := Nat.add_le_add_left (Nat.sub_le _ _) _
              exact (hxstar'_deg j).trans hle
            · have hB'_ge : D' + r * d ≤ B' :=
                (Nat.le_add_right (D' + r * d) _).trans
                  (add_mul_le_linearSystemBound (Nat.succ_pos n') (r * (r + 1) * d) d (D' + r * d))
              have hr1 : D' + (r - 1) * d ≤ D' + r * d := by
                gcongr
                exact Nat.sub_le r 1
              have hq_le : D' + (r - 1) * d ≤ B' + r * d :=
                hr1.trans (hB'_ge.trans (Nat.le_add_right _ _))
              exact (hq'_deg j).trans hq_le

end LinearSystems

end PaperLib.RingTheory.MvPolynomial
