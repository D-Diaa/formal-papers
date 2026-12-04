/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ClusterAlgebra.CompatiblePairMutation
public import PaperLib.Algebra.ClusterAlgebra.FreeDilog

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Cluster Algebras, Mutation Isomorphisms, and Pointed Degrees

This module develops Berenstein--Zelevinsky quantum cluster algebras over arbitrary (possibly
infinite) index types `(K, Kex)` attached to a `QuantumCluster.CompatibleMatrixPair K Kex`:

1. **Berenstein--Zelevinsky lattice isometry and quantum mutation isomorphism `mu_k^*`**:
   Mutation exponents `QuantumCluster.bzMutatePosExp` and `QuantumCluster.bzMutateNegExp`,
   involutive lattice isometry `QuantumCluster.bzMutateELinEquiv`, and the `R`-algebra
   isomorphism `QuantumCluster.bzMutateSkewFracEquiv` between Goldie skew fraction division
   rings `IndexSkewFrac (P.bzMutate k).Λ_alt v ≃ₐ[R] IndexSkewFrac P.Λ_alt v` with exact
   generator exchange formulas `QuantumCluster.bzMutateSkewFracEquiv_gen_self` and
   `QuantumCluster.bzMutateSkewFracEquiv_gen_ne`.
2. **Quantum cluster variables, monomials, quantum cluster algebra, and permutation action**:
   Iterated word equivalences `QuantumCluster.bzMutateWordSkewFracEquiv`,
   `QuantumCluster.quantumClusterVariable`, `QuantumCluster.quantumClusterVariables`,
   `QuantumCluster.quantumClusterMonomial`, `QuantumCluster.quantumClusterMonomials`,
   `QuantumCluster.quantumClusterAlgebra`, and permutation equivariance
   `QuantumCluster.permActSkewFracEquiv`.
3. **Pointed elements, uniqueness of pointed degree, `g`-vector mutation, and `B_2` witnesses**:
   `QuantumCluster.CompatibleMatrixPair.mulBVec`, `QuantumCluster.IsPointed`, uniqueness
   `QuantumCluster.IsPointed.unique_deg`, `QuantumCluster.pointedDeg`,
   `QuantumCluster.gVectorMutationStep`, and rank-2 (`B_2`) witnesses.

All proofs use standard Lean axioms.

## Main declarations

* `QuantumCluster.bzMutatePosExp`, `QuantumCluster.bzMutateNegExp`,
  `QuantumCluster.bzMutateELinEquiv`, `QuantumCluster.bzMutateSkewFracEquiv`,
  `QuantumCluster.bzMutateSkewFracEquiv_gen_self`, `QuantumCluster.bzMutateSkewFracEquiv_gen_ne`
* `QuantumCluster.bzMutateWordSkewFracEquiv`, `QuantumCluster.quantumClusterVariable`,
  `QuantumCluster.quantumClusterVariables`, `QuantumCluster.quantumClusterMonomial`,
  `QuantumCluster.quantumClusterMonomials`, `QuantumCluster.quantumClusterAlgebra`,
  `QuantumCluster.permActSkewFracEquiv`
* `QuantumCluster.CompatibleMatrixPair.mulBVec`, `QuantumCluster.IsPointed`,
  `QuantumCluster.IsPointed.unique_deg`, `QuantumCluster.pointedDeg`,
  `QuantumCluster.gVectorMutationStep`
-/

public section

namespace QuantumCluster

open QuantumTorus QuantumTorus.LatticeTorus LaurentPolynomial

/-! ### 1. Berenstein-Zelevinsky Lattice Isometry and Mutation Isomorphism -/

section MutationIsomorphism

private theorem finsupp_finset_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (x : α) :
    (∑ c ∈ s, f c) x = ∑ c ∈ s, f c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

variable {K Kex : Type*}

/-- Positive-part exchange exponent `a'` in direction `k : Kex`:
`a'_i = -1` at `i = P.row k` and `(-P.B i k)⁺` for `i ≠ P.row k`. -/
noncomputable def bzMutatePosExp [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) :
    K →₀ ℤ :=
  -Finsupp.single (P.row k) 1 +
    ∑ r ∈ (P.col_support_finite k).toFinset.erase (P.row k),
      (-P.B r k)⁺ • Finsupp.single r 1

/-- Definitional unfolding of `bzMutatePosExp`. -/
theorem bzMutatePosExp_def [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) :
    bzMutatePosExp P k =
      -Finsupp.single (P.row k) 1 +
        ∑ r ∈ (P.col_support_finite k).toFinset.erase (P.row k),
          (-P.B r k)⁺ • Finsupp.single r 1 := by
  with_unfolding_all rfl

/-- Entrywise formula for `bzMutatePosExp P k`. -/
theorem bzMutatePosExp_apply [DecidableEq K]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (i : K) :
    bzMutatePosExp P k i = if i = P.row k then -1 else (-P.B i k)⁺ := by
  rw [bzMutatePosExp_def, Finsupp.add_apply, Finsupp.neg_apply, finsupp_finset_sum_apply,
    Finsupp.single_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hi : i = P.row k
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hsum0 : (∑ x ∈ (P.col_support_finite k).toFinset.erase (P.row k),
        if x = P.row k then (-P.B x k)⁺ else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      exact ite_eq_right (Finset.ne_of_mem_erase hx)
    rw [hsum0, add_zero]
  · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi, neg_zero, zero_add]
    by_cases hmem : i ∈ (P.col_support_finite k).toFinset
    · have her : i ∈ (P.col_support_finite k).toFinset.erase (P.row k) :=
        Finset.mem_erase.mpr ⟨hi, hmem⟩
      rw [Finset.sum_eq_single i]
      · exact ite_eq_left rfl
      · intro x _ hxi
        exact ite_eq_right hxi
      · intro hnot; exact absurd her hnot
    · have hb0 : P.B i k = 0 := by
        by_contra hne
        exact hmem ((P.col_support_finite k).mem_toFinset.mpr hne)
      rw [hb0, neg_zero, posPart_zero]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : x ≠ i := fun h ↦ hmem (h ▸ Finset.erase_subset _ _ hx)
      exact ite_eq_right hne

/-- Negative-part exchange exponent `a''` in direction `k : Kex`:
`a''_i = -1` at `i = P.row k` and `(P.B i k)⁺` for `i ≠ P.row k`. -/
noncomputable def bzMutateNegExp [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) :
    K →₀ ℤ :=
  -Finsupp.single (P.row k) 1 +
    ∑ r ∈ (P.col_support_finite k).toFinset.erase (P.row k),
      (P.B r k)⁺ • Finsupp.single r 1

/-- Definitional unfolding of `bzMutateNegExp`. -/
theorem bzMutateNegExp_def [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) :
    bzMutateNegExp P k =
      -Finsupp.single (P.row k) 1 +
        ∑ r ∈ (P.col_support_finite k).toFinset.erase (P.row k),
          (P.B r k)⁺ • Finsupp.single r 1 := by
  with_unfolding_all rfl

/-- Entrywise formula for `bzMutateNegExp P k`. -/
@[simp, grind =] theorem bzMutateNegExp_apply [DecidableEq K]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (i : K) :
    bzMutateNegExp P k i = if i = P.row k then -1 else (P.B i k)⁺ := by
  rw [bzMutateNegExp_def, Finsupp.add_apply, Finsupp.neg_apply, finsupp_finset_sum_apply,
    Finsupp.single_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hi : i = P.row k
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hsum0 : (∑ x ∈ (P.col_support_finite k).toFinset.erase (P.row k),
        if x = P.row k then (P.B x k)⁺ else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      exact ite_eq_right (Finset.ne_of_mem_erase hx)
    rw [hsum0, add_zero]
  · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi, neg_zero, zero_add]
    by_cases hmem : i ∈ (P.col_support_finite k).toFinset
    · have her : i ∈ (P.col_support_finite k).toFinset.erase (P.row k) :=
        Finset.mem_erase.mpr ⟨hi, hmem⟩
      rw [Finset.sum_eq_single i]
      · exact ite_eq_left rfl
      · intro x _ hxi
        exact ite_eq_right hxi
      · intro hnot; exact absurd her hnot
    · have hb0 : P.B i k = 0 := by
        by_contra hne
        exact hmem ((P.col_support_finite k).mem_toFinset.mpr hne)
      rw [hb0, posPart_zero]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : x ≠ i := fun h ↦ hmem (h ▸ Finset.erase_subset _ _ hx)
      exact ite_eq_right hne

/-- Column `j` of the Berenstein--Zelevinsky mutation lattice matrix `bzMutateE P k`. -/
noncomputable def bzMutateECol [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (j : K) : K →₀ ℤ :=
  if j ≠ P.row k then Finsupp.single j 1 else bzMutatePosExp P k

theorem bzMutateECol_apply [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (j r : K) :
    bzMutateECol P k j r = bzMutateE P k r j := by
  rw [bzMutateECol, bzMutateE_def]
  by_cases hj : j = P.row k
  · subst hj
    simp [bzMutatePosExp_apply]
  · simp [hj, Finsupp.single_apply, eq_comm]

/-- Linear operator on `K →₀ ℤ` induced by right-multiplication with `bzMutateE P k`. -/
noncomputable def bzMutateELin [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) :
    (K →₀ ℤ) →ₗ[ℤ] (K →₀ ℤ) :=
  Finsupp.linearCombination ℤ (bzMutateECol P k)

/-- Definitional unfolding of `bzMutateELin`. -/
theorem bzMutateELin_def [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) :
    bzMutateELin P k = Finsupp.linearCombination ℤ (bzMutateECol P k) := by
  with_unfolding_all rfl

/-- Evaluation of `bzMutateELin P k` on a unit basis vector `Finsupp.single j 1`. -/
theorem bzMutateELin_single [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) (j : K) :
    bzMutateELin P k (Finsupp.single j 1) =
      if j ≠ P.row k then Finsupp.single j 1 else bzMutatePosExp P k := by
  rw [bzMutateELin_def, Finsupp.linearCombination_single, one_smul, bzMutateECol]

private theorem bzMutateELin_involutive [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (a : K →₀ ℤ) :
    bzMutateELin P k (bzMutateELin P k a) = a := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add j c f _ _ ih =>
    have hsc : Finsupp.single j c = c • Finsupp.single j 1 := by simp
    rw [hsc, map_add, map_add, map_smul, map_smul, ih]
    congr 1
    congr 1
    by_cases hj : j = P.row k
    · subst hj
      rw [bzMutateELin_single, ite_eq_right (not_not.mpr rfl), bzMutatePosExp_def, map_add,
        map_neg, map_sum, bzMutateELin_single, ite_eq_right (not_not.mpr rfl), bzMutatePosExp_def]
      have hsum : (∑ r ∈ (P.col_support_finite k).toFinset.erase (P.row k),
          bzMutateELin P k ((-P.B r k)⁺ • Finsupp.single r 1)) =
          ∑ r ∈ (P.col_support_finite k).toFinset.erase (P.row k),
            (-P.B r k)⁺ • Finsupp.single r 1 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [map_smul, bzMutateELin_single, ite_eq_left (Finset.ne_of_mem_erase hr)]
      rw [hsum]
      abel
    · rw [bzMutateELin_single, ite_eq_left hj, bzMutateELin_single, ite_eq_left hj]

/-- Involutive `ℤ`-linear equivalence `(K →₀ ℤ) ≃ₗ[ℤ] (K →₀ ℤ)` induced by `bzMutateE P k`. -/
noncomputable def bzMutateELinEquiv [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) : (K →₀ ℤ) ≃ₗ[ℤ] (K →₀ ℤ) :=
  LinearEquiv.ofInvolutive (bzMutateELin P k) (bzMutateELin_involutive P k)

/-- Definitional unfolding of `bzMutateELinEquiv`. -/
theorem bzMutateELinEquiv_def [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) :
    (bzMutateELinEquiv P k : (K →₀ ℤ) →ₗ[ℤ] (K →₀ ℤ)) = bzMutateELin P k := by
  with_unfolding_all rfl

private theorem bzMutateELinEquiv_apply [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (x : K →₀ ℤ) :
    bzMutateELinEquiv P k x = bzMutateELin P k x := by
  with_unfolding_all rfl

/-- `bzMutateELin P k` is an isometry from `indexForm (P.bzMutate k).Λ` to `indexForm P.Λ`. -/
theorem indexForm_bzMutateELin [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (x y : K →₀ ℤ) :
    indexForm P.Λ (bzMutateELin P k x) (bzMutateELin P k y) =
      indexForm (P.bzMutate k).Λ x y := by
  induction x using Finsupp.induction generalizing y with
  | zero => simp
  | single_add i a f _ _ ihx =>
    have hsc : Finsupp.single i a = a • Finsupp.single i 1 := by simp
    rw [hsc]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ihx y]
    congr 1
    congr 1
    induction y using Finsupp.induction with
    | zero => simp
    | single_add j b g _ _ ihy =>
      have hsc2 : Finsupp.single j b = b • Finsupp.single j 1 := by simp
      rw [hsc2]
      simp only [map_add, map_smul, smul_eq_mul, ihy]
      congr 1
      congr 1
      rw [bzMutateELin_single, bzMutateELin_single]
      change indexForm P.Λ (bzMutateECol P k i) (bzMutateECol P k j) =
        indexForm (P.bzMutate k).Λ (Finsupp.single i 1) (Finsupp.single j 1)
      rw [indexForm_single_single, CompatibleMatrixPair.bzMutate_Λ, bzMutateLambda_def,
        indexForm_apply]
      let S := insert i (insert j (insert (P.row k) (P.col_support_finite k).toFinset))
      have hSi : (bzMutateECol P k i).support ⊆ S := by
        intro r hr
        rw [Finsupp.mem_support_iff, bzMutateECol_apply] at hr
        by_cases hi : i = P.row k
        · subst hi
          by_cases hrk : r = P.row k
          · rw [hrk]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [bzMutateE_apply_col_of_ne P k hrk] at hr
            have hb0 : P.B r k ≠ 0 := by
              intro hzero
              rw [hzero, neg_zero, posPart_zero] at hr
              exact hr rfl
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem ((P.col_support_finite k).mem_toFinset.mpr hb0)))
        · rw [bzMutateE_apply_of_ne P k hi] at hr
          by_cases hri : r = i
          · rw [hri]; exact Finset.mem_insert_self _ _
          · rw [ite_eq_right hri] at hr; exact absurd rfl hr
      have hSj : (bzMutateECol P k j).support ⊆ S := by
        intro s hs
        rw [Finsupp.mem_support_iff, bzMutateECol_apply] at hs
        by_cases hj : j = P.row k
        · subst hj
          by_cases hsk : s = P.row k
          · rw [hsk]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [bzMutateE_apply_col_of_ne P k hsk] at hs
            have hb0 : P.B s k ≠ 0 := by
              intro hzero
              rw [hzero, neg_zero, posPart_zero] at hs
              exact hs rfl
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem ((P.col_support_finite k).mem_toFinset.mpr hb0)))
        · rw [bzMutateE_apply_of_ne P k hj] at hs
          by_cases hsj : s = j
          · rw [hsj]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [ite_eq_right hsj] at hs; exact absurd rfl hs
      rw [Finsupp.sum_of_support_subset _ hSi _ (fun _ _ ↦ by simp), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finsupp.sum_of_support_subset _ hSj _ (fun _ _ ↦ by simp), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [bzMutateECol_apply, bzMutateECol_apply]
      ring

/-- Column `k` of the exchange matrix `P.B` represented in `K →₀ ℤ`. -/
noncomputable def bzMutateBCol (P : CompatibleMatrixPair K Kex)
    (k : Kex) : K →₀ ℤ :=
  let _ := Classical.decEq K
  ∑ r ∈ (P.col_support_finite k).toFinset, P.B r k • Finsupp.single r 1

theorem bzMutateBCol_apply (P : CompatibleMatrixPair K Kex)
    (k : Kex) (r : K) :
    bzMutateBCol P k r = P.B r k := by
  classical
  have hdef : bzMutateBCol P k =
      ∑ r ∈ (P.col_support_finite k).toFinset, P.B r k • Finsupp.single r 1 := by
    with_unfolding_all rfl
  rw [hdef, finsupp_finset_sum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hmem : r ∈ (P.col_support_finite k).toFinset
  · rw [Finset.sum_eq_single r (fun x _ hx ↦ ite_eq_right hx) (fun h ↦ absurd hmem h),
      ite_eq_left rfl]
  · have hb0 : P.B r k = 0 := by
      by_contra hne
      exact hmem ((P.col_support_finite k).mem_toFinset.mpr hne)
    rw [hb0]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : x ≠ r := fun h ↦ hmem (h ▸ hx)
    exact ite_eq_right hne

theorem bzMutateBCol_ne_zero (P : CompatibleMatrixPair K Kex)
    (k : Kex) :
    bzMutateBCol P k ≠ 0 := by
  classical
  intro h0
  have hcomp := P.compat k (P.row k)
  rw [ite_eq_left rfl] at hcomp
  have hsum0 : (P.col_support_finite k).toFinset.sum (fun r ↦ P.B r k * P.Λ r (P.row k)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr : P.B r k = 0 := by rw [← bzMutateBCol_apply P k r, h0, Finsupp.coe_zero, Pi.zero_apply]
    rw [hr, zero_mul]
  rw [hsum0] at hcomp
  have hd := P.d_pos k
  omega

private theorem bzMutatePosExp_add_bCol [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) :
    bzMutatePosExp P k + bzMutateBCol P k = bzMutateNegExp P k := by
  ext i
  rw [Finsupp.add_apply, bzMutatePosExp_apply, bzMutateBCol_apply, bzMutateNegExp_apply]
  split_ifs with hi
  · rw [hi, P.diag_zero, add_zero]
  · have h := posPart_sub_negPart (P.B i k)
    rw [posPart_neg]
    omega

/-- Negated coordinate projection `a ↦ -(a (P.row k))` used in quantum dilogarithm conjugation. -/
noncomputable def bzMutateCoordHom [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) : (K →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun j : K ↦
    if j = P.row k then -(AddMonoidHom.id ℤ) else 0

theorem bzMutateCoordHom_apply [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (a : K →₀ ℤ) :
    bzMutateCoordHom P k a = -(a (P.row k)) := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add j c f _ _ ih =>
    rw [map_add, Finsupp.add_apply, neg_add, ← ih]
    congr 1
    rw [bzMutateCoordHom, Finsupp.liftAddHom_apply, Finsupp.sum_single_index (by simp)]
    by_cases hj : j = P.row k
    · subst hj
      simp [Finsupp.single_eq_same]
    · simp [hj, Finsupp.single_eq_of_ne (Ne.symm hj)]

theorem bzMutateCoordHom_bCol [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) :
    bzMutateCoordHom P k (bzMutateBCol P k) = 0 := by
  rw [bzMutateCoordHom_apply, bzMutateBCol_apply, P.diag_zero, neg_zero]

theorem indexForm_bCol_eq [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (a : K →₀ ℤ) :
    indexForm P.Λ (bzMutateBCol P k) a = (P.d k : ℤ) * bzMutateCoordHom P k a := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add j c f _ _ ih =>
    have hsc : Finsupp.single j c = c • Finsupp.single j 1 := by simp
    rw [hsc, map_add, map_smul, map_add, map_zsmul, mul_add, zsmul_eq_mul, zsmul_eq_mul, ih]
    congr 1
    have hleft : indexForm P.Λ (bzMutateBCol P k) (Finsupp.single j 1) =
        (P.d k : ℤ) * bzMutateCoordHom P k (Finsupp.single j 1) := by
      rw [indexForm_apply]
      have hsupp : (bzMutateBCol P k).support ⊆ (P.col_support_finite k).toFinset := by
        intro r hr
        rw [Finsupp.mem_support_iff, bzMutateBCol_apply] at hr
        exact (P.col_support_finite k).mem_toFinset.mpr hr
      rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp)]
      have hcomp := P.compat_of_subset_dec k j Finset.Subset.rfl
      have hsum : (∑ x ∈ (P.col_support_finite k).toFinset,
          (Finsupp.single j (1 : ℤ)).sum fun y b ↦ bzMutateBCol P k x * b * -P.Λ x y) =
          -(∑ x ∈ (P.col_support_finite k).toFinset, P.B x k * P.Λ x j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finsupp.sum_single_index (by simp), bzMutateBCol_apply]
        ring
      rw [hsum, hcomp, bzMutateCoordHom_apply, Finsupp.single_apply]
      split_ifs with hj <;> ring
    rw [hleft]
    ring

/-- Berenstein--Zelevinsky quantum cluster mutation isomorphism
`mu_k^* : IndexSkewFrac (P.bzMutate k).Λ_alt v ≃ₐ[R] IndexSkewFrac P.Λ_alt v`. -/
noncomputable def bzMutateSkewFracEquiv {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (v : Rˣ) :
    IndexSkewFrac (P.bzMutate k).Λ_alt v ≃ₐ[R] IndexSkewFrac P.Λ_alt v :=
  (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgEquiv
    (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt)
    (isAlternatingForm_indexForm P.Λ_alt) v
    ((QuantumTorus.LatticeTorus.ofFreeTorus (isAlternatingForm_indexForm P.Λ_alt) v).comp
      (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
        (fun x y ↦ by rw [bzMutateELinEquiv_apply]; exact indexForm_bzMutateELin P k x y)).toAlgHom)
    (fun _ _ h ↦ (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
      (fun x y ↦ by rw [bzMutateELinEquiv_apply]; exact indexForm_bzMutateELin P k x y)).injective
      (QuantumTorus.LatticeTorus.ofFreeTorus_injective
        (isAlternatingForm_indexForm P.Λ_alt) v h))
    ((QuantumTorus.LatticeTorus.ofFreeTorus
      (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt) v).comp
      (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
        (fun x y ↦ by
          rw [bzMutateELinEquiv_apply]
          exact indexForm_bzMutateELin P k x y)).symm.toAlgHom)
    (fun _ _ h ↦ (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
      (fun x y ↦ by
        rw [bzMutateELinEquiv_apply]
        exact indexForm_bzMutateELin P k x y)).symm.injective
      (QuantumTorus.LatticeTorus.ofFreeTorus_injective
        (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt) v h))
    (AlgHom.ext fun x ↦
      (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus
        (isAlternatingForm_indexForm P.Λ_alt)
        (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt) v _ _ _).trans
        (congrArg (QuantumTorus.LatticeTorus.ofFreeTorus
          (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt) v)
          ((QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
            (fun x y ↦ by
              rw [bzMutateELinEquiv_apply]
              exact indexForm_bzMutateELin P k x y)).symm_apply_apply x)))
    (AlgHom.ext fun x ↦
      (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus
        (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt)
        (isAlternatingForm_indexForm P.Λ_alt) v _ _ _).trans
        (congrArg (QuantumTorus.LatticeTorus.ofFreeTorus
          (isAlternatingForm_indexForm P.Λ_alt) v)
          ((QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
            (fun x y ↦ by
              rw [bzMutateELinEquiv_apply]
              exact indexForm_bzMutateELin P k x y)).apply_symm_apply x)))).trans
    (freeDilogConjSkewFracAlgEquiv (isAlternatingForm_indexForm P.Λ_alt) v
      (bzMutateBCol_ne_zero P k) (P.d k : ℤ) (bzMutateCoordHom P k)
      (bzMutateCoordHom_bCol P k) (indexForm_bCol_eq P k)).symm

/-- Definitional unfolding of `bzMutateSkewFracEquiv`. -/
theorem bzMutateSkewFracEquiv_def {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (v : Rˣ) :
    bzMutateSkewFracEquiv P k v =
      (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgEquiv
        (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt)
        (isAlternatingForm_indexForm P.Λ_alt) v
        ((QuantumTorus.LatticeTorus.ofFreeTorus (isAlternatingForm_indexForm P.Λ_alt) v).comp
          (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
            (fun x y ↦ by
              rw [bzMutateELinEquiv_apply]
              exact indexForm_bzMutateELin P k x y)).toAlgHom)
        (fun _ _ h ↦ (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
          (fun x y ↦ by
            rw [bzMutateELinEquiv_apply]
            exact indexForm_bzMutateELin P k x y)).injective
          (QuantumTorus.LatticeTorus.ofFreeTorus_injective
            (isAlternatingForm_indexForm P.Λ_alt) v h))
        ((QuantumTorus.LatticeTorus.ofFreeTorus
          (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt) v).comp
          (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
            (fun x y ↦ by
              rw [bzMutateELinEquiv_apply]
              exact indexForm_bzMutateELin P k x y)).symm.toAlgHom)
        (fun _ _ h ↦ (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
          (fun x y ↦ by
            rw [bzMutateELinEquiv_apply]
            exact indexForm_bzMutateELin P k x y)).symm.injective
          (QuantumTorus.LatticeTorus.ofFreeTorus_injective
            (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt) v h))
        (AlgHom.ext fun x ↦
          (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus
            (isAlternatingForm_indexForm P.Λ_alt)
            (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt) v _ _ _).trans
            (congrArg (QuantumTorus.LatticeTorus.ofFreeTorus
              (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt) v)
              ((QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
                (fun x y ↦ by
                  rw [bzMutateELinEquiv_apply]
                  exact indexForm_bzMutateELin P k x y)).symm_apply_apply x)))
        (AlgHom.ext fun x ↦
          (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus
            (isAlternatingForm_indexForm (P.bzMutate k).Λ_alt)
            (isAlternatingForm_indexForm P.Λ_alt) v _ _ _).trans
            (congrArg (QuantumTorus.LatticeTorus.ofFreeTorus
              (isAlternatingForm_indexForm P.Λ_alt) v)
              ((QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (bzMutateELinEquiv P k)
                (fun x y ↦ by
                  rw [bzMutateELinEquiv_apply]
                  exact indexForm_bzMutateELin P k x y)).apply_symm_apply x)))).trans
        (freeDilogConjSkewFracAlgEquiv (isAlternatingForm_indexForm P.Λ_alt) v
          (bzMutateBCol_ne_zero P k) (P.d k : ℤ) (bzMutateCoordHom P k)
          (bzMutateCoordHom_bCol P k) (indexForm_bCol_eq P k)).symm := by
  with_unfolding_all rfl

/-- Quantum exchange relation on the mutated generator `P.row k`:
`mu_k^*(Z'_{row k}) = Z^{a'} + Z^{a''}`. -/
@[simp] theorem bzMutateSkewFracEquiv_gen_self {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (v : Rˣ) :
    bzMutateSkewFracEquiv P k v (indexTorusGenFrac (P.bzMutate k).Λ_alt v (P.row k)) =
      indexTorusMonFrac P.Λ_alt v (bzMutatePosExp P k) +
        indexTorusMonFrac P.Λ_alt v (bzMutateNegExp P k) := by
  rw [bzMutateSkewFracEquiv_def, AlgEquiv.trans_apply, indexTorusGenFrac_def, torusGen_def,
    AlgEquiv.symm_apply_eq]
  refine (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgEquiv_ofFreeTorus
    _ _ v _ _ _ _ _ _ _).trans ?_
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, QuantumTorus.LatticeTorus.congrAlgEquiv_monomial,
    bzMutateELinEquiv_apply, bzMutateELin_single, ite_eq_right (not_not.mpr rfl)]
  rw [indexTorusMonFrac_def, indexTorusMonFrac_def, ← map_add,
    freeDilogConjSkewFracAlgEquiv_ofFreeTorus, ← bzMutatePosExp_add_bCol P k]
  refine (freeDilogConjTorusHom_of_one (isAlternatingForm_indexForm P.Λ_alt) v
    (bzMutateBCol_ne_zero P k) (P.d k : ℤ) (bzMutateCoordHom P k)
    (bzMutateCoordHom_bCol P k) (indexForm_bCol_eq P k) ?_).symm
  rw [bzMutateCoordHom_apply, bzMutatePosExp_apply, ite_eq_left rfl, neg_neg]

/-- Non-mutated generators `j ≠ P.row k` are fixed by `bzMutateSkewFracEquiv P k v`. -/
@[simp] theorem bzMutateSkewFracEquiv_gen_ne {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (v : Rˣ) {j : K} (hj : j ≠ P.row k) :
    bzMutateSkewFracEquiv P k v (indexTorusGenFrac (P.bzMutate k).Λ_alt v j) =
      indexTorusGenFrac P.Λ_alt v j := by
  rw [bzMutateSkewFracEquiv_def, AlgEquiv.trans_apply, indexTorusGenFrac_def, torusGen_def,
    AlgEquiv.symm_apply_eq]
  refine (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgEquiv_ofFreeTorus
    _ _ v _ _ _ _ _ _ _).trans ?_
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, QuantumTorus.LatticeTorus.congrAlgEquiv_monomial,
    bzMutateELinEquiv_apply, bzMutateELin_single, ite_eq_left hj]
  rw [indexTorusGenFrac_def, torusGen_def, freeDilogConjSkewFracAlgEquiv_ofFreeTorus]
  refine (freeDilogConjTorusHom_of_zero (isAlternatingForm_indexForm P.Λ_alt) v
    (bzMutateBCol_ne_zero P k) (P.d k : ℤ) (bzMutateCoordHom P k)
    (indexForm_bCol_eq P k) ?_).symm
  rw [bzMutateCoordHom_apply, Finsupp.single_eq_of_ne hj.symm, neg_zero]

end MutationIsomorphism

/-! ### 2. Quantum Cluster Algebra, Variables, Monomials, and Permutation Action -/

section QuantumClusterAlgebraDef

variable {K Kex R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- Iterated Berenstein--Zelevinsky mutation isomorphism along a sequence `w : List Kex`:
`mu_{k_1}^* ∘ ⋯ ∘ mu_{k_l}^*` from `IndexSkewFrac (P.mutateWord w).Λ_alt v` to
`IndexSkewFrac P.Λ_alt v`. -/
@[expose] noncomputable def bzMutateWordSkewFracEquiv [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) :
    (w : List Kex) → (v : Rˣ) →
      IndexSkewFrac (P.mutateWord w).Λ_alt v ≃ₐ[R] IndexSkewFrac P.Λ_alt v
  | [], v =>
    cast (congrArg (fun Q : CompatibleMatrixPair K Kex ↦
      IndexSkewFrac Q.Λ_alt v ≃ₐ[R] IndexSkewFrac P.Λ_alt v)
      (CompatibleMatrixPair.mutateWord_nil P).symm) AlgEquiv.refl
  | k :: rest, v =>
    (cast (congrArg (fun Q : CompatibleMatrixPair K Kex ↦
      IndexSkewFrac Q.Λ_alt v ≃ₐ[R] IndexSkewFrac (P.bzMutate k).Λ_alt v)
      (CompatibleMatrixPair.mutateWord_cons P k rest).symm)
      (bzMutateWordSkewFracEquiv (P.bzMutate k) rest v)).trans (bzMutateSkewFracEquiv P k v)

/-- Definitional unfolding of `bzMutateWordSkewFracEquiv`. -/
theorem bzMutateWordSkewFracEquiv_def [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (w : List Kex) (v : Rˣ) :
    bzMutateWordSkewFracEquiv P w v =
      match w with
      | [] =>
        cast (congrArg (fun Q : CompatibleMatrixPair K Kex ↦
          IndexSkewFrac Q.Λ_alt v ≃ₐ[R] IndexSkewFrac P.Λ_alt v)
          (CompatibleMatrixPair.mutateWord_nil P).symm) AlgEquiv.refl
      | k :: rest =>
        (cast (congrArg (fun Q : CompatibleMatrixPair K Kex ↦
          IndexSkewFrac Q.Λ_alt v ≃ₐ[R] IndexSkewFrac (P.bzMutate k).Λ_alt v)
          (CompatibleMatrixPair.mutateWord_cons P k rest).symm)
          (bzMutateWordSkewFracEquiv (P.bzMutate k) rest v)).trans
            (bzMutateSkewFracEquiv P k v) := by
  cases w with
  | nil => with_unfolding_all rfl
  | cons k rest => with_unfolding_all rfl

private theorem compatiblePair_algEquiv_apply_eq
    {P₁ P₂ : CompatibleMatrixPair K Kex} (hP : P₁ = P₂) (v : Rˣ)
    {C : Type*} [Ring C] [Algebra R C]
    {e₁ : IndexSkewFrac P₁.Λ_alt v ≃ₐ[R] C} {e₂ : IndexSkewFrac P₂.Λ_alt v ≃ₐ[R] C}
    (he : e₁ ≍ e₂) {x₁ : IndexSkewFrac P₁.Λ_alt v} {x₂ : IndexSkewFrac P₂.Λ_alt v}
    (hx : x₁ ≍ x₂) :
    e₁ x₁ = e₂ x₂ := by
  subst hP
  cases he
  cases hx
  rfl

private theorem indexSkewFrac_algEquiv_trans_heq
    {Q₁ Q₂ : CompatibleMatrixPair K Kex} (hQ : Q₁ = Q₂) (v : Rˣ)
    {B C : Type*} [Ring B] [Ring C] [Algebra R B] [Algebra R C]
    {e₁ : IndexSkewFrac Q₁.Λ_alt v ≃ₐ[R] B}
    {e₂ : IndexSkewFrac Q₂.Λ_alt v ≃ₐ[R] B}
    (he : e₁ ≍ e₂) (f : B ≃ₐ[R] C) :
    e₁.trans f ≍ e₂.trans f := by
  subst hQ
  cases he
  exact HEq.rfl

theorem bzMutateWordSkewFracEquiv_nil [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) :
    bzMutateWordSkewFracEquiv P [] v ≍
      (AlgEquiv.refl : IndexSkewFrac P.Λ_alt v ≃ₐ[R] IndexSkewFrac P.Λ_alt v) := by
  with_unfolding_all exact cast_heq _ AlgEquiv.refl

theorem bzMutateWordSkewFracEquiv_cons [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (rest : List Kex) (v : Rˣ) :
    bzMutateWordSkewFracEquiv P (k :: rest) v ≍
      (bzMutateWordSkewFracEquiv (P.bzMutate k) rest v).trans (bzMutateSkewFracEquiv P k v) := by
  have hdef : bzMutateWordSkewFracEquiv P (k :: rest) v =
      (cast (congrArg (fun Q : CompatibleMatrixPair K Kex ↦
        IndexSkewFrac Q.Λ_alt v ≃ₐ[R] IndexSkewFrac (P.bzMutate k).Λ_alt v)
        (CompatibleMatrixPair.mutateWord_cons P k rest).symm)
        (bzMutateWordSkewFracEquiv (P.bzMutate k) rest v)).trans
        (bzMutateSkewFracEquiv P k v) := by
    with_unfolding_all rfl
  rw [hdef]
  exact indexSkewFrac_algEquiv_trans_heq (CompatibleMatrixPair.mutateWord_cons P k rest) v
    (cast_heq _ _) (bzMutateSkewFracEquiv P k v)

/-- Quantum cluster variable obtained by mutating along `w : List Kex` and evaluating at `j : K`. -/
noncomputable def quantumClusterVariable [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) (w : List Kex) (j : K) :
    IndexSkewFrac P.Λ_alt v :=
  bzMutateWordSkewFracEquiv P w v (indexTorusGenFrac (P.mutateWord w).Λ_alt v j)

/-- Definitional unfolding of `quantumClusterVariable`. -/
theorem quantumClusterVariable_def [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) (w : List Kex) (j : K) :
    quantumClusterVariable P v w j =
      bzMutateWordSkewFracEquiv P w v (indexTorusGenFrac (P.mutateWord w).Λ_alt v j) := by
  with_unfolding_all rfl

/-- Set of all quantum cluster variables of `(P, v)` inside `IndexSkewFrac P.Λ_alt v`. -/
def quantumClusterVariables [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) : Set (IndexSkewFrac P.Λ_alt v) :=
  { z | ∃ (w : List Kex) (j : K), z = quantumClusterVariable P v w j }

/-- Definitional unfolding of `quantumClusterVariables`. -/
theorem quantumClusterVariables_def [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) :
    quantumClusterVariables P v =
      { z : IndexSkewFrac P.Λ_alt v | ∃ (w : List Kex) (j : K), z =
        quantumClusterVariable P v w j } := by
  with_unfolding_all rfl

/-- Quantum cluster monomial obtained by mutating along `w : List Kex` and evaluating on
`a : K →₀ ℕ`. -/
noncomputable def quantumClusterMonomial [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) (w : List Kex) (a : K →₀ ℕ) :
    IndexSkewFrac P.Λ_alt v :=
  bzMutateWordSkewFracEquiv P w v
    (indexTorusMonFrac (P.mutateWord w).Λ_alt v (a.mapRange Nat.cast Nat.cast_zero))

/-- Definitional unfolding of `quantumClusterMonomial`. -/
theorem quantumClusterMonomial_def [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) (w : List Kex) (a : K →₀ ℕ) :
    quantumClusterMonomial P v w a =
      bzMutateWordSkewFracEquiv P w v
        (indexTorusMonFrac (P.mutateWord w).Λ_alt v (a.mapRange Nat.cast Nat.cast_zero)) := by
  with_unfolding_all rfl

/-- Set of all quantum cluster monomials of `(P, v)`. -/
def quantumClusterMonomials [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) : Set (IndexSkewFrac P.Λ_alt v) :=
  { z | ∃ (w : List Kex) (a : K →₀ ℕ), z = quantumClusterMonomial P v w a }

/-- Definitional unfolding of `quantumClusterMonomials`. -/
theorem quantumClusterMonomials_def [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) :
    quantumClusterMonomials P v =
      { z : IndexSkewFrac P.Λ_alt v |
        ∃ (w : List Kex) (a : K →₀ ℕ), z = quantumClusterMonomial P v w a } := by
  with_unfolding_all rfl

/-- The quantum cluster algebra `A_q(Λ, B)` as the `R`-subalgebra of `IndexSkewFrac P.Λ_alt v`
generated by all quantum cluster variables. -/
noncomputable def quantumClusterAlgebra [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) : Subalgebra R (IndexSkewFrac P.Λ_alt v) :=
  Algebra.adjoin R (quantumClusterVariables P v)

/-- Definitional unfolding of `quantumClusterAlgebra`. -/
theorem quantumClusterAlgebra_def [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) :
    quantumClusterAlgebra P v = Algebra.adjoin R (quantumClusterVariables P v) := by
  with_unfolding_all rfl

private theorem indexTorusGenFrac_heq_of_eq
    {P₁ P₂ : CompatibleMatrixPair K Kex} (hP : P₁ = P₂) (v : Rˣ) (j : K) :
    indexTorusGenFrac P₁.Λ_alt v j ≍ indexTorusGenFrac P₂.Λ_alt v j := by
  subst hP
  exact HEq.rfl

/-- Every initial cluster variable `Z_j` belongs to `quantumClusterAlgebra P v`. -/
theorem indexTorusGenFrac_mem_quantumClusterAlgebra [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) (j : K) :
    indexTorusGenFrac P.Λ_alt v j ∈ quantumClusterAlgebra P v := by
  rw [quantumClusterAlgebra_def]
  refine Algebra.subset_adjoin ⟨[], j, ?_⟩
  rw [quantumClusterVariable_def]
  have hnil := (bzMutateWordSkewFracEquiv_nil P v).symm
  have hgen := indexTorusGenFrac_heq_of_eq (CompatibleMatrixPair.mutateWord_nil P).symm v j
  exact compatiblePair_algEquiv_apply_eq (CompatibleMatrixPair.mutateWord_nil P).symm v hnil hgen

/-- Every quantum cluster variable is a quantum cluster monomial (`a = Finsupp.single j 1`). -/
theorem quantumClusterVariable_mem_quantumClusterMonomials [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (v : Rˣ) (w : List Kex) (j : K) :
    quantumClusterVariable P v w j ∈ quantumClusterMonomials P v := by
  refine ⟨w, Finsupp.single j 1, ?_⟩
  rw [quantumClusterVariable_def, quantumClusterMonomial_def, indexTorusGenFrac_def, torusGen_def,
    indexTorusMonFrac_def]
  simp

/-- Lattice `ℤ`-linear equivalence on `K →₀ ℤ` induced by `π.symm : K ≃ K`. -/
noncomputable def permLinEquiv (π : Equiv.Perm K) : (K →₀ ℤ) ≃ₗ[ℤ] (K →₀ ℤ) :=
  Finsupp.domLCongr π.symm

/-- Definitional unfolding of `permLinEquiv`. -/
theorem permLinEquiv_def (π : Equiv.Perm K) :
    permLinEquiv π = Finsupp.domLCongr π.symm := by
  with_unfolding_all rfl

/-- Evaluation of `permLinEquiv` on `x : K →₀ ℤ`. -/
theorem permLinEquiv_apply (π : Equiv.Perm K) (x : K →₀ ℤ) :
    permLinEquiv π x = (Finsupp.domLCongr π.symm : (K →₀ ℤ) ≃ₗ[ℤ] (K →₀ ℤ)) x := by
  with_unfolding_all rfl

/-- Evaluation of `permLinEquiv` on a single-supported vector `Finsupp.single i c`. -/
@[simp] theorem permLinEquiv_single (π : Equiv.Perm K) (i : K) (c : ℤ) :
    permLinEquiv π (Finsupp.single i c) = Finsupp.single (π.symm i) c := by
  rw [permLinEquiv_def, Finsupp.domLCongr_single]

private theorem indexForm_permLinEquiv_single (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j))
    (i : K) (y : K →₀ ℤ) :
    indexForm P.Λ (permLinEquiv π (Finsupp.single i 1)) (permLinEquiv π y) =
      indexForm (P.permAct π π_ex hrow).Λ (Finsupp.single i 1) y := by
  induction y using Finsupp.induction with
  | zero => simp
  | single_add j b g _ _ ihy =>
    have hsc : Finsupp.single j b = b • Finsupp.single j 1 := by simp
    rw [hsc, map_add, map_smul, map_add, map_smul, map_add, map_smul, ihy]
    congr 1
    congr 1
    rw [permLinEquiv, Finsupp.domLCongr_single, Finsupp.domLCongr_single,
      indexForm_single_single, indexForm_single_single, CompatibleMatrixPair.permAct_Λ]

theorem indexForm_permLinEquiv (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j))
    (x y : K →₀ ℤ) :
    indexForm P.Λ (permLinEquiv π x) (permLinEquiv π y) =
      indexForm (P.permAct π π_ex hrow).Λ x y := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a f _ _ ihx =>
    have hsc : Finsupp.single i a = a • Finsupp.single i 1 := by simp
    rw [hsc]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ihx]
    rw [indexForm_permLinEquiv_single]

/-- Permutation equivalence `π^*` from `IndexSkewFrac (P.permAct π π_ex hrow).Λ_alt v`
to `IndexSkewFrac P.Λ_alt v` sending `Z_j ↦ Z_{π⁻¹ j}`. -/
noncomputable def permActSkewFracEquiv (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j)) (v : Rˣ) :
    IndexSkewFrac (P.permAct π π_ex hrow).Λ_alt v ≃ₐ[R] IndexSkewFrac P.Λ_alt v :=
  QuantumTorus.LatticeTorus.liftFreeSkewFracAlgEquiv
    (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt)
    (isAlternatingForm_indexForm P.Λ_alt) v
    ((QuantumTorus.LatticeTorus.ofFreeTorus (isAlternatingForm_indexForm P.Λ_alt) v).comp
      (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
        (indexForm_permLinEquiv P π π_ex hrow)).toAlgHom)
    (fun _ _ h ↦ (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
      (indexForm_permLinEquiv P π π_ex hrow)).injective
      (QuantumTorus.LatticeTorus.ofFreeTorus_injective
        (isAlternatingForm_indexForm P.Λ_alt) v h))
    ((QuantumTorus.LatticeTorus.ofFreeTorus
      (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt) v).comp
      (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
        (indexForm_permLinEquiv P π π_ex hrow)).symm.toAlgHom)
    (fun _ _ h ↦ (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
      (indexForm_permLinEquiv P π π_ex hrow)).symm.injective
      (QuantumTorus.LatticeTorus.ofFreeTorus_injective
        (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt) v h))
    (AlgHom.ext fun x ↦
      (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus
        (isAlternatingForm_indexForm P.Λ_alt)
        (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt) v _ _ _).trans
        (congrArg (QuantumTorus.LatticeTorus.ofFreeTorus
          (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt) v)
          ((QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
            (indexForm_permLinEquiv P π π_ex hrow)).symm_apply_apply x)))
    (AlgHom.ext fun x ↦
      (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus
        (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt)
        (isAlternatingForm_indexForm P.Λ_alt) v _ _ _).trans
        (congrArg (QuantumTorus.LatticeTorus.ofFreeTorus
          (isAlternatingForm_indexForm P.Λ_alt) v)
          ((QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
            (indexForm_permLinEquiv P π π_ex hrow)).apply_symm_apply x)))

/-- Definitional unfolding of `permActSkewFracEquiv`. -/
theorem permActSkewFracEquiv_def (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j)) (v : Rˣ) :
    permActSkewFracEquiv P π π_ex hrow v =
      QuantumTorus.LatticeTorus.liftFreeSkewFracAlgEquiv
        (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt)
        (isAlternatingForm_indexForm P.Λ_alt) v
        ((QuantumTorus.LatticeTorus.ofFreeTorus (isAlternatingForm_indexForm P.Λ_alt) v).comp
          (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
            (indexForm_permLinEquiv P π π_ex hrow)).toAlgHom)
        (fun _ _ h ↦ (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
          (indexForm_permLinEquiv P π π_ex hrow)).injective
          (QuantumTorus.LatticeTorus.ofFreeTorus_injective
            (isAlternatingForm_indexForm P.Λ_alt) v h))
        ((QuantumTorus.LatticeTorus.ofFreeTorus
          (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt) v).comp
          (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
            (indexForm_permLinEquiv P π π_ex hrow)).symm.toAlgHom)
        (fun _ _ h ↦ (QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
          (indexForm_permLinEquiv P π π_ex hrow)).symm.injective
          (QuantumTorus.LatticeTorus.ofFreeTorus_injective
            (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt) v h))
        (AlgHom.ext fun x ↦
          (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus
            (isAlternatingForm_indexForm P.Λ_alt)
            (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt) v _ _ _).trans
            (congrArg (QuantumTorus.LatticeTorus.ofFreeTorus
              (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt) v)
              ((QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
                (indexForm_permLinEquiv P π π_ex hrow)).symm_apply_apply x)))
        (AlgHom.ext fun x ↦
          (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus
            (isAlternatingForm_indexForm (P.permAct π π_ex hrow).Λ_alt)
            (isAlternatingForm_indexForm P.Λ_alt) v _ _ _).trans
            (congrArg (QuantumTorus.LatticeTorus.ofFreeTorus
              (isAlternatingForm_indexForm P.Λ_alt) v)
              ((QuantumTorus.LatticeTorus.congrAlgEquiv (R := R) v (permLinEquiv π)
                (indexForm_permLinEquiv P π π_ex hrow)).apply_symm_apply x))) := by
  with_unfolding_all rfl

/-- Action of `permActSkewFracEquiv` on generators: `π^*(Z_j) = Z_{π⁻¹ j}`. -/
@[simp] theorem permActSkewFracEquiv_gen (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j)) (v : Rˣ)
    (j : K) :
    permActSkewFracEquiv P π π_ex hrow v
        (indexTorusGenFrac (P.permAct π π_ex hrow).Λ_alt v j) =
      indexTorusGenFrac P.Λ_alt v (π.symm j) := by
  rw [permActSkewFracEquiv_def, indexTorusGenFrac_def, torusGen_def]
  refine (QuantumTorus.LatticeTorus.liftFreeSkewFracAlgEquiv_ofFreeTorus
    _ _ v _ _ _ _ _ _ _).trans ?_
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, QuantumTorus.LatticeTorus.congrAlgEquiv_monomial,
    permLinEquiv, Finsupp.domLCongr_single, indexTorusGenFrac_def, torusGen_def]

end QuantumClusterAlgebraDef

/-! ### 3. Pointed Elements, Unique Degree `pointedDeg`, `g`-Vector Step, and `B_2` Witnesses -/

section PointedAndDegrees

variable {K Kex : Type*}

/-- Matrix-vector product `B * n : K →₀ ℤ` for `n : Kex →₀ ℤ`. -/
noncomputable def CompatibleMatrixPair.mulBVec (P : CompatibleMatrixPair K Kex)
    (n : Kex →₀ ℤ) : K →₀ ℤ :=
  let _ := Classical.decEq K
  n.sum fun i c ↦ c • bzMutateBCol P i

/-- Definitional unfolding of `CompatibleMatrixPair.mulBVec`. -/
theorem CompatibleMatrixPair.mulBVec_def (P : CompatibleMatrixPair K Kex) (n : Kex →₀ ℤ) :
    P.mulBVec n = let _ := Classical.decEq K; n.sum fun i c ↦ c • bzMutateBCol P i := by
  with_unfolding_all rfl

/-- Entrywise formula `(P.mulBVec n) k = ∑ i, n i * P.B k i`. -/
@[simp, grind =] theorem CompatibleMatrixPair.mulBVec_apply
    (P : CompatibleMatrixPair K Kex) (n : Kex →₀ ℤ) (k : K) :
    P.mulBVec n k = n.sum fun i c ↦ c * P.B k i := by
  classical
  have hdef : P.mulBVec n = n.sum fun i c ↦ c • bzMutateBCol P i := by
    with_unfolding_all rfl
  rw [hdef, Finsupp.sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, bzMutateBCol_apply]

/-- An element `z : IndexTorus P.Λ QuantumTorus.LatticeTorus.laurentTUnit` is *pointed* with
degree `g : K →₀ ℤ` if `z = q^a Z^g + ∑_{n ∈ ℤ_{≥ 0}^{⊕ Kex} \ {0}} p_n Z^{g + B n}`. -/
def IsPointed (P : CompatibleMatrixPair K Kex) (g : K →₀ ℤ)
    (z : IndexTorus P.Λ QuantumTorus.LatticeTorus.laurentTUnit) : Prop :=
  (∃ c : ℤ, QuantumTorus.LatticeTorus.coeff g z = LaurentPolynomial.T c) ∧
    (∀ u : K →₀ ℤ, QuantumTorus.LatticeTorus.coeff u z ≠ 0 →
      ∃ n : Kex →₀ ℕ, u = g + P.mulBVec (n.mapRange Nat.cast Nat.cast_zero))

/-- Definitional unfolding of `IsPointed`. -/
theorem isPointed_def (P : CompatibleMatrixPair K Kex) :
    IsPointed P = fun (g : K →₀ ℤ)
        (z : IndexTorus P.Λ QuantumTorus.LatticeTorus.laurentTUnit) ↦
      (∃ c : ℤ, QuantumTorus.LatticeTorus.coeff g z = LaurentPolynomial.T c) ∧
        (∀ u : K →₀ ℤ, QuantumTorus.LatticeTorus.coeff u z ≠ 0 →
          ∃ n : Kex →₀ ℕ, u = g + P.mulBVec (n.mapRange Nat.cast Nat.cast_zero)) := by
  with_unfolding_all rfl

/-- Characterization of `IsPointed P g z`. -/
@[simp] theorem isPointed_iff (P : CompatibleMatrixPair K Kex) (g : K →₀ ℤ)
    (z : IndexTorus P.Λ QuantumTorus.LatticeTorus.laurentTUnit) :
    IsPointed P g z ↔
      (∃ c : ℤ, QuantumTorus.LatticeTorus.coeff g z = LaurentPolynomial.T c) ∧
        (∀ u : K →₀ ℤ, QuantumTorus.LatticeTorus.coeff u z ≠ 0 →
          ∃ n : Kex →₀ ℕ, u = g + P.mulBVec (n.mapRange Nat.cast Nat.cast_zero)) := by
  with_unfolding_all exact Iff.rfl

private theorem compat_mulBVec_eq_zero (P : CompatibleMatrixPair K Kex)
    {m : Kex →₀ ℤ} (hm : P.mulBVec m = 0) (i : Kex) :
    m i = 0 := by
  classical
  let S : Finset K := m.support.biUnion fun j ↦ (P.col_support_finite j).toFinset
  have hsum_zero : S.sum (fun k ↦ P.mulBVec m k * P.Λ k (P.row i)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hm, Finsupp.coe_zero, Pi.zero_apply, zero_mul]
  have hswap : S.sum (fun k ↦ P.mulBVec m k * P.Λ k (P.row i)) = m i * (P.d i : ℤ) := by
    simp_rw [CompatibleMatrixPair.mulBVec_apply, Finsupp.sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ m.support,
        S.sum (fun k ↦ m j * P.B k j * P.Λ k (P.row i)) =
          m j * (if P.row i = P.row j then (P.d j : ℤ) else 0) := by
      intro j hj
      have hfac : (S.sum fun k ↦ m j * P.B k j * P.Λ k (P.row i)) =
          m j * S.sum fun k ↦ P.B k j * P.Λ k (P.row i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsub : (P.col_support_finite j).toFinset ⊆ S :=
        Finset.subset_biUnion_of_mem (fun x ↦ (P.col_support_finite x).toFinset) hj
      rw [hfac, P.compat_of_subset_dec j (P.row i) hsub]
    rw [Finset.sum_congr rfl hinner]
    have hinj : ∀ j : Kex, (P.row i = P.row j) ↔ j = i :=
      fun j ↦ ⟨fun h ↦ (P.row.injective h).symm, fun h ↦ h ▸ rfl⟩
    by_cases hmem : i ∈ m.support
    · rw [Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [(hinj j).not.mpr hj])
        (fun hnot ↦ absurd hmem hnot)]
      simp
    · have hm0 : m i = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hm0, zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ i := fun h ↦ hmem (h ▸ hj)
      simp [(hinj j).not.mpr hne]
  have hprod0 : m i * (P.d i : ℤ) = 0 := hswap.symm.trans hsum_zero
  have hd_ne : (P.d i : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (P.d_pos i))
  exact (mul_eq_zero.mp hprod0).resolve_right hd_ne

private theorem laurentT_ne_zero (c : ℤ) : (LaurentPolynomial.T c : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff c) h
  simp at hc

/-- Uniqueness of the pointed degree `g` of any pointed element `z` (by compatibility of `P`). -/
theorem IsPointed.unique_deg {P : CompatibleMatrixPair K Kex} {g₁ g₂ : K →₀ ℤ}
    {z : IndexTorus P.Λ QuantumTorus.LatticeTorus.laurentTUnit}
    (h₁ : IsPointed P g₁ z) (h₂ : IsPointed P g₂ z) : g₁ = g₂ := by
  classical
  rcases h₁ with ⟨⟨c₁, hc₁⟩, hall₁⟩
  rcases h₂ with ⟨⟨c₂, hc₂⟩, hall₂⟩
  have hne₁ : QuantumTorus.LatticeTorus.coeff g₁ z ≠ 0 := by
    rw [hc₁]
    exact laurentT_ne_zero c₁
  have hne₂ : QuantumTorus.LatticeTorus.coeff g₂ z ≠ 0 := by
    rw [hc₂]
    exact laurentT_ne_zero c₂
  obtain ⟨n₁, hn₁⟩ := hall₂ g₁ hne₁
  obtain ⟨n₂, hn₂⟩ := hall₁ g₂ hne₂
  let m₁ : Kex →₀ ℤ := n₁.mapRange Nat.cast Nat.cast_zero
  let m₂ : Kex →₀ ℤ := n₂.mapRange Nat.cast Nat.cast_zero
  have hadd_b : P.mulBVec (m₁ + m₂) = 0 := by
    ext k
    have hm_eq : g₁ + P.mulBVec (m₂ + m₁) = g₁ := by
      calc g₁ + P.mulBVec (m₂ + m₁)
          = g₁ + (P.mulBVec m₂ + P.mulBVec m₁) := by
              congr 1; ext r
              simp only [CompatibleMatrixPair.mulBVec_apply, Finsupp.add_apply]
              rw [Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by ring)]
        _ = (g₁ + P.mulBVec m₂) + P.mulBVec m₁ := (add_assoc _ _ _).symm
        _ = g₂ + P.mulBVec m₁ := by rw [← hn₂]
        _ = g₁ := hn₁.symm
    have hm_zero : P.mulBVec (m₂ + m₁) = 0 := by
      have h := congrArg (fun x ↦ -g₁ + x) hm_eq
      simpa [neg_add_cancel_left] using h
    have hcomm : m₁ + m₂ = m₂ + m₁ := add_comm m₁ m₂
    rw [hcomm, hm_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hn1_zero : n₁ = 0 := by
    ext i
    have hm0 : (n₁ i : ℤ) + (n₂ i : ℤ) = 0 := by
      simpa [m₁, m₂] using compat_mulBVec_eq_zero P hadd_b i
    have hi0 : n₁ i = 0 := by omega
    simpa using hi0
  have hz : (0 : Kex →₀ ℕ).mapRange Nat.cast Nat.cast_zero = (0 : Kex →₀ ℤ) :=
    Finsupp.mapRange_zero
  rw [hn₁, hn1_zero, hz]
  have h0 : P.mulBVec (0 : Kex →₀ ℤ) = 0 := by
    ext k; simp [CompatibleMatrixPair.mulBVec_apply]
  rw [h0, add_zero]

/-- Every Weyl-ordered monomial `LatticeTorus.monomial g` is pointed with degree `g`. -/
theorem IsPointed.monomial (P : CompatibleMatrixPair K Kex) (g : K →₀ ℤ) :
    IsPointed P g (QuantumTorus.LatticeTorus.monomial g) := by
  classical
  refine ⟨⟨0, by simp [LaurentPolynomial.T_zero]⟩, fun u hu ↦ ?_⟩
  rw [QuantumTorus.LatticeTorus.coeff_monomial] at hu
  split_ifs at hu with hgu
  · refine ⟨0, ?_⟩
    have hz : (0 : Kex →₀ ℕ).mapRange Nat.cast Nat.cast_zero = (0 : Kex →₀ ℤ) :=
      Finsupp.mapRange_zero
    rw [hgu, hz]
    have h0 : P.mulBVec (0 : Kex →₀ ℤ) = 0 := by
      ext k; simp [CompatibleMatrixPair.mulBVec_apply]
    rw [h0, add_zero]
  · exact absurd rfl hu

/-- Pointed degree `deg(z) : K →₀ ℤ` of a pointed element `z`. -/
noncomputable def pointedDeg (P : CompatibleMatrixPair K Kex)
    (z : IndexTorus P.Λ QuantumTorus.LatticeTorus.laurentTUnit) : K →₀ ℤ :=
  Classical.epsilon (fun g ↦ IsPointed P g z)

/-- Definitional unfolding of `pointedDeg`. -/
theorem pointedDeg_def (P : CompatibleMatrixPair K Kex)
    (z : IndexTorus P.Λ QuantumTorus.LatticeTorus.laurentTUnit) :
    pointedDeg P z = Classical.epsilon (fun g ↦ IsPointed P g z) := by
  with_unfolding_all rfl

/-- When `IsPointed P g z` holds, `pointedDeg P z` equals `g`. -/
theorem pointedDeg_eq_of_isPointed {P : CompatibleMatrixPair K Kex} {g : K →₀ ℤ}
    {z : IndexTorus P.Λ QuantumTorus.LatticeTorus.laurentTUnit}
    (h : IsPointed P g z) : pointedDeg P z = g :=
  IsPointed.unique_deg (Classical.epsilon_spec (p := fun g ↦ IsPointed P g z) ⟨g, h⟩) h

/-- Piece-wise linear `g`-vector mutation step under `mu_k^*`:
`g_j = -g'_j` at `j = row k`, `g'_j + [b'_{jk}]_+ g'_{row k}` if `g'_{row k} ≥ 0`,
and `g'_j + [-b'_{jk}]_+ g'_{row k}` if `g'_{row k} ≤ 0`. -/
def gVectorMutationStep [DecidableEq K] (B' : K → Kex → ℤ)
    (row : Kex ↪ K) (k : Kex) (g' : K → ℤ) (j : K) : ℤ :=
  if j = row k then -g' j
  else if 0 ≤ g' (row k) then g' j + (B' j k)⁺ * g' (row k)
  else g' j + (-B' j k)⁺ * g' (row k)

/-- Definitional unfolding of `gVectorMutationStep`. -/
theorem gVectorMutationStep_def [DecidableEq K] (B' : K → Kex → ℤ)
    (row : Kex ↪ K) (k : Kex) (g' : K → ℤ) (j : K) :
    gVectorMutationStep B' row k g' j =
      if j = row k then -g' j
      else if 0 ≤ g' (row k) then g' j + (B' j k)⁺ * g' (row k)
      else g' j + (-B' j k)⁺ * g' (row k) := by
  with_unfolding_all rfl

/-- Rank-2 (`B_2`) witness of the quantum exchange relation at vertex `0`:
`mu_0^*(Z'_0) = Z^{-e_0} + Z^{-e_0 + 2 e_1}`. -/
theorem b2_muStar_gen_zero {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (v : Rˣ) :
    bzMutateSkewFracEquiv b2CompatiblePair 0 v
        (indexTorusGenFrac (b2CompatiblePair.bzMutate 0).Λ_alt v 0) =
      indexTorusMonFrac b2CompatiblePair.Λ_alt v (-Finsupp.single (0 : Fin 2) 1) +
        indexTorusMonFrac b2CompatiblePair.Λ_alt v
          (-Finsupp.single (0 : Fin 2) 1 + 2 • Finsupp.single (1 : Fin 2) 1) := by
  have h0 : (0 : Fin 2) = b2CompatiblePair.row 0 := by
    simp [b2CompatiblePair_row]
  conv_lhs =>
    arg 2
    arg 3
    rw [h0]
  rw [bzMutateSkewFracEquiv_gen_self]
  have hp : bzMutatePosExp b2CompatiblePair 0 =
      -Finsupp.single (0 : Fin 2) 1 + 2 • Finsupp.single (1 : Fin 2) 1 := by
    ext i
    rw [bzMutatePosExp_apply, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    fin_cases i
    · simp [b2CompatiblePair_row]
    · simp [b2CompatiblePair_row, b2CompatiblePair_B_apply, Int.reduceNeg, Nat.ofNat_nonneg]
  have hn : bzMutateNegExp b2CompatiblePair 0 = -Finsupp.single (0 : Fin 2) 1 := by
    ext i
    rw [bzMutateNegExp_apply, Finsupp.neg_apply, Finsupp.single_apply]
    fin_cases i
    · simp [b2CompatiblePair_row]
    · simp [b2CompatiblePair_row, b2CompatiblePair_B_apply]
  rw [hp, hn, add_comm]

/-- Rank-2 (`B_2`) witness of `IsPointed` and `pointedDeg` on `b2CompatiblePair`. -/
theorem b2_pointed_monomial_witness :
    let g : Fin 2 →₀ ℤ := Finsupp.single 0 3 + Finsupp.single 1 (-2)
    let z : IndexTorus b2CompatiblePair.Λ QuantumTorus.LatticeTorus.laurentTUnit :=
      QuantumTorus.LatticeTorus.monomial g
    IsPointed b2CompatiblePair g z ∧ pointedDeg b2CompatiblePair z = g := by
  intro g z
  have h := IsPointed.monomial b2CompatiblePair g
  exact ⟨h, pointedDeg_eq_of_isPointed h⟩

end PointedAndDegrees

end QuantumCluster
