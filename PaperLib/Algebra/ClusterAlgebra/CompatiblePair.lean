/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ClusterAlgebra.ValuedQuiver
public import PaperLib.Algebra.QuantumGroup.QuantumTorus.BarInvolution
public import PaperLib.Algebra.QuantumGroup.QuantumTorus.FreeSkewFrac
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Tactic.Ring

/-!
# Berenstein-Zelevinsky Compatible Pairs and Index-Set Quantum Tori

This module formalizes:

1. **Alternating index matrices, index-set quantum tori, bar-involution, and skew fraction fields**:
   `QuantumCluster.IsAlternatingIndexMatrix`, the induced bilinear form `QuantumCluster.indexForm`
   on `K →₀ ℤ`, the index-set quantum torus `QuantumCluster.IndexTorus`, monomial generators
   `QuantumCluster.torusGen` and `QuantumCluster.torusGenUnit`, quasi-commutation
   `QuantumCluster.torusGen_mul_torusGen_comm`, the Weyl-ordered product expansion
   `QuantumCluster.monomial_eq_weylOrderedProd`, the Laurent bar anti-involution
   `QuantumCluster.indexTorusBarEquiv` and `QuantumCluster.indexTorusBar`, and the Goldie skew
   fraction division ring `QuantumCluster.IndexSkewFrac`.
2. **Berenstein-Zelevinsky compatible matrix pairs `(Λ, B)`**:
   `QuantumCluster.CompatibleMatrixPair` on arbitrary (possibly infinite) index types `(K, Kex)`
   with mutable embedding `row : Kex ↪ K` and column-finite exchange matrix `B`, together with
   skew-symmetrizability `CompatibleMatrixPair.skew_symm` and bridges `toExchangeMatrix` and
   `toValuedQuiver`.

## Main declarations

* `QuantumCluster.IsAlternatingIndexMatrix`, `QuantumCluster.indexForm`,
  `QuantumCluster.isAlternatingForm_indexForm`, `QuantumCluster.IndexTorus`,
  `QuantumCluster.torusGen`, `QuantumCluster.torusGenUnit`,
  `QuantumCluster.torusGen_mul_torusGen_comm`, `QuantumCluster.monomial_eq_weylOrderedProd`
* `QuantumCluster.indexTorusBarEquiv`, `QuantumCluster.indexTorusBar`,
  `QuantumCluster.IndexSkewFrac`, `QuantumCluster.ofIndexTorus`,
  `QuantumCluster.indexTorusGenFrac`, `QuantumCluster.indexTorusMonFrac`
* `QuantumCluster.CompatibleMatrixPair`, `QuantumCluster.CompatibleMatrixPair.skew_symm`,
  `QuantumCluster.CompatibleMatrixPair.diag_zero`,
  `QuantumCluster.CompatibleMatrixPair.toExchangeMatrix`,
  `QuantumCluster.CompatibleMatrixPair.toValuedQuiver`
-/

public section

namespace QuantumCluster

/-! ### 1. Index-Set Alternating Bilinear Forms and Lattice Quantum Tori -/

section IndexTorusSection

variable {K : Type*}

/-- An index-indexed integer kernel `Λ : K → K → ℤ` is alternating when its diagonal vanishes and
`Λ i j = -Λ j i` for all `i, j : K`. -/
def IsAlternatingIndexMatrix (Λ : K → K → ℤ) : Prop :=
  (∀ i : K, Λ i i = 0) ∧ (∀ i j : K, Λ i j = -Λ j i)

/-- Unapplied definitional unfolding of `IsAlternatingIndexMatrix`. -/
theorem isAlternatingIndexMatrix_def :
    (IsAlternatingIndexMatrix (K := K)) =
      fun Λ ↦ (∀ i : K, Λ i i = 0) ∧ (∀ i j : K, Λ i j = -Λ j i) := by
  with_unfolding_all rfl

/-- Characterization of `IsAlternatingIndexMatrix`. -/
@[simp, grind =]
theorem isAlternatingIndexMatrix_iff {Λ : K → K → ℤ} :
    IsAlternatingIndexMatrix Λ ↔ (∀ i : K, Λ i i = 0) ∧ (∀ i j : K, Λ i j = -Λ j i) :=
  Iff.rfl

/-- Diagonal entries of an alternating index matrix vanish. -/
theorem IsAlternatingIndexMatrix.diag_zero {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ)
    (i : K) : Λ i i = 0 :=
  hΛ.1 i

/-- Off-diagonal entries of an alternating index matrix are skew-symmetric. -/
theorem IsAlternatingIndexMatrix.neg_swap {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ)
    (i j : K) : Λ i j = -Λ j i :=
  hΛ.2 i j

/-- Symmetric sum `Λ i j + Λ j i` vanishes for an alternating index matrix. -/
theorem IsAlternatingIndexMatrix.add_swap {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ)
    (i j : K) : Λ i j + Λ j i = 0 := by
  rw [hΛ.neg_swap i j, neg_add_cancel]

/-- Bilinear form on `K →₀ ℤ` induced by `Λ : K → K → ℤ` via `Finsupp.lsum` with sign convention
`indexForm Λ (Finsupp.single i 1) (Finsupp.single j 1) = -Λ i j`. -/
noncomputable def indexForm (Λ : K → K → ℤ) : (K →₀ ℤ) →ₗ[ℤ] (K →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun i ↦
    (LinearMap.lsmul ℤ ((K →₀ ℤ) →ₗ[ℤ] ℤ)).flip
      (Finsupp.lsum ℤ fun j ↦ LinearMap.mulRight ℤ (-Λ i j))

/-- Unapplied definitional unfolding of `indexForm`. -/
theorem indexForm_def (Λ : K → K → ℤ) :
    indexForm Λ =
      Finsupp.lsum ℤ fun i ↦
        (LinearMap.lsmul ℤ ((K →₀ ℤ) →ₗ[ℤ] ℤ)).flip
          (Finsupp.lsum ℤ fun j ↦ LinearMap.mulRight ℤ (-Λ i j)) := by
  with_unfolding_all rfl

/-- Explicit finitely supported double-sum evaluation of `indexForm`. -/
theorem indexForm_apply (Λ : K → K → ℤ) (x y : K →₀ ℤ) :
    indexForm Λ x y = x.sum fun i a ↦ y.sum fun j b ↦ a * b * (-Λ i j) := by
  rw [indexForm_def, Finsupp.lsum_apply]
  simp only [Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.flip_apply,
    LinearMap.lsmul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, Finsupp.lsum_apply, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.mulRight_apply, smul_eq_mul]
  ring

/-- Evaluation of `indexForm Λ` on scaled basis elements `Finsupp.single`. -/
@[simp, grind =]
theorem indexForm_single (Λ : K → K → ℤ) (i j : K) (a b : ℤ) :
    indexForm Λ (Finsupp.single i a) (Finsupp.single j b) = a * b * (-Λ i j) := by
  rw [indexForm_apply, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Evaluation of `indexForm Λ` on unit basis vectors `Finsupp.single i 1` and
`Finsupp.single j 1`. -/
@[grind =]
theorem indexForm_single_single (Λ : K → K → ℤ) (i j : K) :
    indexForm Λ (Finsupp.single i 1) (Finsupp.single j 1) = -Λ i j := by
  simp

/-- An alternating index matrix induces an alternating `ℤ`-bilinear form on `K →₀ ℤ`. -/
theorem isAlternatingForm_indexForm {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) :
    QuantumTorus.IsAlternatingForm (indexForm Λ) := by
  intro x
  have h2 : indexForm Λ x x + indexForm Λ x x = 0 := by
    rw [indexForm_apply]; simp only [Finsupp.sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hswap := hΛ.add_swap i j
    calc x i * x j * (-Λ i j) + x j * x i * (-Λ j i)
        = -(x i * x j * (Λ i j + Λ j i)) := by ring
      _ = 0 := by rw [hswap, mul_zero, neg_zero]
  omega

/-- Index-set lattice quantum torus over a commutative ring `R` with quantization unit `v : Rˣ`
and alternating index matrix `Λ : K → K → ℤ`. -/
abbrev IndexTorus {R : Type*} [CommRing R] (Λ : K → K → ℤ) (v : Rˣ) :=
  QuantumTorus.LatticeTorus (indexForm Λ) v

/-- Standard monomial generator `Z_i = monomial (Finsupp.single i 1)` of `IndexTorus Λ v`. -/
noncomputable def torusGen {R : Type*} [CommRing R] (Λ : K → K → ℤ) (v : Rˣ) (i : K) :
    IndexTorus Λ v :=
  QuantumTorus.LatticeTorus.monomial (Finsupp.single i 1)

/-- Definitional unfolding of `torusGen`. -/
theorem torusGen_def {R : Type*} [CommRing R] (Λ : K → K → ℤ) (v : Rˣ) (i : K) :
    torusGen Λ v i = QuantumTorus.LatticeTorus.monomial (Finsupp.single i 1) := by
  with_unfolding_all rfl

/-- Unit promotion of the `i`-th generator `torusGen Λ v i` in `(IndexTorus Λ v)ˣ`. -/
noncomputable def torusGenUnit {R : Type*} [CommRing R] {Λ : K → K → ℤ}
    (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) (i : K) : (IndexTorus Λ v)ˣ :=
  QuantumTorus.LatticeTorus.monomialUnit (isAlternatingForm_indexForm hΛ) (Finsupp.single i 1)

/-- Coercing `torusGenUnit hΛ v i` to `IndexTorus Λ v` recovers `torusGen Λ v i`. -/
@[simp, grind =]
theorem val_torusGenUnit {R : Type*} [CommRing R] {Λ : K → K → ℤ}
    (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) (i : K) :
    ((torusGenUnit hΛ v i : (IndexTorus Λ v)ˣ) : IndexTorus Λ v) = torusGen Λ v i :=
  QuantumTorus.LatticeTorus.val_monomialUnit (isAlternatingForm_indexForm hΛ) (Finsupp.single i 1)

/-- Integer powers of `torusGenUnit hΛ v i` evaluate to `monomial (Finsupp.single i n)`. -/
@[simp, grind =]
theorem val_torusGenUnit_zpow {R : Type*} [CommRing R] {Λ : K → K → ℤ}
    (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) (i : K) (n : ℤ) :
    ((torusGenUnit hΛ v i ^ n : (IndexTorus Λ v)ˣ) : IndexTorus Λ v) =
      QuantumTorus.LatticeTorus.monomial (Finsupp.single i n) := by
  rw [torusGenUnit, QuantumTorus.LatticeTorus.val_monomialUnit_zpow, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- Fundamental `v`-commutation relation between generators `torusGen Λ v i` and
`torusGen Λ v j`. -/
theorem torusGen_mul_torusGen_comm {R : Type*} [CommRing R] {Λ : K → K → ℤ}
    (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) (i j : K) :
    torusGen Λ v i * torusGen Λ v j =
      ((v ^ (2 * Λ i j) : Rˣ) : R) • (torusGen Λ v j * torusGen Λ v i) := by
  rw [torusGen_def, torusGen_def,
    QuantumTorus.LatticeTorus.monomial_comm (isAlternatingForm_indexForm hΛ),
    indexForm_single_single, show (-2 : ℤ) * -Λ i j = 2 * Λ i j from by ring]

private theorem list_map_sum_of_nodup [DecidableEq K] {M : Type*} [AddCommMonoid M]
    (l : List K) (hl : l.Nodup) (f : K → M) :
    (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hl.1), ih hl.2]

private theorem list_map_single_sum [LinearOrder K] (a : K →₀ ℤ) :
    ((a.support.sort (· ≤ ·)).map fun i ↦ Finsupp.single i (a i)).sum = a := by
  rw [list_map_sum_of_nodup (a.support.sort (· ≤ ·)) (Finset.sort_nodup a.support (· ≤ ·)),
    Finset.sort_toFinset]
  exact Finsupp.sum_single a

private theorem orderedFormSum_sort_single [LinearOrder K] (Λ : K → K → ℤ) (a : K →₀ ℤ) :
    QuantumTorus.LatticeTorus.orderedFormSum (indexForm Λ)
        ((a.support.sort (· ≤ ·)).map fun i ↦ Finsupp.single i (a i)) =
      ∑ i ∈ a.support, ∑ j ∈ a.support, if i < j then -(a i * a j * Λ i j) else 0 := by
  let L := a.support.sort (· ≤ ·)
  let L' := L.map fun i ↦ Finsupp.single i (a i)
  rw [QuantumTorus.LatticeTorus.orderedFormSum_eq_sum]
  let e : Fin L'.length ≃ Fin L.length := finCongr (List.length_map _)
  have hp : List.Pairwise (· ≤ ·) L := Finset.pairwise_sort a.support (· ≤ ·)
  have hnodup : L.Nodup := Finset.sort_nodup a.support (· ≤ ·)
  have hlt_iff : ∀ p q : Fin L.length, p < q ↔ L[p] < L[q] := by
    intro p q
    have hp' := List.pairwise_iff_getElem.mp hp
    refine ⟨fun h ↦ lt_of_le_of_ne (hp' p q p.2 q.2 h) ?_, fun h ↦ ?_⟩
    · intro heq
      have hfin : p = q := List.nodup_iff_injective_getElem.mp hnodup heq
      subst hfin
      exact lt_irrefl p h
    · rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact hlt
      · exact absurd h (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le h (hp' q p q.2 p.2 hgt)) (lt_irrefl _)
  have hfin : (∑ p : Fin L'.length, ∑ q : Fin L'.length,
      if p < q then indexForm Λ L'[p] L'[q] else 0) =
      ∑ p : Fin L.length, ∑ q : Fin L.length,
        if L[p] < L[q] then -(a L[p] * a L[q] * Λ L[p] L[q]) else 0 := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq : e.symm p < e.symm q ↔ L[p] < L[q] := by
      have h1 : e.symm p < e.symm q ↔ p < q := by simp [e, Fin.cast_lt_cast]
      exact h1.trans (hlt_iff p q)
    have hidx : indexForm Λ L'[e.symm p] L'[e.symm q] = -(a L[p] * a L[q] * Λ L[p] L[q]) := by
      simp [L', e, indexForm_single]
    split_ifs with h1 h2 h2
    · exact hidx
    · exact absurd (hpq.mp h1) h2
    · exact absurd (hpq.mpr h2) h1
    · rfl
  rw [hfin]
  have houter : ∀ f : K → ℤ, (∑ p : Fin L.length, f L[p]) = ∑ i ∈ a.support, f i := fun f ↦ by
    have h1 : (List.ofFn fun p : Fin L.length ↦ f L[p]) = L.map f := by
      conv_rhs => rw [← List.ofFn_getElem (xs := L)]
      rw [List.map_ofFn]
      rfl
    rw [← List.sum_ofFn, h1, list_map_sum_of_nodup L hnodup f, Finset.sort_toFinset]
  calc (∑ p : Fin L.length, ∑ q : Fin L.length,
          if L[p] < L[q] then -(a L[p] * a L[q] * Λ L[p] L[q]) else 0)
      = ∑ i ∈ a.support, ∑ q : Fin L.length,
          if i < L[q] then -(a i * a L[q] * Λ i L[q]) else 0 :=
        houter fun i ↦ ∑ q : Fin L.length, if i < L[q] then -(a i * a L[q] * Λ i L[q]) else 0
    _ = ∑ i ∈ a.support, ∑ j ∈ a.support,
          if i < j then -(a i * a j * Λ i j) else 0 :=
        Finset.sum_congr rfl fun i _ ↦
          houter fun j ↦ if i < j then -(a i * a j * Λ i j) else 0

/-- Weyl-ordered product expansion expressing `monomial a` in `IndexTorus Λ v` as a `v`-power
multiple of the sorted product of generator powers `torusGenUnit hΛ v i ^ a i`. -/
theorem monomial_eq_weylOrderedProd [LinearOrder K] {R : Type*} [CommRing R] {Λ : K → K → ℤ}
    (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) (a : K →₀ ℤ) :
    (QuantumTorus.LatticeTorus.monomial a : IndexTorus Λ v) =
      ((v ^ (∑ i ∈ a.support, ∑ j ∈ a.support,
        if j < i then a i * a j * Λ i j else 0) : Rˣ) : R) •
        ((a.support.sort (· ≤ ·)).map fun i ↦
          ((torusGenUnit hΛ v i ^ a i : (IndexTorus Λ v)ˣ) : IndexTorus Λ v)).prod := by
  let L := a.support.sort (· ≤ ·)
  let L' := L.map fun i ↦ Finsupp.single i (a i)
  have hmap : (L'.map (QuantumTorus.LatticeTorus.monomial : (K →₀ ℤ) → IndexTorus Λ v)) =
      L.map fun i ↦ ((torusGenUnit hΛ v i ^ a i : (IndexTorus Λ v)ˣ) : IndexTorus Λ v) := by
    simp only [L', List.map_map]
    exact List.map_congr_left fun i _ ↦ by simp [val_torusGenUnit_zpow]
  have hexp : QuantumTorus.LatticeTorus.orderedFormSum (indexForm Λ) L' =
      ∑ i ∈ a.support, ∑ j ∈ a.support, if j < i then a i * a j * Λ i j else 0 := by
    rw [orderedFormSum_sort_single]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hji
    · rw [hΛ.neg_swap j i]; ring
    · rfl
  calc (QuantumTorus.LatticeTorus.monomial a : IndexTorus Λ v)
      = QuantumTorus.LatticeTorus.monomial L'.sum := by rw [list_map_single_sum]
    _ = ((v ^ QuantumTorus.LatticeTorus.orderedFormSum (indexForm Λ) L' : Rˣ) : R) •
          (L'.map (QuantumTorus.LatticeTorus.monomial : (K →₀ ℤ) → IndexTorus Λ v)).prod :=
        QuantumTorus.LatticeTorus.monomial_listSum (indexForm Λ) v L'
    _ = ((v ^ (∑ i ∈ a.support, ∑ j ∈ a.support,
          if j < i then a i * a j * Λ i j else 0) : Rˣ) : R) •
          (L.map fun i ↦
            ((torusGenUnit hΛ v i ^ a i : (IndexTorus Λ v)ˣ) : IndexTorus Λ v)).prod := by
        rw [hexp, hmap]

/-- Untwisted bar anti-equivalence on `IndexTorus Λ QuantumTorus.LatticeTorus.laurentTUnit` over
`LaurentPolynomial ℤ`, sending `T n ↦ T (-n)` and fixing every generator `torusGen Λ _ k`. -/
noncomputable def indexTorusBarEquiv {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) :
    IndexTorus Λ QuantumTorus.LatticeTorus.laurentTUnit ≃+*
      (IndexTorus Λ QuantumTorus.LatticeTorus.laurentTUnit)ᵐᵒᵖ :=
  QuantumTorus.LatticeTorus.laurentBarTwist (isAlternatingForm_indexForm hΛ) 0

/-- Unapplied definitional unfolding of `indexTorusBarEquiv`. -/
theorem indexTorusBarEquiv_def {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) :
    indexTorusBarEquiv hΛ =
      QuantumTorus.LatticeTorus.laurentBarTwist (isAlternatingForm_indexForm hΛ) 0 := by
  with_unfolding_all rfl

/-- Bar anti-involution on `IndexTorus Λ QuantumTorus.LatticeTorus.laurentTUnit`. -/
noncomputable def indexTorusBar {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) :
    IndexTorus Λ QuantumTorus.LatticeTorus.laurentTUnit →
      IndexTorus Λ QuantumTorus.LatticeTorus.laurentTUnit :=
  QuantumTorus.LatticeTorus.laurentBar (isAlternatingForm_indexForm hΛ)

/-- Unapplied definitional unfolding of `indexTorusBar`. -/
theorem indexTorusBar_def {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) :
    indexTorusBar hΛ =
      QuantumTorus.LatticeTorus.laurentBar (isAlternatingForm_indexForm hΛ) := by
  with_unfolding_all rfl

/-- `indexTorusBar` fixes every Weyl-ordered monomial `LatticeTorus.monomial a`. -/
@[simp, grind =]
theorem indexTorusBar_monomial {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ)
    (a : K →₀ ℤ) :
    indexTorusBar hΛ (QuantumTorus.LatticeTorus.monomial a) =
      QuantumTorus.LatticeTorus.monomial a := by
  rw [indexTorusBar_def, QuantumTorus.LatticeTorus.laurentBar_monomial]

/-- `indexTorusBar` fixes every generator `torusGen Λ _ k`. -/
@[simp, grind =]
theorem indexTorusBar_torusGen {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) (k : K) :
    indexTorusBar hΛ (torusGen Λ QuantumTorus.LatticeTorus.laurentTUnit k) =
      torusGen Λ QuantumTorus.LatticeTorus.laurentTUnit k := by
  rw [torusGen_def, indexTorusBar_monomial]

/-- `indexTorusBar` is `barEquiv ℤ`-semilinear. -/
@[simp, grind =]
theorem indexTorusBar_smul {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ)
    (c : LaurentPolynomial ℤ) (f : IndexTorus Λ QuantumTorus.LatticeTorus.laurentTUnit) :
    indexTorusBar hΛ (c • f) = LaurentPolynomial.barEquiv ℤ c • indexTorusBar hΛ f := by
  rw [indexTorusBar_def, QuantumTorus.LatticeTorus.laurentBar_smul]

/-- `indexTorusBar` reverses multiplication. -/
theorem indexTorusBar_mul {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ)
    (f g : IndexTorus Λ QuantumTorus.LatticeTorus.laurentTUnit) :
    indexTorusBar hΛ (f * g) = indexTorusBar hΛ g * indexTorusBar hΛ f := by
  rw [indexTorusBar_def, QuantumTorus.LatticeTorus.laurentBar_mul]

/-- `indexTorusBar` is an involution. -/
@[simp, grind =]
theorem indexTorusBar_involutive {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ)
    (f : IndexTorus Λ QuantumTorus.LatticeTorus.laurentTUnit) :
    indexTorusBar hΛ (indexTorusBar hΛ f) = f := by
  rw [indexTorusBar_def, QuantumTorus.LatticeTorus.laurentBar_laurentBar]

/-- Goldie skew fraction division ring of `IndexTorus Λ v` over a commutative Noetherian
domain `R`. -/
abbrev IndexSkewFrac {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) : Type _ :=
  QuantumTorus.LatticeTorus.FreeSkewFrac (isAlternatingForm_indexForm hΛ) v

/-- Canonical embedding `IndexTorus Λ v →ₐ[R] IndexSkewFrac hΛ v`. -/
noncomputable abbrev ofIndexTorus {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) :
    IndexTorus Λ v →ₐ[R] IndexSkewFrac hΛ v :=
  QuantumTorus.LatticeTorus.ofFreeTorus (isAlternatingForm_indexForm hΛ) v

/-- Injectivity of `ofIndexTorus`. -/
theorem ofIndexTorus_injective {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) :
    Function.Injective (ofIndexTorus hΛ v) :=
  QuantumTorus.LatticeTorus.ofFreeTorus_injective (isAlternatingForm_indexForm hΛ) v

/-- Generator `Z_k` embedded in `IndexSkewFrac hΛ v`. -/
noncomputable def indexTorusGenFrac {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) (k : K) :
    IndexSkewFrac hΛ v :=
  ofIndexTorus hΛ v (torusGen Λ v k)

/-- Definitional unfolding of `indexTorusGenFrac`. -/
theorem indexTorusGenFrac_def {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) (k : K) :
    indexTorusGenFrac hΛ v k = ofIndexTorus hΛ v (torusGen Λ v k) := by
  with_unfolding_all rfl

/-- Weyl-ordered monomial `Z^a` embedded in `IndexSkewFrac hΛ v`. -/
noncomputable def indexTorusMonFrac {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) (a : K →₀ ℤ) :
    IndexSkewFrac hΛ v :=
  ofIndexTorus hΛ v (QuantumTorus.LatticeTorus.monomial a)

/-- Definitional unfolding of `indexTorusMonFrac`. -/
theorem indexTorusMonFrac_def {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Λ : K → K → ℤ} (hΛ : IsAlternatingIndexMatrix Λ) (v : Rˣ) (a : K →₀ ℤ) :
    indexTorusMonFrac hΛ v a = ofIndexTorus hΛ v (QuantumTorus.LatticeTorus.monomial a) := by
  with_unfolding_all rfl

end IndexTorusSection

/-! ### 2. Berenstein-Zelevinsky Compatible Matrix Pairs -/

/-- A Berenstein-Zelevinsky compatible pair `(Λ, B)` on index types `(K, Kex)` with mutable
embedding `row : Kex ↪ K`, alternating index matrix `Λ : K → K → ℤ`, column-finite rectangular
exchange matrix `B : K → Kex → ℤ`, and positive integer multipliers `d : Kex → ℕ` satisfying
`∑_k B_{k, i} Λ_{k, j} = δ_{j, row i} d_i`. -/
@[ext]
structure CompatibleMatrixPair (K Kex : Type*) where
  /-- Embedding of mutable indices into all indices. -/
  row : Kex ↪ K
  /-- Alternating coefficient matrix `Λ : K → K → ℤ`. -/
  Λ : K → K → ℤ
  /-- Alternating property of `Λ`. -/
  Λ_alt : IsAlternatingIndexMatrix Λ
  /-- Column-finite exchange matrix `B : K → Kex → ℤ`. -/
  B : K → Kex → ℤ
  /-- Finiteness of each column support `{i : K | B i j ≠ 0}`. -/
  col_support_finite : ∀ j : Kex, {i : K | B i j ≠ 0}.Finite
  /-- Positive integer symmetrizer multipliers on mutable indices. -/
  d : Kex → ℕ
  /-- Positivity `0 < d j` for every mutable index `j`. -/
  d_pos : ∀ j : Kex, 0 < d j
  /-- Compatibility equation `∑_k B_{k, i} Λ_{k, j} = δ_{j, row i} d_i`. -/
  compat : ∀ (i : Kex) (j : K),
    (col_support_finite i).toFinset.sum (fun k ↦ B k i * Λ k j) =
      by classical exact if j = row i then (d i : ℤ) else 0

namespace CompatibleMatrixPair

section BasicProperties

variable {K Kex : Type*}

private theorem sum_col_support_eq_of_subset (P : CompatibleMatrixPair K Kex) (i : Kex)
    {S : Finset K} (hS : (P.col_support_finite i).toFinset ⊆ S) (f : K → ℤ) :
    S.sum (fun k ↦ P.B k i * f k) =
      (P.col_support_finite i).toFinset.sum (fun k ↦ P.B k i * f k) := by
  refine (Finset.sum_subset hS fun k _ hk ↦ ?_).symm
  have h0 : P.B k i = 0 := by
    by_contra hne
    exact hk ((P.col_support_finite i).mem_toFinset.mpr hne)
  rw [h0, zero_mul]

/-- Compatibility sum evaluated over any superset `S` of the `i`-th column support. -/
theorem compat_of_subset (P : CompatibleMatrixPair K Kex) (i : Kex) (j : K)
    {S : Finset K} (hS : (P.col_support_finite i).toFinset ⊆ S) :
    S.sum (fun k ↦ P.B k i * P.Λ k j) =
      by classical exact if j = P.row i then (P.d i : ℤ) else 0 := by
  rw [P.sum_col_support_eq_of_subset i hS, P.compat i j]

/-- Compatibility sum evaluated over a superset `S` using a `[DecidableEq K]` instance. -/
theorem compat_of_subset_dec [DecidableEq K] (P : CompatibleMatrixPair K Kex) (i : Kex) (j : K)
    {S : Finset K} (hS : (P.col_support_finite i).toFinset ⊆ S) :
    S.sum (fun k ↦ P.B k i * P.Λ k j) = if j = P.row i then (P.d i : ℤ) else 0 := by
  convert P.compat_of_subset i j hS

private theorem eval_col_compat_entry (P : CompatibleMatrixPair K Kex) (i j : Kex) :
    (P.col_support_finite j).toFinset.sum
        (fun l ↦ P.B l j * (by classical exact if l = P.row i then (P.d i : ℤ) else 0)) =
      (P.d i : ℤ) * P.B (P.row i) j := by
  classical
  by_cases hmem : P.row i ∈ (P.col_support_finite j).toFinset
  · rw [Finset.sum_eq_single (P.row i)]
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, mul_comm]
    · intro l _ hl
      rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (absurd heq hl), mul_zero]
    · intro hnot; exact absurd hmem hnot
  · have h0 : P.B (P.row i) j = 0 := by
      by_contra hne
      exact hmem ((P.col_support_finite j).mem_toFinset.mpr hne)
    rw [Finset.sum_eq_zero]
    · rw [h0, mul_zero]
    · intro l hl
      have hne : l ≠ P.row i := fun heq ↦ hmem (heq ▸ hl)
      rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (absurd heq hne), mul_zero]

/-- Compatibility implies skew-symmetrizability `(d i) * B (row i) j = -(d j) * B (row j) i` on
the mutable principal block. -/
theorem skew_symm (P : CompatibleMatrixPair K Kex) (i j : Kex) :
    (P.d i : ℤ) * P.B (P.row i) j = -((P.d j : ℤ) * P.B (P.row j) i) := by
  classical
  let Si := (P.col_support_finite i).toFinset
  let Sj := (P.col_support_finite j).toFinset
  have h1 : (∑ k ∈ Si, ∑ l ∈ Sj, P.B k i * P.B l j * P.Λ k l) =
      (P.d i : ℤ) * P.B (P.row i) j := by
    rw [Finset.sum_comm]
    simp_rw [← P.eval_col_compat_entry i j, ← P.compat i]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ k ∈ Si, ∑ l ∈ Sj, P.B k i * P.B l j * P.Λ k l) =
      -((P.d j : ℤ) * P.B (P.row j) i) := by
    simp_rw [← P.eval_col_compat_entry j i, ← P.compat j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [P.Λ_alt.neg_swap k l]; ring
  exact h1.symm.trans h2

/-- Diagonal entries `B (row k) k` of a compatible exchange matrix vanish. -/
@[simp, grind =]
theorem diag_zero (P : CompatibleMatrixPair K Kex) (k : Kex) :
    P.B (P.row k) k = 0 := by
  have h := P.skew_symm k k
  have hd : (0 : ℤ) < (P.d k : ℤ) := Int.natCast_pos.mpr (P.d_pos k)
  nlinarith

/-- Canonical `TauCeti.ExchangeMatrix` attached to `P : CompatibleMatrixPair K Kex`. -/
def toExchangeMatrix (P : CompatibleMatrixPair K Kex) : TauCeti.ExchangeMatrix P.row where
  matrix := Matrix.of P.B
  symmetrizer j := (P.d j : ℤ)
  isSkewSymmetrizer :=
    { pos := fun j ↦ Int.natCast_pos.mpr (P.d_pos j)
      mul_apply := fun i j ↦ P.skew_symm i j }

/-- Definitional unfolding of `CompatibleMatrixPair.toExchangeMatrix`. -/
theorem toExchangeMatrix_def (P : CompatibleMatrixPair K Kex) :
    P.toExchangeMatrix =
      { matrix := Matrix.of P.B
        symmetrizer := fun j ↦ (P.d j : ℤ)
        isSkewSymmetrizer :=
          { pos := fun j ↦ Int.natCast_pos.mpr (P.d_pos j)
            mul_apply := fun i j ↦ P.skew_symm i j } } := by
  with_unfolding_all rfl

/-- Underlying matrix of `P.toExchangeMatrix`. -/
@[simp, grind =]
theorem toExchangeMatrix_matrix (P : CompatibleMatrixPair K Kex) :
    P.toExchangeMatrix.matrix = Matrix.of P.B := by
  with_unfolding_all rfl

/-- Symmetrizer of `P.toExchangeMatrix`. -/
@[simp, grind =]
theorem toExchangeMatrix_symmetrizer (P : CompatibleMatrixPair K Kex) (j : Kex) :
    P.toExchangeMatrix.symmetrizer j = (P.d j : ℤ) := by
  with_unfolding_all rfl

/-- Canonical `ValuedQuiver` attached to `P : CompatibleMatrixPair K Kex`. -/
def toValuedQuiver (P : CompatibleMatrixPair K Kex) : ValuedQuiver K Kex :=
  ValuedQuiver.ofExchangeMatrix P.toExchangeMatrix

/-- Definitional unfolding of `CompatibleMatrixPair.toValuedQuiver`. -/
theorem toValuedQuiver_def (P : CompatibleMatrixPair K Kex) :
    P.toValuedQuiver = ValuedQuiver.ofExchangeMatrix P.toExchangeMatrix := by
  with_unfolding_all rfl

/-- The signed matrix of `P.toValuedQuiver` equals `Matrix.of P.B`. -/
@[simp, grind =]
theorem toValuedQuiver_toMatrix (P : CompatibleMatrixPair K Kex) :
    P.toValuedQuiver.toMatrix = Matrix.of P.B :=
  ValuedQuiver.toMatrix_ofExchangeMatrix P.toExchangeMatrix

end BasicProperties

end CompatibleMatrixPair

end QuantumCluster
