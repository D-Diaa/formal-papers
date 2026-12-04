module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.CominusculePeel
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum

import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic

/-!
# Exceptional Spherical Double-Flag Witnesses (`E_6(1)`, `E_6(6)`, `E_7(7)`)

This module proves Lie-algebraic symmetric double-flag sphericity (`IsLieSphericalDoubleFlag`) for
all three exceptional cases in the Littelmann--Stembridge classification, over any field `K` of
characteristic `0` (without requiring `IsAlgClosed K`):

* `isLieSphericalDoubleFlag_E6_compl_zero`: `(E₆, α₁)` (`J = {0}ᶜ`), via cominuscule peeling,
* `isLieSphericalDoubleFlag_E6_compl_five`: `(E₆, α₆)` (`J = {5}ᶜ`), via `graphPermE6`,
* `isLieSphericalDoubleFlag_E7_compl_six`: `(E₇, α₇)` (`J = {6}ᶜ`), via cominuscule peeling.

## Main declarations

Under `TauCeti.DynkinType`:
* Type `E₆` root-enumeration and parabolic-height API:
  `e6PosVec`, `e6PosIdx`, `coroot_e6PosIdx`, `e6Coroot_e6PosIdx` (`@[simp]`), `e6RootEquiv`,
  `coroot_e6RootEquiv_inl`, `coroot_e6RootEquiv_inr`, `root_E6_eq_sum_simple`,
  `parabolicHeight_E6_compl_singleton`, `isPos_e6PosIdx`.
* Type `E₆` Lie-spherical double-flag witnesses:
  `isLieSphericalDoubleFlag_E6_compl_zero`, `isLieSphericalDoubleFlag_E6_compl_five`.
* Type `E₇` root-enumeration and parabolic-height API:
  `root_E7_eq_sum_simple`, `parabolicHeight_E7_compl_singleton`, `e7PosIdx`,
  `e7PosIdx_val` (`@[simp]`), `coroot_e7PosIdx`, `isPos_e7PosIdx`.
* Type `E₇` Lie-spherical double-flag witness:
  `isLieSphericalDoubleFlag_E7_compl_six`.
-/

public section

open scoped Matrix

namespace TauCeti.DynkinType

universe u

section ExceptionalE6

private theorem e6_root_eq (ht : DynkinType.E6.Valid) (γ : Fin DynkinType.E6.numRoots)
    (k : Fin DynkinType.E6.rank) :
    (DynkinType.E6.simplyConnectedRootDatum ht).root γ k =
      e6Root (⟨γ.1, γ.2⟩ : Fin 72) (⟨k.1, k.2⟩ : Fin 6) := by
  rw [simplyConnectedRootDatum_E6 ht, e6SimplyConnectedRootDatum_root]; rfl

private theorem e6_coroot_eq (ht : DynkinType.E6.Valid) (γ : Fin DynkinType.E6.numRoots)
    (k : Fin DynkinType.E6.rank) :
    (DynkinType.E6.simplyConnectedRootDatum ht).coroot γ k =
      e6Coroot (⟨γ.1, γ.2⟩ : Fin 72) (⟨k.1, k.2⟩ : Fin 6) := by
  rw [simplyConnectedRootDatum_E6 ht, e6SimplyConnectedRootDatum_coroot]; rfl

/-- The 36 positive coroots of type `E₆` in the simple-coroot basis. -/
@[expose] def e6PosVec : Fin 36 → (Fin 6 → ℤ) := ![
  ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 0], ![0, 0, 1, 1, 0, 0],
  ![0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 1],
  ![0, 0, 1, 1, 1, 0], ![0, 1, 0, 1, 1, 0], ![0, 1, 1, 1, 0, 0],
  ![1, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 1],
  ![0, 1, 1, 1, 1, 0], ![1, 0, 1, 1, 1, 0], ![1, 1, 1, 1, 0, 0],
  ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 1, 0], ![1, 0, 1, 1, 1, 1],
  ![1, 1, 1, 1, 1, 0], ![0, 1, 1, 2, 1, 1], ![1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 1, 0], ![0, 1, 1, 2, 2, 1], ![1, 1, 1, 2, 1, 1],
  ![1, 1, 2, 2, 1, 0], ![1, 1, 1, 2, 2, 1], ![1, 1, 2, 2, 1, 1],
  ![1, 1, 2, 2, 2, 1], ![1, 1, 2, 3, 2, 1], ![1, 2, 2, 3, 2, 1]]

private def e6PosWord : Fin 36 → List (Fin 6) × Fin 6 := ![
  ([], 0), ([], 1), ([], 2), ([], 3), ([], 4), ([], 5),
  ([5], 4), ([4], 3), ([3], 2), ([3], 1), ([2], 0), ([5, 4], 3),
  ([4, 3], 2), ([4, 3], 1), ([2, 3], 1), ([3, 2], 0), ([5, 4, 3], 2), ([5, 4, 3], 1),
  ([4, 2, 3], 1), ([4, 3, 2], 0), ([1, 3, 2], 0), ([5, 4, 2, 3], 1), ([3, 4, 2, 3], 1),
  ([5, 4, 3, 2], 0), ([4, 1, 3, 2], 0), ([5, 3, 4, 2, 3], 1), ([5, 4, 1, 3, 2], 0),
  ([3, 4, 1, 3, 2], 0), ([4, 5, 3, 4, 2, 3], 1), ([5, 3, 4, 1, 3, 2], 0),
  ([2, 3, 4, 1, 3, 2], 0), ([4, 5, 3, 4, 1, 3, 2], 0), ([5, 2, 3, 4, 1, 3, 2], 0),
  ([4, 5, 2, 3, 4, 1, 3, 2], 0), ([3, 4, 5, 2, 3, 4, 1, 3, 2], 0),
  ([1, 3, 4, 5, 2, 3, 4, 1, 3, 2], 0)]

/-- Root-index realization of the `k`-th positive root of `E₆` via Weyl reflections. -/
noncomputable def e6PosIdx (ht : DynkinType.E6.Valid) (k : Fin 36) :
    Fin DynkinType.E6.numRoots :=
  weylWord DynkinType.E6 ht (e6PosWord k).1 (e6PosWord k).2

private theorem evalWeylCoroot_e6 (k : Fin 36) :
    evalWeylCoroot (CartanMatrix.E 6) (e6PosWord k).1 (e6PosWord k).2 = e6PosVec k := by
  revert k; decide

/-- The coroot coordinates of `e6PosIdx ht k` in the simply-connected `E₆` root datum equal
`e6PosVec k`. -/
theorem coroot_e6PosIdx (ht : DynkinType.E6.Valid) (k : Fin 36) :
    (DynkinType.E6.simplyConnectedRootDatum ht).coroot (e6PosIdx ht k) =
      fun i : Fin DynkinType.E6.rank ↦ e6PosVec k ⟨i.1, i.2⟩ := by
  have h1 := coroot_weylWord DynkinType.E6 ht (e6PosWord k).1 (e6PosWord k).2
  rw [cartanMatrix_E6] at h1
  exact h1.trans (evalWeylCoroot_e6 k)

/-- Evaluating `e6Coroot` at the `Fin 72` cast of `e6PosIdx ht k` yields `e6PosVec k`. -/
@[simp] theorem e6Coroot_e6PosIdx (ht : DynkinType.E6.Valid) (k : Fin 36) :
    e6Coroot (⟨(e6PosIdx ht k).1, (e6PosIdx ht k).2⟩ : Fin 72) = e6PosVec k := by
  ext i
  have hc := congrFun (coroot_e6PosIdx ht k) ⟨i.1, i.2⟩
  rw [e6_coroot_eq ht] at hc
  exact hc

private theorem e6PosVec_injective : Function.Injective e6PosVec := by
  decide

private theorem e6PosVec_ne_neg (i j : Fin 36) : e6PosVec i ≠ -e6PosVec j := by
  revert i j; decide

/-- Explicit bijection `Fin 36 ⊕ Fin 36 ≃ Fin 72` identifying all 72 roots of `E₆` with
`±e6PosVec k`. -/
noncomputable def e6RootEquiv (ht : DynkinType.E6.Valid) :
    Fin 36 ⊕ Fin 36 ≃ Fin DynkinType.E6.numRoots := by
  let f : Fin 36 ⊕ Fin 36 → Fin DynkinType.E6.numRoots
    | .inl k => e6PosIdx ht k
    | .inr k => (DynkinType.E6.simplyConnectedRootDatum ht).reflectionPerm
        (e6PosIdx ht k) (e6PosIdx ht k)
  have hcor_neg : ∀ k : Fin 36,
      (DynkinType.E6.simplyConnectedRootDatum ht).coroot (f (.inr k)) =
        fun i : Fin DynkinType.E6.rank ↦ -e6PosVec k ⟨i.1, i.2⟩ := fun k ↦ by
    dsimp only [f]
    rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self, coroot_e6PosIdx]
    rfl
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hc := congrArg (DynkinType.E6.simplyConnectedRootDatum ht).coroot hxy
    rcases x with i | i <;> rcases y with j | j
    · simp only [f, coroot_e6PosIdx] at hc
      exact congrArg Sum.inl (e6PosVec_injective (funext fun r ↦ congrFun hc ⟨r.1, r.2⟩))
    · rw [hcor_neg] at hc
      simp only [f, coroot_e6PosIdx] at hc
      exact (e6PosVec_ne_neg i j (funext fun r ↦ congrFun hc ⟨r.1, r.2⟩)).elim
    · rw [hcor_neg] at hc
      simp only [f, coroot_e6PosIdx] at hc
      exact (e6PosVec_ne_neg j i (funext fun r ↦ (congrFun hc ⟨r.1, r.2⟩).symm)).elim
    · rw [hcor_neg, hcor_neg] at hc
      exact congrArg Sum.inr
        (e6PosVec_injective (funext fun r ↦ neg_inj.mp (congrFun hc ⟨r.1, r.2⟩)))
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by decide⟩
  exact Equiv.ofBijective f hbij

/-- The coroot of the positive branch `e6RootEquiv ht (.inl k)` equals `e6PosVec k`. -/
theorem coroot_e6RootEquiv_inl (ht : DynkinType.E6.Valid) (k : Fin 36) :
    (DynkinType.E6.simplyConnectedRootDatum ht).coroot (e6RootEquiv ht (.inl k)) =
      fun i : Fin DynkinType.E6.rank ↦ e6PosVec k ⟨i.1, i.2⟩ :=
  coroot_e6PosIdx ht k

/-- The coroot of the negative branch `e6RootEquiv ht (.inr k)` equals `-e6PosVec k`. -/
theorem coroot_e6RootEquiv_inr (ht : DynkinType.E6.Valid) (k : Fin 36) :
    (DynkinType.E6.simplyConnectedRootDatum ht).coroot (e6RootEquiv ht (.inr k)) =
      fun i : Fin DynkinType.E6.rank ↦ -e6PosVec k ⟨i.1, i.2⟩ := by
  change (DynkinType.E6.simplyConnectedRootDatum ht).coroot
      ((DynkinType.E6.simplyConnectedRootDatum ht).reflectionPerm
        (e6PosIdx ht k) (e6PosIdx ht k)) = _
  rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self, coroot_e6PosIdx]
  rfl

/-- For `E₆`, every root is the linear combination of simple roots with coefficients given by its
coroot coordinates. -/
theorem root_E6_eq_sum_simple (ht : DynkinType.E6.Valid) (γ : Fin DynkinType.E6.numRoots) :
    (DynkinType.E6.rationalRootSystem ht).root γ =
      ∑ i : Fin DynkinType.E6.rank,
        (((DynkinType.E6.simplyConnectedRootDatum ht).coroot γ i : ℤ) : ℚ) •
          (DynkinType.E6.rationalRootSystem ht).root (DynkinType.E6.simpleIndex ht i) := by
  ext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, root_rationalRootSystem]
  have hsi : ∀ i : Fin DynkinType.E6.rank,
      (DynkinType.E6.simplyConnectedRootDatum ht).root (DynkinType.E6.simpleIndex ht i) k =
        CartanMatrix.E 6 ⟨i.1, i.2⟩ ⟨k.1, k.2⟩ := fun i ↦ by
    have h := congrFun (DynkinType.E6.root_simpleIndex ht i) k
    exact h.trans (by rw [cartanMatrix_E6]; rfl)
  have hsymm : ∀ i : Fin 6, CartanMatrix.E 6 ⟨k.1, k.2⟩ i = CartanMatrix.E 6 i ⟨k.1, k.2⟩ :=
    fun i ↦ (CartanMatrix.E_isSymm 6).apply i ⟨k.1, k.2⟩
  have hroot : (DynkinType.E6.simplyConnectedRootDatum ht).root γ k =
      ∑ i : Fin DynkinType.E6.rank,
        (DynkinType.E6.simplyConnectedRootDatum ht).coroot γ i *
          CartanMatrix.E 6 ⟨i.1, i.2⟩ ⟨k.1, k.2⟩ := by
    rw [e6_root_eq ht γ k, e6Root_eq_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e6_coroot_eq ht γ i, hsymm ⟨i.1, i.2⟩, mul_comm]
  rw [hroot, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsi i, Int.cast_mul]

/-- In `E₆`, `parabolicHeight ({node}ᶜ)` of any root equals its `node`-th coroot coordinate. -/
theorem parabolicHeight_E6_compl_singleton (ht : DynkinType.E6.Valid)
    (node : Fin DynkinType.E6.rank) (γ : Fin DynkinType.E6.numRoots) :
    DynkinType.E6.parabolicHeight ht ({node}ᶜ) ((DynkinType.E6.rationalRootSystem ht).root γ) =
      (((DynkinType.E6.simplyConnectedRootDatum ht).coroot γ node : ℤ) : ℚ) := by
  rw [root_E6_eq_sum_simple ht γ, map_sum, Finset.sum_eq_single node]
  · rw [map_smul, smul_eq_mul,
      DynkinType.E6.parabolicHeight_root_simpleIndex_of_notMem ht
        (Set.notMem_compl_iff.mpr (Set.mem_singleton node)), mul_one]
  · intro i _ hne
    rw [map_smul, smul_eq_mul,
      DynkinType.E6.parabolicHeight_root_simpleIndex_of_mem ht (Set.mem_compl hne), mul_zero]
  · intro h; exact (h (Finset.mem_univ node)).elim

/-- Every root index `e6PosIdx ht k` is positive with respect to
`DynkinType.E6.rationalBase ht`. -/
theorem isPos_e6PosIdx (ht : DynkinType.E6.Valid) (k : Fin 36) :
    (DynkinType.E6.rationalBase ht).IsPos (e6PosIdx ht k) := by
  have hsum_pos : (0 : ℤ) < ∑ i : Fin 6, e6PosVec k i := by revert k; decide
  have hh : DynkinType.E6.parabolicHeight ht ∅
      ((DynkinType.E6.rationalRootSystem ht).root (e6PosIdx ht k)) =
      ((∑ i : Fin 6, e6PosVec k i : ℤ) : ℚ) := by
    rw [root_E6_eq_sum_simple ht (e6PosIdx ht k), map_sum, Int.cast_sum]
    change ∑ i : Fin DynkinType.E6.rank,
        (DynkinType.E6.parabolicHeight ht ∅)
          (((DynkinType.E6.simplyConnectedRootDatum ht).coroot (e6PosIdx ht k) i : ℚ) •
            (DynkinType.E6.rationalRootSystem ht).root (DynkinType.E6.simpleIndex ht i)) =
      ∑ i : Fin DynkinType.E6.rank, (e6PosVec k ⟨i.1, i.2⟩ : ℚ)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul,
      DynkinType.E6.parabolicHeight_root_simpleIndex_of_notMem ht (Set.notMem_empty i),
      mul_one, coroot_e6PosIdx]
  rw [DynkinType.E6.parabolicHeight_empty_root ht (e6PosIdx ht k)] at hh
  rw [RootPairing.Base.isPos_iff]
  have hq : (0 : ℚ) < ((DynkinType.E6.rationalBase ht).height (e6PosIdx ht k) : ℚ) := by
    rw [hh]; exact_mod_cast hsum_pos
  exact_mod_cast hq

private def e6PeelS : List (Fin 36) := [0, 30]

private def e6PeelSteps : List (Fin 36 × Fin 36 × Fin 36) :=
  [(2, 0, 10), (5, 30, 32), (6, 30, 33), (8, 0, 15), (11, 30, 34), (12, 0, 19),
   (14, 0, 20), (16, 0, 23), (17, 30, 35), (18, 0, 24), (21, 0, 26), (22, 0, 27),
   (25, 0, 29), (28, 0, 31)]

/-- Over any field `K` of characteristic `0` (not necessarily algebraically closed), Bourbaki
node `1` (`{⟨0, _⟩}ᶜ`) of type `E₆` is Lie-spherical for the symmetric double flag. -/
theorem isLieSphericalDoubleFlag_E6_compl_zero (ht : DynkinType.E6.Valid)
    (K : Type u) [Field K] [CharZero K] :
    DynkinType.E6.IsLieSphericalDoubleFlag ht K
      ({(⟨0, by decide⟩ : Fin DynkinType.E6.rank)}ᶜ) := by
  let node : Fin DynkinType.E6.rank := ⟨0, by decide⟩
  let J : Set (Fin DynkinType.E6.rank) := {node}ᶜ
  have hvec_bound : ∀ k : Fin 36, e6PosVec k 0 = 0 ∨ e6PosVec k 0 = 1 := by decide
  have hcomin : ∀ γ : Fin DynkinType.E6.numRoots,
      DynkinType.E6.parabolicHeight ht J ((DynkinType.E6.rationalRootSystem ht).root γ) = -1 ∨
      DynkinType.E6.parabolicHeight ht J ((DynkinType.E6.rationalRootSystem ht).root γ) = 0 ∨
      DynkinType.E6.parabolicHeight ht J ((DynkinType.E6.rationalRootSystem ht).root γ) = 1 := by
    intro γ
    obtain ⟨x, rfl⟩ := (e6RootEquiv ht).surjective γ
    rw [parabolicHeight_E6_compl_singleton]
    rcases x with k | k
    · rw [coroot_e6RootEquiv_inl]
      rcases hvec_bound k with h | h <;> simp [node, h]
    · rw [coroot_e6RootEquiv_inr]
      rcases hvec_bound k with h | h <;> simp [node, h]
  refine DynkinType.E6.isLieSphericalDoubleFlag_of_cominuscule_peel ht K J hcomin
    (e6PeelS.map (e6PosIdx ht)) ?_ ?_ ?_
  · intro α hα
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
    rw [parabolicHeight_E6_compl_singleton, coroot_e6PosIdx]
    have h1 : e6PosVec a 0 = 1 := by
      simp only [e6PeelS, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide
    simp [node, h1]
  · intro f hcart α hα
    have h1 := hcart ⟨1, by decide⟩
    have h0 := hcart ⟨0, by decide⟩
    simp only [e6PeelS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      coroot_e6PosIdx] at h0 h1
    have hv00 : e6PosVec 0 0 = 1 := by decide
    have hv01 : e6PosVec 0 1 = 0 := by decide
    have hv300 : e6PosVec 30 0 = 1 := by decide
    have hv301 : e6PosVec 30 1 = 1 := by decide
    change ((e6PosVec 0 1 : ℤ) : K) * f (e6PosIdx ht 0) +
      ((e6PosVec 30 1 : ℤ) : K) * f (e6PosIdx ht 30) = 0 at h1
    change ((e6PosVec 0 0 : ℤ) : K) * f (e6PosIdx ht 0) +
      ((e6PosVec 30 0 : ℤ) : K) * f (e6PosIdx ht 30) = 0 at h0
    rw [hv01, hv301] at h1
    rw [hv00, hv300] at h0
    simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add] at h0 h1
    rw [h1, add_zero] at h0
    simp only [e6PeelS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hα
    rcases hα with rfl | rfl
    · exact h0
    · exact h1
  · intro f _ hfS heq
    let vec : Fin 36 → (Fin DynkinType.E6.rank → ℤ) := fun k i ↦ e6PosVec k ⟨i.1, i.2⟩
    have hcheck_e6 : checkPeelData vec node e6PeelS e6PeelSteps = true := by decide
    refine DynkinType.E6.peel_of_checkPeelData ht K J node (e6PosIdx ht) vec
      (fun x y hxy ↦ e6PosVec_injective (funext fun r ↦ by
        have h := congrFun (congrArg (DynkinType.E6.simplyConnectedRootDatum ht).coroot hxy)
          ⟨r.1, r.2⟩
        simpa only [coroot_e6PosIdx] using h))
      (isPos_e6PosIdx ht)
      (fun i ↦ by rw [parabolicHeight_E6_compl_singleton, coroot_e6PosIdx])
      (fun β hβ ↦ ?_) (fun a b c ↦ ?_) e6PeelS (by decide) (by decide)
      e6PeelSteps hcheck_e6 f (fun a ha ↦ hfS _ (List.mem_map_of_mem ha)) heq
    · obtain ⟨x, rfl⟩ := (e6RootEquiv ht).surjective β
      rcases x with k | k
      · exact ⟨k, rfl⟩
      · exfalso
        rw [parabolicHeight_E6_compl_singleton, coroot_e6RootEquiv_inr] at hβ
        rcases hvec_bound k with h | h <;> norm_num [node, h] at hβ
    · have hmul : ∀ i : Fin 36,
          (DynkinType.E6.simplyConnectedRootDatum ht).root (e6PosIdx ht i) =
            fun r : Fin DynkinType.E6.rank ↦
              (CartanMatrix.E 6 *ᵥ e6PosVec i) ⟨r.1, r.2⟩ := fun i ↦ by
        ext r
        have hcor : e6Coroot (⟨(e6PosIdx ht i).1, (e6PosIdx ht i).2⟩ : Fin 72) = e6PosVec i := by
          ext j
          have hc := congrFun (coroot_e6PosIdx ht i) ⟨j.1, j.2⟩
          rw [e6_coroot_eq ht] at hc
          exact hc
        rw [e6_root_eq ht, e6Root_eq_mulVec, hcor]
      rw [hmul a, hmul b, hmul c]
      constructor
      · intro h
        have h' : CartanMatrix.E 6 *ᵥ e6PosVec c =
            CartanMatrix.E 6 *ᵥ (e6PosVec a + e6PosVec b) := by
          rw [Matrix.mulVec_add]
          ext r
          exact congrFun h ⟨r.1, r.2⟩
        have hEq := Matrix.mulVec_injective_of_det_ne_zero
          (by rw [CartanMatrix.E₆_det]; norm_num) h'
        ext r
        exact congrFun hEq ⟨r.1, r.2⟩
      · intro h
        ext r
        have hEq : e6PosVec c = e6PosVec a + e6PosVec b :=
          funext fun j ↦ congrFun h ⟨j.1, j.2⟩
        rw [hEq, Matrix.mulVec_add]
        rfl

/-- Over any field `K` of characteristic `0` (not necessarily algebraically closed), Bourbaki
node `6` (`{⟨5, _⟩}ᶜ`) of type `E₆` is Lie-spherical for the symmetric double flag, deduced from
node `1` via the diagram automorphism `graphPermE6`. -/
theorem isLieSphericalDoubleFlag_E6_compl_five (ht : DynkinType.E6.Valid)
    (K : Type u) [Field K] [CharZero K] :
    DynkinType.E6.IsLieSphericalDoubleFlag ht K
      ({(⟨5, by decide⟩ : Fin DynkinType.E6.rank)}ᶜ) := by
  let g : Equiv.Perm (Fin DynkinType.E6.rank) := graphPermE6
  have hmem : g ∈ DynkinType.E6.diagramSymmetry :=
    mem_diagramSymmetry_iff.mpr cartanMatrix_E6_graphPermE6
  have hg0 : g ⟨0, by decide⟩ = ⟨5, by decide⟩ := graphPermE6_apply_zero
  have hgsq : ∀ x : Fin DynkinType.E6.rank, g (g x) = x := fun x ↦ by
    let x' : Fin 6 := ⟨x.1, x.2⟩
    have h : (graphPermE6 * graphPermE6) x' = (1 : Equiv.Perm (Fin 6)) x' :=
      congrArg (fun p : Equiv.Perm (Fin 6) ↦ p x') graphPermE6_sq
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h
    exact h
  have himg : g '' ({(⟨0, by decide⟩ : Fin DynkinType.E6.rank)}ᶜ) =
      {(⟨5, by decide⟩ : Fin DynkinType.E6.rank)}ᶜ := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ h
      exact hy (g.injective (h.trans hg0.symm))
    · intro hx
      refine ⟨g x, fun h ↦ hx ?_, hgsq x⟩
      have h5 := congrArg g h
      rw [hgsq x, hg0] at h5
      exact h5
  rw [← himg]
  exact (DynkinType.E6.isLieSphericalDoubleFlag_diagramSymmetry_iff ht K hmem _).mp
    (isLieSphericalDoubleFlag_E6_compl_zero ht K)

end ExceptionalE6

section ExceptionalE7

private theorem e7_root_eq (ht : DynkinType.E7.Valid) (γ : Fin DynkinType.E7.numRoots)
    (k : Fin DynkinType.E7.rank) :
    (DynkinType.E7.simplyConnectedRootDatum ht).root γ k =
      e7Root (⟨γ.1, γ.2⟩ : Fin 126) (⟨k.1, k.2⟩ : Fin 7) := by
  rw [simplyConnectedRootDatum_E7 ht, e7SimplyConnectedRootDatum_root]; rfl

private theorem e7_coroot_eq (ht : DynkinType.E7.Valid) (γ : Fin DynkinType.E7.numRoots)
    (k : Fin DynkinType.E7.rank) :
    (DynkinType.E7.simplyConnectedRootDatum ht).coroot γ k =
      e7Coroot (⟨γ.1, γ.2⟩ : Fin 126) (⟨k.1, k.2⟩ : Fin 7) := by
  rw [simplyConnectedRootDatum_E7 ht, e7SimplyConnectedRootDatum_coroot]; rfl

/-- For `E₇`, every root is the linear combination of simple roots with coefficients given by its
coroot coordinates. -/
theorem root_E7_eq_sum_simple (ht : DynkinType.E7.Valid) (γ : Fin DynkinType.E7.numRoots) :
    (DynkinType.E7.rationalRootSystem ht).root γ =
      ∑ i : Fin DynkinType.E7.rank,
        (((DynkinType.E7.simplyConnectedRootDatum ht).coroot γ i : ℤ) : ℚ) •
          (DynkinType.E7.rationalRootSystem ht).root (DynkinType.E7.simpleIndex ht i) := by
  ext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, root_rationalRootSystem]
  have hsi : ∀ i : Fin DynkinType.E7.rank,
      (DynkinType.E7.simplyConnectedRootDatum ht).root (DynkinType.E7.simpleIndex ht i) k =
        CartanMatrix.E 7 ⟨i.1, i.2⟩ ⟨k.1, k.2⟩ := fun i ↦ by
    have h := congrFun (DynkinType.E7.root_simpleIndex ht i) k
    exact h.trans (by rw [cartanMatrix_E7]; rfl)
  have hsymm : ∀ i : Fin 7, CartanMatrix.E 7 ⟨k.1, k.2⟩ i = CartanMatrix.E 7 i ⟨k.1, k.2⟩ :=
    fun i ↦ (CartanMatrix.E_isSymm 7).apply i ⟨k.1, k.2⟩
  have hroot : (DynkinType.E7.simplyConnectedRootDatum ht).root γ k =
      ∑ i : Fin DynkinType.E7.rank,
        (DynkinType.E7.simplyConnectedRootDatum ht).coroot γ i *
          CartanMatrix.E 7 ⟨i.1, i.2⟩ ⟨k.1, k.2⟩ := by
    rw [e7_root_eq ht γ k, e7Root_eq_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e7_coroot_eq ht γ i, hsymm ⟨i.1, i.2⟩, mul_comm]
  rw [hroot, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsi i, Int.cast_mul]

/-- In `E₇`, `parabolicHeight ({node}ᶜ)` of any root equals its `node`-th coroot coordinate. -/
theorem parabolicHeight_E7_compl_singleton (ht : DynkinType.E7.Valid)
    (node : Fin DynkinType.E7.rank) (γ : Fin DynkinType.E7.numRoots) :
    DynkinType.E7.parabolicHeight ht ({node}ᶜ) ((DynkinType.E7.rationalRootSystem ht).root γ) =
      (((DynkinType.E7.simplyConnectedRootDatum ht).coroot γ node : ℤ) : ℚ) := by
  rw [root_E7_eq_sum_simple ht γ, map_sum, Finset.sum_eq_single node]
  · rw [map_smul, smul_eq_mul,
      DynkinType.E7.parabolicHeight_root_simpleIndex_of_notMem ht
        (Set.notMem_compl_iff.mpr (Set.mem_singleton node)), mul_one]
  · intro i _ hne
    rw [map_smul, smul_eq_mul,
      DynkinType.E7.parabolicHeight_root_simpleIndex_of_mem ht (Set.mem_compl hne), mul_zero]
  · intro h; exact (h (Finset.mem_univ node)).elim

/-- Embedding of the 63 positive root indices into `Fin DynkinType.E7.numRoots`. -/
@[expose] def e7PosIdx (k : Fin 63) : Fin DynkinType.E7.numRoots :=
  ⟨k.1, by have hk := k.2; change k.1 < 126; omega⟩

/-- The underlying natural-number value of `e7PosIdx k` is `k.1`. -/
@[simp] theorem e7PosIdx_val (k : Fin 63) : (e7PosIdx k).1 = k.1 := rfl

/-- The coroot coordinates of `e7PosIdx k` in the simply-connected `E₇` root datum equal
`e7PositiveCoroot k`. -/
theorem coroot_e7PosIdx (ht : DynkinType.E7.Valid) (k : Fin 63) :
    (DynkinType.E7.simplyConnectedRootDatum ht).coroot (e7PosIdx k) =
      fun i : Fin DynkinType.E7.rank ↦ e7PositiveCoroot k ⟨i.1, i.2⟩ := by
  ext i
  rw [e7_coroot_eq ht, e7Coroot_apply]
  simp only [e7PosIdx, k.2, ↓reduceDIte, Fin.eta]

/-- Every root index `e7PosIdx k` is positive with respect to `DynkinType.E7.rationalBase ht`. -/
theorem isPos_e7PosIdx (ht : DynkinType.E7.Valid) (k : Fin 63) :
    (DynkinType.E7.rationalBase ht).IsPos (e7PosIdx k) := by
  have hsum_pos : (0 : ℤ) < ∑ i : Fin 7, e7PositiveCoroot k i := by revert k; decide
  have hh : DynkinType.E7.parabolicHeight ht ∅
      ((DynkinType.E7.rationalRootSystem ht).root (e7PosIdx k)) =
      ((∑ i : Fin 7, e7PositiveCoroot k i : ℤ) : ℚ) := by
    rw [root_E7_eq_sum_simple ht (e7PosIdx k), map_sum, Int.cast_sum]
    change ∑ i : Fin DynkinType.E7.rank,
        (DynkinType.E7.parabolicHeight ht ∅)
          (((DynkinType.E7.simplyConnectedRootDatum ht).coroot (e7PosIdx k) i : ℚ) •
            (DynkinType.E7.rationalRootSystem ht).root (DynkinType.E7.simpleIndex ht i)) =
      ∑ i : Fin DynkinType.E7.rank, (e7PositiveCoroot k ⟨i.1, i.2⟩ : ℚ)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul,
      DynkinType.E7.parabolicHeight_root_simpleIndex_of_notMem ht (Set.notMem_empty i),
      mul_one, coroot_e7PosIdx]
  rw [DynkinType.E7.parabolicHeight_empty_root ht (e7PosIdx k)] at hh
  rw [RootPairing.Base.isPos_iff]
  have hq : (0 : ℚ) < ((DynkinType.E7.rationalBase ht).height (e7PosIdx k) : ℚ) := by
    rw [hh]; exact_mod_cast hsum_pos
  exact_mod_cast hq

private def e7PeelS : List (Fin 63) := [6, 45, 62]

private def e7PeelSteps : List (Fin 63 × Fin 63 × Fin 63) :=
  [(0, 45, 49), (5, 6, 7), (8, 6, 13), (12, 45, 52), (14, 6, 19), (18, 45, 55),
   (20, 6, 25), (21, 6, 26), (23, 45, 57), (24, 45, 58), (27, 6, 31), (29, 6, 33),
   (30, 45, 59), (32, 6, 36), (34, 6, 38), (35, 45, 60), (37, 6, 41), (39, 6, 42),
   (40, 45, 61), (43, 6, 46), (44, 6, 47), (48, 6, 50), (51, 6, 53), (54, 6, 56)]

/-- Over any field `K` of characteristic `0` (not necessarily algebraically closed), Bourbaki
node `7` (`{⟨6, _⟩}ᶜ`) of type `E₇` is Lie-spherical for the symmetric double flag. -/
theorem isLieSphericalDoubleFlag_E7_compl_six (ht : DynkinType.E7.Valid)
    (K : Type u) [Field K] [CharZero K] :
    DynkinType.E7.IsLieSphericalDoubleFlag ht K
      ({(⟨6, by decide⟩ : Fin DynkinType.E7.rank)}ᶜ) := by
  let node : Fin DynkinType.E7.rank := ⟨6, by decide⟩
  let J : Set (Fin DynkinType.E7.rank) := {node}ᶜ
  have hvec_bound : ∀ k : Fin 63,
      e7PositiveCoroot k 6 = 0 ∨ e7PositiveCoroot k 6 = 1 := by decide
  have hcor_apply : ∀ γ : Fin DynkinType.E7.numRoots,
      (DynkinType.E7.simplyConnectedRootDatum ht).coroot γ node =
        e7Coroot (⟨γ.1, γ.2⟩ : Fin 126) 6 := fun γ ↦ e7_coroot_eq ht γ node
  have hcomin : ∀ γ : Fin DynkinType.E7.numRoots,
      DynkinType.E7.parabolicHeight ht J ((DynkinType.E7.rationalRootSystem ht).root γ) = -1 ∨
      DynkinType.E7.parabolicHeight ht J ((DynkinType.E7.rationalRootSystem ht).root γ) = 0 ∨
      DynkinType.E7.parabolicHeight ht J ((DynkinType.E7.rationalRootSystem ht).root γ) = 1 := by
    intro γ
    rw [parabolicHeight_E7_compl_singleton, hcor_apply, e7Coroot_apply]
    by_cases hγ : (γ : ℕ) < 63
    · rw [dite_eq_left hγ]
      rcases hvec_bound ⟨γ, hγ⟩ with h | h <;> simp [h]
    · rw [dite_eq_right hγ, Pi.neg_apply]
      have hγlt : (γ : ℕ) < 126 := γ.2
      rcases hvec_bound ⟨(γ : ℕ) - 63, by omega⟩ with
        h | h <;> simp [h]
  refine DynkinType.E7.isLieSphericalDoubleFlag_of_cominuscule_peel ht K J hcomin
    (e7PeelS.map e7PosIdx) ?_ ?_ ?_
  · intro α hα
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
    rw [parabolicHeight_E7_compl_singleton, coroot_e7PosIdx]
    have h1 : e7PositiveCoroot a 6 = 1 := by
      simp only [e7PeelS, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> decide
    simp [node, h1]
  · intro f hcart α hα
    have h0 := hcart ⟨0, by decide⟩
    have h1 := hcart ⟨1, by decide⟩
    have h6 := hcart ⟨6, by decide⟩
    simp only [e7PeelS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      coroot_e7PosIdx] at h0 h1 h6
    have hv60 : e7PositiveCoroot 6 0 = 0 := by decide
    have hv61 : e7PositiveCoroot 6 1 = 0 := by decide
    have hv66 : e7PositiveCoroot 6 6 = 1 := by decide
    have hv450 : e7PositiveCoroot 45 0 = 0 := by decide
    have hv451 : e7PositiveCoroot 45 1 = 1 := by decide
    have hv456 : e7PositiveCoroot 45 6 = 1 := by decide
    have hv620 : e7PositiveCoroot 62 0 = 2 := by decide
    have hv621 : e7PositiveCoroot 62 1 = 2 := by decide
    have hv626 : e7PositiveCoroot 62 6 = 1 := by decide
    change ((e7PositiveCoroot 6 0 : ℤ) : K) * f (e7PosIdx 6) +
      (((e7PositiveCoroot 45 0 : ℤ) : K) * f (e7PosIdx 45) +
        ((e7PositiveCoroot 62 0 : ℤ) : K) * f (e7PosIdx 62)) = 0 at h0
    change ((e7PositiveCoroot 6 1 : ℤ) : K) * f (e7PosIdx 6) +
      (((e7PositiveCoroot 45 1 : ℤ) : K) * f (e7PosIdx 45) +
        ((e7PositiveCoroot 62 1 : ℤ) : K) * f (e7PosIdx 62)) = 0 at h1
    change ((e7PositiveCoroot 6 6 : ℤ) : K) * f (e7PosIdx 6) +
      (((e7PositiveCoroot 45 6 : ℤ) : K) * f (e7PosIdx 45) +
        ((e7PositiveCoroot 62 6 : ℤ) : K) * f (e7PosIdx 62)) = 0 at h6
    rw [hv60, hv450, hv620] at h0
    rw [hv61, hv451, hv621] at h1
    rw [hv66, hv456, hv626] at h6
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_mul, one_mul, zero_add] at h0 h1 h6
    have hf62 : f (e7PosIdx 62) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by norm_num)
    rw [hf62, mul_zero, add_zero] at h1
    rw [h1, hf62, add_zero, add_zero] at h6
    simp only [e7PeelS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hα
    rcases hα with rfl | rfl | rfl
    · exact h6
    · exact h1
    · exact hf62
  · intro f _ hfS heq
    let vec : Fin 63 → (Fin DynkinType.E7.rank → ℤ) :=
      fun k i ↦ e7PositiveCoroot k ⟨i.1, i.2⟩
    have hcheck_e7 : checkPeelData vec node e7PeelS e7PeelSteps = true := by decide
    refine DynkinType.E7.peel_of_checkPeelData ht K J node e7PosIdx vec
      (fun x y hxy ↦ Fin.ext (congrArg (fun z : Fin DynkinType.E7.numRoots ↦ z.1) hxy))
      (isPos_e7PosIdx ht)
      (fun i ↦ by rw [parabolicHeight_E7_compl_singleton, coroot_e7PosIdx])
      (fun β hβ ↦ ?_) (fun a b c ↦ ?_) e7PeelS (by decide) (by decide)
      e7PeelSteps hcheck_e7 f (fun a ha ↦ hfS _ (List.mem_map_of_mem ha)) heq
    · rw [parabolicHeight_E7_compl_singleton, hcor_apply, e7Coroot_apply] at hβ
      by_cases hlt : (β : ℕ) < 63
      · exact ⟨⟨β, hlt⟩, Fin.ext rfl⟩
      · exfalso
        rw [dite_eq_right hlt, Pi.neg_apply] at hβ
        have hβlt : (β : ℕ) < 126 := β.2
        rcases hvec_bound ⟨(β : ℕ) - 63, by omega⟩ with
          h | h <;> norm_num [h] at hβ
    · have hmul : ∀ i : Fin 63,
          (DynkinType.E7.simplyConnectedRootDatum ht).root (e7PosIdx i) =
            fun r : Fin DynkinType.E7.rank ↦
              (CartanMatrix.E 7 *ᵥ e7PositiveCoroot i) ⟨r.1, r.2⟩ := fun i ↦ by
        ext r
        have hcor : e7Coroot (⟨(e7PosIdx i).1, (e7PosIdx i).2⟩ : Fin 126) =
            e7PositiveCoroot i := by
          ext j
          have hc := congrFun (coroot_e7PosIdx ht i) ⟨j.1, j.2⟩
          rw [e7_coroot_eq ht] at hc
          exact hc
        rw [e7_root_eq ht, e7Root_eq_mulVec, hcor]
      rw [hmul a, hmul b, hmul c]
      constructor
      · intro h
        have h' : CartanMatrix.E 7 *ᵥ e7PositiveCoroot c =
            CartanMatrix.E 7 *ᵥ (e7PositiveCoroot a + e7PositiveCoroot b) := by
          rw [Matrix.mulVec_add]
          ext r
          exact congrFun h ⟨r.1, r.2⟩
        have hEq := Matrix.mulVec_injective_of_det_ne_zero
          (by rw [CartanMatrix.E₇_det]; norm_num) h'
        ext r
        exact congrFun hEq ⟨r.1, r.2⟩
      · intro h
        ext r
        have hEq : e7PositiveCoroot c = e7PositiveCoroot a + e7PositiveCoroot b :=
          funext fun j ↦ congrFun h ⟨j.1, j.2⟩
        rw [hEq, Matrix.mulVec_add]
        rfl

end ExceptionalE7

end TauCeti.DynkinType
