/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.RootSystem.NonReduced
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Thickness Weights and Multiplicative Characters on Euclidean Root Pairings

This file develops thickness-weighted root vectors `η`, multiplicative characters `χ₀`,
Weyl-invariant thickness parameters `τ`, Poincaré sums `U(q⁻¹)`, and affine-building shell
cardinalities `N_λ` for finite crystallographic (possibly non-reduced) Euclidean root pairings
`P : RootPairing ι ℝ E E` equipped with a base `b : P.indivisiblePairing.Base`.

## Main declarations (`RootPairing`)

* `simpleRootsFinset`, `posRootsInd`, `posRootsAll`, `posCorootCone`, `dominantCoweightLE`,
  `fundamentalSector`, `dominantCoweightCone`, `saturationSet`, `stronglyDominates`,
  `fundamentalCoweightBasis`, `IsEuclideanPairing`: positive roots, coweight cones, dominance
  orders, dual fundamental coweight basis in `E`, and Euclidean metric pairings.
* `doubleThickness`, `effThickness`, `IsThicknessParam`, `IsThickParam`: double-root factor
  `τ_{2α}`, effective thickness `τ_α τ_{2α}^2`, and Weyl-invariant building thickness predicates.
* `thicknessWeight`, `thicknessWeight_eq_indivisible_sum`,
  `inner_root_le_four_mul_inner_thicknessWeight`, `longestWeylElement`,
  `longestElement_smul_thicknessWeight`, `inner_thicknessWeight_simpleRoot`,
  `thicknessWeight_mem_fundamentalSector`, `inner_thicknessWeight_pos_of_mem_posRootsAll`,
  `inner_thicknessWeight_pos_of_mem_fundamentalSector`, `weyl_smul_thicknessWeight`,
  `inner_opposition_thicknessWeight`: properties and Weyl shifts of `η`.
* `thicknessChar`, `thicknessChar_eq_prod_rpow`,
  `thicknessChar_ge_one_of_mem_fundamentalSector`, `poincareSum`, `weylStabilizer`, `shellCard`,
  `thicknessChar_le_shellCard_and_le_poincareSum`: multiplicative character `χ₀`, Poincaré sums
  `U(q⁻¹)`, Weyl stabilizers `W_λ`, and shell cardinalities `N_λ`.
* `euclideanA1Pairing`, `euclideanA2Pairing`,
  `exists_isThickParam_and_not_isThicknessParam_euclideanA1`,
  `exists_counterexample_inv_weyl_smul_thicknessWeight_euclideanA2`: domain-authentic Euclidean
  `A₁` and `A₂` witnesses and explicit counterexample to the un-repaired `w⁻¹` inversion set.
-/

public section
open Function Set Submodule Real
open scoped InnerProductSpace Pointwise
namespace RootPairing
/-! ### 1. Positive Roots, Indivisible Positive Roots, and Coweight Cones -/
section SimpleRoots
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.indivisiblePairing.Base)
/-- The `Finset` of simple root indices of `b : P.indivisiblePairing.Base`, coerced into `ι`. -/
def simpleRootsFinset : Finset ι := b.support.map (Embedding.subtype _)
lemma simpleRootsFinset_def : P.simpleRootsFinset b = b.support.map (Embedding.subtype _) := by
  rw [simpleRootsFinset]
@[simp, grind =] lemma mem_simpleRootsFinset {i : ι} :
    i ∈ P.simpleRootsFinset b ↔ ∃ hi : i ∈ P.indivisibleRoots, ⟨i, hi⟩ ∈ b.support := by
  rw [simpleRootsFinset_def, Finset.mem_map]
  exact ⟨by rintro ⟨⟨a, ha⟩, hmem, rfl⟩; exact ⟨ha, hmem⟩,
    fun ⟨hi, hmem⟩ ↦ ⟨⟨i, hi⟩, hmem, rfl⟩⟩
end SimpleRoots
section PosRoots
variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Finite ι] (P : RootPairing ι R M N) (b : P.indivisiblePairing.Base)
/-- The `Finset` of indivisible positive root indices `Φ^{++}` of `P` relative to `b`, coerced into
`ι`. -/
noncomputable def posRootsInd : Finset ι :=
  (TauCeti.posRootsFinset P.indivisiblePairing b).map (Embedding.subtype _)
lemma posRootsInd_def : P.posRootsInd b =
    (TauCeti.posRootsFinset P.indivisiblePairing b).map (Embedding.subtype _) := by rw [posRootsInd]
@[simp, grind =] lemma mem_posRootsInd {i : ι} :
    i ∈ P.posRootsInd b ↔ ∃ hi : i ∈ P.indivisibleRoots, b.IsPos ⟨i, hi⟩ := by
  rw [posRootsInd_def, Finset.mem_map]
  exact ⟨by rintro ⟨⟨a, ha⟩, hmem, rfl⟩
            exact ⟨ha, (TauCeti.mem_posRoots P.indivisiblePairing b _).mp
              ((TauCeti.mem_posRootsFinset P.indivisiblePairing b _).mp hmem)⟩,
    fun ⟨hi, hpos⟩ ↦ ⟨⟨i, hi⟩, (TauCeti.mem_posRootsFinset P.indivisiblePairing b _).mpr
      ((TauCeti.mem_posRoots P.indivisiblePairing b _).mpr hpos), rfl⟩⟩
lemma simpleRootsFinset_subset_posRootsInd : P.simpleRootsFinset b ⊆ P.posRootsInd b := by
  intro i hi; obtain ⟨hmem, hsupp⟩ := (P.mem_simpleRootsFinset b).mp hi
  exact (P.mem_posRootsInd b).mpr ⟨hmem, b.isPos_of_mem_support hsupp⟩
/-- The `Finset` of all positive root indices `Φ^+` of `P` relative to `b`, consisting of all
`i : ι` equal to `P.root j` or `(2 : R) • P.root j` for some `j ∈ P.posRootsInd b`. -/
noncomputable def posRootsAll : Finset ι :=
  (Set.toFinite {i : ι | ∃ j ∈ P.posRootsInd b,
    P.root i = P.root j ∨ P.root i = (2 : R) • P.root j}).toFinset
lemma posRootsAll_def : P.posRootsAll b = (Set.toFinite {i : ι | ∃ j ∈ P.posRootsInd b,
    P.root i = P.root j ∨ P.root i = (2 : R) • P.root j}).toFinset := by rw [posRootsAll]
@[simp, grind =] lemma mem_posRootsAll {i : ι} : i ∈ P.posRootsAll b ↔
    ∃ j ∈ P.posRootsInd b, P.root i = P.root j ∨ P.root i = (2 : R) • P.root j := by
  rw [posRootsAll_def, Set.Finite.mem_toFinset]; rfl
lemma posRootsInd_subset_posRootsAll : P.posRootsInd b ⊆ P.posRootsAll b :=
  fun i hi ↦ (P.mem_posRootsAll b).mpr ⟨i, hi, .inl rfl⟩
private lemma doubleRootsOfPosInd_disjoint :
    Disjoint (P.posRootsInd b)
      ((Set.toFinite {i : ι | ∃ j ∈ P.posRootsInd b, P.root i = (2 : R) • P.root j}).toFinset) := by
  classical
  rw [Finset.disjoint_left]; intro i hi hdbl; rw [Set.Finite.mem_toFinset] at hdbl
  obtain ⟨j, -, hij⟩ := hdbl; obtain ⟨hind, -⟩ := (P.mem_posRootsInd b).mp hi
  exact (P.isIndivisibleRoot_iff.mp (P.mem_indivisibleRoots.mp hind)) j hij
private lemma posRootsAll_eq_union [DecidableEq ι] : P.posRootsAll b =
    P.posRootsInd b ∪
      (Set.toFinite {i : ι | ∃ j ∈ P.posRootsInd b, P.root i = (2 : R) • P.root j}).toFinset := by
  ext i; rw [Finset.mem_union, P.mem_posRootsAll, Set.Finite.mem_toFinset]
  refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hij | hij
    · exact .inl (P.root.injective hij ▸ hj)
    · exact .inr ⟨j, hj, hij⟩
  · rcases h with hi | ⟨j, hj, hij⟩
    · exact ⟨i, hi, .inl rfl⟩
    · exact ⟨j, hj, .inr hij⟩
/-- For a reduced crystallographic pairing `P`, `P.posRootsAll b` equals `P.posRootsInd b`. -/
theorem posRootsAll_eq_posRootsInd_of_isReduced [IsDomain R] [P.IsCrystallographic] [P.IsReduced] :
    P.posRootsAll b = P.posRootsInd b := by
  ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ P.posRootsInd_subset_posRootsAll b hi⟩
  obtain ⟨j, hj, hij | hij⟩ := (P.mem_posRootsAll b).mp hi
  · exact P.root.injective hij ▸ hj
  · have huniv := P.isReduced_iff_indivisibleRoots_eq_univ.mp ‹_›
    have hind : P.IsIndivisibleRoot i := P.mem_indivisibleRoots.mp (huniv ▸ mem_univ i)
    exact absurd hij (P.isIndivisibleRoot_iff.mp hind j)
/-- The positive coroot cone `Q^+ = AddSubmonoid.closure {P.coroot i | i ∈ P.posRootsAll b}`. -/
noncomputable def posCorootCone : Set N :=
  (AddSubmonoid.closure (P.coroot '' (P.posRootsAll b : Set ι)) : Set N)
lemma posCorootCone_def : P.posCorootCone b =
    (AddSubmonoid.closure (P.coroot '' (P.posRootsAll b : Set ι)) : Set N) := by rw [posCorootCone]
@[simp, grind =] lemma mem_posCorootCone {x : N} :
    x ∈ P.posCorootCone b ↔ x ∈ AddSubmonoid.closure (P.coroot '' (P.posRootsAll b : Set ι)) := by
  rw [posCorootCone_def, SetLike.mem_coe]
/-- The dominance preorder `μ ≼ λ` on coweights: `λ - μ ∈ P.posCorootCone b`. -/
def dominantCoweightLE (mu lam : N) : Prop := lam - mu ∈ P.posCorootCone b
lemma dominantCoweightLE_def (mu lam : N) :
    P.dominantCoweightLE b mu lam ↔ lam - mu ∈ P.posCorootCone b := Iff.rfl
@[simp, grind =] lemma dominantCoweightLE_iff {mu lam : N} : P.dominantCoweightLE b mu lam ↔
    lam - mu ∈ AddSubmonoid.closure (P.coroot '' (P.posRootsAll b : Set ι)) := by
  rw [dominantCoweightLE_def, mem_posCorootCone]
lemma dominantCoweightLE_refl (lam : N) : P.dominantCoweightLE b lam lam := by
  rw [dominantCoweightLE_iff, sub_self]; exact zero_mem _
lemma dominantCoweightLE_trans {nu mu lam : N} (h1 : P.dominantCoweightLE b nu mu)
    (h2 : P.dominantCoweightLE b mu lam) : P.dominantCoweightLE b nu lam := by
  rw [dominantCoweightLE_iff] at h1 h2 ⊢
  simpa only [sub_add_sub_cancel] using add_mem h2 h1
end PosRoots

section EuclideanCones
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : RootPairing ι ℝ E E)
/-- The fundamental sector `S₀ = {x ∈ E | ∀ i ∈ b.support, 0 ≤ ⟪P.root i.1, x⟫_ℝ}` of `b`. -/
def fundamentalSector (b : P.indivisiblePairing.Base) : Set E :=
  {x : E | ∀ i ∈ b.support, 0 ≤ ⟪P.root i.1, x⟫_ℝ}
lemma fundamentalSector_def (b : P.indivisiblePairing.Base) :
    P.fundamentalSector b = {x : E | ∀ i ∈ b.support, 0 ≤ ⟪P.root i.1, x⟫_ℝ} := by
  rw [fundamentalSector]
@[simp, grind =] lemma mem_fundamentalSector {b : P.indivisiblePairing.Base} {x : E} :
    x ∈ P.fundamentalSector b ↔ ∀ i ∈ b.support, 0 ≤ ⟪P.root i.1, x⟫_ℝ := by
  rw [fundamentalSector_def]; rfl
lemma zero_mem_fundamentalSector (b : P.indivisiblePairing.Base) :
    (0 : E) ∈ P.fundamentalSector b := by
  rw [mem_fundamentalSector]; intro i _; rw [inner_zero_right]
lemma add_mem_fundamentalSector {b : P.indivisiblePairing.Base} {x y : E}
    (hx : x ∈ P.fundamentalSector b) (hy : y ∈ P.fundamentalSector b) :
    x + y ∈ P.fundamentalSector b := by
  rw [mem_fundamentalSector] at hx hy ⊢; intro i hi; rw [inner_add_right]
  exact add_nonneg (hx i hi) (hy i hi)
lemma smul_mem_fundamentalSector {b : P.indivisiblePairing.Base} {c : ℝ} (hc : 0 ≤ c) {x : E}
    (hx : x ∈ P.fundamentalSector b) : c • x ∈ P.fundamentalSector b := by
  rw [mem_fundamentalSector] at hx ⊢; intro i hi; rw [real_inner_smul_right]
  exact mul_nonneg hc (hx i hi)
lemma inner_root_nonneg_of_mem_fundamentalSector [Finite ι] {b : P.indivisiblePairing.Base}
    {x : E} (hx : x ∈ P.fundamentalSector b) {i : ι} (hi : i ∈ P.posRootsInd b) :
    0 ≤ ⟪P.root i, x⟫_ℝ := by
  obtain ⟨hind, hpos⟩ := (P.mem_posRootsInd b).mp hi
  obtain ⟨f, -, hf⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P.indivisiblePairing b
    ((TauCeti.mem_posRoots P.indivisiblePairing b ⟨i, hind⟩).mpr hpos)
  have hroot : P.root i = ∑ j ∈ b.support, f j • P.root j.1 := by
    simpa only [P.indivisiblePairing_root] using hf
  rw [hroot, sum_inner]; refine Finset.sum_nonneg fun j hj ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
  exact mul_nonneg (Nat.cast_nonneg _) (hx j hj)
lemma inner_posRootsAll_nonneg_of_mem_fundamentalSector [Finite ι] {b : P.indivisiblePairing.Base}
    {x : E} (hx : x ∈ P.fundamentalSector b) {i : ι} (hi : i ∈ P.posRootsAll b) :
    0 ≤ ⟪P.root i, x⟫_ℝ := by
  obtain ⟨j, hj, hij | hij⟩ := (P.mem_posRootsAll b).mp hi
  · exact hij ▸ P.inner_root_nonneg_of_mem_fundamentalSector hx hj
  · rw [hij, real_inner_smul_left]
    exact mul_nonneg zero_le_two (P.inner_root_nonneg_of_mem_fundamentalSector hx hj)
/-- The dominant coweight cone
`P^+ = {λ ∈ P.coweightLattice | ∀ i ∈ b.support, 0 ≤ ⟪P.root i.1, λ⟫_ℝ}` relative to `b`. -/
def dominantCoweightCone (b : P.indivisiblePairing.Base) : Set E :=
  {lam : E | lam ∈ P.coweightLattice ∧ ∀ i ∈ b.support, 0 ≤ ⟪P.root i.1, lam⟫_ℝ}
lemma dominantCoweightCone_def (b : P.indivisiblePairing.Base) : P.dominantCoweightCone b =
    {lam : E | lam ∈ P.coweightLattice ∧ ∀ i ∈ b.support, 0 ≤ ⟪P.root i.1, lam⟫_ℝ} := by
  rw [dominantCoweightCone]
@[simp, grind =] lemma mem_dominantCoweightCone {b : P.indivisiblePairing.Base} {lam : E} :
    lam ∈ P.dominantCoweightCone b ↔
      lam ∈ P.coweightLattice ∧ ∀ i ∈ b.support, 0 ≤ ⟪P.root i.1, lam⟫_ℝ := by
  rw [dominantCoweightCone_def]; rfl
lemma dominantCoweightCone_subset_fundamentalSector (b : P.indivisiblePairing.Base) :
    P.dominantCoweightCone b ⊆ P.fundamentalSector b := fun _ h ↦ h.2
/-- The origin `0` lies in the dominant coweight cone `P^+`. -/
lemma zero_mem_dominantCoweightCone (b : P.indivisiblePairing.Base) :
    (0 : E) ∈ P.dominantCoweightCone b := ⟨zero_mem _, P.zero_mem_fundamentalSector b⟩
/-- The saturation set `Π_λ = {w • μ | μ ∈ P^+, μ ≼ λ, w ∈ W}` of a coweight `λ : E`. -/
noncomputable def saturationSet [Finite ι] (b : P.indivisiblePairing.Base) (lam : E) : Set E :=
  {nu : E | ∃ mu ∈ P.dominantCoweightCone b, P.dominantCoweightLE b mu lam ∧
    ∃ w : P.weylGroup, w • mu = nu}
lemma saturationSet_def [Finite ι] (b : P.indivisiblePairing.Base) (lam : E) :
    P.saturationSet b lam = {nu : E | ∃ mu ∈ P.dominantCoweightCone b,
      P.dominantCoweightLE b mu lam ∧ ∃ w : P.weylGroup, w • mu = nu} := by rw [saturationSet]
@[simp, grind =] lemma mem_saturationSet [Finite ι] {b : P.indivisiblePairing.Base} {lam nu : E} :
    nu ∈ P.saturationSet b lam ↔ ∃ mu ∈ P.dominantCoweightCone b, P.dominantCoweightLE b mu lam ∧
      ∃ w : P.weylGroup, w • mu = nu := by rw [saturationSet_def]; rfl
lemma self_mem_saturationSet [Finite ι] {b : P.indivisiblePairing.Base} {lam : E}
    (hlam : lam ∈ P.dominantCoweightCone b) : lam ∈ P.saturationSet b lam :=
  ⟨lam, hlam, P.dominantCoweightLE_refl b lam, 1, one_smul _ lam⟩
/-- Strong dominance `λ ≫ μ` on coweights: for every `ν ∈ Π_μ`, `λ - ν ∈ P^+`. -/
def stronglyDominates [Finite ι] (b : P.indivisiblePairing.Base) (lam mu : E) : Prop :=
  ∀ nu ∈ P.saturationSet b mu, lam - nu ∈ P.dominantCoweightCone b
lemma stronglyDominates_def [Finite ι] (b : P.indivisiblePairing.Base) (lam mu : E) :
    P.stronglyDominates b lam mu ↔
      ∀ nu ∈ P.saturationSet b mu, lam - nu ∈ P.dominantCoweightCone b := Iff.rfl
@[simp, grind =] lemma stronglyDominates_iff [Finite ι] {b : P.indivisiblePairing.Base}
    {lam mu : E} : P.stronglyDominates b lam mu ↔
      ∀ nu ∈ P.saturationSet b mu, lam - nu ∈ P.dominantCoweightCone b := Iff.rfl
/-- On a finite-dimensional real inner product space `E`, `innerₗ E` is an algebraic perfect
pairing `LinearMap.IsPerfPair`. -/
instance instIsPerfPairInnerₗ [FiniteDimensional ℝ E] : (innerₗ E).IsPerfPair :=
  LinearMap.IsPerfPair.of_injective
    (fun _ _ hxy ↦ ext_inner_right ℝ fun z ↦ congr($hxy z))
    (fun _ _ hxy ↦ ext_inner_left ℝ fun z ↦ congr($hxy z))
/-- The basis of fundamental coweights `(λ_i)_{i ∈ b.support}` of `E` dual to the simple roots of
`b : P.indivisiblePairing.Base` on a finite crystallographic root system `P`, obtained by mapping
`b.toWeightBasis.dualBasis` along `(innerₗ E).flip.toPerfPair.symm`. -/
noncomputable def fundamentalCoweightBasis [FiniteDimensional ℝ E] [Finite ι] [DecidableEq ι]
    [P.IsCrystallographic] [P.IsRootSystem] (b : P.indivisiblePairing.Base) :
    Module.Basis b.support ℝ E :=
  b.toWeightBasis.dualBasis.map (innerₗ E).flip.toPerfPair.symm
lemma fundamentalCoweightBasis_def [FiniteDimensional ℝ E] [Finite ι] [DecidableEq ι]
    [P.IsCrystallographic] [P.IsRootSystem] (b : P.indivisiblePairing.Base) :
    P.fundamentalCoweightBasis b =
      b.toWeightBasis.dualBasis.map (innerₗ E).flip.toPerfPair.symm := by
  rw [fundamentalCoweightBasis]
@[simp, grind =] lemma fundamentalCoweightBasis_repr [FiniteDimensional ℝ E] [Finite ι]
    [DecidableEq ι] [P.IsCrystallographic] [P.IsRootSystem] (b : P.indivisiblePairing.Base) (x : E)
    (i : b.support) : (P.fundamentalCoweightBasis b).repr x i = ⟪P.root i.1.1, x⟫_ℝ := by
  simp [fundamentalCoweightBasis_def, real_inner_comm]
@[simp, grind =] lemma inner_root_fundamentalCoweightBasis [FiniteDimensional ℝ E] [Finite ι]
    [DecidableEq ι] [P.IsCrystallographic] [P.IsRootSystem] (b : P.indivisiblePairing.Base)
    (i j : b.support) :
    ⟪P.root i.1.1, P.fundamentalCoweightBasis b j⟫_ℝ = if i = j then 1 else 0 := by
  rw [← P.fundamentalCoweightBasis_repr b, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl
/-- When `P.toLinearMap = innerₗ E`, `P.fundamentalCoweightBasis b` coincides with
`b.fundamentalCoweightBasis` from `P.indivisiblePairing`. -/
theorem fundamentalCoweightBasis_eq_base [FiniteDimensional ℝ E] [Finite ι] [DecidableEq ι]
    [P.IsCrystallographic] [P.IsRootSystem] (hP : P.toLinearMap = innerₗ E)
    (b : P.indivisiblePairing.Base) :
    P.fundamentalCoweightBasis b = b.fundamentalCoweightBasis := by
  ext i; refine (P.fundamentalCoweightBasis b).ext_elem fun j ↦ ?_
  rw [P.fundamentalCoweightBasis_repr, P.fundamentalCoweightBasis_repr,
    P.inner_root_fundamentalCoweightBasis]
  have hr : ⟪P.root j.1.1, b.fundamentalCoweightBasis i⟫_ℝ =
      P.indivisiblePairing.root' j (b.fundamentalCoweightBasis i) := by
    rw [RootPairing.root', P.indivisiblePairing_toLinearMap, hP, innerₗ_apply_apply,
      P.indivisiblePairing_root]
  rw [hr, b.root'_fundamentalCoweightBasis]
/-- A root pairing `P : RootPairing ι ℝ E E` on `E` is a *Euclidean root pairing* if
`P.toLinearMap = innerₗ E` and every coroot satisfies `P.coroot i = (2 / ‖P.root i‖ ^ 2) • P.root i`
(equivalently, every reflection `P.reflection i` preserves the Euclidean inner product). -/
def IsEuclideanPairing : Prop :=
  P.toLinearMap = innerₗ E ∧ ∀ i : ι, P.coroot i = (2 / ‖P.root i‖ ^ 2) • P.root i
lemma isEuclideanPairing_def : P.IsEuclideanPairing ↔
    P.toLinearMap = innerₗ E ∧ ∀ i : ι, P.coroot i = (2 / ‖P.root i‖ ^ 2) • P.root i := Iff.rfl
@[simp, grind =] lemma isEuclideanPairing_iff : P.IsEuclideanPairing ↔
    P.toLinearMap = innerₗ E ∧ ∀ i : ι, P.coroot i = (2 / ‖P.root i‖ ^ 2) • P.root i := Iff.rfl
lemma IsEuclideanPairing.root'_apply {P : RootPairing ι ℝ E E} (hE : P.IsEuclideanPairing)
    (i : ι) (x : E) : P.root' i x = ⟪P.root i, x⟫_ℝ := by
  rw [RootPairing.root', hE.1, innerₗ_apply_apply]
lemma IsEuclideanPairing.coroot'_apply {P : RootPairing ι ℝ E E} (hE : P.IsEuclideanPairing)
    (i : ι) (x : E) : P.coroot' i x = (2 / ‖P.root i‖ ^ 2) * ⟪x, P.root i⟫_ℝ := by
  rw [RootPairing.coroot', hE.1, LinearMap.flip_apply, innerₗ_apply_apply, hE.2 i,
    real_inner_smul_right]
lemma IsEuclideanPairing.inner_reflection_reflection {P : RootPairing ι ℝ E E}
    (hE : P.IsEuclideanPairing) (i : ι) (x y : E) :
    ⟪P.reflection i x, P.reflection i y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hne : ‖P.root i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (P.ne_zero i))
  rw [P.reflection_apply, P.reflection_apply, hE.coroot'_apply, hE.coroot'_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (P.root i)]
  field_simp; ring
lemma IsEuclideanPairing.inner_weylGroup_smul {P : RootPairing ι ℝ E E} (hE : P.IsEuclideanPairing)
    (w : P.weylGroup) (x y : E) : ⟪w • x, w • y⟫_ℝ = ⟪x, y⟫_ℝ := by
  suffices ∀ g ∈ Subgroup.closure (range P.reflection), ∀ u v : E, ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ from
    this ((w : P.Aut).weightEquiv) (P.range_weylGroup_weightHom ▸ ⟨w, rfl⟩) x y
  intro g hg
  induction hg using Subgroup.closure_induction'' with
  | mem _ hf => obtain ⟨i, rfl⟩ := hf; exact hE.inner_reflection_reflection i
  | inv_mem _ hf =>
    obtain ⟨i, rfl⟩ := hf; intro u v; rw [P.reflection_inv i]
    exact hE.inner_reflection_reflection i u v
  | one => exact fun _ _ ↦ rfl
  | mul _ _ _ _ ih₁ ih₂ => exact fun u v ↦ (ih₁ _ _).trans (ih₂ u v)
/-- Characterization of `IsEuclideanPairing` by orthogonal reflections when `P.toLinearMap =
innerₗ E`. -/
theorem isEuclideanPairing_iff_inner_reflection (hP : P.toLinearMap = innerₗ E) :
    P.IsEuclideanPairing ↔
      ∀ i : ι, ∀ x y : E, ⟪P.reflection i x, P.reflection i y⟫_ℝ = ⟪x, y⟫_ℝ := by
  refine ⟨fun hE ↦ hE.inner_reflection_reflection, fun horth ↦ ⟨hP, fun i ↦ ?_⟩⟩
  have hne : ‖P.root i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (P.ne_zero i))
  apply P.toLinearMap.flip.toPerfPair.injective; ext x
  change P.toLinearMap.flip (P.coroot i) x = P.toLinearMap.flip ((2 / ‖P.root i‖ ^ 2) • P.root i) x
  rw [hP, LinearMap.flip_apply, LinearMap.flip_apply, innerₗ_apply_apply, innerₗ_apply_apply,
    real_inner_smul_right]
  have h1 := horth i x (P.root i)
  rw [P.reflection_apply_self, inner_neg_right, P.reflection_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, RootPairing.coroot', hP,
    LinearMap.flip_apply, innerₗ_apply_apply] at h1
  rw [div_mul_eq_mul_div, eq_div_iff hne]; linarith
end EuclideanCones

/-! ### 2. Thickness Parameters and Effective Thickness -/
section ThicknessParam
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)
/-- The double-root thickness factor `τ_{2α}` at `i : ι`: equals `τ j` if
`P.root j = (2 : R) • P.root i` for some `j : ι`, and `1` otherwise. -/
noncomputable def doubleThickness (τ : ι → ℝ) (i : ι) : ℝ :=
  @dite ℝ (∃ j : ι, P.root j = (2 : R) • P.root i) (Classical.propDecidable _)
    (fun h ↦ τ h.choose) (fun _ ↦ 1)
lemma doubleThickness_def (τ : ι → ℝ) (i : ι) : P.doubleThickness τ i =
    @dite ℝ (∃ j : ι, P.root j = (2 : R) • P.root i) (Classical.propDecidable _)
      (fun h ↦ τ h.choose) (fun _ ↦ 1) := by rw [doubleThickness]
lemma doubleThickness_of_root_eq_two_smul (τ : ι → ℝ) {i j : ι}
    (h : P.root j = (2 : R) • P.root i) : P.doubleThickness τ i = τ j := by
  have hex : ∃ k : ι, P.root k = (2 : R) • P.root i := ⟨j, h⟩
  rw [doubleThickness_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg τ (P.root.injective (hex.choose_spec.trans h.symm))
/-- On an unmultipliable root `i`, `doubleThickness τ i = 1`. -/
lemma doubleThickness_of_isUnmultipliableRoot (τ : ι → ℝ) {i : ι}
    (h : P.IsUnmultipliableRoot i) : P.doubleThickness τ i = 1 := by
  have hno : ¬ ∃ j : ι, P.root j = (2 : R) • P.root i := fun ⟨j, hj⟩ ↦
    P.isUnmultipliableRoot_iff.mp h j hj
  rw [doubleThickness_def, dite_eq_right_of_eq_false (eq_false hno)]
/-- Effective root thickness `τ_α τ_{2α}^2` at root index `i : ι`. -/
noncomputable def effThickness (τ : ι → ℝ) (i : ι) : ℝ := τ i * P.doubleThickness τ i ^ 2
lemma effThickness_def (τ : ι → ℝ) (i : ι) :
    P.effThickness τ i = τ i * P.doubleThickness τ i ^ 2 := by rw [effThickness]
lemma effThickness_of_root_eq_two_smul (τ : ι → ℝ) {i j : ι}
    (h : P.root j = (2 : R) • P.root i) : P.effThickness τ i = τ i * τ j ^ 2 := by
  rw [effThickness_def, P.doubleThickness_of_root_eq_two_smul τ h]
/-- On an unmultipliable root `i`, `effThickness τ i = τ i`. -/
lemma effThickness_of_isUnmultipliableRoot (τ : ι → ℝ) {i : ι}
    (h : P.IsUnmultipliableRoot i) : P.effThickness τ i = τ i := by
  rw [effThickness_def, P.doubleThickness_of_isUnmultipliableRoot τ h, one_pow, mul_one]
/-- A family `τ : ι → ℝ` is a *thickness parameter* on `P` if it is strictly positive,
reflection-invariant across all `k, i : ι`, and satisfies `1 < P.effThickness τ i` on every
indivisible root `i`. -/
def IsThicknessParam (τ : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < τ i) ∧ (∀ k i : ι, τ (P.reflectionPerm k i) = τ i) ∧
    (∀ i : ι, P.IsIndivisibleRoot i → 1 < P.effThickness τ i)
lemma isThicknessParam_def (τ : ι → ℝ) : P.IsThicknessParam τ ↔
    (∀ i : ι, 0 < τ i) ∧ (∀ k i : ι, τ (P.reflectionPerm k i) = τ i) ∧
      (∀ i : ι, P.IsIndivisibleRoot i → 1 < P.effThickness τ i) := Iff.rfl
@[simp, grind =] lemma isThicknessParam_iff {τ : ι → ℝ} : P.IsThicknessParam τ ↔
    (∀ i : ι, 0 < τ i) ∧ (∀ k i : ι, τ (P.reflectionPerm k i) = τ i) ∧
      (∀ i : ι, P.IsIndivisibleRoot i → 1 < P.effThickness τ i) := Iff.rfl
/-- A family `τ : ι → ℝ` is a *thick building parameter* on `P` if it is a thickness parameter
satisfying `2 ≤ P.effThickness τ i` on every indivisible root `i`. -/
def IsThickParam (τ : ι → ℝ) : Prop :=
  P.IsThicknessParam τ ∧ ∀ i : ι, P.IsIndivisibleRoot i → 2 ≤ P.effThickness τ i
lemma isThickParam_def (τ : ι → ℝ) : P.IsThickParam τ ↔
    P.IsThicknessParam τ ∧ ∀ i : ι, P.IsIndivisibleRoot i → 2 ≤ P.effThickness τ i := Iff.rfl
@[simp, grind =] lemma isThickParam_iff {τ : ι → ℝ} : P.IsThickParam τ ↔
    P.IsThicknessParam τ ∧ ∀ i : ι, P.IsIndivisibleRoot i → 2 ≤ P.effThickness τ i := Iff.rfl
private lemma perm_invariance_of_reflectionPerm {α : Type*} {f : ι → α}
    (hinv : ∀ k i : ι, f (P.reflectionPerm k i) = f i) (w : P.weylGroup) (i : ι) :
    f (P.weylGroupToPerm w i) = f i := by
  suffices ∀ p ∈ Subgroup.closure (range P.reflectionPerm), ∀ j : ι, f (p j) = f j from
    this (P.weylGroupToPerm w) (P.range_weylGroupToPerm ▸ MonoidHom.mem_range.mpr ⟨w, rfl⟩) i
  intro p hp
  induction hp using Subgroup.closure_induction'' with
  | mem _ hq => obtain ⟨k, rfl⟩ := hq; exact hinv k
  | inv_mem _ hq =>
    obtain ⟨k, rfl⟩ := hq; intro j
    have hk : (P.reflectionPerm k)⁻¹ j = P.reflectionPerm k j := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, P.reflectionPerm_self]
    rw [hk, hinv k j]
  | one => exact fun _ ↦ rfl
  | mul _ _ _ _ ih₁ ih₂ => exact fun j ↦ (ih₁ _).trans (ih₂ j)
lemma IsThicknessParam.weylGroupToPerm_eq {τ : ι → ℝ} (hτ : P.IsThicknessParam τ)
    (w : P.weylGroup) (i : ι) : τ (P.weylGroupToPerm w i) = τ i :=
  P.perm_invariance_of_reflectionPerm hτ.2.1 w i
lemma doubleThickness_reflectionPerm {τ : ι → ℝ} (hinv : ∀ k i, τ (P.reflectionPerm k i) = τ i)
    (k i : ι) : P.doubleThickness τ (P.reflectionPerm k i) = P.doubleThickness τ i := by
  by_cases hm : P.IsMultipliableRoot i
  · obtain ⟨j, hj⟩ := P.isMultipliableRoot_iff.mp hm
    have hkj : P.root (P.reflectionPerm k j) = (2 : R) • P.root (P.reflectionPerm k i) := by
      rw [root_reflectionPerm, hj, map_smul, ← root_reflectionPerm]
    rw [P.doubleThickness_of_root_eq_two_smul τ hkj,
      P.doubleThickness_of_root_eq_two_smul τ hj, hinv k j]
  · have hu : P.IsUnmultipliableRoot i := (P.isUnmultipliableRoot_def i).mpr hm
    have huk : P.IsUnmultipliableRoot (P.reflectionPerm k i) :=
      (P.isUnmultipliableRoot_reflectionPerm_iff k i).mpr hu
    rw [P.doubleThickness_of_isUnmultipliableRoot τ huk,
      P.doubleThickness_of_isUnmultipliableRoot τ hu]
lemma effThickness_reflectionPerm {τ : ι → ℝ} (hinv : ∀ k i, τ (P.reflectionPerm k i) = τ i)
    (k i : ι) : P.effThickness τ (P.reflectionPerm k i) = P.effThickness τ i := by
  rw [effThickness_def, effThickness_def, hinv k i, P.doubleThickness_reflectionPerm hinv k i]
lemma IsThicknessParam.effThickness_weylGroupToPerm {τ : ι → ℝ} (hτ : P.IsThicknessParam τ)
    (w : P.weylGroup) (i : ι) : P.effThickness τ (P.weylGroupToPerm w i) = P.effThickness τ i :=
  P.perm_invariance_of_reflectionPerm (P.effThickness_reflectionPerm hτ.2.1) w i
end ThicknessParam

/-! ### 3. Thickness Weight Vector `η` and Indivisible-Root Decomposition -/
section ThicknessWeight
variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module ℝ M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) (b : P.indivisiblePairing.Base)
/-- The thickness weight vector `η = (1 / 2) • ∑ α ∈ P.posRootsAll b, Real.log (τ α) • P.root α`. -/
noncomputable def thicknessWeight (τ : ι → ℝ) : M :=
  (1 / 2 : ℝ) • ∑ i ∈ P.posRootsAll b, Real.log (τ i) • P.root i
lemma thicknessWeight_def (τ : ι → ℝ) :
    P.thicknessWeight b τ =
      (1 / 2 : ℝ) • ∑ i ∈ P.posRootsAll b, Real.log (τ i) • P.root i := by rw [thicknessWeight]
end ThicknessWeight

section ThicknessWeightIndivisibleSum
variable {ι E N : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup N] [Module ℝ N] [Finite ι]
  (P : RootPairing ι ℝ E N) (b : P.indivisiblePairing.Base)
/-- Rewriting `η` as a sum over indivisible positive roots `Φ^{++}`:
`η = (1 / 2) • ∑ α ∈ P.posRootsInd b, Real.log (P.effThickness τ α) • P.root α`, provided `τ` is
strictly positive (`∀ i, 0 < τ i`). -/
theorem thicknessWeight_eq_indivisible_sum {τ : ι → ℝ} (hpos : ∀ i, 0 < τ i) :
    P.thicknessWeight b τ =
      (1 / 2 : ℝ) • ∑ i ∈ P.posRootsInd b, Real.log (P.effThickness τ i) • P.root i := by
  classical
  have : Module.IsReflexive ℝ E := .of_isPerfPair P.toLinearMap
  have : Module.IsTorsionFree ℝ E := inferInstance
  set D := (Set.toFinite {i : ι | ∃ j ∈ P.posRootsInd b, P.root i = (2 : ℝ) • P.root j}).toFinset
  set M_ind := (P.posRootsInd b).filter fun j ↦ P.IsMultipliableRoot j
  let fwd (j : ι) : ι := if h : ∃ i : ι, P.root i = (2 : ℝ) • P.root j then h.choose else j
  let bwd (i : ι) : ι :=
    if h : ∃ j ∈ P.posRootsInd b, P.root i = (2 : ℝ) • P.root j then h.choose else i
  have hD_sum : ∑ i ∈ D, Real.log (τ i) • P.root i =
      ∑ j ∈ M_ind, (2 * Real.log (P.doubleThickness τ j)) • P.root j := by
    refine (Finset.sum_nbij' fwd bwd
      (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)).symm
    · obtain ⟨hj_ind, hj_mult⟩ := Finset.mem_filter.mp hj
      have hex : ∃ i : ι, P.root i = (2 : ℝ) • P.root j := P.isMultipliableRoot_iff.mp hj_mult
      have hfwd : fwd j = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
      rw [Set.Finite.mem_toFinset]; exact ⟨j, hj_ind, hfwd ▸ hex.choose_spec⟩
    · have hex : ∃ j ∈ P.posRootsInd b, P.root i = (2 : ℝ) • P.root j :=
        (Set.Finite.mem_toFinset _).mp hi
      have hbwd : bwd i = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
      rw [hbwd, Finset.mem_filter]
      exact ⟨hex.choose_spec.1, P.isMultipliableRoot_iff.mpr ⟨i, hex.choose_spec.2⟩⟩
    · obtain ⟨hj_ind, hj_mult⟩ := Finset.mem_filter.mp hj
      have hex1 : ∃ i : ι, P.root i = (2 : ℝ) • P.root j := P.isMultipliableRoot_iff.mp hj_mult
      have hfwd : fwd j = hex1.choose := dite_eq_left_of_eq_true (eq_true hex1)
      have hex2 : ∃ j' ∈ P.posRootsInd b, P.root (fwd j) = (2 : ℝ) • P.root j' :=
        ⟨j, hj_ind, hfwd ▸ hex1.choose_spec⟩
      have hbwd : bwd (fwd j) = hex2.choose := dite_eq_left_of_eq_true (eq_true hex2)
      rw [hbwd]
      exact P.root.injective (smul_right_injective E two_ne_zero
        (hex2.choose_spec.2.symm.trans (hfwd ▸ hex1.choose_spec)))
    · have hex1 : ∃ j ∈ P.posRootsInd b, P.root i = (2 : ℝ) • P.root j :=
        (Set.Finite.mem_toFinset _).mp hi
      have hbwd : bwd i = hex1.choose := dite_eq_left_of_eq_true (eq_true hex1)
      have hex2 : ∃ i' : ι, P.root i' = (2 : ℝ) • P.root (bwd i) := ⟨i, hbwd ▸ hex1.choose_spec.2⟩
      have hfwd : fwd (bwd i) = hex2.choose := dite_eq_left_of_eq_true (eq_true hex2)
      rw [hfwd]; exact P.root.injective (hex2.choose_spec.trans (hbwd ▸ hex1.choose_spec.2).symm)
    · obtain ⟨-, hj_mult⟩ := Finset.mem_filter.mp hj
      have hex : ∃ i : ι, P.root i = (2 : ℝ) • P.root j := P.isMultipliableRoot_iff.mp hj_mult
      have hfwd : fwd j = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
      have hspec : P.root (fwd j) = (2 : ℝ) • P.root j := hfwd ▸ hex.choose_spec
      rw [P.doubleThickness_of_root_eq_two_smul τ hspec, hspec, smul_smul, mul_comm]
  have hbij : ∑ i ∈ D, Real.log (τ i) • P.root i =
      ∑ j ∈ P.posRootsInd b, (2 * Real.log (P.doubleThickness τ j)) • P.root j := by
    rw [hD_sum]; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    have hunm : P.IsUnmultipliableRoot j :=
      (P.isUnmultipliableRoot_def j).mpr fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hj, hm⟩)
    rw [P.doubleThickness_of_isUnmultipliableRoot τ hunm, Real.log_one, mul_zero, zero_smul]
  have hunion : P.posRootsAll b = P.posRootsInd b ∪ D := by simpa [D] using P.posRootsAll_eq_union b
  rw [thicknessWeight_def, hunion, Finset.sum_union (P.doubleRootsOfPosInd_disjoint b), hbij,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdpos : 0 < P.doubleThickness τ j := by
    by_cases hm : P.IsMultipliableRoot j
    · obtain ⟨i, hi⟩ := P.isMultipliableRoot_iff.mp hm
      exact (P.doubleThickness_of_root_eq_two_smul τ hi).symm ▸ hpos i
    · rw [P.doubleThickness_of_isUnmultipliableRoot τ ((P.isUnmultipliableRoot_def j).mpr hm)]
      exact one_pos
  rw [effThickness_def, Real.log_mul (hpos j).ne' (pow_ne_zero 2 hdpos.ne'), Real.log_pow,
    Nat.cast_ofNat, add_smul]
end ThicknessWeightIndivisibleSum

/-! ### 4. Weyl-Group Action on Root Indices and Fundamental Properties of `η` -/
section WeylIndexAction
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)
/-- Negation of a root index `i ↦ P.reflectionPerm i i`. -/
def negRootIdx (i : ι) : ι := P.reflectionPerm i i
lemma negRootIdx_def (i : ι) : P.negRootIdx i = P.reflectionPerm i i := by rw [negRootIdx]
@[simp, grind =] lemma root_negRootIdx (i : ι) : P.root (P.negRootIdx i) = -P.root i := by
  rw [negRootIdx_def, P.root_reflectionPerm, P.reflection_apply_self]
@[simp, grind =] lemma negRootIdx_negRootIdx (i : ι) : P.negRootIdx (P.negRootIdx i) = i := by
  rw [negRootIdx_def, negRootIdx_def, P.reflectionPerm_reflectionPerm_self]
lemma negRootIdx_involutive : Function.Involutive P.negRootIdx := P.negRootIdx_negRootIdx
/-- Negated root-index finset `-S = {P.reflectionPerm i i | i ∈ S}`. -/
def negRootFinset (s : Finset ι) : Finset ι := s.map P.negRootIdx_involutive.toPerm.toEmbedding
lemma negRootFinset_def (s : Finset ι) :
    P.negRootFinset s = s.map P.negRootIdx_involutive.toPerm.toEmbedding := by rw [negRootFinset]
@[simp, grind =] lemma mem_negRootFinset {s : Finset ι} {i : ι} :
    i ∈ P.negRootFinset s ↔ P.negRootIdx i ∈ s := by
  rw [negRootFinset_def, Finset.mem_map]
  exact ⟨by rintro ⟨j, hj, rfl⟩; simpa using hj, fun hi ↦ ⟨P.negRootIdx i, hi, by simp⟩⟩
/-- Weyl-group image of a root-index finset `w • S = {P.weylGroupToPerm w i | i ∈ S}`. -/
noncomputable def weylSmulFinset (w : P.weylGroup) (s : Finset ι) : Finset ι :=
  s.map (P.weylGroupToPerm w).toEmbedding
lemma weylSmulFinset_def (w : P.weylGroup) (s : Finset ι) :
    P.weylSmulFinset w s = s.map (P.weylGroupToPerm w).toEmbedding := by rw [weylSmulFinset]
@[simp, grind =] lemma mem_weylSmulFinset {w : P.weylGroup} {s : Finset ι} {i : ι} :
    i ∈ P.weylSmulFinset w s ↔ P.weylGroupToPerm w⁻¹ i ∈ s := by
  rw [weylSmulFinset_def, Finset.mem_map, map_inv, Equiv.Perm.inv_def]
  exact ⟨by rintro ⟨j, hj, rfl⟩; simpa using hj,
    fun hi ↦ ⟨(P.weylGroupToPerm w).symm i, hi, by simp⟩⟩
end WeylIndexAction

section LemmaOneOneAlgebraic
variable {ι E N : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup N] [Module ℝ N] [Finite ι]
  (P : RootPairing ι ℝ E N) [P.IsCrystallographic] (b : P.indivisiblePairing.Base)
lemma coe_weylGroupToPerm_indivisible_symm (w : P.weylGroup) (i : P.indivisibleRoots) :
    (P.indivisiblePairing.weylGroupToPerm (P.indivisibleWeylGroupEquiv.symm w) i : ι) =
      P.weylGroupToPerm w i.1 := by
  apply P.root.injective
  rw [← P.weylGroup_apply_root, ← P.indivisiblePairing_root,
    ← P.indivisiblePairing.weylGroup_apply_root, P.indivisibleWeylGroupEquiv_symm_smul,
    P.indivisiblePairing_root]
/-- Repaired Weyl-group shift formula for `η`: for every `w : P.weylGroup` and Weyl-invariant
strictly positive `τ : ι → ℝ` (in particular any `IsThicknessParam P τ`),
`w • η = η + ∑ α ∈ (w • Φ^{++}) ∩ (-Φ^{++}), Real.log (P.effThickness τ α) • P.root α`. -/
theorem weyl_smul_thicknessWeight [DecidableEq ι] {τ : ι → ℝ} (hpos : ∀ i, 0 < τ i)
    (hinv : ∀ k i, τ (P.reflectionPerm k i) = τ i) (w : P.weylGroup) :
    w • P.thicknessWeight b τ =
      P.thicknessWeight b τ +
        ∑ i ∈ P.weylSmulFinset w (P.posRootsInd b) ∩ P.negRootFinset (P.posRootsInd b),
          Real.log (P.effThickness τ i) • P.root i := by
  let w' := P.indivisibleWeylGroupEquiv.symm w
  have hw_eff (k : ι) : P.effThickness τ (P.weylGroupToPerm w k) = P.effThickness τ k :=
    P.perm_invariance_of_reflectionPerm (P.effThickness_reflectionPerm hinv) w k
  have hneg_eff (k : ι) : P.effThickness τ (P.negRootIdx k) = P.effThickness τ k := by
    rw [negRootIdx_def, P.effThickness_reflectionPerm hinv]
  set f : P.indivisibleRoots → E := fun j ↦ Real.log (P.effThickness τ j.1) • P.root j.1
  have hsum_ind : ∑ i ∈ P.posRootsInd b, Real.log (P.effThickness τ i) • P.root i =
      ∑ j ∈ TauCeti.posRootsFinset P.indivisiblePairing b, f j := by
    rw [posRootsInd_def, Finset.sum_map]; rfl
  have hsmul_f (j : P.indivisibleRoots) :
      w • f j = f (P.indivisiblePairing.weylGroupToPerm w' j) := by
    dsimp only [f]
    have hsmul_lin : w • (Real.log (P.effThickness τ j.1) • P.root j.1) =
        Real.log (P.effThickness τ j.1) • (w • P.root j.1) :=
      ((w : P.Aut).weightEquiv : E ≃ₗ[ℝ] E).map_smul _ _
    rw [hsmul_lin, P.weylGroup_apply_root, ← P.coe_weylGroupToPerm_indivisible_symm w j,
      P.coe_weylGroupToPerm_indivisible_symm w j, hw_eff]
  have hneg_f (j : P.indivisibleRoots) :
      let := P.indivisiblePairing.indexNeg; f (-j) = -f j := by
    let := P.indivisiblePairing.indexNeg; dsimp only [f]
    have hcoe : ((-j : P.indivisibleRoots) : ι) = P.negRootIdx j.1 := by
      rw [indexNeg_neg, P.coe_indivisiblePairing_reflectionPerm, negRootIdx_def]
    rw [hcoe, hneg_eff, P.root_negRootIdx, smul_neg]
  have hsplit : w • ∑ j ∈ TauCeti.posRootsFinset P.indivisiblePairing b, f j =
      ∑ j ∈ TauCeti.posRootsFinset P.indivisiblePairing b \
          TauCeti.inversionsFinset P.indivisiblePairing b w'⁻¹, f j -
        ∑ j ∈ TauCeti.inversionsFinset P.indivisiblePairing b w'⁻¹, f j := by
    let := P.indivisiblePairing.indexNeg
    rw [Finset.smul_sum, ← Finset.sum_sdiff
      (TauCeti.inversionsFinset_subset_posRootsFinset P.indivisiblePairing b w')]
    simp_rw [hsmul_f]
    rw [TauCeti.sum_posRootsFinset_sdiff_inversionsFinset_comp_weylGroupToPerm, sub_eq_add_neg]
    congr 1
    have hinv_sum :=
      TauCeti.sum_inversionsFinset_comp_neg_weylGroupToPerm P.indivisiblePairing b w' f
    simp_rw [hneg_f, Finset.sum_neg_distrib] at hinv_sum
    exact (neg_eq_iff_eq_neg.mpr hinv_sum.symm).symm
  have hdiff : w • P.thicknessWeight b τ - P.thicknessWeight b τ =
      -∑ j ∈ TauCeti.inversionsFinset P.indivisiblePairing b w'⁻¹, f j := by
    have hlin : w • P.thicknessWeight b τ =
        (1 / 2 : ℝ) • (w • ∑ j ∈ TauCeti.posRootsFinset P.indivisiblePairing b, f j) := by
      rw [P.thicknessWeight_eq_indivisible_sum b hpos, hsum_ind]
      exact ((w : P.Aut).weightEquiv : E ≃ₗ[ℝ] E).map_smul _ _
    have hpos_split := Finset.sum_sdiff (f := f)
      (TauCeti.inversionsFinset_subset_posRootsFinset P.indivisiblePairing b w'⁻¹)
    rw [hlin, P.thicknessWeight_eq_indivisible_sum b hpos, hsum_ind, hsplit, ← hpos_split]; module
  have hmap_eq :
      P.weylSmulFinset w (P.posRootsInd b) ∩ P.negRootFinset (P.posRootsInd b) =
        (TauCeti.inversionsFinset P.indivisiblePairing b w'⁻¹).map
          ((Embedding.subtype _).trans P.negRootIdx_involutive.toPerm.toEmbedding) := by
    ext i
    rw [Finset.mem_inter, P.mem_weylSmulFinset, P.mem_negRootFinset, P.mem_posRootsInd,
      P.mem_posRootsInd, Finset.mem_map]
    refine ⟨fun ⟨⟨hw_ind, hw_pos⟩, ⟨hn_ind, hn_pos⟩⟩ ↦ ?_, ?_⟩
    · refine ⟨⟨P.negRootIdx i, hn_ind⟩, ?_, P.negRootIdx_negRootIdx i⟩
      rw [TauCeti.mem_inversionsFinset, TauCeti.mem_inversions]; refine ⟨hn_pos, ?_⟩
      let := P.indivisiblePairing.indexNeg
      have hperm : P.indivisiblePairing.weylGroupToPerm w'⁻¹ ⟨P.negRootIdx i, hn_ind⟩ =
          -⟨P.weylGroupToPerm w⁻¹ i, hw_ind⟩ := by
        apply Subtype.ext
        have h1 : (P.indivisiblePairing.weylGroupToPerm w'⁻¹ ⟨P.negRootIdx i, hn_ind⟩ : ι) =
            P.weylGroupToPerm w⁻¹ (P.negRootIdx i) := by
          simpa [w'] using P.coe_weylGroupToPerm_indivisible_symm w⁻¹ ⟨P.negRootIdx i, hn_ind⟩
        rw [h1, indexNeg_neg, P.coe_indivisiblePairing_reflectionPerm, ← negRootIdx_def]
        let := P.indexNeg
        exact P.weylGroupToPerm_neg w⁻¹ i
      rw [hperm, Base.IsPos.neg_iff_not, not_not]; exact hw_pos
    · rintro ⟨j, hj, hi_eq⟩
      have hi_val : i = P.negRootIdx j.1 := by
        simpa only [Embedding.trans_apply, Embedding.coe_subtype, Equiv.coe_toEmbedding,
          Function.Involutive.coe_toPerm] using hi_eq.symm
      subst hi_val
      obtain ⟨hj_pos, hj_neg⟩ := (TauCeti.mem_inversions P.indivisiblePairing b w'⁻¹ j).mp
        ((TauCeti.mem_inversionsFinset P.indivisiblePairing b w'⁻¹ j).mp hj)
      refine ⟨?_, ⟨by simpa only [P.negRootIdx_negRootIdx] using j.2,
        by convert hj_pos; exact P.negRootIdx_negRootIdx j.1⟩⟩
      let := P.indivisiblePairing.indexNeg
      have hk_pos : b.IsPos (-P.indivisiblePairing.weylGroupToPerm w'⁻¹ j) :=
        (Base.IsPos.neg_iff_not b _).mpr hj_neg
      have hk_coe : ((-P.indivisiblePairing.weylGroupToPerm w'⁻¹ j : P.indivisibleRoots) : ι) =
          P.weylGroupToPerm w⁻¹ (P.negRootIdx j.1) := by
        have h1 : (P.indivisiblePairing.weylGroupToPerm w'⁻¹ j : ι) =
            P.weylGroupToPerm w⁻¹ j.1 := by
          simpa [w'] using P.coe_weylGroupToPerm_indivisible_symm w⁻¹ j
        rw [indexNeg_neg, P.coe_indivisiblePairing_reflectionPerm, ← negRootIdx_def, h1]
        let := P.indexNeg
        exact (P.weylGroupToPerm_neg w⁻¹ j.1).symm
      exact ⟨hk_coe ▸ (-P.indivisiblePairing.weylGroupToPerm w'⁻¹ j).2,
        by convert hk_pos; exact hk_coe.symm⟩
  have hinter : ∑ i ∈ P.weylSmulFinset w (P.posRootsInd b) ∩ P.negRootFinset (P.posRootsInd b),
        Real.log (P.effThickness τ i) • P.root i =
      -∑ j ∈ TauCeti.inversionsFinset P.indivisiblePairing b w'⁻¹, f j := by
    rw [hmap_eq, Finset.sum_map, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Embedding.trans_apply, Embedding.coe_subtype, Equiv.coe_toEmbedding,
      Function.Involutive.coe_toPerm, f]
    rw [hneg_eff, P.root_negRootIdx, smul_neg]
  rw [hinter]; exact eq_add_of_sub_eq' hdiff
/-- Simple reflection action on `η`: for every simple root `i ∈ b.support` and Weyl-invariant
strictly positive `τ`, `P.reflection i.1 η = η - Real.log (P.effThickness τ i.1) • P.root i.1`. -/
theorem reflection_thicknessWeight_simpleRoot {τ : ι → ℝ} (hpos : ∀ i, 0 < τ i)
    (hinv : ∀ k i, τ (P.reflectionPerm k i) = τ i) {i : P.indivisibleRoots} (hi : i ∈ b.support) :
    P.reflection i.1 (P.thicknessWeight b τ) =
      P.thicknessWeight b τ - Real.log (P.effThickness τ i.1) • P.root i.1 := by
  classical
  let w : P.weylGroup := P.indivisibleWeylGroupEquiv (weylGroup.ofIdx P.indivisiblePairing i)
  have hw_act (x : E) : w • x = P.reflection i.1 x := by
    rw [P.indivisibleWeylGroupEquiv_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul,
      P.indivisiblePairing_reflection]
  have hw_inv :
      (P.indivisibleWeylGroupEquiv.symm w)⁻¹ = weylGroup.ofIdx P.indivisiblePairing i := by
    rw [P.indivisibleWeylGroupEquiv.symm_apply_apply, weylGroup.ofIdx_inv_eq]
  have hinter_eq : P.weylSmulFinset w (P.posRootsInd b) ∩ P.negRootFinset (P.posRootsInd b) =
      {P.negRootIdx i.1} := by
    ext k
    rw [Finset.mem_inter, P.mem_weylSmulFinset, P.mem_negRootFinset, P.mem_posRootsInd,
      P.mem_posRootsInd, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hw_ind, hw_pos⟩, ⟨hn_ind, hn_pos⟩⟩ ↦ ?_, fun hk ↦ ?_⟩
    · have hinv_mem : (⟨P.negRootIdx k, hn_ind⟩ : P.indivisibleRoots) ∈
          TauCeti.inversions P.indivisiblePairing b (weylGroup.ofIdx P.indivisiblePairing i) := by
        rw [TauCeti.mem_inversions]; refine ⟨hn_pos, ?_⟩
        let := P.indivisiblePairing.indexNeg
        have hperm : P.indivisiblePairing.weylGroupToPerm
              (weylGroup.ofIdx P.indivisiblePairing i) ⟨P.negRootIdx k, hn_ind⟩ =
            -⟨P.weylGroupToPerm w⁻¹ k, hw_ind⟩ := by
          apply Subtype.ext
          have h1 : (P.indivisiblePairing.weylGroupToPerm
                (weylGroup.ofIdx P.indivisiblePairing i) ⟨P.negRootIdx k, hn_ind⟩ : ι) =
              P.weylGroupToPerm w⁻¹ (P.negRootIdx k) := by
            simpa only [map_inv, hw_inv] using
              P.coe_weylGroupToPerm_indivisible_symm w⁻¹ ⟨P.negRootIdx k, hn_ind⟩
          rw [h1, indexNeg_neg, P.coe_indivisiblePairing_reflectionPerm, ← negRootIdx_def]
          let := P.indexNeg
          exact P.weylGroupToPerm_neg w⁻¹ k
        rw [hperm, Base.IsPos.neg_iff_not, not_not]; exact hw_pos
      rw [TauCeti.inversions_ofIdx P.indivisiblePairing b hi, Set.mem_singleton_iff] at hinv_mem
      rw [← congrArg Subtype.val hinv_mem, P.negRootIdx_negRootIdx]
    · subst hk
      have hneg_ind : P.negRootIdx i.1 ∈ P.indivisibleRoots :=
        P.mem_indivisibleRoots.mpr
          ((P.isIndivisibleRoot_reflectionPerm_iff i.1 i.1).mpr (P.mem_indivisibleRoots.mp i.2))
      have hw_ni : P.weylGroupToPerm w⁻¹ (P.negRootIdx i.1) = i.1 := by
        have h1 : (P.indivisiblePairing.weylGroupToPerm (P.indivisibleWeylGroupEquiv.symm w⁻¹)
              ⟨P.negRootIdx i.1, hneg_ind⟩ : ι) = P.weylGroupToPerm w⁻¹ (P.negRootIdx i.1) :=
          P.coe_weylGroupToPerm_indivisible_symm w⁻¹ ⟨P.negRootIdx i.1, hneg_ind⟩
        rw [map_inv, hw_inv, P.indivisiblePairing.weylGroupToPerm_ofIdx_apply,
          P.coe_indivisiblePairing_reflectionPerm] at h1
        have h2 : P.reflectionPerm i.1 (P.negRootIdx i.1) = i.1 := by
          rw [negRootIdx_def, P.reflectionPerm_self]
        exact h1.symm.trans h2
      exact ⟨by rw [hw_ni]; exact ⟨i.2, b.isPos_of_mem_support hi⟩,
        by rw [P.negRootIdx_negRootIdx]; exact ⟨i.2, b.isPos_of_mem_support hi⟩⟩
  rw [← hw_act, P.weyl_smul_thicknessWeight b hpos hinv w, hinter_eq, Finset.sum_singleton,
    negRootIdx_def, P.effThickness_reflectionPerm hinv, ← negRootIdx_def, P.root_negRootIdx,
    smul_neg, sub_eq_add_neg]
/-- The longest element `w₀ : P.weylGroup` of a finite crystallographic root system `P` relative to
`b : P.indivisiblePairing.Base`, transported from `P.indivisiblePairing`. -/
noncomputable def longestWeylElement [P.IsRootSystem] : P.weylGroup :=
  P.indivisibleWeylGroupEquiv (TauCeti.longestElement P.indivisiblePairing b)
lemma longestWeylElement_def [P.IsRootSystem] : P.longestWeylElement b =
    P.indivisibleWeylGroupEquiv (TauCeti.longestElement P.indivisiblePairing b) := by
  rw [longestWeylElement]
@[simp, grind =] lemma longestWeylElement_inv [P.IsRootSystem] :
    (P.longestWeylElement b)⁻¹ = P.longestWeylElement b := by
  rw [longestWeylElement_def, ← map_inv, TauCeti.longestElement_inv]
@[simp, grind =] lemma longestWeylElement_sq [P.IsRootSystem] : P.longestWeylElement b ^ 2 = 1 := by
  rw [longestWeylElement_def, ← map_pow, TauCeti.longestElement_sq, map_one]
/-- The longest Weyl element `w₀` negates `η`, `w₀ • η = -η`, for any Weyl-invariant strictly
positive `τ : ι → ℝ`. -/
theorem longestElement_smul_thicknessWeight [P.IsRootSystem] {τ : ι → ℝ}
    (hpos : ∀ i, 0 < τ i) (hinv : ∀ k i, τ (P.reflectionPerm k i) = τ i) :
    P.longestWeylElement b • P.thicknessWeight b τ = -P.thicknessWeight b τ := by
  classical
  let w₀ := P.longestWeylElement b
  have hw₀_symm : P.indivisibleWeylGroupEquiv.symm w₀ =
      TauCeti.longestElement P.indivisiblePairing b :=
    P.indivisibleWeylGroupEquiv.symm_apply_apply _
  have hinter_eq : P.weylSmulFinset w₀ (P.posRootsInd b) ∩ P.negRootFinset (P.posRootsInd b) =
      P.negRootFinset (P.posRootsInd b) := by
    rw [Finset.inter_eq_right]; intro k hk
    obtain ⟨hn_ind, hn_pos⟩ := (P.mem_posRootsInd b).mp (P.mem_negRootFinset.mp hk)
    rw [P.mem_weylSmulFinset, P.mem_posRootsInd]
    let j : P.indivisibleRoots := ⟨P.negRootIdx k, hn_ind⟩
    have hj_pos : j ∈ TauCeti.posRoots P.indivisiblePairing b :=
      (TauCeti.mem_posRoots P.indivisiblePairing b j).mpr hn_pos
    have hneg_img := TauCeti.mapsTo_posRoots_negRoots_longestElement P.indivisiblePairing b hj_pos
    let := P.indivisiblePairing.indexNeg
    have hpos_neg_img : b.IsPos
        (-P.indivisiblePairing.weylGroupToPerm (TauCeti.longestElement P.indivisiblePairing b) j) :=
      (Base.IsPos.neg_iff_not b _).mpr ((TauCeti.mem_negRoots P.indivisiblePairing b _).mp hneg_img)
    have hcoe : ((-P.indivisiblePairing.weylGroupToPerm
          (TauCeti.longestElement P.indivisiblePairing b) j : P.indivisibleRoots) : ι) =
        P.weylGroupToPerm w₀⁻¹ k := by
      have h1 := P.coe_weylGroupToPerm_indivisible_symm w₀ j
      rw [hw₀_symm] at h1
      rw [indexNeg_neg, P.coe_indivisiblePairing_reflectionPerm, ← negRootIdx_def, h1,
        show w₀⁻¹ = w₀ from P.longestWeylElement_inv b]
      dsimp only [j]; rw [negRootIdx_def, negRootIdx_def]
      let := P.indexNeg
      change -(P.weylGroupToPerm w₀ (-k)) = P.weylGroupToPerm w₀ k
      rw [P.weylGroupToPerm_neg, neg_neg]
    rw [← hcoe]
    exact ⟨(-P.indivisiblePairing.weylGroupToPerm
      (TauCeti.longestElement P.indivisiblePairing b) j).2, hpos_neg_img⟩
  have hneg_sum : ∑ k ∈ P.negRootFinset (P.posRootsInd b),
        Real.log (P.effThickness τ k) • P.root k =
      -∑ j ∈ P.posRootsInd b, Real.log (P.effThickness τ j) • P.root j := by
    rw [negRootFinset_def, Finset.sum_map, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.coe_toEmbedding, Function.Involutive.coe_toPerm]
    rw [negRootIdx_def, P.effThickness_reflectionPerm hinv, ← negRootIdx_def,
      P.root_negRootIdx, smul_neg]
  rw [P.weyl_smul_thicknessWeight b hpos hinv w₀, hinter_eq, hneg_sum,
    P.thicknessWeight_eq_indivisible_sum b hpos]
  module
end LemmaOneOneAlgebraic

section LemmaOneOneMetric
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ι]
  (P : RootPairing ι ℝ E E) (b : P.indivisiblePairing.Base)
/-- Thick-building pairing bound (generalizing from `P^+` to `S₀`): under `P.IsThickParam τ`, for
every `λ ∈ P.fundamentalSector b` and every `α ∈ P.posRootsInd b`,
`⟪P.root α, λ⟫_ℝ ≤ 4 * ⟪P.thicknessWeight b τ, λ⟫_ℝ`. -/
theorem inner_root_le_four_mul_inner_thicknessWeight {τ : ι → ℝ} (hτ : P.IsThickParam τ)
    {lam : E} (hlam : lam ∈ P.fundamentalSector b) {i : ι} (hi : i ∈ P.posRootsInd b) :
    ⟪P.root i, lam⟫_ℝ ≤ 4 * ⟪P.thicknessWeight b τ, lam⟫_ℝ := by
  have hlog2 : 1 < 2 * Real.log 2 := by
    have hlt := (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 : ℕ))).mpr
      (by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_pow, Nat.cast_ofNat] at hlt
  have hi_nonneg : 0 ≤ ⟪P.root i, lam⟫_ℝ := P.inner_root_nonneg_of_mem_fundamentalSector hlam hi
  have hsingle : Real.log (P.effThickness τ i) * ⟪P.root i, lam⟫_ℝ ≤
      ∑ j ∈ P.posRootsInd b, Real.log (P.effThickness τ j) * ⟪P.root j, lam⟫_ℝ :=
    Finset.single_le_sum (fun j hj ↦ by
      obtain ⟨hj_ind, -⟩ := (P.mem_posRootsInd b).mp hj
      exact mul_nonneg (Real.log_nonneg (hτ.1.2.2 j (P.mem_indivisibleRoots.mp hj_ind)).le)
        (P.inner_root_nonneg_of_mem_fundamentalSector hlam hj)) hi
  obtain ⟨hi_ind, -⟩ := (P.mem_posRootsInd b).mp hi
  have hlog_ge : Real.log 2 ≤ Real.log (P.effThickness τ i) :=
    Real.log_le_log zero_lt_two (hτ.2 i (P.mem_indivisibleRoots.mp hi_ind))
  have hinner_eq : ⟪P.thicknessWeight b τ, lam⟫_ℝ =
      (1 / 2 : ℝ) * ∑ j ∈ P.posRootsInd b, Real.log (P.effThickness τ j) * ⟪P.root j, lam⟫_ℝ := by
    rw [P.thicknessWeight_eq_indivisible_sum b hτ.1.1, real_inner_smul_left, sum_inner]
    simp_rw [real_inner_smul_left]
  calc
    ⟪P.root i, lam⟫_ℝ ≤ (2 * Real.log 2) * ⟪P.root i, lam⟫_ℝ :=
      le_mul_of_one_le_left hi_nonneg hlog2.le
    _ ≤ (2 * Real.log (P.effThickness τ i)) * ⟪P.root i, lam⟫_ℝ :=
      mul_le_mul_of_nonneg_right (by linarith) hi_nonneg
    _ = 2 * (Real.log (P.effThickness τ i) * ⟪P.root i, lam⟫_ℝ) := by ring
    _ ≤ 2 * ∑ j ∈ P.posRootsInd b, Real.log (P.effThickness τ j) * ⟪P.root j, lam⟫_ℝ :=
      mul_le_mul_of_nonneg_left hsingle zero_le_two
    _ = 4 * ⟪P.thicknessWeight b τ, lam⟫_ℝ := by rw [hinner_eq]; ring
/-- Specialization of `inner_root_le_four_mul_inner_thicknessWeight` to dominant coweights
`λ ∈ P.dominantCoweightCone b`. -/
theorem inner_root_le_four_mul_inner_thicknessWeight_of_mem_dominantCoweightCone {τ : ι → ℝ}
    (hτ : P.IsThickParam τ) {lam : E} (hlam : lam ∈ P.dominantCoweightCone b) {i : ι}
    (hi : i ∈ P.posRootsInd b) :
    ⟪P.root i, lam⟫_ℝ ≤ 4 * ⟪P.thicknessWeight b τ, lam⟫_ℝ :=
  P.inner_root_le_four_mul_inner_thicknessWeight b hτ
    (P.dominantCoweightCone_subset_fundamentalSector b hlam) hi

section CrystallographicEuclidean
variable [P.IsCrystallographic]
/-- Simple-root pairing identity for `η` on a Euclidean crystallographic root pairing: for every
simple root `i ∈ b.support` and Weyl-invariant strictly positive `τ : ι → ℝ`,
`⟪P.thicknessWeight b τ, P.root i.1⟫_ℝ = (1 / 2) * Real.log (P.effThickness τ i.1) *
⟪P.root i.1, P.root i.1⟫_ℝ`. -/
theorem inner_thicknessWeight_simpleRoot (hE : P.IsEuclideanPairing) {τ : ι → ℝ}
    (hpos : ∀ k, 0 < τ k) (hinv : ∀ k j, τ (P.reflectionPerm k j) = τ j)
    {i : P.indivisibleRoots} (hi : i ∈ b.support) :
    ⟪P.thicknessWeight b τ, P.root i.1⟫_ℝ =
      (1 / 2 : ℝ) * Real.log (P.effThickness τ i.1) * ⟪P.root i.1, P.root i.1⟫_ℝ := by
  have horth := hE.inner_reflection_reflection i.1 (P.thicknessWeight b τ) (P.root i.1)
  rw [P.reflection_thicknessWeight_simpleRoot b hpos hinv hi, P.reflection_apply_self,
     inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_left] at horth
  linarith
lemma inner_thicknessWeight_simpleRoot_pos (hE : P.IsEuclideanPairing) {τ : ι → ℝ}
    (hτ : P.IsThicknessParam τ) {i : P.indivisibleRoots} (hi : i ∈ b.support) :
    0 < ⟪P.thicknessWeight b τ, P.root i.1⟫_ℝ := by
  rw [P.inner_thicknessWeight_simpleRoot b hE hτ.1 hτ.2.1 hi]
  have hlog : 0 < Real.log (P.effThickness τ i.1) :=
    Real.log_pos (hτ.2.2 i.1 (P.mem_indivisibleRoots.mp i.2))
  have hnorm : 0 < ⟪P.root i.1, P.root i.1⟫_ℝ :=
    inner_self_ne_zero.mpr (P.ne_zero i.1) |>.lt_of_le' real_inner_self_nonneg
  positivity
/-- For any thickness parameter `τ` on a Euclidean crystallographic root pairing, the thickness
weight `η` lies in the fundamental sector `S₀`. -/
theorem thicknessWeight_mem_fundamentalSector (hE : P.IsEuclideanPairing) {τ : ι → ℝ}
    (hτ : P.IsThicknessParam τ) : P.thicknessWeight b τ ∈ P.fundamentalSector b := by
  rw [mem_fundamentalSector]; intro i hi; rw [real_inner_comm]
  exact (P.inner_thicknessWeight_simpleRoot_pos b hE hτ hi).le
/-- Strict positivity `0 < ⟪η, P.root α⟫_ℝ` on every indivisible positive root `α ∈ Φ^{++}`. -/
theorem inner_thicknessWeight_pos_of_mem_posRootsInd (hE : P.IsEuclideanPairing) {τ : ι → ℝ}
    (hτ : P.IsThicknessParam τ) {j : ι} (hj : j ∈ P.posRootsInd b) :
    0 < ⟪P.thicknessWeight b τ, P.root j⟫_ℝ := by
  obtain ⟨hind, hpos⟩ := (P.mem_posRootsInd b).mp hj
  obtain ⟨f, -, hf⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P.indivisiblePairing b
    ((TauCeti.mem_posRoots P.indivisiblePairing b ⟨j, hind⟩).mpr hpos)
  have hroot : P.root j = ∑ k ∈ b.support, f k • P.root k.1 := by
    simpa only [P.indivisiblePairing_root] using hf
  have hex_pos : ∃ k ∈ b.support, 0 < f k := by
    by_contra hzero; push Not at hzero
    exact P.ne_zero j (hroot.trans (Finset.sum_eq_zero fun k hk ↦
      by simp [Nat.le_zero.mp (hzero k hk)]))
  obtain ⟨k₀, hk₀, hfk₀⟩ := hex_pos
  rw [hroot, inner_sum]; refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right]
    exact mul_nonneg (Nat.cast_nonneg _) (P.inner_thicknessWeight_simpleRoot_pos b hE hτ hk).le
  · rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right]
    exact mul_pos (Nat.cast_pos.mpr hfk₀) (P.inner_thicknessWeight_simpleRoot_pos b hE hτ hk₀)
/-- Strict positivity `0 < ⟪η, P.root α⟫_ℝ` on every positive root `α ∈ Φ^+`. -/
theorem inner_thicknessWeight_pos_of_mem_posRootsAll (hE : P.IsEuclideanPairing) {τ : ι → ℝ}
    (hτ : P.IsThicknessParam τ) {i : ι} (hi : i ∈ P.posRootsAll b) :
    0 < ⟪P.thicknessWeight b τ, P.root i⟫_ℝ := by
  obtain ⟨j, hj, hij | hij⟩ := (P.mem_posRootsAll b).mp hi
  · exact hij ▸ P.inner_thicknessWeight_pos_of_mem_posRootsInd b hE hτ hj
  · rw [hij, real_inner_smul_right]
    exact mul_pos zero_lt_two (P.inner_thicknessWeight_pos_of_mem_posRootsInd b hE hτ hj)
/-- On a crystallographic root system `P` in `E`, `η` lies in the strict interior of the dual cone
of `S₀`: `0 < ⟪η, x⟫_ℝ` for every nonzero `x ∈ P.fundamentalSector b`. -/
theorem inner_thicknessWeight_pos_of_mem_fundamentalSector [P.IsRootSystem] {τ : ι → ℝ}
    (hτ : P.IsThicknessParam τ) {x : E} (hx : x ∈ P.fundamentalSector b) (hne : x ≠ 0) :
    0 < ⟪P.thicknessWeight b τ, x⟫_ℝ := by
  have hex_simple : ∃ i ∈ b.support, 0 < ⟪P.root i.1, x⟫_ℝ := by
    by_contra hall; push Not at hall
    have hspan : span ℝ (P.indivisiblePairing.root '' (b.support : Set P.indivisibleRoots)) = ⊤ :=
      b.span_root_support.trans (IsRootSystem.span_root_eq_top (P := P.indivisiblePairing))
    have hx_orth (y : E) : ⟪y, x⟫_ℝ = 0 := by
      have hy : y ∈ span ℝ (P.indivisiblePairing.root '' (b.support : Set P.indivisibleRoots)) :=
        hspan ▸ trivial
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left,
        h1, h2, add_zero]) (fun _ _ _ h1 ↦ by rw [real_inner_smul_left, h1, mul_zero]) hy
      rintro _ ⟨i, hi, rfl⟩; rw [P.indivisiblePairing_root]
      exact le_antisymm (hall i hi) (hx i hi)
    exact hne (inner_self_eq_zero.mp (hx_orth x))
  obtain ⟨i₀, hi₀, hxi₀⟩ := hex_simple
  have hi₀_mem : i₀.1 ∈ P.posRootsInd b :=
    P.simpleRootsFinset_subset_posRootsInd b ((P.mem_simpleRootsFinset b).mpr ⟨i₀.2, hi₀⟩)
  rw [P.thicknessWeight_eq_indivisible_sum b hτ.1, real_inner_smul_left, sum_inner]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun j hj ↦ ?_) ⟨i₀.1, hi₀_mem, ?_⟩)
  · rw [real_inner_smul_left]; obtain ⟨hj_ind, -⟩ := (P.mem_posRootsInd b).mp hj
    exact mul_nonneg (Real.log_nonneg (hτ.2.2 j (P.mem_indivisibleRoots.mp hj_ind)).le)
      (P.inner_root_nonneg_of_mem_fundamentalSector hx hj)
  · rw [real_inner_smul_left]
    exact mul_pos (Real.log_pos (hτ.2.2 i₀.1 (P.mem_indivisibleRoots.mp i₀.2))) hxi₀
/-- Opposition invariance of the inner product with `η`: for the longest Weyl element `w₀ =
P.longestWeylElement b` of a Euclidean crystallographic root system `P`,
`⟪-(w₀ • λ), η⟫_ℝ = ⟪λ, η⟫_ℝ`. -/
theorem inner_opposition_thicknessWeight [P.IsRootSystem] (hE : P.IsEuclideanPairing) {τ : ι → ℝ}
    (hpos : ∀ i, 0 < τ i) (hinv : ∀ k i, τ (P.reflectionPerm k i) = τ i) (lam : E) :
    ⟪-(P.longestWeylElement b • lam), P.thicknessWeight b τ⟫_ℝ =
      ⟪lam, P.thicknessWeight b τ⟫_ℝ := by
  have hw₀_neg : P.longestWeylElement b • (-P.thicknessWeight b τ) = P.thicknessWeight b τ := by
    have hmap : P.longestWeylElement b • (-P.thicknessWeight b τ) =
        -(P.longestWeylElement b • P.thicknessWeight b τ) :=
      ((P.longestWeylElement b : P.Aut).weightEquiv : E ≃ₗ[ℝ] E).map_neg _
    rw [hmap, P.longestElement_smul_thicknessWeight b hpos hinv, neg_neg]
  calc
    ⟪-(P.longestWeylElement b • lam), P.thicknessWeight b τ⟫_ℝ =
        -⟪P.longestWeylElement b • lam, P.longestWeylElement b • (-P.thicknessWeight b τ)⟫_ℝ := by
      rw [inner_neg_left, hw₀_neg]
    _ = -⟪lam, -P.thicknessWeight b τ⟫_ℝ := by rw [hE.inner_weylGroup_smul]
    _ = ⟪lam, P.thicknessWeight b τ⟫_ℝ := by rw [inner_neg_right, neg_neg]
end CrystallographicEuclidean
end LemmaOneOneMetric

/-! ### 5. Multiplicative Thickness Character `χ₀`, Poincaré Sums, and Shell Cardinalities -/
section ThicknessChar
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ι]
  (P : RootPairing ι ℝ E E) (b : P.indivisiblePairing.Base)
/-- The multiplicative thickness character `χ₀(x) = exp (2 * ⟪x, P.thicknessWeight b τ⟫_ℝ)` on
`E`. -/
noncomputable def thicknessChar (τ : ι → ℝ) (x : E) : ℝ :=
  Real.exp (2 * ⟪x, P.thicknessWeight b τ⟫_ℝ)
lemma thicknessChar_def (τ : ι → ℝ) (x : E) :
    P.thicknessChar b τ x = Real.exp (2 * ⟪x, P.thicknessWeight b τ⟫_ℝ) := by rw [thicknessChar]
@[simp, grind =] lemma thicknessChar_apply (τ : ι → ℝ) (x : E) :
    P.thicknessChar b τ x = Real.exp (2 * ⟪x, P.thicknessWeight b τ⟫_ℝ) := P.thicknessChar_def b τ x
/-- Strict positivity of `thicknessChar`. -/
theorem thicknessChar_pos (τ : ι → ℝ) (x : E) : 0 < P.thicknessChar b τ x := by
  rw [thicknessChar_def]; exact Real.exp_pos _
/-- Normalization `thicknessChar b τ 0 = 1`. -/
lemma thicknessChar_zero (τ : ι → ℝ) : P.thicknessChar b τ 0 = 1 := by
  rw [thicknessChar_def, inner_zero_left, mul_zero, Real.exp_zero]
lemma thicknessChar_add (τ : ι → ℝ) (x y : E) :
    P.thicknessChar b τ (x + y) = P.thicknessChar b τ x * P.thicknessChar b τ y := by
  rw [thicknessChar_def, thicknessChar_def, thicknessChar_def, inner_add_left, mul_add,
    Real.exp_add]
/-- Inversion `thicknessChar b τ (-x) = (thicknessChar b τ x)⁻¹`. -/
lemma thicknessChar_neg (τ : ι → ℝ) (x : E) :
    P.thicknessChar b τ (-x) = (P.thicknessChar b τ x)⁻¹ := by
  rw [thicknessChar_def, thicknessChar_def, inner_neg_left, mul_neg, Real.exp_neg]
lemma thicknessChar_sub (τ : ι → ℝ) (x y : E) :
    P.thicknessChar b τ (x - y) = P.thicknessChar b τ x / P.thicknessChar b τ y := by
  rw [sub_eq_add_neg, thicknessChar_add, thicknessChar_neg, div_eq_mul_inv]
/-- Product-of-powers representation of `χ₀` over all positive roots `Φ^+`:
`χ₀(x) = ∏ α ∈ P.posRootsAll b, τ α ^ ⟪x, P.root α⟫_ℝ` whenever `∀ i, 0 < τ i`. -/
theorem thicknessChar_eq_prod_rpow {τ : ι → ℝ} (hpos : ∀ i, 0 < τ i) (x : E) :
    P.thicknessChar b τ x = ∏ i ∈ P.posRootsAll b, τ i ^ ⟪x, P.root i⟫_ℝ := by
  rw [thicknessChar_def, thicknessWeight_def, real_inner_smul_right, inner_sum]
  have hcancel : 2 * (1 / 2 * ∑ i ∈ P.posRootsAll b, ⟪x, Real.log (τ i) • P.root i⟫_ℝ) =
      ∑ i ∈ P.posRootsAll b, Real.log (τ i) * ⟪x, P.root i⟫_ℝ := by
    simp_rw [real_inner_smul_right]; ring
  rw [hcancel, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ (Real.rpow_def_of_pos (hpos i) _).symm
/-- On a real inner product space, `1 ≤ χ₀(x)` for every `x ∈ S₀` whenever `τ` is a thickness
parameter. -/
theorem thicknessChar_ge_one_of_mem_fundamentalSector {τ : ι → ℝ} (hτ : P.IsThicknessParam τ)
    {x : E} (hx : x ∈ P.fundamentalSector b) : 1 ≤ P.thicknessChar b τ x := by
  rw [thicknessChar_def, Real.one_le_exp_iff]
  have hnonneg : 0 ≤ ⟪x, P.thicknessWeight b τ⟫_ℝ := by
    rw [P.thicknessWeight_eq_indivisible_sum b hτ.1, real_inner_smul_right, inner_sum]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦ ?_)
    rw [real_inner_smul_right, real_inner_comm]
    obtain ⟨hj_ind, -⟩ := (P.mem_posRootsInd b).mp hj
    exact mul_nonneg (Real.log_nonneg (hτ.2.2 j (P.mem_indivisibleRoots.mp hj_ind)).le)
      (P.inner_root_nonneg_of_mem_fundamentalSector hx hj)
  linarith
end ThicknessChar

section PoincareShell
/-- The Poincaré sum `U(q⁻¹) = ∑ w ∈ U, (qW w)⁻¹` of `U : Finset P.weylGroup` with respect to a
length-weight function `qW : P.weylGroup → ℝ`. -/
noncomputable def poincareSum {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (qW : P.weylGroup → ℝ)
    (U : Finset P.weylGroup) : ℝ := ∑ w ∈ U, (qW w)⁻¹
lemma poincareSum_def {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {P : RootPairing ι R M N} (qW : P.weylGroup → ℝ) (U : Finset P.weylGroup) :
    poincareSum qW U = ∑ w ∈ U, (qW w)⁻¹ := by rw [poincareSum]
@[simp, grind =] lemma poincareSum_empty {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (qW : P.weylGroup → ℝ) :
    poincareSum qW (∅ : Finset P.weylGroup) = 0 := by rw [poincareSum_def, Finset.sum_empty]
@[simp, grind =] lemma poincareSum_singleton {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (qW : P.weylGroup → ℝ)
    (w : P.weylGroup) : poincareSum qW {w} = (qW w)⁻¹ := by
  rw [poincareSum_def, Finset.sum_singleton]
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : RootPairing ι ℝ E E)
/-- The stabilizer `W_λ = {w ∈ W | w • λ = λ}` of `λ : E` in `P.weylGroup`, as a `Finset`. -/
noncomputable def weylStabilizer [Finite P.weylGroup] (lam : E) : Finset P.weylGroup :=
  (Set.toFinite {w : P.weylGroup | w • lam = lam}).toFinset
lemma weylStabilizer_def [Finite P.weylGroup] (lam : E) :
    P.weylStabilizer lam = (Set.toFinite {w : P.weylGroup | w • lam = lam}).toFinset := by
  rw [weylStabilizer]
@[simp, grind =] lemma mem_weylStabilizer [Finite P.weylGroup] {lam : E} {w : P.weylGroup} :
    w ∈ P.weylStabilizer lam ↔ w • lam = lam := by
  rw [weylStabilizer_def, Set.Finite.mem_toFinset]; rfl
/-- The identity element `1` lies in `P.weylStabilizer lam`. -/
lemma one_mem_weylStabilizer [Finite P.weylGroup] (lam : E) :
    (1 : P.weylGroup) ∈ P.weylStabilizer lam := by rw [mem_weylStabilizer, one_smul]
/-- Lower and upper bounds `1 ≤ poincareSum qW (P.weylStabilizer lam) ≤ poincareSum qW Finset.univ`
when `qW 1 = 1` and `∀ w, 0 < qW w`. -/
theorem one_le_poincareSum_weylStabilizer_and_le_univ [Fintype P.weylGroup]
    {qW : P.weylGroup → ℝ} (hq1 : qW 1 = 1) (hpos : ∀ w, 0 < qW w) (lam : E) :
    1 ≤ poincareSum qW (P.weylStabilizer lam) ∧
      poincareSum qW (P.weylStabilizer lam) ≤ poincareSum qW Finset.univ := by
  have hnonneg : ∀ w : P.weylGroup, 0 ≤ (qW w)⁻¹ := fun w ↦ inv_nonneg.mpr (hpos w).le
  refine ⟨?_, ?_⟩
  · calc
      (1 : ℝ) = (qW 1)⁻¹ := by rw [hq1, inv_one]
      _ ≤ ∑ w ∈ P.weylStabilizer lam, (qW w)⁻¹ :=
        Finset.single_le_sum (fun w _ ↦ hnonneg w) (P.one_mem_weylStabilizer lam)
      _ = poincareSum qW (P.weylStabilizer lam) := (poincareSum_def _ _).symm
  · rw [poincareSum_def, poincareSum_def]; exact Finset.sum_le_univ_sum_of_nonneg hnonneg
/-- Affine-building shell cardinality functional `N_λ = (W(q⁻¹) / W_λ(q⁻¹)) * χ₀(λ)`. -/
noncomputable def shellCard [Finite ι] [Fintype P.weylGroup] (b : P.indivisiblePairing.Base)
    (τ : ι → ℝ) (qW : P.weylGroup → ℝ) (lam : E) : ℝ :=
  (poincareSum qW Finset.univ / poincareSum qW (P.weylStabilizer lam)) * P.thicknessChar b τ lam
lemma shellCard_def [Finite ι] [Fintype P.weylGroup] (b : P.indivisiblePairing.Base) (τ : ι → ℝ)
    (qW : P.weylGroup → ℝ) (lam : E) : P.shellCard b τ qW lam =
      (poincareSum qW Finset.univ / poincareSum qW (P.weylStabilizer lam)) *
        P.thicknessChar b τ lam := by rw [shellCard]
/-- Non-vanishing guard on the denominator `poincareSum qW (P.weylStabilizer lam)` and two-sided
sandwich `χ₀(λ) ≤ N_λ ≤ W(q⁻¹) * χ₀(λ)` whenever `qW 1 = 1` and `∀ w, 1 ≤ qW w`. -/
theorem thicknessChar_le_shellCard_and_le_poincareSum [Finite ι] [Fintype P.weylGroup]
    (b : P.indivisiblePairing.Base) (τ : ι → ℝ) {qW : P.weylGroup → ℝ} (hq1 : qW 1 = 1)
    (hq_ge : ∀ w, 1 ≤ qW w) (lam : E) :
    0 < poincareSum qW (P.weylStabilizer lam) ∧
      P.thicknessChar b τ lam ≤ P.shellCard b τ qW lam ∧
      P.shellCard b τ qW lam ≤ poincareSum qW Finset.univ * P.thicknessChar b τ lam := by
  have hpos : ∀ w, 0 < qW w := fun w ↦ lt_of_lt_of_le zero_lt_one (hq_ge w)
  obtain ⟨h1le, hle_univ⟩ := P.one_le_poincareSum_weylStabilizer_and_le_univ hq1 hpos lam
  have hden_pos : 0 < poincareSum qW (P.weylStabilizer lam) := lt_of_lt_of_le zero_lt_one h1le
  have hchar_pos : 0 < P.thicknessChar b τ lam := P.thicknessChar_pos b τ lam
  rw [P.shellCard_def b τ qW lam]
  exact ⟨hden_pos, le_mul_of_one_le_left hchar_pos.le ((one_le_div hden_pos).mpr hle_univ),
    mul_le_mul_of_nonneg_right (div_le_self (zero_le_one.trans (h1le.trans hle_univ)) h1le)
      hchar_pos.le⟩
end PoincareShell

/-! ### 6. Domain-Authentic Euclidean `A₁` and `A₂` Witnesses and Source Erratum Counterexample -/
section Witnesses
private noncomputable def eucA1Vec : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => EuclideanSpace.single 0 1 | 1 => -EuclideanSpace.single 0 1
private lemma eucA1Vec_inner (i j : Fin 2) :
    ⟪eucA1Vec i, eucA1Vec j⟫_ℝ = if i = j then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [eucA1Vec]
private lemma eucA1Vec_norm_sq (i : Fin 2) : ‖eucA1Vec i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, eucA1Vec_inner, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
private lemma eucA1Vec_injective : Injective eucA1Vec := by
  intro i j h; by_contra hij
  have h1 := congrArg (fun v ↦ ⟪eucA1Vec i, v⟫_ℝ) h
  rw [eucA1Vec_inner, eucA1Vec_inner] at h1
  simp only [ite_true, ite_eq_right_iff.mpr fun h' ↦ absurd h' hij] at h1; norm_num at h1
/-- Canonical Euclidean `A₁` root pairing on `EuclideanSpace ℝ (Fin 1)` indexed by `Fin 2`. -/
noncomputable def euclideanA1Pairing :
    RootPairing (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  RootPairing.mk'' (innerₗ (EuclideanSpace ℝ (Fin 1))) ⟨eucA1Vec, eucA1Vec_injective⟩
    ⟨fun i ↦ (2 : ℝ) • eucA1Vec i,
      fun _ _ h ↦ eucA1Vec_injective (smul_right_injective _ two_ne_zero h)⟩
    (fun i ↦ by
      change ⟪eucA1Vec i, (2 : ℝ) • eucA1Vec i⟫_ℝ = 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, eucA1Vec_norm_sq, mul_one])
    (by rintro i - ⟨j, rfl⟩; refine ⟨1 - j, ?_⟩
        change eucA1Vec (1 - j) = eucA1Vec j - ⟪eucA1Vec j, (2 : ℝ) • eucA1Vec i⟫_ℝ • eucA1Vec i
        rw [real_inner_smul_right, eucA1Vec_inner]
        fin_cases i <;> fin_cases j <;> simp [eucA1Vec] <;> module)
    (eq_top_iff'.mpr fun x ↦ by
      have hx : x = x 0 • eucA1Vec 0 := by ext k; fin_cases k; simp [eucA1Vec]
      exact hx ▸ smul_mem _ _ (subset_span ⟨0, rfl⟩))
private lemma euclideanA1Pairing_toLinearMap :
    euclideanA1Pairing.toLinearMap = innerₗ (EuclideanSpace ℝ (Fin 1)) := rfl
private lemma euclideanA1Pairing_root (i : Fin 2) : euclideanA1Pairing.root i = eucA1Vec i := rfl
private lemma euclideanA1Pairing_coroot (i : Fin 2) :
    euclideanA1Pairing.coroot i = (2 : ℝ) • eucA1Vec i := rfl
private lemma eucA1_pairing_int (i j : Fin 2) :
    ∃ z : ℤ, (algebraMap ℤ ℝ) z = ⟪eucA1Vec i, (2 : ℝ) • eucA1Vec j⟫_ℝ := by
  refine ⟨if i = j then 2 else -2, ?_⟩
  rw [algebraMap_int_eq, Int.coe_castRingHom, real_inner_smul_right, eucA1Vec_inner]
  split_ifs <;> norm_num
/-- `euclideanA1Pairing` is crystallographic. -/
instance instIsCrystallographicEuclideanA1Pairing : euclideanA1Pairing.IsCrystallographic :=
  ⟨fun i j ↦ by
    obtain ⟨z, hz⟩ := eucA1_pairing_int i j; refine ⟨z, ?_⟩
    rw [← euclideanA1Pairing.root_coroot_eq_pairing, euclideanA1Pairing_toLinearMap,
      innerₗ_apply_apply, euclideanA1Pairing_root, euclideanA1Pairing_coroot]; exact hz⟩
/-- `euclideanA1Pairing` is a root system on `EuclideanSpace ℝ (Fin 1)`. -/
instance instIsRootSystemEuclideanA1Pairing : euclideanA1Pairing.IsRootSystem :=
  isRootSystem_mk'' fun i j ↦ by
    obtain ⟨z, hz⟩ := eucA1_pairing_int i j; refine ⟨z, ?_⟩
    change (z : ℝ) = ⟪eucA1Vec i, (2 : ℝ) • eucA1Vec j⟫_ℝ
    simpa only [algebraMap_int_eq, Int.coe_castRingHom] using hz
/-- `euclideanA1Pairing` is reduced. -/
instance instIsReducedEuclideanA1Pairing : euclideanA1Pairing.IsReduced :=
  ⟨fun i j _ ↦ by
    rw [euclideanA1Pairing_root, euclideanA1Pairing_root]
    fin_cases i <;> fin_cases j <;> simp [eucA1Vec]⟩
/-- `euclideanA1Pairing` is a Euclidean root pairing on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isEuclideanPairing_euclideanA1Pairing : euclideanA1Pairing.IsEuclideanPairing :=
  ⟨rfl, fun i ↦ by
    rw [euclideanA1Pairing_coroot, euclideanA1Pairing_root, eucA1Vec_norm_sq, div_one]⟩
private lemma mem_indivisibleRoots_euclideanA1 (i : Fin 2) :
    i ∈ euclideanA1Pairing.indivisibleRoots := by
  rw [euclideanA1Pairing.isReduced_iff_indivisibleRoots_eq_univ.mp inferInstance]; trivial
/-- Standard base `{0}` of `euclideanA1Pairing.indivisiblePairing`. -/
noncomputable def euclideanA1Base : euclideanA1Pairing.indivisiblePairing.Base :=
  let e : Fin 1 → euclideanA1Pairing.indivisibleRoots :=
    fun _ ↦ ⟨0, mem_indivisibleRoots_euclideanA1 0⟩
  have he : Injective e := fun a b _ ↦ Subsingleton.elim a b
  have hli_fam : LinearIndependent ℝ (euclideanA1Pairing.indivisiblePairing.root ∘ e) :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      fin_cases i; rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hg
      exact (smul_eq_zero.mp hg).resolve_right (euclideanA1Pairing.indivisiblePairing.ne_zero (e 0))
  have hli := TauCeti.linearIndepOn_simpleSupport he _ hli_fam
  have : Fintype euclideanA1Pairing.indivisibleRoots := Fintype.ofFinite _
  { support := TauCeti.simpleSupport he
    linearIndepOn_root := hli
    linearIndepOn_coroot := euclideanA1Pairing.indivisiblePairing.linearIndepOn_coroot_iff.mpr hli
    root_mem_or_neg_mem := fun ⟨k, _⟩ ↦ by
      have hm : eucA1Vec 0 ∈ AddSubmonoid.closure
          (euclideanA1Pairing.indivisiblePairing.root '' TauCeti.simpleSupport he) :=
        AddSubmonoid.subset_closure ⟨e 0, (TauCeti.mem_simpleSupport he).mpr ⟨0, rfl⟩,
          euclideanA1Pairing.indivisiblePairing_root _⟩
      rw [euclideanA1Pairing.indivisiblePairing_root, euclideanA1Pairing_root]
      fin_cases k <;> [exact .inl hm; exact .inr (by simpa [eucA1Vec] using hm)]
    coroot_mem_or_neg_mem := fun ⟨k, _⟩ ↦ by
      have hc : (2 : ℝ) • eucA1Vec 0 ∈ AddSubmonoid.closure
          (euclideanA1Pairing.indivisiblePairing.coroot '' TauCeti.simpleSupport he) :=
        AddSubmonoid.subset_closure ⟨e 0, (TauCeti.mem_simpleSupport he).mpr ⟨0, rfl⟩,
          euclideanA1Pairing.indivisiblePairing_coroot _⟩
      rw [euclideanA1Pairing.indivisiblePairing_coroot, euclideanA1Pairing_coroot]
      fin_cases k <;> [exact .inl hc; exact .inr (by simpa [eucA1Vec] using hc)] }
/-- Domain-authentic positive and negative witnesses on Euclidean `A₁`: `EuclideanSpace ℝ (Fin 1)`
is `Nontrivial`, constant `τ ≡ 2` satisfies `IsThickParam` (hence `IsThicknessParam`), and constant
`τ ≡ 1` fails `IsThicknessParam`. -/
theorem exists_isThickParam_and_not_isThicknessParam_euclideanA1 :
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      euclideanA1Pairing.IsThickParam (fun _ ↦ 2) ∧
      ¬ euclideanA1Pairing.IsThicknessParam (fun _ ↦ 1) := by
  have hunm (i : Fin 2) : euclideanA1Pairing.IsUnmultipliableRoot i := by
    have h := euclideanA1Pairing.isReduced_iff_unmultipliableRoots_eq_univ.mp inferInstance
    exact euclideanA1Pairing.mem_unmultipliableRoots.mp (h ▸ mem_univ i)
  refine ⟨⟨eucA1Vec 0, 0, euclideanA1Pairing.ne_zero 0⟩, ?_, ?_⟩
  · refine ⟨⟨fun _ ↦ zero_lt_two, fun _ _ ↦ rfl, fun i _ ↦ ?_⟩, fun i _ ↦ ?_⟩
    · rw [euclideanA1Pairing.effThickness_of_isUnmultipliableRoot _ (hunm i)]; norm_num
    · rw [euclideanA1Pairing.effThickness_of_isUnmultipliableRoot _ (hunm i)]
  · intro h1
    have hlt := h1.2.2 0 (euclideanA1Pairing.mem_indivisibleRoots.mp
      (mem_indivisibleRoots_euclideanA1 0))
    rw [euclideanA1Pairing.effThickness_of_isUnmultipliableRoot _ (hunm 0)] at hlt
    exact lt_irrefl 1 hlt
private noncomputable def eucA2Simple0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable def eucA2Simple1 : EuclideanSpace ℝ (Fin 2) :=
  (-1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (Real.sqrt 3 / 2) • EuclideanSpace.single 1 1
private noncomputable def eucA2Vec : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => eucA2Simple0 | 1 => eucA2Simple1 | 2 => eucA2Simple0 + eucA2Simple1
  | 3 => -eucA2Simple0 | 4 => -eucA2Simple1 | 5 => -(eucA2Simple0 + eucA2Simple1)
private lemma eucA2Simple_inners :
    ⟪eucA2Simple0, eucA2Simple0⟫_ℝ = 1 ∧ ⟪eucA2Simple0, eucA2Simple1⟫_ℝ = -1 / 2 ∧
      ⟪eucA2Simple1, eucA2Simple0⟫_ℝ = -1 / 2 ∧ ⟪eucA2Simple1, eucA2Simple1⟫_ℝ = 1 := by
  have h00 : ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.single 0 1⟫_ℝ = 1 := by simp
  have h01 : ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.single 1 1⟫_ℝ = 0 := by simp [EuclideanSpace.inner_single_left]
  have h10 : ⟪(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.single 0 1⟫_ℝ = 0 := by simp [EuclideanSpace.inner_single_left]
  have h11 : ⟪(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.single 1 1⟫_ℝ = 1 := by simp
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  refine ⟨h00, ?_, ?_, ?_⟩
  · simp only [eucA2Simple0, eucA2Simple1, inner_add_right, real_inner_smul_right, h00, h01]; ring
  · simp only [eucA2Simple0, eucA2Simple1, inner_add_left, real_inner_smul_left, h00, h10]; ring
  · simp only [eucA2Simple1, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h00, h01, h10, h11]
    calc (-1 / 2) * (-1 / 2 * 1) + (-1 / 2) * (Real.sqrt 3 / 2 * 0) +
          (Real.sqrt 3 / 2 * (-1 / 2 * 0) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * 1))
        = 1 / 4 + (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
      _ = 1 := by rw [hsq]; norm_num
private lemma eucA2Vec_norm_sq (i : Fin 6) : ‖eucA2Vec i‖ ^ 2 = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := eucA2Simple_inners; rw [← real_inner_self_eq_norm_sq]
  fin_cases i <;>
    simp only [eucA2Vec, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      h00, h01, h10, h11] <;> norm_num
private lemma eucA2Simple_indep {a b : ℝ} (hab : a • eucA2Simple0 + b • eucA2Simple1 = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := eucA2Simple_inners
  have eq0 : ⟪eucA2Simple0, a • eucA2Simple0 + b • eucA2Simple1⟫_ℝ = 0 := by
    rw [hab, inner_zero_right]
  have eq1 : ⟪eucA2Simple1, a • eucA2Simple0 + b • eucA2Simple1⟫_ℝ = 0 := by
    rw [hab, inner_zero_right]
  simp only [inner_add_right, real_inner_smul_right, h00, h01, h10, h11] at eq0 eq1
  exact ⟨by linarith, by linarith⟩
private lemma eucA2Vec_injective : Injective eucA2Vec := by
  have hcoord (i : Fin 6) :
      eucA2Vec i 0 = (![1, -1 / 2, 1 / 2, -1, 1 / 2, -1 / 2] : Fin 6 → ℝ) i ∧
      eucA2Vec i 1 = (Real.sqrt 3 / 2) * (![0, 1, 1, 0, -1, -1] : Fin 6 → ℝ) i := by
    fin_cases i <;> simp [eucA2Vec, eucA2Simple0, eucA2Simple1] <;> ring
  intro i j hij
  have h0 := (hcoord i).1.symm.trans ((congrArg (fun v ↦ v 0) hij).trans (hcoord j).1)
  have h1 := (hcoord i).2.symm.trans ((congrArg (fun v ↦ v 1) hij).trans (hcoord j).2)
  have hne : Real.sqrt 3 / 2 ≠ 0 := div_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)) two_ne_zero
  have h1' := mul_left_cancel₀ hne h1
  fin_cases i <;> fin_cases j <;> simp at h0 h1' ⊢ <;> linarith
private def eucA2ReflIdx : Fin 6 → Fin 6 → Fin 6
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 5 | 0, 5 => 4
  | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 1 | 1, 5 => 3
  | 2, 0 => 4 | 2, 1 => 3 | 2, 2 => 5 | 2, 3 => 1 | 2, 4 => 0 | 2, 5 => 2
  | 3, j => match j with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | 5 => 4
  | 4, j => match j with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
  | 5, j => match j with | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 0 | 5 => 2
private lemma eucA2_preReflection (i j : Fin 6) :
    Module.preReflection (eucA2Vec i)
      ((innerₗ (EuclideanSpace ℝ (Fin 2))).flip ((2 : ℝ) • eucA2Vec i)) (eucA2Vec j) =
      eucA2Vec (eucA2ReflIdx i j) := by
  obtain ⟨h00, h01, h10, h11⟩ := eucA2Simple_inners
  simp only [Module.preReflection_apply, LinearMap.flip_apply, innerₗ_apply_apply,
    real_inner_smul_right]
  fin_cases i <;> fin_cases j <;>
    simp only [eucA2Vec, eucA2ReflIdx, inner_add_left, inner_add_right, inner_neg_left,
      inner_neg_right, h00, h01, h10, h11] <;> module
/-- Canonical unit-root Euclidean `A₂` root pairing on `EuclideanSpace ℝ (Fin 2)` indexed by
`Fin 6`. -/
noncomputable def euclideanA2Pairing :
    RootPairing (Fin 6) ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  RootPairing.mk'' (innerₗ (EuclideanSpace ℝ (Fin 2))) ⟨eucA2Vec, eucA2Vec_injective⟩
    ⟨fun i ↦ (2 : ℝ) • eucA2Vec i,
      fun _ _ h ↦ eucA2Vec_injective (smul_right_injective _ two_ne_zero h)⟩
    (fun i ↦ by
      change ⟪eucA2Vec i, (2 : ℝ) • eucA2Vec i⟫_ℝ = 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, eucA2Vec_norm_sq, mul_one])
    (by rintro i - ⟨j, rfl⟩; exact ⟨eucA2ReflIdx i j, (eucA2_preReflection i j).symm⟩)
    (eq_top_iff'.mpr fun x ↦ by
      have h1 : EuclideanSpace.single 1 (1 : ℝ) =
          (2 / Real.sqrt 3) • (eucA2Simple1 + (1 / 2 : ℝ) • eucA2Simple0) := by
        have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        ext k; fin_cases k <;> simp [eucA2Simple0, eucA2Simple1]
        field_simp; ring
      have hx : x = x 0 • eucA2Simple0 + x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
        ext k; fin_cases k <;> simp [eucA2Simple0]
      have hs0 : eucA2Simple0 ∈ span ℝ (range eucA2Vec) := subset_span ⟨0, rfl⟩
      have hs1 : eucA2Simple1 ∈ span ℝ (range eucA2Vec) := subset_span ⟨1, rfl⟩
      rw [hx, h1]
      exact add_mem (smul_mem _ _ hs0)
        (smul_mem _ _ (smul_mem _ _ (add_mem hs1 (smul_mem _ _ hs0)))))
private lemma euclideanA2Pairing_toLinearMap :
    euclideanA2Pairing.toLinearMap = innerₗ (EuclideanSpace ℝ (Fin 2)) := rfl
private lemma euclideanA2Pairing_root (i : Fin 6) : euclideanA2Pairing.root i = eucA2Vec i := rfl
private lemma euclideanA2Pairing_coroot (i : Fin 6) :
    euclideanA2Pairing.coroot i = (2 : ℝ) • eucA2Vec i := rfl
private lemma euclideanA2Pairing_reflectionPerm (i j : Fin 6) :
    euclideanA2Pairing.reflectionPerm i j = eucA2ReflIdx i j := by
  apply euclideanA2Pairing.root.injective
  rw [euclideanA2Pairing.root_reflectionPerm]; exact eucA2_preReflection i j
private def eucA2PairingInt : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => 1 | 0, 3 => -2 | 0, 4 => 1 | 0, 5 => -1
  | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => -2 | 1, 5 => -1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => -1 | 2, 4 => -1 | 2, 5 => -2
  | 3, 0 => -2 | 3, 1 => 1 | 3, 2 => -1 | 3, 3 => 2 | 3, 4 => -1 | 3, 5 => 1
  | 4, 0 => 1 | 4, 1 => -2 | 4, 2 => -1 | 4, 3 => -1 | 4, 4 => 2 | 4, 5 => 1
  | 5, 0 => -1 | 5, 1 => -1 | 5, 2 => -2 | 5, 3 => 1 | 5, 4 => 1 | 5, 5 => 2
private lemma eucA2_inner_coroot_int (i j : Fin 6) :
    (algebraMap ℤ ℝ) (eucA2PairingInt i j) = ⟪eucA2Vec i, (2 : ℝ) • eucA2Vec j⟫_ℝ := by
  obtain ⟨h00, h01, h10, h11⟩ := eucA2Simple_inners
  rw [algebraMap_int_eq, Int.coe_castRingHom, real_inner_smul_right]
  fin_cases i <;> fin_cases j <;>
    simp only [eucA2Vec, eucA2PairingInt, inner_add_left, inner_add_right, inner_neg_left,
      inner_neg_right, h00, h01, h10, h11] <;> norm_num
/-- `euclideanA2Pairing` is crystallographic. -/
instance instIsCrystallographicEuclideanA2Pairing : euclideanA2Pairing.IsCrystallographic :=
  ⟨fun i j ↦ ⟨eucA2PairingInt i j, by
    rw [← euclideanA2Pairing.root_coroot_eq_pairing, euclideanA2Pairing_toLinearMap,
      innerₗ_apply_apply, euclideanA2Pairing_root, euclideanA2Pairing_coroot]
    exact eucA2_inner_coroot_int i j⟩⟩
/-- `euclideanA2Pairing` is a root system on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsRootSystemEuclideanA2Pairing : euclideanA2Pairing.IsRootSystem :=
  isRootSystem_mk'' fun i j ↦ ⟨eucA2PairingInt i j, by
    change (eucA2PairingInt i j : ℝ) = ⟪eucA2Vec i, (2 : ℝ) • eucA2Vec j⟫_ℝ
    simpa only [algebraMap_int_eq, Int.coe_castRingHom] using eucA2_inner_coroot_int i j⟩
/-- `euclideanA2Pairing` is reduced. -/
instance instIsReducedEuclideanA2Pairing : euclideanA2Pairing.IsReduced :=
  ⟨fun i j hdep ↦ by
    have hnot : ¬ ∀ c : ℝ, c • euclideanA2Pairing.root i ≠ euclideanA2Pairing.root j :=
      (LinearIndependent.pair_iff' (euclideanA2Pairing.ne_zero i)).not.mp
        (by simpa [LinearIndepOn] using hdep)
    push Not at hnot; obtain ⟨c, hc⟩ := hnot
    have hsq : c ^ 2 = 1 := by
      have := congrArg (fun v ↦ ‖v‖ ^ 2) hc
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, euclideanA2Pairing_root,
        euclideanA2Pairing_root, eucA2Vec_norm_sq, eucA2Vec_norm_sq, mul_one] at this
      exact this
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact .inl (by simpa using hc)
    · rw [neg_one_smul, neg_eq_iff_eq_neg] at hc; exact .inr hc⟩
/-- `euclideanA2Pairing` is a Euclidean root pairing on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isEuclideanPairing_euclideanA2Pairing : euclideanA2Pairing.IsEuclideanPairing :=
  ⟨rfl, fun i ↦ by
    rw [euclideanA2Pairing_coroot, euclideanA2Pairing_root, eucA2Vec_norm_sq, div_one]⟩
private lemma mem_indivisibleRoots_euclideanA2 (i : Fin 6) :
    i ∈ euclideanA2Pairing.indivisibleRoots := by
  rw [euclideanA2Pairing.isReduced_iff_indivisibleRoots_eq_univ.mp inferInstance]; trivial
private def eucA2SimpleIdx (a : Fin 2) : euclideanA2Pairing.indivisibleRoots :=
  ⟨⟨a.1, by omega⟩, mem_indivisibleRoots_euclideanA2 _⟩
private lemma eucA2SimpleIdx_injective : Injective eucA2SimpleIdx :=
  fun _ _ hab ↦ Fin.ext (congrArg (fun x ↦ x.1.1) hab)
/-- Standard simple base `{0, 1}` of `euclideanA2Pairing.indivisiblePairing`. -/
noncomputable def euclideanA2Base : euclideanA2Pairing.indivisiblePairing.Base :=
  have hli_fam : LinearIndependent ℝ
      (euclideanA2Pairing.indivisiblePairing.root ∘ eucA2SimpleIdx) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_; rw [Fin.sum_univ_two] at hg
    obtain ⟨hg0, hg1⟩ := eucA2Simple_indep
      (by simpa [eucA2SimpleIdx, euclideanA2Pairing_root, eucA2Vec] using hg)
    fin_cases i <;> assumption
  have hli := TauCeti.linearIndepOn_simpleSupport eucA2SimpleIdx_injective _ hli_fam
  have : Fintype euclideanA2Pairing.indivisibleRoots := Fintype.ofFinite _
  have hm0 : eucA2Simple0 ∈ AddSubmonoid.closure
      (euclideanA2Pairing.indivisiblePairing.root ''
        TauCeti.simpleSupport eucA2SimpleIdx_injective) :=
    AddSubmonoid.subset_closure ⟨eucA2SimpleIdx 0,
      (TauCeti.mem_simpleSupport eucA2SimpleIdx_injective).mpr ⟨0, rfl⟩,
      euclideanA2Pairing.indivisiblePairing_root _⟩
  have hm1 : eucA2Simple1 ∈ AddSubmonoid.closure
      (euclideanA2Pairing.indivisiblePairing.root ''
        TauCeti.simpleSupport eucA2SimpleIdx_injective) :=
    AddSubmonoid.subset_closure ⟨eucA2SimpleIdx 1,
      (TauCeti.mem_simpleSupport eucA2SimpleIdx_injective).mpr ⟨1, rfl⟩,
      euclideanA2Pairing.indivisiblePairing_root _⟩
  have hc0 : (2 : ℝ) • eucA2Simple0 ∈ AddSubmonoid.closure
      (euclideanA2Pairing.indivisiblePairing.coroot ''
        TauCeti.simpleSupport eucA2SimpleIdx_injective) :=
    AddSubmonoid.subset_closure ⟨eucA2SimpleIdx 0,
      (TauCeti.mem_simpleSupport eucA2SimpleIdx_injective).mpr ⟨0, rfl⟩,
      euclideanA2Pairing.indivisiblePairing_coroot _⟩
  have hc1 : (2 : ℝ) • eucA2Simple1 ∈ AddSubmonoid.closure
      (euclideanA2Pairing.indivisiblePairing.coroot ''
        TauCeti.simpleSupport eucA2SimpleIdx_injective) :=
    AddSubmonoid.subset_closure ⟨eucA2SimpleIdx 1,
      (TauCeti.mem_simpleSupport eucA2SimpleIdx_injective).mpr ⟨1, rfl⟩,
      euclideanA2Pairing.indivisiblePairing_coroot _⟩
  { support := TauCeti.simpleSupport eucA2SimpleIdx_injective
    linearIndepOn_root := hli
    linearIndepOn_coroot := euclideanA2Pairing.indivisiblePairing.linearIndepOn_coroot_iff.mpr hli
    root_mem_or_neg_mem := fun ⟨k, _⟩ ↦ by
      rw [euclideanA2Pairing.indivisiblePairing_root, euclideanA2Pairing_root]
      fin_cases k <;> [exact .inl hm0; exact .inl hm1; exact .inl (add_mem hm0 hm1);
        exact .inr (by simpa [eucA2Vec] using hm0); exact .inr (by simpa [eucA2Vec] using hm1);
        exact .inr (by simpa [eucA2Vec] using add_mem hm0 hm1)]
    coroot_mem_or_neg_mem := fun ⟨k, _⟩ ↦ by
      rw [euclideanA2Pairing.indivisiblePairing_coroot, euclideanA2Pairing_coroot]
      fin_cases k <;> [exact .inl hc0; exact .inl hc1;
        exact .inl (by simpa [eucA2Vec, smul_add] using add_mem hc0 hc1);
        exact .inr (by simpa [eucA2Vec] using hc0); exact .inr (by simpa [eucA2Vec] using hc1);
        exact .inr (by simpa [eucA2Vec, smul_add] using add_mem hc0 hc1)] }
private lemma posRootsInd_euclideanA2 :
    euclideanA2Pairing.posRootsInd euclideanA2Base = {0, 1, 2} := by
  have hs0 : eucA2SimpleIdx 0 ∈ euclideanA2Base.support :=
    (TauCeti.mem_simpleSupport eucA2SimpleIdx_injective).mpr ⟨0, rfl⟩
  have hs1 : eucA2SimpleIdx 1 ∈ euclideanA2Base.support :=
    (TauCeti.mem_simpleSupport eucA2SimpleIdx_injective).mpr ⟨1, rfl⟩
  have h0 : (0 : Fin 6) ∈ euclideanA2Pairing.posRootsInd euclideanA2Base :=
    euclideanA2Pairing.simpleRootsFinset_subset_posRootsInd euclideanA2Base
      ((euclideanA2Pairing.mem_simpleRootsFinset euclideanA2Base).mpr ⟨(eucA2SimpleIdx 0).2, hs0⟩)
  have h1 : (1 : Fin 6) ∈ euclideanA2Pairing.posRootsInd euclideanA2Base :=
    euclideanA2Pairing.simpleRootsFinset_subset_posRootsInd euclideanA2Base
      ((euclideanA2Pairing.mem_simpleRootsFinset euclideanA2Base).mpr ⟨(eucA2SimpleIdx 1).2, hs1⟩)
  have h2 : (2 : Fin 6) ∈ euclideanA2Pairing.posRootsInd euclideanA2Base := by
    rw [euclideanA2Pairing.mem_posRootsInd]
    refine ⟨mem_indivisibleRoots_euclideanA2 2,
      (euclideanA2Base.isPos_of_mem_support hs0).add (euclideanA2Base.isPos_of_mem_support hs1) ?_⟩
    rw [euclideanA2Pairing.indivisiblePairing_root, euclideanA2Pairing.indivisiblePairing_root,
      euclideanA2Pairing.indivisiblePairing_root, euclideanA2Pairing_root,
      euclideanA2Pairing_root, euclideanA2Pairing_root]; rfl
  have hnot_neg {k m : Fin 6} (hm : m ∈ euclideanA2Pairing.posRootsInd euclideanA2Base)
      (hneg : euclideanA2Pairing.negRootIdx k = m) :
      k ∉ euclideanA2Pairing.posRootsInd euclideanA2Base := by
    intro hk
    obtain ⟨hk_ind, hk_pos⟩ := (euclideanA2Pairing.mem_posRootsInd euclideanA2Base).mp hk
    obtain ⟨hm_ind, hm_pos⟩ := (euclideanA2Pairing.mem_posRootsInd euclideanA2Base).mp hm
    let := euclideanA2Pairing.indivisiblePairing.indexNeg
    have heq : (⟨m, hm_ind⟩ : euclideanA2Pairing.indivisibleRoots) = -⟨k, hk_ind⟩ := by
      apply Subtype.ext
      rw [indexNeg_neg, euclideanA2Pairing.coe_indivisiblePairing_reflectionPerm, ← negRootIdx_def,
        hneg]
    rw [heq, Base.IsPos.neg_iff_not] at hm_pos; exact hm_pos hk_pos
  have h3 := hnot_neg (k := 3) h0 (by rw [negRootIdx_def, euclideanA2Pairing_reflectionPerm]; rfl)
  have h4 := hnot_neg (k := 4) h1 (by rw [negRootIdx_def, euclideanA2Pairing_reflectionPerm]; rfl)
  have h5 := hnot_neg (k := 5) h2 (by rw [negRootIdx_def, euclideanA2Pairing_reflectionPerm]; rfl)
  ext k; fin_cases k <;> simp [h0, h1, h2, h3, h4, h5]
/-- Constant `τ ≡ 2` on `euclideanA2Pairing` satisfies `IsThickParam`. -/
theorem isThickParam_two_euclideanA2 : euclideanA2Pairing.IsThickParam (fun _ ↦ 2) := by
  have hunm (i : Fin 6) : euclideanA2Pairing.IsUnmultipliableRoot i := by
    have h := euclideanA2Pairing.isReduced_iff_unmultipliableRoots_eq_univ.mp inferInstance
    exact euclideanA2Pairing.mem_unmultipliableRoots.mp (h ▸ mem_univ i)
  refine ⟨⟨fun _ ↦ zero_lt_two, fun _ _ ↦ rfl, fun i _ ↦ ?_⟩, fun i _ ↦ ?_⟩
  · rw [euclideanA2Pairing.effThickness_of_isUnmultipliableRoot _ (hunm i)]; norm_num
  · rw [euclideanA2Pairing.effThickness_of_isUnmultipliableRoot _ (hunm i)]
/-- Counterexample in Euclidean type `A₂` (`Nontrivial (EuclideanSpace ℝ (Fin 2))`) with thick
building parameter `τ ≡ 2` and Coxeter element `w = r₀ * r₁`: the un-repaired shift formula summing
over `(w⁻¹ • Φ^{++}) ∩ (-Φ^{++})` fails (`w • η ≠ η + ∑_{α ∈ (w⁻¹ • Φ^{++}) ∩ (-Φ^{++})} ...`),
whereas the repaired formula summing over `(w • Φ^{++}) ∩ (-Φ^{++})` holds identically. -/
theorem exists_counterexample_inv_weyl_smul_thicknessWeight_euclideanA2 :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      euclideanA2Pairing.IsThickParam (fun _ ↦ 2) ∧
      ∃ w : euclideanA2Pairing.weylGroup,
        w • euclideanA2Pairing.thicknessWeight euclideanA2Base (fun _ ↦ 2) =
          euclideanA2Pairing.thicknessWeight euclideanA2Base (fun _ ↦ 2) +
            ∑ i ∈ euclideanA2Pairing.weylSmulFinset w
                (euclideanA2Pairing.posRootsInd euclideanA2Base) ∩
              euclideanA2Pairing.negRootFinset (euclideanA2Pairing.posRootsInd euclideanA2Base),
              Real.log (euclideanA2Pairing.effThickness (fun _ ↦ 2) i) •
                euclideanA2Pairing.root i ∧
        w • euclideanA2Pairing.thicknessWeight euclideanA2Base (fun _ ↦ 2) ≠
          euclideanA2Pairing.thicknessWeight euclideanA2Base (fun _ ↦ 2) +
            ∑ i ∈ euclideanA2Pairing.weylSmulFinset w⁻¹
                (euclideanA2Pairing.posRootsInd euclideanA2Base) ∩
              euclideanA2Pairing.negRootFinset (euclideanA2Pairing.posRootsInd euclideanA2Base),
              Real.log (euclideanA2Pairing.effThickness (fun _ ↦ 2) i) •
                euclideanA2Pairing.root i := by
  let τ : Fin 6 → ℝ := fun _ ↦ 2
  have hthick := isThickParam_two_euclideanA2
  let w : euclideanA2Pairing.weylGroup :=
    weylGroup.ofIdx euclideanA2Pairing 0 * weylGroup.ofIdx euclideanA2Pairing 1
  have hgood :=
    euclideanA2Pairing.weyl_smul_thicknessWeight euclideanA2Base hthick.1.1 hthick.1.2.1 w
  refine ⟨⟨eucA2Vec 0, 0, euclideanA2Pairing.ne_zero 0⟩, hthick, w, hgood, fun hbad ↦ ?_⟩
  have hsum_eq := add_left_cancel (hgood.symm.trans hbad)
  have hunm (i : Fin 6) : euclideanA2Pairing.IsUnmultipliableRoot i := by
    have h := euclideanA2Pairing.isReduced_iff_unmultipliableRoots_eq_univ.mp inferInstance
    exact euclideanA2Pairing.mem_unmultipliableRoots.mp (h ▸ mem_univ i)
  have heff (i : Fin 6) : euclideanA2Pairing.effThickness τ i = 2 :=
    euclideanA2Pairing.effThickness_of_isUnmultipliableRoot τ (hunm i)
  have hneg_set :
      euclideanA2Pairing.negRootFinset (euclideanA2Pairing.posRootsInd euclideanA2Base) =
        {3, 4, 5} := by
    ext k; rw [euclideanA2Pairing.mem_negRootFinset, posRootsInd_euclideanA2, negRootIdx_def,
      euclideanA2Pairing_reflectionPerm]
    fin_cases k <;> decide
  have hw_set :
      euclideanA2Pairing.weylSmulFinset w (euclideanA2Pairing.posRootsInd euclideanA2Base) ∩
        euclideanA2Pairing.negRootFinset (euclideanA2Pairing.posRootsInd euclideanA2Base) =
        {3, 5} := by
    ext k
    rw [Finset.mem_inter, euclideanA2Pairing.mem_weylSmulFinset, hneg_set, posRootsInd_euclideanA2]
    have hperm : euclideanA2Pairing.weylGroupToPerm w⁻¹ k = eucA2ReflIdx 1 (eucA2ReflIdx 0 k) := by
      rw [show w⁻¹ = weylGroup.ofIdx euclideanA2Pairing 1 * weylGroup.ofIdx euclideanA2Pairing 0 by
            simp [w, mul_inv_rev, weylGroup.ofIdx_inv_eq],
        map_mul, Equiv.Perm.mul_apply, euclideanA2Pairing.weylGroupToPerm_ofIdx_apply,
        euclideanA2Pairing.weylGroupToPerm_ofIdx_apply, euclideanA2Pairing_reflectionPerm,
        euclideanA2Pairing_reflectionPerm]
    rw [hperm]; fin_cases k <;> decide
  have hwinv_set :
      euclideanA2Pairing.weylSmulFinset w⁻¹ (euclideanA2Pairing.posRootsInd euclideanA2Base) ∩
        euclideanA2Pairing.negRootFinset (euclideanA2Pairing.posRootsInd euclideanA2Base) =
        {4, 5} := by
    ext k; rw [Finset.mem_inter, euclideanA2Pairing.mem_weylSmulFinset, inv_inv, hneg_set,
      posRootsInd_euclideanA2]
    have hperm : euclideanA2Pairing.weylGroupToPerm w k = eucA2ReflIdx 0 (eucA2ReflIdx 1 k) := by
      rw [map_mul, Equiv.Perm.mul_apply, euclideanA2Pairing.weylGroupToPerm_ofIdx_apply,
        euclideanA2Pairing.weylGroupToPerm_ofIdx_apply, euclideanA2Pairing_reflectionPerm,
        euclideanA2Pairing_reflectionPerm]
    rw [hperm]; fin_cases k <;> decide
  change ∑ i ∈ _, Real.log (euclideanA2Pairing.effThickness τ i) • euclideanA2Pairing.root i =
      ∑ i ∈ _, Real.log (euclideanA2Pairing.effThickness τ i) • euclideanA2Pairing.root i at hsum_eq
  rw [hw_set, hwinv_set] at hsum_eq
  simp only [Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
    Finset.sum_singleton, heff, euclideanA2Pairing_root] at hsum_eq
  have h34 : (3 : Fin 6) = 4 := eucA2Vec_injective (smul_right_injective _
    (Real.log_pos one_lt_two).ne' (add_right_cancel hsum_eq))
  norm_num at h34
end Witnesses
end RootPairing
