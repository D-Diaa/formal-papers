/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AdditionDeletion
public import PaperLib.Geometry.HyperplaneArrangement.BraidGraph

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Affine Shi Arrangements, Deleted Shi Arrangements, and Prefix-Shift Deformations

Defines the affine Shi arrangement `shiArrangement K ℓ` and the deleted Shi arrangement
`deletedShiArrangement K G` for a simple graph `G : SimpleGraph (Fin ℓ)` over an arbitrary ring
(and field `K`), establishes coordinate-permutation transport for orientation-preserving vertex
permutations, and proves via nested Addition–Deletion induction that the prefix-shift deformation
`shiPrefixDeform K G d p` is inductively free with explicit exponents `shiPrefixExponents G d p`
for every right-closed graph `G : SimpleGraph (Fin n)` over a field `K` of characteristic zero.

## Main declarations

- **Affine arrangements**: `ShiIndex`, `shiArrangement`, `isNonzeroAffine_shiArrangement`,
  `DeletedShiIndex`, `deletedShiArrangement`, `isNonzeroAffine_deletedShiArrangement`.
- **Coned hyperplanes & base cases**: `shiShiftForm`, `shiInfHyperplane`, `shiShiftHyperplane`,
  `mem_coneCoord_deletedShiArrangement_iff`, `coneCoord_deletedShiArrangement_top`,
  `isInductivelyFree_coneCoord_deletedShiArrangement_bot`,
  `exponents_coneCoord_deletedShiArrangement_bot`.
- **Coordinate permutation transport**: `shiPermEquiv`,
  `mapCentral_shiPermEquiv_deletedShiArrangement`.
- **Prefix-shift deformation & inductive freeness**: `shiPrefixDeform`, `mem_shiPrefixDeform_iff`,
  `shiPrefixExponents`, `isInductivelyFree_and_exponents_shiPrefixDeform`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective)

/-! ### 1. Affine Shi and deleted Shi arrangements -/

section AffineShi

/-- Index type for the affine Shi arrangement `Shi(ℓ)` in `Fin ℓ → K`. -/
abbrev ShiIndex (ℓ : ℕ) : Type :=
  {p : Fin ℓ × Fin ℓ // p.1 < p.2} ⊕ {p : Fin ℓ × Fin ℓ // p.1 < p.2}

/-- The affine Shi arrangement `Shi(ℓ) := {x_i - x_j = 0, x_i - x_j = 1 | 1 ≤ i < j ≤ ℓ}`. -/
def shiArrangement (K : Type*) [Ring K] (ℓ : ℕ) :
    ShiIndex ℓ → ((Fin ℓ → K) →ₗ[K] K) × K
  | Sum.inl p => (braidForm K p.1.1 p.1.2, 0)
  | Sum.inr p => (braidForm K p.1.1 p.1.2, 1)

theorem isNonzeroAffine_shiArrangement (K : Type*) [Ring K] [Nontrivial K] (ℓ : ℕ) :
    IsNonzeroAffine (shiArrangement K ℓ) := by
  rw [isNonzeroAffine_def]
  rintro (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩) <;> exact braidForm_ne_zero K hij.ne

/-- Index type for the deleted Shi arrangement `Shi(G)` for a simple graph `G` on `Fin ℓ`. -/
abbrev DeletedShiIndex {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) : Type :=
  {p : Fin ℓ × Fin ℓ // p.1 < p.2} ⊕ {p : Fin ℓ × Fin ℓ // p ∈ G.directedEdges}

/-- The affine deleted Shi arrangement
`Shi(G) := Cox(ℓ) ∪ {x_i - x_j = 1 | (i, j) ∈ G.directedEdges}`. -/
def deletedShiArrangement (K : Type*) [Ring K] {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) :
    DeletedShiIndex G → ((Fin ℓ → K) →ₗ[K] K) × K
  | Sum.inl p => (braidForm K p.1.1 p.1.2, 0)
  | Sum.inr p => (braidForm K p.1.1 p.1.2, 1)

theorem isNonzeroAffine_deletedShiArrangement (K : Type*) [Ring K] [Nontrivial K] {ℓ : ℕ}
    (G : SimpleGraph (Fin ℓ)) : IsNonzeroAffine (deletedShiArrangement K G) := by
  rw [isNonzeroAffine_def]
  rintro (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hp⟩)
  · exact braidForm_ne_zero K hij.ne
  · exact braidForm_ne_zero K (SimpleGraph.mem_directedEdges_iff.mp hp).1.ne

end AffineShi

/-! ### 2. Coned braid-shift hyperplanes and coordinate realization -/

section ShiForms

private lemma proj_mk_eq_of_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (h : x = y) :
    Projectivization.mk K x hx = Projectivization.mk K y hy := by subst h; rfl

private def shiInfForm (K : Type*) [Semiring K] (ℓ : ℕ) : Dual K (Fin (ℓ + 1) → K) :=
  LinearMap.proj (R := K) (φ := fun _ : Fin (ℓ + 1) ↦ K) (Fin.last ℓ)

private lemma shiInfForm_ne_zero (K : Type*) [Semiring K] [Nontrivial K] (ℓ : ℕ) :
    shiInfForm K ℓ ≠ 0 := fun h ↦ by
  simpa [shiInfForm] using LinearMap.congr_fun h (Pi.single (Fin.last ℓ) (1 : K))

/-- Coned shifted braid form `x ↦ x_i - x_j - c * z` on `Fin (ℓ + 1) → K`. -/
def shiShiftForm (K : Type*) [CommRing K] {ℓ : ℕ} (i j : Fin ℓ) (c : K) :
    Dual K (Fin (ℓ + 1) → K) :=
  LinearMap.proj (R := K) (φ := fun _ : Fin (ℓ + 1) ↦ K) i.castSucc -
    LinearMap.proj (R := K) (φ := fun _ : Fin (ℓ + 1) ↦ K) j.castSucc -
    c • LinearMap.proj (R := K) (φ := fun _ : Fin (ℓ + 1) ↦ K) (Fin.last ℓ)

@[simp, grind =] theorem shiShiftForm_apply (K : Type*) [CommRing K] {ℓ : ℕ} (i j : Fin ℓ)
    (c : K) (x : Fin (ℓ + 1) → K) :
    shiShiftForm K i j c x = x i.castSucc - x j.castSucc - c * x (Fin.last ℓ) := by
  rfl

theorem shiShiftForm_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {ℓ : ℕ} {i j : Fin ℓ}
    (hij : i ≠ j) (c : K) : shiShiftForm K i j c ≠ 0 := fun h ↦ by
  have hne : j.castSucc ≠ i.castSucc := fun e ↦ hij (Fin.castSucc_inj.mp e).symm
  have hv := LinearMap.congr_fun h (Pi.single i.castSucc (1 : K))
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hv

/-- The hyperplane `{z = 0}` in `ℙ K (Dual K (Fin (ℓ + 1) → K))`. -/
def shiInfHyperplane (K : Type*) [Field K] (ℓ : ℕ) : ℙ K (Dual K (Fin (ℓ + 1) → K)) :=
  Projectivization.mk K (shiInfForm K ℓ) (shiInfForm_ne_zero K ℓ)

/-- The shifted braid hyperplane `{x_i - x_j - c * z = 0}` (`i ≠ j`). -/
def shiShiftHyperplane (K : Type*) [Field K] {ℓ : ℕ} {i j : Fin ℓ} (hij : i ≠ j) (c : K) :
    ℙ K (Dual K (Fin (ℓ + 1) → K)) :=
  Projectivization.mk K (shiShiftForm K i j c) (shiShiftForm_ne_zero K hij c)

section ShiHypProps
variable {K : Type*} [Field K] {ℓ : ℕ}

@[simp, grind =] theorem mem_shiInfHyperplane_iff {x : Fin (ℓ + 1) → K} :
    x ∈ hyperplane (shiInfHyperplane K ℓ) ↔ x (Fin.last ℓ) = 0 := by
  rw [shiInfHyperplane, hyperplane_mk, LinearMap.mem_ker]; rfl

@[simp, grind =] theorem mem_shiShiftHyperplane_iff {i j : Fin ℓ} (hij : i ≠ j) (c : K)
    {x : Fin (ℓ + 1) → K} :
    x ∈ hyperplane (shiShiftHyperplane K hij c) ↔
      x i.castSucc - x j.castSucc = c * x (Fin.last ℓ) := by
  rw [shiShiftHyperplane, hyperplane_mk, LinearMap.mem_ker, shiShiftForm_apply,
    sub_eq_zero]

theorem shiShiftHyperplane_swap {i j : Fin ℓ} (hij : i ≠ j) (c : K) :
    shiShiftHyperplane K hij.symm (-c) = shiShiftHyperplane K hij c :=
  (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨-1, LinearMap.ext fun x ↦ by
    simp only [LinearMap.smul_apply, shiShiftForm_apply, smul_eq_mul]; ring⟩

theorem shiInfHyperplane_ne_shiShiftHyperplane {i j : Fin ℓ} (hij : i ≠ j) (c : K) :
    shiInfHyperplane K ℓ ≠ shiShiftHyperplane K hij c := fun heq ↦ by
  have h1 : (Pi.single i.castSucc (1 : K) : Fin (ℓ + 1) → K) ∈ hyperplane (shiInfHyperplane K ℓ) :=
    mem_shiInfHyperplane_iff.mpr (Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne' _)
  rw [heq, mem_shiShiftHyperplane_iff] at h1
  have hne : j.castSucc ≠ i.castSucc := fun e ↦ hij (Fin.castSucc_inj.mp e).symm
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1

theorem shiShiftHyperplane_eq_iff_of_lt {i₁ j₁ i₂ j₂ : Fin ℓ} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    {c₁ c₂ : K} :
    shiShiftHyperplane K h₁.ne c₁ = shiShiftHyperplane K h₂.ne c₂ ↔
      i₁ = i₂ ∧ j₁ = j₂ ∧ c₁ = c₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
  have hmem : ∀ k : Fin ℓ, shiShiftForm K i₁ j₁ c₁ (Pi.single k.castSucc 1) ≠ 0 →
      k = i₂ ∨ k = j₂ := fun k hk ↦ by
    by_contra h; push Not at h
    have hv := LinearMap.congr_fun hu (Pi.single k.castSucc (1 : K))
    have hki : i₂.castSucc ≠ k.castSucc := fun e ↦ h.1 (Fin.castSucc_inj.mp e).symm
    have hkj : j₂.castSucc ≠ k.castSucc := fun e ↦ h.2 (Fin.castSucc_inj.mp e).symm
    have hzero : shiShiftForm K i₂ j₂ c₂ (Pi.single k.castSucc 1) = 0 := by
      simp [shiShiftForm_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    rw [LinearMap.smul_apply, hzero, smul_zero] at hv
    exact hk hv.symm
  have hi : i₁ = i₂ ∨ i₁ = j₂ := hmem i₁ (by
    have hne : j₁.castSucc ≠ i₁.castSucc := fun e ↦ h₁.ne' (Fin.castSucc_inj.mp e)
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne])
  have hj : j₁ = i₂ ∨ j₁ = j₂ := hmem j₁ (by
    have hne : i₁.castSucc ≠ j₁.castSucc := fun e ↦ h₁.ne (Fin.castSucc_inj.mp e)
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne])
  have hij : i₁ = i₂ ∧ j₁ = j₂ := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact (h₁.ne rfl).elim | exact (lt_asymm h₁ h₂).elim
  rcases hij with ⟨rfl, rfl⟩
  have hu1 : u = 1 := by
    have hne : j₁.castSucc ≠ i₁.castSucc := fun e ↦ h₁.ne' (Fin.castSucc_inj.mp e)
    have hv := LinearMap.congr_fun hu (Pi.single i₁.castSucc (1 : K))
    simpa [Pi.single_eq_same, Pi.single_eq_of_ne hne] using hv
  have hc : -c₂ = -c₁ := by
    have hv := LinearMap.congr_fun hu (Pi.single (Fin.last ℓ) (1 : K))
    simpa [hu1, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.castSucc_lt_last i₁).ne,
      Pi.single_eq_of_ne (Fin.castSucc_lt_last j₁).ne] using hv
  exact ⟨rfl, rfl, neg_inj.mp hc.symm⟩

private lemma mapDual_snoc_infHyperplane :
    mapDual (snocLinearEquiv K ℓ) (infHyperplane K (Fin ℓ → K)) = shiInfHyperplane K ℓ := by
  apply hyperplane_injective; ext x
  rw [hyperplane_mapDual, Submodule.mem_map_equiv, mem_infHyperplane_iff,
    snocLinearEquiv_symm_apply, mem_shiInfHyperplane_iff]

private lemma mapDual_snoc_coneForm_braid {i j : Fin ℓ} (hij : i ≠ j) (c : K) :
    mapDual (snocLinearEquiv K ℓ)
      (Projectivization.mk K (coneForm (braidForm K i j, c))
        (coneForm_ne_zero (braidForm_ne_zero K hij))) = shiShiftHyperplane K hij c := by
  rw [mapDual_mk, shiShiftHyperplane]
  refine proj_mk_eq_of_eq _ _ (LinearMap.ext fun x ↦ ?_)
  simp [LinearEquiv.dualMap_apply, Fin.init_def]

/-- Explicit membership description of `coneCoord (deletedShiArrangement K G)`. -/
theorem mem_coneCoord_deletedShiArrangement_iff {G : SimpleGraph (Fin ℓ)}
    {H : ℙ K (Dual K (Fin (ℓ + 1) → K))} :
    H ∈ coneCoord (deletedShiArrangement K G) ↔
      H = shiInfHyperplane K ℓ ∨
      (∃ i j : Fin ℓ, ∃ hij : i < j, H = shiShiftHyperplane K hij.ne 0) ∨
      (∃ i j : Fin ℓ, ∃ hij : i < j, G.Adj i j ∧ H = shiShiftHyperplane K hij.ne 1) := by
  rw [coneCoord_def, mem_mapCentral_iff_exists]
  simp only [mem_cone_iff]
  constructor
  · rintro ⟨H₀, rfl | ⟨idx, _, rfl⟩, rfl⟩
    · exact Or.inl mapDual_snoc_infHyperplane
    · rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hp⟩
      · exact Or.inr (Or.inl ⟨i, j, hij, mapDual_snoc_coneForm_braid (K := K) hij.ne 0⟩)
      · rcases SimpleGraph.mem_directedEdges_iff.mp hp with ⟨hij, hadj⟩
        exact Or.inr (Or.inr ⟨i, j, hij, hadj, mapDual_snoc_coneForm_braid (K := K) hij.ne 1⟩)
  · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, hadj, rfl⟩)
    · exact ⟨infHyperplane K (Fin ℓ → K), Or.inl rfl, mapDual_snoc_infHyperplane⟩
    · exact ⟨Projectivization.mk K (coneForm (braidForm K i j, 0))
        (coneForm_ne_zero (braidForm_ne_zero K hij.ne)),
        Or.inr ⟨Sum.inl ⟨(i, j), hij⟩, braidForm_ne_zero K hij.ne, rfl⟩,
        mapDual_snoc_coneForm_braid hij.ne 0⟩
    · exact ⟨Projectivization.mk K (coneForm (braidForm K i j, 1))
        (coneForm_ne_zero (braidForm_ne_zero K hij.ne)),
        Or.inr ⟨Sum.inr ⟨(i, j), SimpleGraph.mem_directedEdges_iff.mpr ⟨hij, hadj⟩⟩,
          braidForm_ne_zero K hij.ne, rfl⟩,
        mapDual_snoc_coneForm_braid hij.ne 1⟩

variable (K) in
/-- `coneCoord (deletedShiArrangement K ⊤) = coneCoord (shiArrangement K ℓ)`. -/
theorem coneCoord_deletedShiArrangement_top (ℓ : ℕ) :
    coneCoord (deletedShiArrangement K (⊤ : SimpleGraph (Fin ℓ))) =
      coneCoord (shiArrangement K ℓ) := by
  ext H; rw [mem_coneCoord_deletedShiArrangement_iff, coneCoord_def, mem_mapCentral_iff_exists]
  simp only [mem_cone_iff, SimpleGraph.top_adj]
  constructor
  · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, _, rfl⟩)
    · exact ⟨infHyperplane K (Fin ℓ → K), Or.inl rfl, mapDual_snoc_infHyperplane⟩
    · exact ⟨_, Or.inr ⟨Sum.inl ⟨(i, j), hij⟩, braidForm_ne_zero K hij.ne, rfl⟩,
        mapDual_snoc_coneForm_braid hij.ne 0⟩
    · exact ⟨_, Or.inr ⟨Sum.inr ⟨(i, j), hij⟩, braidForm_ne_zero K hij.ne, rfl⟩,
        mapDual_snoc_coneForm_braid hij.ne 1⟩
  · rintro ⟨_, rfl | ⟨⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩, _, rfl⟩, rfl⟩
    · exact Or.inl mapDual_snoc_infHyperplane
    · exact Or.inr (Or.inl ⟨i, j, hij, mapDual_snoc_coneForm_braid (K := K) hij.ne 0⟩)
    · exact Or.inr (Or.inr ⟨i, j, hij, hij.ne, mapDual_snoc_coneForm_braid (K := K) hij.ne 1⟩)

variable (K) in
private def idHyperplane : ℙ K (Dual K K) :=
  Projectivization.mk K (LinearMap.id : Dual K K)
    (fun h ↦ one_ne_zero (LinearMap.congr_fun h (1 : K)))

variable (K) in
private lemma cone_deletedShiArrangement_bot_eq (ℓ : ℕ) :
    cone (deletedShiArrangement K (⊥ : SimpleGraph (Fin ℓ))) =
      prodCentral (braidCentral K ℓ) ({idHyperplane K} : Finset (ℙ K (Dual K K))) := by
  ext H; rw [mem_cone_iff, mem_prodCentral_iff]
  simp only [Finset.mem_singleton, mem_braidCentral_iff]
  constructor
  · rintro (rfl | ⟨⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hp⟩, _, rfl⟩)
    · refine Or.inr ⟨idHyperplane K, rfl, hyperplane_injective ?_⟩
      ext ⟨v, z⟩
      simp [hyperplane_inrDual, idHyperplane, hyperplane_mk]
    · refine Or.inl ⟨Projectivization.mk K (braidForm K i j) (braidForm_ne_zero K hij.ne),
        ⟨i, j, hij, rfl⟩, hyperplane_injective ?_⟩
      ext ⟨v, z⟩
      simp [hyperplane_inlDual, hyperplane_mk, deletedShiArrangement]
    · exact absurd (SimpleGraph.mem_directedEdges_iff.mp hp).2 (by simp)
  · rintro (⟨B, ⟨i, j, hij, rfl⟩, rfl⟩ | ⟨_, rfl, rfl⟩)
    · refine Or.inr ⟨Sum.inl ⟨(i, j), hij⟩, braidForm_ne_zero K hij.ne,
        hyperplane_injective ?_⟩
      ext ⟨v, z⟩
      simp [hyperplane_inlDual, hyperplane_mk, deletedShiArrangement]
    · refine Or.inl (hyperplane_injective ?_)
      ext ⟨v, z⟩
      simp [hyperplane_inrDual, idHyperplane, hyperplane_mk]

variable (K) in
/-- `coneCoord (deletedShiArrangement K ⊥)` is inductively free for every `ℓ` and every field `K`.
-/
theorem isInductivelyFree_coneCoord_deletedShiArrangement_bot (ℓ : ℕ) :
    IsInductivelyFree (coneCoord (deletedShiArrangement K (⊥ : SimpleGraph (Fin ℓ)))) := by
  rw [coneCoord_def, isInductivelyFree_mapCentral_iff, cone_deletedShiArrangement_bot_eq]
  have h1 : IsSupersolvable ({idHyperplane K} : Finset (ℙ K (Dual K K))) :=
    isSupersolvable_of_rank_le_two (by rw [rank_singleton]; omega)
  exact (isSupersolvable_prodCentral (isSupersolvable_braidCentral K ℓ) h1).isInductivelyFree

variable (K) in
/-- Exponents of `coneCoord (deletedShiArrangement K ⊥)`: `{1} + {0, 1, ..., ℓ - 1}`. -/
theorem exponents_coneCoord_deletedShiArrangement_bot (ℓ : ℕ) :
    exponents (coneCoord (deletedShiArrangement K (⊥ : SimpleGraph (Fin ℓ)))) =
      {1} + (Finset.range ℓ).val := by
  rw [coneCoord_def, exponents_mapCentral, cone_deletedShiArrangement_bot_eq,
    exponents_prodCentral (isFreeCentral_braidCentral K ℓ) (isFreeCentral_singleton _),
    exponents_singleton, Module.finrank_self, Nat.sub_self, Multiset.replicate_zero, zero_add,
    add_comm]
  congr 1
  cases ℓ with
  | zero =>
    have hempty : braidCentral K 0 = ∅ := by ext H; simp [mem_braidCentral_iff]
    rw [hempty, exponents_empty]; simp
  | succ m =>
    rw [exponents_braidCentral K m]
    have hrange : (Finset.range (m + 1)).val =
        {0} + (Finset.univ : Finset (Fin m)).val.map fun k : Fin m ↦ k.1 + 1 := by
      have h1 : Finset.range (m + 1) =
          insert 0 ((Finset.univ : Finset (Fin m)).image fun k : Fin m ↦ k.1 + 1) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and]
        cases n with
        | zero => simp
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.succ.injEq]
          exact ⟨fun hk ↦ ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, rfl⟩,
            fun ⟨i, hi⟩ ↦ by rw [← hi]; exact Nat.succ_lt_succ i.2⟩
      have h0 : 0 ∉ (Finset.univ : Finset (Fin m)).image fun k : Fin m ↦ k.1 + 1 := by simp
      rw [h1, Finset.insert_val_of_notMem h0, ← Multiset.singleton_add]
      congr 1
      have hinj : Function.Injective (fun k : Fin m ↦ k.1 + 1) := fun _ _ h ↦
        Fin.ext (Nat.succ.inj h)
      exact Finset.image_val_of_injOn (s := Finset.univ) fun a _ b _ h ↦ hinj h
    exact hrange.symm

end ShiHypProps
end ShiForms

/-! ### 3. Coordinate permutation transport -/

section ShiPerm

/-- Linear equivalence on `Fin (ℓ + 1) → K` permuting the first `ℓ` coordinates by `w` and fixing
the coning variable `Fin.last ℓ`. -/
def shiPermEquiv (K : Type*) [Semiring K] {ℓ : ℕ} (w : Equiv.Perm (Fin ℓ)) :
    (Fin (ℓ + 1) → K) ≃ₗ[K] (Fin (ℓ + 1) → K) :=
  LinearEquiv.funCongrLeft K K
    ((finSuccEquivLast (n := ℓ)).trans
      ((Equiv.optionCongr w).trans (finSuccEquivLast (n := ℓ)).symm))

variable {K : Type*} [Field K] {ℓ : ℕ}

@[simp] theorem shiPermEquiv_apply_castSucc {w : Equiv.Perm (Fin ℓ)} (x : Fin (ℓ + 1) → K)
    (i : Fin ℓ) : shiPermEquiv K w x i.castSucc = x (w i).castSucc := by
  simp [shiPermEquiv, LinearEquiv.funCongrLeft_apply]

@[simp] theorem shiPermEquiv_apply_last {w : Equiv.Perm (Fin ℓ)} (x : Fin (ℓ + 1) → K) :
    shiPermEquiv K w x (Fin.last ℓ) = x (Fin.last ℓ) := by
  simp [shiPermEquiv, LinearEquiv.funCongrLeft_apply]

/-- If `w : Equiv.Perm (Fin ℓ)` respects edge orientations of `G`, then `shiPermEquiv K w`
transports `coneCoord (deletedShiArrangement K G)` to
`coneCoord (deletedShiArrangement K (G.comap w.toEmbedding))`. -/
theorem mapCentral_shiPermEquiv_deletedShiArrangement {G : SimpleGraph (Fin ℓ)}
    {w : Equiv.Perm (Fin ℓ)}
    (hord : ∀ ⦃i j : Fin ℓ⦄, w i < w j → G.Adj (w i) (w j) → i < j) :
    mapCentral (shiPermEquiv K w) (coneCoord (deletedShiArrangement K G)) =
      coneCoord (deletedShiArrangement K (G.comap w.toEmbedding)) := by
  have hmap_inf : mapDual (shiPermEquiv K w) (shiInfHyperplane K ℓ) = shiInfHyperplane K ℓ := by
    apply hyperplane_injective; ext x
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, mem_shiInfHyperplane_iff,
      mem_shiInfHyperplane_iff]
    have h := shiPermEquiv_apply_last (w := w) ((shiPermEquiv K w).symm x)
    rw [(shiPermEquiv K w).apply_symm_apply] at h; rw [h]
  have hmap_shift : ∀ {a b : Fin ℓ} (hab : a ≠ b) (c : K),
      mapDual (shiPermEquiv K w) (shiShiftHyperplane K hab c) =
        shiShiftHyperplane K (w.symm.injective.ne hab) c := fun {a b} hab c ↦ by
    apply hyperplane_injective; ext x
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, mem_shiShiftHyperplane_iff,
      mem_shiShiftHyperplane_iff]
    have h1 := shiPermEquiv_apply_castSucc (w := w) ((shiPermEquiv K w).symm x) (w.symm a)
    have h2 := shiPermEquiv_apply_castSucc (w := w) ((shiPermEquiv K w).symm x) (w.symm b)
    have h3 := shiPermEquiv_apply_last (w := w) ((shiPermEquiv K w).symm x)
    rw [(shiPermEquiv K w).apply_symm_apply, w.apply_symm_apply] at h1 h2
    rw [(shiPermEquiv K w).apply_symm_apply] at h3; rw [h1, h2, h3]
  ext H; rw [mem_mapCentral_iff_exists, mem_coneCoord_deletedShiArrangement_iff]
  constructor
  · rintro ⟨H₀, hH₀, rfl⟩
    rcases mem_coneCoord_deletedShiArrangement_iff.mp hH₀ with
      rfl | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, hadj, rfl⟩
    · exact Or.inl hmap_inf
    · rw [hmap_shift]
      rcases lt_or_gt_of_ne (w.symm.injective.ne hab.ne) with hlt | hgt
      · exact Or.inr (Or.inl ⟨w.symm a, w.symm b, hlt, rfl⟩)
      · exact Or.inr (Or.inl ⟨w.symm b, w.symm a, hgt,
          by simpa only [neg_zero] using shiShiftHyperplane_swap (K := K) hgt.ne 0⟩)
    · rw [hmap_shift]
      have hlt : w.symm a < w.symm b :=
        hord (by simpa [w.apply_symm_apply] using hab) (by simpa [w.apply_symm_apply] using hadj)
      exact Or.inr (Or.inr ⟨w.symm a, w.symm b, hlt,
        by change G.Adj (w (w.symm a)) (w (w.symm b)); simpa using hadj, rfl⟩)
  · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, hadj, rfl⟩)
    · exact ⟨shiInfHyperplane K ℓ, mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inl rfl),
        hmap_inf⟩
    · rcases lt_or_gt_of_ne (w.injective.ne hij.ne) with hlt | hgt
      · refine ⟨shiShiftHyperplane K hlt.ne 0,
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inl ⟨w i, w j, hlt, rfl⟩)), ?_⟩
        rw [hmap_shift]; congr 1 <;> simp
      · refine ⟨shiShiftHyperplane K hgt.ne 0,
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inl ⟨w j, w i, hgt, rfl⟩)), ?_⟩
        rw [hmap_shift]
        have heq : shiShiftHyperplane K (w.symm.injective.ne hgt.ne) (0 : K) =
            shiShiftHyperplane K hij.ne.symm 0 := by congr 1 <;> simp
        rw [heq]; simpa only [neg_zero] using shiShiftHyperplane_swap (K := K) hij.ne 0
    · have hlt : w i < w j := by
        rcases lt_trichotomy (w i) (w j) with h | h | h
        · exact h
        · exact (G.ne_of_adj hadj h).elim
        · exact (lt_asymm hij (hord h hadj.symm)).elim
      refine ⟨shiShiftHyperplane K hlt.ne 1,
        mem_coneCoord_deletedShiArrangement_iff.mpr
          (Or.inr (Or.inr ⟨w i, w j, hlt, hadj, rfl⟩)), ?_⟩
      rw [hmap_shift]; congr 1 <;> simp

end ShiPerm

/-! ### 4. Prefix-shift deformation and inductive freeness for right-closed graphs -/

section ShiPrefixDeform
variable {K : Type*} [Field K]

variable (K) in
/-- Step-shift deformation of the braid arrangement on `Fin (n + 1)` with special coordinate `0`,
right-closed graph `G` on `Fin n` (coordinates `1, ..., n`), and shifts `[0, d]` for `k < p` and
`[0, d + 1]` for `k ≥ p` on pairs `(0, k + 1)`. -/
noncomputable def shiPrefixDeform {n : ℕ} (G : SimpleGraph (Fin n))
    (d p : ℕ) : Finset (ℙ K (Dual K (Fin (n + 1 + 1) → K))) := by
  classical
  exact insert (shiInfHyperplane K (n + 1))
    (((Finset.univ : Finset (Fin n)).biUnion fun k ↦
        (Finset.range ((if k.1 < p then d else d + 1) + 1)).image fun c : ℕ ↦
          shiShiftHyperplane K (Fin.succ_ne_zero k).symm (c : K)) ∪
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2).biUnion fun q ↦
        if h : q.1 < q.2 then
          if G.Adj q.1 q.2 then
            {shiShiftHyperplane K ((Fin.succ_injective _).ne h.ne) 0,
             shiShiftHyperplane K ((Fin.succ_injective _).ne h.ne) 1}
          else {shiShiftHyperplane K ((Fin.succ_injective _).ne h.ne) 0}
        else ∅))

theorem mem_shiPrefixDeform_iff {n : ℕ} {G : SimpleGraph (Fin n)} {d p : ℕ}
    {H : ℙ K (Dual K (Fin (n + 1 + 1) → K))} :
    H ∈ shiPrefixDeform K G d p ↔
      H = shiInfHyperplane K (n + 1) ∨
      (∃ k : Fin n, ∃ c : ℕ, c ≤ (if k.1 < p then d else d + 1) ∧
        H = shiShiftHyperplane K (Fin.succ_ne_zero k).symm (c : K)) ∨
      (∃ a b : Fin n, ∃ hab : a < b,
        H = shiShiftHyperplane K ((Fin.succ_injective _).ne hab.ne) 0) ∨
      (∃ a b : Fin n, ∃ hab : a < b, G.Adj a b ∧
        H = shiShiftHyperplane K ((Fin.succ_injective _).ne hab.ne) 1) := by
  classical
  simp only [shiPrefixDeform, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
    Finset.mem_filter, Prod.exists]
  constructor
  · rintro (rfl | ⟨k, c, hc, rfl⟩ | ⟨a, b, hab, hH⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k, c, hc, rfl⟩)
    · rw [dite_eq_left hab] at hH
      split_ifs at hH with hadj
      · rcases Finset.mem_insert.mp hH with rfl | hH
        · exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, rfl⟩))
        · rw [Finset.mem_singleton] at hH
          exact Or.inr (Or.inr (Or.inr ⟨a, b, hab, hadj, hH⟩))
      · rw [Finset.mem_singleton] at hH
        exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, hH⟩))
  · rintro (rfl | ⟨k, c, hc, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, hadj, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k, c, hc, rfl⟩)
    · refine Or.inr (Or.inr ⟨a, b, hab, ?_⟩)
      rw [dite_eq_left hab]; split_ifs <;> simp
    · refine Or.inr (Or.inr ⟨a, b, hab, ?_⟩)
      rw [dite_eq_left hab, ite_eq_left hadj]; simp

/-- Predicted exponent multiset of `shiPrefixDeform K G d p`. -/
noncomputable def shiPrefixExponents {n : ℕ} (G : SimpleGraph (Fin n)) (d p : ℕ) : Multiset ℕ :=
  {0, 1} + (Finset.univ : Finset (Fin n)).val.map fun k : Fin n ↦
    (if k.1 < p then d else d + 1) + (G.lowerNeighborFinset k).card + (n - k.1)

theorem shiPrefixExponents_def {n : ℕ} (G : SimpleGraph (Fin n)) (d p : ℕ) :
    shiPrefixExponents G d p =
      {0, 1} + (Finset.univ : Finset (Fin n)).val.map fun k : Fin n ↦
        (if k.1 < p then d else d + 1) + (G.lowerNeighborFinset k).card + (n - k.1) := by
  rfl

private lemma shiPrefixDeform_succ_zero {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    shiPrefixDeform K G (d + 1) n = shiPrefixDeform K G d 0 := by
  ext H; simp only [mem_shiPrefixDeform_iff, Fin.is_lt, ↓reduceIte, Nat.not_lt_zero]

private lemma shiPrefixExponents_succ_zero {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    shiPrefixExponents G (d + 1) n = shiPrefixExponents G d 0 := by
  simp only [shiPrefixExponents, Fin.is_lt, ↓reduceIte, Nat.not_lt_zero]

private lemma shiPrefixDeform_bot_zero (n : ℕ) :
    shiPrefixDeform K (⊥ : SimpleGraph (Fin n)) 0 n =
      coneCoord (deletedShiArrangement K (⊥ : SimpleGraph (Fin (n + 1)))) := by
  ext H; rw [mem_shiPrefixDeform_iff, mem_coneCoord_deletedShiArrangement_iff]
  simp only [Fin.is_lt, ↓reduceIte, Nat.le_zero, SimpleGraph.bot_adj, false_and, exists_false,
    or_false]
  constructor
  · rintro (rfl | ⟨k, c, rfl, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, k.succ, Fin.succ_pos k, by simp⟩
    · exact Or.inr ⟨a.succ, b.succ, Fin.succ_lt_succ_iff.mpr hab, rfl⟩
  · rintro (rfl | ⟨i, j, hij, rfl⟩)
    · exact Or.inl rfl
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl 0 hij).elim
        | succ b => exact Or.inr (Or.inl ⟨b, 0, rfl, by simp⟩)
      | succ a =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hij).elim
        | succ b => exact Or.inr (Or.inr ⟨a, b, Fin.succ_lt_succ_iff.mp hij, rfl⟩)

private lemma shiPrefixExponents_bot_zero (n : ℕ) :
    shiPrefixExponents (⊥ : SimpleGraph (Fin n)) 0 n = {1} + (Finset.range (n + 1)).val := by
  simp only [shiPrefixExponents, Fin.is_lt, ↓reduceIte, SimpleGraph.lowerNeighborFinset_bot,
    Finset.card_empty, add_zero, zero_add]
  have hrange : (Finset.range (n + 1)).val =
      {0} + (Finset.univ : Finset (Fin n)).val.map fun k : Fin n ↦ n - k.1 := by
    have h1 : Finset.range (n + 1) =
        insert 0 ((Finset.univ : Finset (Fin n)).image fun k : Fin n ↦ n - k.1) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and]
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
        refine ⟨fun hr ↦ ⟨⟨n - (r + 1), by omega⟩, by simp; omega⟩, fun ⟨k, hk⟩ ↦ ?_⟩
        have := k.2; omega
    have h0 : 0 ∉ (Finset.univ : Finset (Fin n)).image fun k : Fin n ↦ n - k.1 := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro k; have := k.2; omega
    rw [h1, Finset.insert_val_of_notMem h0, ← Multiset.singleton_add]
    congr 1
    exact Finset.image_val_of_injOn (s := Finset.univ) fun a _ b _ h ↦
      Fin.ext (by have := a.2; have := b.2; omega)
  rw [hrange, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel

variable (K) in
private noncomputable def shiElimEquiv {n : ℕ} (j : Fin (n + 1)) (c : K) :
    ↥(hyperplane (shiShiftHyperplane K (Fin.succ_ne_zero j).symm c)) ≃ₗ[K]
      (Fin (n + 1 + 1) → K) where
  toFun v := Fin.lastCases (v.1 (Fin.last (n + 1 + 1)))
    (Fin.cases (v.1 (0 : Fin (n + 1 + 1)).castSucc)
      (fun r : Fin n ↦ v.1 (j.succAbove r).succ.castSucc))
  invFun w :=
    ⟨Fin.lastCases (w (Fin.last (n + 1)))
      (Fin.cases (w (0 : Fin (n + 1)).castSucc) (fun k : Fin (n + 1) ↦
        if h : k = j then w (0 : Fin (n + 1)).castSucc - c * w (Fin.last (n + 1))
        else w (Fin.exists_succAbove_eq h).choose.succ.castSucc)), by
      rw [mem_shiShiftHyperplane_iff]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ,
        ↓reduceDIte]
      ring⟩
  map_add' _ _ := funext fun i ↦ by
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases i using Fin.cases with
      | zero => simp only [Pi.add_apply, Submodule.coe_add, Fin.lastCases_castSucc, Fin.cases_zero]
      | succ r =>
        simp only [Pi.add_apply, Submodule.coe_add, Fin.lastCases_castSucc, Fin.cases_succ]
  map_smul' _ _ := funext fun i ↦ by
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases i using Fin.cases with
      | zero =>
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Fin.lastCases_castSucc,
          Fin.cases_zero]
      | succ r =>
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Fin.lastCases_castSucc,
          Fin.cases_succ]
  left_inv v := by
    apply Subtype.ext; funext i
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases i using Fin.cases with
      | zero => simp only [Fin.lastCases_castSucc, Fin.cases_zero]
      | succ k =>
        simp only [Fin.lastCases_castSucc, Fin.cases_succ, Fin.lastCases_last]
        split_ifs with hk
        · subst hk
          have hv := (mem_shiShiftHyperplane_iff (K := K) (hij := (Fin.succ_ne_zero k).symm)
            (c := c)).mp v.2
          rw [Fin.cases_zero, ← hv]; ring
        · rw [(Fin.exists_succAbove_eq hk).choose_spec]
  right_inv w := funext fun i ↦ by
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases i using Fin.cases with
      | zero => simp only [Fin.lastCases_castSucc, Fin.cases_zero]
      | succ r =>
        simp only [Fin.lastCases_castSucc, Fin.cases_succ, j.succAbove_ne r, ↓reduceDIte]
        rw [Fin.succAbove_right_injective (p := j)
          (Fin.exists_succAbove_eq (j.succAbove_ne r)).choose_spec]

private lemma shiElimEquiv_symm_last {n : ℕ} (j : Fin (n + 1)) (c : K) (w : Fin (n + 1 + 1) → K) :
    ((shiElimEquiv K j c).symm w : Fin (n + 1 + 1 + 1) → K) (Fin.last (n + 1 + 1)) =
      w (Fin.last (n + 1)) := by
  simp only [shiElimEquiv, LinearEquiv.coe_symm_mk, Fin.lastCases_last]

private lemma shiElimEquiv_symm_zero {n : ℕ} (j : Fin (n + 1)) (c : K) (w : Fin (n + 1 + 1) → K) :
    ((shiElimEquiv K j c).symm w : Fin (n + 1 + 1 + 1) → K) (0 : Fin (n + 1 + 1)).castSucc =
      w (0 : Fin (n + 1)).castSucc := by
  simp only [shiElimEquiv, LinearEquiv.coe_symm_mk, Fin.lastCases_castSucc, Fin.cases_zero]

private lemma shiElimEquiv_symm_self {n : ℕ} (j : Fin (n + 1)) (c : K) (w : Fin (n + 1 + 1) → K) :
    ((shiElimEquiv K j c).symm w : Fin (n + 1 + 1 + 1) → K) j.succ.castSucc =
      w (0 : Fin (n + 1)).castSucc - c * w (Fin.last (n + 1)) := by
  simp only [shiElimEquiv, LinearEquiv.coe_symm_mk, Fin.lastCases_castSucc, Fin.cases_succ,
    ↓reduceDIte]

private lemma shiElimEquiv_symm_succAbove {n : ℕ} (j : Fin (n + 1)) (c : K) (r : Fin n)
    (w : Fin (n + 1 + 1) → K) :
    ((shiElimEquiv K j c).symm w : Fin (n + 1 + 1 + 1) → K) (j.succAbove r).succ.castSucc =
      w r.succ.castSucc := by
  simp only [shiElimEquiv, LinearEquiv.coe_symm_mk, Fin.lastCases_castSucc, Fin.cases_succ,
    j.succAbove_ne r, ↓reduceDIte]
  rw [Fin.succAbove_right_injective (p := j)
    (Fin.exists_succAbove_eq (j.succAbove_ne r)).choose_spec]

/-- Any upward-closed predicate on `Fin n` is the suffix `{r | p ≤ r.1}` for some `p ≤ n`. -/
theorem exists_suffix_threshold {n : ℕ} (P : Fin n → Prop)
    (hmono : ∀ ⦃a b : Fin n⦄, a < b → P a → P b) :
    ∃ p ≤ n, ∀ r : Fin n, P r ↔ p ≤ r.1 := by
  classical
  by_cases hex : ∃ r : Fin n, P r
  · let S := (Finset.univ : Finset (Fin n)).filter P
    have hS : S.Nonempty := let ⟨r, hr⟩ := hex; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let m := S.min' hS
    refine ⟨m.1, m.2.le, fun r ↦ ⟨fun hr ↦ Finset.min'_le S r (Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, hr⟩), fun hle ↦ ?_⟩⟩
    have hm : P m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    rcases eq_or_lt_of_le (Fin.le_def.mpr hle) with rfl | hlt
    · exact hm
    · exact hmono hlt hm
  · push Not at hex
    exact ⟨n, le_rfl, fun r ↦ ⟨fun h ↦ (hex r h).elim, fun h ↦ absurd r.2 (not_lt_of_ge h)⟩⟩

private lemma shiPrefixDeform_erase_of_lt [CharZero K] {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1 + 1) → K)))] (G : SimpleGraph (Fin n))
    (d p : ℕ) (hp : p < n) :
    let j : Fin n := ⟨p, hp⟩
    let H := shiShiftHyperplane K (Fin.succ_ne_zero j).symm ((d + 1 : ℕ) : K)
    H ∈ shiPrefixDeform K G d p ∧
      (shiPrefixDeform K G d p).erase H = shiPrefixDeform K G d (p + 1) := by
  intro j H
  have hmem : H ∈ shiPrefixDeform K G d p :=
    mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inl ⟨j, d + 1, by simp [j], rfl⟩))
  refine ⟨hmem, ?_⟩
  ext L; rw [Finset.mem_erase, mem_shiPrefixDeform_iff, mem_shiPrefixDeform_iff]
  constructor
  · rintro ⟨hne, rfl | ⟨k, c, hc, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, hadj, rfl⟩⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨k, c, ?_, rfl⟩)
      by_cases hkj : k = j
      · subst hkj
        simp only [j, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self] at hc ⊢
        have hcne : c ≠ d + 1 := fun heq ↦ hne (by simp [H, heq])
        omega
      · have hne' : k.1 ≠ p := fun h ↦ hkj (Fin.ext h)
        by_cases hlt : k.1 < p
        · simpa [hlt, Nat.lt_succ_of_lt hlt] using hc
        · have hlt' : ¬ k.1 < p + 1 := by omega
          simpa [hlt, hlt'] using hc
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, hab, hadj, rfl⟩))
  · rintro (rfl | ⟨k, c, hc, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, hadj, rfl⟩)
    · exact ⟨shiInfHyperplane_ne_shiShiftHyperplane _ _, Or.inl rfl⟩
    · refine ⟨fun heq ↦ ?_, Or.inr (Or.inl ⟨k, c, ?_, rfl⟩)⟩
      · have hEq := (shiShiftHyperplane_eq_iff_of_lt (Fin.succ_pos k) (Fin.succ_pos j)).mp heq
        have hkj : k = j := Fin.succ_injective _ hEq.2.1
        have hcd : c = d + 1 := Nat.cast_injective hEq.2.2
        subst hkj; simp only [j, Nat.lt_succ_self, ↓reduceIte] at hc; omega
      · by_cases hlt : k.1 < p
        · simpa [hlt, Nat.lt_succ_of_lt hlt] using hc
        · by_cases heq : k.1 = p
          · simp only [heq, Nat.lt_succ_self, ↓reduceIte] at hc
            simp only [hlt, ↓reduceIte]; omega
          · have hlt' : ¬ k.1 < p + 1 := by omega
            simpa [hlt, hlt'] using hc
    · refine ⟨fun heq ↦ ?_, Or.inr (Or.inr (Or.inl ⟨a, b, hab, rfl⟩))⟩
      have hEq := (shiShiftHyperplane_eq_iff_of_lt (Fin.succ_lt_succ_iff.mpr hab)
        (Fin.succ_pos j)).mp heq
      exact Fin.succ_ne_zero a hEq.1
    · refine ⟨fun heq ↦ ?_, Or.inr (Or.inr (Or.inr ⟨a, b, hab, hadj, rfl⟩))⟩
      have hEq := (shiShiftHyperplane_eq_iff_of_lt (Fin.succ_lt_succ_iff.mpr hab)
        (Fin.succ_pos j)).mp heq
      exact Fin.succ_ne_zero a hEq.1

private lemma mapCentral_shiElimEquiv_restrict {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (hG : G.IsRightClosed) (d p : ℕ) (hp : p < n + 1) :
    let j : Fin (n + 1) := ⟨p, hp⟩
    let H := shiShiftHyperplane K (Fin.succ_ne_zero j).symm ((d + 1 : ℕ) : K)
    ∃ p' ≤ n,
      (∀ r : Fin n, (j < j.succAbove r ∧ G.Adj j (j.succAbove r)) ↔ p' ≤ r.1) ∧
      mapCentral (shiElimEquiv K j ((d + 1 : ℕ) : K))
        (restrictCentral (shiPrefixDeform K G d p) H) =
        shiPrefixDeform K (G.comap j.succAbove) (d + 1) p' := by
  classical
  intro j H
  have hG' := SimpleGraph.isRightClosed_iff.mp hG
  have hmono : ∀ ⦃r₁ r₂ : Fin n⦄, r₁ < r₂ →
      (j < j.succAbove r₁ ∧ G.Adj j (j.succAbove r₁)) →
      (j < j.succAbove r₂ ∧ G.Adj j (j.succAbove r₂)) := fun r₁ r₂ hlt ⟨hj1, hadj⟩ ↦
    ⟨hj1.trans (Fin.strictMono_succAbove j hlt), hG' hj1 (Fin.strictMono_succAbove j hlt) hadj⟩
  obtain ⟨p', hp'n, hp'iff⟩ := exists_suffix_threshold
    (fun r : Fin n ↦ j < j.succAbove r ∧ G.Adj j (j.succAbove r)) hmono
  refine ⟨p', hp'n, hp'iff, ?_⟩
  set e := shiElimEquiv K j ((d + 1 : ℕ) : K)
  have hmem_map : ∀ L : ℙ K (Dual K (Fin (n + 1 + 1) → K)),
      L ∈ mapCentral e (restrictCentral (shiPrefixDeform K G d p) H) ↔
        ∃ Q ∈ shiPrefixDeform K G d p, Q ≠ H ∧
          ∀ w : Fin (n + 1 + 1) → K, (e.symm w : Fin (n + 1 + 1 + 1) → K) ∈ hyperplane Q ↔
            w ∈ hyperplane L := fun L ↦ by
    rw [mem_mapCentral_iff_exists]
    constructor
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨Q, hQ, hQH, rfl⟩ := mem_restrictCentral_iff.mp hR
      refine ⟨Q, hQ, hQH, fun w ↦ ?_⟩
      rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_restrictPoint,
        Submodule.mem_comap, Submodule.coe_subtype]
    · rintro ⟨Q, hQ, hQH, hiff⟩
      refine ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨Q, hQ, hQH, rfl⟩,
        hyperplane_injective ?_⟩
      ext w
      rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_restrictPoint,
        Submodule.mem_comap, Submodule.coe_subtype]
      exact hiff w
  ext L; rw [hmem_map, mem_shiPrefixDeform_iff]
  constructor
  · rintro ⟨Q, hQ, hQH, hiff⟩
    have hL_eq : ∀ {M : ℙ K (Dual K (Fin (n + 1 + 1) → K))},
        (∀ w, (e.symm w : Fin (n + 1 + 1 + 1) → K) ∈ hyperplane Q ↔ w ∈ hyperplane M) →
        L = M := fun hM ↦ hyperplane_injective (SetLike.ext fun w ↦
          (hiff w).symm.trans (hM w))
    rcases mem_shiPrefixDeform_iff.mp hQ with
      rfl | ⟨k, c, hc, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, hadj, rfl⟩
    · exact Or.inl (hL_eq fun w ↦ by
        simp [e, mem_shiInfHyperplane_iff, shiElimEquiv_symm_last])
    · by_cases hkj : k = j
      · subst hkj
        have hne : ((d + 1 : ℕ) : K) - (c : K) ≠ 0 := by
          intro h0; apply hQH; simp [H, eq_of_sub_eq_zero h0]
        refine Or.inl (hL_eq fun w ↦ ?_)
        rw [mem_shiShiftHyperplane_iff, shiElimEquiv_symm_zero, shiElimEquiv_symm_self,
          shiElimEquiv_symm_last, mem_shiInfHyperplane_iff]
        constructor
        · intro h
          have hmul : (((d + 1 : ℕ) : K) - (c : K)) * w (Fin.last (n + 1)) = 0 := by
            rw [sub_mul]; exact sub_eq_zero.mpr (by simpa [sub_sub_cancel_left] using h)
          exact (mul_eq_zero.mp hmul).resolve_left hne
        · intro hz; rw [hz]; ring
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
        refine Or.inr (Or.inl ⟨r, c, ?_, hL_eq fun w ↦ ?_⟩)
        · have hle : (if (j.succAbove r).1 < p then d else d + 1) ≤
              if r.1 < p' then d + 1 else d + 2 := by split_ifs <;> omega
          exact hc.trans hle
        · rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_zero,
            shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last]
    · by_cases haj : a = j
      · subst haj
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hab.ne'
        refine Or.inr (Or.inl ⟨r, d + 1, ?_, hL_eq fun w ↦ ?_⟩)
        · split_ifs <;> omega
        · rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_self,
            shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last, zero_mul]
          constructor <;> intro h
          · rw [sub_eq_zero] at h; rw [← h]; ring
          · rw [sub_eq_zero]; rw [← h]; ring
      · by_cases hbj : b = j
        · subst hbj
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hab.ne
          refine Or.inr (Or.inl ⟨r, d + 1, ?_, hL_eq fun w ↦ ?_⟩)
          · split_ifs <;> omega
          · rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_self,
              shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last, zero_mul]
            constructor <;> intro h
            · rw [sub_eq_zero] at h; rw [h]; ring
            · rw [sub_eq_zero]; rw [← h]; ring
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq haj
          obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hbj
          have hrs : r < s := (Fin.strictMono_succAbove j).lt_iff_lt.mp hab
          refine Or.inr (Or.inr (Or.inl ⟨r, s, hrs, hL_eq fun w ↦ ?_⟩))
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_succAbove,
            shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last]
    · by_cases haj : a = j
      · subst haj
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hab.ne'
        have hrp' : ¬ r.1 < p' := not_lt_of_ge ((hp'iff r).mp ⟨hab, hadj⟩)
        refine Or.inr (Or.inl ⟨r, d + 2, by simp [hrp'], hL_eq fun w ↦ ?_⟩)
        rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_self,
          shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last]
        have hc : ((d + 2 : ℕ) : K) * w (Fin.last (n + 1)) =
            ((d + 1 : ℕ) : K) * w (Fin.last (n + 1)) + 1 * w (Fin.last (n + 1)) := by
          push_cast; ring
        constructor <;> intro h
        · rw [hc, ← h]; ring
        · rw [hc] at h; rw [← sub_eq_zero] at h ⊢; rw [← h]; ring
      · by_cases hbj : b = j
        · subst hbj
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hab.ne
          refine Or.inr (Or.inl ⟨r, d, ?_, hL_eq fun w ↦ ?_⟩)
          · split_ifs <;> omega
          · rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_self,
              shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last]
            have hc : ((d + 1 : ℕ) : K) * w (Fin.last (n + 1)) =
                (d : K) * w (Fin.last (n + 1)) + 1 * w (Fin.last (n + 1)) := by
              push_cast; ring
            constructor <;> intro h
            · rw [← sub_eq_zero] at h ⊢; rw [hc] at h
              exact neg_eq_zero.mp (by rw [← h]; ring)
            · rw [← sub_eq_zero] at h ⊢; rw [hc]
              exact neg_eq_zero.mp (by rw [← h]; ring)
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq haj
          obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hbj
          have hrs : r < s := (Fin.strictMono_succAbove j).lt_iff_lt.mp hab
          refine Or.inr (Or.inr (Or.inr ⟨r, s, hrs, hadj, hL_eq fun w ↦ ?_⟩))
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_succAbove,
            shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last]
  · rintro (rfl | ⟨r, c, hc, rfl⟩ | ⟨r, s, hrs, rfl⟩ | ⟨r, s, hrs, hadj, rfl⟩)
    · exact ⟨shiInfHyperplane K (n + 1 + 1), mem_shiPrefixDeform_iff.mpr (Or.inl rfl),
        shiInfHyperplane_ne_shiShiftHyperplane _ _, fun w ↦ by
          simp [e, mem_shiInfHyperplane_iff, shiElimEquiv_symm_last]⟩
    · by_cases hcd : c ≤ (if (j.succAbove r).1 < p then d else d + 1)
      · refine ⟨shiShiftHyperplane K (Fin.succ_ne_zero (j.succAbove r)).symm (c : K),
          mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inl ⟨j.succAbove r, c, hcd, rfl⟩)), fun heq ↦ ?_,
          fun w ↦ by rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff,
            shiElimEquiv_symm_zero, shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last]⟩
        have hEq := (shiShiftHyperplane_eq_iff_of_lt (Fin.succ_pos _) (Fin.succ_pos _)).mp heq
        exact j.succAbove_ne r (Fin.succ_injective _ hEq.2.1)
      · by_cases hlt : j.succAbove r < j
        · have hlt' : (j.succAbove r).1 < p := hlt
          simp only [hlt', ↓reduceIte] at hcd
          have hrp' : r.1 < p' := by
            by_contra hge; exact lt_asymm hlt ((hp'iff r).mpr (not_lt.mp hge)).1
          simp only [hrp', ↓reduceIte] at hc
          have hceq : c = d + 1 := by omega
          subst hceq
          refine ⟨shiShiftHyperplane K ((Fin.succ_injective _).ne hlt.ne) 0,
            mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j.succAbove r, j, hlt, rfl⟩))),
            fun heq ↦ Fin.succ_ne_zero _ ((shiShiftHyperplane_eq_iff_of_lt
              (Fin.succ_lt_succ_iff.mpr hlt) (Fin.succ_pos j)).mp heq).1, fun w ↦ ?_⟩
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_succAbove,
            shiElimEquiv_symm_self, shiElimEquiv_symm_last, zero_mul]
          constructor <;> intro h
          · rw [sub_eq_zero] at h; rw [h]; ring
          · rw [sub_eq_zero]; rw [← h]; ring
        · have hgt : j < j.succAbove r := lt_of_le_of_ne (not_lt.mp hlt) (j.succAbove_ne r).symm
          have hge' : ¬ (j.succAbove r).1 < p := not_lt_of_ge hgt.le
          simp only [hge', ↓reduceIte] at hcd
          have hrp' : ¬ r.1 < p' := fun h ↦ by simp only [h, ↓reduceIte] at hc; omega
          have hadj : G.Adj j (j.succAbove r) := ((hp'iff r).mpr (not_lt.mp hrp')).2
          simp only [hrp', ↓reduceIte] at hc
          have hceq : c = d + 2 := by omega
          subst hceq
          refine ⟨shiShiftHyperplane K ((Fin.succ_injective _).ne hgt.ne) 1,
            mem_shiPrefixDeform_iff.mpr
              (Or.inr (Or.inr (Or.inr ⟨j, j.succAbove r, hgt, hadj, rfl⟩))),
            fun heq ↦ Fin.succ_ne_zero _ ((shiShiftHyperplane_eq_iff_of_lt
              (Fin.succ_lt_succ_iff.mpr hgt) (Fin.succ_pos j)).mp heq).1, fun w ↦ ?_⟩
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_self,
            shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last]
          have hc' : ((d + 2 : ℕ) : K) * w (Fin.last (n + 1)) =
              ((d + 1 : ℕ) : K) * w (Fin.last (n + 1)) + 1 * w (Fin.last (n + 1)) := by
            push_cast; ring
          constructor <;> intro h
          · rw [hc', ← h]; ring
          · rw [hc'] at h; rw [← sub_eq_zero] at h ⊢; rw [← h]; ring
    · have hab := Fin.strictMono_succAbove j hrs
      refine ⟨shiShiftHyperplane K ((Fin.succ_injective _).ne hab.ne) 0,
        mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inr (Or.inl ⟨_, _, hab, rfl⟩))),
        fun heq ↦ Fin.succ_ne_zero _ ((shiShiftHyperplane_eq_iff_of_lt
          (Fin.succ_lt_succ_iff.mpr hab) (Fin.succ_pos j)).mp heq).1, fun w ↦ ?_⟩
      rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_succAbove,
        shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last]
    · have hab := Fin.strictMono_succAbove j hrs
      refine ⟨shiShiftHyperplane K ((Fin.succ_injective _).ne hab.ne) 1,
        mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, _, hab, hadj, rfl⟩))),
        fun heq ↦ Fin.succ_ne_zero _ ((shiShiftHyperplane_eq_iff_of_lt
          (Fin.succ_lt_succ_iff.mpr hab) (Fin.succ_pos j)).mp heq).1, fun w ↦ ?_⟩
      rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff, shiElimEquiv_symm_succAbove,
        shiElimEquiv_symm_succAbove, shiElimEquiv_symm_last]

private lemma shiPrefixExponents_step {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (d p p' : ℕ)
    (hp : p < n + 1)
    (hp'iff : ∀ r : Fin n,
      (⟨p, hp⟩ < (⟨p, hp⟩ : Fin (n + 1)).succAbove r ∧
        G.Adj ⟨p, hp⟩ ((⟨p, hp⟩ : Fin (n + 1)).succAbove r)) ↔ p' ≤ r.1) :
    let j : Fin (n + 1) := ⟨p, hp⟩
    shiPrefixExponents G d (p + 1) =
      shiPrefixExponents (G.comap j.succAbove) (d + 1) p' +
        {d + (G.lowerNeighborFinset j).card + (n + 1 - p)} ∧
    shiPrefixExponents G d p =
      shiPrefixExponents (G.comap j.succAbove) (d + 1) p' +
        {(d + 1) + (G.lowerNeighborFinset j).card + (n + 1 - p)} := by
  classical
  intro j
  have huniv : (Finset.univ : Finset (Fin (n + 1))).val =
      j ::ₘ (Finset.univ : Finset (Fin n)).val.map j.succAbove := by
    have h1 : (Finset.univ : Finset (Fin (n + 1))) =
        insert j ((Finset.univ : Finset (Fin n)).image j.succAbove) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      by_cases hkj : k = j
      · exact Or.inl hkj
      · exact Or.inr (Fin.exists_succAbove_eq hkj)
    have hnot : j ∉ (Finset.univ : Finset (Fin n)).image j.succAbove := by simp
    rw [h1, Finset.insert_val_of_notMem hnot,
      Finset.image_val_of_injOn (s := Finset.univ) fun _ _ _ _ h ↦ Fin.succAbove_right_injective h]
  have hcard : ∀ r : Fin n,
      ((G.comap j.succAbove).lowerNeighborFinset r).card =
        if j < j.succAbove r ∧ G.Adj j (j.succAbove r) then
          (G.lowerNeighborFinset (j.succAbove r)).card - 1
        else (G.lowerNeighborFinset (j.succAbove r)).card := fun r ↦ by
    have himg : ((G.comap j.succAbove).lowerNeighborFinset r).image j.succAbove =
        (G.lowerNeighborFinset (j.succAbove r)).erase j := by
      ext x; simp only [Finset.mem_image, SimpleGraph.mem_lowerNeighborFinset_iff, Finset.mem_erase,
        SimpleGraph.comap_adj]
      constructor
      · rintro ⟨u, ⟨hur, hadj⟩, rfl⟩
        exact ⟨j.succAbove_ne u, Fin.strictMono_succAbove j hur, hadj⟩
      · rintro ⟨hxj, hlt, hadj⟩
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hxj
        exact ⟨u, ⟨(Fin.strictMono_succAbove j).lt_iff_lt.mp hlt, hadj⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ (Fin.succAbove_right_injective (p := j)), himg]
    split_ifs with h
    · exact Finset.card_erase_of_mem (SimpleGraph.mem_lowerNeighborFinset_iff.mpr h)
    · rw [Finset.erase_eq_of_notMem fun hm ↦ h (SimpleGraph.mem_lowerNeighborFinset_iff.mp hm)]
  have hterm : ∀ r : Fin n,
      (if (j.succAbove r).1 < p + 1 then d else d + 1) +
          (G.lowerNeighborFinset (j.succAbove r)).card + (n + 1 - (j.succAbove r).1) =
        (if r.1 < p' then d + 1 else d + 2) +
          ((G.comap j.succAbove).lowerNeighborFinset r).card + (n - r.1) := fun r ↦ by
    rw [hcard r]
    by_cases hrp : r.1 < p
    · have hrc : r.castSucc < j := Fin.lt_def.mpr hrp
      have hval : (j.succAbove r).1 = r.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ hrc]; rfl
      have hlt : j.succAbove r < j := Fin.lt_def.mpr (hval ▸ hrp)
      have hnot : ¬ (j < j.succAbove r ∧ G.Adj j (j.succAbove r)) := fun h ↦ lt_asymm hlt h.1
      have hrp' : r.1 < p' := by by_contra hge; exact hnot ((hp'iff r).mpr (not_lt.mp hge))
      rw [hval, ite_eq_left (by omega : r.1 < p + 1), ite_eq_left hrp', ite_eq_right hnot]
      have := r.2; omega
    · have hrc : j ≤ r.castSucc := Fin.le_def.mpr (not_lt.mp hrp)
      have hval : (j.succAbove r).1 = r.1 + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hrc]; rfl
      have hgt : j < j.succAbove r := Fin.lt_def.mpr (by
        change p < (j.succAbove r).1; rw [hval]; omega)
      have hnotlt : ¬ r.1 + 1 < p + 1 := by omega
      by_cases hadj : G.Adj j (j.succAbove r)
      · have hcond : j < j.succAbove r ∧ G.Adj j (j.succAbove r) := ⟨hgt, hadj⟩
        have hrp' : ¬ r.1 < p' := not_lt_of_ge ((hp'iff r).mp hcond)
        have hpos : 1 ≤ (G.lowerNeighborFinset (j.succAbove r)).card :=
          Finset.card_pos.mpr ⟨j, SimpleGraph.mem_lowerNeighborFinset_iff.mpr hcond⟩
        rw [hval, ite_eq_right hnotlt, ite_eq_right hrp', ite_eq_left hcond]; omega
      · have hcond : ¬ (j < j.succAbove r ∧ G.Adj j (j.succAbove r)) := fun h ↦ hadj h.2
        have hrp' : r.1 < p' := by by_contra hge; exact hcond ((hp'iff r).mpr (not_lt.mp hge))
        rw [hval, ite_eq_right hnotlt, ite_eq_left hrp', ite_eq_right hcond]; omega
  have hterm' : ∀ r : Fin n,
      (if (j.succAbove r).1 < p then d else d + 1) =
        if (j.succAbove r).1 < p + 1 then d else d + 1 := fun r ↦ by
    have hne : (j.succAbove r).1 ≠ p := fun h ↦ j.succAbove_ne r (Fin.ext h)
    by_cases h : (j.succAbove r).1 < p
    · simp [h, Nat.lt_succ_of_lt h]
    · have h' : ¬ (j.succAbove r).1 < p + 1 := by omega
      simp [h, h']
  constructor
  · simp only [shiPrefixExponents, huniv, Multiset.map_cons, Multiset.map_map,
      Function.comp_def, j, Nat.lt_succ_self, ↓reduceIte]
    rw [Multiset.map_congr rfl fun r _ ↦ hterm r, ← Multiset.singleton_add]
    abel
  · simp only [shiPrefixExponents, huniv, Multiset.map_cons, Multiset.map_map,
      Function.comp_def, j, Nat.lt_irrefl, ↓reduceIte]
    have hmap : Multiset.map (fun x : Fin n ↦
        (if (j.succAbove x).1 < p then d else d + 1) +
          (G.lowerNeighborFinset (j.succAbove x)).card + (n + 1 - (j.succAbove x).1))
        Finset.univ.val =
        Multiset.map (fun x : Fin n ↦
          (if x.1 < p' then d + 1 else d + 2) +
            ((G.comap j.succAbove).lowerNeighborFinset x).card + (n - x.1)) Finset.univ.val :=
      Multiset.map_congr rfl fun r _ ↦ by rw [hterm' r]; exact hterm r
    rw [hmap, ← Multiset.singleton_add]
    abel

private lemma shiPrefixDeform_swap_min_edge {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsRightClosed)
    (hne : G.directedEdges.Nonempty) :
    ∃ (G' : SimpleGraph (Fin n)) (q : ℕ),
      G'.IsRightClosed ∧ G'.directedEdges.card < G.directedEdges.card ∧ q < n ∧
      (∃ w : Equiv.Perm (Fin (n + 1)),
        mapCentral (shiPermEquiv K w) (shiPrefixDeform K G 0 n) = shiPrefixDeform K G' 0 q) ∧
      shiPrefixExponents G 0 n = shiPrefixExponents G' 0 q := by
  classical
  have hG' := SimpleGraph.isRightClosed_iff.mp hG
  let lefts : Finset (Fin n) := G.directedEdges.image Prod.fst
  have hlefts : lefts.Nonempty := hne.image Prod.fst
  let a₀ : Fin n := lefts.min' hlefts
  obtain ⟨⟨a₀', b₀⟩, hab₀, ha₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem lefts hlefts)
  have ha₀' : a₀' = a₀ := ha₀_eq; subst ha₀'
  have hmin : ∀ a b : Fin n, a < b → G.Adj a b → a₀ ≤ a := fun a b hab hadj ↦
    Finset.min'_le lefts a (Finset.mem_image.mpr
      ⟨(a, b), SimpleGraph.mem_directedEdges_iff.mpr ⟨hab, hadj⟩, rfl⟩)
  have hno_lower : ∀ a : Fin n, a < a₀ → ¬ G.Adj a a₀ := fun a ha hadj ↦
    not_lt_of_ge (hmin a a₀ ha hadj) ha
  have hmono : ∀ ⦃b₁ b₂ : Fin n⦄, b₁ < b₂ → (a₀ < b₁ ∧ G.Adj a₀ b₁) → (a₀ < b₂ ∧ G.Adj a₀ b₂) :=
    fun b₁ b₂ hlt ⟨h1, hadj⟩ ↦ ⟨h1.trans hlt, hG' h1 hlt hadj⟩
  obtain ⟨q, hqn, hqiff⟩ := exists_suffix_threshold (fun b : Fin n ↦ a₀ < b ∧ G.Adj a₀ b) hmono
  have hqlt : q < n := lt_of_le_of_lt ((hqiff b₀).mp (SimpleGraph.mem_directedEdges_iff.mp hab₀))
    b₀.2
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ u ≠ a₀ ∧ v ≠ a₀ ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
      loopless := ⟨fun u ⟨_, _, h⟩ ↦ G.ne_of_adj h rfl⟩ }
  have hG'rc : G'.IsRightClosed :=
    SimpleGraph.isRightClosed_iff.mpr fun a b c hab hbc ⟨ha, _, hadj⟩ ↦
      let hlt : a₀ < a := lt_of_le_of_ne (hmin a b hab hadj) ha.symm
      ⟨ha, (hlt.trans (hab.trans hbc)).ne', hG' hab hbc hadj⟩
  have hG'card : G'.directedEdges.card < G.directedEdges.card := by
    refine Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
    · rcases SimpleGraph.mem_directedEdges_iff.mp hp with ⟨hlt, _, _, hadj⟩
      exact SimpleGraph.mem_directedEdges_iff.mpr ⟨hlt, hadj⟩
    · exact (SimpleGraph.mem_directedEdges_iff.mp (hsub hab₀)).2.1 rfl
  let w : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 a₀.succ
  have hmap_inf : mapDual (shiPermEquiv K w) (shiInfHyperplane K (n + 1)) =
      shiInfHyperplane K (n + 1) := by
    apply hyperplane_injective; ext x
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, mem_shiInfHyperplane_iff,
      mem_shiInfHyperplane_iff]
    have h := shiPermEquiv_apply_last (w := w) ((shiPermEquiv K w).symm x)
    rw [(shiPermEquiv K w).apply_symm_apply] at h; rw [h]
  have hmap_shift : ∀ {u v : Fin (n + 1)} (huv : u ≠ v) (c : K),
      mapDual (shiPermEquiv K w) (shiShiftHyperplane K huv c) =
        shiShiftHyperplane K (w.symm.injective.ne huv) c := fun {u v} huv c ↦ by
    apply hyperplane_injective; ext x
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, mem_shiShiftHyperplane_iff,
      mem_shiShiftHyperplane_iff]
    have h1 := shiPermEquiv_apply_castSucc (w := w) ((shiPermEquiv K w).symm x) (w.symm u)
    have h2 := shiPermEquiv_apply_castSucc (w := w) ((shiPermEquiv K w).symm x) (w.symm v)
    have h3 := shiPermEquiv_apply_last (w := w) ((shiPermEquiv K w).symm x)
    rw [(shiPermEquiv K w).apply_symm_apply, w.apply_symm_apply] at h1 h2
    rw [(shiPermEquiv K w).apply_symm_apply] at h3; rw [h1, h2, h3]
  have hw_symm : w.symm = w := Equiv.symm_swap 0 a₀.succ
  have hmap_eq : mapCentral (shiPermEquiv K w) (shiPrefixDeform K G 0 n) =
      shiPrefixDeform K G' 0 q := by
    ext H; rw [mem_mapCentral_iff_exists, mem_shiPrefixDeform_iff]
    constructor
    · rintro ⟨H₀, hH₀, rfl⟩
      rcases mem_shiPrefixDeform_iff.mp hH₀ with
        rfl | ⟨k, c, hc, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, hadj, rfl⟩
      · exact Or.inl hmap_inf
      · simp only [Fin.is_lt, ↓reduceIte, Nat.le_zero] at hc; subst hc; rw [hmap_shift]
        have hws : w.symm 0 = a₀.succ := by simp [hw_symm, w]
        by_cases hka : k = a₀
        · subst hka
          have hwk : w.symm a₀.succ = 0 := by simp [hw_symm, w]
          refine Or.inr (Or.inl ⟨a₀, 0, by simp, ?_⟩)
          have heq : shiShiftHyperplane K (w.symm.injective.ne (Fin.succ_ne_zero a₀).symm) (0 : K) =
              shiShiftHyperplane K (Fin.succ_ne_zero a₀) 0 := by congr 1
          rw [Nat.cast_zero, heq]
          simpa only [neg_zero] using
            shiShiftHyperplane_swap (K := K) (Fin.succ_ne_zero a₀).symm 0
        · have hwk : w.symm k.succ = k.succ := by
            rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
              (fun h ↦ hka (Fin.succ_injective _ h))
          rcases lt_or_gt_of_ne hka with hlt | hgt
          · refine Or.inr (Or.inr (Or.inl ⟨k, a₀, hlt, ?_⟩))
            have heq : shiShiftHyperplane K (w.symm.injective.ne (Fin.succ_ne_zero k).symm)
                (0 : K) = shiShiftHyperplane K ((Fin.succ_injective _).ne hlt.ne).symm 0 := by
              congr 1
            rw [Nat.cast_zero, heq]
            simpa only [neg_zero] using
              shiShiftHyperplane_swap (K := K) ((Fin.succ_injective _).ne hlt.ne) 0
          · refine Or.inr (Or.inr (Or.inl ⟨a₀, k, hgt, ?_⟩))
            rw [Nat.cast_zero]; congr 1
      · rw [hmap_shift]
        by_cases ha : a = a₀
        · subst ha
          have hwa : w.symm a₀.succ = 0 := by simp [hw_symm, w]
          have hwb : w.symm b.succ = b.succ := by
            rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b)
              (fun h ↦ hab.ne' (Fin.succ_injective _ h))
          exact Or.inr (Or.inl ⟨b, 0, by simp, by rw [Nat.cast_zero]; congr 1⟩)
        · by_cases hb : b = a₀
          · subst hb
            have hwb : w.symm a₀.succ = 0 := by simp [hw_symm, w]
            have hwa : w.symm a.succ = a.succ := by
              rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a)
                (fun h ↦ hab.ne (Fin.succ_injective _ h))
            refine Or.inr (Or.inl ⟨a, 0, by simp, ?_⟩)
            have heq : shiShiftHyperplane K (w.symm.injective.ne ((Fin.succ_injective _).ne hab.ne))
                (0 : K) = shiShiftHyperplane K (Fin.succ_ne_zero a) 0 := by congr 1
            rw [Nat.cast_zero, heq]
            simpa only [neg_zero] using
              shiShiftHyperplane_swap (K := K) (Fin.succ_ne_zero a).symm 0
          · have hwa : w.symm a.succ = a.succ := by
              rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a)
                (fun h ↦ ha (Fin.succ_injective _ h))
            have hwb : w.symm b.succ = b.succ := by
              rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b)
                (fun h ↦ hb (Fin.succ_injective _ h))
            exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, by congr 1⟩))
      · rw [hmap_shift]
        by_cases ha : a = a₀
        · subst ha
          have hwa : w.symm a₀.succ = 0 := by simp [hw_symm, w]
          have hwb : w.symm b.succ = b.succ := by
            rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b)
              (fun h ↦ hab.ne' (Fin.succ_injective _ h))
          have hbq : ¬ b.1 < q := not_lt_of_ge ((hqiff b).mp ⟨hab, hadj⟩)
          exact Or.inr (Or.inl ⟨b, 1, by simp [hbq], by rw [Nat.cast_one]; congr 1⟩)
        · have hlt : a₀ < a := lt_of_le_of_ne (hmin a b hab hadj) (Ne.symm ha)
          have hb : b ≠ a₀ := (hlt.trans hab).ne'
          have hwa : w.symm a.succ = a.succ := by
            rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a)
              (fun h ↦ ha (Fin.succ_injective _ h))
          have hwb : w.symm b.succ = b.succ := by
            rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b)
              (fun h ↦ hb (Fin.succ_injective _ h))
          exact Or.inr (Or.inr (Or.inr ⟨a, b, hab, ⟨ha, hb, hadj⟩, by congr 1⟩))
    · rintro (rfl | ⟨k, c, hc, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, ⟨ha, hb, hadj⟩, rfl⟩)
      · exact ⟨shiInfHyperplane K (n + 1), mem_shiPrefixDeform_iff.mpr (Or.inl rfl), hmap_inf⟩
      · have hle1 : c ≤ 1 := by split_ifs at hc <;> omega
        rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
        · by_cases hka : k = a₀
          · subst hka
            refine ⟨shiShiftHyperplane K (Fin.succ_ne_zero a₀).symm 0,
              mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inl ⟨a₀, 0, by simp, by simp⟩)), ?_⟩
            rw [hmap_shift, Nat.cast_zero]
            have hws : w.symm 0 = a₀.succ := by simp [hw_symm, w]
            have hwk : w.symm a₀.succ = 0 := by simp [hw_symm, w]
            have heq : shiShiftHyperplane K (w.symm.injective.ne (Fin.succ_ne_zero a₀).symm)
                (0 : K) = shiShiftHyperplane K (Fin.succ_ne_zero a₀) 0 := by congr 1
            rw [heq]; simpa only [neg_zero] using
              shiShiftHyperplane_swap (K := K) (Fin.succ_ne_zero a₀).symm 0
          · have hwa : w.symm a₀.succ = 0 := by simp [hw_symm, w]
            have hwk : w.symm k.succ = k.succ := by
              rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
                (fun h ↦ hka (Fin.succ_injective _ h))
            rcases lt_or_gt_of_ne hka with hlt | hgt
            · refine ⟨shiShiftHyperplane K ((Fin.succ_injective _).ne hlt.ne) 0,
                mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inr (Or.inl ⟨k, a₀, hlt, rfl⟩))), ?_⟩
              rw [hmap_shift, Nat.cast_zero]
              have heq : shiShiftHyperplane K (w.symm.injective.ne
                  ((Fin.succ_injective _).ne hlt.ne)) (0 : K) =
                  shiShiftHyperplane K (Fin.succ_ne_zero k) 0 := by congr 1
              rw [heq]; simpa only [neg_zero] using
                shiShiftHyperplane_swap (K := K) (Fin.succ_ne_zero k).symm 0
            · refine ⟨shiShiftHyperplane K ((Fin.succ_injective _).ne hgt.ne) 0,
                mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inr (Or.inl ⟨a₀, k, hgt, rfl⟩))), ?_⟩
              rw [hmap_shift, Nat.cast_zero]; congr 1
        · have hkq : ¬ k.1 < q := fun h ↦ by simp only [h, ↓reduceIte] at hc; omega
          obtain ⟨hlt, hadj⟩ := (hqiff k).mpr (not_lt.mp hkq)
          have hwa : w.symm a₀.succ = 0 := by simp [hw_symm, w]
          have hwk : w.symm k.succ = k.succ := by
            rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
              (fun h ↦ hlt.ne' (Fin.succ_injective _ h))
          refine ⟨shiShiftHyperplane K ((Fin.succ_injective _).ne hlt.ne) 1,
            mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inr (Or.inr ⟨a₀, k, hlt, hadj, rfl⟩))), ?_⟩
          rw [hmap_shift, Nat.cast_one]; congr 1
      · by_cases ha : a = a₀
        · subst ha
          have hws : w.symm 0 = a₀.succ := by simp [hw_symm, w]
          have hwb : w.symm b.succ = b.succ := by
            rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b)
              (fun h ↦ hab.ne' (Fin.succ_injective _ h))
          refine ⟨shiShiftHyperplane K (Fin.succ_ne_zero b).symm 0,
            mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inl ⟨b, 0, by simp, by simp⟩)), ?_⟩
          rw [hmap_shift]; congr 1
        · by_cases hb : b = a₀
          · subst hb
            have hws : w.symm 0 = a₀.succ := by simp [hw_symm, w]
            have hwa : w.symm a.succ = a.succ := by
              rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a)
                (fun h ↦ hab.ne (Fin.succ_injective _ h))
            refine ⟨shiShiftHyperplane K (Fin.succ_ne_zero a).symm 0,
              mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inl ⟨a, 0, by simp, by simp⟩)), ?_⟩
            rw [hmap_shift]
            have heq : shiShiftHyperplane K (w.symm.injective.ne (Fin.succ_ne_zero a).symm)
                (0 : K) = shiShiftHyperplane K ((Fin.succ_injective _).ne hab.ne).symm 0 := by
              congr 1
            rw [heq]; simpa only [neg_zero] using
              shiShiftHyperplane_swap (K := K) ((Fin.succ_injective _).ne hab.ne) 0
          · have hwa : w.symm a.succ = a.succ := by
              rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a)
                (fun h ↦ ha (Fin.succ_injective _ h))
            have hwb : w.symm b.succ = b.succ := by
              rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b)
                (fun h ↦ hb (Fin.succ_injective _ h))
            refine ⟨shiShiftHyperplane K ((Fin.succ_injective _).ne hab.ne) 0,
              mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inr (Or.inl ⟨a, b, hab, rfl⟩))), ?_⟩
            rw [hmap_shift]; congr 1
      · have hwa : w.symm a.succ = a.succ := by
          rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a)
            (fun h ↦ ha (Fin.succ_injective _ h))
        have hwb : w.symm b.succ = b.succ := by
          rw [hw_symm]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b)
            (fun h ↦ hb (Fin.succ_injective _ h))
        refine ⟨shiShiftHyperplane K ((Fin.succ_injective _).ne hab.ne) 1,
          mem_shiPrefixDeform_iff.mpr (Or.inr (Or.inr (Or.inr ⟨a, b, hab, hadj, rfl⟩))), ?_⟩
        rw [hmap_shift]; congr 1
  have hexp : shiPrefixExponents G 0 n = shiPrefixExponents G' 0 q := by
    simp only [shiPrefixExponents, Fin.is_lt, ↓reduceIte, zero_add]
    congr 1; refine Multiset.map_congr rfl fun k _ ↦ ?_
    by_cases hka : k = a₀
    · subst hka
      have h1 : G.lowerNeighborFinset a₀ = ∅ := by
        ext u; simp only [SimpleGraph.mem_lowerNeighborFinset_iff, Finset.notMem_empty, iff_false,
          not_and]; exact hno_lower u
      have h2 : G'.lowerNeighborFinset a₀ = ∅ := by
        ext u; simp [SimpleGraph.mem_lowerNeighborFinset_iff, G']
      have hlt : a₀.1 < q := by
        by_contra hge; exact lt_irrefl a₀ ((hqiff a₀).mpr (not_lt.mp hge)).1
      simp [h1, h2, hlt]
    · have herase : G'.lowerNeighborFinset k = (G.lowerNeighborFinset k).erase a₀ := by
        ext u; simp only [SimpleGraph.mem_lowerNeighborFinset_iff, Finset.mem_erase, G']
        exact ⟨fun ⟨huk, hua, _, hadj⟩ ↦ ⟨hua, huk, hadj⟩,
          fun ⟨hua, huk, hadj⟩ ↦ ⟨huk, hua, hka, hadj⟩⟩
      by_cases hkq : k.1 < q
      · have hnot : a₀ ∉ G.lowerNeighborFinset k := fun hm ↦
          not_lt_of_ge ((hqiff k).mp (SimpleGraph.mem_lowerNeighborFinset_iff.mp hm)) hkq
        rw [herase, Finset.erase_eq_of_notMem hnot, ite_eq_left hkq, zero_add]
      · have hmem : a₀ ∈ G.lowerNeighborFinset k :=
          SimpleGraph.mem_lowerNeighborFinset_iff.mpr ((hqiff k).mpr (not_lt.mp hkq))
        have hpos : 1 ≤ (G.lowerNeighborFinset k).card := Finset.card_pos.mpr ⟨a₀, hmem⟩
        rw [herase, Finset.card_erase_of_mem hmem, ite_eq_right hkq]; omega
  exact ⟨G', q, hG'rc, hG'card, hqlt, ⟨w, hmap_eq⟩, hexp⟩

private lemma shiPrefixDeform_add_step [CharZero K] {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    (hG : G.IsRightClosed) {d p : ℕ} (hplt : p < m + 1)
    (hrec' : IsInductivelyFree (shiPrefixDeform K G d (p + 1)) ∧
      exponents (shiPrefixDeform K G d (p + 1)) = shiPrefixExponents G d (p + 1))
    (ihn : ∀ (G' : SimpleGraph (Fin m)), G'.IsRightClosed → ∀ (d' p' : ℕ), p' ≤ m →
      IsInductivelyFree (shiPrefixDeform K G' d' p') ∧
        exponents (shiPrefixDeform K G' d' p') = shiPrefixExponents G' d' p') :
    IsInductivelyFree (shiPrefixDeform K G d p) ∧
      exponents (shiPrefixDeform K G d p) = shiPrefixExponents G d p := by
  classical
  have hdel := shiPrefixDeform_erase_of_lt (K := K) G d p hplt
  obtain ⟨p', hp'n, hp'iff, hres⟩ := mapCentral_shiElimEquiv_restrict (K := K) hG d p hplt
  have hG'rc : (G.comap (⟨p, hplt⟩ : Fin (m + 1)).succAbove).IsRightClosed :=
    SimpleGraph.isRightClosed_iff.mpr fun _ _ _ hab hbc hadj ↦
      SimpleGraph.isRightClosed_iff.mp hG (Fin.strictMono_succAbove _ hab)
        (Fin.strictMono_succAbove _ hbc) hadj
  have hrec'' := ihn (G.comap (⟨p, hplt⟩ : Fin (m + 1)).succAbove) hG'rc (d + 1) p' hp'n
  rw [← hres, isInductivelyFree_mapCentral_iff, exponents_mapCentral] at hrec''
  have hstep := shiPrefixExponents_step G d p p' hplt hp'iff
  have hIF : IsInductivelyFree (shiPrefixDeform K G d p) := by
    refine IsInductivelyFree.of_erase hdel.1 (hdel.2 ▸ hrec'.1) hrec''.1 ?_
    rw [hdel.2, hrec'.2, hrec''.2, hstep.1]; exact Multiset.le_add_right _ _
  have hExp : exponents (shiPrefixDeform K G d p) = shiPrefixExponents G d p := by
    rw [exponents_of_erase_of_restrict hdel.1 (hdel.2 ▸ hrec'.1.isFreeCentral)
      hrec''.1.isFreeCentral (by rw [hdel.2, hrec'.2, hstep.1]) hrec''.2, hstep.2]
    congr 1; simp only [Multiset.singleton_inj]; omega
  exact ⟨hIF, hExp⟩

/-- Master induction: over any field `K` of characteristic zero, `shiPrefixDeform K G d p` is
inductively free with exponents `shiPrefixExponents G d p` whenever `G` is right-closed and
`p ≤ n`. -/
theorem isInductivelyFree_and_exponents_shiPrefixDeform [CharZero K] :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsRightClosed →
      ∀ (d p : ℕ), p ≤ n →
        IsInductivelyFree (shiPrefixDeform K G d p) ∧
          exponents (shiPrefixDeform K G d p) = shiPrefixExponents G d p := by
  intro n
  induction n with
  | zero =>
    intro G _ d p hp
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero hp; subst hp0
    have hG : G = ⊥ := by ext u; exact Fin.elim0 u
    subst hG
    have hEq : shiPrefixDeform K (⊥ : SimpleGraph (Fin 0)) d 0 =
        coneCoord (deletedShiArrangement K (⊥ : SimpleGraph (Fin 1))) := by
      ext H; rw [mem_shiPrefixDeform_iff, mem_coneCoord_deletedShiArrangement_iff]
      simp only [IsEmpty.exists_iff, or_false]
      refine ⟨Or.inl, ?_⟩
      rintro (rfl | ⟨i, j, hij, _⟩ | ⟨i, j, hij, _, _⟩)
      · rfl
      · omega
      · omega
    rw [hEq, exponents_coneCoord_deletedShiArrangement_bot]
    refine ⟨isInductivelyFree_coneCoord_deletedShiArrangement_bot K 1, ?_⟩
    simp only [shiPrefixExponents, Finset.range_one, Finset.singleton_val, Finset.univ_eq_empty,
      Finset.empty_val, Multiset.map_zero, add_zero, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]
    abel
  | succ m ihn =>
    have haux : ∀ (e : ℕ) (G : SimpleGraph (Fin (m + 1))), G.IsRightClosed →
        G.directedEdges.card = e →
        ∀ (d r p : ℕ), p ≤ m + 1 → m + 1 - p = r →
          IsInductivelyFree (shiPrefixDeform K G d p) ∧
            exponents (shiPrefixDeform K G d p) = shiPrefixExponents G d p := by
      intro e
      induction e using Nat.strongRecOn with
      | ind e ihe =>
        intro G hG he d
        induction d with
        | zero =>
          intro r
          induction r with
          | zero =>
            intro p hp hr
            have hpeq : p = m + 1 := by omega
            subst hpeq
            by_cases hemp : G.directedEdges.Nonempty
            · obtain ⟨G', q, hG'rc, hG'card, hqlt, ⟨w, hmap⟩, hexp⟩ :=
                shiPrefixDeform_swap_min_edge (K := K) hG hemp
              have hrec := ihe G'.directedEdges.card (he ▸ hG'card) G' hG'rc rfl 0 (m + 1 - q) q
                hqlt.le rfl
              rw [← isInductivelyFree_mapCentral_iff (shiPermEquiv K w), hmap,
                ← exponents_mapCentral (shiPermEquiv K w), hmap, hexp]
              exact hrec
            · rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hGbot : G = ⊥ := by
                ext a b; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
                rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
                · have hm : (a, b) ∈ G.directedEdges :=
                    SimpleGraph.mem_directedEdges_iff.mpr ⟨hlt, hadj⟩
                  rw [hemp] at hm; exact Finset.notMem_empty _ hm
                · have hm : (b, a) ∈ G.directedEdges :=
                    SimpleGraph.mem_directedEdges_iff.mpr ⟨hgt, hadj.symm⟩
                  rw [hemp] at hm; exact Finset.notMem_empty _ hm
              subst hGbot
              rw [shiPrefixDeform_bot_zero, shiPrefixExponents_bot_zero,
                exponents_coneCoord_deletedShiArrangement_bot]
              exact ⟨isInductivelyFree_coneCoord_deletedShiArrangement_bot K (m + 2), rfl⟩
          | succ r ihr =>
            intro p hp hr
            exact shiPrefixDeform_add_step hG (by omega) (ihr (p + 1) (by omega) (by omega)) ihn
        | succ d ihd =>
          intro r
          induction r with
          | zero =>
            intro p hp hr
            have hpeq : p = m + 1 := by omega
            subst hpeq
            rw [shiPrefixDeform_succ_zero, shiPrefixExponents_succ_zero]
            exact ihd (m + 1) 0 (Nat.zero_le _) (Nat.sub_zero _)
          | succ r ihr =>
            intro p hp hr
            exact shiPrefixDeform_add_step hG (by omega) (ihr (p + 1) (by omega) (by omega)) ihn
    intro G hG d p hp
    exact haux G.directedEdges.card G hG rfl d (m + 1 - p) p hp rfl

end ShiPrefixDeform

end HyperplaneArrangement
