/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AffineArrangement
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Quotient

import PaperLib.Geometry.HyperplaneArrangement.Basic
import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regions and Deletion–Restriction for Affine Hyperplane Arrangements

Region theory and deletion–restriction under standard Lean axioms for finite real affine
hyperplane arrangements `A : Finset (HyperplaneArrangement.AffineHyperplane ℝ V)`:

- **Arrangement complement, regions, and open convex sign-chambers**: `arrangementComplement`,
  `IsArrangementRegion`, `ArrangementRegion`, `regionSet`, `arrangementRegionCount`,
  `regionSign`, and the open convex sign-chamber partition theorem.
- **Lineality, rank, essentiality, bounded and relatively bounded regions**:
  `arrangementLineality`, `arrangementRank`, `IsEssentialArrangement`,
  `arrangementBoundedRegionCount`, `arrangementRelBoundedRegionCount`, and equivalence of bounded
  and relatively bounded counts for essential arrangements.
- **Affine transport and region deletion–restriction**: affine-equivalence invariance of region
  counts and rank, `CutRegion`, `UncutRegion`, `restrictRegionEquivCut`,
  `arrangementRegionEquivSplit`, and `arrangementRegionCount_eq_add`.
-/

public section

namespace Combinatorics.ZaslavskyWhitneyEdmonds

open HyperplaneArrangement
open Module (finrank)

/-! ### 1. Arrangement complement, regions, lineality, and boundedness -/

section CoreDefs

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The complement `P \ ⋃ H ∈ A, H` of a finite affine hyperplane arrangement `A`. -/
def arrangementComplement (A : Finset (AffineHyperplane ℝ P)) : Set P :=
  (⋃ H ∈ A, (H : Set P))ᶜ

lemma arrangementComplement_def (A : Finset (AffineHyperplane ℝ P)) :
    arrangementComplement A = (⋃ H ∈ A, (H : Set P))ᶜ := by rfl

@[simp, grind =]
theorem mem_arrangementComplement_iff {A : Finset (AffineHyperplane ℝ P)} {p : P} :
    p ∈ arrangementComplement A ↔ ∀ H ∈ A, p ∉ (H : Set P) := by
  simp [arrangementComplement_def]

@[simp]
theorem arrangementComplement_empty :
    arrangementComplement (∅ : Finset (AffineHyperplane ℝ P)) = Set.univ := by
  ext p; simp

theorem arrangementComplement_subset_erase [DecidableEq (AffineHyperplane ℝ P)]
    (A : Finset (AffineHyperplane ℝ P)) (H₀ : AffineHyperplane ℝ P) :
    arrangementComplement A ⊆ arrangementComplement (A.erase H₀) := by
  intro p hp
  rw [mem_arrangementComplement_iff] at hp ⊢
  exact fun H hH ↦ hp H (Finset.mem_of_mem_erase hH)

section TopologicalRegions
variable [TopologicalSpace P]

/-- Predicate that `R ⊆ P` is a connected component (region) of `arrangementComplement A`. -/
def IsArrangementRegion (A : Finset (AffineHyperplane ℝ P)) (R : Set P) : Prop :=
  R ∈ (fun x : ↥(arrangementComplement A) ↦ Subtype.val '' connectedComponent x) '' Set.univ

lemma isArrangementRegion_def (A : Finset (AffineHyperplane ℝ P)) (R : Set P) :
    IsArrangementRegion A R ↔
      R ∈ (fun x : ↥(arrangementComplement A) ↦ Subtype.val '' connectedComponent x) ''
        Set.univ := by rfl

theorem isArrangementRegion_iff {A : Finset (AffineHyperplane ℝ P)} {R : Set P} :
    IsArrangementRegion A R ↔
      ∃ x : ↥(arrangementComplement A), R = Subtype.val '' connectedComponent x := by
  simp [isArrangementRegion_def, eq_comm]

/-- Type of topological regions (connected components of `arrangementComplement A`). -/
abbrev ArrangementRegion (A : Finset (AffineHyperplane ℝ P)) : Type _ :=
  ConnectedComponents (arrangementComplement A)

/-- The point set in `P` underlying a region `R : ArrangementRegion A`. -/
def regionSet (A : Finset (AffineHyperplane ℝ P)) (R : ArrangementRegion A) : Set P :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {R})

lemma regionSet_def (A : Finset (AffineHyperplane ℝ P)) (R : ArrangementRegion A) :
    regionSet A R = Subtype.val '' (ConnectedComponents.mk ⁻¹' {R}) := by rfl

@[simp, grind =]
theorem mem_regionSet_iff {A : Finset (AffineHyperplane ℝ P)} {R : ArrangementRegion A} {p : P} :
    p ∈ regionSet A R ↔ ∃ hp : p ∈ arrangementComplement A, ConnectedComponents.mk ⟨p, hp⟩ = R := by
  simp only [regionSet_def, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists,
    exists_and_right, exists_eq_right]

@[simp]
theorem regionSet_mk {A : Finset (AffineHyperplane ℝ P)} (x : ↥(arrangementComplement A)) :
    regionSet A (ConnectedComponents.mk x) = Subtype.val '' connectedComponent x := by
  rw [regionSet_def, connectedComponents_preimage_singleton]

theorem regionSet_subset_complement {A : Finset (AffineHyperplane ℝ P)} (R : ArrangementRegion A) :
    regionSet A R ⊆ arrangementComplement A := by
  intro p hp
  obtain ⟨hp_mem, _⟩ := mem_regionSet_iff.mp hp
  exact hp_mem

theorem nonempty_regionSet {A : Finset (AffineHyperplane ℝ P)} (R : ArrangementRegion A) :
    (regionSet A R).Nonempty := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R
  exact ⟨x.1, mem_regionSet_iff.mpr ⟨x.2, rfl⟩⟩

theorem isConnected_regionSet {A : Finset (AffineHyperplane ℝ P)} (R : ArrangementRegion A) :
    IsConnected (regionSet A R) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R
  rw [regionSet_mk]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

theorem regionSet_injective (A : Finset (AffineHyperplane ℝ P)) :
    Function.Injective (regionSet A) := by
  intro R₁ R₂ h
  obtain ⟨p, hp⟩ := nonempty_regionSet R₁
  obtain ⟨hp₁, rfl⟩ := mem_regionSet_iff.mp hp
  have hp₂ := mem_regionSet_iff.mp (h ▸ hp)
  exact hp₂.2

theorem isArrangementRegion_iff_exists_regionSet {A : Finset (AffineHyperplane ℝ P)} {R : Set P} :
    IsArrangementRegion A R ↔ ∃ C : ArrangementRegion A, regionSet A C = R := by
  rw [isArrangementRegion_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨ConnectedComponents.mk x, regionSet_mk x⟩
  · rintro ⟨C, rfl⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    exact ⟨x, regionSet_mk x⟩

/-- Number of regions (connected components of `arrangementComplement A`) of `A`. -/
noncomputable def arrangementRegionCount (A : Finset (AffineHyperplane ℝ P)) : ℕ :=
  Nat.card (ArrangementRegion A)

lemma arrangementRegionCount_def (A : Finset (AffineHyperplane ℝ P)) :
    arrangementRegionCount A = Nat.card (ArrangementRegion A) := by rfl

/-- Number of bounded regions of `A`. -/
noncomputable def arrangementBoundedRegionCount [Bornology P]
    (A : Finset (AffineHyperplane ℝ P)) : ℕ :=
  Nat.card {R : ArrangementRegion A // Bornology.IsBounded (regionSet A R)}

lemma arrangementBoundedRegionCount_def [Bornology P] (A : Finset (AffineHyperplane ℝ P)) :
    arrangementBoundedRegionCount A =
      Nat.card {R : ArrangementRegion A // Bornology.IsBounded (regionSet A R)} := by rfl

end TopologicalRegions

/-- The lineality space `⋂ H ∈ A, H.direction` of a finite affine hyperplane arrangement `A`. -/
def arrangementLineality (A : Finset (AffineHyperplane ℝ P)) : Submodule ℝ V :=
  ⨅ H ∈ A, H.direction

lemma arrangementLineality_def (A : Finset (AffineHyperplane ℝ P)) :
    arrangementLineality A = ⨅ H ∈ A, H.direction := by rfl

@[simp, grind =]
theorem mem_arrangementLineality_iff {A : Finset (AffineHyperplane ℝ P)} {v : V} :
    v ∈ arrangementLineality A ↔ ∀ H ∈ A, v ∈ H.direction := by
  simp [arrangementLineality_def]

@[simp]
theorem arrangementLineality_empty :
    arrangementLineality (∅ : Finset (AffineHyperplane ℝ P)) = ⊤ := by
  ext v; simp

/-- Rank `finrank ℝ (V ⧸ arrangementLineality A)` of a finite affine arrangement `A`. -/
noncomputable def arrangementRank (A : Finset (AffineHyperplane ℝ P)) : ℕ :=
  finrank ℝ (V ⧸ arrangementLineality A)

lemma arrangementRank_def (A : Finset (AffineHyperplane ℝ P)) :
    arrangementRank A = finrank ℝ (V ⧸ arrangementLineality A) := by rfl

@[simp]
theorem arrangementRank_empty :
    arrangementRank (∅ : Finset (AffineHyperplane ℝ P)) = 0 := by
  rw [arrangementRank_def, arrangementLineality_empty]
  have : Subsingleton (V ⧸ (⊤ : Submodule ℝ V)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦ (Submodule.Quotient.eq _).mpr trivial⟩
  exact Module.finrank_zero_of_subsingleton

/-- Predicate that `A` is essential (`arrangementLineality A = ⊥`). -/
def IsEssentialArrangement (A : Finset (AffineHyperplane ℝ P)) : Prop :=
  arrangementLineality A = ⊥

lemma isEssentialArrangement_def (A : Finset (AffineHyperplane ℝ P)) :
    IsEssentialArrangement A ↔ arrangementLineality A = ⊥ := by rfl

@[simp, grind =]
theorem isEssentialArrangement_iff {A : Finset (AffineHyperplane ℝ P)} :
    IsEssentialArrangement A ↔ arrangementLineality A = ⊥ := by rfl

end CoreDefs

section RelBoundedDef

private lemma isBounded_translate_iff {W : Type*} [SeminormedAddCommGroup W] (s : Set W) (c : W) :
    Bornology.IsBounded ((fun x ↦ x + c) '' s) ↔ Bornology.IsBounded s := by
  rw [Metric.isBounded_iff, Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun x hx y hy ↦ ?_⟩
    simpa [dist_add_right] using hC ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ ↦ ?_⟩
    subst hx' hy'
    simpa [dist_add_right] using hC hx hy

/-- Number of relatively bounded regions of `A` (bounded modulo `arrangementLineality A`). -/
noncomputable def arrangementRelBoundedRegionCount {V P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [AddTorsor V P] [TopologicalSpace P]
    (A : Finset (AffineHyperplane ℝ P)) : ℕ :=
  Nat.card {R : ArrangementRegion A // ∃ p₀ : P,
    Bornology.IsBounded ((fun p : P ↦ (arrangementLineality A).mkQ (p -ᵥ p₀)) '' regionSet A R)}

theorem arrangementRelBoundedRegionCount_affine_def {V P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [AddTorsor V P] [TopologicalSpace P]
    (A : Finset (AffineHyperplane ℝ P)) (p₀ : P) :
    arrangementRelBoundedRegionCount A = Nat.card {R : ArrangementRegion A //
      Bornology.IsBounded ((fun p : P ↦ (arrangementLineality A).mkQ (p -ᵥ p₀)) ''
        regionSet A R)} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun R ↦ ?_)
  constructor
  · rintro ⟨p₁, hp₁⟩
    have himg : ((fun p : P ↦ (arrangementLineality A).mkQ (p -ᵥ p₀)) '' regionSet A R) =
        (fun x ↦ x + (arrangementLineality A).mkQ (p₁ -ᵥ p₀)) ''
          ((fun p : P ↦ (arrangementLineality A).mkQ (p -ᵥ p₁)) '' regionSet A R) := by
      ext q
      simp only [Set.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(arrangementLineality A).mkQ (p -ᵥ p₁), ⟨p, hp, rfl⟩, ?_⟩
        rw [← map_add, vsub_add_vsub_cancel]
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨p, hp, ?_⟩
        rw [← map_add, vsub_add_vsub_cancel]
    rw [himg, isBounded_translate_iff]
    exact hp₁
  · exact fun h ↦ ⟨p₀, h⟩

theorem arrangementRelBoundedRegionCount_def {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (A : Finset (AffineHyperplane ℝ V)) :
    arrangementRelBoundedRegionCount A = Nat.card {R : ArrangementRegion A //
      Bornology.IsBounded ((arrangementLineality A).mkQ '' regionSet A R)} := by
  simpa [vsub_eq_sub, sub_zero, -Submodule.mkQ_apply] using
    arrangementRelBoundedRegionCount_affine_def A (0 : V)

end RelBoundedDef

/-! ### 2. Open convex sign-chambers, finiteness, lineality invariance, and essentiality -/

section MaximalConnected

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] [TopologicalSpace P]

theorem isArrangementRegion_iff_maximal_connected {A : Finset (AffineHyperplane ℝ P)}
    {R : Set P} :
    IsArrangementRegion A R ↔
      R ⊆ arrangementComplement A ∧ IsConnected R ∧
        ∀ S, S ⊆ arrangementComplement A → IsConnected S → R ⊆ S → S = R := by
  rw [isArrangementRegion_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Subtype.coe_image_subset _ _,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      fun S hS_sub hS_conn hRS ↦ Set.Subset.antisymm ?_ hRS⟩
    let T : Set ↥(arrangementComplement A) := Subtype.val ⁻¹' S
    have hT_img : Subtype.val '' T = S := by
      ext p
      simp only [T, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hpS⟩ ↦ hpS, fun hpS ↦ ⟨hS_sub hpS, hpS⟩⟩
    have hT_preconn : IsPreconnected T :=
      (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
        (hT_img.symm ▸ hS_conn.isPreconnected)
    have hxT : x ∈ T := by
      have hxR : x.1 ∈ Subtype.val '' connectedComponent x := ⟨x, mem_connectedComponent, rfl⟩
      exact hRS hxR
    have hT_sub : T ⊆ connectedComponent x := hT_preconn.subset_connectedComponent hxT
    rw [← hT_img]
    exact Set.image_mono hT_sub
  · rintro ⟨hR_sub, hR_conn, hR_max⟩
    obtain ⟨p, hpR⟩ := hR_conn.nonempty
    let x : ↥(arrangementComplement A) := ⟨p, hR_sub hpR⟩
    let T : Set ↥(arrangementComplement A) := Subtype.val ⁻¹' R
    have hT_img : Subtype.val '' T = R := by
      ext q
      simp only [T, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hqR⟩ ↦ hqR, fun hqR ↦ ⟨hR_sub hqR, hqR⟩⟩
    have hT_preconn : IsPreconnected T :=
      (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
        (hT_img.symm ▸ hR_conn.isPreconnected)
    have hT_sub : T ⊆ connectedComponent x := hT_preconn.subset_connectedComponent hpR
    have hRC : R ⊆ Subtype.val '' connectedComponent x := by
      rw [← hT_img]
      exact Set.image_mono hT_sub
    have hC_conn : IsConnected (Subtype.val '' connectedComponent x) :=
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    exact ⟨x, (hR_max _ (Subtype.coe_image_subset _ _) hC_conn hRC).symm⟩

end MaximalConnected

section SignChambers

section BasicSignDefs
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Sign pattern `H ↦ SignType.sign (f_H x - c_H)` via `H.toDualPair` on `A`. -/
noncomputable def signPattern (A : Finset (AffineHyperplane ℝ V)) (x : V) (H : ↥A) : SignType :=
  SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2)

lemma signPattern_def (A : Finset (AffineHyperplane ℝ V)) (x : V) (H : ↥A) :
    signPattern A x H = SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2) := by rfl

/-- The sign cell `{x : V | ∀ H : ↥A, sign (f_H x - c_H) = σ H}` cut out by `σ`. -/
def signCell (A : Finset (AffineHyperplane ℝ V)) (σ : ↥A → SignType) : Set V :=
  {x : V | ∀ H : ↥A, SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2) = σ H}

lemma signCell_def (A : Finset (AffineHyperplane ℝ V)) (σ : ↥A → SignType) :
    signCell A σ =
      {x : V | ∀ H : ↥A, SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2) = σ H} := by rfl

@[simp, grind =]
theorem mem_signCell_iff {A : Finset (AffineHyperplane ℝ V)} {σ : ↥A → SignType} {x : V} :
    x ∈ signCell A σ ↔
      ∀ H : ↥A, SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2) = σ H := by rfl

private lemma mem_dualPair_zero_iff (H : AffineHyperplane ℝ V) (x : V) :
    H.toDualPair.1 x - H.toDualPair.2 = 0 ↔ x ∈ (H : Set V) := by
  rw [sub_eq_zero, ← mem_affineHyperplaneSet_iff, H.affineHyperplaneSet_toDualPair,
    SetLike.mem_coe]

private lemma signPattern_ne_zero_of_mem_complement {A : Finset (AffineHyperplane ℝ V)}
    {x : V} (hx : x ∈ arrangementComplement A) (H : ↥A) :
    signPattern A x H ≠ 0 := by
  rw [signPattern_def, sign_ne_zero, ne_eq, mem_dualPair_zero_iff]
  exact (mem_arrangementComplement_iff.mp hx) H.1 H.2

private lemma signCell_subset_complement {A : Finset (AffineHyperplane ℝ V)}
    {σ : ↥A → SignType} (hσ : ∀ H, σ H ≠ 0) :
    signCell A σ ⊆ arrangementComplement A := by
  intro x hx
  rw [mem_arrangementComplement_iff]
  intro H hH hxH
  have hs := (mem_signCell_iff.mp hx) ⟨H, hH⟩
  rw [(mem_dualPair_zero_iff H x).mpr hxH, sign_zero] at hs
  exact hσ ⟨H, hH⟩ hs.symm

private lemma convex_signHalfSpace (f : V →ₗ[ℝ] ℝ) (c : ℝ) {s : SignType} (hs : s ≠ 0) :
    Convex ℝ {x : V | SignType.sign (f x - c) = s} := by
  rcases SignType.trichotomy s with rfl | rfl | rfl
  · have heq : {x : V | SignType.sign (f x - c) = -1} = {x : V | f x < c} := by
      ext x; simp [sign_eq_neg_one_iff]
    rw [heq]
    exact convex_halfSpace_lt f.isLinear c
  · exact (hs rfl).elim
  · have heq : {x : V | SignType.sign (f x - c) = 1} = {x : V | c < f x} := by
      ext x; simp [sign_eq_one_iff]
    rw [heq]
    exact convex_halfSpace_gt f.isLinear c

private lemma convex_signCell {A : Finset (AffineHyperplane ℝ V)} {σ : ↥A → SignType}
    (hσ : ∀ H, σ H ≠ 0) : Convex ℝ (signCell A σ) := by
  have heq : signCell A σ =
      ⋂ H : ↥A, {x : V | SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2) = σ H} := by
    ext x; simp [signCell_def]
  rw [heq]
  exact convex_iInter fun H ↦ convex_signHalfSpace H.1.toDualPair.1 H.1.toDualPair.2 (hσ H)

private abbrev ValidSignPattern (A : Finset (AffineHyperplane ℝ V)) : Type _ :=
  {σ : ↥A → SignType // (∀ H, σ H ≠ 0) ∧ (signCell A σ).Nonempty}

private def validSignFiber (A : Finset (AffineHyperplane ℝ V))
    (σ : ValidSignPattern A) : Set ↥(arrangementComplement A) :=
  Subtype.val ⁻¹' signCell A σ.1

private lemma validSignFiber_pairwise_disjoint (A : Finset (AffineHyperplane ℝ V)) :
    Pairwise (Function.onFun Disjoint (validSignFiber A)) := by
  intro σ₁ σ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  apply Subtype.ext
  ext H
  exact (hx₁ H).symm.trans (hx₂ H)

private lemma validSignFiber_iUnion (A : Finset (AffineHyperplane ℝ V)) :
    ⋃ σ : ValidSignPattern A, validSignFiber A σ = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, validSignFiber, Set.mem_preimage, mem_signCell_iff, Set.mem_univ,
    iff_true]
  exact ⟨⟨signPattern A x.1, signPattern_ne_zero_of_mem_complement x.2, ⟨x.1, fun _ ↦ rfl⟩⟩,
    fun _ ↦ rfl⟩

theorem arrangementRank_eq_finrank {A : Finset (AffineHyperplane ℝ V)}
    (hess : IsEssentialArrangement A) :
    arrangementRank A = finrank ℝ V := by
  rw [arrangementRank_def, isEssentialArrangement_iff.mp hess]
  exact (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq

end BasicSignDefs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private lemma isOpen_signHalfSpace (f : V →ₗ[ℝ] ℝ) (c : ℝ) {s : SignType} (hs : s ≠ 0) :
    IsOpen {x : V | SignType.sign (f x - c) = s} := by
  have hf : Continuous f := f.continuous_of_finiteDimensional
  rcases SignType.trichotomy s with rfl | rfl | rfl
  · have heq : {x : V | SignType.sign (f x - c) = -1} = {x : V | f x < c} := by
      ext x; simp [sign_eq_neg_one_iff]
    rw [heq]
    exact isOpen_lt hf continuous_const
  · exact (hs rfl).elim
  · have heq : {x : V | SignType.sign (f x - c) = 1} = {x : V | c < f x} := by
      ext x; simp [sign_eq_one_iff]
    rw [heq]
    exact isOpen_lt continuous_const hf

private lemma isOpen_signCell {A : Finset (AffineHyperplane ℝ V)} {σ : ↥A → SignType}
    (hσ : ∀ H, σ H ≠ 0) : IsOpen (signCell A σ) := by
  have heq : signCell A σ =
      ⋂ H : ↥A, {x : V | SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2) = σ H} := by
    ext x; simp [signCell_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun H ↦
    isOpen_signHalfSpace H.1.toDualPair.1 H.1.toDualPair.2 (hσ H)

private lemma validSignFiber_isClopen (A : Finset (AffineHyperplane ℝ V)) :
    ∀ σ : ValidSignPattern A, IsClopen (validSignFiber A σ) := by
  intro σ
  have hopen : ∀ τ : ValidSignPattern A, IsOpen (validSignFiber A τ) := fun τ ↦
    (isOpen_signCell τ.2.1).preimage continuous_subtype_val
  refine ⟨?_, hopen σ⟩
  rw [← isOpen_compl_iff]
  have hcompl : (validSignFiber A σ)ᶜ =
      ⋃ τ ∈ ({τ : ValidSignPattern A | τ ≠ σ}), validSignFiber A τ := by
    ext x
    simp only [Set.mem_compl_iff, validSignFiber, Set.mem_preimage, mem_signCell_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hne
      let τ : ValidSignPattern A := ⟨signPattern A x.1,
        signPattern_ne_zero_of_mem_complement x.2, ⟨x.1, fun _ ↦ rfl⟩⟩
      refine ⟨τ, fun heq ↦ hne (fun H ↦ ?_), fun _ ↦ rfl⟩
      exact congrFun (congrArg Subtype.val heq) H
    · rintro ⟨τ, hne, hmem⟩ hσ
      apply hne
      apply Subtype.ext
      ext H
      exact (hmem H).symm.trans (hσ H)
  rw [hcompl]
  exact isOpen_biUnion fun τ _ ↦ hopen τ

omit [FiniteDimensional ℝ V] in
private lemma validSignFiber_isConnected (A : Finset (AffineHyperplane ℝ V))
    (σ : ValidSignPattern A) : IsConnected (validSignFiber A σ) := by
  obtain ⟨x₀, hx₀⟩ := σ.2.2
  have hx₀_comp : x₀ ∈ arrangementComplement A := signCell_subset_complement σ.2.1 hx₀
  have himg : Subtype.val '' validSignFiber A σ = signCell A σ.1 := by
    ext x
    simp only [validSignFiber, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨signCell_subset_complement σ.2.1 hx, hx⟩⟩
  have hpre : IsPreconnected (validSignFiber A σ) :=
    (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
      (himg.symm ▸ (convex_signCell σ.2.1).isPreconnected)
  exact ⟨⟨⟨x₀, hx₀_comp⟩, hx₀⟩, hpre⟩

private noncomputable def arrangementRegionEquivValidSign (A : Finset (AffineHyperplane ℝ V)) :
    ArrangementRegion A ≃ ValidSignPattern A :=
  ConnectedComponents.equivOfIsClopenOfIsConnected
    (validSignFiber_isClopen A)
    (validSignFiber_pairwise_disjoint A)
    (validSignFiber_iUnion A)
    (validSignFiber_isConnected A)

/-- The constant sign pattern `H ↦ SignType.sign (f_H x - c_H)` on a region `R`. -/
noncomputable def regionSign (A : Finset (AffineHyperplane ℝ V)) (R : ArrangementRegion A) :
    ↥A → SignType :=
  (arrangementRegionEquivValidSign A R).1

theorem regionSign_ne_zero (A : Finset (AffineHyperplane ℝ V)) (R : ArrangementRegion A) (H : ↥A) :
    regionSign A R H ≠ 0 :=
  (arrangementRegionEquivValidSign A R).2.1 H

@[simp]
theorem regionSign_mk (A : Finset (AffineHyperplane ℝ V)) (x : ↥(arrangementComplement A)) :
    regionSign A (ConnectedComponents.mk x) = signPattern A x.1 := by
  have hx : x ∈ validSignFiber A ⟨signPattern A x.1,
      signPattern_ne_zero_of_mem_complement x.2, ⟨x.1, fun _ ↦ rfl⟩⟩ := fun _ ↦ rfl
  have heq := ConnectedComponents.equivOfIsClopenOfIsConnected_mk
    (validSignFiber_isClopen A)
    (validSignFiber_pairwise_disjoint A)
    (validSignFiber_iUnion A)
    (validSignFiber_isConnected A) x hx
  exact congrArg Subtype.val heq

theorem regionSet_eq_signCell (A : Finset (AffineHyperplane ℝ V)) (R : ArrangementRegion A) :
    regionSet A R = signCell A (regionSign A R) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R
  rw [regionSign_mk, regionSet_mk]
  let σ : ValidSignPattern A := ⟨signPattern A x.1,
    signPattern_ne_zero_of_mem_complement x.2, ⟨x.1, fun _ ↦ rfl⟩⟩
  have hcl := validSignFiber_isClopen A σ
  have hconn := validSignFiber_isConnected A σ
  have hx : x ∈ validSignFiber A σ := fun _ ↦ rfl
  have hcomp : connectedComponent x = validSignFiber A σ :=
    Set.Subset.antisymm (hcl.connectedComponent_subset hx)
      (hconn.isPreconnected.subset_connectedComponent hx)
  rw [hcomp]
  ext y
  simp only [validSignFiber, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨signCell_subset_complement σ.2.1 hy, hy⟩⟩

/-- **Open Convex Sign-Chamber Partition Lemma**: membership in `regionSet A R` is uniquely
determined by the constant nonzero sign pattern `regionSign A R`. -/
theorem mem_regionSet_iff_sign (A : Finset (AffineHyperplane ℝ V)) (R : ArrangementRegion A)
    (x : V) :
    x ∈ regionSet A R ↔
      ∀ H : ↥A, SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2) = regionSign A R H := by
  rw [regionSet_eq_signCell, mem_signCell_iff]

theorem regionSign_injective (A : Finset (AffineHyperplane ℝ V)) :
    Function.Injective (regionSign A) := by
  intro R₁ R₂ h
  apply regionSet_injective A
  rw [regionSet_eq_signCell, regionSet_eq_signCell, h]

theorem isOpen_regionSet (A : Finset (AffineHyperplane ℝ V)) (R : ArrangementRegion A) :
    IsOpen (regionSet A R) := by
  rw [regionSet_eq_signCell]
  exact isOpen_signCell (regionSign_ne_zero A R)

theorem convex_regionSet (A : Finset (AffineHyperplane ℝ V)) (R : ArrangementRegion A) :
    Convex ℝ (regionSet A R) := by
  rw [regionSet_eq_signCell]
  exact convex_signCell (regionSign_ne_zero A R)

theorem isOpen_of_isArrangementRegion {A : Finset (AffineHyperplane ℝ V)} {R : Set V}
    (hR : IsArrangementRegion A R) : IsOpen R := by
  obtain ⟨C, rfl⟩ := isArrangementRegion_iff_exists_regionSet.mp hR
  exact isOpen_regionSet A C

theorem convex_of_isArrangementRegion {A : Finset (AffineHyperplane ℝ V)} {R : Set V}
    (hR : IsArrangementRegion A R) : Convex ℝ R := by
  obtain ⟨C, rfl⟩ := isArrangementRegion_iff_exists_regionSet.mp hR
  exact convex_regionSet A C

/-- Every finite real affine hyperplane arrangement has finitely many regions. -/
noncomputable instance instFiniteArrangementRegion (A : Finset (AffineHyperplane ℝ V)) :
    Finite (ArrangementRegion A) :=
  Finite.of_equiv (ValidSignPattern A) (arrangementRegionEquivValidSign A).symm

omit [FiniteDimensional ℝ V] in
/-- Every finite real affine hyperplane arrangement has a nonempty complement. -/
theorem nonempty_arrangementComplement (A : Finset (AffineHyperplane ℝ V)) :
    (arrangementComplement A).Nonempty := by
  have exists_avoid_ker : ∀ S : Finset (AffineHyperplane ℝ V),
      ∃ v : V, ∀ H ∈ S, H.toDualPair.1 v ≠ 0 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun H hH ↦ (Finset.notMem_empty H hH).elim⟩
    | @insert H B _ ih =>
      obtain ⟨v, hv⟩ := ih
      by_cases hvH : H.toDualPair.1 v ≠ 0
      · exact ⟨v, fun K hK ↦ by
          rcases Finset.mem_insert.mp hK with rfl | hKB
          · exact hvH
          · exact hv K hKB⟩
      · push Not at hvH
        have hne : H.toDualPair.1 ≠ 0 := H.toDualPair_fst_ne_zero
        obtain ⟨w, hw⟩ : ∃ w : V, H.toDualPair.1 w ≠ 0 := by
          by_contra h0; push Not at h0; exact hne (LinearMap.ext h0)
        let bad : Finset ℝ :=
          insert (0 : ℝ) (B.image fun K ↦ -(K.toDualPair.1 v / K.toDualPair.1 w))
        obtain ⟨t, ht⟩ :=
          (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_notMem_finset bad
        refine ⟨v + t • w, fun K hK ↦ ?_⟩
        rcases Finset.mem_insert.mp hK with rfl | hKB
        · rw [map_add, map_smul, hvH, zero_add, smul_eq_mul]
          have ht0 : t ≠ 0 := fun h0 ↦ ht.2 (h0 ▸ Finset.mem_insert_self _ _)
          exact mul_ne_zero ht0 hw
        · rw [map_add, map_smul, smul_eq_mul]
          by_cases hKw : K.toDualPair.1 w = 0
          · rw [hKw, mul_zero, add_zero]; exact hv K hKB
          · intro hzero
            have ht_eq : t = -(K.toDualPair.1 v / K.toDualPair.1 w) := by
              field_simp [hKw]
              linarith
            exact ht.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨K, hKB, ht_eq.symm⟩))
  obtain ⟨v, hv⟩ := exists_avoid_ker A
  let bad : Finset ℝ := A.image fun H ↦ H.toDualPair.2 / H.toDualPair.1 v
  obtain ⟨t, ht⟩ := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_notMem_finset bad
  refine ⟨t • v, ?_⟩
  rw [mem_arrangementComplement_iff]
  intro H hH htH
  rw [← mem_dualPair_zero_iff, sub_eq_zero, map_smul, smul_eq_mul] at htH
  have ht_eq : t = H.toDualPair.2 / H.toDualPair.1 v := (eq_div_iff (hv H hH)).mpr htH
  exact ht.2 (Finset.mem_image.mpr ⟨H, hH, ht_eq.symm⟩)

noncomputable instance instNonemptyArrangementRegion (A : Finset (AffineHyperplane ℝ V)) :
    Nonempty (ArrangementRegion A) :=
  ConnectedComponents.nonempty_iff_nonempty.mpr (nonempty_arrangementComplement A).to_subtype

theorem arrangementRegionCount_pos (A : Finset (AffineHyperplane ℝ V)) :
    0 < arrangementRegionCount A := by
  rw [arrangementRegionCount_def]
  exact Nat.card_pos

theorem regionSet_vadd_lineality {A : Finset (AffineHyperplane ℝ V)} {R : ArrangementRegion A}
    {x v : V} (hx : x ∈ regionSet A R) (hv : v ∈ arrangementLineality A) :
    x + v ∈ regionSet A R := by
  rw [mem_regionSet_iff_sign] at hx ⊢
  intro H
  have hvH : H.1.toDualPair.1 v = 0 := by
    rw [← LinearMap.mem_ker,
      ← AffineHyperplane.direction_mkOfDual H.1.toDualPair_fst_ne_zero H.1.toDualPair.2,
      H.1.mkOfDual_toDualPair]
    exact (mem_arrangementLineality_iff.mp hv) H.1 H.2
  rw [map_add, hvH, add_zero]
  exact hx H

omit [FiniteDimensional ℝ V] in
theorem arrangementBoundedRegionCount_eq_relBounded {A : Finset (AffineHyperplane ℝ V)}
    (hess : IsEssentialArrangement A) :
    arrangementBoundedRegionCount A = arrangementRelBoundedRegionCount A := by
  rw [arrangementBoundedRegionCount_def, arrangementRelBoundedRegionCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun R ↦ ?_)
  have hL : arrangementLineality A = ⊥ := isEssentialArrangement_iff.mp hess
  have hnorm : ∀ x : V, ‖(arrangementLineality A).mkQ x‖ = ‖x‖ := fun x ↦ by
    apply le_antisymm (Submodule.Quotient.norm_mk_le _ _)
    change ‖x‖ ≤ ‖(QuotientAddGroup.mk x : V ⧸ (arrangementLineality A).toAddSubgroup)‖
    rw [QuotientAddGroup.le_norm_iff]
    intro m hm
    have hm' : (Submodule.Quotient.mk m : V ⧸ arrangementLineality A) =
        Submodule.Quotient.mk x := hm
    have hsub : m - x ∈ arrangementLineality A := (Submodule.Quotient.eq _).mp hm'
    rw [hL, Submodule.mem_bot, sub_eq_zero] at hsub
    rw [hsub]
  rw [Metric.isBounded_iff, Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ ↦ ?_⟩
    subst hx' hy'
    rw [dist_eq_norm, ← map_sub, hnorm, ← dist_eq_norm]
    exact hC hx hy
  · rintro ⟨C, hC⟩
    refine ⟨C, fun x hx y hy ↦ ?_⟩
    have hxy := hC ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rwa [dist_eq_norm, ← map_sub, hnorm, ← dist_eq_norm] at hxy

theorem arrangementBoundedRegionCount_eq_zero_of_not_isEssential
    {A : Finset (AffineHyperplane ℝ V)} (hnot : ¬ IsEssentialArrangement A) :
    arrangementBoundedRegionCount A = 0 := by
  rw [isEssentialArrangement_iff] at hnot
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ arrangementLineality A, v ≠ 0 := by
    by_contra h0; push Not at h0; exact hnot (eq_bot_iff.mpr fun x hx ↦ h0 x hx)
  rw [arrangementBoundedRegionCount_def]
  have hempty : IsEmpty {R : ArrangementRegion A // Bornology.IsBounded (regionSet A R)} := by
    refine ⟨fun ⟨R, hbd⟩ ↦ ?_⟩
    obtain ⟨x, hx⟩ := nonempty_regionSet R
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbd
    let t : ℝ := (|C| + 1) / ‖v‖
    have htv : t • v ∈ arrangementLineality A := (arrangementLineality A).smul_mem t hv
    have hmem : x + t • v ∈ regionSet A R := regionSet_vadd_lineality hx htv
    have hdist := hC hmem hx
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)] at hdist
    linarith [le_abs_self C]
  exact Nat.card_of_isEmpty

end SignChambers

/-! ### 3. Affine equivalence transport -/

section AffineTransport

private lemma isBounded_image_linearEquiv {W₁ W₂ : Type*} [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [FiniteDimensional ℝ W₂] (f : W₁ ≃ₗ[ℝ] W₂) (s : Set W₁) :
    Bornology.IsBounded (f '' s) ↔ Bornology.IsBounded s := by
  refine ⟨fun h ↦ ?_, fun h ↦ f.toLinearMap.toContinuousLinearMap.lipschitzWith.isBounded_image h⟩
  have hinv := f.symm.toLinearMap.toContinuousLinearMap.lipschitzWith.isBounded_image h
  simpa [Set.image_image] using hinv

section GeneralTransport

variable {V₁ P₁ V₂ P₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
  [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]

theorem arrangementComplement_mapAffine (e : P₁ ≃ᵃ[ℝ] P₂)
    (A : Finset (AffineHyperplane ℝ P₁)) :
    arrangementComplement (mapAffine e A) = e '' arrangementComplement A := by
  ext q
  simp only [mem_arrangementComplement_iff, Set.mem_image, mem_mapAffine_iff]
  constructor
  · intro h
    refine ⟨e.symm q, fun H hH hmem ↦ ?_, e.apply_symm_apply q⟩
    have hH' : (H.map e).map e.symm ∈ A := by
      simpa [← AffineHyperplane.map_symm] using hH
    exact h (H.map e) hH' ((AffineHyperplane.mem_map_iff e).mpr (by simpa))
  · rintro ⟨p, hp, rfl⟩ H' hH' hmem
    have hm : p ∈ (H'.map e.symm : Set P₁) := by
      rw [AffineHyperplane.coe_map]
      exact ⟨e p, hmem, e.symm_apply_apply p⟩
    exact hp (H'.map e.symm) hH' hm

theorem arrangementLineality_mapAffine (e : P₁ ≃ᵃ[ℝ] P₂)
    (A : Finset (AffineHyperplane ℝ P₁)) :
    arrangementLineality (mapAffine e A) =
      (arrangementLineality A).map e.linear.toLinearMap := by
  ext v₂
  simp only [mem_arrangementLineality_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    mem_mapAffine_iff]
  constructor
  · intro hv
    refine ⟨e.linear.symm v₂, fun H hH ↦ ?_, e.linear.apply_symm_apply v₂⟩
    have hH' : (H.map e).map e.symm ∈ A := by
      simpa [← AffineHyperplane.map_symm] using hH
    have hvH := hv (H.map e) hH'
    rw [AffineHyperplane.direction_map, Submodule.mem_map_equiv] at hvH
    exact hvH
  · rintro ⟨v₁, hv₁, rfl⟩ H' hH'
    have hdir := AffineHyperplane.direction_map e.symm H'
    have hvH' := hv₁ (H'.map e.symm) hH'
    rw [hdir, Submodule.mem_map_equiv] at hvH'
    simpa using hvH'

theorem arrangementRank_mapAffine (e : P₁ ≃ᵃ[ℝ] P₂) (A : Finset (AffineHyperplane ℝ P₁)) :
    arrangementRank (mapAffine e A) = arrangementRank A := by
  rw [arrangementRank_def, arrangementRank_def]
  exact (Submodule.Quotient.equiv (arrangementLineality A) (arrangementLineality (mapAffine e A))
    e.linear (arrangementLineality_mapAffine e A).symm).finrank_eq.symm

private lemma mem_complement_of_mapAffine (e : P₁ ≃ᵃ[ℝ] P₂)
    (A : Finset (AffineHyperplane ℝ P₁)) {p : P₁} (hp : p ∈ arrangementComplement A) :
    e p ∈ arrangementComplement (mapAffine e A) := by
  rw [arrangementComplement_mapAffine e A]
  exact ⟨p, hp, rfl⟩

private lemma mem_complement_symm_of_mapAffine (e : P₁ ≃ᵃ[ℝ] P₂)
    (A : Finset (AffineHyperplane ℝ P₁)) {q : P₂}
    (hq : q ∈ arrangementComplement (mapAffine e A)) :
    e.symm q ∈ arrangementComplement A := by
  rw [arrangementComplement_mapAffine e A] at hq
  obtain ⟨p, hp, hpe⟩ := hq
  simpa [← hpe] using hp

end GeneralTransport

section HomeoTransport

variable {V₁ P₁ V₂ P₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
  [AddTorsor V₁ P₁] [TopologicalSpace P₁] [AddCommGroup V₂] [Module ℝ V₂]
  [AddTorsor V₂ P₂] [TopologicalSpace P₂]

private def complementHomeomorphMapAffine (e : P₁ ≃ᵃ[ℝ] P₂) (he : Continuous e)
    (hesymm : Continuous e.symm) (A : Finset (AffineHyperplane ℝ P₁)) :
    ↥(arrangementComplement A) ≃ₜ ↥(arrangementComplement (mapAffine e A)) where
  toFun x := ⟨e x.1, mem_complement_of_mapAffine e A x.2⟩
  invFun y := ⟨e.symm y.1, mem_complement_symm_of_mapAffine e A y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun := (he.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hesymm.comp continuous_subtype_val).subtype_mk _

private noncomputable def arrangementRegionEquivMapAffine (e : P₁ ≃ᵃ[ℝ] P₂) (he : Continuous e)
    (hesymm : Continuous e.symm) (A : Finset (AffineHyperplane ℝ P₁)) :
    ArrangementRegion A ≃ ArrangementRegion (mapAffine e A) :=
  let h := complementHomeomorphMapAffine e he hesymm A
  (h.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y ↦ by
    have hpre : h ⁻¹' {y} = {h.symm y} := by
      ext x; simp [Homeomorph.eq_symm_apply]
    rw [hpre]
    exact isConnected_singleton).toEquiv

private lemma arrangementRegionEquivMapAffine_mk (e : P₁ ≃ᵃ[ℝ] P₂) (he : Continuous e)
    (hesymm : Continuous e.symm) (A : Finset (AffineHyperplane ℝ P₁))
    (x : ↥(arrangementComplement A)) :
    arrangementRegionEquivMapAffine e he hesymm A (ConnectedComponents.mk x) =
      ConnectedComponents.mk (complementHomeomorphMapAffine e he hesymm A x) := by
  simp [arrangementRegionEquivMapAffine]

private lemma regionSet_arrangementRegionEquivMapAffine (e : P₁ ≃ᵃ[ℝ] P₂) (he : Continuous e)
    (hesymm : Continuous e.symm) (A : Finset (AffineHyperplane ℝ P₁))
    (R : ArrangementRegion A) :
    regionSet (mapAffine e A) (arrangementRegionEquivMapAffine e he hesymm A R) =
      e '' regionSet A R := by
  ext q
  simp only [mem_regionSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hq, hEq⟩
    have hq' : e.symm q ∈ arrangementComplement A :=
      ((complementHomeomorphMapAffine e he hesymm A).symm ⟨q, hq⟩).2
    refine ⟨e.symm q, ⟨hq', ?_⟩, e.apply_symm_apply q⟩
    apply (arrangementRegionEquivMapAffine e he hesymm A).injective
    rw [arrangementRegionEquivMapAffine_mk]
    convert hEq using 2
    exact Subtype.ext (e.apply_symm_apply q)
  · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
    have hp' : e p ∈ arrangementComplement (mapAffine e A) :=
      (complementHomeomorphMapAffine e he hesymm A ⟨p, hp⟩).2
    exact ⟨hp', (arrangementRegionEquivMapAffine_mk e he hesymm A ⟨p, hp⟩).symm⟩

theorem arrangementRegionCount_mapAffine (e : P₁ ≃ᵃ[ℝ] P₂) (he : Continuous e)
    (hesymm : Continuous e.symm) (A : Finset (AffineHyperplane ℝ P₁)) :
    arrangementRegionCount (mapAffine e A) = arrangementRegionCount A :=
  (Nat.card_congr (arrangementRegionEquivMapAffine e he hesymm A)).symm

end HomeoTransport

section RelBoundedTransport

variable {V₁ P₁ V₂ P₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [FiniteDimensional ℝ V₁] [AddTorsor V₁ P₁] [TopologicalSpace P₁] [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [AddTorsor V₂ P₂] [TopologicalSpace P₂]

theorem arrangementRelBoundedRegionCount_mapAffine (e : P₁ ≃ᵃ[ℝ] P₂) (he : Continuous e)
    (hesymm : Continuous e.symm) (A : Finset (AffineHyperplane ℝ P₁)) :
    arrangementRelBoundedRegionCount (mapAffine e A) = arrangementRelBoundedRegionCount A := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P₁)
  rw [arrangementRelBoundedRegionCount_affine_def A p₀,
    arrangementRelBoundedRegionCount_affine_def (mapAffine e A) (e p₀)]
  let qEquiv : (V₁ ⧸ arrangementLineality A) ≃ₗ[ℝ]
      (V₂ ⧸ arrangementLineality (mapAffine e A)) :=
    Submodule.Quotient.equiv (arrangementLineality A) (arrangementLineality (mapAffine e A))
      e.linear (arrangementLineality_mapAffine e A).symm
  have _ : IsClosed (arrangementLineality A : Set V₁) :=
    (arrangementLineality A).isClosed_of_finiteDimensional
  have _ : IsClosed (arrangementLineality (mapAffine e A) : Set V₂) :=
    (arrangementLineality (mapAffine e A)).isClosed_of_finiteDimensional
  refine (Nat.card_congr (Equiv.subtypeEquiv (arrangementRegionEquivMapAffine e he hesymm A)
    fun R ↦ ?_)).symm
  have himg : ((fun q : P₂ ↦ (arrangementLineality (mapAffine e A)).mkQ (q -ᵥ e p₀)) ''
      regionSet (mapAffine e A) (arrangementRegionEquivMapAffine e he hesymm A R)) =
      qEquiv '' ((fun p : P₁ ↦ (arrangementLineality A).mkQ (p -ᵥ p₀)) '' regionSet A R) := by
    rw [regionSet_arrangementRegionEquivMapAffine, Set.image_image, Set.image_image]
    ext z
    simp only [Set.mem_image, qEquiv]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
    have hv : e p -ᵥ e p₀ = e.linear (p -ᵥ p₀) :=
      (e.toAffineMap.linear_apply_vsub p p₀).symm
    change (arrangementLineality (mapAffine e A)).mkQ (e p -ᵥ e p₀) = z ↔
      (arrangementLineality (mapAffine e A)).mkQ (e.linear (p -ᵥ p₀)) = z
    rw [hv]
  rw [himg, isBounded_image_linearEquiv qEquiv]

end RelBoundedTransport

section RestrictTransfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma continuous_vaddConst_symm (H₀ : AffineHyperplane ℝ V) (p₀ : ↥H₀) :
    Continuous ((AffineEquiv.vaddConst ℝ p₀).symm : ↥H₀ → ↥H₀.direction) := by
  change Continuous fun x : ↥H₀ ↦ (⟨x.1 - p₀.1, _⟩ : ↥H₀.direction)
  exact (continuous_subtype_val.sub continuous_const).subtype_mk _

private lemma continuous_vaddConst (H₀ : AffineHyperplane ℝ V) (p₀ : ↥H₀) :
    Continuous (AffineEquiv.vaddConst ℝ p₀ : ↥H₀.direction → ↥H₀) := by
  change Continuous fun v : ↥H₀.direction ↦ (⟨v.1 + p₀.1, _⟩ : ↥H₀)
  exact (continuous_subtype_val.add continuous_const).subtype_mk _

private lemma arrangementRegionCount_restrictAlong (A : Finset (AffineHyperplane ℝ V))
    (H₀ : AffineHyperplane ℝ V) (p₀ : ↥H₀) :
    arrangementRegionCount (restrictAlong A H₀ (AffineEquiv.vaddConst ℝ p₀).symm) =
      arrangementRegionCount (restrictAffine A H₀) := by
  rw [restrictAlong_def]
  exact arrangementRegionCount_mapAffine (AffineEquiv.vaddConst ℝ p₀).symm
    (continuous_vaddConst_symm H₀ p₀) (continuous_vaddConst H₀ p₀) (restrictAffine A H₀)

private lemma arrangementRank_restrictAlong (A : Finset (AffineHyperplane ℝ V))
    (H₀ : AffineHyperplane ℝ V) (p₀ : ↥H₀) :
    arrangementRank (restrictAlong A H₀ (AffineEquiv.vaddConst ℝ p₀).symm) =
      arrangementRank (restrictAffine A H₀) := by
  rw [restrictAlong_def]
  exact arrangementRank_mapAffine (AffineEquiv.vaddConst ℝ p₀).symm (restrictAffine A H₀)

private lemma arrangementRelBoundedRegionCount_restrictAlong [FiniteDimensional ℝ V]
    (A : Finset (AffineHyperplane ℝ V)) (H₀ : AffineHyperplane ℝ V) (p₀ : ↥H₀) :
    arrangementRelBoundedRegionCount (restrictAlong A H₀ (AffineEquiv.vaddConst ℝ p₀).symm) =
      arrangementRelBoundedRegionCount (restrictAffine A H₀) := by
  rw [restrictAlong_def]
  exact arrangementRelBoundedRegionCount_mapAffine (AffineEquiv.vaddConst ℝ p₀).symm
    (continuous_vaddConst_symm H₀ p₀) (continuous_vaddConst H₀ p₀) (restrictAffine A H₀)

end RestrictTransfer

end AffineTransport

/-! ### 4. Region and relatively bounded region deletion–restriction -/

section DeletionRestriction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The lineality of `A` is `H₀.direction ⊓ arrangementLineality (A.erase H₀)` for `H₀ ∈ A`. -/
theorem lineality_erase_inter_direction {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    arrangementLineality A = H₀.direction ⊓ arrangementLineality (A.erase H₀) := by
  ext v
  simp only [mem_arrangementLineality_iff, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨h H₀ hH₀, fun H hH ↦ h H (Finset.mem_of_mem_erase hH)⟩,
    fun ⟨h0, h'⟩ H hH ↦ ?_⟩
  by_cases heq : H = H₀
  · exact heq ▸ h0
  · exact h' H (Finset.mem_erase.mpr ⟨heq, hH⟩)

omit [FiniteDimensional ℝ V] in
private lemma mem_complement_restrictAffine_iff {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (_hH₀ : H₀ ∈ A) (y : ↥H₀) :
    y ∈ arrangementComplement (restrictAffine A H₀) ↔
      (y : V) ∈ arrangementComplement (A.erase H₀) := by
  rw [mem_arrangementComplement_iff, mem_arrangementComplement_iff]
  constructor
  · intro hy H hH hyH
    obtain ⟨hne, hHA⟩ := Finset.mem_erase.mp hH
    by_cases hinter : ((H₀ : Set V) ∩ (H : Set V)).Nonempty
    · exact hy (restrictHyperplane hne hinter)
        (mem_restrictAffine_iff.mpr ⟨H, hHA, hne, hinter, rfl⟩)
        ((mem_restrictHyperplane_iff hne hinter).mpr hyH)
    · exact Set.disjoint_left.mp
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter)) y.2 hyH
  · intro hy K hK hmem
    obtain ⟨H, hHA, hne, hinter, rfl⟩ := mem_restrictAffine_iff.mp hK
    exact hy H (Finset.mem_erase.mpr ⟨hne, hHA⟩) ((mem_restrictHyperplane_iff hne hinter).mp hmem)

private lemma mem_regionSet_of_sub_eq {A : Finset (AffineHyperplane ℝ V)}
    {R : ArrangementRegion A} {x : V} (hx : x ∈ regionSet A R) {y : V}
    (_hy : y ∈ arrangementComplement A)
    (hsign : ∀ H : ↥A, SignType.sign (H.1.toDualPair.1 y - H.1.toDualPair.2) =
      SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2)) :
    y ∈ regionSet A R := by
  rw [mem_regionSet_iff_sign] at hx ⊢
  exact fun H ↦ (hsign H).trans (hx H)

private lemma sign_const_of_disjoint_regionSet {A' : Finset (AffineHyperplane ℝ V)}
    {R' : ArrangementRegion A'} {H₀ : AffineHyperplane ℝ V}
    (hdisj : Disjoint (regionSet A' R') (H₀ : Set V))
    {x y : V} (hx : x ∈ regionSet A' R') (hy : y ∈ regionSet A' R') :
    SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) =
      SignType.sign (H₀.toDualPair.1 y - H₀.toDualPair.2) := by
  have hx0 : H₀.toDualPair.1 x - H₀.toDualPair.2 ≠ 0 := by
    rw [ne_eq, mem_dualPair_zero_iff]; exact Set.disjoint_left.mp hdisj hx
  have hy0 : H₀.toDualPair.1 y - H₀.toDualPair.2 ≠ 0 := by
    rw [ne_eq, mem_dualPair_zero_iff]; exact Set.disjoint_left.mp hdisj hy
  have no_opp : ∀ a b : V, a ∈ regionSet A' R' → b ∈ regionSet A' R' →
      H₀.toDualPair.1 a < H₀.toDualPair.2 → H₀.toDualPair.2 < H₀.toDualPair.1 b → False := by
    intro a b ha hb hlt hgt
    let t : ℝ := (H₀.toDualPair.2 - H₀.toDualPair.1 a) /
      (H₀.toDualPair.1 b - H₀.toDualPair.1 a)
    have hden : 0 < H₀.toDualPair.1 b - H₀.toDualPair.1 a := by linarith
    have hmem : (1 - t) • a + t • b ∈ regionSet A' R' := (convex_regionSet A' R') ha hb
      (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)))
      (div_nonneg (by linarith) hden.le) (by ring)
    have hval : (1 - t) • a + t • b ∈ (H₀ : Set V) := by
      rw [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have ht_eq : t * (H₀.toDualPair.1 b - H₀.toDualPair.1 a) =
          H₀.toDualPair.2 - H₀.toDualPair.1 a := div_mul_cancel₀ _ hden.ne'
      linarith
    exact Set.disjoint_left.mp hdisj hmem hval
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos <;>
    rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
  · rw [sign_neg hx_neg, sign_neg hy_neg]
  · exact (no_opp x y hx hy (sub_lt_zero.mp hx_neg) (sub_pos.mp hy_pos)).elim
  · exact (no_opp y x hy hx (sub_lt_zero.mp hy_neg) (sub_pos.mp hx_pos)).elim
  · rw [sign_pos hx_pos, sign_pos hy_pos]

private lemma cut_regionSet_nonempty_pos_neg {A' : Finset (AffineHyperplane ℝ V)}
    {R' : ArrangementRegion A'} {H₀ : AffineHyperplane ℝ V}
    (hcut : ((regionSet A' R') ∩ (H₀ : Set V)).Nonempty) :
    ((regionSet A' R') ∩ {x : V | H₀.toDualPair.2 < H₀.toDualPair.1 x}).Nonempty ∧
      ((regionSet A' R') ∩ {x : V | H₀.toDualPair.1 x < H₀.toDualPair.2}).Nonempty := by
  obtain ⟨x₀, hx₀R, hx₀H⟩ := hcut
  have hx₀_eq : H₀.toDualPair.1 x₀ = H₀.toDualPair.2 := by
    rwa [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff] at hx₀H
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : V, H₀.toDualPair.1 w₁ ≠ 0 := by
    by_contra h0; push Not at h0; exact H₀.toDualPair_fst_ne_zero (LinearMap.ext h0)
  let w : V := (H₀.toDualPair.1 w₁)⁻¹ • w₁
  have hw : H₀.toDualPair.1 w = 1 := by simp [w, hw₁]
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp (isOpen_regionSet A' R') x₀ hx₀R
  let δ : ℝ := r / (2 * (‖w‖ + 1))
  have hδ0 : 0 < δ := by positivity
  have hδnorm : δ * ‖w‖ < r := by
    have h2 : δ * ‖w‖ < δ * (‖w‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ0
    have h3 : δ * (‖w‖ + 1) = r / 2 := by
      dsimp [δ]; field_simp [show (‖w‖ + 1 : ℝ) ≠ 0 by positivity]
    linarith
  have hpos_ball : x₀ + δ • w ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ0.le]; exact hδnorm
  have hneg_ball : x₀ - δ • w ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ0.le]; exact hδnorm
  refine ⟨⟨x₀ + δ • w, hr hpos_ball, ?_⟩, ⟨x₀ - δ • w, hr hneg_ball, ?_⟩⟩
  · change H₀.toDualPair.2 < H₀.toDualPair.1 (x₀ + δ • w)
    rw [map_add, map_smul, hx₀_eq, hw, smul_eq_mul, mul_one]; linarith
  · change H₀.toDualPair.1 (x₀ - δ • w) < H₀.toDualPair.2
    rw [map_sub, map_smul, hx₀_eq, hw, smul_eq_mul, mul_one]; linarith

private lemma cut_regionSet_nonempty_of_bool {A' : Finset (AffineHyperplane ℝ V)}
    {R' : ArrangementRegion A'} {H₀ : AffineHyperplane ℝ V}
    (hcut : ((regionSet A' R') ∩ (H₀ : Set V)).Nonempty) (b : Bool) :
    ((regionSet A' R') ∩ {x : V |
      SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = if b then 1 else -1}).Nonempty := by
  cases b
  · obtain ⟨x, hxR, hxlt⟩ := (cut_regionSet_nonempty_pos_neg hcut).2
    exact ⟨x, hxR, sign_neg (sub_lt_zero.mpr hxlt)⟩
  · obtain ⟨x, hxR, hxgt⟩ := (cut_regionSet_nonempty_pos_neg hcut).1
    exact ⟨x, hxR, sign_pos (sub_pos.mpr hxgt)⟩

/-- Regions of `A.erase H₀` intersected by `H₀`. -/
abbrev CutRegion {A : Finset (AffineHyperplane ℝ V)} [DecidableEq (AffineHyperplane ℝ V)]
    (H₀ : AffineHyperplane ℝ V) : Type _ :=
  {R' : ArrangementRegion (A.erase H₀) // ((regionSet (A.erase H₀) R') ∩ (H₀ : Set V)).Nonempty}

/-- Regions of `A.erase H₀` disjoint from `H₀`. -/
abbrev UncutRegion {A : Finset (AffineHyperplane ℝ V)} [DecidableEq (AffineHyperplane ℝ V)]
    (H₀ : AffineHyperplane ℝ V) : Type _ :=
  {R' : ArrangementRegion (A.erase H₀) // Disjoint (regionSet (A.erase H₀) R') (H₀ : Set V)}

private def cutFiber {A : Finset (AffineHyperplane ℝ V)} [DecidableEq (AffineHyperplane ℝ V)]
    {H₀ : AffineHyperplane ℝ V} (R' : CutRegion (A := A) H₀) :
    Set ↥(arrangementComplement (restrictAffine A H₀)) :=
  {y | y.1.1 ∈ regionSet (A.erase H₀) R'.1}

private lemma cutFiber_isClopen {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (R' : CutRegion (A := A) H₀) : IsClopen (cutFiber R') := by
  let ι : ↥(arrangementComplement (restrictAffine A H₀)) →
      ↥(arrangementComplement (A.erase H₀)) :=
    fun y ↦ ⟨y.1.1, (mem_complement_restrictAffine_iff hH₀ y.1).mp y.2⟩
  have hpre : cutFiber R' = ι ⁻¹' (ConnectedComponents.mk ⁻¹' {R'.1}) := by
    ext y
    simp only [cutFiber, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      mem_regionSet_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(ι y).2, h⟩⟩
  rw [hpre]
  have hcl : IsClopen (ConnectedComponents.mk ⁻¹' ({R'.1} : Set (ArrangementRegion (A.erase H₀))))
    := by
    have heq : ConnectedComponents.mk ⁻¹' ({R'.1} : Set (ArrangementRegion (A.erase H₀))) =
        validSignFiber (A.erase H₀) (arrangementRegionEquivValidSign (A.erase H₀) R'.1) := by
      ext z
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hmk; rw [← hmk]
        simp only [validSignFiber, Set.mem_preimage, mem_signCell_iff]
        intro H
        exact ((congrFun (regionSign_mk (A.erase H₀) z) H).trans (signPattern_def _ _ _)).symm
      · intro hmem
        apply (arrangementRegionEquivValidSign (A.erase H₀)).injective
        apply Subtype.ext; ext H
        exact (congrFun (regionSign_mk (A.erase H₀) z) H).trans ((mem_signCell_iff.mp hmem) H)
    rw [heq]; exact validSignFiber_isClopen (A.erase H₀) _
  exact hcl.preimage ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

private lemma cutFiber_isConnected {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (R' : CutRegion (A := A) H₀) : IsConnected (cutFiber R') := by
  obtain ⟨x₀, hx₀R, hx₀H⟩ := R'.2
  let p₀ : ↥H₀ := ⟨x₀, hx₀H⟩
  let S : Set ↥H₀.direction := {v | v.1 + p₀.1 ∈ regionSet (A.erase H₀) R'.1}
  have hS_conv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦ by
    change (a • u.1 + b • v.1) + p₀.1 ∈ regionSet (A.erase H₀) R'.1
    have hsum : (a • u.1 + b • v.1) + p₀.1 = a • (u.1 + p₀.1) + b • (v.1 + p₀.1) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [hsum]; exact (convex_regionSet (A.erase H₀) R'.1) hu hv ha hb hab
  let T : Set ↥H₀ := (AffineEquiv.vaddConst ℝ p₀) '' S
  have hT_conn : IsConnected T := (hS_conv.isConnected ⟨0, by simpa [S, p₀] using hx₀R⟩).image _
    (continuous_vaddConst H₀ p₀).continuousOn
  have hT_eq : T = Subtype.val '' cutFiber R' := by
    ext y; constructor
    · rintro ⟨v, hvS, rfl⟩
      have hmem : AffineEquiv.vaddConst ℝ p₀ v ∈
          arrangementComplement (restrictAffine A H₀) := by
        rw [mem_complement_restrictAffine_iff hH₀]; exact regionSet_subset_complement R'.1 hvS
      exact ⟨⟨_, hmem⟩, hvS, rfl⟩
    · rintro ⟨⟨y', _⟩, hyR, rfl⟩
      have hyR' : y'.1 ∈ regionSet (A.erase H₀) R'.1 := hyR
      refine ⟨⟨y'.1 - p₀.1, H₀.1.vsub_mem_direction y'.2 p₀.2⟩, ?_, ?_⟩
      · change (y'.1 - p₀.1) + p₀.1 ∈ regionSet (A.erase H₀) R'.1
        rwa [sub_add_cancel]
      · ext; change (y'.1 - p₀.1) + p₀.1 = y'.1; exact sub_add_cancel _ _
  have hpre : IsPreconnected (cutFiber R') :=
    (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (hT_eq ▸ hT_conn.isPreconnected)
  obtain ⟨_, ⟨y, hy, rfl⟩⟩ := hT_eq ▸ hT_conn.nonempty
  exact ⟨⟨y, hy⟩, hpre⟩

omit [FiniteDimensional ℝ V] in
private lemma cutFiber_pairwise_disjoint {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} :
    Pairwise (Function.onFun Disjoint (cutFiber (A := A) (H₀ := H₀))) := by
  intro R₁ R₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  exact hne (Subtype.ext ((mem_regionSet_iff.mp hy₁).2.symm.trans (mem_regionSet_iff.mp hy₂).2))

omit [FiniteDimensional ℝ V] in
private lemma cutFiber_iUnion {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    ⋃ R' : CutRegion (A := A) H₀, cutFiber R' = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, cutFiber, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have hy' : y.1.1 ∈ arrangementComplement (A.erase H₀) :=
    (mem_complement_restrictAffine_iff hH₀ y.1).mp y.2
  let R' : ArrangementRegion (A.erase H₀) := ConnectedComponents.mk ⟨y.1.1, hy'⟩
  have hyR : y.1.1 ∈ regionSet (A.erase H₀) R' := mem_regionSet_iff.mpr ⟨hy', rfl⟩
  exact ⟨⟨R', ⟨y.1.1, hyR, y.1.2⟩⟩, hyR⟩

/-- Bijection between regions of `restrictAffine A H₀` and `H₀`-cut regions of `A.erase H₀`. -/
noncomputable def restrictRegionEquivCut {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    ArrangementRegion (restrictAffine A H₀) ≃ CutRegion (A := A) H₀ :=
  ConnectedComponents.equivOfIsClopenOfIsConnected
    (cutFiber_isClopen hH₀) cutFiber_pairwise_disjoint (cutFiber_iUnion hH₀)
    (cutFiber_isConnected hH₀)

/-- Underlying point set of a restricted region equals the `H₀`-slice of its cut region. -/
theorem regionSet_restrictRegionEquivCut {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (R₀ : ArrangementRegion (restrictAffine A H₀)) :
    Subtype.val '' regionSet (restrictAffine A H₀) R₀ =
      regionSet (A.erase H₀) (restrictRegionEquivCut hH₀ R₀).1 ∩ (H₀ : Set V) := by
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe R₀
  have hy' : y.1.1 ∈ arrangementComplement (A.erase H₀) :=
    (mem_complement_restrictAffine_iff hH₀ y.1).mp y.2
  let R' : CutRegion (A := A) H₀ :=
    ⟨ConnectedComponents.mk ⟨y.1.1, hy'⟩, ⟨y.1.1, mem_regionSet_iff.mpr ⟨hy', rfl⟩, y.1.2⟩⟩
  have hy_fib : y ∈ cutFiber R' := mem_regionSet_iff.mpr ⟨hy', rfl⟩
  have heq : restrictRegionEquivCut hH₀ (ConnectedComponents.mk y) = R' :=
    ConnectedComponents.equivOfIsClopenOfIsConnected_mk (cutFiber_isClopen hH₀)
      cutFiber_pairwise_disjoint (cutFiber_iUnion hH₀) (cutFiber_isConnected hH₀) y hy_fib
  rw [heq]
  have hcomp : connectedComponent y = cutFiber R' :=
    Set.Subset.antisymm ((cutFiber_isClopen hH₀ R').connectedComponent_subset hy_fib)
      ((cutFiber_isConnected hH₀ R').isPreconnected.subset_connectedComponent hy_fib)
  rw [regionSet_mk, hcomp]
  ext x; simp only [Set.mem_image, Set.mem_inter_iff]; constructor
  · rintro ⟨x', ⟨z, hzR, rfl⟩, rfl⟩; exact ⟨hzR, z.1.2⟩
  · rintro ⟨hxR, hxH⟩
    have hx' := (mem_complement_restrictAffine_iff hH₀ ⟨x, hxH⟩).mpr
      (regionSet_subset_complement R'.1 hxR)
    exact ⟨⟨x, hxH⟩, ⟨⟨⟨x, hxH⟩, hx'⟩, hxR, rfl⟩, rfl⟩

/-- The enclosing region in `A.erase H₀` containing a region of `A`. -/
noncomputable def parentRegion {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] (H₀ : AffineHyperplane ℝ V) (R : ArrangementRegion A) :
    ArrangementRegion (A.erase H₀) :=
  ConnectedComponents.mk ⟨(nonempty_regionSet R).some,
    arrangementComplement_subset_erase A H₀
      (regionSet_subset_complement R (nonempty_regionSet R).some_mem)⟩

/-- Every region of `A` is contained in its enclosing `parentRegion` of `A.erase H₀`. -/
theorem regionSet_subset_parentRegion {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] (H₀ : AffineHyperplane ℝ V) (R : ArrangementRegion A) :
    regionSet A R ⊆ regionSet (A.erase H₀) (parentRegion H₀ R) := by
  let x₀ : V := (nonempty_regionSet R).some
  have hx₀R : x₀ ∈ regionSet A R := (nonempty_regionSet R).some_mem
  have hx₀P : x₀ ∈ regionSet (A.erase H₀) (parentRegion H₀ R) :=
    mem_regionSet_iff.mpr ⟨arrangementComplement_subset_erase A H₀
      (regionSet_subset_complement R hx₀R), rfl⟩
  intro y hyR
  refine mem_regionSet_of_sub_eq hx₀P
    (arrangementComplement_subset_erase A H₀ (regionSet_subset_complement R hyR)) fun H ↦ ?_
  let H' : ↥A := ⟨H.1, Finset.mem_of_mem_erase H.2⟩
  exact ((mem_regionSet_iff_sign A R y).mp hyR H').trans
    ((mem_regionSet_iff_sign A R x₀).mp hx₀R H').symm

private noncomputable def splitInv {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    UncutRegion (A := A) H₀ ⊕ (CutRegion (A := A) H₀ × Bool) → ArrangementRegion A
  | Sum.inl ⟨R', hdisj⟩ =>
    let x := (nonempty_regionSet R').some
    have hxR : x ∈ regionSet (A.erase H₀) R' := (nonempty_regionSet R').some_mem
    have hxA : x ∈ arrangementComplement A := by
      rw [mem_arrangementComplement_iff]; intro H hH
      by_cases heq : H = H₀
      · exact heq ▸ Set.disjoint_left.mp hdisj hxR
      · exact mem_arrangementComplement_iff.mp (regionSet_subset_complement R' hxR) H
          (Finset.mem_erase.mpr ⟨heq, hH⟩)
    ConnectedComponents.mk ⟨x, hxA⟩
  | Sum.inr (⟨R', hcut⟩, b) =>
    let x := (cut_regionSet_nonempty_of_bool hcut b).some
    have hx := (cut_regionSet_nonempty_of_bool hcut b).some_mem
    have hxA : x ∈ arrangementComplement A := by
      rw [mem_arrangementComplement_iff]; intro H hH
      by_cases heq : H = H₀
      · subst heq; rw [← mem_dualPair_zero_iff]
        intro h0
        have hs : SignType.sign (H.toDualPair.1 x - H.toDualPair.2) = if b then 1 else -1 := hx.2
        rw [h0, sign_zero] at hs; cases b <;> simp at hs
      · exact mem_arrangementComplement_iff.mp (regionSet_subset_complement R' hx.1) H
          (Finset.mem_erase.mpr ⟨heq, hH⟩)
    ConnectedComponents.mk ⟨x, hxA⟩

/-- Partition of `ArrangementRegion A` into uncut regions and split cut regions across `H₀ ∈ A`. -/
noncomputable def arrangementRegionEquivSplit {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    ArrangementRegion A ≃ UncutRegion (A := A) H₀ ⊕ (CutRegion (A := A) H₀ × Bool) :=
  let toFun : ArrangementRegion A → UncutRegion (A := A) H₀ ⊕ (CutRegion (A := A) H₀ × Bool) := by
    classical
    exact fun R ↦ if h : Disjoint (regionSet (A.erase H₀) (parentRegion H₀ R)) (H₀ : Set V)
      then Sum.inl ⟨parentRegion H₀ R, h⟩
      else Sum.inr (⟨parentRegion H₀ R, Set.not_disjoint_iff_nonempty_inter.mp h⟩,
        decide (regionSign A R ⟨H₀, hH₀⟩ = 1))
  { toFun := toFun
    invFun := splitInv hH₀
    left_inv := fun R ↦ by
      classical
      dsimp only [toFun, splitInv]
      split_ifs with hdisj
      · obtain ⟨x, hx⟩ := nonempty_regionSet R
        have hxP := regionSet_subset_parentRegion H₀ R hx
        let y := (nonempty_regionSet (parentRegion H₀ R)).some
        have hyP : y ∈ regionSet (A.erase H₀) (parentRegion H₀ R) :=
          (nonempty_regionSet _).some_mem
        apply regionSign_injective A; ext H
        have hx_s : regionSign A R H = SignType.sign (H.1.toDualPair.1 x - H.1.toDualPair.2) :=
          ((mem_regionSet_iff_sign A R x).mp hx H).symm
        rw [hx_s, regionSign_mk, signPattern_def]
        by_cases heq : H.1 = H₀
        · subst heq; exact (sign_const_of_disjoint_regionSet hdisj hxP hyP).symm
        · exact ((mem_regionSet_iff_sign _ _ y).mp hyP
            ⟨H.1, Finset.mem_erase.mpr ⟨heq, H.2⟩⟩).trans
            ((mem_regionSet_iff_sign _ _ x).mp hxP
              ⟨H.1, Finset.mem_erase.mpr ⟨heq, H.2⟩⟩).symm
      · have hcut := Set.not_disjoint_iff_nonempty_inter.mp hdisj
        obtain ⟨x, hx⟩ := nonempty_regionSet R
        have hxP := regionSet_subset_parentRegion H₀ R hx
        let b := decide (regionSign A R ⟨H₀, hH₀⟩ = 1)
        let y := (cut_regionSet_nonempty_of_bool hcut b).some
        have hy := (cut_regionSet_nonempty_of_bool hcut b).some_mem
        apply regionSign_injective A; ext H; rw [regionSign_mk, signPattern_def]
        by_cases heq : H.1 = H₀
        · have hsub : H = ⟨H₀, hH₀⟩ := Subtype.ext heq; subst hsub
          have hb_eq : regionSign A R ⟨H₀, hH₀⟩ = if b then 1 else -1 := by
            have h0 := regionSign_ne_zero A R ⟨H₀, hH₀⟩
            by_cases h1 : regionSign A R ⟨H₀, hH₀⟩ = 1
            · simp [b, h1]
            · rcases SignType.trichotomy (regionSign A R ⟨H₀, hH₀⟩) with h | h | h
              · simp [b, h]
              · exact (h0 h).elim
              · exact (h1 h).elim
          (conv_rhs => rw [hb_eq]); dsimp only
          have hy2 := Set.mem_ofPred_eq ▸ hy.2; exact hy2
        · exact ((mem_regionSet_iff_sign _ _ y).mp hy.1 ⟨H.1, Finset.mem_erase.mpr ⟨heq,
            H.2⟩⟩).trans (((mem_regionSet_iff_sign _ _ x).mp hxP
            ⟨H.1, Finset.mem_erase.mpr ⟨heq, H.2⟩⟩).symm.trans
            ((mem_regionSet_iff_sign A R x).mp hx H))
    right_inv := fun s ↦ by
      classical
      rcases s with ⟨R', hdisj⟩ | ⟨⟨R', hcut⟩, b⟩
      · have hxR := (nonempty_regionSet R').some_mem
        have hxA : (nonempty_regionSet R').some ∈
            regionSet A (splitInv hH₀ (Sum.inl ⟨R', hdisj⟩)) := by
          dsimp only [splitInv]; exact mem_regionSet_iff.mpr ⟨_, rfl⟩
        have hp : parentRegion H₀ (splitInv hH₀ (Sum.inl ⟨R', hdisj⟩)) = R' :=
          (mem_regionSet_iff.mp (regionSet_subset_parentRegion H₀ _ hxA)).2.symm.trans
            (mem_regionSet_iff.mp hxR).2
        dsimp only [toFun]; split_ifs with h
        · exact congrArg Sum.inl (Subtype.ext hp)
        · exact (by rw [hp] at h; exact h hdisj)
      · have hx := (cut_regionSet_nonempty_of_bool hcut b).some_mem
        have hxA : (cut_regionSet_nonempty_of_bool hcut b).some ∈
            regionSet A (splitInv hH₀ (Sum.inr (⟨R', hcut⟩, b))) := by
          dsimp only [splitInv]; exact mem_regionSet_iff.mpr ⟨_, rfl⟩
        have hp : parentRegion H₀ (splitInv hH₀ (Sum.inr (⟨R', hcut⟩, b))) = R' :=
          (mem_regionSet_iff.mp (regionSet_subset_parentRegion H₀ _ hxA)).2.symm.trans
            (mem_regionSet_iff.mp hx.1).2
        dsimp only [toFun]; split_ifs with h
        · exfalso; obtain ⟨z, hzR, hzH⟩ := hcut; exact Set.disjoint_left.mp (hp ▸ h) hzR hzH
        · have hsign : regionSign A (splitInv hH₀ (Sum.inr (⟨R', hcut⟩, b))) ⟨H₀, hH₀⟩ =
              if b then 1 else -1 := by
            dsimp only [splitInv]; rw [regionSign_mk, signPattern_def]; exact hx.2
          refine congrArg Sum.inr (Prod.ext (Subtype.ext hp) ?_); cases b <;> simp [hsign] }

/-- Point set of an uncut split region equals its parent region set in `A.erase H₀`. -/
theorem regionSet_eq_of_split_inl {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    {R : ArrangementRegion A} {R' : UncutRegion (A := A) H₀}
    (hsplit : arrangementRegionEquivSplit hH₀ R = Sum.inl R') :
    regionSet A R = regionSet (A.erase H₀) R'.1 := by
  have hR : R = splitInv hH₀ (Sum.inl R') :=
    (arrangementRegionEquivSplit hH₀).eq_symm_apply.mpr hsplit
  let x := (nonempty_regionSet R'.1).some
  have hxR' : x ∈ regionSet (A.erase H₀) R'.1 := (nonempty_regionSet R'.1).some_mem
  have hxR : x ∈ regionSet A R := by rw [hR]; exact mem_regionSet_iff.mpr ⟨_, rfl⟩
  have hparent : parentRegion H₀ R = R'.1 :=
    (mem_regionSet_iff.mp (regionSet_subset_parentRegion H₀ R hxR)).2.symm.trans
      (mem_regionSet_iff.mp hxR').2
  refine Set.Subset.antisymm (hparent ▸ regionSet_subset_parentRegion H₀ R) fun y hyR' ↦ ?_
  have hyA : y ∈ arrangementComplement A := by
    rw [mem_arrangementComplement_iff]; intro H hH; by_cases heq : H = H₀
    · exact heq ▸ Set.disjoint_left.mp R'.2 hyR'
    · exact mem_arrangementComplement_iff.mp (regionSet_subset_complement R'.1 hyR') H
        (Finset.mem_erase.mpr ⟨heq, hH⟩)
  refine mem_regionSet_of_sub_eq hxR hyA fun H ↦ ?_
  by_cases heq : H.1 = H₀
  · subst heq; exact sign_const_of_disjoint_regionSet R'.2 hyR' hxR'
  · exact ((mem_regionSet_iff_sign _ _ y).mp hyR' ⟨H.1, Finset.mem_erase.mpr ⟨heq, H.2⟩⟩).trans
      ((mem_regionSet_iff_sign _ _ x).mp hxR' ⟨H.1, Finset.mem_erase.mpr ⟨heq, H.2⟩⟩).symm

/-- Point set of a split cut region equals the intersection of its parent region with an open
half-space determined by `H₀`. -/
theorem regionSet_eq_of_split_inr {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    {R : ArrangementRegion A} {R' : CutRegion (A := A) H₀} {b : Bool}
    (hsplit : arrangementRegionEquivSplit hH₀ R = Sum.inr (R', b)) :
    regionSet A R = regionSet (A.erase H₀) R'.1 ∩
      {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = if b then 1 else -1} := by
  have hR : R = splitInv hH₀ (Sum.inr (R', b)) :=
    (arrangementRegionEquivSplit hH₀).eq_symm_apply.mpr hsplit
  let x₀ := (cut_regionSet_nonempty_of_bool R'.2 b).some
  have hx₀ := (cut_regionSet_nonempty_of_bool R'.2 b).some_mem
  have hx₀R : x₀ ∈ regionSet A R := by rw [hR]; exact mem_regionSet_iff.mpr ⟨_, rfl⟩
  have hparent : parentRegion H₀ R = R'.1 :=
    (mem_regionSet_iff.mp (regionSet_subset_parentRegion H₀ R hx₀R)).2.symm.trans
      (mem_regionSet_iff.mp hx₀.1).2
  have hsign0 : regionSign A R ⟨H₀, hH₀⟩ = if b then 1 else -1 := by
    rw [hR]; dsimp only [splitInv]; rw [regionSign_mk, signPattern_def]; exact hx₀.2
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
  · intro hxR; refine ⟨hparent ▸ regionSet_subset_parentRegion H₀ R hxR, ?_⟩
    rw [← hsign0]; exact (mem_regionSet_iff_sign A R x).mp hxR ⟨H₀, hH₀⟩
  · rintro ⟨hxR', hxsign⟩
    have hxH₀ : x ∉ (H₀ : Set V) := by
      rw [← mem_dualPair_zero_iff]; intro h0; rw [h0, sign_zero] at hxsign
      cases b <;> simp at hxsign
    have hxA : x ∈ arrangementComplement A := by
      rw [mem_arrangementComplement_iff]; intro H hH; by_cases heq : H = H₀
      · exact heq ▸ hxH₀
      · exact mem_arrangementComplement_iff.mp (regionSet_subset_complement R'.1 hxR') H
          (Finset.mem_erase.mpr ⟨heq, hH⟩)
    refine mem_regionSet_of_sub_eq hx₀R hxA fun H ↦ ?_
    by_cases heq : H.1 = H₀
    · have hsub : H = ⟨H₀, hH₀⟩ := Subtype.ext heq; subst hsub
      exact hxsign.trans (hsign0.symm.trans
        ((mem_regionSet_iff_sign A R x₀).mp hx₀R ⟨H₀, hH₀⟩).symm)
    · exact ((mem_regionSet_iff_sign _ _ x).mp hxR' ⟨H.1, Finset.mem_erase.mpr ⟨heq, H.2⟩⟩).trans
        ((mem_regionSet_iff_sign _ _ x₀).mp hx₀.1 ⟨H.1, Finset.mem_erase.mpr ⟨heq, H.2⟩⟩).symm

theorem arrangementRegionCount_eq_add {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    arrangementRegionCount A =
      arrangementRegionCount (A.erase H₀) + arrangementRegionCount (restrictAffine A H₀) := by
  classical
  have hpart : ArrangementRegion (A.erase H₀) ≃ UncutRegion (A := A) H₀ ⊕ CutRegion (A := A) H₀ :=
    { toFun := fun R' ↦ if h : Disjoint (regionSet (A.erase H₀) R') (H₀ : Set V)
        then Sum.inl ⟨R', h⟩ else Sum.inr ⟨R', Set.not_disjoint_iff_nonempty_inter.mp h⟩
      invFun := fun s ↦ match s with | Sum.inl x => x.1 | Sum.inr x => x.1
      left_inv := fun R' ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨R', h⟩ | ⟨R', h⟩ <;> dsimp
        · split_ifs; rfl
        · split_ifs with h' <;>
            first | exact (Set.not_disjoint_iff_nonempty_inter.mpr h h').elim | rfl }
  have _ : Finite (UncutRegion (A := A) H₀) := Subtype.finite
  have _ : Finite (CutRegion (A := A) H₀) := Subtype.finite
  have hA := Nat.card_congr (arrangementRegionEquivSplit hH₀)
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hA
  have hA' := Nat.card_congr hpart; rw [Nat.card_sum] at hA'
  have hA₀ := Nat.card_congr (restrictRegionEquivCut hH₀)
  rw [arrangementRegionCount_def, arrangementRegionCount_def, arrangementRegionCount_def]; omega

end DeletionRestriction

end Combinatorics.ZaslavskyWhitneyEdmonds
