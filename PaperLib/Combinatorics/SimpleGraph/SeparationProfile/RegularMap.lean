/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CoarseWiring.Basic
public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular Maps and Separation-Profile Monotonicity

This module develops Benjamini--Schramm--Timár `(K, C)`-regular maps and injective regular maps
between simple graphs (`PaperLib.SimpleGraph.IsRegularMap`,
`PaperLib.SimpleGraph.IsInjectiveRegularMap`), bridges them to quasi-isometric embeddings,
`SimpleGraph.IsRegularGraphMap`, and Cayley graphs of finitely generated groups, proves the
connected-induced-subgraph reduction for `PaperLib.SimpleGraph.separationProfile`, proves
logarithm-free monotonicity of separation profiles under regular maps into bounded-degree graphs,
and develops the eventual (no additive constant) asymptotic order
`PaperLib.SimpleGraph.EventualAsympLE`.

## Main declarations

- **Regular maps**: `PaperLib.SimpleGraph.IsRegularMap`, `PaperLib.SimpleGraph.isRegularMap_iff`,
  `PaperLib.SimpleGraph.IsRegularMap.mono`, `PaperLib.SimpleGraph.IsRegularMap.id`,
  `PaperLib.SimpleGraph.IsRegularMap.comp`, `PaperLib.SimpleGraph.IsRegularMap.of_adj`,
  `PaperLib.SimpleGraph.IsRegularMap.dist_le`, `PaperLib.SimpleGraph.IsInjectiveRegularMap`,
  `PaperLib.SimpleGraph.isInjectiveRegularMap_iff`,
  `PaperLib.SimpleGraph.isInjectiveRegularMap_iff_isRegularMap_one`,
  `PaperLib.SimpleGraph.IsInjectiveRegularMap.id`,
  `PaperLib.SimpleGraph.IsInjectiveRegularMap.comp`,
  `PaperLib.SimpleGraph.IsInjectiveRegularMap.of_adj`.
- **Bridges**: `PaperLib.SimpleGraph.IsRegularMap.of_isQuasiIsometricEmbedding`,
  `PaperLib.SimpleGraph.IsRegularMap.isRegularGraphMap`,
  `PaperLib.SimpleGraph.hasMaxDegreeLE_mulCayley`,
  `PaperLib.SimpleGraph.exists_isInjectiveRegularMap_mulCayley_of_monoidHom`,
  `PaperLib.SimpleGraph.exists_isInjectiveRegularMap_mulCayley_id`,
  `PaperLib.SimpleGraph.exists_isInjectiveRegularMap_mulCayley_subgroup`.
- **Connected-subgraph reduction**:
  `PaperLib.SimpleGraph.cutNumber_eq_zero_or_exists_connectedComponent_le`,
  `PaperLib.SimpleGraph.cutNumber_le_of_forall_connectedComponent`,
  `PaperLib.SimpleGraph.separationProfile_le_of_forall_connected`.
- **Separation-profile monotonicity**: `PaperLib.SimpleGraph.separationProfile_le_of_isRegularMap`,
  `PaperLib.SimpleGraph.asympLE_separationProfile_of_isRegularMap`,
  `PaperLib.SimpleGraph.asympLE_separationProfile_mulCayley_subgroup`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_mulCayley`.
- **Eventual asymptotic order**: `PaperLib.SimpleGraph.EventualAsympLE`,
  `PaperLib.SimpleGraph.EventualAsympEquiv`, `PaperLib.SimpleGraph.EventualAsympLE.refl`,
  `PaperLib.SimpleGraph.EventualAsympEquiv.symm`, `PaperLib.SimpleGraph.EventualAsympLE.mono_left`,
  `PaperLib.SimpleGraph.EventualAsympLE.mono_right`, `PaperLib.SimpleGraph.EventualAsympLE.trans`,
  `PaperLib.SimpleGraph.asympLE_iff_eventualAsympLE`,
  `PaperLib.SimpleGraph.one_le_separationProfile_of_nonempty`,
  `PaperLib.SimpleGraph.asympLE_separationProfile_iff_eventualAsympLE`,
  `PaperLib.SimpleGraph.eventualAsympLE_separationProfile_of_isRegularMap`,
  `PaperLib.SimpleGraph.eventualAsympEquiv_separationProfile_mulCayley`.
- **Examples**: `PaperLib.SimpleGraph.isRegularMap_modTwo_completeGraph_fin4`,
  `PaperLib.SimpleGraph.not_isInjectiveRegularMap_modTwo_completeGraph_fin4`,
  `PaperLib.SimpleGraph.not_isRegularMap_top_bot_fin4`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_mulCayley_int`,
  `PaperLib.SimpleGraph.not_eventualAsympLE_id_const_one`.
-/

public section

open Finset Set
open _root_.SimpleGraph
open scoped ENNReal

namespace PaperLib.SimpleGraph

/-! ### Private Arithmetic and Cardinality Helpers -/

private lemma le_natFloor_of_toENNReal_le {n : ℕ∞} {R : ℝ} (hR : 0 ≤ R)
    (h : n.toENNReal ≤ ENNReal.ofReal R) : n ≤ (⌊R⌋₊ : ℕ∞) := by
  have hne : n ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.toENNReal_top] at h
    exact absurd (top_le_iff.mp h) ENNReal.ofReal_ne_top
  lift n to ℕ using hne
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hR] at h
  exact Nat.cast_le.mpr (Nat.le_floor h)

private lemma encard_biUnion_finset_le {α β : Type*} (t : Finset α) (f : α → Set β) :
    (⋃ x ∈ (t : Set α), f x).encard ≤ ∑ x ∈ t, (f x).encard := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hxt]
    exact (Set.encard_union_le _ _).trans (add_le_add_right ih _)

private lemma encard_biUnion_le_mul {α β : Type*} {s : Set α} {f : α → Set β} {a b : ℕ}
    (hs : s.encard ≤ a) (hf : ∀ x ∈ s, (f x).encard ≤ b) :
    (⋃ x ∈ s, f x).encard ≤ (a * b : ℕ) := by
  have hfin : s.Finite := Set.finite_of_encard_le_coe hs
  calc (⋃ x ∈ s, f x).encard = (⋃ x ∈ (hfin.toFinset : Set α), f x).encard := by simp
    _ ≤ ∑ x ∈ hfin.toFinset, (f x).encard := encard_biUnion_finset_le hfin.toFinset f
    _ ≤ ∑ _x ∈ hfin.toFinset, (b : ℕ∞) :=
        Finset.sum_le_sum fun x hx ↦ hf x (hfin.mem_toFinset.mp hx)
    _ = s.encard * b := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
    _ ≤ (a : ℕ∞) * b := mul_le_mul_left hs b
    _ = ((a * b : ℕ) : ℕ∞) := by norm_cast

/-! ### 1. Benjamini--Schramm--Timár Regular Maps -/

section RegularMaps

variable {V W U : Type*}

/-- A map `φ : V → W` between simple graphs `A` and `B` is `(K, C)`-regular (Benjamini, Schramm,
and Timár) if `0 < K`, `1 ≤ C`, `φ` is `K`-Lipschitz for extended graph distances, and every fiber
`φ ⁻¹' {y}` has cardinality at most `C`. -/
def IsRegularMap (K C : ℝ) (A : SimpleGraph V) (B : SimpleGraph W) (φ : V → W) : Prop :=
  0 < K ∧ 1 ≤ C ∧
    (∀ x y : V, (B.edist (φ x) (φ y)).toENNReal ≤ ENNReal.ofReal K * (A.edist x y).toENNReal) ∧
    (∀ y : W, ((φ ⁻¹' {y}).encard).toENNReal ≤ ENNReal.ofReal C)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsRegularMap`. -/
theorem isRegularMap_def (K C : ℝ) (A : SimpleGraph V) (B : SimpleGraph W) (φ : V → W) :
    IsRegularMap K C A B φ =
      (0 < K ∧ 1 ≤ C ∧
        (∀ x y : V, (B.edist (φ x) (φ y)).toENNReal ≤
          ENNReal.ofReal K * (A.edist x y).toENNReal) ∧
        (∀ y : W, ((φ ⁻¹' {y}).encard).toENNReal ≤ ENNReal.ofReal C)) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsRegularMap`. -/
theorem isRegularMap_iff (K C : ℝ) (A : SimpleGraph V) (B : SimpleGraph W) (φ : V → W) :
    IsRegularMap K C A B φ ↔
      0 < K ∧ 1 ≤ C ∧
        (∀ x y : V, (B.edist (φ x) (φ y)).toENNReal ≤
          ENNReal.ofReal K * (A.edist x y).toENNReal) ∧
        (∀ y : W, ((φ ⁻¹' {y}).encard).toENNReal ≤ ENNReal.ofReal C) := Iff.rfl

section RegularMapAPI
variable {K C : ℝ} {A : SimpleGraph V} {B : SimpleGraph W} {φ : V → W}

/-- Strict positivity of the Lipschitz constant of a regular map. -/
theorem IsRegularMap.pos (h : IsRegularMap K C A B φ) : 0 < K := h.1

/-- Lower bound `1 ≤ C` on the fiber multiplicity constant of a regular map. -/
theorem IsRegularMap.one_le (h : IsRegularMap K C A B φ) : 1 ≤ C := h.2.1

/-- Extended graph-distance Lipschitz bound for a regular map. -/
theorem IsRegularMap.edist_le (h : IsRegularMap K C A B φ) (x y : V) :
    (B.edist (φ x) (φ y)).toENNReal ≤ ENNReal.ofReal K * (A.edist x y).toENNReal := h.2.2.1 x y

/-- Pointwise extended fiber cardinality bound for a regular map. -/
theorem IsRegularMap.encard_preimage_le (h : IsRegularMap K C A B φ) (y : W) :
    ((φ ⁻¹' {y}).encard).toENNReal ≤ ENNReal.ofReal C := h.2.2.2 y

/-- Adjacent vertices in `A` map to vertices at extended distance at most `⌊K⌋₊` in `B`. -/
theorem IsRegularMap.edist_adj_le (h : IsRegularMap K C A B φ) {x y : V} (hadj : A.Adj x y) :
    B.edist (φ x) (φ y) ≤ (⌊K⌋₊ : ℕ∞) := by
  have hed := h.edist_le x y
  rw [edist_eq_one_iff_adj.mpr hadj, ENat.toENNReal_one, mul_one] at hed
  exact le_natFloor_of_toENNReal_le h.pos.le hed

/-- Every fiber `φ ⁻¹' {y}` of a `(K, C)`-regular map has extended cardinality at most `⌊C⌋₊`. -/
theorem IsRegularMap.encard_preimage_le_floor (h : IsRegularMap K C A B φ) (y : W) :
    (φ ⁻¹' {y}).encard ≤ (⌊C⌋₊ : ℕ∞) :=
  le_natFloor_of_toENNReal_le (zero_le_one.trans h.one_le) (h.encard_preimage_le y)

/-- Monotonicity of `PaperLib.SimpleGraph.IsRegularMap` in both constants `K` and `C`. -/
theorem IsRegularMap.mono {K' C' : ℝ} (h : IsRegularMap K C A B φ) (hK : K ≤ K') (hC : C ≤ C') :
    IsRegularMap K' C' A B φ :=
  ⟨h.pos.trans_le hK, h.one_le.trans hC,
    fun x y ↦ (h.edist_le x y).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) _),
    fun y ↦ (h.encard_preimage_le y).trans (ENNReal.ofReal_le_ofReal hC)⟩

/-- Constructing a `(K, C)`-regular map from the single-edge distance bound and fiber bound. -/
theorem IsRegularMap.of_adj (hK : 0 < K) (hC : 1 ≤ C)
    (hadj : ∀ x y : V, A.Adj x y → (B.edist (φ x) (φ y)).toENNReal ≤ ENNReal.ofReal K)
    (hfib : ∀ y : W, ((φ ⁻¹' {y}).encard).toENNReal ≤ ENNReal.ofReal C) :
    IsRegularMap K C A B φ := by
  refine ⟨hK, hC, fun x y ↦ ?_, hfib⟩
  by_cases hr : A.Reachable x y
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp]; clear hp hr
    induction p with
    | nil => simp
    | @cons u v z huv q ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, ENat.toENNReal_add, ENat.toENNReal_one,
        mul_add, mul_one]
      calc (B.edist (φ u) (φ z)).toENNReal
          ≤ (B.edist (φ u) (φ v) + B.edist (φ v) (φ z)).toENNReal :=
            ENat.toENNReal_mono B.edist_triangle
        _ = (B.edist (φ u) (φ v)).toENNReal + (B.edist (φ v) (φ z)).toENNReal :=
            ENat.toENNReal_add _ _
        _ ≤ ENNReal.ofReal K + ENNReal.ofReal K * ((q.length : ℕ∞)).toENNReal :=
            add_le_add (hadj u v huv) ih
        _ = ENNReal.ofReal K * ((q.length : ℕ∞)).toENNReal + ENNReal.ofReal K := add_comm _ _
  · rw [edist_eq_top_of_not_reachable hr, ENat.toENNReal_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
    exact le_top

/-- On reachable vertices of `A`, a `(K, C)`-regular map satisfies
`(B.dist (φ x) (φ y) : ℝ) ≤ K * (A.dist x y : ℝ)`. -/
theorem IsRegularMap.dist_le_of_reachable (h : IsRegularMap K C A B φ) {x y : V}
    (hr : A.Reachable x y) : (B.dist (φ x) (φ y) : ℝ) ≤ K * (A.dist x y : ℝ) := by
  have hed := h.edist_le x y
  rw [← hr.coe_dist_eq_edist, ENat.toENNReal_coe] at hed
  have hBne : B.edist (φ x) (φ y) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.toENNReal_top] at hed
    exact absurd (top_le_iff.mp hed)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
  have hBr : B.Reachable (φ x) (φ y) := edist_ne_top_iff_reachable.mp hBne
  rw [← hBr.coe_dist_eq_edist, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h.pos.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.pos.le (Nat.cast_nonneg _))] at hed
  exact hed

/-- On a connected domain graph `A`, a `(K, C)`-regular map satisfies
`(B.dist (φ x) (φ y) : ℝ) ≤ K * (A.dist x y : ℝ)` for all `x, y : V`. -/
theorem IsRegularMap.dist_le (h : IsRegularMap K C A B φ) (hA : A.Connected) (x y : V) :
    (B.dist (φ x) (φ y) : ℝ) ≤ K * (A.dist x y : ℝ) :=
  h.dist_le_of_reachable (hA x y)

end RegularMapAPI

/-- The identity map is `(1, 1)`-regular on any simple graph. -/
theorem IsRegularMap.id (A : SimpleGraph V) : IsRegularMap 1 1 A A id :=
  ⟨zero_lt_one, le_rfl, fun _ _ ↦ by simp, fun _ ↦ by simp [Set.preimage_id]⟩

/-- Composition of a `(K₁, C₁)`-regular map and a `(K₂, C₂)`-regular map is
`(K₁ * K₂, C₁ * C₂)`-regular. -/
theorem IsRegularMap.comp {K₁ C₁ K₂ C₂ : ℝ} {A : SimpleGraph V} {B : SimpleGraph W}
    {D : SimpleGraph U} {φ : V → W} {ψ : W → U}
    (hφ : IsRegularMap K₁ C₁ A B φ) (hψ : IsRegularMap K₂ C₂ B D ψ) :
    IsRegularMap (K₁ * K₂) (C₁ * C₂) A D (ψ ∘ φ) := by
  have hC₁ : 0 ≤ C₁ := zero_le_one.trans hφ.one_le
  have hC₂ : 0 ≤ C₂ := zero_le_one.trans hψ.one_le
  refine ⟨mul_pos hφ.pos hψ.pos, one_le_mul_of_one_le_of_one_le hφ.one_le hψ.one_le,
    fun x y ↦ ?_, fun z ↦ ?_⟩
  · calc (D.edist (ψ (φ x)) (ψ (φ y))).toENNReal
        ≤ ENNReal.ofReal K₂ * (B.edist (φ x) (φ y)).toENNReal := hψ.edist_le (φ x) (φ y)
      _ ≤ ENNReal.ofReal K₂ * (ENNReal.ofReal K₁ * (A.edist x y).toENNReal) :=
          mul_le_mul_right (hφ.edist_le x y) _
      _ = ENNReal.ofReal (K₁ * K₂) * (A.edist x y).toENNReal := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal K₂), ENNReal.ofReal_mul hφ.pos.le]
  · have hpre : (ψ ∘ φ) ⁻¹' {z} = ⋃ y ∈ ψ ⁻¹' {z}, φ ⁻¹' {y} := by ext x; simp
    have hbi : ((ψ ∘ φ) ⁻¹' {z}).encard ≤ ((⌊C₂⌋₊ * ⌊C₁⌋₊ : ℕ) : ℕ∞) :=
      hpre ▸ encard_biUnion_le_mul (hψ.encard_preimage_le_floor z)
        fun y _ ↦ hφ.encard_preimage_le_floor y
    calc (((ψ ∘ φ) ⁻¹' {z}).encard).toENNReal
        ≤ (((⌊C₂⌋₊ * ⌊C₁⌋₊ : ℕ) : ℕ∞)).toENNReal := ENat.toENNReal_mono hbi
      _ = ENNReal.ofReal (⌊C₁⌋₊ : ℝ) * ENNReal.ofReal (⌊C₂⌋₊ : ℝ) := by
          rw [ENat.toENNReal_coe, Nat.cast_mul, mul_comm, ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal C₂ :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (Nat.floor_le hC₁))
            (ENNReal.ofReal_le_ofReal (Nat.floor_le hC₂))
      _ = ENNReal.ofReal (C₁ * C₂) := (ENNReal.ofReal_mul hC₁).symm

/-- An injective `K`-regular map is a `(K, 1)`-regular map that is injective on vertices. -/
def IsInjectiveRegularMap (K : ℝ) (A : SimpleGraph V) (B : SimpleGraph W) (φ : V → W) : Prop :=
  IsRegularMap K 1 A B φ ∧ Function.Injective φ

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsInjectiveRegularMap`. -/
theorem isInjectiveRegularMap_def (K : ℝ) (A : SimpleGraph V) (B : SimpleGraph W) (φ : V → W) :
    IsInjectiveRegularMap K A B φ = (IsRegularMap K 1 A B φ ∧ Function.Injective φ) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsInjectiveRegularMap` as an injective
`K`-Lipschitz map. -/
theorem isInjectiveRegularMap_iff (K : ℝ) (A : SimpleGraph V) (B : SimpleGraph W) (φ : V → W) :
    IsInjectiveRegularMap K A B φ ↔
      0 < K ∧ Function.Injective φ ∧
        ∀ x y : V,
          (B.edist (φ x) (φ y)).toENNReal ≤ ENNReal.ofReal K * (A.edist x y).toENNReal := by
  refine ⟨fun ⟨hreg, hinj⟩ ↦ ⟨hreg.pos, hinj, hreg.edist_le⟩, fun ⟨hK, hinj, hed⟩ ↦ ?_⟩
  refine ⟨⟨hK, le_rfl, hed, fun y ↦ ?_⟩, hinj⟩
  have hsub : (φ ⁻¹' {y}).Subsingleton := fun _ ha _ hb ↦ hinj (ha.trans hb.symm)
  simpa only [ENNReal.ofReal_one, ENat.toENNReal_one] using
    ENat.toENNReal_mono (Set.encard_le_one_iff_subsingleton.mpr hsub)

/-- Every `(K, 1)`-regular map is automatically injective, so `IsInjectiveRegularMap K A B φ` is
equivalent to `IsRegularMap K 1 A B φ`. -/
theorem isInjectiveRegularMap_iff_isRegularMap_one (K : ℝ) (A : SimpleGraph V) (B : SimpleGraph W)
    (φ : V → W) : IsInjectiveRegularMap K A B φ ↔ IsRegularMap K 1 A B φ := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x y hxy ↦ ?_⟩⟩
  have hle : (φ ⁻¹' {φ y}).encard ≤ 1 := by
    simpa only [Nat.floor_one, Nat.cast_one] using h.encard_preimage_le_floor (φ y)
  exact (Set.encard_le_one_iff_subsingleton.mp hle) hxy rfl

/-- Every injective `K`-regular map is a `(K, 1)`-regular map. -/
theorem IsInjectiveRegularMap.isRegularMap {K : ℝ} {A : SimpleGraph V} {B : SimpleGraph W}
    {φ : V → W} (h : IsInjectiveRegularMap K A B φ) : IsRegularMap K 1 A B φ := h.1

/-- An injective regular map is injective on vertices. -/
theorem IsInjectiveRegularMap.injective {K : ℝ} {A : SimpleGraph V} {B : SimpleGraph W}
    {φ : V → W} (h : IsInjectiveRegularMap K A B φ) : Function.Injective φ := h.2

/-- Monotonicity of `PaperLib.SimpleGraph.IsInjectiveRegularMap` in `K`. -/
theorem IsInjectiveRegularMap.mono {K K' : ℝ} {A : SimpleGraph V} {B : SimpleGraph W} {φ : V → W}
    (h : IsInjectiveRegularMap K A B φ) (hK : K ≤ K') : IsInjectiveRegularMap K' A B φ :=
  ⟨h.1.mono hK le_rfl, h.2⟩

/-- The identity map is an injective `1`-regular map on any simple graph. -/
theorem IsInjectiveRegularMap.id (A : SimpleGraph V) : IsInjectiveRegularMap 1 A A id :=
  ⟨IsRegularMap.id A, Function.injective_id⟩

/-- Composition of injective regular maps is an injective regular map. -/
theorem IsInjectiveRegularMap.comp {K₁ K₂ : ℝ} {A : SimpleGraph V} {B : SimpleGraph W}
    {D : SimpleGraph U} {φ : V → W} {ψ : W → U}
    (hφ : IsInjectiveRegularMap K₁ A B φ) (hψ : IsInjectiveRegularMap K₂ B D ψ) :
    IsInjectiveRegularMap (K₁ * K₂) A D (ψ ∘ φ) :=
  ⟨by simpa only [mul_one] using hφ.1.comp hψ.1, hψ.2.comp hφ.2⟩

/-- Constructing an injective `K`-regular map from injectivity and the single-edge bound. -/
theorem IsInjectiveRegularMap.of_adj {K : ℝ} {A : SimpleGraph V} {B : SimpleGraph W} {φ : V → W}
    (hK : 0 < K) (hinj : Function.Injective φ)
    (hadj : ∀ x y : V, A.Adj x y → (B.edist (φ x) (φ y)).toENNReal ≤ ENNReal.ofReal K) :
    IsInjectiveRegularMap K A B φ := by
  refine ⟨IsRegularMap.of_adj hK le_rfl hadj fun y ↦ ?_, hinj⟩
  have hsub : (φ ⁻¹' {y}).Subsingleton := fun _ ha _ hb ↦ hinj (ha.trans hb.symm)
  simpa only [ENNReal.ofReal_one, ENat.toENNReal_one] using
    ENat.toENNReal_mono (Set.encard_le_one_iff_subsingleton.mpr hsub)

/-! ### 2. Bridges: Quasi-Isometric Embeddings, `IsRegularGraphMap`, and Cayley Graphs -/

/-- Every `(L, C)`-quasi-isometric embedding between connected graph metric spaces (with domain
maximum degree at most `Δ`) is a `(L + C, (Δ + 1) ^ ⌊L * C⌋₊)`-regular map. -/
theorem IsRegularMap.of_isQuasiIsometricEmbedding {L C : ℝ} {Δ : ℕ}
    {A : SimpleGraph V} {B : SimpleGraph W} [hA : Fact A.Connected] [hB : Fact B.Connected]
    (hΔ : A.HasMaxDegreeLE Δ) {φ : V → W}
    (hφ : Metric.IsQuasiIsometricEmbedding L C
      (fun x : A.WithGraphDist ↦ WithGraphDist.ofVert (Γ := B) (φ x.toVert))) :
    IsRegularMap (L + C) ((Δ + 1 : ℝ) ^ ⌊L * C⌋₊) A B φ := by
  refine IsRegularMap.of_adj (by linarith [hφ.one_le, hφ.nonneg])
    (one_le_pow₀ (by exact_mod_cast Nat.succ_pos Δ)) (fun x y hadj ↦ ?_) (fun y ↦ ?_)
  · have hd := hφ.dist_le (.ofVert x) (.ofVert y)
    rw [dist_withGraphDist, dist_withGraphDist, realDist_eq_one_iff_adj.mpr hadj,
      realDist_def, mul_one] at hd
    rw [← (hB.out (φ x) (φ y)).coe_dist_eq_edist, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hd
  · by_cases hemp : φ ⁻¹' {y} = ∅
    · simp [hemp]
    · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hsub : φ ⁻¹' {y} ⊆ {u : V | A.edist x₀ u ≤ (⌊L * C⌋₊ : ℕ∞)} := fun x hx ↦ by
        have hlow := hφ.le_dist (.ofVert x₀) (.ofVert x)
        rw [dist_withGraphDist, dist_withGraphDist, hx₀.trans hx.symm, realDist_self] at hlow
        have hmul : A.realDist x₀ x ≤ L * C := by
          have := mul_le_mul_of_nonneg_left (by linarith : L⁻¹ * A.realDist x₀ x ≤ C) hφ.pos.le
          rwa [mul_inv_cancel_left₀ hφ.pos.ne'] at this
        rw [realDist_def] at hmul
        change A.edist x₀ x ≤ (⌊L * C⌋₊ : ℕ∞)
        rw [← (hA.out x₀ x).coe_dist_eq_edist]
        exact Nat.cast_le.mpr (Nat.le_floor hmul)
      have henc := (Set.encard_le_encard hsub).trans (hΔ.ball_encard_le x₀ ⌊L * C⌋₊)
      calc ((φ ⁻¹' {y}).encard).toENNReal
          ≤ ((((Δ + 1) ^ ⌊L * C⌋₊ : ℕ) : ℕ∞)).toENNReal := ENat.toENNReal_mono henc
        _ = ENNReal.ofReal ((Δ + 1 : ℝ) ^ ⌊L * C⌋₊) := by
            rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]; push_cast; rfl

/-- A `(K, C)`-regular map into a graph `B` of maximum degree at most `Δ` induces a
`SimpleGraph.IsRegularGraphMap` with parameter `max K ((Δ + 1) * C)`. -/
theorem IsRegularMap.isRegularGraphMap {K C : ℝ} {Δ : ℕ}
    {A : SimpleGraph V} {B : SimpleGraph W} {φ : V → W}
    (hB : B.HasMaxDegreeLE Δ) (hφ : IsRegularMap K C A B φ) :
    IsRegularGraphMap (max K ((Δ + 1 : ℝ) * C)) A B φ := by
  classical
  set κ : ℝ := max K ((Δ + 1 : ℝ) * C)
  rw [isRegularGraphMap_iff]
  refine ⟨lt_of_lt_of_le hφ.pos (le_max_left _ _), fun x x' hadj ↦ ?_, fun y ↦ ?_⟩
  · have hK_le : K ≤ 2 * κ := by linarith [le_max_left K ((Δ + 1 : ℝ) * C), hφ.pos]
    exact (hφ.edist_adj_le hadj).trans (Nat.cast_le.mpr (Nat.floor_mono hK_le))
  · let T : Set V := {x : V | B.edist (φ x) y ≤ 1}
    have hT_sub : T ⊆ ⋃ z ∈ {w : W | B.edist y w ≤ (1 : ℕ)}, φ ⁻¹' {z} := fun x hx ↦ by
      have hxy : B.edist (φ x) y ≤ 1 := hx
      rw [B.edist_comm] at hxy
      exact Set.mem_biUnion (by simpa using hxy) rfl
    have hT_enc : T.encard ≤ (((Δ + 1) * ⌊C⌋₊ : ℕ) : ℕ∞) :=
      (Set.encard_le_encard hT_sub).trans
        (encard_biUnion_le_mul (by simpa using hB.ball_encard_le y 1)
          fun z _ ↦ hφ.encard_preimage_le_floor z)
    have hT_fin : T.Finite := Set.finite_of_encard_le_coe hT_enc
    refine ⟨hT_fin.toFinset, ?_, fun x hx ↦ ⟨x, hT_fin.mem_toFinset.mpr hx, by simp⟩⟩
    have hcard_nat : hT_fin.toFinset.card ≤ (Δ + 1) * ⌊C⌋₊ := by
      rw [← ENat.natCast_le_natCast, ← Set.encard_coe_eq_coe_finsetCard, hT_fin.coe_toFinset]
      exact hT_enc
    calc (hT_fin.toFinset.card : ℝ) ≤ (((Δ + 1) * ⌊C⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (Δ + 1 : ℝ) * (⌊C⌋₊ : ℝ) := by push_cast; rfl
      _ ≤ (Δ + 1 : ℝ) * C :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hφ.one_le)) (by positivity)
      _ ≤ κ := le_max_right _ _

end RegularMaps

section CayleyRegularMaps

private lemma edist_mulCayley_le_of_inv_mul_mem {G : Type*} [Group G] {S : Set G} :
    ∀ (n : ℕ) {x y : G}, x⁻¹ * y ∈ Group.cayleyBall S n → (mulCayley S).edist x y ≤ (n : ℕ∞)
  | 0, x, y, hmem => by
    obtain rfl : x = y := inv_mul_eq_one.mp (by simpa [Group.cayleyBall_zero] using hmem)
    simp
  | n + 1, x, y, hmem => by
    rcases (Group.cayleyBall_succ S n ▸ hmem) with ⟨a, ha, s, hs, has⟩
    let z : G := x * a
    have hxz : (mulCayley S).edist x z ≤ (n : ℕ∞) :=
      edist_mulCayley_le_of_inv_mul_mem n (by simpa [z] using ha)
    have hzy_mem : z⁻¹ * y ∈ S := by
      have : z⁻¹ * y = s := calc
        z⁻¹ * y = a⁻¹ * (x⁻¹ * y) := by dsimp [z]; group
        _ = a⁻¹ * (a * s) := by rw [← (has : a * s = x⁻¹ * y)]
        _ = s := inv_mul_cancel_left a s
      rwa [this]
    have hzy : (mulCayley S).edist z y ≤ 1 := by
      by_cases hEq : z = y
      · subst hEq; simp
      · exact (Walk.cons ((mulCayley_adj S z y).mpr ⟨hEq, Or.inl hzy_mem⟩) .nil).edist_le
    calc (mulCayley S).edist x y
        ≤ (mulCayley S).edist x z + (mulCayley S).edist z y := (mulCayley S).edist_triangle
      _ ≤ (n : ℕ∞) + 1 := add_le_add hxz hzy
      _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- If `S` is a finite symmetric generating set of a group `G`, then `SimpleGraph.mulCayley S`
has maximum degree at most `S.ncard`. -/
theorem hasMaxDegreeLE_mulCayley {G : Type*} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) : (mulCayley S).HasMaxDegreeLE S.ncard := by
  rw [hasMaxDegreeLE_iff]
  intro x
  have hsub : (mulCayley S).neighborSet x ⊆ (x * ·) '' S := fun y hy ↦ by
    rcases (mulCayley_adj S x y).mp hy with ⟨-, h₁ | h₂⟩
    · exact ⟨x⁻¹ * y, h₁, mul_inv_cancel_left x y⟩
    · exact ⟨x⁻¹ * y, by rw [← hS.inv_eq_self, Set.mem_inv, mul_inv_rev, inv_inv]; exact h₂,
        mul_inv_cancel_left x y⟩
  calc ((mulCayley S).neighborSet x).encard ≤ ((x * ·) '' S).encard := Set.encard_le_encard hsub
    _ = S.encard := (mul_right_injective x).encard_image S
    _ = (S.ncard : ℕ∞) := hS.finite.cast_ncard_eq.symm

/-- Any injective group homomorphism `f : H →* G` between groups equipped with finite symmetric
generating sets induces an injective regular map between their Cayley graphs. -/
theorem exists_isInjectiveRegularMap_mulCayley_of_monoidHom {H G : Type*} [Group H] [Group G]
    (f : H →* G) (hf : Function.Injective f) {S_H : Set H} {S_G : Set G}
    (hSH : Group.IsFiniteSymmGenSet S_H) (hSG : Group.IsFiniteSymmGenSet S_G) :
    ∃ K : ℝ, 0 < K ∧ IsInjectiveRegularMap K (mulCayley S_H) (mulCayley S_G) f := by
  obtain ⟨L, hL1, hsub⟩ := hSG.exists_subset_cayleyBall_of_finite (hSH.finite.image f)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  refine ⟨(L : ℝ), hL_pos, IsInjectiveRegularMap.of_adj hL_pos hf fun x y hadj ↦ ?_⟩
  have hxy_mem : x⁻¹ * y ∈ S_H := by
    rcases (mulCayley_adj S_H x y).mp hadj with ⟨-, h₁ | h₂⟩
    · exact h₁
    · rw [← hSH.inv_eq_self, Set.mem_inv, mul_inv_rev, inv_inv]; exact h₂
  have hf_mem : (f x)⁻¹ * f y ∈ Group.cayleyBall S_G L := by
    rw [← map_inv, ← map_mul]; exact hsub ⟨x⁻¹ * y, hxy_mem, rfl⟩
  calc ((mulCayley S_G).edist (f x) (f y)).toENNReal
      ≤ ((L : ℕ∞)).toENNReal := ENat.toENNReal_mono (edist_mulCayley_le_of_inv_mul_mem L hf_mem)
    _ = ENNReal.ofReal (L : ℝ) := by rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]

/-- Changing between two finite symmetric generating sets of a group `G` makes `id : G → G` an
injective regular map between the corresponding Cayley graphs. -/
theorem exists_isInjectiveRegularMap_mulCayley_id {G : Type*} [Group G] {S₁ S₂ : Set G}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂) :
    ∃ K : ℝ, 0 < K ∧ IsInjectiveRegularMap K (mulCayley S₁) (mulCayley S₂) id :=
  exists_isInjectiveRegularMap_mulCayley_of_monoidHom (MonoidHom.id G) Function.injective_id
    hS₁ hS₂

/-- For any subgroup `H ≤ G` with finite symmetric generating sets `S_H` of `H` and `S_G` of `G`,
the inclusion `Subtype.val : H → G` is an injective regular map between their Cayley graphs. -/
theorem exists_isInjectiveRegularMap_mulCayley_subgroup {G : Type*} [Group G] (H : Subgroup G)
    {S_H : Set H} {S_G : Set G}
    (hSH : Group.IsFiniteSymmGenSet S_H) (hSG : Group.IsFiniteSymmGenSet S_G) :
    ∃ K : ℝ, 0 < K ∧ IsInjectiveRegularMap K (mulCayley S_H) (mulCayley S_G) Subtype.val :=
  exists_isInjectiveRegularMap_mulCayley_of_monoidHom H.subtype Subtype.val_injective hSH hSG

end CayleyRegularMaps

/-! ### 3. Connected-Subgraph Reduction for Cut Numbers and Separation Profiles -/

section ConnectedReduction

/-- Either a finite graph `Γ` has `cutNumber = 0`, or its cut number is bounded above by the cut
number of one of its connected components. -/
theorem cutNumber_eq_zero_or_exists_connectedComponent_le {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) :
    cutNumber Γ = 0 ∨
      ∃ (c : Γ.ConnectedComponent) (_ : Fintype c), cutNumber Γ ≤ cutNumber c.toSimpleGraph := by
  classical
  by_cases h_small : ∀ c : Γ.ConnectedComponent, 2 * Nat.card c.supp ≤ Fintype.card V
  · left
    rw [← Nat.le_zero, ← Finset.card_empty (α := V)]
    refine cutNumber_le_of_isCutSet ((isCutSet_iff _ _).mpr fun d ↦ ?_)
    obtain ⟨v₀, hv₀⟩ := d.exists_rep
    let c₀ : Γ.ConnectedComponent := Γ.connectedComponentMk v₀.1
    let g : d.supp → c₀.supp := fun x ↦ ⟨x.1.1, (ConnectedComponent.mem_supp_iff _ _).mpr <|
      ConnectedComponent.sound
        ((d.reachable_of_mem_supp hv₀ x.2).map (Embedding.induce _).toHom).symm⟩
    have hg : Function.Injective g := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : c₀.supp ↦ z.1) h))
    exact (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective g hg)).trans (h_small c₀)
  · right
    push Not at h_small
    obtain ⟨c, hc_big⟩ := h_small
    let _ : Fintype c := Fintype.ofFinite c
    refine ⟨c, inferInstance, ?_⟩
    obtain ⟨Sc, hSc_card, hSc_cut⟩ := exists_isCutSet_card_eq_cutNumber c.toSimpleGraph
    let S : Finset V := Sc.image Subtype.val
    refine (cutNumber_le_of_isCutSet (S := S) ((isCutSet_iff _ _).mpr fun d ↦ ?_)).trans
      (hSc_card ▸ Finset.card_image_le)
    by_cases hd_meet : ∃ x ∈ d.supp, x.1 ∈ c.supp
    · obtain ⟨x₀, hx₀_d, hx₀_c⟩ := hd_meet
      have hd_sub_c : ∀ y ∈ d.supp, y.1 ∈ c.supp := fun y hy_d ↦
        (c.mem_supp_iff _).mpr ((ConnectedComponent.sound
          ((d.reachable_of_mem_supp hx₀_d hy_d).map (Embedding.induce _).toHom)).symm.trans
          ((c.mem_supp_iff _).mp hx₀_c))
      have hwalk_lift : ∀ {u v : {v : V | v ∉ S}}
          (w : (Γ.induce {v : V | v ∉ S}).Walk u v) (hu : u.1 ∈ c.supp),
          ∃ hv : v.1 ∈ c.supp,
            (c.toSimpleGraph.induce {z : c.supp | z ∉ Sc}).Reachable
              ⟨⟨u.1, hu⟩, fun h ↦ u.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
              ⟨⟨v.1, hv⟩, fun h ↦ v.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩ := by
        intro u v w
        induction w with
        | nil => intro hu; exact ⟨hu, Reachable.refl _⟩
        | @cons a b _ hadj _ ih =>
          intro ha
          have hb : b.1 ∈ c.supp := by
            rw [ConnectedComponent.mem_supp_iff] at ha ⊢
            exact (ConnectedComponent.sound (@Adj.reachable _ Γ _ _ hadj).symm).trans ha
          obtain ⟨he, hreach⟩ := ih hb
          have hadj_c : (c.toSimpleGraph.induce {z : c.supp | z ∉ Sc}).Adj
              ⟨⟨a.1, ha⟩, fun h ↦ a.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
              ⟨⟨b.1, hb⟩, fun h ↦ b.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩ := hadj
          exact ⟨he, Reachable.trans (Adj.reachable hadj_c) hreach⟩
      let z₀ : {z : c.supp | z ∉ Sc} :=
        ⟨⟨x₀.1, hx₀_c⟩, fun h ↦ x₀.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
      let d_c := (c.toSimpleGraph.induce {z : c.supp | z ∉ Sc}).connectedComponentMk z₀
      let f_d : d.supp → d_c.supp := fun y ↦
        ⟨⟨⟨y.1.1, hd_sub_c y.1 y.2⟩, fun h ↦ y.1.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩, by
          rw [ConnectedComponent.mem_supp_iff]
          obtain ⟨w⟩ := d.reachable_of_mem_supp hx₀_d y.2
          exact ConnectedComponent.sound (hwalk_lift w hx₀_c).2.symm⟩
      have hd_le_dc : Nat.card d.supp ≤ Nat.card d_c.supp :=
        Nat.card_le_card_of_injective f_d fun _ _ h ↦
          Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1.1) h))
      have hdc_bound : 2 * Nat.card d_c.supp ≤ Nat.card c.supp :=
        (Nat.card_eq_fintype_card (α := c)).symm ▸ (isCutSet_iff _ _).mp hSc_cut d_c
      have hc_le_V : Nat.card c.supp ≤ Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using
          Nat.card_le_card_of_injective (Subtype.val : c.supp → V) Subtype.val_injective
      omega
    · have hdisj : Disjoint c.supp (Subtype.val '' d.supp) :=
        Set.disjoint_left.mpr fun _ hvC ⟨x, hxD, hxEq⟩ ↦ hd_meet ⟨x, hxD, hxEq ▸ hvC⟩
      have hsum : c.supp.ncard + (Subtype.val '' d.supp).ncard ≤ Fintype.card V := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set V))
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_coe_set_eq,
        ← Nat.card_coe_set_eq] at hsum
      omega

/-- To bound `cutNumber Γ ≤ k` for a finite graph `Γ`, it suffices to bound the cut number of every
connected component of `Γ` by `k`. -/
theorem cutNumber_le_of_forall_connectedComponent {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    {k : ℕ} (h : ∀ (c : Γ.ConnectedComponent) [Fintype c], cutNumber c.toSimpleGraph ≤ k) :
    cutNumber Γ ≤ k := by
  rcases cutNumber_eq_zero_or_exists_connectedComponent_le Γ with h0 | ⟨c, hFc, hc⟩
  · omega
  · exact hc.trans (@h c hFc)

/-- Connected-induced-subgraph reduction for `PaperLib.SimpleGraph.separationProfile`: to prove
`separationProfile X r ≤ M` (with `0 ≤ M`), it suffices to prove `(cutNumber H.coe : ℝ) ≤ M` for
every finite connected induced subgraph `H` of `X` of order at most `r`. -/
theorem separationProfile_le_of_forall_connected {V : Type*} (X : SimpleGraph V) {r M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ (H : X.Subgraph) [Fintype H.verts],
      H.IsInduced → H.coe.Connected → (Fintype.card H.verts : ℝ) ≤ r →
        (cutNumber H.coe : ℝ) ≤ M) :
    separationProfile X r ≤ M := by
  by_cases hr : r < 1
  · rwa [separationProfile_of_lt_one X hr]
  · obtain ⟨H, hF, hcard, hcut⟩ := exists_subgraph_cutNumber_eq_separationProfile X (not_lt.mp hr)
    rw [← hcut]
    let H' : X.Subgraph := (⊤ : X.Subgraph).induce H.verts
    let _ : Fintype H'.verts := hF
    have hcut_le : cutNumber H.coe ≤ cutNumber H'.coe :=
      cutNumber_le_of_le (show H.coe ≤ H'.coe from fun u v hadj ↦ ⟨u.2, v.2, H.adj_sub hadj⟩)
    rcases cutNumber_eq_zero_or_exists_connectedComponent_le H'.coe with h0 | ⟨c, hFc, hc⟩
    · have hH0 : cutNumber H.coe = 0 := by omega
      rwa [hH0, Nat.cast_zero]
    · let K : X.Subgraph := (⊤ : X.Subgraph).induce (Subtype.val '' c.supp)
      have hK_ind : K.IsInduced := (Subgraph.isInduced_iff_exists_eq_induce_top K).mpr ⟨_, rfl⟩
      let e : c.toSimpleGraph ≃g K.coe :=
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
          left_inv := fun x ↦ Subtype.ext (Subtype.ext
            (⟨x.1, x.2, rfl⟩ : ∃ z ∈ c.supp, z.1 = x.1.1).choose_spec.2)
          right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
          map_rel_iff' := fun {a b} ↦
            ⟨fun hadj ↦ ⟨a.1.2, b.1.2, hadj.2.2⟩,
              fun hadj ↦ ⟨⟨a.1, a.2, rfl⟩, ⟨b.1, b.2, rfl⟩, hadj.2.2⟩⟩ }
      have hFK : Fintype K.verts := Fintype.ofEquiv c.supp e.toEquiv
      have hK_ne : Nonempty K.verts := ⟨e c.connected_toSimpleGraph.nonempty.some⟩
      have hK_conn : K.coe.Connected := ⟨fun u v ↦ by
        simpa using (c.connected_toSimpleGraph (e.symm u) (e.symm v)).map e.toHom⟩
      have hK_card : (Fintype.card K.verts : ℝ) ≤ r := by
        have h1 : Fintype.card K.verts = Fintype.card c.supp := (Fintype.card_congr e.toEquiv).symm
        have h2 : Fintype.card c.supp ≤ Fintype.card H.verts := by
          change Fintype.card c.supp ≤ Fintype.card H'.verts
          simpa only [Nat.card_eq_fintype_card] using
            Nat.card_le_card_of_injective (Subtype.val : c.supp → H'.verts) Subtype.val_injective
        exact (by exact_mod_cast (h1.trans_le h2) :
          (Fintype.card K.verts : ℝ) ≤ (Fintype.card H.verts : ℝ)).trans hcard
      calc (cutNumber H.coe : ℝ) ≤ (cutNumber H'.coe : ℝ) := by exact_mod_cast hcut_le
        _ ≤ (cutNumber c.toSimpleGraph : ℝ) := by exact_mod_cast hc
        _ = (cutNumber K.coe : ℝ) := by exact_mod_cast cutNumber_eq_of_iso e
        _ ≤ M := @h K hFK hK_ind hK_conn hK_card

end ConnectedReduction

/-! ### 4. Separation-Profile Monotonicity under Regular Maps -/

section Monotonicity

variable {V W : Type*}

private abbrev compPreim (B : SimpleGraph W) (f : V → W) (U S : Finset W)
    (d : (B.induce {w : W | w ∈ U ∧ w ∉ S}).ConnectedComponent) : Set V :=
  {x : V | ∃ h : f x ∈ U ∧ f x ∉ S, (⟨f x, h⟩ : {w : W | w ∈ U ∧ w ∉ S}) ∈ d.supp}

private lemma edist_le_length_of_mem_support {B : SimpleGraph W} {u v : W}
    (p : B.Walk u v) {z : W} (hz : z ∈ p.support) : B.edist u z ≤ (p.length : ℕ∞) := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp
  | @cons a b _ hab q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · simp
    · rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      calc B.edist a z ≤ B.edist a b + B.edist b z := B.edist_triangle
        _ ≤ 1 + (q.length : ℕ∞) := add_le_add (by rw [edist_eq_one_iff_adj.mpr hab]) (ih hz')
        _ = (q.length : ℕ∞) + 1 := add_comm _ _

private lemma lift_walk_induce_subset {B : SimpleGraph W} {P : W → Prop} {u v : W}
    (p : B.Walk u v) (hp : ∀ w ∈ p.support, P w) (hu : P u) (hv : P v) :
    (B.induce {w : W | P w}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hab q ih =>
    have hb : P b := hp b (by simp)
    exact (Adj.reachable (show (B.induce {w : W | P w}).Adj ⟨a, hu⟩ ⟨b, hb⟩ from hab)).trans
      (ih (fun w hw ↦ hp w (by simp [hw])) hb hv)

private lemma regFactor_pos (Δ : ℕ) {K C : ℝ} (hC : 1 ≤ C) :
    let c := ⌊C⌋₊; let M := (Δ + 1) ^ ⌊K⌋₊; let t := Nat.clog 2 (2 * c * M)
    (0 : ℝ) < ((c * M * t : ℕ) : ℝ) := by
  dsimp only
  have hc : 1 ≤ ⌊C⌋₊ := Nat.le_floor (by simpa using hC)
  have hM : 1 ≤ (Δ + 1) ^ ⌊K⌋₊ := Nat.one_le_pow _ _ (Nat.succ_pos Δ)
  have ht : 1 ≤ Nat.clog 2 (2 * ⌊C⌋₊ * (Δ + 1) ^ ⌊K⌋₊) := Nat.clog_pos (by norm_num) (by nlinarith)
  exact_mod_cast Nat.mul_pos (Nat.mul_pos hc hM) ht

private lemma exists_balanced_cut_of_fiber_bound [Fintype V] (B : SimpleGraph W) (f : V → W)
    {c : ℕ} (hf : ∀ w : W, (f ⁻¹' {w}).encard ≤ (c : ℕ∞)) :
    ∀ (j : ℕ) (U : Finset W), 2 * c * U.card ≤ 2 ^ j * Fintype.card V →
      ∃ S : Finset W, S ⊆ U ∧
        (∀ d : (B.induce {w : W | w ∈ U ∧ w ∉ S}).ConnectedComponent,
          2 * (compPreim B f U S d).ncard ≤ Fintype.card V) ∧
        (S.card : ℝ) ≤ (j : ℝ) * separationProfile B (U.card : ℝ) := by
  classical
  intro j
  induction j with
  | zero =>
    intro U hU
    refine ⟨∅, Finset.empty_subset U, fun d ↦ ?_, by simp⟩
    have hsub : compPreim B f U ∅ d ⊆ ⋃ w ∈ (U : Set W), f ⁻¹' {w} :=
      fun _ ⟨h, _⟩ ↦ Set.mem_biUnion h.1 rfl
    have henc : (compPreim B f U ∅ d).encard ≤ ((U.card * c : ℕ) : ℕ∞) :=
      (Set.encard_le_encard hsub).trans (encard_biUnion_le_mul (by simp) fun w _ ↦ hf w)
    have hncard : (compPreim B f U ∅ d).ncard ≤ U.card * c := by
      rw [← ENat.natCast_le_natCast, (Set.toFinite _).cast_ncard_eq]; exact henc
    rw [pow_zero, one_mul] at hU
    calc 2 * (compPreim B f U ∅ d).ncard ≤ 2 * (U.card * c) := Nat.mul_le_mul_left 2 hncard
      _ = 2 * c * U.card := by ring
      _ ≤ Fintype.card V := hU
  | succ j ih =>
    intro U hU
    let G_U : SimpleGraph (U : Set W) := B.induce (U : Set W)
    obtain ⟨Bsub, hBsub_card, hBsub_cut⟩ := exists_isCutSet_card_eq_cutNumber G_U
    let B₁ : Finset W := Bsub.image Subtype.val
    have hB₁_sub : B₁ ⊆ U := fun _ hw ↦ by
      obtain ⟨⟨_, hw'⟩, _, rfl⟩ := Finset.mem_image.mp hw; exact hw'
    have hB₁_le_sep : (B₁.card : ℝ) ≤ separationProfile B (U.card : ℝ) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hBsub_card]
      exact separationProfile_le_of_subgraph_embed
        (⟨Subtype.val, fun h ↦ h⟩ : G_U →g B) Subtype.val_injective (by simp)
    let eUB : G_U.induce {x : (U : Set W) | x ∉ Bsub} ≃g B.induce {w : W | w ∈ U ∧ w ∉ B₁} :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun hmem ↦ by
          obtain ⟨y, hyB, hyval⟩ := Finset.mem_image.mp hmem
          exact x.2 ((Subtype.ext hyval : y = x.1) ▸ hyB)⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    by_cases hbig : ∃ d₀, Fintype.card V < 2 * (compPreim B f U B₁ d₀).ncard
    · obtain ⟨d₀, hd₀_big⟩ := hbig
      let d₀' := eUB.connectedComponentEquiv.symm d₀
      have hd₀_card_le : 2 * Nat.card d₀.supp ≤ U.card := by
        have h2 : Nat.card d₀.supp = Nat.card d₀'.supp := by
          rw [← eUB.connectedComponentEquiv.apply_symm_apply d₀]
          exact (Nat.card_congr (ConnectedComponent.isoEquivSupp eUB d₀')).symm
        simpa [h2, Fintype.card_coe] using (isCutSet_iff _ _).mp hBsub_cut d₀'
      let U₁ : Finset W := U.filter fun w ↦
        ∃ h : w ∈ U ∧ w ∉ B₁, (⟨w, h⟩ : {w : W | w ∈ U ∧ w ∉ B₁}) ∈ d₀.supp
      have hU₁_sub : U₁ ⊆ U := Finset.filter_subset _ U
      have hU₁_card : U₁.card = Nat.card d₀.supp := by
        let eU₁ : (U₁ : Set W) ≃ d₀.supp :=
          { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp x.2).2.1⟩, (Finset.mem_filter.mp x.2).2.2⟩
            invFun := fun y ↦ ⟨y.1.1, Finset.mem_filter.mpr ⟨y.1.2.1, y.1.2, y.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]; exact Nat.card_congr eU₁
      have hU₁_inv : 2 * c * U₁.card ≤ 2 ^ j * Fintype.card V := by
        have hmul : 2 * (2 * c * U₁.card) ≤ 2 * (2 ^ j * Fintype.card V) := calc
          2 * (2 * c * U₁.card) = 2 * c * (2 * U₁.card) := by ring
          _ ≤ 2 * c * U.card := Nat.mul_le_mul_left (2 * c) (hU₁_card ▸ hd₀_card_le)
          _ ≤ 2 ^ (j + 1) * Fintype.card V := hU
          _ = 2 * (2 ^ j * Fintype.card V) := by rw [pow_succ']; ring
        omega
      obtain ⟨S₁, hS₁_sub, hS₁_cut, hS₁_bound⟩ := ih U₁ hU₁_inv
      refine ⟨B₁ ∪ S₁, Finset.union_subset hB₁_sub (hS₁_sub.trans hU₁_sub), fun d ↦ ?_, ?_⟩
      · obtain ⟨⟨w₀, hw₀U, hw₀BS⟩, hw₀_mem⟩ := d.exists_rep
        have hw₀B₁ : w₀ ∉ B₁ := fun h ↦ hw₀BS (Finset.mem_union_left S₁ h)
        have hw₀S₁ : w₀ ∉ S₁ := fun h ↦ hw₀BS (Finset.mem_union_right B₁ h)
        let d_comp := (B.induce {w : W | w ∈ U ∧ w ∉ B₁}).connectedComponentMk ⟨w₀, hw₀U, hw₀B₁⟩
        let incl : B.induce {w : W | w ∈ U ∧ w ∉ B₁ ∪ S₁} →g B.induce {w : W | w ∈ U ∧ w ∉ B₁} :=
          ⟨fun z ↦ ⟨z.1, z.2.1, fun h ↦ z.2.2 (Finset.mem_union_left S₁ h)⟩, fun h ↦ h⟩
        have hd_sub : ∀ z ∈ d.supp, incl z ∈ d_comp.supp := fun z hz ↦ by
          rw [ConnectedComponent.mem_supp_iff] at hz ⊢
          obtain ⟨p⟩ := ConnectedComponent.exact (hw₀_mem.trans hz.symm)
          exact ConnectedComponent.sound (Reachable.symm ⟨p.map incl⟩)
        by_cases hd_eq : d_comp = d₀
        · have hw₀U₁ : w₀ ∈ U₁ := Finset.mem_filter.mpr
            ⟨hw₀U, ⟨hw₀U, hw₀B₁⟩, by rw [← hd_eq, ConnectedComponent.mem_supp_iff]⟩
          let d₁ := (B.induce {w : W | w ∈ U₁ ∧ w ∉ S₁}).connectedComponentMk ⟨w₀, hw₀U₁, hw₀S₁⟩
          have hset_sub : compPreim B f U (B₁ ∪ S₁) d ⊆ compPreim B f U₁ S₁ d₁ :=
            fun x ⟨_, hdx⟩ ↦ by
            obtain ⟨p⟩ := ConnectedComponent.exact
              (hw₀_mem.trans ((ConnectedComponent.mem_supp_iff _ _).mp hdx).symm)
            have hp_in : ∀ w ∈ (p.map (Embedding.induce _).toHom).support, w ∈ U₁ ∧ w ∉ S₁ := by
              intro w hw
              rw [Walk.support_map, List.mem_map] at hw
              obtain ⟨z, hz, rfl⟩ := hw
              have hz_d : z ∈ d.supp := (ConnectedComponent.mem_supp_iff _ _).mpr <|
                (ConnectedComponent.sound (Reachable.symm ⟨p.takeUntil z hz⟩)).trans hw₀_mem
              exact ⟨Finset.mem_filter.mpr
                ⟨z.2.1, ⟨z.2.1, fun h ↦ z.2.2 (Finset.mem_union_left S₁ h)⟩, hd_eq ▸ hd_sub z hz_d⟩,
                fun h ↦ z.2.2 (Finset.mem_union_right B₁ h)⟩
            have hfx_U₁ := hp_in (f x) (p.map (Embedding.induce _).toHom).end_mem_support
            exact ⟨hfx_U₁, (ConnectedComponent.mem_supp_iff _ _).mpr <| ConnectedComponent.sound
              (lift_walk_induce_subset (p.map (Embedding.induce _).toHom) hp_in
                ⟨hw₀U₁, hw₀S₁⟩ hfx_U₁).symm⟩
          exact (Nat.mul_le_mul_left 2
            (Set.ncard_le_ncard hset_sub (Set.toFinite _))).trans (hS₁_cut d₁)
        · have hdisj : Disjoint (compPreim B f U (B₁ ∪ S₁) d) (compPreim B f U B₁ d₀) :=
            Set.disjoint_left.mpr fun x ⟨h1, hd1⟩ ⟨_, hc2⟩ ↦ by
              have hd_in := hd_sub ⟨f x, h1⟩ hd1
              rw [ConnectedComponent.mem_supp_iff] at hd_in hc2
              exact hd_eq (hd_in.symm.trans hc2)
          have hsum_le : (compPreim B f U (B₁ ∪ S₁) d).ncard +
              (compPreim B f U B₁ d₀).ncard ≤ Fintype.card V := by
            rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
            simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
              Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set V))
          omega
      · have hmono : separationProfile B (U₁.card : ℝ) ≤ separationProfile B (U.card : ℝ) :=
          separationProfile_mono B (by exact_mod_cast Finset.card_le_card hU₁_sub)
        have hunion : ((B₁ ∪ S₁).card : ℝ) ≤ (B₁.card : ℝ) + (S₁.card : ℝ) := by
          exact_mod_cast Finset.card_union_le B₁ S₁
        have hS₁' := hS₁_bound.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg j))
        push_cast; linarith
    · push Not at hbig
      refine ⟨B₁, hB₁_sub, fun d ↦ hbig d, ?_⟩
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      calc (B₁.card : ℝ) ≤ 1 * separationProfile B (U.card : ℝ) := by simpa using hB₁_le_sep
        _ ≤ ((j + 1 : ℕ) : ℝ) * separationProfile B (U.card : ℝ) :=
            mul_le_mul_of_nonneg_right hj1 (separationProfile_nonneg B _)

/-- Explicit constant-factor (logarithm-free) pointwise separation-profile bound under a
`(K, C)`-regular map into a graph of maximum degree at most `Δ`: with `c := ⌊C⌋₊`,
`M := (Δ + 1) ^ ⌊K⌋₊`, and `t := Nat.clog 2 (2 * c * M)`, every `r ≥ 0` satisfies
`separationProfile A r ≤ (c * M * t) * separationProfile B ((c * M * t) * r)`. -/
theorem separationProfile_le_of_isRegularMap {A : SimpleGraph V} {B : SimpleGraph W}
    {Δ : ℕ} {K C : ℝ} {φ : V → W} (hB : B.HasMaxDegreeLE Δ) (hφ : IsRegularMap K C A B φ)
    {r : ℝ} (hr : 0 ≤ r) :
    let c := ⌊C⌋₊; let M := (Δ + 1) ^ ⌊K⌋₊; let t := Nat.clog 2 (2 * c * M)
    separationProfile A r ≤ ((c * M * t : ℕ) : ℝ) *
      separationProfile B (((c * M * t : ℕ) : ℝ) * r) := by
  classical
  dsimp only
  set k : ℕ := ⌊K⌋₊; set c : ℕ := ⌊C⌋₊
  set M : ℕ := (Δ + 1) ^ k; set t : ℕ := Nat.clog 2 (2 * c * M)
  have hc_pos : 1 ≤ c := Nat.le_floor (by simpa using hφ.one_le)
  have hM_pos : 1 ≤ M := Nat.one_le_pow k (Δ + 1) (Nat.succ_pos Δ)
  have ht_pos : 1 ≤ t := Nat.clog_pos (by norm_num) (by nlinarith)
  have hM_le_D : (M : ℝ) ≤ ((c * M * t : ℕ) : ℝ) := by
    have : M ≤ c * M * t := by
      calc M = 1 * M * 1 := by ring
        _ ≤ c * M * t := Nat.mul_le_mul (Nat.mul_le_mul_right M hc_pos) ht_pos
    exact_mod_cast this
  by_cases hr1 : r < 1
  · rw [separationProfile_of_lt_one A hr1]
    exact mul_nonneg (Nat.cast_nonneg _) (separationProfile_nonneg B _)
  · obtain ⟨H, hF, hcard, hcut⟩ := exists_subgraph_cutNumber_eq_separationProfile A (not_lt.mp hr1)
    rw [← hcut]
    let φH : H.verts → W := fun x ↦ φ x.1
    have hball_fin : ∀ z : W, {w : W | B.edist z w ≤ (k : ℕ∞)}.Finite := fun z ↦
      Set.finite_of_encard_le_coe (hB.ball_encard_le z k)
    let ballFin (z : W) : Finset W := (hball_fin z).toFinset
    have hball_card : ∀ z : W, (ballFin z).card ≤ M := fun z ↦ by
      rw [← ENat.natCast_le_natCast, ← Set.encard_coe_eq_coe_finsetCard, (hball_fin z).coe_toFinset]
      exact hB.ball_encard_le z k
    let U₀ : Finset W := Finset.univ.biUnion fun x : H.verts ↦ ballFin (φH x)
    have hU₀_card : U₀.card ≤ M * Fintype.card H.verts := calc
      U₀.card ≤ ∑ x : H.verts, (ballFin (φH x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x : H.verts, M := Finset.sum_le_sum fun x _ ↦ hball_card (φH x)
      _ = M * Fintype.card H.verts := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hU₀_inv : 2 * c * U₀.card ≤ 2 ^ t * Fintype.card H.verts := calc
      2 * c * U₀.card ≤ 2 * c * (M * Fintype.card H.verts) := Nat.mul_le_mul_left (2 * c) hU₀_card
      _ = (2 * c * M) * Fintype.card H.verts := by ring
      _ ≤ 2 ^ t * Fintype.card H.verts :=
          Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) (2 * c * M))
    have hφH_fib : ∀ w : W, (φH ⁻¹' {w}).encard ≤ (c : ℕ∞) := fun w ↦ by
      have hsub : Subtype.val '' (φH ⁻¹' {w}) ⊆ φ ⁻¹' {w} := by rintro _ ⟨_, hx, rfl⟩; exact hx
      exact (Subtype.val_injective.encard_image _).symm.trans_le
        ((Set.encard_le_encard hsub).trans (hφ.encard_preimage_le_floor w))
    obtain ⟨S, _, hS_cut, hS_bound⟩ := exists_balanced_cut_of_fiber_bound B φH hφH_fib t U₀ hU₀_inv
    let SH : Finset H.verts := Finset.univ.filter fun x : H.verts ↦
      ∃ z ∈ S, B.edist (φH x) z ≤ (k : ℕ∞)
    have hSH_cut : IsCutSet H.coe SH := (isCutSet_iff _ _).mpr fun d ↦ by
      obtain ⟨⟨x₀, hx₀SH⟩, hx₀_mem⟩ := d.exists_rep
      have hx₀_U₀ : φH x₀ ∈ U₀ := Finset.mem_biUnion.mpr
        ⟨x₀, Finset.mem_univ x₀, (hball_fin (φH x₀)).mem_toFinset.mpr (by simp)⟩
      have hx₀_notS : φH x₀ ∉ S := fun h ↦
        hx₀SH (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, φH x₀, h, by simp⟩)
      let D₀ := (B.induce {w : W | w ∈ U₀ ∧ w ∉ S}).connectedComponentMk
        ⟨φH x₀, hx₀_U₀, hx₀_notS⟩
      have hsub_d : Subtype.val '' d.supp ⊆ compPreim B φH U₀ S D₀ := by
        rintro x ⟨⟨x', hx'SH⟩, hx'_mem, rfl⟩
        obtain ⟨q⟩ := d.reachable_of_mem_supp hx₀_mem hx'_mem
        have hstep : ∀ {a b : {v : H.verts | v ∉ SH}}
            (p : (H.coe.induce {v : H.verts | v ∉ SH}).Walk a b)
            (ha : φH a.1 ∈ U₀ ∧ φH a.1 ∉ S),
            ∃ hb : φH b.1 ∈ U₀ ∧ φH b.1 ∉ S,
              (B.induce {w : W | w ∈ U₀ ∧ w ∉ S}).Reachable ⟨φH a.1, ha⟩ ⟨φH b.1, hb⟩ := by
          intro a b p
          induction p with
          | nil => intro ha; exact ⟨ha, Reachable.refl _⟩
          | @cons u v _ huv _ ih =>
            intro hu
            have huvB : B.edist (φH u.1) (φH v.1) ≤ (k : ℕ∞) := hφ.edist_adj_le (H.adj_sub huv)
            obtain ⟨wB, hwB⟩ := exists_walk_of_edist_ne_top
              (ne_top_of_le_ne_top (ENat.natCast_ne_top k) huvB)
            have hwB_in : ∀ w ∈ wB.support, w ∈ U₀ ∧ w ∉ S := fun w hw ↦ by
              have hdist : B.edist (φH u.1) w ≤ (k : ℕ∞) :=
                (edist_le_length_of_mem_support wB hw).trans (hwB.symm ▸ huvB)
              exact ⟨Finset.mem_biUnion.mpr
                ⟨u.1, Finset.mem_univ u.1, (hball_fin (φH u.1)).mem_toFinset.mpr hdist⟩,
                fun hwS ↦ u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, w, hwS, hdist⟩)⟩
            have hv := hwB_in (φH v.1) wB.end_mem_support
            obtain ⟨hz, hreach_vz⟩ := ih hv
            exact ⟨hz, (lift_walk_induce_subset wB hwB_in hu hv).trans hreach_vz⟩
        obtain ⟨hx', hreachB⟩ := hstep q ⟨hx₀_U₀, hx₀_notS⟩
        exact ⟨hx', (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.sound hreachB.symm)⟩
      have hcard_d : Nat.card d.supp ≤ (compPreim B φH U₀ S D₀).ncard := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective d.supp Subtype.val_injective]
        exact Set.ncard_le_ncard hsub_d (Set.toFinite _)
      exact (Nat.mul_le_mul_left 2 hcard_d).trans (hS_cut D₀)
    have hSH_card : SH.card ≤ c * M * S.card := by
      have hsub : (SH : Set H.verts) ⊆
          ⋃ z ∈ (S : Set W), ⋃ w ∈ {w : W | B.edist z w ≤ (k : ℕ∞)}, φH ⁻¹' {w} := fun x hx ↦ by
        obtain ⟨z, hzS, hxz⟩ := (Finset.mem_filter.mp hx).2
        exact Set.mem_biUnion hzS (Set.mem_biUnion (by simpa [B.edist_comm] using hxz) rfl)
      have henc : (SH : Set H.verts).encard ≤ ((S.card * (M * c) : ℕ) : ℕ∞) :=
        (Set.encard_le_encard hsub).trans (encard_biUnion_le_mul (by simp) fun z _ ↦
          encard_biUnion_le_mul (hB.ball_encard_le z k) fun w _ ↦ hφH_fib w)
      rw [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast] at henc
      linarith [show S.card * (M * c) = c * M * S.card by ring]
    have hsep_mono : separationProfile B (U₀.card : ℝ) ≤
        separationProfile B (((c * M * t : ℕ) : ℝ) * r) :=
      separationProfile_mono B <| calc
        (U₀.card : ℝ) ≤ (M : ℝ) * (Fintype.card H.verts : ℝ) := by exact_mod_cast hU₀_card
        _ ≤ (M : ℝ) * r := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg M)
        _ ≤ ((c * M * t : ℕ) : ℝ) * r := mul_le_mul_of_nonneg_right hM_le_D hr
    calc (cutNumber H.coe : ℝ) ≤ (SH.card : ℝ) := by exact_mod_cast cutNumber_le_of_isCutSet hSH_cut
      _ ≤ (c * M : ℝ) * (S.card : ℝ) := by exact_mod_cast hSH_card
      _ ≤ (c * M : ℝ) * ((t : ℝ) * separationProfile B (U₀.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_bound (by positivity)
      _ ≤ (c * M : ℝ) * ((t : ℝ) * separationProfile B (((c * M * t : ℕ) : ℝ) * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsep_mono (Nat.cast_nonneg t))
            (by positivity)
      _ = ((c * M * t : ℕ) : ℝ) * separationProfile B (((c * M * t : ℕ) : ℝ) * r) := by
          push_cast; ring

/-- Benjamini--Schramm--Timár separation-profile monotonicity: if `B` has bounded maximum degree
`Δ` and `φ : V → W` is a `(K, C)`-regular map from `A` to `B`, then
`AsympLE (separationProfile A) (separationProfile B)`. -/
theorem asympLE_separationProfile_of_isRegularMap {A : SimpleGraph V} {B : SimpleGraph W}
    {Δ : ℕ} {K C : ℝ} {φ : V → W} (hB : B.HasMaxDegreeLE Δ) (hφ : IsRegularMap K C A B φ) :
    AsympLE (separationProfile A) (separationProfile B) := by
  have hD_pos := regFactor_pos Δ (K := K) hφ.one_le
  dsimp only at hD_pos
  refine (asympLE_def _ _).mpr ⟨_, hD_pos, fun r hr ↦ ?_⟩
  have h := separationProfile_le_of_isRegularMap hB hφ hr
  dsimp only at h; linarith

/-- Separation-profile monotonicity for finitely generated subgroups `H ≤ G`. -/
theorem asympLE_separationProfile_mulCayley_subgroup {G : Type*} [Group G] (H : Subgroup G)
    {S_H : Set H} {S_G : Set G}
    (hSH : Group.IsFiniteSymmGenSet S_H) (hSG : Group.IsFiniteSymmGenSet S_G) :
    AsympLE (separationProfile (mulCayley S_H)) (separationProfile (mulCayley S_G)) := by
  obtain ⟨_, _, hreg⟩ := exists_isInjectiveRegularMap_mulCayley_subgroup H hSH hSG
  exact asympLE_separationProfile_of_isRegularMap (hasMaxDegreeLE_mulCayley hSG) hreg.isRegularMap

/-- Generating-set invariance of Cayley-graph separation profiles under
`PaperLib.SimpleGraph.AsympEquiv`. -/
theorem asympEquiv_separationProfile_mulCayley {G : Type*} [Group G] {S₁ S₂ : Set G}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂) :
    AsympEquiv (separationProfile (mulCayley S₁)) (separationProfile (mulCayley S₂)) := by
  obtain ⟨_, _, h12⟩ := exists_isInjectiveRegularMap_mulCayley_id hS₁ hS₂
  obtain ⟨_, _, h21⟩ := exists_isInjectiveRegularMap_mulCayley_id hS₂ hS₁
  exact (asympEquiv_def _ _).mpr
    ⟨asympLE_separationProfile_of_isRegularMap (hasMaxDegreeLE_mulCayley hS₂) h12.isRegularMap,
     asympLE_separationProfile_of_isRegularMap (hasMaxDegreeLE_mulCayley hS₁) h21.isRegularMap⟩

end Monotonicity

/-! ### 5. Eventual (No-Additive-Constant) Asymptotic Order -/

section EventualAsymptotic

/-- Eventual multiplicative asymptotic dominance: there exists `C > 0` such that
`f x ≤ C * g (C * x)` for all `x ≥ C`. -/
def EventualAsympLE (f g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x → f x ≤ C * g (C * x)

/-- Eventual multiplicative asymptotic equivalence: `EventualAsympLE f g ∧ EventualAsympLE g f`. -/
def EventualAsympEquiv (f g : ℝ → ℝ) : Prop :=
  EventualAsympLE f g ∧ EventualAsympLE g f

/-- Definitional unfolding of `PaperLib.SimpleGraph.EventualAsympLE`. -/
theorem eventualAsympLE_def (f g : ℝ → ℝ) :
    EventualAsympLE f g = (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x → f x ≤ C * g (C * x)) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.EventualAsympLE`. -/
theorem eventualAsympLE_iff (f g : ℝ → ℝ) :
    EventualAsympLE f g ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x → f x ≤ C * g (C * x) := Iff.rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.EventualAsympEquiv`. -/
theorem eventualAsympEquiv_def (f g : ℝ → ℝ) :
    EventualAsympEquiv f g = (EventualAsympLE f g ∧ EventualAsympLE g f) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.EventualAsympEquiv`. -/
@[simp, grind =]
theorem eventualAsympEquiv_iff (f g : ℝ → ℝ) :
    EventualAsympEquiv f g ↔ EventualAsympLE f g ∧ EventualAsympLE g f := Iff.rfl

/-- Reflexivity of `PaperLib.SimpleGraph.EventualAsympLE`. -/
theorem EventualAsympLE.refl (f : ℝ → ℝ) : EventualAsympLE f f :=
  ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Reflexivity of `PaperLib.SimpleGraph.EventualAsympEquiv`. -/
theorem EventualAsympEquiv.refl (f : ℝ → ℝ) : EventualAsympEquiv f f :=
  ⟨EventualAsympLE.refl f, EventualAsympLE.refl f⟩

/-- Symmetry of `PaperLib.SimpleGraph.EventualAsympEquiv`. -/
theorem EventualAsympEquiv.symm {f g : ℝ → ℝ} (h : EventualAsympEquiv f g) :
    EventualAsympEquiv g f := ⟨h.2, h.1⟩

/-- Pointwise left monotonicity on `[0, ∞)` for `PaperLib.SimpleGraph.EventualAsympLE`. -/
theorem EventualAsympLE.mono_left {f₁ f₂ g : ℝ → ℝ} (hle : ∀ x : ℝ, 0 ≤ x → f₁ x ≤ f₂ x)
    (h : EventualAsympLE f₂ g) : EventualAsympLE f₁ g := by
  obtain ⟨C, hC, hfg⟩ := h
  exact ⟨C, hC, fun x hx ↦ (hle x (hC.le.trans hx)).trans (hfg x hx)⟩

/-- Pointwise right monotonicity on `[0, ∞)` for `PaperLib.SimpleGraph.EventualAsympLE`. -/
theorem EventualAsympLE.mono_right {f g₁ g₂ : ℝ → ℝ} (h : EventualAsympLE f g₁)
    (hle : ∀ x : ℝ, 0 ≤ x → g₁ x ≤ g₂ x) : EventualAsympLE f g₂ := by
  obtain ⟨C, hC, hfg⟩ := h
  exact ⟨C, hC, fun x hx ↦ (hfg x hx).trans
    (mul_le_mul_of_nonneg_left (hle (C * x) (mul_nonneg hC.le (hC.le.trans hx))) hC.le)⟩

/-- Transitivity of `PaperLib.SimpleGraph.EventualAsympLE` when `h` is nonnegative and monotone on
`[0, ∞)`. -/
theorem EventualAsympLE.trans {f g h : ℝ → ℝ} (hfg : EventualAsympLE f g)
    (hgh : EventualAsympLE g h) (hh_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x)
    (hh_mono : MonotoneOn h (Set.Ici 0)) : EventualAsympLE f h := by
  obtain ⟨C₁, hC₁, h₁⟩ := hfg; obtain ⟨C₂, hC₂, h₂⟩ := hgh
  let C : ℝ := max (max C₁ (C₂ / C₁)) (C₁ * C₂)
  have hC₁_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCdiv_le : C₂ / C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCmul_le : C₁ * C₂ ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ hC₁_le
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := hC_pos.le.trans hx
  have hC₂_le_C₁x : C₂ ≤ C₁ * x := by
    have := mul_le_mul_of_nonneg_left (hCdiv_le.trans hx) hC₁.le
    rwa [mul_div_cancel₀ _ hC₁.ne'] at this
  have hmono : h (C₁ * C₂ * x) ≤ h (C * x) :=
    hh_mono (mul_nonneg (mul_nonneg hC₁.le hC₂.le) hx0) (mul_nonneg hC_pos.le hx0)
      (mul_le_mul_of_nonneg_right hCmul_le hx0)
  calc f x ≤ C₁ * g (C₁ * x) := h₁ x (hC₁_le.trans hx)
    _ ≤ C₁ * (C₂ * h (C₂ * (C₁ * x))) :=
        mul_le_mul_of_nonneg_left (h₂ (C₁ * x) hC₂_le_C₁x) hC₁.le
    _ = (C₁ * C₂) * h (C₁ * C₂ * x) := by
        have harg : C₂ * (C₁ * x) = C₁ * C₂ * x := by ring
        rw [harg]; ring
    _ ≤ (C₁ * C₂) * h (C * x) := mul_le_mul_of_nonneg_left hmono (mul_nonneg hC₁.le hC₂.le)
    _ ≤ C * h (C * x) :=
        mul_le_mul_of_nonneg_right hCmul_le (hh_nonneg _ (mul_nonneg hC_pos.le hx0))

/-- Transitivity of `PaperLib.SimpleGraph.EventualAsympEquiv` on nonnegative monotone functions on
`[0, ∞)`. -/
theorem EventualAsympEquiv.trans {f g h : ℝ → ℝ} (hfg : EventualAsympEquiv f g)
    (hgh : EventualAsympEquiv g h) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hh_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x)
    (hh_mono : MonotoneOn h (Set.Ici 0)) : EventualAsympEquiv f h :=
  ⟨hfg.1.trans hgh.1 hh_nonneg hh_mono, hgh.2.trans hfg.2 hf_nonneg hf_mono⟩

/-- Passing from `PaperLib.SimpleGraph.AsympLE` to `PaperLib.SimpleGraph.EventualAsympLE` when `g`
is monotone on `[0, ∞)` and eventually at least `1`. -/
theorem AsympLE.eventualAsympLE {f g : ℝ → ℝ} (h : AsympLE f g)
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_one : ∃ x₁ : ℝ, 0 ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x → 1 ≤ g x) : EventualAsympLE f g := by
  obtain ⟨C, hC, hfg⟩ := (asympLE_def _ _).mp h; obtain ⟨x₁, _, hg1⟩ := hg_one
  let C' : ℝ := max (2 * C) (x₁ / C)
  have h2C_le : 2 * C ≤ C' := le_max_left _ _
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by linarith) h2C_le
  refine ⟨C', hC'_pos, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := hC'_pos.le.trans hx
  have hx₁_le : x₁ ≤ C * x := by
    have := mul_le_mul_of_nonneg_left ((le_max_right (2 * C) (x₁ / C)).trans hx) hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at this
  have h1_le : 1 ≤ g (C * x) := hg1 (C * x) hx₁_le
  have hmono : g (C * x) ≤ g (C' * x) :=
    hg_mono (mul_nonneg hC.le hx0) (mul_nonneg hC'_pos.le hx0)
      (mul_le_mul_of_nonneg_right (by linarith) hx0)
  calc f x ≤ C * g (C * x) + C := hfg x hx0
    _ ≤ C * g (C * x) + C * g (C * x) := by nlinarith
    _ = (2 * C) * g (C * x) := by ring
    _ ≤ (2 * C) * g (C' * x) := mul_le_mul_of_nonneg_left hmono (by linarith)
    _ ≤ C' * g (C' * x) := mul_le_mul_of_nonneg_right h2C_le (by linarith)

/-- Passing from `PaperLib.SimpleGraph.EventualAsympLE` to `PaperLib.SimpleGraph.AsympLE` when `f`
is bounded above on `[0, M]` (`M ≥ 0`) and `g` is nonnegative and monotone on `[0, ∞)`. -/
theorem EventualAsympLE.asympLE {f g : ℝ → ℝ} (h : EventualAsympLE f g)
    (hf_bdd : ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ M → f x ≤ B)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) (hg_mono : MonotoneOn g (Set.Ici 0)) :
    AsympLE f g := by
  obtain ⟨C, hC, hfg⟩ := h; obtain ⟨B, hB⟩ := hf_bdd C hC.le
  exact AsympLE.of_le_eventually hC hg_nonneg hg_mono hB fun x hx ↦ (hfg x hx).trans (by linarith)

/-- Equivalence of `PaperLib.SimpleGraph.AsympLE` and `PaperLib.SimpleGraph.EventualAsympLE` when
`f` is locally bounded above on `[0, M]` (`M ≥ 0`) and `g` is nonnegative, monotone on `[0, ∞)`,
and eventually at least `1`. -/
theorem asympLE_iff_eventualAsympLE {f g : ℝ → ℝ}
    (hf_bdd : ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ M → f x ≤ B)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_one : ∃ x₁ : ℝ, 0 ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x → 1 ≤ g x) :
    AsympLE f g ↔ EventualAsympLE f g :=
  ⟨fun h ↦ h.eventualAsympLE hg_mono hg_one, fun h ↦ h.asympLE hf_bdd hg_nonneg hg_mono⟩

/-- Every nonempty simple graph `X` satisfies `1 ≤ separationProfile X r` for all `1 ≤ r`. -/
theorem one_le_separationProfile_of_nonempty {V : Type*} [Nonempty V] (X : SimpleGraph V)
    {r : ℝ} (hr : 1 ≤ r) : 1 ≤ separationProfile X r := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let f : (⊥ : SimpleGraph (Fin 1)) →g X := ⟨fun _ ↦ v₀, fun h ↦ False.elim h⟩
  have hle := separationProfile_le_of_subgraph_embed f (fun a b _ ↦ Subsingleton.elim a b)
    (by simpa using hr)
  rw [cutNumber_bot] at hle; simpa using hle

/-- For any graphs `A` and `B` with nonempty `W`,
`AsympLE (separationProfile A) (separationProfile B)` is equivalent to
`EventualAsympLE (separationProfile A) (separationProfile B)`. -/
theorem asympLE_separationProfile_iff_eventualAsympLE {V W : Type*} [Nonempty W]
    (A : SimpleGraph V) (B : SimpleGraph W) :
    AsympLE (separationProfile A) (separationProfile B) ↔
      EventualAsympLE (separationProfile A) (separationProfile B) :=
  asympLE_iff_eventualAsympLE
    (fun M _ ↦ ⟨M, fun _ hx hxM ↦ (separationProfile_le_self A hx).trans hxM⟩)
    (fun x _ ↦ separationProfile_nonneg B x) ((monotone_separationProfile B).monotoneOn _)
    ⟨1, zero_le_one, fun _ hx ↦ one_le_separationProfile_of_nonempty B hx⟩

/-- Eventual (no-additive-constant) separation-profile monotonicity under a `(K, C)`-regular map
into a graph of bounded maximum degree `Δ`. -/
theorem eventualAsympLE_separationProfile_of_isRegularMap {V W : Type*}
    {A : SimpleGraph V} {B : SimpleGraph W} {Δ : ℕ} {K C : ℝ} {φ : V → W}
    (hB : B.HasMaxDegreeLE Δ) (hφ : IsRegularMap K C A B φ) :
    EventualAsympLE (separationProfile A) (separationProfile B) := by
  have hD_pos := regFactor_pos Δ (K := K) hφ.one_le
  dsimp only at hD_pos
  exact ⟨_, hD_pos, fun _ hr ↦ separationProfile_le_of_isRegularMap hB hφ (hD_pos.le.trans hr)⟩

/-- Generating-set invariance of Cayley-graph separation profiles under
`PaperLib.SimpleGraph.EventualAsympEquiv`. -/
theorem eventualAsympEquiv_separationProfile_mulCayley {G : Type*} [Group G] {S₁ S₂ : Set G}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂) :
    EventualAsympEquiv (separationProfile (mulCayley S₁)) (separationProfile (mulCayley S₂)) := by
  obtain ⟨_, _, h12⟩ := exists_isInjectiveRegularMap_mulCayley_id hS₁ hS₂
  obtain ⟨_, _, h21⟩ := exists_isInjectiveRegularMap_mulCayley_id hS₂ hS₁
  exact ⟨eventualAsympLE_separationProfile_of_isRegularMap
      (hasMaxDegreeLE_mulCayley hS₂) h12.isRegularMap,
    eventualAsympLE_separationProfile_of_isRegularMap
      (hasMaxDegreeLE_mulCayley hS₁) h21.isRegularMap⟩

end EventualAsymptotic

/-! ### 6. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- The 2-to-1 parity map `Fin 4 → Fin 2` is `(1, 2)`-regular between complete graphs `K₄ → K₂`. -/
theorem isRegularMap_modTwo_completeGraph_fin4 :
    IsRegularMap 1 2 (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 2))
      (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) := by
  refine IsRegularMap.of_adj zero_lt_one (by norm_num) (fun x y _ ↦ ?_) (fun y ↦ ?_)
  · by_cases hEq : (⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩
    · rw [hEq, edist_self]; simp
    · rw [edist_eq_one_iff_adj.mpr hEq]; simp
  · let φ : Fin 4 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
    have hsub : φ ⁻¹' {y} ⊆ ({⟨y.val, by omega⟩, ⟨y.val + 2, by omega⟩} : Set (Fin 4)) := by
      intro i hi
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        Fin.ext_iff, φ] at hi ⊢; omega
    have henc : (φ ⁻¹' {y}).encard ≤ (2 : ℕ∞) := calc
      (φ ⁻¹' {y}).encard ≤ ({⟨y.val, by omega⟩, ⟨y.val + 2, by omega⟩} : Set (Fin 4)).encard :=
        Set.encard_le_encard hsub
      _ ≤ ({⟨y.val, by omega⟩} : Set (Fin 4)).encard +
          ({⟨y.val + 2, by omega⟩} : Set (Fin 4)).encard := by
        rw [Set.insert_eq]; exact Set.encard_union_le _ _
      _ = 2 := by norm_num
    calc ((φ ⁻¹' {y}).encard).toENNReal ≤ ((2 : ℕ∞)).toENNReal := ENat.toENNReal_mono henc
      _ = ENNReal.ofReal 2 := by simp

/-- The 2-to-1 parity map `Fin 4 → Fin 2` is not an injective regular map `K₄ → K₂`. -/
theorem not_isInjectiveRegularMap_modTwo_completeGraph_fin4 :
    ¬ IsInjectiveRegularMap 1 (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 2))
      (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) := fun h ↦
  absurd (h.injective (by decide) : (0 : Fin 4) = 2) (by decide)

/-- The identity map is not `(1, 1)`-regular from `K₄` to the edgeless graph on `Fin 4`. -/
theorem not_isRegularMap_top_bot_fin4 :
    ¬ IsRegularMap 1 1 (⊤ : SimpleGraph (Fin 4)) (⊥ : SimpleGraph (Fin 4)) id := fun h ↦ by
  have hed := h.edist_adj_le (x := (0 : Fin 4)) (y := (1 : Fin 4)) (by decide)
  dsimp only [id] at hed
  have htop : (⊥ : SimpleGraph (Fin 4)).edist 0 1 = ⊤ :=
    edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by cases p with | cons hadj _ => exact False.elim hadj
  rw [htop] at hed
  exact absurd (top_le_iff.mp hed) (ENat.natCast_ne_top _)

/-- Witness on the infinite nontrivial group `Multiplicative ℤ`: comparing the standard generator
`{±1}` with `{±1, ±2}` yields asymptotically equivalent Cayley-graph separation profiles under both
`PaperLib.SimpleGraph.AsympEquiv` and `PaperLib.SimpleGraph.EventualAsympEquiv`. -/
theorem asympEquiv_separationProfile_mulCayley_int :
    let S₁ := Group.symmUnit ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))
    let S₂ := Group.symmUnit
      ({Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (2 : ℤ)} : Set (Multiplicative ℤ))
    AsympEquiv (separationProfile (mulCayley S₁)) (separationProfile (mulCayley S₂)) ∧
      EventualAsympEquiv (separationProfile (mulCayley S₁)) (separationProfile (mulCayley S₂)) := by
  intro S₁ S₂
  have hcl₁ : Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) = ⊤ :=
    top_unique fun x _ ↦ by
      have hzpow : Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd x = x := by
        rw [← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]
      rw [← hzpow]; exact Subgroup.zpow_mem _ (Subgroup.subset_closure rfl) _
  have hS₁ : Group.IsFiniteSymmGenSet S₁ :=
    Group.isFiniteSymmGenSet_symmUnit (Set.finite_singleton _) hcl₁
  have hS₂ : Group.IsFiniteSymmGenSet S₂ :=
    Group.isFiniteSymmGenSet_symmUnit ((Set.finite_singleton _).insert _)
      (top_unique (hcl₁ ▸ Subgroup.closure_mono (Set.singleton_subset_iff.mpr (Or.inl rfl))))
  exact ⟨asympEquiv_separationProfile_mulCayley hS₁ hS₂,
    eventualAsympEquiv_separationProfile_mulCayley hS₁ hS₂⟩

/-- Non-degeneracy witness for `PaperLib.SimpleGraph.EventualAsympLE`: the identity function is not
eventually dominated by the constant function `1`. -/
theorem not_eventualAsympLE_id_const_one :
    ¬ EventualAsympLE (fun x : ℝ ↦ x) (fun _ : ℝ ↦ 1) := by
  rintro ⟨C, hC, hle⟩
  have h := hle (C + 1) (by linarith)
  linarith

end Witnesses

end PaperLib.SimpleGraph
