/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Coarse.Maps
public import Mathlib.CategoryTheory.Quotient

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Nat

/-!
# Pointed Coarse Spaces, Small-Proper Maps, Coarse Sequences, and Coarse Metrizability

This module develops pointed and sequential coarse-space infrastructure extending
`PaperLib.Topology.Coarse.Basic` and `PaperLib.Topology.Coarse.Maps`:

1. **Small-proper and small-coarse morphisms** (`CoarseSpace.IsSmallProper`,
   `CoarseSpace.IsSmallCoarseMap`): maps pulling coarsely small sets back to coarsely small sets,
   unconditional implication `IsSmallProper.isCoarselyProper`, coincidence with `IsCoarselyProper` /
   `IsCoarseMap` under `[IsConnected X]`, invariance under `CoarseSpace.IsCoarselyClose`,
   preservation by `IsCoarseEmbedding` and `IsCoarseEquiv`, and the separating example
   `(Bool, ⊥) → (Unit, ⊥)`.
2. **Coarse sequences out of `(ℕ, CoarseSpace.ofPseudoMetricSpace ℕ)`**: characterizations of
   small sets (`IsSmall` iff finite), bornologous sequences via single-step controlled relations and
   `CoarseSpace.relPow`, connectivity of `s 0` to `s i`, and properness (`∀ B, IsSmall B → ∃ N,
   ∀ i ≥ N, s i ∉ B`, plus the basepoint-containing variant when `CoarselyConnectedRel ξ (s 0)`),
   without assuming `[IsConnected X]`.
3. **Coarse metrizability** (`CoarseSpace.IsMetrizable`): coarse structures induced by a
   `PseudoEMetricSpace` (equivalently by an `EMetricSpace` via diagonal perturbation), pullback
   along coarse embeddings, invariance under `IsCoarseEquiv` and `IsCoarselyEquivalent`,
   `isMetrizable_real`, and the uncountable-entourage-ideal obstruction on `minConnected ℝ`.
4. **The category of pointed coarse spaces** (`PointedCoarseSpace`, `PointedCoarseMap`): bundled
   pointed coarse spaces and basepoint-preserving coarse maps, `CategoryTheory.LargeCategory`, the
   coarse-closeness `HomRel` and `CategoryTheory.Congruence` instance, and basepoint-adjusted
   coarse inverses (`PointedCoarseMap.exists_inverse_of_isCoarseEquiv`).

## Main definitions

* `CoarseSpace.IsSmallProper`, `CoarseSpace.IsSmallCoarseMap`: small-proper and small-coarse map
  predicates between coarse spaces.
* `CoarseSpace.IsMetrizable`: coarse metrizability via extended pseudometrics.
* `PointedCoarseSpace`, `PointedCoarseSpace.of`, `PointedCoarseSpace.IsMetrizable`: pointed coarse
  spaces `(X, ξ)` with `[CoarseSpace X]`.
* `PointedCoarseMap`, `PointedCoarseMap.ofIsCoarseMap`, `PointedCoarseMap.toCoarseMap`,
  `PointedCoarseMap.id`, `PointedCoarseMap.comp`: basepoint-preserving coarse maps and category
  structure `PointedCoarseSpace.instLargeCategory`.
* `PointedCoarseSpace.closenessRel`, `PointedCoarseSpace.instCongruenceClosenessRel`: coarse
  closeness `HomRel` and categorical `Congruence` on `PointedCoarseSpace`.

## Main results

* `CoarseSpace.IsSmallProper.isCoarselyProper`, `CoarseSpace.isSmallProper_iff_isCoarselyProper`,
  `CoarseSpace.IsSmallCoarseMap.isCoarseMap`, `CoarseSpace.isSmallCoarseMap_iff_isCoarseMap`,
  `CoarseSpace.IsCoarseEmbedding.isSmallProper`, `CoarseSpace.IsCoarselyClose.isSmallProper_iff`,
  `CoarseSpace.isCoarselyProper_const_unit_bool_bot`,
  `CoarseSpace.not_isSmallProper_const_unit_bool_bot`: relation between small-properness and
  coarse properness, invariance under coarse closeness, and non-connected separating example.
* `CoarseSpace.isSmall_nat_iff`, `CoarseSpace.isBornologous_nat_iff`,
  `CoarseSpace.IsBornologous.coarselyConnectedRel_nat`, `CoarseSpace.isSmallProper_nat_iff`,
  `CoarseSpace.isSmallProper_nat_iff_mem_of_isBornologous`,
  `CoarseSpace.isSmallProper_nat_iff_mem_of_isBornologous_eq`: characterization of bornologous and
  small-proper sequences `ℕ → X`.
* `CoarseSpace.isMetrizable_iff_exists_eMetricSpace`,
  `CoarseSpace.IsMetrizable.of_pseudoEMetricSpace`, `CoarseSpace.IsMetrizable.of_pseudoMetricSpace`,
  `CoarseSpace.IsCoarseEmbedding.isMetrizable`, `CoarseSpace.IsCoarseEquiv.isMetrizable_iff`,
  `CoarseSpace.IsCoarselyEquivalent.isMetrizable_iff`, `CoarseSpace.isMetrizable_real`,
  `CoarseSpace.IsMetrizable.exists_countable_basis`,
  `CoarseSpace.not_isMetrizable_of_not_exists_countable_basis`,
  `CoarseSpace.not_isMetrizable_minConnected_real`: extended-metric equivalence, pullback and
  coarse invariance, and countable-basis obstruction for `minConnected ℝ`.
* `PointedCoarseMap.exists_inverse_of_isCoarseEquiv`,
  `PointedCoarseMap.exists_inverse_of_isCoarseEquiv_of_isConnected`: existence of basepoint-adjusted
  coarse inverses for pointed coarse equivalences.

## References

* J. Roe, *Lectures on Coarse Geometry*, University Lecture Series 31,
  American Mathematical Society, Providence, RI, 2003, `doi:10.1090/ulect/031`.
* I. V. Protasov and T. O. Banakh, *Ball structures and colorings of graphs and groups*,
  VNTL Publishers, Lviv, 2003.
* J. Dydak and C. S. Hoffland, *An alternative definition of coarse structures*,
  Topology Appl. **155** (2008), no. 9, 1013–1021, `doi:10.1016/j.topol.2008.01.002`.
* N. Wright, *Simultaneous metrizability of coarse spaces*,
  Proc. Amer. Math. Soc. **139** (2011), no. 9, 3383–3392,
  `doi:10.1090/s0002-9939-2011-10805-0`.

## Tags

coarse space, pointed coarse space, small-proper map, coarse sequence, coarse metrizability
-/

public section

open Filter Function Set
open scoped SetRel NNReal ENNReal

universe u

namespace CoarseSpace

/-! ### Small-Proper and Small-Coarse Maps -/

section SmallProper

variable {X Y Z : Type*} [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z]

/-- A map `f : X → Y` between coarse spaces is **small-proper** if preimages of coarsely small
sets (`IsSmall`) in `Y` are coarsely small in `X`. -/
@[expose] def IsSmallProper (f : X → Y) : Prop :=
  ∀ ⦃B : Set Y⦄, IsSmall B → IsSmall (f ⁻¹' B)

/-- Definitional unfolding of `CoarseSpace.IsSmallProper`. -/
theorem isSmallProper_def (f : X → Y) :
    IsSmallProper f ↔ ∀ ⦃B : Set Y⦄, IsSmall B → IsSmall (f ⁻¹' B) := .rfl

/-- Logical characterization of `CoarseSpace.IsSmallProper`. -/
theorem isSmallProper_iff {f : X → Y} :
    IsSmallProper f ↔ ∀ ⦃B : Set Y⦄, IsSmall B → IsSmall (f ⁻¹' B) := .rfl

/-- Preimages of coarsely small sets under a small-proper map are coarsely small. -/
theorem IsSmallProper.isSmall_preimage {f : X → Y} (hf : IsSmallProper f) {B : Set Y}
    (hB : IsSmall B) : IsSmall (f ⁻¹' B) := hf hB

/-- The identity map on any coarse space is small-proper. -/
protected theorem IsSmallProper.id : IsSmallProper (id : X → X) := fun _ hB ↦ hB

/-- Composition of small-proper maps is small-proper. -/
protected theorem IsSmallProper.comp {g : Y → Z} {f : X → Y} (hg : IsSmallProper g)
    (hf : IsSmallProper f) : IsSmallProper (g ∘ f) := fun _ hB ↦ hf (hg hB)

/-- A map `f : X → Y` between coarse spaces is a **small-coarse map** if it is both bornologous
and small-proper. -/
@[expose] def IsSmallCoarseMap (f : X → Y) : Prop := IsBornologous f ∧ IsSmallProper f

/-- Definitional unfolding of `CoarseSpace.IsSmallCoarseMap`. -/
theorem isSmallCoarseMap_def (f : X → Y) :
    IsSmallCoarseMap f ↔ IsBornologous f ∧ IsSmallProper f := .rfl

/-- Logical characterization of `CoarseSpace.IsSmallCoarseMap`. -/
@[simp, grind =]
theorem isSmallCoarseMap_iff {f : X → Y} :
    IsSmallCoarseMap f ↔ IsBornologous f ∧ IsSmallProper f := .rfl

/-- Every small-coarse map is bornologous. -/
theorem IsSmallCoarseMap.isBornologous {f : X → Y} (hf : IsSmallCoarseMap f) :
    IsBornologous f := hf.1

/-- Every small-coarse map is small-proper. -/
theorem IsSmallCoarseMap.isSmallProper {f : X → Y} (hf : IsSmallCoarseMap f) :
    IsSmallProper f := hf.2

/-- The identity map on any coarse space is a small-coarse map. -/
protected theorem IsSmallCoarseMap.id : IsSmallCoarseMap (id : X → X) := ⟨.id, .id⟩

/-- Composition of small-coarse maps is a small-coarse map. -/
protected theorem IsSmallCoarseMap.comp {g : Y → Z} {f : X → Y} (hg : IsSmallCoarseMap g)
    (hf : IsSmallCoarseMap f) : IsSmallCoarseMap (g ∘ f) :=
  ⟨hg.isBornologous.comp hf.isBornologous, hg.isSmallProper.comp hf.isSmallProper⟩

private lemma isSmall_image_singleton {E : SetRel Y Y} (hE : IsControlled E) (y : Y) :
    IsSmall (E.image {y}) := by
  rw [isSmall_def]
  refine (hE.inv.comp hE).mono ?_
  rintro ⟨a, b⟩ ⟨⟨_, hy₁ : _ = y, ha⟩, ⟨_, hy₂ : _ = y, hb⟩⟩
  exact ⟨y, hy₁ ▸ ha, hy₂ ▸ hb⟩

/-- Every small-proper map is unconditionally coarsely proper (`IsCoarselyProper`). -/
theorem IsSmallProper.isCoarselyProper {f : X → Y} (hf : IsSmallProper f) :
    IsCoarselyProper f := by
  intro B hB
  rcases (isBounded_def B).mp hB with ⟨F, hF, E, hE, hsub⟩
  have hpre : f ⁻¹' B ⊆ ⋃ y ∈ F, f ⁻¹' (E.image {y}) := by
    rw [← preimage_iUnion₂]
    exact preimage_mono fun b hb ↦
      let ⟨y, hyF, hyb⟩ := hsub hb
      mem_iUnion₂.mpr ⟨y, hyF, y, mem_singleton y, hyb⟩
  have hb_union : IsBounded (⋃ y ∈ F, f ⁻¹' (E.image {y})) := by
    rw [← @isBounded_toBornology_iff X _]
    refine (@Bornology.isBounded_biUnion Y X (toBornology X) F
      (fun y ↦ f ⁻¹' (E.image {y})) hF).mpr fun y _ ↦ ?_
    rw [@isBounded_toBornology_iff X _]
    exact (hf (isSmall_image_singleton hE y)).isBounded
  exact hb_union.mono hpre

/-- Every small-coarse map is unconditionally a coarse map (`IsCoarseMap`). -/
theorem IsSmallCoarseMap.isCoarseMap {f : X → Y} (hf : IsSmallCoarseMap f) :
    IsCoarseMap f :=
  ⟨hf.isBornologous, hf.isSmallProper.isCoarselyProper⟩

/-- For a coarsely connected domain `X`, `IsSmallProper` and `IsCoarselyProper` coincide. -/
theorem isSmallProper_iff_isCoarselyProper [IsConnected X] {f : X → Y} :
    IsSmallProper f ↔ IsCoarselyProper f :=
  ⟨IsSmallProper.isCoarselyProper, fun hf _ hB ↦
    isBounded_iff_isSmall.mp (hf hB.isBounded)⟩

/-- For a coarsely connected domain `X`, `IsSmallCoarseMap` and `IsCoarseMap` coincide. -/
theorem isSmallCoarseMap_iff_isCoarseMap [IsConnected X] {f : X → Y} :
    IsSmallCoarseMap f ↔ IsCoarseMap f := by
  rw [isSmallCoarseMap_iff, isCoarseMap_iff, isSmallProper_iff_isCoarselyProper]

/-- Every coarse embedding is unconditionally small-proper. -/
theorem IsCoarseEmbedding.isSmallProper {f : X → Y} (hf : IsCoarseEmbedding f) :
    IsSmallProper f := fun _ hB ↦
  (hf.preimage_isControlled hB).mono fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ ⟨hx, hy⟩

/-- Every coarse embedding is unconditionally a small-coarse map. -/
theorem IsCoarseEmbedding.isSmallCoarseMap {f : X → Y} (hf : IsCoarseEmbedding f) :
    IsSmallCoarseMap f :=
  ⟨hf.isBornologous, hf.isSmallProper⟩

/-- Every coarse equivalence is unconditionally small-proper. -/
theorem IsCoarseEquiv.isSmallProper {f : X → Y} (hf : IsCoarseEquiv f) :
    IsSmallProper f :=
  hf.isCoarseEmbedding.isSmallProper

/-- Every coarse equivalence is unconditionally a small-coarse map. -/
theorem IsCoarseEquiv.isSmallCoarseMap {f : X → Y} (hf : IsCoarseEquiv f) :
    IsSmallCoarseMap f :=
  hf.isCoarseEmbedding.isSmallCoarseMap

/-- Transfer of `CoarseSpace.IsSmallProper` across `CoarseSpace.IsCoarselyClose`
(unconditionally, without connectivity). -/
theorem IsSmallProper.of_isCoarselyClose {f g : X → Y} (hf : IsSmallProper f)
    (hfg : IsCoarselyClose f g) : IsSmallProper g := by
  intro B hB
  let R : SetRel Y Y := Set.range fun x : X ↦ (f x, g x)
  have hB' : IsSmall (R.inv.image B) := by
    rw [isSmall_def]
    refine ((hfg.comp hB).comp hfg.inv).mono ?_
    rintro ⟨u, v⟩ ⟨⟨a, ha, hau⟩, ⟨b, hb, hbv⟩⟩
    exact ⟨b, ⟨a, hau, ha, hb⟩, hbv⟩
  exact (hf hB').mono fun x hx ↦ ⟨g x, hx, x, rfl⟩

/-- Coarse closeness unconditionally preserves `CoarseSpace.IsSmallProper`. -/
theorem IsCoarselyClose.isSmallProper_iff {f g : X → Y} (hfg : IsCoarselyClose f g) :
    IsSmallProper f ↔ IsSmallProper g :=
  ⟨fun hf ↦ hf.of_isCoarselyClose hfg, fun hg ↦ hg.of_isCoarselyClose hfg.symm⟩

/-- Coarse closeness unconditionally preserves `CoarseSpace.IsSmallCoarseMap`. -/
theorem IsCoarselyClose.isSmallCoarseMap_iff {f g : X → Y} (hfg : IsCoarselyClose f g) :
    IsSmallCoarseMap f ↔ IsSmallCoarseMap g :=
  and_congr hfg.isBornologous_iff hfg.isSmallProper_iff

/-- The constant map `(Bool, ⊥) → (Unit, ⊥)` is coarsely proper (`IsCoarselyProper`). -/
theorem isCoarselyProper_const_unit_bool_bot :
    @IsCoarselyProper Bool Unit ⊥ ⊥ (fun _ : Bool ↦ ()) :=
  fun _ _ ↦ @IsBounded.of_finite Bool ⊥ _ (Set.toFinite _)

/-- The constant map `(Bool, ⊥) → (Unit, ⊥)` is not small-proper (`IsSmallProper`), showing that
`[IsConnected]` cannot be dropped from `isSmallProper_iff_isCoarselyProper`. -/
theorem not_isSmallProper_const_unit_bool_bot :
    ¬ @IsSmallProper Bool Unit ⊥ ⊥ (fun _ : Bool ↦ ()) := by
  intro h
  have hunit : @IsSmall Unit ⊥ (Set.univ : Set Unit) := by
    rw [@isSmall_def Unit ⊥, isControlled_bot_iff]
    rintro ⟨a, b⟩ _
    exact Subsingleton.elim a b
  have hbool := @h Set.univ hunit
  rw [@isSmall_def Bool ⊥, isControlled_bot_iff] at hbool
  cases hbool (⟨mem_univ true, mem_univ false⟩ :
    (true, false) ∈ ((fun _ : Bool ↦ ()) ⁻¹' Set.univ) ×ˢ ((fun _ : Bool ↦ ()) ⁻¹' Set.univ))

end SmallProper

/-! ### Coarse Sequences on `ℕ` -/

section CoarseSequencesNat

/-- A subset of `(ℕ, CoarseSpace.ofPseudoMetricSpace ℕ)` is coarsely small iff it is finite. -/
theorem isSmall_nat_iff {B : Set ℕ} :
    @IsSmall ℕ (ofPseudoMetricSpace ℕ) B ↔ B.Finite := by
  rw [isSmall_ofPseudoMetricSpace_iff]
  refine ⟨fun hB ↦ ?_, fun hB ↦ hB.isBounded⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hB
  rw [Nat.closedBall_eq_Icc] at hr
  exact (Set.finite_Icc _ _).subset hr

private lemma dist_le_of_step_relPow {X : Type*} {V : SetRel X X} {s : ℕ → X}
    (hstep : ∀ i : ℕ, (s i, s (i + 1)) ∈ V) :
    ∀ k i : ℕ, (s i, s (i + k)) ∈ relPow V k
  | 0, i => by simp
  | k + 1, i => by
    rw [← Nat.add_assoc, relPow_succ]
    exact ⟨s (i + k), dist_le_of_step_relPow hstep k i, hstep (i + k)⟩

private lemma relPow_mono_of_isRefl {X : Type*} {V : SetRel X X} (hV : V.IsRefl)
    {m n : ℕ} {a b : X} (hmn : m ≤ n) (hab : (a, b) ∈ relPow V m) :
    (a, b) ∈ relPow V n := by
  rcases Nat.exists_eq_add_of_le hmn with ⟨d, rfl⟩
  induction d with
  | zero => simpa only [Nat.add_zero] using hab
  | succ d ih =>
    rw [← Nat.add_assoc, relPow_succ]
    exact ⟨b, ih (Nat.le_add_right m d), hV.refl b⟩

/-- A sequence `s : ℕ → X` is bornologous out of `(ℕ, CoarseSpace.ofPseudoMetricSpace ℕ)` iff
consecutive steps `(s i, s (i + 1))` lie in a single controlled relation `E` in `X`. -/
theorem isBornologous_nat_iff {X : Type*} [CoarseSpace X] {s : ℕ → X} :
    @IsBornologous ℕ X (ofPseudoMetricSpace ℕ) _ s ↔
      ∃ E : SetRel X X, IsControlled E ∧ ∀ i : ℕ, (s i, s (i + 1)) ∈ E := by
  refine ⟨fun hs ↦ ?_, fun ⟨E, hE, hstep⟩ F hF ↦ ?_⟩
  · -- Step 1: Push forward the unit-shift entourage `{(i, i + 1)}` along `s`.
    have hstep1 : @IsControlled ℕ (ofPseudoMetricSpace ℕ)
        (Set.range fun i : ℕ ↦ (i, i + 1)) := by
      refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, ?_⟩
      rintro _ ⟨i, rfl⟩
      rw [Nat.dist_eq]
      norm_num
    exact ⟨Prod.map s s '' (Set.range fun i : ℕ ↦ (i, i + 1)), hs hstep1,
      fun i ↦ ⟨(i, i + 1), ⟨i, rfl⟩, rfl⟩⟩
  · -- Step 2: Bound `Prod.map s s '' F` by `relPow (SetRel.id ∪ E ∪ E.inv) ⌈R⌉₊`.
    rcases isControlled_ofPseudoMetricSpace_iff.mp hF with ⟨R, _, hR⟩
    let k : ℕ := ⌈R⌉₊
    let V : SetRel X X := SetRel.id ∪ E ∪ E.inv
    have hVrefl : V.IsRefl := isRefl_id_union_inv E
    have hVsymm : V.IsSymm := isSymm_id_union_inv E
    have hpow : IsControlled (relPow V k) := hE.symm_refl_superset.relPow k
    refine hpow.mono ?_
    rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    have hdist : |(i : ℝ) - j| ≤ R := Nat.dist_eq i j ▸ hR (i, j) hij
    have hchain : ∀ m : ℕ, (s i, s (i + m)) ∈ relPow V m := fun m ↦
      dist_le_of_step_relPow (fun n ↦ Or.inl (Or.inr (hstep n))) m i
    have hchain_rev : ∀ m : ℕ, (s (j + m), s j) ∈ relPow V m := fun m ↦ by
      have hfwd : (s j, s (j + m)) ∈ relPow V m :=
        dist_le_of_step_relPow (fun n ↦ Or.inl (Or.inr (hstep n))) m j
      rwa [← relPow_inv_of_isSymm V m]
    rcases le_total i j with hij_le | hji_le
    · have hmj : j - i ≤ k := by
        simpa only [Nat.ceil_natCast] using
          Nat.ceil_mono (show ((j - i : ℕ) : ℝ) ≤ R by
            rw [Nat.cast_sub hij_le]
            exact (abs_sub_le_iff.mp hdist).2)
      have hmem : (s i, s (i + (j - i))) ∈ relPow V (j - i) := hchain (j - i)
      rw [Nat.add_sub_cancel' hij_le] at hmem
      exact relPow_mono_of_isRefl hVrefl hmj hmem
    · have hmi : i - j ≤ k := by
        simpa only [Nat.ceil_natCast] using
          Nat.ceil_mono (show ((i - j : ℕ) : ℝ) ≤ R by
            rw [Nat.cast_sub hji_le]
            exact (abs_sub_le_iff.mp hdist).1)
      have hmem : (s (j + (i - j)), s j) ∈ relPow V (i - j) := hchain_rev (i - j)
      rw [Nat.add_sub_cancel' hji_le] at hmem
      exact relPow_mono_of_isRefl hVrefl hmi hmem

/-- Every bornologous sequence `s : ℕ → X` stays in the coarse connected component of `s 0`. -/
theorem IsBornologous.coarselyConnectedRel_nat {X : Type*} [CoarseSpace X] {s : ℕ → X}
    (hs : @IsBornologous ℕ X (ofPseudoMetricSpace ℕ) _ s) (i : ℕ) :
    CoarselyConnectedRel (s 0) (s i) := by
  have hi : @CoarselyConnectedRel ℕ (ofPseudoMetricSpace ℕ) 0 i :=
    (isConnected_ofPseudoMetricSpace ℕ).isControlled_pair 0 i
  refine (hs hi).mono ?_
  rintro _ hmem
  rw [mem_singleton_iff.mp hmem]
  exact ⟨(0, i), mem_singleton (0, i), rfl⟩

/-- A sequence `s : ℕ → X` is small-proper out of `(ℕ, CoarseSpace.ofPseudoMetricSpace ℕ)` iff it
eventually leaves every coarsely small set `B ⊆ X` (without assuming `[IsConnected X]`). -/
theorem isSmallProper_nat_iff {X : Type*} [CoarseSpace X] {s : ℕ → X} :
    @IsSmallProper ℕ X (ofPseudoMetricSpace ℕ) _ s ↔
      ∀ B : Set X, IsSmall B → ∃ N : ℕ, ∀ i ≥ N, s i ∉ B := by
  refine ⟨fun hs B hB ↦ ?_, fun h B hB ↦ ?_⟩
  · have hfin : (s ⁻¹' B).Finite := isSmall_nat_iff.mp (hs hB)
    rcases hfin.bddAbove with ⟨N₀, hN₀⟩
    exact ⟨N₀ + 1, fun i hi hmem ↦ by
      have hi_le : i ≤ N₀ := hN₀ hmem
      omega⟩
  · obtain ⟨N, hN⟩ := h B hB
    rw [isSmall_nat_iff]
    exact (Set.finite_lt_nat N).subset fun i hi ↦ by
      by_contra hle
      exact hN i (Nat.not_lt.mp hle) hi

private lemma isSmall_insert_of_coarselyConnectedRel {X : Type*} [CoarseSpace X]
    {ξ b : X} {B : Set X} (hB : IsSmall B) (hb : b ∈ B) (hbc : CoarselyConnectedRel ξ b) :
    IsSmall (insert ξ B) := by
  rw [isSmall_def]
  have hcomp₁ : IsControlled ({(ξ, b)} ○ (B ×ˢ B)) := hbc.comp hB
  have hcomp₂ : IsControlled ((B ×ˢ B) ○ {(b, ξ)}) := hB.comp (coarselyConnectedRel_symm hbc)
  refine (((coarselyConnectedRel_refl ξ |>.union hcomp₁).union hcomp₂).union hB).mono ?_
  rintro ⟨x, y⟩ ⟨hx : x ∈ insert ξ B, hy : y ∈ insert ξ B⟩
  rcases mem_insert_iff.mp hx with rfl | hxB <;>
    rcases mem_insert_iff.mp hy with rfl | hyB
  · exact Or.inl (Or.inl (Or.inl rfl))
  · exact Or.inl (Or.inl (Or.inr ⟨b, rfl, hb, hyB⟩))
  · exact Or.inl (Or.inr ⟨b, ⟨hxB, hb⟩, rfl⟩)
  · exact Or.inr ⟨hxB, hyB⟩

/-- When `s : ℕ → X` is bornologous out of `(ℕ, ofPseudoMetricSpace ℕ)` and `ξ` lies in the same
coarse connected component as `s 0`, small-properness of `s` is equivalent to eventually leaving
every coarsely small set containing `ξ` (without assuming `[IsConnected X]`). -/
theorem isSmallProper_nat_iff_mem_of_isBornologous {X : Type*} [CoarseSpace X] {ξ : X}
    {s : ℕ → X} (hs : @IsBornologous ℕ X (ofPseudoMetricSpace ℕ) _ s)
    (h0 : CoarselyConnectedRel ξ (s 0)) :
    @IsSmallProper ℕ X (ofPseudoMetricSpace ℕ) _ s ↔
      ∀ B : Set X, IsSmall B → ξ ∈ B → ∃ N : ℕ, ∀ i ≥ N, s i ∉ B := by
  rw [isSmallProper_nat_iff]
  refine ⟨fun h B hB _ ↦ h B hB, fun h B hB ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact ⟨0, fun _ _ ↦ id⟩
  · by_cases hbc : CoarselyConnectedRel ξ b
    · -- Step 1: When `b` is coarsely connected to `ξ`, `insert ξ B` is also coarsely small.
      obtain ⟨N, hN⟩ := h (insert ξ B) (isSmall_insert_of_coarselyConnectedRel hB hb hbc)
        (mem_insert ξ B)
      exact ⟨N, fun i hi hmem ↦ hN i hi (mem_insert_of_mem ξ hmem)⟩
    · -- Step 2: Otherwise `s` stays in the component of `ξ`, hence avoids `B` from index `0`.
      refine ⟨0, fun i _ hmem ↦ hbc ?_⟩
      have hsi_conn : CoarselyConnectedRel ξ (s i) :=
        coarselyConnectedRel_trans h0 (hs.coarselyConnectedRel_nat i)
      have hsb : CoarselyConnectedRel (s i) b := by
        rw [coarselyConnectedRel_def]
        exact IsControlled.mono hB fun _ hp ↦
          (mem_singleton_iff.mp hp).symm ▸ (⟨hmem, hb⟩ : (s i, b) ∈ B ×ˢ B)
      exact coarselyConnectedRel_trans hsi_conn hsb

/-- Specialization of `isSmallProper_nat_iff_mem_of_isBornologous` when `s 0 = ξ`. -/
theorem isSmallProper_nat_iff_mem_of_isBornologous_eq {X : Type*} [CoarseSpace X] {ξ : X}
    {s : ℕ → X} (hs : @IsBornologous ℕ X (ofPseudoMetricSpace ℕ) _ s) (h0 : s 0 = ξ) :
    @IsSmallProper ℕ X (ofPseudoMetricSpace ℕ) _ s ↔
      ∀ B : Set X, IsSmall B → ξ ∈ B → ∃ N : ℕ, ∀ i ≥ N, s i ∉ B :=
  isSmallProper_nat_iff_mem_of_isBornologous hs (h0 ▸ coarselyConnectedRel_refl ξ)

end CoarseSequencesNat

/-! ### Coarse Metrizability -/

section Metrizability

/-- A coarse space `(X, c)` is **coarsely metrizable** if `c` is induced by some extended
pseudometric (`PseudoEMetricSpace`) on `X`. -/
@[expose] def IsMetrizable (X : Type*) [c : CoarseSpace X] : Prop :=
  ∃ d : PseudoEMetricSpace X, c = @ofPseudoEMetricSpace X d

/-- Definitional unfolding of `CoarseSpace.IsMetrizable`. -/
theorem isMetrizable_def (X : Type*) [c : CoarseSpace X] :
    IsMetrizable X ↔ ∃ d : PseudoEMetricSpace X, c = @ofPseudoEMetricSpace X d := .rfl

/-- Logical characterization of `CoarseSpace.IsMetrizable`. -/
theorem isMetrizable_iff {X : Type*} [c : CoarseSpace X] :
    IsMetrizable X ↔ ∃ d : PseudoEMetricSpace X, c = @ofPseudoEMetricSpace X d := .rfl

/-- Any coarse space induced by a `PseudoEMetricSpace` is coarsely metrizable. -/
theorem IsMetrizable.of_pseudoEMetricSpace (X : Type*) [d : PseudoEMetricSpace X] :
    @IsMetrizable X (ofPseudoEMetricSpace X) := ⟨d, rfl⟩

/-- Any coarse space induced by a `PseudoMetricSpace` is coarsely metrizable. -/
theorem IsMetrizable.of_pseudoMetricSpace (X : Type*) [d : PseudoMetricSpace X] :
    @IsMetrizable X (ofPseudoMetricSpace X) :=
  ⟨d.toPseudoEMetricSpace, ofPseudoMetricSpace_eq_ofPseudoEMetricSpace X⟩

/-- `ℝ` with `ofPseudoMetricSpace ℝ` is coarsely metrizable. -/
theorem isMetrizable_real : @IsMetrizable ℝ (ofPseudoMetricSpace ℝ) :=
  IsMetrizable.of_pseudoMetricSpace ℝ

/-- A coarse space `(X, c)` is coarsely metrizable iff `c` is induced by a genuine extended metric
(`EMetricSpace`) on `X` (obtained by adding a unit off-diagonal floor `1` so `edist x y < ⊤`
remains unaffected up to bounded additive shift). -/
theorem isMetrizable_iff_exists_eMetricSpace {X : Type*} [c : CoarseSpace X] :
    IsMetrizable X ↔ ∃ d : EMetricSpace X, c = @ofPseudoEMetricSpace X d.toPseudoEMetricSpace := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ⟨d.toPseudoEMetricSpace, hd⟩⟩
  classical
  -- Step 1: Shift off-diagonal `edist` by `+ 1` so zero distance forces equality.
  let ed' : X → X → ℝ≥0∞ := fun x y ↦ if x = y then 0 else @edist X d.toEDist x y + 1
  have hed'_self : ∀ x : X, ed' x x = 0 := fun x ↦ ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hed'_comm : ∀ x y : X, ed' x y = ed' y x := fun x y ↦ by
    by_cases h : x = y
    · subst h; rfl
    · simp only [ed', h, Ne.symm h, ↓reduceIte, @PseudoEMetricSpace.edist_comm X d x y]
  have hed'_tri : ∀ x y z : X, ed' x z ≤ ed' x y + ed' y z := fun x y z ↦ by
    by_cases hxz : x = z
    · rw [hxz, hed'_self]; exact OrderBot.bot_le _
    · by_cases hxy : x = y
      · subst hxy; rw [hed'_self, zero_add]
      · by_cases hyz : y = z
        · subst hyz; rw [hed'_self, add_zero]
        · simp only [ed', hxz, hxy, hyz, ↓reduceIte]
          refine (add_le_add_left (@PseudoEMetricSpace.edist_triangle X d x y z) 1).trans ?_
          rw [add_right_comm (@edist X d.toEDist x y) (@edist X d.toEDist y z) 1]
          exact add_le_add_right le_self_add _
  -- Step 2: Package `ed'` as an `EMetricSpace` on `X`.
  let d_e : EMetricSpace X :=
    { PseudoEMetricSpace.ofEDist ed' hed'_self hed'_comm hed'_tri with
      eq_of_edist_eq_zero := fun {x y} h ↦ by
        by_contra hne
        have hval : ed' x y = 0 := h
        simp only [ed', hne, ↓reduceIte] at hval
        exact one_ne_zero (add_eq_zero.mp hval).2 }
  -- Step 3: Show `d` and `d_e` induce identical controlled sets via `+ 1` shift.
  have heq : @ofPseudoEMetricSpace X d = @ofPseudoEMetricSpace X d_e.toPseudoEMetricSpace := by
    refine CoarseSpace.ext fun E ↦ ?_
    rw [@isControlled_ofPseudoEMetricSpace_iff X d,
      @isControlled_ofPseudoEMetricSpace_iff X d_e.toPseudoEMetricSpace]
    refine ⟨fun ⟨R, hR⟩ ↦ ⟨R + 1, fun p hp ↦ ?_⟩, fun ⟨R, hR⟩ ↦ ⟨R, fun p hp ↦ ?_⟩⟩
    · by_cases heq : p.1 = p.2
      · rw [heq, @PseudoEMetricSpace.edist_self X d_e.toPseudoEMetricSpace]
        exact OrderBot.bot_le _
      · have hed : @edist X d_e.toEDist p.1 p.2 = @edist X d.toEDist p.1 p.2 + 1 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h heq
        rw [hed, ENNReal.coe_add, ENNReal.coe_one]
        exact add_le_add_left (hR p hp) 1
    · by_cases heq : p.1 = p.2
      · rw [heq, @PseudoEMetricSpace.edist_self X d]
        exact OrderBot.bot_le _
      · have hed : @edist X d_e.toEDist p.1 p.2 = @edist X d.toEDist p.1 p.2 + 1 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h heq
        exact (le_add_right le_rfl).trans (hed ▸ hR p hp)
  exact ⟨d_e, hd.trans heq⟩

/-- Coarse metrizability pulls back along any coarse embedding `f : X → Y`. -/
theorem IsCoarseEmbedding.isMetrizable {X Y : Type*} [cX : CoarseSpace X] [cY : CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) (hY : IsMetrizable Y) : IsMetrizable X := by
  rcases hY with ⟨dY, rfl⟩
  let dX : PseudoEMetricSpace X := PseudoEMetricSpace.induced f dY
  refine ⟨dX, (@isCoarseEmbedding_iff_eq_comap X Y cX (ofPseudoEMetricSpace Y) f).mp hf |>.trans ?_⟩
  ext E
  rw [isControlled_comap_iff, isControlled_ofPseudoEMetricSpace_iff,
    isControlled_ofPseudoEMetricSpace_iff]
  refine ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun p hp ↦ ?_⟩, fun ⟨R, hR⟩ ↦ ⟨R, ?_⟩⟩
  · exact hR (f p.1, f p.2) ⟨p, hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hR p hp

/-- A coarse equivalence preserves coarse metrizability in both directions. -/
theorem IsCoarseEquiv.isMetrizable_iff {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEquiv f) : IsMetrizable X ↔ IsMetrizable Y := by
  rcases hf.exists_isCoarseEquiv with ⟨g, hg, _, _⟩
  exact ⟨fun hX ↦ hg.isCoarseEmbedding.isMetrizable hX,
    fun hY ↦ hf.isCoarseEmbedding.isMetrizable hY⟩

/-- Coarsely equivalent spaces are simultaneously coarsely metrizable or non-metrizable. -/
theorem IsCoarselyEquivalent.isMetrizable_iff {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    (h : IsCoarselyEquivalent X Y) : IsMetrizable X ↔ IsMetrizable Y :=
  let ⟨_, hf⟩ := h; hf.isMetrizable_iff

/-- Every coarsely metrizable coarse space has a countable cofinal basis of controlled relations
(the integer-radius balls `{p | edist p.1 p.2 ≤ n}` for `n : ℕ`). -/
theorem IsMetrizable.exists_countable_basis {X : Type*} [CoarseSpace X] (hX : IsMetrizable X) :
    ∃ B : ℕ → SetRel X X, (∀ n, IsControlled (B n)) ∧
      ∀ E : SetRel X X, IsControlled E → ∃ n : ℕ, E ⊆ B n := by
  rcases hX with ⟨d, rfl⟩
  refine ⟨fun n : ℕ ↦ {p : X × X | @edist X d.toEDist p.1 p.2 ≤ n}, fun n ↦ ?_, fun E hE ↦ ?_⟩
  · rw [isControlled_ofPseudoEMetricSpace_iff]
    exact ⟨n, fun p hp ↦ by
      have hp' : @edist X d.toEDist p.1 p.2 ≤ (n : ℝ≥0∞) := hp
      simpa only [ENNReal.coe_natCast] using hp'⟩
  · rcases isControlled_ofPseudoEMetricSpace_iff.mp hE with ⟨R, hR⟩
    refine ⟨⌈(R : ℝ)⌉₊, fun p hp ↦ (hR p hp).trans ?_⟩
    rw [← ENNReal.coe_natCast]
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (Nat.le_ceil _))

/-- If the entourage ideal of `X` has no countable cofinal sequence of controlled sets, then `X`
is not coarsely metrizable. -/
theorem not_isMetrizable_of_not_exists_countable_basis {X : Type*} [CoarseSpace X]
    (h : ¬ ∃ B : ℕ → SetRel X X, (∀ n, IsControlled (B n)) ∧
      ∀ E : SetRel X X, IsControlled E → ∃ n : ℕ, E ⊆ B n) : ¬ IsMetrizable X :=
  fun hX ↦ h hX.exists_countable_basis

/-- `CoarseSpace.minConnected ℝ` is not coarsely metrizable because `{(0, x) | x : ℝ}` is an
uncountable family of singleton off-diagonal controlled relations whose finite off-diagonal parts
cannot be covered by countably many controlled sets. -/
theorem not_isMetrizable_minConnected_real :
    ¬ @IsMetrizable ℝ (minConnected ℝ) := by
  refine @not_isMetrizable_of_not_exists_countable_basis ℝ (minConnected ℝ) ?_
  rintro ⟨B, hBc, hBcov⟩
  -- Step 1: Countably many finite off-diagonal parts cover at most countably many pairs.
  have hcnt : (⋃ n : ℕ, B n \ (SetRel.id : SetRel ℝ ℝ)).Countable :=
    Set.countable_iUnion fun n ↦ (isControlled_minConnected_iff.mp (hBc n)).countable
  -- Step 2: Every `(0, x)` for `x ≠ 0` is controlled in `minConnected ℝ`, forcing `{0}ᶜ` countable.
  have hcov_all : ∀ x : ℝ, x ≠ 0 → (0, x) ∈ ⋃ n : ℕ, B n \ (SetRel.id : SetRel ℝ ℝ) :=
    fun x hx ↦ by
      obtain ⟨n, hn⟩ := hBcov {(0, x)} ((isConnected_minConnected ℝ).isControlled_pair 0 x)
      exact mem_iUnion.mpr ⟨n, hn (mem_singleton _), fun hid ↦ hx (SetRel.mem_id.mp hid).symm⟩
  have hcnt_img : ((fun x : ℝ ↦ ((0 : ℝ), x)) '' ({(0 : ℝ)}ᶜ)).Countable :=
    hcnt.mono fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hcov_all x hx
  have hinj : Function.Injective (fun x : ℝ ↦ ((0 : ℝ), x)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hcnt_compl : ({(0 : ℝ)}ᶜ : Set ℝ).Countable :=
    Set.countable_of_injective_of_countable_image hinj.injOn hcnt_img
  have huniv : (Set.univ : Set ℝ) = insert (0 : ℝ) ({(0 : ℝ)}ᶜ) := by ext x; simp [em]
  exact not_countable_iff.mpr (inferInstance : Uncountable ℝ)
    (Set.countable_univ_iff.mp (huniv ▸ hcnt_compl.insert 0))

end Metrizability

end CoarseSpace

/-! ### Category of Pointed Coarse Spaces and Congruence by Closeness -/

section PointedCoarseCategory

/-- A **pointed coarse space** `(X, ξ)` in universe `u`: a carrier type `carrier : Type u` equipped
with a `CoarseSpace` structure and a distinguished basepoint `point : carrier`. -/
structure PointedCoarseSpace : Type (u + 1) where
  /-- The underlying carrier type of the pointed coarse space. -/
  carrier : Type u
  /-- The `CoarseSpace` structure on `carrier`. -/
  [coarse : CoarseSpace carrier]
  /-- The distinguished basepoint in `carrier`. -/
  point : carrier

attribute [instance] PointedCoarseSpace.coarse

namespace PointedCoarseSpace

/-- Coercion from `PointedCoarseSpace` to its underlying carrier type. -/
instance instCoeSort : CoeSort PointedCoarseSpace.{u} (Type u) := ⟨PointedCoarseSpace.carrier⟩

/-- Bundle a type `X` equipped with `[CoarseSpace X]` and a basepoint `ξ : X` as a
`PointedCoarseSpace`. -/
@[expose] def of (X : Type u) [CoarseSpace X] (ξ : X) : PointedCoarseSpace.{u} :=
  ⟨X, ξ⟩

/-- Definitional unfolding of `PointedCoarseSpace.of`. -/
theorem of_def (X : Type u) [CoarseSpace X] (ξ : X) :
    of X ξ = ⟨X, ξ⟩ := rfl

/-- Underlying type of `PointedCoarseSpace.of X ξ` is `X`. -/
@[simp]
theorem coe_of (X : Type u) [CoarseSpace X] (ξ : X) : (of X ξ : Type u) = X := rfl

/-- Distinguished basepoint of `PointedCoarseSpace.of X ξ` is `ξ`. -/
@[simp]
theorem point_of (X : Type u) [CoarseSpace X] (ξ : X) : (of X ξ).point = ξ := rfl

/-- `PointedCoarseSpace` is inhabited by `(PUnit, PUnit.unit)`. -/
instance instInhabited : Inhabited PointedCoarseSpace.{u} :=
  ⟨@of PUnit.{u + 1} ⊥ PUnit.unit⟩

/-- Coarse metrizability predicate on a `PointedCoarseSpace`. -/
@[expose] def IsMetrizable (X : PointedCoarseSpace.{u}) : Prop :=
  CoarseSpace.IsMetrizable X

/-- Definitional unfolding of `PointedCoarseSpace.IsMetrizable`. -/
theorem isMetrizable_def (X : PointedCoarseSpace.{u}) :
    X.IsMetrizable ↔ CoarseSpace.IsMetrizable X := .rfl

/-- Characterization of `PointedCoarseSpace.IsMetrizable` in terms of `CoarseSpace.IsMetrizable`. -/
@[simp, grind =]
theorem isMetrizable_iff (X : PointedCoarseSpace.{u}) :
    X.IsMetrizable ↔ CoarseSpace.IsMetrizable X := .rfl

end PointedCoarseSpace

/-- A **pointed coarse map** `f : (X, ξ) → (Y, η)` between pointed coarse spaces: a map
`toFun : X → Y` that is a coarse map (`CoarseSpace.IsCoarseMap`) and preserves basepoints
(`toFun X.point = Y.point`). -/
@[ext]
structure PointedCoarseMap (X Y : PointedCoarseSpace.{u}) : Type u where
  /-- The underlying function of a pointed coarse map. -/
  toFun : X → Y
  /-- The underlying function is a coarse map (`IsBornologous` and `IsCoarselyProper`). -/
  isCoarseMap' : CoarseSpace.IsCoarseMap toFun
  /-- Basepoint preservation: `toFun X.point = Y.point`. -/
  map_point' : toFun X.point = Y.point

namespace PointedCoarseMap

variable {W X Y Z : PointedCoarseSpace.{u}}

/-- `FunLike` instance coercing a `PointedCoarseMap X Y` to `X → Y`. -/
@[macro_inline]
instance instFunLike : FunLike (PointedCoarseMap X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Underlying function `f.toFun` agrees with coercion `⇑f`. -/
@[simp]
theorem toFun_eq_coe (f : PointedCoarseMap X Y) : f.toFun = ⇑f := rfl

/-- Coercion of `PointedCoarseMap.mk f hc hp` is `f`. -/
@[simp, grind =]
theorem coe_mk (f : X → Y) (hc : CoarseSpace.IsCoarseMap f) (hp : f X.point = Y.point) :
    ⇑(mk f hc hp) = f := rfl

/-- Evaluating `PointedCoarseMap.mk f hc hp` at `x` gives `f x`. -/
theorem mk_apply (f : X → Y) (hc : CoarseSpace.IsCoarseMap f) (hp : f X.point = Y.point)
    (x : X) : (mk f hc hp) x = f x := rfl

/-- Every `PointedCoarseMap` satisfies `CoarseSpace.IsCoarseMap`. -/
theorem isCoarseMap (f : PointedCoarseMap X Y) : CoarseSpace.IsCoarseMap f := f.isCoarseMap'

/-- Every `PointedCoarseMap` is bornologous. -/
theorem isBornologous (f : PointedCoarseMap X Y) : CoarseSpace.IsBornologous f :=
  f.isCoarseMap'.isBornologous

/-- Every `PointedCoarseMap` is coarsely proper. -/
theorem isCoarselyProper (f : PointedCoarseMap X Y) : CoarseSpace.IsCoarselyProper f :=
  f.isCoarseMap'.isCoarselyProper

/-- Every `PointedCoarseMap` preserves the distinguished basepoint. -/
@[simp, grind =]
theorem map_point (f : PointedCoarseMap X Y) : f X.point = Y.point := f.map_point'

/-- Construct a `PointedCoarseMap` from `CoarseSpace.IsCoarseMap` and basepoint preservation. -/
@[expose] def ofIsCoarseMap (f : X → Y) (hc : CoarseSpace.IsCoarseMap f)
    (hp : f X.point = Y.point) : PointedCoarseMap X Y := ⟨f, hc, hp⟩

/-- Definitional unfolding of `PointedCoarseMap.ofIsCoarseMap`. -/
theorem ofIsCoarseMap_def (f : X → Y) (hc : CoarseSpace.IsCoarseMap f)
    (hp : f X.point = Y.point) : ofIsCoarseMap f hc hp = ⟨f, hc, hp⟩ := rfl

/-- Underlying map of `PointedCoarseMap.ofIsCoarseMap f hc hp` is `f`. -/
@[simp, grind =]
theorem coe_ofIsCoarseMap (f : X → Y) (hc : CoarseSpace.IsCoarseMap f)
    (hp : f X.point = Y.point) : ⇑(ofIsCoarseMap f hc hp) = f := rfl

/-- Evaluating `PointedCoarseMap.ofIsCoarseMap f hc hp` at `x` returns `f x`. -/
theorem ofIsCoarseMap_apply (f : X → Y) (hc : CoarseSpace.IsCoarseMap f)
    (hp : f X.point = Y.point) (x : X) : ofIsCoarseMap f hc hp x = f x := rfl

/-- Forget the basepoint condition to view a `PointedCoarseMap X Y` as a bundled `CoarseMap X Y`. -/
@[expose] def toCoarseMap (f : PointedCoarseMap X Y) : CoarseMap X Y :=
  CoarseMap.ofIsCoarseMap f f.isCoarseMap'

/-- Definitional unfolding of `PointedCoarseMap.toCoarseMap`. -/
theorem toCoarseMap_def (f : PointedCoarseMap X Y) :
    f.toCoarseMap = CoarseMap.ofIsCoarseMap f f.isCoarseMap' := rfl

/-- Coercion of `f.toCoarseMap` agrees with `⇑f`. -/
@[simp, grind =]
theorem coe_toCoarseMap (f : PointedCoarseMap X Y) : ⇑f.toCoarseMap = ⇑f := rfl

/-- Pointwise evaluation of `f.toCoarseMap` agrees with `f`. -/
theorem toCoarseMap_apply (f : PointedCoarseMap X Y) (x : X) : f.toCoarseMap x = f x := rfl

variable (X) in
/-- Identity `PointedCoarseMap` on `X`. -/
@[expose] protected def id : PointedCoarseMap X X := ⟨_root_.id, .id, rfl⟩

/-- Definitional unfolding of `PointedCoarseMap.id`. -/
theorem id_def : PointedCoarseMap.id X = ⟨_root_.id, .id, rfl⟩ := rfl

/-- `PointedCoarseMap X X` is inhabited by `PointedCoarseMap.id X`. -/
instance instInhabited : Inhabited (PointedCoarseMap X X) := ⟨PointedCoarseMap.id X⟩

/-- Coercion of `PointedCoarseMap.id X` is `_root_.id`. -/
@[simp, norm_cast]
theorem coe_id : ⇑(PointedCoarseMap.id X) = _root_.id := rfl

/-- Evaluating `PointedCoarseMap.id X` at `x` returns `x`. -/
@[simp, grind =]
theorem id_apply (x : X) : PointedCoarseMap.id X x = x := rfl

/-- Composition of `PointedCoarseMap`s. -/
@[expose] def comp (g : PointedCoarseMap Y Z) (f : PointedCoarseMap X Y) :
    PointedCoarseMap X Z :=
  ⟨g ∘ f, g.isCoarseMap.comp f.isCoarseMap, by rw [Function.comp_apply, f.map_point, g.map_point]⟩

/-- Definitional unfolding of `PointedCoarseMap.comp`. -/
theorem comp_def (g : PointedCoarseMap Y Z) (f : PointedCoarseMap X Y) :
    g.comp f =
      ⟨g ∘ f, g.isCoarseMap.comp f.isCoarseMap,
        by rw [Function.comp_apply, f.map_point, g.map_point]⟩ := rfl

/-- Underlying function of `g.comp f` is `g ∘ f`. -/
@[simp, grind =]
theorem coe_comp (g : PointedCoarseMap Y Z) (f : PointedCoarseMap X Y) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of `g.comp f` is `g (f x)`. -/
@[simp, grind =]
theorem comp_apply (g : PointedCoarseMap Y Z) (f : PointedCoarseMap X Y) (x : X) :
    g.comp f x = g (f x) := rfl

/-- Associativity of `PointedCoarseMap.comp`. -/
@[simp]
theorem comp_assoc (h : PointedCoarseMap Y Z) (g : PointedCoarseMap X Y)
    (f : PointedCoarseMap W X) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `PointedCoarseMap.comp`. -/
@[simp]
theorem comp_id (f : PointedCoarseMap X Y) : f.comp (PointedCoarseMap.id X) = f :=
  DFunLike.ext f _ fun _ ↦ rfl

/-- Left identity law for `PointedCoarseMap.comp`. -/
@[simp]
theorem id_comp (f : PointedCoarseMap X Y) : (PointedCoarseMap.id Y).comp f = f :=
  DFunLike.ext f _ fun _ ↦ rfl

end PointedCoarseMap

namespace PointedCoarseSpace

/-- `CategoryTheory.LargeCategory` instance on `PointedCoarseSpace.{u}` with morphisms
`PointedCoarseMap`. -/
instance instLargeCategory : CategoryTheory.LargeCategory PointedCoarseSpace.{u} where
  Hom X Y := PointedCoarseMap X Y
  id X := PointedCoarseMap.id X
  comp f g := g.comp f
  id_comp f := PointedCoarseMap.id_comp f
  comp_id f := PointedCoarseMap.comp_id f
  assoc f g h := (PointedCoarseMap.comp_assoc h g f).symm

/-- `FunLike` instance on categorical morphisms `X ⟶ Y` in `PointedCoarseSpace`. -/
instance instFunLikeHom (X Y : PointedCoarseSpace.{u}) :
    FunLike (X ⟶ Y) X Y := PointedCoarseMap.instFunLike

section CategorySimp

open CategoryTheory

/-- Coercion of the identity morphism `𝟙 X` in `PointedCoarseSpace` is `_root_.id`. -/
@[simp]
theorem coe_id (X : PointedCoarseSpace.{u}) :
    ⇑(𝟙 X : PointedCoarseMap X X) = _root_.id := rfl

/-- Pointwise evaluation of the identity morphism `𝟙 X` in `PointedCoarseSpace`. -/
@[simp, grind =]
theorem id_apply (X : PointedCoarseSpace.{u}) (x : X) :
    (𝟙 X : PointedCoarseMap X X) x = x := rfl

/-- Underlying function of categorical composition `f ≫ g` in `PointedCoarseSpace`. -/
@[simp]
theorem coe_comp {X Y Z : PointedCoarseSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⇑(f ≫ g : PointedCoarseMap X Z) =
      ⇑(g : PointedCoarseMap Y Z) ∘ ⇑(f : PointedCoarseMap X Y) :=
  rfl

/-- Pointwise evaluation of categorical composition `f ≫ g` in `PointedCoarseSpace`. -/
@[simp, grind =]
theorem comp_apply {X Y Z : PointedCoarseSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g : PointedCoarseMap X Z) x =
      (g : PointedCoarseMap Y Z) ((f : PointedCoarseMap X Y) x) :=
  rfl

end CategorySimp

/-- The `HomRel` of coarse closeness (`CoarseSpace.IsCoarselyClose`) on morphisms in
`PointedCoarseSpace.{u}`. -/
@[expose] def closenessRel : _root_.HomRel PointedCoarseSpace.{u} :=
  fun _ _ (f g : PointedCoarseMap _ _) ↦ CoarseSpace.IsCoarselyClose f g

/-- Definitional unfolding of `PointedCoarseSpace.closenessRel`. -/
theorem closenessRel_def {X Y : PointedCoarseSpace.{u}} (f g : X ⟶ Y) :
    closenessRel f g ↔ CoarseSpace.IsCoarselyClose (f : X → Y) (g : X → Y) := .rfl

/-- Characterization of `PointedCoarseSpace.closenessRel` as coarse closeness of underlying maps. -/
@[simp, grind =]
theorem closenessRel_iff {X Y : PointedCoarseSpace.{u}} (f g : X ⟶ Y) :
    closenessRel f g ↔ CoarseSpace.IsCoarselyClose (f : X → Y) (g : X → Y) := .rfl

/-- Coarse closeness on `PointedCoarseSpace.{u}` is a categorical `Congruence` relation. -/
instance instCongruenceClosenessRel :
    CategoryTheory.Congruence (closenessRel.{u}) where
  equivalence :=
    { refl := fun (f : PointedCoarseMap _ _) ↦ CoarseSpace.IsCoarselyClose.refl f
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }
  comp_left := fun (f : PointedCoarseMap _ _) _ _ h ↦ h.comp_right f
  comp_right := fun (g : PointedCoarseMap _ _) h ↦ h.comp_left g.isBornologous

end PointedCoarseSpace

namespace PointedCoarseMap

/-- Modifying a map `g : Y → X` at `Y.point` to take value `X.point` preserves coarse closeness
to `g` whenever `X.point` and `g Y.point` lie in the same coarse connected component.
Consequently, if `f : PointedCoarseMap X Y` is a coarse equivalence whose underlying space `X` is
coarsely connected (or more generally if `CoarselyConnectedRel X.point (g Y.point)` for a coarse
inverse `g`), then `f` admits a **pointed** coarse inverse `g' : PointedCoarseMap Y X` with
`g'.comp f ≈ id` and `f.comp g' ≈ id`. -/
theorem exists_inverse_of_isCoarseEquiv {X Y : PointedCoarseSpace.{u}} (f : PointedCoarseMap X Y)
    (hf : CoarseSpace.IsCoarseEquiv f)
    (hconn : ∀ g : Y → X, CoarseSpace.IsCoarseEquiv g →
      CoarseSpace.IsCoarselyClose (g ∘ f) id → CoarseSpace.IsCoarselyClose (f ∘ g) id →
      CoarseSpace.CoarselyConnectedRel X.point (g Y.point)) :
    ∃ g' : PointedCoarseMap Y X,
      CoarseSpace.IsCoarselyClose (g'.comp f) (PointedCoarseMap.id X) ∧
      CoarseSpace.IsCoarselyClose (f.comp g') (PointedCoarseMap.id Y) := by
  classical
  -- Step 1: Obtain an unpointed coarse inverse `g : Y → X` and update its value at `Y.point`.
  rcases hf.exists_isCoarseEquiv with ⟨g, hg, hgf, hfg⟩
  let g'fun : Y → X := Function.update g Y.point X.point
  -- Step 2: Updating `g` at a single basepoint preserves `IsCoarselyClose` via `hconn`.
  have hclose : CoarseSpace.IsCoarselyClose g g'fun := by
    rw [CoarseSpace.isCoarselyClose_def]
    have hpt : CoarseSpace.CoarselyConnectedRel (g Y.point) X.point :=
      CoarseSpace.coarselyConnectedRel_symm (hconn g hg hgf hfg)
    refine (CoarseSpace.isControlled_id.union hpt).mono ?_
    rintro _ ⟨y, rfl⟩
    by_cases hy : y = Y.point
    · subst hy
      exact Or.inr (by simp [g'fun])
    · exact Or.inl (by simp [g'fun, hy])
  have hg'coarse : CoarseSpace.IsCoarseMap g'fun := ((hclose.isCoarseEquiv_iff).mp hg).isCoarseMap
  -- Step 3: Package `g'fun` as a `PointedCoarseMap` and compose the closeness bounds.
  refine ⟨⟨g'fun, hg'coarse, by simp [g'fun]⟩, ?_, ?_⟩
  · exact (hclose.symm.comp_right f).trans hgf
  · exact (hclose.symm.comp_left f.isBornologous).trans hfg

/-- Every pointed coarse equivalence `f : PointedCoarseMap X Y` out of a coarsely connected
domain `X` admits a basepoint-preserving coarse inverse `g' : PointedCoarseMap Y X`. -/
theorem exists_inverse_of_isCoarseEquiv_of_isConnected {X Y : PointedCoarseSpace.{u}}
    [CoarseSpace.IsConnected X] (f : PointedCoarseMap X Y) (hf : CoarseSpace.IsCoarseEquiv f) :
    ∃ g' : PointedCoarseMap Y X,
      CoarseSpace.IsCoarselyClose (g'.comp f) (PointedCoarseMap.id X) ∧
      CoarseSpace.IsCoarselyClose (f.comp g') (PointedCoarseMap.id Y) :=
  exists_inverse_of_isCoarseEquiv f hf fun g _ _ _ ↦
    CoarseSpace.IsConnected.isControlled_pair X.point (g Y.point)

end PointedCoarseMap

end PointedCoarseCategory
