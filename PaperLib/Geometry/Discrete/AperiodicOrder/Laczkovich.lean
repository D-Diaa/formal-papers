/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Discrete.AperiodicOrder.EuclideanVanHove

import Mathlib.Combinatorics.Compactness
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import TauCeti.Topology.Frontier

/-!
# Bounded-Distance Equivalence, Asymptotic Density, and Laczkovich's Theorem

This module develops bounded-distance (uniform-spread) equivalence for Delone sets, asymptotic
density along Euclidean van Hove sequences, full-rank point lattices in `EuclideanSpace ℝ (Fin d)`,
the Frettlöh–Smilansky–Solomon discrepancy obstruction, and Laczkovich's theorem characterizing
bounded-distance equivalence to a lattice via bounded boundary-tube discrepancy.

## Main declarations

- Bounded-distance equivalence & translations: `PaperLib.Delone.AreBoundedDistanceEquiv`,
  `PaperLib.Delone.areBoundedDistanceEquiv_def`, `PaperLib.Delone.AreBoundedDistanceEquiv.refl`,
  `PaperLib.Delone.AreBoundedDistanceEquiv.symm`, `PaperLib.Delone.AreBoundedDistanceEquiv.trans`,
  `PaperLib.Delone.equivalence_areBoundedDistanceEquiv`,
  `PaperLib.Delone.AreBoundedDistanceEquiv.of_injective`, `PaperLib.Delone.DeloneSet.vadd`,
  `PaperLib.Delone.instVAddDeloneSet`, `PaperLib.Delone.DeloneSet.vadd_eq_vadd`,
  `PaperLib.Delone.DeloneSet.coe_vadd`, `PaperLib.Delone.DeloneSet.vadd_carrier`,
  `PaperLib.Delone.DeloneSet.mem_vadd`, `PaperLib.Delone.DeloneSet.vadd_packingRadius`,
  `PaperLib.Delone.DeloneSet.vadd_coveringRadius`,
  `PaperLib.Delone.AreBoundedDistanceEquiv.vadd_left`.
- Asymptotic density: `PaperLib.Delone.HasDensity`, `PaperLib.Delone.hasDensity_def`,
  `PaperLib.Delone.HasDensity.unique`, `PaperLib.Delone.HasDensity.nonneg`,
  `PaperLib.Delone.HasDensity.pos`, `PaperLib.Delone.density`,
  `PaperLib.Delone.HasDensity.density_eq`, `PaperLib.Delone.HasDensity.vadd`.
- Point lattices & discrepancy: `PaperLib.Delone.IsPointLattice`,
  `PaperLib.Delone.isPointLattice_def`, `PaperLib.Delone.IsPointLattice.exists_deloneSet`,
  `PaperLib.Delone.IsPointLattice.abs_ncard_inter_sub_le`,
  `PaperLib.Delone.IsPointLattice.hasDensity`,
  `PaperLib.Delone.AreBoundedDistanceEquiv.abs_ncard_inter_sub_le`,
  `PaperLib.Delone.AreBoundedDistanceEquiv.hasDensity`,
  `PaperLib.Delone.not_areBoundedDistanceEquiv_of_tendsto_discrepancy`,
  `PaperLib.Delone.not_areBoundedDistanceEquiv_of_isVanHoveSeq_tendsto_discrepancy`.
- Laczkovich's theorem: `PaperLib.Delone.areBoundedDistanceEquiv_lattice_iff`.
-/

public section

open Bornology Delone Filter MeasureTheory Metric PaperLib.MeasureTheory PaperLib.Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.Delone

private abbrev ESpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

local instance instIsFiniteMeasureOnCompactsEuclideanMultVolume (d : ℕ) :
    IsFiniteMeasureOnCompacts (euclideanMultVolume d) :=
  TauCeti.instIsFiniteMeasureOnCompactsMultiplicative (volume : Measure (ESpace d))

private lemma isBounded_finset_biUnion {α X : Type*} [PseudoMetricSpace X] (s : Finset α)
    {f : α → Set X} (hf : ∀ a ∈ s, IsBounded (f a)) : IsBounded (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
      have heq : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by ext x; simp
      rw [heq]; exact (hf a (Finset.mem_insert_self a s)).union
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma measure_vadd_eq {d : ℕ} (v : ESpace d) (S : Set (ESpace d)) :
    volume (v +ᵥ S) = volume S := by
  have hpre : v +ᵥ S = (fun y ↦ -v + y) ⁻¹' S := by
    ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
  rw [hpre, measure_preimage_add]

/-! ### 1. Bounded-distance equivalence and translations -/

section BoundedDistanceEquiv

/-- Two Delone sets `Λ₁` and `Λ₂` in a metric space `X` are **bounded-distance equivalent** if
there exist a bijection `e : (Λ₁ : Set X) ≃ (Λ₂ : Set X)` and a constant `C : ℝ` such that
`dist (x : X) (e x : X) ≤ C` for every `x : (Λ₁ : Set X)`. -/
@[expose] def AreBoundedDistanceEquiv {X : Type*} [MetricSpace X] (Λ₁ Λ₂ : DeloneSet X) : Prop :=
  ∃ (e : (Λ₁ : Set X) ≃ (Λ₂ : Set X)) (C : ℝ), ∀ x : (Λ₁ : Set X), dist (x : X) (e x : X) ≤ C

/-- Definitional characterization of `PaperLib.Delone.AreBoundedDistanceEquiv`. -/
theorem areBoundedDistanceEquiv_def {X : Type*} [MetricSpace X] (Λ₁ Λ₂ : DeloneSet X) :
    AreBoundedDistanceEquiv Λ₁ Λ₂ ↔
      ∃ (e : (Λ₁ : Set X) ≃ (Λ₂ : Set X)) (C : ℝ),
        ∀ x : (Λ₁ : Set X), dist (x : X) (e x : X) ≤ C := Iff.rfl

/-- Bounded-distance equivalence is reflexive. -/
@[refl]
theorem AreBoundedDistanceEquiv.refl {X : Type*} [MetricSpace X] (Λ : DeloneSet X) :
    AreBoundedDistanceEquiv Λ Λ := ⟨Equiv.refl _, 0, fun _ ↦ by simp⟩

/-- Bounded-distance equivalence is symmetric. -/
@[symm]
theorem AreBoundedDistanceEquiv.symm {X : Type*} [MetricSpace X] {Λ₁ Λ₂ : DeloneSet X}
    (h : AreBoundedDistanceEquiv Λ₁ Λ₂) : AreBoundedDistanceEquiv Λ₂ Λ₁ := by
  obtain ⟨e, C, hC⟩ := h; exact ⟨e.symm, C, fun y ↦ by simpa [dist_comm] using hC (e.symm y)⟩

/-- Bounded-distance equivalence is transitive. -/
@[trans]
theorem AreBoundedDistanceEquiv.trans {X : Type*} [MetricSpace X] {Λ₁ Λ₂ Λ₃ : DeloneSet X}
    (h₁₂ : AreBoundedDistanceEquiv Λ₁ Λ₂) (h₂₃ : AreBoundedDistanceEquiv Λ₂ Λ₃) :
    AreBoundedDistanceEquiv Λ₁ Λ₃ := by
  obtain ⟨e₁, C₁, hC₁⟩ := h₁₂; obtain ⟨e₂, C₂, hC₂⟩ := h₂₃
  exact ⟨e₁.trans e₂, C₁ + C₂, fun x ↦
    (dist_triangle (x : X) (e₁ x : X) (e₂ (e₁ x) : X)).trans (add_le_add (hC₁ x) (hC₂ (e₁ x)))⟩

/-- Bounded-distance equivalence is an equivalence relation on `Delone.DeloneSet X`. -/
theorem equivalence_areBoundedDistanceEquiv {X : Type*} [MetricSpace X] :
    Equivalence (AreBoundedDistanceEquiv (X := X)) where
  refl := AreBoundedDistanceEquiv.refl
  symm := AreBoundedDistanceEquiv.symm
  trans := AreBoundedDistanceEquiv.trans

/-- Two Delone sets admitting bounded-displacement injections in both directions are
bounded-distance equivalent (via the relation-preserving Schröder–Bernstein theorem). -/
theorem AreBoundedDistanceEquiv.of_injective {X : Type*} [MetricSpace X] {Λ₁ Λ₂ : DeloneSet X}
    {f : ↥(Λ₁ : Set X) → ↥(Λ₂ : Set X)} {g : ↥(Λ₂ : Set X) → ↥(Λ₁ : Set X)}
    (hf : Function.Injective f) (hg : Function.Injective g) {C₁ C₂ : ℝ}
    (hfC : ∀ x : ↥(Λ₁ : Set X), dist (x : X) (f x : X) ≤ C₁)
    (hgC : ∀ y : ↥(Λ₂ : Set X), dist (y : X) (g y : X) ≤ C₂) :
    AreBoundedDistanceEquiv Λ₁ Λ₂ := by
  obtain ⟨h, hh_bij, hh_rel⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg
    (fun (x : ↥(Λ₁ : Set X)) (y : ↥(Λ₂ : Set X)) ↦ dist (x : X) (y : X) ≤ max C₁ C₂)
    (fun x ↦ (hfC x).trans (le_max_left C₁ C₂))
    (fun y ↦ by rw [dist_comm]; exact (hgC y).trans (le_max_right C₁ C₂))
  exact ⟨Equiv.ofBijective h hh_bij, max C₁ C₂, hh_rel⟩

/-- Translation `x +ᵥ Λ` of a Delone set `Λ` in a normed additive group `E`. -/
@[expose] noncomputable def DeloneSet.vadd {E : Type*} [NormedAddCommGroup E] (x : E)
    (Λ : DeloneSet E) : DeloneSet E :=
  Λ.mapIsometry (IsometryEquiv.vaddConst x)

/-- `VAdd` action of a normed additive group `E` on `Delone.DeloneSet E` by translation. -/
noncomputable scoped instance instVAddDeloneSet {E : Type*} [NormedAddCommGroup E] :
    VAdd E (DeloneSet E) where vadd := DeloneSet.vadd

/-- Unfolding `PaperLib.Delone.DeloneSet.vadd` as `+ᵥ`. -/
@[simp] theorem DeloneSet.vadd_eq_vadd {E : Type*} [NormedAddCommGroup E] (x : E)
    (Λ : DeloneSet E) : DeloneSet.vadd x Λ = x +ᵥ Λ := rfl

/-- Coercion to `Set E` commutes with translation of a Delone set. -/
@[simp] theorem DeloneSet.coe_vadd {E : Type*} [NormedAddCommGroup E] (x : E) (Λ : DeloneSet E) :
    ((x +ᵥ Λ : DeloneSet E) : Set E) = x +ᵥ (Λ : Set E) := by
  ext y; change y ∈ IsometryEquiv.vaddConst x '' Λ.carrier ↔ y ∈ x +ᵥ (Λ : Set E)
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  refine ⟨?_, fun hy ↦ ⟨-x + y, hy, by simp⟩⟩
  rintro ⟨z, hz, rfl⟩; simpa [IsometryEquiv.vaddConst_apply] using hz

/-- The carrier of `x +ᵥ Λ` is `x +ᵥ Λ.carrier`. -/
@[simp] theorem DeloneSet.vadd_carrier {E : Type*} [NormedAddCommGroup E] (x : E)
    (Λ : DeloneSet E) : (x +ᵥ Λ).carrier = x +ᵥ Λ.carrier := DeloneSet.coe_vadd x Λ

/-- Membership characterization for translated Delone sets. -/
@[simp] theorem DeloneSet.mem_vadd {E : Type*} [NormedAddCommGroup E] {x y : E}
    {Λ : DeloneSet E} : y ∈ x +ᵥ Λ ↔ -x +ᵥ y ∈ Λ := by
  change y ∈ ((x +ᵥ Λ : DeloneSet E) : Set E) ↔ -x +ᵥ y ∈ (Λ : Set E)
  rw [DeloneSet.coe_vadd, Set.mem_vadd_set_iff_neg_vadd_mem]

/-- Translating a Delone set preserves its packing radius. -/
@[simp] theorem DeloneSet.vadd_packingRadius {E : Type*} [NormedAddCommGroup E] (x : E)
    (Λ : DeloneSet E) : (x +ᵥ Λ).packingRadius = Λ.packingRadius := rfl

/-- Translating a Delone set preserves its covering radius. -/
@[simp] theorem DeloneSet.vadd_coveringRadius {E : Type*} [NormedAddCommGroup E] (x : E)
    (Λ : DeloneSet E) : (x +ᵥ Λ).coveringRadius = Λ.coveringRadius := rfl

/-- Translating a Delone set in a normed additive group produces a bounded-distance equivalent
Delone set. -/
theorem AreBoundedDistanceEquiv.vadd_left {E : Type*} [NormedAddCommGroup E]
    (x : E) (Λ : DeloneSet E) : AreBoundedDistanceEquiv (x +ᵥ Λ) Λ := by
  let e : ↥((x +ᵥ Λ : DeloneSet E) : Set E) ≃ ↥(Λ : Set E) :=
    { toFun := fun y ↦ ⟨-x + y.1, by
        have hy : y.1 ∈ x +ᵥ (Λ : Set E) := by rw [← DeloneSet.coe_vadd x Λ]; exact y.2
        rwa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hy⟩
      invFun := fun z ↦ ⟨x + z.1, by rw [DeloneSet.coe_vadd]; exact Set.vadd_mem_vadd_set z.2⟩
      left_inv := fun y ↦ Subtype.ext (add_neg_cancel_left x y.1)
      right_inv := fun z ↦ Subtype.ext (neg_add_cancel_left x z.1) }
  refine ⟨e, ‖x‖, fun y ↦ ?_⟩
  rw [dist_eq_norm, show y.1 - (e y).1 = x by change y.1 - (-x + y.1) = x; abel_nf]

end BoundedDistanceEquiv

/-! ### 2. Cube geometry and asymptotic density along van Hove sequences -/

section CubesAndDensity

private def coordBox {d : ℕ} (I : Fin d → Set ℝ) : Set (ESpace d) := {x | ∀ i : Fin d, x i ∈ I i}

private lemma coordBox_eq_iInter {d : ℕ} (I : Fin d → Set ℝ) :
    coordBox I = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' I i := by ext x; simp [coordBox]

private lemma isClosed_coordBox {d : ℕ} {I : Fin d → Set ℝ} (hI : ∀ i, IsClosed (I i)) :
    IsClosed (coordBox I) := by
  rw [coordBox_eq_iInter]
  exact isClosed_iInter fun i ↦ (hI i).preimage (EuclideanSpace.proj i).continuous

private lemma isOpen_coordBox {d : ℕ} {I : Fin d → Set ℝ} (hI : ∀ i, IsOpen (I i)) :
    IsOpen (coordBox I) := by
  rw [coordBox_eq_iInter]
  exact isOpen_iInter_of_finite fun i ↦ (hI i).preimage (EuclideanSpace.proj i).continuous

private lemma measurableSet_coordBox {d : ℕ} {I : Fin d → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    MeasurableSet (coordBox I) := by
  rw [coordBox_eq_iInter]
  exact MeasurableSet.iInter fun i ↦ (hI i).preimage (EuclideanSpace.proj i).continuous.measurable

private lemma volumeReal_coordBox {d : ℕ} {I : Fin d → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    volume.real (coordBox I) = ∏ i : Fin d, volume.real (I i) := by
  have heq : coordBox I = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi Set.univ I := by
    ext x; simp [coordBox]
  rw [Measure.real_def, heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi hI).nullMeasurableSet, volume_pi_pi, ENNReal.toReal_prod]; rfl

private def closedBoxCube (d : ℕ) (L : ℝ) : Set (ESpace d) := coordBox (fun _ ↦ Set.Icc (0 : ℝ) L)

private lemma isClosed_closedBoxCube (d : ℕ) (L : ℝ) : IsClosed (closedBoxCube d L) :=
  isClosed_coordBox fun _ ↦ isClosed_Icc

private lemma isCompact_closedBoxCube (d : ℕ) (L : ℝ) : IsCompact (closedBoxCube d L) := by
  refine isCompact_of_isClosed_isBounded (isClosed_closedBoxCube d L) ?_
  rw [isBounded_iff_forall_norm_le]; refine ⟨Real.sqrt d * max L 0, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hterm : ∀ i : Fin d, ‖x i‖ ^ 2 ≤ (max L 0) ^ 2 := fun i ↦ by
    rw [Real.norm_of_nonneg (hx i).1]
    exact pow_le_pow_left₀ (hx i).1 ((hx i).2.trans (le_max_left L 0)) 2
  have hsq : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * (max L 0) ^ 2 := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (le_max_right L 0)])

private lemma volumeReal_closedBoxCube {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    volume.real (closedBoxCube d L) = L ^ d := by
  rw [closedBoxCube, volumeReal_coordBox (fun _ ↦ measurableSet_Icc)]
  simp [Real.volume_real_Icc, max_eq_left hL]

private lemma abs_coord_sub_le_dist {d : ℕ} (x y : ESpace d) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  have hsq : |x i - y i| ^ 2 ≤ ∑ j : Fin d, dist (x j) (y j) ^ 2 := by
    rw [sq_abs]; simpa [Real.dist_eq, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin d ↦ (x j - y j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc |x i - y i| = Real.sqrt (|x i - y i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (∑ j : Fin d, dist (x j) (y j) ^ 2) := Real.sqrt_le_sqrt hsq

private lemma frontier_subset_slab_faces {d : ℕ} {L : ℝ} {S : Set (ESpace d)}
    (hS_cl : closure S ⊆ closedBoxCube d L)
    (hS_open : coordBox (fun _ ↦ Set.Ioo (0 : ℝ) L) ⊆ S) :
    frontier S ⊆ ⋃ i₀ : Fin d, {y ∈ closedBoxCube d L | y i₀ = 0 ∨ y i₀ = L} := by
  intro y hy; have hy_mem : y ∈ closedBoxCube d L := hS_cl hy.1
  have hy_not_open : y ∉ coordBox (fun _ ↦ Set.Ioo (0 : ℝ) L) := fun hyo ↦
    hy.2 (mem_interior.mpr ⟨_, hS_open, isOpen_coordBox fun _ ↦ isOpen_Ioo, hyo⟩)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, ¬ (0 < y i₀ ∧ y i₀ < L) := by
    by_contra hall; push Not at hall; exact hy_not_open hall
  refine mem_iUnion.mpr ⟨i₀, hy_mem, ?_⟩
  rcases (hy_mem i₀).1.eq_or_lt with h0 | h0pos
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm (hy_mem i₀).2 (by by_contra hlt; exact hi₀ ⟨h0pos, not_le.mp hlt⟩))

private def faceSlab (d : ℕ) (L ε a b : ℝ) (i₀ : Fin d) : Set (ESpace d) :=
  coordBox (fun i ↦ if i = i₀ then Set.Icc a b else Set.Icc (-ε) (L + ε))

private lemma volumeReal_faceSlab {d : ℕ} {L ε a b : ℝ}
    (hab : a ≤ b) (hL2 : 0 ≤ L + 2 * ε) (i₀ : Fin d) :
    volume.real (faceSlab d L ε a b i₀) = (b - a) * (L + 2 * ε) ^ (d - 1) := by
  rw [faceSlab, volumeReal_coordBox (fun i ↦ by split_ifs <;> exact measurableSet_Icc),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte, Real.volume_real_Icc, sub_nonneg.mpr hab, max_eq_left]
  have hcongr : ∀ i ∈ Finset.univ.erase i₀,
      volume.real (if i = i₀ then Set.Icc a b else Set.Icc (-ε) (L + ε)) = L + 2 * ε :=
    fun i hi ↦ by
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp only [hne, ↓reduceIte, Real.volume_real_Icc]
      rw [show L + ε - -ε = L + 2 * ε by ring, max_eq_left hL2]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]

private lemma volumeReal_boundaryTube_slab_le {d : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {S : Set (ESpace d)} (hS_cl : closure S ⊆ closedBoxCube d L)
    (hS_open : coordBox (fun _ ↦ Set.Ioo (0 : ℝ) L) ⊆ S) :
    volume.real (boundaryTube ε S) ≤ 4 * (d : ℝ) * ε * (L + 2 * ε) ^ (d - 1) := by
  let U := ⋃ i₀ : Fin d, (faceSlab d L ε (-ε) ε i₀ ∪ faceSlab d L ε (L - ε) (L + ε) i₀)
  have hsub : boundaryTube ε S ⊆ U := by
    intro x hx
    obtain ⟨y, hy_fr, hxy⟩ := (mem_boundaryTube_iff_exists_dist_le hε.le).mp hx
    obtain ⟨i₀, hy_mem, hy_face⟩ := mem_iUnion.mp (frontier_subset_slab_faces hS_cl hS_open hy_fr)
    refine mem_iUnion.mpr ⟨i₀, ?_⟩
    have hbox : ∀ i : Fin d, x i ∈ Set.Icc (-ε) (L + ε) := fun i ↦ by
      have hc := abs_le.mp ((abs_coord_sub_le_dist x y i).trans hxy)
      exact ⟨by linarith [(hy_mem i).1, hc.1], by linarith [(hy_mem i).2, hc.2]⟩
    have hc0 := abs_le.mp ((abs_coord_sub_le_dist x y i₀).trans hxy)
    rcases hy_face with hy0 | hyL
    · left; intro i; dsimp only; split_ifs with hi
      · subst hi; exact ⟨by linarith, by linarith⟩
      · exact hbox i
    · right; intro i; dsimp only; split_ifs with hi
      · subst hi; exact ⟨by linarith, by linarith⟩
      · exact hbox i
  have hslab_fin : ∀ i₀ : Fin d, ∀ a b : ℝ, a < b → volume (faceSlab d L ε a b i₀) ≠ ⊤ := by
    intro i₀ a b hab htop
    have h1 := volumeReal_faceSlab (d := d) (L := L) (ε := ε) hab.le (by linarith) i₀
    rw [Measure.real_def, htop, ENNReal.toReal_top] at h1
    linarith [mul_pos (sub_pos.mpr hab) (pow_pos (by linarith : 0 < L + 2 * ε) (d - 1))]
  have hfin_union : volume U ≠ ⊤ := (lt_of_le_of_lt (measure_iUnion_fintype_le volume _)
    (ENNReal.sum_lt_top.mpr fun i₀ _ ↦ measure_union_lt_top
      (hslab_fin i₀ (-ε) ε (by linarith)).lt_top
      (hslab_fin i₀ (L - ε) (L + ε) (by linarith)).lt_top)).ne
  calc volume.real (boundaryTube ε S)
      ≤ volume.real U := measureReal_mono hsub hfin_union
    _ ≤ ∑ i₀ : Fin d,
          volume.real (faceSlab d L ε (-ε) ε i₀ ∪ faceSlab d L ε (L - ε) (L + ε) i₀) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ i₀ : Fin d, (volume.real (faceSlab d L ε (-ε) ε i₀) +
          volume.real (faceSlab d L ε (L - ε) (L + ε) i₀)) :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_union_le _ _
    _ = ∑ _ : Fin d, (4 * ε * (L + 2 * ε) ^ (d - 1)) := Finset.sum_congr rfl fun i₀ _ ↦ by
        rw [volumeReal_faceSlab (by linarith) (by linarith) i₀,
          volumeReal_faceSlab (by linarith) (by linarith) i₀]; ring
    _ = 4 * (d : ℝ) * ε * (L + 2 * ε) ^ (d - 1) := by simp [mul_left_comm, mul_comm]

private def stdCube (d n : ℕ) : Set (ESpace d) := closedBoxCube d ((n : ℝ) + 1)

private lemma isVanHoveSeq_stdCube (d : ℕ) : IsVanHoveSeq (euclideanMultVolume d) (stdCube d) := by
  refine isVanHoveSeq_euclidean_of_boundaryTube (fun n ↦ isCompact_closedBoxCube d ((n : ℝ) + 1))
    (fun n ↦ (ENNReal.toReal_pos_iff.mp (by
      rw [stdCube, volumeReal_closedBoxCube (by positivity)]; positivity :
      0 < volume.real (stdCube d n))).1) fun ε hε ↦ ?_
  have h_upper : ∀ n : ℕ, volume.real (boundaryTube ε (stdCube d n)) / volume.real (stdCube d n) ≤
      (4 * (d : ℝ) * ε / ((n : ℝ) + 1)) * (1 + 2 * ε / ((n : ℝ) + 1)) ^ (d - 1) := by
    intro n; have hL : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [stdCube, volumeReal_closedBoxCube hL.le]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [closedBoxCube, coordBox]
    · have hopen : coordBox (d := d) (fun _ ↦ Set.Ioo (0 : ℝ) ((n : ℝ) + 1)) ⊆
          closedBoxCube d ((n : ℝ) + 1) := fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩
      have hbd := volumeReal_boundaryTube_slab_le (d := d) hL hε
        (by rw [(isClosed_closedBoxCube d ((n : ℝ) + 1)).closure_eq]) hopen
      have hpow : ((n : ℝ) + 1) ^ d = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
      have hfac : ((n : ℝ) + 1 + 2 * ε) ^ (d - 1) =
          ((n : ℝ) + 1) ^ (d - 1) * (1 + 2 * ε / ((n : ℝ) + 1)) ^ (d - 1) := by
        rw [← mul_pow]; congr 1; field_simp [hL.ne']
      calc volume.real (boundaryTube ε (closedBoxCube d ((n : ℝ) + 1))) / ((n : ℝ) + 1) ^ d
          ≤ (4 * (d : ℝ) * ε * ((n : ℝ) + 1 + 2 * ε) ^ (d - 1)) /
              (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (d - 1)) := by
            rw [← hpow]; exact div_le_div_of_nonneg_right hbd (pow_nonneg hL.le d)
        _ = (4 * (d : ℝ) * ε / ((n : ℝ) + 1)) * (1 + 2 * ε / ((n : ℝ) + 1)) ^ (d - 1) := by
            rw [hfac]; field_simp [hL.ne']
  have hlim1 : Tendsto (fun n : ℕ ↦ 4 * (d : ℝ) * ε / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim2 : Tendsto (fun n : ℕ ↦ (1 + 2 * ε / ((n : ℝ) + 1)) ^ (d - 1)) atTop
      (nhds ((1 + 0) ^ (d - 1))) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).pow (d - 1))
  refine squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) h_upper ?_
  simpa using hlim1.mul hlim2

/-- A Delone set `Λ` in `EuclideanSpace ℝ (Fin d)` has **asymptotic density** `ρ : ℝ` if for
every Euclidean van Hove sequence `A : ℕ → Set (EuclideanSpace ℝ (Fin d))`, the point-count ratios
`((A n ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) / volume.real (A n)` converge to `ρ`. -/
@[expose] def HasDensity {d : ℕ} (Λ : DeloneSet (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) : Prop :=
  ∀ A : ℕ → Set (EuclideanSpace ℝ (Fin d)), IsVanHoveSeq (euclideanMultVolume d) A →
    Tendsto (fun n ↦ (((A n ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) / volume.real (A n)))
      atTop (nhds ρ)

/-- Definitional characterization of `PaperLib.Delone.HasDensity`. -/
theorem hasDensity_def {d : ℕ} (Λ : DeloneSet (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    HasDensity Λ ρ ↔ ∀ A : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      IsVanHoveSeq (euclideanMultVolume d) A →
        Tendsto
          (fun n ↦ (((A n ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) / volume.real (A n)))
          atTop (nhds ρ) := Iff.rfl

/-- Asymptotic density along Euclidean van Hove sequences is unique. -/
theorem HasDensity.unique {d : ℕ} {Λ : DeloneSet (EuclideanSpace ℝ (Fin d))} {ρ₁ ρ₂ : ℝ}
    (h₁ : HasDensity Λ ρ₁) (h₂ : HasDensity Λ ρ₂) : ρ₁ = ρ₂ :=
  tendsto_nhds_unique (h₁ (stdCube d) (isVanHoveSeq_stdCube d))
    (h₂ (stdCube d) (isVanHoveSeq_stdCube d))

/-- Any asymptotic density of a Delone set is nonnegative. -/
theorem HasDensity.nonneg {d : ℕ} {Λ : DeloneSet (EuclideanSpace ℝ (Fin d))} {ρ : ℝ}
    (h : HasDensity Λ ρ) : 0 ≤ ρ :=
  ge_of_tendsto' (h (stdCube d) (isVanHoveSeq_stdCube d)) fun _ ↦
    div_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg

/-- Every asymptotic density of a Delone set in `EuclideanSpace ℝ (Fin d)` is strictly positive. -/
theorem HasDensity.pos {d : ℕ} {Λ : DeloneSet (EuclideanSpace ℝ (Fin d))} {ρ : ℝ}
    (h : HasDensity Λ ρ) : 0 < ρ := by
  let R : ℝ := Λ.coveringRadius; have hR : 0 < R := Λ.coveringRadius_pos
  let c₀ : ℝ := (1 / (3 : ℝ)) ^ d / R ^ d; have hc₀ : 0 < c₀ := by positivity
  have hvh := isVanHoveSeq_stdCube d
  have h_lower : ∀ n : ℕ,
      c₀ * (1 - volume.real (boundaryTube R (stdCube d n)) / volume.real (stdCube d n)) ≤
        (((stdCube d n ∩ (Λ : Set (ESpace d))).ncard : ℝ) / volume.real (stdCube d n)) := by
    intro n; have hvol_pos : 0 < volume.real (stdCube d n) := by
      rw [stdCube, volumeReal_closedBoxCube (by positivity)]; positivity
    have hcov := DeloneSet.le_ncard_inter Λ (isCompact_closedBoxCube d ((n : ℝ) + 1)).isBounded
      (isClosed_closedBoxCube d ((n : ℝ) + 1)).measurableSet
    calc c₀ * (1 - volume.real (boundaryTube R (stdCube d n)) / volume.real (stdCube d n))
        = (c₀ * (volume.real (stdCube d n) - volume.real (boundaryTube R (stdCube d n)))) /
            volume.real (stdCube d n) := by field_simp [hvol_pos.ne']
      _ ≤ (((stdCube d n ∩ (Λ : Set (ESpace d))).ncard : ℝ) /
            volume.real (stdCube d n)) := div_le_div_of_nonneg_right hcov hvol_pos.le
  have hlim_l : Tendsto (fun n : ℕ ↦
      c₀ * (1 - volume.real (boundaryTube R (stdCube d n)) / volume.real (stdCube d n)))
      atTop (nhds (c₀ * (1 - 0))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (PaperLib.MeasureTheory.IsVanHoveSeq.tendsto_boundaryTube_div hvh hR))
  exact hc₀.trans_le
    (le_of_tendsto_of_tendsto' (by simpa using hlim_l) (h (stdCube d) hvh) h_lower)

/-- The asymptotic density of a Delone set `Λ` in `EuclideanSpace ℝ (Fin d)` (taking value `0` if
`Λ` does not admit an asymptotic density). -/
@[expose] noncomputable def density {d : ℕ} (Λ : DeloneSet (EuclideanSpace ℝ (Fin d))) : ℝ := by
  classical exact if h : ∃ ρ : ℝ, HasDensity Λ ρ then Classical.choose h else 0

/-- If `Λ` has asymptotic density `ρ`, then `PaperLib.Delone.density Λ = ρ`. -/
theorem HasDensity.density_eq {d : ℕ} {Λ : DeloneSet (EuclideanSpace ℝ (Fin d))} {ρ : ℝ}
    (h : HasDensity Λ ρ) : density Λ = ρ := by
  classical
  have hex : ∃ ρ' : ℝ, HasDensity Λ ρ' := ⟨ρ, h⟩
  simp only [density, hex, ↓reduceDIte]; exact (Classical.choose_spec hex).unique h

/-- Translating a Delone set in `EuclideanSpace ℝ (Fin d)` preserves its asymptotic density. -/
theorem HasDensity.vadd {d : ℕ} {Λ : DeloneSet (EuclideanSpace ℝ (Fin d))} {ρ : ℝ}
    (h : HasDensity Λ ρ) (x : EuclideanSpace ℝ (Fin d)) : HasDensity (x +ᵥ Λ) ρ := by
  intro A hA; let B : ℕ → Set (ESpace d) := fun n ↦ -x +ᵥ A n
  have hB_vol : ∀ n, volume.real (B n) = volume.real (A n) := fun n ↦ by
    rw [Measure.real_def, Measure.real_def]; dsimp only [B]; rw [measure_vadd_eq]
  have hB : IsVanHoveSeq (euclideanMultVolume d) B := by
    refine isVanHoveSeq_euclidean_of_boundaryTube
      (fun n ↦ by
        have himg : B n = (fun y : ESpace d ↦ -x + y) '' A n := by
          ext y; simp [B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
        rw [himg]; exact (hA.isCompact n).image (continuous_const.add continuous_id))
      (fun n ↦ by change 0 < volume (-x +ᵥ A n); rw [measure_vadd_eq]; exact hA.measure_pos n)
      fun ε hε ↦ (PaperLib.MeasureTheory.IsVanHoveSeq.tendsto_boundaryTube_div hA hε).congr
        fun n ↦ ?_
    have htv : volume.real (-x +ᵥ boundaryTube ε (A n)) = volume.real (boundaryTube ε (A n)) := by
      rw [Measure.real_def, Measure.real_def, measure_vadd_eq]
    dsimp only [B]; rw [boundaryTube_vadd, hB_vol n, htv]
  refine (h B hB).congr fun n ↦ ?_
  have hinter : A n ∩ ((x +ᵥ Λ : DeloneSet (ESpace d)) : Set _) =
      (fun z ↦ x + z) '' (B n ∩ (Λ : Set (ESpace d))) := by
    rw [DeloneSet.coe_vadd]; ext y
    simp only [B, mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_image]
    refine ⟨fun ⟨hyA, hyΛ⟩ ↦ ⟨-x + y, ⟨by simpa using hyA, hyΛ⟩, by simp⟩, ?_⟩
    rintro ⟨z, ⟨hzA, hzΛ⟩, rfl⟩; exact ⟨by simpa using hzA, by simpa using hzΛ⟩
  rw [hinter, Set.ncard_image_of_injective _ (add_right_injective x), hB_vol n]

end CubesAndDensity

/-! ### 3. Full-rank point lattices in Euclidean space -/

section PointLattice

/-- A subset `L` of `EuclideanSpace ℝ (Fin d)` is a **full-rank point lattice** if it is the
`ℤ`-span of an `ℝ`-basis of `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsPointLattice {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
    L = (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional characterization of `PaperLib.Delone.IsPointLattice`. -/
theorem isPointLattice_def {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin d))) :
    IsPointLattice L ↔ ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      L = (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin d))) := Iff.rfl

private noncomputable def latPt {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) (z : Fin d → ℤ) :
    ESpace d := b.equivFun.symm (fun i ↦ (z i : ℝ))

private lemma latPt_injective {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) :
    Function.Injective (latPt b) := by
  intro z₁ z₂ h
  have h1 := congr_arg b.equivFun h; simp only [latPt, LinearEquiv.apply_symm_apply] at h1
  ext i; exact Int.cast_injective (congr_fun h1 i)

private lemma latPt_add {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) (z₁ z₂ : Fin d → ℤ) :
    latPt b (z₁ + z₂) = latPt b z₁ + latPt b z₂ := by
  dsimp only [latPt]; rw [← map_add]; congr 1; ext i; simp

private lemma latPt_sub {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) (z₁ z₂ : Fin d → ℤ) :
    latPt b (z₁ - z₂) = latPt b z₁ - latPt b z₂ := by
  dsimp only [latPt]; rw [← map_sub]; congr 1; ext i; simp

private lemma latPt_mem_span {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) (z : Fin d → ℤ) :
    latPt b z ∈ Submodule.span ℤ (Set.range b) := by
  dsimp only [latPt]; rw [Module.Basis.equivFun_symm_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Int.cast_smul_eq_zsmul]; exact Submodule.smul_mem _ (z i) (Submodule.subset_span ⟨i, rfl⟩)

private lemma range_latPt_eq_span {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) :
    Set.range (latPt b) = (Submodule.span ℤ (Set.range b) : Set (ESpace d)) := by
  refine Subset.antisymm (Set.range_subset_iff.mpr (latPt_mem_span b)) fun x hx ↦ ?_
  change x ∈ Submodule.span ℤ (Set.range b) at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy; refine ⟨Pi.single i 1, ?_⟩
      dsimp only [latPt]; rw [Module.Basis.equivFun_symm_apply]; simp [Pi.single_apply]
  | zero => exact ⟨0, by simp [latPt]⟩
  | add _ _ _ _ ihx ihy =>
      obtain ⟨z₁, rfl⟩ := ihx; obtain ⟨z₂, rfl⟩ := ihy; exact ⟨z₁ + z₂, latPt_add b z₁ z₂⟩
  | smul k _ _ ihx =>
      obtain ⟨z, rfl⟩ := ihx; refine ⟨fun i ↦ k * z i, ?_⟩
      dsimp only [latPt]
      rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul]

private noncomputable def fundPar {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) :
    Set (ESpace d) := b.equivFun.symm '' Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)

private lemma isBounded_fundPar {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) :
    IsBounded (fundPar b) := by
  have hbox : IsBounded (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun f hf ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
    have hi := hf i (Set.mem_univ i); rw [Real.norm_of_nonneg hi.1]; exact hi.2.le
  exact (b.equivFun.symm.toContinuousLinearMap.lipschitzWith).isBounded_image hbox

private lemma measurableSet_fundPar {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) :
    MeasurableSet (fundPar b) := by
  have himg : fundPar b = b.equivFun ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
    ext x; refine ⟨?_, fun hx ↦ ⟨b.equivFun x, hx, b.equivFun.symm_apply_apply x⟩⟩
    rintro ⟨c, hc, rfl⟩
    change b.equivFun (b.equivFun.symm c) ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)
    rwa [LinearEquiv.apply_symm_apply]
  rw [himg]; exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    b.equivFun.toContinuousLinearMap.continuous.measurable

private lemma volumeReal_fundPar_pos {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) :
    0 < volume.real (fundPar b) := by
  let openBox : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)
  have hpre_open : IsOpen (b.equivFun ⁻¹' openBox) :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      b.equivFun.toContinuousLinearMap.continuous
  have hpre_ne : (b.equivFun ⁻¹' openBox).Nonempty := ⟨b.equivFun.symm (fun _ ↦ 1 / 2), by
    change b.equivFun (b.equivFun.symm _) ∈ openBox
    rw [LinearEquiv.apply_symm_apply]; exact fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hsub : b.equivFun ⁻¹' openBox ⊆ fundPar b := fun x hx ↦
    ⟨b.equivFun x, fun i _ ↦ ⟨(hx i (Set.mem_univ i)).1.le, (hx i (Set.mem_univ i)).2⟩,
      b.equivFun.symm_apply_apply x⟩
  exact ENNReal.toReal_pos
    ((hpre_open.measure_pos volume hpre_ne).trans_le (measure_mono hsub)).ne'
    (isBounded_fundPar b).measure_lt_top.ne

private noncomputable def latFloor {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) (x : ESpace d) :
    Fin d → ℤ := fun i ↦ ⌊b.equivFun x i⌋

private lemma mem_latTile_latFloor {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) (x : ESpace d) :
    x ∈ latPt b (latFloor b x) +ᵥ fundPar b := by
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  refine ⟨fun i ↦ b.equivFun x i - (latFloor b x i : ℝ), fun i _ ↦
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩, ?_⟩
  dsimp only [latPt]
  change b.equivFun.symm (b.equivFun x - fun i ↦ (latFloor b x i : ℝ)) =
    x - b.equivFun.symm (fun i ↦ (latFloor b x i : ℝ))
  rw [map_sub, b.equivFun.symm_apply_apply]

private lemma latTile_pairwiseDisjoint {d : ℕ} (b : Module.Basis (Fin d) ℝ (ESpace d)) :
    Pairwise fun z₁ z₂ : Fin d → ℤ ↦
      Disjoint (latPt b z₁ +ᵥ fundPar b) (latPt b z₂ +ᵥ fundPar b) := by
  intro z₁ z₂ hne; rw [disjoint_left]; intro x hx₁ hx₂
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hx₁ hx₂
  obtain ⟨c₁, hc₁, hceq₁⟩ := hx₁; obtain ⟨c₂, hc₂, hceq₂⟩ := hx₂
  have hcoord : ∀ {z : Fin d → ℤ} {c : Fin d → ℝ},
      b.equivFun.symm c = x - latPt b z → b.equivFun x - (fun i ↦ (z i : ℝ)) = c := by
    intro z c hceq; have := congr_arg b.equivFun hceq
    rw [map_sub, LinearEquiv.apply_symm_apply] at this
    have hlat : b.equivFun (latPt b z) = fun i ↦ (z i : ℝ) := LinearEquiv.apply_symm_apply _ _
    rw [hlat] at this; exact this.symm
  have h1 := hcoord hceq₁; have h2 := hcoord hceq₂
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico] at hc₁ hc₂
  apply hne; ext i
  have heq₁ : b.equivFun x i - (z₁ i : ℝ) = c₁ i := congr_fun h1 i
  have heq₂ : b.equivFun x i - (z₂ i : ℝ) = c₂ i := congr_fun h2 i
  have hz1 : z₁ i < z₂ i + 1 := by
    exact_mod_cast (by linarith [(hc₁ i).1, (hc₂ i).2] : (z₁ i : ℝ) < (z₂ i : ℝ) + 1)
  have hz2 : z₂ i < z₁ i + 1 := by
    exact_mod_cast (by linarith [(hc₂ i).1, (hc₁ i).2] : (z₂ i : ℝ) < (z₁ i : ℝ) + 1)
  omega

private lemma ncard_boundaryTube_inter_le {d : ℕ} (Λ : DeloneSet (ESpace d)) {R : ℝ} (hR : 0 ≤ R)
    {E : Set (ESpace d)} (hE : IsBounded E) :
    ((boundaryTube R E ∩ (Λ : Set (ESpace d))).ncard : ℝ) ≤
      ((2 * Real.sqrt d + 1) ^ d / (Λ.packingRadius : ℝ) ^ d *
        ((max 1 R) ^ d + (max 1 (R + Λ.packingRadius)) ^ d)) *
        volume.real (boundaryTube 1 E) := by
  let r : ℝ := Λ.packingRadius; have hr : 0 < r := Λ.packingRadius_pos
  have hv1 := measureReal_boundaryTube_le_max_one_pow R hE
  have hv2 : volume.real (boundaryTube r (boundaryTube R E)) ≤
      (max 1 (R + r)) ^ d * volume.real (boundaryTube 1 E) :=
    (measureReal_mono (boundaryTube_boundaryTube_subset hr.le hR E)
      (measure_boundaryTube_ne_top hE)).trans
      (measureReal_boundaryTube_le_max_one_pow (R + r) hE)
  calc ((boundaryTube R E ∩ (Λ : Set _)).ncard : ℝ)
      ≤ (2 * Real.sqrt d + 1) ^ d / r ^ d *
          (volume.real (boundaryTube R E) + volume.real (boundaryTube r (boundaryTube R E))) :=
        DeloneSet.ncard_inter_le Λ (isBounded_boundaryTube hE)
    _ ≤ (2 * Real.sqrt d + 1) ^ d / r ^ d *
          (((max 1 R) ^ d + (max 1 (R + r)) ^ d) * volume.real (boundaryTube 1 E)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((2 * Real.sqrt d + 1) ^ d / r ^ d * ((max 1 R) ^ d + (max 1 (R + r)) ^ d)) *
          volume.real (boundaryTube 1 E) := by ring

private lemma hasDensity_of_abs_ncard_sub_le {d : ℕ} {Λ : DeloneSet (ESpace d)} {ρ c : ℝ}
    (hdisc : ∀ E : Set (ESpace d), Bornology.IsBounded E → MeasurableSet E →
      |(((E ∩ (Λ : Set (ESpace d))).ncard : ℝ)) - ρ * volume.real E| ≤
        c * volume.real (boundaryTube 1 E)) :
    HasDensity Λ ρ := by
  intro A hA; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by
      simpa using
        (PaperLib.MeasureTheory.IsVanHoveSeq.tendsto_boundaryTube_div hA zero_lt_one).const_mul c)
  have hvol_pos : 0 < volume.real (A n) := hA.measure_toReal_pos n; have hcomp := hA.isCompact n
  rw [Real.norm_eq_abs,
    show (((A n ∩ (Λ : Set _)).ncard : ℝ) / volume.real (A n) - ρ) =
      (((A n ∩ (Λ : Set _)).ncard : ℝ) - ρ * volume.real (A n)) / volume.real (A n) by
      field_simp [hvol_pos.ne'], abs_div, abs_of_pos hvol_pos]
  exact (div_le_div_of_nonneg_right
    (hdisc (A n) hcomp.isBounded hcomp.isClosed.measurableSet) hvol_pos.le).trans_eq
    (mul_div_assoc _ _ _)

/-- Every full-rank point lattice in `EuclideanSpace ℝ (Fin d)` is the underlying set of a
`Delone.DeloneSet`. -/
theorem IsPointLattice.exists_deloneSet {d : ℕ} {L : Set (EuclideanSpace ℝ (Fin d))}
    (hL : IsPointLattice L) :
    ∃ Λ : DeloneSet (EuclideanSpace ℝ (Fin d)), (Λ : Set (EuclideanSpace ℝ (Fin d))) = L := by
  obtain ⟨b, rfl⟩ := hL
  obtain ⟨C, hC_pos, hC⟩ := b.equivFun.toContinuousLinearMap.bound
  obtain ⟨M, hM⟩ := (isBounded_fundPar b).subset_closedBall 0
  let r : ℝ≥0 := ⟨1 / (2 * C), by positivity⟩
  let R : ℝ≥0 := ⟨max M 1, zero_le_one.trans (le_max_right M 1)⟩
  refine ⟨{
    carrier := Submodule.span ℤ (Set.range b)
    packingRadius := r
    packingRadius_pos := by change (0 : ℝ) < 1 / (2 * C); positivity
    isSeparated_packingRadius := by
      intro x hx y hy hne; rw [← range_latPt_eq_span] at hx hy
      obtain ⟨z₁, rfl⟩ := hx; obtain ⟨z₂, rfl⟩ := hy
      have hz_ne : z₁ ≠ z₂ := fun h ↦ hne (congr_arg (latPt b) h)
      obtain ⟨i, hi⟩ : ∃ i, z₁ i ≠ z₂ i := by
        by_contra hall; push Not at hall; exact hz_ne (funext hall)
      have hcoord_ge : (1 : ℝ) ≤ ‖b.equivFun (latPt b z₁ - latPt b z₂)‖ := by
        rw [← latPt_sub]
        have hcomp : b.equivFun (latPt b (z₁ - z₂)) i = ((z₁ i - z₂ i : ℤ) : ℝ) := by
          dsimp only [latPt]; rw [LinearEquiv.apply_symm_apply]; simp
        have hint_ge : (1 : ℝ) ≤ |((z₁ i - z₂ i : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
        calc (1 : ℝ) ≤ |b.equivFun (latPt b (z₁ - z₂)) i| := by rwa [hcomp]
          _ = ‖b.equivFun (latPt b (z₁ - z₂)) i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖b.equivFun (latPt b (z₁ - z₂))‖ := norm_le_pi_norm _ i
      have hdist_gt : (r : ℝ) < dist (latPt b z₁) (latPt b z₂) := by
        rw [dist_eq_norm]
        exact (div_lt_div_of_pos_left zero_lt_one hC_pos (by linarith)).trans_le
          ((div_le_iff₀' hC_pos).mpr (hcoord_ge.trans (hC _)))
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)]
      exact hdist_gt
    coveringRadius := R
    coveringRadius_pos := by change (0 : ℝ) < max M 1; exact zero_lt_one.trans_le (le_max_right M 1)
    isCover_coveringRadius := by
      intro x _; refine ⟨latPt b (latFloor b x), latPt_mem_span b _, ?_⟩
      have hmem := mem_latTile_latFloor b x
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hmem
      change edist x (latPt b (latFloor b x)) ≤ ↑R
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal
        ((mem_closedBall_zero_iff.mp (hM hmem)).trans (le_max_left M 1))
  }, rfl⟩

/-- **Bounded discrepancy for point lattices**: for any full-rank point lattice `L` in
`EuclideanSpace ℝ (Fin d)`, there exist `ρ > 0` and `c > 0` such that
`|#(E ∩ L) - ρ · vol(E)| ≤ c · vol(E^{+1})` for every bounded measurable set `E`. -/
theorem IsPointLattice.abs_ncard_inter_sub_le {d : ℕ}
    {L : Set (EuclideanSpace ℝ (Fin d))} (hL : IsPointLattice L) :
    ∃ (ρ c : ℝ), 0 < ρ ∧ 0 < c ∧
      ∀ E : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded E → MeasurableSet E →
        |(((E ∩ L).ncard : ℝ)) - ρ * volume.real E| ≤
          c * volume.real (boundaryTube 1 E) := by
  classical
  obtain ⟨Λ, hΛ_coe⟩ := hL.exists_deloneSet; obtain ⟨b, rfl⟩ := hL
  let P : Set (ESpace d) := fundPar b; have hP_bd : IsBounded P := isBounded_fundPar b
  have hP_meas : MeasurableSet P := measurableSet_fundPar b
  let V : ℝ := volume.real P; have hV_pos : 0 < V := volumeReal_fundPar_pos b
  let ρ : ℝ := V⁻¹; have hρ_pos : 0 < ρ := inv_pos.mpr hV_pos
  obtain ⟨M₀, hM₀⟩ := hP_bd.subset_closedBall 0
  let M : ℝ := max M₀ 1; have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right M₀ 1)
  have hP_ball : ∀ u ∈ P, ‖u‖ ≤ M := fun u hu ↦
    (mem_closedBall_zero_iff.mp (hM₀ hu)).trans (le_max_left M₀ 1)
  let r : ℝ := Λ.packingRadius
  let c : ℝ := (2 * Real.sqrt d + 1) ^ d / r ^ d * ((max 1 M) ^ d + (max 1 (M + r)) ^ d) + 1
  refine ⟨ρ, c, hρ_pos, by positivity, fun E hE_bd hE_meas ↦ ?_⟩
  let tile : (Fin d → ℤ) → Set (ESpace d) := fun z ↦ latPt b z +ᵥ P
  have htile_vol : ∀ z, volume.real (tile z) = V := fun z ↦ by
    rw [Measure.real_def]; dsimp only [tile, V]; rw [measure_vadd_eq, Measure.real_def]
  let L_set : Set (ESpace d) := (Submodule.span ℤ (Set.range b) : Set (ESpace d))
  let S_pts : Set (ESpace d) :=
    (E ∩ L_set) ∪ (boundaryTube M E ∩ L_set) ∪ (latPt b '' (latFloor b '' E))
  have h1 : (E ∩ L_set).Finite := by
    dsimp only [L_set]; rw [← hΛ_coe]; exact DeloneSet.finite_inter Λ hE_bd
  have h2 : (boundaryTube M E ∩ L_set).Finite := by
    dsimp only [L_set]; rw [← hΛ_coe]
    exact DeloneSet.finite_inter Λ (isBounded_boundaryTube hE_bd)
  have hS_fin : S_pts.Finite := by
    have hfin_sub : ((E - P) ∩ (Submodule.span ℤ (Set.range b) : Set (ESpace d))).Finite := by
      rw [← hΛ_coe]; exact DeloneSet.finite_inter Λ (hE_bd.sub hP_bd)
    have h3 : (latPt b '' (latFloor b '' E)).Finite := by
      refine hfin_sub.subset ?_; rintro _ ⟨_, ⟨x, hxE, rfl⟩, rfl⟩
      have hmem := mem_latTile_latFloor b x
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hmem
      exact ⟨⟨x, hxE, x - latPt b (latFloor b x), hmem, sub_sub_cancel x _⟩, latPt_mem_span b _⟩
    exact (h1.union h2).union h3
  let Z : Finset (Fin d → ℤ) := hS_fin.toFinset.preimage (latPt b) (latPt_injective b).injOn
  have hZ_mem : ∀ z : Fin d → ℤ, latPt b z ∈ S_pts → z ∈ Z := fun z hz ↦
    Finset.mem_preimage.mpr (hS_fin.mem_toFinset.mpr hz)
  have hE_decomp : E = ⋃ z ∈ Z, (E ∩ tile z) := by
    refine Subset.antisymm (fun x hxE ↦ ?_) (iUnion₂_subset fun _ _ ↦ inter_subset_left)
    exact mem_iUnion₂.mpr ⟨latFloor b x,
      hZ_mem _ (Or.inr ⟨latFloor b x, ⟨x, hxE, rfl⟩, rfl⟩), hxE, mem_latTile_latFloor b x⟩
  have hvol_E : volume.real E = ∑ z ∈ Z, volume.real (E ∩ tile z) := by
    have hmeas_sum : volume E = ∑ z ∈ Z, volume (E ∩ tile z) := by
      conv_lhs => rw [hE_decomp]
      exact measure_biUnion_finset
        (fun _ _ _ _ hne ↦
          (latTile_pairwiseDisjoint b hne).mono inter_subset_right inter_subset_right)
        (fun z _ ↦ hE_meas.inter (MeasurableSet.const_vadd hP_meas (latPt b z)))
    rw [Measure.real_def, hmeas_sum,
      ENNReal.toReal_sum fun z _ ↦ (hE_bd.subset inter_subset_left).measure_lt_top.ne]; rfl
  let Z_in : Finset (Fin d → ℤ) := Z.filter (fun z ↦ latPt b z ∈ E)
  have hcard_E : ((E ∩ L_set).ncard : ℝ) = ∑ z ∈ Z, if latPt b z ∈ E then (1 : ℝ) else 0 := by
    have himg : Z_in.image (latPt b) = h1.toFinset := by
      ext x; simp only [Z_in, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset,
        mem_inter_iff]
      refine ⟨fun ⟨z, ⟨_, hzE⟩, hzx⟩ ↦ hzx ▸ ⟨hzE, latPt_mem_span b z⟩, ?_⟩
      rintro ⟨hxE, hxL⟩; dsimp only [L_set] at hxL
      rw [← range_latPt_eq_span] at hxL; obtain ⟨z, rfl⟩ := hxL
      exact ⟨z, ⟨hZ_mem z (Or.inl (Or.inl ⟨hxE, latPt_mem_span b z⟩)), hxE⟩, rfl⟩
    rw [Set.ncard_eq_toFinset_card _ h1, ← himg,
      Finset.card_image_of_injective _ (latPt_injective b)]; simp [Z_in]
  have hbase_mem : ∀ z : Fin d → ℤ, latPt b z ∈ tile z := fun z ↦
    ⟨0, ⟨0, fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩, map_zero _⟩, by simp⟩
  have hseg_tube : ∀ (z : Fin d → ℤ) {u v : ESpace d},
      u ∈ tile z → v ∈ tile z → u ∈ E → v ∉ E → latPt b z ∈ boundaryTube M E := by
    intro z u v hu hv huE hvE
    have hconv : Convex ℝ (tile z) :=
      ((convex_pi fun _ _ ↦ convex_Ico 0 1).linear_image b.equivFun.symm.toLinearMap).vadd _
    let γ : ℝ → ESpace d := fun t ↦ u + t • (v - u)
    obtain ⟨p, ⟨t, ht, rfl⟩, hp_fr⟩ :=
      (isPreconnected_Icc.image γ (by fun_prop : Continuous γ).continuousOn).inter_frontier_nonempty
        ⟨u, ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ]⟩, huE⟩
        ⟨v, ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ]⟩, hvE⟩
    have hp_tile : γ t ∈ tile z := hconv.segment_subset hu hv
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by dsimp only [γ]; module⟩
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hp_tile
    refine mem_boundaryTube_of_dist_le hp_fr ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub]; exact hP_ball _ hp_tile
  let Z_bd : Finset (Fin d → ℤ) := Z.filter (fun z ↦ latPt b z ∈ boundaryTube M E)
  have hterm_zero : ∀ z ∈ Z, z ∉ Z_bd →
      (if latPt b z ∈ E then (1 : ℝ) else 0) - ρ * volume.real (E ∩ tile z) = 0 := by
    intro z hzZ hz_not_bd
    have hnot_tube : latPt b z ∉ boundaryTube M E := fun hm ↦
      hz_not_bd (Finset.mem_filter.mpr ⟨hzZ, hm⟩)
    by_cases hzE : latPt b z ∈ E
    · have hsub : tile z ⊆ E := fun w hw ↦ by
        by_contra hwE; exact hnot_tube (hseg_tube z (hbase_mem z) hw hzE hwE)
      rw [inter_eq_right.mpr hsub, htile_vol z]; simp [hzE, ρ, inv_mul_cancel₀ hV_pos.ne']
    · have hdisj : E ∩ tile z = ∅ := eq_empty_iff_forall_notMem.mpr fun w ⟨hwE, hwt⟩ ↦
        hnot_tube (hseg_tube z hwt (hbase_mem z) hwE hzE)
      simp [hdisj, hzE]
  have hterm_bd : ∀ z ∈ Z_bd,
      |(if latPt b z ∈ E then (1 : ℝ) else 0) - ρ * volume.real (E ∩ tile z)| ≤ 1 := by
    intro z _
    have h0 : (0 : ℝ) ≤ if latPt b z ∈ E then 1 else 0 := by split_ifs <;> norm_num
    have h1i : (if latPt b z ∈ E then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hv0 : 0 ≤ ρ * volume.real (E ∩ tile z) := mul_nonneg hρ_pos.le ENNReal.toReal_nonneg
    have hv1 : ρ * volume.real (E ∩ tile z) ≤ 1 :=
      (mul_le_mul_of_nonneg_left
        (measureReal_mono inter_subset_right (hP_bd.vadd _).measure_lt_top.ne) hρ_pos.le).trans_eq
        (by rw [htile_vol z]; exact inv_mul_cancel₀ hV_pos.ne')
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hdiff_le_Zbd : |((E ∩ L_set).ncard : ℝ) - ρ * volume.real E| ≤ (Z_bd.card : ℝ) := by
    rw [hcard_E, hvol_E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ z ∈ Z, ((if latPt b z ∈ E then (1 : ℝ) else 0) - ρ * volume.real (E ∩ tile z))|
        ≤ ∑ z ∈ Z, |(if latPt b z ∈ E then (1 : ℝ) else 0) - ρ * volume.real (E ∩ tile z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ Z_bd, |(if latPt b z ∈ E then (1 : ℝ) else 0) - ρ * volume.real (E ∩ tile z)| := by
          rw [← Finset.sum_filter_add_sum_filter_not Z (fun z ↦ latPt b z ∈ boundaryTube M E)]
          have hzero : ∑ z ∈ Z.filter (fun z ↦ ¬ latPt b z ∈ boundaryTube M E),
              |(if latPt b z ∈ E then (1 : ℝ) else 0) - ρ * volume.real (E ∩ tile z)| = 0 :=
            Finset.sum_eq_zero fun z hz ↦ by
              rw [hterm_zero z (Finset.mem_filter.mp hz).1
                (fun hmem ↦ (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hmem).2), abs_zero]
          rw [hzero, add_zero]
      _ ≤ ∑ _ ∈ Z_bd, (1 : ℝ) := Finset.sum_le_sum hterm_bd
      _ = (Z_bd.card : ℝ) := by simp
  have hZbd_le_ncard : (Z_bd.card : ℝ) ≤ ((boundaryTube M E ∩ (Λ : Set (ESpace d))).ncard : ℝ) := by
    have hfinT : (boundaryTube M E ∩ (Λ : Set (ESpace d))).Finite :=
      DeloneSet.finite_inter Λ (isBounded_boundaryTube hE_bd)
    have hsub : (Z_bd.image (latPt b) : Set (ESpace d)) ⊆
        boundaryTube M E ∩ (Λ : Set (ESpace d)) := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx; exact ⟨(Finset.mem_filter.mp hz).2, hΛ_coe ▸ latPt_mem_span b z⟩
    have hcard : Z_bd.card ≤ (boundaryTube M E ∩ (Λ : Set (ESpace d))).ncard := by
      rw [← Finset.card_image_of_injective Z_bd (latPt_injective b), ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfinT
    exact_mod_cast hcard
  have htube_nonneg : 0 ≤ volume.real (boundaryTube 1 E) := ENNReal.toReal_nonneg
  calc |((E ∩ L_set).ncard : ℝ) - ρ * volume.real E|
      ≤ (Z_bd.card : ℝ) := hdiff_le_Zbd
    _ ≤ ((boundaryTube M E ∩ (Λ : Set (ESpace d))).ncard : ℝ) := hZbd_le_ncard
    _ ≤ ((2 * Real.sqrt d + 1) ^ d / r ^ d * ((max 1 M) ^ d + (max 1 (M + r)) ^ d)) *
          volume.real (boundaryTube 1 E) := ncard_boundaryTube_inter_le Λ hM_pos.le hE_bd
    _ ≤ c * volume.real (boundaryTube 1 E) := by dsimp only [c]; nlinarith

/-- Every Delone realization of a full-rank point lattice in `EuclideanSpace ℝ (Fin d)` admits a
strictly positive asymptotic density. -/
theorem IsPointLattice.hasDensity {d : ℕ} {L : DeloneSet (EuclideanSpace ℝ (Fin d))}
    (hL : IsPointLattice (L : Set (EuclideanSpace ℝ (Fin d)))) : ∃ ρ > 0, HasDensity L ρ := by
  obtain ⟨ρ, _, hρ_pos, _, hdisc⟩ := hL.abs_ncard_inter_sub_le
  exact ⟨ρ, hρ_pos, hasDensity_of_abs_ncard_sub_le hdisc⟩

end PointLattice

/-! ### 4. Frettlöh–Smilansky–Solomon discrepancy criterion -/

section DiscrepancyCriterion

private lemma ncard_inter_sub_ncard_inter_le {d : ℕ} {Λ₁ Λ₂ : DeloneSet (ESpace d)}
    (e : ↥(Λ₁ : Set (ESpace d)) ≃ ↥(Λ₂ : Set (ESpace d)))
    {R : ℝ} (hC : ∀ x : ↥(Λ₁ : Set (ESpace d)), dist (x : ESpace d) (e x : ESpace d) ≤ R)
    {E : Set (ESpace d)} (hE : IsBounded E) :
    (((E ∩ (Λ₁ : Set (ESpace d))).ncard : ℝ)) ≤
      (((E ∩ (Λ₂ : Set (ESpace d))).ncard : ℝ)) +
        (((boundaryTube R E ∩ (Λ₁ : Set (ESpace d))).ncard : ℝ)) := by
  classical
  let S₁ : Set (ESpace d) := E ∩ (Λ₁ : Set _); let S₂ : Set (ESpace d) := E ∩ (Λ₂ : Set _)
  let S_bd : Set (ESpace d) := boundaryTube R E ∩ (Λ₁ : Set _)
  have hfin₁ : S₁.Finite := DeloneSet.finite_inter Λ₁ hE
  have hfin₂ : S₂.Finite := DeloneSet.finite_inter Λ₂ hE
  have hfin_bd : S_bd.Finite := DeloneSet.finite_inter Λ₁ (isBounded_boundaryTube hE)
  let p : ESpace d → Prop := fun x ↦ if hx : x ∈ Λ₁ then (e ⟨x, hx⟩ : ESpace d) ∈ E else False
  let A_in : Finset (ESpace d) := hfin₁.toFinset.filter p
  let A_out : Finset (ESpace d) := hfin₁.toFinset.filter (fun x ↦ ¬ p x)
  have hcard_split : S₁.ncard = A_in.card + A_out.card := by
    rw [Set.ncard_eq_toFinset_card _ hfin₁, ← Finset.card_filter_add_card_filter_not p]
  have hAin_le : A_in.card ≤ S₂.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin₂]
    let ψ : ESpace d → ESpace d := fun x ↦ if hx : x ∈ Λ₁ then (e ⟨x, hx⟩ : ESpace d) else 0
    have himg : A_in.image ψ ⊆ hfin₂.toFinset := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hx_mem := Finset.mem_filter.mp hx
      have hxΛ : x ∈ Λ₁ := (hfin₁.mem_toFinset.mp hx_mem.1).2
      have hyE : (e ⟨x, hxΛ⟩ : ESpace d) ∈ E := by
        have hp := hx_mem.2; simp only [p, hxΛ, ↓reduceDIte] at hp; exact hp
      simp only [ψ, hxΛ, ↓reduceDIte]; exact hfin₂.mem_toFinset.mpr ⟨hyE, (e ⟨x, hxΛ⟩).2⟩
    have hinj : Set.InjOn ψ A_in := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have hx₁Λ : x₁ ∈ Λ₁ := (hfin₁.mem_toFinset.mp (Finset.mem_filter.mp hx₁).1).2
      have hx₂Λ : x₂ ∈ Λ₁ := (hfin₁.mem_toFinset.mp (Finset.mem_filter.mp hx₂).1).2
      simp only [ψ, hx₁Λ, hx₂Λ, ↓reduceDIte] at heq
      exact congr_arg Subtype.val (e.injective (Subtype.ext heq))
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
  have hAout_le : A_out.card ≤ S_bd.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin_bd]; refine Finset.card_le_card fun x hx ↦ ?_
    have hx_mem := Finset.mem_filter.mp hx
    obtain ⟨hxE, hxΛ⟩ := hfin₁.mem_toFinset.mp hx_mem.1
    have hy_notE : (e ⟨x, hxΛ⟩ : ESpace d) ∉ E := by
      intro hyE; apply hx_mem.2
      change if hx : x ∈ Λ₁ then (e ⟨x, hx⟩ : ESpace d) ∈ E else False
      split_ifs with h
      · exact hyE
      · exact absurd hxΛ h
    let y : ESpace d := e ⟨x, hxΛ⟩; let γ : ℝ → ESpace d := fun t ↦ x + t • (y - x)
    obtain ⟨pt, ⟨t, ht, rfl⟩, hp_fr⟩ :=
      (isPreconnected_Icc.image γ (by fun_prop : Continuous γ).continuousOn).inter_frontier_nonempty
        ⟨x, ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ]⟩, hxE⟩
        ⟨y, ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ]⟩, hy_notE⟩
    have hdist : dist x (γ t) ≤ R := by
      have hdiff : x - γ t = (-t) • (y - x) := by dsimp only [γ]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg ht.1, ← dist_eq_norm, dist_comm]
      exact (mul_le_mul ht.2 (hC ⟨x, hxΛ⟩) dist_nonneg zero_le_one).trans_eq (one_mul R)
    exact hfin_bd.mem_toFinset.mpr ⟨mem_boundaryTube_of_dist_le hp_fr hdist, hxΛ⟩
  have hnat : S₁.ncard ≤ S₂.ncard + S_bd.ncard := by omega
  exact_mod_cast hnat

/-- **Frettlöh–Smilansky–Solomon discrepancy bound**: if two Delone sets `Λ₁` and `Λ₂` in
`EuclideanSpace ℝ (Fin d)` are bounded-distance equivalent, then there exists `K > 0` such that
`|#(E ∩ Λ₁) - #(E ∩ Λ₂)| ≤ K · vol(E^{+1})` for every bounded measurable set `E`. -/
theorem AreBoundedDistanceEquiv.abs_ncard_inter_sub_le {d : ℕ}
    {Λ₁ Λ₂ : DeloneSet (EuclideanSpace ℝ (Fin d))}
    (h : AreBoundedDistanceEquiv Λ₁ Λ₂) :
    ∃ K > 0, ∀ E : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded E → MeasurableSet E →
      |(((E ∩ (Λ₁ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ)) -
        (((E ∩ (Λ₂ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ))| ≤
        K * volume.real (boundaryTube 1 E) := by
  obtain ⟨e, C, hC⟩ := h; let R : ℝ := max C 0; have hR : 0 ≤ R := le_max_right C 0
  have hC₁ : ∀ x : ↥(Λ₁ : Set (ESpace d)), dist (x : ESpace d) (e x : ESpace d) ≤ R :=
    fun x ↦ (hC x).trans (le_max_left C 0)
  have hC₂ : ∀ y : ↥(Λ₂ : Set (ESpace d)), dist (y : ESpace d) (e.symm y : ESpace d) ≤ R :=
    fun y ↦ by
      have h1 := (hC (e.symm y)).trans (le_max_left C 0)
      rwa [Equiv.apply_symm_apply, dist_comm] at h1
  have hr₁ : 0 < (Λ₁.packingRadius : ℝ) := Λ₁.packingRadius_pos
  have hr₂ : 0 < (Λ₂.packingRadius : ℝ) := Λ₂.packingRadius_pos
  let K₁ : ℝ := (2 * Real.sqrt d + 1) ^ d / (Λ₁.packingRadius : ℝ) ^ d *
    ((max 1 R) ^ d + (max 1 (R + Λ₁.packingRadius)) ^ d)
  let K₂ : ℝ := (2 * Real.sqrt d + 1) ^ d / (Λ₂.packingRadius : ℝ) ^ d *
    ((max 1 R) ^ d + (max 1 (R + Λ₂.packingRadius)) ^ d)
  refine ⟨K₁ + K₂, by dsimp only [K₁, K₂]; positivity, fun E hE _ ↦ ?_⟩
  have h12 := ncard_inter_sub_ncard_inter_le e hC₁ hE
  have h21 := ncard_inter_sub_ncard_inter_le e.symm hC₂ hE
  have hpack₁ := ncard_boundaryTube_inter_le Λ₁ hR hE
  have hpack₂ := ncard_boundaryTube_inter_le Λ₂ hR hE
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Bounded-distance equivalence preserves asymptotic density along Euclidean van Hove sequences. -/
theorem AreBoundedDistanceEquiv.hasDensity {d : ℕ}
    {Λ₁ Λ₂ : DeloneSet (EuclideanSpace ℝ (Fin d))}
    (h : AreBoundedDistanceEquiv Λ₁ Λ₂) {ρ : ℝ} (hρ : HasDensity Λ₁ ρ) :
    HasDensity Λ₂ ρ := by
  obtain ⟨K, _, hdisc⟩ := h.abs_ncard_inter_sub_le; intro A hA
  have hdiff : Tendsto
      (fun n ↦ (((A n ∩ (Λ₂ : Set _)).ncard : ℝ) / volume.real (A n)) -
        (((A n ∩ (Λ₁ : Set _)).ncard : ℝ) / volume.real (A n))) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by
        simpa using
          (PaperLib.MeasureTheory.IsVanHoveSeq.tendsto_boundaryTube_div hA zero_lt_one).const_mul K)
    have hvol_pos : 0 < volume.real (A n) := hA.measure_toReal_pos n; have hcomp := hA.isCompact n
    rw [sub_zero, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hvol_pos, abs_sub_comm]
    exact (div_le_div_of_nonneg_right
      (hdisc (A n) hcomp.isBounded hcomp.isClosed.measurableSet) hvol_pos.le).trans_eq
      (mul_div_assoc _ _ _)
  simpa using (hρ A hA).add hdiff

/-- **Frettlöh–Smilansky–Solomon discrepancy obstruction**: if
`A : ℕ → Set (EuclideanSpace ℝ (Fin d))` is a sequence of bounded measurable sets along which the
relative discrepancy `|#(A n ∩ Λ₁) - #(A n ∩ Λ₂)| / vol((A n)^{+1})` diverges to `+∞`, then `Λ₁`
and `Λ₂` are not bounded-distance equivalent. -/
theorem not_areBoundedDistanceEquiv_of_tendsto_discrepancy {d : ℕ}
    {Λ₁ Λ₂ : DeloneSet (EuclideanSpace ℝ (Fin d))}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hbd : ∀ n, Bornology.IsBounded (A n)) (hmeas : ∀ n, MeasurableSet (A n))
    (htend : Tendsto
      (fun n ↦ |(((A n ∩ (Λ₁ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ)) -
        (((A n ∩ (Λ₂ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ))| /
        volume.real (boundaryTube 1 (A n)))
      atTop atTop) :
    ¬ AreBoundedDistanceEquiv Λ₁ Λ₂ := by
  intro hEq; obtain ⟨K, hK, hdisc⟩ := hEq.abs_ncard_inter_sub_le
  obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_atTop K)).exists
  have hle : |(((A n ∩ (Λ₁ : Set _)).ncard : ℝ)) - (((A n ∩ (Λ₂ : Set _)).ncard : ℝ))| /
      volume.real (boundaryTube 1 (A n)) ≤ K :=
    div_le_of_le_mul₀ ENNReal.toReal_nonneg hK.le (hdisc (A n) (hbd n) (hmeas n))
  linarith

/-- Specialization of `PaperLib.Delone.not_areBoundedDistanceEquiv_of_tendsto_discrepancy` to
Euclidean van Hove sequences. -/
theorem not_areBoundedDistanceEquiv_of_isVanHoveSeq_tendsto_discrepancy {d : ℕ}
    {Λ₁ Λ₂ : DeloneSet (EuclideanSpace ℝ (Fin d))}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsVanHoveSeq (euclideanMultVolume d) A)
    (htend : Tendsto
      (fun n ↦ |(((A n ∩ (Λ₁ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ)) -
        (((A n ∩ (Λ₂ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ))| /
        volume.real (boundaryTube 1 (A n)))
      atTop atTop) :
    ¬ AreBoundedDistanceEquiv Λ₁ Λ₂ :=
  not_areBoundedDistanceEquiv_of_tendsto_discrepancy
    (fun n ↦ (hA.isCompact n).isBounded) (fun n ↦ (hA.isCompact n).isClosed.measurableSet) htend

end DiscrepancyCriterion

/-! ### 5. Laczkovich's uniform-spread theorem -/

section Laczkovich

private lemma exists_injective_of_hall {ι κ : Type*} [DecidableEq κ] (t : ι → Finset κ)
    (hHall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card) :
    ∃ φ : ι → κ, Function.Injective φ ∧ ∀ a : ι, φ a ∈ t a := by
  classical
  have ht_ne : ∀ a : ι, Nonempty (t a) := fun a ↦ Finset.nonempty_coe_sort.mpr
    (Finset.card_pos.mp (by simpa using Nat.zero_lt_one.trans_le (hHall {a})))
  have hfin_inj : ∀ s : Finset ι, ∃ f : s → κ, Function.Injective f ∧ ∀ x : s, f x ∈ t x.1 :=
    fun s ↦ HallMarriageTheorem.hall_hard_inductive fun u ↦ by
      have hbi : (u.biUnion fun x : s ↦ t x.1) = (u.image Subtype.val).biUnion t := by ext y; simp
      rw [← Finset.card_image_of_injective u Subtype.val_injective, hbi]
      exact hHall (u.image Subtype.val)
  let g : Finset ι → (a : ι) → t a := fun s a ↦
    if ha : a ∈ s then ⟨(hfin_inj s).choose ⟨a, ha⟩, (hfin_inj s).choose_spec.2 ⟨a, ha⟩⟩
    else Classical.arbitrary (t a)
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  refine ⟨fun a ↦ (χ a).1, fun a₁ a₂ heq ↦ ?_, fun a ↦ (χ a).2⟩
  obtain ⟨T, hsub, hagree⟩ := hχ {a₁, a₂}
  have ha₁ : a₁ ∈ T := hsub (by simp); have ha₂ : a₂ ∈ T := hsub (by simp)
  have h1 := congr_arg Subtype.val (hagree a₁ (by simp))
  have h2 := congr_arg Subtype.val (hagree a₂ (by simp))
  simp only [g, ha₁, ha₂, ↓reduceDIte] at h1 h2
  exact congr_arg Subtype.val ((hfin_inj T).choose_spec.1 (h1.symm.trans (heq.trans h2)))

private def gridDigitEquiv (d N : ℕ) (hN : 1 ≤ N) :
    (Fin d → ℤ) × (Fin d → Fin N) ≃ (Fin d → ℤ) where
  toFun p i := (N : ℤ) * p.1 i + (p.2 i : ℤ)
  invFun w :=
    have hpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hN)
    (fun i ↦ w i / (N : ℤ),
     fun i ↦ ⟨(w i % (N : ℤ)).toNat, Int.ofNat_lt.mp (by
       rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]; exact Int.emod_lt_of_pos _ hpos)⟩)
  left_inv p := by
    have hpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hN)
    ext i
    · dsimp only
      rw [Int.mul_add_ediv_left _ _ hpos.ne',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (p.2 i).isLt), add_zero]
    · dsimp only
      rw [add_comm, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (p.2 i).isLt)]
      exact Int.toNat_natCast (p.2 i).1
  right_inv w := by
    have hpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hN)
    ext i; dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), Int.mul_ediv_add_emod]

private noncomputable def superGridEquiv (d N : ℕ) (hN : 1 ≤ N) :
    (Fin d → ℤ) × Fin (N ^ d) ≃ (Fin d → ℤ) :=
  ((Equiv.refl (Fin d → ℤ)).prodCongr
    (Fintype.equivFinOfCardEq (by simp)).symm).trans (gridDigitEquiv d N hN)

private def cubeNbhd {d : ℕ} (z : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.Icc (z i - 1) (z i + 1)

private lemma mem_cubeNbhd_iff {d : ℕ} {z w : Fin d → ℤ} :
    w ∈ cubeNbhd z ↔ ∀ i : Fin d, z i - 1 ≤ w i ∧ w i ≤ z i + 1 := by simp [cubeNbhd]

private lemma self_mem_cubeNbhd {d : ℕ} (z : Fin d → ℤ) : z ∈ cubeNbhd z :=
  mem_cubeNbhd_iff.mpr fun _ ↦ ⟨by omega, by omega⟩

private lemma mem_cubeNbhd_symm {d : ℕ} {z w : Fin d → ℤ} (h : w ∈ cubeNbhd z) :
    z ∈ cubeNbhd w := by
  rw [mem_cubeNbhd_iff] at h ⊢; intro i; have hi := h i; exact ⟨by omega, by omega⟩

private lemma card_cubeNbhd {d : ℕ} (z : Fin d → ℤ) : (cubeNbhd z).card = 3 ^ d := by
  have h1 : ∀ i : Fin d, (Finset.Icc (z i - 1) (z i + 1)).card = 3 := fun i ↦ by
    rw [Int.card_Icc]; omega
  simp [cubeNbhd, h1]

private lemma cubeNbhd_ssubset_biUnion {d : ℕ} (hd : 1 ≤ d) {Z : Finset (Fin d → ℤ)}
    (hZ : Z.Nonempty) : Z ⊂ Z.biUnion cubeNbhd := by
  refine ⟨fun z hz ↦ Finset.mem_biUnion.mpr ⟨z, hz, self_mem_cubeNbhd z⟩, fun hsub ↦ ?_⟩
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image Z (fun z ↦ z i₀) hZ
  let z₁ : Fin d → ℤ := Function.update z₀ i₀ (z₀ i₀ + 1)
  have hz₁ : z₁ ∈ cubeNbhd z₀ := mem_cubeNbhd_iff.mpr fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp only [z₁, Function.update_self]; exact ⟨by omega, by omega⟩
    · simp only [z₁, Function.update_of_ne hi]; exact ⟨by omega, by omega⟩
  have hle := hmax z₁ (hsub (Finset.mem_biUnion.mpr ⟨z₀, hz₀, hz₁⟩))
  simp only [z₁, Function.update_self] at hle; omega

private def halfOpenCube {d : ℕ} (s : ℝ) (z : Fin d → ℤ) : Set (ESpace d) :=
  coordBox (fun i ↦ Set.Ico ((z i : ℝ) * s) (((z i : ℝ) + 1) * s))

private noncomputable def halfOpenFloor {d : ℕ} (s : ℝ) (x : ESpace d) : Fin d → ℤ :=
  fun i ↦ ⌊x i / s⌋

private lemma mem_halfOpenCube_halfOpenFloor {d : ℕ} {s : ℝ} (hs : 0 < s) (x : ESpace d) :
    x ∈ halfOpenCube s (halfOpenFloor s x) := fun i ↦
  ⟨(le_div_iff₀ hs).mp (Int.floor_le (x i / s)),
    (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x i / s))⟩

private lemma halfOpenCube_pairwiseDisjoint {d : ℕ} {s : ℝ} (hs : 0 < s) :
    Pairwise fun z₁ z₂ : Fin d → ℤ ↦ Disjoint (halfOpenCube s z₁) (halfOpenCube s z₂) := by
  intro z₁ z₂ hne; rw [disjoint_left]; intro x hx₁ hx₂
  obtain ⟨i, hi⟩ : ∃ i, z₁ i ≠ z₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hz1 : z₁ i < z₂ i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right ((hx₁ i).1.trans_lt (hx₂ i).2) hs.le
  have hz2 : z₂ i < z₁ i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right ((hx₂ i).1.trans_lt (hx₁ i).2) hs.le
  omega

private lemma measurableSet_halfOpenCube {d : ℕ} (s : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (halfOpenCube s z) := measurableSet_coordBox fun _ ↦ measurableSet_Ico

private lemma volumeReal_halfOpenCube {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (z : Fin d → ℤ) :
    volume.real (halfOpenCube s z) = s ^ d := by
  rw [halfOpenCube, volumeReal_coordBox (fun _ ↦ measurableSet_Ico)]
  have hfac : ∀ i : Fin d,
      volume.real (Set.Ico ((z i : ℝ) * s) (((z i : ℝ) + 1) * s)) = s := fun i ↦ by
    rw [Real.volume_real_Ico, show ((z i : ℝ) + 1) * s - (z i : ℝ) * s = s by ring, max_eq_left hs]
  simp [hfac]

private lemma halfOpenCube_vadd_zero {d : ℕ} (s : ℝ) (z : Fin d → ℤ) :
    WithLp.toLp 2 (fun i : Fin d ↦ (z i : ℝ) * s) +ᵥ halfOpenCube s 0 = halfOpenCube s z := by
  ext x; rw [mem_vadd_set_iff_neg_vadd_mem]
  simp only [halfOpenCube, coordBox, mem_ofPred_eq, Set.mem_Ico, Pi.zero_apply, Int.cast_zero,
    zero_mul, zero_add, one_mul, vadd_eq_add, PiLp.add_apply, PiLp.neg_apply]
  exact forall_congr' fun _ ↦ ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma isBounded_halfOpenCube {d : ℕ} (s : ℝ) (z : Fin d → ℤ) :
    IsBounded (halfOpenCube s z) := by
  refine ((isCompact_closedBoxCube d s).isBounded.vadd
    (WithLp.toLp 2 (fun i : Fin d ↦ (z i : ℝ) * s))).subset fun x hx ↦ ?_
  rw [mem_vadd_set_iff_neg_vadd_mem]; intro i
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply]
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private lemma closure_halfOpenCube_subset {d : ℕ} (s : ℝ) (w : Fin d → ℤ) :
    closure (halfOpenCube s w) ⊆
      coordBox (fun i ↦ Set.Icc ((w i : ℝ) * s) (((w i : ℝ) + 1) * s)) :=
  (isClosed_coordBox fun _ ↦ isClosed_Icc).closure_subset_iff.mpr fun _ hp i ↦
    ⟨(hp i).1, (hp i).2.le⟩

private lemma volumeReal_boundaryTube_biUnion_halfOpenCube_le {d : ℕ} {s : ℝ} (hs : 0 < s)
    (Z : Finset (Fin d → ℤ)) :
    volume.real (boundaryTube 1 (⋃ w ∈ Z, halfOpenCube s w)) ≤
      3 ^ d * (((Z.biUnion cubeNbhd \ Z).card : ℝ)) *
        4 * (d : ℝ) * (s + 2) ^ (d - 1) := by
  let E : Set (ESpace d) := ⋃ w ∈ Z, halfOpenCube s w
  have hcl : closure E = ⋃ w ∈ Z, closure (halfOpenCube s w) :=
    Z.finite_toSet.closure_biUnion fun w ↦ halfOpenCube s w
  have hfr_sub : frontier E ⊆ ⋃ w ∈ Z, frontier (halfOpenCube s w) := by
    intro y hy; rw [frontier, Set.mem_sdiff, hcl] at hy
    obtain ⟨w, hwZ, hy_cl⟩ := mem_iUnion₂.mp hy.1
    exact mem_iUnion₂.mpr ⟨w, hwZ, hy_cl, fun hy_int ↦
      hy.2 (interior_mono (subset_biUnion_of_mem hwZ) hy_int)⟩
  have htube_sub : boundaryTube 1 E ⊆
      ⋃ u ∈ (Z.biUnion cubeNbhd \ Z), ⋃ w ∈ cubeNbhd u, boundaryTube 1 (halfOpenCube s w) := by
    intro x hx
    obtain ⟨y, hy_fr, hxy⟩ := (mem_boundaryTube_iff_exists_dist_le zero_le_one).mp hx
    obtain ⟨w, hwZ, hy_frw⟩ := mem_iUnion₂.mp (hfr_sub hy_fr)
    obtain ⟨u, hu_nbhd, hu_notZ⟩ : ∃ u ∈ cubeNbhd w, u ∉ Z := by
      by_contra hall; push Not at hall
      let U : Set (ESpace d) :=
        coordBox (fun i ↦ Set.Ioo (((w i : ℝ) - 1) * s) (((w i : ℝ) + 2) * s))
      have hU_open : IsOpen U := isOpen_coordBox fun _ ↦ isOpen_Ioo
      have hU_sub : U ⊆ E := fun p hpU ↦ by
        let u := halfOpenFloor s p; have hpu := mem_halfOpenCube_halfOpenFloor hs p
        have hu_nbhd : u ∈ cubeNbhd w := mem_cubeNbhd_iff.mpr fun i ↦ by
          have hz1 : w i - 1 < u i + 1 := by
            exact_mod_cast lt_of_mul_lt_mul_right ((hpU i).1.trans (hpu i).2) hs.le
          have hz2 : u i < w i + 2 := by
            exact_mod_cast lt_of_mul_lt_mul_right ((hpu i).1.trans_lt (hpU i).2) hs.le
          exact ⟨by omega, by omega⟩
        exact mem_iUnion₂.mpr ⟨u, hall u hu_nbhd, hpu⟩
      have hy_U : y ∈ U := fun i ↦ by
        have hy_cl := closure_halfOpenCube_subset s w hy_frw.1 i
        exact ⟨by nlinarith [hy_cl.1], by nlinarith [hy_cl.2]⟩
      rw [← hU_open.interior_eq] at hy_U; exact hy_fr.2 (interior_mono hU_sub hy_U)
    exact mem_iUnion₂.mpr ⟨u, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨w, hwZ, hu_nbhd⟩, hu_notZ⟩,
      mem_iUnion₂.mpr ⟨w, mem_cubeNbhd_symm hu_nbhd, mem_boundaryTube_of_dist_le hy_frw hxy⟩⟩
  have hvol_cube : ∀ w : Fin d → ℤ,
      volume.real (boundaryTube 1 (halfOpenCube s w)) ≤ 4 * (d : ℝ) * (s + 2) ^ (d - 1) := by
    intro w
    rw [← halfOpenCube_vadd_zero s w, boundaryTube_vadd, Measure.real_def, measure_vadd_eq,
      ← Measure.real_def]
    have hcl0 : closure (halfOpenCube s 0) ⊆ closedBoxCube d s := fun p hp i ↦ by
      simpa using closure_halfOpenCube_subset s 0 hp i
    have hopen0 : coordBox (d := d) (fun _ ↦ Set.Ioo (0 : ℝ) s) ⊆ halfOpenCube s 0 :=
      fun _ hp i ↦ by
        simpa [halfOpenCube, coordBox] using (⟨(hp i).1.le, (hp i).2⟩ : (0 : ℝ) ≤ _ ∧ _ < s)
    simpa using volumeReal_boundaryTube_slab_le hs zero_lt_one hcl0 hopen0
  have hfin_rhs : volume (⋃ u ∈ (Z.biUnion cubeNbhd \ Z), ⋃ w ∈ cubeNbhd u,
      boundaryTube 1 (halfOpenCube s w)) ≠ ⊤ :=
    (measure_biUnion_lt_top (Z.biUnion cubeNbhd \ Z).finite_toSet fun u _ ↦
      measure_biUnion_lt_top (cubeNbhd u).finite_toSet fun w _ ↦
        measure_boundaryTube_lt_top (isBounded_halfOpenCube s w)).ne
  calc volume.real (boundaryTube 1 E)
      ≤ volume.real (⋃ u ∈ (Z.biUnion cubeNbhd \ Z), ⋃ w ∈ cubeNbhd u,
          boundaryTube 1 (halfOpenCube s w)) := measureReal_mono htube_sub hfin_rhs
    _ ≤ ∑ u ∈ (Z.biUnion cubeNbhd \ Z),
          volume.real (⋃ w ∈ cubeNbhd u, boundaryTube 1 (halfOpenCube s w)) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ u ∈ (Z.biUnion cubeNbhd \ Z), ∑ w ∈ cubeNbhd u,
          volume.real (boundaryTube 1 (halfOpenCube s w)) :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ (Z.biUnion cubeNbhd \ Z), (3 : ℝ) ^ d * (4 * (d : ℝ) * (s + 2) ^ (d - 1)) :=
        Finset.sum_le_sum fun u _ ↦
          (Finset.sum_le_sum fun w _ ↦ hvol_cube w).trans_eq (by simp [card_cubeNbhd])
    _ = 3 ^ d * (((Z.biUnion cubeNbhd \ Z).card : ℝ)) *
          4 * (d : ℝ) * (s + 2) ^ (d - 1) := by simp [mul_assoc, mul_left_comm]

private lemma volumeReal_biUnion_halfOpenCube {d : ℕ} {s : ℝ} (hs : 0 < s)
    (Z : Finset (Fin d → ℤ)) :
    volume.real (⋃ w ∈ Z, halfOpenCube s w) = (Z.card : ℝ) * s ^ d := by
  have hmeas : volume (⋃ w ∈ Z, halfOpenCube s w) = ∑ w ∈ Z, volume (halfOpenCube s w) :=
    measure_biUnion_finset (fun _ _ _ _ hne ↦ halfOpenCube_pairwiseDisjoint hs hne)
      (fun w _ ↦ measurableSet_halfOpenCube s w)
  rw [Measure.real_def, hmeas,
    ENNReal.toReal_sum fun w _ ↦ (isBounded_halfOpenCube s w).measure_lt_top.ne]
  simp_rw [← Measure.real_def, volumeReal_halfOpenCube hs.le]; simp

/-- **Laczkovich's uniform-spread theorem**: a Delone set `Λ` in `EuclideanSpace ℝ (Fin d)` with
asymptotic density `ρ` is bounded-distance equivalent to a full-rank point lattice `L` if and only
if there exists `c > 0` such that `|#(E ∩ Λ) - ρ · vol(E)| ≤ c · vol(E^{+1})` for every bounded
measurable set `E ⊆ ℝ^d`. -/
theorem areBoundedDistanceEquiv_lattice_iff {d : ℕ}
    (Λ : DeloneSet (EuclideanSpace ℝ (Fin d))) {ρ : ℝ} (hρ : HasDensity Λ ρ) :
    (∃ L : DeloneSet (EuclideanSpace ℝ (Fin d)),
        IsPointLattice (L : Set (EuclideanSpace ℝ (Fin d))) ∧ AreBoundedDistanceEquiv Λ L) ↔
      ∃ c > 0, ∀ E : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded E → MeasurableSet E →
        |(((E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ)) - ρ * volume.real E| ≤
          c * volume.real (boundaryTube 1 E) := by
  classical
  constructor
  · rintro ⟨L, hL, hEq⟩
    obtain ⟨ρL, c₁, _, hc₁, hdiscL⟩ := hL.abs_ncard_inter_sub_le
    obtain ⟨K, hK, hdiscEq⟩ := hEq.abs_ncard_inter_sub_le
    have hρL_eq : ρL = ρ := (hasDensity_of_abs_ncard_sub_le hdiscL).unique (hEq.hasDensity hρ)
    subst hρL_eq; refine ⟨K + c₁, by positivity, fun E hE_bd hE_meas ↦ ?_⟩
    calc |(((E ∩ (Λ : Set _)).ncard : ℝ)) - ρL * volume.real E|
        ≤ |(((E ∩ (Λ : Set _)).ncard : ℝ)) - (((E ∩ (L : Set _)).ncard : ℝ))| +
            |(((E ∩ (L : Set _)).ncard : ℝ)) - ρL * volume.real E| := abs_sub_le _ _ _
      _ ≤ K * volume.real (boundaryTube 1 E) + c₁ * volume.real (boundaryTube 1 E) :=
          add_le_add (hdiscEq E hE_bd hE_meas) (hdiscL E hE_bd hE_meas)
      _ = (K + c₁) * volume.real (boundaryTube 1 E) := by ring
  · rintro ⟨c, hc_pos, hdisc⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨Λ, ⟨(EuclideanSpace.basisFun (Fin 0) ℝ).toBasis, ?_⟩, AreBoundedDistanceEquiv.refl Λ⟩
      ext x; rw [Subsingleton.elim x 0]
      have h0Λ : (0 : ESpace 0) ∈ Λ := by
        have hm := Λ.nonempty.some_mem; rwa [Subsingleton.elim Λ.nonempty.some 0] at hm
      simp [h0Λ]
    · have hρ_pos : 0 < ρ := hρ.pos
      let α : ℝ := ρ ^ (-(1 : ℝ) / (d : ℝ)); have hα_pos : 0 < α := Real.rpow_pos_of_pos hρ_pos _
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hρα : ρ * α ^ d = 1 := by
        have hpow : α ^ d = ρ⁻¹ := by
          dsimp only [α]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, div_mul_cancel₀ _ hd_ne,
            Real.rpow_neg_one]
        rw [hpow, mul_inv_cancel₀ hρ_pos.ne']
      let C₀ : ℝ := 3 ^ (2 * d) * 4 * c * (d : ℝ) * (α + 2) ^ (d - 1)
      let N : ℕ := max 1 (Nat.ceil C₀); have hN_ge1 : 1 ≤ N := le_max_left 1 _
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
      have hC₀_le_N : C₀ ≤ (N : ℝ) :=
        (Nat.le_ceil C₀).trans (by exact_mod_cast le_max_right 1 (Nat.ceil C₀))
      let s : ℝ := (N : ℝ) * α; have hs_pos : 0 < s := mul_pos hN_pos hα_pos
      have hρs : ρ * s ^ d = (N : ℝ) ^ d := by
        calc ρ * s ^ d = (ρ * α ^ d) * (N : ℝ) ^ d := by dsimp only [s]; rw [mul_pow]; ring
          _ = (N : ℝ) ^ d := by rw [hρα, one_mul]
      have hB_le : 3 ^ (2 * d) * c * 4 * (d : ℝ) * (s + 2) ^ (d - 1) ≤ (N : ℝ) ^ d := by
        have hs2 : s + 2 ≤ (N : ℝ) * (α + 2) := by dsimp only [s]; nlinarith
        have hpow_le : (s + 2) ^ (d - 1) ≤ (N : ℝ) ^ (d - 1) * (α + 2) ^ (d - 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs2 (d - 1)
        have hNd : (N : ℝ) ^ d = (N : ℝ) * (N : ℝ) ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
        calc 3 ^ (2 * d) * c * 4 * (d : ℝ) * (s + 2) ^ (d - 1)
            ≤ 3 ^ (2 * d) * c * 4 * (d : ℝ) * ((N : ℝ) ^ (d - 1) * (α + 2) ^ (d - 1)) := by gcongr
          _ = C₀ * (N : ℝ) ^ (d - 1) := by dsimp only [C₀]; ring
          _ ≤ (N : ℝ) * (N : ℝ) ^ (d - 1) := by gcongr
          _ = (N : ℝ) ^ d := hNd.symm
      have htube_bound : ∀ (Z : Finset (Fin d → ℤ)) {m : ℝ} (_ : 0 ≤ m),
          ((Z.biUnion cubeNbhd \ Z).card : ℝ) ≤ 3 ^ d * m →
          c * volume.real (boundaryTube 1 (⋃ w ∈ Z, halfOpenCube s w)) ≤ m * (N : ℝ) ^ d := by
        intro Z m _ hm; have h1 := volumeReal_boundaryTube_biUnion_halfOpenCube_le hs_pos Z
        calc c * volume.real (boundaryTube 1 (⋃ w ∈ Z, halfOpenCube s w))
            ≤ c * (3 ^ d * (((Z.biUnion cubeNbhd \ Z).card : ℝ)) *
                4 * (d : ℝ) * (s + 2) ^ (d - 1)) := by gcongr
          _ ≤ c * (3 ^ d * (3 ^ d * m) * 4 * (d : ℝ) * (s + 2) ^ (d - 1)) := by gcongr
          _ = m * (3 ^ (2 * d) * c * 4 * (d : ℝ) * (s + 2) ^ (d - 1)) := by
              rw [pow_mul', sq]; ring
          _ ≤ m * (N : ℝ) ^ d := by gcongr
      let L_basis : Module.Basis (Fin d) ℝ (ESpace d) :=
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.unitsSMul (fun _ ↦ Units.mk0 α hα_pos.ne')
      let L_set : Set (ESpace d) := (Submodule.span ℤ (Set.range L_basis) : Set (ESpace d))
      have hL_lat : IsPointLattice L_set := ⟨L_basis, rfl⟩
      obtain ⟨L, hL_coe⟩ := hL_lat.exists_deloneSet
      let cand : (Fin d → ℤ) × Fin (N ^ d) → Finset ↥(Λ : Set (ESpace d)) := fun p ↦
        (DeloneSet.finite_inter Λ
          (isBounded_finset_biUnion (cubeNbhd p.1) fun w _ ↦ isBounded_halfOpenCube s w)
        ).toFinset.subtype (· ∈ Λ)
      have hmem_cand : ∀ (p : (Fin d → ℤ) × Fin (N ^ d)) (y : ↥(Λ : Set _)),
          y ∈ cand p ↔ y.1 ∈ ⋃ w ∈ cubeNbhd p.1, halfOpenCube s w := fun p y ↦ by simp [cand]
      have hHall1 : ∀ S : Finset ((Fin d → ℤ) × Fin (N ^ d)),
          S.card ≤ (S.biUnion cand).card := by
        intro S; rcases S.eq_empty_or_nonempty with rfl | hS_ne
        · simp
        · let Z : Finset (Fin d → ℤ) := S.image Prod.fst
          have hS_le : (S.card : ℝ) ≤ (Z.card : ℝ) * (N : ℝ) ^ d := by
            have hsub : S ⊆ Z ×ˢ Finset.univ := fun p hp ↦
              Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
            exact_mod_cast (by simpa using Finset.card_le_card hsub : S.card ≤ Z.card * N ^ d)
          let Z' : Finset (Fin d → ℤ) := Z.biUnion cubeNbhd
          have hZ_ssub : Z ⊂ Z' := cubeNbhd_ssubset_biUnion hd (hS_ne.image Prod.fst)
          have hZ'_sdiff : ((Z'.biUnion cubeNbhd \ Z').card : ℝ) ≤ 3 ^ d * ((Z' \ Z).card : ℝ) := by
            have hsub : Z'.biUnion cubeNbhd \ Z' ⊆ (Z' \ Z).biUnion cubeNbhd := by
              intro u hu; obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
              obtain ⟨w, hwZ', huw⟩ := Finset.mem_biUnion.mp hu1
              exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwZ',
                fun hwZ ↦ hu2 (Finset.mem_biUnion.mpr ⟨w, hwZ, huw⟩)⟩, huw⟩
            exact_mod_cast (Finset.card_le_card hsub).trans
              (Finset.card_biUnion_le.trans_eq (by simp [card_cubeNbhd, mul_comm]))
          let E' : Set (ESpace d) := ⋃ w ∈ Z', halfOpenCube s w
          have hE'_bd : IsBounded E' :=
            isBounded_finset_biUnion Z' fun w _ ↦ isBounded_halfOpenCube s w
          have hE'_meas : MeasurableSet E' :=
            Z'.measurableSet_biUnion fun w _ ↦ measurableSet_halfOpenCube s w
          have hZ'_card_split : (Z'.card : ℝ) = (Z.card : ℝ) + ((Z' \ Z).card : ℝ) := by
            exact_mod_cast (Finset.card_sdiff_add_card_eq_card hZ_ssub.le).symm.trans (add_comm _ _)
          have hE'_ncard : (Z.card : ℝ) * (N : ℝ) ^ d ≤ ((E' ∩ (Λ : Set _)).ncard : ℝ) := by
            have hd' := (abs_le.mp (hdisc E' hE'_bd hE'_meas)).1
            have ht' := htube_bound Z' (Nat.cast_nonneg _) hZ'_sdiff
            have hρE' : ρ * volume.real E' = (Z'.card : ℝ) * (N : ℝ) ^ d := by
              rw [volumeReal_biUnion_halfOpenCube hs_pos Z', ← mul_assoc,
                mul_comm ρ, mul_assoc, hρs]
            rw [hρE', hZ'_card_split] at hd'; linarith
          have hfinE' := DeloneSet.finite_inter Λ hE'_bd
          have hsub_bi : hfinE'.toFinset.subtype (· ∈ Λ) ⊆ S.biUnion cand := by
            intro y hy
            obtain ⟨w, hwZ', hyw⟩ := mem_iUnion₂.mp
              (hfinE'.mem_toFinset.mp (Finset.mem_subtype.mp hy)).1
            obtain ⟨z, hzZ, hw_nbhd⟩ := Finset.mem_biUnion.mp hwZ'
            obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hzZ
            exact Finset.mem_biUnion.mpr ⟨p, hpS, (hmem_cand p y).mpr
              (mem_iUnion₂.mpr ⟨w, hw_nbhd, hyw⟩)⟩
          have hcard_bi : ((E' ∩ (Λ : Set _)).ncard : ℝ) ≤ ((S.biUnion cand).card : ℝ) := by
            rw [Set.ncard_eq_toFinset_card _ hfinE']
            have hsub_eq : (hfinE'.toFinset.subtype (· ∈ Λ)).card = hfinE'.toFinset.card := by
              rw [Finset.card_subtype]; congr 1; ext x
              simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_inter_iff]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2⟩⟩
            exact_mod_cast hsub_eq ▸ Finset.card_le_card hsub_bi
          exact_mod_cast hS_le.trans (hE'_ncard.trans hcard_bi)
      let candRev : ↥(Λ : Set (ESpace d)) → Finset ((Fin d → ℤ) × Fin (N ^ d)) := fun y ↦
        (cubeNbhd (halfOpenFloor s y.1)) ×ˢ Finset.univ
      have hmem_candRev : ∀ (y : ↥(Λ : Set _)) (p : (Fin d → ℤ) × Fin (N ^ d)),
          p ∈ candRev y ↔ y ∈ cand p := by
        intro y p; rw [hmem_cand]
        simp only [candRev, Finset.mem_product, Finset.mem_univ, and_true]
        refine ⟨fun hp ↦ mem_iUnion₂.mpr ⟨halfOpenFloor s y.1, mem_cubeNbhd_symm hp,
          mem_halfOpenCube_halfOpenFloor hs_pos y.1⟩, fun hy ↦ ?_⟩
        obtain ⟨w, hw_nbhd, hyw⟩ := mem_iUnion₂.mp hy
        have hfloor : halfOpenFloor s y.1 = w := by
          by_contra hne; exact disjoint_left.mp (halfOpenCube_pairwiseDisjoint hs_pos hne)
            (mem_halfOpenCube_halfOpenFloor hs_pos y.1) hyw
        rw [hfloor]; exact mem_cubeNbhd_symm hw_nbhd
      have hHall2 : ∀ T : Finset ↥(Λ : Set (ESpace d)), T.card ≤ (T.biUnion candRev).card := by
        intro T; rcases T.eq_empty_or_nonempty with rfl | _
        · simp
        · let Z₀ : Finset (Fin d → ℤ) := T.image (fun y ↦ halfOpenFloor s y.1)
          let Z : Finset (Fin d → ℤ) := Z₀.biUnion cubeNbhd
          have hbi_eq : T.biUnion candRev = Z ×ˢ Finset.univ := by
            ext p; simp only [candRev, Z, Z₀, Finset.mem_biUnion, Finset.mem_product,
              Finset.mem_image, Finset.mem_univ, and_true]
            exact ⟨fun ⟨y, hyT, hp⟩ ↦ ⟨halfOpenFloor s y.1, ⟨y, hyT, rfl⟩, hp⟩,
              fun ⟨_, ⟨y, hyT, rfl⟩, hp⟩ ↦ ⟨y, hyT, hp⟩⟩
          let E₀ : Set (ESpace d) := ⋃ u ∈ Z₀, halfOpenCube s u
          have hE₀_bd : IsBounded E₀ :=
            isBounded_finset_biUnion Z₀ fun u _ ↦ isBounded_halfOpenCube s u
          have hE₀_meas : MeasurableSet E₀ :=
            Z₀.measurableSet_biUnion fun u _ ↦ measurableSet_halfOpenCube s u
          have hT_le_E₀ : (T.card : ℝ) ≤ ((E₀ ∩ (Λ : Set _)).ncard : ℝ) := by
            have hfin := DeloneSet.finite_inter Λ hE₀_bd
            have hsub : (T.image Subtype.val : Set (ESpace d)) ⊆ E₀ ∩ (Λ : Set _) := by
              intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx
              obtain ⟨y, hyT, rfl⟩ := hx
              exact ⟨mem_iUnion₂.mpr ⟨halfOpenFloor s y.1, Finset.mem_image.mpr ⟨y, hyT, rfl⟩,
                mem_halfOpenCube_halfOpenFloor hs_pos y.1⟩, y.2⟩
            rw [← Finset.card_image_of_injective T Subtype.val_injective, ← Set.ncard_coe_finset]
            exact_mod_cast Set.ncard_le_ncard hsub hfin
          have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
          have ht₀ := htube_bound Z₀ (Nat.cast_nonneg _)
            (by nlinarith : ((Z \ Z₀).card : ℝ) ≤ 3 ^ d * ((Z \ Z₀).card : ℝ))
          have hZ_card_split : (Z.card : ℝ) = (Z₀.card : ℝ) + ((Z \ Z₀).card : ℝ) := by
            have hsubZ : Z₀ ⊆ Z := fun u hu ↦ Finset.mem_biUnion.mpr ⟨u, hu, self_mem_cubeNbhd u⟩
            exact_mod_cast (Finset.card_sdiff_add_card_eq_card hsubZ).symm.trans (add_comm _ _)
          have hE₀_upper : ((E₀ ∩ (Λ : Set _)).ncard : ℝ) ≤ (Z.card : ℝ) * (N : ℝ) ^ d := by
            have hd₀ := (abs_le.mp (hdisc E₀ hE₀_bd hE₀_meas)).2
            have hρE₀ : ρ * volume.real E₀ = (Z₀.card : ℝ) * (N : ℝ) ^ d := by
              rw [volumeReal_biUnion_halfOpenCube hs_pos Z₀, ← mul_assoc,
                mul_comm ρ, mul_assoc, hρs]
            rw [hρE₀] at hd₀; rw [hZ_card_split]; linarith
          have hbi_real : ((T.biUnion candRev).card : ℝ) = (Z.card : ℝ) * (N : ℝ) ^ d := by
            rw [hbi_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; rfl
          exact_mod_cast hT_le_E₀.trans (hE₀_upper.trans_eq hbi_real.symm)
      obtain ⟨φ₁, hφ₁_inj, hφ₁_mem⟩ := exists_injective_of_hall cand hHall1
      obtain ⟨φ₂, hφ₂_inj, hφ₂_mem⟩ := exists_injective_of_hall candRev hHall2
      obtain ⟨ψ, hψ_bij, hψ_rel⟩ := Function.Embedding.schroeder_bernstein_of_rel
        hφ₁_inj hφ₂_inj
        (fun (p : (Fin d → ℤ) × Fin (N ^ d)) (y : ↥(Λ : Set (ESpace d))) ↦ y ∈ cand p)
        hφ₁_mem (fun y ↦ (hmem_candRev y (φ₂ y)).mp (hφ₂_mem y))
      have hL_range : ∀ x : ↥(L : Set (ESpace d)), (x : ESpace d) ∈ Set.range (latPt L_basis) :=
        fun x ↦ by
          rw [range_latPt_eq_span]; change (x : ESpace d) ∈ L_set; rw [← hL_coe]; exact x.2
      let latEquiv : (Fin d → ℤ) ≃ ↥(L : Set (ESpace d)) :=
        { toFun := fun w ↦ ⟨latPt L_basis w, by rw [hL_coe]; exact latPt_mem_span L_basis w⟩
          invFun := fun x ↦ (hL_range x).choose
          left_inv := fun w ↦ latPt_injective L_basis (hL_range _).choose_spec
          right_inv := fun x ↦ Subtype.ext (hL_range x).choose_spec }
      let e_final :=
        ((Equiv.ofBijective ψ hψ_bij).symm.trans (superGridEquiv d N hN_ge1)).trans latEquiv
      refine ⟨L, hL_coe ▸ hL_lat, e_final, Real.sqrt d * (2 * s), fun y ↦ ?_⟩
      let p := (Equiv.ofBijective ψ hψ_bij).symm y
      have hp_rel : y ∈ cand p := by
        have hψp : ψ p = y := (Equiv.ofBijective ψ hψ_bij).apply_symm_apply y
        simpa [hψp] using hψ_rel p
      obtain ⟨w, hw_nbhd, hyw⟩ := mem_iUnion₂.mp ((hmem_cand p y).mp hp_rel)
      let u := superGridEquiv d N hN_ge1 p
      have hlat_coord : ∀ i : Fin d, (latPt L_basis u) i = (u i : ℝ) * α := fun i ↦ by
        dsimp only [latPt, L_basis]; rw [Module.Basis.equivFun_symm_apply]
        simp [Module.Basis.unitsSMul_apply, EuclideanSpace.basisFun_apply,
          Pi.single_apply, mul_comm]
      have hu_bounds : ∀ i : Fin d,
          (p.1 i : ℝ) * s ≤ (u i : ℝ) * α ∧ (u i : ℝ) * α ≤ ((p.1 i : ℝ) + 1) * s := fun i ↦ by
        let r_digit : Fin d → Fin N := (Fintype.equivFinOfCardEq (by simp)).symm p.2
        have _hr0 : (0 : ℝ) ≤ (r_digit i : ℕ) := Nat.cast_nonneg _
        have hrN : ((r_digit i : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (r_digit i).isLt.le
        have hu_real : (u i : ℝ) * α = (p.1 i : ℝ) * s + ((r_digit i : ℕ) : ℝ) * α := by
          change (((N : ℤ) * p.1 i + (r_digit i : ℤ) : ℤ) : ℝ) * α = _
          push_cast; dsimp only [s]; ring
        rw [hu_real]; dsimp only [s]; exact ⟨by nlinarith, by nlinarith⟩
      have hcoord_diff : ∀ i : Fin d, (y.1 i - (latPt L_basis u) i) ^ 2 ≤ (2 * s) ^ 2 := fun i ↦ by
        have hwi := (mem_cubeNbhd_iff.mp hw_nbhd) i; have hyi := hyw i; have hui := hu_bounds i
        have hw1 : ((p.1 i : ℝ) - 1) ≤ (w i : ℝ) := by exact_mod_cast hwi.1
        have hw2 : (w i : ℝ) ≤ (p.1 i : ℝ) + 1 := by exact_mod_cast hwi.2
        have habs : |y.1 i - (latPt L_basis u) i| ≤ 2 * s := by
          rw [hlat_coord i, abs_le]; exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsum : ∑ i : Fin d, dist (y.1 i) ((latPt L_basis u) i) ^ 2 ≤ (d : ℝ) * (2 * s) ^ 2 := by
        calc ∑ i : Fin d, dist (y.1 i) ((latPt L_basis u) i) ^ 2
            = ∑ i : Fin d, (y.1 i - (latPt L_basis u) i) ^ 2 := by simp [Real.dist_eq, sq_abs]
          _ ≤ ∑ _ : Fin d, (2 * s) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord_diff i
          _ = (d : ℝ) * (2 * s) ^ 2 := by simp
      change dist y.1 (latPt L_basis u) ≤ Real.sqrt d * (2 * s)
      rw [EuclideanSpace.dist_eq]
      calc Real.sqrt (∑ i : Fin d, dist (y.1 i) ((latPt L_basis u) i) ^ 2)
          ≤ Real.sqrt ((d : ℝ) * (2 * s) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt d * (2 * s) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]

end Laczkovich

end PaperLib.Delone
