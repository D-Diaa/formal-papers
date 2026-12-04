module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.CStarAlgebra.Hom

import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology

/-!
# Near Inclusions in Normed Algebras and Von Neumann Algebras

This module develops Christensen's $\varepsilon$-near inclusion relation $A \subset_\varepsilon B$
on seminormed additive groups, normed spaces, $C^*$-algebras, and concrete von Neumann algebras on
a complex Hilbert space $H$.

## Main declarations

* **Near-inclusion predicates** (`namespace VonNeumannAlgebra`):
  `VonNeumannAlgebra.IsNearMem`, `VonNeumannAlgebra.IsNearSubset`.
* **Normed-space and $C^*$-algebraic stability**:
  `VonNeumannAlgebra.IsNearMem.of_mem`, `VonNeumannAlgebra.IsNearMem.zero`,
  `VonNeumannAlgebra.IsNearMem.mono_eps`, `VonNeumannAlgebra.IsNearMem.mono_set`,
  `VonNeumannAlgebra.IsNearMem.smul`, `VonNeumannAlgebra.IsNearMem.trans`,
  `VonNeumannAlgebra.IsNearSubset.trans`, `VonNeumannAlgebra.IsNearSubset.image_linearIsometry`,
  `VonNeumannAlgebra.isNearSubset_conj_unitary_iff`,
  `VonNeumannAlgebra.IsNearSubset.image_starAlgHom`.
* **Commutator estimates**:
  `VonNeumannAlgebra.norm_commutator_le_of_isNearMem_centralizer`,
  `VonNeumannAlgebra.norm_commutator_le_of_isNearMem_commutant`,
  `VonNeumannAlgebra.norm_commutator_le_of_isNearSubset_centralizer`,
  `VonNeumannAlgebra.norm_commutator_le_of_isNearSubset_commutant`.
* **Weak-operator infimum attainment and Kaplansky transfer**:
  `VonNeumannAlgebra.isNearMem_centralizer_of_forall_add`,
  `VonNeumannAlgebra.isNearMem_vonNeumannAlgebra_of_forall_add`,
  `VonNeumannAlgebra.isNearMem_vonNeumannAlgebra_iff_iInf`,
  `VonNeumannAlgebra.exists_norm_sub_eq_iInf_vonNeumannAlgebra`,
  `VonNeumannAlgebra.IsNearSubset.closure_left`,
  `VonNeumannAlgebra.IsNearSubset.closure_left_vonNeumann`,
  `VonNeumannAlgebra.IsNearSubset.adjoin_vonNeumann`.
* **Concrete witnesses on `EuclideanSpace ℂ (Fin 2)`**:
  `VonNeumannAlgebra.exists_isNearMem_and_not_isNearMem_diagVonNeumannAlgebra`,
  `VonNeumannAlgebra.isNearSubset_top_diagVonNeumannAlgebra_one`,
  `VonNeumannAlgebra.not_isNearSubset_top_diagVonNeumannAlgebra_of_lt_one`,
  `VonNeumannAlgebra.exists_commutator_bound_witness_diagVonNeumannAlgebra`.
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct Pointwise

namespace VonNeumannAlgebra

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-! ### Definitions and Basic Properties in Seminormed Groups -/

/-- An element `a : E` is `ε`-near to a set `B : Set E` if there exists `b ∈ B` such that
`‖a - b‖ ≤ ε * ‖a‖`. -/
def IsNearMem (a : E) (ε : ℝ) (B : Set E) : Prop :=
  ∃ b ∈ B, ‖a - b‖ ≤ ε * ‖a‖

/-- Definitional unfolding of `VonNeumannAlgebra.IsNearMem`. -/
theorem isNearMem_def (a : E) (ε : ℝ) (B : Set E) :
    IsNearMem a ε B = (∃ b ∈ B, ‖a - b‖ ≤ ε * ‖a‖) := by rfl

/-- An element `a : E` is `ε`-near to `B` iff there exists `b ∈ B` with `‖a - b‖ ≤ ε * ‖a‖`. -/
@[simp, grind =]
theorem isNearMem_iff {a : E} {ε : ℝ} {B : Set E} :
    IsNearMem a ε B ↔ ∃ b ∈ B, ‖a - b‖ ≤ ε * ‖a‖ := by rfl

/-- A set `A : Set E` is `ε`-nearly contained in `B : Set E` if every `a ∈ A` satisfies
`IsNearMem a ε B`. -/
def IsNearSubset (A B : Set E) (ε : ℝ) : Prop :=
  ∀ a ∈ A, IsNearMem a ε B

/-- Definitional unfolding of `VonNeumannAlgebra.IsNearSubset`. -/
theorem isNearSubset_def (A B : Set E) (ε : ℝ) :
    IsNearSubset A B ε = (∀ a ∈ A, IsNearMem a ε B) := by rfl

/-- A set `A` is `ε`-nearly contained in `B` iff every `a ∈ A` lies within distance `ε * ‖a‖`
of some element of `B`. -/
@[simp, grind =]
theorem isNearSubset_iff {A B : Set E} {ε : ℝ} :
    IsNearSubset A B ε ↔ ∀ a ∈ A, ∃ b ∈ B, ‖a - b‖ ≤ ε * ‖a‖ := by rfl

/-- Reformulation of `IsNearSubset A B ε` in terms of `IsNearMem`. -/
theorem isNearSubset_iff_forall_isNearMem {A B : Set E} {ε : ℝ} :
    IsNearSubset A B ε ↔ ∀ a ∈ A, IsNearMem a ε B := by rfl

/-- Every element of `B` is `ε`-near to `B` whenever `0 ≤ ε`. -/
theorem IsNearMem.of_mem {a : E} {ε : ℝ} {B : Set E} (ha : a ∈ B) (hε : 0 ≤ ε) :
    IsNearMem a ε B :=
  ⟨a, ha, by simpa using mul_nonneg hε (norm_nonneg a)⟩

/-- Whenever `0 ∈ B`, the zero element is `ε`-near to `B` for every real `ε`. -/
theorem IsNearMem.zero {ε : ℝ} {B : Set E} (h0 : (0 : E) ∈ B) : IsNearMem (0 : E) ε B :=
  ⟨0, h0, by simp⟩

/-- Whenever `0 ∈ B`, every element `a : E` is `1`-near to `B`. -/
theorem IsNearMem.one {a : E} {B : Set E} (h0 : (0 : E) ∈ B) : IsNearMem a 1 B :=
  ⟨0, h0, by simp⟩

/-- Monotonicity of `IsNearMem` in the tolerance parameter `ε`. -/
theorem IsNearMem.mono_eps {a : E} {ε₁ ε₂ : ℝ} {B : Set E}
    (hε : ε₁ ≤ ε₂) (h : IsNearMem a ε₁ B) : IsNearMem a ε₂ B := by
  rcases h with ⟨b, hb, hnorm⟩
  exact ⟨b, hb, hnorm.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg a))⟩

/-- Monotonicity of `IsNearMem` in the target set `B`. -/
theorem IsNearMem.mono_set {a : E} {ε : ℝ} {B₁ B₂ : Set E}
    (hB : B₁ ⊆ B₂) (h : IsNearMem a ε B₁) : IsNearMem a ε B₂ := by
  rcases h with ⟨b, hb, hnorm⟩
  exact ⟨b, hB hb, hnorm⟩

/-- Scalar invariance of `IsNearMem` under any scalar action preserving the target set. -/
theorem IsNearMem.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {a : E} {ε : ℝ} {B : Set E} (h : IsNearMem a ε B)
    (c : 𝕜) (hB : ∀ b ∈ B, c • b ∈ B) : IsNearMem (c • a) ε B := by
  rcases h with ⟨b, hb, hnorm⟩
  refine ⟨c • b, hB b hb, ?_⟩
  rw [← smul_sub, norm_smul, norm_smul]
  calc ‖c‖ * ‖a - b‖ ≤ ‖c‖ * (ε * ‖a‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg c)
    _ = ε * (‖c‖ * ‖a‖) := by ring

/-- Scalar invariance of `IsNearMem` when the target is a submodule. -/
theorem IsNearMem.smul_submodule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {a : E} {ε : ℝ} {N : Submodule 𝕜 E} (h : IsNearMem a ε (N : Set E)) (c : 𝕜) :
    IsNearMem (c • a) ε (N : Set E) :=
  h.smul c fun _ hb ↦ N.smul_mem c hb

/-- Scalar invariance of `IsNearMem` when the target is a unital `⋆`-subalgebra. -/
theorem IsNearMem.smul_starSubalgebra {𝕜 A : Type*} [NormedField 𝕜] [StarRing 𝕜]
    [SeminormedRing A] [StarRing A] [NormedAlgebra 𝕜 A] [StarModule 𝕜 A] {a : A} {ε : ℝ}
    {S : StarSubalgebra 𝕜 A} (h : IsNearMem a ε (S : Set A)) (c : 𝕜) :
    IsNearMem (c • a) ε (S : Set A) :=
  h.smul c fun _ hb ↦ SMulMemClass.smul_mem c hb

/-- Exact inclusion implies `ε`-near inclusion whenever `0 ≤ ε`. -/
theorem IsNearSubset.of_subset {A B : Set E} {ε : ℝ} (hAB : A ⊆ B) (hε : 0 ≤ ε) :
    IsNearSubset A B ε :=
  fun _ ha ↦ IsNearMem.of_mem (hAB ha) hε

/-- Reflexivity of `ε`-near inclusion for `0 ≤ ε`. -/
theorem IsNearSubset.refl (A : Set E) {ε : ℝ} (hε : 0 ≤ ε) : IsNearSubset A A ε :=
  IsNearSubset.of_subset Set.Subset.rfl hε

/-- The empty set is `ε`-nearly contained in every set for every real `ε`. -/
theorem isNearSubset_empty (B : Set E) (ε : ℝ) : IsNearSubset ∅ B ε := by
  simp

/-- Singleton near inclusion reduces to `IsNearMem`. -/
theorem isNearSubset_singleton_iff {a : E} {B : Set E} {ε : ℝ} :
    IsNearSubset {a} B ε ↔ IsNearMem a ε B := by
  rw [isNearSubset_iff_forall_isNearMem]
  simp

/-- Whenever `0 ∈ B`, every set `A` is `1`-nearly contained in `B`. -/
theorem IsNearSubset.one_of_zero_mem (A : Set E) {B : Set E} (h0 : (0 : E) ∈ B) :
    IsNearSubset A B 1 :=
  fun _ _ ↦ IsNearMem.one h0

/-- Monotonicity of `IsNearSubset` in the tolerance parameter `ε`. -/
theorem IsNearSubset.mono_eps {A B : Set E} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (h : IsNearSubset A B ε₁) : IsNearSubset A B ε₂ :=
  fun a ha ↦ (isNearSubset_iff_forall_isNearMem.mp h a ha).mono_eps hε

/-- Antitonicity of `IsNearSubset` in the left set `A`. -/
theorem IsNearSubset.mono_left {A₁ A₂ B : Set E} {ε : ℝ}
    (hA : A₁ ⊆ A₂) (h : IsNearSubset A₂ B ε) : IsNearSubset A₁ B ε :=
  fun a ha ↦ isNearSubset_iff_forall_isNearMem.mp h a (hA ha)

/-- Monotonicity of `IsNearSubset` in the right set `B`. -/
theorem IsNearSubset.mono_right {A B₁ B₂ : Set E} {ε : ℝ}
    (hB : B₁ ⊆ B₂) (h : IsNearSubset A B₁ ε) : IsNearSubset A B₂ ε :=
  fun a ha ↦ (isNearSubset_iff_forall_isNearMem.mp h a ha).mono_set hB

/-- Finite unions preserve `IsNearSubset` on the left. -/
theorem IsNearSubset.union {A₁ A₂ B : Set E} {ε : ℝ}
    (h₁ : IsNearSubset A₁ B ε) (h₂ : IsNearSubset A₂ B ε) : IsNearSubset (A₁ ∪ A₂) B ε := by
  rintro a (ha | ha)
  · exact isNearSubset_iff_forall_isNearMem.mp h₁ a ha
  · exact isNearSubset_iff_forall_isNearMem.mp h₂ a ha

/-- Triangle-type transitivity for `IsNearMem` along an `ε₂`-near inclusion. -/
theorem IsNearMem.trans {a : E} {ε₁ ε₂ : ℝ} {B C : Set E}
    (h₁ : IsNearMem a ε₁ B) (h₂ : IsNearSubset B C ε₂) (hε₂ : 0 ≤ ε₂) :
    IsNearMem a (ε₁ + ε₂ + ε₁ * ε₂) C := by
  rcases h₁ with ⟨b, hb, hnorm₁⟩
  rcases isNearSubset_iff_forall_isNearMem.mp h₂ b hb with ⟨c, hc, hnorm₂⟩
  refine ⟨c, hc, ?_⟩
  have hb_norm : ‖b‖ ≤ (1 + ε₁) * ‖a‖ := by
    calc ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le a (a - b)
      _ ≤ ‖a‖ + ε₁ * ‖a‖ := add_le_add_right hnorm₁ ‖a‖
      _ = (1 + ε₁) * ‖a‖ := by ring
  calc ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := norm_sub_le_norm_sub_add_norm_sub a b c
    _ ≤ ε₁ * ‖a‖ + ε₂ * ‖b‖ := add_le_add hnorm₁ hnorm₂
    _ ≤ ε₁ * ‖a‖ + ε₂ * ((1 + ε₁) * ‖a‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hb_norm hε₂) _
    _ = (ε₁ + ε₂ + ε₁ * ε₂) * ‖a‖ := by ring

/-- Multiplicative-error transitivity of `IsNearSubset`:
`A ⊂_{ε₁} B` and `B ⊂_{ε₂} C` imply `A ⊂_{ε₁ + ε₂ + ε₁ ε₂} C` for `0 ≤ ε₂`. -/
theorem IsNearSubset.trans {A B C : Set E} {ε₁ ε₂ : ℝ}
    (h₁ : IsNearSubset A B ε₁) (h₂ : IsNearSubset B C ε₂) (hε₂ : 0 ≤ ε₂) :
    IsNearSubset A C (ε₁ + ε₂ + ε₁ * ε₂) :=
  fun a ha ↦ (isNearSubset_iff_forall_isNearMem.mp h₁ a ha).trans h₂ hε₂

/-- For any `a ∈ closure A`, `a` can be approximated within `ε * ‖a‖ + δ` by elements of `B`
whenever `IsNearSubset A B ε`, `0 ≤ ε`, and `0 < δ`. -/
theorem IsNearSubset.exists_norm_sub_le_add_of_mem_closure {A B : Set E} {ε : ℝ}
    (h : IsNearSubset A B ε) (hε : 0 ≤ ε) {a : E} (ha : a ∈ closure A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ B, ‖a - b‖ ≤ ε * ‖a‖ + δ := by
  have hpos : 0 < δ / (1 + ε) := div_pos hδ (by linarith)
  obtain ⟨a', ha', hdist⟩ := Metric.mem_closure_iff.mp ha (δ / (1 + ε)) hpos
  rw [dist_eq_norm] at hdist
  obtain ⟨b, hb, hnorm⟩ := isNearSubset_iff_forall_isNearMem.mp h a' ha'
  refine ⟨b, hb, ?_⟩
  have ha'_norm : ‖a'‖ ≤ ‖a‖ + ‖a - a'‖ := by
    calc ‖a'‖ = ‖a - (a - a')‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - a'‖ := norm_sub_le _ _
  calc ‖a - b‖ ≤ ‖a - a'‖ + ‖a' - b‖ := norm_sub_le_norm_sub_add_norm_sub a a' b
    _ ≤ ‖a - a'‖ + ε * ‖a'‖ := by gcongr
    _ ≤ ‖a - a'‖ + ε * (‖a‖ + ‖a - a'‖) := by gcongr
    _ = ε * ‖a‖ + (1 + ε) * ‖a - a'‖ := by ring
    _ ≤ ε * ‖a‖ + (1 + ε) * (δ / (1 + ε)) := by gcongr
    _ = ε * ‖a‖ + δ := by
      rw [mul_div_cancel₀ _ (by linarith : (1 + ε) ≠ 0)]

/-- Norm-closure stability on the left in any seminormed additive group, at the cost of an
arbitrary slack `δ > 0` when `0 ∈ B`. -/
theorem IsNearSubset.closure_left {A B : Set E} {ε : ℝ}
    (h : IsNearSubset A B ε) (hε : 0 ≤ ε) (h0 : (0 : E) ∈ B) {δ : ℝ} (hδ : 0 < δ) :
    IsNearSubset (closure A) B (ε + δ) := by
  intro a ha
  by_cases ha0 : ‖a‖ = 0
  · refine ⟨0, h0, ?_⟩
    simp [ha0]
  · have hpos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
    obtain ⟨b, hb, hnorm⟩ := h.exists_norm_sub_le_add_of_mem_closure hε ha (mul_pos hδ hpos)
    refine ⟨b, hb, ?_⟩
    linarith

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- In a normed additive group, `0`-near membership reduces to exact membership. -/
theorem isNearMem_zero_iff {a : E} {B : Set E} : IsNearMem a 0 B ↔ a ∈ B := by
  constructor
  · rintro ⟨b, hb, hnorm⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    rwa [hnorm]
  · intro ha
    exact IsNearMem.of_mem ha le_rfl

/-- In a normed additive group, `0`-near inclusion reduces to exact set inclusion. -/
theorem isNearSubset_zero_iff {A B : Set E} : IsNearSubset A B 0 ↔ A ⊆ B := by
  simp [sub_eq_zero, Set.subset_def]

end Normed

/-! ### Isometric Pushforwards, Unitary Conjugation, and C⋆-Monomorphisms -/

section Maps

/-- An additive norm-preserving map preserves `IsNearMem`. -/
theorem IsNearMem.map_isometry_zero {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) {a : E} {ε : ℝ} {B : Set E}
    (h : IsNearMem a ε B) : IsNearMem (f a) ε (f '' B) := by
  rcases h with ⟨b, hb, hnorm⟩
  refine ⟨f b, ⟨b, hb, rfl⟩, ?_⟩
  rw [← dist_eq_norm, hf.dist_eq, dist_eq_norm]
  have hfa : ‖f a‖ = ‖a‖ := by
    rw [← dist_zero_right (f a), ← hf0, hf.dist_eq, dist_zero_right]
  rwa [hfa]

/-- An additive norm-preserving map preserves `IsNearSubset`. -/
theorem IsNearSubset.image_isometry_zero {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) {A B : Set E} {ε : ℝ}
    (h : IsNearSubset A B ε) : IsNearSubset (f '' A) (f '' B) ε := by
  rintro _ ⟨a, ha, rfl⟩
  exact (isNearSubset_iff_forall_isNearMem.mp h a ha).map_isometry_zero hf hf0

/-- Linear isometries characterize `IsNearMem` of their images. -/
theorem isNearMem_map_linearIsometry_iff {𝕜₁ 𝕜₂ E F : Type*}
    [Semiring 𝕜₁] [Semiring 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module 𝕜₁ E] [Module 𝕜₂ F]
    (f : E →ₛₗᵢ[σ] F) {a : E} {ε : ℝ} {B : Set E} :
    IsNearMem (f a) ε (f '' B) ↔ IsNearMem a ε B := by
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hnorm⟩
    refine ⟨b, hb, ?_⟩
    simpa [← map_sub, f.norm_map] using hnorm
  · intro h
    exact h.map_isometry_zero f.isometry (map_zero f)

/-- Linear isometries preserve `IsNearMem`. -/
theorem IsNearMem.map_linearIsometry {𝕜₁ 𝕜₂ E F : Type*}
    [Semiring 𝕜₁] [Semiring 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module 𝕜₁ E] [Module 𝕜₂ F]
    (f : E →ₛₗᵢ[σ] F) {a : E} {ε : ℝ} {B : Set E} (h : IsNearMem a ε B) :
    IsNearMem (f a) ε (f '' B) :=
  (isNearMem_map_linearIsometry_iff f).mpr h

/-- Linear isometries preserve and reflect `IsNearSubset`. -/
theorem isNearSubset_image_linearIsometry_iff {𝕜₁ 𝕜₂ E F : Type*}
    [Semiring 𝕜₁] [Semiring 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module 𝕜₁ E] [Module 𝕜₂ F]
    (f : E →ₛₗᵢ[σ] F) {A B : Set E} {ε : ℝ} :
    IsNearSubset (f '' A) (f '' B) ε ↔ IsNearSubset A B ε := by
  simp only [isNearSubset_iff_forall_isNearMem, Set.forall_mem_image,
    isNearMem_map_linearIsometry_iff]

/-- Linear isometries preserve `IsNearSubset`. -/
theorem IsNearSubset.image_linearIsometry {𝕜₁ 𝕜₂ E F : Type*}
    [Semiring 𝕜₁] [Semiring 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module 𝕜₁ E] [Module 𝕜₂ F]
    (f : E →ₛₗᵢ[σ] F) {A B : Set E} {ε : ℝ} (h : IsNearSubset A B ε) :
    IsNearSubset (f '' A) (f '' B) ε :=
  (isNearSubset_image_linearIsometry_iff f).mpr h

private lemma norm_conj_unitary {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (u : unitary A) (x : A) : ‖(u : A) * x * star (u : A)‖ = ‖x‖ := by
  have hu_star : star (u : A) = ((star u : unitary A) : A) := rfl
  rw [hu_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- Unitary conjugation in a $C^*$-ring preserves and reflects `IsNearMem`. -/
theorem isNearMem_conj_unitary_iff {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (u : unitary A) {a : A} {ε : ℝ} {B : Set A} :
    IsNearMem ((u : A) * a * star (u : A)) ε
        ((fun x : A ↦ (u : A) * x * star (u : A)) '' B) ↔
      IsNearMem a ε B := by
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hnorm⟩
    refine ⟨b, hb, ?_⟩
    have hsub : (u : A) * a * star (u : A) - (u : A) * b * star (u : A) =
        (u : A) * (a - b) * star (u : A) := by
      simp [mul_sub, sub_mul]
    rw [hsub, norm_conj_unitary, norm_conj_unitary] at hnorm
    exact hnorm
  · rintro ⟨b, hb, hnorm⟩
    refine ⟨(u : A) * b * star (u : A), ⟨b, hb, rfl⟩, ?_⟩
    have hsub : (u : A) * a * star (u : A) - (u : A) * b * star (u : A) =
        (u : A) * (a - b) * star (u : A) := by
      simp [mul_sub, sub_mul]
    rw [hsub, norm_conj_unitary, norm_conj_unitary]
    exact hnorm

/-- Unitary conjugation in a $C^*$-ring preserves `IsNearMem` into an invariant set `B`. -/
theorem IsNearMem.conj_unitary_mem {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (u : unitary A) {a : A} {ε : ℝ} {B : Set A}
    (hB : ∀ b ∈ B, (u : A) * b * star (u : A) ∈ B) (h : IsNearMem a ε B) :
    IsNearMem ((u : A) * a * star (u : A)) ε B :=
  ((isNearMem_conj_unitary_iff u).mpr h).mono_set (by rintro _ ⟨b, hb, rfl⟩; exact hB b hb)

/-- Unitary conjugation in a $C^*$-ring preserves and reflects `IsNearSubset`. -/
theorem isNearSubset_conj_unitary_iff {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (u : unitary A) {S T : Set A} {ε : ℝ} :
    IsNearSubset ((fun x : A ↦ (u : A) * x * star (u : A)) '' S)
        ((fun x : A ↦ (u : A) * x * star (u : A)) '' T) ε ↔
      IsNearSubset S T ε := by
  simp only [isNearSubset_iff_forall_isNearMem, Set.forall_mem_image, isNearMem_conj_unitary_iff]

/-- Unitary conjugation in a $C^*$-ring preserves `IsNearSubset`. -/
theorem IsNearSubset.conj_unitary {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (u : unitary A) {S T : Set A} {ε : ℝ} (h : IsNearSubset S T ε) :
    IsNearSubset ((fun x : A ↦ (u : A) * x * star (u : A)) '' S)
      ((fun x : A ↦ (u : A) * x * star (u : A)) '' T) ε :=
  (isNearSubset_conj_unitary_iff u).mpr h

/-- Injective `⋆`-homomorphisms between complex $C^*$-algebras preserve and reflect
`IsNearMem`. -/
theorem isNearMem_map_starAlgHom_iff {F A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (φ : F) (hφ : Function.Injective φ) {a : A} {ε : ℝ} {T : Set A} :
    IsNearMem (φ a) ε (φ '' T) ↔ IsNearMem a ε T := by
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hnorm⟩
    refine ⟨b, hb, ?_⟩
    simpa [← map_sub, NonUnitalStarAlgHom.norm_map φ hφ] using hnorm
  · intro h
    exact h.map_isometry_zero (NonUnitalStarAlgHom.isometry φ hφ) (map_zero φ)

/-- Injective `⋆`-homomorphisms between complex $C^*$-algebras preserve `IsNearMem`. -/
theorem IsNearMem.map_starAlgHom {F A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (φ : F) (hφ : Function.Injective φ) {a : A} {ε : ℝ} {T : Set A} (h : IsNearMem a ε T) :
    IsNearMem (φ a) ε (φ '' T) :=
  (isNearMem_map_starAlgHom_iff φ hφ).mpr h

/-- Injective `⋆`-homomorphisms between complex $C^*$-algebras preserve and reflect
`IsNearSubset`. -/
theorem isNearSubset_image_starAlgHom_iff {F A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (φ : F) (hφ : Function.Injective φ) {S T : Set A} {ε : ℝ} :
    IsNearSubset (φ '' S) (φ '' T) ε ↔ IsNearSubset S T ε := by
  simp only [isNearSubset_iff_forall_isNearMem, Set.forall_mem_image,
    isNearMem_map_starAlgHom_iff φ hφ]

/-- Injective `⋆`-homomorphisms between complex $C^*$-algebras preserve `IsNearSubset`. -/
theorem IsNearSubset.image_starAlgHom {F A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (φ : F) (hφ : Function.Injective φ) {S T : Set A} {ε : ℝ} (h : IsNearSubset S T ε) :
    IsNearSubset (φ '' S) (φ '' T) ε :=
  (isNearSubset_image_starAlgHom_iff φ hφ).mpr h

end Maps

/-! ### Commutator Bounds from Near Inclusion in Centralizers and Commutants -/

section Commutator

/-- If `x` is `ε`-near to the centralizer `B.centralizer` in a non-unital seminormed ring `A`,
then `‖x * b - b * x‖ ≤ 2 * ε * ‖x‖ * ‖b‖` for every `b ∈ B`. -/
theorem norm_commutator_le_of_isNearMem_centralizer {A : Type*} [NonUnitalSeminormedRing A]
    {x : A} {ε : ℝ} {B : Set A} (hx : IsNearMem x ε B.centralizer) :
    ∀ b ∈ B, ‖x * b - b * x‖ ≤ 2 * ε * ‖x‖ * ‖b‖ := by
  intro b hb
  rcases hx with ⟨c, hc, hnorm⟩
  have hcomm : b * c = c * b := Set.mem_centralizer_iff.mp hc b hb
  have hdiff : x * b - b * x = (x - c) * b - b * (x - c) := by
    rw [sub_mul, mul_sub, hcomm]
    abel
  rw [hdiff]
  calc ‖(x - c) * b - b * (x - c)‖
      ≤ ‖(x - c) * b‖ + ‖b * (x - c)‖ := norm_sub_le _ _
    _ ≤ ‖x - c‖ * ‖b‖ + ‖b‖ * ‖x - c‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖x - c‖ * ‖b‖ := by ring
    _ ≤ 2 * (ε * ‖x‖) * ‖b‖ := by gcongr
    _ = 2 * ε * ‖x‖ * ‖b‖ := by ring

/-- If `S` is `ε`-nearly contained in `B.centralizer`, then `‖a * b - b * a‖ ≤ 2 * ε * ‖a‖ * ‖b‖`
for all `a ∈ S` and `b ∈ B`. -/
theorem norm_commutator_le_of_isNearSubset_centralizer {A : Type*} [NonUnitalSeminormedRing A]
    {S B : Set A} {ε : ℝ} (hS : IsNearSubset S B.centralizer ε) :
    ∀ a ∈ S, ∀ b ∈ B, ‖a * b - b * a‖ ≤ 2 * ε * ‖a‖ * ‖b‖ :=
  fun a ha ↦ norm_commutator_le_of_isNearMem_centralizer
    (isNearSubset_iff_forall_isNearMem.mp hS a ha)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `x : H →L[ℂ] H` is `ε`-near to `M.commutant` for a concrete von Neumann algebra `M`, then
`‖x * b - b * x‖ ≤ 2 * ε * ‖x‖ * ‖b‖` for every `b ∈ M`. -/
theorem norm_commutator_le_of_isNearMem_commutant {M : VonNeumannAlgebra H}
    {x : H →L[ℂ] H} {ε : ℝ} (hx : IsNearMem x ε (M.commutant : Set (H →L[ℂ] H))) :
    ∀ b ∈ M, ‖x * b - b * x‖ ≤ 2 * ε * ‖x‖ * ‖b‖ := by
  rw [M.coe_commutant] at hx
  exact norm_commutator_le_of_isNearMem_centralizer hx

/-- If `S : Set (H →L[ℂ] H)` is `ε`-nearly contained in `M.commutant`, then
`‖a * b - b * a‖ ≤ 2 * ε * ‖a‖ * ‖b‖` for all `a ∈ S` and `b ∈ M`. -/
theorem norm_commutator_le_of_isNearSubset_commutant {M : VonNeumannAlgebra H}
    {S : Set (H →L[ℂ] H)} {ε : ℝ} (hS : IsNearSubset S (M.commutant : Set (H →L[ℂ] H)) ε) :
    ∀ a ∈ S, ∀ b ∈ M, ‖a * b - b * a‖ ≤ 2 * ε * ‖a‖ * ‖b‖ :=
  fun a ha ↦ norm_commutator_le_of_isNearMem_commutant
    (isNearSubset_iff_forall_isNearMem.mp hS a ha)

/-- If `x : H →L[ℂ] H` is `ε`-near to `M`, then `‖x * b - b * x‖ ≤ 2 * ε * ‖x‖ * ‖b‖` for every
`b ∈ M.commutant`. -/
theorem norm_commutator_le_of_isNearMem_vonNeumannAlgebra {M : VonNeumannAlgebra H}
    {x : H →L[ℂ] H} {ε : ℝ} (hx : IsNearMem x ε (M : Set (H →L[ℂ] H))) :
    ∀ b ∈ M.commutant, ‖x * b - b * x‖ ≤ 2 * ε * ‖x‖ * ‖b‖ := by
  rw [← M.commutant_commutant] at hx
  exact norm_commutator_le_of_isNearMem_commutant hx

end Commutator

/-! ### Weak-Operator Infimum Attainment, Closures, and Kaplansky Density Transfer -/

section VonNeumannWOT

private lemma opNorm_le_of_forall_norm_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x y : H, ‖⟪y, T x⟫_ℂ‖ ≤ r * ‖x‖ * ‖y‖) : ‖T‖ ≤ r := by
  refine T.opNorm_le_bound hr fun x ↦ ?_
  by_cases hx : T x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg hr (norm_nonneg x)
  · have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr hx
    have hsq : ‖T x‖ * ‖T x‖ ≤ r * ‖x‖ * ‖T x‖ := by
      simpa [inner_self_eq_norm_sq_to_K, sq] using h x (T x)
    exact le_of_mul_le_mul_right hsq hpos

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar invariance of `IsNearMem` when the target is a concrete von Neumann algebra. -/
theorem IsNearMem.smul_vonNeumannAlgebra {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} {ε : ℝ}
    (h : IsNearMem a ε (M : Set (H →L[ℂ] H))) (c : ℂ) :
    IsNearMem (c • a) ε (M : Set (H →L[ℂ] H)) :=
  h.smul c fun _ hb ↦ SMulMemClass.smul_mem c hb

/-- **WOT distance attainment in centralizers.** If `a : H →L[ℂ] H` can be approximated within
`ε * ‖a‖ + δ` by elements of `s.centralizer` for every `δ > 0`, then `IsNearMem a ε s.centralizer`
holds with `δ = 0`. -/
theorem isNearMem_centralizer_of_forall_add {s : Set (H →L[ℂ] H)} {a : H →L[ℂ] H} {ε : ℝ}
    (hε : 0 ≤ ε) (happrox : ∀ δ > 0, ∃ b ∈ s.centralizer, ‖a - b‖ ≤ ε * ‖a‖ + δ) :
    IsNearMem a ε s.centralizer := by
  classical
  have hnat : ∀ n : ℕ, ∃ b ∈ s.centralizer, ‖a - b‖ ≤ ε * ‖a‖ + 1 / (n + 1 : ℝ) :=
    fun n ↦ happrox (1 / (n + 1 : ℝ)) (by positivity)
  choose b hb_mem hb_dist using hnat
  let R : ℝ := (1 + ε) * ‖a‖ + 1
  have hb_ball : ∀ n : ℕ, b n ∈ Metric.closedBall (0 : H →L[ℂ] H) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hinv : (1 / (n + 1 : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc ‖b n‖ = ‖a - (a - b n)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b n‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + (ε * ‖a‖ + 1 / (n + 1 : ℝ)) := add_le_add_right (hb_dist n) _
      _ ≤ ‖a‖ + (ε * ‖a‖ + 1) := by linarith
      _ = R := by ring
  let K : Set (H →WOT[ℂ] H) :=
    (ContinuousLinearMapWOT.ofCLM '' s.centralizer) ∩
      (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) R)
  have hK_compact : IsCompact K :=
    (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall (0 : H →L[ℂ] H) R).inter_left
      s.isClosed_image_ofCLM_centralizer
  let f : ℕ → H →WOT[ℂ] H := fun n ↦ ContinuousLinearMapWOT.ofCLM (b n)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hmem : K ∈ 𝒰.map f :=
    Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ ⟨⟨b n, hb_mem n, rfl⟩,
      ⟨b n, hb_ball n, rfl⟩⟩)
  obtain ⟨B, hBK, hlim⟩ := hK_compact.ultrafilter_le_nhds' (𝒰.map f) hmem
  rw [Ultrafilter.coe_map] at hlim
  obtain ⟨bLim, hbLim_mem, rfl⟩ := hBK.1
  refine ⟨bLim, hbLim_mem, opNorm_le_of_forall_norm_inner_le (mul_nonneg hε (norm_nonneg a)) ?_⟩
  intro x y
  have hinner : Tendsto (fun n : ℕ ↦ ⟪y, b n x⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪y, bLim x⟫_ℂ) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hlim x y
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖⟪y, (a - b n) x⟫_ℂ‖) (𝒰 : Filter ℕ)
      (𝓝 ‖⟪y, (a - bLim) x⟫_ℂ‖) := by
    simpa [sub_apply, inner_sub_right] using
      (tendsto_const_nhds.sub hinner).norm
  have hbound_lim : Tendsto (fun n : ℕ ↦ (ε * ‖a‖ + 1 / (n + 1 : ℝ)) * ‖x‖ * ‖y‖)
      (𝒰 : Filter ℕ) (𝓝 (ε * ‖a‖ * ‖x‖ * ‖y‖)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) (𝒰 : Filter ℕ) (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop)
    simpa using ((tendsto_const_nhds.add h1).mul_const ‖x‖).mul_const ‖y‖
  refine le_of_tendsto_of_tendsto' hnorm_lim hbound_lim fun n ↦ ?_
  calc ‖⟪y, (a - b n) x⟫_ℂ‖ ≤ ‖y‖ * ‖(a - b n) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖a - b n‖ * ‖x‖) := by gcongr; exact (a - b n).le_opNorm x
    _ ≤ ‖y‖ * ((ε * ‖a‖ + 1 / (n + 1 : ℝ)) * ‖x‖) := by gcongr; exact hb_dist n
    _ = (ε * ‖a‖ + 1 / (n + 1 : ℝ)) * ‖x‖ * ‖y‖ := by ring

/-- **WOT distance attainment in von Neumann algebras.** If `a : H →L[ℂ] H` can be approximated
within `ε * ‖a‖ + δ` by elements of `M` for every `δ > 0`, then `IsNearMem a ε (M : Set _)`. -/
theorem isNearMem_vonNeumannAlgebra_of_forall_add {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} {ε : ℝ}
    (hε : 0 ≤ ε) (happrox : ∀ δ > 0, ∃ b ∈ (M : Set (H →L[ℂ] H)), ‖a - b‖ ≤ ε * ‖a‖ + δ) :
    IsNearMem a ε (M : Set (H →L[ℂ] H)) := by
  have hMeq : (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)).centralizer := by
    rw [M.coe_commutant, M.centralizer_centralizer]
  rw [hMeq] at happrox ⊢
  exact isNearMem_centralizer_of_forall_add hε happrox

/-- Characterization of `IsNearMem a ε (M : Set _)` via the infimal operator-norm distance to `M`
when `0 ≤ ε`. -/
theorem isNearMem_vonNeumannAlgebra_iff_iInf {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} {ε : ℝ}
    (hε : 0 ≤ ε) :
    IsNearMem a ε (M : Set (H →L[ℂ] H)) ↔ ⨅ b : M, ‖a - (b : H →L[ℂ] H)‖ ≤ ε * ‖a‖ := by
  have hne : Nonempty M := ⟨0⟩
  have hbdd : BddBelow (Set.range fun b : M ↦ ‖a - (b : H →L[ℂ] H)‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨b, hb, hnorm⟩
    exact (ciInf_le hbdd ⟨b, hb⟩).trans hnorm
  · intro hinf
    refine isNearMem_vonNeumannAlgebra_of_forall_add hε fun δ hδ ↦ ?_
    by_contra hnot
    push Not at hnot
    have hle : ε * ‖a‖ + δ ≤ ⨅ b : M, ‖a - (b : H →L[ℂ] H)‖ :=
      le_ciInf fun b ↦ le_of_lt (hnot b.1 b.2)
    linarith

/-- Every bounded operator `a : H →L[ℂ] H` attains its minimal operator-norm distance to any
concrete von Neumann algebra `M`. -/
theorem exists_norm_sub_eq_iInf_vonNeumannAlgebra (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    ∃ b ∈ M, ‖a - b‖ = ⨅ m : M, ‖a - (m : H →L[ℂ] H)‖ := by
  have hne : Nonempty M := ⟨0⟩
  have hbdd : BddBelow (Set.range fun m : M ↦ ‖a - (m : H →L[ℂ] H)‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have hnonneg : 0 ≤ ⨅ m : M, ‖a - (m : H →L[ℂ] H)‖ := le_ciInf fun _ ↦ norm_nonneg _
  by_cases ha : a = 0
  · subst ha
    refine ⟨0, zero_mem M, le_antisymm ?_ (ciInf_le hbdd 0)⟩
    simpa using hnonneg
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hε : 0 ≤ (⨅ m : M, ‖a - (m : H →L[ℂ] H)‖) / ‖a‖ := div_nonneg hnonneg ha_pos.le
    have hmem : IsNearMem a ((⨅ m : M, ‖a - (m : H →L[ℂ] H)‖) / ‖a‖)
        (M : Set (H →L[ℂ] H)) := by
      rw [isNearMem_vonNeumannAlgebra_iff_iInf hε, div_mul_cancel₀ _ ha_pos.ne']
    rcases hmem with ⟨b, hb, hle⟩
    rw [div_mul_cancel₀ _ ha_pos.ne'] at hle
    exact ⟨b, hb, le_antisymm hle (ciInf_le hbdd ⟨b, hb⟩)⟩

/-- Norm-closure stability on the left when the target is a centralizer (no `+ δ` loss). -/
theorem IsNearSubset.closure_left_centralizer {A s : Set (H →L[ℂ] H)} {ε : ℝ}
    (h : IsNearSubset A s.centralizer ε) (hε : 0 ≤ ε) :
    IsNearSubset (closure A) s.centralizer ε :=
  fun _ ha ↦ isNearMem_centralizer_of_forall_add hε fun _ hδ ↦
    h.exists_norm_sub_le_add_of_mem_closure hε ha hδ

/-- Norm-closure stability on the left when the target is a concrete von Neumann algebra. -/
theorem IsNearSubset.closure_left_vonNeumann {A : Set (H →L[ℂ] H)} {M : VonNeumannAlgebra H}
    {ε : ℝ} (h : IsNearSubset A (M : Set (H →L[ℂ] H)) ε) (hε : 0 ≤ ε) :
    IsNearSubset (closure A) (M : Set (H →L[ℂ] H)) ε :=
  fun _ ha ↦ isNearMem_vonNeumannAlgebra_of_forall_add hε fun _ hδ ↦
    h.exists_norm_sub_le_add_of_mem_closure hε ha hδ

/-- **Kaplansky density transfer for near inclusions.** If a unital `⋆`-subalgebra `S` is
`ε`-nearly contained in a concrete von Neumann algebra `M` (`0 ≤ ε`), then the generated von
Neumann algebra `VonNeumannAlgebra.adjoin (S : Set _)` is also `ε`-nearly contained in `M`. -/
theorem IsNearSubset.adjoin_vonNeumann (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (M : VonNeumannAlgebra H) {ε : ℝ} (hε : 0 ≤ ε)
    (h : IsNearSubset (S : Set (H →L[ℂ] H)) (M : Set (H →L[ℂ] H)) ε) :
    IsNearSubset (VonNeumannAlgebra.adjoin (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H))
      (M : Set (H →L[ℂ] H)) ε := by
  classical
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    exact IsNearMem.zero (zero_mem M)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let x' : H →L[ℂ] H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hx'_adjoin : x' ∈ VonNeumannAlgebra.adjoin (S : Set (H →L[ℂ] H)) :=
      SMulMemClass.smul_mem ((‖x‖⁻¹ : ℝ) : ℂ) hx
    have hstar_sub : star (S : Set (H →L[ℂ] H)) ⊆ (S : Set (H →L[ℂ] H)) :=
      fun _ hy ↦ by simpa using star_mem (Set.mem_star.mp hy)
    have hx'_cc : x' ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
      rwa [← VonNeumannAlgebra.coe_adjoin_of_star_subset hstar_sub]
    have hx'_ball : x' ∈ Metric.closedBall (0 : H →L[ℂ] H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hx_pos.ne']
    let T₀ : Set (H →L[ℂ] H) := (S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1
    have hx'_wot : ContinuousLinearMapWOT.ofCLM x' ∈
        closure (ContinuousLinearMapWOT.ofCLM '' T₀) := by
      rw [S.closure_image_ofCLM_inter_closedBall]
      exact ⟨x', ⟨hx'_cc, hx'_ball⟩, rfl⟩
    obtain ⟨𝒰, h𝒰_mem, h𝒰_le⟩ := mem_closure_iff_ultrafilter.mp hx'_wot
    let g : (H →WOT[ℂ] H) → (H →WOT[ℂ] H) := fun A ↦
      if hA : ∃ m ∈ (M : Set (H →L[ℂ] H)), ‖A.toCLM - m‖ ≤ ε then
        ContinuousLinearMapWOT.ofCLM hA.choose
      else
        ContinuousLinearMapWOT.ofCLM 0
    let K : Set (H →WOT[ℂ] H) :=
      (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H))) ∩
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) (1 + ε))
    have hM_closed : IsClosed (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H))) := by
      have hMeq : (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)).centralizer := by
        rw [M.coe_commutant, M.centralizer_centralizer]
      rw [hMeq]
      exact (M.commutant : Set (H →L[ℂ] H)).isClosed_image_ofCLM_centralizer
    have hK_compact : IsCompact K :=
      (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall (0 : H →L[ℂ] H) (1 + ε)).inter_left
        hM_closed
    have hg_prop : ∀ A ∈ ContinuousLinearMapWOT.ofCLM '' T₀,
        (g A).toCLM ∈ M ∧ ‖A.toCLM - (g A).toCLM‖ ≤ ε ∧
          (g A).toCLM ∈ Metric.closedBall (0 : H →L[ℂ] H) (1 + ε) := by
      rintro _ ⟨s, ⟨hsS, hsBall⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hsBall
      obtain ⟨m, hmM, hmNorm⟩ := isNearSubset_iff_forall_isNearMem.mp h s hsS
      have hex : ∃ m' ∈ (M : Set (H →L[ℂ] H)), ‖(ContinuousLinearMapWOT.ofCLM s).toCLM - m'‖ ≤ ε :=
        ⟨m, hmM, by
          simpa using hmNorm.trans (by
            calc ε * ‖s‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hsBall hε
              _ = ε := mul_one ε)⟩
      dsimp only [g]
      split_ifs with hA
      · have hm_mem : hA.choose ∈ M := hA.choose_spec.1
        have hm_norm : ‖s - hA.choose‖ ≤ ε := by simpa using hA.choose_spec.2
        have hm_ball : hA.choose ∈ Metric.closedBall (0 : H →L[ℂ] H) (1 + ε) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖hA.choose‖ = ‖s - (s - hA.choose)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖s‖ + ‖s - hA.choose‖ := norm_sub_le _ _
            _ ≤ 1 + ε := add_le_add hsBall hm_norm
        exact ⟨hm_mem, hm_norm, hm_ball⟩
      · exact absurd hex hA
    have hK_mem : K ∈ 𝒰.map g := by
      refine Ultrafilter.mem_map.mpr (Filter.mem_of_superset h𝒰_mem fun A hA ↦ ?_)
      rcases hg_prop A hA with ⟨hm_mem, -, hm_ball⟩
      exact ⟨⟨(g A).toCLM, hm_mem, by simp⟩, ⟨(g A).toCLM, hm_ball, by simp⟩⟩
    obtain ⟨B, hBK, hlim⟩ := hK_compact.ultrafilter_le_nhds' (𝒰.map g) hK_mem
    rw [Ultrafilter.coe_map] at hlim
    obtain ⟨b, hbM, rfl⟩ := hBK.1
    have hx'_norm : ‖x'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hx_pos.ne']
    have hx'_near : IsNearMem x' ε (M : Set (H →L[ℂ] H)) := by
      refine ⟨b, hbM, ?_⟩
      rw [hx'_norm, mul_one]
      refine opNorm_le_of_forall_norm_inner_le hε fun u v ↦ ?_
      have h1 : Tendsto (fun A : H →WOT[ℂ] H ↦ ⟪v, A.toCLM u⟫_ℂ)
          (𝒰 : Filter (H →WOT[ℂ] H)) (𝓝 ⟪v, x' u⟫_ℂ) :=
        ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp h𝒰_le u v
      have h2 : Tendsto (fun A : H →WOT[ℂ] H ↦ ⟪v, (g A).toCLM u⟫_ℂ)
          (𝒰 : Filter (H →WOT[ℂ] H)) (𝓝 ⟪v, b u⟫_ℂ) :=
        ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hlim u v
      have hnorm_lim : Tendsto (fun A : H →WOT[ℂ] H ↦ ‖⟪v, (A.toCLM - (g A).toCLM) u⟫_ℂ‖)
          (𝒰 : Filter (H →WOT[ℂ] H)) (𝓝 ‖⟪v, (x' - b) u⟫_ℂ‖) := by
        simpa [sub_apply, inner_sub_right] using (h1.sub h2).norm
      refine le_of_tendsto hnorm_lim (Filter.mem_of_superset h𝒰_mem fun A hA ↦ ?_)
      have hbound := (hg_prop A hA).2.1
      calc ‖⟪v, (A.toCLM - (g A).toCLM) u⟫_ℂ‖
          ≤ ‖v‖ * ‖(A.toCLM - (g A).toCLM) u‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖A.toCLM - (g A).toCLM‖ * ‖u‖) := by
            gcongr; exact (A.toCLM - (g A).toCLM).le_opNorm u
        _ ≤ ‖v‖ * (ε * ‖u‖) := by gcongr
        _ = ε * ‖u‖ * ‖v‖ := by ring
    have hscaled : (‖x‖ : ℂ) • x' = x := by
      simp only [x', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hx_pos.ne',
        Complex.ofReal_one, one_smul]
    simpa [hscaled] using hx'_near.smul_vonNeumannAlgebra (‖x‖ : ℂ)

/-- Combining Kaplansky density transfer with commutator bounds: if a unital `⋆`-subalgebra `S`
is `ε`-nearly contained in `M.commutant` (`0 ≤ ε`), then every `a ∈ VonNeumannAlgebra.adjoin S`
and `b ∈ M` satisfy `‖a * b - b * a‖ ≤ 2 * ε * ‖a‖ * ‖b‖`. -/
theorem norm_commutator_le_of_isNearSubset_adjoin_commutant
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (M : VonNeumannAlgebra H) {ε : ℝ} (hε : 0 ≤ ε)
    (h : IsNearSubset (S : Set (H →L[ℂ] H)) (M.commutant : Set (H →L[ℂ] H)) ε) :
    ∀ a ∈ VonNeumannAlgebra.adjoin (S : Set (H →L[ℂ] H)), ∀ b ∈ M,
      ‖a * b - b * a‖ ≤ 2 * ε * ‖a‖ * ‖b‖ :=
  norm_commutator_le_of_isNearSubset_commutant (h.adjoin_vonNeumann S M.commutant hε)

end VonNeumannWOT

/-! ### Concrete Non-Vacuity Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section ConcreteTwoDim

private noncomputable def swapTwoOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ v (1 - i))
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
    1
    fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖v 1‖ ^ 2 + ‖v 0‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
      rw [add_comm]

private lemma swapTwoOp_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    swapTwoOp v 0 = v 1 := rfl

private lemma swapTwoOp_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    swapTwoOp v 1 = v 0 := rfl

private lemma norm_swapTwoOp : ‖swapTwoOp‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e0 : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℂ)
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hswap : ‖swapTwoOp e0‖ = 1 := by
    have hsq : ‖swapTwoOp e0‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, swapTwoOp_apply_zero,
        swapTwoOp_apply_one, e0]
    nlinarith [norm_nonneg (swapTwoOp e0)]
  calc (1 : ℝ) = ‖swapTwoOp e0‖ := hswap.symm
    _ ≤ ‖swapTwoOp‖ * ‖e0‖ := swapTwoOp.le_opNorm e0
    _ = ‖swapTwoOp‖ := by rw [he0, mul_one]

private lemma norm_perturbedSwap :
    ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      ((1 / 3 : ℝ) : ℂ) • swapTwoOp‖ = 4 / 3 := by
  let a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    1 + ((1 / 3 : ℝ) : ℂ) • swapTwoOp
  have ha_le : ‖a‖ ≤ 4 / 3 := by
    calc ‖a‖ ≤ ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ +
          ‖((1 / 3 : ℝ) : ℂ) • swapTwoOp‖ := norm_add_le _ _
      _ ≤ 1 + ‖((1 / 3 : ℝ) : ℂ)‖ * ‖swapTwoOp‖ := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · rw [norm_smul]
      _ = 4 / 3 := by
          rw [norm_swapTwoOp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          norm_num
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hw_pos : 0 < ‖w‖ := by
    have hne : w ≠ 0 := by
      intro h0
      have h := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0
      simp [w] at h
    exact norm_pos_iff.mpr hne
  have haw : a w = ((4 / 3 : ℝ) : ℂ) • w := by
    ext i
    fin_cases i <;>
      simp [a, w, swapTwoOp_apply_zero, swapTwoOp_apply_one] <;> ring
  have ha_ge : 4 / 3 ≤ ‖a‖ := by
    have hmul : (4 / 3 : ℝ) * ‖w‖ ≤ ‖a‖ * ‖w‖ := by
      calc (4 / 3 : ℝ) * ‖w‖ = ‖((4 / 3 : ℝ) : ℂ) • w‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ = ‖a w‖ := by rw [haw]
        _ ≤ ‖a‖ * ‖w‖ := a.le_opNorm w
    exact le_of_mul_le_mul_right hmul hw_pos
  exact le_antisymm ha_le ha_ge

/-- Concrete near-inclusion witness on `EuclideanSpace ℂ (Fin 2)`: the perturbed identity operator
`1 + (1 / 3) • swapTwoOp` is nonzero, outside `diagVonNeumannAlgebra`, `1 / 4`-near to
`diagVonNeumannAlgebra`, and not `ε`-near to `diagVonNeumannAlgebra` for any `ε < 1 / 4`. -/
theorem exists_isNearMem_and_not_isNearMem_diagVonNeumannAlgebra :
    ∃ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      a ≠ 0 ∧ a ∉ diagVonNeumannAlgebra ∧
      IsNearMem a (1 / 4 : ℝ)
        (diagVonNeumannAlgebra :
          Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      ∀ ε < (1 / 4 : ℝ), ¬ IsNearMem a ε
        (diagVonNeumannAlgebra :
          Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  let a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    1 + ((1 / 3 : ℝ) : ℂ) • swapTwoOp
  have ha_norm : ‖a‖ = 4 / 3 := norm_perturbedSwap
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha_norm; norm_num at ha_norm
  have ha_near : IsNearMem a (1 / 4 : ℝ)
      (diagVonNeumannAlgebra :
        Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
    refine ⟨1, one_mem diagVonNeumannAlgebra, ?_⟩
    have hsub : a - 1 = ((1 / 3 : ℝ) : ℂ) • swapTwoOp := add_sub_cancel_left 1 _
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_swapTwoOp, ha_norm]
    norm_num
  have ha_not_near : ∀ ε < (1 / 4 : ℝ), ¬ IsNearMem a ε
      (diagVonNeumannAlgebra :
        Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
    intro ε hε ⟨D, hD, hnorm⟩
    rw [SetLike.mem_coe, mem_diagVonNeumannAlgebra_iff] at hD
    rcases hD with ⟨d, hd⟩
    let e0 : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℂ)
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hcoord : ((a - D) e0) 1 = ((1 / 3 : ℝ) : ℂ) := by
      simp [a, e0, swapTwoOp_apply_one, hd]
    have hlower : 1 / 3 ≤ ‖a - D‖ := by
      calc (1 / 3 : ℝ) = ‖((1 / 3 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ = ‖((a - D) e0) 1‖ := by rw [hcoord]
        _ ≤ ‖(a - D) e0‖ := PiLp.norm_apply_le _ 1
        _ ≤ ‖a - D‖ * ‖e0‖ := (a - D).le_opNorm e0
        _ = ‖a - D‖ := by rw [he0, mul_one]
    rw [ha_norm] at hnorm
    linarith
  have ha_not_mem : a ∉ diagVonNeumannAlgebra := by
    intro hmem
    exact ha_not_near 0 (by norm_num) (IsNearMem.of_mem hmem le_rfl)
  exact ⟨a, ha_ne, ha_not_mem, ha_near, ha_not_near⟩

/-- The full operator algebra on `EuclideanSpace ℂ (Fin 2)` is `1`-nearly contained in
`diagVonNeumannAlgebra`. -/
theorem isNearSubset_top_diagVonNeumannAlgebra_one :
    IsNearSubset
      ((⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :
        Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (diagVonNeumannAlgebra :
        Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 1 :=
  IsNearSubset.one_of_zero_mem _ (zero_mem diagVonNeumannAlgebra)

/-- For every `ε < 1`, the full algebra `⊤` on `EuclideanSpace ℂ (Fin 2)` is not `ε`-nearly
contained in `diagVonNeumannAlgebra`, witnessed by the coordinate swap operator. -/
theorem not_isNearSubset_top_diagVonNeumannAlgebra_of_lt_one {ε : ℝ} (hε : ε < 1) :
    ¬ IsNearSubset
      ((⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :
        Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (diagVonNeumannAlgebra :
        Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ε := by
  intro hsub
  obtain ⟨D, hD, hnorm⟩ := hsub swapTwoOp (mem_top)
  rw [SetLike.mem_coe, mem_diagVonNeumannAlgebra_iff] at hD
  rcases hD with ⟨d, hd⟩
  let e0 : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℂ)
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hcoord : ((swapTwoOp - D) e0) 1 = 1 := by
    simp [e0, swapTwoOp_apply_one, hd]
  have hlower : 1 ≤ ‖swapTwoOp - D‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖((swapTwoOp - D) e0) 1‖ := by rw [hcoord]
      _ ≤ ‖(swapTwoOp - D) e0‖ := PiLp.norm_apply_le _ 1
      _ ≤ ‖swapTwoOp - D‖ * ‖e0‖ := (swapTwoOp - D).le_opNorm e0
      _ = ‖swapTwoOp - D‖ := by rw [he0, mul_one]
  rw [norm_swapTwoOp, mul_one] at hnorm
  linarith

/-- Concrete commutator-bound witness on `EuclideanSpace ℂ (Fin 2)`: there exist noncommuting
operators `a` and `b ∈ diagVonNeumannAlgebra` with `a` `(1 / 4)`-near to
`diagVonNeumannAlgebra.commutant` realizing the commutator estimate
`‖a * b - b * a‖ ≤ 2 * (1 / 4) * ‖a‖ * ‖b‖`. -/
theorem exists_commutator_bound_witness_diagVonNeumannAlgebra :
    ∃ a b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      b ∈ diagVonNeumannAlgebra ∧
      IsNearMem a (1 / 4 : ℝ) (diagVonNeumannAlgebra.commutant : Set _) ∧
      a * b ≠ b * a ∧
      ‖a * b - b * a‖ ≤ 2 * (1 / 4 : ℝ) * ‖a‖ * ‖b‖ := by
  let a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    1 + ((1 / 3 : ℝ) : ℂ) • swapTwoOp
  let b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    diagTwoStarAlgHom ![1, 0]
  have hb : b ∈ diagVonNeumannAlgebra := ⟨![1, 0], rfl⟩
  have ha_near : IsNearMem a (1 / 4 : ℝ) (diagVonNeumannAlgebra.commutant : Set _) := by
    rw [commutant_diagVonNeumannAlgebra]
    refine ⟨1, one_mem diagVonNeumannAlgebra, ?_⟩
    have hsub : a - 1 = ((1 / 3 : ℝ) : ℂ) • swapTwoOp := add_sub_cancel_left 1 _
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_swapTwoOp, norm_perturbedSwap]
    norm_num
  have hne : a * b ≠ b * a := by
    intro hcomm
    let e0 : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℂ)
    have hbe0 : b e0 = e0 := by
      ext i
      fin_cases i <;> simp [b, e0]
    have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1)
      (DFunLike.congr_fun hcomm e0)
    simp only [mul_apply_eq_comp, hbe0] at h1
    simp only [a, b, e0, add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, swapTwoOp_apply_one, diagTwoStarAlgHom_apply,
      PiLp.single_apply, Fin.reduceEq, ↓reduceIte, zero_add, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    norm_num at h1
  exact ⟨a, b, hb, ha_near, hne, norm_commutator_le_of_isNearMem_commutant ha_near b hb⟩

end ConcreteTwoDim

end VonNeumannAlgebra
