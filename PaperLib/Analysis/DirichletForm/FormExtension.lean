/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.ContinuousMap.Cocompact.Density
public import PaperLib.Topology.ContinuousMap.Cocompact.Order
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Topology.UrysohnsLemma

/-!
# Positive Local Forms on Compactly Supported Continuous Functions and Dense Sublattice Extensions

Order-theoretic form predicates (`IsPositiveOn`, `IsLocalOn`, `IsMonotoneOn`) and compact-slice
continuity / unique positive extension (`extensionOfDenseSublattice`) for symmetric bilinear forms
on uniformly dense sublattices `D ≤ C_c(X, ℝ)` over a locally compact Hausdorff space `X`:

1. **Uniform norms, sublattices, and form predicates on `C_c(X, ℝ)`**: `supNorm`, `IsSublattice`,
   `IsUniformlyDense`, `IsPositiveOn`, `IsLocalOn`, `IsMonotoneOn`, `IsPositiveBilin`,
   `IsLocalBilin`, `IsMonotoneBilin`, and the equivalence
   `(IsPositiveOn q ∧ IsLocalOn q) ↔ IsMonotoneOn q`.
2. **Compact-slice continuity and unique extension**: boundedness in `supNorm` on compact-support
   slices `C(K) ∩ D` (`norm_apply_le_of_tsupport_subset`), uniform continuity on each slice
   (`continuousOn_compactSlice_of_isPositiveOn`), and the unique positive symmetric bilinear
   extension `extensionOfDenseSublattice` to `C_c(X, ℝ)`, preserving nonnegativity and locality.

## Main declarations

* `CompactlySupportedContinuousMap.supNorm`, `CompactlySupportedContinuousMap.IsSublattice`,
  `CompactlySupportedContinuousMap.IsUniformlyDense`,
  `CompactlySupportedContinuousMap.isUniformlyDense_iff_dense_toZeroAtInfty`: uniform norm,
  sublattices, and uniform density in `C_c(X, ℝ)`.
* `CompactlySupportedContinuousMap.IsPositiveOn`, `CompactlySupportedContinuousMap.IsLocalOn`,
  `CompactlySupportedContinuousMap.IsMonotoneOn`,
  `CompactlySupportedContinuousMap.IsPositiveBilin`,
  `CompactlySupportedContinuousMap.IsLocalBilin`,
  `CompactlySupportedContinuousMap.IsMonotoneBilin`,
  `CompactlySupportedContinuousMap.isPositiveOn_and_isLocalOn_iff_isMonotoneOn`: positivity,
  locality, monotonicity, and their equivalence on sublattices.
* `CompactlySupportedContinuousMap.norm_apply_le_of_tsupport_subset`,
  `CompactlySupportedContinuousMap.continuousOn_compactSlice_of_isPositiveOn`,
  `CompactlySupportedContinuousMap.extensionOfDenseSublattice`,
  `CompactlySupportedContinuousMap.extensionOfDenseSublattice_coe`,
  `CompactlySupportedContinuousMap.eq_extensionOfDenseSublattice_of_isPositiveBilin`,
  `CompactlySupportedContinuousMap.isLocalBilin_extensionOfDenseSublattice`:
  compact-slice continuity and unique positive extension from a dense sublattice.

## Source correspondence

* Keller–Lenz–Schmidt–Schwarz–Wirth, *"Boundary representations of intermediate forms between a
  regular Dirichlet form and its active main part"* (`arxiv:2301.01035`), Appendix A,
  Lemma A.1 (`\label{lemma:cont_ext_induct}`): `norm_apply_le_of_tsupport_subset`,
  `continuousOn_compactSlice_of_isPositiveOn`, `extensionOfDenseSublattice`,
  `eq_extensionOfDenseSublattice_of_isPositiveBilin`.
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter Function Metric Set TopologicalSpace
open scoped CompactlySupported Topology ZeroAtInfty

namespace CompactlySupportedContinuousMap

/-! ### Section 1: Uniform Norms, Sublattices, and Order-Theoretic Form Predicates -/

section SublatticeAndPredicates

variable {X : Type*} [TopologicalSpace X]

/-- Uniform supremum norm `‖f.toZeroAtInfty‖` on `C_c(X, ℝ)`. -/
@[expose] def supNorm (f : C_c(X, ℝ)) : ℝ := ‖f.toZeroAtInfty‖

lemma supNorm_def (f : C_c(X, ℝ)) : supNorm f = ‖f.toZeroAtInfty‖ := rfl

lemma supNorm_nonneg (f : C_c(X, ℝ)) : 0 ≤ supNorm f := norm_nonneg _

lemma abs_apply_le_supNorm (f : C_c(X, ℝ)) (x : X) : |f x| ≤ supNorm f := by
  simpa only [supNorm_def, Real.norm_eq_abs, toZeroAtInfty_apply] using
    ZeroAtInftyContinuousMap.norm_coe_le_norm f.toZeroAtInfty x

lemma supNorm_le_iff {f : C_c(X, ℝ)} {c : ℝ} (hc : 0 ≤ c) :
    supNorm f ≤ c ↔ ∀ x : X, |f x| ≤ c := by
  simpa only [supNorm_def, Real.norm_eq_abs, toZeroAtInfty_apply] using
    (ZeroAtInftyContinuousMap.norm_le (f := f.toZeroAtInfty) hc)

@[simp, grind =]
lemma supNorm_zero : supNorm (0 : C_c(X, ℝ)) = 0 := by
  simp [supNorm_def]

@[simp, grind =]
lemma supNorm_neg (f : C_c(X, ℝ)) : supNorm (-f) = supNorm f := by
  change ‖(-f).toZeroAtInfty‖ = ‖f.toZeroAtInfty‖
  rw [show (-f).toZeroAtInfty = -f.toZeroAtInfty from rfl, norm_neg]

lemma supNorm_smul (c : ℝ) (f : C_c(X, ℝ)) : supNorm (c • f) = |c| * supNorm f := by
  change ‖(c • f).toZeroAtInfty‖ = |c| * ‖f.toZeroAtInfty‖
  rw [toZeroAtInfty_smul, norm_smul, Real.norm_eq_abs]

lemma supNorm_add_le (f g : C_c(X, ℝ)) : supNorm (f + g) ≤ supNorm f + supNorm g := by
  change ‖(f + g).toZeroAtInfty‖ ≤ ‖f.toZeroAtInfty‖ + ‖g.toZeroAtInfty‖
  rw [toZeroAtInfty_add]
  exact norm_add_le _ _

lemma supNorm_sub_le (f g : C_c(X, ℝ)) : supNorm (f - g) ≤ supNorm f + supNorm g := by
  simpa only [sub_eq_add_neg, supNorm_neg] using supNorm_add_le f (-g)

@[simp, grind =]
lemma supNorm_abs (f : C_c(X, ℝ)) : supNorm |f| = supNorm f := by
  have hle : ∀ x : X, |(f : X → ℝ) x| ≤ supNorm f := abs_apply_le_supNorm f
  have h1 : supNorm |f| ≤ supNorm f :=
    (supNorm_le_iff (supNorm_nonneg f)).mpr fun x ↦ by
      have ha : |(|f| : C_c(X, ℝ)) x| = |f x| := by
        change |((f ⊔ (-f)) : C_c(X, ℝ)) x| = |f x|
        rw [sup_apply, neg_apply, ← abs_eq_max_neg, abs_abs]
      rw [ha]
      exact hle x
  have h2 : supNorm f ≤ supNorm |f| :=
    (supNorm_le_iff (supNorm_nonneg |f|)).mpr fun x ↦ by
      have ha : |f x| = |(|f| : C_c(X, ℝ)) x| := by
        change |f x| = |((f ⊔ (-f)) : C_c(X, ℝ)) x|
        rw [sup_apply, neg_apply, ← abs_eq_max_neg, abs_abs]
      rw [ha]
      exact abs_apply_le_supNorm |f| x
  exact le_antisymm h1 h2

lemma supNorm_posPart_le (f : C_c(X, ℝ)) : supNorm (f ⊔ 0) ≤ supNorm f :=
  (supNorm_le_iff (supNorm_nonneg f)).mpr fun x ↦ by
    rw [sup_apply, coe_zero, Pi.zero_apply, abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self (f x)) (abs_nonneg _)).trans (abs_apply_le_supNorm f x)

lemma supNorm_negPart_le (f : C_c(X, ℝ)) : supNorm ((-f) ⊔ 0) ≤ supNorm f := by
  simpa only [supNorm_neg] using supNorm_posPart_le (-f)

/-- A submodule `D : Submodule ℝ C_c(X, ℝ)` is a sublattice if it is closed under binary joins
`f ⊔ g` (equivalently meets, absolute values, and positive/negative parts). -/
@[expose] def IsSublattice (D : Submodule ℝ C_c(X, ℝ)) : Prop :=
  ∀ ⦃f g : C_c(X, ℝ)⦄, f ∈ D → g ∈ D → f ⊔ g ∈ D

lemma isSublattice_def (D : Submodule ℝ C_c(X, ℝ)) :
    IsSublattice D = (∀ ⦃f g : C_c(X, ℝ)⦄, f ∈ D → g ∈ D → f ⊔ g ∈ D) := rfl

@[simp, grind =]
lemma isSublattice_iff {D : Submodule ℝ C_c(X, ℝ)} :
    IsSublattice D ↔ ∀ ⦃f g : C_c(X, ℝ)⦄, f ∈ D → g ∈ D → f ⊔ g ∈ D := Iff.rfl

theorem isSublattice_top : IsSublattice (⊤ : Submodule ℝ C_c(X, ℝ)) := fun _ _ _ _ ↦ trivial

namespace IsSublattice

variable {D : Submodule ℝ C_c(X, ℝ)}

theorem sup_mem (hD : IsSublattice D) {f g : C_c(X, ℝ)} (hf : f ∈ D) (hg : g ∈ D) :
    f ⊔ g ∈ D :=
  hD hf hg

theorem inf_mem (hD : IsSublattice D) {f g : C_c(X, ℝ)} (hf : f ∈ D) (hg : g ∈ D) :
    f ⊓ g ∈ D := by
  have heq : f ⊓ g = -((-f) ⊔ (-g)) := by
    ext x
    change min (f x) (g x) = -max (-f x) (-g x)
    rcases le_total (f x) (g x) with h | h <;> simp [h]
  rw [heq]
  exact D.neg_mem (hD (D.neg_mem hf) (D.neg_mem hg))

theorem posPart_mem (hD : IsSublattice D) {f : C_c(X, ℝ)} (hf : f ∈ D) :
    f ⊔ 0 ∈ D :=
  hD.sup_mem hf D.zero_mem

theorem negPart_mem (hD : IsSublattice D) {f : C_c(X, ℝ)} (hf : f ∈ D) :
    (-f) ⊔ 0 ∈ D :=
  hD.sup_mem (D.neg_mem hf) D.zero_mem

theorem abs_mem (hD : IsSublattice D) {f : C_c(X, ℝ)} (hf : f ∈ D) :
    |f| ∈ D := by
  change f ⊔ (-f) ∈ D
  exact hD.sup_mem hf (D.neg_mem hf)

end IsSublattice

/-- Uniform density of a submodule `D : Submodule ℝ C_c(X, ℝ)` in `C_c(X, ℝ)`: every
`f : C_c(X, ℝ)` can be uniformly approximated within `ε > 0` by an element of `D`. -/
@[expose] def IsUniformlyDense (D : Submodule ℝ C_c(X, ℝ)) : Prop :=
  ∀ (f : C_c(X, ℝ)) {ε : ℝ}, 0 < ε → ∃ g ∈ D, supNorm (g - f) < ε

lemma isUniformlyDense_def (D : Submodule ℝ C_c(X, ℝ)) :
    IsUniformlyDense D = (∀ (f : C_c(X, ℝ)) {ε : ℝ}, 0 < ε → ∃ g ∈ D, supNorm (g - f) < ε) := rfl

@[simp, grind =]
lemma isUniformlyDense_iff {D : Submodule ℝ C_c(X, ℝ)} :
    IsUniformlyDense D ↔ ∀ (f : C_c(X, ℝ)) {ε : ℝ}, 0 < ε → ∃ g ∈ D, supNorm (g - f) < ε :=
  Iff.rfl

theorem isUniformlyDense_top : IsUniformlyDense (⊤ : Submodule ℝ C_c(X, ℝ)) :=
  fun f _ hε ↦ ⟨f, trivial, by simpa only [sub_self, supNorm_zero] using hε⟩

/-- Equivalence of `IsUniformlyDense D` with topological density of `toZeroAtInfty '' D` in
`C₀(X, ℝ)` when `X` is locally compact and regular. -/
theorem isUniformlyDense_iff_dense_toZeroAtInfty [LocallyCompactSpace X] [RegularSpace X]
    (D : Submodule ℝ C_c(X, ℝ)) :
    IsUniformlyDense D ↔
      Dense ((toZeroAtInfty : C_c(X, ℝ) → C₀(X, ℝ)) '' (D : Set C_c(X, ℝ))) := by
  constructor
  · intro hD h
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp
      (denseRange_toZeroAtInfty (X := X) (E := ℝ)) h (ε / 2) (half_pos hε)
    obtain ⟨g, hgD, hg⟩ := hD f (half_pos hε)
    refine ⟨g.toZeroAtInfty, ⟨g, hgD, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm] at hf ⊢
    calc ‖g.toZeroAtInfty - h‖
        ≤ ‖g.toZeroAtInfty - f.toZeroAtInfty‖ +
            ‖f.toZeroAtInfty - h‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = supNorm (g - f) + ‖f.toZeroAtInfty - h‖ := rfl
      _ < ε / 2 + ε / 2 := add_lt_add hg hf
      _ = ε := add_halves ε
  · intro hdense f ε hε
    obtain ⟨_, ⟨g, hgD, rfl⟩, hgf⟩ := Metric.mem_closure_iff.mp (hdense f.toZeroAtInfty) ε hε
    refine ⟨g, hgD, ?_⟩
    rw [dist_comm, dist_eq_norm] at hgf
    exact hgf

/-- Positivity of a bilinear form `q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ` on a submodule `D ≤ C_c(X, ℝ)`:
`0 ≤ q f g` whenever `f, g ≥ 0`. -/
@[expose] def IsPositiveOn {D : Submodule ℝ C_c(X, ℝ)} (q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  ∀ f g : D, (0 : C_c(X, ℝ)) ≤ f → (0 : C_c(X, ℝ)) ≤ g → 0 ≤ q f g

lemma isPositiveOn_def {D : Submodule ℝ C_c(X, ℝ)} (q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsPositiveOn q = (∀ f g : D, (0 : C_c(X, ℝ)) ≤ f → (0 : C_c(X, ℝ)) ≤ g → 0 ≤ q f g) := rfl

@[simp, grind =]
lemma isPositiveOn_iff {D : Submodule ℝ C_c(X, ℝ)} {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsPositiveOn q ↔ ∀ f g : D, (0 : C_c(X, ℝ)) ≤ f → (0 : C_c(X, ℝ)) ≤ g → 0 ≤ q f g :=
  Iff.rfl

/-- Locality of a bilinear form `q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ`: `(f : C_c(X, ℝ)) * g = 0 → q f g = 0`. -/
@[expose] def IsLocalOn {D : Submodule ℝ C_c(X, ℝ)} (q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  ∀ f g : D, (f : C_c(X, ℝ)) * g = 0 → q f g = 0

lemma isLocalOn_def {D : Submodule ℝ C_c(X, ℝ)} (q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsLocalOn q = (∀ f g : D, (f : C_c(X, ℝ)) * g = 0 → q f g = 0) := rfl

@[simp, grind =]
lemma isLocalOn_iff {D : Submodule ℝ C_c(X, ℝ)} {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsLocalOn q ↔ ∀ f g : D, (f : C_c(X, ℝ)) * g = 0 → q f g = 0 := Iff.rfl

/-- Monotonicity of a bilinear form `q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ`: `|f| ≤ |g| → q f f ≤ q g g`. -/
@[expose] def IsMonotoneOn {D : Submodule ℝ C_c(X, ℝ)} (q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  ∀ f g : D, |(f : C_c(X, ℝ))| ≤ |(g : C_c(X, ℝ))| → q f f ≤ q g g

lemma isMonotoneOn_def {D : Submodule ℝ C_c(X, ℝ)} (q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsMonotoneOn q = (∀ f g : D, |(f : C_c(X, ℝ))| ≤ |(g : C_c(X, ℝ))| → q f f ≤ q g g) := rfl

@[simp, grind =]
lemma isMonotoneOn_iff {D : Submodule ℝ C_c(X, ℝ)} {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsMonotoneOn q ↔ ∀ f g : D, |(f : C_c(X, ℝ))| ≤ |(g : C_c(X, ℝ))| → q f f ≤ q g g := Iff.rfl

/-- Positivity of a bilinear form `q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ`. -/
@[expose] def IsPositiveBilin (q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f g : C_c(X, ℝ), 0 ≤ f → 0 ≤ g → 0 ≤ q f g

lemma isPositiveBilin_def (q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ) :
    IsPositiveBilin q = (∀ f g : C_c(X, ℝ), 0 ≤ f → 0 ≤ g → 0 ≤ q f g) := rfl

@[simp, grind =]
lemma isPositiveBilin_iff {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} :
    IsPositiveBilin q ↔ ∀ f g : C_c(X, ℝ), 0 ≤ f → 0 ≤ g → 0 ≤ q f g := Iff.rfl

/-- Locality of a bilinear form `q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ`. -/
@[expose] def IsLocalBilin (q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f g : C_c(X, ℝ), f * g = 0 → q f g = 0

lemma isLocalBilin_def (q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ) :
    IsLocalBilin q = (∀ f g : C_c(X, ℝ), f * g = 0 → q f g = 0) := rfl

@[simp, grind =]
lemma isLocalBilin_iff {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} :
    IsLocalBilin q ↔ ∀ f g : C_c(X, ℝ), f * g = 0 → q f g = 0 := Iff.rfl

/-- Monotonicity of a bilinear form `q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ`. -/
@[expose] def IsMonotoneBilin (q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f g : C_c(X, ℝ), |f| ≤ |g| → q f f ≤ q g g

lemma isMonotoneBilin_def (q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ) :
    IsMonotoneBilin q = (∀ f g : C_c(X, ℝ), |f| ≤ |g| → q f f ≤ q g g) := rfl

@[simp, grind =]
lemma isMonotoneBilin_iff {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} :
    IsMonotoneBilin q ↔ ∀ f g : C_c(X, ℝ), |f| ≤ |g| → q f f ≤ q g g := Iff.rfl

lemma posPart_sub_negPart_cc (f : C_c(X, ℝ)) : (f ⊔ 0) - ((-f) ⊔ 0) = f := by
  ext x
  simp only [coe_sub, Pi.sub_apply, coe_sup, Pi.sup_apply, coe_zero, Pi.zero_apply, coe_neg,
    Pi.neg_apply]
  rcases le_total 0 (f x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

lemma posPart_add_negPart_cc (f : C_c(X, ℝ)) : (f ⊔ 0) + ((-f) ⊔ 0) = |f| := by
  ext x
  change ((f ⊔ 0) x) + (((-f) ⊔ 0) x) = ((f ⊔ (-f)) x)
  simp only [coe_sup, Pi.sup_apply, coe_zero, Pi.zero_apply, coe_neg, Pi.neg_apply]
  rw [← abs_eq_max_neg]
  rcases le_total 0 (f x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

lemma posPart_mul_negPart_cc (f : C_c(X, ℝ)) : (f ⊔ 0) * ((-f) ⊔ 0) = 0 := by
  ext x
  simp only [coe_mul, Pi.mul_apply, coe_sup, Pi.sup_apply, coe_zero, Pi.zero_apply, coe_neg,
    Pi.neg_apply]
  rcases le_total 0 (f x) with hx | hx
  · rw [max_eq_right (neg_nonpos.mpr hx), mul_zero]
  · rw [max_eq_right hx, zero_mul]

/-- For a positive form on a sublattice `D`, `|q f g| ≤ q |f| |g|`. -/
theorem abs_apply_le_abs_of_isPositiveOn {D : Submodule ℝ C_c(X, ℝ)} {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hlat : IsSublattice D) (hpos : IsPositiveOn q) (f g : D) :
    |q f g| ≤ q ⟨|f.1|, hlat.abs_mem f.2⟩ ⟨|g.1|, hlat.abs_mem g.2⟩ := by
  let fp : D := ⟨f.1 ⊔ 0, hlat.posPart_mem f.2⟩
  let fn : D := ⟨(-f.1) ⊔ 0, hlat.negPart_mem f.2⟩
  let gp : D := ⟨g.1 ⊔ 0, hlat.posPart_mem g.2⟩
  let gn : D := ⟨(-g.1) ⊔ 0, hlat.negPart_mem g.2⟩
  have hf_sub : f = fp - fn := Subtype.ext (posPart_sub_negPart_cc f.1).symm
  have hg_sub : g = gp - gn := Subtype.ext (posPart_sub_negPart_cc g.1).symm
  have hf_abs : (⟨|f.1|, hlat.abs_mem f.2⟩ : D) = fp + fn :=
    Subtype.ext (posPart_add_negPart_cc f.1).symm
  have hg_abs : (⟨|g.1|, hlat.abs_mem g.2⟩ : D) = gp + gn :=
    Subtype.ext (posPart_add_negPart_cc g.1).symm
  have hpp : 0 ≤ q fp gp := hpos fp gp le_sup_right le_sup_right
  have hpn : 0 ≤ q fp gn := hpos fp gn le_sup_right le_sup_right
  have hnp : 0 ≤ q fn gp := hpos fn gp le_sup_right le_sup_right
  have hnn : 0 ≤ q fn gn := hpos fn gn le_sup_right le_sup_right
  conv_lhs => rw [hf_sub, hg_sub]
  conv_rhs => rw [hf_abs, hg_abs]
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  rw [abs_le]
  constructor <;> linarith

/-- On any sublattice `D ≤ C_c(X, ℝ)`, positivity together with locality is equivalent to
monotonicity for symmetric bilinear forms. -/
theorem isPositiveOn_and_isLocalOn_iff_isMonotoneOn {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f) (hlat : IsSublattice D) :
    (IsPositiveOn q ∧ IsLocalOn q) ↔ IsMonotoneOn q := by
  constructor
  · rintro ⟨hpos, hloc⟩ f g hfg
    let fa : D := ⟨|f.1|, hlat.abs_mem f.2⟩
    let ga : D := ⟨|g.1|, hlat.abs_mem g.2⟩
    have hfa_le : (0 : C_c(X, ℝ)) ≤ fa := abs_nonneg _
    have hdiff_le : (0 : C_c(X, ℝ)) ≤ ga - fa := sub_nonneg.mpr hfg
    have hmono_abs : q fa fa ≤ q ga ga := by
      have h1 : 0 ≤ q (ga - fa) ga := hpos (ga - fa) ga hdiff_le (abs_nonneg _)
      have h2 : 0 ≤ q fa (ga - fa) := hpos fa (ga - fa) hfa_le hdiff_le
      simp only [map_sub, LinearMap.sub_apply, hsymm fa ga] at h1 h2
      linarith
    have hfp : f = ⟨f.1 ⊔ 0, hlat.posPart_mem f.2⟩ - ⟨(-f.1) ⊔ 0, hlat.negPart_mem f.2⟩ :=
      Subtype.ext (posPart_sub_negPart_cc f.1).symm
    have hfa_eq : fa = ⟨f.1 ⊔ 0, hlat.posPart_mem f.2⟩ + ⟨(-f.1) ⊔ 0, hlat.negPart_mem f.2⟩ :=
      Subtype.ext (posPart_add_negPart_cc f.1).symm
    have hloc_pn : q ⟨f.1 ⊔ 0, hlat.posPart_mem f.2⟩ ⟨(-f.1) ⊔ 0, hlat.negPart_mem f.2⟩ = 0 :=
      hloc _ _ (posPart_mul_negPart_cc f.1)
    have hq_abs : q f f = q fa fa := by
      conv_lhs => rw [hfp]
      conv_rhs => rw [hfa_eq]
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        hsymm ⟨(-f.1) ⊔ 0, hlat.negPart_mem f.2⟩ ⟨f.1 ⊔ 0, hlat.posPart_mem f.2⟩, hloc_pn]
      ring
    have hgp : g = ⟨g.1 ⊔ 0, hlat.posPart_mem g.2⟩ - ⟨(-g.1) ⊔ 0, hlat.negPart_mem g.2⟩ :=
      Subtype.ext (posPart_sub_negPart_cc g.1).symm
    have hga_eq : ga = ⟨g.1 ⊔ 0, hlat.posPart_mem g.2⟩ + ⟨(-g.1) ⊔ 0, hlat.negPart_mem g.2⟩ :=
      Subtype.ext (posPart_add_negPart_cc g.1).symm
    have hloc_gp : q ⟨g.1 ⊔ 0, hlat.posPart_mem g.2⟩ ⟨(-g.1) ⊔ 0, hlat.negPart_mem g.2⟩ = 0 :=
      hloc _ _ (posPart_mul_negPart_cc g.1)
    have hqg_abs : q g g = q ga ga := by
      conv_lhs => rw [hgp]
      conv_rhs => rw [hga_eq]
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        hsymm ⟨(-g.1) ⊔ 0, hlat.negPart_mem g.2⟩ ⟨g.1 ⊔ 0, hlat.posPart_mem g.2⟩, hloc_gp]
      ring
    linarith
  · intro hmon
    refine ⟨fun f g hf hg ↦ ?_, fun f g hfg ↦ ?_⟩
    · have hle : |(f - g : D).1| ≤ |(f + g : D).1| := fun x ↦ by
        change |f.1 x - g.1 x| ≤ |f.1 x + g.1 x|
        have hfx : (0 : ℝ) ≤ f.1 x := hf x
        have hgx : (0 : ℝ) ≤ g.1 x := hg x
        rw [abs_of_nonneg (add_nonneg hfx hgx), abs_le]
        exact ⟨by linarith, by linarith⟩
      have hle_q := hmon (f - g) (f + g) hle
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hsymm g f] at hle_q
      linarith
    · have hmul : ∀ x : X, f.1 x * g.1 x = 0 := fun x ↦ by
        have hx := DFunLike.congr_fun hfg x
        simpa only [coe_mul, Pi.mul_apply, coe_zero, Pi.zero_apply] using hx
      have hle1 : |(f + g : D).1| ≤ |(f - g : D).1| := fun x ↦ by
        change |f.1 x + g.1 x| ≤ |f.1 x - g.1 x|
        rcases mul_eq_zero.mp (hmul x) with h0 | h0 <;> simp [h0]
      have hle2 : |(f - g : D).1| ≤ |(f + g : D).1| := fun x ↦ by
        change |f.1 x - g.1 x| ≤ |f.1 x + g.1 x|
        rcases mul_eq_zero.mp (hmul x) with h0 | h0 <;> simp [h0]
      have h1 := hmon (f + g) (f - g) hle1
      have h2 := hmon (f - g) (f + g) hle2
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsymm g f] at h1 h2
      linarith

end SublatticeAndPredicates

/-! ### Section 2: Lemma A.1 — Continuity on Compact Slices and Unique Extension -/

private lemma tsupport_posPart_subset {X : Type*} [TopologicalSpace X] (f : C_c(X, ℝ)) :
    tsupport ((f ⊔ 0 : C_c(X, ℝ)) : X → ℝ) ⊆ tsupport (f : X → ℝ) := by
  refine closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_) isClosed_closure
  change max (f x) 0 = 0
  simp [h0]

private lemma tsupport_negPart_subset {X : Type*} [TopologicalSpace X] (f : C_c(X, ℝ)) :
    tsupport (((-f) ⊔ 0 : C_c(X, ℝ)) : X → ℝ) ⊆ tsupport (f : X → ℝ) := by
  refine closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_) isClosed_closure
  change max (-f x) 0 = 0
  simp [h0]

private lemma tsupport_inf_nonneg_subset {X : Type*} [TopologicalSpace X] (f g : C_c(X, ℝ))
    (hf : (0 : C_c(X, ℝ)) ≤ f) (hg : (0 : C_c(X, ℝ)) ≤ g) :
    tsupport ((f ⊓ g : C_c(X, ℝ)) : X → ℝ) ⊆ tsupport (f : X → ℝ) ∩ tsupport (g : X → ℝ) := by
  refine closure_minimal (fun x hx ↦ ⟨subset_tsupport _ fun h0 ↦ hx ?_,
      subset_tsupport _ fun h0 ↦ hx ?_⟩) (isClosed_closure.inter isClosed_closure)
  · change min (f x) (g x) = 0
    have hgx : (0 : ℝ) ≤ g x := hg x
    rw [h0, min_eq_left hgx]
  · change min (f x) (g x) = 0
    have hfx : (0 : ℝ) ≤ f x := hf x
    rw [h0, min_eq_right hfx]

private lemma tsupport_smul_cc_subset {X : Type*} [TopologicalSpace X] (c : ℝ) (f : C_c(X, ℝ)) :
    tsupport ((c • f : C_c(X, ℝ)) : X → ℝ) ⊆ tsupport (f : X → ℝ) := by
  refine closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_) isClosed_closure
  change c * f x = 0
  simp [h0]

section LemmaA1

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

private lemma exists_nonneg_ge_on_isCompact {D : Submodule ℝ C_c(X, ℝ)}
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) {K : Set X} (hK : IsCompact K)
    (M : ℝ) :
    ∃ θ : D, (0 : C_c(X, ℝ)) ≤ θ.1 ∧ ∀ x ∈ K, M ≤ θ.1 x := by
  obtain ⟨χ, hχK, hχ_cpt, -, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let χcc : C_c(X, ℝ) := (M + 1) • (⟨χ, hχ_cpt⟩ : C_c(X, ℝ))
  obtain ⟨η, hηD, hη_dist⟩ := hdense χcc (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨⟨η ⊔ 0, hlat.posPart_mem hηD⟩, le_sup_right, fun x hxK ↦ ?_⟩
  have h1 : |η x - χcc x| < 1 / 2 := (abs_apply_le_supNorm (η - χcc) x).trans_lt hη_dist
  have hχx : χcc x = M + 1 := by
    change (M + 1) * χ x = M + 1
    rw [hχK hxK, Pi.one_apply, mul_one]
  rw [hχx] at h1
  have h2 : M + 1 / 2 ≤ η x := by linarith [(abs_lt.mp h1).1]
  exact (by linarith : M ≤ η x).trans (le_sup_left : η x ≤ (η ⊔ 0) x)

/-- **Lemma A.1(a) (Uniform norm bound on compact-support slices)**: for a positive symmetric
bilinear form `q` on a uniformly dense sublattice `D ≤ C_c(X, ℝ)` and every compact `K ⊆ X`,
there exists a constant `C ≥ 0` such that `|q f g| ≤ C * supNorm f * supNorm g` for all
`f, g ∈ D` with `tsupport f ⊆ K` and `tsupport g ⊆ K`. -/
theorem norm_apply_le_of_tsupport_subset {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f)
    (hpos : IsPositiveOn q) (hlat : IsSublattice D) (hdense : IsUniformlyDense D)
    {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : D, tsupport (f : X → ℝ) ⊆ K → tsupport (g : X → ℝ) ⊆ K →
      |q f g| ≤ C * supNorm f.1 * supNorm g.1 := by
  obtain ⟨θ, hθ0, hθK⟩ := exists_nonneg_ge_on_isCompact hlat hdense hK 1
  refine ⟨4 * q θ θ, mul_nonneg (by norm_num) (hpos θ θ hθ0 hθ0), fun f g hfK hgK ↦ ?_⟩
  have hnonneg_bound : ∀ u v : D, (0 : C_c(X, ℝ)) ≤ u.1 → (0 : C_c(X, ℝ)) ≤ v.1 →
      tsupport (u : X → ℝ) ⊆ K → tsupport (v : X → ℝ) ⊆ K →
      0 ≤ q u v ∧ q u v ≤ supNorm u.1 * supNorm v.1 * q θ θ := by
    intro u v hu0 hv0 huK hvK
    have hquv0 : 0 ≤ q u v := hpos u v hu0 hv0
    refine ⟨hquv0, ?_⟩
    have haux : ∀ a b : D, (0 : C_c(X, ℝ)) ≤ a.1 → (0 : C_c(X, ℝ)) ≤ b.1 →
        tsupport (a : X → ℝ) ⊆ K → tsupport (b : X → ℝ) ⊆ K →
        q (supNorm a.1 • θ) b - q (supNorm b.1 • θ) a ≤ 0 →
        q a b ≤ supNorm a.1 * supNorm b.1 * q θ θ := by
      intro a b ha0 hb0 haK hbK hord
      have h1 : (0 : C_c(X, ℝ)) ≤ supNorm a.1 • θ.1 - a.1 := fun x ↦ by
        change 0 ≤ supNorm a.1 * θ.1 x - a.1 x
        by_cases hx : x ∈ tsupport (a : X → ℝ)
        · have ha_le : a.1 x ≤ supNorm a.1 := (le_abs_self _).trans (abs_apply_le_supNorm a.1 x)
          have hmul : supNorm a.1 * 1 ≤ supNorm a.1 * θ.1 x :=
            mul_le_mul_of_nonneg_left (hθK x (haK hx)) (supNorm_nonneg a.1)
          linarith
        · rw [image_eq_zero_of_notMem_tsupport hx, sub_zero]
          exact mul_nonneg (supNorm_nonneg a.1) (hθ0 x)
      have h2 : (0 : C_c(X, ℝ)) ≤ supNorm b.1 • θ.1 + b.1 := fun x ↦ by
        change 0 ≤ supNorm b.1 * θ.1 x + b.1 x
        exact add_nonneg (mul_nonneg (supNorm_nonneg b.1) (hθ0 x)) (hb0 x)
      have hnn := hpos (supNorm a.1 • θ - a) (supNorm b.1 • θ + b) h1 h2
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hsymm a θ] at hnn hord
      linarith
    rcases le_total (q (supNorm u.1 • θ) v) (q (supNorm v.1 • θ) u) with hord | hord
    · exact haux u v hu0 hv0 huK hvK (sub_nonpos.mpr hord)
    · rw [hsymm u v, mul_comm (supNorm u.1) (supNorm v.1)]
      exact haux v u hv0 hu0 hvK huK (sub_nonpos.mpr hord)
  let fp : D := ⟨f.1 ⊔ 0, hlat.posPart_mem f.2⟩
  let fn : D := ⟨(-f.1) ⊔ 0, hlat.negPart_mem f.2⟩
  let gp : D := ⟨g.1 ⊔ 0, hlat.posPart_mem g.2⟩
  let gn : D := ⟨(-g.1) ⊔ 0, hlat.negPart_mem g.2⟩
  have hfp_sub : tsupport (fp : X → ℝ) ⊆ K := (tsupport_posPart_subset f.1).trans hfK
  have hfn_sub : tsupport (fn : X → ℝ) ⊆ K := (tsupport_negPart_subset f.1).trans hfK
  have hgp_sub : tsupport (gp : X → ℝ) ⊆ K := (tsupport_posPart_subset g.1).trans hgK
  have hgn_sub : tsupport (gn : X → ℝ) ⊆ K := (tsupport_negPart_subset g.1).trans hgK
  have h1 := hnonneg_bound fp gp le_sup_right le_sup_right hfp_sub hgp_sub
  have h2 := hnonneg_bound fp gn le_sup_right le_sup_right hfp_sub hgn_sub
  have h3 := hnonneg_bound fn gp le_sup_right le_sup_right hfn_sub hgp_sub
  have h4 := hnonneg_bound fn gn le_sup_right le_sup_right hfn_sub hgn_sub
  have hqθ : 0 ≤ q θ θ := hpos θ θ hθ0 hθ0
  have hring : supNorm f.1 * supNorm g.1 * q θ θ = q θ θ * supNorm f.1 * supNorm g.1 := by ring
  have hb1 : q fp gp ≤ q θ θ * supNorm f.1 * supNorm g.1 := hring ▸
    h1.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (supNorm_posPart_le f.1) (supNorm_posPart_le g.1)
        (supNorm_nonneg _) (supNorm_nonneg _)) hqθ)
  have hb2 : q fp gn ≤ q θ θ * supNorm f.1 * supNorm g.1 := hring ▸
    h2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (supNorm_posPart_le f.1) (supNorm_negPart_le g.1)
        (supNorm_nonneg _) (supNorm_nonneg _)) hqθ)
  have hb3 : q fn gp ≤ q θ θ * supNorm f.1 * supNorm g.1 := hring ▸
    h3.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (supNorm_negPart_le f.1) (supNorm_posPart_le g.1)
        (supNorm_nonneg _) (supNorm_nonneg _)) hqθ)
  have hb4 : q fn gn ≤ q θ θ * supNorm f.1 * supNorm g.1 := hring ▸
    h4.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (supNorm_negPart_le f.1) (supNorm_negPart_le g.1)
        (supNorm_nonneg _) (supNorm_nonneg _)) hqθ)
  have hf_eq : f = fp - fn := Subtype.ext (posPart_sub_negPart_cc f.1).symm
  have hg_eq : g = gp - gn := Subtype.ext (posPart_sub_negPart_cc g.1).symm
  conv_lhs => rw [hf_eq, hg_eq]
  simp only [map_sub, LinearMap.sub_apply]
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma A.1(a) (Continuity on `D ∩ C(K)`)**: for every compact `K ⊆ X`, `q` is continuous on
`{f : D | tsupport (f : X → ℝ) ⊆ K}` equipped with the uniform metric via `toZeroAtInfty`. -/
theorem continuousOn_compactSlice_of_isPositiveOn {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f)
    (hpos : IsPositiveOn q) (hlat : IsSublattice D) (hdense : IsUniformlyDense D)
    {K : Set X} (hK : IsCompact K) :
    ∀ f₀ : D, tsupport (f₀ : X → ℝ) ⊆ K → ∀ {ε : ℝ}, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : D, tsupport (f : X → ℝ) ⊆ K → supNorm (f.1 - f₀.1) < δ →
        |q f f - q f₀ f₀| < ε := by
  obtain ⟨C, hC0, hC⟩ := norm_apply_le_of_tsupport_subset hsymm hpos hlat hdense hK
  intro f₀ hf₀K ε hε
  let M : ℝ := (C + 1) * (2 * supNorm f₀.1 + 2)
  have hM : 0 < M := by have := supNorm_nonneg f₀.1; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun f hfK hdiff ↦ ?_⟩
  have hsubK : tsupport ((f - f₀ : D) : X → ℝ) ⊆ K :=
    (tsupport_sub (f : X → ℝ) f₀).trans (union_subset hfK hf₀K)
  have haddK : tsupport ((f + f₀ : D) : X → ℝ) ⊆ K :=
    (tsupport_add (f : X → ℝ) f₀).trans (union_subset hfK hf₀K)
  have hdiff_one : supNorm (f.1 - f₀.1) < 1 := hdiff.trans_le (min_le_left _ _)
  have hadd_le : supNorm (f.1 + f₀.1) ≤ 2 * supNorm f₀.1 + 1 := by
    have heq : f.1 + f₀.1 = (f.1 - f₀.1) + (2 : ℝ) • f₀.1 := by ext x; simp; ring
    rw [heq]
    calc supNorm ((f.1 - f₀.1) + (2 : ℝ) • f₀.1)
        ≤ supNorm (f.1 - f₀.1) + supNorm ((2 : ℝ) • f₀.1) := supNorm_add_le _ _
      _ = supNorm (f.1 - f₀.1) + 2 * supNorm f₀.1 := by
          rw [supNorm_smul (2 : ℝ) f₀.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 + 2 * supNorm f₀.1 := add_le_add hdiff_one.le le_rfl
      _ = 2 * supNorm f₀.1 + 1 := add_comm _ _
  have hid : q f f - q f₀ f₀ = q (f - f₀) (f + f₀) := by
    simp only [map_sub, map_add, LinearMap.sub_apply, hsymm f₀ f]
    ring
  rw [hid]
  have hC_step : |q (f - f₀) (f + f₀)| ≤ C * supNorm (f.1 - f₀.1) * supNorm (f.1 + f₀.1) :=
    hC (f - f₀) (f + f₀) hsubK haddK
  have h1 : supNorm (f.1 - f₀.1) ≥ 0 := supNorm_nonneg _
  have h2 : supNorm (f.1 + f₀.1) ≥ 0 := supNorm_nonneg _
  calc |q (f - f₀) (f + f₀)|
      ≤ C * supNorm (f.1 - f₀.1) * supNorm (f.1 + f₀.1) := hC_step
    _ ≤ (C + 1) * supNorm (f.1 - f₀.1) * (2 * supNorm f₀.1 + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) h1) (by linarith) h2
          (mul_nonneg (by linarith) h1)
    _ = M * supNorm (f.1 - f₀.1) := by ring
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hdiff.trans_le (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma exists_compact_seq_approx {D : Submodule ℝ C_c(X, ℝ)}
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) (φ : C_c(X, ℝ)) :
    ∃ (K : Set X) (u : ℕ → D), IsCompact K ∧ (∀ n, tsupport ((u n : C_c(X, ℝ)) : X → ℝ) ⊆ K) ∧
      Tendsto (fun n ↦ supNorm ((u n : C_c(X, ℝ)) - φ)) atTop (𝓝 0) := by
  have hnonneg_approx : ∀ ψ : C_c(X, ℝ), 0 ≤ ψ →
      ∃ (K : Set X) (u : ℕ → D), IsCompact K ∧ (∀ n, tsupport ((u n : C_c(X, ℝ)) : X → ℝ) ⊆ K) ∧
        Tendsto (fun n ↦ supNorm ((u n : C_c(X, ℝ)) - ψ)) atTop (𝓝 0) := by
    intro ψ hψ0
    obtain ⟨θ, hθ0, hθK⟩ :=
      exists_nonneg_ge_on_isCompact hlat hdense ψ.hasCompactSupport (supNorm ψ)
    have hψ_le_θ : ψ ≤ θ.1 := fun x ↦ by
      by_cases hx : x ∈ tsupport (ψ : X → ℝ)
      · exact ((le_abs_self (ψ x)).trans (abs_apply_le_supNorm ψ x)).trans (hθK x hx)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        exact hθ0 x
    have happrox : ∀ n : ℕ, ∃ v : D,
        supNorm (v.1 - ψ) < 1 / ((n : ℝ) + 1) := fun n ↦
      let ⟨v, hvD, hv⟩ := hdense ψ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      ⟨⟨v, hvD⟩, hv⟩
    choose v hv using happrox
    let u : ℕ → D := fun n ↦ ⟨((v n).1 ⊔ 0) ⊓ θ.1, hlat.inf_mem (hlat.posPart_mem (v n).2) θ.2⟩
    refine ⟨tsupport (θ.1 : X → ℝ), u, θ.1.hasCompactSupport, fun n ↦ ?_, ?_⟩
    · refine closure_minimal ?_ isClosed_closure
      intro x hx
      rw [Function.mem_support] at hx
      refine subset_tsupport _ (fun hθx ↦ hx ?_)
      have hle : (u n).1 x ≤ θ.1 x := inf_le_right
      have hge : 0 ≤ (u n).1 x := le_inf le_sup_right (hθ0 x)
      rw [hθx] at hle
      exact le_antisymm hle hge
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)]
      have hpt : ∀ x : X, |(u n).1 x - ψ x| ≤ |(v n).1 x - ψ x| := fun x ↦ by
        change |min (max ((v n).1 x) 0) (θ.1 x) - ψ x| ≤ |(v n).1 x - ψ x|
        have h1 : 0 ≤ ψ x := hψ0 x
        have h2 : ψ x ≤ θ.1 x := hψ_le_θ x
        have hθ0x : 0 ≤ θ.1 x := hθ0 x
        rcases le_total ((v n).1 x) 0 with hvn0 | hvn0
        · rw [max_eq_right hvn0, min_eq_left hθ0x, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
          rw [abs_of_nonpos (sub_nonpos.mpr (hvn0.trans h1)), neg_sub]
          linarith
        · rcases le_total ((v n).1 x) (θ.1 x) with hvnθ | hvnθ
          · rw [max_eq_left hvn0, min_eq_left hvnθ]
          · rw [max_eq_left hvn0, min_eq_right hvnθ, abs_of_nonneg (sub_nonneg.mpr h2),
              abs_of_nonneg (sub_nonneg.mpr (h2.trans hvnθ))]
            linarith
      have hsup : supNorm ((u n).1 - ψ) ≤ supNorm ((v n).1 - ψ) :=
        (supNorm_le_iff (supNorm_nonneg _)).mpr fun x ↦
          (hpt x).trans (abs_apply_le_supNorm ((v n).1 - ψ) x)
      have h1div : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact hsup.trans_lt ((hv n).trans (h1div.trans_lt hN))
  obtain ⟨Kp, up, hKp, hupK, hup⟩ := hnonneg_approx (φ ⊔ 0) le_sup_right
  obtain ⟨Kn, un, hKn, hunK, hun⟩ := hnonneg_approx ((-φ) ⊔ 0) le_sup_right
  refine ⟨Kp ∪ Kn, fun n ↦ up n - un n, hKp.union hKn, fun n ↦ ?_, ?_⟩
  · exact (tsupport_sub (up n).1 (un n).1).trans
      (union_subset ((hupK n).trans subset_union_left) ((hunK n).trans subset_union_right))
  · have heq : ∀ n : ℕ, supNorm ((up n - un n : D).1 - φ) ≤
        supNorm ((up n).1 - (φ ⊔ 0)) + supNorm ((un n).1 - ((-φ) ⊔ 0)) := fun n ↦ by
      have hdecomp : (up n - un n : D).1 - φ =
          ((up n).1 - (φ ⊔ 0)) - ((un n).1 - ((-φ) ⊔ 0)) := by
        have hsub := posPart_sub_negPart_cc φ
        ext x
        have h1 : (φ ⊔ 0) x - ((-φ) ⊔ 0) x = φ x := DFunLike.congr_fun hsub x
        change (up n).1 x - (un n).1 x - φ x =
          ((up n).1 x - (φ ⊔ 0) x) - ((un n).1 x - ((-φ) ⊔ 0) x)
        linarith
      rw [hdecomp]
      exact supNorm_sub_le _ _
    exact squeeze_zero (fun n ↦ supNorm_nonneg _) heq (by simpa only [add_zero] using hup.add hun)

private lemma cauchy_bilin_on_compact {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f)
    (hpos : IsPositiveOn q) (hlat : IsSublattice D) (hdense : IsUniformlyDense D)
    {K : Set X} (hK : IsCompact K) {u v : ℕ → D} {f g : C_c(X, ℝ)}
    (huK : ∀ n, tsupport ((u n : C_c(X, ℝ)) : X → ℝ) ⊆ K)
    (hvK : ∀ n, tsupport ((v n : C_c(X, ℝ)) : X → ℝ) ⊆ K)
    (hu : Tendsto (fun n ↦ supNorm ((u n : C_c(X, ℝ)) - f)) atTop (𝓝 0))
    (hv : Tendsto (fun n ↦ supNorm ((v n : C_c(X, ℝ)) - g)) atTop (𝓝 0)) :
    CauchySeq (fun n ↦ q (u n) (v n)) := by
  obtain ⟨C, hC0, hC⟩ := norm_apply_le_of_tsupport_subset hsymm hpos hlat hdense hK
  have hbd_u : ∀ n, supNorm (u n).1 ≤ supNorm ((u n).1 - f) + supNorm f := fun n ↦ by
    have h : (u n).1 = ((u n).1 - f) + f := (sub_add_cancel _ _).symm
    conv_lhs => rw [h]
    exact supNorm_add_le _ _
  have hbd_v : ∀ n, supNorm (v n).1 ≤ supNorm ((v n).1 - g) + supNorm g := fun n ↦ by
    have h : (v n).1 = ((v n).1 - g) + g := (sub_add_cancel _ _).symm
    conv_lhs => rw [h]
    exact supNorm_add_le _ _
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let Mu : ℝ := supNorm f + 1
  let Mv : ℝ := supNorm g + 1
  have hMu : 0 < Mu := by have := supNorm_nonneg f; positivity
  have hMv : 0 < Mv := by have := supNorm_nonneg g; positivity
  let D₀ : ℝ := (C + 1) * (Mu + Mv)
  have hD₀ : 0 < D₀ := by positivity
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hu (min 1 (ε / (4 * D₀)))
    (lt_min zero_lt_one (div_pos hε (by positivity)))
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hv (min 1 (ε / (4 * D₀)))
    (lt_min zero_lt_one (div_pos hε (by positivity)))
  refine ⟨max N1 N2, fun m hm n hn ↦ ?_⟩
  have hm1 := hN1 m ((le_max_left _ _).trans hm)
  have hn1 := hN1 n ((le_max_left _ _).trans hn)
  have hm2 := hN2 m ((le_max_right _ _).trans hm)
  have hn2 := hN2 n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)] at hm1 hn1 hm2 hn2
  have hdu : supNorm (u m - u n).1 < ε / (2 * D₀) := by
    have heq : (u m - u n).1 = ((u m).1 - f) - ((u n).1 - f) := by ext x; simp
    rw [heq]
    calc supNorm (((u m).1 - f) - ((u n).1 - f))
        ≤ supNorm ((u m).1 - f) + supNorm ((u n).1 - f) := supNorm_sub_le _ _
      _ < ε / (4 * D₀) + ε / (4 * D₀) := add_lt_add (hm1.trans_le (min_le_right _ _))
            (hn1.trans_le (min_le_right _ _))
      _ = ε / (2 * D₀) := by ring_nf
  have hdv : supNorm (v m - v n).1 < ε / (2 * D₀) := by
    have heq : (v m - v n).1 = ((v m).1 - g) - ((v n).1 - g) := by ext x; simp
    rw [heq]
    calc supNorm (((v m).1 - g) - ((v n).1 - g))
        ≤ supNorm ((v m).1 - g) + supNorm ((v n).1 - g) := supNorm_sub_le _ _
      _ < ε / (4 * D₀) + ε / (4 * D₀) := add_lt_add (hm2.trans_le (min_le_right _ _))
            (hn2.trans_le (min_le_right _ _))
      _ = ε / (2 * D₀) := by ring_nf
  have hum : supNorm (u m).1 ≤ Mu :=
    (hbd_u m).trans (by linarith [hm1.trans_le (min_le_left _ _)])
  have hvn : supNorm (v n).1 ≤ Mv :=
    (hbd_v n).trans (by linarith [hn2.trans_le (min_le_left _ _)])
  have hid : q (u m) (v m) - q (u n) (v n) = q (u m) (v m - v n) + q (u m - u n) (v n) := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [Real.dist_eq, hid]
  have h1 := hC (u m) (v m - v n) (huK m) ((tsupport_sub (v m).1 (v n).1).trans
    (union_subset (hvK m) (hvK n)))
  have h2 := hC (u m - u n) (v n) ((tsupport_sub (u m).1 (u n).1).trans
    (union_subset (huK m) (huK n))) (hvK n)
  have hterm1 : C * supNorm (u m).1 * supNorm (v m - v n).1 ≤
      (C + 1) * Mu * supNorm (v m - v n).1 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hum (supNorm_nonneg _) (by linarith)) (supNorm_nonneg _)
  have hterm2 : C * supNorm (u m - u n).1 * supNorm (v n).1 ≤
      (C + 1) * supNorm (u m - u n).1 * Mv :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (supNorm_nonneg _)) hvn
      (supNorm_nonneg _) (mul_nonneg (by linarith) (supNorm_nonneg _))
  calc |q (u m) (v m - v n) + q (u m - u n) (v n)|
      ≤ |q (u m) (v m - v n)| + |q (u m - u n) (v n)| := abs_add_le _ _
    _ ≤ C * supNorm (u m).1 * supNorm (v m - v n).1 +
          C * supNorm (u m - u n).1 * supNorm (v n).1 := add_le_add h1 h2
    _ ≤ (C + 1) * Mu * supNorm (v m - v n).1 + (C + 1) * supNorm (u m - u n).1 * Mv :=
        add_le_add hterm1 hterm2
    _ < (C + 1) * Mu * (ε / (2 * D₀)) + (C + 1) * (ε / (2 * D₀)) * Mv := by
        have hlt1 : (C + 1) * Mu * supNorm (v m - v n).1 < (C + 1) * Mu * (ε / (2 * D₀)) :=
          mul_lt_mul_of_pos_left hdv (by positivity)
        have hlt2 : (C + 1) * supNorm (u m - u n).1 * Mv < (C + 1) * (ε / (2 * D₀)) * Mv :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdu (by positivity)) hMv
        exact add_lt_add hlt1 hlt2
    _ = ε / 2 := by dsimp only [D₀]; field_simp [hD₀.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_bilin_diff_on_compact {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f)
    (hpos : IsPositiveOn q) (hlat : IsSublattice D) (hdense : IsUniformlyDense D)
    {K : Set X} (hK : IsCompact K) {u₁ u₂ v₁ v₂ : ℕ → D} {f g : C_c(X, ℝ)}
    (hu₁K : ∀ n, tsupport ((u₁ n : C_c(X, ℝ)) : X → ℝ) ⊆ K)
    (hu₂K : ∀ n, tsupport ((u₂ n : C_c(X, ℝ)) : X → ℝ) ⊆ K)
    (hv₁K : ∀ n, tsupport ((v₁ n : C_c(X, ℝ)) : X → ℝ) ⊆ K)
    (hv₂K : ∀ n, tsupport ((v₂ n : C_c(X, ℝ)) : X → ℝ) ⊆ K)
    (hu₁ : Tendsto (fun n ↦ supNorm ((u₁ n : C_c(X, ℝ)) - f)) atTop (𝓝 0))
    (hu₂ : Tendsto (fun n ↦ supNorm ((u₂ n : C_c(X, ℝ)) - f)) atTop (𝓝 0))
    (hv₁ : Tendsto (fun n ↦ supNorm ((v₁ n : C_c(X, ℝ)) - g)) atTop (𝓝 0))
    (hv₂ : Tendsto (fun n ↦ supNorm ((v₂ n : C_c(X, ℝ)) - g)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ q (u₁ n) (v₁ n) - q (u₂ n) (v₂ n)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := norm_apply_le_of_tsupport_subset hsymm hpos hlat hdense hK
  have hdu : Tendsto (fun n ↦ supNorm (u₁ n - u₂ n).1) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ supNorm_nonneg _) (fun n ↦ ?_)
      (by simpa only [add_zero] using hu₁.add hu₂)
    have heq : (u₁ n - u₂ n).1 = ((u₁ n).1 - f) - ((u₂ n).1 - f) := by ext x; simp
    rw [heq]; exact supNorm_sub_le _ _
  have hdv : Tendsto (fun n ↦ supNorm (v₁ n - v₂ n).1) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ supNorm_nonneg _) (fun n ↦ ?_)
      (by simpa only [add_zero] using hv₁.add hv₂)
    have heq : (v₁ n - v₂ n).1 = ((v₁ n).1 - g) - ((v₂ n).1 - g) := by ext x; simp
    rw [heq]; exact supNorm_sub_le _ _
  have hbu₁ : Tendsto (fun n ↦ supNorm (u₁ n).1) atTop (𝓝 (supNorm f)) := by
    have hbd : ∀ n, |supNorm (u₁ n).1 - supNorm f| ≤ supNorm ((u₁ n).1 - f) := fun n ↦ by
      rw [abs_le]
      constructor
      · have : f = (u₁ n).1 - ((u₁ n).1 - f) := by ext x; simp
        have hle := supNorm_sub_le (u₁ n).1 ((u₁ n).1 - f)
        rw [← this] at hle; linarith
      · have : (u₁ n).1 = ((u₁ n).1 - f) + f := (sub_add_cancel _ _).symm
        have hle := supNorm_add_le ((u₁ n).1 - f) f
        rw [← this] at hle; linarith
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd hu₁)
  have hbv₂ : Tendsto (fun n ↦ supNorm (v₂ n).1) atTop (𝓝 (supNorm g)) := by
    have hbd : ∀ n, |supNorm (v₂ n).1 - supNorm g| ≤ supNorm ((v₂ n).1 - g) := fun n ↦ by
      rw [abs_le]
      constructor
      · have : g = (v₂ n).1 - ((v₂ n).1 - g) := by ext x; simp
        have hle := supNorm_sub_le (v₂ n).1 ((v₂ n).1 - g)
        rw [← this] at hle; linarith
      · have : (v₂ n).1 = ((v₂ n).1 - g) + g := (sub_add_cancel _ _).symm
        have hle := supNorm_add_le ((v₂ n).1 - g) g
        rw [← this] at hle; linarith
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd hv₂)
  have hlim0 : Tendsto
      (fun n ↦ C * supNorm (u₁ n).1 * supNorm (v₁ n - v₂ n).1 +
        C * supNorm (u₁ n - u₂ n).1 * supNorm (v₂ n).1) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ C * supNorm (u₁ n).1 * supNorm (v₁ n - v₂ n).1)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C)).mul hbu₁).mul hdv
    have ht2 : Tendsto (fun n ↦ C * supNorm (u₁ n - u₂ n).1 * supNorm (v₂ n).1)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C)).mul hdu).mul hbv₂
    simpa using ht1.add ht2
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim0)
  have hid : q (u₁ n) (v₁ n) - q (u₂ n) (v₂ n) =
      q (u₁ n) (v₁ n - v₂ n) + q (u₁ n - u₂ n) (v₂ n) := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [Real.norm_eq_abs, hid]
  have h1 := hC (u₁ n) (v₁ n - v₂ n) (hu₁K n)
    ((tsupport_sub (v₁ n).1 (v₂ n).1).trans (union_subset (hv₁K n) (hv₂K n)))
  have h2 := hC (u₁ n - u₂ n) (v₂ n)
    ((tsupport_sub (u₁ n).1 (u₂ n).1).trans (union_subset (hu₁K n) (hu₂K n))) (hv₂K n)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Lemma A.1(b) (Unique positive extension)**: every positive symmetric bilinear form `q` on a
uniformly dense sublattice `D ≤ C_c(X, ℝ)` extends to a bilinear form on `C_c(X, ℝ)`. -/
def extensionOfDenseSublattice {D : Submodule ℝ C_c(X, ℝ)} (q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    (hsymm : ∀ f g : D, q f g = q g f) (hpos : IsPositiveOn q)
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) :
    C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ :=
  let approx (φ : C_c(X, ℝ)) := exists_compact_seq_approx hlat hdense φ
  let val (f g : C_c(X, ℝ)) : ℝ :=
    limUnder atTop fun n ↦
      q ((approx f).choose_spec.choose n) ((approx g).choose_spec.choose n)
  have hval_tendsto : ∀ (f g : C_c(X, ℝ)) (K : Set X) (u v : ℕ → D),
      IsCompact K → (∀ n, tsupport ((u n : C_c(X, ℝ)) : X → ℝ) ⊆ K) →
      (∀ n, tsupport ((v n : C_c(X, ℝ)) : X → ℝ) ⊆ K) →
      Tendsto (fun n ↦ supNorm ((u n : C_c(X, ℝ)) - f)) atTop (𝓝 0) →
      Tendsto (fun n ↦ supNorm ((v n : C_c(X, ℝ)) - g)) atTop (𝓝 0) →
      Tendsto (fun n ↦ q (u n) (v n)) atTop (𝓝 (val f g)) := by
    intro f g K u v hK huK hvK hu hv
    let Kf := (approx f).choose
    let uf := (approx f).choose_spec.choose
    have hKf : IsCompact Kf := (approx f).choose_spec.choose_spec.1
    have hufK : ∀ n, tsupport ((uf n : C_c(X, ℝ)) : X → ℝ) ⊆ Kf :=
      (approx f).choose_spec.choose_spec.2.1
    have huf : Tendsto (fun n ↦ supNorm ((uf n : C_c(X, ℝ)) - f)) atTop (𝓝 0) :=
      (approx f).choose_spec.choose_spec.2.2
    let Kg := (approx g).choose
    let vg := (approx g).choose_spec.choose
    have hKg : IsCompact Kg := (approx g).choose_spec.choose_spec.1
    have hvgK : ∀ n, tsupport ((vg n : C_c(X, ℝ)) : X → ℝ) ⊆ Kg :=
      (approx g).choose_spec.choose_spec.2.1
    have hvg : Tendsto (fun n ↦ supNorm ((vg n : C_c(X, ℝ)) - g)) atTop (𝓝 0) :=
      (approx g).choose_spec.choose_spec.2.2
    have hlim0 : Tendsto (fun n ↦ q (uf n) (vg n)) atTop (𝓝 (val f g)) :=
      (cauchy_bilin_on_compact hsymm hpos hlat hdense
        (hKf.union hKg) (fun n ↦ (hufK n).trans subset_union_left)
        (fun n ↦ (hvgK n).trans subset_union_right) huf hvg).tendsto_limUnder
    have hdiff := tendsto_bilin_diff_on_compact hsymm hpos hlat hdense ((hKf.union hKg).union hK)
      (fun n ↦ (hufK n).trans (subset_union_left.trans subset_union_left))
      (fun n ↦ (huK n).trans subset_union_right)
      (fun n ↦ (hvgK n).trans (subset_union_right.trans subset_union_left))
      (fun n ↦ (hvK n).trans subset_union_right)
      huf hu hvg hv
    simpa using hlim0.sub hdiff
  { toFun := fun f ↦
      { toFun := fun g ↦ val f g
        map_add' := fun g₁ g₂ ↦ by
          obtain ⟨Kf, uf, hKf, hufK, huf⟩ := approx f
          obtain ⟨K1, u1, hK1, hu1K, hu1⟩ := approx g₁
          obtain ⟨K2, u2, hK2, hu2K, hu2⟩ := approx g₂
          let K := (Kf ∪ K1) ∪ K2
          have hK := (hKf.union hK1).union hK2
          have hl1 := hval_tendsto f g₁ K uf u1 hK
            (fun n ↦ (hufK n).trans (subset_union_left.trans subset_union_left))
            (fun n ↦ (hu1K n).trans (subset_union_right.trans subset_union_left)) huf hu1
          have hl2 := hval_tendsto f g₂ K uf u2 hK
            (fun n ↦ (hufK n).trans (subset_union_left.trans subset_union_left))
            (fun n ↦ (hu2K n).trans subset_union_right) huf hu2
          have h12 : Tendsto (fun n ↦ supNorm ((u1 n + u2 n : D).1 - (g₁ + g₂))) atTop (𝓝 0) :=
            squeeze_zero (g := fun n ↦ supNorm ((u1 n).1 - g₁) + supNorm ((u2 n).1 - g₂))
              (fun _ ↦ supNorm_nonneg _) (fun n ↦ by
                have heq : (u1 n + u2 n : D).1 - (g₁ + g₂) =
                    ((u1 n).1 - g₁) + ((u2 n).1 - g₂) := by
                  ext x; simp; ring
                rw [heq]
                exact supNorm_add_le ((u1 n).1 - g₁) ((u2 n).1 - g₂))
              (by simpa only [add_zero] using hu1.add hu2)
          have hlsum := hval_tendsto f (g₁ + g₂) K uf (fun n ↦ u1 n + u2 n) hK
            (fun n ↦ (hufK n).trans (subset_union_left.trans subset_union_left))
            (fun n ↦ (tsupport_add (u1 n).1 (u2 n).1).trans
              (union_subset ((hu1K n).trans (subset_union_right.trans subset_union_left))
                ((hu2K n).trans subset_union_right)))
            huf h12
          have hsum_eq : (fun n ↦ q (uf n) (u1 n + u2 n)) =
              fun n ↦ q (uf n) (u1 n) + q (uf n) (u2 n) := funext fun n ↦ map_add _ _ _
          exact tendsto_nhds_unique hlsum (hsum_eq ▸ hl1.add hl2)
        map_smul' := fun c g ↦ by
          obtain ⟨Kf, uf, hKf, hufK, huf⟩ := approx f
          obtain ⟨Kg, ug, hKg, hugK, hug⟩ := approx g
          let K := Kf ∪ Kg
          have hK := hKf.union hKg
          have hlg := hval_tendsto f g K uf ug hK
            (fun n ↦ (hufK n).trans subset_union_left)
            (fun n ↦ (hugK n).trans subset_union_right) huf hug
          have hcg : Tendsto (fun n ↦ supNorm ((c • ug n : D).1 - c • g)) atTop (𝓝 0) :=
            squeeze_zero (g := fun n ↦ |c| * supNorm ((ug n).1 - g))
              (fun _ ↦ supNorm_nonneg _) (fun n ↦ by
                have heq : (c • ug n : D).1 - c • g = c • ((ug n).1 - g) := by
                  ext x; simp [mul_sub]
                rw [heq, supNorm_smul])
              (by simpa only [mul_zero] using (tendsto_const_nhds (x := |c|)).mul hug)
          have hlsm := hval_tendsto f (c • g) K uf (fun n ↦ c • ug n) hK
            (fun n ↦ (hufK n).trans subset_union_left)
            (fun n ↦ (tsupport_smul_cc_subset c (ug n).1).trans
              ((hugK n).trans subset_union_right))
            huf hcg
          have hsm_eq : (fun n ↦ q (uf n) (c • ug n)) = fun n ↦ c * q (uf n) (ug n) :=
            funext fun n ↦ map_smul _ _ _
          exact tendsto_nhds_unique hlsm (hsm_eq ▸ tendsto_const_nhds.mul hlg) }
    map_add' := fun f₁ f₂ ↦ by
      ext g
      obtain ⟨Kf1, u1, hKf1, hu1K, hu1⟩ := approx f₁
      obtain ⟨Kf2, u2, hKf2, hu2K, hu2⟩ := approx f₂
      obtain ⟨Kg, vg, hKg, hvgK, hvg⟩ := approx g
      let K := (Kf1 ∪ Kf2) ∪ Kg
      have hK := (hKf1.union hKf2).union hKg
      have hl1 := hval_tendsto f₁ g K u1 vg hK
        (fun n ↦ (hu1K n).trans (subset_union_left.trans subset_union_left))
        (fun n ↦ (hvgK n).trans subset_union_right) hu1 hvg
      have hl2 := hval_tendsto f₂ g K u2 vg hK
        (fun n ↦ (hu2K n).trans (subset_union_right.trans subset_union_left))
        (fun n ↦ (hvgK n).trans subset_union_right) hu2 hvg
      have h12 : Tendsto (fun n ↦ supNorm ((u1 n + u2 n : D).1 - (f₁ + f₂))) atTop (𝓝 0) :=
        squeeze_zero (g := fun n ↦ supNorm ((u1 n).1 - f₁) + supNorm ((u2 n).1 - f₂))
          (fun _ ↦ supNorm_nonneg _) (fun n ↦ by
            have heq : (u1 n + u2 n : D).1 - (f₁ + f₂) =
                ((u1 n).1 - f₁) + ((u2 n).1 - f₂) := by
              ext x; simp; ring
            rw [heq]
            exact supNorm_add_le ((u1 n).1 - f₁) ((u2 n).1 - f₂))
          (by simpa only [add_zero] using hu1.add hu2)
      have hlsum := hval_tendsto (f₁ + f₂) g K (fun n ↦ u1 n + u2 n) vg hK
        (fun n ↦ (tsupport_add (u1 n).1 (u2 n).1).trans
          (union_subset ((hu1K n).trans (subset_union_left.trans subset_union_left))
            ((hu2K n).trans (subset_union_right.trans subset_union_left))))
        (fun n ↦ (hvgK n).trans subset_union_right) h12 hvg
      have hsum_eq : (fun n ↦ q (u1 n + u2 n) (vg n)) =
          fun n ↦ q (u1 n) (vg n) + q (u2 n) (vg n) :=
        funext fun n ↦ by simp only [map_add, LinearMap.add_apply]
      exact tendsto_nhds_unique hlsum (hsum_eq ▸ hl1.add hl2)
    map_smul' := fun c f ↦ by
      ext g
      obtain ⟨Kf, uf, hKf, hufK, huf⟩ := approx f
      obtain ⟨Kg, vg, hKg, hvgK, hvg⟩ := approx g
      let K := Kf ∪ Kg
      have hK := hKf.union hKg
      have hlf := hval_tendsto f g K uf vg hK
        (fun n ↦ (hufK n).trans subset_union_left)
        (fun n ↦ (hvgK n).trans subset_union_right) huf hvg
      have hcf : Tendsto (fun n ↦ supNorm ((c • uf n : D).1 - c • f)) atTop (𝓝 0) :=
        squeeze_zero (g := fun n ↦ |c| * supNorm ((uf n).1 - f))
          (fun _ ↦ supNorm_nonneg _) (fun n ↦ by
            have heq : (c • uf n : D).1 - c • f = c • ((uf n).1 - f) := by
              ext x; simp [mul_sub]
            rw [heq, supNorm_smul])
          (by simpa only [mul_zero] using (tendsto_const_nhds (x := |c|)).mul huf)
      have hlsm := hval_tendsto (c • f) g K (fun n ↦ c • uf n) vg hK
        (fun n ↦ (tsupport_smul_cc_subset c (uf n).1).trans
          ((hufK n).trans subset_union_left))
        (fun n ↦ (hvgK n).trans subset_union_right) hcf hvg
      have hsm_eq : (fun n ↦ q (c • uf n) (vg n)) = fun n ↦ c * q (uf n) (vg n) :=
        funext fun n ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact tendsto_nhds_unique hlsm (hsm_eq ▸ tendsto_const_nhds.mul hlf) }

private lemma tendsto_extensionOfDenseSublattice {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f) (hpos : IsPositiveOn q)
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) {f g : C_c(X, ℝ)} {K : Set X}
    (hK : IsCompact K) {u v : ℕ → D}
    (huK : ∀ n, tsupport ((u n : C_c(X, ℝ)) : X → ℝ) ⊆ K)
    (hvK : ∀ n, tsupport ((v n : C_c(X, ℝ)) : X → ℝ) ⊆ K)
    (hu : Tendsto (fun n ↦ supNorm ((u n : C_c(X, ℝ)) - f)) atTop (𝓝 0))
    (hv : Tendsto (fun n ↦ supNorm ((v n : C_c(X, ℝ)) - g)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ q (u n) (v n)) atTop
      (𝓝 (extensionOfDenseSublattice q hsymm hpos hlat hdense f g)) := by
  let Kf := (exists_compact_seq_approx hlat hdense f).choose
  let uf := (exists_compact_seq_approx hlat hdense f).choose_spec.choose
  have hKf : IsCompact Kf := (exists_compact_seq_approx hlat hdense f).choose_spec.choose_spec.1
  have hufK : ∀ n, tsupport ((uf n : C_c(X, ℝ)) : X → ℝ) ⊆ Kf :=
    (exists_compact_seq_approx hlat hdense f).choose_spec.choose_spec.2.1
  have huf : Tendsto (fun n ↦ supNorm ((uf n : C_c(X, ℝ)) - f)) atTop (𝓝 0) :=
    (exists_compact_seq_approx hlat hdense f).choose_spec.choose_spec.2.2
  let Kg := (exists_compact_seq_approx hlat hdense g).choose
  let vg := (exists_compact_seq_approx hlat hdense g).choose_spec.choose
  have hKg : IsCompact Kg := (exists_compact_seq_approx hlat hdense g).choose_spec.choose_spec.1
  have hvgK : ∀ n, tsupport ((vg n : C_c(X, ℝ)) : X → ℝ) ⊆ Kg :=
    (exists_compact_seq_approx hlat hdense g).choose_spec.choose_spec.2.1
  have hvg : Tendsto (fun n ↦ supNorm ((vg n : C_c(X, ℝ)) - g)) atTop (𝓝 0) :=
    (exists_compact_seq_approx hlat hdense g).choose_spec.choose_spec.2.2
  have hlim0 : Tendsto (fun n ↦ q (uf n) (vg n)) atTop
      (𝓝 (extensionOfDenseSublattice q hsymm hpos hlat hdense f g)) :=
    (cauchy_bilin_on_compact hsymm hpos hlat hdense
      (hKf.union hKg) (fun n ↦ (hufK n).trans subset_union_left)
      (fun n ↦ (hvgK n).trans subset_union_right) huf hvg).tendsto_limUnder
  have hdiff := tendsto_bilin_diff_on_compact hsymm hpos hlat hdense ((hKf.union hKg).union hK)
    (fun n ↦ (hufK n).trans (subset_union_left.trans subset_union_left))
    (fun n ↦ (huK n).trans subset_union_right)
    (fun n ↦ (hvgK n).trans (subset_union_right.trans subset_union_left))
    (fun n ↦ (hvK n).trans subset_union_right)
    huf hu hvg hv
  simpa using hlim0.sub hdiff

/-- `extensionOfDenseSublattice` restricts to `q` on `D`. -/
@[simp, grind =]
theorem extensionOfDenseSublattice_coe {D : Submodule ℝ C_c(X, ℝ)} {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hsymm : ∀ f g : D, q f g = q g f) (hpos : IsPositiveOn q)
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) (f g : D) :
    extensionOfDenseSublattice q hsymm hpos hlat hdense f.1 g.1 = q f g := by
  have ht := tendsto_extensionOfDenseSublattice hsymm hpos hlat hdense
    (f := f.1) (g := g.1) (f.1.hasCompactSupport.union g.1.hasCompactSupport)
    (u := fun _ ↦ f) (v := fun _ ↦ g)
    (fun _ ↦ subset_union_left) (fun _ ↦ subset_union_right)
    (by simp) (by simp)
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Symmetry of `extensionOfDenseSublattice`. -/
theorem extensionOfDenseSublattice_symm {D : Submodule ℝ C_c(X, ℝ)} {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hsymm : ∀ f g : D, q f g = q g f) (hpos : IsPositiveOn q)
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) (f g : C_c(X, ℝ)) :
    extensionOfDenseSublattice q hsymm hpos hlat hdense f g =
      extensionOfDenseSublattice q hsymm hpos hlat hdense g f := by
  obtain ⟨Kf, uf, hKf, hufK, huf⟩ := exists_compact_seq_approx hlat hdense f
  obtain ⟨Kg, vg, hKg, hvgK, hvg⟩ := exists_compact_seq_approx hlat hdense g
  have hl1 := tendsto_extensionOfDenseSublattice hsymm hpos hlat hdense (hKf.union hKg)
    (fun n ↦ (hufK n).trans subset_union_left) (fun n ↦ (hvgK n).trans subset_union_right)
    huf hvg
  have hl2 := tendsto_extensionOfDenseSublattice hsymm hpos hlat hdense (hKf.union hKg)
    (fun n ↦ (hvgK n).trans subset_union_right) (fun n ↦ (hufK n).trans subset_union_left)
    hvg huf
  have heq : (fun n ↦ q (uf n) (vg n)) = fun n ↦ q (vg n) (uf n) := funext fun n ↦ hsymm _ _
  exact tendsto_nhds_unique hl1 (heq ▸ hl2)

/-- Nonnegativity of `extensionOfDenseSublattice` when `q` is nonnegative. -/
theorem extensionOfDenseSublattice_nonneg {D : Submodule ℝ C_c(X, ℝ)} {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hsymm : ∀ f g : D, q f g = q g f) (hnonneg : ∀ f : D, 0 ≤ q f f) (hpos : IsPositiveOn q)
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) (f : C_c(X, ℝ)) :
    0 ≤ extensionOfDenseSublattice q hsymm hpos hlat hdense f f := by
  obtain ⟨K, u, hK, huK, hu⟩ := exists_compact_seq_approx hlat hdense f
  have hl := tendsto_extensionOfDenseSublattice hsymm hpos hlat hdense hK huK huK hu hu
  exact ge_of_tendsto hl (Eventually.of_forall fun n ↦ hnonneg (u n))

private lemma exists_nonneg_compact_seq_approx {D : Submodule ℝ C_c(X, ℝ)}
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) {φ : C_c(X, ℝ)} (hφ : 0 ≤ φ) :
    ∃ (K : Set X) (u : ℕ → D), IsCompact K ∧ (∀ n, (0 : C_c(X, ℝ)) ≤ (u n).1) ∧
      (∀ n, tsupport ((u n : C_c(X, ℝ)) : X → ℝ) ⊆ K) ∧
      Tendsto (fun n ↦ supNorm ((u n : C_c(X, ℝ)) - φ)) atTop (𝓝 0) := by
  obtain ⟨K, u, hK, huK, hu⟩ := exists_compact_seq_approx hlat hdense φ
  let up : ℕ → D := fun n ↦ ⟨(u n).1 ⊔ 0, hlat.posPart_mem (u n).2⟩
  refine ⟨K, up, hK, fun _ ↦ le_sup_right, fun n ↦ ?_, ?_⟩
  · exact (tsupport_posPart_subset (u n).1).trans (huK n)
  · refine squeeze_zero (fun _ ↦ supNorm_nonneg _) (fun n ↦ ?_) hu
    refine (supNorm_le_iff (supNorm_nonneg _)).mpr fun x ↦ ?_
    have hpt : |(up n).1 x - φ x| ≤ |(u n).1 x - φ x| := by
      change |max ((u n).1 x) 0 - φ x| ≤ |(u n).1 x - φ x|
      have hφx : 0 ≤ φ x := hφ x
      rcases le_total 0 ((u n).1 x) with hx | hx
      · rw [max_eq_left hx]
      · rw [max_eq_right hx, abs_of_nonpos (sub_nonpos.mpr hφx),
          abs_of_nonpos (sub_nonpos.mpr (hx.trans hφx))]
        linarith
    exact hpt.trans (abs_apply_le_supNorm ((u n).1 - φ) x)

/-- Positivity of `extensionOfDenseSublattice`. -/
theorem isPositiveBilin_extensionOfDenseSublattice {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f) (hpos : IsPositiveOn q)
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) :
    IsPositiveBilin (extensionOfDenseSublattice q hsymm hpos hlat hdense) := by
  intro f g hf hg
  obtain ⟨Kf, uf, hKf, huf0, hufK, huf⟩ := exists_nonneg_compact_seq_approx hlat hdense hf
  obtain ⟨Kg, vg, hKg, hvg0, hvgK, hvg⟩ := exists_nonneg_compact_seq_approx hlat hdense hg
  have hl := tendsto_extensionOfDenseSublattice hsymm hpos hlat hdense (hKf.union hKg)
    (fun n ↦ (hufK n).trans subset_union_left) (fun n ↦ (hvgK n).trans subset_union_right)
    huf hvg
  exact ge_of_tendsto hl (Eventually.of_forall fun n ↦ hpos (uf n) (vg n) (huf0 n) (hvg0 n))

private def restrictTopCcBilin (qbar : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ) :
    (⊤ : Submodule ℝ C_c(X, ℝ)) →ₗ[ℝ] (⊤ : Submodule ℝ C_c(X, ℝ)) →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b ↦ qbar a.1 b.1
      map_add' := fun b₁ b₂ ↦ map_add (qbar a.1) b₁.1 b₂.1
      map_smul' := fun c b ↦ map_smul (qbar a.1) c b.1 }
  map_add' a₁ a₂ := by ext b; simp
  map_smul' c a := by ext b; simp

/-- Uniqueness of the positive extension from a uniformly dense sublattice `D ≤ C_c(X, ℝ)`. -/
theorem eq_extensionOfDenseSublattice_of_isPositiveBilin {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f) (hpos : IsPositiveOn q)
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D)
    {qbar : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} (hqbar_symm : ∀ f g, qbar f g = qbar g f)
    (hqbar_pos : IsPositiveBilin qbar) (hqbar_ext : ∀ f g : D, qbar f.1 g.1 = q f g) :
    qbar = extensionOfDenseSublattice q hsymm hpos hlat hdense := by
  ext f g
  obtain ⟨Kf, uf, hKf, hufK, huf⟩ := exists_compact_seq_approx hlat hdense f
  obtain ⟨Kg, vg, hKg, hvgK, hvg⟩ := exists_compact_seq_approx hlat hdense g
  have hK : IsCompact (Kf ∪ Kg) := hKf.union hKg
  obtain ⟨C, hC0, hC⟩ := norm_apply_le_of_tsupport_subset (D := ⊤) (q := restrictTopCcBilin qbar)
    (fun a b ↦ hqbar_symm a.1 b.1) (fun a b ha hb ↦ hqbar_pos a.1 b.1 ha hb)
    isSublattice_top isUniformlyDense_top ((hK.union f.hasCompactSupport).union g.hasCompactSupport)
  have hlim_ext := tendsto_extensionOfDenseSublattice hsymm hpos hlat hdense hK
    (fun n ↦ (hufK n).trans subset_union_left) (fun n ↦ (hvgK n).trans subset_union_right)
    huf hvg
  have hlim_bar : Tendsto (fun n ↦ q (uf n) (vg n)) atTop (𝓝 (qbar f g)) := by
    have hdiff : Tendsto (fun n ↦ qbar (uf n).1 (vg n).1 - qbar f g) atTop (𝓝 0) := by
      have hbu : Tendsto (fun n ↦ supNorm (uf n).1) atTop (𝓝 (supNorm f)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) huf)
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have : f = (uf n).1 - ((uf n).1 - f) := by ext x; simp
          have hle := supNorm_sub_le (uf n).1 ((uf n).1 - f)
          rw [← this] at hle; linarith
        · have : (uf n).1 = ((uf n).1 - f) + f := (sub_add_cancel _ _).symm
          have hle := supNorm_add_le ((uf n).1 - f) f
          rw [← this] at hle; linarith
      have hlim0 : Tendsto
          (fun n ↦ C * supNorm (uf n).1 * supNorm ((vg n).1 - g) +
            C * supNorm ((uf n).1 - f) * supNorm g) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun n ↦ C * supNorm (uf n).1 * supNorm ((vg n).1 - g)) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := C)).mul hbu).mul hvg
        have ht2 : Tendsto (fun n ↦ C * supNorm ((uf n).1 - f) * supNorm g) atTop (𝓝 0) := by
          simpa using
            ((tendsto_const_nhds (x := C)).mul huf).mul (tendsto_const_nhds (x := supNorm g))
        simpa using ht1.add ht2
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim0)
      have hid : qbar (uf n).1 (vg n).1 - qbar f g =
          qbar (uf n).1 ((vg n).1 - g) + qbar ((uf n).1 - f) g := by
        simp only [map_sub, LinearMap.sub_apply]; ring
      rw [Real.norm_eq_abs, hid]
      have h1 := hC ⟨(uf n).1, trivial⟩ ⟨(vg n).1 - g, trivial⟩
        ((hufK n).trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
        ((tsupport_sub (vg n).1 g).trans (union_subset
          ((hvgK n).trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
          subset_union_right))
      have h2 := hC ⟨(uf n).1 - f, trivial⟩ ⟨g, trivial⟩
        ((tsupport_sub (uf n).1 f).trans (union_subset
          ((hufK n).trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
          (subset_union_right.trans subset_union_left)))
        subset_union_right
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have heq : (fun n ↦ q (uf n) (vg n)) = fun n ↦ qbar (uf n).1 (vg n).1 :=
      funext fun n ↦ (hqbar_ext (uf n) (vg n)).symm
    simpa only [heq, sub_zero, zero_add, sub_add_cancel] using hdiff.add_const (qbar f g)
  exact tendsto_nhds_unique hlim_bar hlim_ext

/-- If `q` is also local on `D`, then `extensionOfDenseSublattice` is local on `C_c(X, ℝ)`. -/
theorem isLocalBilin_extensionOfDenseSublattice {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f) (hpos : IsPositiveOn q)
    (hloc : IsLocalOn q) (hlat : IsSublattice D) (hdense : IsUniformlyDense D) :
    IsLocalBilin (extensionOfDenseSublattice q hsymm hpos hlat hdense) := by
  have hnonneg_loc : ∀ f g : C_c(X, ℝ), 0 ≤ f → 0 ≤ g → f * g = 0 →
      extensionOfDenseSublattice q hsymm hpos hlat hdense f g = 0 := by
    intro f g hf hg hfg
    obtain ⟨Kf, uf, hKf, huf0, hufK, huf⟩ := exists_nonneg_compact_seq_approx hlat hdense hf
    obtain ⟨Kg, vg, hKg, hvg0, hvgK, hvg⟩ := exists_nonneg_compact_seq_approx hlat hdense hg
    let u' : ℕ → D := fun n ↦
      ⟨(uf n).1 - ((uf n).1 ⊓ (vg n).1), D.sub_mem (uf n).2 (hlat.inf_mem (uf n).2 (vg n).2)⟩
    let v' : ℕ → D := fun n ↦
      ⟨(vg n).1 - ((uf n).1 ⊓ (vg n).1), D.sub_mem (vg n).2 (hlat.inf_mem (uf n).2 (vg n).2)⟩
    have hinf0 : Tendsto (fun n ↦ supNorm ((uf n).1 ⊓ (vg n).1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ supNorm_nonneg _) (fun n ↦ ?_)
        (by simpa only [add_zero] using huf.add hvg)
      refine (supNorm_le_iff (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _))).mpr fun x ↦ ?_
      have hfgx : f x * g x = 0 := by
        simpa [coe_mul, Pi.mul_apply, coe_zero, Pi.zero_apply] using DFunLike.congr_fun hfg x
      have hmin_le : |((uf n).1 ⊓ (vg n).1) x| ≤ |(uf n).1 x - f x| + |(vg n).1 x - g x| := by
        rw [inf_apply, abs_of_nonneg (le_inf (huf0 n x) (hvg0 n x))]
        rcases mul_eq_zero.mp hfgx with hfx | hgx
        · have hle : min ((uf n).1 x) ((vg n).1 x) ≤ |(uf n).1 x - f x| := by
            rw [hfx, sub_zero]
            exact (min_le_left _ _).trans (le_abs_self _)
          exact hle.trans (le_add_of_nonneg_right (abs_nonneg _))
        · have hle : min ((uf n).1 x) ((vg n).1 x) ≤ |(vg n).1 x - g x| := by
            rw [hgx, sub_zero]
            exact (min_le_right _ _).trans (le_abs_self _)
          exact hle.trans (le_add_of_nonneg_left (abs_nonneg _))
      exact hmin_le.trans (add_le_add (abs_apply_le_supNorm ((uf n).1 - f) x)
        (abs_apply_le_supNorm ((vg n).1 - g) x))
    have hu' : Tendsto (fun n ↦ supNorm ((u' n).1 - f)) atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ supNorm ((uf n).1 - f) + supNorm ((uf n).1 ⊓ (vg n).1))
        (fun _ ↦ supNorm_nonneg _) (fun n ↦ by
          have heq : (u' n).1 - f = ((uf n).1 - f) - ((uf n).1 ⊓ (vg n).1) := by
            ext x
            change (uf n).1 x - min ((uf n).1 x) ((vg n).1 x) - f x =
              ((uf n).1 x - f x) - min ((uf n).1 x) ((vg n).1 x)
            ring
          rw [heq]
          exact supNorm_sub_le ((uf n).1 - f) ((uf n).1 ⊓ (vg n).1))
        (by simpa only [add_zero] using huf.add hinf0)
    have hv' : Tendsto (fun n ↦ supNorm ((v' n).1 - g)) atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ supNorm ((vg n).1 - g) + supNorm ((uf n).1 ⊓ (vg n).1))
        (fun _ ↦ supNorm_nonneg _) (fun n ↦ by
          have heq : (v' n).1 - g = ((vg n).1 - g) - ((uf n).1 ⊓ (vg n).1) := by
            ext x
            change (vg n).1 x - min ((uf n).1 x) ((vg n).1 x) - g x =
              ((vg n).1 x - g x) - min ((uf n).1 x) ((vg n).1 x)
            ring
          rw [heq]
          exact supNorm_sub_le ((vg n).1 - g) ((uf n).1 ⊓ (vg n).1))
        (by simpa only [add_zero] using hvg.add hinf0)
    have hu'K : ∀ n, tsupport ((u' n).1 : X → ℝ) ⊆ Kf ∪ Kg := fun n ↦
      (tsupport_sub _ _).trans (union_subset ((hufK n).trans subset_union_left)
        ((tsupport_inf_nonneg_subset (uf n).1 (vg n).1 (huf0 n) (hvg0 n)).trans
          (inter_subset_left.trans ((hufK n).trans subset_union_left))))
    have hv'K : ∀ n, tsupport ((v' n).1 : X → ℝ) ⊆ Kf ∪ Kg := fun n ↦
      (tsupport_sub _ _).trans (union_subset ((hvgK n).trans subset_union_right)
        ((tsupport_inf_nonneg_subset (uf n).1 (vg n).1 (huf0 n) (hvg0 n)).trans
          (inter_subset_right.trans ((hvgK n).trans subset_union_right))))
    have hdisj : ∀ n, (u' n).1 * (v' n).1 = 0 := fun n ↦ by
      ext x
      simp only [coe_mul, Pi.mul_apply, coe_zero, Pi.zero_apply]
      change ((uf n).1 x - min ((uf n).1 x) ((vg n).1 x)) *
          ((vg n).1 x - min ((uf n).1 x) ((vg n).1 x)) = 0
      rcases le_total ((uf n).1 x) ((vg n).1 x) with hle | hle
      · rw [min_eq_left hle, sub_self, zero_mul]
      · rw [min_eq_right hle, sub_self, mul_zero]
    have hl := tendsto_extensionOfDenseSublattice hsymm hpos hlat hdense (hKf.union hKg)
      hu'K hv'K hu' hv'
    have hzero : (fun n ↦ q (u' n) (v' n)) = 0 := funext fun n ↦ hloc (u' n) (v' n) (hdisj n)
    rw [hzero] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  intro f g hfg
  let fp := f ⊔ 0
  let fn := (-f) ⊔ 0
  let gp := g ⊔ 0
  let gn := (-g) ⊔ 0
  have hmul : ∀ x : X, f x * g x = 0 := fun x ↦ by
    simpa [coe_mul, Pi.mul_apply, coe_zero, Pi.zero_apply] using DFunLike.congr_fun hfg x
  have hsplit_mul : ∀ a b : C_c(X, ℝ), 0 ≤ a → 0 ≤ b →
      (∀ x, a x ≤ |f x|) → (∀ x, b x ≤ |g x|) → a * b = 0 := by
    intro a b ha0 hb0 ha hb
    ext x
    simp only [coe_mul, Pi.mul_apply, coe_zero, Pi.zero_apply]
    rcases mul_eq_zero.mp (hmul x) with hfx | hgx
    · have hax : a x = 0 := le_antisymm ((ha x).trans (by rw [hfx, abs_zero])) (ha0 x)
      rw [hax, zero_mul]
    · have hbx : b x = 0 := le_antisymm ((hb x).trans (by rw [hgx, abs_zero])) (hb0 x)
      rw [hbx, mul_zero]
  have hf_le : ∀ x, fp x ≤ |f x| := fun x ↦ by
    change max (f x) 0 ≤ |f x|; exact max_le (le_abs_self _) (abs_nonneg _)
  have hfn_le : ∀ x, fn x ≤ |f x| := fun x ↦ by
    change max (-f x) 0 ≤ |f x|; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hg_le : ∀ x, gp x ≤ |g x| := fun x ↦ by
    change max (g x) 0 ≤ |g x|; exact max_le (le_abs_self _) (abs_nonneg _)
  have hgn_le : ∀ x, gn x ≤ |g x| := fun x ↦ by
    change max (-g x) 0 ≤ |g x|; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hpp := hnonneg_loc fp gp le_sup_right le_sup_right
    (hsplit_mul fp gp le_sup_right le_sup_right hf_le hg_le)
  have hpn := hnonneg_loc fp gn le_sup_right le_sup_right
    (hsplit_mul fp gn le_sup_right le_sup_right hf_le hgn_le)
  have hnp := hnonneg_loc fn gp le_sup_right le_sup_right
    (hsplit_mul fn gp le_sup_right le_sup_right hfn_le hg_le)
  have hnn := hnonneg_loc fn gn le_sup_right le_sup_right
    (hsplit_mul fn gn le_sup_right le_sup_right hfn_le hgn_le)
  rw [← posPart_sub_negPart_cc f, ← posPart_sub_negPart_cc g]
  simp only [map_sub, LinearMap.sub_apply]
  change (extensionOfDenseSublattice q hsymm hpos hlat hdense fp gp -
        extensionOfDenseSublattice q hsymm hpos hlat hdense fn gp) -
      (extensionOfDenseSublattice q hsymm hpos hlat hdense fp gn -
        extensionOfDenseSublattice q hsymm hpos hlat hdense fn gn) = 0
  rw [hpp, hpn, hnp, hnn]
  ring

end LemmaA1

end CompactlySupportedContinuousMap
