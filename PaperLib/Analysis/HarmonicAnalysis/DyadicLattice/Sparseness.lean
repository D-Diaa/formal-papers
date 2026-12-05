module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicLattice.Basic

import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Carleson Packing and Sparseness on Dyadic Lattices

This module develops quantitative and qualitative Carleson packing (`IsMeasureDyadicCarlesonWith`,
`IsMeasureDyadicCarleson`, `IsDyadicCarlesonWith`, `IsDyadicCarleson`) and `λ`-sparseness
(`IsDyadicSparseWith`, `IsDyadicSparse`) for cube families in Lerner–Nazarov dyadic lattices on
`ι → ℝ`.

We establish the implication from `λ`-sparseness to `λ`-Carleson packing, prove subset heredity and
the localized single-tree Carleson criterion on `dyadicSubtree R₀`, establish Verbitsky's
equivalence between `ξ`-Carleson packing and `ξ`-sparseness (`ξ > 1`) for finite dyadic families,
and provide concrete non-vacuity and sharpness witnesses on `altDyadicLattice (Fin 1)`.

## Main declarations

* `MeasureTheory.IsMeasureDyadicCarlesonWith`, `MeasureTheory.IsMeasureDyadicCarleson`,
  `MeasureTheory.IsDyadicCarlesonWith`, `MeasureTheory.IsDyadicCarleson`,
  `MeasureTheory.isMeasureDyadicCarleson_iff_exists_nonneg`:
  `μ`-weighted and Lebesgue Carleson packing conditions on dyadic families.
* `MeasureTheory.IsDyadicSparseWith`, `MeasureTheory.IsDyadicSparse`:
  `λ`-sparseness via pairwise disjoint measurable major subsets.
* `MeasureTheory.IsDyadicSparseWith.isDyadicCarlesonWith`,
  `MeasureTheory.IsDyadicSparse.isDyadicCarleson`,
  `MeasureTheory.isMeasureDyadicCarlesonWith_iff_forall_mem_dyadicSubtree`,
  `MeasureTheory.isDyadicCarlesonWith_iff_isDyadicSparseWith_of_finite`:
  sparseness-to-Carleson implication, localized tree reduction, and finite Verbitsky equivalence.
* `MeasureTheory.isDyadicSparseWith_singleton`,
  `MeasureTheory.isDyadicSparse_singleton_altRootCube_zero`,
  `MeasureTheory.isDyadicCarleson_singleton_altRootCube_zero`,
  `MeasureTheory.IsDyadicLattice.not_isDyadicCarleson_self`,
  `MeasureTheory.not_isDyadicCarleson_self_altDyadicLattice`:
  concrete non-vacuity and sharpness witnesses on `altDyadicLattice (Fin 1)`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

private lemma tsum_measure_subtype_mono {ι : Type*} (μ : Measure (ι → ℝ))
    {A B : Set (Set (ι → ℝ))} (hAB : A ⊆ B) :
    (∑' Q : ↑A, μ Q.1) ≤ ∑' Q : ↑B, μ Q.1 := by
  rw [tsum_subtype A μ, tsum_subtype B μ]
  exact tsum_le_tsum fun Q ↦
    Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le) Q

private lemma sum_measure_le_tsum_subtype {ι : Type*} (μ : Measure (ι → ℝ))
    {F : Finset (Set (ι → ℝ))} {A : Set (Set (ι → ℝ))} (hFA : ∀ ⦃Q⦄, Q ∈ F → Q ∈ A) :
    ∑ Q ∈ F, μ Q ≤ ∑' Q : ↑A, μ Q.1 := by
  calc ∑ Q ∈ F, μ Q
      = ∑' Q : ↑(F : Set (Set (ι → ℝ))), μ Q.1 := (Finset.tsum_subtype' F μ).symm
    _ ≤ ∑' Q : ↑A, μ Q.1 := tsum_measure_subtype_mono μ hFA

/-! ### Section 1: Carleson Packing and `μ`-Weighted Carleson Packing -/

section MeasureCarleson

variable {ι : Type*}

/-- `μ`-weighted `ξ`-Carleson packing condition for a cube collection `S ⊆ 𝒟` on `ι → ℝ`:
`0 ≤ ξ`, `S ⊆ 𝒟`, and `∑' Q : ↑{Q ∈ S | Q ⊆ R}, μ Q.1 ≤ ENNReal.ofReal ξ * μ R` for all `R ∈ 𝒟`. -/
def IsMeasureDyadicCarlesonWith (𝒟 S : Set (Set (ι → ℝ))) (μ : Measure (ι → ℝ)) (ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ S ⊆ 𝒟 ∧ ∀ ⦃R⦄, R ∈ 𝒟 → (∑' Q : ↑{Q ∈ S | Q ⊆ R}, μ Q.1) ≤ ENNReal.ofReal ξ * μ R

lemma isMeasureDyadicCarlesonWith_def (𝒟 S : Set (Set (ι → ℝ))) (μ : Measure (ι → ℝ)) (ξ : ℝ) :
    IsMeasureDyadicCarlesonWith 𝒟 S μ ξ = (0 ≤ ξ ∧ S ⊆ 𝒟 ∧
      ∀ ⦃R⦄, R ∈ 𝒟 → (∑' Q : ↑{Q ∈ S | Q ⊆ R}, μ Q.1) ≤ ENNReal.ofReal ξ * μ R) := rfl

@[simp low, grind =] theorem isMeasureDyadicCarlesonWith_iff {𝒟 S : Set (Set (ι → ℝ))}
    {μ : Measure (ι → ℝ)} {ξ : ℝ} : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ ↔ 0 ≤ ξ ∧ S ⊆ 𝒟 ∧
      ∀ ⦃R⦄, R ∈ 𝒟 → (∑' Q : ↑{Q ∈ S | Q ⊆ R}, μ Q.1) ≤ ENNReal.ofReal ξ * μ R := Iff.rfl

/-- Qualitative `μ`-weighted Carleson packing condition for `S ⊆ 𝒟`: `IsMeasureDyadicCarlesonWith`
holds for some positive constant `ξ > 0`. -/
def IsMeasureDyadicCarleson (𝒟 S : Set (Set (ι → ℝ))) (μ : Measure (ι → ℝ)) : Prop :=
  ∃ ξ > 0, IsMeasureDyadicCarlesonWith 𝒟 S μ ξ

lemma isMeasureDyadicCarleson_def (𝒟 S : Set (Set (ι → ℝ))) (μ : Measure (ι → ℝ)) :
    IsMeasureDyadicCarleson 𝒟 S μ = (∃ ξ > 0, IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) := rfl

@[simp low, grind =] theorem isMeasureDyadicCarleson_iff {𝒟 S : Set (Set (ι → ℝ))}
    {μ : Measure (ι → ℝ)} :
    IsMeasureDyadicCarleson 𝒟 S μ ↔ ∃ ξ > 0, IsMeasureDyadicCarlesonWith 𝒟 S μ ξ := Iff.rfl

/-- Nonnegativity of the Carleson constant `ξ` in `IsMeasureDyadicCarlesonWith`. -/
theorem IsMeasureDyadicCarlesonWith.nonneg {𝒟 S : Set (Set (ι → ℝ))} {μ : Measure (ι → ℝ)} {ξ : ℝ}
    (h : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) : 0 ≤ ξ := h.1

/-- Inclusion `S ⊆ 𝒟` from `IsMeasureDyadicCarlesonWith`. -/
theorem IsMeasureDyadicCarlesonWith.subset {𝒟 S : Set (Set (ι → ℝ))} {μ : Measure (ι → ℝ)} {ξ : ℝ}
    (h : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) : S ⊆ 𝒟 := h.2.1

/-- Packing estimate at `R ∈ 𝒟` from `IsMeasureDyadicCarlesonWith`. -/
theorem IsMeasureDyadicCarlesonWith.tsum_le {𝒟 S : Set (Set (ι → ℝ))} {μ : Measure (ι → ℝ)} {ξ : ℝ}
    (h : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟) :
    (∑' Q : ↑{Q ∈ S | Q ⊆ R}, μ Q.1) ≤ ENNReal.ofReal ξ * μ R := h.2.2 hR

/-- Inclusion `S ⊆ 𝒟` from `IsMeasureDyadicCarleson`. -/
theorem IsMeasureDyadicCarleson.subset {𝒟 S : Set (Set (ι → ℝ))} {μ : Measure (ι → ℝ)}
    (h : IsMeasureDyadicCarleson 𝒟 S μ) : S ⊆ 𝒟 :=
  let ⟨_, _, hC⟩ := h; hC.subset

/-- Monotonicity of `IsMeasureDyadicCarlesonWith` in the packing constant `ξ`. -/
theorem IsMeasureDyadicCarlesonWith.mono_const {𝒟 S : Set (Set (ι → ℝ))} {μ : Measure (ι → ℝ)}
    {ξ₁ ξ₂ : ℝ} (h : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ₁) (hle : ξ₁ ≤ ξ₂) :
    IsMeasureDyadicCarlesonWith 𝒟 S μ ξ₂ :=
  ⟨h.1.trans hle, h.2.1, fun _ hR ↦ (h.2.2 hR).trans (by gcongr)⟩

/-- Every `μ`-weighted `ξ`-Carleson family (`ξ ≥ 0`) is qualitatively `μ`-weighted Carleson. -/
theorem IsMeasureDyadicCarlesonWith.isMeasureDyadicCarleson {𝒟 S : Set (Set (ι → ℝ))}
    {μ : Measure (ι → ℝ)} {ξ : ℝ} (h : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) :
    IsMeasureDyadicCarleson 𝒟 S μ :=
  ⟨ξ + 1, by linarith [h.1], h.mono_const (by linarith)⟩

/-- Equivalence between `ξ > 0` and `ξ ≥ 0` in the qualitative `μ`-weighted Carleson condition. -/
theorem isMeasureDyadicCarleson_iff_exists_nonneg {𝒟 S : Set (Set (ι → ℝ))}
    {μ : Measure (ι → ℝ)} :
    IsMeasureDyadicCarleson 𝒟 S μ ↔ ∃ ξ ≥ 0, IsMeasureDyadicCarlesonWith 𝒟 S μ ξ :=
  ⟨fun ⟨ξ, hξ, h⟩ ↦ ⟨ξ, hξ.le, h⟩, fun ⟨_, _, h⟩ ↦ h.isMeasureDyadicCarleson⟩

/-- The empty cube collection satisfies `IsMeasureDyadicCarlesonWith 𝒟 ∅ μ ξ` for every `ξ ≥ 0`. -/
theorem isMeasureDyadicCarlesonWith_empty (𝒟 : Set (Set (ι → ℝ))) (μ : Measure (ι → ℝ))
    {ξ : ℝ} (hξ : 0 ≤ ξ) : IsMeasureDyadicCarlesonWith 𝒟 ∅ μ ξ :=
  ⟨hξ, empty_subset 𝒟, fun R _ ↦ by
    have hempty : IsEmpty ↑{Q ∈ (∅ : Set (Set (ι → ℝ))) | Q ⊆ R} := ⟨fun q ↦ q.2.1⟩
    simp⟩

/-- The empty cube collection is `μ`-weighted Carleson on any collection `𝒟`. -/
theorem isMeasureDyadicCarleson_empty (𝒟 : Set (Set (ι → ℝ))) (μ : Measure (ι → ℝ)) :
    IsMeasureDyadicCarleson 𝒟 ∅ μ :=
  ⟨1, one_pos, isMeasureDyadicCarlesonWith_empty 𝒟 μ zero_le_one⟩

end MeasureCarleson

section VolumeCarleson

variable {ι : Type*} [Fintype ι]

/-- Lebesgue `ξ`-Carleson packing condition for a cube collection `S ⊆ 𝒟` on `ι → ℝ`: `0 ≤ ξ`,
`S ⊆ 𝒟`, and `∑' Q : ↑{Q ∈ S | Q ⊆ R}, volume Q.1 ≤ ENNReal.ofReal ξ * volume R` for all `R ∈ 𝒟`. -/
def IsDyadicCarlesonWith (𝒟 S : Set (Set (ι → ℝ))) (ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ S ⊆ 𝒟 ∧
    ∀ ⦃R⦄, R ∈ 𝒟 → (∑' Q : ↑{Q ∈ S | Q ⊆ R}, volume Q.1) ≤ ENNReal.ofReal ξ * volume R

lemma isDyadicCarlesonWith_def (𝒟 S : Set (Set (ι → ℝ))) (ξ : ℝ) :
    IsDyadicCarlesonWith 𝒟 S ξ = (0 ≤ ξ ∧ S ⊆ 𝒟 ∧
      ∀ ⦃R⦄, R ∈ 𝒟 → (∑' Q : ↑{Q ∈ S | Q ⊆ R}, volume Q.1) ≤ ENNReal.ofReal ξ * volume R) := rfl

@[simp, grind =] theorem isDyadicCarlesonWith_iff {𝒟 S : Set (Set (ι → ℝ))} {ξ : ℝ} :
    IsDyadicCarlesonWith 𝒟 S ξ ↔ 0 ≤ ξ ∧ S ⊆ 𝒟 ∧
      ∀ ⦃R⦄, R ∈ 𝒟 → (∑' Q : ↑{Q ∈ S | Q ⊆ R}, volume Q.1) ≤ ENNReal.ofReal ξ * volume R := Iff.rfl

/-- Qualitative Lebesgue Carleson packing condition for `S ⊆ 𝒟`: `IsDyadicCarlesonWith 𝒟 S ξ` holds
for some positive constant `ξ > 0`. -/
def IsDyadicCarleson (𝒟 S : Set (Set (ι → ℝ))) : Prop := ∃ ξ > 0, IsDyadicCarlesonWith 𝒟 S ξ

lemma isDyadicCarleson_def (𝒟 S : Set (Set (ι → ℝ))) :
    IsDyadicCarleson 𝒟 S = (∃ ξ > 0, IsDyadicCarlesonWith 𝒟 S ξ) := rfl

@[simp, grind =] theorem isDyadicCarleson_iff {𝒟 S : Set (Set (ι → ℝ))} :
    IsDyadicCarleson 𝒟 S ↔ ∃ ξ > 0, IsDyadicCarlesonWith 𝒟 S ξ := Iff.rfl

@[simp] theorem isMeasureDyadicCarlesonWith_volume {𝒟 S : Set (Set (ι → ℝ))} {ξ : ℝ} :
    IsMeasureDyadicCarlesonWith 𝒟 S volume ξ ↔ IsDyadicCarlesonWith 𝒟 S ξ := Iff.rfl

@[simp] theorem isMeasureDyadicCarleson_volume {𝒟 S : Set (Set (ι → ℝ))} :
    IsMeasureDyadicCarleson 𝒟 S volume ↔ IsDyadicCarleson 𝒟 S := Iff.rfl

/-- Nonnegativity of the Carleson constant `ξ` in `IsDyadicCarlesonWith`. -/
theorem IsDyadicCarlesonWith.nonneg {𝒟 S : Set (Set (ι → ℝ))} {ξ : ℝ}
    (h : IsDyadicCarlesonWith 𝒟 S ξ) : 0 ≤ ξ := h.1

/-- Inclusion `S ⊆ 𝒟` from `IsDyadicCarlesonWith`. -/
theorem IsDyadicCarlesonWith.subset {𝒟 S : Set (Set (ι → ℝ))} {ξ : ℝ}
    (h : IsDyadicCarlesonWith 𝒟 S ξ) : S ⊆ 𝒟 := h.2.1

/-- Lebesgue packing estimate at `R ∈ 𝒟` from `IsDyadicCarlesonWith`. -/
theorem IsDyadicCarlesonWith.tsum_le {𝒟 S : Set (Set (ι → ℝ))} {ξ : ℝ}
    (h : IsDyadicCarlesonWith 𝒟 S ξ) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟) :
    (∑' Q : ↑{Q ∈ S | Q ⊆ R}, volume Q.1) ≤ ENNReal.ofReal ξ * volume R := h.2.2 hR

/-- Inclusion `S ⊆ 𝒟` from `IsDyadicCarleson`. -/
theorem IsDyadicCarleson.subset {𝒟 S : Set (Set (ι → ℝ))} (h : IsDyadicCarleson 𝒟 S) : S ⊆ 𝒟 :=
  let ⟨_, _, hC⟩ := h; hC.subset

/-- Monotonicity of `IsDyadicCarlesonWith` in the packing constant `ξ`. -/
theorem IsDyadicCarlesonWith.mono_const {𝒟 S : Set (Set (ι → ℝ))} {ξ₁ ξ₂ : ℝ}
    (h : IsDyadicCarlesonWith 𝒟 S ξ₁) (hle : ξ₁ ≤ ξ₂) : IsDyadicCarlesonWith 𝒟 S ξ₂ :=
  IsMeasureDyadicCarlesonWith.mono_const h hle

/-- Every `ξ`-Carleson family (`ξ ≥ 0`) is qualitatively Carleson. -/
theorem IsDyadicCarlesonWith.isDyadicCarleson {𝒟 S : Set (Set (ι → ℝ))} {ξ : ℝ}
    (h : IsDyadicCarlesonWith 𝒟 S ξ) : IsDyadicCarleson 𝒟 S :=
  IsMeasureDyadicCarlesonWith.isMeasureDyadicCarleson h

/-- Equivalence between `ξ > 0` and `ξ ≥ 0` in the qualitative Lebesgue Carleson condition. -/
theorem isDyadicCarleson_iff_exists_nonneg {𝒟 S : Set (Set (ι → ℝ))} :
    IsDyadicCarleson 𝒟 S ↔ ∃ ξ ≥ 0, IsDyadicCarlesonWith 𝒟 S ξ :=
  isMeasureDyadicCarleson_iff_exists_nonneg

/-- The empty cube collection satisfies `IsDyadicCarlesonWith 𝒟 ∅ ξ` for every `ξ ≥ 0`. -/
theorem isDyadicCarlesonWith_empty (𝒟 : Set (Set (ι → ℝ))) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    IsDyadicCarlesonWith 𝒟 ∅ ξ :=
  isMeasureDyadicCarlesonWith_empty 𝒟 volume hξ

/-- The empty cube collection is Carleson on any collection `𝒟`. -/
theorem isDyadicCarleson_empty (𝒟 : Set (Set (ι → ℝ))) : IsDyadicCarleson 𝒟 ∅ :=
  isMeasureDyadicCarleson_empty 𝒟 volume

end VolumeCarleson

/-! ### Section 2: `λ`-Sparseness -/

section Sparseness

variable {ι : Type*} [Fintype ι]

/-- Quantitative `λ`-sparseness for a cube collection `S ⊆ 𝒟` (`λ > 1`): there exist pairwise
disjoint measurable major subsets `major Q ⊆ Q` satisfying
`volume Q ≤ ENNReal.ofReal lam * volume (major Q)` for all `Q ∈ S`. -/
def IsDyadicSparseWith (𝒟 S : Set (Set (ι → ℝ))) (lam : ℝ) : Prop :=
  1 < lam ∧ S ⊆ 𝒟 ∧ ∃ major : Set (ι → ℝ) → Set (ι → ℝ), S.PairwiseDisjoint major ∧
    ∀ ⦃Q⦄, Q ∈ S → MeasurableSet (major Q) ∧ major Q ⊆ Q ∧
      volume Q ≤ ENNReal.ofReal lam * volume (major Q)

lemma isDyadicSparseWith_def (𝒟 S : Set (Set (ι → ℝ))) (lam : ℝ) :
    IsDyadicSparseWith 𝒟 S lam = (1 < lam ∧ S ⊆ 𝒟 ∧
      ∃ major : Set (ι → ℝ) → Set (ι → ℝ), S.PairwiseDisjoint major ∧ ∀ ⦃Q⦄, Q ∈ S →
        MeasurableSet (major Q) ∧ major Q ⊆ Q ∧
          volume Q ≤ ENNReal.ofReal lam * volume (major Q)) := rfl

@[simp, grind =] theorem isDyadicSparseWith_iff {𝒟 S : Set (Set (ι → ℝ))} {lam : ℝ} :
    IsDyadicSparseWith 𝒟 S lam ↔ 1 < lam ∧ S ⊆ 𝒟 ∧
      ∃ major : Set (ι → ℝ) → Set (ι → ℝ), S.PairwiseDisjoint major ∧ ∀ ⦃Q⦄, Q ∈ S →
        MeasurableSet (major Q) ∧ major Q ⊆ Q ∧
          volume Q ≤ ENNReal.ofReal lam * volume (major Q) := Iff.rfl

/-- Qualitative sparseness for `S ⊆ 𝒟`: `IsDyadicSparseWith 𝒟 S lam` holds for some `lam > 1`. -/
def IsDyadicSparse (𝒟 S : Set (Set (ι → ℝ))) : Prop := ∃ lam > 1, IsDyadicSparseWith 𝒟 S lam

lemma isDyadicSparse_def (𝒟 S : Set (Set (ι → ℝ))) :
    IsDyadicSparse 𝒟 S = (∃ lam > 1, IsDyadicSparseWith 𝒟 S lam) := rfl

@[simp, grind =] theorem isDyadicSparse_iff {𝒟 S : Set (Set (ι → ℝ))} :
    IsDyadicSparse 𝒟 S ↔ ∃ lam > 1, IsDyadicSparseWith 𝒟 S lam := Iff.rfl

/-- Strict bound `1 < lam` from `IsDyadicSparseWith`. -/
theorem IsDyadicSparseWith.one_lt {𝒟 S : Set (Set (ι → ℝ))} {lam : ℝ}
    (h : IsDyadicSparseWith 𝒟 S lam) : 1 < lam := h.1

/-- Inclusion `S ⊆ 𝒟` from `IsDyadicSparseWith`. -/
theorem IsDyadicSparseWith.subset {𝒟 S : Set (Set (ι → ℝ))} {lam : ℝ}
    (h : IsDyadicSparseWith 𝒟 S lam) : S ⊆ 𝒟 := h.2.1

/-- Inclusion `S ⊆ 𝒟` from `IsDyadicSparse`. -/
theorem IsDyadicSparse.subset {𝒟 S : Set (Set (ι → ℝ))} (h : IsDyadicSparse 𝒟 S) : S ⊆ 𝒟 :=
  let ⟨_, _, hS⟩ := h; hS.subset

/-- Every `λ`-sparse family is qualitatively sparse. -/
theorem IsDyadicSparseWith.isDyadicSparse {𝒟 S : Set (Set (ι → ℝ))} {lam : ℝ}
    (h : IsDyadicSparseWith 𝒟 S lam) : IsDyadicSparse 𝒟 S := ⟨lam, h.1, h⟩

/-- Monotonicity of `IsDyadicSparseWith` in the sparseness constant `lam`. -/
theorem IsDyadicSparseWith.mono_const {𝒟 S : Set (Set (ι → ℝ))} {lam₁ lam₂ : ℝ}
    (h : IsDyadicSparseWith 𝒟 S lam₁) (hle : lam₁ ≤ lam₂) : IsDyadicSparseWith 𝒟 S lam₂ := by
  obtain ⟨hlam₁, hS, major, hdisj, hmaj⟩ := h
  refine ⟨hlam₁.trans_le hle, hS, major, hdisj, fun Q hQ ↦ ?_⟩
  obtain ⟨hm, hsub, hvol⟩ := hmaj hQ
  exact ⟨hm, hsub, hvol.trans (by gcongr)⟩

/-- The empty cube collection is `λ`-sparse for every `lam > 1`. -/
theorem isDyadicSparseWith_empty (𝒟 : Set (Set (ι → ℝ))) {lam : ℝ} (hlam : 1 < lam) :
    IsDyadicSparseWith 𝒟 ∅ lam :=
  ⟨hlam, empty_subset 𝒟, fun _ ↦ ∅, pairwiseDisjoint_empty, fun _ hQ ↦ False.elim hQ⟩

/-- The empty cube collection is sparse on any collection `𝒟`. -/
theorem isDyadicSparse_empty (𝒟 : Set (Set (ι → ℝ))) : IsDyadicSparse 𝒟 ∅ :=
  ⟨2, one_lt_two, isDyadicSparseWith_empty 𝒟 one_lt_two⟩

end Sparseness

/-! ### Section 3: Sparseness-to-Carleson, Heredity, and Finite Verbitsky Equivalence -/

section Hierarchy

variable {ι : Type*} [Fintype ι]

/-- Every `λ`-sparse family satisfies the `λ`-Carleson packing condition with the same constant. -/
theorem IsDyadicSparseWith.isDyadicCarlesonWith {𝒟 S : Set (Set (ι → ℝ))} {lam : ℝ}
    (h : IsDyadicSparseWith 𝒟 S lam) : IsDyadicCarlesonWith 𝒟 S lam := by
  obtain ⟨hlam, hS, major, hdisj, hmaj⟩ := h
  refine ⟨by linarith, hS, fun R _ ↦ ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hpair : (F : Set ↑{Q ∈ S | Q ⊆ R}).PairwiseDisjoint (fun q ↦ major q.1) :=
    fun q₁ _ q₂ _ hne ↦ hdisj q₁.2.1 q₂.2.1 (Subtype.val_injective.ne hne)
  calc ∑ q ∈ F, volume q.1
      ≤ ∑ q ∈ F, ENNReal.ofReal lam * volume (major q.1) :=
        Finset.sum_le_sum fun q _ ↦ (hmaj q.2.1).2.2
    _ = ENNReal.ofReal lam * ∑ q ∈ F, volume (major q.1) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal lam * volume (⋃ q ∈ F, major q.1) := by
        rw [measure_biUnion_finset hpair fun q _ ↦ (hmaj q.2.1).1]
    _ ≤ ENNReal.ofReal lam * volume R := by
        gcongr
        exact iUnion₂_subset fun q _ ↦ (hmaj q.2.1).2.1.trans q.2.2

/-- Every sparse family satisfies the Carleson packing condition. -/
theorem IsDyadicSparse.isDyadicCarleson {𝒟 S : Set (Set (ι → ℝ))} (h : IsDyadicSparse 𝒟 S) :
    IsDyadicCarleson 𝒟 S := by
  obtain ⟨lam, hlam, hs⟩ := h
  exact ⟨lam, by linarith, hs.isDyadicCarlesonWith⟩

end Hierarchy

section HeredityAndTreeCriterion

/-- Subset heredity (`S' ⊆ S`) for `IsMeasureDyadicCarlesonWith`. -/
theorem IsMeasureDyadicCarlesonWith.mono_subset {ι : Type*} {𝒟 S S' : Set (Set (ι → ℝ))}
    {μ : Measure (ι → ℝ)} {ξ : ℝ} (h : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) (hsub : S' ⊆ S) :
    IsMeasureDyadicCarlesonWith 𝒟 S' μ ξ :=
  ⟨h.1, hsub.trans h.2.1, fun R hR ↦
    (tsum_measure_subtype_mono (A := {Q ∈ S' | Q ⊆ R}) (B := {Q ∈ S | Q ⊆ R}) μ
      fun _ hQ ↦ ⟨hsub hQ.1, hQ.2⟩).trans (h.2.2 hR)⟩

/-- Subset heredity (`S' ⊆ S`) for `IsMeasureDyadicCarleson`. -/
theorem IsMeasureDyadicCarleson.mono_subset {ι : Type*} {𝒟 S S' : Set (Set (ι → ℝ))}
    {μ : Measure (ι → ℝ)} (h : IsMeasureDyadicCarleson 𝒟 S μ) (hsub : S' ⊆ S) :
    IsMeasureDyadicCarleson 𝒟 S' μ :=
  let ⟨ξ, hξ, hC⟩ := h; ⟨ξ, hξ, hC.mono_subset hsub⟩

/-- Subset heredity (`S' ⊆ S`) for `IsDyadicCarlesonWith`. -/
theorem IsDyadicCarlesonWith.mono_subset {ι : Type*} [Fintype ι] {𝒟 S S' : Set (Set (ι → ℝ))}
    {ξ : ℝ} (h : IsDyadicCarlesonWith 𝒟 S ξ) (hsub : S' ⊆ S) : IsDyadicCarlesonWith 𝒟 S' ξ :=
  IsMeasureDyadicCarlesonWith.mono_subset h hsub

/-- Subset heredity (`S' ⊆ S`) for `IsDyadicCarleson`. -/
theorem IsDyadicCarleson.mono_subset {ι : Type*} [Fintype ι] {𝒟 S S' : Set (Set (ι → ℝ))}
    (h : IsDyadicCarleson 𝒟 S) (hsub : S' ⊆ S) : IsDyadicCarleson 𝒟 S' :=
  IsMeasureDyadicCarleson.mono_subset h hsub

/-- Subset heredity (`S' ⊆ S`) for `IsDyadicSparseWith`. -/
theorem IsDyadicSparseWith.mono_subset {ι : Type*} [Fintype ι] {𝒟 S S' : Set (Set (ι → ℝ))}
    {lam : ℝ} (h : IsDyadicSparseWith 𝒟 S lam) (hsub : S' ⊆ S) : IsDyadicSparseWith 𝒟 S' lam :=
  let ⟨hlam, hS, major, hdisj, hmaj⟩ := h
  ⟨hlam, hsub.trans hS, major, hdisj.subset hsub, fun _ hQ ↦ hmaj (hsub hQ)⟩

/-- Subset heredity (`S' ⊆ S`) for `IsDyadicSparse`. -/
theorem IsDyadicSparse.mono_subset {ι : Type*} [Fintype ι] {𝒟 S S' : Set (Set (ι → ℝ))}
    (h : IsDyadicSparse 𝒟 S) (hsub : S' ⊆ S) : IsDyadicSparse 𝒟 S' :=
  let ⟨lam, hlam, hs⟩ := h; ⟨lam, hlam, hs.mono_subset hsub⟩

/-- Localized tree criterion: for `R₀ ∈ 𝒟` (`[Nonempty ι]`) and `S ⊆ dyadicSubtree R₀`, `S` is
`μ`-weighted `ξ`-Carleson on `𝒟` if and only if `0 ≤ ξ` and the packing bound holds on
`dyadicSubtree R₀`. -/
theorem isMeasureDyadicCarlesonWith_iff_forall_mem_dyadicSubtree {ι : Type*} [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R₀ : Set (ι → ℝ)} (hR₀ : R₀ ∈ 𝒟)
    {S : Set (Set (ι → ℝ))} (hS : S ⊆ dyadicSubtree R₀) {μ : Measure (ι → ℝ)} {ξ : ℝ} :
    IsMeasureDyadicCarlesonWith 𝒟 S μ ξ ↔
      0 ≤ ξ ∧ ∀ ⦃R⦄, R ∈ dyadicSubtree R₀ →
        (∑' Q : ↑{Q ∈ S | Q ⊆ R}, μ Q.1) ≤ ENNReal.ofReal ξ * μ R := by
  refine ⟨fun h ↦ ⟨h.1, fun R hR ↦ h.2.2 (h𝒟.dl1 hR₀ hR)⟩, fun ⟨hξ, hbound⟩ ↦ ?_⟩
  refine ⟨hξ, hS.trans (h𝒟.dl1 hR₀), fun P hP ↦ ?_⟩
  rcases h𝒟.subset_or_subset_or_disjoint hP hR₀ with hPR₀ | hR₀P | hdisj
  · exact hbound ((h𝒟.subset_iff_mem_dyadicSubtree hP hR₀).1 hPR₀)
  · have hsub : {Q ∈ S | Q ⊆ P} ⊆ {Q ∈ S | Q ⊆ R₀} :=
      fun Q hQ ↦ ⟨hQ.1, subset_of_mem_dyadicSubtree (hS hQ.1)⟩
    calc (∑' Q : ↑{Q ∈ S | Q ⊆ P}, μ Q.1)
        ≤ ∑' Q : ↑{Q ∈ S | Q ⊆ R₀}, μ Q.1 := tsum_measure_subtype_mono μ hsub
      _ ≤ ENNReal.ofReal ξ * μ R₀ := hbound (self_mem_dyadicSubtree (h𝒟.isAxisCube hR₀))
      _ ≤ ENNReal.ofReal ξ * μ P := by gcongr
  · have hempty : IsEmpty ↑{Q ∈ S | Q ⊆ P} := by
      refine ⟨fun ⟨Q, hQS, hQP⟩ ↦ ?_⟩
      obtain ⟨x, hx⟩ := (IsAxisCube.of_mem_dyadicSubtree (hS hQS)).nonempty
      exact Set.disjoint_left.1 hdisj (hQP hx) (subset_of_mem_dyadicSubtree (hS hQS) hx)
    simp

/-- Localized tree criterion for Lebesgue `ξ`-Carleson packing on `dyadicSubtree R₀`. -/
theorem isDyadicCarlesonWith_iff_forall_mem_dyadicSubtree {ι : Type*} [Fintype ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R₀ : Set (ι → ℝ)} (hR₀ : R₀ ∈ 𝒟)
    {S : Set (Set (ι → ℝ))} (hS : S ⊆ dyadicSubtree R₀) {ξ : ℝ} :
    IsDyadicCarlesonWith 𝒟 S ξ ↔
      0 ≤ ξ ∧ ∀ ⦃R⦄, R ∈ dyadicSubtree R₀ →
        (∑' Q : ↑{Q ∈ S | Q ⊆ R}, volume Q.1) ≤ ENNReal.ofReal ξ * volume R := by
  rw [← isMeasureDyadicCarlesonWith_volume]
  exact isMeasureDyadicCarlesonWith_iff_forall_mem_dyadicSubtree h𝒟 hR₀ hS

end HeredityAndTreeCriterion

section VerbitskyFinite

private lemma exists_disjoint_major_of_carleson_finset {ι : Type*} [Fintype ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {ξ : ℝ} (hξ : 1 < ξ) :
    ∀ (n : ℕ) (F : Finset (Set (ι → ℝ))), F.card = n →
      IsDyadicCarlesonWith 𝒟 (F : Set (Set (ι → ℝ))) ξ →
      ∃ major : Set (ι → ℝ) → Set (ι → ℝ),
        (F : Set (Set (ι → ℝ))).PairwiseDisjoint major ∧
        ∀ ⦃Q⦄, Q ∈ F → MeasurableSet (major Q) ∧ major Q ⊆ Q ∧
          volume (major Q) = (ENNReal.ofReal ξ)⁻¹ * volume Q
  | 0, F, hcard, _ => by
      rw [Finset.card_eq_zero.1 hcard]
      exact ⟨fun _ ↦ ∅, by simp, by simp⟩
  | n + 1, F, hcard, hC => by
      classical
      obtain ⟨R, hR_max⟩ := F.exists_maximal (Finset.card_pos.1 (by omega))
      have hR_mem : R ∈ F := hR_max.prop
      let F' := F.erase R
      have hcard' : F'.card = n := by rw [Finset.card_erase_of_mem hR_mem, hcard]; rfl
      have hC' : IsDyadicCarlesonWith 𝒟 (F' : Set (Set (ι → ℝ))) ξ :=
        hC.mono_subset (Finset.erase_subset R F)
      obtain ⟨major', hdisj', hmaj'⟩ :=
        exists_disjoint_major_of_carleson_finset h𝒟 hξ n F' hcard' hC'
      let G := F'.filter (· ⊆ R)
      let U := ⋃ Q ∈ G, major' Q
      have hR𝒟 : R ∈ 𝒟 := hC.2.1 hR_mem
      have hR_cube : IsAxisCube R := h𝒟.isAxisCube hR𝒟
      have hR_meas : MeasurableSet R := hR_cube.measurableSet
      have hU_meas : MeasurableSet U :=
        Finset.measurableSet_biUnion G fun Q hQ ↦ (hmaj' (Finset.mem_of_mem_filter Q hQ)).1
      have hU_sub : U ⊆ R := iUnion₂_subset fun Q hQ ↦
        (hmaj' (Finset.mem_of_mem_filter Q hQ)).2.1.trans (Finset.mem_filter.1 hQ).2
      have hU_ne_top : volume U ≠ ∞ :=
        ne_top_of_le_ne_top hR_cube.volume_ne_top (measure_mono hU_sub)
      let c := ENNReal.ofReal ξ
      have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
      have hc_top : c ≠ ∞ := ENNReal.ofReal_ne_top
      have hR_not_G : R ∉ G := fun hRG ↦
        Finset.notMem_erase R F (Finset.mem_of_mem_filter R hRG)
      have hinsert_G : insert R G = F.filter (· ⊆ R) := by
        ext Q
        simp only [G, F', Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
        by_cases hQR : Q = R <;> simp [hQR, hR_mem]
      have hsum_F : ∑ Q ∈ F.filter (· ⊆ R), volume Q ≤ c * volume R :=
        (sum_measure_le_tsum_subtype (A := {Q ∈ (F : Set (Set (ι → ℝ))) | Q ⊆ R}) volume
          fun _ hQ ↦ ⟨Finset.mem_coe.2 (Finset.mem_filter.1 hQ).1,
            (Finset.mem_filter.1 hQ).2⟩).trans (hC.2.2 hR𝒟)
      have hU_vol : volume U ≤ c⁻¹ * ∑ Q ∈ G, volume Q := calc
        volume U ≤ ∑ Q ∈ G, volume (major' Q) := measure_biUnion_finset_le G major'
        _ = ∑ Q ∈ G, c⁻¹ * volume Q :=
            Finset.sum_congr rfl fun Q hQ ↦ (hmaj' (Finset.mem_of_mem_filter Q hQ)).2.2
        _ = c⁻¹ * ∑ Q ∈ G, volume Q := (Finset.mul_sum _ _ _).symm
      have hU_add : volume U + c⁻¹ * volume R ≤ volume R := calc
        volume U + c⁻¹ * volume R
            ≤ c⁻¹ * (∑ Q ∈ G, volume Q) + c⁻¹ * volume R := by gcongr
        _ = c⁻¹ * ((∑ Q ∈ G, volume Q) + volume R) := (mul_add _ _ _).symm
        _ = c⁻¹ * ∑ Q ∈ insert R G, volume Q := by rw [Finset.sum_insert hR_not_G, add_comm]
        _ = c⁻¹ * ∑ Q ∈ F.filter (· ⊆ R), volume Q := by rw [hinsert_G]
        _ ≤ c⁻¹ * (c * volume R) := by gcongr
        _ = volume R := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
      have hpart : volume U + volume (R \ U) = volume R := by
        rw [← measure_union disjoint_sdiff_self_right (hR_meas.diff hU_meas),
          union_sdiff_cancel hU_sub]
      have hrem : c⁻¹ * volume R ≤ volume (R \ U) :=
        (ENNReal.add_le_add_iff_left hU_ne_top).1 (hU_add.trans_eq hpart.symm)
      obtain ⟨SR, hSR_sub, hSR_meas, hSR_vol⟩ :=
        Measure.exists_subset_measure_eq_of_nullSingleton volume (hR_meas.diff hU_meas)
          (ne_top_of_le_ne_top hR_cube.volume_ne_top (measure_mono sdiff_subset)) hrem
      refine ⟨Function.update major' R SR, ?_, ?_⟩
      · have hF_eq : (F : Set (Set (ι → ℝ))) = insert R (F' : Set (Set (ι → ℝ))) := by
          rw [← Finset.coe_insert, Finset.insert_erase hR_mem]
        rw [hF_eq, pairwiseDisjoint_insert]
        refine ⟨fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ ?_, fun Q hQ _ ↦ ?_⟩
        · dsimp only [Function.onFun]
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hQ₁),
            Function.update_of_ne (Finset.ne_of_mem_erase hQ₂)]
          exact hdisj' hQ₁ hQ₂ hne
        · have hne : Q ≠ R := Finset.ne_of_mem_erase hQ
          rw [Function.update_self, Function.update_of_ne hne]
          rcases h𝒟.subset_or_subset_or_disjoint hR𝒟 (hC'.2.1 hQ) with hRQ | hQR | hd
          · exact False.elim (hne (Subset.antisymm
              (hR_max.le_of_ge (Finset.erase_subset R F hQ) hRQ) hRQ))
          · have hQG : Q ∈ G := Finset.mem_filter.2 ⟨hQ, hQR⟩
            exact (disjoint_sdiff_left.mono_left hSR_sub).mono_right (subset_biUnion_of_mem hQG)
          · exact hd.mono (hSR_sub.trans sdiff_subset) (hmaj' hQ).2.1
      · intro Q hQ
        by_cases hQR : Q = R
        · subst hQR; rw [Function.update_self]
          exact ⟨hSR_meas, hSR_sub.trans sdiff_subset, hSR_vol⟩
        · have hQF' : Q ∈ F' := Finset.mem_erase.2 ⟨hQR, hQ⟩
          rw [Function.update_of_ne hQR]
          exact hmaj' hQF'

/-- Finite-family Verbitsky equivalence: for any finite subfamily `S ⊆ 𝒟` of a Lerner–Nazarov
dyadic lattice `𝒟` on `ι → ℝ` (`[Fintype ι]`) and any `ξ > 1`, `S` is `ξ`-Carleson if and only if
`S` is `ξ`-sparse. -/
theorem isDyadicCarlesonWith_iff_isDyadicSparseWith_of_finite {ι : Type*} [Fintype ι]
    {𝒟 S : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) (hS_fin : S.Finite) {ξ : ℝ}
    (hξ : 1 < ξ) : IsDyadicCarlesonWith 𝒟 S ξ ↔ IsDyadicSparseWith 𝒟 S ξ := by
  refine ⟨fun hC ↦ ?_, IsDyadicSparseWith.isDyadicCarlesonWith⟩
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have huniv : ∀ {Q}, Q ∈ S → Q = Set.univ := fun {Q} hQ ↦ by
      obtain ⟨c, L, _, rfl⟩ := h𝒟.isAxisCube (hC.2.1 hQ)
      ext x; simp [IsEmpty.forall_iff]
    refine ⟨hξ, hC.2.1, id, fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ False.elim (hne ((huniv hQ₁).trans
      (huniv hQ₂).symm)), fun Q hQ ↦ ⟨(h𝒟.isAxisCube (hC.2.1 hQ)).measurableSet, Subset.rfl, ?_⟩⟩
    calc volume Q = 1 * volume Q := (one_mul _).symm
      _ ≤ ENNReal.ofReal ξ * volume Q := by gcongr; exact ENNReal.one_le_ofReal.2 hξ.le
  · have hC_fin : IsDyadicCarlesonWith 𝒟 (hS_fin.toFinset : Set (Set (ι → ℝ))) ξ := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨major, hdisj, hmaj⟩ :=
      exists_disjoint_major_of_carleson_finset h𝒟 hξ hS_fin.toFinset.card hS_fin.toFinset rfl
        hC_fin
    rw [Set.Finite.coe_toFinset] at hdisj
    refine ⟨hξ, hC.2.1, major, hdisj, fun Q hQ ↦ ?_⟩
    obtain ⟨hm, hsub, hvol⟩ := hmaj (hS_fin.mem_toFinset.2 hQ)
    have hc0 : ENNReal.ofReal ξ ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    refine ⟨hm, hsub, ?_⟩
    rw [hvol, ← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

end VerbitskyFinite

/-! ### Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every singleton `{Q₀}` (`Q₀ ∈ 𝒟`) in a Lerner–Nazarov dyadic lattice is `λ`-sparse for any
`lam > 1`. -/
theorem isDyadicSparseWith_singleton {ι : Type*} [Fintype ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q₀ : Set (ι → ℝ)} (hQ₀ : Q₀ ∈ 𝒟) {lam : ℝ} (hlam : 1 < lam) :
    IsDyadicSparseWith 𝒟 {Q₀} lam := by
  refine ⟨hlam, singleton_subset_iff.2 hQ₀, id, pairwiseDisjoint_singleton Q₀ id, fun Q hQ ↦ ?_⟩
  obtain rfl := (mem_singleton_iff.1 hQ).symm
  refine ⟨(h𝒟.isAxisCube hQ₀).measurableSet, Subset.rfl, ?_⟩
  calc volume Q₀ = 1 * volume Q₀ := (one_mul _).symm
    _ ≤ ENNReal.ofReal lam * volume Q₀ := by gcongr; exact ENNReal.one_le_ofReal.2 hlam.le

/-- Every singleton `{Q₀}` (`Q₀ ∈ 𝒟`) in a Lerner–Nazarov dyadic lattice is sparse. -/
theorem IsDyadicLattice.isDyadicSparse_singleton {ι : Type*} [Fintype ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q₀ : Set (ι → ℝ)} (hQ₀ : Q₀ ∈ 𝒟) : IsDyadicSparse 𝒟 {Q₀} :=
  (isDyadicSparseWith_singleton h𝒟 hQ₀ one_lt_two).isDyadicSparse

/-- Non-vacuity witness on `altDyadicLattice (Fin 1)`: the singleton `{altRootCube (Fin 1) 0}`
is sparse. -/
theorem isDyadicSparse_singleton_altRootCube_zero :
    IsDyadicSparse (altDyadicLattice (Fin 1)) {altRootCube (Fin 1) 0} :=
  isDyadicLattice_altDyadicLattice.isDyadicSparse_singleton
    (mem_altDyadicLattice.2 ⟨0, self_mem_dyadicSubtree (isAxisCube_altRootCube (Fin 1) 0)⟩)

/-- Non-vacuity witness on `altDyadicLattice (Fin 1)`: the singleton `{altRootCube (Fin 1) 0}`
satisfies the Carleson packing condition. -/
theorem isDyadicCarleson_singleton_altRootCube_zero :
    IsDyadicCarleson (altDyadicLattice (Fin 1)) {altRootCube (Fin 1) 0} :=
  isDyadicSparse_singleton_altRootCube_zero.isDyadicCarleson

/-- In positive finite dimension `[Fintype ι] [Nonempty ι]`, no Lerner–Nazarov dyadic lattice `𝒟`
is Carleson as a subfamily of itself, since every generation of `R ∈ 𝒟` sums to `volume R`. -/
theorem IsDyadicLattice.not_isDyadicCarleson_self {ι : Type*} [Fintype ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) : ¬ IsDyadicCarleson 𝒟 𝒟 := by
  classical
  rintro ⟨ξ, _, hC⟩
  obtain ⟨R, hR⟩ := h𝒟.nonempty
  have hR_cube : IsAxisCube R := h𝒟.isAxisCube hR
  have hgen_sum : ∀ j : ℕ, ∑ Q ∈ (finite_dyadicGen j R).toFinset, volume Q = volume R := fun j ↦ by
    have hdisj : ((finite_dyadicGen j R).toFinset : Set (Set (ι → ℝ))).PairwiseDisjoint id := by
      rw [Set.Finite.coe_toFinset]; exact pairwiseDisjoint_dyadicGen j R
    have hmeas : ∀ Q ∈ (finite_dyadicGen j R).toFinset, MeasurableSet Q := fun Q hQ ↦
      (IsAxisCube.of_mem_dyadicGen ((finite_dyadicGen j R).mem_toFinset.1 hQ)).measurableSet
    have hunion : (⋃ Q ∈ (finite_dyadicGen j R).toFinset, Q) = R := by
      rw [← Finset.set_biUnion_coe, Set.Finite.coe_toFinset, ← Set.sUnion_eq_biUnion,
        sUnion_dyadicGen_eq j hR_cube]
    simpa only [id_eq, hunion] using (measure_biUnion_finset (μ := volume) hdisj hmeas).symm
  have hgen_disj : Pairwise fun j₁ j₂ : ℕ ↦
      Disjoint (finite_dyadicGen j₁ R).toFinset (finite_dyadicGen j₂ R).toFinset := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro Q h₁ h₂
    have hQ₁ := (finite_dyadicGen j₁ R).mem_toFinset.1 h₁
    have hQ₂ := (finite_dyadicGen j₂ R).mem_toFinset.1 h₂
    have hlen : cubeSideLen R / (2 : ℝ) ^ j₁ = cubeSideLen R / (2 : ℝ) ^ j₂ :=
      (cubeSideLen_of_mem_dyadicGen hQ₁).symm.trans (cubeSideLen_of_mem_dyadicGen hQ₂)
    rw [div_eq_div_iff (by positivity) (by positivity)] at hlen
    have hpow : (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₂ :=
      mul_left_cancel₀ hR_cube.cubeSideLen_pos.ne' hlen.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [pow_lt_pow_right₀ (one_lt_two (α := ℝ)) hlt]
    · linarith [pow_lt_pow_right₀ (one_lt_two (α := ℝ)) hgt]
  obtain ⟨N, hN⟩ := exists_nat_gt ξ
  let F : Finset (Set (ι → ℝ)) :=
    (Finset.range (N + 1)).biUnion fun j ↦ (finite_dyadicGen j R).toFinset
  have hF_sub : ∀ ⦃Q⦄, Q ∈ F → Q ∈ {Q ∈ 𝒟 | Q ⊆ R} := by
    intro Q hQ
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hQ
    have hQj := (finite_dyadicGen j R).mem_toFinset.1 hj
    exact ⟨h𝒟.dl1 hR (dyadicGen_subset_dyadicSubtree j R hQj), subset_of_mem_dyadicGen hQj⟩
  have hF_le : ∑ Q ∈ F, volume Q ≤ ENNReal.ofReal ξ * volume R :=
    (sum_measure_le_tsum_subtype volume hF_sub).trans (hC.2.2 hR)
  have hF_eq : ∑ Q ∈ F, volume Q = ((N : ℝ≥0∞) + 1) * volume R := by
    rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ hgen_disj hne)]
    simp [hgen_sum]
  rw [hF_eq] at hF_le
  have hle_const : (N : ℝ≥0∞) + 1 ≤ ENNReal.ofReal ξ := by
    have hmul := mul_le_mul_left hF_le (volume R)⁻¹
    rwa [mul_assoc, ENNReal.mul_inv_cancel hR_cube.volume_pos.ne' hR_cube.volume_ne_top, mul_one,
      mul_assoc, ENNReal.mul_inv_cancel hR_cube.volume_pos.ne' hR_cube.volume_ne_top,
      mul_one] at hmul
  have hlt_const : ENNReal.ofReal ξ < (N : ℝ≥0∞) + 1 := by
    have h1 : (N : ℝ≥0∞) + 1 = ENNReal.ofReal ((N : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    rw [h1]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith)
  exact hlt_const.not_ge hle_const

/-- Sharpness witness on `Fin 1 → ℝ`: the full lattice `altDyadicLattice (Fin 1)` does not
satisfy the Carleson packing condition. -/
theorem not_isDyadicCarleson_self_altDyadicLattice :
    ¬ IsDyadicCarleson (altDyadicLattice (Fin 1)) (altDyadicLattice (Fin 1)) :=
  isDyadicLattice_altDyadicLattice.not_isDyadicCarleson_self

end Witnesses

end MeasureTheory
