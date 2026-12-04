module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nonlocal Energy Functionals and Kernel Estimates

This module develops the core definitions, basic properties, comparison bounds, and measurable
minorant reductions for nonlocal Dirichlet-type energy functionals on Euclidean domains
`Ω ⊆ EuclideanSpace ℝ (Fin n)` with extended-nonnegative interaction kernels `j : E → ℝ≥0∞` and
inhomogeneous two-point kernels `K : E → E → ℝ≥0∞`:
- Kernel regularity, symmetry, Lévy integrability, non-integrability, essential infima on balls,
  fractional lower bounds, and target-manifold constraints (`IsSymmetricKernel`, `levyIntegral`,
  `IsLevyKernel`, `IsNonIntegrableKernel`, `essInfBall`, `IsPositiveEssInfOnBall`,
  `HasFractionalLowerBound`, `IsTargetValue`).
- Nonlocal quadratic energies `nonlocalEnergy`, weighted quadratic energies
  `weightedNonlocalEnergy`, and general two-point interaction energies `interactionEnergy`,
  together with `@[simp]` identities, a.e. congruence, and set/kernel monotonicity.
- Pointwise comparison bounds relating `nonlocalEnergy`, `weightedNonlocalEnergy`, and
  `interactionEnergy` under ellipticity bounds (`nonlocalEnergy_le_weightedNonlocalEnergy`,
  `weightedNonlocalEnergy_le_interactionEnergy`, `interactionEnergy_le_weightedNonlocalEnergy`,
  `nonlocalEnergy_le_interactionEnergy`).
- Exact measurable minorant reductions for arbitrary and symmetric kernels without a priori
  measurability assumptions (`exists_measurable_minorant_kernel`,
  `exists_measurable_symmetric_minorant_kernel`).

## Main declarations

- `PaperLib.NonlocalEnergy.IsSymmetricKernel`, `PaperLib.NonlocalEnergy.levyIntegral`,
  `PaperLib.NonlocalEnergy.IsLevyKernel`, `PaperLib.NonlocalEnergy.IsNonIntegrableKernel`,
  `PaperLib.NonlocalEnergy.essInfBall`, `PaperLib.NonlocalEnergy.IsPositiveEssInfOnBall`,
  `PaperLib.NonlocalEnergy.HasFractionalLowerBound`, `PaperLib.NonlocalEnergy.IsTargetValue`.
- `PaperLib.NonlocalEnergy.nonlocalEnergy`, `PaperLib.NonlocalEnergy.weightedNonlocalEnergy`,
  `PaperLib.NonlocalEnergy.interactionEnergy`.
- `PaperLib.NonlocalEnergy.nonlocalEnergy_le_weightedNonlocalEnergy`,
  `PaperLib.NonlocalEnergy.weightedNonlocalEnergy_le_interactionEnergy`,
  `PaperLib.NonlocalEnergy.interactionEnergy_le_weightedNonlocalEnergy`,
  `PaperLib.NonlocalEnergy.nonlocalEnergy_le_interactionEnergy`.
- `PaperLib.NonlocalEnergy.exists_measurable_minorant_kernel`,
  `PaperLib.NonlocalEnergy.exists_measurable_symmetric_minorant_kernel`.
-/

public section

noncomputable section

namespace PaperLib.NonlocalEnergy

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Kernel Predicates -/

section Kernels

variable {n : ℕ} {F : Type*}

/-- Symmetry predicate for a translation-invariant interaction kernel `j` on
`EuclideanSpace ℝ (Fin n)`: `j (-z) = j z` for all `z`. -/
def IsSymmetricKernel (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  ∀ z, j (-z) = j z

/-- Definitional unfolding of `IsSymmetricKernel`. -/
theorem isSymmetricKernel_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsSymmetricKernel j ↔ ∀ z, j (-z) = j z :=
  Iff.rfl

/-- Evaluation of a symmetric kernel on a negated vector. -/
lemma IsSymmetricKernel.neg {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : IsSymmetricKernel j) (z : EuclideanSpace ℝ (Fin n)) : j (-z) = j z :=
  hj z

/-- Extended-nonnegative Lévy second-moment integral
`∫⁻ z, min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * j z` on `EuclideanSpace ℝ (Fin n)`. -/
def levyIntegral (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * j z

/-- Definitional unfolding of `levyIntegral`. -/
theorem levyIntegral_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    levyIntegral j = ∫⁻ z, min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * j z := by
  rfl

/-- The Lévy integral of the identically zero kernel vanishes. -/
@[simp]
theorem levyIntegral_zero : levyIntegral (0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) = 0 := by
  simp [levyIntegral_def]

/-- Monotonicity of `levyIntegral` with respect to pointwise kernel ordering. -/
theorem levyIntegral_mono {j₁ j₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (h : ∀ z, j₁ z ≤ j₂ z) :
    levyIntegral j₁ ≤ levyIntegral j₂ :=
  lintegral_mono fun z ↦ mul_le_mul_right (h z) _

/-- Predicate asserting that `j` satisfies the Lévy integrability condition
`levyIntegral j ≠ ⊤`. -/
def IsLevyKernel (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  levyIntegral j ≠ ⊤

/-- Definitional unfolding of `IsLevyKernel`. -/
theorem isLevyKernel_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsLevyKernel j ↔ levyIntegral j ≠ ⊤ :=
  Iff.rfl

/-- Equivalence between `IsLevyKernel j` and `levyIntegral j < ⊤`. -/
theorem isLevyKernel_iff_lt_top (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsLevyKernel j ↔ levyIntegral j < ⊤ :=
  lt_top_iff_ne_top.symm

/-- Finiteness of `levyIntegral j` for a Lévy kernel. -/
lemma IsLevyKernel.lt_top {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hj : IsLevyKernel j) :
    levyIntegral j < ⊤ :=
  lt_top_iff_ne_top.mpr hj

/-- Non-top property of `levyIntegral j` for a Lévy kernel. -/
lemma IsLevyKernel.ne_top {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hj : IsLevyKernel j) :
    levyIntegral j ≠ ⊤ :=
  hj

/-- Downward closure of `IsLevyKernel` under pointwise kernel domination. -/
theorem IsLevyKernel.mono {j₁ j₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj₂ : IsLevyKernel j₂) (h : ∀ z, j₁ z ≤ j₂ z) : IsLevyKernel j₁ :=
  ne_top_of_le_ne_top hj₂ (levyIntegral_mono h)

/-- Predicate asserting that `j` is non-integrable on every open ball around the origin
of strictly positive radius. -/
def IsNonIntegrableKernel (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R → (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, j z) = ⊤

/-- Definitional unfolding of `IsNonIntegrableKernel`. -/
theorem isNonIntegrableKernel_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsNonIntegrableKernel j ↔
      ∀ R : ℝ, 0 < R → (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, j z) = ⊤ :=
  Iff.rfl

/-- Essential infimum of `j` on the open ball `Metric.ball 0 R` with respect to Lebesgue
volume. -/
def essInfBall (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (R : ℝ) : ℝ≥0∞ :=
  essInf j (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))

/-- Definitional unfolding of `essInfBall`. -/
theorem essInfBall_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (R : ℝ) :
    essInfBall j R = essInf j (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) := by
  rfl

/-- Almost-everywhere lower bound on `Metric.ball 0 R` by `essInfBall j R`. -/
theorem ae_essInfBall_le (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (R : ℝ) :
    ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)),
      essInfBall j R ≤ j z :=
  ae_essInf_le

/-- Positivity of the essential infimum of `j` on `Metric.ball 0 (Metric.diam Ω)`. -/
def IsPositiveEssInfOnBall (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < essInfBall j (Metric.diam Ω)

/-- Definitional unfolding of `IsPositiveEssInfOnBall`. -/
theorem isPositiveEssInfOnBall_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsPositiveEssInfOnBall j Ω ↔ 0 < essInfBall j (Metric.diam Ω) :=
  Iff.rfl

/-- Fractional coercivity lower bound near the origin: there exist
`R₀, C > 0` and `s ∈ (0, 1)` such that `ENNReal.ofReal (C / ‖z‖ ^ ((n : ℝ) + 2 * s)) ≤ j z`
almost everywhere on `Metric.ball 0 R₀`. -/
def HasFractionalLowerBound (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  ∃ R₀ C s : ℝ, 0 < R₀ ∧ 0 < C ∧ 0 < s ∧ s < 1 ∧
    ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀)),
      ENNReal.ofReal (C / ‖z‖ ^ ((n : ℝ) + 2 * s)) ≤ j z

/-- Definitional unfolding of `HasFractionalLowerBound`. -/
theorem hasFractionalLowerBound_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    HasFractionalLowerBound j ↔
      ∃ R₀ C s : ℝ, 0 < R₀ ∧ 0 < C ∧ 0 < s ∧ s < 1 ∧
        ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀)),
          ENNReal.ofReal (C / ‖z‖ ^ ((n : ℝ) + 2 * s)) ≤ j z :=
  Iff.rfl

/-- Sufficient condition for `HasFractionalLowerBound` from a pointwise lower bound on
the punctured ball `Metric.ball 0 R₀ \ {0}` in dimension `n ≥ 1`. -/
theorem hasFractionalLowerBound_of_forall (hn : 1 ≤ n) {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {R₀ C s : ℝ} (hR₀ : 0 < R₀) (hC : 0 < C) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hpt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀ \ {0},
      ENNReal.ofReal (C / ‖z‖ ^ ((n : ℝ) + 2 * s)) ≤ j z) :
    HasFractionalLowerBound j := by
  refine ⟨R₀, C, s, hR₀, hC, hs₀, hs₁, ?_⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.pos_of_ne_zero (by omega))
  have hzero : (volume : Measure (EuclideanSpace ℝ (Fin n))) ({0} : Set _) = 0 :=
    measure_singleton 0
  have hae_ne : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀)),
      z ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)
  rw [ae_restrict_iff' measurableSet_ball] at hae_ne ⊢
  filter_upwards [hae_ne] with z hz_ne hz_ball
  exact hpt z ⟨hz_ball, hz_ne hz_ball⟩

/-- Sufficient condition for `HasFractionalLowerBound` from a pointwise lower bound on
`Metric.ball 0 R₀`. -/
theorem hasFractionalLowerBound_of_forall_ball {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {R₀ C s : ℝ} (hR₀ : 0 < R₀) (hC : 0 < C) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hpt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀,
      ENNReal.ofReal (C / ‖z‖ ^ ((n : ℝ) + 2 * s)) ≤ j z) :
    HasFractionalLowerBound j := by
  refine ⟨R₀, C, s, hR₀, hC, hs₀, hs₁, ?_⟩
  rw [ae_restrict_iff' measurableSet_ball]
  exact ae_of_all _ hpt

/-- Target-manifold constraint: `m x ∈ 𝒩` almost everywhere on `Ω`. -/
def IsTargetValue (Ω : Set (EuclideanSpace ℝ (Fin n))) (𝒩 : Set F)
    (m : EuclideanSpace ℝ (Fin n) → F) : Prop :=
  ∀ᵐ x ∂(volume.restrict Ω), m x ∈ 𝒩

/-- Definitional unfolding of `IsTargetValue`. -/
theorem isTargetValue_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (𝒩 : Set F)
    (m : EuclideanSpace ℝ (Fin n) → F) :
    IsTargetValue Ω 𝒩 m ↔ ∀ᵐ x ∂(volume.restrict Ω), m x ∈ 𝒩 :=
  Iff.rfl

/-- Restriction of a target-value constraint to a subset `Ω₁ ⊆ Ω₂`. -/
theorem IsTargetValue.mono_set {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} {𝒩 : Set F}
    {m : EuclideanSpace ℝ (Fin n) → F} (h : IsTargetValue Ω₂ 𝒩 m) (hΩ : Ω₁ ⊆ Ω₂) :
    IsTargetValue Ω₁ 𝒩 m :=
  ae_mono (Measure.restrict_mono hΩ le_rfl) h

end Kernels

/-! ### Energy Functionals -/

section Energies

variable {n : ℕ} {F : Type*}

/-- Translation-invariant nonlocal quadratic energy
`∫⁻ x in Ω, ∫⁻ y in Ω, j (x - y) * ENNReal.ofReal (‖m x - m y‖ ^ 2)`. -/
def nonlocalEnergy [NormedAddCommGroup F] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (m : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ∫⁻ y in Ω, j (x - y) * ENNReal.ofReal (‖m x - m y‖ ^ 2)

/-- Weighted two-point nonlocal quadratic energy
`∫⁻ x in Ω, ∫⁻ y in Ω, K x y * ENNReal.ofReal (‖m x - m y‖ ^ 2)`. -/
def weightedNonlocalEnergy [NormedAddCommGroup F] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (m : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ∫⁻ y in Ω, K x y * ENNReal.ofReal (‖m x - m y‖ ^ 2)

/-- General two-point interaction energy
`∫⁻ x in Ω, ∫⁻ y in Ω, K x y * ψ (m x) (m y)`. -/
def interactionEnergy (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (ψ : F → F → ℝ≥0∞) (m : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ∫⁻ y in Ω, K x y * ψ (m x) (m y)

/-- Definitional unfolding of `nonlocalEnergy`. -/
theorem nonlocalEnergy_def [NormedAddCommGroup F] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (m : EuclideanSpace ℝ (Fin n) → F) :
    nonlocalEnergy Ω j m =
      ∫⁻ x in Ω, ∫⁻ y in Ω, j (x - y) * ENNReal.ofReal (‖m x - m y‖ ^ 2) := by
  rfl

/-- Definitional unfolding of `weightedNonlocalEnergy`. -/
theorem weightedNonlocalEnergy_def [NormedAddCommGroup F] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (m : EuclideanSpace ℝ (Fin n) → F) :
    weightedNonlocalEnergy Ω K m =
      ∫⁻ x in Ω, ∫⁻ y in Ω, K x y * ENNReal.ofReal (‖m x - m y‖ ^ 2) := by
  rfl

/-- Definitional unfolding of `interactionEnergy`. -/
theorem interactionEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (ψ : F → F → ℝ≥0∞) (m : EuclideanSpace ℝ (Fin n) → F) :
    interactionEnergy Ω K ψ m = ∫⁻ x in Ω, ∫⁻ y in Ω, K x y * ψ (m x) (m y) := by
  rfl

/-- Identification of `nonlocalEnergy` as a `weightedNonlocalEnergy` with difference kernel. -/
theorem nonlocalEnergy_eq_weightedNonlocalEnergy [NormedAddCommGroup F]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (m : EuclideanSpace ℝ (Fin n) → F) :
    nonlocalEnergy Ω j m = weightedNonlocalEnergy Ω (fun x y ↦ j (x - y)) m := by
  rfl

/-- The nonlocal energy of a constant function vanishes. -/
@[simp]
theorem nonlocalEnergy_const [NormedAddCommGroup F] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (c : F) :
    nonlocalEnergy Ω j (fun _ ↦ c) = 0 := by
  simp [nonlocalEnergy_def]

/-- The nonlocal energy of the zero function vanishes. -/
@[simp]
theorem nonlocalEnergy_zero [NormedAddCommGroup F] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    nonlocalEnergy Ω j (0 : EuclideanSpace ℝ (Fin n) → F) = 0 :=
  nonlocalEnergy_const Ω j 0

/-- The nonlocal energy with the zero kernel vanishes. -/
@[simp]
theorem nonlocalEnergy_zero_kernel [NormedAddCommGroup F] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (m : EuclideanSpace ℝ (Fin n) → F) :
    nonlocalEnergy Ω 0 m = 0 := by
  simp [nonlocalEnergy_def]

/-- The nonlocal energy over the empty domain vanishes. -/
@[simp]
theorem nonlocalEnergy_empty [NormedAddCommGroup F] (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (m : EuclideanSpace ℝ (Fin n) → F) :
    nonlocalEnergy ∅ j m = 0 := by
  simp [nonlocalEnergy_def]

/-- The weighted nonlocal energy of a constant function vanishes. -/
@[simp]
theorem weightedNonlocalEnergy_const [NormedAddCommGroup F] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (c : F) :
    weightedNonlocalEnergy Ω K (fun _ ↦ c) = 0 := by
  simp [weightedNonlocalEnergy_def]

/-- The weighted nonlocal energy of the zero function vanishes. -/
@[simp]
theorem weightedNonlocalEnergy_zero [NormedAddCommGroup F] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    weightedNonlocalEnergy Ω K (0 : EuclideanSpace ℝ (Fin n) → F) = 0 :=
  weightedNonlocalEnergy_const Ω K 0

/-- The weighted nonlocal energy with the zero kernel vanishes. -/
@[simp]
theorem weightedNonlocalEnergy_zero_kernel [NormedAddCommGroup F]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : EuclideanSpace ℝ (Fin n) → F) :
    weightedNonlocalEnergy Ω 0 m = 0 := by
  simp [weightedNonlocalEnergy_def]

/-- The weighted nonlocal energy over the empty domain vanishes. -/
@[simp]
theorem weightedNonlocalEnergy_empty [NormedAddCommGroup F]
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (m : EuclideanSpace ℝ (Fin n) → F) :
    weightedNonlocalEnergy ∅ K m = 0 := by
  simp [weightedNonlocalEnergy_def]

/-- The interaction energy with the zero kernel vanishes. -/
@[simp]
theorem interactionEnergy_zero_kernel (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : F → F → ℝ≥0∞) (m : EuclideanSpace ℝ (Fin n) → F) :
    interactionEnergy Ω 0 ψ m = 0 := by
  simp [interactionEnergy_def]

/-- The interaction energy over the empty domain vanishes. -/
@[simp]
theorem interactionEnergy_empty
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (ψ : F → F → ℝ≥0∞) (m : EuclideanSpace ℝ (Fin n) → F) :
    interactionEnergy ∅ K ψ m = 0 := by
  simp [interactionEnergy_def]

/-- The interaction energy of a constant function vanishes when `ψ c c = 0`. -/
@[simp]
theorem interactionEnergy_const_of_diag
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (ψ : F → F → ℝ≥0∞) {c : F} (hc : ψ c c = 0) :
    interactionEnergy Ω K ψ (fun _ ↦ c) = 0 := by
  simp [interactionEnergy_def, hc]

/-- Almost-everywhere congruence of `interactionEnergy` on `Ω`. -/
theorem interactionEnergy_congr_ae {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ψ : F → F → ℝ≥0∞} {m₁ m₂ : EuclideanSpace ℝ (Fin n) → F}
    (hm : m₁ =ᵐ[volume.restrict Ω] m₂) :
    interactionEnergy Ω K ψ m₁ = interactionEnergy Ω K ψ m₂ := by
  rw [interactionEnergy_def, interactionEnergy_def]
  refine lintegral_congr_ae ?_
  filter_upwards [hm] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hm] with y hy
  rw [hx, hy]

/-- Almost-everywhere congruence of `weightedNonlocalEnergy` on `Ω`. -/
theorem weightedNonlocalEnergy_congr_ae [NormedAddCommGroup F]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {m₁ m₂ : EuclideanSpace ℝ (Fin n) → F}
    (hm : m₁ =ᵐ[volume.restrict Ω] m₂) :
    weightedNonlocalEnergy Ω K m₁ = weightedNonlocalEnergy Ω K m₂ := by
  rw [weightedNonlocalEnergy_def, weightedNonlocalEnergy_def]
  refine lintegral_congr_ae ?_
  filter_upwards [hm] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hm] with y hy
  rw [hx, hy]

/-- Almost-everywhere congruence of `nonlocalEnergy` on `Ω`. -/
theorem nonlocalEnergy_congr_ae [NormedAddCommGroup F]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {m₁ m₂ : EuclideanSpace ℝ (Fin n) → F}
    (hm : m₁ =ᵐ[volume.restrict Ω] m₂) :
    nonlocalEnergy Ω j m₁ = nonlocalEnergy Ω j m₂ := by
  rw [nonlocalEnergy_eq_weightedNonlocalEnergy, nonlocalEnergy_eq_weightedNonlocalEnergy]
  exact weightedNonlocalEnergy_congr_ae hm

/-- Domain monotonicity of `interactionEnergy`. -/
theorem interactionEnergy_mono_set {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω₁ ⊆ Ω₂) (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (ψ : F → F → ℝ≥0∞) (m : EuclideanSpace ℝ (Fin n) → F) :
    interactionEnergy Ω₁ K ψ m ≤ interactionEnergy Ω₂ K ψ m := by
  have hμ : volume.restrict Ω₁ ≤ volume.restrict Ω₂ := Measure.restrict_mono hΩ le_rfl
  rw [interactionEnergy_def, interactionEnergy_def]
  exact (lintegral_mono fun _ ↦ lintegral_mono' hμ le_rfl).trans (lintegral_mono' hμ le_rfl)

/-- Domain monotonicity of `weightedNonlocalEnergy`. -/
theorem weightedNonlocalEnergy_mono_set [NormedAddCommGroup F]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω₁ ⊆ Ω₂)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (m : EuclideanSpace ℝ (Fin n) → F) :
    weightedNonlocalEnergy Ω₁ K m ≤ weightedNonlocalEnergy Ω₂ K m :=
  interactionEnergy_mono_set hΩ K (fun p q ↦ ENNReal.ofReal (‖p - q‖ ^ 2)) m

/-- Domain monotonicity of `nonlocalEnergy`. -/
theorem nonlocalEnergy_mono_set [NormedAddCommGroup F]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω₁ ⊆ Ω₂)
    (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (m : EuclideanSpace ℝ (Fin n) → F) :
    nonlocalEnergy Ω₁ j m ≤ nonlocalEnergy Ω₂ j m :=
  weightedNonlocalEnergy_mono_set hΩ (fun x y ↦ j (x - y)) m

/-- Kernel monotonicity of `nonlocalEnergy`. -/
theorem nonlocalEnergy_mono_kernel [NormedAddCommGroup F]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {j₁ j₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : ∀ z, j₁ z ≤ j₂ z) (m : EuclideanSpace ℝ (Fin n) → F) :
    nonlocalEnergy Ω j₁ m ≤ nonlocalEnergy Ω j₂ m :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_left (hj (x - y)) _

/-- Kernel monotonicity of `weightedNonlocalEnergy`. -/
theorem weightedNonlocalEnergy_mono_kernel [NormedAddCommGroup F]
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {K₁ K₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hK : ∀ x y, K₁ x y ≤ K₂ x y) (m : EuclideanSpace ℝ (Fin n) → F) :
    weightedNonlocalEnergy Ω K₁ m ≤ weightedNonlocalEnergy Ω K₂ m :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_left (hK x y) _

/-- Kernel monotonicity of `interactionEnergy`. -/
theorem interactionEnergy_mono_kernel (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {K₁ K₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hK : ∀ x y, K₁ x y ≤ K₂ x y) (ψ : F → F → ℝ≥0∞)
    (m : EuclideanSpace ℝ (Fin n) → F) :
    interactionEnergy Ω K₁ ψ m ≤ interactionEnergy Ω K₂ ψ m :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_left (hK x y) _

/-- Potential monotonicity of `interactionEnergy`. -/
theorem interactionEnergy_mono_potential (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {ψ₁ ψ₂ : F → F → ℝ≥0∞} (hψ : ∀ p q, ψ₁ p q ≤ ψ₂ p q)
    (m : EuclideanSpace ℝ (Fin n) → F) :
    interactionEnergy Ω K ψ₁ m ≤ interactionEnergy Ω K ψ₂ m :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_right (hψ (m x) (m y)) _

end Energies

/-! ### Energy Comparison Bounds -/

section ComparisonBounds

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- Upper bound on `nonlocalEnergy` by `Λ` times `weightedNonlocalEnergy` when
`ENNReal.ofReal Λ⁻¹ * j (x - y) ≤ K x y` almost everywhere on `Ω × Ω` and `1 ≤ Λ`. -/
theorem nonlocalEnergy_le_weightedNonlocalEnergy
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {m : EuclideanSpace ℝ (Fin n) → F} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hK : ∀ᵐ x ∂(volume.restrict Ω), ∀ᵐ y ∂(volume.restrict Ω),
      ENNReal.ofReal Λ⁻¹ * j (x - y) ≤ K x y) :
    nonlocalEnergy Ω j m ≤ ENNReal.ofReal Λ * weightedNonlocalEnergy Ω K m := by
  have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
  rw [nonlocalEnergy_def, weightedNonlocalEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hK] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hy
  calc
    j (x - y) * ENNReal.ofReal (‖m x - m y‖ ^ 2)
        = ENNReal.ofReal Λ * (ENNReal.ofReal Λ⁻¹ * j (x - y)) *
            ENNReal.ofReal (‖m x - m y‖ ^ 2) := by
          rw [← mul_assoc (ENNReal.ofReal Λ), ← ENNReal.ofReal_mul hΛpos.le,
            mul_inv_cancel₀ hΛpos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal Λ * K x y * ENNReal.ofReal (‖m x - m y‖ ^ 2) := by
          gcongr
    _ = ENNReal.ofReal Λ * (K x y * ENNReal.ofReal (‖m x - m y‖ ^ 2)) := by
          ring

/-- Upper bound on `weightedNonlocalEnergy` by `Λ` times `interactionEnergy` when `m` takes
values a.e. in `𝒩`, `1 ≤ Λ`, and `ENNReal.ofReal (Λ⁻¹ * ‖p - q‖ ^ 2) ≤ ψ p q` on `𝒩`. -/
theorem weightedNonlocalEnergy_le_interactionEnergy
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ψ : F → F → ℝ≥0∞} {𝒩 : Set F} {m : EuclideanSpace ℝ (Fin n) → F}
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hψ : ∀ p ∈ 𝒩, ∀ q ∈ 𝒩, ENNReal.ofReal (Λ⁻¹ * ‖p - q‖ ^ 2) ≤ ψ p q)
    (hm : IsTargetValue Ω 𝒩 m) :
    weightedNonlocalEnergy Ω K m ≤ ENNReal.ofReal Λ * interactionEnergy Ω K ψ m := by
  have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
  rw [weightedNonlocalEnergy_def, interactionEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hm] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hm] with y hy
  calc
    K x y * ENNReal.ofReal (‖m x - m y‖ ^ 2)
        = K x y * (ENNReal.ofReal Λ * ENNReal.ofReal (Λ⁻¹ * ‖m x - m y‖ ^ 2)) := by
          rw [← ENNReal.ofReal_mul hΛpos.le, ← mul_assoc, mul_inv_cancel₀ hΛpos.ne', one_mul]
    _ ≤ K x y * (ENNReal.ofReal Λ * ψ (m x) (m y)) := by
          gcongr
          exact hψ (m x) hx (m y) hy
    _ = ENNReal.ofReal Λ * (K x y * ψ (m x) (m y)) := by
          ring

/-- Upper bound on `interactionEnergy` by `Λ` times `weightedNonlocalEnergy` when `m` takes
values a.e. in `𝒩`, `0 ≤ Λ`, and `ψ p q ≤ ENNReal.ofReal (Λ * ‖p - q‖ ^ 2)` on `𝒩`. -/
theorem interactionEnergy_le_weightedNonlocalEnergy
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ψ : F → F → ℝ≥0∞} {𝒩 : Set F} {m : EuclideanSpace ℝ (Fin n) → F}
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hψ : ∀ p ∈ 𝒩, ∀ q ∈ 𝒩, ψ p q ≤ ENNReal.ofReal (Λ * ‖p - q‖ ^ 2))
    (hm : IsTargetValue Ω 𝒩 m) :
    interactionEnergy Ω K ψ m ≤ ENNReal.ofReal Λ * weightedNonlocalEnergy Ω K m := by
  rw [interactionEnergy_def, weightedNonlocalEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hm] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hm] with y hy
  calc
    K x y * ψ (m x) (m y)
        ≤ K x y * ENNReal.ofReal (Λ * ‖m x - m y‖ ^ 2) := by
          gcongr
          exact hψ (m x) hx (m y) hy
    _ = ENNReal.ofReal Λ * (K x y * ENNReal.ofReal (‖m x - m y‖ ^ 2)) := by
          rw [ENNReal.ofReal_mul hΛ]
          ring

/-- Combined upper bound on `nonlocalEnergy` by `Λ ^ 2` times `interactionEnergy`. -/
theorem nonlocalEnergy_le_interactionEnergy
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ψ : F → F → ℝ≥0∞} {𝒩 : Set F} {m : EuclideanSpace ℝ (Fin n) → F}
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hψ : ∀ p ∈ 𝒩, ∀ q ∈ 𝒩, ENNReal.ofReal (Λ⁻¹ * ‖p - q‖ ^ 2) ≤ ψ p q)
    (hK : ∀ᵐ x ∂(volume.restrict Ω), ∀ᵐ y ∂(volume.restrict Ω),
      ENNReal.ofReal Λ⁻¹ * j (x - y) ≤ K x y)
    (hm : IsTargetValue Ω 𝒩 m) :
    nonlocalEnergy Ω j m ≤ ENNReal.ofReal (Λ ^ 2) * interactionEnergy Ω K ψ m := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  calc
    nonlocalEnergy Ω j m
        ≤ ENNReal.ofReal Λ * weightedNonlocalEnergy Ω K m :=
          nonlocalEnergy_le_weightedNonlocalEnergy hΛ hK
    _ ≤ ENNReal.ofReal Λ * (ENNReal.ofReal Λ * interactionEnergy Ω K ψ m) :=
          mul_le_mul_right (weightedNonlocalEnergy_le_interactionEnergy hΛ hψ hm) _
    _ = ENNReal.ofReal (Λ ^ 2) * interactionEnergy Ω K ψ m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hΛ0, sq]

end ComparisonBounds

/-! ### Measurable Minorant Reductions -/

section MeasurableMinorant

private def toUnitENN (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ⊤ then 1 else ENNReal.ofReal (r.toReal / (1 + r.toReal))

private def ofUnitENN (t : ℝ≥0∞) : ℝ≥0∞ :=
  if 1 ≤ t then ⊤ else ENNReal.ofReal (t.toReal / (1 - t.toReal))

private lemma measurable_toUnitENN : Measurable toUnitENN := by
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  exact (ENNReal.measurable_toReal.div
    (measurable_const.add ENNReal.measurable_toReal)).ennreal_ofReal

private lemma measurable_ofUnitENN : Measurable ofUnitENN := by
  refine Measurable.ite measurableSet_Ici measurable_const ?_
  exact (ENNReal.measurable_toReal.div
    (measurable_const.sub ENNReal.measurable_toReal)).ennreal_ofReal

private lemma toUnitENN_le_one (r : ℝ≥0∞) : toUnitENN r ≤ 1 := by
  unfold toUnitENN
  split_ifs with h
  · exact le_rfl
  · refine ENNReal.ofReal_le_one.mpr ?_
    rw [div_le_one (add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg)]
    linarith

private lemma monotone_toUnitENN : Monotone toUnitENN := by
  intro a b hab
  unfold toUnitENN
  split_ifs with ha hb hb
  · exact le_rfl
  · exact False.elim (hb (top_le_iff.mp (ha ▸ hab)))
  · refine ENNReal.ofReal_le_one.mpr ?_
    rw [div_le_one (add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg)]
    linarith
  · refine ENNReal.ofReal_le_ofReal ?_
    have hab' : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb hab
    rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg)
      (add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg)]
    nlinarith

private lemma monotone_ofUnitENN : Monotone ofUnitENN := by
  intro a b hab
  unfold ofUnitENN
  split_ifs with ha hb hb
  · exact le_rfl
  · exact False.elim (hb (ha.trans hab))
  · exact le_top
  · refine ENNReal.ofReal_le_ofReal ?_
    have ha_lt_one : a < 1 := lt_of_not_ge ha
    have hb_lt_one : b < 1 := lt_of_not_ge hb
    have hb_ne_top : b ≠ ⊤ := (hb_lt_one.trans ENNReal.one_lt_top).ne
    have ha1 : a.toReal < 1 :=
      (ENNReal.toReal_strict_mono ENNReal.one_ne_top ha_lt_one).trans_eq ENNReal.toReal_one
    have hb1 : b.toReal < 1 :=
      (ENNReal.toReal_strict_mono ENNReal.one_ne_top hb_lt_one).trans_eq ENNReal.toReal_one
    have hab' : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb_ne_top hab
    rw [div_le_div_iff₀ (sub_pos.mpr ha1) (sub_pos.mpr hb1)]
    nlinarith

private lemma ofUnitENN_toUnitENN (r : ℝ≥0∞) : ofUnitENN (toUnitENN r) = r := by
  unfold toUnitENN ofUnitENN
  split_ifs with hr h1 h1
  · exact hr.symm
  · exact False.elim (h1 le_rfl)
  · exfalso
    have hlt : ENNReal.ofReal (r.toReal / (1 + r.toReal)) < 1 := by
      rw [ENNReal.ofReal_lt_one,
        div_lt_one (add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg)]
      linarith
    exact hlt.not_ge h1
  · have hpos : 0 < 1 + r.toReal := add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg
    have hnonneg : 0 ≤ r.toReal / (1 + r.toReal) :=
      div_nonneg ENNReal.toReal_nonneg hpos.le
    rw [ENNReal.toReal_ofReal hnonneg]
    have hcalc : (r.toReal / (1 + r.toReal)) / (1 - r.toReal / (1 + r.toReal)) = r.toReal := by
      have hne : 1 + r.toReal ≠ 0 := hpos.ne'
      field_simp [hne]
      ring
    rw [hcalc, ENNReal.ofReal_toReal hr]

private lemma exists_finite_pos_density (n : ℕ) :
    ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      Measurable ρ ∧ (∀ z, 0 < ρ z ∧ ρ z < ⊤) ∧
        IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity ρ) := by
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal ((1 + ‖z‖) ^ (-(n + 1 : ℝ)))
  refine ⟨ρ, ?_, fun z ↦ ⟨?_, ENNReal.ofReal_lt_top⟩, ?_⟩
  · exact ((continuous_const.add continuous_norm).rpow_const fun z ↦
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z)).ne').measurable.ennreal_ofReal
  · rw [ENNReal.ofReal_pos]
    exact Real.rpow_pos_of_pos (by positivity) _
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hle : ∀ z : EuclideanSpace ℝ (Fin 0), ρ z ≤ 1 := fun z ↦
        ENNReal.ofReal_le_one.mpr
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by norm_num))
      refine (lintegral_mono hle).trans_lt ?_
      simp
    · have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
      have hint_compl : IntegrableOn
          (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-(n + 1 : ℝ)))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ volume := by
        let f : ℝ → ℝ := (Ioi (1 : ℝ)).indicator fun r ↦ r ^ (-(n + 1 : ℝ))
        have hind : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
            (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-(n + 1 : ℝ))) = fun z ↦ f ‖z‖ := by
          ext z
          simp [f, indicator, Metric.mem_closedBall, dist_zero_right]
        rw [← integrable_indicator_iff isClosed_closedBall.measurableSet.compl, hind,
          MeasureTheory.integrable_fun_norm_addHaar volume]
        have hrad : Integrable ((Ioi (1 : ℝ)).indicator (fun y : ℝ ↦ y ^ (-2 : ℝ))) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr
            (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
        refine hrad.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
        by_cases hy1 : 1 < y
        · simp only [f, indicator_of_mem (show y ∈ Ioi (1 : ℝ) from hy1), smul_eq_mul,
            finrank_euclideanSpace_fin]
          rw [← Real.rpow_natCast, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one,
            ← Real.rpow_add hy]
          congr 1
          ring
        · simp [f, hy1]
      have hfin_compl :
          ∫⁻ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ρ z ∂volume < ⊤ := by
        have hle : ∀ z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
            ρ z ≤ ENNReal.ofReal (‖z‖ ^ (-(n + 1 : ℝ))) := by
          intro z hz
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
          refine ENNReal.ofReal_le_ofReal ?_
          exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hz) (by linarith) (by linarith)
        refine (setLIntegral_mono' isClosed_closedBall.measurableSet.compl hle).trans_lt ?_
        exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ by positivity)).mp
          hint_compl.hasFiniteIntegral
      have hfin_ball :
          ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ρ z ∂volume < ⊤ := by
        have hle : ∀ z : EuclideanSpace ℝ (Fin n), ρ z ≤ 1 := fun z ↦
          ENNReal.ofReal_le_one.mpr
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith))
        refine (lintegral_mono hle).trans_lt ?_
        rw [setLIntegral_const]
        simpa using measure_closedBall_lt_top
      rw [← lintegral_add_compl ρ isClosed_closedBall.measurableSet]
      exact ENNReal.add_lt_top.mpr ⟨hfin_ball, hfin_compl⟩

private lemma exists_measurable_le_kernel {n : ℕ}
    (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∃ j₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      Measurable j₀ ∧ (∀ z, j₀ z ≤ j z) ∧
        (∀ h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, Measurable h → (∀ z, h z ≤ j z) →
          h ≤ᵐ[volume] j₀) := by
  obtain ⟨ρ, hρm, hρpos, hfin⟩ := exists_finite_pos_density n
  let γ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity ρ
  obtain ⟨g₀, hg₀m, hg₀le, hg₀eq⟩ := exists_measurable_le_lintegral_eq γ (toUnitENN ∘ j)
  refine ⟨ofUnitENN ∘ g₀, measurable_ofUnitENN.comp hg₀m, fun z ↦ ?_, fun h hm hle ↦ ?_⟩
  · simpa only [Function.comp_apply, ofUnitENN_toUnitENN] using monotone_ofUnitENN (hg₀le z)
  · let g₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ max (g₀ z) (toUnitENN (h z))
    have hg₁m : Measurable g₁ := hg₀m.max (measurable_toUnitENN.comp hm)
    have hg₀g₁ : g₀ ≤ g₁ := fun z ↦ le_max_left _ _
    have hg₁j : g₁ ≤ toUnitENN ∘ j := fun z ↦ max_le (hg₀le z) (monotone_toUnitENN (hle z))
    have hint_g₀ : ∫⁻ z, g₀ z ∂γ ≠ ⊤ := by
      have h1 : ∫⁻ z, g₀ z ∂γ ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂γ :=
        lintegral_mono fun z ↦ (hg₀le z).trans (toUnitENN_le_one (j z))
      have h2 : ∫⁻ _z, (1 : ℝ≥0∞) ∂γ < ⊤ := by simp [measure_lt_top]
      exact (h1.trans_lt h2).ne
    have hint_le : ∫⁻ z, g₁ z ∂γ ≤ ∫⁻ z, g₀ z ∂γ :=
      (lintegral_mono hg₁j).trans_eq hg₀eq
    have hae_γ : g₀ =ᵐ[γ] g₁ :=
      ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hg₀g₁) hint_g₀ hg₁m.aemeasurable hint_le
    have hae_vol : g₀ =ᵐ[volume] g₁ := by
      have hdiff : γ {z | g₀ z ≠ g₁ z} = 0 := ae_iff.mp hae_γ
      rw [withDensity_apply' ρ {z | g₀ z ≠ g₁ z}] at hdiff
      have hm_set : MeasurableSet {z | g₀ z ≠ g₁ z} :=
        (measurableSet_eq_fun hg₀m hg₁m).compl
      rw [lintegral_eq_zero_iff' hρm.aemeasurable.restrict] at hdiff
      have hfalse : ∀ᵐ _ ∂(volume.restrict {z | g₀ z ≠ g₁ z}), False := by
        filter_upwards [hdiff, ae_of_all _ fun z ↦ (hρpos z).1] with z hz0 hzpos
        exact hzpos.ne' hz0
      have hzero : volume {z | g₀ z ≠ g₁ z} = 0 := by
        simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
      exact ae_iff.mpr hzero
    filter_upwards [hae_vol] with z hz
    have hle1 : toUnitENN (h z) ≤ g₀ z := by
      rw [hz]
      exact le_max_right _ _
    simpa only [Function.comp_apply, ofUnitENN_toUnitENN] using monotone_ofUnitENN hle1

/-- Any kernel `j` admits a Borel measurable pointwise minorant `j₀ ≤ j` that preserves the
inner integral `∫⁻ y in B, j (x - y) * w y` for every `x`, measurable set `B`, and
finite-valued measurable weight `w`. -/
theorem exists_measurable_minorant_kernel {n : ℕ}
    (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∃ j₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      Measurable j₀ ∧ (∀ z, j₀ z ≤ j z) ∧
        ∀ (x : EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n)))
          (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
          MeasurableSet B → Measurable w → (∀ y, w y ≠ ⊤) →
            ∫⁻ y in B, j (x - y) * w y ∂volume =
              ∫⁻ y in B, j₀ (x - y) * w y ∂volume := by
  obtain ⟨j₀, hj₀m, hj₀le, hj₀dom⟩ := exists_measurable_le_kernel j
  refine ⟨j₀, hj₀m, hj₀le, fun x B w hB hw hw_top ↦ le_antisymm ?_ ?_⟩
  · rw [← lintegral_indicator hB, ← lintegral_indicator hB]
    obtain ⟨g, hgm, hgle, hgeq⟩ :=
      exists_measurable_le_lintegral_eq volume (B.indicator fun y ↦ j (x - y) * w y)
    rw [hgeq]
    let h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun z ↦ if w (x - z) = 0 then 0 else g (x - z) / w (x - z)
    have hsub_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ x - z) :=
      measurable_const.sub measurable_id
    have hm : Measurable h := by
      refine Measurable.ite ?_ measurable_const (hgm.comp hsub_meas |>.div (hw.comp hsub_meas))
      exact (hw.comp hsub_meas) (measurableSet_singleton 0)
    have hle_j : ∀ z, h z ≤ j z := by
      intro z
      dsimp only [h]
      split_ifs with hw0
      · exact zero_le
      · rw [ENNReal.div_le_iff hw0 (hw_top (x - z))]
        have hgy := (hgle (x - z)).trans (indicator_le_self _ _ (x - z))
        simpa [sub_sub_cancel] using hgy
    have hae_z : h ≤ᵐ[volume] j₀ := hj₀dom h hm hle_j
    have hmp := volume.measurePreserving_sub_left x
    have hae_y : (fun y ↦ h (x - y)) ≤ᵐ[volume] (fun y ↦ j₀ (x - y)) :=
      hmp.quasiMeasurePreserving.ae hae_z
    refine lintegral_mono_ae ?_
    filter_upwards [hae_y] with y hy
    by_cases hyB : y ∈ B
    · simp only [indicator_of_mem hyB]
      by_cases hwy : w y = 0
      · have hgy0 : g y = 0 := by simpa [hyB, hwy] using hgle y
        simp [hgy0, hwy]
      · have hgh : g y = h (x - y) * w y := by
          dsimp only [h]
          rw [sub_sub_cancel]
          simp [hwy, ENNReal.div_mul_cancel hwy (hw_top y)]
        rw [hgh]
        exact mul_le_mul_left hy (w y)
    · have hgy0 : g y = 0 := by simpa [hyB] using hgle y
      simp [hgy0, hyB]
  · exact lintegral_mono fun y ↦ mul_le_mul_left (hj₀le (x - y)) (w y)

/-- Any symmetric kernel `j` admits a Borel measurable symmetric pointwise minorant `j₁ ≤ j`
that preserves the inner integral `∫⁻ y in B, j (x - y) * w y` for every `x`, measurable set
`B`, and finite-valued measurable weight `w`. -/
theorem exists_measurable_symmetric_minorant_kernel {n : ℕ}
    {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hj_symm : IsSymmetricKernel j) :
    ∃ j₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      Measurable j₁ ∧ IsSymmetricKernel j₁ ∧ (∀ z, j₁ z ≤ j z) ∧
        ∀ (x : EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n)))
          (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
          MeasurableSet B → Measurable w → (∀ y, w y ≠ ⊤) →
            ∫⁻ y in B, j (x - y) * w y ∂volume =
              ∫⁻ y in B, j₁ (x - y) * w y ∂volume := by
  obtain ⟨j₀, hj₀m, hj₀le, hj₀eq⟩ := exists_measurable_minorant_kernel j
  let j₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ max (j₀ z) (j₀ (-z))
  refine ⟨j₁, hj₀m.max (hj₀m.comp measurable_neg), fun z ↦ ?_, fun z ↦ ?_,
    fun x B w hB hw hw_top ↦ le_antisymm ?_ ?_⟩
  · simp [j₁, max_comm]
  · exact max_le (hj₀le z) ((hj₀le (-z)).trans_eq (hj_symm z))
  · rw [hj₀eq x B w hB hw hw_top]
    exact lintegral_mono fun y ↦ mul_le_mul_left (le_max_left _ _) (w y)
  · exact lintegral_mono fun y ↦
      mul_le_mul_left (max_le (hj₀le (x - y)) ((hj₀le (-(x - y))).trans_eq (hj_symm (x - y))))
        (w y)

end MeasurableMinorant

end PaperLib.NonlocalEnergy
