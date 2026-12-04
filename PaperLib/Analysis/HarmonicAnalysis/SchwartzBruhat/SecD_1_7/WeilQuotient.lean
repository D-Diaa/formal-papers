module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.UrysohnsLemma

/-!
# Weil Quotient Haar Measure, Fiber Averaging, and Pontryagin Annihilator Duality

Develops fiber averaging, surjectivity onto `C_c(G ⧸ k, ℝ)` without second countability, Weil's
quotient Haar measure and its σ-compact extension, compact-subgroup averaging scaling, Pontryagin
annihilator duality for `G ⧸ k`, and the Fourier–Weil identity for closed subgroups `k ≤ G`.

## Main declarations

`SchwartzBruhat.fiberAverage`, `SchwartzBruhat.quotientAverageCcReal_surjective_nonneg`,
`SchwartzBruhat.IsWeilQuotientMeasure`, `SchwartzBruhat.existsUnique_isWeilQuotientMeasure`,
`SchwartzBruhat.supQuotientContinuousMulEquiv`, `SchwartzBruhat.quotientDualContinuousMulEquiv`,
`SchwartzBruhat.IsWeilQuotientMeasure.pontryaginFourier_quotientAverage`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise CompactlySupported

namespace SchwartzBruhat

/-! ### 1. Closed Subgroup Quotient Setup and Fiber Averaging -/

section FiberAverageBasic

variable {G : Type*} [CommGroup G] [MeasurableSpace G] {k : Subgroup G}

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

/-- Fiber average of a complex-valued function `ϕ : G → ℂ` along a subgroup `k ≤ G` with respect
to a measure `μk` on `k`: `x ↦ ∫ h : k, ϕ (h.1 * x) ∂μk`. -/
@[expose] noncomputable def fiberAverage (μk : Measure k) (ϕ : G → ℂ) (x : G) : ℂ :=
  ∫ h : k, ϕ (h.1 * x) ∂μk

/-- Explicit function-level formula for `fiberAverage`. -/
theorem fiberAverage_def (μk : Measure k) (ϕ : G → ℂ) :
    fiberAverage μk ϕ = fun x ↦ ∫ h : k, ϕ (h.1 * x) ∂μk :=
  rfl

@[simp, grind =]
theorem fiberAverage_apply (μk : Measure k) (ϕ : G → ℂ) (x : G) :
    fiberAverage μk ϕ x = ∫ h : k, ϕ (h.1 * x) ∂μk :=
  rfl

@[simp]
theorem fiberAverage_zero (μk : Measure k) : fiberAverage μk 0 = 0 := by
  ext x; simp [fiberAverage]

/-- Additivity of `fiberAverage` at a point `x` under fiber integrability. -/
theorem fiberAverage_add (μk : Measure k) {ϕ ψ : G → ℂ} {x : G}
    (hϕ : Integrable (fun h : k ↦ ϕ (h.1 * x)) μk)
    (hψ : Integrable (fun h : k ↦ ψ (h.1 * x)) μk) :
    fiberAverage μk (ϕ + ψ) x = fiberAverage μk ϕ x + fiberAverage μk ψ x :=
  integral_add hϕ hψ

/-- Complex scalar homogeneity of `fiberAverage`. -/
theorem fiberAverage_smul (μk : Measure k) (c : ℂ) (ϕ : G → ℂ) (x : G) :
    fiberAverage μk (c • ϕ) x = c • fiberAverage μk ϕ x := by
  simpa [fiberAverage] using integral_smul c (fun h : k ↦ ϕ (h.1 * x)) (μ := μk)

/-- Left invariance of `fiberAverage` along `k` when `μk` is left-invariant. -/
theorem fiberAverage_mul_left (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    (ϕ : G → ℂ) (h : k) (x : G) :
    fiberAverage μk ϕ (h.1 * x) = fiberAverage μk ϕ x := by
  simp only [fiberAverage]
  have hmul : (fun s : k ↦ ϕ (s.1 * (h.1 * x))) = fun s : k ↦ ϕ ((h * s).1 * x) :=
    funext fun s ↦ by change ϕ (s.1 * (h.1 * x)) = ϕ (h.1 * s.1 * x); rw [mul_left_comm, mul_assoc]
  rw [hmul]
  exact integral_mul_left_eq_self (μ := μk) (fun s : k ↦ ϕ (s.1 * x)) h

/-- Real-valued fiber average of `ϕ : G → ℝ` along a subgroup `k ≤ G`. -/
@[expose] noncomputable def fiberAverageReal (μk : Measure k) (ϕ : G → ℝ) (x : G) : ℝ :=
  ∫ h : k, ϕ (h.1 * x) ∂μk

@[simp, grind =]
theorem fiberAverageReal_apply (μk : Measure k) (ϕ : G → ℝ) (x : G) :
    fiberAverageReal μk ϕ x = ∫ h : k, ϕ (h.1 * x) ∂μk :=
  rfl

/-- Left invariance of `fiberAverageReal` along `k` when `μk` is left-invariant. -/
theorem fiberAverageReal_mul_left (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    (ϕ : G → ℝ) (h : k) (x : G) :
    fiberAverageReal μk ϕ (h.1 * x) = fiberAverageReal μk ϕ x := by
  simp only [fiberAverageReal]
  have hmul : (fun s : k ↦ ϕ (s.1 * (h.1 * x))) = fun s : k ↦ ϕ ((h * s).1 * x) :=
    funext fun s ↦ by change ϕ (s.1 * (h.1 * x)) = ϕ (h.1 * s.1 * x); rw [mul_left_comm, mul_assoc]
  rw [hmul]
  exact integral_mul_left_eq_self (μ := μk) (fun s : k ↦ ϕ (s.1 * x)) h

/-- Descended fiber average `Φ_k(ϕ) : (G ⧸ k) → ℂ` defined via `Quotient.lift` from
`fiberAverage μk ϕ`. -/
@[expose] noncomputable def quotientAverage (μk : Measure k) [MeasurableMul k]
    [μk.IsMulLeftInvariant] (ϕ : G → ℂ) : (G ⧸ k) → ℂ :=
  Quotient.lift (fiberAverage μk ϕ) fun a b hab ↦ by
    obtain ⟨h, hh⟩ : ∃ h : k, b = h.1 * a :=
      ⟨⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩,
        by rw [mul_comm (a⁻¹ * b), mul_inv_cancel_left]⟩
    rw [hh, fiberAverage_mul_left]

@[simp, grind =]
theorem quotientAverage_mk (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    (ϕ : G → ℂ) (x : G) :
    quotientAverage μk ϕ (x : G ⧸ k) = ∫ h : k, ϕ (h.1 * x) ∂μk :=
  rfl

@[simp]
theorem quotientAverage_zero (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant] :
    quotientAverage μk (0 : G → ℂ) = 0 := by
  ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; simp [quotientAverage_mk]

/-- Additivity of `quotientAverage` under pointwise fiber integrability. -/
theorem quotientAverage_add (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    {ϕ ψ : G → ℂ} {x : G}
    (hϕ : Integrable (fun h : k ↦ ϕ (h.1 * x)) μk)
    (hψ : Integrable (fun h : k ↦ ψ (h.1 * x)) μk) :
    quotientAverage μk (ϕ + ψ) (x : G ⧸ k) =
      quotientAverage μk ϕ (x : G ⧸ k) + quotientAverage μk ψ (x : G ⧸ k) :=
  fiberAverage_add μk hϕ hψ

/-- Complex scalar homogeneity of `quotientAverage`. -/
theorem quotientAverage_smul (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    (c : ℂ) (ϕ : G → ℂ) (q : G ⧸ k) :
    quotientAverage μk (c • ϕ) q = c • quotientAverage μk ϕ q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact fiberAverage_smul μk c ϕ x

/-- Real-valued descended fiber average `(G ⧸ k) → ℝ`. -/
@[expose] noncomputable def quotientAverageReal (μk : Measure k) [MeasurableMul k]
    [μk.IsMulLeftInvariant] (ϕ : G → ℝ) : (G ⧸ k) → ℝ :=
  Quotient.lift (fiberAverageReal μk ϕ) fun a b hab ↦ by
    obtain ⟨h, hh⟩ : ∃ h : k, b = h.1 * a :=
      ⟨⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩,
        by rw [mul_comm (a⁻¹ * b), mul_inv_cancel_left]⟩
    rw [hh, fiberAverageReal_mul_left]

@[simp, grind =]
theorem quotientAverageReal_mk (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    (ϕ : G → ℝ) (x : G) :
    quotientAverageReal μk ϕ (x : G ⧸ k) = ∫ h : k, ϕ (h.1 * x) ∂μk :=
  rfl

@[simp]
theorem quotientAverageReal_zero (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant] :
    quotientAverageReal μk (0 : G → ℝ) = 0 := by
  ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; simp [quotientAverageReal_mk]

/-- `ℝ≥0∞`-valued descended fiber average `(G ⧸ k) → ℝ≥0∞` via Lebesgue integration. -/
@[expose] noncomputable def quotientAverageENNReal (μk : Measure k) [MeasurableMul k]
    [μk.IsMulLeftInvariant] (f : G → ℝ≥0∞) : (G ⧸ k) → ℝ≥0∞ :=
  Quotient.lift (fun x : G ↦ ∫⁻ h : k, f (h.1 * x) ∂μk) fun a b hab ↦ by
    obtain ⟨h, hh⟩ : ∃ h : k, b = h.1 * a :=
      ⟨⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩,
        by rw [mul_comm (a⁻¹ * b), mul_inv_cancel_left]⟩
    rw [hh]
    have hmul : (fun s : k ↦ f (s.1 * (h.1 * a))) = fun s : k ↦ f ((h * s).1 * a) :=
      funext fun s ↦ by
        change f (s.1 * (h.1 * a)) = f (h.1 * s.1 * a); rw [mul_left_comm, mul_assoc]
    rw [hmul]
    exact (lintegral_mul_left_eq_self (μ := μk) (fun s : k ↦ f (s.1 * a)) h).symm

@[simp, grind =]
theorem quotientAverageENNReal_mk (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    (f : G → ℝ≥0∞) (x : G) :
    quotientAverageENNReal μk f (x : G ⧸ k) = ∫⁻ h : k, f (h.1 * x) ∂μk :=
  rfl

/-- `quotientAverage` commutes with coercion `ℝ → ℂ`. -/
theorem quotientAverage_ofReal (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    (ϕ : G → ℝ) (q : G ⧸ k) :
    quotientAverage μk (fun g ↦ (ϕ g : ℂ)) q = (quotientAverageReal μk ϕ q : ℂ) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact integral_complex_ofReal (fun h : k ↦ ϕ (h.1 * x))

end FiberAverageBasic

section CompactlySupportedAverage

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every compact subset of the target of an open quotient map from a locally compact space is
covered by the image of a compact subset of the source. -/
private lemma exists_isCompact_subset_image_of_isOpenQuotientMap {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenQuotientMap f) {K : Set Y} (hK : IsCompact K) :
    ∃ C : Set X, IsCompact C ∧ K ⊆ f '' C := by
  have hcov (y : Y) : ∃ C : Set X, IsCompact C ∧ y ∈ interior (f '' C) := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    obtain ⟨C, hC, hnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨U, hUC, hUo, hxU⟩ := mem_nhds_iff.mp hnhds
    exact ⟨C, hC, mem_interior.mpr ⟨f '' U, Set.image_mono hUC, hf.isOpenMap U hUo, ⟨x, hxU, rfl⟩⟩⟩
  choose C hCc hCi using hcov
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y ↦ interior (f '' C y))
    (fun _ ↦ isOpen_interior) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hCi y⟩)
  refine ⟨⋃ y ∈ s, C y, s.isCompact_biUnion fun y _ ↦ hCc y, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hzs, hyz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨x, hxC, rfl⟩ := interior_subset hyz
  exact ⟨x, Set.mem_biUnion hzs hxC, rfl⟩

private lemma isCompact_fiber_slice {E : Type*} [Zero E]
    {k : Subgroup G} (hk : IsClosed (k : Set G)) {f : G → E}
    (hf : HasCompactSupport f) {S : Set G} (hS : IsCompact S) :
    IsCompact ((Subtype.val : k → G) ⁻¹' (tsupport f * S⁻¹)) :=
  hk.isClosedEmbedding_subtypeVal.isCompact_preimage (hf.isCompact.mul hS.inv)

/-- Compact support of the descended fiber average of a compactly supported continuous function. -/
theorem hasCompactSupport_quotientAverage_cc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace G] {k : Subgroup G} (μk : Measure k) (f : C_c(G, E)) {g : (G ⧸ k) → E}
    (hg : ∀ x : G, g (x : G ⧸ k) = ∫ h : k, f (h.1 * x) ∂μk) :
    HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact
    (f.hasCompactSupport.image (QuotientGroup.continuous_mk (N := k))) fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  by_contra hnot
  apply hq
  rw [hg x]
  have hzero : ∀ h : k, f (h.1 * x) = 0 := fun h ↦ by
    by_contra hne
    refine hnot ⟨h.1 * x, subset_tsupport f hne, ?_⟩
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h.1).mpr h.2, one_mul]
  simp [hzero]

private lemma integrable_fiber_of_cc {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace G] [BorelSpace G] {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [IsFiniteMeasureOnCompacts μk] (f : C_c(G, E)) (x : G) :
    Integrable (fun h : k ↦ f (h.1 * x)) μk :=
  (f.continuous.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_fiber_slice hk f.hasCompactSupport isCompact_singleton)
      fun h hr ↦ ⟨h.1 * x, subset_tsupport f hr, x⁻¹, rfl, by group⟩)

variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Continuity of the fiber average of any compactly supported continuous function into a
normed space. -/
theorem continuous_fiberAverage_cc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Subgroup G} (hk : IsClosed (k : Set G)) (μk : Measure k)
    [IsFiniteMeasureOnCompacts μk] (f : C_c(G, E)) :
    Continuous fun x : G ↦ ∫ h : k, f (h.1 * x) ∂μk := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨t, ht_comp, ht_nhds⟩ := exists_compact_mem_nhds x₀
  have hcont_fn : ContinuousOn (Function.uncurry fun (x : G) (h : k) ↦ f (h.1 * x))
      (t ×ˢ Set.univ) :=
    (f.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul
      continuous_fst)).continuousOn
  exact (continuousOn_integral_of_compact_support (μ := μk)
    (isCompact_fiber_slice hk f.hasCompactSupport ht_comp) hcont_fn
    fun x h hx hr ↦ by
      by_contra hne
      exact hr ⟨h.1 * x, subset_tsupport f hne, x⁻¹, Set.inv_mem_inv.mpr hx, by group⟩
    ).continuousAt ht_nhds

/-- Real-valued quotient average as a compactly supported continuous map `C_c(G, ℝ) → C_c(G ⧸ k, ℝ)`
for a closed subgroup `k ≤ G`. -/
@[expose] noncomputable def quotientAverageCcReal {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    (f : C_c(G, ℝ)) : C_c(G ⧸ k, ℝ) where
  toFun := quotientAverageReal μk f
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk k).continuous_iff.mpr (continuous_fiberAverage_cc hk μk f)
  hasCompactSupport' := hasCompactSupport_quotientAverage_cc μk f (quotientAverageReal_mk μk f)

@[simp, grind =]
theorem quotientAverageCcReal_apply {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    (f : C_c(G, ℝ)) (q : G ⧸ k) :
    quotientAverageCcReal hk μk f q = quotientAverageReal μk f q :=
  rfl

/-- Additivity of `quotientAverageCcReal`. -/
theorem quotientAverageCcReal_add {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    (f₁ f₂ : C_c(G, ℝ)) :
    quotientAverageCcReal hk μk (f₁ + f₂) =
      quotientAverageCcReal hk μk f₁ + quotientAverageCcReal hk μk f₂ := by
  ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact integral_add (integrable_fiber_of_cc hk μk f₁ x) (integrable_fiber_of_cc hk μk f₂ x)

/-- Scalar homogeneity of `quotientAverageCcReal`. -/
theorem quotientAverageCcReal_smul {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    (c : ℝ) (f : C_c(G, ℝ)) :
    quotientAverageCcReal hk μk (c • f) = c • quotientAverageCcReal hk μk f := by
  ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact integral_const_mul c _

/-- Complex-valued quotient average as a compactly supported continuous map
`C_c(G, ℂ) → C_c(G ⧸ k, ℂ)` for a closed subgroup `k ≤ G`. -/
@[expose] noncomputable def quotientAverageCc {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    (ϕ : C_c(G, ℂ)) : C_c(G ⧸ k, ℂ) where
  toFun := quotientAverage μk ϕ
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk k).continuous_iff.mpr (continuous_fiberAverage_cc hk μk ϕ)
  hasCompactSupport' := hasCompactSupport_quotientAverage_cc μk ϕ (quotientAverage_mk μk ϕ)

@[simp, grind =]
theorem quotientAverageCc_apply {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    (ϕ : C_c(G, ℂ)) (q : G ⧸ k) :
    quotientAverageCc hk μk ϕ q = quotientAverage μk ϕ q :=
  rfl

/-- Additivity of `quotientAverageCc`. -/
theorem quotientAverageCc_add {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    (ϕ₁ ϕ₂ : C_c(G, ℂ)) :
    quotientAverageCc hk μk (ϕ₁ + ϕ₂) =
      quotientAverageCc hk μk ϕ₁ + quotientAverageCc hk μk ϕ₂ := by
  ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact integral_add (integrable_fiber_of_cc hk μk ϕ₁ x) (integrable_fiber_of_cc hk μk ϕ₂ x)

/-- Scalar homogeneity of `quotientAverageCc`. -/
theorem quotientAverageCc_smul {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    (c : ℂ) (ϕ : C_c(G, ℂ)) :
    quotientAverageCc hk μk (c • ϕ) = c • quotientAverageCc hk μk ϕ := by
  ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact integral_smul c _

/-- Nonnegativity-preserving surjectivity of `quotientAverageCcReal` onto `C_c(G ⧸ k, ℝ)`
for any closed subgroup `k ≤ G` equipped with a Haar-like measure `μk` (no second countability
required). -/
theorem quotientAverageCcReal_surjective_nonneg {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    [μk.IsOpenPosMeasure] (F : C_c(G ⧸ k, ℝ)) :
    ∃ f : C_c(G, ℝ),
      quotientAverageCcReal hk μk f = F ∧ ((∀ q, 0 ≤ F q) → ∀ g, 0 ≤ f g) := by
  let q : G → G ⧸ k := QuotientGroup.mk
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have hq_mul (h : k) (g : G) : q (h.1 * g) = q g := by
    change QuotientGroup.mk (h.1 * g) = QuotientGroup.mk g
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h.1).mpr h.2, one_mul]
  obtain ⟨C, hC, hcov⟩ :=
    exists_isCompact_subset_image_of_isOpenQuotientMap hq F.hasCompactSupport.isCompact
  obtain ⟨h0, hh0_eq, hh0_cs, _, hh0_icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC isOpen_univ (Set.subset_univ C)
  let h : C_c(G, ℝ) := ⟨h0, hasCompactSupport_def.mpr hh0_cs⟩
  have hpos (g : G) (hg : q g ∈ tsupport F) : 0 < quotientAverageCcReal hk μk h (q g) := by
    obtain ⟨c, hcC, hcg⟩ := hcov hg
    obtain ⟨s, hs⟩ : ∃ s : k, c = s.1 * g :=
      ⟨⟨g⁻¹ * c, QuotientGroup.eq.mp hcg.symm⟩, by rw [mul_comm (g⁻¹ * c), mul_inv_cancel_left]⟩
    refine (h.continuous.comp (continuous_subtype_val.mul
      continuous_const)).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := s)
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_fiber_slice hk h.hasCompactSupport isCompact_singleton)
        fun r hr ↦ ⟨r.1 * g, subset_tsupport h hr, g⁻¹, rfl, by group⟩)
      (fun r ↦ (hh0_icc _).1) ?_
    rw [← hs, show h c = 1 from hh0_eq hcC]; exact one_ne_zero
  classical
  let avgH : C_c(G ⧸ k, ℝ) := quotientAverageCcReal hk μk h
  let fFun : G → ℝ := fun g ↦ if avgH (q g) = 0 then 0 else F (q g) * h g / avgH (q g)
  have hf_cont : Continuous fFun := by
    let U₁ : Set G := (fun g ↦ avgH (q g)) ⁻¹' {x : ℝ | 0 < x}
    let U₂ : Set G := (q ⁻¹' tsupport F)ᶜ
    have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (avgH.continuous.comp hq.continuous)
    have hU₂ : IsOpen U₂ := ((isClosed_tsupport F).preimage hq.continuous).isOpen_compl
    rw [continuous_iff_continuousAt]; intro g
    by_cases hg : q g ∈ tsupport F
    · have hne : avgH (q g) ≠ 0 := ne_of_gt (hpos g hg)
      exact (((F.continuous.comp hq.continuous).mul h.continuous).continuousAt.div
        (avgH.continuous.comp hq.continuous).continuousAt hne).congr
        (by filter_upwards [hU₁.mem_nhds (hpos g hg)] with x hx
            have hxne : avgH (q x) ≠ 0 := ne_of_gt hx
            simp [fFun, hxne])
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (by filter_upwards [hU₂.mem_nhds hg] with x hx
            simp [fFun, image_eq_zero_of_notMem_tsupport hx])
  refine ⟨⟨⟨fFun, hf_cont⟩, HasCompactSupport.of_support_subset_isCompact
    h.hasCompactSupport.isCompact
    fun g hg ↦ subset_tsupport h fun hh0 ↦ hg (by simp [fFun, hh0])⟩, ?_, fun hFnn g ↦ ?_⟩
  · ext y; obtain ⟨g, rfl⟩ := hq.surjective y
    rw [quotientAverageCcReal_apply, quotientAverageReal_mk]
    by_cases hqg : q g ∈ tsupport F
    · have hne : avgH (q g) ≠ 0 := ne_of_gt (hpos g hqg)
      have hrg (r : k) : fFun (r.1 * g) = (F (q g) / avgH (q g)) * h (r.1 * g) := by
        simp only [fFun, hq_mul r g, hne, ↓reduceIte]; ring
      change ∫ r : k, fFun (r.1 * g) ∂μk = F (q g)
      simp_rw [hrg, integral_const_mul]
      exact div_mul_cancel₀ _ hne
    · have hF0 : F (q g) = 0 := image_eq_zero_of_notMem_tsupport hqg
      have hrg (r : k) : fFun (r.1 * g) = 0 := by simp [fFun, hq_mul r g, hF0]
      change ∫ r : k, fFun (r.1 * g) ∂μk = F (q g); simp [hrg, hF0]
  · change 0 ≤ fFun g; dsimp only [fFun]; split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hFnn (q g)) (hh0_icc g).1)
        (integral_nonneg fun r ↦ (hh0_icc _).1)

/-- Surjectivity of `quotientAverageCcReal`. -/
theorem quotientAverageCcReal_surjective {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    [μk.IsOpenPosMeasure] :
    Function.Surjective (quotientAverageCcReal hk μk) := fun F ↦
  let ⟨f, hf, _⟩ := quotientAverageCcReal_surjective_nonneg hk μk F; ⟨f, hf⟩

/-- Surjectivity of `quotientAverageCc` onto `C_c(G ⧸ k, ℂ)`. -/
theorem quotientAverageCc_surjective {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    [μk.IsOpenPosMeasure] :
    Function.Surjective (quotientAverageCc hk μk) := fun Φ ↦ by
  let Φre : C_c(G ⧸ k, ℝ) :=
    ⟨⟨fun q ↦ (Φ q).re, Complex.continuous_re.comp Φ.continuous⟩,
      Φ.hasCompactSupport.comp_left Complex.zero_re⟩
  let Φim : C_c(G ⧸ k, ℝ) :=
    ⟨⟨fun q ↦ (Φ q).im, Complex.continuous_im.comp Φ.continuous⟩,
      Φ.hasCompactSupport.comp_left Complex.zero_im⟩
  obtain ⟨fre, hfre⟩ := quotientAverageCcReal_surjective hk μk Φre
  obtain ⟨fim, hfim⟩ := quotientAverageCcReal_surjective hk μk Φim
  let ϕ : C_c(G, ℂ) :=
    ⟨⟨fun g ↦ (fre g : ℂ) + Complex.I * (fim g : ℂ),
      (Complex.continuous_ofReal.comp fre.continuous).add
        (continuous_const.mul (Complex.continuous_ofReal.comp fim.continuous))⟩,
      HasCompactSupport.of_support_subset_isCompact
        (fre.hasCompactSupport.isCompact.union fim.hasCompactSupport.isCompact) fun g hg ↦ by
          by_contra hnot
          have h1 : fre g = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (Or.inl h)
          have h2 : fim g = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (Or.inr h)
          exact hg (by simp [h1, h2])⟩
  refine ⟨ϕ, ?_⟩
  ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [quotientAverageCc_apply, quotientAverage_mk]
  have hre : Integrable (fun h : k ↦ (fre (h.1 * x) : ℂ)) μk :=
    (integrable_fiber_of_cc hk μk fre x).ofReal
  have him : Integrable (fun h : k ↦ Complex.I * (fim (h.1 * x) : ℂ)) μk :=
    (integrable_fiber_of_cc hk μk fim x).ofReal.const_mul Complex.I
  change ∫ h : k, ((fre (h.1 * x) : ℂ) + Complex.I * (fim (h.1 * x) : ℂ)) ∂μk = Φ (x : G ⧸ k)
  rw [integral_add hre him, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  have h1 : (∫ h : k, fre (h.1 * x) ∂μk) = (Φ (x : G ⧸ k)).re := by
    simpa [quotientAverageCcReal_apply, quotientAverageReal_mk, Φre] using
      DFunLike.congr_fun hfre (x : G ⧸ k)
  have h2 : (∫ h : k, fim (h.1 * x) ∂μk) = (Φ (x : G ⧸ k)).im := by
    simpa [quotientAverageCcReal_apply, quotientAverageReal_mk, Φim] using
      DFunLike.congr_fun hfim (x : G ⧸ k)
  rw [h1, h2, mul_comm, Complex.re_add_im]

end CompactlySupportedAverage

/-! ### 2. Weil's Quotient Haar Measure Theorem and Extensions -/

section WeilQuotientMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Predicate characterizing the unique regular Haar measure `μQ` on `G ⧸ k` compatible with
Haar measures `μG` on `G` and `μk` on `k` via Weil's quotient integral formula on `C_c(G, ℝ)`. -/
@[expose] def IsWeilQuotientMeasure {k : Subgroup G}
    [MeasurableSpace (G ⧸ k)]
    (μG : Measure G) (μk : Measure k) [μk.IsMulLeftInvariant]
    (μQ : Measure (G ⧸ k)) : Prop :=
  μQ.IsHaarMeasure ∧ μQ.Regular ∧
    ∀ f : C_c(G, ℝ), ∫ q : G ⧸ k, quotientAverageReal μk f q ∂μQ = ∫ g : G, f g ∂μG

variable [LocallyCompactSpace G]

/-- Uniqueness of the Weil quotient Haar measure for a closed subgroup `k ≤ G`. -/
theorem IsWeilQuotientMeasure.unique {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    {μG : Measure G} {μk : Measure k} [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    [μk.IsOpenPosMeasure] {μQ₁ μQ₂ : Measure (G ⧸ k)}
    (h₁ : IsWeilQuotientMeasure μG μk μQ₁) (h₂ : IsWeilQuotientMeasure μG μk μQ₂) :
    μQ₁ = μQ₂ := by
  have : IsClosed (k : Set G) := hk
  have _ : μQ₁.Regular := h₁.2.1
  have _ : μQ₂.Regular := h₂.2.1
  refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
  obtain ⟨f, rfl⟩ := quotientAverageCcReal_surjective hk μk F
  exact (h₁.2.2 f).trans (h₂.2.2 f).symm

private lemma weil_integral_eq_zero_of_avg_eq_zero {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μG : Measure G) [μG.IsHaarMeasure]
    (μk : Measure k) [μk.IsHaarMeasure] [μk.Regular]
    (f : C_c(G, ℝ)) (hf0 : quotientAverageCcReal hk μk f = 0) :
    ∫ g : G, f g ∂μG = 0 := by
  have : IsClosed (k : Set G) := hk
  have _ : LocallyCompactSpace k := hk.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let q : G → G ⧸ k := QuotientGroup.mk
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨u0, hu0_eq, hu0_cs, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (f.hasCompactSupport.isCompact.image hq.continuous) isOpen_univ (Set.subset_univ _)
  obtain ⟨h, hh_avg⟩ :=
    quotientAverageCcReal_surjective hk μk ⟨u0, hasCompactSupport_def.mpr hu0_cs⟩
  have hprod_cs (a b : C_c(G, ℝ)) :
      HasCompactSupport (fun p : G × k ↦ a p.1 * b (p.2.1 * p.1)) :=
    HasCompactSupport.of_support_subset_isCompact
      (a.hasCompactSupport.isCompact.prod
        (isCompact_fiber_slice hk b.hasCompactSupport a.hasCompactSupport.isCompact))
      fun ⟨g, r⟩ hne ↦ ⟨subset_tsupport a (fun h0 ↦ hne (by simp [h0])),
        ⟨r.1 * g, subset_tsupport b (fun h0 ↦ hne (by simp [h0])), g⁻¹,
          Set.inv_mem_inv.mpr (subset_tsupport a (fun h0 ↦ hne (by simp [h0]))), by group⟩⟩
  have hprod_cs2 :
      HasCompactSupport (Function.uncurry fun (g : G) (r : k) ↦ f (r.1 * g) * h g) :=
    HasCompactSupport.of_support_subset_isCompact (hprod_cs h f).isCompact fun ⟨g, r⟩ hne ↦
      subset_tsupport _ (by simpa [mul_comm] using hne)
  calc ∫ g, f g ∂μG
      = ∫ g, f g * quotientAverageCcReal hk μk h (q g) ∂μG :=
          integral_congr_ae (Eventually.of_forall fun g ↦ by
            dsimp only
            by_cases hg : g ∈ tsupport f
            · have hu : quotientAverageCcReal hk μk h (q g) = 1 := by
                rw [hh_avg]; exact hu0_eq ⟨g, hg, rfl⟩
              rw [hu, mul_one]
            · rw [image_eq_zero_of_notMem_tsupport hg, zero_mul])
    _ = ∫ g, ∫ r : k, f g * h (r.1 * g) ∂μk ∂μG :=
          integral_congr_ae (Eventually.of_forall fun g ↦ by
            dsimp only
            rw [quotientAverageCcReal_apply, quotientAverageReal_mk, integral_const_mul])
    _ = ∫ r : k, ∫ g, f g * h (r.1 * g) ∂μG ∂μk :=
          integral_integral_swap_of_hasCompactSupport
            ((f.continuous.comp continuous_fst).mul (h.continuous.comp
              ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)))
            (hprod_cs f h)
    _ = ∫ r : k, ∫ g, f (r.1⁻¹ * g) * h g ∂μG ∂μk :=
          integral_congr_ae (Eventually.of_forall fun r ↦ by
            simpa [← mul_assoc] using integral_mul_left_eq_self (μ := μG)
              (fun g ↦ f (r.1⁻¹ * g) * h g) r.1)
    _ = ∫ r : k, ∫ g, f (r.1 * g) * h g ∂μG ∂μk := by
          simpa using integral_inv_eq_self (μ := μk)
            (fun r : k ↦ ∫ g, f (r.1 * g) * h g ∂μG)
    _ = ∫ g, (∫ r : k, f (r.1 * g) * h g ∂μk) ∂μG :=
          (integral_integral_swap_of_hasCompactSupport
            ((f.continuous.comp
              ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
              (h.continuous.comp continuous_fst)) hprod_cs2).symm
    _ = ∫ g, quotientAverageCcReal hk μk f (q g) * h g ∂μG :=
          integral_congr_ae (Eventually.of_forall fun g ↦ by
            dsimp only; rw [integral_mul_const]; rfl)
    _ = 0 := by simp [hf0]

/-- **Weil's Quotient Haar Measure Theorem**: for any closed subgroup `k ≤ G` of a locally
compact abelian group `G` and Haar measures `μG` on `G` and regular `μk` on `k`, there exists a
unique regular Haar measure `μQ` on `G ⧸ k` satisfying Weil's integral formula on `C_c(G, ℝ)`. -/
theorem existsUnique_isWeilQuotientMeasure {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μk : Measure k) [μk.IsHaarMeasure] [μk.Regular] :
    ∃! μQ : Measure (G ⧸ k), IsWeilQuotientMeasure μG μk μQ := by
  have : IsClosed (k : Set G) := hk
  let q : G → G ⧸ k := QuotientGroup.mk
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have havg_eq (f₁ f₂ : C_c(G, ℝ))
      (h : quotientAverageCcReal hk μk f₁ = quotientAverageCcReal hk μk f₂) :
      ∫ g, f₁ g ∂μG = ∫ g, f₂ g ∂μG := by
    have h0 := weil_integral_eq_zero_of_avg_eq_zero hk μG μk (f₁ + (-1 : ℝ) • f₂) (by
      rw [quotientAverageCcReal_add, quotientAverageCcReal_smul, h]; ext x; simp)
    have hadd : ∫ g, f₁ g + (-1 : ℝ) * f₂ g ∂μG =
        ∫ g, f₁ g ∂μG + ∫ g, (-1 : ℝ) * f₂ g ∂μG :=
      integral_add (f₁.continuous.integrable_of_hasCompactSupport f₁.hasCompactSupport)
        ((f₂.continuous.integrable_of_hasCompactSupport f₂.hasCompactSupport).const_mul (-1 : ℝ))
    have hsm : ∫ g, (-1 : ℝ) * f₂ g ∂μG = (-1 : ℝ) * ∫ g, f₂ g ∂μG := integral_const_mul (-1 : ℝ) _
    change ∫ g, f₁ g + (-1 : ℝ) * f₂ g ∂μG = 0 at h0
    linarith [hadd, hsm]
  let surj := quotientAverageCcReal_surjective_nonneg hk μk
  have hint_cc (f : C_c(G, ℝ)) : Integrable f μG :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let Λ : C_c(G ⧸ k, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun F ↦ ∫ g, (surj F).choose g ∂μG
      map_add' := fun F₁ F₂ ↦ by
        rw [havg_eq _ ((surj F₁).choose + (surj F₂).choose) (by
          rw [quotientAverageCcReal_add, (surj F₁).choose_spec.1,
            (surj F₂).choose_spec.1, (surj (F₁ + F₂)).choose_spec.1])]
        exact integral_add (hint_cc _) (hint_cc _)
      map_smul' := fun c F ↦ by
        rw [havg_eq _ (c • (surj F).choose) (by
          rw [quotientAverageCcReal_smul, (surj F).choose_spec.1, (surj (c • F)).choose_spec.1])]
        exact integral_const_mul c _
      monotone' := fun F₁ F₂ hle ↦ by
        change ∫ g, (surj F₁).choose g ∂μG ≤ ∫ g, (surj F₂).choose g ∂μG
        have hs := (surj (F₂ - F₁)).choose_spec
        have heq := havg_eq (surj F₂).choose ((surj F₁).choose + (surj (F₂ - F₁)).choose) (by
          rw [quotientAverageCcReal_add, (surj F₁).choose_spec.1, (surj F₂).choose_spec.1, hs.1,
            add_sub_cancel])
        have hadd := integral_add (hint_cc (surj F₁).choose) (hint_cc (surj (F₂ - F₁)).choose)
        have hnn : 0 ≤ ∫ g, (surj (F₂ - F₁)).choose g ∂μG :=
          integral_nonneg fun g ↦ hs.2 (fun y ↦ sub_nonneg.mpr hle y) g
        change ∫ g, (surj F₂).choose g ∂μG =
          ∫ g, (surj F₁).choose g + (surj (F₂ - F₁)).choose g ∂μG at heq
        linarith }
  have hΛ_avg (f : C_c(G, ℝ)) : Λ (quotientAverageCcReal hk μk f) = ∫ g, f g ∂μG :=
    havg_eq (surj (quotientAverageCcReal hk μk f)).choose f
      (surj (quotientAverageCcReal hk μk f)).choose_spec.1
  let μQ : Measure (G ⧸ k) := RealRMK.rieszMeasure Λ
  have hμQ_reg : μQ.Regular := RealRMK.regular_rieszMeasure Λ
  have hμQ_weil (f : C_c(G, ℝ)) :
      ∫ y : G ⧸ k, quotientAverageReal μk f y ∂μQ = ∫ g : G, f g ∂μG := by
    have h1 := RealRMK.integral_rieszMeasure Λ (quotientAverageCcReal hk μk f)
    rwa [hΛ_avg f] at h1
  have hμQ_inv : μQ.IsMulLeftInvariant := ⟨fun y₀ ↦ by
    obtain ⟨g₀, rfl⟩ := hq.surjective y₀
    have _ : (μQ.map (q g₀ * ·)).Regular :=
      Measure.Regular.map (μ := μQ) (Homeomorph.mulLeft (q g₀))
    refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
    rw [show (q g₀ * · : G ⧸ k → G ⧸ k) = (Homeomorph.mulLeft (q g₀)).toMeasurableEquiv from rfl,
      integral_map_equiv (Homeomorph.mulLeft (q g₀)).toMeasurableEquiv F,
      RealRMK.integral_rieszMeasure Λ F]
    let F' : C_c(G ⧸ k, ℝ) :=
      ⟨⟨fun y ↦ F (q g₀ * y), F.continuous.comp (continuous_const_mul (q g₀))⟩,
        F.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (q g₀))⟩
    obtain ⟨f, hf_avg⟩ := quotientAverageCcReal_surjective hk μk F
    let f' : C_c(G, ℝ) :=
      ⟨⟨fun g ↦ f (g₀ * g), f.continuous.comp (continuous_const_mul g₀)⟩,
        f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g₀)⟩
    have hf'_avg : quotientAverageCcReal hk μk f' = F' := by
      ext y; obtain ⟨g, rfl⟩ := hq.surjective y
      change ∫ r : k, f (g₀ * (r.1 * g)) ∂μk = F (q g₀ * q g)
      rw [← QuotientGroup.mk_mul, ← hf_avg]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by dsimp only; rw [mul_left_comm])
    change ∫ y, F' y ∂μQ = Λ F
    rw [RealRMK.integral_rieszMeasure Λ F', ← hf_avg, ← hf'_avg, hΛ_avg f, hΛ_avg f']
    exact integral_mul_left_eq_self (μ := μG) f g₀⟩
  have hμQ_openPos : μQ.IsOpenPosMeasure := ⟨fun U hU ⟨y₀, hy₀⟩ hU0 ↦ by
    obtain ⟨F0, hF0_eq, hF0_cs, hF0_sub, hF0_icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hU
        (Set.singleton_subset_iff.mpr hy₀)
    let F : C_c(G ⧸ k, ℝ) := ⟨F0, hasCompactSupport_def.mpr hF0_cs⟩
    obtain ⟨f, hf_avg, hf_nn⟩ := surj F
    obtain ⟨g₀, hg₀⟩ : ∃ g, f g ≠ 0 := by
      by_contra hall; push Not at hall
      have hF0 : F y₀ = 0 := by
        rw [← hf_avg]; obtain ⟨x, rfl⟩ := hq.surjective y₀
        change ∫ r : k, f (r.1 * x) ∂μk = 0; simp [hall]
      have hF1 : F y₀ = 1 := hF0_eq (Set.mem_singleton y₀)
      linarith
    have hpos : 0 < ∫ g, f g ∂μG :=
      f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        f.hasCompactSupport (hf_nn fun y ↦ (hF0_icc y).1) hg₀
    have hzero : ∫ y, F y ∂μQ = 0 := by
      rw [integral_congr_ae (by
        filter_upwards [compl_mem_ae_iff.mpr hU0] with y hy
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hF0_sub hmem))]; simp
    have heq := hμQ_weil f
    change ∫ y, quotientAverageCcReal hk μk f y ∂μQ = ∫ g, f g ∂μG at heq
    rw [hf_avg, hzero] at heq; linarith⟩
  have hμQ_haar : μQ.IsHaarMeasure := {}
  exact ⟨μQ, ⟨hμQ_haar, hμQ_reg, hμQ_weil⟩,
    fun μ' hμ' ↦ hμ'.unique hk ⟨hμQ_haar, hμQ_reg, hμQ_weil⟩⟩

/-- The unique Weil quotient Haar measure on `G ⧸ k` associated to Haar measures `μG` and
regular `μk`. -/
noncomputable def weilQuotientMeasure {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μk : Measure k) [μk.IsHaarMeasure] [μk.Regular] : Measure (G ⧸ k) :=
  (existsUnique_isWeilQuotientMeasure hk μG μk).exists.choose

/-- `weilQuotientMeasure` satisfies `IsWeilQuotientMeasure`. -/
theorem weilQuotientMeasure_spec {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μk : Measure k) [μk.IsHaarMeasure] [μk.Regular] :
    IsWeilQuotientMeasure μG μk (weilQuotientMeasure hk μG μk) :=
  (existsUnique_isWeilQuotientMeasure hk μG μk).exists.choose_spec

/-- Any measure satisfying `IsWeilQuotientMeasure` equals `weilQuotientMeasure`. -/
theorem IsWeilQuotientMeasure.eq_weilQuotientMeasure {k : Subgroup G}
    (hk : IsClosed (k : Set G)) [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    {μG : Measure G} [μG.IsHaarMeasure]
    {μk : Measure k} [μk.IsHaarMeasure] [μk.Regular]
    {μQ : Measure (G ⧸ k)} (hW : IsWeilQuotientMeasure μG μk μQ) :
    μQ = weilQuotientMeasure hk μG μk :=
  hW.unique hk (weilQuotientMeasure_spec hk μG μk)

/-- Complex Weil quotient integral formula for compactly supported continuous functions
`ϕ : C_c(G, ℂ)`. -/
theorem IsWeilQuotientMeasure.integral_quotientAverage_cc {k : Subgroup G}
    (hk : IsClosed (k : Set G)) [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μk : Measure k} [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    {μQ : Measure (G ⧸ k)} (hW : IsWeilQuotientMeasure μG μk μQ) (ϕ : C_c(G, ℂ)) :
    ∫ q : G ⧸ k, quotientAverage μk ϕ q ∂μQ = ∫ g : G, ϕ g ∂μG := by
  have _ : IsFiniteMeasureOnCompacts μQ := hW.1.toIsFiniteMeasureOnCompacts
  let ϕre : C_c(G, ℝ) :=
    ⟨⟨fun g ↦ (ϕ g).re, Complex.continuous_re.comp ϕ.continuous⟩,
      ϕ.hasCompactSupport.comp_left Complex.zero_re⟩
  let ϕim : C_c(G, ℝ) :=
    ⟨⟨fun g ↦ (ϕ g).im, Complex.continuous_im.comp ϕ.continuous⟩,
      ϕ.hasCompactSupport.comp_left Complex.zero_im⟩
  have havg_split (q : G ⧸ k) :
      quotientAverage μk ϕ q =
        (quotientAverageReal μk ϕre q : ℂ) + Complex.I * (quotientAverageReal μk ϕim q : ℂ) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [quotientAverage_mk, quotientAverageReal_mk, quotientAverageReal_mk]
    have hsplit : (fun h : k ↦ ϕ (h.1 * x)) =
        fun h : k ↦ (ϕre (h.1 * x) : ℂ) + Complex.I * (ϕim (h.1 * x) : ℂ) :=
      funext fun h ↦ by
        change ϕ (h.1 * x) = ((ϕ (h.1 * x)).re : ℂ) + Complex.I * ((ϕ (h.1 * x)).im : ℂ)
        rw [mul_comm Complex.I, Complex.re_add_im]
    have hre_i : Integrable (fun h : k ↦ (ϕre (h.1 * x) : ℂ)) μk :=
      (integrable_fiber_of_cc hk μk ϕre x).ofReal
    have him_i : Integrable (fun h : k ↦ Complex.I * (ϕim (h.1 * x) : ℂ)) μk :=
      (integrable_fiber_of_cc hk μk ϕim x).ofReal.const_mul Complex.I
    rw [hsplit, integral_add hre_i him_i, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal]
  have hq_re_int : Integrable (fun q : G ⧸ k ↦ (quotientAverageReal μk ϕre q : ℂ)) μQ :=
    ((quotientAverageCcReal hk μk ϕre).continuous.integrable_of_hasCompactSupport
      (quotientAverageCcReal hk μk ϕre).hasCompactSupport).ofReal
  have hq_im_int :
      Integrable (fun q : G ⧸ k ↦ Complex.I * (quotientAverageReal μk ϕim q : ℂ)) μQ :=
    ((quotientAverageCcReal hk μk ϕim).continuous.integrable_of_hasCompactSupport
      (quotientAverageCcReal hk μk ϕim).hasCompactSupport).ofReal.const_mul Complex.I
  have hg_re_int : Integrable (fun g : G ↦ (ϕre g : ℂ)) μG :=
    (ϕre.continuous.integrable_of_hasCompactSupport ϕre.hasCompactSupport).ofReal
  have hg_im_int : Integrable (fun g : G ↦ Complex.I * (ϕim g : ℂ)) μG :=
    (ϕim.continuous.integrable_of_hasCompactSupport ϕim.hasCompactSupport).ofReal.const_mul
      Complex.I
  have hϕ_split : (fun g : G ↦ ϕ g) = fun g : G ↦ (ϕre g : ℂ) + Complex.I * (ϕim g : ℂ) :=
    funext fun g ↦ by
      change ϕ g = ((ϕ g).re : ℂ) + Complex.I * ((ϕ g).im : ℂ)
      rw [mul_comm Complex.I, Complex.re_add_im]
  simp_rw [havg_split]
  rw [integral_add hq_re_int hq_im_int, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal, hW.2.2 ϕre, hW.2.2 ϕim, hϕ_split, integral_add hg_re_int hg_im_int,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

omit [MeasurableSpace G] [BorelSpace G] in
private lemma exists_monotone_cc_cutoff {S : ℕ → Set G} (hS : ∀ n, IsCompact (S n)) :
    ∃ χ : ℕ → C_c(G, ℝ),
      (∀ n g, 0 ≤ χ n g) ∧ (∀ n g, χ n g ≤ 1) ∧
      (∀ n g, χ n g ≤ χ (n + 1) g) ∧ (∀ n, ∀ g ∈ S n, χ n g = 1) := by
  have step (C : Set G) (hC : IsCompact C) :
      ∃ u : C_c(G, ℝ), (∀ g ∈ C, u g = 1) ∧ (∀ g, u g ∈ Set.Icc (0 : ℝ) 1) := by
    obtain ⟨u0, hu0_eq, hu0_cs, _, hu0_icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hC isOpen_univ (Set.subset_univ C)
    exact ⟨⟨u0, hasCompactSupport_def.mpr hu0_cs⟩, hu0_eq, hu0_icc⟩
  let build : ℕ → {u : C_c(G, ℝ) // ∀ g, u g ∈ Set.Icc (0 : ℝ) 1} :=
    Nat.rec
      ⟨(step (S 0) (hS 0)).choose, (step (S 0) (hS 0)).choose_spec.2⟩
      fun n prev ↦
        let h := step (S (n + 1) ∪ tsupport (prev.1 : G → ℝ))
          ((hS (n + 1)).union prev.1.hasCompactSupport.isCompact)
        ⟨h.choose, h.choose_spec.2⟩
  refine ⟨fun n ↦ (build n).1, fun n g ↦ ((build n).2 g).1, fun n g ↦ ((build n).2 g).2,
    fun n g ↦ ?_, fun n g hg ↦ ?_⟩
  · by_cases hmem : g ∈ tsupport ((build n).1 : G → ℝ)
    · have h1 : (build (n + 1)).1 g = 1 :=
        (step (S (n + 1) ∪ tsupport ((build n).1 : G → ℝ))
          ((hS (n + 1)).union (build n).1.hasCompactSupport.isCompact)).choose_spec.1 g
          (Or.inr hmem)
      rw [h1]; exact ((build n).2 g).2
    · rw [image_eq_zero_of_notMem_tsupport hmem]; exact ((build (n + 1)).2 g).1
  · cases n with
    | zero => exact (step (S 0) (hS 0)).choose_spec.1 g hg
    | succ m =>
      exact (step (S (m + 1) ∪ tsupport ((build m).1 : G → ℝ))
        ((hS (m + 1)).union (build m).1.hasCompactSupport.isCompact)).choose_spec.1 g (Or.inl hg)

/-- Monotone Tonelli-type Weil identity in `ℝ≥0∞` for nonnegative continuous functions with
σ-compact support, together with measurability of the `ℝ≥0∞` quotient average. -/
theorem IsWeilQuotientMeasure.lintegral_quotientAverageENNReal_of_sigmaCompact
    {k : Subgroup G} (hk : IsClosed (k : Set G)) [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μk : Measure k} [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    {μQ : Measure (G ⧸ k)} (hW : IsWeilQuotientMeasure μG μk μQ)
    {f : G → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ g, 0 ≤ f g)
    (hf_supp : ∃ S : ℕ → Set G, (∀ n, IsCompact (S n)) ∧ ∀ g, f g ≠ 0 → g ∈ ⋃ n, S n) :
    Measurable (quotientAverageENNReal μk fun g ↦ ENNReal.ofReal (f g)) ∧
      ∫⁻ q : G ⧸ k, quotientAverageENNReal μk (fun g ↦ ENNReal.ofReal (f g)) q ∂μQ =
        ∫⁻ g : G, ENNReal.ofReal (f g) ∂μG := by
  have _ : IsFiniteMeasureOnCompacts μQ := hW.1.toIsFiniteMeasureOnCompacts
  obtain ⟨S, hS_comp, hS_cov⟩ := hf_supp
  obtain ⟨χ, hχ_nn, hχ_le1, hχ_mono, hχ_one⟩ := exists_monotone_cc_cutoff hS_comp
  have hχ_mono' : Monotone (fun n g ↦ χ n g) := monotone_nat_of_le_succ fun n g ↦ hχ_mono n g
  let fn : ℕ → C_c(G, ℝ) := fun n ↦
    ⟨⟨fun g ↦ χ n g * f g, (χ n).continuous.mul hf_cont⟩,
      HasCompactSupport.of_support_subset_isCompact (χ n).hasCompactSupport.isCompact fun g hg ↦
        subset_tsupport (χ n) fun h0 ↦ hg (by simp [h0])⟩
  have hfn_nn (n : ℕ) (g : G) : 0 ≤ fn n g := mul_nonneg (hχ_nn n g) (hf_nn g)
  have hfn_mono (g : G) : Monotone fun n ↦ ENNReal.ofReal (fn n g) := fun m n hmn ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hχ_mono' hmn g) (hf_nn g))
  have hfn_iSup (g : G) : (⨆ n, ENNReal.ofReal (fn n g)) = ENNReal.ofReal (f g) := by
    apply le_antisymm
    · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hf_nn g) (hχ_le1 n g))
    · by_cases hfg : f g = 0
      · simp [hfg]
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hS_cov g hfg)
        refine le_iSup_of_le m ?_
        change ENNReal.ofReal (f g) ≤ ENNReal.ofReal (χ m g * f g)
        rw [hχ_one m g hm, one_mul]
  have havg_iSup (q : G ⧸ k) :
      quotientAverageENNReal μk (fun g ↦ ENNReal.ofReal (f g)) q =
        ⨆ n, ENNReal.ofReal (quotientAverageCcReal hk μk (fn n) q) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [quotientAverageENNReal_mk]
    have hfun : (fun h : k ↦ ENNReal.ofReal (f (h.1 * x))) =
        fun h : k ↦ ⨆ n, ENNReal.ofReal (fn n (h.1 * x)) :=
      funext fun h ↦ (hfn_iSup (h.1 * x)).symm
    have hm (n : ℕ) : Measurable fun h : k ↦ ENNReal.ofReal (fn n (h.1 * x)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((fn n).continuous.comp (continuous_subtype_val.mul continuous_const)).measurable
    rw [hfun, lintegral_iSup hm (fun m n hmn h ↦ hfn_mono (h.1 * x) hmn)]
    refine iSup_congr fun n ↦ ?_
    rw [quotientAverageCcReal_apply, quotientAverageReal_mk,
      ofReal_integral_eq_lintegral_ofReal (integrable_fiber_of_cc hk μk (fn n) x)
        (Eventually.of_forall fun h ↦ hfn_nn n (h.1 * x))]
  have havg_meas : Measurable (quotientAverageENNReal μk fun g ↦ ENNReal.ofReal (f g)) := by
    rw [show quotientAverageENNReal μk (fun g ↦ ENNReal.ofReal (f g)) =
      fun q ↦ ⨆ n, ENNReal.ofReal (quotientAverageCcReal hk μk (fn n) q) from funext havg_iSup]
    exact Measurable.iSup fun n ↦
      ENNReal.continuous_ofReal.measurable.comp
        (quotientAverageCcReal hk μk (fn n)).continuous.measurable
  refine ⟨havg_meas, ?_⟩
  have havg_mono : Monotone fun n q ↦ ENNReal.ofReal (quotientAverageCcReal hk μk (fn n) q) := by
    intro m n hmn q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ENNReal.ofReal_le_ofReal (integral_mono (integrable_fiber_of_cc hk μk (fn m) x)
      (integrable_fiber_of_cc hk μk (fn n) x)
      fun h ↦ mul_le_mul_of_nonneg_right (hχ_mono' hmn (h.1 * x)) (hf_nn (h.1 * x)))
  calc ∫⁻ q : G ⧸ k, quotientAverageENNReal μk (fun g ↦ ENNReal.ofReal (f g)) q ∂μQ
      = ∫⁻ q : G ⧸ k, ⨆ n, ENNReal.ofReal (quotientAverageCcReal hk μk (fn n) q) ∂μQ :=
          lintegral_congr havg_iSup
    _ = ⨆ n, ∫⁻ q : G ⧸ k, ENNReal.ofReal (quotientAverageCcReal hk μk (fn n) q) ∂μQ :=
          lintegral_iSup (fun n ↦ ENNReal.continuous_ofReal.measurable.comp
            (quotientAverageCcReal hk μk (fn n)).continuous.measurable) havg_mono
    _ = ⨆ n, ENNReal.ofReal (∫ q : G ⧸ k, quotientAverageCcReal hk μk (fn n) q ∂μQ) :=
          iSup_congr fun n ↦ (ofReal_integral_eq_lintegral_ofReal
            (f := fun q : G ⧸ k ↦ quotientAverageCcReal hk μk (fn n) q)
            ((quotientAverageCcReal hk μk (fn n)).continuous.integrable_of_hasCompactSupport
              (quotientAverageCcReal hk μk (fn n)).hasCompactSupport)
            (Eventually.of_forall fun q ↦ by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
              exact integral_nonneg fun h ↦ hfn_nn n (h.1 * x))).symm
    _ = ⨆ n, ENNReal.ofReal (∫ g : G, fn n g ∂μG) :=
          iSup_congr fun n ↦ congrArg ENNReal.ofReal (hW.2.2 (fn n))
    _ = ⨆ n, ∫⁻ g : G, ENNReal.ofReal (fn n g) ∂μG :=
          iSup_congr fun n ↦ ofReal_integral_eq_lintegral_ofReal (f := fun g : G ↦ fn n g)
            ((fn n).continuous.integrable_of_hasCompactSupport (fn n).hasCompactSupport)
            (Eventually.of_forall fun g ↦ hfn_nn n g)
    _ = ∫⁻ g : G, ⨆ n, ENNReal.ofReal (fn n g) ∂μG :=
          (lintegral_iSup
            (fun n ↦ ENNReal.continuous_ofReal.measurable.comp (fn n).continuous.measurable)
            (fun m n hmn g ↦ hfn_mono g hmn)).symm
    _ = ∫⁻ g : G, ENNReal.ofReal (f g) ∂μG := lintegral_congr hfn_iSup

/-- Complex Weil quotient integral formula for any continuous `μG`-integrable function `ϕ : G → ℂ`
with σ-compact support: yields a.e.-fiber integrability, `μQ`-integrability of
`quotientAverage μk ϕ`, and the Weil identity `∫ q, quotientAverage μk ϕ q ∂μQ = ∫ g, ϕ g ∂μG`. -/
theorem IsWeilQuotientMeasure.integral_quotientAverage_of_sigmaCompact
    {k : Subgroup G} (hk : IsClosed (k : Set G)) [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μk : Measure k} [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    {μQ : Measure (G ⧸ k)} (hW : IsWeilQuotientMeasure μG μk μQ)
    {ϕ : G → ℂ} (hϕ_cont : Continuous ϕ) (hϕ_int : Integrable ϕ μG)
    (hϕ_supp : ∃ S : ℕ → Set G, (∀ n, IsCompact (S n)) ∧ ∀ g, ϕ g ≠ 0 → g ∈ ⋃ n, S n) :
    (∀ᵐ q : G ⧸ k ∂μQ, ∀ x : G, (x : G ⧸ k) = q → Integrable (fun h : k ↦ ϕ (h.1 * x)) μk) ∧
      Integrable (quotientAverage μk ϕ) μQ ∧
      ∫ q : G ⧸ k, quotientAverage μk ϕ q ∂μQ = ∫ g : G, ϕ g ∂μG := by
  have _ : IsFiniteMeasureOnCompacts μQ := hW.1.toIsFiniteMeasureOnCompacts
  obtain ⟨S, hS_comp, hS_cov⟩ := hϕ_supp
  obtain ⟨χ, hχ_nn, hχ_le1, hχ_mono, hχ_one⟩ := exists_monotone_cc_cutoff hS_comp
  have hχ_mono' : Monotone (fun n g ↦ χ n g) := monotone_nat_of_le_succ fun n g ↦ hχ_mono n g
  obtain ⟨hbound_meas, hbound_eq⟩ :=
    hW.lintegral_quotientAverageENNReal_of_sigmaCompact hk
      hϕ_cont.norm (fun _ ↦ norm_nonneg _)
      ⟨S, hS_comp, fun g hg ↦ hS_cov g (norm_ne_zero_iff.mp hg)⟩
  let M : (G ⧸ k) → ℝ≥0∞ := quotientAverageENNReal μk fun g ↦ ENNReal.ofReal ‖ϕ g‖
  have hM_lt : ∫⁻ q : G ⧸ k, M q ∂μQ < ∞ := by
    rw [hbound_eq, show (fun g : G ↦ ENNReal.ofReal ‖ϕ g‖) = fun g ↦ ‖ϕ g‖ₑ from
      funext fun g ↦ ofReal_norm (ϕ g)]
    exact hϕ_int.hasFiniteIntegral
  have hM_ae : ∀ᵐ q : G ⧸ k ∂μQ, M q < ∞ := ae_lt_top hbound_meas hM_lt.ne
  have hfiber_ae :
      ∀ᵐ q : G ⧸ k ∂μQ, ∀ x : G, (x : G ⧸ k) = q → Integrable (fun h : k ↦ ϕ (h.1 * x)) μk := by
    filter_upwards [hM_ae] with q hq x hxq
    refine ⟨(hϕ_cont.comp (continuous_subtype_val.mul continuous_const)).aestronglyMeasurable, ?_⟩
    rwa [HasFiniteIntegral, show (∫⁻ h : k, ‖ϕ (h.1 * x)‖ₑ ∂μk) = M q from by
      rw [← hxq]; exact lintegral_congr fun h ↦ (ofReal_norm _).symm]
  let ϕn : ℕ → C_c(G, ℂ) := fun n ↦
    ⟨⟨fun g ↦ (χ n g : ℂ) * ϕ g, (Complex.continuous_ofReal.comp (χ n).continuous).mul hϕ_cont⟩,
      HasCompactSupport.of_support_subset_isCompact (χ n).hasCompactSupport.isCompact fun g hg ↦
        subset_tsupport (χ n) fun h0 ↦ hg (by simp [h0])⟩
  have hϕn_le (n : ℕ) (g : G) : ‖ϕn n g‖ ≤ ‖ϕ g‖ := by
    change ‖(χ n g : ℂ) * ϕ g‖ ≤ ‖ϕ g‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_nn n g)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ_le1 n g)
  have hϕn_tend (g : G) : Tendsto (fun n ↦ ϕn n g) atTop (nhds (ϕ g)) := by
    by_cases hfg : ϕ g = 0
    · rw [show (fun n ↦ ϕn n g) = fun _ ↦ (0 : ℂ) from funext fun n ↦ by
        change (χ n g : ℂ) * ϕ g = 0; rw [hfg, mul_zero], hfg]
      exact tendsto_const_nhds
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hS_cov g hfg)
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn ↦ ?_
      change (χ n g : ℂ) * ϕ g = ϕ g
      rw [le_antisymm (hχ_le1 n g) (hχ_one m g hm ▸ hχ_mono' hn g), Complex.ofReal_one, one_mul]
  have havg_tend_ae : ∀ᵐ q : G ⧸ k ∂μQ,
      Tendsto (fun n ↦ quotientAverageCc hk μk (ϕn n) q) atTop (nhds (quotientAverage μk ϕ q)) := by
    filter_upwards [hfiber_ae] with q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact tendsto_integral_of_dominated_convergence (fun h : k ↦ ‖ϕ (h.1 * x)‖)
      (fun n ↦ ((ϕn n).continuous.comp
        (continuous_subtype_val.mul continuous_const)).aestronglyMeasurable)
      (hq x rfl).norm (fun n ↦ Eventually.of_forall fun h ↦ hϕn_le n (h.1 * x))
      (Eventually.of_forall fun h ↦ hϕn_tend (h.1 * x))
  have hbound_int : Integrable (fun q : G ⧸ k ↦ (M q).toReal) μQ :=
    ⟨hbound_meas.ennreal_toReal.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun q ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le) hM_lt⟩
  have havg_n_bound (n : ℕ) :
      ∀ᵐ q : G ⧸ k ∂μQ, ‖quotientAverageCc hk μk (ϕn n) q‖ ≤ (M q).toReal := by
    filter_upwards [hM_ae] with q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← toReal_eNorm (quotientAverageCc hk μk (ϕn n) (x : G ⧸ k))]
    exact ENNReal.toReal_mono hq.ne <| (eNorm_integral_le_lintegral_eNorm _).trans <|
      lintegral_mono fun h ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hϕn_le n _)
  have havg_int : Integrable (quotientAverage μk ϕ) μQ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (quotientAverageCc hk μk (ϕn n)).continuous.aestronglyMeasurable) havg_tend_ae,
      lt_of_le_of_lt (lintegral_mono fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
          (lintegral_congr fun h ↦ (ofReal_norm _).symm)) hM_lt⟩
  have htend_Q := (tendsto_integral_of_dominated_convergence (fun q : G ⧸ k ↦ (M q).toReal)
    (fun n ↦ (quotientAverageCc hk μk (ϕn n)).continuous.aestronglyMeasurable)
    hbound_int havg_n_bound havg_tend_ae).congr fun n ↦ hW.integral_quotientAverage_cc hk (ϕn n)
  have htend_G := tendsto_integral_of_dominated_convergence (fun g : G ↦ ‖ϕ g‖)
    (fun n ↦ (ϕn n).continuous.aestronglyMeasurable) hϕ_int.norm
    (fun n ↦ Eventually.of_forall fun g ↦ hϕn_le n g) (Eventually.of_forall hϕn_tend)
  exact ⟨hfiber_ae, havg_int, tendsto_nhds_unique htend_Q htend_G⟩

end WeilQuotientMeasure

section CompactSubgroupScaling

variable {G : Type*} [CommGroup G]

/-- The image of `k ⊔ k'` in `G ⧸ k'` equals the image of `k` in `G ⧸ k'`. -/
theorem map_sup_quotientMk_eq (k k' : Subgroup G) :
    (k ⊔ k').map (QuotientGroup.mk' k') = k.map (QuotientGroup.mk' k') := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, sup_le_iff]
    refine ⟨Subgroup.le_comap_map _ _, fun x hx ↦ ?_⟩
    change QuotientGroup.mk x ∈ k.map (QuotientGroup.mk' k')
    rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Subgroup.one_mem _
  · exact Subgroup.map_mono le_sup_left

/-- Part (a) of the compact-subgroup averaging lemma: if `f : G → ℂ` is `k'`-invariant, then
`quotientAverage μk f` is invariant under the compact image subgroup
`k'.map (QuotientGroup.mk' k) ≤ G ⧸ k`. -/
theorem quotientAverage_mul_left_of_invariant [MeasurableSpace G] {k k' : Subgroup G}
    (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    {f : G → ℂ} (hf : ∀ u ∈ k', ∀ x : G, f (u * x) = f x)
    {uBar : G ⧸ k} (huBar : uBar ∈ k'.map (QuotientGroup.mk' k)) (q : G ⧸ k) :
    quotientAverage μk f (uBar * q) = quotientAverage μk f q := by
  obtain ⟨u, hu, rfl⟩ := huBar
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change quotientAverage μk f ((u : G ⧸ k) * (x : G ⧸ k)) = quotientAverage μk f (x : G ⧸ k)
  rw [← QuotientGroup.mk_mul, quotientAverage_mk, quotientAverage_mk]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  dsimp only; rw [mul_left_comm, hf u hu (h.1 * x)]

variable [TopologicalSpace G] [IsTopologicalGroup G]

private lemma isClosed_sup_of_isCompact {k k' : Subgroup G}
    (hk : IsClosed (k : Set G)) (hk' : IsCompact (k' : Set G)) :
    IsClosed ((k ⊔ k' : Subgroup G) : Set G) := by
  rw [Subgroup.mul_normal k k']; exact hk.mul_right_of_isCompact hk'

/-- The image of a closed subgroup `k` in `G ⧸ k'` for a compact subgroup `k'` is closed. -/
theorem isClosed_map_quotientMk_of_isCompact {k k' : Subgroup G}
    (hk : IsClosed (k : Set G)) (hk' : IsCompact (k' : Set G)) :
    IsClosed ((k.map (QuotientGroup.mk' k') : Subgroup (G ⧸ k')) : Set (G ⧸ k')) := by
  rw [← (QuotientGroup.isQuotientMap_mk k').isClosed_preimage]
  have hpre : (QuotientGroup.mk : G → G ⧸ k') ⁻¹'
      ((k.map (QuotientGroup.mk' k') : Subgroup (G ⧸ k')) : Set (G ⧸ k')) =
      (k : Set G) * (k' : Set G) := by
    simpa [Subgroup.coe_map] using
      QuotientGroup.preimage_image_mk_eq_mul (N := k') (s := (k : Set G))
  rw [hpre]; exact hk.mul_right_of_isCompact hk'

/-- Canonical topological group isomorphism
`(k ⊔ k') ⧸ k'.subgroupOf (k ⊔ k') ≃ₜ* k.map (QuotientGroup.mk' k')` when `k` is closed and `k'`
is compact. -/
noncomputable def supQuotientContinuousMulEquiv {k k' : Subgroup G}
    (hk : IsClosed (k : Set G)) (hk' : IsCompact (k' : Set G)) :
    ((k ⊔ k' : Subgroup G) ⧸ k'.subgroupOf (k ⊔ k')) ≃ₜ*
      (k.map (QuotientGroup.mk' k')) := by
  let kBar : Subgroup (G ⧸ k') := k.map (QuotientGroup.mk' k')
  let p : (k ⊔ k' : Subgroup G) →* kBar :=
    { toFun := fun x ↦ ⟨(x.1 : G ⧸ k'), by
        change (x.1 : G ⧸ k') ∈ k.map (QuotientGroup.mk' k')
        rw [← map_sup_quotientMk_eq k k']; exact ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (QuotientGroup.mk' k').map_one
      map_mul' := fun x y ↦ Subtype.ext ((QuotientGroup.mk' k').map_mul x.1 y.1) }
  have hp_cont : Continuous p :=
    ((QuotientGroup.continuous_mk (N := k')).comp continuous_subtype_val).subtype_mk _
  have hp_surj : Function.Surjective p := fun ⟨_, x, hx, hy⟩ ↦
    ⟨⟨x, Subgroup.mem_sup_left hx⟩, Subtype.ext hy⟩
  have hp_closed : IsClosedMap p := fun F hF ↦ by
    have himg_G : IsClosed ((QuotientGroup.mk : G → G ⧸ k') ''
        ((Subtype.val : (k ⊔ k' : Subgroup G) → G) '' F)) :=
      QuotientGroup.isClosedMap_coe hk' _
        ((isClosed_sup_of_isCompact hk hk').isClosedEmbedding_subtypeVal.isClosedMap F hF)
    have heq : p '' F = (Subtype.val : kBar → G ⧸ k') ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ k') '' ((Subtype.val : (k ⊔ k' : Subgroup G) → G) '' F)) := by
      ext ⟨y, hy⟩
      exact ⟨fun ⟨x, hxF, hxy⟩ ↦ ⟨x.1, ⟨x, hxF, rfl⟩, congrArg Subtype.val hxy⟩,
        fun ⟨_, ⟨x, hxF, rfl⟩, hgy⟩ ↦ ⟨x, hxF, Subtype.ext hgy⟩⟩
    rw [heq]; exact himg_G.preimage continuous_subtype_val
  have hp_ker : p.ker = k'.subgroupOf (k ⊔ k') := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff x.1
  let eAlg : ((k ⊔ k' : Subgroup G) ⧸ k'.subgroupOf (k ⊔ k')) ≃* kBar :=
    (QuotientGroup.quotientMulEquivOfEq hp_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective p hp_surj)
  have he_closed : IsClosedMap eAlg := fun F hF ↦ by
    have hpre : IsClosed ((QuotientGroup.mk : (k ⊔ k' : Subgroup G) → _) ⁻¹' F) :=
      hF.preimage QuotientGroup.continuous_mk
    have heq : eAlg '' F = p '' ((QuotientGroup.mk : (k ⊔ k' : Subgroup G) → _) ⁻¹' F) := by
      ext y
      constructor
      · rintro ⟨q, hqF, hqy⟩; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨x, hqF, hqy⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨(x : (k ⊔ k' : Subgroup G) ⧸ k'.subgroupOf (k ⊔ k')), hx, hxy⟩
    rw [heq]; exact hp_closed _ hpre
  exact
    { toMulEquiv := eAlg
      continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hp_cont
      continuous_invFun := by
        rw [continuous_iff_isClosed]; intro s hs
        have hpre : eAlg.invFun ⁻¹' s = eAlg '' s := by
          ext y
          exact ⟨fun h ↦ ⟨eAlg.symm y, h, eAlg.apply_symm_apply y⟩,
            fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩
        rw [hpre]; exact he_closed s hs }

private lemma map_quotientMk_isHaar_and_regular [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {k k' : Subgroup G} (hk : IsClosed (k : Set G)) (hk' : IsCompact (k' : Set G))
    [MeasurableSpace (G ⧸ k')] [BorelSpace (G ⧸ k')]
    (μk : Measure k) [μk.IsHaarMeasure] [μk.Regular] :
    let kBar : Subgroup (G ⧸ k') := k.map (QuotientGroup.mk' k')
    let π : k →* kBar :=
      { toFun := fun h ↦ ⟨(h.1 : G ⧸ k'), ⟨h.1, h.2, rfl⟩⟩
        map_one' := Subtype.ext (QuotientGroup.mk' k').map_one
        map_mul' := fun a b ↦ Subtype.ext ((QuotientGroup.mk' k').map_mul a.1 b.1) }
    (Measure.map π μk).IsHaarMeasure ∧ (Measure.map π μk).Regular := by
  intro kBar π
  have _ : IsClosed (k' : Set G) := hk'.isClosed
  have _ : IsClosed (kBar : Set (G ⧸ k')) := isClosed_map_quotientMk_of_isCompact hk hk'
  have hπ_cont : Continuous π :=
    ((QuotientGroup.continuous_mk (N := k')).comp continuous_subtype_val).subtype_mk _
  have hπ_meas : Measurable π := hπ_cont.measurable
  have hπ_surj : Function.Surjective π := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  have hπ_closed : IsClosedMap π := fun F hF ↦ by
    have himg_G : IsClosed ((QuotientGroup.mk : G → G ⧸ k') '' ((Subtype.val : k → G) '' F)) :=
      QuotientGroup.isClosedMap_coe hk' _ (hk.isClosedEmbedding_subtypeVal.isClosedMap F hF)
    have heq : π '' F = (Subtype.val : kBar → G ⧸ k') ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ k') '' ((Subtype.val : k → G) '' F)) := by
      ext ⟨y, hy⟩
      exact ⟨fun ⟨h, hhF, hhy⟩ ↦ ⟨h.1, ⟨h, hhF, rfl⟩, congrArg Subtype.val hhy⟩,
        fun ⟨_, ⟨h, hhF, rfl⟩, hgy⟩ ↦ ⟨h, hhF, Subtype.ext hgy⟩⟩
    rw [heq]; exact himg_G.preimage continuous_subtype_val
  have hπ_proper (K : Set kBar) (hK : IsCompact K) : IsCompact (π ⁻¹' K) := by
    have hK_Q : IsCompact ((Subtype.val : kBar → G ⧸ k') '' K) := hK.image continuous_subtype_val
    obtain ⟨D, hD_comp, hD_cov⟩ := exists_isCompact_subset_image_of_isOpenQuotientMap
      (QuotientGroup.isOpenQuotientMap_mk (N := k')) hK_Q
    have hpre_G_comp : IsCompact ((QuotientGroup.mk : G → G ⧸ k') ⁻¹'
        ((Subtype.val : kBar → G ⧸ k') '' K)) :=
      (hD_comp.mul hk').of_isClosed_subset (hK_Q.isClosed.preimage QuotientGroup.continuous_mk)
        fun x hx ↦ let ⟨d, hdD, hdx⟩ := hD_cov hx
          ⟨d, hdD, d⁻¹ * x, QuotientGroup.eq.mp hdx, by group⟩
    have heq : π ⁻¹' K = (Subtype.val : k → G) ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ k') ⁻¹' ((Subtype.val : kBar → G ⧸ k') '' K)) := by
      ext h; simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun hh ↦ ⟨π h, hh, rfl⟩, fun ⟨y, hyK, hyval⟩ ↦ ?_⟩
      exact (Subtype.ext hyval.symm : π h = y) ▸ hyK
    rw [heq]; exact hk.isClosedEmbedding_subtypeVal.isCompact_preimage hpre_G_comp
  let ν : Measure kBar := Measure.map π μk
  have hν_inv : ν.IsMulLeftInvariant := ⟨fun y ↦ by
    obtain ⟨h₀, rfl⟩ := hπ_surj y
    rw [Measure.map_map (continuous_const_mul (π h₀)).measurable hπ_meas,
      show ((π h₀ * ·) ∘ π) = π ∘ (h₀ * ·) from funext fun h ↦ (map_mul π h₀ h).symm,
      ← Measure.map_map hπ_meas (continuous_const_mul h₀).measurable, map_mul_left_eq_self]⟩
  have hν_fin : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [Measure.map_apply hπ_meas hK.measurableSet]; exact (hπ_proper K hK).measure_lt_top⟩
  have hν_openPos : ν.IsOpenPosMeasure := ⟨fun U hU ⟨y, hy⟩ ↦ by
    obtain ⟨h, rfl⟩ := hπ_surj y
    rw [Measure.map_apply hπ_meas hU.measurableSet]
    exact (hU.preimage hπ_cont).measure_ne_zero μk ⟨h, hy⟩⟩
  have hν_outer : ν.OuterRegular := ⟨fun A hA r hr ↦ by
    rw [Measure.map_apply hπ_meas hA] at hr
    obtain ⟨U, hAU, hUo, hUr⟩ := Measure.OuterRegular.outerRegular (hπ_meas hA) r hr
    let V : Set kBar := (π '' Uᶜ)ᶜ
    have hVo : IsOpen V := (hπ_closed Uᶜ hUo.isClosed_compl).isOpen_compl
    refine ⟨V, fun y hyA ⟨x, hxUc, hxy⟩ ↦ hxUc (hAU (by rwa [Set.mem_preimage, hxy])), hVo, ?_⟩
    rw [Measure.map_apply hπ_meas hVo.measurableSet]
    exact lt_of_le_of_lt (measure_mono fun x hxV ↦ by by_contra hxU; exact hxV ⟨x, hxU, rfl⟩) hUr⟩
  have hν_inner : Measure.InnerRegularWRT ν IsCompact IsOpen := fun U hU r hr ↦ by
    rw [Measure.map_apply hπ_meas hU.measurableSet] at hr
    obtain ⟨K, hKU, hKc, hKr⟩ := Measure.Regular.innerRegular (μ := μk) (hU.preimage hπ_cont) r hr
    refine ⟨π '' K, Set.image_subset_iff.mpr hKU, hKc.image hπ_cont, ?_⟩
    rw [Measure.map_apply hπ_meas (hKc.image hπ_cont).measurableSet]
    exact lt_of_lt_of_le hKr (measure_mono (Set.subset_preimage_image π K))
  exact ⟨{}, ⟨hν_inner⟩⟩

/-- Part (b) of the compact-subgroup averaging scaling lemma: for a closed subgroup `k`, a
compact subgroup `k'`, a regular Haar measure `μk` on `k`, and a regular Haar measure `μ_kBar` on
the closed subgroup `kBar := k.map (QuotientGroup.mk' k') ≤ G ⧸ k'`, there exists a strictly
positive constant `c > 0` (independent of `f` and `x`) such that for every `k'`-invariant function
`f : G → ℂ` with descent `fBar : G ⧸ k' → ℂ` and every `x : G` for which the fiber integrand on
`kBar` is `AEStronglyMeasurable`,
`fiberAverage μk f x = c • fiberAverage μ_kBar fBar (x : G ⧸ k')`. -/
theorem exists_pos_fiberAverage_eq_smul_quotient [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {k k' : Subgroup G} (hk : IsClosed (k : Set G)) (hk' : IsCompact (k' : Set G))
    [MeasurableSpace (G ⧸ k')] [BorelSpace (G ⧸ k')]
    (μk : Measure k) [μk.IsHaarMeasure] [μk.Regular]
    (μ_kBar : Measure (k.map (QuotientGroup.mk' k')))
    [μ_kBar.IsHaarMeasure] [μ_kBar.Regular] :
    ∃ c : ℝ, 0 < c ∧
      ∀ (f : G → ℂ) (fBar : G ⧸ k' → ℂ),
        (∀ y : G, fBar (y : G ⧸ k') = f y) →
        ∀ x : G,
          AEStronglyMeasurable
            (fun q : k.map (QuotientGroup.mk' k') ↦ fBar (q.1 * (x : G ⧸ k'))) μ_kBar →
          fiberAverage μk f x = c • fiberAverage μ_kBar fBar (x : G ⧸ k') := by
  let kBar : Subgroup (G ⧸ k') := k.map (QuotientGroup.mk' k')
  have _ : IsClosed (k' : Set G) := hk'.isClosed
  have hkBar_closed : IsClosed (kBar : Set (G ⧸ k')) :=
    isClosed_map_quotientMk_of_isCompact hk hk'
  have _ : LocallyCompactSpace kBar :=
    hkBar_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let π : k →* kBar :=
    { toFun := fun h ↦ ⟨(h.1 : G ⧸ k'), ⟨h.1, h.2, rfl⟩⟩
      map_one' := Subtype.ext (QuotientGroup.mk' k').map_one
      map_mul' := fun a b ↦ Subtype.ext ((QuotientGroup.mk' k').map_mul a.1 b.1) }
  have hπ_cont : Continuous π :=
    ((QuotientGroup.continuous_mk (N := k')).comp continuous_subtype_val).subtype_mk _
  obtain ⟨hν_haar, hν_reg⟩ := map_quotientMk_isHaar_and_regular hk hk' μk
  have _ : (Measure.map π μk).IsHaarMeasure := hν_haar
  have _ : (Measure.map π μk).Regular := hν_reg
  let c : ℝ≥0 := Measure.haarScalarFactor (Measure.map π μk) μ_kBar
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure (Measure.map π μk) μ_kBar
  have hmap_eq : Measure.map π μk = (c : ℝ≥0∞) • μ_kBar :=
    Measure.isMulLeftInvariant_eq_smul_of_regular (Measure.map π μk) μ_kBar
  refine ⟨(c : ℝ), NNReal.coe_pos.mpr hc_pos, fun f fBar hfBar x hmeas ↦ ?_⟩
  have hfun : (fun h : k ↦ f (h.1 * x)) = fun h : k ↦ fBar ((π h).1 * (x : G ⧸ k')) :=
    funext fun h ↦ by
      change f (h.1 * x) = fBar ((h.1 : G ⧸ k') * (x : G ⧸ k'))
      rw [← QuotientGroup.mk_mul, hfBar (h.1 * x)]
  have hmeas' : AEStronglyMeasurable (fun q : kBar ↦ fBar (q.1 * (x : G ⧸ k')))
      (Measure.map π μk) := by
    rw [hmap_eq]
    exact hmeas.mono_ac (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by simp [hs])
  calc fiberAverage μk f x
      = ∫ h : k, fBar ((π h).1 * (x : G ⧸ k')) ∂μk := by rw [fiberAverage_apply, hfun]
    _ = ∫ q : kBar, fBar (q.1 * (x : G ⧸ k')) ∂(Measure.map π μk) :=
          (MeasureTheory.integral_map hπ_cont.measurable.aemeasurable hmeas').symm
    _ = ∫ q : kBar, fBar (q.1 * (x : G ⧸ k')) ∂((c : ℝ≥0∞) • μ_kBar) := by rw [hmap_eq]
    _ = (c : ℝ) • fiberAverage μ_kBar fBar (x : G ⧸ k') := by
          rw [integral_smul_measure, ENNReal.coe_toReal, fiberAverage_apply]

/-- Compact-subgroup averaging scaling lemma stated directly in terms of the quotient group
`(k ⊔ k') ⧸ k'.subgroupOf (k ⊔ k')` equipped with any regular Haar measure `μ_quot`. -/
theorem exists_pos_fiberAverage_eq_smul_supQuotient [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {k k' : Subgroup G} (hk : IsClosed (k : Set G)) (hk' : IsCompact (k' : Set G))
    [MeasurableSpace (G ⧸ k')] [BorelSpace (G ⧸ k')]
    [MeasurableSpace (↥(k ⊔ k') ⧸ k'.subgroupOf (k ⊔ k'))]
    [BorelSpace (↥(k ⊔ k') ⧸ k'.subgroupOf (k ⊔ k'))]
    (μk : Measure k) [μk.IsHaarMeasure] [μk.Regular]
    (μ_quot : Measure (↥(k ⊔ k') ⧸ k'.subgroupOf (k ⊔ k')))
    [μ_quot.IsHaarMeasure] [μ_quot.Regular] :
    ∃ c : ℝ, 0 < c ∧
      ∀ (f : G → ℂ) (fBar : G ⧸ k' → ℂ),
        (∀ y : G, fBar (y : G ⧸ k') = f y) →
        ∀ x : G,
          AEStronglyMeasurable
            (fun q : ↥(k ⊔ k') ⧸ k'.subgroupOf (k ⊔ k') ↦
              fBar ((supQuotientContinuousMulEquiv hk hk' q).1 * (x : G ⧸ k'))) μ_quot →
          fiberAverage μk f x =
            c • ∫ q : ↥(k ⊔ k') ⧸ k'.subgroupOf (k ⊔ k'),
              fBar ((supQuotientContinuousMulEquiv hk hk' q).1 * (x : G ⧸ k')) ∂μ_quot := by
  let e := supQuotientContinuousMulEquiv hk hk'
  let μ_kBar : Measure (k.map (QuotientGroup.mk' k')) := Measure.map e μ_quot
  have _ : μ_kBar.Regular := Measure.Regular.map (μ := μ_quot) e.toHomeomorph
  have _ : μ_kBar.IsHaarMeasure := e.isHaarMeasure_map μ_quot
  obtain ⟨c, hc_pos, hscale⟩ := exists_pos_fiberAverage_eq_smul_quotient hk hk' μk μ_kBar
  refine ⟨c, hc_pos, fun f fBar hfBar x hmeas ↦ ?_⟩
  have hmeas_kBar :
      AEStronglyMeasurable
        (fun q : k.map (QuotientGroup.mk' k') ↦ fBar (q.1 * (x : G ⧸ k'))) μ_kBar :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.aestronglyMeasurable_map_iff.mpr hmeas
  rw [hscale f fBar hfBar x hmeas_kBar, fiberAverage_apply]
  congr 1
  exact integral_map_equiv e.toHomeomorph.toMeasurableEquiv
    (fun q : k.map (QuotientGroup.mk' k') ↦ fBar (q.1 * (x : G ⧸ k')))

end CompactSubgroupScaling

/-! ### 3. Pontryagin Annihilator Duality and Fourier–Weil Identity -/

section PontryaginAnnihilator

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The dual annihilator `k^⊥ ≤ PontryaginDual G` of any subgroup `k ≤ G` is closed in the
compact-open topology. -/
theorem isClosed_dualAnnihilator (k : Subgroup G) :
    IsClosed (PontryaginDual.dualAnnihilator k : Set (PontryaginDual G)) := by
  have heq : (PontryaginDual.dualAnnihilator k : Set (PontryaginDual G)) =
      ⋂ x ∈ k, (fun χ : PontryaginDual G ↦ χ x) ⁻¹' {1} := by
    ext χ; simp [PontryaginDual.mem_dualAnnihilator_iff]
  rw [heq]
  have heval (x : G) : Continuous fun χ : PontryaginDual G ↦ χ x :=
    (ContinuousMonoidHom.instContinuousEvalConst G Circle).continuous_eval_const x
  exact isClosed_biInter fun x _ ↦ isClosed_singleton.preimage (heval x)

/-- Continuity of the descent map `PontryaginDual.dualAnnihilator k → PontryaginDual (G ⧸ k)`
in the compact-open topology for a locally compact abelian group `G`. -/
theorem continuous_dualAnnihilator_descend [IsTopologicalGroup G] [LocallyCompactSpace G]
    (k : Subgroup G) :
    Continuous (fun χ : PontryaginDual.dualAnnihilator k ↦
      ({ toMonoidHom := QuotientGroup.lift k (χ.1 : G →* Circle) fun x hx ↦
           (PontryaginDual.mem_dualAnnihilator_iff.mp χ.2) x hx
         continuous_toFun := (QuotientGroup.isQuotientMap_mk k).continuous_iff.mpr
           (ContinuousMapClass.map_continuous χ.1) } : PontryaginDual (G ⧸ k))) := by
  let invF : PontryaginDual.dualAnnihilator k → ((G ⧸ k) →ₜ* Circle) := fun χ ↦
    { toMonoidHom := QuotientGroup.lift k (χ.1 : G →* Circle) fun x hx ↦
        (PontryaginDual.mem_dualAnnihilator_iff.mp χ.2) x hx
      continuous_toFun := (QuotientGroup.isQuotientMap_mk k).continuous_iff.mpr
        (ContinuousMapClass.map_continuous χ.1) }
  change Continuous invF
  rw [(ContinuousMonoidHom.isInducing_toContinuousMap (G ⧸ k) Circle).continuous_iff,
    ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  rw [isOpen_iff_mem_nhds]; intro χ₀ hχ₀
  let q : G → G ⧸ k := QuotientGroup.mk
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have hU₀_open : IsOpen (q ⁻¹' ((invF χ₀) ⁻¹' U)) :=
    (hU.preimage (ContinuousMapClass.map_continuous (invF χ₀))).preimage hq.continuous
  have hcov (y : G ⧸ k) (hy : y ∈ K) :
      ∃ C : Set G, IsCompact C ∧ C ⊆ q ⁻¹' ((invF χ₀) ⁻¹' U) ∧ y ∈ q '' interior C := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨C, hCc, hxC, hCU⟩ := exists_compact_subset hU₀_open (hχ₀ hy)
    exact ⟨C, hCc, hCU, ⟨x, hxC, rfl⟩⟩
  choose C hCc hCU hCi using fun y : K ↦ hcov y.1 y.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y : K ↦ q '' interior (C y))
    (fun y ↦ hq.isOpenMap _ isOpen_interior)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hCi ⟨y, hy⟩⟩)
  let D : Set G := ⋃ y ∈ s, C y
  have hD_comp : IsCompact D := s.isCompact_biUnion fun y _ ↦ hCc y
  have hK_sub : K ⊆ q '' D := fun y hy ↦ by
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs hy)
    obtain ⟨hzs, x, hxint, rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨x, Set.mem_biUnion hzs (interior_subset hxint), rfl⟩
  let W : Set (PontryaginDual.dualAnnihilator k) := {χ | Set.MapsTo χ.1 D U}
  have hW_open : IsOpen W :=
    (isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hD_comp hU)).preimage
      continuous_subtype_val
  have hχ₀_W : χ₀ ∈ W := fun x hxD ↦
    let ⟨z, _, hxz⟩ := Set.mem_iUnion₂.mp hxD; hCU z hxz
  exact Filter.mem_of_superset (hW_open.mem_nhds hχ₀_W) fun χ hχW y hyK ↦
    let ⟨x, hxD, hxy⟩ := hK_sub hyK; hxy ▸ hχW hxD

/-- Canonical topological group isomorphism identifying the Pontryagin dual of `G ⧸ k` with the
dual annihilator `PontryaginDual.dualAnnihilator k ≤ PontryaginDual G`. -/
@[expose] noncomputable def quotientDualContinuousMulEquiv [IsTopologicalGroup G]
    [LocallyCompactSpace G] (k : Subgroup G) :
    PontryaginDual (G ⧸ k) ≃ₜ* PontryaginDual.dualAnnihilator k :=
  { toMulEquiv :=
      { toFun := fun ψ ↦
          ⟨PontryaginDual.map ⟨QuotientGroup.mk' k, QuotientGroup.continuous_mk⟩ ψ,
            PontryaginDual.mem_dualAnnihilator_iff.mpr fun x hx ↦
              show ψ (x : G ⧸ k) = 1 from ((QuotientGroup.eq_one_iff x).mpr hx).symm ▸ map_one ψ⟩
        invFun := fun χ ↦
          { toMonoidHom := QuotientGroup.lift k (χ.1 : G →* Circle) fun x hx ↦
              (PontryaginDual.mem_dualAnnihilator_iff.mp χ.2) x hx
            continuous_toFun := (QuotientGroup.isQuotientMap_mk k).continuous_iff.mpr
              (ContinuousMapClass.map_continuous χ.1) }
        left_inv := fun ψ ↦ by ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl
        right_inv := fun χ ↦ by ext x; rfl
        map_mul' := fun _ _ ↦ by ext x; rfl }
    continuous_toFun := Continuous.subtype_mk
      (ContinuousMapClass.map_continuous
        (PontryaginDual.map ⟨QuotientGroup.mk' k, QuotientGroup.continuous_mk⟩)) _
    continuous_invFun := continuous_dualAnnihilator_descend k }

@[simp, grind =]
theorem quotientDualContinuousMulEquiv_apply_apply [IsTopologicalGroup G] [LocallyCompactSpace G]
    (k : Subgroup G) (ψ : PontryaginDual (G ⧸ k)) (x : G) :
    (quotientDualContinuousMulEquiv k ψ).1 x = ψ (x : G ⧸ k) :=
  rfl

@[simp, grind =]
theorem quotientDualContinuousMulEquiv_symm_apply_mk [IsTopologicalGroup G] [LocallyCompactSpace G]
    (k : Subgroup G) (χ : PontryaginDual.dualAnnihilator k) (x : G) :
    (quotientDualContinuousMulEquiv k).symm χ (x : G ⧸ k) = χ.1 x :=
  rfl

/-- Fourier transform on a locally compact abelian group `G` using conjugate characters:
`ϕ ↦ (χ ↦ ∫ g, ϕ g * star (χ g : ℂ) ∂μG)`. -/
@[expose] noncomputable def pontryaginFourier [MeasurableSpace G] (μG : Measure G)
    (ϕ : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ g : G, ϕ g * star (χ g : ℂ) ∂μG

@[simp, grind =]
theorem pontryaginFourier_apply [MeasurableSpace G] (μG : Measure G)
    (ϕ : G → ℂ) (χ : PontryaginDual G) :
    pontryaginFourier μG ϕ χ = ∫ g : G, ϕ g * star (χ g : ℂ) ∂μG :=
  rfl

/-- Fourier transform on a locally compact abelian group `G` using un-conjugated characters:
`ϕ ↦ (χ ↦ ∫ g, ϕ g * (χ g : ℂ) ∂μG)`. -/
@[expose] noncomputable def pontryaginFourierPos [MeasurableSpace G] (μG : Measure G)
    (ϕ : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ g : G, ϕ g * (χ g : ℂ) ∂μG

@[simp, grind =]
theorem pontryaginFourierPos_apply [MeasurableSpace G] (μG : Measure G)
    (ϕ : G → ℂ) (χ : PontryaginDual G) :
    pontryaginFourierPos μG ϕ χ = ∫ g : G, ϕ g * (χ g : ℂ) ∂μG :=
  rfl

/-- Relation between `pontryaginFourier` and `pontryaginFourierPos` via character inversion. -/
theorem pontryaginFourier_eq_pos_inv [MeasurableSpace G] (μG : Measure G)
    (ϕ : G → ℂ) (χ : PontryaginDual G) :
    pontryaginFourier μG ϕ χ = pontryaginFourierPos μG ϕ χ⁻¹ := by
  simp only [pontryaginFourier_apply, pontryaginFourierPos_apply]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only; congr 1; exact (Circle.coe_inv_eq_conj (χ g)).symm

/-- Pointwise factoring of a `k`-annihilator character out of `quotientAverage`. -/
theorem quotientAverage_mul_dualAnnihilator [MeasurableSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {k : Subgroup G} (μk : Measure k)
    [MeasurableMul k] [μk.IsMulLeftInvariant]
    (ϕ : G → ℂ) (ψ : PontryaginDual (G ⧸ k)) (q : G ⧸ k) :
    quotientAverage μk (fun g ↦ ϕ g * ((quotientDualContinuousMulEquiv k ψ).1 g : ℂ)) q =
      quotientAverage μk ϕ q * (ψ q : ℂ) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [quotientAverage_mk, quotientAverage_mk]
  have hconst :
      (fun h : k ↦ ϕ (h.1 * x) * ((quotientDualContinuousMulEquiv k ψ).1 (h.1 * x) : ℂ)) =
        fun h : k ↦ ϕ (h.1 * x) * (ψ (x : G ⧸ k) : ℂ) :=
    funext fun h ↦ by
      congr 2
      rw [quotientDualContinuousMulEquiv_apply_apply, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff h.1).mpr h.2, one_mul]
  rw [hconst, integral_mul_const]

/-- Pointwise factoring of a conjugate `k`-annihilator character out of `quotientAverage`. -/
theorem quotientAverage_mul_star_dualAnnihilator [MeasurableSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {k : Subgroup G} (μk : Measure k)
    [MeasurableMul k] [μk.IsMulLeftInvariant]
    (ϕ : G → ℂ) (ψ : PontryaginDual (G ⧸ k)) (q : G ⧸ k) :
    quotientAverage μk (fun g ↦ ϕ g * star ((quotientDualContinuousMulEquiv k ψ).1 g : ℂ)) q =
      quotientAverage μk ϕ q * star (ψ q : ℂ) := by
  have h1 : (fun g ↦ ϕ g * star ((quotientDualContinuousMulEquiv k ψ).1 g : ℂ)) =
      fun g ↦ ϕ g * ((quotientDualContinuousMulEquiv k ψ⁻¹).1 g : ℂ) :=
    funext fun g ↦ by
      congr 1; rw [map_inv, Subgroup.coe_inv]; exact (Circle.coe_inv_eq_conj _).symm
  rw [h1, quotientAverage_mul_dualAnnihilator]
  congr 1
  exact Circle.coe_inv_eq_conj (ψ q)

/-- Fourier–Weil identity (positive character convention) assuming the Weil identity holds for
`g ↦ ϕ g * ((quotientDualContinuousMulEquiv k ψ).1 g : ℂ)`. -/
theorem pontryaginFourierPos_quotientAverage_of_weil [MeasurableSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {k : Subgroup G} [MeasurableSpace (G ⧸ k)]
    (μG : Measure G) (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    (μQ : Measure (G ⧸ k)) (ϕ : G → ℂ) (ψ : PontryaginDual (G ⧸ k))
    (hweil : ∫ q : G ⧸ k,
        quotientAverage μk
          (fun g ↦ ϕ g * ((quotientDualContinuousMulEquiv k ψ).1 g : ℂ)) q ∂μQ =
      ∫ g : G, ϕ g * ((quotientDualContinuousMulEquiv k ψ).1 g : ℂ) ∂μG) :
    pontryaginFourierPos μQ (quotientAverage μk ϕ) ψ =
      pontryaginFourierPos μG ϕ (quotientDualContinuousMulEquiv k ψ).1 := by
  rw [pontryaginFourierPos_apply, pontryaginFourierPos_apply, ← hweil]
  exact integral_congr_ae (Eventually.of_forall fun q ↦
    (quotientAverage_mul_dualAnnihilator μk ϕ ψ q).symm)

/-- Fourier–Weil identity (conjugate character convention) assuming the Weil identity holds for
`g ↦ ϕ g * star ((quotientDualContinuousMulEquiv k ψ).1 g : ℂ)`. -/
theorem pontryaginFourier_quotientAverage_of_weil [MeasurableSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {k : Subgroup G} [MeasurableSpace (G ⧸ k)]
    (μG : Measure G) (μk : Measure k) [MeasurableMul k] [μk.IsMulLeftInvariant]
    (μQ : Measure (G ⧸ k)) (ϕ : G → ℂ) (ψ : PontryaginDual (G ⧸ k))
    (hweil : ∫ q : G ⧸ k,
        quotientAverage μk
          (fun g ↦ ϕ g * star ((quotientDualContinuousMulEquiv k ψ).1 g : ℂ)) q ∂μQ =
      ∫ g : G, ϕ g * star ((quotientDualContinuousMulEquiv k ψ).1 g : ℂ) ∂μG) :
    pontryaginFourier μQ (quotientAverage μk ϕ) ψ =
      pontryaginFourier μG ϕ (quotientDualContinuousMulEquiv k ψ).1 := by
  rw [pontryaginFourier_apply, pontryaginFourier_apply, ← hweil]
  exact integral_congr_ae (Eventually.of_forall fun q ↦
    (quotientAverage_mul_star_dualAnnihilator μk ϕ ψ q).symm)

/-- **Fourier–Weil Identity** (positive character convention): for any Weil quotient measure
`μQ` on `G ⧸ k`, any continuous `μG`-integrable `ϕ : G → ℂ` with σ-compact support, and any
`ψ : PontryaginDual (G ⧸ k)`, the positive Fourier transform of `quotientAverage μk ϕ` at `ψ`
equals the positive Fourier transform of `ϕ` at `(quotientDualContinuousMulEquiv k ψ).1`. -/
theorem IsWeilQuotientMeasure.pontryaginFourierPos_quotientAverage
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {k : Subgroup G} (hk : IsClosed (k : Set G)) [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μk : Measure k} [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    {μQ : Measure (G ⧸ k)} (hW : IsWeilQuotientMeasure μG μk μQ)
    {ϕ : G → ℂ} (hϕ_cont : Continuous ϕ) (hϕ_int : Integrable ϕ μG)
    (hϕ_supp : ∃ S : ℕ → Set G, (∀ n, IsCompact (S n)) ∧ ∀ g, ϕ g ≠ 0 → g ∈ ⋃ n, S n)
    (ψ : PontryaginDual (G ⧸ k)) :
    pontryaginFourierPos μQ (quotientAverage μk ϕ) ψ =
      pontryaginFourierPos μG ϕ (quotientDualContinuousMulEquiv k ψ).1 := by
  let χ : PontryaginDual G := (quotientDualContinuousMulEquiv k ψ).1
  have hprod_cont : Continuous fun g : G ↦ ϕ g * (χ g : ℂ) :=
    hϕ_cont.mul (continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ))
  have hprod_int : Integrable (fun g : G ↦ ϕ g * (χ g : ℂ)) μG :=
    hϕ_int.norm.mono' hprod_cont.aestronglyMeasurable (Eventually.of_forall fun g ↦ by
      rw [norm_mul, Circle.norm_coe, mul_one])
  obtain ⟨S, hS_comp, hS_cov⟩ := hϕ_supp
  have hweil := (hW.integral_quotientAverage_of_sigmaCompact hk
    hprod_cont hprod_int ⟨S, hS_comp, fun g hg ↦ hS_cov g fun h0 ↦ hg (by simp [h0])⟩).2.2
  exact pontryaginFourierPos_quotientAverage_of_weil μG μk μQ ϕ ψ hweil

/-- **Fourier–Weil Identity** (conjugate character convention): for any Weil quotient measure
`μQ` on `G ⧸ k`, any continuous `μG`-integrable `ϕ : G → ℂ` with σ-compact support, and any
`ψ : PontryaginDual (G ⧸ k)`, the Fourier transform of `quotientAverage μk ϕ` at `ψ` equals
the Fourier transform of `ϕ` at `(quotientDualContinuousMulEquiv k ψ).1`. -/
theorem IsWeilQuotientMeasure.pontryaginFourier_quotientAverage
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {k : Subgroup G} (hk : IsClosed (k : Set G)) [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μk : Measure k} [μk.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μk]
    {μQ : Measure (G ⧸ k)} (hW : IsWeilQuotientMeasure μG μk μQ)
    {ϕ : G → ℂ} (hϕ_cont : Continuous ϕ) (hϕ_int : Integrable ϕ μG)
    (hϕ_supp : ∃ S : ℕ → Set G, (∀ n, IsCompact (S n)) ∧ ∀ g, ϕ g ≠ 0 → g ∈ ⋃ n, S n)
    (ψ : PontryaginDual (G ⧸ k)) :
    pontryaginFourier μQ (quotientAverage μk ϕ) ψ =
      pontryaginFourier μG ϕ (quotientDualContinuousMulEquiv k ψ).1 := by
  rw [pontryaginFourier_eq_pos_inv, pontryaginFourier_eq_pos_inv,
    hW.pontryaginFourierPos_quotientAverage hk hϕ_cont hϕ_int hϕ_supp ψ⁻¹,
    map_inv, Subgroup.coe_inv]

end PontryaginAnnihilator

end SchwartzBruhat
