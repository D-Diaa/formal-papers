module

public import PaperLib.Probability.StochasticCalculus.TimeChangedMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Canonical Witness for Time-Changed Lévy Random Measures and Filtration Enlargement

Constructs a concrete, regime-switching time-changed Lévy martingale random measure on
`[0, 1] × ℝ` under standard Lean axioms and establishes strict initial filtration enlargement at
`t = 0`:

1. **Canonical probability space and regime-switching intensities**:
   `ProbabilityTheory.CanonicalTimeChangeSample`, `ProbabilityTheory.uniformUnitProb`,
   `ProbabilityTheory.poissonProcessProb`, `ProbabilityTheory.canonicalTimeChangeProb`,
   `ProbabilityTheory.isProbabilityMeasure_canonicalTimeChangeProb`,
   `ProbabilityTheory.canonicalLamB`, `ProbabilityTheory.canonicalLamH`, and
   `ProbabilityTheory.canonicalJumpMeasure`.
2. **Gaussian white-noise and Poisson point-process random measure components**:
   `ProbabilityTheory.canonicalGaussianWhiteNoise`, `ProbabilityTheory.poissonPointCount`,
   `ProbabilityTheory.compensatedPoissonCount`, and
   `ProbabilityTheory.canonicalTimeChangedMeasure`.
3. **Verification of `IsTimeChangedLevyMeasure` and strict filtration enlargement**:
   `ProbabilityTheory.timeChangeSigmaAlgebra_canonical_eq`,
   `ProbabilityTheory.isTimeChangedLevyMeasure_canonical`,
   `ProbabilityTheory.exists_nonTrivial_timeChangeSigmaAlgebra`, and
   `ProbabilityTheory.rawRandomMeasureFiltration_lt_initiallyEnlarged`.

## Main declarations

* `ProbabilityTheory.CanonicalTimeChangeSample`, `ProbabilityTheory.uniformUnitProb`,
  `ProbabilityTheory.poissonProcessProb`, `ProbabilityTheory.canonicalTimeChangeProb`,
  `ProbabilityTheory.isProbabilityMeasure_canonicalTimeChangeProb`
* `ProbabilityTheory.canonicalLamB`, `ProbabilityTheory.canonicalLamB_apply`,
  `ProbabilityTheory.canonicalLamH`, `ProbabilityTheory.canonicalLamH_apply`,
  `ProbabilityTheory.canonicalJumpMeasure`, `ProbabilityTheory.canonicalJumpMeasure_def`
* `ProbabilityTheory.canonicalGaussianWhiteNoise`, `ProbabilityTheory.poissonPointCount`,
  `ProbabilityTheory.compensatedPoissonCount`, `ProbabilityTheory.compensatedPoissonCount_apply`,
  `ProbabilityTheory.diffSlice`, `ProbabilityTheory.diffSlice_mem`,
  `ProbabilityTheory.jumpSlice`, `ProbabilityTheory.jumpSlice_mem`,
  `ProbabilityTheory.canonicalTimeChangedMeasure`,
  `ProbabilityTheory.canonicalTimeChangedMeasure_of_not_measurableSet`
* `ProbabilityTheory.timeChangeSigmaAlgebra_canonical_eq`,
  `ProbabilityTheory.isTimeChangedLevyMeasure_canonical`,
  `ProbabilityTheory.exists_nonTrivial_timeChangeSigmaAlgebra`,
  `ProbabilityTheory.rawRandomMeasureFiltration_lt_initiallyEnlarged`
-/

public section

noncomputable section

open Complex Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Canonical probability space and regime-switching intensities -/

section CanonicalSpace

/-- Uniform probability measure `Leb|_{(0, 1]}` on the unit time interval. -/
def uniformUnitProb : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

/-- `uniformUnitProb` is a probability measure. -/
instance isProbabilityMeasure_uniformUnitProb : IsProbabilityMeasure uniformUnitProb :=
  ⟨by simp [uniformUnitProb]⟩

/-- Product probability measure for a homogeneous Poisson point process on `(0, 1]` with rate
`r : ℝ≥0`, pairing total count `N ~ Po(r)` with i.i.d. arrival times `(U_j)_{j ∈ ℕ}` under
`uniformUnitProb`. -/
def poissonProcessProb (r : ℝ≥0) : Measure (ℕ × (ℕ → ℝ)) :=
  (poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ ↦ uniformUnitProb))

/-- `poissonProcessProb r` is a probability measure for every rate `r : ℝ≥0`. -/
instance isProbabilityMeasure_poissonProcessProb (r : ℝ≥0) :
    IsProbabilityMeasure (poissonProcessProb r) := by
  unfold poissonProcessProb
  infer_instance

/-- Canonical sample space `Bool × (ℕ → ℝ) × (ℕ × (ℕ → ℝ)) × (ℕ × (ℕ → ℝ))` supporting a fair
regime switch, a countable sequence of standard normal white-noise coordinates, and two
independent homogeneous Poisson point processes on `(0, 1]` of rates `1` and `3`. -/
abbrev CanonicalTimeChangeSample : Type :=
  Bool × (ℕ → ℝ) × (ℕ × (ℕ → ℝ)) × (ℕ × (ℕ → ℝ))

/-- Fair Bernoulli probability measure on `Bool` selecting the regime switch. -/
def fairRegimeProb : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- `fairRegimeProb` is a probability measure. -/
instance isProbabilityMeasure_fairRegimeProb : IsProbabilityMeasure fairRegimeProb := by
  unfold fairRegimeProb
  infer_instance

/-- Product probability measure of i.i.d. standard normal coordinates `(ξ_m)_{m ∈ ℕ}` on
`ℕ → ℝ`. -/
def gaussianSeqProb : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- `gaussianSeqProb` is a probability measure. -/
instance isProbabilityMeasure_gaussianSeqProb : IsProbabilityMeasure gaussianSeqProb := by
  unfold gaussianSeqProb
  infer_instance

/-- Product probability measure on `CanonicalTimeChangeSample` with fair Bernoulli regime switch,
i.i.d. `N(0, 1)` Gaussian white-noise coordinates, and rate-`1` and rate-`3` Poisson point
processes. -/
def canonicalTimeChangeProb : Measure CanonicalTimeChangeSample :=
  fairRegimeProb.prod
    (gaussianSeqProb.prod ((poissonProcessProb 1).prod (poissonProcessProb 3)))

/-- `canonicalTimeChangeProb` is a probability measure. -/
instance isProbabilityMeasure_canonicalTimeChangeProb :
    IsProbabilityMeasure canonicalTimeChangeProb := by
  unfold canonicalTimeChangeProb
  infer_instance

/-- Regime-switching diffusion intensity `λ^B(t, ω) = 1` if `ω.1 = true` and `2` if
`ω.1 = false`. -/
@[expose] def canonicalLamB (_t : ℝ) (ω : CanonicalTimeChangeSample) : ℝ :=
  if ω.1 then 1 else 2

@[simp]
theorem canonicalLamB_apply (t : ℝ) (ω : CanonicalTimeChangeSample) :
    canonicalLamB t ω = if ω.1 then 1 else 2 := rfl

/-- Regime-switching jump intensity `λ^H(t, ω) = 1` if `ω.1 = true` and `3` if
`ω.1 = false`. -/
@[expose] def canonicalLamH (_t : ℝ) (ω : CanonicalTimeChangeSample) : ℝ :=
  if ω.1 then 1 else 3

@[simp]
theorem canonicalLamH_apply (t : ℝ) (ω : CanonicalTimeChangeSample) :
    canonicalLamH t ω = if ω.1 then 1 else 3 := rfl

/-- Unit-jump Lévy measure `ν = δ₁` on `ℝ`. -/
@[expose] def canonicalJumpMeasure : Measure ℝ :=
  Measure.dirac 1

theorem canonicalJumpMeasure_def : canonicalJumpMeasure = Measure.dirac 1 := rfl

/-- `canonicalJumpMeasure` is a finite measure. -/
instance isFiniteMeasure_canonicalJumpMeasure : IsFiniteMeasure canonicalJumpMeasure := by
  rw [canonicalJumpMeasure_def]
  infer_instance

end CanonicalSpace

/-! ### 2. White-noise and Poisson point-process random measure components -/

section Components

private lemma hasLaw_coord_gaussianSeqProb (m : ℕ) :
    HasLaw (fun ξ : ℕ → ℝ ↦ ξ m) (gaussianReal 0 1) gaussianSeqProb where
  aemeasurable := (measurable_pi_apply m).aemeasurable
  map_eq := Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) m

/-- Each coordinate `ξ ↦ ξ m` is square-integrable under `gaussianSeqProb`. -/
theorem memLp_coord_gaussianSeqProb (m : ℕ) :
    MemLp (fun ξ : ℕ → ℝ ↦ ξ m) 2 gaussianSeqProb := by
  have hlaw := hasLaw_coord_gaussianSeqProb m
  have h1 : MemLp id (2 : ℝ≥0∞) (Measure.map (fun ξ : ℕ → ℝ ↦ ξ m) gaussianSeqProb) := by
    rw [hlaw.map_eq]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp h1

/-- The `m`-th standard Gaussian coordinate viewed in `L²(gaussianSeqProb)`. -/
def gaussianCoordLp (m : ℕ) : Lp ℝ 2 gaussianSeqProb :=
  (memLp_coord_gaussianSeqProb m).toLp (fun ξ : ℕ → ℝ ↦ ξ m)

private lemma gaussianCoordLp_coeFn (m : ℕ) :
    (gaussianCoordLp m : (ℕ → ℝ) → ℝ) =ᵐ[gaussianSeqProb] fun ξ ↦ ξ m := by
  unfold gaussianCoordLp
  exact MemLp.coeFn_toLp (memLp_coord_gaussianSeqProb m)

/-- The standard Gaussian coordinate sequence is orthonormal in `L²(gaussianSeqProb)`. -/
theorem orthonormal_gaussianCoordLp : Orthonormal ℝ gaussianCoordLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hint :
      (∫ ξ, inner ℝ (gaussianCoordLp m ξ) (gaussianCoordLp n ξ) ∂gaussianSeqProb) =
        ∫ ξ, ξ m * ξ n ∂gaussianSeqProb := by
    refine integral_congr_ae ?_
    filter_upwards [gaussianCoordLp_coeFn m, gaussianCoordLp_coeFn n] with ξ hξm hξn
    rw [hξm, hξn]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hint]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, ← sq]
    have hlaw := hasLaw_coord_gaussianSeqProb m
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) hlaw.aemeasurable (by fun_prop), hlaw.map_eq]
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hv
    simpa [integral_id_gaussianReal] using hv
  · simp only [hmn, ↓reduceIte]
    have hind : IndepFun (fun ξ : ℕ → ℝ ↦ ξ m) (fun ξ : ℕ → ℝ ↦ ξ n) gaussianSeqProb :=
      (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).indepFun hmn
    have hmul_eq : (∫ ξ, ξ m * ξ n ∂gaussianSeqProb) =
        (∫ ξ, ξ m ∂gaussianSeqProb) * (∫ ξ, ξ n ∂gaussianSeqProb) :=
      ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind
        (measurable_pi_apply m).aestronglyMeasurable (measurable_pi_apply n).aestronglyMeasurable
    rw [hmul_eq]
    have hlawm := hasLaw_coord_gaussianSeqProb m
    have hm0 : ∫ ξ, ξ m ∂gaussianSeqProb = 0 := by
      rw [← integral_map (f := fun x : ℝ ↦ x) hlawm.aemeasurable (by fun_prop),
        hlawm.map_eq, integral_id_gaussianReal]
    simp [hm0]

/-- Isometric linear white-noise map `L²(ℝ) →ₗᵢ[ℝ] L²(gaussianSeqProb)` induced by expanding in
the Hermite Hilbert basis against i.i.d. `N(0, 1)` coordinates. -/
def whiteNoiseFromLp : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 gaussianSeqProb :=
  orthonormal_gaussianCoordLp.orthogonalFamily.linearIsometry.comp
    (TauCeti.hermiteHilbertBasis ℝ).repr.toLinearIsometry

/-- Canonical Gaussian white noise `W(A)` on finite-measure Borel sets `A ⊆ ℝ` (and `0`
otherwise), constructed by expanding `1_A` in the Hermite Hilbert basis of `L²(ℝ)` against
i.i.d. `N(0, 1)` coordinates. -/
def canonicalGaussianWhiteNoise (A : Set ℝ) (ξ : ℕ → ℝ) : ℝ :=
  @dite ℝ (MeasurableSet A ∧ volume A < ⊤) (Classical.propDecidable _)
    (fun hA ↦ (whiteNoiseFromLp (indicatorConstLp 2 hA.1 hA.2.ne (1 : ℝ))) ξ)
    (fun _ ↦ 0)

/-- Empirical point count `#{j < pt.1 | pt.2 j ∈ A}` of a point process configuration
`pt : ℕ × (ℕ → ℝ)` in `A ⊆ ℝ`. -/
def poissonPointCount (A : Set ℝ) (pt : ℕ × (ℕ → ℝ)) : ℝ :=
  ((@Finset.filter ℕ (fun j ↦ pt.2 j ∈ A) (Classical.decPred _) (Finset.range pt.1)).card : ℝ)

/-- Compensated Poisson point count `N(A) - r · Leb(A)` with rate `r : ℝ` (centered under
`poissonProcessProb r` for Borel sets `A ⊆ (0, 1]`). -/
@[expose] def compensatedPoissonCount (r : ℝ) (A : Set ℝ) (pt : ℕ × (ℕ → ℝ)) : ℝ :=
  poissonPointCount A pt - r * volume.real A

@[simp]
theorem compensatedPoissonCount_apply (r : ℝ) (A : Set ℝ) (pt : ℕ × (ℕ → ℝ)) :
    compensatedPoissonCount r A pt = poissonPointCount A pt - r * volume.real A := rfl

/-- Diffusion time slice `{t ∈ (0, 1] | (t, 0) ∈ Δ}`. -/
def diffSlice (Δ : Set (ℝ × ℝ)) : Set ℝ :=
  Ioc 0 1 ∩ {t : ℝ | (t, (0 : ℝ)) ∈ Δ}

@[simp]
theorem diffSlice_mem {Δ : Set (ℝ × ℝ)} {t : ℝ} :
    t ∈ diffSlice Δ ↔ t ∈ Ioc (0 : ℝ) 1 ∧ (t, (0 : ℝ)) ∈ Δ := Iff.rfl

/-- Jump time slice `{t ∈ (0, 1] | (t, 1) ∈ Δ}`. -/
def jumpSlice (Δ : Set (ℝ × ℝ)) : Set ℝ :=
  Ioc 0 1 ∩ {t : ℝ | (t, (1 : ℝ)) ∈ Δ}

@[simp]
theorem jumpSlice_mem {Δ : Set (ℝ × ℝ)} {t : ℝ} :
    t ∈ jumpSlice Δ ↔ t ∈ Ioc (0 : ℝ) 1 ∧ (t, (1 : ℝ)) ∈ Δ := Iff.rfl

/-- Canonical regime-switching time-changed Lévy random measure `μ(Δ, ω)` on `[0, 1] × ℝ`,
combining scaled Gaussian white noise on `(0, 1] × {0}` with a regime-selected compensated
Poisson point process on `(0, 1] × {1}`. -/
def canonicalTimeChangedMeasure (Δ : Set (ℝ × ℝ)) (ω : CanonicalTimeChangeSample) : ℝ :=
  @ite ℝ (MeasurableSet Δ) (Classical.propDecidable _)
    ((if ω.1 then (1 : ℝ) else Real.sqrt 2) * canonicalGaussianWhiteNoise (diffSlice Δ) ω.2.1 +
      (if ω.1 then compensatedPoissonCount 1 (jumpSlice Δ) ω.2.2.1
       else compensatedPoissonCount 3 (jumpSlice Δ) ω.2.2.2))
    0

@[simp]
theorem canonicalTimeChangedMeasure_of_not_measurableSet {Δ : Set (ℝ × ℝ)}
    (hΔ : ¬ MeasurableSet Δ) (ω : CanonicalTimeChangeSample) :
    canonicalTimeChangedMeasure Δ ω = 0 := by
  simp [canonicalTimeChangedMeasure, hΔ]

end Components

/-! ### 3. Characteristic-functional and filtration proofs -/

section Verification

private lemma measurableSet_diffSlice {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    MeasurableSet (diffSlice Δ) :=
  measurableSet_Ioc.inter (hΔ.preimage (measurable_id.prodMk measurable_const))

private lemma measurableSet_jumpSlice {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    MeasurableSet (jumpSlice Δ) :=
  measurableSet_Ioc.inter (hΔ.preimage (measurable_id.prodMk measurable_const))

private lemma volume_diffSlice_lt_top (Δ : Set (ℝ × ℝ)) : volume (diffSlice Δ) < ⊤ :=
  lt_of_le_of_lt (measure_mono inter_subset_left) (by simp)

private lemma volume_jumpSlice_lt_top (Δ : Set (ℝ × ℝ)) : volume (jumpSlice Δ) < ⊤ :=
  lt_of_le_of_lt (measure_mono inter_subset_left) (by simp)

private lemma canonicalGaussianWhiteNoise_of_mem {A : Set ℝ} (hA : MeasurableSet A)
    (hfin : volume A < ⊤) (ξ : ℕ → ℝ) :
    canonicalGaussianWhiteNoise A ξ =
      (whiteNoiseFromLp (indicatorConstLp 2 hA hfin.ne (1 : ℝ))) ξ := by
  simp [canonicalGaussianWhiteNoise, hA, hfin]

private lemma canonicalTimeChangedMeasure_of_measurableSet {Δ : Set (ℝ × ℝ)}
    (hΔ : MeasurableSet Δ) (ω : CanonicalTimeChangeSample) :
    canonicalTimeChangedMeasure Δ ω =
      (if ω.1 then (1 : ℝ) else Real.sqrt 2) * canonicalGaussianWhiteNoise (diffSlice Δ) ω.2.1 +
        (if ω.1 then compensatedPoissonCount 1 (jumpSlice Δ) ω.2.2.1
         else compensatedPoissonCount 3 (jumpSlice Δ) ω.2.2.2) := by
  simp [canonicalTimeChangedMeasure, hΔ]

private lemma canonicalTimeChangedMeasure_eq_inter_Icc_min {t : ℝ} {Δ : Set (ℝ × ℝ)}
    (hΔ : MeasurableSet Δ) (hsub : Δ ⊆ Icc 0 t ×ˢ univ) :
    canonicalTimeChangedMeasure Δ =
      canonicalTimeChangedMeasure (Δ ∩ (Icc 0 (min t 1) ×ˢ univ)) := by
  have hΔ' : MeasurableSet (Δ ∩ (Icc 0 (min t 1) ×ˢ univ)) :=
    hΔ.inter (measurableSet_Icc.prod MeasurableSet.univ)
  have h1 : diffSlice Δ = diffSlice (Δ ∩ (Icc 0 (min t 1) ×ˢ univ)) := by
    ext s; simp only [diffSlice, mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_prod, mem_Icc,
      mem_univ, and_true, le_min_iff]
    exact ⟨fun ⟨⟨hs0, hs1⟩, hmem⟩ ↦
      ⟨⟨hs0, hs1⟩, hmem, (mem_prod.mp (hsub hmem)).1.1, (mem_prod.mp (hsub hmem)).1.2, hs1⟩,
      fun ⟨hs, hmem, _⟩ ↦ ⟨hs, hmem⟩⟩
  have h2 : jumpSlice Δ = jumpSlice (Δ ∩ (Icc 0 (min t 1) ×ˢ univ)) := by
    ext s; simp only [jumpSlice, mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_prod, mem_Icc,
      mem_univ, and_true, le_min_iff]
    exact ⟨fun ⟨⟨hs0, hs1⟩, hmem⟩ ↦
      ⟨⟨hs0, hs1⟩, hmem, (mem_prod.mp (hsub hmem)).1.1, (mem_prod.mp (hsub hmem)).1.2, hs1⟩,
      fun ⟨hs, hmem, _⟩ ↦ ⟨hs, hmem⟩⟩
  ext ω
  rw [canonicalTimeChangedMeasure_of_measurableSet hΔ,
    canonicalTimeChangedMeasure_of_measurableSet hΔ', h1, h2]

private lemma canonicalTimeChangedMeasure_eq_zero_of_subset_zero {Δ : Set (ℝ × ℝ)}
    (hsub : Δ ⊆ Icc 0 (min 0 1) ×ˢ univ) :
    canonicalTimeChangedMeasure Δ = fun _ ↦ (0 : ℝ) := by
  have hd : diffSlice Δ = ∅ := by
    ext s; simp only [diffSlice, mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and]
    intro ⟨hs0, _⟩ hmem
    linarith [le_trans (mem_prod.mp (hsub hmem)).1.2 (min_le_left 0 1)]
  have hj : jumpSlice Δ = ∅ := by
    ext s; simp only [jumpSlice, mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and]
    intro ⟨hs0, _⟩ hmem
    linarith [le_trans (mem_prod.mp (hsub hmem)).1.2 (min_le_left 0 1)]
  ext ω
  by_cases hΔ : MeasurableSet Δ
  · simp [canonicalTimeChangedMeasure, hΔ, hd, hj, canonicalGaussianWhiteNoise,
      compensatedPoissonCount, poissonPointCount]
  · simp [canonicalTimeChangedMeasure, hΔ]

private lemma measurable_canonicalGaussianWhiteNoise {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (canonicalGaussianWhiteNoise A) := by
  by_cases hfin : volume A < ⊤
  · have heq : canonicalGaussianWhiteNoise A =
        (whiteNoiseFromLp (indicatorConstLp 2 hA hfin.ne (1 : ℝ))) := by
      ext ξ; exact canonicalGaussianWhiteNoise_of_mem hA hfin ξ
    rw [heq]; exact (Lp.stronglyMeasurable _).measurable
  · have heq : canonicalGaussianWhiteNoise A = fun _ ↦ (0 : ℝ) := by
      ext ξ; simp [canonicalGaussianWhiteNoise, hfin]
    rw [heq]; exact measurable_const

private lemma measurable_poissonPointCount {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (poissonPointCount A) := by
  classical
  have hsum : poissonPointCount A = fun pt : ℕ × (ℕ → ℝ) ↦
      ∑ j ∈ Finset.range pt.1, A.indicator (fun _ : ℝ ↦ (1 : ℝ)) (pt.2 j) := by
    ext pt; simp [poissonPointCount, Finset.sum_indicator_eq_sum_filter]
  rw [hsum]
  refine measurable_from_prod_countable_right fun n ↦ ?_
  dsimp only
  exact Finset.measurable_sum _ fun j _ ↦
    ((measurable_const (a := (1 : ℝ))).indicator hA).comp (measurable_pi_apply j)

private lemma measurable_canonicalTimeChangedMeasure (Δ : Set (ℝ × ℝ)) :
    Measurable (canonicalTimeChangedMeasure Δ) := by
  by_cases hΔ : MeasurableSet Δ
  · have heq : canonicalTimeChangedMeasure Δ = fun ω ↦
        (if ω.1 then (1 : ℝ) else Real.sqrt 2) * canonicalGaussianWhiteNoise (diffSlice Δ) ω.2.1 +
          (if ω.1 then compensatedPoissonCount 1 (jumpSlice Δ) ω.2.2.1
           else compensatedPoissonCount 3 (jumpSlice Δ) ω.2.2.2) :=
      funext (canonicalTimeChangedMeasure_of_measurableSet hΔ)
    rw [heq]
    refine Measurable.add ?_ ?_
    · exact (Measurable.ite (measurable_fst (measurableSet_singleton true))
        measurable_const measurable_const).mul
        ((measurable_canonicalGaussianWhiteNoise (measurableSet_diffSlice hΔ)).comp
          (measurable_fst.comp measurable_snd))
    · exact Measurable.ite (measurable_fst (measurableSet_singleton true))
        (((measurable_poissonPointCount (measurableSet_jumpSlice hΔ)).sub_const _).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (((measurable_poissonPointCount (measurableSet_jumpSlice hΔ)).sub_const _).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · have heq : canonicalTimeChangedMeasure Δ = fun _ ↦ (0 : ℝ) := by
      ext ω; simp [canonicalTimeChangedMeasure, hΔ]
    rw [heq]; exact measurable_const

private def nnrealSq (x : ℝ) : ℝ≥0 :=
  ⟨x ^ 2, sq_nonneg x⟩

private lemma finiteSum_gaussianCoord_hasLaw (c : ℕ → ℝ) (N : ℕ) :
    HasLaw (fun ξ : ℕ → ℝ ↦ ∑ m ∈ Finset.range N, c m * ξ m)
      (gaussianReal 0 (∑ m ∈ Finset.range N, nnrealSq (c m))) gaussianSeqProb := by
  induction N with
  | zero =>
    refine ⟨aemeasurable_const, ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, Measure.map_const, measure_univ, one_smul]
    exact (gaussianReal_zero_var 0).symm
  | succ N ih =>
    have hterm : HasLaw (fun ξ : ℕ → ℝ ↦ c N * ξ N)
        (gaussianReal 0 (nnrealSq (c N))) gaussianSeqProb := by
      convert gaussianReal_const_mul (hasLaw_coord_gaussianSeqProb N) (c N) using 2
      · simp
      · rw [mul_one]; rfl
    have hiid : iIndepFun (fun m (ξ : ℕ → ℝ) ↦ c m * ξ m) gaussianSeqProb :=
      (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).comp (fun m x ↦ c m * x)
        (fun _ ↦ by fun_prop)
    have hind : IndepFun (fun ξ : ℕ → ℝ ↦ ∑ m ∈ Finset.range N, c m * ξ m)
        (fun ξ : ℕ → ℝ ↦ c N * ξ N) gaussianSeqProb := by
      convert ProbabilityTheory.iIndepFun.indepFun_sum_range_succ
        hiid (fun _ ↦ by fun_prop) N using 1
      ext ξ; simp
    have hsum_eq : (fun ξ : ℕ → ℝ ↦ ∑ m ∈ Finset.range (N + 1), c m * ξ m) =
        (fun ξ ↦ ∑ m ∈ Finset.range N, c m * ξ m) + (fun ξ ↦ c N * ξ N) := by
      ext ξ; simp [Finset.sum_range_succ]
    rw [hsum_eq, Finset.sum_range_succ (fun m ↦ nnrealSq (c m)) N]
    convert hind.hasLaw_add ih hterm using 1
    rw [gaussianReal_conv_gaussianReal, add_zero]

private lemma integral_cexp_whiteNoiseFromLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ ξ, Complex.exp (Complex.I * ((whiteNoiseFromLp f) ξ : ℂ)) ∂gaussianSeqProb =
      Complex.exp (-(1 / 2 : ℂ) * (‖f‖ ^ 2 : ℝ)) := by
  let b := TauCeti.hermiteHilbertBasis ℝ
  let c : ℕ → ℝ := fun m ↦ b.repr f m
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N ξ ↦ ∑ m ∈ Finset.range N, c m * ξ m
  let SLp : ℕ → Lp ℝ 2 gaussianSeqProb := fun N ↦ ∑ m ∈ Finset.range N, c m • gaussianCoordLp m
  have hS_ae : ∀ N, (SLp N : (ℕ → ℝ) → ℝ) =ᵐ[gaussianSeqProb] S N := by
    intro N; induction N with
    | zero =>
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := gaussianSeqProb)] with ξ hξ
      rw [show SLp 0 = 0 by simp [SLp], hξ]; simp [S]
    | succ N ih =>
      simp only [SLp, S, Finset.sum_range_succ]
      filter_upwards [ih, Lp.coeFn_add (∑ m ∈ Finset.range N, c m • gaussianCoordLp m)
        (c N • gaussianCoordLp N), Lp.coeFn_smul (c N) (gaussianCoordLp N),
        gaussianCoordLp_coeFn N] with ξ h1 h2 h3 h4
      rw [h2, Pi.add_apply, h1, h3, Pi.smul_apply, smul_eq_mul, h4]
  have htends_Lp : Tendsto SLp atTop (𝓝 (whiteNoiseFromLp f)) := by
    have hsum : HasSum (fun m ↦ c m • gaussianCoordLp m) (whiteNoiseFromLp f) := by
      simpa [whiteNoiseFromLp, c, LinearIsometry.toSpanSingleton_apply] using
        orthonormal_gaussianCoordLp.orthogonalFamily.hasSum_linearIsometry (b.repr f)
    exact hsum.tendsto_sum_nat
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp htends_Lp).exists_seq_tendsto_ae
  have hφ_S_ae : ∀ᵐ ξ ∂gaussianSeqProb,
      Tendsto (fun k ↦ S (φ k) ξ) atTop (𝓝 ((whiteNoiseFromLp f) ξ)) := by
    filter_upwards [hφ_ae, ae_all_iff.mpr hS_ae] with ξ hξ hSξ
    exact hξ.congr fun k ↦ hSξ (φ k)
  have hint_S : ∀ N, ∫ ξ, Complex.exp (Complex.I * (S N ξ : ℂ)) ∂gaussianSeqProb =
      Complex.exp (-(1 / 2 : ℂ) * (∑ m ∈ Finset.range N, c m ^ 2 : ℝ)) := by
    intro N
    have hlaw := finiteSum_gaussianCoord_hasLaw c N
    have hmeas : Measurable (S N) :=
      Finset.measurable_fun_sum _ fun m _ ↦ measurable_const.mul (measurable_pi_apply m)
    have hcf := charFun_gaussianReal (μ := 0) (v := ∑ m ∈ Finset.range N, nnrealSq (c m)) 1
    rw [charFun_apply_real] at hcf
    rw [← integral_map (f := fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (φ := S N) hmeas.aemeasurable (by fun_prop), hlaw.map_eq]
    convert hcf using 2
    · ext x; simp [mul_comm]
    · have hvar : ((∑ m ∈ Finset.range N, nnrealSq (c m) : ℝ≥0) : ℝ) =
          ∑ m ∈ Finset.range N, c m ^ 2 :=
        NNReal.coe_sum (Finset.range N) (fun m ↦ nnrealSq (c m))
      rw [← hvar]; push_cast; ring
  have hdom : Tendsto (fun k ↦ ∫ ξ, Complex.exp (Complex.I * (S (φ k) ξ : ℂ)) ∂gaussianSeqProb)
      atTop (𝓝 (∫ ξ, Complex.exp (Complex.I * ((whiteNoiseFromLp f) ξ : ℂ)) ∂gaussianSeqProb)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).comp
        (by fun_prop : Continuous (S (φ k)))).aestronglyMeasurable) (integrable_const 1)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
      ?_
    filter_upwards [hφ_S_ae] with ξ hξ
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).tendsto _
      |>.comp hξ
  have hnorm_sum : HasSum (fun m ↦ c m ^ 2) (‖f‖ ^ 2) := by
    have h1 := b.hasSum_inner_mul_inner f f
    rw [real_inner_self_eq_norm_sq] at h1
    convert h1 using 1; ext m; dsimp only [c]; rw [sq, b.repr_apply_apply, real_inner_comm]
  have hrhs :
      Tendsto (fun k ↦ Complex.exp (-(1 / 2 : ℂ) * (∑ m ∈ Finset.range (φ k), c m ^ 2 : ℝ)))
        atTop (𝓝 (Complex.exp (-(1 / 2 : ℂ) * (‖f‖ ^ 2 : ℝ)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hnorm_sum.tendsto_sum_nat.comp hφ_mono.tendsto_atTop)))
  exact tendsto_nhds_unique hdom (by simpa only [hint_S] using hrhs)

private lemma coeFn_finset_sum_lp {ι : Type*} (s : Finset ι) (F : ι → Lp ℝ 2 gaussianSeqProb) :
    ((∑ k ∈ s, F k : Lp ℝ 2 gaussianSeqProb) : (ℕ → ℝ) → ℝ) =ᵐ[gaussianSeqProb]
      fun ξ ↦ ∑ k ∈ s, F k ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := gaussianSeqProb)] with ξ hξ
    rw [Finset.sum_empty, hξ, Finset.sum_empty]; rfl
  | @insert a s ha ih =>
    filter_upwards [ih, Lp.coeFn_add (F a) (∑ k ∈ s, F k)] with ξ h1 h2
    rw [Finset.sum_insert ha, h2, Pi.add_apply, h1, Finset.sum_insert ha]

private lemma integral_cexp_gaussianBranch {n : ℕ} (Δ : Fin n → Set (ℝ × ℝ))
    (hΔ : ∀ k, MeasurableSet (Δ k)) (hdisj : Pairwise (Disjoint on Δ))
    (u : Fin n → ℝ) (b : Bool) :
    (∫ ξ, Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
        (((if b then (1 : ℝ) else Real.sqrt 2) *
          canonicalGaussianWhiteNoise (diffSlice (Δ k)) ξ : ℝ) : ℂ))
      ∂gaussianSeqProb) =
      Complex.exp (-(1 / 2 : ℂ) * ∑ k, (u k : ℂ) ^ 2 *
        (((if b then (1 : ℝ) else 2) * volume.real (diffSlice (Δ k)) : ℝ) : ℂ)) := by
  let scale : ℝ := if b then 1 else Real.sqrt 2
  let f : Fin n → Lp ℝ 2 (volume : Measure ℝ) := fun k ↦
    indicatorConstLp 2 (measurableSet_diffSlice (hΔ k)) (volume_diffSlice_lt_top (Δ k)).ne 1
  let g : Lp ℝ 2 (volume : Measure ℝ) := ∑ k, (scale * u k) • f k
  have hlin : (whiteNoiseFromLp g : (ℕ → ℝ) → ℝ) =ᵐ[gaussianSeqProb] fun ξ ↦
      ∑ k, u k * (scale * canonicalGaussianWhiteNoise (diffSlice (Δ k)) ξ) := by
    have hmap : whiteNoiseFromLp g = ∑ k, (scale * u k) • whiteNoiseFromLp (f k) := by
      simp [g, map_sum, map_smul]
    rw [hmap]
    have hsmul : ∀ k : Fin n, (((scale * u k) • whiteNoiseFromLp (f k) : Lp ℝ 2 gaussianSeqProb) :
        (ℕ → ℝ) → ℝ) =ᵐ[gaussianSeqProb] fun ξ ↦
        u k * (scale * canonicalGaussianWhiteNoise (diffSlice (Δ k)) ξ) := by
      intro k
      filter_upwards [Lp.coeFn_smul (scale * u k) (whiteNoiseFromLp (f k))] with ξ hξ
      rw [hξ, Pi.smul_apply, smul_eq_mul,
        canonicalGaussianWhiteNoise_of_mem (measurableSet_diffSlice (hΔ k))
          (volume_diffSlice_lt_top (Δ k))]
      dsimp only [f]
      ring
    have hsum_lp :=
      coeFn_finset_sum_lp Finset.univ (fun k ↦ (scale * u k) • whiteNoiseFromLp (f k))
    filter_upwards [hsum_lp,
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hsmul k] with ξ hξ1 hξ2
    rw [hξ1]
    exact Finset.sum_congr rfl fun k _ ↦ hξ2 k (Finset.mem_univ k)
  have horth : ‖g‖ ^ 2 = ∑ k, (scale * u k) ^ 2 * volume.real (diffSlice (Δ k)) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [g, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hni : ‖f i‖ ^ 2 = volume.real (diffSlice (Δ i)) := by
        dsimp only [f]
        rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
        norm_num
        rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]
        norm_num
      rw [real_inner_self_eq_norm_sq, hni]; ring
    · intro j _ hji
      have hdisj_ji : Disjoint (diffSlice (Δ j)) (diffSlice (Δ i)) :=
        Disjoint.mono inter_subset_right inter_subset_right <|
          Disjoint.preimage (fun t ↦ (t, (0 : ℝ))) (hdisj hji)
      have h0 : ⟪f j, f i⟫_ℝ = 0 := by
        rw [L2.inner_indicatorConstLp_indicatorConstLp
          (hμs := (volume_diffSlice_lt_top (Δ j)).ne) (hμt := (volume_diffSlice_lt_top (Δ i)).ne)]
        simp [hdisj_ji.inter_eq]
      rw [h0, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcongr :
      (∫ ξ, Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
          (((scale * canonicalGaussianWhiteNoise (diffSlice (Δ k)) ξ : ℝ) : ℂ)))
        ∂gaussianSeqProb) =
        ∫ ξ, Complex.exp (Complex.I * ((whiteNoiseFromLp g) ξ : ℂ)) ∂gaussianSeqProb := by
    refine integral_congr_ae ?_
    filter_upwards [hlin] with ξ hξ
    congr 2; exact_mod_cast hξ.symm
  have hscale_sq : scale ^ 2 = if b then (1 : ℝ) else 2 := by
    cases b <;> simp [scale, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hcongr, integral_cexp_whiteNoiseFromLp g, horth]
  congr 1
  simp only [ofReal_sum, ofReal_mul, ofReal_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsk : ((scale ^ 2 : ℝ) : ℂ) = ((if b then (1 : ℝ) else 2 : ℝ) : ℂ) := by
    exact_mod_cast hscale_sq
  calc
    -(1 / 2 : ℂ) * (((scale : ℂ) * (u k : ℂ)) ^ 2 * (volume.real (diffSlice (Δ k)) : ℂ))
        = -(1 / 2 : ℂ) * ((u k : ℂ) ^ 2 * (((scale ^ 2 : ℝ) : ℂ) *
            (volume.real (diffSlice (Δ k)) : ℂ))) := by push_cast; ring
    _ = -(1 / 2 : ℂ) * ((u k : ℂ) ^ 2 * (((if b then (1 : ℝ) else 2 : ℝ) : ℂ) *
          (volume.real (diffSlice (Δ k)) : ℂ))) := by rw [hsk]

private lemma cexp_indicator_sum_of_pairwise_disjoint {n : ℕ} (A : Fin n → Set ℝ)
    (hdisj : Pairwise (Disjoint on A)) (u : Fin n → ℝ) (t : ℝ) :
    Complex.exp (Complex.I * ∑ k, (u k : ℂ) * (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ)) =
      1 + ∑ k, (Complex.exp (Complex.I * (u k : ℂ)) - 1) *
        (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ) := by
  by_cases hex : ∃ k₀, t ∈ A k₀
  · obtain ⟨k₀, hk₀⟩ := hex
    have hnot : ∀ k ≠ k₀, t ∉ A k := fun k hne hmem ↦
      Set.disjoint_left.mp (hdisj hne) hmem hk₀
    have hsum1 : ∑ k, (u k : ℂ) * (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ) =
        (u k₀ : ℂ) := by
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne; simp [hnot k hne]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    have hsum2 : ∑ k, (Complex.exp (Complex.I * (u k : ℂ)) - 1) *
        (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ) =
        Complex.exp (Complex.I * (u k₀ : ℂ)) - 1 := by
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne; simp [hnot k hne]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    rw [hsum1, hsum2]; ring
  · push Not at hex; simp [hex]

private lemma integrable_finset_sum_complex {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {g : ι → ℝ → ℂ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, g i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {g : ι → ℝ → ℂ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ t, (∑ i ∈ s, g i t) ∂μ = ∑ i ∈ s, ∫ t, g i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_complex s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma integral_cexp_poissonBranch {n : ℕ} (r : ℝ≥0) (A : Fin n → Set ℝ)
    (hA : ∀ k, MeasurableSet (A k)) (hA_sub : ∀ k, A k ⊆ Ioc 0 1)
    (hdisj : Pairwise (Disjoint on A)) (u : Fin n → ℝ) :
    (∫ pt, Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
        (compensatedPoissonCount (r : ℝ) (A k) pt : ℂ)) ∂(poissonProcessProb r)) =
      Complex.exp (∑ k, (Complex.exp (Complex.I * (u k : ℂ)) - 1 - Complex.I * (u k : ℂ)) *
        (((r : ℝ) * volume.real (A k) : ℝ) : ℂ)) := by
  let c₀ : ℂ := Complex.exp (-Complex.I * ∑ k, (u k : ℂ) * (((r : ℝ) * volume.real (A k) : ℝ) : ℂ))
  have hfactor :
      (∫ pt, Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
          (compensatedPoissonCount (r : ℝ) (A k) pt : ℂ)) ∂(poissonProcessProb r)) =
        c₀ * ∫ pt, Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
          (poissonPointCount (A k) pt : ℂ)) ∂(poissonProcessProb r) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pt ↦ ?_)
    simp only [c₀, compensatedPoissonCount, ofReal_sub, mul_sub, Finset.sum_sub_distrib,
      ← Complex.exp_add]
    congr 1; ring
  let Y : ℝ → ℂ := fun t ↦ ∑ k, (u k : ℂ) * (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ)
  have hY_meas : Measurable Y :=
    Finset.measurable_fun_sum _ fun k _ ↦
      measurable_const.mul (Complex.measurable_ofReal.comp
        ((measurable_const (a := (1 : ℝ))).indicator (hA k)))
  let z : ℂ := ∫ t, Complex.exp (Complex.I * Y t) ∂uniformUnitProb
  have hz_eval : z = 1 + ∑ k, (Complex.exp (Complex.I * (u k : ℂ)) - 1) *
      (volume.real (A k) : ℂ) := by
    have hint_k : ∀ k : Fin n,
        Integrable (fun t ↦ (Complex.exp (Complex.I * (u k : ℂ)) - 1) *
          (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ)) uniformUnitProb := fun k ↦
      ((integrable_const (1 : ℝ)).indicator (hA k)).ofReal.const_mul _
    have hz_eq : z = ∫ t, (1 + ∑ k, (Complex.exp (Complex.I * (u k : ℂ)) - 1) *
        (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ)) ∂uniformUnitProb :=
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦
        cexp_indicator_sum_of_pairwise_disjoint A hdisj u t)
    rw [hz_eq, integral_add (integrable_const 1)
        (integrable_finset_sum_complex _ fun k _ ↦ hint_k k),
      integral_const, probReal_univ, one_smul,
      integral_finset_sum_complex _ fun k _ ↦ hint_k k]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (∫ t, (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ) ∂uniformUnitProb) =
        ((∫ t, (A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂uniformUnitProb : ℝ) : ℂ) :=
      integral_ofReal
    have h2 : (∫ t : ℝ, (A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂uniformUnitProb) =
        uniformUnitProb.real (A k) :=
      integral_indicator_one (hA k)
    rw [integral_const_mul, h1, h2]
    simp [uniformUnitProb, Measure.real, Measure.restrict_apply (hA k),
      inter_eq_left.mpr (hA_sub k)]
  have hinner_m : ∀ m : ℕ,
      (∫ x : ℕ → ℝ, Complex.exp (Complex.I * ∑ j ∈ Finset.range m, Y (x j))
        ∂(Measure.infinitePi (fun _ : ℕ ↦ uniformUnitProb))) = z ^ m := by
    intro m
    have hind : iIndepFun (fun j : Fin m ↦ fun x : ℕ → ℝ ↦ x j.1)
        (Measure.infinitePi (fun _ : ℕ ↦ uniformUnitProb)) := by
      simpa using ProbabilityTheory.iIndepFun.precomp (g := (Fin.val : Fin m → ℕ))
        Fin.val_injective (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id))
    let gY : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * Y t)
    have hprod_eq : (fun x : ℕ → ℝ ↦ Complex.exp (Complex.I * ∑ j ∈ Finset.range m, Y (x j))) =
        fun x : ℕ → ℝ ↦ ∏ j : Fin m, gY (x j.1) := by
      ext x
      simp only [gY, Finset.mul_sum, Complex.exp_sum,
        ← Fin.prod_univ_eq_prod_range (fun j ↦ Complex.exp (Complex.I * Y (x j))) m]
    have hprod_int := hind.integral_fun_prod_comp (f := fun _ : Fin m ↦ gY)
      (fun j ↦ (measurable_pi_apply j.1).aemeasurable)
      (fun _ ↦ (Complex.measurable_exp.comp (measurable_const.mul hY_meas)).aestronglyMeasurable)
    have hfactor_int : ∀ j : Fin m,
        (∫ x : ℕ → ℝ, gY (x j.1) ∂(Measure.infinitePi (fun _ : ℕ ↦ uniformUnitProb))) = z := by
      intro j
      have hmp_j : MeasurePreserving (fun x : ℕ → ℝ ↦ x j.1)
          (Measure.infinitePi (fun _ : ℕ ↦ uniformUnitProb)) uniformUnitProb :=
        ⟨measurable_pi_apply j.1, Measure.infinitePi_map_eval _ j.1⟩
      have hgY_meas : Measurable gY :=
        Complex.measurable_exp.comp (measurable_const.mul hY_meas)
      rw [← integral_map hmp_j.measurable.aemeasurable hgY_meas.aestronglyMeasurable, hmp_j.map_eq]
    simp [hprod_eq, hprod_int, hfactor_int]
  have huncentered :
      (∫ pt, Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
          (poissonPointCount (A k) pt : ℂ)) ∂(poissonProcessProb r)) =
        Complex.exp ((r : ℂ) * (z - 1)) := by
    rw [poissonProcessProb, integral_prod]
    swap
    · refine (integrable_const (1 : ℝ)).mono'
        (Complex.measurable_exp.comp (measurable_const.mul
          (Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.mul
            (Complex.measurable_ofReal.comp
              (measurable_poissonPointCount (hA k)))))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun pt ↦ by
          have harg : (Complex.I * ∑ k, (u k : ℂ) * (poissonPointCount (A k) pt : ℂ)) =
              ((∑ k, u k * poissonPointCount (A k) pt : ℝ) : ℂ) * Complex.I := by push_cast; ring
          simp only [harg, Complex.norm_exp_ofReal_mul_I, le_rfl])
    have hswap : ∀ (m : ℕ) (x : ℕ → ℝ),
        (∑ k, (u k : ℂ) * (poissonPointCount (A k) (m, x) : ℂ)) =
          ∑ j ∈ Finset.range m, Y (x j) := by
      intro m x
      have hterm : ∀ k : Fin n, (u k : ℂ) * (poissonPointCount (A k) (m, x) : ℂ) =
          ∑ j ∈ Finset.range m,
            (u k : ℂ) * (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) (x j) : ℝ) : ℂ) := by
        intro k
        have hc : (poissonPointCount (A k) (m, x) : ℂ) =
            ∑ j ∈ Finset.range m,
              (((A k).indicator (fun _ : ℝ ↦ (1 : ℝ)) (x j) : ℝ) : ℂ) := by
          norm_cast
          classical
          simp [poissonPointCount, Finset.sum_indicator_eq_sum_filter]
        rw [hc, Finset.mul_sum]
      simp_rw [hterm, Y]
      rw [Finset.sum_comm]
    simp_rw [hswap, hinner_m, integral_poissonMeasure r (fun m : ℕ ↦ z ^ m)]
    calc
      ∑' m : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) • z ^ m
          = (Real.exp (-(r : ℝ)) : ℂ) * ∑' m : ℕ, ((r : ℂ) * z) ^ m / (m.factorial : ℂ) := by
              rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
              rw [Complex.real_smul]; push_cast; rw [mul_pow]; ring
      _ = (Real.exp (-(r : ℝ)) : ℂ) * Complex.exp ((r : ℂ) * z) := by
              rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
                Complex.exp_eq_exp_ℂ]
      _ = Complex.exp ((r : ℂ) * (z - 1)) := by
              rw [Complex.ofReal_exp, ← Complex.exp_add]; push_cast; ring_nf
  rw [hfactor, huncentered]
  simp only [c₀, ← Complex.exp_add, hz_eval, add_sub_cancel_left]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast; ring

private lemma integral_cexp_poissonBranch_fst {n : ℕ} (r₁ r₂ : ℝ≥0) (A : Fin n → Set ℝ)
    (hA : ∀ k, MeasurableSet (A k)) (hA_sub : ∀ k, A k ⊆ Ioc 0 1)
    (hdisj : Pairwise (Disjoint on A)) (u : Fin n → ℝ) :
    (∫ pt : (ℕ × (ℕ → ℝ)) × (ℕ × (ℕ → ℝ)),
        Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
          (compensatedPoissonCount (r₁ : ℝ) (A k) pt.1 : ℂ))
        ∂((poissonProcessProb r₁).prod (poissonProcessProb r₂))) =
      Complex.exp (∑ k, (Complex.exp (Complex.I * (u k : ℂ)) - 1 - Complex.I * (u k : ℂ)) *
        (((r₁ : ℝ) * volume.real (A k) : ℝ) : ℂ)) := by
  have hmp : MeasurePreserving Prod.fst
      ((poissonProcessProb r₁).prod (poissonProcessProb r₂)) (poissonProcessProb r₁) :=
    measurePreserving_fst
  have hg_meas : Measurable (fun x : ℕ × (ℕ → ℝ) ↦ Complex.exp (Complex.I *
      ∑ k, (u k : ℂ) * (compensatedPoissonCount (r₁ : ℝ) (A k) x : ℂ))) :=
    Complex.measurable_exp.comp (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ ↦
      measurable_const.mul (Complex.measurable_ofReal.comp
        ((measurable_poissonPointCount (hA k)).sub measurable_const))))
  rw [← integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable, hmp.map_eq]
  exact integral_cexp_poissonBranch r₁ A hA hA_sub hdisj u

private lemma integral_cexp_poissonBranch_snd {n : ℕ} (r₁ r₂ : ℝ≥0) (A : Fin n → Set ℝ)
    (hA : ∀ k, MeasurableSet (A k)) (hA_sub : ∀ k, A k ⊆ Ioc 0 1)
    (hdisj : Pairwise (Disjoint on A)) (u : Fin n → ℝ) :
    (∫ pt : (ℕ × (ℕ → ℝ)) × (ℕ × (ℕ → ℝ)),
        Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
          (compensatedPoissonCount (r₂ : ℝ) (A k) pt.2 : ℂ))
        ∂((poissonProcessProb r₁).prod (poissonProcessProb r₂))) =
      Complex.exp (∑ k, (Complex.exp (Complex.I * (u k : ℂ)) - 1 - Complex.I * (u k : ℂ)) *
        (((r₂ : ℝ) * volume.real (A k) : ℝ) : ℂ)) := by
  have hmp : MeasurePreserving Prod.snd
      ((poissonProcessProb r₁).prod (poissonProcessProb r₂)) (poissonProcessProb r₂) :=
    measurePreserving_snd
  have hg_meas : Measurable (fun y : ℕ × (ℕ → ℝ) ↦ Complex.exp (Complex.I *
      ∑ k, (u k : ℂ) * (compensatedPoissonCount (r₂ : ℝ) (A k) y : ℂ))) :=
    Complex.measurable_exp.comp (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ ↦
      measurable_const.mul (Complex.measurable_ofReal.comp
        ((measurable_poissonPointCount (hA k)).sub measurable_const))))
  rw [← integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable, hmp.map_eq]
  exact integral_cexp_poissonBranch r₂ A hA hA_sub hdisj u

private lemma prod_restrict_Ioc_dirac_apply {z₀ : ℝ} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    ((volume.restrict (Ioc (0 : ℝ) 1)).prod (Measure.dirac z₀)) s =
      volume (Ioc (0 : ℝ) 1 ∩ {t : ℝ | (t, z₀) ∈ s}) := by
  rw [Measure.prod_apply hs]
  have hinner : (fun t : ℝ ↦ Measure.dirac z₀ (Prod.mk t ⁻¹' s)) =
      {t : ℝ | (t, z₀) ∈ s}.indicator (1 : ℝ → ℝ≥0∞) := by
    ext t; by_cases ht : (t, z₀) ∈ s <;> simp [ht, Measure.dirac_apply]
  have hms : MeasurableSet {t : ℝ | (t, z₀) ∈ s} :=
    hs.preimage (measurable_id.prodMk measurable_const)
  rw [hinner, lintegral_indicator_one hms, Measure.restrict_apply hms, Set.inter_comm]

private lemma timeChangeKernelB_eq_prod_dirac {Ω : Type*} (T : ℝ) (lamB : ℝ → Ω → ℝ) (ω : Ω) :
    timeChangeKernelB T lamB ω =
      ((volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamB t ω))).prod
        (Measure.dirac 0) := rfl

private lemma timeChangeKernelH_eq_prod_restrict {Ω : Type*} (T : ℝ) (lamH : ℝ → Ω → ℝ)
    (ν : Measure ℝ) (ω : Ω) :
    timeChangeKernelH T lamH ν ω =
      ((volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamH t ω))).prod
        (ν.restrict ({(0 : ℝ)}ᶜ)) := rfl

private lemma timeChangeKernelB_canonical_toReal (ω : CanonicalTimeChangeSample)
    {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    (timeChangeKernelB 1 canonicalLamB ω Δ).toReal =
      (if ω.1 then (1 : ℝ) else 2) * volume.real (diffSlice Δ) := by
  have hlam : ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun t ↦ ENNReal.ofReal (canonicalLamB t ω))) =
      ENNReal.ofReal (if ω.1 then 1 else 2) • (volume.restrict (Ioc 0 1)) := by
    unfold canonicalLamB; rw [withDensity_const]
  rw [timeChangeKernelB_eq_prod_dirac, hlam, Measure.prod_smul_left, smul_apply, smul_eq_mul,
    prod_restrict_Ioc_dirac_apply hΔ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  rfl

private lemma timeChangeKernelH_canonical_toReal (ω : CanonicalTimeChangeSample)
    {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    (timeChangeKernelH 1 canonicalLamH canonicalJumpMeasure ω Δ).toReal =
      (if ω.1 then (1 : ℝ) else 3) * volume.real (jumpSlice Δ) := by
  have hlam : ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun t ↦ ENNReal.ofReal (canonicalLamH t ω))) =
      ENNReal.ofReal (if ω.1 then 1 else 3) • (volume.restrict (Ioc 0 1)) := by
    unfold canonicalLamH; rw [withDensity_const]
  have hdirac : canonicalJumpMeasure.restrict ({(0 : ℝ)}ᶜ) = Measure.dirac 1 := by
    ext s hs; simp only [canonicalJumpMeasure_def, Measure.restrict_apply hs, Measure.dirac_apply]
    by_cases h1 : (1 : ℝ) ∈ s <;> simp [h1]
  rw [timeChangeKernelH_eq_prod_restrict, hlam, hdirac, Measure.prod_smul_left, smul_apply,
    smul_eq_mul, prod_restrict_Ioc_dirac_apply hΔ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  rfl

private lemma timeChangeKernel_canonical_toReal (ω : CanonicalTimeChangeSample)
    {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    (timeChangeKernel 1 canonicalLamB canonicalLamH canonicalJumpMeasure ω Δ).toReal =
      (if ω.1 then (1 : ℝ) else 2) * volume.real (diffSlice Δ) +
        (if ω.1 then (1 : ℝ) else 3) * volume.real (jumpSlice Δ) := by
  have hsplit := timeChangeKernel_eq_add (T := 1) (lamB := canonicalLamB) (lamH := canonicalLamH)
    (ν := canonicalJumpMeasure) (ω := ω)
    (by unfold canonicalLamB; exact measurable_const)
    (by unfold canonicalLamH; exact measurable_const)
  have hlam : ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun t ↦ ENNReal.ofReal (canonicalLamB t ω))) =
      ENNReal.ofReal (if ω.1 then 1 else 2) • (volume.restrict (Ioc 0 1)) := by
    unfold canonicalLamB; rw [withDensity_const]
  have hb_ne : timeChangeKernelB 1 canonicalLamB ω Δ ≠ ⊤ := by
    rw [timeChangeKernelB_eq_prod_dirac, hlam, Measure.prod_smul_left, smul_apply, smul_eq_mul,
      prod_restrict_Ioc_dirac_apply hΔ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_diffSlice_lt_top Δ).ne
  have hlamH : ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun t ↦ ENNReal.ofReal (canonicalLamH t ω))) =
      ENNReal.ofReal (if ω.1 then 1 else 3) • (volume.restrict (Ioc 0 1)) := by
    unfold canonicalLamH; rw [withDensity_const]
  have hdirac : canonicalJumpMeasure.restrict ({(0 : ℝ)}ᶜ) = Measure.dirac 1 := by
    ext s hs; simp only [canonicalJumpMeasure_def, Measure.restrict_apply hs, Measure.dirac_apply]
    by_cases h1 : (1 : ℝ) ∈ s <;> simp [h1]
  have hh_ne : timeChangeKernelH 1 canonicalLamH canonicalJumpMeasure ω Δ ≠ ⊤ := by
    rw [timeChangeKernelH_eq_prod_restrict, hlamH, hdirac, Measure.prod_smul_left, smul_apply,
      smul_eq_mul, prod_restrict_Ioc_dirac_apply hΔ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_jumpSlice_lt_top Δ).ne
  rw [hsplit, add_apply, ENNReal.toReal_add hb_ne hh_ne,
    timeChangeKernelB_canonical_toReal ω hΔ, timeChangeKernelH_canonical_toReal ω hΔ]

/-- For the canonical regime-switching time change, `timeChangeSigmaAlgebra` coincides with the
`σ`-algebra generated by the binary regime coordinate `ω.1 : Bool`. -/
theorem timeChangeSigmaAlgebra_canonical_eq :
    timeChangeSigmaAlgebra inferInstance 1 canonicalLamB canonicalLamH canonicalJumpMeasure =
      MeasurableSpace.comap Prod.fst inferInstance := by
  refine le_antisymm ?_ ?_
  · refine inf_le_right.trans (iSup₂_le fun Δ hΔ ↦ ?_)
    have hfactor : (fun ω : CanonicalTimeChangeSample ↦
        (timeChangeKernel 1 canonicalLamB canonicalLamH canonicalJumpMeasure ω Δ).toReal) =
        (fun b : Bool ↦ (timeChangeKernel 1 canonicalLamB canonicalLamH canonicalJumpMeasure
          ⟨b, fun _ ↦ 0, ⟨0, fun _ ↦ 0⟩, ⟨0, fun _ ↦ 0⟩⟩ Δ).toReal) ∘ Prod.fst := by
      ext ω
      simp only [Function.comp_apply, timeChangeKernel_canonical_toReal _ hΔ]
    rw [hfactor, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_from_top.comap_le)
  · rintro _ ⟨A, _, rfl⟩
    let Δ₀ : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}
    have hΔ₀ : MeasurableSet Δ₀ := measurableSet_Ioc.prod (measurableSet_singleton 0)
    have hdiff₀ : diffSlice Δ₀ = Ioc 0 1 := by ext t; simp [Δ₀, diffSlice]
    have hjump₀ : jumpSlice Δ₀ = ∅ := by ext t; simp [Δ₀, jumpSlice]
    let g : Bool → ℝ := fun b ↦ if b then 1 else 2
    have hginj : Function.Injective g := by
      intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp [g] at h ⊢
    have hker₀ : (fun ω : CanonicalTimeChangeSample ↦
        (timeChangeKernel 1 canonicalLamB canonicalLamH canonicalJumpMeasure ω Δ₀).toReal) =
        g ∘ Prod.fst := by
      ext ω; rw [timeChangeKernel_canonical_toReal ω hΔ₀, hdiff₀, hjump₀]; simp [g]
    refine ⟨measurable_fst MeasurableSet.of_discrete, ?_⟩
    rw [show Prod.fst ⁻¹' A = (fun ω : CanonicalTimeChangeSample ↦
        (timeChangeKernel 1 canonicalLamB canonicalLamH canonicalJumpMeasure ω Δ₀).toReal) ⁻¹'
          (g '' A) by rw [hker₀, Set.preimage_comp, hginj.preimage_image]]
    exact (le_iSup₂_of_le (f := fun Δ (_ : MeasurableSet Δ) ↦
      MeasurableSpace.comap (fun ω : CanonicalTimeChangeSample ↦
        (timeChangeKernel 1 canonicalLamB canonicalLamH canonicalJumpMeasure ω Δ).toReal)
        inferInstance) Δ₀ hΔ₀ le_rfl) _ ⟨g '' A, (Set.toFinite (g '' A)).measurableSet, rfl⟩

private lemma condExp_comap_fst_prod {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (P₁ : Measure Bool) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Bool × Ω₂ → ℂ} (hf : Integrable f (P₁.prod P₂)) :
    (P₁.prod P₂)[f | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P₁.prod P₂]
      fun ω ↦ ∫ z, f (ω.1, z) ∂P₂ := by
  let g : Bool × Ω₂ → ℂ := fun ω ↦ ∫ z, f (ω.1, z) ∂P₂
  have hg_int : Integrable g (P₁.prod P₂) := by
    have h1 : Integrable (fun b : Bool ↦ ∫ z, f (b, z) ∂P₂) ((P₁.prod P₂).map Prod.fst) := by
      rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]
      exact hf.integral_prod_left
    exact h1.comp_measurable measurable_fst
  let m₁ : MeasurableSpace (Bool × Ω₂) := MeasurableSpace.comap Prod.fst inferInstance
  have hg_meas : StronglyMeasurable[m₁] g := by
    change StronglyMeasurable[m₁] ((fun b : Bool ↦ ∫ z, f (b, z) ∂P₂) ∘ Prod.fst)
    exact (measurable_from_top.comp (comap_measurable Prod.fst)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hf
    (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
  rintro _ ⟨A, _, rfl⟩ _
  have hpre : Prod.fst ⁻¹' A = A ×ˢ (univ : Set Ω₂) := by ext ⟨b, z⟩; simp
  rw [hpre, setIntegral_prod _ hf.integrableOn, setIntegral_prod _ hg_int.integrableOn]
  refine setIntegral_congr_fun MeasurableSet.of_discrete fun b _ ↦ ?_
  dsimp only [g]
  rw [setIntegral_univ, setIntegral_univ, integral_const, probReal_univ, one_smul]

private lemma poissonPointCount_union {A B : Set ℝ} (hAB : Disjoint A B) (pt : ℕ × (ℕ → ℝ)) :
    poissonPointCount (A ∪ B) pt = poissonPointCount A pt + poissonPointCount B pt := by
  classical
  have hcard : ((Finset.range pt.1).filter (fun j ↦ pt.2 j ∈ A ∪ B)).card =
      ((Finset.range pt.1).filter (fun j ↦ pt.2 j ∈ A)).card +
        ((Finset.range pt.1).filter (fun j ↦ pt.2 j ∈ B)).card := by
    simp_rw [Set.mem_union, Finset.filter_or]
    exact Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦
      Set.disjoint_left.mp hAB h1 h2)
  unfold poissonPointCount
  convert congrArg (Nat.cast : ℕ → ℝ) hcard
  rw [Nat.cast_add]

/-- The canonical regime-switching random measure `canonicalTimeChangedMeasure` is a genuine
time-changed Lévy martingale random measure on `[0, 1] × ℝ` under `canonicalTimeChangeProb`. -/
theorem isTimeChangedLevyMeasure_canonical :
    IsTimeChangedLevyMeasure canonicalTimeChangeProb 1
      canonicalLamB canonicalLamH canonicalJumpMeasure canonicalTimeChangedMeasure where
  measurable_of_subset_Icc {t Δ} hΔ hsub _ := by
    rw [canonicalTimeChangedMeasure_eq_inter_Icc_min hΔ hsub]
    let Δ' := Δ ∩ (Icc 0 (min t 1) ×ˢ univ)
    have hΔ' : MeasurableSet Δ' := hΔ.inter (measurableSet_Icc.prod MeasurableSet.univ)
    have hsub' : Δ' ⊆ Icc 0 (min t 1) ×ˢ univ := inter_subset_right
    refine measurable_iff_comap_le.mpr
      (le_inf (measurable_canonicalTimeChangedMeasure Δ').comap_le ?_)
    exact le_iSup₂_of_le Δ' hΔ' (le_iSup (fun _ : Δ' ⊆ Icc 0 (min t 1) ×ˢ univ ↦
      MeasurableSpace.comap (canonicalTimeChangedMeasure Δ') inferInstance) hsub')
  ae_eq_restrict_horizon {Δ} hΔ _ := by
    have h1 : diffSlice Δ = diffSlice (Δ ∩ (Icc 0 1 ×ˢ univ)) := by
      ext s; simp only [diffSlice, mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_prod, mem_Icc,
        mem_univ, and_true]
      exact ⟨fun ⟨⟨hs0, hs1⟩, hmem⟩ ↦ ⟨⟨hs0, hs1⟩, hmem, hs0.le, hs1⟩,
        fun ⟨hs, hmem, _⟩ ↦ ⟨hs, hmem⟩⟩
    have h2 : jumpSlice Δ = jumpSlice (Δ ∩ (Icc 0 1 ×ˢ univ)) := by
      ext s; simp only [jumpSlice, mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_prod, mem_Icc,
        mem_univ, and_true]
      exact ⟨fun ⟨⟨hs0, hs1⟩, hmem⟩ ↦ ⟨⟨hs0, hs1⟩, hmem, hs0.le, hs1⟩,
        fun ⟨hs, hmem, _⟩ ↦ ⟨hs, hmem⟩⟩
    have hΔ' : MeasurableSet (Δ ∩ (Icc 0 1 ×ˢ univ)) :=
      hΔ.inter (measurableSet_Icc.prod MeasurableSet.univ)
    refine Filter.EventuallyEq.of_eq ?_
    ext ω
    rw [canonicalTimeChangedMeasure_of_measurableSet hΔ,
      canonicalTimeChangedMeasure_of_measurableSet hΔ', h1, h2]
  ae_add_of_disjoint {Δ₁ Δ₂} hΔ₁ hΔ₂ hdisj _ _ := by
    have hdiff_union : diffSlice (Δ₁ ∪ Δ₂) = diffSlice Δ₁ ∪ diffSlice Δ₂ := by
      ext s; simp [diffSlice, and_or_left]
    have hjump_union : jumpSlice (Δ₁ ∪ Δ₂) = jumpSlice Δ₁ ∪ jumpSlice Δ₂ := by
      ext s; simp [jumpSlice, and_or_left]
    have hdiff_disj : Disjoint (diffSlice Δ₁) (diffSlice Δ₂) :=
      Disjoint.mono inter_subset_right inter_subset_right <|
        Disjoint.preimage (fun t ↦ (t, (0 : ℝ))) hdisj
    have hjump_disj : Disjoint (jumpSlice Δ₁) (jumpSlice Δ₂) :=
      Disjoint.mono inter_subset_right inter_subset_right <|
        Disjoint.preimage (fun t ↦ (t, (1 : ℝ))) hdisj
    have h12 := measurableSet_diffSlice (hΔ₁.union hΔ₂)
    have hf12 := volume_diffSlice_lt_top (Δ₁ ∪ Δ₂)
    have h1 := measurableSet_diffSlice hΔ₁
    have hf1 := volume_diffSlice_lt_top Δ₁
    have h2 := measurableSet_diffSlice hΔ₂
    have hf2 := volume_diffSlice_lt_top Δ₂
    have hlp_eq : whiteNoiseFromLp (indicatorConstLp 2 h12 hf12.ne (1 : ℝ)) =
        whiteNoiseFromLp (indicatorConstLp 2 h1 hf1.ne 1) +
          whiteNoiseFromLp (indicatorConstLp 2 h2 hf2.ne 1) := by
      have hind : indicatorConstLp 2 h12 hf12.ne (1 : ℝ) =
          indicatorConstLp 2 h1 hf1.ne 1 + indicatorConstLp 2 h2 hf2.ne 1 := by
        simp only [hdiff_union]
        exact indicatorConstLp_disjoint_union h1 h2 hf1.ne hf2.ne hdiff_disj 1
      rw [hind, map_add]
    have hgauss_ae : canonicalGaussianWhiteNoise (diffSlice (Δ₁ ∪ Δ₂)) =ᵐ[gaussianSeqProb]
        fun ξ ↦ canonicalGaussianWhiteNoise (diffSlice Δ₁) ξ +
          canonicalGaussianWhiteNoise (diffSlice Δ₂) ξ := by
      filter_upwards [Lp.coeFn_add (whiteNoiseFromLp (indicatorConstLp 2 h1 hf1.ne 1))
        (whiteNoiseFromLp (indicatorConstLp 2 h2 hf2.ne 1))] with ξ hξ
      rw [canonicalGaussianWhiteNoise_of_mem h12 hf12, canonicalGaussianWhiteNoise_of_mem h1 hf1,
        canonicalGaussianWhiteNoise_of_mem h2 hf2, hlp_eq, hξ, Pi.add_apply]
    have hmp : MeasurePreserving (fun ω : CanonicalTimeChangeSample ↦ ω.2.1)
        canonicalTimeChangeProb gaussianSeqProb := by
      rw [canonicalTimeChangeProb]
      exact measurePreserving_fst.comp measurePreserving_snd
    have hpois_add : ∀ (r : ℝ) (pt : ℕ × (ℕ → ℝ)),
        compensatedPoissonCount r (jumpSlice (Δ₁ ∪ Δ₂)) pt =
          compensatedPoissonCount r (jumpSlice Δ₁) pt +
            compensatedPoissonCount r (jumpSlice Δ₂) pt := by
      intro r pt
      simp only [compensatedPoissonCount, hjump_union, poissonPointCount_union hjump_disj pt,
        measureReal_union hjump_disj (measurableSet_jumpSlice hΔ₂)
          (h₁ := (volume_jumpSlice_lt_top Δ₁).ne) (h₂ := (volume_jumpSlice_lt_top Δ₂).ne)]
      ring
    filter_upwards [hmp.quasiMeasurePreserving.ae hgauss_ae] with ω hω
    simp only [canonicalTimeChangedMeasure_of_measurableSet (hΔ₁.union hΔ₂),
      canonicalTimeChangedMeasure_of_measurableSet hΔ₁,
      canonicalTimeChangedMeasure_of_measurableSet hΔ₂, hω, hpois_add]
    split_ifs
    · linarith
    · rw [mul_add]; linarith
  condCharFun_eq {n} Δ hΔ _ hdisj u := by
    rw [timeChangeSigmaAlgebra_canonical_eq, canonicalTimeChangeProb]
    let P_rest := gaussianSeqProb.prod ((poissonProcessProb 1).prod (poissonProcessProb 3))
    let f : CanonicalTimeChangeSample → ℂ := fun ω ↦
      Complex.exp (Complex.I * ∑ k, (u k : ℂ) * (canonicalTimeChangedMeasure (Δ k) ω : ℂ))
    have hf_int : Integrable f (fairRegimeProb.prod P_rest) := by
      refine (integrable_const (1 : ℝ)).mono'
        (Complex.measurable_exp.comp (measurable_const.mul
          (Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.mul
            (Complex.measurable_ofReal.comp
              (measurable_canonicalTimeChangedMeasure (Δ k)))))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          have harg :
              (Complex.I * ∑ k, (u k : ℂ) * (canonicalTimeChangedMeasure (Δ k) ω : ℂ)) =
                ((∑ k, u k * canonicalTimeChangedMeasure (Δ k) ω : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          simp only [f, harg, Complex.norm_exp_ofReal_mul_I, le_rfl])
    filter_upwards [condExp_comap_fst_prod fairRegimeProb P_rest hf_int] with ω hω
    rw [hω]
    let fB : (ℕ → ℝ) → ℂ := fun ξ ↦
      Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
        (((if ω.1 then (1 : ℝ) else Real.sqrt 2) *
          canonicalGaussianWhiteNoise (diffSlice (Δ k)) ξ : ℝ) : ℂ))
    let fH : (ℕ × (ℕ → ℝ)) × (ℕ × (ℕ → ℝ)) → ℂ := fun pt ↦
      Complex.exp (Complex.I * ∑ k, (u k : ℂ) *
        ((if ω.1 then compensatedPoissonCount 1 (jumpSlice (Δ k)) pt.1
          else compensatedPoissonCount 3 (jumpSlice (Δ k)) pt.2 : ℝ) : ℂ))
    have hsplit_f : (fun z : (ℕ → ℝ) × (ℕ × (ℕ → ℝ)) × (ℕ × (ℕ → ℝ)) ↦ f (ω.1, z)) =
        fun z ↦ fB z.1 * fH z.2 := by
      ext z
      simp only [f, fB, fH, canonicalTimeChangedMeasure_of_measurableSet (hΔ _), ← Complex.exp_add]
      congr 1; push_cast
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit_f, integral_prod_mul]
    have hB_eval := integral_cexp_gaussianBranch Δ hΔ hdisj u ω.1
    have hH_eval : ∫ pt, fH pt ∂((poissonProcessProb 1).prod (poissonProcessProb 3)) =
        Complex.exp (∑ k, (Complex.exp (Complex.I * (u k : ℂ)) - 1 - Complex.I * (u k : ℂ)) *
          (((if ω.1 then (1 : ℝ) else 3) * volume.real (jumpSlice (Δ k)) : ℝ) : ℂ)) := by
      have hjump_disj : Pairwise (Disjoint on fun k ↦ jumpSlice (Δ k)) := fun i j hij ↦
        Disjoint.mono inter_subset_right inter_subset_right <|
          Disjoint.preimage (fun t ↦ (t, (1 : ℝ))) (hdisj hij)
      cases hb : ω.1
      · simp only [fH, hb, Bool.false_eq_true, ↓reduceIte]
        exact integral_cexp_poissonBranch_snd 1 3 (fun k ↦ jumpSlice (Δ k))
          (fun k ↦ measurableSet_jumpSlice (hΔ k)) (fun _ ↦ inter_subset_left) hjump_disj u
      · simp only [fH, hb, ↓reduceIte]
        exact integral_cexp_poissonBranch_fst 1 3 (fun k ↦ jumpSlice (Δ k))
          (fun k ↦ measurableSet_jumpSlice (hΔ k)) (fun _ ↦ inter_subset_left) hjump_disj u
    rw [hB_eval, hH_eval, ← Complex.exp_add]
    congr 1; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [timeChangeKernelB_canonical_toReal ω (hΔ k), timeChangeKernelH_canonical_toReal ω (hΔ k)]
    push_cast; ring

/-- The regime event `{ω | ω.1 = true}` is `timeChangeSigmaAlgebra`-measurable and has
non-trivial probability `1 / 2` under `canonicalTimeChangeProb`. -/
theorem exists_nonTrivial_timeChangeSigmaAlgebra :
    ∃ E : Set CanonicalTimeChangeSample,
      MeasurableSet[timeChangeSigmaAlgebra inferInstance 1
        canonicalLamB canonicalLamH canonicalJumpMeasure] E ∧
        0 < canonicalTimeChangeProb E ∧ canonicalTimeChangeProb E < 1 := by
  have hE : ({ω : CanonicalTimeChangeSample | ω.1 = true}) =
      ({true} : Set Bool) ×ˢ (univ : Set _) := by ext ω; simp
  have hprob : canonicalTimeChangeProb {ω : CanonicalTimeChangeSample | ω.1 = true} =
      ENNReal.ofReal (1 / 2) := by
    rw [canonicalTimeChangeProb, hE, Measure.prod_prod, measure_univ, mul_one, fairRegimeProb,
      bernoulliMeasure_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp) (by simp),
      ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    refine congrArg ENNReal.ofNNReal ?_
    ext; rfl
  refine ⟨{ω | ω.1 = true}, ?_, ?_, ?_⟩
  · rw [timeChangeSigmaAlgebra_canonical_eq]
    exact ⟨{true}, MeasurableSet.of_discrete, rfl⟩
  · rw [hprob]; norm_num
  · rw [hprob, ENNReal.ofReal_lt_one]; norm_num

/-- At `t = 0`, the raw random-measure filtration is strictly contained in the initially
enlarged filtration: `ℱ^μ_0 < 𝒢_0`. -/
theorem rawRandomMeasureFiltration_lt_initiallyEnlarged :
    rawRandomMeasureFiltration inferInstance 1 canonicalTimeChangedMeasure 0 <
      initiallyEnlargedMeasureFiltration inferInstance 1
        canonicalLamB canonicalLamH canonicalJumpMeasure canonicalTimeChangedMeasure 0 := by
  have hraw0 : rawRandomMeasureFiltration inferInstance 1 canonicalTimeChangedMeasure 0 = ⊥ := by
    refine le_antisymm ?_ bot_le
    refine inf_le_right.trans (iSup₂_le fun Δ _ ↦ iSup_le fun hsub ↦ ?_)
    rw [canonicalTimeChangedMeasure_eq_zero_of_subset_zero hsub]
    rintro _ ⟨s, _, rfl⟩
    by_cases hs : (0 : ℝ) ∈ s <;> simp [hs]
  rw [hraw0]
  refine lt_of_le_not_ge bot_le fun hle ↦ ?_
  obtain ⟨E, hEm, hpos, hlt1⟩ := exists_nonTrivial_timeChangeSigmaAlgebra
  have hE_bot : MeasurableSet[(⊥ : MeasurableSpace CanonicalTimeChangeSample)] E :=
    hle E (timeChangeSigmaAlgebra_le_initiallyEnlarged inferInstance 1
      canonicalLamB canonicalLamH canonicalJumpMeasure canonicalTimeChangedMeasure 0 E hEm)
  rcases MeasurableSpace.measurableSet_bot_iff.mp hE_bot with rfl | rfl
  · simp at hpos
  · simp [measure_univ] at hlt1

end Verification

end ProbabilityTheory
