module

public import PaperLib.Statistics.Estimation.Circular.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Kernel.Basic

import PaperLib.Statistics.Estimation.Circular.ChordalFourier
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized and Chordal Circular Energy Scores and Parseval Divergence

This module defines generalized circular energy scores (GCES) and the chordal circular energy
score on `[0, 2π)`, establishes their regularity, modular-wrap invariance, and Dirac point-mass
evaluations, and proves the Fourier–Parseval divergence identity and strict propriety of the
chordal circular energy score (`β = 1`):

1. **Generalized and chordal circular energy scores**: `PaperLib.Statistics.genCircEnergyScore`
   (`ES_{d, β}(P, θ)`), `PaperLib.Statistics.chordalCircEnergyScore` (`ES_c(P, θ)`), and expected
   scores `PaperLib.Statistics.expectedGenCircEnergyScore` and
   `PaperLib.Statistics.expectedChordalCircEnergyScore`, with uniform boundedness
   `|ES_{d_c, β}(P, θ)| ≤ (3 / 2) * 2 ^ β` for `β ≥ 0`, measurability for measures and
   `IsSFiniteKernel` conditional kernels, `circleWrap` pushforward invariance, and Dirac point-mass
   benchmark formulas.
2. **Parseval divergence and strict propriety at `β = 1`**: the double-integral Fourier series
   identity `PaperLib.Statistics.integral_integral_circularChordalDist_eq_tsum`, the bilateral and
   positive-frequency Parseval divergence identities
   `PaperLib.Statistics.expectedChordalCircEnergyScore_sub_self_eq_tsum_int` and
   `PaperLib.Statistics.expectedChordalCircEnergyScore_sub_self_eq_tsum_nat` in terms of
   `PaperLib.Statistics.circTrigMoment`, propriety
   `PaperLib.Statistics.chordalCircEnergyScore_proper`, and strict propriety
   `PaperLib.Statistics.chordalCircEnergyScore_strictlyProper` over probability measures on
   `PaperLib.Statistics.circleDomain`.

## Main declarations

- `PaperLib.Statistics.genCircEnergyScore`, `PaperLib.Statistics.chordalCircEnergyScore`,
  `PaperLib.Statistics.expectedGenCircEnergyScore`,
  `PaperLib.Statistics.expectedChordalCircEnergyScore`: generalized and chordal circular energy
  scores and expected scores.
- `PaperLib.Statistics.abs_genCircEnergyScore_circularChordalDist_le`,
  `PaperLib.Statistics.abs_chordalCircEnergyScore_le`,
  `PaperLib.Statistics.measurable_genCircEnergyScore`,
  `PaperLib.Statistics.measurable_chordalCircEnergyScore`,
  `PaperLib.Statistics.measurable_genCircEnergyScore_kernel`,
  `PaperLib.Statistics.measurable_expectedGenCircEnergyScore_kernel`: uniform bounds and
  measurability.
- `PaperLib.Statistics.genCircEnergyScore_circularChordalDist_map_circleWrap`,
  `PaperLib.Statistics.expectedGenCircEnergyScore_circularChordalDist_map_circleWrap`: invariance
  under modular wrapping onto `[0, 2π)`.
- `PaperLib.Statistics.integral_integral_circularChordalDist_eq_tsum`,
  `PaperLib.Statistics.expectedChordalCircEnergyScore_sub_self_eq_tsum_int`,
  `PaperLib.Statistics.expectedChordalCircEnergyScore_sub_self_eq_tsum_nat`: Fourier–Parseval
  divergence representations.
- `PaperLib.Statistics.chordalCircEnergyScore_proper`,
  `PaperLib.Statistics.chordalCircEnergyScore_strictlyProper`: propriety and strict propriety of
  the chordal circular energy score.
- `PaperLib.Statistics.genCircEnergyScore_dirac`,
  `PaperLib.Statistics.chordalCircEnergyScore_dirac`,
  `PaperLib.Statistics.expectedGenCircEnergyScore_dirac`,
  `PaperLib.Statistics.expectedChordalCircEnergyScore_dirac`,
  `PaperLib.Statistics.expectedChordalCircEnergyScore_dirac_zero_pi`: Dirac point-mass evaluations.

## References

- Tilmann Gneiting and Adrian E. Raftery, *Strictly Proper Scoring Rules, Prediction, and
  Estimation*, Journal of the American Statistical Association **102** (2007), no. 477, 359–378,
  doi:10.1198/016214506000001437.
- Kanti V. Mardia and Peter E. Jupp, *Directional Statistics*, Wiley, 1999,
  doi:10.1002/9780470316979.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace PaperLib.Statistics

/-! ### Generalized and Chordal Circular Energy Scores -/

/-- Generalized circular energy score (GCES) `ES_{d, β}(P, θ)` of a distribution `P` at `θ`. -/
def genCircEnergyScore (d : ℝ → ℝ → ℝ) (β : ℝ) (P : Measure ℝ) (θ : ℝ) : ℝ :=
  (∫ φ, d φ θ ^ β ∂P) - (1 / 2 : ℝ) * ∫ φ, ∫ φ', d φ φ' ^ β ∂P ∂P

/-- Unfolding lemma for `PaperLib.Statistics.genCircEnergyScore`. -/
theorem genCircEnergyScore_def (d : ℝ → ℝ → ℝ) (β : ℝ) (P : Measure ℝ) (θ : ℝ) :
    genCircEnergyScore d β P θ =
      (∫ φ, d φ θ ^ β ∂P) - (1 / 2 : ℝ) * ∫ φ, ∫ φ', d φ φ' ^ β ∂P ∂P := by
  rfl

/-- Chordal circular energy score `ES_c(P, θ) := ES_{d_c, 1}(P, θ)`. -/
def chordalCircEnergyScore (P : Measure ℝ) (θ : ℝ) : ℝ :=
  genCircEnergyScore circularChordalDist 1 P θ

/-- Unfolding lemma for `PaperLib.Statistics.chordalCircEnergyScore`. -/
theorem chordalCircEnergyScore_def (P : Measure ℝ) (θ : ℝ) :
    chordalCircEnergyScore P θ = genCircEnergyScore circularChordalDist 1 P θ := by
  rfl

/-- Integral representation of `PaperLib.Statistics.chordalCircEnergyScore`. -/
theorem chordalCircEnergyScore_eq_integral (P : Measure ℝ) (θ : ℝ) :
    chordalCircEnergyScore P θ =
      (∫ φ, circularChordalDist φ θ ∂P) -
        (1 / 2 : ℝ) * ∫ φ, ∫ φ', circularChordalDist φ φ' ∂P ∂P := by
  simp [chordalCircEnergyScore_def, genCircEnergyScore_def]

/-- Expected generalized circular energy score `S_{d, β}(P, Q) := ∫ ES_{d, β}(P, θ) dQ(θ)`. -/
def expectedGenCircEnergyScore (d : ℝ → ℝ → ℝ) (β : ℝ) (P Q : Measure ℝ) : ℝ :=
  ∫ θ, genCircEnergyScore d β P θ ∂Q

/-- Unfolding lemma for `PaperLib.Statistics.expectedGenCircEnergyScore`. -/
theorem expectedGenCircEnergyScore_def (d : ℝ → ℝ → ℝ) (β : ℝ) (P Q : Measure ℝ) :
    expectedGenCircEnergyScore d β P Q = ∫ θ, genCircEnergyScore d β P θ ∂Q := by
  rfl

/-- Expected chordal circular energy score `S_c(P, Q) := S_{d_c, 1}(P, Q)`. -/
def expectedChordalCircEnergyScore (P Q : Measure ℝ) : ℝ :=
  expectedGenCircEnergyScore circularChordalDist 1 P Q

/-- Unfolding lemma for `PaperLib.Statistics.expectedChordalCircEnergyScore`. -/
theorem expectedChordalCircEnergyScore_def (P Q : Measure ℝ) :
    expectedChordalCircEnergyScore P Q =
      expectedGenCircEnergyScore circularChordalDist 1 P Q := by
  rfl

/-- Integral representation of `PaperLib.Statistics.expectedChordalCircEnergyScore`. -/
theorem expectedChordalCircEnergyScore_eq_integral (P Q : Measure ℝ) :
    expectedChordalCircEnergyScore P Q = ∫ θ, chordalCircEnergyScore P θ ∂Q := by
  simp only [expectedChordalCircEnergyScore_def, expectedGenCircEnergyScore_def,
    chordalCircEnergyScore_def]

/-- For a probability measure `Q`, `expectedGenCircEnergyScore d β P Q` splits into cross and
self interaction integrals. -/
theorem expectedGenCircEnergyScore_eq_sub (d : ℝ → ℝ → ℝ) (β : ℝ) (P Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hint : Integrable (fun θ ↦ ∫ φ, d φ θ ^ β ∂P) Q) :
    expectedGenCircEnergyScore d β P Q =
      (∫ θ, ∫ φ, d φ θ ^ β ∂P ∂Q) - (1 / 2 : ℝ) * ∫ φ, ∫ φ', d φ φ' ^ β ∂P ∂P := by
  rw [expectedGenCircEnergyScore_def]
  simp_rw [genCircEnergyScore_def]
  rw [integral_sub hint (integrable_const _)]
  simp

/-! ### Boundedness, Measurability, and Modular Wrap Invariance -/

/-- Nonnegativity of `circularChordalDist φ θ ^ β`. -/
theorem circularChordalDist_rpow_nonneg (β φ θ : ℝ) :
    0 ≤ circularChordalDist φ θ ^ β :=
  Real.rpow_nonneg (circularChordalDist_nonneg φ θ) β

/-- Uniform upper bound `circularChordalDist φ θ ^ β ≤ 2 ^ β` for `0 ≤ β`. -/
theorem circularChordalDist_rpow_le {β : ℝ} (hβ : 0 ≤ β) (φ θ : ℝ) :
    circularChordalDist φ θ ^ β ≤ (2 : ℝ) ^ β :=
  Real.rpow_le_rpow (circularChordalDist_nonneg φ θ) (circularChordalDist_le_two φ θ) hβ

/-- Integrability of `φ ↦ circularChordalDist φ θ ^ β` under any finite measure for `0 ≤ β`. -/
theorem integrable_circularChordalDist_rpow (P : Measure ℝ) [IsFiniteMeasure P]
    {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    Integrable (fun φ ↦ circularChordalDist φ θ ^ β) P := by
  refine Integrable.of_bound ?_ ((2 : ℝ) ^ β) (ae_of_all P fun φ ↦ ?_)
  · exact ((measurable_circularChordalDist.comp
      (measurable_id.prodMk measurable_const)).pow_const β).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (circularChordalDist_rpow_nonneg β φ θ)]
    exact circularChordalDist_rpow_le hβ φ θ

/-- Integrability of `θ ↦ ∫ φ, circularChordalDist φ θ ^ β ∂P` under any finite measure `Q`
for `0 ≤ β`. -/
theorem integrable_integral_circularChordalDist_rpow (P Q : Measure ℝ)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun θ ↦ ∫ φ, circularChordalDist φ θ ^ β ∂P) Q := by
  refine Integrable.of_bound ?_ (P.real Set.univ * (2 : ℝ) ^ β) (ae_of_all Q fun θ ↦ ?_)
  · exact (StronglyMeasurable.integral_prod_right
      (f := fun θ φ ↦ circularChordalDist φ θ ^ β)
      ((measurable_circularChordalDist.comp
        (measurable_snd.prodMk measurable_fst)).pow_const
          β).stronglyMeasurable).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun φ ↦ circularChordalDist_rpow_nonneg β φ θ)]
    calc
      ∫ φ, circularChordalDist φ θ ^ β ∂P
        ≤ ∫ _ : ℝ, (2 : ℝ) ^ β ∂P :=
          integral_mono_of_nonneg (ae_of_all P fun φ ↦ circularChordalDist_rpow_nonneg β φ θ)
            (integrable_const _) (ae_of_all P fun φ ↦ circularChordalDist_rpow_le hβ φ θ)
      _ = P.real Set.univ * (2 : ℝ) ^ β := by simp [measureReal_def]

/-- Uniform bound `|genCircEnergyScore circularChordalDist β P θ| ≤ (3 / 2) * 2 ^ β` for `0 ≤ β`
and any probability measure `P`. -/
theorem abs_genCircEnergyScore_circularChordalDist_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    |genCircEnergyScore circularChordalDist β P θ| ≤ 3 / 2 * (2 : ℝ) ^ β := by
  rw [genCircEnergyScore_def]
  have hterm_right : ∀ ψ : ℝ, 0 ≤ ∫ φ, circularChordalDist φ ψ ^ β ∂P ∧
      ∫ φ, circularChordalDist φ ψ ^ β ∂P ≤ (2 : ℝ) ^ β := by
    intro ψ
    refine ⟨integral_nonneg fun φ ↦ circularChordalDist_rpow_nonneg β φ ψ, ?_⟩
    calc
      ∫ φ, circularChordalDist φ ψ ^ β ∂P
        ≤ ∫ _ : ℝ, (2 : ℝ) ^ β ∂P :=
          integral_mono_of_nonneg (ae_of_all P fun φ ↦ circularChordalDist_rpow_nonneg β φ ψ)
            (integrable_const _) (ae_of_all P fun φ ↦ circularChordalDist_rpow_le hβ φ ψ)
      _ = (2 : ℝ) ^ β := by simp
  have hterm_left : ∀ ψ : ℝ, 0 ≤ ∫ φ', circularChordalDist ψ φ' ^ β ∂P ∧
      ∫ φ', circularChordalDist ψ φ' ^ β ∂P ≤ (2 : ℝ) ^ β := by
    intro ψ
    simp_rw [circularChordalDist_comm ψ]
    exact hterm_right ψ
  have h1 := hterm_right θ
  have h2_nonneg : 0 ≤ ∫ φ, ∫ φ', circularChordalDist φ φ' ^ β ∂P ∂P :=
    integral_nonneg fun φ ↦ (hterm_left φ).1
  have h2_le : ∫ φ, ∫ φ', circularChordalDist φ φ' ^ β ∂P ∂P ≤ (2 : ℝ) ^ β := by
    calc
      ∫ φ, ∫ φ', circularChordalDist φ φ' ^ β ∂P ∂P
        ≤ ∫ _ : ℝ, (2 : ℝ) ^ β ∂P :=
          integral_mono_of_nonneg (ae_of_all P fun φ ↦ (hterm_left φ).1)
            (integrable_const _) (ae_of_all P fun φ ↦ (hterm_left φ).2)
      _ = (2 : ℝ) ^ β := by simp
  rw [abs_le]
  constructor <;> linarith

/-- Uniform bound `|chordalCircEnergyScore P θ| ≤ 3` for any probability measure `P`. -/
theorem abs_chordalCircEnergyScore_le (P : Measure ℝ) [IsProbabilityMeasure P] (θ : ℝ) :
    |chordalCircEnergyScore P θ| ≤ 3 := by
  rw [chordalCircEnergyScore_def]
  simpa using abs_genCircEnergyScore_circularChordalDist_le P zero_le_one θ

/-- Uniform bound `|expectedGenCircEnergyScore circularChordalDist β P Q| ≤ (3 / 2) * 2 ^ β` for
`0 ≤ β` and probability measures `P, Q`. -/
theorem abs_expectedGenCircEnergyScore_circularChordalDist_le (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {β : ℝ} (hβ : 0 ≤ β) :
    |expectedGenCircEnergyScore circularChordalDist β P Q| ≤ 3 / 2 * (2 : ℝ) ^ β := by
  rw [expectedGenCircEnergyScore_def]
  calc
    |∫ θ, genCircEnergyScore circularChordalDist β P θ ∂Q|
      ≤ ∫ θ, |genCircEnergyScore circularChordalDist β P θ| ∂Q :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, 3 / 2 * (2 : ℝ) ^ β ∂Q :=
        integral_mono_of_nonneg (ae_of_all Q fun _ ↦ abs_nonneg _) (integrable_const _)
          (ae_of_all Q fun θ ↦ abs_genCircEnergyScore_circularChordalDist_le P hβ θ)
    _ = 3 / 2 * (2 : ℝ) ^ β := by simp

/-- Uniform bound `|expectedChordalCircEnergyScore P Q| ≤ 3` for probability measures `P, Q`. -/
theorem abs_expectedChordalCircEnergyScore_le (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    |expectedChordalCircEnergyScore P Q| ≤ 3 := by
  rw [expectedChordalCircEnergyScore_def]
  simpa using abs_expectedGenCircEnergyScore_circularChordalDist_le P Q zero_le_one

/-- Measurability of `θ ↦ genCircEnergyScore d β P θ` for any jointly measurable kernel `d` and
s-finite measure `P`. -/
theorem measurable_genCircEnergyScore {d : ℝ → ℝ → ℝ}
    (hd : Measurable (fun p : ℝ × ℝ ↦ d p.1 p.2)) (β : ℝ) (P : Measure ℝ) [SFinite P] :
    Measurable (genCircEnergyScore d β P) := by
  have h1 : StronglyMeasurable (fun θ : ℝ ↦ ∫ φ, d φ θ ^ β ∂P) :=
    StronglyMeasurable.integral_prod_right (f := fun θ φ ↦ d φ θ ^ β)
      ((hd.comp (measurable_snd.prodMk measurable_fst)).pow_const β).stronglyMeasurable
  exact h1.measurable.sub_const _

/-- Measurability of `θ ↦ chordalCircEnergyScore P θ` for an s-finite measure `P`. -/
@[fun_prop]
theorem measurable_chordalCircEnergyScore (P : Measure ℝ) [SFinite P] :
    Measurable (chordalCircEnergyScore P) :=
  measurable_genCircEnergyScore measurable_circularChordalDist 1 P

/-- Joint measurability of `(x, θ) ↦ genCircEnergyScore d β (P x) θ` for an s-finite kernel
`P`. -/
theorem measurable_genCircEnergyScore_kernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d : ℝ → ℝ → ℝ} (hd : Measurable (fun p : ℝ × ℝ ↦ d p.1 p.2))
    (β : ℝ) (P : ProbabilityTheory.Kernel 𝒳 ℝ) [ProbabilityTheory.IsSFiniteKernel P] :
    Measurable (fun z : 𝒳 × ℝ ↦ genCircEnergyScore d β (P z.1) z.2) := by
  let Pfst : ProbabilityTheory.Kernel (𝒳 × ℝ) ℝ := P.comap Prod.fst measurable_fst
  have : ProbabilityTheory.IsSFiniteKernel Pfst := inferInstance
  have h1 : StronglyMeasurable (fun z : 𝒳 × ℝ ↦ ∫ φ, d φ z.2 ^ β ∂(P z.1)) := by
    have hsm : StronglyMeasurable (fun z : 𝒳 × ℝ ↦ ∫ φ, d φ z.2 ^ β ∂(Pfst z)) :=
      StronglyMeasurable.integral_kernel_prod_right (κ := Pfst)
        (f := fun (z : 𝒳 × ℝ) (φ : ℝ) ↦ d φ z.2 ^ β)
        ((hd.comp (measurable_snd.prodMk
          (measurable_snd.comp measurable_fst))).pow_const β).stronglyMeasurable
    simpa [Pfst, ProbabilityTheory.Kernel.comap_apply] using hsm
  have hinner : StronglyMeasurable (fun p : 𝒳 × ℝ ↦ ∫ φ', d p.2 φ' ^ β ∂(P p.1)) := by
    have hsm : StronglyMeasurable (fun p : 𝒳 × ℝ ↦ ∫ φ', d p.2 φ' ^ β ∂(Pfst p)) :=
      StronglyMeasurable.integral_kernel_prod_right (κ := Pfst)
        (f := fun (p : 𝒳 × ℝ) (φ' : ℝ) ↦ d p.2 φ' ^ β)
        ((hd.comp ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd)).pow_const β).stronglyMeasurable
    simpa [Pfst, ProbabilityTheory.Kernel.comap_apply] using hsm
  have h2 : StronglyMeasurable (fun x : 𝒳 ↦ ∫ φ, (∫ φ', d φ φ' ^ β ∂(P x)) ∂(P x)) :=
    StronglyMeasurable.integral_kernel_prod_right (κ := P)
      (f := fun (x : 𝒳) (φ : ℝ) ↦ ∫ φ', d φ φ' ^ β ∂(P x)) hinner
  exact h1.measurable.sub (measurable_const.mul (h2.measurable.comp measurable_fst))

/-- Joint measurability of `(x, θ) ↦ genCircEnergyScore circularChordalDist β (P x) θ`. -/
@[fun_prop]
theorem measurable_genCircEnergyScore_circularChordalDist_kernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (β : ℝ) (P : ProbabilityTheory.Kernel 𝒳 ℝ) [ProbabilityTheory.IsSFiniteKernel P] :
    Measurable (fun z : 𝒳 × ℝ ↦ genCircEnergyScore circularChordalDist β (P z.1) z.2) :=
  measurable_genCircEnergyScore_kernel measurable_circularChordalDist β P

/-- Measurability of `x ↦ expectedGenCircEnergyScore d β (P x) (Q x)` for s-finite kernels
`P, Q`. -/
theorem measurable_expectedGenCircEnergyScore_kernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d : ℝ → ℝ → ℝ} (hd : Measurable (fun p : ℝ × ℝ ↦ d p.1 p.2))
    (β : ℝ) (P Q : ProbabilityTheory.Kernel 𝒳 ℝ)
    [ProbabilityTheory.IsSFiniteKernel P] [ProbabilityTheory.IsSFiniteKernel Q] :
    Measurable (fun x : 𝒳 ↦ expectedGenCircEnergyScore d β (P x) (Q x)) := by
  simp_rw [expectedGenCircEnergyScore_def]
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := Q)
    (f := fun (x : 𝒳) (θ : ℝ) ↦ genCircEnergyScore d β (P x) θ)
    (measurable_genCircEnergyScore_kernel hd β P).stronglyMeasurable).measurable

/-- Measurability of `x ↦ expectedGenCircEnergyScore circularChordalDist β (P x) (Q x)`. -/
@[fun_prop]
theorem measurable_expectedGenCircEnergyScore_circularChordalDist_kernel
    {𝒳 : Type*} [MeasurableSpace 𝒳] (β : ℝ) (P Q : ProbabilityTheory.Kernel 𝒳 ℝ)
    [ProbabilityTheory.IsSFiniteKernel P] [ProbabilityTheory.IsSFiniteKernel Q] :
    Measurable (fun x : 𝒳 ↦ expectedGenCircEnergyScore circularChordalDist β (P x) (Q x)) :=
  measurable_expectedGenCircEnergyScore_kernel measurable_circularChordalDist β P Q

/-- Pushing a finite measure `P` forward by `circleWrap` leaves
`genCircEnergyScore circularChordalDist β P θ` unchanged. -/
theorem genCircEnergyScore_circularChordalDist_map_circleWrap (β : ℝ) (P : Measure ℝ)
    [IsFiniteMeasure P] (θ : ℝ) :
    genCircEnergyScore circularChordalDist β (P.map circleWrap) θ =
      genCircEnergyScore circularChordalDist β P θ := by
  have : IsFiniteMeasure (P.map circleWrap) := Measure.isFiniteMeasure_map P circleWrap
  have hwrap : ∀ a b : ℝ, circularChordalDist (circleWrap a) b = circularChordalDist a b := by
    intro a b
    rw [circularChordalDist_def, circularChordalDist_def, circleEmbed_circleWrap]
  have hwrap2 : ∀ a b : ℝ, circularChordalDist a (circleWrap b) = circularChordalDist a b := by
    intro a b
    rw [circularChordalDist_def, circularChordalDist_def, circleEmbed_circleWrap]
  have hmeas_w : AEMeasurable circleWrap P := measurable_circleWrap.aemeasurable
  have hI1 : ∀ ψ : ℝ, (∫ φ, circularChordalDist φ ψ ^ β ∂(P.map circleWrap)) =
      ∫ φ, circularChordalDist φ ψ ^ β ∂P := by
    intro ψ
    have hf : AEStronglyMeasurable (fun φ ↦ circularChordalDist φ ψ ^ β) (P.map circleWrap) :=
      ((measurable_circularChordalDist.comp
        (measurable_id.prodMk measurable_const)).pow_const β).aestronglyMeasurable
    rw [integral_map hmeas_w hf]
    simp_rw [hwrap]
  rw [genCircEnergyScore_def, genCircEnergyScore_def, hI1 θ]
  congr 2
  have hg : AEStronglyMeasurable
      (fun φ ↦ ∫ φ', circularChordalDist φ φ' ^ β ∂(P.map circleWrap)) (P.map circleWrap) :=
    (StronglyMeasurable.integral_prod_right
      (f := fun φ φ' ↦ circularChordalDist φ φ' ^ β)
      (measurable_circularChordalDist.pow_const β).stronglyMeasurable).aestronglyMeasurable
  rw [integral_map hmeas_w hg]
  refine integral_congr_ae (ae_of_all P fun φ ↦ ?_)
  dsimp only
  have hf2 : AEStronglyMeasurable (fun φ' ↦ circularChordalDist (circleWrap φ) φ' ^ β)
      (P.map circleWrap) :=
    ((measurable_circularChordalDist.comp
      (measurable_const.prodMk measurable_id)).pow_const β).aestronglyMeasurable
  rw [integral_map hmeas_w hf2]
  simp_rw [hwrap, hwrap2]

/-- Pushing `P` and `Q` forward by `circleWrap` leaves
`expectedGenCircEnergyScore circularChordalDist β P Q` unchanged for finite `P`. -/
theorem expectedGenCircEnergyScore_circularChordalDist_map_circleWrap
    (β : ℝ) (P Q : Measure ℝ) [IsFiniteMeasure P] :
    expectedGenCircEnergyScore circularChordalDist β (P.map circleWrap) (Q.map circleWrap) =
      expectedGenCircEnergyScore circularChordalDist β P Q := by
  have : IsFiniteMeasure (P.map circleWrap) := Measure.isFiniteMeasure_map P circleWrap
  rw [expectedGenCircEnergyScore_def, expectedGenCircEnergyScore_def]
  have hf : AEStronglyMeasurable
      (fun θ ↦ genCircEnergyScore circularChordalDist β (P.map circleWrap) θ)
      (Q.map circleWrap) :=
    (measurable_genCircEnergyScore measurable_circularChordalDist β _).aestronglyMeasurable
  rw [integral_map measurable_circleWrap.aemeasurable hf]
  refine integral_congr_ae (ae_of_all Q fun θ ↦ ?_)
  dsimp only
  rw [genCircEnergyScore_circularChordalDist_map_circleWrap]
  have hwrap2 : ∀ a b : ℝ, circularChordalDist a (circleWrap b) = circularChordalDist a b := by
    intro a b
    rw [circularChordalDist_def, circularChordalDist_def, circleEmbed_circleWrap]
  simp_rw [genCircEnergyScore_def, hwrap2]

/-! ### Parseval Divergence Identity and Strict Propriety for `β = 1` -/

private def chordalFourierCoeff (r : ℤ) : ℝ :=
  -4 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))

private lemma summable_chordalFourierCoeff : Summable chordalFourierCoeff := by
  have h := (hasSum_circularChordalDist_cos 0 0).summable
  refine h.congr fun r ↦ ?_
  simp [chordalFourierCoeff]

private lemma norm_circTrigMoment_sub_sq_le_four (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (r : ℤ) :
    ‖circTrigMoment P r - circTrigMoment Q r‖ ^ 2 ≤ 4 := by
  have h12 : ‖circTrigMoment P r - circTrigMoment Q r‖ ≤ 2 := by
    calc
      ‖circTrigMoment P r - circTrigMoment Q r‖
        ≤ ‖circTrigMoment P r‖ + ‖circTrigMoment Q r‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (by simpa using norm_circTrigMoment_le P r)
          (by simpa using norm_circTrigMoment_le Q r)
      _ = 2 := by norm_num
  nlinarith [norm_nonneg (circTrigMoment P r - circTrigMoment Q r)]

private lemma integrable_uncurry_circularChordalDist (P Q : Measure ℝ)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Integrable (Function.uncurry circularChordalDist) (P.prod Q) := by
  refine Integrable.of_bound measurable_circularChordalDist.aestronglyMeasurable 2
    (ae_of_all (P.prod Q) fun p ↦ ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg (circularChordalDist_nonneg p.1 p.2)]
  exact circularChordalDist_le_two p.1 p.2

/-- Fourier–Parseval representation of the double integral `∫∫ circularChordalDist θ₁ θ₂ dQ dP`
for any two probability measures `P, Q` on `ℝ`. -/
theorem integral_integral_circularChordalDist_eq_tsum (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∫ θ₁, ∫ θ₂, circularChordalDist θ₁ θ₂ ∂Q ∂P) =
      ∑' r : ℤ, (-4 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))) *
        (circTrigMoment P r * star (circTrigMoment Q r)).re := by
  let F : ℤ → ℝ × ℝ → ℂ := fun r p ↦
    ((chordalFourierCoeff r : ℝ) : ℂ) * Complex.exp (Complex.I * r * (p.1 - p.2))
  have hnorm_pt : ∀ (r : ℤ) (p : ℝ × ℝ), ‖F r p‖ = |chordalFourierCoeff r| := by
    intro r p
    have hmul : Complex.I * (r : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ)) =
        (((r : ℝ) * (p.1 - p.2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hmul, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hF_int : ∀ r : ℤ, Integrable (F r) (P.prod Q) := fun r ↦
    Integrable.of_bound (by fun_prop : Continuous (F r)).aestronglyMeasurable
      |chordalFourierCoeff r| (ae_of_all (P.prod Q) fun p ↦ (hnorm_pt r p).le)
  have hF_sum : Summable (fun r : ℤ ↦ ∫ p, ‖F r p‖ ∂(P.prod Q)) := by
    have hnorm : ∀ r : ℤ, ∫ p, ‖F r p‖ ∂(P.prod Q) = |chordalFourierCoeff r| := by
      intro r
      simp_rw [hnorm_pt r, integral_const]
      simp
    simp_rw [hnorm]
    exact summable_chordalFourierCoeff.abs
  have hfubini := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hsum_pt : (fun p : ℝ × ℝ ↦ ∑' r : ℤ, F r p) =
      fun p : ℝ × ℝ ↦ ((circularChordalDist p.1 p.2 : ℝ) : ℂ) := by
    ext p
    exact (hasSum_circularChordalDist_complex p.1 p.2).tsum_eq
  rw [hsum_pt] at hfubini
  have hlhs : (∫ p : ℝ × ℝ, ((circularChordalDist p.1 p.2 : ℝ) : ℂ) ∂(P.prod Q)) =
      ((∫ θ₁, ∫ θ₂, circularChordalDist θ₁ θ₂ ∂Q ∂P : ℝ) : ℂ) :=
    (integral_ofReal (f := Function.uncurry circularChordalDist)).trans
      (congr_arg Complex.ofReal (integral_prod _ (integrable_uncurry_circularChordalDist P Q)))
  have hrhs : ∀ r : ℤ, (∫ p : ℝ × ℝ, F r p ∂(P.prod Q)) =
      ((chordalFourierCoeff r : ℝ) : ℂ) * (circTrigMoment P r * star (circTrigMoment Q r)) := by
    intro r
    have hsplit : F r = fun p : ℝ × ℝ ↦
        ((chordalFourierCoeff r : ℝ) : ℂ) * (Complex.exp (Complex.I * r * p.1) *
          star (Complex.exp (Complex.I * r * p.2))) := by
      ext p
      dsimp only [F]
      have hstar : star (Complex.exp (Complex.I * r * p.2)) =
          Complex.exp (-Complex.I * r * p.2) := by
        rw [RCLike.star_def, ← Complex.exp_conj]
        congr 1
        simp
      rw [hstar, ← Complex.exp_add]
      congr 2
      ring
    rw [hsplit, integral_const_mul,
      integral_prod_mul (fun θ₁ : ℝ ↦ Complex.exp (Complex.I * r * θ₁))
        (fun θ₂ : ℝ ↦ star (Complex.exp (Complex.I * r * θ₂)))]
    congr 1
    simp only [RCLike.star_def, integral_conj, ← circTrigMoment_def]
  simp_rw [hrhs] at hfubini
  rw [hlhs] at hfubini
  have hre := congr_arg Complex.re hfubini.symm
  rw [Complex.ofReal_re] at hre
  have hsum_term : Summable
      (fun r : ℤ ↦ ((chordalFourierCoeff r : ℝ) : ℂ) *
        (circTrigMoment P r * star (circTrigMoment Q r))) := by
    refine Summable.of_norm_bounded summable_chordalFourierCoeff.abs fun r ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_star]
    have hP1 : ‖circTrigMoment P r‖ ≤ 1 := by simpa using norm_circTrigMoment_le P r
    have hQ1 : ‖circTrigMoment Q r‖ ≤ 1 := by simpa using norm_circTrigMoment_le Q r
    have h12 : ‖circTrigMoment P r‖ * ‖circTrigMoment Q r‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hP1 (norm_nonneg _)).trans (by linarith)
    exact mul_le_of_le_one_right (abs_nonneg _) h12
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_term] at hre
  refine hre.trans (tsum_congr fun r ↦ ?_)
  rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  rfl

/-- Parseval divergence identity over `ℤ` for the chordal circular energy score:
`S_c(P, Q) - S_c(Q, Q) = ∑' r : ℤ, (2 / (π (4 r² - 1))) * ‖ψ_P(r) - ψ_Q(r)‖²`. -/
theorem expectedChordalCircEnergyScore_sub_self_eq_tsum_int (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    expectedChordalCircEnergyScore P Q - expectedChordalCircEnergyScore Q Q =
      ∑' r : ℤ, (2 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))) *
        ‖circTrigMoment P r - circTrigMoment Q r‖ ^ 2 := by
  have hint_P : Integrable (fun θ ↦ ∫ φ, circularChordalDist φ θ ^ (1 : ℝ) ∂P) Q :=
    integrable_integral_circularChordalDist_rpow P Q zero_le_one
  have hint_Q : Integrable (fun θ ↦ ∫ φ, circularChordalDist φ θ ^ (1 : ℝ) ∂Q) Q :=
    integrable_integral_circularChordalDist_rpow Q Q zero_le_one
  rw [expectedChordalCircEnergyScore_def, expectedChordalCircEnergyScore_def,
    expectedGenCircEnergyScore_eq_sub _ _ P Q hint_P,
    expectedGenCircEnergyScore_eq_sub _ _ Q Q hint_Q]
  simp only [Real.rpow_one]
  have hswap : (∫ θ, ∫ φ, circularChordalDist φ θ ∂P ∂Q) =
      ∫ φ, ∫ θ, circularChordalDist φ θ ∂Q ∂P :=
    (integral_integral_swap (integrable_uncurry_circularChordalDist P Q)).symm
  have hQswap : (∫ θ, ∫ φ, circularChordalDist φ θ ∂Q ∂Q) =
      ∫ θ, ∫ φ, circularChordalDist θ φ ∂Q ∂Q :=
    (integral_integral_swap (integrable_uncurry_circularChordalDist Q Q)).symm
  rw [hswap, hQswap, integral_integral_circularChordalDist_eq_tsum P Q,
    integral_integral_circularChordalDist_eq_tsum P P,
    integral_integral_circularChordalDist_eq_tsum Q Q]
  have halg : ∀ x y z : ℝ, x - 1 / 2 * y - (z - 1 / 2 * z) = x - 1 / 2 * y - 1 / 2 * z :=
    fun x y z ↦ by ring
  rw [halg]
  have hsum : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Summable (fun r : ℤ ↦ (-4 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))) *
        (circTrigMoment μ r * star (circTrigMoment ν r)).re) := by
    intro μ ν _ _
    refine Summable.of_norm_bounded summable_chordalFourierCoeff.abs fun r ↦ ?_
    rw [norm_mul, Real.norm_eq_abs]
    have hμ1 : ‖circTrigMoment μ r‖ ≤ 1 := by simpa using norm_circTrigMoment_le μ r
    have hν1 : ‖circTrigMoment ν r‖ ≤ 1 := by simpa using norm_circTrigMoment_le ν r
    have hre_le : |(circTrigMoment μ r * star (circTrigMoment ν r)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans <| by
        rw [norm_mul, norm_star]
        exact (mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)).trans (by linarith)
    exact mul_le_of_le_one_right (abs_nonneg _) hre_le
  have hPQ := hsum P Q
  have hPP := (hsum P P).mul_left (1 / 2 : ℝ)
  have hQQ := (hsum Q Q).mul_left (1 / 2 : ℝ)
  rw [← tsum_mul_left, ← tsum_mul_left, ← hPQ.tsum_sub hPP, ← (hPQ.sub hPP).tsum_sub hQQ]
  refine tsum_congr fun r ↦ ?_
  set a := circTrigMoment P r
  set b := circTrigMoment Q r
  have ha : (a * star a).re = ‖a‖ ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hb : (b * star b).re = ‖b‖ ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hab : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (a * star b).re + ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real]
    simp
    ring
  rw [ha, hb, hab]
  ring

private lemma tsum_even_int_eq_zero_add_two_mul {f : ℤ → ℝ}
    (hf_even : ∀ r : ℤ, f (-r) = f r) (hf_sum : Summable f) :
    (∑' r : ℤ, f r) = f 0 + 2 * ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hf_sum, ← tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ ↦ f n)]
  simp [two_mul]

/-- Positive-frequency cosine Parseval divergence identity for the chordal circular energy score:
`S_c(P, Q) - S_c(Q, Q) = (4 / π) * ∑' k : ℕ, ‖ψ_P(k + 1) - ψ_Q(k + 1)‖² / (4 (k + 1)² - 1)`. -/
theorem expectedChordalCircEnergyScore_sub_self_eq_tsum_nat (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    expectedChordalCircEnergyScore P Q - expectedChordalCircEnergyScore Q Q =
      (4 / Real.pi) * ∑' k : ℕ,
        ‖circTrigMoment P (k + 1) - circTrigMoment Q (k + 1)‖ ^ 2 /
          (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by
  rw [expectedChordalCircEnergyScore_sub_self_eq_tsum_int P Q]
  have hsum : Summable (fun r : ℤ ↦ (2 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))) *
      ‖circTrigMoment P r - circTrigMoment Q r‖ ^ 2) := by
    refine Summable.of_norm_bounded (summable_chordalFourierCoeff.abs.mul_left 2) fun r ↦ ?_
    have hcoeff : |(2 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1)))| =
        (1 / 2 : ℝ) * |chordalFourierCoeff r| := by
      have h1 : (2 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))) =
          -(1 / 2 : ℝ) * chordalFourierCoeff r := by
        simp only [chordalFourierCoeff]
        ring
      rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num)]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), hcoeff]
    nlinarith [norm_circTrigMoment_sub_sq_le_four P Q r, abs_nonneg (chordalFourierCoeff r)]
  have heven : ∀ r : ℤ,
      (2 / (Real.pi * (4 * ((-r : ℤ) : ℝ) ^ 2 - 1))) *
        ‖circTrigMoment P (-r) - circTrigMoment Q (-r)‖ ^ 2 =
      (2 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))) *
        ‖circTrigMoment P r - circTrigMoment Q r‖ ^ 2 := by
    intro r
    rw [circTrigMoment_neg P r, circTrigMoment_neg Q r, ← star_sub, norm_star]
    push_cast
    rw [neg_sq]
  rw [tsum_even_int_eq_zero_add_two_mul heven hsum]
  have h0 : (2 / (Real.pi * (4 * ((0 : ℤ) : ℝ) ^ 2 - 1))) *
      ‖circTrigMoment P 0 - circTrigMoment Q 0‖ ^ 2 = 0 := by
    simp
  rw [h0, zero_add]
  have hterm : (fun k : ℕ ↦
      (2 / (Real.pi * (4 * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 - 1))) *
        ‖circTrigMoment P ((k + 1 : ℕ) : ℤ) - circTrigMoment Q ((k + 1 : ℕ) : ℤ)‖ ^ 2) =
      fun k : ℕ ↦ (2 / Real.pi) *
        (‖circTrigMoment P (k + 1) - circTrigMoment Q (k + 1)‖ ^ 2 /
          (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    ext k
    simp only [Int.cast_natCast, div_eq_mul_inv, mul_inv]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  ring

/-- Propriety of the chordal circular energy score `chordalCircEnergyScore` (`β = 1`):
`S_c(Q, Q) ≤ S_c(P, Q)` for all probability measures `P, Q`. -/
theorem chordalCircEnergyScore_proper (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    expectedChordalCircEnergyScore Q Q ≤ expectedChordalCircEnergyScore P Q := by
  rw [← sub_nonneg, expectedChordalCircEnergyScore_sub_self_eq_tsum_nat P Q]
  refine mul_nonneg (by positivity) (tsum_nonneg fun k ↦ div_nonneg (sq_nonneg _) ?_)
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith

/-- Strict propriety of the chordal circular energy score `chordalCircEnergyScore` (`β = 1`) over
Borel probability measures on `[0, 2π)`: `S_c(P, Q) = S_c(Q, Q) ↔ P = Q`. -/
theorem chordalCircEnergyScore_strictlyProper {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P circleDomainᶜ = 0) (hQ : Q circleDomainᶜ = 0) :
    expectedChordalCircEnergyScore P Q = expectedChordalCircEnergyScore Q Q ↔ P = Q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [← sub_eq_zero, expectedChordalCircEnergyScore_sub_self_eq_tsum_nat P Q, mul_eq_zero] at heq
  have hpi_ne : (4 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  have htsum : ∑' k : ℕ, ‖circTrigMoment P (k + 1) - circTrigMoment Q (k + 1)‖ ^ 2 /
      (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) = 0 := heq.resolve_left hpi_ne
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ ‖circTrigMoment P (k + 1) - circTrigMoment Q (k + 1)‖ ^ 2 /
      (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by
    intro k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact div_nonneg (sq_nonneg _) (by nlinarith)
  have hsum_nat : Summable (fun k : ℕ ↦
      ‖circTrigMoment P (k + 1) - circTrigMoment Q (k + 1)‖ ^ 2 /
        (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    have h1 : Summable (fun k : ℕ ↦ |chordalFourierCoeff ((k + 1 : ℕ) : ℤ)|) :=
      (summable_chordalFourierCoeff.abs.comp_injective Nat.cast_injective).comp_injective
        Nat.succ_injective
    refine Summable.of_nonneg_of_le hterm_nonneg (fun k ↦ ?_) (h1.mul_left Real.pi)
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hden : 0 < 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hcoeff : Real.pi * |chordalFourierCoeff ((k + 1 : ℕ) : ℤ)| =
        4 * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)⁻¹ := by
      have hneg : chordalFourierCoeff ((k + 1 : ℕ) : ℤ) =
          -(4 / (Real.pi * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
        simp only [chordalFourierCoeff, Int.cast_natCast]
        ring
      rw [hneg, abs_neg, abs_of_pos (by positivity)]
      field_simp [Real.pi_ne_zero, hden.ne']
    rw [hcoeff, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (norm_circTrigMoment_sub_sq_le_four P Q (k + 1)) (inv_nonneg.mpr hden.le)
  have hzero : ∀ k : ℕ, ‖circTrigMoment P (k + 1) - circTrigMoment Q (k + 1)‖ ^ 2 /
      (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) = 0 := fun k ↦
    le_antisymm ((hsum_nat.le_tsum k fun j _ ↦ hterm_nonneg j).trans htsum.le) (hterm_nonneg k)
  have hmom : ∀ r : ℤ, circTrigMoment P r = circTrigMoment Q r := by
    intro r
    have hpos : ∀ k : ℕ, circTrigMoment P (k + 1) = circTrigMoment Q (k + 1) := by
      intro k
      have hk := hzero k
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hden : (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
      rw [div_eq_zero_iff, or_iff_left hden, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hk
      exact hk
    rcases Int.lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = -((k : ℤ) + 1) :=
        ⟨(-r).toNat - 1, by omega⟩
      rw [hk, circTrigMoment_neg P, circTrigMoment_neg Q, hpos k]
    · simp
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 :=
        ⟨r.toNat - 1, by omega⟩
      rw [hk]
      exact hpos k
  exact eq_of_circTrigMoment_eq hP hQ hmom

/-! ### Benchmark Evaluations on Dirac Point-Mass Circular Distributions -/

/-- At the zero measure, `genCircEnergyScore` vanishes identically. -/
@[simp]
theorem genCircEnergyScore_zero (d : ℝ → ℝ → ℝ) (β θ : ℝ) :
    genCircEnergyScore d β 0 θ = 0 := by
  simp [genCircEnergyScore_def]

/-- Against the zero target measure, `expectedGenCircEnergyScore` vanishes identically. -/
@[simp]
theorem expectedGenCircEnergyScore_zero_right (d : ℝ → ℝ → ℝ) (β : ℝ) (P : Measure ℝ) :
    expectedGenCircEnergyScore d β P 0 = 0 := by
  simp [expectedGenCircEnergyScore_def]

/-- For any reflexive kernel `d` and `β ≠ 0`, `genCircEnergyScore d β (Measure.dirac θ₀) θ =
d θ₀ θ ^ β`. -/
theorem genCircEnergyScore_dirac (d : ℝ → ℝ → ℝ) (hd : ∀ x, d x x = 0)
    {β : ℝ} (hβ : β ≠ 0) (θ₀ θ : ℝ) :
    genCircEnergyScore d β (Measure.dirac θ₀) θ = d θ₀ θ ^ β := by
  rw [genCircEnergyScore_def]
  simp [hd θ₀, Real.zero_rpow hβ]

/-- For a Dirac point mass at `θ₀`, `chordalCircEnergyScore (Measure.dirac θ₀) θ =
circularChordalDist θ₀ θ`. -/
@[simp]
theorem chordalCircEnergyScore_dirac (θ₀ θ : ℝ) :
    chordalCircEnergyScore (Measure.dirac θ₀) θ = circularChordalDist θ₀ θ := by
  rw [chordalCircEnergyScore_def]
  simpa using genCircEnergyScore_dirac circularChordalDist circularChordalDist_self
    one_ne_zero θ₀ θ

/-- Expected generalized circular energy score between two Dirac point masses. -/
theorem expectedGenCircEnergyScore_dirac (d : ℝ → ℝ → ℝ) (hd : ∀ x, d x x = 0)
    {β : ℝ} (hβ : β ≠ 0) (θ₀ θ₁ : ℝ) :
    expectedGenCircEnergyScore d β (Measure.dirac θ₀) (Measure.dirac θ₁) = d θ₀ θ₁ ^ β := by
  rw [expectedGenCircEnergyScore_def]
  simp_rw [genCircEnergyScore_dirac d hd hβ θ₀]
  simp

/-- Expected chordal circular energy score between two Dirac point masses equals the chordal
distance `circularChordalDist θ₀ θ₁`. -/
@[simp]
theorem expectedChordalCircEnergyScore_dirac (θ₀ θ₁ : ℝ) :
    expectedChordalCircEnergyScore (Measure.dirac θ₀) (Measure.dirac θ₁) =
      circularChordalDist θ₀ θ₁ := by
  rw [expectedChordalCircEnergyScore_def]
  simpa using expectedGenCircEnergyScore_dirac circularChordalDist circularChordalDist_self
    one_ne_zero θ₀ θ₁

/-- Antipodal Dirac point masses at `0` and `π` have expected chordal circular energy score
`2`. -/
theorem expectedChordalCircEnergyScore_dirac_zero_pi :
    expectedChordalCircEnergyScore (Measure.dirac 0) (Measure.dirac Real.pi) = 2 := by
  rw [expectedChordalCircEnergyScore_dirac, circularChordalDist_eq_two_mul_abs_sin_half,
    zero_sub, neg_div, Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one, mul_one]

end PaperLib.Statistics
