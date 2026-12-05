module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.LiminfLimsup
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.BesselPoincareOrbital
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.LeviStratumPlancherel
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UrysohnsLemma

import all PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.BesselPoincareOrbital
import all PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

/-!
# Spectral Upper Majorants, Off-Diagonal Bessel Correlations, and Kloosterman Orbital Moments

This module develops one-sided smooth spectral majorants, continuity-free `limsup` Kuznetsov and
large-sieve window bounds, off-diagonal Bessel Cauchy–Schwarz inequalities, and `GL₂` Bruhat
orbital Kloosterman moments atop `PlancherelDensity`, `BesselPoincareOrbital`, and
`LeviStratumPlancherel` (Iwaniec–Kowalski 2004, Ch. 16; Kuznetsov 1980; Baruch–Mao 2007, §§2–4;
Jacquet–Rallis 2011, §§2–3; Sauvageot 1997, §§2–6) under standard Lean axioms.

1. **One-sided smooth spectral majorants (`SpectralUpperMajorant`)**: upper majorants
   `g ≤ T(f⁺) ∈ L¹(μ)`, `AdmissibleSandwich.toUpperMajorant`, `Measure.sum` mass decomposition,
   and continuity-free Urysohn majorants of mass `< μ.real (closure Ω) + ε`.
2. **`limsup` Kuznetsov window bounds (`limsup_integral_le_of_spectralUpperMajorant`,
   `limsup_bessel_spectral_window_le_majorant`, `limsup_bessel_spectral_window_le_closure`)**:
   explicit filter guards and bounds `limsup_n ∫_Ω ‖B_n‖² dμ_{spec,n} ≤ μ_Pl.real (closure Ω)`.
3. **Off-diagonal Bessel Cauchy–Schwarz (`besselCorrelation`,
   `norm_integral_besselCorrelation_sq_le`, `limsup_norm_besselCorrelation_sq_le`)**: `L²`
   correlation bound and asymptotic Kuznetsov `limsup` inequality.
4. **Kloosterman sums as `GL₂` orbital integrals (`unitKloostermanSum`, `genericCharGL2`,
   `bruhatKloostermanTestFun`, `relativeOrbitalIntegral_weylLongGL2_kloosterman`,
   `zmodUnitAddChar`, `zmodKloostermanSum`, `sum_normSq_zmodKloostermanSum`)**: Bruhat realization
   of `S(m, n; q)`, symmetry, reality, character orthogonality, and Parseval `q · φ(q)`.
5. **Explicit `q = 3` evaluation & sharpness (`zmodKloostermanSum_three_one_one`,
   `exists_boundary_atom_limsup_majorant_sharpness`,
   `exists_besselCorrelation_cauchy_schwarz_strict`)**: algebraic `S(1, 1; 3) = -1` and sharpness.

## Main definitions

* `SauvageotPlancherel.SpectralUpperMajorant`, `AdmissibleSandwich.toUpperMajorant`,
  `besselCorrelation`, `unitKloostermanSum`, `genericCharGL2`, `bruhatKloostermanTestFun`,
  `zmodUnitAddChar`, `zmodKloostermanSum`.

## Main results

* `SauvageotPlancherel.IsSandwichDense.exists_spectralUpperMajorant_compact`,
  `limsup_bessel_spectral_window_le_majorant`, `limsup_bessel_spectral_window_le_closure`,
  `norm_integral_besselCorrelation_sq_le`, `limsup_norm_besselCorrelation_sq_le`,
  `relativeOrbitalIntegral_weylLongGL2_kloosterman`, `sum_normSq_zmodKloostermanSum`,
  `zmodKloostermanSum_three_one_one`, `exists_boundary_atom_limsup_majorant_sharpness`.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53 (2004),
  Chapter 16, ISBN 978-0-8218-3633-0.
* N. V. Kuznetsov, *Petersson's conjecture for cusp forms of weight zero and Linnik's conjecture.
  Sums of Kloosterman sums*, Mathematics of the USSR-Sbornik 39 (1981), no. 3, 299–342,
  doi:10.1070/SM1981v039n03ABEH001518.
* E. M. Baruch and Z. Mao, *Bessel identities in the Waldspurger correspondence over the real
  numbers*, Israel Journal of Mathematics 145 (2007), 1–81, doi:10.1007/BF02785745.
* H. Jacquet and S. Rallis, *On the Gross–Prasad conjecture for unitary groups*, Clay Mathematics
  Proceedings 13, AMS (2011), 205–264, ISBN 978-0-8218-5204-0.

## Tags

Kuznetsov trace formula, spectral large sieve, smooth upper majorant, Bessel correlation,
Cauchy–Schwarz inequality, Kloosterman sum, relative orbital integral, Parseval identity
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. One-Sided Smooth Spectral Majorants and Continuity-Free Urysohn Existence -/

section SpectralUpperMajorantCalculus

/-- **One-Sided Smooth Spectral Majorant**: a test element `upper : 𝒜` with `g ≤ transform upper`
and `Integrable (transform upper) μ`, requiring no lower minorant or continuity-set hypothesis. -/
@[ext]
structure SpectralUpperMajorant {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) (g : Θ → ℝ) where
  /-- Majorizing admissible test element `f⁺ ∈ 𝒜`. -/
  upper : 𝒜
  /-- Pointwise upper bound `g(θ) ≤ T(f⁺)(θ)` across `Θ`. -/
  le_upper : ∀ θ : Θ, g θ ≤ transform upper θ
  /-- `L¹(μ)`-integrability of `T(f⁺)`. -/
  integrable_upper : Integrable (transform upper) μ

namespace SpectralUpperMajorant

section BasicCalculus

variable {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ]
variable {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}

/-- Total `μ`-integral `∫ θ, transform m.upper θ ∂μ` of a spectral upper majorant `m`. -/
@[expose]
noncomputable def mass {g : Θ → ℝ} (m : SpectralUpperMajorant transform μ g) : ℝ :=
  ∫ θ, transform m.upper θ ∂μ

/-- Any `μ`-a.e. strongly measurable nonnegative `g ≥ 0` majorized by `m` is `μ`-integrable. -/
theorem integrable_target_of_nonneg {g : Θ → ℝ} (m : SpectralUpperMajorant transform μ g)
    (hg_meas : AEStronglyMeasurable g μ) (hg_nonneg : ∀ θ, 0 ≤ g θ) : Integrable g μ := by
  refine m.integrable_upper.mono' hg_meas (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg θ)]
  exact m.le_upper θ

/-- Fundamental integral domination `∫ θ, g θ ∂μ ≤ m.mass` for `μ`-integrable `g`. -/
theorem integral_target_le {g : Θ → ℝ} (m : SpectralUpperMajorant transform μ g)
    (hg : Integrable g μ) : (∫ θ, g θ ∂μ) ≤ m.mass :=
  integral_mono hg m.integrable_upper m.le_upper

/-- Nonnegativity `0 ≤ m.mass` whenever `0 ≤ g` everywhere on `Θ`. -/
theorem mass_nonneg {g : Θ → ℝ} (m : SpectralUpperMajorant transform μ g)
    (hg : ∀ θ, 0 ≤ g θ) : 0 ≤ m.mass :=
  integral_nonneg fun θ ↦ (hg θ).trans (m.le_upper θ)

/-- Set-integral bound `∫_Ω w dμ ≤ m.mass` for a majorant of `Ω.indicator w` (`0 ≤ w`). -/
theorem setIntegral_le_of_indicator {Ω : Set Θ} (hΩ : MeasurableSet Ω) {w : Θ → ℝ}
    (hw_meas : AEStronglyMeasurable w μ) (hw_nonneg : ∀ θ, 0 ≤ w θ)
    (m : SpectralUpperMajorant transform μ (Ω.indicator w)) :
    (∫ θ in Ω, w θ ∂μ) ≤ m.mass := by
  rw [← integral_indicator hΩ]
  exact m.integral_target_le (m.integrable_target_of_nonneg (hw_meas.indicator hΩ)
    (fun θ ↦ Set.indicator_nonneg (fun x _ ↦ hw_nonneg x) θ))

/-- Window-mass bound `μ.real Ω ≤ m.mass` for a spectral upper majorant of `Ω.indicator 1`. -/
theorem measureReal_le {Ω : Set Θ} (hΩ : MeasurableSet Ω)
    (m : SpectralUpperMajorant transform μ (Ω.indicator 1)) :
    μ.real Ω ≤ m.mass := by
  rw [← integral_indicator_one hΩ]
  exact m.integral_target_le (m.integrable_target_of_nonneg
    (aestronglyMeasurable_const.indicator hΩ)
    (fun θ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ))

/-- Trivial zero majorant for `0 : Θ → ℝ`. -/
@[expose, simps]
def zero : SpectralUpperMajorant transform μ 0 where
  upper := 0
  le_upper _ := by simp only [map_zero, Pi.zero_apply, le_refl]
  integrable_upper := by rw [map_zero]; exact integrable_zero Θ ℝ μ

/-- The mass of `SpectralUpperMajorant.zero` is `0`. -/
@[simp] theorem mass_zero : (zero : SpectralUpperMajorant transform μ 0).mass = 0 := by
  simp only [mass, zero_upper, map_zero, Pi.zero_apply, integral_zero]

/-- Tautological exact majorant of an `L¹(μ)`-integrable transform `transform f`. -/
@[expose, simps]
def refl (f : 𝒜) (hf : Integrable (transform f) μ) :
    SpectralUpperMajorant transform μ (transform f) := ⟨f, fun _ ↦ le_rfl, hf⟩

/-- The mass of `SpectralUpperMajorant.refl f hf` equals `∫ θ, transform f θ ∂μ`. -/
@[simp] theorem mass_refl (f : 𝒜) (hf : Integrable (transform f) μ) :
    (refl f hf).mass = ∫ θ, transform f θ ∂μ := rfl

/-- Pointwise addition of spectral upper majorants. -/
@[expose, simps]
def add {g₁ g₂ : Θ → ℝ} (m₁ : SpectralUpperMajorant transform μ g₁)
    (m₂ : SpectralUpperMajorant transform μ g₂) :
    SpectralUpperMajorant transform μ (g₁ + g₂) where
  upper := m₁.upper + m₂.upper
  le_upper θ := by
    simp only [Pi.add_apply, map_add]; exact add_le_add (m₁.le_upper θ) (m₂.le_upper θ)
  integrable_upper := by rw [map_add]; exact m₁.integrable_upper.add m₂.integrable_upper

/-- Additivity of majorant mass: `(m₁.add m₂).mass = m₁.mass + m₂.mass`. -/
@[simp] theorem mass_add {g₁ g₂ : Θ → ℝ} (m₁ : SpectralUpperMajorant transform μ g₁)
    (m₂ : SpectralUpperMajorant transform μ g₂) :
    (m₁.add m₂).mass = m₁.mass + m₂.mass := by
  simp only [mass, add_upper, map_add]; exact integral_add m₁.integrable_upper m₂.integrable_upper

/-- Nonnegative scalar multiplication of a spectral upper majorant (`0 ≤ c`). -/
@[expose, simps]
def smulNonneg {g : Θ → ℝ} {c : ℝ} (hc : 0 ≤ c) (m : SpectralUpperMajorant transform μ g) :
    SpectralUpperMajorant transform μ (c • g) where
  upper := c • m.upper
  le_upper θ := by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (m.le_upper θ) hc
  integrable_upper := by rw [map_smul]; exact m.integrable_upper.smul c

/-- Positive homogeneity `(m.smulNonneg hc).mass = c * m.mass` (`0 ≤ c`). -/
@[simp] theorem mass_smulNonneg {g : Θ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (m : SpectralUpperMajorant transform μ g) :
    (m.smulNonneg hc).mass = c * m.mass := by
  simp only [mass, smulNonneg_upper, map_smul, Pi.smul_def, smul_eq_mul, integral_const_mul]

/-- Downward target monotonicity: if `g₁ ≤ g₂` pointwise, a majorant of `g₂` majorizes `g₁`. -/
@[expose, simps]
def monoTarget {g₁ g₂ : Θ → ℝ} (hle : ∀ θ, g₁ θ ≤ g₂ θ)
    (m : SpectralUpperMajorant transform μ g₂) : SpectralUpperMajorant transform μ g₁ :=
  ⟨m.upper, fun θ ↦ (hle θ).trans (m.le_upper θ), m.integrable_upper⟩

/-- Preserved mass under `monoTarget`: `(m.monoTarget hle).mass = m.mass`. -/
@[simp] theorem mass_monoTarget {g₁ g₂ : Θ → ℝ} (hle : ∀ θ, g₁ θ ≤ g₂ θ)
    (m : SpectralUpperMajorant transform μ g₂) : (m.monoTarget hle).mass = m.mass := rfl

/-- Two-stage transitive composition of spectral upper majorants. -/
@[expose, simps]
def trans {ℬ : Type*} [AddCommGroup ℬ] [Module ℝ ℬ] {transform₁ : ℬ →ₗ[ℝ] (Θ → ℝ)}
    {g : Θ → ℝ} (m₁ : SpectralUpperMajorant transform₁ μ g)
    (m₂ : SpectralUpperMajorant transform μ (transform₁ m₁.upper)) :
    SpectralUpperMajorant transform μ g :=
  ⟨m₂.upper, fun θ ↦ (m₁.le_upper θ).trans (m₂.le_upper θ), m₂.integrable_upper⟩

/-- The mass of `m₁.trans m₂` equals `m₂.mass`. -/
@[simp] theorem mass_trans {ℬ : Type*} [AddCommGroup ℬ] [Module ℝ ℬ] {transform₁ : ℬ →ₗ[ℝ] (Θ → ℝ)}
    {g : Θ → ℝ} (m₁ : SpectralUpperMajorant transform₁ μ g)
    (m₂ : SpectralUpperMajorant transform μ (transform₁ m₁.upper)) :
    (m₁.trans m₂).mass = m₂.mass := rfl

/-- Restriction of a spectral upper majorant along `μ ≤ ν`. -/
@[expose, simps]
def monoMeasure {ν : Measure Θ} {g : Θ → ℝ} (m : SpectralUpperMajorant transform ν g)
    (hle : μ ≤ ν) : SpectralUpperMajorant transform μ g :=
  ⟨m.upper, m.le_upper, m.integrable_upper.mono_measure hle⟩

/-- Monotonicity of majorant mass along `μ ≤ ν` when `0 ≤ g` everywhere. -/
theorem mass_monoMeasure_le {ν : Measure Θ} {g : Θ → ℝ} (m : SpectralUpperMajorant transform ν g)
    (hle : μ ≤ ν) (hg : ∀ θ, 0 ≤ g θ) : (m.monoMeasure hle).mass ≤ m.mass :=
  integral_mono_measure hle (Eventually.of_forall fun θ ↦ (hg θ).trans (m.le_upper θ))
    m.integrable_upper

/-- **Levi-Stratum Majorant Projection**: restricts `m` on `Measure.sum μ_fam` to `μ_fam i`. -/
@[expose, simps!]
noncomputable def toStratum {ι : Type*} {μ_fam : ι → Measure Θ} {g : Θ → ℝ}
    (m : SpectralUpperMajorant transform (Measure.sum μ_fam) g) (i : ι) :
    SpectralUpperMajorant transform (μ_fam i) g := m.monoMeasure (Measure.le_sum μ_fam i)

/-- Per-stratum majorant mass bound `(m.toStratum i).mass ≤ m.mass` for `0 ≤ g`. -/
theorem mass_toStratum_le {ι : Type*} {μ_fam : ι → Measure Θ} {g : Θ → ℝ}
    (m : SpectralUpperMajorant transform (Measure.sum μ_fam) g) (hg : ∀ θ, 0 ≤ g θ) (i : ι) :
    (m.toStratum i).mass ≤ m.mass := m.mass_monoMeasure_le (Measure.le_sum μ_fam i) hg

/-- Exact `HasSum` decomposition of `m.mass` across Levi strata `Measure.sum μ_fam`. -/
theorem hasSum_mass_toStratum {ι : Type*} {μ_fam : ι → Measure Θ} {g : Θ → ℝ}
    (m : SpectralUpperMajorant transform (Measure.sum μ_fam) g) :
    HasSum (fun i : ι ↦ (m.toStratum i).mass) m.mass := hasSum_integral_measure m.integrable_upper

/-- Unconditional `tsum` mass identity `∑' i, (m.toStratum i).mass = m.mass`. -/
theorem tsum_mass_toStratum_eq {ι : Type*} {μ_fam : ι → Measure Θ} {g : Θ → ℝ}
    (m : SpectralUpperMajorant transform (Measure.sum μ_fam) g) :
    (∑' i : ι, (m.toStratum i).mass) = m.mass := m.hasSum_mass_toStratum.tsum_eq

/-- Finite-subfamily stratum mass inequality `∑ i ∈ F, (m.toStratum i).mass ≤ m.mass` (`0 ≤ g`). -/
theorem sum_mass_toStratum_le {ι : Type*} {μ_fam : ι → Measure Θ} {g : Θ → ℝ}
    (m : SpectralUpperMajorant transform (Measure.sum μ_fam) g) (hg : ∀ θ, 0 ≤ g θ)
    (F : Finset ι) : (∑ i ∈ F, (m.toStratum i).mass) ≤ m.mass :=
  (m.hasSum_mass_toStratum.summable.sum_le_tsum F
    (fun i _ ↦ (m.toStratum i).mass_nonneg hg)).trans_eq m.tsum_mass_toStratum_eq

end BasicCalculus

end SpectralUpperMajorant

/-- **Canonical Projection from Two-Sided Sandwiches to One-Sided Majorants**: every
`s : AdmissibleSandwich transform μ g` projects to its upper half `SpectralUpperMajorant`. -/
@[expose, simps]
def AdmissibleSandwich.toUpperMajorant {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (s : AdmissibleSandwich transform μ g) : SpectralUpperMajorant transform μ g :=
  ⟨s.upper, s.le_upper, s.integrable_upper⟩

/-- Quantitative mass bound `s.toUpperMajorant.mass ≤ (∫ θ, g θ ∂μ) + s.gap`. -/
theorem AdmissibleSandwich.toUpperMajorant_mass_le {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (s : AdmissibleSandwich transform μ g) (hg : AEStronglyMeasurable g μ) :
    s.toUpperMajorant.mass ≤ (∫ θ, g θ ∂μ) + s.gap := by
  have hlow := s.integral_lower_le hg
  have hsub := s.gap_eq_sub
  change (∫ θ, transform s.upper θ ∂μ) ≤ _
  linarith

/-- **Urysohn Upper-Majorant Existence on Relatively Compact Windows**: for outer-regular locally
finite `μ`, ANY `IsCompact (closure Ω)` (without `IsContinuitySet μ Ω`), and continuous `w ≥ 0`,
`Ω.indicator w` admits a `C_c(Θ, ℝ)` majorant of mass `< (∫_{closure Ω} w dμ) + ε`. -/
theorem exists_cc_upperMajorant_compact_closure {Θ : Type*} [TopologicalSpace Θ] [T2Space Θ]
    [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] {Ω : Set Θ} (hΩ : IsCompact (closure Ω))
    {w : Θ → ℝ} (hw : Continuous w) (hw_nonneg : ∀ θ, 0 ≤ w θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : SpectralUpperMajorant (compactlySupportedToFun Θ) μ (Ω.indicator w),
      (∀ θ, 0 ≤ m.upper θ) ∧ m.mass < (∫ θ in closure Ω, w θ ∂μ) + ε := by
  obtain ⟨K', hK'_compact, hsub_K'⟩ := exists_compact_superset hΩ
  obtain ⟨M₀, hM₀⟩ := hK'_compact.exists_bound_of_continuousOn hw.continuousOn
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hcl_meas : MeasurableSet (closure Ω) := isClosed_closure.measurableSet
  have hcl_lt_top : μ (closure Ω) < ⊤ := hΩ.measure_lt_top
  have hδ_enn : ENNReal.ofReal (ε / (2 * M)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos hε (by positivity))).ne'
  obtain ⟨U₁, hcl_U₁, hU₁_open, _, hU₁_diff⟩ :=
    hcl_meas.exists_isOpen_sdiff_lt hcl_lt_top.ne hδ_enn
  set U : Set Θ := U₁ ∩ interior K'
  have hU_open : IsOpen U := hU₁_open.inter isOpen_interior
  have hcl_U : closure Ω ⊆ U := Set.subset_inter hcl_U₁ hsub_K'
  have hU_sub_K' : U ⊆ K' := Set.inter_subset_right.trans interior_subset
  have hU_lt_top : μ U < ⊤ := (measure_mono hU_sub_K').trans_lt hK'_compact.measure_lt_top
  obtain ⟨g, hg_zero, hg_one, hg_Icc⟩ := exists_continuous_zero_one_of_isCompact hΩ
    hU_open.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hcl_U)
  have hsupp_one_sub : Function.support (fun θ ↦ 1 - g θ) ⊆ K' := fun θ hθ ↦ by
    by_contra hnotK'
    have h1 : g θ = 1 := hg_one fun hU ↦ hnotK' (hU_sub_K' hU)
    exact hθ (by simp only [h1, sub_self])
  let bump : CompactlySupportedContinuousMap Θ ℝ :=
    ⟨⟨fun θ ↦ 1 - g θ, continuous_const.sub g.continuous⟩,
      HasCompactSupport.of_support_subset_isCompact hK'_compact hsupp_one_sub⟩
  let φ : CompactlySupportedContinuousMap Θ ℝ :=
    ⟨⟨fun θ ↦ bump θ * w θ, bump.toContinuousMap.continuous.mul hw⟩,
      bump.hasCompactSupport.mul_right⟩
  have hφ_int : Integrable (⇑φ) μ :=
    φ.toContinuousMap.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hφ_nonneg : ∀ θ, 0 ≤ φ θ := fun θ ↦
    mul_nonneg (sub_nonneg.mpr (hg_Icc θ).2) (hw_nonneg θ)
  have hle_φ : ∀ θ, Ω.indicator w θ ≤ φ θ := fun θ ↦ by
    by_cases hθ : θ ∈ Ω
    · have h0 : g θ = 0 := hg_zero (subset_closure hθ)
      change Ω.indicator w θ ≤ (1 - g θ) * w θ
      rw [Set.indicator_of_mem hθ, h0, sub_zero, one_mul]
    · rw [Set.indicator_of_notMem hθ]; exact hφ_nonneg θ
  refine ⟨⟨φ, hle_φ, hφ_int⟩, hφ_nonneg, ?_⟩
  have hdiff_meas : MeasurableSet (U \ closure Ω) := hU_open.measurableSet.diff hcl_meas
  have hcl_int : Integrable ((closure Ω).indicator w) μ := by
    refine hφ_int.mono' (hw.aestronglyMeasurable.indicator hcl_meas)
      (Eventually.of_forall fun θ ↦ ?_)
    by_cases hθ : θ ∈ closure Ω
    · have h0 : g θ = 0 := hg_zero hθ
      rw [Set.indicator_of_mem hθ, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg θ)]
      change w θ ≤ (1 - g θ) * w θ; rw [h0, sub_zero, one_mul]
    · rw [Set.indicator_of_notMem hθ, norm_zero]; exact hφ_nonneg θ
  have hpt_split :
      ∀ θ, φ θ ≤ (closure Ω).indicator w θ + (U \ closure Ω).indicator (fun _ ↦ M) θ :=
    fun θ ↦ by
      by_cases hθ_cl : θ ∈ closure Ω
      · have hnot_diff : θ ∉ U \ closure Ω := fun hd ↦ hd.2 hθ_cl
        change (1 - g θ) * w θ ≤ _
        rw [Set.indicator_of_mem hθ_cl, Set.indicator_of_notMem hnot_diff, add_zero]
        exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (hg_Icc θ).1) (hw_nonneg θ)).trans_eq
          (one_mul _)
      · rw [Set.indicator_of_notMem hθ_cl, zero_add]
        by_cases hθU : θ ∈ U
        · have hmem : θ ∈ U \ closure Ω := ⟨hθU, hθ_cl⟩
          rw [Set.indicator_of_mem hmem]
          have hw_le_M : w θ ≤ M := ((le_abs_self (w θ)).trans
            (by simpa [Real.norm_eq_abs] using hM₀ θ (hU_sub_K' hθU))).trans
            ((le_max_left M₀ 0).trans (by linarith))
          change (1 - g θ) * w θ ≤ M
          exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (hg_Icc θ).1) (hw_nonneg θ)).trans
            ((one_mul _).trans_le hw_le_M)
        · have h1 : g θ = 1 := hg_one hθU
          have hnot_diff : θ ∉ U \ closure Ω := fun hd ↦ hθU hd.1
          change (1 - g θ) * w θ ≤ _
          rw [h1, sub_self, zero_mul, Set.indicator_of_notMem hnot_diff]
  have hdiff_lt_top : μ (U \ closure Ω) < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hU_lt_top
  have hdiff_int : Integrable ((U \ closure Ω).indicator (fun _ : Θ ↦ M)) μ :=
    (integrableOn_const hdiff_lt_top.ne).integrable_indicator hdiff_meas
  have hmass_le : (∫ θ, φ θ ∂μ) ≤
      (∫ θ in closure Ω, w θ ∂μ) + M * μ.real (U \ closure Ω) := by
    calc
      (∫ θ, φ θ ∂μ) ≤ ∫ θ, ((closure Ω).indicator w θ +
          (U \ closure Ω).indicator (fun _ ↦ M) θ) ∂μ :=
        integral_mono hφ_int (hcl_int.add hdiff_int) hpt_split
      _ = (∫ θ in closure Ω, w θ ∂μ) + M * μ.real (U \ closure Ω) := by
        rw [integral_add hcl_int hdiff_int, integral_indicator hcl_meas,
          integral_indicator hdiff_meas, setIntegral_const, smul_eq_mul, mul_comm]
  have hdiff_real_le : μ.real (U \ closure Ω) ≤ ε / (2 * M) := by
    have hsub : U \ closure Ω ⊆ U₁ \ closure Ω := fun _ hθ ↦ ⟨hθ.1.1, hθ.2⟩
    have hle : μ (U \ closure Ω) ≤ ENNReal.ofReal (ε / (2 * M)) :=
      (measure_mono hsub).trans hU₁_diff.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have herr : M * μ.real (U \ closure Ω) < ε :=
    (mul_le_mul_of_nonneg_left hdiff_real_le hM_pos.le).trans_lt
      (by rw [show M * (ε / (2 * M)) = ε / 2 by field_simp [hM_pos.ne']]; exact half_lt_self hε)
  change (∫ θ, φ θ ∂μ) < _
  linarith

/-- **Smooth Spectral Majorant Existence via `IsSandwichDense` (No Continuity-Set Hypothesis)**:
for outer-regular locally finite `μ`, `IsCompact (closure Ω)`, and continuous `w ≥ 0`,
`Ω.indicator w` admits `m : SpectralUpperMajorant transform μ` of mass
`< (∫_{closure Ω} w dμ) + ε`. -/
theorem IsSandwichDense.exists_spectralUpperMajorant_compact {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] (hdense : IsSandwichDense transform μ)
    {Ω : Set Θ} (hΩ : IsCompact (closure Ω)) {w : Θ → ℝ} (hw : Continuous w)
    (hw_nonneg : ∀ θ, 0 ≤ w θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : SpectralUpperMajorant transform μ (Ω.indicator w),
      m.mass < (∫ θ in closure Ω, w θ ∂μ) + ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨mc, _, hmc_mass⟩ := exists_cc_upperMajorant_compact_closure μ hΩ hw hw_nonneg hε2
  obtain ⟨s, hs_gap⟩ := hdense mc.upper hε2
  let m₂ : SpectralUpperMajorant transform μ (compactlySupportedToFun Θ mc.upper) :=
    s.toUpperMajorant
  refine ⟨mc.trans m₂, ?_⟩
  rw [SpectralUpperMajorant.mass_trans]
  have hle := s.toUpperMajorant_mass_le mc.integrable_upper.aestronglyMeasurable
  exact (hle.trans_lt (add_lt_add hmc_mass hs_gap)).trans_eq (by ring)

/-- Unweighted indicator specialization (`w = 1`): for any relatively compact `Ω` without
continuity-set hypotheses, `Ω.indicator 1` admits `m : SpectralUpperMajorant transform μ` with
`m.mass < μ.real (closure Ω) + ε`. -/
theorem IsSandwichDense.exists_spectralUpperMajorant_indicator_one {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] (hdense : IsSandwichDense transform μ)
    {Ω : Set Θ} (hΩ : IsCompact (closure Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : SpectralUpperMajorant transform μ (Ω.indicator 1),
      m.mass < μ.real (closure Ω) + ε := by
  obtain ⟨m, hm⟩ := hdense.exists_spectralUpperMajorant_compact hΩ (w := (1 : Θ → ℝ))
    continuous_const (fun _ ↦ zero_le_one) hε
  have hcl : (∫ θ in closure Ω, (1 : Θ → ℝ) θ ∂μ) = μ.real (closure Ω) := by
    rw [← integral_indicator isClosed_closure.measurableSet,
      integral_indicator_one isClosed_closure.measurableSet]
  exact ⟨m, hm.trans_eq (by rw [hcl])⟩

end SpectralUpperMajorantCalculus

/-! ### 2. `limsup` Kuznetsov and Spectral Large-Sieve Window Upper Bounds -/

section LimsupSpectralWindowBounds

private lemma isCoboundedUnder_integral_of_nonneg {Θ : Type*} [MeasurableSpace Θ]
    (ν : ℕ → Measure Θ) {g : ℕ → Θ → ℝ} (hg : ∀ (n : ℕ) (θ : Θ), 0 ≤ g n θ) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ ∫ θ, g n θ ∂(ν n)) :=
  Filter.isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ integral_nonneg (hg n))

private lemma integrable_besselSpectralMeasure_of_mul {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} {B : Θ → ℂ} (hB : Measurable (besselPeriodWeight B)) {h : Θ → ℝ}
    (hint : Integrable (fun θ ↦ h θ * ‖B θ‖ ^ 2) μ) :
    Integrable h (besselSpectralMeasure μ B) := by
  refine (integrable_withDensity_iff_integrable_smul hB).mpr
    (hint.congr (Eventually.of_forall fun θ ↦ ?_))
  change h θ * ‖B θ‖ ^ 2 = (‖B θ‖₊ ^ 2 : ℝ≥0) • h θ
  rw [NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm, mul_comm]

/-- Single-level upper bound `∫ θ, g θ ∂ν ≤ ∫ θ, transform m.upper θ ∂ν` for any auxiliary measure
`ν` under which `g ≥ 0` is a.e. strongly measurable and `transform m.upper` is `ν`-integrable. -/
theorem integral_le_of_spectralUpperMajorant {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ ν : Measure Θ} {g : Θ → ℝ}
    (hg_meas : AEStronglyMeasurable g ν) (hg_nonneg : ∀ θ, 0 ≤ g θ)
    (m : SpectralUpperMajorant transform μ g) (hupp : Integrable (transform m.upper) ν) :
    (∫ θ, g θ ∂ν) ≤ ∫ θ, transform m.upper θ ∂ν := by
  have hg_int : Integrable g ν := hupp.mono' hg_meas (Eventually.of_forall fun θ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg θ)]; exact m.le_upper θ)
  exact integral_mono hg_int hupp m.le_upper

/-- Single-level window upper bound `∫_Ω w dν ≤ ∫ transform m.upper dν` for measurable `Ω` and
measurable `w ≥ 0`. -/
theorem setIntegral_le_of_spectralUpperMajorant {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ ν : Measure Θ} {Ω : Set Θ}
    (hΩ : MeasurableSet Ω) {w : Θ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ θ, 0 ≤ w θ)
    (m : SpectralUpperMajorant transform μ (Ω.indicator w))
    (hupp : Integrable (transform m.upper) ν) :
    (∫ θ in Ω, w θ ∂ν) ≤ ∫ θ, transform m.upper θ ∂ν := by
  rw [← integral_indicator hΩ]
  exact integral_le_of_spectralUpperMajorant (hw_meas.aestronglyMeasurable.indicator hΩ)
    (fun θ ↦ Set.indicator_nonneg (fun x _ ↦ hw_nonneg x) θ) m hupp

/-- Explicit upper-boundedness guard `IsBoundedUnder (· ≤ ·) atTop` for `∫ θ, g θ ∂(ν n)` when
dominated by a converging spectral upper majorant `m`. -/
theorem isBoundedUnder_integral_of_spectralUpperMajorant {𝒜 Θ : Type*} [AddCommGroup 𝒜]
    [Module ℝ 𝒜] [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ θ, 0 ≤ g θ)
    (m : SpectralUpperMajorant transform μ g) {ν : ℕ → Measure Θ}
    (hint : ∀ᶠ n in atTop, Integrable (transform m.upper) (ν n))
    (htrace : Tendsto (fun n ↦ ∫ θ, transform m.upper θ ∂(ν n)) atTop (𝓝 m.mass)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∫ θ, g θ ∂(ν n)) := by
  refine ⟨m.mass + 1, ?_⟩
  simp only [Filter.eventually_map]
  have hlt := (tendsto_order.mp htrace).2 (m.mass + 1) (by linarith)
  filter_upwards [hint, hlt] with n hn_int hn_lt
  exact (integral_le_of_spectralUpperMajorant hg_meas.aestronglyMeasurable hg_nonneg m
    hn_int).trans hn_lt.le

/-- **Fundamental `limsup` Measure-Sequence Majorant Bound**: for measurable `g ≥ 0` and any
measure sequence `ν_n` whose integrals on `transform m.upper` converge to `m.mass`,
`limsup_{n → ∞} ∫ g d(ν_n) ≤ m.mass` with verified boundedness and coboundedness guards. -/
theorem limsup_integral_le_of_spectralUpperMajorant {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ θ, 0 ≤ g θ)
    (m : SpectralUpperMajorant transform μ g) {ν : ℕ → Measure Θ}
    (hint : ∀ᶠ n in atTop, Integrable (transform m.upper) (ν n))
    (htrace : Tendsto (fun n ↦ ∫ θ, transform m.upper θ ∂(ν n)) atTop (𝓝 m.mass)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∫ θ, g θ ∂(ν n)) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ ∫ θ, g θ ∂(ν n)) ∧
      Filter.limsup (fun n ↦ ∫ θ, g θ ∂(ν n)) atTop ≤ m.mass := by
  have hbnd := isBoundedUnder_integral_of_spectralUpperMajorant hg_meas hg_nonneg m hint htrace
  have hcob := isCoboundedUnder_integral_of_nonneg ν (fun _ ↦ hg_nonneg)
  refine ⟨hbnd, hcob, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  have hlt := (tendsto_order.mp htrace).2 (m.mass + ε / 2) (by linarith)
  have hev : ∀ᶠ n in atTop, (∫ θ, g θ ∂(ν n)) ≤ m.mass + ε / 2 := by
    filter_upwards [hint, hlt] with n hn_int hn_lt
    exact (integral_le_of_spectralUpperMajorant hg_meas.aestronglyMeasurable hg_nonneg m
      hn_int).trans hn_lt.le
  exact (Filter.limsup_le_of_le hcob hev).trans_lt (by linarith)

/-- Set-integral `limsup` window bound `limsup_{n → ∞} ∫_Ω w d(ν_n) ≤ m.mass` for measurable `Ω`
and measurable `w ≥ 0`. -/
theorem limsup_setIntegral_le_of_spectralUpperMajorant {𝒜 Θ : Type*} [AddCommGroup 𝒜]
    [Module ℝ 𝒜] [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {Ω : Set Θ}
    (hΩ : MeasurableSet Ω) {w : Θ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ θ, 0 ≤ w θ)
    (m : SpectralUpperMajorant transform μ (Ω.indicator w)) {ν : ℕ → Measure Θ}
    (hint : ∀ᶠ n in atTop, Integrable (transform m.upper) (ν n))
    (htrace : Tendsto (fun n ↦ ∫ θ, transform m.upper θ ∂(ν n)) atTop (𝓝 m.mass)) :
    Filter.limsup (fun n ↦ ∫ θ in Ω, w θ ∂(ν n)) atTop ≤ m.mass := by
  have hfun : (fun n ↦ ∫ θ in Ω, w θ ∂(ν n)) = fun n ↦ ∫ θ, Ω.indicator w θ ∂(ν n) :=
    funext fun n ↦ (integral_indicator hΩ).symm
  rw [hfun]
  exact (limsup_integral_le_of_spectralUpperMajorant (hw_meas.indicator hΩ)
    (fun θ ↦ Set.indicator_nonneg (fun x _ ↦ hw_nonneg x) θ) m hint htrace).2.2

/-- **Linear-Functional `limsup` Spectral Majorant Bound**: if `J_n : (Θ → ℝ) →ₗ[ℝ] ℝ` satisfies
eventual lower error control `-r₁(n) ≤ J_n(g)` and upper majorant control
`J_n(g) ≤ J_n(transform m.upper) + r₂(n)` with `r₁(n), r₂(n) → 0`, then
`limsup_{n → ∞} J_n(g) ≤ m.mass`. -/
theorem limsup_linearFunctional_le_of_spectralUpperMajorant {𝒜 Θ : Type*} [AddCommGroup 𝒜]
    [Module ℝ 𝒜] [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (m : SpectralUpperMajorant transform μ g) {J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ}
    {r₁ r₂ : ℕ → ℝ} (hr₁_lim : Tendsto r₁ atTop (𝓝 0)) (hr₂_lim : Tendsto r₂ atTop (𝓝 0))
    (hlow : ∀ᶠ n in atTop, -r₁ n ≤ J n g)
    (hupp : ∀ᶠ n in atTop, J n g ≤ J n (transform m.upper) + r₂ n)
    (htrace : Tendsto (fun n ↦ J n (transform m.upper)) atTop (𝓝 m.mass)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ J n g) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ J n g) ∧
      Filter.limsup (fun n ↦ J n g) atTop ≤ m.mass := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ J n g) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := -1) ?_
    filter_upwards [hlow, (tendsto_order.mp hr₁_lim).2 1 zero_lt_one] with n hn hr
    linarith
  have hsum_lim : Tendsto (fun n ↦ J n (transform m.upper) + r₂ n) atTop (𝓝 m.mass) := by
    simpa only [add_zero] using htrace.add hr₂_lim
  have hbnd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ J n g) := by
    refine ⟨m.mass + 1, ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [hupp, (tendsto_order.mp hsum_lim).2 (m.mass + 1) (by linarith)] with n hn hlt
    exact hn.trans hlt.le
  refine ⟨hbnd, hcob, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, J n g ≤ m.mass + ε / 2 := by
    filter_upwards [hupp, (tendsto_order.mp hsum_lim).2 (m.mass + ε / 2) (by linarith)]
      with n hn hlt
    exact hn.trans hlt.le
  exact (Filter.limsup_le_of_le hcob hev).trans_lt (by linarith)

/-- **Kuznetsov–Bessel Spectral Large-Sieve Window Upper Bound (Single Majorant Form)**: for any
measurable spectral window `Ω ⊆ Θ` (WITHOUT requiring `IsContinuitySet μ_Pl Ω`) and any
`m : SpectralUpperMajorant transform μ_Pl (Ω.indicator 1)`,
`limsup_{n → ∞} ∫_Ω ‖B_n(θ)‖² d(μ_spec n) ≤ ∫_Θ T(m.upper)(θ) dμ_Pl(θ)`. -/
theorem limsup_bessel_spectral_window_le_majorant {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, Measurable (besselPeriodWeight (B n)))
    {I_geom : ℕ → 𝒜 → ℝ}
    (hrtf : ∀ (n : ℕ) (f : 𝒜), I_geom n f = ∫ θ, transform f θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun θ ↦ transform f θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      Tendsto (fun n ↦ I_geom n f) atTop (𝓝 (∫ θ, transform f θ ∂μ_Pl)))
    {Ω : Set Θ} (hΩ : MeasurableSet Ω)
    (m : SpectralUpperMajorant transform μ_Pl (Ω.indicator 1)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) ∧
      Filter.limsup (fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop ≤ m.mass := by
  let ν : ℕ → Measure Θ := fun n ↦ besselSpectralMeasure (μ_spec n) (B n)
  have hupp_ν : ∀ᶠ n in atTop, Integrable (transform m.upper) (ν n) := by
    filter_upwards [hint m.upper m.integrable_upper] with n hn
    exact integrable_besselSpectralMeasure_of_mul (hB n) hn
  have htrace_ν : Tendsto (fun n ↦ ∫ θ, transform m.upper θ ∂(ν n)) atTop (𝓝 m.mass) := by
    have hfun : (fun n ↦ ∫ θ, transform m.upper θ ∂(ν n)) = fun n ↦ I_geom n m.upper :=
      funext fun n ↦ (integral_besselSpectralMeasure (μ_spec n) (hB n)
        (transform m.upper)).trans (hrtf n m.upper).symm
    rw [hfun]; exact hlim m.upper m.integrable_upper
  have hwin_eq : (fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) =
      fun n ↦ ∫ θ, Ω.indicator (1 : Θ → ℝ) θ ∂(ν n) := funext fun n ↦ by
    rw [integral_indicator_one hΩ, measureReal_besselSpectralMeasure (μ_spec n) (hB n) hΩ]
  rw [hwin_eq]
  exact limsup_integral_le_of_spectralUpperMajorant (measurable_const.indicator hΩ)
    (fun θ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ) m hupp_ν htrace_ν

/-- **Continuity-Free Closure `limsup` Bound for Bessel Spectral Windows**: when `IsSandwichDense`
holds on a locally compact Hausdorff Borel space with outer-regular locally finite `μ_Pl`, EVERY
measurable relatively compact window `Ω` (`IsCompact (closure Ω)`, even when `μ_Pl (∂Ω) > 0`!)
satisfies `limsup_{n → ∞} ∫_Ω ‖B_n(θ)‖² d(μ_spec n) ≤ μ_Pl.real (closure Ω)`. -/
theorem limsup_bessel_spectral_window_le_closure {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular]
    (hdense : IsSandwichDense transform μ_Pl)
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, Measurable (besselPeriodWeight (B n)))
    {I_geom : ℕ → 𝒜 → ℝ}
    (hrtf : ∀ (n : ℕ) (f : 𝒜), I_geom n f = ∫ θ, transform f θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun θ ↦ transform f θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      Tendsto (fun n ↦ I_geom n f) atTop (𝓝 (∫ θ, transform f θ ∂μ_Pl)))
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω)) :
    Filter.limsup (fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop ≤
      μ_Pl.real (closure Ω) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨m, hm_mass⟩ := hdense.exists_spectralUpperMajorant_indicator_one hΩ_compact hε
  exact (limsup_bessel_spectral_window_le_majorant hB hrtf hint hlim hΩ_meas m).2.2.trans_lt
    hm_mass

end LimsupSpectralWindowBounds

/-! ### 3. Cauchy–Schwarz Off-Diagonal Bessel–Plancherel Correlation Inequality -/

section BesselCorrelationCauchySchwarz

/-- **Off-Diagonal Bessel–Plancherel Spectral Correlation** on a spectral window `Ω ⊆ Θ`:
`besselCorrelation μ Ω B₁ B₂ = ∫_{θ ∈ Ω} B₁(θ) · star(B₂(θ)) dμ(θ)`. -/
noncomputable def besselCorrelation {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (Ω : Set Θ)
    (B₁ B₂ : Θ → ℂ) : ℂ :=
  ∫ θ in Ω, B₁ θ * star (B₂ θ) ∂μ

/-- Conjugate symmetry `besselCorrelation μ Ω B₂ B₁ = star (besselCorrelation μ Ω B₁ B₂)`. -/
theorem besselCorrelation_conj_symm {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (Ω : Set Θ)
    (B₁ B₂ : Θ → ℂ) :
    besselCorrelation μ Ω B₂ B₁ = star (besselCorrelation μ Ω B₁ B₂) := by
  rw [besselCorrelation, besselCorrelation, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [← Complex.star_def, star_mul', star_star, mul_comm]

/-- `L¹`-integrability on `Ω` of `B₁(θ) * star(B₂(θ))` for `B₁, B₂ ∈ L²(μ|_Ω)`. -/
theorem integrableOn_besselCorrelation {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {Ω : Set Θ} {B₁ B₂ : Θ → ℂ} (h₁ : MemLp B₁ 2 (μ.restrict Ω))
    (h₂ : MemLp B₂ 2 (μ.restrict Ω)) :
    IntegrableOn (fun θ ↦ B₁ θ * star (B₂ θ)) Ω μ := by
  let ν := μ.restrict Ω
  let f₁ : Lp ℂ 2 ν := h₁.toLp B₁
  let f₂ : Lp ℂ 2 ν := h₂.toLp B₂
  have hint : Integrable (fun θ ↦ inner ℂ (f₂ θ) (f₁ θ)) ν := L2.integrable_inner f₂ f₁
  refine hint.congr ?_
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with θ hθ₁ hθ₂
  change (h₁.toLp B₁) θ * star ((h₂.toLp B₂) θ) = B₁ θ * star (B₂ θ)
  rw [hθ₁, hθ₂]

/-- Diagonal correlation identity `(besselCorrelation μ Ω B B).re = ∫_{θ ∈ Ω} ‖B θ‖ ^ 2 ∂μ` for
`B ∈ L²(μ|_Ω)`. -/
theorem besselCorrelation_self_re {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {Ω : Set Θ}
    {B : Θ → ℂ} (hB : MemLp B 2 (μ.restrict Ω)) :
    (besselCorrelation μ Ω B B).re = ∫ θ in Ω, ‖B θ‖ ^ 2 ∂μ := by
  have hint := integrableOn_besselCorrelation hB hB
  rw [besselCorrelation, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  change (B θ * star (B θ)).re = ‖B θ‖ ^ 2
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Bridge to `BesselPoincareOrbital.besselSpectralMeasure`: on measurable `Ω`, the diagonal
correlation real part equals `(besselSpectralMeasure μ B).real Ω`. -/
theorem besselCorrelation_self_eq_measureReal {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {Ω : Set Θ} (hΩ : MeasurableSet Ω) {B : Θ → ℂ} (hmeas : Measurable (besselPeriodWeight B))
    (hB : MemLp B 2 (μ.restrict Ω)) :
    (besselCorrelation μ Ω B B).re = (besselSpectralMeasure μ B).real Ω :=
  (besselCorrelation_self_re hB).trans (measureReal_besselSpectralMeasure μ hmeas hΩ).symm

/-- **Cauchy–Schwarz Off-Diagonal Bessel–Plancherel Correlation Inequality**: for any two
Bessel–Whittaker period profiles `B₁, B₂ ∈ L²(μ|_Ω)`,
`‖∫_Ω B₁(θ) bar(B₂(θ)) dμ(θ)‖² ≤ (∫_Ω ‖B₁(θ)‖² dμ(θ)) * (∫_Ω ‖B₂(θ)‖² dμ(θ))`. -/
theorem norm_integral_besselCorrelation_sq_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {Ω : Set Θ} {B₁ B₂ : Θ → ℂ} (h₁ : MemLp B₁ 2 (μ.restrict Ω))
    (h₂ : MemLp B₂ 2 (μ.restrict Ω)) :
    ‖∫ θ in Ω, B₁ θ * star (B₂ θ) ∂μ‖ ^ 2 ≤
      (∫ θ in Ω, ‖B₁ θ‖ ^ 2 ∂μ) * (∫ θ in Ω, ‖B₂ θ‖ ^ 2 ∂μ) := by
  let ν := μ.restrict Ω
  let f₁ : Lp ℂ 2 ν := h₁.toLp B₁
  let f₂ : Lp ℂ 2 ν := h₂.toLp B₂
  have hinner : inner ℂ f₂ f₁ = ∫ θ, B₁ θ * star (B₂ θ) ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with θ hθ₁ hθ₂
    change (h₁.toLp B₁) θ * star ((h₂.toLp B₂) θ) = B₁ θ * star (B₂ θ)
    rw [hθ₁, hθ₂]
  have hnorm_sq : ∀ {B : Θ → ℂ} (hB : MemLp B 2 ν), ‖hB.toLp B‖ ^ 2 = ∫ θ, ‖B θ‖ ^ 2 ∂ν := by
    intro B hB
    let f : Lp ℂ 2 ν := hB.toLp B
    have hself := L2.inner_def (𝕜 := ℂ) f f
    have hre : (inner ℂ f f).re = ‖f‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hre, hself, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
    refine integral_congr_ae ?_
    filter_upwards [hB.coeFn_toLp] with θ hθ
    change (inner ℂ ((hB.toLp B) θ) ((hB.toLp B) θ)).re = ‖B θ‖ ^ 2
    rw [hθ, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hcs : ‖inner ℂ f₂ f₁‖ ≤ ‖f₂‖ * ‖f₁‖ := norm_inner_le_norm f₂ f₁
  have hsq : ‖inner ℂ f₂ f₁‖ ^ 2 ≤ (‖f₁‖ ^ 2) * (‖f₂‖ ^ 2) := by
    have hmul := mul_le_mul hcs hcs (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith [show (‖f₂‖ * ‖f₁‖) * (‖f₂‖ * ‖f₁‖) = (‖f₁‖ ^ 2) * (‖f₂‖ ^ 2) by ring,
      show ‖inner ℂ f₂ f₁‖ * ‖inner ℂ f₂ f₁‖ = ‖inner ℂ f₂ f₁‖ ^ 2 by ring]
  rwa [hinner, hnorm_sq h₁, hnorm_sq h₂] at hsq

/-- Unsquared Cauchy–Schwarz correlation bound using `Real.sqrt` of the diagonal `L²` masses. -/
theorem norm_besselCorrelation_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {Ω : Set Θ}
    {B₁ B₂ : Θ → ℂ} (h₁ : MemLp B₁ 2 (μ.restrict Ω)) (h₂ : MemLp B₂ 2 (μ.restrict Ω)) :
    ‖besselCorrelation μ Ω B₁ B₂‖ ≤
      Real.sqrt (∫ θ in Ω, ‖B₁ θ‖ ^ 2 ∂μ) * Real.sqrt (∫ θ in Ω, ‖B₂ θ‖ ^ 2 ∂μ) := by
  have h0₁ : 0 ≤ ∫ θ in Ω, ‖B₁ θ‖ ^ 2 ∂μ :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [← Real.sqrt_mul h0₁, ← Real.sqrt_sq (norm_nonneg (besselCorrelation μ Ω B₁ B₂))]
  exact Real.sqrt_le_sqrt (norm_integral_besselCorrelation_sq_le h₁ h₂)

/-- **Asymptotic Off-Diagonal Kuznetsov–Bessel `limsup` Correlation Bound**: combining
`norm_integral_besselCorrelation_sq_le` with `SpectralUpperMajorant` bounds the `limsup` of squared
off-diagonal Bessel correlations over an arbitrary measurable window `Ω` by `m₁.mass * m₂.mass`. -/
theorem limsup_norm_besselCorrelation_sq_le {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ₁ μ₂ : Measure Θ}
    {μ_spec : ℕ → Measure Θ} {B₁ B₂ : ℕ → Θ → ℂ} {Ω : Set Θ} (hΩ : MeasurableSet Ω)
    (hB₁_lp : ∀ᶠ n in atTop, MemLp (B₁ n) 2 ((μ_spec n).restrict Ω))
    (hB₂_lp : ∀ᶠ n in atTop, MemLp (B₂ n) 2 ((μ_spec n).restrict Ω))
    (hB₁_meas : ∀ n : ℕ, Measurable (besselPeriodWeight (B₁ n)))
    (hB₂_meas : ∀ n : ℕ, Measurable (besselPeriodWeight (B₂ n)))
    (m₁ : SpectralUpperMajorant transform μ₁ (Ω.indicator 1))
    (m₂ : SpectralUpperMajorant transform μ₂ (Ω.indicator 1))
    (hint₁ : ∀ᶠ n in atTop, Integrable (fun θ ↦ transform m₁.upper θ * ‖B₁ n θ‖ ^ 2) (μ_spec n))
    (hint₂ : ∀ᶠ n in atTop, Integrable (fun θ ↦ transform m₂.upper θ * ‖B₂ n θ‖ ^ 2) (μ_spec n))
    (hlim₁ : Tendsto (fun n ↦ ∫ θ, transform m₁.upper θ * ‖B₁ n θ‖ ^ 2 ∂(μ_spec n))
      atTop (𝓝 m₁.mass))
    (hlim₂ : Tendsto (fun n ↦ ∫ θ, transform m₂.upper θ * ‖B₂ n θ‖ ^ 2 ∂(μ_spec n))
      atTop (𝓝 m₂.mass)) :
    Filter.limsup (fun n ↦ ‖besselCorrelation (μ_spec n) Ω (B₁ n) (B₂ n)‖ ^ 2) atTop ≤
      m₁.mass * m₂.mass := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ ‖besselCorrelation (μ_spec n) Ω (B₁ n) (B₂ n)‖ ^ 2) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hprod_lim := hlim₁.mul hlim₂
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt := (tendsto_order.mp hprod_lim).2 (m₁.mass * m₂.mass + ε / 2) (by linarith)
  have hdiag_le : ∀ {μ : Measure Θ} {B : ℕ → Θ → ℂ}
      (hBm : ∀ n, Measurable (besselPeriodWeight (B n)))
      (m : SpectralUpperMajorant transform μ (Ω.indicator 1)) {n : ℕ},
      Integrable (fun θ ↦ transform m.upper θ * ‖B n θ‖ ^ 2) (μ_spec n) →
      (∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) ≤ ∫ θ, transform m.upper θ * ‖B n θ‖ ^ 2 ∂(μ_spec n) :=
    fun {μ B} hBm m {n} hn ↦ by
      rw [← measureReal_besselSpectralMeasure (μ_spec n) (hBm n) hΩ, ← integral_indicator_one hΩ,
        ← integral_besselSpectralMeasure (μ_spec n) (hBm n) (transform m.upper)]
      exact integral_le_of_spectralUpperMajorant
        (measurable_const.indicator hΩ).aestronglyMeasurable
        (fun θ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ) m
        (integrable_besselSpectralMeasure_of_mul (hBm n) hn)
  have hev : ∀ᶠ n in atTop,
      ‖besselCorrelation (μ_spec n) Ω (B₁ n) (B₂ n)‖ ^ 2 ≤ m₁.mass * m₂.mass + ε / 2 := by
    filter_upwards [hB₁_lp, hB₂_lp, hint₁, hint₂, hlt] with n h₁ h₂ hi₁ hi₂ hprod_lt
    have hd₁ := hdiag_le hB₁_meas m₁ hi₁
    have hd₂ := hdiag_le hB₂_meas m₂ hi₂
    have h0₁ : 0 ≤ ∫ θ in Ω, ‖B₁ n θ‖ ^ 2 ∂(μ_spec n) :=
      setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h0₂ : 0 ≤ ∫ θ in Ω, ‖B₂ n θ‖ ^ 2 ∂(μ_spec n) :=
      setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact ((norm_integral_besselCorrelation_sq_le h₁ h₂).trans
      (mul_le_mul hd₁ hd₂ h0₂ (h0₁.trans hd₁))).trans hprod_lt.le
  exact (Filter.limsup_le_of_le hcob hev).trans_lt (by linarith)

end BesselCorrelationCauchySchwarz

/-! ### 4. Kloosterman Sums as `GL₂` Relative Orbital Integrals and Parseval Orthogonality -/

section KloostermanOrbitalAndParseval

private lemma star_coe_circle_inv (c : Circle) : star ((c⁻¹ : Circle) : ℂ) = (c : ℂ) :=
  (Circle.coe_inv_eq_conj c⁻¹).symm.trans (by rw [inv_inv])

private lemma star_coe_circle_eq_inv (c : Circle) : star (c : ℂ) = ((c⁻¹ : Circle) : ℂ) :=
  (Circle.coe_inv_eq_conj c).symm

/-- **Unit Kloosterman Sum** `S(ψ₁, ψ₂; R) = ∑_{u ∈ Rˣ} ψ₁(u) ψ₂(u⁻¹)`. -/
def unitKloostermanSum {R : Type*} [CommRing R] [Fintype Rˣ]
    (ψ₁ ψ₂ : Multiplicative R →* Circle) : ℂ :=
  ∑ u : Rˣ, (ψ₁ (Multiplicative.ofAdd (u : R)) : ℂ) *
    (ψ₂ (Multiplicative.ofAdd ((u⁻¹ : Rˣ) : R)) : ℂ)

/-- Involution symmetry `unitKloostermanSum ψ₁ ψ₂ = unitKloostermanSum ψ₂ ψ₁` via `u ↦ u⁻¹`. -/
theorem unitKloostermanSum_comm {R : Type*} [CommRing R] [Fintype Rˣ]
    (ψ₁ ψ₂ : Multiplicative R →* Circle) :
    unitKloostermanSum ψ₁ ψ₂ = unitKloostermanSum ψ₂ ψ₁ :=
  Fintype.sum_bijective (fun u : Rˣ ↦ u⁻¹) inv_bijective _ _ fun _ ↦ by rw [inv_inv, mul_comm]

/-- Complex conjugation sends `unitKloostermanSum ψ₁ ψ₂` to `unitKloostermanSum ψ₁⁻¹ ψ₂⁻¹`. -/
theorem star_unitKloostermanSum {R : Type*} [CommRing R] [Fintype Rˣ]
    (ψ₁ ψ₂ : Multiplicative R →* Circle) :
    star (unitKloostermanSum ψ₁ ψ₂) = unitKloostermanSum ψ₁⁻¹ ψ₂⁻¹ := by
  unfold unitKloostermanSum; rw [star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [star_mul', star_coe_circle_eq_inv, star_coe_circle_eq_inv]; rfl

/-- **Reality of Unit Kloosterman Sums**: `star (unitKloostermanSum ψ₁ ψ₂)` equals
`unitKloostermanSum ψ₁ ψ₂` via `u ↦ -u` (`(-u)⁻¹ = -(u⁻¹)`). -/
theorem unitKloostermanSum_conj_eq_self {R : Type*} [CommRing R] [Fintype Rˣ]
    (ψ₁ ψ₂ : Multiplicative R →* Circle) :
    star (unitKloostermanSum ψ₁ ψ₂) = unitKloostermanSum ψ₁ ψ₂ := by
  rw [star_unitKloostermanSum]; unfold unitKloostermanSum
  refine Fintype.sum_bijective (fun u : Rˣ ↦ -u) neg_bijective _ _ fun u ↦ ?_
  have hinv_neg : (((-u : Rˣ)⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) :=
    Units.inv_eq_of_mul_eq_one_right (u := -u) (by rw [Units.val_neg, neg_mul_neg]; exact u.val_inv)
  have hchar_inv : ∀ (ψ : Multiplicative R →* Circle) (x : R),
      ((ψ⁻¹ : Multiplicative R →* Circle) (Multiplicative.ofAdd x) : ℂ) =
        (ψ (Multiplicative.ofAdd (-x)) : ℂ) := fun ψ x ↦ by
    congr 1; change (ψ (Multiplicative.ofAdd x))⁻¹ = _; rw [ofAdd_neg, map_inv]
  rw [hchar_inv ψ₁ (u : R), hchar_inv ψ₂ ((u⁻¹ : Rˣ) : R), ← hinv_neg, Units.val_neg]

/-- Generic unitary character on `N(R) ≤ GL₂(R)` induced by `ψ : Multiplicative R →* Circle`. -/
def genericCharGL2 {R : Type*} [CommRing R] (ψ : Multiplicative R →* Circle) :
    unipotentUpperSubgroup R →* Circle where
  toFun h := ψ (Multiplicative.ofAdd (h.1.val 0 1))
  map_one' := by
    have h01 : ((1 : unipotentUpperSubgroup R).1.val 0 1) = 0 := rfl
    rw [h01, ofAdd_zero, map_one]
  map_mul' := by
    rintro ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩
    have hmul : (unipotentUpperHom R x * unipotentUpperHom R y) = unipotentUpperHom R (x * y) :=
      (map_mul (unipotentUpperHom R) x y).symm
    have h01_val : ∀ z : Multiplicative R,
        (unipotentUpperHom R z).val 0 1 = Multiplicative.toAdd z := fun z ↦ by
      change (if (0 : Fin 2) = 1 then 1 else
        if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then Multiplicative.toAdd z else 0) = _; simp
    change ψ (Multiplicative.ofAdd ((unipotentUpperHom R x * unipotentUpperHom R y).val 0 1)) = _
    rw [hmul, h01_val (x * y), h01_val x, h01_val y, toAdd_mul, ofAdd_add, map_mul]

private lemma genericCharGL2_equiv {R : Type*} [CommRing R] (ψ : Multiplicative R →* Circle)
    (x : R) : genericCharGL2 ψ (unipotentUpperEquiv R x) = ψ (Multiplicative.ofAdd x) := by
  change ψ (Multiplicative.ofAdd
    (if (0 : Fin 2) = 1 then 1 else if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then x else 0)) = _
  simp

private lemma genericCharGL2_inv {R : Type*} [CommRing R] (ψ : Multiplicative R →* Circle) :
    genericCharGL2 ψ⁻¹ = (genericCharGL2 ψ)⁻¹ :=
  MonoidHom.ext fun _ ↦ rfl

/-- **Bruhat Kloosterman Test Function on `GL₂(R)`**: indicator supported on the regular Bruhat
locus `{ n(u)⁻¹ w n(u⁻¹) | u ∈ Rˣ }` inside the long Weyl cell `N(R) w N(R)` (`w = [[0,1],[1,0]]`),
where `n(x)⁻¹ w n(y) = [[-x, 1 - x y], [1, y]]` satisfies `1 - x y = 0`. -/
def bruhatKloostermanTestFun (R : Type*) [CommRing R] [Fintype Rˣ] [DecidableEq R] :
    Matrix.GeneralLinearGroup (Fin 2) R → ℂ :=
  ∑ u : Rˣ,
    Pi.single
      (((unipotentUpperEquiv R (u : R) : unipotentUpperSubgroup R) :
          Matrix.GeneralLinearGroup (Fin 2) R)⁻¹ *
        weylLongGL2 R *
        ((unipotentUpperEquiv R ((u⁻¹ : Rˣ) : R) : unipotentUpperSubgroup R) :
          Matrix.GeneralLinearGroup (Fin 2) R))
      (1 : ℂ)

/-- Matrix-entry characterization on the big Bruhat cell `N(R) w N(R)`: evaluating
`bruhatKloostermanTestFun R` at `n(x)⁻¹ w n(y) = [[-x, 1 - x y], [1, y]]` equals `1` iff `x * y = 1`
(`1 - x * y = 0`), and `0` otherwise. -/
theorem bruhatKloostermanTestFun_apply_cell {R : Type*} [CommRing R] [Fintype Rˣ] [DecidableEq R]
    (x y : R) :
    bruhatKloostermanTestFun R
      (((unipotentUpperEquiv R x : unipotentUpperSubgroup R) :
          Matrix.GeneralLinearGroup (Fin 2) R)⁻¹ *
        weylLongGL2 R *
        ((unipotentUpperEquiv R y : unipotentUpperSubgroup R) :
          Matrix.GeneralLinearGroup (Fin 2) R)) =
      if x * y = 1 then 1 else 0 := by
  classical
  have hinj : Function.Injective
      (doubleCosetMap (unipotentUpperSubgroup R) (unipotentUpperSubgroup R) (weylLongGL2 R)) :=
    injective_doubleCosetMap_iff.mpr (isRegularCell_weylLongGL2 R)
  let dcm := doubleCosetMap (unipotentUpperSubgroup R) (unipotentUpperSubgroup R) (weylLongGL2 R)
  let pairOf : R → R → unipotentUpperSubgroup R × unipotentUpperSubgroup R :=
    fun a b ↦ (unipotentUpperEquiv R a, unipotentUpperEquiv R b)
  change (∑ u : Rˣ, Pi.single (M := fun _ ↦ ℂ) (dcm (pairOf (u : R) ((u⁻¹ : Rˣ) : R))) (1 : ℂ))
    (dcm (pairOf x y)) = _
  rw [Finset.sum_apply]
  by_cases hxy : x * y = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hxy)]
    let u : Rˣ := ⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩
    rw [Finset.sum_eq_single u]
    · exact Pi.single_eq_same (M := fun _ ↦ ℂ) (dcm (pairOf x y)) (1 : ℂ)
    · intro v _ hvu
      refine Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (fun heq ↦ hvu ?_) (1 : ℂ)
      have hpair : pairOf (v : R) ((v⁻¹ : Rˣ) : R) = pairOf x y := hinj heq.symm
      have hx_eq : (v : R) = (u : R) := by
        simpa only [pairOf, Equiv.symm_apply_apply] using
          congrArg (unipotentUpperEquiv R).symm (Prod.mk.inj hpair).1
      exact Units.ext hx_eq
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ u))
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxy h)]
    refine Finset.sum_eq_zero fun u _ ↦
      Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (fun heq ↦ hxy ?_) (1 : ℂ)
    have hpair : pairOf x y = pairOf (u : R) ((u⁻¹ : Rˣ) : R) := hinj heq
    have hx_eq : x = (u : R) := by
      simpa only [pairOf, Equiv.symm_apply_apply] using
        congrArg (unipotentUpperEquiv R).symm (Prod.mk.inj hpair).1
    have hy_eq : y = ((u⁻¹ : Rˣ) : R) := by
      simpa only [pairOf, Equiv.symm_apply_apply] using
        congrArg (unipotentUpperEquiv R).symm (Prod.mk.inj hpair).2
    rw [hx_eq, hy_eq, Units.mul_inv]

private lemma relativeOrbitalIntegral_finset_sum {G ι : Type*} [Group G] {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G)
    (S : Finset ι) (F : ι → G → ℂ) :
    relativeOrbitalIntegral ψ₁ ψ₂ γ (∑ i ∈ S, F i) =
      ∑ i ∈ S, relativeOrbitalIntegral ψ₁ ψ₂ γ (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, relativeOrbitalIntegral_zero]
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, relativeOrbitalIntegral_add, ih, Finset.sum_insert ha]

/-- **Bruhat Relative Orbital Realization of Kloosterman Sums**: for every finite commutative ring
`R` and unitary additive characters `ψ₁, ψ₂ : Multiplicative R →* Circle`, the `GL₂(R)` long-Weyl
relative orbital integral `J_{w}^{N, ψ₁; N, ψ₂⁻¹}(bruhatKloostermanTestFun R)` equals
`unitKloostermanSum ψ₁ ψ₂`. -/
theorem relativeOrbitalIntegral_weylLongGL2_kloosterman {R : Type*} [CommRing R] [Fintype R]
    [DecidableEq R] (ψ₁ ψ₂ : Multiplicative R →* Circle) :
    relativeOrbitalIntegral (genericCharGL2 ψ₁) (genericCharGL2 ψ₂⁻¹)
        (weylLongGL2 R) (bruhatKloostermanTestFun R) =
      unitKloostermanSum ψ₁ ψ₂ := by
  classical
  rw [bruhatKloostermanTestFun, relativeOrbitalIntegral_finset_sum]
  unfold unitKloostermanSum
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [relativeOrbitalIntegral_regular_single _ _ (isRegularCell_weylLongGL2 R),
    genericCharGL2_equiv, genericCharGL2_equiv, one_mul]
  congr 1
  exact star_coe_circle_inv (ψ₂ (Multiplicative.ofAdd ((u⁻¹ : Rˣ) : R)))

private lemma circle_exp_two_pi_int (k : ℤ) : Circle.exp (2 * Real.pi * (k : ℝ)) = 1 := by
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_one]
  have h : (↑(2 * Real.pi * (k : ℝ)) : ℂ) * Complex.I =
      (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- **Standard Unitary Additive Character on `ZMod q`** (`[NeZero q]`):
`zmodUnitAddChar q m (ofAdd x) = exp(2π i · ((m * x).val / q)) ∈ Circle`. -/
noncomputable def zmodUnitAddChar (q : ℕ) [NeZero q] (m : ZMod q) :
    Multiplicative (ZMod q) →* Circle where
  toFun x := Circle.exp (2 * Real.pi * (((m * Multiplicative.toAdd x).val : ℕ) : ℝ) / (q : ℝ))
  map_one' := by
    simp only [toAdd_one, mul_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
      Circle.exp_zero]
  map_mul' x y := by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    simp only [toAdd_mul, mul_add]
    set a := m * Multiplicative.toAdd x
    set b := m * Multiplicative.toAdd y
    let k : ℕ := (a.val + b.val) / q
    have hnat : (a + b).val + q * k = a.val + b.val := by
      dsimp only [k]; rw [ZMod.val_add, add_comm, Nat.div_add_mod]
    have hreal : (((a + b).val : ℕ) : ℝ) =
        ((a.val : ℕ) : ℝ) + ((b.val : ℕ) : ℝ) - (q : ℝ) * (k : ℝ) := by
      have hcast : (((a + b).val : ℕ) : ℝ) + (q : ℝ) * (k : ℝ) =
          ((a.val : ℕ) : ℝ) + ((b.val : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hexp : 2 * Real.pi * (((a + b).val : ℕ) : ℝ) / (q : ℝ) =
        (2 * Real.pi * ((a.val : ℕ) : ℝ) / (q : ℝ) +
          2 * Real.pi * ((b.val : ℕ) : ℝ) / (q : ℝ)) +
        2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) := by
      rw [hreal]; push_cast; field_simp [hq]; ring
    rw [hexp, Circle.exp_add, Circle.exp_add, circle_exp_two_pi_int, mul_one]

/-- Duality symmetry `ψ_m(x) = ψ_x(m)` on `ZMod q`. -/
theorem zmodUnitAddChar_swap (q : ℕ) [NeZero q] (m x : ZMod q) :
    zmodUnitAddChar q m (Multiplicative.ofAdd x) =
      zmodUnitAddChar q x (Multiplicative.ofAdd m) := by
  simp only [zmodUnitAddChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_comm]

/-- At frequency `m = 0`, `zmodUnitAddChar q 0 = 1`. -/
@[simp]
theorem zmodUnitAddChar_zero (q : ℕ) [NeZero q] : zmodUnitAddChar q 0 = 1 :=
  MonoidHom.ext fun x ↦ by
    simp only [zmodUnitAddChar, MonoidHom.coe_mk, OneHom.coe_mk, zero_mul, ZMod.val_zero,
      Nat.cast_zero, mul_zero, zero_div, Circle.exp_zero, MonoidHom.one_apply]

/-- Additivity in the frequency `zmodUnitAddChar q (m₁ + m₂) = zmodUnitAddChar q m₁ * ...`. -/
theorem zmodUnitAddChar_add (q : ℕ) [NeZero q] (m₁ m₂ : ZMod q) :
    zmodUnitAddChar q (m₁ + m₂) = zmodUnitAddChar q m₁ * zmodUnitAddChar q m₂ :=
  MonoidHom.ext fun x ↦ by
    rw [MonoidHom.mul_apply, ← ofAdd_toAdd x, zmodUnitAddChar_swap q (m₁ + m₂),
      zmodUnitAddChar_swap q m₁, zmodUnitAddChar_swap q m₂, ofAdd_add, map_mul]

/-- Frequency negation `zmodUnitAddChar q (-m) = (zmodUnitAddChar q m)⁻¹`. -/
theorem zmodUnitAddChar_neg (q : ℕ) [NeZero q] (m : ZMod q) :
    zmodUnitAddChar q (-m) = (zmodUnitAddChar q m)⁻¹ :=
  (inv_eq_of_mul_eq_one_right
    (by rw [← zmodUnitAddChar_add, add_neg_cancel, zmodUnitAddChar_zero])).symm

/-- Non-degeneracy of `zmodUnitAddChar`: for `x ≠ 0` in `ZMod q`, `ψ₁(x) ≠ 1`. -/
theorem zmodUnitAddChar_nontrivial {q : ℕ} [NeZero q] {x : ZMod q} (hx : x ≠ 0) :
    (zmodUnitAddChar q 1 (Multiplicative.ofAdd x) : ℂ) ≠ 1 := by
  intro heq
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx ((ZMod.val_eq_zero x).mp h0)
  have hx_lt : x.val < q := ZMod.val_lt x
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  set θ : ℝ := 2 * Real.pi * (x.val : ℝ) / (q : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp only [θ]; rw [div_lt_iff₀ hq_pos]
    nlinarith [Real.pi_pos, show (x.val : ℝ) < (q : ℝ) from Nat.cast_lt.mpr hx_lt]
  have hexp1 : Complex.exp (↑θ * Complex.I) = 1 := by
    simpa [zmodUnitAddChar, Circle.coe_exp, θ] using heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have him : θ = (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h
    linarith
  have hk_int1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith [Real.pi_pos])
  have hk_int2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
  omega

/-- **Complete Additive Character Orthogonality on `ZMod q`**:
`∑_{m : ZMod q} ψ_m(x) = q` if `x = 0`, and `0` otherwise. -/
theorem sum_zmodUnitAddChar (q : ℕ) [NeZero q] (x : ZMod q) :
    (∑ m : ZMod q, (zmodUnitAddChar q m (Multiplicative.ofAdd x) : ℂ)) =
      if x = 0 then (q : ℂ) else 0 := by
  split_ifs with hx
  · subst hx
    simp only [ofAdd_zero, map_one, Circle.coe_one, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · set S : ℂ := ∑ m : ZMod q, (zmodUnitAddChar q m (Multiplicative.ofAdd x) : ℂ)
    set ζ : ℂ := (zmodUnitAddChar q 1 (Multiplicative.ofAdd x) : ℂ)
    have hζ_ne : ζ ≠ 1 := zmodUnitAddChar_nontrivial hx
    have hshift : ζ * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m + 1) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ add_right_cancel h)
        (fun b _ ↦ ⟨b - 1, Finset.mem_univ _, sub_add_cancel b 1⟩) fun m _ ↦ ?_
      rw [add_comm m 1, zmodUnitAddChar_add, MonoidHom.mul_apply, Circle.coe_mul]
    have hzero : (ζ - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Dual Hermitian orthogonality `∑_{m : ZMod q} ψ_m(x) · star(ψ_m(y)) = q · δ_{x, y}`. -/
theorem sum_mul_star_zmodUnitAddChar (q : ℕ) [NeZero q] (x y : ZMod q) :
    (∑ m : ZMod q,
        (zmodUnitAddChar q m (Multiplicative.ofAdd x) : ℂ) *
          star (zmodUnitAddChar q m (Multiplicative.ofAdd y) : ℂ)) =
      if x = y then (q : ℂ) else 0 := by
  have hterm : ∀ m : ZMod q,
      (zmodUnitAddChar q m (Multiplicative.ofAdd x) : ℂ) *
          star (zmodUnitAddChar q m (Multiplicative.ofAdd y) : ℂ) =
        (zmodUnitAddChar q m (Multiplicative.ofAdd (x - y)) : ℂ) := fun m ↦ by
    rw [star_coe_circle_eq_inv, ← Circle.coe_mul, ← map_inv, ← ofAdd_neg, ← map_mul,
      ← ofAdd_add, ← sub_eq_add_neg]
  simp_rw [hterm, sum_zmodUnitAddChar q (x - y), sub_eq_zero]

/-- **Classical Kloosterman Sum** `S(m, n; q) = ∑_{u ∈ (ZMod q)ˣ} e((m u + n u⁻¹) / q)` realized
as `unitKloostermanSum` for `zmodUnitAddChar q m` and `zmodUnitAddChar q n`. -/
noncomputable def zmodKloostermanSum (q : ℕ) [NeZero q] (m n : ZMod q) : ℂ :=
  unitKloostermanSum (zmodUnitAddChar q m) (zmodUnitAddChar q n)

/-- **`GL₂(ZMod q)` Relative Orbital Realization of Classical Kloosterman Sums**: `S(m, n; q)` is
the long-Weyl relative orbital integral `J_w^{N, ψ_m; N, ψ_{-n}}(bruhatKloostermanTestFun)`. -/
theorem zmodKloostermanSum_eq_relativeOrbitalIntegral (q : ℕ) [NeZero q] (m n : ZMod q) :
    zmodKloostermanSum q m n =
      relativeOrbitalIntegral (genericCharGL2 (zmodUnitAddChar q m))
        (genericCharGL2 (zmodUnitAddChar q (-n)))
        (weylLongGL2 (ZMod q)) (bruhatKloostermanTestFun (ZMod q)) := by
  rw [zmodUnitAddChar_neg, relativeOrbitalIntegral_weylLongGL2_kloosterman, zmodKloostermanSum]

/-- Twisted involution symmetry `S(m, n; q) = S(n, m; q)`. -/
theorem zmodKloostermanSum_comm (q : ℕ) [NeZero q] (m n : ZMod q) :
    zmodKloostermanSum q m n = zmodKloostermanSum q n m :=
  unitKloostermanSum_comm (zmodUnitAddChar q m) (zmodUnitAddChar q n)

/-- Conjugate negation identity `star (S(m, n; q)) = S(-m, -n; q)`. -/
theorem star_zmodKloostermanSum_eq_neg (q : ℕ) [NeZero q] (m n : ZMod q) :
    star (zmodKloostermanSum q m n) = zmodKloostermanSum q (-m) (-n) := by
  rw [zmodKloostermanSum, star_unitKloostermanSum, ← zmodUnitAddChar_neg, ← zmodUnitAddChar_neg,
    zmodKloostermanSum]

/-- Simultaneous frequency negation invariance `S(-m, -n; q) = S(m, n; q)`. -/
theorem zmodKloostermanSum_neg_neg (q : ℕ) [NeZero q] (m n : ZMod q) :
    zmodKloostermanSum q (-m) (-n) = zmodKloostermanSum q m n :=
  (star_zmodKloostermanSum_eq_neg q m n).symm.trans
    (unitKloostermanSum_conj_eq_self (zmodUnitAddChar q m) (zmodUnitAddChar q n))

/-- **Reality of Classical Kloosterman Sums**: `star (S(m, n; q)) = S(m, n; q)`. -/
theorem star_zmodKloostermanSum (q : ℕ) [NeZero q] (m n : ZMod q) :
    star (zmodKloostermanSum q m n) = zmodKloostermanSum q m n :=
  unitKloostermanSum_conj_eq_self (zmodUnitAddChar q m) (zmodUnitAddChar q n)

/-- Every classical Kloosterman sum `S(m, n; q)` has vanishing imaginary part. -/
theorem zmodKloostermanSum_im_eq_zero (q : ℕ) [NeZero q] (m n : ZMod q) :
    (zmodKloostermanSum q m n).im = 0 := by
  have h := congrArg Complex.im (star_zmodKloostermanSum q m n)
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Trivial Kloosterman evaluation `S(0, 0; q) = φ(q)`. -/
@[simp]
theorem zmodKloostermanSum_zero_zero (q : ℕ) [NeZero q] :
    zmodKloostermanSum q 0 0 = (q.totient : ℂ) := by
  rw [zmodKloostermanSum, unitKloostermanSum, zmodUnitAddChar_zero]
  simp only [MonoidHom.one_apply, Circle.coe_one, mul_one, Finset.sum_const, Finset.card_univ,
    ZMod.card_units_eq_totient, nsmul_eq_mul]

/-- **Complete Character-Orthogonality Parseval Identity for Kloosterman Sums**: for every modulus
`q ≥ 1` (`[NeZero q]`) and every frequency `m : ZMod q`,
`∑_{n : ZMod q} ‖S(m, n; q)‖² = q · φ(q)`. -/
theorem sum_normSq_zmodKloostermanSum (q : ℕ) [NeZero q] (m : ZMod q) :
    (∑ n : ZMod q, ‖zmodKloostermanSum q m n‖ ^ 2) = (q : ℝ) * (q.totient : ℝ) := by
  have hcomplex : (∑ n : ZMod q, ((‖zmodKloostermanSum q m n‖ ^ 2 : ℝ) : ℂ)) =
      (q : ℂ) * (q.totient : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    simp_rw [hnorm, zmodKloostermanSum, unitKloostermanSum, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_mul']
    rw [Finset.sum_comm]
    have hreord : ∀ u : (ZMod q)ˣ,
        (∑ n : ZMod q, ∑ v : (ZMod q)ˣ,
          (zmodUnitAddChar q m (Multiplicative.ofAdd (u : ZMod q)) : ℂ) *
            (zmodUnitAddChar q n (Multiplicative.ofAdd ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) : ℂ) *
            (star (zmodUnitAddChar q m (Multiplicative.ofAdd (v : ZMod q)) : ℂ) *
              star (zmodUnitAddChar q n
                (Multiplicative.ofAdd ((v⁻¹ : (ZMod q)ˣ) : ZMod q)) : ℂ))) = (q : ℂ) := by
      intro u
      rw [Finset.sum_comm]
      have hfactor : ∀ v : (ZMod q)ˣ,
          (∑ n : ZMod q,
            (zmodUnitAddChar q m (Multiplicative.ofAdd (u : ZMod q)) : ℂ) *
              (zmodUnitAddChar q n (Multiplicative.ofAdd ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) : ℂ) *
              (star (zmodUnitAddChar q m (Multiplicative.ofAdd (v : ZMod q)) : ℂ) *
                star (zmodUnitAddChar q n
                  (Multiplicative.ofAdd ((v⁻¹ : (ZMod q)ˣ) : ZMod q)) : ℂ))) =
          ((zmodUnitAddChar q m (Multiplicative.ofAdd (u : ZMod q)) : ℂ) *
            star (zmodUnitAddChar q m (Multiplicative.ofAdd (v : ZMod q)) : ℂ)) *
          if ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = ((v⁻¹ : (ZMod q)ˣ) : ZMod q) then (q : ℂ) else 0 := by
        intro v
        rw [← sum_mul_star_zmodUnitAddChar, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hfactor]
      rw [Finset.sum_eq_single u]
      · simp only [ite_true]
        rw [star_coe_circle_eq_inv, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
      · intro v _ hvu
        have hne : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ ((v⁻¹ : (ZMod q)ˣ) : ZMod q) :=
          fun h ↦ hvu (inv_injective (Units.ext h.symm))
        simp only [hne, ite_false, mul_zero]
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ u))
    simp_rw [hreord, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, mul_comm]
  exact_mod_cast hcomplex

/-- Double-frequency Parseval second moment `∑_{m, n : ZMod q} ‖S(m, n; q)‖² = q² · φ(q)`. -/
theorem sum_double_normSq_zmodKloostermanSum (q : ℕ) [NeZero q] :
    (∑ m : ZMod q, ∑ n : ZMod q, ‖zmodKloostermanSum q m n‖ ^ 2) =
      (q : ℝ) ^ 2 * (q.totient : ℝ) := by
  simp_rw [sum_normSq_zmodKloostermanSum, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  ring

end KloostermanOrbitalAndParseval

/-! ### 5. Explicit `q = 3` Kloosterman Evaluation and Spectral Sharpness Counterexamples -/

section ExplicitEvaluationsAndSharpness

private lemma univ_zmod_three : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hcast : (x.val : ZMod 3) = x := ZMod.natCast_zmod_val x
  have hlt : x.val < 3 := ZMod.val_lt x
  match h : x.val, hlt with
  | 0, _ => left; rw [← hcast, h]; norm_num
  | 1, _ => right; left; rw [← hcast, h]; norm_num
  | 2, _ => right; right; rw [← hcast, h]; norm_num
  | n + 3, _ => exact False.elim (by omega)

private lemma zmod_three_distinct :
    (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 := by
  have hv0 : (0 : ZMod 3).val = 0 := ZMod.val_zero
  have hv1 : (1 : ZMod 3).val = 1 := ZMod.val_one 3
  have hv2 : (2 : ZMod 3).val = 2 := ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg ZMod.val h; omega
  · have := congrArg ZMod.val h; omega
  · have := congrArg ZMod.val h; omega

private lemma two_mul_two_zmod_three : (2 : ZMod 3) * 2 = 1 := by
  change ((4 : ℕ) : ZMod 3) = 1
  rw [show (4 : ℕ) = 3 + 1 by norm_num, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma two_add_two_zmod_three : (2 : ZMod 3) + 2 = 1 := by
  rw [show (2 : ZMod 3) + 2 = 2 * 2 by ring]; exact two_mul_two_zmod_three

private lemma sum_units_zmod_three (F : (ZMod 3)ˣ → ℂ) :
    (∑ u : (ZMod 3)ˣ, F u) =
      F (Units.mkOfMulEqOne 1 1 (by norm_num)) +
        F (Units.mkOfMulEqOne 2 2 two_mul_two_zmod_three) := by
  let u₁ : (ZMod 3)ˣ := Units.mkOfMulEqOne 1 1 (by norm_num)
  let u₂ : (ZMod 3)ˣ := Units.mkOfMulEqOne 2 2 two_mul_two_zmod_three
  have hu_ne : u₁ ≠ u₂ := fun h ↦ zmod_three_distinct.2.2 (congrArg Units.val h)
  have hunits : (Finset.univ : Finset (ZMod 3)ˣ) = {u₁, u₂} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hmem : (u : ZMod 3) ∈ ({0, 1, 2} : Finset (ZMod 3)) :=
      univ_zmod_three ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | h2
    · exact False.elim (Units.ne_zero u h0)
    · left; exact Units.ext h1
    · right; exact Units.ext h2
  rw [hunits, Finset.sum_pair hu_ne]

private lemma sum_zeta_three_eq_neg_one :
    (zmodUnitAddChar 3 1 (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) +
      (zmodUnitAddChar 3 1 (Multiplicative.ofAdd (2 : ZMod 3)) : ℂ) = -1 := by
  obtain ⟨h01, h02, h12⟩ := zmod_three_distinct
  have hsum0 : (∑ m : ZMod 3, (zmodUnitAddChar 3 m (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ)) = 0 :=
    by simpa only [h01.symm, ite_false] using sum_zmodUnitAddChar 3 1
  rw [univ_zmod_three, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at hsum0
  have h0_eq : (zmodUnitAddChar 3 0 (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) = 1 := by
    rw [zmodUnitAddChar_zero, MonoidHom.one_apply, Circle.coe_one]
  rw [h0_eq, zmodUnitAddChar_swap 3 2 1] at hsum0
  linear_combination hsum0

/-- Explicit Ramanujan sum modulo `3`: `S(1, 0; 3) = -1` (proved algebraically from character
orthogonality). -/
theorem zmodKloostermanSum_three_one_zero : zmodKloostermanSum 3 1 0 = -1 := by
  rw [zmodKloostermanSum, unitKloostermanSum, sum_units_zmod_three]
  simp only [zmodUnitAddChar_zero, MonoidHom.one_apply, Circle.coe_one, mul_one,
    Units.val_mkOfMulEqOne]
  exact sum_zeta_three_eq_neg_one

/-- **Explicit Classical Kloosterman Evaluation at `q = 3`**: `S(1, 1; 3) = -1`, proved purely from
cubic character orthogonality `1 + ζ₃ + ζ₃² = 0`. -/
theorem zmodKloostermanSum_three_one_one : zmodKloostermanSum 3 1 1 = -1 := by
  rw [zmodKloostermanSum, unitKloostermanSum, sum_units_zmod_three]
  change (zmodUnitAddChar 3 1 (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) *
      (zmodUnitAddChar 3 1 (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) +
    (zmodUnitAddChar 3 1 (Multiplicative.ofAdd (2 : ZMod 3)) : ℂ) *
      (zmodUnitAddChar 3 1 (Multiplicative.ofAdd (2 : ZMod 3)) : ℂ) = -1
  have hmul : ∀ a : ZMod 3,
      (zmodUnitAddChar 3 1 (Multiplicative.ofAdd a) : ℂ) *
        (zmodUnitAddChar 3 1 (Multiplicative.ofAdd a) : ℂ) =
      (zmodUnitAddChar 3 1 (Multiplicative.ofAdd (a + a)) : ℂ) := fun a ↦ by
    rw [← Circle.coe_mul, ← (zmodUnitAddChar 3 1).map_mul, ← ofAdd_add]
  rw [hmul 1, hmul 2, show (1 : ZMod 3) + 1 = 2 by norm_num, two_add_two_zmod_three, add_comm]
  exact sum_zeta_three_eq_neg_one

/-- Explicit twisted Kloosterman evaluation modulo `3`: `S(1, 2; 3) = 2` (since `u + 2 u⁻¹ = 0` in
`ZMod 3` for every `u ∈ (ZMod 3)ˣ`, matching Parseval `(-1)² + (-1)² + 2² = 6 = 3 · φ(3)`). -/
theorem zmodKloostermanSum_three_one_two : zmodKloostermanSum 3 1 2 = 2 := by
  rw [zmodKloostermanSum, unitKloostermanSum, sum_units_zmod_three]
  change (zmodUnitAddChar 3 1 (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) *
      (zmodUnitAddChar 3 2 (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) +
    (zmodUnitAddChar 3 1 (Multiplicative.ofAdd (2 : ZMod 3)) : ℂ) *
      (zmodUnitAddChar 3 2 (Multiplicative.ofAdd (2 : ZMod 3)) : ℂ) = 2
  have hterm : ∀ x : ZMod 3,
      (zmodUnitAddChar 3 1 (Multiplicative.ofAdd x) : ℂ) *
        (zmodUnitAddChar 3 2 (Multiplicative.ofAdd x) : ℂ) = 1 := fun x ↦ by
    have h12_zero : (1 : ZMod 3) + 2 = 0 := by
      change ((3 : ℕ) : ZMod 3) = 0; exact ZMod.natCast_self 3
    rw [← Circle.coe_mul, ← MonoidHom.mul_apply, ← zmodUnitAddChar_add, h12_zero,
      zmodUnitAddChar_zero, MonoidHom.one_apply, Circle.coe_one]
  rw [hterm 1, hterm 2]
  norm_num

/-- **Concrete `GL₂(ZMod 3)` Kloosterman Orbital & Parseval Witness**: witnesses nontriviality of
`genericCharGL2`, exact Bruhat orbital integral evaluation `J_w(bruhatKloostermanTestFun) = -1` for
`S(1, 1; 3)`, and the Parseval second moment `∑_{n : ZMod 3} ‖S(1, n; 3)‖² = 6`. -/
theorem exists_gl2_zmod3_kloosterman_orbital_moment :
    let ψ₁ := genericCharGL2 (zmodUnitAddChar 3 1)
    let f_Kl := bruhatKloostermanTestFun (ZMod 3)
    ψ₁ ≠ 1 ∧
      relativeOrbitalIntegral ψ₁ ψ₁⁻¹ (weylLongGL2 (ZMod 3)) f_Kl = -1 ∧
      (∑ n : ZMod 3, ‖zmodKloostermanSum 3 1 n‖ ^ 2) = 6 := by
  dsimp only
  refine ⟨fun h1 ↦ ?_, ?_, ?_⟩
  · have heval : (genericCharGL2 (zmodUnitAddChar 3 1)
        (unipotentUpperEquiv (ZMod 3) 1) : ℂ) = 1 := by
      rw [h1, MonoidHom.one_apply, Circle.coe_one]
    rw [genericCharGL2_equiv] at heval
    exact zmodUnitAddChar_nontrivial zmod_three_distinct.1.symm heval
  · rw [← genericCharGL2_inv, relativeOrbitalIntegral_weylLongGL2_kloosterman]
    exact zmodKloostermanSum_three_one_one
  · obtain ⟨h01, h02, h12⟩ := zmod_three_distinct
    rw [univ_zmod_three, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12,
      zmodKloostermanSum_three_one_zero, zmodKloostermanSum_three_one_one,
      zmodKloostermanSum_three_one_two]
    norm_num

/-- **Boundary-Atom `limsup` Sharpness on `ℝ` Without Continuity-Set Hypotheses**: for
`μ_Pl = Measure.dirac 0 + volume` and `Ω = (0, 1]`, `Ω` is NOT a `μ_Pl`-continuity set
(`μ_Pl (frontier Ω) = 1`), `μ_Pl.real Ω = 1` while `μ_Pl.real (closure Ω) = 2`, the drifting
sequence `ν_n = Measure.dirac (1 / (n + 1)) + volume` converges to `μ_Pl` on all `φ ∈ C_c(ℝ, ℝ)`,
and `(ν_n).real Ω = 2` attains the `SpectralUpperMajorant` closure bound `2` with equality. -/
theorem exists_boundary_atom_limsup_majorant_sharpness :
    let μ_Pl : Measure ℝ := Measure.dirac 0 + volume
    let Ω : Set ℝ := Set.Ioc (0 : ℝ) 1
    let ν : ℕ → Measure ℝ := fun n ↦ Measure.dirac (1 / ((n : ℝ) + 1)) + volume
    ¬ IsContinuitySet μ_Pl Ω ∧
      μ_Pl.real Ω = 1 ∧
      μ_Pl.real (closure Ω) = 2 ∧
      (∀ {ε : ℝ}, 0 < ε →
        ∃ m : SpectralUpperMajorant (compactlySupportedToFun ℝ) μ_Pl (Ω.indicator 1),
          m.mass < 2 + ε) ∧
      (∀ φ : CompactlySupportedContinuousMap ℝ ℝ,
        Tendsto (fun n ↦ ∫ x, compactlySupportedToFun ℝ φ x ∂(ν n)) atTop
          (𝓝 (∫ x, compactlySupportedToFun ℝ φ x ∂μ_Pl))) ∧
      Filter.limsup (fun n ↦ (ν n).real Ω) atTop = 2 := by
  dsimp only
  let μ_Pl : Measure ℝ := Measure.dirac 0 + volume
  let Ω : Set ℝ := Set.Ioc (0 : ℝ) 1
  let ν : ℕ → Measure ℝ := fun n ↦ Measure.dirac (1 / ((n : ℝ) + 1)) + volume
  have hfront : frontier Ω = {0, 1} := frontier_Ioc zero_lt_one
  have hnot_cont : ¬ IsContinuitySet μ_Pl Ω := by
    rw [isContinuitySet_iff, hfront, add_apply]
    have h0_mem : (0 : ℝ) ∈ ({(0 : ℝ), 1} : Set ℝ) := Set.mem_insert 0 {1}
    rw [Measure.dirac_apply_of_mem h0_mem]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add)
  have hμ_Ω : μ_Pl.real Ω = 1 := by
    have h0_not : (0 : ℝ) ∉ Ω := fun h ↦ lt_irrefl 0 h.1
    rw [Measure.real, add_apply, Measure.dirac_apply' 0 measurableSet_Ioc,
      Set.indicator_of_notMem h0_not, zero_add, Real.volume_Ioc]
    norm_num
  have hcl_eq : closure Ω = Set.Icc (0 : ℝ) 1 := closure_Ioc zero_ne_one
  have hμ_cl : μ_Pl.real (closure Ω) = 2 := by
    have h0_cl : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [hcl_eq, Measure.real, add_apply, Measure.dirac_apply_of_mem h0_cl, Real.volume_Icc]
    norm_num
  refine ⟨hnot_cont, hμ_Ω, hμ_cl, fun {ε} hε ↦ ?_, fun φ ↦ ?_, ?_⟩
  · have hIcc_compact : IsCompact (closure (Set.Icc (0 : ℝ) 1)) := by
      rw [closure_Icc]; exact isCompact_Icc
    obtain ⟨m_leb, hm_nonneg, hm_leb⟩ := exists_cc_upperMajorant_compact_closure
      (volume : Measure ℝ) hIcc_compact (w := (1 : ℝ → ℝ)) continuous_const
      (fun _ ↦ zero_le_one) hε
    let φ₀ := m_leb.upper
    let ψ : CompactlySupportedContinuousMap ℝ ℝ :=
      ⟨⟨fun x ↦ min (φ₀ x) 1, φ₀.toContinuousMap.continuous.min continuous_const⟩,
        HasCompactSupport.of_support_subset_isCompact φ₀.hasCompactSupport.isCompact fun x hx ↦
          subset_tsupport _ fun h0 ↦ hx (by
            change min (φ₀ x) 1 = 0; rw [h0, min_eq_left zero_le_one])⟩
    have hψ_leb : Integrable (⇑ψ) (volume : Measure ℝ) :=
      ψ.toContinuousMap.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
    have hψ_int : Integrable (⇑ψ) μ_Pl := integrable_add_measure.mpr
      ⟨integrable_dirac (by simp only [eNorm_lt_top]), hψ_leb⟩
    have hle_ψ : ∀ x : ℝ, Ω.indicator (1 : ℝ → ℝ) x ≤ ψ x := fun x ↦ by
      by_cases hx : x ∈ Ω
      · have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
        have h1 : (1 : ℝ) ≤ φ₀ x := by
          have h := m_leb.le_upper x
          rw [Set.indicator_of_mem hxIcc, Pi.one_apply] at h; exact h
        change Ω.indicator (1 : ℝ → ℝ) x ≤ min (φ₀ x) 1
        rw [Set.indicator_of_mem hx, Pi.one_apply]; exact le_min h1 le_rfl
      · rw [Set.indicator_of_notMem hx]; exact le_min (hm_nonneg x) zero_le_one
    refine ⟨⟨ψ, hle_ψ, hψ_int⟩, ?_⟩
    change (∫ x, ⇑ψ x ∂(Measure.dirac 0 + volume)) < 2 + ε
    rw [integral_add_measure (integrable_dirac (by simp only [eNorm_lt_top])) hψ_leb,
      integral_dirac]
    have hψ0 : ψ 0 ≤ 1 := min_le_right _ _
    have hψ_le_φ : (∫ x, ⇑ψ x ∂(volume : Measure ℝ)) ≤ m_leb.mass :=
      integral_mono hψ_leb m_leb.integrable_upper fun x ↦ min_le_left _ _
    have hvol_cl : (∫ x in closure (Set.Icc (0 : ℝ) 1), (1 : ℝ → ℝ) x ∂(volume : Measure ℝ)) =
        1 := by
      rw [closure_Icc, ← integral_indicator measurableSet_Icc,
        integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le zero_le_one]
      norm_num
    rw [hvol_cl] at hm_leb
    linarith
  · have hφ_leb : Integrable (compactlySupportedToFun ℝ φ) (volume : Measure ℝ) :=
      φ.toContinuousMap.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hfun : (fun n : ℕ ↦ ∫ x, compactlySupportedToFun ℝ φ x ∂(ν n)) =
        fun n : ℕ ↦ φ (1 / ((n : ℝ) + 1)) +
          ∫ x, compactlySupportedToFun ℝ φ x ∂(volume : Measure ℝ) := funext fun n ↦ by
      rw [integral_add_measure (integrable_dirac (by simp only [eNorm_lt_top])) hφ_leb,
        integral_dirac]; rfl
    rw [hfun, integral_add_measure (integrable_dirac (by simp only [eNorm_lt_top])) hφ_leb,
      integral_dirac]
    exact ((φ.toContinuousMap.continuous.tendsto 0).comp hseq).add tendsto_const_nhds
  · have hν_two : (fun n : ℕ ↦ (ν n).real Ω) = fun _ ↦ (2 : ℝ) := funext fun n ↦ by
      have hmem : (1 : ℝ) / ((n : ℝ) + 1) ∈ Ω := ⟨by positivity,
        (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      rw [Measure.real, add_apply, Measure.dirac_apply_of_mem hmem, Real.volume_Ioc]; norm_num
    rw [hν_two, Filter.limsup_const]

/-- **Strict Non-Vacuity Witness for Off-Diagonal Bessel Correlation Cauchy–Schwarz**: on
`μ = Measure.dirac 0 + Measure.dirac 1` over `Ω = Set.univ` with linearly independent profiles
`B₁(θ) = 1` and `B₂(θ) = θ + 1`, `B₁, B₂ ∈ L²(μ|_Ω)` satisfy
`‖besselCorrelation μ Ω B₁ B₂‖ ^ 2 = 9 < 10 = (∫_Ω ‖B₁‖² dμ) * (∫_Ω ‖B₂‖² dμ)`. -/
theorem exists_besselCorrelation_cauchy_schwarz_strict :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let Ω : Set ℝ := Set.univ
    let B₁ : ℝ → ℂ := fun _ ↦ 1
    let B₂ : ℝ → ℂ := fun θ ↦ (θ : ℂ) + 1
    MemLp B₁ 2 (μ.restrict Ω) ∧
      MemLp B₂ 2 (μ.restrict Ω) ∧
      ‖besselCorrelation μ Ω B₁ B₂‖ ^ 2 = 9 ∧
      (∫ θ in Ω, ‖B₁ θ‖ ^ 2 ∂μ) * (∫ θ in Ω, ‖B₂ θ‖ ^ 2 ∂μ) = 10 := by
  dsimp only
  let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
  let B₁ : ℝ → ℂ := fun _ ↦ 1
  let B₂ : ℝ → ℂ := fun θ ↦ (θ : ℂ) + 1
  have hres : μ.restrict Set.univ = μ := Measure.restrict_univ
  have h₁ : MemLp B₁ 2 (μ.restrict Set.univ) := by
    rw [hres]
    exact MemLp.of_bound aestronglyMeasurable_const 1 (Eventually.of_forall fun _ ↦ by simp [B₁])
  have h₂ : MemLp B₂ 2 (μ.restrict Set.univ) := by
    rw [hres]
    have hm : MeasurableSet {x : ℝ | ‖B₂ x‖ ≤ 2} :=
      (isClosed_le (Complex.continuous_ofReal.add continuous_const).norm
        continuous_const).measurableSet
    have hae_two : ∀ᵐ θ ∂μ, ‖B₂ θ‖ ≤ 2 := by
      rw [ae_add_measure_iff, ae_dirac_iff hm, ae_dirac_iff hm]
      exact ⟨by simp only [B₂, Complex.ofReal_zero, zero_add, norm_one]; norm_num,
        by norm_num [B₂]⟩
    exact MemLp.of_bound (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      2 hae_two
  have hcorr : besselCorrelation μ Set.univ B₁ B₂ = 3 := by
    rw [besselCorrelation, hres,
      integral_add_measure (integrable_dirac (by simp only [eNorm_lt_top]))
        (integrable_dirac (by simp only [eNorm_lt_top])), integral_dirac, integral_dirac]
    simp only [B₁, B₂, one_mul, Complex.ofReal_zero, zero_add, star_one, Complex.ofReal_one,
      star_add]; norm_num
  have hnorm₁ : (∫ θ in Set.univ, ‖B₁ θ‖ ^ 2 ∂μ) = 2 := by
    rw [hres, integral_add_measure (integrable_dirac (by simp only [eNorm_lt_top]))
      (integrable_dirac (by simp only [eNorm_lt_top])), integral_dirac, integral_dirac]
    norm_num [B₁]
  have hnorm₂ : (∫ θ in Set.univ, ‖B₂ θ‖ ^ 2 ∂μ) = 5 := by
    rw [hres, integral_add_measure (integrable_dirac (by simp only [eNorm_lt_top]))
      (integrable_dirac (by simp only [eNorm_lt_top])), integral_dirac, integral_dirac]
    have h2 : ‖((1 : ℝ) : ℂ) + 1‖ = 2 := by
      rw [Complex.ofReal_one, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    simp only [B₂, Complex.ofReal_zero, zero_add, norm_one, h2]; norm_num
  refine ⟨h₁, h₂, by rw [hcorr]; norm_num, by rw [hnorm₁, hnorm₂]; norm_num⟩

end ExplicitEvaluationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
