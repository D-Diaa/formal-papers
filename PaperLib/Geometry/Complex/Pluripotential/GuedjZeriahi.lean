/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import PaperLib.Geometry.ComplexGeometricAnalysis.Pluripotential
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejReduction
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejYau

/-!
# Kołodziej's $L^\infty$ Estimate and Guedj–Zeriahi Weighted Finite-Energy Monge–Ampère Theory

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module (in
namespace `PaperLib.Geometry.Complex.Pluripotential`) develops global pluripotential theory on
compact connected Hausdorff Kähler manifolds and proves Kołodziej's $L^p$–$L^\infty$ existence and
oscillation theorem (`kolodziej_lp_linfty_mongeAmpere`). It registers the single canonical published
Guedj–Zeriahi–Dinew concave weighted finite-energy Monge–Ampère characterization and uniqueness
theorem (`guedjZeriahi_weightedEnergy_existsUnique_iff`) as a `megatheorem`, derives the full-mass
characterization (`guedjZeriahi_fullMass_iff_isNonPluripolar`), Dinew's uniqueness theorem
(`dinew_fullMass_unique`), the finite-energy characterization (`guedjZeriahi_finiteEnergy_iff`),
`guedjZeriahi_dinew_mongeAmpere`, and standard corollaries as `@[megatheorem_corollary]`s, and
proves base-case witnesses and hypothesis-sharpness counterexamples under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.Complex.Pluripotential.kahlerMeasure`: canonical Borel volume measure
  `ω^n / n!` associated to a Kähler form `σ`.
* `PaperLib.Geometry.Complex.Pluripotential.IsKahlerPSH`: `σ`-plurisubharmonic functions
  `u ∈ PSH(M, σ)`.
* `PaperLib.Geometry.Complex.Pluripotential.IsPluripolar`: `σ`-pluripolar subsets of `M`.
* `PaperLib.Geometry.Complex.Pluripotential.IsNonPluripolarMeasure`: Borel measures vanishing on
  all measurable `σ`-pluripolar sets.
* `PaperLib.Geometry.Complex.Pluripotential.IsFullMassMASolution`: full-mass Monge–Ampère
  solutions `u ∈ ℰ(M, σ)`.
* `PaperLib.Geometry.Complex.Pluripotential.IsFiniteEnergyMASolution`: finite-energy Monge–Ampère
  solutions `u ∈ ℰ¹(M, σ)`.
* `PaperLib.Geometry.Complex.Pluripotential.mongeAmpereWeightExt`: extended-nonnegative lift of a
  real energy weight `f : ℝ → ℝ` sending `⊤ ↦ ⊤`.
* `PaperLib.Geometry.Complex.Pluripotential.IsWeightedEnergyMASolution`: `f`-weighted finite-energy
  Monge–Ampère solutions `u ∈ ℰ_χ(M, σ)` (`χ(s) = -f(-s)`).

## Main results

* `PaperLib.Geometry.Complex.Pluripotential.kolodziej_lp_linfty_mongeAmpere`: Kołodziej's
  $L^p$–$L^\infty$ existence, uniqueness, and uniform oscillation estimate (`1 < p < ∞`), proved
  under standard Lean axioms, with corollaries `kolodziej_existsUnique_continuous_of_lp_density`,
  `kolodziej_existsUnique_continuous_finiteEnergy_of_lp_density`,
  `kolodziej_osc_bound_of_lp_density`, and `kolodziej_continuous_of_klt_dominated_density`.
* Canonical `megatheorem` pillar:
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_weightedEnergy_existsUnique_iff`.
* `@[megatheorem_corollary]` results:
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_fullMass_iff_isNonPluripolar`,
  `PaperLib.Geometry.Complex.Pluripotential.dinew_fullMass_unique`,
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_finiteEnergy_iff`,
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_dinew_mongeAmpere`,
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_existsUnique_fullMass_iff`,
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_existsUnique_finiteEnergy_iff`,
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_existsUnique_fullMass_of_isNonPluripolar`,
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_existsUnique_withDensity`,
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_existsUnique_l1_density`,
  `PaperLib.Geometry.Complex.Pluripotential.guedjZeriahi_existsUnique_finiteEnergy_of_le_smul`,
  and `guedjZeriahi_existsUnique_finiteEnergy_of_bounded_density`.
* Base-case Borel identification and sharpness results (under standard Lean axioms):
  `PaperLib.Geometry.Complex.Pluripotential.borelSpace_gaussianComplexTorus`,
  `PaperLib.Geometry.Complex.Pluripotential.not_isNonPluripolarMeasure_dirac_of_isPluripolar`,
  `PaperLib.Geometry.Complex.Pluripotential.mass_normalization_sharpness_onePoint`,
  `PaperLib.Geometry.Complex.Pluripotential.klt_disk_exponent_one_sharpness`, and
  `PaperLib.Geometry.Complex.Pluripotential.weightedEnergy_weight_hypotheses_sharpness`.

## References

* S. Kołodziej, *The complex Monge-Ampère equation*, Acta Math. **180** (1998), no. 1, 69–117,
  DOI: `10.1007/bf02392879`.
* V. Guedj and A. Zeriahi, *The weighted Monge-Ampère energy of quasiplurisubharmonic functions*,
  J. Funct. Anal. **250** (2007), no. 2, 442–482, Theorems A, B, and 4.2,
  DOI: `10.1016/j.jfa.2007.04.018`.
* S. Dinew, *Uniqueness in $\mathcal{E}(X, \omega)$*, J. Funct. Anal. **256** (2009), no. 7,
  2113–2122, Theorem 1, DOI: `10.1016/j.jfa.2009.01.019`.
* S. Boucksom, P. Eyssidieux, V. Guedj, and A. Zeriahi, *Monge-Ampère equations in big cohomology
  classes*, Acta Math. **205** (2010), 199–262, Theorem 3.1, DOI: `10.1007/s11511-010-0054-7`.
* V. Guedj and A. Zeriahi, *Degenerate Complex Monge–Ampère Equations*, EMS Tracts in Mathematics
  **26**, European Mathematical Society, Zürich, 2017, Theorems 10.17 and 10.22,
  DOI: `10.4171/167`.

## Tags

Kähler manifold, pluripotential theory, Monge–Ampère equation, non-pluripolar measure,
weighted finite energy, Kołodziej estimate, Guedj–Zeriahi, Dinew uniqueness
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Complex.Pluripotential

/-! ### Part 1: Kähler measure and pluripotential classes -/

section KahlerMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The canonical Borel volume measure `ω^n / n!` on `M` associated to a Kähler form `σ`,
defined as the pushforward of `riemannianVolume` from `WithMetric hσ.toContMDiffRiemannianMetric`
along `WithMetric.ofWithMetric`. -/
@[expose] def kahlerMeasure [LindelofSpace M] (hσ : σ.IsKahler E) : Measure M :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  Measure.map WithMetric.ofWithMetric
    (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))

/-- Definitional unfolding of `kahlerMeasure`. -/
theorem kahlerMeasure_def [LindelofSpace M] (hσ : σ.IsKahler E) :
    kahlerMeasure hσ =
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      Measure.map WithMetric.ofWithMetric
        (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) := rfl

/-- Equal Kähler forms induce the same Kähler volume measure. -/
theorem kahlerMeasure_congr [LindelofSpace M] {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : σ₁ = σ₂) (h₁ : σ₁.IsKahler E) (h₂ : σ₂.IsKahler E) :
    kahlerMeasure h₁ = kahlerMeasure h₂ := by subst h; rfl

/-- Total mass of `kahlerMeasure` equals the total Riemannian volume of `WithMetric g_σ`. -/
theorem kahlerMeasure_univ [BorelSpace M] [LindelofSpace M] (hσ : σ.IsKahler E) :
    kahlerMeasure hσ Set.univ =
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric) Set.univ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  rw [kahlerMeasure_def,
    Measure.map_apply WithMetric.continuous_ofWithMetric.measurable MeasurableSet.univ,
    Set.preimage_univ]

/-- On a compact complex manifold, the Kähler volume measure is finite. -/
instance isFiniteMeasure_kahlerMeasure [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    IsFiniteMeasure (kahlerMeasure hσ) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact ⟨by rw [kahlerMeasure_univ]; exact measure_lt_top _ _⟩

/-- On a compact complex manifold, the total Kähler volume is finite (`≠ ⊤`). -/
theorem kahlerMeasure_univ_ne_top [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    kahlerMeasure hσ Set.univ ≠ ⊤ := measure_ne_top (kahlerMeasure hσ) Set.univ

/-- On a nonempty compact complex manifold, the total Kähler volume is strictly positive. -/
theorem kahlerMeasure_univ_pos [BorelSpace M] [CompactSpace M] [Nonempty M]
    (hσ : σ.IsKahler E) : 0 < kahlerMeasure hσ Set.univ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : Nonempty (WithMetric hσ.toContMDiffRiemannianMetric) := (WithMetric.equiv _).nonempty
  rw [kahlerMeasure_univ, ← ofReal_riemannianTotalVolume]
  exact ENNReal.ofReal_pos.mpr riemannianTotalVolume_pos

end KahlerMeasure

section PluripotentialClasses

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma ereal_abs_add_coe_le (a : EReal) (c : ℝ) :
    (a + (c : EReal)).abs ≤ a.abs + ENNReal.ofReal |c| := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.abs_def, EReal.abs_def,
      ← ENNReal.ofReal_add (abs_nonneg r) (abs_nonneg c)]
    exact ENNReal.ofReal_le_ofReal (abs_add_le r c)

private lemma upperSemicontinuous_add_const_ereal {X : Type*} [TopologicalSpace X]
    {u : X → EReal} (hu : UpperSemicontinuous u) (htop : ∀ x, u x < ⊤) (c : ℝ) :
    UpperSemicontinuous (fun x ↦ u x + (c : EReal)) := by
  intro x y hxy
  dsimp only at hxy
  induction y using EReal.rec with
  | bot => exact absurd hxy not_lt_bot
  | top =>
    exact Eventually.of_forall fun z ↦ EReal.add_lt_top (htop z).ne (EReal.coe_ne_top c)
  | coe r =>
    have hlt : u x < ((r - c : ℝ) : EReal) := by
      induction hux : u x using EReal.rec with
      | bot => exact EReal.bot_lt_coe _
      | top => exact absurd hux (htop x).ne
      | coe s =>
        rw [hux, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hxy
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    filter_upwards [hu x ((r - c : ℝ) : EReal) hlt] with z hz
    induction huz : u z using EReal.rec with
    | bot => rw [EReal.bot_add (c : EReal)]; exact EReal.bot_lt_coe r
    | top => exact absurd huz (htop z).ne
    | coe s =>
      rw [huz, EReal.coe_lt_coe_iff] at hz
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith

private lemma tendsto_add_const_ereal {f : ℕ → ℝ} {a : EReal} (ha : a < ⊤)
    (hf : Tendsto (fun k ↦ (f k : EReal)) atTop (𝓝 a)) (c : ℝ) :
    Tendsto (fun k ↦ ((f k + c : ℝ) : EReal)) atTop (𝓝 (a + (c : EReal))) := by
  induction a using EReal.rec with
  | top => exact absurd rfl ha.ne
  | coe r =>
    have hfr : Tendsto f atTop (𝓝 r) := EReal.tendsto_coe.mp hf
    rw [← EReal.coe_add]
    exact EReal.tendsto_coe.mpr (hfr.add tendsto_const_nhds)
  | bot =>
    rw [EReal.bot_add (c : EReal)]
    rw [EReal.tendsto_nhds_bot_iff_real] at hf ⊢
    intro M
    filter_upwards [hf (M - c)] with k hk
    rw [EReal.coe_lt_coe_iff] at hk ⊢
    linarith

private lemma lintegral_abs_add_const_lt_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u : X → EReal} (hu : ∫⁻ x, (u x).abs ∂μ < ⊤) (c : ℝ) :
    ∫⁻ x, (u x + (c : EReal)).abs ∂μ < ⊤ :=
  calc ∫⁻ x, (u x + (c : EReal)).abs ∂μ
      ≤ ∫⁻ x, ((u x).abs + ENNReal.ofReal |c|) ∂μ :=
        lintegral_mono fun x ↦ ereal_abs_add_coe_le (u x) c
    _ = (∫⁻ x, (u x).abs ∂μ) + ENNReal.ofReal |c| * μ Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨hu, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- A function `u : M → EReal` is **`σ`-plurisubharmonic** (`u ∈ PSH(M, σ)`) if it is upper
semicontinuous, everywhere `< ⊤`, integrable in `L¹(M, kahlerMeasure)`, and the pointwise
decreasing limit of a sequence of smooth Kähler potentials `φ_k ∈ σ.kahlerPotentials`
(Błocki–Kołodziej–Demailly global regularization characterization). -/
@[expose] def IsKahlerPSH [LindelofSpace M] (hσ : σ.IsKahler E) (u : M → EReal) : Prop :=
  UpperSemicontinuous u ∧ (∀ x, u x < ⊤) ∧ ∫⁻ x, (u x).abs ∂kahlerMeasure hσ < ⊤ ∧
    ∃ φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ k, φ k ∈ σ.kahlerPotentials) ∧ (∀ k x, φ (k + 1) x ≤ φ k x) ∧
      ∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x))

/-- Definitional unfolding of `IsKahlerPSH`. -/
theorem isKahlerPSH_def [LindelofSpace M] (hσ : σ.IsKahler E) (u : M → EReal) :
    IsKahlerPSH hσ u =
      (UpperSemicontinuous u ∧ (∀ x, u x < ⊤) ∧ ∫⁻ x, (u x).abs ∂kahlerMeasure hσ < ⊤ ∧
        ∃ φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
          (∀ k, φ k ∈ σ.kahlerPotentials) ∧ (∀ k x, φ (k + 1) x ≤ φ k x) ∧
          ∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x))) := rfl

/-- Equivalence characterization of `IsKahlerPSH`. -/
@[grind =]
theorem isKahlerPSH_iff [LindelofSpace M] {hσ : σ.IsKahler E} {u : M → EReal} :
    IsKahlerPSH hσ u ↔
      UpperSemicontinuous u ∧ (∀ x, u x < ⊤) ∧ ∫⁻ x, (u x).abs ∂kahlerMeasure hσ < ⊤ ∧
        ∃ φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
          (∀ k, φ k ∈ σ.kahlerPotentials) ∧ (∀ k x, φ (k + 1) x ≤ φ k x) ∧
          ∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x)) := Iff.rfl

/-- Every `σ`-plurisubharmonic function is upper semicontinuous. -/
theorem IsKahlerPSH.upperSemicontinuous [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} (hu : IsKahlerPSH hσ u) : UpperSemicontinuous u := hu.1

/-- Every `σ`-plurisubharmonic function takes values strictly below `+∞` everywhere. -/
theorem IsKahlerPSH.lt_top [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} (hu : IsKahlerPSH hσ u) (x : M) : u x < ⊤ := hu.2.1 x

/-- Every `σ`-plurisubharmonic function belongs to `L¹(M, kahlerMeasure)`. -/
theorem IsKahlerPSH.lintegral_abs_lt_top [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} (hu : IsKahlerPSH hσ u) :
    ∫⁻ x, (u x).abs ∂kahlerMeasure hσ < ⊤ := hu.2.2.1

/-- Every `σ`-plurisubharmonic function is Borel measurable. -/
theorem IsKahlerPSH.measurable [BorelSpace M] [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} (hu : IsKahlerPSH hσ u) : Measurable u :=
  measurable_of_Iio fun a ↦ (hu.upperSemicontinuous.isOpen_preimage a).measurableSet

/-- The polar locus `{x | u x = ⊥}` of any `σ`-plurisubharmonic function has Kähler measure
zero. -/
theorem IsKahlerPSH.kahlerMeasure_polarLocus_eq_zero [BorelSpace M] [LindelofSpace M]
    {hσ : σ.IsKahler E} {u : M → EReal} (hu : IsKahlerPSH hσ u) :
    kahlerMeasure hσ (EReal.polarLocus u) = 0 :=
  MeasureTheory.measure_polarLocus_eq_zero_of_measurable hu.measurable hu.lintegral_abs_lt_top

/-- Every smooth Kähler potential `φ ∈ σ.kahlerPotentials` is `σ`-plurisubharmonic on a compact
Kähler manifold. -/
theorem isKahlerPSH_of_mem_kahlerPotentials [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    IsKahlerPSH hσ (fun x ↦ (φ x : EReal)) := by
  refine ⟨(continuous_coe_real_ereal.comp φ.contMDiff.continuous).upperSemicontinuous,
    fun x ↦ EReal.coe_lt_top (φ x), ?_,
    ⟨fun _ ↦ φ, fun _ ↦ hφ, fun _ _ ↦ le_rfl, fun _ ↦ tendsto_const_nhds⟩⟩
  have hint : Integrable (fun x ↦ (φ x : ℝ)) (kahlerMeasure hσ) :=
    φ.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcongr : (fun x ↦ ((φ x : EReal)).abs) = fun x ↦ ‖φ x‖ₑ :=
    funext fun x ↦ by rw [EReal.abs_def, Real.eNorm_eq_ofReal_abs]
  exact hcongr ▸ hint.2

/-- Every constant real function is `σ`-plurisubharmonic on a compact Kähler manifold. -/
theorem isKahlerPSH_const [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) (c : ℝ) :
    IsKahlerPSH hσ (fun _ ↦ (c : EReal)) :=
  isKahlerPSH_of_mem_kahlerPotentials hσ (hσ.const_mem_kahlerPotentials c)

/-- The zero function is `σ`-plurisubharmonic on a compact Kähler manifold. -/
theorem isKahlerPSH_zero [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    IsKahlerPSH hσ 0 := by
  simpa only [Pi.zero_def, EReal.coe_zero] using isKahlerPSH_const hσ 0

/-- Adding a real constant preserves `σ`-plurisubharmonicity on a compact Kähler manifold. -/
theorem IsKahlerPSH.add_const [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E} {u : M → EReal}
    (hu : IsKahlerPSH hσ u) (c : ℝ) :
    IsKahlerPSH hσ (fun x ↦ u x + (c : EReal)) := by
  obtain ⟨husc, htop, hint, φ, hφ_mem, hφ_mono, hφ_lim⟩ := hu
  exact ⟨upperSemicontinuous_add_const_ereal husc htop c,
    fun x ↦ EReal.add_lt_top (htop x).ne (EReal.coe_ne_top c),
    lintegral_abs_add_const_lt_top hint c,
    ⟨fun k ↦ φ k + ContMDiffMap.const c,
      fun k ↦ (SmoothTwoForm.add_const_mem_kahlerPotentials_iff c).mpr (hφ_mem k),
      fun k x ↦ by change φ (k + 1) x + c ≤ φ k x + c; linarith [hφ_mono k x],
      fun x ↦ tendsto_add_const_ereal (htop x) (hφ_lim x) c⟩⟩

/-- Every `σ`-plurisubharmonic function on a nonempty compact Kähler manifold admits a real shift
whose supremum over `M` is `0`. -/
theorem IsKahlerPSH.exists_add_const_sSup_range_eq_zero [BorelSpace M] [CompactSpace M]
    [Nonempty M] {hσ : σ.IsKahler E} {u : M → EReal} (hu : IsKahlerPSH hσ u) :
    ∃ c : ℝ, sSup (Set.range fun x ↦ u x + (c : EReal)) = 0 := by
  obtain ⟨x₀, -, hmax⟩ :=
    (hu.1.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
  have hle : ∀ x : M, u x ≤ u x₀ := fun x ↦ isMaxOn_iff.1 hmax x (Set.mem_univ x)
  have hne_bot : u x₀ ≠ ⊥ := fun hbot ↦ by
    have huniv : EReal.polarLocus u = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ le_bot_iff.mp ((hle x).trans hbot.le)
    have h0 := hu.kahlerMeasure_polarLocus_eq_zero
    rw [huniv] at h0
    exact (kahlerMeasure_univ_pos hσ).ne' h0
  lift u x₀ to ℝ using ⟨(hu.2.1 x₀).ne, hne_bot⟩ with m hm
  refine ⟨-m, le_antisymm (sSup_le ?_) (le_sSup ⟨x₀, ?_⟩)⟩
  · rintro _ ⟨x, rfl⟩
    calc u x + ((-m : ℝ) : EReal) ≤ (m : EReal) + ((-m : ℝ) : EReal) :=
          add_le_add (hm ▸ hle x) le_rfl
      _ = 0 := by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  · dsimp only; rw [← hm, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

/-- A subset `P ⊆ M` is **`σ`-pluripolar** if it is contained in the polar locus `{v = -∞}` of
some `σ`-plurisubharmonic function `v ∈ PSH(M, σ)`. -/
@[expose] def IsPluripolar [LindelofSpace M] (hσ : σ.IsKahler E) (P : Set M) : Prop :=
  ∃ v : M → EReal, IsKahlerPSH hσ v ∧ P ⊆ EReal.polarLocus v

/-- Definitional unfolding of `IsPluripolar`. -/
theorem isPluripolar_def [LindelofSpace M] (hσ : σ.IsKahler E) (P : Set M) :
    IsPluripolar hσ P = ∃ v : M → EReal, IsKahlerPSH hσ v ∧ P ⊆ EReal.polarLocus v := rfl

/-- Equivalence characterization of `IsPluripolar`. -/
@[grind =]
theorem isPluripolar_iff [LindelofSpace M] {hσ : σ.IsKahler E} {P : Set M} :
    IsPluripolar hσ P ↔ ∃ v : M → EReal, IsKahlerPSH hσ v ∧ P ⊆ EReal.polarLocus v := Iff.rfl

/-- The empty set is `σ`-pluripolar on a compact Kähler manifold. -/
theorem isPluripolar_empty [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    IsPluripolar hσ ∅ := ⟨0, isKahlerPSH_zero hσ, Set.empty_subset _⟩

/-- Every subset of a `σ`-pluripolar set is `σ`-pluripolar. -/
theorem IsPluripolar.mono [LindelofSpace M] {hσ : σ.IsKahler E} {P Q : Set M}
    (hQ : IsPluripolar hσ Q) (hPQ : P ⊆ Q) : IsPluripolar hσ P :=
  let ⟨v, hv, hQv⟩ := hQ; ⟨v, hv, hPQ.trans hQv⟩

/-- Every `σ`-pluripolar set has Kähler volume measure zero. -/
theorem IsPluripolar.kahlerMeasure_eq_zero [BorelSpace M] [LindelofSpace M] {hσ : σ.IsKahler E}
    {P : Set M} (hP : IsPluripolar hσ P) : kahlerMeasure hσ P = 0 :=
  let ⟨_, hv, hPv⟩ := hP; measure_mono_null hPv hv.kahlerMeasure_polarLocus_eq_zero

/-- A Borel measure `μ` on `M` is **`σ`-non-pluripolar** if it assigns measure zero to every
measurable `σ`-pluripolar subset of `M`. -/
@[expose] def IsNonPluripolarMeasure [LindelofSpace M] (hσ : σ.IsKahler E)
    (μ : Measure M) : Prop :=
  ∀ P : Set M, MeasurableSet P → IsPluripolar hσ P → μ P = 0

/-- Definitional unfolding of `IsNonPluripolarMeasure`. -/
theorem isNonPluripolarMeasure_def [LindelofSpace M] (hσ : σ.IsKahler E) (μ : Measure M) :
    IsNonPluripolarMeasure hσ μ =
      ∀ P : Set M, MeasurableSet P → IsPluripolar hσ P → μ P = 0 := rfl

/-- Equivalence characterization of `IsNonPluripolarMeasure`. -/
@[grind =]
theorem isNonPluripolarMeasure_iff [LindelofSpace M] {hσ : σ.IsKahler E} {μ : Measure M} :
    IsNonPluripolarMeasure hσ μ ↔
      ∀ P : Set M, MeasurableSet P → IsPluripolar hσ P → μ P = 0 := Iff.rfl

/-- The Kähler volume measure `kahlerMeasure` is non-pluripolar. -/
theorem isNonPluripolarMeasure_kahlerMeasure [BorelSpace M] [LindelofSpace M]
    (hσ : σ.IsKahler E) : IsNonPluripolarMeasure hσ (kahlerMeasure hσ) :=
  fun _ _ hP ↦ hP.kahlerMeasure_eq_zero

/-- Any measure `kahlerMeasure.withDensity f` absolutely continuous with respect to
`kahlerMeasure` is non-pluripolar. -/
theorem isNonPluripolarMeasure_withDensity [BorelSpace M] [LindelofSpace M] (hσ : σ.IsKahler E)
    (f : M → ℝ≥0∞) :
    IsNonPluripolarMeasure hσ ((kahlerMeasure hσ).withDensity f) := fun P hPm hP ↦ by
  rw [withDensity_apply _ hPm, setLIntegral_measure_zero P _ hP.kahlerMeasure_eq_zero]

/-- Any measure dominated by a scalar multiple of a non-pluripolar measure is non-pluripolar. -/
theorem isNonPluripolarMeasure_of_le_smul [LindelofSpace M] {hσ : σ.IsKahler E}
    {μ ν : Measure M} {A : ℝ≥0∞} (hle : μ ≤ A • ν) (hν : IsNonPluripolarMeasure hσ ν) :
    IsNonPluripolarMeasure hσ μ := fun P hPm hP ↦
  le_antisymm ((hle P).trans (by simp [hν P hPm hP])) bot_le

/-- A `σ`-plurisubharmonic potential `u : M → EReal` is a **full-mass Monge–Ampère solution**
for `μ` (`u ∈ ℰ(M, σ)` with `(σ + i ∂ ∂bar u)^n / n! = μ`) if `μ` is non-pluripolar of total
mass `kahlerMeasure hσ Set.univ`, and there is a decreasing sequence of smooth Kähler potentials
`φ_k ↓ u` with uniformly vanishing sublevel tail Monge–Ampère mass
`lim_{j → ∞} sup_k MA(φ_k)({φ_k ≤ -j}) = 0` whose Kähler volume measures converge weakly to `μ`
against all continuous real functions on `M`. -/
@[expose] def IsFullMassMASolution [LindelofSpace M] (hσ : σ.IsKahler E)
    (u : M → EReal) (μ : Measure M) : Prop :=
  IsKahlerPSH hσ u ∧ IsNonPluripolarMeasure hσ μ ∧ μ Set.univ = kahlerMeasure hσ Set.univ ∧
    ∃ (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hφ : ∀ k, (σ.perturbedForm (φ k)).IsKahler E),
      (∀ k x, φ (k + 1) x ≤ φ k x) ∧
      (∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ j : ℝ, ∀ k,
        kahlerMeasure (hφ k) {x | φ k x ≤ -j} ≤ ENNReal.ofReal ε) ∧
      ∀ f : C(M, ℝ),
        Tendsto (fun k ↦ ∫ x, f x ∂kahlerMeasure (hφ k)) atTop (𝓝 (∫ x, f x ∂μ))

/-- Definitional unfolding of `IsFullMassMASolution`. -/
theorem isFullMassMASolution_def [LindelofSpace M] (hσ : σ.IsKahler E)
    (u : M → EReal) (μ : Measure M) :
    IsFullMassMASolution hσ u μ =
      (IsKahlerPSH hσ u ∧ IsNonPluripolarMeasure hσ μ ∧ μ Set.univ = kahlerMeasure hσ Set.univ ∧
        ∃ (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
          (hφ : ∀ k, (σ.perturbedForm (φ k)).IsKahler E),
          (∀ k x, φ (k + 1) x ≤ φ k x) ∧
          (∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x))) ∧
          (∀ ε : ℝ, 0 < ε → ∃ j : ℝ, ∀ k,
            kahlerMeasure (hφ k) {x | φ k x ≤ -j} ≤ ENNReal.ofReal ε) ∧
          ∀ f : C(M, ℝ),
            Tendsto (fun k ↦ ∫ x, f x ∂kahlerMeasure (hφ k)) atTop (𝓝 (∫ x, f x ∂μ))) := rfl

/-- Equivalence characterization of `IsFullMassMASolution`. -/
@[grind =]
theorem isFullMassMASolution_iff [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} :
    IsFullMassMASolution hσ u μ ↔
      IsKahlerPSH hσ u ∧ IsNonPluripolarMeasure hσ μ ∧ μ Set.univ = kahlerMeasure hσ Set.univ ∧
        ∃ (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
          (hφ : ∀ k, (σ.perturbedForm (φ k)).IsKahler E),
          (∀ k x, φ (k + 1) x ≤ φ k x) ∧
          (∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x))) ∧
          (∀ ε : ℝ, 0 < ε → ∃ j : ℝ, ∀ k,
            kahlerMeasure (hφ k) {x | φ k x ≤ -j} ≤ ENNReal.ofReal ε) ∧
          ∀ f : C(M, ℝ),
            Tendsto (fun k ↦ ∫ x, f x ∂kahlerMeasure (hφ k)) atTop (𝓝 (∫ x, f x ∂μ)) := Iff.rfl

/-- For any decreasing sequence of smooth Kähler potentials `φ_k ↓ u` whose limit is uniformly
bounded below by a real constant `m`, the sublevel sets `{x | φ_k x ≤ -j}` are empty for
`j = -m + 1` and every `k`, so the full-mass tightness condition holds automatically. -/
theorem kahlerMeasure_sublevel_le_of_bddBelow [LindelofSpace M]
    {φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : ∀ k, (σ.perturbedForm (φ k)).IsKahler E)
    {u : M → EReal} {m : ℝ} (hm : ∀ x, (m : EReal) ≤ u x)
    (hmono : ∀ k x, φ (k + 1) x ≤ φ k x)
    (hlim : ∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x))) :
    ∀ ε : ℝ, 0 < ε → ∃ j : ℝ, ∀ k,
      kahlerMeasure (hφ k) {x | φ k x ≤ -j} ≤ ENNReal.ofReal ε := by
  intro _ _
  refine ⟨-m + 1, fun k ↦ ?_⟩
  have hemp : {x : M | φ k x ≤ -(-m + 1)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hant : Antitone fun i ↦ (φ i x : EReal) :=
        antitone_nat_of_succ_le fun i ↦ EReal.coe_le_coe_iff.mpr (hmono i x)
      have hle : u x ≤ (φ k x : EReal) :=
        le_of_tendsto (hlim x) (eventually_atTop.mpr ⟨k, fun i hi ↦ hant hi⟩)
      have hmle : m ≤ φ k x := EReal.coe_le_coe_iff.mp ((hm x).trans hle)
      change φ k x ≤ -(-m + 1) at hx
      linarith
  rw [hemp, measure_empty]
  exact zero_le

/-- For any decreasing sequence of smooth Kähler potentials converging pointwise to a continuous
function `u : C(M, ℝ)` on a compact Kähler manifold, the full-mass sublevel tightness condition
holds automatically. -/
theorem kahlerMeasure_sublevel_le_of_continuous [CompactSpace M]
    {φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : ∀ k, (σ.perturbedForm (φ k)).IsKahler E)
    {u : C(M, ℝ)}
    (hmono : ∀ k x, φ (k + 1) x ≤ φ k x)
    (hlim : ∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x : EReal))) :
    ∀ ε : ℝ, 0 < ε → ∃ j : ℝ, ∀ k,
      kahlerMeasure (hφ k) {x | φ k x ≤ -j} ≤ ENNReal.ofReal ε := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn u.continuous.continuousOn
  refine kahlerMeasure_sublevel_le_of_bddBelow hφ (m := -B) (fun x ↦ ?_) hmono hlim
  exact EReal.coe_le_coe_iff.mpr
    (neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using hB x (Set.mem_univ x)))

/-- Any full-mass Monge–Ampère solution is `σ`-plurisubharmonic. -/
theorem IsFullMassMASolution.isKahlerPSH [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFullMassMASolution hσ u μ) :
    IsKahlerPSH hσ u := hu.1

/-- Any measure admitting a full-mass Monge–Ampère solution is `σ`-non-pluripolar. -/
theorem IsFullMassMASolution.isNonPluripolarMeasure [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFullMassMASolution hσ u μ) :
    IsNonPluripolarMeasure hσ μ := hu.2.1

/-- Any measure admitting a full-mass Monge–Ampère solution has total mass equal to
`kahlerMeasure hσ Set.univ`. -/
theorem IsFullMassMASolution.measure_univ [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFullMassMASolution hσ u μ) :
    μ Set.univ = kahlerMeasure hσ Set.univ := hu.2.2.1

/-- Any measure admitting a full-mass Monge–Ampère solution on a compact Kähler manifold is a
finite measure. -/
theorem IsFullMassMASolution.isFiniteMeasure [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFullMassMASolution hσ u μ) :
    IsFiniteMeasure μ := ⟨by rw [hu.measure_univ]; exact measure_lt_top (kahlerMeasure hσ) Set.univ⟩

/-- Every constant real function solves the full-mass Monge–Ampère equation for
`kahlerMeasure hσ` on a compact Kähler manifold. -/
theorem isFullMassMASolution_const [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) (c : ℝ) :
    IsFullMassMASolution hσ (fun _ ↦ (c : EReal)) (kahlerMeasure hσ) := by
  let φc : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.const c
  let hφ : ∀ _ : ℕ, (σ.perturbedForm φc).IsKahler E :=
    fun _ ↦ (hσ.isKahler_perturbedForm_iff _).mpr (hσ.const_mem_kahlerPotentials c)
  refine ⟨isKahlerPSH_const hσ c, isNonPluripolarMeasure_kahlerMeasure hσ, rfl,
    fun _ ↦ φc, hφ, fun _ _ ↦ le_rfl, fun _ ↦ tendsto_const_nhds,
    kahlerMeasure_sublevel_le_of_bddBelow hφ (m := c)
      (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ ↦ tendsto_const_nhds),
    fun f ↦ ?_⟩
  have hfun : (fun k : ℕ ↦ ∫ x, f x ∂kahlerMeasure (hφ k)) =
      fun _ ↦ ∫ x, f x ∂kahlerMeasure hσ :=
    funext fun k ↦ congrArg (fun ν ↦ ∫ x, f x ∂ν)
      (kahlerMeasure_congr (σ.perturbedForm_const c) (hφ k) hσ)
  exact hfun ▸ tendsto_const_nhds

/-- The zero potential solves the full-mass Monge–Ampère equation for `kahlerMeasure hσ`. -/
theorem isFullMassMASolution_zero [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    IsFullMassMASolution hσ 0 (kahlerMeasure hσ) := by
  simpa only [Pi.zero_def, EReal.coe_zero] using isFullMassMASolution_const hσ 0

/-- Adding a real constant preserves full-mass Monge–Ampère solutions on a compact Kähler
manifold. -/
theorem IsFullMassMASolution.add_const [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFullMassMASolution hσ u μ) (c : ℝ) :
    IsFullMassMASolution hσ (fun x ↦ u x + (c : EReal)) μ := by
  obtain ⟨hpsh, hnp, hmass, φ, hφ, hmono, hlim, htail, hweak⟩ := hu
  let ψ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun k ↦ φ k + ContMDiffMap.const c
  let hφ' : ∀ k : ℕ, (σ.perturbedForm (ψ k)).IsKahler E :=
    fun k ↦ by dsimp only [ψ]; rw [SmoothTwoForm.perturbedForm_add_const]; exact hφ k
  have heq : ∀ k : ℕ, kahlerMeasure (hφ' k) = kahlerMeasure (hφ k) :=
    fun k ↦ kahlerMeasure_congr (σ.perturbedForm_add_const (φ k) c) (hφ' k) (hφ k)
  refine ⟨hpsh.add_const c, hnp, hmass, ψ, hφ',
    fun k x ↦ by change φ (k + 1) x + c ≤ φ k x + c; linarith [hmono k x],
    fun x ↦ tendsto_add_const_ereal (hpsh.2.1 x) (hlim x) c,
    fun ε hε ↦ ?_, fun f ↦ by simpa only [heq] using hweak f⟩
  obtain ⟨j, hj⟩ := htail ε hε
  refine ⟨j - c, fun k ↦ ?_⟩
  have hset : {x : M | ψ k x ≤ -(j - c)} = {x : M | φ k x ≤ -j} := by
    ext x; change φ k x + c ≤ -(j - c) ↔ φ k x ≤ -j; constructor <;> intro h <;> linarith
  rw [heq k, hset]; exact hj k

/-- A measure that charges a measurable `σ`-pluripolar set admits no full-mass Monge–Ampère
solution. -/
theorem not_isFullMassMASolution_of_not_isNonPluripolar [LindelofSpace M] {hσ : σ.IsKahler E}
    {μ : Measure M} (hnp : ¬ IsNonPluripolarMeasure hσ μ) (u : M → EReal) :
    ¬ IsFullMassMASolution hσ u μ := fun hsol ↦ hnp hsol.2.1

/-- A `σ`-plurisubharmonic potential `u : M → EReal` is a **finite-energy Monge–Ampère solution**
for `μ` (`u ∈ ℰ¹(M, σ)` with `(σ + i ∂ ∂bar u)^n / n! = μ`) if it is a full-mass Monge–Ampère
solution for `μ` and satisfies `∫⁻ x, (u x).abs ∂μ < ⊤`. -/
@[expose] def IsFiniteEnergyMASolution [LindelofSpace M] (hσ : σ.IsKahler E)
    (u : M → EReal) (μ : Measure M) : Prop :=
  IsFullMassMASolution hσ u μ ∧ ∫⁻ x, (u x).abs ∂μ < ⊤

/-- Definitional unfolding of `IsFiniteEnergyMASolution`. -/
theorem isFiniteEnergyMASolution_def [LindelofSpace M] (hσ : σ.IsKahler E)
    (u : M → EReal) (μ : Measure M) :
    IsFiniteEnergyMASolution hσ u μ = (IsFullMassMASolution hσ u μ ∧ ∫⁻ x, (u x).abs ∂μ < ⊤) := rfl

/-- Equivalence characterization of `IsFiniteEnergyMASolution`. -/
@[grind =]
theorem isFiniteEnergyMASolution_iff [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} :
    IsFiniteEnergyMASolution hσ u μ ↔ IsFullMassMASolution hσ u μ ∧ ∫⁻ x, (u x).abs ∂μ < ⊤ :=
  Iff.rfl

/-- Every finite-energy Monge–Ampère solution is a full-mass Monge–Ampère solution. -/
theorem IsFiniteEnergyMASolution.isFullMassMASolution [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFiniteEnergyMASolution hσ u μ) :
    IsFullMassMASolution hσ u μ := hu.1

/-- Every finite-energy Monge–Ampère solution satisfies `∫⁻ x, (u x).abs ∂μ < ⊤`. -/
theorem IsFiniteEnergyMASolution.lintegral_abs_lt_top [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFiniteEnergyMASolution hσ u μ) :
    ∫⁻ x, (u x).abs ∂μ < ⊤ := hu.2

/-- Every finite-energy Monge–Ampère solution is `σ`-plurisubharmonic. -/
theorem IsFiniteEnergyMASolution.isKahlerPSH [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFiniteEnergyMASolution hσ u μ) :
    IsKahlerPSH hσ u := hu.isFullMassMASolution.isKahlerPSH

/-- Any measure admitting a finite-energy Monge–Ampère solution is `σ`-non-pluripolar. -/
theorem IsFiniteEnergyMASolution.isNonPluripolarMeasure [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFiniteEnergyMASolution hσ u μ) :
    IsNonPluripolarMeasure hσ μ := hu.isFullMassMASolution.isNonPluripolarMeasure

/-- Any measure admitting a finite-energy Monge–Ampère solution has total mass equal to
`kahlerMeasure hσ Set.univ`. -/
theorem IsFiniteEnergyMASolution.measure_univ [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFiniteEnergyMASolution hσ u μ) :
    μ Set.univ = kahlerMeasure hσ Set.univ := hu.isFullMassMASolution.measure_univ

/-- Any measure admitting a finite-energy Monge–Ampère solution on a compact Kähler manifold is a
finite measure. -/
theorem IsFiniteEnergyMASolution.isFiniteMeasure [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFiniteEnergyMASolution hσ u μ) :
    IsFiniteMeasure μ := hu.isFullMassMASolution.isFiniteMeasure

/-- Every bounded full-mass Monge–Ampère solution on a compact Kähler manifold has finite energy. -/
theorem isFiniteEnergyMASolution_of_bounded [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFullMassMASolution hσ u μ)
    {C : ℝ≥0∞} (hC_top : C ≠ ⊤) (hC : ∀ x, (u x).abs ≤ C) :
    IsFiniteEnergyMASolution hσ u μ := by
  have : IsFiniteMeasure μ := hu.isFiniteMeasure
  refine ⟨hu, ?_⟩
  calc ∫⁻ x, (u x).abs ∂μ ≤ ∫⁻ _, C ∂μ := lintegral_mono hC
    _ = C * μ Set.univ := lintegral_const C
    _ < ⊤ := ENNReal.mul_lt_top hC_top.lt_top (measure_lt_top μ Set.univ)

/-- Every continuous full-mass Monge–Ampère solution on a compact Kähler manifold has finite
energy. -/
theorem isFiniteEnergyMASolution_of_continuous [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {u : C(M, ℝ)} {μ : Measure M}
    (hu : IsFullMassMASolution hσ (fun x ↦ (u x : EReal)) μ) :
    IsFiniteEnergyMASolution hσ (fun x ↦ (u x : EReal)) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn u.continuous.continuousOn
  refine isFiniteEnergyMASolution_of_bounded hu (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top
    fun x ↦ ?_
  rw [EReal.abs_def]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hC x (Set.mem_univ x))

/-- Every constant real function is a finite-energy Monge–Ampère solution for `kahlerMeasure hσ`
on a compact Kähler manifold. -/
theorem isFiniteEnergyMASolution_const [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E)
    (c : ℝ) :
    IsFiniteEnergyMASolution hσ (fun _ ↦ (c : EReal)) (kahlerMeasure hσ) :=
  isFiniteEnergyMASolution_of_bounded (isFullMassMASolution_const hσ c)
    (C := ENNReal.ofReal |c|) ENNReal.ofReal_ne_top fun _ ↦ by rw [EReal.abs_def]

/-- The zero potential is a finite-energy Monge–Ampère solution for `kahlerMeasure hσ`. -/
theorem isFiniteEnergyMASolution_zero [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    IsFiniteEnergyMASolution hσ 0 (kahlerMeasure hσ) := by
  simpa only [Pi.zero_def, EReal.coe_zero] using isFiniteEnergyMASolution_const hσ 0

/-- Adding a real constant preserves finite-energy Monge–Ampère solutions on a compact Kähler
manifold. -/
theorem IsFiniteEnergyMASolution.add_const [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} {μ : Measure M} (hu : IsFiniteEnergyMASolution hσ u μ) (c : ℝ) :
    IsFiniteEnergyMASolution hσ (fun x ↦ u x + (c : EReal)) μ := by
  have : IsFiniteMeasure μ := hu.1.isFiniteMeasure
  exact ⟨hu.1.add_const c, lintegral_abs_add_const_lt_top hu.2 c⟩

end PluripotentialClasses

section WeightedEnergy

/-- Extended-nonnegative lift `ℝ≥0∞ → ℝ≥0∞` of a real energy weight `f : ℝ → ℝ`, sending `⊤ ↦ ⊤`
and finite `t ↦ ENNReal.ofReal (f t.toReal)`. For concave nondecreasing `f` with `f 0 = 0`, this
encodes `-χ(-t) = f(t)` while penalizing polar values (`u x = ⊥`) by `⊤` uniformly across all
weights (including `f = 0`). -/
@[expose] def mongeAmpereWeightExt (f : ℝ → ℝ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ⊤ then ⊤ else ENNReal.ofReal (f t.toReal)

/-- Evaluating `mongeAmpereWeightExt` at `⊤` yields `⊤`. -/
theorem mongeAmpereWeightExt_top (f : ℝ → ℝ) : mongeAmpereWeightExt f ⊤ = ⊤ := by
  simp [mongeAmpereWeightExt]

/-- Evaluating `mongeAmpereWeightExt` at a finite argument `t ≠ ⊤`. -/
theorem mongeAmpereWeightExt_of_ne_top (f : ℝ → ℝ) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    mongeAmpereWeightExt f t = ENNReal.ofReal (f t.toReal) := by simp [mongeAmpereWeightExt, ht]

/-- The identity weight `id : ℝ → ℝ` lifts to the identity on `ℝ≥0∞`. -/
theorem mongeAmpereWeightExt_id (t : ℝ≥0∞) : mongeAmpereWeightExt id t = t := by
  by_cases ht : t = ⊤
  · simp [ht, mongeAmpereWeightExt_top]
  · rw [mongeAmpereWeightExt_of_ne_top id ht, id, ENNReal.ofReal_toReal ht]

/-- The zero weight lifts to the indicator of `{⊤}` with value `⊤`. -/
theorem mongeAmpereWeightExt_zero_weight (t : ℝ≥0∞) :
    mongeAmpereWeightExt (fun _ ↦ (0 : ℝ)) t = if t = ⊤ then ⊤ else 0 := by
  unfold mongeAmpereWeightExt; by_cases ht : t = ⊤ <;> simp [ht]

/-- Any weight that is monotone on `[0, ∞)` lifts to a monotone function on `ℝ≥0∞`. -/
theorem mongeAmpereWeightExt_mono {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0)) :
    Monotone (mongeAmpereWeightExt f) := fun a b hab ↦ by
  by_cases hb : b = ⊤
  · rw [hb, mongeAmpereWeightExt_top]; exact le_top
  · rw [mongeAmpereWeightExt_of_ne_top f (ne_top_of_le_ne_top hb hab),
      mongeAmpereWeightExt_of_ne_top f hb]
    exact ENNReal.ofReal_le_ofReal (hf_mono (Set.mem_Ici.mpr ENNReal.toReal_nonneg)
      (Set.mem_Ici.mpr ENNReal.toReal_nonneg) (ENNReal.toReal_mono hb hab))

private lemma concaveOn_Ici_subadditive {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f (a + b) ≤ f a + f b := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hp
  · have : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩; simp [this.1, this.2, hf0]
  · have h1 := hf_conc.2 (Set.mem_Ici.mpr (add_nonneg ha hb)) (Set.mem_Ici.mpr le_rfl)
      (div_nonneg ha hp.le) (div_nonneg hb hp.le) (by field_simp [hp.ne'])
    have h2 := hf_conc.2 (Set.mem_Ici.mpr (add_nonneg ha hb)) (Set.mem_Ici.mpr le_rfl)
      (div_nonneg hb hp.le) (div_nonneg ha hp.le) (by field_simp [hp.ne']; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, hf0] at h1 h2
    rw [div_mul_cancel₀ a hp.ne'] at h1; rw [div_mul_cancel₀ b hp.ne'] at h2
    have : a / (a + b) * f (a + b) + b / (a + b) * f (a + b) = f (a + b) := by field_simp [hp.ne']
    linarith

private lemma mongeAmpereWeightExt_add_le {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (a b : ℝ≥0∞) :
    mongeAmpereWeightExt f (a + b) ≤ mongeAmpereWeightExt f a + mongeAmpereWeightExt f b := by
  by_cases ha : a = ⊤
  · simp [ha, mongeAmpereWeightExt_top]
  · by_cases hb : b = ⊤
    · simp [hb, mongeAmpereWeightExt_top]
    · have hnn : ∀ x : ℝ≥0∞, 0 ≤ f x.toReal := fun x ↦
        hf0 ▸ hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
      rw [mongeAmpereWeightExt_of_ne_top f (ENNReal.add_ne_top.mpr ⟨ha, hb⟩),
        mongeAmpereWeightExt_of_ne_top f ha, mongeAmpereWeightExt_of_ne_top f hb,
        ENNReal.toReal_add ha hb, ← ENNReal.ofReal_add (hnn a) (hnn b)]
      exact ENNReal.ofReal_le_ofReal
        (concaveOn_Ici_subadditive hf0 hf_conc ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Every nondecreasing concave weight `f` on `[0, ∞)` with `f 0 = 0` obeys the linear growth
bound `mongeAmpereWeightExt f t ≤ ENNReal.ofReal (max (f 1) 1) * (1 + t)`. -/
theorem mongeAmpereWeightExt_le_linear {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (t : ℝ≥0∞) :
    mongeAmpereWeightExt f t ≤ ENNReal.ofReal (max (f 1) 1) * (1 + t) := by
  have hc_pos : (0 : ℝ) < max (f 1) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  by_cases ht : t = ⊤
  · rw [ht, mongeAmpereWeightExt_top, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
  · rw [mongeAmpereWeightExt_of_ne_top f ht, show (1 : ℝ≥0∞) + t = ENNReal.ofReal (1 + t.toReal) by
        rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal ht], ← ENNReal.ofReal_mul hc_pos.le]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total t.toReal 1 with hle | hge
    · have h1 := hf_mono (Set.mem_Ici.mpr ENNReal.toReal_nonneg) (Set.mem_Ici.mpr zero_le_one) hle
      nlinarith [le_max_left (f 1) 1, ENNReal.toReal_nonneg (a := t)]
    · have ht_pos : 0 < t.toReal := lt_of_lt_of_le zero_lt_one hge
      have hconc := hf_conc.2 (Set.mem_Ici.mpr ht_pos.le) (Set.mem_Ici.mpr le_rfl)
        (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hge)) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, hf0, inv_mul_cancel₀ ht_pos.ne'] at hconc
      have hft : f t.toReal ≤ f 1 * t.toReal := by
        have hmul := mul_le_mul_of_nonneg_right hconc ht_pos.le
        rwa [mul_comm (t.toReal)⁻¹, mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one] at hmul
      nlinarith [le_max_left (f 1) 1]

private lemma lintegral_weightExt_zero_lt_top_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → EReal} (hu_top : ∀ x, u x < ⊤) (hu_meas : Measurable u) :
    ∫⁻ x, mongeAmpereWeightExt (fun _ ↦ (0 : ℝ)) (u x).abs ∂μ < ⊤ ↔
      μ (EReal.polarLocus u) = 0 := by
  have hfun : (fun x ↦ mongeAmpereWeightExt (fun _ ↦ (0 : ℝ)) (u x).abs) =
      (EReal.polarLocus u).indicator (fun _ ↦ (⊤ : ℝ≥0∞)) := by
    ext x; rw [mongeAmpereWeightExt_zero_weight, Set.indicator]
    have hiff : (u x).abs = ⊤ ↔ x ∈ EReal.polarLocus u := by
      change (u x).abs = ⊤ ↔ u x = ⊥
      induction hux : u x using EReal.rec with
      | bot => simp | top => exact absurd hux (hu_top x).ne | coe r => simp [EReal.abs_def]
    by_cases hx : x ∈ EReal.polarLocus u <;> simp [hx, hiff]
  have hmeas_set : MeasurableSet (EReal.polarLocus u) := by
    change MeasurableSet (u ⁻¹' {⊥}); exact hu_meas (measurableSet_singleton ⊥)
  rw [hfun, lintegral_indicator hmeas_set, setLIntegral_const]
  by_cases h0 : μ (EReal.polarLocus u) = 0 <;> simp [h0, ENNReal.top_mul]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- A `σ`-plurisubharmonic potential `u : M → EReal` is an **`f`-weighted finite-energy
Monge–Ampère solution** for `μ` (`u ∈ ℰ_χ(M, σ)` with `χ(s) = -f(-s)`) if it is a full-mass
Monge–Ampère solution for `μ` and satisfies `∫⁻ x, mongeAmpereWeightExt f (u x).abs ∂μ < ⊤`. -/
@[expose] def IsWeightedEnergyMASolution [LindelofSpace M] (hσ : σ.IsKahler E)
    (f : ℝ → ℝ) (u : M → EReal) (μ : Measure M) : Prop :=
  IsFullMassMASolution hσ u μ ∧ ∫⁻ x, mongeAmpereWeightExt f (u x).abs ∂μ < ⊤

/-- Definitional unfolding of `IsWeightedEnergyMASolution`. -/
theorem isWeightedEnergyMASolution_def [LindelofSpace M] (hσ : σ.IsKahler E)
    (f : ℝ → ℝ) (u : M → EReal) (μ : Measure M) :
    IsWeightedEnergyMASolution hσ f u μ =
      (IsFullMassMASolution hσ u μ ∧ ∫⁻ x, mongeAmpereWeightExt f (u x).abs ∂μ < ⊤) := rfl

/-- Equivalence characterization of `IsWeightedEnergyMASolution`. -/
@[grind =]
theorem isWeightedEnergyMASolution_iff [LindelofSpace M] {hσ : σ.IsKahler E}
    {f : ℝ → ℝ} {u : M → EReal} {μ : Measure M} :
    IsWeightedEnergyMASolution hσ f u μ ↔
      IsFullMassMASolution hσ u μ ∧ ∫⁻ x, mongeAmpereWeightExt f (u x).abs ∂μ < ⊤ := Iff.rfl

/-- Every weighted finite-energy Monge–Ampère solution is a full-mass Monge–Ampère solution. -/
theorem IsWeightedEnergyMASolution.isFullMassMASolution [LindelofSpace M] {hσ : σ.IsKahler E}
    {f : ℝ → ℝ} {u : M → EReal} {μ : Measure M} (hu : IsWeightedEnergyMASolution hσ f u μ) :
    IsFullMassMASolution hσ u μ := hu.1

/-- The identity weight `id` recovers the finite-energy class `IsFiniteEnergyMASolution`. -/
theorem isWeightedEnergyMASolution_id_iff [LindelofSpace M] (hσ : σ.IsKahler E)
    {u : M → EReal} {μ : Measure M} :
    IsWeightedEnergyMASolution hσ id u μ ↔ IsFiniteEnergyMASolution hσ u μ := by
  simp only [IsWeightedEnergyMASolution, IsFiniteEnergyMASolution, mongeAmpereWeightExt_id]

/-- On a Borel Lindelöf Kähler manifold, the zero weight recovers `IsFullMassMASolution`. -/
theorem isWeightedEnergyMASolution_zero_iff [BorelSpace M] [LindelofSpace M] (hσ : σ.IsKahler E)
    {u : M → EReal} {μ : Measure M} :
    IsWeightedEnergyMASolution hσ (fun _ ↦ 0) u μ ↔ IsFullMassMASolution hσ u μ := by
  refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
  rw [lintegral_weightExt_zero_lt_top_iff hu.isKahlerPSH.lt_top hu.isKahlerPSH.measurable]
  have hmeas : MeasurableSet (EReal.polarLocus u) := by
    change MeasurableSet (u ⁻¹' {⊥}); exact hu.isKahlerPSH.measurable (measurableSet_singleton ⊥)
  exact hu.isNonPluripolarMeasure (EReal.polarLocus u) hmeas ⟨u, hu.isKahlerPSH, subset_rfl⟩

/-- The zero potential is an `f`-weighted finite-energy Monge–Ampère solution for
`kahlerMeasure hσ` whenever `f 0 = 0`. -/
theorem isWeightedEnergyMASolution_zero [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    IsWeightedEnergyMASolution hσ f 0 (kahlerMeasure hσ) :=
  ⟨isFullMassMASolution_zero hσ, by simp [mongeAmpereWeightExt, hf0]⟩

/-- Adding a real constant preserves `f`-weighted finite-energy Monge–Ampère solutions for any
nondecreasing concave weight `f` on `[0, ∞)` with `f 0 = 0`. -/
theorem IsWeightedEnergyMASolution.add_const [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) {u : M → EReal} {μ : Measure M}
    (hu : IsWeightedEnergyMASolution hσ f u μ) (c : ℝ) :
    IsWeightedEnergyMASolution hσ f (fun x ↦ u x + (c : EReal)) μ := by
  have : IsFiniteMeasure μ := hu.1.isFiniteMeasure
  refine ⟨hu.1.add_const c, (lintegral_mono fun x ↦
    (mongeAmpereWeightExt_mono hf_mono (ereal_abs_add_coe_le (u x) c)).trans
      (mongeAmpereWeightExt_add_le hf0 hf_mono hf_conc _ _)).trans_lt ?_⟩
  rw [lintegral_add_right _ measurable_const, lintegral_const]
  exact ENNReal.add_lt_top.mpr ⟨hu.2, ENNReal.mul_lt_top
    (by rw [mongeAmpereWeightExt_of_ne_top f ENNReal.ofReal_ne_top]; exact ENNReal.ofReal_lt_top)
    (measure_lt_top _ _)⟩

end WeightedEnergy

/-! ### Part 2: Kołodziej's $L^p$–$L^\infty$ theorem and Guedj–Zeriahi–Dinew solvability -/

section GuedjZeriahiMegatheorems

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Kołodziej's Pluripotential $L^p$–$L^\infty$ Existence and Oscillation Theorem**
(S. Kołodziej 1998, *Acta Math.* 180(1), 69–117): on a compact connected Hausdorff Kähler
manifold `(M, σ)` of positive complex dimension, for every exponent `p ∈ (1, ∞)`:
(i) every measurable nonnegative density `f ∈ L^p(M, kahlerMeasure)` of total integral equal to
`kahlerMeasure hσ Set.univ` admits a unique continuous `σ`-plurisubharmonic full-mass Monge–Ampère
solution `u : C(M, ℝ)` normalized by `sSup (Set.range u) = 0`; and
(ii) for every finite `L^p`-norm bound `B < ⊤`, there exists a uniform constant `C ≥ 0` such that
every such normalized continuous solution `u` with `eLpNorm f p (kahlerMeasure hσ) ≤ B` satisfies
`-C ≤ u x ≤ 0` everywhere on `M`. -/
theorem kolodziej_lp_linfty_mongeAmpere [BorelSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    (∀ f : M → ℝ, Measurable f → (∀ x, 0 ≤ f x) → MemLp f p (kahlerMeasure hσ) →
        (∫⁻ x, ENNReal.ofReal (f x) ∂kahlerMeasure hσ = kahlerMeasure hσ Set.univ) →
        ∃! u : C(M, ℝ), sSup (Set.range u) = 0 ∧
          IsFullMassMASolution hσ (fun x ↦ (u x : EReal))
            ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x)))) ∧
      ∀ B : ℝ≥0∞, B ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f : M → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
          eLpNorm f p (kahlerMeasure hσ) ≤ B →
          (∫⁻ x, ENNReal.ofReal (f x) ∂kahlerMeasure hσ = kahlerMeasure hσ Set.univ) →
          ∀ u : C(M, ℝ), sSup (Set.range u) = 0 →
            IsFullMassMASolution hσ (fun x ↦ (u x : EReal))
              ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) →
            ∀ x : M, -C ≤ u x ∧ u x ≤ 0 := by
  have hbridge : ∀ (f : M → ℝ) (u : C(M, ℝ)),
      hσ.IsContinuousFullMassSolution u
        ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) ↔
      IsFullMassMASolution hσ (fun x ↦ (u x : EReal))
        ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
    intro f u
    constructor
    · rintro ⟨hmass, φ, hφ, hmono, hlim, hweak⟩
      have hpsh : IsKahlerPSH hσ (fun x ↦ (u x : EReal)) := by
        refine ⟨(continuous_coe_real_ereal.comp u.continuous).upperSemicontinuous,
          fun x ↦ EReal.coe_lt_top (u x), ?_,
          ⟨φ, fun k ↦ (hσ.isKahler_perturbedForm_iff (φ k)).mp (hφ k), hmono, hlim⟩⟩
        have hint : Integrable (fun x ↦ u x) (kahlerMeasure hσ) :=
          u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hcongr : (fun x ↦ ((u x : EReal)).abs) = fun x ↦ ‖u x‖ₑ :=
          funext fun x ↦ by rw [EReal.abs_def, Real.eNorm_eq_ofReal_abs]
        exact hcongr ▸ hint.2
      exact ⟨hpsh, isNonPluripolarMeasure_withDensity hσ _, hmass, φ, hφ, hmono, hlim,
        kahlerMeasure_sublevel_le_of_continuous hφ hmono hlim, hweak⟩
    · rintro ⟨_, _, hmass, φ, hφ, hmono, hlim, _, hweak⟩
      exact ⟨hmass, φ, hφ, hmono, hlim, hweak⟩
  obtain ⟨hex, hosc⟩ :=
    hσ.kolodziej_lp_linfty_of_smooth_yau rfl hn (hσ.smoothYau_exists rfl hn) hp1 hptop
  refine ⟨fun f hf_meas hf_nn hf_lp hf_mass ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨u, ⟨hsup, hsol⟩, huniq⟩ := hex f hf_meas hf_nn hf_lp hf_mass
    exact ⟨u, ⟨hsup, (hbridge f u).mp hsol⟩,
      fun v ⟨hvsup, hvsol⟩ ↦ huniq v ⟨hvsup, (hbridge f v).mpr hvsol⟩⟩
  · obtain ⟨C, hC_nn, hC⟩ := hosc B hB
    exact ⟨C, hC_nn, fun f hf_meas hf_nn hf_norm hf_mass u hu_sup hu_sol x ↦
      hC f hf_meas hf_nn hf_norm hf_mass u hu_sup ((hbridge f u).mpr hu_sol) x⟩

/-- **Guedj–Zeriahi–Dinew Weighted Finite-Energy Monge–Ampère Characterization and Uniqueness
Theorem** (V. Guedj & A. Zeriahi, *The weighted Monge–Ampère energy of quasiplurisubharmonic
functions*, *J. Funct. Anal.* **250** (2007), no. 2, 442–482, Theorems A, B, and 4.2,
DOI: `10.1016/j.jfa.2007.04.018`; S. Dinew, *Uniqueness in $\mathcal{E}(X, \omega)$*,
*J. Funct. Anal.* **256** (2009), no. 7, 2113–2122, Theorem 1,
DOI: `10.1016/j.jfa.2009.01.019`; S. Boucksom, P. Eyssidieux, V. Guedj & A. Zeriahi,
*Monge–Ampère equations in big cohomology classes*, *Acta Math.* **205** (2010), 199–262,
Theorem 3.1, DOI: `10.1007/s11511-010-0054-7`; V. Guedj & A. Zeriahi, *Degenerate Complex
Monge–Ampère Equations*, EMS Tracts in Mathematics **26**, European Mathematical Society,
Zürich, 2017, Theorems 10.17 and 10.22, DOI: `10.4171/167`): on a compact connected Hausdorff
Kähler manifold `(M, σ)` of positive complex dimension, for every weight `f : ℝ → ℝ` with `f 0 = 0`
that is nondecreasing, concave, and continuous on `[0, ∞)` (encoding `χ(s) = -f(-s)` on `(-∞, 0]`)
and every Borel measure `μ` of total mass `kahlerMeasure hσ Set.univ`, there exists a unique
normalized `f`-weighted finite-energy Monge–Ampère solution `u` for `μ` with
`sSup (Set.range u) = 0` iff every `f`-weighted finite-energy potential `v` satisfies
`∫⁻ x, mongeAmpereWeightExt f (v x).abs ∂μ < ⊤`. -/
megatheorem guedjZeriahi_weightedEnergy_existsUnique_iff [BorelSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_cont : ContinuousOn f (Set.Ici 0))
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ) :
    (∃! u : M → EReal, IsWeightedEnergyMASolution hσ f u μ ∧ sSup (Set.range u) = 0) ↔
      ∀ (v : M → EReal) (ν : Measure M),
        IsWeightedEnergyMASolution hσ f v ν → ∫⁻ x, mongeAmpereWeightExt f (v x).abs ∂μ < ⊤

@[megatheorem_corollary]
private lemma existsUnique_zeroWeight_of_isNonPluripolar [BorelSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ)
    (hnp : IsNonPluripolarMeasure hσ μ) :
    ∃! u : M → EReal,
      IsWeightedEnergyMASolution hσ (fun _ ↦ 0) u μ ∧ sSup (Set.range u) = 0 := by
  refine (guedjZeriahi_weightedEnergy_existsUnique_iff hn hσ (f := fun _ ↦ 0) rfl
    monotoneOn_const (concaveOn_const 0 (convex_Ici 0)) continuousOn_const hμ).mpr fun v _ hv ↦ ?_
  rw [lintegral_weightExt_zero_lt_top_iff hv.1.isKahlerPSH.lt_top hv.1.isKahlerPSH.measurable]
  have hmeas : MeasurableSet (EReal.polarLocus v) := by
    change MeasurableSet (v ⁻¹' {⊥}); exact hv.1.isKahlerPSH.measurable (measurableSet_singleton ⊥)
  exact hnp (EReal.polarLocus v) hmeas ⟨v, hv.1.isKahlerPSH, subset_rfl⟩

/-- **Guedj–Zeriahi Full-Mass Non-Pluripolar Solvability Characterization**
(V. Guedj & A. Zeriahi 2007, *J. Funct. Anal.* 250(2), 442–482, Theorem A;
S. Boucksom, P. Eyssidieux, V. Guedj & A. Zeriahi 2010, *Acta Math.* 205, 199–262, Theorem 3.1):
derived from `guedjZeriahi_weightedEnergy_existsUnique_iff` by specializing to `f = 0`. -/
@[megatheorem_corollary]
theorem guedjZeriahi_fullMass_iff_isNonPluripolar [BorelSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ) :
    (∃ u : M → EReal, IsFullMassMASolution hσ u μ ∧ sSup (Set.range u) = 0) ↔
      IsNonPluripolarMeasure hσ μ :=
  ⟨fun ⟨_, hu, _⟩ ↦ hu.isNonPluripolarMeasure, fun hnp ↦
    let ⟨u, ⟨hu, hsup⟩, _⟩ := existsUnique_zeroWeight_of_isNonPluripolar hn hσ hμ hnp
    ⟨u, hu.1, hsup⟩⟩

/-- **Dinew's Uniqueness Theorem in the Full-Mass Class `ℰ(M, σ)`**
(S. Dinew 2009, *J. Funct. Anal.* 256(7), 2113–2122, Theorem 1): derived from
`guedjZeriahi_weightedEnergy_existsUnique_iff` by specializing to `f = 0`. -/
@[megatheorem_corollary]
theorem dinew_fullMass_unique [BorelSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ) :
    ∀ u₁ u₂ : M → EReal,
      IsFullMassMASolution hσ u₁ μ → sSup (Set.range u₁) = 0 →
      IsFullMassMASolution hσ u₂ μ → sSup (Set.range u₂) = 0 → u₁ = u₂ := by
  intro u₁ u₂ hu₁ hs₁ hu₂ hs₂
  obtain ⟨u, _, huniq⟩ :=
    existsUnique_zeroWeight_of_isNonPluripolar hn hσ hμ hu₁.isNonPluripolarMeasure
  exact (huniq u₁ ⟨(isWeightedEnergyMASolution_zero_iff hσ).mpr hu₁, hs₁⟩).trans
    (huniq u₂ ⟨(isWeightedEnergyMASolution_zero_iff hσ).mpr hu₂, hs₂⟩).symm

/-- **Guedj–Zeriahi Finite-Energy Solvability Characterization**
(V. Guedj & A. Zeriahi 2007, *J. Funct. Anal.* 250(2), 442–482, Theorem B): derived from
`guedjZeriahi_weightedEnergy_existsUnique_iff` by specializing to `f = id` together with
`dinew_fullMass_unique`. -/
@[megatheorem_corollary]
theorem guedjZeriahi_finiteEnergy_iff [BorelSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ) :
    (∃ u : M → EReal, IsFiniteEnergyMASolution hσ u μ ∧ sSup (Set.range u) = 0) ↔
      ∀ (v : M → EReal) (ν : Measure M),
        IsFiniteEnergyMASolution hσ v ν → ∫⁻ x, (v x).abs ∂μ < ⊤ := by
  have hiff := guedjZeriahi_weightedEnergy_existsUnique_iff hn hσ (f := id) rfl
    monotoneOn_id (concaveOn_id (convex_Ici 0)) continuousOn_id hμ
  simp only [isWeightedEnergyMASolution_id_iff, mongeAmpereWeightExt_id] at hiff
  exact ⟨fun ⟨u, hu, hsup⟩ ↦ hiff.mp ⟨u, ⟨hu, hsup⟩, fun v ⟨hv, hvsup⟩ ↦
      dinew_fullMass_unique hn hσ hμ v u hv.1 hvsup hu.1 hsup⟩,
    fun hint ↦ let ⟨u, hu, _⟩ := hiff.mpr hint; ⟨u, hu⟩⟩

/-- **Guedj–Zeriahi–Dinew Non-Pluripolar and Finite-Energy Monge–Ampère Theorem**: combined
statement of `guedjZeriahi_fullMass_iff_isNonPluripolar`, `dinew_fullMass_unique`, and
`guedjZeriahi_finiteEnergy_iff`. -/
@[megatheorem_corollary]
theorem guedjZeriahi_dinew_mongeAmpere [BorelSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ) :
    (((∃ u : M → EReal, IsFullMassMASolution hσ u μ ∧ sSup (Set.range u) = 0) ↔
        IsNonPluripolarMeasure hσ μ) ∧
      ∀ u₁ u₂ : M → EReal,
        IsFullMassMASolution hσ u₁ μ → sSup (Set.range u₁) = 0 →
        IsFullMassMASolution hσ u₂ μ → sSup (Set.range u₂) = 0 → u₁ = u₂) ∧
    ((∃ u : M → EReal, IsFiniteEnergyMASolution hσ u μ ∧ sSup (Set.range u) = 0) ↔
      ∀ (v : M → EReal) (ν : Measure M),
        IsFiniteEnergyMASolution hσ v ν → ∫⁻ x, (v x).abs ∂μ < ⊤) :=
  ⟨⟨guedjZeriahi_fullMass_iff_isNonPluripolar hn hσ hμ,
    dinew_fullMass_unique hn hσ hμ⟩,
   guedjZeriahi_finiteEnergy_iff hn hσ hμ⟩

/-! ### Part 3: Standard corollaries of Kołodziej and Guedj–Zeriahi–Dinew -/

variable [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Full-mass existence and uniqueness for non-pluripolar measures**: every non-pluripolar Borel
measure `μ` of total mass `kahlerMeasure hσ Set.univ` admits a unique normalized full-mass
Monge–Ampère solution `u : M → EReal` with `sSup (Set.range u) = 0`. -/
@[megatheorem_corollary]
theorem guedjZeriahi_existsUnique_fullMass_of_isNonPluripolar
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ)
    (hnp : IsNonPluripolarMeasure hσ μ) :
    ∃! u : M → EReal, IsFullMassMASolution hσ u μ ∧ sSup (Set.range u) = 0 := by
  obtain ⟨u, hu, hsup⟩ := (guedjZeriahi_fullMass_iff_isNonPluripolar hn hσ hμ).mpr hnp
  exact ⟨u, ⟨hu, hsup⟩, fun v ⟨hv, hvsup⟩ ↦
    dinew_fullMass_unique hn hσ hμ v u hv hvsup hu hsup⟩

/-- **Full-mass existence-and-uniqueness characterization**: a Borel measure `μ` of total mass
`kahlerMeasure hσ Set.univ` admits a unique normalized full-mass Monge–Ampère solution
`u ∈ ℰ(M, σ)` with `sSup (Set.range u) = 0` if and only if `μ` is `σ`-non-pluripolar. -/
@[megatheorem_corollary]
theorem guedjZeriahi_existsUnique_fullMass_iff
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ) :
    (∃! u : M → EReal, IsFullMassMASolution hσ u μ ∧ sSup (Set.range u) = 0) ↔
      IsNonPluripolarMeasure hσ μ :=
  ⟨fun ⟨_, ⟨hu, _⟩, _⟩ ↦ hu.isNonPluripolarMeasure,
   guedjZeriahi_existsUnique_fullMass_of_isNonPluripolar hn hσ hμ⟩

/-- **Finite-energy existence-and-uniqueness characterization**: a Borel measure `μ` of total mass
`kahlerMeasure hσ Set.univ` admits a unique normalized finite-energy Monge–Ampère solution
`u ∈ ℰ¹(M, σ)` with `sSup (Set.range u) = 0` if and only if every finite-energy potential
`v ∈ ℰ¹(M, σ)` satisfies `∫⁻ x, (v x).abs ∂μ < ⊤`. -/
@[megatheorem_corollary]
theorem guedjZeriahi_existsUnique_finiteEnergy_iff
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ) :
    (∃! u : M → EReal, IsFiniteEnergyMASolution hσ u μ ∧ sSup (Set.range u) = 0) ↔
      ∀ (v : M → EReal) (ν : Measure M),
        IsFiniteEnergyMASolution hσ v ν → ∫⁻ x, (v x).abs ∂μ < ⊤ :=
  ⟨fun ⟨u, hu, _⟩ ↦ (guedjZeriahi_finiteEnergy_iff hn hσ hμ).mp ⟨u, hu⟩,
   fun hint ↦ by
     obtain ⟨u, hu, hsup⟩ := (guedjZeriahi_finiteEnergy_iff hn hσ hμ).mpr hint
     exact ⟨u, ⟨hu, hsup⟩, fun v ⟨hv, hvsup⟩ ↦
       dinew_fullMass_unique hn hσ hμ v u hv.isFullMassMASolution hvsup
         hu.isFullMassMASolution hsup⟩⟩

/-- **Unconditional solvability for normalized `ℝ≥0∞` densities**: every measure
`(kahlerMeasure hσ).withDensity f` of total mass `kahlerMeasure hσ Set.univ` admits a unique
normalized full-mass Monge–Ampère solution `u : M → EReal` with `sSup (Set.range u) = 0`. -/
@[megatheorem_corollary]
theorem guedjZeriahi_existsUnique_withDensity
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {f : M → ℝ≥0∞}
    (hf_mass : ∫⁻ x, f x ∂kahlerMeasure hσ = kahlerMeasure hσ Set.univ) :
    ∃! u : M → EReal,
      IsFullMassMASolution hσ u ((kahlerMeasure hσ).withDensity f) ∧
        sSup (Set.range u) = 0 := by
  have hμ : ((kahlerMeasure hσ).withDensity f) Set.univ = kahlerMeasure hσ Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hf_mass]
  exact guedjZeriahi_existsUnique_fullMass_of_isNonPluripolar hn hσ hμ
    (isNonPluripolarMeasure_withDensity hσ f)

/-- **Unconditional $L^1$-density solvability in `ℰ(M, σ)`**: every nonnegative integrable density
`f ∈ L¹(M, kahlerMeasure)` with `ENNReal.ofReal (∫ x, f x ∂kahlerMeasure hσ) =
kahlerMeasure hσ Set.univ` admits a unique normalized full-mass Monge–Ampère solution
`u : M → EReal` with `sSup (Set.range u) = 0`. -/
@[megatheorem_corollary]
theorem guedjZeriahi_existsUnique_l1_density
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {f : M → ℝ} (hf_int : Integrable f (kahlerMeasure hσ)) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_mass : ENNReal.ofReal (∫ x, f x ∂kahlerMeasure hσ) = kahlerMeasure hσ Set.univ) :
    ∃! u : M → EReal,
      IsFullMassMASolution hσ u
          ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧
        sSup (Set.range u) = 0 := by
  refine guedjZeriahi_existsUnique_withDensity hn hσ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn), hf_mass]

/-- **Measure-domination criterion for finite-energy solvability**: if a Borel measure `μ` of
total mass `kahlerMeasure hσ Set.univ` satisfies `μ ≤ A • ν` for a finite constant `A ≠ ⊤` and
some measure `ν` admitting a finite-energy Monge–Ampère solution `w`, then `μ` admits a unique
normalized finite-energy Monge–Ampère solution `u` with `sSup (Set.range u) = 0`. -/
@[megatheorem_corollary]
theorem guedjZeriahi_existsUnique_finiteEnergy_of_le_smul
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} (hμ : μ Set.univ = kahlerMeasure hσ Set.univ)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) {w : M → EReal} {ν : Measure M}
    (hw : IsFiniteEnergyMASolution hσ w ν) (hle : μ ≤ A • ν) :
    ∃! u : M → EReal, IsFiniteEnergyMASolution hσ u μ ∧ sSup (Set.range u) = 0 := by
  obtain ⟨c, hc⟩ := hw.1.1.exists_add_const_sSup_range_eq_zero
  have hν_int : ∀ (v : M → EReal) (η : Measure M),
      IsFiniteEnergyMASolution hσ v η → ∫⁻ x, (v x).abs ∂ν < ⊤ :=
    (guedjZeriahi_finiteEnergy_iff hn hσ hw.1.2.2.1).mp ⟨_, hw.add_const c, hc⟩
  obtain ⟨u, hu, hsup⟩ := (guedjZeriahi_finiteEnergy_iff hn hσ hμ).mpr fun v η hv ↦ by
    calc ∫⁻ x, (v x).abs ∂μ
        ≤ ∫⁻ x, (v x).abs ∂(A • ν) := lintegral_mono' hle le_rfl
      _ = A * ∫⁻ x, (v x).abs ∂ν := lintegral_smul_measure A _
      _ < ⊤ := ENNReal.mul_lt_top hA.lt_top (hν_int v η hv)
  exact ⟨u, ⟨hu, hsup⟩, fun v ⟨hv, hvsup⟩ ↦
    dinew_fullMass_unique hn hσ hμ v u hv.1 hvsup hu.1 hsup⟩

/-- **Finite-energy solvability for bounded measurable densities**: every measurable density
`0 ≤ f ≤ K` with `ENNReal.ofReal (∫ x, f x ∂kahlerMeasure hσ) = kahlerMeasure hσ Set.univ`
admits a unique normalized finite-energy Monge–Ampère solution `u : M → EReal` with
`sSup (Set.range u) = 0`. -/
@[megatheorem_corollary]
theorem guedjZeriahi_existsUnique_finiteEnergy_of_bounded_density
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {f : M → ℝ} {K : ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ K)
    (hf_mass : ENNReal.ofReal (∫ x, f x ∂kahlerMeasure hσ) = kahlerMeasure hσ Set.univ) :
    ∃! u : M → EReal,
      IsFiniteEnergyMASolution hσ u
          ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧
        sSup (Set.range u) = 0 := by
  have hf_int : Integrable f (kahlerMeasure hσ) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable K
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]
        exact hf_le x)
  have hμ : ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) Set.univ =
      kahlerMeasure hσ Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn), hf_mass]
  have hle : (kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal K • kahlerMeasure hσ := Measure.le_iff.mpr fun s hs ↦ by
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul]
    calc ∫⁻ x in s, ENNReal.ofReal (f x) ∂kahlerMeasure hσ
        ≤ ∫⁻ _ in s, ENNReal.ofReal K ∂kahlerMeasure hσ :=
          setLIntegral_mono' hs fun x _ ↦ ENNReal.ofReal_le_ofReal (hf_le x)
      _ = ENNReal.ofReal K * kahlerMeasure hσ s := setLIntegral_const s _
  exact guedjZeriahi_existsUnique_finiteEnergy_of_le_smul hn hσ hμ ENNReal.ofReal_ne_top
    (isFiniteEnergyMASolution_zero hσ) hle

/-- **Kołodziej existence and uniqueness of continuous solutions for $L^p$ densities (`p > 1`)**:
every measurable nonnegative density `f ∈ L^p(M, kahlerMeasure)` of total integral
`kahlerMeasure hσ Set.univ` admits a unique continuous normalized full-mass Monge–Ampère
solution `u : C(M, ℝ)`. -/
theorem kolodziej_existsUnique_continuous_of_lp_density
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {f : M → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lp : MemLp f p (kahlerMeasure hσ))
    (hf_mass : ∫⁻ x, ENNReal.ofReal (f x) ∂kahlerMeasure hσ = kahlerMeasure hσ Set.univ) :
    ∃! u : C(M, ℝ), sSup (Set.range u) = 0 ∧
      IsFullMassMASolution hσ (fun x ↦ (u x : EReal))
        ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  (kolodziej_lp_linfty_mongeAmpere hn hσ hp1 hptop).1 f hf_meas hf_nn hf_lp hf_mass

/-- **Kołodziej continuous finite-energy solutions for $L^p$ densities (`p > 1`)**: the unique
normalized continuous solution `u : C(M, ℝ)` for a normalized nonnegative $L^p$ density
automatically has finite energy (`IsFiniteEnergyMASolution`). -/
theorem kolodziej_existsUnique_continuous_finiteEnergy_of_lp_density
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {f : M → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lp : MemLp f p (kahlerMeasure hσ))
    (hf_mass : ∫⁻ x, ENNReal.ofReal (f x) ∂kahlerMeasure hσ = kahlerMeasure hσ Set.univ) :
    ∃! u : C(M, ℝ), sSup (Set.range u) = 0 ∧
      IsFiniteEnergyMASolution hσ (fun x ↦ (u x : EReal))
        ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  obtain ⟨u, ⟨hsup, hsol⟩, huniq⟩ :=
    kolodziej_existsUnique_continuous_of_lp_density hn hσ hp1 hptop hf_meas hf_nn hf_lp hf_mass
  exact ⟨u, ⟨hsup, isFiniteEnergyMASolution_of_continuous hsol⟩,
    fun v ⟨hvsup, hvfe⟩ ↦ huniq v ⟨hvsup, hvfe.1⟩⟩

/-- **Kołodziej uniform $L^\infty$ oscillation estimate**: for `1 < p < ∞` and any finite `L^p`
bound `B ≠ ⊤`, there exists `C ≥ 0` bounding `-C ≤ u x ≤ 0` uniformly across all normalized
continuous solutions with `eLpNorm f p (kahlerMeasure hσ) ≤ B`. -/
theorem kolodziej_osc_bound_of_lp_density
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : M → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
        eLpNorm f p (kahlerMeasure hσ) ≤ B →
        (∫⁻ x, ENNReal.ofReal (f x) ∂kahlerMeasure hσ = kahlerMeasure hσ Set.univ) →
        ∀ u : C(M, ℝ), sSup (Set.range u) = 0 →
          IsFullMassMASolution hσ (fun x ↦ (u x : EReal))
            ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) →
          ∀ x : M, -C ≤ u x ∧ u x ≤ 0 :=
  (kolodziej_lp_linfty_mongeAmpere hn hσ hp1 hptop).2 B hB

/-- **Continuous finite-energy potentials for klt-dominated densities**: if a measurable
nonnegative normalized density `f` satisfies `f ≤ g * h` with `g ≤ M₀` bounded above and
`0 ≤ h ∈ L^p(M, kahlerMeasure)` for some `1 < p < ∞`, then `f ∈ L^p(M, kahlerMeasure)` and
there exists a unique normalized continuous finite-energy Monge–Ampère solution `u : C(M, ℝ)`. -/
theorem kolodziej_continuous_of_klt_dominated_density
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {f g h : M → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {M₀ : ℝ} (hg_le : ∀ x, g x ≤ M₀) (hh_nn : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x ≤ g x * h x) (hh_lp : MemLp h p (kahlerMeasure hσ))
    (hf_mass : ∫⁻ x, ENNReal.ofReal (f x) ∂kahlerMeasure hσ = kahlerMeasure hσ Set.univ) :
    ∃! u : C(M, ℝ), sSup (Set.range u) = 0 ∧
      IsFiniteEnergyMASolution hσ (fun x ↦ (u x : EReal))
        ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hf_lp : MemLp f p (kahlerMeasure hσ) := by
    refine MemLp.mono (hh_lp.const_mul M₀) hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hh_nn x)]
    calc f x ≤ g x * h x := hdom x
      _ ≤ M₀ * h x := mul_le_mul_of_nonneg_right (hg_le x) (hh_nn x)
      _ ≤ |M₀| * h x := mul_le_mul_of_nonneg_right (le_abs_self M₀) (hh_nn x)
  exact kolodziej_existsUnique_continuous_finiteEnergy_of_lp_density hn hσ hp1 hptop hf_meas hf_nn
    hf_lp hf_mass

end GuedjZeriahiMegatheorems

/-! ### Part 4: Base-case witnesses and hypothesis-sharpness counterexamples -/

section DiracSharpness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T1Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Sharpness of the non-pluripolar hypothesis (Dirac obstruction)**: if `{x₀}` is
`σ`-pluripolar on a `T1` Kähler manifold `(M, σ)`, then for any nonzero weight `c ≠ 0` the
atomic measure `c • Measure.dirac x₀` is not non-pluripolar and admits no full-mass Monge–Ampère
solution. -/
theorem not_isNonPluripolarMeasure_dirac_of_isPluripolar [LindelofSpace M] (hσ : σ.IsKahler E)
    {x₀ : M} (hx₀ : IsPluripolar hσ {x₀}) {c : ℝ≥0∞} (hc : c ≠ 0) :
    ¬ IsNonPluripolarMeasure hσ (c • Measure.dirac x₀) ∧
      ¬ ∃ u : M → EReal, IsFullMassMASolution hσ u (c • Measure.dirac x₀) := by
  have hnot : ¬ IsNonPluripolarMeasure hσ (c • Measure.dirac x₀) := by
    intro hnp
    have h0 := hnp {x₀} isClosed_singleton.measurableSet hx₀
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton x₀),
      mul_one] at h0
    exact hc h0
  exact ⟨hnot, fun ⟨u, hu⟩ ↦ not_isFullMassMASolution_of_not_isNonPluripolar hnot u hu⟩

end DiracSharpness

section StandardAxiomsWitnesses

open PaperLib.Geometry.Complex
  (GaussianComplexTorus gaussianLattice isKahler_gaussianTorusKahlerForm)

private lemma zero_guedjZeriahi_witness {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hn : 0 < Module.finrank ℂ E) :
    0 < Module.finrank ℂ E ∧ 0 < kahlerMeasure hσ Set.univ ∧
      IsNonPluripolarMeasure hσ (kahlerMeasure hσ) ∧
      ∃ u : C(M, ℝ), sSup (Set.range u) = 0 ∧
        sSup (Set.range (fun x : M ↦ (u x : EReal))) = 0 ∧
        IsFullMassMASolution hσ (fun x ↦ (u x : EReal))
          ((kahlerMeasure hσ).withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ))) ∧
        IsFiniteEnergyMASolution hσ (fun x ↦ (u x : EReal))
          ((kahlerMeasure hσ).withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ))) := by
  have hdens : (kahlerMeasure hσ).withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) =
      kahlerMeasure hσ := by simp
  refine ⟨hn, kahlerMeasure_univ_pos hσ, isNonPluripolarMeasure_kahlerMeasure hσ,
    ContinuousMap.const M 0, ?_, ?_, ?_, ?_⟩
  · rw [show Set.range (ContinuousMap.const M (0 : ℝ)) = {0} from Set.range_const, csSup_singleton]
  · change sSup (Set.range (fun _ : M ↦ ((0 : ℝ) : EReal))) = 0
    have hrange : Set.range (fun _ : M ↦ ((0 : ℝ) : EReal)) = {0} := by
      simpa only [EReal.coe_zero] using
        (Set.range_const : Set.range (fun _ : M ↦ (0 : EReal)) = {0})
    rw [hrange, sSup_singleton]
  · rw [hdens]; simpa only [ContinuousMap.const_apply] using isFullMassMASolution_const hσ 0
  · rw [hdens]; simpa only [ContinuousMap.const_apply] using isFiniteEnergyMASolution_const hσ 0

/-- The canonical quotient measurable space on `GaussianComplexTorus = ℂ / (ℤ + ℤ i)` coincides
with its Borel `σ`-algebra. -/
theorem borelSpace_gaussianComplexTorus : BorelSpace GaussianComplexTorus := by
  constructor
  let q : ℂ → GaussianComplexTorus := Quotient.mk (AddAction.orbitRel gaussianLattice ℂ)
  have hq_loc : IsLocalHomeomorph q :=
    (TauCeti.isLocalDiffeomorph_addQuotientMk (G := gaussianLattice) (M := ℂ)
      (I := 𝓘(ℂ, ℂ)) (n := ∞)).isLocalHomeomorph
  refine le_antisymm ?_
    (MeasurableSpace.generateFrom_le fun s hs ↦ (hs.preimage hq_loc.continuous).measurableSet)
  intro s hs
  have hcov : ∀ x : GaussianComplexTorus,
      ∃ e : OpenPartialHomeomorph ℂ GaussianComplexTorus, x ∈ e.target ∧ q = e := fun x ↦ by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨e, hz, heq⟩ := hq_loc z
    exact ⟨e, by change q z ∈ e.target; rw [heq]; exact e.map_source hz, heq⟩
  choose e he_mem he_eq using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (e x).target)
    (fun x ↦ (e x).open_target) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, he_mem x⟩)
  have hunion : s = ⋃ x ∈ t, s ∩ (e x).target := by
    ext y; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hy ↦ ?_, fun ⟨_, _, hy, _⟩ ↦ hy⟩
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    exact ⟨x, hx, hy, hyx⟩
  rw [hunion]
  refine Finset.measurableSet_biUnion t fun x _ ↦ ?_
  let g : (e x).target → ℂ := fun y ↦ (e x).symm y.1
  have hpiece : s ∩ (e x).target = Subtype.val '' (g ⁻¹' ((q ⁻¹' s) ∩ (e x).source)) := by
    ext y
    simp only [g, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Subtype.exists,
      exists_and_right, exists_eq_right]
    refine ⟨fun ⟨hys, hyt⟩ ↦ ⟨⟨hyt, ?_⟩, (e x).map_target hyt⟩, fun ⟨⟨hyt, hys⟩, _⟩ ↦ ⟨?_, hyt⟩⟩
    · rw [he_eq x, (e x).right_inv hyt]; exact hys
    · rwa [he_eq x, (e x).right_inv hyt] at hys
  rw [hpiece]
  let _ : MeasurableSpace GaussianComplexTorus := borel GaussianComplexTorus
  have : BorelSpace GaussianComplexTorus := ⟨rfl⟩
  have hq_meas : MeasurableSet (q ⁻¹' s) := hs
  have hg_cont : Continuous g :=
    (e x).continuousOn_symm.comp_continuous continuous_subtype_val fun y ↦ y.2
  exact (MeasurableEmbedding.subtype_coe (e x).open_target.measurableSet).measurableSet_image.mpr
    (hg_cont.measurable (hq_meas.inter (e x).open_source.measurableSet))

/-- **Base case 1 (Compact flat complex torus `GaussianComplexTorus`)**: on
`GaussianComplexTorus = ℂ / (ℤ + ℤ i)` with `isKahler_gaussianTorusKahlerForm`, the constant zero
potential `u₀ = 0` is a normalized continuous full-mass and finite-energy Monge–Ampère solution
for the Kähler volume measure (density `f = 1`). -/
example :
    0 < Module.finrank ℂ ℂ ∧
      0 < kahlerMeasure isKahler_gaussianTorusKahlerForm Set.univ ∧
      IsNonPluripolarMeasure isKahler_gaussianTorusKahlerForm
        (kahlerMeasure isKahler_gaussianTorusKahlerForm) ∧
      ∃ u : C(GaussianComplexTorus, ℝ),
        sSup (Set.range u) = 0 ∧
        sSup (Set.range (fun x : GaussianComplexTorus ↦ (u x : EReal))) = 0 ∧
        IsFullMassMASolution isKahler_gaussianTorusKahlerForm (fun x ↦ (u x : EReal))
          ((kahlerMeasure isKahler_gaussianTorusKahlerForm).withDensity
            (fun _ ↦ ENNReal.ofReal (1 : ℝ))) ∧
        IsFiniteEnergyMASolution isKahler_gaussianTorusKahlerForm (fun x ↦ (u x : EReal))
          ((kahlerMeasure isKahler_gaussianTorusKahlerForm).withDensity
            (fun _ ↦ ENNReal.ofReal (1 : ℝ))) := by
  have : BorelSpace GaussianComplexTorus := borelSpace_gaussianComplexTorus
  exact zero_guedjZeriahi_witness isKahler_gaussianTorusKahlerForm (by simp)

/-- **Base case 2 (Riemann sphere `OnePoint ℂ ≅ ℂℙ¹`)**: on `OnePoint ℂ` (equipped with its Borel
`σ`-algebra) with the Fubini–Study Kähler form `OnePoint.isKahler_fubiniStudyForm`, the constant
zero potential `u₀ = 0` is a normalized continuous full-mass and finite-energy Monge–Ampère
solution for the Fubini–Study volume measure (density `f = 1`). -/
example :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    0 < Module.finrank ℂ ℂ ∧
      0 < kahlerMeasure OnePoint.isKahler_fubiniStudyForm Set.univ ∧
      IsNonPluripolarMeasure OnePoint.isKahler_fubiniStudyForm
        (kahlerMeasure OnePoint.isKahler_fubiniStudyForm) ∧
      ∃ u : C(OnePoint ℂ, ℝ),
        sSup (Set.range u) = 0 ∧
        sSup (Set.range (fun x : OnePoint ℂ ↦ (u x : EReal))) = 0 ∧
        IsFullMassMASolution OnePoint.isKahler_fubiniStudyForm (fun x ↦ (u x : EReal))
          ((kahlerMeasure OnePoint.isKahler_fubiniStudyForm).withDensity
            (fun _ ↦ ENNReal.ofReal (1 : ℝ))) ∧
        IsFiniteEnergyMASolution OnePoint.isKahler_fubiniStudyForm (fun x ↦ (u x : EReal))
          ((kahlerMeasure OnePoint.isKahler_fubiniStudyForm).withDensity
            (fun _ ↦ ENNReal.ofReal (1 : ℝ))) := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  exact zero_guedjZeriahi_witness OnePoint.isKahler_fubiniStudyForm (by simp)

/-- Direct typeclass-inferred non-degenerate application of
`guedjZeriahi_weightedEnergy_existsUnique_iff` (at `f = 0`, `f = id`, and `f = Real.sqrt`) on the
compact connected Kähler torus `GaussianComplexTorus`. -/
example :
    (∃! u : GaussianComplexTorus → EReal,
      IsFullMassMASolution isKahler_gaussianTorusKahlerForm u
        (kahlerMeasure isKahler_gaussianTorusKahlerForm) ∧ sSup (Set.range u) = 0) ∧
    (∃! u : GaussianComplexTorus → EReal,
      IsFiniteEnergyMASolution isKahler_gaussianTorusKahlerForm u
        (kahlerMeasure isKahler_gaussianTorusKahlerForm) ∧ sSup (Set.range u) = 0) ∧
    (∃! u : GaussianComplexTorus → EReal,
      IsWeightedEnergyMASolution isKahler_gaussianTorusKahlerForm Real.sqrt u
        (kahlerMeasure isKahler_gaussianTorusKahlerForm) ∧ sSup (Set.range u) = 0) := by
  have : BorelSpace GaussianComplexTorus := borelSpace_gaussianComplexTorus
  have hσ := isKahler_gaussianTorusKahlerForm
  have hn : 0 < Module.finrank ℂ ℂ := by simp
  have hconc_sqrt : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [Set.mem_Ici, smul_eq_mul] at hx hy ⊢
    refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    nlinarith [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x - Real.sqrt y))]
  refine ⟨(guedjZeriahi_existsUnique_fullMass_iff hn hσ rfl).mpr
      (isNonPluripolarMeasure_kahlerMeasure hσ),
    (guedjZeriahi_existsUnique_finiteEnergy_iff hn hσ rfl).mpr
      fun v _ hv ↦ hv.isKahlerPSH.lintegral_abs_lt_top,
    (guedjZeriahi_weightedEnergy_existsUnique_iff hn hσ Real.sqrt_zero
      (Real.sqrt_monotone.monotoneOn _) hconc_sqrt Real.continuous_sqrt.continuousOn rfl).mpr
      fun v _ hv ↦ (lintegral_mono fun x ↦ mongeAmpereWeightExt_le_linear Real.sqrt_zero
        (Real.sqrt_monotone.monotoneOn _) hconc_sqrt (v x).abs).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, hv.1.isKahlerPSH.lintegral_abs_lt_top⟩)

/-- Direct typeclass-inferred non-degenerate application of the Guedj–Zeriahi–Dinew weighted
Monge–Ampère pillar (at `f = 0` and `f = id`) on the Riemann sphere `OnePoint ℂ ≅ ℂℙ¹`. -/
example :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    (∃! u : OnePoint ℂ → EReal,
      IsFullMassMASolution OnePoint.isKahler_fubiniStudyForm u
        (kahlerMeasure OnePoint.isKahler_fubiniStudyForm) ∧ sSup (Set.range u) = 0) ∧
    (∃! u : OnePoint ℂ → EReal,
      IsFiniteEnergyMASolution OnePoint.isKahler_fubiniStudyForm u
        (kahlerMeasure OnePoint.isKahler_fubiniStudyForm) ∧ sSup (Set.range u) = 0) := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  have hσ := OnePoint.isKahler_fubiniStudyForm
  have hn : 0 < Module.finrank ℂ ℂ := by simp
  refine ⟨(guedjZeriahi_existsUnique_fullMass_iff hn hσ rfl).mpr
      (isNonPluripolarMeasure_kahlerMeasure hσ),
    (guedjZeriahi_existsUnique_finiteEnergy_iff hn hσ rfl).mpr
      fun v _ hv ↦ hv.isKahlerPSH.lintegral_abs_lt_top⟩

/-- **Sharpness 2 (Total-mass normalization is sharp on `OnePoint ℂ`)**: on `OnePoint ℂ` (equipped
with its Borel `σ`-algebra), the measure `μ = 2 • kahlerMeasure OnePoint.isKahler_fubiniStudyForm`
is non-pluripolar, yet fails the total-mass normalization `μ Set.univ ≠ kahlerMeasure hσ Set.univ`
and admits no full-mass Monge–Ampère solution. -/
theorem mass_normalization_sharpness_onePoint :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let hσ := OnePoint.isKahler_fubiniStudyForm
    let μ : Measure (OnePoint ℂ) := (2 : ℝ≥0∞) • kahlerMeasure hσ
    IsNonPluripolarMeasure hσ μ ∧
      μ Set.univ ≠ kahlerMeasure hσ Set.univ ∧
      ¬ ∃ u : OnePoint ℂ → EReal, IsFullMassMASolution hσ u μ := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  dsimp only
  set hσ := OnePoint.isKahler_fubiniStudyForm
  have hne : ((2 : ℝ≥0∞) • kahlerMeasure hσ) Set.univ ≠ kahlerMeasure hσ Set.univ := by
    rw [smul_apply, smul_eq_mul]
    intro heq
    have h21 : (2 : ℝ≥0∞) = 1 :=
      (ENNReal.mul_left_inj (kahlerMeasure_univ_pos hσ).ne' (kahlerMeasure_univ_ne_top hσ)).mp
        (by simpa only [one_mul] using heq)
    norm_num at h21
  exact ⟨isNonPluripolarMeasure_of_le_smul le_rfl (isNonPluripolarMeasure_kahlerMeasure hσ),
    hne, fun ⟨_, hu⟩ ↦ hne hu.2.2.1⟩

/-- **Sharpness 1 (Kawamata log terminal threshold `a < 1` vs `1 ≤ a`)**: on any complex disk
`ball (0 : ℂ) R` (`0 < R`), every sub-critical exponent `a < 1` admits `p ∈ (1, ∞)` with
`MemLp (fun z : ℂ ↦ ‖z‖ ^ (-2 * a)) p (volume.restrict (ball 0 R))`, whereas every critical or
super-critical exponent `1 ≤ a` fails even `L¹` integrability
(`∫⁻ z in ball 0 R, ENNReal.ofReal (‖z‖ ^ (-2 * a)) = ⊤`). -/
theorem klt_disk_exponent_one_sharpness {R : ℝ} (hR : 0 < R) :
    (∀ a : ℝ, a < 1 → ∃ p : ℝ≥0∞, 1 < p ∧ p ≠ ⊤ ∧
      MemLp (fun z : ℂ ↦ ‖z‖ ^ (-2 * a)) p (volume.restrict (ball (0 : ℂ) R))) ∧
    (∀ a : ℝ, 1 ≤ a →
      (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖z‖ ^ (-2 * a))) = ⊤) := by
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ Complex.setLIntegral_ball_norm_rpow_neg_two_mul_eq_top hR ha⟩
  rcases le_or_gt a 0 with ha0 | ha0
  · exact ⟨2, by norm_num, by simp, Complex.memLp_ball_norm_rpow_neg_two_mul hR (by norm_num)
      (by simp) (by simp only [ENNReal.toReal_ofNat]; linarith)⟩
  · set q : ℝ := (1 + a⁻¹) / 2
    have hinv : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha
    have hq1 : 1 < q := by dsimp [q]; linarith
    have hqa : q * a < 1 := by
      rw [show q * a = (a + 1) / 2 by dsimp [q]; field_simp [ha0.ne']]; linarith
    exact ⟨ENNReal.ofReal q, ENNReal.one_lt_ofReal.mpr hq1, ENNReal.ofReal_ne_top,
      Complex.memLp_ball_norm_rpow_neg_two_mul hR (ENNReal.one_lt_ofReal.mpr hq1)
        ENNReal.ofReal_ne_top (by rwa [ENNReal.toReal_ofReal (zero_lt_one.trans hq1).le])⟩

/-- **Sharpness 3 (Weight concavity and monotonicity hypotheses)**: on `[0, ∞)`, superlinear convex
weights such as `t ↦ t ^ 2` fail concavity, and decreasing weights such as `t ↦ -t` fail
monotonicity, demonstrating that both structural hypotheses on the Guedj–Zeriahi weight `f` are
non-vacuous. -/
theorem weightedEnergy_weight_hypotheses_sharpness :
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ 2) ∧
      ¬ MonotoneOn (fun t : ℝ ↦ -t) (Set.Ici 0) :=
  ⟨fun h ↦ by
    have hmid := h.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at hmid,
   fun h ↦ by
    have hle := h (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num)
    norm_num at hle⟩

end StandardAxiomsWitnesses

end PaperLib.Geometry.Complex.Pluripotential

end
