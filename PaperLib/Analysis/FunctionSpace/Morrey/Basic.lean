/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Banach

import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Adams
import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.ChiarenzaFrasca

/-!
# Morrey Spaces: Extended Norm, Completeness, Endpoints, Hölder Nesting, and Maximal Bounds

This module develops a unified function-space API for classical Morrey spaces `M^{p, λ}(X, μ)`,
built directly on `MeasureTheory.eMorreySeminorm`, `MeasureTheory.MemMorrey`, and the Banach
space `MeasureTheory.MorreySpace`.

## Main definitions

* `PaperLib.MeasureTheory.Morrey.eMorreyNorm` and `PaperLib.MeasureTheory.Morrey.MemMorrey`:
  extended Morrey `(p, λ)`-seminorm and membership predicate in function-first argument order.

## Main results

* Ball characterizations and seminorm API: `eMorreyNorm_eq_iSup_ball`,
  `eMorreyNorm_eq_iSup_closedBall`, `le_eMorreyNorm_ball`, `eMorreyNorm_le_iff_ball`,
  `le_eMorreyNorm_closedBall`, `eMorreyNorm_le_iff_closedBall`, `eMorreyNorm_zero`,
  `eMorreyNorm_const_smul`, `eMorreyNorm_add_le`, `eMorreyNorm_mono_ae`, `eMorreyNorm_congr_ae`,
  and closure laws `MemMorrey.zero`, `MemMorrey.const_smul`, `MemMorrey.neg`, `MemMorrey.add`,
  `MemMorrey.sub`, and `MemMorrey.congr_ae`.
* Completeness and doubling-measure growth: `eMorreyNorm_morreySpace_eq_enorm`,
  `morreySpace_completeSpace`, sequential completeness `exists_memMorrey_tendsto_of_cauchySeq`,
  and dyadic ball-integral growth `setLIntegral_closedBall_two_pow_mul_le_of_isDoublingMeasureWith`.
* Endpoint identifications: `M^{p, 0} = L^p` (`eMorreyNorm_zero_growth_eq_eLpNorm`,
  `memMorrey_zero_growth_iff_memLp`), `M^{p, d} = L^∞` (`eMorreyNorm_finrank_eq_eLpNorm_top`,
  `memMorrey_finrank_iff_memLp_top`), and supercritical vanishing for `λ > d`
  (`ae_eq_zero_of_memMorrey_of_finrank_lt`).
* Hölder nesting preserving `(d - λ) / p`: `eMorreyNorm_le_of_holder_scaling_of_measure_ball_le`,
  `MemMorrey.of_holder_scaling_of_measure_ball_le`, `eMorreyNorm_le_of_holder_scaling`, and
  `MemMorrey.of_holder_scaling`.
* Maximal and potential bounds: Chiarenza–Frasca boundedness of the centered Hardy–Littlewood
  maximal operator (`exists_eMorreyNorm_maximalFunction_le`,
  `exists_eMorreyNorm_maximalFunction_le_euclidean`, `MemMorrey.maximalFunction`) and Adams
  boundedness of Riesz potentials and fractional maximal operators
  (`exists_eMorreyNorm_rieszPotential_le`, `exists_eMorreyNorm_fractionalMaximalFunction_le`,
  `MemMorrey.rieszPotential`, `MemMorrey.fractionalMaximalFunction`), and the explicit power-law
  nesting example `memMorrey_abs_rpow_neg_quarter_holder_nesting`.

## References

* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 2 & Ch. 4, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of
  Functions*][lawrenceronald2025] (2025), 2nd ed., CRC Press, Ch. 1 & Ch. 4,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.
* [J. Heinonen, *Lectures on Analysis on Metric Spaces*][heinonen2001] (2001), Universitext,
  Springer-Verlag, New York, Ch. 1–2, doi:10.1007/978-1-4613-0131-8, ISBN 0-387-95104-0,
  MR1800917.
* C. B. Morrey, Jr., *On the solutions of quasi-linear elliptic partial differential equations*,
  Trans. Amer. Math. Soc. 43 (1938), 126–166.
* F. Chiarenza and M. Frasca, *Morrey spaces and Hardy–Littlewood maximal function*,
  Rend. Mat. Appl. (7) 7 (1987), 273–279.
* D. R. Adams, *A note on Riesz potentials*, Duke Math. J. 42 (1975), 765–778.

## Tags

Morrey space, Hardy-Littlewood maximal operator, Riesz potential, Holder nesting, doubling measure
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory.Morrey

private lemma iSup₃_rpow_eq {α : Type*} {p : ℝ} (hp : 0 < p) (g : α → ℝ → ℝ≥0∞) :
    (⨆ (x : α) (r : ℝ) (_ : 0 < r), g x r) ^ (1 / p) =
      ⨆ (x : α) (r : ℝ) (_ : 0 < r), (g x r) ^ (1 / p) := by
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.rpow_le_rpow_iff hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one]
    refine iSup_le fun x ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    have hle : (g x r) ^ (1 / p) ≤ ⨆ (x : α) (r : ℝ) (_ : 0 < r), (g x r) ^ (1 / p) :=
      le_iSup_of_le x (le_iSup_of_le r (le_iSup_of_le hr le_rfl))
    have hpow := ENNReal.rpow_le_rpow hle hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hpow
  · refine iSup_le fun x ↦ iSup_le fun r ↦ iSup_le fun hr ↦
      ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp.le)
    exact le_iSup_of_le x (le_iSup_of_le r (le_iSup_of_le hr le_rfl))

/-! ### 1. Morrey Extended Norm and Membership -/

section Basic

variable {X F G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The extended Morrey `(p, λ)`-seminorm of `f : X → F` with respect to `μ`:
`‖f‖_{M^{p, λ}(μ)} = (sup_{x ∈ X, r > 0} r^{-λ} ∫_{B̄(x, r)} ‖f(y)‖ₑ^p dμ(y))^{1 / p}`. -/
@[expose]
noncomputable def eMorreyNorm [ENorm F] (f : X → F) (p lam : ℝ) (μ : Measure X) : ℝ≥0∞ :=
  MeasureTheory.eMorreySeminorm μ p lam f

/-- Membership predicate `f ∈ M^{p, λ}(X, G; μ)`: `f` is `μ`-a.e. strongly measurable and has
finite extended Morrey `(p, λ)`-seminorm. -/
@[expose]
def MemMorrey [NormedAddCommGroup G] (f : X → G) (p lam : ℝ) (μ : Measure X) : Prop :=
  MeasureTheory.MemMorrey μ p lam f

/-- Unfolding identity for `eMorreyNorm` in terms of `MeasureTheory.eMorreySeminorm`. -/
theorem eMorreyNorm_def [ENorm F] (f : X → F) (p lam : ℝ) (μ : Measure X) :
    eMorreyNorm f p lam μ = MeasureTheory.eMorreySeminorm μ p lam f :=
  rfl

/-- Unfolding identity for `MemMorrey` in terms of `MeasureTheory.MemMorrey`. -/
theorem memMorrey_def [NormedAddCommGroup G] (f : X → G) (p lam : ℝ) (μ : Measure X) :
    MemMorrey f p lam μ = MeasureTheory.MemMorrey μ p lam f :=
  rfl

/-- Characterization of Morrey membership via `AEStronglyMeasurable` and finiteness of
`eMorreyNorm`. -/
theorem memMorrey_iff [NormedAddCommGroup G] {f : X → G} {p lam : ℝ} {μ : Measure X} :
    MemMorrey f p lam μ ↔ AEStronglyMeasurable f μ ∧ eMorreyNorm f p lam μ < ∞ :=
  MeasureTheory.memMorrey_iff

/-- Open-ball supremum characterization of `eMorreyNorm` for `0 < p`. -/
theorem eMorreyNorm_eq_iSup_ball [ENorm F] {p : ℝ} (hp : 0 < p) (f : X → F) (lam : ℝ)
    (μ : Measure X) :
    eMorreyNorm f p lam μ =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eMorreyNorm_def, MeasureTheory.eMorreySeminorm_eq_iSup_openBall, iSup₃_rpow_eq hp]

/-- Closed-ball supremum characterization of `eMorreyNorm` for `0 < p`. -/
theorem eMorreyNorm_eq_iSup_closedBall [ENorm F] {p : ℝ} (hp : 0 < p) (f : X → F) (lam : ℝ)
    (μ : Measure X) :
    eMorreyNorm f p lam μ =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        (ENNReal.ofReal (r ^ (-lam)) *
          ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eMorreyNorm_def, MeasureTheory.eMorreySeminorm_def, MeasureTheory.eMorreySeminormPow_def,
    iSup₃_rpow_eq hp]

/-- Each open-ball normalized `L^p` average is bounded by `eMorreyNorm`. -/
theorem le_eMorreyNorm_ball [ENorm F] {p : ℝ} (hp : 0 < p) {f : X → F} {lam : ℝ}
    {μ : Measure X} (x : X) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      eMorreyNorm f p lam μ := by
  rw [eMorreyNorm_eq_iSup_ball hp]
  exact le_iSup_of_le x (le_iSup_of_le r (le_iSup_of_le hr le_rfl))

/-- Upper-bound characterization of `eMorreyNorm` over all open balls. -/
theorem eMorreyNorm_le_iff_ball [ENorm F] {p : ℝ} (hp : 0 < p) {f : X → F} {lam : ℝ}
    {μ : Measure X} {C : ℝ≥0∞} :
    eMorreyNorm f p lam μ ≤ C ↔
      ∀ (x : X) (r : ℝ), 0 < r →
        (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤ C := by
  rw [eMorreyNorm_eq_iSup_ball hp]
  simp_rw [iSup_le_iff]

/-- Each closed-ball normalized `L^p` average is bounded by `eMorreyNorm`. -/
theorem le_eMorreyNorm_closedBall [ENorm F] {p : ℝ} (hp : 0 < p) {f : X → F} {lam : ℝ}
    {μ : Measure X} (x : X) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      eMorreyNorm f p lam μ := by
  rw [eMorreyNorm_eq_iSup_closedBall hp]
  exact le_iSup_of_le x (le_iSup_of_le r (le_iSup_of_le hr le_rfl))

/-- Upper-bound characterization of `eMorreyNorm` over all closed balls. -/
theorem eMorreyNorm_le_iff_closedBall [ENorm F] {p : ℝ} (hp : 0 < p) {f : X → F} {lam : ℝ}
    {μ : Measure X} {C : ℝ≥0∞} :
    eMorreyNorm f p lam μ ≤ C ↔
      ∀ (x : X) (r : ℝ), 0 < r →
        (ENNReal.ofReal (r ^ (-lam)) *
          ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤ C := by
  rw [eMorreyNorm_eq_iSup_closedBall hp]
  simp_rw [iSup_le_iff]

/-- The zero function has vanishing Morrey seminorm for every `0 < p`. -/
@[simp]
theorem eMorreyNorm_zero [NormedAddCommGroup G] {p : ℝ} (hp : 0 < p) (lam : ℝ) (μ : Measure X) :
    eMorreyNorm (0 : X → G) p lam μ = 0 :=
  MeasureTheory.eMorreySeminorm_zero hp μ lam

/-- Positive homogeneity of `eMorreyNorm` under scalar multiplication for `0 < p`. -/
theorem eMorreyNorm_const_smul [ENorm F] {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    {p : ℝ} (hp : 0 < p) (c : 𝕜) (f : X → F) (lam : ℝ) (μ : Measure X) :
    eMorreyNorm (c • f) p lam μ = ‖c‖ₑ * eMorreyNorm f p lam μ :=
  MeasureTheory.eMorreySeminorm_const_smul hp μ lam c f

/-- Subadditivity (Minkowski inequality) for `eMorreyNorm` when `1 ≤ p`. -/
theorem eMorreyNorm_add_le [NormedAddCommGroup G] {p : ℝ} (hp : 1 ≤ p) {f₁ f₂ : X → G}
    {lam : ℝ} {μ : Measure X}
    (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) μ) (hf₂ : AEMeasurable (fun y ↦ ‖f₂ y‖ₑ) μ) :
    eMorreyNorm (f₁ + f₂) p lam μ ≤ eMorreyNorm f₁ p lam μ + eMorreyNorm f₂ p lam μ :=
  MeasureTheory.eMorreySeminorm_add_le hp hf₁ hf₂

/-- Pointwise a.e. monotonicity of `eMorreyNorm` for `0 < p`. -/
theorem eMorreyNorm_mono_ae [ENorm F] {F' : Type*} [ENorm F'] {p : ℝ} (hp : 0 < p) {f : X → F}
    {g : X → F'} {lam : ℝ} {μ : Measure X} (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eMorreyNorm f p lam μ ≤ eMorreyNorm g p lam μ :=
  MeasureTheory.eMorreySeminorm_mono_ae hp h

/-- Almost-everywhere congruence invariance of `eMorreyNorm`. -/
theorem eMorreyNorm_congr_ae [ENorm F] {f₁ f₂ : X → F} {p lam : ℝ} {μ : Measure X}
    (h : f₁ =ᵐ[μ] f₂) :
    eMorreyNorm f₁ p lam μ = eMorreyNorm f₂ p lam μ :=
  MeasureTheory.eMorreySeminorm_congr_ae h

/-- A Morrey function is `μ`-a.e. strongly measurable. -/
@[fun_prop]
theorem MemMorrey.aestronglyMeasurable [NormedAddCommGroup G] {f : X → G} {p lam : ℝ}
    {μ : Measure X} (hf : MemMorrey f p lam μ) : AEStronglyMeasurable f μ :=
  (memMorrey_iff.mp hf).1

/-- A Morrey function has finite extended Morrey seminorm. -/
theorem MemMorrey.eMorreyNorm_lt_top [NormedAddCommGroup G] {f : X → G} {p lam : ℝ}
    {μ : Measure X} (hf : MemMorrey f p lam μ) : eMorreyNorm f p lam μ < ∞ :=
  (memMorrey_iff.mp hf).2

/-- The zero function belongs to `M^{p, λ}(X, G; μ)` for every `0 < p`. -/
theorem MemMorrey.zero [NormedAddCommGroup G] {p : ℝ} (hp : 0 < p) (lam : ℝ) (μ : Measure X) :
    MemMorrey (0 : X → G) p lam μ :=
  MeasureTheory.memMorrey_zero hp μ lam

/-- Scalar multiples preserve Morrey membership for `0 < p`. -/
theorem MemMorrey.const_smul [NormedAddCommGroup G] {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G]
    [NormSMulClass 𝕜 G] {p : ℝ} (hp : 0 < p) {f : X → G} {lam : ℝ} {μ : Measure X}
    (hf : MemMorrey f p lam μ) (c : 𝕜) :
    MemMorrey (c • f) p lam μ :=
  MeasureTheory.MemMorrey.const_smul hp hf c

/-- Negation preserves Morrey membership. -/
theorem MemMorrey.neg [NormedAddCommGroup G] {f : X → G} {p lam : ℝ} {μ : Measure X}
    (hf : MemMorrey f p lam μ) :
    MemMorrey (-f) p lam μ :=
  MeasureTheory.MemMorrey.neg hf

/-- Addition preserves Morrey membership for `1 ≤ p`. -/
theorem MemMorrey.add [NormedAddCommGroup G] {p : ℝ} (hp : 1 ≤ p) {f₁ f₂ : X → G} {lam : ℝ}
    {μ : Measure X} (hf₁ : MemMorrey f₁ p lam μ) (hf₂ : MemMorrey f₂ p lam μ) :
    MemMorrey (f₁ + f₂) p lam μ :=
  MeasureTheory.MemMorrey.add hp hf₁ hf₂

/-- Subtraction preserves Morrey membership for `1 ≤ p`. -/
theorem MemMorrey.sub [NormedAddCommGroup G] {p : ℝ} (hp : 1 ≤ p) {f₁ f₂ : X → G} {lam : ℝ}
    {μ : Measure X} (hf₁ : MemMorrey f₁ p lam μ) (hf₂ : MemMorrey f₂ p lam μ) :
    MemMorrey (f₁ - f₂) p lam μ :=
  MeasureTheory.MemMorrey.sub hp hf₁ hf₂

/-- Almost-everywhere equal functions have identical Morrey membership. -/
theorem MemMorrey.congr_ae [NormedAddCommGroup G] {f₁ f₂ : X → G} {p lam : ℝ} {μ : Measure X}
    (hf₁ : MemMorrey f₁ p lam μ) (h : f₁ =ᵐ[μ] f₂) :
    MemMorrey f₂ p lam μ :=
  MeasureTheory.MemMorrey.congr_ae hf₁ h

end Basic

/-! ### 2. Banach Completeness and Doubling Metric Measure Bounds -/

section CompletenessAndDoubling

variable {X F G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The extended Morrey norm of an element of `MeasureTheory.MorreySpace` agrees with its Banach
space extended norm `‖f‖ₑ`. -/
theorem eMorreyNorm_morreySpace_eq_enorm [NormedAddCommGroup G] {μ : Measure X} {p lam : ℝ}
    (f : MeasureTheory.MorreySpace G μ p lam) :
    eMorreyNorm f p lam μ = ‖f‖ₑ :=
  (MeasureTheory.MorreySpace.enorm_def f).symm

/-- Banach completeness of `MeasureTheory.MorreySpace G μ p lam` for any complete target `G`,
exponent `1 ≤ p`, and measure `μ` on a pseudometric space `X` (in particular, on doubling metric
measure spaces and on finite-dimensional real normed spaces / `EuclideanSpace ℝ (Fin d)`). -/
theorem morreySpace_completeSpace [NormedAddCommGroup G] [CompleteSpace G] (μ : Measure X)
    (p lam : ℝ) [Fact (1 ≤ p)] :
    CompleteSpace (MeasureTheory.MorreySpace G μ p lam) :=
  inferInstance

private lemma eMorreyNorm_sub_eq_ofReal_norm_sub [NormedAddCommGroup G] {μ : Measure X}
    {p lam : ℝ} [Fact (1 ≤ p)] {f g : X → G} {u v : MeasureTheory.MorreySpace G μ p lam}
    (hu : (u : X → G) =ᵐ[μ] f) (hv : (v : X → G) =ᵐ[μ] g) :
    eMorreyNorm (f - g) p lam μ = ENNReal.ofReal ‖u - v‖ := by
  rw [MeasureTheory.MorreySpace.norm_def,
    ENNReal.ofReal_toReal (MeasureTheory.MorreySpace.eMorreySeminorm_ne_top _), ← eMorreyNorm_def]
  refine eMorreyNorm_congr_ae ?_
  filter_upwards [MeasureTheory.MorreySpace.coeFn_sub u v, hu, hv] with x hx hux hvx
  simp only [Pi.sub_apply] at hx ⊢
  rw [hx, hux, hvx]

/-- **Sequential Banach completeness in `eMorreyNorm`**: every sequence `(f_n)` in
`M^{p, λ}(X, G; μ)` (`1 ≤ p`, `G` complete) that is Cauchy with respect to `eMorreyNorm` converges
in `eMorreyNorm` to a limit `g ∈ M^{p, λ}(X, G; μ)`. -/
theorem exists_memMorrey_tendsto_of_cauchySeq [NormedAddCommGroup G] [CompleteSpace G]
    {μ : Measure X} {p lam : ℝ} (hp : 1 ≤ p) {f : ℕ → X → G}
    (hf : ∀ n, MemMorrey (f n) p lam μ)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      eMorreyNorm (f m - f n) p lam μ < ε) :
    ∃ g : X → G, MemMorrey g p lam μ ∧
      Tendsto (fun n ↦ eMorreyNorm (f n - g) p lam μ) atTop (𝓝 0) := by
  -- Step 1: Project `(f n)` into the quotient Banach space `MeasureTheory.MorreySpace`.
  have : Fact (1 ≤ p) := ⟨hp⟩
  let u : ℕ → MeasureTheory.MorreySpace G μ p lam := fun n ↦
    MeasureTheory.MemMorrey.toMorreySpace (hf n)
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε,
      ← eMorreyNorm_sub_eq_ofReal_norm_sub (MeasureTheory.MemMorrey.coeFn_toMorreySpace (hf m))
        (MeasureTheory.MemMorrey.coeFn_toMorreySpace (hf n))]
    exact hN m hm n hn
  -- Step 2: Obtain the limit `L` in `MorreySpace` and lift a representative back to `X → G`.
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  refine ⟨(L : X → G), MeasureTheory.MorreySpace.memMorrey L, ?_⟩
  have hdiff_enorm (n : ℕ) : eMorreyNorm (f n - (L : X → G)) p lam μ = ENNReal.ofReal ‖u n - L‖ :=
    eMorreyNorm_sub_eq_ofReal_norm_sub (MeasureTheory.MemMorrey.coeFn_toMorreySpace (hf n))
      EventuallyEq.rfl
  simp_rw [hdiff_enorm]
  have hnorm0 : Tendsto (fun n ↦ ‖u n - L‖) atTop (𝓝 0) := by
    simpa [sub_self] using (hL.sub (tendsto_const_nhds (x := L))).norm
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hnorm0

/-- **Doubling-measure dyadic ball-integral Morrey bound**: if `μ` is globally doubling with
constant `C`, then for every `1 ≤ p`, `x ∈ X`, `r > 0`, `k ∈ ℕ`, and `f` with `‖f ·‖ₑ`
`μ`-a.e. measurable,
`∫_{B̄(x, 2^k r)} ‖f‖ₑ dμ ≤ (C^k μ(B̄(x, r)))^{1 - 1/p} (2^k r)^{λ/p} ‖f‖_{M^{p, λ}(μ)}`. -/
theorem setLIntegral_closedBall_two_pow_mul_le_of_isDoublingMeasureWith [ENorm F]
    {C : ℝ≥0} {μ : Measure X} (hμ : IsDoublingMeasureWith C μ) {p : ℝ} (hp : 1 ≤ p)
    (lam : ℝ) {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : X) {r : ℝ} (hr : 0 < r)
    (k : ℕ) :
    ∫⁻ y in Metric.closedBall x ((2 : ℝ) ^ k * r), ‖f y‖ₑ ∂μ ≤
      ((C : ℝ≥0∞) ^ k * μ (Metric.closedBall x r)) ^ (1 - 1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ k * r) ^ (lam / p)) * eMorreyNorm f p lam μ := by
  -- Step 1: Bound the `L^p` norm on `closedBall x (2^k * r)` via `eMorreyNorm`.
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set R : ℝ := (2 : ℝ) ^ k * r
  have hR : 0 < R := mul_pos (pow_pos two_pos k) hr
  have hball_pow :
      (∫⁻ y in Metric.closedBall x R, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (R ^ (lam / p)) * eMorreyNorm f p lam μ := by
    have hmul : ENNReal.ofReal (R ^ (lam / p)) * ENNReal.ofReal (R ^ (-lam)) ^ (1 / p) = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR (-lam)), ← Real.rpow_mul hR.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR]
      have hexp : lam / p + -lam * (1 / p) = 0 := by ring
      rw [hexp, Real.rpow_zero, ENNReal.ofReal_one]
    calc (∫⁻ y in Metric.closedBall x R, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p)
      _ = 1 * (∫⁻ y in Metric.closedBall x R, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := (one_mul _).symm
      _ = ENNReal.ofReal (R ^ (lam / p)) *
            (ENNReal.ofReal (R ^ (-lam)) *
              ∫⁻ y in Metric.closedBall x R, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← mul_assoc, hmul]
      _ ≤ ENNReal.ofReal (R ^ (lam / p)) * eMorreyNorm f p lam μ :=
          mul_le_mul_right (le_eMorreyNorm_closedBall hp0 x hR) _
  -- Step 2: Handle `p = 1` directly and apply Hölder + iterated doubling for `1 < p`.
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [div_one, sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one] at hball_pow ⊢
    exact hball_pow
  · have hsub_pos : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
    set q : ℝ := Real.conjExponent p
    have hconj : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hq_inv : 1 / q = 1 - 1 / p := by
      have hp_sub : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
      simp only [q, Real.conjExponent, one_div]
      field_simp
    have hholder :
        ∫⁻ y in Metric.closedBall x R, ‖f y‖ₑ ∂μ ≤
          (∫⁻ y in Metric.closedBall x R, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) *
            (μ (Metric.closedBall x R)) ^ (1 - 1 / p) := by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (Metric.closedBall x R)) hconj
        hf.restrict (aemeasurable_const (b := (1 : ℝ≥0∞)))
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
        Measure.restrict_apply_univ, hq_inv] using h1
    have hdoub :
        (μ (Metric.closedBall x R)) ^ (1 - 1 / p) ≤
          ((C : ℝ≥0∞) ^ k * μ (Metric.closedBall x r)) ^ (1 - 1 / p) :=
      ENNReal.rpow_le_rpow (hμ.measure_closedBall_two_pow_mul_le k x hr) hsub_pos.le
    calc ∫⁻ y in Metric.closedBall x R, ‖f y‖ₑ ∂μ
      _ ≤ (μ (Metric.closedBall x R)) ^ (1 - 1 / p) *
            (∫⁻ y in Metric.closedBall x R, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := by
          rw [mul_comm]; exact hholder
      _ ≤ ((C : ℝ≥0∞) ^ k * μ (Metric.closedBall x r)) ^ (1 - 1 / p) *
            (ENNReal.ofReal (R ^ (lam / p)) * eMorreyNorm f p lam μ) :=
          mul_le_mul' hdoub hball_pow
      _ = ((C : ℝ≥0∞) ^ k * μ (Metric.closedBall x r)) ^ (1 - 1 / p) *
            ENNReal.ofReal (R ^ (lam / p)) * eMorreyNorm f p lam μ :=
          (mul_assoc _ _ _).symm

end CompletenessAndDoubling

/-! ### 3. Endpoint Identifications (`λ = 0`, `λ = d`, `λ > d`) -/

section Endpoints

variable {X F G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Endpoint `λ = 0` (norm identity)**: on a nonempty pseudometric measure space, for `0 < p`
and `μ`-a.e. strongly measurable `f`, `eMorreyNorm f p 0 μ = eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem eMorreyNorm_zero_growth_eq_eLpNorm [Nonempty X] [TopologicalSpace F] [ContinuousENorm F]
    {p : ℝ} (hp : 0 < p) {f : X → F} {μ : Measure X} (hf : AEStronglyMeasurable f μ) :
    eMorreyNorm f p 0 μ = eLpNorm f (ENNReal.ofReal p) μ :=
  MeasureTheory.eMorreySeminorm_zero_growth_eq_eLpNorm μ hp hf

/-- **Endpoint `λ = 0` (space identification)**: on a nonempty pseudometric measure space, for
`0 < p`, `M^{p, 0}(X, G; μ)` coincides with `L^p(X, G; μ)`. -/
theorem memMorrey_zero_growth_iff_memLp [Nonempty X] [NormedAddCommGroup G] {p : ℝ} (hp : 0 < p)
    {f : X → G} {μ : Measure X} :
    MemMorrey f p 0 μ ↔ MemLp f (ENNReal.ofReal p) μ :=
  MeasureTheory.memMorrey_zero_growth_iff_memLp μ hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Endpoint `λ = finrank ℝ E` (norm identity)**: on a finite-dimensional real normed space `E`
with additive Haar measure `μ`, for `1 ≤ p` and `μ`-a.e. strongly measurable `f`,
`eMorreyNorm f p (finrank ℝ E) μ = μ(B̄(0, 1))^{1 / p} * eLpNorm f ∞ μ`. -/
theorem eMorreyNorm_finrank_eq_eLpNorm_top [TopologicalSpace F] [ContinuousENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    eMorreyNorm f p (Module.finrank ℝ E) μ =
      μ (Metric.closedBall (0 : E) 1) ^ (1 / p) * eLpNorm f ∞ μ :=
  MeasureTheory.eMorreySeminorm_finrank_eq_eLpNorm_top μ hp hf

/-- **Endpoint `λ = finrank ℝ E` (space identification)**: on a finite-dimensional real normed
space `E` with additive Haar measure `μ`, for `1 ≤ p`, `M^{p, d}(E, G; μ)` coincides with
`L^∞(E, G; μ)`. -/
theorem memMorrey_finrank_iff_memLp_top [NormedAddCommGroup G] (μ : Measure E)
    [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) {f : E → G} :
    MemMorrey f p (Module.finrank ℝ E) μ ↔ MemLp f ∞ μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hω0 : μ (Metric.closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have hω_top : μ (Metric.closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hc0 : μ (Metric.closedBall (0 : E) 1) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hω0) hω_top).ne'
  have hc_top : μ (Metric.closedBall (0 : E) 1) ^ (1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le) hω_top
  constructor
  · intro hf
    change eLpNorm f ∞ μ < ∞
    have hlt : μ (Metric.closedBall (0 : E) 1) ^ (1 / p) * eLpNorm f ∞ μ < ∞ := by
      rw [← eMorreyNorm_finrank_eq_eLpNorm_top μ hp hf.aestronglyMeasurable]
      exact hf.eMorreyNorm_lt_top
    by_contra htop
    have heq : eLpNorm f ∞ μ = ∞ := not_lt.mp htop |> le_antisymm le_top
    rw [heq, ENNReal.mul_top hc0] at hlt
    exact lt_irrefl ∞ hlt
  · intro hf
    refine memMorrey_iff.mpr ⟨hf.aestronglyMeasurable, ?_⟩
    rw [eMorreyNorm_finrank_eq_eLpNorm_top μ hp hf.aestronglyMeasurable]
    exact ENNReal.mul_lt_top hc_top.lt_top hf.eLpNorm_lt_top

/-- **Supercritical Morrey triviality (`finrank ℝ E < lam`)**: on a finite-dimensional real normed
space `E` with additive Haar measure `μ`, for `1 ≤ p` and `finrank ℝ E < lam`, every
`f ∈ M^{p, λ}(E, G; μ)` vanishes `μ`-almost everywhere. -/
theorem ae_eq_zero_of_memMorrey_of_finrank_lt [NormedAddCommGroup G] {μ : Measure E}
    [μ.IsAddHaarMeasure] {p lam : ℝ} (hp : 1 ≤ p) (hlam : (Module.finrank ℝ E : ℝ) < lam)
    {f : E → G} (hf : MemMorrey f p lam μ) :
    f =ᵐ[μ] 0 :=
  MeasureTheory.ae_eq_zero_of_memMorrey_of_finrank_lt hp hlam hf

end Endpoints

/-! ### 4. Hölder Nesting in `p` Preserving `(d - λ) / p` -/

section HolderNesting

variable {X F G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Hölder nesting for upper `d`-regular metric measure spaces**: if
`μ(B(x, r)) ≤ A * r^d` for all `x ∈ X`, `r > 0`, and `0 < p₁ ≤ p₂` satisfy the scaling invariance
`(d - lam₁) / p₁ = (d - lam₂) / p₂`, then
`eMorreyNorm f p₁ lam₁ μ ≤ A ^ (1 / p₁ - 1 / p₂) * eMorreyNorm f p₂ lam₂ μ`. -/
theorem eMorreyNorm_le_of_holder_scaling_of_measure_ball_le [ENorm F] {μ : Measure X} {d : ℝ}
    {A : ℝ≥0∞} (hμ : ∀ (x : X) (r : ℝ), 0 < r → μ (Metric.ball x r) ≤ A * ENNReal.ofReal (r ^ d))
    {p₁ p₂ lam₁ lam₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hscale : (d - lam₁) / p₁ = (d - lam₂) / p₂) {f : X → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    eMorreyNorm f p₁ lam₁ μ ≤ A ^ (1 / p₁ - 1 / p₂) * eMorreyNorm f p₂ lam₂ μ := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hp₁₂
  rcases eq_or_lt_of_le hp₁₂ with rfl | hlt
  · have hlam : lam₁ = lam₂ := by
      have hsub : d - lam₁ = d - lam₂ := (div_left_inj₀ hp₁.ne').mp hscale
      linarith
    rw [hlam, sub_self, ENNReal.rpow_zero, one_mul]
  · -- Step 1: Set up the Hölder conjugate pair `(p₂ / p₁, p₂ / (p₂ - p₁))` and exponent balance.
    set q : ℝ := p₂ / p₁
    set q' : ℝ := p₂ / (p₂ - p₁)
    have hdiff_pos : 0 < p₂ - p₁ := sub_pos.mpr hlt
    have hconj : q.HolderConjugate q' := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hp₁).mpr hlt, ?_⟩
      dsimp only [q, q']
      field_simp
      ring
    have hexp_inv : 1 / p₁ - 1 / p₂ = 1 / q' * (1 / p₁) := by
      dsimp only [q']
      field_simp
    have hexp_inv_pos : 0 < 1 / p₁ - 1 / p₂ := by
      rw [hexp_inv]
      exact mul_pos (one_div_pos.mpr (div_pos hp₂ hdiff_pos)) (one_div_pos.mpr hp₁)
    have hr_exp : -lam₁ / p₁ + d * (1 / p₁ - 1 / p₂) = -lam₂ / p₂ := by
      have h1 : (d - lam₁) / p₁ - d / p₂ = (d - lam₂) / p₂ - d / p₂ := by rw [hscale]
      linarith [show -lam₁ / p₁ + d * (1 / p₁ - 1 / p₂) = (d - lam₁) / p₁ - d / p₂ by ring,
        show (d - lam₂) / p₂ - d / p₂ = -lam₂ / p₂ by ring]
    -- Step 2: Apply Hölder's inequality on each open ball `B(x, r)` and bound `μ(B(x, r))`.
    refine (eMorreyNorm_le_iff_ball hp₁).mpr fun x r hr ↦ ?_
    have hholder :
        ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p₁ ∂μ ≤
          (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p₂ ∂μ) ^ (1 / q) *
            (μ (Metric.ball x r)) ^ (1 / q') := by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (Metric.ball x r)) hconj
        (hf.restrict.pow_const p₁) (aemeasurable_const (b := (1 : ℝ≥0∞)))
      have hpq_mul : p₁ * q = p₂ := mul_div_cancel₀ p₂ hp₁.ne'
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
        Measure.restrict_apply_univ, ← ENNReal.rpow_mul, hpq_mul] using h1
    have hrpow_holder :
        (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p₁ ∂μ) ^ (1 / p₁) ≤
          (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p₂ ∂μ) ^ (1 / p₂) *
            (μ (Metric.ball x r)) ^ (1 / p₁ - 1 / p₂) := by
      have h2 := ENNReal.rpow_le_rpow hholder (one_div_nonneg.mpr hp₁.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₁.le),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← hexp_inv] at h2
      have hq_simp : 1 / q * (1 / p₁) = 1 / p₂ := by
        dsimp only [q]
        field_simp
      rwa [hq_simp] at h2
    have hball_rpow :
        (μ (Metric.ball x r)) ^ (1 / p₁ - 1 / p₂) ≤
          A ^ (1 / p₁ - 1 / p₂) * ENNReal.ofReal (r ^ (d * (1 / p₁ - 1 / p₂))) := by
      refine (ENNReal.rpow_le_rpow (hμ x r hr) hexp_inv_pos.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hexp_inv_pos.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr d), ← Real.rpow_mul hr.le]
    -- Step 3: Recombine the radial weights using `(d - lam₁) / p₁ = (d - lam₂) / p₂`.
    have hofReal1 :
        ENNReal.ofReal (r ^ (-lam₁)) ^ (1 / p₁) = ENNReal.ofReal (r ^ (-lam₁ / p₁)) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr (-lam₁)), ← Real.rpow_mul hr.le,
        mul_one_div]
    have hofReal2 :
        ENNReal.ofReal (r ^ (-lam₂)) ^ (1 / p₂) = ENNReal.ofReal (r ^ (-lam₂ / p₂)) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr (-lam₂)), ← Real.rpow_mul hr.le,
        mul_one_div]
    have hr_prod :
        ENNReal.ofReal (r ^ (-lam₁ / p₁)) * ENNReal.ofReal (r ^ (d * (1 / p₁ - 1 / p₂))) =
          ENNReal.ofReal (r ^ (-lam₂ / p₂)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, hr_exp]
    calc (ENNReal.ofReal (r ^ (-lam₁)) * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p₁ ∂μ) ^ (1 / p₁)
      _ = ENNReal.ofReal (r ^ (-lam₁ / p₁)) *
            (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p₁ ∂μ) ^ (1 / p₁) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₁.le), hofReal1]
      _ ≤ ENNReal.ofReal (r ^ (-lam₁ / p₁)) *
            ((∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p₂ ∂μ) ^ (1 / p₂) *
              (A ^ (1 / p₁ - 1 / p₂) * ENNReal.ofReal (r ^ (d * (1 / p₁ - 1 / p₂))))) := by
          refine mul_le_mul_right (hrpow_holder.trans ?_) _
          exact mul_le_mul_right hball_rpow _
      _ = A ^ (1 / p₁ - 1 / p₂) *
            ((ENNReal.ofReal (r ^ (-lam₁ / p₁)) *
                ENNReal.ofReal (r ^ (d * (1 / p₁ - 1 / p₂)))) *
              (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p₂ ∂μ) ^ (1 / p₂)) := by ring
      _ = A ^ (1 / p₁ - 1 / p₂) *
            (ENNReal.ofReal (r ^ (-lam₂)) *
              ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ^ p₂ ∂μ) ^ (1 / p₂) := by
          rw [hr_prod, ← hofReal2, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₂.le)]
      _ ≤ A ^ (1 / p₁ - 1 / p₂) * eMorreyNorm f p₂ lam₂ μ :=
          mul_le_mul_right (le_eMorreyNorm_ball hp₂ x hr) _

/-- Membership Hölder nesting on upper `d`-regular metric measure spaces with finite constant
`A ≠ ∞`. -/
theorem MemMorrey.of_holder_scaling_of_measure_ball_le [NormedAddCommGroup G] {μ : Measure X}
    {d : ℝ} {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hμ : ∀ (x : X) (r : ℝ), 0 < r → μ (Metric.ball x r) ≤ A * ENNReal.ofReal (r ^ d))
    {p₁ p₂ lam₁ lam₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hscale : (d - lam₁) / p₁ = (d - lam₂) / p₂) {f : X → G} (hf : MemMorrey f p₂ lam₂ μ) :
    MemMorrey f p₁ lam₁ μ := by
  have hsub_nn : 0 ≤ 1 / p₁ - 1 / p₂ :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp₁ hp₁₂)
  refine memMorrey_iff.mpr ⟨hf.aestronglyMeasurable, ?_⟩
  refine (eMorreyNorm_le_of_holder_scaling_of_measure_ball_le hμ hp₁ hp₁₂ hscale
    hf.aestronglyMeasurable.eNorm).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hsub_nn hA).lt_top hf.eMorreyNorm_lt_top

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Hölder nesting on finite-dimensional real normed spaces**: for an additive Haar measure `μ`
on `E`, `0 < p₁ ≤ p₂`, and `((finrank ℝ E) - lam₁) / p₁ = ((finrank ℝ E) - lam₂) / p₂`,
`eMorreyNorm f p₁ lam₁ μ ≤ μ(B(0, 1))^{1 / p₁ - 1 / p₂} * eMorreyNorm f p₂ lam₂ μ`. -/
theorem eMorreyNorm_le_of_holder_scaling [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p₁ p₂ lam₁ lam₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hscale : ((Module.finrank ℝ E : ℝ) - lam₁) / p₁ = ((Module.finrank ℝ E : ℝ) - lam₂) / p₂)
    {f : E → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    eMorreyNorm f p₁ lam₁ μ ≤
      μ (Metric.ball (0 : E) 1) ^ (1 / p₁ - 1 / p₂) * eMorreyNorm f p₂ lam₂ μ := by
  refine eMorreyNorm_le_of_holder_scaling_of_measure_ball_le (d := Module.finrank ℝ E)
    (A := μ (Metric.ball (0 : E) 1)) ?_ hp₁ hp₁₂ hscale hf
  intro x r hr
  rw [μ.addHaar_ball_of_pos x hr, mul_comm, Real.rpow_natCast]

/-- **Morrey space nesting `M^{p₂, λ₂} ↪ M^{p₁, λ₁}`** on finite-dimensional real normed spaces
whenever `0 < p₁ ≤ p₂` and `(d - λ₁) / p₁ = (d - λ₂) / p₂`. -/
theorem MemMorrey.of_holder_scaling [NormedAddCommGroup G] {μ : Measure E} [μ.IsAddHaarMeasure]
    {p₁ p₂ lam₁ lam₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hscale : ((Module.finrank ℝ E : ℝ) - lam₁) / p₁ = ((Module.finrank ℝ E : ℝ) - lam₂) / p₂)
    {f : E → G} (hf : MemMorrey f p₂ lam₂ μ) :
    MemMorrey f p₁ lam₁ μ :=
  hf.of_holder_scaling_of_measure_ball_le (d := Module.finrank ℝ E)
    (A := μ (Metric.ball (0 : E) 1)) measure_ball_lt_top.ne
    (fun x r hr ↦ by rw [μ.addHaar_ball_of_pos x hr, mul_comm, Real.rpow_natCast])
    hp₁ hp₁₂ hscale

end HolderNesting

/-! ### 5. Chiarenza–Frasca Maximal Bounds and Adams Potential Bounds -/

section OperatorBounds

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Chiarenza–Frasca boundedness of the Hardy–Littlewood maximal operator on Morrey spaces**:
for a nontrivial finite-dimensional real normed space `E` with additive Haar measure `μ`, `1 < p`,
and `lam < finrank ℝ E`, there exists `0 < C` such that
`eMorreyNorm (TauCeti.maximalFunction μ f) p lam μ ≤ C * eMorreyNorm f p lam μ`. -/
theorem exists_eMorreyNorm_maximalFunction_le [Nontrivial E] [ENorm F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {p lam : ℝ} (hp : 1 < p) (hlam : lam < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eMorreyNorm (TauCeti.maximalFunction μ f) p lam μ ≤
        (C : ℝ≥0∞) * eMorreyNorm f p lam μ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    MeasureTheory.exists_eMorreySeminorm_maximalFunction_le (F := F) μ hp hlam
  exact ⟨C, hC_pos, fun {f} hf ↦ (hC hf).1.trans (hC hf).2⟩

/-- Preservation of Morrey membership under the real-valued centered Hardy–Littlewood maximal
operator for `1 < p` and `lam < finrank ℝ E`. -/
theorem MemMorrey.maximalFunction [Nontrivial E] [NormedAddCommGroup G] {μ : Measure E}
    [μ.IsAddHaarMeasure] {p lam : ℝ} (hp : 1 < p) (hlam : lam < Module.finrank ℝ E)
    {f : E → G} (hf : MemMorrey f p lam μ) :
    MemMorrey (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) p lam μ :=
  MeasureTheory.MemMorrey.maximalFunction hp hlam hf

/-- **Chiarenza–Frasca maximal theorem on Euclidean space `ℝ^d`**: for `0 < d`, `1 < p`, and
`lam < d`, the centered Hardy–Littlewood maximal operator is bounded on
`M^{p, λ}(EuclideanSpace ℝ (Fin d))`. -/
theorem exists_eMorreyNorm_maximalFunction_le_euclidean [ENorm F] {d : ℕ} (hd : 0 < d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsAddHaarMeasure] {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < d) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin d) → F},
      AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eMorreyNorm (TauCeti.maximalFunction μ f) p lam μ ≤
        (C : ℝ≥0∞) * eMorreyNorm f p lam μ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by simpa [finrank_euclideanSpace_fin] using hd)
  exact exists_eMorreyNorm_maximalFunction_le μ hp
    (by simpa [finrank_euclideanSpace_fin] using hlam)

/-- **Adams boundedness of the Riesz potential on Morrey spaces**: for `0 < α`, `1 < p`,
`0 ≤ lam < finrank ℝ E`, `α * p < finrank ℝ E - lam`, and
`q⁻¹ = p⁻¹ - α / (finrank ℝ E - lam)`, there exists `0 < K` such that
`eMorreyNorm (TauCeti.rieszPotential μ α f) q lam μ ≤ K * eMorreyNorm f p lam μ`. -/
theorem exists_eMorreyNorm_rieszPotential_le [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {α p q lam : ℝ} (hα : 0 < α) (hp : 1 < p) (hlam₀ : 0 ≤ lam)
    (hlam : lam < Module.finrank ℝ E) (hαp : α * p < Module.finrank ℝ E - lam)
    (hpq : q⁻¹ = p⁻¹ - α / (Module.finrank ℝ E - lam)) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eMorreyNorm (TauCeti.rieszPotential μ α f) q lam μ ≤
        (K : ℝ≥0∞) * eMorreyNorm f p lam μ :=
  MeasureTheory.exists_eMorreySeminorm_rieszPotential_le μ hα hp hlam₀ hlam hαp hpq

/-- **Adams boundedness of the centered fractional maximal operator on Morrey spaces**: under
Adams's scaling hypotheses, there exists `0 < K` such that
`eMorreyNorm (fractionalMaximalFunction μ α f) q lam μ ≤ K * eMorreyNorm f p lam μ`. -/
theorem exists_eMorreyNorm_fractionalMaximalFunction_le [ENorm F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {α p q lam : ℝ} (hα : 0 < α) (hp : 1 < p) (hlam₀ : 0 ≤ lam)
    (hlam : lam < Module.finrank ℝ E) (hαp : α * p < Module.finrank ℝ E - lam)
    (hpq : q⁻¹ = p⁻¹ - α / (Module.finrank ℝ E - lam)) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eMorreyNorm (MeasureTheory.fractionalMaximalFunction μ α f) q lam μ ≤
        (K : ℝ≥0∞) * eMorreyNorm f p lam μ := by
  obtain ⟨K, hK_pos, hK⟩ :=
    MeasureTheory.exists_eMorreySeminorm_fractionalMaximalFunction_le (F := F) μ hα hp hlam₀
      hlam hαp hpq
  exact ⟨K, hK_pos, fun {f} hf ↦ (hK hf).1.trans (hK hf).2⟩

/-- Preservation of Morrey membership under the real-valued Riesz potential under Adams's scaling
hypotheses. -/
theorem MemMorrey.rieszPotential [NormedAddCommGroup G] {μ : Measure E} [μ.IsAddHaarMeasure]
    {α p q lam : ℝ} (hα : 0 < α) (hp : 1 < p) (hlam₀ : 0 ≤ lam)
    (hlam : lam < Module.finrank ℝ E) (hαp : α * p < Module.finrank ℝ E - lam)
    (hpq : q⁻¹ = p⁻¹ - α / (Module.finrank ℝ E - lam)) {f : E → G} (hf : MemMorrey f p lam μ) :
    MemMorrey (fun x ↦ (TauCeti.rieszPotential μ α f x).toReal) q lam μ :=
  MeasureTheory.MemMorrey.rieszPotential hα hp hlam₀ hlam hαp hpq hf

/-- Preservation of Morrey membership under the real-valued centered fractional maximal operator
under Adams's scaling hypotheses. -/
theorem MemMorrey.fractionalMaximalFunction [NormedAddCommGroup G] {μ : Measure E}
    [μ.IsAddHaarMeasure] {α p q lam : ℝ} (hα : 0 < α) (hp : 1 < p) (hlam₀ : 0 ≤ lam)
    (hlam : lam < Module.finrank ℝ E) (hαp : α * p < Module.finrank ℝ E - lam)
    (hpq : q⁻¹ = p⁻¹ - α / (Module.finrank ℝ E - lam)) {f : E → G} (hf : MemMorrey f p lam μ) :
    MemMorrey (fun x ↦ (MeasureTheory.fractionalMaximalFunction μ α f x).toReal) q lam μ :=
  MeasureTheory.MemMorrey.fractionalMaximalFunction hα hp hlam₀ hlam hαp hpq hf

end OperatorBounds

/-! ### 6. Examples -/

section Examples

/-- **Power-law membership and Hölder nesting on `ℝ`**: the function `x ↦ |x| ^ (-1 / 4)`
lies in `M^{2, 1 / 2}(ℝ) \ L^2(ℝ)` with strictly positive extended Morrey norm, and Hölder
nesting embeds it into `M^{1, 3 / 4}(ℝ)` (preserving `(1 - 1 / 2) / 2 = 1 / 4 = (1 - 3 / 4) / 1`)
with `eMorreyNorm f 1 (3 / 4) volume ≤ 2 ^ (1 / 2) * eMorreyNorm f 2 (1 / 2) volume`. -/
theorem memMorrey_abs_rpow_neg_quarter_holder_nesting :
    let f : ℝ → ℝ := fun x ↦ |x| ^ (-(1 / 4 : ℝ))
    MemMorrey f 2 (1 / 2) volume ∧
      0 < eMorreyNorm f 2 (1 / 2) volume ∧
      ¬ MemLp f 2 volume ∧
      MemMorrey f 1 (3 / 4) volume ∧
      eMorreyNorm f 1 (3 / 4) volume ≤
        (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eMorreyNorm f 2 (1 / 2) volume := by
  intro f
  obtain ⟨hmem, hpos, hnotLp⟩ := MeasureTheory.memMorrey_abs_rpow_neg_quarter_and_not_memLp
  have hscale :
      ((Module.finrank ℝ ℝ : ℝ) - 3 / 4) / 1 = ((Module.finrank ℝ ℝ : ℝ) - 1 / 2) / 2 := by
    norm_num
  have hnest_mem : MemMorrey f 1 (3 / 4) volume :=
    MemMorrey.of_holder_scaling one_pos (by norm_num) hscale hmem
  have hnest_norm :
      eMorreyNorm f 1 (3 / 4) volume ≤
        (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eMorreyNorm f 2 (1 / 2) volume := by
    have h := eMorreyNorm_le_of_holder_scaling (volume : Measure ℝ) one_pos (by norm_num) hscale
      hmem.aestronglyMeasurable.eNorm
    have hvol : (volume : Measure ℝ) (Metric.ball (0 : ℝ) 1) = 2 := by
      rw [Real.volume_ball]
      norm_num
    have hexp : (1 : ℝ) / 1 - 1 / 2 = 1 / 2 := by norm_num
    rwa [hvol, hexp] at h
  exact ⟨hmem, hpos, hnotLp, hnest_mem, hnest_norm⟩

end Examples

end PaperLib.MeasureTheory.Morrey
