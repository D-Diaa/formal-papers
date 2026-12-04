module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Homogeneous Fractional Morrey--Slobodeckij Hölder Embedding

This module proves the homogeneous fractional Morrey--Slobodeckij Hölder embedding theorem
for Banach-space-valued maps on metric measure domains satisfying a uniform lower
`d`-dimensional measure density condition (Ahlfors lower regularity up to a positive scale `R₀`),
with an explicit scale-invariant constant depending only on the dimension `d`, smoothness `s`,
integrability exponent `q`, and lower density constant `c₀`.

## Main definitions and results

* `MeasureTheory.gagliardoDiffQuotientVec`: vector-valued fractional Gagliardo difference
  quotient `z ↦ ‖u z.1 - u z.2‖ / ‖z.1 - z.2‖ ^ ((d + s * q) / q)`.
* `MeasureTheory.gagliardoSeminormVec`: vector-valued Gagliardo--Slobodeckij seminorm
  `[u]_{W^{s,q}(S, μ; F)}` via `eLpNorm'` on `(μ.restrict S).prod (μ.restrict S)`.
* `MeasureTheory.HasLowerMeasureDensity`: uniform lower `d`-dimensional measure density
  `c₀ * r ^ d ≤ μ (Ω ∩ Metric.ball x r)` for all `x ∈ Ω` and `0 < r ≤ R₀`.
* `MeasureTheory.fractionalMorreyConst`: explicit positive constant depending only on
  `d`, `s`, `q`, `c₀`.
* `MeasureTheory.norm_sub_le_gagliardoSeminormVec_of_hasLowerMeasureDensity`:
  for `0 < s`, `1 ≤ q`, `d / q < s`, any continuous `u` on `Ω` with finite Gagliardo seminorm
  satisfies `‖u x - u y‖ ≤ C(d, s, q, c₀) * [u] * ‖x - y‖ ^ (s - d / q)` whenever `‖x - y‖ ≤ R₀`.
* `MeasureTheory.hasLowerMeasureDensity_Icc` and
  `MeasureTheory.norm_sub_le_gagliardoSeminormVec_Icc`: specialization to compact intervals
  `Set.Icc a b ⊆ ℝ`.
* `MeasureTheory.hasLowerMeasureDensity_ball` and
  `MeasureTheory.norm_sub_le_gagliardoSeminormVec_ball`: specialization to open Euclidean balls
  in `EuclideanSpace ℝ (Fin d)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Vector-Valued Gagliardo Difference Quotient and Seminorm -/

/-- Vector-valued fractional Gagliardo difference quotient of order `(s, q)` in ambient
dimension `d`, sending `(x, y)` to `‖u x - u y‖ / ‖x - y‖ ^ ((d + s * q) / q)`. -/
def gagliardoDiffQuotientVec {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (d : ℕ) (s q : ℝ) (u : E → F) (z : E × E) : ℝ :=
  ‖u z.1 - u z.2‖ / ‖z.1 - z.2‖ ^ (((d : ℝ) + s * q) / q)

/-- Unapplied definitional equation for `gagliardoDiffQuotientVec`. -/
theorem gagliardoDiffQuotientVec_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (d : ℕ) (s q : ℝ) (u : E → F) :
    gagliardoDiffQuotientVec d s q u =
      fun z ↦ ‖u z.1 - u z.2‖ / ‖z.1 - z.2‖ ^ (((d : ℝ) + s * q) / q) := by
  rfl

/-- Pointwise evaluation of `gagliardoDiffQuotientVec`. -/
@[simp]
theorem gagliardoDiffQuotientVec_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (d : ℕ) (s q : ℝ) (u : E → F) (z : E × E) :
    gagliardoDiffQuotientVec d s q u z =
      ‖u z.1 - u z.2‖ / ‖z.1 - z.2‖ ^ (((d : ℝ) + s * q) / q) := by
  rfl

/-- The vector-valued Gagliardo difference quotient is nonnegative everywhere. -/
theorem gagliardoDiffQuotientVec_nonneg {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (d : ℕ) (s q : ℝ) (u : E → F) (z : E × E) :
    0 ≤ gagliardoDiffQuotientVec d s q u z :=
  div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The Gagliardo difference quotient of a constant map vanishes identically. -/
theorem gagliardoDiffQuotientVec_const {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (d : ℕ) (s q : ℝ) (c : F) (z : E × E) :
    gagliardoDiffQuotientVec d s q (fun _ ↦ c) z = 0 := by
  simp [gagliardoDiffQuotientVec_apply]

/-- Vector-valued Gagliardo--Slobodeckij seminorm of order `(s, q)` in dimension `d` on a set `S`
with respect to a measure `μ`. -/
def gagliardoSeminormVec {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] (d : ℕ) (s q : ℝ) (S : Set E) (μ : Measure E) (u : E → F) : ℝ≥0∞ :=
  eLpNorm' (gagliardoDiffQuotientVec d s q u) q ((μ.restrict S).prod (μ.restrict S))

/-- Unapplied definitional equation for `gagliardoSeminormVec`. -/
theorem gagliardoSeminormVec_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] (d : ℕ) (s q : ℝ) (S : Set E) (μ : Measure E) :
    gagliardoSeminormVec d s q S μ =
      fun u : E → F ↦
        eLpNorm' (gagliardoDiffQuotientVec d s q u) q ((μ.restrict S).prod (μ.restrict S)) := by
  rfl

/-- Pointwise evaluation of `gagliardoSeminormVec`. -/
@[simp]
theorem gagliardoSeminormVec_apply {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] (d : ℕ) (s q : ℝ) (S : Set E) (μ : Measure E) (u : E → F) :
    gagliardoSeminormVec d s q S μ u =
      eLpNorm' (gagliardoDiffQuotientVec d s q u) q ((μ.restrict S).prod (μ.restrict S)) := by
  rfl

/-- The `q`-th power of `gagliardoSeminormVec` equals the product Lebesgue integral of the
`q`-th power of the Gagliardo difference quotient. -/
theorem lintegral_gagliardoSeminormVec_rpow {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasurableSpace E] (d : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q)
    (S : Set E) (μ : Measure E) (u : E → F) :
    (gagliardoSeminormVec d s q S μ u) ^ q =
      ∫⁻ z, ENNReal.ofReal (‖u z.1 - u z.2‖ ^ q / ‖z.1 - z.2‖ ^ ((d : ℝ) + s * q))
        ∂((μ.restrict S).prod (μ.restrict S)) := by
  rw [gagliardoSeminormVec_apply, eLpNorm', ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one]
  refine lintegral_congr fun z ↦ ?_
  rw [Real.eNorm_eq_ofReal (gagliardoDiffQuotientVec_nonneg d s q u z),
    ENNReal.ofReal_rpow_of_nonneg (gagliardoDiffQuotientVec_nonneg d s q u z) hq.le]
  congr 1
  rw [gagliardoDiffQuotientVec_apply,
    Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hq.ne']

/-- The Gagliardo seminorm of a constant map vanishes for every positive exponent `q`. -/
theorem gagliardoSeminormVec_const {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] (d : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q) (S : Set E) (μ : Measure E)
    (c : F) :
    gagliardoSeminormVec d s q S μ (fun _ ↦ c) = 0 := by
  have hpow : (gagliardoSeminormVec d s q S μ (fun _ ↦ c)) ^ q = 0 := by
    rw [lintegral_gagliardoSeminormVec_rpow d s hq S μ (fun _ ↦ c)]
    simp [Real.zero_rpow hq.ne']
  rcases ENNReal.rpow_eq_zero_iff.mp hpow with ⟨h0, -⟩ | ⟨-, hneg⟩
  · exact h0
  · exact absurd hneg (not_lt_of_ge hq.le)

/-- The Gagliardo seminorm of the zero map vanishes for every positive exponent `q`. -/
theorem gagliardoSeminormVec_zero {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] (d : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q) (S : Set E) (μ : Measure E) :
    gagliardoSeminormVec d s q S μ (0 : E → F) = 0 :=
  gagliardoSeminormVec_const d s hq S μ (0 : F)

/-- Negating a map preserves its Gagliardo seminorm. -/
theorem gagliardoSeminormVec_neg {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] (d : ℕ) (s q : ℝ) (S : Set E) (μ : Measure E) (u : E → F) :
    gagliardoSeminormVec d s q S μ (-u) = gagliardoSeminormVec d s q S μ u := by
  simp only [gagliardoSeminormVec_apply, eLpNorm']
  congr 1
  refine lintegral_congr fun z ↦ ?_
  have hnorm : ‖(-u) z.1 - (-u) z.2‖ = ‖u z.1 - u z.2‖ := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  rw [gagliardoDiffQuotientVec_apply, gagliardoDiffQuotientVec_apply, hnorm]

/-- Integrability of the `q`-th power Gagliardo integrand on `(μ.restrict S).prod (μ.restrict S)`
implies finiteness of `gagliardoSeminormVec`. -/
theorem gagliardoSeminormVec_lt_top_of_integrable {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasurableSpace E] {d : ℕ} {s q : ℝ} (hq : 0 < q)
    {S : Set E} {μ : Measure E} {u : E → F}
    (hInt : Integrable
      (fun z : E × E ↦ ‖u z.1 - u z.2‖ ^ q / ‖z.1 - z.2‖ ^ ((d : ℝ) + s * q))
      ((μ.restrict S).prod (μ.restrict S))) :
    gagliardoSeminormVec d s q S μ u < ⊤ := by
  have hpow : (gagliardoSeminormVec d s q S μ u) ^ q < ⊤ := by
    rw [lintegral_gagliardoSeminormVec_rpow d s hq S μ u]
    have hnonneg : ∀ z : E × E,
        0 ≤ ‖u z.1 - u z.2‖ ^ q / ‖z.1 - z.2‖ ^ ((d : ℝ) + s * q) := fun z ↦
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hfin := hInt.2
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg)] at hfin
    exact hfin
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hq] at hpow
  exact lt_irrefl ⊤ hpow

/-- Under product integrability of the `q`-th power Gagliardo integrand, the `q`-th power of the
real Gagliardo seminorm equals the iterated Bochner integral over `S × S`. -/
theorem gagliardoSeminormVec_toReal_rpow_eq_integral {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasurableSpace E] {d : ℕ} {s q : ℝ} (hq : 0 < q)
    {S : Set E} {μ : Measure E} [SFinite μ] {u : E → F}
    (hInt : Integrable
      (fun z : E × E ↦ ‖u z.1 - u z.2‖ ^ q / ‖z.1 - z.2‖ ^ ((d : ℝ) + s * q))
      ((μ.restrict S).prod (μ.restrict S))) :
    (gagliardoSeminormVec d s q S μ u).toReal ^ q =
      ∫ x in S, ∫ y in S, ‖u y - u x‖ ^ q / ‖y - x‖ ^ ((d : ℝ) + s * q) ∂μ ∂μ := by
  have hnonneg : ∀ z : E × E,
      0 ≤ ‖u z.1 - u z.2‖ ^ q / ‖z.1 - z.2‖ ^ ((d : ℝ) + s * q) := fun z ↦
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [ENNReal.toReal_rpow, lintegral_gagliardoSeminormVec_rpow d s hq S μ u,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
      hInt.aestronglyMeasurable,
    integral_prod _ hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_sub_rev (u x) (u y), norm_sub_rev x y]

/-! ### Lower Measure Density and Explicit Morrey Constant -/

/-- Uniform lower `d`-dimensional measure density (Ahlfors lower regularity) of `Ω` with respect
to `μ` up to scale `R₀` with density constant `c₀`. -/
def HasLowerMeasureDensity {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (Ω : Set E) (μ : Measure E) (d : ℕ) (c₀ R₀ : ℝ) : Prop :=
  0 < c₀ ∧ 0 < R₀ ∧
    ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ R₀ → ENNReal.ofReal (c₀ * r ^ d) ≤ μ (Ω ∩ Metric.ball x r)

/-- Characterization of `HasLowerMeasureDensity`. -/
theorem hasLowerMeasureDensity_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (Ω : Set E) (μ : Measure E) (d : ℕ) (c₀ R₀ : ℝ) :
    HasLowerMeasureDensity Ω μ d c₀ R₀ ↔
      0 < c₀ ∧ 0 < R₀ ∧
        ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ R₀ →
          ENNReal.ofReal (c₀ * r ^ d) ≤ μ (Ω ∩ Metric.ball x r) := by
  rfl

/-- Explicit scale-invariant constant in the homogeneous fractional Morrey--Slobodeckij
Hölder embedding, depending only on the dimension `d`, smoothness `s`, exponent `q`, and
lower density constant `c₀`. -/
def fractionalMorreyConst (d : ℕ) (s q c₀ : ℝ) : ℝ :=
  2 * ((c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) * (2 : ℝ) ^ ((d : ℝ) / q + s) /
      (1 - (2 : ℝ) ^ (-(s - (d : ℝ) / q)))) +
    (c₀ ^ 2) ^ (-(1 / q)) * (3 : ℝ) ^ ((d : ℝ) / q + s)

/-- Definitional equation for `fractionalMorreyConst`. -/
theorem fractionalMorreyConst_def (d : ℕ) (s q c₀ : ℝ) :
    fractionalMorreyConst d s q c₀ =
      2 * ((c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) * (2 : ℝ) ^ ((d : ℝ) / q + s) /
          (1 - (2 : ℝ) ^ (-(s - (d : ℝ) / q)))) +
        (c₀ ^ 2) ^ (-(1 / q)) * (3 : ℝ) ^ ((d : ℝ) / q + s) := by
  rfl

/-- Positivity of `fractionalMorreyConst` in the supercritical regime `d / q < s`. -/
theorem fractionalMorreyConst_pos {d : ℕ} {s q c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsq : (d : ℝ) / q < s) :
    0 < fractionalMorreyConst d s q c₀ := by
  rw [fractionalMorreyConst_def]
  have hα : 0 < s - (d : ℝ) / q := sub_pos.mpr hsq
  have hden : 0 < 1 - (2 : ℝ) ^ (-(s - (d : ℝ) / q)) := by
    have hlt : (2 : ℝ) ^ (-(s - (d : ℝ) / q)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hα)
    rw [Real.rpow_zero] at hlt
    linarith
  have h1 : 0 < (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) :=
    Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hc₀) (Real.rpow_pos_of_pos (by norm_num) _)) _
  have h2 : 0 < (2 : ℝ) ^ ((d : ℝ) / q + s) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : 0 < (c₀ ^ 2) ^ (-(1 / q)) := Real.rpow_pos_of_pos (sq_pos_of_pos hc₀) _
  have h4 : 0 < (3 : ℝ) ^ ((d : ℝ) / q + s) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-! ### Internal Helpers for the Campanato--Morrey Proof -/

/-- Pointwise bound of `‖u p.1 - u p.2‖ₑ ^ q` by `ρ ^ (d + s * q)` times the `q`-th power of the
Gagliardo difference quotient whenever `‖p.1 - p.2‖ ≤ ρ`. -/
private lemma enorm_sub_rpow_le_gagliardo {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {d : ℕ} {s q ρ : ℝ} (hs0 : 0 < s) (hq : 0 < q) (hρ : 0 < ρ)
    (u : E → F) {p : E × E} (hp : ‖p.1 - p.2‖ ≤ ρ) :
    ‖u p.1 - u p.2‖ₑ ^ q ≤
      ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
        ENNReal.ofReal (‖u p.1 - u p.2‖ ^ q / ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q)) := by
  have hexp : 0 < (d : ℝ) + s * q := by positivity
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _),
    ← eNorm_norm (u p.1 - u p.2), Real.eNorm_eq_ofReal (norm_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h0 : ‖p.1 - p.2‖ = 0
  · have heq : p.1 = p.2 := sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [heq, sub_self, norm_zero, Real.zero_rpow hq.ne', zero_div, mul_zero]
  · have hpos : 0 < ‖p.1 - p.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hpow_pos : 0 < ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q) := Real.rpow_pos_of_pos hpos _
    have hpow_le : ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q) ≤ ρ ^ ((d : ℝ) + s * q) :=
      Real.rpow_le_rpow hpos.le hp hexp.le
    rw [mul_div_assoc', le_div_iff₀ hpow_pos, mul_comm (ρ ^ _)]
    exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (norm_nonneg (u p.1 - u p.2)) q)

/-- `AEMeasurable` regularity of `p ↦ ‖u p.1 - u p.2‖ₑ` on `(μ.restrict A).prod (μ.restrict B)`
for a continuous map `u` on `Ω` containing measurable sets `A, B`. -/
private lemma aemeasurable_enorm_sub_prod {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    {Ω A B : Set E} {μ : Measure E} [SFinite μ] {u : E → F}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hAΩ : A ⊆ Ω) (hBΩ : B ⊆ Ω)
    (huc : ContinuousOn u Ω) :
    AEMeasurable (fun p : E × E ↦ ‖u p.1 - u p.2‖ₑ) ((μ.restrict A).prod (μ.restrict B)) := by
  have hcont : ContinuousOn (fun p : E × E ↦ ‖u p.1 - u p.2‖ₑ) (A ×ˢ B) := by
    have h1 : ContinuousOn (fun p : E × E ↦ u p.1) (A ×ˢ B) :=
      (huc.mono hAΩ).comp continuousOn_fst (fun p hp ↦ hp.1)
    have h2 : ContinuousOn (fun p : E × E ↦ u p.2) (A ×ˢ B) :=
      (huc.mono hBΩ).comp continuousOn_snd (fun p hp ↦ hp.2)
    exact (h1.sub h2).eNorm
  have hmeas : AEMeasurable (fun p : E × E ↦ ‖u p.1 - u p.2‖ₑ)
      ((μ.prod μ).restrict (A ×ˢ B)) :=
    hcont.aemeasurable (hAm.prod hBm)
  rwa [← Measure.prod_restrict] at hmeas

/-- Any continuous function on `Ω` with finite Gagliardo seminorm is locally integrable on every
set `A ⊆ Ω` of positive finite measure and bounded diameter. -/
private lemma integrableOn_of_gagliardo_ne_top {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    {Ω A : Set E} {μ : Measure E} [SFinite μ] {d : ℕ} {s q ρ : ℝ}
    (hAm : MeasurableSet A) (hAΩ : A ⊆ Ω) (hA0 : 0 < μ A) (hAfin : μ A < ⊤)
    (hAdiam : ∀ z ∈ A, ∀ z' ∈ A, ‖z - z'‖ ≤ ρ) (hρ : 0 < ρ)
    (hs0 : 0 < s) (hq1 : 1 ≤ q)
    {u : E → F} (huc : ContinuousOn u Ω)
    (hu_fin : gagliardoSeminormVec d s q Ω μ u ≠ ⊤) :
    IntegrableOn u A μ := by
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have haes : AEStronglyMeasurable u (μ.restrict A) :=
    (huc.mono hAΩ).aestronglyMeasurable hAm
  refine ⟨haes, ?_⟩
  have haef : AEMeasurable (fun p : E × E ↦ ‖u p.1 - u p.2‖ₑ ^ q)
      ((μ.restrict A).prod (μ.restrict A)) :=
    (aemeasurable_enorm_sub_prod hAm hAm hAΩ hAΩ huc).pow_const q
  have hle_prod : (μ.restrict A).prod (μ.restrict A) ≤ (μ.restrict Ω).prod (μ.restrict Ω) :=
    Measure.prod_mono (Measure.restrict_mono hAΩ le_rfl) (Measure.restrict_mono hAΩ le_rfl)
  have hdouble_lt :
      ∫⁻ z in A, (∫⁻ z' in A, ‖u z - u z'‖ₑ ^ q ∂μ) ∂μ < ⊤ := by
    rw [← lintegral_prod _ haef]
    have hae : ∀ᵐ p ∂((μ.restrict A).prod (μ.restrict A)),
        ‖u p.1 - u p.2‖ₑ ^ q ≤
          ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
            ENNReal.ofReal (‖u p.1 - u p.2‖ ^ q / ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q)) := by
      have hmem : ∀ᵐ p ∂((μ.restrict A).prod (μ.restrict A)), p ∈ A ×ˢ A := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (hAm.prod hAm)
      filter_upwards [hmem] with p hp
      exact enorm_sub_rpow_le_gagliardo hs0 hq hρ u (hAdiam p.1 hp.1 p.2 hp.2)
    calc
      ∫⁻ p, ‖u p.1 - u p.2‖ₑ ^ q ∂((μ.restrict A).prod (μ.restrict A))
        ≤ ∫⁻ p, ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
            ENNReal.ofReal (‖u p.1 - u p.2‖ ^ q / ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q))
              ∂((μ.restrict A).prod (μ.restrict A)) := lintegral_mono_ae hae
      _ = ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
            ∫⁻ p, ENNReal.ofReal (‖u p.1 - u p.2‖ ^ q / ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q))
              ∂((μ.restrict A).prod (μ.restrict A)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
            ∫⁻ p, ENNReal.ofReal (‖u p.1 - u p.2‖ ^ q / ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q))
              ∂((μ.restrict Ω).prod (μ.restrict Ω)) :=
            mul_le_mul_right (lintegral_mono' hle_prod le_rfl) _
      _ = ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) * (gagliardoSeminormVec d s q Ω μ u) ^ q := by
            rw [lintegral_gagliardoSeminormVec_rpow d s hq Ω μ u]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le hu_fin)
  have hex : ∃ z₀ ∈ A, ∫⁻ z' in A, ‖u z₀ - u z'‖ₑ ^ q ∂μ < ⊤ := by
    by_contra hall
    push Not at hall
    have hae_top : ∀ᵐ z ∂(μ.restrict A), ∫⁻ z' in A, ‖u z - u z'‖ₑ ^ q ∂μ = ⊤ := by
      filter_upwards [ae_restrict_mem hAm] with z hz
      exact top_le_iff.mp (hall z hz)
    have heq : ∫⁻ z in A, (∫⁻ z' in A, ‖u z - u z'‖ₑ ^ q ∂μ) ∂μ = ⊤ := by
      rw [lintegral_congr_ae hae_top, lintegral_const, Measure.restrict_apply_univ,
        ENNReal.top_mul hA0.ne']
    exact hdouble_lt.ne heq
  rcases hex with ⟨z₀, -, hz₀⟩
  have hpoint : ∀ z', ‖u z'‖ₑ ≤ ‖u z₀‖ₑ + (1 + ‖u z₀ - u z'‖ₑ ^ q) := fun z' ↦ by
    have htri : ‖u z'‖ₑ ≤ ‖u z₀‖ₑ + ‖u z₀ - u z'‖ₑ := by
      calc
        ‖u z'‖ₑ = ‖u z₀ + (u z' - u z₀)‖ₑ := by rw [add_sub_cancel]
        _ ≤ ‖u z₀‖ₑ + ‖u z' - u z₀‖ₑ := eNorm_add_le _ _
        _ = ‖u z₀‖ₑ + ‖u z₀ - u z'‖ₑ := by
          rw [← eNorm_norm (u z' - u z₀), norm_sub_rev, eNorm_norm]
    have hle1 : ‖u z₀ - u z'‖ₑ ≤ 1 + ‖u z₀ - u z'‖ₑ ^ q := by
      rcases le_total ‖u z₀ - u z'‖ₑ 1 with h1 | h1
      · exact h1.trans le_self_add
      · calc
          ‖u z₀ - u z'‖ₑ = ‖u z₀ - u z'‖ₑ ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
          _ ≤ ‖u z₀ - u z'‖ₑ ^ q := ENNReal.rpow_le_rpow_of_exponent_le h1 hq1
          _ ≤ 1 + ‖u z₀ - u z'‖ₑ ^ q := le_add_self
    exact htri.trans (add_le_add_right hle1 _)
  rw [HasFiniteIntegral]
  calc
    ∫⁻ z' in A, ‖u z'‖ₑ ∂μ
      ≤ ∫⁻ z' in A, (‖u z₀‖ₑ + (1 + ‖u z₀ - u z'‖ₑ ^ q)) ∂μ := lintegral_mono hpoint
    _ = (‖u z₀‖ₑ + 1) * μ A + ∫⁻ z' in A, ‖u z₀ - u z'‖ₑ ^ q ∂μ := by
          simp_rw [← add_assoc]
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨eNorm_lt_top, ENNReal.one_lt_top⟩) hAfin,
            hz₀⟩

/-- Hölder's inequality in `ℝ≥0∞` bounding `∫⁻ f ∂ν` by `(ν univ) ^ (1 - 1/q) * (∫⁻ f^q ∂ν)^(1/q)`
for `1 ≤ q`. -/
private lemma lintegral_le_measure_mul_lintegral_rpow {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {q : ℝ} (hq1 : 1 ≤ q) {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫⁻ x, f x ∂ν ≤ (ν Set.univ) ^ (1 - 1 / q) * (∫⁻ x, f x ^ q ∂ν) ^ (1 / q) := by
  rcases eq_or_lt_of_le hq1 with rfl | hqgt
  · simp
  · have hconj : q.HolderConjugate (q / (q - 1)) := by
      refine Real.holderConjugate_iff.mpr ⟨hqgt, ?_⟩
      have hq0 : q ≠ 0 := by linarith
      have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hqgt.ne'
      field_simp [hq0, hq1']
      ring
    have hexp : 1 / (q / (q - 1)) = 1 - 1 / q := by
      have hq0 : q ≠ 0 := by linarith
      field_simp [hq0]
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hf aemeasurable_const (g := fun _ ↦ 1)
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
    rw [hexp, mul_comm] at h
    exact h

/-- Comparison of set averages of `u` over two measurable subsets `A, B ⊆ Ω` with cross-diameter
at most `ρ`. -/
private lemma norm_average_sub_average_le {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω A B : Set E} {μ : Measure E} [SFinite μ] {d : ℕ} {s q ρ : ℝ}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hAΩ : A ⊆ Ω) (hBΩ : B ⊆ Ω)
    (hA0 : 0 < μ A) (hAfin : μ A < ⊤) (hB0 : 0 < μ B) (hBfin : μ B < ⊤)
    (hρ : 0 < ρ) (hAB : ∀ z ∈ A, ∀ z' ∈ B, ‖z - z'‖ ≤ ρ)
    (hs0 : 0 < s) (hq1 : 1 ≤ q)
    {u : E → F} (huc : ContinuousOn u Ω)
    (huA : IntegrableOn u A μ) (huB : IntegrableOn u B μ)
    (hu_fin : gagliardoSeminormVec d s q Ω μ u ≠ ⊤) :
    ‖(μ.real A)⁻¹ • (∫ z in A, u z ∂μ) - (μ.real B)⁻¹ • (∫ z' in B, u z' ∂μ)‖ ≤
      (μ.real A * μ.real B) ^ (-(1 / q)) * ρ ^ ((d : ℝ) / q + s) *
        (gagliardoSeminormVec d s q Ω μ u).toReal := by
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hAreal : 0 < μ.real A := ENNReal.toReal_pos hA0.ne' hAfin.ne
  have hBreal : 0 < μ.real B := ENNReal.toReal_pos hB0.ne' hBfin.ne
  have hABreal : 0 < μ.real A * μ.real B := mul_pos hAreal hBreal
  set ν := (μ.restrict A).prod (μ.restrict B)
  have : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin⟩
  have : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBfin⟩
  have hInt1 : Integrable (fun p : E × E ↦ u p.1) ν :=
    huA.comp_fst (μ := μ.restrict A) (ν := μ.restrict B)
  have hInt2 : Integrable (fun p : E × E ↦ u p.2) ν :=
    huB.comp_snd (μ := μ.restrict A) (ν := μ.restrict B)
  have hIntSub : Integrable (fun p : E × E ↦ u p.1 - u p.2) ν := hInt1.sub hInt2
  have hdiff_eq :
      (μ.real A)⁻¹ • (∫ z in A, u z ∂μ) - (μ.real B)⁻¹ • (∫ z' in B, u z' ∂μ) =
        (μ.real A * μ.real B)⁻¹ • ∫ p, (u p.1 - u p.2) ∂ν := by
    rw [integral_prod _ hIntSub]
    have hinner : ∀ z, ∫ z' in B, (u z - u z') ∂μ = μ.real B • u z - ∫ z' in B, u z' ∂μ := by
      intro z
      rw [integral_sub (integrable_const (u z)) huB, integral_const]
      simp [Measure.real]
    simp_rw [hinner]
    rw [integral_sub (show Integrable (fun x => μ.real B • u x) (μ.restrict A) from huA.smul _)
      (integrable_const _), integral_smul, integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ]
    rw [smul_sub, smul_smul, smul_smul]
    have h1 : (μ.real A * μ.real B)⁻¹ * μ.real B = (μ.real A)⁻¹ := by
      field_simp [hAreal.ne', hBreal.ne']
    have h2 : (μ.real A * μ.real B)⁻¹ * μ.real A = (μ.real B)⁻¹ := by
      field_simp [hAreal.ne', hBreal.ne']
    simp only [Measure.real] at h1 h2
    rw [h1, h2]
  have hnorm_le :
      ‖(μ.real A)⁻¹ • (∫ z in A, u z ∂μ) - (μ.real B)⁻¹ • (∫ z' in B, u z' ∂μ)‖ ≤
        (μ.real A * μ.real B)⁻¹ * (∫⁻ p, ‖u p.1 - u p.2‖ₑ ∂ν).toReal := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hABreal.le)]
    gcongr
    have h1 : ‖∫ p, (u p.1 - u p.2) ∂ν‖ ≤ ∫ p, ‖u p.1 - u p.2‖ ∂ν :=
      norm_integral_le_integral_norm _
    have h2 : ∫ p, ‖u p.1 - u p.2‖ ∂ν = (∫⁻ p, ‖u p.1 - u p.2‖ₑ ∂ν).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hIntSub.norm.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun p ↦ ?_
      rw [← eNorm_norm (u p.1 - u p.2), Real.eNorm_eq_ofReal (norm_nonneg _)]
    linarith
  have hhaem : AEMeasurable (fun p : E × E ↦ ‖u p.1 - u p.2‖ₑ) ν :=
    aemeasurable_enorm_sub_prod hAm hBm hAΩ hBΩ huc
  have hholder :
      ∫⁻ p, ‖u p.1 - u p.2‖ₑ ∂ν ≤
        (ν Set.univ) ^ (1 - 1 / q) * (∫⁻ p, ‖u p.1 - u p.2‖ₑ ^ q ∂ν) ^ (1 / q) :=
    lintegral_le_measure_mul_lintegral_rpow ν hq1 hhaem
  have hν_univ : ν Set.univ = μ A * μ B := by
    simp [ν, Measure.prod_apply_symm]
  have hle_prod : ν ≤ (μ.restrict Ω).prod (μ.restrict Ω) :=
    Measure.prod_mono (Measure.restrict_mono hAΩ le_rfl) (Measure.restrict_mono hBΩ le_rfl)
  have hLq_bound :
      (∫⁻ p, ‖u p.1 - u p.2‖ₑ ^ q ∂ν) ^ (1 / q) ≤
        ENNReal.ofReal (ρ ^ ((d : ℝ) / q + s)) * gagliardoSeminormVec d s q Ω μ u := by
    have hae : ∀ᵐ p ∂ν,
        ‖u p.1 - u p.2‖ₑ ^ q ≤
          ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
            ENNReal.ofReal (‖u p.1 - u p.2‖ ^ q / ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q)) := by
      have hmem : ∀ᵐ p ∂ν, p ∈ A ×ˢ B := by
        change ∀ᵐ p ∂((μ.restrict A).prod (μ.restrict B)), p ∈ A ×ˢ B
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (hAm.prod hBm)
      filter_upwards [hmem] with p hp
      exact enorm_sub_rpow_le_gagliardo hs0 hq hρ u (hAB p.1 hp.1 p.2 hp.2)
    have hinner :
        ∫⁻ p, ‖u p.1 - u p.2‖ₑ ^ q ∂ν ≤
          ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) * (gagliardoSeminormVec d s q Ω μ u) ^ q := by
      calc
        ∫⁻ p, ‖u p.1 - u p.2‖ₑ ^ q ∂ν
          ≤ ∫⁻ p, ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
              ENNReal.ofReal (‖u p.1 - u p.2‖ ^ q / ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q)) ∂ν :=
              lintegral_mono_ae hae
        _ = ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
              ∫⁻ p, ENNReal.ofReal (‖u p.1 - u p.2‖ ^ q / ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q)) ∂ν :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
              ∫⁻ p, ENNReal.ofReal (‖u p.1 - u p.2‖ ^ q / ‖p.1 - p.2‖ ^ ((d : ℝ) + s * q))
                ∂((μ.restrict Ω).prod (μ.restrict Ω)) :=
              mul_le_mul_right (lintegral_mono' hle_prod le_rfl) _
        _ = ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) * (gagliardoSeminormVec d s q Ω μ u) ^ q := by
              rw [lintegral_gagliardoSeminormVec_rpow d s hq Ω μ u]
    calc
      (∫⁻ p, ‖u p.1 - u p.2‖ₑ ^ q ∂ν) ^ (1 / q)
        ≤ (ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) *
            (gagliardoSeminormVec d s q Ω μ u) ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hinner (one_div_nonneg.mpr hq.le)
      _ = ENNReal.ofReal (ρ ^ ((d : ℝ) + s * q)) ^ (1 / q) *
            ((gagliardoSeminormVec d s q Ω μ u) ^ q) ^ (1 / q) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le)
      _ = ENNReal.ofReal (ρ ^ ((d : ℝ) / q + s)) * gagliardoSeminormVec d s q Ω μ u := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hρ.le _) (one_div_nonneg.mpr hq.le),
            ← Real.rpow_mul hρ.le]
          have hexp : ((d : ℝ) + s * q) * (1 / q) = (d : ℝ) / q + s := by
            field_simp [hq.ne']
          rw [hexp]
  have hlint_le :
      ∫⁻ p, ‖u p.1 - u p.2‖ₑ ∂ν ≤
        (μ A * μ B) ^ (1 - 1 / q) *
          (ENNReal.ofReal (ρ ^ ((d : ℝ) / q + s)) * gagliardoSeminormVec d s q Ω μ u) := by
    rw [hν_univ] at hholder
    exact hholder.trans (mul_le_mul_right hLq_bound _)
  have h1q : 0 ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one hq]
    exact hq1
  have hrhs_ne :
      (μ A * μ B) ^ (1 - 1 / q) *
          (ENNReal.ofReal (ρ ^ ((d : ℝ) / q + s)) * gagliardoSeminormVec d s q Ω μ u) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h1q (ENNReal.mul_ne_top hAfin.ne hBfin.ne))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_fin)
  have htoReal :
      (∫⁻ p, ‖u p.1 - u p.2‖ₑ ∂ν).toReal ≤
        (μ.real A * μ.real B) ^ (1 - 1 / q) * ρ ^ ((d : ℝ) / q + s) *
          (gagliardoSeminormVec d s q Ω μ u).toReal := by
    have h := ENNReal.toReal_mono hrhs_ne hlint_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hρ.le _), ← mul_assoc] at h
    exact h
  calc
    ‖(μ.real A)⁻¹ • (∫ z in A, u z ∂μ) - (μ.real B)⁻¹ • (∫ z' in B, u z' ∂μ)‖
      ≤ (μ.real A * μ.real B)⁻¹ *
          ((μ.real A * μ.real B) ^ (1 - 1 / q) * ρ ^ ((d : ℝ) / q + s) *
            (gagliardoSeminormVec d s q Ω μ u).toReal) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left htoReal (inv_nonneg.mpr hABreal.le))
    _ = (μ.real A * μ.real B) ^ (-(1 / q)) * ρ ^ ((d : ℝ) / q + s) *
          (gagliardoSeminormVec d s q Ω μ u).toReal := by
        rw [← mul_assoc, ← mul_assoc]
        congr 2
        rw [← Real.rpow_neg_one (μ.real A * μ.real B), ← Real.rpow_add hABreal]
        congr 1
        ring

/-- Set averages of a continuous map over shrinking balls `Ω ∩ Metric.ball w (2^(-k) * R)`
converge to `u w` as `k → ∞`. -/
private lemma tendsto_average_ball_dyadic {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} {μ : Measure E} {R : ℝ}
    {u : E → F} (huc : ContinuousOn u Ω) {w : E} (hw : w ∈ Ω)
    (hAm : ∀ k : ℕ, MeasurableSet (Ω ∩ Metric.ball w ((2 : ℝ) ^ (-(k : ℤ)) * R)))
    (hpos : ∀ k : ℕ, 0 < μ (Ω ∩ Metric.ball w ((2 : ℝ) ^ (-(k : ℤ)) * R)))
    (hfin : ∀ k : ℕ, μ (Ω ∩ Metric.ball w ((2 : ℝ) ^ (-(k : ℤ)) * R)) < ⊤)
    (hint : ∀ k : ℕ, IntegrableOn u (Ω ∩ Metric.ball w ((2 : ℝ) ^ (-(k : ℤ)) * R)) μ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (μ.real (Ω ∩ Metric.ball w ((2 : ℝ) ^ (-(k : ℤ)) * R)))⁻¹ •
          ∫ z in Ω ∩ Metric.ball w ((2 : ℝ) ^ (-(k : ℤ)) * R), u z ∂μ)
      Filter.atTop (nhds (u w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcwa : ContinuousWithinAt u Ω w := huc w hw
  rw [Metric.continuousWithinAt_iff] at hcwa
  rcases hcwa (ε / 2) (half_pos hε) with ⟨δ, hδ, hδu⟩
  have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)) * R) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) * R) Filter.atTop (nhds (0 * R)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const R
    simp only [zero_mul] at hpow
    refine hpow.congr fun k ↦ ?_
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hev := (tendsto_order.mp htend).2 δ hδ
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  set A := Ω ∩ Metric.ball w ((2 : ℝ) ^ (-(k : ℤ)) * R)
  have hApos : 0 < μ.real A := ENNReal.toReal_pos (hpos k).ne' (hfin k).ne
  have : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin k⟩
  have hreal_univ : (μ.restrict A).real Set.univ = μ.real A := by
    simp [Measure.real]
  have hsub_eq :
      (μ.real A)⁻¹ • (∫ z in A, u z ∂μ) - u w =
        (μ.real A)⁻¹ • ∫ z in A, (u z - u w) ∂μ := by
    rw [integral_sub (hint k) (integrable_const (u w)), integral_const, hreal_univ,
      smul_sub, smul_smul, inv_mul_cancel₀ hApos.ne', one_smul]
  rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hApos.le)]
  have hbound : ‖∫ z in A, (u z - u w) ∂μ‖ ≤ μ.real A * (ε / 2) := by
    calc
      ‖∫ z in A, (u z - u w) ∂μ‖
        ≤ ∫ z in A, ‖u z - u w‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _z in A, (ε / 2) ∂μ := by
            refine integral_mono_ae ((hint k).sub (integrable_const (u w))).norm
              (integrable_const _) ?_
            filter_upwards [ae_restrict_mem (hAm k)] with z hz
            rw [← dist_eq_norm]
            exact (hδu hz.1 (lt_trans (Metric.mem_ball.mp hz.2) (hN k hk))).le
      _ = μ.real A * (ε / 2) := by
            rw [integral_const, smul_eq_mul, hreal_univ]
  calc
    (μ.real A)⁻¹ * ‖∫ z in A, (u z - u w) ∂μ‖
      ≤ (μ.real A)⁻¹ * (μ.real A * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hApos.le)
    _ = ε / 2 := inv_mul_cancel_left₀ hApos.ne' _
    _ < ε := half_lt_self hε

/-- Geometric telescoping bound controlling `‖u w - avg(w, R)‖` by the Gagliardo seminorm. -/
private lemma norm_sub_average_le_gagliardo {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} {μ : Measure E} [SFinite μ] {d : ℕ} {s q c₀ R₀ R : ℝ}
    (hΩm : MeasurableSet Ω) (hμfin : ∀ z ∈ Ω, ∀ r > 0, μ (Ω ∩ Metric.ball z r) < ⊤)
    (hdens : HasLowerMeasureDensity Ω μ d c₀ R₀)
    (hs0 : 0 < s) (hq1 : 1 ≤ q) (hsq : (d : ℝ) / q < s)
    (hR0 : 0 < R) (hRR₀ : R ≤ R₀)
    {u : E → F} (huc : ContinuousOn u Ω)
    (hu_fin : gagliardoSeminormVec d s q Ω μ u ≠ ⊤)
    {w : E} (hw : w ∈ Ω) :
    ‖u w - (μ.real (Ω ∩ Metric.ball w R))⁻¹ • (∫ z in Ω ∩ Metric.ball w R, u z ∂μ)‖ ≤
      ((c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) * (2 : ℝ) ^ ((d : ℝ) / q + s) /
          (1 - (2 : ℝ) ^ (-(s - (d : ℝ) / q)))) *
        (gagliardoSeminormVec d s q Ω μ u).toReal * R ^ (s - (d : ℝ) / q) := by
  rcases hdens with ⟨hc₀, -, hdens⟩
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  set r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) * R
  set A : ℕ → Set E := fun k ↦ Ω ∩ Metric.ball w (r k)
  set avg : ℕ → F := fun k ↦ (μ.real (A k))⁻¹ • ∫ z in A k, u z ∂μ
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (zpow_pos (by norm_num) _) hR0
  have hr_le : ∀ k, r k ≤ R₀ := fun k ↦ by
    have h2 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc
      r k ≤ 1 * R := mul_le_mul_of_nonneg_right h2 hR0.le
      _ = R := one_mul R
      _ ≤ R₀ := hRR₀
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ hΩm.inter Metric.isOpen_ball.measurableSet
  have hAfin : ∀ k, μ (A k) < ⊤ := fun k ↦ hμfin w hw (r k) (hr_pos k)
  have hAlow : ∀ k, ENNReal.ofReal (c₀ * (r k) ^ d) ≤ μ (A k) :=
    fun k ↦ hdens w hw (r k) (hr_pos k) (hr_le k)
  have hApos : ∀ k, 0 < μ (A k) := fun k ↦
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc₀ (pow_pos (hr_pos k) d))) (hAlow k)
  have hAreal_low : ∀ k, c₀ * (r k) ^ d ≤ μ.real (A k) := fun k ↦ by
    have h := ENNReal.toReal_mono (hAfin k).ne (hAlow k)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc₀.le (pow_nonneg (hr_pos k).le d))] at h
  have hAint : ∀ k, IntegrableOn u (A k) μ := fun k ↦ by
    refine integrableOn_of_gagliardo_ne_top (hAm k) Set.inter_subset_left (hApos k) (hAfin k)
      (ρ := 2 * r k) (fun z hz z' hz' ↦ ?_) (by positivity) hs0 hq1 huc hu_fin
    have h1 : ‖z - w‖ < r k := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz.2
    have h2 : ‖z' - w‖ < r k := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz'.2
    calc
      ‖z - z'‖ = ‖(z - w) - (z' - w)‖ := by abel_nf
      _ ≤ ‖z - w‖ + ‖z' - w‖ := norm_sub_le _ _
      _ ≤ 2 * r k := by linarith
  have hstep : ∀ k : ℕ,
      ‖avg k - avg (k + 1)‖ ≤
        (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) * (2 : ℝ) ^ ((d : ℝ) / q + s) *
          (gagliardoSeminormVec d s q Ω μ u).toReal * R ^ (s - (d : ℝ) / q) *
          ((2 : ℝ) ^ (-(s - (d : ℝ) / q))) ^ k := by
    intro k
    have hAB : ∀ z ∈ A k, ∀ z' ∈ A (k + 1), ‖z - z'‖ ≤ 2 * r k := fun z hz z' hz' ↦ by
      have h1 : ‖z - w‖ < r k := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz.2
      have h2 : ‖z' - w‖ < r (k + 1) := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz'.2
      have hrk1 : r (k + 1) ≤ r k := by
        dsimp [r]
        have : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        exact mul_le_mul_of_nonneg_right this hR0.le
      calc
        ‖z - z'‖ = ‖(z - w) - (z' - w)‖ := by abel_nf
        _ ≤ ‖z - w‖ + ‖z' - w‖ := norm_sub_le _ _
        _ ≤ 2 * r k := by linarith
    have havg := norm_average_sub_average_le (hAm k) (hAm (k + 1)) Set.inter_subset_left
      Set.inter_subset_left (hApos k) (hAfin k) (hApos (k + 1)) (hAfin (k + 1))
      (by positivity) hAB hs0 hq1 huc (hAint k) (hAint (k + 1)) hu_fin
    have hr_succ : r (k + 1) = (2 : ℝ)⁻¹ * r k := by
      dsimp [r]
      rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    have hprod_low :
        c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ)) * (r k) ^ ((2 * d : ℕ) : ℝ) ≤
          μ.real (A k) * μ.real (A (k + 1)) := by
      have h1 := hAreal_low k
      have h2 := hAreal_low (k + 1)
      have hmul := mul_le_mul h1 h2 (mul_nonneg hc₀.le (pow_nonneg (hr_pos (k + 1)).le d))
        ENNReal.toReal_nonneg
      refine le_trans ?_ hmul
      have h2d : ((2 : ℝ)⁻¹ * r k) ^ d = (2 : ℝ) ^ (-(d : ℝ)) * (r k) ^ d := by
        rw [mul_pow, inv_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have hlhs :
          c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ)) * (r k) ^ ((2 * d : ℕ) : ℝ) =
            c₀ * (r k) ^ d * (c₀ * ((2 : ℝ)⁻¹ * r k) ^ d) := by
        rw [h2d, Real.rpow_natCast, show 2 * d = d + d by omega, pow_add]
        ring
      rw [hr_succ]
      exact hlhs.le
    have hlow_pos : 0 < c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ)) * (r k) ^ ((2 * d : ℕ) : ℝ) :=
      mul_pos (mul_pos (sq_pos_of_pos hc₀) (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos (hr_pos k) _)
    have hrpow_le :
        (μ.real (A k) * μ.real (A (k + 1))) ^ (-(1 / q)) ≤
          (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ)) * (r k) ^ ((2 * d : ℕ) : ℝ)) ^ (-(1 / q)) :=
      Real.rpow_le_rpow_of_nonpos hlow_pos hprod_low (neg_nonpos.mpr (one_div_nonneg.mpr hq.le))
    have hcoeff_eq :
        (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ)) * (r k) ^ ((2 * d : ℕ) : ℝ)) ^ (-(1 / q)) *
            (2 * r k) ^ ((d : ℝ) / q + s) =
          (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) * (2 : ℝ) ^ ((d : ℝ) / q + s) *
            R ^ (s - (d : ℝ) / q) * ((2 : ℝ) ^ (-(s - (d : ℝ) / q))) ^ k := by
      rw [Real.mul_rpow (mul_nonneg (sq_nonneg c₀) (Real.rpow_nonneg (by norm_num) _))
            (Real.rpow_nonneg (hr_pos k).le _),
        Real.mul_rpow (by norm_num) (hr_pos k).le,
        ← Real.rpow_mul (hr_pos k).le]
      have hcomb :
          (r k) ^ (((2 * d : ℕ) : ℝ) * -(1 / q)) * (r k) ^ ((d : ℝ) / q + s) =
            (r k) ^ (s - (d : ℝ) / q) := by
        rw [← Real.rpow_add (hr_pos k)]
        congr 1
        push_cast
        ring
      have hrk_pow :
          (r k) ^ (s - (d : ℝ) / q) =
            R ^ (s - (d : ℝ) / q) * ((2 : ℝ) ^ (-(s - (d : ℝ) / q))) ^ k := by
        dsimp [r]
        rw [Real.mul_rpow (zpow_nonneg (by norm_num) _) hR0.le, mul_comm]
        congr 1
        rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(s - (d : ℝ) / q))), ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
      calc
        (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) *
              (r k) ^ (((2 * d : ℕ) : ℝ) * -(1 / q)) *
            ((2 : ℝ) ^ ((d : ℝ) / q + s) * (r k) ^ ((d : ℝ) / q + s))
          = (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) * (2 : ℝ) ^ ((d : ℝ) / q + s) *
              ((r k) ^ (((2 * d : ℕ) : ℝ) * -(1 / q)) * (r k) ^ ((d : ℝ) / q + s)) := by ring
        _ = (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) * (2 : ℝ) ^ ((d : ℝ) / q + s) *
              (R ^ (s - (d : ℝ) / q) * ((2 : ℝ) ^ (-(s - (d : ℝ) / q))) ^ k) := by
            rw [hcomb, hrk_pow]
        _ = _ := by ring
    calc
      ‖avg k - avg (k + 1)‖
        ≤ (μ.real (A k) * μ.real (A (k + 1))) ^ (-(1 / q)) * (2 * r k) ^ ((d : ℝ) / q + s) *
            (gagliardoSeminormVec d s q Ω μ u).toReal := havg
      _ ≤ (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ)) * (r k) ^ ((2 * d : ℕ) : ℝ)) ^ (-(1 / q)) *
            (2 * r k) ^ ((d : ℝ) / q + s) * (gagliardoSeminormVec d s q Ω μ u).toReal := by
            gcongr
      _ = _ := by rw [hcoeff_eq]; ring
  set θ : ℝ := (2 : ℝ) ^ (-(s - (d : ℝ) / q))
  have hθ_nonneg : 0 ≤ θ := Real.rpow_nonneg (by norm_num) _
  have hθ_lt : θ < 1 := by
    have hlt : (2 : ℝ) ^ (-(s - (d : ℝ) / q)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (sub_pos.mpr hsq))
    simpa [θ] using hlt
  set M : ℝ :=
    (c₀ ^ 2 * (2 : ℝ) ^ (-(d : ℝ))) ^ (-(1 / q)) * (2 : ℝ) ^ ((d : ℝ) / q + s) *
      (gagliardoSeminormVec d s q Ω μ u).toReal * R ^ (s - (d : ℝ) / q)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hpartial : ∀ N : ℕ, ‖avg 0 - avg N‖ ≤ M / (1 - θ) := by
    intro N
    have htel : avg 0 - avg N = ∑ k ∈ Finset.range N, (avg k - avg (k + 1)) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        abel
    rw [htel]
    calc
      ‖∑ k ∈ Finset.range N, (avg k - avg (k + 1))‖
        ≤ ∑ k ∈ Finset.range N, ‖avg k - avg (k + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (M * θ ^ k) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = M * ∑ k ∈ Finset.range N, θ ^ k := (Finset.mul_sum _ _ _).symm
      _ = M * ((1 - θ ^ N) / (1 - θ)) := by
          rw [geom_sum_eq hθ_lt.ne]
          have h1 : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ_lt.ne
          have h2 : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ_lt.ne'
          field_simp [h1, h2]
          ring
      _ ≤ M * (1 / (1 - θ)) := by
          gcongr
          linarith [pow_nonneg hθ_nonneg N]
      _ = M / (1 - θ) := by ring
  have htend_avg : Filter.Tendsto avg Filter.atTop (nhds (u w)) :=
    tendsto_average_ball_dyadic huc hw hAm hApos hAfin hAint
  have htend_norm : Filter.Tendsto (fun N ↦ ‖avg 0 - avg N‖) Filter.atTop (nhds ‖avg 0 - u w‖) :=
    (tendsto_const_nhds.sub htend_avg).norm
  have hlim : ‖avg 0 - u w‖ ≤ M / (1 - θ) :=
    le_of_tendsto htend_norm (Filter.Eventually.of_forall hpartial)
  have hA0_eq : A 0 = Ω ∩ Metric.ball w R := by simp [A, r]
  rw [norm_sub_rev] at hlim
  simpa only [avg, hA0_eq, M, θ, mul_div_assoc', div_mul_eq_mul_div] using hlim

/-! ### Main Homogeneous Fractional Morrey--Slobodeckij Embedding Theorem -/

/-- Homogeneous fractional Morrey--Slobodeckij Hölder embedding on domains with uniform lower
`d`-dimensional measure density: in the supercritical regime `d / q < s` with `1 ≤ q`, every
continuous map `u` on `Ω` with finite vector-valued Gagliardo seminorm satisfies the quantitative
Hölder estimate with explicit scale-invariant constant `fractionalMorreyConst d s q c₀`. -/
theorem norm_sub_le_gagliardoSeminormVec_of_hasLowerMeasureDensity
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} {μ : Measure E} [SFinite μ] {d : ℕ} {s q c₀ R₀ : ℝ}
    (hΩm : MeasurableSet Ω) (hμfin : ∀ x ∈ Ω, ∀ r > 0, μ (Ω ∩ Metric.ball x r) < ⊤)
    (hdens : HasLowerMeasureDensity Ω μ d c₀ R₀)
    (hs0 : 0 < s) (hq1 : 1 ≤ q) (hsq : (d : ℝ) / q < s)
    {u : E → F} (huc : ContinuousOn u Ω)
    (hu_fin : gagliardoSeminormVec d s q Ω μ u ≠ ⊤)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : ‖x - y‖ ≤ R₀) :
    ‖u x - u y‖ ≤
      fractionalMorreyConst d s q c₀ * (gagliardoSeminormVec d s q Ω μ u).toReal *
        ‖x - y‖ ^ (s - (d : ℝ) / q) := by
  have hc₀ : 0 < c₀ := hdens.1
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  by_cases heq : x = y
  · subst heq
    rw [sub_self, norm_zero]
    have hC : 0 ≤ fractionalMorreyConst d s q c₀ := (fractionalMorreyConst_pos hc₀ hsq).le
    positivity
  · set R := ‖x - y‖
    have hR0 : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hAxm : MeasurableSet (Ω ∩ Metric.ball x R) := hΩm.inter Metric.isOpen_ball.measurableSet
    have hAym : MeasurableSet (Ω ∩ Metric.ball y R) := hΩm.inter Metric.isOpen_ball.measurableSet
    have hAxfin : μ (Ω ∩ Metric.ball x R) < ⊤ := hμfin x hx R hR0
    have hAyfin : μ (Ω ∩ Metric.ball y R) < ⊤ := hμfin y hy R hR0
    have hAxlow : ENNReal.ofReal (c₀ * R ^ d) ≤ μ (Ω ∩ Metric.ball x R) :=
      hdens.2.2 x hx R hR0 hxy
    have hAylow : ENNReal.ofReal (c₀ * R ^ d) ≤ μ (Ω ∩ Metric.ball y R) :=
      hdens.2.2 y hy R hR0 hxy
    have hAxpos : 0 < μ (Ω ∩ Metric.ball x R) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc₀ (pow_pos hR0 d))) hAxlow
    have hAypos : 0 < μ (Ω ∩ Metric.ball y R) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc₀ (pow_pos hR0 d))) hAylow
    have hAxint : IntegrableOn u (Ω ∩ Metric.ball x R) μ := by
      refine integrableOn_of_gagliardo_ne_top hAxm Set.inter_subset_left hAxpos hAxfin
        (ρ := 2 * R) (fun z hz z' hz' ↦ ?_) (by positivity) hs0 hq1 huc hu_fin
      have h1 : ‖z - x‖ < R := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz.2
      have h2 : ‖z' - x‖ < R := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz'.2
      calc
        ‖z - z'‖ = ‖(z - x) - (z' - x)‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖z' - x‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have hAyint : IntegrableOn u (Ω ∩ Metric.ball y R) μ := by
      refine integrableOn_of_gagliardo_ne_top hAym Set.inter_subset_left hAypos hAyfin
        (ρ := 2 * R) (fun z hz z' hz' ↦ ?_) (by positivity) hs0 hq1 huc hu_fin
      have h1 : ‖z - y‖ < R := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz.2
      have h2 : ‖z' - y‖ < R := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz'.2
      calc
        ‖z - z'‖ = ‖(z - y) - (z' - y)‖ := by abel_nf
        _ ≤ ‖z - y‖ + ‖z' - y‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    set avgx : F := (μ.real (Ω ∩ Metric.ball x R))⁻¹ • ∫ z in Ω ∩ Metric.ball x R, u z ∂μ
    set avgy : F := (μ.real (Ω ∩ Metric.ball y R))⁻¹ • ∫ z in Ω ∩ Metric.ball y R, u z ∂μ
    have h1 := norm_sub_average_le_gagliardo hΩm hμfin hdens hs0 hq1 hsq hR0 hxy huc hu_fin hx
    have h2 := norm_sub_average_le_gagliardo hΩm hμfin hdens hs0 hq1 hsq hR0 hxy huc hu_fin hy
    have hcross : ∀ z ∈ Ω ∩ Metric.ball x R, ∀ z' ∈ Ω ∩ Metric.ball y R, ‖z - z'‖ ≤ 3 * R := by
      intro z hz z' hz'
      have hzx : ‖z - x‖ < R := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz.2
      have hzy : ‖z' - y‖ < R := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz'.2
      have htri1 : ‖(z - x) + (x - y)‖ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
      calc
        ‖z - z'‖ = ‖(z - x) + (x - y) - (z' - y)‖ := by abel_nf
        _ ≤ ‖(z - x) + (x - y)‖ + ‖z' - y‖ := norm_sub_le _ _
        _ ≤ 3 * R := by linarith
    have hbridge_raw := norm_average_sub_average_le hAxm hAym Set.inter_subset_left
      Set.inter_subset_left hAxpos hAxfin hAypos hAyfin (by positivity) hcross
      hs0 hq1 huc hAxint hAyint hu_fin
    have hAx_real : c₀ * R ^ d ≤ μ.real (Ω ∩ Metric.ball x R) := by
      have h := ENNReal.toReal_mono hAxfin.ne hAxlow
      rwa [ENNReal.toReal_ofReal (mul_nonneg hc₀.le (pow_nonneg hR0.le d))] at h
    have hAy_real : c₀ * R ^ d ≤ μ.real (Ω ∩ Metric.ball y R) := by
      have h := ENNReal.toReal_mono hAyfin.ne hAylow
      rwa [ENNReal.toReal_ofReal (mul_nonneg hc₀.le (pow_nonneg hR0.le d))] at h
    have hprod_low : c₀ ^ 2 * R ^ ((2 * d : ℕ) : ℝ) ≤
        μ.real (Ω ∩ Metric.ball x R) * μ.real (Ω ∩ Metric.ball y R) := by
      have hmul := mul_le_mul hAx_real hAy_real (mul_nonneg hc₀.le (pow_nonneg hR0.le d))
        ENNReal.toReal_nonneg
      refine le_trans ?_ hmul
      rw [Real.rpow_natCast, show 2 * d = d + d by omega, pow_add]
      ring_nf
      exact le_rfl
    have hbridge :
        ‖avgx - avgy‖ ≤
          (c₀ ^ 2) ^ (-(1 / q)) * (3 : ℝ) ^ ((d : ℝ) / q + s) *
            (gagliardoSeminormVec d s q Ω μ u).toReal * R ^ (s - (d : ℝ) / q) := by
      have hlow_pos : 0 < c₀ ^ 2 * R ^ ((2 * d : ℕ) : ℝ) :=
        mul_pos (sq_pos_of_pos hc₀) (Real.rpow_pos_of_pos hR0 _)
      have hrpow_le :
          (μ.real (Ω ∩ Metric.ball x R) * μ.real (Ω ∩ Metric.ball y R)) ^ (-(1 / q)) ≤
            (c₀ ^ 2 * R ^ ((2 * d : ℕ) : ℝ)) ^ (-(1 / q)) :=
        Real.rpow_le_rpow_of_nonpos hlow_pos hprod_low (neg_nonpos.mpr (one_div_nonneg.mpr hq.le))
      have hcoeff :
          (c₀ ^ 2 * R ^ ((2 * d : ℕ) : ℝ)) ^ (-(1 / q)) * (3 * R) ^ ((d : ℝ) / q + s) =
            (c₀ ^ 2) ^ (-(1 / q)) * (3 : ℝ) ^ ((d : ℝ) / q + s) * R ^ (s - (d : ℝ) / q) := by
        rw [Real.mul_rpow (sq_nonneg c₀) (Real.rpow_nonneg hR0.le _),
          Real.mul_rpow (by norm_num) hR0.le, ← Real.rpow_mul hR0.le]
        have hcomb : R ^ (((2 * d : ℕ) : ℝ) * -(1 / q)) * R ^ ((d : ℝ) / q + s) =
            R ^ (s - (d : ℝ) / q) := by
          rw [← Real.rpow_add hR0]
          congr 1
          push_cast
          ring
        calc
          (c₀ ^ 2) ^ (-(1 / q)) * R ^ (((2 * d : ℕ) : ℝ) * -(1 / q)) *
              ((3 : ℝ) ^ ((d : ℝ) / q + s) * R ^ ((d : ℝ) / q + s))
            = (c₀ ^ 2) ^ (-(1 / q)) * (3 : ℝ) ^ ((d : ℝ) / q + s) *
                (R ^ (((2 * d : ℕ) : ℝ) * -(1 / q)) * R ^ ((d : ℝ) / q + s)) := by ring
          _ = _ := by rw [hcomb]
      calc
        ‖avgx - avgy‖
          ≤ (μ.real (Ω ∩ Metric.ball x R) * μ.real (Ω ∩ Metric.ball y R)) ^ (-(1 / q)) *
              (3 * R) ^ ((d : ℝ) / q + s) * (gagliardoSeminormVec d s q Ω μ u).toReal :=
            hbridge_raw
        _ ≤ (c₀ ^ 2 * R ^ ((2 * d : ℕ) : ℝ)) ^ (-(1 / q)) * (3 * R) ^ ((d : ℝ) / q + s) *
              (gagliardoSeminormVec d s q Ω μ u).toReal := by gcongr
        _ = _ := by rw [hcoeff]; ring
    have htri : ‖u x - u y‖ ≤ ‖u x - avgx‖ + ‖avgx - avgy‖ + ‖u y - avgy‖ := by
      have h1' : u x - u y = (u x - avgx) + (avgx - avgy) - (u y - avgy) := by abel
      rw [h1']
      have hle1 : ‖(u x - avgx) + (avgx - avgy) - (u y - avgy)‖ ≤
          ‖(u x - avgx) + (avgx - avgy)‖ + ‖u y - avgy‖ := norm_sub_le _ _
      have hle2 : ‖(u x - avgx) + (avgx - avgy)‖ ≤ ‖u x - avgx‖ + ‖avgx - avgy‖ :=
        norm_add_le _ _
      linarith
    calc
      ‖u x - u y‖
        ≤ ‖u x - avgx‖ + ‖avgx - avgy‖ + ‖u y - avgy‖ := htri
      _ ≤ fractionalMorreyConst d s q c₀ * (gagliardoSeminormVec d s q Ω μ u).toReal *
            R ^ (s - (d : ℝ) / q) := by
          rw [fractionalMorreyConst_def]
          linarith

/-! ### Specialization to One-Dimensional Compact Intervals -/

/-- Every non-degenerate compact interval `Set.Icc a b ⊆ ℝ` satisfies the 1D lower measure density
condition with constant `c₀ = 1` up to scale `R₀ = b - a`. -/
theorem hasLowerMeasureDensity_Icc {a b : ℝ} (hab : a < b) :
    HasLowerMeasureDensity (Set.Icc a b) volume 1 1 (b - a) := by
  refine ⟨zero_lt_one, sub_pos.mpr hab, fun x hx r hr hrle ↦ ?_⟩
  simp only [one_mul, pow_one]
  by_cases h1 : x + r ≤ b
  · have hsub : Set.Ioo x (x + r) ⊆ Set.Icc a b ∩ Metric.ball x r := fun y hy ↦ by
      refine ⟨⟨hx.1.trans hy.1.le, hy.2.le.trans h1⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    calc
      ENNReal.ofReal r = volume (Set.Ioo x (x + r)) := by rw [Real.volume_Ioo]; ring_nf
      _ ≤ volume (Set.Icc a b ∩ Metric.ball x r) := measure_mono hsub
  · push Not at h1
    by_cases h2 : a ≤ x - r
    · have hsub : Set.Ioo (x - r) x ⊆ Set.Icc a b ∩ Metric.ball x r := fun y hy ↦ by
        refine ⟨⟨h2.trans hy.1.le, hy.2.le.trans hx.2⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      calc
        ENNReal.ofReal r = volume (Set.Ioo (x - r) x) := by rw [Real.volume_Ioo]; ring_nf
        _ ≤ volume (Set.Icc a b ∩ Metric.ball x r) := measure_mono hsub
    · push Not at h2
      have hsub : Set.Ioo a b ⊆ Set.Icc a b ∩ Metric.ball x r := fun y hy ↦ by
        refine ⟨⟨hy.1.le, hy.2.le⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      calc
        ENNReal.ofReal r ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal hrle
        _ = volume (Set.Ioo a b) := (Real.volume_Ioo).symm
        _ ≤ volume (Set.Icc a b ∩ Metric.ball x r) := measure_mono hsub

/-- One-dimensional fractional Morrey--Slobodeckij Hölder embedding on a compact interval
`Set.Icc a b`. -/
theorem norm_sub_le_gagliardoSeminormVec_Icc
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b s q : ℝ} (hab : a ≤ b) (hs0 : 0 < s) (hq1 : 1 ≤ q) (hsq : (1 : ℝ) / q < s)
    {u : ℝ → F} (huc : ContinuousOn u (Set.Icc a b))
    (hu_fin : gagliardoSeminormVec 1 s q (Set.Icc a b) volume u ≠ ⊤)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ‖u x - u y‖ ≤
      fractionalMorreyConst 1 s q 1 *
        (gagliardoSeminormVec 1 s q (Set.Icc a b) volume u).toReal *
        ‖x - y‖ ^ (s - (1 : ℝ) / q) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hx' : x = a := le_antisymm hx.2 hx.1
    have hy' : y = a := le_antisymm hy.2 hy.1
    subst hx' hy'
    rw [sub_self, norm_zero]
    have hC : 0 ≤ fractionalMorreyConst 1 s q 1 :=
      (fractionalMorreyConst_pos zero_lt_one (by simpa using hsq)).le
    positivity
  · have hxy : ‖x - y‖ ≤ b - a := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hμfin : ∀ z ∈ Set.Icc a b, ∀ r > 0, volume (Set.Icc a b ∩ Metric.ball z r) < ⊤ :=
      fun _ _ _ _ ↦ lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top
    simpa only [Nat.cast_one] using
      norm_sub_le_gagliardoSeminormVec_of_hasLowerMeasureDensity measurableSet_Icc hμfin
        (hasLowerMeasureDensity_Icc hlt) hs0 hq1 (by simpa using hsq) huc hu_fin hx hy hxy

/-! ### Euclidean Ball Witness and Specialization -/

/-- Every open Euclidean ball `Metric.ball x₀ r₀ ⊆ EuclideanSpace ℝ (Fin d)` with `d ≥ 1` and
`r₀ > 0` satisfies the uniform lower `d`-dimensional measure density condition up to scale
`2 * r₀`, providing a general-dimension non-vacuity witness for `HasLowerMeasureDensity`. -/
theorem hasLowerMeasureDensity_ball {d : ℕ} (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    HasLowerMeasureDensity (Metric.ball x₀ r₀) volume d
      ((1 / 4 : ℝ) ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) (2 * r₀) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hc₀ : 0 < (1 / 4 : ℝ) ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    have hgamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  refine ⟨hc₀, by positivity, fun x hx r hr hrle ↦ ?_⟩
  set t : ℝ := r / (4 * r₀)
  have ht0 : 0 < t := div_pos hr (by positivity)
  have ht1 : t ≤ 1 / 2 := by
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    linarith
  set y : EuclideanSpace ℝ (Fin d) := x + t • (x₀ - x)
  have hsub : Metric.ball y (r / 4) ⊆ Metric.ball x₀ r₀ ∩ Metric.ball x r := by
    intro z hz
    have hzy : ‖z - y‖ < r / 4 := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz
    have hxx₀ : ‖x - x₀‖ < r₀ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      have hdecomp : z - x₀ = (z - y) + (1 - t) • (x - x₀) := by
        dsimp [y]
        module
      rw [hdecomp]
      have h1t : 0 < 1 - t := by linarith
      calc
        ‖(z - y) + (1 - t) • (x - x₀)‖
          ≤ ‖z - y‖ + ‖(1 - t) • (x - x₀)‖ := norm_add_le _ _
        _ = ‖z - y‖ + (1 - t) * ‖x - x₀‖ := by rw [norm_smul, Real.norm_of_nonneg h1t.le]
        _ < r / 4 + (1 - t) * r₀ := add_lt_add hzy (mul_lt_mul_of_pos_left hxx₀ h1t)
        _ = r₀ := by dsimp [t]; field_simp [hr₀.ne']; ring
    · rw [Metric.mem_ball, dist_eq_norm]
      have hdecomp : z - x = (z - y) + t • (x₀ - x) := by
        dsimp [y]
        abel
      rw [hdecomp]
      have hx₀x : ‖x₀ - x‖ < r₀ := by rwa [norm_sub_rev]
      calc
        ‖(z - y) + t • (x₀ - x)‖
          ≤ ‖z - y‖ + ‖t • (x₀ - x)‖ := norm_add_le _ _
        _ = ‖z - y‖ + t * ‖x₀ - x‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
        _ < r / 4 + t * r₀ := add_lt_add hzy (mul_lt_mul_of_pos_left hx₀x ht0)
        _ = r / 2 := by dsimp [t]; field_simp [hr₀.ne']; ring
        _ < r := half_lt_self hr
  calc
    ENNReal.ofReal
        (((1 / 4 : ℝ) ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) * r ^ d)
      = ENNReal.ofReal (r / 4) ^ d *
          ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
        have hgamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
        rw [← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (pow_nonneg (by positivity) d)]
        congr 1
        rw [div_pow, div_pow, one_pow]
        ring
    _ = volume (Metric.ball y (r / 4)) := by
        rw [EuclideanSpace.volume_ball, Fintype.card_fin]
    _ ≤ volume (Metric.ball x₀ r₀ ∩ Metric.ball x r) := measure_mono hsub

/-- Fractional Morrey--Slobodeckij H\"older embedding on any open Euclidean ball
`Metric.ball x₀ r₀ ⊆ EuclideanSpace ℝ (Fin d)` with `d ≥ 1`. -/
theorem norm_sub_le_gagliardoSeminormVec_ball
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {d : ℕ} (hd : 0 < d) {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ s q : ℝ}
    (hr₀ : 0 < r₀) (hs0 : 0 < s) (hq1 : 1 ≤ q) (hsq : (d : ℝ) / q < s)
    {u : EuclideanSpace ℝ (Fin d) → F} (huc : ContinuousOn u (Metric.ball x₀ r₀))
    (hu_fin : gagliardoSeminormVec d s q (Metric.ball x₀ r₀) volume u ≠ ⊤)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball x₀ r₀) (hy : y ∈ Metric.ball x₀ r₀) :
    ‖u x - u y‖ ≤
      fractionalMorreyConst d s q
          ((1 / 4 : ℝ) ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) *
        (gagliardoSeminormVec d s q (Metric.ball x₀ r₀) volume u).toReal *
        ‖x - y‖ ^ (s - (d : ℝ) / q) := by
  have hxy : ‖x - y‖ ≤ 2 * r₀ := by
    have h1 : ‖x - x₀‖ < r₀ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
    have h2 : ‖y - x₀‖ < r₀ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hy
    calc
      ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ ≤ 2 * r₀ := by linarith
  have hμfin : ∀ z ∈ Metric.ball x₀ r₀, ∀ r > 0,
      volume (Metric.ball x₀ r₀ ∩ Metric.ball z r) < ⊤ :=
    fun _ _ _ _ ↦ lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_ball_lt_top
  exact norm_sub_le_gagliardoSeminormVec_of_hasLowerMeasureDensity
    Metric.isOpen_ball.measurableSet hμfin (hasLowerMeasureDensity_ball hd x₀ hr₀)
    hs0 hq1 hsq huc hu_fin hx hy hxy

end MeasureTheory
