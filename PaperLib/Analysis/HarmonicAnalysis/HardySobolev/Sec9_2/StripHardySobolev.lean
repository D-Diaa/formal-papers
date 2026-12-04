/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# One-Dimensional Strip Hardy–Sobolev Spaces $\mathrm{HS}^s(\mathbb{C}_I)$

This module develops the one-dimensional analytic strip Hardy–Sobolev spaces
$\mathrm{HS}^s(\mathbb{C}_{[a,b]})$ and the Paley–Wiener subspace
$\mathrm{PW}^s(\mathbb{C}_{[a,b]}, R)$ on vertical strips
$\mathbb{C}_{[a,b]} = \{z \in \mathbb{C} \mid a \le \mathrm{Re}\,z \le b\}$ via the
logarithmic Fourier–Laplace / Mellin transform:

1. **Weighted $L^2(\mathbb{R})$ strip spaces (`HarmonicAnalysis.stripWeight`,
   `HarmonicAnalysis.stripMeasure`, `HarmonicAnalysis.StripL2`)**:
   under the logarithmic coordinate $u = \log t$ ($t = e^u \in (0, \infty)$), the Hardy–Sobolev
   weight on $\mathbb{R}_{>0}$ becomes
   $$w_{[a,b],s}^{\mathbb{R}}(u) = \max(e^{2au}, e^{2bu})\,(1 + u^2)^{s/2}.$$
   The Mellin transform at $z \in \mathbb{C}_{[a,b]}$ is the two-sided Laplace integral
   $$\mathcal{M}_1(f)(z) = \int_{-\infty}^{\infty} f(u)\,e^{z u}\,du.$$
2. **Holomorphic Mellin–Laplace extension and derivative formula
   (`HarmonicAnalysis.stripMellin`, `HarmonicAnalysis.hasDerivAt_stripMellinDeriv`,
   `HarmonicAnalysis.iteratedDeriv_stripMellin_eq`)**:
   for $a < b$ and $s \ge 0$, every $f \in \mathrm{StripL2}(a, b, s)$ satisfies
   $u \mapsto u^k e^{zu} f(u) \in L^1(\mathbb{R})$ for every $z$ in the open strip
   $\mathbb{C}_{(a,b)} = \{z \mid a < \mathrm{Re}\,z < b\}$ and every $k \in \mathbb{N}$.
   Consequently $\mathcal{M}_1(f)$ is holomorphic on $\mathbb{C}_{(a,b)}$,
   $\frac{d^k}{dz^k}\mathcal{M}_1(f)(z) = \int_{\mathbb{R}} f(u)\,u^k\,e^{zu}\,du$,
   and every interior derivative evaluation functional $\delta_z^{(k)} \circ \mathcal{M}_1$ is
   continuous on $\mathrm{StripL2}(a, b, s)$ (Corollary 9.2.2.12(1)).
3. **Boundary derivative evaluation functionals (`HarmonicAnalysis.stripMellinBoundaryDerivCLM`)**:
   for any point $z \in \mathbb{C}$ with $\mathrm{Re}\,z \in [a, b]$ (including the boundary
   $\mathrm{Re}\,z \in \{a, b\}$) and any $k \in \mathbb{N}$ satisfying $2k + 1 < s$,
   the weight $u^{2k} (1 + u^2)^{-s/2}$ is integrable on $\mathbb{R}$, so
   $\delta_z^{(k)}(f) = \int_{\mathbb{R}} f(u)\,u^k\,e^{zu}\,du$ is continuous on
   $\mathrm{StripL2}(a, b, s)$ (Corollary 9.2.2.12(2)).
4. **Linewise Plancherel norm on vertical lines (`HarmonicAnalysis.stripMellinLine`,
   `HarmonicAnalysis.norm_stripMellinLine_sq`)**:
   for every $\sigma \in [a, b]$, the vertical-line Mellin–Plancherel operator maps
   $\mathrm{StripL2}(a, b, s)$ into $L^2(\mathbb{R}, \nu_{\mathrm{M}})$ with exact Plancherel
   norm $\int_{\mathbb{R}} |f(u)|^2 e^{2\sigma u}\,du$, agreeing a.e. with
   $y \mapsto \mathcal{M}_1(f)(\sigma + iy)$ for $\sigma \in (a, b)$, yielding injectivity of
   $\mathcal{M}_1$.
5. **1D Paley–Wiener support projections and entireness
   (`HarmonicAnalysis.stripIndicatorProj`, `HarmonicAnalysis.differentiable_stripMellin_of_Icc`)**:
   for $R > 1$, the indicator cutoffs $\mathbf{1}_{[-\log R, 0]}$, $\mathbf{1}_{[-\log R, \infty)}$,
   and $\mathbf{1}_{[0, \infty)}$ are bounded idempotent projections on $\mathrm{StripL2}(a, b, s)$,
   and $\mathcal{M}_1(f)$ is an entire function for every $f$ supported in $[-\log R, 0]$.

## Main declarations

- `HarmonicAnalysis.stripWeight`, `HarmonicAnalysis.stripMeasure`, `HarmonicAnalysis.StripL2`
- `HarmonicAnalysis.stripMellin`, `HarmonicAnalysis.stripMellinDeriv`,
  `HarmonicAnalysis.hasDerivAt_stripMellinDeriv`, `HarmonicAnalysis.iteratedDeriv_stripMellin_eq`,
  `HarmonicAnalysis.differentiableOn_stripMellin`
- `HarmonicAnalysis.stripMellinDerivCLM`, `HarmonicAnalysis.stripMellinBoundaryDerivCLM`
- `HarmonicAnalysis.stripMellinLine`, `HarmonicAnalysis.norm_stripMellinLine_sq`,
  `HarmonicAnalysis.coeFn_stripMellinLine_eq_stripMellin`,
  `HarmonicAnalysis.eq_zero_of_stripMellin_vertical_eq_zero`
- `HarmonicAnalysis.stripIndicatorProj`, `HarmonicAnalysis.differentiable_stripMellin_of_Icc`

## Source correspondence

One-dimensional analytic strip Hardy–Sobolev core supporting Corollary 9.2.2.12 and
Theorem 9.2.2.13 in Section 9.2.
-/

@[expose] public section
open scoped Pointwise

noncomputable section

open MeasureTheory Set Topology Filter Complex
open scoped NNReal ENNReal InnerProductSpace FourierTransform

namespace HarmonicAnalysis

/-! ### 1D logarithmic strip weights and weighted $L^2(\mathbb{R})$ spaces -/

section StripWeights

/-- The 1D logarithmic Hardy–Sobolev weight on $\mathbb{R}$ associated with $I = [a, b]$ and
regularity $s \in \mathbb{R}$:
$$w_{[a,b],s}^{\mathbb{R}}(u) = \max(e^{2au}, e^{2bu})\,(1 + u^2)^{s/2}.$$ -/
def stripWeight (a b s u : ℝ) : ℝ :=
  max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) * (1 + u ^ 2) ^ (s / 2)

/-- Definitional unfolding of `stripWeight`. -/
theorem stripWeight_def (a b s u : ℝ) :
    stripWeight a b s u =
      max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) * (1 + u ^ 2) ^ (s / 2) := rfl

private lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := by positivity

/-- Strict positivity of `stripWeight`. -/
theorem stripWeight_pos (a b s u : ℝ) : 0 < stripWeight a b s u := by
  rw [stripWeight_def]
  exact mul_pos (lt_max_of_lt_left (Real.exp_pos _))
    (Real.rpow_pos_of_pos (one_add_sq_pos u) _)

theorem stripWeight_nonneg (a b s u : ℝ) : 0 ≤ stripWeight a b s u :=
  (stripWeight_pos a b s u).le

@[fun_prop]
theorem continuous_stripWeight (a b s : ℝ) : Continuous (stripWeight a b s) := by
  unfold stripWeight
  have h1 : Continuous fun u : ℝ ↦ Real.exp (2 * a * u) := by fun_prop
  have h2 : Continuous fun u : ℝ ↦ Real.exp (2 * b * u) := by fun_prop
  have h3 : Continuous fun u : ℝ ↦ (1 + u ^ 2) ^ (s / 2) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun u ↦ Or.inl (one_add_sq_pos u).ne'
  exact (h1.max h2).mul h3

@[fun_prop]
theorem measurable_stripWeight (a b s : ℝ) : Measurable (stripWeight a b s) :=
  (continuous_stripWeight a b s).measurable

/-- For any $\sigma \in [a, b]$ and $u \in \mathbb{R}$,
$e^{2\sigma u} \le \max(e^{2au}, e^{2bu})$. -/
theorem exp_two_mul_le_max_of_mem_Icc {a b σ : ℝ} (hσ : σ ∈ Set.Icc a b) (u : ℝ) :
    Real.exp (2 * σ * u) ≤ max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) := by
  rcases le_or_gt 0 u with hu | hu
  · exact (Real.exp_le_exp.mpr (by nlinarith [hσ.2])).trans (le_max_right _ _)
  · exact (Real.exp_le_exp.mpr (by nlinarith [hσ.1])).trans (le_max_left _ _)

/-- For any $\sigma \in \mathbb{R}$ and $\delta = \min(\sigma - a, b - \sigma)$,
$e^{2\sigma u} / \max(e^{2au}, e^{2bu}) \le e^{-2\delta |u|}$ for all $u \in \mathbb{R}$. -/
theorem exp_two_mul_div_max_le_exp_neg_abs (a b σ u : ℝ) :
    Real.exp (2 * σ * u) / max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) ≤
      Real.exp (-2 * min (σ - a) (b - σ) * |u|) := by
  set δ := min (σ - a) (b - σ)
  have hδa : δ ≤ σ - a := min_le_left _ _
  have hδb : δ ≤ b - σ := min_le_right _ _
  have hmax_pos : 0 < max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) :=
    lt_max_of_lt_left (Real.exp_pos _)
  rw [div_le_iff₀ hmax_pos]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    calc Real.exp (2 * σ * u)
        = Real.exp (-2 * δ * u) * Real.exp (2 * (σ + δ) * u) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * δ * u) * Real.exp (2 * b * u) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          nlinarith
      _ ≤ Real.exp (-2 * δ * u) * max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
  · rw [abs_of_neg hu]
    calc Real.exp (2 * σ * u)
        = Real.exp (-2 * δ * -u) * Real.exp (2 * (σ - δ) * u) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * δ * -u) * Real.exp (2 * a * u) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          nlinarith
      _ ≤ Real.exp (-2 * δ * -u) * max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le

/-- Weighted measure $w_{[a,b],s}^{\mathbb{R}}(u)\,du$ on $\mathbb{R}$. -/
def stripMeasure (a b s : ℝ) : Measure ℝ :=
  volume.withDensity fun u ↦ ENNReal.ofReal (stripWeight a b s u)

/-- Definitional unfolding of `stripMeasure`. -/
theorem stripMeasure_def (a b s : ℝ) :
    stripMeasure a b s = volume.withDensity fun u ↦ ENNReal.ofReal (stripWeight a b s u) := rfl

/-- `stripMeasure a b s` is $\sigma$-finite (being a locally finite density of Lebesgue measure). -/
instance instSigmaFiniteStripMeasure (a b s : ℝ) : SigmaFinite (stripMeasure a b s) :=
  MeasureTheory.SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- `stripMeasure a b s` has the same null sets as `volume`. -/
theorem ae_stripMeasure_iff {a b s : ℝ} {p : ℝ → Prop} :
    (∀ᵐ u ∂stripMeasure a b s, p u) ↔ ∀ᵐ u ∂volume, p u := by
  rw [stripMeasure_def, ae_withDensity_iff (measurable_stripWeight a b s).ennreal_ofReal]
  refine ⟨fun h ↦ h.mono fun u hu ↦ hu (ENNReal.ofReal_pos.mpr (stripWeight_pos a b s u)).ne',
    fun h ↦ h.mono fun _ hu _ ↦ hu⟩

/-- `volume` is absolutely continuous with respect to `stripMeasure a b s`. -/
theorem volume_ac_stripMeasure (a b s : ℝ) : volume ≪ stripMeasure a b s :=
  Measure.AbsolutelyContinuous.mk fun E _ hE ↦ by
    have h0 : ∀ᵐ u ∂stripMeasure a b s, u ∉ E := by
      rw [ae_iff]; simpa using hE
    have h1 : ∀ᵐ u ∂volume, u ∉ E := ae_stripMeasure_iff.mp h0
    rw [ae_iff] at h1
    simpa using h1

/-- The 1D strip Hardy–Sobolev Hilbert space
$\mathrm{StripL2}(a, b, s) = L^2(\mathbb{R}, w_{[a,b],s}^{\mathbb{R}}(u)\,du)$. -/
abbrev StripL2 (a b s : ℝ) : Type :=
  Lp ℂ 2 (stripMeasure a b s)

/-- Isometric weight-removal equivalence
$\mathrm{StripL2}(a, b, s) \simeqₗᵢ[\mathbb{C}] L^2(\mathbb{R})$. -/
def stripWeightEquiv (a b s : ℝ) : StripL2 a b s ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.weightL2Isometry ℂ volume (stripWeight a b s)
    (ae_of_all _ (stripWeight_pos a b s))
    (measurable_stripWeight a b s).aemeasurable

/-- Almost-everywhere evaluation of `stripWeightEquiv`. -/
theorem coeFn_stripWeightEquiv (a b s : ℝ) (f : StripL2 a b s) :
    (stripWeightEquiv a b s f : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ Real.sqrt (stripWeight a b s u) • (f : ℝ → ℂ) u :=
  TauCeti.coeFn_weightL2Isometry ℂ volume (stripWeight a b s)
    (ae_of_all _ (stripWeight_pos a b s))
    (measurable_stripWeight a b s).aemeasurable f

end StripWeights

/-! ### Integrability of interior and boundary exponential-polynomial kernels -/

section KernelIntegrability

/-- For any $\eta > 0$ and $k \in \mathbb{N}$, $u \mapsto |u|^{2k} e^{-2\eta|u|}$ is Lebesgue
integrable on $\mathbb{R}$. -/
theorem integrable_abs_pow_mul_exp_neg_abs {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Integrable (fun u : ℝ ↦ |u| ^ (2 * k) * Real.exp (-2 * η * |u|)) volume := by
  have hs1 : (-1 : ℝ) < (2 * k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : IntegrableOn (fun u : ℝ ↦ u ^ (2 * k : ℝ) * Real.exp (-(2 * η) * u ^ (1 : ℝ)))
      (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (2 * k : ℝ)) (b := 2 * η)
      hs1 zero_lt_one (by positivity)
  have hIoi : IntegrableOn (fun u : ℝ ↦ |u| ^ (2 * k) * Real.exp (-2 * η * |u|))
      (Set.Ioi 0) volume := by
    refine hpos.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hu, Real.rpow_one, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    ring_nf
  have hIic : IntegrableOn (fun u : ℝ ↦ |u| ^ (2 * k) * Real.exp (-2 * η * |u|))
      (Set.Iic 0) volume := by
    have hIci : IntegrableOn (fun u : ℝ ↦ |u| ^ (2 * k) * Real.exp (-2 * η * |u|))
        (Set.Ici 0) volume := (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
    have hneg := hIci.comp_neg
    have hpre : (-Set.Ici (0 : ℝ)) = Set.Iic 0 := by
      ext u; simp [Set.mem_Iic]
    rw [hpre] at hneg
    exact hneg.congr_fun (fun u _ ↦ by simp) measurableSet_Iic
  have hunion : (Set.Iic (0 : ℝ)) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hIic.union hIoi

/-- For any real $p > 1$, $u \mapsto (1 + u^2)^{-p/2}$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_one_add_sq_rpow_neg {p : ℝ} (hp : 1 < p) :
    Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(p / 2))) volume := by
  have hcont : Continuous (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(p / 2))) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun u ↦ Or.inl (one_add_sq_pos u).ne'
  have hIcc : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(p / 2))) (Set.Icc (-1) 1) volume :=
    hcont.integrableOn_Icc
  have hIoi : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(p / 2))) (Set.Ioi 1) volume := by
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-p)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (one_add_sq_pos u).le _)]
    calc (1 + u ^ 2) ^ (-(p / 2))
        ≤ (u ^ 2) ^ (-(p / 2)) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu0) (by linarith) (by linarith)
      _ = u ^ (-p) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]
          congr 1; push_cast; ring
  have hIio : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(p / 2))) (Set.Iio (-1)) volume := by
    have hneg := hIoi.comp_neg
    refine (hneg.congr_fun (fun u _ ↦ by simp) (by measurability)).mono_set ?_
    intro u hu
    change 1 < -u
    linarith [Set.mem_Iio.mp hu]
  have huniv : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1) ∪ Set.Ioi 1 = Set.univ := by
    ext u; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge u (-1) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt u 1 with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr h'
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hIcc).union hIoi

/-- For $k \in \mathbb{N}$ and $s \in \mathbb{R}$ with $2k + 1 < s$,
$u \mapsto u^{2k} (1 + u^2)^{-s/2}$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_pow_mul_one_add_sq_rpow_neg {k : ℕ} {s : ℝ} (hks : (2 * k + 1 : ℝ) < s) :
    Integrable (fun u : ℝ ↦ u ^ (2 * k) * (1 + u ^ 2) ^ (-(s / 2))) volume := by
  have hp : 1 < s - 2 * k := by linarith
  have hdom := integrable_one_add_sq_rpow_neg hp
  have hcont : Continuous (fun u : ℝ ↦ u ^ (2 * k) * (1 + u ^ 2) ^ (-(s / 2))) :=
    (continuous_id.pow (2 * k)).mul
      ((continuous_const.add (continuous_id.pow 2)).rpow_const
        fun u ↦ Or.inl (one_add_sq_pos u).ne')
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hpow : 0 ≤ u ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg hu2 k
  rw [Real.norm_of_nonneg (mul_nonneg hpow (Real.rpow_nonneg (one_add_sq_pos u).le _))]
  have hle : u ^ (2 * k) ≤ (1 + u ^ 2) ^ (k : ℝ) := by
    rw [Real.rpow_natCast, pow_mul]
    exact pow_le_pow_left₀ hu2 (by linarith) k
  calc u ^ (2 * k) * (1 + u ^ 2) ^ (-(s / 2))
      ≤ (1 + u ^ 2) ^ (k : ℝ) * (1 + u ^ 2) ^ (-(s / 2)) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (one_add_sq_pos u).le _)
    _ = (1 + u ^ 2) ^ (-((s - 2 * k) / 2)) := by
        rw [← Real.rpow_add (one_add_sq_pos u)]
        congr 1; ring

/-- Square-integrability of the weighted interior derivative evaluation kernel
$u \mapsto u^k e^{zu} / \sqrt{w_{[a,b],s}^{\mathbb{R}}(u)}$ for $z$ in the open strip
$a < \mathrm{Re}\,z < b$, $s \ge 0$, and any $k \in \mathbb{N}$. -/
theorem memLp_interiorKernel {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (ha : a < z.re) (hb : z.re < b) (k : ℕ) :
    MemLp (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) volume := by
    refine (((Complex.continuous_ofReal.pow k).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul ?_).aestronglyMeasurable
    exact Complex.continuous_ofReal.comp
      (((continuous_stripWeight a b s).sqrt).inv₀ fun u ↦
        (Real.sqrt_pos.mpr (stripWeight_pos a b s u)).ne')
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  set δ := min (z.re - a) (b - z.re)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hdom := integrable_abs_pow_mul_exp_neg_abs hδ k
  refine hdom.mono' (hmeas.norm.pow 2) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hwpos : 0 < stripWeight a b s u := stripWeight_pos a b s u
  have hnorm_sq : ‖(u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)‖ ^ 2 =
      |u| ^ (2 * k) * (Real.exp (2 * z.re * u) / stripWeight a b s u) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt hwpos.le, ← pow_mul, mul_comm k 2,
      ← Real.exp_nat_mul]
    have hre : (z * (u : ℂ)).re = z.re * u := by simp
    rw [hre, show ((2 : ℕ) : ℝ) * (z.re * u) = 2 * z.re * u by push_cast; ring, div_eq_mul_inv,
      mul_assoc]
    rfl
  rw [hnorm_sq]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg u) _)
  rw [stripWeight_def]
  have h1 : 1 ≤ (1 + u ^ 2) ^ (s / 2) :=
    Real.one_le_rpow (by linarith [sq_nonneg u]) (by linarith)
  have hmax_pos : 0 < max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) :=
    lt_max_of_lt_left (Real.exp_pos _)
  have hdiv : Real.exp (2 * z.re * u) /
      (max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) * (1 + u ^ 2) ^ (s / 2)) ≤
      Real.exp (2 * z.re * u) / max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) := by
    rw [div_le_div_iff₀ (mul_pos hmax_pos (Real.rpow_pos_of_pos (one_add_sq_pos u) _)) hmax_pos]
    have hmul : max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) ≤
        max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) * (1 + u ^ 2) ^ (s / 2) :=
      le_mul_of_one_le_right hmax_pos.le h1
    exact mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
  exact hdiv.trans (exp_two_mul_div_max_le_exp_neg_abs a b z.re u)

/-- Square-integrability of the weighted boundary derivative evaluation kernel
$u \mapsto u^k e^{zu} / \sqrt{w_{[a,b],s}^{\mathbb{R}}(u)}$ for any $z \in \mathbb{C}$ with
$\mathrm{Re}\,z \in [a, b]$ and $2k + 1 < s$ (Corollary 9.2.2.12(2)). -/
theorem memLp_boundaryKernel {a b s : ℝ} {z : ℂ} (hz : z.re ∈ Set.Icc a b)
    {k : ℕ} (hks : (2 * k + 1 : ℝ) < s) :
    MemLp (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) volume := by
    refine (((Complex.continuous_ofReal.pow k).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul ?_).aestronglyMeasurable
    exact Complex.continuous_ofReal.comp
      (((continuous_stripWeight a b s).sqrt).inv₀ fun u ↦
        (Real.sqrt_pos.mpr (stripWeight_pos a b s u)).ne')
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom := integrable_pow_mul_one_add_sq_rpow_neg hks
  refine hdom.mono' (hmeas.norm.pow 2) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hwpos : 0 < stripWeight a b s u := stripWeight_pos a b s u
  have hnorm_sq : ‖(u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)‖ ^ 2 =
      u ^ (2 * k) * (Real.exp (2 * z.re * u) / stripWeight a b s u) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt hwpos.le, ← pow_mul, mul_comm k 2,
      pow_mul, Real.norm_eq_abs, sq_abs, ← pow_mul, ← Real.exp_nat_mul]
    have hre : (z * (u : ℂ)).re = z.re * u := by simp
    rw [hre, show ((2 : ℕ) : ℝ) * (z.re * u) = 2 * z.re * u by push_cast; ring, div_eq_mul_inv,
      mul_assoc]
  rw [hnorm_sq]
  have hu2k : 0 ≤ u ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k
  refine mul_le_mul_of_nonneg_left ?_ hu2k
  rw [stripWeight_def, div_eq_mul_inv, mul_inv, ← mul_assoc,
    ← Real.rpow_neg (one_add_sq_pos u).le]
  have hle : Real.exp (2 * z.re * u) *
      (max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (lt_max_of_lt_left (Real.exp_pos _))]
    exact exp_two_mul_le_max_of_mem_Icc hz u
  exact mul_le_of_le_one_left (Real.rpow_nonneg (one_add_sq_pos u).le _) hle

end KernelIntegrability

/-! ### Holomorphic 1D strip Mellin–Laplace transform and continuous evaluation functionals -/

section StripMellin

/-- The $k$-th formal derivative of the 1D logarithmic Mellin–Laplace transform on
$\mathrm{StripL2}(a, b, s)$:
$$\mathcal{M}_1^{(k)}(f)(z) = \int_{-\infty}^{\infty} f(u)\,u^k\,e^{zu}\,du.$$ -/
def stripMellinDeriv {a b s : ℝ} (k : ℕ) (f : StripL2 a b s) (z : ℂ) : ℂ :=
  ∫ u : ℝ, (f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ))

/-- Definitional unfolding of `stripMellinDeriv`. -/
theorem stripMellinDeriv_def {a b s : ℝ} (k : ℕ) (f : StripL2 a b s) (z : ℂ) :
    stripMellinDeriv k f z =
      ∫ u : ℝ, (f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) := rfl

/-- The 1D logarithmic Mellin–Laplace transform
$\mathcal{M}_1(f)(z) = \int_{\mathbb{R}} f(u)\,e^{zu}\,du$. -/
def stripMellin {a b s : ℝ} (f : StripL2 a b s) (z : ℂ) : ℂ :=
  stripMellinDeriv 0 f z

theorem stripMellin_def {a b s : ℝ} (f : StripL2 a b s) (z : ℂ) :
    stripMellin f z = ∫ u : ℝ, (f : ℝ → ℂ) u * Complex.exp (z * (u : ℂ)) := by
  simp [stripMellin, stripMellinDeriv]

/-- Integrability of the $k$-th derivative integrand at any interior point $z$ with
$a < \mathrm{Re}\,z < b$ and $s \ge 0$. -/
theorem integrable_stripMellinDeriv_interior {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (ha : a < z.re) (hb : z.re < b) (k : ℕ) (f : StripL2 a b s) :
    Integrable (fun u : ℝ ↦ (f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ))) volume := by
  have hker := memLp_interiorKernel hs ha hb k
  have hf := Lp.memLp (stripWeightEquiv a b s f)
  have hint := hf.integrable_mul hker
  refine hint.congr ?_
  filter_upwards [coeFn_stripWeightEquiv a b s f] with u hu
  change (stripWeightEquiv a b s f : ℝ → ℂ) u *
      ((u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
        ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) = _
  rw [hu, Complex.real_smul, Complex.ofReal_inv]
  have hne : ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (stripWeight_pos a b s u)).ne'
  calc ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) * (f : ℝ → ℂ) u *
        ((u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
          ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ)⁻¹)
      = (((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) *
          ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ)⁻¹) *
          ((f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ))) := by ring
    _ = (f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) := by
        rw [mul_inv_cancel₀ hne, one_mul]

/-- Integrability of the $k$-th derivative integrand at any closed-strip point $z$ with
$\mathrm{Re}\,z \in [a, b]$ and $2k + 1 < s$ (Corollary 9.2.2.12(2)). -/
theorem integrable_stripMellinDeriv_boundary {a b s : ℝ} {z : ℂ}
    (hz : z.re ∈ Set.Icc a b) {k : ℕ} (hks : (2 * k + 1 : ℝ) < s) (f : StripL2 a b s) :
    Integrable (fun u : ℝ ↦ (f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ))) volume := by
  have hker := memLp_boundaryKernel hz hks
  have hf := Lp.memLp (stripWeightEquiv a b s f)
  have hint := hf.integrable_mul hker
  refine hint.congr ?_
  filter_upwards [coeFn_stripWeightEquiv a b s f] with u hu
  change (stripWeightEquiv a b s f : ℝ → ℂ) u *
      ((u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
        ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) = _
  rw [hu, Complex.real_smul, Complex.ofReal_inv]
  have hne : ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (stripWeight_pos a b s u)).ne'
  calc ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) * (f : ℝ → ℂ) u *
        ((u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
          ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ)⁻¹)
      = (((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) *
          ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ)⁻¹) *
          ((f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ))) := by ring
    _ = (f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) := by
        rw [mul_inv_cancel₀ hne, one_mul]

/-- Explicit $L^2$ Cauchy–Schwarz norm bound for `stripMellinDeriv k f z` whenever the weighted
kernel lies in $L^2(\mathbb{R})$. -/
theorem norm_stripMellinDeriv_le {a b s : ℝ} {z : ℂ} {k : ℕ}
    (hker : MemLp (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) 2 volume)
    (f : StripL2 a b s) :
    ‖stripMellinDeriv k f z‖ ≤ ‖hker.toLp _‖ * ‖f‖ := by
  have hker_conj : MemLp (fun u : ℝ ↦ star ((u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ))) 2 volume := by
    have hcont : Continuous (fun w : ℂ ↦ star w) := continuous_star
    exact (hker.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap)
  have heq : stripMellinDeriv k f z =
      ⟪hker_conj.toLp _, stripWeightEquiv a b s f⟫_ℂ := by
    rw [stripMellinDeriv, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hker_conj.coeFn_toLp, coeFn_stripWeightEquiv a b s f] with u h1 h3
    rw [h1, h3, RCLike.inner_apply, Complex.real_smul]
    change (f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) =
      ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) * (f : ℝ → ℂ) u *
        star (star ((u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
          ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)))
    rw [star_star]
    have hne : ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (stripWeight_pos a b s u)).ne'
    rw [Complex.ofReal_inv]
    calc (f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ))
        = (((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) *
            ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ)⁻¹) *
            ((f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ))) := by
          rw [mul_inv_cancel₀ hne, one_mul]
      _ = ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) * (f : ℝ → ℂ) u *
            ((u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
              ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ)⁻¹) := by ring
  rw [heq]
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 : ‖hker_conj.toLp _‖ = ‖hker.toLp _‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae hker_conj.coeFn_toLp, eLpNorm_congr_ae hker.coeFn_toLp]
    exact eLpNorm_congr_norm_ae hker_conj.aestronglyMeasurable hker.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ norm_star _)
  have h2 : ‖stripWeightEquiv a b s f‖ = ‖f‖ := (stripWeightEquiv a b s).norm_map f
  rw [h1, h2]

/-- **Continuous interior point-evaluation and derivative functional**
$\delta_z^{(k)} \circ \mathcal{M}_1 : \mathrm{StripL2}(a, b, s) \toL[\mathbb{C}] \mathbb{C}$
for every interior point $z \in \mathbb{C}_{(a,b)}$, $s \ge 0$, and $k \in \mathbb{N}$
(1D core of Corollary 9.2.2.12(1)). -/
def stripMellinDerivCLM {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ} (ha : a < z.re) (hb : z.re < b)
    (k : ℕ) : StripL2 a b s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ stripMellinDeriv k f z
      map_add' := fun f g ↦ by
        rw [stripMellinDeriv, stripMellinDeriv, stripMellinDeriv,
          ← integral_add (integrable_stripMellinDeriv_interior hs ha hb k f)
            (integrable_stripMellinDeriv_interior hs ha hb k g)]
        refine integral_congr_ae ?_
        filter_upwards [ae_stripMeasure_iff.mp (Lp.coeFn_add f g)] with u hu
        rw [hu, Pi.add_apply]; ring
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, stripMellinDeriv, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_stripMeasure_iff.mp (Lp.coeFn_smul c f)] with u hu
        rw [hu, Pi.smul_apply, smul_eq_mul]; ring }
    ‖(memLp_interiorKernel hs ha hb k).toLp _‖
    (fun f ↦ norm_stripMellinDeriv_le (memLp_interiorKernel hs ha hb k) f)

@[simp]
theorem stripMellinDerivCLM_apply {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (ha : a < z.re) (hb : z.re < b) (k : ℕ) (f : StripL2 a b s) :
    stripMellinDerivCLM hs ha hb k f = stripMellinDeriv k f z := rfl

/-- **Continuous boundary point-evaluation and derivative functional**
$\delta_z^{(k)} \circ \mathcal{M}_1 : \mathrm{StripL2}(a, b, s) \toL[\mathbb{C}] \mathbb{C}$
for every point $z \in \mathbb{C}_{[a,b]}$ (including the boundary $\mathrm{Re}\,z \in \{a, b\}$)
and every $k \in \mathbb{N}$ with $2k + 1 < s$ (1D core of Corollary 9.2.2.12(2)). -/
def stripMellinBoundaryDerivCLM {a b s : ℝ} {z : ℂ} (hz : z.re ∈ Set.Icc a b)
    {k : ℕ} (hks : (2 * k + 1 : ℝ) < s) : StripL2 a b s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ stripMellinDeriv k f z
      map_add' := fun f g ↦ by
        rw [stripMellinDeriv, stripMellinDeriv, stripMellinDeriv,
          ← integral_add (integrable_stripMellinDeriv_boundary hz hks f)
            (integrable_stripMellinDeriv_boundary hz hks g)]
        refine integral_congr_ae ?_
        filter_upwards [ae_stripMeasure_iff.mp (Lp.coeFn_add f g)] with u hu
        rw [hu, Pi.add_apply]; ring
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, stripMellinDeriv, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_stripMeasure_iff.mp (Lp.coeFn_smul c f)] with u hu
        rw [hu, Pi.smul_apply, smul_eq_mul]; ring }
    ‖(memLp_boundaryKernel hz hks).toLp _‖
    (fun f ↦ norm_stripMellinDeriv_le (memLp_boundaryKernel hz hks) f)

@[simp]
theorem stripMellinBoundaryDerivCLM_apply {a b s : ℝ} {z : ℂ}
    (hz : z.re ∈ Set.Icc a b) {k : ℕ} (hks : (2 * k + 1 : ℝ) < s) (f : StripL2 a b s) :
    stripMellinBoundaryDerivCLM hz hks f = stripMellinDeriv k f z := rfl

/-- **Complex differentiation under the integral sign**: for $s \ge 0$,
$f \in \mathrm{StripL2}(a, b, s)$, and $z$ in the open strip $a < \mathrm{Re}\,z < b$,
`stripMellinDeriv k f` has complex derivative `stripMellinDeriv (k + 1) f z` at `z`. -/
theorem hasDerivAt_stripMellinDeriv {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (ha : a < z.re) (hb : z.re < b) (k : ℕ) (f : StripL2 a b s) :
    HasDerivAt (stripMellinDeriv k f) (stripMellinDeriv (k + 1) f z) z := by
  set ε := min (z.re - a) (b - z.re) / 2
  have hε : 0 < ε := by positivity
  have hεa : a < z.re - ε := by
    have : ε ≤ (z.re - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    linarith
  have hεb : z.re + ε < b := by
    have : ε ≤ (b - z.re) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    linarith
  let F : ℂ → ℝ → ℂ := fun w u ↦ (f : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (w * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w u ↦ (f : ℝ → ℂ) u * (u : ℂ) ^ (k + 1) * Complex.exp (w * (u : ℂ))
  let bound : ℝ → ℝ := fun u ↦
    ‖(f : ℝ → ℂ) u‖ * |u| ^ (k + 1) *
      (Real.exp ((z.re - ε) * u) + Real.exp ((z.re + ε) * u))
  have hbound_int : Integrable bound volume := by
    have h1 := (integrable_stripMellinDeriv_interior hs (z := ((z.re - ε : ℝ) : ℂ))
      (by simpa) (by simp; linarith) (k + 1) f).norm
    have h2 := (integrable_stripMellinDeriv_interior hs (z := ((z.re + ε : ℝ) : ℂ))
      (by simp; linarith) (by simpa) (k + 1) f).norm
    refine (h1.add h2).congr (ae_of_all _ fun u ↦ ?_)
    simp only [bound, Pi.add_apply, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp,
      Complex.ofReal_re, mul_re, Complex.ofReal_im, mul_zero, sub_zero, Real.norm_eq_abs]
    ring
  have hf_meas : AEStronglyMeasurable (f : ℝ → ℂ) volume :=
    (Lp.aestronglyMeasurable f).mono_ac (volume_ac_stripMeasure a b s)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds z hε)
    (Eventually.of_forall fun w ↦
      (hf_meas.mul (Complex.continuous_ofReal.pow k).aestronglyMeasurable).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    (integrable_stripMellinDeriv_interior hs ha hb k f)
    ((hf_meas.mul (Complex.continuous_ofReal.pow (k + 1)).aestronglyMeasurable).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    (ae_of_all _ fun u w hw ↦ by
      have hdist : |w.re - z.re| < ε := by
        have h1 : ‖w - z‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        exact (Complex.abs_re_le_norm (w - z)).trans_lt (by simpa using h1)
      have hre1 : z.re - ε ≤ w.re := by linarith [(abs_lt.mp hdist).1]
      have hre2 : w.re ≤ z.re + ε := by linarith [(abs_lt.mp hdist).2]
      simp only [F', bound, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp,
        mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg _) _))
      rcases le_or_gt 0 u with hu | hu
      · exact (Real.exp_le_exp.mpr (by nlinarith)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
      · exact (Real.exp_le_exp.mpr (by nlinarith)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le))
    hbound_int
    (ae_of_all _ fun u w _ ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * (u : ℂ)))
          (Complex.exp (w * (u : ℂ)) * (u : ℂ)) w := by
        simpa [one_mul] using ((hasDerivAt_id w).mul_const (u : ℂ)).cexp
      have hd2 := hd.const_mul ((f : ℝ → ℂ) u * (u : ℂ) ^ k)
      convert hd2 using 1
      simp only [F', pow_succ]
      ring)
  exact hres.2

/-- **Iterated complex derivative formula**: for $s \ge 0$, $f \in \mathrm{StripL2}(a, b, s)$,
$k \in \mathbb{N}$, and $z$ in the open strip $a < \mathrm{Re}\,z < b$,
$$\frac{d^k}{dz^k}\mathcal{M}_1(f)(z) = \int_{-\infty}^{\infty} f(u)\,u^k\,e^{zu}\,du.$$ -/
theorem iteratedDeriv_stripMellin_eq {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (ha : a < z.re) (hb : z.re < b) (k : ℕ) (f : StripL2 a b s) :
    iteratedDeriv k (stripMellin f) z = stripMellinDeriv k f z := by
  induction k generalizing z with
  | zero => simp [stripMellin]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | a < w.re ∧ w.re < b} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have heq : iteratedDeriv k (stripMellin f) =ᶠ[𝓝 z] stripMellinDeriv k f := by
      filter_upwards [hopen.mem_nhds ⟨ha, hb⟩] with w hw
      exact ih hw.1 hw.2
    rw [heq.deriv_eq]
    exact (hasDerivAt_stripMellinDeriv hs ha hb k f).deriv

/-- $\mathcal{M}_1(f)$ is holomorphic on the open vertical strip
$\{z \in \mathbb{C} \mid a < \mathrm{Re}\,z < b\}$. -/
theorem differentiableOn_stripMellin {a b s : ℝ} (hs : 0 ≤ s) (f : StripL2 a b s) :
    DifferentiableOn ℂ (stripMellin f) {z : ℂ | a < z.re ∧ z.re < b} := fun _ hz ↦
  (hasDerivAt_stripMellinDeriv hs hz.1 hz.2 0 f).differentiableAt.differentiableWithinAt

end StripMellin

/-! ### Linewise Mellin–Plancherel operator on vertical lines $\mathrm{Re}\,z = \sigma$ -/

section VerticalPlancherel

/-- Exponential-pullback embedding of $\mathrm{StripL2}(a, b, s)$ into unweighted $L^2(\mathbb{R})$
at a vertical abscissa $\sigma \in [a, b]$ (for $s \ge 0$), sending
$f \mapsto (u \mapsto e^{\sigma u} f(u))$. -/
theorem memLp_exp_mul_of_stripL2 {a b s σ : ℝ} (hs : 0 ≤ s) (hσ : σ ∈ Set.Icc a b)
    (f : StripL2 a b s) :
    MemLp (fun u : ℝ ↦ ((Real.exp (σ * u) : ℝ) : ℂ) * (f : ℝ → ℂ) u) 2 volume := by
  have hf_meas : AEStronglyMeasurable (f : ℝ → ℂ) volume :=
    (Lp.aestronglyMeasurable f).mono_ac (volume_ac_stripMeasure a b s)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ ((Real.exp (σ * u) : ℝ) : ℂ) * (f : ℝ → ℂ) u) volume :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
      hf_meas
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hf2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (stripWeightEquiv a b s f))).mp (Lp.memLp (stripWeightEquiv a b s f))
  refine hf2.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [coeFn_stripWeightEquiv a b s f] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg _), hu, norm_mul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, Real.sq_sqrt (stripWeight_nonneg a b s u), ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [stripWeight_def, show ((2 : ℕ) : ℝ) * (σ * u) = 2 * σ * u by push_cast; ring]
  have h1 : 1 ≤ (1 + u ^ 2) ^ (s / 2) :=
    Real.one_le_rpow (by linarith [sq_nonneg u]) (by linarith)
  exact (exp_two_mul_le_max_of_mem_Icc hσ u).trans
    (le_mul_of_one_le_right (le_max_of_le_left (Real.exp_pos _).le) h1)

/-- Continuous linear map $E_\sigma : \mathrm{StripL2}(a, b, s) \toL[\mathbb{C}] L^2(\mathbb{R})$
sending $f \mapsto (u \mapsto e^{\sigma u} f(u))$, of operator norm at most $1$. -/
def stripExpShiftCLM {a b s : ℝ} (hs : 0 ≤ s) {σ : ℝ} (hσ : σ ∈ Set.Icc a b) :
    StripL2 a b s →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_exp_mul_of_stripL2 hs hσ f).toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_exp_mul_of_stripL2 hs hσ (f + g)),
          Lp.coeFn_add ((memLp_exp_mul_of_stripL2 hs hσ f).toLp _)
            ((memLp_exp_mul_of_stripL2 hs hσ g).toLp _),
          MemLp.coeFn_toLp (memLp_exp_mul_of_stripL2 hs hσ f),
          MemLp.coeFn_toLp (memLp_exp_mul_of_stripL2 hs hσ g),
          ae_stripMeasure_iff.mp (Lp.coeFn_add f g)] with u h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_exp_mul_of_stripL2 hs hσ (c • f)),
          Lp.coeFn_smul c ((memLp_exp_mul_of_stripL2 hs hσ f).toLp _),
          MemLp.coeFn_toLp (memLp_exp_mul_of_stripL2 hs hσ f),
          ae_stripMeasure_iff.mp (Lp.coeFn_smul c f)] with u h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    1 (fun f ↦ by
      change ‖(memLp_exp_mul_of_stripL2 hs hσ f).toLp _‖ ≤ 1 * ‖f‖
      rw [one_mul, ← (stripWeightEquiv a b s).norm_map f, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_exp_mul_of_stripL2 hs hσ f)),
        eLpNorm_congr_ae (coeFn_stripWeightEquiv a b s f)]
      refine eLpNorm_mono
        (memLp_exp_mul_of_stripL2 hs hσ f).aestronglyMeasurable
        fun u ↦ ?_
      rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Real.sqrt_sq (Real.exp_pos (σ * u)).le]
      refine Real.sqrt_le_sqrt ?_
      rw [sq, ← Real.exp_add, show σ * u + σ * u = 2 * σ * u by ring, stripWeight_def]
      have h1 : 1 ≤ (1 + u ^ 2) ^ (s / 2) :=
        Real.one_le_rpow (by linarith [sq_nonneg u]) (by linarith)
      exact (exp_two_mul_le_max_of_mem_Icc hσ u).trans
        (le_mul_of_one_le_right (le_max_of_le_left (Real.exp_pos _).le) h1))

/-- Almost-everywhere evaluation of `stripExpShiftCLM`. -/
theorem coeFn_stripExpShiftCLM {a b s : ℝ} (hs : 0 ≤ s) {σ : ℝ} (hσ : σ ∈ Set.Icc a b)
    (f : StripL2 a b s) :
    (stripExpShiftCLM hs hσ f : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ ((Real.exp (σ * u) : ℝ) : ℂ) * (f : ℝ → ℂ) u :=
  MemLp.coeFn_toLp (memLp_exp_mul_of_stripL2 hs hσ f)

/-- Reflection isometry $f(u) \mapsto f(-u)$ on $L^2(\mathbb{R}, \mathbb{C})$. -/
def reflectL2Equiv : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
    (Measure.measurePreserving_neg volume) (ae_of_all _ fun u ↦ neg_neg u)

/-- **Vertical-line Mellin–Plancherel operator** on $\mathrm{StripL2}(a, b, s)$ at abscissa
$\sigma \in [a, b]$: sends $f \in \mathrm{StripL2}(a, b, s)$ to its $L^2$-boundary trace along
$\sigma + i\mathbb{R}$ in $L^2(\mathbb{R}, \nu_{\mathrm{M}})$
(with $\nu_{\mathrm{M}} = (2\pi)^{-1}\,dy$). -/
def stripMellinLine {a b s : ℝ} (hs : 0 ≤ s) {σ : ℝ} (hσ : σ ∈ Set.Icc a b) :
    StripL2 a b s →L[ℂ] Lp ℂ 2 mellinVerticalMeasure :=
  ((mellinVerticalScaleL2ₗᵢ ℂ).toLinearIsometry.toContinuousLinearMap.comp
    ((Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.comp
      (reflectL2Equiv.toLinearIsometry.toContinuousLinearMap))).comp
    (stripExpShiftCLM hs hσ)

/-- **Exact Plancherel norm identity on each vertical line $\mathrm{Re}\,z = \sigma \in [a, b]$**:
$$\|\mathcal{M}_1(f)(\sigma + i\cdot)\|_{L^2(\nu_{\mathrm{M}})}^2
  = \int_{-\infty}^{\infty} |f(u)|^2\,e^{2\sigma u}\,du.$$ -/
theorem norm_stripMellinLine_sq {a b s : ℝ} (hs : 0 ≤ s) {σ : ℝ} (hσ : σ ∈ Set.Icc a b)
    (f : StripL2 a b s) :
    ‖stripMellinLine hs hσ f‖ ^ 2 =
      ∫ u : ℝ, ‖(f : ℝ → ℂ) u‖ ^ 2 * Real.exp (2 * σ * u) := by
  have hnorm : ‖stripMellinLine hs hσ f‖ = ‖stripExpShiftCLM hs hσ f‖ := by
    simp only [stripMellinLine, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map]
  rw [hnorm]
  have hsq : ‖stripExpShiftCLM hs hσ f‖ ^ 2 =
      ∫ u : ℝ, ‖(stripExpShiftCLM hs hσ f : ℝ → ℂ) u‖ ^ 2 := by
    have h := L2.inner_def (𝕜 := ℂ) (stripExpShiftCLM hs hσ f) (stripExpShiftCLM hs hσ f)
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
    have h1 : (fun u : ℝ ↦ ⟪(stripExpShiftCLM hs hσ f : ℝ → ℂ) u,
        (stripExpShiftCLM hs hσ f : ℝ → ℂ) u⟫_ℂ) =
        fun u : ℝ ↦ ((‖(stripExpShiftCLM hs hσ f : ℝ → ℂ) u‖ ^ 2 : ℝ) : ℂ) := by
      ext u
      simp
    rw [h1, integral_complex_ofReal] at h
    have hre := congrArg Complex.re h
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  rw [hsq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stripExpShiftCLM hs hσ f] with u hu
  rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (σ * u) = 2 * σ * u by push_cast; ring, mul_comm]

/-- For every interior abscissa $\sigma \in (a, b)$ and $s \ge 0$, the vertical-line
Mellin–Plancherel trace `stripMellinLine hs hσ f` agrees almost everywhere with the holomorphic
function `y ↦ stripMellin f (σ + y * I)`. -/
theorem coeFn_stripMellinLine_eq_stripMellin {a b s : ℝ} (hs : 0 ≤ s) {σ : ℝ}
    (ha : a < σ) (hb : σ < b) (f : StripL2 a b s) :
    (stripMellinLine hs ⟨ha.le, hb.le⟩ f : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ stripMellin f ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  have hσ : σ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  set g : ℝ → ℂ := fun u ↦ ((Real.exp (σ * (-u)) : ℝ) : ℂ) * (f : ℝ → ℂ) (-u)
  have hg_int : Integrable g volume := by
    have hint := integrable_stripMellinDeriv_interior hs (z := (σ : ℂ)) (by simpa) (by simpa) 0 f
    have hneg := hint.comp_neg
    refine hneg.congr (ae_of_all _ fun u ↦ ?_)
    simp only [g, pow_zero, mul_one, ← Complex.ofReal_mul, Complex.ofReal_exp]
    ring
  have hg_L2 : MemLp g 2 volume :=
    (memLp_exp_mul_of_stripL2 hs hσ f).comp_measurePreserving (Measure.measurePreserving_neg volume)
  have href : reflectL2Equiv (stripExpShiftCLM hs hσ f) = hg_L2.toLp g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
        (Measure.measurePreserving_neg volume) (ae_of_all _ fun u ↦ neg_neg u)
        (stripExpShiftCLM hs hσ f),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
        (coeFn_stripExpShiftCLM hs hσ f),
      hg_L2.coeFn_toLp] with u h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    exact h1.trans (h2.trans h3.symm)
  have hfour : (Lp.fourierTransformₗᵢ ℝ ℂ (hg_L2.toLp g) : ℝ → ℂ) =ᵐ[volume] 𝓕 g :=
    hg_int.coeFn_fourier_toLp hg_L2
  have hscale := coeFn_mellinVerticalScaleL2ₗᵢ
    (Lp.fourierTransformₗᵢ ℝ ℂ (reflectL2Equiv (stripExpShiftCLM hs hσ f)))
  rw [href] at hscale
  have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ y / (2 * Real.pi)) volume volume := by
    refine ⟨(continuous_id.div_const _).measurable.aemeasurable, ?_⟩
    rw [show (fun y : ℝ ↦ y / (2 * Real.pi)) = fun y : ℝ ↦ (2 * Real.pi)⁻¹ • y by
      ext y; simp [div_eq_mul_inv, mul_comm],
      Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne')]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  filter_upwards [hscale, hqmp.ae_eq_comp hfour] with y hy1 hy2
  dsimp only [Function.comp_apply] at hy2
  change (mellinVerticalScaleL2ₗᵢ ℂ
    (Lp.fourierTransformₗᵢ ℝ ℂ (reflectL2Equiv (stripExpShiftCLM hs hσ f))) : ℝ → ℂ) y = _
  rw [href, hy1, hy2, Real.fourier_eq, stripMellin_def, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [g, Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, neg_neg,
    RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * -(((y / (2 * Real.pi) : ℝ) : ℂ) * -(u : ℂ)) *
      Complex.I) * ((Real.exp (σ * u) : ℝ) : ℂ) =
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hpi]
    ring
  calc Complex.exp (2 * (Real.pi : ℂ) * -(((y / (2 * Real.pi) : ℝ) : ℂ) * -(u : ℂ)) * Complex.I) *
        (((Real.exp (σ * u) : ℝ) : ℂ) * (f : ℝ → ℂ) u)
      = (Complex.exp (2 * (Real.pi : ℂ) * -(((y / (2 * Real.pi) : ℝ) : ℂ) * -(u : ℂ)) *
          Complex.I) * ((Real.exp (σ * u) : ℝ) : ℂ)) * (f : ℝ → ℂ) u := by ring
    _ = (f : ℝ → ℂ) u * Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) := by
        rw [hexp, mul_comm]

/-- **Injectivity of the 1D strip Mellin–Laplace transform**: if `stripMellin f z = 0` for all
$z$ on an interior vertical line $\sigma + i\mathbb{R}$ ($a < \sigma < b$), then $f = 0$ in
$\mathrm{StripL2}(a, b, s)$. -/
theorem eq_zero_of_stripMellin_vertical_eq_zero {a b s : ℝ} (hs : 0 ≤ s) {σ : ℝ}
    (ha : a < σ) (hb : σ < b) {f : StripL2 a b s}
    (hzero : ∀ y : ℝ, stripMellin f ((σ : ℂ) + (y : ℂ) * Complex.I) = 0) :
    f = 0 := by
  have hline : stripMellinLine hs ⟨ha.le, hb.le⟩ f = 0 := by
    apply Lp.ext
    filter_upwards [ae_mellinVerticalMeasure_iff.mpr
        (coeFn_stripMellinLine_eq_stripMellin hs ha hb f),
      Lp.coeFn_zero ℂ 2 mellinVerticalMeasure] with y hy hz
    rw [hy, hz, hzero y]; rfl
  have hnorm : ‖stripMellinLine hs ⟨ha.le, hb.le⟩ f‖ ^ 2 = 0 := by simp [hline]
  rw [norm_stripMellinLine_sq hs ⟨ha.le, hb.le⟩ f] at hnorm
  have hint : Integrable (fun u : ℝ ↦ ‖(f : ℝ → ℂ) u‖ ^ 2 * Real.exp (2 * σ * u)) volume := by
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
      (stripExpShiftCLM hs ⟨ha.le, hb.le⟩ f))).mp
      (Lp.memLp (stripExpShiftCLM hs ⟨ha.le, hb.le⟩ f))
    refine h.congr ?_
    filter_upwards [coeFn_stripExpShiftCLM hs ⟨ha.le, hb.le⟩ f] with u hu
    rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (σ * u) = 2 * σ * u by push_cast; ring, mul_comm]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun u ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hint).mp hnorm
  apply Lp.ext
  refine ae_stripMeasure_iff.mpr ?_
  filter_upwards [hae, ae_stripMeasure_iff.mp (Lp.coeFn_zero ℂ 2 (stripMeasure a b s))]
    with u hu hz
  rw [hz]
  have hsq : ‖(f : ℝ → ℂ) u‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hu with h | h
    · exact h
    · exact absurd h (Real.exp_pos _).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end VerticalPlancherel

/-! ### Indicator cutoff projections and Paley–Wiener entire growth bound -/

section IndicatorProjections

/-- Multiplication by the indicator of a measurable set $E \subseteq \mathbb{R}$ as a continuous
linear projection on $\mathrm{StripL2}(a, b, s)$ of norm at most $1$. -/
def stripIndicatorProj {a b s : ℝ} {E : Set ℝ} (hE : MeasurableSet E) :
    StripL2 a b s →L[ℂ] StripL2 a b s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator hE.nullMeasurableSet),
          Lp.coeFn_add (((Lp.memLp f).indicator hE.nullMeasurableSet).toLp _)
            (((Lp.memLp g).indicator hE.nullMeasurableSet).toLp _),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hE.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp g).indicator hE.nullMeasurableSet),
          Lp.coeFn_add f g] with u h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hu : u ∈ E
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Set.indicator_of_mem hu, h5,
            Pi.add_apply]
        · simp [Set.indicator_of_notMem hu]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator hE.nullMeasurableSet),
          Lp.coeFn_smul c (((Lp.memLp f).indicator hE.nullMeasurableSet).toLp _),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hE.nullMeasurableSet),
          Lp.coeFn_smul c f] with u h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        by_cases hu : u ∈ E
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, h4, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hu] }
    1 (fun f ↦ by
      change ‖((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).indicator hE.nullMeasurableSet))]
      exact eLpNorm_indicator_le (f := (f : ℝ → ℂ)) hE.nullMeasurableSet)

/-- Almost-everywhere evaluation of `stripIndicatorProj`. -/
theorem coeFn_stripIndicatorProj {a b s : ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    (f : StripL2 a b s) :
    (stripIndicatorProj hE f : ℝ → ℂ) =ᵐ[stripMeasure a b s] E.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hE.nullMeasurableSet)

/-- `stripIndicatorProj hE` is idempotent: $P_E^2 = P_E$. -/
@[simp]
theorem stripIndicatorProj_idempotent {a b s : ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    (f : StripL2 a b s) :
    stripIndicatorProj hE (stripIndicatorProj hE f) = stripIndicatorProj hE f := by
  apply Lp.ext
  filter_upwards [coeFn_stripIndicatorProj hE (stripIndicatorProj hE f),
    coeFn_stripIndicatorProj hE f] with u h1 h2
  rw [h1, h2]
  by_cases hu : u ∈ E
  · rw [Set.indicator_of_mem hu, h2]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]

/-- Composition of two indicator projections is the indicator projection of the intersection. -/
theorem stripIndicatorProj_comp {a b s : ℝ} {E₁ E₂ : Set ℝ}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (f : StripL2 a b s) :
    stripIndicatorProj hE₁ (stripIndicatorProj hE₂ f) =
      stripIndicatorProj (hE₁.inter hE₂) f := by
  apply Lp.ext
  filter_upwards [coeFn_stripIndicatorProj hE₁ (stripIndicatorProj hE₂ f),
    coeFn_stripIndicatorProj hE₂ f,
    coeFn_stripIndicatorProj (hE₁.inter hE₂) f] with u h1 h2 h3
  rw [h1, h3]
  by_cases hu1 : u ∈ E₁ <;> by_cases hu2 : u ∈ E₂
  · rw [Set.indicator_of_mem hu1, h2, Set.indicator_of_mem hu2,
      Set.indicator_of_mem (Set.mem_inter hu1 hu2)]
  · rw [Set.indicator_of_mem hu1, h2, Set.indicator_of_notMem hu2,
      Set.indicator_of_notMem (fun h : u ∈ E₁ ∩ E₂ ↦ hu2 h.2)]
  · rw [Set.indicator_of_notMem hu1,
      Set.indicator_of_notMem (fun h : u ∈ E₁ ∩ E₂ ↦ hu1 h.1)]
  · rw [Set.indicator_of_notMem hu1,
      Set.indicator_of_notMem (fun h : u ∈ E₁ ∩ E₂ ↦ hu1 h.1)]

/-- **Integrability of the entire Paley–Wiener Mellin–Laplace integrand** for any function
supported in the compact logarithmic interval $[-\log R, 0]$ ($R > 1$). -/
theorem integrable_stripMellin_of_Icc {a b s R : ℝ} (f : StripL2 a b s) (z : ℂ) :
    Integrable (fun u : ℝ ↦
      (stripIndicatorProj (a := a) (b := b) (s := s)
        (measurableSet_Icc (a := -Real.log R) (b := 0)) f : ℝ → ℂ) u *
        Complex.exp (z * (u : ℂ))) volume := by
  let E : Set ℝ := Set.Icc (-Real.log R) 0
  have hE : MeasurableSet E := measurableSet_Icc
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp
        (((continuous_stripWeight a b s).sqrt).inv₀ fun u ↦
          (Real.sqrt_pos.mpr (stripWeight_pos a b s u)).ne'))
  have hker : MemLp (E.indicator fun u : ℝ ↦ Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) 2 volume := by
    rw [memLp_indicator_iff_restrict hE.nullMeasurableSet,
      memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable.restrict]
    exact (hcont.norm.pow 2).integrableOn_Icc
  have hf := Lp.memLp (stripWeightEquiv a b s (stripIndicatorProj hE f))
  refine (hf.integrable_mul hker).congr ?_
  filter_upwards [coeFn_stripWeightEquiv a b s (stripIndicatorProj hE f),
    ae_stripMeasure_iff.mp (coeFn_stripIndicatorProj hE f)] with u hu1 hu2
  change (stripWeightEquiv a b s (stripIndicatorProj hE f) : ℝ → ℂ) u *
      E.indicator (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)) *
        ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) u = _
  by_cases hu : u ∈ E
  · rw [hu1, Set.indicator_of_mem hu, Complex.real_smul, Complex.ofReal_inv]
    have hne : ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (stripWeight_pos a b s u)).ne'
    calc ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) * (stripIndicatorProj hE f : ℝ → ℂ) u *
          (Complex.exp (z * (u : ℂ)) * ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ)⁻¹)
        = (((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ) *
            ((Real.sqrt (stripWeight a b s u) : ℝ) : ℂ)⁻¹) *
            ((stripIndicatorProj hE f : ℝ → ℂ) u * Complex.exp (z * (u : ℂ))) := by ring
      _ = (stripIndicatorProj hE f : ℝ → ℂ) u * Complex.exp (z * (u : ℂ)) := by
          rw [mul_inv_cancel₀ hne, one_mul]
  · rw [hu1, Set.indicator_of_notMem hu, mul_zero, hu2, Set.indicator_of_notMem hu, zero_mul]

/-- For $R > 1$ and $f \in \mathrm{StripL2}(a, b, s)$ supported in $[-\log R, 0]$,
$\mathcal{M}_1(f)$ is an entire function on $\mathbb{C}$ (Paley–Wiener space
$\mathrm{PW}^s(\mathbb{C}_I, R)$). -/
theorem differentiable_stripMellin_of_Icc {a b s R : ℝ} (hR : 1 < R) (f : StripL2 a b s) :
    Differentiable ℂ (stripMellin (stripIndicatorProj (a := a) (b := b) (s := s)
      (measurableSet_Icc (a := -Real.log R) (b := 0)) f)) := by
  intro z₀
  let E : Set ℝ := Set.Icc (-Real.log R) 0
  have hE : MeasurableSet E := measurableSet_Icc
  let g := stripIndicatorProj (a := a) (b := b) (s := s) hE f
  let F : ℂ → ℝ → ℂ := fun w u ↦ (g : ℝ → ℂ) u * Complex.exp (w * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w u ↦ (g : ℝ → ℂ) u * (u : ℂ) * Complex.exp (w * (u : ℂ))
  have hlogR : 0 < Real.log R := Real.log_pos hR
  let Mbound : ℝ := Real.log R * Real.exp ((|z₀.re| + 1) * Real.log R)
  let bound : ℝ → ℝ := fun u ↦ Mbound * ‖(g : ℝ → ℂ) u‖
  have hbound_int : Integrable bound volume := by
    have h0 := (integrable_stripMellin_of_Icc (R := R) f 0).norm
    refine (h0.const_mul Mbound).congr (ae_of_all _ fun u ↦ ?_)
    simp [bound, g]
  have hg_meas : AEStronglyMeasurable (g : ℝ → ℂ) volume :=
    (Lp.aestronglyMeasurable g).mono_ac (volume_ac_stripMeasure a b s)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun w ↦
      hg_meas.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    (integrable_stripMellin_of_Icc (R := R) f z₀)
    ((hg_meas.mul Complex.continuous_ofReal.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    (by
      filter_upwards [ae_stripMeasure_iff.mp (coeFn_stripIndicatorProj hE f)] with u hu w hw
      by_cases huE : u ∈ E
      · have hdist : |w.re - z₀.re| < 1 := by
          have h1 : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          exact (Complex.abs_re_le_norm (w - z₀)).trans_lt (by simpa using h1)
        have hwre : |w.re| ≤ |z₀.re| + 1 := by
          have h1 := abs_sub_abs_le_abs_sub w.re z₀.re
          linarith
        have huabs : |u| ≤ Real.log R := by
          rw [abs_le]; constructor <;> linarith [huE.1, huE.2]
        have hre : w.re * u ≤ (|z₀.re| + 1) * Real.log R := by
          calc w.re * u ≤ |w.re * u| := le_abs_self _
            _ = |w.re| * |u| := abs_mul _ _
            _ ≤ (|z₀.re| + 1) * Real.log R :=
              mul_le_mul hwre huabs (abs_nonneg _) (by positivity)
        simp only [F', bound, Mbound, norm_mul, Complex.norm_real, Complex.norm_exp,
          mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.norm_eq_abs]
        calc ‖(g : ℝ → ℂ) u‖ * |u| * Real.exp (w.re * u)
            = (|u| * Real.exp (w.re * u)) * ‖(g : ℝ → ℂ) u‖ := by ring
          _ ≤ (Real.log R * Real.exp ((|z₀.re| + 1) * Real.log R)) * ‖(g : ℝ → ℂ) u‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact mul_le_mul huabs (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hlogR.le
      · have hg0 : (g : ℝ → ℂ) u = 0 := by rw [hu, Set.indicator_of_notMem huE]
        simp [F', bound, hg0])
    hbound_int
    (ae_of_all _ fun u w _ ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * (u : ℂ)))
          (Complex.exp (w * (u : ℂ)) * (u : ℂ)) w := by
        simpa [one_mul] using ((hasDerivAt_id w).mul_const (u : ℂ)).cexp
      convert hd.const_mul ((g : ℝ → ℂ) u) using 1
      simp only [F']; ring)
  have hfun : stripMellin g = fun w ↦ ∫ u : ℝ, F w u := funext fun w ↦ stripMellin_def g w
  rw [hfun]
  exact hres.2.differentiableAt

end IndicatorProjections

end HarmonicAnalysis
