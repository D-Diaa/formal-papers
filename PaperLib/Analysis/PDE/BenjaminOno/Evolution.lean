module

public import PaperLib.Analysis.FractionalSobolev.RealHilbertTransform

import PaperLib.Analysis.FractionalSobolev.Embedding
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Perturbed Benjamin--Ono Evolution, Conservation Laws, and Strong `H³(ℝ)` Uniqueness

This module develops the functional-analytic evolution framework for the real-valued perturbed
Benjamin--Ono equation on the line,
$$\partial_t u = \partial_x\bigl(D u + V u - \tfrac{1}{2} u^2\bigr), \qquad
  D = \mathcal{H} \circ \partial_x = (-\Delta)^{1/2},$$
formulated directly on the canonical spaces `Lp ℝ 2 volume`, `PaperLib.RealFracSobolev ℝ (1 / 2)`
(`H^{1/2}(ℝ)`), `TauCeti.W1p volume ⊤ 2` (`H¹(ℝ)`), and `TauCeti.Wkp volume ⊤ 2 3` (`H³(ℝ)`).

## Main declarations

* `BenjaminOno.pboMass`, `BenjaminOno.pboFreeEnergy`, `BenjaminOno.pboEnergy`:
  the `L²(ℝ)` mass `(1 / 2) ‖u‖²`, the `H^{1/2}(ℝ)` free Benjamin--Ono energy
  `(1 / 2) |u|_{H^{1/2}}² - (1 / 6) ∫ u³`, and the potential-perturbed energy
  `pboFreeEnergy u + (1 / 2) ∫ V u²`, together with cubic `H^{1/2}(ℝ) ↪ L³(ℝ)` integrability,
  quantitative cubic Sobolev bounds, Fréchet-space continuity, and focusing negativity witnesses.
* `BenjaminOno.pboFluxL2`, `BenjaminOno.IsPBOH1Solution`,
  `BenjaminOno.IsPBOH1Solution.hasDerivAt_inner_h1ValueL`:
  the `L²(ℝ)` spatial flux `D u + V u - (1 / 2) u²` for `u ∈ H¹(ℝ)`, the distributional `H¹(ℝ)`
  evolution predicate against `C_c^∞(ℝ)` test functions, and its density-based extension to all
  test functions `ψ ∈ H¹(ℝ)`.
* `BenjaminOno.IsPBOStrongH3Solution`, `BenjaminOno.IsPBOStrongH3Solution.isPBOH1Solution`,
  `BenjaminOno.IsPBOStrongH3Solution.hasDerivAt_pboMass`,
  `BenjaminOno.IsPBOStrongH3Solution.pboEnergy_eq_init`,
  `BenjaminOno.IsPBOStrongH3Solution.eq_of_init_eq`:
  strong `C(ℝ, H³(ℝ)) ∩ C¹(ℝ, H¹(ℝ))` solutions, weak `H¹(ℝ)` consistency, exact mass balance
  `(d/dt) M(v(t)) = (1 / 2) ∫ V' v²`, exact Hamiltonian conservation of `pboEnergy V`, and
  uniqueness on `[0, T]` via `L²(ℝ)` Grönwall estimates.
-/

public section
noncomputable section

namespace BenjaminOno

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real Topology

local instance instFactOneLeTwoEvol : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instFactOneLeOfRealThree : Fact (1 ≤ ENNReal.ofReal 3) := ⟨by norm_num⟩

/-! ### 1. Mass and Energy Functionals on `L²(ℝ)` and `H^{1/2}(ℝ)` -/

section MassAndEnergy

/-- The `L²(ℝ)` mass functional `M(u) = (1 / 2) ‖u‖_{L²}²` for the Benjamin--Ono equation. -/
def pboMass (u : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional formula for `BenjaminOno.pboMass`. -/
theorem pboMass_def :
    pboMass = fun u : Lp ℝ 2 (volume : Measure ℝ) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl

@[simp, grind =]
theorem pboMass_apply (u : Lp ℝ 2 (volume : Measure ℝ)) :
    pboMass u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl

/-- Nonnegativity of the `L²(ℝ)` mass `pboMass u`. -/
theorem pboMass_nonneg (u : Lp ℝ 2 (volume : Measure ℝ)) : 0 ≤ pboMass u := by
  rw [pboMass_apply]; positivity

/-- Strict positivity characterization `0 < pboMass u ↔ u ≠ 0`. -/
theorem pboMass_pos_iff (u : Lp ℝ 2 (volume : Measure ℝ)) : 0 < pboMass u ↔ u ≠ 0 := by
  rw [pboMass_apply]
  exact ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ by have := norm_pos_iff.mpr h; positivity⟩

/-- Integral representation `pboMass u = (1 / 2) ∫ x, (u x)²` on `L²(ℝ)`. -/
theorem pboMass_eq_integral (u : Lp ℝ 2 (volume : Measure ℝ)) :
    pboMass u = (1 / 2 : ℝ) * ∫ x : ℝ, (u x) ^ 2 := by
  rw [pboMass_apply, ← Lp.integral_norm_sq_eq_norm_sq]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Continuity of `pboMass` on `L²(ℝ)`. -/
theorem continuous_pboMass : Continuous pboMass := by
  rw [pboMass_def]; fun_prop

private def halfToLp3CLM :
    RealFracSobolev ℝ (1 / 2) →L[ℝ] Lp ℝ (ENNReal.ofReal 3) (volume : Measure ℝ) :=
  RealFracSobolev.toLpQCLMOfFinrankLe (by simp : (Module.finrank ℝ ℝ : ℝ) ≤ 2 * (1 / 2 : ℝ))
    (by norm_num : (2 : ℝ) ≤ 3)

private lemma halfToLp3CLM_ae (u : RealFracSobolev ℝ (1 / 2)) :
    (halfToLp3CLM u : ℝ → ℝ) =ᵐ[volume] u.toLp :=
  RealFracSobolev.toLpQCLMOfFinrankLe_ae
    (by simp : (Module.finrank ℝ ℝ : ℝ) ≤ 2 * (1 / 2 : ℝ)) (by norm_num : (2 : ℝ) ≤ 3) u

private lemma integrable_abs_cube_lp3 (f : Lp ℝ (ENNReal.ofReal 3) (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ |f x| ^ 3) volume := by
  have h := (Lp.memLp f).integrable_norm_rpow
    (by norm_num : ENNReal.ofReal 3 ≠ 0) ENNReal.ofReal_ne_top
  refine h.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3), Real.norm_eq_abs,
    ← Real.rpow_natCast |f x| 3, Nat.cast_ofNat]

private lemma integral_abs_cube_lp3_eq (f : Lp ℝ (ENNReal.ofReal 3) (volume : Measure ℝ)) :
    ∫ x : ℝ, |f x| ^ 3 = ‖f‖ ^ 3 := by
  have h30 : ENNReal.ofReal 3 ≠ 0 := by norm_num
  have h3_toReal : (ENNReal.ofReal 3).toReal = 3 := ENNReal.toReal_ofReal (by positivity)
  have heq : (eLpNorm f (ENNReal.ofReal 3) (volume : Measure ℝ)) ^ 3 =
      ∫⁻ x : ℝ, ENNReal.ofReal (|f x| ^ 3) := by
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h30 ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable f), h3_toReal, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_natCast |f x| 3, Nat.cast_ofNat]
  rw [Lp.norm_def, ← ENNReal.toReal_pow, heq,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_abs_cube_lp3 f)
      (.of_forall fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

private lemma integrable_cube_lp3 (f : Lp ℝ (ENNReal.ofReal 3) (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ (f x) ^ 3) volume :=
  (integrable_abs_cube_lp3 f).mono ((Lp.aestronglyMeasurable f).pow 3)
    (.of_forall fun x ↦ by simp [Real.norm_eq_abs])

private lemma continuous_integral_cube_lp3 :
    Continuous (fun f : Lp ℝ (ENNReal.ofReal 3) (volume : Measure ℝ) ↦ ∫ x : ℝ, (f x) ^ 3) := by
  rw [continuous_iff_continuousAt]
  intro g
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M : ℝ := ‖g‖ + 1
  have hM : 0 < M := by linarith [norm_nonneg g]
  set η : ℝ := ε / (16 * M ^ 3)
  have hη : 0 < η := by positivity
  have htend : Tendsto (fun d : ℝ ↦ (4 / (3 * η ^ 2)) * |d| ^ 3) (𝓝 0) (𝓝 0) := by
    simpa [abs_zero] using (((continuous_abs.pow 3).const_mul (4 / (3 * η ^ 2))).tendsto (0 : ℝ))
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / 2) (half_pos hε)
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun {f} hfg ↦ ?_⟩
  have hfg1 : ‖f - g‖ < 1 := by simpa [dist_eq_norm] using hfg.trans_le (min_le_left 1 δ₁)
  have hfgδ : ‖f - g‖ < δ₁ := by simpa [dist_eq_norm] using hfg.trans_le (min_le_right 1 δ₁)
  have hfM : ‖f‖ ≤ M := by linarith [norm_sub_norm_le f g]
  have hgM : ‖g‖ ≤ M := by linarith
  have hdom : Integrable (fun x : ℝ ↦
      (4 / (3 * η ^ 2)) * |(f - g) x| ^ 3 + (4 * η / 3) * (|f x| ^ 3 + |g x| ^ 3)) volume :=
    ((integrable_abs_cube_lp3 (f - g)).const_mul _).add
      (((integrable_abs_cube_lp3 f).add (integrable_abs_cube_lp3 g)).const_mul _)
  have hae_le : ∀ᵐ x : ℝ ∂volume, |(f x) ^ 3 - (g x) ^ 3| ≤
      (4 / (3 * η ^ 2)) * |(f - g) x| ^ 3 + (4 * η / 3) * (|f x| ^ 3 + |g x| ^ 3) := by
    filter_upwards [Lp.coeFn_sub f g] with x hsub
    set a : ℝ := |f x - g x|
    have ha : 0 ≤ a := abs_nonneg _
    have hquad : |(f x) ^ 2 + f x * g x + (g x) ^ 2| ≤ 2 * (|f x| ^ 2 + |g x| ^ 2) := by
      rw [sq_abs, sq_abs, abs_le]
      exact ⟨by nlinarith [sq_nonneg (f x + g x), sq_nonneg (f x), sq_nonneg (g x)],
        by nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x), sq_nonneg (g x)]⟩
    have hcub : |(f x) ^ 3 - (g x) ^ 3| ≤ 2 * (a * |f x| ^ 2 + a * |g x| ^ 2) := by
      have hfac : (f x) ^ 3 - (g x) ^ 3 = (f x - g x) * ((f x) ^ 2 + f x * g x + (g x) ^ 2) := by
        ring
      rw [hfac, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hquad ha]
    have hyoung : ∀ b : ℝ, 0 ≤ b → a * b ^ 2 ≤ (1 / (3 * η ^ 2)) * a ^ 3 + (2 * η / 3) * b ^ 3 :=
      fun b _ ↦ by
        have hsq : 0 ≤ (a - η * b) ^ 2 * (a + 2 * η * b) :=
          mul_nonneg (sq_nonneg _) (by positivity)
        have hexp : a ^ 3 + 2 * η ^ 3 * b ^ 3 - 3 * η ^ 2 * (a * b ^ 2) =
            (a - η * b) ^ 2 * (a + 2 * η * b) := by ring
        have hpos : 0 < 3 * η ^ 2 := by positivity
        rw [show (1 / (3 * η ^ 2)) * a ^ 3 + (2 * η / 3) * b ^ 3 =
            (a ^ 3 + 2 * η ^ 3 * b ^ 3) / (3 * η ^ 2) by field_simp, le_div_iff₀ hpos]
        linarith
    have h1 := hyoung |f x| (abs_nonneg _)
    have h2 := hyoung |g x| (abs_nonneg _)
    rw [hsub, Pi.sub_apply]
    change |(f x) ^ 3 - (g x) ^ 3| ≤
      (4 / (3 * η ^ 2)) * a ^ 3 + (4 * η / 3) * (|f x| ^ 3 + |g x| ^ 3)
    calc |(f x) ^ 3 - (g x) ^ 3|
        ≤ 2 * (a * |f x| ^ 2 + a * |g x| ^ 2) := hcub
      _ ≤ 2 * ((1 / (3 * η ^ 2) * a ^ 3 + 2 * η / 3 * |f x| ^ 3) +
            (1 / (3 * η ^ 2) * a ^ 3 + 2 * η / 3 * |g x| ^ 3)) := by gcongr
      _ = (4 / (3 * η ^ 2)) * a ^ 3 + (4 * η / 3) * (|f x| ^ 3 + |g x| ^ 3) := by ring
  have hint_sub : |(∫ x : ℝ, (f x) ^ 3) - ∫ x : ℝ, (g x) ^ 3| ≤
      (4 / (3 * η ^ 2)) * ‖f - g‖ ^ 3 + (4 * η / 3) * (‖f‖ ^ 3 + ‖g‖ ^ 3) := by
    rw [← integral_sub (integrable_cube_lp3 f) (integrable_cube_lp3 g)]
    calc |∫ x : ℝ, ((f x) ^ 3 - (g x) ^ 3)|
        ≤ ∫ x : ℝ, |(f x) ^ 3 - (g x) ^ 3| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : ℝ ↦ (f x) ^ 3 - (g x) ^ 3)
      _ ≤ ∫ x : ℝ, ((4 / (3 * η ^ 2)) * |(f - g) x| ^ 3 +
            (4 * η / 3) * (|f x| ^ 3 + |g x| ^ 3)) :=
          integral_mono_ae ((integrable_cube_lp3 f).sub (integrable_cube_lp3 g)).abs hdom hae_le
      _ = (4 / (3 * η ^ 2)) * ‖f - g‖ ^ 3 + (4 * η / 3) * (‖f‖ ^ 3 + ‖g‖ ^ 3) := by
          have hi1 := (integrable_abs_cube_lp3 (f - g)).const_mul (4 / (3 * η ^ 2))
          have hi2 : Integrable (fun x : ℝ ↦ (4 * η / 3) * (|f x| ^ 3 + |g x| ^ 3)) volume :=
            ((integrable_abs_cube_lp3 f).add (integrable_abs_cube_lp3 g)).const_mul (4 * η / 3)
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
            integral_add (integrable_abs_cube_lp3 f) (integrable_abs_cube_lp3 g),
            integral_abs_cube_lp3_eq, integral_abs_cube_lp3_eq, integral_abs_cube_lp3_eq]
  have hterm1 : (4 / (3 * η ^ 2)) * ‖f - g‖ ^ 3 < ε / 2 := by
    have harg : dist ‖f - g‖ 0 < δ₁ := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hd := hδ₁_le harg
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (3 * η ^ 2) * |‖f - g‖| ^ 3),
      abs_of_nonneg (norm_nonneg (f - g))] at hd
  have hterm2 : (4 * η / 3) * (‖f‖ ^ 3 + ‖g‖ ^ 3) < ε / 2 := by
    have hf3 : ‖f‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg f) hfM 3
    have hg3 : ‖g‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg g) hgM 3
    calc (4 * η / 3) * (‖f‖ ^ 3 + ‖g‖ ^ 3)
        ≤ (4 * η / 3) * (2 * M ^ 3) := by gcongr; linarith
      _ = ε / 6 := by dsimp only [η]; field_simp [hM.ne']; ring
      _ < ε / 2 := by linarith
  rw [Real.dist_eq]
  linarith

/-- Absolute cubic integrability `|u.toLp|³ ∈ L¹(ℝ)` for every `u ∈ H^{1/2}(ℝ)`. -/
theorem integrable_abs_cube_toLp (u : RealFracSobolev ℝ (1 / 2)) :
    Integrable (fun x : ℝ ↦ |u.toLp x| ^ 3) volume :=
  (integrable_abs_cube_lp3 (halfToLp3CLM u)).congr
    ((halfToLp3CLM_ae u).mono fun x hx ↦ by dsimp only; rw [hx])

/-- Cubic integrability `(u.toLp)³ ∈ L¹(ℝ)` for every `u ∈ H^{1/2}(ℝ)`. -/
theorem integrable_cube_toLp (u : RealFracSobolev ℝ (1 / 2)) :
    Integrable (fun x : ℝ ↦ (u.toLp x) ^ 3) volume :=
  (integrable_cube_lp3 (halfToLp3CLM u)).congr
    ((halfToLp3CLM_ae u).mono fun x hx ↦ by dsimp only; rw [hx])

/-- Quantitative cubic Sobolev embedding `H^{1/2}(ℝ) ↪ L³(ℝ)`: there exists `C > 0` such that
`∫ x, |u.toLp x|³ ≤ C * ‖u‖³` for all `u ∈ H^{1/2}(ℝ)`. -/
theorem exists_integral_abs_cube_toLp_le :
    ∃ C > 0, ∀ u : RealFracSobolev ℝ (1 / 2), ∫ x : ℝ, |u.toLp x| ^ 3 ≤ C * ‖u‖ ^ 3 := by
  refine ⟨(max ‖halfToLp3CLM‖ 1) ^ 3, by positivity, fun u ↦ ?_⟩
  have heq : ∫ x : ℝ, |u.toLp x| ^ 3 = ‖halfToLp3CLM u‖ ^ 3 :=
    (integral_congr_ae ((halfToLp3CLM_ae u).symm.mono fun x hx ↦ by rw [hx])).trans
      (integral_abs_cube_lp3_eq (halfToLp3CLM u))
  rw [heq, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 3
  exact (halfToLp3CLM.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg u))

/-- The free Benjamin--Ono energy functional on `H^{1/2}(ℝ)`:
`E₀(u) = (1 / 2) |u|_{H^{1/2}}² - (1 / 6) ∫ x, u(x)³`. -/
def pboFreeEnergy (u : RealFracSobolev ℝ (1 / 2)) : ℝ :=
  (1 / 2 : ℝ) * u.fracSeminormSq - (1 / 6 : ℝ) * ∫ x : ℝ, (u.toLp x) ^ 3

/-- Definitional formula for `BenjaminOno.pboFreeEnergy`. -/
theorem pboFreeEnergy_def (u : RealFracSobolev ℝ (1 / 2)) :
    pboFreeEnergy u =
      (1 / 2 : ℝ) * u.fracSeminormSq - (1 / 6 : ℝ) * ∫ x : ℝ, (u.toLp x) ^ 3 := by rfl

@[simp]
theorem pboFreeEnergy_zero : pboFreeEnergy 0 = 0 := by
  rw [pboFreeEnergy_def, RealFracSobolev.fracSeminormSq_zero, mul_zero, zero_sub, neg_eq_zero,
    mul_eq_zero]
  right
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
  rw [RealFracSobolev.toLp_zero, hx, Pi.zero_apply, zero_pow (by norm_num)]

/-- Continuity of the free Benjamin--Ono energy functional `pboFreeEnergy` on `H^{1/2}(ℝ)`. -/
theorem continuous_pboFreeEnergy : Continuous pboFreeEnergy := by
  have heq : pboFreeEnergy = fun u : RealFracSobolev ℝ (1 / 2) ↦
      (1 / 2 : ℝ) * ‖RealFracSobolev.weightedFourierCLM u‖ ^ 2 -
        (1 / 6 : ℝ) * ∫ x : ℝ, (halfToLp3CLM u x) ^ 3 := by
    ext u
    rw [pboFreeEnergy_def, RealFracSobolev.fracSeminormSq_eq_norm_sq,
      RealFracSobolev.weightedFourierCLM_apply]
    congr 2
    exact integral_congr_ae ((halfToLp3CLM_ae u).symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [heq]
  exact (continuous_const.mul ((RealFracSobolev.weightedFourierCLM.continuous).norm.pow 2)).sub
    (continuous_const.mul (continuous_integral_cube_lp3.comp halfToLp3CLM.continuous))

/-- Non-vacuity and focusing witness: there exists a nonzero profile `u ∈ H^{1/2}(ℝ)` with
strictly negative free energy `pboFreeEnergy u < 0`. -/
theorem exists_pboFreeEnergy_neg :
    ∃ u : RealFracSobolev ℝ (1 / 2), u ≠ 0 ∧ pboFreeEnergy u < 0 := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let w : RealFracSobolev ℝ (1 / 2) :=
    RealFracSobolev.ofCompactSupport b.contDiff b.hasCompactSupport
  have hae : (w.toLp : ℝ → ℝ) =ᵐ[volume] b :=
    RealFracSobolev.ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport
  have hpos3 : 0 < ∫ x : ℝ, (w.toLp x) ^ 3 := by
    rw [integral_congr_ae (hae.mono fun x hx ↦ congrArg (· ^ 3) hx)]
    have hint_b : Integrable (fun x : ℝ ↦ (b x) ^ 3) volume :=
      (b.continuous.pow 3).integrable_of_hasCompactSupport
        (b.hasCompactSupport.comp_left (zero_pow (by norm_num)))
    have hball_pos : (0 : ℝ) < volume.real (ball (0 : ℝ) (1 / 2)) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : ℝ) (by norm_num)).ne' measure_ball_lt_top.ne
    refine hball_pos.trans_le ?_
    calc volume.real (ball (0 : ℝ) (1 / 2))
        = ∫ _ in ball (0 : ℝ) (1 / 2), (1 : ℝ) := by simp
      _ ≤ ∫ x in ball (0 : ℝ) (1 / 2), (b x) ^ 3 := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            hint_b.integrableOn isOpen_ball.measurableSet fun x hx ↦ ?_
          rw [b.one_of_mem_closedBall (ball_subset_closedBall hx)]; norm_num
      _ ≤ ∫ x : ℝ, (b x) ^ 3 :=
          setIntegral_le_integral hint_b (.of_forall fun x ↦ pow_nonneg b.nonneg 3)
  set I₃ : ℝ := ∫ x : ℝ, (w.toLp x) ^ 3
  set R : ℝ := 3 * w.fracSeminormSq / I₃ + 1
  have hR : 0 < R := by
    have := w.fracSeminormSq_nonneg
    positivity
  refine ⟨R • w, ?_, ?_⟩
  · intro h0
    have hw0 : w = 0 := (smul_eq_zero.mp h0).resolve_left hR.ne'
    dsimp only [I₃] at hpos3
    rw [hw0] at hpos3
    have hz : ∫ x : ℝ, ((0 : RealFracSobolev ℝ (1 / 2)).toLp x) ^ 3 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
      rw [RealFracSobolev.toLp_zero, hx, Pi.zero_apply, zero_pow (by norm_num)]
    linarith
  · have hcube_smul : ∫ x : ℝ, ((R • w).toLp x) ^ 3 = R ^ 3 * I₃ := by
      rw [RealFracSobolev.toLp_smul, ← integral_const_mul]
      refine integral_congr_ae ((Lp.coeFn_smul R w.toLp).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [pboFreeEnergy_def, RealFracSobolev.fracSeminormSq_smul, hcube_smul]
    have hgt : 3 * w.fracSeminormSq < R * I₃ := by
      dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hpos3.ne']; linarith
    nlinarith [sq_pos_of_pos hR]

/-- The perturbed Benjamin--Ono energy functional on `H^{1/2}(ℝ)` with external potential `V`:
`E_V(u) = E₀(u) + (1 / 2) ∫ x, V(x) u(x)²`. -/
def pboEnergy (V : ℝ → ℝ) (u : RealFracSobolev ℝ (1 / 2)) : ℝ :=
  pboFreeEnergy u + (1 / 2 : ℝ) * ∫ x : ℝ, V x * (u.toLp x) ^ 2

/-- Definitional formula for `BenjaminOno.pboEnergy`. -/
theorem pboEnergy_def (V : ℝ → ℝ) (u : RealFracSobolev ℝ (1 / 2)) :
    pboEnergy V u = pboFreeEnergy u + (1 / 2 : ℝ) * ∫ x : ℝ, V x * (u.toLp x) ^ 2 := by rfl

@[simp]
theorem pboEnergy_zero_right (V : ℝ → ℝ) : pboEnergy V 0 = 0 := by
  rw [pboEnergy_def, pboFreeEnergy_zero, zero_add, mul_eq_zero]
  right
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
  rw [RealFracSobolev.toLp_zero, hx, Pi.zero_apply, sq, mul_zero, mul_zero]

/-- For zero external potential `V = 0`, `pboEnergy 0` reduces to `pboFreeEnergy`. -/
theorem pboEnergy_zero_left (u : RealFracSobolev ℝ (1 / 2)) :
    pboEnergy 0 u = pboFreeEnergy u := by
  simp [pboEnergy_def]

private lemma memLp_top_of_meas_bdd {V : ℝ → ℝ}
    (hV_meas : AEStronglyMeasurable V volume) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) :
    MemLp V ∞ (volume : Measure ℝ) := by
  obtain ⟨M, hM⟩ := hV_bdd
  exact memLp_top_of_bound hV_meas M (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

private lemma integral_mul_sq_eq_inner_lpInftyMulL2 {V : ℝ → ℝ}
    (hV : MemLp V ∞ (volume : Measure ℝ)) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, V x * (f x) ^ 2 = inner ℝ (lpInftyMulL2 (hV.toLp V) f) f := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpInftyMulL2_ae (hV.toLp V) f, hV.coeFn_toLp] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring

/-- Integrability of `x ↦ V x * (u.toLp x)²` for bounded a.e. strongly measurable `V`. -/
theorem integrable_potential_sq_toLp {V : ℝ → ℝ}
    (hV_meas : AEStronglyMeasurable V volume) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M)
    (u : RealFracSobolev ℝ (1 / 2)) :
    Integrable (fun x : ℝ ↦ V x * (u.toLp x) ^ 2) volume := by
  have hV := memLp_top_of_meas_bdd hV_meas hV_bdd
  refine (L2.integrable_inner (lpInftyMulL2 (hV.toLp V) u.toLp) u.toLp).congr ?_
  filter_upwards [lpInftyMulL2_ae (hV.toLp V) u.toLp, hV.coeFn_toLp] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring

/-- Continuity of `pboEnergy V` on `H^{1/2}(ℝ)` for bounded a.e. strongly measurable `V`. -/
theorem continuous_pboEnergy {V : ℝ → ℝ}
    (hV_meas : AEStronglyMeasurable V volume) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) :
    Continuous (pboEnergy V) := by
  have hV := memLp_top_of_meas_bdd hV_meas hV_bdd
  have heq : pboEnergy V = fun u : RealFracSobolev ℝ (1 / 2) ↦
      pboFreeEnergy u + (1 / 2 : ℝ) * inner ℝ
        (lpInftyMulL2 (hV.toLp V) (RealFracSobolev.toLpCLM u)) (RealFracSobolev.toLpCLM u) := by
    ext u
    rw [pboEnergy_def, RealFracSobolev.toLpCLM_apply, integral_mul_sq_eq_inner_lpInftyMulL2 hV]
  rw [heq]
  exact continuous_pboFreeEnergy.add (continuous_const.mul
    ((((lpInftyMulL2 (hV.toLp V)).continuous.comp RealFracSobolev.toLpCLM.continuous).inner
      RealFracSobolev.toLpCLM.continuous)))

end MassAndEnergy

/-! ### 2. Spatial `L²` Flux and Weak `H¹(ℝ)` Solutions (`IsPBOH1Solution`) -/

section WeakH1Solution

/-- The `L²(ℝ)` spatial flux `D u + V u - (1 / 2) u²` for `u ∈ H¹(ℝ)` and `V ∈ L^∞(ℝ)`
(defaulting to `0` when `¬ MemLp V ∞ volume`). -/
def pboFluxL2 (V : ℝ → ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) : Lp ℝ 2 (volume : Measure ℝ) :=
  @dite (Lp ℝ 2 (volume : Measure ℝ)) (MemLp V ∞ (volume : Measure ℝ))
    (Classical.propDecidable _)
    (fun hV ↦ fracDerivOne1D u + lpInftyMulL2 (hV.toLp V) (h1ValueL u) -
      (1 / 2 : ℝ) • lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u))
    (fun _ ↦ 0)

/-- Explicit formula for `pboFluxL2 V u` when `hV : MemLp V ∞ volume`. -/
theorem pboFluxL2_of_memLp {V : ℝ → ℝ} (hV : MemLp V ∞ (volume : Measure ℝ))
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    pboFluxL2 V u = fracDerivOne1D u + lpInftyMulL2 (hV.toLp V) (h1ValueL u) -
      (1 / 2 : ℝ) • lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u) :=
  dite_eq_left hV

@[simp]
theorem pboFluxL2_zero_right (V : ℝ → ℝ) : pboFluxL2 V 0 = 0 := by
  classical
  unfold pboFluxL2
  split_ifs with hV <;> simp

/-- Almost-everywhere pointwise formula for `pboFluxL2 V u` when `V ∈ L^∞(ℝ)`. -/
theorem coeFn_pboFluxL2 {V : ℝ → ℝ} (hV : MemLp V ∞ (volume : Measure ℝ))
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (pboFluxL2 V u : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      fracDerivOne1D u x + V x * h1ValueL u x - (1 / 2 : ℝ) * (h1ValueL u x) ^ 2 := by
  rw [pboFluxL2_of_memLp hV u]
  set A := fracDerivOne1D u + lpInftyMulL2 (hV.toLp V) (h1ValueL u)
  set B := (1 / 2 : ℝ) • lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u)
  filter_upwards [Lp.coeFn_sub A B,
    Lp.coeFn_add (fracDerivOne1D u) (lpInftyMulL2 (hV.toLp V) (h1ValueL u)),
    lpInftyMulL2_ae (hV.toLp V) (h1ValueL u), hV.coeFn_toLp,
    Lp.coeFn_smul (1 / 2 : ℝ) (lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u)),
    lpInftyMulL2_ae (h1ToLInftyL u) (h1ValueL u), h1ToLInftyL_ae_eq u]
    with x hsub hadd hmulV hVcoe hsmul hmulU hUcoe
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hmulV, hVcoe, hsmul, Pi.smul_apply, smul_eq_mul,
    hmulU, hUcoe, sq]

/-- Continuity of `u ↦ pboFluxL2 V u` from `H¹(ℝ)` into `L²(ℝ)`. -/
theorem continuous_pboFluxL2 (V : ℝ → ℝ) : Continuous (pboFluxL2 V) := by
  classical
  by_cases hV : MemLp V ∞ (volume : Measure ℝ)
  · have heq : pboFluxL2 V = fun u : W1p (volume : Measure ℝ) ⊤ 2 ↦
        fracDerivOne1D u + lpInftyMulL2 (hV.toLp V) (h1ValueL u) -
          (1 / 2 : ℝ) • lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u) :=
      funext (pboFluxL2_of_memLp hV)
    rw [heq]
    have hquad : Continuous (fun u : W1p (volume : Measure ℝ) ⊤ 2 ↦
        lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u)) :=
      (lpInftyMulL2.isBoundedBilinearMap.continuous.comp
        (h1ToLInftyL.continuous.prodMk h1ValueL.continuous))
    exact (fracDerivOne1D.continuous.add
      ((lpInftyMulL2 (hV.toLp V)).continuous.comp h1ValueL.continuous)).sub
      (hquad.const_smul (1 / 2 : ℝ))
  · have heq : pboFluxL2 V = fun _ ↦ 0 := funext fun u ↦ dite_eq_right hV
    rw [heq]; exact continuous_const

/-- Distributional `C(ℝ, H¹(ℝ))` weak solution of the perturbed Benjamin--Ono equation
`∂_t u = ∂_x(D u + V u - (1 / 2) u²)` with initial datum `u₀` at `t = 0`. -/
def IsPBOH1Solution (V : ℝ → ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) : Prop :=
  Continuous u ∧ u 0 = u₀ ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
      HasDerivAt (fun s ↦ ∫ x : ℝ, h1ValueL (u s) x * φ x)
        (-∫ x : ℝ, (fracDerivOne1D (u t) x + V x * h1ValueL (u t) x -
          (1 / 2 : ℝ) * (h1ValueL (u t) x) ^ 2) * deriv φ x) t

/-- Definitional unfolding of `BenjaminOno.IsPBOH1Solution`. -/
theorem isPBOH1Solution_def (V : ℝ → ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) :
    IsPBOH1Solution V u₀ u =
      (Continuous u ∧ u 0 = u₀ ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
          HasDerivAt (fun s ↦ ∫ x : ℝ, h1ValueL (u s) x * φ x)
            (-∫ x : ℝ, (fracDerivOne1D (u t) x + V x * h1ValueL (u t) x -
              (1 / 2 : ℝ) * (h1ValueL (u t) x) ^ 2) * deriv φ x) t) := by rfl

@[simp, grind =]
theorem isPBOH1Solution_iff {V : ℝ → ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} :
    IsPBOH1Solution V u₀ u ↔
      Continuous u ∧ u 0 = u₀ ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
          HasDerivAt (fun s ↦ ∫ x : ℝ, h1ValueL (u s) x * φ x)
            (-∫ x : ℝ, (fracDerivOne1D (u t) x + V x * h1ValueL (u t) x -
              (1 / 2 : ℝ) * (h1ValueL (u t) x) ^ 2) * deriv φ x) t := by rfl

/-- Continuity in `H¹(ℝ)` of a weak solution `u`. -/
theorem IsPBOH1Solution.continuous {V : ℝ → ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hu : IsPBOH1Solution V u₀ u) :
    Continuous u := hu.1

/-- Initial value `u 0 = u₀` of a weak solution `u`. -/
theorem IsPBOH1Solution.init_eq {V : ℝ → ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hu : IsPBOH1Solution V u₀ u) :
    u 0 = u₀ := hu.2.1

/-- Zero function witness for `IsPBOH1Solution`. -/
theorem isPBOH1Solution_zero (V : ℝ → ℝ) :
    IsPBOH1Solution V 0 (fun _ ↦ 0) := by
  refine ⟨continuous_const, rfl, fun φ _ _ t ↦ ?_⟩
  have hval : ∫ x : ℝ, h1ValueL (0 : W1p (volume : Measure ℝ) ⊤ 2) x * φ x = 0 := by
    rw [map_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  have hrhs : -∫ x : ℝ, (fracDerivOne1D (0 : W1p (volume : Measure ℝ) ⊤ 2) x +
      V x * h1ValueL (0 : W1p (volume : Measure ℝ) ⊤ 2) x -
      (1 / 2 : ℝ) * (h1ValueL (0 : W1p (volume : Measure ℝ) ⊤ 2) x) ^ 2) * deriv φ x = 0 := by
    rw [map_zero, map_zero, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    rw [hx, Pi.zero_apply]; ring
  simp only [hval]
  rw [hrhs]
  exact hasDerivAt_const t (0 : ℝ)

/-- **Test-function extension to all `ψ ∈ H¹(ℝ)`**: if `V ∈ L^∞(ℝ)` and `u` is a distributional
`H¹(ℝ)` solution of the perturbed Benjamin--Ono equation, then for every `ψ ∈ H¹(ℝ)` and `t ∈ ℝ`,
`s ↦ ⟪u(s), ψ⟫_{L²}` is differentiable at `t` with derivative `-⟪pboFluxL2 V (u t), ψ'⟫_{L²}`. -/
theorem IsPBOH1Solution.hasDerivAt_inner_h1ValueL {V : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsPBOH1Solution V u₀ u) (hV : MemLp V ∞ (volume : Measure ℝ))
    (ψ : W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ) :
    HasDerivAt (fun s ↦ inner ℝ (h1ValueL (u s)) (h1ValueL ψ))
      (-inner ℝ (pboFluxL2 V (u t)) (h1DerivL ψ)) t := by
  have hflux_cont : Continuous (fun τ : ℝ ↦ pboFluxL2 V (u τ)) :=
    (continuous_pboFluxL2 V).comp hu.1
  -- Establish the integrated balance `⟪u(s) - u(0), ψ⟫ = ∫_0^s -⟪Flux(u τ), ψ'⟫ dτ` for all `ψ`.
  have hint_eq : ∀ s : ℝ,
      inner ℝ (h1ValueL (u s)) (h1ValueL ψ) - inner ℝ (h1ValueL (u 0)) (h1ValueL ψ) =
        ∫ τ in (0 : ℝ)..s, -inner ℝ (pboFluxL2 V (u τ)) (h1DerivL ψ) := fun s ↦ by
    set F : Lp ℝ 2 (volume : Measure ℝ) := ∫ τ in (0 : ℝ)..s, pboFluxL2 V (u τ)
    have hcomm : ∀ w : W1p (volume : Measure ℝ) ⊤ 2,
        ∫ τ in (0 : ℝ)..s, -inner ℝ (pboFluxL2 V (u τ)) (h1DerivL w) =
          -inner ℝ F (h1DerivL w) := fun w ↦ by
      let L : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] ℝ := -(innerSL ℝ (h1DerivL w))
      have hL : ∀ g : Lp ℝ 2 (volume : Measure ℝ), L g = -inner ℝ g (h1DerivL w) := fun g ↦ by
        simp [L, real_inner_comm]
      simp_rw [← hL]
      exact L.intervalIntegral_comp_comm (hflux_cont.intervalIntegrable (μ := volume) 0 s)
    rw [hcomm ψ]
    have hlhs_cont : Continuous (fun w : W1p (volume : Measure ℝ) ⊤ 2 ↦
        inner ℝ (h1ValueL (u s)) (h1ValueL w) - inner ℝ (h1ValueL (u 0)) (h1ValueL w)) :=
      ((innerSL ℝ (h1ValueL (u s))).continuous.comp h1ValueL.continuous).sub
        ((innerSL ℝ (h1ValueL (u 0))).continuous.comp h1ValueL.continuous)
    have hrhs_cont : Continuous (fun w : W1p (volume : Measure ℝ) ⊤ 2 ↦
        -inner ℝ F (h1DerivL w)) :=
      ((innerSL ℝ F).continuous.comp h1DerivL.continuous).neg
    have hd := W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ))
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
    refine congrFun (hlhs_cont.ext_on hd hrhs_cont ?_) ψ
    rintro _ ⟨φ, rfl⟩
    set wφ := W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ
    dsimp only
    rw [← hcomm wφ]
    have hw_val : (h1ValueL wφ : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) :=
      (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono
        fun x hx ↦ by rw [coeFn_h1ValueL, hx]
    have hw_der : (h1DerivL wφ : ℝ → ℝ) =ᵐ[volume] deriv (φ : ℝ → ℝ) :=
      (W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono
        fun x hx ↦ by rw [coeFn_h1DerivL, hx, gradient_eq_deriv']
    have hval_eq : ∀ r : ℝ,
        inner ℝ (h1ValueL (u r)) (h1ValueL wφ) = ∫ x : ℝ, h1ValueL (u r) x * φ x := fun r ↦ by
      rw [L2.inner_def]
      exact integral_congr_ae (hw_val.mono fun x hx ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm])
    have hder_eq : ∀ τ : ℝ, -inner ℝ (pboFluxL2 V (u τ)) (h1DerivL wφ) =
        -∫ x : ℝ, (fracDerivOne1D (u τ) x + V x * h1ValueL (u τ) x -
          (1 / 2 : ℝ) * (h1ValueL (u τ) x) ^ 2) * deriv (φ : ℝ → ℝ) x := fun τ ↦ by
      rw [L2.inner_def, neg_inj]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_pboFluxL2 hV (u τ), hw_der] with x hfx hdx
      rw [RCLike.inner_apply, conj_trivial, hfx, hdx, mul_comm]
    have hderiv_φ : ∀ τ : ℝ,
        HasDerivAt (fun r ↦ inner ℝ (h1ValueL (u r)) (h1ValueL wφ))
          (-inner ℝ (pboFluxL2 V (u τ)) (h1DerivL wφ)) τ := fun τ ↦ by
      simp_rw [hval_eq, hder_eq]
      exact hu.2.2 φ φ.contDiff φ.hasCompactSupport τ
    have hint_φ : IntervalIntegrable
        (fun τ : ℝ ↦ -inner ℝ (pboFluxL2 V (u τ)) (h1DerivL wφ)) volume 0 s :=
      (((hflux_cont.inner continuous_const).neg).intervalIntegrable 0 s)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv_φ τ) hint_φ).symm
  have hfun_eq : (fun s : ℝ ↦ inner ℝ (h1ValueL (u s)) (h1ValueL ψ)) =
      fun s : ℝ ↦ inner ℝ (h1ValueL (u 0)) (h1ValueL ψ) +
        ∫ τ in (0 : ℝ)..s, -inner ℝ (pboFluxL2 V (u τ)) (h1DerivL ψ) := by
    ext s; linarith [hint_eq s]
  have hg_cont : Continuous (fun τ : ℝ ↦ -inner ℝ (pboFluxL2 V (u τ)) (h1DerivL ψ)) :=
    (hflux_cont.inner continuous_const).neg
  rw [hfun_eq]
  exact ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
    (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add
    (inner ℝ (h1ValueL (u 0)) (h1ValueL ψ)))

end WeakH1Solution

/-! ### 3. Strong `H³(ℝ)` Solutions, Conservation Laws, and `L²` Uniqueness -/

section StrongH3Solution

/-- Strong `C(ℝ, H³(ℝ))` solution of the perturbed Benjamin--Ono equation whose `H¹(ℝ)` projection
is continuously differentiable in time and satisfies the expanded PDE almost everywhere on `ℝ`. -/
def IsPBOStrongH3Solution (V : ℝ → ℝ) (v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3) : Prop :=
  Continuous v ∧
    ∃ v_t : ℝ → W1p (volume : Measure ℝ) ⊤ 2,
      Continuous v_t ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ Wkp.firstOrder 2 (v s)) (v_t t) t) ∧
      ∀ t : ℝ, (h1ValueL (v_t t) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
        wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 (wkpDeriv1D 2 (v t)))) x +
          deriv V x * wkpValue1D 3 (v t) x +
          V x * wkpIterDeriv1D 1 3 (by omega) (v t) x -
          wkpValue1D 3 (v t) x * wkpIterDeriv1D 1 3 (by omega) (v t) x

/-- Definitional unfolding of `BenjaminOno.IsPBOStrongH3Solution`. -/
theorem isPBOStrongH3Solution_def (V : ℝ → ℝ) (v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3) :
    IsPBOStrongH3Solution V v =
      (Continuous v ∧
        ∃ v_t : ℝ → W1p (volume : Measure ℝ) ⊤ 2,
          Continuous v_t ∧
          (∀ t : ℝ, HasDerivAt (fun s ↦ Wkp.firstOrder 2 (v s)) (v_t t) t) ∧
          ∀ t : ℝ, (h1ValueL (v_t t) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
            wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 (wkpDeriv1D 2 (v t)))) x +
              deriv V x * wkpValue1D 3 (v t) x +
              V x * wkpIterDeriv1D 1 3 (by omega) (v t) x -
              wkpValue1D 3 (v t) x * wkpIterDeriv1D 1 3 (by omega) (v t) x) := by rfl

@[simp, grind =]
theorem isPBOStrongH3Solution_iff {V : ℝ → ℝ} {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} :
    IsPBOStrongH3Solution V v ↔
      Continuous v ∧
        ∃ v_t : ℝ → W1p (volume : Measure ℝ) ⊤ 2,
          Continuous v_t ∧
          (∀ t : ℝ, HasDerivAt (fun s ↦ Wkp.firstOrder 2 (v s)) (v_t t) t) ∧
          ∀ t : ℝ, (h1ValueL (v_t t) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
            wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 (wkpDeriv1D 2 (v t)))) x +
              deriv V x * wkpValue1D 3 (v t) x +
              V x * wkpIterDeriv1D 1 3 (by omega) (v t) x -
              wkpValue1D 3 (v t) x * wkpIterDeriv1D 1 3 (by omega) (v t) x := by rfl

/-- Continuity in `H³(ℝ)` of a strong solution `v`. -/
theorem IsPBOStrongH3Solution.continuous {V : ℝ → ℝ}
    {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hv : IsPBOStrongH3Solution V v) :
    Continuous v := hv.1

/-- Zero function witness for `IsPBOStrongH3Solution` under standard Lean axioms. -/
theorem isPBOStrongH3Solution_zero (V : ℝ → ℝ) :
    IsPBOStrongH3Solution V (fun _ ↦ 0) := by
  refine ⟨continuous_const, fun _ ↦ 0, continuous_const, fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [← Wkp.firstOrderL_apply] using hasDerivAt_const t (0 : W1p (volume : Measure ℝ) ⊤ 2)
  · simp only [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    rw [hx, Pi.zero_apply]; ring

/-! #### Internal `H¹(ℝ)` flux lifting for `w ∈ H³(ℝ)` -/

private lemma restrict_top_vol_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private def mkH1OfContDiff1 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_vol_eq]
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_vol_eq]
  W1p.mk (hg0'.toLp g) (hg1'.toLp (deriv g)) <| by
    have hw := hasWeakFDerivOn_of_differentiableOn (μ := (volume : Measure ℝ)) (Ω := ⊤)
      ((hg.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ hg.differentiable one_ne_zero x)
    refine (hw.congr_ae hg0'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg1'.coeFn_toLp] with x hx
    rw [hx]; ext
    simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul]
    rfl

private lemma h1ValueL_mkH1OfContDiff1_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1ValueL (mkH1OfContDiff1 hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_vol_eq]
  filter_upwards [hg0'.coeFn_toLp.filter_mono (ae_mono restrict_top_vol_eq.ge)] with x hx
  rw [coeFn_h1ValueL, mkH1OfContDiff1, W1p.value_mk]; exact hx

private lemma h1DerivL_mkH1OfContDiff1_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1DerivL (mkH1OfContDiff1 hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] deriv g := by
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_vol_eq]
  filter_upwards [hg1'.coeFn_toLp.filter_mono (ae_mono restrict_top_vol_eq.ge)] with x hx
  rw [coeFn_h1DerivL, mkH1OfContDiff1, W1p.gradient_mk]; exact hx

private lemma h1ValueL_firstOrder_two (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    h1ValueL (Wkp.firstOrder 2 w) = wkpValue1D 3 w :=
  Lp.ext (.of_forall fun x ↦ by
    rw [coeFn_h1ValueL, coeFn_wkpValue1D, Wkp.value_firstOrder 2 w])

private lemma h1DerivL_firstOrder_two (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    h1DerivL (Wkp.firstOrder 2 w) = wkpIterDeriv1D 1 3 (by omega) w :=
  Lp.ext (.of_forall fun x ↦ by
    rw [coeFn_h1DerivL, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, coeFn_wkpValue1D,
      value_wkpDeriv1D 2 w])

private lemma inner_h1DerivL_self_eq_zero (w : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (h1DerivL w) (h1ValueL w) = 0 := by
  have h := inner_h1DerivL_eq_neg_inner w w
  rw [real_inner_comm] at h ⊢
  linarith

private def dispFluxH1 (w : Wkp (volume : Measure ℝ) ⊤ 2 3) : W1p (volume : Measure ℝ) ⊤ 2 :=
  Wkp.firstOrder 1 (wkpHilbertTransform 2 (wkpDeriv1D 2 w))

private lemma h1ValueL_dispFluxH1 (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    h1ValueL (dispFluxH1 w) = fracDerivOne1D (Wkp.firstOrder 2 w) := by
  have hval : h1ValueL (dispFluxH1 w) =
      wkpValue1D 2 (wkpHilbertTransform 2 (wkpDeriv1D 2 w)) :=
    Lp.ext (.of_forall fun x ↦ by
      rw [dispFluxH1, coeFn_h1ValueL, coeFn_wkpValue1D, Wkp.value_firstOrder 1])
  rw [hval, wkpValue1D_wkpHilbertTransform, fracDerivOne1D_apply, h1DerivL_firstOrder_two,
    wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]

private lemma h1DerivL_dispFluxH1 (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    h1DerivL (dispFluxH1 w) =
      wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 (wkpDeriv1D 2 w))) := by
  have hder : h1DerivL (dispFluxH1 w) =
      wkpValue1D 1 (wkpDeriv1D 1 (wkpHilbertTransform 2 (wkpDeriv1D 2 w))) :=
    Lp.ext (.of_forall fun x ↦ by
      rw [dispFluxH1, coeFn_h1DerivL, coeFn_wkpValue1D, value_wkpDeriv1D 1])
  rw [hder, wkpDeriv1D_wkpHilbertTransform]

private lemma memLp_mul_of_bdd {f g : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M) (hg : MemLp g 2 (volume : Measure ℝ)) :
    MemLp (fun x ↦ f x * g x) 2 (volume : Measure ℝ) := by
  have hf := memLp_top_of_meas_bdd hf_meas hf_bdd
  refine (Lp.memLp (lpInftyMulL2 (hf.toLp f) (hg.toLp g))).ae_eq ?_
  filter_upwards [lpInftyMulL2_ae (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with x h1 h2 h3
  rw [h1, h2, h3]

private lemma wkpEval3_memLp (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    MemLp (fun x : ℝ ↦ wkpEval1D 3 (by omega) w x) 2 (volume : Measure ℝ) :=
  (Lp.memLp (wkpValue1D 3 w)).ae_eq (wkpValue1D_ae_eq_wkpEval1D 3 (by omega) w)

private lemma wkpEval3_deriv_memLp (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    MemLp (deriv (fun x : ℝ ↦ wkpEval1D 3 (by omega) w x)) 2 (volume : Measure ℝ) := by
  rw [deriv_wkpEval1D 2 (by omega) w]
  exact (Lp.memLp (wkpValue1D 2 (wkpDeriv1D 2 w))).ae_eq
    (wkpValue1D_ae_eq_wkpEval1D 2 (by omega) (wkpDeriv1D 2 w))

private lemma wkpEval3_bdd (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ∃ M : ℝ, ∀ x : ℝ, |wkpEval1D 3 (by omega) w x| ≤ M :=
  ⟨‖wkpEval1D 3 (by omega) w‖, fun x ↦ by
    simpa [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
      (wkpEval1D 3 (by omega) w).toBCF.norm_coe_le_norm x⟩

private lemma contDiff_wkpEval3_one (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ContDiff ℝ 1 (fun x : ℝ ↦ wkpEval1D 3 (by omega) w x) :=
  (contDiff_two_wkpEval1D w).of_le (by norm_num)

private lemma contDiff_potFlux {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ContDiff ℝ 1 (fun x : ℝ ↦ V x * wkpEval1D 3 (by omega) w x) :=
  hV.mul (contDiff_wkpEval3_one w)

private lemma memLp_potFlux {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    MemLp (fun x : ℝ ↦ V x * wkpEval1D 3 (by omega) w x) 2 volume :=
  memLp_mul_of_bdd hV.continuous.aestronglyMeasurable hV_bdd (wkpEval3_memLp w)

private lemma memLp_deriv_potFlux {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M')
    (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    MemLp (deriv (fun x : ℝ ↦ V x * wkpEval1D 3 (by omega) w x)) 2 volume := by
  have hder_eq : deriv (fun x ↦ V x * wkpEval1D 3 (by omega) w x) =
      fun x ↦ deriv V x * wkpEval1D 3 (by omega) w x +
        V x * deriv (fun y ↦ wkpEval1D 3 (by omega) w y) x := by
    ext x
    exact ((hV.differentiable one_ne_zero x).hasDerivAt.mul
      ((contDiff_wkpEval3_one w).differentiable one_ne_zero x).hasDerivAt).deriv
  rw [hder_eq]
  exact (memLp_mul_of_bdd hV.continuous_deriv_one.aestronglyMeasurable hdV_bdd
    (wkpEval3_memLp w)).add
    (memLp_mul_of_bdd hV.continuous.aestronglyMeasurable hV_bdd (wkpEval3_deriv_memLp w))

private def potFluxH1 {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M')
    (w : Wkp (volume : Measure ℝ) ⊤ 2 3) : W1p (volume : Measure ℝ) ⊤ 2 :=
  mkH1OfContDiff1 (contDiff_potFlux hV w) (memLp_potFlux hV hV_bdd w)
    (memLp_deriv_potFlux hV hV_bdd hdV_bdd w)

private lemma h1ValueL_potFluxH1_ae {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M')
    (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    (h1ValueL (potFluxH1 hV hV_bdd hdV_bdd w) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ V x * wkpValue1D 3 w x := by
  refine (h1ValueL_mkH1OfContDiff1_ae (contDiff_potFlux hV w) (memLp_potFlux hV hV_bdd w)
    (memLp_deriv_potFlux hV hV_bdd hdV_bdd w)).trans ?_
  filter_upwards [wkpValue1D_ae_eq_wkpEval1D 3 (by omega) w] with x hx
  rw [hx]

private lemma h1DerivL_potFluxH1_ae {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M')
    (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    (h1DerivL (potFluxH1 hV hV_bdd hdV_bdd w) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ deriv V x * wkpValue1D 3 w x + V x * wkpIterDeriv1D 1 3 (by omega) w x := by
  let f : ℝ → ℝ := fun x ↦ wkpEval1D 3 (by omega) w x
  have hf : ContDiff ℝ 1 f := contDiff_wkpEval3_one w
  refine (h1DerivL_mkH1OfContDiff1_ae (contDiff_potFlux hV w) (memLp_potFlux hV hV_bdd w)
    (memLp_deriv_potFlux hV hV_bdd hdV_bdd w)).trans ?_
  filter_upwards [wkpValue1D_ae_eq_wkpEval1D 3 (by omega) w,
    wkpValue1D_ae_eq_wkpEval1D 2 (by omega) (wkpDeriv1D 2 w)] with x hx hdx
  have hd : deriv (fun y ↦ V y * f y) x = deriv V x * f x + V x * deriv f x :=
    ((hV.differentiable one_ne_zero x).hasDerivAt.mul
      (hf.differentiable one_ne_zero x).hasDerivAt).deriv
  have hdf : deriv f x = wkpEval1D 2 (by omega) (wkpDeriv1D 2 w) x :=
    congrFun (deriv_wkpEval1D 2 (by omega) w) x
  dsimp only [f] at hd
  rw [hd, hdf, ← hx, ← hdx, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]

private lemma contDiff_burgersFlux (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ContDiff ℝ 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * (wkpEval1D 3 (by omega) w x) ^ 2) :=
  contDiff_const.mul ((contDiff_wkpEval3_one w).pow 2)

private lemma memLp_burgersFlux (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    MemLp (fun x : ℝ ↦ (1 / 2 : ℝ) * (wkpEval1D 3 (by omega) w x) ^ 2) 2 volume := by
  have hff := memLp_mul_of_bdd (contDiff_wkpEval3_one w).continuous.aestronglyMeasurable
    (wkpEval3_bdd w) (wkpEval3_memLp w)
  exact (hff.const_mul (1 / 2 : ℝ)).ae_eq (.of_forall fun x ↦ by dsimp only; ring)

private lemma memLp_deriv_burgersFlux (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    MemLp (deriv (fun x : ℝ ↦ (1 / 2 : ℝ) * (wkpEval1D 3 (by omega) w x) ^ 2)) 2 volume := by
  have hder_eq : deriv (fun x ↦ (1 / 2 : ℝ) * (wkpEval1D 3 (by omega) w x) ^ 2) =
      fun x ↦ wkpEval1D 3 (by omega) w x * deriv (fun y ↦ wkpEval1D 3 (by omega) w y) x := by
    ext x
    have hf' := ((contDiff_wkpEval3_one w).differentiable one_ne_zero x).hasDerivAt
    have hd := ((hf'.pow 2).const_mul (1 / 2 : ℝ)).deriv
    exact hd.trans (by ring)
  rw [hder_eq]
  exact memLp_mul_of_bdd (contDiff_wkpEval3_one w).continuous.aestronglyMeasurable
    (wkpEval3_bdd w) (wkpEval3_deriv_memLp w)

private def burgersFluxH1 (w : Wkp (volume : Measure ℝ) ⊤ 2 3) : W1p (volume : Measure ℝ) ⊤ 2 :=
  mkH1OfContDiff1 (contDiff_burgersFlux w) (memLp_burgersFlux w) (memLp_deriv_burgersFlux w)

private lemma h1ValueL_burgersFluxH1_ae (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    (h1ValueL (burgersFluxH1 w) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ (1 / 2 : ℝ) * (wkpValue1D 3 w x) ^ 2 := by
  refine (h1ValueL_mkH1OfContDiff1_ae (contDiff_burgersFlux w) (memLp_burgersFlux w)
    (memLp_deriv_burgersFlux w)).trans ?_
  filter_upwards [wkpValue1D_ae_eq_wkpEval1D 3 (by omega) w] with x hx
  rw [hx]

private lemma h1DerivL_burgersFluxH1_ae (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    (h1DerivL (burgersFluxH1 w) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ wkpValue1D 3 w x * wkpIterDeriv1D 1 3 (by omega) w x := by
  let f : ℝ → ℝ := fun x ↦ wkpEval1D 3 (by omega) w x
  have hf : ContDiff ℝ 1 f := contDiff_wkpEval3_one w
  refine (h1DerivL_mkH1OfContDiff1_ae (contDiff_burgersFlux w) (memLp_burgersFlux w)
    (memLp_deriv_burgersFlux w)).trans ?_
  filter_upwards [wkpValue1D_ae_eq_wkpEval1D 3 (by omega) w,
    wkpValue1D_ae_eq_wkpEval1D 2 (by omega) (wkpDeriv1D 2 w)] with x hx hdx
  have hd : deriv (fun y ↦ (1 / 2 : ℝ) * (f y) ^ 2) x = f x * deriv f x := by
    have h1 := (((hf.differentiable one_ne_zero x).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).deriv
    exact h1.trans (by ring)
  have hdf : deriv f x = wkpEval1D 2 (by omega) (wkpDeriv1D 2 w) x :=
    congrFun (deriv_wkpEval1D 2 (by omega) w) x
  dsimp only [f] at hd
  rw [hd, hdf, ← hx, ← hdx, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]

private def totalFluxH1 {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M')
    (w : Wkp (volume : Measure ℝ) ⊤ 2 3) : W1p (volume : Measure ℝ) ⊤ 2 :=
  dispFluxH1 w + potFluxH1 hV hV_bdd hdV_bdd w - burgersFluxH1 w

private lemma h1ValueL_totalFluxH1 {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M')
    (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    h1ValueL (totalFluxH1 hV hV_bdd hdV_bdd w) = pboFluxL2 V (Wkp.firstOrder 2 w) := by
  have hV_lp := memLp_top_of_meas_bdd hV.continuous.aestronglyMeasurable hV_bdd
  apply Lp.ext
  rw [totalFluxH1, map_sub, map_add, h1ValueL_dispFluxH1]
  set A := fracDerivOne1D (Wkp.firstOrder 2 w) + h1ValueL (potFluxH1 hV hV_bdd hdV_bdd w)
  set B := h1ValueL (burgersFluxH1 w)
  filter_upwards [Lp.coeFn_sub A B,
    Lp.coeFn_add (fracDerivOne1D (Wkp.firstOrder 2 w)) (h1ValueL (potFluxH1 hV hV_bdd hdV_bdd w)),
    h1ValueL_potFluxH1_ae hV hV_bdd hdV_bdd w, h1ValueL_burgersFluxH1_ae w,
    coeFn_pboFluxL2 hV_lp (Wkp.firstOrder 2 w)] with x hsub hadd hpot hburg hflux
  have hval : h1ValueL (Wkp.firstOrder 2 w) x = wkpValue1D 3 w x :=
    congrArg (fun f : Lp ℝ 2 volume ↦ f x) (h1ValueL_firstOrder_two w)
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hpot, hburg, hflux, hval]

private lemma h1DerivL_totalFluxH1_ae {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M')
    (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    (h1DerivL (totalFluxH1 hV hV_bdd hdV_bdd w) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 (wkpDeriv1D 2 w))) x +
        deriv V x * wkpValue1D 3 w x +
        V x * wkpIterDeriv1D 1 3 (by omega) w x -
        wkpValue1D 3 w x * wkpIterDeriv1D 1 3 (by omega) w x := by
  rw [totalFluxH1, map_sub, map_add, h1DerivL_dispFluxH1]
  set D0 := wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 (wkpDeriv1D 2 w)))
  set A := D0 + h1DerivL (potFluxH1 hV hV_bdd hdV_bdd w)
  set B := h1DerivL (burgersFluxH1 w)
  filter_upwards [Lp.coeFn_sub A B, Lp.coeFn_add D0 (h1DerivL (potFluxH1 hV hV_bdd hdV_bdd w)),
    h1DerivL_potFluxH1_ae hV hV_bdd hdV_bdd w, h1DerivL_burgersFluxH1_ae w]
    with x hsub hadd hpot hburg
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hpot, hburg]; ring

/-- Every strong `H³(ℝ)` solution of the perturbed Benjamin--Ono equation with bounded `C¹`
potential `V` (with bounded `deriv V`) projects via `Wkp.firstOrder 2` to a distributional `H¹(ℝ)`
solution (`IsPBOH1Solution`). -/
theorem IsPBOStrongH3Solution.isPBOH1Solution {V : ℝ → ℝ}
    {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hv : IsPBOStrongH3Solution V v)
    (hV : ContDiff ℝ 1 V) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M)
    (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M') :
    IsPBOH1Solution V (Wkp.firstOrder 2 (v 0)) (fun t ↦ Wkp.firstOrder 2 (v t)) := by
  obtain ⟨v_t, _, hv_deriv, hv_eq⟩ := hv.2
  have hV_lp := memLp_top_of_meas_bdd hV.continuous.aestronglyMeasurable hV_bdd
  have hcont : Continuous (fun t ↦ Wkp.firstOrder 2 (v t)) := by
    simp_rw [← Wkp.firstOrderL_apply]
    exact (Wkp.firstOrderL 2).continuous.comp hv.1
  refine ⟨hcont, rfl, fun φ hφ_diff hφ_supp t ↦ ?_⟩
  let φT : 𝓓((⊤ : Opens ℝ), ℝ) :=
    { toFun := φ
      contDiff' := hφ_diff
      hasCompactSupport' := hφ_supp
      tsupport_subset' := subset_univ _ }
  let wφ : W1p (volume : Measure ℝ) ⊤ 2 := W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φT
  have hw_val : (h1ValueL wφ : ℝ → ℝ) =ᵐ[volume] φ :=
    (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φT).mono
      fun x hx ↦ by rw [coeFn_h1ValueL, hx]; rfl
  have hw_der : (h1DerivL wφ : ℝ → ℝ) =ᵐ[volume] deriv φ :=
    (W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φT).mono
      fun x hx ↦ by rw [coeFn_h1DerivL, hx, gradient_eq_deriv']; rfl
  have hval_eq : ∀ s : ℝ, ∫ x : ℝ, h1ValueL (Wkp.firstOrder 2 (v s)) x * φ x =
      inner ℝ (h1ValueL (Wkp.firstOrder 2 (v s))) (h1ValueL wφ) := fun s ↦ by
    rw [L2.inner_def]
    exact integral_congr_ae (hw_val.mono fun x hx ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm])
  have hvt_eq : h1ValueL (v_t t) = h1DerivL (totalFluxH1 hV hV_bdd hdV_bdd (v t)) :=
    Lp.ext ((hv_eq t).trans (h1DerivL_totalFluxH1_ae hV hV_bdd hdV_bdd (v t)).symm)
  have hrhs_eq : -∫ x : ℝ, (fracDerivOne1D (Wkp.firstOrder 2 (v t)) x +
        V x * h1ValueL (Wkp.firstOrder 2 (v t)) x -
        (1 / 2 : ℝ) * (h1ValueL (Wkp.firstOrder 2 (v t)) x) ^ 2) * deriv φ x =
      inner ℝ (h1ValueL (v_t t)) (h1ValueL wφ) := by
    rw [hvt_eq, inner_h1DerivL_eq_neg_inner, h1ValueL_totalFluxH1, neg_inj, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_pboFluxL2 hV_lp (Wkp.firstOrder 2 (v t)), hw_der] with x hfx hdx
    rw [RCLike.inner_apply, conj_trivial, hfx, hdx, mul_comm]
  simp_rw [hval_eq]
  rw [hrhs_eq]
  exact ((h1ValueL.hasFDerivAt.comp_hasDerivAt t (hv_deriv t)).inner ℝ
    (hasDerivAt_const t (h1ValueL wφ))).congr_deriv (by simp)

private lemma inner_potFluxH1_self {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M')
    (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    inner ℝ (h1DerivL (potFluxH1 hV hV_bdd hdV_bdd w)) (h1ValueL (Wkp.firstOrder 2 w)) =
      (1 / 2 : ℝ) * ∫ x : ℝ, deriv V x * (wkpValue1D 3 w x) ^ 2 := by
  have hibp := inner_h1DerivL_eq_neg_inner (potFluxH1 hV hV_bdd hdV_bdd w) (Wkp.firstOrder 2 w)
  have hrhs : inner ℝ (h1ValueL (potFluxH1 hV hV_bdd hdV_bdd w))
      (h1DerivL (Wkp.firstOrder 2 w)) =
      ∫ x : ℝ, V x * wkpValue1D 3 w x * wkpIterDeriv1D 1 3 (by omega) w x := by
    rw [L2.inner_def, h1DerivL_firstOrder_two]
    refine integral_congr_ae ((h1ValueL_potFluxH1_ae hV hV_bdd hdV_bdd w).mono fun x hx ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]; ring
  have hint1 : Integrable (fun x : ℝ ↦ deriv V x * (wkpValue1D 3 w x) ^ 2) volume := by
    have hdV_lp := memLp_top_of_meas_bdd
      hV.continuous_deriv_one.aestronglyMeasurable hdV_bdd
    refine (L2.integrable_inner (lpInftyMulL2 (hdV_lp.toLp (deriv V)) (wkpValue1D 3 w))
      (wkpValue1D 3 w)).congr ?_
    filter_upwards [lpInftyMulL2_ae (hdV_lp.toLp (deriv V)) (wkpValue1D 3 w), hdV_lp.coeFn_toLp]
      with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hint2 : Integrable
      (fun x : ℝ ↦ V x * wkpValue1D 3 w x * wkpIterDeriv1D 1 3 (by omega) w x) volume := by
    have hV_lp := memLp_top_of_meas_bdd hV.continuous.aestronglyMeasurable hV_bdd
    refine (L2.integrable_inner (lpInftyMulL2 (hV_lp.toLp V) (wkpValue1D 3 w))
      (wkpIterDeriv1D 1 3 (by omega) w)).congr ?_
    filter_upwards [lpInftyMulL2_ae (hV_lp.toLp V) (wkpValue1D 3 w), hV_lp.coeFn_toLp]
      with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hlhs : inner ℝ (h1DerivL (potFluxH1 hV hV_bdd hdV_bdd w))
      (h1ValueL (Wkp.firstOrder 2 w)) =
      (∫ x : ℝ, deriv V x * (wkpValue1D 3 w x) ^ 2) +
        ∫ x : ℝ, V x * wkpValue1D 3 w x * wkpIterDeriv1D 1 3 (by omega) w x := by
    rw [L2.inner_def, h1ValueL_firstOrder_two, ← integral_add hint1 hint2]
    refine integral_congr_ae ((h1DerivL_potFluxH1_ae hV hV_bdd hdV_bdd w).mono fun x hx ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]; ring
  linarith

private lemma inner_burgersFluxH1_self (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    inner ℝ (h1DerivL (burgersFluxH1 w)) (h1ValueL (Wkp.firstOrder 2 w)) = 0 := by
  have hibp := inner_h1DerivL_eq_neg_inner (burgersFluxH1 w) (Wkp.firstOrder 2 w)
  set I : ℝ := ∫ x : ℝ, (wkpValue1D 3 w x) ^ 2 * wkpIterDeriv1D 1 3 (by omega) w x
  have hlhs : inner ℝ (h1DerivL (burgersFluxH1 w)) (h1ValueL (Wkp.firstOrder 2 w)) = I := by
    rw [L2.inner_def, h1ValueL_firstOrder_two]
    refine integral_congr_ae ((h1DerivL_burgersFluxH1_ae w).mono fun x hx ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]; ring
  have hrhs : inner ℝ (h1ValueL (burgersFluxH1 w)) (h1DerivL (Wkp.firstOrder 2 w)) =
      (1 / 2 : ℝ) * I := by
    rw [L2.inner_def, h1DerivL_firstOrder_two]
    refine (integral_congr_ae (f := fun x ↦ _)
      (g := fun x ↦ (1 / 2 : ℝ) * ((wkpValue1D 3 w x) ^ 2 * wkpIterDeriv1D 1 3 (by omega) w x))
      ((h1ValueL_burgersFluxH1_ae w).mono fun x hx ↦ ?_)).trans (integral_const_mul _ _)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]; ring
  linarith

/-- **Exact `L²(ℝ)` mass balance along strong `H³(ℝ)` solutions**:
`(d/dt) M(v(t)) = (1 / 2) ∫ x, V'(x) v(t, x)²`. -/
theorem IsPBOStrongH3Solution.hasDerivAt_pboMass {V : ℝ → ℝ}
    {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hv : IsPBOStrongH3Solution V v)
    (hV : ContDiff ℝ 1 V) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M)
    (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M') (t : ℝ) :
    HasDerivAt (fun s ↦ pboMass (wkpValue1D 3 (v s)))
      ((1 / 2 : ℝ) * ∫ x : ℝ, deriv V x * (wkpValue1D 3 (v t) x) ^ 2) t := by
  obtain ⟨v_t, _, hv_deriv, hv_eq⟩ := hv.2
  have hval_eq : ∀ s : ℝ, wkpValue1D 3 (v s) = h1ValueL (Wkp.firstOrder 2 (v s)) :=
    fun s ↦ (h1ValueL_firstOrder_two (v s)).symm
  have hd_lp : HasDerivAt (fun s ↦ wkpValue1D 3 (v s)) (h1ValueL (v_t t)) t := by
    simp_rw [hval_eq]; exact h1ValueL.hasFDerivAt.comp_hasDerivAt t (hv_deriv t)
  have hvt_eq : h1ValueL (v_t t) = h1DerivL (totalFluxH1 hV hV_bdd hdV_bdd (v t)) :=
    Lp.ext ((hv_eq t).trans (h1DerivL_totalFluxH1_ae hV hV_bdd hdV_bdd (v t)).symm)
  have hdisp0 : inner ℝ (h1DerivL (dispFluxH1 (v t)))
      (h1ValueL (Wkp.firstOrder 2 (v t))) = 0 := by
    rw [inner_h1DerivL_eq_neg_inner, h1ValueL_dispFluxH1, inner_fracDerivOne1D_h1DerivL_self,
      neg_zero]
  have hinner_eq : (1 / 2 : ℝ) * (2 * inner ℝ (wkpValue1D 3 (v t)) (h1ValueL (v_t t))) =
      (1 / 2 : ℝ) * ∫ x : ℝ, deriv V x * (wkpValue1D 3 (v t) x) ^ 2 := by
    rw [real_inner_comm, hvt_eq, hval_eq t, totalFluxH1, map_sub, map_add, inner_sub_left,
      inner_add_left, hdisp0, inner_potFluxH1_self hV hV_bdd hdV_bdd (v t),
      inner_burgersFluxH1_self (v t), ← hval_eq t]
    ring
  have hd_mass : HasDerivAt (fun s ↦ pboMass (wkpValue1D 3 (v s)))
      ((1 / 2 : ℝ) * (2 * inner ℝ (wkpValue1D 3 (v t)) (h1ValueL (v_t t)))) t := by
    simp_rw [pboMass_apply]
    exact hd_lp.norm_sq.const_mul (1 / 2 : ℝ)
  exact hd_mass.congr_deriv hinner_eq

/-- Conservation of `pboMass` along strong `H³(ℝ)` solutions whenever `deriv V = 0` (constant
potential, including the free Benjamin--Ono equation `V = 0`). -/
theorem IsPBOStrongH3Solution.pboMass_eq_init_of_deriv_eq_zero {V : ℝ → ℝ}
    {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hv : IsPBOStrongH3Solution V v)
    (hV : ContDiff ℝ 1 V) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M)
    (hdV0 : ∀ x : ℝ, deriv V x = 0) (t : ℝ) :
    pboMass (wkpValue1D 3 (v t)) = pboMass (wkpValue1D 3 (v 0)) := by
  have hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M' := ⟨0, fun x ↦ by simp [hdV0 x]⟩
  have hd0 : ∀ s : ℝ, HasDerivAt (fun r ↦ pboMass (wkpValue1D 3 (v r))) 0 s := fun s ↦
    (hv.hasDerivAt_pboMass hV hV_bdd hdV_bdd s).congr_deriv (by simp [hdV0])
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt) (fun s ↦ (hd0 s).deriv) t 0

/-! #### Time differentiation of `pboEnergy V` along `C¹(ℝ, H¹(ℝ))` curves -/

private def sqH1L2 (u : W1p (volume : Measure ℝ) ⊤ 2) : Lp ℝ 2 (volume : Measure ℝ) :=
  lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u)

private lemma sqH1L2_ae (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (sqH1L2 u : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ (h1ValueL u x) ^ 2 := by
  filter_upwards [lpInftyMulL2_ae (h1ToLInftyL u) (h1ValueL u), h1ToLInftyL_ae_eq u]
    with x h1 h2
  rw [sqH1L2, h1, h2, sq]

private lemma hasDerivAt_sqH1L2 {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    {u' : W1p (volume : Measure ℝ) ⊤ 2} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ sqH1L2 (u s))
      ((2 : ℝ) • lpInftyMulL2 (h1ToLInftyL (u t)) (h1ValueL u')) t := by
  have h1 : HasDerivAt (fun s ↦ h1ToLInftyL (u s)) (h1ToLInftyL u') t :=
    h1ToLInftyL.hasFDerivAt.comp_hasDerivAt t hu
  have h2 : HasDerivAt (fun s ↦ h1ValueL (u s)) (h1ValueL u') t :=
    h1ValueL.hasFDerivAt.comp_hasDerivAt t hu
  have hbilin := ((lpInftyMulL2.isBoundedBilinearMap.hasFDerivAt
    (h1ToLInftyL (u t), h1ValueL (u t))).comp t (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).hasDerivAt
  refine hbilin.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    lpInftyMulL2.isBoundedBilinearMap.deriv_apply]
  have hsymm : lpInftyMulL2 (h1ToLInftyL u') (h1ValueL (u t)) =
      lpInftyMulL2 (h1ToLInftyL (u t)) (h1ValueL u') := Lp.ext <| by
    filter_upwards [lpInftyMulL2_ae (h1ToLInftyL u') (h1ValueL (u t)), h1ToLInftyL_ae_eq u',
      lpInftyMulL2_ae (h1ToLInftyL (u t)) (h1ValueL u'), h1ToLInftyL_ae_eq (u t)]
      with x ha hb hc hd
    rw [ha, hb, hc, hd, mul_comm]
  rw [hsymm, two_smul]

private lemma hasDerivAt_cube_h1ValueL {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    {u' : W1p (volume : Measure ℝ) ⊤ 2} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, (h1ValueL (u s) x) ^ 3)
      (3 * inner ℝ (h1ValueL u') (sqH1L2 (u t))) t := by
  have heq : (fun s ↦ ∫ x : ℝ, (h1ValueL (u s) x) ^ 3) =
      fun s ↦ inner ℝ (sqH1L2 (u s)) (h1ValueL (u s)) := by
    ext s; rw [L2.inner_def]
    refine integral_congr_ae ((sqH1L2_ae (u s)).mono fun x hx ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]; ring
  rw [heq]
  have hval : HasDerivAt (fun s ↦ h1ValueL (u s)) (h1ValueL u') t :=
    h1ValueL.hasFDerivAt.comp_hasDerivAt t hu
  have hd := (hasDerivAt_sqH1L2 hu).inner ℝ hval
  refine hd.congr_deriv ?_
  have h1 : inner ℝ (sqH1L2 (u t)) (h1ValueL u') = inner ℝ (h1ValueL u') (sqH1L2 (u t)) :=
    real_inner_comm _ _
  have h2 : inner ℝ ((2 : ℝ) • lpInftyMulL2 (h1ToLInftyL (u t)) (h1ValueL u')) (h1ValueL (u t)) =
      2 * inner ℝ (h1ValueL u') (sqH1L2 (u t)) := by
    rw [inner_smul_left, conj_trivial, L2.inner_def, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (h1ToLInftyL (u t)) (h1ValueL u'), h1ToLInftyL_ae_eq (u t),
      sqH1L2_ae (u t)] with x ha hb hc
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ha, hb, hc]; ring
  linarith

/-- **Zero time-derivative of the perturbed Benjamin--Ono energy along strong `H³(ℝ)` solutions**:
`s ↦ pboEnergy V (W1p.toRealFracSobolev _ _ (Wkp.firstOrder 2 (v s)))` has derivative `0` at
every `t ∈ ℝ`. -/
theorem IsPBOStrongH3Solution.hasDerivAt_pboEnergy {V : ℝ → ℝ}
    {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hv : IsPBOStrongH3Solution V v)
    (hV : ContDiff ℝ 1 V) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M)
    (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M') (t : ℝ) :
    HasDerivAt
      (fun s ↦ pboEnergy V
        (W1p.toRealFracSobolev (by norm_num) (by norm_num) (Wkp.firstOrder 2 (v s)))) 0 t := by
  obtain ⟨v_t, _, hv_deriv, hv_eq⟩ := hv.2
  have hV_lp := memLp_top_of_meas_bdd hV.continuous.aestronglyMeasurable hV_bdd
  let ι := W1p.toRealFracSobolev (E := ℝ) (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let u : ℝ → W1p (volume : Measure ℝ) ⊤ 2 := fun s ↦ Wkp.firstOrder 2 (v s)
  have hu_deriv : HasDerivAt u (v_t t) t := hv_deriv t
  have hι_deriv : HasDerivAt (fun s ↦ ι (u s)) (ι (v_t t)) t :=
    ι.hasFDerivAt.comp_hasDerivAt t hu_deriv
  have hval_deriv : HasDerivAt (fun s ↦ h1ValueL (u s)) (h1ValueL (v_t t)) t :=
    h1ValueL.hasFDerivAt.comp_hasDerivAt t hu_deriv
  have htoLp_eq : ∀ w : W1p (volume : Measure ℝ) ⊤ 2, (ι w).toLp = h1ValueL w := fun w ↦
    Lp.ext (.of_forall fun x ↦
      (W1p.toLp_toRealFracSobolev_apply (by norm_num) (by norm_num) w x).trans
        (coeFn_h1ValueL w x).symm)
  -- 1. Dispersive seminorm piece `(1 / 2) |u(s)|_{H^{1/2}}²`.
  have hd_semi : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (ι (u s)).fracSeminormSq)
      (inner ℝ (h1ValueL (v_t t)) (fracDerivOne1D (u t))) t := by
    have hsemi_eq : (fun s ↦ (1 / 2 : ℝ) * (ι (u s)).fracSeminormSq) =
        fun s ↦ (1 / 2 : ℝ) * (‖ι (u s)‖ ^ 2 - ‖h1ValueL (u s)‖ ^ 2) := by
      ext s; rw [RealFracSobolev.norm_sq_eq, htoLp_eq (u s)]; ring
    rw [hsemi_eq]
    have hd := (hι_deriv.norm_sq.sub hval_deriv.norm_sq).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    rw [RealFracSobolev.inner_def, htoLp_eq (u t), htoLp_eq (v_t t),
      RealFracSobolev.fracDirichletForm_symm, ← inner_toLp_fracDerivOne1D (ι (v_t t)) (u t),
      htoLp_eq (v_t t)]
    ring
  -- 2. Cubic nonlinearity piece `(1 / 6) ∫ u(s)³`.
  have hd_cube : HasDerivAt (fun s ↦ (1 / 6 : ℝ) * ∫ x : ℝ, ((ι (u s)).toLp x) ^ 3)
      (inner ℝ (h1ValueL (v_t t)) ((1 / 2 : ℝ) • sqH1L2 (u t))) t := by
    have hcube_eq : (fun s ↦ (1 / 6 : ℝ) * ∫ x : ℝ, ((ι (u s)).toLp x) ^ 3) =
        fun s ↦ (1 / 6 : ℝ) * ∫ x : ℝ, (h1ValueL (u s) x) ^ 3 := by
      ext s; rw [htoLp_eq (u s)]
    rw [hcube_eq]
    refine ((hasDerivAt_cube_h1ValueL hu_deriv).const_mul (1 / 6 : ℝ)).congr_deriv ?_
    rw [inner_smul_right]; ring
  -- 3. Potential quadratic piece `(1 / 2) ∫ V u(s)²`.
  have hd_pot : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ x : ℝ, V x * ((ι (u s)).toLp x) ^ 2)
      (inner ℝ (h1ValueL (v_t t)) (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL (u t)))) t := by
    have hpot_eq : (fun s ↦ (1 / 2 : ℝ) * ∫ x : ℝ, V x * ((ι (u s)).toLp x) ^ 2) =
        fun s ↦ (1 / 2 : ℝ) *
          inner ℝ (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL (u s))) (h1ValueL (u s)) := by
      ext s; rw [htoLp_eq (u s), integral_mul_sq_eq_inner_lpInftyMulL2 hV_lp]
    rw [hpot_eq]
    have hdV_u : HasDerivAt (fun s ↦ lpInftyMulL2 (hV_lp.toLp V) (h1ValueL (u s)))
        (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL (v_t t))) t :=
      (lpInftyMulL2 (hV_lp.toLp V)).hasFDerivAt.comp_hasDerivAt t hval_deriv
    have hd := (hdV_u.inner ℝ hval_deriv).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    have hsymm : inner ℝ (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL (v_t t))) (h1ValueL (u t)) =
        inner ℝ (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL (u t))) (h1ValueL (v_t t)) := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [lpInftyMulL2_ae (hV_lp.toLp V) (h1ValueL (v_t t)),
        lpInftyMulL2_ae (hV_lp.toLp V) (h1ValueL (u t)), hV_lp.coeFn_toLp] with x h1 h2 h3
      rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, h1, h2, h3]; ring
    rw [hsymm, real_inner_comm]; ring
  -- Combine all three pieces and apply skew-symmetry `⟪∂_x Flux, Flux⟫_{L²} = 0`.
  have hvt_eq : h1ValueL (v_t t) = h1DerivL (totalFluxH1 hV hV_bdd hdV_bdd (v t)) :=
    Lp.ext ((hv_eq t).trans (h1DerivL_totalFluxH1_ae hV hV_bdd hdV_bdd (v t)).symm)
  have henergy_eq : (fun s ↦ pboEnergy V (ι (u s))) =
      fun s ↦ ((1 / 2 : ℝ) * (ι (u s)).fracSeminormSq -
        (1 / 6 : ℝ) * ∫ x : ℝ, ((ι (u s)).toLp x) ^ 3) +
        (1 / 2 : ℝ) * ∫ x : ℝ, V x * ((ι (u s)).toLp x) ^ 2 := by
    ext s; rw [pboEnergy_def, pboFreeEnergy_def]
  rw [henergy_eq]
  refine ((hd_semi.sub hd_cube).add hd_pot).congr_deriv ?_
  have hflux_sum : inner ℝ (h1ValueL (v_t t)) (fracDerivOne1D (u t)) -
      inner ℝ (h1ValueL (v_t t)) ((1 / 2 : ℝ) • sqH1L2 (u t)) +
      inner ℝ (h1ValueL (v_t t)) (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL (u t))) =
      inner ℝ (h1ValueL (v_t t)) (pboFluxL2 V (u t)) := by
    rw [pboFluxL2_of_memLp hV_lp (u t), inner_sub_right, inner_add_right]
    change inner ℝ (h1ValueL (v_t t)) (fracDerivOne1D (u t)) -
        inner ℝ (h1ValueL (v_t t)) ((1 / 2 : ℝ) • sqH1L2 (u t)) +
        inner ℝ (h1ValueL (v_t t)) (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL (u t))) =
      inner ℝ (h1ValueL (v_t t)) (fracDerivOne1D (u t)) +
        inner ℝ (h1ValueL (v_t t)) (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL (u t))) -
        inner ℝ (h1ValueL (v_t t)) ((1 / 2 : ℝ) • sqH1L2 (u t))
    ring
  rw [hflux_sum, hvt_eq, ← h1ValueL_totalFluxH1 hV hV_bdd hdV_bdd (v t),
    inner_h1DerivL_self_eq_zero]

/-- **Exact Hamiltonian energy conservation along strong `H³(ℝ)` solutions**:
`pboEnergy V (u(t)) = pboEnergy V (u(0))` for all `t ∈ ℝ`. -/
theorem IsPBOStrongH3Solution.pboEnergy_eq_init {V : ℝ → ℝ}
    {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hv : IsPBOStrongH3Solution V v)
    (hV : ContDiff ℝ 1 V) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M)
    (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M') (t : ℝ) :
    pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) (Wkp.firstOrder 2 (v t))) =
      pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) (Wkp.firstOrder 2 (v 0))) := by
  have hd0 := hv.hasDerivAt_pboEnergy hV hV_bdd hdV_bdd
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt) (fun s ↦ (hd0 s).deriv) t 0

/-! #### `L²(ℝ)` Grönwall uniqueness of strong `H³(ℝ)` solutions on `[0, T]` -/

private lemma abs_integral_mul_sq_le {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {B : ℝ} (hB : 0 ≤ B) (hg_bdd : ∀ᵐ x : ℝ ∂volume, |g x| ≤ B)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    |∫ x : ℝ, g x * (w x) ^ 2| ≤ B * ‖w‖ ^ 2 := by
  have hg_lp : MemLp g ∞ volume :=
    memLp_top_of_bound hg_meas B (hg_bdd.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hint_abs : Integrable (fun x : ℝ ↦ B * (w x) ^ 2) volume :=
    ((Lp.memLp w).integrable_sq).const_mul B
  have hmod : Integrable (fun x : ℝ ↦ |g x * (w x) ^ 2|) volume := by
    refine hint_abs.mono ((hg_meas.mul ((Lp.aestronglyMeasurable w).pow 2)).norm) ?_
    filter_upwards [hg_bdd] with x hx
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg (w x)), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hB (sq_nonneg (w x)))]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg (w x))
  calc |∫ x : ℝ, g x * (w x) ^ 2|
      ≤ ∫ x : ℝ, |g x * (w x) ^ 2| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x : ℝ ↦ g x * (w x) ^ 2)
    _ ≤ ∫ x : ℝ, B * (w x) ^ 2 := by
        refine integral_mono_ae hmod hint_abs (hg_bdd.mono fun x hx ↦ ?_)
        dsimp only; rw [abs_mul, abs_of_nonneg (sq_nonneg (w x))]
        exact mul_le_mul_of_nonneg_right hx (sq_nonneg (w x))
    _ = B * ‖w‖ ^ 2 := by
        rw [integral_const_mul, ← Lp.integral_norm_sq_eq_norm_sq w]
        congr 1; exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma abs_wkpIterDeriv1D_one_le (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ∀ᵐ x : ℝ ∂volume, |wkpIterDeriv1D 1 3 (by omega) w x| ≤ ‖w‖ := by
  filter_upwards [wkpValue1D_ae_eq_wkpEval1D 2 (by omega) (wkpDeriv1D 2 w)] with x hx
  have h1 : wkpIterDeriv1D 1 3 (by omega) w x = wkpValue1D 2 (wkpDeriv1D 2 w) x := by
    rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
  rw [h1, hx]
  have hle1 : |wkpEval1D 2 (by omega) (wkpDeriv1D 2 w) x| ≤
      ‖wkpEval1D 2 (by omega) (wkpDeriv1D 2 w)‖ := by
    simpa [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
      (wkpEval1D 2 (by omega) (wkpDeriv1D 2 w)).toBCF.norm_coe_le_norm x
  have hle2 : ‖wkpEval1D 2 (by omega) (wkpDeriv1D 2 w)‖ ≤ ‖w‖ := by
    rw [← wkpEval1D_lowerOrder 1 le_rfl (wkpDeriv1D 2 w)]
    exact (norm_wkpEval1D_le_norm _).trans
      ((Wkp.norm_lowerOrder_le 1 _).trans (norm_wkpDeriv1D_le 2 w))
  exact hle1.trans hle2

private lemma burgers_diff_inner_le (w₁ w₂ : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    |inner ℝ (h1DerivL (burgersFluxH1 w₁ - burgersFluxH1 w₂))
        (h1ValueL (Wkp.firstOrder 2 (w₁ - w₂)))| ≤
      (‖w₁‖ + ‖w₂‖) * ‖wkpValue1D 3 (w₁ - w₂)‖ ^ 2 := by
  set z := w₁ - w₂
  set d := wkpValue1D 3 z
  set u₁' := wkpIterDeriv1D 1 3 (by omega) w₁
  set u₂' := wkpIterDeriv1D 1 3 (by omega) w₂
  set d' := wkpIterDeriv1D 1 3 (by omega) z
  have hibp := inner_h1DerivL_eq_neg_inner (burgersFluxH1 z) (Wkp.firstOrder 2 w₂)
  have hdz_lhs : inner ℝ (h1DerivL (burgersFluxH1 z)) (h1ValueL (Wkp.firstOrder 2 w₂)) =
      ∫ x : ℝ, (wkpValue1D 3 w₂ x * d' x) * d x := by
    rw [L2.inner_def, h1ValueL_firstOrder_two]
    refine integral_congr_ae ((h1DerivL_burgersFluxH1_ae z).mono fun x hx ↦ ?_)
    dsimp only [d, d', z]; simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
  have hdz_rhs : inner ℝ (h1ValueL (burgersFluxH1 z)) (h1DerivL (Wkp.firstOrder 2 w₂)) =
      (1 / 2 : ℝ) * ∫ x : ℝ, u₂' x * (d x) ^ 2 := by
    rw [L2.inner_def, h1DerivL_firstOrder_two]
    refine (integral_congr_ae (f := fun x ↦ _)
      (g := fun x ↦ (1 / 2 : ℝ) * (u₂' x * (d x) ^ 2))
      ((h1ValueL_burgersFluxH1_ae z).mono fun x hx ↦ ?_)).trans (integral_const_mul _ _)
    dsimp only [d, u₂', z]; simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
  have hu₁'_bdd : ∀ᵐ x : ℝ ∂volume, |u₁' x| ≤ ‖w₁‖ := abs_wkpIterDeriv1D_one_le w₁
  have hu₂'_bdd : ∀ᵐ x : ℝ ∂volume, |u₂' x| ≤ ‖w₂‖ := abs_wkpIterDeriv1D_one_le w₂
  have hint_a : Integrable (fun x : ℝ ↦ u₁' x * (d x) ^ 2) volume := by
    have hm := memLp_top_of_bound (Lp.aestronglyMeasurable u₁') ‖w₁‖
      (hu₁'_bdd.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
    refine (L2.integrable_inner (lpInftyMulL2 (hm.toLp u₁') d) d).congr ?_
    filter_upwards [lpInftyMulL2_ae (hm.toLp u₁') d, hm.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hint_b : Integrable (fun x : ℝ ↦ (wkpValue1D 3 w₂ x * d' x) * d x) volume := by
    obtain ⟨M₂, hM₂⟩ := wkpEval3_bdd w₂
    have hm := memLp_top_of_bound (Lp.aestronglyMeasurable (wkpValue1D 3 w₂)) M₂
      ((wkpValue1D_ae_eq_wkpEval1D 3 (by omega) w₂).mono fun x hx ↦ by
        rw [hx, Real.norm_eq_abs]; exact hM₂ x)
    refine (L2.integrable_inner (lpInftyMulL2 (hm.toLp (wkpValue1D 3 w₂)) d') d).congr ?_
    filter_upwards [lpInftyMulL2_ae (hm.toLp (wkpValue1D 3 w₂)) d', hm.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hsplit : inner ℝ (h1DerivL (burgersFluxH1 w₁ - burgersFluxH1 w₂))
      (h1ValueL (Wkp.firstOrder 2 z)) =
      (∫ x : ℝ, u₁' x * (d x) ^ 2) - (1 / 2 : ℝ) * ∫ x : ℝ, u₂' x * (d x) ^ 2 := by
    have hsum : inner ℝ (h1DerivL (burgersFluxH1 w₁ - burgersFluxH1 w₂))
        (h1ValueL (Wkp.firstOrder 2 z)) =
        (∫ x : ℝ, u₁' x * (d x) ^ 2) + ∫ x : ℝ, (wkpValue1D 3 w₂ x * d' x) * d x := by
      rw [map_sub, L2.inner_def, h1ValueL_firstOrder_two, ← integral_add hint_a hint_b]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (h1DerivL (burgersFluxH1 w₁)) (h1DerivL (burgersFluxH1 w₂)),
        h1DerivL_burgersFluxH1_ae w₁, h1DerivL_burgersFluxH1_ae w₂,
        Lp.coeFn_sub (wkpValue1D 3 w₁) (wkpValue1D 3 w₂), Lp.coeFn_sub u₁' u₂']
        with x hsub hb1 hb2 hval_sub hder_sub
      have hd_x : d x = wkpValue1D 3 w₁ x - wkpValue1D 3 w₂ x := by
        dsimp only [d, z]; rw [map_sub, hval_sub, Pi.sub_apply]
      have hd'_x : d' x = u₁' x - u₂' x := by
        dsimp only [d', u₁', u₂', z]; rw [map_sub, hder_sub, Pi.sub_apply]
      dsimp only [d, z]
      rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hb1, hb2, hd_x, hd'_x]; ring
    linarith
  have h1 := abs_integral_mul_sq_le (Lp.aestronglyMeasurable u₁') (norm_nonneg w₁) hu₁'_bdd d
  have h2 := abs_integral_mul_sq_le (Lp.aestronglyMeasurable u₂') (norm_nonneg w₂) hu₂'_bdd d
  rw [hsplit]
  have htri : |(∫ x : ℝ, u₁' x * (d x) ^ 2) - (1 / 2 : ℝ) * ∫ x : ℝ, u₂' x * (d x) ^ 2| ≤
      |∫ x : ℝ, u₁' x * (d x) ^ 2| + (1 / 2 : ℝ) * |∫ x : ℝ, u₂' x * (d x) ^ 2| := by
    calc |(∫ x : ℝ, u₁' x * (d x) ^ 2) - (1 / 2 : ℝ) * ∫ x : ℝ, u₂' x * (d x) ^ 2|
        ≤ |∫ x : ℝ, u₁' x * (d x) ^ 2| + |(-1 / 2 : ℝ) * ∫ x : ℝ, u₂' x * (d x) ^ 2| := by
          simpa [sub_eq_add_neg, neg_div, neg_mul] using
            abs_add_le (∫ x : ℝ, u₁' x * (d x) ^ 2) (-(1 / 2 : ℝ) * ∫ x : ℝ, u₂' x * (d x) ^ 2)
      _ = |∫ x : ℝ, u₁' x * (d x) ^ 2| + (1 / 2 : ℝ) * |∫ x : ℝ, u₂' x * (d x) ^ 2| := by
          rw [abs_mul, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; ring
  nlinarith [norm_nonneg w₂, sq_nonneg ‖d‖]

private lemma strongH3_diff_deriv_le {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M) {M' : ℝ} (hM' : ∀ x : ℝ, |deriv V x| ≤ M')
    {w₁ w₂ : Wkp (volume : Measure ℝ) ⊤ 2 3} {w₁_t w₂_t : W1p (volume : Measure ℝ) ⊤ 2}
    (hw₁ : (h1ValueL w₁_t : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 (wkpDeriv1D 2 w₁))) x +
        deriv V x * wkpValue1D 3 w₁ x + V x * wkpIterDeriv1D 1 3 (by omega) w₁ x -
        wkpValue1D 3 w₁ x * wkpIterDeriv1D 1 3 (by omega) w₁ x)
    (hw₂ : (h1ValueL w₂_t : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 (wkpDeriv1D 2 w₂))) x +
        deriv V x * wkpValue1D 3 w₂ x + V x * wkpIterDeriv1D 1 3 (by omega) w₂ x -
        wkpValue1D 3 w₂ x * wkpIterDeriv1D 1 3 (by omega) w₂ x) :
    2 * inner ℝ (wkpValue1D 3 (w₁ - w₂)) (h1ValueL (w₁_t - w₂_t)) ≤
      (|M'| + 2 * (‖w₁‖ + ‖w₂‖)) * ‖wkpValue1D 3 (w₁ - w₂)‖ ^ 2 := by
  have hdV : ∃ B' : ℝ, ∀ x : ℝ, |deriv V x| ≤ B' := ⟨M', hM'⟩
  have hvt₁ : h1ValueL w₁_t = h1DerivL (totalFluxH1 hV hV_bdd hdV w₁) :=
    Lp.ext (hw₁.trans (h1DerivL_totalFluxH1_ae hV hV_bdd hdV w₁).symm)
  have hvt₂ : h1ValueL w₂_t = h1DerivL (totalFluxH1 hV hV_bdd hdV w₂) :=
    Lp.ext (hw₂.trans (h1DerivL_totalFluxH1_ae hV hV_bdd hdV w₂).symm)
  have hdisp_sub : dispFluxH1 w₁ - dispFluxH1 w₂ = dispFluxH1 (w₁ - w₂) := by
    simp only [dispFluxH1, ← Wkp.firstOrderL_apply, map_sub]
  have hpot_sub : h1DerivL (potFluxH1 hV hV_bdd hdV w₁ - potFluxH1 hV hV_bdd hdV w₂) =
      h1DerivL (potFluxH1 hV hV_bdd hdV (w₁ - w₂)) := by
    apply Lp.ext
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (h1DerivL (potFluxH1 hV hV_bdd hdV w₁))
        (h1DerivL (potFluxH1 hV hV_bdd hdV w₂)),
      h1DerivL_potFluxH1_ae hV hV_bdd hdV w₁, h1DerivL_potFluxH1_ae hV hV_bdd hdV w₂,
      h1DerivL_potFluxH1_ae hV hV_bdd hdV (w₁ - w₂),
      Lp.coeFn_sub (wkpValue1D 3 w₁) (wkpValue1D 3 w₂),
      Lp.coeFn_sub (wkpIterDeriv1D 1 3 (by omega) w₁) (wkpIterDeriv1D 1 3 (by omega) w₂)]
      with x hsub hp1 hp2 hpz hval_sub hder_sub
    have hv_x : wkpValue1D 3 (w₁ - w₂) x = wkpValue1D 3 w₁ x - wkpValue1D 3 w₂ x := by
      rw [map_sub, hval_sub, Pi.sub_apply]
    have hd_x : wkpIterDeriv1D 1 3 (by omega) (w₁ - w₂) x =
        wkpIterDeriv1D 1 3 (by omega) w₁ x - wkpIterDeriv1D 1 3 (by omega) w₂ x := by
      rw [map_sub, hder_sub, Pi.sub_apply]
    rw [hsub, Pi.sub_apply, hp1, hp2, hpz, hv_x, hd_x]; ring
  have hdisp0 : inner ℝ (h1DerivL (dispFluxH1 (w₁ - w₂)))
      (h1ValueL (Wkp.firstOrder 2 (w₁ - w₂))) = 0 := by
    rw [inner_h1DerivL_eq_neg_inner, h1ValueL_dispFluxH1, inner_fracDerivOne1D_h1DerivL_self,
      neg_zero]
  have hflux_diff : totalFluxH1 hV hV_bdd hdV w₁ - totalFluxH1 hV hV_bdd hdV w₂ =
      (dispFluxH1 w₁ - dispFluxH1 w₂) +
        (potFluxH1 hV hV_bdd hdV w₁ - potFluxH1 hV hV_bdd hdV w₂) -
        (burgersFluxH1 w₁ - burgersFluxH1 w₂) := by
    simp only [totalFluxH1]; abel
  have hsub_t : h1ValueL (w₁_t - w₂_t) =
      h1DerivL (dispFluxH1 (w₁ - w₂)) + h1DerivL (potFluxH1 hV hV_bdd hdV (w₁ - w₂)) -
        h1DerivL (burgersFluxH1 w₁ - burgersFluxH1 w₂) := by
    rw [map_sub, hvt₁, hvt₂, ← map_sub h1DerivL, hflux_diff, map_sub, map_add, hdisp_sub,
      hpot_sub]
  have hinner_diff : inner ℝ (wkpValue1D 3 (w₁ - w₂)) (h1ValueL (w₁_t - w₂_t)) =
      inner ℝ (h1DerivL (potFluxH1 hV hV_bdd hdV (w₁ - w₂)))
        (h1ValueL (Wkp.firstOrder 2 (w₁ - w₂))) -
      inner ℝ (h1DerivL (burgersFluxH1 w₁ - burgersFluxH1 w₂))
        (h1ValueL (Wkp.firstOrder 2 (w₁ - w₂))) := by
    rw [real_inner_comm, hsub_t, ← h1ValueL_firstOrder_two (w₁ - w₂), inner_sub_left,
      inner_add_left, hdisp0, zero_add]
  have hpot_le : 2 * inner ℝ (h1DerivL (potFluxH1 hV hV_bdd hdV (w₁ - w₂)))
      (h1ValueL (Wkp.firstOrder 2 (w₁ - w₂))) ≤ |M'| * ‖wkpValue1D 3 (w₁ - w₂)‖ ^ 2 := by
    rw [inner_potFluxH1_self hV hV_bdd hdV (w₁ - w₂), show (2 : ℝ) * ((1 / 2 : ℝ) * _) = _ by ring]
    exact (le_abs_self _).trans (abs_integral_mul_sq_le
      hV.continuous_deriv_one.aestronglyMeasurable (abs_nonneg M')
      (.of_forall fun x ↦ (hM' x).trans (le_abs_self M')) (wkpValue1D 3 (w₁ - w₂)))
  have hburg_le : -2 * inner ℝ (h1DerivL (burgersFluxH1 w₁ - burgersFluxH1 w₂))
      (h1ValueL (Wkp.firstOrder 2 (w₁ - w₂))) ≤
      2 * (‖w₁‖ + ‖w₂‖) * ‖wkpValue1D 3 (w₁ - w₂)‖ ^ 2 := by
    have h1 := burgers_diff_inner_le w₁ w₂
    have h2 := neg_le_abs (inner ℝ (h1DerivL (burgersFluxH1 w₁ - burgersFluxH1 w₂))
      (h1ValueL (Wkp.firstOrder 2 (w₁ - w₂))))
    linarith
  rw [hinner_diff]; linarith

/-- **Uniqueness of strong `H³(ℝ)` solutions on `[0, T]`**: if `v₁, v₂` are strong `H³(ℝ)`
solutions of the perturbed Benjamin--Ono equation with bounded `C¹` potential `V` (and bounded
`deriv V`) satisfying `v₁ 0 = v₂ 0`, then `v₁ t = v₂ t` for every `t ∈ [0, T]` (`0 ≤ T`). -/
theorem IsPBOStrongH3Solution.eq_of_init_eq {V : ℝ → ℝ}
    {v₁ v₂ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3}
    (hv₁ : IsPBOStrongH3Solution V v₁) (hv₂ : IsPBOStrongH3Solution V v₂)
    (hV : ContDiff ℝ 1 V) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M)
    (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M')
    (h0 : v₁ 0 = v₂ 0) {T : ℝ} (_hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    v₁ t = v₂ t := by
  obtain ⟨v₁_t, _, hv₁_deriv, hv₁_eq⟩ := hv₁.2
  obtain ⟨v₂_t, _, hv₂_deriv, hv₂_eq⟩ := hv₂.2
  obtain ⟨M', hM'⟩ := hdV_bdd
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hv₁.1.norm.add hv₂.1.norm).continuousOn (s := Icc 0 T))
  set K : ℝ := |M'| + 2 * max B 0
  let f : ℝ → ℝ := fun s ↦ ‖wkpValue1D 3 (v₁ s - v₂ s)‖ ^ 2
  let f' : ℝ → ℝ := fun s ↦
    2 * inner ℝ (wkpValue1D 3 (v₁ s - v₂ s)) (h1ValueL (v₁_t s - v₂_t s))
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    have hd_val : HasDerivAt (fun r ↦ wkpValue1D 3 (v₁ r - v₂ r))
        (h1ValueL (v₁_t s - v₂_t s)) s := by
      have heq : (fun r ↦ wkpValue1D 3 (v₁ r - v₂ r)) =
          fun r ↦ h1ValueL (Wkp.firstOrder 2 (v₁ r) - Wkp.firstOrder 2 (v₂ r)) := by
        ext r
        rw [← h1ValueL_firstOrder_two (v₁ r - v₂ r), ← Wkp.firstOrderL_apply, map_sub,
          Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]
      rw [heq]
      exact h1ValueL.hasFDerivAt.comp_hasDerivAt s ((hv₁_deriv s).sub (hv₂_deriv s))
    exact hd_val.norm_sq
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hf_deriv s).continuousAt).continuousOn
  have hf_slope : ∀ s ∈ Ico 0 T, ∀ r : ℝ, f' s < r →
      ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (f z - f s) < r := fun s _ r hr ↦ by
    have htend : Tendsto (fun z ↦ (z - s)⁻¹ * (f z - f s)) (𝓝[>] s) (𝓝 (f' s)) := by
      have h1 : Tendsto (fun z ↦ slope f s z) (𝓝[>] s) (𝓝 (f' s)) :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hf_deriv s).hasDerivWithinAt
      simpa [slope_def_field, div_eq_inv_mul] using h1
    exact ((tendsto_order.mp htend).2 r hr).frequently
  have hf0 : f 0 ≤ 0 := by simp [f, h0]
  have hf_bound : ∀ s ∈ Ico 0 T, f' s ≤ K * f s + 0 := fun s hs ↦ by
    rw [add_zero]
    have hdiff := strongH3_diff_deriv_le hV hV_bdd hM' (hv₁_eq s) (hv₂_eq s)
    have hBs : ‖v₁ s‖ + ‖v₂ s‖ ≤ B := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using
        hB s (Ico_subset_Icc_self hs)
    have hnorm_B : ‖v₁ s‖ + ‖v₂ s‖ ≤ max B 0 := hBs.trans (le_max_left B 0)
    have hmul : (|M'| + 2 * (‖v₁ s‖ + ‖v₂ s‖)) * f s ≤ K * f s :=
      mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (sq_nonneg _)
    exact hdiff.trans hmul
  have hle_zero : f t ≤ 0 := by
    have h := le_gronwallBound_of_liminf_deriv_right_le hf_cont hf_slope hf0 hf_bound t ht
    rwa [gronwallBound_ε0_δ0] at h
  have hf_eq0 : ‖wkpValue1D 3 (v₁ t - v₂ t)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hle_zero (sq_nonneg _))
  exact sub_eq_zero.mp (wkpValue1D_injective 3 ((norm_eq_zero.mp hf_eq0).trans (map_zero _).symm))

end StrongH3Solution

end BenjaminOno
