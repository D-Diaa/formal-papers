module

public import PaperLib.Analysis.FrequencyEnvelope.HardyAlgebra

/-!
# Angular-Frequency Bessel Norms and the One-Dimensional Riesz Derivative

This module develops the angular-frequency Bessel symbol
`((1 + (2π‖ξ‖)^2) / (1 + ‖ξ‖^2))^{s/2}`, the induced bounded multiplier `angWeightCLM` and its
inverse `angWeightInvCLM` on `H^{s}(E, F)`, the angular-frequency Sobolev norm `angSobolevNorm`
and inner product `angSobolevInner`, two-sided norm equivalence with `H^{s}(E, F)`, exact
constant-`1` one-dimensional derivative splitting, and the 1D Riesz absolute-derivative operator
`|D| = \mathcal{H} \partial_x`.

## Main declarations

* `BesselPotentialSpace.angBesselSymbol`, `BesselPotentialSpace.memLp_angBesselSymbol`: the
  angular Bessel symbol and its uniform `L^∞` bounds.
* `BesselPotentialSpace.angWeightCLM`, `BesselPotentialSpace.angWeightInvCLM`: mutually inverse
  angular-frequency Bessel multiplier operators on `H^{s}(E, F)`.
* `BesselPotentialSpace.angSobolevNorm`, `BesselPotentialSpace.angSobolevInner`: angular-frequency
  norm and inner product on `H^{s}(E, F)`, two-sided norm equivalence
  (`min_mul_norm_le_angSobolevNorm`, `angSobolevNorm_le_max_mul_norm`), inclusion monotonicity
  (`angSobolevNorm_inclusion_le`), and 1D derivative splitting (`angSobolevNorm_sq_add_deriv`).
* `BesselPotentialSpace.rieszAbsCLM`,
  `BesselPotentialSpace.rieszAbsCLM_eq_hilbertTransformCLM_derivCLM`,
  `BesselPotentialSpace.derivCLM_eq_neg_hilbertTransformCLM_rieszAbsCLM`,
  `BesselPotentialSpace.IsRealValued.rieszAbsCLM`: the 1D Riesz absolute-derivative operator
  `|D|`, its Hilbert-transform factorizations, angular-norm isometric equivalence with `∂_x`, and
  preservation of real-valuedness.
-/

public section

noncomputable section

open FourierTransform MeasureTheory ContinuousLinearMap
open scoped BesselPotentialSpace ENNReal

namespace BesselPotentialSpace

section AngSymbol

variable {E : Type*} [NormedAddCommGroup E]

/-- The angular-frequency Bessel symbol `((1 + (2π‖ξ‖)^2) / (1 + ‖ξ‖^2))^{s/2}`. -/
@[expose] def angBesselSymbol (s : ℝ) (ξ : E) : ℝ :=
  ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) / (1 + ‖ξ‖ ^ 2)) ^ (s / 2)

/-- Definitional unfolding of `BesselPotentialSpace.angBesselSymbol`. -/
theorem angBesselSymbol_def (s : ℝ) (ξ : E) :
    angBesselSymbol s ξ = ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) / (1 + ‖ξ‖ ^ 2)) ^ (s / 2) := rfl

private lemma one_le_angBesselRatio (ξ : E) :
    (1 : ℝ) ≤ (1 + (2 * Real.pi * ‖ξ‖) ^ 2) / (1 + ‖ξ‖ ^ 2) := by
  have hden : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [one_le_div hden]
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsq : ‖ξ‖ ^ 2 ≤ (2 * Real.pi * ‖ξ‖) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h2pi)
  linarith

private lemma angBesselRatio_le_sq (ξ : E) :
    (1 + (2 * Real.pi * ‖ξ‖) ^ 2) / (1 + ‖ξ‖ ^ 2) ≤ (2 * Real.pi) ^ 2 := by
  have hden : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
  nlinarith [sq_nonneg ‖ξ‖]

/-- Positivity of the angular Bessel symbol. -/
theorem angBesselSymbol_pos (s : ℝ) (ξ : E) : 0 < angBesselSymbol s ξ := by
  rw [angBesselSymbol_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_angBesselRatio ξ)) _

/-- Value of `angBesselSymbol` at order `0`. -/
@[simp] theorem angBesselSymbol_zero_order (ξ : E) : angBesselSymbol 0 ξ = 1 := by
  simp [angBesselSymbol_def]

/-- Reciprocal identity `angBesselSymbol (-s) ξ = (angBesselSymbol s ξ)⁻¹`. -/
theorem angBesselSymbol_neg_order (s : ℝ) (ξ : E) :
    angBesselSymbol (-s) ξ = (angBesselSymbol s ξ)⁻¹ := by
  rw [angBesselSymbol_def, angBesselSymbol_def, neg_div,
    Real.rpow_neg (le_trans zero_le_one (one_le_angBesselRatio ξ))]

/-- Evenness of the angular Bessel symbol in `ξ`. -/
theorem angBesselSymbol_neg (s : ℝ) (ξ : E) : angBesselSymbol s (-ξ) = angBesselSymbol s ξ := by
  simp [angBesselSymbol_def]

/-- Continuity of `angBesselSymbol s`. -/
theorem continuous_angBesselSymbol (s : ℝ) : Continuous (angBesselSymbol (E := E) s) := by
  change Continuous fun ξ : E ↦
    ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) / (1 + ‖ξ‖ ^ 2)) ^ (s / 2)
  refine Continuous.rpow_const (Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦ ?_)
    fun ξ ↦ ?_
  · positivity
  · left; exact (lt_of_lt_of_le zero_lt_one (one_le_angBesselRatio ξ)).ne'

/-- Uniform positive lower bound `min 1 ((2π)^s) ≤ angBesselSymbol s ξ`. -/
theorem min_le_angBesselSymbol (s : ℝ) (ξ : E) :
    min 1 ((2 * Real.pi) ^ s) ≤ angBesselSymbol s ξ := by
  rw [angBesselSymbol_def]
  have hratio_lo := one_le_angBesselRatio ξ
  have hratio_hi := angBesselRatio_le_sq ξ
  have hpow : ((2 * Real.pi) ^ 2) ^ (s / 2) = (2 * Real.pi) ^ s := by
    rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  rcases le_total 0 s with hs | hs
  · exact (min_le_left _ _).trans (Real.one_le_rpow hratio_lo (by positivity))
  · refine (min_le_right _ _).trans ?_
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hratio_lo) hratio_hi
      (by linarith)

/-- Uniform upper bound `angBesselSymbol s ξ ≤ max 1 ((2π)^s)`. -/
theorem angBesselSymbol_le_max (s : ℝ) (ξ : E) :
    angBesselSymbol s ξ ≤ max 1 ((2 * Real.pi) ^ s) := by
  rw [angBesselSymbol_def]
  have hratio_lo := one_le_angBesselRatio ξ
  have hratio_hi := angBesselRatio_le_sq ξ
  have hpow : ((2 * Real.pi) ^ 2) ^ (s / 2) = (2 * Real.pi) ^ s := by
    rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  rcases le_total 0 s with hs | hs
  · refine le_trans ?_ (le_max_right _ _)
    rw [← hpow]
    exact Real.rpow_le_rpow (le_trans zero_le_one hratio_lo) hratio_hi (by positivity)
  · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hratio_lo (by linarith))
      (le_max_left _ _)

end AngSymbol

section AngularNorm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- Essential boundedness of the angular Bessel symbol in `L^∞(E, ℂ)`. -/
theorem memLp_angBesselSymbol (s : ℝ) :
    MemLp (fun ξ : E ↦ (angBesselSymbol s ξ : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp
    (continuous_angBesselSymbol (E := E) s)).aestronglyMeasurable (max 1 ((2 * Real.pi) ^ s))
    (.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (angBesselSymbol_pos s ξ).le]
      exact angBesselSymbol_le_max s ξ)

/-- The angular-frequency weight multiplier on `H^{s}(E, F)`. -/
def angWeightCLM (s : ℝ) : H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  fourierMultiplierCLM s ((memLp_angBesselSymbol (E := E) s).toLp _)

/-- Defining formula for `BesselPotentialSpace.angWeightCLM`. -/
theorem angWeightCLM_def (s : ℝ) :
    angWeightCLM (E := E) (F := F) s =
      fourierMultiplierCLM s ((memLp_angBesselSymbol (E := E) s).toLp _) := by rfl

/-- The inverse angular-frequency weight multiplier on `H^{s}(E, F)`. -/
def angWeightInvCLM (s : ℝ) : H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  fourierMultiplierCLM s ((memLp_angBesselSymbol (E := E) (-s)).toLp _)

/-- Defining formula for `BesselPotentialSpace.angWeightInvCLM`. -/
theorem angWeightInvCLM_def (s : ℝ) :
    angWeightInvCLM (E := E) (F := F) s =
      fourierMultiplierCLM s ((memLp_angBesselSymbol (E := E) (-s)).toLp _) := by rfl

/-- Fourier representation of `angWeightCLM`. -/
theorem fourier_toLp_angWeightCLM (s : ℝ) (u : H^{s}(E, F)) :
    (𝓕 (angWeightCLM s u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (angBesselSymbol s ξ : ℂ) • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  rw [angWeightCLM_def, fourier_toLp_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_angBesselSymbol (E := E) s).toLp _)
    (𝓕 u.toLp), (memLp_angBesselSymbol (E := E) s).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]

/-- Fourier representation of `angWeightInvCLM`. -/
theorem fourier_toLp_angWeightInvCLM (s : ℝ) (u : H^{s}(E, F)) :
    (𝓕 (angWeightInvCLM s u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (angBesselSymbol (-s) ξ : ℂ) •
        (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  rw [angWeightInvCLM_def, fourier_toLp_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_angBesselSymbol (E := E) (-s)).toLp _)
    (𝓕 u.toLp), (memLp_angBesselSymbol (E := E) (-s)).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]

/-- Left-inverse composition `angWeightInvCLM s ∘L angWeightCLM s = id`. -/
@[simp] theorem angWeightInvCLM_comp_angWeightCLM (s : ℝ) :
    angWeightInvCLM (E := E) (F := F) s ∘L angWeightCLM s =
      ContinuousLinearMap.id ℂ H^{s}(E, F) := by
  ext1 u
  have hF : (𝓕 (angWeightInvCLM s (angWeightCLM s u)).toLp : Lp F 2 (volume : Measure E)) =
      (𝓕 u.toLp : Lp F 2 (volume : Measure E)) := Lp.ext <| by
    filter_upwards [fourier_toLp_angWeightInvCLM s (angWeightCLM s u),
      fourier_toLp_angWeightCLM s u] with ξ h₁ h₂
    rw [h₁, h₂, smul_smul, ← Complex.ofReal_mul, angBesselSymbol_neg_order,
      inv_mul_cancel₀ (angBesselSymbol_pos s ξ).ne', Complex.ofReal_one, one_smul]
  rw [comp_apply, id_apply]
  exact injective_toLp E F s 2 ((Lp.fourierTransformₗᵢ E F).injective hF)

/-- Right-inverse composition `angWeightCLM s ∘L angWeightInvCLM s = id`. -/
@[simp] theorem angWeightCLM_comp_angWeightInvCLM (s : ℝ) :
    angWeightCLM (E := E) (F := F) s ∘L angWeightInvCLM s =
      ContinuousLinearMap.id ℂ H^{s}(E, F) := by
  ext1 u
  have hF : (𝓕 (angWeightCLM s (angWeightInvCLM s u)).toLp : Lp F 2 (volume : Measure E)) =
      (𝓕 u.toLp : Lp F 2 (volume : Measure E)) := Lp.ext <| by
    filter_upwards [fourier_toLp_angWeightCLM s (angWeightInvCLM s u),
      fourier_toLp_angWeightInvCLM s u] with ξ h₁ h₂
    rw [h₁, h₂, smul_smul, ← Complex.ofReal_mul, angBesselSymbol_neg_order,
      mul_inv_cancel₀ (angBesselSymbol_pos s ξ).ne', Complex.ofReal_one, one_smul]
  rw [comp_apply, id_apply]
  exact injective_toLp E F s 2 ((Lp.fourierTransformₗᵢ E F).injective hF)

/-- At order `0`, `angWeightCLM 0` is the identity operator. -/
@[simp] theorem angWeightCLM_zero :
    angWeightCLM (E := E) (F := F) 0 = ContinuousLinearMap.id ℂ H^{0}(E, F) := by
  rw [angWeightCLM_def]
  have hm : ((memLp_angBesselSymbol (E := E) 0).toLp _) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    filter_upwards [(memLp_angBesselSymbol (E := E) 0).coeFn_toLp] with ξ hξ
    rw [hξ, angBesselSymbol_zero_order, Complex.ofReal_one]
  rw [fourierMultiplierCLM_of_ae_eq_const 0 hm, one_smul]

/-- The **angular-frequency Bessel norm** on `H^{s}(E, F)` corresponding to weight
`(1 + (2π‖ξ‖)^2)^{s/2}`. -/
@[expose] def angSobolevNorm (s : ℝ) (u : H^{s}(E, F)) : ℝ :=
  ‖angWeightCLM s u‖

/-- Definitional unfolding of `BesselPotentialSpace.angSobolevNorm`. -/
theorem angSobolevNorm_def (s : ℝ) (u : H^{s}(E, F)) :
    angSobolevNorm s u = ‖angWeightCLM s u‖ := rfl

/-- The **angular-frequency Bessel inner product** on `H^{s}(E, F)`. -/
@[expose] def angSobolevInner (s : ℝ) (u v : H^{s}(E, F)) : ℂ :=
  inner ℂ (angWeightCLM s u) (angWeightCLM s v)

/-- Definitional unfolding of `BesselPotentialSpace.angSobolevInner`. -/
theorem angSobolevInner_def (s : ℝ) (u v : H^{s}(E, F)) :
    angSobolevInner s u v = inner ℂ (angWeightCLM s u) (angWeightCLM s v) := rfl

/-- Nonnegativity of `angSobolevNorm`. -/
theorem angSobolevNorm_nonneg (s : ℝ) (u : H^{s}(E, F)) : 0 ≤ angSobolevNorm s u :=
  norm_nonneg _

/-- Value of `angSobolevNorm` at `0`. -/
@[simp] theorem angSobolevNorm_zero (s : ℝ) : angSobolevNorm s (0 : H^{s}(E, F)) = 0 := by
  simp [angSobolevNorm_def]

/-- Evenness of `angSobolevNorm` under negation. -/
@[simp] theorem angSobolevNorm_neg (s : ℝ) (u : H^{s}(E, F)) :
    angSobolevNorm s (-u) = angSobolevNorm s u := by
  simp [angSobolevNorm_def]

/-- Absolute homogeneity of `angSobolevNorm`. -/
@[simp] theorem angSobolevNorm_smul (s : ℝ) (c : ℂ) (u : H^{s}(E, F)) :
    angSobolevNorm s (c • u) = ‖c‖ * angSobolevNorm s u := by
  simp [angSobolevNorm_def, norm_smul]

/-- Triangle inequality for `angSobolevNorm`. -/
theorem angSobolevNorm_add_le (s : ℝ) (u v : H^{s}(E, F)) :
    angSobolevNorm s (u + v) ≤ angSobolevNorm s u + angSobolevNorm s v := by
  rw [angSobolevNorm_def, angSobolevNorm_def, angSobolevNorm_def, map_add]
  exact norm_add_le (angWeightCLM s u) (angWeightCLM s v)

/-- Definiteness of `angSobolevNorm`. -/
theorem angSobolevNorm_eq_zero_iff (s : ℝ) (u : H^{s}(E, F)) :
    angSobolevNorm s u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, angSobolevNorm_zero]⟩
  have h1 : angWeightCLM s u = 0 := norm_eq_zero.1 h
  have hcomp := congrArg (fun T ↦ T u) (angWeightInvCLM_comp_angWeightCLM (E := E) (F := F) s)
  rw [comp_apply, h1, map_zero, id_apply] at hcomp
  exact hcomp.symm

/-- Agreement of `angSobolevNorm 0` with the standard `H^{0}` norm. -/
@[simp] theorem angSobolevNorm_zero_order (u : H^{0}(E, F)) : angSobolevNorm 0 u = ‖u‖ := by
  simp [angSobolevNorm_def]

/-- Agreement of `angSobolevInner 0` with the standard `H^{0}` inner product. -/
@[simp] theorem angSobolevInner_zero_order (u v : H^{0}(E, F)) :
    angSobolevInner 0 u v = inner ℂ u v := by
  simp [angSobolevInner_def]

/-- Relation between `angSobolevNorm` squared and the real part of `angSobolevInner`. -/
theorem angSobolevNorm_sq_eq_re_inner (s : ℝ) (u : H^{s}(E, F)) :
    angSobolevNorm s u ^ 2 = Complex.re (angSobolevInner s u u) := by
  rw [angSobolevNorm_def, angSobolevInner_def, norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

private lemma norm_bessel_eq_eLpNorm_fourier (s : ℝ) (u : H^{s}(E, F)) :
    ‖u‖ = (eLpNorm (𝓕 u.toLp : Lp F 2 (volume : Measure E)) 2 volume).toReal := by
  rw [← norm_toLp_eq, ← Lp.norm_fourier_eq u.toLp, Lp.norm_def]

private lemma const_mul_norm_bessel_eq {c : ℝ} (hc : 0 ≤ c) {s : ℝ} (u : H^{s}(E, F)) :
    c * ‖u‖ = (ENNReal.ofReal c *
      eLpNorm (𝓕 u.toLp : Lp F 2 (volume : Measure E)) 2 volume).toReal := by
  rw [norm_bessel_eq_eLpNorm_fourier, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

private lemma eLpNorm_const_smul_fourier {c : ℝ} (hc : 0 ≤ c) {s : ℝ} (u : H^{s}(E, F)) :
    eLpNorm (fun ξ : E ↦ c • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ) 2 volume =
      ENNReal.ofReal c * eLpNorm (𝓕 u.toLp : Lp F 2 (volume : Measure E)) 2 volume := by
  change eLpNorm (c • ((𝓕 u.toLp : Lp F 2 (volume : Measure E)) : E → F)) 2 volume = _
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]

/-- Lower equivalence bound `min 1 ((2π)^s) * ‖u‖ ≤ angSobolevNorm s u`. -/
theorem min_mul_norm_le_angSobolevNorm (s : ℝ) (u : H^{s}(E, F)) :
    min 1 ((2 * Real.pi) ^ s) * ‖u‖ ≤ angSobolevNorm s u := by
  have hc : 0 ≤ min 1 ((2 * Real.pi) ^ s) := le_min zero_le_one (by positivity)
  rw [angSobolevNorm_def, const_mul_norm_bessel_eq hc,
    norm_bessel_eq_eLpNorm_fourier s (angWeightCLM s u)]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [← eLpNorm_const_smul_fourier hc]
  refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable (𝓕 u.toLp :
    Lp F 2 (volume : Measure E))).const_smul _) ?_
  filter_upwards [fourier_toLp_angWeightCLM s u] with ξ hξ
  rw [hξ, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (angBesselSymbol_pos s ξ).le, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_right (min_le_angBesselSymbol s ξ) (norm_nonneg _)

/-- Upper equivalence bound `angSobolevNorm s u ≤ max 1 ((2π)^s) * ‖u‖`. -/
theorem angSobolevNorm_le_max_mul_norm (s : ℝ) (u : H^{s}(E, F)) :
    angSobolevNorm s u ≤ max 1 ((2 * Real.pi) ^ s) * ‖u‖ := by
  have hc : 0 ≤ max 1 ((2 * Real.pi) ^ s) := le_max_of_le_left zero_le_one
  rw [angSobolevNorm_def, const_mul_norm_bessel_eq hc,
    norm_bessel_eq_eLpNorm_fourier s (angWeightCLM s u)]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) ?_
  rw [← eLpNorm_const_smul_fourier hc]
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable (𝓕 (angWeightCLM s u).toLp :
    Lp F 2 (volume : Measure E))) ?_
  filter_upwards [fourier_toLp_angWeightCLM s u] with ξ hξ
  rw [hξ, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (angBesselSymbol_pos s ξ).le, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_right (angBesselSymbol_le_max s ξ) (norm_nonneg _)

/-- Monotonicity of `angSobolevNorm` under Sobolev inclusions `H^{s} ↪ H^{r}` (`r ≤ s`) with
constant `1`. -/
theorem angSobolevNorm_inclusion_le {r s : ℝ} (h : r ≤ s) (u : H^{s}(E, F)) :
    angSobolevNorm r (inclusion h u) ≤ angSobolevNorm s u := by
  rw [angSobolevNorm_def, angSobolevNorm_def, norm_bessel_eq_eLpNorm_fourier,
    norm_bessel_eq_eLpNorm_fourier]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [fourier_toLp_angWeightCLM r (inclusion h u),
    fourier_toLp_inclusion h u, fourier_toLp_angWeightCLM s u] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, ← Complex.ofReal_mul, norm_smul, norm_smul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (angBesselSymbol_pos r ξ).le
      (by positivity)), Real.norm_of_nonneg (angBesselSymbol_pos s ξ).le]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hpos₁ : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hpos₂ : 0 < 1 + (2 * Real.pi * ‖ξ‖) ^ 2 := by positivity
  have h1 : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ ((r - s) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (2 * Real.pi * ‖ξ‖)])
      (by linarith)
  have hid : angBesselSymbol r ξ * (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) =
      (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ ((r - s) / 2) * angBesselSymbol s ξ := by
    rw [angBesselSymbol_def, angBesselSymbol_def, Real.div_rpow hpos₂.le hpos₁.le,
      Real.div_rpow hpos₂.le hpos₁.le,
      div_eq_mul_inv ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (r / 2)),
      div_eq_mul_inv ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2)),
      ← Real.rpow_neg hpos₁.le, ← Real.rpow_neg hpos₁.le]
    have hA : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (r / 2) =
        (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ ((r - s) / 2) *
          (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) := by
      rw [← Real.rpow_add hpos₂]; congr 1; ring
    have hB : (1 + ‖ξ‖ ^ 2) ^ (-(r / 2)) * (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) := by
      rw [← Real.rpow_add hpos₁]; congr 1; ring
    calc (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (r / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(r / 2)) *
          (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2)
        = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (r / 2) *
            ((1 + ‖ξ‖ ^ 2) ^ (-(r / 2)) * (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2)) := by ring
      _ = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ ((r - s) / 2) *
            ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(s / 2))) := by
          rw [hA, hB]; ring
  rw [hid]
  exact mul_le_of_le_one_left (angBesselSymbol_pos s ξ).le h1

private lemma norm_sq_eq_integral_fourier_sq {s : ℝ} (u : H^{s}(E, F)) :
    ‖u‖ ^ 2 = ∫ ξ : E, ‖(𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
  rw [← norm_toLp_eq, ← Lp.norm_fourier_eq u.toLp, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  exact integral_congr_ae (.of_forall fun ξ ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm)

/-- **Exact constant-1 1D derivative splitting** for `angSobolevNorm`:
`‖u‖_{ang, s+1}² = ‖u‖_{ang, s}² + ‖∂_x u‖_{ang, s}²`. -/
theorem angSobolevNorm_sq_add_deriv (s : ℝ) (u : H^{s + 1}(ℝ, F)) :
    angSobolevNorm (s + 1) u ^ 2 =
      angSobolevNorm s (inclusion (by linarith) u) ^ 2 +
        angSobolevNorm (s + 1 - 1) (derivCLM (s + 1) u) ^ 2 := by
  rw [angSobolevNorm_def, angSobolevNorm_def, angSobolevNorm_def, norm_sq_eq_integral_fourier_sq,
    norm_sq_eq_integral_fourier_sq, norm_sq_eq_integral_fourier_sq]
  have hi₁ : Integrable (fun ξ : ℝ ↦ ‖(𝓕 (angWeightCLM s (inclusion (by linarith) u)).toLp :
      Lp F 2 (volume : Measure ℝ)) ξ‖ ^ 2) :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  have hi₂ : Integrable (fun ξ : ℝ ↦
      ‖(𝓕 (angWeightCLM (s + 1 - 1) (derivCLM (s + 1) u)).toLp :
        Lp F 2 (volume : Measure ℝ)) ξ‖ ^ 2) :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  rw [← integral_add hi₁ hi₂]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toLp_angWeightCLM (s + 1) u,
    fourier_toLp_angWeightCLM s (inclusion (by linarith) u),
    fourier_toLp_inclusion (r := s) (s := s + 1) (by linarith) u,
    fourier_toLp_angWeightCLM (s + 1 - 1) (derivCLM (s + 1) u),
    fourier_toLp_derivCLM (s + 1) u] with ξ hL hI₁ hI₂ hD₁ hD₂
  rw [hL, hI₁, hI₂, hD₁, hD₂, show s + 1 - 1 = s by ring]
  simp only [norm_smul, Complex.norm_real, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_I,
    Real.norm_eq_abs, mul_one, mul_pow, abs_of_pos Real.pi_pos, sq_abs]
  have hpos₁ : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hadd : s - (s + 1) = -1 := by ring
  have hpow₁ : ((1 + ξ ^ 2) ^ ((s - (s + 1)) / 2)) ^ 2 = (1 + ξ ^ 2)⁻¹ := by
    rw [hadd, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos₁.le]
    norm_num [Real.rpow_neg_one]
  have hpow₂ : ((1 + ξ ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 = (1 + ξ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos₁.le]
    norm_num [Real.rpow_neg_one]
  have hsym : angBesselSymbol (s + 1) ξ ^ 2 =
      angBesselSymbol s ξ ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2) / (1 + ξ ^ 2)) := by
    rw [angBesselSymbol_def, angBesselSymbol_def, Real.norm_eq_abs, sq_abs]
    rw [← Real.rpow_natCast (_ ^ ((s + 1) / 2)) 2, ← Real.rpow_natCast (_ ^ (s / 2)) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have he1 : (s + 1) / 2 * (2 : ℕ) = s + 1 := by ring
    have he2 : s / 2 * (2 : ℕ) = s := by ring
    rw [he1, he2, Real.rpow_add (by positivity), Real.rpow_one]
    simp only [mul_pow, sq_abs]
  have h2pi : (2 * Real.pi * ξ) ^ 2 = 4 * Real.pi ^ 2 * ξ ^ 2 := by ring
  rw [hpow₁, hpow₂, hsym, div_eq_mul_inv, h2pi]
  ring

private def rieszAbsSymbol (ξ : ℝ) : ℂ :=
  ((2 * Real.pi * |ξ| * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

private lemma norm_rieszAbsSymbol_le (ξ : ℝ) : ‖rieszAbsSymbol ξ‖ ≤ 2 * Real.pi := by
  have h1 : (0 : ℝ) ≤ (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) := by positivity
  have h2 : |ξ| * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, div_le_one (by positivity), ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  rw [rieszAbsSymbol, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) h1)]
  calc 2 * Real.pi * |ξ| * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ)
      = 2 * Real.pi * (|ξ| * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
    _ ≤ 2 * Real.pi * 1 := by gcongr
    _ = 2 * Real.pi := mul_one _

/-- Essential boundedness of the 1D Riesz absolute-derivative symbol in `L^∞(ℝ, ℂ)`. -/
theorem memLp_rieszAbsSymbol :
    MemLp (fun ξ : ℝ ↦ ((2 * Real.pi * |ξ| * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
      ∞ (volume : Measure ℝ) := by
  refine memLp_top_of_bound ?_ (2 * Real.pi) (.of_forall norm_rieszAbsSymbol_le)
  refine (Complex.continuous_ofReal.comp ?_).aestronglyMeasurable
  refine (continuous_const.mul continuous_abs).mul
    ((continuous_const.add (continuous_id.pow 2)).rpow_const fun ξ ↦ Or.inl ?_)
  exact ne_of_gt (by positivity : (0 : ℝ) < 1 + id ξ ^ 2)

/-- The **1D Riesz absolute-derivative operator** `|D| : H^{s}(ℝ, F) →L[ℂ] H^{s - 1}(ℝ, F)`
with Fourier multiplier symbol `2π |ξ| (1 + ξ²)^{-1/2}`. -/
def rieszAbsCLM (s : ℝ) : H^{s}(ℝ, F) →L[ℂ] H^{s - 1}(ℝ, F) :=
  ((toLpₗᵢ ℝ F (s - 1) 2).symm.toContinuousLinearEquiv :
      Lp F 2 (volume : Measure ℝ) →L[ℂ] H^{s - 1}(ℝ, F)) ∘L
    Lp.fourierMultiplierCLM F (memLp_rieszAbsSymbol.toLp _) ∘L
    ((toLpₗᵢ ℝ F s 2).toContinuousLinearEquiv : H^{s}(ℝ, F) →L[ℂ] Lp F 2 (volume : Measure ℝ))

/-- Defining factorization of `BesselPotentialSpace.rieszAbsCLM`. -/
theorem rieszAbsCLM_def (s : ℝ) :
    rieszAbsCLM (F := F) s =
      ((toLpₗᵢ ℝ F (s - 1) 2).symm.toContinuousLinearEquiv :
          Lp F 2 (volume : Measure ℝ) →L[ℂ] H^{s - 1}(ℝ, F)) ∘L
        Lp.fourierMultiplierCLM F (memLp_rieszAbsSymbol.toLp _) ∘L
        ((toLpₗᵢ ℝ F s 2).toContinuousLinearEquiv :
          H^{s}(ℝ, F) →L[ℂ] Lp F 2 (volume : Measure ℝ)) := by rfl

/-- Characterization of `(rieszAbsCLM s u).toLp` as an `L²` Fourier multiplier. -/
@[simp, grind =] theorem toLp_rieszAbsCLM (s : ℝ) (u : H^{s}(ℝ, F)) :
    (rieszAbsCLM s u).toLp = Lp.fourierMultiplierCLM F (memLp_rieszAbsSymbol.toLp _) u.toLp := by
  rw [← toLpₗᵢ_apply, rieszAbsCLM_def]; simp

/-- On the Fourier side, `rieszAbsCLM s u` multiplies `𝓕 u.toLp` by
`2π |ξ| (1 + ξ ^ 2) ^ (-1 / 2)`. -/
theorem fourier_toLp_rieszAbsCLM (s : ℝ) (u : H^{s}(ℝ, F)) :
    (𝓕 (rieszAbsCLM s u).toLp : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (((2 * Real.pi * |ξ| * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) •
        (𝓕 u.toLp : Lp F 2 (volume : Measure ℝ)) ξ := by
  rw [toLp_rieszAbsCLM, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (memLp_rieszAbsSymbol.toLp _) (𝓕 u.toLp),
    memLp_rieszAbsSymbol.coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]

private lemma norm_rieszAbsFactor_eq (ξ : ℝ) :
    ‖(((2 * Real.pi * |ξ| * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))‖ =
      ‖(2 * Real.pi * Complex.I * ((ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))‖ := by
  have hpos : (0 : ℝ) ≤ (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) := by positivity
  simp [Complex.norm_real, Complex.norm_I, abs_of_pos Real.pi_pos, abs_of_nonneg hpos, mul_assoc]

/-- Isometry between `|D| u` and `∂_x u` in `H^{s - 1}(ℝ, F)`. -/
theorem norm_rieszAbsCLM_apply_eq_derivCLM (s : ℝ) (u : H^{s}(ℝ, F)) :
    ‖rieszAbsCLM s u‖ = ‖derivCLM s u‖ := by
  rw [norm_bessel_eq_eLpNorm_fourier, norm_bessel_eq_eLpNorm_fourier]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [fourier_toLp_rieszAbsCLM s u, fourier_toLp_derivCLM s u] with ξ h₁ h₂
  rw [h₁, h₂, norm_smul, norm_smul, norm_rieszAbsFactor_eq]

/-- Angular Bessel norm equality between `|D| u` and `∂_x u` at order `s - 1`. -/
theorem angSobolevNorm_rieszAbsCLM_eq_derivCLM (s : ℝ) (u : H^{s}(ℝ, F)) :
    angSobolevNorm (s - 1) (rieszAbsCLM s u) = angSobolevNorm (s - 1) (derivCLM s u) := by
  rw [angSobolevNorm_def, angSobolevNorm_def, norm_bessel_eq_eLpNorm_fourier,
    norm_bessel_eq_eLpNorm_fourier]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [fourier_toLp_angWeightCLM (s - 1) (rieszAbsCLM s u),
    fourier_toLp_rieszAbsCLM s u, fourier_toLp_angWeightCLM (s - 1) (derivCLM s u),
    fourier_toLp_derivCLM s u] with ξ hR₁ hR₂ hD₁ hD₂
  rw [hR₁, hR₂, hD₁, hD₂, norm_smul, norm_smul, norm_smul, norm_smul, norm_rieszAbsFactor_eq]

/-- Angular Bessel norm equality between `|D| u` and `∂_x u` at any lower order `r ≤ s - 1`. -/
theorem angSobolevNorm_inclusion_rieszAbsCLM_eq_derivCLM {r s : ℝ} (h : r ≤ s - 1)
    (u : H^{s}(ℝ, F)) :
    angSobolevNorm r (inclusion h (rieszAbsCLM s u)) =
      angSobolevNorm r (inclusion h (derivCLM s u)) := by
  rw [angSobolevNorm_def, angSobolevNorm_def, norm_bessel_eq_eLpNorm_fourier,
    norm_bessel_eq_eLpNorm_fourier]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [fourier_toLp_angWeightCLM r (inclusion h (rieszAbsCLM s u)),
    fourier_toLp_inclusion h (rieszAbsCLM s u), fourier_toLp_rieszAbsCLM s u,
    fourier_toLp_angWeightCLM r (inclusion h (derivCLM s u)),
    fourier_toLp_inclusion h (derivCLM s u), fourier_toLp_derivCLM s u] with
      ξ hR₁ hR₂ hR₃ hD₁ hD₂ hD₃
  rw [hR₁, hR₂, hR₃, hD₁, hD₂, hD₃]
  simp only [norm_smul]
  rw [norm_rieszAbsFactor_eq]

/-- **Factorization `|D| = \mathcal{H} \partial_x`** on `H^{s}(ℝ)`. -/
theorem rieszAbsCLM_eq_hilbertTransformCLM_derivCLM (s : ℝ) :
    rieszAbsCLM (F := ℂ) s = hilbertTransformCLM (s - 1) ∘L derivCLM s := by
  ext1 u
  have hF : (𝓕 (rieszAbsCLM s u).toLp : Lp ℂ 2 (volume : Measure ℝ)) =
      (𝓕 (hilbertTransformCLM (s - 1) (derivCLM s u)).toLp : Lp ℂ 2 (volume : Measure ℝ)) := by
    refine Lp.ext ?_
    have hH : 𝓕 (hilbertTransformCLM (s - 1) (derivCLM s u)).toLp =
        (TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 (derivCLM s u).toLp :
          Lp ℂ 2 (volume : Measure ℝ)) := by
      rw [hilbertTransformCLM_def, fourier_toLp_fourierMultiplierCLM]
    filter_upwards [fourier_toLp_rieszAbsCLM s u,
      hH ▸ Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (𝓕 (derivCLM s u).toLp),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ), fourier_toLp_derivCLM s u] with ξ hR hH_ae hSym hD
    rw [hR, hH_ae, Pi.smul_apply', hSym, hD, TauCeti.rieszSymbol_apply]
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
    by_cases hξ : ξ = 0
    · simp [hξ]
    · have habs : (ξ / |ξ|) * ξ = |ξ| := by
        rw [div_mul_eq_mul_div, ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ (abs_ne_zero.2 hξ)]
      have hmul : -Complex.I * ((ξ / |ξ| : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * ((ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) =
          ((2 * Real.pi * |ξ| * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
        calc -Complex.I * ((ξ / |ξ| : ℝ) : ℂ) *
              (2 * Real.pi * Complex.I * ((ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
            = -(Complex.I * Complex.I) * (2 * Real.pi *
                ((((ξ / |ξ|) * ξ) * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) := by push_cast; ring
          _ = ((2 * Real.pi * |ξ| * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
              rw [Complex.I_mul_I, neg_neg, habs]; push_cast; ring
      rw [← mul_assoc, hmul]
  rw [comp_apply]
  exact injective_toLp ℝ ℂ (s - 1) 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective hF)

/-- **Inverse factorization `∂_x = -\mathcal{H} |D|`** on `H^{s}(ℝ)`. -/
theorem derivCLM_eq_neg_hilbertTransformCLM_rieszAbsCLM (s : ℝ) :
    derivCLM (F := ℂ) s = -(hilbertTransformCLM (s - 1) ∘L rieszAbsCLM s) := by
  have hcomp : hilbertTransformCLM (s - 1) ∘L rieszAbsCLM (F := ℂ) s =
      (hilbertTransformCLM (s - 1) ∘L hilbertTransformCLM (s - 1)) ∘L derivCLM s := by
    rw [rieszAbsCLM_eq_hilbertTransformCLM_derivCLM s, ContinuousLinearMap.comp_assoc]
  rw [hilbertTransformCLM_comp_hilbertTransformCLM, neg_comp, id_comp] at hcomp
  rw [hcomp, neg_neg]

/-- `rieszAbsCLM` preserves `IsRealValued`. -/
theorem IsRealValued.rieszAbsCLM {s : ℝ} {u : H^{s}(ℝ)} (hu : u.IsRealValued) :
    (BesselPotentialSpace.rieszAbsCLM s u).IsRealValued := by
  rw [BesselPotentialSpace.rieszAbsCLM_eq_hilbertTransformCLM_derivCLM]
  exact hu.derivCLM.hilbertTransformCLM

end AngularNorm

end BesselPotentialSpace
