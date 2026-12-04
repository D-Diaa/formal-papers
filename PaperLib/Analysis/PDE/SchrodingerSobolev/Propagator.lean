module

public import PaperLib.Analysis.ScatteringDispersionEstimates.RetardedStrichartz
public import TauCeti.Analysis.PDE.Schrodinger.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.Schrodinger.Dispersive

/-!
# The Free Schrödinger Group, Laplacian Generator, and Rescaled Dispersion on `H^s`

This module develops the free Schrödinger group, distributional Laplacian, and rescaled dispersive
Strichartz estimates on Bessel-potential Sobolev spaces
`H^{s}(E, F) = BesselPotentialSpace E F s 2`:

1. The strongly continuous unitary free Schrödinger group `exp(i t Δ)` on `H^{s}(E, F)` across all
   real regularity orders `s`, together with its commutation with Sobolev inclusions, the
   distributional Laplacian `Δ : H^{s + 2}(E, F) →L[ℂ] H^{s}(E, F)`, the quantitative `H^{s + 2} →
   H^s` Lipschitz estimate, and the infinitesimal generator identity `d/dt exp(i t Δ) u = i Δ exp(i
   t Δ) u`.
2. Interval-localized dual and retarded Duhamel Strichartz estimates for the rescaled propagator
   `t ↦ exp(i γ t Δ)` (`γ ≠ 0`) on nontrivial finite-dimensional real inner product spaces, built
   on the imported rescaled dispersive decay theorem
   `TauCeti.hasDispersiveDecay_schrodingerPropagator_mul`.
3. Positive Gaussian and negative `γ = 0` sharpness witnesses.

## Main declarations

All declarations below reside in `namespace PaperLib.Analysis.PDE.SchrodingerSobolev`.

* `PaperLib.Analysis.PDE.SchrodingerSobolev.schrodingerPropagatorH`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.toLp_schrodingerPropagatorH`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.schrodingerPropagatorH_zero`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.schrodingerPropagatorH_add`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.norm_schrodingerPropagatorH_apply`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.continuous_schrodingerPropagatorH_apply`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.uniformContinuous_schrodingerPropagatorH_apply`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.continuous_schrodingerPropagatorH_uncurry`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.schrodingerPropagatorH_comp_inclusion`: the unitary
  `C₀`-group `exp(i t Δ)` on `H^{s}(E, F)` and its compatibility with
  `BesselPotentialSpace.inclusion`.
* `PaperLib.Analysis.PDE.SchrodingerSobolev.laplacianH`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.toDistr_laplacianH`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.norm_laplacianH_apply_le`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.norm_inclusion_schrodingerPropagatorH_sub_le`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.hasDerivAt_inclusion_schrodingerPropagatorH`: the
  distributional Laplacian `H^{s + 2}(E, F) →L[ℂ] H^{s}(E, F)`, quantitative `H^{s + 2} → H^s`
  Lipschitz bound, and infinitesimal generator theorem.
* `exists_enorm_intervalIntegral_schrodingerPropagator_mul_neg_le_of_admissible`,
  `exists_enorm_intervalIntegral_schrodingerPropagator_mul_sub_le_of_admissible`:
  interval-localized dual and retarded Duhamel Strichartz estimates for `S(γ ·)`.
* `PaperLib.Analysis.PDE.SchrodingerSobolev.exists_ne_zero_schrodingerPropagatorH_gaussian`,
  `PaperLib.Analysis.PDE.SchrodingerSobolev.not_hasDispersiveDecay_schrodingerPropagator_mul_zero`:
  positive and negative witnesses.
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform TemperedDistribution TauCeti
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace Laplacian

namespace PaperLib.Analysis.PDE.SchrodingerSobolev

/-! ### Part 1: Unitary `C₀`-group `schrodingerPropagatorH` on `H^{s}(E, F)` -/

section PropagatorH

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem toLp_toLpₗᵢ_symm (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    ((BesselPotentialSpace.toLpₗᵢ E F s 2).symm f).toLp = f := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]

private theorem norm_toLp_top_le_of_bound {f : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f ∞ (volume : Measure E)) (hb : ∀ ξ, ‖f ξ‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp _ hf, eLpNorm_exponent_top]
  · exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hb))
  · exact hf.aestronglyMeasurable

variable (F) in
/-- The free Schrödinger propagator `exp(i t Δ)` on the Bessel-potential Sobolev space
`H^{s}(E, F)`, obtained by conjugating `TauCeti.schrodingerPropagator F t` through the linear
isometry `BesselPotentialSpace.toLpₗᵢ E F s 2 : H^{s}(E, F) ≃ₗᵢ[ℂ] L²(E, F)`. -/
def schrodingerPropagatorH (s t : ℝ) : H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  ((BesselPotentialSpace.toLpₗᵢ E F s 2).symm.toContinuousLinearEquiv :
      Lp F 2 (volume : Measure E) →L[ℂ] H^{s}(E, F)) ∘L
    schrodingerPropagator F t ∘L
      ((BesselPotentialSpace.toLpₗᵢ E F s 2).toContinuousLinearEquiv :
        H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E))

/-- Definitional formula for `schrodingerPropagatorH`. -/
theorem schrodingerPropagatorH_def (s t : ℝ) :
    schrodingerPropagatorH (E := E) F s t =
      ((BesselPotentialSpace.toLpₗᵢ E F s 2).symm.toContinuousLinearEquiv :
          Lp F 2 (volume : Measure E) →L[ℂ] H^{s}(E, F)) ∘L
        schrodingerPropagator F t ∘L
          ((BesselPotentialSpace.toLpₗᵢ E F s 2).toContinuousLinearEquiv :
            H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E)) := by
  rfl

/-- Applying `schrodingerPropagatorH` commutes with taking the underlying `L²` Bessel representative
`u.toLp = J^s u`. -/
@[simp, grind =]
theorem toLp_schrodingerPropagatorH (s t : ℝ) (u : H^{s}(E, F)) :
    (schrodingerPropagatorH F s t u).toLp = schrodingerPropagator F t u.toLp := by
  simp only [schrodingerPropagatorH_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    BesselPotentialSpace.toLpₗᵢ_apply]
  exact toLp_toLpₗᵢ_symm s _

/-- At time `t = 0`, `schrodingerPropagatorH` is the identity operator on `H^{s}(E, F)`. -/
@[simp]
theorem schrodingerPropagatorH_zero (s : ℝ) :
    schrodingerPropagatorH (E := E) F s 0 = ContinuousLinearMap.id ℂ H^{s}(E, F) := by
  ext1 u; apply BesselPotentialSpace.injective_toLp E F s 2; simp

/-- **Group law** on `H^{s}(E, F)`: `S_s(t₁ + t₂) = S_s(t₁) ∘ S_s(t₂)`. -/
theorem schrodingerPropagatorH_add (s t₁ t₂ : ℝ) :
    schrodingerPropagatorH (E := E) F s (t₁ + t₂) =
      schrodingerPropagatorH F s t₁ ∘L schrodingerPropagatorH F s t₂ := by
  ext1 u; apply BesselPotentialSpace.injective_toLp E F s 2
  simp [schrodingerPropagator_def, phasePropagator_add_apply]

/-- Applied form of the group law on `H^{s}(E, F)`. -/
theorem schrodingerPropagatorH_add_apply (s t₁ t₂ : ℝ) (u : H^{s}(E, F)) :
    schrodingerPropagatorH F s (t₁ + t₂) u =
      schrodingerPropagatorH F s t₁ (schrodingerPropagatorH F s t₂ u) := by
  rw [schrodingerPropagatorH_add, ContinuousLinearMap.comp_apply]

/-- Left inverse identity `S_s(-t) (S_s(t) u) = u`. -/
@[simp]
theorem schrodingerPropagatorH_neg_apply_self (s t : ℝ) (u : H^{s}(E, F)) :
    schrodingerPropagatorH F s (-t) (schrodingerPropagatorH F s t u) = u := by
  rw [← schrodingerPropagatorH_add_apply, neg_add_cancel, schrodingerPropagatorH_zero,
    ContinuousLinearMap.id_apply]

/-- Right inverse identity `S_s(t) (S_s(-t) u) = u`. -/
@[simp]
theorem schrodingerPropagatorH_apply_neg_self (s t : ℝ) (u : H^{s}(E, F)) :
    schrodingerPropagatorH F s t (schrodingerPropagatorH F s (-t) u) = u := by
  simpa using schrodingerPropagatorH_neg_apply_self s (-t) u

/-- **Conservation of the `H^s` norm**: `schrodingerPropagatorH` is an exact isometry on
`H^{s}(E, F)`. -/
@[simp]
theorem norm_schrodingerPropagatorH_apply (s t : ℝ) (u : H^{s}(E, F)) :
    ‖schrodingerPropagatorH F s t u‖ = ‖u‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_schrodingerPropagatorH,
    schrodingerPropagator_def, norm_phasePropagator_apply, BesselPotentialSpace.norm_toLp_eq]

/-- The operator norm of `schrodingerPropagatorH F s t` on `H^{s}(E, F)` is at most `1`. -/
theorem norm_schrodingerPropagatorH_le (s t : ℝ) :
    ‖schrodingerPropagatorH (E := E) F s t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [norm_schrodingerPropagatorH_apply, one_mul]

/-- **Strong continuity** on `H^{s}(E, F)`: `t ↦ schrodingerPropagatorH F s t u` is continuous for
every `u ∈ H^{s}(E, F)`. -/
theorem continuous_schrodingerPropagatorH_apply (s : ℝ) (u : H^{s}(E, F)) :
    Continuous fun t : ℝ ↦ schrodingerPropagatorH F s t u := by
  have hfun : (fun t : ℝ ↦ schrodingerPropagatorH F s t u) =
      fun t ↦ (BesselPotentialSpace.toLpₗᵢ E F s 2).symm (schrodingerPropagator F t u.toLp) := by
    ext1 t; apply BesselPotentialSpace.injective_toLp E F s 2
    rw [toLp_schrodingerPropagatorH, toLp_toLpₗᵢ_symm]
  rw [hfun]
  exact (BesselPotentialSpace.toLpₗᵢ E F s 2).symm.continuous.comp
    (continuous_phasePropagator_apply laplacianSymbol u.toLp)

/-- **Uniform continuity** of orbits on `H^{s}(E, F)`: because `schrodingerPropagatorH` is an
isometric group, strong continuity at `0` upgrades to global uniform continuity on `ℝ`. -/
theorem uniformContinuous_schrodingerPropagatorH_apply (s : ℝ) (u : H^{s}(E, F)) :
    UniformContinuous fun t : ℝ ↦ schrodingerPropagatorH F s t u := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1
    ((continuous_schrodingerPropagatorH_apply s u).continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun {t₁ t₂} hdist ↦ ?_⟩
  have h0 := hcont (by simpa [Real.dist_eq] using hdist : dist (t₁ - t₂) 0 < δ)
  rw [dist_eq_norm, schrodingerPropagatorH_zero, ContinuousLinearMap.id_apply] at h0
  have hfact : schrodingerPropagatorH F s t₁ u - schrodingerPropagatorH F s t₂ u =
      schrodingerPropagatorH F s t₂ (schrodingerPropagatorH F s (t₁ - t₂) u - u) := by
    rw [map_sub, ← schrodingerPropagatorH_add_apply, add_sub_cancel]
  rwa [dist_eq_norm, hfact, norm_schrodingerPropagatorH_apply]

/-- **Joint continuity** of `(t, u) ↦ schrodingerPropagatorH F s t u` on `ℝ × H^{s}(E, F)`. -/
theorem continuous_schrodingerPropagatorH_uncurry (s : ℝ) :
    Continuous fun p : ℝ × H^{s}(E, F) ↦ schrodingerPropagatorH F s p.1 p.2 := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, u₀⟩ ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1
    ((continuous_schrodingerPropagatorH_apply s u₀).continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun ⟨t, u⟩ h ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 : dist (schrodingerPropagatorH F s t u) (schrodingerPropagatorH F s t u₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub, norm_schrodingerPropagatorH_apply, ← dist_eq_norm]
    exact h.2.trans_le (min_le_right _ _)
  have h2 := hcont (h.1.trans_le (min_le_left _ _))
  exact (dist_triangle _ (schrodingerPropagatorH F s t u₀) _).trans_lt (by linarith)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_besselWeight (a : ℝ) :
    Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ a : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp <|
    (by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'

private theorem memLp_besselWeight_sub {r s : ℝ} (h : r ≤ s) :
    MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)) ∞ volume := by
  refine memLp_top_of_bound (continuous_besselWeight ((r - s) / 2)).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by simp)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)

private theorem toLp_inclusion_eq_fourierMultiplierCLM {r s : ℝ} (h : r ≤ s) (u : H^{s}(E, F)) :
    (BesselPotentialSpace.inclusion h u).toLp =
      Lp.fourierMultiplierCLM F ((memLp_besselWeight_sub (E := E) h).toLp _) u.toLp := by
  have hw : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [← (BesselPotentialSpace.inclusion h u).bessel_toDistr_eq_toLp,
    BesselPotentialSpace.toDistr_inclusion,
    ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp hw (memLp_besselWeight_sub h)]
  change besselPotential E F r u.toDistr = besselPotential E F (r - s) (u.toLp : 𝓢'(E, F))
  rw [← u.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply, add_sub_cancel]

/-- **Compatibility with Sobolev inclusions**: for `r ≤ s`, the free Schrödinger propagator
commutes with `BesselPotentialSpace.inclusion h : H^{s}(E, F) →L[ℂ] H^{r}(E, F)`. -/
@[simp]
theorem schrodingerPropagatorH_comp_inclusion {r s : ℝ} (h : r ≤ s) (t : ℝ) (u : H^{s}(E, F)) :
    BesselPotentialSpace.inclusion h (schrodingerPropagatorH F s t u) =
      schrodingerPropagatorH F r t (BesselPotentialSpace.inclusion h u) := by
  apply BesselPotentialSpace.injective_toLp E F r 2
  rw [toLp_inclusion_eq_fourierMultiplierCLM h, toLp_schrodingerPropagatorH,
    toLp_schrodingerPropagatorH, toLp_inclusion_eq_fourierMultiplierCLM h,
    schrodingerPropagator_def]
  exact (DFunLike.congr_fun
    (phasePropagator_comp_fourierMultiplierCLM (F := F) laplacianSymbol t
      ((memLp_besselWeight_sub (E := E) h).toLp _)) u.toLp).symm

/-! ### Part 2: Distributional Laplacian `laplacianH`, Lipschitz bound, and generator theorem -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_laplacianBesselSymbol_le (ξ : E) :
    ‖(((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ)‖ ≤ 4 * Real.pi ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (by positivity), abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]

private theorem memLp_laplacianBesselSymbol :
    MemLp (fun ξ : E ↦ (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ)) ∞ volume := by
  have hcont : Continuous fun ξ : E ↦
      (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp <| Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦
      (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  exact memLp_top_of_bound hcont.aestronglyMeasurable (4 * Real.pi ^ 2)
    (Eventually.of_forall norm_laplacianBesselSymbol_le)

variable (F) in
/-- The **distributional Laplacian** `Δ : H^{s + 2}(E, F) →L[ℂ] H^{s}(E, F)`, realized via the
bounded `L²` Fourier multiplier with symbol `-4π² ‖ξ‖² / (1 + ‖ξ‖²)` conjugated by the Bessel
isometries `toLpₗᵢ`. -/
def laplacianH (s : ℝ) : H^{s + 2}(E, F) →L[ℂ] H^{s}(E, F) :=
  ((BesselPotentialSpace.toLpₗᵢ E F s 2).symm.toContinuousLinearEquiv :
      Lp F 2 (volume : Measure E) →L[ℂ] H^{s}(E, F)) ∘L
    Lp.fourierMultiplierCLM F ((memLp_laplacianBesselSymbol (E := E)).toLp _) ∘L
      ((BesselPotentialSpace.toLpₗᵢ E F (s + 2) 2).toContinuousLinearEquiv :
        H^{s + 2}(E, F) →L[ℂ] Lp F 2 (volume : Measure E))

private theorem toLp_laplacianH (s : ℝ) (u : H^{s + 2}(E, F)) :
    (laplacianH F s u).toLp =
      Lp.fourierMultiplierCLM F ((memLp_laplacianBesselSymbol (E := E)).toLp _) u.toLp := by
  simp only [laplacianH, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply]
  exact toLp_toLpₗᵢ_symm s _

/-- The underlying tempered distribution of `laplacianH F s u` is the distributional Laplacian
`Δ u.toDistr`. -/
@[simp]
theorem toDistr_laplacianH (s : ℝ) (u : H^{s + 2}(E, F)) :
    (laplacianH F s u).toDistr = Δ u.toDistr := by
  have hg : (fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hsymb : (fun ξ : E ↦ (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ)) =
      ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) •
        fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) := by
    ext ξ; simp only [Pi.smul_apply, smul_eq_mul, Real.rpow_neg_one]; push_cast; ring
  have h2 : (fun ξ : E ↦ (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ))
      |>.HasTemperateGrowth := by rw [hsymb]; fun_prop
  have hbessel : besselPotential E F s (laplacianH F s u).toDistr =
      besselPotential E F s (Δ u.toDistr) := by
    rw [(laplacianH F s u).bessel_toDistr_eq_toLp, toLp_laplacianH,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp h2 memLp_laplacianBesselSymbol,
      ← u.bessel_toDistr_eq_toLp]
    have hcomp : besselPotential E F s (Δ u.toDistr) =
        besselPotential E F (s + 2) (besselPotential E F (-2) (Δ u.toDistr)) := by
      rw [besselPotential_besselPotential_apply, show -2 + (s + 2) = s by ring]
    rw [hcomp, besselPotential_neg_two_laplacian_eq, ContinuousLinearMap.map_smul_of_tower]
    have hcomm : besselPotential E F (s + 2)
        (TemperedDistribution.fourierMultiplierCLM F
          (fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)) u.toDistr) =
        TemperedDistribution.fourierMultiplierCLM F
          (fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ))
          (besselPotential E F (s + 2) u.toDistr) := by
      rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg
          (by fun_prop),
        mul_comm, ← TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
          (by fun_prop) hg]
    rw [hcomm, ← Complex.coe_smul (-(2 * Real.pi) ^ 2), hsymb,
      TemperedDistribution.fourierMultiplierCLM_smul hg, smul_apply]
  simpa using congrArg (besselPotential E F (-s)) hbessel

/-- Operator-norm bound for the distributional Laplacian `Δ : H^{s + 2}(E, F) →L[ℂ] H^{s}(E, F)`. -/
theorem norm_laplacianH_apply_le (s : ℝ) (u : H^{s + 2}(E, F)) :
    ‖laplacianH F s u‖ ≤ 4 * Real.pi ^ 2 * ‖u‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_laplacianH, ← BesselPotentialSpace.norm_toLp_eq u]
  exact (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans <|
    mul_le_mul_of_nonneg_right
      (norm_toLp_top_le_of_bound (by positivity) memLp_laplacianBesselSymbol
        norm_laplacianBesselSymbol_le) (norm_nonneg _)

private theorem norm_exp_I_ofReal_sub_one_le (θ : ℝ) :
    ‖Complex.exp (((θ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hder (r : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((r : ℂ) * Complex.I)) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I r := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).mul_const
        Complex.I
    simpa [mul_comm] using h1.cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun r _ ↦ hder r) ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun r : ℝ ↦ Complex.I * Complex.exp ((r : ℂ) * Complex.I)) (a := 0) (b := θ)
    fun r _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_phaseSymbol_sub_one_le (h : ℝ) (ξ : E) :
    ‖phaseSymbol laplacianSymbol h ξ - 1‖ ≤ 4 * Real.pi ^ 2 * |h| * ‖ξ‖ ^ 2 := by
  rw [phaseSymbol_apply, laplacianSymbol_apply]
  refine (norm_exp_I_ofReal_sub_one_le _).trans_eq ?_
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2),
    abs_of_nonneg (sq_nonneg ‖ξ‖)]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_besselWeight_mul_phase_sub_le (s t₁ t₂ : ℝ) (ξ : E) :
    ‖(((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ) *
        (phaseSymbol laplacianSymbol t₁ ξ - phaseSymbol laplacianSymbol t₂ ξ)‖ ≤
      4 * Real.pi ^ 2 * |t₁ - t₂| := by
  have hdiff : phaseSymbol laplacianSymbol t₁ ξ - phaseSymbol laplacianSymbol t₂ ξ =
      phaseSymbol laplacianSymbol t₂ ξ * (phaseSymbol laplacianSymbol (t₁ - t₂) ξ - 1) := by
    rw [mul_sub, mul_one, ← phaseSymbol_add, add_sub_cancel]
  have hwt : ‖(((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ)‖ = (1 + ‖ξ‖ ^ 2)⁻¹ := by
    rw [show (s - (s + 2)) / 2 = (-1 : ℝ) by ring, Real.rpow_neg_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hwt, hdiff, norm_mul, norm_phaseSymbol, one_mul]
  calc (1 + ‖ξ‖ ^ 2)⁻¹ * ‖phaseSymbol laplacianSymbol (t₁ - t₂) ξ - 1‖
      ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * (4 * Real.pi ^ 2 * |t₁ - t₂| * ‖ξ‖ ^ 2) := by
          gcongr; exact norm_phaseSymbol_sub_one_le (t₁ - t₂) ξ
    _ = 4 * Real.pi ^ 2 * |t₁ - t₂| * (‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) := by ring
    _ ≤ 4 * Real.pi ^ 2 * |t₁ - t₂| := by
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one (by positivity)]; linarith

/-- **Quantitative `H^{s + 2} → H^s` Lipschitz estimate** for the free Schrödinger propagator:
`‖inclusion (S(t₁) u - S(t₂) u)‖_{H^s} ≤ 4π² |t₁ - t₂| ‖u‖_{H^{s + 2}}`. -/
theorem norm_inclusion_schrodingerPropagatorH_sub_le (s t₁ t₂ : ℝ) (u : H^{s + 2}(E, F)) :
    ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2)
      (schrodingerPropagatorH F (s + 2) t₁ u - schrodingerPropagatorH F (s + 2) t₂ u)‖ ≤
      4 * Real.pi ^ 2 * |t₁ - t₂| * ‖u‖ := by
  have hsle : s ≤ s + 2 := by linarith
  have hsym_mem : MemLp
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ) *
        (phaseSymbol laplacianSymbol t₁ ξ - phaseSymbol laplacianSymbol t₂ ξ)) ∞ volume := by
    have hcont : Continuous fun ξ : E ↦
        (((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ) *
          (phaseSymbol laplacianSymbol t₁ ξ - phaseSymbol laplacianSymbol t₂ ξ) :=
      (continuous_besselWeight ((s - (s + 2)) / 2)).mul
        ((continuous_phaseSymbol laplacianSymbol t₁).sub
          (continuous_phaseSymbol laplacianSymbol t₂))
    exact memLp_top_of_bound hcont.aestronglyMeasurable (4 * Real.pi ^ 2 * |t₁ - t₂|)
      (Eventually.of_forall fun ξ ↦ norm_besselWeight_mul_phase_sub_le s t₁ t₂ ξ)
  have htoLp : (BesselPotentialSpace.inclusion hsle
      (schrodingerPropagatorH F (s + 2) t₁ u - schrodingerPropagatorH F (s + 2) t₂ u)).toLp =
      Lp.fourierMultiplierCLM F (hsym_mem.toLp _) u.toLp := by
    apply (Lp.fourierTransformₗᵢ E F).injective
    have hF : ∀ f : Lp F 2 (volume : Measure E), (Lp.fourierTransformₗᵢ E F) f = 𝓕 f :=
      fun _ ↦ rfl
    set m₀ : Lp ℂ ∞ (volume : Measure E) := (memLp_besselWeight_sub (E := E) hsle).toLp _
    set m₁ : Lp ℂ ∞ (volume : Measure E) := (memLp_phaseSymbol (E := E) laplacianSymbol t₁).toLp _
    set m₂ : Lp ℂ ∞ (volume : Measure E) := (memLp_phaseSymbol (E := E) laplacianSymbol t₂).toLp _
    rw [map_sub (BesselPotentialSpace.inclusion hsle), BesselPotentialSpace.toLp_sub,
      toLp_inclusion_eq_fourierMultiplierCLM hsle, toLp_inclusion_eq_fourierMultiplierCLM hsle,
      toLp_schrodingerPropagatorH, toLp_schrodingerPropagatorH,
      schrodingerPropagator_def, schrodingerPropagator_def, phasePropagator_def,
      phasePropagator_def, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
      Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
      map_sub (Lp.fourierTransformₗᵢ E F), hF, hF, hF,
      Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM,
      Lp.fourier_fourierMultiplierCLM]
    change (((m₀ • m₁ : Lp ℂ ∞ (volume : Measure E)) • 𝓕 u.toLp : Lp F 2 (volume : Measure E)) -
        ((m₀ • m₂ : Lp ℂ ∞ (volume : Measure E)) • 𝓕 u.toLp : Lp F 2 (volume : Measure E))) =
      ((hsym_mem.toLp _ • 𝓕 u.toLp : Lp F 2 (volume : Measure E)))
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub
        ((m₀ • m₁ : Lp ℂ ∞ (volume : Measure E)) • 𝓕 u.toLp : Lp F 2 (volume : Measure E))
        ((m₀ • m₂ : Lp ℂ ∞ (volume : Measure E)) • 𝓕 u.toLp : Lp F 2 (volume : Measure E)),
      Lp.coeFn_lpSMul (r := 2) (m₀ • m₁ : Lp ℂ ∞ (volume : Measure E)) (𝓕 u.toLp),
      Lp.coeFn_lpSMul (r := 2) (m₀ • m₂ : Lp ℂ ∞ (volume : Measure E)) (𝓕 u.toLp),
      Lp.coeFn_lpSMul (r := 2) (hsym_mem.toLp _) (𝓕 u.toLp),
      Lp.coeFn_lpSMul (r := ∞) m₀ m₁, Lp.coeFn_lpSMul (r := ∞) m₀ m₂,
      (memLp_besselWeight_sub (E := E) hsle).coeFn_toLp,
      (memLp_phaseSymbol (E := E) laplacianSymbol t₁).coeFn_toLp,
      (memLp_phaseSymbol (E := E) laplacianSymbol t₂).coeFn_toLp,
      hsym_mem.coeFn_toLp] with ξ hsub h1 h2 h3 h4 h5 hw ht1 ht2 hsym
    rw [hsub, Pi.sub_apply, h1, h2, h3, Pi.smul_apply', Pi.smul_apply', Pi.smul_apply',
      h4, h5, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, hw, ht1, ht2, hsym,
      ← sub_smul, ← mul_sub]
  rw [← BesselPotentialSpace.norm_toLp_eq, htoLp, ← BesselPotentialSpace.norm_toLp_eq u]
  exact (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans <|
    mul_le_mul_of_nonneg_right
      (norm_toLp_top_le_of_bound (by positivity) hsym_mem
        (norm_besselWeight_mul_phase_sub_le s t₁ t₂)) (norm_nonneg _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_slopeSymbol_le (s h : ℝ) (ξ : E) :
    ‖((h : ℂ)⁻¹ * (phaseSymbol laplacianSymbol h ξ - 1)) *
        (((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ)‖ ≤
      4 * Real.pi ^ 2 := by
  have hwt : ‖(((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ)‖ = (1 + ‖ξ‖ ^ 2)⁻¹ := by
    rw [show (s - (s + 2)) / 2 = (-1 : ℝ) by ring, Real.rpow_neg_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne h 0 with rfl | hh
  · rw [Complex.ofReal_zero, inv_zero, zero_mul, zero_mul, norm_zero]; positivity
  · rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, hwt]
    calc |h|⁻¹ * ‖phaseSymbol laplacianSymbol h ξ - 1‖ * (1 + ‖ξ‖ ^ 2)⁻¹
        ≤ |h|⁻¹ * (4 * Real.pi ^ 2 * |h| * ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2)⁻¹ := by
            gcongr; exact norm_phaseSymbol_sub_one_le h ξ
      _ = 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) := by
            have habs : |h| ≠ 0 := abs_ne_zero.2 hh; field_simp [habs]
      _ ≤ 4 * Real.pi ^ 2 := by
            refine mul_le_of_le_one_right (by positivity) ?_
            rw [div_le_one (by positivity)]; linarith

/-- **Infinitesimal generator of the free Schrödinger group on `H^s`**: for `u ∈ H^{s + 2}(E, F)`,
the `H^s`-valued curve `t ↦ inclusion (S(t) u)` is differentiable at every `t ∈ ℝ` with derivative
`i Δ (S(t) u)`. -/
theorem hasDerivAt_inclusion_schrodingerPropagatorH (s t : ℝ) (u : H^{s + 2}(E, F)) :
    HasDerivAt
      (fun r : ℝ ↦ BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2)
        (schrodingerPropagatorH F (s + 2) r u))
      (Complex.I • laplacianH F s (schrodingerPropagatorH F (s + 2) t u)) t := by
  let hsle : s ≤ s + 2 := by linarith
  change HasDerivAt
    (fun r : ℝ ↦ BesselPotentialSpace.inclusion hsle (schrodingerPropagatorH F (s + 2) r u))
    (Complex.I • laplacianH F s (schrodingerPropagatorH F (s + 2) t u)) t
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let v : H^{s + 2}(E, F) := schrodingerPropagatorH F (s + 2) t u
  have hq_mem (h : ℝ) : MemLp
      (fun ξ : E ↦ ((h : ℂ)⁻¹ * (phaseSymbol laplacianSymbol h ξ - 1)) *
        (((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ)) ∞ volume := by
    have hcont : Continuous fun ξ : E ↦
        ((h : ℂ)⁻¹ * (phaseSymbol laplacianSymbol h ξ - 1)) *
          (((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ) :=
      (continuous_const.mul ((continuous_phaseSymbol laplacianSymbol h).sub continuous_const)).mul
        (continuous_besselWeight ((s - (s + 2)) / 2))
    exact memLp_top_of_bound hcont.aestronglyMeasurable (4 * Real.pi ^ 2)
      (Eventually.of_forall fun ξ ↦ norm_slopeSymbol_le s h ξ)
  have hlim_L2 : Tendsto
      (fun h : ℝ ↦
        (h⁻¹ • (BesselPotentialSpace.inclusion hsle (schrodingerPropagatorH F (s + 2) (t + h) u) -
          BesselPotentialSpace.inclusion hsle v)).toLp)
      (𝓝[≠] 0) (𝓝 (Complex.I • laplacianH F s v).toLp) := by
    have heq_slope : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        (h⁻¹ • (BesselPotentialSpace.inclusion hsle (schrodingerPropagatorH F (s + 2) (t + h) u) -
          BesselPotentialSpace.inclusion hsle v)).toLp =
        Lp.fourierMultiplierCLM F ((hq_mem h).toLp _) v.toLp := by
      filter_upwards [self_mem_nhdsWithin] with h _
      apply (Lp.fourierTransformₗᵢ E F).injective
      have hF : ∀ f : Lp F 2 (volume : Measure E), (Lp.fourierTransformₗᵢ E F) f = 𝓕 f :=
        fun _ ↦ rfl
      let m₁ : Lp ℂ ∞ (volume : Measure E) := (memLp_besselWeight_sub (E := E) hsle).toLp _
      let m₂ : Lp ℂ ∞ (volume : Measure E) := (memLp_phaseSymbol (E := E) laplacianSymbol h).toLp _
      have hv_add : schrodingerPropagatorH F (s + 2) (t + h) u =
          schrodingerPropagatorH F (s + 2) h v := by
        rw [show t + h = h + t by ring, schrodingerPropagatorH_add_apply]
      rw [hv_add, BesselPotentialSpace.toLp_smul, BesselPotentialSpace.toLp_sub,
        toLp_inclusion_eq_fourierMultiplierCLM hsle, toLp_inclusion_eq_fourierMultiplierCLM hsle,
        toLp_schrodingerPropagatorH, schrodingerPropagator_def, phasePropagator_def,
        Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, ← algebraMap_smul ℂ h⁻¹,
        map_smul (Lp.fourierTransformₗᵢ E F), map_sub (Lp.fourierTransformₗᵢ E F), hF, hF, hF,
        Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM,
        Lp.fourier_fourierMultiplierCLM]
      change algebraMap ℝ ℂ h⁻¹ •
          (((m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) • 𝓕 v.toLp : Lp F 2 (volume : Measure E)) -
            (m₁ • 𝓕 v.toLp : Lp F 2 (volume : Measure E))) =
        ((hq_mem h).toLp _ • 𝓕 v.toLp : Lp F 2 (volume : Measure E))
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (algebraMap ℝ ℂ h⁻¹)
          (((m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) • 𝓕 v.toLp : Lp F 2 (volume : Measure E)) -
            (m₁ • 𝓕 v.toLp : Lp F 2 (volume : Measure E))),
        Lp.coeFn_sub ((m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) • 𝓕 v.toLp :
          Lp F 2 (volume : Measure E)) (m₁ • 𝓕 v.toLp : Lp F 2 (volume : Measure E)),
        Lp.coeFn_lpSMul (r := 2) (m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) (𝓕 v.toLp),
        Lp.coeFn_lpSMul (r := 2) m₁ (𝓕 v.toLp),
        Lp.coeFn_lpSMul (r := 2) ((hq_mem h).toLp _) (𝓕 v.toLp),
        Lp.coeFn_lpSMul (r := ∞) m₁ m₂, (memLp_besselWeight_sub (E := E) hsle).coeFn_toLp,
        (memLp_phaseSymbol (E := E) laplacianSymbol h).coeFn_toLp,
        (hq_mem h).coeFn_toLp] with ξ hsm hsub h1 h2 h3 h4 hw hp hq
      rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, h1, h2, h3,
        Pi.smul_apply', Pi.smul_apply', Pi.smul_apply', h4, Pi.smul_apply', smul_eq_mul,
        hw, hp, hq, Complex.coe_algebraMap, Complex.ofReal_inv, ← sub_smul, smul_smul]
      congr 1; ring
    have hrhs : (Complex.I • laplacianH F s v).toLp =
        Lp.fourierMultiplierCLM F (Complex.I • (memLp_laplacianBesselSymbol (E := E)).toLp _)
          v.toLp := by
      rw [BesselPotentialSpace.toLp_smul, toLp_laplacianH, Lp.fourierMultiplierCLM_smul,
        smul_apply]
    rw [hrhs]
    refine (tendsto_iff_seq_tendsto.2 fun τ hτ ↦ ?_).congr' (heq_slope.mono fun _ h ↦ h.symm)
    refine Lp.tendsto_fourierMultiplierCLM_apply (C := 4 * Real.pi ^ 2) ?_ ?_ v.toLp
    · exact Eventually.of_forall fun n ↦
        norm_toLp_top_le_of_bound (by positivity) (hq_mem (τ n)) (norm_slopeSymbol_le s (τ n))
    · filter_upwards [ae_all_iff.2 fun n ↦ (hq_mem (τ n)).coeFn_toLp,
        Lp.coeFn_smul Complex.I ((memLp_laplacianBesselSymbol (E := E)).toLp _),
        (memLp_laplacianBesselSymbol (E := E)).coeFn_toLp] with ξ hq hsm hl
      simp only [hq, hsm, Pi.smul_apply, hl, smul_eq_mul]
      have hder : HasDerivAt (fun r : ℝ ↦ phaseSymbol laplacianSymbol r ξ)
          (Complex.I * ((laplacianSymbol ξ : ℝ) : ℂ)) 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ (((r * laplacianSymbol ξ : ℝ) : ℂ) * Complex.I))
            (((laplacianSymbol ξ : ℝ) : ℂ) * Complex.I) 0 := by
          have h1 : HasDerivAt (fun r : ℝ ↦ r * laplacianSymbol ξ) (laplacianSymbol ξ) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const (laplacianSymbol ξ)
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).mul_const Complex.I
        have hexp := hlin.cexp
        simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at hexp
        simpa [phaseSymbol_apply, mul_comm] using hexp
      have hslope : Tendsto (fun r : ℝ ↦ (r : ℂ)⁻¹ * (phaseSymbol laplacianSymbol r ξ - 1))
          (𝓝[≠] 0) (𝓝 (Complex.I * ((laplacianSymbol ξ : ℝ) : ℂ))) := by
        simpa [zero_add, Complex.real_smul, Complex.ofReal_inv, phaseSymbol_zero] using
          hasDerivAt_iff_tendsto_slope_zero.1 hder
      have hmul := (hslope.comp hτ).mul_const (((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ)
      have heq_rhs : Complex.I * ((laplacianSymbol ξ : ℝ) : ℂ) *
          (((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 2)) / 2) : ℝ) : ℂ) =
          Complex.I * (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
        rw [show (s - (s + 2)) / 2 = (-1 : ℝ) by ring, Real.rpow_neg_one, laplacianSymbol_apply]
        push_cast; ring
      rwa [heq_rhs] at hmul
  have hsymm : ∀ w : H^{s}(E, F),
      (BesselPotentialSpace.toLpₗᵢ E F s 2).symm w.toLp = w := fun w ↦ by
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply]
  have hcomp := ((BesselPotentialSpace.toLpₗᵢ E F s 2).symm.continuous.tendsto _).comp hlim_L2
  rw [hsymm (Complex.I • laplacianH F s v)] at hcomp
  exact hcomp.congr fun h ↦ by simp only [Function.comp_def, hsymm]; rfl

end PropagatorH

/-! ### Part 3: Rescaled Schrödinger dispersive decay and Strichartz estimates -/

section RescaledDispersive

open scoped InnerProduct

private theorem nontrivial_of_admissible_finrank_sobolev {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q r : ℝ≥0∞}
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q r) :
    Nontrivial E := by
  have hpos : 0 < (Module.finrank ℝ E : ℝ) := by linarith [hadm.sigma_pos]
  have hfin : 0 < Module.finrank ℝ E := by exact_mod_cast hpos
  exact Module.nontrivial_of_finrank_pos hfin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem adjoint_schrodingerPropagator_mul (γ t : ℝ) :
    ContinuousLinearMap.adjoint (schrodingerPropagator (E := E) ℂ (γ * t)) =
      schrodingerPropagator ℂ (-(γ * t)) := by
  rw [schrodingerPropagator_def, schrodingerPropagator_def, adjoint_phasePropagator]

private theorem schrodingerPropagator_mul_sub_apply (γ s t : ℝ)
    (g : Lp ℂ 2 (volume : Measure E)) :
    schrodingerPropagator ℂ (γ * (s - t)) g =
      schrodingerPropagator ℂ (γ * s) (schrodingerPropagator ℂ (-(γ * t)) g) := by
  rw [mul_sub, sub_eq_add_neg, schrodingerPropagator_def, schrodingerPropagator_def,
    schrodingerPropagator_def, phasePropagator_add_apply]


/-- **Interval-localized dual Strichartz estimate for the rescaled Schrödinger propagator**
`t ↦ S(γ t)` (`γ ≠ 0`) at any non-endpoint `(d / 2)`-admissible pair `(q, r)` (`2 < q < ∞`). -/
theorem exists_enorm_intervalIntegral_schrodingerPropagator_mul_neg_le_of_admissible
    {γ : ℝ} (hγ : γ ≠ 0) {p q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q) (hpq : p.HolderConjugate q)
    [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (t₁ t₂ : ℝ) (F : ℝ → Lp ℂ 2 (volume : Measure E)),
      AEStronglyMeasurable F →
      IntervalIntegrable (fun s ↦ schrodingerPropagator ℂ (-(γ * s)) (F s)) volume t₁ t₂ →
      ‖∫ s in t₁..t₂, schrodingerPropagator ℂ (-(γ * s)) (F s)‖ₑ ≤
        C * eLpNorm
          (fun s ↦ (Set.uIoc t₁ t₂).indicator (fun τ ↦ eLpNorm (F τ) r' (volume : Measure E)) s)
          p volume := by
  have := nontrivial_of_admissible_finrank_sobolev hadm
  obtain ⟨C, hC⟩ :=
    (hasDispersiveDecay_schrodingerPropagator_mul (E := E) hγ)
      |>.exists_enorm_intervalIntegral_adjoint_le (r' := r') hq hpq hadm
  refine ⟨C, fun t₁ t₂ F hF hSF ↦ ?_⟩
  simpa only [adjoint_schrodingerPropagator_mul] using hC t₁ t₂ F hF
    (by simpa only [adjoint_schrodingerPropagator_mul] using hSF)

private theorem intervalIntegrable_schrodingerPropagator_mul_sub_iff (γ t₀ t : ℝ)
    (F : ℝ → Lp ℂ 2 (volume : Measure E)) :
    IntervalIntegrable (fun s ↦ schrodingerPropagator ℂ (γ * (t - s)) (F s)) volume t₀ t ↔
      IntervalIntegrable (fun s ↦ schrodingerPropagator ℂ (-(γ * s)) (F s)) volume t₀ t := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp : IntervalIntegrable
        (fun s ↦ schrodingerPropagator (E := E) ℂ (-(γ * t))
          (schrodingerPropagator ℂ (γ * (t - s)) (F s))) volume t₀ t :=
      ⟨(schrodingerPropagator (E := E) ℂ (-(γ * t))).integrable_comp h.1,
       (schrodingerPropagator (E := E) ℂ (-(γ * t))).integrable_comp h.2⟩
    refine hcomp.congr fun s _ ↦ ?_
    rw [schrodingerPropagator_mul_sub_apply, schrodingerPropagator_def,
      schrodingerPropagator_def, phasePropagator_neg_apply_phasePropagator_apply]
  · have hcomp : IntervalIntegrable
        (fun s ↦ schrodingerPropagator (E := E) ℂ (γ * t)
          (schrodingerPropagator ℂ (-(γ * s)) (F s))) volume t₀ t :=
      ⟨(schrodingerPropagator (E := E) ℂ (γ * t)).integrable_comp h.1,
       (schrodingerPropagator (E := E) ℂ (γ * t)).integrable_comp h.2⟩
    refine hcomp.congr fun s _ ↦ ?_
    rw [← schrodingerPropagator_mul_sub_apply]

/-- **Uniform-in-time retarded Duhamel Strichartz estimate for the rescaled Schrödinger propagator**
`t ↦ S(γ t)` (`γ ≠ 0`) at any non-endpoint `(d / 2)`-admissible pair `(q, r)` (`2 < q < ∞`). -/
theorem exists_enorm_intervalIntegral_schrodingerPropagator_mul_sub_le_of_admissible
    {γ : ℝ} (hγ : γ ≠ 0) {p q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q) (hpq : p.HolderConjugate q)
    [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (t₀ t : ℝ) (F : ℝ → Lp ℂ 2 (volume : Measure E)),
      AEStronglyMeasurable F →
      IntervalIntegrable (fun s ↦ schrodingerPropagator ℂ (γ * (t - s)) (F s)) volume t₀ t →
      ‖∫ s in t₀..t, schrodingerPropagator ℂ (γ * (t - s)) (F s)‖ₑ ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r' (volume : Measure E)) p volume := by
  have := nontrivial_of_admissible_finrank_sobolev hadm
  obtain ⟨C, hC⟩ :=
    (hasDispersiveDecay_schrodingerPropagator_mul
      (E := E) hγ).exists_enorm_intervalIntegral_apply_adjoint_le (r' := r') hq hpq hadm
  refine ⟨C, fun t₀ t F hF hSF ↦ ?_⟩
  have hSF' : IntervalIntegrable
      (fun s ↦ ContinuousLinearMap.adjoint (schrodingerPropagator (E := E) ℂ (γ * s)) (F s))
      volume t₀ t := by
    simpa only [adjoint_schrodingerPropagator_mul] using
      (intervalIntegrable_schrodingerPropagator_mul_sub_iff γ t₀ t F).1 hSF
  simpa only [adjoint_schrodingerPropagator_mul, ← schrodingerPropagator_mul_sub_apply] using
    hC t₀ t F hF hSF'

end RescaledDispersive

/-! ### Part 4: Positive and negative witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Positive witness**: the Schwartz Gaussian `g(x) = exp(-π ‖x‖²)` defines a nonzero element of
`H^{s}(E, ℂ)` whose free Schrödinger evolution `schrodingerPropagatorH ℂ s t g` has strictly
positive constant `H^s` norm for all `t ∈ ℝ`. -/
theorem exists_ne_zero_schrodingerPropagatorH_gaussian (s : ℝ) :
    ∃ u : H^{s}(E, ℂ), u ≠ 0 ∧ ∀ t : ℝ, ‖schrodingerPropagatorH ℂ s t u‖ = ‖u‖ ∧ 0 < ‖u‖ := by
  have hπ : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  have h2π : 0 < ((2 * Real.pi : ℝ) : ℂ).re := by simpa using Real.two_pi_pos
  set g : 𝓢(E, ℂ) := SchwartzMap.gaussian hπ
  set u : H^{s}(E, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 g
  have hu_ne : u ≠ 0 := by
    intro h0
    have hdistr : (g : 𝓢'(E, ℂ)) = 0 := by simpa [u] using congrArg BesselPotentialSpace.toDistr h0
    have hval := DFunLike.congr_fun hdistr g
    rw [zero_apply, SchwartzMap.coe_apply] at hval
    have hg2 : Integrable (fun x : E ↦ Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2)) := by
      have hg2_re : (fun x : E ↦ Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2)) =
          fun x : E ↦ ((SchwartzMap.gaussian h2π : 𝓢(E, ℂ)) x).re := by
        ext x
        simp only [SchwartzMap.gaussian_apply, show -((2 * Real.pi : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 =
            ((-(2 * Real.pi) * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
          Complex.ofReal_re]
      rw [hg2_re]; exact (SchwartzMap.gaussian h2π).integrable.re
    have hpos_int : 0 < ∫ x : E, Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) :=
      integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E)) (by fun_prop) hg2
        (fun x ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'
    have hre : (∫ x : E, g x • g x).re = ∫ x : E, Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) := by
      have hpt : (fun x : E ↦ g x • g x) =
          fun x : E ↦ ((Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
        ext x
        simp only [g, SchwartzMap.gaussian_apply, smul_eq_mul, ← Complex.exp_add,
          Complex.ofReal_exp]
        congr 1; push_cast; ring
      rw [hpt, integral_complex_ofReal, Complex.ofReal_re]
    linarith [show (∫ x : E, g x • g x).re = 0 by rw [hval, Complex.zero_re]]
  exact ⟨u, hu_ne, fun t ↦ ⟨norm_schrodingerPropagatorH_apply s t u, norm_pos_iff.2 hu_ne⟩⟩

/-- **Negative witness (sharpness of `γ ≠ 0`)**: at `γ = 0`, the rescaled propagator
`t ↦ schrodingerPropagator ℂ (0 * t)` reduces to the constant identity family and fails
`HasDispersiveDecay` for every choice of `(σ, M₀, M₁)`. -/
theorem not_hasDispersiveDecay_schrodingerPropagator_mul_zero (σ : ℝ) (M₀ M₁ : ℝ≥0) :
    ¬ HasDispersiveDecay (volume : Measure E) σ M₀ M₁
      (fun t ↦ schrodingerPropagator ℂ ((0 : ℝ) * t)) := by
  have hfun : (fun t : ℝ ↦ schrodingerPropagator (E := E) ℂ ((0 : ℝ) * t)) =
      fun _ ↦ ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) := by
    ext t : 1; simp
  rw [hfun]
  exact not_hasDispersiveDecay_const_id σ M₀ M₁

end Witnesses

end PaperLib.Analysis.PDE.SchrodingerSobolev
