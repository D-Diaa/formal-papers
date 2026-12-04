/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBesov.Basic
public import PaperLib.Analysis.Complex.AnalyticBesov.HardyEmbedding
public import PaperLib.Analysis.Complex.BlochBMOA
public import PaperLib.Analysis.Complex.DiskSpace.BMOA
public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.Complex.DiskSpace.Dirichlet
public import PaperLib.Analysis.Complex.DiskSpace.DirichletIso
public import PaperLib.Analysis.Complex.RadialBergman.Basic
public import PaperLib.Analysis.Complex.RadialBergman.ReproducingKernel
public import PaperLib.Analysis.Complex.WeightedHardy.Basic
public import PaperLib.Analysis.Complex.WeightedHardy.Composition
public import PaperLib.Analysis.Complex.WeightedHardy.DiskBridges
public import PaperLib.Analysis.Complex.WeightedHardy.ReproducingKernel
public import Mathlib.Analysis.Complex.TaylorSeries
public import TauCeti.Analysis.Complex.Conformal.Moebius
public import TauCeti.Analysis.Complex.Schwarz
public import TauCeti.Analysis.Fourier.Hardy.Basic
public import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Interoperability Chain for Unit-Disk Hardy, Bergman, Besov, BMOA, and Bloch Spaces

Establishes canonical value-preserving isometric and continuous-inclusion bridges unifying the
unit-disk Hardy, radial Bergman, Dirichlet, analytic Besov, $\mathrm{BMOA}$, and Bloch function
spaces across `TauCeti` and `PaperLib`:

1. **Hardy Space Bridge (`tauCetiHardy_isometricEquiv_unitWeightedHardy`)**: constructs the
   unitary $\mathbb{C}$-linear isometric isomorphism
   `TauCeti.HardySpace ≃ₗᵢ[ℂ] Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))` and the
   composed equivalence `Complex.DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace`, preserving disk
   values, Taylor/Fourier coefficients, monomial bases, and inner products.
2. **Radial Bergman Bridge (`radialBergman_isometricEquiv_weightedHardy`)**: for every finite
   radial Borel measure $\omega$ on $[0, 1)$ supported arbitrarily close to $1$, proves that the
   radial moment sequence $\beta_n(\omega) = 2 \int_{[0, 1)} r^{2n+1}\,\mathrm{d}\omega(r)$ is a
   canonical disc weight and constructs the value-preserving unitary equivalence
   `Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω) ≃ₗᵢ[ℂ]
    Complex.WeightedHardySpace (radialMomentWeight ω)`,
   specializing for Lebesgue measure $\omega = \mathrm{vol}$ to the Bergman weight $(n + 1)^{-1}$.
3. **Szegő and Bergman Reproducing Kernels (`szegoKernel_bergmanKernel_square_eq`)**: proves
   the exact identity $K_{A^2}(z, w) = (1 - \bar{w} z)^{-2} = K_{H^2}(z, w)^2$ on
   $\mathbb{D} \times \mathbb{D}$ across `TauCeti.HardySpace`, `Complex.WeightedHardySpace`,
   and `Complex.MeasureBergmanSpace Complex.diskAreaMeasure`.
4. **Dirichlet–Hardy–Bergman Continuous Inclusions**
   (`dirichlet_hardy_bergman_continuousInclusions`):
   constructs contractive ($\|\iota\| \le 1$, attained at $1$) continuous $\mathbb{C}$-linear
   inclusions $\mathcal{D} = \mathrm{DiskDirichletSpace}\;2 \hookrightarrow H^2(\mathbb{D})
   \hookrightarrow A^2(\mathbb{D})$ alongside the Besov $B_2 \hookrightarrow H^2(\mathbb{D})$
   embedding and strictness witnesses showing both inclusions are proper.
5. **Bounded–BMOA–Bloch Embedding Chain (`hInfty_bmoa_bloch_embedding_chain`)**: constructs
   continuous $\mathbb{C}$-linear inclusions
   $H^\infty(\mathbb{D}) \hookrightarrow \mathrm{BMOA}(\mathbb{D}) \hookrightarrow
   \mathscr{B}(\mathbb{D})$
   with the sharp Schwarz–Pick Bloch seminorm bound $\|f\|_{\mathscr{B}} \le \|f\|_\infty$ and
   strictness witness $-\log(1 - z) \in \mathrm{BMOA}(\mathbb{D}) \setminus H^\infty(\mathbb{D})$.
6. **Möbius Automorphism Invariance (`analyticBesov_bloch_mobiusInvariance_bridge`)**: proves
   exact Möbius invariance of the Bloch seminorm and of the area-integral analytic Besov $B_p$
   ($p > 1$) energy under unit-disk automorphisms $\varphi_a(z) = (a - z) / (1 - \bar{a} z)$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace ComplexAnalysis.DiskSpaceInterop

/-! ### 1. Canonical Weight Sequences and Unitary Hardy Equivalence -/

/-- The constant unit weight sequence `β_n = 1` corresponding to Hardy space `H²(𝔻)`. -/
@[expose] def unitHardyWeight : ℕ → ℝ := fun _ ↦ 1

/-- The standard Bergman weight sequence `β_n = (n + 1)⁻¹` corresponding to `A²(𝔻)`. -/
@[expose] def bergmanWeight : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹

/-- The radial moment weight sequence `β_n(ω) = 2 ∫_{[0, 1)} r^{2n+1} dω(r)` associated with a
radial Borel measure `ω` on `[0, 1)`. -/
@[expose] def radialMomentWeight (ω : Measure ℝ) : ℕ → ℝ :=
  fun n ↦ 2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω

@[simp, grind =] theorem unitHardyWeight_apply (n : ℕ) : unitHardyWeight n = 1 := rfl

@[simp, grind =] theorem bergmanWeight_apply (n : ℕ) : bergmanWeight n = ((n : ℝ) + 1)⁻¹ := rfl

theorem radialMomentWeight_def (ω : Measure ℝ) (n : ℕ) :
    radialMomentWeight ω n = 2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω := rfl

theorem radialMomentWeight_volume (n : ℕ) :
    radialMomentWeight volume n = bergmanWeight n := by
  have h1 : Complex.radialDiskMeasure volume = Complex.diskAreaMeasure :=
    Complex.radialDiskMeasure_volume
  have hint : ∫ z : ℂ, star (z ^ n) * z ^ n ∂(Complex.radialDiskMeasure volume) =
      ∫ z in ball (0 : ℂ) 1, star (z ^ n) * z ^ n ∂Complex.diskAreaMeasure := by
    rw [h1, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
    simp [hz]
  have hlhs := Complex.integral_star_pow_mul_pow_radialDiskMeasure volume n n
  have hrhs := Complex.setIntegral_star_pow_mul_pow_diskAreaMeasure zero_le_one le_rfl n n
  simp only [↓reduceIte, one_pow, one_div] at hlhs hrhs
  rw [hint, hrhs] at hlhs
  have hreal : ((n : ℝ) + 1)⁻¹ = 2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂volume :=
    Complex.ofReal_injective hlhs
  simpa only [radialMomentWeight_def, bergmanWeight_apply] using hreal.symm

/-- The canonical value-preserving `ℂ`-linear isometric isomorphism identifying boundary Hardy
space `TauCeti.HardySpace` with the unit-weight space `Complex.WeightedHardySpace (fun _ ↦ 1)`. -/
@[expose] def tauCetiHardyEquiv :
    TauCeti.HardySpace ≃ₗᵢ[ℂ] Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) :=
  Complex.WeightedHardySpace.hardySpaceIso.symm

theorem tauCetiHardyEquiv_def :
    tauCetiHardyEquiv = Complex.WeightedHardySpace.hardySpaceIso.symm := rfl

@[simp, grind =] theorem tauCetiHardyEquiv_symm :
    tauCetiHardyEquiv.symm = Complex.WeightedHardySpace.hardySpaceIso := rfl

@[simp, grind =] theorem tauCetiHardyEquiv_apply_of_mem (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    tauCetiHardyEquiv x z = x.diskFunction z :=
  Complex.WeightedHardySpace.hardySpaceIso_symm_apply_of_mem x hz

theorem tauCetiHardyEquiv_symm_diskFunction
    (f : Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (tauCetiHardyEquiv.symm f).diskFunction z = f z :=
  Complex.WeightedHardySpace.diskFunction_hardySpaceIso_of_mem f hz

@[simp, grind =] theorem coeff_tauCetiHardyEquiv (x : TauCeti.HardySpace) (n : ℕ) :
    (tauCetiHardyEquiv x).coeff n =
      fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n :=
  Complex.WeightedHardySpace.coeff_hardySpaceIso_symm x n

@[simp, grind =] theorem tauCetiHardyEquiv_hardyBasis (n : ℕ) :
    tauCetiHardyEquiv (TauCeti.hardyBasis n) =
      Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) n := by
  rw [tauCetiHardyEquiv_def, ← Complex.WeightedHardySpace.hardySpaceIso_monomial n,
    LinearIsometryEquiv.symm_apply_apply]

theorem inner_tauCetiHardyEquiv (x y : TauCeti.HardySpace) :
    ⟪tauCetiHardyEquiv x, tauCetiHardyEquiv y⟫_ℂ = ⟪x, y⟫_ℂ :=
  tauCetiHardyEquiv.inner_map_map x y

/-- The canonical value-preserving `ℂ`-linear isometric isomorphism identifying interior Hardy
space `Complex.DiskHardySpace 2` with boundary Hardy space `TauCeti.HardySpace`. -/
@[expose] def diskHardyTwoToTauCeti : Complex.DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace :=
  Complex.WeightedHardySpace.diskHardyTwoEquiv.trans Complex.WeightedHardySpace.hardySpaceIso

@[simp, grind =] theorem diskFunction_diskHardyTwoToTauCeti_of_mem
    (f : Complex.DiskHardySpace 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (diskHardyTwoToTauCeti f).diskFunction z = f z := by
  dsimp only [diskHardyTwoToTauCeti, LinearIsometryEquiv.trans_apply]
  rw [Complex.WeightedHardySpace.diskFunction_hardySpaceIso_of_mem _ hz,
    Complex.WeightedHardySpace.diskHardyTwoEquiv_apply_fun]

@[simp, grind =] theorem diskHardyTwoToTauCeti_monomial (n : ℕ) :
    diskHardyTwoToTauCeti (Complex.DiskHardySpace.monomial 2 n) = TauCeti.hardyBasis n := by
  dsimp only [diskHardyTwoToTauCeti, LinearIsometryEquiv.trans_apply]
  rw [Complex.WeightedHardySpace.diskHardyTwoEquiv_monomial,
    Complex.WeightedHardySpace.hardySpaceIso_monomial]

/-- **Unitary Hardy Equivalence Theorem**: `TauCeti.HardySpace` is unitarily isomorphic via
`tauCetiHardyEquiv` to `Complex.WeightedHardySpace (fun _ ↦ 1)`, intertwining disk evaluations,
Fourier/Taylor coefficients, orthonormal bases, and inner products. -/
theorem tauCetiHardy_isometricEquiv_unitWeightedHardy :
    (∀ (x : TauCeti.HardySpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        tauCetiHardyEquiv x z = x.diskFunction z) ∧
      (∀ (x : TauCeti.HardySpace) (n : ℕ),
        (tauCetiHardyEquiv x).coeff n =
          fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n) ∧
      (∀ n : ℕ, tauCetiHardyEquiv (TauCeti.hardyBasis n) =
        Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) n) ∧
      (∀ x y : TauCeti.HardySpace, ⟪tauCetiHardyEquiv x, tauCetiHardyEquiv y⟫_ℂ = ⟪x, y⟫_ℂ) :=
  ⟨fun x _ hz ↦ tauCetiHardyEquiv_apply_of_mem x hz,
   coeff_tauCetiHardyEquiv,
   tauCetiHardyEquiv_hardyBasis,
   inner_tauCetiHardyEquiv⟩

/-! ### 2. Radial Bergman Spaces and Weighted Hardy Isometric Equivalence -/

private lemma integrableOn_rpow_ico (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 * n + 1)) (Ico (0 : ℝ) 1) ω := by
  refine (integrable_const (1 : ℝ)).mono'
    (continuous_pow (2 * n + 1)).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ ?_
  rw [Real.norm_of_nonneg (pow_nonneg hr.1 _)]
  exact pow_le_one₀ hr.1 hr.2.le

private lemma radialMomentWeight_lower_bound {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) :
    0 < 2 * s * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1) ∧
      2 * s * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1) * (s ^ 2) ^ n ≤
        radialMomentWeight ω n := by
  have hsub : Ico s 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left hs0.le
  have hinter : Ico s 1 ∩ Ico (0 : ℝ) 1 = Ico s 1 := inter_eq_left.mpr hsub
  have hne : (ω.restrict (Ico (0 : ℝ) 1)) (Ico s 1) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ico, hinter]
    exact (hpos s ⟨hs0, hs1⟩).ne'
  have hreal_pos : 0 < (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1) :=
    ENNReal.toReal_pos hne (measure_lt_top (ω.restrict (Ico (0 : ℝ) 1)) _).ne
  refine ⟨by positivity, ?_⟩
  have hint := integrableOn_rpow_ico ω n
  have hmono : ∫ _r in Ico s 1, s ^ (2 * n + 1) ∂ω ≤ ∫ r in Ico s 1, r ^ (2 * n + 1) ∂ω := by
    refine setIntegral_mono_on (integrableOn_const (by
      have hlt := measure_lt_top (ω.restrict (Ico (0 : ℝ) 1)) (Ico s 1)
      simpa [Measure.restrict_apply measurableSet_Ico, hinter] using hlt.ne))
      (hint.mono_set hsub) measurableSet_Ico fun r hr ↦ pow_le_pow_left₀ hs0.le hr.1 _
  have hsub_le : ∫ r in Ico s 1, r ^ (2 * n + 1) ∂ω ≤ ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω :=
    setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ pow_nonneg hr.1 _)
      (Eventually.of_forall hsub)
  have hconst : ∫ _r in Ico s 1, s ^ (2 * n + 1) ∂ω =
      (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1) * s ^ (2 * n + 1) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, measureReal_def,
      show ω (Ico s 1) = (ω.restrict (Ico (0 : ℝ) 1)) (Ico s 1) by
        rw [Measure.restrict_apply measurableSet_Ico, hinter]]
  have hpow : s ^ (2 * n + 1) = s * (s ^ 2) ^ n := by
    rw [pow_succ, ← pow_mul]; ring
  rw [radialMomentWeight_def]
  have hchain : (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1) * (s * (s ^ 2) ^ n) ≤
      ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω := by
    rw [← hpow, ← hconst]
    exact hmono.trans hsub_le
  nlinarith

/-- For every finite radial Borel measure `ω` on `[0, 1)` assigning positive mass to every
annular collar `[r, 1)`, the radial moment sequence `radialMomentWeight ω` satisfies
`Complex.IsDiscWeight`. -/
theorem isDiscWeight_radialMomentWeight {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) :
    Complex.IsDiscWeight (radialMomentWeight ω) := by
  rw [Complex.isDiscWeight_iff_summable_ofReal_pow]
  refine ⟨fun n ↦ ?_, fun r hr0 hr1 ↦ ?_⟩
  · obtain ⟨hM, hlb⟩ :=
      radialMomentWeight_lower_bound hpos (s := 1 / 2) (by norm_num) (by norm_num) n
    exact lt_of_lt_of_le (mul_pos hM (pow_pos (by norm_num) n)) hlb
  · let s : ℝ := (Real.sqrt r + 1) / 2
    have hsqrt_lt : Real.sqrt r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hr1)
    have hs0 : 0 < s := by dsimp [s]; linarith [Real.sqrt_nonneg r]
    have hs1 : s < 1 := by dsimp [s]; linarith
    have hrs : r < s ^ 2 := by
      have h1 : Real.sqrt r < s := by dsimp [s]; linarith
      calc r = (Real.sqrt r) ^ 2 := (Real.sq_sqrt hr0).symm
        _ < s ^ 2 := by
          have := mul_lt_mul' h1.le h1 (Real.sqrt_nonneg r) hs0
          nlinarith
    let M : ℝ := 2 * s * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1)
    have hM : 0 < M := (radialMomentWeight_lower_bound hpos hs0 hs1 0).1
    have hq_nonneg : 0 ≤ r / s ^ 2 := div_nonneg hr0 (sq_nonneg s)
    have hq_lt : r / s ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hs0)).mpr hrs
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left M⁻¹)
      fun n ↦ ?_
    have hlb := (radialMomentWeight_lower_bound hpos hs0 hs1 n).2
    have hden_pos : 0 < M * (s ^ 2) ^ n := mul_pos hM (pow_pos (sq_pos_of_pos hs0) n)
    have hw_pos : 0 < radialMomentWeight ω n := lt_of_lt_of_le hden_pos hlb
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr0, inv_mul_eq_div]
    calc r ^ n / radialMomentWeight ω n
        ≤ r ^ n / (M * (s ^ 2) ^ n) := div_le_div_of_nonneg_left (pow_nonneg hr0 n) hden_pos hlb
      _ = M⁻¹ * (r / s ^ 2) ^ n := by
          rw [div_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

private lemma inner_monomial_radialDiskMeasure {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) (m n : ℕ) :
    ⟪Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) m,
      Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) n⟫_ℂ =
      if m = n then ((radialMomentWeight ω n : ℝ) : ℂ) else 0 := by
  have _hrkhs : Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω) :=
    Complex.isBergmanRKHS_of_radialDiskMeasure hpos
  rw [Complex.MeasureBergmanSpace.inner_eq_integral]
  have hae : (fun z : ℂ ↦
      star (Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) m z) *
        Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) n z) =ᵐ[
      Complex.radialDiskMeasure ω] fun z : ℂ ↦ star (z ^ m) * z ^ n := by
    filter_upwards [Complex.ae_mem_ball_of_isBergmanRKHS (μ :=
      Complex.radialDiskMeasure ω)] with z hz
    simp [hz]
  rw [integral_congr_ae hae]
  exact Complex.integral_star_pow_mul_pow_radialDiskMeasure ω m n

private lemma finset_norm_sum_sq_of_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : ℕ → H) (horth : ∀ i j : ℕ, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (s : Finset ℕ) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth_sum : ⟪v a, ∑ i ∈ s, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a i (fun h ↦ ha (h ▸ hi))
    have hpy := norm_add_sq (𝕜 := ℂ) (v a) (∑ i ∈ s, v i)
    rw [horth_sum, map_zero, mul_zero, add_zero] at hpy
    linarith

private lemma hasSum_and_norm_sq_of_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : ℕ → H)
    (horth : ∀ i j : ℕ, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hsum : Summable fun n : ℕ ↦ ‖v n‖ ^ 2) :
    ∃ L : H, HasSum v L ∧ ‖L‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  have hcauchy : CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, v n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq (ε ^ 2)
      (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hdiff : ∑ i ∈ Finset.range n, v i - ∑ i ∈ Finset.range m, v i =
        ∑ i ∈ Finset.Ico m n, v i := (Finset.sum_Ico_eq_sub _ hmn).symm
    rw [dist_comm, dist_eq_norm, hdiff]
    have hsq : ‖∑ i ∈ Finset.Ico m n, v i‖ ^ 2 < ε ^ 2 := by
      rw [finset_norm_sum_sq_of_inner_eq_zero v horth]
      have hdiff_r : ∑ i ∈ Finset.range n, ‖v i‖ ^ 2 - ∑ i ∈ Finset.range m, ‖v i‖ ^ 2 =
          ∑ i ∈ Finset.Ico m n, ‖v i‖ ^ 2 := (Finset.sum_Ico_eq_sub _ hmn).symm
      have hd := hN n hn m hm
      rw [Real.dist_eq, hdiff_r, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hd
      exact hd
    nlinarith [norm_nonneg (∑ i ∈ Finset.Ico m n, v i)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hhas : HasSum v L := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq
      ((ε / 2) ^ 2) hε2
    refine ⟨Finset.range (max N₁ N₂), fun s hs ↦ ?_⟩
    let N := max N₁ N₂
    have hsub_s : Finset.range N ⊆ s := hs
    obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
    have hNM : N ≤ M := by
      by_contra! hlt
      have hmem : M ∈ s := hsub_s (Finset.mem_range.mpr hlt)
      exact absurd (Finset.mem_range.mp (hM hmem)) (by omega)
    have hsq_s : ‖∑ n ∈ s, v n - ∑ n ∈ Finset.range N, v n‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [← Finset.sum_sdiff hsub_s, add_sub_cancel_right,
        finset_norm_sum_sq_of_inner_eq_zero v horth]
      have hsdiff_sub : s \ Finset.range N ⊆ Finset.Ico N M := by
        intro k hk
        rw [Finset.mem_sdiff, Finset.mem_range] at hk
        rw [Finset.mem_Ico]
        exact ⟨not_lt.mp hk.2, Finset.mem_range.mp (hM hk.1)⟩
      calc ∑ i ∈ s \ Finset.range N, ‖v i‖ ^ 2
          ≤ ∑ i ∈ Finset.Ico N M, ‖v i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun _ _ _ ↦ sq_nonneg _
        _ = ∑ i ∈ Finset.range M, ‖v i‖ ^ 2 - ∑ i ∈ Finset.range N, ‖v i‖ ^ 2 :=
            Finset.sum_Ico_eq_sub _ hNM
        _ ≤ |∑ i ∈ Finset.range M, ‖v i‖ ^ 2 - ∑ i ∈ Finset.range N, ‖v i‖ ^ 2| := le_abs_self _
        _ = dist (∑ i ∈ Finset.range M, ‖v i‖ ^ 2) (∑ i ∈ Finset.range N, ‖v i‖ ^ 2) :=
            (Real.dist_eq _ _).symm
        _ < (ε / 2) ^ 2 := hN₂ M (le_trans (le_max_right _ _) hNM) N (le_max_right _ _)
    have hnorm_s : ‖∑ n ∈ s, v n - ∑ n ∈ Finset.range N, v n‖ ≤ ε / 2 := by
      nlinarith [norm_nonneg (∑ n ∈ s, v n - ∑ n ∈ Finset.range N, v n), half_pos hε]
    calc dist (∑ n ∈ s, v n) L
        ≤ dist (∑ n ∈ s, v n) (∑ n ∈ Finset.range N, v n) +
            dist (∑ n ∈ Finset.range N, v n) L := dist_triangle _ _ _
      _ = ‖∑ n ∈ s, v n - ∑ n ∈ Finset.range N, v n‖ +
            dist (∑ n ∈ Finset.range N, v n) L := by rw [dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hnorm_s (hN₁ N (le_max_left _ _))
      _ = ε := add_halves ε
  refine ⟨L, hhas, ?_⟩
  have hcont : Tendsto (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, v n‖ ^ 2) atTop (𝓝 (‖L‖ ^ 2)) :=
    (continuous_norm.pow 2).continuousAt.tendsto.comp hL
  have heq : (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, v n‖ ^ 2) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 :=
    funext fun N ↦ finset_norm_sum_sq_of_inner_eq_zero v horth (Finset.range N)
  rw [heq] at hcont
  exact tendsto_nhds_unique hcont hsum.hasSum.tendsto_sum_nat

private lemma inner_monomial_radialDiskMeasure_eq_taylorCoeff {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    (g : Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω)) (n : ℕ) :
    ⟪Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) n, g⟫_ℂ =
      ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) * ((radialMomentWeight ω n : ℝ) : ℂ) := by
  have _hrkhs : Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω) :=
    Complex.isBergmanRKHS_of_radialDiskMeasure hpos
  rw [Complex.MeasureBergmanSpace.inner_eq_integral]
  have hae : (fun z : ℂ ↦
      star (Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) n z) * g z) =ᵐ[
      Complex.radialDiskMeasure ω] fun z : ℂ ↦ star (z ^ n) * g z := by
    filter_upwards [Complex.ae_mem_ball_of_isBergmanRKHS (μ :=
      Complex.radialDiskMeasure ω)] with z hz
    simp [hz]
  rw [integral_congr_ae hae]
  have hint_st : Integrable (fun z : ℂ ↦ star (z ^ n) * g z) (Complex.radialDiskMeasure ω) := by
    have hg1 : Integrable (g : ℂ → ℂ) (Complex.radialDiskMeasure ω) := g.memLp.integrable one_le_two
    refine hg1.norm.mono'
      (((continuous_star.comp (continuous_pow n)).aestronglyMeasurable).mul
        g.memLp.aestronglyMeasurable) ?_
    filter_upwards [Complex.ae_mem_ball_of_isBergmanRKHS (μ :=
      Complex.radialDiskMeasure ω)] with z hz
    rw [norm_mul, norm_star, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)
  rw [Complex.integral_radialDiskMeasure_eq_integral_circleAverage ω hint_st]
  have hres_ico : ∀ r ∈ Ico (0 : ℝ) 1,
      (2 * r) • Real.circleAverage (fun z : ℂ ↦ star (z ^ n) * g z) 0 r =
        ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) *
          Complex.ofRealCLM (2 * r ^ (2 * n + 1)) := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp
    · have havg := Complex.circleAverage_star_pow_mul_holomorphic g.differentiableOn hr0 hr.2 n
      simp only [star_pow]
      dsimp only [Complex.ofRealCLM_apply]
      rw [havg, Complex.real_smul]
      push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ico hres_ico, integral_const_mul]
  have hint_real : IntegrableOn (fun r : ℝ ↦ 2 * r ^ (2 * n + 1)) (Ico (0 : ℝ) 1) ω :=
    (integrableOn_rpow_ico ω n).const_mul 2
  rw [Complex.ofRealCLM.integral_comp_comm hint_real, integral_const_mul, radialMomentWeight_def]
  rfl

private lemma exists_radialBergman_hasSum {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    [Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)]
    [Complex.IsDiscWeight (radialMomentWeight ω)]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    (f : Complex.WeightedHardySpace (radialMomentWeight ω)) :
    ∃ L : Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω),
      HasSum (fun n : ℕ ↦
        f.coeff n • Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) n) L ∧
      ‖L‖ = ‖f‖ := by
  let e : ℕ → Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω) :=
    Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω)
  have horth_e : ∀ i j : ℕ, i ≠ j → ⟪e i, e j⟫_ℂ = 0 := fun i j hij ↦ by
    rw [inner_monomial_radialDiskMeasure hpos i j, ite_eq_right (fun h ↦ absurd h hij)]
  have hnorm_e : ∀ n : ℕ, ‖e n‖ ^ 2 = radialMomentWeight ω n := fun n ↦ by
    have hin := inner_monomial_radialDiskMeasure hpos n n
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at hin
    exact Complex.ofReal_injective (by simpa [e] using hin)
  have heq : (fun n : ℕ ↦ ‖f.coeff n • e n‖ ^ 2) =
      fun n : ℕ ↦ ‖f.coeff n‖ ^ 2 * radialMomentWeight ω n := funext fun n ↦ by
    rw [norm_smul, mul_pow, hnorm_e n]
  have hsum : Summable (fun n : ℕ ↦ ‖f.coeff n • e n‖ ^ 2) := by
    rw [heq]; exact f.summable_norm_sq_mul
  obtain ⟨L, hL, hLsq⟩ := hasSum_and_norm_sq_of_orthogonal (fun n ↦ f.coeff n • e n)
    (fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, horth_e i j hij]) hsum
  rw [heq, ← Complex.WeightedHardySpace.norm_sq_eq_tsum f] at hLsq
  refine ⟨L, hL, ?_⟩
  nlinarith [norm_nonneg L, norm_nonneg f]

private def weightedHardyToRadialBergman {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    [Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)]
    [Complex.IsDiscWeight (radialMomentWeight ω)]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) :
    Complex.WeightedHardySpace (radialMomentWeight ω) →ₗᵢ[ℂ]
      Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω) where
  toFun f := (exists_radialBergman_hasSum hpos f).choose
  map_add' f g := by
    refine ((exists_radialBergman_hasSum hpos (f + g)).choose_spec.1).unique ?_
    simpa [add_smul] using
      (exists_radialBergman_hasSum hpos f).choose_spec.1.add
        (exists_radialBergman_hasSum hpos g).choose_spec.1
  map_smul' c f := by
    refine ((exists_radialBergman_hasSum hpos (c • f)).choose_spec.1).unique ?_
    simpa [mul_smul] using (exists_radialBergman_hasSum hpos f).choose_spec.1.const_smul c
  norm_map' f := (exists_radialBergman_hasSum hpos f).choose_spec.2

private lemma weightedHardyToRadialBergman_apply_of_mem {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    [Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)]
    [Complex.IsDiscWeight (radialMomentWeight ω)]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    (f : Complex.WeightedHardySpace (radialMomentWeight ω)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedHardyToRadialBergman hpos f z = f z := by
  have hhas : HasSum
      (fun n : ℕ ↦ f.coeff n • Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) n)
      (weightedHardyToRadialBergman hpos f) :=
    (exists_radialBergman_hasSum hpos f).choose_spec.1
  have hev := (Complex.MeasureBergmanSpace.evalCLM (Complex.radialDiskMeasure ω) z hz).hasSum hhas
  simp only [Complex.MeasureBergmanSpace.evalCLM_apply, Complex.MeasureBergmanSpace.smul_apply,
    Complex.MeasureBergmanSpace.monomial_apply_of_mem _ _ hz] at hev
  rw [f.apply_of_mem hz]
  exact hev.tsum_eq.symm

private lemma range_weightedHardyToRadialBergman_eq_univ {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    [Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)]
    [Complex.IsDiscWeight (radialMomentWeight ω)]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) :
    Set.range (weightedHardyToRadialBergman hpos) = Set.univ := by
  have hcl : IsClosed (Set.range (weightedHardyToRadialBergman hpos)) :=
    (weightedHardyToRadialBergman hpos).isometry.isClosedEmbedding.isClosed_range
  let S : Submodule ℂ (Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω)) :=
    (weightedHardyToRadialBergman hpos).toLinearMap.range
  have horth_bot : Sᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Submodule.mem_bot]
    refine Complex.MeasureBergmanSpace.ext fun z hz ↦ ?_
    have hcoeff0 : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 = 0 := fun n ↦ by
      have hm_mem : Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) n ∈ S := by
        refine ⟨Complex.WeightedHardySpace.monomial (radialMomentWeight ω) n, ?_⟩
        refine Complex.MeasureBergmanSpace.ext fun w hw ↦ ?_
        change weightedHardyToRadialBergman hpos
          (Complex.WeightedHardySpace.monomial (radialMomentWeight ω) n) w = _
        rw [weightedHardyToRadialBergman_apply_of_mem hpos _ hw,
          Complex.WeightedHardySpace.monomial_apply_of_mem _ _ hw,
          Complex.MeasureBergmanSpace.monomial_apply_of_mem _ _ hw]
      have hin0 := (Submodule.mem_orthogonal S g).mp hg _ hm_mem
      rw [inner_monomial_radialDiskMeasure_eq_taylorCoeff hpos g n] at hin0
      have hw_pos := (isDiscWeight_radialMomentWeight hpos).pos n
      exact (mul_eq_zero.mp hin0).resolve_right (Complex.ofReal_ne_zero.mpr hw_pos.ne')
    have hts := Complex.taylorSeries_eq_on_ball' hz g.differentiableOn
    simp only [sub_zero] at hts
    rw [← hts]
    simp [hcoeff0]
  have htop : S = ⊤ := by
    have _hcomp : CompleteSpace S := hcl.completeSpace_coe
    rw [← S.orthogonal_orthogonal, horth_bot, Submodule.bot_orthogonal_eq_top]
  exact Set.eq_univ_of_forall fun g ↦ by
    have hgS : g ∈ S := by rw [htop]; trivial
    exact hgS

/-- The canonical value-preserving `ℂ`-linear isometric isomorphism identifying the radial Bergman
space `Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω)` with the weighted Hardy space
`Complex.WeightedHardySpace (radialMomentWeight ω)`. -/
def radialBergmanWeightedHardyEquiv (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    [Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)]
    [Complex.IsDiscWeight (radialMomentWeight ω)]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) :
    Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω) ≃ₗᵢ[ℂ]
      Complex.WeightedHardySpace (radialMomentWeight ω) :=
  (LinearIsometryEquiv.ofSurjective (weightedHardyToRadialBergman hpos)
    (Set.range_eq_univ.mp (range_weightedHardyToRadialBergman_eq_univ hpos))).symm

@[simp, grind =] theorem radialBergmanWeightedHardyEquiv_apply_of_mem (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    [Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)]
    [Complex.IsDiscWeight (radialMomentWeight ω)]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    (f : Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    radialBergmanWeightedHardyEquiv ω hpos f z = f z := by
  have hsymm :
      weightedHardyToRadialBergman hpos (radialBergmanWeightedHardyEquiv ω hpos f) = f := by
    let e := LinearIsometryEquiv.ofSurjective (weightedHardyToRadialBergman hpos)
      (Set.range_eq_univ.mp (range_weightedHardyToRadialBergman_eq_univ hpos))
    exact e.apply_symm_apply f
  calc radialBergmanWeightedHardyEquiv ω hpos f z
      = weightedHardyToRadialBergman hpos (radialBergmanWeightedHardyEquiv ω hpos f) z :=
          (weightedHardyToRadialBergman_apply_of_mem hpos _ hz).symm
    _ = f z := by rw [hsymm]

@[simp, grind =] theorem radialBergmanWeightedHardyEquiv_monomial (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    [Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)]
    [Complex.IsDiscWeight (radialMomentWeight ω)]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) (n : ℕ) :
    radialBergmanWeightedHardyEquiv ω hpos
        (Complex.MeasureBergmanSpace.monomial (Complex.radialDiskMeasure ω) n) =
      Complex.WeightedHardySpace.monomial (radialMomentWeight ω) n := by
  refine Complex.WeightedHardySpace.ext fun z hz ↦ ?_
  rw [radialBergmanWeightedHardyEquiv_apply_of_mem ω hpos _ hz,
    Complex.MeasureBergmanSpace.monomial_apply_of_mem _ _ hz,
    Complex.WeightedHardySpace.monomial_apply_of_mem _ _ hz]

/-- **Radial Bergman Isometric Equivalence Theorem**: for every finite radial Borel measure `ω`
on `[0, 1)` supported arbitrarily close to `1`, the radial Bergman space `A²_ω(𝔻)` is unitarily
equivalent to `WeightedHardySpace (radialMomentWeight ω)` with matching reproducing kernels and
specialization to the unweighted Bergman weight `(n + 1)⁻¹` when `ω = volume`. -/
theorem radialBergman_isometricEquiv_weightedHardy (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    [Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)]
    [Complex.IsDiscWeight (radialMomentWeight ω)]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) :
    (∀ (f : Complex.MeasureBergmanSpace (Complex.radialDiskMeasure ω)) {z : ℂ},
        z ∈ ball (0 : ℂ) 1 → radialBergmanWeightedHardyEquiv ω hpos f z = f z) ∧
      (∀ (z w : ℂ), z ∈ ball (0 : ℂ) 1 → ∀ (hw : w ∈ ball (0 : ℂ) 1),
        Complex.measureBergmanKernel (Complex.radialDiskMeasure ω) z w =
          Complex.WeightedHardySpace.reproducingKernel (radialMomentWeight ω) hw z) ∧
      (∀ n : ℕ, radialMomentWeight volume n = ((n : ℝ) + 1)⁻¹) := by
  refine ⟨fun f _ hz ↦ radialBergmanWeightedHardyEquiv_apply_of_mem ω hpos f hz, fun z w hz hw ↦ ?_,
    radialMomentWeight_volume⟩
  rw [Complex.measureBergmanKernel_radialDiskMeasure_eq_tsum hpos hz hw,
    Complex.WeightedHardySpace.reproducingKernel_apply_of_mem _ hw hz]
  refine tsum_congr fun n ↦ ?_
  rw [radialMomentWeight_def, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm z (star w),
    div_eq_inv_mul, Complex.star_def]

/-- Concrete non-vacuity witness specializing `radialBergman_isometricEquiv_weightedHardy` to
Lebesgue measure `volume` on `[0, 1)`, verifying joint satisfiability of all hypotheses. -/
theorem radialBergman_volume_witness :
    ∃ (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < volume (Ico r 1)),
      let _ : Complex.IsBergmanRKHS (Complex.radialDiskMeasure volume) :=
        Complex.isBergmanRKHS_of_radialDiskMeasure hpos
      let _ : Complex.IsDiscWeight (radialMomentWeight volume) :=
        isDiscWeight_radialMomentWeight hpos
      (∀ (f : Complex.MeasureBergmanSpace (Complex.radialDiskMeasure volume)) {z : ℂ},
          z ∈ ball (0 : ℂ) 1 → radialBergmanWeightedHardyEquiv volume hpos f z = f z) ∧
        (∀ n : ℕ, radialMomentWeight volume n = ((n : ℝ) + 1)⁻¹) := by
  have hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < volume (Ico r 1) := fun r hr ↦ by
    simp [Real.volume_Ico, hr.2]
  let _hrkhs : Complex.IsBergmanRKHS (Complex.radialDiskMeasure volume) :=
    Complex.isBergmanRKHS_of_radialDiskMeasure hpos
  let _hdw : Complex.IsDiscWeight (radialMomentWeight volume) :=
    isDiscWeight_radialMomentWeight hpos
  refine ⟨hpos, (radialBergman_isometricEquiv_weightedHardy volume hpos).1,
    (radialBergman_isometricEquiv_weightedHardy volume hpos).2.2⟩

/-! ### 3. Szegő and Bergman Reproducing Kernel Square Identity -/

/-- Closed form of the unit-weight Szegő reproducing kernel on `Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_unitWeight_apply_of_mem {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.WeightedHardySpace.reproducingKernel (fun _ : ℕ ↦ (1 : ℝ)) hw z =
      (1 - star w * z)⁻¹ := by
  rw [Complex.WeightedHardySpace.reproducingKernel_apply_of_mem _ hw hz]
  simp only [Complex.ofReal_one, div_one]
  have hlt : ‖star w * z‖ < 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg w, norm_nonneg z, mem_ball_zero_iff.mp hw, mem_ball_zero_iff.mp hz]
  exact (hasSum_geometric_of_norm_lt_one hlt).tsum_eq

/-- Closed form of the standard Bergman reproducing kernel on `Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_bergmanWeight_apply_of_mem {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.WeightedHardySpace.reproducingKernel (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) hw z =
      ((1 - star w * z) ^ 2)⁻¹ := by
  rw [Complex.WeightedHardySpace.reproducingKernel_apply_of_mem _ hw hz]
  have hlt : star w * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_star]
    nlinarith [norm_nonneg w, norm_nonneg z, mem_ball_zero_iff.mp hw, mem_ball_zero_iff.mp hz]
  have hser := Complex.weightedKernelSeries_bergman hlt
  rw [Complex.weightedKernelSeries_def] at hser
  refine (tsum_congr fun n ↦ ?_).trans hser
  simp only [Complex.star_def, div_eq_inv_mul]

/-- Closed form of `Complex.measureBergmanKernel Complex.diskAreaMeasure` on `ball (0 : ℂ) 1`. -/
theorem measureBergmanKernel_diskAreaMeasure_apply_of_mem {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.measureBergmanKernel Complex.diskAreaMeasure z w = ((1 - star w * z) ^ 2)⁻¹ := by
  have hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < volume (Ico r 1) := fun r hr ↦ by
    simp [Real.volume_Ico, hr.2]
  rw [← Complex.radialDiskMeasure_volume,
    Complex.measureBergmanKernel_radialDiskMeasure_eq_tsum hpos hz hw]
  have hvol : ∀ n : ℕ,
      ((2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂volume)⁻¹ : ℂ) * (z * star w) ^ n =
        ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)⁻¹ * (star w * z) ^ n := fun n ↦ by
    have hr := radialMomentWeight_volume n
    rw [radialMomentWeight_def, bergmanWeight_apply] at hr
    have hrc : ((2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂volume : ℝ) : ℂ) =
        ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] at hrc ⊢
    rw [hrc, mul_comm z (star w)]
  simp_rw [hvol]
  have hlt : star w * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_star]
    nlinarith [norm_nonneg w, norm_nonneg z, mem_ball_zero_iff.mp hw, mem_ball_zero_iff.mp hz]
  have hser := Complex.weightedKernelSeries_bergman hlt
  rw [Complex.weightedKernelSeries_def] at hser
  exact hser

/-- **Szegő–Bergman Reproducing Kernel Square Identity**: on `𝔻 × 𝔻`, the unweighted Bergman
kernel equals the pointwise square of the Hardy Szegő kernel,
`K_{A²}(z, w) = (1 - w̄ z)⁻² = K_{H²}(z, w)²`. -/
theorem szegoKernel_bergmanKernel_square_eq {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.measureBergmanKernel Complex.diskAreaMeasure z w =
        ((TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩).diskFunction z) ^ 2 ∧
      Complex.WeightedHardySpace.reproducingKernel (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) hw z =
        (Complex.WeightedHardySpace.reproducingKernel (fun _ : ℕ ↦ (1 : ℝ)) hw z) ^ 2 := by
  have hsz_tc : (TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩).diskFunction z =
      (1 - star w * z)⁻¹ :=
    TauCeti.HardySpace.diskFunction_reproducingKernel ⟨w, hw⟩ (mem_ball_zero_iff.mp hz)
  rw [measureBergmanKernel_diskAreaMeasure_apply_of_mem hz hw, hsz_tc,
    reproducingKernel_bergmanWeight_apply_of_mem hz hw,
    reproducingKernel_unitWeight_apply_of_mem hz hw, inv_pow]
  exact ⟨rfl, rfl⟩

/-! ### 4. Dirichlet–Hardy–Bergman Continuous Inclusions -/

/-- The Parseval weight `dirichletTwoWeight n = max 1 n` for `Complex.DiskDirichletSpace 2`. -/
@[expose] def dirichletTwoWeight : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (n : ℝ)

private lemma one_le_dirichletTwoWeight (n : ℕ) : (1 : ℝ) ≤ dirichletTwoWeight n := by
  dsimp [dirichletTwoWeight]
  split_ifs with h0
  · exact le_rfl
  · exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr h0)

private lemma taylorCoeff_derivBergman_eq (f : Complex.DiskDirichletSpace 2) (n : ℕ) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 n (f.derivBergman) =
      ((n + 1 : ℂ)) * Complex.DiskDirichletSpace.taylorCoeffCLM 2 (n + 1) f := by
  rw [Complex.DiskBergmanSpace.taylorCoeffCLM_apply,
    Complex.DiskDirichletSpace.taylorCoeffCLM_apply]
  have hcongr : EqOn (f.derivBergman : ℂ → ℂ) (deriv (f : ℂ → ℂ)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (f.deriv_eq_derivBergman hz).symm
  have hiter : iteratedDeriv n (f.derivBergman : ℂ → ℂ) 0 = iteratedDeriv n (deriv (f : ℂ → ℂ)) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq n
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hcongr)
  rw [hiter, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn1]

/-- **Dirichlet Space Parseval Identity**: for every `f : Complex.DiskDirichletSpace 2`,
`‖f‖² = |f(0)|² + ∑_{n=1}^∞ n |â_n|²`. -/
theorem parseval_diskDirichletSpace_two (f : Complex.DiskDirichletSpace 2) :
    HasSum (fun n : ℕ ↦ dirichletTwoWeight n *
      ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 n f‖ ^ 2) (‖f‖ ^ 2) := by
  have hnorm_sq : ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f.derivBergman‖ ^ 2 := by
    simpa only [Real.rpow_two] using f.norm_rpow_eq
  have hb := Complex.WeightedHardySpace.parseval_diskBergmanSpace_two f.derivBergman
  have hb' : HasSum (fun n : ℕ ↦ dirichletTwoWeight (n + 1) *
      ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2) (‖f.derivBergman‖ ^ 2) := by
    refine hb.congr_fun fun n ↦ ?_
    rw [taylorCoeff_derivBergman_eq f n, norm_mul, mul_pow]
    have hnorm_n1 : ‖((n + 1 : ℂ))‖ ^ 2 = ((n : ℝ) + 1) ^ 2 := by
      have hc : ((n + 1 : ℂ)) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_n1]
    dsimp only [dirichletTwoWeight]
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  rw [hnorm_sq, add_comm]
  have h0 : dirichletTwoWeight 0 * ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 0 f‖ ^ 2 =
      ‖f 0‖ ^ 2 := by
    simp [dirichletTwoWeight, Complex.DiskDirichletSpace.taylorCoeffCLM_apply]
  rw [← h0]
  have hrange : ∑ k ∈ Finset.range 1,
      dirichletTwoWeight k * ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 k f‖ ^ 2 =
      dirichletTwoWeight 0 * ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 0 f‖ ^ 2 := by
    simp
  rw [← hrange]
  exact (hasSum_nat_add_iff' 1).mp (by simpa [add_sub_cancel_right] using hb')

private lemma dirichletTwo_summable_taylorCoeff_sq (f : Complex.DiskDirichletSpace 2) :
    Summable (fun n : ℕ ↦ ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 n f‖ ^ 2 * (1 : ℝ)) ∧
      ∑' n : ℕ, ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 n f‖ ^ 2 * (1 : ℝ) ≤ ‖f‖ ^ 2 := by
  have hp := parseval_diskDirichletSpace_two f
  have hsumm : Summable
      (fun n : ℕ ↦ ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 n f‖ ^ 2 * (1 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp.summable
    rw [mul_one]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_dirichletTwoWeight n)
  refine ⟨hsumm, ?_⟩
  rw [← hp.tsum_eq]
  refine hsumm.tsum_le_tsum (fun n ↦ ?_) hp.summable
  rw [mul_one]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_dirichletTwoWeight n)

/-- Canonical contractive `ℂ`-linear inclusion `DiskDirichletSpace 2 →L[ℂ] DiskHardySpace 2`
(`𝒟 ↪ H²(𝔻)`). -/
def dirichletTwoToDiskHardyTwo : Complex.DiskDirichletSpace 2 →L[ℂ] Complex.DiskHardySpace 2 := by
  let toWH : Complex.DiskDirichletSpace 2 →ₗ[ℂ]
      Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) :=
    { toFun := fun f ↦
        Complex.WeightedHardySpace.ofCoeff
          (fun n ↦ Complex.DiskDirichletSpace.taylorCoeffCLM 2 n f)
          (dirichletTwo_summable_taylorCoeff_sq f).1
      map_add' := fun f g ↦ Complex.WeightedHardySpace.ext_coeff fun n ↦ by
        simp only [Complex.WeightedHardySpace.coeff_ofCoeff, Complex.WeightedHardySpace.coeff_add,
          map_add]
      map_smul' := fun c f ↦ Complex.WeightedHardySpace.ext_coeff fun n ↦ by
        simp only [Complex.WeightedHardySpace.coeff_ofCoeff, Complex.WeightedHardySpace.coeff_smul,
          map_smul, smul_eq_mul, RingHom.id_apply] }
  have hbound : ∀ f : Complex.DiskDirichletSpace 2, ‖toWH f‖ ≤ 1 * ‖f‖ := fun f ↦ by
    rw [one_mul]
    have hsq : ‖toWH f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [Complex.WeightedHardySpace.norm_sq_eq_tsum (toWH f)]
      simpa [toWH] using (dirichletTwo_summable_taylorCoeff_sq f).2
    nlinarith [norm_nonneg (toWH f), norm_nonneg f]
  exact (Complex.WeightedHardySpace.diskHardyTwoEquiv.symm :
      Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) →L[ℂ]
        Complex.DiskHardySpace 2).comp (LinearMap.mkContinuous toWH 1 hbound)

@[simp, grind =] theorem dirichletTwoToDiskHardyTwo_apply_of_mem
    (f : Complex.DiskDirichletSpace 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dirichletTwoToDiskHardyTwo f z = f z := by
  dsimp only [dirichletTwoToDiskHardyTwo, ContinuousLinearMap.comp_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  change Complex.WeightedHardySpace.diskHardyTwoEquiv.symm _ z = f z
  rw [Complex.WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun,
    Complex.WeightedHardySpace.ofCoeff_apply_of_mem _ _ hz]
  exact (Complex.DiskDirichletSpace.hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq

theorem norm_dirichletTwoToDiskHardyTwo_apply_le (f : Complex.DiskDirichletSpace 2) :
    ‖dirichletTwoToDiskHardyTwo f‖ ≤ ‖f‖ := by
  dsimp only [dirichletTwoToDiskHardyTwo, ContinuousLinearMap.comp_apply]
  change ‖Complex.WeightedHardySpace.diskHardyTwoEquiv.symm _‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hsq : ‖Complex.WeightedHardySpace.ofCoeff
      (fun n ↦ Complex.DiskDirichletSpace.taylorCoeffCLM 2 n f)
      (dirichletTwo_summable_taylorCoeff_sq f).1‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
    simpa using (dirichletTwo_summable_taylorCoeff_sq f).2
  nlinarith [norm_nonneg (Complex.WeightedHardySpace.ofCoeff
    (fun n ↦ Complex.DiskDirichletSpace.taylorCoeffCLM 2 n f)
    (dirichletTwo_summable_taylorCoeff_sq f).1), norm_nonneg f]

theorem norm_dirichletTwoToDiskHardyTwo : ‖dirichletTwoToDiskHardyTwo‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_dirichletTwoToDiskHardyTwo_apply_le f) ?_
  have hmap : dirichletTwoToDiskHardyTwo (Complex.DiskDirichletSpace.monomial 2 0) =
      Complex.DiskHardySpace.monomial 2 0 := by
    refine Complex.DiskHardySpace.ext fun z hz ↦ ?_
    rw [dirichletTwoToDiskHardyTwo_apply_of_mem _ hz,
      Complex.DiskDirichletSpace.monomial_apply_of_mem _ _ hz,
      Complex.DiskHardySpace.monomial_apply_of_mem _ hz]
  have hnorm0 : ‖Complex.DiskDirichletSpace.monomial 2 0‖ = 1 := by
    have hsq : ‖Complex.DiskDirichletSpace.monomial 2 0‖ ^ 2 =
        ‖Complex.DiskDirichletSpace.monomial 2 0 0‖ ^ 2 +
          ‖(Complex.DiskDirichletSpace.monomial 2 0).derivBergman‖ ^ 2 := by
      simpa only [Real.rpow_two] using
        (Complex.DiskDirichletSpace.monomial 2 0).norm_rpow_eq
    have hfst : Complex.DiskDirichletSpace.monomial 2 0 0 = 1 := by
      simp [mem_ball_self zero_lt_one]
    have hsnd : (Complex.DiskDirichletSpace.monomial 2 0).derivBergman = 0 := by
      refine Complex.DiskBergmanSpace.ext fun z hz ↦ ?_
      rw [← (Complex.DiskDirichletSpace.monomial 2 0).deriv_eq_derivBergman hz]
      have hcongr : EqOn (Complex.DiskDirichletSpace.monomial 2 0 : ℂ → ℂ)
          (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) := fun w hw ↦ by
        simp [hw]
      rw [Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hcongr)]
      simp
    rw [hfst, hsnd] at hsq
    norm_num at hsq
    rcases hsq with h | h
    · exact h
    · linarith [norm_nonneg (Complex.DiskDirichletSpace.monomial 2 0)]
  have hle := dirichletTwoToDiskHardyTwo.le_opNorm (Complex.DiskDirichletSpace.monomial 2 0)
  rw [hmap, Complex.DiskHardySpace.norm_monomial, hnorm0, mul_one] at hle
  exact hle

private lemma diskHardyTwo_summable_taylorCoeff_bergman (f : Complex.DiskHardySpace 2) :
    Summable (fun n : ℕ ↦
      ‖Complex.DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2 * ((n : ℝ) + 1)⁻¹) ∧
    ∑' n : ℕ, ‖Complex.DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2 * ((n : ℝ) + 1)⁻¹ ≤ ‖f‖ ^ 2 := by
  have hp := Complex.WeightedHardySpace.parseval_diskHardySpace_two f
  have hinv_le : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsumm : Summable
      (fun n : ℕ ↦ ‖Complex.DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2 * ((n : ℝ) + 1)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp.summable
    exact mul_le_of_le_one_right (sq_nonneg _) (hinv_le n)
  refine ⟨hsumm, ?_⟩
  rw [← hp.tsum_eq]
  refine hsumm.tsum_le_tsum (fun n ↦ ?_) hp.summable
  exact mul_le_of_le_one_right (sq_nonneg _) (hinv_le n)

/-- Canonical contractive `ℂ`-linear inclusion `DiskHardySpace 2 →L[ℂ] DiskBergmanSpace 2`
(`H²(𝔻) ↪ A²(𝔻)`). -/
def diskHardyTwoToDiskBergmanTwo : Complex.DiskHardySpace 2 →L[ℂ] Complex.DiskBergmanSpace 2 := by
  let toWH : Complex.DiskHardySpace 2 →ₗ[ℂ]
      Complex.WeightedHardySpace (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) :=
    { toFun := fun f ↦
        Complex.WeightedHardySpace.ofCoeff
          (fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 n f)
          (diskHardyTwo_summable_taylorCoeff_bergman f).1
      map_add' := fun f g ↦ Complex.WeightedHardySpace.ext_coeff fun n ↦ by
        simp only [Complex.WeightedHardySpace.coeff_ofCoeff, Complex.WeightedHardySpace.coeff_add,
          map_add]
      map_smul' := fun c f ↦ Complex.WeightedHardySpace.ext_coeff fun n ↦ by
        simp only [Complex.WeightedHardySpace.coeff_ofCoeff, Complex.WeightedHardySpace.coeff_smul,
          map_smul, smul_eq_mul, RingHom.id_apply] }
  have hbound : ∀ f : Complex.DiskHardySpace 2, ‖toWH f‖ ≤ 1 * ‖f‖ := fun f ↦ by
    rw [one_mul]
    have hsq : ‖toWH f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [Complex.WeightedHardySpace.norm_sq_eq_tsum (toWH f)]
      simpa [toWH] using (diskHardyTwo_summable_taylorCoeff_bergman f).2
    nlinarith [norm_nonneg (toWH f), norm_nonneg f]
  exact (Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm :
      Complex.WeightedHardySpace (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) →L[ℂ]
        Complex.DiskBergmanSpace 2).comp (LinearMap.mkContinuous toWH 1 hbound)

@[simp, grind =] theorem diskHardyTwoToDiskBergmanTwo_apply_of_mem
    (f : Complex.DiskHardySpace 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskHardyTwoToDiskBergmanTwo f z = f z := by
  dsimp only [diskHardyTwoToDiskBergmanTwo, ContinuousLinearMap.comp_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  change Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm _ z = f z
  rw [Complex.WeightedHardySpace.diskBergmanTwoEquiv_symm_apply_fun,
    Complex.WeightedHardySpace.ofCoeff_apply_of_mem _ _ hz]
  exact (Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq

theorem norm_diskHardyTwoToDiskBergmanTwo_apply_le (f : Complex.DiskHardySpace 2) :
    ‖diskHardyTwoToDiskBergmanTwo f‖ ≤ ‖f‖ := by
  dsimp only [diskHardyTwoToDiskBergmanTwo, ContinuousLinearMap.comp_apply]
  change ‖Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm _‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hsq : ‖Complex.WeightedHardySpace.ofCoeff
      (fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 n f)
      (diskHardyTwo_summable_taylorCoeff_bergman f).1‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
    simpa using (diskHardyTwo_summable_taylorCoeff_bergman f).2
  nlinarith [norm_nonneg (Complex.WeightedHardySpace.ofCoeff
    (fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 n f)
    (diskHardyTwo_summable_taylorCoeff_bergman f).1), norm_nonneg f]

theorem norm_diskHardyTwoToDiskBergmanTwo : ‖diskHardyTwoToDiskBergmanTwo‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_diskHardyTwoToDiskBergmanTwo_apply_le f) ?_
  have hmap : diskHardyTwoToDiskBergmanTwo (Complex.DiskHardySpace.monomial 2 0) =
      Complex.DiskBergmanSpace.monomial 2 0 := by
    refine Complex.DiskBergmanSpace.ext fun z hz ↦ ?_
    rw [diskHardyTwoToDiskBergmanTwo_apply_of_mem _ hz,
      Complex.DiskHardySpace.monomial_apply_of_mem _ hz,
      Complex.DiskBergmanSpace.monomial_apply_of_mem _ _ hz]
  have hnorm0 : ‖Complex.DiskBergmanSpace.monomial 2 0‖ = 1 := by
    have hsq := Complex.DiskBergmanSpace.norm_monomial_rpow (p := 2) 0
    norm_num at hsq
    rcases hsq with h | h
    · exact h
    · linarith [norm_nonneg (Complex.DiskBergmanSpace.monomial 2 0)]
  have hle := diskHardyTwoToDiskBergmanTwo.le_opNorm (Complex.DiskHardySpace.monomial 2 0)
  rw [hmap, Complex.DiskHardySpace.norm_monomial, hnorm0, mul_one] at hle
  exact hle

/-- **Dirichlet–Hardy–Bergman Continuous Inclusions Theorem**: establishes the contractive
scale chain `𝒟 ↪ H²(𝔻) ↪ A²(𝔻)` with sharp operator norms `‖ι‖ = 1`, the continuous Besov
embedding `B₂ ↪ H²(𝔻)` (`‖ι_{B₂ → H²} f‖ ≤ 9 ‖f‖`), and strictness witnesses
`(1 - z)^{-1/4} ∈ H²(𝔻) \ 𝒟` and `(1 - z)^{-3/4} ∈ A²(𝔻) \ H²(𝔻)`. -/
theorem dirichlet_hardy_bergman_continuousInclusions :
    ‖dirichletTwoToDiskHardyTwo‖ = 1 ∧
      ‖diskHardyTwoToDiskBergmanTwo‖ = 1 ∧
      (∀ (f : Complex.DiskDirichletSpace 2) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        diskHardyTwoToDiskBergmanTwo (dirichletTwoToDiskHardyTwo f) z = f z) ∧
      (∀ (f : Complex.DiskAnalyticBesovSpace (ENNReal.ofReal 2) (ENNReal.ofReal 2)) (z : ℂ),
        Complex.DiskAnalyticBesovSpace.toDiskHardySpace (p := 2) le_rfl f z = f z ∧
          ‖Complex.DiskAnalyticBesovSpace.toDiskHardySpace (p := 2) le_rfl f‖ ≤ 9 * ‖f‖) ∧
      (∃ g : Complex.DiskHardySpace 2,
        (∀ z ∈ ball (0 : ℂ) 1, g z = (1 - z) ^ (-(1 / 4 : ℂ))) ∧
        ¬ ∃ f : Complex.DiskDirichletSpace 2, EqOn (f : ℂ → ℂ) g (ball (0 : ℂ) 1)) ∧
      (∃ h : Complex.DiskBergmanSpace 2,
        (∀ z ∈ ball (0 : ℂ) 1, h z = (1 - z) ^ (-(3 / 4 : ℂ))) ∧
        ¬ ∃ g : Complex.DiskHardySpace 2, EqOn (g : ℂ → ℂ) h (ball (0 : ℂ) 1)) := by
  refine ⟨norm_dirichletTwoToDiskHardyTwo, norm_diskHardyTwoToDiskBergmanTwo,
    fun f _ hz ↦ by simp [hz],
    fun f z ↦ ⟨Complex.DiskAnalyticBesovSpace.toDiskHardySpace_apply le_rfl f z,
      Complex.DiskAnalyticBesovSpace.norm_toDiskHardySpace_le le_rfl f⟩, ?_, ?_⟩
  · refine ⟨Complex.DiskHardySpace.powerSubOne 2 (1 / 4 : ℂ) (by norm_num),
      fun _ hz ↦ Complex.DiskHardySpace.powerSubOne_apply_of_mem (1 / 4 : ℂ) _ hz, ?_⟩
    rintro ⟨f, hfg⟩
    have hnot := Complex.DiskDirichletSpace.not_memLp_deriv_powerSubOneFun_of_ne_zero_of_le_re
      (p := 2) (s := (1 / 4 : ℂ)) (by norm_num) (by norm_num)
    apply hnot
    have hae : deriv (Complex.DiskBergmanSpace.powerSubOneFun (1 / 4 : ℂ)) =ᵐ[
        Complex.diskAreaMeasure] (f.derivBergman : ℂ → ℂ) := by
      filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
      have hcongr : EqOn (Complex.DiskBergmanSpace.powerSubOneFun (1 / 4 : ℂ)) (f : ℂ → ℂ)
          (ball (0 : ℂ) 1) := fun w hw ↦ by
        rw [Complex.DiskBergmanSpace.powerSubOneFun_def, hfg hw]
        exact (Complex.DiskHardySpace.powerSubOne_apply_of_mem (1 / 4 : ℂ) _ hw).symm
      rw [Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hcongr),
        f.deriv_eq_derivBergman hz]
    exact f.derivBergman.memLp.ae_eq hae.symm
  · refine ⟨Complex.DiskBergmanSpace.powerSubOne 2 (3 / 4 : ℂ) (by norm_num),
      fun _ hz ↦ Complex.DiskBergmanSpace.powerSubOne_apply_of_mem (3 / 4 : ℂ) _ hz, ?_⟩
    rintro ⟨g, hgh⟩
    have hnot : ¬ Complex.DiskHardySpace.SatisfiesHardyBound 2
        (fun z : ℂ ↦ (1 - z) ^ (-((1 / 2 : ℝ) : ℂ))) :=
      Complex.DiskHardySpace.not_satisfiesHardyBound_powerSubOne 2
    apply hnot
    refine ⟨‖(2 : ℝ) ^ (1 / 4 : ℝ) * ‖g‖‖ ^ (2 : ℝ), fun r hr ↦ ?_⟩
    obtain ⟨hr0, hr1⟩ := hr
    have hle_rad : Complex.DiskHardySpace.radialMean 2
        (fun z : ℂ ↦ (1 - z) ^ (-((1 / 2 : ℝ) : ℂ))) r ≤
        2 ^ (1 / 2 : ℝ) * Complex.DiskHardySpace.radialMean 2 (g : ℂ → ℂ) r := by
      rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
        Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
      have h2pi_pos : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ h2pi_pos
      rw [← intervalIntegral.integral_const_mul]
      have hcont_c : Continuous (fun t : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
      refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun θ _ ↦ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        have h1 : ContinuousOn (fun θ : ℝ ↦
            (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((1 / 2 : ℝ) : ℂ)))
            (uIcc 0 (2 * Real.pi)) :=
          (continuousOn_const.sub hcont_c.continuousOn).cpow_const fun θ _ ↦
            Complex.mem_slitPlane_iff.mpr (Or.inl (by
              have hre := Complex.re_le_norm ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
              have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
                  Complex.norm_exp_I_mul_ofReal, mul_one]
                exact hr1
              change 0 < (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re
              rw [Complex.sub_re, Complex.one_re]
              linarith))
        exact h1.norm.rpow_const fun _ _ ↦ Or.inr (by norm_num)
      · refine ContinuousOn.intervalIntegrable ?_
        have hmaps : MapsTo (fun t : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
            (uIcc 0 (2 * Real.pi)) (ball (0 : ℂ) 1) := fun θ _ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            Complex.norm_exp_I_mul_ofReal, mul_one]
          exact hr1
        exact ((g.continuousOn.comp hcont_c.continuousOn hmaps).norm.rpow_const
          fun _ _ ↦ Or.inr (by norm_num)).const_mul _
      · let ζ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        have hζb : ζ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          dsimp [ζ]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            Complex.norm_exp_I_mul_ofReal, mul_one]
          exact hr1
        change ‖(1 - ζ) ^ (-((1 / 2 : ℝ) : ℂ))‖ ^ (2 : ℝ) ≤
          (2 : ℝ) ^ (1 / 2 : ℝ) * ‖g ζ‖ ^ (2 : ℝ)
        have hgz : g ζ = (1 - ζ) ^ (-(3 / 4 : ℂ)) := by
          rw [hgh hζb, Complex.DiskBergmanSpace.powerSubOne_apply_of_mem (3 / 4 : ℂ) _ hζb]
        rw [hgz]
        have h1z_ne : 1 - ζ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
          have : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζb
          rw [← h, norm_one] at this
          exact lt_irrefl _ this)
        have h1z_pos : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr h1z_ne
        have h1z_le : ‖1 - ζ‖ ≤ 2 := by
          calc ‖1 - ζ‖ ≤ ‖(1 : ℂ)‖ + ‖ζ‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by simp [(mem_ball_zero_iff.mp hζb).le]
            _ = 2 := by norm_num
        rw [Complex.norm_cpow_of_ne_zero h1z_ne, Complex.norm_cpow_of_ne_zero h1z_ne]
        have him1 : (-((1 / 2 : ℝ) : ℂ)).im = 0 := by norm_num
        have him2 : (-(3 / 4 : ℂ)).im = 0 := by norm_num
        have hre1 : (-((1 / 2 : ℝ) : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
        have hre2 : (-(3 / 4 : ℂ)).re = -(3 / 4 : ℝ) := by norm_num
        rw [him1, him2, hre1, hre2, mul_zero, Real.exp_zero, div_one, div_one]
        have hq_pos : 0 < ‖1 - ζ‖ / 2 := div_pos h1z_pos zero_lt_two
        have hq_le : ‖1 - ζ‖ / 2 ≤ 1 := (div_le_one zero_lt_two).mpr h1z_le
        have hrpow_le : (‖1 - ζ‖ / 2) ^ (-(1 / 2 : ℝ)) ≤ (‖1 - ζ‖ / 2) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le (by norm_num)
        rw [Real.div_rpow h1z_pos.le zero_le_two, Real.div_rpow h1z_pos.le zero_le_two] at hrpow_le
        have hbase : ‖1 - ζ‖ ^ (-(1 / 2 : ℝ)) ≤
            (2 : ℝ) ^ (1 / 4 : ℝ) * ‖1 - ζ‖ ^ (-(3 / 4 : ℝ)) := by
          have h2a : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
          have hmul : ‖1 - ζ‖ ^ (-(1 / 2 : ℝ)) ≤
              (2 : ℝ) ^ (-(1 / 2 : ℝ)) / (2 : ℝ) ^ (-(3 / 4 : ℝ)) * ‖1 - ζ‖ ^ (-(3 / 4 : ℝ)) := by
            have := (div_le_iff₀ h2a).mp hrpow_le
            calc ‖1 - ζ‖ ^ (-(1 / 2 : ℝ))
                ≤ ‖1 - ζ‖ ^ (-(3 / 4 : ℝ)) / (2 : ℝ) ^ (-(3 / 4 : ℝ)) *
                    (2 : ℝ) ^ (-(1 / 2 : ℝ)) := this
              _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) / (2 : ℝ) ^ (-(3 / 4 : ℝ)) *
                    ‖1 - ζ‖ ^ (-(3 / 4 : ℝ)) := by ring
          rw [← Real.rpow_sub zero_lt_two] at hmul
          norm_num at hmul
          exact hmul
        have hsq := Real.rpow_le_rpow (Real.rpow_nonneg h1z_pos.le _) hbase
          (by norm_num : (0 : ℝ) ≤ 2)
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg h1z_pos.le _),
          ← Real.rpow_mul zero_le_two] at hsq
        have hexp : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
        rw [hexp] at hsq
        exact hsq
    have hnorm_rhs : (2 : ℝ) ^ (1 / 2 : ℝ) * ‖g‖ ^ (2 : ℝ) =
        ‖(2 : ℝ) ^ (1 / 4 : ℝ) * ‖g‖‖ ^ (2 : ℝ) := by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg g)),
        Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (norm_nonneg g),
        ← Real.rpow_mul zero_le_two]
      norm_num
    rw [← hnorm_rhs]
    exact hle_rad.trans
      (mul_le_mul_of_nonneg_left (g.radialMean_le_norm_rpow ⟨hr0, hr1⟩)
        (Real.rpow_nonneg zero_le_two _))

/-! ### 5. Bounded–BMOA–Bloch Embedding Chain -/

private def ofHInftyToBMOA (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Complex.DiskBMOASpace :=
  Complex.DiskBMOASpace.ofBounded (Complex.mem_HInftyBanachAlg_iff.mp f.2) (norm_nonneg f)
    fun z hz ↦ by
      simpa [Complex.bcfZeroExtend_of_mem _ hz] using Complex.norm_bcfZeroExtend_le_norm f z

private lemma ofHInftyToBMOA_apply_of_mem (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofHInftyToBMOA f z = f.1 ⟨z, hz⟩ := by
  dsimp only [ofHInftyToBMOA]
  rw [Complex.DiskBMOASpace.ofBounded_apply_of_mem _ _ _ hz, Complex.bcfZeroExtend_of_mem _ hz]

/-- Continuous `ℂ`-linear inclusion `HInftyBanachAlg (ball 0 1) →L[ℂ] DiskBMOASpace`
(`H∞(𝔻) ↪ BMOA(𝔻)`) with operator norm at most `3`. -/
def hInftyToDiskBMOA : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ] Complex.DiskBMOASpace :=
  LinearMap.mkContinuous
    { toFun := ofHInftyToBMOA
      map_add' := fun f g ↦ Complex.DiskBMOASpace.ext_ball fun z hz ↦ by
        rw [Complex.DiskBMOASpace.add_apply, ofHInftyToBMOA_apply_of_mem _ hz,
          ofHInftyToBMOA_apply_of_mem _ hz, ofHInftyToBMOA_apply_of_mem _ hz]
        rfl
      map_smul' := fun c f ↦ Complex.DiskBMOASpace.ext_ball fun z hz ↦ by
        rw [RingHom.id_apply, Complex.DiskBMOASpace.smul_apply,
          ofHInftyToBMOA_apply_of_mem _ hz, ofHInftyToBMOA_apply_of_mem _ hz]
        rfl }
    3 fun f ↦ Complex.DiskBMOASpace.norm_ofBounded_le
      (Complex.mem_HInftyBanachAlg_iff.mp f.2) (norm_nonneg f) fun z hz ↦ by
        simpa [Complex.bcfZeroExtend_of_mem _ hz] using Complex.norm_bcfZeroExtend_le_norm f z

@[simp, grind =] theorem hInftyToDiskBMOA_apply_of_mem
    (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hInftyToDiskBMOA f z = f.1 ⟨z, hz⟩ :=
  ofHInftyToBMOA_apply_of_mem f hz

private def ofBMOAToBloch (f : Complex.DiskBMOASpace) : Complex.DiskBlochSpace :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn f f.differentiableOn
    (Complex.satisfiesBlochBound_iff.mpr
      ⟨f.bmoaSeminorm, fun _ hz ↦ f.one_sub_norm_sq_mul_norm_deriv_le_bmoaSeminorm hz⟩)

private lemma ofBMOAToBloch_apply_of_mem (f : Complex.DiskBMOASpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofBMOAToBloch f z = f z :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Contractive continuous `ℂ`-linear inclusion `DiskBMOASpace →L[ℂ] DiskBlochSpace`
(`BMOA(𝔻) ↪ ℬ(𝔻)`) with operator norm at most `1`. -/
def diskBMOAToDiskBloch : Complex.DiskBMOASpace →L[ℂ] Complex.DiskBlochSpace :=
  LinearMap.mkContinuous
    { toFun := ofBMOAToBloch
      map_add' := fun f g ↦ Complex.DiskBlochSpace.ext_on_ball fun z hz ↦ by
        rw [Complex.DiskBlochSpace.add_apply, ofBMOAToBloch_apply_of_mem _ hz,
          ofBMOAToBloch_apply_of_mem _ hz, ofBMOAToBloch_apply_of_mem _ hz,
          Complex.DiskBMOASpace.add_apply]
      map_smul' := fun c f ↦ Complex.DiskBlochSpace.ext_on_ball fun z hz ↦ by
        rw [RingHom.id_apply, Complex.DiskBlochSpace.smul_apply,
          ofBMOAToBloch_apply_of_mem _ hz, ofBMOAToBloch_apply_of_mem _ hz,
          Complex.DiskBMOASpace.smul_apply] }
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Complex.DiskBlochSpace.norm_eq_norm_zero_add_seminorm,
        Complex.DiskBMOASpace.norm_eq_norm_zero_add_bmoaSeminorm,
        ofBMOAToBloch_apply_of_mem f (mem_ball_self zero_lt_one)]
      have hsem : (ofBMOAToBloch f).seminorm ≤ f.bmoaSeminorm := by
        refine (Complex.DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ ?_
        dsimp only [ofBMOAToBloch]
        rw [Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
        exact f.one_sub_norm_sq_mul_norm_deriv_le_bmoaSeminorm hz
      linarith

@[simp, grind =] theorem diskBMOAToDiskBloch_apply_of_mem (f : Complex.DiskBMOASpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    diskBMOAToDiskBloch f z = f z :=
  ofBMOAToBloch_apply_of_mem f hz

theorem norm_diskBMOAToDiskBloch_apply_le (f : Complex.DiskBMOASpace) :
    ‖diskBMOAToDiskBloch f‖ ≤ ‖f‖ :=
  (diskBMOAToDiskBloch.le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

theorem diskBMOAToDiskBloch_comp_hInftyToDiskBMOA :
    diskBMOAToDiskBloch.comp hInftyToDiskBMOA = Complex.DiskBlochSpace.ofHInftyCLM :=
  ContinuousLinearMap.ext fun f ↦ Complex.DiskBlochSpace.ext_on_ball fun z hz ↦ by
    rw [ContinuousLinearMap.comp_apply, diskBMOAToDiskBloch_apply_of_mem _ hz,
      hInftyToDiskBMOA_apply_of_mem f hz, Complex.DiskBlochSpace.ofHInftyCLM_apply,
      Complex.DiskBlochSpace.ofHInfty_apply_of_mem f hz]

/-- **Sharp Schwarz–Pick Bloch Bound**: for every bounded analytic `f ∈ H∞(𝔻)`,
`‖ofHInfty f‖_ℬ ≤ ‖f‖_∞` and `‖ofHInfty f‖ ≤ 2 * ‖f‖_∞`, with equality attained by `z ↦ z`. -/
theorem norm_blochSeminorm_ofHInfty_le (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (Complex.DiskBlochSpace.ofHInfty f).seminorm ≤ ‖f‖ ∧
      (Complex.DiskBlochSpace.ofHInfty Complex.hInftyCoord).seminorm = ‖Complex.hInftyCoord‖ := by
  have hle : ∀ g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      (Complex.DiskBlochSpace.ofHInfty g).seminorm ≤ ‖g‖ := fun g ↦ by
    refine (Complex.DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ ?_
    have hcongr : EqOn (Complex.DiskBlochSpace.ofHInfty g : ℂ → ℂ) (Complex.bcfZeroExtend g.1)
        (ball (0 : ℂ) 1) := fun w hw ↦ by
      rw [Complex.DiskBlochSpace.ofHInfty_apply_of_mem g hw, Complex.bcfZeroExtend_of_mem _ hw]
    rw [Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hcongr)]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpos : 0 < ‖g‖ + ε := by linarith [norm_nonneg g]
    let gε : ℂ → ℂ := fun w ↦ Complex.bcfZeroExtend g.1 w / ((‖g‖ + ε : ℝ) : ℂ)
    have hgε_maps : MapsTo gε (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w _ ↦ by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hpos.le, div_lt_one hpos]
      linarith [Complex.norm_bcfZeroExtend_le_norm g w]
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    have h1gz : 0 < 1 - ‖gε z‖ ^ 2 := by
      nlinarith [norm_nonneg (gε z), mem_ball_zero_iff.mp (hgε_maps hz)]
    have hsp := (div_le_div_iff₀ h1gz h1z).mp
      (TauCeti.norm_deriv_div_one_sub_norm_sq_le
        ((Complex.mem_HInftyBanachAlg_iff.mp g.2).div_const ((‖g‖ + ε : ℝ) : ℂ)) hgε_maps hz)
    have h1 : (1 - ‖z‖ ^ 2) * ‖deriv gε z‖ ≤ 1 := by nlinarith [norm_nonneg (gε z)]
    rw [show deriv gε z = deriv (Complex.bcfZeroExtend g.1) z / ((‖g‖ + ε : ℝ) : ℂ) by
      simp [gε, div_eq_mul_inv], norm_div, Complex.norm_of_nonneg hpos.le, mul_div_assoc',
      div_le_one hpos] at h1
    exact h1
  refine ⟨hle f, le_antisymm (hle _) ?_⟩
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hge :=
    (Complex.DiskBlochSpace.ofHInfty Complex.hInftyCoord).one_sub_sq_mul_norm_deriv_le_seminorm
      h0_mem
  have hcongr : EqOn (Complex.DiskBlochSpace.ofHInfty Complex.hInftyCoord : ℂ → ℂ) id
      (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [Complex.DiskBlochSpace.ofHInfty_apply_of_mem _ hw, Complex.coe_hInftyCoord_apply]
    rfl
  rw [Filter.EventuallyEq.deriv_eq
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_mem) hcongr), deriv_id'] at hge
  rw [Complex.norm_hInftyCoord]
  simpa using hge

/-- **Bounded–BMOA–Bloch Embedding Chain Theorem**: establishes continuous linear inclusions
`H∞(𝔻) ↪ BMOA(𝔻) ↪ ℬ(𝔻)` factoring `DiskBlochSpace.ofHInftyCLM`, sharp Bloch bounds, and
strictness witness `-log(1 - z) ∈ BMOA(𝔻) \ H∞(𝔻)`. -/
theorem hInfty_bmoa_bloch_embedding_chain :
    diskBMOAToDiskBloch.comp hInftyToDiskBMOA = Complex.DiskBlochSpace.ofHInftyCLM ∧
      (∀ f : Complex.DiskBMOASpace, ‖diskBMOAToDiskBloch f‖ ≤ ‖f‖) ∧
      (∃ g : Complex.DiskBMOASpace,
        ¬ BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖g z.1‖)) :=
  ⟨diskBMOAToDiskBloch_comp_hInftyToDiskBMOA,
   norm_diskBMOAToDiskBloch_apply_le,
   ⟨Complex.DiskBMOASpace.negLogOneSub, Complex.DiskBMOASpace.not_bddAbove_norm_negLogOneSub⟩⟩

/-! ### 6. Möbius Automorphism Invariance of Bloch and Analytic Besov Seminorms -/

/-- **Pointwise Schwarz–Pick Möbius Derivative Identity**: for every `a ∈ ball (0 : ℂ) 1` and
every `g : ℂ → ℂ` differentiable on `ball (0 : ℂ) 1`,
`(1 - ‖z‖²) * ‖deriv (g ∘ mobiusInvolution a) z‖ =
  (1 - ‖mobiusInvolution a z‖²) * ‖deriv g (mobiusInvolution a z)‖`. -/
theorem one_sub_norm_sq_mul_norm_deriv_comp_mobiusInvolution {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (g ∘ Complex.mobiusInvolution a) z‖ =
      (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) * ‖deriv g (Complex.mobiusInvolution a z)‖ := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 1 - star a * z ≠ 0 := Complex.one_sub_star_mul_ne_zero ha_lt hz_lt.le
  have hφ : HasDerivAt (Complex.mobiusInvolution a)
      (-(1 - (‖a‖ : ℂ) ^ 2) / (1 - star a * z) ^ 2) z :=
    Complex.hasDerivAt_mobiusInvolution hden
  have hφz : Complex.mobiusInvolution a z ∈ ball (0 : ℂ) 1 :=
    Complex.mapsTo_mobiusInvolution_ball ha hz
  have hg_at : HasDerivAt g (deriv g (Complex.mobiusInvolution a z))
      (Complex.mobiusInvolution a z) :=
    (hg.differentiableAt (isOpen_ball.mem_nhds hφz)).hasDerivAt
  have hcomp : deriv (g ∘ Complex.mobiusInvolution a) z =
      deriv g (Complex.mobiusInvolution a z) *
        (-(1 - (‖a‖ : ℂ) ^ 2) / (1 - star a * z) ^ 2) :=
    (hg_at.comp z hφ).deriv
  have h1a : 1 - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hnorm_φ' : ‖deriv (Complex.mobiusInvolution a) z‖ =
      (1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
    rw [hφ.deriv, norm_div, norm_neg, h1a, Complex.norm_real, Real.norm_of_nonneg h1a_pos.le,
      norm_pow]
  have h1_φz : 1 - ‖Complex.mobiusInvolution a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
    rw [Complex.mobiusInvolution_def, norm_div, div_pow,
      one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr hden)).ne',
      Complex.norm_sq_one_sub_star_mul_sub_norm_sq_sub a z]
  rw [hcomp, norm_mul, ← hφ.deriv, hnorm_φ', h1_φz]
  ring

/-- **Exact Möbius Invariance of the Bloch Seminorm** under `Complex.mobiusInvolution a`. -/
theorem blochSeminorm_comp_mobiusInvolution {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBlochSpace) :
    let hf_comp : Complex.SatisfiesBlochBound (f ∘ Complex.mobiusInvolution a) := by
      refine Complex.satisfiesBlochBound_iff.mpr ⟨f.seminorm, fun z hz ↦ ?_⟩
      rw [one_sub_norm_sq_mul_norm_deriv_comp_mobiusInvolution ha f.differentiableOn hz]
      exact f.one_sub_sq_mul_norm_deriv_le_seminorm (Complex.mapsTo_mobiusInvolution_ball ha hz)
    (Complex.DiskBlochSpace.mkOfDifferentiableOn (f ∘ Complex.mobiusInvolution a)
      (f.differentiableOn.comp
        (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
        (Complex.mapsTo_mobiusInvolution_ball ha)) hf_comp).seminorm = f.seminorm := by
  intro hf_comp
  let g := Complex.DiskBlochSpace.mkOfDifferentiableOn (f ∘ Complex.mobiusInvolution a)
    (f.differentiableOn.comp
      (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
      (Complex.mapsTo_mobiusInvolution_ball ha)) hf_comp
  have hle₁ : g.seminorm ≤ f.seminorm :=
    (Complex.DiskBlochSpace.seminorm_le_iff g).mpr fun z hz ↦ by
      rw [Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz,
        one_sub_norm_sq_mul_norm_deriv_comp_mobiusInvolution ha f.differentiableOn hz]
      exact f.one_sub_sq_mul_norm_deriv_le_seminorm (Complex.mapsTo_mobiusInvolution_ball ha hz)
  have hle₂ : f.seminorm ≤ g.seminorm :=
    (Complex.DiskBlochSpace.seminorm_le_iff f).mpr fun w hw ↦ by
      let z := Complex.mobiusInvolution a w
      have hz : z ∈ ball (0 : ℂ) 1 := Complex.mapsTo_mobiusInvolution_ball ha hw
      have hinv : Complex.mobiusInvolution a z = w :=
        Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp ha)
          (mem_ball_zero_iff.mp hw).le
      have hstep := g.one_sub_sq_mul_norm_deriv_le_seminorm hz
      rw [Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz,
        one_sub_norm_sq_mul_norm_deriv_comp_mobiusInvolution ha f.differentiableOn hz,
        hinv] at hstep
      exact hstep
  exact le_antisymm hle₁ hle₂

/-- **Exact Möbius Invariance of the Analytic Besov Area Energy**
`∫ z, ‖deriv g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂diskAreaMeasure` (`p > 1`). -/
theorem integral_besov_area_energy_comp_mobiusInvolution {p : ℝ} (hp : 1 < p)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ∫ z, ‖deriv (g ∘ Complex.mobiusInvolution a) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2)
        ∂Complex.diskAreaMeasure =
      ∫ w, ‖deriv g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2) ∂Complex.diskAreaMeasure := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hφ_diff : DifferentiableOn ℂ (Complex.mobiusInvolution a) (ball (0 : ℂ) 1) :=
    Complex.differentiableOn_mobiusInvolution ha_lt
  have hφ_bij : BijOn (Complex.mobiusInvolution a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    ⟨Complex.mapsTo_mobiusInvolution_ball ha,
     fun x hx y hy hxy ↦ by
       have hx' := Complex.mobiusInvolution_involutive ha_lt (mem_ball_zero_iff.mp hx).le
       have hy' := Complex.mobiusInvolution_involutive ha_lt (mem_ball_zero_iff.mp hy).le
       rw [← hx', ← hy', hxy],
     fun w hw ↦ ⟨Complex.mobiusInvolution a w, Complex.mapsTo_mobiusInvolution_ball ha hw,
       Complex.mobiusInvolution_involutive ha_lt (mem_ball_zero_iff.mp hw).le⟩⟩
  let h : ℂ → ℂ := fun w ↦ ((‖deriv g w‖ * (1 - ‖w‖ ^ 2) ^ (1 - 2 / p) : ℝ) : ℂ)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hh_norm : ∀ w ∈ ball (0 : ℂ) 1,
      ‖h w‖ ^ p = ‖deriv g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2) := fun w hw ↦ by
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
    dsimp [h]
    rw [Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h1w.le _)),
      Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg h1w.le _),
      ← Real.rpow_mul h1w.le]
    congr 2
    field_simp [hp0.ne']
  have hlhs_ae : (fun z : ℂ ↦
      ‖deriv (g ∘ Complex.mobiusInvolution a) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2)) =ᵐ[
      Complex.diskAreaMeasure] fun z : ℂ ↦
      ‖h (Complex.mobiusInvolution a z)‖ ^ p * ‖deriv (Complex.mobiusInvolution a) z‖ ^ 2 := by
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
    have hφz : Complex.mobiusInvolution a z ∈ ball (0 : ℂ) 1 :=
      Complex.mapsTo_mobiusInvolution_ball ha hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    have h1φz : 0 < 1 - ‖Complex.mobiusInvolution a z‖ ^ 2 := by
      nlinarith [norm_nonneg (Complex.mobiusInvolution a z), mem_ball_zero_iff.mp hφz]
    have hden : 1 - star a * z ≠ 0 :=
      Complex.one_sub_star_mul_ne_zero ha_lt (mem_ball_zero_iff.mp hz).le
    have hφ_at : HasDerivAt (Complex.mobiusInvolution a)
        (-(1 - (‖a‖ : ℂ) ^ 2) / (1 - star a * z) ^ 2) z :=
      Complex.hasDerivAt_mobiusInvolution hden
    have hg_at : HasDerivAt g (deriv g (Complex.mobiusInvolution a z))
        (Complex.mobiusInvolution a z) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hφz)).hasDerivAt
    have hcomp : ‖deriv (g ∘ Complex.mobiusInvolution a) z‖ =
        ‖deriv g (Complex.mobiusInvolution a z)‖ * ‖deriv (Complex.mobiusInvolution a) z‖ := by
      rw [(hg_at.comp z hφ_at).deriv, norm_mul, hφ_at.deriv]
    have hrel : (1 - ‖z‖ ^ 2) * ‖deriv (Complex.mobiusInvolution a) z‖ =
        1 - ‖Complex.mobiusInvolution a z‖ ^ 2 := by
      have h1a : 1 - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      rw [hφ_at.deriv, norm_div, norm_neg, h1a, Complex.norm_real,
        Real.norm_of_nonneg h1a_pos.le, norm_pow, Complex.mobiusInvolution_def, norm_div,
        div_pow, one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr hden)).ne',
        Complex.norm_sq_one_sub_star_mul_sub_norm_sq_sub a z]
      ring
    have hφ'_pos : 0 < ‖deriv (Complex.mobiusInvolution a) z‖ := by
      have hmul_pos : 0 < (1 - ‖z‖ ^ 2) * ‖deriv (Complex.mobiusInvolution a) z‖ := by
        rw [hrel]; exact h1φz
      exact pos_of_mul_pos_right hmul_pos h1z.le
    rw [hh_norm _ hφz, hcomp, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← hrel,
      Real.mul_rpow h1z.le hφ'_pos.le]
    have hp_split : ‖deriv (Complex.mobiusInvolution a) z‖ ^ p =
        ‖deriv (Complex.mobiusInvolution a) z‖ ^ (p - 2) *
          ‖deriv (Complex.mobiusInvolution a) z‖ ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hφ'_pos]
      ring_nf
    rw [hp_split]
    ring
  have hrhs_ae : (fun w : ℂ ↦ ‖deriv g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2)) =ᵐ[
      Complex.diskAreaMeasure] fun w : ℂ ↦ ‖h w‖ ^ p := by
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with w hw
    exact (hh_norm w hw).symm
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae]
  exact Complex.integral_norm_rpow_mul_norm_deriv_sq_eq_of_bijOn hφ_diff hφ_bij

/-- **Analytic Besov and Bloch Möbius Invariance Bridge**: combines exact Möbius invariance of
the Bloch seminorm and of the area-integral analytic Besov `B_p` (`p > 1`) energy under
unit-disk automorphisms `mobiusInvolution a`. -/
theorem analyticBesov_bloch_mobiusInvariance_bridge {p : ℝ} (hp : 1 < p)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    (∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) * ‖deriv (g ∘ Complex.mobiusInvolution a) z‖ =
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) * ‖deriv g (Complex.mobiusInvolution a z)‖) ∧
      ∫ z, ‖deriv (g ∘ Complex.mobiusInvolution a) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2)
          ∂Complex.diskAreaMeasure =
        ∫ w, ‖deriv g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2) ∂Complex.diskAreaMeasure :=
  ⟨fun _ hz ↦ one_sub_norm_sq_mul_norm_deriv_comp_mobiusInvolution ha hg hz,
   integral_besov_area_energy_comp_mobiusInvolution hp ha hg⟩

end ComplexAnalysis.DiskSpaceInterop
