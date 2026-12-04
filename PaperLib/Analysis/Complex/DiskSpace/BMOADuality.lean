/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BMOAFefferman
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Fefferman's $H^1$–$\mathrm{BMOA}$ Duality

Establishes the continuous sesquilinear Fefferman pairing `Complex.feffermanPairing` and the full
antilinear Banach-space isomorphism `Complex.DiskBMOASpace.hardyOneDualEquiv` identifying
`StrongDual ℂ (DiskHardySpace 1)` with `Complex.DiskBMOASpace` ($\mathrm{BMOA}(\mathbb{D})$):

- `Complex.DiskHardySpace.instFactOneLeOneReal`, `Complex.DiskHardySpace.eq_of_eq_on_monomial`,
  `Complex.DiskBMOASpace.toHardySpace`, `Complex.DiskBMOASpace.taylorCoeffCLM_szegoProjBMOA`:
  $H^1(\mathbb{D})$ monomial extensionality, canonical $H^2(\mathbb{T})$ boundary embedding of
  $\mathrm{BMOA}(\mathbb{D})$, and Taylor-coefficient formula for `Complex.szegoProjBMOA`.
- `Complex.feffermanPairing`, `Complex.norm_feffermanPairing_le`,
  `Complex.norm_feffermanPairing_apply_le`, `Complex.feffermanPairing_monomial`,
  `Complex.feffermanPairing_sum_smul_monomial`, `Complex.feffermanPairing_radDil`,
  `Complex.tendsto_tsum_taylorCoeff_pow_feffermanPairing`,
  `Complex.tendsto_integral_boundary_star_mul_feffermanPairing`,
  `Complex.tendsto_integral_radial_star_mul_feffermanPairing`:
  continuous sesquilinear pairing, operator-norm bound, polynomial/radial-dilation formulas, and
  Taylor-series, boundary-circle, and symmetric radial circle integral limit characterizations
  (`\label{prop:fefferman-pairing-extension}`).
- `Complex.feffermanPairing_injective`, `Complex.feffermanPairing_surjective`,
  `Complex.norm_le_two_mul_norm_feffermanPairing`, `Complex.DiskBMOASpace.hardyOneDualEquiv`,
  `Complex.DiskBMOASpace.norm_hardyOneDualEquiv_le`,
  `Complex.DiskBMOASpace.norm_hardyOneDualEquiv_symm_le`,
  `Complex.feffermanPairing_conjInvolution`,
  `Complex.DiskBMOASpace.hardyOneDualEquiv_symm_taylorCoeffCLM`,
  `Complex.DiskBMOASpace.hardyOneDualEquiv_symm_evalCLM_apply_of_mem`:
  Fefferman's antilinear isomorphism, two-sided norm bounds, conjugation compatibility, concrete
  witnesses, and Szegő kernel preimage (`\label{thm:fefferman-h1-bmoa-duality}`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### 1. Monomial Density Extensionality and $H^2(\mathbb{T})$ Boundary Embedding -/

section Setup

/-- Canonical witness `Fact (1 ≤ (1 : ℝ))` for the $p = 1$ Hardy space `DiskHardySpace 1`. -/
instance DiskHardySpace.instFactOneLeOneReal : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

/-- Two continuous `ℂ`-linear maps out of `DiskHardySpace p` agreeing on all monomials are equal. -/
theorem DiskHardySpace.eq_of_eq_on_monomial {p : ℝ} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T₁ T₂ : DiskHardySpace p →L[ℂ] E}
    (h : ∀ n : ℕ, T₁ (DiskHardySpace.monomial p n) = T₂ (DiskHardySpace.monomial p n)) :
    T₁ = T₂ := by
  have hspan : Set.EqOn T₁ T₂
      (Submodule.span ℂ (Set.range (DiskHardySpace.monomial p)) : Set (DiskHardySpace p)) :=
    fun _ hg ↦ Submodule.span_induction (p := fun x _ ↦ T₁ x = T₂ x)
      (by rintro _ ⟨n, rfl⟩; exact h n) (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun _ _ _ hx ↦ by simp [hx]) hg
  exact ContinuousLinearMap.ext fun g ↦ congrFun
    (Continuous.ext_on (DiskHardySpace.dense_span_monomial p) T₁.continuous T₂.continuous hspan) g

private lemma taylorCoeffCLM_one_eq_div (n : ℕ) (g : DiskHardySpace 1) :
    DiskHardySpace.taylorCoeffCLM 1 n g = iteratedDeriv n g 0 / (n.factorial : ℂ) := by
  rw [DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, div_eq_inv_mul]

private lemma radialMean_one_eq_integral_fourier (g : DiskHardySpace 1) (r : ℝ) :
    DiskHardySpace.radialMean 1 g r =
      ∫ θ : AddCircle (1 : ℝ), ‖g ((r : ℂ) * fourier (1 : ℤ) θ)‖ ∂AddCircle.haarAddCircle := by
  rw [DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def]
  congr 1; funext θ; rw [PolydiscHardyCore.circleChar_def, Real.rpow_one]

private lemma summable_norm_sq_bmoa_taylor (f : DiskBMOASpace) :
    Summable (fun n : ℕ ↦ ‖DiskBMOASpace.taylorCoeffCLM n f‖ ^ 2) := by
  simp_rw [DiskBMOASpace.taylorCoeffCLM_apply]
  exact (bddAbove_radialL2MeanSq_iff_summable_taylor f.differentiableOn).mp f.bddAbove_radial

/-- Canonical continuous linear embedding `DiskBMOASpace →L[ℂ] TauCeti.HardySpace` assigning to
each `f : DiskBMOASpace` its boundary $H^2(\mathbb{T})$ function. -/
def DiskBMOASpace.toHardySpace : DiskBMOASpace →L[ℂ] TauCeti.HardySpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ TauCeti.hardyBasis.repr.symm ⟨fun n ↦ DiskBMOASpace.taylorCoeffCLM n f,
        memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          summable_norm_sq_bmoa_taylor f)⟩
      map_add' := fun f g ↦ by
        apply TauCeti.hardyBasis.repr.injective; ext n; simp [map_add]; rfl
      map_smul' := fun c f ↦ by
        apply TauCeti.hardyBasis.repr.injective; ext n; simp [map_smul] }
    1 fun f ↦ by
      rw [one_mul]
      have hsum := summable_norm_sq_bmoa_taylor f
      have hnorm : ‖TauCeti.hardyBasis.repr.symm ⟨fun n ↦ DiskBMOASpace.taylorCoeffCLM n f,
          memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)⟩‖ =
          hardyTwoNorm f := by
        rw [← TauCeti.hardyBasis.repr.norm_map, LinearIsometryEquiv.apply_symm_apply,
          lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
          hardyTwoNorm_eq_sqrt_tsum_taylor f.differentiableOn
            (by simpa only [DiskBMOASpace.taylorCoeffCLM_apply] using hsum)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, DiskBMOASpace.taylorCoeffCLM_apply]
      exact hnorm.le.trans f.hardyTwoNorm_le_norm

/-- The $n$-th Fourier coefficient of `f.toHardySpace` equals `DiskBMOASpace.taylorCoeffCLM n f`. -/
theorem DiskBMOASpace.fourierCoeff_toHardySpace (f : DiskBMOASpace) (n : ℕ) :
    fourierCoeff ((f.toHardySpace : TauCeti.HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) =
      DiskBMOASpace.taylorCoeffCLM n f := by
  rw [← TauCeti.hardyBasis_repr]
  exact congrFun (congrArg Subtype.val (TauCeti.hardyBasis.repr.apply_symm_apply
    ⟨fun k ↦ DiskBMOASpace.taylorCoeffCLM k f,
      memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        summable_norm_sq_bmoa_taylor f)⟩)) n

/-- `(f.toHardySpace).diskFunction` coincides with `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem DiskBMOASpace.toHardySpace_diskFunction (f : DiskBMOASpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (f.toHardySpace).diskFunction z = f z := by
  rw [TauCeti.HardySpace.diskFunction_def]; simp_rw [f.fourierCoeff_toHardySpace]
  exact (f.hasSum_taylorCoeffCLM_mul_pow hz).tsum_eq

/-- The $H^2(\mathbb{T})$ norm of `f.toHardySpace` equals `hardyTwoNorm f`. -/
theorem DiskBMOASpace.norm_toHardySpace_eq_hardyTwoNorm (f : DiskBMOASpace) :
    ‖f.toHardySpace‖ = hardyTwoNorm f := by
  rw [← hardyTwoNorm_diskFunction_eq_norm f.toHardySpace]
  exact hardyTwoNorm_congr_ball fun z hz ↦ f.toHardySpace_diskFunction hz

/-- Contractive norm bound `‖f.toHardySpace‖ ≤ ‖f‖` for `BMOA(𝔻) ↪ H²(𝕋)`. -/
theorem DiskBMOASpace.norm_toHardySpace_le (f : DiskBMOASpace) : ‖f.toHardySpace‖ ≤ ‖f‖ :=
  f.norm_toHardySpace_eq_hardyTwoNorm.le.trans f.hardyTwoNorm_le_norm

/-- Exact Taylor-coefficient formula for `Complex.szegoProjBMOA`. -/
theorem DiskBMOASpace.taylorCoeffCLM_szegoProjBMOA {ψ : AddCircle (1 : ℝ) → ℂ}
    (hψ : MemLp ψ ∞ AddCircle.haarAddCircle) (n : ℕ) :
    DiskBMOASpace.taylorCoeffCLM n (szegoProjBMOA ψ hψ) =
      ∫ θ : AddCircle (1 : ℝ), ψ θ * (star (fourier (1 : ℤ) θ)) ^ n ∂AddCircle.haarAddCircle := by
  have hψ2 : MemLp ψ 2 AddCircle.haarAddCircle := hψ.mono_exponent le_top
  let x : TauCeti.HardySpace := TauCeti.hardySubmodule.orthogonalProjectionOnto (hψ2.toLp ψ)
  have heq_disk : (szegoProjBMOA ψ hψ).toHardySpace.diskFunction =ᶠ[𝓝 (0 : ℂ)] x.diskFunction := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    rw [(szegoProjBMOA ψ hψ).toHardySpace_diskFunction hz, szegoProjBMOA_apply_of_mem ψ hψ hz,
      szegoProj_eq_diskFunction_orthogonalProjection hψ2 hz]
  have hfps :=
    (szegoProjBMOA ψ hψ).toHardySpace.hasFPowerSeriesOnBall_diskFunction.hasFPowerSeriesAt
  have hseries := hfps.eq_formalMultilinearSeries
    (x.hasFPowerSeriesOnBall_diskFunction.hasFPowerSeriesAt.congr heq_disk.symm)
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ (1 : ℂ))) hseries
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one] at hcoeff
  rw [← (szegoProjBMOA ψ hψ).fourierCoeff_toHardySpace n, hcoeff, ← TauCeti.hardyBasis_repr,
    TauCeti.hardyBasis_repr_orthogonalProjectionOnto, fourierCoeff]
  refine integral_congr_ae (hψ2.coeFn_toLp.mono fun θ hθ ↦ ?_)
  dsimp only
  rw [hθ, smul_eq_mul, fourier_apply, fourier_apply, one_zsmul, neg_zsmul, natCast_zsmul,
    AddCircle.toCircle_neg, AddCircle.toCircle_nsmul, Circle.coe_inv_eq_conj, Circle.coe_pow,
    map_pow, mul_comm]; rfl

end Setup

/-! ### 2. Continuous Sesquilinear Fefferman Pairing and Limit Characterizations -/

section Pairing

private def radialTaylorPairing (f : DiskBMOASpace) (r : ℝ) (g : DiskHardySpace 1) : ℂ :=
  ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
    DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n

private lemma summable_radialTaylorPairing (f : DiskBMOASpace) (g : DiskHardySpace 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ star (DiskBMOASpace.taylorCoeffCLM n f) *
      DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n) := by
  refine Summable.of_norm_bounded
    ((DiskHardySpace.summable_norm_taylorCoeff_mul_pow g hr0 hr1).mul_left ‖f‖) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
    mul_assoc]
  exact mul_le_mul_of_nonneg_right (f.norm_taylorCoeffCLM_le n)
    (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))

private lemma one_le_feffermanBMOAConst : (1 : ℝ) ≤ feffermanBMOAConst := by
  rw [feffermanBMOAConst_def]
  have := bmoaCarlesonConst_pos
  have hnn : 0 ≤ 4 / π * Real.sqrt (4 * π * bmoaCarlesonConst) := by positivity
  linarith

private lemma norm_radialTaylorPairing_le (f : DiskBMOASpace) (g : DiskHardySpace 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖radialTaylorPairing f r g‖ ≤ feffermanBMOAConst * ‖f‖ * ‖g‖ := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · have hterm : (fun n : ℕ ↦ star (DiskBMOASpace.taylorCoeffCLM n f) *
        DiskHardySpace.taylorCoeffCLM 1 n g * ((0 : ℝ) : ℂ) ^ n) =
        fun n ↦ if n = 0 then star (f 0) * g 0 else 0 := by
      ext (_ | k)
      · simp [DiskBMOASpace.taylorCoeffCLM_apply, DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv]
      · simp
    rw [radialTaylorPairing, hterm, tsum_ite_eq 0, norm_mul, norm_star]
    have hg0 : ‖g 0‖ ≤ ‖g‖ := by
      simpa using DiskHardySpace.norm_apply_le g (mem_ball_self zero_lt_one)
    calc ‖f 0‖ * ‖g 0‖ ≤ 1 * ‖f‖ * ‖g‖ := by
          rw [one_mul]; exact mul_le_mul f.norm_zero_apply_le hg0 (norm_nonneg _) (norm_nonneg _)
      _ ≤ feffermanBMOAConst * ‖f‖ * ‖g‖ := by gcongr; exact one_le_feffermanBMOAConst
  · have h1 := norm_tsum_star_taylorCoeff_mul_pow_le f g.differentiableOn hr_pos hr1
    have heq : radialTaylorPairing f r g = ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
        (iteratedDeriv n g 0 / (n.factorial : ℂ)) * (r : ℂ) ^ n :=
      tsum_congr fun n ↦ by rw [taylorCoeffCLM_one_eq_div]
    rw [heq]; refine h1.trans ?_; rw [← radialMean_one_eq_integral_fourier g r]
    have hmean : DiskHardySpace.radialMean 1 g r ≤ ‖g‖ := by
      simpa using DiskHardySpace.radialMean_le_norm_rpow g ⟨hr_pos.le, hr1⟩
    exact mul_le_mul_of_nonneg_left hmean (mul_nonneg feffermanBMOAConst_pos.le (norm_nonneg f))

private lemma radialTaylorPairing_add_right (f : DiskBMOASpace) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (g₁ g₂ : DiskHardySpace 1) :
    radialTaylorPairing f r (g₁ + g₂) =
      radialTaylorPairing f r g₁ + radialTaylorPairing f r g₂ := by
  unfold radialTaylorPairing
  rw [← (summable_radialTaylorPairing f g₁ hr0 hr1).tsum_add
    (summable_radialTaylorPairing f g₂ hr0 hr1)]
  exact tsum_congr fun n ↦ by rw [map_add]; ring

private lemma radialTaylorPairing_sub_right (f : DiskBMOASpace) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (g₁ g₂ : DiskHardySpace 1) :
    radialTaylorPairing f r (g₁ - g₂) =
      radialTaylorPairing f r g₁ - radialTaylorPairing f r g₂ := by
  unfold radialTaylorPairing
  rw [← (summable_radialTaylorPairing f g₁ hr0 hr1).tsum_sub
    (summable_radialTaylorPairing f g₂ hr0 hr1)]
  exact tsum_congr fun n ↦ by rw [map_sub]; ring

private lemma radialTaylorPairing_smul_right (f : DiskBMOASpace) (r : ℝ)
    (c : ℂ) (g : DiskHardySpace 1) :
    radialTaylorPairing f r (c • g) = c * radialTaylorPairing f r g := by
  unfold radialTaylorPairing; rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [map_smul, smul_eq_mul]; ring

private lemma radialTaylorPairing_add_left (f₁ f₂ : DiskBMOASpace) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (g : DiskHardySpace 1) :
    radialTaylorPairing (f₁ + f₂) r g =
      radialTaylorPairing f₁ r g + radialTaylorPairing f₂ r g := by
  unfold radialTaylorPairing
  rw [← (summable_radialTaylorPairing f₁ g hr0 hr1).tsum_add
    (summable_radialTaylorPairing f₂ g hr0 hr1)]
  exact tsum_congr fun n ↦ by rw [map_add, star_add]; ring

private lemma radialTaylorPairing_smul_left (c : ℂ) (f : DiskBMOASpace) (r : ℝ)
    (g : DiskHardySpace 1) :
    radialTaylorPairing (c • f) r g = star c * radialTaylorPairing f r g := by
  unfold radialTaylorPairing; rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [map_smul, smul_eq_mul, star_mul']; ring

private lemma radialTaylorPairing_monomial (f : DiskBMOASpace) (r : ℝ) (k : ℕ) :
    radialTaylorPairing f r (DiskHardySpace.monomial 1 k) =
      star (DiskBMOASpace.taylorCoeffCLM k f) * (r : ℂ) ^ k := by
  unfold radialTaylorPairing
  have hterm : (fun n : ℕ ↦ star (DiskBMOASpace.taylorCoeffCLM n f) *
      DiskHardySpace.taylorCoeffCLM 1 n (DiskHardySpace.monomial 1 k) * (r : ℂ) ^ n) =
      fun n ↦ if n = k then star (DiskBMOASpace.taylorCoeffCLM n f) * (r : ℂ) ^ n else 0 := by
    ext n; rw [DiskHardySpace.taylorCoeffCLM_monomial]; split_ifs <;> simp
  rw [hterm, tsum_ite_eq k]

private lemma exists_tendsto_radialTaylorPairing_of_mem_span (f : DiskBMOASpace)
    {p : DiskHardySpace 1}
    (hp : p ∈ Submodule.span ℂ (Set.range (DiskHardySpace.monomial 1))) :
    ∃ L : ℂ, Tendsto (fun r : ℝ ↦ radialTaylorPairing f r p) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  refine Submodule.span_induction
    (p := fun q _ ↦ ∃ L : ℂ, Tendsto (fun r : ℝ ↦ radialTaylorPairing f r q)
      (𝓝[<] (1 : ℝ)) (𝓝 L)) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨k, rfl⟩
    refine ⟨star (DiskBMOASpace.taylorCoeffCLM k f), ?_⟩; simp_rw [radialTaylorPairing_monomial]
    simpa using ((by fun_prop : Continuous fun r : ℝ ↦
      star (DiskBMOASpace.taylorCoeffCLM k f) * (r : ℂ) ^ k).tendsto 1).mono_left nhdsWithin_le_nhds
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r _; simp [radialTaylorPairing]
  · rintro q₁ q₂ _ _ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩; refine ⟨L₁ + L₂, (hL₁.add hL₂).congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact (radialTaylorPairing_add_right f hr.1 hr.2 q₁ q₂).symm
  · rintro c q _ ⟨L, hL⟩; refine ⟨c * L, (hL.const_mul c).congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r _
    exact (radialTaylorPairing_smul_right f r c q).symm

/-- Existence of the radial Taylor-series limit
$\lim_{r \to 1^-} \sum_{n=0}^\infty \overline{a_n(f)}\, a_n(g)\, r^n$. -/
theorem exists_tendsto_tsum_taylorCoeff_pow (f : DiskBMOASpace) (g : DiskHardySpace 1) :
    ∃ L : ℂ, Tendsto (fun r : ℝ ↦ ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
        DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  change ∃ L : ℂ, Tendsto (fun r : ℝ ↦ radialTaylorPairing f r g) (𝓝[<] (1 : ℝ)) (𝓝 L)
  refine cauchy_map_iff_exists_tendsto.mp ?_
  rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  set M : ℝ := feffermanBMOAConst * ‖f‖ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (mul_nonneg feffermanBMOAConst_pos.le (norm_nonneg f)) one_pos
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp
    (DiskHardySpace.dense_span_monomial 1 g) (ε / (3 * M)) (by positivity)
  rw [dist_eq_norm] at hp_dist
  obtain ⟨Lp, hLp⟩ := exists_tendsto_radialTaylorPairing_of_mem_span f hp_mem
  have hp_cauchy := Metric.tendsto_nhds.mp (tendsto_uniformity_iff_dist_tendsto_zero.mp
    (cauchy_map_iff'.mp hLp.cauchy_map)) (ε / 3) (by linarith)
  filter_upwards [hp_cauchy, Filter.prod_mem_prod (Ico_mem_nhdsLT zero_lt_one)
    (Ico_mem_nhdsLT zero_lt_one)] with ⟨r₁, r₂⟩ hp_d ⟨hr₁, hr₂⟩
  change dist (dist (radialTaylorPairing f r₁ p) (radialTaylorPairing f r₂ p)) 0 < ε / 3 at hp_d
  change dist (dist (radialTaylorPairing f r₁ g) (radialTaylorPairing f r₂ g)) 0 < ε
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_eq_norm] at hp_d ⊢
  have hsplit : radialTaylorPairing f r₁ g - radialTaylorPairing f r₂ g =
      radialTaylorPairing f r₁ (g - p) + (radialTaylorPairing f r₁ p - radialTaylorPairing f r₂ p) -
        radialTaylorPairing f r₂ (g - p) := by
    rw [radialTaylorPairing_sub_right f hr₁.1 hr₁.2, radialTaylorPairing_sub_right f hr₂.1 hr₂.2]
    ring
  have hbd1 : ‖radialTaylorPairing f r₁ (g - p)‖ ≤ M * ‖g - p‖ :=
    (norm_radialTaylorPairing_le f (g - p) hr₁.1 hr₁.2).trans
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
  have hbd2 : ‖radialTaylorPairing f r₂ (g - p)‖ ≤ M * ‖g - p‖ :=
    (norm_radialTaylorPairing_le f (g - p) hr₂.1 hr₂.2).trans
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
  have hMmul : M * ‖g - p‖ < ε / 3 :=
    (mul_lt_mul_of_pos_left hp_dist hM_pos).trans_eq (by field_simp [hM_pos.ne'])
  rw [hsplit]
  have htri1 := norm_sub_le (radialTaylorPairing f r₁ (g - p) +
    (radialTaylorPairing f r₁ p - radialTaylorPairing f r₂ p)) (radialTaylorPairing f r₂ (g - p))
  have htri2 := norm_add_le (radialTaylorPairing f r₁ (g - p))
    (radialTaylorPairing f r₁ p - radialTaylorPairing f r₂ p)
  linarith

/-- The continuous sesquilinear Fefferman $H^1$–$\mathrm{BMOA}$ duality pairing
$\langle f, g \rangle = \lim_{r \to 1^-} \sum_{n=0}^\infty \overline{a_n(f)}\, a_n(g)\, r^n$,
antilinear in `f` and complex-linear in `g`. -/
def feffermanPairing : DiskBMOASpace →SL[starRingEnd ℂ] StrongDual ℂ (DiskHardySpace 1) :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ (exists_tendsto_tsum_taylorCoeff_pow f g).choose
          map_add' := fun g₁ g₂ ↦
            tendsto_nhds_unique (exists_tendsto_tsum_taylorCoeff_pow f (g₁ + g₂)).choose_spec <|
              ((exists_tendsto_tsum_taylorCoeff_pow f g₁).choose_spec.add
                (exists_tendsto_tsum_taylorCoeff_pow f g₂).choose_spec).congr' <| by
                filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
                exact (radialTaylorPairing_add_right f hr.1 hr.2 g₁ g₂).symm
          map_smul' := fun c g ↦
            tendsto_nhds_unique (exists_tendsto_tsum_taylorCoeff_pow f (c • g)).choose_spec <|
              ((exists_tendsto_tsum_taylorCoeff_pow f g).choose_spec.const_mul c).congr' <| by
                filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r _
                exact (radialTaylorPairing_smul_right f r c g).symm }
      map_add' := fun f₁ f₂ ↦ by
        ext g
        exact tendsto_nhds_unique (exists_tendsto_tsum_taylorCoeff_pow (f₁ + f₂) g).choose_spec <|
          ((exists_tendsto_tsum_taylorCoeff_pow f₁ g).choose_spec.add
            (exists_tendsto_tsum_taylorCoeff_pow f₂ g).choose_spec).congr' <| by
            filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
            exact (radialTaylorPairing_add_left f₁ f₂ hr.1 hr.2 g).symm
      map_smul' := fun c f ↦ by
        ext g
        exact tendsto_nhds_unique (exists_tendsto_tsum_taylorCoeff_pow (c • f) g).choose_spec <|
          ((exists_tendsto_tsum_taylorCoeff_pow f g).choose_spec.const_mul (star c)).congr' <| by
            filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r _
            exact (radialTaylorPairing_smul_left c f r g).symm }
    feffermanBMOAConst fun f g ↦ by
      refine le_of_tendsto (exists_tendsto_tsum_taylorCoeff_pow f g).choose_spec.norm ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      exact norm_radialTaylorPairing_le f g hr.1 hr.2

/-- Radial Taylor-series limit characterization of `Complex.feffermanPairing`. -/
theorem tendsto_tsum_taylorCoeff_pow_feffermanPairing (f : DiskBMOASpace) (g : DiskHardySpace 1) :
    Tendsto (fun r : ℝ ↦ ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
        DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (feffermanPairing f g)) :=
  (exists_tendsto_tsum_taylorCoeff_pow f g).choose_spec

/-- Quantitative joint norm bound `‖feffermanPairing f g‖ ≤ feffermanBMOAConst * ‖f‖ * ‖g‖`. -/
theorem norm_feffermanPairing_le (f : DiskBMOASpace) (g : DiskHardySpace 1) :
    ‖feffermanPairing f g‖ ≤ feffermanBMOAConst * ‖f‖ * ‖g‖ := by
  refine le_of_tendsto (tendsto_tsum_taylorCoeff_pow_feffermanPairing f g).norm ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  exact norm_radialTaylorPairing_le f g hr.1 hr.2

/-- Operator norm bound `‖feffermanPairing f‖ ≤ feffermanBMOAConst * ‖f‖`. -/
theorem norm_feffermanPairing_apply_le (f : DiskBMOASpace) :
    ‖feffermanPairing f‖ ≤ feffermanBMOAConst * ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg feffermanBMOAConst_pos.le (norm_nonneg f))
    fun g ↦ norm_feffermanPairing_le f g

/-- Exact monomial pairing formula:
`feffermanPairing f (DiskHardySpace.monomial 1 n) = star (DiskBMOASpace.taylorCoeffCLM n f)`. -/
@[simp]
theorem feffermanPairing_monomial (f : DiskBMOASpace) (n : ℕ) :
    feffermanPairing f (DiskHardySpace.monomial 1 n) = star (DiskBMOASpace.taylorCoeffCLM n f) := by
  refine tendsto_nhds_unique
    (tendsto_tsum_taylorCoeff_pow_feffermanPairing f (DiskHardySpace.monomial 1 n)) ?_
  rw [show (fun r : ℝ ↦ ∑' k : ℕ, star (DiskBMOASpace.taylorCoeffCLM k f) *
      DiskHardySpace.taylorCoeffCLM 1 k (DiskHardySpace.monomial 1 n) * (r : ℂ) ^ k) =
      fun r : ℝ ↦ star (DiskBMOASpace.taylorCoeffCLM n f) * (r : ℂ) ^ n from
    funext fun r ↦ radialTaylorPairing_monomial f r n]
  simpa using ((by fun_prop : Continuous fun r : ℝ ↦
    star (DiskBMOASpace.taylorCoeffCLM n f) * (r : ℂ) ^ n).tendsto 1).mono_left nhdsWithin_le_nhds

/-- Exact finite-polynomial pairing formula for `Complex.feffermanPairing`. -/
theorem feffermanPairing_sum_smul_monomial (f : DiskBMOASpace) (s : Finset ℕ) (c : ℕ → ℂ) :
    feffermanPairing f (∑ n ∈ s, c n • DiskHardySpace.monomial 1 n) =
      ∑ n ∈ s, c n * star (DiskBMOASpace.taylorCoeffCLM n f) := by
  simp [map_sum, map_smul, feffermanPairing_monomial]

/-- Exact Taylor-series formula for pairing against `DiskHardySpace.radDil 1 r` (`0 ≤ r < 1`). -/
theorem feffermanPairing_radDil (f : DiskBMOASpace) (g : DiskHardySpace 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    feffermanPairing f (DiskHardySpace.radDil 1 r hr0 hr1 g) =
      ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
        DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n := by
  refine tendsto_nhds_unique
    (tendsto_tsum_taylorCoeff_pow_feffermanPairing f (DiskHardySpace.radDil 1 r hr0 hr1 g)) ?_
  refine tendsto_tsum_of_dominated_convergence
    ((DiskHardySpace.summable_norm_taylorCoeff_mul_pow g hr0 hr1).mul_left ‖f‖) (fun n ↦ ?_) ?_
  · simp_rw [DiskHardySpace.taylorCoeffCLM_radDil]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((by fun_prop : Continuous fun s : ℝ ↦
        star (DiskBMOASpace.taylorCoeffCLM n f) *
          ((r : ℂ) ^ n * DiskHardySpace.taylorCoeffCLM 1 n g) * (s : ℂ) ^ n).tendsto 1).mono_left
            nhdsWithin_le_nhds
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs n
    rw [DiskHardySpace.taylorCoeffCLM_radDil, norm_mul, norm_mul, norm_mul, norm_star,
      norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0,
      Real.norm_of_nonneg hs.1]
    have hsp : s ^ n ≤ 1 := pow_le_one₀ hs.1 hs.2.le
    have h1 : ‖DiskBMOASpace.taylorCoeffCLM n f‖ *
        (r ^ n * ‖DiskHardySpace.taylorCoeffCLM 1 n g‖) * s ^ n ≤
        ‖f‖ * (r ^ n * ‖DiskHardySpace.taylorCoeffCLM 1 n g‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (f.norm_taylorCoeffCLM_le n) (by positivity))
        hsp (pow_nonneg hs.1 n) (by positivity)
    linarith

/-- Exact boundary-circle integral identity for radial dilations (`0 ≤ r < 1`). -/
theorem integral_boundary_star_mul_eq_feffermanPairing_radDil (f : DiskBMOASpace)
    (g : DiskHardySpace 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ θ : AddCircle (1 : ℝ),
        star ((f.toHardySpace : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ) *
          g ((r : ℂ) * fourier (1 : ℤ) θ) ∂AddCircle.haarAddCircle) =
      feffermanPairing f (DiskHardySpace.radDil 1 r hr0 hr1 g) := by
  rw [feffermanPairing_radDil f g hr0 hr1]
  set fb : AddCircle (1 : ℝ) → ℂ :=
    ((f.toHardySpace : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ)
  have hfb_int : Integrable fb AddCircle.haarAddCircle :=
    (Lp.memLp (f.toHardySpace : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))).integrable one_le_two
  have hterm_int : ∀ n : ℕ, Integrable (fun θ : AddCircle (1 : ℝ) ↦
      star (fb θ) * (DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n * fourier (1 : ℤ) θ ^ n))
      AddCircle.haarAddCircle := fun n ↦ by
    refine (hfb_int.norm.mul_const (‖DiskHardySpace.taylorCoeffCLM 1 n g‖ * r ^ n)).mono'
      ((continuous_star.comp_aestronglyMeasurable hfb_int.aestronglyMeasurable).mul
        (continuous_const.mul ((fourier (1 : ℤ)).continuous.pow n)).aestronglyMeasurable)
      (Eventually.of_forall fun θ ↦ ?_)
    rw [norm_mul, norm_star, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0, fourier_apply, one_zsmul, Circle.norm_coe, one_pow, mul_one]
  have hterm_sum : Summable (fun n : ℕ ↦ ∫ θ : AddCircle (1 : ℝ),
      ‖star (fb θ) * (DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n * fourier (1 : ℤ) θ ^ n)‖
        ∂AddCircle.haarAddCircle) := by
    have heq : ∀ n : ℕ, (∫ θ : AddCircle (1 : ℝ),
        ‖star (fb θ) * (DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n * fourier (1 : ℤ) θ ^ n)‖
          ∂AddCircle.haarAddCircle) =
        (∫ θ : AddCircle (1 : ℝ), ‖fb θ‖ ∂AddCircle.haarAddCircle) *
          (‖DiskHardySpace.taylorCoeffCLM 1 n g‖ * r ^ n) := fun n ↦ by
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [norm_mul, norm_star, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0, fourier_apply, one_zsmul, Circle.norm_coe, one_pow, mul_one]
    simp_rw [heq]
    exact (DiskHardySpace.summable_norm_taylorCoeff_mul_pow g hr0 hr1).mul_left _
  have hcoeff : ∀ n : ℕ, ∫ θ : AddCircle (1 : ℝ),
      star (fb θ) * fourier (1 : ℤ) θ ^ n ∂AddCircle.haarAddCircle =
      star (DiskBMOASpace.taylorCoeffCLM n f) := fun n ↦ by
    rw [← f.fourierCoeff_toHardySpace n, fourierCoeff, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [fb]
    rw [smul_eq_mul, map_mul, fourier_apply, fourier_apply, one_zsmul, neg_zsmul, natCast_zsmul,
      AddCircle.toCircle_neg, AddCircle.toCircle_nsmul, Circle.coe_inv_eq_conj, Circle.coe_pow,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  calc ∫ θ : AddCircle (1 : ℝ), star (fb θ) * g ((r : ℂ) * fourier (1 : ℤ) θ)
        ∂AddCircle.haarAddCircle
      = ∫ θ : AddCircle (1 : ℝ), ∑' n : ℕ, star (fb θ) *
          (DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n * fourier (1 : ℤ) θ ^ n)
          ∂AddCircle.haarAddCircle :=
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only
          have hmem : (r : ℂ) * fourier (1 : ℤ) θ ∈ ball (0 : ℂ) 1 :=
            mul_fourier_mem_ball ⟨hr0, hr1⟩ θ
          rw [← ((DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow g hmem).mul_left
            (star (fb θ))).tsum_eq]
          exact tsum_congr fun n ↦ by rw [mul_pow]; ring)
    _ = ∑' n : ℕ, ∫ θ : AddCircle (1 : ℝ), star (fb θ) *
          (DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n * fourier (1 : ℤ) θ ^ n)
          ∂AddCircle.haarAddCircle :=
        (hasSum_integral_of_summable_integral_norm hterm_int hterm_sum).tsum_eq.symm
    _ = ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
          DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n := by
        refine tsum_congr fun n ↦ ?_
        rw [show (fun θ : AddCircle (1 : ℝ) ↦ star (fb θ) *
              (DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n * fourier (1 : ℤ) θ ^ n)) =
            fun θ ↦ (DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n) *
              (star (fb θ) * fourier (1 : ℤ) θ ^ n) by ext θ; ring,
          integral_const_mul, hcoeff n]
        ring

/-- Boundary-circle integral limit characterization of `Complex.feffermanPairing`:
$\langle f, g \rangle = \lim_{r \to 1^-} \int_{\mathbb{T}} \overline{f^*(e(\theta))}\,
g(r e(\theta))\, \mathrm{d}\theta$. -/
theorem tendsto_integral_boundary_star_mul_feffermanPairing
    (f : DiskBMOASpace) (g : DiskHardySpace 1) :
    Tendsto (fun r : ℝ ↦ ∫ θ : AddCircle (1 : ℝ),
        star ((f.toHardySpace : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ) *
          g ((r : ℂ) * fourier (1 : ℤ) θ) ∂AddCircle.haarAddCircle)
      (𝓝[<] (1 : ℝ)) (𝓝 (feffermanPairing f g)) := by
  refine (tendsto_tsum_taylorCoeff_pow_feffermanPairing f g).congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  rw [integral_boundary_star_mul_eq_feffermanPairing_radDil f g hr.1 hr.2,
    feffermanPairing_radDil f g hr.1 hr.2]

/-- Exact symmetric radial circle integral formula:
$\int_{\mathbb{T}} \overline{f(r e(\theta))}\, g(r e(\theta))\, \mathrm{d}\theta =
\sum_{n=0}^\infty \overline{a_n(f)}\, a_n(g)\, r^{2n}$ for `0 ≤ r < 1`. -/
theorem integral_radial_star_mul_eq_tsum (f : DiskBMOASpace) (g : DiskHardySpace 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ θ : AddCircle (1 : ℝ),
        star (f ((r : ℂ) * fourier (1 : ℤ) θ)) * g ((r : ℂ) * fourier (1 : ℤ) θ)
          ∂AddCircle.haarAddCircle) =
      ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
        DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ (2 * n) := by
  have hg_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * fourier (1 : ℤ) θ)) :=
    g.continuousOn.comp_continuous (continuous_const.mul (fourier (1 : ℤ)).continuous)
      (mul_fourier_mem_ball ⟨hr0, hr1⟩)
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  have hterm_int : ∀ n : ℕ, Integrable (fun θ : AddCircle (1 : ℝ) ↦
      (star (DiskBMOASpace.taylorCoeffCLM n f) * (r : ℂ) ^ n * (star (fourier (1 : ℤ) θ)) ^ n) *
        g ((r : ℂ) * fourier (1 : ℤ) θ)) AddCircle.haarAddCircle := fun n ↦
    ((continuous_const.mul ((continuous_star.comp (fourier (1 : ℤ)).continuous).pow n)).mul
      hg_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_sum : Summable (fun n : ℕ ↦ ‖DiskBMOASpace.taylorCoeffCLM n f‖ * r ^ n) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖f‖) fun n ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))]
      exact mul_le_mul_of_nonneg_right (f.norm_taylorCoeffCLM_le n) (pow_nonneg hr0 n)
  have hterm_sum : Summable (fun n : ℕ ↦ ∫ θ : AddCircle (1 : ℝ),
      ‖(star (DiskBMOASpace.taylorCoeffCLM n f) * (r : ℂ) ^ n * (star (fourier (1 : ℤ) θ)) ^ n) *
        g ((r : ℂ) * fourier (1 : ℤ) θ)‖ ∂AddCircle.haarAddCircle) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hf_sum.mul_left (max Mg 0))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const (max Mg 0 * (‖DiskBMOASpace.taylorCoeffCLM n f‖ * r ^ n)))
      (Eventually.of_forall fun θ ↦ ?_)).trans_eq (by simp)
    dsimp only
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_pow, norm_pow, norm_star,
      Complex.norm_real, Real.norm_of_nonneg hr0,
      show ‖(fourier (1 : ℤ) θ : ℂ)‖ = 1 by rw [fourier_apply, one_zsmul, Circle.norm_coe],
      one_pow, mul_one, mul_comm (max Mg 0)]
    exact mul_le_mul_of_nonneg_left
      ((hMg θ (mem_univ θ)).trans (le_max_left Mg 0)) (by positivity)
  have hgk : ∀ n : ℕ, ∫ θ : AddCircle (1 : ℝ),
      (star (fourier (1 : ℤ) θ)) ^ n * g ((r : ℂ) * fourier (1 : ℤ) θ) ∂AddCircle.haarAddCircle =
      DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n := fun n ↦ by
    have h1 := integral_boundary_star_mul_eq_feffermanPairing_radDil
      (DiskBMOASpace.monomial n) g hr0 hr1
    rw [feffermanPairing_radDil (DiskBMOASpace.monomial n) g hr0 hr1] at h1
    have hts : (∑' k : ℕ, star (DiskBMOASpace.taylorCoeffCLM k (DiskBMOASpace.monomial n)) *
        DiskHardySpace.taylorCoeffCLM 1 k g * (r : ℂ) ^ k) =
        DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ n := by
      have heq : (fun k : ℕ ↦ star (DiskBMOASpace.taylorCoeffCLM k (DiskBMOASpace.monomial n)) *
          DiskHardySpace.taylorCoeffCLM 1 k g * (r : ℂ) ^ k) =
          fun k ↦ if k = n then DiskHardySpace.taylorCoeffCLM 1 k g * (r : ℂ) ^ k else 0 := by
        ext k; rw [DiskBMOASpace.taylorCoeffCLM_monomial]; split_ifs <;> simp
      rw [heq, tsum_ite_eq n]
    rw [hts] at h1
    have hmon_hb : (DiskBMOASpace.monomial n).toHardySpace = TauCeti.hardyBasis n := by
      apply TauCeti.hardyBasis.repr.injective
      rw [HilbertBasis.repr_self]; ext k
      rw [TauCeti.hardyBasis_repr, (DiskBMOASpace.monomial n).fourierCoeff_toHardySpace,
        DiskBMOASpace.taylorCoeffCLM_monomial, lp.single_apply, Pi.single_apply]
    rw [hmon_hb] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    have hae : (((TauCeti.hardyBasis n : TauCeti.HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
        AddCircle.haarAddCircle] (fourier (T := 1) (n : ℤ) : C(AddCircle (1 : ℝ), ℂ)) := by
      rw [TauCeti.coe_hardyBasis, coe_fourierBasis]
      exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
        (fourier (T := 1) (n : ℤ))
    filter_upwards [hae] with θ hθ
    rw [hθ]
    have hpow : (fourier (1 : ℤ) θ : ℂ) ^ n = (fourier (T := 1) (n : ℤ) θ : ℂ) := by
      rw [fourier_apply, fourier_apply, one_zsmul, natCast_zsmul, AddCircle.toCircle_nsmul,
        Circle.coe_pow]
    rw [← hpow, star_pow]
  calc ∫ θ : AddCircle (1 : ℝ),
        star (f ((r : ℂ) * fourier (1 : ℤ) θ)) * g ((r : ℂ) * fourier (1 : ℤ) θ)
          ∂AddCircle.haarAddCircle
      = ∫ θ : AddCircle (1 : ℝ), ∑' n : ℕ,
          (star (DiskBMOASpace.taylorCoeffCLM n f) * (r : ℂ) ^ n * (star (fourier (1 : ℤ) θ)) ^ n) *
            g ((r : ℂ) * fourier (1 : ℤ) θ) ∂AddCircle.haarAddCircle :=
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only
          have hmem : (r : ℂ) * fourier (1 : ℤ) θ ∈ ball (0 : ℂ) 1 :=
            mul_fourier_mem_ball ⟨hr0, hr1⟩ θ
          have hs := (((f.hasSum_taylorCoeffCLM_mul_pow hmem).map (starRingEnd ℂ)
            continuous_star).mul_right (g ((r : ℂ) * fourier (1 : ℤ) θ))).tsum_eq
          rw [← Complex.star_def] at hs
          rw [← hs]
          exact tsum_congr fun n ↦ by
            change (star (DiskBMOASpace.taylorCoeffCLM n f * ((r : ℂ) * fourier (1 : ℤ) θ) ^ n)) *
                g ((r : ℂ) * fourier (1 : ℤ) θ) = _
            rw [mul_pow, star_mul', star_mul', star_pow, star_pow,
              show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r]
            ring)
    _ = ∑' n : ℕ, ∫ θ : AddCircle (1 : ℝ),
          (star (DiskBMOASpace.taylorCoeffCLM n f) * (r : ℂ) ^ n * (star (fourier (1 : ℤ) θ)) ^ n) *
            g ((r : ℂ) * fourier (1 : ℤ) θ) ∂AddCircle.haarAddCircle :=
        (hasSum_integral_of_summable_integral_norm hterm_int hterm_sum).tsum_eq.symm
    _ = ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
          DiskHardySpace.taylorCoeffCLM 1 n g * (r : ℂ) ^ (2 * n) := by
        refine tsum_congr fun n ↦ ?_
        rw [show (fun θ : AddCircle (1 : ℝ) ↦
              (star (DiskBMOASpace.taylorCoeffCLM n f) * (r : ℂ) ^ n *
                (star (fourier (1 : ℤ) θ)) ^ n) * g ((r : ℂ) * fourier (1 : ℤ) θ)) =
            fun θ ↦ (star (DiskBMOASpace.taylorCoeffCLM n f) * (r : ℂ) ^ n) *
              ((star (fourier (1 : ℤ) θ)) ^ n * g ((r : ℂ) * fourier (1 : ℤ) θ)) by ext θ; ring,
          integral_const_mul, hgk n, two_mul, pow_add]
        ring

/-- Symmetric radial circle integral limit characterization of `Complex.feffermanPairing`:
$\langle f, g \rangle = \lim_{r \to 1^-} \int_{\mathbb{T}} \overline{f(r e(\theta))}\,
g(r e(\theta))\, \mathrm{d}\theta$. -/
theorem tendsto_integral_radial_star_mul_feffermanPairing
    (f : DiskBMOASpace) (g : DiskHardySpace 1) :
    Tendsto (fun r : ℝ ↦ ∫ θ : AddCircle (1 : ℝ),
        star (f ((r : ℂ) * fourier (1 : ℤ) θ)) * g ((r : ℂ) * fourier (1 : ℤ) θ)
          ∂AddCircle.haarAddCircle)
      (𝓝[<] (1 : ℝ)) (𝓝 (feffermanPairing f g)) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      change r ^ 2 < 1
      nlinarith
  refine ((tendsto_tsum_taylorCoeff_pow_feffermanPairing f g).comp hsq).congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  dsimp only [Function.comp_def]
  rw [integral_radial_star_mul_eq_tsum f g hr.1 hr.2]
  exact tsum_congr fun n ↦ by push_cast; rw [← pow_mul]

end Pairing

/-! ### 3. Fefferman Duality Antilinear Isomorphism -/

section DualityIsomorphism

/-- `Complex.feffermanPairing` is injective: if `feffermanPairing f = 0`, then `f = 0`. -/
theorem feffermanPairing_injective : Function.Injective feffermanPairing := fun _ _ h ↦
  DiskBMOASpace.ext_of_taylorCoeffCLM_eq fun n ↦ star_injective <| by
    simpa only [feffermanPairing_monomial] using
      congrArg (fun Λ : StrongDual ℂ (DiskHardySpace 1) ↦ Λ (DiskHardySpace.monomial 1 n)) h

private lemma boundaryLp_memLp_haar (g : DiskHardySpace 1) :
    MemLp ((DiskHardySpace.boundaryLp 1 g :
      Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ)
      1 (AddCircle.haarAddCircle (T := 1)) := by
  let v : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure :=
    DiskHardySpace.boundaryLp 1 g
  have hv : MemLp (v : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal 1)
      PolydiscHardyCore.unitCircleMeasure := Lp.memLp v
  rw [memLp_iff] at hv ⊢
  simpa only [ENNReal.ofReal_one, PolydiscHardyCore.unitCircleMeasure_def, v] using hv

private def boundaryLpOne :
    DiskHardySpace 1 →ₗᵢ[ℂ] Lp ℂ 1 (AddCircle.haarAddCircle (T := 1)) where
  toFun g := (boundaryLp_memLp_haar g).toLp _
  map_add' g₁ g₂ := Lp.ext_iff.mpr <| by
    have hadd : (((DiskHardySpace.boundaryLp 1 (g₁ + g₂) :
        Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ)) =ᵐ[
        AddCircle.haarAddCircle (T := 1)]
        fun θ ↦ (DiskHardySpace.boundaryLp 1 g₁ : AddCircle (1 : ℝ) → ℂ) θ +
          (DiskHardySpace.boundaryLp 1 g₂ : AddCircle (1 : ℝ) → ℂ) θ := by
      rw [← PolydiscHardyCore.unitCircleMeasure_def, map_add]; exact Lp.coeFn_add _ _
    filter_upwards [(boundaryLp_memLp_haar (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((boundaryLp_memLp_haar g₁).toLp _) ((boundaryLp_memLp_haar g₂).toLp _),
      (boundaryLp_memLp_haar g₁).coeFn_toLp, (boundaryLp_memLp_haar g₂).coeFn_toLp,
      hadd] with θ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]
  map_smul' c g := Lp.ext_iff.mpr <| by
    have hsmul : (((DiskHardySpace.boundaryLp 1 (c • g) :
        Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ)) =ᵐ[
        AddCircle.haarAddCircle (T := 1)]
        fun θ ↦ c • (DiskHardySpace.boundaryLp 1 g : AddCircle (1 : ℝ) → ℂ) θ := by
      rw [← PolydiscHardyCore.unitCircleMeasure_def, map_smul]; exact Lp.coeFn_smul _ _
    filter_upwards [(boundaryLp_memLp_haar (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((boundaryLp_memLp_haar g).toLp _),
      (boundaryLp_memLp_haar g).coeFn_toLp, hsmul] with θ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4]
  norm_map' g := by
    let fn : AddCircle (1 : ℝ) → ℂ := (DiskHardySpace.boundaryLp 1 g : AddCircle (1 : ℝ) → ℂ)
    change ‖(boundaryLp_memLp_haar g).toLp fn‖ = ‖g‖
    rw [Lp.norm_toLp, ← (DiskHardySpace.boundaryLp 1).norm_map g, Lp.norm_def]; congr 1
    change eLpNorm fn 1 (AddCircle.haarAddCircle (T := 1)) =
      eLpNorm fn (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure
    rw [ENNReal.ofReal_one, PolydiscHardyCore.unitCircleMeasure_def]

private lemma boundaryLpOne_monomial_ae_eq (n : ℕ) :
    (boundaryLpOne (DiskHardySpace.monomial 1 n) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      AddCircle.haarAddCircle] fun θ ↦ (fourier (1 : ℤ) θ : ℂ) ^ n := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let χ : C(AddCircle (1 : ℝ), ℂ) := fourier (T := 1) (n : ℤ)
  have hχ_eq : ∀ θ : AddCircle (1 : ℝ), χ θ = (fourier (1 : ℤ) θ : ℂ) ^ n := fun θ ↦ by
    change (fourier (T := 1) (n : ℤ) θ : ℂ) = (fourier (1 : ℤ) θ : ℂ) ^ n
    rw [fourier_apply, fourier_apply, one_zsmul, natCast_zsmul, AddCircle.toCircle_nsmul,
      Circle.coe_pow]
  let target : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure :=
    ContinuousMap.toLp (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure ℂ χ
  have hlim_target : Tendsto (fun r : ℝ ↦
      if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        DiskHardySpace.radialSliceLp 1 r hr.1 hr.2 (DiskHardySpace.monomial 1 n) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 target) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun r : ℝ ↦ |r ^ n - 1|) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦ |r ^ n - 1|).tendsto 1).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [dite_eq_left hr, Lp.norm_def]
    have hae : (((DiskHardySpace.radialSliceLp 1 r hr.1 hr.2 (DiskHardySpace.monomial 1 n) -
        target : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure)) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[PolydiscHardyCore.unitCircleMeasure]
        fun θ ↦ ((r : ℂ) ^ n - 1) * (fourier (1 : ℤ) θ : ℂ) ^ n := by
      filter_upwards [Lp.coeFn_sub
          (DiskHardySpace.radialSliceLp 1 r hr.1 hr.2 (DiskHardySpace.monomial 1 n)) target,
        DiskHardySpace.radialSliceLp_ae_eq r hr.1 hr.2 (DiskHardySpace.monomial 1 n),
        ContinuousMap.coeFn_toLp (p := ENNReal.ofReal 1)
          (μ := PolydiscHardyCore.unitCircleMeasure) (𝕜 := ℂ) χ] with θ hsub hrad hchi
      rw [hsub, Pi.sub_apply, hrad, hchi, hχ_eq θ, PolydiscHardyCore.circleChar_def,
        DiskHardySpace.monomial_apply_of_mem n (mul_fourier_mem_ball hr θ), mul_pow, sub_mul,
        one_mul]
    rw [eLpNorm_congr_ae hae]
    have hmeas_eq : eLpNorm (fun θ : AddCircle (1 : ℝ) ↦
          ((r : ℂ) ^ n - 1) * (fourier (1 : ℤ) θ : ℂ) ^ n)
        (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure =
        eLpNorm (fun θ : AddCircle (1 : ℝ) ↦ ((r : ℂ) ^ n - 1) * (fourier (1 : ℤ) θ : ℂ) ^ n)
          1 AddCircle.haarAddCircle := by
      rw [ENNReal.ofReal_one, PolydiscHardyCore.unitCircleMeasure_def]
    have haesm : AEStronglyMeasurable
        (fun θ : AddCircle (1 : ℝ) ↦ ((r : ℂ) ^ n - 1) * (fourier (1 : ℤ) θ : ℂ) ^ n)
        AddCircle.haarAddCircle :=
      (continuous_const.mul ((fourier (1 : ℤ)).continuous.pow n)).aestronglyMeasurable
    rw [hmeas_eq, eLpNorm_one_eq_lintegral_eNorm haesm]
    have henorm : ∀ θ : AddCircle (1 : ℝ),
        ‖((r : ℂ) ^ n - 1) * (fourier (1 : ℤ) θ : ℂ) ^ n‖ₑ = ENNReal.ofReal |r ^ n - 1| :=
      fun θ ↦ by
        rw [← ofReal_norm, norm_mul, norm_pow, fourier_apply, one_zsmul, Circle.norm_coe, one_pow,
          mul_one, show ((r : ℂ) ^ n - 1) = ((r ^ n - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
    simp_rw [henorm, lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal (abs_nonneg _)]
    exact le_rfl
  have hbeq : DiskHardySpace.boundaryLp 1 (DiskHardySpace.monomial 1 n) = target :=
    tendsto_nhds_unique
      (DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1 (DiskHardySpace.monomial 1 n)) hlim_target
  have h1 : (boundaryLpOne (DiskHardySpace.monomial 1 n) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      AddCircle.haarAddCircle]
      (DiskHardySpace.boundaryLp 1 (DiskHardySpace.monomial 1 n) : AddCircle (1 : ℝ) → ℂ) :=
    (boundaryLp_memLp_haar (DiskHardySpace.monomial 1 n)).coeFn_toLp
  have h2 : (target : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ (fourier (1 : ℤ) θ : ℂ) ^ n := by
    rw [← PolydiscHardyCore.unitCircleMeasure_def]
    filter_upwards [ContinuousMap.coeFn_toLp (p := ENNReal.ofReal 1)
      (μ := PolydiscHardyCore.unitCircleMeasure) (𝕜 := ℂ) χ] with θ hθ
    exact hθ.trans (hχ_eq θ)
  filter_upwards [h1, h2] with θ hθ1 hθ2; rw [hθ1, hbeq, hθ2]

private lemma exists_preimage_with_bound (Λ : StrongDual ℂ (DiskHardySpace 1)) :
    ∃ f : DiskBMOASpace, feffermanPairing f = Λ ∧ ‖f‖ ≤ 2 * ‖Λ‖ := by
  let S : Submodule ℂ (Lp ℂ 1 (AddCircle.haarAddCircle (T := 1))) :=
    LinearMap.range boundaryLpOne.toLinearMap
  let eIso : DiskHardySpace 1 →ₗᵢ[ℂ] S :=
    { toLinearMap := boundaryLpOne.toLinearMap.rangeRestrict
      norm_map' := fun g ↦ boundaryLpOne.norm_map g }
  let e : DiskHardySpace 1 ≃ₗᵢ[ℂ] S :=
    LinearIsometryEquiv.ofSurjective eIso boundaryLpOne.toLinearMap.surjective_rangeRestrict
  let ΛS : StrongDual ℂ S := Λ.comp (e.symm.toContinuousLinearEquiv : S →L[ℂ] DiskHardySpace 1)
  have hΛS_norm : ‖ΛS‖ ≤ ‖Λ‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    have h1 : ‖(e.symm.toContinuousLinearEquiv : S →L[ℂ] DiskHardySpace 1)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
        rw [one_mul]; exact (e.symm.norm_map y).le
    nlinarith [norm_nonneg Λ]
  obtain ⟨Λtilde, hΛtilde_ext, hΛtilde_norm⟩ := exists_extension_norm_eq S ΛS
  obtain ⟨ψ, hψ_mem, hψ_norm, hψ_rep⟩ := exists_memLp_infty_of_Lp_one_dual Λtilde
  let φ : AddCircle (1 : ℝ) → ℂ := fun θ ↦ star (ψ θ)
  have hφ_aesm : AEStronglyMeasurable φ AddCircle.haarAddCircle :=
    continuous_star.comp_aestronglyMeasurable hψ_mem.aestronglyMeasurable
  have hφ_enorm : eLpNorm φ ∞ AddCircle.haarAddCircle = eLpNorm ψ ∞ AddCircle.haarAddCircle :=
    eLpNorm_congr_norm_ae hφ_aesm hψ_mem.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ norm_star (ψ θ))
  have hφ_mem : MemLp φ ∞ AddCircle.haarAddCircle := by rw [memLp_iff, hφ_enorm]; exact hψ_mem
  refine ⟨szegoProjBMOA φ hφ_mem, ?_, ?_⟩
  · refine DiskHardySpace.eq_of_eq_on_monomial fun n ↦ ?_
    rw [feffermanPairing_monomial, DiskBMOASpace.taylorCoeffCLM_szegoProjBMOA hφ_mem n,
      Complex.star_def, ← integral_conj]
    have hΛ_apply : Λ (DiskHardySpace.monomial 1 n) =
        Λtilde (boundaryLpOne (DiskHardySpace.monomial 1 n)) := by
      have hx : boundaryLpOne (DiskHardySpace.monomial 1 n) ∈ S := ⟨_, rfl⟩
      have he : e.symm ⟨boundaryLpOne (DiskHardySpace.monomial 1 n), hx⟩ =
          DiskHardySpace.monomial 1 n := e.symm_apply_apply (DiskHardySpace.monomial 1 n)
      calc Λ (DiskHardySpace.monomial 1 n)
          = ΛS ⟨boundaryLpOne (DiskHardySpace.monomial 1 n), hx⟩ := by simp [ΛS, he]
        _ = Λtilde (boundaryLpOne (DiskHardySpace.monomial 1 n)) :=
          (hΛtilde_ext ⟨boundaryLpOne (DiskHardySpace.monomial 1 n), hx⟩).symm
    rw [hΛ_apply, hψ_rep]
    refine integral_congr_ae (boundaryLpOne_monomial_ae_eq n |>.mono fun θ hθ ↦ ?_)
    dsimp only [φ] at hθ ⊢
    rw [hθ, map_mul, ← Complex.star_def, star_star, ← star_pow, star_star]
  · calc ‖szegoProjBMOA φ hφ_mem‖
        ≤ 2 * (eLpNorm φ ∞ AddCircle.haarAddCircle).toReal := norm_szegoProjBMOA_le φ hφ_mem
      _ = 2 * (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal := by rw [hφ_enorm]
      _ ≤ 2 * ‖Λtilde‖ := by gcongr
      _ = 2 * ‖ΛS‖ := by rw [hΛtilde_norm]
      _ ≤ 2 * ‖Λ‖ := by gcongr

/-- `Complex.feffermanPairing` is surjective onto `StrongDual ℂ (DiskHardySpace 1)`. -/
theorem feffermanPairing_surjective : Function.Surjective feffermanPairing := fun Λ ↦
  let ⟨f, hf, _⟩ := exists_preimage_with_bound Λ; ⟨f, hf⟩

/-- Explicit quantitative lower norm bound `‖f‖ ≤ 2 * ‖feffermanPairing f‖`. -/
theorem norm_le_two_mul_norm_feffermanPairing (f : DiskBMOASpace) :
    ‖f‖ ≤ 2 * ‖feffermanPairing f‖ :=
  let ⟨_, hf', hbd⟩ := exists_preimage_with_bound (feffermanPairing f)
  (congrArg norm (feffermanPairing_injective hf'.symm)).trans_le hbd

namespace DiskBMOASpace

/-- **Fefferman's $H^1$–$\mathrm{BMOA}$ Duality Theorem**: the canonical continuous antilinear
isomorphism `DiskBMOASpace ≃SL[starRingEnd ℂ] StrongDual ℂ (DiskHardySpace 1)` identifying
$\mathrm{BMOA}(\mathbb{D})$ with $(H^1(\mathbb{D}))^*$ via `Complex.feffermanPairing`. -/
def hardyOneDualEquiv : DiskBMOASpace ≃SL[starRingEnd ℂ] StrongDual ℂ (DiskHardySpace 1) :=
  ContinuousLinearEquiv.ofBijective feffermanPairing
    (LinearMap.ker_eq_bot.mpr feffermanPairing_injective)
    (LinearMap.range_eq_top.mpr feffermanPairing_surjective)

/-- Definitional characterization of `DiskBMOASpace.hardyOneDualEquiv`. -/
theorem hardyOneDualEquiv_def :
    (hardyOneDualEquiv : DiskBMOASpace →SL[starRingEnd ℂ] StrongDual ℂ (DiskHardySpace 1)) =
      feffermanPairing := rfl

@[simp, grind =]
theorem hardyOneDualEquiv_apply (f : DiskBMOASpace) : hardyOneDualEquiv f = feffermanPairing f :=
  rfl

/-- Upper norm bound `‖hardyOneDualEquiv f‖ ≤ feffermanBMOAConst * ‖f‖`. -/
theorem norm_hardyOneDualEquiv_le (f : DiskBMOASpace) :
    ‖hardyOneDualEquiv f‖ ≤ feffermanBMOAConst * ‖f‖ :=
  norm_feffermanPairing_apply_le f

/-- Upper norm bound `‖hardyOneDualEquiv.symm Λ‖ ≤ 2 * ‖Λ‖` for the inverse isomorphism. -/
theorem norm_hardyOneDualEquiv_symm_le (Λ : StrongDual ℂ (DiskHardySpace 1)) :
    ‖hardyOneDualEquiv.symm Λ‖ ≤ 2 * ‖Λ‖ := by
  simpa [← hardyOneDualEquiv_apply] using norm_le_two_mul_norm_feffermanPairing
    (hardyOneDualEquiv.symm Λ)

end DiskBMOASpace

end DualityIsomorphism

/-! ### 4. Compatibility with Schwarz Conjugation and Concrete Witnesses -/

section ConjugationAndWitnesses

/-- Compatibility of `Complex.feffermanPairing` with Schwarz conjugation:
$\langle J f, J g \rangle = \overline{\langle f, g \rangle}$. -/
theorem feffermanPairing_conjInvolution (f : DiskBMOASpace) (g : DiskHardySpace 1) :
    feffermanPairing (DiskBMOASpace.conjInvolution f)
      (DiskHardySpace.conjInvolution 1 g) = star (feffermanPairing f g) := by
  let L₁ : DiskHardySpace 1 →L[ℂ] ℂ :=
    ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp
      ((feffermanPairing (DiskBMOASpace.conjInvolution f)).comp
        ((DiskHardySpace.conjInvolution 1).toContinuousLinearEquiv :
          DiskHardySpace 1 →L⋆[ℂ] DiskHardySpace 1))
  have hL : L₁ = feffermanPairing f := DiskHardySpace.eq_of_eq_on_monomial fun n ↦ by
    change star (feffermanPairing (DiskBMOASpace.conjInvolution f)
      (DiskHardySpace.conjInvolution 1 (DiskHardySpace.monomial 1 n))) =
      feffermanPairing f (DiskHardySpace.monomial 1 n)
    rw [DiskHardySpace.conjInvolution_monomial, feffermanPairing_monomial,
      feffermanPairing_monomial, DiskBMOASpace.taylorCoeffCLM_conjInvolution, star_star]
  simpa [L₁] using congrArg (fun Λ : DiskHardySpace 1 →L[ℂ] ℂ ↦ star (Λ g)) hL

/-- Compatibility of `DiskBMOASpace.hardyOneDualEquiv` with Schwarz conjugation. -/
theorem DiskBMOASpace.hardyOneDualEquiv_conjInvolution (f : DiskBMOASpace)
    (g : DiskHardySpace 1) :
    DiskBMOASpace.hardyOneDualEquiv (DiskBMOASpace.conjInvolution f)
      (DiskHardySpace.conjInvolution 1 g) = star (DiskBMOASpace.hardyOneDualEquiv f g) :=
  feffermanPairing_conjInvolution f g

/-- Monomial-monomial orthogonality for `Complex.feffermanPairing`. -/
theorem feffermanPairing_monomial_monomial (m n : ℕ) :
    feffermanPairing (DiskBMOASpace.monomial m) (DiskHardySpace.monomial 1 n) =
      if n = m then 1 else 0 := by
  rw [feffermanPairing_monomial, DiskBMOASpace.taylorCoeffCLM_monomial]; split_ifs <;> simp

/-- Positive nontriviality witness: `feffermanPairing (monomial 0) (monomial 1 0) = 1`. -/
theorem feffermanPairing_monomial_zero_zero :
    feffermanPairing (DiskBMOASpace.monomial 0) (DiskHardySpace.monomial 1 0) = 1 := by simp

/-- Orthogonality witness: `feffermanPairing (monomial 0) (monomial 1 1) = 0`. -/
theorem feffermanPairing_monomial_zero_one :
    feffermanPairing (DiskBMOASpace.monomial 0) (DiskHardySpace.monomial 1 1) = 0 := by simp

/-- Concrete evaluation on `DiskBMOASpace.negLogOneSub`: $\langle -\log(1 - z), 1 \rangle = 0$. -/
theorem feffermanPairing_negLogOneSub_monomial_zero :
    feffermanPairing DiskBMOASpace.negLogOneSub (DiskHardySpace.monomial 1 0) = 0 := by
  rw [feffermanPairing_monomial, DiskBMOASpace.taylorCoeffCLM_apply]
  simp [DiskBMOASpace.negLogOneSub_apply_of_mem (mem_ball_self zero_lt_one)]

/-- Concrete evaluation on `DiskBMOASpace.negLogOneSub`: $\langle -\log(1 - z), z \rangle = 1$. -/
theorem feffermanPairing_negLogOneSub_monomial_one :
    feffermanPairing DiskBMOASpace.negLogOneSub (DiskHardySpace.monomial 1 1) = 1 := by
  rw [feffermanPairing_monomial, DiskBMOASpace.taylorCoeffCLM_apply, iteratedDeriv_one]
  have hev : (DiskBMOASpace.negLogOneSub : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ -Complex.log (1 - z) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1,
      isOpen_ball.mem_nhds (mem_ball_self zero_lt_one),
      fun _ hz ↦ DiskBMOASpace.negLogOneSub_apply_of_mem hz⟩
  have hderiv : deriv DiskBMOASpace.negLogOneSub 0 = 1 := by
    rw [hev.deriv_eq]
    simpa [Function.comp_def] using
      ((Complex.hasDerivAt_log (Or.inl (by simp) : (1 : ℂ) - 0 ∈ slitPlane)).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_sub 1)).fun_neg.deriv
  simp [hderiv]

/-- Explicit preimage of `DiskHardySpace.taylorCoeffCLM 1 n` under `hardyOneDualEquiv`. -/
theorem DiskBMOASpace.hardyOneDualEquiv_symm_taylorCoeffCLM (n : ℕ) :
    DiskBMOASpace.hardyOneDualEquiv.symm (DiskHardySpace.taylorCoeffCLM 1 n) =
      DiskBMOASpace.monomial n := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  refine DiskHardySpace.eq_of_eq_on_monomial fun k ↦ ?_
  rw [DiskBMOASpace.hardyOneDualEquiv_apply, feffermanPairing_monomial_monomial,
    DiskHardySpace.taylorCoeffCLM_monomial]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Explicit preimage of point evaluation at `0` under `DiskBMOASpace.hardyOneDualEquiv`. -/
theorem DiskBMOASpace.hardyOneDualEquiv_symm_evalCLM_zero :
    DiskBMOASpace.hardyOneDualEquiv.symm
        (DiskHardySpace.evalCLM 1 0 (mem_ball_self zero_lt_one)) =
      DiskBMOASpace.monomial 0 := by
  rw [show DiskHardySpace.evalCLM 1 0 (mem_ball_self zero_lt_one) =
      DiskHardySpace.taylorCoeffCLM 1 0 by
    ext g; simp [DiskHardySpace.evalCLM_apply, DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv],
    DiskBMOASpace.hardyOneDualEquiv_symm_taylorCoeffCLM]

/-- Szegő reproducing-kernel identification under Fefferman duality: for every `w, z ∈ ball 0 1`,
`hardyOneDualEquiv.symm (DiskHardySpace.evalCLM 1 w hw) z = (1 - star w * z)⁻¹`. -/
theorem DiskBMOASpace.hardyOneDualEquiv_symm_evalCLM_apply_of_mem {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DiskBMOASpace.hardyOneDualEquiv.symm (DiskHardySpace.evalCLM 1 w hw) z =
      (1 - star w * z)⁻¹ := by
  set f : DiskBMOASpace := DiskBMOASpace.hardyOneDualEquiv.symm (DiskHardySpace.evalCLM 1 w hw)
  have hf_eq : feffermanPairing f = DiskHardySpace.evalCLM 1 w hw :=
    DiskBMOASpace.hardyOneDualEquiv.apply_symm_apply (DiskHardySpace.evalCLM 1 w hw)
  have hcoeff : ∀ n : ℕ, DiskBMOASpace.taylorCoeffCLM n f = (star w) ^ n := fun n ↦ by
    have hn := congrArg (fun Λ : StrongDual ℂ (DiskHardySpace 1) ↦
      Λ (DiskHardySpace.monomial 1 n)) hf_eq
    rw [feffermanPairing_monomial, DiskHardySpace.evalCLM_apply,
      DiskHardySpace.monomial_apply_of_mem n hw] at hn
    simpa [star_pow] using congrArg star hn
  exact ((f.hasSum_taylorCoeffCLM_mul_pow hz).congr_fun fun n ↦ by rw [hcoeff n, mul_pow]).unique
    (hasSum_geometric_of_norm_lt_one (by
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg w, norm_nonneg z, mem_ball_zero_iff.mp hw, mem_ball_zero_iff.mp hz]))

end ConjugationAndWitnesses

end Complex

end
