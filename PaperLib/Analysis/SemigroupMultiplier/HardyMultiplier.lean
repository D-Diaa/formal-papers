/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.CalderonZygmund
public import PaperLib.Analysis.SemigroupMultiplier.HardySpace

/-!
# Sharp Spectral Multiplier Theorem on Semigroup Hardy Spaces `H¹(A)`

This file establishes the weighted Hölder exterior-ball kernel estimate, the uniform
`(μ, ω)`-atom `H¹(A)` bound, and the sharp spectral multiplier theorem on semigroup Hardy
spaces `H¹(A)`.

## Main declarations

* `MeasureTheory.exists_setLIntegral_iSup_enorm_heatMultiplierKernel_div_sub_le`,
  `MeasureTheory.exists_setIntegral_iSup_heatMultiplierKernel_div_sub_le`:
  weighted `L¹` Hölder kernel difference estimate for `M_t(x, y) / ω(y) - M_t(x, z) / ω(z)`
  (`lintegral` and Bochner `integral` forms).
* `MeasureTheory.exists_eSemigroupHardyNorm_spectralMultiplierOnPos_atom_le`:
  uniform `H¹(A)` bound on `(μ, ω)`-atoms for spectral multipliers `m(A)` satisfying `(S_q)`
  with `β > d / 2`.
* `MeasureTheory.exists_eSemigroupHardyNorm_spectralMultiplierOnPos_le`,
  `MeasureTheory.exists_eSemigroupHardyNorm_spectralMultiplierOnPos_le_of_bijectiveBallVolume`:
  boundedness of `m(A)` on `H¹(A) ∩ L²(μ)` with linear dependence on `scaleSobolevNorm`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate Topology
open MeasureTheory Metric Set Filter TemperedDistribution TauCeti
  PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Weighted Hölder Kernel Estimate -/

section HolderKernelEstimate

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- The auxiliary damped kernel `u ↦ M̃_{t, R}(x, u)` belongs to `L²(μ)`. -/
private theorem memLp_two_tildeMultiplierKernel_right
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) (t : ℝ)
    (m : BoundedBorelFunction ℝ) (x : Y) :
    MemLp (fun u : Y ↦ tildeMultiplierKernel E P R m t x u) 2 μ := by
  have hs : 0 < 1 / (2 * R) := by positivity
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (semigroupOp E (t : ℂ)).comp (E.integral (multiplierDampSymbol R 2 m))
  let w : Lp ℂ 2 μ := T.adjoint (kernelSliceLp μ P (1 / (2 * R)) x)
  have hMtilde_ae : (fun u : Y ↦ conj ((semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) w : Y → ℂ) u))
      =ᵐ[μ] fun u : Y ↦ tildeMultiplierKernel E P R m t x u := by
    filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG hs w] with u hu
    have h1 : tildeMultiplierKernel E P R m t x u =
        conj ⟪kernelSliceLp μ P (1 / (2 * R)) u, w⟫_ℂ := by
      rw [tildeMultiplierKernel_def]
      change ⟪kernelSliceLp μ P (1 / (2 * R)) x, T (kernelSliceLp μ P (1 / (2 * R)) u)⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, inner_conj_symm]
    rw [h1, inner_kernelSliceLp hD hUG hs u (hK.measurable_left hs u) w, hu]
    congr 1
    exact (integral_congr_ae (.of_forall fun v ↦ by rw [hK.symm hs u v])).symm
  have hconj_mem :
      MemLp (fun u : Y ↦ conj ((semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) w : Y → ℂ) u)) 2 μ := by
    rw [MemLp, eLpNorm_congr_norm_ae
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Lp.aestronglyMeasurable _) (.of_forall fun _ ↦ RCLike.norm_conj _)]
    exact Lp.eLpNorm_lt_top _
  rw [MemLp, ← eLpNorm_congr_ae hMtilde_ae]
  exact hconj_mem

/-- Exact weighted difference factorization:
`M_t(x, y) / ω(y) - M_t(x, z) / ω(z) =
  ∫ u, M̃_{t, R}(x, u) · (P_{R⁻¹}(u, y)/ω(y) - P_{R⁻¹}(u, z)/ω(z)) dμ(u)`. -/
private theorem heatMultiplierKernel_div_sub_eq_integral
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (m : BoundedBorelFunction ℝ) (x y z : Y) :
    heatMultiplierKernel E P R m t x y / (ω y : ℂ) -
        heatMultiplierKernel E P R m t x z / (ω z : ℂ) =
      ∫ u, tildeMultiplierKernel E P R m t x u *
        ((P R⁻¹ u y / ω y - P R⁻¹ u z / ω z : ℝ) : ℂ) ∂μ := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hM := memLp_two_tildeMultiplierKernel_right hD hUG hK hR t m x
  have hPy : Integrable (fun u : Y ↦ tildeMultiplierKernel E P R m t x u * (P R⁻¹ u y : ℂ)) μ :=
    hM.integrable_mul (hUG.memLp_two_kernel hD hRi y (hK.measurable_left hRi y))
  have hPz : Integrable (fun u : Y ↦ tildeMultiplierKernel E P R m t x u * (P R⁻¹ u z : ℂ)) μ :=
    hM.integrable_mul (hUG.memLp_two_kernel hD hRi z (hK.measurable_left hRi z))
  rw [heatMultiplierKernel_eq_integral_tildeMultiplierKernel hD hUG hK hCK hR t m x y,
    heatMultiplierKernel_eq_integral_tildeMultiplierKernel hD hUG hK hCK hR t m x z,
    ← integral_div, ← integral_div, ← integral_sub (hPy.div_const _) (hPz.div_const _)]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  push_cast
  ring

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Countable-rational reduction of the supremum over `t > 0` for the weighted kernel difference. -/
private theorem iSup_enorm_heatMultiplierKernel_div_sub_eq_rat
    (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ) (ω : Y → ℝ)
    (R : ℝ) (m : BoundedBorelFunction ℝ) (x y z : Y) :
    (⨆ t : Ioi (0 : ℝ),
        ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
          heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ) =
      ⨆ q : {q : ℚ // (0 : ℚ) < q},
        ‖heatMultiplierKernel E P R m (q.1 : ℝ) x y / (ω y : ℂ) -
          heatMultiplierKernel E P R m (q.1 : ℝ) x z / (ω z : ℂ)‖ₑ := by
  have hcontOn : ContinuousOn (fun t : ℝ ↦
      heatMultiplierKernel E P R m t x y / (ω y : ℂ) -
        heatMultiplierKernel E P R m t x z / (ω z : ℂ)) (Ici 0) :=
    ((continuousOn_scaledHeatKernel E P R (multiplierDampSymbol R 1 m) x y).div_const _).sub
      ((continuousOn_scaledHeatKernel E P R (multiplierDampSymbol R 1 m) x z).div_const _)
  refine le_antisymm (iSup_le fun ⟨t, ht⟩ ↦ ?_) (iSup_le fun ⟨q, hq⟩ ↦
    le_iSup (fun t : Ioi (0 : ℝ) ↦
      ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
        heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ)
      ⟨(q : ℝ), Set.mem_Ioi.mpr (by exact_mod_cast hq)⟩)
  have hcont : ContinuousAt (fun s : ℝ ↦
      ‖heatMultiplierKernel E P R m s x y / (ω y : ℂ) -
        heatMultiplierKernel E P R m s x z / (ω z : ℂ)‖ₑ) t :=
    continuous_eNorm.continuousAt.comp (hcontOn.continuousAt (Ici_mem_nhds ht))
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hcont (isOpen_Ioi.mem_nhds hlt)) (Ioi_mem_nhds ht))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ / 2 by linarith)
  have hq_mem : (q : ℝ) ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast (show (0 : ℝ) < q by linarith [mem_Ioi.mp ht])
  exact not_lt_of_ge (le_iSup (fun r : {r : ℚ // (0 : ℚ) < r} ↦
    ‖heatMultiplierKernel E P R m (r.1 : ℝ) x y / (ω y : ℂ) -
      heatMultiplierKernel E P R m (r.1 : ℝ) x z / (ω z : ℂ)‖ₑ) ⟨q, hq_pos⟩) (hball hq_mem).1

/-- Joint measurability of `(x, y) ↦ ⨆ t > 0, ‖M_t(x, y) / ω(y) - M_t(x, z) / ω(z)‖ₑ` on `Y × Y`. -/
private theorem measurable_iSup_enorm_heatMultiplierKernel_div_sub
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hω : Measurable ω) (hD : IsPolyDoublingMeasure μ d C_d)
    (hUG : HasUpperGaussianBound μ P C₂ c₂) (hK : IsSemigroupKernel E P)
    {R : ℝ} (hR : 0 < R) (m : BoundedBorelFunction ℝ) (z : Y) :
    Measurable fun p : Y × Y ↦
      ⨆ t : Ioi (0 : ℝ),
        ‖heatMultiplierKernel E P R m t.1 p.1 p.2 / (ω p.2 : ℂ) -
          heatMultiplierKernel E P R m t.1 p.1 z / (ω z : ℂ)‖ₑ := by
  simp_rw [iSup_enorm_heatMultiplierKernel_div_sub_eq_rat]
  refine Measurable.iSup fun q ↦ ?_
  have hq : Measurable fun p : Y × Y ↦ heatMultiplierKernel E P R m (q.1 : ℝ) p.1 p.2 :=
    measurable_uncurry_scaledHeatKernel hD hUG hK hR (multiplierDampSymbol R 1 m) q.1
  have hq_z : Measurable fun x : Y ↦ heatMultiplierKernel E P R m (q.1 : ℝ) x z :=
    (show Measurable (Function.uncurry fun x y : Y ↦
      heatMultiplierKernel E P R m (q.1 : ℝ) x y) from hq).of_uncurry_right
  have hω_snd : Measurable fun p : Y × Y ↦ (ω p.2 : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (hω.comp measurable_snd)
  exact ((hq.div hω_snd).sub ((hq_z.comp measurable_fst).div_const (ω z : ℂ))).eNorm


/-- **Weighted `L¹` Hölder exterior-ball kernel estimate (`lintegral` form)**:
under `(D)`, `(UG)`, `(LG)`, `IsSemigroupKernel`, `HasChapmanKolmogorov`, positive finite ball
volumes, an `A`-harmonic weight `ω`, `(P_q)`, and `β > d / 2`, there exist `γ > 0` and `C > 0` such
that for every `R > 0`, bounded Borel `m` vanishing outside `[R / 2, 2 R]`, `y, z : Y` with
`dist y z ≤ 1 / √R`, and `r : ℝ`,
`∫⁻ x in (ball y r)ᶜ, ⨆ t > 0, ‖M_t(x, y) / ω(y) - M_t(x, z) / ω(z)‖ₑ ∂μ ≤
  ENNReal.ofReal (C * (√R * dist y z) ^ γ) * besselPotentialNorm q β (fun u ↦ m (R * u))`. -/
theorem exists_setLIntegral_iSup_enorm_heatMultiplierKernel_div_sub_le
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ C_P β : ℝ} {q : ℝ≥0∞}
    (hω : IsHarmonicWeight μ P ω) (hD : IsPolyDoublingMeasure μ d C_d)
    (hUG : HasUpperGaussianBound μ P C₂ c₂) (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
        (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
        ∀ {y z : Y}, dist y z ≤ 1 / Real.sqrt R → ∀ (r : ℝ),
          ∫⁻ x in (ball y r)ᶜ,
              (⨆ t : Ioi (0 : ℝ),
                ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
                  heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ) ∂μ ≤
            ENNReal.ofReal (C * (Real.sqrt R * dist y z) ^ γ) *
              besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) := by
  set δ : ℝ := (β - d / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδβ : δ < β - d / 2 := by dsimp [δ]; linarith
  obtain ⟨C_tilde, hCtilde, hMtilde⟩ :=
    exists_setLIntegral_iSup_enorm_tildeMultiplierKernel_compl_ball_le
      hD hUG hK hCK hP hδ hδβ
  obtain ⟨γ, C_lip, hγ, hClip, hlip⟩ :=
    hω.lintegral_abs_sub_kernel_div_le hD hUG hLG hK.1 hK.2.1 hCK hBall
  refine ⟨γ, C_lip * C_tilde, hγ, mul_pos hClip hCtilde, fun {R} hR m hm {y z} hyz r ↦ ?_⟩
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hsrR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsqrt_inv : Real.sqrt R⁻¹ = 1 / Real.sqrt R := by
    rw [Real.sqrt_inv, one_div]
  have hyz' : dist y z ≤ Real.sqrt R⁻¹ := by rwa [hsqrt_inv]
  have hratio : dist y z / Real.sqrt R⁻¹ = Real.sqrt R * dist y z := by
    rw [hsqrt_inv, one_div, div_inv_eq_mul, mul_comm]
  have hsf : SigmaFinite μ :=
    hD.sigmaFinite_of_ball_ne_top y (by positivity : (0 : ℝ) < 1) (hBall y 1 zero_lt_one).2.ne
  -- Pointwise domination of the supremum in `t > 0` by a Tonelli integrand.
  set K : Y → Y → ℝ≥0∞ := fun x u ↦
    ⨆ t : Ioi (0 : ℝ), ‖tildeMultiplierKernel E P R m t.1 x u‖ₑ
  set D : Y → ℝ≥0∞ := fun u ↦ ENNReal.ofReal |P R⁻¹ u y / ω y - P R⁻¹ u z / ω z|
  have hK_meas : Measurable (Function.uncurry K) :=
    measurable_iSup_enorm_scaledHeatKernel hD hUG hK hR (multiplierDampSymbol R 2 m)
  have hD_meas : Measurable D :=
    ENNReal.measurable_ofReal.comp <| continuous_abs.measurable.comp <|
      ((hK.measurable_left hRi y).div_const _).sub ((hK.measurable_left hRi z).div_const _)
  have hpt : ∀ x : Y,
      (⨆ t : Ioi (0 : ℝ),
        ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
          heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ) ≤
      ∫⁻ u, K x u * D u ∂μ := fun x ↦ by
    refine iSup_le fun ⟨t, ht⟩ ↦ ?_
    rw [heatMultiplierKernel_div_sub_eq_integral hD hUG hK hCK hR t m x y z]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u ↦ ?_)
    rw [eNorm_mul]
    have hD_eq : ‖((P R⁻¹ u y / ω y - P R⁻¹ u z / ω z : ℝ) : ℂ)‖ₑ = D u := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    rw [hD_eq]
    exact mul_le_mul
      (le_iSup (fun s : Ioi (0 : ℝ) ↦ ‖tildeMultiplierKernel E P R m s.1 x u‖ₑ) ⟨t, ht⟩)
      le_rfl zero_le zero_le
  have hprod_meas : AEMeasurable (Function.uncurry fun x u : Y ↦ K x u * D u)
      ((μ.restrict (ball y r)ᶜ).prod μ) :=
    (hK_meas.mul (hD_meas.comp measurable_snd)).aemeasurable
  have hMtilde_univ : ∀ u : Y, ∫⁻ x in (ball y r)ᶜ, K x u ∂μ ≤
      ENNReal.ofReal C_tilde * besselPotentialNorm q β (fun v : ℝ ↦ m (R * v)) := fun u ↦ by
    have h0 := hMtilde hR m hm u (le_refl (0 : ℝ))
    simp only [ball_zero, compl_empty, Measure.restrict_univ, zero_mul, add_zero,
      Real.one_rpow, mul_one] at h0
    exact (setLIntegral_le_lintegral _ _).trans h0
  calc ∫⁻ x in (ball y r)ᶜ,
        (⨆ t : Ioi (0 : ℝ),
          ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
            heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ) ∂μ
    _ ≤ ∫⁻ x in (ball y r)ᶜ, (∫⁻ u, K x u * D u ∂μ) ∂μ := lintegral_mono hpt
    _ = ∫⁻ u, (∫⁻ x in (ball y r)ᶜ, K x u * D u ∂μ) ∂μ := lintegral_lintegral_swap hprod_meas
    _ = ∫⁻ u, (∫⁻ x in (ball y r)ᶜ, K x u ∂μ) * D u ∂μ :=
      lintegral_congr fun u ↦ lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ u, (ENNReal.ofReal C_tilde * besselPotentialNorm q β (fun v : ℝ ↦ m (R * v))) *
          D u ∂μ :=
      lintegral_mono fun u ↦ mul_le_mul (hMtilde_univ u) le_rfl zero_le zero_le
    _ = (ENNReal.ofReal C_tilde * besselPotentialNorm q β (fun v : ℝ ↦ m (R * v))) *
          ∫⁻ u, D u ∂μ :=
      lintegral_const_mul _ hD_meas
    _ ≤ (ENNReal.ofReal C_tilde * besselPotentialNorm q β (fun v : ℝ ↦ m (R * v))) *
          ENNReal.ofReal (C_lip * (Real.sqrt R * dist y z) ^ γ) := by
      have hlip_R := hlip R⁻¹ hRi y z hyz'
      rw [hratio] at hlip_R
      exact mul_le_mul le_rfl hlip_R zero_le zero_le
    _ = ENNReal.ofReal (C_lip * C_tilde * (Real.sqrt R * dist y z) ^ γ) *
          besselPotentialNorm q β (fun v : ℝ ↦ m (R * v)) := by
      rw [mul_comm (ENNReal.ofReal C_tilde * _), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring

/-- **Weighted `L¹` Hölder exterior-ball kernel estimate (Bochner `integral` form)**:
Bochner-integral counterpart of
`exists_setLIntegral_iSup_enorm_heatMultiplierKernel_div_sub_le`. -/
theorem exists_setIntegral_iSup_heatMultiplierKernel_div_sub_le
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ C_P β : ℝ} {q : ℝ≥0∞}
    (hω : IsHarmonicWeight μ P ω) (hD : IsPolyDoublingMeasure μ d C_d)
    (hUG : HasUpperGaussianBound μ P C₂ c₂) (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
        (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
        besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) < ⊤ →
        ∀ {y z : Y}, dist y z ≤ 1 / Real.sqrt R → ∀ (r : ℝ),
          ∫ x in (ball y r)ᶜ,
              (⨆ t : Ioi (0 : ℝ),
                ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
                  heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ).toReal ∂μ ≤
            C * (Real.sqrt R * dist y z) ^ γ *
              (besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))).toReal := by
  obtain ⟨γ, C, hγ, hC, hlint⟩ :=
    exists_setLIntegral_iSup_enorm_heatMultiplierKernel_div_sub_le
      hω hD hUG hLG hK hCK hBall hP hβ
  refine ⟨γ, C, hγ, hC, fun {R} hR m hm hfin {y z} hyz r ↦ ?_⟩
  have hbd := hlint hR m hm hyz r
  have hRHS_ne : ENNReal.ofReal (C * (Real.sqrt R * dist y z) ^ γ) *
      besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hmeas_sup : Measurable fun x : Y ↦
      ⨆ t : Ioi (0 : ℝ),
        ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
          heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ :=
    (show Measurable (Function.uncurry fun x y' : Y ↦
      ⨆ t : Ioi (0 : ℝ),
        ‖heatMultiplierKernel E P R m t.1 x y' / (ω y' : ℂ) -
          heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ) from
      measurable_iSup_enorm_heatMultiplierKernel_div_sub hω.measurable hD hUG hK hR m z
    ).of_uncurry_right
  have hfg : ∫⁻ x in (ball y r)ᶜ, ENNReal.ofReal
        (⨆ t : Ioi (0 : ℝ),
          ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
            heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ).toReal ∂μ ≤
      ∫⁻ x in (ball y r)ᶜ,
        (⨆ t : Ioi (0 : ℝ),
          ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
            heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ) ∂μ :=
    lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
  have hint : IntegrableOn (fun x : Y ↦
      (⨆ t : Ioi (0 : ℝ),
        ‖heatMultiplierKernel E P R m t.1 x y / (ω y : ℂ) -
          heatMultiplierKernel E P R m t.1 x z / (ω z : ℂ)‖ₑ).toReal) (ball y r)ᶜ μ := by
    refine ⟨hmeas_sup.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact (hfg.trans hbd).trans_lt hRHS_ne.lt_top
  have hle := ENNReal.toReal_mono hRHS_ne (hfg.trans hbd)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
  exact hle

end HolderKernelEstimate

/-! ### 2. `L¹` Domination and Dyadic Spectral Decomposition Helpers -/

section SpectralHelpers

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- `spectralPosSymbol E m` vanishes at every `λ ≤ 0`. -/
private theorem spectralPosSymbol_eq_zero_of_nonpos
    (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (m : ℝ → ℂ) {lam : ℝ} (hlam : lam ≤ 0) :
    spectralPosSymbol E m lam = 0 := by
  by_cases hm : Measurable m ∧ spectralEssSupOnPos E m < ⊤
  · rw [spectralPosSymbol_eq_ofFunction E hm.1 hm.2]; simp [not_lt.mpr hlam]
  · simp [spectralPosSymbol_eq_zero E hm]

/-- If `a n ^ 2 → 0` and `0 ≤ a n`, then `a n → 0`. -/
private theorem tendsto_zero_of_tendsto_sq_zero {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsq : Tendsto (fun n ↦ a n ^ 2) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero] at h
  exact h.congr fun n ↦ Real.sqrt_sq (ha n)

/-- Pointwise a.e. domination `‖(m(A) v) x‖ₑ ≤ heatMaximalOp μ P (m(A) v) x` for every `m` and
`v ∈ L²(μ)`, proved from strong continuity `P_t (m(A) v) → m(A) v` in `L²(μ)` as `t → 0⁺`. -/
private theorem ae_enorm_spectralMultiplierOnPos_le_heatMaximalOp
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hK : IsSemigroupKernel E P) (m : ℝ → ℂ) (v : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ‖(spectralMultiplierOnPos E m v : Y → ℂ) x‖ₑ ≤
      heatMaximalOp μ P (spectralMultiplierOnPos E m v : Y → ℂ) x := by
  set g : Lp ℂ 2 μ := spectralMultiplierOnPos E m v
  set G : BoundedBorelFunction ℝ := spectralPosSymbol E m
  have htn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hnorm_sq : Tendsto (fun n : ℕ ↦
      ‖semigroupOp E ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) g - g‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, ‖semigroupOp E ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) g - g‖ ^ 2 =
        ∫ lam : ℝ, ‖(semigroupSymbol ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) lam - 1) * G lam‖ ^ 2
          ∂(E.diag v) := fun n ↦ by
      have hdiff : semigroupOp E ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) g - g =
          E.integral ((semigroupSymbol ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - 1) * G) v := by
        simp only [g, G, spectralMultiplierOnPos_def, semigroupOp_def]
        rw [sub_mul, one_mul, map_sub, map_mul]; rfl
      rw [hdiff, E.norm_sq_integral_apply]; rfl
    simp_rw [heq]
    have hlim0 : ∫ _ : ℝ, (0 : ℝ) ∂(E.diag v) = 0 := integral_zero _ _
    rw [← hlim0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖G‖ ^ 2)
      (fun n ↦ (((semigroupSymbol ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).measurable.sub
        measurable_const).mul G.measurable).norm.pow_const 2 |>.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun lam ↦ ?_) (.of_forall fun lam ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      by_cases hpos : 0 < lam
      · rw [semigroupSymbol_apply_of_re_nonneg (by rw [Complex.ofReal_re]; exact (htn n).le),
          ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h,
          show Complex.exp (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (lam : ℂ)) - 1 =
            ((Real.exp (-(1 / ((n : ℝ) + 1)) * lam) - 1 : ℝ) : ℂ) by
              rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]; push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
        have h1 : Real.exp (-(1 / ((n : ℝ) + 1)) * lam) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [htn n])
        have hle1 : |Real.exp (-(1 / ((n : ℝ) + 1)) * lam) - 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [Real.exp_pos (-(1 / ((n : ℝ) + 1)) * lam)], by linarith⟩
        have hsq1 : |Real.exp (-(1 / ((n : ℝ) + 1)) * lam) - 1| ^ 2 ≤ 1 := by
          nlinarith [abs_nonneg (Real.exp (-(1 / ((n : ℝ) + 1)) * lam) - 1)]
        have hG2 : ‖G lam‖ ^ 2 ≤ ‖G‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (G.norm_coe_le_norm lam) 2
        nlinarith [sq_nonneg ‖G lam‖]
      · rw [spectralPosSymbol_eq_zero_of_nonpos E m (not_lt.mp hpos), norm_zero,
          zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
    · by_cases hpos : 0 < lam
      · have h1 : Tendsto (fun n : ℕ ↦ -((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (lam : ℂ))
            atTop (𝓝 (-(0 : ℂ) * (lam : ℂ))) :=
          ((Complex.continuous_ofReal.tendsto 0).comp
            tendsto_one_div_add_atTop_nhds_zero_nat).neg.mul_const _
        have hlim_exp : Tendsto (fun n : ℕ ↦
              Complex.exp (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (lam : ℂ))) atTop (𝓝 1) := by
          simpa only [Function.comp_def, neg_zero, zero_mul, Complex.exp_zero] using
            Complex.continuous_exp.continuousAt.tendsto.comp h1
        have heq_n : ∀ n : ℕ, semigroupSymbol ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) lam =
            Complex.exp (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (lam : ℂ)) := fun n ↦ by
          rw [semigroupSymbol_apply_of_re_nonneg (by rw [Complex.ofReal_re]; exact (htn n).le),
            ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h]
        simp_rw [heq_n]
        simpa using (((hlim_exp.sub
          (tendsto_const_nhds (x := (1 : ℂ)))).mul_const (G lam)).norm).pow 2
      · simp [G, spectralPosSymbol_eq_zero_of_nonpos E m (not_lt.mp hpos)]
  have heLp_tendsto : Tendsto (fun n : ℕ ↦
      eLpNorm ((semigroupOp E ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) g : Y → ℂ) - (g : Y → ℂ)) 2 μ)
      atTop (𝓝 0) := by
    have hofReal : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ‖semigroupOp E ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) g - g‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_zero_of_tendsto_sq_zero (fun _ ↦ norm_nonneg _) hnorm_sq)
    refine hofReal.congr fun n ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨φ, _, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) heLp_tendsto).exists_seq_tendsto_ae
  have hrep_all : ∀ᵐ x ∂μ, ∀ k : ℕ,
      (semigroupOp E ((1 / ((φ k : ℝ) + 1) : ℝ) : ℂ) g : Y → ℂ) x =
        ∫ y, (P (1 / ((φ k : ℝ) + 1)) x y : ℂ) * (g : Y → ℂ) y ∂μ :=
    ae_all_iff.mpr fun k ↦ hK.semigroupOp_eq_integral_ae hD hUG (htn (φ k)) g
  filter_upwards [hφ_ae, hrep_all] with x hx_lim hx_rep
  refine le_of_tendsto (continuous_eNorm.tendsto _ |>.comp hx_lim) (.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_def]; rw [hx_rep k]
  exact le_heatMaximalOp μ P (g : Y → ℂ) x (htn (φ k))

/-- If `eSemigroupHardyNorm μ P (m(A) v) < ⊤`, then `m(A) v ∈ H¹(A)` (hence `Integrable`). -/
private theorem memSemigroupHardy_spectralMultiplierOnPos_of_lt_top
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hK : IsSemigroupKernel E P) (m : ℝ → ℂ) (v : Lp ℂ 2 μ)
    (hfin : eSemigroupHardyNorm μ P (spectralMultiplierOnPos E m v : Y → ℂ) < ⊤) :
    MemSemigroupHardy μ P (spectralMultiplierOnPos E m v : Y → ℂ) := by
  refine ⟨⟨Lp.aestronglyMeasurable _, ?_⟩, hfin⟩
  rw [HasFiniteIntegral]
  exact (lintegral_mono_ae
    (ae_enorm_spectralMultiplierOnPos_le_heatMaximalOp hD hUG hK m v)).trans_lt hfin

/-- Exact pointwise integral representation of `P_t (G(A) f)(x)` via `heatMultiplierKernel` for
every `t > 0`, `x : Y`, and `G` vanishing outside `[R / 2, 2 R]`, together with `L²` integrability
of `y ↦ M_t(x, y)`. -/
private theorem integral_kernel_mul_integral_eq_heatMultiplierKernel
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (G : BoundedBorelFunction ℝ)
    (hG : ∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → G lam = 0) (x : Y) :
    MemLp (fun y : Y ↦ heatMultiplierKernel E P R G t x y) 2 μ ∧
    ∀ f : Lp ℂ 2 μ,
      (∫ y, (P t x y : ℂ) * (E.integral G f : Y → ℂ) y ∂μ) =
        ∫ y, heatMultiplierKernel E P R G t x y * (f : Y → ℂ) y ∂μ := by
  have hs : 0 < 1 / (2 * R) := by positivity
  have hs_re : (0 : ℝ) ≤ ((1 / (2 * R) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hs.le
  have hsym : semigroupSymbol ((1 / (2 * R) : ℝ) : ℂ) * multiplierDampSymbol R 1 G *
      semigroupSymbol ((1 / (2 * R) : ℝ) : ℂ) = G := by
    ext lam
    simp only [BoundedBorelFunction.mul_apply, multiplierDampSymbol_apply,
      semigroupSymbol_apply_of_re_nonneg hs_re]
    by_cases hmem : lam ∈ Icc (R / 2) (2 * R)
    · have hlam : 0 ≤ lam := by linarith [hR, hmem.1]
      simp only [hR, hmem, hlam, and_self, ↓reduceIte]
      have heq : Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
          (((Real.exp (1 * lam / R) : ℝ) : ℂ) * G lam) *
          Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) =
          (Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
            Complex.exp (((1 * lam / R : ℝ) : ℂ)) *
            Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ))) * G lam := by
        rw [Complex.ofReal_exp]; ring
      rw [heq, ← Complex.exp_add, ← Complex.exp_add]
      have hzero_exp : -((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ) + ((1 * lam / R : ℝ) : ℂ) +
          -((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ) = 0 := by
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
        push_cast; field_simp [hRne]; ring
      rw [hzero_exp, Complex.exp_zero, one_mul]
    · simp [hmem, hG lam hmem]
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := E.integral (multiplierDampSymbol R 1 G)
  let v : Lp ℂ 2 μ :=
    T.adjoint (semigroupOp E (t : ℂ) (kernelSliceLp μ P (1 / (2 * R)) x))
  have hPv_ae : (fun y : Y ↦ conj ((semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) v : Y → ℂ) y))
      =ᵐ[μ] fun y : Y ↦ heatMultiplierKernel E P R G t x y := by
    filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG hs v] with y hy
    have h1 : (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) v : Y → ℂ) y =
        conj (heatMultiplierKernel E P R G t x y) := by
      rw [hy, show (∫ w, (P (1 / (2 * R)) y w : ℂ) * (v : Y → ℂ) w ∂μ) =
          ⟪kernelSliceLp μ P (1 / (2 * R)) y, v⟫_ℂ by
        rw [inner_kernelSliceLp hD hUG hs y (hK.measurable_left hs y)]
        exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hK.symm hs y w])]
      dsimp only [v]
      rw [ContinuousLinearMap.adjoint_inner_right, ← Complex.conj_ofReal t,
        ← inner_semigroupOp_left, ← inner_conj_symm]; rfl
    rw [h1, starRingEnd_self_apply]
  have hmem : MemLp (fun y : Y ↦ heatMultiplierKernel E P R G t x y) 2 μ := by
    rw [MemLp, ← eLpNorm_congr_ae hPv_ae, eLpNorm_congr_norm_ae
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Lp.aestronglyMeasurable _) (.of_forall fun _ ↦ RCLike.norm_conj _)]
    exact Lp.eLpNorm_lt_top _
  refine ⟨hmem, fun f ↦ ?_⟩
  have hL : (∫ y, (P t x y : ℂ) * (E.integral G f : Y → ℂ) y ∂μ) =
      ⟪kernelSliceLp μ P t x, E.integral G f⟫_ℂ := by
    rw [inner_kernelSliceLp hD hUG ht x (hK.measurable_left ht x)]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hK.symm ht x y])
  have hop_eq : E.integral G f =
      semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) (T (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f)) := by
    simpa only [map_mul, mul_apply_eq_comp, semigroupOp_def, T,
      ContinuousLinearMap.comp_apply] using congrArg (fun g ↦ E.integral g f) hsym.symm
  have hswap : semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) (kernelSliceLp μ P t x) =
      semigroupOp E (t : ℂ) (kernelSliceLp μ P (1 / (2 * R)) x) := by
    rw [kernelSliceLp_eq_realKernelLp hD hUG ht x (hK.measurable_left ht x),
      kernelSliceLp_eq_realKernelLp hD hUG hs x (hK.measurable_left hs x),
      hCK.semigroupOp_realKernelLp_eq hD hUG hK hs ht x,
      hCK.semigroupOp_realKernelLp_eq hD hUG hK ht hs x]
    have hadd : 1 / (2 * R) + t = t + 1 / (2 * R) := add_comm _ _
    simp_rw [hadd]
  have hself : ∀ (u w : Lp ℂ 2 μ), ⟪u, semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) w⟫_ℂ =
      ⟪semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) u, w⟫_ℂ := fun u w ↦ by
    rw [inner_semigroupOp_left, Complex.conj_ofReal]
  rw [hL, hop_eq, hself, hswap, ← ContinuousLinearMap.adjoint_inner_left, hself, L2.inner_def]
  refine integral_congr_ae (hPv_ae.mono fun y hy ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, mul_comm]; exact congrArg (· * (f : Y → ℂ) y) hy

/-- The `j`-th smooth dyadic partition cutoff `λ ↦ η(2^{-j} λ)` as a `BoundedBorelFunction ℝ`. -/
private def dyadicCutoffBorel (j : ℤ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun lam : ℝ ↦ (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (dyadicPartitionCutoff_contDiff.continuous.measurable.comp (measurable_const_mul _)))
    ⟨1, zero_le_one, fun lam ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dyadicPartitionCutoff_nonneg _)]
      by_cases hpos : 0 < lam
      · obtain ⟨s, hzero, hsum⟩ := exists_finset_sum_dyadicPartitionCutoff hpos
        by_cases hj : j ∈ s
        · rw [← hsum]
          exact Finset.single_le_sum
            (f := fun i : ℤ ↦ dyadicPartitionCutoff ((2 : ℝ) ^ (-i) * lam))
            (fun _ _ ↦ dyadicPartitionCutoff_nonneg _) hj
        · rw [hzero j hj]; exact zero_le_one
      · have h0 : dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) = 0 := by
          by_contra hne
          have hmem := tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne)
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-j) := zpow_pos two_pos (-j)
          have hle0 : (2 : ℝ) ^ (-j) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2pos.le
            (not_lt.mp hpos)
          linarith [hmem.1]
        rw [h0]; exact zero_le_one⟩

private theorem dyadicCutoffBorel_apply (j : ℤ) (lam : ℝ) :
    dyadicCutoffBorel j lam = (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ lam

private theorem boundedBorelFunction_finsetSum_apply {ι : Type*} (s : Finset ι)
    (f : ι → BoundedBorelFunction ℝ) (lam : ℝ) :
    (∑ i ∈ s, f i) lam = ∑ i ∈ s, f i lam := by
  classical
  refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
  rw [Finset.sum_insert hi, Finset.sum_insert hi, BoundedBorelFunction.add_apply, ih]

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Strong `L²(μ)` convergence of dyadic partial sums to `spectralMultiplierOnPos E m v`. -/
private theorem tendsto_finsetSum_dyadic_spectralMultiplierOnPos
    (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (m : ℝ → ℂ) (v : Lp ℂ 2 μ) :
    Tendsto (fun K : ℕ ↦
        ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          E.integral (dyadicCutoffBorel j * spectralPosSymbol E m) v)
      atTop (𝓝 (spectralMultiplierOnPos E m v)) := by
  rw [spectralMultiplierOnPos_def, tendsto_iff_norm_sub_tendsto_zero]
  set G : BoundedBorelFunction ℝ := spectralPosSymbol E m
  refine tendsto_zero_of_tendsto_sq_zero (fun _ ↦ norm_nonneg _) ?_
  have heq : ∀ K : ℕ,
      ‖(∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), E.integral (dyadicCutoffBorel j * G) v) -
        E.integral G v‖ ^ 2 =
      ∫ lam : ℝ,
        ‖((∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam)) - 1 : ℝ) * ‖G lam‖‖ ^ 2
          ∂(E.diag v) := fun K ↦ by
    have hdiff : (∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), E.integral (dyadicCutoffBorel j * G) v) -
          E.integral G v =
        E.integral (((∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), dyadicCutoffBorel j) - 1) * G) v := by
      rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, FunLike.coe_sub,
        Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply]
    rw [hdiff, E.norm_sq_integral_apply]
    refine integral_congr_ae (.of_forall fun lam ↦ ?_)
    simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
      BoundedBorelFunction.one_apply, boundedBorelFunction_finsetSum_apply,
      dyadicCutoffBorel_apply, ← Complex.ofReal_sum, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  simp_rw [heq]
  have hlim0 : ∫ _ : ℝ, (0 : ℝ) ∂(E.diag v) = 0 := integral_zero _ _
  rw [← hlim0]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖G‖ ^ 2) (fun K ↦ ?_)
    (integrable_const _) (fun K ↦ .of_forall fun lam ↦ ?_) (.of_forall fun lam ↦ ?_)
  · exact ((((Finset.measurable_sum _ fun _ _ ↦
      dyadicPartitionCutoff_contDiff.continuous.measurable.comp (measurable_const_mul _)).sub
      measurable_const).mul G.measurable.norm).norm.pow_const 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_norm, mul_pow]
    by_cases hpos : 0 < lam
    · obtain ⟨s, hzero, hsum⟩ := exists_finset_sum_dyadicPartitionCutoff hpos
      have hle1 : ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) ≤ 1 := by
        rw [← hsum]
        calc ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam)
          _ = ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) ∩ s,
                dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) :=
            (Finset.sum_subset Finset.inter_subset_left fun j hj1 hj2 ↦
              hzero j fun hjs ↦ hj2 (Finset.mem_inter.mpr ⟨hj1, hjs⟩)).symm
          _ ≤ ∑ j ∈ s, dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun _ _ _ ↦ dyadicPartitionCutoff_nonneg _
      have hnn : 0 ≤ ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) :=
        Finset.sum_nonneg fun _ _ ↦ dyadicPartitionCutoff_nonneg _
      have habs : |(∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam)) - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq1 : |(∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam)) - 1| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg ((∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam)) - 1)]
      have hG2 : ‖G lam‖ ^ 2 ≤ ‖G‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (G.norm_coe_le_norm lam) 2
      nlinarith [sq_nonneg ‖G lam‖]
    · rw [spectralPosSymbol_eq_zero_of_nonpos E m (not_lt.mp hpos), norm_zero,
        zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
  · by_cases hpos : 0 < lam
    · obtain ⟨s, hzero, hsum⟩ := exists_finset_sum_dyadicPartitionCutoff hpos
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (s.sup Int.natAbs)] with K hK
      have hsub : s ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := fun j hj ↦ by
        have := (Finset.le_sup (f := Int.natAbs) hj).trans hK; rw [Finset.mem_Icc]; omega
      rw [show ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) = 1 from
        hsum ▸ (Finset.sum_subset hsub fun j _ hj ↦ hzero j hj).symm]
      simp
    · simp [G, spectralPosSymbol_eq_zero_of_nonpos E m (not_lt.mp hpos)]

/-- Smooth compactly supported dyadic approximation `g_k` supported in `[2^{j-1}, 2^{j+1}]` with
contracting Sobolev norm and strong `L²(μ)` convergence `g_k(A) v → (η(2^{-j} ·) m)(A) v`. -/
private theorem exists_mollified_dyadic_approx_tendsto_L2
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ C_P β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β)
    {m : ℝ → ℂ} (hm : Measurable m) (hS : HasScaleSobolevBound dyadicPartitionCutoff q β m)
    (j : ℤ) (v : Lp ℂ 2 μ) :
    ∃ g : ℕ → BoundedBorelFunction ℝ,
      (∀ k lam, lam ∉ Icc ((2 : ℝ) ^ j / 2) (2 * (2 : ℝ) ^ j) → g k lam = 0) ∧
      (∀ k, besselPotentialNorm q β (fun u : ℝ ↦ g k ((2 : ℝ) ^ j * u)) ≤
        scaleSobolevNorm dyadicPartitionCutoff q β m) ∧
      Tendsto (fun k : ℕ ↦ E.integral (g k) v) atTop
        (𝓝 (E.integral (dyadicCutoffBorel j * spectralPosSymbol E m) v)) := by
  have hq1 : 1 ≤ q := le_trans one_le_two hP.1
  obtain ⟨C_S, hCS, hschur⟩ := exists_norm_integral_le_besselPotentialNorm hD hUG hK hCK hP hβ
  obtain ⟨C_2, _, hglob⟩ :=
    exists_spectralEssSupOnPos_and_norm_spectralMultiplierOnPos_le hD hUG hK hCK hP hβ
  have hfin_ess : spectralEssSupOnPos E m < ⊤ :=
    (hglob hm hS).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.2)
  set R : ℝ := (2 : ℝ) ^ j
  have hR : 0 < R := zpow_pos two_pos j
  set M_e : ℝ≥0∞ := scaleSobolevNorm dyadicPartitionCutoff q β m
  set M : ℝ := M_e.toReal
  set fj : ℝ → ℂ := fun u ↦ (dyadicPartitionCutoff u : ℂ) * m (R * u)
  have hfj_le : besselPotentialNorm q β fj ≤ M_e :=
    besselPotentialNorm_le_scaleSobolevNorm dyadicPartitionCutoff q β m hR
  have hfj_supp : ∀ u : ℝ, u ∉ Icc (11 / 20 : ℝ) (39 / 20) → fj u = 0 := fun u hu ↦ by
    have h0 : dyadicPartitionCutoff u = 0 := by
      by_contra hne
      exact hu (tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne))
    simp [fj, h0]
  obtain ⟨uk, huk_supp, huk_sob, huk_ae⟩ :=
    exists_mollified_approx_supported_Icc hq1 β hfj_supp (hfj_le.trans_lt hS.2)
  let gk : ℕ → BoundedBorelFunction ℝ := fun k ↦
    BoundedBorelFunction.ofFunction (fun lam : ℝ ↦ (uk k) (lam / R))
      ((uk k).measurable.comp (measurable_div_const R))
      ⟨‖uk k‖, norm_nonneg _, fun lam ↦ (uk k).norm_coe_le_norm (lam / R)⟩
  have hgk_apply : ∀ k lam, gk k lam = (uk k) (lam / R) := fun k lam ↦
    BoundedBorelFunction.ofFunction_apply _ _ _ lam
  have hgk_supp : ∀ k lam, lam ∉ Icc (R / 2) (2 * R) → gk k lam = 0 := fun k lam hlam ↦ by
    rw [hgk_apply]
    exact huk_supp k (lam / R) fun hmem ↦ hlam
      ⟨by linarith [(le_div_iff₀ hR).mp hmem.1], by linarith [(div_le_iff₀ hR).mp hmem.2]⟩
  have hgk_sob : ∀ k : ℕ, besselPotentialNorm q β (fun u : ℝ ↦ gk k (R * u)) ≤ M_e := fun k ↦ by
    rw [show (fun u : ℝ ↦ gk k (R * u)) = (uk k : ℝ → ℂ) by
      ext u; rw [hgk_apply, mul_div_cancel_left₀ u hR.ne']]
    exact (huk_sob k).trans hfj_le
  have hgk_ae_E : ∀ k : ℕ, ∀ᶠ lam in E.ae, ‖gk k lam‖ ≤ C_S * M := fun k ↦
    ae_norm_le_of_norm_integral_le E (gk k) (mul_nonneg hCS.le ENNReal.toReal_nonneg) <|
      (hschur hR (gk k) (hgk_supp k) ((hgk_sob k).trans_lt hS.2)).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hS.2.ne (hgk_sob k)) hCS.le)
  set S_bad : Set ℝ := {lam : ℝ | 0 < lam ∧
    ¬Tendsto (fun k ↦ gk k lam) atTop
      (𝓝 ((dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam))}
  have hbad_vol : volume S_bad = 0 := by
    have hsub : S_bad ⊆ (fun lam : ℝ ↦ R⁻¹ * lam) ⁻¹'
        {u : ℝ | ¬Tendsto (fun k ↦ (uk k : ℝ → ℂ) u) atTop (𝓝 (fj u))} := by
      rintro lam ⟨_, hnot⟩ htend; apply hnot
      have h1 : ∀ k, gk k lam = (uk k : ℝ → ℂ) (R⁻¹ * lam) := fun k ↦ by
        rw [hgk_apply, div_eq_inv_mul]
      have h2 : fj (R⁻¹ * lam) = (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam := by
        dsimp [fj, R]; rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, zpow_neg]
      simpa only [h1, h2] using htend
    refine measure_mono_null hsub ?_
    rw [Real.volume_preimage_mul_left (inv_ne_zero hR.ne'), ae_iff.mp huk_ae, mul_zero]
  have hS_meas : MeasurableSet S_bad := by
    have hfn_m : ∀ k, Measurable (fun lam : ℝ ↦
        ‖gk k lam - (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖) := fun k ↦
      ((gk k).measurable.sub ((Complex.continuous_ofReal.measurable.comp
        (dyadicPartitionCutoff_contDiff.continuous.measurable.comp
          (measurable_const_mul _))).mul hm)).norm
    have heq_bad : S_bad = Ioi 0 ∩ ⋃ (n : ℕ), ⋂ (N : ℕ), ⋃ (k ≥ N),
        {lam : ℝ | 1 / ((n : ℝ) + 1) ≤
          ‖gk k lam - (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖} := by
      ext lam
      simp only [S_bad, mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_iUnion, mem_iInter,
        Metric.tendsto_atTop, dist_eq_norm]
      refine and_congr_right fun _ ↦ ?_; push Not; constructor
      · rintro ⟨ε, hε, hex⟩; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        refine ⟨n, fun N ↦ ?_⟩
        obtain ⟨k, hk, hge⟩ := hex N
        exact ⟨k, hk, le_trans (by exact_mod_cast hn.le) hge⟩
      · rintro ⟨n, hall⟩
        exact ⟨1 / ((n : ℝ) + 1), by positivity, fun N ↦ let ⟨k, hk, hge⟩ := hall N; ⟨k, hk, hge⟩⟩
    rw [heq_bad]
    exact measurableSet_Ioi.inter (MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun N ↦
      MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_le measurable_const (hfn_m k))
  have hconv_E : ∀ᶠ lam in E.ae, 0 < lam →
      Tendsto (fun k ↦ gk k lam) atTop
        (𝓝 ((dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam)) := by
    have hm_compl := (E.proj_eq_zero_iff_compl_mem_ae S_bad hS_meas).mp
      (hP.proj_eq_zero_of_volume_eq_zero hD hUG hK hS_meas (fun _ hx ↦ hx.1) hbad_vol)
    filter_upwards [hm_compl] with lam hlam hpos
    by_contra hnot; exact hlam ⟨hpos, hnot⟩
  refine ⟨gk, hgk_supp, hgk_sob, ?_⟩
  set target : BoundedBorelFunction ℝ := dyadicCutoffBorel j * spectralPosSymbol E m
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_tendsto_sq_zero (fun _ ↦ norm_nonneg _) ?_
  have heq : ∀ k : ℕ, ‖E.integral (gk k) v - E.integral target v‖ ^ 2 =
      ∫ lam : ℝ, ‖gk k lam - target lam‖ ^ 2 ∂(E.diag v) := fun k ↦ by
    rw [← sub_apply, ← map_sub, E.norm_sq_integral_apply]; rfl
  simp_rw [heq]
  have hlim0 : ∫ _ : ℝ, (0 : ℝ) ∂(E.diag v) = 0 := integral_zero _ _
  rw [← hlim0]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (C_S * M + ‖target‖) ^ 2)
    (fun k ↦ (((gk k).measurable.sub target.measurable).norm.pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun k ↦ ?_) ?_
  · filter_upwards [E.ae_diag_of_ae v (hgk_ae_E k)] with lam hlam
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add hlam (target.norm_coe_le_norm lam))) 2
  · filter_upwards [E.ae_diag_of_ae v hconv_E,
      E.ae_diag_of_ae v (spectralPosSymbol_ae_eq E hm hfin_ess)] with lam hconv hsym
    by_cases hpos : 0 < lam
    · simp only [target, BoundedBorelFunction.mul_apply, dyadicCutoffBorel_apply, hsym, hpos,
        ↓reduceIte]
      simpa [sub_self] using (((hconv hpos).sub (tendsto_const_nhds
        (x := (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam))).norm).pow 2
    · have h0k : ∀ k : ℕ, gk k lam = 0 := fun k ↦
        hgk_supp k lam fun hmem ↦ hpos (by linarith [hR, hmem.1])
      simp [h0k, target, BoundedBorelFunction.mul_apply, hsym, hpos]

end SpectralHelpers

/-! ### 3. Uniform `(μ, ω)`-Atom `H¹(A)` Bound -/

section AtomBound

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Interior `2B` bound for `heatMaximalOp μ P (m(A) a)` on a `(μ, ω)`-atom supported in `B`:
combines `heatMaximalOp ≤ C_m · M`, Cauchy–Schwarz on `2B`, doubling of `μ(2B)`, and `L²`
boundedness of `M` and `m(A)`. -/
private theorem exists_setLIntegral_heatMaximalOp_ball_two_le
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₂ c₂ C_P β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C_in > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ {a : Y → ℂ} (ha : IsWeightedHardyAtom μ ω a) {y₀ : Y} {r : ℝ},
        0 < r → 0 < μ (ball y₀ r) → μ (ball y₀ r) < ⊤ →
        (∀ x, x ∉ ball y₀ r → a x = 0) →
        eLpNorm a ∞ μ ≤ (μ (ball y₀ r))⁻¹ →
        ∫⁻ x in ball y₀ (2 * r),
            heatMaximalOp μ P (spectralMultiplierOnPos E m (ha.memLp_two.toLp a) : Y → ℂ) x ∂μ ≤
          ENNReal.ofReal C_in * scaleSobolevNorm dyadicPartitionCutoff q β m := by
  obtain ⟨C_m, hCm, hdom⟩ := hUG.heatMaximalOp_le_maximalFunction hD
  obtain ⟨C_2, hC2, hspec⟩ :=
    exists_spectralEssSupOnPos_and_norm_spectralMultiplierOnPos_le hD hUG hK hCK hP hβ
  have hdbl := hD.isDoublingMeasureWith
  set D₀ : ℝ≥0 := (Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2
  have hCd2_pos : 0 < C_d * (2 : ℝ) ^ d := mul_pos hD.const_pos (Real.rpow_pos_of_pos two_pos d)
  have hD₀_pos : 0 < (D₀ : ℝ) := by
    change 0 < (max (C_d * (2 : ℝ) ^ d) 0) ^ 2; rw [max_eq_left hCd2_pos.le]; positivity
  set K_hl : ℝ := (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (D₀ : ℝ) ^ 3
  have hKhl_pos : 0 < K_hl := by positivity
  set C_in : ℝ := C_m * Real.sqrt (C_d * (2 : ℝ) ^ d) * Real.sqrt K_hl * C_2
  refine ⟨C_in, by positivity,
    fun {m} hm hS {a} ha {y₀} {r} hr hB_pos hB_lt hsupp hinf ↦ ?_⟩
  set M_e : ℝ≥0∞ := scaleSobolevNorm dyadicPartitionCutoff q β m
  set aLp : Lp ℂ 2 μ := ha.memLp_two.toLp a
  set gLp : Lp ℂ 2 μ := spectralMultiplierOnPos E m aLp
  have hM_meas : Measurable (TauCeti.maximalFunction μ (gLp : Y → ℂ)) :=
    hdbl.measurable_maximalFunction (Lp.aestronglyMeasurable gLp).eNorm
  have hcs : ∫⁻ x in ball y₀ (2 * r), TauCeti.maximalFunction μ (gLp : Y → ℂ) x ∂μ ≤
      (μ (ball y₀ (2 * r))) ^ (1 / 2 : ℝ) *
        (∫⁻ x in ball y₀ (2 * r), TauCeti.maximalFunction μ (gLp : Y → ℂ) x ^ (2 : ℝ) ∂μ) ^
          (1 / 2 : ℝ) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := μ.restrict (ball y₀ (2 * r)))
      Real.HolderConjugate.two_two (f := fun _ ↦ (1 : ℝ≥0∞)) aemeasurable_const hM_meas.aemeasurable
    simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, setLIntegral_one] using h1
  have hvol2 : (μ (ball y₀ (2 * r))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (C_d * (2 : ℝ) ^ d)) * (μ (ball y₀ r)) ^ (1 / 2 : ℝ) := by
    calc (μ (ball y₀ (2 * r))) ^ (1 / 2 : ℝ)
      _ ≤ (ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball y₀ r)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hD.measure_ball_mul_le y₀ hr one_le_two) (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (C_d * (2 : ℝ) ^ d)) * (μ (ball y₀ r)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow,
          ENNReal.ofReal_rpow_of_pos hCd2_pos]
  have hL2_hl : (∫⁻ x in ball y₀ (2 * r),
        TauCeti.maximalFunction μ (gLp : Y → ℂ) x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt K_hl) * eLpNorm (gLp : Y → ℂ) 2 μ := by
    have hhl := hdbl.lintegral_rpow_maximalFunction_le (Lp.aestronglyMeasurable gLp).aemeasurable
      (p := 2) one_lt_two
    have hK_eq : ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (D₀ : ℝ≥0∞) ^ 3 =
        ENNReal.ofReal K_hl := by
      rw [show (D₀ : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((D₀ : ℝ) ^ 3) by
        rw [ENNReal.ofReal_pow D₀.coe_nonneg, ENNReal.ofReal_coe_nnreal],
        ← ENNReal.ofReal_mul (by positivity)]
    have hnorm_eq : (∫⁻ x, ‖(gLp : Y → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        eLpNorm (gLp : Y → ℂ) 2 μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable gLp)]
      simp only [ENNReal.toReal_ofNat, one_div]
    calc (∫⁻ x in ball y₀ (2 * r),
            TauCeti.maximalFunction μ (gLp : Y → ℂ) x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      _ ≤ (ENNReal.ofReal K_hl * ∫⁻ x, ‖(gLp : Y → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
        rw [← hK_eq]
        exact ENNReal.rpow_le_rpow ((setLIntegral_le_lintegral _ _).trans hhl) (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt K_hl) * eLpNorm (gLp : Y → ℂ) 2 μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow,
          ENNReal.ofReal_rpow_of_pos hKhl_pos, hnorm_eq]
  have hL2_op : eLpNorm (gLp : Y → ℂ) 2 μ ≤
      ENNReal.ofReal C_2 * M_e * ((μ (ball y₀ r))⁻¹) ^ (1 / 2 : ℝ) := by
    have hop_bd : ‖gLp‖ ≤ C_2 * M_e.toReal * ‖aLp‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hspec hm hS).2 (norm_nonneg _))
    calc eLpNorm (gLp : Y → ℂ) 2 μ
      _ = ENNReal.ofReal ‖gLp‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top gLp).ne]
      _ ≤ ENNReal.ofReal (C_2 * M_e.toReal * ‖aLp‖) := ENNReal.ofReal_le_ofReal hop_bd
      _ = ENNReal.ofReal C_2 * M_e * eLpNorm a 2 μ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC2.le,
          ENNReal.ofReal_toReal hS.2.ne, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top aLp).ne,
          eLpNorm_congr_ae (MemLp.coeFn_toLp ha.memLp_two)]
      _ ≤ ENNReal.ofReal C_2 * M_e * ((μ (ball y₀ r))⁻¹) ^ (1 / 2 : ℝ) :=
        mul_le_mul_right (ha.eLpNorm_two_le hB_pos hB_lt hsupp hinf) _
  have hcancel : (μ (ball y₀ r)) ^ (1 / 2 : ℝ) * ((μ (ball y₀ r))⁻¹) ^ (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_inv_cancel hB_pos.ne' hB_lt.ne, ENNReal.one_rpow]
  calc ∫⁻ x in ball y₀ (2 * r), heatMaximalOp μ P (gLp : Y → ℂ) x ∂μ
    _ ≤ ENNReal.ofReal C_m * ∫⁻ x in ball y₀ (2 * r),
          TauCeti.maximalFunction μ (gLp : Y → ℂ) x ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun x ↦ hdom (gLp : Y → ℂ) x
    _ ≤ ENNReal.ofReal C_m * ((ENNReal.ofReal (Real.sqrt (C_d * (2 : ℝ) ^ d)) *
          (μ (ball y₀ r)) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (Real.sqrt K_hl) *
            (ENNReal.ofReal C_2 * M_e * ((μ (ball y₀ r))⁻¹) ^ (1 / 2 : ℝ)))) :=
      mul_le_mul_right (hcs.trans (mul_le_mul hvol2 (hL2_hl.trans (mul_le_mul_right hL2_op _))
        zero_le zero_le)) _
    _ = ENNReal.ofReal C_in * M_e *
          ((μ (ball y₀ r)) ^ (1 / 2 : ℝ) * ((μ (ball y₀ r))⁻¹) ^ (1 / 2 : ℝ)) := by
      dsimp only [C_in]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      ring
    _ = ENNReal.ofReal C_in * M_e := by rw [hcancel, mul_one]

/-- Everywhere-pointwise `liminf` domination of `heatMaximalOp` under `L²(μ)` convergence. -/
private theorem heatMaximalOp_le_liminf_of_tendsto_L2
    {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    {w : ℕ → Lp ℂ 2 μ} {w₀ : Lp ℂ 2 μ} (hw : Tendsto w atTop (𝓝 w₀))
    {F : ℕ → Y → ℝ≥0∞} (hF : ∀ k x, heatMaximalOp μ P (w k : Y → ℂ) x ≤ F k x) (x : Y) :
    heatMaximalOp μ P (w₀ : Y → ℂ) x ≤ Filter.liminf (fun k ↦ F k x) atTop := by
  refine heatMaximalOp_le fun t ht ↦ ?_
  have hmeas_x : Measurable fun y : Y ↦ P t y x :=
    (hMeas t ht).comp (measurable_id.prodMk measurable_const)
  have heq : ∀ u : Lp ℂ 2 μ, ∫ y, (P t x y : ℂ) * (u : Y → ℂ) y ∂μ =
      ⟪kernelSliceLp μ P t x, u⟫_ℂ := fun u ↦ by
    rw [inner_kernelSliceLp hD hUG ht x hmeas_x]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hSymm t ht x y])
  have htend : Tendsto (fun k ↦ ‖∫ y, (P t x y : ℂ) * (w k : Y → ℂ) y ∂μ‖ₑ) atTop
      (𝓝 ‖∫ y, (P t x y : ℂ) * (w₀ : Y → ℂ) y ∂μ‖ₑ) := by
    simp_rw [heq]
    exact (continuous_eNorm.continuousAt.tendsto).comp
      (((continuous_const.inner (𝕜 := ℂ) continuous_id).continuousAt.tendsto).comp hw)
  rw [← htend.liminf_eq]
  exact Filter.liminf_le_liminf (.of_forall fun k ↦
    (le_heatMaximalOp μ P (w k : Y → ℂ) x ht).trans (hF k x))

/-- Everywhere-pointwise `tsum` domination of `heatMaximalOp` for a symmetric `L²(μ)` series. -/
private theorem heatMaximalOp_le_tsum_of_tendsto_finsetSum_L2
    {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    {v : ℤ → Lp ℂ 2 μ} {w₀ : Lp ℂ 2 μ}
    (hw : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), v j) atTop (𝓝 w₀))
    {G : ℤ → Y → ℝ≥0∞} (hG : ∀ j x, heatMaximalOp μ P (v j : Y → ℂ) x ≤ G j x) (x : Y) :
    heatMaximalOp μ P (w₀ : Y → ℂ) x ≤ ∑' j : ℤ, G j x := by
  refine heatMaximalOp_le fun t ht ↦ ?_
  have hmeas_x : Measurable fun y : Y ↦ P t y x :=
    (hMeas t ht).comp (measurable_id.prodMk measurable_const)
  have heq : ∀ u : Lp ℂ 2 μ, ∫ y, (P t x y : ℂ) * (u : Y → ℂ) y ∂μ =
      ⟪kernelSliceLp μ P t x, u⟫_ℂ := fun u ↦ by
    rw [inner_kernelSliceLp hD hUG ht x hmeas_x]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hSymm t ht x y])
  have htend : Tendsto
      (fun N : ℕ ↦ ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ⟪kernelSliceLp μ P t x, v j⟫_ℂ‖ₑ)
      atTop (𝓝 ‖∫ y, (P t x y : ℂ) * (w₀ : Y → ℂ) y ∂μ‖ₑ) := by
    rw [heq w₀]
    have h1 : Tendsto (fun N : ℕ ↦
        ‖⟪kernelSliceLp μ P t x, ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), v j⟫_ℂ‖ₑ)
        atTop (𝓝 ‖⟪kernelSliceLp μ P t x, w₀⟫_ℂ‖ₑ) :=
      (continuous_eNorm.continuousAt.tendsto).comp
        (((continuous_const.inner (𝕜 := ℂ) continuous_id).continuousAt.tendsto).comp hw)
    exact h1.congr fun N ↦ by simp only [inner_sum (𝕜 := ℂ)]
  refine le_of_tendsto htend (.of_forall fun N ↦ ?_)
  calc ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ⟪kernelSliceLp μ P t x, v j⟫_ℂ‖ₑ
    _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖⟪kernelSliceLp μ P t x, v j⟫_ℂ‖ₑ :=
      eNorm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G j x :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [← heq (v j)]; exact (le_heatMaximalOp μ P (v j : Y → ℂ) x ht).trans (hG j x)
    _ ≤ ∑' j : ℤ, G j x := sum_le_tsum _

/-- Splitting equivalence `ℕ ⊕ ℕ ≃ ℤ` around a threshold `N : ℤ`. -/
private def intSplitEquiv (N : ℤ) : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n ↦ N + (n : ℤ)) (fun n ↦ N - 1 - (n : ℤ))
  invFun j := if N ≤ j then Sum.inl (j - N).toNat else Sum.inr (N - 1 - j).toNat
  left_inv x := by
    cases x with
    | inl n => simp
    | inr n =>
      have hnot : ¬ N ≤ N - 1 - (n : ℤ) := by omega
      simp [hnot]
  right_inv j := by
    by_cases h : N ≤ j
    · simp [h]
    · simp [h]; omega

/-- Choice of dyadic scale index `N : ℤ` with `2^{-N} ≤ r^2 < 2^{-N + 1}` for any `r > 0`. -/
private theorem exists_dyadic_scale_bracket {r : ℝ} (hr : 0 < r) :
    ∃ N : ℤ, (2 : ℝ) ^ (-N) ≤ r ^ 2 ∧ r ^ 2 < (2 : ℝ) ^ (-N + 1) := by
  set k : ℤ := ⌊Real.log (r ^ 2) / Real.log 2⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : ∀ n : ℤ, Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := fun n ↦ by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_intCast]
  refine ⟨-k, ?_, ?_⟩
  · rw [neg_neg, ← hexp k, ← Real.exp_log (sq_pos_of_pos hr)]
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp (Int.floor_le _))
  · rw [neg_neg, ← hexp (k + 1), ← Real.exp_log (sq_pos_of_pos hr)]
    exact Real.exp_lt_exp.mpr (by push_cast; exact (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _))

/-- Evaluation of a geometric series inside `ENNReal.ofReal`. -/
private theorem tsum_ofReal_mul_geometric {c q : ℝ} (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, ENNReal.ofReal (c * q ^ n) = ENNReal.ofReal (c / (1 - q)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left c),
    tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Per-scale high-frequency measurable dominator on `(ball y₀ (2 * r))ᶜ` via
`exists_setLIntegral_iSup_enorm_heatMultiplierKernel_compl_ball_le` and Fatou. -/
private theorem exists_aeMeasurable_dominator_dyadic_high
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₂ c₂ C_P β δ C_1 : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β)
    (hM1 : ∀ {R : ℝ}, 0 < R → ∀ (g : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → g lam = 0) → ∀ (y : Y) {r' : ℝ}, 0 ≤ r' →
        ∫⁻ x in (ball y r')ᶜ, (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R g t.1 x y‖ₑ) ∂μ ≤
          ENNReal.ofReal (C_1 * (1 + r' * Real.sqrt R) ^ (-δ)) *
            besselPotentialNorm q β (fun u : ℝ ↦ g (R * u)))
    {m : ℝ → ℂ} (hm : Measurable m) (hS : HasScaleSobolevBound dyadicPartitionCutoff q β m)
    {a : Y → ℂ} (ha : IsWeightedHardyAtom μ ω a) {y₀ : Y} {r : ℝ}
    (hr : 0 < r) (hB_lt : μ (ball y₀ r) < ⊤) (hsupp : ∀ x, x ∉ ball y₀ r → a x = 0) (j : ℤ) :
    ∃ G : Y → ℝ≥0∞,
      AEMeasurable G (μ.restrict (ball y₀ (2 * r))ᶜ) ∧
      (∀ x : Y, heatMaximalOp μ P
          (E.integral (dyadicCutoffBorel j * spectralPosSymbol E m) (ha.memLp_two.toLp a) : Y → ℂ)
          x ≤ G x) ∧
      ∫⁻ x in (ball y₀ (2 * r))ᶜ, G x ∂μ ≤
        ENNReal.ofReal (C_1 * (1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ)) *
          scaleSobolevNorm dyadicPartitionCutoff q β m := by
  set R : ℝ := (2 : ℝ) ^ j
  have hR : 0 < R := zpow_pos two_pos j
  set aLp : Lp ℂ 2 μ := ha.memLp_two.toLp a
  have hsf : SigmaFinite μ := hD.sigmaFinite_of_ball_ne_top y₀ hr hB_lt.ne
  obtain ⟨gk, hgk_supp, hgk_sob, hgk_tendsto⟩ :=
    exists_mollified_dyadic_approx_tendsto_L2 hD hUG hK hCK hP hβ hm hS j aLp
  let K : ℕ → Y → Y → ℝ≥0∞ := fun k x y ↦
    ⨆ s : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R (gk k) s.1 x y‖ₑ
  let F : ℕ → Y → ℝ≥0∞ := fun k x ↦ ∫⁻ y, K k x y * ‖a y‖ₑ ∂μ
  have hK_meas : ∀ k, Measurable (Function.uncurry (K k)) := fun k ↦
    measurable_iSup_enorm_scaledHeatKernel hD hUG hK hR (multiplierDampSymbol R 1 (gk k))
  have hF_dom : ∀ k x, heatMaximalOp μ P (E.integral (gk k) aLp : Y → ℂ) x ≤ F k x := fun k x ↦ by
    refine heatMaximalOp_le fun t ht ↦ ?_
    have hae_eq : (∫ y, heatMultiplierKernel E P R (gk k) t x y * (aLp : Y → ℂ) y ∂μ) =
        ∫ y, heatMultiplierKernel E P R (gk k) t x y * a y ∂μ :=
      integral_congr_ae ((MemLp.coeFn_toLp ha.memLp_two).mono fun y hy ↦ by dsimp only; rw [hy])
    rw [(integral_kernel_mul_integral_eq_heatMultiplierKernel hD hUG hK hCK hR ht (gk k)
      (hgk_supp k) x).2 aLp, hae_eq]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [eNorm_mul]
    exact mul_le_mul_left
      (le_iSup (fun s : Ioi (0 : ℝ) ↦ ‖heatMultiplierKernel E P R (gk k) s.1 x y‖ₑ) ⟨t, ht⟩) _
  have hprod : ∀ k, AEMeasurable (Function.uncurry fun x y : Y ↦ K k x y * ‖a y‖ₑ)
      ((μ.restrict (ball y₀ (2 * r))ᶜ).prod μ) := fun k ↦
    ((hK_meas k).aemeasurable).mul (ha.integrable.aestronglyMeasurable.eNorm).comp_snd
  have hF_meas : ∀ k, AEMeasurable (F k) (μ.restrict (ball y₀ (2 * r))ᶜ) := fun k ↦
    (hprod k).lintegral_prod_right'
  have hF_int : ∀ k, ∫⁻ x in (ball y₀ (2 * r))ᶜ, F k x ∂μ ≤
      ENNReal.ofReal (C_1 * (1 + r * Real.sqrt R) ^ (-δ)) *
        scaleSobolevNorm dyadicPartitionCutoff q β m := fun k ↦ by
    calc ∫⁻ x in (ball y₀ (2 * r))ᶜ, F k x ∂μ
      _ = ∫⁻ y, (∫⁻ x in (ball y₀ (2 * r))ᶜ, K k x y ∂μ) * ‖a y‖ₑ ∂μ := by
        rw [lintegral_lintegral_swap (hprod k)]
        exact lintegral_congr fun y ↦ lintegral_mul_const' _ _ eNorm_ne_top
      _ ≤ ∫⁻ y, (ENNReal.ofReal (C_1 * (1 + r * Real.sqrt R) ^ (-δ)) *
            scaleSobolevNorm dyadicPartitionCutoff q β m) * ‖a y‖ₑ ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ ball y₀ r
        · have hsub : (ball y₀ (2 * r))ᶜ ⊆ (ball y r)ᶜ := fun x hx hxy ↦ hx <| by
            rw [mem_ball] at hy hxy ⊢; exact (dist_triangle x y y₀).trans_lt (by linarith)
          exact mul_le_mul_left ((lintegral_mono_set hsub).trans
            ((hM1 hR (gk k) (hgk_supp k) y hr.le).trans (mul_le_mul_right (hgk_sob k) _))) _
        · rw [hsupp y hy, eNorm_zero, mul_zero, mul_zero]
      _ ≤ ENNReal.ofReal (C_1 * (1 + r * Real.sqrt R) ^ (-δ)) *
            scaleSobolevNorm dyadicPartitionCutoff q β m := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.2.ne)]
        simpa only [mul_one] using mul_le_mul_right ha.lintegral_enorm_le_one _
  refine ⟨fun x ↦ Filter.liminf (fun k ↦ F k x) atTop, AEMeasurable.liminf hF_meas,
    fun x ↦ heatMaximalOp_le_liminf_of_tendsto_L2 hD hUG hK.1 hK.2.1 hgk_tendsto hF_dom x,
    (lintegral_liminf_le' hF_meas).trans (Filter.liminf_le_of_frequently_le' (.of_forall hF_int))⟩

/-- Per-scale low-frequency measurable dominator on `(ball y₀ (2 * r))ᶜ` via
`exists_setLIntegral_iSup_enorm_heatMultiplierKernel_div_sub_le`, atom cancellation, and Fatou. -/
private theorem exists_aeMeasurable_dominator_dyadic_low
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₂ c₂ C_P β γ C_2' C_ω : ℝ} {q : ℝ≥0∞}
    (hω : IsHarmonicWeight μ P ω) (hCω_pos : 0 < C_ω) (hω_le : ∀ y : Y, ω y ≤ C_ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β)
    (hγ : 0 < γ) (hC2' : 0 < C_2')
    (hM2 : ∀ {R : ℝ}, 0 < R → ∀ (g : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → g lam = 0) →
      ∀ {y z : Y}, dist y z ≤ 1 / Real.sqrt R → ∀ (r' : ℝ),
        ∫⁻ x in (ball y r')ᶜ,
            (⨆ t : Ioi (0 : ℝ),
              ‖heatMultiplierKernel E P R g t.1 x y / (ω y : ℂ) -
                heatMultiplierKernel E P R g t.1 x z / (ω z : ℂ)‖ₑ) ∂μ ≤
          ENNReal.ofReal (C_2' * (Real.sqrt R * dist y z) ^ γ) *
            besselPotentialNorm q β (fun u : ℝ ↦ g (R * u)))
    {m : ℝ → ℂ} (hm : Measurable m) (hS : HasScaleSobolevBound dyadicPartitionCutoff q β m)
    {a : Y → ℂ} (ha : IsWeightedHardyAtom μ ω a) {y₀ : Y} {r : ℝ}
    (hr : 0 < r) (hB_lt : μ (ball y₀ r) < ⊤) (hsupp : ∀ x, x ∉ ball y₀ r → a x = 0)
    {j : ℤ} (hsmall : r ≤ 1 / Real.sqrt ((2 : ℝ) ^ j)) :
    ∃ G : Y → ℝ≥0∞,
      AEMeasurable G (μ.restrict (ball y₀ (2 * r))ᶜ) ∧
      (∀ x : Y, heatMaximalOp μ P
          (E.integral (dyadicCutoffBorel j * spectralPosSymbol E m) (ha.memLp_two.toLp a) : Y → ℂ)
          x ≤ G x) ∧
      ∫⁻ x in (ball y₀ (2 * r))ᶜ, G x ∂μ ≤
        ENNReal.ofReal (C_ω * C_2' * (Real.sqrt ((2 : ℝ) ^ j) * r) ^ γ) *
          scaleSobolevNorm dyadicPartitionCutoff q β m := by
  set R : ℝ := (2 : ℝ) ^ j
  have hR : 0 < R := zpow_pos two_pos j
  set aLp : Lp ℂ 2 μ := ha.memLp_two.toLp a
  have hsf : SigmaFinite μ := hD.sigmaFinite_of_ball_ne_top y₀ hr hB_lt.ne
  obtain ⟨gk, hgk_supp, hgk_sob, hgk_tendsto⟩ :=
    exists_mollified_dyadic_approx_tendsto_L2 hD hUG hK hCK hP hβ hm hS j aLp
  have haω_int : Integrable (fun y : Y ↦ a y * (ω y : ℂ)) μ :=
    (ha.integrable.bdd_mul (c := C_ω)
      (Complex.continuous_ofReal.measurable.comp hω.measurable).aestronglyMeasurable
      (.of_forall fun y ↦ by
        dsimp only [Function.comp_apply]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hω.pos y)]
        exact hω_le y)).congr (.of_forall fun _ ↦ mul_comm _ _)
  let K : ℕ → Y → Y → ℝ≥0∞ := fun k x y ↦
    ⨆ s : Ioi (0 : ℝ),
      ‖heatMultiplierKernel E P R (gk k) s.1 x y / (ω y : ℂ) -
        heatMultiplierKernel E P R (gk k) s.1 x y₀ / (ω y₀ : ℂ)‖ₑ
  let F : ℕ → Y → ℝ≥0∞ := fun k x ↦ ∫⁻ y, K k x y * ‖a y * (ω y : ℂ)‖ₑ ∂μ
  have hK_meas : ∀ k, Measurable (Function.uncurry (K k)) := fun k ↦
    measurable_iSup_enorm_heatMultiplierKernel_div_sub hω.measurable hD hUG hK hR (gk k) y₀
  have hF_dom : ∀ k x, heatMaximalOp μ P (E.integral (gk k) aLp : Y → ℂ) x ≤ F k x := fun k x ↦ by
    refine heatMaximalOp_le fun t ht ↦ ?_
    have hker := integral_kernel_mul_integral_eq_heatMultiplierKernel
      hD hUG hK hCK hR ht (gk k) (hgk_supp k) x
    have hae_eq : (∫ y, heatMultiplierKernel E P R (gk k) t x y * (aLp : Y → ℂ) y ∂μ) =
        ∫ y, heatMultiplierKernel E P R (gk k) t x y * a y ∂μ :=
      integral_congr_ae ((MemLp.coeFn_toLp ha.memLp_two).mono fun y hy ↦ by dsimp only; rw [hy])
    have hint1 : Integrable (fun y : Y ↦ heatMultiplierKernel E P R (gk k) t x y * a y) μ :=
      hker.1.integrable_mul ha.memLp_two
    have hzero2 : ∫ y, (heatMultiplierKernel E P R (gk k) t x y₀ / (ω y₀ : ℂ)) *
        (a y * (ω y : ℂ)) ∂μ = 0 := by
      rw [integral_const_mul, ha.integral_mul_eq_zero, mul_zero]
    have hsub_eq : (∫ y, heatMultiplierKernel E P R (gk k) t x y * a y ∂μ) =
        ∫ y, (heatMultiplierKernel E P R (gk k) t x y / (ω y : ℂ) -
            heatMultiplierKernel E P R (gk k) t x y₀ / (ω y₀ : ℂ)) *
          (a y * (ω y : ℂ)) ∂μ := by
      rw [← sub_zero (∫ y, _ ∂μ), ← hzero2, ← integral_sub hint1 (haω_int.const_mul _)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hω_ne : (ω y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω.pos y).ne'
      field_simp [hω_ne]
    rw [hker.2 aLp, hae_eq, hsub_eq]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [eNorm_mul]
    exact mul_le_mul_left (le_iSup (fun s : Ioi (0 : ℝ) ↦
      ‖heatMultiplierKernel E P R (gk k) s.1 x y / (ω y : ℂ) -
        heatMultiplierKernel E P R (gk k) s.1 x y₀ / (ω y₀ : ℂ)‖ₑ) ⟨t, ht⟩) _
  have hprod : ∀ k, AEMeasurable (Function.uncurry fun x y : Y ↦ K k x y * ‖a y * (ω y : ℂ)‖ₑ)
      ((μ.restrict (ball y₀ (2 * r))ᶜ).prod μ) := fun k ↦
    ((hK_meas k).aemeasurable).mul haω_int.aestronglyMeasurable.eNorm.comp_snd
  have hF_meas : ∀ k, AEMeasurable (F k) (μ.restrict (ball y₀ (2 * r))ᶜ) := fun k ↦
    (hprod k).lintegral_prod_right'
  have haω_L1 : ∫⁻ y, ‖a y * (ω y : ℂ)‖ₑ ∂μ ≤ ENNReal.ofReal C_ω := by
    calc ∫⁻ y, ‖a y * (ω y : ℂ)‖ₑ ∂μ
      _ ≤ ENNReal.ofReal C_ω * ∫⁻ y, ‖a y‖ₑ ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ ?_
        rw [eNorm_mul, mul_comm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hω.pos y)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hω_le y)) _
      _ ≤ ENNReal.ofReal C_ω := by
        simpa only [mul_one] using mul_le_mul_right ha.lintegral_enorm_le_one _
  have hF_int : ∀ k, ∫⁻ x in (ball y₀ (2 * r))ᶜ, F k x ∂μ ≤
      ENNReal.ofReal (C_ω * C_2' * (Real.sqrt R * r) ^ γ) *
        scaleSobolevNorm dyadicPartitionCutoff q β m := fun k ↦ by
    calc ∫⁻ x in (ball y₀ (2 * r))ᶜ, F k x ∂μ
      _ = ∫⁻ y, (∫⁻ x in (ball y₀ (2 * r))ᶜ, K k x y ∂μ) * ‖a y * (ω y : ℂ)‖ₑ ∂μ := by
        rw [lintegral_lintegral_swap (hprod k)]
        exact lintegral_congr fun y ↦ lintegral_mul_const' _ _ eNorm_ne_top
      _ ≤ ∫⁻ y, (ENNReal.ofReal (C_2' * (Real.sqrt R * r) ^ γ) *
            scaleSobolevNorm dyadicPartitionCutoff q β m) * ‖a y * (ω y : ℂ)‖ₑ ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ ball y₀ r
        · have hy_le : dist y y₀ ≤ r := (mem_ball.mp hy).le
          have hpow : (Real.sqrt R * dist y y₀) ^ γ ≤ (Real.sqrt R * r) ^ γ :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hy_le (Real.sqrt_nonneg R)) hγ.le
          exact mul_le_mul_left ((lintegral_mono_set (by simp [ball_zero] :
              (ball y₀ (2 * r))ᶜ ⊆ (ball y 0)ᶜ)).trans <|
            (hM2 hR (gk k) (hgk_supp k) (hy_le.trans hsmall) 0).trans <|
              mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hC2'.le))
                (hgk_sob k) zero_le zero_le) _
        · rw [hsupp y hy, zero_mul, eNorm_zero, mul_zero, mul_zero]
      _ ≤ (ENNReal.ofReal (C_2' * (Real.sqrt R * r) ^ γ) *
            scaleSobolevNorm dyadicPartitionCutoff q β m) * ENNReal.ofReal C_ω := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.2.ne)]
        exact mul_le_mul_right haω_L1 _
      _ = ENNReal.ofReal (C_ω * C_2' * (Real.sqrt R * r) ^ γ) *
            scaleSobolevNorm dyadicPartitionCutoff q β m := by
        rw [mul_comm (ENNReal.ofReal (C_2' * _) * _), ← mul_assoc,
          ← ENNReal.ofReal_mul hCω_pos.le]
        congr 2; ring
  refine ⟨fun x ↦ Filter.liminf (fun k ↦ F k x) atTop, AEMeasurable.liminf hF_meas,
    fun x ↦ heatMaximalOp_le_liminf_of_tendsto_L2 hD hUG hK.1 hK.2.1 hgk_tendsto hF_dom x,
    (lintegral_liminf_le' hF_meas).trans (Filter.liminf_le_of_frequently_le' (.of_forall hF_int))⟩

/-- Exterior `(2B)ᶜ` bound for `heatMaximalOp μ P (m(A) a)` on a `(μ, ω)`-atom supported in `B`:
splits the dyadic partition of `m` at `2^{-N} ≤ r^2 < 2^{-N+1}` and sums the high and low
geometric series. -/
private theorem exists_setLIntegral_heatMaximalOp_compl_ball_two_le
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ C_P β : ℝ} {q : ℝ≥0∞}
    (hω : IsHarmonicWeight μ P ω) (hD : IsPolyDoublingMeasure μ d C_d)
    (hUG : HasUpperGaussianBound μ P C₂ c₂) (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C_out > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ {a : Y → ℂ} (ha : IsWeightedHardyAtom μ ω a) {y₀ : Y} {r : ℝ},
        0 < r → μ (ball y₀ r) < ⊤ → (∀ x, x ∉ ball y₀ r → a x = 0) →
        ∫⁻ x in (ball y₀ (2 * r))ᶜ,
            heatMaximalOp μ P (spectralMultiplierOnPos E m (ha.memLp_two.toLp a) : Y → ℂ) x ∂μ ≤
          ENNReal.ofReal C_out * scaleSobolevNorm dyadicPartitionCutoff q β m := by
  set δ : ℝ := (β - d / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδβ : δ < β - d / 2 := by dsimp [δ]; linarith
  obtain ⟨c_ω, C_ω, hcω, hleω, hωb⟩ := hω.2.1
  have hCω : 0 < C_ω := hcω.trans_le hleω
  obtain ⟨C_1, hC1, hM1⟩ :=
    exists_setLIntegral_iSup_enorm_heatMultiplierKernel_compl_ball_le hD hUG hK hCK hP hδ hδβ
  obtain ⟨γ, C_2', hγ, hC2', hM2⟩ :=
    exists_setLIntegral_iSup_enorm_heatMultiplierKernel_div_sub_le
      hω hD hUG hLG hK hCK hBall hP hβ
  have hq1_lt : (2 : ℝ) ^ (-δ / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq2_lt : (2 : ℝ) ^ (-γ / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hden1 : 0 < 1 - (2 : ℝ) ^ (-δ / 2) := sub_pos.mpr hq1_lt
  have hden2 : 0 < 1 - (2 : ℝ) ^ (-γ / 2) := sub_pos.mpr hq2_lt
  set C_out : ℝ := C_1 / (1 - (2 : ℝ) ^ (-δ / 2)) + C_ω * C_2' / (1 - (2 : ℝ) ^ (-γ / 2))
  refine ⟨C_out, by positivity, fun {m} hm hS {a} ha {y₀} {r} hr hB_lt hsupp ↦ ?_⟩
  set M_e : ℝ≥0∞ := scaleSobolevNorm dyadicPartitionCutoff q β m
  set aLp : Lp ℂ 2 μ := ha.memLp_two.toLp a
  obtain ⟨N, hN_lo, hN_hi⟩ := exists_dyadic_scale_bracket hr
  have hpiece : ∀ j : ℤ, ∃ G : Y → ℝ≥0∞,
      AEMeasurable G (μ.restrict (ball y₀ (2 * r))ᶜ) ∧
      (∀ x : Y, heatMaximalOp μ P
          (E.integral (dyadicCutoffBorel j * spectralPosSymbol E m) aLp : Y → ℂ) x ≤ G x) ∧
      ∫⁻ x in (ball y₀ (2 * r))ᶜ, G x ∂μ ≤
        (if N ≤ j then
          ENNReal.ofReal (C_1 * ((2 : ℝ) ^ (-δ / 2)) ^ (j - N).toNat)
        else
          ENNReal.ofReal (C_ω * C_2' * ((2 : ℝ) ^ (-γ / 2)) ^ (N - 1 - j).toNat)) * M_e := by
    intro j
    by_cases hj : N ≤ j
    · obtain ⟨G, hGm, hGdom, hGint⟩ := exists_aeMeasurable_dominator_dyadic_high
        hD hUG hK hCK hP hβ hM1 hm hS ha hr hB_lt hsupp j
      refine ⟨G, hGm, hGdom, hGint.trans ?_⟩
      simp only [hj, ↓reduceIte]
      set n : ℕ := (j - N).toNat
      have hsq : (2 : ℝ) ^ n ≤ (r * Real.sqrt ((2 : ℝ) ^ j)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (zpow_pos two_pos j).le]
        calc (2 : ℝ) ^ n = (2 : ℝ) ^ (-N) * (2 : ℝ) ^ j := by
              rw [show j = N + (n : ℤ) by dsimp [n]; omega,
                ← zpow_add₀ two_ne_zero, neg_add_cancel_left, zpow_natCast]
          _ ≤ r ^ 2 * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right hN_lo (zpow_pos two_pos j).le
      have hbase : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ 1 + r * Real.sqrt ((2 : ℝ) ^ j) := by
        have h2 := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul two_pos.le, mul_one_div] at h2
        linarith
      have hdec : (1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ) ≤ ((2 : ℝ) ^ (-δ / 2)) ^ n := by
        calc (1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ)
          _ ≤ ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ (-δ) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos two_pos _) hbase (by linarith)
          _ = ((2 : ℝ) ^ (-δ / 2)) ^ n := by
            rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
            congr 1; ring
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdec hC1.le)) _
    · set n : ℕ := (N - 1 - j).toNat
      have hsq : (Real.sqrt ((2 : ℝ) ^ j) * r) ^ 2 ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [mul_pow, Real.sq_sqrt (zpow_pos two_pos j).le]
        calc (2 : ℝ) ^ j * r ^ 2
          _ ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (-N + 1) :=
            mul_le_mul_of_nonneg_left hN_hi.le (zpow_pos two_pos j).le
          _ = (2 : ℝ) ^ (-(n : ℤ)) := by
            rw [← zpow_add₀ two_ne_zero]; congr 1; dsimp [n]; omega
      have hbase : Real.sqrt ((2 : ℝ) ^ j) * r ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
        have h2 := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow ((2 : ℝ) ^ (-(n : ℤ))),
          ← Real.rpow_intCast 2 (-(n : ℤ)), ← Real.rpow_mul two_pos.le] at h2
        simpa only [Int.cast_neg, Int.cast_natCast, mul_one_div] using h2
      have hsmall : r ≤ 1 / Real.sqrt ((2 : ℝ) ^ j) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (zpow_pos two_pos j)), mul_comm]
        exact hbase.trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      obtain ⟨G, hGm, hGdom, hGint⟩ := exists_aeMeasurable_dominator_dyadic_low
        hω hCω (fun y ↦ (hωb y).2) hD hUG hK hCK hP hβ hγ hC2' hM2 hm hS ha hr hB_lt hsupp hsmall
      refine ⟨G, hGm, hGdom, hGint.trans ?_⟩
      simp only [hj, ↓reduceIte]
      have hdec : (Real.sqrt ((2 : ℝ) ^ j) * r) ^ γ ≤ ((2 : ℝ) ^ (-γ / 2)) ^ n := by
        calc (Real.sqrt ((2 : ℝ) ^ j) * r) ^ γ
          _ ≤ ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ γ :=
            Real.rpow_le_rpow (by positivity) hbase hγ.le
          _ = ((2 : ℝ) ^ (-γ / 2)) ^ n := by
            rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
            congr 1; ring
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hdec (mul_pos hCω hC2').le)) _
  choose G hG_meas hG_dom hG_int using hpiece
  have hsum_L2 := tendsto_finsetSum_dyadic_spectralMultiplierOnPos E m aLp
  calc ∫⁻ x in (ball y₀ (2 * r))ᶜ,
        heatMaximalOp μ P (spectralMultiplierOnPos E m aLp : Y → ℂ) x ∂μ
    _ ≤ ∫⁻ x in (ball y₀ (2 * r))ᶜ, (∑' j : ℤ, G j x) ∂μ :=
      lintegral_mono fun x ↦
        heatMaximalOp_le_tsum_of_tendsto_finsetSum_L2 hD hUG hK.1 hK.2.1 hsum_L2 hG_dom x
    _ = ∑' j : ℤ, ∫⁻ x in (ball y₀ (2 * r))ᶜ, G j x ∂μ := lintegral_tsum hG_meas
    _ ≤ (∑' j : ℤ, if N ≤ j then
          ENNReal.ofReal (C_1 * ((2 : ℝ) ^ (-δ / 2)) ^ (j - N).toNat)
        else
          ENNReal.ofReal (C_ω * C_2' * ((2 : ℝ) ^ (-γ / 2)) ^ (N - 1 - j).toNat)) * M_e := by
      rw [← ENNReal.tsum_mul_right]; exact tsum_le_tsum hG_int
    _ = ((∑' n : ℕ, ENNReal.ofReal (C_1 * ((2 : ℝ) ^ (-δ / 2)) ^ n)) +
          (∑' n : ℕ, ENNReal.ofReal (C_ω * C_2' * ((2 : ℝ) ^ (-γ / 2)) ^ n))) * M_e := by
      congr 1
      rw [← Equiv.tsum_eq (intSplitEquiv N),
        CompleteLattice.summable.tsum_sum CompleteLattice.summable]
      congr 1
      · refine tsum_congr fun n ↦ ?_
        have hge : N ≤ N + (n : ℤ) := by omega
        simp [intSplitEquiv, hge]
      · refine tsum_congr fun n ↦ ?_
        have hnot : ¬ N ≤ N - 1 - (n : ℤ) := by omega
        simp [intSplitEquiv, hnot]
    _ = ENNReal.ofReal C_out * M_e := by
      rw [tsum_ofReal_mul_geometric hC1.le (Real.rpow_nonneg two_pos.le _) hq1_lt,
        tsum_ofReal_mul_geometric (mul_pos hCω hC2').le (Real.rpow_nonneg two_pos.le _) hq2_lt,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Uniform `(μ, ω)`-atom bound for spectral multipliers**:
under `(D)`, `(UG)`, `(LG)`, `IsSemigroupKernel`, `HasChapmanKolmogorov`, positive finite ball
volumes, an `A`-harmonic weight `ω`, `(P_q)`, and `β > d / 2`, there exists `C > 0` such that
for every measurable `m` satisfying `HasScaleSobolevBound dyadicPartitionCutoff q β m` and every
`(μ, ω)`-atom `a`, the image `m(A) a` belongs to `H¹(A)` (in particular is integrable) and satisfies
`eSemigroupHardyNorm μ P (m(A) a) ≤ ENNReal.ofReal C * scaleSobolevNorm η q β m`. -/
theorem exists_eSemigroupHardyNorm_spectralMultiplierOnPos_atom_le
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ C_P β : ℝ} {q : ℝ≥0∞}
    (hω : IsHarmonicWeight μ P ω) (hD : IsPolyDoublingMeasure μ d C_d)
    (hUG : HasUpperGaussianBound μ P C₂ c₂) (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ {a : Y → ℂ} (ha : IsWeightedHardyAtom μ ω a),
        MemSemigroupHardy μ P (spectralMultiplierOnPos E m (ha.memLp_two.toLp a) : Y → ℂ) ∧
        eSemigroupHardyNorm μ P (spectralMultiplierOnPos E m (ha.memLp_two.toLp a) : Y → ℂ) ≤
          ENNReal.ofReal C * scaleSobolevNorm dyadicPartitionCutoff q β m := by
  obtain ⟨C_in, hCin, hin⟩ :=
    exists_setLIntegral_heatMaximalOp_ball_two_le (ω := ω) hD hUG hK hCK hP hβ
  obtain ⟨C_out, hCout, hout⟩ :=
    exists_setLIntegral_heatMaximalOp_compl_ball_two_le hω hD hUG hLG hK hCK hBall hP hβ
  refine ⟨C_in + C_out, add_pos hCin hCout, fun {m} hm hS {a} ha ↦ ?_⟩
  have ⟨_, y₀, r, hr, hB_pos, hB_lt, hsupp, hinf, _⟩ := ha
  have hbound : eSemigroupHardyNorm μ P
      (spectralMultiplierOnPos E m (ha.memLp_two.toLp a) : Y → ℂ) ≤
      ENNReal.ofReal (C_in + C_out) * scaleSobolevNorm dyadicPartitionCutoff q β m := by
    rw [eSemigroupHardyNorm_def,
      ← lintegral_add_compl _ (measurableSet_ball (x := y₀) (ε := 2 * r))]
    calc (∫⁻ x in ball y₀ (2 * r),
            heatMaximalOp μ P (spectralMultiplierOnPos E m (ha.memLp_two.toLp a) : Y → ℂ) x ∂μ) +
          (∫⁻ x in (ball y₀ (2 * r))ᶜ,
            heatMaximalOp μ P (spectralMultiplierOnPos E m (ha.memLp_two.toLp a) : Y → ℂ) x ∂μ)
      _ ≤ ENNReal.ofReal C_in * scaleSobolevNorm dyadicPartitionCutoff q β m +
            ENNReal.ofReal C_out * scaleSobolevNorm dyadicPartitionCutoff q β m :=
        add_le_add (hin hm hS ha hr hB_pos hB_lt hsupp hinf) (hout hm hS ha hr hB_lt hsupp)
      _ = ENNReal.ofReal (C_in + C_out) * scaleSobolevNorm dyadicPartitionCutoff q β m := by
        rw [← add_mul, ENNReal.ofReal_add hCin.le hCout.le]
  have hlt : eSemigroupHardyNorm μ P
      (spectralMultiplierOnPos E m (ha.memLp_two.toLp a) : Y → ℂ) < ⊤ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.2)
  exact ⟨memSemigroupHardy_spectralMultiplierOnPos_of_lt_top hD hUG hK m _ hlt, hbound⟩

end AtomBound

/-! ### 4. Sharp Spectral Multiplier Theorem on `H¹(A)` -/

section HardyMultiplierTheorem

/-- **Sharp spectral multiplier theorem on semigroup Hardy spaces `H¹(A)`** (Borel-regular form):
on a separable Borel-regular metric measure space `(Y, μ)` with `μ(univ) = ⊤` satisfying `(D)`,
`(UG)`, `(LG)`, `IsSemigroupKernel`, `HasChapmanKolmogorov`, and the Plancherel condition `(P_q)`
(`2 ≤ q ≤ ∞`), for every `β > d / 2` there exists `C > 0` such that every measurable multiplier
`m : ℝ → ℂ` satisfying `(S_q)` maps `H¹(A) ∩ L²(μ)` into `H¹(A)` with
`‖m(A) f‖_{H¹(A)} ≤ C · scaleSobolevNorm η q β m · ‖f‖_{H¹(A)}`. -/
theorem exists_eSemigroupHardyNorm_spectralMultiplierOnPos_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y} [hBR : IsBorelRegularMetricMeasure μ]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ C_P β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁) (hK : IsSemigroupKernel E P)
    (hCK : HasChapmanKolmogorov μ P) (hInf : μ (univ : Set Y) = ⊤)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ {f : Y → ℂ}, MemSemigroupHardy μ P f → (hf2 : MemLp f 2 μ) →
        MemSemigroupHardy μ P (spectralMultiplierOnPos E m (hf2.toLp f) : Y → ℂ) ∧
        eSemigroupHardyNorm μ P (spectralMultiplierOnPos E m (hf2.toLp f) : Y → ℂ) ≤
          ENNReal.ofReal C * scaleSobolevNorm dyadicPartitionCutoff q β m *
            eSemigroupHardyNorm μ P f := by
  have hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤ :=
    fun x _ hr ↦ hBR.ball_pos_and_lt_top x hr
  obtain ⟨ω, hω⟩ := exists_isHarmonicWeight hD hUG hLG hK.1 hK.2.1 hCK hBall
  obtain ⟨C_at, hCat, hatom⟩ :=
    exists_eSemigroupHardyNorm_spectralMultiplierOnPos_atom_le hω hD hUG hLG hK hCK hBall hP hβ
  obtain ⟨C_ext, hCext, hext⟩ :=
    eSemigroupHardyNorm_map_le_of_atoms_integrable hω hD hUG hLG hK.1 hK.2.1 hCK hBall hInf
  obtain ⟨C_2, _, hspec⟩ :=
    exists_spectralEssSupOnPos_and_norm_spectralMultiplierOnPos_le hD hUG hK hCK hP hβ
  refine ⟨C_ext * C_at, mul_pos hCext hCat, fun {m} hm hS {f} hf hf2 ↦ ?_⟩
  set M_e : ℝ≥0∞ := scaleSobolevNorm dyadicPartitionCutoff q β m
  rcases eq_or_ne M_e 0 with hM0 | hMne
  · have hop0 : spectralMultiplierOnPos E m = 0 := norm_le_zero_iff.mp <| by
      simpa only [M_e, hM0, ENNReal.toReal_zero, mul_zero] using (hspec hm hS).2
    have hzero : (spectralMultiplierOnPos E m (hf2.toLp f) : Y → ℂ) =ᵐ[μ] (0 : Y → ℂ) := by
      rw [hop0, zero_apply]; exact Lp.coeFn_zero ℂ 2 μ
    have hhm0 : heatMaximalOp μ P (spectralMultiplierOnPos E m (hf2.toLp f) : Y → ℂ) = 0 := by
      ext x; rw [Pi.zero_apply]
      refine le_antisymm (heatMaximalOp_le fun t _ ↦ ?_) zero_le
      have hint0 : ∫ y, (P t x y : ℂ) *
          (spectralMultiplierOnPos E m (hf2.toLp f) : Y → ℂ) y ∂μ = 0 :=
        (integral_congr_ae (hzero.mono fun y hy ↦ by simp [hy])).trans (integral_zero _ _)
      rw [hint0, eNorm_zero]
    have hnorm0 : eSemigroupHardyNorm μ P
        (spectralMultiplierOnPos E m (hf2.toLp f) : Y → ℂ) = 0 := by
      rw [eSemigroupHardyNorm_def, hhm0]; simp
    exact ⟨memSemigroupHardy_spectralMultiplierOnPos_of_lt_top hD hUG hK m _ (by simp [hnorm0]),
      by simp [hnorm0]⟩
  · have hM_pos : 0 < M_e.toReal := ENNReal.toReal_pos hMne hS.2.ne
    have hCT_eq : ENNReal.ofReal (C_at * M_e.toReal) = ENNReal.ofReal C_at * M_e := by
      rw [ENNReal.ofReal_mul hCat.le, ENNReal.ofReal_toReal hS.2.ne]
    have hbound := hext (spectralMultiplierOnPos E m) (mul_pos hCat hM_pos) (fun a ha ↦ by
      obtain ⟨hmem, hle⟩ := hatom hm hS ha; exact ⟨hmem.integrable, hCT_eq.symm ▸ hle⟩) hf hf2
    rw [show ENNReal.ofReal (C_ext * (C_at * M_e.toReal)) = ENNReal.ofReal (C_ext * C_at) * M_e by
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_pos hCext hCat).le,
        ENNReal.ofReal_toReal hS.2.ne]] at hbound
    exact ⟨memSemigroupHardy_spectralMultiplierOnPos_of_lt_top hD hUG hK m _ <|
      hbound.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.2) hf.2),
      hbound⟩

/-- **Sharp spectral multiplier theorem on semigroup Hardy spaces `H¹(A)`** under the
bijective-ball-volume condition `(Y)` (`HasBijectiveBallVolume μ`):
convenience corollary of `exists_eSemigroupHardyNorm_spectralMultiplierOnPos_le` for any nonempty
separable Borel metric measure space satisfying `HasBijectiveBallVolume μ`. -/
theorem exists_eSemigroupHardyNorm_spectralMultiplierOnPos_le_of_bijectiveBallVolume
    {Y : Type*} [PseudoMetricSpace Y] [Nonempty Y] [TopologicalSpace.SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ C_P β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁) (hK : IsSemigroupKernel E P)
    (hCK : HasChapmanKolmogorov μ P) (hY : HasBijectiveBallVolume μ)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ {f : Y → ℂ}, MemSemigroupHardy μ P f → (hf2 : MemLp f 2 μ) →
        MemSemigroupHardy μ P (spectralMultiplierOnPos E m (hf2.toLp f) : Y → ℂ) ∧
        eSemigroupHardyNorm μ P (spectralMultiplierOnPos E m (hf2.toLp f) : Y → ℂ) ≤
          ENNReal.ofReal C * scaleSobolevNorm dyadicPartitionCutoff q β m *
            eSemigroupHardyNorm μ P f := by
  have hBR : IsBorelRegularMetricMeasure μ :=
    ⟨fun s ↦ ⟨toMeasurable μ s,
      (BorelSpace.measurable_eq (α := Y)) ▸ measurableSet_toMeasurable μ s,
      subset_toMeasurable μ s, measure_toMeasurable s⟩,
      fun x {_} hr ↦ ⟨hY.measure_ball_pos x hr, hY.measure_ball_lt_top x hr⟩⟩
  exact @exists_eSemigroupHardyNorm_spectralMultiplierOnPos_le
    Y _ _ _ _ μ hBR E P d C_d C₁ c₁ C₂ c₂ C_P β q
    hD hUG hLG hK hCK hY.measure_univ_eq_top hP hβ

end HardyMultiplierTheorem

end MeasureTheory

end

