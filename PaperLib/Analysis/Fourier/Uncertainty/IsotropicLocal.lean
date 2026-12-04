module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Isotropic $L^2$ Heisenberg–Pauli–Weyl Uncertainty and Price's Local Uncertainty Inequalities

On a finite-dimensional real inner product space $E$ of dimension
$d = \mathrm{finrank}_{\mathbb{R}} E$ equipped with Borel Lebesgue measure, this module establishes:

1. **Isotropic $L^2$ Heisenberg–Pauli–Weyl uncertainty inequalities** for Mathlib's $L^2$ Fourier
   transform `𝓕`, the angular-frequency Bochner–Plancherel transform
   `Lp.bochnerPlancherelEquiv E ℂ`, and the pointwise `bochnerFourier` integral on $L^1 \cap L^2$.
2. **Price's local uncertainty inequalities** for `Lp.bochnerPlancherelEquiv E ℂ` (and
   `bochnerFourier` on $L^1 \cap L^2$) on `[Nontrivial E]` in both subcritical
   ($0 < \theta < d / 2$) and supercritical ($\theta > d / 2$) regimes.

## Main declarations

* `MeasureTheory.isotropic_heisenberg_uncertainty_L2`,
  `MeasureTheory.isotropic_heisenberg_uncertainty_bochnerPlancherel`,
  `MeasureTheory.isotropic_heisenberg_uncertainty_bochnerFourier`:
  isotropic $d$-dimensional $L^2$ Heisenberg–Pauli–Weyl uncertainty inequalities for `𝓕`,
  `Lp.bochnerPlancherelEquiv E ℂ`, and `bochnerFourier`.
* `MeasureTheory.exists_local_uncertainty_lt_half_dim`,
  `MeasureTheory.exists_local_uncertainty_lt_half_dim_bochnerFourier`:
  Price's local uncertainty inequality in the regime $0 < \theta < d / 2$.
* `MeasureTheory.exists_local_uncertainty_gt_half_dim`,
  `MeasureTheory.exists_local_uncertainty_gt_half_dim_bochnerFourier`:
  Price's local uncertainty inequality in the regime $\theta > d / 2$.
-/

public section
noncomputable section

open MeasureTheory Complex Metric Set Filter
open scoped FourierTransform RealInnerProductSpace Real ENNReal

namespace MeasureTheory

section IsotropicHeisenberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_inner_sq_mul_norm_sq_of_norm_sq {g : E → ℂ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun x : E ↦ ‖x‖ ^ 2 * ‖g x‖ ^ 2) volume) {e : E} (he : ‖e‖ = 1) :
    Integrable (fun x : E ↦ ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) volume := by
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable).mul
      (hg_meas.norm.pow 2)
  · rw [Real.norm_of_nonneg (by positivity)]
    have hcs := abs_real_inner_le_norm x e
    rw [he, mul_one] at hcs
    have hsq : ⟪x, e⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Isotropic $d$-dimensional $L^2$ Heisenberg–Pauli–Weyl uncertainty inequality** for Mathlib's
unitary $L^2$ Fourier transform `𝓕`:
`((finrank ℝ E : ℝ) / (4 * π)) ^ 2 * (∫ x, ‖f x‖ ^ 2) ^ 2 ≤`
`(∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ‖ ^ 2 * ‖(𝓕 f) ξ‖ ^ 2)`. -/
theorem isotropic_heisenberg_uncertainty_L2 (f : Lp ℂ 2 (volume : Measure E))
    (hx : Integrable (fun x : E ↦ ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 *
      ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume) :
    ((Module.finrank ℝ E : ℝ) / (4 * Real.pi)) ^ 2 * (∫ x : E, ‖f x‖ ^ 2) ^ 2 ≤
      (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : E, ‖ξ‖ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ E
  set d : ℕ := Module.finrank ℝ E
  set A : Fin d → ℝ := fun i ↦ ∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2
  set B : Fin d → ℝ :=
    fun i ↦ ∫ ξ : E, ⟪ξ, b i⟫ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2
  have hx_dir (i : Fin d) : Integrable (fun x : E ↦ ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2) volume :=
    integrable_inner_sq_mul_norm_sq_of_norm_sq (Lp.aestronglyMeasurable f) hx (b.orthonormal.1 i)
  have hξ_dir (i : Fin d) : Integrable (fun ξ : E ↦
      ⟪ξ, b i⟫ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
    integrable_inner_sq_mul_norm_sq_of_norm_sq
      (Lp.aestronglyMeasurable (𝓕 f : Lp ℂ 2 (volume : Measure E))) hξ (b.orthonormal.1 i)
  have hA_nn (i : Fin d) : 0 ≤ A i := integral_nonneg fun _ ↦ by positivity
  have hB_nn (i : Fin d) : 0 ≤ B i := integral_nonneg fun _ ↦ by positivity
  have hdir (i : Fin d) :
      1 / (4 * Real.pi) * (∫ x : E, ‖f x‖ ^ 2) ≤ Real.sqrt (A i) * Real.sqrt (B i) := by
    simpa only [A, B, sub_zero] using sqrt_directional_heisenberg_uncertainty_L2
      (b.orthonormal.1 i) 0 0 f (by simpa only [sub_zero] using hx_dir i)
      (by simpa only [sub_zero] using hξ_dir i)
  have hsum_A : ∑ i : Fin d, A i = ∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ hx_dir i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, b.sum_sq_inner_left]
  have hsum_B : ∑ i : Fin d, B i =
      ∫ ξ : E, ‖ξ‖ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ hξ_dir i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, b.sum_sq_inner_left]
  have hsum_le : (d : ℝ) * (1 / (4 * Real.pi) * (∫ x : E, ‖f x‖ ^ 2)) ≤
      ∑ i : Fin d, Real.sqrt (A i) * Real.sqrt (B i) := by
    calc (d : ℝ) * (1 / (4 * Real.pi) * (∫ x : E, ‖f x‖ ^ 2))
        = ∑ _i : Fin d, 1 / (4 * Real.pi) * (∫ x : E, ‖f x‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin d, Real.sqrt (A i) * Real.sqrt (B i) :=
          Finset.sum_le_sum fun i _ ↦ hdir i
  have hcs : (∑ i : Fin d, Real.sqrt (A i) * Real.sqrt (B i)) ^ 2 ≤
      (∑ i : Fin d, A i) * (∑ i : Fin d, B i) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin d ↦ Real.sqrt (A i)) (fun i : Fin d ↦ Real.sqrt (B i))
    refine h.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hA_nn i)
    · refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hB_nn i)
  have hlhs_nn : 0 ≤ (d : ℝ) * (1 / (4 * Real.pi) * (∫ x : E, ‖f x‖ ^ 2)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
  calc ((d : ℝ) / (4 * Real.pi)) ^ 2 * (∫ x : E, ‖f x‖ ^ 2) ^ 2
      = ((d : ℝ) * (1 / (4 * Real.pi) * (∫ x : E, ‖f x‖ ^ 2))) ^ 2 := by ring
    _ ≤ (∑ i : Fin d, Real.sqrt (A i) * Real.sqrt (B i)) ^ 2 :=
        pow_le_pow_left₀ hlhs_nn hsum_le 2
    _ ≤ (∑ i : Fin d, A i) * (∑ i : Fin d, B i) := hcs
    _ = (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
          (∫ ξ : E, ‖ξ‖ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
        rw [hsum_A, hsum_B]

private lemma integrable_norm_sq_fourier_of_bochnerPlancherel (f : Lp ℂ 2 (volume : Measure E))
    (hξ : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 *
      ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2) volume) :
    Integrable (fun η : E ↦ ‖η‖ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) volume ∧
      ∫ ξ : E, ‖ξ‖ ^ 2 * ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 =
        (2 * Real.pi) ^ 2 *
          ∫ η : E, ‖η‖ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2 := by
  set c : ℝ := (2 * Real.pi)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  set d : ℕ := Module.finrank ℝ E
  set Ff : Lp ℂ 2 (volume : Measure E) := 𝓕 f
  have hcoe := Lp.coeFn_dilateLinearIsometryEquiv c hc_ne Ff
  have hboch : (Lp.bochnerPlancherelEquiv E ℂ f) =
      Lp.dilateLinearIsometryEquiv E ℂ c hc_ne Ff := by
    rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    rfl
  have hrew : (fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : E ↦ (c ^ d) * (‖ξ‖ ^ 2 * ‖Ff (c • ξ)‖ ^ 2) := by
    filter_upwards [hcoe] with ξ hξ_eq
    rw [hboch, hξ_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast (|c| ^ ((d : ℝ) / 2)), ← Real.rpow_mul (abs_nonneg c),
      show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by norm_num, Real.rpow_natCast,
      abs_of_pos hc_pos]
    ring
  have h1 : Integrable (fun ξ : E ↦ (c ^ d) * (‖ξ‖ ^ 2 * ‖Ff (c • ξ)‖ ^ 2)) volume :=
    hξ.congr hrew
  have h2 : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖Ff (c • ξ)‖ ^ 2) volume := by
    have hc_d : c ^ d ≠ 0 := pow_ne_zero _ hc_ne
    refine (h1.const_mul (c ^ d)⁻¹).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc_d, one_mul]
  have h3 : Integrable (fun η : E ↦ ‖(2 * Real.pi) • η‖ ^ 2 * ‖Ff η‖ ^ 2) volume := by
    have hcomp := h2.comp_smul (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    refine hcomp.congr (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hint_eta : Integrable (fun η : E ↦ ‖η‖ ^ 2 * ‖Ff η‖ ^ 2) volume := by
    have h4 : Integrable (fun η : E ↦ (2 * Real.pi) ^ 2 * (‖η‖ ^ 2 * ‖Ff η‖ ^ 2)) volume := by
      refine h3.congr (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      ring
    have hpi2 : ((2 * Real.pi) ^ 2)⁻¹ * (2 * Real.pi) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    refine (h4.const_mul ((2 * Real.pi) ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [← mul_assoc, hpi2, one_mul]
  refine ⟨hint_eta, ?_⟩
  have heq1 : ∫ ξ : E, ‖ξ‖ ^ 2 * ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 =
      c ^ d * ∫ ξ : E, ‖ξ‖ ^ 2 * ‖Ff (c • ξ)‖ ^ 2 := by
    rw [integral_congr_ae hrew, integral_const_mul]
  have heq2 : ∫ ξ : E, ‖ξ‖ ^ 2 * ‖Ff (c • ξ)‖ ^ 2 =
      (2 * Real.pi) ^ d * ∫ η : E, (2 * Real.pi) ^ 2 * (‖η‖ ^ 2 * ‖Ff η‖ ^ 2) := by
    have hchg := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun η : E ↦ ‖(2 * Real.pi) • η‖ ^ 2 * ‖Ff η‖ ^ 2) c (hR := hc_pos.le)
    have hlhs : (fun ξ : E ↦ ‖(2 * Real.pi) • (c • ξ)‖ ^ 2 * ‖Ff (c • ξ)‖ ^ 2) =
        fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖Ff (c • ξ)‖ ^ 2 := by
      ext ξ
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hlhs] at hchg
    rw [hchg, smul_eq_mul, show ((2 * Real.pi)⁻¹ ^ d)⁻¹ = (2 * Real.pi) ^ d by
      rw [inv_pow, inv_inv]]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  rw [heq1, heq2, integral_const_mul]
  have hc_mul : c ^ d * (2 * Real.pi) ^ d = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  rw [← mul_assoc, hc_mul, one_mul]

/-- **Isotropic $d$-dimensional $L^2$ Heisenberg–Pauli–Weyl uncertainty inequality** for the
angular-frequency Bochner–Plancherel transform `Lp.bochnerPlancherelEquiv E ℂ`:
`((finrank ℝ E : ℝ) ^ 2 / 4) * (∫ x, ‖f x‖ ^ 2) ^ 2 ≤`
`(∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2)`. -/
theorem isotropic_heisenberg_uncertainty_bochnerPlancherel (f : Lp ℂ 2 (volume : Measure E))
    (hx : Integrable (fun x : E ↦ ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 *
      ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2) volume) :
    ((Module.finrank ℝ E : ℝ) ^ 2 / 4) * (∫ x : E, ‖f x‖ ^ 2) ^ 2 ≤
      (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : E, ‖ξ‖ ^ 2 * ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2) := by
  obtain ⟨hξ_F, hscale⟩ := integrable_norm_sq_fourier_of_bochnerPlancherel f hξ
  have hiso := isotropic_heisenberg_uncertainty_L2 f hx hξ_F
  have hmul := mul_le_mul_of_nonneg_left hiso (show (0 : ℝ) ≤ (2 * Real.pi) ^ 2 by positivity)
  rw [hscale]
  calc ((Module.finrank ℝ E : ℝ) ^ 2 / 4) * (∫ x : E, ‖f x‖ ^ 2) ^ 2
      = (2 * Real.pi) ^ 2 *
          (((Module.finrank ℝ E : ℝ) / (4 * Real.pi)) ^ 2 * (∫ x : E, ‖f x‖ ^ 2) ^ 2) := by
        field_simp
        ring
    _ ≤ (2 * Real.pi) ^ 2 * ((∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
          (∫ η : E, ‖η‖ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2)) := hmul
    _ = (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) * ((2 * Real.pi) ^ 2 *
          ∫ η : E, ‖η‖ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) := by ring

/-- **Isotropic $d$-dimensional $L^1 \cap L^2$ Heisenberg–Pauli–Weyl uncertainty inequality** for
the pointwise angular-frequency Bochner–Fourier transform `bochnerFourier`:
`((finrank ℝ E : ℝ) ^ 2 / 4) * (∫ x, ‖f x‖ ^ 2) ^ 2 ≤`
`(∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ‖ ^ 2 * ‖bochnerFourier f ξ‖ ^ 2)`. -/
theorem isotropic_heisenberg_uncertainty_bochnerFourier {f : E → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hx : Integrable (fun x : E ↦ ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖bochnerFourier f ξ‖ ^ 2) volume) :
    ((Module.finrank ℝ E : ℝ) ^ 2 / 4) * (∫ x : E, ‖f x‖ ^ 2) ^ 2 ≤
      (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : E, ‖ξ‖ ^ 2 * ‖bochnerFourier f ξ‖ ^ 2) := by
  have h1 : ∫ x : E, ‖(hf₂.toLp f) x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  have h2 : ∫ x : E, ‖x‖ ^ 2 * ‖(hf₂.toLp f) x‖ ^ 2 = ∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  have h3 : ∫ ξ : E, ‖ξ‖ ^ 2 * ‖⇑(Lp.bochnerPlancherelEquiv E ℂ (hf₂.toLp f)) ξ‖ ^ 2 =
      ∫ ξ : E, ‖ξ‖ ^ 2 * ‖bochnerFourier f ξ‖ ^ 2 :=
    integral_congr_ae
      ((hf₁.coeFn_bochnerPlancherelEquiv_toLp hf₂).mono fun _ h ↦ by dsimp only; rw [h])
  have hboch := isotropic_heisenberg_uncertainty_bochnerPlancherel (hf₂.toLp f)
    (hx.congr (hf₂.coeFn_toLp.symm.mono fun _ h ↦ by dsimp only; rw [h]))
    (hξ.congr ((hf₁.coeFn_bochnerPlancherelEquiv_toLp hf₂).symm.mono fun _ h ↦ by
      dsimp only; rw [h]))
  rwa [h1, h2, h3] at hboch

end IsotropicHeisenberg

section LocalUncertainty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private lemma integrableOn_norm_rpow_compl_ball {θ R : ℝ}
    (hθ : (Module.finrank ℝ E : ℝ) / 2 < θ) (hR : 0 < R) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ (-(2 * θ))) (Metric.ball (0 : E) R)ᶜ volume := by
  have hlt : -(2 * θ) < -(Module.finrank ℝ E : ℝ) := by linarith
  have hcomp := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
    (s := -(2 * θ)) hR).mpr hlt
  exact hcomp.congr_set_ae
    ((volume.addHaar_closedBall_ae_eq_ball (0 : E) R).symm.compl)

private lemma setIntegral_norm_rpow_compl_ball_le {θ R : ℝ}
    (hθ : (Module.finrank ℝ E : ℝ) / 2 < θ) (hR : 0 < R) :
    ∫ x in (Metric.ball (0 : E) R)ᶜ, ‖x‖ ^ (-(2 * θ)) ≤
      (volume.real (Metric.ball (0 : E) 1) *
          (2 : ℝ) ^ (Module.finrank ℝ E : ℝ) /
            (1 - (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2 * θ))) *
        R ^ ((Module.finrank ℝ E : ℝ) - 2 * θ) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hlt : d < 2 * θ := by linarith
  have htail := (volume : Measure E).setLIntegral_ofReal_norm_rpow_neg_le (s := 2 * θ) hlt hR
  have hq1 : (2 : ℝ) ^ (d - 2 * θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (d - 2 * θ) := sub_pos.mpr hq1
  have hrhs_eq : volume (Metric.ball (0 : E) 1) *
      ENNReal.ofReal ((2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (d - 2 * θ)) * R ^ (d - 2 * θ)) =
      ENNReal.ofReal ((volume.real (Metric.ball (0 : E) 1) * (2 : ℝ) ^ d /
        (1 - (2 : ℝ) ^ (d - 2 * θ))) * R ^ (d - 2 * θ)) := by
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
    congr 1
    ring
  have hint_compl := integrableOn_norm_rpow_compl_ball hθ hR
  have heq_set : (Metric.ball (0 : E) R)ᶜ =ᵐ[volume] {x : E | R < ‖x‖} := by
    have h1 : (Metric.closedBall (0 : E) R)ᶜ = {x : E | R < ‖x‖} := by
      ext x
      simp [Metric.mem_closedBall, dist_zero_right, not_le]
    simpa only [h1] using (volume.addHaar_closedBall_ae_eq_ball (0 : E) R).symm.compl
  have hlint_eq : ∫⁻ x in (Metric.ball (0 : E) R)ᶜ, ENNReal.ofReal (‖x‖ ^ (-(2 * θ))) =
      ∫⁻ x in {x : E | R < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-(2 * θ))) :=
    setLIntegral_congr heq_set
  rw [← hlint_eq, hrhs_eq, ← ofReal_integral_eq_lintegral_ofReal hint_compl
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at htail
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htail

omit [Nontrivial E] in
private lemma setIntegral_norm_rpow_ball_eq {θ R : ℝ}
    (hθ : θ < (Module.finrank ℝ E : ℝ) / 2) (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ (-(2 * θ)) =
      ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
          ((Module.finrank ℝ E : ℝ) - 2 * θ)) *
        R ^ ((Module.finrank ℝ E : ℝ) - 2 * θ) := by
  have hs : -(Module.finrank ℝ E : ℝ) < -(2 * θ) := by linarith
  rw [TauCeti.integral_norm_rpow_ball (E := E) (mu := volume) hs hR]
  ring_nf

omit [Nontrivial E] in
private lemma bochnerFourier_toLp_norm_sq_setIntegral_le {f : E → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (K : Set E) (hK_fin : volume K ≠ ⊤)
    {B : ℝ} (hB : ∫ x : E, ‖f x‖ ≤ B) :
    ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ (hf₂.toLp f)) ξ‖ ^ 2 ≤
      volume.real K * ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * B ^ 2) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hB_nn : 0 ≤ B := (integral_nonneg fun _ ↦ norm_nonneg _).trans hB
  have hpt (ξ : E) : ‖bochnerFourier f ξ‖ ^ 2 ≤ (2 * Real.pi) ^ (-d) * B ^ 2 := by
    have hnorm : ‖bochnerFourier f ξ‖ ≤ (2 * Real.pi) ^ (-d / 2) * B := by
      rw [bochnerFourier_eq_smul_fourier, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hF : ‖𝓕 f ((2 * Real.pi)⁻¹ • ξ)‖ ≤ B :=
        (Real.norm_fourier_le_integral_norm f _).trans hB
      exact mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg (by positivity) _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ (-d / 2)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    push_cast
    ring
  have hF_sq : Integrable (fun ξ : E ↦
      ‖⇑(Lp.bochnerPlancherelEquiv E ℂ (hf₂.toLp f)) ξ‖ ^ 2) volume :=
    (Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ (hf₂.toLp f))).integrable_norm_pow two_ne_zero
  have h_ae : ∀ᵐ ξ ∂(volume.restrict K),
      ‖⇑(Lp.bochnerPlancherelEquiv E ℂ (hf₂.toLp f)) ξ‖ ^ 2 ≤ (2 * Real.pi) ^ (-d) * B ^ 2 := by
    filter_upwards [ae_restrict_of_ae (hf₁.coeFn_bochnerPlancherelEquiv_toLp hf₂)] with ξ hξ
    rw [hξ]
    exact hpt ξ
  have hconst_int : IntegrableOn (fun _ : E ↦ (2 * Real.pi) ^ (-d) * B ^ 2) K volume :=
    integrableOn_const hK_fin
  calc ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ (hf₂.toLp f)) ξ‖ ^ 2
      ≤ ∫ _ in K, (2 * Real.pi) ^ (-d) * B ^ 2 :=
        integral_mono_ae hF_sq.integrableOn hconst_int h_ae
    _ = volume.real K * ((2 * Real.pi) ^ (-d) * B ^ 2) := by
        rw [setIntegral_const, smul_eq_mul]

private lemma integrable_norm_mul_on_ball_of_rpow {f : E → ℂ} {θ R : ℝ}
    (hθ_lt : θ < (Module.finrank ℝ E : ℝ) / 2)
    (hfθ : Integrable (fun x : E ↦ ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) volume)
    (hf_meas : AEStronglyMeasurable f volume) :
    let s : Set E := Metric.ball (0 : E) R
    Integrable (s.indicator f) volume ∧
      ∫ x : E, ‖s.indicator f x‖ ≤
        Real.sqrt (∫ x in s, ‖x‖ ^ (-(2 * θ))) *
          Real.sqrt (∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) := by
  set s : Set E := Metric.ball (0 : E) R
  have hs_meas : MeasurableSet s := measurableSet_ball
  have hpow_int : Integrable (s.indicator (fun x : E ↦ ‖x‖ ^ (-(2 * θ)))) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume)
      (s := -(2 * θ)) (by linarith) (R := R)).integrable_indicator hs_meas
  set u : E → ℝ := s.indicator (fun x : E ↦ ‖x‖ ^ (-θ))
  set v : E → ℝ := s.indicator (fun x : E ↦ ‖x‖ ^ θ * ‖f x‖)
  have hu_mem : MemLp u (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    have hu_meas : AEStronglyMeasurable u volume :=
      ((continuous_norm.measurable.pow_const (-θ)).aestronglyMeasurable).indicator hs_meas
    refine (memLp_two_iff_integrable_sq hu_meas).mpr ?_
    refine hpow_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [u]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg x)]
      congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_pow two_ne_zero]
  have hv_mem : MemLp v (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    have hv_meas : AEStronglyMeasurable v volume :=
      (((continuous_norm.measurable.pow_const θ).aestronglyMeasurable).mul
        hf_meas.norm).indicator hs_meas
    refine (memLp_two_iff_integrable_sq hv_meas).mpr ?_
    refine hfθ.mono' (hv_meas.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [v]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg x)]
      have hexp : θ * ((2 : ℕ) : ℝ) = 2 * θ := by push_cast; ring
      rw [hexp]
    · rw [Set.indicator_of_notMem hx, zero_pow two_ne_zero]
      positivity
  have hprod_int : Integrable (fun x : E ↦ u x * v x) volume :=
    (memLp_one_iff_integrable.mp ((show MemLp u 2 volume by simpa using hu_mem).mul
      (show MemLp v 2 volume by simpa using hv_mem))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hzero : volume ({0} : Set E) = 0 := measure_singleton 0
  have hae_eq : (fun x : E ↦ ‖s.indicator f x‖) =ᵐ[volume] fun x : E ↦ u x * v x := by
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    by_cases hx : x ∈ s
    · simp only [u, v, Set.indicator_of_mem hx]
      rw [← mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    · simp only [u, v, Set.indicator_of_notMem hx, norm_zero, mul_zero]
  have hint_ind : Integrable (s.indicator f) volume :=
    (integrable_norm_iff (hf_meas.indicator hs_meas)).mp (hprod_int.congr hae_eq.symm)
  refine ⟨hint_ind, ?_⟩
  have hhold := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    hu_mem hv_mem
  have h_eq1 : ∫ x : E, ‖s.indicator f x‖ = ∫ x : E, ‖u x‖ * ‖v x‖ := by
    refine integral_congr_ae (hae_eq.mono fun x hx ↦ ?_)
    have hu_nn : 0 ≤ u x := by
      dsimp only [u]; by_cases hx : x ∈ s <;> simp [hx, Real.rpow_nonneg]
    have hv_nn : 0 ≤ v x := by
      dsimp only [v]; by_cases hx : x ∈ s <;> simp [hx, Real.rpow_nonneg, mul_nonneg]
    calc ‖s.indicator f x‖ = u x * v x := hx
      _ = ‖u x‖ * ‖v x‖ := by rw [Real.norm_of_nonneg hu_nn, Real.norm_of_nonneg hv_nn]
  have h_eq2 : ∫ x : E, ‖u x‖ ^ (2 : ℝ) = ∫ x in s, ‖x‖ ^ (-(2 * θ)) := by
    rw [← integral_indicator hs_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [u]
    rw [Real.rpow_two]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg x)]
      congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
  have h_eq3 : ∫ x : E, ‖v x‖ ^ (2 : ℝ) ≤ ∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2 := by
    refine integral_mono
      ((show MemLp v 2 volume by simpa using hv_mem).integrable_norm_pow two_ne_zero |>.congr
        (Filter.Eventually.of_forall fun _ ↦ (Real.rpow_two _).symm))
      hfθ fun x ↦ ?_
    dsimp only [v]
    rw [Real.rpow_two]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
        (norm_nonneg x) _) (norm_nonneg _)), mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg x)]
      have hexp : θ * ((2 : ℕ) : ℝ) = 2 * θ := by push_cast; ring
      rw [hexp]
    · rw [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
      positivity
  rw [h_eq1]
  refine hhold.trans ?_
  rw [one_div, h_eq2]
  have hv_nn : 0 ≤ ∫ x : E, ‖v x‖ ^ (2 : ℝ) := integral_nonneg fun _ ↦ by positivity
  have hu_nn : 0 ≤ (∫ x in s, ‖x‖ ^ (-(2 * θ))) ^ (2⁻¹ : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hrpow_le : (∫ x : E, ‖v x‖ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) ≤
      (∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) ^ (2⁻¹ : ℝ) :=
    Real.rpow_le_rpow hv_nn h_eq3 (by norm_num)
  simpa only [Real.sqrt_eq_rpow, one_div] using mul_le_mul_of_nonneg_left hrpow_le hu_nn

omit [Nontrivial E] in
/-- **Price's local uncertainty inequality (subcritical regime $0 < \theta < d / 2$)** on $L^2$:
for every $0 < \theta < \mathrm{finrank}_{\mathbb{R}} E / 2$, there exists $A > 0$ such that for
every measurable set $K \subseteq E$ of finite measure and every $f \in L^2(E, \mathbb{C})$ with
$\int_E \|x\|^{2\theta} \|f(x)\|^2\,\mathrm{d}x < \infty$,
`∫ ξ in K, ‖(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 ≤`
`A * (volume.real K) ^ (2 * θ / finrank ℝ E) * ∫ x, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2`. -/
theorem exists_local_uncertainty_lt_half_dim {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < (Module.finrank ℝ E : ℝ) / 2) :
    ∃ A > 0, ∀ (K : Set E), MeasurableSet K → volume K ≠ ⊤ →
      ∀ (f : Lp ℂ 2 (volume : Measure E)),
        Integrable (fun x : E ↦ ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) volume →
        ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 ≤
          A * (volume.real K) ^ (2 * θ / (Module.finrank ℝ E : ℝ)) *
            ∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2 := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := by linarith
  have hfin_pos : 0 < Module.finrank ℝ E := Nat.cast_pos.mp hd_pos
  have : Nontrivial E := Module.finrank_pos_iff.mp hfin_pos
  set C₁ : ℝ := d * volume.real (Metric.ball (0 : E) 1) / (d - 2 * θ)
  have hω_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
      measure_ball_lt_top.ne
  have hC₁_pos : 0 < C₁ := div_pos (mul_pos hd_pos hω_pos) (sub_pos.mpr (by linarith))
  refine ⟨2 * ((2 * Real.pi) ^ (-d) * C₁ + 1), by positivity,
    fun K _ hK_fin f hfθ ↦ ?_⟩
  set Mθ : ℝ := ∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2
  have hMθ_nn : 0 ≤ Mθ := integral_nonneg fun _ ↦ by positivity
  by_cases hK0 : volume.real K = 0
  · have hK_null : volume K = 0 :=
      (MeasureTheory.measureReal_eq_zero_iff hK_fin).mp hK0
    rw [Measure.restrict_eq_zero.mpr hK_null, integral_zero_measure]
    positivity
  have hK_pos : 0 < volume.real K := lt_of_le_of_ne measureReal_nonneg (Ne.symm hK0)
  set R : ℝ := (volume.real K) ^ (-(1 / d))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hK_pos _
  set s : Set E := Metric.ball (0 : E) R
  have hs_meas : MeasurableSet s := measurableSet_ball
  set f₁Fun : E → ℂ := s.indicator (f : E → ℂ)
  set f₂Fun : E → ℂ := sᶜ.indicator (f : E → ℂ)
  have hf₁₂ : MemLp f₁Fun 2 volume := (Lp.memLp f).indicator hs_meas.nullMeasurableSet
  have hf₂₂ : MemLp f₂Fun 2 volume := (Lp.memLp f).indicator hs_meas.compl.nullMeasurableSet
  set f₁ : Lp ℂ 2 (volume : Measure E) := hf₁₂.toLp f₁Fun
  set f₂ : Lp ℂ 2 (volume : Measure E) := hf₂₂.toLp f₂Fun
  have hf_split : f = f₁ + f₂ := by
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_add f₁ f₂, hf₁₂.coeFn_toLp, hf₂₂.coeFn_toLp] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]
    by_cases hx : x ∈ s <;> simp [f₁Fun, f₂Fun, hx]
  obtain ⟨hf₁_int, hf₁_L1⟩ :=
    integrable_norm_mul_on_ball_of_rpow hθ_lt hfθ (Lp.aestronglyMeasurable f)
  have hball_val : ∫ x in s, ‖x‖ ^ (-(2 * θ)) = C₁ * R ^ (d - 2 * θ) :=
    setIntegral_norm_rpow_ball_eq hθ_lt hR_pos.le
  have hL1_sq : (∫ x : E, ‖f₁Fun x‖) ^ 2 ≤ C₁ * R ^ (d - 2 * θ) * Mθ := by
    have h1 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hf₁_L1 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      Real.sq_sqrt hMθ_nn, hball_val] at h1
    exact h1
  have hf₁_bound : ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ‖ ^ 2 ≤
      volume.real K * ((2 * Real.pi) ^ (-d) * (C₁ * R ^ (d - 2 * θ) * Mθ)) := by
    have h := bochnerFourier_toLp_norm_sq_setIntegral_le hf₁_int hf₁₂ K hK_fin le_rfl
    have hpow : (∫ x : E, ‖f₁Fun x‖) ^ 2 ≤ C₁ * R ^ (d - 2 * θ) * Mθ := hL1_sq
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
      (Real.rpow_nonneg (by positivity) _)) measureReal_nonneg)
  have hf₂_tail : ∫ x : E, ‖f₂Fun x‖ ^ 2 ≤ R ^ (-(2 * θ)) * Mθ := by
    have h_ae : Integrable (fun x : E ↦ ‖f₂Fun x‖ ^ 2) volume :=
      hf₂₂.integrable_norm_pow two_ne_zero
    have hpt (x : E) : ‖f₂Fun x‖ ^ 2 ≤ R ^ (-(2 * θ)) * (‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) := by
      dsimp only [f₂Fun]
      by_cases hx : x ∈ sᶜ
      · have hx_ge : R ≤ ‖x‖ := by
          simpa only [s, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx
        have hpow_le : ‖x‖ ^ (-(2 * θ)) ≤ R ^ (-(2 * θ)) :=
          Real.rpow_le_rpow_of_nonpos hR_pos hx_ge (by linarith)
        have hpow_eq : R ^ (-(2 * θ)) * ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2 =
            R ^ (-(2 * θ)) * (‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) := by ring
        rw [Set.indicator_of_mem hx]
        have hx_pos : 0 < ‖x‖ := hR_pos.trans_le hx_ge
        calc ‖f x‖ ^ 2 = ‖x‖ ^ (-(2 * θ)) * ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2 := by
              rw [Real.rpow_neg hx_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hx_pos _).ne',
                one_mul]
          _ ≤ R ^ (-(2 * θ)) * ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2 := by gcongr
          _ = R ^ (-(2 * θ)) * (‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) := hpow_eq
      · rw [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
        positivity
    exact (integral_mono h_ae (hfθ.const_mul (R ^ (-(2 * θ)))) hpt).trans_eq
      (integral_const_mul _ _)
  have hf₂_bound : ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2 ≤
      R ^ (-(2 * θ)) * Mθ := by
    have hF₂_sq : Integrable (fun ξ : E ↦
        ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2) volume :=
      (Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ f₂)).integrable_norm_pow two_ne_zero
    calc ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2
        ≤ ∫ ξ : E, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2 :=
          setIntegral_le_integral hF₂_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ‖Lp.bochnerPlancherelEquiv E ℂ f₂‖ ^ 2 := Lp.integral_norm_sq_eq_norm_sq _
      _ = ‖f₂‖ ^ 2 := by rw [Lp.norm_bochnerPlancherelEquiv]
      _ = ∫ x : E, ‖f₂Fun x‖ ^ 2 := hf₂₂.norm_toLp_sq
      _ ≤ R ^ (-(2 * θ)) * Mθ := hf₂_tail
  have hR_exp1 : volume.real K * R ^ (d - 2 * θ) = (volume.real K) ^ (2 * θ / d) := by
    dsimp only [R]
    rw [← Real.rpow_mul hK_pos.le,
      show -(1 / d) * (d - 2 * θ) = 2 * θ / d - 1 by field_simp; ring,
      ← Real.rpow_one_add' hK_pos.le (by
        have hpos : 0 < 2 * θ / d := div_pos (by linarith) hd_pos
        linarith)]
    congr 1; ring
  have hR_exp2 : R ^ (-(2 * θ)) = (volume.real K) ^ (2 * θ / d) := by
    dsimp only [R]
    rw [← Real.rpow_mul hK_pos.le]
    congr 1
    field_simp
  have hF_sq : Integrable (fun ξ : E ↦ ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2) volume :=
    (Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ f)).integrable_norm_pow two_ne_zero
  have hF₁_sq : Integrable (fun ξ : E ↦ ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ‖ ^ 2) volume :=
    (Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ f₁)).integrable_norm_pow two_ne_zero
  have hF₂_sq : Integrable (fun ξ : E ↦ ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2) volume :=
    (Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ f₂)).integrable_norm_pow two_ne_zero
  have hsum_sq : ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 ≤
      2 * (∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ‖ ^ 2) +
        2 * (∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2) := by
    have h_ae : (fun ξ : E ↦ ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ : E ↦ ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ +
          ⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2 := by
      have hmap : Lp.bochnerPlancherelEquiv E ℂ f =
          Lp.bochnerPlancherelEquiv E ℂ f₁ + Lp.bochnerPlancherelEquiv E ℂ f₂ := by
        rw [hf_split, map_add]
      rw [hmap]
      filter_upwards [Lp.coeFn_add (Lp.bochnerPlancherelEquiv E ℂ f₁)
        (Lp.bochnerPlancherelEquiv E ℂ f₂)] with ξ hξ
      rw [hξ, Pi.add_apply]
    have hpt_le (ξ : E) : ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ +
        ⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2 ≤
        2 * ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ‖ ^ 2 +
          2 * ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2 := by
      have htri : ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ +
          ⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ≤
          ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ‖ +
            ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ := norm_add_le _ _
      have h1 : ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ +
          ⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2 ≤
          (‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ‖ +
            ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ‖ -
        ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖)]
    have hmono : ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 ≤
        ∫ ξ in K, (2 * ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ‖ ^ 2 +
          2 * ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2) :=
      integral_mono_ae hF_sq.integrableOn
        ((hF₁_sq.integrableOn.const_mul 2).add (hF₂_sq.integrableOn.const_mul 2))
        (ae_restrict_of_ae (h_ae.mono fun ξ hξ ↦ hξ ▸ hpt_le ξ))
    rw [integral_add (hF₁_sq.integrableOn.const_mul 2) (hF₂_sq.integrableOn.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  calc ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2
      ≤ 2 * (∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₁) ξ‖ ^ 2) +
          2 * (∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f₂) ξ‖ ^ 2) := hsum_sq
    _ ≤ 2 * (volume.real K * ((2 * Real.pi) ^ (-d) * (C₁ * R ^ (d - 2 * θ) * Mθ))) +
          2 * (R ^ (-(2 * θ)) * Mθ) :=
        add_le_add (mul_le_mul_of_nonneg_left hf₁_bound zero_le_two)
          (mul_le_mul_of_nonneg_left hf₂_bound zero_le_two)
    _ = 2 * ((2 * Real.pi) ^ (-d) * C₁ * (volume.real K * R ^ (d - 2 * θ)) * Mθ +
          R ^ (-(2 * θ)) * Mθ) := by ring
    _ = 2 * ((2 * Real.pi) ^ (-d) * C₁ + 1) * (volume.real K) ^ (2 * θ / d) * Mθ := by
        rw [hR_exp1, hR_exp2]; ring

omit [Nontrivial E] in
/-- **Price's local uncertainty inequality (subcritical regime $0 < \theta < d / 2$)** for
the pointwise Bochner–Fourier integral `bochnerFourier` on $L^1 \cap L^2$. -/
theorem exists_local_uncertainty_lt_half_dim_bochnerFourier {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < (Module.finrank ℝ E : ℝ) / 2) :
    ∃ A > 0, ∀ (K : Set E), MeasurableSet K → volume K ≠ ⊤ →
      ∀ {f : E → ℂ}, Integrable f volume → MemLp f 2 volume →
        Integrable (fun x : E ↦ ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) volume →
        ∫ ξ in K, ‖bochnerFourier f ξ‖ ^ 2 ≤
          A * (volume.real K) ^ (2 * θ / (Module.finrank ℝ E : ℝ)) *
            ∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2 := by
  obtain ⟨A, hA_pos, hA⟩ := exists_local_uncertainty_lt_half_dim (E := E) hθ_pos hθ_lt
  refine ⟨A, hA_pos, fun K hK_meas hK_fin f hf₁ hf₂ hfθ ↦ ?_⟩
  have h1 : ∫ ξ in K, ‖bochnerFourier f ξ‖ ^ 2 =
      ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ (hf₂.toLp f)) ξ‖ ^ 2 :=
    setIntegral_congr_ae hK_meas
      ((hf₁.coeFn_bochnerPlancherelEquiv_toLp hf₂).symm.mono fun ξ hξ _ ↦ by rw [hξ])
  have h2 : ∫ x : E, ‖x‖ ^ (2 * θ) * ‖(hf₂.toLp f) x‖ ^ 2 =
      ∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hfθ_lp : Integrable (fun x : E ↦ ‖x‖ ^ (2 * θ) * ‖(hf₂.toLp f) x‖ ^ 2) volume :=
    hfθ.congr (hf₂.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, ← h2]
  exact hA K hK_meas hK_fin (hf₂.toLp f) hfθ_lp

private lemma integrable_of_norm_sq_and_norm_rpow {f : E → ℂ} {θ R : ℝ}
    (hθ : (Module.finrank ℝ E : ℝ) / 2 < θ) (hR : 0 < R)
    (hf_sq : Integrable (fun x : E ↦ ‖f x‖ ^ 2) volume)
    (hfθ : Integrable (fun x : E ↦ ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) volume)
    (hf_meas : AEStronglyMeasurable f volume) :
    Integrable f volume ∧
      ∫ x : E, ‖f x‖ ≤
        Real.sqrt (volume.real (Metric.ball (0 : E) 1)) *
            R ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.sqrt (∫ x : E, ‖f x‖ ^ 2) +
          Real.sqrt (∫ x in (Metric.ball (0 : E) R)ᶜ, ‖x‖ ^ (-(2 * θ))) *
            Real.sqrt (∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set s : Set E := Metric.ball (0 : E) R
  have hs_meas : MeasurableSet s := measurableSet_ball
  have hball_u : Integrable (s.indicator (fun _ : E ↦ (1 : ℝ))) volume :=
    (integrableOn_const (measure_ball_lt_top (μ := volume)).ne).integrable_indicator hs_meas
  set u₁ : E → ℝ := s.indicator fun _ : E ↦ (1 : ℝ)
  set v₁ : E → ℝ := s.indicator fun x : E ↦ ‖f x‖
  have hu₁_mem : MemLp u₁ (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_const.indicator hs_meas)).mpr ?_
    refine hball_u.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [u₁]
    by_cases hx : x ∈ s <;> simp [hx]
  have hv₁_mem : MemLp v₁ (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    have hv₁_meas : AEStronglyMeasurable v₁ volume := hf_meas.norm.indicator hs_meas
    refine (memLp_two_iff_integrable_sq hv₁_meas).mpr ?_
    refine hf_sq.mono' (hv₁_meas.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [v₁]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ s <;> simp [hx]
  have hf_ball_int : Integrable (s.indicator f) volume := by
    have hprod := (memLp_one_iff_integrable.mp ((show MemLp u₁ 2 volume by simpa using hu₁_mem).mul
      (show MemLp v₁ 2 volume by simpa using hv₁_mem))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine (integrable_norm_iff (hf_meas.indicator hs_meas)).mp (hprod.congr ?_)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only [u₁, v₁]
    by_cases hx : x ∈ s <;> simp [hx]
  have hball_bound : ∫ x : E, ‖s.indicator f x‖ ≤
      Real.sqrt (volume.real (Metric.ball (0 : E) 1)) * R ^ (d / 2) *
        Real.sqrt (∫ x : E, ‖f x‖ ^ 2) := by
    have hhold := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
      hu₁_mem hv₁_mem
    have h_eq1 : ∫ x : E, ‖s.indicator f x‖ = ∫ x : E, ‖u₁ x‖ * ‖v₁ x‖ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [u₁, v₁]
      by_cases hx : x ∈ s <;> simp [hx]
    have h_eq2 : ∫ x : E, ‖u₁ x‖ ^ (2 : ℝ) = volume.real s := by
      rw [← integral_indicator_one hs_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [u₁]
      rw [Real.rpow_two]
      by_cases hx : x ∈ s <;> simp [hx]
    have h_eq3 : ∫ x : E, ‖v₁ x‖ ^ (2 : ℝ) ≤ ∫ x : E, ‖f x‖ ^ 2 := by
      refine integral_mono
        ((show MemLp v₁ 2 volume by simpa using hv₁_mem).integrable_norm_pow two_ne_zero |>.congr
          (Filter.Eventually.of_forall fun _ ↦ (Real.rpow_two _).symm))
        hf_sq fun x ↦ ?_
      dsimp only [v₁]
      rw [Real.rpow_two]
      by_cases hx : x ∈ s <;> simp [hx]
    have hsqrt_vol : Real.sqrt (volume.real s) =
        Real.sqrt (volume.real (Metric.ball (0 : E) 1)) * R ^ (d / 2) := by
      have hreal : volume.real s =
          R ^ (Module.finrank ℝ E) * volume.real (Metric.ball (0 : E) 1) :=
        Measure.addHaar_real_ball_of_pos volume 0 hR
      rw [hreal, Real.sqrt_mul (pow_nonneg hR.le _), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast R, ← Real.rpow_mul hR.le, mul_comm]
      congr 2
      ring
    rw [h_eq1]
    refine hhold.trans ?_
    have hsqrt_vol' : volume.real s ^ (2⁻¹ : ℝ) =
        volume.real (Metric.ball (0 : E) 1) ^ (2⁻¹ : ℝ) * R ^ (d / 2) := by
      simpa only [Real.sqrt_eq_rpow, one_div] using hsqrt_vol
    have hv1_nn : 0 ≤ ∫ x : E, ‖v₁ x‖ ^ (2 : ℝ) := integral_nonneg fun _ ↦ by positivity
    have hrpow_le : (∫ x : E, ‖v₁ x‖ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) ≤
        (∫ x : E, ‖f x‖ ^ 2) ^ (2⁻¹ : ℝ) :=
      Real.rpow_le_rpow hv1_nn h_eq3 (by norm_num)
    rw [one_div, h_eq2, hsqrt_vol']
    simpa only [Real.sqrt_eq_rpow, one_div] using
      mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  have hpow_compl : Integrable (sᶜ.indicator (fun x : E ↦ ‖x‖ ^ (-(2 * θ)))) volume :=
    (integrableOn_norm_rpow_compl_ball hθ hR).integrable_indicator hs_meas.compl
  set u₂ : E → ℝ := sᶜ.indicator fun x : E ↦ ‖x‖ ^ (-θ)
  set v₂ : E → ℝ := sᶜ.indicator fun x : E ↦ ‖x‖ ^ θ * ‖f x‖
  have hu₂_mem : MemLp u₂ (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    have hu₂_meas : AEStronglyMeasurable u₂ volume :=
      ((continuous_norm.measurable.pow_const (-θ)).aestronglyMeasurable).indicator hs_meas.compl
    refine (memLp_two_iff_integrable_sq hu₂_meas).mpr ?_
    refine hpow_compl.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [u₂]
    by_cases hx : x ∈ sᶜ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg x)]
      congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_pow two_ne_zero]
  have hv₂_mem : MemLp v₂ (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    have hv₂_meas : AEStronglyMeasurable v₂ volume :=
      (((continuous_norm.measurable.pow_const θ).aestronglyMeasurable).mul
        hf_meas.norm).indicator hs_meas.compl
    refine (memLp_two_iff_integrable_sq hv₂_meas).mpr ?_
    refine hfθ.mono' (hv₂_meas.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [v₂]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ sᶜ
    · rw [Set.indicator_of_mem hx, mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg x)]
      have hexp : θ * ((2 : ℕ) : ℝ) = 2 * θ := by push_cast; ring
      rw [hexp]
    · rw [Set.indicator_of_notMem hx, zero_pow two_ne_zero]
      positivity
  have hprod₂ : Integrable (fun x : E ↦ u₂ x * v₂ x) volume :=
    (memLp_one_iff_integrable.mp ((show MemLp u₂ 2 volume by simpa using hu₂_mem).mul
      (show MemLp v₂ 2 volume by simpa using hv₂_mem))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hzero : volume ({0} : Set E) = 0 := measure_singleton 0
  have hae₂ : (fun x : E ↦ ‖sᶜ.indicator f x‖) =ᵐ[volume] fun x : E ↦ u₂ x * v₂ x := by
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    by_cases hx : x ∈ sᶜ
    · simp only [u₂, v₂, Set.indicator_of_mem hx]
      rw [← mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    · simp only [u₂, v₂, Set.indicator_of_notMem hx, norm_zero, mul_zero]
  have hf_compl_int : Integrable (sᶜ.indicator f) volume :=
    (integrable_norm_iff (hf_meas.indicator hs_meas.compl)).mp (hprod₂.congr hae₂.symm)
  have hcompl_bound : ∫ x : E, ‖sᶜ.indicator f x‖ ≤
      Real.sqrt (∫ x in sᶜ, ‖x‖ ^ (-(2 * θ))) *
        Real.sqrt (∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) := by
    have hhold := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
      hu₂_mem hv₂_mem
    have h_eq1 : ∫ x : E, ‖sᶜ.indicator f x‖ = ∫ x : E, ‖u₂ x‖ * ‖v₂ x‖ := by
      refine integral_congr_ae (hae₂.mono fun x hx ↦ ?_)
      have hu_nn : 0 ≤ u₂ x := by
        dsimp only [u₂]; by_cases hx : x ∈ sᶜ <;> simp [hx, Real.rpow_nonneg]
      have hv_nn : 0 ≤ v₂ x := by
        dsimp only [v₂]; by_cases hx : x ∈ sᶜ <;> simp [hx, Real.rpow_nonneg, mul_nonneg]
      calc ‖sᶜ.indicator f x‖ = u₂ x * v₂ x := hx
        _ = ‖u₂ x‖ * ‖v₂ x‖ := by rw [Real.norm_of_nonneg hu_nn, Real.norm_of_nonneg hv_nn]
    have h_eq2 : ∫ x : E, ‖u₂ x‖ ^ (2 : ℝ) = ∫ x in sᶜ, ‖x‖ ^ (-(2 * θ)) := by
      rw [← integral_indicator hs_meas.compl]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [u₂]
      rw [Real.rpow_two]
      by_cases hx : x ∈ sᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg x)]
        congr 1; push_cast; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
    have h_eq3 : ∫ x : E, ‖v₂ x‖ ^ (2 : ℝ) ≤ ∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2 := by
      refine integral_mono
        ((show MemLp v₂ 2 volume by simpa using hv₂_mem).integrable_norm_pow two_ne_zero |>.congr
          (Filter.Eventually.of_forall fun _ ↦ (Real.rpow_two _).symm))
        hfθ fun x ↦ ?_
      dsimp only [v₂]
      rw [Real.rpow_two]
      by_cases hx : x ∈ sᶜ
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
          (norm_nonneg x) _) (norm_nonneg _)), mul_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg x)]
        have hexp : θ * ((2 : ℕ) : ℝ) = 2 * θ := by push_cast; ring
        rw [hexp]
      · rw [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
        positivity
    rw [h_eq1]
    refine hhold.trans ?_
    rw [one_div, h_eq2]
    have hv2_nn : 0 ≤ ∫ x : E, ‖v₂ x‖ ^ (2 : ℝ) := integral_nonneg fun _ ↦ by positivity
    have hu2_nn : 0 ≤ (∫ x in sᶜ, ‖x‖ ^ (-(2 * θ))) ^ (2⁻¹ : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    have hrpow_le : (∫ x : E, ‖v₂ x‖ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) ≤
        (∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) ^ (2⁻¹ : ℝ) :=
      Real.rpow_le_rpow hv2_nn h_eq3 (by norm_num)
    simpa only [Real.sqrt_eq_rpow, one_div] using mul_le_mul_of_nonneg_left hrpow_le hu2_nn
  have hf_int : Integrable f volume := by
    have hsum : Integrable (s.indicator f + sᶜ.indicator f) volume := hf_ball_int.add hf_compl_int
    refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    by_cases hx : x ∈ s <;> simp [hx]
  refine ⟨hf_int, ?_⟩
  have hnorm_sum : (fun x : E ↦ ‖f x‖) = fun x : E ↦ ‖s.indicator f x‖ + ‖sᶜ.indicator f x‖ := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hnorm_sum, integral_add hf_ball_int.norm hf_compl_int.norm]
  exact add_le_add hball_bound hcompl_bound

/-- **Price's local uncertainty inequality (supercritical regime $\theta > d / 2$)** on $L^2$:
for every $\theta > \mathrm{finrank}_{\mathbb{R}} E / 2$, there exists $A > 0$ such that for every
measurable set $K \subseteq E$ of finite measure and every $f \in L^2(E, \mathbb{C})$ with
$\int_E \|x\|^{2\theta} \|f(x)\|^2\,\mathrm{d}x < \infty$,
`∫ ξ in K, ‖(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 ≤`
`A * volume.real K * (∫ x, ‖f x‖ ^ 2) ^ (1 - finrank ℝ E / (2 * θ)) *`
`(∫ x, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) ^ (finrank ℝ E / (2 * θ))`. -/
theorem exists_local_uncertainty_gt_half_dim {θ : ℝ}
    (hθ : (Module.finrank ℝ E : ℝ) / 2 < θ) :
    ∃ A > 0, ∀ (K : Set E), MeasurableSet K → volume K ≠ ⊤ →
      ∀ (f : Lp ℂ 2 (volume : Measure E)),
        Integrable (fun x : E ↦ ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) volume →
        ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 ≤
          A * volume.real K *
            (∫ x : E, ‖f x‖ ^ 2) ^ (1 - (Module.finrank ℝ E : ℝ) / (2 * θ)) *
            (∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) ^ ((Module.finrank ℝ E : ℝ) / (2 * θ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hθ_pos : 0 < θ := by linarith
  set ω : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
      measure_ball_lt_top.ne
  have hq1 : (2 : ℝ) ^ (d - 2 * θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (d - 2 * θ) := sub_pos.mpr hq1
  set C₂ : ℝ := ω * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (d - 2 * θ))
  have hC₂_pos : 0 < C₂ := by positivity
  set A : ℝ := 2 * (2 * Real.pi) ^ (-d) * (ω + C₂)
  refine ⟨A, by positivity, fun K hK_meas hK_fin f hfθ ↦ ?_⟩
  set M₀ : ℝ := ∫ x : E, ‖f x‖ ^ 2
  set Mθ : ℝ := ∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hMθ_nn : 0 ≤ Mθ := integral_nonneg fun _ ↦ by positivity
  have hf_sq : Integrable (fun x : E ↦ ‖f x‖ ^ 2) volume :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  by_cases hM₀0 : M₀ = 0
  · have hae0 : (fun x : E ↦ ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf_sq).mp hM₀0
    have hf0 : f = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr (hae0.mono fun x hx ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
    have hF0 : Lp.bochnerPlancherelEquiv E ℂ f = 0 := by rw [hf0, map_zero]
    have hF_ae : (fun ξ : E ↦ ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ
      change ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 = (0 : ℝ)
      rw [hF0, hξ]
      simp
    have hlhs : ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 = 0 := by
      have h0 : ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 = ∫ _ in K, (0 : ℝ) :=
        setIntegral_congr_ae hK_meas (hF_ae.mono fun ξ hξ _ ↦ by exact hξ)
      exact h0.trans (by simp)
    rw [hlhs]
    positivity
  have hM₀_pos : 0 < M₀ := lt_of_le_of_ne hM₀_nn (Ne.symm hM₀0)
  by_cases hMθ0 : Mθ = 0
  · have hae0 : (fun x : E ↦ ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hfθ).mp hMθ0
    have hzero : volume ({0} : Set E) = 0 := measure_singleton 0
    have hae_f0 : (f : E → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hae0, compl_mem_ae_iff.mpr hzero] with x hx hx0
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hpow_ne : ‖x‖ ^ (2 * θ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      rcases mul_eq_zero.mp hx with h1 | h2
      · exact absurd h1 hpow_ne
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    have hf0 : f = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hae_f0
    exfalso
    apply hM₀0
    change ∫ x : E, ‖(f : E → ℂ) x‖ ^ 2 = 0
    rw [hf0]
    have h0 : ∫ x : E, ‖(0 : Lp ℂ 2 (volume : Measure E)) x‖ ^ 2 = ∫ _ : E, (0 : ℝ) :=
      integral_congr_ae ((Lp.coeFn_zero ℂ 2 (volume : Measure E)).mono fun x hx ↦ by
        dsimp only
        rw [hx]
        simp)
    exact h0.trans (by simp)
  have hMθ_pos : 0 < Mθ := lt_of_le_of_ne hMθ_nn (Ne.symm hMθ0)
  set R : ℝ := (Mθ / M₀) ^ (1 / (2 * θ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hMθ_pos hM₀_pos) _
  obtain ⟨hf₁, hf_L1⟩ :=
    integrable_of_norm_sq_and_norm_rpow hθ hR_pos hf_sq hfθ (Lp.aestronglyMeasurable f)
  have htail_le := setIntegral_norm_rpow_compl_ball_le hθ hR_pos
  set B : ℝ := Real.sqrt ω * R ^ (d / 2) * Real.sqrt M₀ +
    Real.sqrt (C₂ * R ^ (d - 2 * θ)) * Real.sqrt Mθ
  have hL1_le : ∫ x : E, ‖f x‖ ≤ B :=
    hf_L1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt htail_le) (Real.sqrt_nonneg _)))
  have hB_sq : B ^ 2 ≤ 2 * (ω * R ^ d * M₀ + C₂ * R ^ (d - 2 * θ) * Mθ) := by
    have hsq1 : (Real.sqrt ω * R ^ (d / 2) * Real.sqrt M₀) ^ 2 = ω * R ^ d * M₀ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hω_pos.le, Real.sq_sqrt hM₀_nn,
        ← Real.rpow_natCast (R ^ (d / 2)), ← Real.rpow_mul hR_pos.le]
      congr 2; push_cast; ring_nf
    have hsq2 : (Real.sqrt (C₂ * R ^ (d - 2 * θ)) * Real.sqrt Mθ) ^ 2 =
        C₂ * R ^ (d - 2 * θ) * Mθ := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₂_pos.le (Real.rpow_nonneg hR_pos.le _)),
        Real.sq_sqrt hMθ_nn]
    nlinarith [sq_nonneg (Real.sqrt ω * R ^ (d / 2) * Real.sqrt M₀ -
      Real.sqrt (C₂ * R ^ (d - 2 * θ)) * Real.sqrt Mθ)]
  have hR_bal1 : R ^ d * M₀ = M₀ ^ (1 - d / (2 * θ)) * Mθ ^ (d / (2 * θ)) := by
    have hRd : R ^ d = Mθ ^ (d / (2 * θ)) * M₀ ^ (-(d / (2 * θ))) := by
      dsimp only [R]
      rw [← Real.rpow_mul (div_pos hMθ_pos hM₀_pos).le,
        show (1 / (2 * θ)) * d = d / (2 * θ) by ring,
        Real.div_rpow hMθ_pos.le hM₀_pos.le, div_eq_mul_inv, Real.rpow_neg hM₀_pos.le]
    have hM0_pow : M₀ ^ (-(d / (2 * θ))) * M₀ = M₀ ^ (1 - d / (2 * θ)) := by
      rw [← Real.rpow_add_one hM₀_pos.ne']
      congr 1; ring
    rw [hRd, mul_assoc, hM0_pow, mul_comm]
  have hR_bal2 : R ^ (d - 2 * θ) * Mθ = M₀ ^ (1 - d / (2 * θ)) * Mθ ^ (d / (2 * θ)) := by
    have hR2 : R ^ (d - 2 * θ) = R ^ d * R ^ (-(2 * θ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hR_pos]
    have hRinv : R ^ (-(2 * θ)) * Mθ = M₀ := by
      dsimp only [R]
      rw [← Real.rpow_mul (div_pos hMθ_pos hM₀_pos).le,
        show (1 / (2 * θ)) * (-(2 * θ)) = -1 by field_simp,
        Real.rpow_neg_one, inv_div, div_mul_cancel₀ _ hMθ_pos.ne']
    rw [hR2, mul_assoc, hRinv, hR_bal1]
  have hboch := bochnerFourier_toLp_norm_sq_setIntegral_le hf₁ (Lp.memLp f) K hK_fin hL1_le
  rw [Lp.toLp_coeFn] at hboch
  calc ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2
      ≤ volume.real K * ((2 * Real.pi) ^ (-d) * B ^ 2) := hboch
    _ ≤ volume.real K * ((2 * Real.pi) ^ (-d) *
          (2 * (ω * R ^ d * M₀ + C₂ * R ^ (d - 2 * θ) * Mθ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB_sq (Real.rpow_nonneg (by positivity) _))
          measureReal_nonneg
    _ = volume.real K * ((2 * Real.pi) ^ (-d) *
          (2 * (ω * (R ^ d * M₀) + C₂ * (R ^ (d - 2 * θ) * Mθ)))) := by ring
    _ = A * volume.real K * M₀ ^ (1 - d / (2 * θ)) * Mθ ^ (d / (2 * θ)) := by
        rw [hR_bal1, hR_bal2]; simp only [A]; ring

/-- **Price's local uncertainty inequality (supercritical regime $\theta > d / 2$)** for the
pointwise Bochner–Fourier integral `bochnerFourier` on $L^1 \cap L^2$. -/
theorem exists_local_uncertainty_gt_half_dim_bochnerFourier {θ : ℝ}
    (hθ : (Module.finrank ℝ E : ℝ) / 2 < θ) :
    ∃ A > 0, ∀ (K : Set E), MeasurableSet K → volume K ≠ ⊤ →
      ∀ {f : E → ℂ}, Integrable f volume → MemLp f 2 volume →
        Integrable (fun x : E ↦ ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) volume →
        ∫ ξ in K, ‖bochnerFourier f ξ‖ ^ 2 ≤
          A * volume.real K *
            (∫ x : E, ‖f x‖ ^ 2) ^ (1 - (Module.finrank ℝ E : ℝ) / (2 * θ)) *
            (∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2) ^ ((Module.finrank ℝ E : ℝ) / (2 * θ)) := by
  obtain ⟨A, hA_pos, hA⟩ := exists_local_uncertainty_gt_half_dim (E := E) hθ
  refine ⟨A, hA_pos, fun K hK_meas hK_fin f hf₁ hf₂ hfθ ↦ ?_⟩
  have h1 : ∫ ξ in K, ‖bochnerFourier f ξ‖ ^ 2 =
      ∫ ξ in K, ‖⇑(Lp.bochnerPlancherelEquiv E ℂ (hf₂.toLp f)) ξ‖ ^ 2 :=
    setIntegral_congr_ae hK_meas
      ((hf₁.coeFn_bochnerPlancherelEquiv_toLp hf₂).symm.mono fun ξ hξ _ ↦ by rw [hξ])
  have h2 : ∫ x : E, ‖(hf₂.toLp f) x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have h3 : ∫ x : E, ‖x‖ ^ (2 * θ) * ‖(hf₂.toLp f) x‖ ^ 2 =
      ∫ x : E, ‖x‖ ^ (2 * θ) * ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hfθ_lp : Integrable (fun x : E ↦ ‖x‖ ^ (2 * θ) * ‖(hf₂.toLp f) x‖ ^ 2) volume :=
    hfθ.congr (hf₂.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, ← h2, ← h3]
  exact hA K hK_meas hK_fin (hf₂.toLp f) hfθ_lp

end LocalUncertainty

end MeasureTheory
