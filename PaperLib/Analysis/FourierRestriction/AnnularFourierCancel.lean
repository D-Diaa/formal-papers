module

public import PaperLib.Analysis.FourierRestriction.AnnularCancelKernel

import PaperLib.Analysis.FourierRestriction.AnnularCancelChart
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Dyadic Annular Fourier Cancellation Bounds around Regular Level Hypersurfaces

Uniform sharp pointwise bounds, `ε → 0⁺` Sokhotski–Plemelj limits, and integrated `L²`-in-level
estimates for dyadically localized principal-value, one-sided resolvent, and surface-layer
convolutions around a smooth regular level hypersurface `M = F ⁻¹' {0}` in
`EuclideanSpace ℝ (Fin N)` (`2 ≤ N`).

## Main declarations

* `MeasureTheory.exists_norm_regDyadicConv_le`: uniform sharp `O((2 ^ (-k) + |F ξ|)⁻¹)` bound for
  the regularized symmetric-resolvent dyadic convolution `regDyadicConv`.
* `MeasureTheory.exists_norm_imagDyadicConv_le`: uniform sharp `O((2 ^ (-k) + |F ξ|)⁻¹)` bound for
  the regularized Poisson dyadic convolution `imagDyadicConv`.
* `MeasureTheory.exists_norm_resolventDyadicConv_le`: uniform sharp `O((2 ^ (-k) + |F ξ|)⁻¹)` bound
  for the one-sided resolvent dyadic convolution `resolventDyadicConv` (`σ ^ 2 = 1`).
* `MeasureTheory.tendsto_regDyadicConv`: `ε → 0⁺` convergence of `regDyadicConv` to
  `pvDyadicConv`.
* `MeasureTheory.tendsto_imagDyadicConv`: `ε → 0⁺` convergence of `imagDyadicConv` to
  `π * surfaceDyadicConv`.
* `MeasureTheory.tendsto_resolventDyadicConv`: `ε → 0⁺` Sokhotski–Plemelj convergence of
  `resolventDyadicConv` to `pvDyadicConv + i σ π * surfaceDyadicConv`.
* `MeasureTheory.exists_norm_pvDyadicConv_le`: sharp `O((2 ^ (-k) + |F ξ|)⁻¹)` bound for
  `pvDyadicConv`.
* `MeasureTheory.exists_norm_surfaceDyadicConv_le`: sharp `O((2 ^ (-k) + |F ξ|)⁻¹)` bound for
  `surfaceDyadicConv`.
* `MeasureTheory.integral_inv_add_abs_sq_le`, `MeasureTheory.lintegral_iSup_sq_le_of_bound`,
  `MeasureTheory.lintegral_fiber_sq_mul_le_of_bound`,
  `MeasureTheory.exists_lintegral_iSup_pvDyadicConv_sq_le`,
  `MeasureTheory.exists_lintegral_iSup_surfaceDyadicConv_sq_le`: integrated `L²`-in-level bounds.
* `MeasureTheory.unitSphere_annularFourierCancel_witness`: non-vacuity witness on the unit sphere
  `S^{N - 1}` (`2 ≤ N`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Global Sharp Pointwise Bounds and Sokhotski–Plemelj Limits -/

section GlobalBounds

variable {N : ℕ}

/-- Master global theorem assembling the partition of unity with `away_piece_bounds_and_limits` and
`chart_piece_bounds_and_limits`. -/
private lemma annular_cancel_master (hN : 2 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {R : ℝ} (hR : 0 < R) :
    (∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {ε : ℝ} (ξ : EuclideanSpace ℝ (Fin N)),
      0 < ε → |F ξ| ≤ R →
      ‖regDyadicConv F ψHat ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
      ‖imagDyadicConv F ψHat ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
      ‖surfaceDyadicConv F ψHat ηHat k ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) ∧
    (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      (∃ L : ℂ, Tendsto (fun ε : ℝ ↦ regDyadicConv F ψHat ηHat k ε ξ) (𝓝[>] 0) (𝓝 L)) ∧
      Tendsto (fun ε : ℝ ↦ imagDyadicConv F ψHat ηHat k ε ξ) (𝓝[>] 0)
        (𝓝 ((π : ℂ) * surfaceDyadicConv F ψHat ηHat k ξ))) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨m, ψ, hsum_ψ, hpiece⟩ :=
    exists_smooth_chart_decomposition hN hF hψ_smooth hψ_cpt hreg
  have hpiece_res : ∀ i : Fin m,
      (∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {ε : ℝ} (ξ : EuclideanSpace ℝ (Fin N)),
        0 < ε → |F ξ| ≤ R →
        ‖regDyadicConv F (ψ i) ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
        ‖imagDyadicConv F (ψ i) ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
        ‖surfaceDyadicConv F (ψ i) ηHat k ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) ∧
      (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
        (∃ L : ℂ, Tendsto (fun ε : ℝ ↦ regDyadicConv F (ψ i) ηHat k ε ξ) (𝓝[>] 0) (𝓝 L)) ∧
        Tendsto (fun ε : ℝ ↦ imagDyadicConv F (ψ i) ηHat k ε ξ) (𝓝[>] 0)
          (𝓝 ((π : ℂ) * surfaceDyadicConv F (ψ i) ηHat k ξ)) ∧
        IntegrableOn (fun s ↦ ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ i s *
          dyadicKernel ηHat k (ξ - s)) (F ⁻¹' {0}) μHE[N - 1]) := fun i ↦ by
    obtain ⟨hsm, hcpt, hcase⟩ := hpiece i
    rcases hcase with haway | ⟨ch, hsub⟩
    · exact away_piece_bounds_and_limits hF hsm hcpt haway ηHat hR
    · exact chart_piece_bounds_and_limits hN1 hF ch hsm hcpt hsub ηHat hR
  choose Ci hCi_pos hCi_bd using fun i ↦ (hpiece_res i).1
  have hreg_sum : ∀ (k : ℕ) {ε : ℝ} (_ : 0 < ε) (ξ : EuclideanSpace ℝ (Fin N)),
      regDyadicConv F ψHat ηHat k ε ξ = ∑ i : Fin m, regDyadicConv F (ψ i) ηHat k ε ξ := by
    intro k ε hε ξ
    have hint : ∀ i : Fin m, Integrable (fun s ↦ ((F s / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) *
        ψ i s * dyadicKernel ηHat k (ξ - s)) volume := fun i ↦
      (((Complex.continuous_ofReal.comp (hF.continuous.div
        ((hF.continuous.pow 2).add continuous_const) fun s ↦
          (by positivity : 0 < F s ^ 2 + ε ^ 2).ne')).mul
        (hpiece i).1.continuous).mul ((contDiff_dyadicKernel ηHat k).continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (((hpiece i).2.1.mul_left).mul_right)
    simp only [regDyadicConv_def, ← integral_finsetSum _ fun i _ ↦ hint i]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [hsum_ψ s, Finset.mul_sum, Finset.sum_mul]
  have him_sum : ∀ (k : ℕ) {ε : ℝ} (_ : 0 < ε) (ξ : EuclideanSpace ℝ (Fin N)),
      imagDyadicConv F ψHat ηHat k ε ξ = ∑ i : Fin m, imagDyadicConv F (ψ i) ηHat k ε ξ := by
    intro k ε hε ξ
    have hint : ∀ i : Fin m, Integrable (fun s ↦ ((ε / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) *
        ψ i s * dyadicKernel ηHat k (ξ - s)) volume := fun i ↦
      (((Complex.continuous_ofReal.comp (continuous_const.div
        ((hF.continuous.pow 2).add continuous_const) fun s ↦
          (by positivity : 0 < F s ^ 2 + ε ^ 2).ne')).mul
        (hpiece i).1.continuous).mul ((contDiff_dyadicKernel ηHat k).continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (((hpiece i).2.1.mul_left).mul_right)
    simp only [imagDyadicConv_def, ← integral_finsetSum _ fun i _ ↦ hint i]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [hsum_ψ s, Finset.mul_sum, Finset.sum_mul]
  have hsurf_sum : ∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      surfaceDyadicConv F ψHat ηHat k ξ = ∑ i : Fin m, surfaceDyadicConv F (ψ i) ηHat k ξ := by
    intro k ξ
    simp only [surfaceDyadicConv_def,
      ← integral_finsetSum _ fun i _ ↦ ((hpiece_res i).2 k ξ).2.2]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [hsum_ψ s, Finset.mul_sum, Finset.sum_mul]
  let Ctot : ℝ := (∑ i : Fin m, Ci i) + 1
  have hCtot_pos : 0 < Ctot :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hCi_pos i).le) zero_lt_one
  refine ⟨⟨Ctot, hCtot_pos, fun k ε ξ hε hξR ↦ ?_⟩, fun k ξ ↦ ?_⟩
  · have hden_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) + |F ξ| := by positivity
    have hsum_le : (∑ i : Fin m, Ci i / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) ≤
        Ctot / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by simp only [Ctot]; linarith) hden_pos.le
    refine ⟨?_, ?_, ?_⟩
    · rw [hreg_sum k hε ξ]
      exact (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ (hCi_bd i k ξ hε hξR).1).trans hsum_le)
    · rw [him_sum k hε ξ]
      exact (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ (hCi_bd i k ξ hε hξR).2.1).trans hsum_le)
    · rw [hsurf_sum k ξ]
      exact (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ (hCi_bd i k ξ hε hξR).2.2).trans hsum_le)
  · choose Li hLi using fun i : Fin m ↦ ((hpiece_res i).2 k ξ).1
    refine ⟨⟨∑ i : Fin m, Li i, ?_⟩, ?_⟩
    · exact (tendsto_finsetSum Finset.univ fun i _ ↦ hLi i).congr'
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ (hreg_sum k hε ξ).symm)
    · have hsum_im := tendsto_finsetSum Finset.univ fun i _ ↦ ((hpiece_res i).2 k ξ).2.1
      rw [← Finset.mul_sum, ← hsurf_sum k ξ] at hsum_im
      exact hsum_im.congr'
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ (him_sum k hε ξ).symm)

/-- Uniform sharp pointwise bound for the regularized symmetric-resolvent dyadic convolution
`regDyadicConv` around a regular zero level hypersurface `F ⁻¹' {0}`. -/
theorem exists_norm_regDyadicConv_le (hN : 2 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {ε : ℝ} (ξ : EuclideanSpace ℝ (Fin N)),
      0 < ε → |F ξ| ≤ R →
      ‖regDyadicConv F ψHat ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
  obtain ⟨⟨C, hC, hbd⟩, _⟩ := annular_cancel_master hN hF hψ_smooth hψ_cpt hreg ηHat hR
  exact ⟨C, hC, fun k ε ξ hε hξR ↦ (hbd k ξ hε hξR).1⟩

/-- Uniform sharp pointwise bound for the regularized Poisson dyadic convolution `imagDyadicConv`
around a regular zero level hypersurface `F ⁻¹' {0}`. -/
theorem exists_norm_imagDyadicConv_le (hN : 2 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {ε : ℝ} (ξ : EuclideanSpace ℝ (Fin N)),
      0 < ε → |F ξ| ≤ R →
      ‖imagDyadicConv F ψHat ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
  obtain ⟨⟨C, hC, hbd⟩, _⟩ := annular_cancel_master hN hF hψ_smooth hψ_cpt hreg ηHat hR
  exact ⟨C, hC, fun k ε ξ hε hξR ↦ (hbd k ξ hε hξR).2.1⟩

/-- Uniform sharp pointwise bound for the regularized one-sided resolvent dyadic convolution
`resolventDyadicConv` (`σ ^ 2 = 1`) around a regular zero level hypersurface `F ⁻¹' {0}`. -/
theorem exists_norm_resolventDyadicConv_le (hN : 2 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {σ ε : ℝ} (ξ : EuclideanSpace ℝ (Fin N)),
      σ ^ 2 = 1 → 0 < ε → |F ξ| ≤ R →
      ‖resolventDyadicConv F ψHat ηHat k σ ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
  obtain ⟨⟨C, hC, hbd⟩, _⟩ := annular_cancel_master hN hF hψ_smooth hψ_cpt hreg ηHat hR
  refine ⟨2 * C, by positivity, fun k σ ε ξ hσ hε hξR ↦ ?_⟩
  rw [resolventDyadicConv_eq_reg_add_imag hF.continuous hψ_smooth.continuous hψ_cpt ηHat k hσ hε.ne'
    ξ]
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have htri : ‖regDyadicConv F ψHat ηHat k ε ξ +
      Complex.I * (σ : ℂ) * imagDyadicConv F ψHat ηHat k ε ξ‖ ≤
      ‖regDyadicConv F ψHat ηHat k ε ξ‖ + ‖imagDyadicConv F ψHat ηHat k ε ξ‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hσ_abs,
      one_mul]
  obtain ⟨h1, h2, _⟩ := hbd k ξ hε hξR
  exact htri.trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Convergence as `ε → 0⁺` of `regDyadicConv F ψHat ηHat k ε ξ` to the principal-value limit
`pvDyadicConv F ψHat ηHat k ξ`. -/
theorem tendsto_regDyadicConv (hN : 2 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun ε : ℝ ↦ regDyadicConv F ψHat ηHat k ε ξ) (𝓝[>] 0)
      (𝓝 (pvDyadicConv F ψHat ηHat k ξ)) := by
  obtain ⟨_, hlim⟩ := annular_cancel_master hN hF hψ_smooth hψ_cpt hreg ηHat zero_lt_one
  obtain ⟨L, hL⟩ := (hlim k ξ).1
  rw [pvDyadicConv_def, hL.limUnder_eq]
  exact hL

/-- Convergence as `ε → 0⁺` of `imagDyadicConv F ψHat ηHat k ε ξ` to
`π * surfaceDyadicConv F ψHat ηHat k ξ`. -/
theorem tendsto_imagDyadicConv (hN : 2 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun ε : ℝ ↦ imagDyadicConv F ψHat ηHat k ε ξ) (𝓝[>] 0)
      (𝓝 ((π : ℂ) * surfaceDyadicConv F ψHat ηHat k ξ)) :=
  ((annular_cancel_master hN hF hψ_smooth hψ_cpt hreg ηHat zero_lt_one).2 k ξ).2

/-- Sokhotski–Plemelj convergence as `ε → 0⁺` of the one-sided resolvent dyadic convolution
`resolventDyadicConv F ψHat ηHat k σ ε ξ` (`σ ^ 2 = 1`) to
`pvDyadicConv F ψHat ηHat k ξ + i σ π * surfaceDyadicConv F ψHat ηHat k ξ`. -/
theorem tendsto_resolventDyadicConv (hN : 2 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (k : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) (ξ : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun ε : ℝ ↦ resolventDyadicConv F ψHat ηHat k σ ε ξ) (𝓝[>] 0)
      (𝓝 (pvDyadicConv F ψHat ηHat k ξ +
        Complex.I * (σ : ℂ) * (π : ℂ) * surfaceDyadicConv F ψHat ηHat k ξ)) := by
  have h1 := tendsto_regDyadicConv hN hF hψ_smooth hψ_cpt hreg ηHat k ξ
  have h2 := (tendsto_imagDyadicConv hN hF hψ_smooth hψ_cpt hreg ηHat k ξ).const_mul
    (Complex.I * (σ : ℂ))
  have hsum := h1.add h2
  have hrhs : pvDyadicConv F ψHat ηHat k ξ +
      Complex.I * (σ : ℂ) * ((π : ℂ) * surfaceDyadicConv F ψHat ηHat k ξ) =
      pvDyadicConv F ψHat ηHat k ξ +
        Complex.I * (σ : ℂ) * (π : ℂ) * surfaceDyadicConv F ψHat ηHat k ξ := by ring
  rw [hrhs] at hsum
  exact hsum.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
    (resolventDyadicConv_eq_reg_add_imag hF.continuous hψ_smooth.continuous hψ_cpt ηHat k hσ hε.ne'
      ξ).symm)

/-- Sharp uniform pointwise bound `O((2 ^ (-k) + |F ξ|)⁻¹)` for the limiting principal-value
dyadic convolution `pvDyadicConv`. -/
theorem exists_norm_pvDyadicConv_le (hN : 2 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      |F ξ| ≤ R →
      ‖pvDyadicConv F ψHat ηHat k ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_regDyadicConv_le hN hF hψ_smooth hψ_cpt hreg ηHat hR
  refine ⟨C, hC, fun k ξ hξR ↦ ?_⟩
  exact le_of_tendsto (tendsto_regDyadicConv hN hF hψ_smooth hψ_cpt hreg ηHat k ξ).norm
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ hbd k ξ hε hξR)

/-- Sharp uniform pointwise bound `O((2 ^ (-k) + |F ξ|)⁻¹)` for the surface-layer dyadic
convolution `surfaceDyadicConv`. -/
theorem exists_norm_surfaceDyadicConv_le (hN : 2 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      |F ξ| ≤ R →
      ‖surfaceDyadicConv F ψHat ηHat k ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
  obtain ⟨⟨C, hC, hbd⟩, _⟩ := annular_cancel_master hN hF hψ_smooth hψ_cpt hreg ηHat hR
  exact ⟨C, hC, fun k ξ hξR ↦ (hbd k ξ zero_lt_one hξR).2.2⟩

end GlobalBounds

/-! ### Section 2: Integrated `L²`-in-Level Bounds -/

section IntegratedBounds

variable {N : ℕ}

/-- Elementary 1D integral bound `∫_{-ρ}^ρ (a + |τ|)^{-2} dτ ≤ 2 / a` for `0 < a` and `0 < ρ`. -/
theorem integral_inv_add_abs_sq_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    ∫ τ in Ioo (-ρ) ρ, ((a + |τ|) ^ (2 : ℝ))⁻¹ ≤ 2 / a := by
  have hhalf : ∫ τ in (0 : ℝ)..ρ, ((a + |τ|) ^ (2 : ℝ))⁻¹ ≤ a⁻¹ := by
    have hcongr : ∫ τ in (0 : ℝ)..ρ, ((a + |τ|) ^ (2 : ℝ))⁻¹ =
        ∫ τ in (0 : ℝ)..ρ, ((a + τ) ^ (2 : ℕ))⁻¹ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hρ.le] at hτ
      rw [abs_of_nonneg hτ.1, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hcongr]
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) ρ,
        HasDerivAt (fun x ↦ -(a + x)⁻¹) (((a + τ) ^ (2 : ℕ))⁻¹) τ := fun τ hτ ↦ by
      rw [uIcc_of_le hρ.le] at hτ
      have hpos : 0 < a + τ := by linarith [hτ.1]
      have h1 := (((hasDerivAt_id τ).const_add a).inv hpos.ne').neg
      convert h1 using 1
      · funext x; simp [Pi.neg_apply]
      · simp only [id_eq]; ring
    have hcont : IntervalIntegrable (fun τ ↦ ((a + τ) ^ (2 : ℕ))⁻¹) volume 0 ρ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hρ.le]
      exact (continuousOn_const.add continuousOn_id |>.pow 2).inv₀ fun τ hτ ↦ by
        have hpos : 0 < a + τ := by linarith [hτ.1]
        exact (pow_pos hpos 2).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont, add_zero]
    have hpos : 0 < a + ρ := by positivity
    linarith [inv_pos.mpr hpos]
  have hneg : ∫ τ in (-ρ)..(0 : ℝ), ((a + |τ|) ^ (2 : ℝ))⁻¹ =
      ∫ τ in (0 : ℝ)..ρ, ((a + |τ|) ^ (2 : ℝ))⁻¹ := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ρ)
      (f := fun τ ↦ ((a + |τ|) ^ (2 : ℝ))⁻¹)
    simpa [abs_neg] using h.symm
  have hcont_all : Continuous (fun τ : ℝ ↦ ((a + |τ|) ^ (2 : ℝ))⁻¹) :=
    ((continuous_const.add continuous_abs).rpow continuous_const fun τ ↦
      Or.inl (by dsimp only [Pi.add_apply]; linarith [abs_nonneg τ])).inv₀ fun τ ↦
        (Real.rpow_pos_of_pos (by dsimp only [Pi.add_apply]; linarith [abs_nonneg τ]) _).ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_all.intervalIntegrable (-ρ) 0) (hcont_all.intervalIntegrable 0 ρ), hneg]
  linarith [show 2 / a = a⁻¹ + a⁻¹ by ring]

/-- Integrated `L²`-in-level bound for any function `H` satisfying the sharp pointwise bound
`‖H ξ‖ ≤ C / (2 ^ (-k) + |F ξ|)` on `{ξ ∈ K | |F ξ| < ρ}`. -/
theorem lintegral_iSup_sq_le_of_bound {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {H : EuclideanSpace ℝ (Fin N) → ℂ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {C ρ : ℝ} {k : ℕ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hH : ∀ ξ ∈ K, |F ξ| < ρ → ‖H ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) :
    ∫⁻ τ in Ioo (-ρ) ρ, (⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖H ξ‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (2 * C ^ 2 * (2 : ℝ) ^ k) := by
  let a : ℝ := (2 : ℝ) ^ (-(k : ℝ))
  have ha : 0 < a := by positivity
  have hpt : ∀ τ ∈ Ioo (-ρ) ρ,
      (⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖H ξ‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal (C ^ 2 * ((a + |τ|) ^ (2 : ℝ))⁻¹) := by
    intro τ hτ
    refine iSup₂_le fun ξ ⟨hFξ, hξK⟩ ↦ ?_
    have hF_eq : F ξ = τ := hFξ
    have hlt : |F ξ| < ρ := by rw [hF_eq]; exact abs_lt.mpr hτ
    have hbd : ‖H ξ‖ ≤ C / (a + |τ|) := by simpa [a, hF_eq] using hH ξ hξK hlt
    have hden_pos : 0 < a + |τ| := by linarith [abs_nonneg τ]
    have hle1 : ‖H ξ‖ₑ ≤ ENNReal.ofReal (C / (a + |τ|)) := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hbd
    refine (ENNReal.rpow_le_rpow hle1 (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hC hden_pos.le) (by norm_num : (0 : ℝ) ≤ 2)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.div_rpow hC hden_pos.le, div_eq_mul_inv,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hmono : ∫⁻ τ in Ioo (-ρ) ρ, (⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖H ξ‖ₑ ^ (2 : ℝ)) ≤
      ∫⁻ τ in Ioo (-ρ) ρ, ENNReal.ofReal (C ^ 2 * ((a + |τ|) ^ (2 : ℝ))⁻¹) :=
    setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt)
  have hcont : Continuous (fun τ : ℝ ↦ C ^ 2 * ((a + |τ|) ^ (2 : ℝ))⁻¹) :=
    continuous_const.mul (((continuous_const.add continuous_abs).rpow continuous_const fun τ ↦
      Or.inl (by dsimp only [Pi.add_apply]; linarith [abs_nonneg τ])).inv₀ fun τ ↦
        (Real.rpow_pos_of_pos (by dsimp only [Pi.add_apply]; linarith [abs_nonneg τ]) _).ne')
  have hint : IntegrableOn (fun τ : ℝ ↦ C ^ 2 * ((a + |τ|) ^ (2 : ℝ))⁻¹) (Ioo (-ρ) ρ) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine hmono.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul]
  have ha_inv : a⁻¹ = (2 : ℝ) ^ k := by
    simp only [a, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_inv]
  calc C ^ 2 * ∫ τ in Ioo (-ρ) ρ, ((a + |τ|) ^ (2 : ℝ))⁻¹
      ≤ C ^ 2 * (2 / a) :=
        mul_le_mul_of_nonneg_left (integral_inv_add_abs_sq_le ha hρ) (sq_nonneg C)
    _ = 2 * C ^ 2 * (2 : ℝ) ^ k := by rw [div_eq_mul_inv, ha_inv]; ring

/-- Weighted integrated `L²`-in-level bound: if `g τ ≤ ENNReal.ofReal M` on `Ioo (-ρ) ρ`, then
`∫⁻ τ in Ioo (-ρ) ρ, (⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖H ξ‖ₑ ^ 2) * g τ` is bounded by
`ENNReal.ofReal (2 * C ^ 2 * M * 2 ^ k)`. -/
theorem lintegral_fiber_sq_mul_le_of_bound {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {H : EuclideanSpace ℝ (Fin N) → ℂ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {g : ℝ → ℝ≥0∞} {C M ρ : ℝ} {k : ℕ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hH : ∀ ξ ∈ K, |F ξ| < ρ → ‖H ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|))
    (hg : ∀ τ ∈ Ioo (-ρ) ρ, g τ ≤ ENNReal.ofReal M) :
    ∫⁻ τ in Ioo (-ρ) ρ, (⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖H ξ‖ₑ ^ (2 : ℝ)) * g τ ≤
      ENNReal.ofReal (2 * C ^ 2 * M * (2 : ℝ) ^ k) := by
  have h1 : ∫⁻ τ in Ioo (-ρ) ρ, (⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖H ξ‖ₑ ^ (2 : ℝ)) * g τ ≤
      ∫⁻ τ in Ioo (-ρ) ρ, (⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖H ξ‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal M :=
    setLIntegral_mono_ae' measurableSet_Ioo
      (Eventually.of_forall fun τ hτ ↦ by gcongr; exact hg τ hτ)
  refine h1.trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  calc (∫⁻ τ in Ioo (-ρ) ρ, ⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖H ξ‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal M
      ≤ ENNReal.ofReal (2 * C ^ 2 * (2 : ℝ) ^ k) * ENNReal.ofReal M := by
        gcongr; exact lintegral_iSup_sq_le_of_bound hC hρ hH
    _ = ENNReal.ofReal (2 * C ^ 2 * (2 : ℝ) ^ k * M) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (2 * C ^ 2 * M * (2 : ℝ) ^ k) := by ring_nf

/-- Integrated `L²`-in-level bound for `pvDyadicConv` over `τ ∈ Ioo (-ρ) ρ`: the integrated
squared level-set supremum grows at most like `C' * 2 ^ k`. -/
theorem exists_lintegral_iSup_pvDyadicConv_sq_le (hN : 2 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {ψHat : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψHat)
    (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin N))),
      ∫⁻ τ in Ioo (-ρ) ρ,
          (⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖pvDyadicConv F ψHat ηHat k ξ‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ k) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_pvDyadicConv_le hN hF hψ_smooth hψ_cpt hreg ηHat hρ
  refine ⟨2 * C₀ ^ 2, by positivity, fun k K ↦ ?_⟩
  exact lintegral_iSup_sq_le_of_bound hC₀.le hρ fun ξ _ hlt ↦ hbd k ξ hlt.le

/-- Integrated `L²`-in-level bound for `surfaceDyadicConv` over `τ ∈ Ioo (-ρ) ρ`: the integrated
squared level-set supremum grows at most like `C' * 2 ^ k`. -/
theorem exists_lintegral_iSup_surfaceDyadicConv_sq_le (hN : 2 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {ψHat : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψHat)
    (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin N))),
      ∫⁻ τ in Ioo (-ρ) ρ,
          (⨆ ξ ∈ F ⁻¹' {τ} ∩ K, ‖surfaceDyadicConv F ψHat ηHat k ξ‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ k) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_surfaceDyadicConv_le hN hF hψ_smooth hψ_cpt hreg ηHat hρ
  refine ⟨2 * C₀ ^ 2, by positivity, fun k K ↦ ?_⟩
  exact lintegral_iSup_sq_le_of_bound hC₀.le hρ fun ξ _ hlt ↦ hbd k ξ hlt.le

end IntegratedBounds

/-! ### Section 3: Non-Vacuity Witness on the Unit Sphere `S^{N - 1}` -/

section Witness

/-- Non-vacuity witness on the unit sphere `F(ξ) = ‖ξ‖² - 1` in `ℝ^N` (`2 ≤ N`), exhibiting
explicit nontrivial smooth compactly supported weight `ψHat` and Schwartz kernel `ηHat` satisfying
all hypotheses of the sharp dyadic cancellation bounds and Sokhotski–Plemelj limit theorems. -/
theorem unitSphere_annularFourierCancel_witness {N : ℕ} (hN : 2 ≤ N) :
    let F : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ ‖ξ‖ ^ 2 - 1
    ∃ (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
      (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (C : ℝ),
      ContDiff ℝ ∞ ψHat ∧ HasCompactSupport ψHat ∧
      ψHat (EuclideanSpace.single ⟨0, by omega⟩ 1) = 1 ∧ ηHat 0 = 1 ∧ 0 < C ∧
      (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)), |F ξ| ≤ 1 →
        ‖pvDyadicConv F ψHat ηHat k ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
        ‖surfaceDyadicConv F ψHat ηHat k ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) ∧
      (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
        Tendsto (fun ε : ℝ ↦ resolventDyadicConv F ψHat ηHat k 1 ε ξ) (𝓝[>] 0)
          (𝓝 (pvDyadicConv F ψHat ηHat k ξ +
            Complex.I * (π : ℂ) * surfaceDyadicConv F ψHat ηHat k ξ))) := by
  intro F
  have hF_eq : F = fun ξ ↦ ⟪ξ, ξ⟫ - 1 := by
    ext ξ; simp [F]
  have hF : ContDiff ℝ ∞ F := by
    rw [hF_eq]; exact (contDiff_id.inner ℝ contDiff_id).sub contDiff_const
  have hreg : ∀ ξ, F ξ = 0 → gradient F ξ ≠ 0 := by
    intro ξ hFξ
    have hnorm : ‖ξ‖ = 1 := by
      have hsq : ‖ξ‖ ^ 2 = 1 := sub_eq_zero.mp hFξ
      nlinarith [norm_nonneg ξ]
    have hgrad : HasGradientAt F ((2 : ℝ) • ξ) ξ := by
      rw [hasGradientAt_iff_hasFDerivAt, hF_eq]
      have hfd := ((hasFDerivAt_id ξ).inner ℝ (hasFDerivAt_id ξ)).sub (hasFDerivAt_const 1 ξ)
      have heq_f : (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ⟪ξ, ξ⟫ - 1) =
          (fun t ↦ ⟪id t, id t⟫) - fun _ ↦ 1 := rfl
      rw [heq_f]
      refine hfd.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, real_inner_comm ξ v]
      ring
    rw [hgrad.gradient]
    intro hzero
    have h2ξ : ‖(2 : ℝ) • ξ‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnorm]; ring
    rw [hzero, norm_zero] at h2ξ
    norm_num at h2ξ
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨2, 3, by norm_num, by norm_num⟩
  let ψHat : EuclideanSpace ℝ (Fin N) → ℂ := fun ξ ↦ (b ξ : ℂ)
  have hψ_smooth : ContDiff ℝ ∞ ψHat := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hψ_cpt : HasCompactSupport ψHat := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ := hψ_cpt.toSchwartzMap hψ_smooth
  have hψ_one : ψHat (EuclideanSpace.single ⟨0, by omega⟩ 1) = 1 := by
    have hmem : EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin N)) b.rIn := by
      rw [mem_closedBall, dist_zero_right, PiLp.norm_single, norm_one]
      change (1 : ℝ) ≤ 2; norm_num
    simp [ψHat, b.one_of_mem_closedBall hmem]
  have hη_one : ηHat 0 = 1 := by
    change ψHat 0 = 1
    simp [ψHat, b.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ b.rIn))]
  obtain ⟨C₁, hC₁, hbd1⟩ :=
    exists_norm_pvDyadicConv_le hN hF hψ_smooth hψ_cpt (fun ξ _ ↦ hreg ξ) ηHat zero_lt_one
  obtain ⟨C₂, hC₂, hbd2⟩ :=
    exists_norm_surfaceDyadicConv_le hN hF hψ_smooth hψ_cpt (fun ξ _ ↦ hreg ξ) ηHat zero_lt_one
  refine ⟨ψHat, ηHat, max C₁ C₂, hψ_smooth, hψ_cpt, hψ_one, hη_one,
    lt_of_lt_of_le hC₁ (le_max_left _ _), fun k ξ hξ ↦ ?_, fun k ξ ↦ ?_⟩
  · have hden_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) + |F ξ| := by positivity
    exact ⟨(hbd1 k ξ hξ).trans (div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le),
      (hbd2 k ξ hξ).trans (div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le)⟩
  · simpa using tendsto_resolventDyadicConv hN hF hψ_smooth hψ_cpt (fun ξ _ ↦ hreg ξ) ηHat k
      (by norm_num : (1 : ℝ) ^ 2 = 1) ξ

end Witness

end MeasureTheory
