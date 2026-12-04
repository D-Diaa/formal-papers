/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Approximation.SpectralSubsampling
public import PaperLib.Analysis.InnerProductSpace.MercerKernel

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PaperLib.Probability.Moments.EmpiricalSecondMoment

/-!
# Importance-Weighted Discretization for Orthonormal Systems and Mercer Spaces

This module proves the importance-weighted probabilistic discretization step for arbitrary
$L_2(\mu)$-orthonormal systems $(b_k)_{k \ge 0}$ weighted by nonnegative square-summable singular
values $(\sigma_k)_{k \ge 0}$, together with its specialization to Mercer expansions of reproducing
kernel Hilbert spaces. Given $N, m \ge 1$, parameters $\varepsilon, \delta > 0$ ($\varepsilon < 1$
for the empirical Gram lower bound), positive tail energy $S = \sum_{k \ge 0} \sigma_{m+k}^2 > 0$,
and sample size satisfying
$$\frac{4 m^2}{\varepsilon^2 N} + \frac{4 m^2}{\delta^2 N} < 1,$$
sampling $N$ nodes from the leverage-plus-tail importance density yields positive weights
$\rho_i > 0$ such that $G_N - (1 - \varepsilon) I_m \succ 0$ and the normalized tail Gram matrix
$W$ (scaled by $((1 + \delta) \tau N \sqrt{\rho_{i_1} \rho_{i_2}})^{-1}$ with
$\tau = \max\{\sigma_m^2, S/m\}$) satisfies $0 \preceq W \preceq I_N$ and
$\mathrm{Re}\,\mathrm{tr}(W) \le \frac{2}{1 + \delta} m$.
At $N = 1000 m^2$, $\varepsilon = 1/2$, and $\delta = 1$, this recovers $G_N \succ \frac{1}{2} I_m$,
denominator $2 \tau N \sqrt{\rho_{i_1} \rho_{i_2}}$ in $W$, and $\mathrm{Re}\,\mathrm{tr}(W) \le m$.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Approximation.exists_l2_orthonormal_good_sample`: existence of $N$ nodes and positive
  importance weights for an $L_2(\mu)$-orthonormal system satisfying the pointwise tail bound,
  empirical Gram Frobenius error $< \varepsilon^2$, and truncated tail Hilbert–Schmidt error
  $\le (\delta S / m)^2$.
* `PaperLib.Approximation.exists_l2_orthonormal_discretization`: matrix-discretization theorem for
  an $L_2(\mu)$-orthonormal system with non-increasing singular values, yielding
  $G_N - (1 - \varepsilon) I_m \succ 0$, $0 \preceq W \preceq I_N$, and
  $\mathrm{Re}\,\mathrm{tr}(W) \le \frac{2}{1 + \delta} m$.
* `PaperLib.Approximation.exists_mercer_discretization`: specialization to a `MercerExpansion` on
  a complex `RKHS`.

## References

* M. Dolbeault, D. Krieg, and M. Ullrich, *A sharp upper bound for sampling numbers in $L_2$*,
  Appl. Comput. Harmon. Anal. **63** (2023), 113–134, `doi:10.1016/j.acha.2022.12.001`.
-/

public section

noncomputable section

open MeasureTheory Filter Set PaperLib.InnerProductSpace
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace ComplexOrder Matrix

namespace PaperLib.Approximation

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
  rw [Complex.ofReal_pow, RCLike.conj_mul]
  rfl

private lemma isHermitian_re_dotProduct {n : Type*} [Fintype n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (v : n → ℂ) :
    star v ⬝ᵥ (Q *ᵥ v) = (((star v ⬝ᵥ (Q *ᵥ v)).re : ℝ) : ℂ) := by
  have hconj : conj (star v ⬝ᵥ (Q *ᵥ v)) = star v ⬝ᵥ (Q *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
      starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : conj (Q j i) = Q i j := by
      have := congrFun (congrFun hQ i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hji]; ring
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma measurable_ennreal_tsum {D ι : Type*} [MeasurableSpace D] [Countable ι]
    {f : ι → D → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable fun x ↦ ∑' i, f i x := by
  have h : (fun x ↦ ∑' i, f i x) = fun x ↦ ⨆ s : Finset ι, ∑ i ∈ s, f i x :=
    funext fun x ↦ tsum_eq_iSup_sum
  rw [h]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hf i

/-- Importance-weighted good sample for an $L_2(\mu)$-orthonormal system `(b, σ)`:
under `4 * m^2 / (ε^2 * N) + 4 * m^2 / (δ^2 * N) < 1` and positive tail energy
`S = ∑' k, σ (m + k) ^ 2 > 0`, there exist `N` nodes `X : Fin N → D` and positive weights
`ρR : Fin N → ℝ` satisfying the pointwise tail bound `≤ 2 * S * ρR i`, empirical Gram Frobenius
squared error `< ε ^ 2`, and truncated tail Hilbert–Schmidt squared error `≤ (δ * S / m) ^ 2`. -/
theorem exists_l2_orthonormal_good_sample.{u} {D : Type u} [MeasurableSpace D] {μ : Measure D}
    {b : ℕ → D → ℂ} {σ : ℕ → ℝ}
    (hb_mem : ∀ k : ℕ, MemLp (b k) 2 μ)
    (hb_ortho : Orthonormal ℂ fun k : ℕ ↦ (hb_mem k).toLp (b k))
    (hσ_nonneg : ∀ k : ℕ, 0 ≤ σ k)
    (hσ_sum : Summable fun k : ℕ ↦ σ k ^ 2)
    {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hS_pos : 0 < ∑' k : ℕ, σ (m + k) ^ 2)
    (hcond : 4 * (m : ℝ) ^ 2 / (ε ^ 2 * (N : ℝ)) + 4 * (m : ℝ) ^ 2 / (δ ^ 2 * (N : ℝ)) < 1) :
    let S := ∑' k : ℕ, σ (m + k) ^ 2
    ∃ (X : Fin N → D) (ρR : Fin N → ℝ),
      (∀ i : Fin N, 0 < ρR i) ∧
      (∀ i : Fin N,
        Summable (fun k : ℕ ↦ (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2) ∧
        ∑' k : ℕ, (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2 ≤ 2 * S * ρR i) ∧
      (∑ r : Fin m, ∑ s : Fin m,
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, ((ρR i)⁻¹ : ℂ) *
            (conj (b r.1 (X i)) * b s.1 (X i))) -
          (if r = s then (1 : ℂ) else 0)‖ ^ 2 < ε ^ 2) ∧
      (∀ K : ℕ, ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, ((ρR i)⁻¹ : ℂ) *
            (((σ (m + j) * σ (m + k) : ℝ) : ℂ) *
              (b (m + j) (X i) * conj (b (m + k) (X i))))) -
          (if j = k then ((σ (m + j) ^ 2 : ℝ) : ℂ) else 0)‖ ^ 2 ≤
          (δ * S / (m : ℝ)) ^ 2) := by
  classical
  intro S
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_tail : Summable fun k : ℕ ↦ σ (m + k) ^ 2 :=
    hσ_sum.comp_injective (add_right_injective m)
  -- Measurable representatives `bM k` of `b k`
  let bM : ℕ → D → ℂ := fun k ↦ (hb_mem k).aestronglyMeasurable.mk (b k)
  have hbM_meas : ∀ k : ℕ, Measurable (bM k) :=
    fun k ↦ (hb_mem k).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hbM_conj_meas : ∀ k : ℕ, Measurable (fun x ↦ conj (bM k x)) :=
    fun k ↦ Complex.continuous_conj.measurable.comp (hbM_meas k)
  have hbM_ae : ∀ k : ℕ, b k =ᵐ[μ] bM k :=
    fun k ↦ (hb_mem k).aestronglyMeasurable.ae_eq_mk
  have hbM_l2 : ∀ k : ℕ, ∫⁻ x, ‖bM k x‖ₑ ^ (2 : ℝ) ∂μ = 1 := fun k ↦ by
    have hk1 : ‖(hb_mem k).toLp (b k)‖ = 1 := hb_ortho.1 k
    have he1 : eLpNorm (bM k) 2 μ = 1 := by
      rw [← eLpNorm_congr_ae (hbM_ae k), ← Lp.eNorm_toLp (hb_mem k), ← ofReal_norm,
        hk1, ENNReal.ofReal_one]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hbM_meas k).aestronglyMeasurable] at he1
    have hpow := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) he1
    simp only [ENNReal.toReal_ofNat, one_div] at hpow
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
  -- Importance sampling density `ρ : D → ℝ≥0∞` with `∫⁻ ρ dμ = 1`
  let ρ : D → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * (m : ℝ))⁻¹) * (∑ k : Fin m, ‖bM k.1 x‖ₑ ^ (2 : ℝ)) +
    ENNReal.ofReal ((2 * S)⁻¹) *
      (∑' k : ℕ, ENNReal.ofReal (σ (m + k) ^ 2) * ‖bM (m + k) x‖ₑ ^ (2 : ℝ))
  have hρ_meas : Measurable ρ := by
    refine Measurable.add ?_ ?_
    · exact (Finset.measurable_sum _ fun k _ ↦ (hbM_meas k.1).eNorm.pow_const (2 : ℝ)).const_mul _
    · exact (measurable_ennreal_tsum fun k ↦
        ((hbM_meas (m + k)).eNorm.pow_const (2 : ℝ)).const_mul _).const_mul _
  have hρ_lint : ∫⁻ x, ρ x ∂μ = 1 := by
    have h1 : Measurable (fun x ↦ ENNReal.ofReal ((2 * (m : ℝ))⁻¹) *
        ∑ k : Fin m, ‖bM k.1 x‖ₑ ^ (2 : ℝ)) :=
      (Finset.measurable_sum _ fun k _ ↦ (hbM_meas k.1).eNorm.pow_const (2 : ℝ)).const_mul _
    rw [lintegral_add_left h1, lintegral_const_mul _
      (Finset.measurable_sum _ fun k _ ↦ (hbM_meas k.1).eNorm.pow_const (2 : ℝ)),
      lintegral_const_mul _ (measurable_ennreal_tsum fun k ↦
        ((hbM_meas (m + k)).eNorm.pow_const (2 : ℝ)).const_mul _),
      lintegral_finsetSum _ fun k _ ↦ (hbM_meas k.1).eNorm.pow_const (2 : ℝ),
      lintegral_tsum fun k ↦ ((hbM_meas (m + k)).eNorm.pow_const (2 : ℝ)).aemeasurable.const_mul _]
    simp_rw [hbM_l2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htail_lint : ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (σ (m + k) ^ 2) *
        ‖bM (m + k) x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal S := by
      have hterm : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (σ (m + k) ^ 2) *
          ‖bM (m + k) x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (σ (m + k) ^ 2) := fun k ↦ by
        rw [lintegral_const_mul _ ((hbM_meas (m + k)).eNorm.pow_const (2 : ℝ)), hbM_l2, mul_one]
      simp_rw [hterm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_tail).symm
    rw [htail_lint, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum1 : (2 * (m : ℝ))⁻¹ * (m : ℝ) + (2 * S)⁻¹ * S = 1 := by
      have hS_ne : S ≠ 0 := hS_pos.ne'
      field_simp [hm_pos.ne', hS_ne]; ring
    rw [hsum1, ENNReal.ofReal_one]
  let ν : Measure D := μ.withDensity ρ
  have : IsProbabilityMeasure ν :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hρ_lint]⟩
  have hρ_lt_top_μ : ∀ᵐ x ∂μ, ρ x < ⊤ :=
    ae_lt_top hρ_meas (by rw [hρ_lint]; exact ENNReal.one_ne_top)
  let D₀ : Set D := {x : D | (∀ k : ℕ, b k x = bM k x) ∧ ρ x ≠ 0 ∧ ρ x ≠ ⊤}
  have hD₀_ae_ν : ∀ᵐ x ∂ν, x ∈ D₀ := by
    have h1 : ∀ᵐ x ∂μ, ∀ k : ℕ, b k x = bM k x := ae_all_iff.mpr hbM_ae
    have h1_ν : ∀ᵐ x ∂ν, ∀ k : ℕ, b k x = bM k x :=
      withDensity_absolutelyContinuous μ ρ h1
    have h2_ν : ∀ᵐ x ∂ν, ρ x ≠ 0 := by
      rw [ae_iff]
      have hset : {x : D | ¬ ρ x ≠ 0} = {x : D | ρ x = 0} := by ext x; simp
      rw [hset, withDensity_apply_eq_zero hρ_meas]
      have hemp : {x : D | ρ x ≠ 0} ∩ {x : D | ρ x = 0} = ∅ := by ext x; simp
      rw [hemp, measure_empty]
    have h3_ν : ∀ᵐ x ∂ν, ρ x ≠ ⊤ :=
      withDensity_absolutelyContinuous μ ρ (hρ_lt_top_μ.mono fun x hx ↦ hx.ne)
    filter_upwards [h1_ν, h2_ν, h3_ν] with x h1x h2x h3x
    exact ⟨h1x, h2x, h3x⟩
  -- Real density `ρ_r x := (ρ x).toReal` and pointwise bounds
  let ρ_r : D → ℝ := fun x ↦ (ρ x).toReal
  have hρ_r_meas : Measurable ρ_r := hρ_meas.ennreal_toReal
  have hfin_bound : ∀ x, ρ x ≠ ⊤ → ∑ k : Fin m, ‖bM k.1 x‖ ^ 2 ≤ 2 * (m : ℝ) * ρ_r x := by
    intro x hxtop
    have hle : ENNReal.ofReal ((2 * (m : ℝ))⁻¹) * (∑ k : Fin m, ‖bM k.1 x‖ₑ ^ (2 : ℝ)) ≤ ρ x :=
      le_self_add
    have htr := ENNReal.toReal_mono hxtop hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_sum
        (fun k _ ↦ (ENNReal.rpow_lt_top_of_nonneg zero_le_two eNorm_ne_top).ne)] at htr
    have hsum_eq : ∑ k : Fin m, (‖bM k.1 x‖ₑ ^ (2 : ℝ)).toReal = ∑ k : Fin m, ‖bM k.1 x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        ENNReal.toReal_ofReal (by positivity), Real.rpow_two]
    rw [hsum_eq] at htr
    have hmul := mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ 2 * (m : ℝ))
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * (m : ℝ) ≠ 0), one_mul] at hmul
    exact hmul
  have htail_bound : ∀ x, ρ x ≠ ⊤ →
      Summable (fun k : ℕ ↦ (σ (m + k) * ‖bM (m + k) x‖) ^ 2) ∧
      ∑' k : ℕ, (σ (m + k) * ‖bM (m + k) x‖) ^ 2 ≤ 2 * S * ρ_r x := by
    intro x hxtop
    have hle : ENNReal.ofReal ((2 * S)⁻¹) *
        (∑' k : ℕ, ENNReal.ofReal (σ (m + k) ^ 2) * ‖bM (m + k) x‖ₑ ^ (2 : ℝ)) ≤ ρ x :=
      le_add_self
    have htsum_ne_top : (∑' k : ℕ, ENNReal.ofReal (σ (m + k) ^ 2) *
        ‖bM (m + k) x‖ₑ ^ (2 : ℝ)) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hle
      exact hxtop (top_unique hle)
    have hterm_eq : ∀ k : ℕ, ENNReal.ofReal ((σ (m + k) * ‖bM (m + k) x‖) ^ 2) =
        ENNReal.ofReal (σ (m + k) ^ 2) * ‖bM (m + k) x‖ₑ ^ (2 : ℝ) := fun k ↦ by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    have hsum_b : Summable fun k : ℕ ↦ (σ (m + k) * ‖bM (m + k) x‖) ^ 2 := by
      refine ENNReal.summable_toReal (f :=
        fun k ↦ ENNReal.ofReal ((σ (m + k) * ‖bM (m + k) x‖) ^ 2))
        (by simp_rw [hterm_eq]; exact htsum_ne_top) |>.congr fun k ↦
        ENNReal.toReal_ofReal (sq_nonneg _)
    refine ⟨hsum_b, ?_⟩
    have htr := ENNReal.toReal_mono hxtop hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
    have htsum_toReal : (∑' k : ℕ, ENNReal.ofReal (σ (m + k) ^ 2) *
        ‖bM (m + k) x‖ₑ ^ (2 : ℝ)).toReal =
        ∑' k : ℕ, (σ (m + k) * ‖bM (m + k) x‖) ^ 2 := by
      simp_rw [← hterm_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_b,
        ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
    rw [htsum_toReal] at htr
    have hmul := mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ 2 * S)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * S ≠ 0), one_mul] at hmul
    exact hmul
  -- Orthonormality in `L_2(μ)` gives exact expectations under `ν`
  have hinner_μ : ∀ r s : ℕ, ∫ x, conj (bM r x) * bM s x ∂μ = if r = s then (1 : ℂ) else 0 := by
    intro r s
    have hae : (fun x ↦ conj (bM r x) * bM s x) =ᵐ[μ]
        fun x ↦ ⟪(hb_mem r).toLp (b r) x, (hb_mem s).toLp (b s) x⟫_ℂ := by
      filter_upwards [hbM_ae r, hbM_ae s, (hb_mem r).coeFn_toLp,
        (hb_mem s).coeFn_toLp] with x hr hs hlr hls
      rw [← hr, ← hs, hlr, hls]; simp [RCLike.inner_apply, mul_comm]
    rw [integral_congr_ae hae, ← L2.inner_def, orthonormal_iff_ite.mp hb_ortho r s]
  -- Define finite-block and tail integrands on `D`
  let g_fin (r s : Fin m) (x : D) : ℂ := ((ρ_r x)⁻¹ : ℂ) * (conj (bM r.1 x) * bM s.1 x)
  let g_tail (j k : ℕ) (x : D) : ℂ :=
    ((ρ_r x)⁻¹ : ℂ) * (((σ (m + j) * σ (m + k) : ℝ) : ℂ) *
      (bM (m + j) x * conj (bM (m + k) x)))
  have hρ_inv_meas : Measurable (fun x : D ↦ ((ρ_r x : ℂ)⁻¹)) :=
    (Complex.continuous_ofReal.measurable.comp hρ_r_meas).inv
  have hg_fin_meas : ∀ r s : Fin m, Measurable (g_fin r s) := fun r s ↦
    hρ_inv_meas.mul ((hbM_conj_meas r.1).mul (hbM_meas s.1))
  have hg_tail_meas : ∀ j k : ℕ, Measurable (g_tail j k) := fun j k ↦
    hρ_inv_meas.mul (measurable_const.mul ((hbM_meas (m + j)).mul (hbM_conj_meas (m + k))))
  have hg_fin_mean : ∀ r s : Fin m, ∫ x, g_fin r s x ∂ν = if r = s then (1 : ℂ) else 0 := by
    intro r s
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top_μ]
    have hae : (fun x ↦ ρ_r x • g_fin r s x) =ᵐ[μ] fun x ↦ conj (bM r.1 x) * bM s.1 x := by
      filter_upwards [hρ_lt_top_μ] with x hxtop
      dsimp only [g_fin, ρ_r]
      rw [Complex.real_smul]
      by_cases hρ0 : ρ x = 0
      · have hbr0 : bM r.1 x = 0 := by
          have h := hfin_bound x hxtop.ne
          have hle : ‖bM r.1 x‖ ^ 2 ≤ 0 := by
            refine (Finset.single_le_sum (f :=
              fun k : Fin m ↦ ‖bM k.1 x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)).trans ?_
            simpa [ρ_r, hρ0] using h
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
        simp [hρ0, hbr0]
      · have hpos : 0 < (ρ x).toReal := ENNReal.toReal_pos hρ0 hxtop.ne
        rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
          Complex.ofReal_one, one_mul]
    rw [integral_congr_ae hae, hinner_μ r.1 s.1]
    simp [Fin.ext_iff]
  have hg_fin_memLp : ∀ r s : Fin m, MemLp (g_fin r s) 2 ν := fun r s ↦ by
    refine MemLp.of_bound (hg_fin_meas r s).aestronglyMeasurable (2 * (m : ℝ)) ?_
    filter_upwards [hD₀_ae_ν] with x hx
    have hρ_pos : 0 < ρ_r x := ENNReal.toReal_pos hx.2.1 hx.2.2
    have hbd := hfin_bound x hx.2.2
    have hr_le : ‖bM r.1 x‖ ^ 2 ≤ 2 * (m : ℝ) * ρ_r x :=
      (Finset.single_le_sum (f :=
        fun k : Fin m ↦ ‖bM k.1 x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)).trans hbd
    have hs_le : ‖bM s.1 x‖ ^ 2 ≤ 2 * (m : ℝ) * ρ_r x :=
      (Finset.single_le_sum (f :=
        fun k : Fin m ↦ ‖bM k.1 x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)).trans hbd
    dsimp only [g_fin]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      RCLike.norm_conj]
    have hprod : ‖bM r.1 x‖ * ‖bM s.1 x‖ ≤ 2 * (m : ℝ) * ρ_r x := by
      have hsq : (‖bM r.1 x‖ * ‖bM s.1 x‖) ^ 2 ≤ (2 * (m : ℝ) * ρ_r x) ^ 2 := by
        rw [mul_pow, sq (2 * (m : ℝ) * ρ_r x)]
        exact mul_le_mul hr_le hs_le (sq_nonneg _) (by positivity)
      nlinarith [norm_nonneg (bM r.1 x), norm_nonneg (bM s.1 x), mul_nonneg (by positivity : 0 ≤
        2 * (m : ℝ)) hρ_pos.le]
    calc
      (ρ_r x)⁻¹ * (‖bM r.1 x‖ * ‖bM s.1 x‖) ≤ (ρ_r x)⁻¹ * (2 * (m : ℝ) * ρ_r x) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hρ_pos.le)
      _ = 2 * (m : ℝ) := by field_simp [hρ_pos.ne']
  have hg_tail_mean : ∀ j k : ℕ,
      ∫ x, g_tail j k x ∂ν = if j = k then ((σ (m + j) ^ 2 : ℝ) : ℂ) else 0 := by
    intro j k
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top_μ]
    have hae : (fun x ↦ ρ_r x • g_tail j k x) =ᵐ[μ]
        fun x ↦ ((σ (m + j) * σ (m + k) : ℝ) : ℂ) *
          (conj (bM (m + k) x) * bM (m + j) x) := by
      filter_upwards [hρ_lt_top_μ] with x hxtop
      dsimp only [g_tail, ρ_r]
      rw [Complex.real_smul]
      by_cases hρ0 : ρ x = 0
      · have hσb0 : σ (m + j) * ‖bM (m + j) x‖ = 0 := by
          obtain ⟨hsum, hbd⟩ := htail_bound x hxtop.ne
          have hle : (σ (m + j) * ‖bM (m + j) x‖) ^ 2 ≤ 0 := by
            refine (hsum.le_tsum j (fun _ _ ↦ sq_nonneg _)).trans ?_
            simpa [ρ_r, hρ0] using hbd
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        rcases mul_eq_zero.mp hσb0 with hσ0 | hb0
        · simp [hρ0, hσ0]
        · simp [hρ0, norm_eq_zero.mp hb0]
      · have hpos : 0 < (ρ x).toReal := ENNReal.toReal_pos hρ0 hxtop.ne
        rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
          Complex.ofReal_one, one_mul, mul_comm (bM (m + j) x)]
    rw [integral_congr_ae hae, integral_const_mul, hinner_μ (m + k) (m + j)]
    by_cases hjk : j = k
    · subst hjk; simp [sq]
    · simp [hjk, Ne.symm hjk]
  have hg_tail_memLp : ∀ j k : ℕ, MemLp (g_tail j k) 2 ν := fun j k ↦ by
    refine MemLp.of_bound (hg_tail_meas j k).aestronglyMeasurable (2 * S) ?_
    filter_upwards [hD₀_ae_ν] with x hx
    have hρ_pos : 0 < ρ_r x := ENNReal.toReal_pos hx.2.1 hx.2.2
    obtain ⟨hsum, hbd⟩ := htail_bound x hx.2.2
    have hj_le : (σ (m + j) * ‖bM (m + j) x‖) ^ 2 ≤ 2 * S * ρ_r x :=
      (hsum.le_tsum j (fun _ _ ↦ sq_nonneg _)).trans hbd
    have hk_le : (σ (m + k) * ‖bM (m + k) x‖) ^ 2 ≤ 2 * S * ρ_r x :=
      (hsum.le_tsum k (fun _ _ ↦ sq_nonneg _)).trans hbd
    dsimp only [g_tail]
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le,
      Real.norm_of_nonneg (mul_nonneg (hσ_nonneg _) (hσ_nonneg _)),
      RCLike.norm_conj]
    have hprod : (σ (m + j) * σ (m + k)) * (‖bM (m + j) x‖ * ‖bM (m + k) x‖) ≤
        2 * S * ρ_r x := by
      have hrew : (σ (m + j) * σ (m + k)) * (‖bM (m + j) x‖ * ‖bM (m + k) x‖) =
          (σ (m + j) * ‖bM (m + j) x‖) * (σ (m + k) * ‖bM (m + k) x‖) := by ring
      rw [hrew]
      have hsq : ((σ (m + j) * ‖bM (m + j) x‖) * (σ (m + k) * ‖bM (m + k) x‖)) ^ 2 ≤
          (2 * S * ρ_r x) ^ 2 := by
        rw [mul_pow, sq (2 * S * ρ_r x)]
        exact mul_le_mul hj_le hk_le (sq_nonneg _) (by positivity)
      nlinarith [mul_nonneg (hσ_nonneg (m + j)) (norm_nonneg (bM (m + j) x)),
        mul_nonneg (hσ_nonneg (m + k)) (norm_nonneg (bM (m + k) x)),
        mul_nonneg (by positivity : 0 ≤ 2 * S) hρ_pos.le]
    calc
      (ρ_r x)⁻¹ * (σ (m + j) * σ (m + k) * (‖bM (m + j) x‖ * ‖bM (m + k) x‖))
          ≤ (ρ_r x)⁻¹ * (2 * S * ρ_r x) :=
            mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hρ_pos.le)
      _ = 2 * S := by field_simp [hρ_pos.ne']
  -- Product measure `P = ν^⊗N` and combined Markov potential `F : (Fin N → D) → ℝ≥0∞`
  let P : Measure (Fin N → D) := Measure.pi (fun _ : Fin N ↦ ν)
  have : IsProbabilityMeasure P := inferInstance
  have hP_D₀ : ∀ᵐ X ∂P, ∀ i : Fin N, X i ∈ D₀ := by
    rw [ae_all_iff]
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ ν) i
    exact hmp.quasiMeasurePreserving.ae hD₀_ae_ν
  let F_fin (X : Fin N → D) : ℝ≥0∞ :=
    ∑ r : Fin m, ∑ s : Fin m,
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_fin r s (X i)) - (if r = s then (1 : ℂ) else 0)‖ₑ ^ (2 : ℝ)
  let F_tail (X : Fin N → D) : ℝ≥0∞ :=
    ∑' p : ℕ × ℕ,
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_tail p.1 p.2 (X i)) -
        (if p.1 = p.2 then ((σ (m + p.1) ^ 2 : ℝ) : ℂ) else 0)‖ₑ ^ (2 : ℝ)
  let F (X : Fin N → D) : ℝ≥0∞ :=
    ENNReal.ofReal (ε ^ 2)⁻¹ * F_fin X + ENNReal.ofReal (((m : ℝ) / (δ * S)) ^ 2) * F_tail X
  -- Bound `∫⁻ F_fin ∂P ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * (2 * m)^2)`
  have hF_fin_lint : ∫⁻ X, F_fin X ∂P ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * (2 * (m : ℝ)) ^ 2) := by
    have hmeas_rs : ∀ r s : Fin m, Measurable fun X : Fin N → D ↦
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_fin r s (X i)) - (if r = s then (1 : ℂ) else 0)‖ₑ ^ (2 : ℝ) :=
      fun r s ↦
        (((Finset.measurable_sum _ fun i _ ↦
          (hg_fin_meas r s).comp (measurable_pi_apply i)).const_mul _).sub
          measurable_const).eNorm.pow_const (2 : ℝ)
    dsimp only [F_fin]
    rw [lintegral_finsetSum _ fun r _ ↦ Finset.measurable_sum _ fun s _ ↦ hmeas_rs r s]
    have hterm : ∀ r : Fin m, ∫⁻ X, ∑ s : Fin m,
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_fin r s (X i)) - (if r =
          s then (1 : ℂ) else 0)‖ₑ ^ (2 : ℝ) ∂P ≤
        ∑ s : Fin m, ENNReal.ofReal ((N : ℝ)⁻¹ * ∫ x, ‖g_fin r s x‖ ^ 2 ∂ν) := fun r ↦ by
      rw [lintegral_finsetSum _ fun s _ ↦ hmeas_rs r s]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have h := PaperLib.ProbabilityTheory.pi_empirical_avg_eNorm_sq_le
        (𝕜 := ℂ) (ν := ν) hN (hg_fin_memLp r s)
      simp only [smul_eq_mul] at h
      rwa [hg_fin_mean r s] at h
    refine (Finset.sum_le_sum fun r _ ↦ hterm r).trans ?_
    have hsum_ofReal : ∑ r : Fin m, ∑ s : Fin m,
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∫ x, ‖g_fin r s x‖ ^ 2 ∂ν) =
        ENNReal.ofReal (∑ r : Fin m, ∑ s : Fin m,
          (N : ℝ)⁻¹ * ∫ x, ‖g_fin r s x‖ ^ 2 ∂ν) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr hN_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr hN_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    rw [hsum_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [← Finset.mul_sum]
    have hint_rs : ∀ r s : Fin m, Integrable (fun x ↦ ‖g_fin r s x‖ ^ 2) ν :=
      fun r s ↦ (memLp_two_iff_integrable_sq_norm
        (hg_fin_memLp r s).aestronglyMeasurable).mp (hg_fin_memLp r s)
    simp_rw [← integral_finsetSum _ fun s _ ↦ hint_rs _ s]
    rw [← integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint_rs r s]
    have hpt_le : ∀ᵐ x ∂ν, (∑ r : Fin m, ∑ s : Fin m, ‖g_fin r s x‖ ^ 2) ≤ (2 * (m : ℝ)) ^ 2 := by
      filter_upwards [hD₀_ae_ν] with x hx
      have hρ_pos : 0 < ρ_r x := ENNReal.toReal_pos hx.2.1 hx.2.2
      have hbd := hfin_bound x hx.2.2
      have hsq_eq : ∑ r : Fin m, ∑ s : Fin m, ‖g_fin r s x‖ ^ 2 =
          ((ρ_r x)⁻¹ * ∑ r : Fin m, ‖bM r.1 x‖ ^ 2) ^ 2 := by
        have h1 : ∀ r s : Fin m, ‖g_fin r s x‖ ^ 2 =
            ((ρ_r x)⁻¹ ^ 2) * (‖bM r.1 x‖ ^ 2 * ‖bM s.1 x‖ ^ 2) := fun r s ↦ by
          dsimp only [g_fin]
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
            RCLike.norm_conj, mul_pow, mul_pow]
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, mul_pow]
        ring
      rw [hsq_eq]
      have hle : (ρ_r x)⁻¹ * ∑ r : Fin m, ‖bM r.1 x‖ ^ 2 ≤ 2 * (m : ℝ) := by
        calc
          (ρ_r x)⁻¹ * ∑ r : Fin m, ‖bM r.1 x‖ ^ 2 ≤ (ρ_r x)⁻¹ * (2 * (m : ℝ) * ρ_r x) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hρ_pos.le)
          _ = 2 * (m : ℝ) := by field_simp [hρ_pos.ne']
      exact pow_le_pow_left₀ (by positivity) hle 2
    have hint_le : ∫ x, (∑ r : Fin m, ∑ s : Fin m, ‖g_fin r s x‖ ^ 2) ∂ν ≤ (2 * (m : ℝ)) ^ 2 := by
      calc
        ∫ x, (∑ r : Fin m, ∑ s : Fin m, ‖g_fin r s x‖ ^ 2) ∂ν
            ≤ ∫ _x, (2 * (m : ℝ)) ^ 2 ∂ν :=
          integral_mono_ae
            (integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint_rs r s)
            (integrable_const _) hpt_le
        _ = (2 * (m : ℝ)) ^ 2 := by simp [probReal_univ]
    exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hN_pos.le)
  -- Bound `∫⁻ F_tail ∂P ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * (2 * S)^2)` via Tonelli
  have hF_tail_lint : ∫⁻ X, F_tail X ∂P ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * (2 * S) ^ 2) := by
    have hmeas_p : ∀ p : ℕ × ℕ, Measurable fun X : Fin N → D ↦
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_tail p.1 p.2 (X i)) -
          (if p.1 = p.2 then ((σ (m + p.1) ^ 2 : ℝ) : ℂ) else 0)‖ₑ ^ (2 : ℝ) :=
      fun p ↦
        (((Finset.measurable_sum _ fun i _ ↦
          (hg_tail_meas p.1 p.2).comp (measurable_pi_apply i)).const_mul _).sub
          measurable_const).eNorm.pow_const (2 : ℝ)
    dsimp only [F_tail]
    rw [lintegral_tsum fun p ↦ (hmeas_p p).aemeasurable]
    have hterm : ∀ p : ℕ × ℕ,
        ∫⁻ X, ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_tail p.1 p.2 (X i)) -
          (if p.1 = p.2 then ((σ (m + p.1) ^ 2 : ℝ) : ℂ) else 0)‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal (N : ℝ)⁻¹ * ∫⁻ x, ‖g_tail p.1 p.2 x‖ₑ ^ (2 : ℝ) ∂ν := fun p ↦ by
      have h := PaperLib.ProbabilityTheory.pi_empirical_avg_eNorm_sq_le
        (𝕜 := ℂ) (ν := ν) hN (hg_tail_memLp p.1 p.2)
      simp only [smul_eq_mul] at h
      rw [hg_tail_mean p.1 p.2] at h
      refine h.trans_eq ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le)]
      congr 1
      have hint : Integrable (fun x ↦ ‖g_tail p.1 p.2 x‖ ^ 2) ν :=
        (memLp_two_iff_integrable_sq_norm
          (hg_tail_memLp p.1 p.2).aestronglyMeasurable).mp (hg_tail_memLp p.1 p.2)
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    calc
      ∑' p : ℕ × ℕ, ∫⁻ X, ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_tail p.1 p.2 (X i)) -
          (if p.1 = p.2 then ((σ (m + p.1) ^ 2 : ℝ) : ℂ) else 0)‖ₑ ^ (2 : ℝ) ∂P
          ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (N : ℝ)⁻¹ * ∫⁻ x, ‖g_tail p.1 p.2 x‖ₑ ^ (2 : ℝ) ∂ν :=
        tsum_le_tsum hterm
      _ = ENNReal.ofReal (N : ℝ)⁻¹ * ∫⁻ x, ∑' p : ℕ × ℕ, ‖g_tail p.1 p.2 x‖ₑ ^ (2 : ℝ) ∂ν := by
        have hgt_m : ∀ p : ℕ × ℕ,
            AEMeasurable (fun x : D ↦ ‖g_tail p.1 p.2 x‖ₑ ^ (2 : ℝ)) ν :=
          fun p ↦ ((hg_tail_meas p.1 p.2).eNorm.pow_const (2 : ℝ)).aemeasurable
        rw [ENNReal.tsum_mul_left, ← lintegral_tsum hgt_m]
      _ ≤ ENNReal.ofReal (N : ℝ)⁻¹ * ∫⁻ _x, ENNReal.ofReal ((2 * S) ^ 2) ∂ν := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        filter_upwards [hD₀_ae_ν] with x hx
        have hρ_pos : 0 < ρ_r x := ENNReal.toReal_pos hx.2.1 hx.2.2
        obtain ⟨hsum_x, hbd_x⟩ := htail_bound x hx.2.2
        have hprod_sum : Summable fun p : ℕ × ℕ ↦ ‖g_tail p.1 p.2 x‖ ^ 2 := by
          have h1 : (fun p : ℕ × ℕ ↦ ‖g_tail p.1 p.2 x‖ ^ 2) =
              fun p ↦ ((ρ_r x)⁻¹ ^ 2) *
                ((σ (m + p.1) * ‖bM (m + p.1) x‖) ^ 2 *
                  (σ (m + p.2) * ‖bM (m + p.2) x‖) ^ 2) := by
            ext p; dsimp only [g_tail]
            rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hρ_pos.le,
              Real.norm_of_nonneg (mul_nonneg (hσ_nonneg _) (hσ_nonneg _)),
              RCLike.norm_conj]
            ring
          rw [h1]
          exact (hsum_x.mul_of_nonneg hsum_x (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)).mul_left _
        have htsum_eq : ∑' p : ℕ × ℕ, ‖g_tail p.1 p.2 x‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (∑' p : ℕ × ℕ, ‖g_tail p.1 p.2 x‖ ^ 2) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hprod_sum]
          refine tsum_congr fun p ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
            Real.rpow_two]
        rw [htsum_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hval : ∑' p : ℕ × ℕ, ‖g_tail p.1 p.2 x‖ ^ 2 =
            ((ρ_r x)⁻¹ * ∑' j : ℕ, (σ (m + j) * ‖bM (m + j) x‖) ^ 2) ^ 2 := by
          have h1 : (fun p : ℕ × ℕ ↦ ‖g_tail p.1 p.2 x‖ ^ 2) =
              fun p ↦ ((ρ_r x)⁻¹ ^ 2) *
                ((σ (m + p.1) * ‖bM (m + p.1) x‖) ^ 2 *
                  (σ (m + p.2) * ‖bM (m + p.2) x‖) ^ 2) := by
            ext p; dsimp only [g_tail]
            rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hρ_pos.le,
              Real.norm_of_nonneg (mul_nonneg (hσ_nonneg _) (hσ_nonneg _)),
              RCLike.norm_conj]; ring
          rw [h1, tsum_mul_left,
            (hsum_x.mul_of_nonneg hsum_x (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)).tsum_prod]
          simp_rw [tsum_mul_left, tsum_mul_right]
          ring
        rw [hval]
        have hle : (ρ_r x)⁻¹ * ∑' j : ℕ, (σ (m + j) * ‖bM (m + j) x‖) ^ 2 ≤ 2 * S := by
          calc
            (ρ_r x)⁻¹ * ∑' j : ℕ, (σ (m + j) * ‖bM (m + j) x‖) ^ 2
                ≤ (ρ_r x)⁻¹ * (2 * S * ρ_r x) :=
                  mul_le_mul_of_nonneg_left hbd_x (inv_nonneg.mpr hρ_pos.le)
            _ = 2 * S := by field_simp [hρ_pos.ne']
        exact pow_le_pow_left₀ (by positivity) hle 2
      _ = ENNReal.ofReal ((N : ℝ)⁻¹ * (2 * S) ^ 2) := by
        rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le)]
  -- Combine via Markov: `∫⁻ F ∂P < 1`, hence `∃ X` with `∀ i, X i ∈ D₀` and `F X < 1`
  have hF_lint : ∫⁻ X, F X ∂P < 1 := by
    have hF_fin_m : Measurable F_fin :=
      Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun s _ ↦
        (((Finset.measurable_sum _ fun i _ ↦
          (hg_fin_meas r s).comp (measurable_pi_apply i)).const_mul _).sub
          measurable_const).eNorm.pow_const (2 : ℝ)
    have hF_tail_m : Measurable F_tail :=
      measurable_ennreal_tsum fun p ↦
        (((Finset.measurable_sum _ fun i _ ↦
          (hg_tail_meas p.1 p.2).comp (measurable_pi_apply i)).const_mul _).sub
          measurable_const).eNorm.pow_const (2 : ℝ)
    dsimp only [F]
    rw [lintegral_add_left (hF_fin_m.const_mul _), lintegral_const_mul _ hF_fin_m,
      lintegral_const_mul _ hF_tail_m]
    have hcomb : ENNReal.ofReal (ε ^ 2)⁻¹ * ENNReal.ofReal ((N : ℝ)⁻¹ * (2 * (m : ℝ)) ^ 2) +
        ENNReal.ofReal (((m : ℝ) / (δ * S)) ^ 2) *
          ENNReal.ofReal ((N : ℝ)⁻¹ * (2 * S) ^ 2) < 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
      have hsimp : (ε ^ 2)⁻¹ * ((N : ℝ)⁻¹ * (2 * (m : ℝ)) ^ 2) +
          ((m : ℝ) / (δ * S)) ^ 2 * ((N : ℝ)⁻¹ * (2 * S) ^ 2) =
          4 * (m : ℝ) ^ 2 / (ε ^ 2 * (N : ℝ)) + 4 * (m : ℝ) ^ 2 / (δ ^ 2 * (N : ℝ)) := by
        have hS_ne : S ≠ 0 := hS_pos.ne'
        field_simp [hε.ne', hδ.ne', hN_pos.ne', hS_ne]; ring
      linarith
    exact lt_of_le_of_lt (add_le_add (by gcongr) (by gcongr)) hcomb
  have hex_X : ∃ X : Fin N → D, (∀ i : Fin N, X i ∈ D₀) ∧ F X < 1 := by
    by_contra hall
    push Not at hall
    have hae_ge1 : ∀ᵐ X ∂P, (1 : ℝ≥0∞) ≤ F X := by
      filter_upwards [hP_D₀] with X hXD₀
      exact hall X hXD₀
    have h1_le : (1 : ℝ≥0∞) ≤ ∫⁻ X, F X ∂P := by
      calc
        (1 : ℝ≥0∞) = ∫⁻ _X, (1 : ℝ≥0∞) ∂P := by simp [measure_univ]
        _ ≤ ∫⁻ X, F X ∂P := lintegral_mono_ae hae_ge1
    exact not_lt_of_ge h1_le hF_lint
  obtain ⟨X, hXD₀, hFX⟩ := hex_X
  let ρR : Fin N → ℝ := fun i ↦ ρ_r (X i)
  have hρR_pos : ∀ i : Fin N, 0 < ρR i := fun i ↦ ENNReal.toReal_pos (hXD₀ i).2.1 (hXD₀ i).2.2
  have htail_X : ∀ i : Fin N,
      Summable (fun k : ℕ ↦ (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2) ∧
      ∑' k : ℕ, (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2 ≤ 2 * S * ρR i := fun i ↦ by
    obtain ⟨hsum, hbd⟩ := htail_bound (X i) (hXD₀ i).2.2
    have heq : (fun k : ℕ ↦ (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2) =
        fun k ↦ (σ (m + k) * ‖bM (m + k) (X i)‖) ^ 2 := by
      ext k; rw [(hXD₀ i).1 (m + k)]
    rw [heq]; exact ⟨hsum, hbd⟩
  refine ⟨X, ρR, hρR_pos, htail_X, ?_, ?_⟩
  · have hεF : ENNReal.ofReal (ε ^ 2)⁻¹ * F_fin X < 1 := lt_of_le_of_lt le_self_add hFX
    have hF_eq : F_fin X = ENNReal.ofReal (∑ r : Fin m, ∑ s : Fin m,
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, ((ρR i)⁻¹ : ℂ) *
            (conj (b r.1 (X i)) * b s.1 (X i))) -
          (if r = s then (1 : ℂ) else 0)‖ ^ 2) := by
      dsimp only [F_fin]
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have he : ∀ i : Fin N, g_fin r s (X i) =
          ((ρR i)⁻¹ : ℂ) * (conj (b r.1 (X i)) * b s.1 (X i)) := fun i ↦ by
        dsimp only [g_fin, ρR]; rw [← (hXD₀ i).1 r.1, ← (hXD₀ i).1 s.1]
      simp_rw [he]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [hF_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one] at hεF
    have hlt := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hεF
    have hmul := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hε)
    rwa [mul_inv_cancel_left₀ (sq_pos_of_pos hε).ne', mul_one] at hmul
  · intro K
    have hF_tail_lt : ENNReal.ofReal (((m : ℝ) / (δ * S)) ^ 2) * F_tail X < 1 :=
      lt_of_le_of_lt le_add_self hFX
    have hfin_le : ∑ p ∈ (Finset.range K) ×ˢ (Finset.range K),
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_tail p.1 p.2 (X i)) -
          (if p.1 = p.2 then ((σ (m + p.1) ^ 2 : ℝ) : ℂ) else 0)‖ₑ ^ (2 : ℝ) ≤
        F_tail X :=
      CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ zero_le)
    have hprod_lt : ENNReal.ofReal (((m : ℝ) / (δ * S)) ^ 2) *
        ENNReal.ofReal (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          ‖((N : ℂ)⁻¹ * ∑ i : Fin N, ((ρR i)⁻¹ : ℂ) *
              (((σ (m + j) * σ (m + k) : ℝ) : ℂ) *
                (b (m + j) (X i) * conj (b (m + k) (X i))))) -
            (if j = k then ((σ (m + j) ^ 2 : ℝ) : ℂ) else 0)‖ ^ 2) < 1 := by
      refine lt_of_le_of_lt ?_ hF_tail_lt
      gcongr
      refine le_trans (le_of_eq ?_) hfin_le
      rw [Finset.sum_product,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he : ∀ i : Fin N, g_tail j k (X i) = ((ρR i)⁻¹ : ℂ) *
          (((σ (m + j) * σ (m + k) : ℝ) : ℂ) *
            (b (m + j) (X i) * conj (b (m + k) (X i)))) := fun i ↦ by
        dsimp only [g_tail, ρR]; rw [← (hXD₀ i).1 (m + j), ← (hXD₀ i).1 (m + k)]
      simp_rw [he]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_one] at hprod_lt
    have hlt := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hprod_lt
    have hmul := mul_le_mul_of_nonneg_left hlt.le (sq_nonneg (δ * S / (m : ℝ)))
    have hc : (δ * S / (m : ℝ)) ^ 2 * ((m : ℝ) / (δ * S)) ^ 2 = 1 := by
      have hS_ne : S ≠ 0 := hS_pos.ne'
      rw [div_pow, div_pow]; field_simp [hm_pos.ne', hδ.ne', hS_ne]
    rw [← mul_assoc, hc, one_mul, mul_one] at hmul
    exact hmul

/-- Importance-weighted matrix discretization for an $L_2(\mu)$-orthonormal system `(b, σ)`
with non-increasing singular values: under `0 < ε < 1`, `0 < δ`, positive tail energy `S > 0`,
and `4 * m^2 / (ε^2 * N) + 4 * m^2 / (δ^2 * N) < 1`, there exist nodes `X : Fin N → D` and
positive weights `ρR : Fin N → ℝ` satisfying the pointwise tail bound, truncated tail
Hilbert–Schmidt error `≤ (δ * S / m)^2`, empirical Gram conditioning
`G_N - (1 - ε) I_m ≻ 0`, and normalized tail Gram bounds `0 ⪯ W ⪯ I_N` and
`Re(tr(W)) ≤ (2 / (1 + δ)) * m`. -/
theorem exists_l2_orthonormal_discretization.{u} {D : Type u} [MeasurableSpace D] {μ : Measure D}
    {b : ℕ → D → ℂ} {σ : ℕ → ℝ}
    (hb_mem : ∀ k : ℕ, MemLp (b k) 2 μ)
    (hb_ortho : Orthonormal ℂ fun k : ℕ ↦ (hb_mem k).toLp (b k))
    (hσ_nonneg : ∀ k : ℕ, 0 ≤ σ k)
    (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun k : ℕ ↦ σ k ^ 2)
    {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hS_pos : 0 < ∑' k : ℕ, σ (m + k) ^ 2)
    (hcond : 4 * (m : ℝ) ^ 2 / (ε ^ 2 * (N : ℝ)) + 4 * (m : ℝ) ^ 2 / (δ ^ 2 * (N : ℝ)) < 1) :
    let S := ∑' k : ℕ, σ (m + k) ^ 2
    let τ := max (σ m ^ 2) (S / (m : ℝ))
    ∃ (X : Fin N → D) (ρR : Fin N → ℝ),
      (∀ i : Fin N, 0 < ρR i) ∧
      (∀ i : Fin N, ∑' k : ℕ, (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2 ≤ 2 * S * ρR i) ∧
      (∀ K : ℕ, ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, ((ρR i)⁻¹ : ℂ) *
            (((σ (m + j) * σ (m + k) : ℝ) : ℂ) *
              (b (m + j) (X i) * conj (b (m + k) (X i))))) -
          (if j = k then ((σ (m + j) ^ 2 : ℝ) : ℂ) else 0)‖ ^ 2 ≤
          (δ * S / (m : ℝ)) ^ 2) ∧
      let v : Fin N → (Fin m → ℂ) := fun i r ↦ conj (b r.1 (X i))
      let G_N : Matrix (Fin m) (Fin m) ℂ :=
        ∑ i : Fin N, ((((N : ℝ) * ρR i)⁻¹ : ℝ) : ℂ) • rankOneMat (v i)
      let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i₁ i₂ ↦
        ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
          ∑' k : ℕ, ((σ (m + k) ^ 2 : ℝ) : ℂ) *
            b (m + k) (X i₁) * conj (b (m + k) (X i₂))
      (G_N - ((1 - ε : ℝ) : ℂ) • 1).PosDef ∧
      W.PosSemidef ∧ (1 - W).PosSemidef ∧ (W.trace).re ≤ (2 / (1 + δ)) * (m : ℝ) := by
  classical
  intro S τ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hτ_ge_Sm : S / (m : ℝ) ≤ τ := le_max_right _ _
  have hτ_ge_σm : σ m ^ 2 ≤ τ := le_max_left _ _
  have hτ_pos : 0 < τ := lt_of_lt_of_le (div_pos hS_pos hm_pos) hτ_ge_Sm
  obtain ⟨X, ρR, hρR_pos, htail_X, hfin_lt_raw, htail_lt_raw⟩ :=
    exists_l2_orthonormal_good_sample hb_mem hb_ortho hσ_nonneg hσ_sum hN hm hε hδ hS_pos hcond
  let g_tailX (j k : ℕ) (i : Fin N) : ℂ := ((ρR i)⁻¹ : ℂ) *
    (((σ (m + j) * σ (m + k) : ℝ) : ℂ) *
      (b (m + j) (X i) * conj (b (m + k) (X i))))
  have hW_sum : ∀ i₁ i₂ : Fin N, Summable fun k : ℕ ↦
      ((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) * conj (b (m + k) (X i₂)) := fun i₁ i₂ ↦ by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((htail_X i₁).1.add (htail_X i₂).1).mul_left (1 / 2 : ℝ))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      RCLike.norm_conj]
    nlinarith [sq_nonneg (σ (m + k) * ‖b (m + k) (X i₁)‖ - σ (m + k) * ‖b (m + k) (X i₂)‖)]
  let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i₁ i₂ ↦
    ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
      ∑' k : ℕ, ((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) * conj (b (m + k) (X i₂))
  have hW_herm : W.IsHermitian := by
    ext i₁ i₂
    simp only [W, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_mul,
      Complex.conj_ofReal]
    rw [Complex.conj_tsum]
    congr 1
    · congr 1; ring
    · refine tsum_congr fun k ↦ ?_
      simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring
  refine ⟨X, ρR, hρR_pos, fun i ↦ (htail_X i).2, htail_lt_raw, ?_, ?_, ?_, ?_⟩
  -- 1. Prove `(G_N - (1 - ε) • 1).PosDef` from `‖G_N - 1‖_F^2 < ε^2`
  · set v : Fin N → (Fin m → ℂ) := fun i r ↦ conj (b r.1 (X i))
    set G_N : Matrix (Fin m) (Fin m) ℂ :=
      ∑ i : Fin N, ((((N : ℝ) * ρR i)⁻¹ : ℝ) : ℂ) • rankOneMat (v i)
    have hG_herm : G_N.IsHermitian := by
      dsimp only [G_N]
      have hsum : ∀ s : Finset (Fin N),
          (∑ i ∈ s, ((((N : ℝ) * ρR i)⁻¹ : ℝ) : ℂ) • rankOneMat (v i)).PosSemidef := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using Matrix.PosSemidef.zero
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact ((posSemidef_rankOneMat (v a)).smul (Complex.zero_le_real.mpr
            (inv_nonneg.mpr (mul_pos hN_pos (hρR_pos a)).le))).add ih
      exact (hsum Finset.univ).1
    have hF_fin_lt : ∑ r : Fin m, ∑ s : Fin m, ‖(G_N - 1) r s‖ ^ 2 < ε ^ 2 := by
      have heq : ∀ r s : Fin m, (G_N - 1) r s =
          ((N : ℂ)⁻¹ * ∑ i : Fin N, ((ρR i)⁻¹ : ℂ) *
            (conj (b r.1 (X i)) * b s.1 (X i))) -
          (if r = s then (1 : ℂ) else 0) := fun r s ↦ by
        simp only [Matrix.sub_apply, Matrix.one_apply, G_N, Matrix.sum_apply, Matrix.smul_apply,
          rankOneMat_apply, v, starRingEnd_self_apply, smul_eq_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      simp_rw [heq]; exact hfin_lt_raw
    have h1ε_herm :
        (((1 - ε : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian := by
      ext i j; by_cases h : i = j <;> simp [h, eq_comm]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hG_herm.sub h1ε_herm, fun y hy ↦ ?_⟩
    have hy_pos : 0 < ∑ r : Fin m, ‖y r‖ ^ 2 := by
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hy
      exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr₀))
        (Finset.single_le_sum (f :=
          fun r : Fin m ↦ ‖y r‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))
    have hsplit : star y ⬝ᵥ ((G_N - ((1 - ε : ℝ) : ℂ) • 1) *ᵥ y) =
        (ε : ℂ) * (star y ⬝ᵥ y) + star y ⬝ᵥ ((G_N - 1) *ᵥ y) := by
      have hm1 : (G_N - ((1 - ε : ℝ) : ℂ) • 1) = (ε : ℂ) • 1 + (G_N - 1) := by
        ext r s; simp; ring
      rw [hm1, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hre_inner : star y ⬝ᵥ ((G_N - ((1 - ε : ℝ) : ℂ) • 1) *ᵥ y) =
        (((star y ⬝ᵥ ((G_N - ((1 - ε : ℝ) : ℂ) • 1) *ᵥ y)).re : ℝ) : ℂ) :=
      isHermitian_re_dotProduct (hG_herm.sub h1ε_herm) y
    rw [hre_inner]
    refine Complex.zero_lt_real.mpr ?_
    have hyy_re : (star y ⬝ᵥ y).re = ∑ r : Fin m, ‖y r‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← ofReal_norm_sq, Complex.ofReal_re]
    rw [hsplit, Complex.add_re, Complex.re_ofReal_mul, hyy_re]
    have hle_abs : -(star y ⬝ᵥ ((G_N - 1) *ᵥ y)).re ≤ ‖star y ⬝ᵥ ((G_N - 1) *ᵥ y)‖ := by
      calc
        -(star y ⬝ᵥ ((G_N - 1) *ᵥ y)).re = (-(star y ⬝ᵥ ((G_N - 1) *ᵥ y))).re := by simp
        _ ≤ ‖-(star y ⬝ᵥ ((G_N - 1) *ᵥ y))‖ := Complex.re_le_norm _
        _ = ‖star y ⬝ᵥ ((G_N - 1) *ᵥ y)‖ := norm_neg _
    have hdiff_strict : ‖star y ⬝ᵥ ((G_N - 1) *ᵥ y)‖ < ε * ∑ r : Fin m, ‖y r‖ ^ 2 := by
      have hcs1 : ‖star y ⬝ᵥ ((G_N - 1) *ᵥ y)‖ ^ 2 < (ε * ∑ r : Fin m, ‖y r‖ ^ 2) ^ 2 := by
        have hcs : ‖star y ⬝ᵥ ((G_N - 1) *ᵥ y)‖ ^ 2 ≤
            (∑ r : Fin m, ∑ s : Fin m, ‖(G_N - 1) r s‖ ^ 2) * (∑ r : Fin m, ‖y r‖ ^ 2) ^ 2 := by
          have hsum_eq : star y ⬝ᵥ ((G_N - 1) *ᵥ y) =
              ∑ p : Fin m × Fin m, (G_N - 1) p.1 p.2 * (conj (y p.1) * y p.2) := by
            rw [Fintype.sum_prod_type]
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
          rw [hsum_eq]
          calc
            ‖∑ p : Fin m × Fin m, (G_N - 1) p.1 p.2 * (conj (y p.1) * y p.2)‖ ^ 2
                ≤ (∑ p : Fin m × Fin m, ‖(G_N - 1) p.1 p.2‖ * (‖y p.1‖ * ‖y p.2‖)) ^ 2 := by
                  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
                  exact Finset.sum_congr rfl fun p _ ↦ by rw [norm_mul, norm_mul, RCLike.norm_conj]
            _ ≤ (∑ p : Fin m × Fin m, ‖(G_N - 1) p.1 p.2‖ ^ 2) *
                  (∑ p : Fin m × Fin m, (‖y p.1‖ * ‖y p.2‖) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
            _ = (∑ r : Fin m, ∑ s : Fin m, ‖(G_N - 1) r s‖ ^ 2) * (∑ r : Fin m, ‖y r‖ ^ 2) ^ 2 := by
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; congr 1
              simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        exact lt_of_le_of_lt hcs (by
          have hpos2 : 0 < (∑ r : Fin m, ‖y r‖ ^ 2) ^ 2 := sq_pos_of_pos hy_pos
          have := mul_lt_mul_of_pos_right hF_fin_lt hpos2
          rwa [← mul_pow] at this)
      nlinarith [norm_nonneg (star y ⬝ᵥ ((G_N - 1) *ᵥ y)), mul_nonneg hε.le hy_pos.le]
    linarith
  -- 2. Prove `W.PosSemidef`
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hW_herm, fun a ↦ ?_⟩
    have hquad : star a ⬝ᵥ (W *ᵥ a) =
        ((((1 + δ) * τ * (N : ℝ))⁻¹ * ∑' k : ℕ,
          ‖∑ i : Fin N, a i * (((Real.sqrt (ρR i))⁻¹ * σ (m + k) : ℝ) : ℂ) *
            conj (b (m + k) (X i))‖ ^ 2 : ℝ) : ℂ) := by
      have hterm_sum : ∀ i₁ i₂ : Fin N, Summable fun k : ℕ ↦
          conj (a i₁) * a i₂ *
            ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
            (((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) * conj (b (m + k) (X i₂))) :=
        fun i₁ i₂ ↦ (hW_sum i₁ i₂).mul_left _
      have htsum_eq : ∑ i₁ : Fin N, ∑ i₂ : Fin N,
          conj (a i₁) * ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ :
            ℝ) : ℂ) * (∑' k : ℕ, ((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) *
              conj (b (m + k) (X i₂))) * a i₂ =
          ∑' k : ℕ, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
            conj (a i₁) * a i₂ *
              ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
              (((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) * conj (b (m + k) (X i₂))) := by
        rw [Summable.tsum_finsetSum fun i₁ _ ↦ summable_sum fun i₂ _ ↦ hterm_sum i₁ i₂]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Summable.tsum_finsetSum fun i₂ _ ↦ hterm_sum i₁ i₂]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [tsum_mul_left]; ring
      simp only [dotProduct, Matrix.mulVec, W, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        Finset.mul_sum]
      have hrew : (∑ i₁ : Fin N, ∑ i₂ : Fin N, conj (a i₁) *
          (((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
            (∑' k : ℕ, ((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) *
              conj (b (m + k) (X i₂))) * a i₂)) =
          ∑ i₁ : Fin N, ∑ i₂ : Fin N, conj (a i₁) *
            ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
            (∑' k : ℕ, ((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) *
              conj (b (m + k) (X i₂))) * a i₂ :=
        Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
      rw [hrew, htsum_eq, Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [ofReal_norm_sq, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      push_cast
      have h1 : (((1 + δ : ℝ) : ℂ) * (τ : ℂ) * (N : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h1δ_pos.ne')
          (Complex.ofReal_ne_zero.mpr hτ_pos.ne')) (Nat.cast_ne_zero.mpr hN.ne')
      have h1' : ((1 + (δ : ℂ)) * (τ : ℂ) * (N : ℂ)) ≠ 0 := by
        simpa [Complex.ofReal_add, Complex.ofReal_one] using h1
      have h2 : (Real.sqrt (ρR i₁) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hρR_pos i₁)).ne'
      have h3 : (Real.sqrt (ρR i₂) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hρR_pos i₂)).ne'
      field_simp [h1', h2, h3]
    rw [hquad]
    exact Complex.zero_le_real.mpr (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _))
  -- 3. Prove `(1 - W).PosSemidef` from truncated Hilbert–Schmidt error `≤ (δ * S / m)^2`
  · have hHS_lt : ∀ K : ℕ,
        ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_tailX j k i) -
            (if j = k then ((σ (m + j) ^ 2 : ℝ) : ℂ) else 0)‖ ^ 2 ≤ (δ * τ) ^ 2 := fun K ↦ by
      refine (htail_lt_raw K).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hτ_ge_Sm hδ.le
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub hW_herm, fun a ↦ ?_⟩
    have hre_id : star a ⬝ᵥ ((1 - W) *ᵥ a) = (((star a ⬝ᵥ ((1 - W) *ᵥ a)).re : ℝ) : ℂ) :=
      isHermitian_re_dotProduct (Matrix.isHermitian_one.sub hW_herm) a
    rw [hre_id]
    refine Complex.zero_le_real.mpr ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have haa : (star a ⬝ᵥ a).re = ∑ i : Fin N, ‖a i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← ofReal_norm_sq, Complex.ofReal_re]
    rw [haa, sub_nonneg]
    let Ta : ℕ → ℂ := fun k ↦
      ((Real.sqrt (N : ℝ))⁻¹ : ℂ) * ∑ i : Fin N,
        a i * (((Real.sqrt (ρR i))⁻¹ * σ (m + k) : ℝ) : ℂ) * conj (b (m + k) (X i))
    have hTa_summable : Summable fun k : ℕ ↦ ‖Ta k‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (summable_sum (s := Finset.univ) fun i _ ↦ ((htail_X i).1.mul_left
          (((N : ℝ)⁻¹ * (N : ℝ)) * (‖a i‖ ^ 2 * (ρR i)⁻¹))))
      dsimp only [Ta]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]
      have hcs : ‖∑ i : Fin N, a i * (((Real.sqrt (ρR i))⁻¹ * σ (m + k) : ℝ) : ℂ) *
          conj (b (m + k) (X i))‖ ^ 2 ≤
          (N : ℝ) * ∑ i : Fin N, ‖a i‖ ^ 2 * (ρR i)⁻¹ *
            (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2 := by
        calc
          ‖∑ i : Fin N, a i * (((Real.sqrt (ρR i))⁻¹ * σ (m + k) : ℝ) : ℂ) *
              conj (b (m + k) (X i))‖ ^ 2
              ≤ (∑ i : Fin N, (1 : ℝ) * (‖a i‖ * (Real.sqrt (ρR i))⁻¹ *
                  (σ (m + k) * ‖b (m + k) (X i)‖))) ^ 2 := by
                refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [one_mul, norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
                  Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
                    (hσ_nonneg _))]; ring
          _ ≤ (∑ _ : Fin N, (1 : ℝ) ^ 2) * ∑ i : Fin N,
                (‖a i‖ * (Real.sqrt (ρR i))⁻¹ * (σ (m + k) * ‖b (m + k) (X i)‖)) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = (N : ℝ) * ∑ i : Fin N, ‖a i‖ ^ 2 * (ρR i)⁻¹ *
                (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2 := by
            simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (hρR_pos i).le]
      calc
        (N : ℝ)⁻¹ * ‖∑ i : Fin N, a i * (((Real.sqrt (ρR i))⁻¹ * σ (m + k) : ℝ) : ℂ) *
            conj (b (m + k) (X i))‖ ^ 2
            ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ∑ i : Fin N, ‖a i‖ ^ 2 * (ρR i)⁻¹ *
                (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hN_pos.le)
        _ = ∑ i : Fin N, (N : ℝ)⁻¹ * (N : ℝ) * (‖a i‖ ^ 2 * (ρR i)⁻¹) *
              (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2 := by
          rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hWa_eq : (star a ⬝ᵥ (W *ᵥ a)).re = ((1 + δ) * τ)⁻¹ * ∑' k : ℕ, ‖Ta k‖ ^ 2 := by
      have hterm_sum : ∀ i₁ i₂ : Fin N, Summable fun k : ℕ ↦
          conj (a i₁) * a i₂ *
            ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
            (((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) * conj (b (m + k) (X i₂))) :=
        fun i₁ i₂ ↦ (hW_sum i₁ i₂).mul_left _
      have hquad : star a ⬝ᵥ (W *ᵥ a) =
          ((((1 + δ) * τ)⁻¹ * ∑' k : ℕ, ‖Ta k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, W, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
          Finset.mul_sum]
        have hrew : (∑ i₁ : Fin N, ∑ i₂ : Fin N, conj (a i₁) *
            (((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
              (∑' k : ℕ, ((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) *
                conj (b (m + k) (X i₂))) * a i₂)) =
            ∑' k : ℕ, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
              conj (a i₁) * a i₂ *
                ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
                (((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i₁) * conj (b (m + k) (X i₂))) := by
          rw [Summable.tsum_finsetSum fun i₁ _ ↦ summable_sum fun i₂ _ ↦ hterm_sum i₁ i₂]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Summable.tsum_finsetSum fun i₂ _ ↦ hterm_sum i₁ i₂]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [tsum_mul_left]; ring
        rw [hrew, Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        dsimp only [Ta]
        rw [ofReal_norm_sq, map_mul, map_inv₀, Complex.conj_ofReal, map_sum,
          mul_mul_mul_comm, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
        have hsqrtN : ((Real.sqrt (N : ℝ))⁻¹ : ℂ) * ((Real.sqrt (N : ℝ))⁻¹ : ℂ) = (N : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN_pos.le,
            Complex.ofReal_inv, Complex.ofReal_natCast]
        have hinv : ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) :
            ℂ) =
            ((((1 + δ) * τ)⁻¹ : ℝ) : ℂ) * (N : ℂ)⁻¹ *
              ((Real.sqrt (ρR i₁))⁻¹ : ℂ) * ((Real.sqrt (ρR i₂))⁻¹ : ℂ) := by
          push_cast
          have h1 : (((1 + δ : ℝ) : ℂ) * (τ : ℂ)) ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr h1δ_pos.ne')
              (Complex.ofReal_ne_zero.mpr hτ_pos.ne')
          have h2 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          have h3 : (Real.sqrt (ρR i₁) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hρR_pos i₁)).ne'
          have h4 : (Real.sqrt (ρR i₂) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hρR_pos i₂)).ne'
          field_simp [h1, h2, h3, h4]
        rw [hinv, ← hsqrtN]; push_cast; ring
      rw [hquad, Complex.ofReal_re]
    rw [hWa_eq]
    have hpartial : ∀ K : ℕ,
        ∑ k ∈ Finset.range K, ‖Ta k‖ ^ 2 ≤ (1 + δ) * τ * ∑ i : Fin N, ‖a i‖ ^ 2 := by
      intro K
      set SK := ∑ k ∈ Finset.range K, ‖Ta k‖ ^ 2
      by_cases hSK0 : SK = 0
      · rw [hSK0]; positivity
      · have hSK_pos : 0 < SK :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hSK0)
        let w : Fin N → ℂ := fun i ↦
          ((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) *
            ∑ k ∈ Finset.range K, conj (Ta k) * ((σ (m + k) : ℝ) : ℂ) *
              conj (b (m + k) (X i))
        have hSK_eq : (SK : ℂ) = ∑ i : Fin N, a i * w i := by
          dsimp only [SK, w]
          simp only [Complex.ofReal_sum, Complex.ofReal_pow]
          have h1 : ∑ k ∈ Finset.range K, (‖Ta k‖ : ℂ) ^ 2 =
              ∑ k ∈ Finset.range K, conj (Ta k) * Ta k :=
            Finset.sum_congr rfl fun k _ ↦ (RCLike.conj_mul (Ta k)).symm
          rw [h1]
          simp only [Ta, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hsq : ((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) =
              ((Real.sqrt (N : ℝ))⁻¹ : ℂ) * ((Real.sqrt (ρR i))⁻¹ : ℂ) := by
            rw [Real.sqrt_mul hN_pos.le, Complex.ofReal_mul, mul_inv]
          rw [hsq]; push_cast; ring
        have hcs : SK ^ 2 ≤ (∑ i : Fin N, ‖a i‖ ^ 2) * (∑ i : Fin N, ‖w i‖ ^ 2) := by
          have hle : SK ≤ ∑ i : Fin N, ‖a i‖ * ‖w i‖ := by
            have h1 : ‖(SK : ℂ)‖ ≤ ∑ i : Fin N, ‖a i * w i‖ := by
              rw [hSK_eq]; exact norm_sum_le _ _
            rw [Complex.norm_real, Real.norm_of_nonneg hSK_pos.le] at h1
            exact h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_mul _ _)
          exact (pow_le_pow_left₀ hSK_pos.le hle 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
        have hw_bound : ∑ i : Fin N, ‖w i‖ ^ 2 ≤ (1 + δ) * τ * SK := by
          have hcomplex : ((∑ i : Fin N, ‖w i‖ ^ 2 : ℝ) : ℂ) =
              ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
                (Ta j * conj (Ta k)) * ((N : ℂ)⁻¹ * ∑ i : Fin N, g_tailX j k i) := by
            simp only [Complex.ofReal_sum, Complex.ofReal_pow]
            have h1 : ∑ i : Fin N, (‖w i‖ : ℂ) ^ 2 = ∑ i : Fin N, conj (w i) * w i :=
              Finset.sum_congr rfl fun i _ ↦ (RCLike.conj_mul (w i)).symm
            rw [h1]
            have h2 : ∀ i : Fin N, conj (w i) * w i =
                ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
                  (Ta j * conj (Ta k)) * ((N : ℂ)⁻¹ * g_tailX j k i) := fun i ↦ by
              dsimp only [w, g_tailX]
              rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, mul_mul_mul_comm,
                Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
              have hsq : ((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) *
                  ((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) =
                  (N : ℂ)⁻¹ * ((ρR i)⁻¹ : ℂ) := by
                rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
                  Real.mul_self_sqrt (mul_pos hN_pos (hρR_pos i)).le, mul_inv]
                push_cast; rfl
              rw [hsq]; push_cast; ring
            simp_rw [h2]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          let diagSum : ℂ := ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
            (Ta j * conj (Ta k)) * (if j = k then ((σ (m + j) ^ 2 : ℝ) : ℂ) else 0)
          let errSum : ℂ := ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
            (Ta j * conj (Ta k)) * (((N : ℂ)⁻¹ * ∑ i : Fin N, g_tailX j k i) -
              (if j = k then ((σ (m + j) ^ 2 : ℝ) : ℂ) else 0))
          have hsplit : ((∑ i : Fin N, ‖w i‖ ^ 2 : ℝ) : ℂ) = diagSum + errSum := by
            rw [hcomplex]; dsimp only [diagSum, errSum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          have hdiag_le : diagSum.re ≤ τ * SK := by
            have hd_eq : diagSum =
                ((∑ j ∈ Finset.range K, σ (m + j) ^ 2 * ‖Ta j‖ ^ 2 : ℝ) : ℂ) := by
              dsimp only [diagSum]
              simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single j]
              · simp only [↓reduceIte]
                rw [mul_comm (Ta j), ← ofReal_norm_sq, Complex.ofReal_pow]; ring
              · intro k _ hkj; simp [Ne.symm hkj]
              · intro hnot; exact absurd (by assumption) hnot
            rw [hd_eq, Complex.ofReal_re]
            calc
              ∑ j ∈ Finset.range K, σ (m + j) ^ 2 * ‖Ta j‖ ^ 2
                  ≤ ∑ j ∈ Finset.range K, τ * ‖Ta j‖ ^ 2 := by
                    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                    exact (pow_le_pow_left₀ (hσ_nonneg _)
                      (hσ_anti (Nat.le_add_right m j)) 2).trans hτ_ge_σm
              _ = τ * SK := (Finset.mul_sum _ _ _).symm
          have herr_le : errSum.re ≤ (δ * τ) * SK := by
            refine (Complex.re_le_norm errSum).trans ?_
            have hcs_err : ‖errSum‖ ^ 2 ≤ (δ * τ) ^ 2 * SK ^ 2 := by
              dsimp only [errSum]
              rw [← Finset.sum_product']
              calc
                ‖∑ p ∈ (Finset.range K) ×ˢ (Finset.range K),
                    (Ta p.1 * conj (Ta p.2)) * (((N : ℂ)⁻¹ * ∑ i : Fin N, g_tailX p.1 p.2 i) -
                      (if p.1 = p.2 then ((σ (m + p.1) ^ 2 : ℝ) : ℂ) else 0))‖ ^ 2
                    ≤ (∑ p ∈ (Finset.range K) ×ˢ (Finset.range K),
                        (‖Ta p.1‖ * ‖Ta p.2‖) *
                          ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_tailX p.1 p.2 i) -
                            (if p.1 = p.2 then ((σ (m + p.1) ^ 2 : ℝ) : ℂ) else 0)‖) ^ 2 := by
                      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
                      exact Finset.sum_congr rfl fun p _ ↦ by
                        rw [norm_mul, norm_mul, RCLike.norm_conj]
                _ ≤ (∑ p ∈ (Finset.range K) ×ˢ (Finset.range K), (‖Ta p.1‖ * ‖Ta p.2‖) ^ 2) *
                      (∑ p ∈ (Finset.range K) ×ˢ (Finset.range K),
                        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_tailX p.1 p.2 i) -
                          (if p.1 = p.2 then ((σ (m + p.1) ^ 2 : ℝ) : ℂ) else 0)‖ ^ 2) :=
                  Finset.sum_mul_sq_le_sq_mul_sq _ _ _
                _ = SK ^ 2 * (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
                      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g_tailX j k i) -
                        (if j = k then ((σ (m + j) ^ 2 : ℝ) : ℂ) else 0)‖ ^ 2) := by
                  rw [Finset.sum_product, Finset.sum_product]
                  congr 1
                  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
                  rw [sq]
                _ ≤ SK ^ 2 * (δ * τ) ^ 2 := mul_le_mul_of_nonneg_left (hHS_lt K) (sq_nonneg _)
                _ = (δ * τ) ^ 2 * SK ^ 2 := mul_comm _ _
            nlinarith [norm_nonneg errSum, mul_nonneg (mul_nonneg hδ.le hτ_pos.le) hSK_pos.le]
          have hre := congrArg Complex.re hsplit
          rw [Complex.ofReal_re, Complex.add_re] at hre
          linarith
        have hSK_sq : SK * SK ≤ ((1 + δ) * τ * ∑ i : Fin N, ‖a i‖ ^ 2) * SK := by
          have h1 := hcs.trans
            (mul_le_mul_of_nonneg_left hw_bound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          linarith [show SK ^ 2 = SK * SK by ring]
        exact le_of_mul_le_mul_right hSK_sq hSK_pos
    have htsum_le : ∑' k : ℕ, ‖Ta k‖ ^ 2 ≤ (1 + δ) * τ * ∑ i : Fin N, ‖a i‖ ^ 2 :=
      le_of_tendsto hTa_summable.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial)
    calc
      ((1 + δ) * τ)⁻¹ * ∑' k : ℕ, ‖Ta k‖ ^ 2
          ≤ ((1 + δ) * τ)⁻¹ * ((1 + δ) * τ * ∑ i : Fin N, ‖a i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
      _ = ∑ i : Fin N, ‖a i‖ ^ 2 := by field_simp [h1δ_pos.ne', hτ_pos.ne']
  -- 4. Prove `(W.trace).re ≤ (2 / (1 + δ)) * m`
  · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Complex.re_sum]
    have hterm : ∀ i : Fin N,
        (((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i) * Real.sqrt (ρR i))⁻¹ : ℝ) : ℂ) *
          ∑' k : ℕ, ((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i) *
            conj (b (m + k) (X i))).re ≤ (2 / (1 + δ)) * (m : ℝ) / (N : ℝ) := fun i ↦ by
      have htsum_real : ∑' k : ℕ, ((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i) *
          conj (b (m + k) (X i)) =
          ((∑' k : ℕ, (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun k ↦ ?_
        rw [mul_pow, Complex.ofReal_mul, ofReal_norm_sq]; ring
      rw [htsum_real, ← Complex.ofReal_mul, Complex.ofReal_re,
        mul_assoc ((1 + δ) * τ * (N : ℝ)), Real.mul_self_sqrt (hρR_pos i).le]
      calc
        ((1 + δ) * τ * (N : ℝ) * ρR i)⁻¹ *
            ∑' k : ℕ, (σ (m + k) * ‖b (m + k) (X i)‖) ^ 2
            ≤ ((1 + δ) * τ * (N : ℝ) * ρR i)⁻¹ * (2 * S * ρR i) :=
          mul_le_mul_of_nonneg_left (htail_X i).2
            (inv_nonneg.mpr (mul_nonneg (by positivity) (hρR_pos i).le))
        _ = (2 / (1 + δ)) * (S / τ) / (N : ℝ) := by
          field_simp [h1δ_pos.ne', hτ_pos.ne', hN_pos.ne', (hρR_pos i).ne']
        _ ≤ (2 / (1 + δ)) * (m : ℝ) / (N : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hN_pos.le
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hτ_pos]
          have := (div_le_iff₀ hm_pos).mp hτ_ge_Sm
          linarith
    calc
      ∑ i : Fin N, (((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i) * Real.sqrt (ρR i))⁻¹ : ℝ) : ℂ) *
          ∑' k : ℕ, ((σ (m + k) ^ 2 : ℝ) : ℂ) * b (m + k) (X i) *
            conj (b (m + k) (X i))).re
          ≤ ∑ _ : Fin N, (2 / (1 + δ)) * (m : ℝ) / (N : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (2 / (1 + δ)) * (m : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- Importance-weighted discretization of a Mercer expansion `M` to `N` nodes:
under `0 < ε < 1`, `0 < δ`, positive tail energy `S = ∑' k, σ_{m+k}^2 > 0`, and
`4 * m^2 / (ε^2 * N) + 4 * m^2 / (δ^2 * N) < 1`, there exist nodes `X : Fin N → D` and positive
weights `ρR : Fin N → ℝ` satisfying the pointwise tail bound, truncated tail Hilbert–Schmidt
error `≤ (δ * S / m)^2`, empirical `m × m` Gram conditioning `G_N - (1 - ε) I_m ≻ 0`, and
normalized tail Gram matrix bounds `0 ⪯ W ⪯ I_N` and `Re(tr(W)) ≤ (2 / (1 + δ)) * m` (with `W`
scaled by `((1 + δ) τ N √(ρ_i ρ_j))⁻¹`). -/
theorem exists_mercer_discretization.{u, v} {D : Type u} [MeasurableSpace D] {μ : Measure D}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
    (M : MercerExpansion μ H) {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hS_pos : 0 < ∑' k : ℕ, M.singularVal (m + k) ^ 2)
    (hcond : 4 * (m : ℝ) ^ 2 / (ε ^ 2 * (N : ℝ)) + 4 * (m : ℝ) ^ 2 / (δ ^ 2 * (N : ℝ)) < 1) :
    let S := ∑' k : ℕ, M.singularVal (m + k) ^ 2
    let τ := max (M.singularVal m ^ 2) (S / (m : ℝ))
    ∃ (X : Fin N → D) (ρR : Fin N → ℝ),
      (∀ i : Fin N, 0 < ρR i) ∧
      (∀ i : Fin N, ∑' k : ℕ, (M.singularVal (m + k) * ‖M.basisFun (m + k) (X i)‖) ^ 2 ≤
        2 * S * ρR i) ∧
      (∀ K : ℕ, ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, ((ρR i)⁻¹ : ℂ) *
            (((M.singularVal (m + j) * M.singularVal (m + k) : ℝ) : ℂ) *
              (M.basisFun (m + j) (X i) * conj (M.basisFun (m + k) (X i))))) -
          (if j = k then ((M.singularVal (m + j) ^ 2 : ℝ) : ℂ) else 0)‖ ^ 2 ≤
          (δ * S / (m : ℝ)) ^ 2) ∧
      let v : Fin N → (Fin m → ℂ) := fun i r ↦ conj (M.basisFun r.1 (X i))
      let G_N : Matrix (Fin m) (Fin m) ℂ :=
        ∑ i : Fin N, ((((N : ℝ) * ρR i)⁻¹ : ℝ) : ℂ) • rankOneMat (v i)
      let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i₁ i₂ ↦
        ((((1 + δ) * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
          ∑' k : ℕ, ((M.singularVal (m + k) ^ 2 : ℝ) : ℂ) *
            M.basisFun (m + k) (X i₁) * conj (M.basisFun (m + k) (X i₂))
      (G_N - ((1 - ε : ℝ) : ℂ) • 1).PosDef ∧
      W.PosSemidef ∧ (1 - W).PosSemidef ∧ (W.trace).re ≤ (2 / (1 + δ)) * (m : ℝ) :=
  exists_l2_orthonormal_discretization M.memLp_basisFun M.orthonormal_basisFun
    M.singularVal_nonneg M.singularVal_antitone M.summable_singularVal_sq
    hN hm hε hε1 hδ hS_pos hcond

end PaperLib.Approximation
