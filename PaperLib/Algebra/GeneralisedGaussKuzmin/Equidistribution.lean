module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import PaperLib.Algebra.GeneralisedGaussKuzmin.LipschitzContraction

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Quantitative Generalised Gauss–Kuzmin Equidistribution Theorems

This module establishes the quantitative geometric equidistribution theorems for the one-parameter
family of generalised Gauss transformations `GenContFract.genGaussMap` (`N ≥ 1`), their normalized
Markov operators `GenContFract.genGaussMarkovOp`, and their Ruelle–Perron–Frobenius transfer
operators `GenContFract.genGaussTransferOp`:

- Stationary `genGaussDensity N` expectation invariance of `genGaussMarkovOp N` for bounded
  measurable, continuous, and Lipschitz observables on `[0, 1]`.
- Geometric uniform convergence of `n`-fold iterates `(genGaussMarkovOp N)^[n] u` of Lipschitz
  observables `u` on `[0, 1]` to the stationary `genGaussDensity N` expectation at explicit rate
  `genKuzminRate N ^ n`, and weighted pointwise/uniform convergence of unnormalized transfer
  iterates `(genGaussTransferOp N)^[n] f` to `(∫_[0, 1] f) · genGaussDensity N`.
- Quantitative measurable-set, total-variation, and cumulative-distribution bounds for pushforwards
  of general weighted-Lipschitz initial Borel probability densities and of restricted Lebesgue
  measure on `[0, 1]` toward `genGaussMeasure N` and `genGaussCDF N`.
- Recovery of the classical Gauss–Kuzmin theorem at `N = 1` with explicit geometric rate
  `(23 / 24) ^ n`, quantitative partial-quotient digit equidistribution to the stationary
  Gauss–Kuzmin–Lévy law, and large-scale `x / N ^ (n + 1)` spectral acceleration as `N → ∞`.

## Main declarations

- `GenContFract.genGaussDensity_eq_normConst_mul_kernel`,
  `GenContFract.setIntegral_genGaussMarkovOp_mul_density`,
  `GenContFract.setIntegral_genGaussMarkovOp_mul_density_of_continuousOn`,
  `GenContFract.setIntegral_genGaussMarkovOp_mul_density_of_lipschitzOnWith`: multiplicative
  factorization of `genGaussDensity` via `genGaussKernel` and stationary `genGaussDensity N`
  expectation invariance for bounded measurable, continuous, and Lipschitz observables on `[0, 1]`.
- `GenContFract.abs_iterate_genGaussMarkovOp_sub_integral_le`,
  `GenContFract.tendstoUniformlyOn_iterate_genGaussMarkovOp`,
  `GenContFract.abs_iterate_genGaussTransferOp_sub_density_le`,
  `GenContFract.lipschitzOnWith_add_mul_of_lipschitzOnWith`,
  `GenContFract.abs_iterate_genGaussTransferOp_sub_density_le_of_lipschitzOnWith`,
  `GenContFract.tendstoUniformlyOn_iterate_genGaussTransferOp`: quantitative and uniform density
  equidistribution for normalized and unnormalized transfer iterates.
- `GenContFract.abs_setIntegral_preimage_iterate_genGaussMap_sub_le`,
  `GenContFract.abs_withDensity_preimage_iterate_genGaussMap_sub_le`,
  `GenContFract.abs_volume_preimage_iterate_genGaussMap_sub_le`,
  `GenContFract.abs_volume_preimage_iterate_genGaussMap_sub_le_log`: quantitative Borel-set and
  total-variation equidistribution bounds.
- `GenContFract.abs_withDensity_preimage_iterate_Icc_sub_genGaussCDF_le`,
  `GenContFract.abs_volume_preimage_iterate_Icc_sub_genGaussCDF_le`,
  `GenContFract.abs_volume_preimage_iterate_Iic_sub_genGaussCDF_le`,
  `GenContFract.tendstoUniformlyOn_volume_preimage_iterate_genGaussCDF`,
  `GenContFract.abs_volume_preimage_iterate_gaussMap_Icc_sub_gaussCDF_le`,
  `GenContFract.tendsto_volume_preimage_iterate_gaussMap_Icc`: generalised and classical
  Gauss–Kuzmin cumulative distribution bounds and convergence.
- `GenContFract.abs_volume_genGaussDigit_iterate_sub_le_int`,
  `GenContFract.abs_volume_genGaussDigit_iterate_sub_le`,
  `GenContFract.abs_volume_gaussDigit_iterate_sub_le`,
  `GenContFract.abs_volume_preimage_iterate_Icc_sub_genGaussCDF_le_div_pow`: quantitative
  partial-quotient digit convergence and `O(N ^ (-n - 1))` large-scale mixing bound.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

section Helpers

private lemma dist_le_one_of_mem_unit {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : dist x y ≤ 1 := by
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma tendstoUniformlyOn_of_abs_sub_le_pow_mul {s : Set ℝ} {F : ℕ → ℝ → ℝ}
    {G : ℝ → ℝ} {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ n : ℕ, ∀ x ∈ s, |F n x - G x| ≤ r ^ n * C) :
    TendstoUniformlyOn F G atTop s := by
  rw [Metric.uniformity_basis_dist.tendstoUniformlyOn_iff_of_uniformity]
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul (tendsto_const_nhds (x := C))
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn x hx
  rw [Real.dist_0_eq_abs] at hn
  rw [dist_comm, Real.dist_eq]
  exact (hbound n x hx).trans_lt ((le_abs_self _).trans_lt hn)

private lemma continuousOn_of_lipschitzOnWith_add_mul {N : ℕ} (hN : 1 ≤ N) {K : ℝ≥0}
    {f : ℝ → ℝ} (hf : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f y) (Icc 0 1)) :
    ContinuousOn f (Icc 0 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : ContinuousOn (fun y : ℝ ↦ (N : ℝ) + y) (Icc 0 1) :=
    continuousOn_const.add continuousOn_id
  have hdiv : ContinuousOn (fun y : ℝ ↦ (((N : ℝ) + y) * f y) / ((N : ℝ) + y)) (Icc 0 1) :=
    hf.continuousOn.div hden fun _ hy ↦ by linarith [hy.1]
  exact hdiv.congr fun y hy ↦ (mul_div_cancel_left₀ (f y) (by linarith [hy.1])).symm

private lemma setIntegral_inv_add_Icc_zero {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    ∫ t in Icc 0 x, (α + t)⁻¹ = Real.log (1 + x / α) := by
  rw [setIntegral_inv_add_Icc_eq_log_div hα le_rfl hx, add_zero]
  have hα0 : α ≠ 0 := hα.ne'
  congr 1
  field_simp

private lemma integrableOn_inv_add_unit {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ (α + x)⁻¹) (Icc 0 1) volume := by
  have h : (fun x : ℝ ↦ (α + x)⁻¹) = genGaussKernel α :=
    funext fun x ↦ (genGaussKernel_def α x).symm
  rw [h]
  exact (continuousOn_genGaussKernel hα).integrableOn_Icc

private lemma setIntegral_inv_add_inter_Icc_le_log {α : ℝ} (hα : 0 < α) (A : Set ℝ) :
    ∫ x in A ∩ Icc 0 1, (α + x)⁻¹ ≤ Real.log (1 + 1 / α) := by
  calc
    ∫ x in A ∩ Icc 0 1, (α + x)⁻¹
        ≤ ∫ x in Icc (0 : ℝ) 1, (α + x)⁻¹ :=
          setIntegral_mono_set (integrableOn_inv_add_unit hα)
            (ae_restrict_of_forall_mem measurableSet_Icc fun _ hx ↦
              inv_nonneg.mpr (by linarith [hx.1]))
            (Eventually.of_forall inter_subset_right)
    _ = Real.log (1 + 1 / α) := setIntegral_inv_add_Icc_zero hα zero_le_one

private lemma withDensity_restrict_Icc_real_apply {S : Set ℝ} (hS : MeasurableSet S)
    {f₀ : ℝ → ℝ} (hf₀_cont : ContinuousOn f₀ (Icc 0 1))
    (hf₀_nonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f₀ y) :
    ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun y ↦ ENNReal.ofReal (f₀ y))).real S =
      ∫ y in S ∩ Icc 0 1, f₀ y := by
  rw [measureReal_def, withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hint : Integrable f₀ (volume.restrict (S ∩ Icc 0 1)) :=
    hf₀_cont.integrableOn_Icc.mono_set inter_subset_right
  have hnn : 0 ≤ᵐ[volume.restrict (S ∩ Icc 0 1)] f₀ :=
    ae_restrict_of_forall_mem (hS.inter measurableSet_Icc) fun _ hy ↦ hf₀_nonneg _ hy.2
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.toReal_ofReal <|
    setIntegral_nonneg (hS.inter measurableSet_Icc) fun _ hy ↦ hf₀_nonneg _ hy.2

private lemma restrict_Icc_real_eq_setIntegral_one {S : Set ℝ} (hS : MeasurableSet S) :
    (volume.restrict (Icc (0 : ℝ) 1)).real S = ∫ _ in S ∩ Icc 0 1, (1 : ℝ) := by
  have hone : (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = 1 := funext fun _ ↦ ENNReal.ofReal_one
  have h := withDensity_restrict_Icc_real_apply hS continuousOn_const fun _ _ ↦ zero_le_one
  rwa [hone, withDensity_one] at h

private lemma restrict_Icc_real_eq_of_inter_eq {μ : Measure ℝ} {S T : Set ℝ}
    (hST : S ∩ Icc 0 1 = T ∩ Icc 0 1) :
    (μ.restrict (Icc 0 1)).real S = (μ.restrict (Icc 0 1)).real T := by
  simp only [measureReal_def, Measure.restrict_apply' measurableSet_Icc, hST]

private lemma withDensity_restrict_Icc_real_eq_of_inter_eq {w : ℝ → ℝ≥0∞} {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ∩ Icc 0 1 = T ∩ Icc 0 1) :
    ((volume.restrict (Icc 0 1)).withDensity w).real S =
      ((volume.restrict (Icc 0 1)).withDensity w).real T := by
  simp only [measureReal_def, withDensity_apply _ hS, withDensity_apply _ hT,
    Measure.restrict_restrict hS, Measure.restrict_restrict hT, hST]

end Helpers

section DensityEquidistribution

/-- Multiplicative factorization `genGaussDensity α x = genGaussNormConst α * genGaussKernel α x`
relating the normalized Gauss density to the unnormalized weight kernel. -/
theorem genGaussDensity_eq_normConst_mul_kernel (α x : ℝ) :
    genGaussDensity α x = genGaussNormConst α * genGaussKernel α x := by
  rw [genGaussDensity_def, genGaussKernel_def, div_eq_mul_inv]

/-- Stationary `genGaussDensity N` expectation invariance of `genGaussMarkovOp N` for bounded
measurable observables `u` on `[0, 1]`. -/
theorem setIntegral_genGaussMarkovOp_mul_density {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ} {M : ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 1)))
    (hu_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |u y| ≤ M) :
    (∫ y in Icc (0 : ℝ) 1, genGaussMarkovOp N u y * genGaussDensity (N : ℝ) y) =
      ∫ y in Icc (0 : ℝ) 1, u y * genGaussDensity (N : ℝ) y := by
  have hfactor : ∀ v : ℝ → ℝ, (fun y ↦ v y * genGaussDensity (N : ℝ) y) =
      fun y ↦ genGaussNormConst (N : ℝ) * (v y * genGaussKernel (N : ℝ) y) := fun v ↦ by
    ext y
    rw [genGaussDensity_eq_normConst_mul_kernel]
    ring
  rw [hfactor (genGaussMarkovOp N u), hfactor u, integral_const_mul, integral_const_mul,
    setIntegral_genGaussMarkovOp_mul_kernel hN hu_meas hu_bdd]

/-- Continuous-observable specialization of `setIntegral_genGaussMarkovOp_mul_density` (`1 ≤ N`). -/
theorem setIntegral_genGaussMarkovOp_mul_density_of_continuousOn {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) :
    (∫ y in Icc (0 : ℝ) 1, genGaussMarkovOp N u y * genGaussDensity (N : ℝ) y) =
      ∫ y in Icc (0 : ℝ) 1, u y * genGaussDensity (N : ℝ) y := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact setIntegral_genGaussMarkovOp_mul_density hN (hu.aestronglyMeasurable measurableSet_Icc)
    (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hM y hy)

/-- Lipschitz-observable specialization of `setIntegral_genGaussMarkovOp_mul_density` (`1 ≤ N`). -/
theorem setIntegral_genGaussMarkovOp_mul_density_of_lipschitzOnWith {N : ℕ} (hN : 1 ≤ N)
    {K : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzOnWith K u (Icc 0 1)) :
    (∫ y in Icc (0 : ℝ) 1, genGaussMarkovOp N u y * genGaussDensity (N : ℝ) y) =
      ∫ y in Icc (0 : ℝ) 1, u y * genGaussDensity (N : ℝ) y :=
  setIntegral_genGaussMarkovOp_mul_density_of_continuousOn hN hu.continuousOn

/-- **Quantitative Generalised Gauss–Kuzmin Normalized Transfer Bound**: for `1 ≤ N`, every
`K`-Lipschitz observable `u : ℝ → ℝ` on `[0, 1]`, every `n : ℕ`, and every `x ∈ [0, 1]`,
`|((genGaussMarkovOp N)^[n] u) x - ∫ y in [0, 1], u y * genGaussDensity N y| ≤ θ_N ^ n * K`. -/
theorem abs_iterate_genGaussMarkovOp_sub_integral_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {K : ℝ≥0}
    {u : ℝ → ℝ} (hu : LipschitzOnWith K u (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |((genGaussMarkovOp N)^[n] u) x -
        ∫ y in Icc (0 : ℝ) 1, u y * genGaussDensity (N : ℝ) y| ≤
      genKuzminRate N ^ n * (K : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := abs_iterate_sub_setIntegral_le_of_lipschitz_contract measurableSet_Icc
    (fun _ ha _ hb ↦ dist_le_one_of_mem_unit ha hb)
    (fun _ hy ↦ genGaussDensity_nonneg hNpos hy.1)
    (integrableOn_genGaussDensity_unit hNpos)
    (setIntegral_genGaussDensity_unit hNpos)
    (fun _ _ hv ↦ lipschitzOnWith_genGaussMarkovOp hN hv)
    (fun _ _ hv ↦ setIntegral_genGaussMarkovOp_mul_density_of_lipschitzOnWith hN hv)
    (fun _ _ hv ↦ (hv.continuousOn.mul (continuousOn_genGaussDensity_unit hNpos)).integrableOn_Icc)
    n hu hx
  rwa [coe_genKuzminRateNNReal, mul_one] at h

/-- **Uniform Generalised Gauss–Kuzmin Markov Equidistribution**: for `1 ≤ N` and every Lipschitz
observable `u` on `[0, 1]`, the iterates `(genGaussMarkovOp N)^[n] u` converge uniformly on `[0, 1]`
as `n → ∞` to the constant `∫ y in [0, 1], u y * genGaussDensity N y`. -/
theorem tendstoUniformlyOn_iterate_genGaussMarkovOp {N : ℕ} (hN : 1 ≤ N) {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1)) :
    TendstoUniformlyOn (fun n x ↦ ((genGaussMarkovOp N)^[n] u) x)
      (fun _ ↦ ∫ y in Icc (0 : ℝ) 1, u y * genGaussDensity (N : ℝ) y) atTop (Icc 0 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact tendstoUniformlyOn_iterate_of_lipschitz_contract measurableSet_Icc
    (fun _ ha _ hb ↦ dist_le_one_of_mem_unit ha hb)
    (fun _ hy ↦ genGaussDensity_nonneg hNpos hy.1)
    (integrableOn_genGaussDensity_unit hNpos)
    (setIntegral_genGaussDensity_unit hNpos)
    (fun _ _ hv ↦ lipschitzOnWith_genGaussMarkovOp hN hv)
    (fun _ _ hv ↦ setIntegral_genGaussMarkovOp_mul_density_of_lipschitzOnWith hN hv)
    (fun _ _ hv ↦ (hv.continuousOn.mul (continuousOn_genGaussDensity_unit hNpos)).integrableOn_Icc)
    (by rw [coe_genKuzminRateNNReal]; exact genKuzminRate_lt_one hN) hu

/-- Pointwise convergence of `((genGaussMarkovOp N)^[n] u) x` on `[0, 1]` (`1 ≤ N`) for Lipschitz
observables `u`. -/
theorem tendsto_iterate_genGaussMarkovOp {N : ℕ} (hN : 1 ≤ N) {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ ((genGaussMarkovOp N)^[n] u) x) atTop
      (𝓝 (∫ y in Icc (0 : ℝ) 1, u y * genGaussDensity (N : ℝ) y)) :=
  (tendstoUniformlyOn_iterate_genGaussMarkovOp hN hu).tendsto_at hx

/-- Classical `N = 1` specialization of `abs_iterate_genGaussMarkovOp_sub_integral_le` with explicit
contraction rate `(23 / 24) ^ n`. -/
theorem abs_iterate_gaussMarkovOp_sub_integral_le (n : ℕ) {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(gaussMarkovOp^[n] u) x - ∫ y in Icc (0 : ℝ) 1, u y * gaussDensity y| ≤
      (23 / 24 : ℝ) ^ n * (K : ℝ) := by
  have hd : gaussDensity = genGaussDensity ((1 : ℕ) : ℝ) := by
    ext y; rw [gaussDensity_def, Nat.cast_one]
  rw [gaussMarkovOp_def, hd, ← genKuzminRate_one]
  exact abs_iterate_genGaussMarkovOp_sub_integral_le le_rfl n hu hx

/-- **Quantitative Generalised Gauss–Kuzmin Unnormalized Transfer Bound**: for `1 ≤ N`, `n : ℕ`,
every `f : ℝ → ℝ` such that `y ↦ (N + y) * f y` is `K`-Lipschitz on `[0, 1]`, and every
`x ∈ [0, 1]`, the iterate `(genGaussTransferOp N)^[n] f` approximates
`(∫ y in [0, 1], f y) * genGaussDensity N x` within `genKuzminRate N ^ n * K / (N + x)`. -/
theorem abs_iterate_genGaussTransferOp_sub_density_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {K : ℝ≥0}
    {f : ℝ → ℝ} (hf : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f y) (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |((genGaussTransferOp N)^[n] f) x -
        (∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x| ≤
      genKuzminRate N ^ n * (K : ℝ) / ((N : ℝ) + x) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let u : ℝ → ℝ := fun y ↦ ((N : ℝ) + y) * f y
  have hint_eq : (∫ y in Icc (0 : ℝ) 1, u y * genGaussDensity (N : ℝ) y) =
      genGaussNormConst (N : ℝ) * ∫ y in Icc (0 : ℝ) 1, f y := by
    have hcongr : EqOn (fun y ↦ u y * genGaussDensity (N : ℝ) y)
        (fun y ↦ genGaussNormConst (N : ℝ) * f y) (Icc 0 1) := fun y hy ↦ by
      have hNy : (N : ℝ) + y ≠ 0 := by linarith [hy.1]
      dsimp only [u]
      rw [genGaussDensity_def]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul]
  have hmarkov := abs_iterate_genGaussMarkovOp_sub_integral_le hN n hf hx
  rw [hint_eq] at hmarkov
  have hsub : ((genGaussTransferOp N)^[n] f) x -
        (∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x =
      (((genGaussMarkovOp N)^[n] u) x -
        genGaussNormConst (N : ℝ) * ∫ y in Icc (0 : ℝ) 1, f y) *
        genGaussKernel (N : ℝ) x := by
    rw [iterate_genGaussTransferOp_eq hN n f hx, genGaussDensity_eq_normConst_mul_kernel]
    dsimp only [u]
    ring
  rw [hsub, abs_mul, abs_of_nonneg (genGaussKernel_nonneg hNpos.le hx.1),
    genGaussKernel_def, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hmarkov (inv_nonneg.mpr (by linarith [hx.1]))

/-- Product Lipschitz estimate on `[0, 1]`: if `f` is `L`-Lipschitz on `[0, 1]` and bounded in
absolute value by `M` on `[0, 1]`, then `y ↦ (N + y) * f y` is `((N + 1) * L + M)`-Lipschitz on
`[0, 1]`. -/
theorem lipschitzOnWith_add_mul_of_lipschitzOnWith (N : ℕ) {L M : ℝ≥0} {f : ℝ → ℝ}
    (hf_lip : LipschitzOnWith L f (Icc 0 1)) (hf_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ (M : ℝ)) :
    LipschitzOnWith (((N : ℝ≥0) + 1) * L + M) (fun y ↦ ((N : ℝ) + y) * f y) (Icc 0 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  push_cast
  have hNx0 : 0 ≤ (N : ℝ) + x := add_nonneg (Nat.cast_nonneg N) hx.1
  have hNx1 : (N : ℝ) + x ≤ (N : ℝ) + 1 := add_le_add_right hx.2 (N : ℝ)
  have hfl : |f x - f y| ≤ (L : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hf_lip.dist_le_mul x hx y hy
  have hsplit : ((N : ℝ) + x) * f x - ((N : ℝ) + y) * f y =
      ((N : ℝ) + x) * (f x - f y) + (x - y) * f y := by ring
  calc
    |((N : ℝ) + x) * f x - ((N : ℝ) + y) * f y|
        = |((N : ℝ) + x) * (f x - f y) + (x - y) * f y| := by rw [hsplit]
    _ ≤ |((N : ℝ) + x) * (f x - f y)| + |(x - y) * f y| := abs_add_le _ _
    _ = ((N : ℝ) + x) * |f x - f y| + |x - y| * |f y| := by
          rw [abs_mul, abs_of_nonneg hNx0, abs_mul]
    _ ≤ ((N : ℝ) + 1) * ((L : ℝ) * |x - y|) + |x - y| * (M : ℝ) :=
          add_le_add (mul_le_mul hNx1 hfl (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left (hf_bdd y hy) (abs_nonneg _))
    _ = (((N : ℝ) + 1) * (L : ℝ) + (M : ℝ)) * |x - y| := by ring

/-- Unnormalized transfer iterate bound for an `L`-Lipschitz function `f` on `[0, 1]` satisfying
`|f y| ≤ M` on `[0, 1]` (`1 ≤ N`). -/
theorem abs_iterate_genGaussTransferOp_sub_density_le_of_lipschitzOnWith {N : ℕ} (hN : 1 ≤ N)
    (n : ℕ) {L M : ℝ≥0} {f : ℝ → ℝ} (hf_lip : LipschitzOnWith L f (Icc 0 1))
    (hf_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ (M : ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |((genGaussTransferOp N)^[n] f) x -
        (∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x| ≤
      genKuzminRate N ^ n * (((N : ℝ) + 1) * (L : ℝ) + (M : ℝ)) / ((N : ℝ) + x) := by
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one] using
    abs_iterate_genGaussTransferOp_sub_density_le hN n
      (lipschitzOnWith_add_mul_of_lipschitzOnWith N hf_lip hf_bdd) hx

/-- Uniform convergence on `[0, 1]` of the unnormalized transfer iterates
`(genGaussTransferOp N)^[n] f` to `(∫ y in [0, 1], f y) * genGaussDensity N` whenever
`y ↦ (N + y) * f y` is Lipschitz on `[0, 1]` (`1 ≤ N`). -/
theorem tendstoUniformlyOn_iterate_genGaussTransferOp {N : ℕ} (hN : 1 ≤ N) {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f y) (Icc 0 1)) :
    TendstoUniformlyOn (fun n x ↦ ((genGaussTransferOp N)^[n] f) x)
      (fun x ↦ (∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x) atTop (Icc 0 1) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine tendstoUniformlyOn_of_abs_sub_le_pow_mul (C := (K : ℝ)) (genKuzminRate_nonneg N)
    (genKuzminRate_lt_one hN) fun n x hx ↦ ?_
  refine (abs_iterate_genGaussTransferOp_sub_density_le hN n hf hx).trans ?_
  exact div_le_self (mul_nonneg (pow_nonneg (genKuzminRate_nonneg N) n) K.coe_nonneg)
    (by linarith [hx.1])

/-- Uniform convergence on `[0, 1]` of `(genGaussTransferOp N)^[n] f` for every Lipschitz function
`f` on `[0, 1]` (`1 ≤ N`). -/
theorem tendstoUniformlyOn_iterate_genGaussTransferOp_of_lipschitzOnWith {N : ℕ} (hN : 1 ≤ N)
    {L : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzOnWith L f (Icc 0 1)) :
    TendstoUniformlyOn (fun n x ↦ ((genGaussTransferOp N)^[n] f) x)
      (fun x ↦ (∫ y in Icc (0 : ℝ) 1, f y) * genGaussDensity (N : ℝ) x) atTop (Icc 0 1) := by
  let M : ℝ≥0 := ⟨|f 0|, abs_nonneg _⟩ + L
  have hM : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ (M : ℝ) := fun y hy ↦ by
    have hlip : |f y - f 0| ≤ (L : ℝ) * |y - 0| := by
      simpa only [Real.dist_eq] using hf.dist_le_mul y hy 0 ⟨le_rfl, zero_le_one⟩
    have hy1 : |y - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hy.1]; exact hy.2
    have hLy : (L : ℝ) * |y - 0| ≤ L := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hy1 L.coe_nonneg
    have hM_coe : (M : ℝ) = |f 0| + L := rfl
    rw [hM_coe]
    linarith [abs_sub_abs_le_abs_sub (f y) (f 0)]
  exact tendstoUniformlyOn_iterate_genGaussTransferOp hN
    (lipschitzOnWith_add_mul_of_lipschitzOnWith N hf hM)

/-- Classical `N = 1` specialization of `abs_iterate_genGaussTransferOp_sub_density_le` with rate
`(23 / 24) ^ n`. -/
theorem abs_iterate_gaussTransferOp_sub_density_le (n : ℕ) {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K (fun y ↦ (1 + y) * f y) (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |(gaussTransferOp^[n] f) x - (∫ y in Icc (0 : ℝ) 1, f y) * gaussDensity x| ≤
      (23 / 24 : ℝ) ^ n * (K : ℝ) / (1 + x) := by
  rw [gaussTransferOp_def, gaussDensity_def, ← genKuzminRate_one]
  simpa only [Nat.cast_one] using
    abs_iterate_genGaussTransferOp_sub_density_le (N := 1) le_rfl n
      (by simpa only [Nat.cast_one] using hf) hx

end DensityEquidistribution

section SetAndDistributionEquidistribution

/-- **Quantitative Borel-Set Equidistribution (Integral Form)**: for `1 ≤ N`, `n : ℕ`, every Borel
set `A`, and every function `f₀ : ℝ → ℝ` with `∫ y in [0, 1], f₀ y = 1` such that
`y ↦ (N + y) * f₀ y` is `K`-Lipschitz on `[0, 1]`, the preimage integral of `f₀` over
`((genGaussMap N)^[n] ⁻¹' A) ∩ [0, 1]` approximates `(genGaussMeasure N).real A` within
`genKuzminRate N ^ n * K * ∫ x in A ∩ [0, 1], (N + x)⁻¹`. -/
theorem abs_setIntegral_preimage_iterate_genGaussMap_sub_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) {K : ℝ≥0} {f₀ : ℝ → ℝ}
    (hf₀_int : ∫ y in Icc (0 : ℝ) 1, f₀ y = 1)
    (hf₀_lip : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f₀ y) (Icc 0 1)) :
    |(∫ y in ((genGaussMap (N : ℝ))^[n] ⁻¹' A) ∩ Icc 0 1, f₀ y) -
        (genGaussMeasure (N : ℝ)).real A| ≤
      genKuzminRate N ^ n * (K : ℝ) * ∫ x in A ∩ Icc 0 1, ((N : ℝ) + x)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hf₀_cont : ContinuousOn f₀ (Icc 0 1) :=
    continuousOn_of_lipschitzOnWith_add_mul hN hf₀_lip
  have hLn_int : IntegrableOn ((genGaussTransferOp N)^[n] f₀) (A ∩ Icc 0 1) volume :=
    (continuousOn_iterate_genGaussTransferOp hN n hf₀_cont).integrableOn_Icc.mono_set
      inter_subset_right
  have hρ_int : IntegrableOn (genGaussDensity (N : ℝ)) (A ∩ Icc 0 1) volume :=
    (integrableOn_genGaussDensity_unit hNpos).mono_set inter_subset_right
  have hinv_int : IntegrableOn (fun x : ℝ ↦ ((N : ℝ) + x)⁻¹) (A ∩ Icc 0 1) volume :=
    (integrableOn_inv_add_unit hNpos).mono_set inter_subset_right
  rw [setIntegral_preimage_iterate_genGaussMap_of_continuousOn hN n hA hf₀_cont,
    genGaussMeasure_real_apply hNpos hA, ← integral_sub hLn_int hρ_int]
  calc
    |∫ x in A ∩ Icc 0 1, (((genGaussTransferOp N)^[n] f₀) x - genGaussDensity (N : ℝ) x)|
        ≤ ∫ x in A ∩ Icc 0 1,
            |((genGaussTransferOp N)^[n] f₀) x - genGaussDensity (N : ℝ) x| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x in A ∩ Icc 0 1, (genKuzminRate N ^ n * (K : ℝ)) * ((N : ℝ) + x)⁻¹ := by
          refine setIntegral_mono_on (hLn_int.sub' hρ_int).abs
            (hinv_int.const_mul (genKuzminRate N ^ n * (K : ℝ)))
            (hA.inter measurableSet_Icc) fun x hx ↦ ?_
          have hpt := abs_iterate_genGaussTransferOp_sub_density_le hN n hf₀_lip hx.2
          rwa [hf₀_int, one_mul, div_eq_mul_inv] at hpt
    _ = genKuzminRate N ^ n * (K : ℝ) * ∫ x in A ∩ Icc 0 1, ((N : ℝ) + x)⁻¹ :=
          integral_const_mul _ _

/-- Uniform total-variation bound across all Borel sets `A` in integral form (`1 ≤ N`). -/
theorem abs_setIntegral_preimage_iterate_genGaussMap_sub_le_log {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) {K : ℝ≥0} {f₀ : ℝ → ℝ}
    (hf₀_int : ∫ y in Icc (0 : ℝ) 1, f₀ y = 1)
    (hf₀_lip : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f₀ y) (Icc 0 1)) :
    |(∫ y in ((genGaussMap (N : ℝ))^[n] ⁻¹' A) ∩ Icc 0 1, f₀ y) -
        (genGaussMeasure (N : ℝ)).real A| ≤
      genKuzminRate N ^ n * (K : ℝ) * Real.log (1 + 1 / (N : ℝ)) :=
  (abs_setIntegral_preimage_iterate_genGaussMap_sub_le hN n hA hf₀_int hf₀_lip).trans <|
    mul_le_mul_of_nonneg_left (setIntegral_inv_add_inter_Icc_le_log (Nat.cast_pos.mpr hN) A)
      (mul_nonneg (pow_nonneg (genKuzminRate_nonneg N) n) K.coe_nonneg)

/-- **Quantitative Borel-Set Equidistribution (`Measure.withDensity` Form)**: for `1 ≤ N`, `n : ℕ`,
every Borel set `A`, and every initial Borel probability density `f₀` on `[0, 1]` (`0 ≤ f₀` on
`[0, 1]`, `∫_[0, 1] f₀ = 1`) such that `y ↦ (N + y) * f₀ y` is `K`-Lipschitz on `[0, 1]`,
`|ν₀.real ((genGaussMap N)^[n] ⁻¹' A) - (genGaussMeasure N).real A| ≤
genKuzminRate N ^ n * K * ∫ x in A ∩ [0, 1], (N + x)⁻¹`. -/
theorem abs_withDensity_preimage_iterate_genGaussMap_sub_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) {K : ℝ≥0} {f₀ : ℝ → ℝ}
    (hf₀_nonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f₀ y)
    (hf₀_int : ∫ y in Icc (0 : ℝ) 1, f₀ y = 1)
    (hf₀_lip : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f₀ y) (Icc 0 1)) :
    |((volume.restrict (Icc (0 : ℝ) 1)).withDensity
          (fun y ↦ ENNReal.ofReal (f₀ y))).real ((genGaussMap (N : ℝ))^[n] ⁻¹' A) -
        (genGaussMeasure (N : ℝ)).real A| ≤
      genKuzminRate N ^ n * (K : ℝ) * ∫ x in A ∩ Icc 0 1, ((N : ℝ) + x)⁻¹ := by
  rw [withDensity_restrict_Icc_real_apply
    (hA.preimage ((measurable_genGaussMap (N : ℝ)).iterate n))
    (continuousOn_of_lipschitzOnWith_add_mul hN hf₀_lip) hf₀_nonneg]
  exact abs_setIntegral_preimage_iterate_genGaussMap_sub_le hN n hA hf₀_int hf₀_lip

/-- Uniform total-variation bound across all Borel sets `A` for an initial `Measure.withDensity`
probability measure on `[0, 1]` (`1 ≤ N`). -/
theorem abs_withDensity_preimage_iterate_genGaussMap_sub_le_log {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) {K : ℝ≥0} {f₀ : ℝ → ℝ}
    (hf₀_nonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f₀ y)
    (hf₀_int : ∫ y in Icc (0 : ℝ) 1, f₀ y = 1)
    (hf₀_lip : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f₀ y) (Icc 0 1)) :
    |((volume.restrict (Icc (0 : ℝ) 1)).withDensity
          (fun y ↦ ENNReal.ofReal (f₀ y))).real ((genGaussMap (N : ℝ))^[n] ⁻¹' A) -
        (genGaussMeasure (N : ℝ)).real A| ≤
      genKuzminRate N ^ n * (K : ℝ) * Real.log (1 + 1 / (N : ℝ)) := by
  rw [withDensity_restrict_Icc_real_apply
    (hA.preimage ((measurable_genGaussMap (N : ℝ)).iterate n))
    (continuousOn_of_lipschitzOnWith_add_mul hN hf₀_lip) hf₀_nonneg]
  exact abs_setIntegral_preimage_iterate_genGaussMap_sub_le_log hN n hA hf₀_int hf₀_lip

/-- **Quantitative Lebesgue Borel-Set Equidistribution**: for `1 ≤ N`, `n : ℕ`, and every Borel set
`A`, restricted Lebesgue probability measure on `[0, 1]` satisfies
`|(volume.restrict [0, 1]).real ((genGaussMap N)^[n] ⁻¹' A) - (genGaussMeasure N).real A| ≤
genKuzminRate N ^ n * ∫ x in A ∩ [0, 1], (N + x)⁻¹`. -/
theorem abs_volume_preimage_iterate_genGaussMap_sub_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    |(volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' A) -
        (genGaussMeasure (N : ℝ)).real A| ≤
      genKuzminRate N ^ n * ∫ x in A ∩ Icc 0 1, ((N : ℝ) + x)⁻¹ := by
  have hone_int : ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  have hone_lip : LipschitzOnWith 1 (fun y : ℝ ↦ ((N : ℝ) + y) * (1 : ℝ)) (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simp [Real.dist_eq]
  rw [restrict_Icc_real_eq_setIntegral_one
    (hA.preimage ((measurable_genGaussMap (N : ℝ)).iterate n))]
  simpa only [NNReal.coe_one, mul_one] using
    abs_setIntegral_preimage_iterate_genGaussMap_sub_le hN n hA hone_int hone_lip

/-- Uniform Lebesgue total-variation bound across all Borel sets `A` (`1 ≤ N`). -/
theorem abs_volume_preimage_iterate_genGaussMap_sub_le_log {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    |(volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' A) -
        (genGaussMeasure (N : ℝ)).real A| ≤
      genKuzminRate N ^ n * Real.log (1 + 1 / (N : ℝ)) :=
  (abs_volume_preimage_iterate_genGaussMap_sub_le hN n hA).trans <|
    mul_le_mul_of_nonneg_left (setIntegral_inv_add_inter_Icc_le_log (Nat.cast_pos.mpr hN) A)
      (pow_nonneg (genKuzminRate_nonneg N) n)

private lemma iterate_genGaussMap_nonneg_of_mem_Icc (α : ℝ) (n : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ (genGaussMap α)^[n] y := by
  cases n with
  | zero => exact hy.1
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact genGaussMap_nonneg α _

/-- Exact equality of `[0, 1]`-restricted sublevel preimages: for every `α x : ℝ` and `n : ℕ`,
`((genGaussMap α)^[n] ⁻¹' (-∞, x]) ∩ [0, 1] = ((genGaussMap α)^[n] ⁻¹' [0, x]) ∩ [0, 1]`. -/
theorem preimage_iterate_genGaussMap_Iic_inter_Icc (α x : ℝ) (n : ℕ) :
    ((genGaussMap α)^[n] ⁻¹' Iic x) ∩ Icc 0 1 =
      ((genGaussMap α)^[n] ⁻¹' Icc 0 x) ∩ Icc 0 1 := by
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
  exact ⟨fun ⟨hyx, hy⟩ ↦ ⟨⟨iterate_genGaussMap_nonneg_of_mem_Icc α n hy, hyx⟩, hy⟩,
    fun ⟨⟨_, hyx⟩, hy⟩ ↦ ⟨hyx, hy⟩⟩

/-- **Generalised Gauss–Kuzmin Distribution Bound (Integral Form)**: for `1 ≤ N`, `n : ℕ`,
`x ∈ [0, 1]`, and `f₀` with `∫_[0, 1] f₀ = 1` and `y ↦ (N + y) * f₀ y` `K`-Lipschitz on `[0, 1]`,
`|(∫ y in ((genGaussMap N)^[n] ⁻¹' [0, x]) ∩ [0, 1], f₀ y) - genGaussCDF N x| ≤
genKuzminRate N ^ n * K * Real.log (1 + x / N)`. -/
theorem abs_setIntegral_preimage_iterate_Icc_sub_genGaussCDF_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {K : ℝ≥0} {f₀ : ℝ → ℝ} (hf₀_int : ∫ y in Icc (0 : ℝ) 1, f₀ y = 1)
    (hf₀_lip : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f₀ y) (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |(∫ y in ((genGaussMap (N : ℝ))^[n] ⁻¹' Icc 0 x) ∩ Icc 0 1, f₀ y) -
        genGaussCDF (N : ℝ) x| ≤
      genKuzminRate N ^ n * (K : ℝ) * Real.log (1 + x / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := abs_setIntegral_preimage_iterate_genGaussMap_sub_le hN n
    (A := Icc 0 x) measurableSet_Icc hf₀_int hf₀_lip
  rwa [genGaussMeasure_real_Icc_zero hNpos hx,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl hx.2),
    setIntegral_inv_add_Icc_zero hNpos hx.1] at h

/-- **Generalised Gauss–Kuzmin Distribution Bound (`Measure.withDensity` Form on `[0, x]`)**: for
`1 ≤ N`, `n : ℕ`, `x ∈ [0, 1]`, and an initial Borel probability density `f₀` on `[0, 1]` whose
weighted profile `y ↦ (N + y) * f₀ y` is `K`-Lipschitz on `[0, 1]`,
`|ν₀.real ((genGaussMap N)^[n] ⁻¹' [0, x]) - genGaussCDF N x| ≤
genKuzminRate N ^ n * K * Real.log (1 + x / N)`. -/
theorem abs_withDensity_preimage_iterate_Icc_sub_genGaussCDF_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {K : ℝ≥0} {f₀ : ℝ → ℝ} (hf₀_nonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f₀ y)
    (hf₀_int : ∫ y in Icc (0 : ℝ) 1, f₀ y = 1)
    (hf₀_lip : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f₀ y) (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |((volume.restrict (Icc (0 : ℝ) 1)).withDensity
          (fun y ↦ ENNReal.ofReal (f₀ y))).real ((genGaussMap (N : ℝ))^[n] ⁻¹' Icc 0 x) -
        genGaussCDF (N : ℝ) x| ≤
      genKuzminRate N ^ n * (K : ℝ) * Real.log (1 + x / (N : ℝ)) := by
  rw [withDensity_restrict_Icc_real_apply
    (measurableSet_Icc.preimage ((measurable_genGaussMap (N : ℝ)).iterate n))
    (continuousOn_of_lipschitzOnWith_add_mul hN hf₀_lip) hf₀_nonneg]
  exact abs_setIntegral_preimage_iterate_Icc_sub_genGaussCDF_le hN n hf₀_int hf₀_lip hx

/-- Sublevel `(-∞, x]` counterpart of
`abs_withDensity_preimage_iterate_Icc_sub_genGaussCDF_le`. -/
theorem abs_withDensity_preimage_iterate_Iic_sub_genGaussCDF_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {K : ℝ≥0} {f₀ : ℝ → ℝ} (hf₀_nonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f₀ y)
    (hf₀_int : ∫ y in Icc (0 : ℝ) 1, f₀ y = 1)
    (hf₀_lip : LipschitzOnWith K (fun y ↦ ((N : ℝ) + y) * f₀ y) (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |((volume.restrict (Icc (0 : ℝ) 1)).withDensity
          (fun y ↦ ENNReal.ofReal (f₀ y))).real ((genGaussMap (N : ℝ))^[n] ⁻¹' Iic x) -
        genGaussCDF (N : ℝ) x| ≤
      genKuzminRate N ^ n * (K : ℝ) * Real.log (1 + x / (N : ℝ)) := by
  have hm := (measurable_genGaussMap (N : ℝ)).iterate n
  rw [withDensity_restrict_Icc_real_eq_of_inter_eq (measurableSet_Iic.preimage hm)
    (measurableSet_Icc.preimage hm) (preimage_iterate_genGaussMap_Iic_inter_Icc (N : ℝ) x n)]
  exact abs_withDensity_preimage_iterate_Icc_sub_genGaussCDF_le hN n hf₀_nonneg hf₀_int hf₀_lip hx

/-- **Generalised Gauss–Kuzmin Lebesgue Distribution Bound on `[0, x]`**: for `1 ≤ N`, `n : ℕ`,
and `x ∈ [0, 1]`,
`|(volume.restrict [0, 1]).real ((genGaussMap N)^[n] ⁻¹' [0, x]) - genGaussCDF N x| ≤
genKuzminRate N ^ n * Real.log (1 + x / N)`. -/
theorem abs_volume_preimage_iterate_Icc_sub_genGaussCDF_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |(volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' Icc 0 x) -
        genGaussCDF (N : ℝ) x| ≤
      genKuzminRate N ^ n * Real.log (1 + x / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := abs_volume_preimage_iterate_genGaussMap_sub_le hN n (A := Icc 0 x) measurableSet_Icc
  rwa [genGaussMeasure_real_Icc_zero hNpos hx,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl hx.2),
    setIntegral_inv_add_Icc_zero hNpos hx.1] at h

/-- **Generalised Gauss–Kuzmin Lebesgue Distribution Bound on `(-∞, x]`**: for `1 ≤ N`, `n : ℕ`,
and `x ∈ [0, 1]`,
`|(volume.restrict [0, 1]).real ((genGaussMap N)^[n] ⁻¹' (-∞, x]) - genGaussCDF N x| ≤
genKuzminRate N ^ n * Real.log (1 + x / N)`. -/
theorem abs_volume_preimage_iterate_Iic_sub_genGaussCDF_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |(volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' Iic x) -
        genGaussCDF (N : ℝ) x| ≤
      genKuzminRate N ^ n * Real.log (1 + x / (N : ℝ)) := by
  rw [restrict_Icc_real_eq_of_inter_eq (preimage_iterate_genGaussMap_Iic_inter_Icc (N : ℝ) x n)]
  exact abs_volume_preimage_iterate_Icc_sub_genGaussCDF_le hN n hx

/-- Uniform convergence on `x ∈ [0, 1]` of the `[0, x]` cumulative distribution of
`(genGaussMap N)^[n]` under restricted Lebesgue measure to `genGaussCDF N` (`1 ≤ N`). -/
theorem tendstoUniformlyOn_volume_preimage_iterate_genGaussCDF {N : ℕ} (hN : 1 ≤ N) :
    TendstoUniformlyOn
      (fun n x ↦ (volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' Icc 0 x))
      (genGaussCDF (N : ℝ)) atTop (Icc 0 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine tendstoUniformlyOn_of_abs_sub_le_pow_mul (C := Real.log (1 + 1 / (N : ℝ)))
    (genKuzminRate_nonneg N) (genKuzminRate_lt_one hN) fun n x hx ↦ ?_
  rw [← genGaussMeasure_real_Icc_zero hNpos hx]
  exact abs_volume_preimage_iterate_genGaussMap_sub_le_log hN n measurableSet_Icc

/-- Uniform convergence on `x ∈ [0, 1]` of the `(-∞, x]` cumulative distribution of
`(genGaussMap N)^[n]` under restricted Lebesgue measure to `genGaussCDF N` (`1 ≤ N`). -/
theorem tendstoUniformlyOn_volume_preimage_iterate_Iic_genGaussCDF {N : ℕ} (hN : 1 ≤ N) :
    TendstoUniformlyOn
      (fun n x ↦ (volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' Iic x))
      (genGaussCDF (N : ℝ)) atTop (Icc 0 1) :=
  (tendstoUniformlyOn_volume_preimage_iterate_genGaussCDF hN).congr <|
    Eventually.of_forall fun n x _ ↦
      (restrict_Icc_real_eq_of_inter_eq
        (preimage_iterate_genGaussMap_Iic_inter_Icc (N : ℝ) x n)).symm

/-- **Classical Gauss–Kuzmin Theorem (`N = 1`, `[0, x]` Form)**: for every `n : ℕ` and every
`x ∈ [0, 1]`,
`|(volume.restrict [0, 1]).real (gaussMap^[n] ⁻¹' [0, x]) - log (1 + x) / log 2| ≤
(23 / 24) ^ n * log (1 + x)`. -/
theorem abs_volume_preimage_iterate_gaussMap_Icc_sub_gaussCDF_le (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |(volume.restrict (Icc 0 1)).real ((gaussMap : ℝ → ℝ)^[n] ⁻¹' Icc 0 x) -
        Real.log (1 + x) / Real.log 2| ≤
      (23 / 24 : ℝ) ^ n * Real.log (1 + x) := by
  have hmap : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext y; rw [gaussMap_def, Nat.cast_one]
  have hcdf : Real.log (1 + x) / Real.log 2 = genGaussCDF ((1 : ℕ) : ℝ) x := by
    rw [Nat.cast_one, ← gaussCDF_def, gaussCDF_eq]
  rw [hmap, hcdf, ← genKuzminRate_one]
  simpa only [Nat.cast_one, div_one] using
    abs_volume_preimage_iterate_Icc_sub_genGaussCDF_le le_rfl n hx

/-- **Classical Gauss–Kuzmin Theorem (`N = 1`, `(-∞, x]` Form)**: for every `n : ℕ` and every
`x ∈ [0, 1]`,
`|(volume.restrict [0, 1]).real (gaussMap^[n] ⁻¹' (-∞, x]) - log (1 + x) / log 2| ≤
(23 / 24) ^ n * log (1 + x)`. -/
theorem abs_volume_preimage_iterate_gaussMap_Iic_sub_gaussCDF_le (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |(volume.restrict (Icc 0 1)).real ((gaussMap : ℝ → ℝ)^[n] ⁻¹' Iic x) -
        Real.log (1 + x) / Real.log 2| ≤
      (23 / 24 : ℝ) ^ n * Real.log (1 + x) := by
  have hmap : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext y; rw [gaussMap_def, Nat.cast_one]
  rw [hmap, restrict_Icc_real_eq_of_inter_eq (preimage_iterate_genGaussMap_Iic_inter_Icc _ x n),
    ← hmap]
  exact abs_volume_preimage_iterate_gaussMap_Icc_sub_gaussCDF_le n hx

/-- Uniform classical Gauss–Kuzmin convergence on `x ∈ [0, 1]` to `x ↦ log (1 + x) / log 2`. -/
theorem tendstoUniformlyOn_volume_preimage_iterate_gaussMap_Icc :
    TendstoUniformlyOn
      (fun n x ↦ (volume.restrict (Icc 0 1)).real ((gaussMap : ℝ → ℝ)^[n] ⁻¹' Icc 0 x))
      (fun x ↦ Real.log (1 + x) / Real.log 2) atTop (Icc 0 1) := by
  have hmap : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext y; rw [gaussMap_def, Nat.cast_one]
  have hcdf : (fun x : ℝ ↦ Real.log (1 + x) / Real.log 2) = genGaussCDF ((1 : ℕ) : ℝ) := by
    ext x; rw [Nat.cast_one, ← gaussCDF_def, gaussCDF_eq]
  rw [hmap, hcdf]
  exact tendstoUniformlyOn_volume_preimage_iterate_genGaussCDF le_rfl

/-- Pointwise classical Gauss–Kuzmin convergence: for every `x ∈ [0, 1]`,
`(volume.restrict [0, 1]).real (gaussMap^[n] ⁻¹' [0, x]) → log (1 + x) / log 2` as `n → ∞`. -/
theorem tendsto_volume_preimage_iterate_gaussMap_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto
      (fun n ↦ (volume.restrict (Icc 0 1)).real ((gaussMap : ℝ → ℝ)^[n] ⁻¹' Icc 0 x))
      atTop (𝓝 (Real.log (1 + x) / Real.log 2)) :=
  tendstoUniformlyOn_volume_preimage_iterate_gaussMap_Icc.tendsto_at hx

/-- **Quantitative Partial-Quotient Digit Equidistribution (`ℤ`-Indexed Form)**: for `1 ≤ N`,
`n : ℕ`, and every integer `k ≥ N`, the Lebesgue probability on `[0, 1]` that the `n`-th
generalised continued-fraction digit equals `k` converges to
`log (1 + 1 / (k * (k + 2))) / log (1 + 1 / N)` within
`genKuzminRate N ^ n * log (1 + 1 / (k * (k + 2)))`. -/
theorem abs_volume_genGaussDigit_iterate_sub_le_int {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {k : ℤ}
    (hk : (N : ℤ) ≤ k) :
    |(volume.restrict (Icc 0 1)).real
          {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[n] y) = k} -
        Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + 1 / (N : ℝ))| ≤
      genKuzminRate N ^ n * Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk1 : 1 ≤ k := le_trans (by exact_mod_cast hN) hk
  have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hNpos hkN
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  let C : Set ℝ := Ioc ((N : ℝ) / ((k : ℝ) + 1)) ((N : ℝ) / (k : ℝ))
  have hC_sub : C ⊆ Icc 0 1 :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc (by positivity) ((div_le_one hkpos).mpr hkN))
  have hset : ∀ m : ℕ,
      {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[m] y) = k} =
        ((genGaussMap (N : ℝ))^[m] ⁻¹' C) ∩ Icc 0 1 := fun m ↦ by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage,
      genGaussDigit_eq_iff_mem_Ioc_of_pos hNpos _ hk1, and_comm, C]
  have hvol :
      (volume.restrict (Icc 0 1)).real
          {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[n] y) = k} =
        (volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' C) := by
    rw [hset n]
    exact restrict_Icc_real_eq_of_inter_eq (inter_assoc _ _ _ |>.trans (by rw [inter_self]))
  have hstat :
      (genGaussMeasure (N : ℝ)).real C =
        Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + 1 / (N : ℝ)) := by
    have h0 := genGaussMeasure_real_genGaussDigit_iterate_eq_int hN 0 hk
    rw [hset 0, Function.iterate_zero, preimage_id, genGaussMeasure_real_inter_Icc] at h0
    exact h0
  have hint :
      ∫ x in C ∩ Icc 0 1, ((N : ℝ) + x)⁻¹ =
        Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) := by
    rw [inter_eq_left.mpr hC_sub,
      setIntegral_inv_add_Ioc_eq_log_div hNpos (by positivity)
        (div_le_div_of_nonneg_left hNpos.le hkpos (by linarith))]
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1pos.ne'
    have hk2_ne : (k : ℝ) + 2 ≠ 0 := by linarith
    congr 1
    field_simp
    ring
  rw [hvol, ← hstat, ← hint]
  exact abs_volume_preimage_iterate_genGaussMap_sub_le hN n measurableSet_Ioc

/-- **Quantitative Partial-Quotient Digit Equidistribution (`ℕ`-Indexed Form)**: for `1 ≤ N`,
`n : ℕ`, and every natural number `k ≥ N`,
`|(volume.restrict [0, 1]).real {y ∈ [0, 1] | genGaussDigit N (genGaussMap N^[n] y) = k} -
log (1 + 1 / (k * (k + 2))) / log (1 + 1 / N)| ≤
genKuzminRate N ^ n * log (1 + 1 / (k * (k + 2)))`. -/
theorem abs_volume_genGaussDigit_iterate_sub_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {k : ℕ}
    (hk : N ≤ k) :
    |(volume.restrict (Icc 0 1)).real
          {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[n] y) = (k : ℤ)} -
        Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + 1 / (N : ℝ))| ≤
      genKuzminRate N ^ n * Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) := by
  simpa only [Int.cast_natCast] using
    abs_volume_genGaussDigit_iterate_sub_le_int hN n (k := (k : ℤ)) (by exact_mod_cast hk)

/-- Classical `N = 1` quantitative continued-fraction digit convergence for `k : ℤ` (`1 ≤ k`) with
explicit rate `(23 / 24) ^ n`. -/
theorem abs_volume_gaussDigit_iterate_sub_le_int (n : ℕ) {k : ℤ} (hk : 1 ≤ k) :
    |(volume.restrict (Icc 0 1)).real
          {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit ((gaussMap : ℝ → ℝ)^[n] y) = k} -
        Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2| ≤
      (23 / 24 : ℝ) ^ n * Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) := by
  have h1 : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext y; rw [gaussMap_def, Nat.cast_one]
  have h2 : (gaussDigit : ℝ → ℤ) = genGaussDigit ((1 : ℕ) : ℝ) := by
    ext y; rw [gaussDigit_def, Nat.cast_one]
  have hlog : Real.log (1 + 1 / ((1 : ℕ) : ℝ)) = Real.log 2 := by norm_num
  have h := abs_volume_genGaussDigit_iterate_sub_le_int le_rfl n (by simpa using hk)
  rwa [← h1, ← h2, genKuzminRate_one, hlog] at h

/-- Classical `N = 1` quantitative continued-fraction digit convergence for `k : ℕ` (`1 ≤ k`) with
explicit rate `(23 / 24) ^ n`. -/
theorem abs_volume_gaussDigit_iterate_sub_le (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    |(volume.restrict (Icc 0 1)).real
          {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit ((gaussMap : ℝ → ℝ)^[n] y) = (k : ℤ)} -
        Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2| ≤
      (23 / 24 : ℝ) ^ n * Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) := by
  simpa only [Int.cast_natCast] using
    abs_volume_gaussDigit_iterate_sub_le_int n (k := (k : ℤ)) (by exact_mod_cast hk)

/-- Asymptotic Gauss–Kuzmin–Lévy digit convergence under restricted Lebesgue measure (`1 ≤ N`,
`N ≤ k`). -/
theorem tendsto_volume_genGaussDigit_iterate {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : N ≤ k) :
    Tendsto
      (fun n ↦ (volume.restrict (Icc 0 1)).real
        {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[n] y) = (k : ℤ)})
      atTop (𝓝 (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + 1 / (N : ℝ)))) := by
  have h := tendstoUniformlyOn_of_abs_sub_le_pow_mul (s := {(0 : ℝ)}) (genKuzminRate_nonneg N)
    (genKuzminRate_lt_one hN) fun n _ _ ↦ abs_volume_genGaussDigit_iterate_sub_le hN n hk
  exact h.tendsto_at (mem_singleton 0)

/-- Classical Gauss–Kuzmin–Lévy digit convergence (`N = 1`, `1 ≤ k`): the Lebesgue probability on
`[0, 1]` that the `(n + 1)`-th continued-fraction partial quotient equals `k` converges to
`log (1 + 1 / (k * (k + 2))) / log 2` as `n → ∞`. -/
theorem tendsto_volume_gaussDigit_iterate {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n ↦ (volume.restrict (Icc 0 1)).real
        {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit ((gaussMap : ℝ → ℝ)^[n] y) = (k : ℤ)})
      atTop (𝓝 (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2)) := by
  have h1 : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext y; rw [gaussMap_def, Nat.cast_one]
  have h2 : (gaussDigit : ℝ → ℤ) = genGaussDigit ((1 : ℕ) : ℝ) := by
    ext y; rw [gaussDigit_def, Nat.cast_one]
  have hlog : Real.log (1 + 1 / ((1 : ℕ) : ℝ)) = Real.log 2 := by norm_num
  have h := tendsto_volume_genGaussDigit_iterate le_rfl hk
  rwa [← h1, ← h2, hlog] at h

/-- **Large-Scale Spectral Acceleration Bound (`[0, x]` Form)**: for every integer `N ≥ 1`, every
`n : ℕ`, and every `x ∈ [0, 1]`,
`|(volume.restrict [0, 1]).real ((genGaussMap N)^[n] ⁻¹' [0, x]) - genGaussCDF N x| ≤
x / N ^ (n + 1)`. -/
theorem abs_volume_preimage_iterate_Icc_sub_genGaussCDF_le_div_pow {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' Icc 0 x) -
        genGaussCDF (N : ℝ) x| ≤
      x / (N : ℝ) ^ (n + 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hu0 : 0 ≤ x / (N : ℝ) := div_nonneg hx.1 hNpos.le
  have hpow : genKuzminRate N ^ n ≤ (1 / (N : ℝ)) ^ n :=
    pow_le_pow_left₀ (genKuzminRate_nonneg N) (genKuzminRate_lt_inv_natCast hN).le n
  have hlog0 : 0 ≤ Real.log (1 + x / (N : ℝ)) := Real.log_nonneg (by linarith)
  have hlog : Real.log (1 + x / (N : ℝ)) ≤ x / (N : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x / (N : ℝ))]
  calc
    |(volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' Icc 0 x) -
        genGaussCDF (N : ℝ) x|
        ≤ genKuzminRate N ^ n * Real.log (1 + x / (N : ℝ)) :=
          abs_volume_preimage_iterate_Icc_sub_genGaussCDF_le hN n hx
    _ ≤ (1 / (N : ℝ)) ^ n * (x / (N : ℝ)) :=
          mul_le_mul hpow hlog hlog0 (by positivity)
    _ = x / (N : ℝ) ^ (n + 1) := by
          rw [one_div, inv_pow, div_eq_mul_inv, pow_succ]
          have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
          field_simp

/-- Sublevel `(-∞, x]` counterpart of
`abs_volume_preimage_iterate_Icc_sub_genGaussCDF_le_div_pow`. -/
theorem abs_volume_preimage_iterate_Iic_sub_genGaussCDF_le_div_pow {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(volume.restrict (Icc 0 1)).real ((genGaussMap (N : ℝ))^[n] ⁻¹' Iic x) -
        genGaussCDF (N : ℝ) x| ≤
      x / (N : ℝ) ^ (n + 1) := by
  rw [restrict_Icc_real_eq_of_inter_eq (preimage_iterate_genGaussMap_Iic_inter_Icc (N : ℝ) x n)]
  exact abs_volume_preimage_iterate_Icc_sub_genGaussCDF_le_div_pow hN n hx

end SetAndDistributionEquidistribution

end GenContFract
