/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Dasgupta–Gupta Subspace Projection and Chi-Squared Exponential Tail Bounds

This module develops exact exponential Chernoff tail bounds for chi-squared random variables and
orthogonal projections onto Haar-distributed random subspaces and Gaussian column-span orthogonal
complements, following Lemma 2.2 of Dasgupta and Gupta (2003), all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact chi-squared multiplicative Chernoff tails**:
   `ProbabilityTheory.chiSquaredMeasure_le_mul_le_exp` and
   `ProbabilityTheory.chiSquaredMeasure_ge_mul_le_exp` (together with their `HasLaw` companions
   `ProbabilityTheory.HasLaw.chiSquared_div_le_mul_le_exp` and
   `ProbabilityTheory.HasLaw.chiSquared_div_ge_mul_le_exp`) evaluate the exact optimal exponential
   tilt of `TauCeti.Probability.chiSquaredMeasure k` to establish the sharp bound
   $\exp\bigl(\frac{k}{2}(\log \alpha - \alpha + 1)\bigr)$ on both lower ($0 < \alpha \le 1$) and
   upper ($\alpha \ge 1$) tails.
2. **Dasgupta–Gupta Lemma 2.2 on `MeasureTheory.grassmannianMeasure`**:
   `ProbabilityTheory.grassmannianMeasure_norm_sq_le_le_exp` and
   `ProbabilityTheory.grassmannianMeasure_norm_sq_ge_le_exp` bound the lower and upper tails of
   $\|P z\|^2$ around its mean $(d_2 / d_1) \|z\|^2$ when
   $P \sim \mathrm{grassmannianMeasure}\;d_1\;d_2$ via $O(d_1)$-invariance of `stdGaussian` and
   the independent chi-squared decomposition $\|Y\|^2 = S_1 + S_2$ into coordinate projections of
   dimensions $d_2$ and $d_1 - d_2$.
3. **Gaussian column-span orthogonal complement and general subspace transport**:
   `ProbabilityTheory.stdGaussianMatrixMeasure_orthCompl_norm_sq_le_le_exp` and
   `ProbabilityTheory.stdGaussianMatrixMeasure_orthCompl_norm_sq_ge_le_exp` transfer the
   Grassmannian tails to the orthogonal complement projection $(K(G))^\perp$ of the column space
   of a standard $n \times r$ Gaussian matrix, while
   `ProbabilityTheory.subspaceProjOfLinearIsometryEquiv`,
   `ProbabilityTheory.grassmannianMeasure_subspace_norm_sq_le_le_exp`, and
   `ProbabilityTheory.grassmannianMeasure_subspace_norm_sq_ge_le_exp` transport the inequality to
   random projections inside any fixed subspace $V$ of a finite-dimensional real inner product
   space.

## Main definitions

* `ProbabilityTheory.subspaceProjOfLinearIsometryEquiv`: isometric transport of a rank-`d₂`
  orthogonal projection on `EuclideanSpace ℝ (Fin d₁)` into a subspace `V ≤ E`.

## Main results

* `ProbabilityTheory.chiSquaredMeasure_le_mul_le_exp`,
  `ProbabilityTheory.HasLaw.chiSquared_div_le_mul_le_exp`,
  `ProbabilityTheory.chiSquaredMeasure_ge_mul_le_exp`,
  `ProbabilityTheory.HasLaw.chiSquared_div_ge_mul_le_exp`: exact chi-squared multiplicative
  Chernoff lower and upper tail bounds.
* `ProbabilityTheory.grassmannianMeasure_norm_sq_le_le_exp`,
  `ProbabilityTheory.grassmannianMeasure_norm_sq_ge_le_exp`: Dasgupta–Gupta Lemma 2.2 on
  `MeasureTheory.grassmannianMeasure`.
* `ProbabilityTheory.stdGaussianMatrixMeasure_orthCompl_norm_sq_le_le_exp`,
  `ProbabilityTheory.stdGaussianMatrixMeasure_orthCompl_norm_sq_ge_le_exp`: Gaussian column-span
  orthogonal complement tail bounds.
* `ProbabilityTheory.range_subspaceProjOfLinearIsometryEquiv`,
  `ProbabilityTheory.subspaceProjOfLinearIsometryEquiv_apply`,
  `ProbabilityTheory.norm_subspaceProjOfLinearIsometryEquiv_apply`,
  `ProbabilityTheory.grassmannianMeasure_subspace_norm_sq_le_le_exp`,
  `ProbabilityTheory.grassmannianMeasure_subspace_norm_sq_ge_le_exp`: subspace projection transport
  API and fixed-subspace Dasgupta–Gupta tail bounds.
* `ProbabilityTheory.gaussianSubspaceTail_fin_four_witness`: concrete four-dimensional non-trivial
  witness (`d₁ = 4, d₂ = 2, α = 1 / 2`).

## References

* S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
  Random Structures & Algorithms **22** (2003), no. 1, 60–65, Lemma 2.2,
  `doi:10.1002/rsa.10073`.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge Series in Statistical and Probabilistic Mathematics **47**, Cambridge University Press,
  2018, `doi:10.1017/9781108231596`.

## Tags

chi-squared distribution, Chernoff bound, Grassmannian, random projection, Johnson-Lindenstrauss,
subspace tail
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Exact Dasgupta–Gupta Chi-Squared Exponential Chernoff Tails -/

section ChiSquaredChernoff

private lemma integrable_exp_mul_id_chiSquaredMeasure {k t : ℝ} (hk : 0 ≤ k) (ht : t < 2⁻¹) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (TauCeti.Probability.chiSquaredMeasure k) := by
  rcases hk.eq_or_lt' with rfl | hk_pos
  · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure 0) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]
      trivial
    simpa [integrableExpSet] using hmem
  · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos, mem_Iio]
      rwa [one_div]
    simpa [integrableExpSet] using hmem

private lemma measureReal_preimage_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {ν : Measure ℝ} (hY : HasLaw Y ν μ) {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real (Y ⁻¹' s) = ν.real s := by
  rw [measureReal_def, measureReal_def, ← hY.map_eq,
    Measure.map_apply_of_aemeasurable hY.aemeasurable hs]

private lemma sub_one_div_two_mul_lt_inv_two {α : ℝ} (hα0 : 0 < α) :
    (α - 1) / (2 * α) < 2⁻¹ := by
  rw [div_lt_iff₀ (by positivity)]
  linarith

private lemma exp_neg_mul_mgf_chiSquaredMeasure {k α : ℝ} (hk : 0 ≤ k) (hα0 : 0 < α) :
    let t : ℝ := (α - 1) / (2 * α)
    Real.exp (-t * (α * k)) * mgf id (TauCeti.Probability.chiSquaredMeasure k) t =
      Real.exp ((k / 2) * (Real.log α - α + 1)) := by
  intro t
  have ht_half : t < 2⁻¹ := sub_one_div_two_mul_lt_inv_two hα0
  have h12t : 1 - 2 * t = α⁻¹ := by
    dsimp [t]
    field_simp [hα0.ne']
    ring
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk ht_half, h12t,
    Real.inv_rpow hα0.le, Real.rpow_neg hα0.le, inv_inv, Real.rpow_def_of_pos hα0, ← Real.exp_add]
  congr 1
  dsimp [t]
  field_simp [hα0.ne']
  ring

/-- **Exact chi-squared lower tail bound (Dasgupta–Gupta)**: for `0 ≤ k` and `0 < α ≤ 1`,
`(chiSquaredMeasure k).real {x | x ≤ α * k} ≤ exp ((k / 2) * (log α - α + 1))`. -/
theorem chiSquaredMeasure_le_mul_le_exp {k α : ℝ} (hk : 0 ≤ k) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | x ≤ α * k} ≤
      Real.exp ((k / 2) * (Real.log α - α + 1)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  set t : ℝ := (α - 1) / (2 * α)
  have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have ht_half : t < 2⁻¹ := sub_one_div_two_mul_lt_inv_two hα0
  exact (measure_le_le_exp_mul_mgf (α * k) ht0
    (integrable_exp_mul_id_chiSquaredMeasure hk ht_half)).trans_eq
    (exp_neg_mul_mgf_chiSquaredMeasure hk hα0)

/-- **Lower tail bound for a normalized chi-squared random variable**: if `Y` has law
`chiSquaredMeasure k` (`0 < k`), then for `0 < α ≤ 1`,
`μ.real {ω | Y ω / k ≤ α} ≤ exp ((k / 2) * (log α - α + 1))`. -/
theorem HasLaw.chiSquared_div_le_mul_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} {k α : ℝ}
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) μ)
    (hk : 0 < k) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    μ.real {ω | Y ω / k ≤ α} ≤ Real.exp ((k / 2) * (Real.log α - α + 1)) := by
  have hset : {ω | Y ω / k ≤ α} = Y ⁻¹' Iic (α * k) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic, div_le_iff₀ hk]
  rw [hset, measureReal_preimage_eq_of_hasLaw hY measurableSet_Iic]
  exact chiSquaredMeasure_le_mul_le_exp hk.le hα0 hα1

/-- **Exact chi-squared upper tail bound (Dasgupta–Gupta)**: for `0 ≤ k` and `1 ≤ α`,
`(chiSquaredMeasure k).real {x | α * k ≤ x} ≤ exp ((k / 2) * (log α - α + 1))`. -/
theorem chiSquaredMeasure_ge_mul_le_exp {k α : ℝ} (hk : 0 ≤ k) (hα : 1 ≤ α) :
    (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | α * k ≤ x} ≤
      Real.exp ((k / 2) * (Real.log α - α + 1)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  set t : ℝ := (α - 1) / (2 * α)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht_half : t < 2⁻¹ := sub_one_div_two_mul_lt_inv_two hα0
  exact (measure_ge_le_exp_mul_mgf (α * k) ht0
    (integrable_exp_mul_id_chiSquaredMeasure hk ht_half)).trans_eq
    (exp_neg_mul_mgf_chiSquaredMeasure hk hα0)

/-- **Upper tail bound for a normalized chi-squared random variable**: if `Y` has law
`chiSquaredMeasure k` (`0 < k`), then for `1 ≤ α`,
`μ.real {ω | α ≤ Y ω / k} ≤ exp ((k / 2) * (log α - α + 1))`. -/
theorem HasLaw.chiSquared_div_ge_mul_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} {k α : ℝ}
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) μ)
    (hk : 0 < k) (hα : 1 ≤ α) :
    μ.real {ω | α ≤ Y ω / k} ≤ Real.exp ((k / 2) * (Real.log α - α + 1)) := by
  have hset : {ω | α ≤ Y ω / k} = Y ⁻¹' Ici (α * k) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ici, le_div_iff₀ hk]
  rw [hset, measureReal_preimage_eq_of_hasLaw hY measurableSet_Ici]
  exact chiSquaredMeasure_ge_mul_le_exp hk.le hα

end ChiSquaredChernoff

/-! ### 2. Dasgupta–Gupta Lemma 2.2 on `MeasureTheory.grassmannianMeasure` -/

section GrassmannianSubspaceTail

private lemma exists_orthToLinearIsometryEquiv_apply_eq {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ R : Matrix.orthogonalGroup (Fin d) ℝ,
      MeasureTheory.orthToLinearIsometryEquiv R u = v := by
  obtain ⟨R, hR⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective d
    (Submodule.reflection (ℝ ∙ (u - v))ᗮ)
  refine ⟨R, ?_⟩
  rw [hR]
  exact Submodule.reflection_sub (hu.trans hv.symm)

private lemma ae_ne_zero_stdGaussian_fin {d : ℕ} (hd : 0 < d) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin d)), x ≠ 0 := by
  have hpos : ∀ᵐ r ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2), 0 < r := by
    rw [TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin]
    exact TauCeti.Probability.ae_pos_chiSquaredMeasure (Nat.cast_pos.mpr hd)
  filter_upwards [(ae_map_iff (by fun_prop) measurableSet_Ioi).mp hpos] with x hx h0
  simp [h0] at hx

private lemma continuous_orthToLinearIsometryEquiv_symm_apply (d : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (MeasureTheory.orthToLinearIsometryEquiv p.1).symm p.2 := by
  have hmap : (fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (MeasureTheory.orthToLinearIsometryEquiv p.1).symm p.2) =
      fun p ↦ (MeasureTheory.orthToLinearIsometryEquiv p.1⁻¹).toContinuousLinearMap p.2 := by
    funext p
    have hinv : MeasureTheory.orthToLinearIsometryEquiv p.1⁻¹ =
        (MeasureTheory.orthToLinearIsometryEquiv p.1).symm := by
      rw [map_inv]
      rfl
    rw [hinv]
    rfl
  rw [hmap]
  exact ((MeasureTheory.continuous_orthToLinearIsometryEquiv d).comp
    (continuous_inv.comp continuous_fst)).clm_apply continuous_snd

private lemma grassmannianMeasure_norm_sq_event_eq_stdGaussian
    {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁) (hd₁ : 0 < d₁) {z : EuclideanSpace ℝ (Fin d₁)} (hz : z ≠ 0)
    (rel : ℝ → ℝ → Prop) (hrel_meas : MeasurableSet {q : ℝ × ℝ | rel q.1 q.2})
    (hrel_scale : ∀ {s : ℝ}, 0 < s → ∀ a b : ℝ, rel (s * a) (s * b) ↔ rel a b) :
    (MeasureTheory.grassmannianMeasure d₁ d₂ hd).real
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂ |
          rel (‖P.1 z‖ ^ 2) (‖z‖ ^ 2)} =
      (stdGaussian (EuclideanSpace ℝ (Fin d₁))).real
        {y : EuclideanSpace ℝ (Fin d₁) |
          rel (‖(MeasureTheory.stdCoordProj d₁ d₂ hd).1 y‖ ^ 2) (‖y‖ ^ 2)} := by
  -- Step 1: Normalize `z` to a unit vector `u` and rewrite the Grassmannian event via scaling.
  let E := EuclideanSpace ℝ (Fin d₁)
  let G := Matrix.orthogonalGroup (Fin d₁) ℝ
  let γ : Measure G := MeasureTheory.orthogonalHaarProbMeasure d₁
  let μ : Measure E := stdGaussian E
  let P₀ : MeasureTheory.projectionGrassmannian E d₂ := MeasureTheory.stdCoordProj d₁ d₂ hd
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz2_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
  set u : E := ‖z‖⁻¹ • z
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hz
  have hz_eq : z = ‖z‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
  have hunit_P (P : MeasureTheory.projectionGrassmannian E d₂) :
      rel (‖P.1 z‖ ^ 2) (‖z‖ ^ 2) ↔ rel (‖P.1 u‖ ^ 2) 1 := by
    have hPz : ‖P.1 z‖ ^ 2 = ‖z‖ ^ 2 * ‖P.1 u‖ ^ 2 := by
      conv_lhs => rw [hz_eq]
      rw [map_smul, norm_smul, Real.norm_of_nonneg hz_pos.le, mul_pow]
    have hz1 : ‖z‖ ^ 2 = ‖z‖ ^ 2 * 1 := (mul_one _).symm
    rw [hPz]
    conv_lhs => arg 2; rw [hz1]
    exact hrel_scale hz2_pos _ _
  -- Step 2: Form the product event `S` on `O(d₁) × E` and evaluate its `Q`-sections by
  -- orthogonal invariance of `stdGaussian E`.
  let S : Set (G × E) :=
    {p | rel (‖P₀.1 ((MeasureTheory.orthToLinearIsometryEquiv p.1).symm p.2)‖ ^ 2) (‖p.2‖ ^ 2)}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous fun p : G × E ↦
        (‖P₀.1 ((MeasureTheory.orthToLinearIsometryEquiv p.1).symm p.2)‖ ^ 2, ‖p.2‖ ^ 2) :=
      ((P₀.1.continuous.comp
        (continuous_orthToLinearIsometryEquiv_symm_apply d₁)).norm.pow 2).prodMk
        (continuous_snd.norm.pow 2)
    exact hrel_meas.preimage hcont.measurable
  have hsec_Q (Q : G) :
      μ (Prod.mk Q ⁻¹' S) = μ {y : E | rel (‖P₀.1 y‖ ^ 2) (‖y‖ ^ 2)} := by
    let U : E ≃ₗᵢ[ℝ] E := (MeasureTheory.orthToLinearIsometryEquiv Q).symm
    have hpre : Prod.mk Q ⁻¹' S = U ⁻¹' {y : E | rel (‖P₀.1 y‖ ^ 2) (‖y‖ ^ 2)} := by
      ext x
      simp only [mem_preimage, S, mem_ofPred_eq, U, U.norm_map]
    have htarget_meas : MeasurableSet {y : E | rel (‖P₀.1 y‖ ^ 2) (‖y‖ ^ 2)} := by
      have hcont : Continuous fun y : E ↦ (‖P₀.1 y‖ ^ 2, ‖y‖ ^ 2) :=
        (P₀.1.continuous.norm.pow 2).prodMk (continuous_norm.pow 2)
      exact hrel_meas.preimage hcont.measurable
    rw [hpre, ← Measure.map_apply U.continuous.measurable htarget_meas, stdGaussian_map U]
  -- Step 3: Evaluate `x`-sections of `S` for `μ`-a.e. `x ≠ 0` via left-Haar invariance.
  have hsec_x : ∀ᵐ x ∂μ,
      γ ((fun Q : G ↦ (Q, x)) ⁻¹' S) =
        (MeasureTheory.grassmannianMeasure d₁ d₂ hd)
          {P : MeasureTheory.projectionGrassmannian E d₂ | rel (‖P.1 z‖ ^ 2) (‖z‖ ^ 2)} := by
    filter_upwards [ae_ne_zero_stdGaussian_fin hd₁] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
    set v : E := ‖x‖⁻¹ • x
    have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hx
    have hx_eq : x = ‖x‖ • v := by
      simp only [v, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    obtain ⟨R, hRu⟩ := exists_orthToLinearIsometryEquiv_apply_eq hu_norm hv_norm
    have hpre_x : (fun Q : G ↦ (Q, x)) ⁻¹' S =
        (R⁻¹ * ·) ⁻¹' {Q' : G |
          rel (‖P₀.1 ((MeasureTheory.orthToLinearIsometryEquiv Q').symm u)‖ ^ 2) 1} := by
      ext Q
      simp only [mem_preimage, S, mem_ofPred_eq]
      have hQx : (MeasureTheory.orthToLinearIsometryEquiv Q).symm x =
          ‖x‖ • (MeasureTheory.orthToLinearIsometryEquiv (R⁻¹ * Q)).symm u := by
        conv_lhs => rw [hx_eq]
        rw [map_smul, ← hRu]
        congr 1
        have h1 : (MeasureTheory.orthToLinearIsometryEquiv Q).symm
            (MeasureTheory.orthToLinearIsometryEquiv R u) =
            MeasureTheory.orthToLinearIsometryEquiv (Q⁻¹ * R) u := by
          rw [map_mul, map_inv]
          rfl
        have h2 : (MeasureTheory.orthToLinearIsometryEquiv (R⁻¹ * Q)).symm u =
            MeasureTheory.orthToLinearIsometryEquiv (Q⁻¹ * R) u := by
          have hinv : (R⁻¹ * Q)⁻¹ = Q⁻¹ * R := by group
          have hsymm : (MeasureTheory.orthToLinearIsometryEquiv (R⁻¹ * Q)).symm =
              MeasureTheory.orthToLinearIsometryEquiv (R⁻¹ * Q)⁻¹ := by
            rw [map_inv]
            rfl
          rw [hsymm, hinv]
        rw [h1, h2]
      rw [hQx, map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le, mul_pow]
      conv_lhs => arg 2; rw [← mul_one (‖x‖ ^ 2)]
      exact hrel_scale hx2_pos _ _
    have htarget_G : MeasurableSet {Q' : G |
        rel (‖P₀.1 ((MeasureTheory.orthToLinearIsometryEquiv Q').symm u)‖ ^ 2) 1} := by
      have hcont : Continuous fun Q' : G ↦
          (‖P₀.1 ((MeasureTheory.orthToLinearIsometryEquiv Q').symm u)‖ ^ 2, (1 : ℝ)) :=
        ((P₀.1.continuous.comp ((continuous_orthToLinearIsometryEquiv_symm_apply d₁).comp
          (continuous_id.prodMk continuous_const))).norm.pow 2).prodMk continuous_const
      exact hrel_meas.preimage hcont.measurable
    have htarget_P : MeasurableSet {P : MeasureTheory.projectionGrassmannian E d₂ |
        rel (‖P.1 z‖ ^ 2) (‖z‖ ^ 2)} := by
      have hcont : Continuous fun P : MeasureTheory.projectionGrassmannian E d₂ ↦
          (‖P.1 z‖ ^ 2, ‖z‖ ^ 2) :=
        (((continuous_subtype_val.clm_apply continuous_const).norm).pow 2).prodMk continuous_const
      exact hrel_meas.preimage hcont.measurable
    have hpre_P : (fun Q' : G ↦ MeasureTheory.orthConjProj Q' P₀) ⁻¹'
        {P : MeasureTheory.projectionGrassmannian E d₂ | rel (‖P.1 z‖ ^ 2) (‖z‖ ^ 2)} =
        {Q' : G | rel (‖P₀.1 ((MeasureTheory.orthToLinearIsometryEquiv Q').symm u)‖ ^ 2) 1} := by
      ext Q'
      rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, hunit_P, MeasureTheory.orthConjProj_apply,
        LinearIsometryEquiv.norm_map]
    rw [hpre_x, ← Measure.map_apply (measurable_const_mul R⁻¹) htarget_G,
      map_mul_left_eq_self γ R⁻¹, MeasureTheory.grassmannianMeasure_def,
      Measure.map_apply (MeasureTheory.measurable_orthConjProj_left P₀) htarget_P, hpre_P]
  -- Step 4: Equate the two Tonelli iterated integrals of `(γ.prod μ) S`.
  have hprod1 : (γ.prod μ) S = μ {y : E | rel (‖P₀.1 y‖ ^ 2) (‖y‖ ^ 2)} := by
    rw [Measure.prod_apply hS_meas]
    simp_rw [hsec_Q]
    rw [lintegral_const, measure_univ, mul_one]
  have hprod2 : (γ.prod μ) S = (MeasureTheory.grassmannianMeasure d₁ d₂ hd)
      {P : MeasureTheory.projectionGrassmannian E d₂ | rel (‖P.1 z‖ ^ 2) (‖z‖ ^ 2)} := by
    rw [Measure.prod_apply_symm hS_meas, lintegral_congr_ae hsec_x, lintegral_const,
      measure_univ, mul_one]
  rw [measureReal_def, measureReal_def, ← hprod2, hprod1]

private lemma indepFun_stdCoordProj_norm_sq {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁) :
    IndepFun
      (fun y : EuclideanSpace ℝ (Fin d₁) ↦
        ‖(MeasureTheory.stdCoordProj d₁ d₂ hd).1 y‖ ^ 2)
      (fun y : EuclideanSpace ℝ (Fin d₁) ↦
        ‖(MeasureTheory.stdCoordSubspace d₁ d₂ hd)ᗮ.orthogonalProjectionOnto y‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d₁))) := by
  let W := MeasureTheory.stdCoordSubspace d₁ d₂ hd
  let K : Bool → Submodule ℝ (EuclideanSpace ℝ (Fin d₁)) := fun b ↦ if b then W else Wᗮ
  have hK : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact W.isOrtho_orthogonal_right.symm
    · exact W.isOrtho_orthogonal_right
    · exact absurd rfl hij
  have hind :=
    (TauCeti.Probability.iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian K hK).indepFun
      (by decide : true ≠ false)
  have hfst : (fun y : EuclideanSpace ℝ (Fin d₁) ↦ ‖(K true).orthogonalProjectionOnto y‖ ^ 2) =
      fun y ↦ ‖(MeasureTheory.stdCoordProj d₁ d₂ hd).1 y‖ ^ 2 := by
    funext y
    dsimp [K]
    rw [MeasureTheory.coe_stdCoordProj, Submodule.starProjection_apply, Submodule.norm_coe]
  rw [← hfst]
  exact hind

private lemma hasLaw_stdCoordProj_norm_sq {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁) :
    HasLaw
      (fun y : EuclideanSpace ℝ (Fin d₁) ↦ ‖(MeasureTheory.stdCoordProj d₁ d₂ hd).1 y‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure d₂)
      (stdGaussian (EuclideanSpace ℝ (Fin d₁))) := by
  refine ⟨by fun_prop, ?_⟩
  rw [MeasureTheory.coe_stdCoordProj, Submodule.map_norm_sq_starProjection_stdGaussian,
    MeasureTheory.finrank_stdCoordSubspace]

private lemma hasLaw_stdCoordSubspace_orth_norm_sq {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁) :
    HasLaw
      (fun y : EuclideanSpace ℝ (Fin d₁) ↦
        ‖(MeasureTheory.stdCoordSubspace d₁ d₂ hd)ᗮ.orthogonalProjectionOnto y‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((d₁ - d₂ : ℕ) : ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d₁))) := by
  let W := MeasureTheory.stdCoordSubspace d₁ d₂ hd
  have hfin : Module.finrank ℝ ↥(Wᗮ) = d₁ - d₂ := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [MeasureTheory.finrank_stdCoordSubspace, finrank_euclideanSpace_fin] at hsum
    omega
  refine ⟨by fun_prop, ?_⟩
  have hmap := Submodule.map_norm_sq_starProjection_stdGaussian (Wᗮ)
  simp only [Submodule.starProjection_apply, Submodule.norm_coe, hfin] at hmap
  exact hmap

private lemma norm_sq_eq_stdCoordProj_add_orth {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    (y : EuclideanSpace ℝ (Fin d₁)) :
    ‖y‖ ^ 2 =
      ‖(MeasureTheory.stdCoordProj d₁ d₂ hd).1 y‖ ^ 2 +
        ‖(MeasureTheory.stdCoordSubspace d₁ d₂ hd)ᗮ.orthogonalProjectionOnto y‖ ^ 2 := by
  rw [Submodule.norm_sq_eq_add_norm_sq_projection y (MeasureTheory.stdCoordSubspace d₁ d₂ hd)]
  rw [MeasureTheory.coe_stdCoordProj, Submodule.starProjection_apply, Submodule.norm_coe]

private lemma norm_sq_eq_of_mem_projectionGrassmannian_self {d : ℕ}
    (P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) d)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖P.1 z‖ ^ 2 = ‖z‖ ^ 2 := by
  have hmem : P.1 ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := by
    simp
  rw [MeasureTheory.projectionGrassmannian_finrank, mem_singleton_iff] at hmem
  rw [hmem, ContinuousLinearMap.id_apply]

private lemma integrable_exp_mul_const_of_hasLaw_chiSquared
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → ℝ} {k : ℕ}
    (hS : HasLaw S (TauCeti.Probability.chiSquaredMeasure k) μ) {t c : ℝ} (htc : c * t < 2⁻¹) :
    Integrable (fun y ↦ Real.exp (t * (c * S y))) μ := by
  have h2 : Integrable (fun x : ℝ ↦ Real.exp (t * (c * x)))
      (TauCeti.Probability.chiSquaredMeasure k) := by
    simpa only [mul_comm c t, mul_assoc] using
      integrable_exp_mul_id_chiSquaredMeasure (Nat.cast_nonneg k) htc
  simpa only [Function.comp_def] using hS.integrable_comp h2

private lemma mgf_const_mul_of_hasLaw_chiSquared
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → ℝ} {k : ℕ}
    (hS : HasLaw S (TauCeti.Probability.chiSquaredMeasure k) μ) {t c : ℝ} (htc : c * t < 2⁻¹) :
    mgf (fun y ↦ c * S y) μ t = (1 - 2 * (c * t)) ^ (-((k : ℝ) / 2)) := by
  have hmap : mgf (fun y ↦ c * S y) μ t =
      mgf (fun x : ℝ ↦ c * x) (TauCeti.Probability.chiSquaredMeasure k) t := by
    change mgf ((fun x : ℝ ↦ c * x) ∘ S) μ t = _
    rw [← mgf_map hS.aemeasurable (by fun_prop), hS.map_eq]
  rw [hmap, mgf_const_mul, show (fun x : ℝ ↦ x) = id from rfl,
    TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg k) htc]

private lemma stdCoordProj_norm_sq_ratio_mgf_bound
    {d₁ d₂ : ℕ} (hd₂ : 0 < d₂) (hd_lt : d₂ < d₁) {α : ℝ} (hα0 : 0 < α) (hαB : α * d₂ < d₁) :
    let E := EuclideanSpace ℝ (Fin d₁)
    let μ := stdGaussian E
    let S₁ : E → ℝ := fun y ↦ ‖(MeasureTheory.stdCoordProj d₁ d₂ hd_lt.le).1 y‖ ^ 2
    let S₂ : E → ℝ := fun y ↦
      ‖(MeasureTheory.stdCoordSubspace d₁ d₂ hd_lt.le)ᗮ.orthogonalProjectionOnto y‖ ^ 2
    let B : ℝ := (d₁ : ℝ) - α * (d₂ : ℝ)
    let t : ℝ := |1 - α| / (2 * α * B)
    let c₁ : ℝ := if α ≤ 1 then -B else B
    let c₂ : ℝ := if α ≤ 1 then α * (d₂ : ℝ) else -(α * (d₂ : ℝ))
    Integrable (fun y ↦ Real.exp (t * (c₁ * S₁ y + c₂ * S₂ y))) μ ∧
      mgf (fun y ↦ c₁ * S₁ y + c₂ * S₂ y) μ t ≤
        Real.exp ((d₂ : ℝ) / 2 * (Real.log α - α + 1)) := by
  intro E μ S₁ S₂ B t c₁ c₂
  have hd : d₂ ≤ d₁ := hd_lt.le
  have hd_sub_pos : (0 : ℝ) < ((d₁ - d₂ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd_lt)
  have hB_pos : 0 < B := sub_pos.mpr hαB
  have hsub_cast : ((d₁ - d₂ : ℕ) : ℝ) = (d₁ : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd
  have hS₁_law := hasLaw_stdCoordProj_norm_sq hd
  have hS₂_law := hasLaw_stdCoordSubspace_orth_norm_sq hd
  have hindep : IndepFun (fun y ↦ c₁ * S₁ y) (fun y ↦ c₂ * S₂ y) μ :=
    (indepFun_stdCoordProj_norm_sq hd).comp (φ := fun r ↦ c₁ * r) (ψ := fun r ↦ c₂ * r)
      (by fun_prop) (by fun_prop)
  -- Step 1: Compute the tilted parameters `c₁ * t` and `c₂ * t` and check both are `< 1 / 2`.
  have hc₁ : c₁ * t = (α - 1) / (2 * α) := by
    dsimp [c₁, t]
    rcases le_or_gt α 1 with hle | hgt
    · rw [ite_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      field_simp [hα0.ne', hB_pos.ne']
      ring
    · rw [ite_eq_right (not_le.mpr hgt), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hgt.le)]
      field_simp [hα0.ne', hB_pos.ne']
  have hc₂ : c₂ * t = (1 - α) * (d₂ : ℝ) / (2 * B) := by
    dsimp [c₂, t]
    rcases le_or_gt α 1 with hle | hgt
    · rw [ite_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      field_simp [hα0.ne', hB_pos.ne']
    · rw [ite_eq_right (not_le.mpr hgt), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hgt.le)]
      field_simp [hα0.ne', hB_pos.ne']
      ring
  have ht_c₁ : c₁ * t < 2⁻¹ := by
    rw [hc₁, div_lt_iff₀ (by positivity)]
    linarith
  have ht_c₂ : c₂ * t < 2⁻¹ := by
    rw [hc₂, div_lt_iff₀ (by positivity)]
    dsimp [B]
    nlinarith
  -- Step 2: Establish exponential integrability and factor the joint MGF via independence.
  have hint₁ := integrable_exp_mul_const_of_hasLaw_chiSquared hS₁_law ht_c₁
  have hint₂ := integrable_exp_mul_const_of_hasLaw_chiSquared hS₂_law ht_c₂
  refine ⟨hindep.integrable_exp_mul_add hint₁ hint₂, ?_⟩
  have hmgf₁ := mgf_const_mul_of_hasLaw_chiSquared hS₁_law ht_c₁
  have hmgf₂ := mgf_const_mul_of_hasLaw_chiSquared hS₂_law ht_c₂
  have h12_c₁ : 1 - 2 * (c₁ * t) = α⁻¹ := by
    rw [hc₁]
    field_simp [hα0.ne']
    ring
  have h12_c₂ : 1 - 2 * (c₂ * t) = ((d₁ - d₂ : ℕ) : ℝ) / B := by
    rw [hc₂, hsub_cast]
    dsimp [B]
    field_simp [hB_pos.ne']
    ring
  have hmgf_sum : mgf (fun y ↦ c₁ * S₁ y + c₂ * S₂ y) μ t =
      mgf (fun y ↦ c₁ * S₁ y) μ t * mgf (fun y ↦ c₂ * S₂ y) μ t :=
    hindep.mgf_add (by fun_prop) (by fun_prop)
  rw [hmgf_sum, hmgf₁, hmgf₂, h12_c₁, h12_c₂,
    Real.inv_rpow hα0.le, Real.rpow_neg hα0.le, inv_inv,
    Real.rpow_def_of_pos hα0, Real.rpow_def_of_pos (div_pos hd_sub_pos hB_pos), ← Real.exp_add]
  -- Step 3: Bound the log term using `log x ≤ x - 1`.
  refine Real.exp_le_exp.mpr ?_
  have hlog_neg : Real.log (((d₁ - d₂ : ℕ) : ℝ) / B) = -Real.log (B / ((d₁ - d₂ : ℕ) : ℝ)) := by
    rw [Real.log_div hd_sub_pos.ne' hB_pos.ne', Real.log_div hB_pos.ne' hd_sub_pos.ne']
    ring
  have hlog_le : Real.log (B / ((d₁ - d₂ : ℕ) : ℝ)) ≤
      (1 - α) * (d₂ : ℝ) / ((d₁ - d₂ : ℕ) : ℝ) := by
    refine (Real.log_le_sub_one_of_pos (div_pos hB_pos hd_sub_pos)).trans_eq ?_
    rw [hsub_cast]
    dsimp [B]
    have hd_sub_ne : (d₁ : ℝ) - (d₂ : ℝ) ≠ 0 := by linarith [hsub_cast]
    field_simp [hd_sub_ne]
    ring
  have hmul_le : Real.log (B / ((d₁ - d₂ : ℕ) : ℝ)) * (((d₁ - d₂ : ℕ) : ℝ) / 2) ≤
      ((1 - α) * (d₂ : ℝ) / ((d₁ - d₂ : ℕ) : ℝ)) * (((d₁ - d₂ : ℕ) : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hlog_le (by positivity)
  have hsimp : ((1 - α) * (d₂ : ℝ) / ((d₁ - d₂ : ℕ) : ℝ)) * (((d₁ - d₂ : ℕ) : ℝ) / 2) =
      (d₂ : ℝ) / 2 * (1 - α) := by
    field_simp [hd_sub_pos.ne']
  rw [hlog_neg]
  linarith

private lemma stdGaussian_stdCoordProj_tail_of_subset
    {d₁ d₂ : ℕ} (hd₂ : 0 < d₂) (hd_lt : d₂ < d₁) {α : ℝ} (hα0 : 0 < α)
    (hαB : α * (d₂ : ℝ) < (d₁ : ℝ)) {S : Set (EuclideanSpace ℝ (Fin d₁))}
    (hS : S ⊆ {y : EuclideanSpace ℝ (Fin d₁) |
      0 ≤ (if α ≤ 1 then -((d₁ : ℝ) - α * (d₂ : ℝ)) else (d₁ : ℝ) - α * (d₂ : ℝ)) *
            ‖(MeasureTheory.stdCoordProj d₁ d₂ hd_lt.le).1 y‖ ^ 2 +
          (if α ≤ 1 then α * (d₂ : ℝ) else -(α * (d₂ : ℝ))) *
            ‖(MeasureTheory.stdCoordSubspace d₁ d₂ hd_lt.le)ᗮ.orthogonalProjectionOnto y‖ ^ 2}) :
    (stdGaussian (EuclideanSpace ℝ (Fin d₁))).real S ≤
      Real.exp ((d₂ : ℝ) / 2 * (Real.log α - α + 1)) := by
  have ht0 : 0 ≤ |1 - α| / (2 * α * ((d₁ : ℝ) - α * (d₂ : ℝ))) := by
    have : 0 < (d₁ : ℝ) - α * (d₂ : ℝ) := sub_pos.mpr hαB
    positivity
  have hmgf := stdCoordProj_norm_sq_ratio_mgf_bound hd₂ hd_lt hα0 hαB
  have htail := (measureReal_mono hS).trans (measure_ge_le_exp_mul_mgf 0 ht0 hmgf.1)
  simp only [mul_zero, Real.exp_zero, one_mul] at htail
  exact htail.trans hmgf.2

/-- **Dasgupta–Gupta Lemma 2.2 (lower tail on `grassmannianMeasure`)**: for `d₂ ≤ d₁`, `0 < α ≤ 1`,
and nonzero `z : EuclideanSpace ℝ (Fin d₁)`, the probability under `grassmannianMeasure d₁ d₂ hd`
that `‖P z‖ ^ 2 ≤ (α * d₂ / d₁) * ‖z‖ ^ 2` is at most `exp ((d₂ / 2) * (log α - α + 1))`. -/
theorem grassmannianMeasure_norm_sq_le_le_exp
    {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {z : EuclideanSpace ℝ (Fin d₁)} (hz : z ≠ 0) :
    (MeasureTheory.grassmannianMeasure d₁ d₂ hd).real
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂ |
          ‖P.1 z‖ ^ 2 ≤ (α * (d₂ : ℝ) / (d₁ : ℝ)) * ‖z‖ ^ 2} ≤
      Real.exp ((d₂ : ℝ) / 2 * (Real.log α - α + 1)) := by
  -- Step 1: Handle the degenerate cases `d₂ = 0` and `d₂ = d₁`.
  rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂
  · simp only [Nat.cast_zero, zero_div, zero_mul, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₂ hd
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  rcases eq_or_lt_of_le hd with rfl | hd_lt
  · rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
    · rw [Real.log_one]
      norm_num
    · have hempty :
          {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₂)) d₂ |
            ‖P.1 z‖ ^ 2 ≤ (α * (d₂ : ℝ) / (d₂ : ℝ)) * ‖z‖ ^ 2} = ∅ := by
        ext P
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        rw [norm_sq_eq_of_mem_projectionGrassmannian_self P z,
          show α * (d₂ : ℝ) / (d₂ : ℝ) = α by field_simp [hd₁_pos.ne']]
        have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
        nlinarith
      rw [hempty, measureReal_empty]
      positivity
  -- Step 2: Transfer from the Grassmannian measure to `stdGaussian (EuclideanSpace ℝ (Fin d₁))`.
  have hrel_meas : MeasurableSet {q : ℝ × ℝ | q.1 ≤ (α * (d₂ : ℝ) / (d₁ : ℝ)) * q.2} :=
    isClosed_le continuous_fst (continuous_const.mul continuous_snd) |>.measurableSet
  have hrel_scale : ∀ {s : ℝ}, 0 < s → ∀ a b : ℝ,
      s * a ≤ (α * (d₂ : ℝ) / (d₁ : ℝ)) * (s * b) ↔ a ≤ (α * (d₂ : ℝ) / (d₁ : ℝ)) * b := by
    intro s hs a b
    rw [mul_left_comm (α * (d₂ : ℝ) / (d₁ : ℝ)) s b]
    exact mul_le_mul_iff_of_pos_left hs
  rw [grassmannianMeasure_norm_sq_event_eq_stdGaussian hd hd₁ hz
    (fun a b ↦ a ≤ (α * (d₂ : ℝ) / (d₁ : ℝ)) * b) hrel_meas hrel_scale]
  -- Step 3: Apply the chi-squared Chernoff MGF bound to the linear combination event.
  have hαB : α * (d₂ : ℝ) < (d₁ : ℝ) := by
    have hlt : (d₂ : ℝ) < (d₁ : ℝ) := Nat.cast_lt.mpr hd_lt
    nlinarith [Nat.cast_nonneg (α := ℝ) d₂]
  refine stdGaussian_stdCoordProj_tail_of_subset hd₂ hd_lt hα0 hαB ?_
  intro y hy
  change ‖(MeasureTheory.stdCoordProj d₁ d₂ hd).1 y‖ ^ 2 ≤
    (α * (d₂ : ℝ) / (d₁ : ℝ)) * ‖y‖ ^ 2 at hy
  simp only [mem_ofPred_eq, ite_eq_left hα1]
  have hnorm := norm_sq_eq_stdCoordProj_add_orth hd y
  rw [hnorm, div_mul_eq_mul_div, le_div_iff₀ hd₁_pos] at hy
  linarith

/-- **Dasgupta–Gupta Lemma 2.2 (upper tail on `grassmannianMeasure`)**: for `d₂ ≤ d₁`, `1 ≤ α`,
and nonzero `z : EuclideanSpace ℝ (Fin d₁)`, the probability under `grassmannianMeasure d₁ d₂ hd`
that `(α * d₂ / d₁) * ‖z‖ ^ 2 ≤ ‖P z‖ ^ 2` is at most `exp ((d₂ / 2) * (log α - α + 1))`. -/
theorem grassmannianMeasure_norm_sq_ge_le_exp
    {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁) {α : ℝ} (hα : 1 ≤ α)
    {z : EuclideanSpace ℝ (Fin d₁)} (hz : z ≠ 0) :
    (MeasureTheory.grassmannianMeasure d₁ d₂ hd).real
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂ |
          (α * (d₂ : ℝ) / (d₁ : ℝ)) * ‖z‖ ^ 2 ≤ ‖P.1 z‖ ^ 2} ≤
      Real.exp ((d₂ : ℝ) / 2 * (Real.log α - α + 1)) := by
  -- Step 1: Handle the degenerate cases `d₂ = 0`, `α = 1`, and `d₂ = d₁`.
  rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂
  · simp only [Nat.cast_zero, zero_div, zero_mul, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₂ hd
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · rw [Real.log_one]
    norm_num
  rcases eq_or_lt_of_le hd with rfl | hd_lt
  · have hempty :
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₂)) d₂ |
          (α * (d₂ : ℝ) / (d₂ : ℝ)) * ‖z‖ ^ 2 ≤ ‖P.1 z‖ ^ 2} = ∅ := by
      ext P
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      rw [norm_sq_eq_of_mem_projectionGrassmannian_self P z,
        show α * (d₂ : ℝ) / (d₂ : ℝ) = α by field_simp [hd₁_pos.ne']]
      have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      nlinarith
    rw [hempty, measureReal_empty]
    positivity
  -- Step 2: Transfer from the Grassmannian measure to `stdGaussian (EuclideanSpace ℝ (Fin d₁))`.
  have hrel_meas : MeasurableSet {q : ℝ × ℝ | (α * (d₂ : ℝ) / (d₁ : ℝ)) * q.2 ≤ q.1} :=
    isClosed_le (continuous_const.mul continuous_snd) continuous_fst |>.measurableSet
  have hrel_scale : ∀ {s : ℝ}, 0 < s → ∀ a b : ℝ,
      (α * (d₂ : ℝ) / (d₁ : ℝ)) * (s * b) ≤ s * a ↔ (α * (d₂ : ℝ) / (d₁ : ℝ)) * b ≤ a := by
    intro s hs a b
    rw [mul_left_comm (α * (d₂ : ℝ) / (d₁ : ℝ)) s b]
    exact mul_le_mul_iff_of_pos_left hs
  rw [grassmannianMeasure_norm_sq_event_eq_stdGaussian hd hd₁ hz
    (fun a b ↦ (α * (d₂ : ℝ) / (d₁ : ℝ)) * b ≤ a) hrel_meas hrel_scale]
  -- Step 3: Apply the Chernoff MGF bound when `α * d₂ < d₁`, and note measure zero otherwise.
  by_cases hαB : α * (d₂ : ℝ) < (d₁ : ℝ)
  · refine stdGaussian_stdCoordProj_tail_of_subset hd₂ hd_lt hα0 hαB ?_
    intro y hy
    change (α * (d₂ : ℝ) / (d₁ : ℝ)) * ‖y‖ ^ 2 ≤
      ‖(MeasureTheory.stdCoordProj d₁ d₂ hd).1 y‖ ^ 2 at hy
    simp only [mem_ofPred_eq, ite_eq_right (not_le.mpr hα_gt)]
    have hnorm := norm_sq_eq_stdCoordProj_add_orth hd y
    rw [hnorm, div_mul_eq_mul_div, div_le_iff₀ hd₁_pos] at hy
    linarith
  · push Not at hαB
    let E := EuclideanSpace ℝ (Fin d₁)
    let μ := stdGaussian E
    let S₁ : E → ℝ := fun y ↦ ‖(MeasureTheory.stdCoordProj d₁ d₂ hd).1 y‖ ^ 2
    let S₂ : E → ℝ := fun y ↦
      ‖(MeasureTheory.stdCoordSubspace d₁ d₂ hd)ᗮ.orthogonalProjectionOnto y‖ ^ 2
    have hS₂_law := hasLaw_stdCoordSubspace_orth_norm_sq hd
    have hS₂_pos : ∀ᵐ y ∂μ, 0 < S₂ y := by
      have hpos : ∀ᵐ r ∂μ.map S₂, 0 < r := by
        rw [hS₂_law.map_eq]
        exact TauCeti.Probability.ae_pos_chiSquaredMeasure
          (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd_lt))
      exact (ae_map_iff hS₂_law.aemeasurable measurableSet_Ioi).mp hpos
    have hae_notMem : ∀ᵐ y ∂μ,
        y ∉ {y : E | (α * (d₂ : ℝ) / (d₁ : ℝ)) * ‖y‖ ^ 2 ≤ S₁ y} := by
      filter_upwards [hS₂_pos] with y hy2 hmem
      change (α * (d₂ : ℝ) / (d₁ : ℝ)) * ‖y‖ ^ 2 ≤ S₁ y at hmem
      have hnorm : ‖y‖ ^ 2 = S₁ y + S₂ y := norm_sq_eq_stdCoordProj_add_orth hd y
      have hS₁_nn : 0 ≤ S₁ y := sq_nonneg _
      have hratio : 1 ≤ α * (d₂ : ℝ) / (d₁ : ℝ) := (one_le_div hd₁_pos).mpr hαB
      rw [hnorm] at hmem
      nlinarith
    have hzero : μ {y : E | (α * (d₂ : ℝ) / (d₁ : ℝ)) * ‖y‖ ^ 2 ≤ S₁ y} = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr hae_notMem
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
    positivity

end GrassmannianSubspaceTail

/-! ### 3. Gaussian Column-Span Orthogonal Complement and Subspace Transport -/

section GaussianOrthComplAndSubspace

private lemma range_toEuclideanLin_eq {n r : ℕ} (G : Matrix (Fin n) (Fin r) ℝ) :
    LinearMap.range (Matrix.toEuclideanLin G) =
      LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u.ofLp, hu⟩, fun ⟨u, hu⟩ ↦ ⟨WithLp.toLp 2 u, hu⟩⟩

private lemma map_orthCompl_rangeProjOrStd_eq_grassmannianMeasure {n r : ℕ} (hr : r ≤ n) :
    (MeasureTheory.stdGaussianMatrixMeasure n r).map
        (MeasureTheory.orthComplProjEquiv n r hr ∘ MeasureTheory.rangeProjOrStd n r hr) =
      MeasureTheory.grassmannianMeasure n (n - r) (Nat.sub_le n r) := by
  rw [← Measure.map_map (MeasureTheory.orthComplProjEquiv n r hr).continuous.measurable
    (MeasureTheory.measurable_rangeProjOrStd n r hr),
    MeasureTheory.map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure,
    (MeasureTheory.measurePreserving_orthComplProj n r hr).map_eq]

private lemma ae_orthCompl_rangeProjOrStd_eq_starProjection {n r : ℕ} (hr : r ≤ n) :
    ∀ᵐ G ∂MeasureTheory.stdGaussianMatrixMeasure n r,
      ((MeasureTheory.orthComplProjEquiv n r hr (MeasureTheory.rangeProjOrStd n r hr G) :
          MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - r)) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        (LinearMap.range (Matrix.toEuclideanLin G))ᗮ.starProjection := by
  filter_upwards [MeasureTheory.ae_finrank_range_stdGaussianMatrixMeasure n r hr] with G hG
  rw [MeasureTheory.coe_orthComplProjEquiv, MeasureTheory.coe_rangeProjOrStd_of_finrank_eq hr hG,
    ContinuousLinearMap.starProjection_orthCompl]
  have horth :
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin).rangeᗮ =
        (LinearMap.range (Matrix.toEuclideanLin G))ᗮ :=
    congrArg Submodule.orthogonal (range_toEuclideanLin_eq G).symm
  simp only [horth]

private lemma stdGaussianMatrixMeasure_orthCompl_norm_sq_event_eq
    {n r : ℕ} (hr : r ≤ n) {z : EuclideanSpace ℝ (Fin n)}
    (P_pred : ℝ → Prop) (hP_meas : MeasurableSet {x : ℝ | P_pred x}) :
    (MeasureTheory.stdGaussianMatrixMeasure n r).real
        {G : Matrix (Fin n) (Fin r) ℝ |
          P_pred (‖(LinearMap.range (Matrix.toEuclideanLin G))ᗮ.starProjection z‖ ^ 2)} =
      (MeasureTheory.grassmannianMeasure n (n - r) (Nat.sub_le n r)).real
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - r) |
          P_pred (‖P.1 z‖ ^ 2)} := by
  let ψ := MeasureTheory.orthComplProjEquiv n r hr ∘ MeasureTheory.rangeProjOrStd n r hr
  have hψ_meas : Measurable ψ :=
    (MeasureTheory.orthComplProjEquiv n r hr).continuous.measurable.comp
      (MeasureTheory.measurable_rangeProjOrStd n r hr)
  let S : Set (MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - r)) :=
    {P | P_pred (‖P.1 z‖ ^ 2)}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous fun P :
        MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - r) ↦ ‖P.1 z‖ ^ 2 :=
      (continuous_subtype_val.clm_apply continuous_const).norm.pow 2
    exact hP_meas.preimage hcont.measurable
  have hae : {G : Matrix (Fin n) (Fin r) ℝ |
      P_pred (‖(LinearMap.range (Matrix.toEuclideanLin G))ᗮ.starProjection z‖ ^ 2)}
      =ᵐ[MeasureTheory.stdGaussianMatrixMeasure n r] ψ ⁻¹' S := by
    filter_upwards [ae_orthCompl_rangeProjOrStd_eq_starProjection hr] with G hG
    simp only [mem_ofPred_eq, mem_preimage, S, ψ, Function.comp_apply, hG]
  rw [measureReal_congr hae, ← map_measureReal_apply hψ_meas hS_meas,
    map_orthCompl_rangeProjOrStd_eq_grassmannianMeasure hr]

/-- **Gaussian column-span orthogonal complement lower tail bound**: for `r ≤ n`, `0 < α ≤ 1`,
and any nonzero `z : EuclideanSpace ℝ (Fin n)`, the probability under `stdGaussianMatrixMeasure n r`
that projecting `z` orthogonally off the column space of `G` has squared norm at most
`(α * (n - r) / n) * ‖z‖ ^ 2` is bounded by `exp (((n - r) / 2) * (log α - α + 1))`. -/
theorem stdGaussianMatrixMeasure_orthCompl_norm_sq_le_le_exp
    {n r : ℕ} (hr : r ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    (MeasureTheory.stdGaussianMatrixMeasure n r).real
        {G : Matrix (Fin n) (Fin r) ℝ |
          ‖(LinearMap.range (Matrix.toEuclideanLin G))ᗮ.starProjection z‖ ^ 2 ≤
            (α * ((n - r : ℕ) : ℝ) / (n : ℝ)) * ‖z‖ ^ 2} ≤
      Real.exp (((n - r : ℕ) : ℝ) / 2 * (Real.log α - α + 1)) := by
  rw [stdGaussianMatrixMeasure_orthCompl_norm_sq_event_eq hr
    (fun t ↦ t ≤ (α * ((n - r : ℕ) : ℝ) / (n : ℝ)) * ‖z‖ ^ 2) measurableSet_Iic]
  exact grassmannianMeasure_norm_sq_le_le_exp (Nat.sub_le n r) hα0 hα1 hz

/-- **Gaussian column-span orthogonal complement upper tail bound**: for `r ≤ n`, `1 ≤ α`,
and any nonzero `z : EuclideanSpace ℝ (Fin n)`, the probability under `stdGaussianMatrixMeasure n r`
that projecting `z` orthogonally off the column space of `G` has squared norm at least
`(α * (n - r) / n) * ‖z‖ ^ 2` is bounded by `exp (((n - r) / 2) * (log α - α + 1))`. -/
theorem stdGaussianMatrixMeasure_orthCompl_norm_sq_ge_le_exp
    {n r : ℕ} (hr : r ≤ n) {α : ℝ} (hα : 1 ≤ α)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    (MeasureTheory.stdGaussianMatrixMeasure n r).real
        {G : Matrix (Fin n) (Fin r) ℝ |
          (α * ((n - r : ℕ) : ℝ) / (n : ℝ)) * ‖z‖ ^ 2 ≤
            ‖(LinearMap.range (Matrix.toEuclideanLin G))ᗮ.starProjection z‖ ^ 2} ≤
      Real.exp (((n - r : ℕ) : ℝ) / 2 * (Real.log α - α + 1)) := by
  rw [stdGaussianMatrixMeasure_orthCompl_norm_sq_event_eq hr
    (fun t ↦ (α * ((n - r : ℕ) : ℝ) / (n : ℝ)) * ‖z‖ ^ 2 ≤ t) measurableSet_Ici]
  exact grassmannianMeasure_norm_sq_ge_le_exp (Nat.sub_le n r) hα hz

section SubspaceTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Transport of a rank-`d₂` orthogonal projection `P` on `EuclideanSpace ℝ (Fin d₁)` into a
subspace `V ≤ E` along a linear isometry equivalence `φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V`. -/
def subspaceProjOfLinearIsometryEquiv {d₁ d₂ : ℕ}
    (V : Submodule ℝ E) (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V)
    (P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂) :
    MeasureTheory.projectionGrassmannian E d₂ :=
  ⟨((LinearMap.range P.1.toLinearMap).map
      (V.subtype.comp φ.toLinearEquiv.toLinearMap)).starProjection, by
    rw [MeasureTheory.starProjection_mem_projectionGrassmannian_iff,
      Submodule.map_comp (φ.toLinearEquiv.toLinearMap) V.subtype _,
      Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq,
      MeasureTheory.finrank_range_of_mem_projectionGrassmannian P.2]⟩

/-- The range of `subspaceProjOfLinearIsometryEquiv V φ P` is the image of `range P` under
`V.subtype ∘ φ`. -/
theorem range_subspaceProjOfLinearIsometryEquiv {d₁ d₂ : ℕ}
    (V : Submodule ℝ E) (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V)
    (P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂) :
    LinearMap.range (subspaceProjOfLinearIsometryEquiv V φ P).1.toLinearMap =
      (LinearMap.range P.1.toLinearMap).map (V.subtype.comp φ.toLinearEquiv.toLinearMap) :=
  Submodule.range_starProjection _

/-- Pointwise action of `subspaceProjOfLinearIsometryEquiv V φ P` on any `z : E`: first project
orthogonally onto `V`, transport to `EuclideanSpace ℝ (Fin d₁)` via `φ.symm`, apply `P`, and embed
back into `E`. -/
@[simp, grind =]
theorem subspaceProjOfLinearIsometryEquiv_apply {d₁ d₂ : ℕ}
    (V : Submodule ℝ E) (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V)
    (P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂) (z : E) :
    (subspaceProjOfLinearIsometryEquiv V φ P).1 z =
      (φ (P.1 (φ.symm (V.orthogonalProjectionOnto z))) : E) := by
  -- Step 1: Identify the target subspace `K ≤ V` and check membership of the RHS.
  let K : Submodule ℝ E :=
    (LinearMap.range P.1.toLinearMap).map (V.subtype.comp φ.toLinearEquiv.toLinearMap)
  change K.starProjection z = (φ (P.1 (φ.symm (V.orthogonalProjectionOnto z))) : E)
  have hmem : (φ (P.1 (φ.symm (V.orthogonalProjectionOnto z))) : E) ∈ K :=
    ⟨P.1 (φ.symm (V.orthogonalProjectionOnto z)), LinearMap.mem_range_self _ _, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
  rintro _ ⟨ξ, ⟨η, rfl⟩, rfl⟩
  change ⟪z - (φ (P.1 (φ.symm (V.orthogonalProjectionOnto z))) : E), (φ (P.1 η) : E)⟫ = 0
  have hK_le_V : K ≤ V := by
    rintro _ ⟨_, _, rfl⟩
    exact Submodule.coe_mem _
  -- Step 2: Check `z - V.starProjection z` and `V.starProjection z - rhs` are orthogonal to `K`.
  have horth_V : ⟪z - V.starProjection z, (φ (P.1 η) : E)⟫ = 0 :=
    inner_eq_zero_symm.mp <|
      (Submodule.mem_orthogonal V _).mp (Submodule.sub_starProjection_mem_orthogonal z) _
        (hK_le_V ⟨P.1 η, LinearMap.mem_range_self _ η, rfl⟩)
  have hP_proj : (LinearMap.range P.1.toLinearMap).starProjection = P.1 :=
    MeasureTheory.starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
  have horth_P :
      ⟪V.starProjection z - (φ (P.1 (φ.symm (V.orthogonalProjectionOnto z))) : E),
        (φ (P.1 η) : E)⟫ = 0 := by
    rw [Submodule.starProjection_apply V z]
    change ⟪V.orthogonalProjectionOnto z - φ (P.1 (φ.symm (V.orthogonalProjectionOnto z))),
      φ (P.1 η)⟫ = 0
    have hsub : V.orthogonalProjectionOnto z - φ (P.1 (φ.symm (V.orthogonalProjectionOnto z))) =
        φ (φ.symm (V.orthogonalProjectionOnto z) -
          P.1 (φ.symm (V.orthogonalProjectionOnto z))) := by
      rw [map_sub, φ.apply_symm_apply]
    rw [hsub, φ.inner_map_map]
    have hsub_mem : φ.symm (V.orthogonalProjectionOnto z) -
        P.1 (φ.symm (V.orthogonalProjectionOnto z)) ∈ (LinearMap.range P.1.toLinearMap)ᗮ := by
      have h := Submodule.sub_starProjection_mem_orthogonal
        (K := LinearMap.range P.1.toLinearMap) (φ.symm (V.orthogonalProjectionOnto z))
      rwa [hP_proj] at h
    exact inner_eq_zero_symm.mp <|
      (Submodule.mem_orthogonal _ _).mp hsub_mem _ (LinearMap.mem_range_self _ η)
  -- Step 3: Combine the two orthogonal components.
  have hsplit : z - (φ (P.1 (φ.symm (V.orthogonalProjectionOnto z))) : E) =
      (z - V.starProjection z) +
        (V.starProjection z - (φ (P.1 (φ.symm (V.orthogonalProjectionOnto z))) : E)) := by abel
  rw [hsplit, inner_add_left, horth_V, horth_P, add_zero]

/-- Norm identity for `subspaceProjOfLinearIsometryEquiv V φ P`. -/
@[grind =]
theorem norm_subspaceProjOfLinearIsometryEquiv_apply {d₁ d₂ : ℕ}
    (V : Submodule ℝ E) (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V)
    (P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂) (z : E) :
    ‖(subspaceProjOfLinearIsometryEquiv V φ P).1 z‖ =
      ‖P.1 (φ.symm (V.orthogonalProjectionOnto z))‖ := by
  rw [subspaceProjOfLinearIsometryEquiv_apply, Submodule.norm_coe, φ.norm_map]

private lemma norm_symm_orthogonalProjectionOnto_eq {d₁ : ℕ}
    (V : Submodule ℝ E) (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V) (z : E) :
    ‖φ.symm (V.orthogonalProjectionOnto z)‖ = ‖V.starProjection z‖ := by
  rw [Submodule.starProjection_apply, Submodule.norm_coe]
  exact φ.symm.norm_map _

private lemma symm_orthogonalProjectionOnto_ne_zero {d₁ : ℕ}
    (V : Submodule ℝ E) (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V) {z : E}
    (hz : V.starProjection z ≠ 0) :
    φ.symm (V.orthogonalProjectionOnto z) ≠ 0 := by
  intro hw0
  apply norm_ne_zero_iff.mpr hz
  rw [← norm_symm_orthogonalProjectionOnto_eq V φ z, hw0, norm_zero]

private lemma grassmannianMeasure_subspace_event_eq {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    (V : Submodule ℝ E) (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V) (z : E)
    (P_pred : ℝ → ℝ → Prop) :
    (MeasureTheory.grassmannianMeasure d₁ d₂ hd).real
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂ |
          P_pred (‖(subspaceProjOfLinearIsometryEquiv V φ P).1 z‖ ^ 2)
            (‖V.starProjection z‖ ^ 2)} =
      (MeasureTheory.grassmannianMeasure d₁ d₂ hd).real
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂ |
          P_pred (‖P.1 (φ.symm (V.orthogonalProjectionOnto z))‖ ^ 2)
            (‖φ.symm (V.orthogonalProjectionOnto z)‖ ^ 2)} := by
  congr 2
  ext P
  simp only [norm_subspaceProjOfLinearIsometryEquiv_apply, norm_symm_orthogonalProjectionOnto_eq]

/-- **Dasgupta–Gupta Lemma 2.2 inside a fixed subspace `V ≤ E` (lower tail)**: for `d₂ ≤ d₁`,
a linear isometry equivalence `φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V`, `0 < α ≤ 1`, and any
`z : E` with `V.starProjection z ≠ 0`, the probability under `grassmannianMeasure d₁ d₂ hd` that
`‖(subspaceProjOfLinearIsometryEquiv V φ P).1 z‖ ^ 2 ≤ (α * d₂ / d₁) * ‖V.starProjection z‖ ^ 2`
is at most `exp ((d₂ / 2) * (log α - α + 1))`. -/
theorem grassmannianMeasure_subspace_norm_sq_le_le_exp {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    (V : Submodule ℝ E) (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {z : E} (hz : V.starProjection z ≠ 0) :
    (MeasureTheory.grassmannianMeasure d₁ d₂ hd).real
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂ |
          ‖(subspaceProjOfLinearIsometryEquiv V φ P).1 z‖ ^ 2 ≤
            (α * (d₂ : ℝ) / (d₁ : ℝ)) * ‖V.starProjection z‖ ^ 2} ≤
      Real.exp ((d₂ : ℝ) / 2 * (Real.log α - α + 1)) := by
  rw [grassmannianMeasure_subspace_event_eq hd V φ z
    (fun a b ↦ a ≤ (α * (d₂ : ℝ) / (d₁ : ℝ)) * b)]
  exact grassmannianMeasure_norm_sq_le_le_exp hd hα0 hα1
    (symm_orthogonalProjectionOnto_ne_zero V φ hz)

/-- **Dasgupta–Gupta Lemma 2.2 inside a fixed subspace `V ≤ E` (upper tail)**: for `d₂ ≤ d₁`,
a linear isometry equivalence `φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V`, `1 ≤ α`, and any
`z : E` with `V.starProjection z ≠ 0`, the probability under `grassmannianMeasure d₁ d₂ hd` that
`(α * d₂ / d₁) * ‖V.starProjection z‖ ^ 2 ≤ ‖(subspaceProjOfLinearIsometryEquiv V φ P).1 z‖ ^ 2`
is at most `exp ((d₂ / 2) * (log α - α + 1))`. -/
theorem grassmannianMeasure_subspace_norm_sq_ge_le_exp {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    (V : Submodule ℝ E) (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] V)
    {α : ℝ} (hα : 1 ≤ α) {z : E} (hz : V.starProjection z ≠ 0) :
    (MeasureTheory.grassmannianMeasure d₁ d₂ hd).real
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d₁)) d₂ |
          (α * (d₂ : ℝ) / (d₁ : ℝ)) * ‖V.starProjection z‖ ^ 2 ≤
            ‖(subspaceProjOfLinearIsometryEquiv V φ P).1 z‖ ^ 2} ≤
      Real.exp ((d₂ : ℝ) / 2 * (Real.log α - α + 1)) := by
  rw [grassmannianMeasure_subspace_event_eq hd V φ z
    (fun a b ↦ (α * (d₂ : ℝ) / (d₁ : ℝ)) * b ≤ a)]
  exact grassmannianMeasure_norm_sq_ge_le_exp hd hα
    (symm_orthogonalProjectionOnto_ne_zero V φ hz)

end SubspaceTransport

end GaussianOrthComplAndSubspace

/-! ### 4. Concrete Non-Trivial Witness (`d₁ = 4, d₂ = 2, α = 1 / 2`) -/

section Examples

/-- Concrete non-trivial witness on `EuclideanSpace ℝ (Fin 4)` (`d₁ = 4, d₂ = 2, α = 1 / 2`):
verifies the Grassmannian lower tail inequality, the Gaussian `4 × 2` column-span orthogonal
complement tail inequality, and strict non-triviality
`exp ((2 / 2) * (log (1 / 2) - 1 / 2 + 1)) < 1`. -/
theorem gaussianSubspaceTail_fin_four_witness :
    let E₄ := EuclideanSpace ℝ (Fin 4)
    let z : E₄ := EuclideanSpace.single 0 1
    let rhs := Real.exp (((2 : ℕ) : ℝ) / 2 * (Real.log (1 / 2) - (1 / 2) + 1))
    rhs < 1 ∧
      (MeasureTheory.grassmannianMeasure 4 2 (by decide)).real
          {P : MeasureTheory.projectionGrassmannian E₄ 2 |
            ‖P.1 z‖ ^ 2 ≤ ((1 / 2 : ℝ) * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * ‖z‖ ^ 2} ≤ rhs ∧
      (MeasureTheory.stdGaussianMatrixMeasure 4 2).real
          {G : Matrix (Fin 4) (Fin 2) ℝ |
            ‖(LinearMap.range (Matrix.toEuclideanLin G))ᗮ.starProjection z‖ ^ 2 ≤
              ((1 / 2 : ℝ) * ((4 - 2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * ‖z‖ ^ 2} ≤ rhs := by
  intro E₄ z rhs
  have hz : z ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : E₄ ↦ x 0) h
    simp [z] at h0
  have hlog : Real.log (1 / 2 : ℝ) < (1 / 2 : ℝ) - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  have hrhs : rhs < 1 := by
    dsimp [rhs]
    rw [Real.exp_lt_one_iff]
    norm_num at hlog ⊢
    linarith
  refine ⟨hrhs,
    grassmannianMeasure_norm_sq_le_le_exp (by decide) (by norm_num) (by norm_num) hz,
    stdGaussianMatrixMeasure_orthCompl_norm_sq_le_le_exp (by decide) (by norm_num) (by norm_num)
      hz⟩

end Examples

end ProbabilityTheory

end
