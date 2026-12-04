/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.LandauDiffusion.Defs
public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev

/-!
# Lower Coercivity Bounds for the Landau–Coulomb Diffusion Matrix

Carleman–Lions–Desvillettes–Villani lower coercivity estimates for the $d$-dimensional
Landau–Coulomb collision kernel `PDE.landauKernel` and diffusion matrix
`PDE.landauMatrix` on `EuclideanSpace ℝ (Fin d)` ($d \ge 3$) in Lean under standard
Lean axioms:

1. **Carleman pointwise negative-logarithm bound**: `PDE.carleman_mul_neg_log_le` bounds
   $r \max(0, -\log r) \le r \|x\|^2 + (2 / e) e^{-\|x\|^2 / 2}$ for all $r \ge 0$ and
   $x \in \mathbb{R}^d$.
2. **Unconditional `lintegral` lower coercivity bound**:
   `PDE.lintegral_landauKernel_coercivity_lower_bound` yields a uniform constant
   $c > 0$ depending only on $d, M_0, E_0, H_0$ such that
   $\mathrm{ofReal}(c \langle x \rangle^{-d} \|\xi\|^2) \le
   \int^- u(y)\,\langle \xi, K_d(x - y)\xi \rangle\,dy$
   whenever $u \ge 0$ has mass at least $M_0 > 0$, second moment at most $E_0 \ge 0$, and
   positive-logarithm entropy at most $H_0 \ge 0$.
3. **Bochner `landauMatrix` coercivity bounds**: `PDE.landauMatrix_coercivity_lower_bound`
   proves $c \langle x \rangle^{-d} \|\xi\|^2 \le \langle \xi, A[u](x)\xi \rangle$ under
   entrywise kernel integrability, and `PDE.landauMatrix_coercivity_lower_bound_of_memLp`
   specializes to $u \in L^p(\mathbb{R}^d)$ with $p > d / 2$.
4. **Non-vacuity and sharpness witnesses**: `PDE.landauMatrix_coercivity_gaussian_witness`
   verifies all hypotheses and coercivity on `TauCeti.PDE.wholeSpaceGaussian 1 1`, while
   `PDE.landauKernel_coercivity_mass_zero_sharpness` shows via $u = 0$ that $M_0 > 0$
   cannot be relaxed to $M_0 = 0$.

## Main declarations

* `PDE.carleman_mul_neg_log_le`
* `PDE.lintegral_landauKernel_coercivity_lower_bound`
* `PDE.landauMatrix_coercivity_lower_bound`
* `PDE.landauMatrix_coercivity_lower_bound_of_memLp`
* `PDE.landauMatrix_coercivity_gaussian_witness`
* `PDE.landauKernel_coercivity_mass_zero_sharpness`
-/

@[expose] public section

noncomputable section

namespace PDE

open MeasureTheory Metric Set TauCeti.PDE
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Elementary Carleman Negative-Logarithm Bound -/

section Carleman

/-- Elementary Carleman negative-logarithm pointwise bound: for every `r ≥ 0` and
`x : EuclideanSpace ℝ (Fin d)`,
`r * max 0 (-Real.log r) ≤ r * ‖x‖ ^ 2 + (2 / Real.exp 1) * Real.exp (-‖x‖ ^ 2 / 2)`. -/
theorem carleman_mul_neg_log_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    r * max 0 (-Real.log r) ≤
      r * ‖x‖ ^ 2 + (2 / Real.exp 1) * Real.exp (-‖x‖ ^ 2 / 2) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_mul, Real.log_zero, neg_zero, max_self]
    positivity
  rcases le_or_gt 1 r with hr1 | hr1
  · have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
    rw [max_eq_left (neg_nonpos.mpr hlog), mul_zero]
    positivity
  · have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr1
    rw [max_eq_right (neg_pos.mpr hlog_neg).le]
    set a : ℝ := -Real.log r - ‖x‖ ^ 2
    have ha : a ≤ Real.exp a / Real.exp 1 := by
      have hexp := Real.add_one_le_exp (a - 1)
      have h1 : Real.exp (a - 1) = Real.exp a / Real.exp 1 := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
      linarith
    have hmul : r * a ≤ Real.exp (-‖x‖ ^ 2) / Real.exp 1 := by
      calc r * a ≤ r * (Real.exp a / Real.exp 1) := mul_le_mul_of_nonneg_left ha hr
        _ = (Real.exp (Real.log r) * Real.exp a) / Real.exp 1 := by
            rw [Real.exp_log hr_pos, mul_div_assoc]
        _ = Real.exp (-‖x‖ ^ 2) / Real.exp 1 := by
            rw [← Real.exp_add]
            congr 2
            simp only [a]
            ring
    have hexp_half : Real.exp (-‖x‖ ^ 2) ≤ Real.exp (-‖x‖ ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      linarith [sq_nonneg ‖x‖]
    have hdiv : Real.exp (-‖x‖ ^ 2) / Real.exp 1 ≤
        (2 / Real.exp 1) * Real.exp (-‖x‖ ^ 2 / 2) := by
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      calc Real.exp (-‖x‖ ^ 2) / Real.exp 1
          ≤ Real.exp (-‖x‖ ^ 2 / 2) / Real.exp 1 := div_le_div_of_nonneg_right hexp_half he.le
        _ = (1 / Real.exp 1) * Real.exp (-‖x‖ ^ 2 / 2) := by ring
        _ ≤ (2 / Real.exp 1) * Real.exp (-‖x‖ ^ 2 / 2) := by
            gcongr
            norm_num
    have hfinal : r * (-Real.log r) = r * ‖x‖ ^ 2 + r * a := by
      simp only [a]
      ring
    linarith

end Carleman

/-! ### 2. Geometric Bad-Direction Measure Bound -/

section Geometry

private lemma linearIsometryEquiv_tangentProjMatrix_toEuclideanLin {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (z ξ : EuclideanSpace ℝ (Fin d)) :
    R ((tangentProjMatrix d z).toEuclideanLin ξ) =
      (tangentProjMatrix d (R z)).toEuclideanLin (R ξ) := by
  simp only [tangentProjMatrix_toEuclideanLin, map_sub, map_smul,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]

private lemma measurable_tangentProjMatrix_toEuclideanLin_norm {d : ℕ}
    (x η : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖) := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖) =
      fun y ↦ ‖η - (inner ℝ (x - y) η / ‖x - y‖ ^ 2) • (x - y)‖ :=
    funext fun y ↦ by rw [tangentProjMatrix_toEuclideanLin]
  rw [hfn]
  fun_prop

private lemma sum_erase_sq_eq_norm_sq_mul_tangentProj {d : ℕ} (i₀ : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∑ i ∈ Finset.univ.erase i₀, (z i) ^ 2 =
      ‖z‖ ^ 2 *
        ‖(tangentProjMatrix d z).toEuclideanLin (EuclideanSpace.single i₀ 1)‖ ^ 2 := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hinner : inner ℝ z e₀ = z i₀ := by
      simp [e₀, EuclideanSpace.inner_single_right]
    have hnorm_sq : ∑ i : Fin d, (z i) ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hproj := norm_sq_tangentProjMatrix_toEuclideanLin d z e₀
    rw [he₀, one_pow, hinner] at hproj
    rw [hproj, mul_sub, mul_one, mul_div_cancel₀ _ hzn, ← hnorm_sq,
      Finset.sum_erase_eq_sub (Finset.mem_univ i₀)]

private lemma volume_badSet_le {d : ℕ} (hd : 1 ≤ d) {R₀ δ : ℝ} (hR₀ : 0 ≤ R₀) (hδ : 0 ≤ δ)
    (x η : EuclideanSpace ℝ (Fin d)) (hη : ‖η‖ = 1) :
    volume {y : EuclideanSpace ℝ (Fin d) |
        ‖y‖ < R₀ ∧ ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ < δ} ≤
      ENNReal.ofReal (2 * R₀ * (2 * δ * (‖x‖ + R₀)) ^ (d - 1)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have he₀_mem : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [e₀]
  have hη_mem : η ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [hη]
  obtain ⟨R, hR⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (⟨η, hη_mem⟩ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ⟨e₀, he₀_mem⟩
  have hRη : R η = e₀ := by
    simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using congrArg Subtype.val hR
  let Φ : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    R.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hΦ : MeasurePreserving Φ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).comp R.measurePreserving
  let a : Fin d → ℝ := fun i ↦ if i = i₀ then -R₀ else (R x) i - δ * (‖x‖ + R₀)
  let b : Fin d → ℝ := fun i ↦ if i = i₀ then R₀ else (R x) i + δ * (‖x‖ + R₀)
  have hsub : {y : EuclideanSpace ℝ (Fin d) |
      ‖y‖ < R₀ ∧ ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ < δ} ⊆
      Φ ⁻¹' Set.Icc a b := by
    intro y hy
    rcases hy with ⟨hyR, hyP⟩
    rw [mem_preimage, mem_Icc]
    have hΦy : ∀ i, Φ y i = (R y) i := fun _ ↦ rfl
    have h0 : |(R y) i₀| ≤ R₀ := by
      have h1 : |(R y) i₀| ≤ ‖R y‖ := PiLp.norm_apply_le (R y) i₀
      rw [R.norm_map] at h1
      exact h1.trans hyR.le
    have hperp : ∀ i, i ≠ i₀ → |(R x) i - (R y) i| ≤ δ * (‖x‖ + R₀) := fun i hi ↦ by
      set z' : EuclideanSpace ℝ (Fin d) := R (x - y)
      have hnorm_z' : ‖z'‖ ≤ ‖x‖ + R₀ := by
        rw [show ‖z'‖ = ‖x - y‖ from R.norm_map (x - y)]
        exact (norm_sub_le x y).trans (by linarith)
      have hproj_z' : ‖(tangentProjMatrix d z').toEuclideanLin e₀‖ < δ := by
        rw [← hRη, ← linearIsometryEquiv_tangentProjMatrix_toEuclideanLin, R.norm_map]
        exact hyP
      have hsq : (z' i) ^ 2 ≤ (‖z'‖ * ‖(tangentProjMatrix d z').toEuclideanLin e₀‖) ^ 2 := by
        rw [mul_pow, ← sum_erase_sq_eq_norm_sq_mul_tangentProj i₀ z']
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z' j))
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have habs : |z' i| ≤ δ * (‖x‖ + R₀) := by
        have h1 : |z' i| ≤ ‖z'‖ * ‖(tangentProjMatrix d z').toEuclideanLin e₀‖ :=
          abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        have h2 : ‖z'‖ * ‖(tangentProjMatrix d z').toEuclideanLin e₀‖ ≤ (‖x‖ + R₀) * δ :=
          mul_le_mul hnorm_z' hproj_z'.le (norm_nonneg _) (by positivity)
        linarith
      simpa only [z', map_sub, PiLp.sub_apply] using habs
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [hΦy]
    · by_cases hi : i = i₀
      · subst hi
        simp only [a, ↓reduceIte]
        linarith [(abs_le.mp h0).1]
      · simp only [a, hi, ↓reduceIte]
        linarith [(abs_le.mp (hperp i hi)).2]
    · by_cases hi : i = i₀
      · subst hi
        simp only [b, ↓reduceIte]
        linarith [(abs_le.mp h0).2]
      · simp only [b, hi, ↓reduceIte]
        linarith [(abs_le.mp (hperp i hi)).1]
  have hvol_box : volume (Set.Icc a b) =
      ENNReal.ofReal (2 * R₀ * (2 * δ * (‖x‖ + R₀)) ^ (d - 1)) := by
    rw [Real.volume_Icc_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : b i₀ - a i₀ = 2 * R₀ := by
      simp only [a, b, ↓reduceIte]
      ring
    have hprod : ∏ i ∈ Finset.univ.erase i₀, ENNReal.ofReal (b i - a i) =
        ENNReal.ofReal ((2 * δ * (‖x‖ + R₀)) ^ (d - 1)) := by
      have hcongr : ∏ i ∈ Finset.univ.erase i₀, ENNReal.ofReal (b i - a i) =
          ∏ _i ∈ Finset.univ.erase i₀, ENNReal.ofReal (2 * δ * (‖x‖ + R₀)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp only [a, b, hne, ↓reduceIte]
        congr 1
        ring
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin, ← ENNReal.ofReal_pow (by positivity)]
    rw [h0, hprod, ← ENNReal.ofReal_mul (by positivity)]
  calc volume {y : EuclideanSpace ℝ (Fin d) |
        ‖y‖ < R₀ ∧ ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ < δ}
      ≤ volume (Φ ⁻¹' Set.Icc a b) := measure_mono hsub
    _ = volume (Set.Icc a b) := hΦ.measure_preimage measurableSet_Icc.nullMeasurableSet
    _ = ENNReal.ofReal (2 * R₀ * (2 * δ * (‖x‖ + R₀)) ^ (d - 1)) := hvol_box

end Geometry

/-! ### 3. Unconditional `lintegral` Carleman–Lions–Desvillettes–Villani Coercivity Bound -/

section LIntegralCoercivity

private lemma integrable_of_pos_le_integral {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℝ} {M₀ : ℝ}
    (hM₀ : 0 < M₀) (hf : M₀ ≤ ∫ y, f y ∂μ) : Integrable f μ := by
  by_contra hnot
  rw [integral_undef hnot] at hf
  linarith

private lemma tail_energy_mass_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₀ E₀ R₀ : ℝ} (hM₀ : 0 < M₀) (hR₀ : 0 < R₀) (hR₀_sq : 4 * E₀ / M₀ ≤ R₀ ^ 2)
    (hu_nn : ∀ y, 0 ≤ u y) (hu_int : Integrable u volume)
    (hu_eng_int : Integrable (fun y ↦ ‖y‖ ^ 2 * u y) volume)
    (hu_eng : (∫ y, ‖y‖ ^ 2 * u y) ≤ E₀) :
    (∫ y in {y : EuclideanSpace ℝ (Fin d) | R₀ ≤ ‖y‖}, u y) ≤ M₀ / 4 := by
  set E_out : Set (EuclideanSpace ℝ (Fin d)) := {y | R₀ ≤ ‖y‖}
  have hE_out_meas : MeasurableSet E_out := measurableSet_le measurable_const measurable_norm
  have hR2 : 0 < R₀ ^ 2 := sq_pos_of_pos hR₀
  have hind : ∫ y, R₀ ^ 2 * E_out.indicator u y ≤ ∫ y, ‖y‖ ^ 2 * u y := by
    refine integral_mono ((hu_int.indicator hE_out_meas).const_mul _) hu_eng_int fun y ↦ ?_
    by_cases hy : y ∈ E_out
    · rw [indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR₀.le hy 2) (hu_nn y)
    · rw [indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (sq_nonneg _) (hu_nn y)
  rw [integral_const_mul, integral_indicator hE_out_meas] at hind
  have hle : ∫ y in E_out, u y ≤ E₀ / R₀ ^ 2 := by
    rw [le_div_iff₀ hR2, mul_comm]
    exact hind.trans hu_eng
  have hE₀_div : E₀ / R₀ ^ 2 ≤ M₀ / 4 := by
    rw [div_le_iff₀ hR2]
    have hmul : 4 * E₀ ≤ R₀ ^ 2 * M₀ := (div_le_iff₀ hM₀).mp hR₀_sq
    linarith
  exact hle.trans hE₀_div

private lemma superlevel_entropy_mass_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₀ H₀ K₀ : ℝ} (hM₀ : 0 < M₀) (hK₀ : 2 ≤ K₀)
    (hK₀_log : 4 * H₀ / M₀ ≤ Real.log K₀)
    (hu_meas : Measurable u) (hu_nn : ∀ y, 0 ≤ u y) (hu_int : Integrable u volume)
    (hu_ent_int : Integrable (fun y ↦ u y * max 0 (Real.log (u y))) volume)
    (hu_ent : (∫ y, u y * max 0 (Real.log (u y))) ≤ H₀) :
    (∫ y in {y : EuclideanSpace ℝ (Fin d) | K₀ ≤ u y}, u y) ≤ M₀ / 4 := by
  set E_hi : Set (EuclideanSpace ℝ (Fin d)) := {y | K₀ ≤ u y}
  have hE_hi_meas : MeasurableSet E_hi := measurableSet_le measurable_const hu_meas
  have hK₀_pos : 0 < K₀ := by linarith
  have hlog_pos : 0 < Real.log K₀ := Real.log_pos (by linarith)
  have hind : ∫ y, Real.log K₀ * E_hi.indicator u y ≤
      ∫ y, u y * max 0 (Real.log (u y)) := by
    refine integral_mono ((hu_int.indicator hE_hi_meas).const_mul _) hu_ent_int fun y ↦ ?_
    by_cases hy : y ∈ E_hi
    · rw [indicator_of_mem hy]
      have hlog_le : Real.log K₀ ≤ max 0 (Real.log (u y)) :=
        (Real.log_le_log hK₀_pos hy).trans (le_max_right _ _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlog_le (hu_nn y)
    · rw [indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (hu_nn y) (le_max_left _ _)
  rw [integral_const_mul, integral_indicator hE_hi_meas] at hind
  have hle : ∫ y in E_hi, u y ≤ H₀ / Real.log K₀ := by
    rw [le_div_iff₀ hlog_pos, mul_comm]
    exact hind.trans hu_ent
  have hH₀_div : H₀ / Real.log K₀ ≤ M₀ / 4 := by
    rw [div_le_iff₀ hlog_pos]
    have hmul : 4 * H₀ ≤ Real.log K₀ * M₀ := (div_le_iff₀ hM₀).mp hK₀_log
    linarith
  exact hle.trans hH₀_div

private lemma goodSet_mass_ge {d : ℕ} (hd : 3 ≤ d) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₀ E₀ H₀ R₀ K₀ r₀ : ℝ} (hM₀ : 0 < M₀) (hR₀ : 1 ≤ R₀) (hR₀_sq : 4 * E₀ / M₀ ≤ R₀ ^ 2)
    (hK₀ : 2 ≤ K₀) (hK₀_log : 4 * H₀ / M₀ ≤ Real.log K₀) (hr₀ : 0 ≤ r₀)
    (hr₀_vol : K₀ * (2 * R₀ * (2 * r₀) ^ (d - 1)) ≤ M₀ / 4)
    (hu_meas : Measurable u) (hu_nn : ∀ y, 0 ≤ u y) (hu_mass : M₀ ≤ ∫ y, u y)
    (hu_eng_int : Integrable (fun y ↦ ‖y‖ ^ 2 * u y) volume)
    (hu_eng : (∫ y, ‖y‖ ^ 2 * u y) ≤ E₀)
    (hu_ent_int : Integrable (fun y ↦ u y * max 0 (Real.log (u y))) volume)
    (hu_ent : (∫ y, u y * max 0 (Real.log (u y))) ≤ H₀)
    (x η : EuclideanSpace ℝ (Fin d)) (hη : ‖η‖ = 1) :
    let δ : ℝ := r₀ / (‖x‖ + R₀)
    let G : Set (EuclideanSpace ℝ (Fin d)) :=
      {y | ‖y‖ < R₀ ∧ u y < K₀} \
        ({y | ‖y‖ < R₀ ∧ ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ < δ} ∪ {x})
    M₀ / 4 ≤ ∫ y in G, u y := by
  intro δ G
  have hu_int : Integrable u volume := integrable_of_pos_le_integral hM₀ hu_mass
  have hR₀_pos : 0 < R₀ := by linarith
  set E_out : Set (EuclideanSpace ℝ (Fin d)) := {y | R₀ ≤ ‖y‖}
  set E_hi : Set (EuclideanSpace ℝ (Fin d)) := {y | K₀ ≤ u y}
  set S : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖y‖ < R₀ ∧ u y < K₀}
  set B_bad : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ‖y‖ < R₀ ∧ ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ < δ}
  have hE_out_meas : MeasurableSet E_out := measurableSet_le measurable_const measurable_norm
  have hE_hi_meas : MeasurableSet E_hi := measurableSet_le measurable_const hu_meas
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt hu_meas measurable_const)
  have hB_bad_meas : MeasurableSet B_bad :=
    (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt (measurable_tangentProjMatrix_toEuclideanLin_norm x η) measurable_const)
  have hG_meas : MeasurableSet G := hS_meas.diff (hB_bad_meas.union (measurableSet_singleton x))
  have h_out : ∫ y in E_out, u y ≤ M₀ / 4 :=
    tail_energy_mass_le hM₀ hR₀_pos hR₀_sq hu_nn hu_int hu_eng_int hu_eng
  have h_hi : ∫ y in E_hi, u y ≤ M₀ / 4 :=
    superlevel_entropy_mass_le hM₀ hK₀ hK₀_log hu_meas hu_nn hu_int hu_ent_int hu_ent
  have hS_mass : M₀ / 2 ≤ ∫ y in S, u y := by
    have hpt : ∀ y, u y ≤
        S.indicator u y + E_out.indicator u y + E_hi.indicator u y := fun y ↦ by
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS]
        have h1 : 0 ≤ E_out.indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
        have h2 : 0 ≤ E_hi.indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
        linarith
      · have hnot : R₀ ≤ ‖y‖ ∨ K₀ ≤ u y := by
          simp only [S, mem_ofPred_eq, not_and_or, not_lt] at hyS
          exact hyS
        have hs0 : 0 ≤ S.indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
        rcases hnot with hy | hy
        · have hy_mem : y ∈ E_out := hy
          rw [indicator_of_mem hy_mem]
          have h2 : 0 ≤ E_hi.indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
          linarith
        · have hy_mem : y ∈ E_hi := hy
          rw [indicator_of_mem hy_mem]
          have h1 : 0 ≤ E_out.indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
          linarith
    have hint_sum : Integrable
        (fun y ↦ S.indicator u y + E_out.indicator u y + E_hi.indicator u y) volume :=
      ((hu_int.indicator hS_meas).add (hu_int.indicator hE_out_meas)).add
        (hu_int.indicator hE_hi_meas)
    have hmono := integral_mono hu_int hint_sum hpt
    have hadd1 := integral_add (hu_int.indicator hS_meas) (hu_int.indicator hE_out_meas)
    have hadd2 := integral_add ((hu_int.indicator hS_meas).add (hu_int.indicator hE_out_meas))
      (hu_int.indicator hE_hi_meas)
    simp only [Pi.add_apply, integral_indicator hS_meas, integral_indicator hE_out_meas,
      integral_indicator hE_hi_meas] at hadd1 hadd2
    linarith
  have hB_mass : ∫ y in S ∩ B_bad, u y ≤ M₀ / 4 := by
    have hδ_nn : 0 ≤ δ := div_nonneg hr₀ (by positivity)
    have hvol_le : volume (S ∩ B_bad) ≤ ENNReal.ofReal (2 * R₀ * (2 * r₀) ^ (d - 1)) := by
      have hsub : S ∩ B_bad ⊆ B_bad := inter_subset_right
      have hbad := volume_badSet_le (by omega : 1 ≤ d) hR₀_pos.le hδ_nn x η hη
      have hmul_eq : δ * (‖x‖ + R₀) = r₀ := by
        have hxR : ‖x‖ + R₀ ≠ 0 := by positivity
        dsimp [δ]
        exact div_mul_cancel₀ r₀ hxR
      rw [mul_assoc 2 δ, hmul_eq] at hbad
      exact (measure_mono hsub).trans hbad
    have hfin : volume (S ∩ B_bad) < ⊤ := hvol_le.trans_lt ENNReal.ofReal_lt_top
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ K₀) (S ∩ B_bad) volume :=
      integrableOn_const (hs := hfin.ne)
    have hmono := setIntegral_mono_on hu_int.integrableOn hconst_int (hS_meas.inter hB_bad_meas)
      fun y hy ↦ hy.1.2.le
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hreal_le : volume.real (S ∩ B_bad) ≤ 2 * R₀ * (2 * r₀) ^ (d - 1) := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc ∫ y in S ∩ B_bad, u y ≤ volume.real (S ∩ B_bad) * K₀ := hmono
      _ ≤ (2 * R₀ * (2 * r₀) ^ (d - 1)) * K₀ :=
          mul_le_mul_of_nonneg_right hreal_le (by linarith)
      _ = K₀ * (2 * R₀ * (2 * r₀) ^ (d - 1)) := mul_comm _ _
      _ ≤ M₀ / 4 := hr₀_vol
  have hS_split : ∫ y in S, u y ≤ (∫ y in G, u y) + ∫ y in S ∩ B_bad, u y := by
    have hpt : ∀ y, S.indicator u y ≤
        G.indicator u y + (S ∩ B_bad).indicator u y + ({x} : Set _).indicator u y := fun y ↦ by
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS]
        by_cases hyB : y ∈ B_bad
        · have h1 : 0 ≤ G.indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
          have h2 : 0 ≤ ({x} : Set _).indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
          rw [indicator_of_mem (s := S ∩ B_bad) ⟨hyS, hyB⟩]
          linarith
        · by_cases hyx : y = x
          · subst hyx
            have h1 : 0 ≤ G.indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
            have h2 : 0 ≤ (S ∩ B_bad).indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
            rw [indicator_of_mem (s := {y}) (mem_singleton y)]
            linarith
          · have hyG : y ∈ G := ⟨hyS, fun h ↦ h.elim hyB (fun h' ↦ hyx (mem_singleton_iff.mp h'))⟩
            have h1 : 0 ≤ (S ∩ B_bad).indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
            have h2 : 0 ≤ ({x} : Set _).indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
            rw [indicator_of_mem (s := G) hyG]
            linarith
      · rw [indicator_of_notMem hyS]
        have h1 : 0 ≤ G.indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
        have h2 : 0 ≤ (S ∩ B_bad).indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
        have h3 : 0 ≤ ({x} : Set _).indicator u y := indicator_nonneg (fun z _ ↦ hu_nn z) y
        linarith
    have hint_sum : Integrable
        (fun y ↦ G.indicator u y + (S ∩ B_bad).indicator u y + ({x} : Set _).indicator u y)
        volume :=
      ((hu_int.indicator hG_meas).add (hu_int.indicator (hS_meas.inter hB_bad_meas))).add
        (hu_int.indicator (measurableSet_singleton x))
    have hmono := integral_mono (hu_int.indicator hS_meas) hint_sum hpt
    have hadd1 := integral_add (hu_int.indicator hG_meas)
      (hu_int.indicator (hS_meas.inter hB_bad_meas))
    have hadd2 := integral_add
      ((hu_int.indicator hG_meas).add (hu_int.indicator (hS_meas.inter hB_bad_meas)))
      (hu_int.indicator (measurableSet_singleton x))
    simp only [Pi.add_apply, integral_indicator hS_meas, integral_indicator hG_meas,
      integral_indicator (hS_meas.inter hB_bad_meas),
      integral_indicator (measurableSet_singleton x)] at hmono hadd1 hadd2
    have hx_zero : (∫ y in ({x} : Set (EuclideanSpace ℝ (Fin d))), u y) = 0 := by
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
      exact setIntegral_measure_zero u (measure_singleton x)
    linarith
  linarith

private lemma lintegral_landauKernel_coercivity_unit {d : ℕ} (hd : 3 ≤ d)
    {M₀ E₀ H₀ R₀ K₀ r₀ : ℝ} (hM₀ : 0 < M₀) (hR₀ : 1 ≤ R₀) (hR₀_sq : 4 * E₀ / M₀ ≤ R₀ ^ 2)
    (hK₀ : 2 ≤ K₀) (hK₀_log : 4 * H₀ / M₀ ≤ Real.log K₀) (hr₀ : 0 < r₀)
    (hr₀_vol : K₀ * (2 * R₀ * (2 * r₀) ^ (d - 1)) ≤ M₀ / 4)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ y, 0 ≤ u y)
    (hu_mass : M₀ ≤ ∫ y, u y) (hu_eng_int : Integrable (fun y ↦ ‖y‖ ^ 2 * u y) volume)
    (hu_eng : (∫ y, ‖y‖ ^ 2 * u y) ≤ E₀)
    (hu_ent_int : Integrable (fun y ↦ u y * max 0 (Real.log (u y))) volume)
    (hu_ent : (∫ y, u y * max 0 (Real.log (u y))) ≤ H₀)
    (x η : EuclideanSpace ℝ (Fin d)) (hη : ‖η‖ = 1) :
    let c : ℝ := landauConst d * r₀ ^ 2 * (2 * R₀) ^ (-(d : ℝ)) * (M₀ / 4)
    ENNReal.ofReal (c * japaneseBracket x ^ (-(d : ℝ))) ≤
      ∫⁻ y, ENNReal.ofReal (u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η)) := by
  intro c
  have hu_int : Integrable u volume := integrable_of_pos_le_integral hM₀ hu_mass
  have hR₀_pos : 0 < R₀ := by linarith
  have hxR_pos : 0 < ‖x‖ + R₀ := by positivity
  set δ : ℝ := r₀ / (‖x‖ + R₀)
  set S : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖y‖ < R₀ ∧ u y < K₀}
  set B_bad : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ‖y‖ < R₀ ∧ ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ < δ}
  set G : Set (EuclideanSpace ℝ (Fin d)) := S \ (B_bad ∪ {x})
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt hu_meas measurable_const)
  have hB_bad_meas : MeasurableSet B_bad :=
    (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt (measurable_tangentProjMatrix_toEuclideanLin_norm x η) measurable_const)
  have hG_meas : MeasurableSet G := hS_meas.diff (hB_bad_meas.union (measurableSet_singleton x))
  have hG_mass : M₀ / 4 ≤ ∫ y in G, u y :=
    goodSet_mass_ge hd hM₀ hR₀ hR₀_sq hK₀ hK₀_log hr₀.le hr₀_vol hu_meas hu_nn hu_mass
      hu_eng_int hu_eng hu_ent_int hu_ent x η hη
  set α : ℝ := landauConst d * r₀ ^ 2 * (2 * R₀) ^ (-(d : ℝ)) * japaneseBracket x ^ (-(d : ℝ))
  have hα_nn : 0 ≤ α := by
    have hc : 0 ≤ landauConst d := landauConst_nonneg (by omega)
    have h1 : 0 ≤ (2 * R₀) ^ (-(d : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ japaneseBracket x ^ (-(d : ℝ)) := Real.rpow_nonneg (japaneseBracket_nonneg x) _
    positivity
  have hpt : ∀ y ∈ G,
      α * u y ≤ u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η) := by
    intro y hyG
    have hyR : ‖y‖ < R₀ := hyG.1.1
    have hy_not_bad : ¬(‖y‖ < R₀ ∧ ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ < δ) :=
      fun h ↦ hyG.2 (Or.inl h)
    have hy_ne_x : y ≠ x := fun h ↦ hyG.2 (Or.inr (mem_singleton_iff.mpr h))
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne_x.symm)
    have hxy_le : ‖x - y‖ ≤ ‖x‖ + R₀ := (norm_sub_le x y).trans (by linarith)
    have hproj_ge : δ ≤ ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ := by
      by_contra hlt
      exact hy_not_bad ⟨hyR, not_le.mp hlt⟩
    have hrpow_le : (‖x‖ + R₀) ^ (2 - (d : ℝ)) ≤ ‖x - y‖ ^ (2 - (d : ℝ)) := by
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      exact Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (by linarith)
    have hproj_sq : δ ^ 2 ≤ inner ℝ η ((tangentProjMatrix d (x - y)).toEuclideanLin η) := by
      rw [inner_tangentProjMatrix_toEuclideanLin, ← norm_sq_tangentProjMatrix_toEuclideanLin]
      exact pow_le_pow_left₀ (div_nonneg hr₀.le hxR_pos.le) hproj_ge 2
    have hbr_le : ‖x‖ + R₀ ≤ (2 * R₀) * japaneseBracket x := by
      have h1 : ‖x‖ ≤ R₀ * japaneseBracket x :=
        (norm_le_japaneseBracket x).trans (le_mul_of_one_le_left (japaneseBracket_nonneg x) hR₀)
      have h2 : R₀ ≤ R₀ * japaneseBracket x :=
        le_mul_of_one_le_right hR₀_pos.le (one_le_japaneseBracket x)
      linarith
    have hbr_rpow : (2 * R₀) ^ (-(d : ℝ)) * japaneseBracket x ^ (-(d : ℝ)) ≤
        (‖x‖ + R₀) ^ (-(d : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) (japaneseBracket_nonneg x)]
      exact Real.rpow_le_rpow_of_nonpos hxR_pos hbr_le (neg_nonpos.mpr (Nat.cast_nonneg d))
    have hker_ge : α ≤ inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η) := by
      rw [inner_landauKernel_toEuclideanLin, ← norm_sq_tangentProjMatrix_toEuclideanLin]
      have hcomb : (‖x‖ + R₀) ^ (2 - (d : ℝ)) * δ ^ 2 = (‖x‖ + R₀) ^ (-(d : ℝ)) * r₀ ^ 2 := by
        dsimp [δ]
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_two (‖x‖ + R₀),
          ← Real.rpow_neg hxR_pos.le, mul_left_comm,
          ← Real.rpow_add hxR_pos, show 2 - (d : ℝ) + -2 = -(d : ℝ) by ring, mul_comm]
      calc α = landauConst d *
              ((2 * R₀) ^ (-(d : ℝ)) * japaneseBracket x ^ (-(d : ℝ)) * r₀ ^ 2) := by
            simp only [α]
            ring
        _ ≤ landauConst d * ((‖x‖ + R₀) ^ (-(d : ℝ)) * r₀ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (landauConst_nonneg (by omega))
            exact mul_le_mul_of_nonneg_right hbr_rpow (sq_nonneg r₀)
        _ = landauConst d * ((‖x‖ + R₀) ^ (2 - (d : ℝ)) * δ ^ 2) := by rw [hcomb]
        _ ≤ landauConst d * (‖x - y‖ ^ (2 - (d : ℝ)) *
              ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (landauConst_nonneg (by omega))
            refine mul_le_mul hrpow_le ?_ (sq_nonneg δ)
              (Real.rpow_nonneg (norm_nonneg _) _)
            rw [norm_sq_tangentProjMatrix_toEuclideanLin,
              ← inner_tangentProjMatrix_toEuclideanLin]
            exact hproj_sq
        _ = landauConst d * ‖x - y‖ ^ (2 - (d : ℝ)) *
              ‖(tangentProjMatrix d (x - y)).toEuclideanLin η‖ ^ 2 := by ring
    calc α * u y ≤ inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η) * u y :=
          mul_le_mul_of_nonneg_right hker_ge (hu_nn y)
      _ = u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η) := mul_comm _ _
  have hc_eq : c * japaneseBracket x ^ (-(d : ℝ)) = α * (M₀ / 4) := by
    simp only [c, α]
    ring
  have hmono_lin : ∫⁻ y in G, ENNReal.ofReal (α * u y) ≤
      ∫⁻ y in G, ENNReal.ofReal (u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hG_meas] with y hy
    exact ENNReal.ofReal_le_ofReal (hpt y hy)
  calc ENNReal.ofReal (c * japaneseBracket x ^ (-(d : ℝ)))
      = ENNReal.ofReal (α * (M₀ / 4)) := by rw [hc_eq]
    _ ≤ ENNReal.ofReal (α * ∫ y in G, u y) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hG_mass hα_nn)
    _ = ENNReal.ofReal (∫ y in G, α * u y) := by rw [integral_const_mul]
    _ = ∫⁻ y in G, ENNReal.ofReal (α * u y) :=
        ofReal_integral_eq_lintegral_ofReal (hu_int.integrableOn.const_mul α)
          (ae_of_all _ fun y ↦ mul_nonneg hα_nn (hu_nn y))
    _ ≤ ∫⁻ y in G, ENNReal.ofReal (u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η)) :=
        hmono_lin
    _ ≤ ∫⁻ y, ENNReal.ofReal (u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η)) :=
        setLIntegral_le_lintegral _ _

/-- **Unconditional `lintegral` Carleman–Lions–Desvillettes–Villani lower coercivity bound**:
for `d ≥ 3`, `M₀ > 0`, `E₀ ≥ 0`, and `H₀ ≥ 0`, there exists `c > 0` depending only on
`d, M₀, E₀, H₀` such that every measurable nonnegative `u` with mass at least `M₀`, second
moment at most `E₀`, and `L log_+ L` entropy at most `H₀` satisfies
`ENNReal.ofReal (c * japaneseBracket x ^ (-(d : ℝ)) * ‖ξ‖ ^ 2) ≤
  ∫⁻ y, ENNReal.ofReal (u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ))`
for all `x, ξ : EuclideanSpace ℝ (Fin d)`. -/
theorem lintegral_landauKernel_coercivity_lower_bound {d : ℕ} (hd : 3 ≤ d)
    {M₀ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀) (hH₀ : 0 ≤ H₀) :
    ∃ c > 0, ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable u → (∀ y, 0 ≤ u y) →
      M₀ ≤ ∫ y, u y →
      Integrable (fun y ↦ ‖y‖ ^ 2 * u y) volume →
      (∫ y, ‖y‖ ^ 2 * u y) ≤ E₀ →
      Integrable (fun y ↦ u y * max 0 (Real.log (u y))) volume →
      (∫ y, u y * max 0 (Real.log (u y))) ≤ H₀ →
      ∀ x ξ : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (c * japaneseBracket x ^ (-(d : ℝ)) * ‖ξ‖ ^ 2) ≤
          ∫⁻ y, ENNReal.ofReal (u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ)) := by
  let R₀ : ℝ := max 1 (Real.sqrt (4 * E₀ / M₀))
  let K₀ : ℝ := 2 * Real.exp (4 * H₀ / M₀)
  let r₀ : ℝ := min (1 / 2) (M₀ / (16 * K₀ * R₀))
  let c : ℝ := landauConst d * r₀ ^ 2 * (2 * R₀) ^ (-(d : ℝ)) * (M₀ / 4)
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  have hR₀_sq : 4 * E₀ / M₀ ≤ R₀ ^ 2 := by
    have h1 : Real.sqrt (4 * E₀ / M₀) ≤ R₀ := le_max_right _ _
    have h2 : (Real.sqrt (4 * E₀ / M₀)) ^ 2 ≤ R₀ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hexp_ge_one : 1 ≤ Real.exp (4 * H₀ / M₀) :=
    Real.one_le_exp (div_nonneg (mul_nonneg (by norm_num) hH₀) hM₀.le)
  have hK₀ : 2 ≤ K₀ := by
    dsimp [K₀]
    linarith
  have hK₀_pos : 0 < K₀ := by linarith
  have hK₀_log : 4 * H₀ / M₀ ≤ Real.log K₀ := by
    have h1 : Real.exp (4 * H₀ / M₀) ≤ K₀ := by
      dsimp [K₀]
      linarith [Real.exp_pos (4 * H₀ / M₀)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hr₀_pos : 0 < r₀ := by
    have h1 : 0 < M₀ / (16 * K₀ * R₀) := by positivity
    exact lt_min (by norm_num) h1
  have hr₀_vol : K₀ * (2 * R₀ * (2 * r₀) ^ (d - 1)) ≤ M₀ / 4 := by
    have h2r₀_le_one : 2 * r₀ ≤ 1 := by
      have h := min_le_left (1 / 2 : ℝ) (M₀ / (16 * K₀ * R₀))
      linarith
    have hpow : (2 * r₀) ^ (d - 1) ≤ (2 * r₀) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) h2r₀_le_one (by omega)
    rw [pow_one] at hpow
    have hr₀_le : r₀ ≤ M₀ / (16 * K₀ * R₀) := min_le_right _ _
    calc K₀ * (2 * R₀ * (2 * r₀) ^ (d - 1))
        ≤ K₀ * (2 * R₀ * (2 * r₀)) := by
          gcongr
      _ = (4 * K₀ * R₀) * r₀ := by ring
      _ ≤ (4 * K₀ * R₀) * (M₀ / (16 * K₀ * R₀)) := by
          gcongr
      _ = M₀ / 4 := by
          have hKR : K₀ * R₀ ≠ 0 := by positivity
          field_simp [hKR]
          ring
  have hc_pos : 0 < c := by
    have hlandau : 0 < landauConst d := landauConst_pos (by omega)
    positivity
  refine ⟨c, hc_pos, fun u hu_meas hu_nn hu_mass hu_eng_int hu_eng hu_ent_int hu_ent x ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let η : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
    have hη : ‖η‖ = 1 := by
      simp [η, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hξ_eq : ξ = ‖ξ‖ • η := by
      simp [η, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    have hscale : ∀ y : EuclideanSpace ℝ (Fin d),
        u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ) =
          ‖ξ‖ ^ 2 * (u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η)) := fun y ↦ by
      conv_lhs => rw [hξ_eq]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    have hunit := lintegral_landauKernel_coercivity_unit hd hM₀ hR₀ hR₀_sq hK₀ hK₀_log hr₀_pos
      hr₀_vol hu_meas hu_nn hu_mass hu_eng_int hu_eng hu_ent_int hu_ent x η hη
    have hmul : ∫⁻ y, ENNReal.ofReal (u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ)) =
        ENNReal.ofReal (‖ξ‖ ^ 2) *
          ∫⁻ y, ENNReal.ofReal (u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η)) := by
      simp_rw [hscale]
      have hcongr : (fun y ↦ ENNReal.ofReal
            (‖ξ‖ ^ 2 * (u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η)))) =
          fun y ↦ ENNReal.ofReal (‖ξ‖ ^ 2) *
            ENNReal.ofReal (u y * inner ℝ η ((landauKernel d (x - y)).toEuclideanLin η)) := by
        ext y
        exact ENNReal.ofReal_mul (sq_nonneg _)
      rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hmul, mul_comm (c * japaneseBracket x ^ (-(d : ℝ))) (‖ξ‖ ^ 2),
      ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hunit zero_le

end LIntegralCoercivity

/-! ### 4. Bochner `landauMatrix` Lower Coercivity Bounds -/

section MatrixCoercivity

private lemma integrable_mul_inner_landauKernel {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hint : ∀ i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j) volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ)) volume := by
  have hinner : (fun y ↦ u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ)) =
      fun y ↦ ∑ i : Fin d, ∑ j : Fin d, (u y * landauKernel d (x - y) i j) * (ξ j * ξ i) := by
    ext y
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hinner]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).mul_const _

/-- **Carleman–Lions–Desvillettes–Villani lower coercivity bound** for the Landau–Coulomb
diffusion matrix `landauMatrix`: for `d ≥ 3`, `M₀ > 0`, `E₀ ≥ 0`, and `H₀ ≥ 0`, there exists
`c > 0` depending only on `d, M₀, E₀, H₀` such that every measurable nonnegative `u` with mass at
least `M₀`, second moment at most `E₀`, and `L log_+ L` entropy at most `H₀` satisfies
`c * japaneseBracket x ^ (-(d : ℝ)) * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ)`
at every `x, ξ` where all entries `y ↦ u y * landauKernel d (x - y) i j` are integrable. -/
theorem landauMatrix_coercivity_lower_bound {d : ℕ} (hd : 3 ≤ d)
    {M₀ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀) (hH₀ : 0 ≤ H₀) :
    ∃ c > 0, ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable u → (∀ y, 0 ≤ u y) →
      M₀ ≤ ∫ y, u y →
      Integrable (fun y ↦ ‖y‖ ^ 2 * u y) volume →
      (∫ y, ‖y‖ ^ 2 * u y) ≤ E₀ →
      Integrable (fun y ↦ u y * max 0 (Real.log (u y))) volume →
      (∫ y, u y * max 0 (Real.log (u y))) ≤ H₀ →
      ∀ x ξ : EuclideanSpace ℝ (Fin d),
        (∀ i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j) volume) →
        c * japaneseBracket x ^ (-(d : ℝ)) * ‖ξ‖ ^ 2 ≤
          inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) := by
  obtain ⟨c, hc_pos, hlint⟩ := lintegral_landauKernel_coercivity_lower_bound hd hM₀ hE₀ hH₀
  refine ⟨c, hc_pos, fun u hu_meas hu_nn hu_mass hu_eng_int hu_eng hu_ent_int hu_ent x ξ hint ↦ ?_⟩
  have h1 := hlint u hu_meas hu_nn hu_mass hu_eng_int hu_eng hu_ent_int hu_ent x ξ
  have hg_int := integrable_mul_inner_landauKernel hint ξ
  have hg_nn : ∀ y, 0 ≤ u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ) := fun y ↦
    mul_nonneg (hu_nn y) (inner_landauKernel_nonneg (by omega) _ _)
  have hboch : ENNReal.ofReal (inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ)) =
      ∫⁻ y, ENNReal.ofReal (u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ)) := by
    rw [inner_landauMatrix_toEuclideanLin hint ξ,
      ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  have hmat_nn : 0 ≤ inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) :=
    inner_landauMatrix_toEuclideanLin_nonneg (by omega) hu_nn hint ξ
  exact (ENNReal.ofReal_le_ofReal_iff hmat_nn).mp (h1.trans_eq hboch.symm)

/-- **`L^p` (`p > d / 2`) corollary of the Carleman–Lions–Desvillettes–Villani coercivity bound**:
assuming `MemLp u (ENNReal.ofReal p) volume` with `(d : ℝ) / 2 < p`, entrywise kernel
integrability holds automatically at every `x`, yielding the uniform lower bound
`c * japaneseBracket x ^ (-(d : ℝ)) * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ)`
with `c > 0` depending only on `d, M₀, E₀, H₀`. -/
theorem landauMatrix_coercivity_lower_bound_of_memLp {d : ℕ} (hd : 3 ≤ d)
    {M₀ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀) (hH₀ : 0 ≤ H₀) :
    ∃ c > 0, ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) {p : ℝ}, (d : ℝ) / 2 < p →
      Measurable u → (∀ y, 0 ≤ u y) →
      MemLp u (ENNReal.ofReal p) volume →
      M₀ ≤ ∫ y, u y →
      Integrable (fun y ↦ ‖y‖ ^ 2 * u y) volume →
      (∫ y, ‖y‖ ^ 2 * u y) ≤ E₀ →
      Integrable (fun y ↦ u y * max 0 (Real.log (u y))) volume →
      (∫ y, u y * max 0 (Real.log (u y))) ≤ H₀ →
      ∀ x ξ : EuclideanSpace ℝ (Fin d),
        c * japaneseBracket x ^ (-(d : ℝ)) * ‖ξ‖ ^ 2 ≤
          inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) := by
  obtain ⟨c, hc_pos, hmat⟩ := landauMatrix_coercivity_lower_bound hd hM₀ hE₀ hH₀
  refine ⟨c, hc_pos, fun u p hp hu_meas hu_nn hup hu_mass hu_eng_int hu_eng hu_ent_int hu_ent x ξ ↦
    ?_⟩
  have hu_int : Integrable u volume := integrable_of_pos_le_integral hM₀ hu_mass
  have hint : ∀ i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j) volume := fun i j ↦
    integrable_mul_landauKernel_of_memLp hd hp hu_int hup x i j
  exact hmat u hu_meas hu_nn hu_mass hu_eng_int hu_eng hu_ent_int hu_ent x ξ hint

end MatrixCoercivity

/-! ### 5. Positive Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive non-vacuity witness**: for `d ≥ 3`, the standard unit Gaussian
`u = wholeSpaceGaussian 1 1` satisfies every hypothesis of
`landauMatrix_coercivity_lower_bound_of_memLp` (with `M₀ = π ^ (d / 2)`, `E₀ = ∫ ‖y‖² u`,
`H₀ = 0`, and `p = d > d / 2`), and therefore satisfies uniform lower coercivity. -/
theorem landauMatrix_coercivity_gaussian_witness {d : ℕ} (hd : 3 ≤ d) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := wholeSpaceGaussian 1 1
    let M₀ : ℝ := Real.pi ^ ((d : ℝ) / 2)
    let E₀ : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * u y
    let H₀ : ℝ := 0
    0 < M₀ ∧ 0 ≤ E₀ ∧ 0 ≤ H₀ ∧ (d : ℝ) / 2 < (d : ℝ) ∧
      Measurable u ∧ (∀ y, 0 ≤ u y) ∧ MemLp u (ENNReal.ofReal (d : ℝ)) volume ∧
      M₀ ≤ ∫ y, u y ∧
      Integrable (fun y ↦ ‖y‖ ^ 2 * u y) volume ∧ (∫ y, ‖y‖ ^ 2 * u y) ≤ E₀ ∧
      Integrable (fun y ↦ u y * max 0 (Real.log (u y))) volume ∧
      (∫ y, u y * max 0 (Real.log (u y))) ≤ H₀ ∧
      ∃ c > 0, ∀ x ξ : EuclideanSpace ℝ (Fin d),
        c * japaneseBracket x ^ (-(d : ℝ)) * ‖ξ‖ ^ 2 ≤
          inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) := by
  intro u M₀ E₀ H₀
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hM₀ : 0 < M₀ := Real.rpow_pos_of_pos Real.pi_pos _
  have hu_meas : Measurable u := (contDiff_wholeSpaceGaussian 1 1).continuous.measurable
  have hu_nn : ∀ y, 0 ≤ u y := fun y ↦ wholeSpaceGaussian_nonneg zero_le_one 1 y
  have hu_mass : M₀ ≤ ∫ y, u y := by
    rw [show (∫ y, u y) = 1 * (Real.pi / 1) ^ ((d : ℝ) / 2) from
      integral_wholeSpaceGaussian 1 zero_lt_one]
    simp [M₀]
  have hu_eng_int : Integrable (fun y ↦ ‖y‖ ^ 2 * u y) volume := by
    have hjb : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket y ^ (2 : ℝ) * u y)
        volume := memWeightedL1_wholeSpaceGaussian 2 1 zero_lt_one
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * u y) :=
      (continuous_norm.pow 2).mul (contDiff_wholeSpaceGaussian 1 1).continuous
    refine hjb.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hu_nn y)), japaneseBracket_rpow_two]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hu_nn y)
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hu_nn y)
  have hu_ent_zero : ∀ y, u y * max 0 (Real.log (u y)) = 0 := fun y ↦ by
    have hu_le : Real.log (u y) ≤ 0 := by
      simp only [u, wholeSpaceGaussian_apply, one_mul, neg_mul, Real.log_exp]
      linarith [sq_nonneg ‖y‖]
    simp [max_eq_left hu_le]
  have hu_ent_int : Integrable (fun y ↦ u y * max 0 (Real.log (u y))) volume := by
    simp_rw [hu_ent_zero]
    exact integrable_zero _ _ _
  have hu_ent : (∫ y, u y * max 0 (Real.log (u y))) ≤ H₀ := by
    simp_rw [hu_ent_zero]
    simp [H₀]
  have hup : MemLp u (ENNReal.ofReal (d : ℝ)) volume := by
    have hp0 : ENNReal.ofReal (d : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hd_pos).ne'
    have hp_top : ENNReal.ofReal (d : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← integrable_norm_rpow_iff hu_meas.aestronglyMeasurable hp0 hp_top,
      ENNReal.toReal_ofReal hd_pos.le]
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖u y‖ ^ (d : ℝ)) =
        wholeSpaceGaussian 1 (d : ℝ) := by
      ext y
      simp only [u, wholeSpaceGaussian_apply, one_mul, neg_mul,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_mul]
      congr 1
      ring
    rw [heq]
    exact (memWeightedL1_wholeSpaceGaussian 0 1 hd_pos).integrable le_rfl
  obtain ⟨c, hc_pos, hmat⟩ :=
    landauMatrix_coercivity_lower_bound_of_memLp hd hM₀ hE₀ le_rfl
  refine ⟨hM₀, hE₀, le_rfl, by linarith, hu_meas, hu_nn, hup, hu_mass,
    hu_eng_int, le_rfl, hu_ent_int, hu_ent, c, hc_pos,
    hmat u (by linarith) hu_meas hu_nn hup hu_mass hu_eng_int le_rfl hu_ent_int hu_ent⟩

/-- **Sharpness of `0 < M₀`**: when `M₀ = 0`, the zero density `u = 0` satisfies all measurability,
nonnegativity, mass (`0 ≤ ∫ u`), second-moment (`≤ E₀`), positive-entropy (`≤ H₀`), and
entrywise integrability assumptions, yet violates the lower coercivity bound for every `c > 0` in
both the Bochner `landauMatrix` and `lintegral` formulations. -/
theorem landauKernel_coercivity_mass_zero_sharpness {d : ℕ} (hd : 3 ≤ d)
    {E₀ H₀ : ℝ} (hE₀ : 0 ≤ E₀) (hH₀ : 0 ≤ H₀) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
    Measurable u ∧ (∀ y, 0 ≤ u y) ∧
      0 ≤ ∫ y, u y ∧
      Integrable (fun y ↦ ‖y‖ ^ 2 * u y) volume ∧ (∫ y, ‖y‖ ^ 2 * u y) ≤ E₀ ∧
      Integrable (fun y ↦ u y * max 0 (Real.log (u y))) volume ∧
      (∫ y, u y * max 0 (Real.log (u y))) ≤ H₀ ∧
      (∀ x i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j) volume) ∧
      ∀ c > 0, ∃ x ξ : EuclideanSpace ℝ (Fin d),
        inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) <
            c * japaneseBracket x ^ (-(d : ℝ)) * ‖ξ‖ ^ 2 ∧
          ∫⁻ y, ENNReal.ofReal (u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ)) <
            ENNReal.ofReal (c * japaneseBracket x ^ (-(d : ℝ)) * ‖ξ‖ ^ 2) := by
  intro u
  refine ⟨measurable_const, fun _ ↦ le_rfl, by simp [u], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u]
  · simp [u, hE₀]
  · simp [u]
  · simp [u, hH₀]
  · intro x i j
    simp [u]
  · intro c hc
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    refine ⟨0, e₀, ?_, ?_⟩
    · have hj : japaneseBracket (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
        simp [japaneseBracket_apply]
      have he : ‖e₀‖ = 1 := by simp [e₀]
      have hmat : inner ℝ e₀ ((landauMatrix d u 0).toEuclideanLin e₀) = 0 := by
        simp [u, landauMatrix_zero]
      rw [hmat, hj, he, Real.one_rpow, mul_one, one_pow, mul_one]
      exact hc
    · have hj : japaneseBracket (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
        simp [japaneseBracket_apply]
      have he : ‖e₀‖ = 1 := by simp [e₀]
      simp only [u, zero_mul, ENNReal.ofReal_zero, lintegral_zero, hj, he, Real.one_rpow,
        mul_one, one_pow]
      exact ENNReal.ofReal_pos.mpr hc

end Witnesses

end PDE
