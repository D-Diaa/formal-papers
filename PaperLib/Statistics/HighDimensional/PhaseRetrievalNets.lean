module

public import PaperLib.Optimization.FirstOrder.PhaseRetrievalConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Complex-Gaussian Covering-Net and Sub-Exponential Concentration Bounds

Reusable, paper-independent complex-Gaussian covering-net and sub-exponential concentration tools
on complex Euclidean spaces, building on
`PaperLib.Optimization.FirstOrder.PhaseRetrievalConcentration`:

1. **Volumetric `ε`-nets (`exists_eps_net_complex_submodule`)**: arbitrary-radius covering nets in
   real submodules of `EuclideanSpace ℂ (Fin n)` with cardinality at most `(1 + 2 R / ε)^(2 n)`.
2. **Sub-exponential empirical average concentration (`subexp_avg_chernoff_pi`)**: two-sided
   Chernoff exponential tail bounds for i.i.d. averages of functionals dominated by
   `B * (1 + ‖⟪u₀, z⟫_ℂ‖²)`.
3. **Isotropic sample covariance and norm tails (`sample_covariance_concentration`,
   `max_norm_sq_properComplexGaussian_le`, `fourth_moment_avg_concentration`)**: high-probability
   quadratic-form concentration with full complex span at `m ≥ C n`, exponential-moment maximum
   squared-norm tail, and fourth-moment empirical average control at `m ≥ C n log n`.
4. **Piecewise-linear cutoff and ball-support Lipschitz extension (`phaseCutoff`,
   `lipschitz_of_zero_outside_closedBall`)**: smooth-free cutoff utilities and Lipschitz extension
   for functions vanishing outside a closed disk.
5. **Uniform Lipschitz sub-exponential and spectral quadratic-form concentration
   (`uniform_lipschitz_subexp_concentration`, `spectralInitMatrix_opNorm_concentration_prob_m`)**:
   uniform `ε`-net concentration for Lipschitz-in-parameter sub-exponential empirical processes
   and `3 / m²`-failure spectral quadratic-form bounds at `m ≥ C n log n`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.phaseCutoff`: piecewise-linear phase cutoff on `[0, ∞)`.

## Main results

* `PaperLib.Optimization.exists_eps_net_complex_submodule`.
* `PaperLib.Optimization.subexp_avg_chernoff_pi`.
* `PaperLib.Optimization.sample_covariance_concentration`.
* `PaperLib.Optimization.max_norm_sq_properComplexGaussian_le`.
* `PaperLib.Optimization.phaseCutoff_def`, `PaperLib.Optimization.phaseCutoff_nonneg`,
  `PaperLib.Optimization.phaseCutoff_le_one`, `PaperLib.Optimization.phaseCutoff_eq_one_of_le`,
  `PaperLib.Optimization.phaseCutoff_eq_zero_of_ge`, `PaperLib.Optimization.abs_phaseCutoff_sub_le`,
  `PaperLib.Optimization.lipschitz_of_zero_outside_closedBall`.
* `PaperLib.Optimization.fourth_moment_avg_concentration`.
* `PaperLib.Optimization.uniform_lipschitz_subexp_concentration`.
* `PaperLib.Optimization.spectralInitMatrix_opNorm_concentration_prob_m`.

## References

* Emmanuel J. Candès, Xiaodong Li, and Mahdi Soltanolkotabi, *Phase retrieval via Wirtinger flow:
  theory and algorithms*, IEEE Trans. Inform. Theory 61 (2015), no. 4, 1985–2007.
* Ju Sun, Qing Qu, and John Wright, *A geometric analysis of phase retrieval*, Found. Comput.
  Math. 18 (2018), no. 5, 1131–1198.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Optimization ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

namespace PaperLib.Optimization

private lemma real_smul_euclidean {ι : Type*} (r : ℝ) (x : EuclideanSpace ℂ ι) :
    r • x = (r : ℂ) • x := by ext i; simp [Complex.real_smul]

private lemma finrank_real_complexEuclidean (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  have h2 : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), h2, finrank_euclideanSpace_fin]

private lemma measureReal_univ_sub_le_of_union {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {A B : Set α} {p : ℝ} (hcov : ∀ x, x ∈ A ∨ x ∈ B)
    (hB : P.real B ≤ p) : 1 - p ≤ P.real A := by
  have h1 : (1 : ℝ) ≤ P.real A + P.real B := (probReal_univ (μ := P)).symm.trans_le
    ((measureReal_mono (μ := P) fun x _ ↦ hcov x).trans (measureReal_union_le A B))
  linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 :=
  Real.exp_one_lt_d9.trans_le (by norm_num)

private lemma half_lt_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log n := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt zero_lt_two]
    have : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [exp_one_lt_three, Real.exp_pos (1 / 2)]
  exact hlog2.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hn))

private lemma five_lt_log_of_243_le {m : ℕ} (hm : (243 : ℝ) ≤ m) : (5 : ℝ) < Real.log m := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have hexp5 : Real.exp 5 = (Real.exp 1) ^ 5 := by simp [← Real.exp_nat_mul]
  have h3 := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
  have h243 : (3 : ℝ) ^ 5 = 243 := by norm_num
  linarith

private lemma exp_le_one_add_add_sq_mul_exp_max (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp (max u 0) := by
  rcases le_or_gt |u| 1 with hu1 | hu1
  · have hb := Complex.norm_exp_sub_one_sub_id_le (show ‖(u : ℂ)‖ ≤ 1 by simpa using hu1)
    have hc : Complex.exp (u : ℂ) - 1 - (u : ℂ) = ((Real.exp u - 1 - u : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs] at hb
    rw [show ‖(u : ℂ)‖ ^ 2 = u ^ 2 by simp [sq_abs]] at hb
    have hmul : u ^ 2 ≤ u ^ 2 * Real.exp (max u 0) :=
      le_mul_of_one_le_right (sq_nonneg u) (Real.one_le_exp (le_max_right u 0))
    linarith [(abs_le.mp hb).2]
  · rcases lt_abs.mp hu1 with h | h
    · rw [max_eq_left (by linarith)]
      nlinarith [Real.exp_pos u, mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ u ^ 2)
        (Real.exp_pos u).le]
    · rw [max_eq_right (by linarith), Real.exp_zero, mul_one]
      nlinarith [Real.exp_le_one_iff.mpr (by linarith : u ≤ 0)]

private lemma mgf_of_sub_exp_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {W E : α → ℝ} {τ V₀ s : ℝ} (hτ : 1 ≤ τ)
    (hW_int : Integrable W μ) (hW_zero : ∫ a, W a ∂μ = 0)
    (hE_nn : ∀ a, 0 ≤ E a) (hW_bd : ∀ a, |W a| ≤ τ * (1 + E a))
    (hdom_exp : Integrable (fun a ↦ Real.exp (E a / 4)) μ)
    (hV_int : Integrable (fun a ↦ (W a) ^ 2 * Real.exp (E a / 8)) μ)
    (hV_le : ∫ a, (W a) ^ 2 * Real.exp (E a / 8) ∂μ ≤ V₀) (hs : |s| ≤ 1 / (8 * τ)) :
    Integrable (fun a ↦ Real.exp (s * W a)) μ ∧
      ∫ a, Real.exp (s * W a) ∂μ ≤ Real.exp (3 * V₀ * s ^ 2) := by
  have hmax (a : α) : max (s * W a) 0 ≤ 1 / 8 + E a / 8 := by
    refine max_le ?_ (by linarith [hE_nn a])
    have hs_tau : |s| * τ ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ τ)).trans_eq (by field_simp)
    calc s * W a ≤ |s| * |W a| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |s| * (τ * (1 + E a)) := mul_le_mul_of_nonneg_left (hW_bd a) (abs_nonneg s)
      _ = (|s| * τ) * (1 + E a) := by ring
      _ ≤ (1 / 8) * (1 + E a) := mul_le_mul_of_nonneg_right hs_tau (by linarith [hE_nn a])
      _ = 1 / 8 + E a / 8 := by ring
  have hint : Integrable (fun a ↦ Real.exp (s * W a)) μ :=
    (hdom_exp.const_mul (Real.exp (1 / 8))).mono'
      (hW_int.aestronglyMeasurable.const_mul s).aemeasurable.exp.aestronglyMeasurable
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        exact Real.exp_le_exp.mpr ((le_max_left _ 0).trans
          ((hmax a).trans (by linarith [hE_nn a]))))
  refine ⟨hint, ?_⟩
  have he8 : Real.exp (1 / 8 : ℝ) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans exp_one_lt_three.le
  have hpt (a : α) : Real.exp (s * W a) ≤
      1 + (s * W a + (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8))) := by
    have h2 : Real.exp (max (s * W a) 0) ≤ 3 * Real.exp (E a / 8) :=
      (Real.exp_le_exp.mpr (hmax a)).trans
        ((Real.exp_add _ _).trans_le (mul_le_mul_of_nonneg_right he8 (Real.exp_pos _).le))
    have h3 := (mul_le_mul_of_nonneg_left h2 (sq_nonneg (s * W a))).trans_eq
      (by ring : (s * W a) ^ 2 * (3 * Real.exp (E a / 8)) =
        (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8)))
    linarith [exp_le_one_add_add_sq_mul_exp_max (s * W a), h3]
  have h1_int : Integrable (fun _ : α ↦ (1 : ℝ)) μ := integrable_const 1
  have hsW_int : Integrable (fun a ↦ s * W a) μ := hW_int.const_mul s
  have h3V_int : Integrable (fun a ↦ (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8))) μ :=
    hV_int.const_mul (3 * s ^ 2)
  calc ∫ a, Real.exp (s * W a) ∂μ
      ≤ ∫ a, (1 + (s * W a + (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8)))) ∂μ :=
        integral_mono hint (h1_int.add (hsW_int.add h3V_int)) hpt
    _ = 1 + (3 * s ^ 2) * ∫ a, (W a) ^ 2 * Real.exp (E a / 8) ∂μ := by
        rw [integral_add (f := fun _ ↦ (1 : ℝ))
            (g := fun a ↦ s * W a + (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8)))
            h1_int (hsW_int.add h3V_int),
          integral_add (f := fun a ↦ s * W a)
            (g := fun a ↦ (3 * s ^ 2) * ((W a) ^ 2 * Real.exp (E a / 8)))
            hsW_int h3V_int,
          integral_const, smul_eq_mul, probReal_univ, mul_one,
          integral_const_mul, hW_zero, mul_zero, zero_add, integral_const_mul]
    _ ≤ 1 + 3 * V₀ * s ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hV_le (by positivity : 0 ≤ 3 * s ^ 2)]
    _ ≤ Real.exp (3 * V₀ * s ^ 2) := by linarith [Real.add_one_le_exp (3 * V₀ * s ^ 2)]

private lemma exists_unit_norm_inner_sq {n : ℕ} {y : EuclideanSpace ℂ (Fin n)} (hy0 : y ≠ 0) :
    ∃ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 ∧
      ∀ z : Fin n → ℂ, ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 = ‖y‖ ^ 2 * ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine ⟨(‖y‖⁻¹ : ℝ) • y, by
    simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne'],
    fun z ↦ ?_⟩
  conv_lhs => rw [show y = ‖y‖ • ((‖y‖⁻¹ : ℝ) • y) by simp [smul_smul, mul_inv_cancel₀ hyn.ne'],
    real_smul_euclidean, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hyn.le, mul_pow]

private lemma integrable_and_integral_norm_inner_sq {n : ℕ} (y : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun z : Fin n → ℂ ↦ ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2)
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
    ∫ z : Fin n → ℂ, ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 = ‖y‖ ^ 2 := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  · obtain ⟨u, hu, hpt⟩ := exists_unit_norm_inner_sq hy0
    have h1 := norm_inner_even_pow_gaussian hu 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
    simp_rw [hpt]
    exact ⟨h1.1.const_mul _, by rw [integral_const_mul, h1.2, mul_one]⟩

private lemma re_star_mul_self_eq_norm_sq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul']; simp [sq]

private lemma re_star_mul_symm (z w : ℂ) : (star z * w).re = (star w * z).re := by
  simp [mul_comm]

private lemma re_star_mul_ofReal_mul (r : ℝ) (z w : ℂ) :
    (star z * ((r : ℂ) * w)).re = r * (star z * w).re := by
  rw [mul_left_comm, Complex.re_ofReal_mul]

private lemma re_inner_symm {n : ℕ} (a b : EuclideanSpace ℂ (Fin n)) :
    (⟪a, b⟫_ℂ).re = (⟪b, a⟫_ℂ).re := by
  rw [← inner_conj_symm b a, Complex.conj_re]

private lemma abs_quad_le_mul_norm_sq {n : ℕ}
    {Q : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ}
    (hzero : Q 0 0 = 0)
    (hsmul : ∀ (r : ℝ) u w, Q (r • u) w = r * Q u w ∧ Q u (r • w) = r * Q u w)
    {B₀ : ℝ} (hunit : ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ ≤ 1 → |Q x x| ≤ B₀)
    (y : EuclideanSpace ℂ (Fin n)) : |Q y y| ≤ B₀ * ‖y‖ ^ 2 := by
  by_cases hy : y = 0
  · subst hy; simp [hzero]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hu : ‖(‖y‖⁻¹ : ℝ) • y‖ ≤ 1 := by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hm := hunit ((‖y‖⁻¹ : ℝ) • y) hu
    rw [(hsmul _ _ _).1, (hsmul _ _ _).2, ← mul_assoc, ← sq, inv_pow, abs_mul,
      abs_of_pos (by positivity : 0 < (‖y‖ ^ 2)⁻¹)] at hm
    calc |Q y y| = ((‖y‖ ^ 2)⁻¹ * |Q y y|) * ‖y‖ ^ 2 := by field_simp [hpos.ne']
      _ ≤ B₀ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)

/-- Existence of an `ε`-net of cardinality at most `(1 + 2 R / ε)^(2n)` inside the closed ball of
radius `R` of any real submodule `W ≤ EuclideanSpace ℂ (Fin n)`. -/
theorem exists_eps_net_complex_submodule {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℂ (Fin n))) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin n)), (∀ y ∈ N, y ∈ W ∧ ‖y‖ ≤ R) ∧
      (∀ x ∈ W, ‖x‖ ≤ R → ∃ y ∈ N, ‖x - y‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / ε) ^ (2 * n) := by
  classical
  obtain ⟨N₀, hball₀, hcov₀, hcard₀⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (E := W) (x := (0 : W)) (r := R.toNNReal) (ε := ε.toNNReal)
    (Real.toNNReal_pos.mpr hε).ne' Set.Subset.rfl
  have hRc : (R.toNNReal : ℝ) = R := Real.coe_toNNReal R hR.le
  have hεc : (ε.toNNReal : ℝ) = ε := Real.coe_toNNReal ε hε.le
  refine ⟨N₀.image Subtype.val, fun y hy ↦ ?_, fun x hxW hxn ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    exact ⟨z.2, by simpa [Metric.mem_closedBall, dist_zero_right, hRc] using hball₀ hz⟩
  · obtain ⟨z, hzN₀, hzdist⟩ := hcov₀ (Metric.mem_closedBall.mpr (by
      simpa [dist_zero_right, hRc] using hxn : dist (⟨x, hxW⟩ : W) 0 ≤ (R.toNNReal : ℝ)))
    refine ⟨z.1, Finset.mem_image_of_mem _ hzN₀, ?_⟩
    have hd : edist (⟨x, hxW⟩ : W) z ≤ (ε.toNNReal : ℝ≥0∞) := hzdist
    rwa [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist, dist_eq_norm,
      hεc] at hd
  · rw [hRc, hεc] at hcard₀
    have hbase : (1 : ℝ) ≤ 1 + 2 * R / ε := by linarith [div_pos (mul_pos zero_lt_two hR) hε]
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (hcard₀.trans (pow_le_pow_right₀
      hbase ((Submodule.finrank_le W).trans_eq (finrank_real_complexEuclidean n))))

/-- Two-sided Chernoff exponential concentration bound for i.i.d. empirical averages of
sub-exponential observables dominated by `B * (1 + ‖⟪u₀, z⟫_ℂ‖²)` under the standard proper
complex Gaussian measure. -/
theorem subexp_avg_chernoff_pi {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ c > 0, ∀ {n m : ℕ}, 1 ≤ m → ∀ {u₀ : EuclideanSpace ℂ (Fin n)}, ‖u₀‖ = 1 →
      ∀ (F : (Fin n → ℂ) → ℝ),
        AEStronglyMeasurable F (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) →
        (∀ z : Fin n → ℂ, |F z| ≤ B * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2)) →
        Integrable F (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
        (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
          {w : Fin m → Fin n → ℂ |
            ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F (w r) -
              ∫ z, F z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1|} ≤
          2 * Real.exp (-c * (m : ℝ)) := by
  let V₀ : ℝ := 6200 * B ^ 2
  have hBpos : 0 < B := by linarith
  have hV₀ : 0 < V₀ := by positivity
  let s : ℝ := min (1 / (24 * B)) (ε / (6 * V₀))
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  have hs_B : s ≤ 1 / (24 * B) := min_le_left _ _
  have hs_V : s ≤ ε / (6 * V₀) := min_le_right _ _
  refine ⟨s * ε / 2, by positivity, fun {n m} hm {u₀} hu₀ F hF_meas hF_bd ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let E : (Fin n → ℂ) → ℝ := fun z ↦ ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
  have hE1 := norm_inner_even_pow_gaussian hu₀ 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hE1
  have hdom1 : Integrable (fun z ↦ B * (1 + E z)) μ :=
    ((integrable_const (1 : ℝ)).add hE1.1).const_mul B
  have hF_int : Integrable F μ := hdom1.mono' hF_meas
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hF_bd z)
  refine ⟨hF_int, ?_⟩
  have hEF_bd : |∫ z, F z ∂μ| ≤ 2 * B := by
    calc |∫ z, F z ∂μ| ≤ ∫ z, |F z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z, B * (1 + E z) ∂μ := integral_mono hF_int.abs hdom1 hF_bd
      _ = B * (1 + 1) := by
          rw [integral_const_mul, integral_add (integrable_const 1) hE1.1,
            integral_const, smul_eq_mul, probReal_univ, mul_one, hE1.2]
      _ = 2 * B := by ring
  let W : (Fin n → ℂ) → ℝ := fun z ↦ F z - ∫ a, F a ∂μ
  have hW_int : Integrable W μ := hF_int.sub (integrable_const _)
  have hW_zero : ∫ z, W z ∂μ = 0 := by
    rw [integral_sub hF_int (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
      one_mul, sub_self]
  have hW_bd (z : Fin n → ℂ) : |W z| ≤ (3 * B) * (1 + E z) := by
    have hE_nn : 0 ≤ E z := sq_nonneg _
    have h1 : |W z| ≤ |F z| + |∫ a, F a ∂μ| := abs_sub _ _
    have h2 := hF_bd z
    nlinarith
  have hexp4 := exp_mul_norm_inner_sq_gaussian hu₀ (by norm_num : (1 / 4 : ℝ) < 1)
  have hpt4 (z : Fin n → ℂ) : E z / 4 = (1 / 4 : ℝ) * ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
    dsimp [E]; ring
  have hdom_exp : Integrable (fun z ↦ Real.exp (E z / 4)) μ := by
    simpa only [hpt4] using hexp4.1
  have hdom_exp_val : ∫ z, Real.exp (E z / 4) ∂μ = 4 / 3 := by
    simpa only [hpt4] using hexp4.2.trans (by norm_num)
  have hV_pt (z : Fin n → ℂ) : (W z) ^ 2 * Real.exp (E z / 8) ≤
      (18 * 257 * B ^ 2) * Real.exp (E z / 4) := by
    set t : ℝ := E z
    have ht : 0 ≤ t := sq_nonneg _
    have hWsq : (W z) ^ 2 ≤ 18 * B ^ 2 * (1 + t ^ 2) := by
      have h1 : (W z) ^ 2 ≤ ((3 * B) * (1 + t)) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hW_bd z) 2
      nlinarith [sq_nonneg (1 - t), sq_nonneg B]
    have ht2 : t ^ 2 ≤ 256 * Real.exp (t / 8) := by
      have h1 : t / 16 ≤ Real.exp (t / 16) := by linarith [Real.add_one_le_exp (t / 16)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : Real.exp (t / 16) ^ 2 = Real.exp (t / 8) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [div_pow, h3, div_le_iff₀ (by norm_num)] at h2; linarith
    have he1 : Real.exp (t / 8) ≤ Real.exp (t / 4) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (t / 8) * Real.exp (t / 8) = Real.exp (t / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod : (1 + t ^ 2) * Real.exp (t / 8) ≤ 257 * Real.exp (t / 4) := by
      calc (1 + t ^ 2) * Real.exp (t / 8)
          ≤ (1 + 256 * Real.exp (t / 8)) * Real.exp (t / 8) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = Real.exp (t / 8) + 256 * (Real.exp (t / 8) * Real.exp (t / 8)) := by ring
        _ ≤ Real.exp (t / 4) + 256 * Real.exp (t / 4) := by rw [he2]; linarith
        _ = 257 * Real.exp (t / 4) := by ring
    calc (W z) ^ 2 * Real.exp (t / 8)
        ≤ (18 * B ^ 2 * (1 + t ^ 2)) * Real.exp (t / 8) :=
          mul_le_mul_of_nonneg_right hWsq (Real.exp_pos _).le
      _ = 18 * B ^ 2 * ((1 + t ^ 2) * Real.exp (t / 8)) := by ring
      _ ≤ 18 * B ^ 2 * (257 * Real.exp (t / 4)) := by gcongr
      _ = (18 * 257 * B ^ 2) * Real.exp (t / 4) := by ring
  have hV_int : Integrable (fun z ↦ (W z) ^ 2 * Real.exp (E z / 8)) μ :=
    (hdom_exp.const_mul (18 * 257 * B ^ 2)).mono'
      ((hW_int.aestronglyMeasurable.pow 2).mul (by fun_prop))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact hV_pt z)
  have hV_le : ∫ z, (W z) ^ 2 * Real.exp (E z / 8) ∂μ ≤ V₀ := by
    calc ∫ z, (W z) ^ 2 * Real.exp (E z / 8) ∂μ
        ≤ ∫ z, (18 * 257 * B ^ 2) * Real.exp (E z / 4) ∂μ :=
          integral_mono hV_int (hdom_exp.const_mul _) hV_pt
      _ = (18 * 257 * B ^ 2) * (4 / 3) := by rw [integral_const_mul, hdom_exp_val]
      _ ≤ V₀ := by dsimp [V₀]; nlinarith [sq_nonneg B]
  have hs_tau : |s| ≤ 1 / (8 * (3 * B)) := by
    rw [abs_of_pos hs_pos]; simpa [show 8 * (3 * B) = 24 * B by ring] using hs_B
  have hpos_mgf := mgf_of_sub_exp_bound (by linarith : 1 ≤ 3 * B) hW_int hW_zero
    (fun _ ↦ sq_nonneg _) hW_bd hdom_exp hV_int hV_le hs_tau
  have hneg_mgf := mgf_of_sub_exp_bound (by linarith : 1 ≤ 3 * B) hW_int hW_zero
    (fun _ ↦ sq_nonneg _) hW_bd hdom_exp hV_int hV_le (by rwa [abs_neg])
  have hchernoff := chernoff_abs_sum_pi μ (W := fun _ : Fin m ↦ W) (v := fun _ : Fin m ↦ 3 * V₀)
    (t := s) (R := (m : ℝ) * ε) hs_pos (fun _ ↦ hpos_mgf)
    (fun _ ↦ ⟨hneg_mgf.1, by simpa only [neg_sq] using hneg_mgf.2⟩)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub : {w : Fin m → Fin n → ℂ | ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F (w r) -
      ∫ z, F z ∂μ|} ⊆ {w : Fin m → Fin n → ℂ | (m : ℝ) * ε ≤ |∑ r : Fin m, W (w r)|} := by
    intro w hw
    have hW_sum : (1 / (m : ℝ)) * ∑ r : Fin m, W (w r) =
        (1 / (m : ℝ)) * ∑ r : Fin m, F (w r) - ∫ z, F z ∂μ := by
      simp only [W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      congr 1; field_simp [hm_pos.ne']
    have hw' : ε ≤ (1 / (m : ℝ)) * |∑ r : Fin m, W (w r)| := by
      rw [← abs_of_pos (by positivity : 0 < 1 / (m : ℝ)), ← abs_mul, hW_sum]; exact hw
    calc (m : ℝ) * ε ≤ (m : ℝ) * ((1 / (m : ℝ)) * |∑ r : Fin m, W (w r)|) :=
          mul_le_mul_of_nonneg_left hw' hm_pos.le
      _ = |∑ r : Fin m, W (w r)| := by field_simp [hm_pos.ne']
  have hexp_le : (∑ _ : Fin m, 3 * V₀) * s ^ 2 - s * ((m : ℝ) * ε) ≤ -(s * ε / 2) * (m : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3v : 3 * V₀ * s ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hs_V (by positivity)).trans_eq (by field_simp [hV₀.ne']; ring)
    have h1 : (m : ℝ) * s * (3 * V₀ * s - ε) ≤ (m : ℝ) * s * (-ε / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hm_pos.le hs_pos.le)
    linarith
  exact (measureReal_mono hsub).trans (hchernoff.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))

private lemma sample_covariance_failure_le :
    ∃ C > 0, ∃ c > 0, ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) ≤ (m : ℝ) →
      (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
        {w : Fin m → Fin n → ℂ |
          let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
          ¬ ((∀ y : EuclideanSpace ℂ (Fin n),
                |(1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, y⟫_ℂ‖ ^ 2 - ‖y‖ ^ 2| ≤
                  (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
              Submodule.span ℂ (Set.range v) = ⊤)} ≤
        2 * Real.exp (-c * (m : ℝ)) := by
  obtain ⟨c₀, hc₀, hsubexp⟩ := subexp_avg_chernoff_pi (B := 1) (ε := 1 / 4) le_rfl (by norm_num)
  let C : ℝ := max 1 (4 * Real.log 9 / c₀)
  refine ⟨C, by positivity, c₀ / 2, by positivity, fun {n m} _hn hm hCm ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  obtain ⟨N, hN_mem, hN_cov, hN_card⟩ :=
    exists_quarter_net_complex_submodule (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n)))
  let F : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ :=
    fun y z ↦ ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
  let Bset : Set (Fin m → Fin n → ℂ) :=
    ⋃ y ∈ N, {w : Fin m → Fin n → ℂ |
      (1 / 4 : ℝ) ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, F y (w k) - ‖y‖ ^ 2|}
  have hterm (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N) :
      P.real {w : Fin m → Fin n → ℂ |
        (1 / 4 : ℝ) ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, F y (w k) - ‖y‖ ^ 2|} ≤
        2 * Real.exp (-c₀ * (m : ℝ)) := by
    by_cases hy0 : y = 0
    · subst hy0
      have hemp : {w : Fin m → Fin n → ℂ |
          (1 / 4 : ℝ) ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, F 0 (w k) -
            ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2|} =
          ∅ := by ext w; simp [F]
      rw [hemp, measureReal_empty]; positivity
    · obtain ⟨u, hu, hpt⟩ := exists_unit_norm_inner_sq hy0
      have hyn : ‖y‖ ≤ 1 := (hN_mem y hy).2
      have hF_bd (z : Fin n → ℂ) : |F y z| ≤ 1 * (1 + ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
        dsimp only [F]; rw [abs_of_nonneg (sq_nonneg _), hpt, one_mul]
        have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        nlinarith [sq_nonneg ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖]
      have hmean : ∫ z, F y z ∂μ = ‖y‖ ^ 2 := (integrable_and_integral_norm_inner_sq y).2
      have hconc := (hsubexp hm hu (F y) (by fun_prop) hF_bd).2
      rwa [hmean] at hconc
  have hB_le : P.real Bset ≤ 2 * Real.exp (-(c₀ / 2) * (m : ℝ)) := by
    have hsum : P.real Bset ≤ ∑ _y ∈ N, 2 * Real.exp (-c₀ * (m : ℝ)) := by
      have hm_le := measure_biUnion_finset_le N (μ := P) (fun y ↦ {w : Fin m → Fin n → ℂ |
        (1 / 4 : ℝ) ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, F y (w k) - ‖y‖ ^ 2|})
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
        hm_le).trans ?_
      rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
      exact Finset.sum_le_sum fun y hy ↦ hterm y hy
    have h9 : (9 : ℝ) ^ (2 * n) * Real.exp (-c₀ * (m : ℝ)) ≤
        Real.exp (-(c₀ / 2) * (m : ℝ)) := by
      have h9eq : (9 : ℝ) ^ (2 * n) = Real.exp ((2 * (n : ℝ)) * Real.log 9) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9), mul_comm]
        push_cast; rfl
      rw [h9eq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hCm' : (4 * Real.log 9 / c₀) * (n : ℝ) ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans hCm
      have hmul := mul_le_mul_of_nonneg_left hCm' hc₀.le
      have hsimp : c₀ * (4 * Real.log 9 / c₀ * (n : ℝ)) = 4 * (n : ℝ) * Real.log 9 := by
        field_simp [hc₀.ne']
      linarith
    calc P.real Bset ≤ (N.card : ℝ) * (2 * Real.exp (-c₀ * (m : ℝ))) := by simpa using hsum
      _ ≤ (9 : ℝ) ^ (2 * n) * (2 * Real.exp (-c₀ * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hN_card (by positivity)
      _ = 2 * ((9 : ℝ) ^ (2 * n) * Real.exp (-c₀ * (m : ℝ))) := by ring
      _ ≤ 2 * Real.exp (-(c₀ / 2) * (m : ℝ)) := by gcongr
  refine (measureReal_mono (fun w hw ↦ ?_) (measure_ne_top P _)).trans hB_le
  by_contra hwB
  have hw_net : ∀ y ∈ N, |(1 / (m : ℝ)) * ∑ k : Fin m, F y (w k) - ‖y‖ ^ 2| ≤ 1 / 4 := by
    intro y hy; by_contra hgt; push Not at hgt
    exact hwB (Set.mem_iUnion₂.mpr ⟨y, hy, hgt.le⟩)
  let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
  let Q (a b : EuclideanSpace ℂ (Fin n)) : ℝ :=
    (1 / (m : ℝ)) * ∑ k : Fin m, (star ⟪v k, a⟫_ℂ * ⟪v k, b⟫_ℂ).re - (⟪a, b⟫_ℂ).re
  have hQ_eval (x : EuclideanSpace ℂ (Fin n)) :
      Q x x = (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x⟫_ℂ‖ ^ 2 - ‖x‖ ^ 2 := by
    dsimp only [Q]
    have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hxx]; congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ re_star_mul_self_eq_norm_sq _
  have hQ_symm (a b : EuclideanSpace ℂ (Fin n)) : Q a b = Q b a := by
    dsimp only [Q]; rw [re_inner_symm a b]; congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ re_star_mul_symm _ _
  have hQ_smul (r : ℝ) (a b : EuclideanSpace ℂ (Fin n)) :
      Q (r • a) b = r * Q a b ∧ Q a (r • b) = r * Q a b := by
    have hR (a b : EuclideanSpace ℂ (Fin n)) : Q a (r • b) = r * Q a b := by
      dsimp only [Q]
      simp only [real_smul_euclidean, inner_smul_right, re_star_mul_ofReal_mul,
        Complex.re_ofReal_mul, ← Finset.mul_sum]
      ring
    exact ⟨by rw [hQ_symm, hR, hQ_symm], hR a b⟩
  have hQ_add (a b c : EuclideanSpace ℂ (Fin n)) : Q (a + b) c = Q a c + Q b c := by
    dsimp only [Q]
    simp only [inner_add_right, star_add, add_mul, Complex.add_re, Finset.sum_add_distrib,
      inner_add_left]
    ring
  have hQ_sub (a b c : EuclideanSpace ℂ (Fin n)) : Q (a - b) c = Q a c - Q b c := by
    dsimp only [Q]
    simp only [inner_sub_right, star_sub, sub_mul, Complex.sub_re, Finset.sum_sub_distrib,
      inner_sub_left]
    ring
  have hQ_unit : ∀ x ∈ (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n))),
      ‖x‖ ≤ 1 → |Q x x| ≤ 2 * (1 / 4 : ℝ) :=
    abs_symmBilin_le_two_mul_of_quarter_net hN_mem (fun x hx hxn ↦ hN_cov x hx hxn)
      (by fun_prop) (by simp [Q])
      (fun u d ↦ by
        rw [hQ_sub, hQ_symm d (u - d), hQ_sub, hQ_symm u d]; ring)
      (fun a c ↦ by
        have h1 : Q (a + c) (a + c) = Q a a + 2 * Q a c + Q c c := by
          rw [hQ_add, hQ_symm a (a + c), hQ_add, hQ_symm c (a + c), hQ_add, hQ_symm c a]; ring
        have h2 : Q (a - c) (a - c) = Q a a - 2 * Q a c + Q c c := by
          rw [hQ_sub, hQ_symm a (a - c), hQ_sub, hQ_symm c (a - c), hQ_sub, hQ_symm c a]; ring
        rw [h1, h2]; ring)
      hQ_smul
      (fun y hy ↦ by
        rw [hQ_eval]
        have heq : ∑ k : Fin m, ‖⟪v k, y⟫_ℂ‖ ^ 2 = ∑ k : Fin m, F y (w k) :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp [v, F]; rw [norm_inner_symm]
        rw [heq]; exact hw_net y hy)
  have hquad : ∀ y : EuclideanSpace ℂ (Fin n),
      |(1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, y⟫_ℂ‖ ^ 2 - ‖y‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    intro y
    rw [← hQ_eval]
    exact abs_quad_le_mul_norm_sq (by simp [Q]) hQ_smul
      (fun x hx ↦ (hQ_unit x Submodule.mem_top hx).trans_eq (by norm_num)) y
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro y hy
    have hzero : ∑ k : Fin m, ‖⟪v k, y⟫_ℂ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : ⟪v k, y⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hy (v k) (Submodule.subset_span ⟨k, rfl⟩)
        simp [hk]
    have hbd := hquad y
    rw [hzero, mul_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)] at hbd
    have hyn : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hyn)
  exact hw ⟨hquad, hspan⟩

/-- High-probability sample-covariance quadratic-form concentration and full complex span for
`m ≥ C n` i.i.d. standard proper complex Gaussian vectors in `ℂⁿ`. -/
theorem sample_covariance_concentration :
    ∃ C > 0, ∃ c > 0, ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) ≤ (m : ℝ) →
      1 - 2 * Real.exp (-c * (m : ℝ)) ≤
        (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
          {w : Fin m → Fin n → ℂ |
            let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
            (∀ y : EuclideanSpace ℂ (Fin n),
              |(1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, y⟫_ℂ‖ ^ 2 - ‖y‖ ^ 2| ≤
                (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
            Submodule.span ℂ (Set.range v) = ⊤} := by
  obtain ⟨C, hC, c, hc, hfail⟩ := sample_covariance_failure_le
  refine ⟨C, hC, c, hc, fun {n m} hn hm hCm ↦
    measureReal_univ_sub_le_of_union _ (fun w ↦ by tauto) (hfail hn hm hCm)⟩

private lemma complexGaussianRealCovariance_one (n : ℕ) :
    complexGaussianRealCovariance (1 : Matrix (Fin n) (Fin n) ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  ext a b
  cases a <;> cases b <;>
    simp [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
      complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr,
      Matrix.one_apply] <;>
    split_ifs <;> simp_all

private lemma norm_sq_complexToRealEuclidean_symm {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖WithLp.toLp 2 ((complexToRealEuclidean (Fin n)).symm x)‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 : ‖WithLp.toLp 2 ((complexToRealEuclidean (Fin n)).symm x)‖ ^ 2 =
      ∑ i : Fin n, (((complexToRealEuclidean (Fin n)).symm x i).re ^ 2 +
        ((complexToRealEuclidean (Fin n)).symm x i).im ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h1, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [complexToRealEuclidean_symm_apply_re, complexToRealEuclidean_symm_apply_im, sq]

/-- Upper tail bound on the maximum squared Euclidean norm of `m` i.i.d. standard proper complex
Gaussian vectors in `ℂⁿ` (`n ≥ 1`). -/
theorem max_norm_sq_properComplexGaussian_le {n m : ℕ} (_hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
      {w : Fin m → Fin n → ℂ | ¬ ∀ k : Fin m, ‖WithLp.toLp 2 (w k)‖ ^ 2 ≤ 16 * (n : ℝ)} ≤
      (m : ℝ) * Real.exp (-2 * (n : ℝ)) := by
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  let A : Set (Fin n → ℂ) := {z | 16 * (n : ℝ) < ‖WithLp.toLp 2 z‖ ^ 2}
  have hA : MeasurableSet A := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hsingle : μ.real A ≤ Real.exp (-2 * (n : ℝ)) := by
    let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (2⁻¹ : ℝ) • 1
    let gPi : Measure (Fin n ⊕ Fin n → ℝ) := Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1
    let φ : (Fin n ⊕ Fin n → ℝ) → (Fin n → ℂ) := fun y ↦
      (complexToRealEuclidean (Fin n)).symm
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 y))
    have hμ_map : μ = gPi.map φ := by
      rw [show μ = properComplexGaussianMeasure (0 : Fin n → ℂ) 1 from rfl,
        properComplexGaussianMeasure_def, map_zero, complexGaussianRealCovariance_one,
        multivariateGaussian_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; ext y; simp [φ, S]
    have hS_psd : S.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    have hsqrt_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S (ha := hS_psd.nonneg)
    have hsqrt_sa : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      have h := CFC.sqrt_nonneg S
      ext i j; simpa using congrArg (fun M ↦ M i j) h.isHermitian
    have hnorm_φ (y : Fin n ⊕ Fin n → ℝ) :
        ‖WithLp.toLp 2 (φ y)‖ ^ 2 = ∑ j : Fin n ⊕ Fin n, (1 / 2 : ℝ) * y j ^ 2 := by
      dsimp only [φ]
      rw [norm_sq_complexToRealEuclidean_symm]
      let x : EuclideanSpace ℝ (Fin n ⊕ Fin n) := WithLp.toLp 2 y
      have hdot : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ ^ 2 =
          x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x).ofLp =
            CFC.sqrt S *ᵥ x.ofLp := by simp
        simp only [RCLike.inner_apply, conj_trivial]
        change (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x).ofLp ⬝ᵥ
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x).ofLp = x.ofLp ⬝ᵥ (S *ᵥ x.ofLp)
        rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsqrt_sa,
          dotProduct_comm, Matrix.mulVec_mulVec, hsqrt_sq]
      rw [hdot]
      simp only [S, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [x]; ring
    have hint_g : Integrable (fun y : Fin n ⊕ Fin n → ℝ ↦
        Real.exp ((1 / 2 : ℝ) * ∑ j : Fin n ⊕ Fin n, (1 / 2 : ℝ) * y j ^ 2)) gPi :=
      (mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
        (fun _ : Fin n ⊕ Fin n ↦ (1 / 2 : ℝ)) (1 / 2 : ℝ)).mpr (fun _ ↦ by norm_num)
    have hmgf_g : ∫ y : Fin n ⊕ Fin n → ℝ,
        Real.exp ((1 / 2 : ℝ) * ∑ j : Fin n ⊕ Fin n, (1 / 2 : ℝ) * y j ^ 2) ∂gPi =
        (2 : ℝ) ^ n := by
      have h := mgf_sum_mul_sq_pi_gaussianReal
        (w := fun _ : Fin n ⊕ Fin n ↦ (1 / 2 : ℝ)) (t := (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
      rw [mgf] at h
      rw [h]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      have hbase : (1 - 2 * (1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
        rw [show (1 - 2 * (1 / 2 : ℝ) * (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
          Real.inv_rpow zero_le_two, Real.rpow_neg (by positivity), inv_inv, ← Real.sqrt_eq_rpow]
      rw [hbase, ← two_mul, pow_mul, Real.sq_sqrt zero_le_two]
    have hsub : A ⊆ {z : Fin n → ℂ | Real.exp (8 * (n : ℝ)) ≤
        Real.exp ((1 / 2 : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2)} := by
      intro z hz; simp only [Set.mem_ofPred_eq, A] at hz ⊢
      exact Real.exp_le_exp.mpr (by linarith)
    have hint_μ : Integrable (fun z : Fin n → ℂ ↦
        Real.exp ((1 / 2 : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2)) μ := by
      rw [hμ_map]
      refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
      simpa only [Function.comp_def, hnorm_φ] using hint_g
    have hint_val : ∫ z : Fin n → ℂ,
        Real.exp ((1 / 2 : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2) ∂μ = (2 : ℝ) ^ n := by
      rw [hμ_map, integral_map (by fun_prop) (by fun_prop)]
      simpa only [hnorm_φ] using hmgf_g
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_μ (Real.exp (8 * (n : ℝ)))
    rw [hint_val] at hmk
    have hle1 : μ.real A ≤ Real.exp (-(8 * (n : ℝ))) * (2 : ℝ) ^ n := by
      have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmk
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(8 * (n : ℝ)))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
    have h2pow : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
            pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    calc μ.real A ≤ Real.exp (-(8 * (n : ℝ))) * (2 : ℝ) ^ n := hle1
      _ ≤ Real.exp (-(8 * (n : ℝ))) * Real.exp (n : ℝ) :=
          mul_le_mul_of_nonneg_left h2pow (Real.exp_pos _).le
      _ = Real.exp (-7 * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsub : {w : Fin m → Fin n → ℂ | ¬ ∀ k, ‖WithLp.toLp 2 (w k)‖ ^ 2 ≤ 16 * (n : ℝ)} ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin m)), (fun w : Fin m → Fin n → ℂ ↦ w k) ⁻¹' A := by
    intro w hw; push Not at hw; rcases hw with ⟨k, hk⟩
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, hk⟩
  have hterm (k : Fin m) : P.real ((fun w : Fin m → Fin n → ℂ ↦ w k) ⁻¹' A) ≤
      Real.exp (-2 * (n : ℝ)) := by
    rw [← map_measureReal_apply (measurable_pi_apply k) hA,
      (measurePreserving_eval (fun _ : Fin m ↦ μ) k).map_eq]
    exact hsingle
  have hm_le := measure_biUnion_finset_le (Finset.univ : Finset (Fin m)) (μ := P)
    (fun k ↦ (fun w : Fin m → Fin n → ℂ ↦ w k) ⁻¹' A)
  have hsum : P.real (⋃ k ∈ (Finset.univ : Finset (Fin m)),
      (fun w : Fin m → Fin n → ℂ ↦ w k) ⁻¹' A) ≤ ∑ _k : Fin m, Real.exp (-2 * (n : ℝ)) := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      hm_le).trans ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    exact Finset.sum_le_sum fun k _ ↦ hterm k
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans hsum).trans_eq (by simp)

/-- Piecewise-linear cutoff function equal to `1` for `r ≤ M²`, `0` for `r ≥ 2 M²`, and linearly
interpolating on `[M², 2 M²]`. -/
@[expose] def phaseCutoff (M r : ℝ) : ℝ := max 0 (min 1 (2 - r / M ^ 2))

/-- Definitional unfolding of `phaseCutoff`. -/
theorem phaseCutoff_def (M r : ℝ) : phaseCutoff M r = max 0 (min 1 (2 - r / M ^ 2)) := rfl

/-- Nonnegativity of `phaseCutoff`. -/
theorem phaseCutoff_nonneg (M r : ℝ) : 0 ≤ phaseCutoff M r := le_max_left 0 _

/-- Upper bound `phaseCutoff M r ≤ 1`. -/
theorem phaseCutoff_le_one (M r : ℝ) : phaseCutoff M r ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

/-- `phaseCutoff M r = 1` whenever `r ≤ M²` and `M > 0`. -/
theorem phaseCutoff_eq_one_of_le {M r : ℝ} (hM : 0 < M) (hr : r ≤ M ^ 2) :
    phaseCutoff M r = 1 := by
  have hdiv : r / M ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hM)).mpr hr
  rw [phaseCutoff_def, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- `phaseCutoff M r = 0` whenever `2 M² ≤ r` and `M > 0`. -/
theorem phaseCutoff_eq_zero_of_ge {M r : ℝ} (hM : 0 < M) (hr : 2 * M ^ 2 ≤ r) :
    phaseCutoff M r = 0 := by
  have hdiv : 2 ≤ r / M ^ 2 := (le_div_iff₀ (sq_pos_of_pos hM)).mpr hr
  rw [phaseCutoff_def, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Global Lipschitz bound `|phaseCutoff M r₁ - phaseCutoff M r₂| ≤ |r₁ - r₂| / M²` (`M > 0`). -/
theorem abs_phaseCutoff_sub_le {M : ℝ} (hM : 0 < M) (r₁ r₂ : ℝ) :
    |phaseCutoff M r₁ - phaseCutoff M r₂| ≤ |r₁ - r₂| / M ^ 2 := by
  have hmax (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmin (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_right hb]
  calc |phaseCutoff M r₁ - phaseCutoff M r₂|
      ≤ |min 1 (2 - r₁ / M ^ 2) - min 1 (2 - r₂ / M ^ 2)| := hmax _ _
    _ ≤ |(2 - r₁ / M ^ 2) - (2 - r₂ / M ^ 2)| := hmin _ _
    _ = |-(r₁ - r₂) / M ^ 2| := by congr 1; ring
    _ = |r₁ - r₂| / M ^ 2 := by
        rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hM)]

/-- Global Lipschitz extension for a real-valued function on `ℂ` that vanishes outside the closed
disk of radius `R₀` and is `L`-Lipschitz on that closed disk. -/
theorem lipschitz_of_zero_outside_closedBall {R₀ L : ℝ} (_hR₀ : 0 ≤ R₀) (hL : 0 ≤ L)
    {f : ℂ → ℝ} (hzero : ∀ z : ℂ, R₀ ≤ ‖z‖ → f z = 0)
    (hlip : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ R₀ → ‖z₂‖ ≤ R₀ → |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖)
    (z₁ z₂ : ℂ) : |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖ := by
  have hcross {a b : ℂ} (ha : ‖a‖ ≤ R₀) (hb : R₀ ≤ ‖b‖) : |f a - f b| ≤ L * ‖a - b‖ := by
    let g : ℝ → ℝ := fun t ↦ ‖a + (t : ℂ) * (b - a)‖
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := (by fun_prop : Continuous g).continuousOn
    have hg0 : g 0 = ‖a‖ := by simp [g]
    have hg1 : g 1 = ‖b‖ := by simp [g]
    have hR₀_mem : R₀ ∈ Set.Icc (g 0) (g 1) := ⟨by rwa [hg0], by rwa [hg1]⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont hR₀_mem
    let c : ℂ := a + (t : ℂ) * (b - a)
    have hc_norm : ‖c‖ = R₀ := hgt
    have hfb : f b = 0 := hzero b hb
    have hfc : f c = 0 := hzero c hc_norm.ge
    have hdiff : a - c = -((t : ℂ) * (b - a)) := by dsimp [c]; ring
    have hndiff : ‖a - c‖ ≤ ‖a - b‖ := by
      rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    calc |f a - f b| = |f a - f c| := by rw [hfb, hfc]
      _ ≤ L * ‖a - c‖ := hlip a c ha hc_norm.le
      _ ≤ L * ‖a - b‖ := mul_le_mul_of_nonneg_left hndiff hL
  rcases le_or_gt ‖z₁‖ R₀ with h1 | h1 <;> rcases le_or_gt ‖z₂‖ R₀ with h2 | h2
  · exact hlip z₁ z₂ h1 h2
  · exact hcross h1 h2.le
  · rw [abs_sub_comm, norm_sub_rev]; exact hcross h2 h1.le
  · rw [hzero z₁ h1.le, hzero z₂ h2.le, sub_self, abs_zero]; positivity

/-- High-probability fourth-moment empirical average bound
`(1 / m) ∑ (1 + ‖⟪u₀, w_k⟫_ℂ‖²)² ≤ 10` with failure probability at most `3 / m²` for
`m ≥ C n log n` (`n ≥ 2`). -/
theorem fourth_moment_avg_concentration :
    ∃ C > 0, ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
      ∀ {u₀ : EuclideanSpace ℂ (Fin n)}, ‖u₀‖ = 1 →
        (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
          {w : Fin m → Fin n → ℂ |
            ¬ (1 / (m : ℝ)) * ∑ k : Fin m, (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 ≤ 10} ≤
          3 / (m : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, hconc⟩ := pow4_net_concentration_pi (k_log := 1) (k_net := 2)
    le_rfl (by norm_num) (by norm_num) le_rfl (a₀ := 1) zero_le_one (ε := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨max C₀ 486, by positivity, fun {n m} hn hm hC {u₀} hu₀ ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn := half_lt_log_of_two_le hn
  have hC₀m : C₀ * (n : ℝ) * Real.log n ^ (2 * 1 - 1) ≤ (m : ℝ) := by
    simpa using (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ 486)
      (Nat.cast_nonneg _)) (by linarith)).trans hC
  have h486m : 486 * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₀ 486)
      (Nat.cast_nonneg _)) (by linarith)).trans hC
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm243 : (243 : ℝ) ≤ m := by nlinarith
  have hlogm5 := five_lt_log_of_243_le hm243
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let τ : ℝ := max ((3 : ℝ) * Real.log m) 10
  have hτ_eq : τ = 3 * Real.log m := max_eq_left (by linarith)
  let N : Finset (EuclideanSpace ℂ (Fin n)) := {u₀}
  have hN_mem : ∀ y ∈ N, ‖y‖ ≤ 1 := fun y hy ↦ by
    rw [Finset.mem_singleton.mp hy, hu₀]
  have hN_card : (N.card : ℝ) ≤ (9 : ℝ) ^ (2 * n) := by
    simp only [N, Finset.card_singleton, Nat.cast_one]
    exact one_le_pow₀ (by norm_num)
  let F : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ :=
    fun _ z ↦ (1 / 4 : ℝ) * (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2
  let mean : EuclideanSpace ℂ (Fin n) → ℝ := fun _ ↦ 1 / 2
  have h2 := norm_inner_even_pow_gaussian hu₀ 2
  have hF_int (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : Integrable (F y) μ := h2.1.const_mul _
  have hF_mean (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : ∫ z, F y z ∂μ = mean y := by
    dsimp only [F, mean]; rw [integral_const_mul, h2.2]; norm_num [Nat.factorial]
  have hmean_bd (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : |mean y| ≤ 4 := by
    dsimp [mean]; norm_num
  have hF_sq (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) (z : Fin n → ℂ) :
      (F y z) ^ 2 ≤ 1 * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
        (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) := by
    dsimp only [F]
    have h1 : (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 ≥ 0 := by positivity
    have h2' : (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 ≥ 0 := by positivity
    nlinarith
  have hF_trunc (τ' : ℝ) (hτ' : 10 ≤ τ') (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N)
      (z : Fin n → ℂ) (hz : ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ') :
      |F y z| ≤ τ' ^ 1 * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
    rw [Finset.mem_singleton.mp hy]
    dsimp only [F]; rw [abs_of_nonneg (by positivity), pow_one]
    nlinarith [sq_nonneg ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖]
  let E_trunc : Set (Fin m → Fin n → ℂ) :=
    {w : Fin m → Fin n → ℂ | ∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ}
  have hnet_fail := hconc hn hm hC₀m hu₀ hN_mem hN_card F mean
    hF_int hF_mean hmean_bd hF_sq hF_trunc
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hnet_fail
  have htrunc_fail : P.real E_truncᶜ ≤ 1 / (m : ℝ) ^ 2 := by
    refine (measureReal_exists_norm_inner_sq_gt_le hu₀ (by linarith)).trans_eq ?_
    rw [hτ_eq, show -(3 * Real.log m) = ((3 : ℕ) : ℝ) * (-Real.log m) by norm_num,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hm_pos]
    field_simp [hm_pos.ne']
  let B : Set (Fin m → Fin n → ℂ) :=
    E_truncᶜ ∪ {w : Fin m → Fin n → ℂ | w ∈ E_trunc ∧
      ∃ y ∈ N, (1 / 2 : ℝ) ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|}
  have hB_fail : P.real B ≤ 3 / (m : ℝ) ^ 2 := by
    calc P.real B ≤ P.real E_truncᶜ + P.real
          {w : Fin m → Fin n → ℂ | w ∈ E_trunc ∧
            ∃ y ∈ N, (1 / 2 : ℝ) ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|} :=
          measureReal_union_le _ _
      _ ≤ 1 / (m : ℝ) ^ 2 + 2 / (m : ℝ) ^ 2 := add_le_add htrunc_fail hnet_fail
      _ = 3 / (m : ℝ) ^ 2 := by ring
  refine (measureReal_mono fun w hw ↦ ?_).trans hB_fail
  by_contra hwB
  have hw_u₀ : |(1 / (m : ℝ)) * ∑ r : Fin m, F u₀ (w r) - 1 / 2| ≤ 1 / 2 := by
    by_contra hgt; push Not at hgt
    by_cases hEt : w ∈ E_trunc
    · exact hwB (Or.inr ⟨hEt, u₀, Finset.mem_singleton_self u₀, hgt.le⟩)
    · exact hwB (Or.inl hEt)
  have havg_sq : (1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 ≤ 4 := by
    have h1 : (1 / (m : ℝ)) * ∑ r : Fin m, F u₀ (w r) ≤ 1 := by linarith [(abs_le.mp hw_u₀).2]
    dsimp only [F] at h1
    rw [← Finset.mul_sum] at h1
    linarith
  have hle10 : (1 / (m : ℝ)) * ∑ k : Fin m, (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 ≤ 10 := by
    have hpt (k : Fin m) : (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 ≤
        2 + 2 * (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (1 - ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2)]
    calc (1 / (m : ℝ)) * ∑ k : Fin m, (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2
        ≤ (1 / (m : ℝ)) * ∑ k : Fin m, (2 + 2 * (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k) (by positivity)
      _ = 2 + 2 * ((1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, mul_add]
          field_simp [hm_pos.ne']
      _ ≤ 10 := by linarith
  exact hw hle10

private lemma empirical_lipschitz_avg_le {n m : ℕ} {L δ_net : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ_net)
    (hm_pos : (0 : ℝ) < m) {u₀ x y : EuclideanSpace ℂ (Fin n)} (hxy : ‖x - y‖ ≤ δ_net)
    {w : Fin m → Fin n → ℂ} {gx gy : (Fin n → ℂ) → ℝ}
    (h4_w : (1 / (m : ℝ)) * ∑ k : Fin m, (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 ≤ 10)
    (hcov_w : (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2 ≤
      2 * ‖x - y‖ ^ 2)
    (hlip : ∀ k : Fin m, |gx (w k) - gy (w k)| ≤
      L * (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) * ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖) :
    |(1 / (m : ℝ)) * ∑ k : Fin m, gx (w k) - (1 / (m : ℝ)) * ∑ k : Fin m, gy (w k)| ≤
      5 * L * δ_net := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (m : ℝ))]
  set S : ℝ := (1 / (m : ℝ)) * ∑ k : Fin m,
    (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) * ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖
  have hS_nn : 0 ≤ S := by positivity
  have hsum_bd : |∑ k : Fin m, (gx (w k) - gy (w k))| ≤
      L * ∑ k : Fin m,
        (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) * ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖ := by
    calc |∑ k : Fin m, (gx (w k) - gy (w k))|
        ≤ ∑ k : Fin m, |gx (w k) - gy (w k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, L * (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) *
            ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖ := Finset.sum_le_sum fun k _ ↦ hlip k
      _ = L * ∑ k : Fin m, (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) *
            ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun k ↦ 1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2)
    (fun k ↦ ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖)
  have h2 : ‖x - y‖ ^ 2 ≤ δ_net ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
  have hS_sq : S ^ 2 ≤ (5 * δ_net) ^ 2 := by
    calc S ^ 2 = (1 / (m : ℝ)) ^ 2 * (∑ k : Fin m,
            (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) * ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖) ^ 2 := by
          dsimp [S]; ring
      _ ≤ (1 / (m : ℝ)) ^ 2 * ((∑ k : Fin m,
            (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2) *
            (∑ k : Fin m, ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((1 / (m : ℝ)) * ∑ k : Fin m, (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2) *
            ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) := by ring
      _ ≤ 10 * (2 * ‖x - y‖ ^ 2) := mul_le_mul h4_w hcov_w (by positivity) (by norm_num)
      _ ≤ 10 * (2 * δ_net ^ 2) := by gcongr
      _ ≤ (5 * δ_net) ^ 2 := by nlinarith only [sq_nonneg δ_net]
  have hS_le : S ≤ 5 * δ_net := by nlinarith only [hS_sq, hS_nn, hδ]
  calc (1 / (m : ℝ)) * |∑ k : Fin m, (gx (w k) - gy (w k))|
      ≤ (1 / (m : ℝ)) * (L * ∑ k : Fin m,
          (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) * ‖⟪x - y, WithLp.toLp 2 (w k)⟫_ℂ‖) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = L * S := by dsimp [S]; ring
    _ ≤ L * (5 * δ_net) := mul_le_mul_of_nonneg_left hS_le hL
    _ = 5 * L * δ_net := by ring

private lemma integral_lipschitz_sub_le {n : ℕ} {L δ_net : ℝ} (hL : 0 ≤ L)
    {u₀ x y : EuclideanSpace ℂ (Fin n)} (hxy : ‖x - y‖ ≤ δ_net)
    {gx gy : (Fin n → ℂ) → ℝ}
    (hgx : Integrable gx (properComplexGaussianMeasure (0 : Fin n → ℂ) 1))
    (hgy : Integrable gy (properComplexGaussianMeasure (0 : Fin n → ℂ) 1))
    (hE_int : Integrable (fun z : Fin n → ℂ ↦ (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2)
        (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
      ∫ z : Fin n → ℂ, (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2
        ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 = 5)
    (hlip : ∀ z : Fin n → ℂ, |gx z - gy z| ≤
      L * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) * ‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖) :
    |∫ z, gx z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 -
      ∫ z, gy z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1| ≤ 3 * L * δ_net := by
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  by_cases hxy0 : x - y = 0
  · have hzero (z : Fin n → ℂ) : gx z = gy z := by
      have h1 := hlip z
      rw [hxy0, inner_zero_left, norm_zero, mul_zero] at h1
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    have heq : ∫ z, gx z ∂μ = ∫ z, gy z ∂μ := integral_congr_ae (ae_of_all _ hzero)
    rw [heq, sub_self, abs_zero]
    have hδ_nn : 0 ≤ δ_net := (norm_nonneg (x - y)).trans hxy
    positivity
  · have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy0
    set r : ℝ := ‖x - y‖
    have hd_int := integrable_and_integral_norm_inner_sq (x - y)
    have hpt (z : Fin n → ℂ) : |gx z - gy z| ≤
        L * ((1 / (2 * r)) * ‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 +
          (r / 2) * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2) := by
      have hamgm : (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) * ‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖ ≤
          (1 / (2 * r)) * ‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 +
            (r / 2) * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 := by
        have h0 := sq_nonneg (‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖ -
          r * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2))
        have h1 : 2 * r * ((1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) *
            ‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖) ≤
            ‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 +
              r ^ 2 * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 := by linarith only [h0]
        have h2 := (le_div_iff₀' (by positivity : 0 < 2 * r)).mpr h1
        have h3 : (‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 +
            r ^ 2 * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2) / (2 * r) =
            (1 / (2 * r)) * ‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 +
              (r / 2) * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 := by
          field_simp [hr_pos.ne']
        linarith only [h2, h3]
      exact (hlip z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hamgm hL)
    have hdom_int := ((hd_int.1.const_mul (1 / (2 * r))).add
      (hE_int.1.const_mul (r / 2))).const_mul L
    calc |∫ z, gx z ∂μ - ∫ z, gy z ∂μ|
        = |∫ z, (gx z - gy z) ∂μ| := by rw [integral_sub hgx hgy]
      _ ≤ ∫ z, |gx z - gy z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z, L * ((1 / (2 * r)) * ‖⟪x - y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 +
            (r / 2) * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2) ∂μ :=
          integral_mono (hgx.sub hgy).abs hdom_int hpt
      _ = L * ((1 / (2 * r)) * r ^ 2 + (r / 2) * 5) := by
          rw [integral_const_mul, integral_add (hd_int.1.const_mul _) (hE_int.1.const_mul _),
            integral_const_mul, integral_const_mul, hd_int.2, hE_int.2]
      _ = 3 * L * r := by field_simp [hr_pos.ne']; ring
      _ ≤ 3 * L * δ_net := mul_le_mul_of_nonneg_left hxy (by positivity)

/-- Uniform concentration over a closed ball in a real submodule `W ≤ EuclideanSpace ℂ (Fin n)`
for Lipschitz-in-parameter sub-exponential empirical processes at `m ≥ C n log n` (`n ≥ 2`). -/
theorem uniform_lipschitz_subexp_concentration {R B L ε : ℝ}
    (hR : 0 < R) (hB : 1 ≤ B) (hL : 0 < L) (hε : 0 < ε) :
    ∃ C > 0, ∃ c > 0, ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
      ∀ (W : Submodule ℝ (EuclideanSpace ℂ (Fin n))) {u₀ : EuclideanSpace ℂ (Fin n)}, ‖u₀‖ = 1 →
      ∀ (G : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ),
        (∀ x ∈ W, ‖x‖ ≤ R →
          AEStronglyMeasurable (G x) (properComplexGaussianMeasure (0 : Fin n → ℂ) 1)) →
        (∀ x ∈ W, ‖x‖ ≤ R → ∀ z : Fin n → ℂ,
          |G x z| ≤ B * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2)) →
        (∀ x₁ ∈ W, ‖x₁‖ ≤ R → ∀ x₂ ∈ W, ‖x₂‖ ≤ R → ∀ z : Fin n → ℂ,
          |G x₁ z - G x₂ z| ≤
            L * (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) * ‖⟪x₁ - x₂, WithLp.toLp 2 z⟫_ℂ‖) →
        1 - (4 * Real.exp (-c * (m : ℝ)) + 3 / (m : ℝ) ^ 2) ≤
          (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
            {w : Fin m → Fin n → ℂ |
              ∀ x ∈ W, ‖x‖ ≤ R →
                |(1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) -
                  ∫ z, G x z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1| ≤ ε} := by
  let δ_net : ℝ := ε / (24 * L)
  have hδ_net : 0 < δ_net := by positivity
  obtain ⟨c_net₀, hc_net₀, hsubexp⟩ := subexp_avg_chernoff_pi hB (by positivity : 0 < ε / 3)
  obtain ⟨C_cov, hC_cov, c_cov, hc_cov, hcov_fail⟩ := sample_covariance_failure_le
  obtain ⟨C_4, hC_4, h4_fail⟩ := fourth_moment_avg_concentration
  let K : ℝ := 1 + 2 * R / δ_net
  have hK1 : 1 < K := by dsimp [K]; linarith [div_pos (mul_pos zero_lt_two hR) hδ_net]
  let C_net : ℝ := max 1 (4 * Real.log K / c_net₀)
  have hC_net : 0 < C_net := by positivity
  let C : ℝ := max (2 * C_net) (max (2 * C_cov) C_4)
  let c : ℝ := min (c_net₀ / 2) c_cov
  refine ⟨C, by positivity, c, lt_min (by positivity) hc_cov,
    fun {n m} hn hm hCm W {u₀} hu₀ G hG_meas hG_bd hG_lip ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn := half_lt_log_of_two_le hn
  have hlogn_nn : 0 ≤ Real.log n := by linarith
  have hC_net_m : C_net * (n : ℝ) ≤ (m : ℝ) := by
    have h1 : (2 * C_net) * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Nat.cast_nonneg _)) hlogn_nn).trans hCm
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hC_cov_m : C_cov * (n : ℝ) ≤ (m : ℝ) := by
    have h1 : (2 * C_cov) * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _)) hlogn_nn).trans hCm
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hC_4_m : C_4 * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _)) hlogn_nn).trans hCm
  obtain ⟨N, hN_mem, hN_cov, hN_card⟩ := exists_eps_net_complex_submodule W hR hδ_net
  let B_net : Set (Fin m → Fin n → ℂ) :=
    ⋃ y ∈ N, {w : Fin m → Fin n → ℂ |
      ε / 3 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, G y (w k) - ∫ z, G y z ∂μ|}
  have hB_net : P.real B_net ≤ 2 * Real.exp (-c * (m : ℝ)) := by
    have hterm (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N) :
        P.real {w : Fin m → Fin n → ℂ |
          ε / 3 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, G y (w k) - ∫ z, G y z ∂μ|} ≤
          2 * Real.exp (-c_net₀ * (m : ℝ)) :=
      (hsubexp hm hu₀ (G y) (hG_meas y (hN_mem y hy).1 (hN_mem y hy).2)
        (hG_bd y (hN_mem y hy).1 (hN_mem y hy).2)).2
    have hsum : P.real B_net ≤ ∑ _y ∈ N, 2 * Real.exp (-c_net₀ * (m : ℝ)) := by
      have hm_le := measure_biUnion_finset_le N (μ := P) (fun y ↦ {w : Fin m → Fin n → ℂ |
        ε / 3 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, G y (w k) - ∫ z, G y z ∂μ|})
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
        hm_le).trans ?_
      rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
      exact Finset.sum_le_sum fun y hy ↦ hterm y hy
    have hKpow : K ^ (2 * n) * Real.exp (-c_net₀ * (m : ℝ)) ≤
        Real.exp (-(c_net₀ / 2) * (m : ℝ)) := by
      have hKeq : K ^ (2 * n) = Real.exp ((2 * (n : ℝ)) * Real.log K) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < K), mul_comm]
        push_cast; rfl
      rw [hKeq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hCm' : (4 * Real.log K / c_net₀) * (n : ℝ) ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans hC_net_m
      have hmul := mul_le_mul_of_nonneg_left hCm' hc_net₀.le
      have hsimp : c_net₀ * (4 * Real.log K / c_net₀ * (n : ℝ)) =
          4 * (n : ℝ) * Real.log K := by field_simp [hc_net₀.ne']
      linarith
    have hc_le : Real.exp (-(c_net₀ / 2) * (m : ℝ)) ≤ Real.exp (-c * (m : ℝ)) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg m))
    calc P.real B_net ≤ (N.card : ℝ) * (2 * Real.exp (-c_net₀ * (m : ℝ))) := by simpa using hsum
      _ ≤ K ^ (2 * n) * (2 * Real.exp (-c_net₀ * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hN_card (by positivity)
      _ = 2 * (K ^ (2 * n) * Real.exp (-c_net₀ * (m : ℝ))) := by ring
      _ ≤ 2 * Real.exp (-(c_net₀ / 2) * (m : ℝ)) := by gcongr
      _ ≤ 2 * Real.exp (-c * (m : ℝ)) := by gcongr
  let B_cov : Set (Fin m → Fin n → ℂ) :=
    {w : Fin m → Fin n → ℂ |
      let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
      ¬ ((∀ y : EuclideanSpace ℂ (Fin n),
            |(1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, y⟫_ℂ‖ ^ 2 - ‖y‖ ^ 2| ≤
              (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
          Submodule.span ℂ (Set.range v) = ⊤)}
  have hB_cov : P.real B_cov ≤ 2 * Real.exp (-c * (m : ℝ)) :=
    (hcov_fail (by omega) hm hC_cov_m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg m)))
      zero_le_two)
  let B_4 : Set (Fin m → Fin n → ℂ) :=
    {w : Fin m → Fin n → ℂ |
      ¬ (1 / (m : ℝ)) * ∑ k : Fin m, (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 ≤ 10}
  have hB_4 : P.real B_4 ≤ 3 / (m : ℝ) ^ 2 := h4_fail hn hm hC_4_m hu₀
  have hB_all : P.real (B_net ∪ (B_cov ∪ B_4)) ≤ 4 * Real.exp (-c * (m : ℝ)) + 3 / (m : ℝ) ^ 2 := by
    calc P.real (B_net ∪ (B_cov ∪ B_4))
        ≤ P.real B_net + P.real (B_cov ∪ B_4) := measureReal_union_le _ _
      _ ≤ P.real B_net + (P.real B_cov + P.real B_4) := by gcongr; exact measureReal_union_le _ _
      _ ≤ 4 * Real.exp (-c * (m : ℝ)) + 3 / (m : ℝ) ^ 2 := by linarith
  have hE_int : Integrable (fun z : Fin n → ℂ ↦ (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2) μ ∧
      ∫ z : Fin n → ℂ, (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 ∂μ = 5 := by
    have h1 := norm_inner_even_pow_gaussian hu₀ 1
    have h2 := norm_inner_even_pow_gaussian hu₀ 2
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
    have h2v : ∫ z : Fin n → ℂ, (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 ∂μ = 2 := by
      rw [h2.2]; norm_num [Nat.factorial]
    have hexp (z : Fin n → ℂ) : (1 + ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 =
        1 + 2 * ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 + (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 := by ring
    simp_rw [hexp]
    have hint12 : Integrable (fun z : Fin n → ℂ ↦ 1 + 2 * ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) μ :=
      (integrable_const (1 : ℝ)).add (h1.1.const_mul 2)
    refine ⟨hint12.add h2.1, ?_⟩
    rw [integral_add (f := fun z ↦ 1 + 2 * ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2)
        (g := fun z ↦ (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2) hint12 h2.1,
      integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun z ↦ 2 * ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2)
        (integrable_const 1) (h1.1.const_mul 2),
      integral_const, smul_eq_mul, probReal_univ, mul_one,
      integral_const_mul, h1.2, h2v]
    norm_num
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hB_all
  by_cases hwB : w ∈ B_net ∪ (B_cov ∪ B_4)
  · exact Or.inr hwB
  · left
    intro x hxW hxn
    obtain ⟨y, hyN, hxy⟩ := hN_cov x hxW hxn
    have hyW : y ∈ W := (hN_mem y hyN).1
    have hyn : ‖y‖ ≤ R := (hN_mem y hyN).2
    have hnet_y : |(1 / (m : ℝ)) * ∑ k : Fin m, G y (w k) - ∫ z, G y z ∂μ| ≤ ε / 3 := by
      by_contra hgt; push Not at hgt
      exact hwB (Or.inl (Set.mem_iUnion₂.mpr ⟨y, hyN, hgt.le⟩))
    have hcov_w : ∀ d : EuclideanSpace ℂ (Fin n),
        (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪d, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 := by
      have hok : (∀ d : EuclideanSpace ℂ (Fin n),
          |(1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪WithLp.toLp 2 (w k), d⟫_ℂ‖ ^ 2 - ‖d‖ ^ 2| ≤
            (1 / 2 : ℝ) * ‖d‖ ^ 2) ∧
          Submodule.span ℂ (Set.range fun k ↦ WithLp.toLp 2 (w k)) = ⊤ := by
        by_contra hnot; exact hwB (Or.inr (Or.inl hnot))
      intro d
      have h1 := (abs_le.mp (hok.1 d)).2
      have hsym : ∑ k : Fin m, ‖⟪d, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2 =
          ∑ k : Fin m, ‖⟪WithLp.toLp 2 (w k), d⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [norm_inner_symm]
      rw [hsym]; nlinarith [sq_nonneg ‖d‖]
    have h4_w : (1 / (m : ℝ)) * ∑ k : Fin m,
        (1 + ‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 ≤ 10 := by
      by_contra hnot; exact hwB (Or.inr (Or.inr hnot))
    have hemp_lip : |(1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) -
        (1 / (m : ℝ)) * ∑ k : Fin m, G y (w k)| ≤ 5 * L * δ_net :=
      empirical_lipschitz_avg_le hL.le hδ_net hm_pos hxy h4_w (hcov_w (x - y))
        (fun k ↦ hG_lip x hxW hxn y hyW hyn (w k))
    have hexp_lip : |∫ z, G x z ∂μ - ∫ z, G y z ∂μ| ≤ 3 * L * δ_net :=
      integral_lipschitz_sub_le hL.le hxy
        (hsubexp hm hu₀ (G x) (hG_meas x hxW hxn) (hG_bd x hxW hxn)).1
        (hsubexp hm hu₀ (G y) (hG_meas y hyW hyn) (hG_bd y hyW hyn)).1
        hE_int (hG_lip x hxW hxn y hyW hyn)
    have htri : |(1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) - ∫ z, G x z ∂μ| ≤
        |(1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) - (1 / (m : ℝ)) * ∑ k : Fin m, G y (w k)| +
        |(1 / (m : ℝ)) * ∑ k : Fin m, G y (w k) - ∫ z, G y z ∂μ| +
        |∫ z, G x z ∂μ - ∫ z, G y z ∂μ| := by
      have h1 := abs_add_le
        ((1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) - (1 / (m : ℝ)) * ∑ k : Fin m, G y (w k))
        ((1 / (m : ℝ)) * ∑ k : Fin m, G y (w k) - ∫ z, G y z ∂μ)
      have h2 := abs_sub
        ((1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) - ∫ z, G y z ∂μ)
        (∫ z, G x z ∂μ - ∫ z, G y z ∂μ)
      have heq1 : ((1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) -
          (1 / (m : ℝ)) * ∑ k : Fin m, G y (w k)) +
          ((1 / (m : ℝ)) * ∑ k : Fin m, G y (w k) - ∫ z, G y z ∂μ) =
          (1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) - ∫ z, G y z ∂μ := by ring
      have heq2 : ((1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) - ∫ z, G y z ∂μ) -
          (∫ z, G x z ∂μ - ∫ z, G y z ∂μ) =
          (1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) - ∫ z, G x z ∂μ := by ring
      rw [heq1] at h1; rw [heq2] at h2; linarith
    have hLδ : L * δ_net = ε / 24 := by dsimp [δ_net]; field_simp [hL.ne']
    linarith

/-- High-probability spectral quadratic-form concentration with failure probability at most `3 / m²`
at `m ≥ C n log n` (`n ≥ 2`). -/
theorem spectralInitMatrix_opNorm_concentration_prob_m {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
      ∀ {u₀ : EuclideanSpace ℂ (Fin n)}, ‖u₀‖ = 1 →
        1 - 3 / (m : ℝ) ^ 2 ≤
          (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
            {w : Fin m → Fin n → ℂ |
              ∀ y : EuclideanSpace ℂ (Fin n),
                |(1 / (m : ℝ)) * ∑ k : Fin m,
                    ‖⟪WithLp.toLp 2 (w k), u₀⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 -
                  (‖y‖ ^ 2 + ‖⟪u₀, y⟫_ℂ‖ ^ 2)| ≤ δ * ‖y‖ ^ 2} := by
  let δ' : ℝ := min δ 1; let ε : ℝ := δ' / 2
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one; have hε : 0 < ε := by positivity
  have hε2 : ε ≤ 2 := by have := min_le_right δ 1; dsimp [ε]; linarith
  obtain ⟨C₀, hC₀, hconc⟩ := pow4_net_concentration_pi (k_log := 1) (k_net := 2)
    le_rfl (by norm_num) (by norm_num) le_rfl (a₀ := 1) zero_le_one hε hε2
  refine ⟨max C₀ 486, by positivity, fun {n m} hn hm hC {u₀} hu₀ ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn := half_lt_log_of_two_le hn
  have hC₀m : C₀ * (n : ℝ) * Real.log n ^ (2 * 1 - 1) ≤ (m : ℝ) := by
    simpa using (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ 486)
      (Nat.cast_nonneg _)) (by linarith)).trans hC
  have h486m : 486 * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₀ 486)
      (Nat.cast_nonneg _)) (by linarith)).trans hC
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm243 : (243 : ℝ) ≤ m := by nlinarith
  have hlogm5 := five_lt_log_of_243_le hm243
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let τ : ℝ := max ((3 : ℝ) * Real.log m) 10
  have hτ_eq : τ = 3 * Real.log m := max_eq_left (by linarith)
  obtain ⟨N, hN_mem, hN_cov, hN_card⟩ :=
    exists_quarter_net_complex_submodule (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n)))
  let F : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ :=
    fun y z ↦ ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
  let mean : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 + ‖⟪u₀, y⟫_ℂ‖ ^ 2
  have hF_four (y : EuclideanSpace ℂ (Fin n)) : F y = fun z ↦
      (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₀, WithLp.toLp 2 z⟫_ℂ *
        ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪y, WithLp.toLp 2 z⟫_ℂ).re := funext fun z ↦ by
    dsimp only [F]; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hF_int (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : Integrable (F y) μ := by
    rw [hF_four]
    simpa only [RCLike.re_eq_complex_re] using
      (four_inner_properComplexGaussianMeasure u₀ u₀ y y).1.re
  have hF_mean (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : ∫ z, F y z ∂μ = mean y := by
    rw [hF_four]
    have hre : ∫ z : Fin n → ℂ, (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₀, WithLp.toLp 2 z⟫_ℂ *
        ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪y, WithLp.toLp 2 z⟫_ℂ).re ∂μ =
        (⟪u₀, u₀⟫_ℂ * ⟪y, y⟫_ℂ + ⟪u₀, y⟫_ℂ * ⟪y, u₀⟫_ℂ).re := by
      simpa only [RCLike.re_eq_complex_re,
        (four_inner_properComplexGaussianMeasure u₀ u₀ y y).2] using
        integral_re (four_inner_properComplexGaussianMeasure u₀ u₀ y y).1
    rw [hre]
    have h1 : ⟪u₀, u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀]; simp
    have h2 : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
    have h3 : ⟪u₀, y⟫_ℂ * ⟪y, u₀⟫_ℂ = ((‖⟪u₀, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← inner_conj_symm y u₀]
      rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    rw [h1, one_mul, h2, h3]
    simp only [mean, Complex.add_re, Complex.ofReal_re]
  have hmean_bd (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N) : |mean y| ≤ 4 := by
    have hyn := (hN_mem y hy).2
    have hcs : ‖⟪u₀, y⟫_ℂ‖ ≤ 1 :=
      (norm_inner_le_norm (𝕜 := ℂ) u₀ y).trans (by rw [hu₀, one_mul]; exact hyn)
    rw [abs_of_nonneg (by positivity)]; dsimp [mean]
    nlinarith [norm_nonneg y, norm_nonneg ⟪u₀, y⟫_ℂ]
  have hF_sq (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) (z : Fin n → ℂ) :
      (F y z) ^ 2 ≤ 1 * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
        (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) := by
    dsimp only [F]; nlinarith [sq_nonneg ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 -
      (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2)]
  have hF_trunc (τ' : ℝ) (_ : 10 ≤ τ') (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N)
      (z : Fin n → ℂ) (hz : ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ') :
      |F y z| ≤ τ' ^ 1 * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
    dsimp only [F]; rw [abs_of_nonneg (by positivity), pow_one]
    nlinarith [sq_nonneg ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖]
  let E_trunc : Set (Fin m → Fin n → ℂ) :=
    {w : Fin m → Fin n → ℂ | ∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ}
  have hnet_fail := hconc hn hm hC₀m hu₀ (fun y hy ↦ (hN_mem y hy).2) hN_card F mean
    hF_int hF_mean hmean_bd hF_sq hF_trunc
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hnet_fail
  have htrunc_fail : P.real E_truncᶜ ≤ 1 / (m : ℝ) ^ 2 := by
    refine (measureReal_exists_norm_inner_sq_gt_le hu₀ (by linarith)).trans_eq ?_
    rw [hτ_eq, show -(3 * Real.log m) = ((3 : ℕ) : ℝ) * (-Real.log m) by norm_num,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hm_pos]
    field_simp [hm_pos.ne']
  let B : Set (Fin m → Fin n → ℂ) :=
    E_truncᶜ ∪ {w : Fin m → Fin n → ℂ | w ∈ E_trunc ∧
      ∃ y ∈ N, ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|}
  have hB_fail : P.real B ≤ 3 / (m : ℝ) ^ 2 := by
    calc P.real B ≤ P.real E_truncᶜ + P.real
          {w : Fin m → Fin n → ℂ | w ∈ E_trunc ∧
            ∃ y ∈ N, ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|} :=
          measureReal_union_le _ _
      _ ≤ 1 / (m : ℝ) ^ 2 + 2 / (m : ℝ) ^ 2 := add_le_add htrunc_fail hnet_fail
      _ = 3 / (m : ℝ) ^ 2 := by ring
  refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hB_fail
  by_cases hwB : w ∈ B
  · exact Or.inr hwB
  · left
    have hw_net : ∀ y ∈ N, |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y| ≤ ε := by
      intro y hy; by_contra hgt; push Not at hgt
      by_cases hEt : w ∈ E_trunc
      · exact hwB (Or.inr ⟨hEt, y, hy, hgt.le⟩)
      · exact hwB (Or.inl hEt)
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
    let Q (a b : EuclideanSpace ℂ (Fin n)) : ℝ :=
      (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, u₀⟫_ℂ‖ ^ 2 * (star ⟪v k, a⟫_ℂ * ⟪v k, b⟫_ℂ).re -
        ((⟪a, b⟫_ℂ).re + (star ⟪u₀, a⟫_ℂ * ⟪u₀, b⟫_ℂ).re)
    have hQ_eval (x : EuclideanSpace ℂ (Fin n)) :
        Q x x = (1 / (m : ℝ)) * ∑ k : Fin m,
          ‖⟪v k, u₀⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 - (‖x‖ ^ 2 + ‖⟪u₀, x⟫_ℂ‖ ^ 2) := by
      dsimp only [Q]
      have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [hxx, re_star_mul_self_eq_norm_sq]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [re_star_mul_self_eq_norm_sq]
    have hQ_symm (a b : EuclideanSpace ℂ (Fin n)) : Q a b = Q b a := by
      dsimp only [Q]; rw [re_inner_symm a b, re_star_mul_symm ⟪u₀, a⟫_ℂ ⟪u₀, b⟫_ℂ]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [re_star_mul_symm]
    have hQ_smul (r : ℝ) (a b : EuclideanSpace ℂ (Fin n)) :
        Q (r • a) b = r * Q a b ∧ Q a (r • b) = r * Q a b := by
      have hR (a b : EuclideanSpace ℂ (Fin n)) : Q a (r • b) = r * Q a b := by
        dsimp only [Q]
        simp only [real_smul_euclidean, inner_smul_right, re_star_mul_ofReal_mul,
          Complex.re_ofReal_mul]
        have hsum : ∑ k : Fin m, ‖⟪v k, u₀⟫_ℂ‖ ^ 2 * (r * (star ⟪v k, a⟫_ℂ * ⟪v k, b⟫_ℂ).re) =
            r * ∑ k : Fin m, ‖⟪v k, u₀⟫_ℂ‖ ^ 2 * (star ⟪v k, a⟫_ℂ * ⟪v k, b⟫_ℂ).re := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum]; ring
      exact ⟨by rw [hQ_symm, hR, hQ_symm], hR a b⟩
    have hQ_add (a b c : EuclideanSpace ℂ (Fin n)) : Q (a + b) c = Q a c + Q b c := by
      dsimp only [Q]
      simp only [inner_add_right, star_add, add_mul, Complex.add_re, mul_add,
        Finset.sum_add_distrib, inner_add_left]
      ring
    have hQ_sub (a b c : EuclideanSpace ℂ (Fin n)) : Q (a - b) c = Q a c - Q b c := by
      dsimp only [Q]
      simp only [inner_sub_right, star_sub, sub_mul, Complex.sub_re, mul_sub,
        Finset.sum_sub_distrib, inner_sub_left]
      ring
    have hQ_unit : ∀ x ∈ (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n))),
        ‖x‖ ≤ 1 → |Q x x| ≤ 2 * ε :=
      abs_symmBilin_le_two_mul_of_quarter_net hN_mem (fun x hx hxn ↦ hN_cov x hx hxn)
        (by fun_prop) (by simp [Q])
        (fun u d ↦ by
          rw [hQ_sub, hQ_symm d (u - d), hQ_sub, hQ_symm u d]; ring)
        (fun a c ↦ by
          have h1 : Q (a + c) (a + c) = Q a a + 2 * Q a c + Q c c := by
            rw [hQ_add, hQ_symm a (a + c), hQ_add, hQ_symm c (a + c), hQ_add, hQ_symm c a]; ring
          have h2 : Q (a - c) (a - c) = Q a a - 2 * Q a c + Q c c := by
            rw [hQ_sub, hQ_symm a (a - c), hQ_sub, hQ_symm c (a - c), hQ_sub, hQ_symm c a]; ring
          rw [h1, h2]; ring)
        hQ_smul
        (fun y hy ↦ by
          rw [hQ_eval]
          have heq : ∑ k : Fin m, ‖⟪v k, u₀⟫_ℂ‖ ^ 2 * ‖⟪v k, y⟫_ℂ‖ ^ 2 =
              ∑ k : Fin m, F y (w k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp [v, F]; rw [norm_inner_symm (WithLp.toLp 2 (w k)) u₀,
                norm_inner_symm (WithLp.toLp 2 (w k)) y]
          rw [heq]; exact hw_net y hy)
    intro y
    rw [← hQ_eval]
    exact abs_quad_le_mul_norm_sq (by simp [Q]) hQ_smul
      (fun x hx ↦ (hQ_unit x Submodule.mem_top hx).trans
        (by dsimp [ε, δ']; linarith [min_le_left δ 1]))
      y

end PaperLib.Optimization
