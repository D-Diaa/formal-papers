module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Resampling.PermutationLimit.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Empirical Permutation CDF Convergence (Lehmann–Romano Thm. 15.2.5)

This module proves the asymptotic Gaussian convergence in probability of the two-sample
difference-in-means empirical permutation cumulative distribution function under equal group means
`μ₁ = μ₀` and nondegenerate variance `0 < σ₁² + σ₀²`:

1. **Pointwise convergence in probability
   (`ProbabilityTheory.tendstoInMeasure_permCdf_twoSampleDiffInMeans`)**:
   Using a paired-permutation bivariate characteristic-function argument on
   `EuclideanSpace ℝ (Fin 2)` together with conditional variance/covariance `L²` concentration,
   Lévy's continuity theorem, Portmanteau at the continuity rectangle `(-∞, b]²`, and Chebyshev's
   inequality,
   `(uniformOn Set.univ).real {π | √(N k) * twoSampleDiffInMeans (m k) (n k) π (fun i ↦ Y k i ω)`
   `≤ b}` converges in `P k`-probability to
   `cdf (gaussianReal 0 (Real.toNNReal (σ₁² / p₀ + σ₀² / p₁))) b`.
2. **Uniform Kolmogorov convergence in probability
   (`ProbabilityTheory.tendsto_measureReal_kolmogorovCdfDist_twoSamplePermCdf`)**:
   Upgrades pointwise convergence in probability to uniform convergence in Kolmogorov supremum
   distance via Pólya's finite-grid bound (`ProbabilityTheory.exists_kolmogorovCdfDist_grid_bound`).

## Main declarations

* `ProbabilityTheory.tendstoInMeasure_permCdf_twoSampleDiffInMeans`.
* `ProbabilityTheory.tendsto_measureReal_kolmogorovCdfDist_twoSamplePermCdf`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section PermCdfConvergence

private lemma tendsto_tail_integral_sq' {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Z : Ω₀ → ℝ} (hZ : MemLp Z 2 P₀) :
    Tendsto (fun M : ℝ ↦ ∫ ω in {ω | M < |Z ω|}, Z ω ^ 2 ∂P₀) atTop (𝓝 0) := by
  let μ₀ : Measure ℝ := P₀.map Z
  have hsq_μ₀ : Integrable (fun x : ℝ ↦ x ^ 2) μ₀ :=
    (integrable_map_measure (by fun_prop) hZ.aemeasurable).mpr hZ.integrable_sq
  have hnat : Tendsto (fun M : ℕ ↦ ∫ ω in {ω | (M : ℝ) < |Z ω|}, Z ω ^ 2 ∂P₀) atTop (𝓝 0) := by
    rw [show (fun M : ℕ ↦ ∫ ω in {ω | (M : ℝ) < |Z ω|}, Z ω ^ 2 ∂P₀) =
        fun M : ℕ ↦ ∫ x, {y : ℝ | (M : ℝ) < |y|}.indicator (fun y ↦ y ^ 2) x ∂μ₀ from
      funext fun M ↦ by
        change ∫ ω in Z ⁻¹' {y : ℝ | (M : ℝ) < |y|}, Z ω ^ 2 ∂P₀ = _
        rw [← setIntegral_map (isOpen_lt continuous_const continuous_abs).measurableSet
            (continuous_pow 2).aestronglyMeasurable hZ.aemeasurable,
          ← integral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet]]
    simpa [integral_zero] using tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ x ^ 2)
      (fun M : ℕ ↦ ((continuous_pow 2).aestronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_abs).measurableSet)) hsq_μ₀
      (fun M ↦ .of_forall fun x ↦ by
        by_cases hx : (M : ℝ) < |x|
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg x)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact sq_nonneg x)
      (.of_forall fun x ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr' <|
        (eventually_gt_atTop ⌊|x|⌋₊).mono fun M hM ↦ by
          have h1 : (⌊|x|⌋₊ : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt hM
          exact (Set.indicator_of_notMem (f := fun y : ℝ ↦ y ^ 2)
            (not_lt.mpr ((Nat.lt_floor_add_one |x|).le.trans h1))).symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnat.comp tendsto_nat_floor_atTop) (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  exact (eventually_ge_atTop (0 : ℝ)).mono fun M hM ↦
    setIntegral_mono_set hZ.integrable_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun _ hω ↦ (Nat.floor_le hM).trans_lt hω)

private lemma tendsto_inv_div_atTop' {m : ℕ → ℕ} {N : ℕ → ℝ} {p : ℝ}
    (hp : 0 < p) (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p)) :
    Tendsto (fun k ↦ N k / (m k : ℝ)) atTop (𝓝 p⁻¹) :=
  ((tendsto_inv₀ hp.ne').comp hm_lim).congr fun _ ↦ by simp [inv_div]

private lemma tendsto_sqrt_div_atTop_zero' {m : ℕ → ℕ} {N : ℕ → ℝ} {p : ℝ}
    (hN_top : Tendsto N atTop atTop) (hp : 0 < p)
    (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p)) :
    Tendsto (fun k ↦ √(N k) / (m k : ℝ)) atTop (𝓝 0) := by
  have hm_top : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop :=
    (hm_lim.pos_mul_atTop hp hN_top).congr' <| (hN_top.eventually_gt_atTop 0).mono fun _ hk ↦
      div_mul_cancel₀ _ hk.ne'
  have hdiv : Tendsto (fun k ↦ √(N k / (m k : ℝ)) / √(m k : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using
      ((Real.continuous_sqrt.tendsto p⁻¹).comp (tendsto_inv_div_atTop' hp hm_lim)).mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hm_top))
  refine hdiv.congr' ?_
  filter_upwards [hN_top.eventually_gt_atTop 0, hm_top.eventually_gt_atTop 0] with k hNk hmk
  rw [Real.sqrt_div hNk.le, div_div, ← Real.sqrt_mul hmk.le, Real.sqrt_mul_self hmk.le]

private lemma norm_cexp_neg_half_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Complex.exp (-((a : ℂ) / 2)) - Complex.exp (-((b : ℂ) / 2))‖ ≤ |a - b| / 2 := by
  have hcast (x : ℝ) : Complex.exp (-((x : ℂ) / 2)) = ((Real.exp (-x / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_div]
  rw [hcast, hcast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
    abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab),
    show Real.exp (-a / 2) - Real.exp (-b / 2) =
      Real.exp (-a / 2) * (1 - Real.exp (-(b - a) / 2)) by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  nlinarith [Real.exp_pos (-a / 2), Real.exp_le_one_iff.mpr (show -a / 2 ≤ 0 by linarith),
    Real.add_one_le_exp (-(b - a) / 2), sub_nonneg.mpr hab]

private noncomputable def permCondVar (m n : ℕ) (N σ₁ σ₀ : ℝ)
    (π : Equiv.Perm (Fin (m + n))) : ℝ :=
  N * ∑ i : Fin (m + n), twoSampleDiffWeight m n π i ^ 2 * (if i.val < m then σ₁ ^ 2 else σ₀ ^ 2)

private noncomputable def permCondCov (m n : ℕ) (N σ₁ σ₀ : ℝ)
    (π π' : Equiv.Perm (Fin (m + n))) : ℝ :=
  N * ∑ i : Fin (m + n),
    twoSampleDiffWeight m n π i * twoSampleDiffWeight m n π' i *
      (if i.val < m then σ₁ ^ 2 else σ₀ ^ 2)

private lemma permCondVar_sub_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (N σ₁ σ₀ : ℝ)
    (π : Equiv.Perm (Fin (m + n))) :
    permCondVar m n N σ₁ σ₀ π - ((N / (n : ℝ)) * σ₁ ^ 2 + (N / (m : ℝ)) * σ₀ ^ 2) =
      N * (σ₁ ^ 2 - σ₀ ^ 2) * ((m : ℝ)⁻¹ ^ 2 - (n : ℝ)⁻¹ ^ 2) *
        (∑ i : Fin m, (if (π (Fin.castAdd n i)).val < m then (1 : ℝ) else 0) -
          (m : ℝ) ^ 2 / ((m : ℝ) + (n : ℝ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmn_ne : (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
  have hsum_all := sum_twoSampleDiffWeight_sq m n π
  rw [Fin.sum_univ_add] at hsum_all
  have hsplit : ∑ i : Fin (m + n),
      twoSampleDiffWeight m n π i ^ 2 * (if i.val < m then σ₁ ^ 2 else σ₀ ^ 2) =
      σ₀ ^ 2 * ((m : ℝ)⁻¹ + (n : ℝ)⁻¹) + (σ₁ ^ 2 - σ₀ ^ 2) *
        ((m : ℝ) * (n : ℝ)⁻¹ ^ 2 + ((m : ℝ)⁻¹ ^ 2 - (n : ℝ)⁻¹ ^ 2) *
          ∑ i : Fin m, (if (π (Fin.castAdd n i)).val < m then (1 : ℝ) else 0)) := by
    rw [Fin.sum_univ_add]
    have h1 : ∑ x : Fin m, twoSampleDiffWeight m n π (Fin.castAdd n x) ^ 2 *
        (if (Fin.castAdd n x).val < m then σ₁ ^ 2 else σ₀ ^ 2) =
        σ₁ ^ 2 * ∑ x : Fin m, twoSampleDiffWeight m n π (Fin.castAdd n x) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by simp [x.isLt]; ring
    have h0 : ∑ x : Fin n, twoSampleDiffWeight m n π (Fin.natAdd m x) ^ 2 *
        (if (Fin.natAdd m x).val < m then σ₁ ^ 2 else σ₀ ^ 2) =
        σ₀ ^ 2 * ∑ x : Fin n, twoSampleDiffWeight m n π (Fin.natAdd m x) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by simp; ring
    rw [h1, h0, show σ₁ ^ 2 * ∑ x : Fin m, twoSampleDiffWeight m n π (Fin.castAdd n x) ^ 2 +
        σ₀ ^ 2 * ∑ x : Fin n, twoSampleDiffWeight m n π (Fin.natAdd m x) ^ 2 =
        σ₀ ^ 2 * (∑ x : Fin m, twoSampleDiffWeight m n π (Fin.castAdd n x) ^ 2 +
          ∑ x : Fin n, twoSampleDiffWeight m n π (Fin.natAdd m x) ^ 2) +
          (σ₁ ^ 2 - σ₀ ^ 2) * ∑ x : Fin m, twoSampleDiffWeight m n π (Fin.castAdd n x) ^ 2 by ring,
      hsum_all]
    congr 2; simp_rw [twoSampleDiffWeight_sq_eq, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  dsimp only [permCondVar]; rw [hsplit]; field_simp [hm_ne, hn_ne, hmn_ne]; ring

private lemma tendsto_permCondVar_l2 {m n : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) (hn : ∀ k, 1 ≤ n k)
    {N : ℕ → ℝ} (hN : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop)
    {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p₁))
    (hn_lim : Tendsto (fun k ↦ (n k : ℝ) / N k) atTop (𝓝 p₀)) (σ₁ σ₀ : ℝ) :
    Tendsto (fun k ↦ (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (m k + n k)),
          (permCondVar (m k) (n k) (N k) σ₁ σ₀ π -
            ((N k / (n k : ℝ)) * σ₁ ^ 2 + (N k / (m k : ℝ)) * σ₀ ^ 2)) ^ 2)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun k ↦ (N k * (σ₁ ^ 2 - σ₀ ^ 2) *
      ((m k : ℝ)⁻¹ ^ 2 - (n k : ℝ)⁻¹ ^ 2)) ^ 2 * (m k : ℝ)) atTop (𝓝 0) := by
    rw [show (fun k ↦ (N k * (σ₁ ^ 2 - σ₀ ^ 2) * ((m k : ℝ)⁻¹ ^ 2 - (n k : ℝ)⁻¹ ^ 2)) ^ 2 *
          (m k : ℝ)) =
        fun k ↦ (σ₁ ^ 2 - σ₀ ^ 2) ^ 2 * ((N k / (m k : ℝ)) ^ 3 *
          (1 - (((m k : ℝ) / N k) / ((n k : ℝ) / N k)) ^ 2) ^ 2) * (N k)⁻¹ from funext fun k ↦ by
        have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm k; omega)
        have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn k; omega)
        field_simp [hm_ne, hn_ne, (hN k).ne']]
    simpa only [mul_zero, Function.comp_def, Pi.div_apply] using
      (tendsto_const_nhds.mul (((tendsto_inv_div_atTop' hp₁ hm_lim).pow 3).mul
        ((tendsto_const_nhds.sub ((hm_lim.div hn_lim hp₀.ne').pow 2)).pow 2))).mul
        (tendsto_inv_atTop_zero.comp hN_top)
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun k ↦ ?_) hlim
  have hbd := mul_le_mul_of_nonneg_left (sum_perm_blockOverlap_sq_le (hm k) (hn k))
    (sq_nonneg (N k * (σ₁ ^ 2 - σ₀ ^ 2) * ((m k : ℝ)⁻¹ ^ 2 - (n k : ℝ)⁻¹ ^ 2)))
  rw [show (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (m k + n k)),
          (permCondVar (m k) (n k) (N k) σ₁ σ₀ π -
            ((N k / (n k : ℝ)) * σ₁ ^ 2 + (N k / (m k : ℝ)) * σ₀ ^ 2)) ^ 2 =
      (N k * (σ₁ ^ 2 - σ₀ ^ 2) * ((m k : ℝ)⁻¹ ^ 2 - (n k : ℝ)⁻¹ ^ 2)) ^ 2 *
        ((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin (m k + n k)),
            (∑ i : Fin (m k), (if (π (Fin.castAdd (n k) i)).val < m k then (1 : ℝ) else 0) -
              (m k : ℝ) ^ 2 / ((m k : ℝ) + (n k : ℝ))) ^ 2) by
    simp_rw [permCondVar_sub_eq (hm k) (hn k), mul_pow, ← Finset.mul_sum]; ring]
  exact hbd

private lemma sum_swap4 {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    ∑ a : α, ∑ b : α, ∑ c : β, ∑ d : β, f a b c d =
      ∑ c : β, ∑ d : β, ∑ a : α, ∑ b : α, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma tendsto_permCondCov_l2 {m n : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) (hn : ∀ k, 1 ≤ n k)
    {N : ℕ → ℝ} (hN : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop)
    {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p₁))
    (hn_lim : Tendsto (fun k ↦ (n k : ℝ) / N k) atTop (𝓝 p₀)) (σ₁ σ₀ : ℝ) :
    Tendsto (fun k ↦ (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
        ∑ π : Equiv.Perm (Fin (m k + n k)), ∑ π' : Equiv.Perm (Fin (m k + n k)),
          permCondCov (m k) (n k) (N k) σ₁ σ₀ π π' ^ 2)
      atTop (𝓝 0) := by
  let Mσ : ℝ := max (σ₁ ^ 2) (σ₀ ^ 2)
  have hMσ_nn : 0 ≤ Mσ := le_max_of_le_left (sq_nonneg _)
  have hlim_bd : Tendsto (fun k ↦ (2 * Mσ ^ 2) * ((N k / (m k : ℝ)) ^ 2 *
      (N k / (n k : ℝ)) ^ 2 * ((m k : ℝ) / N k + (n k : ℝ) / N k)) * (N k)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds.mul ((((tendsto_inv_div_atTop' hp₁ hm_lim).pow 2).mul
        ((tendsto_inv_div_atTop' hp₀ hn_lim).pow 2)).mul (hm_lim.add hn_lim))).mul
        (tendsto_inv_atTop_zero.comp hN_top)
  refine squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun k ↦ ?_)
    hlim_bd
  let v : Fin (m k + n k) → ℝ := fun i ↦ if i.val < m k then σ₁ ^ 2 else σ₀ ^ 2
  have hv_nn (i : Fin (m k + n k)) : 0 ≤ v i := by dsimp only [v]; split_ifs <;> exact sq_nonneg _
  have hv_le (i : Fin (m k + n k)) : v i ≤ Mσ := by
    dsimp only [v]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hterm (π π' : Equiv.Perm (Fin (m k + n k))) :
      permCondCov (m k) (n k) (N k) σ₁ σ₀ π π' ^ 2 =
        (N k) ^ 2 * ∑ i, ∑ j,
          (twoSampleDiffWeight (m k) (n k) π i * twoSampleDiffWeight (m k) (n k) π j) *
          (twoSampleDiffWeight (m k) (n k) π' i * twoSampleDiffWeight (m k)
            (n k) π' j) * v i * v j := by
    dsimp only [permCondCov, v]; rw [mul_pow, sq (∑ i, _), Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [show (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
        ∑ π, ∑ π', permCondCov (m k) (n k) (N k) σ₁ σ₀ π π' ^ 2 =
        (N k) ^ 2 * ∑ i, ∑ j, ((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
          ∑ π, twoSampleDiffWeight (m k) (n k) π i *
            twoSampleDiffWeight (m k) (n k) π j) ^ 2 * v i * v j from by
    simp_rw [hterm, ← Finset.mul_sum]
    rw [mul_left_comm _ (N k ^ 2), sum_swap4, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let s : ℝ := ∑ π : Equiv.Perm (Fin (m k + n k)),
      twoSampleDiffWeight (m k) (n k) π i * twoSampleDiffWeight (m k) (n k) π j
    have hsum_ij : (∑ π : Equiv.Perm (Fin (m k + n k)),
        ∑ π' : Equiv.Perm (Fin (m k + n k)),
          twoSampleDiffWeight (m k) (n k) π i * twoSampleDiffWeight (m k) (n k) π j *
            (twoSampleDiffWeight (m k) (n k) π' i * twoSampleDiffWeight (m k)
              (n k) π' j) * v i * v j) =
        s ^ 2 * v i * v j := by
      have h1 (π : Equiv.Perm (Fin (m k + n k))) :
          (∑ π' : Equiv.Perm (Fin (m k + n k)),
            twoSampleDiffWeight (m k) (n k) π i * twoSampleDiffWeight (m k) (n k) π j *
              (twoSampleDiffWeight (m k) (n k) π' i * twoSampleDiffWeight (m k)
                (n k) π' j) * v i * v j) =
          (twoSampleDiffWeight (m k) (n k) π i * twoSampleDiffWeight (m k)
            (n k) π j) * s * v i * v j := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun π _ ↦ h1 π, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.sum_mul]
      dsimp only [s]; ring
    rw [hsum_ij]; ring]
  have hsub_ge : (1 : ℝ) ≤ (m k : ℝ) + (n k : ℝ) - 1 := by
    have := hm k; have := hn k
    have : (2 : ℝ) ≤ (m k : ℝ) + (n k : ℝ) := by exact_mod_cast (by omega : 2 ≤ m k + n k)
    linarith
  have hsplit : ∑ i : Fin (m k + n k), ∑ j : Fin (m k + n k),
      ((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
        ∑ π, twoSampleDiffWeight (m k) (n k) π i * twoSampleDiffWeight (m k)
          (n k) π j) ^ 2 * v i * v j ≤
      2 * (((m k : ℝ) * (n k : ℝ))⁻¹) ^ 2 * ((m k + n k : ℕ) : ℝ) * Mσ ^ 2 := by
    calc ∑ i : Fin (m k + n k), ∑ j : Fin (m k + n k),
        ((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
          ∑ π, twoSampleDiffWeight (m k) (n k) π i * twoSampleDiffWeight (m k)
            (n k) π j) ^ 2 * v i * v j
        ≤ ∑ _i : Fin (m k + n k), 2 * (((m k : ℝ) * (n k : ℝ))⁻¹) ^ 2 * Mσ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hd : ((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
                ∑ π, twoSampleDiffWeight (m k) (n k) π i * twoSampleDiffWeight (m k)
                  (n k) π i) ^ 2 *
                  v i * v i ≤ (((m k : ℝ) * (n k : ℝ))⁻¹) ^ 2 * Mσ ^ 2 := by
            simp_rw [← sq]; rw [sum_perm_twoSampleDiffWeight_sq (hm k) (hn k) i, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul (hv_le i) (hv_le i) (hv_nn i) hMσ_nn).trans_eq (sq Mσ).symm)
              (sq_nonneg _)
          have hoff : ∑ j ∈ Finset.univ.erase i,
              ((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
                ∑ π, twoSampleDiffWeight (m k) (n k) π i * twoSampleDiffWeight (m k)
                  (n k) π j) ^ 2 *
                  v i * v j ≤ (((m k : ℝ) * (n k : ℝ))⁻¹) ^ 2 * Mσ ^ 2 := by
            have hsub_cast : ((m k + n k - 1 : ℕ) : ℝ) = (m k : ℝ) + (n k : ℝ) - 1 := by
              have := hm k; have := hn k; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
            calc ∑ j ∈ Finset.univ.erase i, _
                ≤ ∑ _j ∈ Finset.univ.erase i,
                    (((m k : ℝ) * (n k : ℝ) * ((m k : ℝ) + (n k : ℝ) - 1))⁻¹) ^ 2 * Mσ ^ 2 :=
                  Finset.sum_le_sum fun j hj ↦ by
                    rw [sum_perm_twoSampleDiffWeight_mul (hm k) (hn k)
                      (Finset.mem_erase.mp hj).1.symm,
                      neg_sq, mul_assoc]
                    exact mul_le_mul_of_nonneg_left
                      ((mul_le_mul (hv_le i) (hv_le j) (hv_nn j) hMσ_nn).trans_eq (sq Mσ).symm)
                      (sq_nonneg _)
              _ = ((((m k : ℝ) * (n k : ℝ))⁻¹) ^ 2 * Mσ ^ 2) *
                    ((m k : ℝ) + (n k : ℝ) - 1)⁻¹ := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsub_cast, mul_inv, mul_pow,
                    inv_pow, sq]
                  field_simp [(by linarith : (m k : ℝ) + (n k : ℝ) - 1 ≠ 0)]
              _ ≤ (((m k : ℝ) * (n k : ℝ))⁻¹) ^ 2 * Mσ ^ 2 :=
                  mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hsub_ge)
          exact (add_le_add hd hoff).trans_eq (by ring)
      _ = 2 * (((m k : ℝ) * (n k : ℝ))⁻¹) ^ 2 * ((m k + n k : ℕ) : ℝ) * Mσ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine (mul_le_mul_of_nonneg_left hsplit (sq_nonneg _)).trans_eq ?_
  have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm k; omega)
  have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn k; omega)
  push_cast; field_simp [hm_ne, hn_ne, (hN k).ne']

private lemma l1_avg_le_sqrt_l2_avg {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ≤ √((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, f x ^ 2) := by
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ))
    (fun x ↦ |f x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hc),
    show ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, f x ^ 2) * (Fintype.card ι : ℝ) ^ 2 =
      (Fintype.card ι : ℝ) * ∑ x : ι, f x ^ 2 by field_simp [hc.ne']]
  simpa only [sq] using hcs

private lemma setIntegral_sq_mul_le {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} {Z' : Ω → ℝ} {Z : Ω₀ → ℝ} (hZ : MemLp Z 2 P₀)
    (hid : IdentDistrib Z' Z P P₀) {a B η : ℝ} (haB : |a| ≤ B) (hη : 0 < η) :
    ∫ ω in {ω | η < |a * Z' ω|}, (a * Z' ω) ^ 2 ∂P ≤
      a ^ 2 * ∫ ω in {ω | η / B < |Z ω|}, Z ω ^ 2 ∂P₀ := by
  by_cases ha : a = 0
  · subst ha; simp
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have hB_meas : MeasurableSet {x : ℝ | η / |a| < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have hL : ∫ x in {x : ℝ | η / |a| < |x|}, x ^ 2 ∂P.map Z' =
        ∫ ω in Z' ⁻¹' {x : ℝ | η / |a| < |x|}, Z' ω ^ 2 ∂P :=
      setIntegral_map hB_meas (continuous_pow 2).aestronglyMeasurable hid.aemeasurable_fst
    have hR : ∫ x in {x : ℝ | η / |a| < |x|}, x ^ 2 ∂P₀.map Z =
        ∫ ω in Z ⁻¹' {x : ℝ | η / |a| < |x|}, Z ω ^ 2 ∂P₀ :=
      setIntegral_map hB_meas (continuous_pow 2).aestronglyMeasurable hid.aemeasurable_snd
    rw [show {ω : Ω | η < |a * Z' ω|} = Z' ⁻¹' {x : ℝ | η / |a| < |x|} from
      Set.ext fun ω ↦ by simp [abs_mul, div_lt_iff₀' ha_pos]]
    simp_rw [mul_pow, integral_const_mul]; rw [← hL, hid.map_eq, hR]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hZ.integrable_sq.integrableOn
      (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun ω (hω : η / |a| < |Z ω|) ↦
        lt_of_le_of_lt (div_le_div_of_nonneg_left hη.le ha_pos haB) hω)) (sq_nonneg _)

private lemma quad_weight_sum_eq {m n : ℕ} (N σ₁ σ₀ t₁ t₂ : ℝ) (π π' : Equiv.Perm (Fin (m + n))) :
    t₁ ^ 2 * permCondVar m n N σ₁ σ₀ π + t₂ ^ 2 * permCondVar m n N σ₁ σ₀ π' +
        2 * t₁ * t₂ * permCondCov m n N σ₁ σ₀ π π' =
      N * ∑ i : Fin (m + n),
        (t₁ * twoSampleDiffWeight m n π i + t₂ * twoSampleDiffWeight m n π' i) ^ 2 *
          (if i.val < m then σ₁ ^ 2 else σ₀ ^ 2) := by
  dsimp only [permCondVar, permCondCov]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma measurable_finset_sum_fun {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma measurable_permScaledDiff {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (N : ℝ) {Z' : Fin (m + n) → Ω → ℝ}
    (hZ' : ∀ i, Measurable (Z' i)) (π : Equiv.Perm (Fin (m + n))) :
    Measurable fun ω ↦ √N * twoSampleDiffInMeans m n π (fun i ↦ Z' i ω) := by
  rw [show (fun ω ↦ √N * twoSampleDiffInMeans m n π (fun i ↦ Z' i ω)) =
      fun ω ↦ √N * ∑ i, twoSampleDiffWeight m n π i * Z' i ω from
    funext fun ω ↦ by rw [twoSampleDiffInMeans_eq_sum_mul]]
  exact (measurable_finset_sum_fun Finset.univ (fun i ω ↦ twoSampleDiffWeight m n π i * Z' i ω)
    fun i _ ↦ (hZ' i).const_mul _).const_mul _

private lemma measurable_prod_sum_pairVec {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [Fintype ι] (w : α → ι → ℝ) (hw : ∀ i, Measurable (fun a ↦ w a i)) (c : ℝ)
    {Z' : ι → Ω → ℝ} (hZ' : ∀ i, Measurable (Z' i)) :
    Measurable fun p : (α × α) × Ω ↦
      (WithLp.toLp 2 ![c * ∑ i : ι, w p.1.1 i * Z' i p.2,
        c * ∑ i : ι, w p.1.2 i * Z' i p.2] : EuclideanSpace ℝ (Fin 2)) := by
  have hprod : Measurable fun q : α × Ω ↦ c * ∑ i : ι, w q.1 i * Z' i q.2 :=
    (measurable_finset_sum_fun Finset.univ
      (fun i (q : α × Ω) ↦ w q.1 i * Z' i q.2)
      fun i _ ↦ ((hw i).comp measurable_fst).mul ((hZ' i).comp measurable_snd)).const_mul c
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp <|
    measurable_pi_iff.mpr fun j ↦ by
      fin_cases j
      · exact hprod.comp (measurable_fst.fst.prodMk measurable_snd)
      · exact hprod.comp (measurable_fst.snd.prodMk measurable_snd)

private lemma measurable_permPairVec {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin (m + n)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m + n)))]
    (N : ℝ) {Z' : Fin (m + n) → Ω → ℝ} (hZ' : ∀ i, Measurable (Z' i)) :
    Measurable fun p : (Equiv.Perm (Fin (m + n)) × Equiv.Perm (Fin (m + n))) × Ω ↦
      (WithLp.toLp 2 ![√N * twoSampleDiffInMeans m n p.1.1 (fun i ↦ Z' i p.2),
        √N * twoSampleDiffInMeans m n p.1.2 (fun i ↦ Z' i p.2)] : EuclideanSpace ℝ (Fin 2)) := by
  rw [show (fun p : (Equiv.Perm (Fin (m + n)) × Equiv.Perm (Fin (m + n))) × Ω ↦
        (WithLp.toLp 2 ![√N * twoSampleDiffInMeans m n p.1.1 (fun i ↦ Z' i p.2),
          √N * twoSampleDiffInMeans m n p.1.2 (fun i ↦ Z' i p.2)] :
          EuclideanSpace ℝ (Fin 2))) =
      fun p ↦ (WithLp.toLp 2 ![√N * ∑ i, twoSampleDiffWeight m n p.1.1 i * Z' i p.2,
        √N * ∑ i, twoSampleDiffWeight m n p.1.2 i * Z' i p.2] : EuclideanSpace ℝ (Fin 2)) from
    funext fun p ↦ by simp only [twoSampleDiffInMeans_eq_sum_mul]]
  exact measurable_prod_sum_pairVec (twoSampleDiffWeight m n) (fun i ↦ measurable_of_finite _)
    (√N) hZ'

private lemma norm_charFun_permPair_term_le {Ω Ω₁ Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {P₁ : Measure Ω₁} {P₀ : Measure Ω₀} {m n : ℕ} (N : ℝ) (hN : 0 < N)
    {Z' : Fin (m + n) → Ω → ℝ} {Z₁ : Ω₁ → ℝ} {Z₀ : Ω₀ → ℝ}
    (hZ₁_mem : MemLp Z₁ 2 P₁) (hZ₀_mem : MemLp Z₀ 2 P₀) {σ₁ σ₀ : ℝ}
    (hZ₁_sq : ∫ ω, Z₁ ω ^ 2 ∂P₁ = σ₁ ^ 2) (hZ₀_sq : ∫ ω, Z₀ ω ^ 2 ∂P₀ = σ₀ ^ 2)
    (hZ'_ind : iIndepFun Z' P)
    (hZ'_id₁ : ∀ i : Fin (m + n), i.val < m → IdentDistrib (Z' i) Z₁ P P₁)
    (hZ'_id₀ : ∀ i : Fin (m + n), m ≤ i.val → IdentDistrib (Z' i) Z₀ P P₀)
    (hZ'_mean : ∀ i, ∫ ω, Z' i ω ∂P = 0)
    {t₁ t₂ V_perm M_W M_V η B δ : ℝ} (hV_perm : 0 ≤ V_perm) (hM_W : 0 < M_W) (hB : 0 < B)
    (hη : 0 < η) (hB_def : B = √N * (|t₁| + |t₂|) * max ((m : ℝ)⁻¹) ((n : ℝ)⁻¹))
    (hW_def : 2 * (t₁ ^ 2 + t₂ ^ 2) * N * ((m : ℝ)⁻¹ + (n : ℝ)⁻¹) ≤ M_W)
    (hMV_def : M_W * max (σ₁ ^ 2) (σ₀ ^ 2) ≤ M_V)
    (hη_le : η * M_V ≤ δ)
    (hT₁ : M_W * ∫ ω in {ω | η / B < |Z₁ ω|}, Z₁ ω ^ 2 ∂P₁ ≤ δ / 8)
    (hT₀ : M_W * ∫ ω in {ω | η / B < |Z₀ ω|}, Z₀ ω ^ 2 ∂P₀ ≤ δ / 8)
    (hSq : B ^ 2 * (max (σ₁ ^ 2) (σ₀ ^ 2) * M_V / 8) ≤ δ / 4)
    (π π' : Equiv.Perm (Fin (m + n))) :
    let S (u : Equiv.Perm (Fin (m + n))) (ω : Ω) := √N * twoSampleDiffInMeans m n u (fun i ↦ Z' i ω)
    let V := t₁ ^ 2 * permCondVar m n N σ₁ σ₀ π + t₂ ^ 2 * permCondVar m n N σ₁ σ₀ π' +
      2 * t₁ * t₂ * permCondCov m n N σ₁ σ₀ π π'
    ‖charFun (P.map (fun ω ↦ t₁ * S π ω + t₂ * S π' ω)) 1 -
        Complex.exp (-((t₁ ^ 2 + t₂ ^ 2) * V_perm : ℝ) / 2)‖ ≤
      δ / 6 + δ / 4 + δ / 4 + |V - (t₁ ^ 2 + t₂ ^ 2) * V_perm| / 2 := by
  intro S V
  let Mσ : ℝ := max (σ₁ ^ 2) (σ₀ ^ 2)
  let a (i : Fin (m + n)) : ℝ :=
    √N * (t₁ * twoSampleDiffWeight m n π i + t₂ * twoSampleDiffWeight m n π' i)
  let W (i : Fin (m + n)) (ω : Ω) : ℝ := a i * Z' i ω
  have hZ'_mem (i : Fin (m + n)) : MemLp (Z' i) 2 P := by
    by_cases hi : i.val < m
    · exact (hZ'_id₁ i hi).memLp_iff.mpr hZ₁_mem
    · exact (hZ'_id₀ i (not_lt.mp hi)).memLp_iff.mpr hZ₀_mem
  have hZ'_sq (i : Fin (m + n)) : ∫ ω, Z' i ω ^ 2 ∂P = if i.val < m then σ₁ ^ 2 else σ₀ ^ 2 := by
    by_cases hi : i.val < m
    · have h1 := ((hZ'_id₁ i hi).comp (u := fun y : ℝ ↦ y ^ 2) (by fun_prop)).integral_eq
      dsimp only [Function.comp_def] at h1; rw [ite_eq_left hi, h1, hZ₁_sq]
    · have h0 := ((hZ'_id₀ i (not_lt.mp hi)).comp (u := fun y : ℝ ↦ y ^ 2)
        (by fun_prop)).integral_eq
      dsimp only [Function.comp_def] at h0; rw [ite_eq_right hi, h0, hZ₀_sq]
  have ha_le (i : Fin (m + n)) : |a i| ≤ B := by
    rw [hB_def]; dsimp only [a]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hw (u : Equiv.Perm (Fin (m + n))) :
        |twoSampleDiffWeight m n u i| ≤ max ((m : ℝ)⁻¹) ((n : ℝ)⁻¹) := by
      rw [twoSampleDiffWeight_def]; split_ifs
      · rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact le_max_left _ _
      · rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact le_max_right _ _
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hw π) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hw π') (abs_nonneg _)))
  have ha_sq_sum : ∑ i : Fin (m + n), a i ^ 2 ≤ M_W := by
    calc ∑ i, a i ^ 2 ≤ ∑ i, 2 * N * (t₁ ^ 2 * twoSampleDiffWeight m n π i ^ 2 +
          t₂ ^ 2 * twoSampleDiffWeight m n π' i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            dsimp only [a]; rw [mul_pow, Real.sq_sqrt hN.le]
            nlinarith [sq_nonneg (t₁ * twoSampleDiffWeight m n π i -
              t₂ * twoSampleDiffWeight m n π' i),
              hN.le]
      _ = 2 * (t₁ ^ 2 + t₂ ^ 2) * N * ((m : ℝ)⁻¹ + (n : ℝ)⁻¹) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_twoSampleDiffWeight_sq]; ring
      _ ≤ M_W := hW_def
  have hW_mem (i : Fin (m + n)) : MemLp (W i) 2 P := (hZ'_mem i).const_mul _
  have hW_mean (i : Fin (m + n)) : ∫ ω, W i ω ∂P = 0 := by
    dsimp only [W]; rw [integral_const_mul, hZ'_mean i, mul_zero]
  have hW_sq (i : Fin (m + n)) :
      ∫ ω, W i ω ^ 2 ∂P = a i ^ 2 * (if i.val < m then σ₁ ^ 2 else σ₀ ^ 2) := by
    dsimp only [W]; simp_rw [mul_pow, integral_const_mul, hZ'_sq i]
  have hW_sq_sum : ∑ i : Fin (m + n), ∫ ω, W i ω ^ 2 ∂P = V := by
    simp_rw [hW_sq]; dsimp only [V]; rw [quad_weight_sum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a]; rw [mul_pow, Real.sq_sqrt hN.le]; ring
  have hV_nn : 0 ≤ V := by
    rw [← hW_sq_sum]; exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hV_bd : V ≤ M_V := by
    rw [← hW_sq_sum]
    calc ∑ i, ∫ ω, W i ω ^ 2 ∂P ≤ ∑ i, a i ^ 2 * Mσ := Finset.sum_le_sum fun i _ ↦ by
          rw [hW_sq i]; exact mul_le_mul_of_nonneg_left
            (by split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]) (sq_nonneg _)
      _ = (∑ i, a i ^ 2) * Mσ := (Finset.sum_mul _ _ _).symm
      _ ≤ M_W * Mσ := mul_le_mul_of_nonneg_right ha_sq_sum (le_max_of_le_left (sq_nonneg _))
      _ ≤ M_V := hMV_def
  have hprod_char : charFun (P.map (fun ω ↦ t₁ * S π ω + t₂ * S π' ω)) 1 =
      ∏ i : Fin (m + n), charFun (P.map (W i)) 1 := by
    rw [show (fun ω ↦ t₁ * S π ω + t₂ * S π' ω) = fun ω ↦ ∑ i, W i ω from funext fun ω ↦ by
      dsimp only [S, W, a]; simp_rw [twoSampleDiffInMeans_eq_sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hfun := (hZ'_ind.comp (fun i y ↦ a i * y) fun _ ↦ by fun_prop).charFun_map_fun_sum_eq_prod
      (fun i ↦ (hW_mem i).aemeasurable)
    simpa only [Finset.prod_apply] using congr_fun hfun 1
  have hprod_exp : Complex.exp (-((V : ℝ) : ℂ) / 2) =
      ∏ i : Fin (m + n), Complex.exp (-((1 : ℝ) ^ 2 * (∫ ω, W i ω ^ 2 ∂P) / 2)) := by
    calc Complex.exp (-((V : ℝ) : ℂ) / 2)
        = Complex.exp (∑ i : Fin (m + n),
            -((1 : ℝ) ^ 2 * (∫ ω, W i ω ^ 2 ∂P) / 2)) := by
          congr 1
          rw [← hW_sq_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Complex.ofReal_one, one_pow, one_mul]; ring
      _ = ∏ i : Fin (m + n), Complex.exp (-((1 : ℝ) ^ 2 * (∫ ω, W i ω ^ 2 ∂P) / 2)) :=
          Complex.exp_sum _ _
  have htele : ‖charFun (P.map (fun ω ↦ t₁ * S π ω + t₂ * S π' ω)) 1 -
        Complex.exp (-((V : ℝ) : ℂ) / 2)‖ ≤
      η * V / 6 + ∑ i, ∫ ω in {ω | η < |W i ω|}, W i ω ^ 2 ∂P +
        ∑ i, (∫ ω, W i ω ^ 2 ∂P) ^ 2 / 8 := by
    rw [hprod_char, hprod_exp]
    refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub Finset.univ
      (fun _ _ ↦ norm_charFun_le_one 1) (fun i _ ↦ ?_)).trans ?_
    · rw [show Complex.exp (-((1 : ℝ) ^ 2 * (∫ ω, W i ω ^ 2 ∂P) / 2)) =
          ((Real.exp (-(∫ ω, W i ω ^ 2 ∂P) / 2) : ℝ) : ℂ) by
            rw [Complex.ofReal_one, one_pow, one_mul, Complex.ofReal_exp]
            congr 1; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [show 0 ≤ ∫ ω, W i ω ^ 2 ∂P from integral_nonneg fun _ ↦ sq_nonneg _]
    · calc ∑ i : Fin (m + n), ‖charFun (P.map (W i)) 1 -
            Complex.exp (-((1 : ℝ) ^ 2 * (∫ ω, W i ω ^ 2 ∂P) / 2))‖
          ≤ ∑ i : Fin (m + n), (η * (∫ ω, W i ω ^ 2 ∂P) / 6 +
              (∫ ω in {ω | η < |W i ω|}, W i ω ^ 2 ∂P) +
              (∫ ω, W i ω ^ 2 ∂P) ^ 2 / 8) := Finset.sum_le_sum fun i _ ↦ by
            have hle_i := norm_charFun_map_sub_exp_le (hW_mem i) (hW_mean i) 1 hη
            simp only [abs_one, one_pow, one_mul] at hle_i
            exact hle_i
        _ = η * V / 6 + ∑ i, ∫ ω in {ω | η < |W i ω|}, W i ω ^ 2 ∂P +
              ∑ i, (∫ ω, W i ω ^ 2 ∂P) ^ 2 / 8 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
              ← Finset.mul_sum, hW_sq_sum]
  have hterm1 : η * V / 6 ≤ δ / 6 := by nlinarith [mul_le_mul_of_nonneg_left hV_bd hη.le]
  have hterm2 : ∑ i : Fin (m + n), ∫ ω in {ω | η < |W i ω|}, W i ω ^ 2 ∂P ≤ δ / 4 := by
    let T₁ := ∫ ω in {ω | η / B < |Z₁ ω|}, Z₁ ω ^ 2 ∂P₁
    let T₀ := ∫ ω in {ω | η / B < |Z₀ ω|}, Z₀ ω ^ 2 ∂P₀
    have hT₁_nn : 0 ≤ T₁ := integral_nonneg fun _ ↦ sq_nonneg _
    have hT₀_nn : 0 ≤ T₀ := integral_nonneg fun _ ↦ sq_nonneg _
    calc ∑ i, ∫ ω in {ω | η < |W i ω|}, W i ω ^ 2 ∂P
        ≤ ∑ i, a i ^ 2 * (T₁ + T₀) := Finset.sum_le_sum fun i _ ↦ by
          by_cases hi : i.val < m
          · exact (setIntegral_sq_mul_le hZ₁_mem (hZ'_id₁ i hi) (ha_le i) hη).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hT₀_nn) (sq_nonneg _))
          · exact (setIntegral_sq_mul_le hZ₀_mem (hZ'_id₀ i (not_lt.mp hi)) (ha_le i) hη).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hT₁_nn) (sq_nonneg _))
      _ = (∑ i, a i ^ 2) * (T₁ + T₀) := (Finset.sum_mul _ _ _).symm
      _ ≤ M_W * (T₁ + T₀) := mul_le_mul ha_sq_sum le_rfl (by positivity) hM_W.le
      _ ≤ δ / 4 := by rw [mul_add]; linarith
  have hterm3 : ∑ i : Fin (m + n), (∫ ω, W i ω ^ 2 ∂P) ^ 2 / 8 ≤ δ / 4 := by
    have hpt3 (i : Fin (m + n)) :
        (∫ ω, W i ω ^ 2 ∂P) ^ 2 / 8 ≤ (B ^ 2 * Mσ / 8) * ∫ ω, W i ω ^ 2 ∂P := by
      have hsq : a i ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (a i)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_le i) 2
      have h1 : ∫ ω, W i ω ^ 2 ∂P ≤ B ^ 2 * Mσ := by
        rw [hW_sq i]
        exact mul_le_mul hsq (by split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
          (by split_ifs <;> exact sq_nonneg _) (sq_nonneg _)
      nlinarith [show 0 ≤ ∫ ω, W i ω ^ 2 ∂P from integral_nonneg fun _ ↦ sq_nonneg _]
    calc ∑ i : Fin (m + n), (∫ ω, W i ω ^ 2 ∂P) ^ 2 / 8
        ≤ ∑ i : Fin (m + n), (B ^ 2 * Mσ / 8) * ∫ ω, W i ω ^ 2 ∂P :=
          Finset.sum_le_sum fun i _ ↦ hpt3 i
      _ = (B ^ 2 * Mσ / 8) * V := by rw [← Finset.mul_sum, hW_sq_sum]
      _ ≤ (B ^ 2 * Mσ / 8) * M_V := mul_le_mul_of_nonneg_left hV_bd (by positivity)
      _ ≤ δ / 4 := by rw [show (B ^ 2 * Mσ / 8) * M_V = B ^ 2 * (Mσ * M_V / 8) by ring]; exact hSq
  have hcexp := norm_cexp_neg_half_sub_le hV_nn
    (mul_nonneg (add_nonneg (sq_nonneg t₁) (sq_nonneg t₂)) hV_perm)
  rw [← neg_div, ← neg_div] at hcexp
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans <|
    add_le_add (htele.trans (by linarith)) hcexp

private lemma tendsto_charFun_permPair
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Ω₁ Ω₀ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₀]
    {P₁ : Measure Ω₁} {P₀ : Measure Ω₀}
    {m n : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) (hn : ∀ k, 1 ≤ n k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (m k + n k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (m k + n k)))]
    {N : ℕ → ℝ} (hN : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop)
    {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p₁))
    (hn_lim : Tendsto (fun k ↦ (n k : ℝ) / N k) atTop (𝓝 p₀))
    {Z' : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ} {Z₁ : Ω₁ → ℝ} {Z₀ : Ω₀ → ℝ}
    (hZ₁_mem : MemLp Z₁ 2 P₁) (hZ₀_mem : MemLp Z₀ 2 P₀) {σ₁ σ₀ : ℝ}
    (hZ₁_sq : ∫ ω, Z₁ ω ^ 2 ∂P₁ = σ₁ ^ 2) (hZ₀_sq : ∫ ω, Z₀ ω ^ 2 ∂P₀ = σ₀ ^ 2)
    (hZ'_meas : ∀ k i, Measurable (Z' k i)) (hZ'_ind : ∀ k, iIndepFun (Z' k) (P k))
    (hZ'_id₁ : ∀ k, ∀ i : Fin (m k + n k), i.val < m k → IdentDistrib (Z' k i) Z₁ (P k) P₁)
    (hZ'_id₀ : ∀ k, ∀ i : Fin (m k + n k), m k ≤ i.val → IdentDistrib (Z' k i) Z₀ (P k) P₀)
    (hZ'_mean : ∀ k i, ∫ ω, Z' k i ω ∂P k = 0)
    (t : EuclideanSpace ℝ (Fin 2)) :
    let μπ (k : ℕ) : Measure (Equiv.Perm (Fin (m k + n k))) := uniformOn Set.univ
    let S' (k : ℕ) (π : Equiv.Perm (Fin (m k + n k))) (ω : Ω k) : ℝ :=
      √(N k) * twoSampleDiffInMeans (m k) (n k) π (fun i ↦ Z' k i ω)
    let Φ_vec (k : ℕ) :
        (Equiv.Perm (Fin (m k + n k)) × Equiv.Perm (Fin (m k + n k))) × Ω k →
          EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 ![S' k p.1.1 p.2, S' k p.1.2 p.2]
    let v_perm : ℝ≥0 := Real.toNNReal (σ₁ ^ 2 / p₀ + σ₀ ^ 2 / p₁)
    let ν_lim : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ((gaussianReal 0 v_perm).prod (gaussianReal 0 v_perm)).map
        (fun q : ℝ × ℝ ↦ (WithLp.toLp 2 ![q.1, q.2] : EuclideanSpace ℝ (Fin 2)))
    Tendsto (fun k ↦ charFun ((((μπ k).prod (μπ k)).prod (P k)).map (Φ_vec k)) t)
      atTop (𝓝 (charFun ν_lim t)) := by
  intro μπ S' Φ_vec v_perm ν_lim
  let V_perm : ℝ := σ₁ ^ 2 / p₀ + σ₀ ^ 2 / p₁
  have hV_nn : 0 ≤ V_perm := add_nonneg (div_nonneg (sq_nonneg σ₁) hp₀.le)
    (div_nonneg (sq_nonneg σ₀) hp₁.le)
  let t₁ : ℝ := t 0; let t₂ : ℝ := t 1
  have hμπ_prob (k : ℕ) : IsProbabilityMeasure (μπ k) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hΦ_meas (k : ℕ) : Measurable (Φ_vec k) := measurable_permPairVec (N k) (hZ'_meas k)
  have hlim_char : charFun ν_lim t = Complex.exp (-((t₁ ^ 2 + t₂ ^ 2) * V_perm : ℝ) / 2) := by
    have hφ_cont : Continuous (fun q : ℝ × ℝ ↦
        (WithLp.toLp 2 ![q.1, q.2] : EuclideanSpace ℝ (Fin 2))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_fst; exact continuous_snd])
    rw [charFun_apply, integral_map hφ_cont.measurable.aemeasurable (by fun_prop)]
    rw [show (fun q : ℝ × ℝ ↦
          Complex.exp (⟪(WithLp.toLp 2 ![q.1, q.2] : EuclideanSpace ℝ (Fin 2)), t⟫ * Complex.I)) =
        fun q ↦ Complex.exp ((t₁ * q.1 : ℝ) * Complex.I) *
          Complex.exp ((t₂ * q.2 : ℝ) * Complex.I) from funext fun q ↦ by
        rw [show ⟪(WithLp.toLp 2 ![q.1, q.2] : EuclideanSpace ℝ (Fin 2)), t⟫ = t₁ * q.1 + t₂ * q.2
          by simp [t₁, t₂, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply],
          Complex.ofReal_add, add_mul, Complex.exp_add]]
    rw [integral_prod_mul (L := ℂ) (f := fun x : ℝ ↦ Complex.exp ((t₁ * x : ℝ) * Complex.I))
      (g := fun y : ℝ ↦ Complex.exp ((t₂ * y : ℝ) * Complex.I))]
    simp_rw [Complex.ofReal_mul, ← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_add]
    congr 1; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    have hv_coe : (v_perm : ℝ) = V_perm := Real.coe_toNNReal V_perm hV_nn
    rw [hv_coe]; push_cast; ring
  rw [hlim_char]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [PiLp.zero_apply, zero_pow two_ne_zero, add_zero, zero_mul, Complex.ofReal_zero,
      neg_zero, zero_div, Complex.exp_zero, t₁, t₂]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have _ := hμπ_prob k
    have _ : IsProbabilityMeasure (((μπ k).prod (μπ k)).prod (P k)) := inferInstance
    have _ : IsProbabilityMeasure ((((μπ k).prod (μπ k)).prod (P k)).map (Φ_vec k)) :=
      (Measure.isProbabilityMeasure_map_iff (hΦ_meas k).aemeasurable).mpr inferInstance
    simp
  have htsum_pos : 0 < |t₁| + |t₂| := by
    by_contra hle; have h0 : |t₁| + |t₂| = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have ht1 : |t.ofLp 0| = 0 := by
      have : |t₁| = 0 := by linarith [abs_nonneg t₁, abs_nonneg t₂]
      exact this
    have ht2 : |t.ofLp 1| = 0 := by
      have : |t₂| = 0 := by linarith [abs_nonneg t₁, abs_nonneg t₂]
      exact this
    exact ht0 (PiLp.ext fun j ↦ by
      fin_cases j
      · exact abs_eq_zero.mp ht1
      · exact abs_eq_zero.mp ht2)
  have hchar_k (k : ℕ) :
      charFun ((((μπ k).prod (μπ k)).prod (P k)).map (Φ_vec k)) t =
      (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
        ∑ π, ∑ π', charFun ((P k).map (fun ω ↦ t₁ * S' k π ω + t₂ * S' k π' ω)) 1 := by
    have _ := hμπ_prob k
    have _ : IsProbabilityMeasure ((μπ k).prod (μπ k)) := inferInstance
    have _ : IsProbabilityMeasure (((μπ k).prod (μπ k)).prod (P k)) := inferInstance
    rw [charFun_apply, integral_map (hΦ_meas k).aemeasurable (by fun_prop)]
    simp_rw [show ∀ p : (Equiv.Perm (Fin (m k + n k)) × Equiv.Perm (Fin (m k + n k))) × Ω k,
        ⟪Φ_vec k p, t⟫ = t₁ * S' k p.1.1 p.2 + t₂ * S' k p.1.2 p.2 from fun p ↦ by
      simp [Φ_vec, t₁, t₂, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]]
    have hint_exp : Integrable (fun p :
        (Equiv.Perm (Fin (m k + n k)) × Equiv.Perm (Fin (m k + n k))) × Ω k ↦
          Complex.exp ((t₁ * S' k p.1.1 p.2 + t₂ * S' k p.1.2 p.2 : ℝ) * Complex.I))
        (((μπ k).prod (μπ k)).prod (P k)) :=
      Integrable.of_bound (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp
              (hΦ_meas k)).const_mul t₁).add
            (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp
              (hΦ_meas k)).const_mul t₂))).mul_const Complex.I)).aestronglyMeasurable
        1 (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have hint_q : Integrable (fun q : Equiv.Perm (Fin (m k + n k)) × Equiv.Perm (Fin (m k + n k)) ↦
        ∫ ω, Complex.exp ((t₁ * S' k q.1 ω + t₂ * S' k q.2 ω : ℝ) * Complex.I) ∂P k)
        ((μπ k).prod (μπ k)) :=
      Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1 (.of_forall fun q ↦
        (norm_integral_le_integral_norm _).trans <| by
          have hbd : ∫ ω, ‖Complex.exp ((t₁ * S' k q.1 ω + t₂ * S' k q.2 ω : ℝ) *
              Complex.I)‖ ∂P k ≤ ∫ _ω, (1 : ℝ) ∂P k :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const (1 : ℝ))
              (ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
          simpa [probReal_univ] using hbd)
    rw [integral_prod _ hint_exp, integral_prod _ hint_q]
    dsimp only [μπ]
    simp_rw [TauCeti.Probability.integral_uniformOn_univ, Complex.real_smul, ← Finset.mul_sum]
    rw [← mul_assoc, ← sq]
    congr 1
    refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun π' _ ↦ ?_
    have hmeas_sum : Measurable (fun ω ↦ t₁ * S' k π ω + t₂ * S' k π' ω) :=
      ((measurable_permScaledDiff (N k) (hZ'_meas k) π).const_mul t₁).add
        ((measurable_permScaledDiff (N k) (hZ'_meas k) π').const_mul t₂)
    rw [charFun_apply_real, integral_map hmeas_sum.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_one, one_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro δ hδ
  let V_perm_k (k : ℕ) : ℝ := (N k / (n k : ℝ)) * σ₁ ^ 2 + (N k / (m k : ℝ)) * σ₀ ^ 2
  let V_k (k : ℕ) (π π' : Equiv.Perm (Fin (m k + n k))) : ℝ :=
    t₁ ^ 2 * permCondVar (m k) (n k) (N k) σ₁ σ₀ π +
      t₂ ^ 2 * permCondVar (m k) (n k) (N k) σ₁ σ₀ π' +
      2 * t₁ * t₂ * permCondCov (m k) (n k) (N k) σ₁ σ₀ π π'
  let Mσ : ℝ := max (σ₁ ^ 2) (σ₀ ^ 2)
  let W_k (k : ℕ) : ℝ := 2 * (t₁ ^ 2 + t₂ ^ 2) * N k * ((m k : ℝ)⁻¹ + (n k : ℝ)⁻¹)
  let B_k (k : ℕ) : ℝ := √(N k) * (|t₁| + |t₂|) * max ((m k : ℝ)⁻¹) ((n k : ℝ)⁻¹)
  have hB_pos (k : ℕ) : 0 < B_k k :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (hN k)) htsum_pos)
      (lt_max_of_lt_left (inv_pos.mpr (Nat.cast_pos.mpr (hm k))))
  have hB_lim : Tendsto B_k atTop (𝓝 0) := by
    have hmax : Tendsto (fun k ↦ max (√(N k) / (m k : ℝ)) (√(N k) / (n k : ℝ))) atTop (𝓝 0) := by
      have hm0 := (tendsto_sqrt_div_atTop_zero' hN_top hp₁ hm_lim).max
        (tendsto_sqrt_div_atTop_zero' hN_top hp₀ hn_lim)
      rwa [max_self] at hm0
    have hmax2 : Tendsto (fun k ↦ (|t₁| + |t₂|) *
        max (√(N k) / (m k : ℝ)) (√(N k) / (n k : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hmax.const_mul (|t₁| + |t₂|)
    refine hmax2.congr fun k ↦ ?_
    dsimp only [B_k]; simp_rw [div_eq_mul_inv]
    rw [← mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_left_comm, mul_assoc]
  have hW_lim : Tendsto W_k atTop (𝓝 (2 * (t₁ ^ 2 + t₂ ^ 2) * (p₁⁻¹ + p₀⁻¹))) := by
    rw [show W_k = fun k ↦ 2 * (t₁ ^ 2 + t₂ ^ 2) * (N k / (m k : ℝ) + N k / (n k : ℝ)) from
      funext fun k ↦ by dsimp only [W_k]; ring]
    exact tendsto_const_nhds.mul
      ((tendsto_inv_div_atTop' hp₁ hm_lim).add (tendsto_inv_div_atTop' hp₀ hn_lim))
  have hVperm_lim : Tendsto V_perm_k atTop (𝓝 V_perm) := by
    dsimp only [V_perm_k, V_perm]; simpa only [div_eq_inv_mul, mul_comm] using
      (((tendsto_inv_div_atTop' hp₀ hn_lim).mul_const (σ₁ ^ 2)).add
        ((tendsto_inv_div_atTop' hp₁ hm_lim).mul_const (σ₀ ^ 2)))
  let M_W : ℝ := 2 * (t₁ ^ 2 + t₂ ^ 2) * (p₁⁻¹ + p₀⁻¹) + 1
  have hM_W_pos : 0 < M_W := by positivity
  let M_V : ℝ := M_W * Mσ + 1
  let η : ℝ := min 1 (δ / (M_V + 1))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hdiv_B : Tendsto (fun k ↦ η / B_k k) atTop atTop := by
    simpa only [Function.comp_def, div_eq_mul_inv] using tendsto_const_nhds.pos_mul_atTop hη_pos
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hB_lim, .of_forall hB_pos⟩))
  have hdiff_V_lim : Tendsto (fun k ↦
      (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
        ∑ π, ∑ π', |V_k k π π' - (t₁ ^ 2 + t₂ ^ 2) * V_perm| / 2) atTop (𝓝 0) := by
    have hle_sum (k : ℕ) :
        (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
          ∑ π, ∑ π', |V_k k π π' - (t₁ ^ 2 + t₂ ^ 2) * V_perm| / 2 ≤
        (t₁ ^ 2 + t₂ ^ 2) / 2 * ((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
            ∑ π, |permCondVar (m k) (n k) (N k) σ₁ σ₀ π - V_perm_k k|) +
          (t₁ ^ 2 + t₂ ^ 2) / 2 * |V_perm_k k - V_perm| +
          |t₁ * t₂| * ((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
            ∑ π, ∑ π', |permCondCov (m k) (n k) (N k) σ₁ σ₀ π π'|) := by
      have hcard_ne : (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hpt (π π' : Equiv.Perm (Fin (m k + n k))) :
          |V_k k π π' - (t₁ ^ 2 + t₂ ^ 2) * V_perm| / 2 ≤
            (t₁ ^ 2 / 2) * |permCondVar (m k) (n k) (N k) σ₁ σ₀ π - V_perm_k k| +
            (t₂ ^ 2 / 2) * |permCondVar (m k) (n k) (N k) σ₁ σ₀ π' - V_perm_k k| +
            ((t₁ ^ 2 + t₂ ^ 2) / 2) * |V_perm_k k - V_perm| +
            |t₁ * t₂| * |permCondCov (m k) (n k) (N k) σ₁ σ₀ π π'| := by
        rw [show V_k k π π' - (t₁ ^ 2 + t₂ ^ 2) * V_perm =
            t₁ ^ 2 * (permCondVar (m k) (n k) (N k) σ₁ σ₀ π - V_perm_k k) +
            t₂ ^ 2 * (permCondVar (m k) (n k) (N k) σ₁ σ₀ π' - V_perm_k k) +
            (t₁ ^ 2 + t₂ ^ 2) * (V_perm_k k - V_perm) +
            2 * (t₁ * t₂) * permCondCov (m k) (n k) (N k) σ₁ σ₀ π π' by dsimp only [V_k]; ring]
        have htri : |t₁ ^ 2 * (permCondVar (m k) (n k) (N k) σ₁ σ₀ π - V_perm_k k) +
              t₂ ^ 2 * (permCondVar (m k) (n k) (N k) σ₁ σ₀ π' - V_perm_k k) +
              (t₁ ^ 2 + t₂ ^ 2) * (V_perm_k k - V_perm) +
              2 * (t₁ * t₂) * permCondCov (m k) (n k) (N k) σ₁ σ₀ π π'| ≤
            |t₁ ^ 2 * (permCondVar (m k) (n k) (N k) σ₁ σ₀ π - V_perm_k k)| +
              |t₂ ^ 2 * (permCondVar (m k) (n k) (N k) σ₁ σ₀ π' - V_perm_k k)| +
              |(t₁ ^ 2 + t₂ ^ 2) * (V_perm_k k - V_perm)| +
              |2 * (t₁ * t₂) * permCondCov (m k) (n k) (N k) σ₁ σ₀ π π'| :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        simp_rw [abs_mul, abs_of_nonneg (sq_nonneg t₁), abs_of_nonneg (sq_nonneg t₂),
          abs_of_nonneg (add_nonneg (sq_nonneg t₁) (sq_nonneg t₂)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] at htri
        rw [← abs_mul t₁ t₂] at htri
        linarith
      calc _ ≤ (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
            ∑ π, ∑ π', ((t₁ ^ 2 / 2) * |permCondVar (m k) (n k) (N k) σ₁ σ₀ π - V_perm_k k| +
              (t₂ ^ 2 / 2) * |permCondVar (m k) (n k) (N k) σ₁ σ₀ π' - V_perm_k k| +
              ((t₁ ^ 2 + t₂ ^ 2) / 2) * |V_perm_k k - V_perm| +
              |t₁ * t₂| * |permCondCov (m k) (n k) (N k) σ₁ σ₀ π π'|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦
              Finset.sum_le_sum fun π' _ ↦ hpt π π') (sq_nonneg _)
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum]
            field_simp [hcard_ne]
    have hvar_l1 : Tendsto (fun k ↦ (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
        ∑ π, |permCondVar (m k) (n k) (N k) σ₁ σ₀ π - V_perm_k k|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (fun k ↦ l1_avg_le_sqrt_l2_avg _) ?_
      have hs := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_permCondVar_l2 hm hn hN hN_top hp₁ hp₀ hm_lim hn_lim σ₁ σ₀)
      rw [Real.sqrt_zero] at hs
      exact hs
    have hcov_l1 : Tendsto (fun k ↦ (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
        ∑ π, ∑ π', |permCondCov (m k) (n k) (N k) σ₁ σ₀ π π'|) atTop (𝓝 0) := by
      have hbound (k : ℕ) : (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
          ∑ π, ∑ π', |permCondCov (m k) (n k) (N k) σ₁ σ₀ π π'| ≤
          √((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
            ∑ π, ∑ π', permCondCov (m k) (n k) (N k) σ₁ σ₀ π π' ^ 2) := by
        have h := l1_avg_le_sqrt_l2_avg (fun q : Equiv.Perm (Fin (m k + n k)) ×
          Equiv.Perm (Fin (m k + n k)) ↦ permCondCov (m k) (n k) (N k) σ₁ σ₀ q.1 q.2)
        simp_rw [Fintype.card_prod, Nat.cast_mul, ← sq, ← inv_pow, Fintype.sum_prod_type] at h
        exact h
      refine squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hbound ?_
      have hs := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_permCondCov_l2 hm hn hN hN_top hp₁ hp₀ hm_lim hn_lim σ₁ σ₀)
      rw [Real.sqrt_zero] at hs
      exact hs
    exact squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (by norm_num))) hle_sum
      (by simpa using ((hvar_l1.const_mul _).add ((tendsto_iff_norm_sub_tendsto_zero.mp
        hVperm_lim).const_mul _)).add (hcov_l1.const_mul _))
  have hT₁_lim : Tendsto (fun k ↦ M_W * ∫ ω in {ω | η / B_k k < |Z₁ ω|}, Z₁ ω ^ 2 ∂P₁)
      atTop (𝓝 0) := by
    simpa using ((tendsto_tail_integral_sq' hZ₁_mem).comp hdiv_B).const_mul M_W
  have hT₀_lim : Tendsto (fun k ↦ M_W * ∫ ω in {ω | η / B_k k < |Z₀ ω|}, Z₀ ω ^ 2 ∂P₀)
      atTop (𝓝 0) := by
    simpa using ((tendsto_tail_integral_sq' hZ₀_mem).comp hdiv_B).const_mul M_W
  have hB_sq : Tendsto (fun k ↦ B_k k ^ 2 * (Mσ * M_V / 8)) atTop (𝓝 0) := by
    simpa using (hB_lim.pow 2).mul_const (Mσ * M_V / 8)
  filter_upwards [(tendsto_order.mp hW_lim).2 M_W (by linarith),
    (tendsto_order.mp hT₁_lim).2 (δ / 8) (by positivity),
    (tendsto_order.mp hT₀_lim).2 (δ / 8) (by positivity),
    (tendsto_order.mp hB_sq).2 (δ / 4) (by positivity),
    (tendsto_order.mp hdiff_V_lim).2 (δ / 4) (by positivity)] with k hkW hk1 hk0 hkSq hkDV
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hchar_k k]
  have havg_exp :
      ‖((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 : ℂ) *
          (∑ π, ∑ π', charFun ((P k).map (fun ω ↦ t₁ * S' k π ω + t₂ * S' k π' ω)) 1) -
        Complex.exp (-((t₁ ^ 2 + t₂ ^ 2) * V_perm : ℝ) / 2)‖ ≤
      (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
        ∑ π, ∑ π', ‖charFun ((P k).map (fun ω ↦ t₁ * S' k π ω + t₂ * S' k π' ω)) 1 -
          Complex.exp (-((t₁ ^ 2 + t₂ ^ 2) * V_perm : ℝ) / 2)‖ := by
    have hcard_ne : (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    conv_lhs =>
      rw [show Complex.exp (-((t₁ ^ 2 + t₂ ^ 2) * V_perm : ℝ) / 2) =
          ((Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 : ℂ) *
            ∑ _π : Equiv.Perm (Fin (m k + n k)), ∑ _π' : Equiv.Perm (Fin (m k + n k)),
              Complex.exp (-((t₁ ^ 2 + t₂ ^ 2) * V_perm : ℝ) / 2) from by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast; field_simp [hcard_ne], ← mul_sub]
    simp_rw [← Finset.sum_sub_distrib, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans <|
      Finset.sum_le_sum fun _ _ ↦ norm_sum_le Finset.univ _) (sq_nonneg _)
  have hη_le : η * M_V ≤ δ := by
    have : η ≤ δ / (M_V + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; nlinarith [hη_pos]
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ‖_ - _‖
      ≤ (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
          ∑ π, ∑ π', (δ / 6 + δ / 4 + δ / 4 + |V_k k π π' - (t₁ ^ 2 + t₂ ^ 2) * V_perm| / 2) :=
        havg_exp.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦
          Finset.sum_le_sum fun π' _ ↦ norm_charFun_permPair_term_le (N k) (hN k) hZ₁_mem hZ₀_mem
            hZ₁_sq hZ₀_sq (hZ'_ind k) (hZ'_id₁ k) (hZ'_id₀ k) (hZ'_mean k) hV_nn hM_W_pos
            (hB_pos k) hη_pos rfl hkW.le (by dsimp only [M_V]; linarith) hη_le hk1.le hk0.le
            hkSq.le π π') (sq_nonneg _))
    _ = δ / 6 + δ / 4 + δ / 4 + (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ ^ 2 *
          ∑ π, ∑ π', |V_k k π π' - (t₁ ^ 2 + t₂ ^ 2) * V_perm| / 2 := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_add, ← mul_assoc]; congr 1; field_simp [hcard_ne]
    _ < δ := by linarith

/-- **Convergence in probability of the empirical permutation CDF**:
under equal group means `μ₁ = μ₀`, `N k → ∞`, `m k / N k → p₁ > 0`, `n k / N k → p₀ > 0`, and
nondegenerate variance `0 < σ₁² + σ₀²`, the empirical permutation CDF
`(uniformOn Set.univ).real {π | √(N k) * twoSampleDiffInMeans (m k) (n k) π (fun i ↦ Y k i ω) ≤ b}`
converges in `P k`-probability to
`cdf (gaussianReal 0 (Real.toNNReal (σ₁ ^ 2 / p₀ + σ₀ ^ 2 / p₁))) b`. -/
theorem tendstoInMeasure_permCdf_twoSampleDiffInMeans
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Ω₁ Ω₀ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₀]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {m n : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) (hn : ∀ k, 1 ≤ n k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (m k + n k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (m k + n k)))]
    {N : ℕ → ℝ} (hN : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop)
    {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p₁))
    (hn_lim : Tendsto (fun k ↦ (n k : ℝ) / N k) atTop (𝓝 p₀))
    {Y : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    {Y₁₀ : Ω₁ → ℝ} {Y₀₀ : Ω₀ → ℝ}
    (hY₁₀ : MemLp Y₁₀ 2 P₁) (hY₀₀ : MemLp Y₀₀ 2 P₀)
    {μ₁ μ₀ σ₁ σ₀ : ℝ}
    (hμ₁ : ∫ ω, Y₁₀ ω ∂P₁ = μ₁) (hμ₀ : ∫ ω, Y₀₀ ω ∂P₀ = μ₀) (hμ : μ₁ = μ₀)
    (hσ₁ : Var[Y₁₀; P₁] = σ₁ ^ 2) (hσ₀ : Var[Y₀₀; P₀] = σ₀ ^ 2)
    (hσ_pos : 0 < σ₁ ^ 2 + σ₀ ^ 2)
    (hindep : ∀ k, iIndepFun (Y k) (P k))
    (hident₁ : ∀ k, ∀ i : Fin (m k + n k), i.val < m k →
      IdentDistrib (Y k i) Y₁₀ (P k) P₁)
    (hident₀ : ∀ k, ∀ i : Fin (m k + n k), m k ≤ i.val →
      IdentDistrib (Y k i) Y₀₀ (P k) P₀)
    (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (P k).real {ω | ε ≤
      |(uniformOn (Set.univ : Set (Equiv.Perm (Fin (m k + n k))))).real
        {π | √(N k) * twoSampleDiffInMeans (m k) (n k) π (fun i ↦ Y k i ω) ≤ b} -
        cdf (gaussianReal 0 (Real.toNNReal (σ₁ ^ 2 / p₀ + σ₀ ^ 2 / p₁))) b|})
      atTop (𝓝 0) := by
  subst hμ
  let V_perm : ℝ := σ₁ ^ 2 / p₀ + σ₀ ^ 2 / p₁
  have hV_pos : 0 < V_perm := by
    rcases lt_or_ge 0 (σ₁ ^ 2) with h1 | h1
    · linarith [div_pos h1 hp₀, div_nonneg (sq_nonneg σ₀) hp₁.le]
    · have : σ₁ ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
      linarith [div_nonneg (sq_nonneg σ₁) hp₀.le, div_pos (by linarith : 0 < σ₀ ^ 2) hp₁]
  let v_perm : ℝ≥0 := Real.toNNReal V_perm
  have hv_ne : v_perm ≠ 0 := by
    dsimp only [v_perm]; rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  let ΦV : ℝ := cdf (gaussianReal 0 v_perm) b
  let Z₁ : Ω₁ → ℝ := fun ω ↦ Y₁₀ ω - μ₁
  let Z₀ : Ω₀ → ℝ := fun ω ↦ Y₀₀ ω - μ₁
  have hZ₁_mem : MemLp Z₁ 2 P₁ := hY₁₀.sub (memLp_const μ₁)
  have hZ₀_mem : MemLp Z₀ 2 P₀ := hY₀₀.sub (memLp_const μ₁)
  have hZ₁_sq : ∫ ω, Z₁ ω ^ 2 ∂P₁ = σ₁ ^ 2 := by
    rw [← hσ₁, variance_eq_integral hY₁₀.aemeasurable, hμ₁]
  have hZ₀_sq : ∫ ω, Z₀ ω ^ 2 ∂P₀ = σ₀ ^ 2 := by
    rw [← hσ₀, variance_eq_integral hY₀₀.aemeasurable, hμ₀]
  let Y_aem (k : ℕ) (i : Fin (m k + n k)) : AEMeasurable (Y k i) (P k) :=
    if hi : i.val < m k then (hident₁ k i hi).aemeasurable_fst
    else (hident₀ k i (not_lt.mp hi)).aemeasurable_fst
  let Y' (k : ℕ) (i : Fin (m k + n k)) : Ω k → ℝ := (Y_aem k i).mk (Y k i)
  let Z' (k : ℕ) (i : Fin (m k + n k)) : Ω k → ℝ := fun ω ↦ Y' k i ω - μ₁
  have hZ'_meas (k : ℕ) (i : Fin (m k + n k)) : Measurable (Z' k i) :=
    (Y_aem k i).measurable_mk.sub_const μ₁
  have hY'_ae (k : ℕ) (i : Fin (m k + n k)) : Y k i =ᵐ[P k] Y' k i := (Y_aem k i).ae_eq_mk
  have hZ'_ind (k : ℕ) : iIndepFun (Z' k) (P k) :=
    ((hindep k).congr fun i ↦ hY'_ae k i).comp (fun _ y ↦ y - μ₁) fun _ ↦ by fun_prop
  have hZ'_id₁ (k : ℕ) (i : Fin (m k + n k)) (hi : i.val < m k) :
      IdentDistrib (Z' k i) Z₁ (P k) P₁ :=
    (({ aemeasurable_fst := (Y_aem k i).measurable_mk.aemeasurable
        aemeasurable_snd := Y_aem k i
        map_eq := Measure.map_congr (hY'_ae k i).symm } :
      IdentDistrib (Y' k i) (Y k i) (P k) (P k)).trans (hident₁ k i hi)).comp
      (measurable_sub_const μ₁)
  have hZ'_id₀ (k : ℕ) (i : Fin (m k + n k)) (hi : m k ≤ i.val) :
      IdentDistrib (Z' k i) Z₀ (P k) P₀ :=
    (({ aemeasurable_fst := (Y_aem k i).measurable_mk.aemeasurable
        aemeasurable_snd := Y_aem k i
        map_eq := Measure.map_congr (hY'_ae k i).symm } :
      IdentDistrib (Y' k i) (Y k i) (P k) (P k)).trans (hident₀ k i hi)).comp
      (measurable_sub_const μ₁)
  have hZ'_mean (k : ℕ) (i : Fin (m k + n k)) : ∫ ω, Z' k i ω ∂P k = 0 := by
    by_cases hi : i.val < m k
    · rw [(hZ'_id₁ k i hi).integral_eq]; dsimp only [Z₁]
      rw [integral_sub (hY₁₀.integrable one_le_two) (integrable_const μ₁), hμ₁, integral_const,
        probReal_univ, one_smul, sub_self]
    · rw [(hZ'_id₀ k i (not_lt.mp hi)).integral_eq]; dsimp only [Z₀]
      rw [integral_sub (hY₀₀.integrable one_le_two) (integrable_const μ₁), hμ₀, integral_const,
        probReal_univ, one_smul, sub_self]
  let μπ (k : ℕ) : Measure (Equiv.Perm (Fin (m k + n k))) := uniformOn Set.univ
  have hμπ_prob (k : ℕ) : IsProbabilityMeasure (μπ k) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let Q (k : ℕ) := (μπ k).prod (μπ k)
  let R (k : ℕ) := (Q k).prod (P k)
  let S' (k : ℕ) (π : Equiv.Perm (Fin (m k + n k))) (ω : Ω k) : ℝ :=
    √(N k) * twoSampleDiffInMeans (m k) (n k) π (fun i ↦ Z' k i ω)
  let Φ_vec (k : ℕ) :
      (Equiv.Perm (Fin (m k + n k)) × Equiv.Perm (Fin (m k + n k))) × Ω k →
        EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![S' k p.1.1 p.2, S' k p.1.2 p.2]
  have hΦ_meas (k : ℕ) : Measurable (Φ_vec k) := measurable_permPairVec (N k) (hZ'_meas k)
  let φ_lim : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q.1, q.2]
  have hφ_meas : Measurable φ_lim :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> [exact measurable_fst; exact measurable_snd])
  let ν_lim : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((gaussianReal 0 v_perm).prod (gaussianReal 0 v_perm)).map φ_lim
  have hν_lim_prob : IsProbabilityMeasure ν_lim :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have hR_prob (k : ℕ) : IsProbabilityMeasure (R k) := by
    have _ := hμπ_prob k
    have _ : IsProbabilityMeasure (Q k) := inferInstance
    exact inferInstance
  have hmap_prob (k : ℕ) : IsProbabilityMeasure ((R k).map (Φ_vec k)) := by
    have _ := hR_prob k
    exact (Measure.isProbabilityMeasure_map_iff (hΦ_meas k).aemeasurable).mpr inferInstance
  have hweak : Tendsto (fun k ↦ ((R k).map (Φ_vec k)).toProbabilityMeasure)
      atTop (𝓝 ν_lim.toProbabilityMeasure) :=
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ by
      simpa only [Measure.coe_toProbabilityMeasure] using
        tendsto_charFun_permPair hm hn hN hN_top hp₁ hp₀ hm_lim hn_lim hZ₁_mem hZ₀_mem
          hZ₁_sq hZ₀_sq hZ'_meas hZ'_ind hZ'_id₁ hZ'_id₀ hZ'_mean t
  let E₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ≤ b}
  let E₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ≤ b ∧ z 1 ≤ b}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const
  have hE₂_meas : MeasurableSet E₂ :=
    hE₁_meas.inter (measurableSet_le
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable measurable_const)
  have hnull_coord (j : Fin 2) : ν_lim {z : EuclideanSpace ℝ (Fin 2) | z j = b} = 0 := by
    have _ : NullSingletonClass (gaussianReal 0 v_perm) := nullSingletonClass_gaussianReal hv_ne
    have h0 : ν_lim {z : EuclideanSpace ℝ (Fin 2) | z 0 = b} = 0 := by
      have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z 0 = b} :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable (measurableSet_singleton b)
      rw [Measure.map_apply hφ_meas hs,
        show φ_lim ⁻¹' {z | z 0 = b} = {b} ×ˢ Set.univ by ext q; simp [φ_lim],
        Measure.prod_prod]
      simp
    have h1 : ν_lim {z : EuclideanSpace ℝ (Fin 2) | z 1 = b} = 0 := by
      have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z 1 = b} :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable (measurableSet_singleton b)
      rw [Measure.map_apply hφ_meas hs,
        show φ_lim ⁻¹' {z | z 1 = b} = Set.univ ×ˢ {b} by ext q; simp [φ_lim],
        Measure.prod_prod]
      simp
    fin_cases j
    · exact h0
    · exact h1
  have hfr₁ : ν_lim (frontier E₁) = 0 := by
    have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 : ℝ)) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hc : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ b) := continuous_const
    have hcl : IsClosed E₁ := isClosed_le hcont0 hc
    have hop : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 < b} := isOpen_lt hcont0 hc
    exact measure_mono_null (fun z hz ↦ by
      rw [frontier, hcl.closure_eq] at hz
      exact le_antisymm hz.1 (not_lt.mp fun hlt ↦
        hz.2 (mem_interior.mpr
          ⟨{z | z 0 < b}, fun z (hz' : z 0 < b) ↦ (le_of_lt hz' : z ∈ E₁), hop, hlt⟩)))
      (hnull_coord 0)
  have hfr₂ : ν_lim (frontier E₂) = 0 := by
    have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 : ℝ)) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hcont1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 : ℝ)) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hc : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ b) := continuous_const
    have hcl : IsClosed E₂ := (isClosed_le hcont0 hc).inter (isClosed_le hcont1 hc)
    have hop : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 < b ∧ z 1 < b} :=
      (isOpen_lt hcont0 hc).inter (isOpen_lt hcont1 hc)
    refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null (hnull_coord 0) (hnull_coord 1))
    rw [frontier, hcl.closure_eq] at hz
    rcases not_and_or.mp (fun hlt ↦ hz.2 (mem_interior.mpr
        ⟨{z | z 0 < b ∧ z 1 < b},
          fun z (hz' : z 0 < b ∧ z 1 < b) ↦ (⟨le_of_lt hz'.1, le_of_lt hz'.2⟩ : z ∈ E₂),
          hop, hlt⟩)) with
      h0 | h1
    · exact Or.inl (le_antisymm hz.1.1 (not_lt.mp h0))
    · exact Or.inr (le_antisymm hz.1.2 (not_lt.mp h1))
  have hlim₁ : Tendsto (fun k ↦ ((R k).map (Φ_vec k)).real E₁) atTop (𝓝 ΦV) := by
    have hν₁ : (ν_lim E₁).toReal = ΦV := by
      rw [Measure.map_apply hφ_meas hE₁_meas,
        show φ_lim ⁻¹' E₁ = Set.Iic b ×ˢ Set.univ by ext q; simp [φ_lim, E₁],
        Measure.prod_prod, measure_univ, mul_one, ← measureReal_def, ← cdf_eq_real]
    simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure, ← measureReal_def, hν₁] using
      (ENNReal.tendsto_toReal (measure_ne_top ν_lim E₁)).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hfr₁)
  have hlim₂ : Tendsto (fun k ↦ ((R k).map (Φ_vec k)).real E₂) atTop (𝓝 (ΦV ^ 2)) := by
    have hν₂ : (ν_lim E₂).toReal = ΦV ^ 2 := by
      rw [Measure.map_apply hφ_meas hE₂_meas,
        show φ_lim ⁻¹' E₂ = Set.Iic b ×ˢ Set.Iic b by ext q; simp [φ_lim, E₂, Prod.le_def],
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← cdf_eq_real, sq]
    simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure, ← measureReal_def, hν₂] using
      (ENNReal.tendsto_toReal (measure_ne_top ν_lim E₂)).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hfr₂)
  let F' (k : ℕ) (ω : Ω k) : ℝ :=
    (μπ k).real {π | √(N k) * twoSampleDiffInMeans (m k) (n k) π (fun i ↦ Z' k i ω) ≤ b}
  have hF'_meas (k : ℕ) : Measurable (F' k) := by
    classical
    rw [show F' k = fun ω ↦ (Fintype.card (Equiv.Perm (Fin (m k + n k))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (m k + n k)), if S' k π ω ≤ b then (1 : ℝ) else 0 from
      funext fun ω ↦ by
        have hset : {π : Equiv.Perm (Fin (m k + n k)) | S' k π ω ≤ b} =
            ((Finset.univ.filter fun π ↦ S' k π ω ≤ b : Finset (Equiv.Perm (Fin (m k + n k)))) :
              Set (Equiv.Perm (Fin (m k + n k)))) := by ext π; simp
        dsimp only [F', S']
        rw [hset, Finset.uniformOn_univ_real_finset, Finset.card_filter, Nat.cast_sum,
          div_eq_inv_mul]
        simp [Nat.cast_ite, S']]
    exact (measurable_finset_sum_fun Finset.univ
      (fun π ω ↦ if S' k π ω ≤ b then (1 : ℝ) else 0) fun π _ ↦
        Measurable.ite (measurableSet_le (measurable_permScaledDiff (N k) (hZ'_meas k) π)
          measurable_const) measurable_const measurable_const).const_mul _
  have hF'_bdd (k : ℕ) (ω : Ω k) : F' k ω ∈ Set.Icc (0 : ℝ) 1 := by
    have _ := hμπ_prob k; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hF'_int (k : ℕ) : Integrable (F' k) (P k) :=
    Integrable.of_bound (hF'_meas k).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hF'_bdd k ω).1]; exact (hF'_bdd k ω).2)
  have hF'_sq_int (k : ℕ) : Integrable (fun ω ↦ F' k ω ^ 2) (P k) :=
    Integrable.of_bound ((hF'_meas k).pow_const 2).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [(hF'_bdd k ω).1, (hF'_bdd k ω).2])
  have hmom_pt (k : ℕ) (ω : Ω k) : (μπ k) {π | S' k π ω ≤ b} = ENNReal.ofReal (F' k ω) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μπ k) _)]; rfl
  have hmom₁ (k : ℕ) : ∫ ω, F' k ω ∂P k = ((R k).map (Φ_vec k)).real E₁ := by
    have _ := hμπ_prob k; have _ : IsProbabilityMeasure (Q k) := inferInstance
    rw [measureReal_def, Measure.map_apply (hΦ_meas k) hE₁_meas,
      Measure.prod_apply_symm ((hΦ_meas k) hE₁_meas)]
    simp_rw [show ∀ ω, (Q k) ((fun q ↦ (q, ω)) ⁻¹' (Φ_vec k ⁻¹' E₁)) = ENNReal.ofReal (F' k ω) from
      fun ω ↦ by
        rw [show (fun q : Equiv.Perm (Fin (m k + n k)) × Equiv.Perm (Fin (m k + n k)) ↦
              (q, ω)) ⁻¹' (Φ_vec k ⁻¹' E₁) = {π | S' k π ω ≤ b} ×ˢ Set.univ by
            ext q; simp [Φ_vec, E₁, S'],
          Measure.prod_prod, measure_univ, mul_one, hmom_pt k ω]]
    rw [← ofReal_integral_eq_lintegral_ofReal (hF'_int k) (.of_forall fun ω ↦ (hF'_bdd k ω).1),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (hF'_bdd k ω).1)]
  have hmom₂ (k : ℕ) : ∫ ω, F' k ω ^ 2 ∂P k = ((R k).map (Φ_vec k)).real E₂ := by
    have _ := hμπ_prob k; have _ : IsProbabilityMeasure (Q k) := inferInstance
    rw [measureReal_def, Measure.map_apply (hΦ_meas k) hE₂_meas,
      Measure.prod_apply_symm ((hΦ_meas k) hE₂_meas)]
    simp_rw [show ∀ ω, (Q k) ((fun q ↦ (q, ω)) ⁻¹' (Φ_vec k ⁻¹' E₂)) =
        ENNReal.ofReal (F' k ω ^ 2) from fun ω ↦ by
      rw [show (fun q : Equiv.Perm (Fin (m k + n k)) × Equiv.Perm (Fin (m k + n k)) ↦
            (q, ω)) ⁻¹' (Φ_vec k ⁻¹' E₂) = {π | S' k π ω ≤ b} ×ˢ {π' | S' k π' ω ≤ b} by
          ext q; simp [Φ_vec, E₂, S'],
        Measure.prod_prod, hmom_pt k ω, ← ENNReal.ofReal_mul (hF'_bdd k ω).1, sq]]
    rw [← ofReal_integral_eq_lintegral_ofReal (hF'_sq_int k) (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hl2_zero : Tendsto (fun k ↦ ∫ ω, (F' k ω - ΦV) ^ 2 ∂P k) atTop (𝓝 0) := by
    have hrew (k : ℕ) : ∫ ω, (F' k ω - ΦV) ^ 2 ∂P k =
        ∫ ω, F' k ω ^ 2 ∂P k - 2 * ΦV * ∫ ω, F' k ω ∂P k + ΦV ^ 2 := by
      have hfn : (fun ω ↦ (F' k ω - ΦV) ^ 2) =
          fun ω ↦ (F' k ω ^ 2 - 2 * ΦV * F' k ω) + ΦV ^ 2 :=
        funext fun ω ↦ by ring
      rw [hfn, integral_add (f := fun ω ↦ F' k ω ^ 2 - 2 * ΦV * F' k ω)
          (g := fun _ ↦ ΦV ^ 2) ((hF'_sq_int k).sub ((hF'_int k).const_mul (2 * ΦV)))
          (integrable_const (ΦV ^ 2)),
        integral_sub (hF'_sq_int k) ((hF'_int k).const_mul (2 * ΦV)),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    simp_rw [hrew, hmom₁, hmom₂]
    have hlim_zero : Tendsto (fun k ↦ ((R k).map (Φ_vec k)).real E₂ -
        2 * ΦV * ((R k).map (Φ_vec k)).real E₁ + ΦV ^ 2) atTop
        (𝓝 (ΦV ^ 2 - 2 * ΦV * ΦV + ΦV ^ 2)) :=
      (hlim₂.sub (hlim₁.const_mul (2 * ΦV))).add tendsto_const_nhds
    simpa only [show ΦV ^ 2 - 2 * ΦV * ΦV + ΦV ^ 2 = 0 by ring] using hlim_zero
  have hprob' : Tendsto (fun k ↦ (P k).real {ω | ε ≤ |F' k ω - ΦV|}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
      (by simpa using hl2_zero.const_mul (ε ^ 2)⁻¹)
    have hsq_int : Integrable (fun ω ↦ (F' k ω - ΦV) ^ 2) (P k) :=
      (((hF'_sq_int k).sub ((hF'_int k).const_mul (2 * ΦV))).add
        (integrable_const (ΦV ^ 2))).congr (.of_forall fun ω ↦ by dsimp; ring)
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all (P k) fun _ ↦ sq_nonneg _)
      hsq_int (ε ^ 2)
    have hset_eq : {ω : Ω k | ε ≤ |F' k ω - ΦV|} = {ω : Ω k | ε ^ 2 ≤ (F' k ω - ΦV) ^ 2} := by
      ext ω; simp only [Set.mem_ofPred_eq, ← sq_abs (F' k ω - ΦV)]
      exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2, fun h ↦ by
        by_contra hlt
        exact (not_lt.mpr h) (pow_lt_pow_left₀ (not_le.mp hlt) (abs_nonneg _) two_ne_zero)⟩
    rw [← hset_eq, mul_comm] at hmark
    exact ((le_mul_inv_iff₀ (sq_pos_of_pos hε)).mpr hmark).trans_eq (mul_comm _ _)
  refine hprob'.congr fun k ↦ congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ae_all_iff.mpr fun i : Fin (m k + n k) ↦ hY'_ae k i] with ω hω
  have hcdf_eq : (μπ k).real
      {π | √(N k) * twoSampleDiffInMeans (m k) (n k) π (fun i ↦ Y k i ω) ≤ b} = F' k ω := by
    dsimp only [F']; congr 1; ext π; simp only [Set.mem_ofPred_eq]
    rw [show (fun i ↦ Y k i ω) = fun i ↦ Y' k i ω from funext hω,
      ← twoSampleDiffInMeans_sub_const (hm k) (hn k) π (fun i ↦ Y' k i ω) μ₁]
  change ε ≤ |F' k ω - ΦV| ↔
    ε ≤ |(μπ k).real {π | √(N k) * twoSampleDiffInMeans (m k) (n k) π (fun i ↦ Y k i ω) ≤ b} - ΦV|
  rw [hcdf_eq]

/-- **Uniform Kolmogorov convergence in probability of the empirical permutation CDF**: under the
hypotheses of `tendstoInMeasure_permCdf_twoSampleDiffInMeans`, the Kolmogorov supremum distance
between `twoSamplePermCdf (m k) (n k) (N k) (fun i ↦ Y k i ω)` and
`cdf (gaussianReal 0 (Real.toNNReal (σ₁ ^ 2 / p₀ + σ₀ ^ 2 / p₁)))` converges to `0` in
`P k`-probability. -/
theorem tendsto_measureReal_kolmogorovCdfDist_twoSamplePermCdf
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Ω₁ Ω₀ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₀]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {m n : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) (hn : ∀ k, 1 ≤ n k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (m k + n k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (m k + n k)))]
    {N : ℕ → ℝ} (hN : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop)
    {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p₁))
    (hn_lim : Tendsto (fun k ↦ (n k : ℝ) / N k) atTop (𝓝 p₀))
    {Y : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    {Y₁₀ : Ω₁ → ℝ} {Y₀₀ : Ω₀ → ℝ}
    (hY₁₀ : MemLp Y₁₀ 2 P₁) (hY₀₀ : MemLp Y₀₀ 2 P₀)
    {μ₁ μ₀ σ₁ σ₀ : ℝ}
    (hμ₁ : ∫ ω, Y₁₀ ω ∂P₁ = μ₁) (hμ₀ : ∫ ω, Y₀₀ ω ∂P₀ = μ₀) (hμ : μ₁ = μ₀)
    (hσ₁ : Var[Y₁₀; P₁] = σ₁ ^ 2) (hσ₀ : Var[Y₀₀; P₀] = σ₀ ^ 2)
    (hσ_pos : 0 < σ₁ ^ 2 + σ₀ ^ 2)
    (hindep : ∀ k, iIndepFun (Y k) (P k))
    (hident₁ : ∀ k, ∀ i : Fin (m k + n k), i.val < m k →
      IdentDistrib (Y k i) Y₁₀ (P k) P₁)
    (hident₀ : ∀ k, ∀ i : Fin (m k + n k), m k ≤ i.val →
      IdentDistrib (Y k i) Y₀₀ (P k) P₀)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (P k).real {ω | ε ≤ kolmogorovCdfDist
      (twoSamplePermCdf (m k) (n k) (N k) (fun i ↦ Y k i ω))
      (cdf (gaussianReal 0 (Real.toNNReal (σ₁ ^ 2 / p₀ + σ₀ ^ 2 / p₁))))})
      atTop (𝓝 0) := by
  let V_perm : ℝ := σ₁ ^ 2 / p₀ + σ₀ ^ 2 / p₁
  have hV_pos : 0 < V_perm := by
    dsimp only [V_perm]
    rcases lt_or_ge 0 (σ₁ ^ 2) with h1 | h1
    · linarith [div_pos h1 hp₀, div_nonneg (sq_nonneg σ₀) hp₁.le]
    · have : σ₁ ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
      linarith [div_nonneg (sq_nonneg σ₁) hp₀.le, div_pos (by linarith : 0 < σ₀ ^ 2) hp₁]
  let v_perm : ℝ≥0 := Real.toNNReal V_perm
  have hv_ne : v_perm ≠ 0 := by
    dsimp only [v_perm]; rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have _ : NullSingletonClass (gaussianReal 0 v_perm) := nullSingletonClass_gaussianReal hv_ne
  let η : ℝ := ε / 3
  have hη : 0 < η := by positivity
  obtain ⟨r, t, hgrid⟩ := exists_kolmogorovCdfDist_grid_bound
    (monotone_cdf (gaussianReal 0 v_perm)) (Measure.continuous_cdf_of_noAtoms _)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) hη
  have hsum : Tendsto (fun k ↦ ∑ j : Fin (r + 2), (P k).real {ω | η ≤
      |twoSamplePermCdf (m k) (n k) (N k) (fun i ↦ Y k i ω) (t j) -
        cdf (gaussianReal 0 v_perm) (t j)|}) atTop (𝓝 0) := by
    simpa only [twoSamplePermCdf_def, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun j _ ↦
        tendstoInMeasure_permCdf_twoSampleDiffInMeans hm hn hN hN_top hp₁ hp₀ hm_lim hn_lim
          hY₁₀ hY₀₀ hμ₁ hμ₀ hμ hσ₁ hσ₀ hσ_pos hindep hident₁ hident₀ (t j) hη
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hsum
  have hsub : {ω : Ω k | ε ≤ kolmogorovCdfDist
      (twoSamplePermCdf (m k) (n k) (N k) (fun i ↦ Y k i ω)) (cdf (gaussianReal 0 v_perm))} ⊆
      ⋃ j : Fin (r + 2), {ω : Ω k | η ≤
        |twoSamplePermCdf (m k) (n k) (N k) (fun i ↦ Y k i ω) (t j) -
          cdf (gaussianReal 0 v_perm) (t j)|} := by
    intro ω hω; rw [Set.mem_iUnion]; by_contra! hnot
    have hsup := hgrid (twoSamplePermCdf (m k) (n k) (N k) (fun i ↦ Y k i ω))
      (monotone_twoSamplePermCdf _ _ _ _) (twoSamplePermCdf_mem_Icc _ _ _ _)
      fun j ↦ (not_le.mp (hnot j)).le
    dsimp only [η] at hsup; linarith [show ε ≤ kolmogorovCdfDist
      (twoSamplePermCdf (m k) (n k) (N k) (fun i ↦ Y k i ω)) (cdf (gaussianReal 0 v_perm)) from hω]
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

end PermCdfConvergence

end ProbabilityTheory
