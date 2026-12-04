module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Cover

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Uniform Sparse Gram Bounds and Local EM Contraction for Gaussian Mixtures

This module proves deterministic quarter-cover and binomial-entropy estimates, a uniform sparse
Gram upper bound for independent standard multivariate Gaussian samples, and deterministic local
contraction and one-step stability bounds for the sample EM iteration of a symmetric
two-component spherical Gaussian mixture under standard Lean axioms.

## Main results

- `PaperLib.Statistics.sum_inner_sq_le_two_mul_of_sphere_quarter_cover`: a `(1/4)`-cover of the
  unit sphere controls sparse Gram quadratic forms up to a factor of `2`.
- `PaperLib.Statistics.choose_le_exp_mul_div_pow`: standard binomial entropy upper bound.
- `PaperLib.Statistics.uniform_sparse_gram_gaussian_bound`: uniform high-probability sparse Gram
  upper bound over all nonempty subsets `S ⊆ Fin n` and all unit vectors.
- `PaperLib.Statistics.em_unit_contraction_of_sparse_gram_and_score`: deterministic local EM
  contraction under true-parameter score and uniform sparse Gram bounds.
- `PaperLib.Statistics.em_unit_one_step_of_full_gram`: deterministic small-sample one-step EM
  stability under a full Gram operator-norm bound.

## References

- S. Balakrishnan, M. J. Wainwright, and B. Yu, *Statistical guarantees for the EM algorithm:
  From population to sample-based analysis*, Ann. Statist. **45** (2017), no. 1, 77–120,
  doi:10.1214/16-AOS1435.
- M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, ISBN 978-1-108-49802-9.
-/

public section

namespace PaperLib.Statistics

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Covering-net Gram bound and binomial entropy bound -/

/-- A `(1/4)`-cover of the unit sphere controls the quadratic form `∑ i ∈ S, ⟪v, z i⟫^2`
uniformly over all unit vectors `v`, up to a factor of `2`. -/
theorem sum_inner_sq_le_two_mul_of_sphere_quarter_cover {d n : ℕ}
    {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hcov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere 0 1) (N : Set (EuclideanSpace ℝ (Fin d))))
    (S : Finset (Fin n)) (z : Fin n → EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hbd : ∀ u ∈ N, ∑ i ∈ S, inner ℝ u (z i) ^ 2 ≤ M)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤ 2 * M := by
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun i ↦ if i ∈ S then inner ℝ w (z i) else 0)
      map_add' := fun x y ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp [inner_add_left]
      map_smul' := fun c x ↦ by
        ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp [inner_smul_left] }
  have hA_sq : ∀ w, ‖A w‖ ^ 2 = ∑ i ∈ S, inner ℝ w (z i) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    trans ∑ i : Fin n, if i ∈ S then inner ℝ w (z i) ^ 2 else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖if i ∈ S then inner ℝ w (z i) else 0‖ ^ 2 = _; split_ifs <;> simp
    · simp
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn
      ⟨v, by simpa using hv⟩ A.continuous_of_finiteDimensional.norm.continuousOn
  have hA_le : ∀ w : EuclideanSpace ℝ (Fin d), ‖A w‖ ≤ ‖w‖ * ‖A v₀‖ := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have h1 : ‖A (‖w‖⁻¹ • w)‖ ≤ ‖A v₀‖ :=
        hv₀_max (by simp [norm_smul, inv_mul_cancel₀ hw_pos.ne'])
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)] at h1
      exact (inv_mul_le_iff₀ hw_pos).mp h1
  obtain ⟨u, hu_mem, hdist⟩ := hcov hv₀_mem
  have hdiff : ‖v₀ - u‖ ≤ 1 / 4 := by
    have hle : dist v₀ u ≤ ((1 / 4 : ℝ≥0) : ℝ) := by exact_mod_cast (edist_le_coe.mp hdist)
    rw [dist_eq_norm] at hle; simpa using hle
  have htri : ‖A v₀‖ ≤ ‖A u‖ + (1 / 4) * ‖A v₀‖ := by
    have h1 : ‖A v₀‖ ≤ ‖A u‖ + ‖A (v₀ - u)‖ := by
      simpa [← map_add, add_sub_cancel] using norm_add_le (A u) (A (v₀ - u))
    have h2 : ‖A (v₀ - u)‖ ≤ (1 / 4) * ‖A v₀‖ :=
      (hA_le (v₀ - u)).trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
    linarith
  have hv_le : ‖A v‖ ≤ ‖A v₀‖ := hv₀_max (by simpa using hv)
  have hu_sq : ‖A u‖ ^ 2 ≤ M := by rw [hA_sq]; exact hbd u (Finset.mem_coe.mp hu_mem)
  rw [← hA_sq]
  have h1 : ‖A v‖ ^ 2 ≤ ‖A v₀‖ ^ 2 := by nlinarith [norm_nonneg (A v), norm_nonneg (A v₀)]
  have h2 : ‖A v₀‖ ^ 2 ≤ (16 / 9) * ‖A u‖ ^ 2 := by
    nlinarith [norm_nonneg (A v₀), norm_nonneg (A u)]
  nlinarith

/-- Standard Stirling-type binomial upper bound `C(n, k) ≤ (e * n / k)^k` for `1 ≤ k ≤ n`. -/
theorem choose_le_exp_mul_div_pow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (k : ℝ) / (n : ℝ)
  have hterm : (Nat.choose n k : ℝ) * x ^ k ≤ (x + 1) ^ n := by
    rw [add_pow]
    simpa [mul_comm] using Finset.single_le_sum (s := Finset.range (n + 1))
      (f := fun m ↦ x ^ m * 1 ^ (n - m) * (Nat.choose n m : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  have hexp : (x + 1) ^ n ≤ (Real.exp 1) ^ k :=
    (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans_eq <| by
      rw [← Real.exp_nat_mul, show (n : ℝ) * x = (k : ℝ) by dsimp [x]; field_simp,
        ← Real.exp_nat_mul, mul_one]
  refine ((le_div_iff₀ (pow_pos (div_pos hk_pos hn_pos) k)).mpr (hterm.trans hexp)).trans_eq ?_
  rw [← div_pow]; congr 1; field_simp

/-! ### Uniform sparse Gram tail bound for independent standard Gaussians -/

private lemma tail_sum_inner_sq_gaussian {d n : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (S : Finset (Fin n)) (t : ℝ) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).real
      {z : Fin n → EuclideanSpace ℝ (Fin d) | t ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2} ≤
      Real.exp (-t / 4 + (S.card : ℝ)) := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  let γn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ γ
  have hmap : γ.map (fun y ↦ inner ℝ u y) = gaussianReal 0 1 := by
    simpa [γ, hu] using TauCeti.Probability.map_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) u (Matrix.PosSemidef.one (n := Fin d) (R := ℝ))
  have hmeas : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u y :=
    (continuous_const.inner continuous_id).measurable
  have hcont : Continuous fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2)) := by fun_prop
  have hint_u : (1 / 4 : ℝ) ∈ integrableExpSet (fun y ↦ inner ℝ u y ^ 2) γ := by
    have h1 := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (1 / 4)).mpr
      (by norm_num)
    rw [integrableExpSet, Set.mem_ofPred_eq, ← hmap] at h1
    simpa [integrableExpSet, Function.comp_def] using
      (integrable_map_measure hcont.aestronglyMeasurable hmeas.aemeasurable).mp h1
  have hmgf_u : mgf (fun y ↦ inner ℝ u y ^ 2) γ (1 / 4) ≤ Real.exp 1 := by
    have hmgf_eq : mgf (fun y ↦ inner ℝ u y ^ 2) γ (1 / 4) =
        mgf (fun x : ℝ ↦ (1 : ℝ) * x ^ 2) (gaussianReal 0 1) (1 / 4) := by
      rw [mgf, mgf, ← hmap, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]; simp
    rw [hmgf_eq, TauCeti.Probability.mgf_mul_sq_gaussianReal (by norm_num),
      show (1 - 2 * (1 / 4 : ℝ) * 1 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : -(-1 / 2 : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith [Real.add_one_le_exp (1 : ℝ)])
  let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i y ↦ if i ∈ S then inner ℝ u y ^ 2 else 0
  have hint_sum : (1 / 4 : ℝ) ∈ integrableExpSet (fun z ↦ ∑ i : Fin n, f i (z i)) γn := by
    rw [TauCeti.integrableExpSet_sum_pi]
    refine Set.mem_iInter.mpr fun i ↦ ?_
    by_cases hi : i ∈ S
    · simpa [f, hi] using hint_u
    · simp only [f, hi, ↓reduceIte, integrableExpSet, Set.mem_ofPred_eq, mul_zero, Real.exp_zero]
      exact integrable_const (1 : ℝ)
  have hmgf_sum : mgf (fun z ↦ ∑ i : Fin n, f i (z i)) γn (1 / 4) ≤ Real.exp (S.card : ℝ) := by
    rw [TauCeti.mgf_sum_pi]
    exact (Finset.prod_le_prod₀ (g := fun i ↦ if i ∈ S then Real.exp 1 else 1)
      (fun _ _ ↦ mgf_nonneg) fun i _ ↦ by
        by_cases hi : i ∈ S
        · simpa [f, hi] using hmgf_u
        · simp [f, hi, mgf]).trans_eq (by simp [← Real.exp_nat_mul])
  change γn.real _ ≤ _
  rw [show {z : Fin n → EuclideanSpace ℝ (Fin d) | t ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2} =
      {z : Fin n → EuclideanSpace ℝ (Fin d) | t ≤ ∑ i : Fin n, f i (z i)} by ext z; simp [f]]
  exact (ProbabilityTheory.measure_ge_le_exp_mul_mgf t (by norm_num) hint_sum).trans <|
    (mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; ring_nf)

private lemma sum_exp_neg_Icc_le_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ)) ≤ 1 := by
  let r : ℝ := Real.exp (-1)
  have hr_pos : 0 < r := Real.exp_pos (-1)
  have hr_le : r ≤ 1 / 2 := by
    simpa [r, Real.exp_neg] using
      inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ)) =
      r * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun a ha b hb hab ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        by omega⟩)
      (fun k hk ↦ by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
        rw [Nat.cast_sub (Finset.mem_Icc.mp hk).1, Nat.cast_one]; ring)
  rw [hsum_eq, geom_sum_eq (by linarith : r ≠ 1)]
  have h1r : 0 < 1 - r := by linarith
  have hquot : (r ^ n - 1) / (r - 1) ≤ 1 / (1 - r) := by
    rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by rw [← neg_div_neg_eq]; ring_nf]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le n]) h1r.le
  exact (mul_le_mul_of_nonneg_left hquot hr_pos.le).trans
    (by rw [show r * (1 / (1 - r)) = r / (1 - r) by ring]; exact (div_le_one h1r).mpr (by linarith))

private lemma exists_quarter_cover_card_le_exp (d : ℕ) :
    ∃ N₁ : Finset (EuclideanSpace ℝ (Fin d)),
      (N₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere 0 1) (N₁ : Set (EuclideanSpace ℝ (Fin d))) ∧
      (N₁.card : ℝ) ≤ Real.exp (3 * (d : ℝ)) := by
  obtain ⟨N₁, hsub, hcov, hcard⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d))
      (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d by simp,
    show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ) : ℝ) = 9 by norm_num] at hcard
  have h9_le : (9 : ℝ) ≤ Real.exp 3 := by
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (2.71 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
  exact ⟨N₁, hsub, hcov, hcard.trans <| (pow_le_pow_left₀ (by norm_num) h9_le d).trans_eq
    (by rw [← Real.exp_nat_mul]; ring_nf)⟩

private lemma sparse_gram_card_k_tail_bound {d n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {δ : ℝ} (hδ₀ : 0 < δ) {N₁ : Finset (EuclideanSpace ℝ (Fin d))}
    (hN₁_sub : (N₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    (hN₁_le : (N₁.card : ℝ) ≤ Real.exp (3 * (d : ℝ))) :
    let M : ℝ := 4 * (3 * (d : ℝ) + (k : ℝ) * (3 + Real.log ((n : ℝ) / (k : ℝ))) + Real.log (8 / δ))
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).real
      (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ⋃ u ∈ N₁,
        {z : Fin n → EuclideanSpace ℝ (Fin d) | M ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2}) ≤
      Real.exp (-(k : ℝ)) * (δ / 8) := by
  intro M
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hchoose : (Nat.choose n k : ℝ) ≤
      Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / (k : ℝ)))) :=
    (choose_le_exp_mul_div_pow hk1 hkn).trans_eq <| by
      rw [show Real.exp 1 * (n : ℝ) / (k : ℝ) = Real.exp (1 + Real.log ((n : ℝ) / (k : ℝ))) by
        rw [Real.exp_add, Real.exp_log (div_pos hn_pos hk_pos), mul_div_assoc], ← Real.exp_nat_mul]
  let γn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin n ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  have h1 : γn.real (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ⋃ u ∈ N₁,
      {z | M ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2}) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ u ∈ N₁, γn.real {z | M ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2} :=
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
  have h2 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ u ∈ N₁, γn.real {z | M ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2} ≤
      (Nat.choose n k : ℝ) * (N₁.card : ℝ) * Real.exp (-M / 4 + (k : ℝ)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ ∑ _u ∈ N₁, Real.exp (-M / 4 + (k : ℝ)))
      fun S hS ↦ Finset.sum_le_sum fun u hu ↦ ?_).trans_eq ?_
    · have hu_norm : ‖u‖ = 1 := by simpa using hN₁_sub (Finset.mem_coe.mpr hu)
      rw [← (Finset.mem_powersetCard.mp hS).2]
      exact tail_sum_inner_sq_gaussian u hu_norm S M
    · simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
  have h3 : (Nat.choose n k : ℝ) * (N₁.card : ℝ) * Real.exp (-M / 4 + (k : ℝ)) ≤
      Real.exp (-(k : ℝ)) * (δ / 8) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hchoose hN₁_le (Nat.cast_nonneg _) (Real.exp_nonneg _))
      (Real.exp_nonneg _)).trans_eq <| by
        rw [← Real.exp_add, ← Real.exp_add,
          show (k : ℝ) * (1 + Real.log ((n : ℝ) / (k : ℝ))) + 3 * (d : ℝ) +
              (-M / 4 + (k : ℝ)) = -(k : ℝ) + -Real.log (8 / δ) by dsimp [M]; ring,
          Real.exp_add, Real.exp_neg (Real.log (8 / δ)),
          Real.exp_log (by positivity : 0 < 8 / δ), inv_div]
  exact h1.trans (h2.trans h3)

/-- Uniform sparse Gram upper bound for `n` i.i.d. standard Gaussian vectors in `ℝ^d`:
for every `δ > 0`, the failure event that some nonempty subset `S ⊆ Fin n` and unit vector
`v ∈ ℝ^d` violate `∑ i ∈ S, ⟪v, z i⟫^2 ≤ 8 (3d + |S|(3 + log(n / |S|)) + log(8 / δ))` has
probability at most `δ / 8`. -/
theorem uniform_sparse_gram_gaussian_bound {d n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ₀ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).real
      {z : Fin n → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ (S : Finset (Fin n)), S.Nonempty →
          ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
            ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
              8 * (3 * (d : ℝ) + (S.card : ℝ) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) +
                Real.log (8 / δ))} ≤
      δ / 8 := by
  obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_le⟩ := exists_quarter_cover_card_le_exp d
  let M : ℕ → ℝ := fun k ↦
    4 * (3 * (d : ℝ) + (k : ℝ) * (3 + Real.log ((n : ℝ) / (k : ℝ))) + Real.log (8 / δ))
  let Bad : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {z | ¬ ∀ (S : Finset (Fin n)), S.Nonempty → ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
        8 * (3 * (d : ℝ) + (S.card : ℝ) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) +
          Real.log (8 / δ))}
  have hsub : Bad ⊆ ⋃ k ∈ Finset.Icc 1 n, ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ⋃ u ∈ N₁, {z : Fin n → EuclideanSpace ℝ (Fin d) | M k ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2} := by
    intro z hz
    simp only [Bad, Set.mem_ofPred_eq, not_forall, not_le] at hz
    obtain ⟨S, hSne, v, hv, hgt⟩ := hz
    have hk_mem : S.card ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr hSne, by simpa using Finset.card_le_univ S⟩
    have hnot_all : ¬ ∀ u ∈ N₁, ∑ i ∈ S, inner ℝ u (z i) ^ 2 ≤ M S.card := fun hall ↦ by
      have hbd := sum_inner_sq_le_two_mul_of_sphere_quarter_cover hN₁_cov S z hall v hv
      dsimp [M] at hbd; linarith
    push Not at hnot_all
    obtain ⟨u, huN, hu_gt⟩ := hnot_all
    exact Set.mem_biUnion hk_mem <| Set.mem_biUnion
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩) <| Set.mem_biUnion huN hu_gt.le
  let γn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin n ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  change γn.real Bad ≤ δ / 8
  calc γn.real Bad
      ≤ γn.real (⋃ k ∈ Finset.Icc 1 n, ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ⋃ u ∈ N₁, {z | M k ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2}) :=
        measureReal_mono hsub (measure_ne_top γn _)
    _ ≤ ∑ k ∈ Finset.Icc 1 n, γn.real (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ⋃ u ∈ N₁, {z | M k ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ)) * (δ / 8) := Finset.sum_le_sum fun k hk ↦
          sparse_gram_card_k_tail_bound hn (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
            hδ₀ hN₁_sub hN₁_le
    _ = (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ))) * (δ / 8) := by rw [← Finset.sum_mul]
    _ ≤ δ / 8 := by
        simpa using mul_le_mul_of_nonneg_right (sum_exp_neg_Icc_le_one n)
          (by positivity : 0 ≤ δ / 8)

/-! ### Deterministic local EM contraction and one-step stability -/

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [abs_le]; have h2 := Real.tanh_lt_one (-x); rw [Real.tanh_neg] at h2
  exact ⟨by linarith, (Real.tanh_lt_one x).le⟩

private lemma ball_inner_bounds {d : ℕ} {θStar θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Metric.closedBall θStar (‖θStar‖ / 4)) :
    (3 / 4) * ‖θStar‖ ≤ ‖θ‖ ∧ ‖θ‖ ≤ (5 / 4) * ‖θStar‖ ∧
      (3 / 4) * ‖θStar‖ ^ 2 ≤ inner ℝ θ θStar := by
  have hdist : ‖θ - θStar‖ ≤ ‖θStar‖ / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
  have hlow : (3 / 4) * ‖θStar‖ ≤ ‖θ‖ := by
    have := norm_sub_norm_le θStar θ; rw [norm_sub_rev] at this; linarith
  have hhigh : ‖θ‖ ≤ (5 / 4) * ‖θStar‖ := by
    have := norm_add_le (θ - θStar) θStar; rw [sub_add_cancel] at this; linarith
  have hcs : |inner ℝ (θ - θStar) θStar| ≤ ‖θStar‖ ^ 2 / 4 :=
    (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg θStar])
  have hdecomp : inner ℝ θ θStar = ‖θStar‖ ^ 2 + inner ℝ (θ - θStar) θStar := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]; ring
  exact ⟨hlow, hhigh, by linarith [(abs_le.mp hcs).1]⟩

private lemma inner_pos_of_small_noise {d : ℕ} {θStar θ z : EuclideanSpace ℝ (Fin d)}
    (hη : 0 < ‖θStar‖) (hθ : θ ∈ Metric.closedBall θStar (‖θStar‖ / 4))
    (hz : |inner ℝ (‖θ‖⁻¹ • θ) z| ≤ (2 / 5) * ‖θStar‖) :
    (1 / 4) * ‖θStar‖ ^ 2 ≤ inner ℝ θ (θStar + z) := by
  obtain ⟨hlow, hhigh, hinner⟩ := ball_inner_bounds hθ
  have hθ_pos : 0 < ‖θ‖ := by linarith
  have hθz : |inner ℝ θ z| ≤ (1 / 2) * ‖θStar‖ ^ 2 := by
    rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos (inv_pos.mpr hθ_pos)] at hz
    have h1 := (inv_mul_le_iff₀ hθ_pos).mp hz; nlinarith
  rw [inner_add_right]; linarith [(abs_le.mp hθz).1]

private lemma sum_sq_filter_gt_ge {d n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (u : EuclideanSpace ℝ (Fin d)) (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    let S := Finset.univ.filter fun i ↦ (2 / 5) * η < |inner ℝ u (z i)|
    (4 / 25) * η ^ 2 * (S.card : ℝ) ≤ ∑ i ∈ S, inner ℝ u (z i) ^ 2 := by
  intro S
  refine (by simp [mul_comm] : (4 / 25) * η ^ 2 * (S.card : ℝ) =
    ∑ _i ∈ S, ((4 / 25) * η ^ 2)).trans_le (Finset.sum_le_sum fun i hi ↦ ?_)
  have hlt : (2 / 5) * η < |inner ℝ u (z i)| := (Finset.mem_filter.mp hi).2
  simpa [sq_abs] using (by nlinarith [abs_nonneg (inner ℝ u (z i))] :
    (4 / 25) * η ^ 2 ≤ |inner ℝ u (z i)| ^ 2)

private lemma log_40_mul_sq_le {η : ℝ} (hη : 100 ≤ η) :
    Real.log (40 * η ^ 2) ≤ 12 + (2 / 25) * η := by
  have he4 : (40 : ℝ) < Real.exp 4 := by
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (2.71 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
  have hlog40 : Real.log 40 ≤ 4 := (Real.log_le_iff_le_exp (by norm_num)).mpr he4.le
  have hlog25 : Real.log 25 ≤ 4 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have hlog_eta : Real.log (η / 25) ≤ η / 25 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < η / 25)]
  rw [show 40 * η ^ 2 = 40 * (25 * (η / 25)) ^ 2 by ring,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by linarith)]
  push_cast; linarith

private lemma sparse_outlier_bounds {d n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 100 ≤ η)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hSparse : ∀ (S : Finset (Fin n)), S.Nonempty →
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (n : ℝ)⁻¹ * ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
          1 / 500 + 8 * ((S.card : ℝ) / (n : ℝ)) * (3 + Real.log ((n : ℝ) / (S.card : ℝ)))) :
    let S := Finset.univ.filter fun i ↦ (2 / 5) * η < |inner ℝ u (z i)|
    (S.card : ℝ) / (n : ℝ) ≤ 1 / (40 * η ^ 2) ∧
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (n : ℝ)⁻¹ * ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤ 3 / 250 := by
  intro S
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hη_pos : 0 < η := by linarith
  let p : ℝ := (S.card : ℝ) / (n : ℝ)
  have hp_le : p ≤ 1 / (40 * η ^ 2) := by
    by_contra hgt; push Not at hgt
    have hp_pos : 0 < p := lt_trans (by positivity) hgt
    have hSne : S.Nonempty := by simpa [p, div_mul_cancel₀ _ hn_pos.ne'] using mul_pos hp_pos hn_pos
    have hlow : (4 / 25) * η ^ 2 * p ≤ (n : ℝ)⁻¹ * ∑ i ∈ S, inner ℝ u (z i) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (sum_sq_filter_gt_ge hη_pos.le u z)
        (inv_nonneg.mpr hn_pos.le)
      linarith [show (4 / 25) * η ^ 2 * p = (n : ℝ)⁻¹ * ((4 / 25) * η ^ 2 * (S.card : ℝ)) by
        dsimp [p]; ring]
    have hlog_inv : Real.log ((n : ℝ) / (S.card : ℝ)) ≤ 12 + (2 / 25) * η := by
      rw [show (n : ℝ) / (S.card : ℝ) = 1 / p by dsimp [p]; field_simp]
      exact (Real.log_le_log (by positivity) ((div_lt_iff₀ hp_pos).mpr
        (by linarith [(div_lt_iff₀ (by positivity : 0 < 40 * η ^ 2)).mp hgt])).le).trans
        (log_40_mul_sq_le hη)
    have h8log : 8 * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) ≤ (2 / 25) * η ^ 2 := by nlinarith
    have hcomb : (4 / 25) * η ^ 2 * p ≤ 1 / 500 + (2 / 25) * η ^ 2 * p :=
      hlow.trans ((hSparse S hSne u hu).trans (by nlinarith))
    exact not_le_of_gt hgt ((le_div_iff₀ (by positivity : 0 < 40 * η ^ 2)).mpr (by linarith))
  refine ⟨hp_le, fun v hv ↦ ?_⟩
  by_cases hSne : S.Nonempty
  · have hup := hSparse S hSne v hv
    have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)) hn_pos
    let t : ℝ := 1 / (40 * η ^ 2 * p)
    have ht_pos : 0 < t := by positivity
    have hlog_bd : Real.log ((n : ℝ) / (S.card : ℝ)) ≤ 12 + (2 / 25) * η + t := by
      rw [show (n : ℝ) / (S.card : ℝ) = (40 * η ^ 2) * t by dsimp [p, t]; field_simp,
        Real.log_mul (by positivity) ht_pos.ne']
      linarith [log_40_mul_sq_le hη, Real.log_le_sub_one_of_pos ht_pos]
    have hpt : p * t = 1 / (40 * η ^ 2) := by dsimp [t]; field_simp
    have h1 : 8 * p * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) ≤
        8 * p * (15 + (2 / 25) * η) + 8 * (1 / (40 * η ^ 2)) := by nlinarith
    have h2 : p * (15 + (2 / 25) * η) ≤ (1 / (40 * η ^ 2)) * (15 + (2 / 25) * η) :=
      mul_le_mul_of_nonneg_right hp_le (by positivity)
    have h3 : 8 * ((1 / (40 * η ^ 2)) * (15 + (2 / 25) * η)) + 8 * (1 / (40 * η ^ 2)) ≤
      1 / 100 := by
      rw [show 8 * ((1 / (40 * η ^ 2)) * (15 + (2 / 25) * η)) + 8 * (1 / (40 * η ^ 2)) =
        (8 * (16 + (2 / 25) * η)) / (40 * η ^ 2) by ring,
        div_le_iff₀ (by positivity : 0 < 40 * η ^ 2)]
      nlinarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; norm_num

private lemma em_fderiv_hasFDerivAt {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    let c : Fin n → ℝ := fun i ↦ 1 / Real.cosh (inner ℝ θ (x i)) ^ 2
    let D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (n : ℝ)⁻¹ • ∑ i : Fin n, (c i • innerSL ℝ (x i)).smulRight (x i)
    HasFDerivAt
      (fun w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ w (x i)) • x i) D θ ∧
    ∀ w v, inner ℝ w (D v) = (n : ℝ)⁻¹ * ∑ i : Fin n, c i * inner ℝ v (x i) * inner ℝ w (x i) := by
  intro c D
  refine ⟨HasFDerivAt.const_smul (HasFDerivAt.fun_sum fun i _ ↦ ?_) (n : ℝ)⁻¹, fun w v ↦ ?_⟩
  · have hL : HasFDerivAt (fun w ↦ inner ℝ w (x i)) (innerSL ℝ (x i)) θ := by
      simpa [real_inner_comm] using (innerSL ℝ (x i)).hasFDerivAt
    exact ((Real.hasDerivAt_tanh (inner ℝ θ (x i))).comp_hasFDerivAt θ hL).smul_const (x i)
  · have hDv : D v = (n : ℝ)⁻¹ • ∑ i : Fin n, (c i * inner ℝ v (x i)) • x i := by
      simp only [D, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm]
    rw [hDv, inner_smul_right, inner_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]

private lemma em_fderiv_opNorm_le_half {d n : ℕ} (hn : 1 ≤ n)
    {θStar θ : EuclideanSpace ℝ (Fin d)} (hsnr : 100 ≤ ‖θStar‖)
    (hθ : θ ∈ Metric.closedBall θStar (‖θStar‖ / 4))
    {z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hFull : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      (n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ v (z i) ^ 2 ≤ 25)
    (hSparse : ∀ (S : Finset (Fin n)), S.Nonempty →
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (n : ℝ)⁻¹ * ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
          1 / 500 + 8 * ((S.card : ℝ) / (n : ℝ)) * (3 + Real.log ((n : ℝ) / (S.card : ℝ)))) :
    ∃ D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      HasFDerivAt
        (fun w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
          Real.tanh (inner ℝ w (θStar + z i)) • (θStar + z i)) D θ ∧
      ‖D‖ ≤ 1 / 2 := by
  let η : ℝ := ‖θStar‖; have hη : 100 ≤ η := hsnr; have hη_pos : 0 < η := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ θStar + z i
  let c : Fin n → ℝ := fun i ↦ 1 / Real.cosh (inner ℝ θ (x i)) ^ 2
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (n : ℝ)⁻¹ • ∑ i : Fin n, (c i • innerSL ℝ (x i)).smulRight (x i)
  obtain ⟨hhas, hD_inner⟩ := em_fderiv_hasFDerivAt x θ
  refine ⟨D, hhas, ?_⟩
  have hdiag : ∀ v, inner ℝ v (D v) = (n : ℝ)⁻¹ * ∑ i : Fin n, c i * inner ℝ v (x i) ^ 2 :=
    fun v ↦ by rw [hD_inner]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨hθ_low, _, _⟩ := ball_inner_bounds hθ
  have hθ_pos : 0 < ‖θ‖ := by linarith
  let u : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hθ_pos.ne']
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ (2 / 5) * η < |inner ℝ u (z i)|
  obtain ⟨hp_le, hS_gram⟩ := sparse_outlier_bounds hn hη hu hSparse
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦ div_nonneg zero_le_one (sq_nonneg _)
  have hc_le_one : ∀ i, c i ≤ 1 := fun i ↦ (div_le_one (pow_pos (Real.cosh_pos _) 2)).mpr
    (by nlinarith [Real.one_le_cosh (inner ℝ θ (x i))])
  have hc_compl : ∀ i ∉ S, c i ≤ 64 / η ^ 4 := fun i hi ↦ by
    have hpos_in : (1 / 4) * η ^ 2 ≤ inner ℝ θ (x i) :=
      inner_pos_of_small_noise hη_pos hθ (le_of_not_gt (by simpa [S] using hi))
    have h1 := Real.one_sub_tanh_sq_le (inner ℝ θ (x i)); rw [Real.one_sub_tanh_sq] at h1
    have hc_exp : c i ≤ 4 * Real.exp (-(η ^ 2 / 2)) :=
      h1.trans (by gcongr; rw [abs_of_nonneg (by nlinarith)]; linarith)
    have hexp_low : η ^ 4 / 16 ≤ Real.exp (η ^ 2 / 2) := by
      have hsq : (η ^ 2 / 4) ^ 2 ≤ (Real.exp (η ^ 2 / 4)) ^ 2 := by
        nlinarith [Real.add_one_le_exp (η ^ 2 / 4)]
      have he2 : (Real.exp (η ^ 2 / 4)) ^ 2 = Real.exp (η ^ 2 / 2) := by
        rw [sq, ← Real.exp_add]; ring_nf
      linarith
    exact hc_exp.trans <| (by rw [Real.exp_neg, ← div_eq_mul_inv] :
      4 * Real.exp (-(η ^ 2 / 2)) = 4 / Real.exp (η ^ 2 / 2)).trans_le <|
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hexp_low).trans_eq (by ring)
  have hquad : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → inner ℝ v (D v) ≤ 1 / 2 := fun v hv ↦ by
    have hxv : ∀ i, inner ℝ v (x i) ^ 2 ≤ 2 * η ^ 2 + 2 * inner ℝ v (z i) ^ 2 := fun i ↦ by
      have hvθ_sq : inner ℝ v θStar ^ 2 ≤ η ^ 2 := sq_le_sq.mpr
        (by rw [abs_of_nonneg hη_pos.le]; simpa [hv, η] using abs_real_inner_le_norm v θStar)
      rw [show inner ℝ v (x i) = inner ℝ v θStar + inner ℝ v (z i) by simp [x, inner_add_right]]
      nlinarith [sq_nonneg (inner ℝ v θStar - inner ℝ v (z i))]
    have hS_part : (n : ℝ)⁻¹ * ∑ i ∈ S, c i * inner ℝ v (x i) ^ 2 ≤ 1 / 20 + 6 / 250 := by
      have hsum_le : ∑ i ∈ S, c i * inner ℝ v (x i) ^ 2 ≤
          (S.card : ℝ) * (2 * η ^ 2) + 2 * ∑ i ∈ S, inner ℝ v (z i) ^ 2 :=
        (Finset.sum_le_sum (g := fun i ↦ 2 * η ^ 2 + 2 * inner ℝ v (z i) ^ 2) fun i _ ↦
          (mul_le_mul_of_nonneg_right (hc_le_one i) (sq_nonneg _)).trans
            (by linarith [hxv i])).trans_eq
          (by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum])
      have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      have hp2 : 2 * η ^ 2 * ((S.card : ℝ) / (n : ℝ)) ≤ 1 / 20 := by
        have := mul_le_mul_of_nonneg_left hp_le (by positivity : 0 ≤ 2 * η ^ 2)
        linarith [show 2 * η ^ 2 * (1 / (40 * η ^ 2)) = 1 / 20 by field_simp; ring]
      have hsg := hS_gram v hv
      linarith [show (n : ℝ)⁻¹ * ((S.card : ℝ) * (2 * η ^ 2) + 2 * ∑ i ∈ S, inner ℝ v (z i) ^ 2) =
        2 * η ^ 2 * ((S.card : ℝ) / (n : ℝ)) + 2 * ((n : ℝ)⁻¹ * ∑ i ∈ S, inner ℝ v (z i) ^ 2) by
          ring]
    have hSc_part : (n : ℝ)⁻¹ * ∑ i ∈ Sᶜ, c i * inner ℝ v (x i) ^ 2 ≤ 1 / 50 + 1 / 10000 := by
      have hsum_le : ∑ i ∈ Sᶜ, c i * inner ℝ v (x i) ^ 2 ≤
          (64 / η ^ 4) * ∑ i : Fin n, (2 * η ^ 2 + 2 * inner ℝ v (z i) ^ 2) :=
        (Finset.sum_le_sum fun i hi ↦
          mul_le_mul (hc_compl i (by simpa using hi)) (hxv i) (sq_nonneg _) (by positivity)).trans
        <| (Finset.mul_sum _ _ _).symm.trans_le <| mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity)
          (by positivity)
      have hfull_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * η ^ 2 + 2 * inner ℝ v (z i) ^ 2) ≤
          2 * η ^ 2 + 50 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
        linarith [hFull v hv]
      have h1 : (n : ℝ)⁻¹ * ∑ i ∈ Sᶜ, c i * inner ℝ v (x i) ^ 2 ≤ (64 / η ^ 4) * (2 * η ^ 2 + 50) :=
        (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans
          (by rw [← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]; gcongr)
      exact h1.trans <| by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < η ^ 4)]
        have : 10000 ≤ η ^ 2 := by nlinarith
        nlinarith
    rw [hdiag, ← Finset.sum_add_sum_compl S, mul_add]; linarith
  refine ContinuousLinearMap.opNorm_le_bound D (by norm_num) fun v ↦ ?_
  by_cases hDv : D v = 0
  · simp [hDv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hDv (by simp [hv0])
    have hDv_pos : 0 < ‖D v‖ := norm_pos_iff.mpr hDv
    let v' : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    let w' : EuclideanSpace ℝ (Fin d) := ‖D v‖⁻¹ • D v
    have hv' : ‖v'‖ = 1 := by simp [v', norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hw' : ‖w'‖ = 1 := by simp [w', norm_smul, inv_mul_cancel₀ hDv_pos.ne']
    have hbilin : inner ℝ w' (D v') ≤ 1 / 2 := by
      have hsum_amgm : ∑ i : Fin n, c i * inner ℝ v' (x i) * inner ℝ w' (x i) ≤
          (1 / 2) * (∑ i : Fin n, c i * inner ℝ v' (x i) ^ 2 +
            ∑ i : Fin n, c i * inner ℝ w' (x i) ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsq : inner ℝ v' (x i) * inner ℝ w' (x i) ≤
            (inner ℝ v' (x i) ^ 2 + inner ℝ w' (x i) ^ 2) / 2 := by
          nlinarith [sq_nonneg (inner ℝ v' (x i) - inner ℝ w' (x i))]
        nlinarith [hc_nonneg i]
      rw [hD_inner]
      have := mul_le_mul_of_nonneg_left hsum_amgm (inv_nonneg.mpr hn_pos.le)
      linarith [hquad v' hv', hquad w' hw', hdiag v', hdiag w']
    have hnorm_eq : ‖D v‖ = ‖v‖ * inner ℝ w' (D v') := by
      have h1 : inner ℝ w' (D v) = ‖D v‖ := by
        simp only [w', inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; field_simp
      rw [← h1, show D v = ‖v‖ • D v' by simp [v', map_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne'],
        inner_smul_right]
    rw [hnorm_eq]; nlinarith

/-- Deterministic local geometric contraction of the symmetric two-component Gaussian mixture
EM trajectory under the uniform sparse Gram bound and score-concentration bound at `θStar`. -/
theorem em_unit_contraction_of_sparse_gram_and_score {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hn_large : 40000 * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ))
    {θStar θ₀ : EuclideanSpace ℝ (Fin d)} (hsnr : 100 ≤ ‖θStar‖)
    (hinit : ‖θ₀ - θStar‖ ≤ ‖θStar‖ / 4)
    {z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hScore :
      ‖(n : ℝ)⁻¹ • (∑ i : Fin n,
          Real.tanh (inner ℝ θStar (θStar + z i)) • (θStar + z i)) - θStar‖ ≤
        16 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)))
    (hGram :
      ∀ (S : Finset (Fin n)), S.Nonempty →
        ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
          ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
            8 * (3 * (d : ℝ) + (S.card : ℝ) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) +
              Real.log (8 / δ)))
    {θSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hTraj : ∀ t : ℕ, θSeq (t + 1) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ (θSeq t) (θStar + z i)) • (θStar + z i))
    (hθ₀ : θSeq 0 = θ₀) (T : ℕ) :
    ‖θSeq T - θStar‖ ≤
      (1 / 2 : ℝ) ^ T * ‖θ₀ - θStar‖ +
        32 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) := by
  have hd_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_ge2 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ₀).mpr (by linarith)
  have hlog_inv_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    exact hlog2.le.trans (Real.log_le_log (by norm_num) hinv_ge2)
  have hlog8_le : Real.log (8 / δ) ≤ 4 * Real.log (1 / δ) := by
    have h8 : (8 : ℝ) ≤ (1 / δ) ^ 3 :=
      (by norm_num : (8 : ℝ) = 2 ^ 3).le.trans (pow_le_pow_left₀ (by norm_num) hinv_ge2 3)
    have hpow : 8 / δ ≤ (1 / δ) ^ 4 := by
      rw [show 8 / δ = 8 * (1 / δ) by ring, show (1 / δ) ^ 4 = (1 / δ) ^ 3 * (1 / δ) by ring]
      gcongr
    exact (Real.log_le_log (by positivity) hpow).trans (by rw [Real.log_pow]; norm_num)
  have hsmall_term : 8 * (3 * (d : ℝ) / (n : ℝ) + Real.log (8 / δ) / (n : ℝ)) ≤ 1 / 500 := by
    have h1 : 3 * (d : ℝ) / (n : ℝ) ≤ 3 / 20000 := (div_le_iff₀ hn_pos).mpr (by nlinarith)
    have h2 : Real.log (8 / δ) / (n : ℝ) ≤ 1 / 10000 := (div_le_iff₀ hn_pos).mpr (by nlinarith)
    linarith
  have hSparse : ∀ (S : Finset (Fin n)), S.Nonempty →
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (n : ℝ)⁻¹ * ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
          1 / 500 + 8 * ((S.card : ℝ) / (n : ℝ)) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) := by
    intro S hS v hv
    have h := mul_le_mul_of_nonneg_left (hGram S hS v hv) (inv_nonneg.mpr hn_pos.le)
    linarith [show (n : ℝ)⁻¹ * (8 * (3 * (d : ℝ) +
      (S.card : ℝ) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) + Real.log (8 / δ))) =
      8 * (3 * (d : ℝ) / (n : ℝ) + Real.log (8 / δ) / (n : ℝ)) +
        8 * ((S.card : ℝ) / (n : ℝ)) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) by ring]
  have hFull : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      (n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ v (z i) ^ 2 ≤ 25 := fun v hv ↦ by
    have h := hSparse Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) v hv
    simp only [Finset.card_univ, Fintype.card_fin, div_self hn_pos.ne', Real.log_one] at h; linarith
  let M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ w (θStar + z i)) • (θStar + z i)
  have hlip : ∀ θ ∈ Metric.closedBall θStar (‖θStar‖ / 4),
      ‖M θ - M θStar‖ ≤ (1 / 2 : ℝ) * ‖θ - θStar‖ := fun θ hθ ↦
    (convex_closedBall θStar (‖θStar‖ / 4)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦
        (em_fderiv_opNorm_le_half hn hsnr hw hFull hSparse).choose_spec.1.differentiableAt)
      (fun w hw ↦ by
        obtain ⟨D, hhas, hnorm⟩ := em_fderiv_opNorm_le_half hn hsnr hw hFull hSparse
        rwa [hhas.fderiv])
      (by simp only [Metric.mem_closedBall, dist_self]; positivity) hθ
  let ε : ℝ := 16 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ))
  have hε_le : ε ≤ ‖θStar‖ / 8 := by
    have hfrac : (d : ℝ) * Real.log (8 / δ) / (n : ℝ) ≤ 1 / 10000 :=
      (div_le_iff₀ hn_pos).mpr (by nlinarith)
    have hsqrt : Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) ≤ 1 / 100 :=
      (Real.sqrt_le_sqrt hfrac).trans_eq
        (by rw [show (1 / 10000 : ℝ) = (1 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    dsimp [ε]; linarith
  have hind : ∀ t : ℕ, ‖θSeq t - θStar‖ ≤ ‖θStar‖ / 4 ∧
      ‖θSeq t - θStar‖ ≤ (1 / 2 : ℝ) ^ t * ‖θ₀ - θStar‖ + 2 * ε := fun t ↦ by
    induction t with
    | zero =>
      rw [hθ₀]; exact ⟨hinit, by simp only [pow_zero, one_mul, le_add_iff_nonneg_right]; positivity⟩
    | succ t ih =>
      have hmem : θSeq t ∈ Metric.closedBall θStar (‖θStar‖ / 4) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using ih.1
      have hstep : ‖θSeq (t + 1) - θStar‖ ≤ (1 / 2 : ℝ) * ‖θSeq t - θStar‖ + ε := by
        rw [hTraj t]
        have htri : ‖M (θSeq t) - θStar‖ ≤ ‖M (θSeq t) - M θStar‖ + ‖M θStar - θStar‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (M (θSeq t) - M θStar) (M θStar - θStar)
        linarith [hlip (θSeq t) hmem, hScore]
      refine ⟨by linarith [ih.1, hε_le], ?_⟩
      rw [pow_succ']; linarith [ih.2]
  have hres := (hind T).2; dsimp [ε] at hres; linarith

private lemma norm_avg_smul_le_of_full_gram {d n : ℕ} (hn : 1 ≤ n)
    {z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hFullGram : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      ∑ i : Fin n, inner ℝ v (z i) ^ 2 ≤ 1000 ^ 2 * (d : ℝ))
    (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i • z i‖ ≤ 1000 * Real.sqrt ((d : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let w : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, a i • z i
  let R : ℝ := 1000 * Real.sqrt ((d : ℝ) / (n : ℝ))
  have hR_nonneg : 0 ≤ R := by positivity
  by_cases hw : w = 0
  · change ‖w‖ ≤ R; rw [hw, norm_zero]; exact hR_nonneg
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let v : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hw_pos.ne']
    have hnorm_eq : ‖w‖ = (n : ℝ)⁻¹ * ∑ i : Fin n, a i * inner ℝ v (z i) := by
      have h1 : inner ℝ v w = ‖w‖ := by
        simp only [v, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; field_simp
      rw [← h1]; dsimp [w]; rw [inner_smul_right, inner_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]
    have ha_sq : ∑ i : Fin n, a i ^ 2 ≤ (n : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦
        by nlinarith [(abs_le.mp (ha i)).1, (abs_le.mp (ha i)).2]).trans (by simp)
    have hsum_sq : (∑ i : Fin n, a i * inner ℝ v (z i)) ^ 2 ≤ (n : ℝ) * (1000 ^ 2 * (d : ℝ)) :=
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul ha_sq (hFullGram v hv) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le)
    have hw_sq : ‖w‖ ^ 2 ≤ R ^ 2 := by
      rw [hnorm_eq, mul_pow, show R ^ 2 = 1000 ^ 2 * ((d : ℝ) / (n : ℝ)) by
        dsimp [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]]
      exact (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)).trans_eq (by field_simp)
    change ‖w‖ ≤ R; nlinarith

/-- Deterministic one-step stability bound for the symmetric two-component Gaussian mixture EM
iteration in the small-sample regime `n < 30000 d` under a full Gram operator-norm bound. -/
theorem em_unit_one_step_of_full_gram {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hn_small : (n : ℝ) < 30000 * (d : ℝ))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {θStar θ₀ : EuclideanSpace ℝ (Fin d)}
    (hinit : ‖θ₀ - θStar‖ ≤ ‖θStar‖ / 4)
    {z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hFullGram : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      ∑ i : Fin n, inner ℝ v (z i) ^ 2 ≤ 1000 ^ 2 * (d : ℝ))
    {θSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hTraj : ∀ t : ℕ, θSeq (t + 1) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ (θSeq t) (θStar + z i)) • (θStar + z i))
    (hθ₀ : θSeq 0 = θ₀) (T : ℕ) :
    ‖θSeq T - θStar‖ ≤
      (1 / 2 : ℝ) ^ T * ‖θ₀ - θStar‖ +
        33000 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let R : ℝ := 1000 * Real.sqrt ((d : ℝ) / (n : ℝ))
  have hR_gt1 : 1 < R := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 40000)
      ((div_lt_div_iff₀ (by norm_num) hn_pos).mpr (by linarith) : 1 / 40000 < (d : ℝ) / (n : ℝ))
    rw [show (1 / 40000 : ℝ) = (1 / 200) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
    dsimp [R]; linarith
  have h33R_le : 33 * R ≤ 33000 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) := by
    have hlog_ge1 : 1 ≤ Real.log (8 / δ) := ((Real.lt_log_iff_exp_lt (by positivity)).mpr
      (by linarith [Real.exp_one_lt_d9, (lt_div_iff₀ hδ₀).mpr (by linarith : 8 * δ < 8)])).le
    have hinner : (d : ℝ) / (n : ℝ) ≤ (d : ℝ) * Real.log (8 / δ) / (n : ℝ) := by
      rw [mul_div_right_comm]; exact le_mul_of_one_le_right (by positivity) hlog_ge1
    have := Real.sqrt_le_sqrt hinner; dsimp [R]; linarith
  let M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ w (θStar + z i)) • (θStar + z i)
  have hM_norm : ∀ θ, ‖M θ - θStar‖ ≤
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 - Real.tanh (inner ℝ θ (θStar + z i)))) * ‖θStar‖ + R := by
    intro θ
    have hsplit : M θ - θStar =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (Real.tanh (inner ℝ θ (θStar + z i)) - 1)) • θStar +
          (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ θ (θStar + z i)) • z i := by
      have h1 : ∑ i : Fin n, Real.tanh (inner ℝ θ (θStar + z i)) • (θStar + z i) =
          (∑ i : Fin n, Real.tanh (inner ℝ θ (θStar + z i))) • θStar +
            ∑ i : Fin n, Real.tanh (inner ℝ θ (θStar + z i)) • z i := by
        simp only [smul_add, Finset.sum_add_distrib, Finset.sum_smul]
      dsimp [M]; rw [h1, smul_add, smul_smul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub,
        inv_mul_cancel₀ hn_pos.ne', sub_smul, one_smul]; abel
    have habs : |(n : ℝ)⁻¹ * ∑ i : Fin n, (Real.tanh (inner ℝ θ (θStar + z i)) - 1)| =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - Real.tanh (inner ℝ θ (θStar + z i))) := by
      rw [show ∑ i : Fin n, (Real.tanh (inner ℝ θ (θStar + z i)) - 1) =
          -(∑ i : Fin n, (1 - Real.tanh (inner ℝ θ (θStar + z i)))) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        mul_neg, abs_neg, abs_of_nonneg]
      exact mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun i _ ↦ by linarith [Real.tanh_lt_one (inner ℝ θ (θStar + z i))])
    have hnoise := norm_avg_smul_le_of_full_gram hn hFullGram
      (fun i ↦ Real.tanh (inner ℝ θ (θStar + z i))) fun _ ↦ abs_tanh_le_one _
    rw [hsplit]
    exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, habs]; linarith)
  have hRHS_ge : ∀ {x : ℝ}, x ≤ 33 * R →
      x ≤ (1 / 2 : ℝ) ^ T * ‖θ₀ - θStar‖ +
        33000 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) := fun hx ↦ by
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ T * ‖θ₀ - θStar‖ by positivity]
  by_cases hcase : ‖θStar‖ ≤ 16 * R
  · cases T with
    | zero => rw [hθ₀]; simpa using (by positivity :
        0 ≤ 33000 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)))
    | succ t =>
      rw [hTraj t]; refine hRHS_ge ?_
      have hsum2 : ∑ i : Fin n, (1 - Real.tanh (inner ℝ (θSeq t) (θStar + z i))) ≤ 2 * (n : ℝ) :=
        (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun i _ ↦
          by linarith [(abs_le.mp (abs_tanh_le_one (inner ℝ (θSeq t) (θStar + z i)))).1]).trans
          (by simp [mul_comm])
      have hcoef : (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - Real.tanh (inner ℝ (θSeq t) (θStar + z i))) ≤ 2 :=
        (mul_le_mul_of_nonneg_left hsum2 (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp)
      have := hM_norm (θSeq t); nlinarith [norm_nonneg θStar]
  · push Not at hcase
    let η : ℝ := ‖θStar‖; have hη_pos : 0 < η := by linarith
    have hone_step : ∀ θ ∈ Metric.closedBall θStar (η / 4), ‖M θ - θStar‖ ≤ 3 * R := fun θ hθ ↦ by
      obtain ⟨hθ_low, _, _⟩ := ball_inner_bounds hθ
      have hθ_pos : 0 < ‖θ‖ := by linarith
      let u : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hθ_pos.ne']
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦ (2 / 5) * η < |inner ℝ u (z i)|
      have hS_term : 2 * η * ((S.card : ℝ) / (n : ℝ)) ≤ R := by
        have hlow := sum_sq_filter_gt_ge hη_pos.le u z
        have hup : ∑ i ∈ S, inner ℝ u (z i) ^ 2 ≤ R ^ 2 * (n : ℝ) := by
          rw [show R ^ 2 * (n : ℝ) = 1000 ^ 2 * (d : ℝ) by
            dsimp [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun _ _ _ ↦ sq_nonneg _).trans (hFullGram u hu)
        have hcard : (S.card : ℝ) / (n : ℝ) ≤ (25 / 4) * R ^ 2 / η ^ 2 :=
          (div_le_div_iff₀ hn_pos (by positivity)).mpr (by linarith)
        have h1 := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 2 * η)
        have h2 : (25 / 2) * R ^ 2 / η ≤ R := (div_le_iff₀ hη_pos).mpr (by nlinarith)
        linarith [show 2 * η * ((25 / 4) * R ^ 2 / η ^ 2) = (25 / 2) * R ^ 2 / η by
          field_simp; ring]
      have hSc_term : ∀ i ∉ S, 1 - Real.tanh (inner ℝ θ (θStar + z i)) ≤ 4 / η ^ 2 := fun i hi ↦ by
        have hpos_in : (1 / 4) * η ^ 2 ≤ inner ℝ θ (θStar + z i) :=
          inner_pos_of_small_noise hη_pos hθ (le_of_not_gt (by simpa [S] using hi))
        have h1 : 1 - Real.tanh (inner ℝ θ (θStar + z i)) ≤ 2 * Real.exp (-(η ^ 2 / 2)) :=
          (Real.one_sub_tanh_le _).trans (by gcongr; linarith)
        have hexp : η ^ 2 / 2 ≤ Real.exp (η ^ 2 / 2) := by
          linarith [Real.add_one_le_exp (η ^ 2 / 2)]
        exact h1.trans <| (by rw [Real.exp_neg, ← div_eq_mul_inv] :
          2 * Real.exp (-(η ^ 2 / 2)) = 2 / Real.exp (η ^ 2 / 2)).trans_le <|
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hexp).trans_eq (by ring)
      have hS_sum : ∑ i ∈ S, (1 - Real.tanh (inner ℝ θ (θStar + z i))) ≤ 2 * (S.card : ℝ) :=
        (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun i _ ↦
          by linarith [(abs_le.mp (abs_tanh_le_one (inner ℝ θ (θStar + z i)))).1]).trans
          (by simp [mul_comm])
      have hSc_sum : ∑ i ∈ Sᶜ, (1 - Real.tanh (inner ℝ θ (θStar + z i))) ≤
          (4 / η ^ 2) * (n : ℝ) := by
        have hsc_le : (Sᶜ.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by simpa using Finset.card_le_univ Sᶜ : Sᶜ.card ≤ n)
        exact (Finset.sum_le_sum fun i hi ↦ hSc_term i (by simpa using hi)).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [show (0 : ℝ) ≤ 4 / η ^ 2 by positivity]
      have h4η : 4 / η ≤ R := ((div_le_one hη_pos).mpr (by linarith)).trans hR_gt1.le
      have hbias : ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 - Real.tanh (inner ℝ θ (θStar + z i)))) * η ≤
          2 * R := by
        rw [← Finset.sum_add_sum_compl S]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hS_sum hSc_sum)
          (inv_nonneg.mpr hn_pos.le)) hη_pos.le).trans
          (by rw [show (n : ℝ)⁻¹ * (2 * (S.card : ℝ) + (4 / η ^ 2) * (n : ℝ)) * η =
            2 * η * ((S.card : ℝ) / (n : ℝ)) + 4 / η by field_simp]; linarith)
      linarith [hM_norm θ]
    have hin_ball : ∀ t : ℕ, θSeq t ∈ Metric.closedBall θStar (η / 4) := fun t ↦ by
      induction t with
      | zero => rw [hθ₀]; simpa [Metric.mem_closedBall, dist_eq_norm, η] using hinit
      | succ t ih =>
        rw [Metric.mem_closedBall, dist_eq_norm, hTraj t]
        exact (hone_step (θSeq t) ih).trans (by linarith)
    cases T with
    | zero => rw [hθ₀]; simpa using (by positivity :
        0 ≤ 33000 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)))
    | succ t =>
      rw [hTraj t]; exact hRHS_ge ((hone_step (θSeq t) (hin_ball t)).trans (by linarith))

end PaperLib.Statistics
