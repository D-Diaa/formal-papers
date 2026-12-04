module

public import PaperLib.Analysis.MetricMeasure.ChartEqualPartition
public import PaperLib.Geometry.Projective.OctonionicProjectiveMeasure
public import PaperLib.Geometry.Projective.ProjectiveMetricMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Diameter-Bounded Equal-Measure Partitions on Compact Projective Spaces

This module proves the existence of equal-measure partitions with optimal diameter bound
`O(N ^ (-1 / D))` on the four compact rank-one symmetric projective spaces (the Gigante–Leopardi
equal-measure partition construction specialized to projective spaces):

* `ℝℙ^n` (`1 ≤ n`, real dimension `D = n`, Fubini–Study metric `realProjectiveMetricSpace n`,
  probability measure `realProjectiveMeasure n`);
* `ℂℙ^n` (`1 ≤ n`, real dimension `D = 2 * n`, Fubini–Study metric `complexProjectiveMetricSpace n`,
  probability measure `complexProjectiveMeasure n`);
* `ℍℙ^n` (`1 ≤ n`, real dimension `D = 4 * n`, Fubini–Study metric
  `quaternionicProjectiveMetricSpace n`, probability measure `quaternionicProjectiveMeasure n`);
* `𝕆ℙ²` (the Cayley plane `OctonionicProjectivePlane.CayleyPlane`, real dimension `D = 16`,
  metric `instMetricSpaceCayleyPlane`, probability measure `octonionicProjectiveMeasure`).

## Main declarations

* `ProjectiveSpaceMetric.exists_equalMeasure_boundedDiam_partition_real`: equal-measure
  bounded-diameter partitions on `ℝℙ^n` (`1 ≤ n`).
* `ProjectiveSpaceMetric.exists_equalMeasure_boundedDiam_partition_complex`: equal-measure
  bounded-diameter partitions on `ℂℙ^n` (`1 ≤ n`).
* `ProjectiveSpaceMetric.exists_equalMeasure_boundedDiam_partition_quaternionic`: equal-measure
  bounded-diameter partitions on `ℍℙ^n` (`1 ≤ n`).
* `ProjectiveSpaceMetric.exists_equalMeasure_boundedDiam_partition_octonionic`: equal-measure
  bounded-diameter partitions on `𝕆ℙ²`.
-/

public section

noncomputable section

open Metric MeasureTheory Set Filter MetricMeasure
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProjectiveSpaceMetric

open scoped ProjectiveSpaceMetric OctonionicProjectivePlane

/-! ### 1. Generic Projective Equal-Measure Partition over Normed Division Algebras -/

private def realEuclideanOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 (fun _ ↦ r)
  invFun v := v 0
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  norm_map' r := by
    change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ r)‖ = ‖r‖
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private def complexEuclideanTwo : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := rfl; right_inv v := by ext i; fin_cases i <;> simp
  norm_map' z := by
    change ‖WithLp.toLp 2 ![z.re, z.im]‖ = ‖z‖
    rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply, sq]

private lemma arccos_le_pi_div_two_mul_of_norm {t s d : ℝ}
    (hs0 : 0 ≤ s) (hts : t ≤ s) (hd0 : 0 ≤ d) (hsq : 2 * (1 - t) = d ^ 2) :
    Real.arccos s ≤ (Real.pi / 2) * d := by
  let θ := Real.arccos s
  have h2 : (2 / Real.pi) * θ ≤ d :=
    (Real.mul_le_sin (Real.arccos_nonneg s) (Real.arccos_le_pi_div_two.mpr hs0)).trans
      ((Real.sin_arccos s).symm ▸ ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hd0)))
  calc θ = (Real.pi / 2) * ((2 / Real.pi) * θ) := by field_simp [Real.pi_pos.ne']
    _ ≤ (Real.pi / 2) * d := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma sphere_normalize_dist_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v₁ v₂ : V} (hv₁ : 1 ≤ ‖v₁‖) (hv₂ : 1 ≤ ‖v₂‖) :
    ‖‖v₁‖⁻¹ • v₁ - ‖v₂‖⁻¹ • v₂‖ ≤ 2 * ‖v₁ - v₂‖ := by
  have hv₂_pos : 0 < ‖v₂‖ := lt_of_lt_of_le zero_lt_one hv₂
  have h1 : ‖‖v₁‖⁻¹ • (v₁ - v₂)‖ ≤ ‖v₁ - v₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hv₁)
  have h2 : ‖(‖v₁‖⁻¹ - ‖v₂‖⁻¹) • v₂‖ ≤ ‖v₁ - v₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖v₁‖⁻¹ - ‖v₂‖⁻¹ = (‖v₂‖ - ‖v₁‖) / (‖v₁‖ * ‖v₂‖)
        from by field_simp [hv₂_pos.ne', (lt_of_lt_of_le zero_lt_one hv₁).ne'],
      abs_div, abs_of_pos (mul_pos (lt_of_lt_of_le zero_lt_one hv₁) hv₂_pos)]
    calc |‖v₂‖ - ‖v₁‖| / (‖v₁‖ * ‖v₂‖) * ‖v₂‖ = |‖v₂‖ - ‖v₁‖| / ‖v₁‖ := by
          field_simp [hv₂_pos.ne', (lt_of_lt_of_le zero_lt_one hv₁).ne']
      _ ≤ ‖v₁ - v₂‖ / 1 := div_le_div₀ (norm_nonneg _) (by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le v₁ v₂) zero_lt_one hv₁
      _ = ‖v₁ - v₂‖ := div_one _
  rw [show ‖v₁‖⁻¹ • v₁ - ‖v₂‖⁻¹ • v₂ = ‖v₁‖⁻¹ • (v₁ - v₂) + (‖v₁‖⁻¹ - ‖v₂‖⁻¹) • v₂ from by
    simp only [smul_sub, sub_smul]; abel]
  exact (norm_add_le _ _).trans (by linarith [h1, h2])

private lemma norm_sub_sq_of_inner_cos_sq {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (embed : X → E)
    (hinner : ∀ x y, ⟪embed x, embed y⟫ = Real.cos (dist x y) ^ 2) (x y : X) :
    ‖embed x - embed y‖ ^ 2 = 2 * Real.sin (dist x y) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, hinner, hinner, hinner]
  simp_rw [dist_self, Real.cos_zero, one_pow]; nlinarith [Real.sin_sq_add_cos_sq (dist x y)]

private lemma norm_sub_le_sqrt_two_mul_dist {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (embed : X → E)
    (hinner : ∀ x y, ⟪embed x, embed y⟫ = Real.cos (dist x y) ^ 2) (x y : X) :
    ‖embed x - embed y‖ ≤ Real.sqrt 2 * dist x y := by
  have hsq : ‖embed x - embed y‖ ^ 2 ≤ (Real.sqrt 2 * dist x y) ^ 2 := by
    rw [norm_sub_sq_of_inner_cos_sq embed hinner, mul_pow, Real.sq_sqrt zero_le_two]
    have hsin : |Real.sin (dist x y)| ≤ |dist x y| := Real.abs_sin_le_abs
    rw [abs_of_nonneg dist_nonneg] at hsin
    nlinarith [sq_abs (Real.sin (dist x y)), mul_le_mul hsin hsin (abs_nonneg _) dist_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp hsq

private lemma dist_le_pi_div_two_mul_norm_sub {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (embed : X → E)
    (hinner : ∀ x y, ⟪embed x, embed y⟫ = Real.cos (dist x y) ^ 2)
    (hdist : ∀ x y : X, dist x y ≤ Real.pi / 2) (x y : X) :
    dist x y ≤ (Real.pi / 2) * ‖embed x - embed y‖ := by
  have hc0 : 0 ≤ Real.cos (dist x y) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [dist_nonneg (x := x) (y := y), Real.pi_pos], hdist x y⟩
  have hsq : 2 * (1 - Real.cos (dist x y) ^ 2) = ‖embed x - embed y‖ ^ 2 := by
    rw [norm_sub_sq_of_inner_cos_sq embed hinner]; nlinarith [Real.sin_sq_add_cos_sq (dist x y)]
  simpa only [Real.arccos_cos dist_nonneg (by linarith [hdist x y, Real.pi_pos])] using
    arccos_le_pi_div_two_mul_of_norm hc0 (by nlinarith [hc0, Real.cos_le_one (dist x y)])
      (norm_nonneg _) hsq

private def projLiftVec {K : Type*} [NormedDivisionRing K] (n : ℕ) (z : Fin n → K) :
    PiLp 2 fun _ : Fin (n + 1) ↦ K :=
  WithLp.toLp 2 (Fin.cons 1 z)

private lemma norm_projLiftVec_sq {K : Type*} [NormedDivisionRing K] (n : ℕ) (z : Fin n → K) :
    ‖projLiftVec n z‖ ^ 2 = 1 + ∑ j : Fin n, ‖z j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]; simp [projLiftVec]

private lemma norm_projLiftVec_ge_one {K : Type*} [NormedDivisionRing K] (n : ℕ) (z : Fin n → K) :
    1 ≤ ‖projLiftVec n z‖ := by
  refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ?_
  rw [one_pow, norm_projLiftVec_sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_projLiftVec_sub {K : Type*} [NormedDivisionRing K] (n : ℕ) (z w : Fin n → K) :
    ‖projLiftVec n z - projLiftVec n w‖ ≤ Real.sqrt n * ‖z - w‖ := by
  have hsq : ‖projLiftVec n z - projLiftVec n w‖ ^ 2 ≤ (n : ℝ) * ‖z - w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp only [projLiftVec, PiLp.sub_apply, Fin.cons_zero, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Fin.cons_succ, zero_add]
    calc ∑ j : Fin n, ‖z j - w j‖ ^ 2 ≤ ∑ _j : Fin n, ‖z - w‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (z - w) j) 2
      _ = (n : ℝ) * ‖z - w‖ ^ 2 := by simp
  exact (Real.sqrt_sq (norm_nonneg (projLiftVec n z - projLiftVec n w))).symm ▸
    (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)])

private def projUnitVec {K : Type*} [NormedDivisionRing K] [NormedSpace ℝ K] (n : ℕ)
    (z : Fin n → K) : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 :=
  ⟨‖projLiftVec n z‖⁻¹ • projLiftVec n z, by
    have hge := norm_projLiftVec_ge_one n z
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
      inv_mul_cancel₀ (by linarith)]⟩

private lemma exists_equalMeasure_boundedDiam_partition_projK
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (σ : Measure M) [IsProbabilityMeasure σ] [σ.OuterRegular]
    {K : Type*} [NormedDivisionRing K] [StarRing K] [NormedStarGroup K] [NormedAlgebra ℝ K]
    (n β : ℕ) (hn : 1 ≤ n) (hβ : 1 ≤ β)
    (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β))
    (he1 : e.symm (EuclideanSpace.single ⟨0, hβ⟩ 1) = 1)
    (rePart : K →L[ℝ] ℝ) (hre_one : rePart 1 = 1) (hre_le : ∀ a : K, |rePart a| ≤ ‖a‖)
    (hstar_smul : ∀ (r : ℝ) (a : K), star (r • a) = r • star a)
    (hmul_star : ∀ a : K, a * star a = (‖a‖ ^ 2 : ℝ) • (1 : K))
    (mk : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 → M)
    (hmk_right : ∀ (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) (q : K), ‖q‖ = 1 →
      (hu' : ‖WithLp.toLp 2 fun i ↦ u.1 i * q‖ = 1) →
      mk ⟨WithLp.toLp 2 fun i ↦ u.1 i * q, mem_sphere_zero_iff_norm.mpr hu'⟩ = mk u)
    (hmk_surj : ∀ x : M, ∃ u, mk u = x)
    (τ τ_inv : Fin (n + 1) → M → M)
    (hτ_mp : ∀ k, MeasurePreserving (τ_inv k) σ σ)
    (hτ_iso : ∀ k x y, dist (τ k x) (τ k y) = dist x y)
    (hτ_inv : ∀ k x, τ_inv k (τ k x) = x ∧ τ k (τ_inv k x) = x)
    (hτ_mk : ∀ k (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1),
      (hw : ‖WithLp.toLp 2 ((swapMatrix K k (Nat.succ_pos n)).mulVec u.1.ofLp)‖ = 1) →
      τ k (mk u) = mk ⟨WithLp.toLp 2 ((swapMatrix K k (Nat.succ_pos n)).mulVec u.1.ofLp),
        mem_sphere_zero_iff_norm.mpr hw⟩)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (embed : M → E) (hembed_cont : Continuous embed)
    (hembed_inner : ∀ x y, ⟪embed x, embed y⟫ = Real.cos (dist x y) ^ 2)
    (matToEucl : Matrix (Fin (n + 1)) (Fin (n + 1)) K ≃ₗ[ℝ] E)
    (hmat_cont : Continuous matToEucl.symm)
    (hmat_norm_sq : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
      ‖matToEucl A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2)
    (hembed_mk : ∀ u, embed (mk u) = matToEucl (Matrix.of fun i j ↦ u.1 i * star (u.1 j)))
    (hdist_le : ∀ x y : M, dist x y ≤ Real.pi / 2)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hball : ∀ (x : M) {r : ℝ}, 0 < r → r ≤ Real.pi / 2 →
      c₁ * r ^ (β * n) ≤ σ.real (Metric.closedBall x r) ∧
        σ.real (Metric.closedBall x r) ≤ c₂ * r ^ (β * n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Fin N → Set M,
        (∀ j, MeasurableSet (A j)) ∧
        Pairwise (Function.onFun Disjoint A) ∧
        (⋃ j, A j) = Set.univ ∧
        (∀ j, σ.real (A j) = 1 / (N : ℝ)) ∧
        (∀ j, Metric.diam (A j) ≤ C * (N : ℝ) ^ (-(1 / ((β * n : ℕ) : ℝ)))) := by
  have hD : 1 ≤ β * n := Nat.mul_pos hβ hn
  have hd : 1 ≤ n + 1 := Nat.succ_pos n
  let matOf : M → Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun x ↦ matToEucl.symm (embed x)
  have hmatOf_cont : Continuous matOf := hmat_cont.comp hembed_cont
  have hmatOf_mk : ∀ u, matOf (mk u) = Matrix.of fun i j ↦ u.1 i * star (u.1 j) := fun u ↦ by
    dsimp [matOf]; rw [hembed_mk u, matToEucl.symm_apply_apply]
  have hmat_entry_le : ∀ (v : E) (i j : Fin (n + 1)), ‖matToEucl.symm v i j‖ ≤ ‖v‖ := fun v i j ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hv := hmat_norm_sq (matToEucl.symm v); rw [matToEucl.apply_symm_apply] at hv; rw [hv]
    exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖matToEucl.symm v i b‖)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖matToEucl.symm v a b‖) (Finset.mem_univ i))
  have hnorm_embed_sub_mk : ∀ u v, ‖embed (mk u) - embed (mk v)‖ ≤ 2 * ‖u.1 - v.1‖ := fun u v ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp ?_
    rw [hembed_mk u, hembed_mk v, ← map_sub, hmat_norm_sq]
    simp only [Matrix.sub_apply, Matrix.of_apply]
    have hterm : ∀ i j : Fin (n + 1),
        ‖u.1 i * star (u.1 j) - v.1 i * star (v.1 j)‖ ^ 2 ≤
          2 * (‖u.1 i - v.1 i‖ ^ 2 * ‖u.1 j‖ ^ 2) + 2 * (‖v.1 i‖ ^ 2 * ‖u.1 j - v.1 j‖ ^ 2) :=
      fun i j ↦ by
        have h1 : ‖u.1 i * star (u.1 j) - v.1 i * star (v.1 j)‖ ≤
            ‖u.1 i - v.1 i‖ * ‖u.1 j‖ + ‖v.1 i‖ * ‖u.1 j - v.1 j‖ := by
          rw [show u.1 i * star (u.1 j) - v.1 i * star (v.1 j) =
            (u.1 i - v.1 i) * star (u.1 j) + v.1 i * star (u.1 j - v.1 j) from by
              simp only [sub_mul, mul_sub, star_sub]; abel]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, norm_star]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
          sq_nonneg (‖u.1 i - v.1 i‖ * ‖u.1 j‖ - ‖v.1 i‖ * ‖u.1 j - v.1 j‖)]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm i j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hu1 : ∑ j : Fin (n + 1), ‖u.1 j‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2)
      rwa [PiLp.norm_sq_eq_of_L2, one_pow] at h
    have hv1 : ∑ i : Fin (n + 1), ‖v.1 i‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp v.2)
      rwa [PiLp.norm_sq_eq_of_L2, one_pow] at h
    have huv1 : ∑ i : Fin (n + 1), ‖u.1 i - v.1 i‖ ^ 2 = ‖u.1 - v.1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    rw [hu1, hv1, huv1] at hsum
    linarith [show (2 * ‖u.1 - v.1‖) ^ 2 = 4 * ‖u.1 - v.1‖ ^ 2 by ring]
  let f : M → Fin (n + 1) → ℝ := fun x i ↦ rePart (matOf x i i)
  have hf_cont : ∀ i, Continuous (fun x ↦ f x i) := fun i ↦
    rePart.continuous.comp ((continuous_apply i).comp ((continuous_apply i).comp hmatOf_cont))
  have hf_mk : ∀ u i, f (mk u) i = ‖u.1 i‖ ^ 2 := fun u i ↦ by
    simp only [f, hmatOf_mk, Matrix.of_apply, hmul_star, rePart.map_smul, smul_eq_mul, hre_one,
      mul_one]
  have hf_sum : ∀ x : M, ∑ i : Fin (n + 1), f x i = 1 := fun x ↦ by
    obtain ⟨u, rfl⟩ := hmk_surj x; simp only [hf_mk]
    have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2)
    rwa [PiLp.norm_sq_eq_of_L2, one_pow] at h
  have hf_tau : ∀ k x i, f (τ k x) i = f x (Equiv.swap ⟨0, hd⟩ k i) := fun k x i ↦ by
    obtain ⟨u, rfl⟩ := hmk_surj x
    have hw : ‖WithLp.toLp 2 ((swapMatrix K k hd).mulVec u.1.ofLp)‖ = 1 := by
      have hsq : ∑ j : Fin (n + 1), ‖(swapMatrix K k hd).mulVec u.1.ofLp j‖ ^ 2 = 1 := by
        simp_rw [swapMatrix_mulVec]
        rw [Equiv.sum_comp (Equiv.swap ⟨0, hd⟩ k) fun j ↦ ‖u.1 j‖ ^ 2]
        have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2)
        rwa [PiLp.norm_sq_eq_of_L2, one_pow] at h
      rw [PiLp.norm_eq_of_L2]; simpa using congrArg Real.sqrt hsq
    rw [hτ_mk k u hw, hf_mk, hf_mk]; simp [swapMatrix_mulVec]
  have hf_tau_inv : ∀ k x i, f (τ_inv k x) i = f x (Equiv.swap ⟨0, hd⟩ k i) := fun k x i ↦ by
    have h := (hf_tau k (τ_inv k x) (Equiv.swap ⟨0, hd⟩ k i)).symm
    rwa [(hτ_inv k x).2, Equiv.swap_apply_self] at h
  let S : Fin (n + 1) → Set M := fun k ↦ { x | (∀ j < k, f x j < f x k) ∧ (∀ j, f x j ≤ f x k) }
  let T : Fin (n + 1) → Set M := fun k ↦ { x | ∀ j, f x j ≤ f x k }
  obtain ⟨hSm, hTm, hSd, hSu, hST⟩ :=
    sector_partition_of_coords hd f fun i ↦ (hf_cont i).measurable
  have hτ_T : ∀ k, (τ_inv k)⁻¹' (T ⟨0, hd⟩) = T k := fun k ↦ by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, T]
    simp_rw [hf_tau_inv, Equiv.swap_apply_left]
    exact ⟨fun h j ↦ by simpa using h (Equiv.swap ⟨0, hd⟩ k j), fun h j ↦ h _⟩
  let φ₀ : (Fin (β * n) → ℝ) → M := fun u ↦ mk (projUnitVec n (cubeToKVec β hβ e n u))
  let L₁_val : ℝ := 2 * Real.pi * Real.sqrt n * (Real.sqrt β * (2 + Real.sqrt β))
  have hL₁_val : 0 < L₁_val := by positivity
  let L₁ : ℝ≥0 := ⟨L₁_val, hL₁_val.le⟩
  have hL₁_pos : 0 < L₁ := NNReal.coe_pos.mp hL₁_val
  have hφ₀_lip : LipschitzOnWith L₁ φ₀ (unitCube (β * n)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro u _ v _
    let z := cubeToKVec β hβ e n u; let w := cubeToKVec β hβ e n v
    calc dist (φ₀ u) (φ₀ v) ≤ (Real.pi / 2) * ‖embed (φ₀ u) - embed (φ₀ v)‖ :=
          dist_le_pi_div_two_mul_norm_sub embed hembed_inner hdist_le _ _
      _ ≤ (Real.pi / 2) * (2 * ‖(projUnitVec n z).1 - (projUnitVec n w).1‖) := by
          gcongr; exact hnorm_embed_sub_mk _ _
      _ ≤ (Real.pi / 2) * (2 * (2 * ‖projLiftVec n z - projLiftVec n w‖)) := by
          gcongr; exact sphere_normalize_dist_le
            (norm_projLiftVec_ge_one n z) (norm_projLiftVec_ge_one n w)
      _ ≤ 2 * Real.pi * (Real.sqrt n * ‖z - w‖) := by
          have := norm_projLiftVec_sub n z w; nlinarith [Real.pi_pos]
      _ ≤ 2 * Real.pi * (Real.sqrt n * (Real.sqrt β * (2 + Real.sqrt β) * dist u v)) := by
          gcongr; rw [← dist_eq_norm]; exact dist_cubeToKVec_le β hβ e n u v
      _ = (L₁ : ℝ) * dist u v := by change _ = L₁_val * dist u v; dsimp [L₁_val]; ring
  have hmatOf_proj : ∀ z : Fin n → K,
      f (mk (projUnitVec n z)) 0 = (1 + ∑ j : Fin n, ‖z j‖ ^ 2)⁻¹ ∧
        ∀ j : Fin n, matOf (mk (projUnitVec n z)) j.succ 0 =
          (1 + ∑ j : Fin n, ‖z j‖ ^ 2)⁻¹ • z j := fun z ↦ by
    have hnorm_sq : ‖projLiftVec n z‖ ^ 2 = 1 + ∑ j : Fin n, ‖z j‖ ^ 2 := norm_projLiftVec_sq n z
    have hd1 : ‖projLiftVec n z‖⁻¹ * ‖projLiftVec n z‖⁻¹ = (1 + ∑ j : Fin n, ‖z j‖ ^ 2)⁻¹ := by
      rw [← mul_inv, ← sq, hnorm_sq]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hf_mk]; change ‖‖projLiftVec n z‖⁻¹ • (1 : K)‖ ^ 2 = _
      rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), sq,
        hd1]
    · rw [hmatOf_mk, Matrix.of_apply]
      change (‖projLiftVec n z‖⁻¹ • z j) * star (‖projLiftVec n z‖⁻¹ • (1 : K)) = _
      rw [hstar_smul, star_one, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, hd1]
  let L₂_val : ℝ := 6 * Real.sqrt 2 * Real.sqrt β * (n + 1 : ℝ)
  have hL₂_val : 0 < L₂_val := by positivity
  let L₂ : ℝ≥0 := ⟨L₂_val, hL₂_val.le⟩
  have hL₂_pos : 0 < L₂ := NNReal.coe_pos.mp hL₂_val
  have hφ₀_anti : ∀ u ∈ unitCube (β * n), ∀ v ∈ unitCube (β * n),
      dist u v ≤ (L₂ : ℝ) * dist (φ₀ u) (φ₀ v) := fun u hu v hv ↦ by
    let z := cubeToKVec β hβ e n u; let w := cubeToKVec β hβ e n v
    have hz1 := norm_cubeToKVec_le_one β hβ e n hu; have hw1 := norm_cubeToKVec_le_one β hβ e n hv
    let d₁ := (1 + ∑ j : Fin n, ‖z j‖ ^ 2)⁻¹; let d₂ := (1 + ∑ j : Fin n, ‖w j‖ ^ 2)⁻¹
    have hd1_pos : 0 < d₁ := by dsimp [d₁]; positivity
    have hd1_lb : ((n + 1 : ℝ))⁻¹ ≤ d₁ := inv_anti₀ (by positivity) (by
      calc 1 + ∑ j : Fin n, ‖z j‖ ^ 2 ≤ 1 + ∑ _j : Fin n, (1 : ℝ) :=
            add_le_add_right (Finset.sum_le_sum fun j _ ↦ by
              simpa using pow_le_pow_left₀ (norm_nonneg _) (hz1 j) 2) 1
        _ = (n + 1 : ℝ) := by simp; ring)
    obtain ⟨hf1, hm1⟩ := hmatOf_proj z; obtain ⟨hf2, hm2⟩ := hmatOf_proj w
    have hE := norm_sub_le_sqrt_two_mul_dist embed hembed_inner (φ₀ u) (φ₀ v)
    have hdiff_d : |d₁ - d₂| ≤ Real.sqrt 2 * dist (φ₀ u) (φ₀ v) := by
      have h1 : d₁ = rePart (matOf (φ₀ u) 0 0) := hf1.symm
      have h2 : d₂ = rePart (matOf (φ₀ v) 0 0) := hf2.symm
      have hme : ‖matOf (φ₀ u) 0 0 - matOf (φ₀ v) 0 0‖ ≤ ‖embed (φ₀ u) - embed (φ₀ v)‖ := by
        simpa only [matOf, map_sub, Matrix.sub_apply] using
          hmat_entry_le (embed (φ₀ u) - embed (φ₀ v)) 0 0
      rw [h1, h2, ← map_sub]; exact (hre_le _).trans (hme.trans hE)
    have hzw : ‖z - w‖ ≤ 2 * (n + 1 : ℝ) * (Real.sqrt 2 * dist (φ₀ u) (φ₀ v)) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      have hdiff_m : ‖matOf (φ₀ u) j.succ 0 - matOf (φ₀ v) j.succ 0‖ ≤
          Real.sqrt 2 * dist (φ₀ u) (φ₀ v) := by
        have hme : ‖matOf (φ₀ u) j.succ 0 - matOf (φ₀ v) j.succ 0‖ ≤
            ‖embed (φ₀ u) - embed (φ₀ v)‖ := by
          simpa only [matOf, map_sub, Matrix.sub_apply] using
            hmat_entry_le (embed (φ₀ u) - embed (φ₀ v)) j.succ 0
        exact hme.trans hE
      exact z_sub_le_of_weighted_diff hd1_pos hd1_lb (by positivity) (hm1 j) (hm2 j) (hw1 j)
        hdiff_d hdiff_m
    calc dist u v = dist (KVecToCube β hβ e n z) (KVecToCube β hβ e n w) := by
          simp [z, w, KVecToCube_cubeToKVec]
      _ ≤ (3 * Real.sqrt β) * ‖z - w‖ := dist_KVecToCube_le β hβ e n z w
      _ ≤ (3 * Real.sqrt β) * (2 * (n + 1 : ℝ) * (Real.sqrt 2 * dist (φ₀ u) (φ₀ v))) := by gcongr
      _ = (L₂ : ℝ) * dist (φ₀ u) (φ₀ v) := by change _ = L₂_val * _; dsimp [L₂_val]; ring
  let U : Set M := { x : M | 0 < f x 0 }
  have hU : IsOpen U := isOpen_lt continuous_const (hf_cont 0)
  let ψ₀ : M → Fin (β * n) → ℝ := fun x ↦
    if x ∈ U then KVecToCube β hβ e n (fun j ↦ (f x 0)⁻¹ • matOf x j.succ 0) else 0
  have hψ₀m : Measurable ψ₀ := by
    refine measurable_ite_of_continuousOn_isOpen hU
      ((LipschitzWith.of_dist_le_mul (K := ⟨3 * Real.sqrt β, by positivity⟩) (fun a b ↦
        (dist_KVecToCube_le β hβ e n a b).trans_eq (by rw [dist_eq_norm]; rfl))
      ).continuous.comp_continuousOn
      (continuousOn_pi.mpr fun (j : Fin n) ↦
        ((hf_cont 0).continuousOn.inv₀ fun _ hx ↦ ne_of_gt hx).smul
        ((continuous_apply 0).comp ((continuous_apply j.succ).comp hmatOf_cont)).continuousOn)) 0
  have hT0_sub : ∀ x ∈ T ⟨0, hd⟩, x ∈ U := fun x hx ↦ by
    have hsum : (1 : ℝ) ≤ (n + 1 : ℝ) * f x 0 := by
      calc (1 : ℝ) = ∑ i : Fin (n + 1), f x i := (hf_sum x).symm
        _ ≤ ∑ _i : Fin (n + 1), f x 0 := Finset.sum_le_sum fun i _ ↦ hx i
        _ = (n + 1 : ℝ) * f x 0 := by simp
    change 0 < f x 0; nlinarith [show (0 : ℝ) < n + 1 by positivity]
  have hψ₀u : ∀ x ∈ T ⟨0, hd⟩, ψ₀ x ∈ unitCube (β * n) := fun x hx ↦ by
    obtain ⟨u, rfl⟩ := hmk_surj x; have hxU := hT0_sub (mk u) hx
    dsimp [ψ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hxU h]
    refine mem_unitCube_KVecToCube β hβ e n fun j ↦ ?_
    have h0 : 0 < ‖u.1 0‖ := by
      dsimp [U] at hxU; rw [hf_mk] at hxU
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hxU))
    have hj_le : ‖u.1 j.succ‖ ≤ ‖u.1 0‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa [hf_mk] using hx j.succ)
    rw [hf_mk, hmatOf_mk, Matrix.of_apply, norm_smul, norm_mul, norm_star,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    calc (‖u.1 0‖ ^ 2)⁻¹ * (‖u.1 j.succ‖ * ‖u.1 0‖) = ‖u.1 j.succ‖ / ‖u.1 0‖ := by
          field_simp [h0.ne']
      _ ≤ 1 := (div_le_one h0).mpr hj_le
  have hφ₀ψ₀ : ∀ x ∈ T ⟨0, hd⟩, φ₀ (ψ₀ x) = x := fun x hx ↦ by
    obtain ⟨u, rfl⟩ := hmk_surj x; have hxU := hT0_sub (mk u) hx
    have hn0 : ‖u.1 0‖ ≠ 0 := by
      dsimp [U] at hxU; rw [hf_mk] at hxU; exact (sq_pos_iff.mp hxU)
    let q₀ : K := (‖u.1 0‖ ^ 2)⁻¹ • star (u.1 0)
    have hq0_inv : u.1 0 * q₀ = 1 := by
      dsimp [q₀]; rw [mul_smul_comm, hmul_star, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hn0),
        one_smul]
    have hq0_norm : ‖q₀‖ = ‖u.1 0‖⁻¹ := by
      dsimp [q₀]; rw [norm_smul, norm_star, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      field_simp [hn0]
    let z : Fin n → K := fun j ↦ (f (mk u) 0)⁻¹ • matOf (mk u) j.succ 0
    have hcons : ∀ i : Fin (n + 1), projLiftVec n z i = u.1 i * q₀ := fun i ↦ by
      cases i using Fin.cases with
      | zero => simp [projLiftVec, hq0_inv]
      | succ j => simp [projLiftVec, z, q₀, hf_mk, hmatOf_mk]
    have hnorm_lift : ‖projLiftVec n z‖ = ‖u.1 0‖⁻¹ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))).mp ?_
      rw [PiLp.norm_sq_eq_of_L2]; simp_rw [hcons, norm_mul, mul_pow, ← Finset.sum_mul, hq0_norm]
      have hu1 : ∑ i : Fin (n + 1), ‖u.1 i‖ ^ 2 = 1 := by
        have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2)
        rwa [PiLp.norm_sq_eq_of_L2, one_pow] at h
      rw [hu1, one_mul]
    let q : K := ‖u.1 0‖ • q₀
    have hq_norm : ‖q‖ = 1 := by
      dsimp [q]; rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), hq0_norm, mul_inv_cancel₀ hn0]
    have hunit_eq : (projUnitVec n z).1 = WithLp.toLp 2 fun i ↦ u.1 i * q := by
      ext i; simp only [projUnitVec, PiLp.smul_apply, hnorm_lift, inv_inv, hcons, q, mul_smul_comm]
    have hmk_eq : mk (projUnitVec n z) = mk u := by
      have hu' : ‖WithLp.toLp 2 fun i ↦ u.1 i * q‖ = 1 := by
        rw [← hunit_eq]; exact mem_sphere_zero_iff_norm.mp (projUnitVec n z).2
      convert hmk_right u q hq_norm hu' using 2; exact Subtype.ext hunit_eq
    dsimp [φ₀, ψ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hxU h, cubeToKVec_KVecToCube]
    exact hmk_eq
  have hnull_k : ∀ k, (volume : Measure (Fin (β * n) → ℝ))
      { u ∈ unitCube (β * n) | τ k (φ₀ u) ∉ S k } = 0 := fun k ↦ by
    refine measure_mono_null (fun u hu ↦ by
      simp only [Set.mem_sep_iff] at hu ⊢; refine ⟨hu.1, ?_⟩
      let z := cubeToKVec β hβ e n u; have hz1 := norm_cubeToKVec_le_one β hβ e n hu.1
      obtain ⟨hf0, _⟩ := hmatOf_proj z
      have hfj : ∀ j : Fin n, f (φ₀ u) j.succ = (1 + ∑ l : Fin n, ‖z l‖ ^ 2)⁻¹ * ‖z j‖ ^ 2 :=
        fun j ↦ by
          rw [hf_mk]; change ‖(projUnitVec n z).1 j.succ‖ ^ 2 = _
          simp only [projUnitVec, PiLp.smul_apply]
          rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow,
            norm_projLiftVec_sq]
          simp [projLiftVec]
      have hf_le0 : ∀ i : Fin (n + 1), f (φ₀ u) i ≤ f (φ₀ u) 0 := fun i ↦ by
        cases i using Fin.cases with
        | zero => exact le_rfl
        | succ j =>
          rw [hfj j, hf0]; exact mul_le_of_le_one_right (by positivity)
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hz1 j) 2)
      have hτ_le : ∀ i : Fin (n + 1), f (τ k (φ₀ u)) i ≤ f (τ k (φ₀ u)) k := fun i ↦ by
        rw [hf_tau, hf_tau, Equiv.swap_apply_right]; exact hf_le0 _
      have hlt_fail : ∃ i < k, ¬ (f (τ k (φ₀ u)) i < f (τ k (φ₀ u)) k) := by
        by_contra hnone; push Not at hnone; exact hu.2 ⟨hnone, hτ_le⟩
      rcases hlt_fail with ⟨i, hik, hnot⟩
      have heq : f (φ₀ u) (Equiv.swap ⟨0, hd⟩ k i) = f (φ₀ u) 0 := by
        have hge := not_lt.mp hnot; have hle := hτ_le i
        rw [hf_tau, hf_tau, Equiv.swap_apply_right] at hge hle; exact le_antisymm hle hge
      have hne0 : Equiv.swap ⟨0, hd⟩ k i ≠ 0 := fun h0 ↦
        (ne_of_lt hik) (by simpa using congrArg (Equiv.swap ⟨0, hd⟩ k) h0)
      obtain ⟨j₀, hj₀⟩ := Fin.exists_succ_eq.mpr hne0
      have hz_j0 : ‖z j₀‖ = 1 := by
        rw [← hj₀, hfj j₀, hf0] at heq
        have hsq : ‖z j₀‖ ^ 2 = 1 :=
          mul_left_cancel₀ (show (1 + ∑ l : Fin n, ‖z l‖ ^ 2)⁻¹ ≠ 0 by positivity)
            (heq.trans (mul_one _).symm)
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (z j₀)])
      exact exists_abs_eq_one_of_norm_cubeToKVec β hβ e n hz_j0)
      (volume_unitCube_abs_eq_one_eq_zero _)
  have hp₀_fix : ∀ k, τ k (φ₀ (fun _ ↦ 1)) = φ₀ (fun _ ↦ 1) := fun k ↦ by
    have hones : cubeToKVec β hβ e n (fun _ ↦ 1) = fun _ ↦ 1 := by rw [cubeToKVec_ones, he1]
    have hswap : ∀ i : Fin (n + 1),
        (swapMatrix K k hd).mulVec (projUnitVec n (cubeToKVec β hβ e n (fun _ ↦ 1))).1.ofLp i =
          (projUnitVec n (cubeToKVec β hβ e n (fun _ ↦ 1))).1 i := fun i ↦ by
      rw [swapMatrix_mulVec]; simp only [projUnitVec, PiLp.smul_apply, hones]
      congr 1; cases i using Fin.cases with
      | zero => cases Equiv.swap ⟨0, hd⟩ k 0 using Fin.cases <;> rfl
      | succ j => cases Equiv.swap ⟨0, hd⟩ k j.succ using Fin.cases <;> rfl
    have hw : ‖WithLp.toLp 2 ((swapMatrix K k hd).mulVec
        (projUnitVec n (cubeToKVec β hβ e n (fun _ ↦ 1))).1.ofLp)‖ = 1 := by
      rw [show WithLp.toLp 2 ((swapMatrix K k hd).mulVec
          (projUnitVec n (cubeToKVec β hβ e n (fun _ ↦ 1))).1.ofLp) =
          (projUnitVec n (cubeToKVec β hβ e n (fun _ ↦ 1))).1 from PiLp.ext hswap]
      exact mem_sphere_zero_iff_norm.mp (projUnitVec n (cubeToKVec β hβ e n (fun _ ↦ 1))).2
    change τ k (mk _) = mk _; rw [hτ_mk k _ hw]
    congr 1; exact Subtype.ext (PiLp.ext hswap)
  exact exists_equalMeasure_partition_of_symm_chart σ hD hd hc₁ hc₂ Real.pi_div_two_pos
    Real.pi_div_two_pos hball hdist_le hSm hTm hSd hSu hST τ τ_inv hτ_mp hτ_iso hτ_inv hτ_T
    hL₁_pos hL₂_pos φ₀ hφ₀_lip hφ₀_anti ψ₀ hψ₀m hψ₀u hφ₀ψ₀ hnull_k hp₀_fix

/-! ### 2. Real, Complex, and Quaternionic Projective Spaces -/

/-- Diameter-bounded equal-measure partition of `ℝℙ^n` (`1 ≤ n`, real dimension `n`). -/
theorem exists_equalMeasure_boundedDiam_partition_real {n : ℕ} (hn : 1 ≤ n) :
    let _ := realProjectiveMetricSpace n
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Fin N → Set (TauCeti.RealProjectiveSpace n),
        (∀ j, MeasurableSet (A j)) ∧
        Pairwise (Function.onFun Disjoint A) ∧
        (⋃ j, A j) = Set.univ ∧
        (∀ j, (realProjectiveMeasure n).real (A j) = 1 / (N : ℝ)) ∧
        (∀ j, Metric.diam (A j) ≤ C * (N : ℝ) ^ (-(1 / (n : ℝ)))) := by
  let _ := realProjectiveMetricSpace n
  have h1n : 1 * n = n := one_mul n
  let C_z := 2 * Real.Gamma (((n : ℝ) + 1) / 2) /
    (Real.Gamma (2⁻¹ : ℝ) * Real.Gamma ((n : ℝ) / 2))
  have hCz : 0 < C_z := div_pos (mul_pos zero_lt_two (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr hn) zero_lt_two)))
  obtain ⟨hc₁, hc₂, hball⟩ := closedBall_bounds_of_zonal_integral
    (realProjectiveMeasure n) (D := n) (a := n - 1) (b := 0) hn (by omega) hCz fun x {r} hr ↦
      real_closedBall_of_zonal_integral (realProjectiveMeasure n)
        (fun y {f} hfm _ ↦ by simpa using integral_realDist_eq hn y hfm) x hr
  let A : Fin (n + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ := fun k ↦
    ⟨swapMatrix ℝ k (Nat.succ_pos n), by rw [Matrix.mem_unitaryGroup_iff, swapMatrix_star,
      swapMatrix_mul_self]⟩
  have hA2 : ∀ k, A k * A k = 1 := fun k ↦ Subtype.ext (swapMatrix_mul_self k (Nat.succ_pos n))
  obtain ⟨C, hC, hpart⟩ := exists_equalMeasure_boundedDiam_partition_projK
    (realProjectiveMeasure n) (K := ℝ) n 1 hn le_rfl realEuclideanOne rfl
    (ContinuousLinearMap.id ℝ ℝ) rfl (fun _ ↦ le_rfl) (fun _ _ ↦ rfl)
    (fun a ↦ by simp [sq]) (TauCeti.RealProjectiveSpace.mk n)
    (fun u q hq _ ↦ by
      rcases abs_eq zero_le_one |>.mp (by simpa [Real.norm_eq_abs] using hq) with h1 | h1
      · exact (TauCeti.RealProjectiveSpace.mk_eq_mk_iff n _ _).mpr
          (Or.inl (Subtype.ext (by ext i; simp [h1])))
      · exact (TauCeti.RealProjectiveSpace.mk_eq_mk_iff n _ _).mpr
          (Or.inr (Subtype.ext (by ext i; simp [h1]))))
    (fun x ↦ by induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => exact ⟨u,
      rfl⟩)
    (fun k ↦ realAction (A k)) (fun k ↦ realAction (A k))
    (fun k ↦ measurePreserving_realAction (A k))
    (fun k x y ↦ realDist_realAction (A k) x y)
    (fun k x ↦ ⟨by rw [← realAction_mul, hA2 k, realAction_one],
      by rw [← realAction_mul, hA2 k, realAction_one]⟩)
    (fun k u _ ↦ by
      rw [realAction_mk]; congr 1; apply Subtype.ext
      rw [LinearIsometryEquiv.coe_smul_unitSphere,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply])
    (realEmbed n) (continuous_realEmbed n) (inner_realEmbed n)
    (realMatrixToEuclidean n) (LinearMap.continuous_of_finiteDimensional _)
    (fun M ↦ by rw [← real_inner_self_eq_norm_sq, inner_realMatrixToEuclidean]; simp [sq])
    (fun u ↦ realEmbed_mk n u) realDist_le_pi_div_two hc₁ hc₂
    (fun x {r} hr0 hrpi ↦ by simpa only [h1n] using hball x hr0 hrpi)
  exact ⟨C, hC, fun N hN ↦ by simpa [h1n] using hpart N hN⟩

/-- Diameter-bounded equal-measure partition of `ℂℙ^n` (`1 ≤ n`, real dimension `2 * n`). -/
theorem exists_equalMeasure_boundedDiam_partition_complex {n : ℕ} (hn : 1 ≤ n) :
    let _ := complexProjectiveMetricSpace n
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Fin N → Set (TauCeti.ComplexProjectiveSpace n),
        (∀ j, MeasurableSet (A j)) ∧
        Pairwise (Function.onFun Disjoint A) ∧
        (⋃ j, A j) = Set.univ ∧
        (∀ j, (complexProjectiveMeasure n).real (A j) = 1 / (N : ℝ)) ∧
        (∀ j, Metric.diam (A j) ≤ C * (N : ℝ) ^ (-(1 / (2 * (n : ℝ))))) := by
  let _ := complexProjectiveMetricSpace n
  have hc_z : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  obtain ⟨hc₁, hc₂, hball⟩ := closedBall_bounds_of_zonal_integral
    (complexProjectiveMeasure n) (D := 2 * n) (a := 2 * n - 1) (b := 1) (by omega) (by omega)
    hc_z fun x {r} hr ↦ real_closedBall_of_zonal_integral (complexProjectiveMeasure n)
      (fun y {f} hfm _ ↦ by simpa using integral_complexDist_eq hn y hfm) x hr
  let A : Fin (n + 1) → Matrix.unitaryGroup (Fin (n + 1)) ℂ := fun k ↦
    ⟨swapMatrix ℂ k (Nat.succ_pos n), by rw [Matrix.mem_unitaryGroup_iff, swapMatrix_star,
      swapMatrix_mul_self]⟩
  have hA2 : ∀ k, A k * A k = 1 := fun k ↦ Subtype.ext (swapMatrix_mul_self k (Nat.succ_pos n))
  obtain ⟨C, hC, hpart⟩ := exists_equalMeasure_boundedDiam_partition_projK
    (complexProjectiveMeasure n) (K := ℂ) n 2 hn (by decide) complexEuclideanTwo
    (complexEuclideanTwo.symm_apply_eq.mpr (by ext i; fin_cases i <;> (simp; rfl)))
    Complex.reCLM rfl Complex.abs_re_le_norm (fun _ _ ↦ by simp)
    (fun z ↦ by
      rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.real_smul, mul_one])
    (TauCeti.ComplexProjectiveSpace.mk n)
    (fun u q hq _ ↦ by
      refine (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff n _ _).mpr
        ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq⟩, Subtype.ext ?_⟩
      ext i; change q • u.1 i = u.1 i * q; rw [smul_eq_mul, mul_comm])
    (fun x ↦ by
      induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h u => exact ⟨u, rfl⟩)
    (fun k x ↦ A k • x) (fun k x ↦ A k • x)
    (fun k ↦ measurePreserving_complexSMul (A k))
    (fun k x y ↦ TauCeti.ComplexProjectiveSpace.fubiniStudyDist_smul (A k) x y)
    (fun k x ↦ ⟨by rw [← mul_smul, hA2 k, one_smul], by rw [← mul_smul, hA2 k, one_smul]⟩)
    (fun k u _ ↦ by
      rw [TauCeti.ComplexProjectiveSpace.smul_mk]; congr 1; apply Subtype.ext
      rw [LinearIsometryEquiv.coe_smul_unitSphere,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply])
    (complexEmbed n) (continuous_complexEmbed n) (inner_complexEmbed n)
    (complexMatrixToEuclidean n) (LinearMap.continuous_of_finiteDimensional _)
    (fun M ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_complexMatrixToEuclidean]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, RCLike.conj_mul]; norm_cast)
    (fun u ↦ complexEmbed_mk n u) TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two
    hc₁ hc₂ hball
  exact ⟨C, hC, fun N hN ↦ by simpa [Nat.cast_mul] using hpart N hN⟩

/-- Diameter-bounded equal-measure partition of `ℍℙ^n` (`1 ≤ n`, real dimension `4 * n`). -/
theorem exists_equalMeasure_boundedDiam_partition_quaternionic {n : ℕ} (hn : 1 ≤ n) :
    let _ := quaternionicProjectiveMetricSpace n
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Fin N → Set (TauCeti.QuaternionicProjectiveSpace n),
        (∀ j, MeasurableSet (A j)) ∧
        Pairwise (Function.onFun Disjoint A) ∧
        (⋃ j, A j) = Set.univ ∧
        (∀ j, (quaternionicProjectiveMeasure n).real (A j) = 1 / (N : ℝ)) ∧
        (∀ j, Metric.diam (A j) ≤ C * (N : ℝ) ^ (-(1 / (4 * (n : ℝ))))) := by
  let _ := quaternionicProjectiveMetricSpace n
  have hc_z : (0 : ℝ) < 4 * (n : ℝ) * (2 * (n : ℝ) + 1) := by positivity
  obtain ⟨hc₁, hc₂, hball⟩ := closedBall_bounds_of_zonal_integral
    (quaternionicProjectiveMeasure n) (D := 4 * n) (a := 4 * n - 1) (b := 3) (by omega) (by omega)
    hc_z fun x {r} hr ↦ real_closedBall_of_zonal_integral (quaternionicProjectiveMeasure n)
      (fun y {f} hfm _ ↦ integral_quaternionicDist_eq hn y hfm) x hr
  let qRe : Quaternion ℝ →L[ℝ] ℝ :=
    ⟨⟨⟨QuaternionAlgebra.re, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      LinearMap.continuous_of_finiteDimensional _⟩
  let A : Fin (n + 1) → unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) := fun k ↦
    ⟨swapMatrix (Quaternion ℝ) k (Nat.succ_pos n),
      ⟨by rw [swapMatrix_star, swapMatrix_mul_self], by rw [swapMatrix_star, swapMatrix_mul_self]⟩⟩
  have hA2 : ∀ k, A k * A k = 1 := fun k ↦ Subtype.ext (swapMatrix_mul_self k (Nat.succ_pos n))
  obtain ⟨C, hC, hpart⟩ := exists_equalMeasure_boundedDiam_partition_projK
    (quaternionicProjectiveMeasure n) (K := Quaternion ℝ) n 4 hn (by decide)
    Quaternion.linearIsometryEquivTuple
    (Quaternion.linearIsometryEquivTuple.symm_apply_eq.mpr (by
      ext i; fin_cases i <;> simp [Quaternion.linearIsometryEquivTuple_apply]))
    qRe rfl
    (fun q ↦ (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by
      rw [sq_abs, show ‖q‖ ^ 2 = ‖q‖ * ‖q‖ from sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self,
        Quaternion.normSq_def']
      dsimp [qRe]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]))
    (fun r q ↦ Quaternion.star_smul r q)
    (fun q ↦ by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
        ← Quaternion.coe_mul_eq_smul, mul_one])
    (TauCeti.QuaternionicProjectiveSpace.mk n)
    (fun u q hq _ ↦ by
      refine (TauCeti.QuaternionicProjectiveSpace.mk_eq_mk_iff n _ _).mpr
        ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq⟩, Subtype.ext ?_⟩
      exact PiLp.ext fun i ↦ by simp)
    (fun x ↦ by
      induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u => exact ⟨u,
        rfl⟩)
    (fun k x ↦ A k • x) (fun k x ↦ A k • x)
    (fun k ↦ measurePreserving_quaternionicSMul (A k))
    (fun k x y ↦ quaternionicDist_smul (A k) x y)
    (fun k x ↦ ⟨by rw [← mul_smul, hA2 k, one_smul], by rw [← mul_smul, hA2 k, one_smul]⟩)
    (fun k u _ ↦ by
      rw [TauCeti.QuaternionicProjectiveSpace.smul_mk]; congr 1; apply Subtype.ext
      rw [TauCeti.coe_quaternionUnitary_smul_sphere, TauCeti.quaternionUnitaryIsometry_apply])
    (quaternionicEmbed n) (continuous_quaternionicEmbed n) (inner_quaternionicEmbed n)
    (quaternionicMatrixToEuclidean n) (LinearMap.continuous_of_finiteDimensional _)
    (fun M ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_quaternionicMatrixToEuclidean]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq])
    (fun u ↦ quaternionicEmbed_mk n u) quaternionicDist_le_pi_div_two hc₁ hc₂ hball
  exact ⟨C, hC, fun N hN ↦ by simpa [Nat.cast_mul] using hpart N hN⟩

/-! ### 3. The Octonionic Projective Plane `𝕆ℙ²` -/

private lemma oct_star_smul (r : ℝ) (x : TauCeti.DivisionOctonionReal) :
    star (r • x) = r • star x :=
  TauCeti.CayleyDickson.ext
    (by simp [TauCeti.CayleyDickson.star_fst, TauCeti.CayleyDickson.smul_fst])
    (by simp [TauCeti.CayleyDickson.star_snd, TauCeti.CayleyDickson.smul_snd])

private lemma octNorm_embed_sub_sq (P Q : OctonionicProjectivePlane.CayleyPlane) :
    ‖OctonionicProjectivePlane.embed P - OctonionicProjectivePlane.embed Q‖ ^ 2 =
      (∑ i : Fin 3, (P.1.diag i - Q.1.diag i) ^ 2) +
        2 * ∑ i : Fin 3, ‖P.1.offDiag i - Q.1.offDiag i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self,
    OctonionicProjectivePlane.inner_embed, OctonionicProjectivePlane.inner_embed,
    OctonionicProjectivePlane.inner_embed,
    show OctonionicProjectivePlane.frobInner P.1 P.1 -
        2 * OctonionicProjectivePlane.frobInner P.1 Q.1 +
        OctonionicProjectivePlane.frobInner Q.1 Q.1 =
      OctonionicProjectivePlane.frobInner (P.1 - Q.1) (P.1 - Q.1) from by
        rw [OctonionicProjectivePlane.frobInner_sub_left,
          OctonionicProjectivePlane.frobInner_sub_right,
          OctonionicProjectivePlane.frobInner_sub_right,
          OctonionicProjectivePlane.frobInner_symm P.1 Q.1]; ring,
    OctonionicProjectivePlane.frobInner_eq_sum_diag_add_two_mul_inner]
  simp_rw [← sq, real_inner_self_eq_norm_sq]; rfl

private lemma octEmbed_entry_le (P Q : OctonionicProjectivePlane.CayleyPlane) :
    |P.1.diag 0 - Q.1.diag 0| ≤
      ‖OctonionicProjectivePlane.embed P - OctonionicProjectivePlane.embed Q‖ ∧
    ∀ i : Fin 3, ‖P.1.offDiag i - Q.1.offDiag i‖ ≤
      ‖OctonionicProjectivePlane.embed P - OctonionicProjectivePlane.embed Q‖ := by
  have hsq := octNorm_embed_sub_sq P Q
  refine ⟨(sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_, fun i ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  · rw [sq_abs, hsq]
    linarith [Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin 3 ↦ (P.1.diag j - Q.1.diag j) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ 0),
      Finset.sum_nonneg (s := Finset.univ)
        fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖P.1.offDiag j - Q.1.offDiag j‖]
  · rw [hsq]
    linarith [Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin 3 ↦ ‖P.1.offDiag j - Q.1.offDiag j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i),
      Finset.sum_nonneg (s := Finset.univ)
        fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (P.1.diag j - Q.1.diag j),
      sq_nonneg ‖P.1.offDiag i - Q.1.offDiag i‖]

private lemma octAffineChart_dist_le (x₁ y₁ x₂ y₂ : TauCeti.DivisionOctonionReal)
    (hx₁ : ‖x₁‖ ≤ 1) (hy₁ : ‖y₁‖ ≤ 1) (hx₂ : ‖x₂‖ ≤ 1) (hy₂ : ‖y₂‖ ≤ 1) :
    dist (OctonionicProjectivePlane.affineChartPoint x₁ y₁)
      (OctonionicProjectivePlane.affineChartPoint x₂ y₂) ≤
      9 * Real.pi * max ‖x₁ - x₂‖ ‖y₁ - y₂‖ := by
  set d := max ‖x₁ - x₂‖ ‖y₁ - y₂‖
  have hd0 : 0 ≤ d := le_max_of_le_left (norm_nonneg _)
  have hdx : ‖x₁ - x₂‖ ≤ d := le_max_left _ _; have hdy : ‖y₁ - y₂‖ ≤ d := le_max_right _ _
  let s₁ := 1 + ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2; let s₂ := 1 + ‖x₂‖ ^ 2 + ‖y₂‖ ^ 2
  have hs1 : 1 ≤ s₁ := by dsimp [s₁]; nlinarith [sq_nonneg ‖x₁‖, sq_nonneg ‖y₁‖]
  have hs2 : 1 ≤ s₂ := by dsimp [s₂]; nlinarith [sq_nonneg ‖x₂‖, sq_nonneg ‖y₂‖]
  have hsq_diff : ∀ a b : TauCeti.DivisionOctonionReal, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * ‖a - b‖ := fun a b ha hb ↦ by
    rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le a b) (abs_nonneg _) (by positivity)
  have hs_diff : |s₁ - s₂| ≤ 4 * d := by
    have h1 := hsq_diff x₁ x₂ hx₁ hx₂; have h2 := hsq_diff y₁ y₂ hy₁ hy₂
    dsimp [s₁, s₂]; rw [show (1 + ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2) - (1 + ‖x₂‖ ^ 2 + ‖y₂‖ ^ 2) =
      (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) + (‖y₁‖ ^ 2 - ‖y₂‖ ^ 2) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  let P := OctonionicProjectivePlane.affineChartPoint x₁ y₁
  let Q := OctonionicProjectivePlane.affineChartPoint x₂ y₂
  have hdiag_le : ∀ i : Fin 3, |P.1.diag i - Q.1.diag i| ≤ 6 * d := fun i ↦ by
    fin_cases i
    · simpa [P, Q, OctonionicProjectivePlane.affineChartPoint_diag, div_eq_inv_mul, s₁, s₂]
        using (inv_smul_sub_le hs1 hs2 hs_diff (a₁ := (1 : ℝ)) (a₂ := (1 : ℝ))
          (by norm_num)).trans (by norm_num; linarith)
    · simpa [P, Q, OctonionicProjectivePlane.affineChartPoint_diag, div_eq_inv_mul, s₁, s₂,
          Real.norm_eq_abs]
        using (inv_smul_sub_le hs1 hs2 hs_diff (a₁ := ‖x₁‖ ^ 2) (a₂ := ‖x₂‖ ^ 2)
          (by simpa using pow_le_pow_left₀ (norm_nonneg _) hx₂ 2)).trans
          (by rw [Real.norm_eq_abs]; linarith [hsq_diff x₁ x₂ hx₁ hx₂])
    · simpa [P, Q, OctonionicProjectivePlane.affineChartPoint_diag, div_eq_inv_mul, s₁, s₂,
          Real.norm_eq_abs]
        using (inv_smul_sub_le hs1 hs2 hs_diff (a₁ := ‖y₁‖ ^ 2) (a₂ := ‖y₂‖ ^ 2)
          (by simpa using pow_le_pow_left₀ (norm_nonneg _) hy₂ 2)).trans
          (by rw [Real.norm_eq_abs]; linarith [hsq_diff y₁ y₂ hy₁ hy₂])
  have hoff_le : ∀ i : Fin 3, ‖P.1.offDiag i - Q.1.offDiag i‖ ≤ 6 * d := fun i ↦ by
    fin_cases i <;> dsimp only <;>
      simp only [P, Q, OctonionicProjectivePlane.affineChartPoint_offDiag]
    · refine (inv_smul_sub_le hs1 hs2 hs_diff (a₁ := star x₁ * y₁) (a₂ := star x₂ * y₂) (by
        rw [norm_mul, norm_star]; exact (mul_le_mul hx₂ hy₂ (norm_nonneg _) zero_le_one).trans_eq
          (one_mul 1))).trans ?_
      have hm : ‖star x₁ * y₁ - star x₂ * y₂‖ ≤ 2 * d := by
        rw [show star x₁ * y₁ - star x₂ * y₂ = (star x₁ - star x₂) * y₁ +
          star x₂ * (y₁ - y₂) from by simp only [sub_mul, mul_sub]; abel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, ← star_sub, norm_star, norm_star]
        nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
      linarith
    · refine (inv_smul_sub_le hs1 hs2 hs_diff (a₁ := star y₁) (a₂ := star y₂)
        (by rw [norm_star]; exact hy₂)).trans ?_
      rw [← star_sub, norm_star]; linarith
    · exact (inv_smul_sub_le hs1 hs2 hs_diff (a₁ := x₁) (a₂ := x₂) hx₂).trans (by linarith)
  have hemb : ‖OctonionicProjectivePlane.embed P - OctonionicProjectivePlane.embed Q‖ ≤ 18 * d := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [octNorm_embed_sub_sq]
    have hd_sum : ∑ i : Fin 3, (P.1.diag i - Q.1.diag i) ^ 2 ≤ 3 * (6 * d) ^ 2 := by
      calc ∑ i : Fin 3, (P.1.diag i - Q.1.diag i) ^ 2
          ≤ ∑ _i : Fin 3, (6 * d) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiag_le i) 2
        _ = 3 * (6 * d) ^ 2 := by simp
    have ho_sum : ∑ i : Fin 3, ‖P.1.offDiag i - Q.1.offDiag i‖ ^ 2 ≤ 3 * (6 * d) ^ 2 := by
      calc ∑ i : Fin 3, ‖P.1.offDiag i - Q.1.offDiag i‖ ^ 2
          ≤ ∑ _i : Fin 3, (6 * d) ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hoff_le i) 2
        _ = 3 * (6 * d) ^ 2 := by simp
    nlinarith
  calc dist P Q ≤ (Real.pi / 2) *
        ‖OctonionicProjectivePlane.embed P - OctonionicProjectivePlane.embed Q‖ :=
        dist_le_pi_div_two_mul_norm_sub OctonionicProjectivePlane.embed (fun P Q ↦ by
          rw [OctonionicProjectivePlane.inner_embed_eq_cos_sq,
            OctonionicProjectivePlane.dist_eq_octonionicDist])
          (fun P Q ↦ by
            rw [OctonionicProjectivePlane.dist_eq_octonionicDist]
            exact OctonionicProjectivePlane.octonionicDist_le_pi_div_two P Q) P Q
    _ ≤ (Real.pi / 2) * (18 * d) := by gcongr
    _ = 9 * Real.pi * d := by ring

private def octChart (u : Fin 16 → ℝ) : OctonionicProjectivePlane.CayleyPlane :=
  let z := cubeToKVec 8 (by decide) TauCeti.DivisionOctonionReal.linearIsometryEquivTuple 2 u
  OctonionicProjectivePlane.affineChartPoint (z 0) (z 1)

private def octChartLipConst : ℝ≥0 :=
  ⟨9 * Real.pi * (Real.sqrt 8 * (2 + Real.sqrt 8)), by positivity⟩

private lemma octChart_lipschitzOnWith :
    LipschitzOnWith octChartLipConst octChart (unitCube 16) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_
  let e8 := TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
  let z := cubeToKVec 8 (by decide) e8 2 u; let w := cubeToKVec 8 (by decide) e8 2 v
  have hz1 := norm_cubeToKVec_le_one 8 (by decide) e8 2 hu
  have hw1 := norm_cubeToKVec_le_one 8 (by decide) e8 2 hv
  have h1 : dist (octChart u) (octChart v) ≤ 9 * Real.pi * max ‖z 0 - w 0‖ ‖z 1 - w 1‖ :=
    octAffineChart_dist_le (z 0) (z 1) (w 0) (w 1) (hz1 0) (hz1 1) (hw1 0) (hw1 1)
  have h2 : max ‖z 0 - w 0‖ ‖z 1 - w 1‖ ≤ ‖z - w‖ :=
    max_le (norm_le_pi_norm (z - w) 0) (norm_le_pi_norm (z - w) 1)
  have h3 : ‖z - w‖ ≤ Real.sqrt 8 * (2 + Real.sqrt 8) * dist u v := by
    rw [← dist_eq_norm]; exact dist_cubeToKVec_le 8 (by decide) e8 2 u v
  have hpi : 0 ≤ 9 * Real.pi := by positivity
  calc dist (octChart u) (octChart v)
      ≤ 9 * Real.pi * max ‖z 0 - w 0‖ ‖z 1 - w 1‖ := h1
    _ ≤ 9 * Real.pi * ‖z - w‖ := mul_le_mul_of_nonneg_left h2 hpi
    _ ≤ 9 * Real.pi * (Real.sqrt 8 * (2 + Real.sqrt 8) * dist u v) :=
        mul_le_mul_of_nonneg_left h3 hpi
    _ = (octChartLipConst : ℝ) * dist u v := by
        rw [show (octChartLipConst : ℝ) = 9 * Real.pi * (Real.sqrt 8 * (2 + Real.sqrt 8)) from rfl]
        ring

/-- Diameter-bounded equal-measure partition of the Cayley plane `𝕆ℙ²` (`D = 16`). -/
theorem exists_equalMeasure_boundedDiam_partition_octonionic :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Fin N → Set OctonionicProjectivePlane.CayleyPlane,
        (∀ j, MeasurableSet (A j)) ∧
        Pairwise (Function.onFun Disjoint A) ∧
        (⋃ j, A j) = Set.univ ∧
        (∀ j, OctonionicProjectivePlane.octonionicProjectiveMeasure.real (A j) = 1 / (N : ℝ)) ∧
        (∀ j, Metric.diam (A j) ≤ C * (N : ℝ) ^ (-(1 / (16 : ℝ)))) := by
  have hball_eq : ∀ (Q : OctonionicProjectivePlane.CayleyPlane) {r : ℝ},
      r ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
      OctonionicProjectivePlane.octonionicProjectiveMeasure.real (Metric.closedBall Q r) =
        2640 * ∫ θ in (0 : ℝ)..r, Real.sin θ ^ 15 * Real.cos θ ^ 7 := by
    intro Q r hr
    let μ := OctonionicProjectivePlane.octonionicProjectiveMeasure
    have hL : ∫⁻ P, (Set.Iic r).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (OctonionicProjectivePlane.octonionicDist Q P) ∂μ = μ (Metric.closedBall Q r) := by
      rw [show (fun P ↦ (Set.Iic r).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (OctonionicProjectivePlane.octonionicDist Q P)) =
          (Metric.closedBall Q r).indicator fun _ ↦ 1 from by
        ext P; by_cases h : OctonionicProjectivePlane.octonionicDist P Q ≤ r
        · simp [OctonionicProjectivePlane.dist_eq_octonionicDist,
            OctonionicProjectivePlane.octonionicDist_symm Q P, h]
        · simp [OctonionicProjectivePlane.dist_eq_octonionicDist,
            OctonionicProjectivePlane.octonionicDist_symm Q P, h],
        MeasureTheory.lintegral_indicator measurableSet_closedBall,
        MeasureTheory.setLIntegral_const, one_mul]
    have hR := OctonionicProjectivePlane.lintegral_zonal_octonionicProjectiveMeasure Q
      (g := (Set.Iic r).indicator fun _ ↦ (1 : ℝ≥0∞))
      (measurable_const.indicator measurableSet_Iic)
    rw [hL, OctonionicProjectivePlane.octZonalConst_eq] at hR
    have hae : (Set.Iic r ∩ Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) =ᵐ[volume] Set.Ioc 0 r := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · rw [show (Set.Iic r ∩ Set.Ioo (0 : ℝ) (Real.pi / 2)) \ Set.Ioc 0 r = ∅ from
          Set.sdiff_eq_empty.mpr fun θ ⟨hle, h0, _⟩ ↦ ⟨h0, hle⟩, measure_empty]
      · refine measure_mono_null (fun θ ⟨⟨h0, hle⟩, hn⟩ ↦ ?_) (measure_singleton (Real.pi / 2))
        by_contra hne
        exact hn ⟨hle, h0, lt_of_le_of_ne (hle.trans hr.2) hne⟩
    have hIoo : ∫⁻ θ in Set.Ioo 0 (Real.pi / 2),
        (Set.Iic r).indicator (fun _ ↦ (1 : ℝ≥0∞)) θ *
          ENNReal.ofReal (Real.sin θ ^ 15 * Real.cos θ ^ 7) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..r, Real.sin θ ^ 15 * Real.cos θ ^ 7) := by
      rw [show (fun θ ↦ (Set.Iic r).indicator (fun _ ↦ (1 : ℝ≥0∞)) θ *
          ENNReal.ofReal (Real.sin θ ^ 15 * Real.cos θ ^ 7)) =
          (Set.Iic r).indicator fun θ ↦ ENNReal.ofReal (Real.sin θ ^ 15 * Real.cos θ ^ 7) from by
        ext θ; by_cases h : θ ≤ r <;> simp [h],
        MeasureTheory.setLIntegral_indicator measurableSet_Iic,
        MeasureTheory.setLIntegral_congr hae, intervalIntegral.integral_of_le hr.1]
      symm; refine MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((Real.continuous_sin.pow 15).mul (Real.continuous_cos.pow 7)).integrableOn_Ioc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
        (by linarith [hθ.2, hr.2, Real.pi_pos])) 15)
        (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
          hθ.2.trans hr.2⟩) 7)
    rw [hIoo, ← ENNReal.ofReal_mul (by norm_num)] at hR
    rw [Measure.real, hR, ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hr.1 fun θ hθ ↦ mul_nonneg
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
          (by linarith [hθ.2, hr.2, Real.pi_pos])) 15)
        (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
          hθ.2.trans hr.2⟩) 7)))]
  obtain ⟨hc₁, hc₂, hball⟩ := closedBall_bounds_of_zonal_integral
    OctonionicProjectivePlane.octonionicProjectiveMeasure (D := 16) (a := 15) (b := 7)
    (by decide) rfl (by norm_num) hball_eq
  let f : OctonionicProjectivePlane.CayleyPlane → Fin 3 → ℝ := fun P i ↦ P.1.diag i
  let S : Fin 3 → Set OctonionicProjectivePlane.CayleyPlane :=
    fun k ↦ { P | (∀ j < k, f P j < f P k) ∧ (∀ j, f P j ≤ f P k) }
  let T : Fin 3 → Set OctonionicProjectivePlane.CayleyPlane := fun k ↦ { P | ∀ j, f P j ≤ f P k }
  obtain ⟨hSm, hTm, hSd, hSu, hST⟩ := sector_partition_of_coords (by decide : 1 ≤ 3) f fun i ↦
    (OctonionicProjectivePlane.continuous_diag i).measurable
  let τ : Fin 3 → OctonionicProjectivePlane.CayleyPlane → OctonionicProjectivePlane.CayleyPlane :=
    ![id, OctonionicProjectivePlane.cycleAut.symm.toPlane,
      OctonionicProjectivePlane.cycleAut.toPlane]
  let τ_inv : Fin 3 → OctonionicProjectivePlane.CayleyPlane →
    OctonionicProjectivePlane.CayleyPlane :=
    ![id, OctonionicProjectivePlane.cycleAut.toPlane,
      OctonionicProjectivePlane.cycleAut.symm.toPlane]
  have hτ_mp : ∀ k, MeasurePreserving (τ_inv k)
      OctonionicProjectivePlane.octonionicProjectiveMeasure
      OctonionicProjectivePlane.octonionicProjectiveMeasure := fun k ↦ by
    fin_cases k
    · exact MeasurePreserving.id _
    · exact OctonionicProjectivePlane.measurePreserving_toPlane_of_isGeneratedJordanAut
        OctonionicProjectivePlane.IsGeneratedJordanAut.cycle
    · exact OctonionicProjectivePlane.measurePreserving_toPlane_of_isGeneratedJordanAut
        OctonionicProjectivePlane.IsGeneratedJordanAut.cycle.symm
  have hτ_iso : ∀ k P Q, dist (τ k P) (τ k Q) = dist P Q := fun k P Q ↦ by
    fin_cases k <;> simp [τ, OctonionicProjectivePlane.dist_eq_octonionicDist,
      OctonionicProjectivePlane.octonionicDist_toPlane]
  have hτ_inv : ∀ k P, τ_inv k (τ k P) = P ∧ τ k (τ_inv k P) = P := fun k P ↦ by
    fin_cases k <;> simp [τ, τ_inv]
  have hτ_T : ∀ k, (τ_inv k)⁻¹' (T ⟨0, by decide⟩) = T k := fun k ↦ by
    ext P; fin_cases k
    · simp [T, τ_inv, f]
    · suffices (∀ j : Fin 3, P.1.diag (j + 1) ≤ P.1.diag 1) ↔
          (∀ j : Fin 3, P.1.diag j ≤ P.1.diag 1) by
        simpa [T, τ_inv, f] using this
      exact ⟨fun h j ↦ by fin_cases j <;> first | exact le_rfl | exact h 1 | exact h 2,
        fun h j ↦ h (j + 1)⟩
    · suffices (∀ j : Fin 3, P.1.diag (j + 2) ≤ P.1.diag 2) ↔
          (∀ j : Fin 3, P.1.diag j ≤ P.1.diag 2) by
        simpa [T, τ_inv, f] using this
      exact ⟨fun h j ↦ by fin_cases j <;> first | exact le_rfl | exact h 1 | exact h 2,
        fun h j ↦ h (j + 2)⟩
  let e8 := TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
  have he8_1 : e8.symm (EuclideanSpace.single ⟨0, by decide⟩ 1) = 1 :=
    e8.symm_apply_eq.mpr (by
      ext i; fin_cases i <;>
        simp [e8, TauCeti.DivisionOctonionReal.linearIsometryEquivTuple_apply])
  have hL₁_pos : 0 < octChartLipConst := by
    rw [← NNReal.coe_pos]; change 0 < 9 * Real.pi * (Real.sqrt 8 * (2 + Real.sqrt 8)); positivity
  let L₂_val : ℝ := 3 * Real.sqrt 8 * (6 * Real.sqrt 2)
  have hL₂_val : 0 < L₂_val := by positivity
  let L₂ : ℝ≥0 := ⟨L₂_val, hL₂_val.le⟩
  have hL₂_pos : 0 < L₂ := NNReal.coe_pos.mp hL₂_val
  have hφ₀_anti : ∀ u ∈ unitCube 16, ∀ v ∈ unitCube 16,
      dist u v ≤ (L₂ : ℝ) * dist (octChart u) (octChart v) := fun u hu v hv ↦ by
    let z := cubeToKVec 8 (by decide) e8 2 u; let w := cubeToKVec 8 (by decide) e8 2 v
    have hz1 := norm_cubeToKVec_le_one 8 (by decide) e8 2 hu
    have hw1 := norm_cubeToKVec_le_one 8 (by decide) e8 2 hv
    let d₁ := (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)⁻¹; let d₂ := (1 + ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)⁻¹
    have hd1_pos : 0 < d₁ := by dsimp [d₁]; positivity
    have hd1_lb : (3 : ℝ)⁻¹ ≤ d₁ := inv_anti₀ (by positivity) (by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hz1 0) 2,
        pow_le_pow_left₀ (norm_nonneg _) (hz1 1) 2])
    have hemb : ‖OctonionicProjectivePlane.embed (octChart u) -
        OctonionicProjectivePlane.embed (octChart v)‖ ≤
        Real.sqrt 2 * dist (octChart u) (octChart v) := by
      rw [OctonionicProjectivePlane.norm_embed_sub_embed,
        OctonionicProjectivePlane.dist_eq_octonionicDist]
      exact mul_le_mul_of_nonneg_left
        (Real.sin_le (OctonionicProjectivePlane.octonionicDist_nonneg _ _)) (Real.sqrt_nonneg _)
    obtain ⟨hd_diff, hoff_diff⟩ := octEmbed_entry_le (octChart u) (octChart v)
    have hdiff_d : |d₁ - d₂| ≤ Real.sqrt 2 * dist (octChart u) (octChart v) := by
      simpa [octChart, OctonionicProjectivePlane.affineChartPoint_diag_zero, d₁, d₂] using
        hd_diff.trans hemb
    have hz0_diff : ‖z 0 - w 0‖ ≤ 6 * Real.sqrt 2 * dist (octChart u) (octChart v) := by
      have hm1 : (octChart u).1.offDiag 2 = d₁ • z 0 := by
        dsimp only [octChart]; rw [OctonionicProjectivePlane.affineChartPoint_offDiag]; rfl
      have hm2 : (octChart v).1.offDiag 2 = d₂ • w 0 := by
        dsimp only [octChart]; rw [OctonionicProjectivePlane.affineChartPoint_offDiag]; rfl
      exact (z_sub_le_of_weighted_diff hd1_pos hd1_lb (by norm_num) hm1 hm2 (hw1 0) hdiff_d
        ((hoff_diff 2).trans hemb)).trans_eq (by ring)
    have hz1_diff : ‖z 1 - w 1‖ ≤ 6 * Real.sqrt 2 * dist (octChart u) (octChart v) := by
      have hm1 : star (octChart u).1.offDiag 1 = d₁ • z 1 := by
        dsimp only [octChart]; rw [OctonionicProjectivePlane.affineChartPoint_offDiag]
        change star (d₁ • star (z 1)) = d₁ • z 1; rw [oct_star_smul, star_star]
      have hm2 : star (octChart v).1.offDiag 1 = d₂ • w 1 := by
        dsimp only [octChart]; rw [OctonionicProjectivePlane.affineChartPoint_offDiag]
        change star (d₂ • star (w 1)) = d₂ • w 1; rw [oct_star_smul, star_star]
      have hmo : ‖star (octChart u).1.offDiag 1 - star (octChart v).1.offDiag 1‖ ≤
          Real.sqrt 2 * dist (octChart u) (octChart v) := by
        have hsub : star ((octChart u).1.offDiag 1 - (octChart v).1.offDiag 1) =
            star (octChart u).1.offDiag 1 - star (octChart v).1.offDiag 1 := star_sub _ _
        rw [← hsub, norm_star]
        exact (hoff_diff 1).trans hemb
      exact (z_sub_le_of_weighted_diff hd1_pos hd1_lb (by norm_num) hm1 hm2 (hw1 1) hdiff_d
        hmo).trans_eq (by ring)
    have hzw : ‖z - w‖ ≤ 6 * Real.sqrt 2 * dist (octChart u) (octChart v) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j; fin_cases j <;> assumption
    calc dist u v = dist (KVecToCube 8 (by decide) e8 2 z) (KVecToCube 8 (by decide) e8 2 w) := by
          simp [z, w, KVecToCube_cubeToKVec]
      _ ≤ (3 * Real.sqrt 8) * ‖z - w‖ := dist_KVecToCube_le 8 (by decide) e8 2 z w
      _ ≤ (3 * Real.sqrt 8) * (6 * Real.sqrt 2 * dist (octChart u) (octChart v)) := by gcongr
      _ = (L₂ : ℝ) * dist (octChart u) (octChart v) := by
          change _ = L₂_val * _; dsimp [L₂_val]; ring
  let ψ₀ : OctonionicProjectivePlane.CayleyPlane → Fin 16 → ℝ := fun P ↦
    if 0 < P.1.diag 0 then KVecToCube 8 (by decide) e8 2
      ![(P.1.diag 0)⁻¹ • P.1.offDiag 2, (P.1.diag 0)⁻¹ • star (P.1.offDiag 1)] else 0
  have hψ₀m : Measurable ψ₀ := by
    refine measurable_ite_of_continuousOn_isOpen OctonionicProjectivePlane.isOpen_diag_zero_pos
      ((LipschitzWith.of_dist_le_mul (K := ⟨3 * Real.sqrt 8, by positivity⟩) (fun a b ↦
        (dist_KVecToCube_le 8 (by decide) e8 2 a b).trans_eq (by rw [dist_eq_norm]; rfl))
      ).continuous.comp_continuousOn (continuousOn_pi.mpr fun j ↦ ?_)) 0
    have hd0 : ContinuousOn (fun P : OctonionicProjectivePlane.CayleyPlane ↦ (P.1.diag 0)⁻¹)
        { P | 0 < P.1.diag 0 } :=
      (OctonionicProjectivePlane.continuous_diag 0).continuousOn.inv₀ fun _ h ↦ ne_of_gt h
    fin_cases j
    · exact hd0.smul (OctonionicProjectivePlane.continuous_offDiag 2).continuousOn
    · exact hd0.smul
        (continuous_star.comp (OctonionicProjectivePlane.continuous_offDiag 1)).continuousOn
  have hT0_pos : ∀ P ∈ T ⟨0, by decide⟩, 0 < P.1.diag 0 := fun P hP ↦ by
    have htr : ∑ i : Fin 3, P.1.diag i = 1 := by
      simpa [TauCeti.CompactAlbertAlgebra.trace_apply] using
        OctonionicProjectivePlane.trace_eq_one P
    have hle : 1 ≤ 3 * P.1.diag 0 := by
      calc (1 : ℝ) = ∑ i : Fin 3, P.1.diag i := htr.symm
        _ ≤ ∑ _i : Fin 3, P.1.diag 0 := Finset.sum_le_sum fun i _ ↦ hP i
        _ = 3 * P.1.diag 0 := by simp
    linarith
  have hψ₀u : ∀ P ∈ T ⟨0, by decide⟩, ψ₀ P ∈ unitCube 16 := fun P hP ↦ by
    have h0 := hT0_pos P hP
    dsimp [ψ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    refine mem_unitCube_KVecToCube 8 (by decide) e8 2 fun j ↦ ?_
    fin_cases j
    · change ‖(P.1.diag 0)⁻¹ • P.1.offDiag 2‖ ≤ 1
      have h1 : ‖(P.1.diag 0)⁻¹ • P.1.offDiag 2‖ = (P.1.diag 0)⁻¹ * ‖P.1.offDiag 2‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le)]
      have hsq : ((P.1.diag 0)⁻¹ * ‖P.1.offDiag 2‖) ^ 2 ≤ 1 := by
        rw [mul_pow, inv_pow, show ‖P.1.offDiag 2‖ ^ 2 = P.1.diag 0 * P.1.diag 1 from by
            simpa using OctonionicProjectivePlane.norm_sq_offDiag_eq P 2,
          show (P.1.diag 0 ^ 2)⁻¹ * (P.1.diag 0 * P.1.diag 1) = P.1.diag 1 / P.1.diag 0 by
            field_simp [h0.ne']]
        exact (div_le_one h0).mpr (hP 1)
      rw [h1]; exact (abs_le_of_sq_le_sq' (hsq.trans_eq (one_pow 2).symm) zero_le_one).2
    · change ‖(P.1.diag 0)⁻¹ • star (P.1.offDiag 1)‖ ≤ 1
      have h1 : ‖(P.1.diag 0)⁻¹ • star (P.1.offDiag 1)‖ = (P.1.diag 0)⁻¹ * ‖P.1.offDiag 1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le), norm_star]
      have hsq : ((P.1.diag 0)⁻¹ * ‖P.1.offDiag 1‖) ^ 2 ≤ 1 := by
        rw [mul_pow, inv_pow, show ‖P.1.offDiag 1‖ ^ 2 = P.1.diag 2 * P.1.diag 0 from by
            simpa using OctonionicProjectivePlane.norm_sq_offDiag_eq P 1,
          show (P.1.diag 0 ^ 2)⁻¹ * (P.1.diag 2 * P.1.diag 0) = P.1.diag 2 / P.1.diag 0 by
            field_simp [h0.ne']]
        exact (div_le_one h0).mpr (hP 2)
      rw [h1]; exact (abs_le_of_sq_le_sq' (hsq.trans_eq (one_pow 2).symm) zero_le_one).2
  have hφ₀ψ₀ : ∀ P ∈ T ⟨0, by decide⟩, octChart (ψ₀ P) = P := fun P hP ↦ by
    have h0 := hT0_pos P hP
    dsimp [octChart, ψ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, cubeToKVec_KVecToCube]
    exact (OctonionicProjectivePlane.eq_affineChartPoint_of_diag_zero_pos h0).symm
  have hnull_k : ∀ k, (volume : Measure (Fin 16 → ℝ))
      { u ∈ unitCube 16 | τ k (octChart u) ∉ S k } = 0 := fun k ↦ by
    refine measure_mono_null (fun u hu ↦ by
      simp only [Set.mem_sep_iff] at hu ⊢; refine ⟨hu.1, ?_⟩
      let z := cubeToKVec 8 (by decide) e8 2 u
      have hz1 := norm_cubeToKVec_le_one 8 (by decide) e8 2 hu.1
      have hd_pos : 0 < 1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by positivity
      have hf_diag : (octChart u).1.diag =
          ![1 / (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2),
            ‖z 0‖ ^ 2 / (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2),
            ‖z 1‖ ^ 2 / (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)] := by
        dsimp only [octChart, z]
        exact OctonionicProjectivePlane.affineChartPoint_diag _ _
      have hf0 : f (octChart u) 0 = (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)⁻¹ := by
        change (octChart u).1.diag 0 = _; rw [hf_diag]; simp [one_div]
      have hf1 : f (octChart u) 1 = ‖z 0‖ ^ 2 * (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)⁻¹ := by
        change (octChart u).1.diag 1 = _; rw [hf_diag]; simp [div_eq_mul_inv]
      have hf2 : f (octChart u) 2 = ‖z 1‖ ^ 2 * (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)⁻¹ := by
        change (octChart u).1.diag 2 = _; rw [hf_diag]; simp [div_eq_mul_inv]
      have hle0 : ∀ i : Fin 3, f (octChart u) i ≤ f (octChart u) 0 := fun i ↦ by
        fin_cases i
        · exact le_rfl
        · change f (octChart u) 1 ≤ f (octChart u) 0; rw [hf1, hf0]
          exact mul_le_of_le_one_left (by positivity)
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hz1 0) 2)
        · change f (octChart u) 2 ≤ f (octChart u) 0; rw [hf2, hf0]
          exact mul_le_of_le_one_left (by positivity)
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hz1 1) 2)
      have hf_tau1 : ∀ i : Fin 3,
          f (OctonionicProjectivePlane.cycleAut.symm.toPlane (octChart u)) i =
            f (octChart u) (i + 2) := fun i ↦ by
        change (OctonionicProjectivePlane.cycleAut.symm.toPlane (octChart u)).1.diag i = _
        rw [OctonionicProjectivePlane.JordanAut.toPlane_coe,
          OctonionicProjectivePlane.cycleAut_symm_diag]
      have hf_tau2 : ∀ i : Fin 3,
          f (OctonionicProjectivePlane.cycleAut.toPlane (octChart u)) i =
            f (octChart u) (i + 1) := fun i ↦ by
        change (OctonionicProjectivePlane.cycleAut.toPlane (octChart u)).1.diag i = _
        rw [OctonionicProjectivePlane.JordanAut.toPlane_coe,
          OctonionicProjectivePlane.cycleAut_diag]
      have hτ_le : ∀ i : Fin 3, f (τ k (octChart u)) i ≤ f (τ k (octChart u)) k := fun i ↦ by
        fin_cases k
        · exact hle0 i
        · change f (OctonionicProjectivePlane.cycleAut.symm.toPlane (octChart u)) i ≤
              f (OctonionicProjectivePlane.cycleAut.symm.toPlane (octChart u)) 1
          rw [hf_tau1 i, hf_tau1 1]; simpa using hle0 (i + 2)
        · change f (OctonionicProjectivePlane.cycleAut.toPlane (octChart u)) i ≤
              f (OctonionicProjectivePlane.cycleAut.toPlane (octChart u)) 2
          rw [hf_tau2 i, hf_tau2 2]; simpa using hle0 (i + 1)
      have hlt_fail : ∃ i < k, ¬ (f (τ k (octChart u)) i < f (τ k (octChart u)) k) := by
        by_contra hnone; push Not at hnone; exact hu.2 ⟨hnone, hτ_le⟩
      rcases hlt_fail with ⟨i, hik, hnot⟩
      have heq := le_antisymm (hτ_le i) (not_lt.mp hnot)
      have hz_eq1 : ‖z 0‖ = 1 ∨ ‖z 1‖ = 1 := by
        fin_cases k <;> fin_cases i <;> simp at hik
        · change f (OctonionicProjectivePlane.cycleAut.symm.toPlane (octChart u)) 0 =
              f (OctonionicProjectivePlane.cycleAut.symm.toPlane (octChart u)) 1 at heq
          rw [hf_tau1 0, hf_tau1 1] at heq
          change f (octChart u) 2 = f (octChart u) 0 at heq
          rw [hf2, hf0] at heq
          have hsq : ‖z 1‖ ^ 2 = 1 := mul_right_cancel₀ (inv_ne_zero hd_pos.ne')
            (heq.trans (one_mul _).symm)
          exact Or.inr ((sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (z 1)]))
        · change f (OctonionicProjectivePlane.cycleAut.toPlane (octChart u)) 0 =
              f (OctonionicProjectivePlane.cycleAut.toPlane (octChart u)) 2 at heq
          rw [hf_tau2 0, hf_tau2 2] at heq
          change f (octChart u) 1 = f (octChart u) 0 at heq
          rw [hf1, hf0] at heq
          have hsq : ‖z 0‖ ^ 2 = 1 := mul_right_cancel₀ (inv_ne_zero hd_pos.ne')
            (heq.trans (one_mul _).symm)
          exact Or.inl ((sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (z 0)]))
        · change f (OctonionicProjectivePlane.cycleAut.toPlane (octChart u)) 1 =
              f (OctonionicProjectivePlane.cycleAut.toPlane (octChart u)) 2 at heq
          rw [hf_tau2 1, hf_tau2 2] at heq
          change f (octChart u) 2 = f (octChart u) 0 at heq
          rw [hf2, hf0] at heq
          have hsq : ‖z 1‖ ^ 2 = 1 := mul_right_cancel₀ (inv_ne_zero hd_pos.ne')
            (heq.trans (one_mul _).symm)
          exact Or.inr ((sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (z 1)]))
      rcases hz_eq1 with h | h
      · exact exists_abs_eq_one_of_norm_cubeToKVec 8 (by decide) e8 2 (j := 0) h
      · exact exists_abs_eq_one_of_norm_cubeToKVec 8 (by decide) e8 2 (j := 1) h)
      (volume_unitCube_abs_eq_one_eq_zero 16)
  have hp₀_fix : ∀ k, τ k (octChart (fun _ ↦ 1)) = octChart (fun _ ↦ 1) := fun k ↦ by
    have hones : cubeToKVec 8 (by decide) e8 2 (fun _ ↦ 1) = fun _ ↦ 1 := by
      rw [cubeToKVec_ones, he8_1]
    change τ k (OctonionicProjectivePlane.affineChartPoint _ _) =
      OctonionicProjectivePlane.affineChartPoint _ _
    rw [hones]; fin_cases k
    · rfl
    · apply OctonionicProjectivePlane.ext; refine TauCeti.CompactAlbertAlgebra.ext
        (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
        fin_cases i <;> simp [τ, OctonionicProjectivePlane.affineChartPoint_diag,
          OctonionicProjectivePlane.affineChartPoint_offDiag]
    · apply OctonionicProjectivePlane.ext; refine TauCeti.CompactAlbertAlgebra.ext
        (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
        fin_cases i <;> simp [τ, OctonionicProjectivePlane.affineChartPoint_diag,
          OctonionicProjectivePlane.affineChartPoint_offDiag]
  exact exists_equalMeasure_partition_of_symm_chart
    OctonionicProjectivePlane.octonionicProjectiveMeasure (D := 16) (d := 3)
    (by decide) (by decide) hc₁ hc₂ Real.pi_div_two_pos Real.pi_div_two_pos hball
    (fun P Q ↦ by
      rw [OctonionicProjectivePlane.dist_eq_octonionicDist]
      exact OctonionicProjectivePlane.octonionicDist_le_pi_div_two P Q)
    hSm hTm hSd hSu hST τ τ_inv hτ_mp hτ_iso hτ_inv hτ_T hL₁_pos hL₂_pos
    octChart octChart_lipschitzOnWith hφ₀_anti ψ₀ hψ₀m hψ₀u hφ₀ψ₀ hnull_k hp₀_fix

end ProjectiveSpaceMetric

end
