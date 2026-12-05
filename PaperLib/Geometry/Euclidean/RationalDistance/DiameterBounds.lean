/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.RationalDistance.UnitCircle

/-!
# Quantitative Diameter Lower Bounds for Non-Collinear Planar Integral-Distance Sets

This module establishes under standard Lean axioms Erdős's unconditional quadratic cardinality
upper bound and square-root diameter lower bound for finite non-collinear planar integral-distance
point sets, together with sharpness counterexamples showing that neither non-collinearity nor
distance integrality can be omitted for superpolynomial diameter lower bounds of order
`|P| ^ (c * log (log |P|))`.

## Main results

* Unconditional Erdős diameter lower bounds in `PaperLib.EuclideanGeometry`:
  `one_le_diam_of_not_collinear_isIntegralDistanceSet`,
  `card_le_four_mul_diam_add_one_sq_of_not_collinear_isIntegralDistanceSet`,
  `sqrt_card_div_two_sub_one_le_diam_of_not_collinear_isIntegralDistanceSet`.
* `PaperLib.EuclideanGeometry.diam_intAxisFinset`,
  `PaperLib.EuclideanGeometry.exists_collinear_isIntegralDistanceSet_diam_lt_rpow_log_log`,
  `PaperLib.EuclideanGeometry.exists_not_collinear_isRationalDistanceSet_diam_le`:
  sharpness counterexamples under standard Lean axioms when dropping `¬ Collinear` or
  `IsIntegralDistanceSet`.
## References

* N. H. Anning and P. Erdős, *Integral distances*, Bull. Amer. Math. Soc. **51** (1945),
  598--600, DOI `10.1090/s0002-9904-1945-08407-9`.
* P. Erdős, *Integral distances*, Bull. Amer. Math. Soc. **51** (1945), 996,
  DOI `10.1090/s0002-9904-1945-08490-0`.
* P. Brass, W. Moser, and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005,
  DOI `10.1007/0-387-29929-7`.
* R. K. Guy, *Unsolved Problems in Number Theory*, Springer, 2004,
  DOI `10.1007/978-0-387-26677-0`.
* R. Greenfeld, M. Iliopoulou, and S. Peluse, *On integer distance sets*, preprint (2024;
  revised 2025), DOI `10.48550/arXiv.2401.10821`.
-/

public section

namespace PaperLib.EuclideanGeometry

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

@[simp] private lemma vec2_zero (x y : ℝ) : (!₂[x, y] : R2) 0 = x := rfl

@[simp] private lemma vec2_one (x y : ℝ) : (!₂[x, y] : R2) 1 = y := rfl

private lemma r2_dist_sq (u v : R2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma exists_three_not_collinear_of_not_collinear {S : Set R2}
    (hnc : ¬ Collinear ℝ S) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ¬ Collinear ℝ ({A, B, C} : Set R2) := by
  by_contra! hallCol
  have hnt : S.Nontrivial := by
    by_contra hnotnt
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact hnc (collinear_empty ℝ R2)
    · have hsub : S ⊆ ({x} : Set R2) := fun y hy ↦
        Set.mem_singleton_iff.mpr (Set.not_nontrivial_iff.mp hnotnt hy hx)
      exact hnc ((collinear_singleton ℝ x).subset hsub)
  obtain ⟨A, hA, B, hB, hAB⟩ := hnt
  have hsub_line : S ⊆ (line[ℝ, A, B] : Set R2) := fun X hX ↦
    (hallCol A hA B hB X hX).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB
  have hspan_le : vectorSpan ℝ S ≤ vectorSpan ℝ ({A, B} : Set R2) := by
    rw [← direction_affineSpan, ← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hsub_line)
  exact hnc ((Submodule.rank_mono hspan_le).trans (collinear_pair ℝ A B))

/-! ### Section 1: Unconditional Erdős Diameter Lower Bounds under standard Lean axioms -/

/-- Every finite non-collinear planar integral-distance set has Euclidean diameter at least `1`. -/
theorem one_le_diam_of_not_collinear_isIntegralDistanceSet
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hInt : IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    1 ≤ Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨A, hA, B, hB, C, -, hABC⟩ := exists_three_not_collinear_of_not_collinear hnc
  have hAB_ne : A ≠ B := fun h ↦ hABC (by rw [h]; simpa using collinear_pair ℝ B C)
  obtain ⟨n, hn⟩ := isIntegralDistanceSet_iff_exists_nat.mp hInt hA hB
  have hn_pos : 0 < (n : ℝ) := hn ▸ dist_pos.mpr hAB_ne
  have hn_ge : 1 ≤ n := by
    exact_mod_cast Int.lt_iff_add_one_le.mp (by exact_mod_cast hn_pos : (0 : ℤ) < n)
  calc (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_ge
    _ = dist A B := hn.symm
    _ ≤ Metric.diam (P : Set R2) := Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hA hB

/-- **Erdős's Quadratic Cardinality Bound**: every finite non-collinear planar integral-distance set
`P` satisfies `(P.card : ℝ) ≤ 4 * (Metric.diam (P : Set _) + 1) ^ 2`. -/
theorem card_le_four_mul_diam_add_one_sq_of_not_collinear_isIntegralDistanceSet
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hInt : IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    (P.card : ℝ) ≤ 4 * (Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) + 1) ^ 2 := by
  obtain ⟨A, hA, B, hB, C, hC, hABC⟩ := exists_three_not_collinear_of_not_collinear hnc
  obtain ⟨hfin, hncard⟩ := finite_and_ncard_le_of_int_dist_three hABC
  have hsub : (P : Set R2) ⊆
      {X : R2 | (∃ d : ℤ, dist A X = d) ∧ (∃ d : ℤ, dist B X = d) ∧ (∃ d : ℤ, dist C X = d)} := by
    rw [isIntegralDistanceSet_iff] at hInt
    exact fun X hX ↦ ⟨hInt hA hX, hInt hB hX, hInt hC hX⟩
  have hcard_nat : P.card ≤ 4 * (⌊dist A B⌋₊ + 1) * (⌊dist A C⌋₊ + 1) := by
    calc P.card = (P : Set R2).ncard := (Set.ncard_coe_finset P).symm
      _ ≤ _ := (Set.ncard_le_ncard hsub hfin).trans hncard
  have hAB_le : (⌊dist A B⌋₊ : ℝ) ≤ Metric.diam (P : Set R2) :=
    (Nat.floor_le dist_nonneg).trans (Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hA hB)
  have hAC_le : (⌊dist A C⌋₊ : ℝ) ≤ Metric.diam (P : Set R2) :=
    (Nat.floor_le dist_nonneg).trans (Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hA hC)
  have hcard_real : (P.card : ℝ) ≤ 4 * ((⌊dist A B⌋₊ : ℝ) + 1) * ((⌊dist A C⌋₊ : ℝ) + 1) := by
    exact_mod_cast hcard_nat
  nlinarith [Nat.cast_nonneg (α := ℝ) ⌊dist A B⌋₊, Nat.cast_nonneg (α := ℝ) ⌊dist A C⌋₊,
    Metric.diam_nonneg (s := (P : Set R2))]

/-- **Erdős's Unconditional Diameter Lower Bound**: every finite non-collinear planar
integral-distance set `P` satisfies `Real.sqrt (P.card : ℝ) / 2 - 1 ≤ Metric.diam (P : Set _)`. -/
theorem sqrt_card_div_two_sub_one_le_diam_of_not_collinear_isIntegralDistanceSet
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hInt : IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    Real.sqrt (P.card : ℝ) / 2 - 1 ≤ Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsq : (P.card : ℝ) ≤ (2 * (Metric.diam (P : Set R2) + 1)) ^ 2 := by
    linarith [card_le_four_mul_diam_add_one_sq_of_not_collinear_isIntegralDistanceSet hnc hInt]
  have hnn : 0 ≤ 2 * (Metric.diam (P : Set R2) + 1) := by
    linarith [Metric.diam_nonneg (s := (P : Set R2))]
  have hsqrt : Real.sqrt (P.card : ℝ) ≤ 2 * (Metric.diam (P : Set R2) + 1) := by
    calc Real.sqrt (P.card : ℝ)
        ≤ Real.sqrt ((2 * (Metric.diam (P : Set R2) + 1)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * (Metric.diam (P : Set R2) + 1) := Real.sqrt_sq hnn
  linarith

/-! ### Section 2: Sharpness Counterexamples under standard Lean axioms -/

/-- For `1 ≤ N`, the horizontal integer segment `intAxisFinset N = {(k, 0) | 1 ≤ k ≤ N}` has exact
Euclidean diameter `(N : ℝ) - 1`. -/
theorem diam_intAxisFinset {N : ℕ} (hN : 1 ≤ N) :
    Metric.diam (intAxisFinset N : Set (EuclideanSpace ℝ (Fin 2))) = (N : ℝ) - 1 := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hN_nn fun x hx y hy ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_intAxisFinset.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_intAxisFinset.mp hy
    rw [Finset.mem_Icc] at hi hj
    have hd : dist (!₂[(i : ℝ), 0] : R2) (!₂[(j : ℝ), 0] : R2) = |(i : ℝ) - (j : ℝ)| :=
      (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (by rw [r2_dist_sq, sq_abs]; simp)
    rw [hd, abs_le]
    have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi.1
    have hiN : (i : ℝ) ≤ N := Nat.cast_le.mpr hi.2
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj.1
    have hjN : (j : ℝ) ≤ N := Nat.cast_le.mpr hj.2
    exact ⟨by linarith, by linarith⟩
  · have h1_mem : (!₂[(1 : ℝ), 0] : R2) ∈ (intAxisFinset N : Set R2) :=
      Finset.mem_coe.mpr (mem_intAxisFinset.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, by simp⟩)
    have hN_mem : (!₂[(N : ℝ), 0] : R2) ∈ (intAxisFinset N : Set R2) :=
      Finset.mem_coe.mpr (mem_intAxisFinset.mpr ⟨N, Finset.mem_Icc.mpr ⟨hN, le_rfl⟩, rfl⟩)
    have hd : dist (!₂[(1 : ℝ), 0] : R2) (!₂[(N : ℝ), 0] : R2) = (N : ℝ) - 1 := by
      have hsq : dist (!₂[(1 : ℝ), 0] : R2) (!₂[(N : ℝ), 0] : R2) ^ 2 = ((N : ℝ) - 1) ^ 2 := by
        rw [r2_dist_sq, vec2_zero, vec2_zero, vec2_one, vec2_one]; ring
      exact (sq_eq_sq₀ dist_nonneg hN_nn).mp hsq
    calc (N : ℝ) - 1 = dist (!₂[(1 : ℝ), 0] : R2) (!₂[(N : ℝ), 0] : R2) := hd.symm
      _ ≤ Metric.diam (intAxisFinset N : Set R2) :=
          Metric.dist_le_diam_of_mem (intAxisFinset N).finite_toSet.isBounded h1_mem hN_mem

/-- Necessity of non-collinearity for superpolynomial diameter lower bounds
`(P.card : ℝ) ^ (c * log (log P.card)) ≤ Metric.diam (P : Set _)`: for every `c > 0` and every
threshold `M : ℕ`, there exists a finite collinear planar integral-distance set `P` with
`M ≤ P.card` whose diameter is strictly smaller than `(P.card : ℝ) ^ (c * log (log P.card))`. -/
theorem exists_collinear_isIntegralDistanceSet_diam_lt_rpow_log_log
    {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      M ≤ P.card ∧
      Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) <
        (P.card : ℝ) ^ (c * Real.log (Real.log (P.card : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.exp (2 / c)))
  let N : ℕ := max (max M 2) N₀
  have hNM : M ≤ N := (le_max_left M 2).trans (le_max_left _ N₀)
  have hN2 : 2 ≤ N := (le_max_right M 2).trans (le_max_left _ N₀)
  have hNN₀ : N₀ ≤ N := le_max_right _ N₀
  have hexp_lt : Real.exp (Real.exp (2 / c)) < (N : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr hNN₀)
  have hlog1 : Real.exp (2 / c) < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog2 : 2 / c < Real.log (Real.log (N : ℝ)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlog1
  have hexp_ge : 2 ≤ c * Real.log (Real.log (N : ℝ)) := by
    have hmul : c * (2 / c) < c * Real.log (Real.log (N : ℝ)) :=
      mul_lt_mul_of_pos_left hlog2 hc
    rw [mul_div_cancel₀ 2 hc.ne'] at hmul
    exact hmul.le
  refine ⟨intAxisFinset N, by simpa using hNM, collinear_intAxisFinset N,
    isIntegralDistanceSet_intAxisFinset N, ?_⟩
  rw [card_intAxisFinset, diam_intAxisFinset (by omega : 1 ≤ N)]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  calc (N : ℝ) - 1 < (N : ℝ) ^ (2 : ℕ) := by nlinarith
    _ = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (N : ℝ) 2).symm
    _ ≤ (N : ℝ) ^ (c * Real.log (Real.log (N : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hexp_ge

/-- Necessity of distance integrality for diameter lower bounds on non-collinear sets: for every
`N ≥ 3` and every `ε > 0`, there exists a finite non-collinear planar rational-distance set `P` of
cardinality `N` satisfying `Metric.diam (P : Set _) ≤ ε`. -/
theorem exists_not_collinear_isRationalDistanceSet_diam_le
    {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = N ∧
      ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsRationalDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) ≤ ε := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk_pos : 0 < (k : ℝ) := lt_trans (div_pos two_pos hε) hk
  have hk_q_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
  let q : ℚ := 1 / (k : ℚ)
  have hq_pos : 0 < q := one_div_pos.mpr hk_q_pos
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq_pos
  have hq_real_ne : (q : ℝ) ≠ 0 := hq_real_pos.ne'
  have h2q_le : 2 * (q : ℝ) ≤ ε := by
    have hq_eq : (q : ℝ) = 1 / (k : ℝ) := by simp [q]
    rw [hq_eq, mul_one_div]
    have h2lt : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    exact (div_le_iff₀ hk_pos).mpr (by linarith)
  let P : Finset R2 := (unitCirclePosNatFinset N).image fun x : R2 ↦ (q : ℝ) • x
  have hP_card : P.card = N := by
    rw [Finset.card_image_of_injective _ (smul_right_injective R2 hq_real_ne),
      card_unitCirclePosNatFinset]
  have hP_nc : ¬ Collinear ℝ (P : Set R2) := by
    intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hpv⟩ := hcol
    have hcol_orig : Collinear ℝ (unitCirclePosNatFinset N : Set R2) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨(q : ℝ)⁻¹ • p₀, (q : ℝ)⁻¹ • v, fun x hx ↦ ?_⟩
      obtain ⟨r, hr⟩ := hpv ((q : ℝ) • x)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)))
      refine ⟨r, ?_⟩
      calc x = (q : ℝ)⁻¹ • ((q : ℝ) • x) := (inv_smul_smul₀ hq_real_ne x).symm
        _ = (q : ℝ)⁻¹ • (r • v +ᵥ p₀) := by rw [hr]
        _ = r • ((q : ℝ)⁻¹ • v) +ᵥ ((q : ℝ)⁻¹ • p₀) := by
            simp [vadd_eq_add, smul_add, smul_comm r (q : ℝ)⁻¹ v]
    have hle2 := card_le_two_of_subset_unitCirclePosNatFinset_of_collinear
      (Finset.Subset.refl _) hcol_orig
    rw [card_unitCirclePosNatFinset] at hle2
    omega
  have hP_rat : IsRationalDistanceSet (P : Set R2) := by
    rw [Finset.coe_image]
    exact (isRationalDistanceSet_image_rat_smul_iff hq_ne).mpr
      (isRationalDistanceSet_unitCirclePosNatFinset N)
  have hP_diam : Metric.diam (P : Set R2) ≤ ε := by
    refine Metric.diam_le_of_forall_dist_le hε.le fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
    obtain ⟨k₁, -, rfl⟩ := mem_unitCirclePosNatFinset.mp hx₁
    obtain ⟨k₂, -, rfl⟩ := mem_unitCirclePosNatFinset.mp hx₂
    have hd_unit : dist (unitCircleRatPoint k₁) (unitCircleRatPoint k₂) ≤ 2 := by
      calc dist (unitCircleRatPoint k₁) (unitCircleRatPoint k₂)
          = ‖unitCircleRatPoint k₁ - unitCircleRatPoint k₂‖ := dist_eq_norm _ _
        _ ≤ ‖unitCircleRatPoint k₁‖ + ‖unitCircleRatPoint k₂‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_unitCircleRatPoint, norm_unitCircleRatPoint]
        _ = 2 := by norm_num
    calc dist ((q : ℝ) • unitCircleRatPoint k₁) ((q : ℝ) • unitCircleRatPoint k₂)
        = (q : ℝ) * dist (unitCircleRatPoint k₁) (unitCircleRatPoint k₂) := by
          rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hq_real_pos,
            ← dist_eq_norm]
      _ ≤ (q : ℝ) * 2 := mul_le_mul_of_nonneg_left hd_unit hq_real_pos.le
      _ ≤ ε := by linarith
  exact ⟨P, hP_card, hP_nc, hP_rat, hP_diam⟩

end PaperLib.EuclideanGeometry
