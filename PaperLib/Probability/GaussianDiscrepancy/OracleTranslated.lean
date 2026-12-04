module

public import PaperLib.Probability.GaussianDiscrepancy.OracleProjection

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# General-$\varepsilon$ Uniform Polynomial-Query Cube and Translated Projections

Building on `PaperLib.Probability.GaussianDiscrepancy.OracleProjection`, this module establishes
uniform polynomial-query separation-oracle algorithms for arbitrary $0 < \varepsilon \le 1 / 9000$:

1. **General-$\varepsilon$ uniform polynomial-query cube projection
   (`ProbabilityTheory.oracleCubePointEps_spec`)**: for all $0 < \varepsilon \le 1 / 9000$ and
   $\gamma_n(K) \ge e^{-\delta(\varepsilon) n}$, shrinking $K$ by $(1 + \delta / 10000)^{-1}$ and
   truncating $\|x^*\|_2 \le 4\sqrt{n}$ preserves the $e^{-\delta(\varepsilon) n}$ slab union bound
   in uniform polynomial queries.
2. **Constructive translated full-space projection
   (`ProbabilityTheory.oracleTranslatedPointEps_spec`)**: for $c \in (-1, 1)^n$, pulling back the
   separation oracle along $F^{-1}$ and lifting via `translatedCubeLift` finds $y \in (c + K) \cap
   [-1, 1]^n$ fixing $\ge (\varepsilon / 2) n$ coordinates in uniform polynomial queries.

## Main declarations

- `ProbabilityTheory.oracleCubePointEps`, `ProbabilityTheory.oracleCubeQueryCountEps`,
  `ProbabilityTheory.oracleCubeQueryBudgetEps`, `ProbabilityTheory.oracleCubePointEps_spec`:
  general-$\varepsilon$ uniform polynomial-query cube projection.
- `ProbabilityTheory.diagScaleQuery`, `ProbabilityTheory.oracleTranslatedPointEps`,
  `ProbabilityTheory.oracleTranslatedQueryCountEps`,
  `ProbabilityTheory.oracleTranslatedPointEps_spec`: constructive translated full-space projection.
-/

public section

open Discrepancy MeasureTheory Metric Real Set Pointwise
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### Section 1: General-$\varepsilon$ Uniform Polynomial-Query Cube & Translated Projection -/

section GeneralEpsOracle

/-- General-$\varepsilon$ shrink factor $(1 + \delta(\varepsilon) / 10000)^{-1}$. -/
noncomputable def oracleShrinkEps (ε : ℝ) : ℝ :=
  10000 / (10000 + rothvossDelta ε)

/-- Definitional formula for `oracleShrinkEps`. -/
theorem oracleShrinkEps_def (ε : ℝ) :
    oracleShrinkEps ε = 10000 / (10000 + rothvossDelta ε) := by rfl

/-- General-$\varepsilon$ rounding accuracy for norm-capped separation-oracle cube projection. -/
noncomputable def oracleCubeAccuracyEps (ε : ℝ) (n : ℕ) : ℝ :=
  (rothvossDelta ε / (10000 + rothvossDelta ε)) *
    Real.exp (-rothvossDelta ε * (n : ℝ)) / ((n : ℝ) + 1)

/-- Definitional formula for `oracleCubeAccuracyEps`. -/
theorem oracleCubeAccuracyEps_def (ε : ℝ) (n : ℕ) :
    oracleCubeAccuracyEps ε n =
      (rothvossDelta ε / (10000 + rothvossDelta ε)) *
        Real.exp (-rothvossDelta ε * (n : ℝ)) / ((n : ℝ) + 1) := by rfl

/-- General-$\varepsilon$ shrunk inner-ball radius. -/
noncomputable def oracleCubeRadiusEps (ε : ℝ) (n : ℕ) : ℝ :=
  oracleShrinkEps ε * Real.exp (-rothvossDelta ε * (n : ℝ))

/-- Definitional formula for `oracleCubeRadiusEps`. -/
theorem oracleCubeRadiusEps_def (ε : ℝ) (n : ℕ) :
    oracleCubeRadiusEps ε n = oracleShrinkEps ε * Real.exp (-rothvossDelta ε * (n : ℝ)) := by rfl

/-- General-$\varepsilon$ uniform norm-capped oracle cube run. -/
noncomputable def oracleCubeRunEps {n : ℕ} (ε : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × ℕ :=
  if 4 * √(n : ℝ) < ‖xStar‖ then (0, 0)
  else
    let res := ellipsoidNearestCubeRun (fun q ↦ qfn ((oracleShrinkEps ε)⁻¹ • q))
      (oracleCubeAccuracyEps ε n) (oracleCubeCap n) (oracleCubeRadiusEps ε n) xStar
    (roundNearCube (oracleCubeAccuracyEps ε n) res.1, res.2)

/-- Definitional formula for `oracleCubeRunEps`. -/
theorem oracleCubeRunEps_def {n : ℕ} (ε : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleCubeRunEps ε qfn xStar =
      if 4 * √(n : ℝ) < ‖xStar‖ then (0, 0)
      else
        let res := ellipsoidNearestCubeRun (fun q ↦ qfn ((oracleShrinkEps ε)⁻¹ • q))
          (oracleCubeAccuracyEps ε n) (oracleCubeCap n) (oracleCubeRadiusEps ε n) xStar
        (roundNearCube (oracleCubeAccuracyEps ε n) res.1, res.2) := by rfl

/-- General-$\varepsilon$ uniform norm-capped oracle cube point. -/
noncomputable def oracleCubePointEps {n : ℕ} (ε : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (oracleCubeRunEps ε qfn xStar).1

/-- Definitional formula for `oracleCubePointEps`. -/
theorem oracleCubePointEps_def {n : ℕ} (ε : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleCubePointEps ε qfn xStar = (oracleCubeRunEps ε qfn xStar).1 := by rfl

/-- Exact query count of `oracleCubePointEps`. -/
noncomputable def oracleCubeQueryCountEps {n : ℕ} (ε : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (oracleCubeRunEps ε qfn xStar).2

/-- Definitional formula for `oracleCubeQueryCountEps`. -/
theorem oracleCubeQueryCountEps_def {n : ℕ} (ε : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleCubeQueryCountEps ε qfn xStar = (oracleCubeRunEps ε qfn xStar).2 := by rfl

/-- General-$\varepsilon$ uniform polynomial separation-oracle query budget. -/
noncomputable def oracleCubeQueryBudgetEps (ε : ℝ) (n : ℕ) : ℕ :=
  ellipsoidQueryBudget n (oracleCubeAccuracyEps ε n) (oracleCubeCap n) (oracleCubeRadiusEps ε n)

/-- Definitional formula for `oracleCubeQueryBudgetEps`. -/
theorem oracleCubeQueryBudgetEps_def (ε : ℝ) (n : ℕ) :
    oracleCubeQueryBudgetEps ε n =
      ellipsoidQueryBudget n (oracleCubeAccuracyEps ε n) (oracleCubeCap n)
        (oracleCubeRadiusEps ε n) := by rfl

private lemma norm_single_one_local {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun h ↦ False.elim (h (Finset.mem_univ i)))]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))]

private lemma stdGaussian_cubeFaceSlab_ge_exp {n : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin n))} (hK'_closed : IsClosed K')
    (hK'_conv : Convex ℝ K') (hK'_sym : ∀ x ∈ K', -x ∈ K') (I : Finset (Fin n)) :
    MeasurableSet (cubeFaceSlab K' I) ∧
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' * Real.exp (-(I.card : ℝ) / 2) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cubeFaceSlab K' I) := by
  have hslab_eq : cubeFaceSlab K' I =
      K' ∩ ⋂ i ∈ I, gaussianStrip (EuclideanSpace.single i 1) 1 := by
    ext z; simp [cubeFaceSlab_def, mem_gaussianStrip_iff, EuclideanSpace.inner_single_left]
  refine ⟨hslab_eq ▸ hK'_closed.measurableSet.inter
    (MeasurableSet.biInter I.countable_toSet fun _ _ ↦ measurableSet_gaussianStrip _ _), ?_⟩
  rw [hslab_eq]
  clear hslab_eq
  induction I using Finset.cons_induction with
  | empty => simp
  | cons i J hiJ ih =>
      have hconvJ : Convex ℝ (K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1) :=
        hK'_conv.inter (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_gaussianStrip _ _)
      have hsymJ : ∀ z ∈ K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1,
          -z ∈ K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1 := fun z hz ↦
        ⟨hK'_sym z hz.1, Set.mem_iInter₂.mpr fun j hj ↦
          neg_mem_gaussianStrip (Set.mem_iInter₂.mp hz.2 j hj)⟩
      have hinter_eq : (K' ∩ ⋂ j ∈ Finset.cons i J hiJ,
          gaussianStrip (EuclideanSpace.single j 1) 1) =
          (K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1) ∩
            gaussianStrip (EuclideanSpace.single i 1) 1 := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_cons, forall_eq_or_imp]
        tauto
      rw [hinter_eq, Finset.card_cons]; push_cast
      have hstep := stdGaussian_real_inter_gaussianStrip_ge hconvJ hsymJ (norm_single_one_local i) 1
      calc (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' * Real.exp (-((J.card : ℝ) + 1) / 2)
          = ((stdGaussian (EuclideanSpace ℝ (Fin n))).real K' * Real.exp (-(J.card : ℝ) / 2)) *
              Real.exp (-1 / 2 : ℝ) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real
              (K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1) *
              gaussianSymStripMass 1 :=
            mul_le_mul ih gaussianSymStripMass_one_ge_exp_neg_half
              (Real.exp_pos _).le measureReal_nonneg
        _ ≤ _ := hstep

private lemma stdGaussian_tightCubeCoords_ge_of_three_halves {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000)
    {K' : Set (EuclideanSpace ℝ (Fin n))}
    (hK'_closed : IsClosed K') (hK'_conv : Convex ℝ K') (hK'_sym : ∀ x ∈ K', -x ∈ K')
    (hK'_gauss : Real.exp (-(3 / 2 : ℝ) * rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K') :
    1 - Real.exp (-(n : ℝ) / 800) - Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x | ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K' x)).card : ℝ)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have huniv : {x : EuclideanSpace ℝ (Fin 0) |
        ε * ((0 : ℕ) : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K' x)).card : ℝ)} = univ := by
      ext x; simp
    rw [huniv]; simp
  · obtain ⟨hδ_pos, _, h3_lt, _⟩ := rothvossDelta_bounds_9000 hε0 hε
    let δ := rothvossDelta ε
    have h3ε_le_δ : 3 * ε ≤ δ := by
      have hlog2 : (2 : ℝ) ≤ Real.logb 2 (1 / ε) := by
        have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ 1 / ε := by
          rw [le_div_iff₀ hε0]; norm_num at *; linarith
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) :=
              (Real.logb_rpow (by norm_num) (by norm_num)).symm
          _ ≤ Real.logb 2 (1 / ε) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
      dsimp [δ]; rw [rothvossDelta_def]; nlinarith
    have h0K' : (0 : EuclideanSpace ℝ (Fin n)) ∈ K' := by
      have hne : K'.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK'_gauss
        linarith [Real.exp_pos (-(3 / 2 : ℝ) * δ * (n : ℝ))]
      obtain ⟨z₀, hz₀⟩ := hne
      simpa using hK'_conv hz₀ (hK'_sym z₀ hz₀) (a := 1 / 2) (b := 1 / 2)
        (by positivity) (by positivity) (by ring)
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let r3 : ℝ := 3 * √(2 * δ * (n : ℝ))
    have hnR : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
    have hr3_lt : r3 < (1 / 5 : ℝ) * √(n : ℝ) := by
      calc 3 * √(2 * δ * (n : ℝ))
          = (3 * √(2 * δ)) * √(n : ℝ) := by rw [Real.sqrt_mul (by positivity)]; ring
        _ < (1 / 5 : ℝ) * √(n : ℝ) := mul_lt_mul_of_pos_right h3_lt hnR
    let smallSets : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun I : Finset (Fin n) ↦ (I.card : ℝ) ≤ ε * (n : ℝ)
    let BadCube : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | infDist x (stdCube n) < (1 / 5 : ℝ) * √(n : ℝ)}
    let BadSlab : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋃ I ∈ smallSets, (cthickening r3 (cubeFaceSlab K' I))ᶜ
    have hBadSlab_le : μ.real BadSlab ≤ Real.exp (-δ * (n : ℝ)) := by
      have hterm : ∀ I ∈ smallSets,
          μ.real (cthickening r3 (cubeFaceSlab K' I))ᶜ ≤ Real.exp (-2 * δ * (n : ℝ)) :=
        fun I hI ↦ by
          have hI_card : (I.card : ℝ) ≤ ε * (n : ℝ) := (Finset.mem_filter.mp hI).2
          obtain ⟨hslab_meas, hslab_ge⟩ :=
            stdGaussian_cubeFaceSlab_ge_exp hK'_closed hK'_conv hK'_sym I
          have hKI_ge : Real.exp (-(2 * δ * (n : ℝ))) ≤ μ.real (cubeFaceSlab K' I) := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            calc Real.exp (-(2 * δ * (n : ℝ)))
                ≤ Real.exp (-(3 / 2 : ℝ) * δ * (n : ℝ) + -(I.card : ℝ) / 2) :=
                  Real.exp_le_exp.mpr (by nlinarith)
              _ = Real.exp (-(3 / 2 : ℝ) * δ * (n : ℝ)) * Real.exp (-(I.card : ℝ) / 2) :=
                  Real.exp_add _ _
              _ ≤ μ.real K' * Real.exp (-(I.card : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_right hK'_gauss (Real.exp_pos _).le
              _ ≤ μ.real (cubeFaceSlab K' I) := hslab_ge
          have h3 : 1 - Real.exp (-2 * δ * (n : ℝ)) ≤
              μ.real (cthickening r3 (cubeFaceSlab K' I)) := by
            have hraw := stdGaussian_cthickening_three_sqrt_ge hslab_meas
              (mul_nonneg zero_le_two hδ_pos.le) (Nat.cast_nonneg n) hKI_ge
            rwa [show -(2 * δ * (n : ℝ)) = -2 * δ * (n : ℝ) by ring] at hraw
          have hprob : μ.real (cthickening r3 (cubeFaceSlab K' I))ᶜ =
              1 - μ.real (cthickening r3 (cubeFaceSlab K' I)) := by
            rw [measureReal_def, prob_compl_eq_one_sub isClosed_cthickening.measurableSet,
              ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
              measureReal_def]
          rw [hprob]; linarith
      calc μ.real BadSlab
          ≤ ∑ I ∈ smallSets, μ.real (cthickening r3 (cubeFaceSlab K' I))ᶜ :=
            measureReal_biUnion_finset_le smallSets _
        _ ≤ ∑ _I ∈ smallSets, Real.exp (-2 * δ * (n : ℝ)) := Finset.sum_le_sum hterm
        _ = (smallSets.card : ℝ) * Real.exp (-2 * δ * (n : ℝ)) := by simp
        _ ≤ Real.exp (δ * (n : ℝ)) * Real.exp (-2 * δ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (card_filter_card_le_le_exp_rothvossDelta hε0 (hε.trans (by norm_num)))
              (by positivity)
        _ = Real.exp (-δ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hBad_meas : MeasurableSet (BadCube ∪ BadSlab) :=
      (isOpen_lt (continuous_infDist_pt (stdCube n)) continuous_const).measurableSet.union
        (MeasurableSet.biUnion smallSets.countable_toSet fun _ _ ↦
          isClosed_cthickening.measurableSet.compl)
    have hgood_sub : (BadCube ∪ BadSlab)ᶜ ⊆
        {x | ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K' x)).card : ℝ)} := by
      intro x hx
      simp only [mem_compl_iff, mem_union, not_or] at hx
      obtain ⟨hnot_cube, hnot_slab⟩ := hx
      have hdist_ge : (1 / 5 : ℝ) * √(n : ℝ) ≤ infDist x (stdCube n) := le_of_not_gt hnot_cube
      by_contra hlt
      let I := tightCubeCoords (nearestCubePoint K' x)
      have hI_mem : I ∈ smallSets :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ I, (not_le.mp hlt).le⟩
      have hx_cth : x ∈ cthickening r3 (cubeFaceSlab K' I) := by
        by_contra hnot; exact hnot_slab (Set.mem_iUnion₂.mpr ⟨I, hI_mem, hnot⟩)
      have hinf_slab : infDist x (cubeFaceSlab K' I) ≤ r3 :=
        ENNReal.toReal_le_of_le_ofReal (by dsimp [r3]; positivity) (mem_cthickening_iff.mp hx_cth)
      have hproj := infDist_stdCube_le_infDist_cubeFaceSlab ⟨0, h0K', zero_mem_stdCube n⟩
        hK'_closed hK'_conv x
      linarith [hproj.1, hproj.2]
    have hcompl_eq : μ.real (BadCube ∪ BadSlab)ᶜ = 1 - μ.real (BadCube ∪ BadSlab) := by
      rw [measureReal_def, prob_compl_eq_one_sub hBad_meas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        measureReal_def]
    linarith [stdGaussian_infDist_stdCube_lt_le n, hBadSlab_le,
      measureReal_union_le BadCube BadSlab (μ := μ), hcompl_eq,
      measureReal_mono (μ := μ) hgood_sub]

private lemma oracleCubePointEps_det_and_tight {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    (orc : SeparationOracle K) (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleCubePointEps ε orc.query xStar ∈ K ∩ stdCube n ∧
      oracleCubeQueryCountEps ε orc.query xStar ≤ oracleCubeQueryBudgetEps ε n ∧
      (‖xStar‖ ≤ 4 * √(n : ℝ) →
        tightCubeCoords (nearestCubePoint (oracleShrinkEps ε • K) xStar) ⊆
          tightCubeCoords (oracleCubePointEps ε orc.query xStar)) := by
  have hδ_pos := (rothvossDelta_bounds_9000 hε0 hε).1
  let δ := rothvossDelta ε
  let r : ℝ := Real.exp (-δ * (n : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hball_K : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K :=
    closedBall_subset_of_stdGaussian_real_ge hK_closed hK_conv hK_sym hr_pos hK_gauss
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := hball_K (mem_closedBall_self hr_pos.le)
  by_cases hgt : 4 * √(n : ℝ) < ‖xStar‖
  · refine ⟨?_, ?_, fun hle ↦ (not_lt_of_ge hle hgt).elim⟩
    · simp only [oracleCubePointEps_def, oracleCubeRunEps_def, hgt, ↓reduceIte]
      exact ⟨h0K, zero_mem_stdCube n⟩
    · simp only [oracleCubeQueryCountEps_def, oracleCubeRunEps_def, hgt, ↓reduceIte]
      exact Nat.zero_le _
  · have hle_norm := le_of_not_gt hgt
    let θ := oracleShrinkEps ε
    have hθ_pos : 0 < θ := by dsimp [θ]; rw [oracleShrinkEps_def]; positivity
    let K' : Set (EuclideanSpace ℝ (Fin n)) := θ • K
    have hK'_pre : K' = (fun x : EuclideanSpace ℝ (Fin n) ↦ θ⁻¹ • x) ⁻¹' K := by
      ext x
      refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨θ⁻¹ • x, hx, smul_inv_smul₀ hθ_pos.ne' x⟩⟩
      change θ⁻¹ • x ∈ K; rwa [← hzx, inv_smul_smul₀ hθ_pos.ne']
    have hK'_closed : IsClosed K' := hK'_pre ▸ hK_closed.preimage (continuous_const_smul θ⁻¹)
    have hK'_conv : Convex ℝ K' := hK_conv.smul θ
    have hK'_sym : ∀ y ∈ K', -y ∈ K' := fun y ⟨z, hz, hzy⟩ ↦
      ⟨-z, hK_sym z hz, by rw [← hzy]; exact smul_neg θ z⟩
    let r' := oracleCubeRadiusEps ε n
    have hr_le1 : r ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ_pos.le) (Nat.cast_nonneg n))
    have hθ_lt1 : θ < 1 := by
      dsimp [θ]; rw [oracleShrinkEps_def, div_lt_one (by positivity)]; linarith
    have hr'_pos : 0 < r' := mul_pos hθ_pos hr_pos
    have hr'_le1 : r' ≤ 1 := by dsimp [r']; rw [oracleCubeRadiusEps_def]; nlinarith
    have hball_K' : closedBall (0 : EuclideanSpace ℝ (Fin n)) r' ⊆ K' := fun y hy ↦ by
      rw [hK'_pre]; refine hball_K ?_
      rw [mem_closedBall_zero_iff] at hy ⊢
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hθ_pos, inv_mul_le_iff₀ hθ_pos]
      exact hy
    let η := oracleCubeAccuracyEps ε n
    have hη_pos : 0 < η := by dsimp [η]; rw [oracleCubeAccuracyEps_def]; positivity
    have hη_lt1 : η < 1 := by
      have hf_lt1 : δ / (10000 + δ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      dsimp [η]; rw [oracleCubeAccuracyEps_def, div_lt_one (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    let orc' : SeparationOracle K' := orc.smul hθ_pos
    have h1_cap : (1 : ℝ) ≤ oracleCubeCap n := by rw [oracleCubeCap_def]; exact le_max_left _ _
    have hx_cap : ‖xStar‖ ≤ oracleCubeCap n := by
      rw [oracleCubeCap_def]; exact hle_norm.trans (le_max_right _ _)
    obtain ⟨_, hdist, hq_le⟩ := ellipsoidNearestCube_spec hK'_closed hK'_conv hK'_sym
      hr'_pos hr'_le1 hball_K' orc' hη_pos hη_lt1 h1_cap hx_cap
    have hq_fn : orc'.query = (fun q ↦ orc.query (θ⁻¹ • q)) := funext (orc.smul_query hθ_pos)
    have hpt_eq : oracleCubePointEps ε orc.query xStar =
        roundNearCube η (ellipsoidNearestCube orc'.query η (oracleCubeCap n) r' xStar) := by
      simp only [oracleCubePointEps_def, oracleCubeRunEps_def, hgt, ↓reduceIte]
      rw [hq_fn, ellipsoidNearestCube_def]
    have hcnt_eq : oracleCubeQueryCountEps ε orc.query xStar =
        ellipsoidQueryCount orc'.query η (oracleCubeCap n) r' xStar := by
      simp only [oracleCubeQueryCountEps_def, oracleCubeRunEps_def, hgt, ↓reduceIte]
      rw [hq_fn, ellipsoidQueryCount_def]
    have hscale_eq : ((n : ℝ) + 1) * (η / r) = δ / (10000 + δ) := by
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hd_ne : 10000 + δ ≠ 0 := by positivity
      dsimp [η, r, δ]; rw [oracleCubeAccuracyEps_def]
      have hd_ne' : 10000 + rothvossDelta ε ≠ 0 := hd_ne
      field_simp [hn1_ne, hr_pos.ne', hd_ne']
    have h1m : 1 - ((n : ℝ) + 1) * (η / r) = θ := by
      rw [hscale_eq]; dsimp [θ]; rw [oracleShrinkEps_def]
      have hd_ne : 10000 + δ ≠ 0 := by positivity
      field_simp [hd_ne]; ring
    have hyS_K' : nearestCubePoint K' xStar ∈ K' ∩ stdCube n :=
      (nearestCubePoint_spec (K := K') ⟨0, ⟨0, h0K, smul_zero θ⟩, zero_mem_stdCube n⟩
        hK'_closed hK'_conv xStar).1
    have hyS_mem : nearestCubePoint K' xStar ∈
        ((1 - ((n : ℝ) + 1) * (η / r)) • K) ∩ stdCube n := by rwa [h1m]
    refine ⟨?_, ?_, fun _ ↦ ?_⟩
    · rw [hpt_eq]
      exact roundNearCube_mem_of_shrunk hK_conv hr_pos hball_K hη_pos.le
        (by rw [hscale_eq, div_lt_one (by positivity)]; linarith) hyS_mem hdist
    · rw [hcnt_eq, oracleCubeQueryBudgetEps_def]; exact hq_le
    · rw [hpt_eq]; exact tightCubeCoords_subset_roundNearCube hη_lt1 hdist

/-- **General-$\varepsilon$ Uniform Polynomial-Query Constructive Cube Projection**:
for $0 < \varepsilon \le 1 / 9000$, closed convex origin-symmetric $K \subseteq \mathbb{R}^n$ with
$\gamma_n(K) \ge e^{-\delta(\varepsilon) n}$, and separation oracle `orc`, `oracleCubePointEps ε
orc.query` always outputs a point in $K \cap [-1, 1]^n$ within uniform polynomial query budget
`oracleCubeQueryBudgetEps ε n` (independent of $x^*$), and with probability
$\ge 1 - e^{-n / 800} - e^{-\delta(\varepsilon) n} - e^{-n / 2}$ fixes $\ge \varepsilon n$
coordinates in $\{-1, 1\}$. -/
theorem oracleCubePointEps_spec {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    (orc : SeparationOracle K) :
    (∀ xStar : EuclideanSpace ℝ (Fin n),
      oracleCubePointEps ε orc.query xStar ∈ K ∩ stdCube n ∧
        oracleCubeQueryCountEps ε orc.query xStar ≤ oracleCubeQueryBudgetEps ε n) ∧
      1 - Real.exp (-(n : ℝ) / 800) - Real.exp (-rothvossDelta ε * (n : ℝ)) -
          Real.exp (-(n : ℝ) / 2) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {xStar | oracleCubePointEps ε orc.query xStar ∈ K ∩ stdCube n ∧
            ε * (n : ℝ) ≤
              ((tightCubeCoords (oracleCubePointEps ε orc.query xStar)).card : ℝ)} := by
  have hδ_pos := (rothvossDelta_bounds_9000 hε0 hε).1
  let δ := rothvossDelta ε
  let θ := oracleShrinkEps ε
  have hθ_pos : 0 < θ := by dsimp [θ]; rw [oracleShrinkEps_def]; positivity
  let K' : Set (EuclideanSpace ℝ (Fin n)) := θ • K
  have hK'_pre_diag : diagScale (fun _ : Fin n ↦ θ⁻¹) ⁻¹' K = K' := by
    ext x
    have hx_smul : diagScale (fun _ : Fin n ↦ θ⁻¹) x = θ⁻¹ • x := by ext i; simp [diagScale_apply]
    refine ⟨fun hx ↦ ⟨θ⁻¹ • x, by change diagScale _ x ∈ K at hx; rwa [hx_smul] at hx,
      smul_inv_smul₀ hθ_pos.ne' x⟩, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
    change diagScale (fun _ : Fin n ↦ θ⁻¹) x ∈ K
    rw [hx_smul, ← hzx, inv_smul_smul₀ hθ_pos.ne']; exact hz
  have hK'_closed : IsClosed K' := hK'_pre_diag ▸ hK_closed.preimage (diagScale _).continuous
  have hK'_conv : Convex ℝ K' := hK_conv.smul θ
  have hK'_sym : ∀ y ∈ K', -y ∈ K' := fun y ⟨z, hz, hzy⟩ ↦
    ⟨-z, hK_sym z hz, by rw [← hzy]; exact smul_neg θ z⟩
  have hdet := oracleCubePointEps_det_and_tight hε0 hε hK_closed hK_conv hK_sym hK_gauss orc
  refine ⟨fun xStar ↦ ⟨(hdet xStar).1, (hdet xStar).2.1⟩, ?_⟩
  have hK'_32 : Real.exp (-(3 / 2 : ℝ) * δ * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' := by
    have hdiag := stdGaussian_diagScale_preimage_ge hK_closed.measurableSet hK_conv hK_sym
      (fun _ : Fin n ↦ θ⁻¹)
    rw [hK'_pre_diag] at hdiag
    have hθ_inv : θ⁻¹ = 1 + δ / 10000 := by
      dsimp [θ]; rw [oracleShrinkEps_def, inv_div]; field_simp; ring
    have hmax : max 1 |θ⁻¹| = 1 + δ / 10000 := by
      rw [hθ_inv, abs_of_pos (by positivity), max_eq_right (by linarith)]
    have hprod_le : (∏ _i : Fin n, max 1 |θ⁻¹|) ≤ Real.exp ((δ / 10000) * (n : ℝ)) := by
      calc (∏ _i : Fin n, max 1 |θ⁻¹|)
          = (1 + δ / 10000) ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hmax]
        _ ≤ Real.exp (δ / 10000) ^ n :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (δ / 10000)]) n
        _ = Real.exp ((δ / 10000) * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hprod_ge : Real.exp (-(δ / 10000) * (n : ℝ)) ≤ (∏ _i : Fin n, max 1 |θ⁻¹|)⁻¹ := by
      rw [show -(δ / 10000) * (n : ℝ) = -((δ / 10000) * (n : ℝ)) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) hprod_le
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc Real.exp (-(3 / 2 : ℝ) * δ * (n : ℝ))
        ≤ Real.exp (-(δ / 10000) * (n : ℝ) + -δ * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-(δ / 10000) * (n : ℝ)) * Real.exp (-δ * (n : ℝ)) := Real.exp_add _ _
      _ ≤ (∏ _i : Fin n, max 1 |θ⁻¹|)⁻¹ * (stdGaussian (EuclideanSpace ℝ (Fin n))).real K :=
          mul_le_mul hprod_ge hK_gauss (Real.exp_pos _).le (by positivity)
      _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' := hdiag
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let GoodProj : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K' x)).card : ℝ)}
  let BadNorm : Set (EuclideanSpace ℝ (Fin n)) := {x | 4 * √(n : ℝ) < ‖x‖}
  have hGP := stdGaussian_tightCubeCoords_ge_of_three_halves hε0 hε hK'_closed hK'_conv
    hK'_sym hK'_32
  have hdiff_ge : μ.real GoodProj - μ.real BadNorm ≤ μ.real (GoodProj \ BadNorm) := by
    have hunion : GoodProj ⊆ (GoodProj \ BadNorm) ∪ BadNorm := fun x hx ↦ by
      by_cases hb : x ∈ BadNorm
      · exact Or.inr hb
      · exact Or.inl ⟨hx, hb⟩
    linarith [measureReal_mono (μ := μ) hunion,
      measureReal_union_le (GoodProj \ BadNorm) BadNorm (μ := μ)]
  have hsub : GoodProj \ BadNorm ⊆
      {xStar | oracleCubePointEps ε orc.query xStar ∈ K ∩ stdCube n ∧
        ε * (n : ℝ) ≤
          ((tightCubeCoords (oracleCubePointEps ε orc.query xStar)).card : ℝ)} :=
    fun xStar ⟨hgp, hnb⟩ ↦ by
      have hcard_le : ((tightCubeCoords (nearestCubePoint K' xStar)).card : ℝ) ≤
          ((tightCubeCoords (oracleCubePointEps ε orc.query xStar)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card ((hdet xStar).2.2 (le_of_not_gt hnb))
      exact ⟨(hdet xStar).1, hgp.trans hcard_le⟩
  linarith [hGP, stdGaussian_norm_gt_four_sqrt_le n, hdiff_ge, measureReal_mono (μ := μ) hsub]

/-- Oracle-only diagonal-scaling query adapter for `diagScale w ⁻¹' K`. -/
noncomputable def diagScaleQuery {n : ℕ} (w : Fin n → ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)) :=
  fun q ↦ (qfn (diagScale w q)).map (diagScale w)

/-- Definitional formula for `diagScaleQuery`. -/
theorem diagScaleQuery_def {n : ℕ} (w : Fin n → ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n))) :
    diagScaleQuery w qfn = fun q ↦ (qfn (diagScale w q)).map (diagScale w) := by rfl

/-- Oracle-only translated full-space cube projection map for $c \in (-1, 1)^n$. -/
noncomputable def oracleTranslatedPointEps {n : ℕ} (ε : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  translatedCubeLift c (oracleCubePointEps ε (diagScaleQuery (translatedShrinkVec c) qfn) xStar)

/-- Definitional formula for `oracleTranslatedPointEps`. -/
theorem oracleTranslatedPointEps_def {n : ℕ} (ε : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleTranslatedPointEps ε c qfn xStar =
      translatedCubeLift c
        (oracleCubePointEps ε (diagScaleQuery (translatedShrinkVec c) qfn) xStar) := by rfl

/-- Exact query count of `oracleTranslatedPointEps`. -/
noncomputable def oracleTranslatedQueryCountEps {n : ℕ} (ε : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) : ℕ :=
  oracleCubeQueryCountEps ε (diagScaleQuery (translatedShrinkVec c) qfn) xStar

/-- Definitional formula for `oracleTranslatedQueryCountEps`. -/
theorem oracleTranslatedQueryCountEps_def {n : ℕ} (ε : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleTranslatedQueryCountEps ε c qfn xStar =
      oracleCubeQueryCountEps ε (diagScaleQuery (translatedShrinkVec c) qfn) xStar := by rfl

/-- **Constructive Translated Full-Space Projection Theorem**:
for $0 < \varepsilon \le 1 / 9000$, closed convex origin-symmetric $K \subseteq \mathbb{R}^n$ with
$\gamma_n(K) \ge e^{-\delta(\varepsilon) n}$, $c \in (-1, 1)^n$, and separation oracle `orc`,
`oracleTranslatedPointEps ε c orc.query` always outputs $y \in (c + K) \cap [-1, 1]^n$ within
uniform polynomial query budget `oracleCubeQueryBudgetEps ε n` (independent of $c$ and $x^*$), and
with probability $\ge 1 - e^{-n / 800} - e^{-\delta(\varepsilon) n} - e^{-n / 2}$ fixes at least
$(\varepsilon / 2) n$ coordinates in $\{-1, 1\}$. -/
theorem oracleTranslatedPointEps_spec {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ i : Fin n, |c.ofLp i| < 1)
    (orc : SeparationOracle K) :
    (∀ xStar : EuclideanSpace ℝ (Fin n),
      oracleTranslatedPointEps ε c orc.query xStar ∈ (c +ᵥ K) ∩ stdCube n ∧
        oracleTranslatedQueryCountEps ε c orc.query xStar ≤ oracleCubeQueryBudgetEps ε n) ∧
      1 - Real.exp (-(n : ℝ) / 800) - Real.exp (-rothvossDelta ε * (n : ℝ)) -
          Real.exp (-(n : ℝ) / 2) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {xStar | oracleTranslatedPointEps ε c orc.query xStar ∈ (c +ᵥ K) ∩ stdCube n ∧
            (ε / 2) * (n : ℝ) ≤
              ((tightCubeCoords (oracleTranslatedPointEps ε c orc.query xStar)).card : ℝ)} := by
  let winv := translatedShrinkVec c
  have hwinv_ne : ∀ i : Fin n, winv i ≠ 0 := fun i ↦ by
    dsimp [winv]; rw [translatedShrinkVec_def]
    exact mul_ne_zero (by split_ifs <;> norm_num) (sub_pos.mpr (hc i)).ne'
  let K' := diagScale winv ⁻¹' K
  have hK'_closed : IsClosed K' := hK_closed.preimage (diagScale winv).continuous
  have hK'_conv : Convex ℝ K' := hK_conv.linear_preimage (diagScale winv).toLinearMap
  have hK'_sym : ∀ x ∈ K', -x ∈ K' := fun x hx ↦ by
    change diagScale winv (-x) ∈ K; rw [map_neg]; exact hK_sym _ hx
  have hK'_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' := by
    have hdiag := stdGaussian_diagScale_preimage_ge hK_closed.measurableSet hK_conv hK_sym winv
    have hmax1 : ∀ i : Fin n, max 1 |winv i| = 1 := fun i ↦ by
      dsimp [winv]; rw [translatedShrinkVec_def, abs_mul]
      have hs1 : |if 0 ≤ c.ofLp i then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [hs1, one_mul, abs_of_pos (sub_pos.mpr (hc i))]
      exact max_eq_left (by linarith [abs_nonneg (c.ofLp i)])
    simp only [hmax1, Finset.prod_const_one, inv_one, one_mul] at hdiag
    exact hK_gauss.trans hdiag
  let orc' : SeparationOracle K' := orc.diagScale hwinv_ne
  obtain ⟨hall, hprob⟩ := oracleCubePointEps_spec hε0 hε hK'_closed hK'_conv hK'_sym hK'_gauss orc'
  have hq_eq : orc'.query = diagScaleQuery winv orc.query :=
    funext (orc.diagScale_query hwinv_ne)
  rw [hq_eq] at hall hprob
  refine ⟨fun xStar ↦ ?_, hprob.trans (measureReal_mono fun xStar hxS ↦ ?_)⟩
  · rw [oracleTranslatedPointEps_def, oracleTranslatedQueryCountEps_def]
    exact ⟨(translatedCubeLift_spec hK_sym hc (hall xStar).1).1, (hall xStar).2⟩
  · change oracleTranslatedPointEps ε c orc.query xStar ∈ _ ∧ _
    rw [oracleTranslatedPointEps_def]
    have hlift := translatedCubeLift_spec hK_sym hc hxS.1
    exact ⟨hlift.1, by linarith [hlift.2.2, hxS.2]⟩

end GeneralEpsOracle

end ProbabilityTheory

end
