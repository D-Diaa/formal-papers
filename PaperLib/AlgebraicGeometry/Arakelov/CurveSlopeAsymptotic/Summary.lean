module

public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.BostEvaluationSlope
public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.GilletSouleDifference
public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.HarderNarasimhanPolygon
public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.RankOneTheta
public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.SuccessiveMinimaSlope
public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.TensorPowerAsymptotic
public import PaperLib.AlgebraicGeometry.Arakelov.HermitianEuclideanLattice.Summary

/-!
# Curve-Slope Asymptotics, Arithmetic Riemann–Roch, and Concave Polygons

Following H. Gillet and C. Soulé (*Israel J. Math.* **74** (1991), 347–357) and J.-B. Bost (*Duke
Math. J.* **82** (1996), 21–70), this headline module unifies five arithmetic positivity pillars:

1. **Rational $\overline{\mathrm{Spec}(\mathbb{Z})}$ ↔ Rank-One Theta & Lattice Dictionary**:
   for `ratMetricDivisor d := ofInfinite (fun _ ↦ d)` on $\mathbb{Q}$, we identify `thetaCount`,
   `h0`, `h1`, `arakelovEulerChi`, `Nat.card globalSections`, `gilletSouleH0`, `gilletSouleH1`, and
   `gilletSouleChi` with `RealLatticeTheta`, sharpening `gilletSouleErrorBound ℚ` to
   $|D.\mathrm{gilletSouleChi} - D.\mathrm{degree}| < \log 3$ across all
   $D \in \mathrm{Div}_{\mathrm{Ar}}(\mathbb{Q})$ with exact supremum $\log 3$.
2. **Tensor-Power Arithmetic Riemann–Roch, Bigness, and Oscillation Sharpness**:
   over any number field $K$, we prove uniform $O(1)$ comparisons between `gilletSouleChi` and
   `arakelovEulerChi`, joint Hilbert–Samuel limits for $H^0$, $H^1$, and $\widehat{\chi}$, Kodaira
   characterizations of `IsArakelovBig`, and rational witnesses ($0$ and $D_{\mathbb{Q}}(\log 2)$)
   showing neither remainder tends to $0$ as $m \to \infty$.
3. **Bost–Harder–Narasimhan Slope Spread, Twist Equivariance, and Morphism Control**:
   for `slopeSpread deg W := maximalArakelovSlope deg W - minimalArakelovSlope deg W`, we prove
   rank-shift equivariance of `minimalArakelovSlope` and `minimalArakelovSlopeKernel`, global twist
   invariance of `slopeSpread`, `hnPolygon` chord bounds, Bost's weighted evaluation bounds,
   morphism vanishing, pullback-filtration collapse, and $\mathbb{Q}^2$ evaluations.
4. **Successive-Minima Concave Polygon and Asymptotic Rank-Slope Bridge**:
   for `minimaPolygon L B k := ∑_{i < k} arakelovLogMin L B i`, we establish step recurrences,
   dilation laws, discrete concavity, average-slope chord bounds, Minkowski's endpoint sandwich,
   Legendre–Fenchel attainment $\sum_i \max(0, t + \nu_i) = \max_{k \le r}(k t + P_{L, B}(k))$,
   tensor-power dilation limits, and $\mathbb{Z}^2$ sharpness witnesses.
5. **Split Hermitian Vector Sheaf Arithmetic Volume and Euclidean Polygon Synthesis**:
   connecting `HermitianEuclideanLattice` with `CurveSlopeAsymptotic`, we decompose
   `splitSectionH0 E` as `∑_i (E.lineSummands i).gilletSouleH0`, prove the Chen–Moriwaki split
   tensor-power volume limit `m⁻¹ * splitSectionH0 (m • E) → ∑_i (E.lineSummands i).arakelovVol`
   (collapsing to `E.arakelovDegree` under `E.IsSplitSemistable` and `0 ≤ E.arakelovSlope`, while
   strictly exceeding `0 = E.arakelovDegree` on `unstableBalancedRatBundle`), and unify Minkowski's
   `minimaPolygon` endpoint sandwich with `eucArakelovDegree` and `euclideanThetaH0`.

## Main declarations

- `CurveSlopeAsymptotic.ratMetricDivisor`, `CurveSlopeAsymptotic.ratMetricDivisor_degree`,
  `CurveSlopeAsymptotic.ratMetricDivisor_arakelovEulerChi`,
  `CurveSlopeAsymptotic.ratMetricDivisor_natCard_globalSections`,
  `CurveSlopeAsymptotic.ratMetricDivisor_gilletSouleChi`,
  `CurveSlopeAsymptotic.sSup_abs_ratMetricDivisor_gilletSouleChi_sub_degree`.
- `CurveSlopeAsymptotic.abs_gilletSouleChi_nsmul_sub_linear_le`,
  `CurveSlopeAsymptotic.abs_gilletSouleChi_nsmul_sub_arakelovEulerChi_le`,
  `CurveSlopeAsymptotic.tendsto_gilletSouleH0_and_h0_nsmul_div`,
  `CurveSlopeAsymptotic.tendsto_gilletSouleH1_and_h1_nsmul_div`,
  `CurveSlopeAsymptotic.isArakelovBig_iff_eventually_gilletSouleH0_linear_growth`,
  `CurveSlopeAsymptotic.not_tendsto_gilletSouleChi_nsmul_log_two_rem_zero`.
- `CurveSlopeAsymptotic.slopeSpread`, `CurveSlopeAsymptotic.slopeSpread_rankShiftDegree`,
  `CurveSlopeAsymptotic.minimalArakelovSlope_rankShiftDegree`,
  `CurveSlopeAsymptotic.hnPolygon_chord_sandwich`,
  `CurveSlopeAsymptotic.bostWeightedSum_le_minimal_add_slopeSpread`,
  `CurveSlopeAsymptotic.bostSubspacePullback_eq_left_of_maximal_lt_minimal`.
- `CurveSlopeAsymptotic.minimaPolygon`, `CurveSlopeAsymptotic.minimaPolygon_concave_of_add_two_le`,
  `CurveSlopeAsymptotic.minimaPolygon_finrank_minkowski_bounds`,
  `CurveSlopeAsymptotic.exists_le_finrank_pos_part_sum_eq_minimaPolygon`,
  `CurveSlopeAsymptotic.tendsto_log_ncard_exp_nsmul_div_atTop`.
- `CurveSlopeAsymptotic.splitSectionH0_eq_sum_gilletSouleH0`,
  `CurveSlopeAsymptotic.tendsto_splitSectionH0_nsmul_div_sum_arakelovVol`,
  `CurveSlopeAsymptotic.tendsto_splitSectionH0_nsmul_div_of_isSplitSemistable`,
  `CurveSlopeAsymptotic.tendsto_splitSectionH0_unstableBalancedRatBundle_nsmul_div`,
  `CurveSlopeAsymptotic.minimaPolygon_finrank_eucArakelovDegree_and_thetaH0_bounds`.

`\label{subsec:curve-slope-asymptotic}`, H. Gillet and C. Soulé (*Israel J. Math.* **74** (1991),
347–357), and J.-B. Bost (*Duke Math. J.* **82** (1996), 21–70):

- `\label{def:csa-rat-metric-divisor-and-dictionary}`: `ratMetricDivisor`, `slopeSpread`,
  `minimaPolygon`.
- `\label{thm:csa-rat-theta-and-log-three-dictionary}`: `ratMetricDivisor_zero`,
  `ratMetricDivisor_add`, `ratMetricDivisor_neg`, `ratMetricDivisor_nsmul`,
  `ratMetricDivisor_zsmul`, `ratMetricDivisor_degree`, `ratMetricDivisor_arakelovVol`,
  `ratMetricDivisor_isArakelovBig_iff`, `ratMetricDivisor_thetaCount`, `ratMetricDivisor_h0`,
  `ratMetricDivisor_h1`, `ratMetricDivisor_arakelovEulerChi`,
  `ratMetricDivisor_natCard_globalSections`, `ratMetricDivisor_gilletSouleH0`,
  `ratMetricDivisor_gilletSouleH1`, `ratMetricDivisor_gilletSouleChi`,
  `abs_ratMetricDivisor_gilletSouleChi_sub_degree_lt`,
  `abs_ratMetricDivisor_gilletSouleChi_sub_degree_le`, `log_three_lt_gilletSouleErrorBound_rat`,
  `sSup_abs_ratMetricDivisor_gilletSouleChi_sub_degree`, `gilletSouleChi_eq_discreteEulerChi_rat`,
  `abs_gilletSouleChi_sub_degree_le_log_three_rat`, `sSup_abs_gilletSouleChi_sub_degree_rat`,
  `ratMetricDivisor_zero_invariants`, `ratMetricDivisor_quarter_ne_degree`,
  `ratMetricDivisor_one_isArakelovBig`.
- `\label{thm:csa-tensor-power-riemann-roch-and-bigness}`:
  `abs_gilletSouleChi_nsmul_sub_linear_le`, `abs_classGroup_gilletSouleChi_nsmul_sub_linear_le`,
  `abs_gilletSouleChi_sub_arakelovEulerChi_le`, `abs_gilletSouleChi_nsmul_sub_arakelovEulerChi_le`,
  `abs_gilletSouleH0_nsmul_sub_h0_le`, `tendsto_gilletSouleChi_and_arakelovEulerChi_nsmul_div`,
  `tendsto_gilletSouleH0_nsmul_div_arakelovVol`, `tendsto_gilletSouleH0_and_h0_nsmul_div`,
  `tendsto_gilletSouleH1_nsmul_div_arakelovVol`, `tendsto_gilletSouleH1_and_h1_nsmul_div`,
  `isArakelovBig_iff_eventually_gilletSouleH0_linear_growth`,
  `isArakelovBig_iff_forall_exists_pos_gilletSouleH0_nsmul_sub`.
- `\label{prop:csa-tensor-power-error-sharpness}`: `gilletSouleH0_nsmul_zero_rat_sub_vol`,
  `not_tendsto_gilletSouleH0_nsmul_zero_rat_rem_zero`, `gilletSouleChi_nsmul_log_two_sub_linear`,
  `log_two_lt_gilletSouleChi_nsmul_log_two_rem`, `tendsto_gilletSouleChi_nsmul_log_two_rem`,
  `not_tendsto_gilletSouleChi_nsmul_log_two_rem_zero`.
- `\label{thm:csa-bost-hn-slope-spread-and-vanishing}`: `slopeSpread_bot`,
  `slopeSpread_eq_arakelovSlopeGap`, `arakelovSlopeGap_le_slopeSpread`, `slopeSpread_nonneg`,
  `slopeSpread_eq_zero_iff_isSlopeSemistable`, `slopeSpread_pos_iff_not_isSlopeSemistable`,
  `minimalArakelovSlope_rankShiftDegree`, `minimalArakelovSlope_normalize_rankShiftDegree`,
  `minimalArakelovSlopeKernel_rankShiftDegree`, `slopeSpread_rankShiftDegree`,
  `mul_arakelovSlope_le_hnPolygon`, `mul_minimalArakelovSlope_le_hnPolygon`,
  `hnPolygon_le_mul_maximalArakelovSlope_nat`, `hnPolygon_chord_sandwich`,
  `mul_maximal_sub_hnPolygon_le_mul_slopeSpread`, `bostFiltrationBound_eq_minimal_add_slopeSpread`,
  `bostWeightedSum_le_minimal_add_slopeSpread`,
  `bostSubspacePullback_weighted_le_minimal_add_slopeSpread`,
  `morphism_eq_bot_of_maximal_lt_minimal`, `morphism_le_ker_of_maximal_lt_maximal_sub_slopeSpread`,
  `bostSubspacePullback_eq_left_of_maximal_lt_minimal`,
  `bostPullback_eq_top_of_maximal_lt_minimal`, `slopeSpread_adelicTwistDegree_refl_rat_fin_two`,
  `slopeSpread_rankShift_adelicTwistDegree_rat_fin_two`,
  `slopeSpread_subspaceBoostDegree_rat_fin_two`.
- `\label{thm:csa-minima-polygon-and-asymptotics}`: `minimaPolygon_zero`,
  `minimaPolygon_succ_of_lt`, `minimaPolygon_one`, `minimaPolygon_eq_of_ge`,
  `minimaPolygon_finrank_eq_sum`, `minimaPolygon_smul_body`, `minimaPolygon_concave_of_add_two_le`,
  `minimaPolygon_concave_of_last_nonneg`, `mul_last_le_minimaPolygon`,
  `minimaPolygon_le_mul_first`, `mul_arakelovLogMinAvg_le_minimaPolygon`,
  `minimaPolygon_finrank_minkowski_bounds`, `mul_add_minimaPolygon_le_pos_part_sum`,
  `exists_le_finrank_pos_part_sum_eq_minimaPolygon`, `minimaPolygon_le_log_ncard_exp_smul_add`,
  `tendsto_log_ncard_exp_nsmul_div_atTop`, `minimaPolygon_stdBox2_eq_zero`,
  `minimaPolygon_stdBox2_attains_minkowski_lower`, `minimaPolygon_stdCross2_eq_zero`,
  `minimaPolygon_stdCross2_attains_minkowski_upper`, `minimaPolygon_exp_smul_stdBox2_eval`.
- `\label{thm:csa-split-sheaf-volume-and-euclidean-bridge}`: `splitSectionH0_eq_sum_gilletSouleH0`,
  `tendsto_splitSectionH0_nsmul_div_sum_arakelovVol`,
  `tendsto_splitSectionH0_nsmul_div_of_isSplitSemistable`,
  `tendsto_splitSectionH0_unstableBalancedRatBundle_nsmul_div`,
  `minimaPolygon_finrank_eucArakelovDegree_and_thetaH0_bounds`.
-/

@[expose] public section

open Filter IsDedekindDomain MeasureTheory NumberField Set
open scoped nonZeroDivisors Pointwise Topology

namespace CurveSlopeAsymptotic

/-! ### 1. Rational `Spec ℤ` ↔ Real Rank-One Theta and Discrete Lattice Dictionary -/

section RationalRankOneDictionary
/-- The purely archimedean rank-one Arakelov divisor $D_{\mathbb{Q}}(d) := (0, w \mapsto d)$ on
$\overline{\mathrm{Spec}(\mathbb{Z})}$, representing the scaled Euclidean lattice
$\Lambda_{e^{-d}} = e^{-d}\mathbb{Z} \subset \mathbb{R}$ of Arakelov degree $d \in \mathbb{R}$. -/
noncomputable def ratMetricDivisor (d : ℝ) : ArakelovDivisor ℚ :=
  ArakelovDivisor.ofInfinite (fun _ ↦ d)

/-- Definitional unfolding of `ratMetricDivisor d`. -/
theorem ratMetricDivisor_def (d : ℝ) :
    ratMetricDivisor d = ArakelovDivisor.ofInfinite (fun _ ↦ d) := rfl

/-- At degree $0$, `ratMetricDivisor 0` is the zero Arakelov divisor on $\mathbb{Q}$. -/
@[simp] theorem ratMetricDivisor_zero : ratMetricDivisor 0 = 0 := by
  rw [ratMetricDivisor_def]
  exact map_zero ArakelovDivisor.ofInfinite

/-- Additive homomorphism law for `ratMetricDivisor (d₁ + d₂)`. -/
theorem ratMetricDivisor_add (d₁ d₂ : ℝ) : ratMetricDivisor (d₁ + d₂) = ratMetricDivisor d₁ +
    ratMetricDivisor d₂ := by
  rw [ratMetricDivisor_def, ratMetricDivisor_def, ratMetricDivisor_def]
  exact map_add ArakelovDivisor.ofInfinite (fun _ ↦ d₁) (fun _ ↦ d₂)

/-- Negation equivariance `ratMetricDivisor (-d) = -ratMetricDivisor d`. -/
theorem ratMetricDivisor_neg (d : ℝ) : ratMetricDivisor (-d) = -ratMetricDivisor d := by
  rw [ratMetricDivisor_def, ratMetricDivisor_def]
  exact map_neg ArakelovDivisor.ofInfinite (fun _ ↦ d)

/-- Subtraction equivariance for `ratMetricDivisor (d₁ - d₂)`. -/
theorem ratMetricDivisor_sub (d₁ d₂ : ℝ) : ratMetricDivisor (d₁ - d₂) = ratMetricDivisor d₁ -
    ratMetricDivisor d₂ := by
  rw [ratMetricDivisor_def, ratMetricDivisor_def, ratMetricDivisor_def]
  exact map_sub ArakelovDivisor.ofInfinite (fun _ ↦ d₁) (fun _ ↦ d₂)

/-- Natural tensor-power scaling `m • ratMetricDivisor d = ratMetricDivisor (m * d)`. -/
theorem ratMetricDivisor_nsmul (m : ℕ) (d : ℝ) : m • ratMetricDivisor d = ratMetricDivisor ((m :
    ℝ) * d) := by
  rw [ratMetricDivisor_def, ratMetricDivisor_def, ← map_nsmul]
  congr 1
  ext _
  exact nsmul_eq_mul m d

/-- Integer tensor-power scaling `m • ratMetricDivisor d = ratMetricDivisor (m * d)`. -/
theorem ratMetricDivisor_zsmul (m : ℤ) (d : ℝ) : m • ratMetricDivisor d = ratMetricDivisor ((m :
    ℝ) * d) := by
  rw [ratMetricDivisor_def, ratMetricDivisor_def, ← map_zsmul]
  congr 1
  ext _
  exact zsmul_eq_mul d m

/-- The Arakelov degree of `ratMetricDivisor d` is identically `d`. -/
@[simp] theorem ratMetricDivisor_degree (d : ℝ) : (ratMetricDivisor d).degree = d := by
  rw [ratMetricDivisor_def, ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul,
    ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Module.finrank_self, Nat.cast_one,
    one_mul]

/-- The arithmetic volume of `ratMetricDivisor d` is `max d 0`. -/
@[simp] theorem ratMetricDivisor_arakelovVol (d : ℝ) : (ratMetricDivisor d).arakelovVol = max d 0
    := by
  rw [ArakelovDivisor.arakelovVol_def, ratMetricDivisor_degree]

/-- `ratMetricDivisor d` is Arakelov-big if and only if $0 < d$. -/
@[simp] theorem ratMetricDivisor_isArakelovBig_iff (d : ℝ) : (ratMetricDivisor d).IsArakelovBig ↔
    0 < d := by
  rw [ArakelovDivisor.isArakelovBig_iff_degree_pos, ratMetricDivisor_degree]

private lemma mem_rat_fractionalIdeal_one_iff (q : ℚ) : q ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ n :
    ℤ, (n : ℚ) = q := by
  constructor
  · intro hq
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mp hq
    exact ⟨Rat.ringOfIntegersEquiv a, (Rat.ringOfIntegersEquiv_apply_coe a).trans ha⟩
  · rintro ⟨n, rfl⟩
    exact (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr
      ⟨Rat.ringOfIntegersEquiv.symm n, Rat.ringOfIntegersEquiv_symm_apply_coe n⟩

private lemma infinitePlace_rat_apply_intCast (w : InfinitePlace ℚ) (n : ℤ) : w (n : ℚ) = |(n :
    ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

private lemma coe_fractionalIdeal_ratMetricDivisor (d : ℝ) : ((ratMetricDivisor d).fractionalIdeal
    : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
  rw [ratMetricDivisor_def, ArakelovDivisor.fractionalIdeal_ofInfinite, Units.val_one]

private noncomputable def intEquivRatMetricFractionalIdeal (d : ℝ) :
    ℤ ≃ {x : ℚ // x ∈ ((ratMetricDivisor d).fractionalIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ)} where
  toFun n := ⟨(n : ℚ), (coe_fractionalIdeal_ratMetricDivisor d).symm ▸
    (mem_rat_fractionalIdeal_one_iff (n : ℚ)).mpr ⟨n, rfl⟩⟩
  invFun x := Classical.choose ((mem_rat_fractionalIdeal_one_iff x.1).mp
    (coe_fractionalIdeal_ratMetricDivisor d ▸ x.2))
  left_inv n := Int.cast_injective (Classical.choose_spec
    ((mem_rat_fractionalIdeal_one_iff (n : ℚ)).mp
      ((mem_rat_fractionalIdeal_one_iff (n : ℚ)).mpr ⟨n, rfl⟩)))
  right_inv x := Subtype.ext (Classical.choose_spec
    ((mem_rat_fractionalIdeal_one_iff x.1).mp (coe_fractionalIdeal_ratMetricDivisor d ▸ x.2)))

private lemma globalNormSq_ratMetricDivisor_intCast (d : ℝ) (n : ℤ) : (ratMetricDivisor
    d).globalNormSq (n : ℚ) = Real.exp (-2 * d) * (n : ℝ) ^ 2 := by
  rw [ArakelovDivisor.globalNormSq_eq_sum_exp]
  have hcongr :
      ∑ w : InfinitePlace ℚ,
          (w.mult : ℝ) * Real.exp (-2 * (ratMetricDivisor d).infPart w) * w (n : ℚ) ^ 2 =
        ∑ w : InfinitePlace ℚ, (w.mult : ℝ) * (Real.exp (-2 * d) * (n : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ratMetricDivisor_def, ArakelovDivisor.ofInfinite_infPart,
      infinitePlace_rat_apply_intCast, sq_abs]
    ring
  rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    Module.finrank_self, Nat.cast_one, one_mul]

/-- Exact Poisson–theta bridge for `(ratMetricDivisor d).thetaCount`. -/
theorem ratMetricDivisor_thetaCount (d : ℝ) : (ratMetricDivisor d).thetaCount =
    RealLatticeTheta.rankOneTheta (Real.exp (-2 * d)) := by
  rw [ArakelovDivisor.thetaCount_def, RealLatticeTheta.rankOneTheta_def]
  refine ((intEquivRatMetricFractionalIdeal d).tsum_eq _).symm.trans (tsum_congr fun n ↦ ?_)
  have hcoe : ((intEquivRatMetricFractionalIdeal d n).1 : ℚ) = (n : ℚ) := rfl
  rw [hcoe, globalNormSq_ratMetricDivisor_intCast, ← mul_assoc]

/-- Exact analytic $H^0$ bridge `(ratMetricDivisor d).h0 = RealLatticeTheta.thetaH0 d`. -/
theorem ratMetricDivisor_h0 (d : ℝ) : (ratMetricDivisor d).h0 = RealLatticeTheta.thetaH0 d := by
  rw [ArakelovDivisor.h0_def, RealLatticeTheta.thetaH0_def, ratMetricDivisor_thetaCount]

/-- Exact analytic $H^1$ bridge `(ratMetricDivisor d).h1 = RealLatticeTheta.thetaH1 d`. -/
theorem ratMetricDivisor_h1 (d : ℝ) : (ratMetricDivisor d).h1 = RealLatticeTheta.thetaH1 d := by
  rw [ArakelovDivisor.h1_def, ArakelovDivisor.canonicalDivisor_rat,
    zero_sub, ← ratMetricDivisor_neg, ratMetricDivisor_h0, RealLatticeTheta.thetaH1_def]

/-- Analytic Euler-characteristic bridge for `(ratMetricDivisor d).arakelovEulerChi`. -/
theorem ratMetricDivisor_arakelovEulerChi (d : ℝ) : (ratMetricDivisor d).arakelovEulerChi =
    RealLatticeTheta.thetaEulerChi d := by
  rw [ArakelovDivisor.arakelovEulerChi_def, RealLatticeTheta.thetaEulerChi_def,
    ratMetricDivisor_h0, ratMetricDivisor_h1]

private lemma mem_globalSections_ratMetricDivisor_intCast_iff (d : ℝ) (n : ℤ) : (n : ℚ) ∈
    (ratMetricDivisor d).globalSections ↔ n ∈ RealLatticeTheta.discreteSectionSet d := by
  rw [ArakelovDivisor.mem_globalSections, RealLatticeTheta.mem_discreteSectionSet_iff]
  constructor
  · rintro ⟨_, harch⟩
    have hw := harch Rat.infinitePlace
    rw [ArakelovDivisor.archNormAt_def, ratMetricDivisor_def,
      ArakelovDivisor.ofInfinite_infPart, infinitePlace_rat_apply_intCast] at hw
    rwa [abs_mul, abs_of_pos (Real.exp_pos (-d))]
  · intro hn
    refine ⟨(coe_fractionalIdeal_ratMetricDivisor d).symm ▸
      (mem_rat_fractionalIdeal_one_iff (n : ℚ)).mpr ⟨n, rfl⟩, fun w ↦ ?_⟩
    rw [ArakelovDivisor.archNormAt_def, ratMetricDivisor_def,
      ArakelovDivisor.ofInfinite_infPart, infinitePlace_rat_apply_intCast]
    rwa [abs_mul, abs_of_pos (Real.exp_pos (-d))] at hn

private noncomputable def ratMetricGlobalSectionsEquivDiscreteSet (d : ℝ) :
    (ratMetricDivisor d).globalSections ≃ {n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1} where
  toFun x :=
    have hx_id : x.1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
      coe_fractionalIdeal_ratMetricDivisor d ▸
        (ArakelovDivisor.mem_globalSections.mp x.2).1
    let n : ℤ := Classical.choose ((mem_rat_fractionalIdeal_one_iff x.1).mp hx_id)
    have hn_eq : (n : ℚ) = x.1 :=
      Classical.choose_spec ((mem_rat_fractionalIdeal_one_iff x.1).mp hx_id)
    ⟨n, (mem_globalSections_ratMetricDivisor_intCast_iff d n).mp (hn_eq.symm ▸ x.2)⟩
  invFun y := ⟨(y.1 : ℚ), (mem_globalSections_ratMetricDivisor_intCast_iff d y.1).mpr y.2⟩
  left_inv x := Subtype.ext (Classical.choose_spec ((mem_rat_fractionalIdeal_one_iff x.1).mp
    (coe_fractionalIdeal_ratMetricDivisor d ▸
      (ArakelovDivisor.mem_globalSections.mp x.2).1)))
  right_inv y := Subtype.ext (Int.cast_injective (Classical.choose_spec
    ((mem_rat_fractionalIdeal_one_iff (y.1 : ℚ)).mp
      ((mem_rat_fractionalIdeal_one_iff (y.1 : ℚ)).mpr ⟨y.1, rfl⟩))))

private noncomputable def ratMetricGlobalSectionsEquivFin (d : ℝ) :
    (ratMetricDivisor d).globalSections ≃ Fin (RealLatticeTheta.discreteSectionCount d) :=
  (ratMetricGlobalSectionsEquivDiscreteSet d).trans (RealLatticeTheta.discreteSectionEquiv d)

/-- Discrete section cardinality bridge for `Nat.card (ratMetricDivisor d).globalSections`. -/
theorem ratMetricDivisor_natCard_globalSections (d : ℝ) : Nat.card (ratMetricDivisor
    d).globalSections = RealLatticeTheta.discreteSectionCount d := by
  rw [Nat.card_congr (ratMetricGlobalSectionsEquivFin d), Nat.card_fin]

/-- Gillet–Soulé $H^0$ bridge `(ratMetricDivisor d).gilletSouleH0 = discreteLogH0 d`. -/
theorem ratMetricDivisor_gilletSouleH0 (d : ℝ) : (ratMetricDivisor d).gilletSouleH0 =
    RealLatticeTheta.discreteLogH0 d := by
  rw [ArakelovDivisor.gilletSouleH0_def, RealLatticeTheta.discreteLogH0_def,
    ratMetricDivisor_natCard_globalSections]

/-- Gillet–Soulé $H^1$ bridge `(ratMetricDivisor d).gilletSouleH1 = discreteLogH1 d`. -/
theorem ratMetricDivisor_gilletSouleH1 (d : ℝ) : (ratMetricDivisor d).gilletSouleH1 =
    RealLatticeTheta.discreteLogH1 d := by
  rw [ArakelovDivisor.gilletSouleH1_def,
    ArakelovDivisor.canonicalDivisor_rat, zero_sub, ← ratMetricDivisor_neg,
    ratMetricDivisor_gilletSouleH0, RealLatticeTheta.discreteLogH1_def]

/-- Gillet–Soulé $\widehat{\chi}$ bridge for `(ratMetricDivisor d).gilletSouleChi`. -/
theorem ratMetricDivisor_gilletSouleChi (d : ℝ) : (ratMetricDivisor d).gilletSouleChi =
    RealLatticeTheta.discreteEulerChi d := by
  rw [ArakelovDivisor.gilletSouleChi_def, RealLatticeTheta.discreteEulerChi_def,
    ratMetricDivisor_gilletSouleH0, ratMetricDivisor_gilletSouleH1]

/-- Pointwise strict bound `|(ratMetricDivisor d).gilletSouleChi - d| < Real.log 3`. -/
theorem abs_ratMetricDivisor_gilletSouleChi_sub_degree_lt (d : ℝ) : |(ratMetricDivisor
    d).gilletSouleChi - d| < Real.log 3 := by
  rw [ratMetricDivisor_gilletSouleChi]
  exact RealLatticeTheta.abs_discreteEulerChi_sub_lt_log_three d

/-- Sharp rank-one bound `|(ratMetricDivisor d).gilletSouleChi - d| ≤ Real.log 3`. -/
theorem abs_ratMetricDivisor_gilletSouleChi_sub_degree_le (d : ℝ) : |(ratMetricDivisor
    d).gilletSouleChi - d| ≤ Real.log 3 := by
  rw [ratMetricDivisor_gilletSouleChi]
  exact RealLatticeTheta.abs_discreteEulerChi_sub_le_log_three d

/-- Strict improvement `Real.log 3 < NumberField.gilletSouleErrorBound ℚ` over $\mathbb{Q}$. -/
theorem log_three_lt_gilletSouleErrorBound_rat : Real.log 3 < gilletSouleErrorBound ℚ := by
  rw [gilletSouleErrorBound_def, Module.finrank_self, Nat.cast_one, mul_one]
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  have h3_lt_exp2 : (3 : ℝ) < Real.exp 2 := by nlinarith
  have hlog3_lt_two : Real.log 3 < 2 :=
    (Real.log_lt_log (by norm_num) h3_lt_exp2).trans_eq (Real.log_exp 2)
  have h2_le_pi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hshell_pos : 0 < gilletSouleShellConst 1 := gilletSouleShellConst_pos 1
  linarith

/-- Supremum exactness `sSup {|(ratMetricDivisor d).gilletSouleChi - d| | d} = Real.log 3`. -/
theorem sSup_abs_ratMetricDivisor_gilletSouleChi_sub_degree : sSup {|(ratMetricDivisor
    d).gilletSouleChi - (ratMetricDivisor d).degree| | d : ℝ} = Real.log 3 := by
  have hset :
      {|(ratMetricDivisor d).gilletSouleChi - (ratMetricDivisor d).degree| | d : ℝ} =
        {|RealLatticeTheta.discreteEulerChi d - d| | d : ℝ} := by
    ext y
    simp only [Set.mem_ofPred_eq, ratMetricDivisor_gilletSouleChi, ratMetricDivisor_degree]
  rw [hset]
  exact RealLatticeTheta.sSup_abs_discreteEulerChi_sub

/-- Because $\widehat{\mathrm{Pic}}^0(\mathbb{Z}) = 0$, *every* Arakelov divisor $D \in
\mathrm{Div}_{\mathrm{Ar}}(\mathbb{Q})$ (including finite prime divisors) satisfies
`D.gilletSouleChi = RealLatticeTheta.discreteEulerChi D.degree`. -/
theorem gilletSouleChi_eq_discreteEulerChi_rat (D : ArakelovDivisor ℚ) : D.gilletSouleChi =
    RealLatticeTheta.discreteEulerChi D.degree := by
  have hmk : ArakelovClassGroup.mk (ratMetricDivisor D.degree) =
      ArakelovClassGroup.mk D := by
    have hsymm := arakelovClassGroupRatAddEquivReal.symm_apply_apply (ArakelovClassGroup.mk D)
    rwa [arakelovClassGroupRatAddEquivReal_apply,
      ArakelovClassGroup.degree_mk,
      arakelovClassGroupRatAddEquivReal_symm_apply, ← ratMetricDivisor_def] at hsymm
  have hchi := congrArg ArakelovClassGroup.gilletSouleChi hmk
  rw [ArakelovClassGroup.gilletSouleChi_mk,
    ArakelovClassGroup.gilletSouleChi_mk, ratMetricDivisor_gilletSouleChi] at hchi
  exact hchi.symm

/-- Global $\log 3$ Gillet–Soulé bound across *all* Arakelov divisors $D$ over $\mathbb{Q}$. -/
theorem abs_gilletSouleChi_sub_degree_le_log_three_rat (D : ArakelovDivisor ℚ) : |D.gilletSouleChi
    - D.degree| ≤ Real.log 3 := by
  rw [gilletSouleChi_eq_discreteEulerChi_rat]
  exact RealLatticeTheta.abs_discreteEulerChi_sub_le_log_three D.degree

/-- Global supremum exactness across $\mathrm{Div}_{\mathrm{Ar}}(\mathbb{Q})$. -/
theorem sSup_abs_gilletSouleChi_sub_degree_rat : sSup {|D.gilletSouleChi - D.degree| | D :
    ArakelovDivisor ℚ} = Real.log 3 := by
  let D₀ : ArakelovDivisor ℚ := 0
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨|D₀.gilletSouleChi - D₀.degree|, D₀, rfl⟩
    ?_ ?_
  · rintro _ ⟨D, rfl⟩
    exact abs_gilletSouleChi_sub_degree_le_log_three_rat D
  · intro w hw
    obtain ⟨d, _, hd_gt⟩ :=
      RealLatticeTheta.exists_pos_discreteEulerChi_sub_gt_log_three_sub (sub_pos.mpr hw)
    refine ⟨|(ratMetricDivisor d).gilletSouleChi - (ratMetricDivisor d).degree|,
      ⟨ratMetricDivisor d, rfl⟩, ?_⟩
    rw [ratMetricDivisor_gilletSouleChi, ratMetricDivisor_degree]
    linarith [le_abs_self (RealLatticeTheta.discreteEulerChi d - d)]

/-- Concrete producer 1 for `ratMetricDivisor`: section count and cohomology at $d = 0$. -/
theorem ratMetricDivisor_zero_invariants : Nat.card (ratMetricDivisor 0).globalSections = 3 ∧
    (ratMetricDivisor 0).gilletSouleH0 = Real.log 3 ∧ (ratMetricDivisor 0).gilletSouleChi = 0 :=
    by
  rw [ratMetricDivisor_natCard_globalSections, RealLatticeTheta.discreteSectionCount_zero,
    ratMetricDivisor_gilletSouleH0, RealLatticeTheta.discreteLogH0_zero,
    ratMetricDivisor_gilletSouleChi, RealLatticeTheta.discreteEulerChi_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete producer 2 for `ratMetricDivisor`: `gilletSouleChi ≠ degree` at $d = 1 / 4$. -/
theorem ratMetricDivisor_quarter_ne_degree : (ratMetricDivisor (1 / 4)).gilletSouleChi ≠
    (ratMetricDivisor (1 / 4)).degree := by
  rw [ratMetricDivisor_def]
  exact ArakelovDivisor.gilletSouleChi_ofInfinite_quarter_rat_ne_degree

/-- Concrete producer 3 for `ratMetricDivisor`: bigness and volume at $d = 1$. -/
theorem ratMetricDivisor_one_isArakelovBig : (ratMetricDivisor 1).IsArakelovBig ∧
    (ratMetricDivisor 1).arakelovVol = 1 ∧ (ratMetricDivisor 1).arakelovEulerChi = 1 := by
  rw [ratMetricDivisor_isArakelovBig_iff, ratMetricDivisor_arakelovVol, max_eq_left zero_le_one,
    ratMetricDivisor_arakelovEulerChi, RealLatticeTheta.thetaEulerChi_eq]
  exact ⟨zero_lt_one, rfl, rfl⟩
end RationalRankOneDictionary

/-! ### 2. Unified Tensor-Power Arithmetic Riemann–Roch, Bigness, and Oscillation Sharpness -/

section TensorPowerRiemannRochAndSharpness
variable {K : Type*} [Field K] [NumberField K]
/-- **Unified Tensor-Power Arithmetic Riemann–Roch Expansion**: for every $m \in \mathbb{N}$ and
$D \in \mathrm{Div}_{\mathrm{Ar}}(K)$, `|(m • D).gilletSouleChi - (m * D.degree - arakelovGenus
K)|` is bounded uniformly by `NumberField.gilletSouleErrorBound K`. -/
theorem abs_gilletSouleChi_nsmul_sub_linear_le (m : ℕ) (D : ArakelovDivisor K) : |(m •
    D).gilletSouleChi - ((m : ℝ) * D.degree - arakelovGenus K)| ≤ gilletSouleErrorBound K := by
  have h := ArakelovDivisor.abs_gilletSouleChi_sub_le (m • D)
  rwa [map_nsmul, nsmul_eq_mul] at h

/-- Descended tensor-power arithmetic Riemann–Roch bound on `NumberField.ArakelovClassGroup K`. -/
theorem abs_classGroup_gilletSouleChi_nsmul_sub_linear_le (m : ℕ) (x : ArakelovClassGroup K) : |(m
    • x).gilletSouleChi - ((m : ℝ) * x.degree - arakelovGenus K)| ≤ gilletSouleErrorBound K := by
  have h := ArakelovClassGroup.abs_gilletSouleChi_sub_le (m • x)
  rwa [map_nsmul, nsmul_eq_mul] at h

/-- Uniform bound `|D.gilletSouleChi - D.arakelovEulerChi| ≤ gilletSouleErrorBound K`. -/
theorem abs_gilletSouleChi_sub_arakelovEulerChi_le (D : ArakelovDivisor K) : |D.gilletSouleChi -
    D.arakelovEulerChi| ≤ gilletSouleErrorBound K := by
  rw [ArakelovDivisor.arakelovEulerChi_eq]
  exact ArakelovDivisor.abs_gilletSouleChi_sub_le D

/-- Uniform bound on `|(m • D).gilletSouleChi - (m • D).arakelovEulerChi|`. -/
theorem abs_gilletSouleChi_nsmul_sub_arakelovEulerChi_le (m : ℕ) (D : ArakelovDivisor K) : |(m •
    D).gilletSouleChi - (m • D).arakelovEulerChi| ≤ 2 * gilletSouleShellConst (Module.finrank ℚ K)
    + Real.pi * (Module.finrank ℚ K : ℝ) := by
  have herr := abs_gilletSouleChi_sub_arakelovEulerChi_le (m • D)
  rw [gilletSouleErrorBound_def] at herr
  have hpos := gilletSouleShellConst_pos (Module.finrank ℚ K)
  linarith

/-- Uniform tensor-power $H^0$ comparison between `gilletSouleH0` and van der Geer–Schoof's `h0`. -/
theorem abs_gilletSouleH0_nsmul_sub_h0_le (m : ℕ) (D : ArakelovDivisor K) :
    |(m • D).gilletSouleH0 - (m • D).h0| ≤
      max (Real.pi * (Module.finrank ℚ K : ℝ))
        (gilletSouleShellConst (Module.finrank ℚ K)) :=
  ArakelovDivisor.abs_gilletSouleH0_sub_h0_le (m • D)

/-- Joint tensor-power slope limits of `gilletSouleChi` and `arakelovEulerChi` to `D.degree`. -/
theorem tendsto_gilletSouleChi_and_arakelovEulerChi_nsmul_div
    (D : ArakelovDivisor K) :
    Tendsto (fun m : ℕ ↦ (m • D).gilletSouleChi / (m : ℝ)) atTop (𝓝 D.degree) ∧
      Tendsto (fun m : ℕ ↦ (m • D).arakelovEulerChi / (m : ℝ)) atTop (𝓝 D.degree) :=
  ⟨ArakelovDivisor.tendsto_gilletSouleChi_nsmul_div_atTop D,
    ArakelovDivisor.tendsto_arakelovEulerChi_nsmul_div D⟩

/-- Tensor-power Gillet–Soulé $H^0$ volume limit expressed in terms of `D.arakelovVol`. -/
theorem tendsto_gilletSouleH0_nsmul_div_arakelovVol (D : ArakelovDivisor K) : Tendsto (fun m : ℕ ↦
    (m • D).gilletSouleH0 / (m : ℝ)) atTop (𝓝 D.arakelovVol) := by
  rw [ArakelovDivisor.arakelovVol_def, max_comm]
  exact ArakelovDivisor.tendsto_gilletSouleH0_nsmul_div_atTop D

/-- Joint discrete and analytic $H^0$ volume limits to `D.arakelovVol`. -/
theorem tendsto_gilletSouleH0_and_h0_nsmul_div (D : ArakelovDivisor K) :
    Tendsto (fun m : ℕ ↦ (m • D).gilletSouleH0 / (m : ℝ)) atTop (𝓝 D.arakelovVol) ∧
      Tendsto (fun m : ℕ ↦ (m • D).h0 / (m : ℝ)) atTop (𝓝 D.arakelovVol) :=
  ⟨tendsto_gilletSouleH0_nsmul_div_arakelovVol D,
    ArakelovDivisor.tendsto_arakelovVol_h0_nsmul_div D⟩

/-- Tensor-power Gillet–Soulé $H^1$ asymptotic to `(-D).arakelovVol`. -/
theorem tendsto_gilletSouleH1_nsmul_div_arakelovVol (D : ArakelovDivisor K) : Tendsto (fun m : ℕ ↦
    (m • D).gilletSouleH1 / (m : ℝ)) atTop (𝓝 (-D).arakelovVol) := by
  have hvol : D.arakelovVol - D.degree = (-D).arakelovVol := by
    linarith [ArakelovDivisor.arakelovVol_sub_arakelovVol_neg D]
  rw [← hvol]
  refine ((tendsto_gilletSouleH0_nsmul_div_arakelovVol D).sub
    (ArakelovDivisor.tendsto_gilletSouleChi_nsmul_div_atTop D)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
  rw [← sub_div, ArakelovDivisor.gilletSouleChi_def, sub_sub_cancel]

/-- Joint tensor-power dual volume limits of `gilletSouleH1` and `h1` to `(-D).arakelovVol`. -/
theorem tendsto_gilletSouleH1_and_h1_nsmul_div (D : ArakelovDivisor K) :
    Tendsto (fun m : ℕ ↦ (m • D).gilletSouleH1 / (m : ℝ)) atTop (𝓝 (-D).arakelovVol) ∧
      Tendsto (fun m : ℕ ↦ (m • D).h1 / (m : ℝ)) atTop (𝓝 (-D).arakelovVol) :=
  ⟨tendsto_gilletSouleH1_nsmul_div_arakelovVol D,
    ArakelovDivisor.tendsto_arakelovVol_h1_nsmul_div D⟩

/-- Arithmetic bigness characterization via eventual linear growth of `(m • D).gilletSouleH0`. -/
theorem isArakelovBig_iff_eventually_gilletSouleH0_linear_growth (D : ArakelovDivisor K) :
    D.IsArakelovBig ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, c * (m : ℝ) ≤ (m • D).gilletSouleH0 :=
    by
  simpa only [ArakelovDivisor.gilletSouleH0_def] using
    ArakelovDivisor.isArakelovBig_iff_exists_pos_eventually_le_log_natCard_nsmul D

/-- **Kodaira Perturbation Characterization via `gilletSouleH0`**: `D.IsArakelovBig` holds if and
only if for every perturbation $A$, some positive tensor power $m \bullet D$ ($m \ge 1$)
satisfies `0 < (m • D - A).gilletSouleH0`. -/
theorem isArakelovBig_iff_forall_exists_pos_gilletSouleH0_nsmul_sub (D : ArakelovDivisor K) :
    D.IsArakelovBig ↔ ∀ A : ArakelovDivisor K, ∃ m : ℕ, 1 ≤ m ∧ 0 < (m • D - A).gilletSouleH0 :=
    by
  rw [ArakelovDivisor.isArakelovBig_iff_forall_exists_unit_mem_globalSections_nsmul_sub]
  refine forall_congr' fun A ↦ exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  exact (ArakelovDivisor.gilletSouleH0_pos_iff (m • D - A)).symm

/-- Constant volume remainder `(m • 0).gilletSouleH0 - m * (0).arakelovVol = Real.log 3`. -/
theorem gilletSouleH0_nsmul_zero_rat_sub_vol (m : ℕ) : (m • (0 : ArakelovDivisor ℚ)).gilletSouleH0
    - (m : ℝ) * (0 : ArakelovDivisor ℚ).arakelovVol = Real.log 3 := by
  rw [smul_zero, ArakelovDivisor.gilletSouleH0_zero_rat,
    ArakelovDivisor.arakelovVol_zero, mul_zero, sub_zero]

/-- The $h^0_{\mathrm{GS}}$ volume remainder at $D = 0$ over $\mathbb{Q}$ does not tend to $0$. -/
theorem not_tendsto_gilletSouleH0_nsmul_zero_rat_rem_zero : ¬ Tendsto (fun m : ℕ ↦ (m • (0 :
    ArakelovDivisor ℚ)).gilletSouleH0 - (m : ℝ) * (0 : ArakelovDivisor ℚ).arakelovVol) atTop (𝓝 0)
    := by
  intro htend
  have hconst : Tendsto
      (fun m : ℕ ↦ (m • (0 : ArakelovDivisor ℚ)).gilletSouleH0 -
        (m : ℝ) * (0 : ArakelovDivisor ℚ).arakelovVol)
      atTop (𝓝 (Real.log 3)) := by
    simpa only [gilletSouleH0_nsmul_zero_rat_sub_vol] using
      (tendsto_const_nhds (x := Real.log 3) (f := atTop))
  have heq : Real.log 3 = 0 := tendsto_nhds_unique hconst htend
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne' heq

/-- **Exact Tensor-Power Riemann–Roch Remainder at $D = D_{\mathbb{Q}}(\log 2)$**: for every $m
\ge 1$, `(m • ratMetricDivisor (Real.log 2)).gilletSouleChi - (m * degree - arakelovGenus ℚ)`
equals `Real.log (2 + (2 : ℝ)⁻¹ ^ m)`. -/
theorem gilletSouleChi_nsmul_log_two_sub_linear {m : ℕ} (hm : 1 ≤ m) : (m • ratMetricDivisor
    (Real.log 2)).gilletSouleChi - ((m : ℝ) * (ratMetricDivisor (Real.log 2)).degree -
    arakelovGenus ℚ) = Real.log (2 + (2 : ℝ)⁻¹ ^ m) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmd_pos : 0 < (m : ℝ) * Real.log 2 := mul_pos hm_pos hlog2_pos
  have hexp : Real.exp ((m : ℝ) * Real.log 2) = ((2 ^ m : ℕ) : ℝ) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos, Nat.cast_pow, Nat.cast_ofNat]
  have hcnt : RealLatticeTheta.discreteSectionCount ((m : ℝ) * Real.log 2) = 2 * 2 ^ m + 1 := by
    rw [RealLatticeTheta.discreteSectionCount_def, hexp, Nat.floor_natCast]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
  have hnum_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ m + 1 := by positivity
  have hfrac : (2 * (2 : ℝ) ^ m + 1) / (2 : ℝ) ^ m = 2 + (2 : ℝ)⁻¹ ^ m := by
    rw [inv_pow, add_div, mul_div_cancel_right₀ 2 hpow_pos.ne', one_div]
  rw [ratMetricDivisor_nsmul, ratMetricDivisor_gilletSouleChi, ratMetricDivisor_degree,
    arakelovGenus_rat, sub_zero,
    RealLatticeTheta.discreteEulerChi_eq_discreteLogH0_of_pos hmd_pos,
    RealLatticeTheta.discreteLogH0_def, hcnt]
  have hcast : ((2 * 2 ^ m + 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m + 1 := by
    push_cast
    rfl
  have hm_log : (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := (Real.log_pow 2 m).symm
  rw [hcast, hm_log, ← Real.log_div hnum_pos.ne' hpow_pos.ne', hfrac]

/-- Strict lower bound `Real.log 2 <` Riemann–Roch remainder at $D_{\mathbb{Q}}(\log 2)$. -/
theorem log_two_lt_gilletSouleChi_nsmul_log_two_rem {m : ℕ} (hm : 1 ≤ m) : Real.log 2 < (m •
    ratMetricDivisor (Real.log 2)).gilletSouleChi - ((m : ℝ) * (ratMetricDivisor (Real.log
    2)).degree - arakelovGenus ℚ) := by
  rw [gilletSouleChi_nsmul_log_two_sub_linear hm]
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := pow_pos (by norm_num) m
  exact Real.log_lt_log two_pos (by linarith)

/-- Convergence of the Riemann–Roch remainder at $D_{\mathbb{Q}}(\log 2)$ to `Real.log 2`. -/
theorem tendsto_gilletSouleChi_nsmul_log_two_rem : Tendsto (fun m : ℕ ↦ (m • ratMetricDivisor
    (Real.log 2)).gilletSouleChi - ((m : ℝ) * (ratMetricDivisor (Real.log 2)).degree -
    arakelovGenus ℚ)) atTop (𝓝 (Real.log 2)) := by
  have hpow0 : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have harg : Tendsto (fun m : ℕ ↦ (2 : ℝ) + (2 : ℝ)⁻¹ ^ m) atTop (𝓝 2) := by
    simpa only [add_zero] using tendsto_const_nhds.add hpow0
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (2 + (2 : ℝ)⁻¹ ^ m)) atTop (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log two_pos.ne').tendsto.comp harg
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  exact (gilletSouleChi_nsmul_log_two_sub_linear hm).symm

/-- **Unremovable $O(1)$ Riemann–Roch Remainder**: the error term `(m • D).gilletSouleChi - (m *
D.degree - arakelovGenus ℚ)` at $D = D_{\mathbb{Q}}(\log 2)$ does *not* tend to $0$ as $m \to
\infty$. -/
theorem not_tendsto_gilletSouleChi_nsmul_log_two_rem_zero : ¬ Tendsto (fun m : ℕ ↦ (m •
    ratMetricDivisor (Real.log 2)).gilletSouleChi - ((m : ℝ) * (ratMetricDivisor (Real.log
    2)).degree - arakelovGenus ℚ)) atTop (𝓝 0) := by
  intro htend
  have heq : Real.log 2 = 0 := tendsto_nhds_unique tendsto_gilletSouleChi_nsmul_log_two_rem htend
  exact (Real.log_pos one_lt_two).ne' heq
end TensorPowerRiemannRochAndSharpness

/-! ### 3. Bost–Harder–Narasimhan Slope Spread, Dual Twist Equivariance, and Morphism Control -/

section BostHarderNarasimhanSynthesis
section GeneralSlopeSpread
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
/-- The *Bost–Harder–Narasimhan slope spread* $\mathrm{spread}_{\mathrm{deg}}(W) :=
\widehat{\mu}_{\max}(W) - \widehat{\mu}_{\min}(W)$ measuring total slope dispersion between the
maximal destabilizing subobject and minimal quotient of $W$. -/
noncomputable def slopeSpread (deg : Submodule K V → ℝ) (W : Submodule K V) : ℝ :=
  Submodule.maximalArakelovSlope deg W - Submodule.minimalArakelovSlope deg W

/-- Definitional unfolding of `slopeSpread deg W`. -/
theorem slopeSpread_def (deg : Submodule K V → ℝ) (W : Submodule K V) :
    slopeSpread deg W =
      Submodule.maximalArakelovSlope deg W - Submodule.minimalArakelovSlope deg W := rfl

/-- Identification of `slopeSpread` with `Submodule.arakelovSlopeGap`. -/
theorem slopeSpread_eq_arakelovSlopeGap (deg : Submodule K V → ℝ) (W : Submodule K V) :
    slopeSpread deg W = Submodule.arakelovSlopeGap deg W := by
  rw [slopeSpread_def, Submodule.arakelovSlopeGap_def]

/-- Domination `Submodule.arakelovSlopeGap deg W ≤ slopeSpread deg W`. -/
theorem arakelovSlopeGap_le_slopeSpread (deg : Submodule K V → ℝ) (W : Submodule K V) :
    Submodule.arakelovSlopeGap deg W ≤ slopeSpread deg W :=
  (slopeSpread_eq_arakelovSlopeGap deg W).symm.le

/-- The slope spread of `⊥` vanishes. -/
@[simp] theorem slopeSpread_bot (deg : Submodule K V → ℝ) : slopeSpread deg ⊥ = 0 := by
  rw [slopeSpread_eq_arakelovSlopeGap, Submodule.arakelovSlopeGap_bot]
section FiniteDimensionalSlopeSpread
variable [FiniteDimensional K V]
/-- Nonnegativity `0 ≤ slopeSpread deg W` for every Arakelov degree functional `deg` and `W ≤ V`. -/
theorem slopeSpread_nonneg (deg : Submodule K V → ℝ) [Submodule.IsArakelovDegree deg] (W :
    Submodule K V) : 0 ≤ slopeSpread deg W := by
  rw [slopeSpread_eq_arakelovSlopeGap]
  exact Submodule.arakelovSlopeGap_nonneg deg W

/-- Semistability characterization: for `W ≠ ⊥`, `slopeSpread deg W = 0` iff `IsSlopeSemistable`. -/
theorem slopeSpread_eq_zero_iff_isSlopeSemistable {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] {W : Submodule K V} (hW : W ≠ ⊥) : slopeSpread deg W = 0 ↔
    Submodule.IsSlopeSemistable deg W := by
  rw [slopeSpread_eq_arakelovSlopeGap]
  exact Submodule.arakelovSlopeGap_eq_zero_iff_isSlopeSemistable hW

/-- Strict instability criterion: for `W ≠ ⊥`, `0 < slopeSpread deg W` iff `W` is unstable. -/
theorem slopeSpread_pos_iff_not_isSlopeSemistable {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] {W : Submodule K V} (hW : W ≠ ⊥) : 0 < slopeSpread deg W ↔ ¬
    Submodule.IsSlopeSemistable deg W := by
  rw [slopeSpread_eq_arakelovSlopeGap]
  exact Submodule.arakelovSlopeGap_pos_iff_not_isSlopeSemistable hW

/-- Dual twist equivariance of `minimalArakelovSlope` under `rankShiftDegree deg c`. -/
theorem minimalArakelovSlope_rankShiftDegree {deg : Submodule K V → ℝ} [Submodule.IsArakelovDegree
    deg] (c : ℝ) {W : Submodule K V} (hW : W ≠ ⊥) : Submodule.minimalArakelovSlope
    (Submodule.rankShiftDegree deg c) W = Submodule.minimalArakelovSlope deg W + c := by
  have hle_gen : ∀ (d : Submodule K V → ℝ) [Submodule.IsArakelovDegree d] (t : ℝ),
      Submodule.minimalArakelovSlope (Submodule.rankShiftDegree d t) W ≤
        Submodule.minimalArakelovSlope d W + t := by
    intro d _ t
    have : Submodule.IsArakelovDegree (Submodule.rankShiftDegree d t) :=
      Submodule.isArakelovDegree_rankShiftDegree t
    obtain ⟨U₀, hU₀_lt, hU₀_eq⟩ :=
      Submodule.minimalArakelovSlope_exists_eq_quotientArakelovSlope (deg := d) hW
    rw [← hU₀_eq, ← Submodule.rankShiftDegree_quotientArakelovSlope d t hU₀_lt]
    exact Submodule.minimalArakelovSlope_le_quotientArakelovSlope hU₀_lt
  have h1 := hle_gen deg c
  have : Submodule.IsArakelovDegree (Submodule.rankShiftDegree deg c) :=
    Submodule.isArakelovDegree_rankShiftDegree c
  have h2 := hle_gen (Submodule.rankShiftDegree deg c) (-c)
  rw [Submodule.rankShiftDegree_neg_cancel] at h2
  linarith

/-- Twisting by `-minimalArakelovSlope deg W` normalizes `minimalArakelovSlope` to `0`. -/
@[simp] theorem minimalArakelovSlope_normalize_rankShiftDegree {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] {W : Submodule K V} (hW : W ≠ ⊥) :
    Submodule.minimalArakelovSlope (Submodule.rankShiftDegree deg (-Submodule.minimalArakelovSlope
    deg W)) W = 0 := by
  rw [minimalArakelovSlope_rankShiftDegree (-Submodule.minimalArakelovSlope deg W) hW,
    add_neg_cancel]

/-- Twist invariance of `minimalArakelovSlopeKernel` under `rankShiftDegree deg c`. -/
theorem minimalArakelovSlopeKernel_rankShiftDegree {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] (c : ℝ) {W : Submodule K V} (hW : W ≠ ⊥) :
    @Submodule.minimalArakelovSlopeKernel K V _ _ _ _ (Submodule.rankShiftDegree deg c)
    (Submodule.isArakelovDegree_rankShiftDegree c) W hW = Submodule.minimalArakelovSlopeKernel deg
    hW := by
  let _ : Submodule.IsArakelovDegree (Submodule.rankShiftDegree deg c) :=
    Submodule.isArakelovDegree_rankShiftDegree c
  refine Submodule.minimalArakelovSlopeKernel_eq hW
    (Submodule.minimalArakelovSlopeKernel_lt deg hW) ?_ fun U hUW hU_eq ↦ ?_
  · rw [Submodule.rankShiftDegree_quotientArakelovSlope deg c
        (Submodule.minimalArakelovSlopeKernel_lt deg hW),
      Submodule.minimalArakelovSlopeKernel_quotientArakelovSlope deg hW,
      minimalArakelovSlope_rankShiftDegree c hW]
  · rw [Submodule.rankShiftDegree_quotientArakelovSlope deg c hUW,
      minimalArakelovSlope_rankShiftDegree c hW] at hU_eq
    exact Submodule.minimalArakelovSlopeKernel_le_of_eq hW hUW (add_right_cancel hU_eq)

/-- Global twist invariance of `slopeSpread` under `rankShiftDegree deg c` on every `W`. -/
@[simp] theorem slopeSpread_rankShiftDegree {deg : Submodule K V → ℝ} [Submodule.IsArakelovDegree
    deg] (c : ℝ) (W : Submodule K V) : slopeSpread (Submodule.rankShiftDegree deg c) W =
    slopeSpread deg W := by
  rcases eq_or_ne W ⊥ with rfl | hW
  · rw [slopeSpread_bot, slopeSpread_bot]
  · rw [slopeSpread_def, slopeSpread_def, Submodule.rankShiftDegree_maximalArakelovSlope c hW,
      minimalArakelovSlope_rankShiftDegree c hW]
    ring

/-- Secant chord lower bound `x * arakelovSlope deg W ≤ hnPolygon deg W x`. -/
theorem mul_arakelovSlope_le_hnPolygon {deg : Submodule K V → ℝ} [Submodule.IsArakelovDegree deg]
    {W : Submodule K V} (hW : W ≠ ⊥) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ (Module.finrank K W : ℝ)) :
    x * Submodule.arakelovSlope deg W ≤ Submodule.hnPolygon deg W x := by
  set rW : ℝ := (Module.finrank K W : ℝ)
  have hrW : 0 < rW := Nat.cast_pos.mpr (Submodule.one_le_finrank_iff.mpr hW)
  let θ : ℝ := x / rW
  have hconc := Submodule.hnPolygon_concaveOn (deg := deg) W (x := 0) (y := rW)
    le_rfl hrW.le hrW.le le_rfl (div_nonneg hx0 hrW.le) ((div_le_one hrW).mpr hx1)
  have hconv : (1 - θ) * (0 : ℝ) + θ * rW = x := by
    dsimp only [θ]
    rw [mul_zero, zero_add]
    exact div_mul_cancel₀ x hrW.ne'
  rw [hconv, Submodule.hnPolygon_zero, Submodule.hnPolygon_finrank, mul_zero, zero_add] at hconc
  have hlhs : θ * deg W = x * Submodule.arakelovSlope deg W := by
    dsimp only [θ, rW]
    rw [Submodule.arakelovSlope_def]
    ring
  linarith

/-- Real lower chord bound `x * minimalArakelovSlope deg W ≤ hnPolygon deg W x`. -/
theorem mul_minimalArakelovSlope_le_hnPolygon_real {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] (W : Submodule K V) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤
    (Module.finrank K W : ℝ)) : x * Submodule.minimalArakelovSlope deg W ≤ Submodule.hnPolygon deg
    W x := by
  rcases eq_or_ne W ⊥ with rfl | hW
  · have hx_zero : x = 0 :=
      le_antisymm (hx1.trans_eq (by rw [finrank_bot, Nat.cast_zero])) hx0
    rw [hx_zero, zero_mul, Submodule.hnPolygon_bot]
  · exact (mul_le_mul_of_nonneg_left (Submodule.minimalArakelovSlope_le_arakelovSlope hW) hx0).trans
      (mul_arakelovSlope_le_hnPolygon hW hx0 hx1)

/-- Integer-rank lower chord bound `(k : ℝ) * minimalArakelovSlope deg W ≤ hnPolygon`. -/
theorem mul_minimalArakelovSlope_le_hnPolygon {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] (W : Submodule K V) {k : ℕ} (hk : k ≤ Module.finrank K W) :
    (k : ℝ) * Submodule.minimalArakelovSlope deg W ≤ Submodule.hnPolygon deg W (k : ℝ) :=
  mul_minimalArakelovSlope_le_hnPolygon_real W (Nat.cast_nonneg k) (Nat.cast_le.mpr hk)

/-- Integer-rank upper chord bound `hnPolygon deg W (k : ℝ) ≤ (k : ℝ) * maximalArakelovSlope`. -/
theorem hnPolygon_le_mul_maximalArakelovSlope_nat {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] (W : Submodule K V) {k : ℕ} (hk : k ≤ Module.finrank K W) :
    Submodule.hnPolygon deg W (k : ℝ) ≤ (k : ℝ) * Submodule.maximalArakelovSlope deg W :=
  Submodule.hnPolygon_le_mul_maximalArakelovSlope W (Nat.cast_nonneg k) (Nat.cast_le.mpr hk)

/-- Two-sided `hnPolygon` chord sandwich at integer ranks `k ≤ finrank K W`. -/
theorem hnPolygon_chord_sandwich {deg : Submodule K V → ℝ} [Submodule.IsArakelovDegree deg]
    (W : Submodule K V) {k : ℕ} (hk : k ≤ Module.finrank K W) :
    (k : ℝ) * Submodule.minimalArakelovSlope deg W ≤ Submodule.hnPolygon deg W (k : ℝ) ∧
      Submodule.hnPolygon deg W (k : ℝ) ≤ (k : ℝ) * Submodule.maximalArakelovSlope deg W :=
  ⟨mul_minimalArakelovSlope_le_hnPolygon W hk, hnPolygon_le_mul_maximalArakelovSlope_nat W hk⟩

/-- Upper-tangent deficit of `hnPolygon deg W k` bounded by `(k : ℝ) * slopeSpread deg W`. -/
theorem mul_maximal_sub_hnPolygon_le_mul_slopeSpread {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] (W : Submodule K V) {k : ℕ} (hk : k ≤ Module.finrank K W) :
    (k : ℝ) * Submodule.maximalArakelovSlope deg W - Submodule.hnPolygon deg W (k : ℝ) ≤ (k : ℝ) *
    slopeSpread deg W := by
  rw [slopeSpread_def, mul_sub]
  linarith [mul_minimalArakelovSlope_le_hnPolygon (deg := deg) W hk]

omit [FiniteDimensional K V] in
/-- Decomposition of `Submodule.bostFiltrationBound` into `minimalArakelovSlope + slopeSpread`. -/
theorem bostFiltrationBound_eq_minimal_add_slopeSpread (deg : Submodule K V → ℝ) (W : Submodule K
    V) {m : ℕ} (E : Fin (m + 1) → Submodule K V) (γ : Fin (m + 1) → ℝ) :
    Submodule.bostFiltrationBound deg W E γ = (∑ j : Fin m, γ j.castSucc * ((Module.finrank K (E
    j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ))) * (Submodule.minimalArakelovSlope deg W
    + slopeSpread deg W) := by
  rw [Submodule.bostFiltrationBound_def, slopeSpread_def]
  ring

/-- **Bost's Weighted Evaluation Slope Bound via `minimalArakelovSlope + slopeSpread`**: controls
any descending filtration `W = E 0 ≥ ⋯ ≥ E m = ⊥` with monotone weights `0 ≤ γ 0 ≤ ⋯ ≤ γ m` in
terms of the minimal quotient slope plus `slopeSpread`. -/
theorem bostWeightedSum_le_minimal_add_slopeSpread {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] {W : Submodule K V} {m : ℕ}
    {E : Fin (m + 1) → Submodule K V} (hanti : Antitone E) (h0 : E 0 = W)
    (hlast : E (Fin.last m) = ⊥) {γ : Fin (m + 1) → ℝ} (hγ0 : 0 ≤ γ 0) (hγ : Monotone γ) :
    γ 0 * deg W + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ) ≤
      (∑ j : Fin m, γ j.castSucc *
        ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ))) *
        (Submodule.minimalArakelovSlope deg W + slopeSpread deg W) := by
  rw [← bostFiltrationBound_eq_minimal_add_slopeSpread]
  exact Submodule.bostWeightedSum_le hanti h0 hlast hγ0 hγ

/-- **Bost Evaluation-Pullback Jet Bound via `minimalArakelovSlope + slopeSpread`**. -/
theorem bostSubspacePullback_weighted_le_minimal_add_slopeSpread {T : Type*} [AddCommGroup T]
    [Module K T] [FiniteDimensional K T] {deg : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree deg] {W : Submodule K V} {φ : V →ₗ[K] T}
    (hker : W ⊓ LinearMap.ker φ = ⊥) {m : ℕ} {F : Fin (m + 1) → Submodule K T} (hF : Antitone F)
    (hF0 : F 0 = ⊤) (hFlast : F (Fin.last m) = ⊥) {γ : Fin (m + 1) → ℝ} (hγ0 : 0 ≤ γ 0)
    (hγ : Monotone γ) :
    let E := Submodule.bostSubspacePullbackFiltration W φ F
    γ 0 * deg W + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ) ≤
      (∑ j : Fin m, γ j.castSucc *
        ((Module.finrank K (F j.castSucc) : ℝ) - (Module.finrank K (F j.succ) : ℝ))) *
        max (Submodule.minimalArakelovSlope deg W + slopeSpread deg W) 0 := by
  have hdecomp : Submodule.minimalArakelovSlope deg W + slopeSpread deg W =
      Submodule.maximalArakelovSlope deg W := by
    rw [slopeSpread_def]
    ring
  rw [hdecomp]
  exact Submodule.bostSubspacePullbackFiltration_weighted_le_max_zero hker hF hF0 hFlast hγ0 hγ
end FiniteDimensionalSlopeSpread
end GeneralSlopeSpread
section MorphismFiltrationControl
variable {K V₁ V₂ ι : Type*} [DivisionRing K]
  [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
/-- Slope-separation morphism vanishing (`maximalArakelovSlope < minimalArakelovSlope`). -/
theorem morphism_eq_bot_of_maximal_lt_minimal {deg₁ : Submodule K V₁ → ℝ}
    [Submodule.IsArakelovDegree deg₁] {deg₂ : Submodule K V₂ → ℝ}
    [Submodule.IsArakelovDegree deg₂] {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (φ : V₁ →ₗ[K] V₂) (hmap : W₁.map φ ≤ W₂)
    (hslope : W₁.map φ ≠ ⊥ →
      Submodule.quotientArakelovSlope deg₁ (W₁ ⊓ LinearMap.ker φ) W₁ ≤
        Submodule.arakelovSlope deg₂ (W₁.map φ))
    (hsep : Submodule.maximalArakelovSlope deg₂ W₂ < Submodule.minimalArakelovSlope deg₁ W₁) :
    W₁.map φ = ⊥ := Submodule.minimalArakelovSlope_eq_bot_of_lt φ hmap hslope hsep

/-- Slope-spread separation criterion: if `maximalArakelovSlope deg₂ W₂ < maximalArakelovSlope
deg₁ W₁ - slopeSpread deg₁ W₁`, every slope-compatible map `φ` vanishes on `W₁` (`W₁ ≤
LinearMap.ker φ`). -/
theorem morphism_le_ker_of_maximal_lt_maximal_sub_slopeSpread {deg₁ : Submodule K V₁ → ℝ}
    [Submodule.IsArakelovDegree deg₁] {deg₂ : Submodule K V₂ → ℝ}
    [Submodule.IsArakelovDegree deg₂] {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (φ : V₁ →ₗ[K] V₂) (hmap : W₁.map φ ≤ W₂)
    (hslope : W₁.map φ ≠ ⊥ →
      Submodule.quotientArakelovSlope deg₁ (W₁ ⊓ LinearMap.ker φ) W₁ ≤
        Submodule.arakelovSlope deg₂ (W₁.map φ))
    (hsep : Submodule.maximalArakelovSlope deg₂ W₂ <
      Submodule.maximalArakelovSlope deg₁ W₁ - slopeSpread deg₁ W₁) :
    W₁ ≤ LinearMap.ker φ := by
  have hmin : Submodule.maximalArakelovSlope deg₁ W₁ - slopeSpread deg₁ W₁ =
      Submodule.minimalArakelovSlope deg₁ W₁ := by
    rw [slopeSpread_def]
    ring
  rw [hmin] at hsep
  exact Submodule.minimalArakelovSlope_le_ker_of_lt φ hmap hslope hsep

/-- **Bost Restricted Pullback Collapse under Slope Separation**: whenever `maximalArakelovSlope
deg₂ W₂ < minimalArakelovSlope deg₁ W₁`, any slope-compatible evaluation map `φ` vanishes on
`W₁`, so `bostSubspacePullbackFiltration W₁ φ F i = W₁` at every filtration step. -/
theorem bostSubspacePullback_eq_left_of_maximal_lt_minimal {deg₁ : Submodule K V₁ → ℝ}
    [Submodule.IsArakelovDegree deg₁] {deg₂ : Submodule K V₂ → ℝ}
    [Submodule.IsArakelovDegree deg₂] {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (φ : V₁ →ₗ[K] V₂) (hmap : W₁.map φ ≤ W₂)
    (hslope : W₁.map φ ≠ ⊥ →
      Submodule.quotientArakelovSlope deg₁ (W₁ ⊓ LinearMap.ker φ) W₁ ≤
        Submodule.arakelovSlope deg₂ (W₁.map φ))
    (hsep : Submodule.maximalArakelovSlope deg₂ W₂ < Submodule.minimalArakelovSlope deg₁ W₁)
    (F : ι → Submodule K V₂) (i : ι) :
    Submodule.bostSubspacePullbackFiltration W₁ φ F i = W₁ := by
  have hker : W₁ ≤ LinearMap.ker φ :=
    Submodule.minimalArakelovSlope_le_ker_of_lt φ hmap hslope hsep
  rw [Submodule.bostSubspacePullbackFiltration_def, inf_eq_left]
  intro v hv
  rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hker hv)]
  exact (F i).zero_mem

/-- Ambient `W₁ = ⊤` Bost pullback collapse under strict slope separation. -/
theorem bostPullback_eq_top_of_maximal_lt_minimal {deg₁ : Submodule K V₁ → ℝ}
    [Submodule.IsArakelovDegree deg₁] {deg₂ : Submodule K V₂ → ℝ}
    [Submodule.IsArakelovDegree deg₂] {W₂ : Submodule K V₂}
    (φ : V₁ →ₗ[K] V₂) (hmap : (⊤ : Submodule K V₁).map φ ≤ W₂)
    (hslope : (⊤ : Submodule K V₁).map φ ≠ ⊥ →
      Submodule.quotientArakelovSlope deg₁ (⊤ ⊓ LinearMap.ker φ) ⊤ ≤
        Submodule.arakelovSlope deg₂ ((⊤ : Submodule K V₁).map φ))
    (hsep : Submodule.maximalArakelovSlope deg₂ W₂ < Submodule.minimalArakelovSlope deg₁ ⊤)
    (F : ι → Submodule K V₂) (i : ι) :
    Submodule.bostPullbackFiltration φ F i = ⊤ := by
  have h := bostSubspacePullback_eq_left_of_maximal_lt_minimal φ hmap hslope hsep F i
  rwa [Submodule.bostSubspacePullbackFiltration_top_left] at h
end MorphismFiltrationControl
section RatFinTwoSlopeSpreadWitnesses
/-- Concrete producer 1 for `slopeSpread`: untwisted adelic bundle over `ℚ²` has spread `0`. -/
theorem slopeSpread_adelicTwistDegree_refl_rat_fin_two : slopeSpread (Submodule.adelicTwistDegree
    (LinearEquiv.refl ℚ (Fin 2 → ℚ))) ⊤ = 0 := by
  rw [slopeSpread_eq_arakelovSlopeGap]
  exact Submodule.arakelovSlopeGap_adelicTwistDegree_refl_rat_fin_two.1

/-- Concrete producer 2 for `slopeSpread`: rank-shifted adelic bundle over `ℚ²` has spread `0`. -/
theorem slopeSpread_rankShift_adelicTwistDegree_rat_fin_two (c : ℝ) : slopeSpread
    (Submodule.rankShiftDegree (Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) c) ⊤
    = 0 := by
  rw [slopeSpread_rankShiftDegree, slopeSpread_adelicTwistDegree_refl_rat_fin_two]

/-- Concrete producer 3 for `slopeSpread`: boosted adelic bundle over `ℚ²` has spread `1`. -/
theorem slopeSpread_subspaceBoostDegree_rat_fin_two :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let d := Submodule.subspaceBoostDegree
      (Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
    slopeSpread d ⊤ = 1 ∧ 0 < slopeSpread d ⊤ := by
  dsimp only
  rw [slopeSpread_eq_arakelovSlopeGap]
  exact Submodule.arakelovSlopeGap_subspaceBoostDegree_rat_fin_two
end RatFinTwoSlopeSpreadWitnesses
end BostHarderNarasimhanSynthesis

/-! ### 4. Successive-Minima Concave Polygon and Asymptotic Rank-Slope Bridge -/

section SuccessiveMinimaPolygonSynthesis
section PolygonStructureAndConcavity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The *archimedean successive-minima Harder–Narasimhan polygon* $P_{L, B}(k) := \sum_{i < k}
\nu_i(L, B)$ of a $\mathbb{Z}$-submodule $L \subseteq E$ and a convex body $B :
\mathrm{ConvexBody}(E)$ at integer rank $k \in \mathbb{N}$. -/
noncomputable def minimaPolygon (L : Submodule ℤ E) (B : ConvexBody E) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < k),
    ZLattice.arakelovLogMin L B i

/-- Definitional unfolding of `minimaPolygon L B k`. -/
theorem minimaPolygon_def (L : Submodule ℤ E) (B : ConvexBody E) (k : ℕ) :
    minimaPolygon L B k =
      ∑ i ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < k),
        ZLattice.arakelovLogMin L B i := rfl

/-- At rank $0$, `minimaPolygon L B 0 = 0`. -/
@[simp] theorem minimaPolygon_zero (L : Submodule ℤ E) (B : ConvexBody E) : minimaPolygon L B 0 =
    0 := by
  rw [minimaPolygon_def]
  have hempty : Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < 0) = ∅ := by
    ext j
    simp
  rw [hempty, Finset.sum_empty]

/-- Step recurrence `minimaPolygon L B (k + 1) = minimaPolygon L B k + arakelovLogMin`. -/
theorem minimaPolygon_succ_of_lt {k : ℕ} (hk : k < Module.finrank ℝ E) (L : Submodule ℤ E) (B :
    ConvexBody E) : minimaPolygon L B (k + 1) = minimaPolygon L B k + ZLattice.arakelovLogMin L B
    ⟨k, hk⟩ := by
  rw [minimaPolygon_def, minimaPolygon_def]
  set s₀ : Finset (Fin (Module.finrank ℝ E)) :=
    Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < k)
  have hins : Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < k + 1) =
      insert (⟨k, hk⟩ : Fin (Module.finrank ℝ E)) s₀ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, s₀]
    omega
  have hnot_mem : (⟨k, hk⟩ : Fin (Module.finrank ℝ E)) ∉ s₀ := by
    simp [s₀]
  rw [hins, Finset.sum_insert hnot_mem, add_comm]

/-- At rank $1$, `minimaPolygon L B 1` equals the top logarithmic minimum `ν_0`. -/
theorem minimaPolygon_one (hn : 0 < Module.finrank ℝ E) (L : Submodule ℤ E) (B : ConvexBody E) :
    minimaPolygon L B 1 = ZLattice.arakelovLogMin L B ⟨0, hn⟩ := by
  rw [minimaPolygon_succ_of_lt hn L B, minimaPolygon_zero, zero_add]

/-- Above `finrank ℝ E`, `minimaPolygon L B k` stabilizes at `ZLattice.arakelovLogMinSum L B`. -/
theorem minimaPolygon_eq_of_ge {k : ℕ} (hk : Module.finrank ℝ E ≤ k) (L : Submodule ℤ E) (B :
    ConvexBody E) : minimaPolygon L B k = ZLattice.arakelovLogMinSum L B := by
  rw [minimaPolygon_def, ZLattice.arakelovLogMinSum_def]
  have hall : Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < k) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.lt_of_lt_of_le j.isLt hk
  rw [hall]

/-- Terminal vertex identity: `minimaPolygon L B (finrank ℝ E) = arakelovLogMinSum L B`. -/
@[simp] theorem minimaPolygon_finrank_eq_sum (L : Submodule ℤ E) (B : ConvexBody E) :
    minimaPolygon L B (Module.finrank ℝ E) = ZLattice.arakelovLogMinSum L B :=
  minimaPolygon_eq_of_ge le_rfl L B

private lemma card_filter_val_lt {r k : ℕ} (hk : k ≤ r) : (Finset.univ.filter (fun j : Fin r ↦ j.1
    < k)).card = k := by
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun j : Fin r ↦ j.1 < 0) = ∅ := by
      ext j
      simp
    rw [hempty, Finset.card_empty]
  | succ m ih =>
    have hm_lt : m < r := Nat.lt_of_succ_le hk
    have hins : Finset.univ.filter (fun j : Fin r ↦ j.1 < m + 1) =
        insert (⟨m, hm_lt⟩ : Fin r) (Finset.univ.filter (fun j : Fin r ↦ j.1 < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m, hm_lt⟩ : Fin r) ∉ Finset.univ.filter (fun j : Fin r ↦ j.1 < m) := by simp
    rw [hins, Finset.card_insert_of_notMem hnot, ih hm_lt.le]

/-- Dilation equivariance `minimaPolygon L (c • B) k = minimaPolygon L B k + k * log c`. -/
theorem minimaPolygon_smul_body (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {B :
    ConvexBody E} (hB : (0 : E) ∈ interior (B : Set E)) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≤
    Module.finrank ℝ E) : minimaPolygon L (c • B) k = minimaPolygon L B k + (k : ℝ) * Real.log c
    := by
  rw [minimaPolygon_def, minimaPolygon_def]
  set s := Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < k)
  have hcongr : ∑ i ∈ s, ZLattice.arakelovLogMin L (c • B) i =
      ∑ i ∈ s, (ZLattice.arakelovLogMin L B i + Real.log c) :=
    Finset.sum_congr rfl fun i _ ↦ ZLattice.arakelovLogMin_smul_body L hB hc i
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, card_filter_val_lt hk, nsmul_eq_mul]

/-- Discrete concavity of `minimaPolygon` across interior vertices `k + 2 ≤ finrank ℝ E`. -/
theorem minimaPolygon_concave_of_add_two_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ
    L] {B : ConvexBody E} (hB : (0 : E) ∈ interior (B : Set E)) {k : ℕ} (hk : k + 2 ≤
    Module.finrank ℝ E) : minimaPolygon L B k + minimaPolygon L B (k + 2) ≤ 2 * minimaPolygon L B
    (k + 1) := by
  have hk0 : k < Module.finrank ℝ E := by omega
  have hk1 : k + 1 < Module.finrank ℝ E := by omega
  rw [minimaPolygon_succ_of_lt hk1 L B, minimaPolygon_succ_of_lt hk0 L B]
  have hanti : ZLattice.arakelovLogMin L B ⟨k + 1, hk1⟩ ≤ ZLattice.arakelovLogMin L B ⟨k, hk0⟩ :=
    ZLattice.arakelovLogMin_antitone L hB (Fin.mk_le_mk.mpr (Nat.le_succ k))
  linarith

/-- When the last logarithmic minimum is nonnegative (`0 ≤ ν_{r - 1}`), discrete concavity
`minimaPolygon L B k + minimaPolygon L B (k + 2) ≤ 2 * minimaPolygon L B (k + 1)` holds for *all*
$k \in \mathbb{N}$. -/
theorem minimaPolygon_concave_of_last_nonneg (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice
    ℝ L] {B : ConvexBody E} (hB : (0 : E) ∈ interior (B : Set E)) (hn : 0 < Module.finrank ℝ E)
    (hlast : 0 ≤ ZLattice.arakelovLogMin L B ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩)
    (k : ℕ) : minimaPolygon L B k + minimaPolygon L B (k + 2) ≤ 2 * minimaPolygon L B (k + 1) :=
    by
  by_cases hk2 : k + 2 ≤ Module.finrank ℝ E
  · exact minimaPolygon_concave_of_add_two_le L hB hk2
  · by_cases hk1 : k + 1 = Module.finrank ℝ E
    · have hk_lt : k < Module.finrank ℝ E := by omega
      have hge2 : Module.finrank ℝ E ≤ k + 2 := by omega
      have hidx : (⟨k, hk_lt⟩ : Fin (Module.finrank ℝ E)) =
          ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        ext
        dsimp only
        omega
      have hp1 : minimaPolygon L B (k + 1) = ZLattice.arakelovLogMinSum L B := by
        rw [hk1, minimaPolygon_finrank_eq_sum]
      have hp0 : ZLattice.arakelovLogMinSum L B = minimaPolygon L B k +
          ZLattice.arakelovLogMin L B ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        rw [← hp1, minimaPolygon_succ_of_lt hk_lt L B, hidx]
      rw [minimaPolygon_eq_of_ge hge2 L B, hp1]
      linarith
    · have hge0 : Module.finrank ℝ E ≤ k := by omega
      have hge1 : Module.finrank ℝ E ≤ k + 1 := by omega
      have hge2 : Module.finrank ℝ E ≤ k + 2 := by omega
      rw [minimaPolygon_eq_of_ge hge0 L B, minimaPolygon_eq_of_ge hge1 L B,
        minimaPolygon_eq_of_ge hge2 L B]
      linarith

/-- Lower tangent bound `(k : ℝ) * ν_{r - 1} ≤ minimaPolygon L B k` for `k ≤ finrank ℝ E`. -/
theorem mul_last_le_minimaPolygon (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {B :
    ConvexBody E} (hB : (0 : E) ∈ interior (B : Set E)) (hn : 0 < Module.finrank ℝ E) {k : ℕ} (hk
    : k ≤ Module.finrank ℝ E) : (k : ℝ) * ZLattice.arakelovLogMin L B ⟨Module.finrank ℝ E - 1,
    Nat.sub_lt hn zero_lt_one⟩ ≤ minimaPolygon L B k := by
  rw [minimaPolygon_def]
  set s := Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < k)
  calc
    (k : ℝ) * ZLattice.arakelovLogMin L B ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ =
        ∑ _i ∈ s,
          ZLattice.arakelovLogMin L B ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ := by
      rw [Finset.sum_const, card_filter_val_lt hk, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, ZLattice.arakelovLogMin L B i :=
      Finset.sum_le_sum fun i _ ↦
        ZLattice.arakelovLogMin_antitone L hB (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))

/-- Upper tangent bound `minimaPolygon L B k ≤ (k : ℝ) * ν_0` for `k ≤ finrank ℝ E`. -/
theorem minimaPolygon_le_mul_first (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {B :
    ConvexBody E} (hB : (0 : E) ∈ interior (B : Set E)) (hn : 0 < Module.finrank ℝ E) {k : ℕ} (hk
    : k ≤ Module.finrank ℝ E) : minimaPolygon L B k ≤ (k : ℝ) * ZLattice.arakelovLogMin L B ⟨0,
    hn⟩ := by
  rw [minimaPolygon_def]
  set s := Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < k)
  calc
    ∑ i ∈ s, ZLattice.arakelovLogMin L B i ≤
        ∑ _i ∈ s, ZLattice.arakelovLogMin L B ⟨0, hn⟩ :=
      Finset.sum_le_sum fun i _ ↦
        ZLattice.arakelovLogMin_antitone L hB (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
    _ = (k : ℝ) * ZLattice.arakelovLogMin L B ⟨0, hn⟩ := by
      rw [Finset.sum_const, card_filter_val_lt hk, nsmul_eq_mul]

/-- Secant chord inequality `(k : ℝ) * arakelovLogMinAvg L B ≤ minimaPolygon L B k`. -/
theorem mul_arakelovLogMinAvg_le_minimaPolygon (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {B : ConvexBody E} (hB : (0 : E) ∈ interior (B : Set E)) (hn : 0 <
    Module.finrank ℝ E) {k : ℕ} (hk : k ≤ Module.finrank ℝ E) : (k : ℝ) *
    ZLattice.arakelovLogMinAvg L B ≤ minimaPolygon L B k := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [minimaPolygon_finrank_eq_sum, ZLattice.arakelovLogMinAvg_def,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  · set r := Module.finrank ℝ E
    set s := Finset.univ.filter (fun j : Fin r ↦ j.1 < k)
    set sc := Finset.univ.filter (fun j : Fin r ↦ ¬ j.1 < k)
    set μ := ZLattice.arakelovLogMin L B ⟨k, hk_lt⟩
    have hs_ge : (k : ℝ) * μ ≤ ∑ i ∈ s, ZLattice.arakelovLogMin L B i := by
      calc
        (k : ℝ) * μ = ∑ _i ∈ s, μ := by
          rw [Finset.sum_const, card_filter_val_lt hk, nsmul_eq_mul]
        _ ≤ ∑ i ∈ s, ZLattice.arakelovLogMin L B i :=
          Finset.sum_le_sum fun i hi ↦ ZLattice.arakelovLogMin_antitone L hB
            (Fin.mk_le_mk.mpr (Nat.le_of_lt (Finset.mem_filter.mp hi).2))
    have hsc_card : sc.card = r - k := by
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin r ↦ j.1 < k) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
      have hs_c : s.card = k := card_filter_val_lt hk
      dsimp only [s, sc] at hs_c htot ⊢
      omega
    have hsc_le : ∑ i ∈ sc, ZLattice.arakelovLogMin L B i ≤ ((r - k : ℕ) : ℝ) * μ := by
      calc
        ∑ i ∈ sc, ZLattice.arakelovLogMin L B i ≤ ∑ _i ∈ sc, μ :=
          Finset.sum_le_sum fun i hi ↦ ZLattice.arakelovLogMin_antitone L hB
            (Fin.mk_le_mk.mpr (Nat.not_lt.mp (Finset.mem_filter.mp hi).2))
        _ = ((r - k : ℕ) : ℝ) * μ := by
          rw [Finset.sum_const, hsc_card, nsmul_eq_mul]
    have hsplit : ZLattice.arakelovLogMinSum L B =
        (∑ i ∈ s, ZLattice.arakelovLogMin L B i) + ∑ i ∈ sc, ZLattice.arakelovLogMin L B i := by
      rw [ZLattice.arakelovLogMinSum_def]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ j.1 < k) _).symm
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hn
    have hrk_nn : (0 : ℝ) ≤ ((r - k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hcast_rk : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub hk
    rw [ZLattice.arakelovLogMinAvg_def, ← mul_div_assoc, div_le_iff₀ hr_pos, minimaPolygon_def]
    have h1 := mul_le_mul_of_nonneg_left hs_ge hrk_nn
    have h2 := mul_le_mul_of_nonneg_left hsc_le hk_nn
    rw [hcast_rk] at h1 h2
    nlinarith [hsplit]
end PolygonStructureAndConcavity
section MinkowskiAndExponentialDilationBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Minkowski Second-Theorem Endpoint Sandwich for `minimaPolygon`**: at the full rank `k =
finrank ℝ E`, `minimaPolygon L B (finrank ℝ E)` is sandwiched within `[0, log (r!)]` of `-log
(covolume L μ) + log (μ B) - r log 2`. -/
theorem minimaPolygon_finrank_minkowski_bounds [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] {B : ConvexBody E}
    (hB : (0 : E) ∈ interior (B : Set E)) (hsymm : ∀ x ∈ B, -x ∈ B) :
    -Real.log (ZLattice.covolume L μ) + Real.log (μ B).toReal -
        (Module.finrank ℝ E : ℝ) * Real.log 2 ≤ minimaPolygon L B (Module.finrank ℝ E) ∧
      minimaPolygon L B (Module.finrank ℝ E) ≤
        -Real.log (ZLattice.covolume L μ) + Real.log (μ B).toReal -
          (Module.finrank ℝ E : ℝ) * Real.log 2 +
          Real.log (Nat.factorial (Module.finrank ℝ E)) := by
  rw [minimaPolygon_finrank_eq_sum]
  exact ZLattice.arakelovLogMinSum_minkowski_bounds L μ hB hsymm

/-- Legendre–Fenchel lower bound `(k : ℝ) * t + minimaPolygon L B k ≤ ∑ i, max 0 (t + ν_i)`. -/
theorem mul_add_minimaPolygon_le_pos_part_sum (L : Submodule ℤ E) (B : ConvexBody E) {k : ℕ} (hk :
    k ≤ Module.finrank ℝ E) (t : ℝ) : (k : ℝ) * t + minimaPolygon L B k ≤ ∑ i : Fin
    (Module.finrank ℝ E), max 0 (t + ZLattice.arakelovLogMin L B i) := by
  set s := Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ j.1 < k)
  have hlhs : (k : ℝ) * t + minimaPolygon L B k =
      ∑ i ∈ s, (t + ZLattice.arakelovLogMin L B i) := by
    rw [minimaPolygon_def, Finset.sum_add_distrib, Finset.sum_const, card_filter_val_lt hk,
      nsmul_eq_mul]
  rw [hlhs]
  calc
    ∑ i ∈ s, (t + ZLattice.arakelovLogMin L B i) ≤
        ∑ i ∈ s, max 0 (t + ZLattice.arakelovLogMin L B i) :=
      Finset.sum_le_sum fun i _ ↦ le_max_right 0 _
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), max 0 (t + ZLattice.arakelovLogMin L B i) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_left 0 _

private lemma filter_downward_closed_eq_lt_card {r : ℕ} {P : Fin r → Prop} [DecidablePred P]
    (hdown : ∀ ⦃i j : Fin r⦄, i ≤ j → P j → P i) : Finset.univ.filter P = Finset.univ.filter (fun
    i : Fin r ↦ i.1 < (Finset.univ.filter P).card) := by
  set S := Finset.univ.filter P
  set T := Finset.univ.filter (fun i : Fin r ↦ i.1 < S.card)
  have hS_le : S.card ≤ r := (Finset.card_le_univ S).trans_eq (Fintype.card_fin r)
  have hT_card : T.card = S.card := card_filter_val_lt hS_le
  refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) hT_card.le
  have hjP : P j := (Finset.mem_filter.mp hj).2
  let Ij := Finset.univ.filter (fun i : Fin r ↦ i.1 < j.1 + 1)
  have hIj_sub : Ij ⊆ S := fun i hi ↦ by
    have hij : i ≤ j := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdown hij hjP⟩
  have hIj_card : Ij.card = j.1 + 1 := card_filter_val_lt (Nat.succ_le_of_lt j.isLt)
  have hj_lt : j.1 < S.card := by
    have hle := Finset.card_le_card hIj_sub
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩

/-- **Exact Legendre–Fenchel Attainment for Henk's Positive-Part Sum**: for all $t \in
\mathbb{R}$, there exists an active rank `0 ≤ k ≤ finrank ℝ E` such that `∑ i, max 0 (t +
arakelovLogMin L B i) = (k : ℝ) * t + minimaPolygon L B k`. -/
theorem exists_le_finrank_pos_part_sum_eq_minimaPolygon (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {B : ConvexBody E} (hB : (0 : E) ∈ interior (B : Set E)) (t : ℝ) : ∃ k : ℕ, k
    ≤ Module.finrank ℝ E ∧ (∑ i : Fin (Module.finrank ℝ E), max 0 (t + ZLattice.arakelovLogMin L B
    i)) = (k : ℝ) * t + minimaPolygon L B k := by
  classical
  let P : Fin (Module.finrank ℝ E) → Prop := fun i ↦ 0 ≤ t + ZLattice.arakelovLogMin L B i
  have hdown : ∀ ⦃i j : Fin (Module.finrank ℝ E)⦄, i ≤ j → P j → P i := by
    intro i j hij hj
    dsimp only [P] at hj ⊢
    have hanti := ZLattice.arakelovLogMin_antitone L hB hij
    linarith
  let S := Finset.univ.filter P
  have hk_le : S.card ≤ Module.finrank ℝ E := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  refine ⟨S.card, hk_le, ?_⟩
  have hS_eq : S = Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ i.1 < S.card) :=
    filter_downward_closed_eq_lt_card hdown
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ P
    (fun i : Fin (Module.finrank ℝ E) ↦ max 0 (t + ZLattice.arakelovLogMin L B i))).symm
  have hpos_sum : ∑ i ∈ S, max 0 (t + ZLattice.arakelovLogMin L B i) =
      (S.card : ℝ) * t + minimaPolygon L B S.card := by
    have hc : ∑ i ∈ S, max 0 (t + ZLattice.arakelovLogMin L B i) =
        ∑ i ∈ S, (t + ZLattice.arakelovLogMin L B i) :=
      Finset.sum_congr rfl fun i hi ↦ max_eq_right (Finset.mem_filter.mp hi).2
    rw [hc, hS_eq, Finset.sum_add_distrib, Finset.sum_const, card_filter_val_lt hk_le, nsmul_eq_mul,
      ← minimaPolygon_def]
  have hneg_sum : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ P i),
      max 0 (t + ZLattice.arakelovLogMin L B i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ max_eq_left (le_of_not_ge (Finset.mem_filter.mp hi).2)
  rw [hsplit, hpos_sum, hneg_sum, add_zero]

/-- Lower bound on `log #(L ∩ exp t • B)` from `(k : ℝ) * t + minimaPolygon L B k`. -/
theorem minimaPolygon_le_log_ncard_exp_smul_add (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {B : ConvexBody E} (hB : (0 : E) ∈ interior (B : Set E)) (hsymm : ∀ x ∈ B, -x
    ∈ B) {k : ℕ} (hk : k ≤ Module.finrank ℝ E) (t : ℝ) : (k : ℝ) * t + minimaPolygon L B k -
    (Module.finrank ℝ E : ℝ) * Real.log (max 1 (Module.finrank ℝ E : ℝ)) ≤ Real.log (((L : Set E)
    ∩ Real.exp t • (B : Set E)).ncard : ℝ) := by
  have hlo := (ZLattice.arakelovLogMin_log_ncard_exp_smul_pos_part_bounds L hB hsymm t).1
  have hpoly := mul_add_minimaPolygon_le_pos_part_sum L B hk t
  linarith

/-- Discrete tensor-power dilation limit `m⁻¹ * log #(L ∩ exp (m * d) • B) → r * d`. -/
theorem tendsto_log_ncard_exp_nsmul_div_atTop (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {B : ConvexBody E} (hB : (0 : E) ∈ interior (B : Set E))
    (hsymm : ∀ x ∈ B, -x ∈ B) {d : ℝ} (hd : 0 < d) :
    Tendsto
      (fun m : ℕ ↦
        Real.log (((L : Set E) ∩ Real.exp ((m : ℝ) * d) • (B : Set E)).ncard : ℝ) / (m : ℝ))
      atTop (𝓝 ((Module.finrank ℝ E : ℝ) * d)) := by
  have hscale : Tendsto (fun m : ℕ ↦ (m : ℝ) * d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  have hbase :=
    (ZLattice.arakelovLogMin_tendsto_log_ncard_exp_smul_div_atTop L hB hsymm).comp hscale
  have hmul := hbase.mul_const d
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  dsimp only [Function.comp_def]
  field_simp [hm_ne, hd.ne']
end MinkowskiAndExponentialDilationBridge
section PlanarMinimaPolygonWitnesses
/-- Concrete producer 1 for `minimaPolygon`: vanishing on `(ℤ², [-1, 1]²)` at all `k`. -/
@[simp] theorem minimaPolygon_stdBox2_eq_zero (k : ℕ) : minimaPolygon
    ZLattice.arakelovLogMinStdLattice2 ZLattice.arakelovLogMinStdBox2 k = 0 := by
  rw [minimaPolygon_def]
  exact Finset.sum_eq_zero fun i _ ↦ ZLattice.arakelovLogMin_stdBox2_eq_zero i

/-- Exact attainment of Minkowski's lower endpoint by `minimaPolygon` on `(ℤ², [-1, 1]²)`. -/
theorem minimaPolygon_stdBox2_attains_minkowski_lower : minimaPolygon
    ZLattice.arakelovLogMinStdLattice2 ZLattice.arakelovLogMinStdBox2 (Module.finrank ℝ (Fin 2 →
    ℝ)) = -Real.log (ZLattice.covolume ZLattice.arakelovLogMinStdLattice2 volume) + Real.log
    (volume (ZLattice.arakelovLogMinStdBox2 : Set (Fin 2 → ℝ))).toReal - (Module.finrank ℝ (Fin 2
    → ℝ) : ℝ) * Real.log 2 := by
  rw [minimaPolygon_finrank_eq_sum]
  exact ZLattice.arakelovLogMinSum_stdBox2_attains_minkowski_lower

/-- Concrete producer 2 for `minimaPolygon`: vanishing on `(ℤ², ℓ¹-ball)` at all `k`. -/
@[simp] theorem minimaPolygon_stdCross2_eq_zero (k : ℕ) : minimaPolygon
    ZLattice.arakelovLogMinStdLattice2 ZLattice.arakelovLogMinStdCross2 k = 0 := by
  rw [minimaPolygon_def]
  exact Finset.sum_eq_zero fun i _ ↦ ZLattice.arakelovLogMin_stdCross2_eq_zero i

/-- Exact attainment of Minkowski's upper endpoint by `minimaPolygon` on `(ℤ², ℓ¹-ball)`. -/
theorem minimaPolygon_stdCross2_attains_minkowski_upper :
    minimaPolygon ZLattice.arakelovLogMinStdLattice2 ZLattice.arakelovLogMinStdCross2
        (Module.finrank ℝ (Fin 2 → ℝ)) =
      -Real.log (ZLattice.covolume ZLattice.arakelovLogMinStdLattice2 volume) +
        Real.log (volume (ZLattice.arakelovLogMinStdCross2 : Set (Fin 2 → ℝ))).toReal -
        (Module.finrank ℝ (Fin 2 → ℝ) : ℝ) * Real.log 2 +
        Real.log (Nat.factorial (Module.finrank ℝ (Fin 2 → ℝ))) := by
  rw [minimaPolygon_finrank_eq_sum]
  exact ZLattice.arakelovLogMinSum_stdCross2_attains_minkowski_upper

/-- Concrete producer 3 for `minimaPolygon`: values `d` and `2 * d` on `exp d • [-1, 1]²`. -/
theorem minimaPolygon_exp_smul_stdBox2_eval (d : ℝ) : minimaPolygon
    ZLattice.arakelovLogMinStdLattice2 (Real.exp d • ZLattice.arakelovLogMinStdBox2) 1 = d ∧
    minimaPolygon ZLattice.arakelovLogMinStdLattice2 (Real.exp d • ZLattice.arakelovLogMinStdBox2)
    2 = 2 * d := by
  have hint : (0 : Fin 2 → ℝ) ∈ interior (ZLattice.arakelovLogMinStdBox2 : Set (Fin 2 → ℝ)) := by
    rw [ZLattice.arakelovLogMinStdBox2_coe_eq_pi_Icc, mem_interior]
    refine ⟨Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (-1 : ℝ) 1,
      Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self,
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo,
      fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  have h1 : 1 ≤ Module.finrank ℝ (Fin 2 → ℝ) := by omega
  have h2 : 2 ≤ Module.finrank ℝ (Fin 2 → ℝ) := by omega
  rw [minimaPolygon_smul_body ZLattice.arakelovLogMinStdLattice2 hint (Real.exp_pos d) h1,
    minimaPolygon_smul_body ZLattice.arakelovLogMinStdLattice2 hint (Real.exp_pos d) h2,
    minimaPolygon_stdBox2_eq_zero, minimaPolygon_stdBox2_eq_zero, Real.log_exp]
  norm_num
end PlanarMinimaPolygonWitnesses
end SuccessiveMinimaPolygonSynthesis

/-! ### 5. Split Sheaf Arithmetic Volume and Euclidean Polygon Bridge -/

section SplitSheafVolumeAndEuclideanPolygonBridge

/-- **Split Sheaf Gillet–Soulé Decomposition**: for any split Hermitian vector sheaf
`E = (D_i)_{i < r}` over a number field `K`, its discrete global small-section invariant
`HermitianEuclideanLattice.splitSectionH0 E` equals `∑ i, (E.lineSummands i).gilletSouleH0`. -/
theorem splitSectionH0_eq_sum_gilletSouleH0 {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (E : NumberField.HermitianSplitSheaf K r) :
    HermitianEuclideanLattice.splitSectionH0 E =
      ∑ i : Fin r, (E.lineSummands i).gilletSouleH0 := by
  have hne : ∀ i : Fin r, (Nat.card (E.lineSummands i).globalSections : ℝ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr
      (Nat.pos_iff_ne_zero.mp (E.lineSummands i).one_le_natCard_globalSections)
  rw [HermitianEuclideanLattice.splitSectionH0_def, E.natCard_globalSections, Nat.cast_prod,
    Real.log_prod fun i _ ↦ hne i]
  exact Finset.sum_congr rfl fun i _ ↦ (E.lineSummands i).gilletSouleH0_def.symm

/-- **Higher-Rank Split Arithmetic Volume Asymptotic**: for any split Hermitian vector sheaf
`E = (D_i)_{i < r}` over `K`, `m⁻¹ * splitSectionH0 ⟨fun i ↦ m • D_i⟩` converges as `m → ∞` to
`∑ i, (E.lineSummands i).arakelovVol`. -/
theorem tendsto_splitSectionH0_nsmul_div_sum_arakelovVol {K : Type*} [Field K] [NumberField K]
    {r : ℕ} (E : NumberField.HermitianSplitSheaf K r) :
    Tendsto
      (fun m : ℕ ↦
        HermitianEuclideanLattice.splitSectionH0
          (⟨fun i ↦ m • E.lineSummands i⟩ : NumberField.HermitianSplitSheaf K r) / (m : ℝ))
      atTop (𝓝 (∑ i : Fin r, (E.lineSummands i).arakelovVol)) := by
  have hsum : ∀ s : Finset (Fin r),
      Tendsto (fun m : ℕ ↦ ∑ i ∈ s, (m • E.lineSummands i).gilletSouleH0 / (m : ℝ))
        atTop (𝓝 (∑ i ∈ s, (E.lineSummands i).arakelovVol)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using
        (tendsto_gilletSouleH0_nsmul_div_arakelovVol (E.lineSummands a)).add ih
  refine (hsum Finset.univ).congr fun m ↦ ?_
  rw [splitSectionH0_eq_sum_gilletSouleH0, Finset.sum_div]

/-- **Hilbert–Samuel Volume Formula for Split Slope-Semistable Sheaves**: if `E` is split
slope-semistable with `0 ≤ E.arakelovSlope`, then `m⁻¹ * splitSectionH0 ⟨fun i ↦ m • D_i⟩`
converges to `E.arakelovDegree`. -/
theorem tendsto_splitSectionH0_nsmul_div_of_isSplitSemistable {K : Type*} [Field K]
    [NumberField K] {r : ℕ} {E : NumberField.HermitianSplitSheaf K r}
    (hss : E.IsSplitSemistable) (hμ : 0 ≤ E.arakelovSlope) :
    Tendsto
      (fun m : ℕ ↦
        HermitianEuclideanLattice.splitSectionH0
          (⟨fun i ↦ m • E.lineSummands i⟩ : NumberField.HermitianSplitSheaf K r) / (m : ℝ))
      atTop (𝓝 E.arakelovDegree) := by
  have hall := (NumberField.HermitianSplitSheaf.isSplitSemistable_iff_degree_eq_arakelovSlope E).mp
    hss
  have hvol : (∑ i : Fin r, (E.lineSummands i).arakelovVol) = E.arakelovDegree := by
    have hterm : ∀ i : Fin r, (E.lineSummands i).arakelovVol = (E.lineSummands i).degree :=
      fun i ↦ ArakelovDivisor.arakelovVol_eq_degree_of_nonneg (hall i ▸ hμ)
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    rfl
  simpa only [hvol] using tendsto_splitSectionH0_nsmul_div_sum_arakelovVol E

/-- **Semistability Sharpness for Higher-Rank Arithmetic Volume over `ℚ`**: on the balanced
unstable sheaf `unstableBalancedRatBundle` (of overall Arakelov degree `0`), the normalized
tensor-power section count converges to `1 > 0`, while `ratMetricDivisor (Real.log 2)` is a
second closed ground witness of `IsArakelovBig`. -/
theorem tendsto_splitSectionH0_unstableBalancedRatBundle_nsmul_div :
    NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.arakelovDegree = 0 ∧
      Tendsto
        (fun m : ℕ ↦
          HermitianEuclideanLattice.splitSectionH0
            (⟨fun i ↦ m • NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.lineSummands i⟩
              : NumberField.HermitianSplitSheaf ℚ 2) / (m : ℝ))
        atTop (𝓝 1) ∧
      (ratMetricDivisor (Real.log 2)).IsArakelovBig := by
  have hsum :
      (∑ i : Fin 2,
        (NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.lineSummands i).arakelovVol) =
        1 := by
    rw [Fin.sum_univ_two]
    have h0 : NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.lineSummands 0 =
        ratMetricDivisor 1 := rfl
    have h1 : NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.lineSummands 1 =
        ratMetricDivisor (-1) := by
      change -(ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (1 : ℝ)) = ratMetricDivisor (-1)
      exact (ratMetricDivisor_neg 1).symm
    rw [h0, h1, ratMetricDivisor_arakelovVol, ratMetricDivisor_arakelovVol]
    norm_num
  refine ⟨NumberField.HermitianSplitSheaf.arakelovDegree_unstableBalancedRatBundle, ?_, ?_⟩
  · simpa only [hsum] using tendsto_splitSectionH0_nsmul_div_sum_arakelovVol
      NumberField.HermitianSplitSheaf.unstableBalancedRatBundle
  · rw [ratMetricDivisor_isArakelovBig_iff]
    exact Real.log_pos one_lt_two

/-- **Euclidean Arakelov Degree Sandwich for `minimaPolygon` and `euclideanThetaH0`**: unifies
Minkowski's second-theorem endpoint bounds on `minimaPolygon L B (finrank ℝ E)` with
`ZLattice.eucArakelovDegree L` and `HermitianEuclideanLattice.euclideanThetaH0 L`. -/
theorem minimaPolygon_finrank_eucArakelovDegree_and_thetaH0_bounds {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {B : ConvexBody E}
    (hB : (0 : E) ∈ interior (B : Set E)) (hsymm : ∀ x ∈ B, -x ∈ B) :
    ZLattice.eucArakelovDegree L + Real.log (volume (B : Set E)).toReal -
        (Module.finrank ℝ E : ℝ) * Real.log 2 ≤ minimaPolygon L B (Module.finrank ℝ E) ∧
      minimaPolygon L B (Module.finrank ℝ E) ≤
        ZLattice.eucArakelovDegree L + Real.log (volume (B : Set E)).toReal -
          (Module.finrank ℝ E : ℝ) * Real.log 2 +
          Real.log (Nat.factorial (Module.finrank ℝ E)) ∧
      ZLattice.eucArakelovDegree L + Real.log (volume.real (Metric.ball (0 : E) 1)) -
          (Module.finrank ℝ E : ℝ) * Real.log 2 - Real.pi ≤
        HermitianEuclideanLattice.euclideanThetaH0 L := by
  obtain ⟨hlo, hhi⟩ := minimaPolygon_finrank_minkowski_bounds L volume hB hsymm
  rw [← ZLattice.eucArakelovDegree_def] at hlo hhi
  exact ⟨hlo, hhi, HermitianEuclideanLattice.blichfeldt_eucArakelovDegree_le_euclideanThetaH0 L⟩

end SplitSheafVolumeAndEuclideanPolygonBridge

end CurveSlopeAsymptotic
