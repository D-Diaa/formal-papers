module

public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.Measure.FrechetMean.CATZero
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quadratic Fréchet Barycenters on Complete $\mathrm{CAT}(0)$ Spaces

This module develops the existence, uniqueness, variance inequality, convex-support invariance, and
$1$-Wasserstein contraction of quadratic ($p = 2$) Fréchet barycenters on complete $\mathrm{CAT}(0)$
(Hadamard) metric spaces without properness or separability assumptions:

1. **Variance inequality**: every quadratic Fréchet barycenter $b$ of a probability measure $\mu$ on
   a $\mathrm{CAT}(0)$ space satisfies $d(x, b)^2 + F_2(\mu, b) \le F_2(\mu, x)$ for all $x \in X$
   (`Metric.dist_sq_add_toReal_frechetPower_two_le`, `Metric.edist_sq_add_frechetPower_two_le`).
2. **Existence and uniqueness without properness**: on any complete $\mathrm{CAT}(0)$ metric space,
   every Borel probability measure $\mu$ with finite second moment admits a unique quadratic Fréchet
   barycenter (`Metric.existsUnique_isFrechetBarycenter_two_of_isCATZeroSpace`,
   `Metric.catZeroFrechetBarycenter`).
3. **Geodesically convex support invariance**: if $C \subseteq X$ is closed (or complete) and
   geodesically convex with $\mu(C^{\mathrm{c}}) = 0$, then the quadratic Fréchet barycenter of
   $\mu$ lies in $C$ (`Metric.mem_of_isFrechetBarycenter_two_of_isGeodesicallyConvex`).
4. **Fundamental $W_1$-contraction inequality**: for any two probability measures $\mu, \nu$ with
   quadratic Fréchet barycenters $b_\mu, b_\nu$ on a $\mathrm{CAT}(0)$ metric space (without
   separability), $d(b_\mu, b_\nu) \le W_1(\mu, \nu)$
   (`Metric.edist_le_wassersteinEDist_one_of_isFrechetBarycenter_two`,
   `Metric.dist_le_toReal_wassersteinEDist_one_of_isFrechetBarycenter_two`).
5. **Concrete benchmark witnesses**: explicit barycenter, variance, convex-support, and sharp
   $W_1$-contraction evaluations on $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Metric.dist_sq_add_toReal_frechetPower_two_le`, `Metric.edist_sq_add_frechetPower_two_le`.
- `Metric.existsUnique_isFrechetBarycenter_two_of_isCATZeroSpace`,
  `Metric.existsUnique_isFrechetBarycenter_two_of_hasFiniteMoment`,
  `Metric.catZeroFrechetBarycenter`, `Metric.isFrechetBarycenter_catZeroFrechetBarycenter`,
  `Metric.eq_catZeroFrechetBarycenter_of_isFrechetBarycenter`,
  `Metric.dist_catZeroFrechetBarycenter_sq_add_toReal_frechetPower_two_le`.
- `Metric.mem_of_isFrechetBarycenter_two_of_isComplete_of_isGeodesicallyConvex`,
  `Metric.mem_of_isFrechetBarycenter_two_of_isGeodesicallyConvex`,
  `Metric.catZeroFrechetBarycenter_mem_of_isGeodesicallyConvex`.
- `Metric.edist_le_wassersteinEDist_one_of_isFrechetBarycenter_two`,
  `Metric.edist_le_wassersteinEDist_of_isFrechetBarycenter_two`,
  `Metric.dist_le_toReal_wassersteinEDist_one_of_isFrechetBarycenter_two`,
  `Metric.edist_catZeroFrechetBarycenter_le_wassersteinEDist_one`.
- `Metric.catZeroFrechetBarycenter_twoPoint_real_witness`,
  `Metric.catZeroFrechetBarycenter_twoPoint_euclidean_fin2_witness`.

## References

- K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat Kernels
  and Analysis on Manifolds, Graphs, and Metric Spaces* (Paris, 2002), Contemp. Math. **338**,
  AMS, 2003, 357–390, Propositions 4.3, 4.4, 6.1 and Theorem 6.3.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Private Moments, Limits, and Integration Helpers -/

section Helpers

private lemma add_le_of_forall_Ioo {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, a + (1 - t) * b ≤ c) : a + b ≤ c := by
  by_contra! hlt
  rcases hb.eq_or_lt with rfl | hbpos
  · linarith [h (1 / 2) ⟨by norm_num, by norm_num⟩]
  set δ := a + b - c
  have hδ : 0 < δ := sub_pos.2 hlt
  set t := min (1 / 2) (δ / (2 * b))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_mul : t * b ≤ δ / 2 := by
    calc t * b ≤ (δ / (2 * b)) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb
      _ = δ / 2 := by field_simp
  linarith [h t ⟨ht0, ht1⟩]

private lemma frechetPower_two_eq_sq_frechetRadius {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (x : X) :
    TauCeti.frechetPower 2 μ x = TauCeti.frechetRadius 2 μ x ^ 2 := by
  have hm : AEMeasurable (fun y ↦ edist x y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  simpa [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using
    (TauCeti.frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top hm).symm

private lemma frechetPower_two_ne_top_of_frechetRadius_ne_top {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x₀ : X} (hx₀ : TauCeti.frechetRadius 2 μ x₀ ≠ ⊤) (x : X) :
    TauCeti.frechetPower 2 μ x ≠ ⊤ := by
  have hx := TauCeti.frechetRadius_ne_top_of_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) μ hx₀ x
  rw [frechetPower_two_eq_sq_frechetRadius]
  exact ENNReal.pow_ne_top hx

private lemma toReal_frechetPower_two_eq_sq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (x : X) :
    (TauCeti.frechetPower 2 μ x).toReal = (TauCeti.frechetRadius 2 μ x).toReal ^ 2 := by
  rw [frechetPower_two_eq_sq_frechetRadius, ENNReal.toReal_pow]

private lemma integrable_dist_sq_of_frechetRadius_ne_top {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x₀ : X} (hx₀ : TauCeti.frechetRadius 2 μ x₀ ≠ ⊤) (x : X) :
    Integrable (fun y ↦ dist x y ^ 2) μ := by
  have hcont : Continuous (fun y : X ↦ dist x y ^ 2) := (continuous_const.dist continuous_id).pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hfin := frechetPower_two_ne_top_of_frechetRadius_ne_top hx₀ x
  rw [hasFiniteIntegral_def]
  refine ( ?_ : _ = TauCeti.frechetPower 2 μ x ).trans_lt hfin.lt_top
  rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat]
  refine lintegral_congr fun y ↦ ?_
  rw [Real.eNorm_of_nonneg (sq_nonneg _), edist_dist, ENNReal.rpow_ofNat,
    ENNReal.ofReal_pow dist_nonneg]

private lemma toReal_frechetPower_two_eq_integral {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} (x : X) :
    (TauCeti.frechetPower 2 μ x).toReal = ∫ y, dist x y ^ 2 ∂μ := by
  have hcont : Continuous (fun y : X ↦ dist x y ^ 2) := (continuous_const.dist continuous_id).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hcont.aestronglyMeasurable, TauCeti.frechetPower_def, ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  rw [edist_dist, ENNReal.rpow_ofNat, ENNReal.ofReal_pow dist_nonneg]

private lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} (hg : Integrable g μ) :
    ENNReal.ofReal (∫ z, g z ∂μ) ≤ ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
  have hg_pos : Integrable (fun z ↦ max (g z) 0) μ := hg.sup (integrable_const (0 : ℝ))
  have hle : ∫ z, g z ∂μ ≤ ∫ z, max (g z) 0 ∂μ :=
    integral_mono hg hg_pos fun z ↦ le_max_left _ _
  have heq_lint : (∫⁻ z, ENNReal.ofReal (max (g z) 0) ∂μ) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
    refine lintegral_congr fun z ↦ ?_
    rcases le_total 0 (g z) with hz | hz
    · rw [max_eq_left hz]
    · rw [max_eq_right hz, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hz]
  have h_int_pos : ∫ z, max (g z) 0 ∂μ = (∫⁻ z, ENNReal.ofReal (g z) ∂μ).toReal := by
    have h0 := integral_eq_lintegral_of_nonneg_ae (μ := μ) (f := fun z ↦ max (g z) 0)
      (.of_forall fun _ ↦ le_max_right _ _) hg_pos.aestronglyMeasurable
    exact h0.trans (congrArg ENNReal.toReal heq_lint)
  have hfin : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) ≠ ⊤ := by
    rw [← heq_lint]
    refine ne_top_of_le_ne_top hg_pos.hasFiniteIntegral.ne_top (lintegral_mono fun z ↦ ?_)
    rw [Real.eNorm_of_nonneg (le_max_right _ _)]
  calc ENNReal.ofReal (∫ z, g z ∂μ)
      ≤ ENNReal.ofReal (∫ z, max (g z) 0 ∂μ) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (∫⁻ z, ENNReal.ofReal (g z) ∂μ).toReal := by rw [h_int_pos]
    _ = ∫⁻ z, ENNReal.ofReal (g z) ∂μ := ENNReal.ofReal_toReal hfin

end Helpers

/-! ### 1. Variance Inequality on $\mathrm{CAT}(0)$ Spaces -/

section VarianceInequality

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Variance inequality for quadratic Fréchet barycenters**: if $b \in X$ is a quadratic Fréchet
barycenter of a Borel probability measure $\mu$ on a $\mathrm{CAT}(0)$ pseudometric space, then
$d(x, b)^2 + F_2(\mu, b) \le F_2(\mu, x)$ for every $x \in X$, where
$F_2(\mu, z) = \int d(z, y)^2 \, d\mu(y)$. -/
theorem dist_sq_add_toReal_frechetPower_two_le {μ : Measure X} [IsProbabilityMeasure μ] {b : X}
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) (x : X) :
    dist x b ^ 2 + (TauCeti.frechetPower 2 μ b).toReal ≤
      (TauCeti.frechetPower 2 μ x).toReal := by
  have hm (z : X) : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  obtain ⟨hb_rad, hb_min⟩ :=
    (TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm).1
      hb
  have hfin := frechetPower_two_ne_top_of_frechetRadius_ne_top hb_rad
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment b x
  rw [add_comm]
  refine add_le_of_forall_Ioo (sq_nonneg _) fun t ht ↦ ?_
  have hseg := hγ.frechetPower_two_add_le μ ⟨ht.1.le, ht.2.le⟩
  rw [measure_univ, mul_one] at hseg
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
  have h_lhs_fin : TauCeti.frechetPower 2 μ (γ t) +
      ENNReal.ofReal (t * (1 - t)) * edist b x ^ 2 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hfin (γ t),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (edist_ne_top b x))⟩
  have h_rhs_fin : ENNReal.ofReal (1 - t) * TauCeti.frechetPower 2 μ b +
      ENNReal.ofReal t * TauCeti.frechetPower 2 μ x ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin b),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x)⟩
  have hreal := (ENNReal.toReal_le_toReal h_lhs_fin h_rhs_fin).2 hseg
  rw [ENNReal.toReal_add (hfin (γ t))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (edist_ne_top b x))),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg ht.1.le h1t), ENNReal.toReal_pow,
    ← dist_edist, dist_comm b x,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin b))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h1t, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht.1.le] at hreal
  have hb_le : (TauCeti.frechetPower 2 μ b).toReal ≤ (TauCeti.frechetPower 2 μ (γ t)).toReal :=
    (ENNReal.toReal_le_toReal (hfin b) (hfin (γ t))).2 (hb_min (γ t))
  have ht_mul : t * ((TauCeti.frechetPower 2 μ b).toReal + (1 - t) * dist x b ^ 2) ≤
      t * (TauCeti.frechetPower 2 μ x).toReal := by linarith
  exact le_of_mul_le_mul_left ht_mul ht.1

/-- Extended-real form of the quadratic variance inequality on a $\mathrm{CAT}(0)$ space:
$\mathrm{edist}(x, b)^2 + \mathrm{frechetPower}\,2\,\mu\,b \le \mathrm{frechetPower}\,2\,\mu\,x$. -/
theorem edist_sq_add_frechetPower_two_le {μ : Measure X} [IsProbabilityMeasure μ] {b : X}
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) (x : X) :
    edist x b ^ 2 + TauCeti.frechetPower 2 μ b ≤ TauCeti.frechetPower 2 μ x := by
  have hb_rad := (TauCeti.isFrechetBarycenter_iff.1 hb).1
  have hfin := frechetPower_two_ne_top_of_frechetRadius_ne_top hb_rad
  have hreal := dist_sq_add_toReal_frechetPower_two_le hb x
  have hof := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_add (sq_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_pow dist_nonneg,
    ← edist_dist, ENNReal.ofReal_toReal (hfin b), ENNReal.ofReal_toReal (hfin x)] at hof

end VarianceInequality

/-! ### 2. Existence and Uniqueness on Complete $\mathrm{CAT}(0)$ Spaces -/

section ExistenceUniqueness

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Existence and uniqueness of quadratic Fréchet barycenters on complete $\mathrm{CAT}(0)$
spaces**: every Borel probability measure $\mu$ on a complete $\mathrm{CAT}(0)$ metric space with
finite quadratic Fréchet radius at some basepoint admits a unique quadratic Fréchet barycenter,
without requiring properness or separability of $X$. -/
theorem existsUnique_isFrechetBarycenter_two_of_isCATZeroSpace (μ : Measure X)
    [IsProbabilityMeasure μ] (hfin : ∃ x₀ : X, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤) :
    ∃! b : X, TauCeti.IsFrechetBarycenter 2 μ b := by
  obtain ⟨x₀, hx₀⟩ := hfin
  have hR := TauCeti.frechetRadius_ne_top_of_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) μ hx₀
  have hP := frechetPower_two_ne_top_of_frechetRadius_ne_top hx₀
  let F : X → ℝ := fun x ↦ (TauCeti.frechetPower 2 μ x).toReal
  have hS_ne : (range F).Nonempty := ⟨F x₀, x₀, rfl⟩
  have hS_bdd : BddBelow (range F) := ⟨0, by rintro _ ⟨x, rfl⟩; exact ENNReal.toReal_nonneg⟩
  set v : ℝ := sInf (range F)
  have hchoose (n : ℕ) : ∃ u : X, F u < v + 1 / (n + 1 : ℝ) := by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (csInf_lt_iff hS_bdd hS_ne).1
      (lt_add_of_pos_right v (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    exact ⟨u, hu⟩
  choose u hu_lt using hchoose
  have hu_ge (n : ℕ) : v ≤ F (u n) := csInf_le hS_bdd ⟨u n, rfl⟩
  have hmid_ineq (j k : ℕ) :
      dist (u j) (u k) ^ 2 ≤ 2 * (F (u j) - v) + 2 * (F (u k) - v) := by
    have hγ := TauCeti.isGeodesicSegment_catZeroGeodesic (u j) (u k)
    have hseg := hγ.frechetPower_two_add_le μ (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [measure_univ, mul_one] at hseg
    have h_lhs_fin : TauCeti.frechetPower 2 μ (TauCeti.catZeroGeodesic (u j) (u k) (1 / 2)) +
        ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 1 / 2)) * edist (u j) (u k) ^ 2 ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hP _,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (edist_ne_top _ _))⟩
    have h_rhs_fin : ENNReal.ofReal (1 - (1 / 2 : ℝ)) * TauCeti.frechetPower 2 μ (u j) +
        ENNReal.ofReal (1 / 2 : ℝ) * TauCeti.frechetPower 2 μ (u k) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hP (u j)),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hP (u k))⟩
    have hreal := (ENNReal.toReal_le_toReal h_lhs_fin h_rhs_fin).2 hseg
    rw [ENNReal.toReal_add (hP _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (edist_ne_top _ _))),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_pow, ← dist_edist,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hP (u j)))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hP (u k))),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
    have hv_mid : v ≤ F (TauCeti.catZeroGeodesic (u j) (u k) (1 / 2)) :=
      csInf_le hS_bdd ⟨_, rfl⟩
    change F _ + _ ≤ _ * F (u j) + _ * F (u k) at hreal
    linarith
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hbd (n : ℕ) (hn : N ≤ n) : F (u n) - v < ε ^ 2 / 4 := by
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hN1 : (0 : ℝ) < N + 1 := by positivity
      have hinv : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le hN1 (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hN' : 1 / (N + 1 : ℝ) < ε ^ 2 / 4 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN
        rw [div_lt_div_iff₀ hN1 (by norm_num)]
        nlinarith [sq_pos_of_pos hε]
      linarith [hu_lt n]
    have hd_sq : dist (u j) (u k) ^ 2 < ε ^ 2 := by linarith [hmid_ineq j k, hbd j hj, hbd k hk]
    nlinarith [dist_nonneg (x := u j) (y := u k)]
  obtain ⟨b, hub⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hF_cont : Continuous F := by
    have hlip := TauCeti.lipschitzWith_one_toReal_frechetRadius (by norm_num : (1 : ℝ≥0∞) ≤ 2) μ hx₀
    have heq : F = fun x ↦ (TauCeti.frechetRadius 2 μ x).toReal ^ 2 :=
      funext (toReal_frechetPower_two_eq_sq μ)
    rw [heq]
    exact hlip.continuous.pow 2
  have hF_lim1 : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F b)) := (hF_cont.tendsto b).comp hub
  have hF_lim2 : Tendsto (fun n ↦ F (u n)) atTop (𝓝 v) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hu_ge
      fun n ↦ (hu_lt n).le
    simpa only [add_zero] using
      (tendsto_const_nhds (x := v)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hFb_eq : F b = v := tendsto_nhds_unique hF_lim1 hF_lim2
  have hm (z : X) : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hb_bary : TauCeti.IsFrechetBarycenter 2 μ b := by
    rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm]
    refine ⟨hR b, fun z ↦ (ENNReal.toReal_le_toReal (hP b) (hP z)).1 ?_⟩
    change F b ≤ F z
    rw [hFb_eq]
    exact csInf_le hS_bdd ⟨z, rfl⟩
  exact ⟨b, hb_bary, fun b' hb' ↦ TauCeti.subsingleton_frechetBarycenters_two μ
    (TauCeti.mem_frechetBarycenters.2 hb') (TauCeti.mem_frechetBarycenters.2 hb_bary)⟩

/-- Variant of `Metric.existsUnique_isFrechetBarycenter_two_of_isCATZeroSpace` phrased in terms of
`TauCeti.HasFiniteMoment 2 μ`. -/
theorem existsUnique_isFrechetBarycenter_two_of_hasFiniteMoment (μ : Measure X)
    [IsProbabilityMeasure μ] (hmom : TauCeti.HasFiniteMoment 2 μ) :
    ∃! b : X, TauCeti.IsFrechetBarycenter 2 μ b := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hmom
  exact existsUnique_isFrechetBarycenter_two_of_isCATZeroSpace μ
    ⟨x₀, by rw [TauCeti.frechetRadius_def]; exact hx₀.eLpNorm_ne_top⟩

/-- The unique quadratic Fréchet barycenter of a Borel probability measure $\mu$ with finite second
moment on a complete $\mathrm{CAT}(0)$ metric space. -/
noncomputable def catZeroFrechetBarycenter (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤) : X :=
  (existsUnique_isFrechetBarycenter_two_of_isCATZeroSpace μ hfin).choose

/-- Definitional equality for `Metric.catZeroFrechetBarycenter`. -/
theorem catZeroFrechetBarycenter_def (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤) :
    catZeroFrechetBarycenter μ hfin =
      (existsUnique_isFrechetBarycenter_two_of_isCATZeroSpace μ hfin).choose := by
  rw [catZeroFrechetBarycenter]

/-- `Metric.catZeroFrechetBarycenter μ hfin` is a quadratic Fréchet barycenter of $\mu$. -/
theorem isFrechetBarycenter_catZeroFrechetBarycenter (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤) :
    TauCeti.IsFrechetBarycenter 2 μ (catZeroFrechetBarycenter μ hfin) :=
  (existsUnique_isFrechetBarycenter_two_of_isCATZeroSpace μ hfin).choose_spec.1

/-- Any quadratic Fréchet barycenter of $\mu$ equals `Metric.catZeroFrechetBarycenter μ hfin`. -/
theorem eq_catZeroFrechetBarycenter_of_isFrechetBarycenter (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤) {b : X}
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) :
    b = catZeroFrechetBarycenter μ hfin :=
  (existsUnique_isFrechetBarycenter_two_of_isCATZeroSpace μ hfin).choose_spec.2 b hb

/-- Variance inequality specialized to `Metric.catZeroFrechetBarycenter`. -/
theorem dist_catZeroFrechetBarycenter_sq_add_toReal_frechetPower_two_le (μ : Measure X)
    [IsProbabilityMeasure μ] (hfin : ∃ x₀ : X, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤) (x : X) :
    dist x (catZeroFrechetBarycenter μ hfin) ^ 2 +
      (TauCeti.frechetPower 2 μ (catZeroFrechetBarycenter μ hfin)).toReal ≤
      (TauCeti.frechetPower 2 μ x).toReal :=
  dist_sq_add_toReal_frechetPower_two_le (isFrechetBarycenter_catZeroFrechetBarycenter μ hfin) x

end ExistenceUniqueness

/-! ### 3. Geodesically Convex Support Invariance -/

section ConvexSupport

/-- **Geodesically convex support invariance (complete subset form)**: if $C \subseteq X$ is a
complete geodesically convex subset of a $\mathrm{CAT}(0)$ metric space carrying full measure
($\mu(C^{\mathrm{c}}) = 0$) for a probability measure $\mu$, then every quadratic Fréchet barycenter
$b$ of $\mu$ belongs to $C$. -/
theorem mem_of_isFrechetBarycenter_two_of_isComplete_of_isGeodesicallyConvex {X : Type*}
    [MetricSpace X] [TauCeti.IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {C : Set X} {μ : Measure X} [IsProbabilityMeasure μ] {b : X}
    (hC_comp : IsComplete C) (hC_conv : IsGeodesicallyConvex C) (hμC : μ Cᶜ = 0)
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) : b ∈ C := by
  have hC_ne : C.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty.1 h_empty, compl_empty, measure_univ] at hμC
    exact one_ne_zero hμC
  set p := catZeroProj hC_ne hC_comp hC_conv b
  have hp_mem : p ∈ C := catZeroProj_mem hC_ne hC_comp hC_conv b
  have hae_C : ∀ᵐ y ∂μ, y ∈ C := ae_iff.2 hμC
  have hae_ineq : ∀ᵐ y ∂μ,
      ENNReal.ofReal (dist b p ^ 2) + edist p y ^ (2 : ℝ) ≤ edist b y ^ (2 : ℝ) := by
    filter_upwards [hae_C] with y hy
    have hquad := dist_catZeroProj_sq_add_dist_sq_le hC_ne hC_comp hC_conv b hy
    rw [edist_dist, edist_dist, ENNReal.rpow_ofNat, ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_pow dist_nonneg,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hquad
  have hlint := lintegral_mono_ae hae_ineq
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at hlint
  have hlint' : ENNReal.ofReal (dist b p ^ 2) + TauCeti.frechetPower 2 μ p ≤
      TauCeti.frechetPower 2 μ b := by
    simpa [TauCeti.frechetPower_def, ENNReal.toReal_ofNat] using hlint
  have hm (z : X) : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  obtain ⟨hb_rad, hb_min⟩ :=
    (TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm).1
      hb
  have hfin_p := frechetPower_two_ne_top_of_frechetRadius_ne_top hb_rad p
  have hcomb : TauCeti.frechetPower 2 μ p + ENNReal.ofReal (dist b p ^ 2) ≤
      TauCeti.frechetPower 2 μ p + 0 := by
    rw [add_comm (TauCeti.frechetPower 2 μ p), add_zero]
    exact hlint'.trans (hb_min p)
  have hzero := nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfin_p hcomb)
  have hle0 : dist b p ≤ 0 := by
    have hle := ENNReal.ofReal_eq_zero.1 hzero
    nlinarith [sq_nonneg (dist b p), dist_nonneg (x := b) (y := p)]
  exact (dist_le_zero.1 hle0) ▸ hp_mem

/-- **Geodesically convex support invariance**: if $C \subseteq X$ is a closed geodesically convex
subset of a complete $\mathrm{CAT}(0)$ metric space carrying full measure ($\mu(C^{\mathrm{c}}) =
0$) for a probability measure $\mu$, then every quadratic Fréchet barycenter $b$ of $\mu$ belongs to
$C$. -/
theorem mem_of_isFrechetBarycenter_two_of_isGeodesicallyConvex {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {C : Set X} {μ : Measure X} [IsProbabilityMeasure μ] {b : X}
    (hC_closed : IsClosed C) (hC_conv : IsGeodesicallyConvex C) (hμC : μ Cᶜ = 0)
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) : b ∈ C :=
  mem_of_isFrechetBarycenter_two_of_isComplete_of_isGeodesicallyConvex hC_closed.isComplete
    hC_conv hμC hb

/-- `Metric.catZeroFrechetBarycenter μ hfin` lies in every closed geodesically convex subset $C$
with $\mu(C^{\mathrm{c}}) = 0$. -/
theorem catZeroFrechetBarycenter_mem_of_isGeodesicallyConvex {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {C : Set X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤)
    (hC_closed : IsClosed C) (hC_conv : IsGeodesicallyConvex C) (hμC : μ Cᶜ = 0) :
    catZeroFrechetBarycenter μ hfin ∈ C :=
  mem_of_isFrechetBarycenter_two_of_isGeodesicallyConvex hC_closed hC_conv hμC
    (isFrechetBarycenter_catZeroFrechetBarycenter μ hfin)

end ConvexSupport

/-! ### 4. Fundamental $1$-Wasserstein Contraction Inequality -/

section WassersteinContraction

/-- **Fundamental $W_1$-contraction inequality for quadratic Fréchet barycenters**: for any two
Borel probability measures $\mu, \nu$ with quadratic Fréchet barycenters $b_\mu, b_\nu$ on a
$\mathrm{CAT}(0)$ metric space (without separability or properness assumptions),
$\mathrm{edist}(b_\mu, b_\nu) \le W_1(\mu, \nu)$. -/
theorem edist_le_wassersteinEDist_one_of_isFrechetBarycenter_two {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {bμ bν : X}
    (hbμ : TauCeti.IsFrechetBarycenter 2 μ bμ) (hbν : TauCeti.IsFrechetBarycenter 2 ν bν) :
    edist bμ bν ≤ TauCeti.wassersteinEDist 1 μ ν := by
  by_cases h_eq : bμ = bν
  · subst h_eq; simp
  have hd_pos : 0 < dist bμ bν := dist_pos.2 h_eq
  have hbμ_rad := (TauCeti.isFrechetBarycenter_iff.1 hbμ).1
  have hbν_rad := (TauCeti.isFrechetBarycenter_iff.1 hbν).1
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hvar_μ := dist_sq_add_toReal_frechetPower_two_le hbμ bν
  rw [dist_comm bν bμ] at hvar_μ
  have hvar_ν := dist_sq_add_toReal_frechetPower_two_le hbν bμ
  let φ : X → ℝ := fun y ↦ dist bν y ^ 2 - dist bμ y ^ 2
  have hφ_μ : Integrable φ μ :=
    (integrable_dist_sq_of_frechetRadius_ne_top hbμ_rad bν).sub
      (integrable_dist_sq_of_frechetRadius_ne_top hbμ_rad bμ)
  have hφ_ν : Integrable (fun z ↦ -φ z) ν :=
    ((integrable_dist_sq_of_frechetRadius_ne_top hbν_rad bν).sub
      (integrable_dist_sq_of_frechetRadius_ne_top hbν_rad bμ)).neg
  have hint_μ : ∫ y, φ y ∂μ =
      (TauCeti.frechetPower 2 μ bν).toReal - (TauCeti.frechetPower 2 μ bμ).toReal := by
    rw [integral_sub (integrable_dist_sq_of_frechetRadius_ne_top hbμ_rad bν)
        (integrable_dist_sq_of_frechetRadius_ne_top hbμ_rad bμ),
      toReal_frechetPower_two_eq_integral, toReal_frechetPower_two_eq_integral]
  have hint_ν : ∫ z, -φ z ∂ν =
      (TauCeti.frechetPower 2 ν bμ).toReal - (TauCeti.frechetPower 2 ν bν).toReal := by
    have heq : (fun z ↦ -φ z) = fun z ↦ dist bμ z ^ 2 - dist bν z ^ 2 := funext fun _ ↦ by simp [φ]
    rw [heq, integral_sub (integrable_dist_sq_of_frechetRadius_ne_top hbν_rad bμ)
        (integrable_dist_sq_of_frechetRadius_ne_top hbν_rad bν),
      toReal_frechetPower_two_eq_integral, toReal_frechetPower_two_eq_integral]
  have hfst_map : π.map Prod.fst = μ := hπ.fst_eq
  have hsnd_map : π.map Prod.snd = ν := hπ.snd_eq
  have hfst_int : Integrable (fun z : X × X ↦ φ z.1) π :=
    (integrable_map_measure (hfst_map ▸ hφ_μ.aestronglyMeasurable)
      measurable_fst.aemeasurable).1 (hfst_map ▸ hφ_μ)
  have hsnd_int : Integrable (fun z : X × X ↦ -φ z.2) π :=
    (integrable_map_measure (hsnd_map ▸ hφ_ν.aestronglyMeasurable)
      measurable_snd.aemeasurable).1 (hsnd_map ▸ hφ_ν)
  have hfst_eq : ∫ z, φ z.1 ∂π = ∫ y, φ y ∂μ := by
    rw [← hfst_map, integral_map measurable_fst.aemeasurable
      (hfst_map ▸ hφ_μ.aestronglyMeasurable)]
  have hsnd_eq : ∫ z, -φ z.2 ∂π = ∫ y, -φ y ∂ν := by
    rw [← hsnd_map, integral_map measurable_snd.aemeasurable
      (hsnd_map ▸ hφ_ν.aestronglyMeasurable)]
  have h2d_le : 2 * dist bμ bν ^ 2 ≤ ∫ z, (φ z.1 - φ z.2) ∂π := by
    have hsum : ∫ z, (φ z.1 - φ z.2) ∂π = (∫ z, φ z.1 ∂π) + ∫ z, -φ z.2 ∂π := by
      simpa [sub_eq_add_neg] using integral_add hfst_int hsnd_int
    linarith
  have hquad_pt (z : X × X) : φ z.1 - φ z.2 ≤ 2 * dist bμ bν * dist z.1 z.2 := by
    have hresh := TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le bμ z.1 bν z.2
    rw [dist_comm z.1 bν] at hresh
    dsimp only [φ]
    linarith
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * dist bμ bν)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlhs_eq : ENNReal.ofReal (2 * dist bμ bν ^ 2) = c * edist bμ bν := by
    rw [show 2 * dist bμ bν ^ 2 = (2 * dist bμ bν) * dist bμ bν by ring,
      ENNReal.ofReal_mul (by positivity), ← edist_dist]
  have hineq : c * edist bμ bν ≤ c * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := by
    calc c * edist bμ bν
        = ENNReal.ofReal (2 * dist bμ bν ^ 2) := hlhs_eq.symm
      _ ≤ ENNReal.ofReal (∫ z, (φ z.1 - φ z.2) ∂π) := ENNReal.ofReal_le_ofReal h2d_le
      _ ≤ ∫⁻ z, ENNReal.ofReal (φ z.1 - φ z.2) ∂π := by
          simpa [sub_eq_add_neg] using
            ofReal_integral_le_lintegral_ofReal (hfst_int.add hsnd_int)
      _ ≤ ∫⁻ z, c * edist z.1 z.2 ∂π := by
          refine lintegral_mono fun z ↦ ?_
          calc ENNReal.ofReal (φ z.1 - φ z.2)
              ≤ ENNReal.ofReal (2 * dist bμ bν * dist z.1 z.2) :=
                ENNReal.ofReal_le_ofReal (hquad_pt z)
            _ = c * edist z.1 z.2 := by
                rw [ENNReal.ofReal_mul (by positivity), ← edist_dist]
      _ = c * ∫⁻ z, edist z.1 z.2 ∂π := lintegral_const_mul' c _ hctop
      _ ≤ c * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := by
          gcongr
          simpa only [eNorm_eq_self] using
            (lintegral_eNorm_le_eLpNorm_one (f := fun z : X × X ↦ edist z.1 z.2) (μ := π))
  have hmul := mul_le_mul_of_nonneg_left hineq (zero_le : 0 ≤ c⁻¹)
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul, one_mul] at hmul

/-- Monotone-exponent corollary: for every $1 \le p \le \infty$,
$\mathrm{edist}(b_\mu, b_\nu) \le W_p(\mu, \nu)$. -/
theorem edist_le_wassersteinEDist_of_isFrechetBarycenter_two {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {bμ bν : X} (hbμ : TauCeti.IsFrechetBarycenter 2 μ bμ)
    (hbν : TauCeti.IsFrechetBarycenter 2 ν bν) :
    edist bμ bν ≤ TauCeti.wassersteinEDist p μ ν :=
  (edist_le_wassersteinEDist_one_of_isFrechetBarycenter_two hbμ hbν).trans
    (TauCeti.wassersteinEDist_mono_exponent hp μ ν)

/-- Real-valued $W_1$-contraction inequality for quadratic Fréchet barycenters when
$W_1(\mu, \nu) < \infty$. -/
theorem dist_le_toReal_wassersteinEDist_one_of_isFrechetBarycenter_two {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {bμ bν : X}
    (hbμ : TauCeti.IsFrechetBarycenter 2 μ bμ) (hbν : TauCeti.IsFrechetBarycenter 2 ν bν)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    dist bμ bν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  rw [dist_edist]
  exact (ENNReal.toReal_le_toReal (edist_ne_top bμ bν) hW).2
    (edist_le_wassersteinEDist_one_of_isFrechetBarycenter_two hbμ hbν)

/-- $W_1$-contraction for `Metric.catZeroFrechetBarycenter` on a complete $\mathrm{CAT}(0)$ metric
space. -/
theorem edist_catZeroFrechetBarycenter_le_wassersteinEDist_one {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∃ x₀ : X, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤)
    (hν : ∃ x₀ : X, TauCeti.frechetRadius 2 ν x₀ ≠ ⊤) :
    edist (catZeroFrechetBarycenter μ hμ) (catZeroFrechetBarycenter ν hν) ≤
      TauCeti.wassersteinEDist 1 μ ν :=
  edist_le_wassersteinEDist_one_of_isFrechetBarycenter_two
    (isFrechetBarycenter_catZeroFrechetBarycenter μ hμ)
    (isFrechetBarycenter_catZeroFrechetBarycenter ν hν)

end WassersteinContraction

/-! ### 5. Concrete Benchmark Witnesses on $\mathbb{R}$ and $\mathbb{R}^2$ -/

section Witnesses

private lemma twoPoint_prob {X : Type*} [MeasurableSpace X] (a b : X) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Concrete benchmark witness on $\mathbb{R}$: for the equal-weight two-point law
$\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$, the unique quadratic Fréchet barycenter is $1$
with quadratic Fréchet power $1$, exact Euclidean variance identity $(x - 1)^2 + 1 = F_2(\mu, x)$,
convex support membership $1 \in [0, 2]$, and sharp $W_1$-contraction equality
$d(1, 2) = 1 = W_1(\mu, \delta_2)$. -/
theorem catZeroFrechetBarycenter_twoPoint_real_witness :
    let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
    ∃ (inst : IsProbabilityMeasure μ) (hfin : ∃ x₀ : ℝ, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤),
      @catZeroFrechetBarycenter ℝ _ _ _ _ _ μ inst hfin = 1 ∧
      (TauCeti.frechetPower 2 μ 1).toReal = 1 ∧
      (∀ x : ℝ, dist x 1 ^ 2 + 1 = (TauCeti.frechetPower 2 μ x).toReal) ∧
      catZeroFrechetBarycenter μ hfin ∈ Icc (0 : ℝ) 2 ∧
      edist (catZeroFrechetBarycenter μ hfin) (2 : ℝ) =
        TauCeti.wassersteinEDist 1 μ (Measure.dirac 2) := by
  intro μ
  have inst : IsProbabilityMeasure μ := twoPoint_prob 0 2
  have hpow (x : ℝ) : TauCeti.frechetPower 2 μ x =
      ENNReal.ofReal ((1 / 2 : ℝ) * ((x - 0) ^ 2 + (x - 2) ^ 2)) := by
    have hm : Measurable (fun z : ℝ ↦ edist x z ^ (2 : ℝ)) :=
      ((continuous_const.edist continuous_id).measurable).pow_const (2 : ℝ)
    rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat]
    dsimp only [μ]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    simp only [smul_eq_mul, edist_dist, Real.dist_eq, ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  have hpow_real (x : ℝ) : (TauCeti.frechetPower 2 μ x).toReal = (x - 1) ^ 2 + 1 := by
    rw [hpow x, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hfin : ∃ x₀ : ℝ, TauCeti.frechetRadius 2 μ x₀ ≠ ⊤ := by
    refine ⟨1, fun htop ↦ ?_⟩
    have hsq := frechetPower_two_eq_sq_frechetRadius μ 1
    have htop2 : (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by simp
    rw [hpow 1, htop, htop2] at hsq
    exact ENNReal.ofReal_ne_top hsq
  refine ⟨inst, hfin, ?_⟩
  have hm (z : ℝ) : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hb1 : TauCeti.IsFrechetBarycenter 2 μ 1 := by
    rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm]
    refine ⟨TauCeti.frechetRadius_ne_top_of_ne_top (by norm_num) μ hfin.choose_spec 1, fun z ↦ ?_⟩
    rw [hpow 1, hpow z]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (z - 1)]
  have hb_eq : catZeroFrechetBarycenter μ hfin = 1 :=
    (eq_catZeroFrechetBarycenter_of_isFrechetBarycenter μ hfin hb1).symm
  have hvar (x : ℝ) : dist x 1 ^ 2 + 1 = (TauCeti.frechetPower 2 μ x).toReal := by
    rw [hpow_real x, Real.dist_eq, sq_abs]
  have hmem : catZeroFrechetBarycenter μ hfin ∈ Icc (0 : ℝ) 2 := by
    rw [hb_eq]; exact ⟨zero_le_one, by norm_num⟩
  have hw1 : edist (catZeroFrechetBarycenter μ hfin) (2 : ℝ) =
      TauCeti.wassersteinEDist 1 μ (Measure.dirac 2) := by
    have hm1 : Measurable (fun x : ℝ ↦ edist x (2 : ℝ)) :=
      (continuous_id'.edist continuous_const).measurable
    rw [hb_eq, TauCeti.wassersteinEDist_dirac_right measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm hm1.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    dsimp only [μ]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm1, lintegral_dirac' _ hm1]
    simp only [smul_eq_mul, edist_dist, Real.dist_eq]
    norm_num
    exact (ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
  exact ⟨hb_eq, by simpa using hpow_real 1, hvar, hmem, hw1⟩

/-- Concrete benchmark witness on `EuclideanSpace ℝ (Fin 2)`: for the equal-weight law on the
orthonormal basis vectors $e_0 = (1, 0)$ and $e_1 = (0, 1)$, the unique quadratic Fréchet
barycenter is $\frac{1}{2}(e_0 + e_1) = (\frac{1}{2}, \frac{1}{2})$ with quadratic Fréchet power
$\frac{1}{2}$. -/
theorem catZeroFrechetBarycenter_twoPoint_euclidean_fin2_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₁
    let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (e₀ + e₁)
    ∃ (inst : IsProbabilityMeasure μ)
      (hfin : ∃ x₀ : EuclideanSpace ℝ (Fin 2), TauCeti.frechetRadius 2 μ x₀ ≠ ⊤),
      @catZeroFrechetBarycenter _ _ _ _ _ _ μ inst hfin = m ∧
      (TauCeti.frechetPower 2 μ m).toReal = 1 / 2 := by
  intro e₀ e₁ μ m
  have inst : IsProbabilityMeasure μ := twoPoint_prob e₀ e₁
  have hpow (x : EuclideanSpace ℝ (Fin 2)) : TauCeti.frechetPower 2 μ x =
      ENNReal.ofReal ((1 / 2 : ℝ) * (dist x e₀ ^ 2 + dist x e₁ ^ 2)) := by
    have hm_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ edist x z ^ (2 : ℝ)) :=
      ((continuous_const.edist continuous_id).measurable).pow_const (2 : ℝ)
    rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat]
    dsimp only [μ]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm_meas, lintegral_dirac' _ hm_meas]
    simp only [smul_eq_mul, edist_dist, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow dist_nonneg]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  have hm_eq : midpoint ℝ e₀ e₁ = m := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, ← one_div]
  have he01 : dist e₀ e₁ ^ 2 = 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, e₀, e₁, Real.dist_eq]
    norm_num
  have hpow_m : (1 / 2 : ℝ) * (dist m e₀ ^ 2 + dist m e₁ ^ 2) = 1 / 2 := by
    have hap :=
      EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq m e₀ e₁
    rw [hm_eq, dist_self, div_pow, he01] at hap
    linarith
  have hfin : ∃ x₀ : EuclideanSpace ℝ (Fin 2), TauCeti.frechetRadius 2 μ x₀ ≠ ⊤ := by
    refine ⟨m, fun htop ↦ ?_⟩
    have hsq := frechetPower_two_eq_sq_frechetRadius μ m
    have htop2 : (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by simp
    rw [hpow m, htop, htop2] at hsq
    exact ENNReal.ofReal_ne_top hsq
  refine ⟨inst, hfin, ?_⟩
  have hm_ae (z : EuclideanSpace ℝ (Fin 2)) : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hbm : TauCeti.IsFrechetBarycenter 2 μ m := by
    rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top
      hm_ae]
    refine ⟨TauCeti.frechetRadius_ne_top_of_ne_top (by norm_num) μ hfin.choose_spec m, fun x ↦ ?_⟩
    rw [hpow m, hpow x, hpow_m]
    refine ENNReal.ofReal_le_ofReal ?_
    have hap :=
      EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq x e₀ e₁
    rw [hm_eq, div_pow, he01] at hap
    nlinarith [sq_nonneg (dist x m)]
  exact ⟨(eq_catZeroFrechetBarycenter_of_isFrechetBarycenter μ hfin hbm).symm,
    by rw [hpow m, hpow_m, ENNReal.toReal_ofReal (by norm_num)]⟩

end Witnesses

end Metric

end
