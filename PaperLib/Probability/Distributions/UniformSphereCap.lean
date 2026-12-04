module

public import PaperLib.Probability.Distributions.SymmetricBetaTruncation
public import PaperLib.Probability.StochasticGeometry.SphericalCap
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Exact Spherical-Cap Beta Formula and Sub-Gaussian Tail Bounds on the Unit Sphere

This module establishes the exact Beta-integral representation for spherical caps and linear
half-spaces under the uniform probability measure on the unit sphere $\mathbb{S}^{p-1} \subset
\mathbb{R}^p$ ($p \ge 2$), together with matching sub-Gaussian upper and lower tail bounds for
one-dimensional projections and maxima over independent uniform unit vectors:

1. **Exact spherical-cap polar-slice Beta formula**: defines the normalization constant
   `ProbabilityTheory.sphereBetaNormConst`, proves its positivity for $p \ge 2$, and establishes
   the exact Beta integral for linear half-spaces $\{u \in \mathbb{S}^{p-1} : x \le \langle u_0,
   u \rangle\}$, geodesic balls $\{u \in \mathbb{S}^{p-1} : \arccos\langle u_0, u \rangle \le
   r\}$, and `ProbabilityTheory.sphericalCap` on `ProbabilityTheory.RoundSphere`.
2. **Sub-Gaussian upper tail and union bound**: proves the sub-Gaussian tail estimate
   $\mu_{\mathbb{S}^{p-1}}(\{u : |\langle u, v \rangle| \ge t\}) \le 3 \exp(-p t^2 / 4)$ for
   all $p \ge 2$, unit vectors $v$, and $t \ge 0$, and deduces a logarithmic high-probability upper
   bound for $\max_{j < m} |\langle U_j, v \rangle|$.
3. **Matching spherical-cap lower bound and random alignment lower bound**: proves the complementary
   lower bound $\frac{1}{20} \exp(-2 p t^2) \le \mu_{\mathbb{S}^{p-1}}(\{u : |\langle u, v
   \rangle| \ge t\})$ for $t \in [0, 1/3]$, and deduces that for $1 < m \le \exp(c p)$ independent
   uniform unit vectors, $\max_{j < m} |\langle U_j, v \rangle| \ge c \sqrt{\log(m) / p}$ with
   probability at least $1 - \exp(-C m^\alpha)$ for explicit universal constants $c, C > 0$ and
   $\alpha \in (0, 1)$.
4. **Non-vacuity and sharpness witnesses**: concrete witnesses in dimension $p = 2$ and for $t > 1$.

## Main declarations

- `ProbabilityTheory.sphereBetaNormConst`, `ProbabilityTheory.sphereBetaNormConst_def`,
  `ProbabilityTheory.sphereBetaNormConst_pos`: Beta normalization constant for $\mathbb{S}^{p-1}$.
- `ProbabilityTheory.uniformSphereMeasure_real_inner_ge`,
  `ProbabilityTheory.uniformSphereMeasure_real_arccos_le`,
  `ProbabilityTheory.uniformSphereMeasure_real_sphericalCap_eq_betaIntegral`: exact polar-slice
  Beta integral formulas for half-spaces, geodesic balls, and `ProbabilityTheory.sphericalCap`.
- `ProbabilityTheory.uniformSphereMeasure_real_abs_inner_ge_le`,
  `ProbabilityTheory.exists_max_abs_inner_uniformSphereMeasure_le`: sub-Gaussian upper tail and
  maximum inner-product upper bound.
- `ProbabilityTheory.uniformSphereMeasure_real_abs_inner_ge_lower`,
  `ProbabilityTheory.exists_max_abs_inner_uniformSphereMeasure_ge`: matching spherical-cap lower
  bound and random alignment lower bound.
- `ProbabilityTheory.two_le_exp_two_fifths_mul_two`,
  `ProbabilityTheory.uniformSphereMeasure_real_abs_inner_ge_eq_zero_of_one_lt`,
  `ProbabilityTheory.exists_max_abs_inner_uniformSphereMeasure_ge_witness_two`: concrete
  non-vacuity and sharpness witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Exact Spherical-Cap Polar-Slice Beta Integral Formula -/

section ExactBetaFormula

/-- Normalization constant for the polar-slice Beta density on the unit sphere in $\mathbb{R}^p$:
$\Gamma(p/2) / (\sqrt{\pi}\,\Gamma((p - 1)/2))$. -/
def sphereBetaNormConst (p : ℕ) : ℝ :=
  Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2))

/-- Definitional unfolding of `ProbabilityTheory.sphereBetaNormConst`. -/
theorem sphereBetaNormConst_def (p : ℕ) :
    sphereBetaNormConst p =
      Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) :=
  rfl

/-- Positivity of `ProbabilityTheory.sphereBetaNormConst p` for every dimension $p \ge 2$. -/
theorem sphereBetaNormConst_pos {p : ℕ} (hp : 2 ≤ p) : 0 < sphereBetaNormConst p := by
  rw [sphereBetaNormConst_def]
  have hp2 : (0 : ℝ) < (p : ℝ) / 2 := by
    have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
    linarith
  have hp1 : (0 : ℝ) < ((p : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
    linarith
  exact div_pos (Real.Gamma_pos_of_pos hp2)
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos hp1))

private lemma intervalIntegrable_one_sub_sq_rpow_of_mem {c u v : ℝ} (hc : 0 < c)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (c - 1)) volume u v := by
  have h11 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (c - 1)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow hc)
  refine h11.mono_set (Set.uIcc_subset_uIcc ?_ ?_) <;>
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exacts [hu, hv]

private lemma sphereBetaNormConst_mul_two_rpow_mul_beta {p : ℕ} (hp : 2 ≤ p) :
    sphereBetaNormConst p *
        ((2 : ℝ) ^ (2 * (((p : ℝ) - 1) / 2) - 1) *
          beta (((p : ℝ) - 1) / 2) (((p : ℝ) - 1) / 2)) = 1 := by
  set c : ℝ := ((p : ℝ) - 1) / 2
  have hc : 0 < c := by
    have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
    dsimp [c]
    linarith
  have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hc
  have hhalf : c + 1 / 2 = (p : ℝ) / 2 := by dsimp [c]; ring
  have hcc : c + c = 2 * c := by ring
  have hpow : (2 : ℝ) ^ (1 - 2 * c) * (2 : ℝ) ^ (2 * c - 1) = 1 := by
    rw [← Real.rpow_add two_pos]
    ring_nf
    exact Real.rpow_zero 2
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hG2c : Real.Gamma (2 * c) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hhalf] at hdup
  rw [sphereBetaNormConst_def, ProbabilityTheory.beta, hcc]
  change (Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma c)) *
      ((2 : ℝ) ^ (2 * c - 1) * (Real.Gamma c * Real.Gamma c / Real.Gamma (2 * c))) = 1
  field_simp [hpi, hGc, hG2c]
  calc
    Real.Gamma ((p : ℝ) / 2) * Real.Gamma c * (2 : ℝ) ^ (2 * c - 1)
        = (Real.Gamma c * Real.Gamma ((p : ℝ) / 2)) * (2 : ℝ) ^ (2 * c - 1) := by ring
    _ = (Real.Gamma (2 * c) * (2 : ℝ) ^ (1 - 2 * c) * Real.sqrt Real.pi) *
          (2 : ℝ) ^ (2 * c - 1) := by rw [hdup]
    _ = Real.sqrt Real.pi * Real.Gamma (2 * c) *
          ((2 : ℝ) ^ (1 - 2 * c) * (2 : ℝ) ^ (2 * c - 1)) := by ring
    _ = Real.sqrt Real.pi * Real.Gamma (2 * c) := by rw [hpow, mul_one]

/-- Exact Beta-integral formula for the uniform measure of a linear half-space on the unit sphere
in $\mathbb{R}^p$ ($p \ge 2$). -/
theorem uniformSphereMeasure_real_inner_ge
    {p : ℕ} (hp : 2 ≤ p)
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
          x ≤ ⟪(u₀ : EuclideanSpace ℝ (Fin p)), (u : EuclideanSpace ℝ (Fin p))⟫} =
      ∫ t in x..1, sphereBetaNormConst p * (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) := by
  let E := EuclideanSpace ℝ (Fin p)
  have hd : 2 ≤ Module.finrank ℝ E := by simpa [E] using hp
  have _ : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure (E := E)
  set c : ℝ := ((p : ℝ) - 1) / 2
  have hc : 0 < c := by
    have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
    dsimp [c]
    linarith
  let _ := isProbabilityMeasureBeta hc hc
  let ν : Measure ℝ := (betaMeasure c c).map (fun y ↦ -1 + 2 * y)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hν_neg : ν.IsNegInvariant := TauCeti.Probability.isNegInvariant_map_centered_betaMeasure c
  let Y : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ ⟪(u₀ : E), (u : E)⟫
  have hY_meas : Measurable Y := by fun_prop
  have hmap : (uniformSphereMeasure E).map Y = ν := by
    have h := TauCeti.Probability.map_inner_uniformSphereMeasure hd (u₀ : E)
    rw [norm_eq_of_mem_sphere u₀] at h
    simpa [E, Y, ν, c] using h
  have hlhs : (uniformSphereMeasure E).real {u : Metric.sphere (0 : E) 1 | x ≤ Y u} =
      1 - TauCeti.regularizedIncompleteBeta c c ((x + 1) / 2) := by
    have hpre : {u : Metric.sphere (0 : E) 1 | x ≤ Y u} = Y ⁻¹' Set.Ici x := rfl
    have hpre_neg : (fun y : ℝ ↦ -y) ⁻¹' Set.Ici x = Set.Iic (-x) := by
      ext y
      simp
    have hneg_map : ν.map (fun y : ℝ ↦ -y) = ν := hν_neg.neg_eq_self
    rw [hpre, ← map_measureReal_apply hY_meas measurableSet_Ici, hmap]
    calc
      ν.real (Set.Ici x)
          = (ν.map (fun y : ℝ ↦ -y)).real (Set.Ici x) := by rw [hneg_map]
      _ = ν.real ((fun y : ℝ ↦ -y) ⁻¹' Set.Ici x) :=
          map_measureReal_apply measurable_neg measurableSet_Ici
      _ = ν.real (Set.Iic (-x)) := by rw [hpre_neg]
      _ = TauCeti.regularizedIncompleteBeta c c ((-x + 1) / 2) :=
          measureReal_Iic_centered_betaMeasure hc (-x)
      _ = 1 - TauCeti.regularizedIncompleteBeta c c ((x + 1) / 2) := by
          rw [TauCeti.regularizedIncompleteBeta_symm hc hc ((-x + 1) / 2),
            show 1 - (-x + 1) / 2 = (x + 1) / 2 by ring]
  have hexp : (((p : ℝ) - 3) / 2) = c - 1 := by dsimp [c]; ring
  have hneg1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hone : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_one_sub_sq_rpow_of_mem hc hneg1 hx)
    (intervalIntegrable_one_sub_sq_rpow_of_mem hc hx hone)
  rw [integral_one_sub_sq_rpow_eq_regularizedIncompleteBeta hc hx,
    integral_one_sub_sq_rpow_eq_regularizedIncompleteBeta hc hone] at hadd
  have hreg1 : TauCeti.regularizedIncompleteBeta c c (((1 : ℝ) + 1) / 2) = 1 := by
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
    exact TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hc.le hc le_rfl
  rw [hreg1, mul_one] at hadd
  have hint_x1 : ∫ t in x..1, (1 - t ^ 2) ^ (c - 1) =
      (2 : ℝ) ^ (2 * c - 1) * beta c c *
        (1 - TauCeti.regularizedIncompleteBeta c c ((x + 1) / 2)) := by
    linarith
  rw [hlhs]
  simp_rw [hexp]
  rw [intervalIntegral.integral_const_mul, hint_x1, ← mul_assoc,
    sphereBetaNormConst_mul_two_rpow_mul_beta hp, one_mul]

/-- Exact Beta-integral formula for the uniform measure of a geodesic ball
$\{u \in \mathbb{S}^{p-1} : \arccos\langle u_0, u \rangle \le r\}$ for $r \in [0, \pi]$. -/
theorem uniformSphereMeasure_real_arccos_le
    {p : ℕ} (hp : 2 ≤ p)
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) Real.pi) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
          Real.arccos
            ⟪(u₀ : EuclideanSpace ℝ (Fin p)), (u : EuclideanSpace ℝ (Fin p))⟫ ≤ r} =
      ∫ t in (Real.cos r)..1, sphereBetaNormConst p * (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) := by
  have hcos : Real.cos r ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos r, Real.cos_le_one r⟩
  have hset :
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
        Real.arccos ⟪(u₀ : EuclideanSpace ℝ (Fin p)), (u : EuclideanSpace ℝ (Fin p))⟫ ≤ r} =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
        Real.cos r ≤ ⟪(u₀ : EuclideanSpace ℝ (Fin p)), (u : EuclideanSpace ℝ (Fin p))⟫} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    have hy : ⟪(u₀ : EuclideanSpace ℝ (Fin p)), (u : EuclideanSpace ℝ (Fin p))⟫ ∈
        Set.Icc (-1 : ℝ) 1 := by
      have h := abs_real_inner_le_norm
        (u₀ : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin p))
      rw [norm_eq_of_mem_sphere u₀, norm_eq_of_mem_sphere u, mul_one] at h
      exact abs_le.mp h
    constructor
    · intro harc
      have hle := Real.antitoneOn_cos
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hr harc
      rwa [Real.cos_arccos hy.1 hy.2] at hle
    · intro hle
      exact (Real.arccos_le_arccos hle).trans_eq (Real.arccos_cos hr.1 hr.2)
  rw [hset]
  exact uniformSphereMeasure_real_inner_ge hp u₀ hcos

/-- Bridge between `PaperLib.ProbabilityTheory.sphericalCap` on
`PaperLib.ProbabilityTheory.RoundSphere` and the polar-slice Beta integral. -/
theorem uniformSphereMeasure_real_sphericalCap_eq_betaIntegral
    (n : ℕ) (u₀ : RoundSphere n) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) Real.pi) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).real (sphericalCap u₀ r) =
      ∫ t in (Real.cos r)..1,
        sphereBetaNormConst (n + 2) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) := by
  have hexp : ∀ t : ℝ,
      sphereBetaNormConst (n + 2) * (1 - t ^ 2) ^ ((((n + 2 : ℕ) : ℝ) - 3) / 2) =
        sphereBetaNormConst (n + 2) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) := by
    intro t
    congr 2
    push_cast
    ring
  simpa only [sphericalCap_def, sphereGeodesicDist_def, hexp] using
    uniformSphereMeasure_real_arccos_le (by omega : 2 ≤ n + 2) u₀ hr

end ExactBetaFormula

/-! ### 2. Sub-Gaussian Upper Tail Bound on the Unit Sphere -/

section SubGaussianUpper

private lemma uniformSphereMeasure_real_abs_inner_eq_two_mul
    {p : ℕ} (hp : 2 ≤ p) (v : EuclideanSpace ℝ (Fin p)) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
          t ≤ |⟪(u : EuclideanSpace ℝ (Fin p)), v⟫|} =
      2 * (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
          t ≤ ⟪v, (u : EuclideanSpace ℝ (Fin p))⟫} := by
  let E := EuclideanSpace ℝ (Fin p)
  have hd : 2 ≤ Module.finrank ℝ E := by simpa [E] using hp
  have _ : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure (E := E)
  set c : ℝ := ((p : ℝ) - 1) / 2
  have hc : 0 < c := by
    have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
    dsimp [c]
    linarith
  let _ := isProbabilityMeasureBeta hc hc
  let ν : Measure ℝ := (betaMeasure c c).map (fun x ↦ -1 + 2 * x)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hν_neg : ν.IsNegInvariant := TauCeti.Probability.isNegInvariant_map_centered_betaMeasure c
  let Y : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ ⟪v, (u : E)⟫
  have hY_meas : Measurable Y := by fun_prop
  have hmap : (uniformSphereMeasure E).map Y = ν := by
    have h := TauCeti.Probability.map_inner_uniformSphereMeasure hd v
    rw [hv] at h
    simpa [E, Y, ν, c] using h
  have hset1 : {u : Metric.sphere (0 : E) 1 | t ≤ |⟪(u : E), v⟫|} =
      Y ⁻¹' {y : ℝ | t ≤ |y|} := by
    ext u
    simp [Y, real_inner_comm]
  have hset2 : {u : Metric.sphere (0 : E) 1 | t ≤ ⟪v, (u : E)⟫} = Y ⁻¹' Set.Ici t := rfl
  have hmeas_abs : MeasurableSet {y : ℝ | t ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [hset1, hset2, ← map_measureReal_apply hY_meas hmeas_abs,
    ← map_measureReal_apply hY_meas measurableSet_Ici, hmap]
  have hIci : ν.real (Set.Ici t) = ν.real (Set.Iic (-t)) := by
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Set.Ici t = Set.Iic (-t) := by
      ext y
      simp
    have hneg_map : ν.map (fun y : ℝ ↦ -y) = ν := hν_neg.neg_eq_self
    calc
      ν.real (Set.Ici t)
          = (ν.map (fun y : ℝ ↦ -y)).real (Set.Ici t) := by rw [hneg_map]
      _ = ν.real ((fun y : ℝ ↦ -y) ⁻¹' Set.Ici t) :=
          map_measureReal_apply measurable_neg measurableSet_Ici
      _ = ν.real (Set.Iic (-t)) := by rw [hpre]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have huniv : {y : ℝ | (0 : ℝ) ≤ |y|} = Set.univ := by
      ext y
      simp [abs_nonneg]
    have hsymm := TauCeti.regularizedIncompleteBeta_symm hc hc (1 / 2)
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at hsymm
    have hhalf_val : TauCeti.regularizedIncompleteBeta c c (1 / 2) = 1 / 2 := by linarith
    rw [huniv, probReal_univ, hIci, neg_zero, measureReal_Iic_centered_betaMeasure hc 0,
      zero_add, hhalf_val]
    ring
  · have hunion : {y : ℝ | t ≤ |y|} = Set.Iic (-t) ∪ Set.Ici t := by
      ext y
      simp [le_abs', or_comm]
    have hdisj : Disjoint (Set.Iic (-t)) (Set.Ici t) :=
      Set.Iic_disjoint_Ici.mpr (by linarith)
    rw [hunion, measureReal_union hdisj measurableSet_Ici, hIci]
    ring

private lemma uniformSphereMeasure_real_abs_inner_eq_two_arccos_div_pi
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          t ≤ |⟪(u : EuclideanSpace ℝ (Fin 2)), v⟫|} =
      2 * (Real.arccos t / Real.pi) := by
  let v₀ : RoundSphere 0 := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  rw [uniformSphereMeasure_real_abs_inner_eq_two_mul (by norm_num) v hv ht0]
  let r := Real.arccos t
  have hr0 : 0 ≤ r := Real.arccos_nonneg t
  have hrpi : r ≤ Real.pi := (Real.arccos_le_pi_div_two.mpr ht0).trans (half_le_self Real.pi_pos.le)
  have hcap :
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        t ≤ ⟪v, (u : EuclideanSpace ℝ (Fin 2))⟫} = sphericalCap v₀ r := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_sphericalCap_iff, sphereGeodesicDist_def]
    have hy : ⟪(v₀ : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫ ∈
        Set.Icc (-1 : ℝ) 1 := by
      have h := abs_real_inner_le_norm
        (v₀ : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2))
      rw [norm_eq_of_mem_sphere v₀, norm_eq_of_mem_sphere u, mul_one] at h
      exact abs_le.mp h
    constructor
    · intro hle
      exact Real.arccos_le_arccos hle
    · intro harc
      have hle := Real.antitoneOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        ⟨hr0, hrpi⟩ harc
      rwa [Real.cos_arccos hy.1 hy.2, Real.cos_arccos (by linarith) ht1] at hle
  rw [hcap, uniformSphereMeasure_real_sphericalCap 0 v₀ ⟨hr0, hrpi⟩,
    sinPowIntegral_zero_dim, sinPowIntegral_zero_dim]

private lemma uniformSphereMeasure_real_abs_inner_eq_integral_ratio
    {p : ℕ} (hp : 2 ≤ p) (v : EuclideanSpace ℝ (Fin p)) (hv : ‖v‖ = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
          t ≤ |⟪(u : EuclideanSpace ℝ (Fin p)), v⟫|} =
      (∫ s in t..1, (1 - s ^ 2) ^ (((p : ℝ) - 3) / 2)) /
        (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (((p : ℝ) - 3) / 2)) := by
  let E := EuclideanSpace ℝ (Fin p)
  have hd : 2 ≤ Module.finrank ℝ E := by simpa [E] using hp
  have _ : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure (E := E)
  let v₀ : Metric.sphere (0 : E) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  set m : ℝ := ((p : ℝ) - 3) / 2
  have hnorm_eq : 2 * sphereBetaNormConst p = (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m)⁻¹ := by
    have h0 := uniformSphereMeasure_real_abs_inner_eq_two_mul hp v hv le_rfl
    have huniv : {u : Metric.sphere (0 : E) 1 | (0 : ℝ) ≤ |⟪(u : E), v⟫|} = Set.univ := by
      ext u
      simp [abs_nonneg]
    have hinner0 : {u : Metric.sphere (0 : E) 1 | (0 : ℝ) ≤ ⟪v, (u : E)⟫} =
        {u : Metric.sphere (0 : E) 1 | (0 : ℝ) ≤ ⟪(v₀ : E), (u : E)⟫} := rfl
    rw [huniv, probReal_univ, hinner0,
      uniformSphereMeasure_real_inner_ge hp v₀ ⟨by norm_num, zero_le_one⟩] at h0
    change 1 = 2 * ∫ s in (0 : ℝ)..1, sphereBetaNormConst p * (1 - s ^ 2) ^ m at h0
    rw [intervalIntegral.integral_const_mul] at h0
    exact eq_inv_of_mul_eq_one_left (by linarith)
  rw [uniformSphereMeasure_real_abs_inner_eq_two_mul hp v hv ht0]
  have hinner : {u : Metric.sphere (0 : E) 1 | t ≤ ⟪v, (u : E)⟫} =
      {u : Metric.sphere (0 : E) 1 | t ≤ ⟪(v₀ : E), (u : E)⟫} := rfl
  rw [hinner, uniformSphereMeasure_real_inner_ge hp v₀ ⟨by linarith, ht1⟩]
  change 2 * ∫ s in t..1, sphereBetaNormConst p * (1 - s ^ 2) ^ m =
    (∫ s in t..1, (1 - s ^ 2) ^ m) / (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m)
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, hnorm_eq, inv_mul_eq_div]

private lemma uniformSphereMeasure_real_abs_inner_ge_le_two
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          t ≤ |⟪(u : EuclideanSpace ℝ (Fin 2)), v⟫|} ≤
      3 * Real.exp (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ) * t ^ 2) := by
  rw [uniformSphereMeasure_real_abs_inner_eq_two_arccos_div_pi v hv ht0 ht1]
  have hr0 : 0 ≤ Real.arccos t := Real.arccos_nonneg t
  have hrpi2 : Real.arccos t ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr ht0
  have hsin : (2 / Real.pi) * Real.arccos t ≤ Real.sin (Real.arccos t) :=
    Real.mul_le_sin hr0 hrpi2
  rw [Real.sin_arccos t] at hsin
  have hexp1 : 1 - t ^ 2 ≤ Real.exp (-t ^ 2) := by linarith [Real.add_one_le_exp (-t ^ 2)]
  have hsqrt : Real.sqrt (1 - t ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ) * t ^ 2) := by
    have hexp_sq : Real.exp (-t ^ 2) = (Real.exp (-t ^ 2 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc
      Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (Real.exp (-t ^ 2)) := Real.sqrt_le_sqrt hexp1
      _ = Real.sqrt ((Real.exp (-t ^ 2 / 2)) ^ 2) := by rw [hexp_sq]
      _ = Real.exp (-t ^ 2 / 2) := Real.sqrt_sq (Real.exp_pos _).le
      _ = Real.exp (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ) * t ^ 2) := by
          congr 1
          norm_num
          ring
  have hmul : 2 * (Real.arccos t / Real.pi) ≤ Real.sqrt (1 - t ^ 2) := by
    calc
      2 * (Real.arccos t / Real.pi) = (2 / Real.pi) * Real.arccos t := by ring
      _ ≤ Real.sqrt (1 - t ^ 2) := hsin
  have hexp_pos : 0 < Real.exp (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ) * t ^ 2) := Real.exp_pos _
  linarith [hmul.trans hsqrt]

private lemma integral_one_sub_sq_rpow_ge_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    1 / (2 * Real.sqrt p) ≤ ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (((p : ℝ) - 3) / 2) := by
  set m : ℝ := ((p : ℝ) - 3) / 2
  have hm : 0 ≤ m := by
    have : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp
    dsimp [m]
    linarith
  have hp_pos : (0 : ℝ) < p := by positivity
  set a : ℝ := 1 / Real.sqrt p
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ p))
    exact div_le_one_of_le₀ h1 (Real.sqrt_nonneg p)
  have hcont : Continuous (fun s : ℝ ↦ (1 - s ^ 2) ^ m) :=
    (continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr hm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (0 : ℝ) a) (hcont.intervalIntegrable a (1 : ℝ))
  have htail : 0 ≤ ∫ s in a..1, (1 - s ^ 2) ^ m :=
    intervalIntegral.integral_nonneg ha1 fun s hs ↦
      Real.rpow_nonneg (by nlinarith [hs.1, hs.2, ha0]) m
  have hhead : a * (1 - 1 / (p : ℝ)) ^ m ≤ ∫ s in (0 : ℝ)..a, (1 - s ^ 2) ^ m := by
    have hmono := intervalIntegral.integral_mono_on ha0
      ((continuous_const (y := (1 - 1 / (p : ℝ)) ^ m)).intervalIntegrable (μ := volume) (0 : ℝ) a)
      (hcont.intervalIntegrable (μ := volume) (0 : ℝ) a) fun s hs ↦ ?_
    · simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
    · have ha_sq : a ^ 2 = 1 / (p : ℝ) := by
        dsimp [a]
        rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
      have hs_sq : s ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [hs.1]) hs.2
      have hbase : 0 ≤ 1 - 1 / (p : ℝ) := by
        have : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
        rw [sub_nonneg]
        exact div_le_one_of_le₀ this hp_pos.le
      exact Real.rpow_le_rpow hbase (by linarith) hm
  let k : ℕ := p / 2
  have hmk : m ≤ (k : ℝ) := by
    have hnat : p - 3 ≤ 2 * k := by dsimp [k]; omega
    have hcast : ((p - 3 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_sub (by omega : 3 ≤ p)] at hcast
    push_cast at hcast
    dsimp [m]
    linarith
  have hbase_pos : 0 < 1 - 1 / (p : ℝ) := by
    have : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    rw [sub_pos]
    exact (div_lt_one hp_pos).mpr this
  have hbase_le : 1 - 1 / (p : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have hrpow_ge : (1 / 2 : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ m := by
    have h1 : (1 - 1 / (p : ℝ)) ^ (k : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ m :=
      Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hmk
    have h2 : (1 / 2 : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ k := by
      have hbern := one_add_mul_le_pow (a := -(1 / (p : ℝ))) (by
        have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ p)) hp_pos.le
        linarith) k
      have hk_le : (k : ℝ) ≤ (p : ℝ) / 2 := by
        have hnat : 2 * k ≤ p := Nat.mul_div_le p 2
        have hcast : ((2 * k : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hnat
        push_cast at hcast
        linarith
      have hdiv : (k : ℝ) / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp_pos).2 (by linarith)
      have heq : 1 + (k : ℝ) * -(1 / (p : ℝ)) = 1 - (k : ℝ) / (p : ℝ) := by ring
      have heq1 : 1 + (-(1 / (p : ℝ))) = 1 - 1 / (p : ℝ) := by ring
      rw [heq, heq1] at hbern
      linarith
    rw [Real.rpow_natCast] at h1
    exact h2.trans h1
  have hmul : 1 / (2 * Real.sqrt p) ≤ a * (1 - 1 / (p : ℝ)) ^ m := by
    calc
      1 / (2 * Real.sqrt p) = a * (1 / 2) := by dsimp [a]; ring
      _ ≤ a * (1 - 1 / (p : ℝ)) ^ m := mul_le_mul_of_nonneg_left hrpow_ge ha0
  change 1 / (2 * Real.sqrt p) ≤ ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m
  linarith

/-- Sub-Gaussian upper tail bound for any unit-vector projection of the uniform sphere measure in
dimension $p \ge 2$:
$\mu_{\mathbb{S}^{p-1}}(\{u : |\langle u, v \rangle| \ge t\}) \le 3 \exp(-p t^2 / 4)$. -/
theorem uniformSphereMeasure_real_abs_inner_ge_le
    {p : ℕ} (hp : 2 ≤ p) (v : EuclideanSpace ℝ (Fin p)) (hv : ‖v‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
          t ≤ |⟪(u : EuclideanSpace ℝ (Fin p)), v⟫|} ≤
      3 * Real.exp (-(1 / 4 : ℝ) * (p : ℝ) * t ^ 2) := by
  let E := EuclideanSpace ℝ (Fin p)
  have hd : 2 ≤ Module.finrank ℝ E := by simpa [E] using hp
  have _ : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure (E := E)
  rcases lt_or_ge 1 t with ht1 | ht1
  · have hempty : {u : Metric.sphere (0 : E) 1 | t ≤ |⟪(u : E), v⟫|} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hcs := abs_real_inner_le_norm (u : E) v
      rw [norm_eq_of_mem_sphere u, hv, mul_one] at hcs
      exact hcs.trans_lt ht1
    rw [hempty, measureReal_empty]
    positivity
  rcases eq_or_lt_of_le hp with rfl | hp3
  · exact uniformSphereMeasure_real_abs_inner_ge_le_two v hv ht ht1
  rcases lt_or_ge t (1 / Real.sqrt p) with htsmall | htlarge
  · have hprob : (uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 | t ≤ |⟪(u : E), v⟫|} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hp_pos : (0 : ℝ) < p := by positivity
    have hsq : t ^ 2 ≤ 1 / (p : ℝ) := by
      have h1 := sq_le_sq' (by linarith [htsmall]) htsmall.le
      rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le] at h1
      exact h1
    have hpt : (p : ℝ) * t ^ 2 ≤ 1 := by
      rw [← le_div_iff₀' hp_pos]
      exact hsq
    have hexp_le : -(1 / 4 : ℝ) ≤ -(1 / 4 : ℝ) * (p : ℝ) * t ^ 2 := by nlinarith
    have hexp1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hexp2 : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-(1 / 4 : ℝ) * (p : ℝ) * t ^ 2) :=
      Real.exp_le_exp.mpr hexp_le
    linarith
  · have hp_pos : (0 : ℝ) < p := by positivity
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) htlarge
    set m : ℝ := ((p : ℝ) - 3) / 2
    have hm : 0 ≤ m := by
      have : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp3
      dsimp [m]
      linarith
    set J_num : ℝ := ∫ s in t..1, (1 - s ^ 2) ^ m
    set J_den : ℝ := ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m
    have hden_ge : 1 / (2 * Real.sqrt p) ≤ J_den :=
      integral_one_sub_sq_rpow_ge_of_three_le hp3
    have hden_pos : 0 < J_den := lt_of_lt_of_le (by positivity) hden_ge
    have hcont : Continuous (fun s : ℝ ↦ (1 - s ^ 2) ^ m) :=
      (continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr hm
    have hcont_mul : Continuous (fun s : ℝ ↦ s * (1 - s ^ 2) ^ m) :=
      continuous_id.mul hcont
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp3
      linarith
    have hnum_le : J_num ≤ (1 - t ^ 2) ^ (((p : ℝ) - 1) / 2) / (((p : ℝ) - 1) * t) := by
      have hmono := intervalIntegral.integral_mono_on ht1
        (hcont.intervalIntegrable (μ := volume) t (1 : ℝ))
        ((hcont_mul.intervalIntegrable (μ := volume) t (1 : ℝ)).const_mul t⁻¹) fun s hs ↦ ?_
      · have hc : 0 < ((p : ℝ) - 1) / 2 := by
          have : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp3
          linarith
        have hexp_c : ((p : ℝ) - 1) / 2 - 1 = m := by dsimp [m]; ring
        have h2c : 2 * (((p : ℝ) - 1) / 2) = (p : ℝ) - 1 := by ring
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont_mul.intervalIntegrable (-1 : ℝ) t) (hcont_mul.intervalIntegrable t (1 : ℝ))
        have hint1 := integral_mul_one_sub_sq_rpow hc ⟨by linarith, ht1⟩
        have hint2 := integral_mul_one_sub_sq_rpow hc ⟨by norm_num, le_rfl⟩
        simp_rw [hexp_c, h2c] at hint1 hint2
        rw [hint1, hint2] at hadd
        have hzero : (1 - (1 : ℝ) ^ 2) ^ (((p : ℝ) - 1) / 2) = 0 := by
          norm_num [hc.ne']
        rw [hzero, zero_div, neg_zero] at hadd
        have hsub : ∫ s in t..1, s * (1 - s ^ 2) ^ m =
            (1 - t ^ 2) ^ (((p : ℝ) - 1) / 2) / ((p : ℝ) - 1) := by linarith
        rw [intervalIntegral.integral_const_mul, hsub] at hmono
        calc
          J_num ≤ t⁻¹ * ((1 - t ^ 2) ^ (((p : ℝ) - 1) / 2) / ((p : ℝ) - 1)) := hmono
          _ = (1 - t ^ 2) ^ (((p : ℝ) - 1) / 2) / (((p : ℝ) - 1) * t) := by
              field_simp [hp1_pos.ne', ht_pos.ne']
      · have hnn : 0 ≤ (1 - s ^ 2) ^ m := Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) m
        have h1s : 1 ≤ t⁻¹ * s := (one_le_inv_mul₀ ht_pos).2 hs.1
        calc
          (1 - s ^ 2) ^ m = 1 * (1 - s ^ 2) ^ m := (one_mul _).symm
          _ ≤ (t⁻¹ * s) * (1 - s ^ 2) ^ m := mul_le_mul_of_nonneg_right h1s hnn
          _ = t⁻¹ * (s * (1 - s ^ 2) ^ m) := by ring
    have hprob_eq : (uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 | t ≤ |⟪(u : E), v⟫|} = J_num / J_den :=
      uniformSphereMeasure_real_abs_inner_eq_integral_ratio hp v hv ht ht1
    have hpref : 2 * Real.sqrt p / (((p : ℝ) - 1) * t) ≤ 3 := by
      have htinv : t⁻¹ ≤ Real.sqrt p := by
        rw [inv_le_comm₀ ht_pos (Real.sqrt_pos.mpr hp_pos)]
        simpa [one_div] using htlarge
      have hp3_real : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp3
      calc
        2 * Real.sqrt p / (((p : ℝ) - 1) * t)
            = 2 * (Real.sqrt p * t⁻¹) / ((p : ℝ) - 1) := by
              field_simp [hp1_pos.ne', ht_pos.ne']
        _ ≤ 2 * (Real.sqrt p * Real.sqrt p) / ((p : ℝ) - 1) := by
            gcongr
        _ = 2 * (p : ℝ) / ((p : ℝ) - 1) := by rw [Real.mul_self_sqrt hp_pos.le]
        _ ≤ 3 := by
            rw [div_le_iff₀ hp1_pos]
            linarith
    have hexp_bound : (1 - t ^ 2) ^ (((p : ℝ) - 1) / 2) ≤
        Real.exp (-(1 / 4 : ℝ) * (p : ℝ) * t ^ 2) := by
      have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
      have h1t_exp : 1 - t ^ 2 ≤ Real.exp (-t ^ 2) := by linarith [Real.add_one_le_exp (-t ^ 2)]
      have hc_nn : 0 ≤ ((p : ℝ) - 1) / 2 := by linarith
      have hrpow_exp : (1 - t ^ 2) ^ (((p : ℝ) - 1) / 2) ≤
          Real.exp (-(((p : ℝ) - 1) / 2) * t ^ 2) := by
        calc
          (1 - t ^ 2) ^ (((p : ℝ) - 1) / 2)
              ≤ (Real.exp (-t ^ 2)) ^ (((p : ℝ) - 1) / 2) :=
                Real.rpow_le_rpow h1t h1t_exp hc_nn
          _ = Real.exp (-t ^ 2 * (((p : ℝ) - 1) / 2)) := (Real.exp_mul _ _).symm
          _ = Real.exp (-(((p : ℝ) - 1) / 2) * t ^ 2) := by ring_nf
      have hp3_real : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp3
      have hrate : -(((p : ℝ) - 1) / 2) * t ^ 2 ≤ -(1 / 4 : ℝ) * (p : ℝ) * t ^ 2 := by
        have h1 : (1 / 4 : ℝ) * (p : ℝ) ≤ ((p : ℝ) - 1) / 2 := by linarith
        nlinarith [sq_nonneg t]
      exact hrpow_exp.trans (Real.exp_le_exp.mpr hrate)
    have hnum_nn : 0 ≤ (1 - t ^ 2) ^ (((p : ℝ) - 1) / 2) :=
      Real.rpow_nonneg (by nlinarith) _
    rw [hprob_eq]
    calc
      J_num / J_den
          ≤ ((1 - t ^ 2) ^ (((p : ℝ) - 1) / 2) / (((p : ℝ) - 1) * t)) /
              (1 / (2 * Real.sqrt p)) := by
            gcongr
      _ = (2 * Real.sqrt p / (((p : ℝ) - 1) * t)) * (1 - t ^ 2) ^ (((p : ℝ) - 1) / 2) := by
            have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
            field_simp [hsp, hp1_pos.ne', ht_pos.ne']
      _ ≤ 3 * Real.exp (-(1 / 4 : ℝ) * (p : ℝ) * t ^ 2) := by
            gcongr

/-- Logarithmic high-probability upper bound for the maximum absolute inner product of `m`
independent uniform unit vectors in $\mathbb{R}^p$ ($p \ge 2$) with any unit vector `v`. -/
theorem exists_max_abs_inner_uniformSphereMeasure_le :
    ∃ C > 0, ∀ {p : ℕ}, 2 ≤ p → ∀ {m : ℕ}, 0 < m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {U : Fin m → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1},
        (∀ j, Measurable (U j)) →
        iIndepFun U P →
        (∀ j, P.map (U j) = uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) →
        ∀ (v : EuclideanSpace ℝ (Fin p)), ‖v‖ = 1 →
        ∀ {η : ℝ}, η ∈ Set.Ioo (0 : ℝ) 1 →
        1 - η ≤ P.real {ω | ∀ j : Fin m,
          |⟪(U j ω : EuclideanSpace ℝ (Fin p)), v⟫| ≤
            C * Real.sqrt (Real.log (2 * (m : ℝ) / η) / (p : ℝ))} := by
  refine ⟨3, by norm_num, ?_⟩
  intro p hp m hm Ω _ P _ U hU_meas _ hU_law v hv η hη
  let E := EuclideanSpace ℝ (Fin p)
  have hd : 2 ≤ Module.finrank ℝ E := by simpa [E] using hp
  have _ : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure (E := E)
  set t : ℝ := 3 * Real.sqrt (Real.log (2 * (m : ℝ) / η) / (p : ℝ))
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hp_pos : (0 : ℝ) < p := by positivity
  have harg_ge : 1 ≤ 2 * (m : ℝ) / η := by
    rw [le_div_iff₀ hη.1]
    linarith [hη.2]
  have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) / η) := Real.log_nonneg harg_ge
  have ht_nn : 0 ≤ t := by positivity
  let good : Set Ω := {ω | ∀ j : Fin m, |⟪(U j ω : E), v⟫| ≤ t}
  let bad : Fin m → Set Ω := fun j ↦ {ω | t ≤ |⟪(U j ω : E), v⟫|}
  have hgood_meas : MeasurableSet good := by
    have heq : good = ⋂ j : Fin m, {ω | |⟪(U j ω : E), v⟫| ≤ t} := by
      ext ω
      simp [good]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    exact measurableSet_le (continuous_abs.comp (continuous_subtype_val.inner continuous_const)
      |>.measurable.comp (hU_meas j)) measurable_const
  have hcompl_sub : goodᶜ ⊆ ⋃ j : Fin m, bad j := by
    intro ω hω
    simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨j, hj⟩ := hω
    exact Set.mem_iUnion.mpr ⟨j, hj.le⟩
  have hbad_meas : MeasurableSet {u : Metric.sphere (0 : E) 1 | t ≤ |⟪(u : E), v⟫|} :=
    measurableSet_le measurable_const
      (continuous_abs.comp (continuous_subtype_val.inner continuous_const)).measurable
  have hbad_le : ∀ j : Fin m, P.real (bad j) ≤ 3 * Real.exp (-(1 / 4 : ℝ) * (p : ℝ) * t ^ 2) := by
    intro j
    have hpre : bad j = U j ⁻¹' {u : Metric.sphere (0 : E) 1 | t ≤ |⟪(u : E), v⟫|} := rfl
    rw [hpre, ← map_measureReal_apply (hU_meas j) hbad_meas, hU_law j]
    exact uniformSphereMeasure_real_abs_inner_ge_le hp v hv t ht_nn
  have hexp_val : Real.exp (-(1 / 4 : ℝ) * (p : ℝ) * t ^ 2) ≤ (η / (2 * (m : ℝ))) ^ 2 := by
    have hsq : t ^ 2 = 9 * (Real.log (2 * (m : ℝ) / η) / (p : ℝ)) := by
      dsimp [t]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hp_pos.le)]
      norm_num
    have hexp_arg : -(1 / 4 : ℝ) * (p : ℝ) * t ^ 2 ≤ -2 * Real.log (2 * (m : ℝ) / η) := by
      rw [hsq]
      have hsimpl : -(1 / 4 : ℝ) * (p : ℝ) * (9 * (Real.log (2 * (m : ℝ) / η) / (p : ℝ))) =
          -(9 / 4 : ℝ) * Real.log (2 * (m : ℝ) / η) := by
        field_simp [hp_pos.ne']
      rw [hsimpl]
      nlinarith
    calc
      Real.exp (-(1 / 4 : ℝ) * (p : ℝ) * t ^ 2)
          ≤ Real.exp (-2 * Real.log (2 * (m : ℝ) / η)) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (-Real.log (2 * (m : ℝ) / η))) ^ 2 := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ = (η / (2 * (m : ℝ))) ^ 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hunion_le : P.real goodᶜ ≤ η := by
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hdiv : η / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (hη.2.le.trans hm1)
    calc
      P.real goodᶜ ≤ P.real (⋃ j : Fin m, bad j) := measureReal_mono hcompl_sub
      _ ≤ ∑ j : Fin m, P.real (bad j) := measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _j : Fin m, 3 * Real.exp (-(1 / 4 : ℝ) * (p : ℝ) * t ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hbad_le j
      _ = (m : ℝ) * (3 * Real.exp (-(1 / 4 : ℝ) * (p : ℝ) * t ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (3 * (η / (2 * (m : ℝ))) ^ 2) := by gcongr
      _ = (3 / 4 : ℝ) * (η / (m : ℝ)) * η := by
          field_simp [hm_ne]
          ring
      _ ≤ (3 / 4 : ℝ) * 1 * η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hη.1.le
      _ ≤ η := by linarith [hη.1]
  rw [measureReal_compl hgood_meas, probReal_univ] at hunion_le
  linarith

end SubGaussianUpper

/-! ### 3. Matching Spherical-Cap Lower Bound & Random Alignment Lower Bound -/

section MatchingLower

private lemma integral_one_sub_sq_rpow_le_of_four_le {p : ℕ} (hp : 4 ≤ p) :
    ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (((p : ℝ) - 3) / 2) ≤
      3 * Real.sqrt 2 / Real.sqrt p := by
  set m : ℝ := ((p : ℝ) - 3) / 2
  have hm_pos : 0 < m := by
    have : (4 : ℝ) ≤ p := Nat.cast_le.mpr hp
    dsimp [m]
    linarith
  have hm_p8 : (p : ℝ) / 8 ≤ m := by
    have : (4 : ℝ) ≤ p := Nat.cast_le.mpr hp
    dsimp [m]
    linarith
  have hcont_pow : Continuous (fun s : ℝ ↦ (1 - s ^ 2) ^ m) :=
    (continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr hm_pos.le
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-m * s ^ 2)) := by fun_prop
  have hle_exp : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m ≤
      ∫ s in (0 : ℝ)..1, Real.exp (-m * s ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_pow.intervalIntegrable (0 : ℝ) (1 : ℝ))
      (hcont_exp.intervalIntegrable (0 : ℝ) (1 : ℝ)) fun s hs ↦ ?_
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h1s_exp : 1 - s ^ 2 ≤ Real.exp (-s ^ 2) := by linarith [Real.add_one_le_exp (-s ^ 2)]
    calc
      (1 - s ^ 2) ^ m ≤ (Real.exp (-s ^ 2)) ^ m := Real.rpow_le_rpow h1s h1s_exp hm_pos.le
      _ = Real.exp (-s ^ 2 * m) := (Real.exp_mul _ _).symm
      _ = Real.exp (-m * s ^ 2) := by ring_nf
  set b : ℝ := min 1 (1 / Real.sqrt m)
  have hb0 : 0 ≤ b := le_min zero_le_one (by positivity)
  have hb1 : b ≤ 1 := min_le_left _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_exp.intervalIntegrable (0 : ℝ) b) (hcont_exp.intervalIntegrable b (1 : ℝ))
  have hhead : ∫ s in (0 : ℝ)..b, Real.exp (-m * s ^ 2) ≤ 1 / Real.sqrt m := by
    have hmono := intervalIntegral.integral_mono_on hb0
      (hcont_exp.intervalIntegrable (μ := volume) (0 : ℝ) b)
      (continuousOn_const.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := b))
      fun s _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmono
    exact hmono.trans (min_le_right _ _)
  have htail : ∫ s in b..1, Real.exp (-m * s ^ 2) ≤ 1 / (2 * Real.sqrt m) := by
    rcases le_or_gt 1 (1 / Real.sqrt m) with h1b | hb1_lt
    · have hb_eq : b = 1 := min_eq_left h1b
      rw [hb_eq, intervalIntegral.integral_same]
      positivity
    · have hb_eq : b = 1 / Real.sqrt m := min_eq_right hb1_lt.le
      have hderiv_fun : Continuous (fun s : ℝ ↦ 2 * m * s * Real.exp (-m * s ^ 2)) := by fun_prop
      have hmono := intervalIntegral.integral_mono_on hb1
        (hcont_exp.intervalIntegrable (μ := volume) b (1 : ℝ))
        ((hderiv_fun.intervalIntegrable (μ := volume) b (1 : ℝ)).const_mul (1 / (2 * Real.sqrt m)))
        fun s hs ↦ ?_
      · have hftc : ∫ s in b..1, 2 * m * s * Real.exp (-m * s ^ 2) =
            Real.exp (-m * b ^ 2) - Real.exp (-m * 1 ^ 2) := by
          have hd : ∀ s ∈ Set.uIcc b 1,
              HasDerivAt (fun x : ℝ ↦ -Real.exp (-m * x ^ 2))
                (2 * m * s * Real.exp (-m * s ^ 2)) s := by
            intro s _
            have h1 : HasDerivAt (fun x : ℝ ↦ -m * x ^ 2) (-2 * m * s) s := by
              simpa using ((hasDerivAt_pow 2 s).const_mul (-m)).congr_deriv (by ring)
            exact (h1.exp.neg).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (hderiv_fun.intervalIntegrable b (1 : ℝ))]
          ring
        rw [intervalIntegral.integral_const_mul, hftc] at hmono
        have hexp_diff : Real.exp (-m * b ^ 2) - Real.exp (-m * 1 ^ 2) ≤ 1 := by
          have h1 : Real.exp (-m * b ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg b])
          have h2 : 0 ≤ Real.exp (-m * 1 ^ 2) := (Real.exp_pos _).le
          linarith
        calc
          ∫ s in b..1, Real.exp (-m * s ^ 2)
              ≤ (1 / (2 * Real.sqrt m)) * (Real.exp (-m * b ^ 2) - Real.exp (-m * 1 ^ 2)) := hmono
          _ ≤ (1 / (2 * Real.sqrt m)) * 1 := by gcongr
          _ = 1 / (2 * Real.sqrt m) := mul_one _
      · have hm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        have hs_ge : 1 ≤ Real.sqrt m * s := by
          have hmul := mul_le_mul_of_nonneg_left (hb_eq ▸ hs.1) (Real.sqrt_nonneg m)
          rwa [mul_one_div_cancel hm_ne] at hmul
        have hexp_nn : 0 ≤ Real.exp (-m * s ^ 2) := (Real.exp_pos _).le
        calc
          Real.exp (-m * s ^ 2) = 1 * Real.exp (-m * s ^ 2) := (one_mul _).symm
          _ ≤ (Real.sqrt m * s) * Real.exp (-m * s ^ 2) :=
              mul_le_mul_of_nonneg_right hs_ge hexp_nn
          _ = (1 / (2 * Real.sqrt m)) * (2 * m * s * Real.exp (-m * s ^ 2)) := by
              field_simp [hm_ne]
              rw [Real.sq_sqrt hm_pos.le, mul_comm]
  have hsqrt_m : Real.sqrt p / (2 * Real.sqrt 2) ≤ Real.sqrt m := by
    have h8 : Real.sqrt ((p : ℝ) / 8) = Real.sqrt p / (2 * Real.sqrt 2) := by
      rw [Real.sqrt_div (Nat.cast_nonneg p), show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [← h8]
    exact Real.sqrt_le_sqrt hm_p8
  have hsum : 1 / Real.sqrt m + 1 / (2 * Real.sqrt m) ≤ 3 * Real.sqrt 2 / Real.sqrt p := by
    have h1 : 1 / Real.sqrt m + 1 / (2 * Real.sqrt m) = 3 / (2 * Real.sqrt m) := by ring
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < p)).ne'
    rw [h1]
    calc
      3 / (2 * Real.sqrt m) ≤ 3 / (2 * (Real.sqrt p / (2 * Real.sqrt 2))) := by
        gcongr
      _ = 3 * Real.sqrt 2 / Real.sqrt p := by
        field_simp [hsp]
  change ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m ≤ 3 * Real.sqrt 2 / Real.sqrt p
  linarith

/-- Matching lower bound for the spherical-cap / symmetric half-space tail on $\mathbb{S}^{p-1}$
for $p \ge 2$ and $t \in [0, 1/3]$:
$\frac{1}{20} \exp(-2 p t^2) \le \mu_{\mathbb{S}^{p-1}}(\{u : |\langle u, v \rangle| \ge t\})$. -/
theorem uniformSphereMeasure_real_abs_inner_ge_lower
    {p : ℕ} (hp : 2 ≤ p) (v : EuclideanSpace ℝ (Fin p)) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    (1 / 20 : ℝ) * Real.exp (-2 * (p : ℝ) * t ^ 2) ≤
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
          t ≤ |⟪(u : EuclideanSpace ℝ (Fin p)), v⟫|} := by
  rcases eq_or_lt_of_le hp with rfl | hp3
  · rw [uniformSphereMeasure_real_abs_inner_eq_two_arccos_div_pi v hv ht.1 (by linarith [ht.2])]
    have harc_ge : Real.pi / 3 ≤ Real.arccos t := by
      have h1 : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
        rw [← Real.cos_pi_div_three]
        exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
      rw [← h1]
      exact Real.arccos_le_arccos (by linarith [ht.2])
    have hpi : 0 < Real.pi := Real.pi_pos
    have htwo_thirds : (2 / 3 : ℝ) ≤ 2 * (Real.arccos t / Real.pi) := by
      calc
        (2 / 3 : ℝ) = 2 * ((Real.pi / 3) / Real.pi) := by field_simp
        _ ≤ 2 * (Real.arccos t / Real.pi) := by gcongr
    have h120 : (1 / 20 : ℝ) * Real.exp (-2 * ((2 : ℕ) : ℝ) * t ^ 2) ≤ 1 / 20 := by
      have h2 : Real.exp (-2 * ((2 : ℕ) : ℝ) * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      calc
        (1 / 20 : ℝ) * Real.exp (-2 * ((2 : ℕ) : ℝ) * t ^ 2) ≤ (1 / 20 : ℝ) * 1 := by gcongr
        _ = 1 / 20 := mul_one _
    linarith
  set m : ℝ := ((p : ℝ) - 3) / 2
  have hm : 0 ≤ m := by
    have : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp3
    dsimp [m]
    linarith
  set J_num : ℝ := ∫ s in t..1, (1 - s ^ 2) ^ m
  set J_den : ℝ := ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m
  have hp_pos : (0 : ℝ) < p := by positivity
  have hden_ge : 1 / (2 * Real.sqrt p) ≤ J_den :=
    integral_one_sub_sq_rpow_ge_of_three_le hp3
  have hden_pos : 0 < J_den := lt_of_lt_of_le (by positivity) hden_ge
  have hprob_eq : (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
        t ≤ |⟪(u : EuclideanSpace ℝ (Fin p)), v⟫|} = J_num / J_den :=
    uniformSphereMeasure_real_abs_inner_eq_integral_ratio hp v hv ht.1 (by linarith [ht.2])
  have hp3_le : 3 ≤ p := hp3
  rcases eq_or_lt_of_le hp3_le with rfl | hp4
  · have hm0 : m = 0 := by dsimp [m]; norm_num
    have hden1 : J_den = 1 := by
      simp [J_den, hm0]
    have hnum1 : J_num = 1 - t := by
      simp [J_num, hm0]
    rw [hprob_eq, hnum1, hden1, div_one]
    have h120 : (1 / 20 : ℝ) * Real.exp (-2 * ((3 : ℕ) : ℝ) * t ^ 2) ≤ 1 / 20 := by
      have h3 : Real.exp (-2 * ((3 : ℕ) : ℝ) * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      calc
        (1 / 20 : ℝ) * Real.exp (-2 * ((3 : ℕ) : ℝ) * t ^ 2) ≤ (1 / 20 : ℝ) * 1 := by gcongr
        _ = 1 / 20 := mul_one _
    linarith [ht.2]
  have hp4_nat : 4 ≤ p := hp4
  have hden_le : J_den ≤ 3 * Real.sqrt 2 / Real.sqrt p :=
    integral_one_sub_sq_rpow_le_of_four_le hp4_nat
  set δ : ℝ := 1 / (2 * Real.sqrt p)
  have hδ_pos : 0 < δ := by positivity
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt p := by
    have h4 : (4 : ℝ) ≤ p := Nat.cast_le.mpr hp4_nat
    have := Real.sqrt_le_sqrt h4
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using this
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have htd_le : t + δ ≤ 2 / 3 := by linarith [ht.2]
  have htd_le_one : t + δ ≤ 1 := by linarith
  have hcont : Continuous (fun s : ℝ ↦ (1 - s ^ 2) ^ m) :=
    (continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr hm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable t (t + δ)) (hcont.intervalIntegrable (t + δ) (1 : ℝ))
  have htail_nn : 0 ≤ ∫ s in (t + δ)..1, (1 - s ^ 2) ^ m :=
    intervalIntegral.integral_nonneg htd_le_one fun s hs ↦
      Real.rpow_nonneg (by nlinarith [hs.1, hs.2, ht.1, hδ_pos]) m
  set u : ℝ := (t + δ) ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg _
  have hu_le : u ≤ 4 / 9 := by
    have hsq : (t + δ) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := sq_le_sq' (by linarith [ht.1]) htd_le
    linarith
  have h1u_ge : (5 / 9 : ℝ) ≤ 1 - u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hhead_ge : δ * (1 - u) ^ m ≤ ∫ s in t..(t + δ), (1 - s ^ 2) ^ m := by
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const (y := (1 - u) ^ m)).intervalIntegrable (μ := volume) t (t + δ))
      (hcont.intervalIntegrable (μ := volume) t (t + δ)) fun s hs ↦ ?_
    · simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
    · have hs_sq : s ^ 2 ≤ u := sq_le_sq' (by linarith [ht.1, hs.1]) hs.2
      exact Real.rpow_le_rpow h1u_pos.le (by linarith) hm
  have h1u_exp : Real.exp (-(u / (1 - u))) ≤ 1 - u := by
    have h1 := Real.add_one_le_exp (u / (1 - u))
    have heq : u / (1 - u) + 1 = (1 - u)⁻¹ := by
      field_simp [h1u_pos.ne']
      ring
    rw [heq] at h1
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ h1u_pos h1
  have hrpow_exp : Real.exp (-2 * (p : ℝ) * t ^ 2 - 9 / 20) ≤ (1 - u) ^ m := by
    have h1 : Real.exp (-m * (u / (1 - u))) ≤ (1 - u) ^ m := by
      calc
        Real.exp (-m * (u / (1 - u)))
            = Real.exp (-(u / (1 - u)) * m) := by ring_nf
        _ = (Real.exp (-(u / (1 - u)))) ^ m := Real.exp_mul _ _
        _ ≤ (1 - u) ^ m := Real.rpow_le_rpow (Real.exp_pos _).le h1u_exp hm
    have hu_sq : u ≤ 2 * t ^ 2 + 1 / (2 * (p : ℝ)) := by
      have hδ_sq : δ ^ 2 = 1 / (4 * (p : ℝ)) := by
        dsimp [δ]
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hp_pos.le]
        norm_num
      have h2ab : (t + δ) ^ 2 ≤ 2 * t ^ 2 + 2 * δ ^ 2 := by nlinarith [sq_nonneg (t - δ)]
      rw [hδ_sq] at h2ab
      have h2eq : 2 * t ^ 2 + 2 * (1 / (4 * (p : ℝ))) = 2 * t ^ 2 + 1 / (2 * (p : ℝ)) := by ring
      exact h2ab.trans_eq h2eq
    have hdiv_le : u / (1 - u) ≤ (9 / 5 : ℝ) * u := by
      rw [div_eq_mul_inv, mul_comm u]
      refine mul_le_mul_of_nonneg_right ?_ hu_nn
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hm_le : m ≤ (p : ℝ) / 2 := by dsimp [m]; linarith
    have hexp_rate : -2 * (p : ℝ) * t ^ 2 - 9 / 20 ≤ -m * (u / (1 - u)) := by
      have hmul1 : m * (u / (1 - u)) ≤ ((p : ℝ) / 2) * ((9 / 5 : ℝ) * u) :=
        mul_le_mul hm_le hdiv_le (div_nonneg hu_nn h1u_pos.le) (by positivity)
      have hmul2 : ((p : ℝ) / 2) * ((9 / 5 : ℝ) * (2 * t ^ 2 + 1 / (2 * (p : ℝ)))) =
          (9 / 5 : ℝ) * (p : ℝ) * t ^ 2 + 9 / 20 := by
        field_simp [hp_pos.ne']
        ring
      have hmul3 : ((p : ℝ) / 2) * ((9 / 5 : ℝ) * u) ≤
          (9 / 5 : ℝ) * (p : ℝ) * t ^ 2 + 9 / 20 := by
        rw [← hmul2]
        gcongr
      nlinarith [mul_nonneg hp_pos.le (sq_nonneg t)]
    exact (Real.exp_le_exp.mpr hexp_rate).trans h1
  have hexp_c : (11 / 20 : ℝ) ≤ Real.exp (-9 / 20) := by
    linarith [Real.add_one_le_exp (-9 / 20 : ℝ)]
  have hnum_ge : (11 / 40 : ℝ) / Real.sqrt p * Real.exp (-2 * (p : ℝ) * t ^ 2) ≤ J_num := by
    have hexp_split : Real.exp (-2 * (p : ℝ) * t ^ 2 - 9 / 20) =
        Real.exp (-9 / 20) * Real.exp (-2 * (p : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp_split] at hrpow_exp
    have hhead_ge2 : (11 / 40 : ℝ) / Real.sqrt p * Real.exp (-2 * (p : ℝ) * t ^ 2) ≤
        δ * (1 - u) ^ m := by
      calc
        (11 / 40 : ℝ) / Real.sqrt p * Real.exp (-2 * (p : ℝ) * t ^ 2)
            = δ * ((11 / 20 : ℝ) * Real.exp (-2 * (p : ℝ) * t ^ 2)) := by dsimp [δ]; ring
        _ ≤ δ * (Real.exp (-9 / 20) * Real.exp (-2 * (p : ℝ) * t ^ 2)) := by
            gcongr
        _ ≤ δ * (1 - u) ^ m := by gcongr
    change (11 / 40 : ℝ) / Real.sqrt p * Real.exp (-2 * (p : ℝ) * t ^ 2) ≤
      ∫ s in t..1, (1 - s ^ 2) ^ m
    linarith
  have hconst_ge : (1 / 20 : ℝ) ≤ (11 / 40 : ℝ) / (3 * Real.sqrt 2) := by
    have hsqrt2 : 6 * Real.sqrt 2 ≤ 11 := by
      have hsq : (6 * Real.sqrt 2) ^ 2 ≤ (11 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hnum_nn : 0 ≤ J_num := le_trans (by positivity) hnum_ge
  rw [hprob_eq]
  calc
    (1 / 20 : ℝ) * Real.exp (-2 * (p : ℝ) * t ^ 2)
        ≤ ((11 / 40 : ℝ) / (3 * Real.sqrt 2)) * Real.exp (-2 * (p : ℝ) * t ^ 2) := by
          gcongr
    _ = ((11 / 40 : ℝ) / Real.sqrt p * Real.exp (-2 * (p : ℝ) * t ^ 2)) /
          (3 * Real.sqrt 2 / Real.sqrt p) := by
          have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          field_simp [hsp]
    _ ≤ J_num / J_den := by
          gcongr

private lemma max_abs_inner_uniformSphereMeasure_ge_explicit
    {p : ℕ} (hp : 2 ≤ p) {m : ℕ} (hm : 1 < m)
    (hmp : (m : ℝ) ≤ Real.exp ((2 / 5 : ℝ) * (p : ℝ)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin m → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hU_meas : ∀ j, Measurable (U j))
    (hU_indep : iIndepFun U P)
    (hU_law : ∀ j, P.map (U j) = uniformSphereMeasure (EuclideanSpace ℝ (Fin p)))
    (v : EuclideanSpace ℝ (Fin p)) (hv : ‖v‖ = 1) :
    1 - Real.exp (-(1 / 40 : ℝ) * (m : ℝ) ^ (17 / 25 : ℝ)) ≤
      P.real {ω | ∃ j : Fin m,
        (2 / 5 : ℝ) * Real.sqrt (Real.log (m : ℝ) / (p : ℝ)) ≤
          |⟪(U j ω : EuclideanSpace ℝ (Fin p)), v⟫|} := by
  let E := EuclideanSpace ℝ (Fin p)
  have hd : 2 ≤ Module.finrank ℝ E := by simpa [E] using hp
  have _ : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure (E := E)
  set c : ℝ := 2 / 5
  set t : ℝ := c * Real.sqrt (Real.log (m : ℝ) / (p : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have ht0 : 0 ≤ t := by positivity
  have ht13 : t ≤ 1 / 3 := by
    have hlog_le : Real.log (m : ℝ) ≤ c * (p : ℝ) := by
      have h1 := Real.log_le_log hm_pos hmp
      rwa [Real.log_exp] at h1
    have hdiv_le : Real.log (m : ℝ) / (p : ℝ) ≤ c := (div_le_iff₀ hp_pos).2 hlog_le
    have hsqrt_le : Real.sqrt (Real.log (m : ℝ) / (p : ℝ)) ≤ Real.sqrt c :=
      Real.sqrt_le_sqrt hdiv_le
    have hcsqrt : (c * Real.sqrt c) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ c)]
      dsimp [c]
      norm_num
    have hcsqrt_le : c * Real.sqrt c ≤ 1 / 3 := le_of_sq_le_sq hcsqrt (by norm_num)
    calc
      t = c * Real.sqrt (Real.log (m : ℝ) / (p : ℝ)) := rfl
      _ ≤ c * Real.sqrt c := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ ≤ 1 / 3 := hcsqrt_le
  let B : Fin m → Set Ω := fun j ↦ {ω | t ≤ |⟪(U j ω : E), v⟫|}
  let A : Fin m → Set Ω := fun j ↦ {ω | |⟪(U j ω : E), v⟫| < t}
  have hB_target_meas : MeasurableSet {u : Metric.sphere (0 : E) 1 | t ≤ |⟪(u : E), v⟫|} :=
    measurableSet_le measurable_const
      (continuous_abs.comp (continuous_subtype_val.inner continuous_const)).measurable
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦ hU_meas j hB_target_meas
  have hB_ge : ∀ j : Fin m, (1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)) ≤ P.real (B j) := by
    intro j
    have hpre : B j = U j ⁻¹' {u : Metric.sphere (0 : E) 1 | t ≤ |⟪(u : E), v⟫|} := rfl
    rw [hpre, ← map_measureReal_apply (hU_meas j) hB_target_meas, hU_law j]
    have hlow := uniformSphereMeasure_real_abs_inner_ge_lower hp v hv ⟨ht0, ht13⟩
    have hexp_eq : Real.exp (-2 * (p : ℝ) * t ^ 2) = (m : ℝ) ^ (-(8 / 25 : ℝ)) := by
      have hsq : t ^ 2 = c ^ 2 * (Real.log (m : ℝ) / (p : ℝ)) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hp_pos.le)]
      rw [hsq]
      have harg : -2 * (p : ℝ) * (c ^ 2 * (Real.log (m : ℝ) / (p : ℝ))) =
          -(8 / 25 : ℝ) * Real.log (m : ℝ) := by
        dsimp [c]
        field_simp [hp_pos.ne']
        ring
      rw [harg, mul_comm, Real.exp_mul, Real.exp_log hm_pos]
    rwa [hexp_eq] at hlow
  have hA_compl : ∀ j, A j = (B j)ᶜ := by
    intro j
    ext ω
    simp [A, B]
  have hA_le : ∀ j : Fin m, P.real (A j) ≤
      Real.exp (-(1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ))) := by
    intro j
    rw [hA_compl j, measureReal_compl (hB_meas j), probReal_univ]
    have h1 : 1 - P.real (B j) ≤ 1 - (1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)) := by
      linarith [hB_ge j]
    have h2 : 1 - (1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)) ≤
        Real.exp (-(1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)))]
    exact h1.trans h2
  have hA_comap : ∀ j : Fin m,
      MeasurableSet[MeasurableSpace.comap (U j) inferInstance] (A j) := by
    intro j
    refine ⟨{u : Metric.sphere (0 : E) 1 | |⟪(u : E), v⟫| < t}, ?_, rfl⟩
    exact measurableSet_lt
      (continuous_abs.comp (continuous_subtype_val.inner continuous_const)).measurable
      measurable_const
  have hInter_eq : P (⋂ j : Fin m, A j) = ∏ j : Fin m, P (A j) :=
    hU_indep.meas_iInter hA_comap
  have hInter_real : P.real (⋂ j : Fin m, A j) = ∏ j : Fin m, P.real (A j) := by
    simp only [measureReal_def, hInter_eq, ENNReal.toReal_prod]
  have hInter_le : P.real (⋂ j : Fin m, A j) ≤
      Real.exp (-(1 / 40 : ℝ) * (m : ℝ) ^ (17 / 25 : ℝ)) := by
    have hprod : ∏ j : Fin m, P.real (A j) ≤
        (Real.exp (-(1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)))) ^ m := by
      calc
        ∏ j : Fin m, P.real (A j)
            ≤ ∏ _j : Fin m, Real.exp (-(1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ))) := by
              gcongr with j _
              exact hA_le j
        _ = (Real.exp (-(1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)))) ^ m := by
              simp [Finset.prod_const]
    have hexp_pow : (Real.exp (-(1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)))) ^ m =
        Real.exp (-(1 / 20 : ℝ) * (m : ℝ) ^ (17 / 25 : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hmpow : (m : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)) = (m : ℝ) ^ (17 / 25 : ℝ) := by
        calc
          (m : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ))
              = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)) := by rw [Real.rpow_one]
          _ = (m : ℝ) ^ ((1 : ℝ) + -(8 / 25 : ℝ)) := (Real.rpow_add hm_pos _ _).symm
          _ = (m : ℝ) ^ (17 / 25 : ℝ) := by norm_num
      calc
        (m : ℝ) * (-(1 / 20 : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ)))
            = -(1 / 20 : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-(8 / 25 : ℝ))) := by ring
        _ = -(1 / 20 : ℝ) * (m : ℝ) ^ (17 / 25 : ℝ) := by rw [hmpow]
    have hrate : -(1 / 20 : ℝ) * (m : ℝ) ^ (17 / 25 : ℝ) ≤
        -(1 / 40 : ℝ) * (m : ℝ) ^ (17 / 25 : ℝ) := by
      have hnn : 0 ≤ (m : ℝ) ^ (17 / 25 : ℝ) := Real.rpow_nonneg hm_pos.le _
      linarith
    rw [hInter_real]
    exact hprod.trans (hexp_pow ▸ Real.exp_le_exp.mpr hrate)
  have hUnion_compl : {ω | ∃ j : Fin m, t ≤ |⟪(U j ω : E), v⟫|} = (⋂ j : Fin m, A j)ᶜ := by
    ext ω
    simp [A]
  have hInter_meas : MeasurableSet (⋂ j : Fin m, A j) :=
    MeasurableSet.iInter fun j ↦ (hA_compl j) ▸ (hB_meas j).compl
  rw [hUnion_compl, measureReal_compl hInter_meas, probReal_univ]
  linarith

/-- Matching alignment lower bound for `m` independent uniform unit vectors in $\mathbb{R}^p$
($p \ge 2$) in the exponential regime $1 < m \le \exp(c p)$. -/
theorem exists_max_abs_inner_uniformSphereMeasure_ge :
    ∃ (c C α : ℝ), 0 < c ∧ 0 < C ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {p : ℕ}, 2 ≤ p → ∀ {m : ℕ}, 1 < m →
        (m : ℝ) ≤ Real.exp (c * (p : ℝ)) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {U : Fin m → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1},
          (∀ j, Measurable (U j)) →
          iIndepFun U P →
          (∀ j, P.map (U j) = uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) →
          ∀ (v : EuclideanSpace ℝ (Fin p)), ‖v‖ = 1 →
          1 - Real.exp (-C * (m : ℝ) ^ α) ≤ P.real {ω | ∃ j : Fin m,
            c * Real.sqrt (Real.log (m : ℝ) / (p : ℝ)) ≤
              |⟪(U j ω : EuclideanSpace ℝ (Fin p)), v⟫|} := by
  refine ⟨2 / 5, 1 / 40, 17 / 25, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro p hp m hm hmp Ω _ P _ U hU_meas hU_indep hU_law v hv
  exact max_abs_inner_uniformSphereMeasure_ge_explicit hp hm hmp hU_meas hU_indep hU_law v hv

end MatchingLower

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for the exponential alignment regime in dimension $p = 2$ with
$m = 2$ independent uniform unit vectors: $2 \le \exp((2 / 5) \cdot 2)$. -/
theorem two_le_exp_two_fifths_mul_two :
    (2 : ℝ) ≤ Real.exp ((2 / 5 : ℝ) * (2 : ℝ)) := by
  have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
  have hpow : (6 / 5 : ℝ) ^ 4 ≤ (Real.exp (1 / 5 : ℝ)) ^ 4 := by gcongr
  rw [← Real.exp_nat_mul] at hpow
  have hexp : ((4 : ℕ) : ℝ) * (1 / 5 : ℝ) = (2 / 5 : ℝ) * (2 : ℝ) := by norm_num
  rw [hexp] at hpow
  linarith [show (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4 by norm_num]

/-- Sharpness witness for the unit-ball support of inner products: for any $p \ge 2$, unit vector
$v \in \mathbb{R}^p$, and threshold $t > 1$, the spherical tail event has measure zero. -/
theorem uniformSphereMeasure_real_abs_inner_ge_eq_zero_of_one_lt
    {p : ℕ} (_hp : 2 ≤ p) (v : EuclideanSpace ℝ (Fin p)) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 1 < t) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
          t ≤ |⟪(u : EuclideanSpace ℝ (Fin p)), v⟫|} = 0 := by
  have hempty : {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
      t ≤ |⟪(u : EuclideanSpace ℝ (Fin p)), v⟫|} = ∅ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hcs := abs_real_inner_le_norm
      (u : EuclideanSpace ℝ (Fin p)) v
    rw [norm_eq_of_mem_sphere u, hv, mul_one] at hcs
    exact hcs.trans_lt ht
  rw [hempty, measureReal_empty]

/-- Concrete probability-space non-vacuity witness instantiating the `p = 2, m = 2` regime on the
product space of two independent uniform points on $\mathbb{S}^1 \subset \mathbb{R}^2$. -/
theorem exists_max_abs_inner_uniformSphereMeasure_ge_witness_two :
    let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    let P : Measure (Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Measure.pi fun _ ↦ μ
    let U : Fin 2 → (Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun j ω ↦ ω j
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    IsProbabilityMeasure P ∧
      (∀ j, Measurable (U j)) ∧
      iIndepFun U P ∧
      (∀ j, P.map (U j) = μ) ∧
      ‖v‖ = 1 ∧
      1 - Real.exp (-(1 / 40 : ℝ) * ((2 : ℕ) : ℝ) ^ (17 / 25 : ℝ)) ≤
        P.real {ω | ∃ j : Fin 2,
          (2 / 5 : ℝ) * Real.sqrt (Real.log ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ≤
            |⟪(U j ω : EuclideanSpace ℝ (Fin 2)), v⟫|} := by
  dsimp only
  have _ : Nontrivial (Fin 2) := Fin.nontrivial_iff_two_le.mpr le_rfl
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  let P : Measure (Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Measure.pi fun _ ↦ μ
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let U : Fin 2 → (Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun j ω ↦ ω j
  have hU_meas : ∀ j, Measurable (U j) := fun j ↦ measurable_pi_apply j
  have hU_indep : iIndepFun U P := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hU_law : ∀ j, P.map (U j) = μ := fun j ↦ (measurePreserving_eval (fun _ ↦ μ) j).map_eq
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  refine ⟨hP_prob, hU_meas, hU_indep, hU_law, hv, ?_⟩
  exact max_abs_inner_uniformSphereMeasure_ge_explicit le_rfl one_lt_two
    (by simpa using two_le_exp_two_fifths_mul_two) hU_meas hU_indep hU_law v hv

end Witnesses

end ProbabilityTheory
