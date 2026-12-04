module

public import PaperLib.Geometry.Euclidean.VoronoiDomainCell
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spatial Coverage Cost Functional, Voronoi Second Moments, and Density Stability

Spatial density-weighted quadratic coverage cost functionals on domain-restricted lexicographic
Voronoi tessellations, supremal Voronoi second-moment bounds, $L^\infty$-density Lipschitz
stability, and exact one-dimensional interval evaluations in the `Metric` namespace under standard
Lean axioms:

* **Coverage cost functional**: `Metric.coverageCost Ω μ ρ s` defined as
  $\sum_{i} \int_{V_i(\Omega, s)} \rho(q)\, d(q, s_i)^2\, d\mu(q)$, with nonnegativity, scalar
  homogeneity, bounded-domain integrability, density additivity and subtractivity, and the
  infimal-distance integral representation `Metric.coverageCost_eq_integral_inf`.
* **Supremal Voronoi second moment**: `Metric.voronoiSecondMomentSup Ω μ N`, with nonnegativity,
  boundedness above, the geometric upper bound $\mathrm{diam}(\Omega)^2\, \mu(\Omega)$, and strict
  positivity from an interior ball with positive-measure outer annulus.
* **Density Lipschitz continuity**: pointwise supremum bound
  `Metric.abs_coverageCost_sub_le_of_sup` and essential supremum bound
  `Metric.abs_coverageCost_sub_le_eLpNorm`.
* **One-dimensional witnesses**: exact uniform-density coverage costs `1 / 6` and `7 / 24` and
  second-moment bounds `0 < voronoiSecondMomentSup (Set.Ioo 0 2) volume 2 ≤ 8` on `(0, 2) ⊆ ℝ`.

## Main declarations

* `Metric.coverageCost`, `Metric.coverageCost_def`, `Metric.coverageCost_nonneg`,
  `Metric.coverageCost_smul_density`
* `Metric.integrableOn_mul_dist_sq_of_isBounded`,
  `Metric.integrableOn_mul_dist_sq_domainVoronoiCell`, `Metric.coverageCost_add_density`,
  `Metric.coverageCost_sub_density`, `Metric.coverageCost_eq_integral_inf`,
  `Metric.coverageCost_le_sum_domainVoronoiCell`
* `Metric.voronoiSecondMomentSup`, `Metric.voronoiSecondMomentSup_def`,
  `Metric.voronoiSecondMomentSup_nonneg`, `Metric.bddAbove_sum_integral_dist_sq`,
  `Metric.sum_integral_dist_sq_le_voronoiSecondMomentSup`,
  `Metric.voronoiSecondMomentSup_le_diam_sq_mul_measure`,
  `Metric.voronoiSecondMomentSup_pos_of_ball`
* `Metric.abs_coverageCost_sub_le_of_sup`, `Metric.abs_coverageCost_sub_le_eLpNorm`
* `Metric.coverageCost_real_Ioo_one_half_three_halves`,
  `Metric.coverageCost_real_Ioo_one_fourth_seven_fourths`,
  `Metric.voronoiSecondMomentSup_real_Ioo_pos`,
  `Metric.voronoiSecondMomentSup_real_Ioo_le_eight`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace Metric

/-! ### Coverage Cost Functional and Infimal Representation -/

section CoverageCost

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The spatial density-weighted quadratic coverage cost
$\sum_{i} \int_{V_i(\Omega, s)} \rho(q)\, d(q, s_i)^2\, d\mu(q)$ over a domain
$\Omega \subseteq X$ with measure $\mu$ and site configuration $s : \mathrm{Fin}\,N \to X$. -/
noncomputable def coverageCost (Ω : Set X) (μ : Measure X) (ρ : X → ℝ) {N : ℕ}
    (s : Fin N → X) : ℝ :=
  ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, ρ q * dist q (s i) ^ 2 ∂μ

/-- Definitional sum-of-integrals unfolding of `Metric.coverageCost`. -/
lemma coverageCost_def (Ω : Set X) (μ : Measure X) (ρ : X → ℝ) {N : ℕ} (s : Fin N → X) :
    coverageCost Ω μ ρ s =
      ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, ρ q * dist q (s i) ^ 2 ∂μ := by rfl

/-- Nonnegativity of `Metric.coverageCost` for densities nonnegative on a measurable domain
`Ω`. -/
theorem coverageCost_nonneg [OpensMeasurableSpace X] {Ω : Set X} (hΩ : MeasurableSet Ω)
    (μ : Measure X) {ρ : X → ℝ} (hρ : ∀ q ∈ Ω, 0 ≤ ρ q) {N : ℕ} (s : Fin N → X) :
    0 ≤ coverageCost Ω μ ρ s :=
  Finset.sum_nonneg fun i _ ↦
    setIntegral_nonneg (measurableSet_domainVoronoiCell hΩ s i) fun q hq ↦
      mul_nonneg (hρ q (domainVoronoiCell_subset_domain Ω s i hq)) (sq_nonneg _)

/-- Scaling the spatial density `ρ` by a real constant `c` scales `Metric.coverageCost` by `c`. -/
theorem coverageCost_smul_density (Ω : Set X) (μ : Measure X) (c : ℝ) (ρ : X → ℝ)
    {N : ℕ} (s : Fin N → X) :
    coverageCost Ω μ (fun q ↦ c * ρ q) s = c * coverageCost Ω μ ρ s := by
  simp_rw [coverageCost_def, mul_assoc, integral_const_mul, ← Finset.mul_sum]

private lemma integrableOn_dist_sq_of_isBounded [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} (hμΩ : μ Ω ≠ ⊤) (z : X) :
    IntegrableOn (fun q ↦ dist q z ^ 2) Ω μ := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall z
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hμΩ.lt_top⟩
  refine Integrable.of_bound
    ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable (R ^ 2)
    (ae_restrict_of_forall_mem hΩ fun q hq ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (hR hq) 2

/-- On a measurable bounded set `Ω`, `q ↦ ρ q * dist q z ^ 2` is `μ`-integrable on `Ω` whenever
`ρ` is `μ`-integrable on `Ω`. -/
theorem integrableOn_mul_dist_sq_of_isBounded [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} {ρ : X → ℝ} (hρ : IntegrableOn ρ Ω μ) (z : X) :
    IntegrableOn (fun q ↦ ρ q * dist q z ^ 2) Ω μ := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall z
  refine hρ.mul_bdd (c := R ^ 2)
    ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem hΩ fun q hq ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (hR hq) 2

/-- On a measurable bounded domain `Ω`, `q ↦ ρ q * dist q (s i) ^ 2` is `μ`-integrable on
`domainVoronoiCell Ω s i` whenever `ρ` is `μ`-integrable on `Ω`. -/
theorem integrableOn_mul_dist_sq_domainVoronoiCell [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} {ρ : X → ℝ} (hρ : IntegrableOn ρ Ω μ)
    {N : ℕ} (s : Fin N → X) (i : Fin N) :
    IntegrableOn (fun q ↦ ρ q * dist q (s i) ^ 2) (domainVoronoiCell Ω s i) μ :=
  (integrableOn_mul_dist_sq_of_isBounded hΩ hΩ_bdd hρ (s i)).mono_set
    (domainVoronoiCell_subset_domain Ω s i)

/-- Additivity of `Metric.coverageCost` under pointwise addition of integrable densities. -/
theorem coverageCost_add_density [OpensMeasurableSpace X] {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X}
    {ρ₁ ρ₂ : X → ℝ} (hρ₁ : IntegrableOn ρ₁ Ω μ) (hρ₂ : IntegrableOn ρ₂ Ω μ)
    {N : ℕ} (s : Fin N → X) :
    coverageCost Ω μ (fun q ↦ ρ₁ q + ρ₂ q) s =
      coverageCost Ω μ ρ₁ s + coverageCost Ω μ ρ₂ s := by
  simp_rw [coverageCost_def, add_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ integral_add
    (integrableOn_mul_dist_sq_domainVoronoiCell hΩ hΩ_bdd hρ₁ s i)
    (integrableOn_mul_dist_sq_domainVoronoiCell hΩ hΩ_bdd hρ₂ s i)

/-- Subtractivity of `Metric.coverageCost` under pointwise subtraction of integrable densities. -/
theorem coverageCost_sub_density [OpensMeasurableSpace X] {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X}
    {ρ₁ ρ₂ : X → ℝ} (hρ₁ : IntegrableOn ρ₁ Ω μ) (hρ₂ : IntegrableOn ρ₂ Ω μ)
    {N : ℕ} (s : Fin N → X) :
    coverageCost Ω μ (fun q ↦ ρ₁ q - ρ₂ q) s =
      coverageCost Ω μ ρ₁ s - coverageCost Ω μ ρ₂ s := by
  simp_rw [coverageCost_def, sub_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ integral_sub
    (integrableOn_mul_dist_sq_domainVoronoiCell hΩ hΩ_bdd hρ₁ s i)
    (integrableOn_mul_dist_sq_domainVoronoiCell hΩ hΩ_bdd hρ₂ s i)

private lemma integrableOn_mul_inf_dist_sq [OpensMeasurableSpace X] {Ω : Set X}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X}
    {ρ : X → ℝ} (hρ : IntegrableOn ρ Ω μ) {N : ℕ} [NeZero N] (s : Fin N → X) :
    IntegrableOn (fun q ↦ ρ q *
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ dist q (s j) ^ 2)) Ω μ := by
  let g : X → ℝ := fun q ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ dist q (s j) ^ 2)
  let j₀ : Fin N := ⟨0, NeZero.pos N⟩
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (s j₀)
  have hg_meas : AEStronglyMeasurable g (μ.restrict Ω) := by
    have hfin : AEStronglyMeasurable
        (Finset.univ.inf' Finset.univ_nonempty fun j : Fin N ↦ fun q : X ↦ dist q (s j) ^ 2)
        (μ.restrict Ω) :=
      Finset.inf'_induction (p := fun f : X → ℝ ↦ AEStronglyMeasurable f (μ.restrict Ω))
        Finset.univ_nonempty (fun j : Fin N ↦ fun q : X ↦ dist q (s j) ^ 2)
        (fun _ h₁ _ h₂ ↦ h₁.inf h₂) fun j _ ↦
          ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable
    exact hfin.congr (Filter.Eventually.of_forall fun q ↦
      Finset.inf'_apply Finset.univ_nonempty (fun j : Fin N ↦ fun x : X ↦ dist x (s j) ^ 2) q)
  have hg_bound : ∀ᵐ q ∂(μ.restrict Ω), ‖g q‖ ≤ R ^ 2 := by
    refine ae_restrict_of_forall_mem hΩ fun q hq ↦ ?_
    have hg_nonneg : 0 ≤ g q :=
      (Finset.le_inf'_iff Finset.univ_nonempty (fun j : Fin N ↦ dist q (s j) ^ 2)).mpr
        fun _ _ ↦ sq_nonneg _
    have hg_le : g q ≤ dist q (s j₀) ^ 2 :=
      Finset.inf'_le (fun j : Fin N ↦ dist q (s j) ^ 2) (Finset.mem_univ j₀)
    rw [Real.norm_of_nonneg hg_nonneg]
    exact hg_le.trans (pow_le_pow_left₀ dist_nonneg (hR hq) 2)
  exact hρ.mul_bdd (c := R ^ 2) hg_meas hg_bound

/-- For $N \ge 1$, `Metric.coverageCost` equals the integral over `Ω` of `ρ q` times the
pointwise minimum of `dist q (s j) ^ 2` across `Fin N`. -/
theorem coverageCost_eq_integral_inf [OpensMeasurableSpace X] {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X}
    {ρ : X → ℝ} (hρ : IntegrableOn ρ Ω μ) {N : ℕ} [NeZero N] (s : Fin N → X) :
    coverageCost Ω μ ρ s =
      ∫ q in Ω, ρ q *
        Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ dist q (s j) ^ 2) ∂μ := by
  let g : X → ℝ := fun q ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ dist q (s j) ^ 2)
  have hρg : IntegrableOn (fun q ↦ ρ q * g q) Ω μ :=
    integrableOn_mul_inf_dist_sq hΩ hΩ_bdd hρ s
  have hmeas : ∀ i : Fin N, MeasurableSet (domainVoronoiCell Ω s i) :=
    measurableSet_domainVoronoiCell hΩ s
  calc
    coverageCost Ω μ ρ s
      = ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, ρ q * dist q (s i) ^ 2 ∂μ :=
        coverageCost_def Ω μ ρ s
    _ = ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, ρ q * g q ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hmeas i) fun q hq ↦ ?_
      rw [dist_sq_eq_inf_of_mem_domainVoronoiCell hq]
    _ = ∫ q in ⋃ i : Fin N, domainVoronoiCell Ω s i, ρ q * g q ∂μ :=
      (integral_iUnion_fintype hmeas (pairwise_disjoint_domainVoronoiCell Ω s)
        fun i ↦ hρg.mono_set (domainVoronoiCell_subset_domain Ω s i)).symm
    _ = ∫ q in Ω, ρ q * g q ∂μ := by rw [iUnion_domainVoronoiCell Ω s]

/-- **Voronoi partition optimality of coverage cost**: for any nonnegative integrable density `ρ`
on a measurable bounded domain `Ω` and any two configurations `s s' : Fin N → X`, evaluating the
squared distances to `s'` on the Voronoi partition of `s` upper-bounds `coverageCost Ω μ ρ s'`. -/
theorem coverageCost_le_sum_domainVoronoiCell [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} {ρ : X → ℝ} (hρ_nonneg : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ)
    {N : ℕ} (s s' : Fin N → X) :
    coverageCost Ω μ ρ s' ≤
      ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, ρ q * dist q (s' i) ^ 2 ∂μ := by
  rcases eq_zero_or_neZero N with rfl | hN
  · simp [coverageCost_def]
  · let g : X → ℝ := fun q ↦
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ dist q (s' j) ^ 2)
    have hρg : IntegrableOn (fun q ↦ ρ q * g q) Ω μ :=
      integrableOn_mul_inf_dist_sq hΩ hΩ_bdd hρ s'
    have hmeas : ∀ i : Fin N, MeasurableSet (domainVoronoiCell Ω s i) :=
      measurableSet_domainVoronoiCell hΩ s
    calc
      coverageCost Ω μ ρ s' = ∫ q in Ω, ρ q * g q ∂μ :=
        coverageCost_eq_integral_inf hΩ hΩ_bdd hρ s'
      _ = ∫ q in ⋃ i : Fin N, domainVoronoiCell Ω s i, ρ q * g q ∂μ := by
        rw [iUnion_domainVoronoiCell Ω s]
      _ = ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, ρ q * g q ∂μ :=
        integral_iUnion_fintype hmeas (pairwise_disjoint_domainVoronoiCell Ω s) fun i ↦
          hρg.mono_set (domainVoronoiCell_subset_domain Ω s i)
      _ ≤ ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, ρ q * dist q (s' i) ^ 2 ∂μ := by
        refine Finset.sum_le_sum fun i _ ↦ setIntegral_mono_on
          (hρg.mono_set (domainVoronoiCell_subset_domain Ω s i))
          ((integrableOn_mul_dist_sq_of_isBounded hΩ hΩ_bdd hρ (s' i)).mono_set
            (domainVoronoiCell_subset_domain Ω s i))
          (hmeas i) fun q hq ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le (fun j : Fin N ↦ dist q (s' j) ^ 2) (Finset.mem_univ i))
            (hρ_nonneg q (domainVoronoiCell_subset_domain Ω s i hq))

end CoverageCost

/-! ### Supremal Voronoi Second Moment -/

section VoronoiSecondMomentSup

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The supremal Voronoi second moment
$\sup_{s \in \Omega^N} \sum_{i} \int_{V_i(\Omega, s)} d(q, s_i)^2\, d\mu(q)$ over site
configurations in `Ω`. -/
noncomputable def voronoiSecondMomentSup (Ω : Set X) (μ : Measure X) (N : ℕ) : ℝ :=
  sSup ((fun s : Fin N → X ↦
    ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ) ''
      {s : Fin N → X | ∀ i : Fin N, s i ∈ Ω})

/-- Definitional supremum unfolding of `Metric.voronoiSecondMomentSup`. -/
lemma voronoiSecondMomentSup_def (Ω : Set X) (μ : Measure X) (N : ℕ) :
    voronoiSecondMomentSup Ω μ N =
      sSup ((fun s : Fin N → X ↦
        ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ) ''
          {s : Fin N → X | ∀ i : Fin N, s i ∈ Ω}) := by rfl

/-- Nonnegativity of `Metric.voronoiSecondMomentSup`. -/
theorem voronoiSecondMomentSup_nonneg (Ω : Set X) (μ : Measure X) (N : ℕ) :
    0 ≤ voronoiSecondMomentSup Ω μ N := by
  rw [voronoiSecondMomentSup_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨s, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun q ↦ sq_nonneg _

private lemma sum_integral_dist_sq_le_diam_sq_mul_measure [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} (hμΩ : μ Ω ≠ ⊤) {N : ℕ} {s : Fin N → X}
    (hs : ∀ i : Fin N, s i ∈ Ω) :
    ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ ≤
      Metric.diam Ω ^ 2 * μ.real Ω := by
  have hcell_ne_top : ∀ i : Fin N, μ (domainVoronoiCell Ω s i) ≠ ⊤ := fun i ↦
    ((measure_mono (domainVoronoiCell_subset_domain Ω s i)).trans_lt hμΩ.lt_top).ne
  have hterm : ∀ i : Fin N,
      ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ ≤
        Metric.diam Ω ^ 2 * μ.real (domainVoronoiCell Ω s i) := by
    intro i
    have hci_meas := measurableSet_domainVoronoiCell hΩ s i
    have hint_sq : IntegrableOn (fun q ↦ dist q (s i) ^ 2) (domainVoronoiCell Ω s i) μ :=
      (integrableOn_dist_sq_of_isBounded hΩ hΩ_bdd hμΩ (s i)).mono_set
        (domainVoronoiCell_subset_domain Ω s i)
    calc
      ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ
        ≤ ∫ _ in domainVoronoiCell Ω s i, Metric.diam Ω ^ 2 ∂μ := by
          refine setIntegral_mono_on hint_sq (integrableOn_const (hs := hcell_ne_top i))
            hci_meas fun q hq ↦ ?_
          exact pow_le_pow_left₀ dist_nonneg
            (Metric.dist_le_diam_of_mem hΩ_bdd
              (domainVoronoiCell_subset_domain Ω s i hq) (hs i)) 2
      _ = Metric.diam Ω ^ 2 * μ.real (domainVoronoiCell Ω s i) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc
    ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ
      ≤ ∑ i : Fin N, Metric.diam Ω ^ 2 * μ.real (domainVoronoiCell Ω s i) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = Metric.diam Ω ^ 2 * ∑ i : Fin N, μ.real (domainVoronoiCell Ω s i) :=
        (Finset.mul_sum _ _ _).symm
    _ = Metric.diam Ω ^ 2 * μ.real (⋃ i : Fin N, domainVoronoiCell Ω s i) := by
        rw [measureReal_iUnion_fintype (pairwise_disjoint_domainVoronoiCell Ω s)
          (measurableSet_domainVoronoiCell hΩ s) hcell_ne_top]
    _ ≤ Metric.diam Ω ^ 2 * μ.real Ω :=
        mul_le_mul_of_nonneg_left
          (measureReal_mono (Set.iUnion_subset fun i ↦ domainVoronoiCell_subset_domain Ω s i))
          (sq_nonneg _)

/-- On a measurable bounded set `Ω` with finite `μ Ω`, the set of Voronoi second moments over
site configurations in `Ω` is bounded above. -/
theorem bddAbove_sum_integral_dist_sq [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} (hμΩ : μ Ω ≠ ⊤ := by finiteness) (N : ℕ) :
    BddAbove ((fun s : Fin N → X ↦
      ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ) ''
        {s : Fin N → X | ∀ i : Fin N, s i ∈ Ω}) := by
  refine ⟨Metric.diam Ω ^ 2 * μ.real Ω, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact sum_integral_dist_sq_le_diam_sq_mul_measure hΩ hΩ_bdd hμΩ hs

/-- Every site configuration in `Ω` has total Voronoi second moment at most
`Metric.voronoiSecondMomentSup Ω μ N`. -/
theorem sum_integral_dist_sq_le_voronoiSecondMomentSup [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} {N : ℕ} {s : Fin N → X} (hs : ∀ i : Fin N, s i ∈ Ω)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ ≤
      voronoiSecondMomentSup Ω μ N :=
  le_csSup (bddAbove_sum_integral_dist_sq hΩ hΩ_bdd hμΩ N) ⟨s, hs, rfl⟩

/-- Upper bound `voronoiSecondMomentSup Ω μ N ≤ Metric.diam Ω ^ 2 * μ.real Ω` on a measurable
bounded domain `Ω` with finite measure `μ Ω`. -/
theorem voronoiSecondMomentSup_le_diam_sq_mul_measure [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} (N : ℕ) (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    voronoiSecondMomentSup Ω μ N ≤ Metric.diam Ω ^ 2 * μ.real Ω := by
  rw [voronoiSecondMomentSup_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨s, hs, rfl⟩
  exact sum_integral_dist_sq_le_diam_sq_mul_measure hΩ hΩ_bdd hμΩ hs

/-- Strict positivity `0 < voronoiSecondMomentSup Ω μ N` when `Ω` contains a ball
`Metric.ball x₀ r` ($r > 0$) whose outer annulus
`Metric.ball x₀ r \ Metric.closedBall x₀ (r / 2)` has positive measure and $N \ge 1$. -/
theorem voronoiSecondMomentSup_pos_of_ball [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} {N : ℕ} [NeZero N] {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ Ω)
    (hμ_ann : 0 < μ (Metric.ball x₀ r \ Metric.closedBall x₀ (r / 2)))
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    0 < voronoiSecondMomentSup Ω μ N := by
  have hx₀ : x₀ ∈ Ω := hball (Metric.mem_ball_self hr)
  let s₀ : Fin N → X := fun _ ↦ x₀
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  have hcell_i₀ : domainVoronoiCell Ω s₀ i₀ = Ω := by
    ext q
    simp only [mem_domainVoronoiCell_dist_iff, s₀, i₀]
    exact ⟨fun h ↦ h.1, fun hq ↦ ⟨hq, fun _ ↦ le_rfl, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim⟩⟩
  let A : Set X := Metric.ball x₀ r \ Metric.closedBall x₀ (r / 2)
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
  have hA_sub : A ⊆ Ω := Set.sdiff_subset.trans hball
  have hA_ne_top : μ A ≠ ⊤ := ((measure_mono hA_sub).trans_lt hμΩ.lt_top).ne
  have : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hA_ne_top.lt_top⟩
  have hint_Ω : IntegrableOn (fun q ↦ dist q x₀ ^ 2) Ω μ :=
    integrableOn_dist_sq_of_isBounded hΩ hΩ_bdd hμΩ x₀
  have h_ann_pos : 0 < (r / 2) ^ 2 * μ.real A :=
    mul_pos (sq_pos_of_pos (half_pos hr)) (ENNReal.toReal_pos hμ_ann.ne' hA_ne_top)
  have h_ann_le_Ω : (r / 2) ^ 2 * μ.real A ≤ ∫ q in Ω, dist q x₀ ^ 2 ∂μ := by
    calc
      (r / 2) ^ 2 * μ.real A
        = ∫ _ in A, (r / 2) ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ q in A, dist q x₀ ^ 2 ∂μ := by
          refine setIntegral_mono_on integrableOn_const (hint_Ω.mono_set hA_sub) hA_meas
            fun q hq ↦ ?_
          have hgt : r / 2 < dist q x₀ := by simpa [A] using hq.2
          exact pow_le_pow_left₀ (half_pos hr).le hgt.le 2
      _ ≤ ∫ q in Ω, dist q x₀ ^ 2 ∂μ :=
          setIntegral_mono_set hint_Ω (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall hA_sub)
  have h_Ω_le_sum :
      ∫ q in Ω, dist q x₀ ^ 2 ∂μ ≤
        ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s₀ i, dist q (s₀ i) ^ 2 ∂μ := by
    have hi₀_le :
        ∫ q in domainVoronoiCell Ω s₀ i₀, dist q (s₀ i₀) ^ 2 ∂μ ≤
          ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s₀ i, dist q (s₀ i) ^ 2 ∂μ :=
      Finset.single_le_sum
        (f := fun i : Fin N ↦ ∫ q in domainVoronoiCell Ω s₀ i, dist q (s₀ i) ^ 2 ∂μ)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    simpa only [hcell_i₀, s₀] using hi₀_le
  exact h_ann_pos.trans_le
    ((h_ann_le_Ω.trans h_Ω_le_sum).trans
      (sum_integral_dist_sq_le_voronoiSecondMomentSup hΩ hΩ_bdd (fun _ ↦ hx₀) hμΩ))

end VoronoiSecondMomentSup

/-! ### Lipschitz Continuity of Coverage Cost in Spatial Density -/

section DensityLipschitz

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma abs_coverageCost_sub_le_of_ae {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X} (hμΩ : μ Ω ≠ ⊤)
    {ρ₁ ρ₂ : X → ℝ} (hρ₁ : IntegrableOn ρ₁ Ω μ) (hρ₂ : IntegrableOn ρ₂ Ω μ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM_ae : ∀ᵐ q ∂(μ.restrict Ω), |ρ₁ q - ρ₂ q| ≤ M)
    {N : ℕ} {s : Fin N → X} (hs : ∀ i : Fin N, s i ∈ Ω) :
    |coverageCost Ω μ ρ₁ s - coverageCost Ω μ ρ₂ s| ≤ voronoiSecondMomentSup Ω μ N * M := by
  have hsub : coverageCost Ω μ ρ₁ s - coverageCost Ω μ ρ₂ s =
      coverageCost Ω μ (fun q ↦ ρ₁ q - ρ₂ q) s :=
    (coverageCost_sub_density hΩ hΩ_bdd hρ₁ hρ₂ s).symm
  rw [hsub, coverageCost_def]
  have hcell : ∀ i : Fin N,
      |∫ q in domainVoronoiCell Ω s i, (ρ₁ q - ρ₂ q) * dist q (s i) ^ 2 ∂μ| ≤
        M * ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ := by
    intro i
    have hci_sub := domainVoronoiCell_subset_domain Ω s i
    have hci_meas := measurableSet_domainVoronoiCell hΩ s i
    have hint_abs :
        IntegrableOn (fun q ↦ |ρ₁ q - ρ₂ q| * dist q (s i) ^ 2) (domainVoronoiCell Ω s i) μ :=
      integrableOn_mul_dist_sq_domainVoronoiCell hΩ hΩ_bdd (hρ₁.sub hρ₂).norm s i
    have hint_rhs :
        IntegrableOn (fun q ↦ M * dist q (s i) ^ 2) (domainVoronoiCell Ω s i) μ :=
      ((integrableOn_dist_sq_of_isBounded hΩ hΩ_bdd hμΩ (s i)).mono_set hci_sub).const_mul M
    have h_ae_ci :
        ∀ᵐ q ∂(μ.restrict (domainVoronoiCell Ω s i)),
          |ρ₁ q - ρ₂ q| * dist q (s i) ^ 2 ≤ M * dist q (s i) ^ 2 := by
      filter_upwards [ae_mono (Measure.restrict_mono hci_sub le_rfl) hM_ae] with q hq
      exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    calc
      |∫ q in domainVoronoiCell Ω s i, (ρ₁ q - ρ₂ q) * dist q (s i) ^ 2 ∂μ|
        ≤ ∫ q in domainVoronoiCell Ω s i, |(ρ₁ q - ρ₂ q) * dist q (s i) ^ 2| ∂μ :=
          abs_integral_le_integral_abs
      _ = ∫ q in domainVoronoiCell Ω s i, |ρ₁ q - ρ₂ q| * dist q (s i) ^ 2 ∂μ := by
          refine setIntegral_congr_fun hci_meas fun q _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg (dist q (s i)))]
      _ ≤ ∫ q in domainVoronoiCell Ω s i, M * dist q (s i) ^ 2 ∂μ :=
          integral_mono_ae hint_abs hint_rhs h_ae_ci
      _ = M * ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ := integral_const_mul M _
  calc
    |∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, (ρ₁ q - ρ₂ q) * dist q (s i) ^ 2 ∂μ|
      ≤ ∑ i : Fin N, |∫ q in domainVoronoiCell Ω s i, (ρ₁ q - ρ₂ q) * dist q (s i) ^ 2 ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, M * ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ :=
        Finset.sum_le_sum fun i _ ↦ hcell i
    _ = M * ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, dist q (s i) ^ 2 ∂μ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ M * voronoiSecondMomentSup Ω μ N :=
        mul_le_mul_of_nonneg_left
          (sum_integral_dist_sq_le_voronoiSecondMomentSup hΩ hΩ_bdd hs hμΩ) hM0
    _ = voronoiSecondMomentSup Ω μ N * M := mul_comm _ _

/-- Pointwise supremum Lipschitz bound for `Metric.coverageCost` with respect to the density
`ρ`. -/
theorem abs_coverageCost_sub_le_of_sup {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X}
    {ρ₁ ρ₂ : X → ℝ} (hρ₁ : IntegrableOn ρ₁ Ω μ) (hρ₂ : IntegrableOn ρ₂ Ω μ)
    {M : ℝ} (hM : ∀ q ∈ Ω, |ρ₁ q - ρ₂ q| ≤ M) {N : ℕ} {s : Fin N → X}
    (hs : ∀ i : Fin N, s i ∈ Ω) (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    |coverageCost Ω μ ρ₁ s - coverageCost Ω μ ρ₂ s| ≤ voronoiSecondMomentSup Ω μ N * M := by
  rcases Set.eq_empty_or_nonempty Ω with rfl | ⟨q₀, hq₀⟩
  · have hzero : ∀ ρ : X → ℝ, coverageCost (∅ : Set X) μ ρ s = 0 := fun ρ ↦ by
      simp [coverageCost_def, domainVoronoiCell_def]
    have hsup : voronoiSecondMomentSup (∅ : Set X) μ N = 0 := by
      refine le_antisymm ?_ (voronoiSecondMomentSup_nonneg ∅ μ N)
      simpa using voronoiSecondMomentSup_le_diam_sq_mul_measure MeasurableSet.empty
        Bornology.isBounded_empty N (by simp)
    rw [hzero ρ₁, hzero ρ₂, hsup, sub_self, abs_zero, zero_mul]
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM q₀ hq₀)
    exact abs_coverageCost_sub_le_of_ae hΩ hΩ_bdd hμΩ hρ₁ hρ₂ hM0
      (ae_restrict_of_forall_mem hΩ hM) hs

/-- Essential supremum ($L^\infty(\Omega, \mu)$) Lipschitz bound for `Metric.coverageCost` with
respect to the density `ρ`. -/
theorem abs_coverageCost_sub_le_eLpNorm {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X}
    {ρ₁ ρ₂ : X → ℝ} (hρ₁ : IntegrableOn ρ₁ Ω μ) (hρ₂ : IntegrableOn ρ₂ Ω μ)
    (he : eLpNorm (fun q ↦ ρ₁ q - ρ₂ q) ⊤ (μ.restrict Ω) ≠ ⊤)
    {N : ℕ} {s : Fin N → X} (hs : ∀ i : Fin N, s i ∈ Ω)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    |coverageCost Ω μ ρ₁ s - coverageCost Ω μ ρ₂ s| ≤
      voronoiSecondMomentSup Ω μ N *
        (eLpNorm (fun q ↦ ρ₁ q - ρ₂ q) ⊤ (μ.restrict Ω)).toReal := by
  let f : X → ℝ := fun q ↦ ρ₁ q - ρ₂ q
  have hmeas : AEStronglyMeasurable f (μ.restrict Ω) := aestronglyMeasurable_of_eLpNorm_ne_top he
  have hM_ae : ∀ᵐ q ∂(μ.restrict Ω), |f q| ≤ (eLpNorm f ⊤ (μ.restrict Ω)).toReal := by
    have hae : ∀ᵐ q ∂(μ.restrict Ω), ‖f q‖ₑ ≤ eLpNorm f ⊤ (μ.restrict Ω) := by
      simpa only [eLpNorm_exponent_top hmeas] using
        ae_le_eLpNormEssSup (f := f) (μ := μ.restrict Ω)
    filter_upwards [hae] with q hq
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal he] at hq
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hq
  exact abs_coverageCost_sub_le_of_ae hΩ hΩ_bdd hμΩ hρ₁ hρ₂ ENNReal.toReal_nonneg hM_ae hs

end DensityLipschitz

/-! ### Explicit One-Dimensional Evaluations on $\mathbb{R}$ -/

section RealWitnesses

private lemma volume_Ioo_zero_two_ne_top : volume (Set.Ioo (0 : ℝ) 2) ≠ ⊤ := by
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

private lemma setIntegral_Ioo_sub_sq {u v c : ℝ} (huv : u ≤ v) :
    ∫ q in Set.Ioo u v, (q - c) ^ 2 ∂volume = ((v - c) ^ 3 - (u - c) ^ 3) / 3 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv]
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ ↦ (t - c) ^ 3 / 3) ((x - c) ^ 2) x := fun x _ ↦ by
    simpa using (((hasDerivAt_id x).sub_const c).pow 3).div_const 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable u v)]
  ring

private lemma coverageCost_real_Ioo_one_of_midpoint_one {a b : ℝ} (hab : a < b)
    (hmid : (a + b) / 2 = 1) :
    coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![a, b] =
      ((1 - a) ^ 3 - (0 - a) ^ 3) / 3 + ((2 - b) ^ 3 - (1 - b) ^ 3) / 3 := by
  obtain ⟨hc0, hc1⟩ :=
    domainVoronoiCell_real_Ioo_of_midpoint hab hmid (by norm_num) (by norm_num)
  rw [coverageCost_def, Fin.sum_univ_two, hc0, hc1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
    Real.dist_eq, sq_abs, setIntegral_Ioo_sub_sq (by norm_num : (0 : ℝ) ≤ 1),
    setIntegral_Ioo_sub_sq (by norm_num : (1 : ℝ) ≤ 2)]

/-- Exact uniform-density coverage cost `1 / 6` on `(0, 2)` for `s = ![1/2, 3/2]`. -/
theorem coverageCost_real_Ioo_one_half_three_halves :
    coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![(1 / 2 : ℝ), 3 / 2] =
      1 / 6 := by
  rw [coverageCost_real_Ioo_one_of_midpoint_one (by norm_num) (by norm_num)]
  norm_num

/-- Exact uniform-density coverage cost `7 / 24` on `(0, 2)` for `s = ![1/4, 7/4]`. -/
theorem coverageCost_real_Ioo_one_fourth_seven_fourths :
    coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![(1 / 4 : ℝ), 7 / 4] =
      7 / 24 := by
  rw [coverageCost_real_Ioo_one_of_midpoint_one (by norm_num) (by norm_num)]
  norm_num

/-- Strict positivity of `Metric.voronoiSecondMomentSup (Set.Ioo (0 : ℝ) 2) volume 2` via
`Metric.voronoiSecondMomentSup_pos_of_ball`. -/
theorem voronoiSecondMomentSup_real_Ioo_pos :
    0 < voronoiSecondMomentSup (Set.Ioo (0 : ℝ) 2) volume 2 := by
  have hball : Metric.ball (1 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 2 := by
    intro q hq
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hq
    exact ⟨by linarith, by linarith⟩
  have hann_sub : Set.Ioo (0 : ℝ) (1 / 2) ⊆
      Metric.ball (1 : ℝ) 1 \ Metric.closedBall (1 : ℝ) (1 / 2) := by
    intro q hq
    rw [Set.mem_Ioo] at hq
    rw [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, Real.dist_eq, not_le]
    exact ⟨abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩, lt_abs.mpr (Or.inr (by linarith))⟩
  have hpos : 0 < volume (Metric.ball (1 : ℝ) 1 \ Metric.closedBall (1 : ℝ) (1 / 2)) := by
    have h1 : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) (1 / 2)) := by
      rw [Real.volume_Ioo]
      norm_num
    exact h1.trans_le (measure_mono hann_sub)
  exact voronoiSecondMomentSup_pos_of_ball measurableSet_Ioo (isBounded_Ioo 0 2)
    (by norm_num) hball hpos volume_Ioo_zero_two_ne_top

/-- Explicit upper bound `voronoiSecondMomentSup (Set.Ioo (0 : ℝ) 2) volume 2 ≤ 8`. -/
theorem voronoiSecondMomentSup_real_Ioo_le_eight :
    voronoiSecondMomentSup (Set.Ioo (0 : ℝ) 2) volume 2 ≤ 8 := by
  have hle := voronoiSecondMomentSup_le_diam_sq_mul_measure measurableSet_Ioo
    (isBounded_Ioo 0 2) (μ := volume) 2 volume_Ioo_zero_two_ne_top
  have hdiam : Metric.diam (Set.Ioo (0 : ℝ) 2) = 2 := by
    rw [Real.diam_Ioo (by norm_num)]
    norm_num
  have hvol : volume.real (Set.Ioo (0 : ℝ) 2) = 2 := by
    rw [Measure.real, Real.volume_Ioo]
    norm_num
  rw [hdiam, hvol] at hle
  linarith

end RealWitnesses

end Metric

end
