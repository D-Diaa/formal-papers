module

public import PaperLib.Geometry.MeasureTheory.DivergenceMeasureField
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Polyhedral Flow Reduction, Convex Projection, and Acyclic Cost Bounds

This module develops under standard Lean axioms the convex-analytic, measure-theoretic, and
finite-graph reduction tools for polyhedral mass fluxes on Euclidean space $\mathbb{R}^n$:

1. **Concave nondecreasing cost functions** (`concaveOn_Ici_nonneg`, `concaveOn_Ici_subadditive`,
   `concaveOn_Ici_mul_one_le`, `concaveOn_Ici_eq_zero_of_one_eq_zero`):
   basic nonnegativity, subadditivity, unit-interval lower linear bound, and degeneracy
   characterization for concave nondecreasing cost functions $\tau : \mathbb{R} \to \mathbb{R}$
   vanishing at $0$.
2. **Uniqueness of finite Borel measures against $C^1_c(\mathbb{R}^n)$**
   (`measure_add_eq_of_integral_sub_eq_contDiff`):
   identifies $\mu_1 + \nu_2 = \mu_2 + \nu_1$ from agreement of $\int \varphi\,d\mu_1 -
   \int \varphi\,d\nu_1$ and $\int \varphi\,d\mu_2 - \int \varphi\,d\nu_2$ on $C^1_c(\mathbb{R}^n)$.
3. **Polyhedral edge measures, variation, and support bounds** (`edgeSourceMeasure`,
   `edgeSinkMeasure`, `hasDistDiv_polyhedralFlux_edgeMeasures`, `variation_polyhedralFlux_univ_le`,
   `variation_polyhedralFlux_compl_eq_zero`):
   computes the distributional divergence $\mathrm{div}(F_E) = \sigma_+(E) - \sigma_-(E)$ and
   establishes total variation and convex-support bounds for polyhedral fluxes.
4. **Weak-$*$ stability under metric projection** (`measureWeakStarTendsto_map_metricProj`):
   shows that pushing forward a weak-$*$ convergent sequence of probability measures by the metric
   projection onto a compact convex set $K$ preserves weak-$*$ convergence to any limit supported
   in $K$.
5. **Projection, cycle elimination, and acyclic variation bound**
   (`exists_acyclic_projected_polyhedral_reduction`):
   reduces any nonnegative-weight polyhedral flux between probability measures to an acyclic
   polyhedral flux supported in a compact convex set $K$ with edge weights in $[0, 1]$,
   non-increasing branched transport cost, and total variation bounded by
   $\mathcal{J}^\tau(E) / \tau(1)$ whenever $\tau(1) > 0$.

## Main definitions

- `PaperLib.Geometry.MeasureTheory.edgeSourceMeasure`
- `PaperLib.Geometry.MeasureTheory.edgeSinkMeasure`

## Main results

- `PaperLib.Geometry.MeasureTheory.concaveOn_Ici_nonneg`
- `PaperLib.Geometry.MeasureTheory.concaveOn_Ici_subadditive`
- `PaperLib.Geometry.MeasureTheory.concaveOn_Ici_mul_one_le`
- `PaperLib.Geometry.MeasureTheory.concaveOn_Ici_eq_zero_of_one_eq_zero`
- `PaperLib.Geometry.MeasureTheory.measure_add_eq_of_integral_sub_eq_contDiff`
- `PaperLib.Geometry.MeasureTheory.hasDistDiv_polyhedralFlux_edgeMeasures`
- `PaperLib.Geometry.MeasureTheory.variation_polyhedralFlux_univ_le`
- `PaperLib.Geometry.MeasureTheory.variation_polyhedralFlux_compl_eq_zero`
- `PaperLib.Geometry.MeasureTheory.measureWeakStarTendsto_map_metricProj`
- `PaperLib.Geometry.MeasureTheory.exists_acyclic_projected_polyhedral_reduction`

## References

- A. Brancolini and B. Wirth, *General transport problems with branched minimizers as functionals
  of 1-currents with prescribed boundary*, Calc. Var. Partial Differential Equations 57 (2018),
  Article 82, Lemma 2.4 and Theorem 2.10.
-/

public section

namespace PaperLib.Geometry.MeasureTheory

open _root_.MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Section 1: Concave Nondecreasing Cost Functions -/

section ConcaveCost

/-- A monotone function $\tau : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with $\tau(0) = 0$ is
nonnegative on $[0, \infty)$. -/
theorem concaveOn_Ici_nonneg {τ : ℝ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Ici 0))
    {m : ℝ} (hm : 0 ≤ m) : 0 ≤ τ m := by
  simpa [hτ0] using hτ_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hm hm

/-- A concave function $\tau : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with $\tau(0) = 0$ is
subadditive on $[0, \infty)$. -/
theorem concaveOn_Ici_subadditive {τ : ℝ → ℝ} (hτ0 : τ 0 = 0)
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    τ (m₁ + m₂) ≤ τ m₁ + τ m₂ := by
  rcases hm₁.eq_or_lt with rfl | hm₁_pos
  · simp [hτ0]
  rcases hm₂.eq_or_lt with rfl | hm₂_pos
  · simp [hτ0]
  set s : ℝ := m₁ + m₂
  have hs : 0 < s := add_pos hm₁_pos hm₂_pos
  have h1 : (1 - m₁ / s) * τ 0 + (m₁ / s) * τ s ≤ τ m₁ := by
    have h := hτ_conc.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs.le
      (show 0 ≤ 1 - m₁ / s by rw [sub_nonneg, div_le_one hs]; linarith)
      (div_nonneg hm₁_pos.le hs.le) (by ring)
    have hpt : (1 - m₁ / s) • (0 : ℝ) + (m₁ / s) • s = m₁ := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ m₁ hs.ne'
    rw [hpt] at h
    simpa only [smul_eq_mul] using h
  have h2 : (1 - m₂ / s) * τ 0 + (m₂ / s) * τ s ≤ τ m₂ := by
    have h := hτ_conc.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs.le
      (show 0 ≤ 1 - m₂ / s by rw [sub_nonneg, div_le_one hs]; linarith)
      (div_nonneg hm₂_pos.le hs.le) (by ring)
    have hpt : (1 - m₂ / s) • (0 : ℝ) + (m₂ / s) • s = m₂ := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ m₂ hs.ne'
    rw [hpt] at h
    simpa only [smul_eq_mul] using h
  rw [hτ0, mul_zero, zero_add] at h1 h2
  have hsum : (m₁ / s) * τ s + (m₂ / s) * τ s = τ s := by
    rw [← add_mul, ← add_div, div_self hs.ne', one_mul]
  linarith

/-- A concave function $\tau : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with $\tau(0) = 0$
satisfies $m \, \tau(1) \le \tau(m)$ for all $m \in [0, 1]$. -/
theorem concaveOn_Ici_mul_one_le {τ : ℝ → ℝ} (hτ0 : τ 0 = 0)
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    m * τ 1 ≤ τ m := by
  have h := hτ_conc.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show (0 : ℝ) ≤ 1 by norm_num)
    (sub_nonneg.mpr hm1) hm0 (by ring)
  simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, hτ0] using h

/-- A monotone concave function $\tau : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with
$\tau(0) = \tau(1) = 0$ vanishes identically on $[0, \infty)$. -/
theorem concaveOn_Ici_eq_zero_of_one_eq_zero {τ : ℝ → ℝ} (hτ0 : τ 0 = 0)
    (hτ_mono : MonotoneOn τ (Set.Ici 0)) (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ)
    (hτ1 : τ 1 = 0) {m : ℝ} (hm : 0 ≤ m) : τ m = 0 := by
  have hnonneg : 0 ≤ τ m := concaveOn_Ici_nonneg hτ0 hτ_mono hm
  rcases le_or_gt m 1 with hm1 | hm1
  · have hle : τ m ≤ τ 1 := hτ_mono hm (show (0 : ℝ) ≤ 1 by norm_num) hm1
    linarith
  · have hm_pos : 0 < m := lt_trans zero_lt_one hm1
    have h := hτ_conc.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hm
      (show 0 ≤ 1 - 1 / m by rw [sub_nonneg, div_le_one hm_pos]; exact hm1.le)
      (div_nonneg zero_le_one hm_pos.le) (by ring)
    have hpt : (1 - 1 / m) • (0 : ℝ) + (1 / m) • m = 1 := by
      simp only [smul_eq_mul, mul_zero, zero_add, one_div]
      exact inv_mul_cancel₀ hm_pos.ne'
    rw [hpt, smul_eq_mul, smul_eq_mul, hτ0, hτ1, mul_zero, zero_add] at h
    have hle : τ m ≤ 0 := by
      have hmul := mul_nonpos_of_nonneg_of_nonpos hm_pos.le h
      rwa [show m * (1 / m * τ m) = τ m by field_simp [hm_pos.ne']] at hmul
    linarith

end ConcaveCost

/-! ### Section 2: Uniqueness of Finite Borel Measures Against $C^1_c(\mathbb{R}^n)$ -/

section MeasureUniqueness

private def openBox {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, a i < x i ∧ x i < b i}

private lemma isOpen_openBox {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    IsOpen (openBox a b) := by
  have heq :
      openBox a b = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | a i < x i ∧ x i < b i} := by
    ext x
    simp [openBox]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i :=
    (EuclideanSpace.proj i).continuous
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

private lemma isPiSystem_openBox (n : ℕ) :
    IsPiSystem {s : Set (EuclideanSpace ℝ (Fin n)) | ∃ a b, s = openBox a b} := by
  rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ _
  refine ⟨WithLp.toLp 2 fun i ↦ max (a₁ i) (a₂ i), WithLp.toLp 2 fun i ↦ min (b₁ i) (b₂ i), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, openBox, Set.mem_ofPred_eq, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩
  · intro h
    exact ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩

private lemma measurableSpace_eq_generateFrom_openBox (n : ℕ) :
    (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))) =
      MeasurableSpace.generateFrom
        {s : Set (EuclideanSpace ℝ (Fin n)) | ∃ a b, s = openBox a b} := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n))]
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    let ratBox (pq : (Fin n → ℚ) × (Fin n → ℚ)) : Set (EuclideanSpace ℝ (Fin n)) :=
      openBox (WithLp.toLp 2 fun i ↦ (pq.1 i : ℝ)) (WithLp.toLp 2 fun i ↦ (pq.2 i : ℝ))
    let I : Set ((Fin n → ℚ) × (Fin n → ℚ)) := {pq | ratBox pq ⊆ U}
    have hU_eq : U = ⋃ pq ∈ I, ratBox pq := by
      apply Set.Subset.antisymm
      · intro x hxU
        obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x hxU
        have hstep_pos : 0 < r / ((n : ℝ) + 1) := div_pos hr_pos (by positivity)
        have hrat : ∀ i : Fin n, ∃ p q : ℚ,
            x i - r / ((n : ℝ) + 1) < (p : ℝ) ∧ (p : ℝ) < x i ∧
            x i < (q : ℝ) ∧ (q : ℝ) < x i + r / ((n : ℝ) + 1) := by
          intro i
          obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self (x i) hstep_pos)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (x i) hstep_pos)
          exact ⟨p, q, hp1, hp2, hq1, hq2⟩
        choose p q hp1 hp2 hq1 hq2 using hrat
        refine Set.mem_biUnion (x := (p, q)) ?_ ?_
        · intro y hy
          apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          have hcoord : ∀ i : Fin n, ‖y i - x i‖ < r / ((n : ℝ) + 1) := by
            intro i
            have hyi := hy i
            simp only [Real.norm_eq_abs, abs_lt]
            constructor <;> linarith [hp1 i, hp2 i, hq1 i, hq2 i, hyi.1, hyi.2]
          have hsq : ‖y - x‖ ^ 2 < r ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hle : ∑ i : Fin n, ‖(y - x) i‖ ^ 2 ≤
                ∑ _i : Fin n, (r / ((n : ℝ) + 1)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hc := hcoord i
              have hnn : 0 ≤ ‖y i - x i‖ := norm_nonneg _
              simpa [PiLp.sub_apply] using sq_le_sq' (by linarith) hc.le
            have hsum_eq : ∑ _i : Fin n, (r / ((n : ℝ) + 1)) ^ 2 =
                (n : ℝ) * (r / ((n : ℝ) + 1)) ^ 2 := by simp
            have hstep_sq : 0 < (r / ((n : ℝ) + 1)) ^ 2 := sq_pos_of_pos hstep_pos
            have hlt_sq : (n : ℝ) * (r / ((n : ℝ) + 1)) ^ 2 <
                ((n : ℝ) + 1) ^ 2 * (r / ((n : ℝ) + 1)) ^ 2 := by
              refine mul_lt_mul_of_pos_right ?_ hstep_sq
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
            have hcancel : ((n : ℝ) + 1) ^ 2 * (r / ((n : ℝ) + 1)) ^ 2 = r ^ 2 := by
              field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
            linarith
          nlinarith [norm_nonneg (y - x)]
        · intro i
          exact ⟨hp2 i, hq1 i⟩
      · exact Set.iUnion₂_subset fun _ hpq ↦ hpq
    rw [hU_eq]
    refine MeasurableSet.biUnion (Set.to_countable I) fun pq _ ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom ⟨_, _, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨a, b, rfl⟩
    exact (isOpen_openBox a b).measurableSet

private lemma measure_openBox_eq_of_integral_eq {n : ℕ}
    {α β : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, φ x ∂α = ∫ x, φ x ∂β)
    (a b : EuclideanSpace ℝ (Fin n)) :
    α (openBox a b) = β (openBox a b) := by
  by_cases hab : ∀ i : Fin n, a i < b i
  · let c : Fin n → ℝ := fun i ↦ (a i + b i) / 2
    let r : Fin n → ℝ := fun i ↦ (b i - a i) / 2
    have hr_pos : ∀ i : Fin n, 0 < r i := fun i ↦ by
      dsimp only [r]
      linarith [hab i]
    let g : ∀ i : Fin n, ℕ → ContDiffBump (c i) := fun i k ↦
      { rIn := r i * (1 - 1 / ((k : ℝ) + 2))
        rOut := r i
        rIn_pos := by
          have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hfrac : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr hk
          exact mul_pos (hr_pos i) (sub_pos.mpr hfrac)
        rIn_lt_rOut := by
          have hpos : 0 < 1 / ((k : ℝ) + 2) := div_pos zero_lt_one (by positivity)
          nlinarith [hr_pos i] }
    let φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ ∏ i : Fin n, g i k (x i)
    have hKbox : IsCompact
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i)} := by
      have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i)} =
          (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        rfl
      rw [heq]
      exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hφ_cd : ∀ k, ContDiff ℝ 1 (φ k) := by
      intro k
      have hprod : ∀ s : Finset (Fin n),
          ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ s, g i k (x i)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using contDiff_const
        | cons i s hi ih =>
          have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
          have hgi : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ g i k (x i)) :=
            (((g i k).contDiff (n := (1 : ℕ∞))).of_le (by simp)).comp hproj
          simpa only [Finset.prod_cons] using hgi.mul ih
      exact hprod Finset.univ
    have hφ_cs : ∀ k, HasCompactSupport (φ k) := by
      intro k
      refine HasCompactSupport.of_support_subset_isCompact hKbox fun x hx i ↦ ?_
      have hgi_ne : g i k (x i) ≠ 0 := by
        intro h0
        apply hx
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      have hmem : x i ∈ Metric.ball (c i) (r i) := by
        by_contra hnot
        exact hgi_ne ((g i k).zero_of_le_dist (not_lt.mp (by simpa [Metric.mem_ball] using hnot)))
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
      constructor <;> dsimp only [c, r] at hmem <;> linarith
    have hφ_nonneg : ∀ k x, 0 ≤ φ k x := fun k x ↦
      Finset.prod_nonneg fun i _ ↦ (g i k).nonneg
    have hφ_le_one : ∀ k x, φ k x ≤ 1 := by
      intro k x
      have hprod : ∀ s : Finset (Fin n), ∏ i ∈ s, g i k (x i) ≤ 1 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s hi ih =>
          rw [Finset.prod_cons]
          nlinarith [(g i k).nonneg (x := x i), (g i k).le_one (x := x i),
            Finset.prod_nonneg (s := s) fun j _ ↦ (g j k).nonneg (x := x j)]
      exact hprod Finset.univ
    have hφ_lim : ∀ x, Tendsto (fun k ↦ φ k x) atTop
        (𝓝 ((openBox a b).indicator (fun _ ↦ (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ openBox a b
      · rw [Set.indicator_of_mem hx]
        have hexN : ∀ i : Fin n, ∃ N : ℕ, ∀ k ≥ N, g i k (x i) = 1 := by
          intro i
          have hdist_lt : |x i - c i| < r i := by
            rw [abs_lt]
            have hxi := hx i
            dsimp only [c, r]
            constructor <;> linarith
          have hgap : 0 < 1 - |x i - c i| / r i := by
            rw [sub_pos, div_lt_one (hr_pos i)]
            exact hdist_lt
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hgap
          refine ⟨N, fun k hk ↦ ?_⟩
          apply (g i k).one_of_mem_closedBall
          rw [Metric.mem_closedBall, Real.dist_eq]
          have hk1 : 1 / ((k : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          have h1 : |x i - c i| / r i ≤ 1 - 1 / ((k : ℝ) + 2) := by linarith
          calc |x i - c i| = r i * (|x i - c i| / r i) := by field_simp [(hr_pos i).ne']
            _ ≤ r i * (1 - 1 / ((k : ℝ) + 2)) :=
                mul_le_mul_of_nonneg_left h1 (hr_pos i).le
        choose N hN using hexN
        refine tendsto_atTop_of_eventually_const (i₀ := Finset.univ.sup N) fun k hk ↦ ?_
        have h1 : ∀ i : Fin n, g i k (x i) = 1 :=
          fun i ↦ hN i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)
        simp [φ, h1]
      · rw [Set.indicator_of_notMem hx]
        have hex : ∃ i : Fin n, ¬ (a i < x i ∧ x i < b i) := by
          simpa [openBox] using hx
        obtain ⟨i₀, hi₀⟩ := hex
        have hzero : ∀ k, φ k x = 0 := by
          intro k
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          apply (g i₀ k).zero_of_le_dist
          rw [Real.dist_eq]
          dsimp only [g, c, r]
          rcases not_and_or.mp hi₀ with hle | hge
          · rw [abs_of_nonpos (by linarith [hab i₀])]
            linarith [hab i₀]
          · rw [abs_of_nonneg (by linarith [hab i₀])]
            linarith [hab i₀]
        simp only [hzero]
        exact tendsto_const_nhds
    have hlim : ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ],
        Tendsto (fun k ↦ ∫ x, φ k x ∂μ) atTop
          (𝓝 (∫ x, (openBox a b).indicator (fun _ ↦ (1 : ℝ)) x ∂μ)) := fun μ _ ↦
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (hφ_cd k).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hφ_nonneg k x)]
          exact hφ_le_one k x)
        (Filter.Eventually.of_forall hφ_lim)
    have hlim_α := hlim α
    have hlim_β := hlim β
    have hseq_eq : (fun k ↦ ∫ x, φ k x ∂α) = fun k ↦ ∫ x, φ k x ∂β := by
      funext k
      exact h (φ k) (hφ_cd k) (hφ_cs k)
    rw [hseq_eq] at hlim_α
    have hint_eq := tendsto_nhds_unique hlim_α hlim_β
    rw [integral_indicator (isOpen_openBox a b).measurableSet,
      integral_indicator (isOpen_openBox a b).measurableSet,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hint_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top α _) (measure_ne_top β _)).mp hint_eq
  · have hempty : openBox a b = ∅ := by
      ext x
      simp only [openBox, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hab fun i ↦ (hx i).1.trans (hx i).2
    rw [hempty, measure_empty, measure_empty]

/-- Two pairs of finite Borel measures on $\mathbb{R}^n$ whose signed integrals agree on every
compactly supported $C^1$ test function satisfy $\mu_1 + \nu_2 = \mu_2 + \nu_1$. -/
theorem measure_add_eq_of_integral_sub_eq_contDiff {n : ℕ}
    {μ₁ ν₁ μ₂ ν₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, φ x ∂μ₁ - ∫ x, φ x ∂ν₁ = ∫ x, φ x ∂μ₂ - ∫ x, φ x ∂ν₂) :
    μ₁ + ν₂ = μ₂ + ν₁ := by
  let α : Measure (EuclideanSpace ℝ (Fin n)) := μ₁ + ν₂
  let β : Measure (EuclideanSpace ℝ (Fin n)) := μ₂ + ν₁
  have hαβ : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, φ x ∂α = ∫ x, φ x ∂β := by
    intro φ hφ hKφ
    have hi₁ := hφ.continuous.integrable_of_hasCompactSupport hKφ (μ := μ₁)
    have hi₂ := hφ.continuous.integrable_of_hasCompactSupport hKφ (μ := ν₂)
    have hi₃ := hφ.continuous.integrable_of_hasCompactSupport hKφ (μ := μ₂)
    have hi₄ := hφ.continuous.integrable_of_hasCompactSupport hKφ (μ := ν₁)
    dsimp only [α, β]
    rw [integral_add_measure hi₁ hi₂, integral_add_measure hi₃ hi₄]
    linarith [h φ hφ hKφ]
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    openBox (WithLp.toLp 2 fun _ ↦ -((k : ℝ) + 1)) (WithLp.toLp 2 fun _ ↦ (k : ℝ) + 1)
  refine Measure.ext_of_generateFrom_of_iUnion
    {s : Set (EuclideanSpace ℝ (Fin n)) | ∃ a b, s = openBox a b} B
    (measurableSpace_eq_generateFrom_openBox n) (isPiSystem_openBox n) ?_ ?_ ?_ ?_
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⌈‖x‖⌉₊, fun i ↦ ?_⟩
    have hxi : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hceil : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil ‖x‖
    have hlt : |x i| < (⌈‖x‖⌉₊ : ℝ) + 1 := by linarith
    rw [abs_lt] at hlt
    exact ⟨hlt.1, hlt.2⟩
  · intro k
    exact ⟨_, _, rfl⟩
  · intro k
    exact measure_ne_top α (B k)
  · rintro _ ⟨a, b, rfl⟩
    exact measure_openBox_eq_of_integral_eq hαβ a b

end MeasureUniqueness

/-! ### Section 3: Polyhedral Edge Measures, Variation, and Support Bounds -/

section PolyhedralEdgeMeasures

variable {n : ℕ}

/-- Discrete source Borel measure $\sum_{(m, x, y) \in E} \max(m, 0) \, \delta_x$ of a finite
weighted directed edge list on $\mathbb{R}^n$. -/
noncomputable def edgeSourceMeasure
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (edges.map fun e ↦ ENNReal.ofReal e.1 • Measure.dirac e.2.1).sum

/-- Discrete sink Borel measure $\sum_{(m, x, y) \in E} \max(m, 0) \, \delta_y$ of a finite
weighted directed edge list on $\mathbb{R}^n$. -/
noncomputable def edgeSinkMeasure
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (edges.map fun e ↦ ENNReal.ofReal e.1 • Measure.dirac e.2.2).sum

/-- The empty edge list has zero source measure. -/
@[simp]
theorem edgeSourceMeasure_nil :
    edgeSourceMeasure ([] : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) = 0 :=
  by rfl

/-- Prepending a weighted edge adds its weighted source Dirac mass to `edgeSourceMeasure`. -/
@[simp]
theorem edgeSourceMeasure_cons
    (e : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    edgeSourceMeasure (e :: edges) =
      ENNReal.ofReal e.1 • Measure.dirac e.2.1 + edgeSourceMeasure edges := by
  rfl

/-- The empty edge list has zero sink measure. -/
@[simp]
theorem edgeSinkMeasure_nil :
    edgeSinkMeasure ([] : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) = 0 := by
  rfl

/-- Prepending a weighted edge adds its weighted sink Dirac mass to `edgeSinkMeasure`. -/
@[simp]
theorem edgeSinkMeasure_cons
    (e : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    edgeSinkMeasure (e :: edges) =
      ENNReal.ofReal e.1 • Measure.dirac e.2.2 + edgeSinkMeasure edges := by
  rfl

private lemma isFiniteMeasure_ofReal_smul_dirac (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) :=
  ⟨by simp [ENNReal.ofReal_lt_top]⟩

/-- Every finite weighted edge list has a finite source measure. -/
instance isFiniteMeasure_edgeSourceMeasure
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    IsFiniteMeasure (edgeSourceMeasure edges) := by
  induction edges with
  | nil => rw [edgeSourceMeasure_nil]; infer_instance
  | cons e es ih =>
    rw [edgeSourceMeasure_cons]
    have : IsFiniteMeasure (ENNReal.ofReal e.1 • Measure.dirac e.2.1) :=
      isFiniteMeasure_ofReal_smul_dirac e.1 e.2.1
    infer_instance

/-- Every finite weighted edge list has a finite sink measure. -/
instance isFiniteMeasure_edgeSinkMeasure
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    IsFiniteMeasure (edgeSinkMeasure edges) := by
  induction edges with
  | nil => rw [edgeSinkMeasure_nil]; infer_instance
  | cons e es ih =>
    rw [edgeSinkMeasure_cons]
    have : IsFiniteMeasure (ENNReal.ofReal e.1 • Measure.dirac e.2.2) :=
      isFiniteMeasure_ofReal_smul_dirac e.1 e.2.2
    infer_instance

/-- Every nonnegative-weight polyhedral flux satisfies the distributional divergence identity
$\mathrm{div}(F_E) = \sigma_+(E) - \sigma_-(E)$. -/
theorem hasDistDiv_polyhedralFlux_edgeMeasures
    {edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hedges : ∀ e ∈ edges, 0 ≤ e.1) :
    HasDistDiv (polyhedralFlux edges) (edgeSourceMeasure edges) (edgeSinkMeasure edges) := by
  induction edges with
  | nil =>
    rw [polyhedralFlux_nil, edgeSourceMeasure_nil, edgeSinkMeasure_nil]
    exact HasDistDiv.zero
  | cons e es ih =>
    rw [polyhedralFlux_cons, edgeSourceMeasure_cons, edgeSinkMeasure_cons]
    have he : 0 ≤ e.1 := hedges e List.mem_cons_self
    have hes : ∀ e' ∈ es, 0 ≤ e'.1 := fun e' he' ↦ hedges e' (List.mem_cons_of_mem e he')
    exact ((hasDistDiv_segmentVectorMeasure e.2.1 e.2.2).smul_of_nonneg he).add (ih hes)

/-- The total variation of a nonnegative-weight polyhedral flux is bounded above by the weighted
sum of Euclidean edge lengths. -/
theorem variation_polyhedralFlux_univ_le
    {edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hedges : ∀ e ∈ edges, 0 ≤ e.1) :
    (polyhedralFlux edges).variation Set.univ ≤
      (edges.map fun e ↦ ENNReal.ofReal e.1 * edist e.2.1 e.2.2).sum := by
  induction edges with
  | nil =>
    simp [polyhedralFlux_nil, VectorMeasure.variation_zero]
  | cons e es ih =>
    have he : 0 ≤ e.1 := hedges e List.mem_cons_self
    have hes : ∀ e' ∈ es, 0 ≤ e'.1 := fun e' he' ↦ hedges e' (List.mem_cons_of_mem e he')
    rw [polyhedralFlux_cons, List.map_cons, List.sum_cons]
    refine (VectorMeasure.variation_add_le Set.univ).trans ?_
    rw [add_apply, VectorMeasure.variation_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
      variation_segmentVectorMeasure_univ]
    have he_norm : ((‖e.1‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal e.1 := by
      rw [ENNReal.ofReal_eq_coe_nnreal he]
      congr 1
      ext
      exact Real.norm_of_nonneg he
    rw [he_norm]
    exact add_le_add le_rfl (ih hes)

/-- If every edge endpoint of a polyhedral flux lies in a convex set $K \subseteq \mathbb{R}^n$,
then the total variation of the flux vanishes on $K^c$. -/
theorem variation_polyhedralFlux_compl_eq_zero
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_conv : Convex ℝ K)
    {edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hK_edges : ∀ e ∈ edges, e.2.1 ∈ K ∧ e.2.2 ∈ K) :
    (polyhedralFlux edges).variation Kᶜ = 0 := by
  induction edges with
  | nil =>
    simp [polyhedralFlux_nil, VectorMeasure.variation_zero]
  | cons e es ih =>
    have he := hK_edges e List.mem_cons_self
    have hes : ∀ e' ∈ es, e'.2.1 ∈ K ∧ e'.2.2 ∈ K :=
      fun e' he' ↦ hK_edges e' (List.mem_cons_of_mem e he')
    rw [polyhedralFlux_cons]
    refine le_antisymm ?_ bot_le
    refine (VectorMeasure.variation_add_le Kᶜ).trans ?_
    rw [add_apply, VectorMeasure.variation_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
      variation_segmentVectorMeasure, ih hes, add_zero]
    have hseg_meas : MeasurableSet (segment ℝ e.2.1 e.2.2) := by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image
        (lipschitzWith_lineMap e.2.1 e.2.2).continuous).isClosed.measurableSet
    rw [Measure.restrict_apply' hseg_meas]
    have hdisj : Kᶜ ∩ segment ℝ e.2.1 e.2.2 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxK hxseg
      exact hxK (hK_conv.segment_subset he.1 he.2 hxseg)
    rw [hdisj, measure_empty, mul_zero]

end PolyhedralEdgeMeasures

/-! ### Section 4: Weak-$*$ Stability Under Metric Projection -/

section WeakStarMetricProj

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Pushing forward a weak-$*$ convergent sequence of probability measures by the metric projection
onto a compact convex set $K \subseteq \mathbb{R}^n$ preserves weak-$*$ convergence to any limit
measure supported in $K$. -/
theorem measureWeakStarTendsto_map_metricProj {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {νk : ℕ → Measure (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : MeasureWeakStarTendsto νk μ) (hμK : μ Kᶜ = 0) :
    MeasureWeakStarTendsto (fun k ↦ (νk k).map (Optimization.metricProj K)) μ := by
  rw [measureWeakStarTendsto_def] at hν ⊢
  rcases hν with ⟨hν_prob, hμ_prob, hν_tendsto⟩
  have hK_ne : K.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.compl_empty, measure_univ] at hμK
    exact one_ne_zero hμK
  let π := Optimization.metricProj K
  have hπ_cont : Continuous π := Optimization.continuous_metricProj K
  have hπ_meas : Measurable π := hπ_cont.measurable
  refine ⟨fun k ↦ ?_, hμ_prob, ?_⟩
  · have := hν_prob k
    exact isProbabilityMeasure_map_of_measurable hπ_meas
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0
  have hKR : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := R + 1
      rOut := R + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hχ_one : ∀ x ∈ K, χ x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by linarith) (hKR hx))
  have hχ_ae : (χ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [mem_ae_iff.mpr hμK] with x hx
    exact hχ_one x hx
  have hχ_int_μ : ∫ x, χ x ∂μ = 1 := by
    rw [integral_congr_ae hχ_ae, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real]
  have hχ_lim : Tendsto (fun k ↦ ∫ x, χ x ∂νk k) atTop (𝓝 1) := by
    rw [← hχ_int_μ]
    exact hν_tendsto χ χ.continuous χ.hasCompactSupport
  have hrem_lim : Tendsto (fun k ↦ 1 - ∫ x, χ x ∂νk k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hχ_lim
  intro φ hφ_cont hφ_cs
  obtain ⟨M₀, hM₀⟩ := hφ_cs.exists_bound_of_continuous hφ_cont
  let M : ℝ := max M₀ 0
  have hφ_bound : ∀ x, ‖φ x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  have hbound_tail : ∀ x, ‖(1 - χ x) * φ (π x)‖ ≤ M * (1 - χ x) := fun x ↦ by
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr χ.le_one)]
    calc (1 - χ x) * ‖φ (π x)‖ ≤ (1 - χ x) * M :=
          mul_le_mul_of_nonneg_left (hφ_bound (π x)) (sub_nonneg.mpr χ.le_one)
      _ = M * (1 - χ x) := mul_comm _ _
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x * φ (π x)
  have hψ_cont : Continuous ψ := χ.continuous.mul (hφ_cont.comp hπ_cont)
  have hψ_cs : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
  have hψ_ae : ψ =ᵐ[μ] φ := by
    filter_upwards [mem_ae_iff.mpr hμK] with x hx
    have hfix : π x = x :=
      (Optimization.metricProj_eq_self_iff hK_ne hK_comp.isClosed hK_conv).mpr hx
    simp only [ψ, hχ_one x hx, one_mul, hfix]
  have hψ_lim : Tendsto (fun k ↦ ∫ x, ψ x ∂νk k) atTop (𝓝 (∫ x, φ x ∂μ)) := by
    rw [← integral_congr_ae hψ_ae]
    exact hν_tendsto ψ hψ_cont hψ_cs
  have htail_lim : Tendsto (fun k ↦ ∫ x, (1 - χ x) * φ (π x) ∂νk k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ M * (1 - ∫ x, χ x ∂νk k)) (fun k ↦ ?_) ?_
    · have := hν_prob k
      have hχ_int : Integrable (χ : EuclideanSpace ℝ (Fin n) → ℝ) (νk k) :=
        χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
      have hdom : Integrable (fun x ↦ M * (1 - χ x)) (νk k) :=
        ((integrable_const (1 : ℝ)).sub hχ_int).const_mul M
      have hint_norm : Integrable (fun x ↦ ‖(1 - χ x) * φ (π x)‖) (νk k) :=
        hdom.mono' ((continuous_const.sub χ.continuous).mul
          (hφ_cont.comp hπ_cont)).norm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [norm_norm]; exact hbound_tail x)
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono hint_norm hdom hbound_tail).trans_eq ?_)
      rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hχ_int,
        integral_const, smul_eq_mul, mul_one]
      simp [Measure.real]
    · simpa using hrem_lim.const_mul M
  have hsplit : (fun k ↦ ∫ x, φ x ∂(νk k).map π) =
      fun k ↦ (∫ x, ψ x ∂νk k) + ∫ x, (1 - χ x) * φ (π x) ∂νk k := by
    funext k
    have := hν_prob k
    rw [integral_map hπ_meas.aemeasurable hφ_cont.aestronglyMeasurable]
    have hψ_int : Integrable ψ (νk k) := hψ_cont.integrable_of_hasCompactSupport hψ_cs
    have hχ_int : Integrable (χ : EuclideanSpace ℝ (Fin n) → ℝ) (νk k) :=
      χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
    have htail_int : Integrable (fun x ↦ (1 - χ x) * φ (π x)) (νk k) :=
      (((integrable_const (1 : ℝ)).sub hχ_int).const_mul M).mono'
        ((continuous_const.sub χ.continuous).mul (hφ_cont.comp hπ_cont)).aestronglyMeasurable
        (Filter.Eventually.of_forall hbound_tail)
    rw [← integral_add hψ_int htail_int]
    congr 1
    funext x
    simp only [ψ]
    ring
  rw [hsplit]
  simpa using hψ_lim.add htail_lim

end WeakStarMetricProj

/-! ### Section 5: Finite-Graph Cycle Elimination and Polyhedral Flow Reduction -/

section PolyhedralReduction

private lemma finset_toList_map_sum {α M : Type*} [AddCommMonoid M] (S : Finset α) (f : α → M) :
    (S.toList.map f).sum = ∑ p ∈ S, f p := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma list_map_sum_eq_finset_sum_filter {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (L : List α) (g : α → β) (f : α → M) (S : Finset β) (hS : ∀ x ∈ L, g x ∈ S) :
    (L.map f).sum = ∑ b ∈ S, ((L.filter fun x ↦ decide (g x = b)).map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ha : g a ∈ S := hS a List.mem_cons_self
    have has : ∀ x ∈ as, g x ∈ S := fun x hx ↦ hS x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, List.sum_cons, ih has]
    have hterm : ∀ b ∈ S,
        (((a :: as).filter fun x ↦ decide (g x = b)).map f).sum =
          (if g a = b then f a else 0) + ((as.filter fun x ↦ decide (g x = b)).map f).sum := by
      intro b _
      by_cases hgb : g a = b
      · simp [hgb]
      · simp [hgb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq S (g a) (fun _ ↦ f a)]
    simp [ha]

private def walkEdges {α : Type*} (l : List α) : List (α × α) :=
  l.zip l.tail

private lemma walkEdges_map_fst {α : Type*} :
    ∀ l : List α, (walkEdges l).map Prod.fst = l.dropLast
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [walkEdges, List.tail_cons, List.zip_cons_cons, List.map_cons,
      List.dropLast_cons_cons]
    exact congrArg (a :: ·) (walkEdges_map_fst (b :: rest))

private lemma walkEdges_map_snd {α : Type*} :
    ∀ l : List α, (walkEdges l).map Prod.snd = l.tail
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [walkEdges, List.tail_cons, List.zip_cons_cons, List.map_cons]
    exact congrArg (b :: ·) (walkEdges_map_snd (b :: rest))

private lemma walkEdges_length {α : Type*} (l : List α) :
    (walkEdges l).length = l.length - 1 := by
  rw [← List.length_map Prod.fst, walkEdges_map_fst, List.length_dropLast]

private lemma mem_walkEdges_iff {α : Type*} (l : List α) (p : α × α) :
    p ∈ walkEdges l ↔ ∃ (i : ℕ) (hi : i + 1 < l.length), l[i] = p.1 ∧ l[i + 1] = p.2 := by
  induction l with
  | nil => simp [walkEdges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges]
    | cons b tail =>
      simp only [walkEdges, List.tail_cons, List.zip_cons_cons, List.mem_cons]
      constructor
      · rintro (rfl | hmem)
        · exact ⟨0, by simp, rfl, rfl⟩
        · obtain ⟨i, hi, h1, h2⟩ := ih.mp hmem
          exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        cases i with
        | zero =>
          left
          exact Prod.ext (by simpa using h1.symm) (by simpa using h2.symm)
        | succ i' =>
          right
          exact ih.mpr ⟨i', Nat.lt_of_succ_lt_succ hi, h1, h2⟩

private lemma exists_walk_of_transGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    ∃ l : List α, 2 ≤ l.length ∧ l.head? = some a ∧ l.getLast? = some b ∧
      ∀ p ∈ walkEdges l, r p.1 p.2 := by
  induction h with
  | @single x hab =>
    refine ⟨[a, x], le_rfl, rfl, rfl, ?_⟩
    intro p hp
    simp only [walkEdges, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton] at hp
    simpa [hp] using hab
  | @tail c d _ hcd ih =>
    obtain ⟨l, hlen, hhead, hlast, hedges⟩ := ih
    refine ⟨l ++ [d], by simp; omega, ?_, ?_, ?_⟩
    · cases l with
      | nil => simp at hlen
      | cons x xs => simpa using hhead
    · simp
    · intro p hp
      obtain ⟨i, hi, h1, h2⟩ := (mem_walkEdges_iff (l ++ [d]) p).mp hp
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i + 1 < l.length
      · have hp' : p ∈ walkEdges l := (mem_walkEdges_iff l p).mpr ⟨i, hil, by
          simpa [List.getElem_append_left (Nat.lt_of_succ_lt hil)] using h1, by
          simpa [List.getElem_append_left hil] using h2⟩
        exact hedges p hp'
      · have hi_eq : i + 1 = l.length := by omega
        have hi_lt : i < l.length := by omega
        have h1' : l[i] = p.1 := by simpa [List.getElem_append_left hi_lt] using h1
        have h2' : d = p.2 := by
          have : (l ++ [d])[l.length]'(by simp) = d := by simp
          simpa [hi_eq, this] using h2
        have hlast_eq : l[i] = c := by
          have hne : l ≠ [] := by intro h0; subst h0; simp at hlen
          have hgl := List.getLast?_eq_some_getLast hne
          rw [hlast] at hgl
          have hc : l.getLast hne = c := Option.some.inj hgl.symm
          rw [← hc, List.getLast_eq_getElem]
          congr 1
          omega
        rw [← h1', hlast_eq, ← h2']
        exact hcd

private lemma exists_balanced_cycle {α : Type*} [DecidableEq α]
    (S : Finset (α × α)) {u : α} (hcyc : Relation.TransGen (fun a b ↦ (a, b) ∈ S) u u) :
    ∃ C : Finset (α × α), C.Nonempty ∧ C ⊆ S ∧
      ∀ z : α, (C.filter fun p ↦ p.1 = z).card = (C.filter fun p ↦ p.2 = z).card := by
  classical
  have hex : ∃ k : ℕ, ∃ l : List α, l.length = k ∧ 2 ≤ l.length ∧
      l.head? = l.getLast? ∧ ∀ p ∈ walkEdges l, p ∈ S := by
    obtain ⟨l, hlen, hh, hl, he⟩ := exists_walk_of_transGen hcyc
    exact ⟨l.length, l, rfl, hlen, hh.trans hl.symm, he⟩
  obtain ⟨l, hl_len, hl_ge2, hl_closed, hl_edges⟩ := Nat.find_spec hex
  have hmin : ∀ l' : List α, 2 ≤ l'.length → l'.head? = l'.getLast? →
      (∀ p ∈ walkEdges l', p ∈ S) → l.length ≤ l'.length := by
    intro l' h2 hcl he
    rw [hl_len]
    exact Nat.find_min' hex ⟨l', rfl, h2, hcl, he⟩
  have hnodup_drop : l.dropLast.Nodup := by
    have hcontra : ∀ {i j : ℕ} (hi : i < l.dropLast.length) (hj : j < l.dropLast.length),
        i < j → l.dropLast[i] = l.dropLast[j] → False := by
      intro i j hi hj hlt hij
      have hi_l : i < l.length := by rw [List.length_dropLast] at hi; omega
      have hj_l : j < l.length := by rw [List.length_dropLast] at hj; omega
      have hij_l : l[i] = l[j] := by simpa [List.getElem_dropLast] using hij
      let l' : List α := (l.drop i).take (j - i + 1)
      have hl'_len : l'.length = j - i + 1 := by
        simp only [l', List.length_take, List.length_drop]
        omega
      have hl'_ge2 : 2 ≤ l'.length := by omega
      have hl'_lt : l'.length < l.length := by rw [List.length_dropLast] at hj; omega
      have hl'_get : ∀ (t : ℕ) (ht : t < l'.length), l'[t] = l[i + t]'(by omega) := by
        intro t ht
        simp [l', List.getElem_take, List.getElem_drop]
      have hl'_closed : l'.head? = l'.getLast? := by
        have hne' : l' ≠ [] := by intro h0; rw [h0] at hl'_ge2; simp at hl'_ge2
        rw [List.head?_eq_some_head hne', List.getLast?_eq_some_getLast hne']
        congr 1
        rw [List.head_eq_getElem, List.getLast_eq_getElem, hl'_get 0 (by omega),
          hl'_get (l'.length - 1) (by omega)]
        simp only [add_zero]
        have hidx : i + (l'.length - 1) = j := by omega
        simpa [hidx] using hij_l
      have hl'_edges : ∀ p ∈ walkEdges l', p ∈ S := by
        intro p hp
        obtain ⟨t, ht, h1, h2⟩ := (mem_walkEdges_iff l' p).mp hp
        refine hl_edges p ((mem_walkEdges_iff l p).mpr ⟨i + t, by omega, ?_, ?_⟩)
        · simpa [hl'_get t (Nat.lt_of_succ_lt ht)] using h1
        · simpa [hl'_get (t + 1) ht, Nat.add_assoc] using h2
      exact not_lt.mpr (hmin l' hl'_ge2 hl'_closed hl'_edges) hl'_lt
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [Fin.mk.injEq]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra hi hj hlt hij
    · exact hcontra hj hi hgt hij.symm
  have hnodup_we : (walkEdges l).Nodup := by
    have hmap := hnodup_drop
    rw [← walkEdges_map_fst l] at hmap
    exact hmap.of_map Prod.fst
  have hperm : List.Perm ((walkEdges l).map Prod.fst) ((walkEdges l).map Prod.snd) := by
    rw [walkEdges_map_fst, walkEdges_map_snd]
    cases l with
    | nil => simp at hl_ge2
    | cons u rest =>
      have hrest_ne : rest ≠ [] := by intro h0; subst h0; simp at hl_ge2
      have hlast : rest.getLast hrest_ne = u := by
        simp only [List.head?_cons] at hl_closed
        have hgl := List.getLast?_eq_some_getLast (l := u :: rest) (by simp)
        rw [← hl_closed] at hgl
        have hu := Option.some.inj hgl
        simpa [List.getLast_cons hrest_ne] using hu.symm
      have hdecomp : rest = rest.dropLast ++ [u] := by
        simpa [hlast] using (List.dropLast_append_getLast hrest_ne).symm
      have hdrop : (u :: rest).dropLast = u :: rest.dropLast := by
        rw [List.dropLast_cons_of_ne_nil hrest_ne]
      rw [hdrop, List.tail_cons]
      conv_rhs => rw [hdecomp]
      exact (List.perm_append_singleton u rest.dropLast).symm
  let C : Finset (α × α) := (walkEdges l).toFinset
  refine ⟨C, ?_, ?_, ?_⟩
  · have hwe_ne : walkEdges l ≠ [] := by
      intro h0
      have := walkEdges_length l
      rw [h0] at this
      simp at this
      omega
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil (walkEdges l) hwe_ne
    exact ⟨p, List.mem_toFinset.mpr hp⟩
  · intro p hp
    exact hl_edges p (List.mem_toFinset.mp hp)
  · intro z
    have hcount : ∀ proj : α × α → α,
        (C.filter fun p ↦ proj p = z).card = ((walkEdges l).map proj).count z := by
      intro proj
      rw [show C.filter (fun p ↦ proj p = z) =
          ((walkEdges l).filter (fun p ↦ decide (proj p = z))).toFinset by ext p; simp [C]]
      rw [List.toFinset_card_of_nodup (hnodup_we.filter _), List.count_eq_length_filter,
        List.filter_map, List.length_map]
      congr 1
    rw [hcount Prod.fst, hcount Prod.snd, hperm.count_eq]

private def nodalExcess {α : Type*} [DecidableEq α] (S : Finset (α × α)) (w : α × α → ℝ)
    (z : α) : ℝ :=
  (∑ p ∈ S with p.1 = z, w p) - ∑ p ∈ S with p.2 = z, w p

private lemma exists_acyclic_subflow {α : Type*} [DecidableEq α]
    (S : Finset (α × α)) (w : α × α → ℝ) (hw : ∀ p ∈ S, 0 < w p) :
    ∃ (S' : Finset (α × α)) (w' : α × α → ℝ),
      S' ⊆ S ∧ (∀ p ∈ S', 0 < w' p ∧ w' p ≤ w p) ∧
      (∀ z : α, nodalExcess S' w' z = nodalExcess S w z) ∧
      (∀ u : α, ¬ Relation.TransGen (fun a b ↦ (a, b) ∈ S') u u) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S w with
  | ind k ih =>
    by_cases hacyc : ∀ u : α, ¬ Relation.TransGen (fun a b ↦ (a, b) ∈ S) u u
    · exact ⟨S, w, Subset.rfl, fun p hp ↦ ⟨hw p hp, le_rfl⟩, fun _ ↦ rfl, hacyc⟩
    · push Not at hacyc
      obtain ⟨u, hu⟩ := hacyc
      obtain ⟨C, hC_ne, hCS, hC_bal⟩ := exists_balanced_cycle S hu
      let δ : ℝ := C.inf' hC_ne w
      obtain ⟨p₀, hp₀C, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hC_ne w
      have hδ_eq : δ = w p₀ := hp₀_eq
      have hδ_pos : 0 < δ := by
        rw [hδ_eq]
        exact hw p₀ (hCS hp₀C)
      have hδ_le : ∀ p ∈ C, δ ≤ w p := fun p hp ↦ Finset.inf'_le w hp
      let w₁ : α × α → ℝ := fun p ↦ if p ∈ C then w p - δ else w p
      let S₁ : Finset (α × α) := S.filter fun p ↦ 0 < w₁ p
      have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ _
      have hp₀_not : p₀ ∉ S₁ := by simp [S₁, w₁, hp₀C, hδ_eq]
      have hS₁_ssub : S₁ ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hS₁_sub, fun heq ↦ hp₀_not (heq ▸ hCS hp₀C)⟩
      have hS₁_card : S₁.card < k := hcard ▸ Finset.card_lt_card hS₁_ssub
      have hw₁_nonneg : ∀ p ∈ S, 0 ≤ w₁ p := fun p hp ↦ by
        dsimp only [w₁]
        split_ifs with hpC
        · linarith [hδ_le p hpC]
        · exact (hw p hp).le
      have hw₁_pos : ∀ p ∈ S₁, 0 < w₁ p := fun p hp ↦ (Finset.mem_filter.mp hp).2
      have hw₁_le : ∀ p ∈ S₁, w₁ p ≤ w p := fun p _ ↦ by
        dsimp only [w₁]
        split_ifs <;> linarith
      have hexcess : ∀ z : α, nodalExcess S₁ w₁ z = nodalExcess S w z := by
        intro z
        have hside : ∀ proj : α × α → α, ∑ p ∈ S₁ with proj p = z, w₁ p =
            (∑ p ∈ S with proj p = z, w p) - ((C.filter fun p ↦ proj p = z).card : ℝ) * δ := by
          intro proj
          have hsum : ∑ p ∈ S₁ with proj p = z, w₁ p = ∑ p ∈ S with proj p = z, w₁ p := by
            refine Finset.sum_subset (Finset.filter_subset_filter _ hS₁_sub) fun p hpS hpS₁ ↦ ?_
            have hp_mem : p ∈ S := (Finset.mem_filter.mp hpS).1
            have hp_eq : proj p = z := (Finset.mem_filter.mp hpS).2
            have hnot : ¬ (0 < w₁ p) := fun hpos ↦
              hpS₁ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_mem, hpos⟩, hp_eq⟩)
            linarith [hw₁_nonneg p hp_mem]
          have hfilt : (S.filter fun p ↦ proj p = z) ∩ C = C.filter fun p ↦ proj p = z := by
            ext p
            simp only [Finset.mem_inter, Finset.mem_filter]
            exact ⟨fun ⟨⟨_, hpz⟩, hpC⟩ ↦ ⟨hpC, hpz⟩, fun ⟨hpC, hpz⟩ ↦ ⟨⟨hCS hpC, hpz⟩, hpC⟩⟩
          have hrew : ∀ p ∈ S.filter (fun p ↦ proj p = z),
              w₁ p = w p - if p ∈ C then δ else 0 := fun p _ ↦ by
            dsimp only [w₁]; split_ifs <;> ring
          rw [hsum, Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_ite_mem,
            hfilt, Finset.sum_const, nsmul_eq_mul]
        simp only [nodalExcess, hside Prod.fst, hside Prod.snd, hC_bal z]
        ring
      obtain ⟨S', w', hS'_sub, hw', hex', hacyc'⟩ := ih S₁.card hS₁_card S₁ w₁ hw₁_pos rfl
      exact ⟨S', w', hS'_sub.trans hS₁_sub,
        fun p hp ↦ ⟨(hw' p hp).1, (hw' p hp).2.trans (hw₁_le p (hS'_sub hp))⟩,
        fun z ↦ (hex' z).trans (hexcess z), hacyc'⟩

private lemma polyhedralBranchedCost_eq_sum {n : ℕ} (τ : ℝ → ℝ)
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    polyhedralBranchedCost τ edges =
      (edges.map fun e ↦ ENNReal.ofReal (τ e.1) * edist e.2.1 e.2.2).sum := by
  induction edges with
  | nil => simp
  | cons e es ih => simp [ih]

private lemma edgeSourceMeasure_map {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (edgeSourceMeasure edges).map f =
      edgeSourceMeasure (edges.map fun e ↦ (e.1, f e.2.1, f e.2.2)) := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    simp only [edgeSourceMeasure_cons, List.map_cons]
    rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, ih]

private lemma edgeSinkMeasure_map {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (edgeSinkMeasure edges).map f =
      edgeSinkMeasure (edges.map fun e ↦ (e.1, f e.2.1, f e.2.2)) := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    simp only [edgeSinkMeasure_cons, List.map_cons]
    rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, ih]

private lemma integral_edgeSourceMeasure {n : ℕ}
    {edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hedges : ∀ e ∈ edges, 0 ≤ e.1)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ) (hK : HasCompactSupport φ) :
    ∫ x, φ x ∂edgeSourceMeasure edges = (edges.map fun e ↦ e.1 * φ e.2.1).sum := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have he : 0 ≤ e.1 := hedges e List.mem_cons_self
    have hes : ∀ e' ∈ es, 0 ≤ e'.1 := fun e' he' ↦ hedges e' (List.mem_cons_of_mem e he')
    rw [edgeSourceMeasure_cons, List.map_cons, List.sum_cons]
    have : IsFiniteMeasure (ENNReal.ofReal e.1 • Measure.dirac e.2.1) :=
      isFiniteMeasure_ofReal_smul_dirac e.1 e.2.1
    rw [integral_add_measure (hφ.integrable_of_hasCompactSupport hK)
      (hφ.integrable_of_hasCompactSupport hK), ih hes, integral_smul_measure,
      integral_dirac' _ _ hφ.stronglyMeasurable, smul_eq_mul, ENNReal.toReal_ofReal he]

private lemma integral_edgeSinkMeasure {n : ℕ}
    {edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hedges : ∀ e ∈ edges, 0 ≤ e.1)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ) (hK : HasCompactSupport φ) :
    ∫ x, φ x ∂edgeSinkMeasure edges = (edges.map fun e ↦ e.1 * φ e.2.2).sum := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have he : 0 ≤ e.1 := hedges e List.mem_cons_self
    have hes : ∀ e' ∈ es, 0 ≤ e'.1 := fun e' he' ↦ hedges e' (List.mem_cons_of_mem e he')
    rw [edgeSinkMeasure_cons, List.map_cons, List.sum_cons]
    have : IsFiniteMeasure (ENNReal.ofReal e.1 • Measure.dirac e.2.2) :=
      isFiniteMeasure_ofReal_smul_dirac e.1 e.2.2
    rw [integral_add_measure (hφ.integrable_of_hasCompactSupport hK)
      (hφ.integrable_of_hasCompactSupport hK), ih hes, integral_smul_measure,
      integral_dirac' _ _ hφ.stronglyMeasurable, smul_eq_mul, ENNReal.toReal_ofReal he]

private lemma concaveOn_Ici_list_sum_le {τ : ℝ → ℝ} (hτ0 : τ 0 = 0)
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ) (L : List ℝ) (hL : ∀ x ∈ L, 0 ≤ x) :
    τ L.sum ≤ (L.map τ).sum := by
  induction L with
  | nil => simp [hτ0]
  | cons a as ih =>
    have ha : 0 ≤ a := hL a List.mem_cons_self
    have has : ∀ x ∈ as, 0 ≤ x := fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    have hsum_nonneg : 0 ≤ as.sum := List.sum_nonneg has
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (concaveOn_Ici_subadditive hτ0 hτ_conc ha hsum_nonneg).trans
      (add_le_add le_rfl (ih has))

private lemma ofReal_list_sum_eq {L : List ℝ} (hL : ∀ x ∈ L, 0 ≤ x) :
    ENNReal.ofReal L.sum = (L.map ENNReal.ofReal).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ha : 0 ≤ a := hL a List.mem_cons_self
    have has : ∀ x ∈ as, 0 ≤ x := fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    rw [List.sum_cons, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add ha (List.sum_nonneg has), ih has]

private lemma edgeSourceMeasure_apply {n : ℕ}
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (s : Set (EuclideanSpace ℝ (Fin n))) (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    edgeSourceMeasure edges s =
      (edges.map fun e ↦ if e.2.1 ∈ s then ENNReal.ofReal e.1 else 0).sum := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    rw [edgeSourceMeasure_cons, List.map_cons, List.sum_cons, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, ih]
    by_cases hmem : e.2.1 ∈ s <;> simp [hmem]

private lemma edgeSinkMeasure_apply {n : ℕ}
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (s : Set (EuclideanSpace ℝ (Fin n))) (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    edgeSinkMeasure edges s =
      (edges.map fun e ↦ if e.2.2 ∈ s then ENNReal.ofReal e.1 else 0).sum := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    rw [edgeSinkMeasure_cons, List.map_cons, List.sum_cons, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, ih]
    by_cases hmem : e.2.2 ∈ s <;> simp [hmem]

private lemma sum_sub_eq_sum_nodalExcess {α : Type*} [DecidableEq α]
    (S : Finset (α × α)) (w : α × α → ℝ) (φ : α → ℝ) (V : Finset α)
    (hV : ∀ p ∈ S, p.1 ∈ V ∧ p.2 ∈ V) :
    (∑ p ∈ S, w p * φ p.1) - (∑ p ∈ S, w p * φ p.2) =
      ∑ z ∈ V, nodalExcess S w z * φ z := by
  have h1 : ∑ p ∈ S, w p * φ p.1 = ∑ z ∈ V, (∑ p ∈ S with p.1 = z, w p) * φ z := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun p hp ↦ (hV p hp).1)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  have h2 : ∑ p ∈ S, w p * φ p.2 = ∑ z ∈ V, (∑ p ∈ S with p.2 = z, w p) * φ z := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun p hp ↦ (hV p hp).2)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [nodalExcess, sub_mul]

/-- **Projection, cycle elimination, and acyclic variation bound for polyhedral fluxes.**
Given a concave nondecreasing cost function $\tau : \mathbb{R} \to \mathbb{R}$ with $\tau(0) = 0$,
a nonempty compact convex set $K \subseteq \mathbb{R}^n$, probability measures $\nu_+, \nu_-$, and
a nonnegative-weight polyhedral flux $F_E$ with $\mathrm{div}(F_E) = \nu_+ - \nu_-$, there exists
a reduced edge list $E'$ supported in $K$ with edge multiplicities in $[0, 1]$, pushed-forward
divergence $\pi_{K\#}\nu_+ - \pi_{K\#}\nu_-$, non-increasing branched cost, and total variation
bounded by $\mathcal{J}^\tau(E) / \tau(1)$ whenever $\tau(1) > 0$. -/
theorem exists_acyclic_projected_polyhedral_reduction {n : ℕ} {τ : ℝ → ℝ}
    (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Ici 0))
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    {νp νm : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure νp] [IsProbabilityMeasure νm]
    {edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hedges : ∀ e ∈ edges, 0 ≤ e.1)
    (hdiv : HasDistDiv (polyhedralFlux edges) νp νm) :
    ∃ edges' : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      (∀ e ∈ edges', 0 ≤ e.1 ∧ e.1 ≤ 1 ∧ e.2.1 ∈ K ∧ e.2.2 ∈ K) ∧
      HasDistDiv (polyhedralFlux edges')
        (νp.map (Optimization.metricProj K)) (νm.map (Optimization.metricProj K)) ∧
      (polyhedralFlux edges').variation Kᶜ = 0 ∧
      polyhedralBranchedCost τ edges' ≤ polyhedralBranchedCost τ edges ∧
      (0 < τ 1 →
        (polyhedralFlux edges').variation Set.univ ≤
          polyhedralBranchedCost τ edges / ENNReal.ofReal (τ 1)) := by
  classical
  -- Step 1: Project all vertices onto K
  let π := Optimization.metricProj K
  have hπ_lip : LipschitzWith 1 π := Optimization.lipschitzWith_one_metricProj K
  have hπ_meas : Measurable π := (Optimization.continuous_metricProj K).measurable
  let νp' : Measure (EuclideanSpace ℝ (Fin n)) := νp.map π
  let νm' : Measure (EuclideanSpace ℝ (Fin n)) := νm.map π
  have : IsProbabilityMeasure νp' := isProbabilityMeasure_map_of_measurable hπ_meas
  have : IsProbabilityMeasure νm' := isProbabilityMeasure_map_of_measurable hπ_meas
  let projEdges := edges.map fun e ↦ (e.1, π e.2.1, π e.2.2)
  have hproj_nonneg : ∀ e ∈ projEdges, 0 ≤ e.1 := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    exact hedges e₀ he₀
  have hproj_memK : ∀ e ∈ projEdges, e.2.1 ∈ K ∧ e.2.2 ∈ K := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, _, rfl⟩
    exact ⟨Optimization.metricProj_mem hK_ne hK_comp.isClosed hK_conv e₀.2.1,
      Optimization.metricProj_mem hK_ne hK_comp.isClosed hK_conv e₀.2.2⟩
  have hcost_proj : polyhedralBranchedCost τ projEdges ≤ polyhedralBranchedCost τ edges := by
    have haux : ∀ L : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        polyhedralBranchedCost τ (L.map fun e ↦ (e.1, π e.2.1, π e.2.2)) ≤
          polyhedralBranchedCost τ L := by
      intro L
      induction L with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, polyhedralBranchedCost_cons]
        have hdist : edist (π e.2.1) (π e.2.2) ≤ edist e.2.1 e.2.2 := by
          simpa using hπ_lip.edist_le_mul e.2.1 e.2.2
        exact add_le_add (mul_le_mul_right hdist _) ih
    exact haux edges
  -- Measure identity for projected edge list
  have hmeas_orig : νp + edgeSinkMeasure edges = νm + edgeSourceMeasure edges := by
    refine measure_add_eq_of_integral_sub_eq_contDiff fun φ hφ hKφ ↦ ?_
    have h1 := hdiv.integral_gradient_eq hφ hKφ
    have h2 := (hasDistDiv_polyhedralFlux_edgeMeasures hedges).integral_gradient_eq hφ hKφ
    linarith
  have hmeas_proj : νp' + edgeSinkMeasure projEdges = νm' + edgeSourceMeasure projEdges := by
    have hmap := congrArg (Measure.map π) hmeas_orig
    rwa [Measure.map_add _ _ hπ_meas, Measure.map_add _ _ hπ_meas,
      edgeSinkMeasure_map hπ_meas, edgeSourceMeasure_map hπ_meas] at hmap
  -- Step 2: Coalesce parallel edges and delete self-loops
  let pairs : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (projEdges.map Prod.snd).toFinset
  let w₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ if p.1 = p.2 then 0 else ((projEdges.filter fun e ↦ decide (e.2 = p)).map Prod.fst).sum
  let S₀ := pairs.filter fun p ↦ p.1 ≠ p.2 ∧ 0 < w₀ p
  have hw₀_nonneg : ∀ p, 0 ≤ w₀ p := by
    intro p
    dsimp only [w₀]
    split_ifs
    · exact le_rfl
    · refine List.sum_nonneg fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      exact hproj_nonneg e (List.mem_filter.mp he).1
  have hw₀_pos : ∀ p ∈ S₀, 0 < w₀ p := fun p hp ↦ (Finset.mem_filter.mp hp).2.2
  have hS₀_memK : ∀ p ∈ S₀, p.1 ∈ K ∧ p.2 ∈ K := by
    intro p hp
    have hp_pairs : p ∈ pairs := (Finset.mem_filter.mp hp).1
    rcases List.mem_map.mp (List.mem_toFinset.mp hp_pairs) with ⟨e, he, rfl⟩
    exact hproj_memK e he
  -- Step 3: Cycle elimination
  obtain ⟨S', w', hS'_sub, hw', hex', hacyc'⟩ := exists_acyclic_subflow S₀ w₀ hw₀_pos
  let edges' : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    S'.toList.map fun p ↦ (w' p, p.1, p.2)
  have hedges'_pos : ∀ e ∈ edges', 0 < e.1 := by
    intro e he
    rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
    exact (hw' p (Finset.mem_toList.mp hp)).1
  have hedges'_nonneg : ∀ e ∈ edges', 0 ≤ e.1 := fun e he ↦ (hedges'_pos e he).le
  have hedges'_memK : ∀ e ∈ edges', e.2.1 ∈ K ∧ e.2.2 ∈ K := by
    intro e he
    rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
    exact hS₀_memK p (hS'_sub (Finset.mem_toList.mp hp))
  -- Step 4a: Distributional divergence of edges' equals νp' - νm'
  let V₀ : Finset (EuclideanSpace ℝ (Fin n)) := S₀.image Prod.fst ∪ S₀.image Prod.snd
  have hV₀_S₀ : ∀ p ∈ S₀, p.1 ∈ V₀ ∧ p.2 ∈ V₀ := fun p hp ↦
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  have hV₀_S' : ∀ p ∈ S', p.1 ∈ V₀ ∧ p.2 ∈ V₀ := fun p hp ↦ hV₀_S₀ p (hS'_sub hp)
  have hdiv_edges' : HasDistDiv (polyhedralFlux edges') νp' νm' := by
    have hdiv_raw := hasDistDiv_polyhedralFlux_edgeMeasures hedges'_nonneg
    rw [hasDistDiv_def]
    refine ⟨hdiv_raw.hasBoundedVariation, inferInstance, inferInstance, fun φ hφ hKφ ↦ ?_⟩
    rw [hdiv_raw.integral_gradient_eq hφ hKφ,
      integral_edgeSourceMeasure hedges'_nonneg hφ.continuous hKφ,
      integral_edgeSinkMeasure hedges'_nonneg hφ.continuous hKφ]
    have hE'_sum :
        (edges'.map fun e ↦ e.1 * φ e.2.1).sum - (edges'.map fun e ↦ e.1 * φ e.2.2).sum =
          ∑ z ∈ V₀, nodalExcess S' w' z * φ z := by
      have h1 : (edges'.map fun e ↦ e.1 * φ e.2.1).sum = ∑ p ∈ S', w' p * φ p.1 := by
        dsimp only [edges']
        rw [List.map_map, finset_toList_map_sum]
        rfl
      have h2 : (edges'.map fun e ↦ e.1 * φ e.2.2).sum = ∑ p ∈ S', w' p * φ p.2 := by
        dsimp only [edges']
        rw [List.map_map, finset_toList_map_sum]
        rfl
      rw [h1, h2, sum_sub_eq_sum_nodalExcess S' w' φ V₀ hV₀_S']
    rw [hE'_sum]
    have hex_eq : ∑ z ∈ V₀, nodalExcess S' w' z * φ z = ∑ z ∈ V₀, nodalExcess S₀ w₀ z * φ z :=
      Finset.sum_congr rfl fun z _ ↦ by rw [hex' z]
    rw [hex_eq, ← sum_sub_eq_sum_nodalExcess S₀ w₀ φ V₀ hV₀_S₀, ← Finset.sum_sub_distrib]
    have hS₀_eq_proj :
        ∑ p ∈ S₀, (w₀ p * φ p.1 - w₀ p * φ p.2) =
          ∫ x, φ x ∂edgeSourceMeasure projEdges - ∫ x, φ x ∂edgeSinkMeasure projEdges := by
      rw [integral_edgeSourceMeasure hproj_nonneg hφ.continuous hKφ,
        integral_edgeSinkMeasure hproj_nonneg hφ.continuous hKφ]
      have hsub_list :
          (projEdges.map fun e ↦ e.1 * φ e.2.1).sum - (projEdges.map fun e ↦ e.1 * φ e.2.2).sum =
            (projEdges.map fun e ↦ e.1 * (φ e.2.1 - φ e.2.2)).sum := by
        have haux : ∀ L : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
            (L.map fun e ↦ e.1 * φ e.2.1).sum - (L.map fun e ↦ e.1 * φ e.2.2).sum =
              (L.map fun e ↦ e.1 * (φ e.2.1 - φ e.2.2)).sum := by
          intro L
          induction L with
          | nil => simp
          | cons e es ih => simp only [List.map_cons, List.sum_cons]; linarith
        exact haux projEdges
      have hfac_list : ∀ (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          ((projEdges.filter fun e ↦ decide (e.2 = p)).map
            fun e ↦ e.1 * (φ e.2.1 - φ e.2.2)).sum =
          ((projEdges.filter fun e ↦ decide (e.2 = p)).map Prod.fst).sum * (φ p.1 - φ p.2) := by
        intro p
        have hmem : ∀ e ∈ projEdges.filter (fun e ↦ decide (e.2 = p)),
            e.1 * (φ e.2.1 - φ e.2.2) = e.1 * (φ p.1 - φ p.2) := fun e he ↦ by
          rw [of_decide_eq_true (List.mem_filter.mp he).2]
        rw [List.map_congr_left hmem]
        have hmul : ∀ L : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
            (L.map fun e ↦ e.1 * (φ p.1 - φ p.2)).sum =
              (L.map Prod.fst).sum * (φ p.1 - φ p.2) := fun L ↦ by
          induction L with
          | nil => simp
          | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        exact hmul _
      rw [hsub_list,
        list_map_sum_eq_finset_sum_filter projEdges Prod.snd
          (fun e ↦ e.1 * (φ e.2.1 - φ e.2.2)) pairs
          (fun e he ↦ List.mem_toFinset.mpr (List.mem_map_of_mem he))]
      symm
      have hS₀_sub : S₀ ⊆ pairs := Finset.filter_subset _ pairs
      rw [← Finset.sum_subset hS₀_sub]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
        rw [hfac_list p]
        simp only [w₀, hne, ↓reduceIte]
        ring
      · intro p hp_pairs hp_not
        rw [hfac_list p]
        by_cases hpeq : p.1 = p.2
        · simp [hpeq]
        · have hw0 : w₀ p = 0 := by
            have hnotpos : ¬ (0 < w₀ p) := fun hpos ↦
              hp_not (Finset.mem_filter.mpr ⟨hp_pairs, hpeq, hpos⟩)
            linarith [hw₀_nonneg p]
          have hsum0 : ((projEdges.filter fun e ↦ decide (e.2 = p)).map Prod.fst).sum = 0 := by
            simpa [w₀, hpeq] using hw0
          rw [hsum0, zero_mul]
    rw [hS₀_eq_proj]
    have hint_eq := congrArg (fun μ ↦ ∫ x, φ x ∂μ) hmeas_proj
    rw [integral_add_measure (hφ.continuous.integrable_of_hasCompactSupport hKφ)
      (hφ.continuous.integrable_of_hasCompactSupport hKφ),
      integral_add_measure (hφ.continuous.integrable_of_hasCompactSupport hKφ)
      (hφ.continuous.integrable_of_hasCompactSupport hKφ)] at hint_eq
    linarith
  -- Step 4b: Measure identity for edges' and acyclic multiplicity bound w' ≤ 1
  have hmeas_edges' : νp' + edgeSinkMeasure edges' = νm' + edgeSourceMeasure edges' := by
    refine measure_add_eq_of_integral_sub_eq_contDiff fun φ hφ hKφ ↦ ?_
    have h1 := hdiv_edges'.integral_gradient_eq hφ hKφ
    have h2 := (hasDistDiv_polyhedralFlux_edgeMeasures hedges'_nonneg).integral_gradient_eq hφ hKφ
    linarith
  have hedges'_le_one : ∀ e ∈ edges', e.1 ≤ 1 := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v⟩, huv_list, rfl⟩
    have huv : (u, v) ∈ S' := Finset.mem_toList.mp huv_list
    let V' : Finset (EuclideanSpace ℝ (Fin n)) := S'.image Prod.fst ∪ S'.image Prod.snd
    let U : Finset (EuclideanSpace ℝ (Fin n)) :=
      V'.filter fun a ↦ Relation.ReflTransGen (fun x y ↦ (x, y) ∈ S') a u
    have huU : u ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ huv), Relation.ReflTransGen.refl⟩
    have hvU : v ∉ U := by
      intro hvU
      have hvu : Relation.ReflTransGen (fun x y ↦ (x, y) ∈ S') v u := (Finset.mem_filter.mp hvU).2
      exact hacyc' u (Relation.TransGen.head' huv hvu)
    have hclosed : ∀ p ∈ S', p.2 ∈ U → p.1 ∈ U := by
      intro p hp hp2
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), ?_⟩
      exact Relation.ReflTransGen.head hp (Finset.mem_filter.mp hp2).2
    have hU_meas : MeasurableSet (U : Set (EuclideanSpace ℝ (Fin n))) :=
      U.finite_toSet.measurableSet
    have hsrc_U : edgeSourceMeasure edges' (U : Set (EuclideanSpace ℝ (Fin n))) =
        ∑ p ∈ S' with p.1 ∈ U, ENNReal.ofReal (w' p) := by
      rw [edgeSourceMeasure_apply edges' (U : Set _) hU_meas]
      dsimp only [edges']
      rw [List.map_map, finset_toList_map_sum]
      simp [Finset.sum_filter]
    have hsnk_U : edgeSinkMeasure edges' (U : Set (EuclideanSpace ℝ (Fin n))) =
        ∑ p ∈ S' with p.2 ∈ U, ENNReal.ofReal (w' p) := by
      rw [edgeSinkMeasure_apply edges' (U : Set _) hU_meas]
      dsimp only [edges']
      rw [List.map_map, finset_toList_map_sum]
      simp [Finset.sum_filter]
    have hsub_filt : S'.filter (fun p ↦ p.2 ∈ U) ⊆ S'.filter (fun p ↦ p.1 ∈ U) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.1, hclosed p hp'.1 hp'.2⟩
    have huv_in_src : (u, v) ∈ S'.filter (fun p ↦ p.1 ∈ U) := Finset.mem_filter.mpr ⟨huv, huU⟩
    have huv_not_snk : (u, v) ∉ S'.filter (fun p ↦ p.2 ∈ U) := fun h ↦
      hvU (Finset.mem_filter.mp h).2
    have hle_src : ENNReal.ofReal (w' (u, v)) + edgeSinkMeasure edges' (U : Set _) ≤
        edgeSourceMeasure edges' (U : Set _) := by
      rw [hsrc_U, hsnk_U]
      have hsub_ins : insert (u, v) (S'.filter fun p ↦ p.2 ∈ U) ⊆ S'.filter (fun p ↦ p.1 ∈ U) :=
        Finset.insert_subset_iff.mpr ⟨huv_in_src, hsub_filt⟩
      calc ENNReal.ofReal (w' (u, v)) + ∑ p ∈ S' with p.2 ∈ U, ENNReal.ofReal (w' p)
          = ∑ p ∈ insert (u, v) (S'.filter fun p ↦ p.2 ∈ U), ENNReal.ofReal (w' p) := by
              rw [Finset.sum_insert huv_not_snk]
        _ ≤ ∑ p ∈ S' with p.1 ∈ U, ENNReal.ofReal (w' p) :=
              Finset.sum_le_sum_of_subset hsub_ins
    have hmeas_U := congrArg (fun μ ↦ μ (U : Set (EuclideanSpace ℝ (Fin n)))) hmeas_edges'
    simp only [add_apply] at hmeas_U
    have hchain : ENNReal.ofReal (w' (u, v)) + edgeSinkMeasure edges' (U : Set _) ≤
        νp' (U : Set _) + edgeSinkMeasure edges' (U : Set _) := by
      calc ENNReal.ofReal (w' (u, v)) + edgeSinkMeasure edges' (U : Set _)
          ≤ edgeSourceMeasure edges' (U : Set _) := hle_src
        _ ≤ νm' (U : Set _) + edgeSourceMeasure edges' (U : Set _) := le_add_self
        _ = νp' (U : Set _) + edgeSinkMeasure edges' (U : Set _) := hmeas_U.symm
    have hsnk_ne_top : edgeSinkMeasure edges' (U : Set _) ≠ ⊤ := measure_ne_top _ _
    have hle_νp : ENNReal.ofReal (w' (u, v)) ≤ νp' (U : Set _) :=
      (ENNReal.add_le_add_iff_right hsnk_ne_top).mp hchain
    have hle_one_enn : ENNReal.ofReal (w' (u, v)) ≤ ENNReal.ofReal 1 := by
      calc ENNReal.ofReal (w' (u, v)) ≤ νp' (U : Set _) := hle_νp
        _ ≤ νp' Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_one_enn
  -- Step 4c: Branched cost bound
  have hcost_edges' : polyhedralBranchedCost τ edges' ≤ polyhedralBranchedCost τ edges := by
    have hcost_S'_S₀ : polyhedralBranchedCost τ edges' ≤
        ∑ p ∈ S₀, ENNReal.ofReal (τ (w₀ p)) * edist p.1 p.2 := by
      rw [polyhedralBranchedCost_eq_sum]
      dsimp only [edges']
      rw [List.map_map, finset_toList_map_sum]
      calc ∑ p ∈ S', ENNReal.ofReal (τ (w' p)) * edist p.1 p.2
          ≤ ∑ p ∈ S', ENNReal.ofReal (τ (w₀ p)) * edist p.1 p.2 := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hle : τ (w' p) ≤ τ (w₀ p) :=
                hτ_mono (hw' p hp).1.le (hw₀_nonneg p) (hw' p hp).2
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
        _ ≤ ∑ p ∈ S₀, ENNReal.ofReal (τ (w₀ p)) * edist p.1 p.2 :=
              Finset.sum_le_sum_of_subset hS'_sub
    have hcost_S₀_proj :
        ∑ p ∈ S₀, ENNReal.ofReal (τ (w₀ p)) * edist p.1 p.2 ≤
          polyhedralBranchedCost τ projEdges := by
      rw [polyhedralBranchedCost_eq_sum]
      rw [list_map_sum_eq_finset_sum_filter projEdges Prod.snd
        (fun e ↦ ENNReal.ofReal (τ e.1) * edist e.2.1 e.2.2) pairs
        (fun e he ↦ List.mem_toFinset.mpr (List.mem_map_of_mem he))]
      refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ pairs)).trans ?_
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hpeq : p.1 = p.2
      · simp [w₀, hpeq, hτ0]
      · simp only [w₀, hpeq, ↓reduceIte]
        let L := projEdges.filter fun e ↦ decide (e.2 = p)
        have hL_nonneg : ∀ x ∈ L.map Prod.fst, 0 ≤ x := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
          exact hproj_nonneg e (List.mem_filter.mp he).1
        have hτ_le := concaveOn_Ici_list_sum_le hτ0 hτ_conc (L.map Prod.fst) hL_nonneg
        have hτ_map_nonneg : ∀ x ∈ (L.map Prod.fst).map τ, 0 ≤ x := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact concaveOn_Ici_nonneg hτ0 hτ_mono (hL_nonneg y hy)
        have hofReal_le : ENNReal.ofReal (τ (L.map Prod.fst).sum) ≤
            (L.map fun e ↦ ENNReal.ofReal (τ e.1)).sum := by
          calc ENNReal.ofReal (τ (L.map Prod.fst).sum)
              ≤ ENNReal.ofReal ((L.map Prod.fst).map τ).sum := ENNReal.ofReal_le_ofReal hτ_le
            _ = (((L.map Prod.fst).map τ).map ENNReal.ofReal).sum :=
                  ofReal_list_sum_eq hτ_map_nonneg
            _ = (L.map fun e ↦ ENNReal.ofReal (τ e.1)).sum := by
                  simp [List.map_map, Function.comp_def]
        have hmul_sum :
            (L.map fun e ↦ ENNReal.ofReal (τ e.1)).sum * edist p.1 p.2 =
              (L.map fun e ↦ ENNReal.ofReal (τ e.1) * edist e.2.1 e.2.2).sum := by
          have hmem : ∀ e ∈ L,
              ENNReal.ofReal (τ e.1) * edist e.2.1 e.2.2 =
                ENNReal.ofReal (τ e.1) * edist p.1 p.2 := by
            intro e he
            have hpe : e.2 = p := of_decide_eq_true (List.mem_filter.mp he).2
            rw [hpe]
          rw [List.map_congr_left hmem]
          clear hmem
          induction L with
          | nil => simp
          | cons e es ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
        rw [← hmul_sum]
        exact mul_le_mul_left hofReal_le _
    exact hcost_S'_S₀.trans (hcost_S₀_proj.trans hcost_proj)
  -- Step 4d: Variation bound when τ(1) > 0
  have hvar_bound : 0 < τ 1 →
      (polyhedralFlux edges').variation Set.univ ≤
        polyhedralBranchedCost τ edges / ENNReal.ofReal (τ 1) := by
    intro hτ1_pos
    have hτ1_ne0 : ENNReal.ofReal (τ 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hτ1_pos).ne'
    have hτ1_ne_top : ENNReal.ofReal (τ 1) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl hτ1_ne0) (Or.inl hτ1_ne_top)]
    calc (polyhedralFlux edges').variation Set.univ * ENNReal.ofReal (τ 1)
        ≤ (edges'.map fun e ↦ ENNReal.ofReal e.1 * edist e.2.1 e.2.2).sum *
            ENNReal.ofReal (τ 1) :=
          mul_le_mul_left (variation_polyhedralFlux_univ_le hedges'_nonneg) _
      _ = (edges'.map fun e ↦ ENNReal.ofReal (e.1 * τ 1) * edist e.2.1 e.2.2).sum := by
          have haux : ∀ L : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
              (∀ e ∈ L, 0 ≤ e.1) →
              (L.map fun e ↦ ENNReal.ofReal e.1 * edist e.2.1 e.2.2).sum * ENNReal.ofReal (τ 1) =
                (L.map fun e ↦ ENNReal.ofReal (e.1 * τ 1) * edist e.2.1 e.2.2).sum := by
            intro L hL
            induction L with
            | nil => simp
            | cons e es ih =>
              have he := hL e List.mem_cons_self
              simp only [List.map_cons, List.sum_cons, add_mul,
                ih (fun e' he' ↦ hL e' (List.mem_cons_of_mem e he'))]
              congr 1
              rw [ENNReal.ofReal_mul he]
              ring
          exact haux edges' hedges'_nonneg
      _ ≤ polyhedralBranchedCost τ edges' := by
          rw [polyhedralBranchedCost_eq_sum]
          have haux : ∀ L : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
              (∀ e ∈ L, 0 ≤ e.1 ∧ e.1 ≤ 1) →
              (L.map fun e ↦ ENNReal.ofReal (e.1 * τ 1) * edist e.2.1 e.2.2).sum ≤
                (L.map fun e ↦ ENNReal.ofReal (τ e.1) * edist e.2.1 e.2.2).sum := by
            intro L hL
            induction L with
            | nil => simp
            | cons e es ih =>
              have he := hL e List.mem_cons_self
              simp only [List.map_cons, List.sum_cons]
              refine add_le_add ?_ (ih fun e' he' ↦ hL e' (List.mem_cons_of_mem e he'))
              exact mul_le_mul_left
                (ENNReal.ofReal_le_ofReal (concaveOn_Ici_mul_one_le hτ0 hτ_conc he.1 he.2)) _
          exact haux edges' fun e he ↦ ⟨hedges'_nonneg e he, hedges'_le_one e he⟩
      _ ≤ polyhedralBranchedCost τ edges := hcost_edges'
  refine ⟨edges', fun e he ↦
    ⟨hedges'_nonneg e he, hedges'_le_one e he, (hedges'_memK e he).1, (hedges'_memK e he).2⟩,
    hdiv_edges', variation_polyhedralFlux_compl_eq_zero hK_conv hedges'_memK,
    hcost_edges', hvar_bound⟩

end PolyhedralReduction

end PaperLib.Geometry.MeasureTheory
