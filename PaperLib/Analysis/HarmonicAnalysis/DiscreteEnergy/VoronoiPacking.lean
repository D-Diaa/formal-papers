module

public import PaperLib.Optimization.VariationalAnalysis.DistributionallyRobustStability
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Topology.MetricSpace.SeparatedSet
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Poisson–Chernoff Tail Bound, Compact Maximal Nets, Voronoi Partitions, and Volumetric Packing

This module provides reusable probabilistic and metric-geometric sparsification tools in
Euclidean space $\mathbb{R}^d$ built on top of
`PaperLib.Probability.Concentration.MultiplicativeChernoff`,
`PaperLib.Topology.MetricSpace.SeparatedSet`, and
`PaperLib.Optimization.VariationalAnalysis.DistributionallyRobustStability`:

1. **Poisson–Chernoff upper-tail bound**
   (`PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_mul_div_rpow`):
   for mutually independent $[0, 1]$-valued random variables with $\sum_{i \in s} \mathbb{E}[X_i]
   \le m_{\mathrm{ub}} \le t$ and $0 < m_{\mathrm{ub}}$,
   $\mathbb{P}\!\left(\sum_{i \in s} X_i \ge t\right) \le (e m_{\mathrm{ub}} / t)^t$.
2. **Compact maximal nets** (`PaperLib.Metric.exists_finset_maximal_isSeparatedBy_of_isCompact`):
   every compact $K \subseteq \mathbb{R}^d$ contains a finite maximal $\delta$-separated net
   whose open $\delta$-balls cover $K$.
3. **Measurable Voronoi partitions**
   (`PaperLib.Metric.exists_voronoi_partition_of_isCompact_nonempty`):
   every nonempty compact $K \subseteq \mathbb{R}^d$ admits a measurable finite Voronoi partition
   whose centers are $\delta$-separated in $K$ and whose cells satisfy
   `cells j ⊆ Metric.ball (centers j) δ`.
4. **Exact volumetric packing bound**
   (`PaperLib.Metric.card_le_of_isSeparated_subset_closedBall`):
   any finite $\delta$-separated subset of $\overline{B}(c, R) \subseteq \mathbb{R}^d$ has
   cardinality at most $((2 R + \delta) / \delta)^d$.

## Main results

- `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_mul_div_rpow`.
- `PaperLib.Metric.exists_finset_maximal_isSeparatedBy_of_isCompact`,
  `PaperLib.Metric.exists_voronoi_partition_of_isCompact_nonempty`,
  `PaperLib.Metric.card_le_of_isSeparated_subset_closedBall`.

## References

- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces: Fractals and Rectifiability*,
  Cambridge University Press, 1995 (DOI: 10.1017/cbo9780511623813).
- N. Alon and J. Spencer, *The Probabilistic Method*, Wiley, 2008
  (DOI: 10.1002/9780470277331).
- W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, J. Amer. Statist.
  Assoc. 58 (1963), 13–30 (DOI: 10.1080/01621459.1963.10500830).
- J. Bourgain, *On the Erdős–Volkmann and Katz–Tao ring conjectures*, Geom. Funct. Anal. 13
  (2003), 334–365 (DOI: 10.1007/s000390300008).
- J. Bourgain, *The discretized sum-product and projection theorems*, J. Anal. Math. 112 (2010),
  193–236 (DOI: 10.1007/s11854-010-0028-x).
-/

public section

open Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Poisson–Chernoff upper-tail bound -/

namespace PaperLib

section PoissonChernoff

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **Poisson–Chernoff upper-tail bound**: for mutually independent `[0, 1]`-valued a.e.
measurable random variables `(X i)_{i ∈ s}` on `(Ω, μ)` with total expectation bounded by
`∑ i ∈ s, μ[X i] ≤ m_ub`, `0 < m_ub`, and `m_ub ≤ t`,
`μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ (Real.exp 1 * m_ub / t) ^ t`. -/
theorem ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_mul_div_rpow (h_indep : iIndepFun X μ)
    {s : Finset ι} {m_ub t : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hm_pos : 0 < m_ub) (hm_ub : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ m_ub) (hmt : m_ub ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ (Real.exp 1 * m_ub / t) ^ t := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have ht_pos : 0 < t := hm_pos.trans_le hmt
  set θ : ℝ := Real.log (t / m_ub)
  have hdiv_ge_one : 1 ≤ t / m_ub := (one_le_div hm_pos).mpr hmt
  have hθ_nonneg : 0 ≤ θ := Real.log_nonneg hdiv_ge_one
  have hexp_θ : Real.exp θ = t / m_ub := Real.exp_log (div_pos ht_pos hm_pos)
  have hθ_sub : 0 ≤ Real.exp θ - 1 := by
    rw [hexp_θ]
    linarith
  calc
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-θ * t) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ θ :=
        measure_ge_le_exp_mul_mgf t hθ_nonneg
          (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 θ)
    _ ≤ Real.exp (-θ * t) * Real.exp ((∑ i ∈ s, ∫ ω, X i ω ∂μ) * (Real.exp θ - 1)) := by
        gcongr
        exact h_indep.mgf_sum_le_exp_mul_exp_sub_one hX h01 θ
    _ ≤ Real.exp (-θ * t) * Real.exp (m_ub * (Real.exp θ - 1)) := by
        gcongr
    _ = Real.exp (-θ * t + m_ub * (Real.exp θ - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-θ * t + t) := by
        refine Real.exp_le_exp.mpr ?_
        have hcalc : m_ub * (Real.exp θ - 1) = t - m_ub := by
          rw [hexp_θ, mul_sub, mul_div_cancel₀ _ hm_pos.ne', mul_one]
        linarith
    _ = (Real.exp 1 * m_ub / t) ^ t := by
        have hbase_pos : 0 < Real.exp 1 * m_ub / t := by positivity
        rw [Real.rpow_def_of_pos hbase_pos]
        congr 1
        have hlog : Real.log (Real.exp 1 * m_ub / t) = 1 - θ := by
          rw [Real.log_div (by positivity) ht_pos.ne',
            Real.log_mul (Real.exp_pos 1).ne' hm_pos.ne', Real.log_exp]
          have hθ_eq : θ = Real.log t - Real.log m_ub :=
            Real.log_div ht_pos.ne' hm_pos.ne'
          linarith
        rw [hlog]
        ring

end PoissonChernoff

/-! ### Finite maximal nets, measurable Voronoi partitions, and volumetric packing -/

namespace Metric

section CompactVoronoiPacking

variable {d : ℕ}

/-- Every compact subset $K \subset \mathbb{R}^d$ admits a finite maximal $\delta$-separated net
$X \subseteq K$ for any $\delta > 0$: points of $X$ are pairwise at distance at least $\delta$,
and every point of $K$ lies within distance $< \delta$ of some point in $X$. -/
theorem exists_finset_maximal_isSeparatedBy_of_isCompact
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧
      Set.Pairwise (X : Set (EuclideanSpace ℝ (Fin d))) (fun x y ↦ δ ≤ dist x y) ∧
      ∀ y ∈ K, ∃ x ∈ X, dist y x < δ := by
  classical
  obtain ⟨B, hBK, hBsep, hBcov, -⟩ := exists_maximal_isSeparatedBy (C := K) hδ
  have hBfin : B.Finite := by
    have hcov_ball : K ⊆ ⋃ x ∈ K, Metric.ball x (δ / 2) := fun x hx ↦
      Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos hδ)⟩
    obtain ⟨F, -, hFfin, hFcov⟩ := hK.elim_finite_subcover_image
      (fun x _ ↦ Metric.isOpen_ball (x := x) (ε := δ / 2)) hcov_ball
    have hBF : B ⊆ ⋃ x ∈ F, Metric.ball x (δ / 2) := hBK.trans hFcov
    have hinj_ball : ∀ x : EuclideanSpace ℝ (Fin d), (B ∩ Metric.ball x (δ / 2)).Subsingleton := by
      intro x a ha b hb
      by_contra hne
      have hdist : δ ≤ dist a b := hBsep ha.1 hb.1 hne
      have htri : dist a b ≤ dist a x + dist x b := dist_triangle a x b
      rw [dist_comm x b] at htri
      have ha' : dist a x < δ / 2 := Metric.mem_ball.mp ha.2
      have hb' : dist b x < δ / 2 := Metric.mem_ball.mp hb.2
      linarith
    have hBeq : B = ⋃ x ∈ F, (B ∩ Metric.ball x (δ / 2)) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hy ↦ let ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hBF hy); ⟨x, hxF, hy, hyx⟩,
        fun ⟨_, _, hy, _⟩ ↦ hy⟩
    rw [hBeq]
    exact hFfin.biUnion fun x _ ↦ (hinj_ball x).finite
  refine ⟨hBfin.toFinset, ?_, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hBK
  · rw [Set.Finite.coe_toFinset]
    exact hBsep
  · intro y hy
    obtain ⟨x, hxB, hyx⟩ := Set.mem_iUnion₂.mp (hBcov hy)
    exact ⟨x, hBfin.mem_toFinset.mpr hxB, Metric.mem_ball.mp hyx⟩

/-- Every nonempty compact subset $K \subset \mathbb{R}^d$ admits, for every $\delta > 0$, a
measurable finite Voronoi partition indexed by `Fin V` (`0 < V`) whose centers lie in $K$, are
pairwise $\delta$-separated, and whose cells satisfy `cells j ⊆ Metric.ball (centers j) δ`. -/
theorem exists_voronoi_partition_of_isCompact_nonempty
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hne : K.Nonempty) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (V : ℕ) (_ : 0 < V) (centers : Fin V → EuclideanSpace ℝ (Fin d))
      (cells : Fin V → Set (EuclideanSpace ℝ (Fin d))),
      (∀ j, centers j ∈ K) ∧
      (∀ i j, i ≠ j → δ ≤ dist (centers i) (centers j)) ∧
      VariationalAnalysis.IsVoronoiPartition K centers cells ∧
      (∀ j, MeasurableSet (cells j)) ∧
      (∀ j, cells j ⊆ Metric.ball (centers j) δ) := by
  classical
  obtain ⟨X, hXK, hXsep, hXcov⟩ := exists_finset_maximal_isSeparatedBy_of_isCompact hK hδ
  have hXne : X.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hx, -⟩ := hXcov y hy
    exact ⟨x, hx⟩
  set V : ℕ := X.card
  have hV : 0 < V := Finset.card_pos.mpr hXne
  let e : Fin V ≃ {x // x ∈ X} := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let centers : Fin V → EuclideanSpace ℝ (Fin d) := fun j ↦ (e j).1
  let cells : Fin V → Set (EuclideanSpace ℝ (Fin d)) :=
    VariationalAnalysis.canonicalVoronoiCell K centers
  have hcenters_mem : ∀ j, centers j ∈ K := fun j ↦ hXK (e j).2
  have hcenters_sep : ∀ i j, i ≠ j → δ ≤ dist (centers i) (centers j) := by
    intro i j hij
    have hne' : centers i ≠ centers j := fun h ↦ hij (e.injective (Subtype.ext h))
    exact hXsep (e i).2 (e j).2 hne'
  have hpart : VariationalAnalysis.IsVoronoiPartition K centers cells :=
    VariationalAnalysis.isVoronoiPartition_canonicalVoronoiCell hV K centers
  have hmeas : ∀ j, MeasurableSet (cells j) := fun j ↦
    VariationalAnalysis.measurableSet_canonicalVoronoiCell hK.isClosed.measurableSet centers j
  have hball : ∀ j, cells j ⊆ Metric.ball (centers j) δ := by
    intro j y hy
    have hyK : y ∈ K := hpart.subset_support j hy
    obtain ⟨x, hxX, hyx⟩ := hXcov y hyK
    let k : Fin V := e.symm ⟨x, hxX⟩
    have hck : centers k = x := by
      simp [centers, k]
    have hle : dist y (centers j) ≤ dist y (centers k) := hpart.dist_le_of_mem hy k
    rw [Metric.mem_ball]
    exact hle.trans_lt (hck.symm ▸ hyx)
  exact ⟨V, hV, centers, cells, hcenters_mem, hcenters_sep, hpart, hmeas, hball⟩

/-- **Volumetric packing bound in $\mathbb{R}^d$**: any finite $\delta$-separated subset $X$
contained in a closed ball $\overline{B}(c, R) \subset \mathbb{R}^d$ (with $\delta > 0$ and
$R \ge 0$) has cardinality at most $((2R + \delta)/\delta)^d$. -/
theorem card_le_of_isSeparated_subset_closedBall
    {X : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R)
    (hX : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall c R)
    (hsep : Set.Pairwise (X : Set (EuclideanSpace ℝ (Fin d))) (fun x y ↦ δ ≤ dist x y)) :
    (X.card : ℝ) ≤ ((2 * R + δ) / δ) ^ d := by
  by_cases hd : d = 0
  · subst hd
    have hle1 : X.card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨x, _, y, _, hne⟩ := Finset.one_lt_card.mp hgt
      exact hne (Subsingleton.elim x y)
    have hle1' : (X.card : ℝ) ≤ 1 := by exact_mod_cast hle1
    simpa only [pow_zero] using hle1'
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
    have hdisj : (X : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
        fun x ↦ Metric.ball x (δ / 2) := by
      intro x hx y hy hne
      exact IsSeparatedBy.disjoint_ball hsep hx hy hne (by linarith)
    have hsub : (⋃ x ∈ (X : Set (EuclideanSpace ℝ (Fin d))), Metric.ball x (δ / 2)) ⊆
        Metric.ball c (R + δ / 2) := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
      rw [Metric.mem_ball] at hzx ⊢
      have hxc : dist x c ≤ R := Metric.mem_closedBall.mp (hX hx)
      linarith [dist_triangle z x c]
    have hvol_le :
        (∑ x ∈ X, μ (Metric.ball x (δ / 2))) ≤ μ (Metric.ball c (R + δ / 2)) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
      exact measure_mono hsub
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
      simp
    have hpos_unit : 0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)
    have hlt_top_unit : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
      measure_ball_lt_top
    have hlhs :
        ∑ x ∈ X, μ (Metric.ball x (δ / 2)) =
          (X.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ d) *
            μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      calc
        ∑ x ∈ X, μ (Metric.ball x (δ / 2))
          = ∑ _x ∈ X, ENNReal.ofReal ((δ / 2) ^ d) *
              μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Measure.addHaar_ball_of_pos μ x (half_pos hδ), hfin]
        _ = (X.card : ℝ≥0∞) *
              (ENNReal.ofReal ((δ / 2) ^ d) *
                μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (X.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ d) *
              μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
            rw [mul_assoc]
    have hrhs :
        μ (Metric.ball c (R + δ / 2)) =
          ENNReal.ofReal ((R + δ / 2) ^ d) *
            μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.addHaar_ball_of_pos μ c (by linarith), hfin]
    rw [hlhs, hrhs] at hvol_le
    have hreal : (X.card : ℝ) * (δ / 2) ^ d ≤ (R + δ / 2) ^ d := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt_top_unit.ne)
        hvol_le
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (δ / 2) ^ d),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (R + δ / 2) ^ d)] at h1
      have hunit_pos : 0 < (μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
        ENNReal.toReal_pos hpos_unit.ne' hlt_top_unit.ne
      exact le_of_mul_le_mul_right h1 hunit_pos
    have hden_pos : 0 < (δ / 2) ^ d := by positivity
    rw [← le_div_iff₀ hden_pos] at hreal
    have hratio : (R + δ / 2) ^ d / (δ / 2) ^ d = ((2 * R + δ) / δ) ^ d := by
      rw [← div_pow]
      congr 1
      field_simp [hδ.ne']
    rwa [hratio] at hreal

end CompactVoronoiPacking

end Metric

end PaperLib
