module

public import PaperLib.MeasureTheory.Function.MetricBundle.Trivialization
public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Snowflake Embeddings, Gaussian $\ell^2 \hookrightarrow L^{p'}$, and Bochner--Fubini

This module develops snowflake embeddings of metric spaces, snowflake metric bundles, the Gaussian
linear isometric embedding $\ell^2(\mathbb{N}) \hookrightarrow L^q(\Omega_G, \nu)$, the
Bochner--Fubini linear isometry $L^q(\mu, L^q(\nu)) \hookrightarrow L^q(\mu \otimes \nu)$, and
the coarse embedding theorem for $L^p$-direct integrals of snowflake metric bundles over
metacompact spaces:
- **Snowflake embeddings (`PaperLib.Metric.IsSnowflakeEmbedding`)**: maps $h : X \to Y$ satisfying
  $c\,d_X(x, y)^\alpha \le d_Y(h(x), h(y)) \le C\,d_X(x, y)^\alpha$ for $\alpha \in (0, 1]$ and
  $0 < c \le C$, with continuity, uniform continuity, injectivity, topological embedding,
  preservation of separability, and coarse embedding
  (`PaperLib.Metric.IsSnowflakeEmbedding.isCoarseEmbedding`).
- **Snowflake metric bundles (`PaperLib.MeasureTheory.MetricBundle.IsSnowflake`)**: metric bundles
  whose typical fiber admits an $\alpha$-snowflake embedding into $\ell^2(\mathbb{N})$
  (equivalently into any separable real Hilbert space), with automatic separability of the typical
  fiber and automatic measurability over metacompact base spaces.
- **Gaussian isometric embedding (`PaperLib.MeasureTheory.gaussianLpEmbedding`)**: on the canonical
  i.i.d. standard Gaussian sequence space
  $(\mathbb{N} \to \mathbb{R}, \nu = \bigotimes_{n \in \mathbb{N}} \mathcal{N}(0, 1))$, for every
  $q \in [1, \infty)$ there is a linear isometry
  $\mathcal{I} : \ell^2(\mathbb{N}) \to_{\ell i} L^q(\nu)$.
- **Bochner--Fubini linear isometry (`PaperLib.MeasureTheory.bochnerFubiniIsometry`)**: for
  $\sigma$-finite measures $\mu, \nu$ and $q \in [1, \infty)$, a canonical linear isometry
  $L^q(\mu, L^q(\nu)) \to_{\ell i} L^q(\mu \otimes \nu)$.
- **Coarse embeddings of $L^p$-direct integrals**: for a snowflake metric bundle $E \to \Omega$
  over a metacompact Borel space with $\sigma$-finite measure $\mu$, for every $p \in [1, \infty)$
  there exists $p' = p / \alpha \in [1, \infty)$ such that for every $\mu$-measurable base section
  $s_0$, $L^p_{s_0}(\Omega, \mu, E)$ admits an $\alpha$-snowflake (hence coarse) embedding into
  $L^{p'}(\Omega \times (\mathbb{N} \to \mathbb{R}), \mu \otimes \nu)$.

## Main definitions

- `PaperLib.Metric.IsSnowflakeEmbedding`
- `PaperLib.MeasureTheory.MetricBundle.IsSnowflake`
- `PaperLib.MeasureTheory.gaussianSeqMeasure`, `PaperLib.MeasureTheory.gaussianLpEmbedding`,
  `PaperLib.MeasureTheory.bochnerFubiniIsometry`

## Main results

- `PaperLib.Metric.isSnowflakeEmbedding_def`, `PaperLib.Metric.isSnowflakeEmbedding_iff`,
  `PaperLib.Metric.isSnowflakeEmbedding_id`, `PaperLib.Metric.IsSnowflakeEmbedding.continuous`,
  `PaperLib.Metric.IsSnowflakeEmbedding.injective`,
  `PaperLib.Metric.IsSnowflakeEmbedding.isEmbedding`,
  `PaperLib.Metric.IsSnowflakeEmbedding.separableSpace`,
  `PaperLib.Metric.IsSnowflakeEmbedding.isCoarseEmbedding`.
- `PaperLib.MeasureTheory.separableSpace_lpTwoNatReal`,
  `PaperLib.MeasureTheory.exists_linearIsometry_lpTwoNatReal`,
  `PaperLib.MeasureTheory.MetricBundle.isSnowflake_iff_exists_hilbertSpace`,
  `PaperLib.MeasureTheory.MetricBundle.IsSnowflake.separableSpace`,
  `PaperLib.MeasureTheory.MetricBundle.IsSnowflake.isMeasurable_of_metacompactSpace`.
- `PaperLib.MeasureTheory.LpContinuumProd.exists_snowflakeEmbedding_Lp`,
  `PaperLib.MeasureTheory.MetricBundle.exists_snowflakeEmbedding_lpDirectIntegral`,
  `PaperLib.MeasureTheory.MetricBundle.exists_coarseEmbedding_lpDirectIntegral`.
- `PaperLib.Metric.isSnowflakeEmbedding_id_real`,
  `PaperLib.Metric.not_isSnowflakeEmbedding_const_real`,
  `PaperLib.MeasureTheory.isSnowflake_trivial_real`,
  `PaperLib.MeasureTheory.not_isSnowflake_trivial_real_discrete_setReal`.

## References

- A. Naor and L. Silberman, *Poincaré inequalities, embeddings, and wild groups*,
  Compos. Math. **147** (2011), 1546–1572, doi:10.1112/s0010437x11005343.
- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Springer, 2016,
  ISBN:3-319-31557-9.
- O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter Function ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Snowflake Embeddings of Metric Spaces -/

namespace PaperLib.Metric

section SnowflakeDefs

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A map $h : X \to Y$ between pseudometric spaces is an *$\alpha$-snowflake embedding* if
$\alpha \in (0, 1]$ and there exist constants $0 < c \le C$ such that
$c\,d_X(x, y)^\alpha \le d_Y(h(x), h(y)) \le C\,d_X(x, y)^\alpha$ for all $x, y \in X$. -/
@[expose] def IsSnowflakeEmbedding (α : ℝ) (h : X → Y) : Prop :=
  0 < α ∧ α ≤ 1 ∧ ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ x y : X, c * dist x y ^ α ≤ dist (h x) (h y) ∧ dist (h x) (h y) ≤ C * dist x y ^ α

/-- Equational unfolding of `PaperLib.Metric.IsSnowflakeEmbedding`. -/
theorem isSnowflakeEmbedding_def (α : ℝ) (h : X → Y) :
    IsSnowflakeEmbedding α h =
      (0 < α ∧ α ≤ 1 ∧ ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ x y : X, c * dist x y ^ α ≤ dist (h x) (h y) ∧ dist (h x) (h y) ≤ C * dist x y ^ α) :=
  rfl

/-- Characterization of `PaperLib.Metric.IsSnowflakeEmbedding`. -/
@[grind =]
theorem isSnowflakeEmbedding_iff {α : ℝ} {h : X → Y} :
    IsSnowflakeEmbedding α h ↔
      0 < α ∧ α ≤ 1 ∧ ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ x y : X, c * dist x y ^ α ≤ dist (h x) (h y) ∧ dist (h x) (h y) ≤ C * dist x y ^ α :=
  Iff.rfl

/-- The exponent $\alpha$ of an $\alpha$-snowflake embedding is strictly positive. -/
theorem IsSnowflakeEmbedding.pos {α : ℝ} {h : X → Y} (hh : IsSnowflakeEmbedding α h) : 0 < α :=
  hh.1

/-- The exponent $\alpha$ of an $\alpha$-snowflake embedding satisfies $\alpha \le 1$. -/
theorem IsSnowflakeEmbedding.le_one {α : ℝ} {h : X → Y} (hh : IsSnowflakeEmbedding α h) : α ≤ 1 :=
  hh.2.1

/-- The identity map on any pseudometric space is a $1$-snowflake embedding. -/
theorem isSnowflakeEmbedding_id : IsSnowflakeEmbedding 1 (id : X → X) :=
  ⟨zero_lt_one, le_rfl, 1, 1, zero_lt_one, le_rfl, fun x y ↦ by simp⟩

/-- Every isometry between pseudometric spaces is a $1$-snowflake embedding. -/
theorem isSnowflakeEmbedding_of_isometry {h : X → Y} (hh : Isometry h) :
    IsSnowflakeEmbedding 1 h :=
  ⟨zero_lt_one, le_rfl, 1, 1, zero_lt_one, le_rfl, fun x y ↦ by simp [hh.dist_eq]⟩

/-- Post-composing an $\alpha$-snowflake embedding with an isometry preserves
`Metric.IsSnowflakeEmbedding`. -/
theorem IsSnowflakeEmbedding.comp_isometry_left {α : ℝ} {h : X → Y} {e : Y → Z}
    (hh : IsSnowflakeEmbedding α h) (he : Isometry e) :
    IsSnowflakeEmbedding α (e ∘ h) := by
  rcases hh with ⟨hα0, hα1, c, C, hc, hcC, hbd⟩
  refine ⟨hα0, hα1, c, C, hc, hcC, fun x y ↦ ?_⟩
  simpa only [Function.comp_apply, he.dist_eq] using hbd x y

/-- Pre-composing an $\alpha$-snowflake embedding with an isometry preserves
`Metric.IsSnowflakeEmbedding`. -/
theorem IsSnowflakeEmbedding.comp_isometry_right {α : ℝ} {e : X → Y} {h : Y → Z}
    (hh : IsSnowflakeEmbedding α h) (he : Isometry e) :
    IsSnowflakeEmbedding α (h ∘ e) := by
  rcases hh with ⟨hα0, hα1, c, C, hc, hcC, hbd⟩
  refine ⟨hα0, hα1, c, C, hc, hcC, fun x y ↦ ?_⟩
  simpa only [Function.comp_apply, he.dist_eq] using hbd (e x) (e y)

/-- Every $\alpha$-snowflake embedding is uniformly continuous. -/
theorem IsSnowflakeEmbedding.uniformContinuous {α : ℝ} {h : X → Y}
    (hh : IsSnowflakeEmbedding α h) : UniformContinuous h := by
  rcases hh with ⟨hα0, -, c, C, hc, hcC, hbd⟩
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  rw [_root_.Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨(ε / (2 * C)) ^ α⁻¹, Real.rpow_pos_of_pos (by positivity) _, fun {x y} hxy ↦ ?_⟩
  have hpow : dist x y ^ α ≤ (ε / (2 * C)) := by
    calc dist x y ^ α
        ≤ ((ε / (2 * C)) ^ α⁻¹) ^ α := Real.rpow_le_rpow dist_nonneg hxy.le hα0.le
      _ = ε / (2 * C) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  calc dist (h x) (h y)
      ≤ C * dist x y ^ α := (hbd x y).2
    _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε

/-- Every $\alpha$-snowflake embedding is continuous. -/
theorem IsSnowflakeEmbedding.continuous {α : ℝ} {h : X → Y} (hh : IsSnowflakeEmbedding α h) :
    Continuous h :=
  hh.uniformContinuous.continuous

/-- Every $\alpha$-snowflake embedding is uniformly inducing. -/
theorem IsSnowflakeEmbedding.isUniformInducing {α : ℝ} {h : X → Y}
    (hh : IsSnowflakeEmbedding α h) : IsUniformInducing h := by
  rcases hh with ⟨hα0, hα1, c, C, hc, hcC, hbd⟩
  have hh_uc : UniformContinuous h :=
    IsSnowflakeEmbedding.uniformContinuous ⟨hα0, hα1, c, C, hc, hcC, hbd⟩
  rw [_root_.Metric.isUniformInducing_iff]
  refine ⟨hh_uc, fun ε hε ↦ ?_⟩
  refine ⟨c * (ε / 2) ^ α, by positivity, fun {x y} hxy ↦ ?_⟩
  have hlow : c * dist x y ^ α < c * (ε / 2) ^ α := (hbd x y).1.trans_lt hxy
  have hpow : dist x y ^ α < (ε / 2) ^ α := (mul_lt_mul_iff_right₀ hc).mp hlow
  have hlt : dist x y < ε / 2 := by
    by_contra! hge
    exact hpow.not_ge (Real.rpow_le_rpow (by positivity) hge hα0.le)
  linarith

/-- Every $\alpha$-snowflake embedding is a coarse embedding for the metric coarse structures. -/
theorem IsSnowflakeEmbedding.isCoarseEmbedding {α : ℝ} {h : X → Y}
    (hh : IsSnowflakeEmbedding α h) :
    @CoarseSpace.IsCoarseEmbedding X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) h := by
  rcases hh with ⟨hα0, -, c, C, hc, hcC, hbd⟩
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  rw [CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff]
  refine ⟨fun t ↦ c * (max 0 t) ^ α, fun t ↦ C * (max 0 t) ^ α, ?_, ?_, ?_, fun x y ↦ ?_⟩
  · intro t₁ t₂ ht
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_left 0 t₁) (max_le_max_left 0 ht) hα0.le) hc.le
  · intro t₁ t₂ ht
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_left 0 t₁) (max_le_max_left 0 ht) hα0.le) hC.le
  · have hmax : Tendsto (fun t : ℝ ↦ max 0 t) atTop atTop :=
      tendsto_atTop_mono (fun t ↦ le_max_right 0 t) tendsto_id
    exact ((tendsto_rpow_atTop hα0).comp hmax).const_mul_atTop hc
  · dsimp only
    rw [max_eq_right dist_nonneg]
    exact hbd x y

end SnowflakeDefs

section SnowflakeMetric

variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- Every $\alpha$-snowflake embedding out of a metric space is injective. -/
theorem IsSnowflakeEmbedding.injective {α : ℝ} {h : X → Y} (hh : IsSnowflakeEmbedding α h) :
    Injective h := by
  rcases hh with ⟨hα0, -, c, _, hc, _, hbd⟩
  intro x y hxy
  have hlow := (hbd x y).1
  rw [hxy, dist_self] at hlow
  have hpow0 : dist x y ^ α ≤ 0 := nonpos_of_mul_nonpos_right hlow hc
  have hdist0 : dist x y = 0 := by
    by_contra hne
    have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos α).not_ge hpow0
  exact dist_eq_zero.mp hdist0

/-- Every $\alpha$-snowflake embedding out of a metric space is a topological embedding. -/
theorem IsSnowflakeEmbedding.isEmbedding {α : ℝ} {h : X → Y} (hh : IsSnowflakeEmbedding α h) :
    IsEmbedding h :=
  ⟨hh.isUniformInducing.isInducing, hh.injective⟩

/-- If a metric space `X` admits an $\alpha$-snowflake embedding into a separable pseudometric
space `Y`, then `X` is separable. -/
theorem IsSnowflakeEmbedding.separableSpace [SeparableSpace Y] {α : ℝ} {h : X → Y}
    (hh : IsSnowflakeEmbedding α h) : SeparableSpace X := by
  have : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  have : SecondCountableTopology X := hh.isUniformInducing.isInducing.secondCountableTopology
  infer_instance

/-- Positive witness for `Metric.IsSnowflakeEmbedding`: `id : ℝ → ℝ` is a $1$-snowflake
embedding. -/
theorem isSnowflakeEmbedding_id_real : IsSnowflakeEmbedding 1 (id : ℝ → ℝ) :=
  isSnowflakeEmbedding_id

/-- Negative witness for `Metric.IsSnowflakeEmbedding`: no constant map `ℝ → ℝ` is an
$\alpha$-snowflake embedding for any $\alpha \in \mathbb{R}$. -/
theorem not_isSnowflakeEmbedding_const_real (α y₀ : ℝ) :
    ¬ IsSnowflakeEmbedding α (fun _ : ℝ ↦ y₀) := fun hh ↦ by
  have hinj := hh.injective
  exact zero_ne_one (hinj (rfl : y₀ = y₀))

end SnowflakeMetric

end PaperLib.Metric

/-! ### Separable Real Hilbert Spaces and Snowflake Metric Bundles -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

local instance instFactOneLeOfRealSnowflake {p : ℝ} [Fact (1 ≤ p)] :
    Fact (1 ≤ ENNReal.ofReal p) :=
  fact_one_le_ofReal

/-- The sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ is separable. -/
theorem separableSpace_lpTwoNatReal : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let D : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Set.range fun l : List ℚ ↦
    ∑ k ∈ Finset.range l.length, lp.single 2 k ((l.getD k 0 : ℚ) : ℝ)
  have hD_cnt : D.Countable := countable_range _
  have hD_dense : Dense D := by
    rw [_root_.Metric.dense_iff]
    intro x ε hε
    have hsum : HasSum (fun n : ℕ ↦ lp.single 2 n (x n)) x :=
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
    rcases Filter.eventually_atTop.mp ((_root_.Metric.tendsto_nhds.mp hsum) (ε / 2)
      (half_pos hε)) with ⟨s, hs⟩
    let N : ℕ := s.sup id + 1
    have hN : s ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    have hN_dist : dist (∑ n ∈ Finset.range N, lp.single 2 n (x n)) x < ε / 2 := hs _ hN
    let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    choose q hq_lo hq_hi using fun n : ℕ ↦ exists_rat_btwn (sub_lt_self (x n) hδ)
    have hq_dist : ∀ n : ℕ, |((q n : ℝ) - x n)| < δ := fun n ↦ by
      rw [abs_sub_lt_iff]
      exact ⟨by linarith [hq_hi n], by linarith [hq_lo n]⟩
    let l : List ℚ := List.ofFn (fun k : Fin N ↦ q k.1)
    have hlen : l.length = N := List.length_ofFn
    have hget : ∀ k ∈ Finset.range N, l.getD k 0 = q k := fun k hk ↦ by
      have hkN : k < N := Finset.mem_range.mp hk
      dsimp only [l]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hkN]
    let y : lp (fun _ : ℕ ↦ ℝ) 2 :=
      ∑ k ∈ Finset.range l.length, lp.single 2 k ((l.getD k 0 : ℚ) : ℝ)
    have hy_mem : y ∈ D := ⟨l, rfl⟩
    have hy_eq : y = ∑ k ∈ Finset.range N, lp.single 2 k (q k : ℝ) := by
      simp only [y, hlen]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hget k hk]
    have hdiff : dist y (∑ k ∈ Finset.range N, lp.single 2 k (x k)) < ε / 2 := by
      rw [hy_eq, dist_eq_norm, ← Finset.sum_sub_distrib]
      have h1 : ‖∑ k ∈ Finset.range N,
          (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (q k : ℝ) -
            lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (x k))‖ ≤
          ∑ k ∈ Finset.range N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k ((q k : ℝ) - x k)‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [← lp.single_sub (E := fun _ : ℕ ↦ ℝ) 2 k (q k : ℝ) (x k)]
      have h2 : ∑ k ∈ Finset.range N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k ((q k : ℝ) - x k)‖ ≤
          (N : ℝ) * δ := by
        calc ∑ k ∈ Finset.range N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k ((q k : ℝ) - x k)‖
            = ∑ k ∈ Finset.range N, |(q k : ℝ) - x k| := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]
          _ ≤ ∑ _k ∈ Finset.range N, δ := Finset.sum_le_sum fun k _ ↦ (hq_dist k).le
          _ = (N : ℝ) * δ := by simp
      have h3 : (N : ℝ) * δ < ε / 2 := by
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact (h1.trans h2).trans_lt h3
    refine ⟨y, ?_, hy_mem⟩
    rw [_root_.Metric.mem_ball]
    calc dist y x
        ≤ dist y (∑ k ∈ Finset.range N, lp.single 2 k (x k)) +
            dist (∑ k ∈ Finset.range N, lp.single 2 k (x k)) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff hN_dist
      _ = ε := add_halves ε
  exact ⟨⟨D, hD_cnt, hD_dense⟩⟩

local instance instSeparableSpaceLpTwoNatReal : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
  separableSpace_lpTwoNatReal

/-- Every separable real Hilbert space admits a linear isometric embedding into
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem exists_linearIsometry_lpTwoNatReal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] :
    Nonempty (H →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  classical
  rcases exists_hilbertBasis ℝ H with ⟨w, b, -⟩
  have hw_cnt : Countable w := by
    have hpair : Pairwise (Disjoint on fun u : w ↦ _root_.Metric.ball (b u) (1 / 2)) := by
      intro u v huv
      change Disjoint (_root_.Metric.ball (b u) (1 / 2)) (_root_.Metric.ball (b v) (1 / 2))
      rw [Set.disjoint_left]
      intro y hyu hyv
      rw [_root_.Metric.mem_ball] at hyu hyv
      have hdist : dist (b u) (b v) = Real.sqrt 2 := by
        rw [dist_eq_norm]
        have hsq : ‖b u - b v‖ ^ 2 = 2 := by
          rw [norm_sub_sq_real, b.orthonormal.1 u, b.orthonormal.1 v, b.orthonormal.2 huv]
          ring
        rw [← Real.sqrt_sq (norm_nonneg (b u - b v)), hsq]
      have htri : dist (b u) (b v) < 1 := by
        calc dist (b u) (b v) ≤ dist (b u) y + dist y (b v) := dist_triangle _ _ _
          _ = dist y (b u) + dist y (b v) := by rw [dist_comm (b u) y]
          _ < 1 / 2 + 1 / 2 := add_lt_add hyu hyv
          _ = 1 := by norm_num
      have hsq : (Real.sqrt 2) ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
      rw [Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    exact hpair.countable_of_isOpen_disjoint (fun _ ↦ _root_.Metric.isOpen_ball)
      (fun u ↦ ⟨b u, _root_.Metric.mem_ball_self (by norm_num)⟩)
  rcases Countable.exists_injective_nat w with ⟨e, he⟩
  let extFun : lp (fun _ : w ↦ ℝ) 2 → (ℕ → ℝ) := fun f n ↦
    if hn : ∃ i : w, e i = n then f hn.choose else 0
  have hext_apply : ∀ (f : lp (fun _ : w ↦ ℝ) 2) (i : w), extFun f (e i) = f i := fun f i ↦ by
    have hex : ∃ j : w, e j = e i := ⟨i, rfl⟩
    simp only [extFun, hex, ↓reduceDIte]
    rw [he hex.choose_spec]
  have hext_zero : ∀ (f : lp (fun _ : w ↦ ℝ) 2) (n : ℕ), n ∉ Set.range e → extFun f n = 0 :=
    fun f n hn ↦ by simp only [extFun, Set.mem_range] at hn ⊢; rw [dite_eq_right hn]
  have hext_mem : ∀ f : lp (fun _ : w ↦ ℝ) 2, Memℓp (extFun f) 2 := fun f ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hsum : Summable (fun i : w ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.2
    have hsupport : ∀ n ∉ Set.range e, ‖extFun f n‖ ^ (2 : ℝ≥0∞).toReal = 0 := fun n hn ↦ by
      rw [hext_zero f n hn, norm_zero, Real.zero_rpow (by norm_num)]
    have hsub_eq : (fun n : Set.range e ↦ ‖extFun f n.1‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun i : w ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal) ∘ (Equiv.ofInjective e he).symm := by
      funext n
      rcases n with ⟨m, i, rfl⟩
      simp only [Function.comp_apply, Equiv.ofInjective_symm_apply, hext_apply]
    have hsum_sub : Summable (fun n : Set.range e ↦ ‖extFun f n.1‖ ^ (2 : ℝ≥0∞).toReal) := by
      rw [hsub_eq]
      exact hsum.comp_injective (Equiv.ofInjective e he).symm.injective
    have hind : Summable ((Set.range e).indicator fun n ↦ ‖extFun f n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (summable_subtype_iff_indicator (s := Set.range e)).mp hsum_sub
    refine hind.congr fun n ↦ ?_
    by_cases hn : n ∈ Set.range e
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn, hsupport n hn]
  let ι : lp (fun _ : w ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toFun := fun f ↦ ⟨extFun f, hext_mem f⟩
      map_add' := fun f g ↦ by
        ext n
        by_cases hn : n ∈ Set.range e
        · rcases hn with ⟨i, rfl⟩
          simp only [lp.coeFn_add, Pi.add_apply, hext_apply]
        · simp only [lp.coeFn_add, Pi.add_apply, hext_zero _ n hn, add_zero]
      map_smul' := fun c f ↦ by
        ext n
        by_cases hn : n ∈ Set.range e
        · rcases hn with ⟨i, rfl⟩
          simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hext_apply]
        · simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            hext_zero _ n hn, mul_zero]
      norm_map' := fun f ↦ by
        have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
        congr 1
        refine tsum_eq_tsum_of_ne_zero_bij (fun i ↦ e i.1) (fun _ _ h ↦ Subtype.ext (he h)) ?_ ?_
        · intro n hn
          have hmem : n ∈ Set.range e := by
            by_contra hnot
            apply hn
            change ‖extFun f n‖ ^ (2 : ℝ≥0∞).toReal = 0
            rw [hext_zero f n hnot, norm_zero, Real.zero_rpow h2.ne']
          rcases hmem with ⟨i, rfl⟩
          refine ⟨⟨i, ?_⟩, rfl⟩
          change ‖f i‖ ^ (2 : ℝ≥0∞).toReal ≠ 0
          intro hzero
          apply hn
          change ‖extFun f (e i)‖ ^ (2 : ℝ≥0∞).toReal = 0
          rwa [hext_apply]
        · intro ⟨i, _⟩
          change ‖extFun f (e i)‖ ^ (2 : ℝ≥0∞).toReal = ‖f i‖ ^ (2 : ℝ≥0∞).toReal
          rw [hext_apply] }
  exact ⟨ι.comp b.repr.toLinearIsometry⟩

section SnowflakeBundle

variable {Ω E X : Type*} [TopologicalSpace Ω] [TopologicalSpace E] [MetricSpace X]

/-- A metric bundle `B` with typical fiber $(X, d_X)$ is a *snowflake metric bundle* if $X$ admits
an $\alpha$-snowflake embedding into $\ell^2(\mathbb{N}, \mathbb{R})$ for some $\alpha \in (0, 1]$
(equivalently, into some separable real Hilbert space). -/
@[expose] def MetricBundle.IsSnowflake (_B : MetricBundle Ω E X) : Prop :=
  ∃ (α : ℝ) (h : X → lp (fun _ : ℕ ↦ ℝ) 2), Metric.IsSnowflakeEmbedding α h

/-- Equational unfolding of `MetricBundle.IsSnowflake`. -/
theorem MetricBundle.isSnowflake_def (B : MetricBundle Ω E X) :
    B.IsSnowflake =
      ∃ (α : ℝ) (h : X → lp (fun _ : ℕ ↦ ℝ) 2), Metric.IsSnowflakeEmbedding α h :=
  rfl

/-- Characterization of `MetricBundle.IsSnowflake`. -/
@[grind =]
theorem MetricBundle.isSnowflake_iff (B : MetricBundle Ω E X) :
    B.IsSnowflake ↔ ∃ (α : ℝ) (h : X → lp (fun _ : ℕ ↦ ℝ) 2), Metric.IsSnowflakeEmbedding α h :=
  Iff.rfl

/-- Any metric bundle whose typical fiber admits an $\alpha$-snowflake embedding into an arbitrary
separable real Hilbert space $H$ (in any universe) is a snowflake metric bundle. -/
theorem MetricBundle.IsSnowflake.of_hilbertSpace (_B : MetricBundle Ω E X) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    {α : ℝ} {h : X → H} (hh : Metric.IsSnowflakeEmbedding α h) : _B.IsSnowflake := by
  rcases exists_linearIsometry_lpTwoNatReal (H := H) with ⟨ι⟩
  exact ⟨α, ι ∘ h, hh.comp_isometry_left ι.isometry⟩

/-- Equivalence characterizing `MetricBundle.IsSnowflake` via an $\alpha$-snowflake embedding into
some separable real Hilbert space. -/
theorem MetricBundle.isSnowflake_iff_exists_hilbertSpace (B : MetricBundle Ω E X) :
    B.IsSnowflake ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (_ : SeparableSpace H) (α : ℝ) (h : X → H), Metric.IsSnowflakeEmbedding α h :=
  ⟨fun ⟨α, h, hh⟩ ↦ ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance,
      inferInstance, α, h, hh⟩,
    fun ⟨_, _, _, _, _, _, _, hh⟩ ↦ MetricBundle.IsSnowflake.of_hilbertSpace B hh⟩

/-- The typical fiber of a snowflake metric bundle is separable. -/
theorem MetricBundle.IsSnowflake.separableSpace {B : MetricBundle Ω E X} (hB : B.IsSnowflake) :
    SeparableSpace X :=
  let ⟨_, _, hh⟩ := hB; hh.separableSpace

/-- Every snowflake metric bundle over a metacompact base space is a measurable metric bundle. -/
theorem MetricBundle.IsSnowflake.isMeasurable_of_metacompactSpace [MetacompactSpace Ω]
    {B : MetricBundle Ω E X} (hB : B.IsSnowflake) : B.IsMeasurable :=
  have : SeparableSpace X := hB.separableSpace
  B.isMeasurable_of_metacompactSpace

end SnowflakeBundle

/-! ### Gaussian Linear Isometric Embedding $\ell^2(\mathbb{N}) \hookrightarrow L^q(\nu)$ -/

section GaussianEmbedding

/-- The canonical i.i.d. standard Gaussian sequence probability measure
$\nu = \bigotimes_{n \in \mathbb{N}} \mathcal{N}(0, 1)$ on $\mathbb{N} \to \mathbb{R}$. -/
noncomputable def gaussianSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- `gaussianSeqMeasure` is a probability measure. -/
instance instIsProbabilityMeasureGaussianSeqMeasure : IsProbabilityMeasure gaussianSeqMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)))

private lemma hasLaw_eval_gaussianSeqMeasure (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω n) (gaussianReal 0 1) gaussianSeqMeasure where
  aemeasurable := (measurable_pi_apply n).aemeasurable
  map_eq := (measurePreserving_eval_infinitePi _ n).map_eq

/-- Every coordinate projection `ω ↦ ω n` belongs to `L^q(gaussianSeqMeasure)`. -/
theorem memLp_eval_gaussianSeqMeasure (n : ℕ) (q : ℝ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω n) (ENNReal.ofReal q) gaussianSeqMeasure := by
  have hmp : MeasurePreserving (Function.eval n) gaussianSeqMeasure (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ n
  have hid : MemLp (id : ℝ → ℝ) (ENNReal.ofReal q) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (ENNReal.ofReal q) ENNReal.ofReal_ne_top
  exact hid.comp_measurePreserving hmp

private lemma hasLaw_finset_sum_gaussianSeqMeasure (a : ℕ → ℝ) (s : Finset ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ∑ n ∈ s, a n * ω n)
      (gaussianReal 0 (∑ n ∈ s, NNReal.mk ((a n) ^ 2) (sq_nonneg _))) gaussianSeqMeasure := by
  classical
  have hindep : iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) gaussianSeqMeasure :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp only [Finset.sum_empty, Measure.map_const, measure_univ, one_smul]
    exact (ProbabilityTheory.gaussianReal_zero_var 0).symm
  | @insert k s hk ih =>
    have hlaw_k : HasLaw (fun ω : ℕ → ℝ ↦ a k * ω k)
        (gaussianReal 0 (⟨(a k) ^ 2, sq_nonneg _⟩ : ℝ≥0)) gaussianSeqMeasure := by
      have h := gaussianReal_const_mul (hasLaw_eval_gaussianSeqMeasure k) (a k)
      refine ⟨h.aemeasurable, ?_⟩
      rw [h.map_eq, mul_zero, mul_one]
      rfl
    have hind_ks : IndepFun (fun ω : ℕ → ℝ ↦ a k * ω k)
        (fun ω : ℕ → ℝ ↦ ∑ n ∈ s, a n * ω n) gaussianSeqMeasure := by
      have hfin := hindep.indepFun_finset {k} s (Finset.disjoint_singleton_left.mpr hk)
        (fun n ↦ measurable_pi_apply n)
      have hm1 : Measurable (fun v : ({k} : Finset ℕ) → ℝ ↦
          a k * v ⟨k, Finset.mem_singleton_self k⟩) :=
        measurable_const.mul (measurable_pi_apply _)
      have hm2 : Measurable (fun v : s → ℝ ↦ ∑ n : s, a n.1 * v n) :=
        Finset.measurable_sum Finset.univ fun n _ ↦ measurable_const.mul (measurable_pi_apply n)
      have hcomp := hfin.comp hm1 hm2
      have h1 : (fun ω : ℕ → ℝ ↦ a k * (fun (i : ({k} : Finset ℕ)) ↦ ω i.1)
          ⟨k, Finset.mem_singleton_self k⟩) = fun ω ↦ a k * ω k := rfl
      have h2 : (fun ω : ℕ → ℝ ↦ ∑ n : s, a n.1 * (fun (i : s) ↦ ω i.1) n) =
          fun ω ↦ ∑ n ∈ s, a n * ω n := by
        funext ω; exact Finset.sum_attach s (fun n ↦ a n * ω n)
      exact h1 ▸ h2 ▸ hcomp
    have hsum_meas : Measurable (fun ω : ℕ → ℝ ↦ ∑ n ∈ insert k s, a n * ω n) :=
      Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (measurable_pi_apply n)
    refine ⟨hsum_meas.aemeasurable, ?_⟩
    have heq : (fun ω : ℕ → ℝ ↦ ∑ n ∈ insert k s, a n * ω n) =
        (fun ω ↦ a k * ω k) + fun ω ↦ ∑ n ∈ s, a n * ω n := by
      funext ω; simp [Finset.sum_insert hk]
    rw [heq, gaussianReal_add_gaussianReal_of_indepFun hind_ks hlaw_k ih, zero_add]
    congr 1
    exact (Finset.sum_insert (f := fun n ↦ (⟨(a n) ^ 2, sq_nonneg _⟩ : ℝ≥0)) hk).symm

/-- The `0`-th Gaussian coordinate has strictly positive `L^q`-norm for every `q ≥ 1`. -/
theorem norm_gaussianCoord_pos (q : ℝ) [Fact (1 ≤ q)] :
    0 < ‖(memLp_eval_gaussianSeqMeasure 0 q).toLp (fun ω : ℕ → ℝ ↦ ω 0)‖ := by
  set G0 := (memLp_eval_gaussianSeqMeasure 0 q).toLp (fun ω : ℕ → ℝ ↦ ω 0)
  by_contra! hle
  have h0 : G0 = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hae : (fun ω : ℕ → ℝ ↦ ω 0) =ᵐ[gaussianSeqMeasure] 0 :=
    (memLp_eval_gaussianSeqMeasure 0 q).coeFn_toLp.symm.trans
      (by change (G0 : (ℕ → ℝ) → ℝ) =ᵐ[gaussianSeqMeasure] 0; rw [h0]
          exact Lp.coeFn_zero ℝ (ENNReal.ofReal q) gaussianSeqMeasure)
  have hid0 : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] 0 := by
    rw [← (hasLaw_eval_gaussianSeqMeasure 0).map_eq]
    exact (ae_map_iff (measurable_pi_apply 0).aemeasurable
      (isClosed_eq continuous_id continuous_const).measurableSet).mpr hae
  have hvar : Var[id; gaussianReal 0 1] = 0 := by
    rw [variance_congr hid0, variance_zero]
  rw [variance_id_gaussianReal] at hvar
  norm_num at hvar

/-- **Gaussian linear isometric embedding** $\mathcal{I} : \ell^2(\mathbb{N}) \to_{\ell i} L^q(\nu)$
for every $q \in [1, \infty)$, sending the canonical orthonormal basis vector $e_n$ to the
normalized $n$-th i.i.d. standard Gaussian coordinate $g_n / \|g_0\|_{L^q(\nu)}$. -/
noncomputable def gaussianLpEmbedding (q : ℝ) [hp : Fact (1 ≤ q)] :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal q) gaussianSeqMeasure := by
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  let G : ℕ → Lp ℝ qE gaussianSeqMeasure :=
    fun n ↦ (memLp_eval_gaussianSeqMeasure n q).toLp (fun ω ↦ ω n)
  let c : ℝ := ‖G 0‖
  have hc_pos : 0 < c := norm_gaussianCoord_pos q
  let e : (ℕ →₀ ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    Finsupp.linearCombination ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ))
  let f : (ℕ →₀ ℝ) →ₗ[ℝ] Lp ℝ qE gaussianSeqMeasure :=
    Finsupp.linearCombination ℝ (fun n : ℕ ↦ c⁻¹ • G n)
  have he_dense : DenseRange e := by
    rw [denseRange_iff_closure_range, eq_univ_iff_forall]
    intro x
    rw [_root_.Metric.mem_closure_iff]
    intro ε hε
    have hsum : HasSum (fun n : ℕ ↦ lp.single 2 n (x n)) x :=
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
    rcases Filter.eventually_atTop.mp ((_root_.Metric.tendsto_nhds.mp hsum) ε hε) with ⟨s, hs⟩
    let a : ℕ →₀ ℝ := Finsupp.onFinset s (fun n ↦ if n ∈ s then x n else 0)
      (fun n hn ↦ by by_contra hns; simp [hns] at hn)
    have hea : e a = ∑ n ∈ s, lp.single 2 n (x n) := by
      simp only [e, Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset a Finsupp.support_onFinset_subset _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [a, hn, ← lp.single_smul]
    exact ⟨e a, mem_range_self a, by rw [dist_comm, hea]; exact hs s Subset.rfl⟩
  have hnorm : ∀ a : ℕ →₀ ℝ, ‖f a‖ = ‖e a‖ := fun a ↦ by
    have hea_eq : e a = ∑ n ∈ a.support, lp.single 2 n (a n) := by
      simp only [e, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    have hnorm_e_sq : ‖e a‖ ^ 2 = ∑ n ∈ a.support, (a n) ^ 2 := by
      have h2 : ‖∑ n ∈ a.support, lp.single 2 n (a n)‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ n ∈ a.support, ‖a n‖ ^ (2 : ℝ≥0∞).toReal :=
        lp.norm_sum_single (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) a a.support
      rw [hea_eq]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h2
    let S : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ n ∈ a.support, a n * ω n
    have hfa_ae : (f a : (ℕ → ℝ) → ℝ) =ᵐ[gaussianSeqMeasure] fun ω ↦ c⁻¹ * S ω := by
      have hfa_sum : f a = ∑ n ∈ a.support, a n • (c⁻¹ • G n) := by
        simp only [f, Finsupp.linearCombination_apply, Finsupp.sum]
      have hsum_ae : (∑ n ∈ a.support, a n • (c⁻¹ • G n) : Lp ℝ qE gaussianSeqMeasure) =ᵐ[
          gaussianSeqMeasure] fun ω ↦ ∑ n ∈ a.support, a n * (c⁻¹ * ω n) := by
        have h1 := Lp.coeFn_finsetSum a.support (fun n ↦ a n • (c⁻¹ • G n))
        refine h1.trans ?_
        have hterm : ∀ n ∈ a.support,
            ((a n • (c⁻¹ • G n) : Lp ℝ qE gaussianSeqMeasure) : (ℕ → ℝ) → ℝ) =ᵐ[
              gaussianSeqMeasure] fun ω ↦ a n * (c⁻¹ * ω n) := fun n _ ↦ by
          filter_upwards [Lp.coeFn_smul (a n) (c⁻¹ • G n), Lp.coeFn_smul c⁻¹ (G n),
            (memLp_eval_gaussianSeqMeasure n q).coeFn_toLp] with ω h1 h2 h3
          rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.smul_apply, smul_eq_mul]
          dsimp only [G] at h3 ⊢
          rw [h3]
        have hall : ∀ᵐ ω ∂gaussianSeqMeasure, ∀ n ∈ a.support,
            ((a n • (c⁻¹ • G n) : Lp ℝ qE gaussianSeqMeasure) : (ℕ → ℝ) → ℝ) ω =
              a n * (c⁻¹ * ω n) :=
          (ae_ball_iff a.support.countable_toSet).mpr hterm
        filter_upwards [hall] with ω hω
        simp only [Finset.sum_apply]
        exact Finset.sum_congr rfl hω
      rw [hfa_sum]
      refine hsum_ae.trans (Eventually.of_forall fun ω ↦ ?_)
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hlaw_S : gaussianSeqMeasure.map S =
        gaussianSeqMeasure.map (fun ω : ℕ → ℝ ↦ ‖e a‖ * ω 0) := by
      have hS := (hasLaw_finset_sum_gaussianSeqMeasure a a.support).map_eq
      have h0 := (gaussianReal_const_mul (hasLaw_eval_gaussianSeqMeasure 0) ‖e a‖).map_eq
      rw [hS, h0, mul_zero, mul_one]
      have hvar : (∑ n ∈ a.support, NNReal.mk ((a n) ^ 2) (sq_nonneg _)) =
          NNReal.mk (‖e a‖ ^ 2) (sq_nonneg ‖e a‖) := by
        apply NNReal.eq
        rw [NNReal.coe_sum]
        exact hnorm_e_sq.symm
      exact congrArg (gaussianReal 0) hvar
    have hS_meas : Measurable S :=
      Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (measurable_pi_apply n)
    have heLp_eq : eLpNorm S qE gaussianSeqMeasure =
        eLpNorm (fun ω : ℕ → ℝ ↦ ‖e a‖ * ω 0) qE gaussianSeqMeasure := by
      have h1 : eLpNorm (id : ℝ → ℝ) qE (gaussianSeqMeasure.map S) =
          eLpNorm S qE gaussianSeqMeasure :=
        eLpNorm_map_measure aestronglyMeasurable_id hS_meas.aemeasurable
      have h2 : eLpNorm (id : ℝ → ℝ) qE
          (gaussianSeqMeasure.map (fun ω : ℕ → ℝ ↦ ‖e a‖ * ω 0)) =
          eLpNorm (fun ω : ℕ → ℝ ↦ ‖e a‖ * ω 0) qE gaussianSeqMeasure :=
        eLpNorm_map_measure aestronglyMeasurable_id
          (measurable_const.mul (measurable_pi_apply 0)).aemeasurable
      rw [← h1, hlaw_S, h2]
    have hG0_norm : (eLpNorm (fun ω : ℕ → ℝ ↦ ω 0) qE gaussianSeqMeasure).toReal = c := by
      change _ = ‖G 0‖
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_ae (memLp_eval_gaussianSeqMeasure 0 q).coeFn_toLp.symm)
    rw [Lp.norm_def, eLpNorm_congr_ae hfa_ae,
      show (fun ω ↦ c⁻¹ * S ω) = c⁻¹ • S from rfl, eLpNorm_const_smul, heLp_eq,
      show (fun ω : ℕ → ℝ ↦ ‖e a‖ * ω 0) = ‖e a‖ • fun ω ↦ ω 0 from rfl,
      eLpNorm_const_smul, ENNReal.toReal_mul, ENNReal.toReal_mul, hG0_norm]
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr hc_pos),
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (norm_nonneg _)]
    field_simp [hc_pos.ne']
  exact f.extendOfIsometry he_dense hnorm

end GaussianEmbedding

/-! ### Bochner--Fubini Linear Isometry $L^q(\mu, L^q(\nu)) \hookrightarrow L^q(\mu \otimes \nu)$ -/

section BochnerFubini

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma aestronglyMeasurable_uncurrySimple {μ : Measure α} {ν : Measure β}
    {qE : ℝ≥0∞} (s : SimpleFunc α (Lp ℝ qE ν)) :
    AEStronglyMeasurable (fun p : α × β ↦ (s p.1 : β → ℝ) p.2) (μ.prod ν) := by
  classical
  have hsum : (fun p : α × β ↦ (s p.1 : β → ℝ) p.2) =
      fun p ↦ ∑ y ∈ s.range,
        ((s ⁻¹' {y}) ×ˢ Set.univ).indicator (fun q : α × β ↦ (y : β → ℝ) q.2) p := by
    funext ⟨a, b⟩
    have ha_mem : s a ∈ s.range := SimpleFunc.mem_range_self s a
    rw [Finset.sum_eq_single (s a)]
    · exact (Set.indicator_of_mem (⟨rfl, Set.mem_univ b⟩ : (a, b) ∈ (s ⁻¹' {s a}) ×ˢ Set.univ)
        (fun q : α × β ↦ (s a : β → ℝ) q.2)).symm
    · intro y _ hy
      exact Set.indicator_of_notMem
        (fun h : (a, b) ∈ (s ⁻¹' {y}) ×ˢ Set.univ ↦ hy h.1.symm)
        (fun q : α × β ↦ (y : β → ℝ) q.2)
    · intro hnot
      exact False.elim (hnot ha_mem)
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum s.range fun y _ ↦ ?_
  have hy_snd : AEStronglyMeasurable (fun q : α × β ↦ (y : β → ℝ) q.2) (μ.prod ν) :=
    (Lp.aestronglyMeasurable y).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact hy_snd.indicator ((s.measurableSet_fiber y).prod MeasurableSet.univ)

private lemma eLpNorm_uncurrySimple_eq {μ : Measure α} {ν : Measure β}
    [SigmaFinite ν] {q : ℝ} [hp : Fact (1 ≤ q)]
    (s : SimpleFunc α (Lp ℝ (ENNReal.ofReal q) ν)) :
    eLpNorm (fun p : α × β ↦ (s p.1 : β → ℝ) p.2) (ENNReal.ofReal q) (μ.prod ν) =
      eLpNorm s (ENNReal.ofReal q) μ := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hp.out
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hasm : AEStronglyMeasurable (fun p : α × β ↦ (s p.1 : β → ℝ) p.2) (μ.prod ν) :=
    aestronglyMeasurable_uncurrySimple s
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hasm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top s.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq_pos.le]
  congr 1
  have hmeas_enorm : AEMeasurable (fun p : α × β ↦ ‖(s p.1 : β → ℝ) p.2‖ₑ ^ q) (μ.prod ν) :=
    hasm.eNorm.pow_const q
  rw [lintegral_prod _ hmeas_enorm]
  refine lintegral_congr fun a ↦ ?_
  have hy : eLpNorm (s a : β → ℝ) (ENNReal.ofReal q) ν = ‖s a‖ₑ := by
    rw [← MeasureTheory.Lp.eNorm_def]
  rw [← hy, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable (s a)), ENNReal.toReal_ofReal hq_pos.le,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one]

/-- **Bochner--Fubini linear isometry**: for measures $\mu, \nu$ with $\nu$ $\sigma$-finite and
$q \in [1, \infty)$, there is a canonical linear isometric embedding
$L^q(\mu, L^q(\nu)) \to_{\ell i} L^q(\mu \otimes \nu)$. -/
noncomputable def bochnerFubiniIsometry (μ : Measure α) (ν : Measure β)
    [SigmaFinite ν] (q : ℝ) [Fact (1 ≤ q)] :
    Lp (Lp ℝ (ENNReal.ofReal q) ν) (ENNReal.ofReal q) μ →ₗᵢ[ℝ]
      Lp ℝ (ENNReal.ofReal q) (μ.prod ν) := by
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  let S : Submodule ℝ (Lp (Lp ℝ qE ν) qE μ) :=
    { carrier := (Lp.simpleFunc (Lp ℝ qE ν) qE μ : Set (Lp (Lp ℝ qE ν) qE μ))
      zero_mem' := (Lp.simpleFunc (Lp ℝ qE ν) qE μ).zero_mem
      add_mem' := fun ha hb ↦ (Lp.simpleFunc (Lp ℝ qE ν) qE μ).add_mem ha hb
      smul_mem' := fun c x hx ↦ by
        rcases hx with ⟨s, hs⟩
        refine ⟨c • s, ?_⟩
        calc (AEEqFun.mk (⇑(c • s)) (c • s).aestronglyMeasurable : α →ₘ[μ] Lp ℝ qE ν)
            = c • (AEEqFun.mk (⇑s) s.aestronglyMeasurable : α →ₘ[μ] Lp ℝ qE ν) :=
              (AEEqFun.smul_mk c s s.aestronglyMeasurable).symm
          _ = c • (x : α →ₘ[μ] Lp ℝ qE ν) := by rw [hs]
          _ = ((c • x : Lp (Lp ℝ qE ν) qE μ) : α →ₘ[μ] Lp ℝ qE ν) := rfl }
  have htoFun_mem : ∀ x : S,
      MemLp (fun p : α × β ↦
        ((Lp.simpleFunc.toSimpleFunc (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ) p.1 : β → ℝ))
          p.2) qE (μ.prod ν) := fun x ↦ by
    change eLpNorm (fun p : α × β ↦
      ((Lp.simpleFunc.toSimpleFunc (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ) p.1 : β → ℝ))
        p.2) (ENNReal.ofReal q) (μ.prod ν) < ⊤
    rw [eLpNorm_uncurrySimple_eq]
    exact Lp.simpleFunc.memLp (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
  let f : S →ₗ[ℝ] Lp ℝ qE (μ.prod ν) :=
    { toFun := fun x ↦ (htoFun_mem x).toLp
        (fun p : α × β ↦
          ((Lp.simpleFunc.toSimpleFunc (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ) p.1 : β → ℝ))
            p.2)
      map_add' := fun x y ↦ by
        let sx := Lp.simpleFunc.toSimpleFunc (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
        let sy := Lp.simpleFunc.toSimpleFunc (⟨y.1, y.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
        let sxy := Lp.simpleFunc.toSimpleFunc
          (⟨(x + y).1, (x + y).2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
        have hae_a : ∀ᵐ a ∂μ, sxy a = sx a + sy a := by
          have h1 : (sxy : α → Lp ℝ qE ν) =ᵐ[μ] (x + y).1 :=
            Lp.simpleFunc.toSimpleFunc_eq_toFun
              (⟨(x + y).1, (x + y).2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
          have h2 : ((x + y).1 : α → Lp ℝ qE ν) =ᵐ[μ]
              (x.1 : α → Lp ℝ qE ν) + (y.1 : α → Lp ℝ qE ν) :=
            Lp.coeFn_add x.1 y.1
          have h3 : (sx : α → Lp ℝ qE ν) =ᵐ[μ] x.1 :=
            Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
          have h4 : (sy : α → Lp ℝ qE ν) =ᵐ[μ] y.1 :=
            Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨y.1, y.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
          filter_upwards [h1, h2, h3, h4] with a h1a h2a h3a h4a
          rw [h1a, h2a, Pi.add_apply, h3a, h4a]
        have hae_b : ∀ᵐ b ∂ν, ∀ u ∈ sx.range, ∀ v ∈ sy.range,
            ((u + v : Lp ℝ qE ν) : β → ℝ) b = (u : β → ℝ) b + (v : β → ℝ) b := by
          refine (ae_ball_iff sx.range.countable_toSet).mpr fun u _ ↦
            (ae_ball_iff sy.range.countable_toSet).mpr fun v _ ↦ Lp.coeFn_add u v
        have hae_prod : (fun p : α × β ↦ (sxy p.1 : β → ℝ) p.2) =ᵐ[μ.prod ν]
            (fun p : α × β ↦ (sx p.1 : β → ℝ) p.2) + fun p : α × β ↦ (sy p.1 : β → ℝ) p.2 := by
          have ha1 : ∀ᵐ p : α × β ∂(μ.prod ν), sxy p.1 = sx p.1 + sy p.1 :=
            Measure.quasiMeasurePreserving_fst.ae hae_a
          have hb1 : ∀ᵐ p : α × β ∂(μ.prod ν), ∀ u ∈ sx.range, ∀ v ∈ sy.range,
              ((u + v : Lp ℝ qE ν) : β → ℝ) p.2 = (u : β → ℝ) p.2 + (v : β → ℝ) p.2 :=
            Measure.quasiMeasurePreserving_snd.ae hae_b
          filter_upwards [ha1, hb1] with ⟨a, b⟩ ha hb
          rw [ha, Pi.add_apply]
          exact hb (sx a) (SimpleFunc.mem_range_self sx a) (sy a) (SimpleFunc.mem_range_self sy a)
        apply Lp.ext
        exact ((htoFun_mem (x + y)).coeFn_toLp.trans hae_prod).trans
          (((htoFun_mem x).coeFn_toLp.symm.add (htoFun_mem y).coeFn_toLp.symm).trans
            (Lp.coeFn_add _ _).symm)
      map_smul' := fun c x ↦ by
        let sx := Lp.simpleFunc.toSimpleFunc (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
        let scx := Lp.simpleFunc.toSimpleFunc
          (⟨(c • x).1, (c • x).2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
        have hae_a : ∀ᵐ a ∂μ, scx a = c • sx a := by
          have h1 : (scx : α → Lp ℝ qE ν) =ᵐ[μ] (c • x).1 :=
            Lp.simpleFunc.toSimpleFunc_eq_toFun
              (⟨(c • x).1, (c • x).2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
          have h2 : ((c • x).1 : α → Lp ℝ qE ν) =ᵐ[μ] c • (x.1 : α → Lp ℝ qE ν) :=
            Lp.coeFn_smul c x.1
          have h3 : (sx : α → Lp ℝ qE ν) =ᵐ[μ] x.1 :=
            Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ)
          filter_upwards [h1, h2, h3] with a h1a h2a h3a
          rw [h1a, h2a, Pi.smul_apply, h3a]
        have hae_b : ∀ᵐ b ∂ν, ∀ u ∈ sx.range,
            ((c • u : Lp ℝ qE ν) : β → ℝ) b = c * (u : β → ℝ) b :=
          (ae_ball_iff sx.range.countable_toSet).mpr fun u _ ↦ Lp.coeFn_smul c u
        have hae_prod : (fun p : α × β ↦ (scx p.1 : β → ℝ) p.2) =ᵐ[μ.prod ν]
            c • fun p : α × β ↦ (sx p.1 : β → ℝ) p.2 := by
          have ha1 : ∀ᵐ p : α × β ∂(μ.prod ν), scx p.1 = c • sx p.1 :=
            Measure.quasiMeasurePreserving_fst.ae hae_a
          have hb1 : ∀ᵐ p : α × β ∂(μ.prod ν), ∀ u ∈ sx.range,
              ((c • u : Lp ℝ qE ν) : β → ℝ) p.2 = c * (u : β → ℝ) p.2 :=
            Measure.quasiMeasurePreserving_snd.ae hae_b
          filter_upwards [ha1, hb1] with ⟨a, b⟩ ha hb
          rw [ha, Pi.smul_apply, smul_eq_mul]
          exact hb (sx a) (SimpleFunc.mem_range_self sx a)
        apply Lp.ext
        exact ((htoFun_mem (c • x)).coeFn_toLp.trans hae_prod).trans
          (((htoFun_mem x).coeFn_toLp.symm.const_smul c).trans (Lp.coeFn_smul _ _).symm) }
  have hdense : DenseRange S.subtype := by
    rw [denseRange_iff_closure_range]
    have hrange : Set.range S.subtype = (Lp.simpleFunc (Lp ℝ qE ν) qE μ : Set _) := by
      ext y
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
    rw [hrange]
    exact (Lp.simpleFunc.dense ENNReal.ofReal_ne_top).closure_eq
  have hnorm : ∀ x : S, ‖f x‖ = ‖S.subtype x‖ := fun x ↦ by
    change ‖(htoFun_mem x).toLp _‖ = ‖x.1‖
    rw [Lp.norm_toLp]
    dsimp only [qE]
    rw [eLpNorm_uncurrySimple_eq, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (Lp.simpleFunc.toSimpleFunc_eq_toFun
      (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℝ qE ν) qE μ))
  exact f.extendOfIsometry hdense hnorm

end BochnerFubini

/-! ### Coarse Embeddings of $L^p$-Continuum Products and $L^p$-Direct Integrals -/

section MainEmbedding

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]

private lemma eLpNorm_rpow_snowflake_bound {μ : Measure Ω} {α p : ℝ} (hα0 : 0 < α)
    (hp : 1 ≤ p) {Y : Type*} [NormedAddCommGroup Y] {u : Ω → Y} {d : Ω → ℝ}
    (hu : AEStronglyMeasurable u μ) (hd : AEStronglyMeasurable d μ)
    (hd_nonneg : ∀ z, 0 ≤ d z) {C : ℝ} (hC : 0 < C)
    (hle : ∀ z, ‖u z‖ ≤ C * d z ^ α) :
    eLpNorm u (ENNReal.ofReal (p / α)) μ ≤
      ENNReal.ofReal C * eLpNorm d (ENNReal.ofReal p) μ ^ α := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp'_pos : 0 < p / α := div_pos hp_pos hα0
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp'0 : ENNReal.ofReal (p / α) ≠ 0 := (ENNReal.ofReal_pos.mpr hp'_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 ENNReal.ofReal_ne_top hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hd,
    ENNReal.toReal_ofReal hp'_pos.le, ENNReal.toReal_ofReal hp_pos.le]
  have hpt : ∀ z, ‖u z‖ₑ ^ (p / α) ≤ ENNReal.ofReal C ^ (p / α) * ‖d z‖ₑ ^ p := fun z ↦ by
    have h1 : ‖u z‖ₑ ≤ ENNReal.ofReal C * ‖d z‖ₑ ^ α := by
      rw [Real.eNorm_eq_ofReal (hd_nonneg z),
        ENNReal.ofReal_rpow_of_nonneg (hd_nonneg z) hα0.le,
        ← ENNReal.ofReal_mul hC.le, ← ofReal_norm (u z)]
      exact ENNReal.ofReal_le_ofReal (hle z)
    calc ‖u z‖ₑ ^ (p / α)
        ≤ (ENNReal.ofReal C * ‖d z‖ₑ ^ α) ^ (p / α) :=
          ENNReal.rpow_le_rpow h1 hp'_pos.le
      _ = ENNReal.ofReal C ^ (p / α) * (‖d z‖ₑ ^ α) ^ (p / α) :=
          ENNReal.mul_rpow_of_nonneg _ _ hp'_pos.le
      _ = ENNReal.ofReal C ^ (p / α) * ‖d z‖ₑ ^ p := by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hα0.ne']
  have hint : ∫⁻ z, ‖u z‖ₑ ^ (p / α) ∂μ ≤
      ENNReal.ofReal C ^ (p / α) * ∫⁻ z, ‖d z‖ₑ ^ p ∂μ := by
    calc ∫⁻ z, ‖u z‖ₑ ^ (p / α) ∂μ
        ≤ ∫⁻ z, ENNReal.ofReal C ^ (p / α) * ‖d z‖ₑ ^ p ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal C ^ (p / α) * ∫⁻ z, ‖d z‖ₑ ^ p ∂μ :=
          lintegral_const_mul' _ _ (by finiteness)
  calc (∫⁻ z, ‖u z‖ₑ ^ (p / α) ∂μ) ^ (1 / (p / α))
      ≤ (ENNReal.ofReal C ^ (p / α) * ∫⁻ z, ‖d z‖ₑ ^ p ∂μ) ^ (1 / (p / α)) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = (ENNReal.ofReal C ^ (p / α)) ^ (1 / (p / α)) *
          (∫⁻ z, ‖d z‖ₑ ^ p ∂μ) ^ (1 / (p / α)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal C * ((∫⁻ z, ‖d z‖ₑ ^ p ∂μ) ^ (1 / p)) ^ α := by
        rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hp'_pos.ne', ENNReal.rpow_one,
          ← ENNReal.rpow_mul]
        congr 2
        field_simp [hp_pos.ne', hα0.ne']

private lemma eLpNorm_rpow_snowflake_lower_bound {μ : Measure Ω} {α p : ℝ} (hα0 : 0 < α)
    (hp : 1 ≤ p) {Y : Type*} [NormedAddCommGroup Y] {u : Ω → Y} {d : Ω → ℝ}
    (hu : AEStronglyMeasurable u μ) (hd : AEStronglyMeasurable d μ)
    (hd_nonneg : ∀ z, 0 ≤ d z) {c : ℝ} (hc : 0 < c)
    (hge : ∀ z, c * d z ^ α ≤ ‖u z‖) :
    ENNReal.ofReal c * eLpNorm d (ENNReal.ofReal p) μ ^ α ≤
      eLpNorm u (ENNReal.ofReal (p / α)) μ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp'_pos : 0 < p / α := div_pos hp_pos hα0
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp'0 : ENNReal.ofReal (p / α) ≠ 0 := (ENNReal.ofReal_pos.mpr hp'_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 ENNReal.ofReal_ne_top hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hd,
    ENNReal.toReal_ofReal hp'_pos.le, ENNReal.toReal_ofReal hp_pos.le]
  have hpt : ∀ z, ENNReal.ofReal c ^ (p / α) * ‖d z‖ₑ ^ p ≤ ‖u z‖ₑ ^ (p / α) := fun z ↦ by
    have h1 : ENNReal.ofReal c * ‖d z‖ₑ ^ α ≤ ‖u z‖ₑ := by
      rw [Real.eNorm_eq_ofReal (hd_nonneg z),
        ENNReal.ofReal_rpow_of_nonneg (hd_nonneg z) hα0.le,
        ← ENNReal.ofReal_mul hc.le, ← ofReal_norm (u z)]
      exact ENNReal.ofReal_le_ofReal (hge z)
    calc ENNReal.ofReal c ^ (p / α) * ‖d z‖ₑ ^ p
        = ENNReal.ofReal c ^ (p / α) * (‖d z‖ₑ ^ α) ^ (p / α) := by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hα0.ne']
      _ = (ENNReal.ofReal c * ‖d z‖ₑ ^ α) ^ (p / α) :=
          (ENNReal.mul_rpow_of_nonneg _ _ hp'_pos.le).symm
      _ ≤ ‖u z‖ₑ ^ (p / α) := ENNReal.rpow_le_rpow h1 hp'_pos.le
  have hint : ENNReal.ofReal c ^ (p / α) * ∫⁻ z, ‖d z‖ₑ ^ p ∂μ ≤
      ∫⁻ z, ‖u z‖ₑ ^ (p / α) ∂μ := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_mono hpt
  have hmul_div : (p / α) * (1 / (p / α)) = 1 := by
    field_simp [hp_pos.ne', hα0.ne']
  have hexp : (1 / p) * α = 1 / (p / α) := by
    field_simp [hp_pos.ne', hα0.ne']
  have hc_eq : (ENNReal.ofReal c ^ (p / α)) ^ (1 / (p / α)) = ENNReal.ofReal c := by
    rw [← ENNReal.rpow_mul, hmul_div, ENNReal.rpow_one]
  calc ENNReal.ofReal c * ((∫⁻ z, ‖d z‖ₑ ^ p ∂μ) ^ (1 / p)) ^ α
      = (ENNReal.ofReal c ^ (p / α)) ^ (1 / (p / α)) *
          (∫⁻ z, ‖d z‖ₑ ^ p ∂μ) ^ (1 / (p / α)) := by
        rw [hc_eq, ← ENNReal.rpow_mul, hexp]
    _ = (ENNReal.ofReal c ^ (p / α) * ∫⁻ z, ‖d z‖ₑ ^ p ∂μ) ^ (1 / (p / α)) :=
        (ENNReal.mul_rpow_of_nonneg _ _ (by positivity)).symm
    _ ≤ (∫⁻ z, ‖u z‖ₑ ^ (p / α) ∂μ) ^ (1 / (p / α)) :=
        ENNReal.rpow_le_rpow hint (by positivity)

/-- **Snowflake embedding of $L^p$-continuum products into $L^{p/\alpha}$**: if $X$ admits an
$\alpha$-snowflake embedding into $\ell^2(\mathbb{N})$, $1 \le p$, and $f_0 : \Omega \to X$ is
$\mu$-null-measurable, then $L^p_{f_0}(\Omega, \mu, X)$ admits an $\alpha$-snowflake (hence coarse)
embedding into $L^{p/\alpha}(\Omega \times (\mathbb{N} \to \mathbb{R}), \mu \otimes \nu)$. -/
theorem LpContinuumProd.exists_snowflakeEmbedding_Lp (μ : Measure Ω)
    {α p : ℝ} [hp : Fact (1 ≤ p)] {h : X → lp (fun _ : ℕ ↦ ℝ) 2}
    (hh : Metric.IsSnowflakeEmbedding α h) {f₀ : Ω → X}
    (hf₀ : @NullMeasurable Ω X _ (borel X) f₀ μ) :
    have : SeparableSpace X := hh.separableSpace
    have : Fact (1 ≤ p / α) := ⟨by
      have hα0 : 0 < α := hh.pos
      have hα1 : α ≤ 1 := hh.le_one
      rw [le_div_iff₀ hα0, one_mul]
      exact hα1.trans hp.out⟩
    ∃ ψ : LpContinuumProd Ω μ X p f₀ →
        Lp ℝ (ENNReal.ofReal (p / α)) (μ.prod gaussianSeqMeasure),
      Metric.IsSnowflakeEmbedding α ψ := by
  have : SeparableSpace X := hh.separableSpace
  have hα0 : 0 < α := hh.pos
  have hα1 : α ≤ 1 := hh.le_one
  have hp' : 1 ≤ p / α := by
    rw [le_div_iff₀ hα0, one_mul]
    exact hα1.trans hp.out
  have : Fact (1 ≤ p / α) := ⟨hp'⟩
  rcases hh with ⟨_, _, c, C, hc, hcC, hbd⟩
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  let p' : ℝ := p / α
  let Y := Lp ℝ (ENNReal.ofReal p') gaussianSeqMeasure
  let I : lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] Y := gaussianLpEmbedding p'
  have hasm_X : ∀ f : Ω → X, @NullMeasurable Ω X _ (borel X) f μ → AEStronglyMeasurable f μ :=
    fun f hf ↦ by
      let mX : MeasurableSpace X := borel X
      have : BorelSpace X := ⟨rfl⟩
      exact aestronglyMeasurable_iff_nullMeasurable_separable.mpr
        ⟨hf, Set.univ, IsSeparable.of_separableSpace Set.univ,
          Eventually.of_forall fun _ ↦ Set.mem_univ _⟩
  have hcont_h : Continuous h :=
    Metric.IsSnowflakeEmbedding.continuous ⟨hα0, hα1, c, C, hc, hcC, hbd⟩
  have htilde_asm : ∀ f : Ω → X, @NullMeasurable Ω X _ (borel X) f μ →
      AEStronglyMeasurable (fun z ↦ I (h (f z) - h (f₀ z))) μ := fun f hf ↦
    I.continuous.comp_aestronglyMeasurable
      ((hcont_h.comp_aestronglyMeasurable (hasm_X f hf)).sub
        (hcont_h.comp_aestronglyMeasurable (hasm_X f₀ hf₀)))
  have htilde_mem : ∀ (f : Ω → X) (hf : LpContinuumProd.Mem Ω μ X p f₀ f),
      MemLp (fun z ↦ I (h (f z) - h (f₀ z))) (ENNReal.ofReal p') μ := fun f hf ↦ by
    rw [memLp_iff]
    have hbound := eLpNorm_rpow_snowflake_bound hα0 hp.out (htilde_asm f hf.1)
      (LpContinuumProd.aestronglyMeasurable_dist hf.1 hf₀) (fun _ ↦ dist_nonneg) hC
      (fun z ↦ by rw [I.norm_map, ← dist_eq_norm]; exact (hbd (f z) (f₀ z)).2)
    refine hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact ENNReal.rpow_lt_top_of_nonneg hα0.le hf.2.ne
  let ψ₀ : LpContinuumProd Ω μ X p f₀ → Lp Y (ENNReal.ofReal p') μ :=
    Quotient.lift
      (fun f ↦ (htilde_mem f.1 f.2).toLp (fun z ↦ I (h (f.1 z) - h (f₀ z))))
      (fun _ _ hfg ↦ (MemLp.toLp_eq_toLp_iff _ _).mpr <| by
        filter_upwards [hfg] with z hz; rw [hz])
  have hψ₀_snow : Metric.IsSnowflakeEmbedding α ψ₀ := by
    refine ⟨hα0, hα1, c, C, hc, hcC, fun x y ↦ ?_⟩
    refine LpContinuumProd.ind (fun f hf ↦ LpContinuumProd.ind (fun g hg ↦ ?_) y) x
    change c * dist (LpContinuumProd.mk f hf) (LpContinuumProd.mk g hg) ^ α ≤
        dist ((htilde_mem f hf).toLp _) ((htilde_mem g hg).toLp _) ∧
      dist ((htilde_mem f hf).toLp _) ((htilde_mem g hg).toLp _) ≤
        C * dist (LpContinuumProd.mk f hf) (LpContinuumProd.mk g hg) ^ α
    let u : Ω → Y := fun z ↦ I (h (f z) - h (g z))
    have hu_asm : AEStronglyMeasurable u μ :=
      I.continuous.comp_aestronglyMeasurable
        ((hcont_h.comp_aestronglyMeasurable (hasm_X f hf.1)).sub
          (hcont_h.comp_aestronglyMeasurable (hasm_X g hg.1)))
    have hdiff_ae : (↑((htilde_mem f hf).toLp (fun z ↦ I (h (f z) - h (f₀ z))) -
        (htilde_mem g hg).toLp (fun z ↦ I (h (g z) - h (f₀ z)))) : Ω → Y) =ᵐ[μ] u := by
      refine ((Lp.coeFn_sub _ _).trans
        ((htilde_mem f hf).coeFn_toLp.sub (htilde_mem g hg).coeFn_toLp)).trans
          (Eventually.of_forall fun z ↦ ?_)
      simp only [Pi.sub_apply, u, ← map_sub, sub_sub_sub_cancel_right]
    have hdist_u : dist ((htilde_mem f hf).toLp (fun z ↦ I (h (f z) - h (f₀ z))))
        ((htilde_mem g hg).toLp (fun z ↦ I (h (g z) - h (f₀ z)))) =
        (eLpNorm u (ENNReal.ofReal p') μ).toReal := by
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
    have hd_asm : AEStronglyMeasurable (fun z ↦ dist (f z) (g z)) μ :=
      LpContinuumProd.aestronglyMeasurable_dist hf.1 hg.1
    have hu_norm : ∀ z, ‖u z‖ = dist (h (f z)) (h (g z)) := fun z ↦ by
      dsimp only [u]
      rw [I.norm_map, dist_eq_norm]
    have hlo_e : ENNReal.ofReal c * eLpNorm (fun z ↦ dist (f z) (g z)) (ENNReal.ofReal p) μ ^ α ≤
        eLpNorm u (ENNReal.ofReal p') μ :=
      eLpNorm_rpow_snowflake_lower_bound hα0 hp.out hu_asm hd_asm (fun _ ↦ dist_nonneg) hc
        (fun z ↦ by rw [hu_norm z]; exact (hbd (f z) (g z)).1)
    have hhi_e : eLpNorm u (ENNReal.ofReal p') μ ≤
        ENNReal.ofReal C * eLpNorm (fun z ↦ dist (f z) (g z)) (ENNReal.ofReal p) μ ^ α :=
      eLpNorm_rpow_snowflake_bound hα0 hp.out hu_asm hd_asm (fun _ ↦ dist_nonneg) hC
        (fun z ↦ by rw [hu_norm z]; exact (hbd (f z) (g z)).2)
    have hdist_fg_e : ENNReal.ofReal (dist (LpContinuumProd.mk f hf) (LpContinuumProd.mk g hg)) =
        eLpNorm (fun z ↦ dist (f z) (g z)) (ENNReal.ofReal p) μ :=
      LpContinuumProd.ofReal_dist_mk hf hg
    have hu_fin : eLpNorm u (ENNReal.ofReal p') μ ≠ ⊤ := by
      refine ne_of_lt (hhi_e.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_))
      rw [← hdist_fg_e]
      exact ENNReal.rpow_lt_top_of_nonneg hα0.le ENNReal.ofReal_ne_top
    rw [hdist_u]
    constructor
    · rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
        hdist_fg_e, ENNReal.ofReal_toReal hu_fin]
      exact hlo_e
    · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
        hdist_fg_e, ENNReal.ofReal_toReal hu_fin]
      exact hhi_e
  let F := bochnerFubiniIsometry μ gaussianSeqMeasure p'
  exact ⟨F ∘ ψ₀, hψ₀_snow.comp_isometry_left F.isometry⟩

end MainEmbedding

section BundleEmbedding

/-- **Snowflake embedding of $L^p$-direct integrals of snowflake metric bundles**: for a snowflake
metric bundle $E \to \Omega$ over a metacompact Borel space with Borel measure $\mu$ and
$1 \le p$, there exists $\alpha \in (0, 1]$ (uniformly independent of the base section) such that
for every $\mu$-measurable base section $s_0$, $L^p_{s_0}(\Omega, \mu, E)$ admits an
$\alpha$-snowflake embedding into $L^{p/\alpha}(\Omega \times (\mathbb{N} \to \mathbb{R}),
\mu \otimes \nu)$. -/
theorem MetricBundle.exists_snowflakeEmbedding_lpDirectIntegral
    {Ω E X : Type*} [TopologicalSpace Ω] [MetacompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace E] [MetricSpace X] (B : MetricBundle Ω E X) (hB : B.IsSnowflake)
    (μ : Measure Ω) (p : ℝ) [hp : Fact (1 ≤ p)] :
    have : B.IsMeasurable := hB.isMeasurable_of_metacompactSpace
    ∃ (α : ℝ) (_ : Fact (1 ≤ p / α)),
      ∀ (s₀ : Ω → E), B.IsMeasurableSection μ s₀ →
        ∃ ψ : LpDirectIntegral B μ p s₀ →
            Lp ℝ (ENNReal.ofReal (p / α)) (μ.prod gaussianSeqMeasure),
          Metric.IsSnowflakeEmbedding α ψ := by
  have : SeparableSpace X := hB.separableSpace
  have : B.IsMeasurable := B.isMeasurable_of_metacompactSpace
  rcases hB with ⟨α, h, hh⟩
  have hp' : Fact (1 ≤ p / α) := ⟨by
    rw [le_div_iff₀ hh.pos, one_mul]
    exact hh.le_one.trans hp.out⟩
  refine ⟨α, hp', fun s₀ hs₀ ↦ ?_⟩
  have hs₀_hat : @NullMeasurable Ω X _ (borel X) (fun z ↦ (B.borelTriv (s₀ z)).2) μ :=
    (B.isMeasurableSection_iff_nullMeasurable_borelTriv_snd hs₀.1).mp hs₀
  rcases LpContinuumProd.exists_snowflakeEmbedding_Lp (p := p) μ hh hs₀_hat with ⟨ψ, hψ⟩
  let e := B.lpDirectIntegralEquivLpContinuumProd μ p s₀ hs₀.1
  exact ⟨ψ ∘ e, hψ.comp_isometry_right e.isometry⟩

/-- **Coarse embedding of $L^p$-direct integrals of snowflake metric bundles**: for a snowflake
metric bundle $E \to \Omega$ over a metacompact Borel space with Borel measure $\mu$ and
every $p \in [1, \infty)$, there exists $p' \in [1, \infty)$ such that for every $\mu$-measurable
base section $s_0$, $L^p_{s_0}(\Omega, \mu, E)$ admits a coarse embedding into
$L^{p'}(\Omega \times (\mathbb{N} \to \mathbb{R}), \mu \otimes \nu)$. -/
theorem MetricBundle.exists_coarseEmbedding_lpDirectIntegral
    {Ω E X : Type*} [TopologicalSpace Ω] [MetacompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace E] [MetricSpace X] (B : MetricBundle Ω E X) (hB : B.IsSnowflake)
    (μ : Measure Ω) (p : ℝ) [Fact (1 ≤ p)] :
    have : B.IsMeasurable := hB.isMeasurable_of_metacompactSpace
    ∃ (p' : ℝ) (_ : Fact (1 ≤ p')),
      ∀ (s₀ : Ω → E), B.IsMeasurableSection μ s₀ →
        ∃ ψ : LpDirectIntegral B μ p s₀ →
            Lp ℝ (ENNReal.ofReal p') (μ.prod gaussianSeqMeasure),
          @CoarseSpace.IsCoarseEmbedding _ _ (CoarseSpace.ofPseudoMetricSpace _)
            (CoarseSpace.ofPseudoMetricSpace _) ψ := by
  have : B.IsMeasurable := hB.isMeasurable_of_metacompactSpace
  rcases B.exists_snowflakeEmbedding_lpDirectIntegral hB μ p with ⟨α, hp', hψ⟩
  refine ⟨p / α, hp', fun s₀ hs₀ ↦ ?_⟩
  rcases hψ s₀ hs₀ with ⟨ψ, hψ_snow⟩
  exact ⟨ψ, hψ_snow.isCoarseEmbedding⟩

end BundleEmbedding

/-! ### Nontrivial Witnesses for Snowflake Metric Bundles -/

section SnowflakeWitnesses

/-- Positive witness for `MetricBundle.IsSnowflake`: the trivial bundle
$\mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is a snowflake metric bundle. -/
theorem isSnowflake_trivial_real : (MetricBundle.trivial ℝ ℝ).IsSnowflake := by
  refine ⟨1, lp.single (E := fun _ : ℕ ↦ ℝ) 2 0,
    Metric.isSnowflakeEmbedding_of_isometry ?_⟩
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, ← lp.single_sub (E := fun _ : ℕ ↦ ℝ) 2 0 x y, dist_eq_norm]
  exact lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (x - y)

/-- Negative witness for `MetricBundle.IsSnowflake`: for the non-separable discrete metric space
`Set ℝ`, the trivial metric bundle over $\mathbb{R}$ is not a snowflake metric bundle. -/
theorem not_isSnowflake_trivial_real_discrete_setReal :
    let _ : MetricSpace (Set ℝ) := discreteZeroOneMetricSpace (Set ℝ)
    ¬ (MetricBundle.trivial ℝ (Set ℝ)).IsSnowflake := by
  intro mSet hsnow
  have : SeparableSpace (Set ℝ) := hsnow.separableSpace
  have hpair : Pairwise (Disjoint on fun s : Set ℝ ↦ ({s} : Set (Set ℝ))) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hcnt : Countable (Set ℝ) :=
    hpair.countable_of_isOpen_disjoint
      (fun s ↦ show IsOpen[⊥] ({s} : Set (Set ℝ)) from trivial)
      (fun s ↦ Set.singleton_nonempty s)
  have hle : Cardinal.mk (Set ℝ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcnt
  have hlt : Cardinal.aleph0 < Cardinal.mk (Set ℝ) := by
    calc Cardinal.aleph0 < Cardinal.continuum := Cardinal.aleph0_lt_continuum
      _ < Cardinal.mk (Set ℝ) := by
        rw [Cardinal.mk_set, Cardinal.mk_real]
        exact Cardinal.cantor Cardinal.continuum
  exact hlt.not_ge hle

end SnowflakeWitnesses

end PaperLib.MeasureTheory
