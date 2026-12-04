module

public import PaperLib.MeasureTheory.Geometric.FrostmanLemma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Frostman Dyadic Covering and Borel–Cantelli Reduction for Restricted Projections

This module formalizes the Frostman–dyadic covering–Borel–Cantelli reduction for restricted
orthogonal projections onto one-dimensional subspaces `ℝ ⋅ γ(θ)` in `ℝ^d`. Given a curve
`γ : ℝ → EuclideanSpace ℝ (Fin d)` of unit vectors, it defines the exceptional-angle covering set
`PaperLib.MeasureTheory.badProjCoveringSet`, proves its Borel measurability via lower
semicontinuity, establishes the dyadic pigeonhole lemma for angles whose projected image has
Hausdorff dimension below a threshold `t ∈ (0, 1)`, and proves the main bridge theorem
`PaperLib.MeasureTheory.ae_dimH_image_lineOrthoProj_eq_of_badProjCoveringSet_bound` under standard
Lean axioms.

## Main Definitions and Results

* `PaperLib.MeasureTheory.badProjCoveringSet`: angles `θ ∈ [0, 2π)` admitting a dyadic scale-`k`
  covering of cardinality at most `2^(k t)` capturing `μ`-mass at least `λ`.
* `PaperLib.MeasureTheory.measurableSet_badProjCoveringSet`: Borel measurability of
  `badProjCoveringSet` when `γ` is continuous.
* `PaperLib.MeasureTheory.exists_mem_badProjCoveringSet_of_dimH_lt`: if
  `dimH (P_{γ(θ)} '' K) < t`, then `θ` belongs to `badProjCoveringSet` at arbitrarily large dyadic
  scales `k` with threshold `1 / (4 * (k + 1)^2)`.
* `PaperLib.MeasureTheory.ae_dimH_image_lineOrthoProj_eq_of_badProjCoveringSet_bound`: quantitative
  Lebesgue measure bounds on `badProjCoveringSet` for Frostman probability measures imply
  `dimH (P_{γ(θ)} '' K) = min (dimH K) 1` for almost every `θ ∈ [0, 2π)`.
-/

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter Set Metric

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- Angles `θ ∈ [0, 2π)` for which there exists a finite set `A ⊆ ℤ` of dyadic centers in
`[-2 · 2^k, 2 · 2^k]` with `|A| ≤ 2^(k t)` whose `2 · 2^(-k)`-neighborhoods around
`n · 2^(-k)` in the `γ(θ)`-coordinate capture `μ`-mass at least `lam`. -/
def badProjCoveringSet {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) (k : ℕ) (lam : ℝ) : Set ℝ :=
  {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
    ∃ A : Finset ℤ,
      (∀ n ∈ A, |n| ≤ 2 * (2 ^ k : ℤ)) ∧
      (A.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * t) ∧
      ENNReal.ofReal lam ≤
        μ {x | ∃ n ∈ A,
          |inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| <
            2 * (2 : ℝ) ^ (-(k : ℤ))}}

/-- Definitional unfolding of `badProjCoveringSet`. -/
theorem badProjCoveringSet_def {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) (k : ℕ) (lam : ℝ) :
    badProjCoveringSet γ μ t k lam =
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        ∃ A : Finset ℤ,
          (∀ n ∈ A, |n| ≤ 2 * (2 ^ k : ℤ)) ∧
          (A.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * t) ∧
          ENNReal.ofReal lam ≤
            μ {x | ∃ n ∈ A,
              |inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| <
                2 * (2 : ℝ) ^ (-(k : ℤ))}} := by
  rfl

/-- Membership characterization for `badProjCoveringSet`. -/
theorem mem_badProjCoveringSet_iff {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ} {k : ℕ} {lam θ : ℝ} :
    θ ∈ badProjCoveringSet γ μ t k lam ↔
      θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      ∃ A : Finset ℤ,
        (∀ n ∈ A, |n| ≤ 2 * (2 ^ k : ℤ)) ∧
        (A.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * t) ∧
        ENNReal.ofReal lam ≤
          μ {x | ∃ n ∈ A,
            |inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| <
              2 * (2 : ℝ) ^ (-(k : ℤ))} := by
  rfl

/-! ### Measurability of `badProjCoveringSet` -/

private lemma lowerSemicontinuous_measure_dyadicStrip {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Continuous γ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) (A : Finset ℤ) :
    LowerSemicontinuous fun θ : ℝ ↦
      μ {x | ∃ n ∈ A,
        |inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| <
          2 * (2 : ℝ) ^ (-(k : ℤ))} := by
  intro θ₀ r hr
  let U : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun θ ↦
    {x | ∃ n ∈ A,
      |inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| <
        2 * (2 : ℝ) ^ (-(k : ℤ))}
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
    {x | ∃ n ∈ A,
      |inner ℝ (γ θ₀) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| <
        (2 - 1 / ((m : ℝ) + 1)) * (2 : ℝ) ^ (-(k : ℤ))} ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hV_mono : Monotone V := by
    intro m₁ m₂ hm x ⟨⟨n, hnA, hxn⟩, hxball⟩
    have hm12 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    have hinv : (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hm12
    exact ⟨⟨n, hnA, hxn.trans_le (mul_le_mul_of_nonneg_right (by linarith) h2k.le)⟩,
      Metric.ball_subset_ball hm12 hxball⟩
  have hV_union : (⋃ m : ℕ, V m) = U θ₀ := by
    ext x
    simp only [Set.mem_iUnion, V, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball,
      dist_zero_right]
    constructor
    · rintro ⟨m, ⟨n, hnA, hxn⟩, _⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨n, hnA, hxn.trans (mul_lt_mul_of_pos_right (by linarith) h2k)⟩
    · rintro ⟨n, hnA, hxn⟩
      set δ : ℝ := 2 * (2 : ℝ) ^ (-(k : ℤ)) -
        |inner ℝ (γ θ₀) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))|
      have hδ : 0 < δ := sub_pos.mpr hxn
      obtain ⟨m, hm⟩ := exists_nat_gt (max ((2 : ℝ) ^ (-(k : ℤ)) / δ) ‖x‖)
      have hm1 : (2 : ℝ) ^ (-(k : ℤ)) / δ < (m : ℝ) + 1 :=
        lt_of_le_of_lt (le_max_left _ _) (hm.trans (by linarith))
      have hm2 : ‖x‖ < (m : ℝ) + 1 :=
        lt_of_le_of_lt (le_max_right _ _) (hm.trans (by linarith))
      refine ⟨m, ⟨n, hnA, ?_⟩, hm2⟩
      have hdiv : (2 : ℝ) ^ (-(k : ℤ)) / ((m : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ hδ).mp hm1]
      have hring : (2 - 1 / ((m : ℝ) + 1)) * (2 : ℝ) ^ (-(k : ℤ)) =
          2 * (2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-(k : ℤ)) / ((m : ℝ) + 1) := by ring
      linarith
  have hr' : r < μ (U θ₀) := hr
  rw [← hV_union, hV_mono.measure_iUnion, lt_iSup_iff] at hr'
  obtain ⟨m, hm⟩ := hr'
  set ε : ℝ := (2 : ℝ) ^ (-(k : ℤ)) / ((m : ℝ) + 1) ^ 2
  have hε : 0 < ε := by positivity
  have hnhds : ∀ᶠ θ in 𝓝 θ₀, dist (γ θ) (γ θ₀) < ε :=
    hγ.continuousAt.tendsto (Metric.ball_mem_nhds (γ θ₀) hε)
  filter_upwards [hnhds] with θ hθ
  refine hm.trans_le (measure_mono fun x ⟨⟨n, hnA, hxn⟩, hxball⟩ ↦ ?_)
  rw [Metric.mem_ball, dist_zero_right] at hxball
  refine ⟨n, hnA, ?_⟩
  have hdiff : |inner ℝ (γ θ) x - inner ℝ (γ θ₀) x| <
      (2 : ℝ) ^ (-(k : ℤ)) / ((m : ℝ) + 1) := by
    rw [← inner_sub_left]
    calc
      |inner ℝ (γ θ - γ θ₀) x| ≤ ‖γ θ - γ θ₀‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = dist (γ θ) (γ θ₀) * ‖x‖ := by rw [dist_eq_norm]
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hθ.le (norm_nonneg x)
      _ < ε * ((m : ℝ) + 1) := mul_lt_mul_of_pos_left hxball hε
      _ = (2 : ℝ) ^ (-(k : ℤ)) / ((m : ℝ) + 1) := by dsimp [ε]; field_simp
  have htri : |inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| ≤
      |inner ℝ (γ θ) x - inner ℝ (γ θ₀) x| +
        |inner ℝ (γ θ₀) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| := by
    have : inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
        (inner ℝ (γ θ) x - inner ℝ (γ θ₀) x) +
          (inner ℝ (γ θ₀) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) := by ring
    rw [this]
    exact abs_add_le _ _
  have hring : (2 - 1 / ((m : ℝ) + 1)) * (2 : ℝ) ^ (-(k : ℤ)) +
      (2 : ℝ) ^ (-(k : ℤ)) / ((m : ℝ) + 1) = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by ring
  linarith

/-- If `γ : ℝ → EuclideanSpace ℝ (Fin d)` is continuous, then `badProjCoveringSet γ μ t k lam`
is Borel measurable. -/
theorem measurableSet_badProjCoveringSet {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Continuous γ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (k : ℕ) (lam : ℝ) :
    MeasurableSet (badProjCoveringSet γ μ t k lam) := by
  classical
  let M : ℤ := 2 * (2 ^ k : ℤ)
  let F : Finset (Finset ℤ) :=
    (Finset.Icc (-M) M).powerset.filter fun A ↦ (A.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * t)
  have hEq : badProjCoveringSet γ μ t k lam =
      Set.Ico (0 : ℝ) (2 * Real.pi) ∩
        ⋃ A ∈ F, {θ : ℝ | ENNReal.ofReal lam ≤
          μ {x | ∃ n ∈ A,
            |inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| <
              2 * (2 : ℝ) ^ (-(k : ℤ))}} := by
    ext θ
    simp only [mem_badProjCoveringSet_iff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨A, hA_abs, hA_card, hμ⟩
      exact ⟨A, ⟨fun n hn ↦ abs_le.mp (hA_abs n hn), hA_card⟩, hμ⟩
    · rintro ⟨A, ⟨hA_icc, hA_card⟩, hμ⟩
      exact ⟨A, fun n hn ↦ abs_le.mpr (hA_icc hn), hA_card, hμ⟩
  rw [hEq]
  refine measurableSet_Ico.inter (Finset.measurableSet_biUnion F fun A _ ↦ ?_)
  exact (lowerSemicontinuous_measure_dyadicStrip hγ μ k A).measurable measurableSet_Ici

/-! ### Orthogonal Projection onto a Unit Line -/

private lemma starProjection_span_singleton_unit {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin d)))).starProjection x =
      (inner ℝ v x) • v := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ ({v} : Set _)
  have hmem : (inner ℝ v x) • v ∈ U :=
    Submodule.smul_mem U _ (Submodule.subset_span (Set.mem_singleton v))
  have horth : x - (inner ℝ v x) • v ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right]
    simp [hv]
  have hUorth : Uᗮ.starProjection (x - (inner ℝ v x) • v) = x - (inner ℝ v x) • v :=
    Submodule.starProjection_eq_self_iff.mpr horth
  rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
    sub_eq_self] at hUorth
  have hself : U.starProjection ((inner ℝ v x) • v) = (inner ℝ v x) • v :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  rw [map_sub, hself, sub_eq_zero] at hUorth
  exact hUorth

private lemma isometry_smul_unit {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    Isometry (fun a : ℝ ↦ a • v) := by
  rw [isometry_iff_dist_eq]
  intro a b
  rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, Real.dist_eq]

private lemma dimH_image_starProjection_eq_inner {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (K : Set (EuclideanSpace ℝ (Fin d))) :
    dimH ((Submodule.span ℝ ({v} : Set _)).starProjection '' K) =
      dimH ((fun x ↦ inner ℝ v x) '' K) := by
  have hcomp : (Submodule.span ℝ ({v} : Set _)).starProjection '' K =
      (fun a : ℝ ↦ a • v) '' ((fun x ↦ inner ℝ v x) '' K) := by
    rw [← Set.image_comp]
    exact Set.image_congr fun x _ ↦ starProjection_span_singleton_unit hv x
  rw [hcomp, (isometry_smul_unit hv).dimH_image]

/-! ### Dyadic Covering Pigeonhole Lemma -/

private lemma sum_inv_sq_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  have haux : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / ((m : ℝ) + 2) ^ 2 ≤
          1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
        have hdiff : (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) =
            1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by field_simp; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
  cases N with
  | zero => simp
  | succ n =>
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith [haux n]

private lemma tsum_ofReal_quarter_inv_sq_le :
    (∑' k : ℕ, ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2))) ≤ ENNReal.ofReal (1 / 2) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfact : ∑ k ∈ Finset.range N, 1 / (4 * ((k : ℝ) + 1) ^ 2) =
      (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by field_simp
  rw [hfact]
  linarith [sum_inv_sq_succ_le N]

private lemma exists_dyadic_scale {k₀ : ℕ} {t : ℝ} (ht0 : 0 < t)
    (s : ℕ → Set ℝ)
    (hs_diam : ∀ i, Metric.ediam (s i) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℤ) - 1)))
    (i : ℕ) :
    ∃ k : ℕ, k₀ ≤ k ∧
      Metric.diam (s i) < (2 : ℝ) ^ (-(k : ℤ)) ∧
      ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ) - 1)) ^ t) ≤
        (⨆ _ : (s i).Nonempty, Metric.ediam (s i) ^ t) +
          ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) := by
  classical
  have hfin : Metric.ediam (s i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hs_diam i)
  have hdiam_le : Metric.diam (s i) ≤ (2 : ℝ) ^ (-(k₀ : ℤ) - 1) := by
    rw [Metric.diam, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_toReal hfin]
    exact hs_diam i
  by_cases hpos : 0 < Metric.diam (s i)
  · have hex : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ) - 1) ≤ Metric.diam (s i) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / Metric.diam (s i))
      refine ⟨k, ?_⟩
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlt : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
        have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
        rw [pow_succ]
        linarith
      have h2 : (2 : ℝ) ^ (-(k : ℤ) - 1) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
        rw [show (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [h2, inv_le_iff_one_le_mul₀ (by positivity)]
      linarith [(div_lt_iff₀ hpos).mp (hk.trans hlt)]
    let k := Nat.find hex
    have hk_le : (2 : ℝ) ^ (-(k : ℤ) - 1) ≤ Metric.diam (s i) := Nat.find_spec hex
    have hk₀ : k₀ ≤ k := by
      by_contra hlt
      push Not at hlt
      have hpow : (2 : ℝ) ^ (-(k₀ : ℤ) - 1) < (2 : ℝ) ^ (-(k : ℤ) - 1) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      linarith
    have hk_lt : Metric.diam (s i) < (2 : ℝ) ^ (-(k : ℤ)) := by
      cases hk : k with
      | zero =>
        have hk0 : k₀ = 0 := Nat.eq_zero_of_le_zero (hk ▸ hk₀)
        rw [hk0] at hdiam_le
        norm_num at hdiam_le ⊢
        linarith
      | succ m =>
        have hmin : ¬ (2 : ℝ) ^ (-(m : ℤ) - 1) ≤ Metric.diam (s i) :=
          Nat.find_min hex (by omega)
        push Not at hmin
        rwa [show (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) by omega] at hmin
    have hne : (s i).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Metric.diam_empty] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨k, hk₀, hk_lt, le_trans ?_ le_self_add⟩
    rw [ciSup_pos hne, ← ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ht0.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hk_le ht0.le)
  · have hzero : Metric.diam (s i) = 0 := le_antisymm (le_of_not_gt hpos) Metric.diam_nonneg
    have h1 : (1 : ℝ) < (2 : ℝ) ^ t := Real.one_lt_rpow (by norm_num) ht0
    obtain ⟨m, hm⟩ := exists_nat_gt ((8 : ℝ) * (2 : ℝ) ^ (i + 1) / ((2 : ℝ) ^ t - 1))
    let k := max k₀ m
    refine ⟨k, le_max_left _ _, by rw [hzero]; positivity, le_trans ?_ le_add_self⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow : ((2 : ℝ) ^ (-(k : ℤ) - 1)) ^ t = (((2 : ℝ) ^ t) ^ (k + 1))⁻¹ := by
      rw [show (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul (by norm_num), mul_comm ((k + 1 : ℕ) : ℝ) t,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hbern : (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ t - 1) ≤ ((2 : ℝ) ^ t) ^ (k + 1) := by
      have := one_add_mul_sub_le_pow (a := (2 : ℝ) ^ t) (by linarith) (k + 1)
      linarith
    have hge : (8 : ℝ) * (2 : ℝ) ^ (i + 1) ≤ ((2 : ℝ) ^ t) ^ (k + 1) := by
      have hkm : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast ((le_max_right k₀ m).trans (Nat.le_succ k))
      have hmul : (8 : ℝ) * (2 : ℝ) ^ (i + 1) < (m : ℝ) * ((2 : ℝ) ^ t - 1) :=
        (div_lt_iff₀ (sub_pos.mpr h1)).mp hm
      have hmul2 : (m : ℝ) * ((2 : ℝ) ^ t - 1) ≤ ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ t - 1) :=
        mul_le_mul_of_nonneg_right hkm (sub_pos.mpr h1).le
      linarith
    have htarget : (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) = ((8 : ℝ) * (2 : ℝ) ^ (i + 1))⁻¹ := by
      rw [one_div_pow, one_div, one_div, mul_inv]
    rw [hrpow, htarget]
    exact inv_anti₀ (by positivity) hge

private lemma tsum_ofReal_eighth_geom :
    (∑' i : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (i + 1))) = ENNReal.ofReal (1 / 8) := by
  have hsum : HasSum (fun i : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) (1 / 8) := by
    have hgeo := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmul := hgeo.mul_left ((1 / 8 : ℝ) * (1 / 2 : ℝ))
    rw [show (1 / 8 : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 / 8 by norm_num] at hmul
    convert hmul using 1
    ext i
    rw [pow_succ']
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hsum.summable, hsum.tsum_eq]

private lemma exists_hausdorff_cover_of_dimH_lt {E : Set ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (hdimE : dimH E < ENNReal.ofReal t)
    (k₀ : ℕ) :
    ∃ s : ℕ → Set ℝ,
      E ⊆ ⋃ i, s i ∧
      (∀ i, Metric.ediam (s i) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℤ) - 1))) ∧
      (∑' i, ⨆ _ : (s i).Nonempty, Metric.ediam (s i) ^ t) < ENNReal.ofReal (1 / 8) := by
  have hμH_zero : μH[t] E = 0 := by
    have hdimE' : dimH E < (NNReal.mk t ht0 : ℝ≥0∞) := by
      rwa [← ENNReal.ofReal_eq_coe_nnreal ht0]
    have h := hausdorffMeasure_of_dimH_lt hdimE'
    rwa [NNReal.coe_mk] at h
  have hr0 : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℤ) - 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hiInf : (⨅ (s : ℕ → Set ℝ) (_ : E ⊆ ⋃ i, s i)
      (_ : ∀ i, Metric.ediam (s i) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℤ) - 1))),
      ∑' i, ⨆ _ : (s i).Nonempty, Metric.ediam (s i) ^ t) < ENNReal.ofReal (1 / 8) := by
    calc
      _ ≤ μH[t] E := by
        rw [Measure.hausdorffMeasure_apply]
        exact le_iSup₂_of_le (ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℤ) - 1))) hr0 le_rfl
      _ = 0 := hμH_zero
      _ < ENNReal.ofReal (1 / 8) := ENNReal.ofReal_pos.mpr (by norm_num)
  rcases iInf_lt_iff.mp hiInf with ⟨s, hs⟩
  rcases iInf_lt_iff.mp hs with ⟨hs_cov, hs⟩
  rcases iInf_lt_iff.mp hs with ⟨hs_diam, hs_sum⟩
  exact ⟨s, hs_cov, hs_diam, hs_sum⟩

private lemma card_scale_fiber_le {t : ℝ} (ht1 : t < 1) {scale : ℕ → ℕ}
    (htsum : (∑' i : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(scale i : ℤ) - 1)) ^ t)) <
      ENNReal.ofReal (1 / 4))
    (k : ℕ) (F : Finset ℕ) (hFk : ∀ i ∈ F, scale i = k) :
    (F.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * t) := by
  have hsum_F :
      (F.card : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ) - 1)) ^ t) <
        ENNReal.ofReal (1 / 4) := by
    calc
      (F.card : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ) - 1)) ^ t)
        = ∑ i ∈ F, ENNReal.ofReal (((2 : ℝ) ^ (-(scale i : ℤ) - 1)) ^ t) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [hFk i hi]
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(scale i : ℤ) - 1)) ^ t) :=
            sum_le_tsum F
      _ < ENNReal.ofReal (1 / 4) := htsum
  have hreal : (F.card : ℝ) * ((2 : ℝ) ^ (-(k : ℤ) - 1)) ^ t < 1 / 4 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card)] at hsum_F
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hsum_F
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (-(k : ℤ) - 1)) ^ t := by positivity
  have hpow_inv : (((2 : ℝ) ^ (-(k : ℤ) - 1)) ^ t)⁻¹ =
      (2 : ℝ) ^ t * (2 : ℝ) ^ ((k : ℝ) * t) := by
    have h1 : (2 : ℝ) ^ (-(k : ℤ) - 1) = (2 : ℝ) ^ (-((k : ℝ) + 1)) := by
      rw [← Real.rpow_intCast]; push_cast; ring_nf
    rw [h1, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hlt : (F.card : ℝ) < (1 / 4) * ((2 : ℝ) ^ t * (2 : ℝ) ^ ((k : ℝ) * t)) := by
    have := (lt_div_iff₀ hpow_pos).mpr hreal
    rwa [div_eq_mul_inv, hpow_inv] at this
  have h2t : (2 : ℝ) ^ t < 2 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht1
  have hle : (1 / 4) * ((2 : ℝ) ^ t * (2 : ℝ) ^ ((k : ℝ) * t)) ≤ (2 : ℝ) ^ ((k : ℝ) * t) := by
    calc
      _ = ((1 / 4) * (2 : ℝ) ^ t) * (2 : ℝ) ^ ((k : ℝ) * t) := by ring
      _ ≤ 1 * (2 : ℝ) ^ ((k : ℝ) * t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _
  linarith

private lemma abs_floor_mul_two_zpow_le {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    |⌊y * (2 : ℝ) ^ (k : ℤ)⌋| ≤ 2 * (2 ^ k : ℤ) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ) := by positivity
  have hlo : -((2 ^ k : ℤ) : ℝ) ≤ y * (2 : ℝ) ^ (k : ℤ) := by
    simpa using mul_le_mul_of_nonneg_right hy.1 h2k_pos.le
  have hhi : y * (2 : ℝ) ^ (k : ℤ) ≤ ((2 ^ k : ℤ) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hy.2 h2k_pos.le
  have hfl_lo : -(2 ^ k : ℤ) ≤ ⌊y * (2 : ℝ) ^ (k : ℤ)⌋ := Int.le_floor.mpr (by exact_mod_cast hlo)
  have hfl_hi : ⌊y * (2 : ℝ) ^ (k : ℤ)⌋ ≤ (2 ^ k : ℤ) := by
    rw [Int.floor_le_iff]
    push_cast at hhi ⊢
    linarith
  have hpow_nn : (0 : ℤ) ≤ (2 ^ k : ℤ) := by positivity
  rw [abs_le]
  omega

private lemma abs_sub_floor_dyadic_lt (y : ℝ) (k : ℕ) :
    |y - (⌊y * (2 : ℝ) ^ (k : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| < (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hfl1 : (⌊y * (2 : ℝ) ^ (k : ℤ)⌋ : ℝ) ≤ y * (2 : ℝ) ^ (k : ℤ) := Int.floor_le _
  have hfl2 : y * (2 : ℝ) ^ (k : ℤ) - (⌊y * (2 : ℝ) ^ (k : ℤ)⌋ : ℝ) < 1 := by
    linarith [Int.lt_floor_add_one (y * (2 : ℝ) ^ (k : ℤ))]
  have hfact : y - (⌊y * (2 : ℝ) ^ (k : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
      (y * (2 : ℝ) ^ (k : ℤ) - (⌊y * (2 : ℝ) ^ (k : ℤ)⌋ : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [sub_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  rw [hfact, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hfl1) h2k_pos.le)]
  simpa [one_mul] using mul_lt_mul_of_pos_right hfl2 h2k_pos

/-- **Dyadic covering pigeonhole lemma**: if `γ(θ)` has unit norm, `μ` is a probability measure
supported on `K ∩ closedBall 0 1`, `0 < t < 1`, and `dimH (P_{γ(θ)} '' K) < t`, then for every
`k₀ : ℕ` there exists a scale `k ≥ k₀` such that `θ` belongs to
`badProjCoveringSet γ μ t k (1 / (4 * (k + 1)^2))`. -/
theorem exists_mem_badProjCoveringSet_of_dimH_lt {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ_norm : ∀ θ, ‖γ θ‖ = 1)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμK : μ (K ∩ Metric.closedBall 0 1)ᶜ = 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hdim : dimH ((Submodule.span ℝ ({γ θ} : Set _)).starProjection '' K) < ENNReal.ofReal t)
    (k₀ : ℕ) :
    ∃ k ≥ k₀, θ ∈ badProjCoveringSet γ μ t k (1 / (4 * ((k : ℝ) + 1) ^ 2)) := by
  classical
  let π : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ inner ℝ (γ θ) x
  let E : Set ℝ := π '' (K ∩ Metric.closedBall 0 1)
  have hE_sub : E ⊆ Set.Icc (-1 : ℝ) 1 := by
    rintro _ ⟨x, ⟨_, hxball⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxball
    have habs : |inner ℝ (γ θ) x| ≤ 1 := by
      calc
        |inner ℝ (γ θ) x| ≤ ‖γ θ‖ * ‖x‖ := abs_real_inner_le_norm (γ θ) x
        _ = ‖x‖ := by rw [hγ_norm θ, one_mul]
        _ ≤ 1 := hxball
    exact abs_le.mp habs
  have hdimE : dimH E < ENNReal.ofReal t :=
    (dimH_mono (Set.image_mono Set.inter_subset_left)).trans_lt
      (by rwa [← dimH_image_starProjection_eq_inner (hγ_norm θ) K])
  obtain ⟨s, hs_cov, hs_diam, hs_sum⟩ := exists_hausdorff_cover_of_dimH_lt ht0.le hdimE k₀
  choose scale hscale_ge hscale_diam hscale_bound using
    fun i ↦ exists_dyadic_scale ht0 s hs_diam i
  have htsum_scale :
      (∑' i : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(scale i : ℤ) - 1)) ^ t)) <
        ENNReal.ofReal (1 / 4) := by
    calc
      _ ≤ ∑' i : ℕ, ((⨆ _ : (s i).Nonempty, Metric.ediam (s i) ^ t) +
            ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (i + 1))) :=
          tsum_le_tsum hscale_bound
      _ = (∑' i : ℕ, ⨆ _ : (s i).Nonempty, Metric.ediam (s i) ^ t) + ENNReal.ofReal (1 / 8) := by
          rw [tsum_add, tsum_ofReal_eighth_geom]
      _ < ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hs_sum
      _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hI_fin : ∀ k : ℕ, {i : ℕ | scale i = k ∧ (s i ∩ Set.Icc (-1 : ℝ) 1).Nonempty}.Finite := by
    intro k
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (Nat.ceil ((2 : ℝ) ^ ((k : ℝ) * t)) + 1)
    have hle := card_scale_fiber_le ht1 htsum_scale k F (fun i hi ↦ (hF_sub hi).1)
    rw [hF_card] at hle
    have hceil : (2 : ℝ) ^ ((k : ℝ) * t) ≤ Nat.ceil ((2 : ℝ) ^ ((k : ℝ) * t)) := Nat.le_ceil _
    push_cast at hle
    linarith
  let nOf : ℕ → ℤ := fun i ↦
    if h : (s i ∩ Set.Icc (-1 : ℝ) 1).Nonempty then
      ⌊h.choose * (2 : ℝ) ^ (scale i : ℤ)⌋
    else 0
  let A : ℕ → Finset ℤ := fun k ↦ (hI_fin k).toFinset.image nOf
  have hA_abs : ∀ k, ∀ n ∈ A k, |n| ≤ 2 * (2 ^ k : ℤ) := by
    intro k n hn
    rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    rcases (Set.Finite.mem_toFinset _).mp hi with ⟨hsk, hne⟩
    dsimp [nOf]
    rw [dite_eq_left hne, hsk]
    exact abs_floor_mul_two_zpow_le hne.choose_spec.2 k
  have hA_card : ∀ k, ((A k).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * t) := by
    intro k
    have hcard : ((A k).card : ℝ) ≤ ((hI_fin k).toFinset.card : ℝ) :=
      Nat.cast_le.mpr Finset.card_image_le
    refine hcard.trans ?_
    exact card_scale_fiber_le ht1 htsum_scale k (hI_fin k).toFinset
      (fun i hi ↦ ((Set.Finite.mem_toFinset _).mp hi).1)
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    {x | ∃ n ∈ A k,
      |inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| <
        2 * (2 : ℝ) ^ (-(k : ℤ))}
  have hcov_K : K ∩ Metric.closedBall 0 1 ⊆ ⋃ (k : ℕ) (_ : k₀ ≤ k), U k := by
    intro x hx
    have hπx : π x ∈ E := ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs_cov hπx)
    have hne : (s i ∩ Set.Icc (-1 : ℝ) 1).Nonempty := ⟨π x, hi, hE_sub hπx⟩
    refine Set.mem_iUnion₂.mpr ⟨scale i, hscale_ge i, nOf i, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨i, (Set.Finite.mem_toFinset _).mpr ⟨rfl, hne⟩, rfl⟩
    · dsimp [nOf]
      rw [dite_eq_left hne]
      have hbdd : Bornology.IsBounded (s i) :=
        Metric.isBounded_iff_ediam_ne_top.mpr
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hs_diam i))
      have hdist1 : |π x - hne.choose| < (2 : ℝ) ^ (-(scale i : ℤ)) :=
        ((Real.dist_eq _ _).symm.trans_le
          (Metric.dist_le_diam_of_mem hbdd hi hne.choose_spec.1)).trans_lt (hscale_diam i)
      have hdist2 := abs_sub_floor_dyadic_lt hne.choose (scale i)
      have htri : |π x - (⌊hne.choose * (2 : ℝ) ^ (scale i : ℤ)⌋ : ℝ) *
          (2 : ℝ) ^ (-(scale i : ℤ))| ≤
          |π x - hne.choose| +
            |hne.choose - (⌊hne.choose * (2 : ℝ) ^ (scale i : ℤ)⌋ : ℝ) *
              (2 : ℝ) ^ (-(scale i : ℤ))| := by
        have : π x - (⌊hne.choose * (2 : ℝ) ^ (scale i : ℤ)⌋ : ℝ) *
            (2 : ℝ) ^ (-(scale i : ℤ)) =
            (π x - hne.choose) +
              (hne.choose - (⌊hne.choose * (2 : ℝ) ^ (scale i : ℤ)⌋ : ℝ) *
                (2 : ℝ) ^ (-(scale i : ℤ))) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith
  by_contra hnone
  push Not at hnone
  have hlt_U : ∀ k : ℕ, k₀ ≤ k →
      μ (U k) < ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) := by
    intro k hk
    have hnot := hnone k hk
    rw [mem_badProjCoveringSet_iff] at hnot
    push Not at hnot
    exact hnot hθ (A k) (hA_abs k) (hA_card k)
  have hμ_ge_one : (1 : ℝ≥0∞) ≤ μ (K ∩ Metric.closedBall 0 1) := by
    calc
      (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ ((K ∩ Metric.closedBall 0 1) ∪ (K ∩ Metric.closedBall 0 1)ᶜ) := by
        rw [Set.union_compl_self]
      _ ≤ μ (K ∩ Metric.closedBall 0 1) + μ (K ∩ Metric.closedBall 0 1)ᶜ := measure_union_le _ _
      _ = μ (K ∩ Metric.closedBall 0 1) := by rw [hμK, add_zero]
  have h1 : (1 : ℝ≥0∞) ≤ ∑' k : ℕ, ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) := by
    calc
      (1 : ℝ≥0∞) ≤ μ (K ∩ Metric.closedBall 0 1) := hμ_ge_one
      _ ≤ μ (⋃ (k : ℕ) (_ : k₀ ≤ k), U k) := measure_mono hcov_K
      _ ≤ ∑' k : ℕ, μ (⋃ (_ : k₀ ≤ k), U k) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) := by
        refine tsum_le_tsum fun k ↦ ?_
        by_cases hk : k₀ ≤ k
        · simpa [hk] using (hlt_U k hk).le
        · simp [hk]
  have hhalf : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := h1.trans tsum_ofReal_quarter_inv_sq_le
  have hlt1 : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact not_lt_of_ge hhalf hlt1

/-! ### Main Frostman–Borel–Cantelli Reduction -/

private lemma dimH_image_starProjection_le_min {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (K : Set (EuclideanSpace ℝ (Fin d))) :
    dimH ((Submodule.span ℝ ({v} : Set _)).starProjection '' K) ≤ min (dimH K) 1 := by
  refine le_min ?_ ?_
  · let P := (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin d)))).starProjection
    exact P.lipschitzWith.dimH_image_le K
  · rw [dimH_image_starProjection_eq_inner hv K]
    exact (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ

private lemma summable_poly_geom {η : ℝ} (hη : 0 < η) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ k := by
  have hr_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-η) := by positivity
  have hr_lt : (2 : ℝ) ^ (-η) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hη)
  have hbase : Summable fun k : ℕ ↦ ((k : ℝ) ^ 6) * ((2 : ℝ) ^ (-η)) ^ k := by
    simpa [Real.norm_of_nonneg hr_nn] using
      summable_pow_mul_geometric_of_norm_lt_one 6 (r := (2 : ℝ) ^ (-η))
        (by rwa [Real.norm_of_nonneg hr_nn])
  have hdom : Summable fun k : ℕ ↦
      (64 : ℝ) * (((k : ℝ) ^ 6) * ((2 : ℝ) ^ (-η)) ^ k) + ((2 : ℝ) ^ (-η)) ^ k :=
    (hbase.mul_left 64).add (summable_geometric_of_lt_one hr_nn hr_lt)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hdom
  cases k with
  | zero => simp
  | succ m =>
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hpow : (((m + 1 : ℕ) : ℝ) + 1) ^ 6 ≤ 64 * ((m + 1 : ℕ) : ℝ) ^ 6 := by
      calc
        (((m + 1 : ℕ) : ℝ) + 1) ^ 6 ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 6
        _ = 64 * ((m + 1 : ℕ) : ℝ) ^ 6 := by ring
    have hmul : (((m + 1 : ℕ) : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ (m + 1) ≤
        64 * (((m + 1 : ℕ) : ℝ) ^ 6 * ((2 : ℝ) ^ (-η)) ^ (m + 1)) := by
      calc
        _ ≤ (64 * ((m + 1 : ℕ) : ℝ) ^ 6) * ((2 : ℝ) ^ (-η)) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = _ := by ring
    linarith [pow_nonneg hr_nn (m + 1)]

private lemma exists_rescaled_unitBall_subset_pos_hausdorff {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K)
    {s : ℝ} (hs0 : 0 ≤ s) (hsK : ENNReal.ofReal s < dimH K) :
    ∃ K' : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet K' ∧ K' ⊆ Metric.closedBall 0 1 ∧ 0 < μH[s] K' ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        dimH ((Submodule.span ℝ ({v} : Set _)).starProjection '' K') ≤
          dimH ((Submodule.span ℝ ({v} : Set _)).starProjection '' K) := by
  have hμH_top : μH[s] K = ⊤ := by
    have hsK' : (NNReal.mk s hs0 : ℝ≥0∞) < dimH K := by
      rwa [← ENNReal.ofReal_eq_coe_nnreal hs0]
    have h := hausdorffMeasure_of_lt_dimH hsK'
    rwa [NNReal.coe_mk] at h
  have hK_union : K = ⋃ R : ℕ, K ∩ Metric.closedBall 0 ((R : ℝ) + 1) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
    exact ⟨R, hx, hR.trans (by linarith)⟩
  have hR_ex : ∃ R : ℕ, 0 < μH[s] (K ∩ Metric.closedBall 0 ((R : ℝ) + 1)) := by
    by_contra hnone
    push Not at hnone
    have hzero : μH[s] K = 0 := by
      rw [hK_union]
      exact measure_iUnion_null fun R ↦ le_antisymm (hnone R) zero_le
    rw [hμH_top] at hzero
    exact ENNReal.top_ne_zero hzero
  obtain ⟨R, hR_pos⟩ := hR_ex
  set r : ℝ := (R : ℝ) + 1
  have hr_pos : 0 < r := by positivity
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := K ∩ Metric.closedBall 0 r
  let K' : Set (EuclideanSpace ℝ (Fin d)) := (fun x ↦ r⁻¹ • x) '' K₁
  have hK'_eq : K' = (fun x ↦ r • x) ⁻¹' K₁ := by
    ext x
    simp only [K', Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, h⟩ ↦ by subst h; rwa [smul_inv_smul₀ hr_pos.ne'],
      fun hx ↦ ⟨r • x, hx, inv_smul_smul₀ hr_pos.ne' x⟩⟩
  refine ⟨K', (hK.inter measurableSet_closedBall).preimage (continuous_const_smul r).measurable
      |>.congr hK'_eq.symm, ?_, ?_, ?_⟩
  · rintro _ ⟨x, ⟨_, hxball⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxball ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
  · by_contra hzero
    push Not at hzero
    have h0 : μH[s] K' = 0 := le_antisymm hzero zero_le
    have himg : (fun x : EuclideanSpace ℝ (Fin d) ↦ r • x) '' K' = K₁ := by
      ext y
      simp only [K', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rwa [smul_inv_smul₀ hr_pos.ne']
      · intro hy
        exact ⟨r⁻¹ • y, ⟨y, hy, rfl⟩, smul_inv_smul₀ hr_pos.ne' y⟩
    have hlip : LipschitzWith r.toNNReal (fun x : EuclideanSpace ℝ (Fin d) ↦ r • x) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr_pos.le,
        Real.coe_toNNReal r hr_pos.le]
    have hle : μH[s] K₁ ≤ (r.toNNReal : ℝ≥0∞) ^ s * μH[s] K' := by
      rw [← himg]
      exact hlip.hausdorffMeasure_image_le hs0 K'
    rw [h0, mul_zero] at hle
    exact not_lt_of_ge hle hR_pos
  · intro v
    have hK'_img : (Submodule.span ℝ ({v} : Set _)).starProjection '' K' =
        (fun y : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • y) ''
          ((Submodule.span ℝ ({v} : Set _)).starProjection '' K₁) := by
      ext y
      simp only [K', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, (map_smul _ _ _).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨r⁻¹ • x, ⟨x, hx, rfl⟩, map_smul _ _ _⟩
    have hlip' : LipschitzWith r⁻¹.toNNReal (fun y : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • y) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        Real.coe_toNNReal _ (inv_nonneg.mpr hr_pos.le)]
    calc
      dimH ((Submodule.span ℝ ({v} : Set _)).starProjection '' K')
        ≤ dimH ((Submodule.span ℝ ({v} : Set _)).starProjection '' K₁) := by
          rw [hK'_img]
          exact hlip'.dimH_image_le _
      _ ≤ dimH ((Submodule.span ℝ ({v} : Set _)).starProjection '' K) :=
          dimH_mono (Set.image_mono Set.inter_subset_left)

private lemma tsum_badProjCoveringSet_ne_top {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {t C η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hvol : ∀ (k : ℕ) (lam : ℝ), 1 ≤ k → 0 < lam → lam ≤ 1 →
      volume (badProjCoveringSet γ μ t k lam) ≤
        ENNReal.ofReal (C * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 *
          ((2 : ℝ) ^ (-(k : ℤ))) ^ η)) :
    (∑' k : ℕ, volume (badProjCoveringSet γ μ t k (1 / (4 * ((k : ℝ) + 1) ^ 2)))) ≠ ⊤ := by
  let E : ℕ → Set ℝ := fun k ↦ badProjCoveringSet γ μ t k (1 / (4 * ((k : ℝ) + 1) ^ 2))
  have hE0 : volume (E 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun θ hθ ↦ hθ.1)
  have hEk : ∀ k : ℕ, 1 ≤ k →
      volume (E k) ≤ ENNReal.ofReal
        ((16 * C) * (((k : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ k)) := by
    intro k hk
    set lam : ℝ := 1 / (4 * ((k : ℝ) + 1) ^ 2)
    have hlam_pos : 0 < lam := by positivity
    have hlam_le : lam ≤ 1 := by
      dsimp [lam]
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      nlinarith
    refine (hvol k lam hk hlam_pos hlam_le).trans (ENNReal.ofReal_le_ofReal ?_)
    have hlam_rpow : lam ^ (-2 : ℝ) = 16 * ((k : ℝ) + 1) ^ 4 := by
      dsimp [lam]
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        zpow_neg, one_div, zpow_two, ← sq, inv_pow, inv_inv]
      ring
    have h2k_rpow : ((2 : ℝ) ^ (-(k : ℤ))) ^ η = ((2 : ℝ) ^ (-η)) ^ k := by
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-η)),
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hlam_rpow, h2k_rpow]
    ring_nf
    rfl
  have hsum_tail : Summable fun k : ℕ ↦
      (16 * C) * (((k : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ k) :=
    (summable_poly_geom hη).mul_left (16 * C)
  have htsum_tail :
      (∑' k : ℕ, ENNReal.ofReal ((16 * C) * (((k : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ k))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_tail]
    exact ENNReal.ofReal_ne_top
  have hle_sum : (∑' k : ℕ, volume (E k)) ≤ volume (E 0) +
      ∑' k : ℕ, ENNReal.ofReal ((16 * C) * (((k : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ k)) := by
    have hle_k : ∀ k : ℕ, volume (E k) ≤ (if k = 0 then volume (E 0) else 0) +
        ENNReal.ofReal ((16 * C) * (((k : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ k)) := by
      intro k
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
        exact hEk (m + 1) (Nat.succ_pos m)
    calc
      (∑' k : ℕ, volume (E k))
        ≤ ∑' k : ℕ, ((if k = 0 then volume (E 0) else 0) +
            ENNReal.ofReal ((16 * C) * (((k : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ k))) :=
          tsum_le_tsum hle_k
      _ = (∑' k : ℕ, if k = 0 then volume (E 0) else 0) +
            ∑' k : ℕ, ENNReal.ofReal ((16 * C) * (((k : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ k)) :=
          tsum_add
      _ = volume (E 0) +
            ∑' k : ℕ, ENNReal.ofReal ((16 * C) * (((k : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ (-η)) ^ k)) := by
          rw [tsum_ite_eq]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hE0, htsum_tail⟩) hle_sum

private lemma ae_ofReal_le_dimH_image_starProjection {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : Continuous γ) (hγ_norm : ∀ θ, ‖γ θ‖ = 1)
    (hbound : ∀ {s t : ℝ} (_ht0 : 0 < t) (_hts : t < s) (_hs1 : s < 1)
      (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
      {C_F : ℝ≥0∞}, C_F ≠ ⊤ →
      μ (Metric.closedBall 0 1)ᶜ = 0 →
      IsFrostmanMeasure μ s C_F ⊤ →
      ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (lam : ℝ),
        1 ≤ k → 0 < lam → lam ≤ 1 →
        volume (badProjCoveringSet γ μ t k lam) ≤
          ENNReal.ofReal (C * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 *
            ((2 : ℝ) ^ (-(k : ℤ))) ^ η))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K)
    {s t : ℝ} (ht0 : 0 < t) (hts : t < s) (hs1 : s < 1) (hsK : ENNReal.ofReal s < dimH K) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))),
      ENNReal.ofReal t ≤ dimH ((Submodule.span ℝ ({γ θ} : Set _)).starProjection '' K) := by
  have hs0 : 0 ≤ s := (ht0.trans hts).le
  obtain ⟨K', hK'_meas, hK'_sub, hK'_pos, hK'_dim⟩ :=
    exists_rescaled_unitBall_subset_pos_hausdorff hK hs0 hsK
  obtain ⟨μ₀, C₀, hμ₀_fin, hμ₀_compl, hμ₀_pos, hμ₀_frost⟩ :=
    exists_frostmanMeasure_of_measurableSet hs0 hK'_meas hK'_pos
  have : IsFiniteMeasure μ₀ := hμ₀_fin
  have hμ₀_univ_pos : 0 < μ₀ Set.univ := hμ₀_pos.trans_le (measure_mono (Set.subset_univ K'))
  have hμ₀_univ_ne_top : μ₀ Set.univ ≠ ⊤ := measure_ne_top μ₀ Set.univ
  let a : ℝ≥0∞ := (μ₀ Set.univ)⁻¹
  have ha_ne_top : a ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ₀_univ_pos.ne'
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := a • μ₀
  have : IsProbabilityMeasure μ :=
    ⟨by simp [μ, a, ENNReal.inv_mul_cancel hμ₀_univ_pos.ne' hμ₀_univ_ne_top]⟩
  have hμ_K'_compl : μ (K' ∩ Metric.closedBall 0 1)ᶜ = 0 := by
    rw [Set.inter_eq_left.mpr hK'_sub]
    simp [μ, hμ₀_compl]
  have hμ_ball_compl : μ (Metric.closedBall 0 1)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hK'_sub) (by simp [μ, hμ₀_compl])
  obtain ⟨C, η, hC_pos, hη_pos, hvol_le⟩ :=
    hbound ht0 hts hs1 μ (ENNReal.mul_ne_top ha_ne_top hμ₀_frost.const_ne_top)
      hμ_ball_compl (hμ₀_frost.smul ha_ne_top)
  let E : ℕ → Set ℝ := fun k ↦ badProjCoveringSet γ μ t k (1 / (4 * ((k : ℝ) + 1) ^ 2))
  have hBC : volume (Filter.limsup E Filter.atTop) = 0 :=
    measure_limsup_atTop_eq_zero (tsum_badProjCoveringSet_ne_top hC_pos hη_pos hvol_le)
  have hlimsup_meas : MeasurableSet (Filter.limsup E Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_badProjCoveringSet hγ_cont μ t k _
  have hae : ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))),
      θ ∉ Filter.limsup E Filter.atTop := by
    rw [ae_restrict_iff hlimsup_meas.compl]
    have hmem : ∀ᵐ θ ∂volume, θ ∉ Filter.limsup E Filter.atTop := by
      rw [ae_iff]
      simpa using hBC
    filter_upwards [hmem] with θ hθ _
    exact hθ
  filter_upwards [hae, ae_restrict_mem measurableSet_Ico] with θ hθ_not hθ_ico
  by_contra hlt
  push Not at hlt
  have hlt' : dimH ((Submodule.span ℝ ({γ θ} : Set _)).starProjection '' K') < ENNReal.ofReal t :=
    (hK'_dim (γ θ)).trans_lt hlt
  have hfreq : ∀ k₀ : ℕ, ∃ k ≥ k₀, θ ∈ E k := fun k₀ ↦
    exists_mem_badProjCoveringSet_of_dimH_lt hγ_norm hμ_K'_compl ht0 (hts.trans hs1)
      hθ_ico hlt' k₀
  exact hθ_not (by simpa [Filter.limsup_eq_iInf_iSup_of_nat] using hfreq)

/-- **Frostman–Borel–Cantelli bridge theorem for restricted line projections**: if `γ` is a
continuous curve of unit vectors in `ℝ^d` and every global `s`-Frostman probability measure
supported on the unit ball satisfies a quantitative polynomial-exponential Lebesgue measure bound
on `badProjCoveringSet γ μ t k lam` for `0 < t < s < 1`, then for every Borel measurable set
`K ⊆ ℝ^d`,
`dimH (P_{γ(θ)} '' K) = min (dimH K) 1` for almost every `θ ∈ [0, 2π)`. -/
theorem ae_dimH_image_lineOrthoProj_eq_of_badProjCoveringSet_bound {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : Continuous γ) (hγ_norm : ∀ θ, ‖γ θ‖ = 1)
    (hbound : ∀ {s t : ℝ} (_ht0 : 0 < t) (_hts : t < s) (_hs1 : s < 1)
      (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
      {C_F : ℝ≥0∞}, C_F ≠ ⊤ →
      μ (Metric.closedBall 0 1)ᶜ = 0 →
      IsFrostmanMeasure μ s C_F ⊤ →
      ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (lam : ℝ),
        1 ≤ k → 0 < lam → lam ≤ 1 →
        volume (badProjCoveringSet γ μ t k lam) ≤
          ENNReal.ofReal (C * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 *
            ((2 : ℝ) ^ (-(k : ℤ))) ^ η))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))),
      dimH ((Submodule.span ℝ ({γ θ} : Set _)).starProjection '' K) = min (dimH K) 1 := by
  set α : ℝ≥0∞ := min (dimH K) 1
  by_cases hα0 : α = 0
  · refine Filter.Eventually.of_forall fun θ ↦ le_antisymm ?_ (by simp [hα0])
    exact (dimH_image_starProjection_le_min (hγ_norm θ) K).trans (by simp [α, hα0])
  · have hα_le1 : α ≤ 1 := min_le_right _ _
    have hα_ne_top : α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hα_le1
    have hα_real_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hα_ne_top
    have hα_real_le1 : α.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hα_le1
    let tSeq : ℕ → ℝ := fun n ↦ α.toReal * (1 - 1 / ((n : ℝ) + 2))
    let sSeq : ℕ → ℝ := fun n ↦ α.toReal * (1 - 1 / (2 * ((n : ℝ) + 2)))
    have hae_all : ∀ n : ℕ,
        ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))),
          ENNReal.ofReal (tSeq n) ≤
            dimH ((Submodule.span ℝ ({γ θ} : Set _)).starProjection '' K) := by
      intro n
      have ht0 : 0 < tSeq n := by
        dsimp [tSeq]
        have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        exact mul_pos hα_real_pos (sub_pos.mpr this)
      have hts : tSeq n < sSeq n := by
        dsimp [tSeq, sSeq]
        have : (1 : ℝ) / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        exact mul_lt_mul_of_pos_left (by linarith) hα_real_pos
      have hs_lt_α : sSeq n < α.toReal := by
        dsimp [sSeq]
        have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
        nlinarith
      have hsK : ENNReal.ofReal (sSeq n) < dimH K :=
        ((ENNReal.ofReal_lt_ofReal_iff hα_real_pos).mpr hs_lt_α).trans_le
          ((ENNReal.ofReal_toReal hα_ne_top).trans_le (min_le_left _ _))
      exact ae_ofReal_le_dimH_image_starProjection hγ_cont hγ_norm hbound hK ht0 hts
        (hs_lt_α.trans_le hα_real_le1) hsK
    rw [← ae_all_iff] at hae_all
    filter_upwards [hae_all] with θ hθ
    refine le_antisymm (dimH_image_starProjection_le_min (hγ_norm θ) K) ?_
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (tSeq n)) Filter.atTop (𝓝 α) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
            fun n ↦ (one_div ((n : ℝ) + 2)).symm
      have h2 : Tendsto tSeq Filter.atTop (𝓝 α.toReal) := by
        have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h1
        simpa [tSeq] using hsub.const_mul α.toReal
      rw [← ENNReal.ofReal_toReal hα_ne_top]
      exact (ENNReal.continuous_ofReal.tendsto α.toReal).comp h2
    exact le_of_tendsto htend (Filter.Eventually.of_forall hθ)

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- For a probability measure `μ`, `badProjCoveringSet γ μ t k lam` is empty whenever `1 < lam`. -/
theorem badProjCoveringSet_empty_of_one_lt {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (t : ℝ) (k : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    badProjCoveringSet γ μ t k lam = ∅ := by
  ext θ
  simp only [mem_badProjCoveringSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ ⟨A, _, _, hμ⟩
  have h1 : ENNReal.ofReal lam ≤ 1 :=
    hμ.trans ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  have h2 : (1 : ℝ≥0∞) < ENNReal.ofReal lam := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlam
  exact not_lt_of_ge h1 h2

/-- For the Dirac probability measure at the origin, `badProjCoveringSet` equals `[0, 2π)` whenever
`0 ≤ t` and `lam ≤ 1`. -/
theorem badProjCoveringSet_dirac_zero {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {lam : ℝ} (hlam : lam ≤ 1) :
    badProjCoveringSet γ (Measure.dirac 0) t k lam = Set.Ico (0 : ℝ) (2 * Real.pi) := by
  ext θ
  simp only [mem_badProjCoveringSet_iff, and_iff_left_iff_imp]
  intro _
  refine ⟨{0}, ?_, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_singleton.mp hn]
    positivity
  · simp only [Finset.card_singleton, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg k) ht)
  · have hmem : (0 : EuclideanSpace ℝ (Fin d)) ∈
        {x | ∃ n ∈ ({0} : Finset ℤ),
          |inner ℝ (γ θ) x - (n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| <
            2 * (2 : ℝ) ^ (-(k : ℤ))} := by
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      simp only [inner_zero_right, Int.cast_zero, zero_mul, sub_zero, abs_zero]
      positivity
    calc
      ENNReal.ofReal lam ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hlam
      _ = 1 := ENNReal.ofReal_one
      _ = Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) {0} := by
        rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_mem rfl,
          Pi.one_apply]
      _ ≤ Measure.dirac 0 _ := measure_mono (Set.singleton_subset_iff.mpr hmem)

end PaperLib.MeasureTheory

end
