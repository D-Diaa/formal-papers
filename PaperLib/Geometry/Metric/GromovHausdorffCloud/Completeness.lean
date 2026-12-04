/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.IsometryClass

/-!
# Completeness, Cardinal Set-Filtration, and Intrinsicness of the Gromov–Hausdorff Class

This module establishes the global metric completeness, set-theoretic cardinal filtration, and
length-space (intrinsicness) structure of `GromovHausdorff.GHClass`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Completeness of `GHClass` and all finite-distance clouds**: Given nonempty metric spaces linked
   by correspondences of exponentially decaying distortion, `GromovHausdorff.GHThreads` carries a
   limit pseudometric whose separation quotient `GromovHausdorff.GHThreads.Quotient` converges to
   the sequence at rate `(1 / 2) ^ n`. Hence `GromovHausdorff.GHClass`, every cloud
   `GromovHausdorff.GHClassCloud`, and `{p : GHClass.{u} // p.IsBounded}` are complete.
2. **Cardinal invariant, proper-class structure, and set-sized strata**:
   `GromovHausdorff.GHClass.card` attains every nonzero cardinal, so `GHClass.{u}` is not
   `Small.{u}`. Every sublevel stratum `GromovHausdorff.GHClass.cardinalStratum κ` is `Small.{u}`,
   giving a `Type u` extended pseudometric carrier `GromovHausdorff.GHStratum κ` with isometric
   transition embeddings and automatic factorization of maps from `Type u` topological spaces.
3. **Intrinsicness and optimal-correspondence shortest curves**: Convex combinations of pullback
   metrics on `R ⊆ X × Y` define `GromovHausdorff.correspondenceCurve` in `GHClass.{u}` of length at
   most `Metric.edistortion R / 2`, proving intrinsicness on finite-distance pairs and realizing
   optimal correspondences (in particular between nonempty compact spaces) as shortest curves.

## Main definitions

* `GromovHausdorff.GHThreads`: space of coherent sequences of points across correspondences.
* `GromovHausdorff.GHThreads.limDist`, `GromovHausdorff.GHThreads.pseudoMetricSpace`,
  `GromovHausdorff.GHThreads.Quotient`, `GromovHausdorff.GHThreads.Quotient.toGHClass`: limit
  pseudometric on threads, its separation quotient, and its class in `GHClass.{u}`.
* `GromovHausdorff.GHClass.card`, `GromovHausdorff.GHClass.cardinalStratum`,
  `GromovHausdorff.GHStratum`: cardinality invariant on `GHClass.{u}`, set-sized sublevel strata,
  and explicit `Type u` stratum carriers with `GHStratum.isometryEquivCardinalStratum`,
  `GHStratum.toGHClass`, `GHStratum.castLe`, and `GHStratum.lift`.
* `GromovHausdorff.CorrespondenceInterpolant`, `GromovHausdorff.correspondenceCurve`: convex
  interpolant pseudometric carrier on `R ⊆ X × Y` and induced curve `[0, 1] → GHClass.{u}`.

## Main results

* `GromovHausdorff.GHThreads.exists_apply_eq`, `GromovHausdorff.GHThreads.abs_dist_sub_limDist_le`,
  `GromovHausdorff.GHThreads.correspondenceEGHDist_quotient_le`,
  `GromovHausdorff.GHThreads.tendsto_mk_toGHClass`: backward-and-forward thread extension,
  exponential tail bound, and quantitative Gromov–Hausdorff convergence.
* `GromovHausdorff.GHClass.instCompleteSpace`,
  `GromovHausdorff.GHClass.exists_tendsto_of_cauchySeq`,
  `GromovHausdorff.GHClassCloud.instCompleteSpace`,
  `GromovHausdorff.GHClassCloud.exists_tendsto_of_cauchySeq`,
  `GromovHausdorff.GHClass.isClosed_isBounded`,
  `GromovHausdorff.GHClass.instCompleteSpaceIsBounded`: completeness of `GHClass`, every
  finite-distance cloud, and the bounded subclass.
* `GromovHausdorff.GHClass.exists_card_eq`, `GromovHausdorff.GHClass.not_small`,
  `GromovHausdorff.GHClass.instSmallCardinalStratum`,
  `GromovHausdorff.GHStratum.isometry_toGHClass`,
  `GromovHausdorff.GHStratum.isInducing_castLe`, `GromovHausdorff.GHStratum.continuous_lift_iff`,
  `GromovHausdorff.GHClass.exists_cardinalStratum_range_subset`,
  `GromovHausdorff.GHClass.continuous_iff_forall_eball_isOpen`,
  `GromovHausdorff.GHClass.continuous_iff_exists_stratum_lift`: cardinal attainment, proper-class
  theorem, stratum smallness, subspace compatibility, and continuity characterization.
* `GromovHausdorff.edist_correspondenceCurve_le`,
  `GromovHausdorff.lipschitzWith_correspondenceCurve`,
  `GromovHausdorff.continuous_correspondenceCurve`,
  `GromovHausdorff.curveLength_correspondenceCurve_le`,
  `GromovHausdorff.GHClass.exists_continuous_curve_curveLength_lt`,
  `GromovHausdorff.GHClass.edist_eq_iInf_curveLength`: intrinsicness of `GHClass` via convex
  correspondence curves.
* `GromovHausdorff.edist_correspondenceCurve_of_optimal`,
  `GromovHausdorff.eVariationOn_correspondenceCurve_Icc_of_optimal`,
  `GromovHausdorff.curveLength_correspondenceCurve_of_optimal`,
  `GromovHausdorff.GHClass.exists_shortest_curve_of_compactSpace`: constant-speed shortest curves
  from optimal correspondences and compact spaces.

## References

* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI, 2001, Ch. 7 (§§7.3–7.5),
  ISBN 0-8218-2712-X.
* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Progress in
  Mathematics **152**, Birkhäuser Boston, 1999, Ch. 3.

## Tags

Gromov-Hausdorff distance, completeness, cardinal filtration, length space, intrinsic metric
-/

public section
noncomputable section

open Set Function Filter
open scoped Topology ENNReal NNReal

universe u v

namespace GromovHausdorff

/-! ### Thread Spaces Along Sequences of Correspondences -/

/-- The space of threads along `R : ∀ n : ℕ, Set (X n × X (n + 1))`, consisting of sequences
`ν : ∀ n : ℕ, X n` satisfying `(ν n, ν (n + 1)) ∈ R n` for every `n`. -/
@[expose] def GHThreads {X : ℕ → Type u} (R : ∀ n : ℕ, Set (X n × X (n + 1))) : Type u :=
  {ν : ∀ n : ℕ, X n // ∀ n : ℕ, (ν n, ν (n + 1)) ∈ R n}

namespace GHThreads

section Extension

private def forwardSeq {X : ℕ → Type u} {R : ∀ n : ℕ, Set (X n × X (n + 1))}
    (hR : ∀ n : ℕ, Metric.IsCorrespondence (R n)) (x₀ : X 0) : ∀ k : ℕ, X k
  | 0 => x₀
  | k + 1 => ((hR k).exists_right (forwardSeq hR x₀ k)).choose

private lemma forwardSeq_rel {X : ℕ → Type u} {R : ∀ n : ℕ, Set (X n × X (n + 1))}
    (hR : ∀ n : ℕ, Metric.IsCorrespondence (R n)) (x₀ : X 0) (k : ℕ) :
    (forwardSeq hR x₀ k, forwardSeq hR x₀ (k + 1)) ∈ R k :=
  ((hR k).exists_right (forwardSeq hR x₀ k)).choose_spec

/-- Every consecutive pair `(ν.1 n, ν.1 (n + 1))` of a thread belongs to `R n`. -/
theorem mem_rel {X : ℕ → Type u} {R : ∀ n : ℕ, Set (X n × X (n + 1))}
    (ν : GHThreads R) (n : ℕ) : (ν.1 n, ν.1 (n + 1)) ∈ R n := ν.2 n

/-- Backward-and-forward thread extension: if every `R n` is a correspondence, then for every
`n : ℕ` and `y : X n` there exists a thread `ν : GHThreads R` with `ν.1 n = y`. -/
theorem exists_apply_eq {X : ℕ → Type u} {R : ∀ n : ℕ, Set (X n × X (n + 1))}
    (hR : ∀ n : ℕ, Metric.IsCorrespondence (R n)) (n : ℕ) (y : X n) :
    ∃ ν : GHThreads R, ν.1 n = y := by
  induction n generalizing X R with
  | zero => exact ⟨⟨forwardSeq hR y, forwardSeq_rel hR y⟩, rfl⟩
  | succ n ih =>
    obtain ⟨ν', hν'⟩ := ih (X := fun k ↦ X (k + 1)) (R := fun k ↦ R (k + 1))
      (fun k ↦ hR (k + 1)) y
    obtain ⟨x₀, hx₀⟩ := (hR 0).exists_left (ν'.1 0)
    exact ⟨⟨fun | 0 => x₀ | k + 1 => ν'.1 k, fun | 0 => hx₀ | k + 1 => ν'.2 k⟩, hν'⟩

/-- If `X 0` is nonempty and every `R n` is a correspondence, then `GHThreads R` is nonempty. -/
theorem nonempty {X : ℕ → Type u} [Nonempty (X 0)] {R : ∀ n : ℕ, Set (X n × X (n + 1))}
    (hR : ∀ n : ℕ, Metric.IsCorrespondence (R n)) : Nonempty (GHThreads R) :=
  let ⟨ν, _⟩ := exists_apply_eq hR 0 (Classical.arbitrary (X 0)); ⟨ν⟩

end Extension

private lemma ofReal_one_half_pow (k : ℕ) :
    ENNReal.ofReal (((1 : ℝ) / 2) ^ k) = ((1 : ℝ≥0∞) / 2) ^ k := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Limit pseudodistance $\lim_{k \to \infty} d_{X_k}(\nu_k, \nu'_k)$ between two threads. -/
@[expose] def limDist {X : ℕ → Type u} [∀ n, Dist (X n)] {R : ∀ n : ℕ, Set (X n × X (n + 1))}
    (ν ν' : GHThreads R) : ℝ := limUnder atTop (fun k ↦ dist (ν.1 k) (ν'.1 k))

/-- Definitional unfolding of `GromovHausdorff.GHThreads.limDist`. -/
theorem limDist_def {X : ℕ → Type u} [∀ n, Dist (X n)] {R : ∀ n : ℕ, Set (X n × X (n + 1))}
    (ν ν' : GHThreads R) : limDist ν ν' = limUnder atTop (fun k ↦ dist (ν.1 k) (ν'.1 k)) := rfl

section PseudoMetric

variable {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)] {R : ∀ n : ℕ, Set (X n × X (n + 1))}

private lemma dist_dist_succ_le
    (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n)
    (ν ν' : GHThreads R) (k : ℕ) :
    dist (dist (ν.1 k) (ν'.1 k)) (dist (ν.1 (k + 1)) (ν'.1 (k + 1))) ≤
      1 * ((1 : ℝ) / 2) ^ k := by
  rw [one_mul, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist, ofReal_one_half_pow]
  exact (Metric.edist_dist_le_edistortion (ν.2 k) (ν'.2 k)).trans (hdis k)

/-- Under `edistortion (R n) ≤ (1 / 2) ^ n`, `k ↦ dist (ν.1 k) (ν'.1 k)` is Cauchy in `ℝ`. -/
theorem cauchySeq_dist (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n)
    (ν ν' : GHThreads R) : CauchySeq (fun k ↦ dist (ν.1 k) (ν'.1 k)) :=
  cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (dist_dist_succ_le hdis ν ν')

/-- Under `edistortion (R n) ≤ (1 / 2) ^ n`, `k ↦ dist (ν.1 k) (ν'.1 k)` converges to
`GHThreads.limDist ν ν'`. -/
theorem tendsto_dist (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n)
    (ν ν' : GHThreads R) :
    Tendsto (fun k ↦ dist (ν.1 k) (ν'.1 k)) atTop (𝓝 (limDist ν ν')) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_dist hdis ν ν')
  rwa [limDist_def, ha.limUnder_eq]

/-- Exponential tail bound: for all `n : ℕ`,
`|dist (ν.1 n) (ν'.1 n) - limDist ν ν'| ≤ 2 * (1 / 2) ^ n`. -/
theorem abs_dist_sub_limDist_le (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n)
    (ν ν' : GHThreads R) (n : ℕ) :
    |dist (ν.1 n) (ν'.1 n) - limDist ν ν'| ≤ 2 * ((1 : ℝ) / 2) ^ n := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 2) 1 (by norm_num)
    (dist_dist_succ_le hdis ν ν') (tendsto_dist hdis ν ν') n
  rw [Real.dist_eq] at h; exact h.trans_eq (by ring)

/-- For `n ≥ 1`, `|dist (ν.1 n) (ν'.1 n) - limDist ν ν'| ≤ (1 / 2) ^ (n - 1)`. -/
theorem abs_dist_sub_limDist_le_pow_sub_one
    (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n)
    (ν ν' : GHThreads R) {n : ℕ} (hn : 1 ≤ n) :
    |dist (ν.1 n) (ν'.1 n) - limDist ν ν'| ≤ ((1 : ℝ) / 2) ^ (n - 1) := by
  refine (abs_dist_sub_limDist_le hdis ν ν' n).trans_eq ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, pow_add, pow_one]; ring

/-- Limit pseudometric space structure on `GHThreads R` under
`∀ n, Metric.edistortion (R n) ≤ (1 / 2) ^ n`. -/
@[expose, instance_reducible]
def pseudoMetricSpace (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n) :
    PseudoMetricSpace (GHThreads R) where
  dist := limDist
  dist_self ν := by
    have h0 : Tendsto (fun k : ℕ ↦ dist (ν.1 k) (ν.1 k)) atTop (𝓝 0) := by
      simp only [dist_self]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_dist hdis ν ν) h0
  dist_comm ν ν' := by simp only [limDist_def, dist_comm]
  dist_triangle ν₁ ν₂ ν₃ :=
    le_of_tendsto_of_tendsto (tendsto_dist hdis ν₁ ν₃)
      ((tendsto_dist hdis ν₁ ν₂).add (tendsto_dist hdis ν₂ ν₃))
      (Eventually.of_forall fun k ↦ dist_triangle (ν₁.1 k) (ν₂.1 k) (ν₃.1 k))

/-- Metric separation quotient `(GHThreads R) / {limDist = 0}` associated to `hdis`. -/
@[expose] def Quotient (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n) :
    Type u :=
  @SeparationQuotient (GHThreads R) (pseudoMetricSpace hdis).toUniformSpace.toTopologicalSpace

/-- Definitional unfolding of `GromovHausdorff.GHThreads.Quotient`. -/
theorem Quotient_def (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n) :
    Quotient hdis = @SeparationQuotient (GHThreads R)
      (pseudoMetricSpace hdis).toUniformSpace.toTopologicalSpace := rfl

/-- Metric space structure on `GHThreads.Quotient hdis`. -/
instance Quotient.instMetricSpace
    (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n) :
    MetricSpace (Quotient hdis) :=
  let _ : PseudoMetricSpace (GHThreads R) := pseudoMetricSpace hdis
  SeparationQuotient.instMetricSpace

/-- If `X 0` is nonempty and every `R n` is a correspondence, `GHThreads.Quotient hdis` is
nonempty. -/
theorem Quotient.nonempty [Nonempty (X 0)] (hR : ∀ n : ℕ, Metric.IsCorrespondence (R n))
    (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n) :
    Nonempty (Quotient hdis) :=
  let _ : PseudoMetricSpace (GHThreads R) := pseudoMetricSpace hdis
  let ⟨ν⟩ := GHThreads.nonempty hR; ⟨SeparationQuotient.mk ν⟩

end PseudoMetric

section MetricLimit

variable {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {R : ∀ n : ℕ, Set (X n × X (n + 1))}

/-- Quantitative Gromov–Hausdorff rate bound:
`Metric.correspondenceEGHDist (GHThreads.Quotient hdis) (X n) ≤ (1 / 2)^n`
for every `n : ℕ`. -/
theorem correspondenceEGHDist_quotient_le (hR : ∀ n : ℕ, Metric.IsCorrespondence (R n))
    (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n) (n : ℕ) :
    Metric.correspondenceEGHDist (Quotient hdis) (X n) ≤ ((1 : ℝ≥0∞) / 2) ^ n := by
  let _ : PseudoMetricSpace (GHThreads R) := pseudoMetricSpace hdis
  let C : Set (Quotient hdis × X n) :=
    Set.range fun ν : GHThreads R ↦ (SeparationQuotient.mk ν, ν.1 n)
  have hC : Metric.IsCorrespondence C :=
    ⟨SeparationQuotient.surjective_mk.forall.mpr fun ν ↦ ⟨ν.1 n, ⟨ν, rfl⟩⟩,
     fun y ↦ let ⟨ν, hν⟩ := exists_apply_eq hR n y
       ⟨SeparationQuotient.mk ν, ⟨ν, Prod.ext rfl hν⟩⟩⟩
  have hedis : Metric.edistortion C ≤ 2 * ((1 : ℝ≥0∞) / 2) ^ n := by
    rw [Metric.edistortion_le_iff]; rintro _ ⟨ν, rfl⟩ _ ⟨ν', rfl⟩
    change edist (dist (SeparationQuotient.mk ν) (SeparationQuotient.mk ν'))
      (dist (ν.1 n) (ν'.1 n)) ≤ _
    rw [SeparationQuotient.dist_mk, edist_dist, Real.dist_eq, abs_sub_comm]
    exact (ENNReal.ofReal_le_ofReal (abs_dist_sub_limDist_le hdis ν ν' n)).trans_eq
      (by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ofReal_one_half_pow])
  rw [Metric.correspondenceEGHDist_def]
  exact (ENNReal.div_le_div_right ((iInf₂_le C hC).trans hedis) 2).trans_eq
    (by rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top])

/-- Isometry class in `GHClass.{u}` represented by `GHThreads.Quotient hdis`. -/
@[expose] def Quotient.toGHClass [Nonempty (X 0)]
    (hR : ∀ n : ℕ, Metric.IsCorrespondence (R n))
    (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n) : GHClass.{u} :=
  @GHClass.mk (Quotient hdis) inferInstance (Quotient.nonempty hR hdis)

/-- Definitional unfolding of `GromovHausdorff.GHThreads.Quotient.toGHClass`. -/
theorem Quotient.toGHClass_def [Nonempty (X 0)] (hR : ∀ n : ℕ, Metric.IsCorrespondence (R n))
    (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n) :
    Quotient.toGHClass hR hdis =
      @GHClass.mk (Quotient hdis) inferInstance (Quotient.nonempty hR hdis) := rfl

/-- `n ↦ GHClass.mk (X n)` converges in `GHClass.{u}` to `GHThreads.Quotient.toGHClass hR hdis`. -/
theorem tendsto_mk_toGHClass [∀ n, Nonempty (X n)] (hR : ∀ n : ℕ, Metric.IsCorrespondence (R n))
    (hdis : ∀ n : ℕ, Metric.edistortion (R n) ≤ ((1 : ℝ≥0∞) / 2) ^ n) :
    Tendsto (fun n ↦ GHClass.mk (X n)) atTop (𝓝 (Quotient.toGHClass hR hdis)) := by
  refine EMetric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hpow : Tendsto (fun n : ℕ ↦ ((1 : ℝ≥0∞) / 2) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hpow).2 ε hε).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩; rw [edist_comm, Quotient.toGHClass_def]
  exact (correspondenceEGHDist_quotient_le hR hdis n).trans_lt (hN n hn)

end MetricLimit

end GHThreads

/-! ### Completeness of `GHClass`, Finite-Distance Clouds, and the Bounded Subclass -/

namespace GHClass

private lemma one_half_pos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / 2 :=
  ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top

private lemma one_half_pow_succ_mul_two (n : ℕ) :
    ((1 : ℝ≥0∞) / 2) ^ (n + 1) * 2 = ((1 : ℝ≥0∞) / 2) ^ n := by
  rw [pow_succ, mul_assoc, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- `GHClass.{u}` is complete with respect to its generalized pseudometric uniformity. -/
instance instCompleteSpace : CompleteSpace GHClass.{u} := by
  refine EMetric.complete_of_convergent_controlled_sequences
    (fun n ↦ ((1 : ℝ≥0∞) / 2) ^ (n + 1)) (fun n ↦ ENNReal.pow_pos one_half_pos (n + 1))
    fun u_seq hu ↦ ?_
  let X : ℕ → Type u := fun n ↦ (u_seq n).Rep
  have hex : ∀ n : ℕ, ∃ R : Set (X n × X (n + 1)),
      Metric.IsCorrespondence R ∧ Metric.edistortion R ≤ ((1 : ℝ≥0∞) / 2) ^ n := fun n ↦ by
    have hstep := hu n n (n + 1) le_rfl (Nat.le_succ n)
    rw [← mk_rep (u_seq n), ← mk_rep (u_seq (n + 1)), edist_mk,
      Metric.correspondenceEGHDist_def,
      ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      one_half_pow_succ_mul_two] at hstep
    obtain ⟨R, hRlt⟩ := iInf_lt_iff.mp hstep; obtain ⟨hR, hdis⟩ := iInf_lt_iff.mp hRlt
    exact ⟨R, hR, hdis.le⟩
  choose R hR hdis using hex
  exact ⟨GHThreads.Quotient.toGHClass hR hdis, by
    simpa only [X, mk_rep] using GHThreads.tendsto_mk_toGHClass hR hdis⟩

/-- Every Cauchy sequence in `GHClass.{u}` converges in `GHClass.{u}`. -/
theorem exists_tendsto_of_cauchySeq {u_seq : ℕ → GHClass.{u}} (hu : CauchySeq u_seq) :
    ∃ p : GHClass.{u}, Tendsto u_seq atTop (𝓝 p) := cauchySeq_tendsto_of_complete hu

end GHClass

namespace GHClassCloud

/-- Every finite-distance cloud `C : GHClassCloud.{u}` is a complete pseudometric space. -/
instance instCompleteSpace (C : GHClassCloud.{u}) : CompleteSpace C :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_coe C).isComplete

/-- Every Cauchy sequence inside a finite-distance cloud `C : GHClassCloud.{u}` converges in `C`. -/
theorem exists_tendsto_of_cauchySeq {C : GHClassCloud.{u}} {u_seq : ℕ → C} (hu : CauchySeq u_seq) :
    ∃ p : C, Tendsto u_seq atTop (𝓝 p) :=
  cauchySeq_tendsto_of_complete hu

end GHClassCloud

namespace GHClass

/-- The bounded subclass `{p : GHClass.{u} | p.IsBounded}` is closed in `GHClass.{u}`. -/
theorem isClosed_isBounded : IsClosed {p : GHClass.{u} | p.IsBounded} :=
  GHClassCloud.coe_of_pt ▸ GHClassCloud.isClosed_coe (GHClassCloud.of pt)

/-- Finite pseudometric space structure on `{p : GHClass.{u} // p.IsBounded}` induced by `edist`. -/
instance instPseudoMetricSpaceIsBounded :
    PseudoMetricSpace {p : GHClass.{u} // p.IsBounded} :=
  PseudoEMetricSpace.toPseudoMetricSpace fun a b ↦ edist_ne_top_of_isBounded a.2 b.2

/-- The bounded subclass `{p : GHClass.{u} // p.IsBounded}` is a complete pseudometric space. -/
instance instCompleteSpaceIsBounded : CompleteSpace {p : GHClass.{u} // p.IsBounded} :=
  completeSpace_coe_iff_isComplete.mpr isClosed_isBounded.isComplete

/-! ### Cardinality Invariant, Proper-Class Theorem, and Set-Sized Cardinal Strata -/

/-- Cardinality invariant `|X|` of an isometry class `p : GHClass.{u}` in `Cardinal.{u}`. -/
@[expose] def card (p : GHClass.{u}) : Cardinal.{u} :=
  Quotient.lift (fun A : Metric.NonemptyMetricSpace.{u} ↦ Cardinal.mk A.Carrier)
    (by rintro _ _ ⟨e⟩; exact Cardinal.mk_congr e.toEquiv) p

/-- Definitional unfolding of `GromovHausdorff.GHClass.card`. -/
theorem card_def (p : GHClass.{u}) :
    p.card = Quotient.lift (fun A : Metric.NonemptyMetricSpace.{u} ↦ Cardinal.mk A.Carrier)
      (by rintro _ _ ⟨e⟩; exact Cardinal.mk_congr e.toEquiv) p := rfl

/-- The cardinality of `GHClass.mk X` is `Cardinal.mk X`. -/
@[simp, grind =] theorem card_mk (X : Type u) [MetricSpace X] [Nonempty X] :
    (mk X).card = Cardinal.mk X := rfl

/-- The cardinality of the canonical representative `p.Rep` equals `p.card`. -/
@[simp, grind =] theorem card_rep (p : GHClass.{u}) : Cardinal.mk p.Rep = p.card := by
  rw [← card_mk p.Rep, mk_rep]

/-- Every element of `GHClass.{u}` has cardinality at least `1`. -/
theorem one_le_card (p : GHClass.{u}) : 1 ≤ p.card := by
  induction p using GHClass.ind with
  | h X => exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero X)

/-- Every element of `GHClass.{u}` has strictly positive cardinality. -/
theorem card_pos (p : GHClass.{u}) : 0 < p.card := zero_lt_one.trans_le p.one_le_card

/-- The one-point class `GHClass.pt` has cardinality `1`. -/
@[simp, grind =] theorem card_pt : (pt : GHClass.{u}).card = 1 := by
  rw [pt_def, card_mk]; exact Cardinal.mk_eq_one (ULift.{u} PUnit)

/-- Scaling by `c > 0` preserves `GHClass.card`. -/
@[simp, grind =] theorem card_scale_of_pos {c : ℝ} (hc : 0 < c) (p : GHClass.{u}) :
    (p.scale c).card = p.card := by
  rw [← mk_rep p, scale_mk_of_pos hc, card_mk, card_mk]
  exact Cardinal.mk_congr (Metric.ScaledMetric.equivVal _ _)

/-- Nonpositive scaling collapses any class to `GHClass.pt` of cardinality `1`. -/
theorem card_scale_of_nonpos {c : ℝ} (hc : c ≤ 0) (p : GHClass.{u}) : (p.scale c).card = 1 := by
  rw [scale_of_nonpos hc, card_pt]

@[instance_reducible]
private def discreteZeroOneMetricSpace (α : Type u) [DecidableEq α] : MetricSpace α where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by simp [eq_comm]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  eq_of_dist_eq_zero {x y} h := by by_contra hne; simp [hne] at h

/-- Every nonzero cardinal `κ ≥ 1` in `Cardinal.{u}` is realized as `p.card` for some class
`p : GHClass.{u}` (via the discrete `{0, 1}`-metric on `κ.out`). -/
theorem exists_card_eq {κ : Cardinal.{u}} (hκ : 1 ≤ κ) : ∃ p : GHClass.{u}, p.card = κ := by
  classical
  have hne : Nonempty κ.out :=
    Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_out]; exact (zero_lt_one.trans_le hκ).ne')
  let _ : MetricSpace κ.out := discreteZeroOneMetricSpace κ.out
  exact ⟨@mk κ.out inferInstance hne, Cardinal.mk_out κ⟩

/-- Proper-class theorem: `GHClass.{u}` is not `Small.{u}`. -/
theorem not_small : ¬ Small.{u} GHClass.{u} := by
  intro hsmall; let _ : Small.{u} GHClass.{u} := hsmall
  let f : Option (Shrink.{u} GHClass.{u}) → Cardinal.{u}
    | none => 0
    | some x => ((equivShrink GHClass.{u}).symm x).card
  have hf : Function.Surjective f := fun κ ↦ by
    rcases eq_or_ne κ 0 with rfl | hκ
    · exact ⟨none, rfl⟩
    · obtain ⟨p, hp⟩ := exists_card_eq (Cardinal.one_le_iff_ne_zero.mpr hκ)
      refine ⟨some (equivShrink GHClass.{u} p), ?_⟩
      dsimp only [f]; rw [Equiv.symm_apply_apply, hp]
  exact not_small_cardinal.{u, 0} (small_of_surjective hf)

/-- Cardinal stratum $\mathcal{GH}_{\le \kappa} = \{p \in \mathcal{GH} \mid |p| \le \kappa\}$. -/
@[expose] def cardinalStratum (κ : Cardinal.{u}) : Set GHClass.{u} :=
  {p : GHClass.{u} | p.card ≤ κ}

/-- Definitional unfolding of `GromovHausdorff.GHClass.cardinalStratum`. -/
theorem cardinalStratum_def (κ : Cardinal.{u}) :
    cardinalStratum κ = {p : GHClass.{u} | p.card ≤ κ} := rfl

/-- Membership characterization for `GHClass.cardinalStratum`: `p ∈ cardinalStratum κ` iff
`p.card ≤ κ`. -/
@[simp, grind =] theorem mem_cardinalStratum_iff {κ : Cardinal.{u}} {p : GHClass.{u}} :
    p ∈ cardinalStratum κ ↔ p.card ≤ κ := Iff.rfl

/-- Monotonicity of cardinal strata: `μ ≤ κ` implies `cardinalStratum μ ⊆ cardinalStratum κ`. -/
theorem cardinalStratum_mono {μ κ : Cardinal.{u}} (h : μ ≤ κ) :
    cardinalStratum μ ⊆ cardinalStratum κ := fun _ hp ↦ hp.trans h

/-- Set-filtering theorem: for every `κ : Cardinal.{u}`, `GHClass.cardinalStratum κ` is
`Small.{u}`. -/
instance instSmallCardinalStratum (κ : Cardinal.{u}) : Small.{u} (cardinalStratum κ) := by
  let Model : Type u := Σ (S : {s : Set κ.out // s.Nonempty}), MetricSpace S.1
  let Φ : Model → cardinalStratum κ := fun ⟨⟨s, hs⟩, m⟩ ↦
    ⟨@mk s m hs.to_subtype, (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq
      (Cardinal.mk_out κ)⟩
  refine small_of_surjective (f := Φ) fun ⟨p, hp⟩ ↦ ?_
  have hle : Cardinal.mk p.Rep ≤ Cardinal.mk κ.out := by rw [card_rep, Cardinal.mk_out]; exact hp
  obtain ⟨ι⟩ := (Cardinal.le_def p.Rep κ.out).mp hle
  let s : Set κ.out := Set.range ι; have hs : s.Nonempty := Set.range_nonempty ι
  let e : p.Rep ≃ s := Equiv.ofInjective ι ι.injective
  let m : MetricSpace s := MetricSpace.induced e.symm e.symm.injective inferInstance
  have he : Nonempty (@IsometryEquiv s p.Rep m.toPseudoMetricSpace.toPseudoEMetricSpace _) :=
    ⟨@IsometryEquiv.mk s p.Rep m.toPseudoMetricSpace.toPseudoEMetricSpace _ e.symm
      (MetricSpace.isometry_induced e.symm e.symm.injective)⟩
  refine ⟨⟨⟨s, hs⟩, m⟩, Subtype.ext ?_⟩
  change @mk s m hs.to_subtype = p; rw [← mk_rep p]
  exact (@mk_eq_mk_iff s p.Rep m hs.to_subtype _ _).mpr he

end GHClass

/-! ### Explicit `Type u` Stratum Carrier `GHStratum` and Subspace Compatibility -/

/-- Genuine `Type u` carrier for the cardinal stratum $\mathcal{GH}_{\le \kappa}$, defined via
`Shrink.{u} (GHClass.cardinalStratum κ)`. -/
@[expose] def GHStratum (κ : Cardinal.{u}) : Type u := Shrink.{u} (GHClass.cardinalStratum κ)

namespace GHStratum

/-- Generalized pseudometric (`PseudoEMetricSpace`) structure on `GHStratum κ` induced from
`GHClass.cardinalStratum κ` along `(equivShrink _).symm`. -/
instance instPseudoEMetricSpace (κ : Cardinal.{u}) : PseudoEMetricSpace (GHStratum κ) :=
  PseudoEMetricSpace.induced (equivShrink (GHClass.cardinalStratum κ)).symm inferInstance

/-- Canonical surjective isometry `GHStratum κ ≃ᵢ GHClass.cardinalStratum κ`. -/
@[expose] def isometryEquivCardinalStratum (κ : Cardinal.{u}) :
    GHStratum κ ≃ᵢ GHClass.cardinalStratum κ :=
  ⟨(equivShrink (GHClass.cardinalStratum κ)).symm, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `GromovHausdorff.GHStratum.isometryEquivCardinalStratum`. -/
theorem isometryEquivCardinalStratum_def (κ : Cardinal.{u}) :
    isometryEquivCardinalStratum κ =
      ⟨(equivShrink (GHClass.cardinalStratum κ)).symm, fun _ _ ↦ rfl⟩ := rfl

/-- Canonical inclusion `GHStratum κ → GHClass.{u}` landing onto `GHClass.cardinalStratum κ`. -/
@[expose] def toGHClass (κ : Cardinal.{u}) (x : GHStratum κ) : GHClass.{u} :=
  (isometryEquivCardinalStratum κ x).1

/-- Definitional unfolding of `GromovHausdorff.GHStratum.toGHClass`. -/
theorem toGHClass_def (κ : Cardinal.{u}) (x : GHStratum κ) :
    toGHClass κ x = (isometryEquivCardinalStratum κ x).1 := rfl

/-- Coercion of `isometryEquivCardinalStratum κ x` to `GHClass.{u}` equals `toGHClass κ x`. -/
@[simp, grind =] theorem coe_isometryEquivCardinalStratum (κ : Cardinal.{u}) (x : GHStratum κ) :
    ((isometryEquivCardinalStratum κ x : GHClass.cardinalStratum κ) : GHClass.{u}) =
      toGHClass κ x := rfl

/-- Every point in the image of `GHStratum.toGHClass κ` belongs to `GHClass.cardinalStratum κ`. -/
theorem toGHClass_mem_cardinalStratum (κ : Cardinal.{u}) (x : GHStratum κ) :
    toGHClass κ x ∈ GHClass.cardinalStratum κ := (isometryEquivCardinalStratum κ x).2

/-- Every class in the image of `GHStratum.toGHClass κ` has cardinality at most `κ`. -/
theorem card_toGHClass_le (κ : Cardinal.{u}) (x : GHStratum κ) :
    (toGHClass κ x).card ≤ κ := toGHClass_mem_cardinalStratum κ x

/-- `GHStratum.toGHClass κ` is injective. -/
theorem toGHClass_injective (κ : Cardinal.{u}) : Function.Injective (toGHClass κ) :=
  Subtype.val_injective.comp (isometryEquivCardinalStratum κ).injective

/-- `GHStratum.toGHClass κ : GHStratum κ → GHClass.{u}` is an isometric embedding. -/
theorem isometry_toGHClass (κ : Cardinal.{u}) : Isometry (toGHClass κ) :=
  fun x y ↦ (isometryEquivCardinalStratum κ).edist_eq x y

/-- The range of `GHStratum.toGHClass κ` is precisely `GHClass.cardinalStratum κ`. -/
@[simp, grind =] theorem range_toGHClass (κ : Cardinal.{u}) :
    Set.range (toGHClass κ) = GHClass.cardinalStratum κ := by
  ext p; simp only [Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ toGHClass_mem_cardinalStratum κ x, fun hp ↦ ?_⟩
  exact ⟨(isometryEquivCardinalStratum κ).symm ⟨p, hp⟩, by
    rw [toGHClass_def, IsometryEquiv.apply_symm_apply]⟩

/-- Transition map `GHStratum μ → GHStratum κ` for `μ ≤ κ`. -/
@[expose] def castLe {μ κ : Cardinal.{u}} (h : μ ≤ κ) (x : GHStratum μ) : GHStratum κ :=
  (isometryEquivCardinalStratum κ).symm ⟨toGHClass μ x,
    GHClass.cardinalStratum_mono h (toGHClass_mem_cardinalStratum μ x)⟩

/-- Definitional unfolding of `GromovHausdorff.GHStratum.castLe`. -/
theorem castLe_def {μ κ : Cardinal.{u}} (h : μ ≤ κ) (x : GHStratum μ) :
    castLe h x = (isometryEquivCardinalStratum κ).symm ⟨toGHClass μ x,
      GHClass.cardinalStratum_mono h (toGHClass_mem_cardinalStratum μ x)⟩ := rfl

/-- Applying `toGHClass κ` after `castLe h` recovers `toGHClass μ`. -/
@[simp, grind =] theorem toGHClass_castLe {μ κ : Cardinal.{u}} (h : μ ≤ κ) (x : GHStratum μ) :
    toGHClass κ (castLe h x) = toGHClass μ x := by
  rw [castLe_def, toGHClass_def, IsometryEquiv.apply_symm_apply]

/-- For `μ ≤ κ`, `GHStratum.castLe h : GHStratum μ → GHStratum κ` is an isometry. -/
theorem isometry_castLe {μ κ : Cardinal.{u}} (h : μ ≤ κ) : Isometry (castLe h) := fun x y ↦ by
  rw [← (isometry_toGHClass κ).edist_eq, toGHClass_castLe, toGHClass_castLe,
    (isometry_toGHClass μ).edist_eq]

/-- Subspace topology compatibility: for `μ ≤ κ`, `GHStratum.castLe h` is topologically inducing. -/
theorem isInducing_castLe {μ κ : Cardinal.{u}} (h : μ ≤ κ) : Topology.IsInducing (castLe h) :=
  (isometry_castLe h).isUniformInducing.isInducing

/-- Corestriction lift of `F : T → GHClass.{u}` with `∀ t, (F t).card ≤ κ` to `GHStratum κ`. -/
@[expose] def lift {T : Type*} (F : T → GHClass.{u}) {κ : Cardinal.{u}}
    (hF : ∀ t : T, (F t).card ≤ κ) (t : T) : GHStratum κ :=
  (isometryEquivCardinalStratum κ).symm ⟨F t, hF t⟩

/-- Definitional unfolding of `GromovHausdorff.GHStratum.lift`. -/
theorem lift_def {T : Type*} (F : T → GHClass.{u}) {κ : Cardinal.{u}}
    (hF : ∀ t : T, (F t).card ≤ κ) (t : T) :
    lift F hF t = (isometryEquivCardinalStratum κ).symm ⟨F t, hF t⟩ := rfl

/-- Composing `lift F hF` with `toGHClass κ` pointwise recovers `F t`. -/
@[simp, grind =] theorem toGHClass_lift {T : Type*} (F : T → GHClass.{u}) {κ : Cardinal.{u}}
    (hF : ∀ t : T, (F t).card ≤ κ) (t : T) : toGHClass κ (lift F hF t) = F t := by
  rw [lift_def, toGHClass_def, IsometryEquiv.apply_symm_apply]

/-- Composing `lift F hF` with `toGHClass κ` recovers `F`. -/
@[simp] theorem toGHClass_comp_lift {T : Type*} (F : T → GHClass.{u}) {κ : Cardinal.{u}}
    (hF : ∀ t : T, (F t).card ≤ κ) : toGHClass κ ∘ lift F hF = F :=
  funext (toGHClass_lift F hF)

/-- Corestriction continuity equivalence: `GHStratum.lift F hF` is continuous iff `F` is. -/
theorem continuous_lift_iff {T : Type*} [TopologicalSpace T] {F : T → GHClass.{u}}
    {κ : Cardinal.{u}} (hF : ∀ t : T, (F t).card ≤ κ) :
    Continuous (lift F hF) ↔ Continuous F := by
  rw [(isometry_toGHClass κ).isUniformInducing.isInducing.continuous_iff, toGHClass_comp_lift]

/-- Independence of cardinal bound for corestricted continuity into `GHStratum`. -/
theorem continuous_lift_iff_continuous_lift {T : Type*} [TopologicalSpace T] {F : T → GHClass.{u}}
    {μ κ : Cardinal.{u}} (hμ : ∀ t : T, (F t).card ≤ μ) (hκ : ∀ t : T, (F t).card ≤ κ) :
    Continuous (lift F hμ) ↔ Continuous (lift F hκ) :=
  (continuous_lift_iff hμ).trans (continuous_lift_iff hκ).symm

end GHStratum

namespace GHClass

/-- Automatic factorization: every map `F : T → GHClass.{u}` from `T : Type u` lands inside
`GHClass.cardinalStratum κ` for some nonzero cardinal `κ ≥ 1`. -/
theorem exists_cardinalStratum_range_subset {T : Type u} (F : T → GHClass.{u}) :
    ∃ κ : Cardinal.{u}, 1 ≤ κ ∧ Set.range F ⊆ cardinalStratum κ := by
  refine ⟨max 1 (Cardinal.sum fun t : T ↦ (F t).card), le_max_left _ _, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (Cardinal.le_sum (fun s : T ↦ (F s).card) t).trans (le_max_right _ _)

/-- Open-ball preimage characterization of continuity into `GHClass.{u}`: `F : T → GHClass.{u}` is
continuous iff `{t : T | edist (F t) (F t₀) < ε}` is open for every `t₀ : T` and `ε > 0`. -/
theorem continuous_iff_forall_eball_isOpen {T : Type v} [TopologicalSpace T]
    {F : T → GHClass.{u}} :
    Continuous F ↔ ∀ (t₀ : T) (ε : ℝ≥0∞), 0 < ε → IsOpen {t : T | edist (F t) (F t₀) < ε} := by
  refine ⟨fun hF t₀ ε _ ↦ Metric.isOpen_eball.preimage hF, fun hball ↦ continuous_def.mpr ?_⟩
  intro U hU; rw [isOpen_iff_forall_mem_open]; intro t₀ ht₀
  obtain ⟨ε, hε, hsub⟩ := EMetric.isOpen_iff.mp hU (F t₀) ht₀
  exact ⟨{t : T | edist (F t) (F t₀) < ε}, fun t ht ↦ hsub ht, hball t₀ ε hε, by simp [hε]⟩

/-- For `T : Type u`, `F : T → GHClass.{u}` is continuous iff it lifts continuously into
`GHStratum κ` for some `κ : Cardinal.{u}`. -/
theorem continuous_iff_exists_stratum_lift {T : Type u} [TopologicalSpace T]
    {F : T → GHClass.{u}} :
    Continuous F ↔
      ∃ (κ : Cardinal.{u}) (hF : ∀ t : T, (F t).card ≤ κ), Continuous (GHStratum.lift F hF) := by
  refine ⟨fun hcont ↦ ?_, fun ⟨κ, hF, hlift⟩ ↦ (GHStratum.continuous_lift_iff hF).mp hlift⟩
  obtain ⟨κ, -, hsub⟩ := exists_cardinalStratum_range_subset F
  have hF : ∀ t : T, (F t).card ≤ κ := fun t ↦ hsub (Set.mem_range_self t)
  exact ⟨κ, hF, (GHStratum.continuous_lift_iff hF).mpr hcont⟩

end GHClass

/-! ### Convex-Combination Correspondence Curves and Intrinsicness -/

/-- Wrapper carrier around `R : Set (X × Y)` carrying, at parameter `t ∈ [0, 1]`, the
convex-combination pseudometric `d_t(p, q) = (1 - t) * dist p.1.1 q.1.1 + t * dist p.1.2 q.1.2`. -/
@[ext]
structure CorrespondenceInterpolant {X Y : Type u} (R : Set (X × Y))
    (t : Set.Icc (0 : ℝ) 1) : Type u where
  /-- Wrap an element of `R` in `CorrespondenceInterpolant R t`. -/
  ofVal ::
  /-- Underlying element of `R`. -/
  val : R

namespace CorrespondenceInterpolant

section Basic

variable {X Y : Type u} {R : Set (X × Y)} {t : Set.Icc (0 : ℝ) 1}

/-- Extracting the underlying element of `ofVal p` recovers `p`. -/
@[simp] theorem val_ofVal (p : R) : (ofVal p : CorrespondenceInterpolant R t).val = p := rfl

/-- Rewrapping `u.val` recovers `u`. -/
@[simp, grind =] theorem ofVal_val (u : CorrespondenceInterpolant R t) : ofVal u.val = u := rfl

end Basic

section PseudoMetric

variable {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {R : Set (X × Y)} {t : Set.Icc (0 : ℝ) 1}

/-- Convex-combination pseudometric space structure on `CorrespondenceInterpolant R t`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (CorrespondenceInterpolant R t) where
  dist u v := (1 - t.1) * dist u.val.1.1 v.val.1.1 + t.1 * dist u.val.1.2 v.val.1.2
  dist_self u := by simp
  dist_comm u v := by simp [dist_comm]
  dist_triangle u v w := by
    have hX := mul_le_mul_of_nonneg_left
      (dist_triangle u.val.1.1 v.val.1.1 w.val.1.1) (sub_nonneg.mpr t.2.2)
    have hY := mul_le_mul_of_nonneg_left (dist_triangle u.val.1.2 v.val.1.2 w.val.1.2) t.2.1
    linarith

/-- Distance formula on `CorrespondenceInterpolant R t`. -/
theorem dist_eq (u v : CorrespondenceInterpolant R t) :
    dist u v = (1 - t.1) * dist u.val.1.1 v.val.1.1 + t.1 * dist u.val.1.2 v.val.1.2 := rfl

/-- Distance between `ofVal p` and `ofVal q` in `CorrespondenceInterpolant R t`. -/
@[simp, grind =] theorem dist_ofVal (p q : R) :
    dist (ofVal p : CorrespondenceInterpolant R t) (ofVal q) =
      (1 - t.1) * dist p.1.1 q.1.1 + t.1 * dist p.1.2 q.1.2 := rfl

end PseudoMetric

/-- If `X` is nonempty and `R` is a correspondence, `CorrespondenceInterpolant R t` is nonempty. -/
theorem nonempty {X Y : Type u} [Nonempty X] {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) (t : Set.Icc (0 : ℝ) 1) :
    Nonempty (CorrespondenceInterpolant R t) :=
  let ⟨y₀, hxy₀⟩ := hR.exists_right (Classical.arbitrary X); ⟨ofVal ⟨(_, y₀), hxy₀⟩⟩

end CorrespondenceInterpolant

section CorrespondenceCurve

variable {X Y : Type u} [MetricSpace X] [Nonempty X] [MetricSpace Y] {R : Set (X × Y)}

/-- Curve `[0, 1] → GHClass.{u}` sending `t` to the isometry class of the metric separation
quotient `SeparationQuotient (CorrespondenceInterpolant R t)`. -/
@[expose] def correspondenceCurve (hR : Metric.IsCorrespondence R) (t : Set.Icc (0 : ℝ) 1) :
    GHClass.{u} :=
  let _ : Nonempty (SeparationQuotient (CorrespondenceInterpolant R t)) :=
    let ⟨u⟩ := CorrespondenceInterpolant.nonempty hR t; ⟨SeparationQuotient.mk u⟩
  GHClass.mk (SeparationQuotient (CorrespondenceInterpolant R t))

/-- Definitional unfolding of `GromovHausdorff.correspondenceCurve`. -/
theorem correspondenceCurve_def (hR : Metric.IsCorrespondence R) (t : Set.Icc (0 : ℝ) 1) :
    correspondenceCurve hR t =
      (let _ : Nonempty (SeparationQuotient (CorrespondenceInterpolant R t)) :=
        let ⟨u⟩ := CorrespondenceInterpolant.nonempty hR t; ⟨SeparationQuotient.mk u⟩
      GHClass.mk (SeparationQuotient (CorrespondenceInterpolant R t))) := rfl

/-- At `t = 0`, `correspondenceCurve hR` equals `GHClass.mk X`. -/
@[simp, grind =] theorem correspondenceCurve_zero (hR : Metric.IsCorrespondence R) :
    correspondenceCurve hR 0 = GHClass.mk X := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let _ : Nonempty (SeparationQuotient (CorrespondenceInterpolant R t₀)) :=
    let ⟨u⟩ := CorrespondenceInterpolant.nonempty hR t₀; ⟨SeparationQuotient.mk u⟩
  rw [show (0 : Set.Icc (0 : ℝ) 1) = t₀ from rfl, correspondenceCurve_def, GHClass.mk_eq_mk_iff]
  let φ : SeparationQuotient (CorrespondenceInterpolant R t₀) → X :=
    SeparationQuotient.lift (fun u ↦ u.val.1.1) fun u v huv ↦ by
      have hd : dist u v = 0 := (Metric.inseparable_iff (x := u) (y := v)).mp huv
      simpa only [CorrespondenceInterpolant.dist_eq, t₀, sub_zero, one_mul, zero_mul, add_zero,
        dist_eq_zero] using hd
  have hφ_isom : Isometry φ :=
    Isometry.of_dist_eq <| SeparationQuotient.surjective_mk.forall₂.mpr fun u v ↦ by
      simp [φ, SeparationQuotient.dist_mk, CorrespondenceInterpolant.dist_eq, t₀]
  refine ⟨⟨⟨φ, fun x ↦ SeparationQuotient.mk ⟨⟨(x, (hR.exists_right x).choose),
      (hR.exists_right x).choose_spec⟩⟩, ?_, fun x ↦ by simp [φ]⟩, hφ_isom⟩⟩
  exact SeparationQuotient.surjective_mk.forall.mpr fun u ↦ by
    simp only [φ, SeparationQuotient.lift_mk, SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
    simp [CorrespondenceInterpolant.dist_eq, t₀]

/-- At `t = 1`, `correspondenceCurve hR` equals `GHClass.mk Y`. -/
@[simp, grind =] theorem correspondenceCurve_one [Nonempty Y] (hR : Metric.IsCorrespondence R) :
    correspondenceCurve hR 1 = GHClass.mk Y := by
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let _ : Nonempty (SeparationQuotient (CorrespondenceInterpolant R t₁)) :=
    let ⟨u⟩ := CorrespondenceInterpolant.nonempty hR t₁; ⟨SeparationQuotient.mk u⟩
  rw [show (1 : Set.Icc (0 : ℝ) 1) = t₁ from rfl, correspondenceCurve_def, GHClass.mk_eq_mk_iff]
  let ψ : SeparationQuotient (CorrespondenceInterpolant R t₁) → Y :=
    SeparationQuotient.lift (fun u ↦ u.val.1.2) fun u v huv ↦ by
      have hd : dist u v = 0 := (Metric.inseparable_iff (x := u) (y := v)).mp huv
      simpa only [CorrespondenceInterpolant.dist_eq, t₁, sub_self, zero_mul, one_mul, zero_add,
        dist_eq_zero] using hd
  have hψ_isom : Isometry ψ :=
    Isometry.of_dist_eq <| SeparationQuotient.surjective_mk.forall₂.mpr fun u v ↦ by
      simp [ψ, SeparationQuotient.dist_mk, CorrespondenceInterpolant.dist_eq, t₁]
  refine ⟨⟨⟨ψ, fun y ↦ SeparationQuotient.mk ⟨⟨((hR.exists_left y).choose, y),
      (hR.exists_left y).choose_spec⟩⟩, ?_, fun y ↦ by simp [ψ]⟩, hψ_isom⟩⟩
  exact SeparationQuotient.surjective_mk.forall.mpr fun u ↦ by
    simp only [ψ, SeparationQuotient.lift_mk, SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
    simp [CorrespondenceInterpolant.dist_eq, t₁]

/-- Every point on `correspondenceCurve hR` has cardinality at most `Cardinal.mk (X × Y)`. -/
theorem card_correspondenceCurve_le (hR : Metric.IsCorrespondence R) (t : Set.Icc (0 : ℝ) 1) :
    (correspondenceCurve hR t).card ≤ Cardinal.mk (X × Y) := by
  rw [correspondenceCurve_def, GHClass.card_mk]
  have hinj : Function.Injective (fun u : CorrespondenceInterpolant R t ↦ u.val.1) :=
    fun u v h ↦ CorrespondenceInterpolant.ext (Subtype.ext h)
  exact (Cardinal.mk_le_of_surjective SeparationQuotient.surjective_mk).trans
    (Cardinal.mk_le_of_injective hinj)

/-- Pairwise distance bound along `correspondenceCurve hR` for `s, t ∈ [0, 1]`. -/
theorem edist_correspondenceCurve_le (hR : Metric.IsCorrespondence R) (s t : Set.Icc (0 : ℝ) 1) :
    edist (correspondenceCurve hR s) (correspondenceCurve hR t) ≤
      ENNReal.ofReal |s.1 - t.1| * (Metric.edistortion R / 2) := by
  rw [correspondenceCurve_def, correspondenceCurve_def, GHClass.edist_mk,
    Metric.correspondenceEGHDist_def]
  let C : Set (SeparationQuotient (CorrespondenceInterpolant R s) ×
      SeparationQuotient (CorrespondenceInterpolant R t)) :=
    Set.range fun p : R ↦ (SeparationQuotient.mk ⟨p⟩, SeparationQuotient.mk ⟨p⟩)
  have hC : Metric.IsCorrespondence C :=
    ⟨SeparationQuotient.surjective_mk.forall.mpr fun u ↦
       ⟨SeparationQuotient.mk ⟨u.val⟩, u.val, rfl⟩,
     SeparationQuotient.surjective_mk.forall.mpr fun v ↦
       ⟨SeparationQuotient.mk ⟨v.val⟩, v.val, rfl⟩⟩
  have hedis : Metric.edistortion C ≤ ENNReal.ofReal |s.1 - t.1| * Metric.edistortion R := by
    rw [Metric.edistortion_le_iff]; rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    change edist (dist (SeparationQuotient.mk (⟨p⟩ : CorrespondenceInterpolant R s))
      (SeparationQuotient.mk ⟨q⟩))
      (dist (SeparationQuotient.mk (⟨p⟩ : CorrespondenceInterpolant R t))
      (SeparationQuotient.mk ⟨q⟩)) ≤ _
    rw [SeparationQuotient.dist_mk, SeparationQuotient.dist_mk,
      CorrespondenceInterpolant.dist_ofVal, CorrespondenceInterpolant.dist_ofVal, edist_dist,
      Real.dist_eq]
    have hdiff : ((1 - s.1) * dist p.1.1 q.1.1 + s.1 * dist p.1.2 q.1.2) -
        ((1 - t.1) * dist p.1.1 q.1.1 + t.1 * dist p.1.2 q.1.2) =
        -(s.1 - t.1) * (dist p.1.1 q.1.1 - dist p.1.2 q.1.2) := by ring
    rw [hdiff, abs_mul, abs_neg, ENNReal.ofReal_mul (abs_nonneg _)]; gcongr
    simpa only [edist_dist, Real.dist_eq] using Metric.edist_dist_le_edistortion p.2 q.2
  exact (ENNReal.div_le_div_right ((iInf₂_le C hC).trans hedis) 2).trans_eq
    (by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc])

/-- When `Metric.edistortion R ≠ ⊤`, `correspondenceCurve hR` is `(distortion R / 2)`-Lipschitz. -/
theorem lipschitzWith_correspondenceCurve (hR : Metric.IsCorrespondence R)
    (hfin : Metric.edistortion R ≠ ⊤) :
    LipschitzWith (Real.toNNReal (Metric.distortion R / 2)) (correspondenceCurve hR) := by
  intro s t; have hD : 0 ≤ Metric.distortion R := Metric.distortion_nonneg R
  change edist (correspondenceCurve hR s) (correspondenceCurve hR t) ≤
    ENNReal.ofReal (Metric.distortion R / 2) * edist s t
  rw [Subtype.edist_eq, edist_dist, Real.dist_eq, mul_comm, div_eq_mul_inv,
    ENNReal.ofReal_mul hD, Metric.ofReal_distortion hfin, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat, ← div_eq_mul_inv]
  exact edist_correspondenceCurve_le hR s t

/-- When `Metric.edistortion R ≠ ⊤`, `correspondenceCurve hR` is continuous on `[0, 1]`. -/
@[fun_prop] theorem continuous_correspondenceCurve (hR : Metric.IsCorrespondence R)
    (hfin : Metric.edistortion R ≠ ⊤) : Continuous (correspondenceCurve hR) :=
  (lipschitzWith_correspondenceCurve hR hfin).continuous

private lemma sum_fin_sub_real {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        f (Fin.last m).castSucc - f 0 := by
      simpa only [Fin.castSucc_zero, Fin.succ_castSucc] using ih (fun i ↦ f i.castSucc)
    rw [hsum, Fin.succ_last]; ring

/-- Subinterval variation bound for `correspondenceCurve hR`: for all `s, t ∈ [0, 1]`,
`eVariationOn (correspondenceCurve hR) (Set.Icc s t) ≤ ofReal |s - t| * (edistortion R / 2)`. -/
theorem eVariationOn_correspondenceCurve_Icc_le (hR : Metric.IsCorrespondence R)
    (s t : Set.Icc (0 : ℝ) 1) :
    eVariationOn (correspondenceCurve hR) (Set.Icc s t) ≤
      ENNReal.ofReal |s.1 - t.1| * (Metric.edistortion R / 2) := by
  rw [← curveLength_domRestrict, curveLength_eq_iSup_monotone]
  refine iSup₂_le fun m c ↦ ?_; rw [ediscreteChainLength_apply]
  have hterm : ∀ i : Fin m,
      edist (((Set.Icc s t).domRestrict (correspondenceCurve hR)) (c.1 i.castSucc))
        (((Set.Icc s t).domRestrict (correspondenceCurve hR)) (c.1 i.succ)) ≤
        ENNReal.ofReal ((c.1 i.succ).1.1 - (c.1 i.castSucc).1.1) *
          (Metric.edistortion R / 2) := fun i ↦ by
    have hle : (c.1 i.castSucc).1.1 ≤ (c.1 i.succ).1.1 := c.2 (Fin.castSucc_le_succ i)
    refine (edist_correspondenceCurve_le hR (c.1 i.castSucc).1 (c.1 i.succ).1).trans_eq ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (c.1 i.succ).1.1 - (c.1 i.castSucc).1.1 :=
    fun i _ ↦ sub_nonneg.mpr (c.2 (Fin.castSucc_le_succ i))
  have hsub : (c.1 (Fin.last m)).1.1 - (c.1 0).1.1 ≤ |s.1 - t.1| := by
    have h1 : (c.1 (Fin.last m)).1.1 - (c.1 0).1.1 ≤ t.1 - s.1 := by
      linarith [(show (c.1 (Fin.last m)).1.1 ≤ t.1 from (c.1 (Fin.last m)).2.2),
        (show s.1 ≤ (c.1 0).1.1 from (c.1 0).2.1)]
    rw [abs_sub_comm]; exact h1.trans (le_abs_self _)
  calc
    (∑ i : Fin m, edist (((Set.Icc s t).domRestrict (correspondenceCurve hR)) (c.1 i.castSucc))
        (((Set.Icc s t).domRestrict (correspondenceCurve hR)) (c.1 i.succ)))
      ≤ ∑ i : Fin m, ENNReal.ofReal ((c.1 i.succ).1.1 - (c.1 i.castSucc).1.1) *
          (Metric.edistortion R / 2) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin m, ENNReal.ofReal ((c.1 i.succ).1.1 - (c.1 i.castSucc).1.1)) *
          (Metric.edistortion R / 2) := (Finset.sum_mul _ _ _).symm
    _ = ENNReal.ofReal ((c.1 (Fin.last m)).1.1 - (c.1 0).1.1) * (Metric.edistortion R / 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg hnn, sum_fin_sub_real (fun i ↦ (c.1 i).1.1)]
    _ ≤ ENNReal.ofReal |s.1 - t.1| * (Metric.edistortion R / 2) := by gcongr

/-- Total arc-length bound: `curveLength (correspondenceCurve hR) ≤ Metric.edistortion R / 2`. -/
theorem curveLength_correspondenceCurve_le (hR : Metric.IsCorrespondence R) :
    curveLength (correspondenceCurve hR) ≤ Metric.edistortion R / 2 := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have huniv : (Set.Icc t₀ t₁ : Set (Set.Icc (0 : ℝ) 1)) = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ ⟨u.2.1, u.2.2⟩
  rw [curveLength_def, ← huniv]
  exact (eVariationOn_correspondenceCurve_Icc_le hR t₀ t₁).trans_eq (by simp [t₀, t₁])

end CorrespondenceCurve

namespace GHClass

/-- Main intrinsicness theorem: whenever `edist p q < ⊤` and `ε > 0`, there exists a continuous
curve `γ : [0, 1] → GHClass.{u}` from `p` to `q` inside `cardinalStratum (p.card * q.card)` of arc
length `curveLength γ < edist p q + ε`. -/
theorem exists_continuous_curve_curveLength_lt {p q : GHClass.{u}} (hfin : edist p q < ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ γ : Set.Icc (0 : ℝ) 1 → GHClass.{u}, Continuous γ ∧
      γ ⟨0, le_rfl, zero_le_one⟩ = p ∧ γ ⟨1, zero_le_one, le_rfl⟩ = q ∧
      Set.range γ ⊆ cardinalStratum (p.card * q.card) ∧ curveLength γ < edist p q + ε := by
  induction p using GHClass.ind with
  | h X =>
    induction q using GHClass.ind with
    | h Y =>
      let δ : ℝ≥0∞ := min ε 1
      have hδ_pos : 0 < δ := lt_min hε zero_lt_one
      have hsum_lt_top : edist (mk X) (mk Y) + δ < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨hfin, (min_le_right ε 1).trans_lt ENNReal.one_lt_top⟩
      have hlt : Metric.correspondenceEGHDist X Y < edist (mk X) (mk Y) + δ := by
        rw [← edist_mk]; exact ENNReal.lt_add_right hfin.ne hδ_pos.ne'
      rw [Metric.correspondenceEGHDist_def,
        ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at hlt
      obtain ⟨R, hRlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hR, hdis_lt⟩ := iInf_lt_iff.mp hRlt
      have hdis_ne_top : Metric.edistortion R ≠ ⊤ :=
        (hdis_lt.trans (ENNReal.mul_lt_top hsum_lt_top ENNReal.ofNat_lt_top)).ne
      have hhalf_lt : Metric.edistortion R / 2 < edist (mk X) (mk Y) + ε := by
        have h1 : Metric.edistortion R / 2 < edist (mk X) (mk Y) + δ := by
          rwa [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
        exact h1.trans_le (add_le_add le_rfl (min_le_left ε 1))
      refine ⟨correspondenceCurve hR, continuous_correspondenceCurve hR hdis_ne_top,
        correspondenceCurve_zero hR, correspondenceCurve_one hR, ?_,
        (curveLength_correspondenceCurve_le hR).trans_lt hhalf_lt⟩
      rintro _ ⟨t, rfl⟩
      rw [mem_cardinalStratum_iff, card_mk, card_mk, Cardinal.mul_def]
      exact card_correspondenceCurve_le hR t

/-- Length-space (intrinsicness) identity on finite-distance pairs in `GHClass.{u}`: whenever
`edist p q < ⊤`, `edist p q` equals the infimum of `curveLength γ` over all continuous curves
`γ : [0, 1] → GHClass.{u}` joining `p` to `q`. -/
theorem edist_eq_iInf_curveLength {p q : GHClass.{u}} (hfin : edist p q < ⊤) :
    edist p q = ⨅ γ : {γ : Set.Icc (0 : ℝ) 1 → GHClass.{u} //
      Continuous γ ∧ γ ⟨0, le_rfl, zero_le_one⟩ = p ∧ γ ⟨1, zero_le_one, le_rfl⟩ = q},
      curveLength γ.1 := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨γ, _, h0, h1⟩ ↦ ?_
    calc
      edist p q = edist (γ ⟨0, le_rfl, zero_le_one⟩) (γ ⟨1, zero_le_one, le_rfl⟩) := by
        rw [h0, h1]
      _ ≤ eVariationOn γ Set.univ := eVariationOn.edist_le γ (mem_univ _) (mem_univ _)
      _ = curveLength γ := rfl
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨γ, hcont, h0, h1, -, hlen⟩ :=
      exists_continuous_curve_curveLength_lt hfin (ENNReal.coe_pos.mpr hε)
    exact (iInf_le _ ⟨γ, hcont, h0, h1⟩).trans hlen.le

end GHClass

/-! ### Optimal Correspondences and Constant-Speed Shortest Curves -/

section OptimalCorrespondence

variable {X Y : Type u} [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y] {R : Set (X × Y)}

private lemma eq_mid_of_le_of_sum_le {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ≥0∞}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (hb₁ : b₁ ≠ ⊤) (hb₂ : b₂ ≠ ⊤) (hb₃ : b₃ ≠ ⊤)
    (hsum : b₁ + b₂ + b₃ ≤ a₁ + a₂ + a₃) : a₂ = b₂ := by
  have ha₁ : a₁ ≠ ⊤ := ne_top_of_le_ne_top hb₁ h₁
  have ha₂ : a₂ ≠ ⊤ := ne_top_of_le_ne_top hb₂ h₂
  have ha₃ : a₃ ≠ ⊤ := ne_top_of_le_ne_top hb₃ h₃
  have hr₁ := ENNReal.toReal_mono hb₁ h₁
  have hr₂ := ENNReal.toReal_mono hb₂ h₂
  have hr₃ := ENNReal.toReal_mono hb₃ h₃
  have hrtri := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ha₁, ha₂⟩, ha₃⟩) hsum
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hb₁, hb₂⟩) hb₃, ENNReal.toReal_add hb₁ hb₂,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha₁, ha₂⟩) ha₃,
    ENNReal.toReal_add ha₁ ha₂] at hrtri
  exact (ENNReal.toReal_eq_toReal_iff' ha₂ hb₂).mp (by linarith)

/-- If `R ⊆ X × Y` is an optimal correspondence
(`Metric.edistortion R / 2 = Metric.correspondenceEGHDist X Y < ⊤`),
then `correspondenceCurve hR` is a constant-speed geodesic in `GHClass.{u}`. -/
theorem edist_correspondenceCurve_of_optimal (hR : Metric.IsCorrespondence R)
    (hopt : Metric.edistortion R / 2 = Metric.correspondenceEGHDist X Y)
    (hfin : Metric.correspondenceEGHDist X Y < ⊤)
    (s t : Set.Icc (0 : ℝ) 1) :
    edist (correspondenceCurve hR s) (correspondenceCurve hR t) =
      ENNReal.ofReal |s.1 - t.1| * Metric.correspondenceEGHDist X Y := by
  wlog hst : s ≤ t generalizing s t
  · rw [edist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
  have hle : s.1 ≤ t.1 := hst
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let γ := correspondenceCurve hR; let D := Metric.correspondenceEGHDist X Y
  have h0s : edist (γ t₀) (γ s) ≤ ENNReal.ofReal s.1 * D := by
    simpa only [t₀, zero_sub, abs_neg, abs_of_nonneg s.2.1, hopt] using
      edist_correspondenceCurve_le hR t₀ s
  have hst_le : edist (γ s) (γ t) ≤ ENNReal.ofReal (t.1 - s.1) * D := by
    simpa only [abs_sub_comm s.1 t.1, abs_of_nonneg (sub_nonneg.mpr hle), hopt] using
      edist_correspondenceCurve_le hR s t
  have ht1 : edist (γ t) (γ t₁) ≤ ENNReal.ofReal (1 - t.1) * D := by
    simpa only [t₁, abs_sub_comm t.1 1, abs_of_nonneg (sub_nonneg.mpr t.2.2), hopt] using
      edist_correspondenceCurve_le hR t t₁
  have hsum_eq :
      ENNReal.ofReal s.1 * D + ENNReal.ofReal (t.1 - s.1) * D + ENNReal.ofReal (1 - t.1) * D =
        D := by
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add s.2.1 (sub_nonneg.mpr hle),
      ← ENNReal.ofReal_add (by linarith [s.2.1]) (sub_nonneg.mpr t.2.2)]; ring_nf; simp
  have htri : ENNReal.ofReal s.1 * D + ENNReal.ofReal (t.1 - s.1) * D +
      ENNReal.ofReal (1 - t.1) * D ≤
      edist (γ t₀) (γ s) + edist (γ s) (γ t) + edist (γ t) (γ t₁) := by
    rw [hsum_eq]
    have h01 : edist (γ t₀) (γ t₁) = D := by
      dsimp only [γ, t₀, t₁, D]
      simp only [Set.Icc.mk_zero, Set.Icc.mk_one, correspondenceCurve_zero,
        correspondenceCurve_one, GHClass.edist_mk]
    rw [← h01]; exact (edist_triangle (γ t₀) (γ t) (γ t₁)).trans
      (add_le_add (edist_triangle (γ t₀) (γ s) (γ t)) le_rfl)
  have heq := eq_mid_of_le_of_sum_le h0s hst_le ht1
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) htri
  rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Along any `[s, t] ⊆ [0, 1]`, the curve of an optimal correspondence has variation equal to the
Gromov–Hausdorff distance between its endpoints. -/
theorem eVariationOn_correspondenceCurve_Icc_of_optimal (hR : Metric.IsCorrespondence R)
    (hopt : Metric.edistortion R / 2 = Metric.correspondenceEGHDist X Y)
    (hfin : Metric.correspondenceEGHDist X Y < ⊤)
    {s t : Set.Icc (0 : ℝ) 1} (hst : s ≤ t) :
    eVariationOn (correspondenceCurve hR) (Set.Icc s t) =
      edist (correspondenceCurve hR s) (correspondenceCurve hR t) := by
  refine le_antisymm ?_
    (eVariationOn.edist_le (correspondenceCurve hR) (Set.left_mem_Icc.mpr hst)
      (Set.right_mem_Icc.mpr hst))
  rw [edist_correspondenceCurve_of_optimal hR hopt hfin s t, ← hopt]
  exact eVariationOn_correspondenceCurve_Icc_le hR s t

/-- The curve of an optimal correspondence has total arc length equal to
`Metric.correspondenceEGHDist X Y`. -/
theorem curveLength_correspondenceCurve_of_optimal (hR : Metric.IsCorrespondence R)
    (hopt : Metric.edistortion R / 2 = Metric.correspondenceEGHDist X Y)
    (hfin : Metric.correspondenceEGHDist X Y < ⊤) :
    curveLength (correspondenceCurve hR) = Metric.correspondenceEGHDist X Y := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have huniv : (Set.Icc t₀ t₁ : Set (Set.Icc (0 : ℝ) 1)) = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ ⟨u.2.1, u.2.2⟩
  rw [curveLength_def, ← huniv,
    eVariationOn_correspondenceCurve_Icc_of_optimal hR hopt hfin (show t₀ ≤ t₁ from zero_le_one)]
  simp only [t₀, t₁, Set.Icc.mk_zero, Set.Icc.mk_one, correspondenceCurve_zero,
    correspondenceCurve_one, GHClass.edist_mk]

end OptimalCorrespondence

namespace GHClass

/-- Any two nonempty compact metric spaces `X, Y : Type u` are joined in `GHClass.{u}` by a
continuous constant-speed shortest curve inside `cardinalStratum (Cardinal.mk (X × Y))`. -/
theorem exists_shortest_curve_of_compactSpace (X Y : Type u) [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ∃ γ : Set.Icc (0 : ℝ) 1 → GHClass.{u}, Continuous γ ∧
      γ ⟨0, le_rfl, zero_le_one⟩ = mk X ∧ γ ⟨1, zero_le_one, le_rfl⟩ = mk Y ∧
      Set.range γ ⊆ cardinalStratum (Cardinal.mk (X × Y)) ∧
      (∀ s t : Set.Icc (0 : ℝ) 1,
        edist (γ s) (γ t) = ENNReal.ofReal |s.1 - t.1| * edist (mk X) (mk Y)) ∧
      (∀ ⦃s t : Set.Icc (0 : ℝ) 1⦄, s ≤ t → eVariationOn γ (Set.Icc s t) = edist (γ s) (γ t)) ∧
      curveLength γ = edist (mk X) (mk Y) := by
  have hR := isCorrespondence_optimalCorrespondence X Y
  have hopt : Metric.edistortion (optimalCorrespondence X Y) / 2 =
      Metric.correspondenceEGHDist X Y := by
    rw [edistortion_optimalCorrespondence, correspondenceEGHDist_eq_ofReal_ghDist,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  have hfin : Metric.correspondenceEGHDist X Y < ⊤ := by
    rw [correspondenceEGHDist_eq_ofReal_ghDist]; exact ENNReal.ofReal_lt_top
  have hdis_fin : Metric.edistortion (optimalCorrespondence X Y) ≠ ⊤ :=
    Metric.edistortion_ne_top_of_compactSpace (optimalCorrespondence X Y)
  refine ⟨correspondenceCurve hR, continuous_correspondenceCurve hR hdis_fin,
    correspondenceCurve_zero hR, correspondenceCurve_one hR, fun _ ⟨t, ht⟩ ↦
      ht ▸ card_correspondenceCurve_le hR t,
    fun s t ↦ edist_correspondenceCurve_of_optimal hR hopt hfin s t,
    fun s t hst ↦ eVariationOn_correspondenceCurve_Icc_of_optimal hR hopt hfin hst,
    curveLength_correspondenceCurve_of_optimal hR hopt hfin⟩

end GHClass

end GromovHausdorff
