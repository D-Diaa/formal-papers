/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation

import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import PaperLib.MeasureTheory.Geometric.SelfSimilarCovering
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Open Set Condition, Similarity Dimension Upper Bound, and Packing Estimates

This module develops general metric-space and Euclidean properties of contracting-similarity
iterated function systems satisfying the Open Set Condition (OSC), all proved under standard
Lean axioms:
1. **Metric scaling and injectivity**: exact word-map distance scaling, injectivity of contracting
   similarities and their finite-word compositions, and exact extended/real diameter scaling of
   branch and word-map images.
2. **Coding convergence and OSC image separation**: convergence of arbitrary finite-word iterates
   `wordMap S (seqRestrict ω n) x₀` to the coding map `π ω`, forward invariance of `U` and
   `closure U`, and disjointness of `wordMap S u '' U` and `wordMap S v '' U` across prefix-free
   or incomparable word sets for injective branch maps.
3. **Similarity dimension upper bound**: unconditional Hausdorff dimension bound
   $\dim_{\mathrm{H}}(K) \le s$ by Moran's similarity dimension `Dynamics.similarityDim r` via
   `MeasureTheory.dimH_le_of_isSelfSimilarCovering_weight`.
4. **Euclidean volume scaling and bounded-overlap packing**: Lebesgue volume scaling on
   `EuclideanSpace ℝ (Fin d)` via affine isometry decomposition, uniform cardinality bounds on
   prefix-free word collections at comparable scales meeting a ball, and a concrete one-dimensional
   Euclidean OSC existence theorem on `EuclideanSpace ℝ (Fin 1)`.

## Main results

- `PaperLib.Dynamics.dist_wordMap_of_isContractingSimilarity'`,
  `PaperLib.Dynamics.IsContractingSimilarity.injective`,
  `PaperLib.Dynamics.IsContractingSimilarity.injective_wordMap`,
  `PaperLib.Dynamics.IsContractingSimilarity.ediam_image`,
  `PaperLib.Dynamics.IsContractingSimilarity.diam_image`,
  `PaperLib.Dynamics.IsContractingSimilarity.ediam_wordMap_image`,
  `PaperLib.Dynamics.IsContractingSimilarity.diam_wordMap_image`: distance scaling, injectivity,
  and diameter scaling for general contracting similarities.
- `PaperLib.Dynamics.tendsto_wordMap_of_isCodingMap`,
  `PaperLib.Dynamics.wordMap_image_subset_of_mapsTo`,
  `PaperLib.Dynamics.wordMap_image_closure_subset_of_mapsTo`,
  `PaperLib.Dynamics.disjoint_wordMap_image_of_incomparable`,
  `PaperLib.Dynamics.disjoint_wordMap_image_of_prefixFree'`: coding-map convergence and OSC cell
  disjointness.
- `PaperLib.Dynamics.dimH_attractor_le_similarityDim'`: upper bound on attractor Hausdorff
  dimension by `Dynamics.similarityDim`.
- `PaperLib.Dynamics.IsContractingSimilarity.volume_image_euclidean`,
  `PaperLib.Dynamics.IsContractingSimilarity.volume_wordMap_image_euclidean`,
  `PaperLib.Dynamics.card_prefixFree_hit_closedBall_le_euclidean`,
  `PaperLib.Dynamics.exists_euclideanOSC_fin2_real`: Euclidean Lebesgue scaling, bounded-overlap
  ball-packing estimate, and concrete 1D Euclidean OSC existence theorem.

## References

- John E. Hutchinson, *Fractals and Self Similarity*, Indiana University Mathematics Journal
  30 (1981), no. 5, 713–747, doi:10.1512/iumj.1981.30.30055, Zbl 0598.28011.
- Andreas Schief, *Separation properties for self-similar sets*, Proceedings of the American
  Mathematical Society 122 (1994), no. 1, 111–115, doi:10.1090/s0002-9939-1994-1191872-1.
- Christoph Bandt, Nguyen Viet Hung, and Hui Rao, *On the open set condition for self-similar
  fractals*, Proceedings of the American Mathematical Society 134 (2006), no. 5, 1369–1374,
  doi:10.1090/s0002-9939-05-08300-0.
- Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in
  Advanced Mathematics, Cambridge University Press, 1995, ISBN 0-521-46576-1,
  doi:10.1017/cbo9780511623813.
- Kenneth J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed.,
  John Wiley & Sons, 2003, doi:10.1002/0470013850.

## Tags

iterated function system, open set condition, contracting similarity, similarity dimension,
Hausdorff dimension, Euclidean packing
-/

public section

open Dynamics Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Metric Scaling, Injectivity, and Diameters for Contracting Similarities -/

section MetricScaling

variable {ι X : Type*} [MetricSpace X]

/-- Exact distance scaling under finite-word compositions of contracting similarities on a
general metric space. -/
theorem dist_wordMap_of_isContractingSimilarity' {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) (x y : X) :
    dist (wordMap S w x) (wordMap S w y) = wordProd r w * dist x y := by
  induction w with
  | nil => simp
  | cons i u ih =>
    simp only [wordMap_cons, Function.comp_apply, wordProd_cons, (hsim i).dist_eq, ih, mul_assoc]

/-- Every contracting similarity on a metric space is injective. -/
theorem IsContractingSimilarity.injective {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) : Function.Injective S := fun x y hxy ↦
  dist_eq_zero.mp <|
    (mul_eq_zero.mp (by rw [← h.dist_eq, hxy, dist_self])).resolve_left h.pos.ne'

/-- Finite-word compositions of contracting similarities on a metric space are injective. -/
theorem IsContractingSimilarity.injective_wordMap {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) :
    Function.Injective (wordMap S w) :=
  Dynamics.injective_wordMap (fun i ↦ IsContractingSimilarity.injective (hsim i)) w

/-- Exact extended-diameter scaling under a contracting similarity on a metric space. -/
theorem IsContractingSimilarity.ediam_image {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) (A : Set X) :
    Metric.ediam (S '' A) = ENNReal.ofReal r * Metric.ediam A := by
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr h.pos).ne'
  refine le_antisymm (Metric.ediam_le fun _ ⟨x, hx, hxe⟩ _ ⟨y, hy, hye⟩ ↦ ?_) ?_
  · rw [← hxe, ← hye, edist_dist, h.dist_eq, ENNReal.ofReal_mul h.pos.le, ← edist_dist]
    gcongr
    exact Metric.edist_le_ediam_of_mem hx hy
  · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hr_ne) (Or.inl ENNReal.ofReal_ne_top)]
    refine Metric.ediam_le fun x hx y hy ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hr_ne) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      edist_dist, ← ENNReal.ofReal_mul h.pos.le, ← h.dist_eq, ← edist_dist]
    exact Metric.edist_le_ediam_of_mem (mem_image_of_mem S hx) (mem_image_of_mem S hy)

/-- Exact real-diameter scaling under a contracting similarity on a metric space. -/
theorem IsContractingSimilarity.diam_image {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) (A : Set X) :
    Metric.diam (S '' A) = r * Metric.diam A := by
  rw [Metric.diam, Metric.diam, IsContractingSimilarity.ediam_image h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h.pos.le]

/-- Exact extended-diameter scaling under finite-word compositions of contracting
similarities. -/
theorem IsContractingSimilarity.ediam_wordMap_image {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) (A : Set X) :
    Metric.ediam (wordMap S w '' A) = ENNReal.ofReal (wordProd r w) * Metric.ediam A := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordMap_cons, image_comp, IsContractingSimilarity.ediam_image (hsim i), ih, ← mul_assoc,
      ← ENNReal.ofReal_mul (hsim i).pos.le, wordProd_cons]

/-- Exact real-diameter scaling under finite-word compositions of contracting similarities. -/
theorem IsContractingSimilarity.diam_wordMap_image {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) (A : Set X) :
    Metric.diam (wordMap S w '' A) = wordProd r w * Metric.diam A := by
  rw [Metric.diam, Metric.diam, IsContractingSimilarity.ediam_wordMap_image hsim,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)]

end MetricScaling

/-! ### Section 2: Coding Convergence, Forward Invariance, and OSC Disjointness -/

section CodingAndOSC

variable {ι X : Type*}

/-- Finite-word iterates `wordMap S (seqRestrict ω n) x₀` from any starting point `x₀` converge
to the symbolic coding image `π ω` when `K` is bounded. -/
theorem tendsto_wordMap_of_isCodingMap [MetricSpace X] {r : ℝ≥0} {S : ι → X → X}
    {K : Set X} {π : (ℕ → ι) → X} (hr : IsHyperbolicIFSWith r S)
    (hπ : IsCodingMap S K π) (hK : Bornology.IsBounded K) (ω : ℕ → ι) (x₀ : X) :
    Filter.Tendsto (fun n : ℕ ↦ wordMap S (seqRestrict ω n) x₀) Filter.atTop (nhds (π ω)) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall x₀
  have hbd : ∀ n : ℕ, dist (wordMap S (seqRestrict ω n) x₀) (π ω) ≤ (r : ℝ) ^ n * R := by
    intro n
    obtain ⟨y, hyK, hy_eq⟩ := hπ.mem_ifsCell_seqRestrict ω n
    rw [← hy_eq]
    have hlip := (lipschitzWith_wordMap hr.lipschitzWith (seqRestrict ω n)).dist_le_mul x₀ y
    rw [length_seqRestrict, NNReal.coe_pow] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hR hyK)
      (pow_nonneg r.coe_nonneg n))
  have htend : Filter.Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * R) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
        (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const R
  exact tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ dist_nonneg) hbd

/-- Forward invariance of a set `U` under each branch `S i` extends to all finite word maps
`wordMap S w`. -/
theorem wordMap_image_subset_of_mapsTo {S : ι → X → X} {U : Set X}
    (hU : ∀ i : ι, S i '' U ⊆ U) (w : Word ι) : wordMap S w '' U ⊆ U :=
  ifsCell_subset_of_mapsTo hU w

/-- Forward invariance of `U` under continuous maps `S i` extends to `closure U` for all finite
word maps `wordMap S w`. -/
theorem wordMap_image_closure_subset_of_mapsTo [TopologicalSpace X] {S : ι → X → X}
    (hS : ∀ i : ι, Continuous (S i)) {U : Set X} (hU : ∀ i : ι, S i '' U ⊆ U) (w : Word ι) :
    wordMap S w '' closure U ⊆ closure U :=
  (image_closure_subset_closure_image (continuous_wordMap hS w)).trans
    (closure_minimal ((wordMap_image_subset_of_mapsTo hU w).trans subset_closure)
      isClosed_closure)

/-- Incomparable words produce disjoint images of a forward-invariant set `U` whose branch
images are pairwise disjoint, provided each branch map `S i` is injective. -/
theorem disjoint_wordMap_image_of_incomparable {S : ι → X → X} {U : Set X}
    (hU_sub : ∀ i : ι, S i '' U ⊆ U)
    (hU_disj : Pairwise fun i j : ι ↦ Disjoint (S i '' U) (S j '' U))
    (hS : ∀ i : ι, Function.Injective (S i)) {u v : Word ι}
    (huv1 : ¬ u <+: v) (huv2 : ¬ v <+: u) :
    Disjoint (wordMap S u '' U) (wordMap S v '' U) := by
  induction u generalizing v with
  | nil => exact absurd List.nil_prefix huv1
  | cons i₁ u' ih =>
    cases v with
    | nil => exact absurd List.nil_prefix huv2
    | cons i₂ v' =>
      rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
      by_cases hij : i₁ = i₂
      · subst hij
        exact Set.disjoint_image_of_injective (hS i₁)
          (ih (fun h ↦ huv1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            (fun h ↦ huv2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)))
      · exact (hU_disj hij).mono (image_mono (wordMap_image_subset_of_mapsTo hU_sub u'))
          (image_mono (wordMap_image_subset_of_mapsTo hU_sub v'))

/-- Distinct words in a prefix-free finite set produce disjoint images of a forward-invariant
set `U` whose branch images are pairwise disjoint, provided each branch map `S i` is
injective. -/
theorem disjoint_wordMap_image_of_prefixFree' {S : ι → X → X} {U : Set X}
    (hU_sub : ∀ i : ι, S i '' U ⊆ U)
    (hU_disj : Pairwise fun i j : ι ↦ Disjoint (S i '' U) (S j '' U))
    (hS : ∀ i : ι, Function.Injective (S i)) {W : Finset (Word ι)}
    (hW : ∀ u ∈ W, ∀ v ∈ W, u <+: v → u = v) {u v : Word ι} (hu : u ∈ W) (hv : v ∈ W)
    (hne : u ≠ v) : Disjoint (wordMap S u '' U) (wordMap S v '' U) :=
  disjoint_wordMap_image_of_incomparable hU_sub hU_disj hS
    (fun h ↦ hne (hW u hu v hv h)) (fun h ↦ hne (hW v hv u hu h).symm)

end CodingAndOSC

/-! ### Section 3: Hausdorff Dimension Upper Bound by Similarity Dimension -/

section SimilarityDimensionUpperBound

/-- The Hausdorff dimension of the attractor of a finite nonempty family of contracting
similarities on a nonempty complete metric space is bounded above by Moran's similarity
dimension `Dynamics.similarityDim r`. -/
theorem dimH_attractor_le_similarityDim' {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) ≤
      ENNReal.ofReal (similarityDim r) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set X := (hhyp.attractor : Set X)
  obtain ⟨π, hπ, _⟩ := existsUnique_codingMap hhyp
  have hK_range : Set.range π = K := hπ.range_eq
  by_cases hcard : Fintype.card ι ≤ 1
  · -- Step 1: Trivial case |ι| ≤ 1, where K is a subsingleton.
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hK_sub : K.Subsingleton := by
      rw [← hK_range]
      rintro _ ⟨ω₁, rfl⟩ _ ⟨ω₂, rfl⟩
      rw [Subsingleton.elim ω₁ ω₂]
    exact (dimH_subsingleton hK_sub).le.trans zero_le
  · -- Step 2: Construct a self-similar covering (σ, B) with weights wt(w) = r_w · ediam(K).
    push Not at hcard
    have hs_pos : 0 < similarityDim r :=
      similarityDim_pos hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    let s : ℝ≥0 := ⟨similarityDim r, hs_pos.le⟩
    let σ : Word ι → Set (Word ι) := fun w ↦ Set.range fun i : ι ↦ w ++ [i]
    let B : Word ι → Set X := ifsCell S K
    let wt : Word ι → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (wordProd r w) * Metric.ediam K
    have hcov : IsSelfSimilarCovering σ B K := by
      intro θ hθ
      rw [← hK_range] at hθ
      obtain ⟨ω, rfl⟩ := hθ
      refine ⟨seqRestrict ω, fun k ↦ ⟨ω k, (seqRestrict_succ_append ω k).symm⟩, ?_,
        hπ.iInter_ifsCell_eq ω⟩
      let ρ : ℝ := (Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0)
      have htend : Filter.Tendsto (fun n : ℕ ↦ ρ ^ n * Metric.diam K) Filter.atTop (nhds 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
            (NNReal.coe_lt_one.mpr hhyp.lt_one)).mul_const (Metric.diam K)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun _ ↦ Metric.diam_nonneg) fun k ↦ ?_
      exact (diam_ifsCell_le hhyp hhyp.attractor.isCompact.isBounded (seqRestrict ω k)).trans_eq
        (by simp [length_seqRestrict, K, ρ])
    have hediam : ∀ w : Word ι, Metric.ediam (B w) ≤ wt w := fun w ↦
      (IsContractingSimilarity.ediam_wordMap_image hsim w K).le
    have hwt_top : ∀ w : Word ι, wt w ≠ ⊤ := fun w ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hhyp.attractor.isCompact.isBounded.ediam_ne_top
    -- Step 3: Verify Moran weight conservation and apply the weighted covering dimension bound.
    have hsum : ∀ w : Word ι, ∑' β : σ w, wt β.1 ^ (s : ℝ) ≤ wt w ^ (s : ℝ) := fun w ↦ by
      let e : ι ≃ σ w := Equiv.ofBijective (fun i : ι ↦ ⟨w ++ [i], i, rfl⟩)
        ⟨fun i₁ i₂ h ↦ by simpa using (List.append_cancel_left (Subtype.ext_iff.mp h)),
          fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
      rw [← Equiv.tsum_eq e, tsum_fintype]
      have hterm : ∀ i : ι, wt (e i).1 ^ (s : ℝ) =
          ENNReal.ofReal ((r i) ^ (s : ℝ)) * wt w ^ (s : ℝ) := fun i ↦ by
        have hwt_eq : wt (e i).1 = ENNReal.ofReal (r i) * wt w := by
          change ENNReal.ofReal (wordProd r (w ++ [i])) * Metric.ediam K =
            ENNReal.ofReal (r i) * (ENNReal.ofReal (wordProd r w) * Metric.ediam K)
          rw [wordProd_append, wordProd_singleton,
            ENNReal.ofReal_mul (wordProd_nonneg (fun j ↦ (hsim j).pos.le) w), mul_assoc,
            mul_left_comm (ENNReal.ofReal (wordProd r w)) (ENNReal.ofReal (r i))]
        rw [hwt_eq, ENNReal.mul_rpow_of_nonneg _ _ s.coe_nonneg,
          ENNReal.ofReal_rpow_of_nonneg (hsim i).pos.le s.coe_nonneg]
      simp_rw [hterm, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hsim i).pos.le (s : ℝ)]
      have hmoran : ∑ i : ι, (r i) ^ (s : ℝ) = 1 :=
        sum_rpow_similarityDim_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
      rw [hmoran, ENNReal.ofReal_one, one_mul]
    have hle := MeasureTheory.dimH_le_of_isSelfSimilarCovering_weight
      hcov hs_pos hediam hwt_top hsum
    exact hle.trans_eq (ENNReal.ofReal_coe_nnreal.symm)

end SimilarityDimensionUpperBound

/-! ### Section 4: Euclidean Volume Scaling, Bounded-Overlap Packing, and 1D Witness -/

section EuclideanVolumeAndPacking

open scoped Pointwise

private lemma contractingSimilarity_euclidean_decomp {d : ℕ} {r : ℝ}
    {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsContractingSimilarity r S) :
    ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x : EuclideanSpace ℝ (Fin d), S x = S 0 + r • e x := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ r⁻¹ • (S x - S 0)
  have hg_iso : Isometry g := Isometry.of_dist_eq fun x y ↦ by
    dsimp only [g]
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h.pos), ← dist_eq_norm, h.dist_eq, ← mul_assoc,
      inv_mul_cancel₀ h.pos.ne', one_mul]
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    hg_iso.affineIsometryOfStrictConvexSpace.toAffineIsometryEquiv rfl
  refine ⟨e, fun x ↦ ?_⟩
  have he : e x = g x := by
    rw [AffineIsometry.toAffineIsometryEquiv_apply,
      Isometry.affineIsometryOfStrictConvexSpace_apply]
  rw [he]; dsimp only [g]
  rw [smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul, add_sub_cancel]

/-- Exact Lebesgue volume scaling under a contracting similarity on
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsContractingSimilarity.volume_image_euclidean {d : ℕ} {r : ℝ}
    {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsContractingSimilarity r S) (A : Set (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.volume (S '' A) = ENNReal.ofReal (r ^ d) * MeasureTheory.volume A := by
  obtain ⟨e, hS_eq⟩ := contractingSimilarity_euclidean_decomp h
  have himg : S '' A = (fun y : EuclideanSpace ℝ (Fin d) ↦ S 0 + y) '' (r • (e '' A)) := by
    ext z
    simp only [mem_image, Set.mem_smul_set]
    exact ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨r • e x, ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, hzx ▸ (hS_eq x).symm⟩,
      fun ⟨y, ⟨u, ⟨x, hx, hux⟩, huy⟩, hyz⟩ ↦ ⟨x, hx, by rw [hS_eq, hux, huy, hyz]⟩⟩
  have hpre_add : (fun y : EuclideanSpace ℝ (Fin d) ↦ S 0 + y) '' (r • (e '' A)) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ -S 0 + y) ⁻¹' (r • (e '' A)) := by
    ext z
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ by simpa [← hyz] using hy,
      fun hz ↦ ⟨-S 0 + z, hz, by simp⟩⟩
  have he_pre : e '' A = e.symm ⁻¹' A := by
    ext z
    exact ⟨fun ⟨x, hx, hzx⟩ ↦ hzx ▸ by simpa using hx, fun hz ↦ ⟨e.symm z, hz, by simp⟩⟩
  have he_img : MeasureTheory.volume (e '' A) = MeasureTheory.volume A := by
    rw [he_pre]
    exact e.symm.measurePreserving.measure_preimage_emb
      e.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding A
  rw [himg, hpre_add,
    (measurePreserving_add_left MeasureTheory.volume (-S 0)).measure_preimage_emb
      (Homeomorph.addLeft (-S 0)).isOpenEmbedding.measurableEmbedding (r • (e '' A)),
    MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume h.pos.le (e '' A),
    finrank_euclideanSpace_fin, he_img]

/-- Exact Lebesgue volume scaling under finite-word compositions of contracting similarities on
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsContractingSimilarity.volume_wordMap_image_euclidean {ι : Type*} {d : ℕ}
    {r : ι → ℝ} {S : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.volume (wordMap S w '' A) =
      ENNReal.ofReal (wordProd r w ^ d) * MeasureTheory.volume A := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordMap_cons, image_comp, IsContractingSimilarity.volume_image_euclidean (hsim i), ih,
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (hsim i).pos.le d), ← mul_pow, wordProd_cons]

private lemma isOpen_image_euclidean_of_isContractingSimilarity {d : ℕ} {r : ℝ}
    {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsContractingSimilarity r S) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    IsOpen (S '' U) := by
  obtain ⟨e, hS_eq⟩ := contractingSimilarity_euclidean_decomp h
  have hcomp : S = (Homeomorph.addLeft (S 0)) ∘ (Homeomorph.smulOfNeZero r h.pos.ne') ∘
      e.toHomeomorph := funext fun x ↦ hS_eq x
  rw [hcomp, image_comp, image_comp]
  exact (Homeomorph.addLeft (S 0)).isOpenMap _
    ((Homeomorph.smulOfNeZero r h.pos.ne').isOpenMap _ (e.toHomeomorph.isOpenMap U hU))

private lemma isOpen_wordMap_image_euclidean {ι : Type*} {d : ℕ} {r : ι → ℝ}
    {S : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) : IsOpen (wordMap S w '' U) := by
  induction w with
  | nil => simpa using hU
  | cons i u ih =>
    rw [wordMap_cons, image_comp]
    exact isOpen_image_euclidean_of_isContractingSimilarity (hsim i) ih

/-- **Euclidean OSC bounded-overlap packing lemma**: for a contracting-similarity IFS on
$\mathbb{R}^d$ satisfying the Open Set Condition with bounded nonempty open set $U$, the number
of words $w$ in any prefix-free finite collection $W$ with contraction ratios $r_w \in [c_1 \rho,
c_2 \rho]$ whose closed cells $S_w(\overline{U})$ meet a ball $\overline{B}(x, \rho)$ is
uniformly bounded above independently of $W$, $\rho > 0$, and $x \in \mathbb{R}^d$. -/
theorem card_prefixFree_hit_closedBall_le_euclidean {ι : Type*} {d : ℕ} {r : ι → ℝ}
    {S : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_ne : U.Nonempty) (hU_sub : ∀ i : ι, S i '' U ⊆ U)
    (hU_disj : Pairwise fun i j : ι ↦ Disjoint (S i '' U) (S j '' U))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C : ℕ, ∀ (W : Finset (Word ι)), (∀ u ∈ W, ∀ v ∈ W, u <+: v → u = v) →
      ∀ (ρ : ℝ), 0 < ρ → (∀ w ∈ W, c₁ * ρ ≤ wordProd r w ∧ wordProd r w ≤ c₂ * ρ) →
        ∀ (x : EuclideanSpace ℝ (Fin d)),
          (@Finset.filter (Word ι)
            (fun w ↦ ((wordMap S w '' closure U) ∩ Metric.closedBall x ρ).Nonempty)
            (Classical.decPred _) W).card ≤ C := by
  classical
  -- Step 1: Enclose U in a ball of radius R and define the uniform packing constant C.
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hR0 : 0 ≤ R :=
    let ⟨_, hy_ne⟩ := hU_ne
    dist_nonneg.trans (mem_closedBall.mp (hR hy_ne))
  have hclos_sub : closure U ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    closure_minimal hR isClosed_closedBall
  have hU_vol_pos : 0 < (MeasureTheory.volume U).toReal :=
    ENNReal.toReal_pos (hU_open.measure_pos MeasureTheory.volume hU_ne).ne'
      ((measure_mono hR).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have hunit_top :
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  let V₁ : ℝ :=
    (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hc₁_pow_pos : 0 < c₁ ^ d * (MeasureTheory.volume U).toReal :=
    mul_pos (pow_pos hc₁ d) hU_vol_pos
  obtain ⟨C, hC⟩ := exists_nat_ge (((2 * R * c₂ + 1) ^ d * V₁) / (c₁ ^ d *
    (MeasureTheory.volume U).toReal))
  refine ⟨C, fun W hW ρ hρ hprod x ↦ ?_⟩
  let W_hit := @Finset.filter (Word ι)
    (fun w ↦ ((wordMap S w '' closure U) ∩ Metric.closedBall x ρ).Nonempty)
    (Classical.decPred _) W
  -- Step 2: Every hitting cell S_w(U) lies in the enlarged ball around x of radius (2Rc₂ + 1)ρ.
  have hrad_nn : 0 ≤ (2 * R * c₂ + 1) * ρ :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hR0) hc₂.le) zero_le_one) hρ.le
  have hsub_ball : ∀ w ∈ W_hit,
      wordMap S w '' U ⊆ Metric.closedBall x ((2 * R * c₂ + 1) * ρ) := by
    rintro w hw _ ⟨y, hyU, rfl⟩
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀x⟩ := (Finset.mem_filter.mp hw).2
    have hwy : dist (wordMap S w y) (wordMap S w y₀) ≤ 2 * R * c₂ * ρ := by
      rw [dist_wordMap_of_isContractingSimilarity' hsim]
      have hdy : dist y y₀ ≤ 2 * R := by
        have hy_cb := mem_closedBall.mp (hclos_sub (subset_closure hyU))
        have hy₀_cb := mem_closedBall.mp (hclos_sub hy₀)
        calc dist y y₀ ≤ dist y 0 + dist 0 y₀ := dist_triangle y 0 y₀
          _ ≤ R + R := add_le_add hy_cb (by simpa [dist_comm] using hy₀_cb)
          _ = 2 * R := by ring
      have hw_le : wordProd r w ≤ c₂ * ρ := (hprod w (Finset.filter_subset _ _ hw)).2
      exact (mul_le_mul hw_le hdy dist_nonneg (mul_nonneg hc₂.le hρ.le)).trans_eq (by ring)
    exact (dist_triangle _ _ x).trans
      ((add_le_add hwy (mem_closedBall.mp hy₀x)).trans_eq (by ring))
  -- Step 3: Compare the sum of disjoint cell volumes against the enclosing ball volume.
  have hpw : (W_hit : Set (Word ι)).PairwiseDisjoint fun w ↦ wordMap S w '' U :=
    fun u hu v hv hne ↦ disjoint_wordMap_image_of_prefixFree' hU_sub hU_disj
      (fun i ↦ IsContractingSimilarity.injective (hsim i)) hW (Finset.filter_subset _ _ hu)
      (Finset.filter_subset _ _ hv) hne
  have hvol_le : ∑ w ∈ W_hit, MeasureTheory.volume (wordMap S w '' U) ≤
      ENNReal.ofReal (((2 * R * c₂ + 1) * ρ) ^ d) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [← MeasureTheory.measure_biUnion_finset hpw fun w _ ↦
      (isOpen_wordMap_image_euclidean hsim w hU_open).measurableSet]
    refine (measure_mono (iUnion₂_subset hsub_ball)).trans_eq ?_
    rw [MeasureTheory.Measure.addHaar_closedBall' MeasureTheory.volume x hrad_nn,
      finrank_euclideanSpace_fin]
  have hvol_lb : (W_hit.card : ℝ≥0∞) * ENNReal.ofReal ((c₁ * ρ) ^ d) * MeasureTheory.volume U ≤
      ∑ w ∈ W_hit, MeasureTheory.volume (wordMap S w '' U) := by
    calc (W_hit.card : ℝ≥0∞) * ENNReal.ofReal ((c₁ * ρ) ^ d) * MeasureTheory.volume U
        = ∑ _ ∈ W_hit, ENNReal.ofReal ((c₁ * ρ) ^ d) * MeasureTheory.volume U := by
          simp [nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ w ∈ W_hit, MeasureTheory.volume (wordMap S w '' U) := Finset.sum_le_sum fun w hw ↦ by
          rw [IsContractingSimilarity.volume_wordMap_image_euclidean hsim]
          gcongr
          exact (hprod w (Finset.filter_subset _ _ hw)).1
  have htop : ENNReal.ofReal (((2 * R * c₂ + 1) * ρ) ^ d) *
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hunit_top
  have hreal := ENNReal.toReal_mono htop (hvol_lb.trans hvol_le)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hc₁.le hρ.le) d),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hrad_nn d),
    mul_pow, mul_pow] at hreal
  have hcancel : (W_hit.card : ℝ) * (c₁ ^ d * (MeasureTheory.volume U).toReal) ≤
      (2 * R * c₂ + 1) ^ d * V₁ :=
    le_of_mul_le_mul_right (by linarith [hreal]) (pow_pos hρ d)
  exact Nat.cast_le.mp (((le_div_iff₀ hc₁_pow_pos).mpr hcancel).trans hC)

/-- Existence of a two-branch contracting-similarity IFS on `EuclideanSpace ℝ (Fin 1)` satisfying
the Euclidean Open Set Condition with Moran similarity dimension `1`. -/
theorem exists_euclideanOSC_fin2_real :
    ∃ (r : Fin 2 → ℝ) (S : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (U : Set (EuclideanSpace ℝ (Fin 1))),
      (∀ i : Fin 2, IsContractingSimilarity (r i) (S i)) ∧
        IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
        (∀ i : Fin 2, S i '' U ⊆ U) ∧
        (Pairwise fun i j : Fin 2 ↦ Disjoint (S i '' U) (S j '' U)) ∧
        similarityDim r = 1 := by
  let r : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let t : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ ↦ (i : ℝ) / 2)
  let S : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i x ↦ (1 / 2 : ℝ) • x + t i
  let U : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0 ∧ x.ofLp 0 < 1}
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x.ofLp 0| := fun x ↦ by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
  have hsim : ∀ i : Fin 2, IsContractingSimilarity (r i) (S i) := fun i ↦
    ⟨by norm_num [r], by norm_num [r], fun x y ↦ by
      simp only [S, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
        Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, r]⟩
  have hU_open : IsOpen U := isOpen_Ioo.preimage
    ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 fun _ ↦ ℝ))
  have hU_bdd : Bornology.IsBounded U := isBounded_iff_forall_norm_le.mpr
    ⟨1, fun x hx ↦ by rw [hnorm_eq, abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 (fun _ ↦ 1 / 2), by simp [U]; norm_num⟩
  have hU_sub : ∀ i : Fin 2, S i '' U ⊆ U := by
    rintro i _ ⟨x, hx, rfl⟩
    fin_cases i <;> simp only [U, S, t, Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      norm_num <;> constructor <;> linarith [hx.1, hx.2]
  have hU_disj : Pairwise fun i j : Fin 2 ↦ Disjoint (S i '' U) (S j '' U) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h0 : (S j y).ofLp 0 = (S i x).ofLp 0 := congr_fun (congr_arg WithLp.ofLp hxy) 0
    fin_cases i <;> fin_cases j <;> simp only [S, t, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue] at h0
    · exact hij rfl
    · norm_num at h0; linarith [hx.1, hx.2, hy.1, hy.2]
    · norm_num at h0; linarith [hx.1, hx.2, hy.1, hy.2]
    · exact hij rfl
  have hdim : similarityDim r = 1 :=
    (eq_similarityDim_of_sum_rpow_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
      zero_le_one (by simp [r])).symm
  exact ⟨r, S, U, hsim, hU_open, hU_bdd, hU_ne, hU_sub, hU_disj, hdim⟩

end EuclideanVolumeAndPacking

end PaperLib.Dynamics
