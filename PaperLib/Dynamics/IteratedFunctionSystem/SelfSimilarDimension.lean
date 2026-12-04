module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Self-Similar Dimension, Open Set Condition Separation, and Moran's Formula

This module establishes the upper box-counting dimension bound for arbitrary contracting-similarity
iterated function systems (IFS) in complete metric spaces, derives the Open Set Condition from
pairwise disjoint attractor pieces, proves Moran's dimension theorem in Euclidean space
$\mathbb{R}^d$ under the Open Set Condition via Frostman's mass distribution principle and
stopping-word volume packing, and provides positive and negative witnesses on $\mathbb{R}^1$:
1. **Unconditional upper box dimension bound**: `Dynamics.upperBoxDim_attractor_le_similarityDim`
   proves $\overline{\dim}_{\mathrm{B}}(F) \le \mathrm{similarityDim}(c)$ for the attractor $F$ of
   any finite nonempty family of contracting similarities in a complete metric space, without any
   separation condition.
2. **Disjoint attractor pieces imply OSC**: `Dynamics.satisfiesOSC_of_pairwise_disjoint_attractor`
   proves that if the branch images $w_i(F)$ of the attractor are pairwise disjoint, then $w$
   satisfies `Dynamics.SatisfiesOSC` via a sufficiently small open metric thickening of $F$.
3. **Moran's dimension theorem under OSC**:
   `Dynamics.similarityDim_le_dimH_attractor_of_satisfiesOSC` proves
   $\mathrm{similarityDim}(c) \le \dim_{\mathrm{H}}(F)$ in `EuclideanSpace ℝ (Fin d)` under
   `Dynamics.SatisfiesOSC`, and deduces equality of Hausdorff, lower box-counting, and upper
   box-counting dimensions with the similarity dimension in
   `Dynamics.dimH_attractor_eq_similarityDim_of_satisfiesOSC`,
   `Dynamics.upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`, and
   `Dynamics.lowerBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`.
4. **Euclidean witnesses**: `Dynamics.cantorEuclideanIFS` exhibits the middle-third Cantor IFS on
   `EuclideanSpace ℝ (Fin 1)` satisfying `Dynamics.SatisfiesOSC` with Hausdorff dimension
   $\log 2 / \log 3$, while `Dynamics.overlapEuclideanIFS` exhibits an overlapping IFS on
   `EuclideanSpace ℝ (Fin 1)` whose attractor has Hausdorff dimension strictly less than its
   similarity dimension $\log 2 / \log(3/2)$, showing that the Open Set Condition fails.

## Main declarations

- `Dynamics.upperBoxDim_attractor_le_similarityDim`: unconditional upper box-counting dimension
  bound $\overline{\dim}_{\mathrm{B}}(F) \le \mathrm{similarityDim}(c)$ on complete metric spaces.
- `Dynamics.satisfiesOSC_of_pairwise_disjoint_attractor`: Open Set Condition from pairwise
  disjoint branch images $w_i(F)$ of the attractor.
- `Dynamics.similarityDim_le_dimH_attractor_of_satisfiesOSC`: Moran's lower bound
  $\mathrm{similarityDim}(c) \le \dim_{\mathrm{H}}(F)$ in `EuclideanSpace ℝ (Fin d)` under OSC.
- `Dynamics.dimH_attractor_eq_similarityDim_of_satisfiesOSC`,
  `Dynamics.upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`,
  `Dynamics.lowerBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`: coincidence of Hausdorff,
  upper box-counting, and lower box-counting dimensions with similarity dimension under OSC.
- `Dynamics.cantorEuclideanIFS`, `Dynamics.isContractingSimilarity_cantorEuclideanIFS`,
  `Dynamics.satisfiesOSC_cantorEuclideanIFS`, `Dynamics.dimH_attractor_cantorEuclideanIFS`:
  positive middle-third Cantor witness on `EuclideanSpace ℝ (Fin 1)`.
- `Dynamics.overlapEuclideanIFS`, `Dynamics.isContractingSimilarity_overlapEuclideanIFS`,
  `Dynamics.dimH_attractor_overlapEuclideanIFS_lt_similarityDim`,
  `Dynamics.not_satisfiesOSC_overlapEuclideanIFS`: negative overlapping witness on
  `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

- `subsec:self-similar-dimension`: module scope
- `thm:upper-box-dim-similarity-attractor`: `Dynamics.upperBoxDim_attractor_le_similarityDim`
- `prop:osc-of-pairwise-disjoint-attractor`: `Dynamics.satisfiesOSC_of_pairwise_disjoint_attractor`
- `thm:moran-osc-euclidean`: `Dynamics.similarityDim_le_dimH_attractor_of_satisfiesOSC`,
  `Dynamics.dimH_attractor_eq_similarityDim_of_satisfiesOSC`,
  `Dynamics.upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`,
  `Dynamics.lowerBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`
- `ex:self-similar-dimension-witnesses`: `Dynamics.cantorEuclideanIFS`,
  `Dynamics.cantorEuclideanIFS_def`, `Dynamics.cantorEuclideanIFS_apply`,
  `Dynamics.isContractingSimilarity_cantorEuclideanIFS`,
  `Dynamics.satisfiesOSC_cantorEuclideanIFS`, `Dynamics.dimH_attractor_cantorEuclideanIFS`,
  `Dynamics.overlapEuclideanIFS`, `Dynamics.overlapEuclideanIFS_def`,
  `Dynamics.overlapEuclideanIFS_apply`, `Dynamics.isContractingSimilarity_overlapEuclideanIFS`,
  `Dynamics.dimH_attractor_overlapEuclideanIFS_lt_similarityDim`,
  `Dynamics.not_satisfiesOSC_overlapEuclideanIFS`
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

namespace Dynamics

/-! ### Section 1: Word-Map Helpers and Unconditional Upper Box Dimension Bound -/

section UpperBoxBound

private lemma dist_wordMap_of_sim {ι X : Type*} [MetricSpace X] {c : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i)) (v : Word ι) (x y : X) :
    dist (wordMap w v x) (wordMap w v y) = wordProd c v * dist x y := by
  induction v with
  | nil => simp
  | cons i u ih =>
    rw [wordMap_cons, Function.comp_apply, Function.comp_apply, (hsim i).dist_eq, ih,
      wordProd_cons, mul_assoc]

private lemma injective_wordMap_of_sim {ι X : Type*} [MetricSpace X] {c : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i)) (v : Word ι) :
    Function.Injective (wordMap w v) := fun x y hxy ↦ dist_eq_zero.mp <|
  (mul_eq_zero.mp (by rw [← dist_wordMap_of_sim hsim, hxy, dist_self])).resolve_left
    (wordProd_pos (fun i ↦ (hsim i).pos) v).ne'

private lemma wordMap_image_subset_of_maps_metric {ι X : Type*} {w : ι → X → X} {S : Set X}
    (hsub : ∀ i : ι, w i '' S ⊆ S) (v : Word ι) : wordMap w v '' S ⊆ S := by
  induction v with
  | nil => simp
  | cons i u ih => rw [wordMap_cons, image_comp]; exact (image_mono ih).trans (hsub i)

private lemma attractor_eq_iUnion_stoppingWords {ι X : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {c : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i)) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) =
      ⋃ v ∈ stoppingWords c u, wordMap w v ''
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let F : Set X := (hhyp.attractor : Set X)
  obtain ⟨π, hπ, _⟩ := existsUnique_codingMap hhyp
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun v _ ↦
    wordMap_image_subset_of_maps_metric (fun i ↦ by
      simpa [hhyp.attractor_eq] using image_attractor_subset hhyp.isHyperbolicIFS i) v)
  obtain ⟨ω, rfl⟩ := hπ.range_eq.symm ▸ hx
  obtain ⟨v, ⟨hvW, hvseq⟩, _⟩ := existsUnique_stoppingWords_prefix
    (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu ω
  refine mem_iUnion₂.mpr ⟨v, hvW, ?_⟩
  simpa only [hvseq, ifsCell_def] using hπ.mem_ifsCell_seqRestrict ω v.length

/-- **Unconditional Upper Box-Counting Dimension Bound**: for any finite nonempty family of
contracting similarities $w : \iota \to X \to X$ with ratios $c_i \in (0, 1)$ on a nonempty
complete metric space $X$, the upper box-counting dimension of the Hutchinson–Barnsley attractor $F$
satisfies $\overline{\dim}_{\mathrm{B}}(F) \le \mathrm{similarityDim}(c)$ without any separation
assumption. -/
theorem upperBoxDim_attractor_le_similarityDim {ι X : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {c : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i)) :
    Metric.upperBoxDim
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) ≤
      ENNReal.ofReal (similarityDim c) := by
  classical
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let F : Set X := (hhyp.attractor : Set X)
  have hs0 : 0 ≤ similarityDim c := similarityDim_nonneg c
  let s : ℝ≥0 := Real.toNNReal (similarityDim c)
  have hs_eq : (s : ℝ) = similarityDim c := Real.coe_toNNReal _ hs0
  have hs_enn : (s : ℝ≥0∞) = ENNReal.ofReal (similarityDim c) :=
    (ENNReal.ofReal_coe_nnreal).symm.trans (congrArg ENNReal.ofReal hs_eq)
  rw [← hs_enn]
  let D : ℝ := Metric.diam F + 1
  have hD1 : 1 ≤ D := by linarith [Metric.diam_nonneg (s := F)]
  have hD0 : 0 < D := by linarith
  let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcmin0 : 0 < cmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  let C : ℝ≥0 := Real.toNNReal ((D / cmin) ^ (s : ℝ))
  obtain ⟨x₀, hx₀⟩ := hhyp.attractor.nonempty
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hhyp.attractor.isCompact.isBounded, ?_⟩
  intro ε hε0 hε1
  let u : ℝ := (ε : ℝ) / D
  have hu0 : 0 < u := div_pos (NNReal.coe_pos.mpr hε0) hD0
  have hu1 : u ≤ 1 := (div_le_one hD0).mpr ((NNReal.coe_le_coe.mpr hε1).trans hD1)
  have hu : u ∈ Ioc (0 : ℝ) 1 := ⟨hu0, hu1⟩
  let W : Finset (Word ι) := stoppingWords c u
  let N : Finset X := W.image fun v ↦ wordMap w v x₀
  have hN_sub : (N : Set X) ⊆ F := by
    dsimp only [N, F]
    rw [Finset.coe_image]
    rintro _ ⟨v, _, rfl⟩
    exact wordMap_image_subset_of_maps_metric (fun i ↦ by
      simpa [hhyp.attractor_eq] using image_attractor_subset hhyp.isHyperbolicIFS i) v
      (mem_image_of_mem _ hx₀)
  have hN_cov : Metric.IsCover ε F (N : Set X) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro y hy
    dsimp only [F] at hy
    rw [attractor_eq_iUnion_stoppingWords hsim hu] at hy
    obtain ⟨v, hvW, z, hzF, rfl⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion₂.mpr ⟨wordMap w v x₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvW), ?_⟩
    rw [Metric.mem_closedBall, dist_wordMap_of_sim hsim]
    have hwu := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) hu hvW).2
    have hzx₀ : dist z x₀ ≤ D :=
      (Metric.dist_le_diam_of_mem hhyp.attractor.isCompact.isBounded hzF hx₀).trans (by linarith)
    calc wordProd c v * dist z x₀ ≤ u * D :=
          mul_le_mul hwu hzx₀ dist_nonneg hu0.le
      _ = (ε : ℝ) := div_mul_cancel₀ _ hD0.ne'
  have hcard_le : (Metric.coveringNumber ε F : ℝ≥0∞) ≤ (W.card : ℝ≥0∞) := by
    have h1 := ENat.toENNReal_mono (hN_cov.coveringNumber_le_encard hN_sub)
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at h1
    exact h1.trans (Nat.cast_le.mpr Finset.card_image_le)
  have hsum_dim : ∑ i : ι, (c i) ^ (s : ℝ) = 1 := by
    rw [hs_eq]; exact sum_rpow_similarityDim_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  have hW_real : (W.card : ℝ) ≤ (C : ℝ) * ((ε : ℝ)⁻¹ ^ (s : ℝ)) := by
    have hW := card_stoppingWords_le (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
      s.coe_nonneg hsum_dim hu
    have hC_real : (C : ℝ) = (D / cmin) ^ (s : ℝ) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg (div_nonneg hD0.le hcmin0.le) _)
    rw [hC_real]
    refine hW.trans_eq ?_
    calc Finset.univ.inf' Finset.univ_nonempty c ^ (-(s : ℝ)) * u ^ (-(s : ℝ))
        = cmin⁻¹ ^ (s : ℝ) * u⁻¹ ^ (s : ℝ) := by
          rw [Real.rpow_neg hcmin0.le, Real.rpow_neg hu0.le,
            ← Real.inv_rpow hcmin0.le, ← Real.inv_rpow hu0.le]
      _ = (cmin⁻¹ * u⁻¹) ^ (s : ℝ) :=
          (Real.mul_rpow (inv_nonneg.mpr hcmin0.le) (inv_nonneg.mpr hu0.le)).symm
      _ = ((D / cmin) * (ε : ℝ)⁻¹) ^ (s : ℝ) := by
          congr 1; dsimp only [u]; rw [inv_div]; ring
      _ = (D / cmin) ^ (s : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) :=
          Real.mul_rpow (div_nonneg hD0.le hcmin0.le) (inv_nonneg.mpr (NNReal.coe_nonneg ε))
  refine hcard_le.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine (ENNReal.ofReal_le_ofReal hW_real).trans_eq ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hε0)),
    ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr hε0), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg, ENNReal.coe_inv hε0.ne']

end UpperBoxBound

/-! ### Section 2: Pairwise Disjoint Attractor Pieces Imply Open Set Condition -/

section DisjointAttractorOSC

/-- If the branch images $w_i(F)$ of the attractor $F$ of a finite nonempty hyperbolic IFS
`Dynamics.IsHyperbolicIFSWith r w` on a nonempty complete metric space are pairwise disjoint, then
$w$ satisfies the Open Set Condition `Dynamics.SatisfiesOSC`. -/
theorem satisfiesOSC_of_pairwise_disjoint_attractor {ι X : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w)
    (hdisj : Pairwise fun i j : ι ↦
      Disjoint (w i '' (hr.attractor : Set X)) (w j '' (hr.attractor : Set X))) :
    SatisfiesOSC w := by
  cases nonempty_fintype ι
  classical
  let F : Set X := (hr.attractor : Set X)
  have hF_comp : IsCompact F := hr.attractor.isCompact
  have hF_ne : F.Nonempty := hr.attractor.nonempty
  have hF_bdd : Bornology.IsBounded F := hF_comp.isBounded
  have hpair : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ w p.1 '' F, ∀ b ∈ w p.2 '' F, δ ≤ dist a b := by
    intro p hp
    have hKc : ∀ i : ι, IsCompact (w i '' F) := fun i ↦ hF_comp.image (hr.continuous i)
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := ((hKc p.1).prod (hKc p.2)).exists_isMinOn
      ((hF_ne.image _).prod (hF_ne.image _)) continuous_dist.continuousOn
    exact ⟨dist a₀ b₀, dist_pos.mpr fun h ↦ Set.disjoint_left.mp (hdisj hp) ha₀ (h ▸ hb₀),
      fun a ha b hb ↦ hmin (show (a, b) ∈ _ from ⟨ha, hb⟩)⟩
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  have hδmin_ex : ∃ δmin : ℝ, 0 < δmin ∧
      ∀ i j : ι, i ≠ j → ∀ a ∈ w i '' F, ∀ b ∈ w j '' F, δmin ≤ dist a b := by
    by_cases hS : S.Nonempty
    · choose δ hδ_pos hδ_le using fun p : {p : ι × ι // p ∈ S} ↦
        hpair p.1 (Finset.mem_filter.mp p.2).2
      refine ⟨S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) δ,
        (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p, fun i j hij a ha b hb ↦ ?_⟩
      have hpS : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      exact (Finset.inf'_le δ (Finset.mem_attach S ⟨(i, j), hpS⟩)).trans
        (hδ_le ⟨(i, j), hpS⟩ a ha b hb)
    · refine ⟨1, zero_lt_one, fun i j hij _ _ _ _ ↦ ?_⟩
      exact (hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩).elim
  obtain ⟨δmin, hδmin0, hδmin_le⟩ := hδmin_ex
  let δ : ℝ := δmin / 3
  have hδ0 : 0 < δ := by positivity
  let U : Set X := Metric.thickening δ F
  refine ⟨U, Metric.isOpen_thickening, hF_bdd.thickening,
    hF_ne.mono (Metric.self_subset_thickening hδ0 F), ?_, ?_⟩
  · intro i
    rintro _ ⟨x, hxU, rfl⟩
    obtain ⟨a, haF, hxa⟩ := Metric.mem_thickening_iff.mp hxU
    rw [Metric.mem_thickening_iff]
    refine ⟨w i a, ?_, ?_⟩
    · dsimp only [F] at haF ⊢
      rw [hr.attractor_eq] at haF ⊢
      exact image_attractor_subset hr.isHyperbolicIFS i (mem_image_of_mem _ haF)
    · calc dist (w i x) (w i a) ≤ (r : ℝ) * dist x a := hr.dist_le_mul i x a
        _ ≤ 1 * dist x a :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hr.lt_one.le) dist_nonneg
        _ < δ := by linarith
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyU, hxy⟩
    obtain ⟨a, haF, hxa⟩ := Metric.mem_thickening_iff.mp hxU
    obtain ⟨b, hbF, hyb⟩ := Metric.mem_thickening_iff.mp hyU
    have h1 : dist (w i a) (w i x) ≤ (r : ℝ) * dist a x := hr.dist_le_mul i a x
    have h2 : dist (w j y) (w j b) ≤ (r : ℝ) * dist y b := hr.dist_le_mul j y b
    have hr1 : (r : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hr.lt_one.le
    have hxa' : dist a x < δ := by simpa [dist_comm] using hxa
    have htri : dist (w i a) (w j b) ≤ dist (w i a) (w i x) + dist (w j y) (w j b) := by
      rw [← hxy]; exact dist_triangle _ _ _
    have hsep := hδmin_le i j hij (w i a) (mem_image_of_mem _ haF) (w j b) (mem_image_of_mem _ hbF)
    have hbd1 : (r : ℝ) * dist a x ≤ dist a x :=
      mul_le_of_le_one_left dist_nonneg hr1
    have hbd2 : (r : ℝ) * dist y b ≤ dist y b :=
      mul_le_of_le_one_left dist_nonneg hr1
    dsimp only [δ] at hxa' hyb
    linarith

end DisjointAttractorOSC

/-! ### Section 3: Moran's Theorem in Euclidean Space under the Open Set Condition -/

section MoranTheorem

private lemma surjective_of_dist_eq_mul_euclidean {d : ℕ} {f : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 < α)
    (hf : ∀ x y, dist (f x) (f y) = α * dist x y) :
    Function.Surjective f := by
  let E := EuclideanSpace ℝ (Fin d)
  let g₀ : E → E := fun x ↦ α⁻¹ • f x - α⁻¹ • f 0
  have hg₀_sub : ∀ x y : E, ‖g₀ x - g₀ y‖ = ‖x - y‖ := by
    intro x y
    have hsub : g₀ x - g₀ y = α⁻¹ • (f x - f y) := by
      dsimp only [g₀]; rw [sub_sub_sub_cancel_right, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), ← dist_eq_norm, hf,
      dist_eq_norm, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  have hg₀_norm : ∀ x : E, ‖g₀ x‖ = ‖x‖ := by
    intro x
    have h0 : g₀ 0 = 0 := sub_self _
    simpa [h0] using hg₀_sub x 0
  have hnorm_sub_sq : ∀ u v : E, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
    intro u v
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v u]
    ring
  have hg₀_inner : ∀ x y : E, ⟪g₀ x, g₀ y⟫ = ⟪x, y⟫ := by
    intro x y
    have h1 := hnorm_sub_sq (g₀ x) (g₀ y)
    have h2 := hnorm_sub_sq x y
    rw [hg₀_sub, hg₀_norm, hg₀_norm] at h1
    linarith
  have hg₀_add : ∀ x y : E, g₀ (x + y) = g₀ x + g₀ y := by
    intro x y
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hg₀_inner]
    ring
  have hg₀_smul : ∀ (r : ℝ) (x : E), g₀ (r • x) = r • g₀ x := by
    intro r x
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hg₀_inner]
    ring
  let T : E →ₗ[ℝ] E :=
    { toFun := g₀
      map_add' := hg₀_add
      map_smul' := fun r x ↦ by simpa using hg₀_smul r x }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hnx : ‖x‖ = 0 := by
      rw [← hg₀_norm x]
      change ‖T x‖ = 0
      rw [hx, norm_zero]
    exact norm_eq_zero.mp hnx
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  intro y
  obtain ⟨v, hv⟩ := hT_surj (α⁻¹ • y - α⁻¹ • f 0)
  refine ⟨v, ?_⟩
  have hgv : α⁻¹ • f v = α⁻¹ • y := sub_left_inj.mp hv
  calc f v = α • (α⁻¹ • f v) := by rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    _ = α • (α⁻¹ • y) := by rw [hgv]
    _ = y := by rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]

private lemma ball_subset_image_of_sim_euclidean {d : ℕ} {f : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 < α)
    (hf : ∀ x y, dist (f x) (f y) = α * dist x y) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} :
    Metric.ball (f x₀) (α * r) ⊆ f '' Metric.ball x₀ r := by
  intro z hz
  obtain ⟨x, rfl⟩ := surjective_of_dist_eq_mul_euclidean hα hf z
  refine ⟨x, ?_, rfl⟩
  rw [Metric.mem_ball, hf] at hz
  rw [Metric.mem_ball]
  exact lt_of_mul_lt_mul_left hz hα.le

private lemma isOpenMap_of_sim_euclidean {d : ℕ} {f : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 < α)
    (hf : ∀ x y, dist (f x) (f y) = α * dist x y) :
    IsOpenMap f := by
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
  exact ⟨α * r, mul_pos hα hr0,
    (ball_subset_image_of_sim_euclidean hα hf x).trans (image_mono hrU)⟩

private lemma disjoint_wordMap_image_of_not_prefix_metric {ι X : Type*} [MetricSpace X]
    {c : ι → ℝ} {w : ι → X → X} (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    {V : Set X} (hsub : ∀ i : ι, w i '' V ⊆ V)
    (hdisj : Pairwise fun i j : ι ↦ Disjoint (w i '' V) (w j '' V))
    (v₁ v₂ : Word ι) (h1 : ¬ v₁ <+: v₂) (h2 : ¬ v₂ <+: v₁) :
    Disjoint (wordMap w v₁ '' V) (wordMap w v₂ '' V) := by
  induction v₁ generalizing v₂ with
  | nil => exact absurd List.nil_prefix h1
  | cons i₁ t₁ ih =>
    cases v₂ with
    | nil => exact absurd List.nil_prefix h2
    | cons i₂ t₂ =>
      by_cases hij : i₁ = i₂
      · subst hij
        rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
        have hinj : Function.Injective (w i₁) := by
          simpa [wordMap_singleton] using injective_wordMap_of_sim hsim [i₁]
        have hrec := ih t₂ (fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        exact Set.disjoint_left.mpr fun z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩ ↦
          Set.disjoint_left.mp hrec ha ((hinj (hza.trans hzb.symm)) ▸ hb)
      · rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
        exact (hdisj hij).mono (image_mono (wordMap_image_subset_of_maps_metric hsub t₁))
          (image_mono (wordMap_image_subset_of_maps_metric hsub t₂))

private lemma continuous_codingMap_metric {ι X : Type*} [Finite ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {π : (ℕ → ι) → X} (hπ : IsCodingMap w (hr.attractor : Set X) π) :
    Continuous π := by
  refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  have htend :
      Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * Metric.diam (hr.attractor : Set X)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  have hcyl_open : IsOpen (PiNat.wordCylinder (seqRestrict ω N)) := by
    rw [show PiNat.wordCylinder (seqRestrict ω N) =
        ⋂ k : Fin (seqRestrict ω N).length,
          (fun y : ℕ → ι ↦ y k) ⁻¹' {(seqRestrict ω N)[k]} by
      ext y; simp [PiNat.mem_wordCylinder_iff, Fin.forall_iff]]
    exact isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply k.1)
  have hω_mem : ω ∈ PiNat.wordCylinder (seqRestrict ω N) := PiNat.mem_wordCylinder_iff.mpr
    fun k hk ↦ (seqRestrict_getElem (by simpa [length_seqRestrict] using hk)).symm
  refine Filter.mem_of_superset (hcyl_open.mem_nhds hω_mem) fun τ hτ ↦ ?_
  have hτ_eq : seqRestrict τ N = seqRestrict ω N := by
    have hforall : ∀ (m : ℕ) (x y : ℕ → ι),
        (∀ k < m, x k = y k) → seqRestrict x m = seqRestrict y m := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro x y h
        rw [seqRestrict_succ, seqRestrict_succ, h 0 (Nat.zero_lt_succ n),
          ih (seqShift x) (seqShift y) fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)]
    refine hforall N τ ω fun k hk ↦ ?_
    have hk' : k < (seqRestrict ω N).length := by simpa [length_seqRestrict] using hk
    have heq := PiNat.mem_wordCylinder_iff.mp hτ k hk'
    have h1 := seqRestrict_getElem (ω := ω) hk
    simpa [h1] using heq
  have hdist := Metric.dist_le_diam_of_mem
    (isCompact_ifsCell hr.continuous hr.attractor.isCompact _).isBounded
    (hτ_eq ▸ hπ.mem_ifsCell_seqRestrict τ N) (hπ.mem_ifsCell_seqRestrict ω N)
  have hdiam := diam_ifsCell_le hr hr.attractor.isCompact.isBounded (seqRestrict ω N)
  rw [length_seqRestrict] at hdiam
  exact (hdist.trans hdiam).trans_lt (hN N le_rfl)

private lemma card_stoppingWords_active_euclidean_le {d : ℕ} [NeZero d] {ι : Type*}
    [Fintype ι] [Nonempty ι] {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV_open : IsOpen V)
    (hV_sub : ∀ i : ι, w i '' V ⊆ V)
    (hV_disj : Pairwise fun i j : ι ↦ Disjoint (w i '' V) (w j '' V))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hball_sub : Metric.ball x₀ r₁ ⊆ V) (hsub_ball : V ⊆ Metric.ball x₀ r₂)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    let _ : DecidablePred (fun v : Word ι ↦
      (wordMap w v '' _root_.closure V ∩ Metric.closedBall x u).Nonempty) := Classical.decPred _
    (((stoppingWords c u).filter fun v ↦
        (wordMap w v '' _root_.closure V ∩ Metric.closedBall x u).Nonempty).card : ℝ) ≤
      ((1 + 2 * r₂) / (r₁ * Finset.univ.inf' Finset.univ_nonempty c)) ^ d := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  set W_act := (stoppingWords c u).filter fun v ↦
    (wordMap w v '' _root_.closure V ∩ Metric.closedBall x u).Nonempty
  let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcmin0 : 0 < cmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  have hr₂0 : 0 < r₂ := hr₁.trans_le hr₁₂
  have hcl_sub : _root_.closure V ⊆ Metric.closedBall x₀ r₂ :=
    isClosed_closedBall.closure_subset_iff.mpr (hsub_ball.trans Metric.ball_subset_closedBall)
  have hcov_big : ∀ v ∈ W_act, wordMap w v '' V ⊆ Metric.ball x ((1 + 2 * r₂) * u) := by
    rintro v hv z ⟨y, hyV, rfl⟩
    obtain ⟨z₀, ⟨y₀, hy₀, rfl⟩, hz₀⟩ := (Finset.mem_filter.mp hv).2
    have hvu := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) hu (Finset.mem_filter.mp hv).1).2
    have hy_ball : dist y x₀ < r₂ := Metric.mem_ball.mp (hsub_ball hyV)
    have hy₀_ball : dist y₀ x₀ ≤ r₂ := Metric.mem_closedBall.mp (hcl_sub hy₀)
    have hyy₀ : dist y y₀ < 2 * r₂ := by
      have htri := dist_triangle y x₀ y₀
      rw [dist_comm x₀ y₀] at htri
      linarith
    rw [Metric.mem_ball]
    calc dist (wordMap w v y) x
        ≤ dist (wordMap w v y) (wordMap w v y₀) + dist (wordMap w v y₀) x := dist_triangle _ _ _
      _ = wordProd c v * dist y y₀ + dist (wordMap w v y₀) x := by rw [dist_wordMap_of_sim hsim]
      _ < u * (2 * r₂) + u := by
          have h1 : wordProd c v * dist y y₀ < u * (2 * r₂) := by
            calc wordProd c v * dist y y₀ ≤ u * dist y y₀ :=
                  mul_le_mul_of_nonneg_right hvu dist_nonneg
              _ < u * (2 * r₂) := mul_lt_mul_of_pos_left hyy₀ hu.1
          linarith [Metric.mem_closedBall.mp hz₀]
      _ = (1 + 2 * r₂) * u := by ring
  have hsub_small : ∀ v ∈ W_act,
      Metric.ball (wordMap w v x₀) (r₁ * (cmin * u)) ⊆ wordMap w v '' V := by
    intro v hv
    have hv_lo := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) hu (Finset.mem_filter.mp hv).1).1
    refine (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hv_lo.le hr₁.le)).trans ?_
    rw [mul_comm r₁ (wordProd c v)]
    exact (ball_subset_image_of_sim_euclidean (wordProd_pos (fun i ↦ (hsim i).pos) v)
      (dist_wordMap_of_sim hsim v) x₀).trans (image_mono hball_sub)
  have hpw : (W_act : Set (Word ι)).PairwiseDisjoint fun v ↦ wordMap w v '' V :=
    fun v₁ hv₁ v₂ hv₂ hne ↦
      disjoint_wordMap_image_of_not_prefix_metric hsim hV_sub hV_disj v₁ v₂
        (fun hp ↦ hne (stoppingWords_prefixFree (fun i ↦ (hsim i).pos)
          (fun i ↦ (hsim i).lt_one) hu (Finset.filter_subset _ _ hv₁)
          (Finset.filter_subset _ _ hv₂) hp))
        (fun hp ↦ hne (stoppingWords_prefixFree (fun i ↦ (hsim i).pos)
          (fun i ↦ (hsim i).lt_one) hu (Finset.filter_subset _ _ hv₂)
          (Finset.filter_subset _ _ hv₁) hp).symm)
  have hvol_unit_pos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hvol_unit_top : volume (Metric.ball (0 : E) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hsum_le :
      (W_act.card : ℝ≥0∞) * (ENNReal.ofReal ((r₁ * (cmin * u)) ^ d) *
        volume (Metric.ball (0 : E) 1)) ≤
      ENNReal.ofReal (((1 + 2 * r₂) * u) ^ d) * volume (Metric.ball (0 : E) 1) := by
    calc (W_act.card : ℝ≥0∞) * (ENNReal.ofReal ((r₁ * (cmin * u)) ^ d) *
            volume (Metric.ball (0 : E) 1))
        = ∑ _v ∈ W_act,
            ENNReal.ofReal ((r₁ * (cmin * u)) ^ d) * volume (Metric.ball (0 : E) 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ W_act, volume (wordMap w v '' V) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hball := Measure.addHaar_ball (volume : Measure E) (wordMap w v x₀)
            (mul_nonneg hr₁.le (mul_nonneg hcmin0.le hu.1.le))
          rw [finrank_euclideanSpace_fin] at hball
          exact hball.symm.trans_le (measure_mono (hsub_small v hv))
      _ = volume (⋃ v ∈ W_act, wordMap w v '' V) :=
          (measure_biUnion_finset hpw fun v _ ↦
            (isOpenMap_of_sim_euclidean (wordProd_pos (fun i ↦ (hsim i).pos) v)
              (dist_wordMap_of_sim hsim v) V hV_open).measurableSet).symm
      _ ≤ volume (Metric.ball x ((1 + 2 * r₂) * u)) := measure_mono (iUnion₂_subset hcov_big)
      _ = ENNReal.ofReal (((1 + 2 * r₂) * u) ^ d) * volume (Metric.ball (0 : E) 1) := by
          have hball := Measure.addHaar_ball (volume : Measure E) x
            (r := (1 + 2 * r₂) * u) (mul_nonneg (by linarith) hu.1.le)
          rwa [finrank_euclideanSpace_fin] at hball
  have hcard_enn :
      (W_act.card : ℝ≥0∞) * ENNReal.ofReal ((r₁ * (cmin * u)) ^ d) ≤
        ENNReal.ofReal (((1 + 2 * r₂) * u) ^ d) := by
    rw [← mul_assoc] at hsum_le
    exact (ENNReal.mul_le_mul_iff_left hvol_unit_pos.ne' hvol_unit_top.ne).mp hsum_le
  have hcard_real : (W_act.card : ℝ) * (r₁ * (cmin * u)) ^ d ≤ ((1 + 2 * r₂) * u) ^ d := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (pow_nonneg (mul_nonneg (by linarith) hu.1.le) d)] at hcard_enn
    exact hcard_enn
  have hud_pos : 0 < u ^ d := pow_pos hu.1 d
  have hden_pos : 0 < (r₁ * cmin) ^ d := pow_pos (mul_pos hr₁ hcmin0) d
  have hcard_no_u : (W_act.card : ℝ) * (r₁ * cmin) ^ d ≤ (1 + 2 * r₂) ^ d := by
    have h1 : ((W_act.card : ℝ) * (r₁ * cmin) ^ d) * u ^ d ≤ (1 + 2 * r₂) ^ d * u ^ d := by
      calc ((W_act.card : ℝ) * (r₁ * cmin) ^ d) * u ^ d
          = (W_act.card : ℝ) * (r₁ * (cmin * u)) ^ d := by
            rw [← mul_assoc r₁ cmin u, mul_pow (r₁ * cmin) u d, mul_assoc]
        _ ≤ ((1 + 2 * r₂) * u) ^ d := hcard_real
        _ = (1 + 2 * r₂) ^ d * u ^ d := mul_pow _ _ _
    exact le_of_mul_le_mul_right h1 hud_pos
  rw [div_pow]
  exact (le_div_iff₀ hden_pos).mpr hcard_no_u

/-- **Moran's Theorem (Lower Bound under OSC)**: for any finite nonempty family of contracting
similarities $w : \iota \to \mathbb{R}^d \to \mathbb{R}^d$ with ratios $c_i \in (0, 1)$ satisfying
the Open Set Condition `Dynamics.SatisfiesOSC`, the Hausdorff dimension of the attractor $F$ is at
least $\mathrm{similarityDim}(c)$. -/
theorem similarityDim_le_dimH_attractor_of_satisfiesOSC {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    (hosc : SatisfiesOSC w) :
    ENNReal.ofReal (similarityDim c) ≤
      dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨V, hV_open, hV_bdd, hV_ne, hV_sub, hV_disj⟩ := hosc
  by_cases hd0 : d = 0
  · subst hd0
    have hsub_ι : Subsingleton ι := ⟨fun i j ↦ by
      by_contra hne
      obtain ⟨v₀, hv₀⟩ := hV_ne
      have heq : w i v₀ = w j v₀ := Subsingleton.elim _ _
      exact Set.disjoint_left.mp (hV_disj hne) ⟨v₀, hv₀, rfl⟩ ⟨v₀, hv₀, heq.symm⟩⟩
    let i₀ : ι := Classical.arbitrary ι
    have hi₀ : ∀ i : ι, i = i₀ := fun i ↦ Subsingleton.elim i i₀
    have hdim0 : similarityDim c = 0 := by
      refine (eq_similarityDim_of_sum_rpow_eq_one (fun i ↦ (hsim i).pos)
        (fun i ↦ (hsim i).lt_one) le_rfl ?_).symm
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hi₀ i) hi)
        (fun h ↦ absurd (Finset.mem_univ i₀) h), Real.rpow_zero]
    rw [hdim0, ENNReal.ofReal_zero]
    exact bot_le
  · have instNeZero : NeZero d := ⟨hd0⟩
    classical
    let E := EuclideanSpace ℝ (Fin d)
    let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
    let F : Set E := (hhyp.attractor : Set E)
    have hF_clV : F ⊆ _root_.closure V := by
      dsimp only [F]
      rw [hhyp.attractor_eq]
      refine attractor_subset_of_mapsTo hhyp.isHyperbolicIFS isClosed_closure hV_ne.closure
        fun i ↦ ?_
      exact image_subset_iff.mp
        ((image_closure_subset_closure_image (hsim i).continuous).trans (closure_mono (hV_sub i)))
    obtain ⟨x₀, hx₀V⟩ := hV_ne
    obtain ⟨r₁, hr₁, hball_sub⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀V
    obtain ⟨R₀, hR₀⟩ := hV_bdd.subset_ball x₀
    let r₂ : ℝ := max R₀ r₁
    have hr₁₂ : r₁ ≤ r₂ := le_max_right R₀ r₁
    have hsub_ball : V ⊆ Metric.ball x₀ r₂ :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ r₁))
    let s : ℝ := similarityDim c
    have hs0 : 0 ≤ s := similarityDim_nonneg c
    let p : ι → ℝ := fun i ↦ (c i) ^ s
    have hp0 : ∀ i : ι, 0 < p i := fun i ↦ Real.rpow_pos_of_pos (hsim i).pos s
    have hp1 : ∑ i : ι, p i = 1 :=
      sum_rpow_similarityDim_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    let instTop : TopologicalSpace ι := ⊥
    have instDiscTop : DiscreteTopology ι := ⟨rfl⟩
    let instMeas : MeasurableSpace ι := ⊤
    have instDiscMeas : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
    have instMargProb :
        IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) := by
      refine ⟨?_⟩
      have hsum : (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) Set.univ =
          ∑ i : ι, ENNReal.ofReal (p i) := by
        induction (Finset.univ : Finset ι) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, add_apply, ih, Finset.sum_cons]
          simp
      rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hp0 i).le), hp1, ENNReal.ofReal_one]
    let ν : Measure (ℕ → ι) := bernoulliSymMeasure p
    have instNuProb : IsProbabilityMeasure ν := by
      dsimp only [ν]; rw [bernoulliSymMeasure_def]; infer_instance
    obtain ⟨π, hπ, _⟩ := existsUnique_codingMap hhyp
    have hπ_cont : Continuous π := continuous_codingMap_metric hhyp hπ
    have hπ_meas : Measurable π := hπ_cont.measurable
    let μ : Measure E := ν.map π
    have hμ_F : μ F ≠ 0 := by
      have hpre : π ⁻¹' F = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun ω ↦ hπ.mem_attractor ω
      rw [Measure.map_apply hπ_meas hhyp.attractor.isCompact.measurableSet, hpre, measure_univ]
      exact one_ne_zero
    let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
    let C_real : ℝ := max 1 (((1 + 2 * r₂) / (r₁ * cmin)) ^ d)
    have hC1 : 1 ≤ C_real := le_max_left 1 _
    let C : ℝ≥0∞ := ENNReal.ofReal C_real
    have hball_pos : ∀ (x : E) (u : ℝ), u ∈ Ioc (0 : ℝ) 1 →
        μ (Metric.closedBall x u) ≤ C * ENNReal.ofReal u ^ s := by
      intro x u hu
      set W_act := (stoppingWords c u).filter fun v ↦
        (wordMap w v '' _root_.closure V ∩ Metric.closedBall x u).Nonempty
      have hcov_cyl : π ⁻¹' Metric.closedBall x u ⊆ ⋃ v ∈ W_act, PiNat.wordCylinder v := by
        intro ω hω
        obtain ⟨v, ⟨hvW, hvseq⟩, _⟩ := existsUnique_stoppingWords_prefix
          (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu ω
        have hv_act : v ∈ W_act := by
          refine Finset.mem_filter.mpr ⟨hvW, ⟨π ω, ?_, hω⟩⟩
          have hmem_cell : π ω ∈ wordMap w v '' F := by
            simpa only [hvseq, ifsCell_def] using hπ.mem_ifsCell_seqRestrict ω v.length
          exact image_mono hF_clV hmem_cell
        refine mem_iUnion₂.mpr ⟨v, hv_act, PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ ?_⟩
        have heq := seqRestrict_getElem (ω := ω) hk
        simp only [hvseq] at heq
        exact heq.symm
      have hcyl_mass : ∀ v ∈ stoppingWords c u,
          ν (PiNat.wordCylinder v) ≤ ENNReal.ofReal u ^ s := by
        intro v hv
        rw [bernoulliSymMeasure_wordCylinder (fun i ↦ (hp0 i).le) hp1 v,
          ← wordProd_rpow (fun i ↦ (hsim i).pos.le) s v, ENNReal.ofReal_rpow_of_pos hu.1]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (wordProd_nonneg (fun i ↦ (hsim i).pos.le) v)
          (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
            (fun i ↦ (hsim i).lt_one) hu hv).2 hs0)
      have hcard : (W_act.card : ℝ) ≤ ((1 + 2 * r₂) / (r₁ * cmin)) ^ d :=
        card_stoppingWords_active_euclidean_le hsim hV_open hV_sub hV_disj
          hr₁ hr₁₂ hball_sub hsub_ball hu x
      calc μ (Metric.closedBall x u)
          = ν (π ⁻¹' Metric.closedBall x u) :=
            Measure.map_apply hπ_meas measurableSet_closedBall
        _ ≤ ν (⋃ v ∈ W_act, PiNat.wordCylinder v) := measure_mono hcov_cyl
        _ ≤ ∑ v ∈ W_act, ν (PiNat.wordCylinder v) := measure_biUnion_finset_le W_act _
        _ ≤ ∑ _v ∈ W_act, ENNReal.ofReal u ^ s :=
            Finset.sum_le_sum fun v hv ↦ hcyl_mass v (Finset.filter_subset _ _ hv)
        _ = ENNReal.ofReal (W_act.card : ℝ) * ENNReal.ofReal u ^ s := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
        _ ≤ C * ENNReal.ofReal u ^ s :=
            mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (hcard.trans (le_max_right 1 _))) zero_le
    have hFrost : IsFrostmanMeasure μ s C 1 := by
      refine isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.ofReal_ne_top fun x ρ hρ1 ↦ ?_
      rcases eq_or_ne ρ 0 with rfl | hρ_ne
      · simp only [NNReal.coe_zero, ENNReal.coe_zero]
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
        · rw [← hs_zero, ENNReal.rpow_zero, mul_one]
          calc μ (Metric.closedBall x 0) ≤ μ Set.univ := measure_mono (subset_univ _)
            _ = ν Set.univ := Measure.map_apply hπ_meas MeasurableSet.univ
            _ = 1 := measure_univ
            _ ≤ C := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal hC1
        · rw [ENNReal.zero_rpow_of_pos hs_pos, mul_zero]
          have hlim :
              Tendsto (fun n : ℕ ↦ C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) ^ s)
                atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
              have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
                (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
                  (tendsto_add_atTop_nat 1)
              rw [← ENNReal.ofReal_zero]
              exact (ENNReal.continuous_ofReal.tendsto 0).comp hpow
            have h2 :
                Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) ^ s) atTop (𝓝 0) := by
              simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hs_pos] using
                ((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp h1
            simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
          refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ ?_
          have hu_mem : (1 / 2 : ℝ) ^ (n + 1) ∈ Ioc (0 : ℝ) 1 :=
            ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
          exact (measure_mono (Metric.closedBall_subset_closedBall hu_mem.1.le)).trans
            (hball_pos x _ hu_mem)
      · rw [← ENNReal.ofReal_coe_nnreal]
        exact hball_pos x (ρ : ℝ)
          ⟨NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hρ_ne), NNReal.coe_le_coe.mpr hρ1⟩
    exact hFrost.ofReal_le_dimH hμ_F

/-- **Moran's Hausdorff Dimension Formula**: under the Open Set Condition `Dynamics.SatisfiesOSC`,
the Hausdorff dimension of the attractor of a finite nonempty contracting-similarity IFS on
`EuclideanSpace ℝ (Fin d)` equals `ENNReal.ofReal (similarityDim c)`. -/
theorem dimH_attractor_eq_similarityDim_of_satisfiesOSC {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    (hosc : SatisfiesOSC w) :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (similarityDim c) := by
  let F := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
    Set (EuclideanSpace ℝ (Fin d)))
  exact le_antisymm
    ((Metric.dimH_le_lowerBoxDim F).trans
      ((Metric.lowerBoxDim_le_upperBoxDim F).trans (upperBoxDim_attractor_le_similarityDim hsim)))
    (similarityDim_le_dimH_attractor_of_satisfiesOSC hsim hosc)

/-- **Moran's Upper Box-Counting Dimension Formula**: under `Dynamics.SatisfiesOSC`, the upper
box-counting dimension of the attractor of a finite nonempty contracting-similarity IFS on
`EuclideanSpace ℝ (Fin d)` equals `ENNReal.ofReal (similarityDim c)`. -/
theorem upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    (hosc : SatisfiesOSC w) :
    Metric.upperBoxDim ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (similarityDim c) := by
  let F := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
    Set (EuclideanSpace ℝ (Fin d)))
  exact le_antisymm (upperBoxDim_attractor_le_similarityDim hsim)
    ((similarityDim_le_dimH_attractor_of_satisfiesOSC hsim hosc).trans
      ((Metric.dimH_le_lowerBoxDim F).trans (Metric.lowerBoxDim_le_upperBoxDim F)))

/-- **Moran's Lower Box-Counting Dimension Formula**: under `Dynamics.SatisfiesOSC`, the lower
box-counting dimension of the attractor of a finite nonempty contracting-similarity IFS on
`EuclideanSpace ℝ (Fin d)` equals `ENNReal.ofReal (similarityDim c)`. -/
theorem lowerBoxDim_attractor_eq_similarityDim_of_satisfiesOSC {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    (hosc : SatisfiesOSC w) :
    Metric.lowerBoxDim ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (similarityDim c) := by
  let F := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
    Set (EuclideanSpace ℝ (Fin d)))
  exact le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim F).trans (upperBoxDim_attractor_le_similarityDim hsim))
    ((similarityDim_le_dimH_attractor_of_satisfiesOSC hsim hosc).trans
      (Metric.dimH_le_lowerBoxDim F))

end MoranTheorem

/-! ### Section 4: Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section EuclideanWitnesses

/-- The middle-third Cantor iterated function system on `EuclideanSpace ℝ (Fin 1)`, given by
$w_0(x) = \frac{1}{3} x$ and $w_1(x) = \frac{1}{3} x + \frac{2}{3} e_0$. -/
@[expose]
noncomputable def cantorEuclideanIFS :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i x ↦ (1 / 3 : ℝ) • x +
    if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (2 / 3 : ℝ)

/-- Definitional equality for `Dynamics.cantorEuclideanIFS`. -/
lemma cantorEuclideanIFS_def :
    cantorEuclideanIFS = fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) ↦
      (1 / 3 : ℝ) • x + if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (2 / 3 : ℝ) :=
  rfl

/-- Pointwise evaluation of `Dynamics.cantorEuclideanIFS`. -/
@[simp, grind =]
lemma cantorEuclideanIFS_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    cantorEuclideanIFS i x =
      (1 / 3 : ℝ) • x + if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (2 / 3 : ℝ) :=
  rfl

/-- Each branch of `Dynamics.cantorEuclideanIFS` is a contracting similarity of ratio $1/3$. -/
theorem isContractingSimilarity_cantorEuclideanIFS (i : Fin 2) :
    IsContractingSimilarity (1 / 3) (cantorEuclideanIFS i) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [cantorEuclideanIFS_apply, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- Positive witness: `Dynamics.cantorEuclideanIFS` satisfies the Open Set Condition on
`EuclideanSpace ℝ (Fin 1)` via the open unit interval $U = \{x : 0 < x_0 < 1\}$. -/
theorem satisfiesOSC_cantorEuclideanIFS : SatisfiesOSC cantorEuclideanIFS := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (PiLp.continuous_apply (p := 2) (fun _ : Fin 1 ↦ ℝ) 0)).inter
      (isOpen_lt (PiLp.continuous_apply (p := 2) (fun _ : Fin 1 ↦ ℝ) 0) continuous_const)
  have hU_bdd : Bornology.IsBounded U := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
  have hcoord : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)),
      (cantorEuclideanIFS i x) 0 = (1 / 3 : ℝ) * x 0 + if i = 0 then 0 else 2 / 3 := by
    intro i x
    simp only [cantorEuclideanIFS_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  refine ⟨U, hU_open, hU_bdd,
    ⟨EuclideanSpace.single 0 (1 / 2), by simp [U]; norm_num⟩, ?_, ?_⟩
  · intro i
    rintro _ ⟨x, hxU, rfl⟩
    have hx0 : 0 < x 0 ∧ x 0 < 1 := hxU
    suffices 0 < (cantorEuclideanIFS i x) 0 ∧ (cantorEuclideanIFS i x) 0 < 1 from this
    rw [hcoord]
    fin_cases i <;> simp <;> constructor <;> linarith [hx0.1, hx0.2]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyU, hxy⟩
    have hx0 : 0 < x 0 ∧ x 0 < 1 := hxU
    have hy0 : 0 < y 0 ∧ y 0 < 1 := hyU
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hxy
    rw [hcoord, hcoord] at h0
    fin_cases i <;> fin_cases j <;> simp at h0
    · exact hij rfl
    · linarith [hx0.2, hy0.1]
    · linarith [hx0.1, hy0.2]
    · exact hij rfl

/-- Positive witness: the Hausdorff dimension of the middle-third Cantor attractor on
`EuclideanSpace ℝ (Fin 1)` is $\log 2 / \log 3$. -/
theorem dimH_attractor_cantorEuclideanIFS :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_cantorEuclideanIFS).attractor :
      Set (EuclideanSpace ℝ (Fin 1))) =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [dimH_attractor_eq_similarityDim_of_satisfiesOSC
      isContractingSimilarity_cantorEuclideanIFS satisfiesOSC_cantorEuclideanIFS,
    similarityDim_const (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  congr 1
  have hlog : -Real.log (1 / 3 : ℝ) = Real.log 3 := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hlog, Fintype.card_fin, Nat.cast_ofNat]

/-- Overlapping two-branch affine similarity IFS on `EuclideanSpace ℝ (Fin 1)` with contraction
ratio $2/3$, given by $w_0(x) = \frac{2}{3} x$ and $w_1(x) = \frac{2}{3} x + \frac{1}{3} e_0$. -/
@[expose]
noncomputable def overlapEuclideanIFS :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i x ↦ (2 / 3 : ℝ) • x +
    if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (1 / 3 : ℝ)

/-- Definitional equality for `Dynamics.overlapEuclideanIFS`. -/
lemma overlapEuclideanIFS_def :
    overlapEuclideanIFS = fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) ↦
      (2 / 3 : ℝ) • x + if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (1 / 3 : ℝ) :=
  rfl

/-- Pointwise evaluation of `Dynamics.overlapEuclideanIFS`. -/
@[simp, grind =]
lemma overlapEuclideanIFS_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    overlapEuclideanIFS i x =
      (2 / 3 : ℝ) • x + if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (1 / 3 : ℝ) :=
  rfl

/-- Each branch of `Dynamics.overlapEuclideanIFS` is a contracting similarity of ratio $2/3$. -/
theorem isContractingSimilarity_overlapEuclideanIFS (i : Fin 2) :
    IsContractingSimilarity (2 / 3) (overlapEuclideanIFS i) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [overlapEuclideanIFS_apply, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]

/-- Negative witness: for the overlapping IFS `Dynamics.overlapEuclideanIFS` on
`EuclideanSpace ℝ (Fin 1)`, the Hausdorff dimension of the attractor is at most $1$ and strictly
less than its similarity dimension $\log 2 / \log(3/2)$. -/
theorem dimH_attractor_overlapEuclideanIFS_lt_similarityDim :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_overlapEuclideanIFS).attractor :
      Set (EuclideanSpace ℝ (Fin 1))) <
      ENNReal.ofReal (similarityDim fun _ : Fin 2 ↦ (2 / 3 : ℝ)) := by
  have hdim_le :
      dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
          isContractingSimilarity_overlapEuclideanIFS).attractor :
        Set (EuclideanSpace ℝ (Fin 1))) ≤ 1 := by
    calc dimH _ ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) :=
        Real.dimH_univ_eq_finrank (EuclideanSpace ℝ (Fin 1))
      _ = 1 := by norm_cast; exact finrank_euclideanSpace_fin
  have hsim_eq :
      similarityDim (fun _ : Fin 2 ↦ (2 / 3 : ℝ)) = Real.log 2 / Real.log (3 / 2) := by
    rw [similarityDim_const (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
    have hlog : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2) := by
      rw [← Real.log_inv (2 / 3 : ℝ), inv_div]
    rw [hlog, Fintype.card_fin, Nat.cast_ofNat]
  have hgt_one : (1 : ℝ) < Real.log 2 / Real.log (3 / 2) := by
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [hsim_eq]
  exact hdim_le.trans_lt
    (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt_one)

/-- Negative witness: `Dynamics.overlapEuclideanIFS` fails the Open Set Condition on
`EuclideanSpace ℝ (Fin 1)` because Moran's dimension formula is strictly violated. -/
theorem not_satisfiesOSC_overlapEuclideanIFS : ¬ SatisfiesOSC overlapEuclideanIFS :=
  fun hosc ↦ dimH_attractor_overlapEuclideanIFS_lt_similarityDim.not_ge
    (similarityDim_le_dimH_attractor_of_satisfiesOSC
      isContractingSimilarity_overlapEuclideanIFS hosc)

end EuclideanWitnesses

end Dynamics
