/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MIsometry.MultiplicationSpectrum
public import PaperLib.Analysis.Matrix.MatrixSequence.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Essential Range Cluster Sets and Moore–Penrose Pseudoinverse Sequences

Connects asymptotic spectral distributions to weak clustering at the essential range of the symbol
and establishes sparse unboundedness of Moore–Penrose pseudoinverse sequences unconditionally under
standard Lean axioms:

1. **Essential range as a weak spectral cluster set**: if `{A_N} ~_λ (h, K)` then the essential
   range `MeasureTheory.essRange h (μ.restrict K)` is a nonempty closed weak eigenvalue cluster set
   (`PaperLib.Matrix.HasEigenvalueDistrib.isWeakEigenvalueClusterSet_essRange`), with
   singular-value analogue
   `PaperLib.Matrix.HasSingularValueDistrib.isWeakSingularValueClusterSet_essRange` for
   `x ↦ ‖h x‖`.
2. **Moore–Penrose pseudoinverse singular values and sparse unboundedness**: explicit two-sided
   unitary SVD formula `PaperLib.Matrix.pinv_eq_of_unitary_mul_diagonal_mul_unitary`,
   singular-value multiset inversion `PaperLib.Matrix.multiset_singularValues_pinv`, exact tail
   identity `PaperLib.Matrix.singularValueCountGt_pinv_eq`, tail bound
   `PaperLib.Matrix.singularValueCountGt_pinv_le`, and the sparse-vanishing-to-sparse-unbounded
   implication `PaperLib.Matrix.IsSparselyVanishing.pinv_isSparselyUnbounded`.

## Main results

- `PaperLib.Matrix.HasEigenvalueDistrib.isWeakEigenvalueClusterSet_essRange`: the essential range
  of `h` on `(K, μ|_K)` is a weak eigenvalue cluster set when `{A_N} ~_λ (h, K)`.
- `PaperLib.Matrix.HasSingularValueDistrib.isWeakSingularValueClusterSet_essRange`: the essential
  range of `x ↦ ‖h x‖` on `(K, μ|_K)` is a weak singular-value cluster set when `{A_N} ~_σ (h, K)`.
- `PaperLib.Matrix.pinv_eq_of_unitary_mul_diagonal_mul_unitary`: explicit Moore–Penrose
  pseudoinverse formula `Vᴴ * diagonal (fun i ↦ (σ i)⁻¹) * Uᴴ` for `A = U * diagonal σ * V`.
- `PaperLib.Matrix.multiset_singularValues_pinv`: singular-value multiset of `A.pinv` equals the
  multiset of `(σ_i(A))⁻¹`.
- `PaperLib.Matrix.singularValueCountGt_pinv_eq`,
  `PaperLib.Matrix.singularValueCountGt_pinv_le`: exact tail identity and upper bound relating
  singular values of `A.pinv` above `M` to singular values of `A` below `1 / M`.
- `PaperLib.Matrix.IsSparselyVanishing.pinv_isSparselyUnbounded`: pseudoinverse sequences of
  sparsely vanishing matrix sequences are sparsely unbounded.

## References

* C. Garoni and S. Serra-Capizzano, *Generalized Locally Toeplitz Sequences: Theory and
  Applications, Vol. I* (2017), Springer, Chapter 5, doi:10.1007/978-3-319-53679-8, ISBN
  978-3-319-53678-1.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapter 1,
  ISBN 0-07-100276-6.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications* (2003),
  Springer, Chapter 1, ISBN 978-0-387-00293-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press, Sections 2.6,
  7.3, ISBN 978-0-521-54823-6.

## Tags

matrix sequence, essential range, cluster set, Moore-Penrose pseudoinverse, singular value
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators CompactlySupported ComplexOrder

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Essential Range as a Weak Spectral Cluster Set -/

section EssRangeCluster

private def compactSetCutoff {E : Type*} [PseudoMetricSpace E] [ProperSpace E] {C : Set E}
    (hC : C.Nonempty) (hCbdd : Bornology.IsBounded C) {ε : ℝ} (hε : 0 < ε) : C_c(E, ℝ) where
  toFun z := max 0 (1 - Metric.infDist z C / ε)
  continuous_toFun := continuous_const.max
    (continuous_const.sub ((Metric.continuous_infDist_pt C).div_const ε))
  hasCompactSupport' := by
    have ⟨s₀, _⟩ := hC
    obtain ⟨R, hR⟩ := hCbdd.subset_closedBall s₀
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall s₀ (max R 0 + ε)) fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    have hlt : Metric.infDist z C < ε := by
      by_contra hge
      push Not at hge
      have hdiv : 1 ≤ Metric.infDist z C / ε := (one_le_div hε).mpr hge
      exact hz (max_eq_left (by linarith))
    obtain ⟨w, hwC, hzw⟩ := (Metric.infDist_lt_iff hC).mp hlt
    have hws₀ : dist w s₀ ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR hwC)).trans (le_max_left R 0)
    exact Metric.mem_closedBall.mpr ((dist_triangle z w s₀).trans (by linarith))

private lemma compactSetCutoff_nonneg {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {C : Set E} (hC : C.Nonempty) (hCbdd : Bornology.IsBounded C) {ε : ℝ} (hε : 0 < ε) (z : E) :
    0 ≤ compactSetCutoff hC hCbdd hε z :=
  le_max_left _ _

private lemma compactSetCutoff_le_one {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {C : Set E} (hC : C.Nonempty) (hCbdd : Bornology.IsBounded C) {ε : ℝ} (hε : 0 < ε) (z : E) :
    compactSetCutoff hC hCbdd hε z ≤ 1 := by
  change max 0 (1 - Metric.infDist z C / ε) ≤ 1
  have hdiv : 0 ≤ Metric.infDist z C / ε := div_nonneg Metric.infDist_nonneg hε.le
  exact max_le zero_le_one (by linarith)

private lemma compactSetCutoff_eq_one_of_mem {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {C : Set E} (hC : C.Nonempty) (hCbdd : Bornology.IsBounded C) {ε : ℝ} (hε : 0 < ε) {z : E}
    (hz : z ∈ C) : compactSetCutoff hC hCbdd hε z = 1 := by
  change max 0 (1 - Metric.infDist z C / ε) = 1
  rw [Metric.infDist_zero_of_mem hz, zero_div, sub_zero, max_eq_right zero_le_one]

private lemma compactSetCutoff_eq_zero_of_not_ball {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {C S : Set E} (hC : C.Nonempty) (hCbdd : Bornology.IsBounded C) (hCS : C ⊆ S) {ε : ℝ}
    (hε : 0 < ε) {z : E} (hz : ¬ ∃ s ∈ S, dist z s < ε) :
    compactSetCutoff hC hCbdd hε z = 0 := by
  change max 0 (1 - Metric.infDist z C / ε) = 0
  have hge : ε ≤ Metric.infDist z C :=
    (Metric.le_infDist hC).mpr fun w hw ↦ not_lt.mp fun hlt ↦ hz ⟨w, hCS hw, hlt⟩
  have hdiv : 1 ≤ Metric.infDist z C / ε := (one_le_div hε).mpr hge
  exact max_eq_left (by linarith)

private lemma exists_cutoff_integral_gt {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    [ProperSpace E] {μ : Measure Ω} {K : Set Ω} (hK0 : 0 < μ K) (hKtop : μ K < ⊤) {g : Ω → E}
    (hgm : AEStronglyMeasurable g (μ.restrict K)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ F : C_c(E, ℝ), (∀ z, F z ≤ 1) ∧
      (∀ z, (¬ ∃ s ∈ MeasureTheory.essRange g (μ.restrict K), dist z s < ε) → F z = 0) ∧
      1 - δ < (μ.real K)⁻¹ * ∫ x in K, F (g x) ∂μ := by
  let S := MeasureTheory.essRange g (μ.restrict K)
  have hν_ne : NeZero (μ.restrict K) := ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hK0.ne'⟩
  have hν_fin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hKtop⟩
  obtain ⟨s₀, hs₀⟩ := MeasureTheory.essRange_nonempty (μ := μ.restrict K) g
  let C : ℕ → Set E := fun n ↦ S ∩ Metric.closedBall s₀ n
  have hC_ne (n : ℕ) : (C n).Nonempty :=
    ⟨s₀, hs₀, Metric.mem_closedBall.mpr (by simp)⟩
  have hC_bdd (n : ℕ) : Bornology.IsBounded (C n) :=
    Metric.isBounded_closedBall.subset inter_subset_right
  let Fseq : ℕ → C_c(E, ℝ) := fun n ↦ compactSetCutoff (hC_ne n) (hC_bdd n) hε
  have hae_S : ∀ᵐ x ∂(μ.restrict K), g x ∈ S := MeasureTheory.ae_mem_essRange g (μ.restrict K)
  have hconv : Tendsto (fun n ↦ ∫ x in K, Fseq n (g x) ∂μ) atTop
      (𝓝 (∫ _x in K, (1 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Fseq n).continuous.comp_aestronglyMeasurable hgm)
      (integrable_const (1 : ℝ))
      (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (compactSetCutoff_nonneg (hC_ne n) (hC_bdd n) hε (g x))]
      exact compactSetCutoff_le_one (hC_ne n) (hC_bdd n) hε (g x)
    · filter_upwards [hae_S] with x hxS
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈dist (g x) s₀⌉₊) fun n hn ↦ ?_
      have hxC : g x ∈ C n := ⟨hxS, Metric.mem_closedBall.mpr
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))⟩
      exact compactSetCutoff_eq_one_of_mem (hC_ne n) (hC_bdd n) hε hxC
  have hKreal_pos : 0 < μ.real K := ENNReal.toReal_pos hK0.ne' hKtop.ne
  have hlim1 : Tendsto (fun n ↦ (μ.real K)⁻¹ * ∫ x in K, Fseq n (g x) ∂μ) atTop (𝓝 1) := by
    have hone : (μ.real K)⁻¹ * ∫ _x in K, (1 : ℝ) ∂μ = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hKreal_pos.ne']
    rw [← hone]
    exact tendsto_const_nhds.mul hconv
  obtain ⟨n, hn⟩ := (hlim1.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))).exists
  exact ⟨Fseq n, compactSetCutoff_le_one (hC_ne n) (hC_bdd n) hε,
    fun z hz ↦ compactSetCutoff_eq_zero_of_not_ball (hC_ne n) (hC_bdd n) inter_subset_left hε hz,
    hn⟩

private lemma sum_map_ite_one_zero_eq_countP {α : Type*} (s : Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (s.map fun z ↦ if p z then (1 : ℝ) else 0).sum = (s.countP p : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons, ih]
    split_ifs <;> push_cast <;> ring

private lemma tendsto_countP_div_zero_of_cutoff {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [ProperSpace E] {μ : Measure Ω} {K : Set Ω}
    (hK0 : 0 < μ K) (hKtop : μ K < ⊤) {g : Ω → E}
    (hgm : AEStronglyMeasurable g (μ.restrict K)) (d : ℕ → ℕ) {M : ℕ → Multiset E}
    (hcard : ∀ N, (M N).card = d N)
    (hlim : ∀ F : C_c(E, ℝ), Tendsto (fun N ↦ ((M N).map F).sum / (d N : ℝ)) atTop
      (𝓝 ((μ.real K)⁻¹ * ∫ x in K, F (g x) ∂μ)))
    {ε : ℝ} (hε : 0 < ε) {p : E → Prop} [DecidablePred p]
    (hp : ∀ z, p z ↔ ¬ ∃ s ∈ MeasureTheory.essRange g (μ.restrict K), dist z s < ε) :
    Tendsto (fun N ↦ ((M N).countP p : ℝ) / (d N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨F, hFle1, hF0, hFint⟩ := exists_cutoff_integral_gt hK0 hKtop hgm hε (half_pos hδ)
  have hF_ev : ∀ᶠ N in atTop, 1 - δ < ((M N).map F).sum / (d N : ℝ) :=
    (hlim F).eventually (Ioi_mem_nhds (by linarith [hFint, hδ]))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hF_ev
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hd0 : d N = 0
  · simp [hd0, hδ]
  · have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    -- Step 1: Bound the outlier count by `d N - ∑ F` using `1_{p} + F ≤ 1`.
    have hpt : ∀ z ∈ M N, ((if p z then (1 : ℝ) else 0) + F z) ≤ 1 := by
      intro z _
      split_ifs with hz
      · rw [hF0 z ((hp z).mp hz), add_zero]
      · rw [zero_add]; exact hFle1 z
    have hsum := Multiset.sum_map_le_sum_map _ _ hpt
    have hsum1 : ((M N).map fun _ ↦ (1 : ℝ)).sum = d N := by simp [hcard N]
    rw [Multiset.sum_map_add, hsum1, sum_map_ite_one_zero_eq_countP] at hsum
    -- Step 2: Divide by `d N > 0` and apply the asymptotic lower bound on the `F`-mean.
    have hdiv_le : ((M N).countP p : ℝ) / (d N : ℝ) ≤ 1 - ((M N).map F).sum / (d N : ℝ) :=
      calc ((M N).countP p : ℝ) / (d N : ℝ)
          ≤ ((d N : ℝ) - ((M N).map F).sum) / (d N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hd_pos.le
        _ = 1 - ((M N).map F).sum / (d N : ℝ) := by rw [sub_div, div_self hd_pos.ne']
    linarith [hN₀ N hN]

/-- If `{A_N}` has asymptotic eigenvalue distribution `(h, K)` (`{A_N} ~_λ (h, K)`), then the
essential range `MeasureTheory.essRange h (μ.restrict K)` is a nonempty closed weak eigenvalue
cluster set for `{A_N}`. -/
theorem HasEigenvalueDistrib.isWeakEigenvalueClusterSet_essRange
    {𝕜 Ω : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} {d : ℕ → ℕ}
    {A : ∀ N, _root_.Matrix (Fin (d N)) (Fin (d N)) 𝕜} {h : Ω → ℂ}
    (hdist : HasEigenvalueDistrib μ K d A h) :
    IsWeakEigenvalueClusterSet d A (MeasureTheory.essRange h (μ.restrict K)) := by
  classical
  rcases hdist with ⟨hK0, hKtop, hm, hlim⟩
  have hν_ne : NeZero (μ.restrict K) := ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hK0.ne'⟩
  refine ⟨MeasureTheory.essRange_nonempty (μ := μ.restrict K) h,
    MeasureTheory.isClosed_essRange h _, fun ε hε ↦ ?_⟩
  have hconv := tendsto_countP_div_zero_of_cutoff hK0 hKtop hm d
    (M := fun N ↦ eigenvalueMultiset (A N))
    (fun N ↦ by simp [card_eigenvalueMultiset])
    (fun F ↦ by simpa [eigMean_def, Fintype.card_fin] using hlim F) hε
    (p := fun z ↦ ¬ ∃ s ∈ MeasureTheory.essRange h (μ.restrict K), dist z s < ε)
    (fun _ ↦ Iff.rfl)
  refine hconv.congr fun N ↦ ?_
  rw [eigenvalueCountOutSet_def]

/-- If `{A_N}` has asymptotic singular-value distribution `(h, K)` (`{A_N} ~_σ (h, K)`), then the
essential range `MeasureTheory.essRange (fun x ↦ ‖h x‖) (μ.restrict K)` is a nonempty closed weak
singular-value cluster set for `{A_N}`. -/
theorem HasSingularValueDistrib.isWeakSingularValueClusterSet_essRange
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} {d : ℕ → ℕ}
    {A : ∀ N, _root_.Matrix (Fin (d N)) (Fin (d N)) 𝕜} {h : Ω → ℂ}
    (hdist : HasSingularValueDistrib μ K d A h) :
    IsWeakSingularValueClusterSet d A
      (MeasureTheory.essRange (fun x ↦ ‖h x‖) (μ.restrict K)) := by
  classical
  rcases hdist with ⟨hK0, hKtop, hm, hlim⟩
  have hν_ne : NeZero (μ.restrict K) := ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hK0.ne'⟩
  refine ⟨MeasureTheory.essRange_nonempty (μ := μ.restrict K) _,
    MeasureTheory.isClosed_essRange _ _, fun ε hε ↦ ?_⟩
  let M : ℕ → Multiset ℝ := fun N ↦
    (Finset.univ : Finset (Fin (d N))).val.map
      fun i : Fin (d N) ↦ (A N).toEuclideanLin.singularValues i
  have hmean (F : C_c(ℝ, ℝ)) (N : ℕ) : ((M N).map F).sum / (d N : ℝ) = svMean F (A N) := by
    rw [svMean_def]
    congr 1
    · simp only [M, Multiset.map_map]
      rw [← Finset.sum_eq_multiset_sum]
      exact Fintype.sum_equiv (finCongr (Fintype.card_fin (d N))).symm _ _ fun i ↦ by simp
    · rw [Fintype.card_fin]
  have hconv := tendsto_countP_div_zero_of_cutoff hK0 hKtop hm.norm d (M := M)
    (fun N ↦ by simp [M]) (fun F ↦ by simpa [hmean F] using hlim F) hε
    (p := fun z ↦ ¬ ∃ s ∈ MeasureTheory.essRange (fun x ↦ ‖h x‖) (μ.restrict K), dist z s < ε)
    (fun _ ↦ Iff.rfl)
  refine hconv.congr fun N ↦ ?_
  simp only [M, singularValueCountOutSet_def, Multiset.countP_map, Finset.card_def,
    Finset.filter_val]

end EssRangeCluster

/-! ### 2. Moore–Penrose Pseudoinverse Singular Values and Sparse Unboundedness -/

section PseudoinverseSU

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isHermitian_diagonal_ofReal {n : ℕ} (f : Fin n → ℝ) :
    (diagonal fun i ↦ (f i : 𝕜)).IsHermitian := by
  rw [IsHermitian]
  ext i j
  simp only [conjTranspose_apply]
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, RCLike.star_def, RCLike.conj_ofReal]
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

/-- Explicit Moore–Penrose pseudoinverse formula for any two-sided unitary diagonal factorization
`A = U * diagonal (fun i ↦ (σ i : 𝕜)) * V`:
`A.pinv = Vᴴ * diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * Uᴴ`. -/
theorem pinv_eq_of_unitary_mul_diagonal_mul_unitary {n : ℕ}
    (A : _root_.Matrix (Fin n) (Fin n) 𝕜) (σ : Fin n → ℝ) (U V : unitaryGroup (Fin n) 𝕜)
    (hA : A = (U : _root_.Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * V) :
    A.pinv = (star V : _root_.Matrix (Fin n) (Fin n) 𝕜) *
      diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) * (star U : _root_.Matrix (Fin n) (Fin n) 𝕜) := by
  set U₀ : _root_.Matrix (Fin n) (Fin n) 𝕜 := U.1
  set V₀ : _root_.Matrix (Fin n) (Fin n) 𝕜 := V.1
  set D : _root_.Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  set D_inv : _root_.Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i ↦ ((σ i)⁻¹ : 𝕜)
  set G : _root_.Matrix (Fin n) (Fin n) 𝕜 := star V₀ * D_inv * star U₀
  have hU_mul : star U₀ * U₀ = 1 := U.property.1
  have hU_mul' : U₀ * star U₀ = 1 := U.property.2
  have hV_mul : star V₀ * V₀ = 1 := V.property.1
  have hV_mul' : V₀ * star V₀ = 1 := V.property.2
  -- Step 1: Verify the diagonal Moore–Penrose equations for `D` and `D_inv`.
  have hDDD : D * D_inv * D = D := by
    ext i j
    simp only [D, D_inv, diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      by_cases h0 : σ i = 0
      · simp [h0]
      · rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_inv_cancel₀ h0, RCLike.ofReal_one,
          one_mul]
    · simp [diagonal_apply_ne _ hij]
  have hDinvDDinv : D_inv * D * D_inv = D_inv := by
    ext i j
    simp only [D, D_inv, diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      by_cases h0 : σ i = 0
      · simp [h0]
      · rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, inv_mul_cancel₀ h0, RCLike.ofReal_one,
          one_mul]
    · simp [diagonal_apply_ne _ hij]
  have hDDinv_herm : (D * D_inv).IsHermitian := by
    have hdiag : D * D_inv = diagonal fun i ↦ ((σ i * (σ i)⁻¹ : ℝ) : 𝕜) := by
      simp [D, D_inv, diagonal_mul_diagonal, RCLike.ofReal_mul]
    rw [hdiag]
    exact isHermitian_diagonal_ofReal _
  have hDinvD_herm : (D_inv * D).IsHermitian := by
    have hdiag : D_inv * D = diagonal fun i ↦ (((σ i)⁻¹ * σ i : ℝ) : 𝕜) := by
      simp [D, D_inv, diagonal_mul_diagonal, RCLike.ofReal_mul]
    rw [hdiag]
    exact isHermitian_diagonal_ofReal _
  -- Step 2: Check all four Penrose equations for `G = V₀ᴴ * D_inv * U₀ᴴ`.
  symm
  rw [eq_pinv_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A * G * A = U₀ * D * (V₀ * star V₀) * D_inv * (star U₀ * U₀) * D * V₀ := by
          simp only [hA, G, _root_.Matrix.mul_assoc]
      _ = U₀ * (D * D_inv * D) * V₀ := by
          rw [hV_mul', _root_.Matrix.mul_one, hU_mul, _root_.Matrix.mul_one]
          simp only [_root_.Matrix.mul_assoc]
      _ = A := by rw [hDDD, hA]
  · calc G * A * G = star V₀ * D_inv * (star U₀ * U₀) * D * (V₀ * star V₀) * D_inv * star U₀ := by
          simp only [hA, G, _root_.Matrix.mul_assoc]
      _ = star V₀ * (D_inv * D * D_inv) * star U₀ := by
          rw [hU_mul, _root_.Matrix.mul_one, hV_mul', _root_.Matrix.mul_one]
          simp only [_root_.Matrix.mul_assoc]
      _ = G := by rw [hDinvDDinv]
  · have hAG : A * G = U₀ * (D * D_inv) * U₀ᴴ := by
      calc A * G = U₀ * D * (V₀ * star V₀) * D_inv * star U₀ := by
            simp only [hA, G, _root_.Matrix.mul_assoc]
        _ = U₀ * (D * D_inv) * U₀ᴴ := by
            rw [hV_mul', _root_.Matrix.mul_one]
            simp only [_root_.Matrix.mul_assoc, star_eq_conjTranspose]
    rw [hAG, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hDDinv_herm.eq]
    simp only [_root_.Matrix.mul_assoc]
  · have hGA : G * A = V₀ᴴ * (D_inv * D) * V₀ := by
      calc G * A = star V₀ * D_inv * (star U₀ * U₀) * D * V₀ := by
            simp only [hA, G, _root_.Matrix.mul_assoc]
        _ = V₀ᴴ * (D_inv * D) * V₀ := by
            rw [hU_mul, _root_.Matrix.mul_one]
            simp only [_root_.Matrix.mul_assoc, star_eq_conjTranspose]
    rw [hGA, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hDinvD_herm.eq]
    simp only [_root_.Matrix.mul_assoc]

/-- The multiset of singular values of `A.pinv` equals the multiset of pointwise inverses
`(σ_i(A))⁻¹` (where `0⁻¹ = 0` in `ℝ`). -/
theorem multiset_singularValues_pinv {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) 𝕜) :
    ((Finset.univ : Finset (Fin n)).val.map
        fun i : Fin n ↦ A.pinv.toEuclideanLin.singularValues i) =
      (Finset.univ : Finset (Fin n)).val.map
        fun i : Fin n ↦ (A.toEuclideanLin.singularValues i)⁻¹ := by
  let σ : Fin n → ℝ := fun i ↦ A.toEuclideanLin.singularValues i
  have hσ_nn (i : Fin n) : 0 ≤ σ i := A.toEuclideanLin.singularValues_nonneg i
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  have hpinv := pinv_eq_of_unitary_mul_diagonal_mul_unitary A σ U V hA
  have hpinv' : A.pinv =
      ((star V : unitaryGroup (Fin n) 𝕜) : _root_.Matrix (Fin n) (Fin n) 𝕜) *
        diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜)) *
        ((star U : unitaryGroup (Fin n) 𝕜) : _root_.Matrix (Fin n) (Fin n) 𝕜) := hpinv
  let π : Fin n ≃ Fin n := Tuple.sort fun i : Fin n ↦ OrderDual.toDual ((σ i)⁻¹)
  have hnorm (i : Fin n) : ‖((σ i)⁻¹ : 𝕜)‖ = (σ i)⁻¹ := by
    rw [← RCLike.ofReal_inv, RCLike.norm_of_nonneg (inv_nonneg.mpr (hσ_nn i))]
  have hanti : Antitone fun k : Fin n ↦ ‖((σ (π k))⁻¹ : 𝕜)‖ := by
    intro k₁ k₂ hk
    simp only [hnorm]
    exact Tuple.monotone_sort (fun i : Fin n ↦ OrderDual.toDual ((σ i)⁻¹)) hk
  have hsv_eq (k : Fin n) : A.pinv.toEuclideanLin.singularValues k = (σ (π k))⁻¹ := by
    rw [hpinv', singularValues_toEuclideanLin_mul_unitary,
      singularValues_toEuclideanLin_unitary_mul, toEuclideanLin_eq_toLin_orthonormal]
    simpa [hnorm] using
      _root_.Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) 𝕜)
        (fun i ↦ ((σ i)⁻¹ : 𝕜)) π hanti k
  simp_rw [hsv_eq]
  have hmap : (Finset.univ : Finset (Fin n)).val.map (fun k ↦ (σ (π k))⁻¹) =
      ((Finset.univ : Finset (Fin n)).val.map π).map (fun i ↦ (σ i)⁻¹) := by
    rw [Multiset.map_map]; rfl
  rw [hmap]
  have huniv : (Finset.univ : Finset (Fin n)).val.map π = (Finset.univ : Finset (Fin n)).val :=
    congrArg Finset.val (Finset.map_univ_equiv π)
  rw [huniv]

/-- For `M > 0`, the number of singular values of `A.pinv` strictly exceeding `M` equals the number
of positive singular values of `A` strictly below `1 / M`. -/
theorem singularValueCountGt_pinv_eq {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) 𝕜)
    {M : ℝ} (hM : 0 < M) :
    singularValueCountGt A.pinv M =
      #{i : Fin n | 0 < A.toEuclideanLin.singularValues i ∧
        A.toEuclideanLin.singularValues i < 1 / M} := by
  have hm := congrArg (Multiset.countP fun x : ℝ ↦ M < x) (multiset_singularValues_pinv A)
  have hcnt1 : ((Finset.univ : Finset (Fin n)).val.map
      (fun i : Fin n ↦ A.pinv.toEuclideanLin.singularValues i)).countP (fun x ↦ M < x) =
      singularValueCountGt A.pinv M := by
    rw [Multiset.countP_map, singularValueCountGt_def]
    simp [Finset.card_def, Finset.filter_val]
  have hcnt2 : ((Finset.univ : Finset (Fin n)).val.map
      (fun i : Fin n ↦ (A.toEuclideanLin.singularValues i)⁻¹)).countP (fun x ↦ M < x) =
      #{i : Fin n | 0 < A.toEuclideanLin.singularValues i ∧
        A.toEuclideanLin.singularValues i < 1 / M} := by
    rw [Multiset.countP_map]
    simp only [← Finset.filter_val, ← Finset.card_def]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_div]
    set s : ℝ := A.toEuclideanLin.singularValues i
    exact ⟨fun hgt ↦
        have hpos : 0 < s := inv_pos.mp (hM.trans hgt)
        ⟨hpos, (lt_inv_comm₀ hM hpos).mp hgt⟩,
      fun ⟨hpos, hlt⟩ ↦ (lt_inv_comm₀ hpos hM).mp hlt⟩
  omega

/-- For `M > 0`, `singularValueCountGt A.pinv M ≤ singularValueCountLt A (1 / M)`. -/
theorem singularValueCountGt_pinv_le {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) 𝕜)
    {M : ℝ} (hM : 0 < M) :
    singularValueCountGt A.pinv M ≤ singularValueCountLt A (1 / M) := by
  rw [singularValueCountGt_pinv_eq A hM, singularValueCountLt_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2

/-- If a matrix sequence `{A_N}` is sparsely vanishing (`IsSparselyVanishing d A`), then its
Moore–Penrose pseudoinverse sequence `{(A N).pinv}` is sparsely unbounded
(`IsSparselyUnbounded d (fun N ↦ (A N).pinv)`). -/
theorem IsSparselyVanishing.pinv_isSparselyUnbounded {d : ℕ → ℕ}
    {A : ∀ N, _root_.Matrix (Fin (d N)) (Fin (d N)) 𝕜} (hsv : IsSparselyVanishing d A) :
    IsSparselyUnbounded d (fun N ↦ (A N).pinv) := by
  rcases hsv with ⟨r, hr, hM_sv⟩
  refine ⟨r, hr, fun M hM ↦ ?_⟩
  obtain ⟨n_M, hn_M⟩ := hM_sv M hM
  refine ⟨n_M, fun N hN ↦ (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (singularValueCountGt_pinv_le (A N) hM)) (Nat.cast_nonneg _)).trans
      (hn_M N hN)⟩

end PseudoinverseSU

end PaperLib.Matrix

end
