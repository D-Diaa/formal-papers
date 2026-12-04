module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinLeibniz
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.Sobolev.EuclidBoxSobolev

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Rigid Coordinate Changes, Zero-Extension, and Boundary Chart Extension

This module establishes dimension-generic rigid Euclidean coordinate-change invariance and
zero-extension across positive support gaps for distributional Sobolev jets and Gagliardo
seminorms on $\mathbb{R}^n$, together with localized integer and fractional Stein Sobolev
extensions through a boundary graph chart on $\mathbb{R}^3$.

## Main declarations

* `PaperLib.MeasureTheory.boundaryGraphChartToCoordEquiv`,
  `PaperLib.MeasureTheory.boundaryGraphChartFromCoordEquiv`: `AffineIsometryEquiv`
  representations of `BoundaryGraphChart n` coordinate maps in arbitrary dimension $n$.
* `PaperLib.MeasureTheory.gagliardoSeminorm_comp_affineIsometryEquiv`,
  `PaperLib.MeasureTheory.gagliardoSqIntegral_comp_affineIsometryEquiv`,
  `PaperLib.MeasureTheory.hasMultiIndexWeakDerivOn_comp_affineIsometryEquiv`,
  `PaperLib.MeasureTheory.hasRealSobolevJetOn_comp_affineIsometryEquiv`: rigid Euclidean
  coordinate-change invariance of weak Sobolev jets, $L^2$ norms, and Gagliardo seminorms
  with constants uniform over all affine isometries.
* `PaperLib.MeasureTheory.hasMultiIndexWeakDerivOn_indicator_of_cutoff`,
  `PaperLib.MeasureTheory.hasRealSobolevJetOn_indicator_of_cutoff`,
  `PaperLib.MeasureTheory.gagliardoSeminorm_indicator_le`,
  `PaperLib.MeasureTheory.gagliardoSqIntegral_indicator_le`,
  `PaperLib.MeasureTheory.hasMultiIndexWeakDerivOn_interior_zeroExt`,
  `PaperLib.MeasureTheory.hasRealSobolevJetOn_interior_zeroExt`: unified zero-extension across
  positive support gaps for weak jets and Gagliardo seminorms in arbitrary dimension $n$ and in
  $\mathbb{R}^3$.
* `PaperLib.MeasureTheory.fromCoord_preimage_inter_ball_eq`,
  `PaperLib.MeasureTheory.hasRealSobolevJetOn_boundaryChart_ext_frac`,
  `PaperLib.MeasureTheory.hasRealSobolevJetOn_boundaryChart_ext_int`: chart domain
  identification in arbitrary dimension $n$ and localized fractional/integer Stein Sobolev
  extension through a single `BoundaryGraphChart 3`.
-/

public section

noncomputable section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

section SteinChartLocalization

/-! ### Part 1: Rigid Affine-Isometry Coordinate Changes in Arbitrary Dimension -/

/-- Forward rigid chart coordinate map `C.toCoord` as an `AffineIsometryEquiv` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def boundaryGraphChartToCoordEquiv {n : ℕ} (C : BoundaryGraphChart n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (AffineIsometryEquiv.vaddConst ℝ (-C.center)).trans C.rotation.toAffineIsometryEquiv

/-- Inverse rigid chart coordinate map `C.fromCoord` as an `AffineIsometryEquiv` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def boundaryGraphChartFromCoordEquiv {n : ℕ} (C : BoundaryGraphChart n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (boundaryGraphChartToCoordEquiv C).symm

/-- Coercion of `boundaryGraphChartToCoordEquiv C` equals `C.toCoord`. -/
@[simp, grind =] theorem coe_boundaryGraphChartToCoordEquiv {n : ℕ} (C : BoundaryGraphChart n) :
    ⇑(boundaryGraphChartToCoordEquiv C) = C.toCoord := by
  ext x
  simp [boundaryGraphChartToCoordEquiv, BoundaryGraphChart.toCoord_apply, vadd_eq_add,
    sub_eq_add_neg]

/-- Coercion of `boundaryGraphChartFromCoordEquiv C` equals `C.fromCoord`. -/
@[simp, grind =] theorem coe_boundaryGraphChartFromCoordEquiv {n : ℕ} (C : BoundaryGraphChart n) :
    ⇑(boundaryGraphChartFromCoordEquiv C) = C.fromCoord := by
  funext y
  apply (boundaryGraphChartToCoordEquiv C).injective
  simp [boundaryGraphChartFromCoordEquiv, coe_boundaryGraphChartToCoordEquiv, C.toCoord_fromCoord]

/-- Symmetry of `boundaryGraphChartToCoordEquiv C`. -/
@[simp] theorem boundaryGraphChartToCoordEquiv_symm {n : ℕ} (C : BoundaryGraphChart n) :
    (boundaryGraphChartToCoordEquiv C).symm = boundaryGraphChartFromCoordEquiv C := rfl

/-- Symmetry of `boundaryGraphChartFromCoordEquiv C`. -/
@[simp] theorem boundaryGraphChartFromCoordEquiv_symm {n : ℕ} (C : BoundaryGraphChart n) :
    (boundaryGraphChartFromCoordEquiv C).symm = boundaryGraphChartToCoordEquiv C := rfl

private lemma affineIsometryEquiv_eq_add {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ e.linearIsometryEquiv y + e 0 := funext fun x ↦ by
  have h := e.map_vadd (0 : EuclideanSpace ℝ (Fin n)) x
  rw [vadd_eq_add, vadd_eq_add, add_zero] at h
  exact h

private lemma affineIsometryEquiv_hasFDerivAt {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearMap x := by
  rw [affineIsometryEquiv_eq_add e]
  exact e.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.add_const (e 0)

private lemma affineIsometryEquiv_contDiff {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) : ContDiff ℝ ∞ e := by
  rw [affineIsometryEquiv_eq_add e]
  exact e.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const

private lemma affineIsometryEquiv_measurePreserving {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving e volume volume := by
  rw [affineIsometryEquiv_eq_add e]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

private lemma affineIsometryEquiv_measurableEmbedding {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) : MeasurableEmbedding e :=
  e.toHomeomorph.toMeasurableEquiv.measurableEmbedding

/-- Exact invariance of `gagliardoSeminorm` under any `AffineIsometryEquiv` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem gagliardoSeminorm_comp_affineIsometryEquiv {n : ℕ} (d : ℕ) (s p : ℝ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoSeminorm d s p (e ⁻¹' Ω) volume (u ∘ e) = gagliardoSeminorm d s p Ω volume u := by
  rw [gagliardoSeminorm_apply, gagliardoSeminorm_apply,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' Ω)) (volume.restrict Ω) :=
    (affineIsometryEquiv_measurePreserving e).restrict_preimage_emb
      (affineIsometryEquiv_measurableEmbedding e) Ω
  have hmp2 := hmp.prod hmp
  have hemb2 := (affineIsometryEquiv_measurableEmbedding e).prodMap
    (affineIsometryEquiv_measurableEmbedding e)
  rw [← hmp2.lintegral_comp_emb hemb2]
  congr 1
  refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
  simp only [Function.comp_apply, Prod.map_apply, gagliardoDiffQuotient_apply]
  rw [show ‖e x - e y‖ = ‖x - y‖ by simpa [dist_eq_norm] using e.isometry.dist_eq x y]

/-- Exact invariance of `gagliardoSqIntegral` under any `AffineIsometryEquiv` on $\mathbb{R}^3$. -/
theorem gagliardoSqIntegral_comp_affineIsometryEquiv (σ : ℝ) (e : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    (Ω : Set Euclid3) (u : Euclid3 → ℝ) :
    gagliardoSqIntegral σ (e ⁻¹' Ω) (u ∘ e) = gagliardoSqIntegral σ Ω u := by
  rw [← gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral,
    ← gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral, gagliardoSeminorm_comp_affineIsometryEquiv]

private lemma euclidCoordDeriv_comp_affineIsometryEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (i : Fin n) {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidCoordDeriv i (fun y ↦ ψ (e y)) x =
      ∑ j : Fin n, (e.linearIsometryEquiv (EuclideanSpace.single i 1) j) *
        euclidCoordDeriv j ψ (e x) := by
  have hfd := ((hψ.differentiable (by simp) _).hasFDerivAt).comp x
    (affineIsometryEquiv_hasFDerivAt e x)
  rw [euclidCoordDeriv_apply]
  change fderiv ℝ (ψ ∘ e) x (EuclideanSpace.single i 1) = _
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
  have hbasis : e.linearIsometryEquiv (EuclideanSpace.single i 1) =
      ∑ j : Fin n, (e.linearIsometryEquiv (EuclideanSpace.single i 1) j) •
        EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ ψ (e x) (e.linearIsometryEquiv (EuclideanSpace.single i 1)) = _
  conv_lhs => rw [hbasis, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, euclidCoordDeriv_apply]

private lemma abs_linearIsometryEquiv_basis_entry_le_one {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    |A (EuclideanSpace.single i 1) j| ≤ 1 := by
  have h1 := PiLp.norm_apply_le (A (EuclideanSpace.single i 1)) j
  have h2 : ‖A (EuclideanSpace.single i 1)‖ = 1 := by
    rw [A.norm_map, PiLp.norm_single]; norm_num
  linarith [Real.norm_eq_abs (A (EuclideanSpace.single i 1) j)]

private lemma euclidMultiIndexDeriv_zero_fun {n : ℕ} (α : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : euclidMultiIndexDeriv α (fun _ ↦ (0 : ℝ)) x = 0 := by
  rw [show (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = (0 : ℝ) • (fun _ ↦ 1) by ext _; simp,
    euclidMultiIndexDeriv_const_smul α 0 contDiff_const]; simp

private lemma exists_steinPeel_mIdx_gen {n k : ℕ} {α : Fin n → ℕ}
    (hα : multiIndexAbs α = k + 1) :
    ∃ (i : Fin n) (α' : Fin n → ℕ), α = α' + unitMultiIndex i ∧ multiIndexAbs α' = k := by
  have hne : ∃ i : Fin n, 0 < α i := by
    by_contra hall; push Not at hall
    have h0 : multiIndexAbs α = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i, _⟩ := hne
  have heq : Function.update α i (α i - 1) + unitMultiIndex i = α := by
    ext j; by_cases hj : j = i <;> simp [hj, unitMultiIndex_self, unitMultiIndex_of_ne]; omega
  refine ⟨i, Function.update α i (α i - 1), heq.symm, ?_⟩
  have hadd := multiIndexAbs_add (Function.update α i (α i - 1)) (unitMultiIndex i)
  rw [heq, multiIndexAbs_unitMultiIndex, hα] at hadd; omega

private lemma multiIndicesEq_zero_eq_singleton (n : ℕ) :
    (Finset.univ : Finset (multiIndicesEq n 0)) = {⟨0, by simp⟩} := by
  ext γ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i
  have hle : γ.1 i ≤ ∑ j : Fin n, γ.1 j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hγ0 := mem_multiIndicesEq.mp γ.2; rw [multiIndexAbs_apply] at hγ0
  simp only [Pi.zero_apply]; omega

private lemma exists_euclidMultiIndexDeriv_comp_affineIsometryEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∀ (k : ℕ) (α : Fin n → ℕ) (_hα : multiIndexAbs α = k),
      ∃ d : multiIndicesEq n k → ℝ,
        (∀ γ, |d γ| ≤ (n : ℝ) ^ k) ∧
        ∀ (ψ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ ψ →
          ∀ x : EuclideanSpace ℝ (Fin n),
            euclidMultiIndexDeriv α (fun y ↦ ψ (e y)) x =
              ∑ γ : multiIndicesEq n k, d γ * euclidMultiIndexDeriv γ.1 ψ (e x) := by
  intro k; induction k with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i
      have hle : α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [← multiIndexAbs_apply, hα] at hle; simp only [Pi.zero_apply]; omega
    refine ⟨fun _ ↦ 1, fun _ ↦ by simp, fun ψ _ x ↦ ?_⟩
    rw [multiIndicesEq_zero_eq_singleton, Finset.sum_singleton, hα0]
    simp [euclidMultiIndexDeriv_zero]
  | succ k ih =>
    intro α hα
    obtain ⟨i, α', hα_eq, hα'_abs⟩ := exists_steinPeel_mIdx_gen hα
    obtain ⟨d', hd'_bd, hd'⟩ := ih α' hα'_abs
    let a : Fin n → ℝ := fun j ↦ e.linearIsometryEquiv (EuclideanSpace.single i 1) j
    have ha_bd : ∀ j : Fin n, |a j| ≤ 1 := fun j ↦
      abs_linearIsometryEquiv_basis_entry_le_one e.linearIsometryEquiv i j
    have hdec_eq : ∀ (γ : multiIndicesEq n (k + 1)) (j : Fin n), 0 < γ.1 j →
        multiIndexAbs (Function.update γ.1 j (γ.1 j - 1)) = k := fun γ j hgj ↦ by
      have hadd : Function.update γ.1 j (γ.1 j - 1) + unitMultiIndex j = γ.1 := by
        ext l; by_cases hl : l = j
        · subst hl; simp [unitMultiIndex_self]; omega
        · simp [Function.update_of_ne hl, unitMultiIndex_of_ne hl]
      have h1 := multiIndexAbs_add (Function.update γ.1 j (γ.1 j - 1)) (unitMultiIndex j)
      rw [hadd, multiIndexAbs_unitMultiIndex, mem_multiIndicesEq.mp γ.2] at h1; omega
    let d : multiIndicesEq n (k + 1) → ℝ := fun γ ↦
      ∑ j : Fin n, if h : 0 < γ.1 j then
        a j * d' ⟨Function.update γ.1 j (γ.1 j - 1), mem_multiIndicesEq.mpr (hdec_eq γ j h)⟩
      else 0
    have hd_bd : ∀ γ, |d γ| ≤ (n : ℝ) ^ (k + 1) := fun γ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((n : ℝ) ^ k)
        fun j _ ↦ by
          split_ifs
          · rw [abs_mul]
            exact (mul_le_mul (ha_bd j) (hd'_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          · rw [abs_zero]; positivity).trans_eq (by
            rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']))
    refine ⟨d, hd_bd, fun ψ hψ x ↦ ?_⟩
    have hα_peel : α i = α' i + 1 := by simpa [unitMultiIndex_self] using congrFun hα_eq i
    have hα_upd : Function.update α i (α' i) = α' := by
      ext j; by_cases hj : j = i <;> simp [hj, unitMultiIndex_of_ne, congrFun hα_eq]
    have h1 : euclidMultiIndexDeriv α (fun y ↦ ψ (e y)) x =
        euclidMultiIndexDeriv α' (euclidCoordDeriv i (fun y ↦ ψ (e y))) x := by
      have hp := euclidMultiIndexDeriv_peel i hα_peel
        ((hψ.comp (affineIsometryEquiv_contDiff e)).of_le (by simp))
      rw [hα_upd] at hp; exact congrFun hp x
    have h2 : euclidCoordDeriv i (fun y ↦ ψ (e y)) =
        fun y ↦ ∑ j : Fin n, a j * euclidCoordDeriv j ψ (e y) :=
      funext (euclidCoordDeriv_comp_affineIsometryEquiv e i hψ)
    have hlin_sum : ∀ (s : Finset (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j ∈ s, ContDiff ℝ ∞ (f j)) →
        euclidMultiIndexDeriv α' (fun y ↦ ∑ j ∈ s, f j y) x =
          ∑ j ∈ s, euclidMultiIndexDeriv α' (f j) x := by
      intro s f hf; induction s using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty]; exact euclidMultiIndexDeriv_zero_fun α' x
      | cons j s hj ihs =>
        rw [show (fun y ↦ ∑ l ∈ Finset.cons j s hj, f l y) =
          f j + fun l ↦ ∑ i ∈ s, f i l from funext fun y ↦ Finset.sum_cons _, Finset.sum_cons]
        have hadd_f := congrFun (euclidMultiIndexDeriv_add α'
          ((hf j (Finset.mem_cons_self j s)).of_le (by simp))
          ((ContDiff.sum fun l hl ↦ hf l (Finset.mem_cons_of_mem hl)).of_le (by simp))) x
        exact hadd_f.trans (by simp [ihs fun l hl ↦ hf l (Finset.mem_cons_of_mem hl)])
    rw [h1, h2, hlin_sum Finset.univ (fun j y ↦ a j * euclidCoordDeriv j ψ (e y))
      (fun j _ ↦ contDiff_const.mul ((contDiff_euclidCoordDeriv j (hψ.of_le (by simp))).comp
        (affineIsometryEquiv_contDiff e)))]
    have hstep : ∑ j : Fin n,
          euclidMultiIndexDeriv α' (fun y ↦ a j * euclidCoordDeriv j ψ (e y)) x =
        ∑ j : Fin n, ∑ γ' : multiIndicesEq n k,
          (a j * d' γ') * euclidMultiIndexDeriv (γ'.1 + unitMultiIndex j) ψ (e x) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomp := (contDiff_euclidCoordDeriv j (hψ.of_le (by simp))).comp
        (affineIsometryEquiv_contDiff e)
      have hsmul := congrFun
        (euclidMultiIndexDeriv_const_smul α' (a j) (hcomp.of_le (by simp))) x
      change euclidMultiIndexDeriv α' (a j • (euclidCoordDeriv j ψ ∘ e)) x = _
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
      change a j * euclidMultiIndexDeriv α' (fun y ↦ euclidCoordDeriv j ψ (e y)) x = _
      rw [hd' (euclidCoordDeriv j ψ) (contDiff_euclidCoordDeriv j (hψ.of_le (by simp))) x,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ' _ ↦ ?_
      have hj_upd : Function.update (γ'.1 + unitMultiIndex j) j (γ'.1 j) = γ'.1 := by
        ext l; by_cases hl : l = j <;> simp [hl, unitMultiIndex_of_ne]
      have hp := euclidMultiIndexDeriv_peel j (by simp [unitMultiIndex_self] :
        (γ'.1 + unitMultiIndex j) j = γ'.1 j + 1) (hψ.of_le (by simp))
      rw [hj_upd] at hp; rw [← mul_assoc, ← congrFun hp (e x)]
    rw [hstep]
    have hrhs : ∑ γ : multiIndicesEq n (k + 1), d γ * euclidMultiIndexDeriv γ.1 ψ (e x)
        = ∑ j : Fin n, ∑ γ ∈ Finset.univ.filter (fun γ : multiIndicesEq n (k + 1) ↦ 0 < γ.1 j),
          (if h : 0 < γ.1 j then
            a j * d' ⟨Function.update γ.1 j (γ.1 j - 1), mem_multiIndicesEq.mpr (hdec_eq γ j h)⟩
          else 0) * euclidMultiIndexDeriv γ.1 ψ (e x) := by
      simp_rw [d, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Eq.symm (Finset.sum_subset (Finset.filter_subset _ _)
        fun γ _ hnot ↦ by
          have h0 : ¬ 0 < γ.1 j := by simpa using hnot
          simp [h0])
    rw [hrhs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let fallback : multiIndicesEq n k := ⟨α', mem_multiIndicesEq.mpr hα'_abs⟩
    refine Finset.sum_nbij'
      (fun γ' : multiIndicesEq n k ↦ (⟨γ'.1 + unitMultiIndex j, mem_multiIndicesEq.mpr
        (by rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex, mem_multiIndicesEq.mp γ'.2])⟩ :
        multiIndicesEq n (k + 1)))
      (fun γ : multiIndicesEq n (k + 1) ↦
        if h : 0 < γ.1 j then
          ⟨Function.update γ.1 j (γ.1 j - 1), mem_multiIndicesEq.mpr (hdec_eq γ j h)⟩
        else fallback)
      (fun γ' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp only [Pi.add_apply, unitMultiIndex_self]; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun γ' _ ↦ ?_) (fun γ hγ ↦ ?_) (fun γ' _ ↦ ?_)
    · have hpos : 0 < (γ'.1 + unitMultiIndex j) j := by simp [unitMultiIndex_self]
      simp only [hpos, ↓reduceDIte]; ext l; by_cases hl : l = j
      · subst hl; simp [unitMultiIndex_self]
      · simp [Function.update_of_ne hl, unitMultiIndex_of_ne hl]
    · have hpos : 0 < γ.1 j := (Finset.mem_filter.mp hγ).2
      simp only [hpos, ↓reduceDIte]; ext l; by_cases hl : l = j
      · subst hl; simp [unitMultiIndex_self]; omega
      · simp [Function.update_of_ne hl, unitMultiIndex_of_ne hl]
    · have hpos : 0 < (γ'.1 + unitMultiIndex j) j := by simp [unitMultiIndex_self]
      have hupd : Function.update (γ'.1 + unitMultiIndex j) j
          ((γ'.1 + unitMultiIndex j) j - 1) = γ'.1 := by
        ext l; by_cases hl : l = j <;> simp [hl, unitMultiIndex_self, unitMultiIndex_of_ne]
      simp only [hpos, ↓reduceDIte]
      congr 3; apply Subtype.ext; exact hupd.symm

private lemma memLp_finset_sum_gen {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma lpNorm_finset_sum_le_gen {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    lpNorm (fun x ↦ ∑ i ∈ s, f i x) 2 μ ≤ ∑ i ∈ s, lpNorm (f i) 2 μ := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from by ext x; simp]; simp_rw [← toReal_eLpNorm]
  have hle := eLpNorm_sum_le (s := s) (f := f) (μ := μ) one_le_two
  have hne : ∑ i ∈ s, eLpNorm (f i) 2 μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i hi ↦ (hf i hi).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hne hle).trans_eq
    (ENNReal.toReal_sum fun i hi ↦ (hf i hi).eLpNorm_ne_top)

private lemma aemeasurable_gagliardoDiffQuotient_sq_gen {n : ℕ} (d : ℕ) (σ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) :
    AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖gagliardoDiffQuotient d σ 2 u z‖ₑ ^ (2 : ℝ))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have h1 := hu.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict Ω) (ν := volume.restrict Ω))
  have h2 := hu.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω) (ν := volume.restrict Ω))
  have hden : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.1 - z.2‖ ^ (((d : ℝ) + σ * 2) / 2)) :=
    ((continuous_fst.sub continuous_snd).norm.measurable).pow_const _
  simp_rw [gagliardoDiffQuotient_apply]
  exact ((h1.sub h2).div hden.aemeasurable).eNorm.pow_const (2 : ℝ)

private lemma gagliardoSeminorm_rpow_two_eq {n : ℕ} (d : ℕ) (σ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoSeminorm d σ 2 Ω volume u ^ (2 : ℝ) =
      ∫⁻ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖gagliardoDiffQuotient d σ 2 u z‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict Ω).prod (volume.restrict Ω)) := by
  rw [gagliardoSeminorm_apply, eLpNorm'_eq_lintegral_eNorm,
    one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]

private lemma gagliardoSeminorm_rpow_two_finsetSum_le {n : ℕ} (d : ℕ) {ι : Type*}
    (s : Finset ι) (σ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {u : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ i ∈ s, AEMeasurable (u i) (volume.restrict Ω)) :
    gagliardoSeminorm d σ 2 Ω volume (fun x ↦ ∑ i ∈ s, u i x) ^ (2 : ℝ) ≤
      (s.card : ℝ≥0∞) * ∑ i ∈ s, gagliardoSeminorm d σ 2 Ω volume (u i) ^ (2 : ℝ) := by
  simp_rw [gagliardoSeminorm_rpow_two_eq]
  have hpt : ∀ z, ‖gagliardoDiffQuotient d σ 2 (fun x ↦ ∑ i ∈ s, u i x) z‖ₑ ^ (2 : ℝ) ≤
      (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖gagliardoDiffQuotient d σ 2 (u i) z‖ₑ ^ (2 : ℝ) := fun z ↦ by
    have hdiff : gagliardoDiffQuotient d σ 2 (fun x ↦ ∑ i ∈ s, u i x) z =
        ∑ i ∈ s, gagliardoDiffQuotient d σ 2 (u i) z := by
      simp only [gagliardoDiffQuotient_apply, ← Finset.sum_sub_distrib, Finset.sum_div]
    rw [hdiff]
    calc ‖∑ i ∈ s, gagliardoDiffQuotient d σ 2 (u i) z‖ₑ ^ (2 : ℝ)
        ≤ (∑ i ∈ s, ‖gagliardoDiffQuotient d σ 2 (u i) z‖ₑ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (eNorm_sum_le _ _) (by norm_num)
      _ = ENNReal.ofReal ((∑ i ∈ s, ‖gagliardoDiffQuotient d σ 2 (u i) z‖) ^ 2) := by
          simp only [← ofReal_norm, ENNReal.rpow_two,
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _),
            ← ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      _ ≤ ENNReal.ofReal ((s.card : ℝ) * ∑ i ∈ s, ‖gagliardoDiffQuotient d σ 2 (u i) z‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ))
            (fun i ↦ ‖gagliardoDiffQuotient d σ 2 (u i) z‖)
      _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖gagliardoDiffQuotient d σ 2 (u i) z‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
          congr 2; ext i; rw [ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm, ENNReal.rpow_two]
  calc ∫⁻ z, ‖gagliardoDiffQuotient d σ 2 (fun x ↦ ∑ i ∈ s, u i x) z‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict Ω).prod (volume.restrict Ω))
      ≤ ∫⁻ z, (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖gagliardoDiffQuotient d σ 2 (u i) z‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict Ω).prod (volume.restrict Ω)) := lintegral_mono hpt
    _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, ∫⁻ z, ‖gagliardoDiffQuotient d σ 2 (u i) z‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict Ω).prod (volume.restrict Ω)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top s.card)]
        congr 1; exact lintegral_finset_sum_ae s fun i hi ↦
          aemeasurable_gagliardoDiffQuotient_sq_gen d σ Ω (hu i hi)

private lemma gagliardoSeminorm_rpow_two_smul {n : ℕ} (d : ℕ) (σ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoSeminorm d σ 2 Ω volume (fun x ↦ c * u x) ^ (2 : ℝ) =
      ENNReal.ofReal (c ^ 2) * gagliardoSeminorm d σ 2 Ω volume u ^ (2 : ℝ) := by
  rw [gagliardoSeminorm_rpow_two_eq, gagliardoSeminorm_rpow_two_eq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
  simp only [gagliardoDiffQuotient_apply, ← mul_sub, mul_div_assoc, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg c),
    Real.norm_eq_abs, sq_abs]

/-- Dimension-generic pullback of an $H^m(\Omega)$ weak-derivative jet under any
`AffineIsometryEquiv` on `EuclideanSpace ℝ (Fin n)`, with uniform order-preserving $L^2$ and
Gagliardo seminorm bounds depending only on `n` and `m` (independent of `e`). -/
theorem hasMultiIndexWeakDerivOn_comp_affineIsometryEquiv {n : ℕ} (m : ℕ) :
    ∃ C ≥ 0, ∀ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (U : multiIndicesLe n m → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ α : multiIndicesLe n m,
        HasMultiIndexWeakDerivOn Ω α.1 u (U α) ∧ MemLp (U α) 2 (volume.restrict Ω)) →
      (U ⟨0, by simp⟩ =ᵐ[volume.restrict Ω] u) →
      ∃ U' : multiIndicesLe n m → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ α : multiIndicesLe n m,
          HasMultiIndexWeakDerivOn (e ⁻¹' Ω) α.1 (u ∘ e) (U' α) ∧
            MemLp (U' α) 2 (volume.restrict (e ⁻¹' Ω))) ∧
        (U' ⟨0, by simp⟩ =ᵐ[volume.restrict (e ⁻¹' Ω)] (u ∘ e)) ∧
        (∀ y : EuclideanSpace ℝ (Fin n),
          (∀ β : multiIndicesLe n m, U β (e y) = 0) →
          ∀ α : multiIndicesLe n m, U' α y = 0) ∧
        (∀ (k : ℕ) (hk : k ≤ m) (α : multiIndicesLe n m), multiIndexAbs α.1 = k →
          lpNorm (U' α) 2 (volume.restrict (e ⁻¹' Ω)) ≤
            C * ∑ γ : multiIndicesEq n k,
              lpNorm (U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans hk)⟩) 2 (volume.restrict Ω)) ∧
        ∀ (d : ℕ) (σ : ℝ) (α : multiIndicesEq n m),
          gagliardoSeminorm d σ 2 (e ⁻¹' Ω) volume
              (U' ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩) ^ (2 : ℝ) ≤
            ENNReal.ofReal C * ∑ γ : multiIndicesEq n m,
              gagliardoSeminorm d σ 2 Ω volume
                (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) ^ (2 : ℝ) := by
  let C1 : ℝ := ∑ α : multiIndicesLe n m,
    ∑ _γ : multiIndicesEq n (multiIndexAbs α.1), (n : ℝ) ^ (multiIndexAbs α.1)
  let C2 : ℝ := (Fintype.card (multiIndicesEq n m) : ℝ) *
    ∑ α : multiIndicesLe n m,
      ∑ _γ : multiIndicesEq n (multiIndexAbs α.1), ((n : ℝ) ^ (multiIndexAbs α.1)) ^ 2
  let C : ℝ := max C1 C2
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C, hC1_nn.trans (le_max_left _ _), fun e Ω u U hU hae ↦ ?_⟩
  have hex : ∀ α : multiIndicesLe n m,
      ∃ dα : multiIndicesEq n (multiIndexAbs α.1) → ℝ,
        (∀ γ, |dα γ| ≤ (n : ℝ) ^ (multiIndexAbs α.1)) ∧
        ∀ (ψ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ ψ →
          ∀ x : EuclideanSpace ℝ (Fin n),
            euclidMultiIndexDeriv α.1 (fun y ↦ ψ (e y)) x =
              ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
                dα γ * euclidMultiIndexDeriv γ.1 ψ (e x) :=
    fun α ↦ exists_euclidMultiIndexDeriv_comp_affineIsometryEquiv e (multiIndexAbs α.1) α.1 rfl
  let d : (α : multiIndicesLe n m) → multiIndicesEq n (multiIndexAbs α.1) → ℝ :=
    fun α ↦ Classical.choose (hex α)
  have hd_bd : ∀ α γ, |d α γ| ≤ (n : ℝ) ^ (multiIndexAbs α.1) :=
    fun α ↦ (Classical.choose_spec (hex α)).1
  have hd_spec : ∀ (α : multiIndicesLe n m) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ ψ → ∀ x : EuclideanSpace ℝ (Fin n),
        euclidMultiIndexDeriv α.1 (fun y ↦ ψ (e y)) x =
          ∑ γ : multiIndicesEq n (multiIndexAbs α.1), d α γ * euclidMultiIndexDeriv γ.1 ψ (e x) :=
    fun α ↦ (Classical.choose_spec (hex α)).2
  have huniv0 : (Finset.univ : Finset (multiIndicesEq n (multiIndexAbs (0 : Fin n → ℕ)))) =
      {⟨0, by simp⟩} := by
    ext γ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i
    have hle : γ.1 i ≤ ∑ j : Fin n, γ.1 j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hγ0 : ∑ j : Fin n, γ.1 j = 0 := by
      simpa [multiIndexAbs_apply, multiIndexAbs_zero] using mem_multiIndicesEq.mp γ.2
    simp only [Pi.zero_apply]; omega
  have hd0_val : d ⟨0, by simp⟩ ⟨0, by simp⟩ = 1 := by
    have h1 := hd_spec ⟨0, by simp⟩ (fun _ ↦ 1) contDiff_const 0
    rw [huniv0, Finset.sum_singleton] at h1; simpa [euclidMultiIndexDeriv_zero] using h1.symm
  have hd_abs_le : ∀ α γ, |d α γ| ≤ C := fun α γ ↦
    ((hd_bd α γ).trans ((Finset.single_le_sum (f := fun _ ↦ (n : ℝ) ^ (multiIndexAbs α.1))
      (fun _ _ ↦ by positivity) (Finset.mem_univ γ)).trans (Finset.single_le_sum
        (f := fun α' : multiIndicesLe n m ↦
          ∑ _γ' : multiIndicesEq n (multiIndexAbs α'.1), (n : ℝ) ^ (multiIndexAbs α'.1))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ α)))).trans
      (le_max_left _ _)
  have hd_sq_le : ∀ α γ, (Fintype.card (multiIndicesEq n m) : ℝ) * (d α γ) ^ 2 ≤ C := fun α γ ↦ by
    have hsq : (d α γ) ^ 2 ≤ ((n : ℝ) ^ (multiIndexAbs α.1)) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (d α γ), hd_bd α γ]) (hd_bd α γ)
    have h1 := (Finset.single_le_sum (f := fun _ ↦ ((n : ℝ) ^ (multiIndexAbs α.1)) ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ γ)).trans (Finset.single_le_sum
        (f := fun α' : multiIndicesLe n m ↦
          ∑ _γ' : multiIndicesEq n (multiIndexAbs α'.1), ((n : ℝ) ^ (multiIndexAbs α'.1)) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ α))
    exact (mul_le_mul_of_nonneg_left (hsq.trans h1) (Nat.cast_nonneg _)).trans (le_max_right _ _)
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' Ω)) (volume.restrict Ω) :=
    (affineIsometryEquiv_measurePreserving e).restrict_preimage_emb
      (affineIsometryEquiv_measurableEmbedding e) Ω
  let U' : multiIndicesLe n m → EuclideanSpace ℝ (Fin n) → ℝ := fun α y ↦
    ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
      d α γ * U ⟨γ.1, mem_multiIndicesLe.mpr
        ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩ (e y)
  have hU'_lp_term : ∀ (α : multiIndicesLe n m) (γ : multiIndicesEq n (multiIndexAbs α.1)),
      MemLp (fun y ↦ d α γ * U ⟨γ.1, mem_multiIndicesLe.mpr
        ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩ (e y))
        2 (volume.restrict (e ⁻¹' Ω)) := fun α γ ↦
    ((hU _).2.comp_measurePreserving hmp).const_mul (d α γ)
  have hU'_lp : ∀ α : multiIndicesLe n m, MemLp (U' α) 2 (volume.restrict (e ⁻¹' Ω)) := fun α ↦
    memLp_finset_sum_gen Finset.univ fun γ _ ↦ hU'_lp_term α γ
  have hu'_lp : MemLp (u ∘ e) 2 (volume.restrict (e ⁻¹' Ω)) :=
    ((hU ⟨0, by simp⟩).2.ae_eq hae).comp_measurePreserving hmp
  refine ⟨U', fun α ↦ ⟨⟨
      locallyIntegrableOn_of_locallyIntegrable_restrict (hu'_lp.locallyIntegrable one_le_two),
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hU'_lp α).locallyIntegrable one_le_two),
      fun φ hφ_cs hφ_cd hφ_ts ↦ ?_⟩, hU'_lp α⟩, ?_,
    fun y hy α ↦ Finset.sum_eq_zero fun γ _ ↦ by rw [hy _, mul_zero],
    fun k hk α hαk ↦ ?_, fun d_gag σ α ↦ ?_⟩
  · let ψ : EuclideanSpace ℝ (Fin n) → ℝ := φ ∘ e.symm
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ_cd.comp (affineIsometryEquiv_contDiff e.symm)
    have hψ_sub : Function.support ψ ⊆ e '' tsupport φ := fun x hx ↦
      ⟨e.symm x, subset_tsupport φ (by simpa [ψ] using hx), e.apply_symm_apply x⟩
    have hψ_comp : IsCompact (e '' tsupport φ) := hφ_cs.image e.continuous
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact hψ_comp hψ_sub
    have hψ_ts : tsupport ψ ⊆ Ω := (closure_minimal hψ_sub hψ_comp.isClosed).trans
      (by rintro x ⟨y, hy, rfl⟩; exact mem_preimage.mp (hφ_ts hy))
    have hpd_eq : ∀ y, euclidMultiIndexDeriv α.1 φ y =
        ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
          d α γ * euclidMultiIndexDeriv γ.1 ψ (e y) := fun y ↦ by
      rw [show φ = fun z ↦ ψ (e z) from funext fun z ↦ by simp [ψ]]; exact hd_spec α ψ hψ_cd y
    have hint_g : ∀ γ : multiIndicesEq n (multiIndexAbs α.1),
        IntegrableOn (fun y ↦ d α γ * (u (e y) * euclidMultiIndexDeriv γ.1 ψ (e y)))
          (e ⁻¹' Ω) volume := fun γ ↦ by
      have hψ_cd' : ContDiff ℝ ((0 : ℕ∞) + (∑ i : Fin n, γ.1 i : ℕ)) ψ := hψ_cd.of_le (by simp)
      have hpd_lp : MemLp (euclidMultiIndexDeriv γ.1 ψ) 2 (volume.restrict Ω) :=
        ((contDiff_euclidMultiIndexDeriv γ.1 hψ_cd').continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_euclidMultiIndexDeriv γ.1 hψ_cs)).restrict Ω
      exact (hu'_lp.integrable_mul (hpd_lp.comp_measurePreserving hmp)).const_mul (d α γ)
    calc ∫ y in e ⁻¹' Ω, (u ∘ e) y * euclidMultiIndexDeriv α.1 φ y
        = ∫ y in e ⁻¹' Ω, ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
            d α γ * (u (e y) * euclidMultiIndexDeriv γ.1 ψ (e y)) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp only [Function.comp_apply, hpd_eq y, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
            d α γ * ∫ y in e ⁻¹' Ω, u (e y) * euclidMultiIndexDeriv γ.1 ψ (e y) := by
          rw [integral_finset_sum_fun Finset.univ fun γ _ ↦ hint_g γ]
          exact Finset.sum_congr rfl fun γ _ ↦ integral_const_mul _ _
      _ = ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
            d α γ * ∫ x in Ω, u x * euclidMultiIndexDeriv γ.1 ψ x :=
          Finset.sum_congr rfl fun γ _ ↦ congrArg (d α γ * ·)
            (hmp.integral_comp (affineIsometryEquiv_measurableEmbedding e)
              (fun x ↦ u x * euclidMultiIndexDeriv γ.1 ψ x))
      _ = ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
            d α γ * ((-1 : ℝ) ^ multiIndexAbs α.1 *
              ∫ x in Ω, U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩ x * ψ x) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          let γm : multiIndicesLe n m := ⟨γ.1, mem_multiIndicesLe.mpr
            ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩
          rw [(hU γm).1.2.2 ψ hψ_cs hψ_cd hψ_ts]
          congr 1; exact congrArg (fun k : ℕ ↦ (-1 : ℝ) ^ k * ∫ x in Ω, U γm x * ψ x)
            (mem_multiIndicesEq.mp γ.2)
      _ = (-1 : ℝ) ^ multiIndexAbs α.1 *
            ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
              ∫ y in e ⁻¹' Ω, (d α γ * U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩ (e y)) *
                φ y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
          have hchg := hmp.integral_comp (affineIsometryEquiv_measurableEmbedding e)
            (fun x ↦ U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩ x * ψ x)
          rw [← hchg, ← mul_assoc, mul_comm (d α γ), mul_assoc, ← integral_const_mul]
          exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y ↦ by
            simp only [ψ, Function.comp_apply, e.symm_apply_apply]; ring))
      _ = (-1 : ℝ) ^ multiIndexAbs α.1 * ∫ y in e ⁻¹' Ω, U' α y * φ y := by
          congr 1
          have hφ_lp : MemLp φ 2 (volume.restrict (e ⁻¹' Ω)) :=
            (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs).restrict (e ⁻¹' Ω)
          simp_rw [U', Finset.sum_mul]
          exact (integral_finset_sum_fun Finset.univ
            fun γ _ ↦ (hU'_lp_term α γ).integrable_mul hφ_lp).symm
  · filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hae] with y hy
    change ∑ γ : multiIndicesEq n (multiIndexAbs (0 : Fin n → ℕ)),
        d ⟨0, by simp⟩ γ * U ⟨γ.1, _⟩ (e y) = (u ∘ e) y
    rw [huniv0, Finset.sum_singleton, hd0_val, one_mul]; exact hy
  · subst hαk
    have htri := lpNorm_finset_sum_le_gen Finset.univ fun γ _ ↦ hU'_lp_term α γ
    calc lpNorm (U' α) 2 (volume.restrict (e ⁻¹' Ω))
        ≤ ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
            |d α γ| * lpNorm (U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
              2 (volume.restrict Ω) := by
          refine htri.trans (Finset.sum_le_sum fun γ _ ↦ ?_)
          rw [← toReal_eLpNorm, ← toReal_eLpNorm,
            show (fun y ↦ d α γ * U _ (e y)) = d α γ • (U _ ∘ e) from rfl,
            eLpNorm_const_smul, eLpNorm_comp_measurePreserving (hU _).2.aestronglyMeasurable hmp,
            ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
      _ ≤ ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
            C * lpNorm (U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
              2 (volume.restrict Ω) :=
          Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_right (hd_abs_le α γ) lpNorm_nonneg
      _ = C * ∑ γ : multiIndicesEq n (multiIndexAbs α.1),
            lpNorm (U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
              2 (volume.restrict Ω) := (Finset.mul_sum _ _ _).symm
  · let α' : multiIndicesLe n m := ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩
    have hα_eq : multiIndexAbs α'.1 = m := mem_multiIndicesEq.mp α.2
    have hU'α_eq : U' α' = fun y ↦ ∑ γ : multiIndicesEq n m,
        d α' ⟨γ.1, mem_multiIndicesEq.mpr (by rw [hα_eq]; exact mem_multiIndicesEq.mp γ.2)⟩ *
          U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ (e y) := by
      ext y; dsimp only [U']
      refine Finset.sum_nbij'
        (fun γ ↦ ⟨γ.1, mem_multiIndicesEq.mpr ((mem_multiIndicesEq.mp γ.2).trans hα_eq)⟩)
        (fun γ ↦ ⟨γ.1, mem_multiIndicesEq.mpr ((mem_multiIndicesEq.mp γ.2).trans hα_eq.symm)⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hU'α_eq]
    have hsum_le := gagliardoSeminorm_rpow_two_finsetSum_le d_gag Finset.univ σ (e ⁻¹' Ω)
      (u := fun γ : multiIndicesEq n m ↦ fun y ↦
        d α' ⟨γ.1, mem_multiIndicesEq.mpr (by rw [hα_eq]; exact mem_multiIndicesEq.mp γ.2)⟩ *
          U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ (e y))
      (fun γ _ ↦ (hU'_lp_term α' ⟨γ.1, mem_multiIndicesEq.mpr
        (by rw [hα_eq]; exact mem_multiIndicesEq.mp γ.2)⟩).aestronglyMeasurable.aemeasurable)
    calc gagliardoSeminorm d_gag σ 2 (e ⁻¹' Ω) volume _ ^ (2 : ℝ)
        ≤ (Fintype.card (multiIndicesEq n m) : ℝ≥0∞) * ∑ γ : multiIndicesEq n m,
            gagliardoSeminorm d_gag σ 2 (e ⁻¹' Ω) volume (fun y ↦
              d α' ⟨γ.1, mem_multiIndicesEq.mpr
                (by rw [hα_eq]; exact mem_multiIndicesEq.mp γ.2)⟩ *
                U ⟨γ.1, mem_multiIndicesLe.mpr
                  (mem_multiIndicesEq.mp γ.2).le⟩ (e y)) ^ (2 : ℝ) := by
          simpa only [Finset.card_univ] using hsum_le
      _ = ∑ γ : multiIndicesEq n m,
            ENNReal.ofReal ((Fintype.card (multiIndicesEq n m) : ℝ) *
              (d α' ⟨γ.1, mem_multiIndicesEq.mpr
                (by rw [hα_eq]; exact mem_multiIndicesEq.mp γ.2)⟩) ^ 2) *
            gagliardoSeminorm d_gag σ 2 Ω volume
              (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) ^ (2 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [gagliardoSeminorm_rpow_two_smul, ← mul_assoc,
            show (Fintype.card (multiIndicesEq n m) : ℝ≥0∞) =
              ENNReal.ofReal (Fintype.card (multiIndicesEq n m) : ℝ) by simp,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            show (fun y ↦ U ⟨γ.1, _⟩ (e y)) = U ⟨γ.1, _⟩ ∘ e from rfl,
            gagliardoSeminorm_comp_affineIsometryEquiv]
      _ ≤ ENNReal.ofReal C * ∑ γ : multiIndicesEq n m,
            gagliardoSeminorm d_gag σ 2 Ω volume
              (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) ^ (2 : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun γ _ ↦ mul_le_mul_left
            (ENNReal.ofReal_le_ofReal (hd_sq_le α' _)) _

private lemma hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn {Ω : Set Euclid3}
    {α : Fin 3 → ℕ} {u w : Euclid3 → ℝ} :
    HasMultiIndexWeakDeriv Ω α u w ↔ HasMultiIndexWeakDerivOn Ω α u w :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun φ hcs hcd hts ↦ h3 φ ⟨hcs, hcd, hts⟩⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun φ hφ ↦ h3 φ hφ.1 hφ.2.1 hφ.2.2⟩⟩

/-- Pullback of any real $H^m(\Omega)$ Sobolev jet under any `AffineIsometryEquiv` on
$\mathbb{R}^3$, with uniform order-preserving $L^2$ and fractional Gagliardo bounds depending
only on `m`. -/
theorem hasRealSobolevJetOn_comp_affineIsometryEquiv (m : ℕ) :
    ∃ C ≥ 0, ∀ (e : Euclid3 ≃ᵃⁱ[ℝ] Euclid3) (Ω : Set Euclid3) (u : Euclid3 → ℝ)
      (U : multiIndicesLe 3 m → Euclid3 → ℝ),
      HasRealSobolevJetOn Ω m u U →
      ∃ U' : multiIndicesLe 3 m → Euclid3 → ℝ,
        HasRealSobolevJetOn (e ⁻¹' Ω) m (u ∘ e) U' ∧
        (∀ y : Euclid3, (∀ β : multiIndicesLe 3 m, U β (e y) = 0) →
          ∀ α : multiIndicesLe 3 m, U' α y = 0) ∧
        (∀ (k : ℕ) (hk : k ≤ m) (α : multiIndicesLe 3 m), multiIndexAbs α.1 = k →
          lpNorm (U' α) 2 (volume.restrict (e ⁻¹' Ω)) ≤
            C * ∑ γ : multiIndicesEq 3 k,
              lpNorm (U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans hk)⟩) 2 (volume.restrict Ω)) ∧
        ∀ (σ : ℝ) (α : multiIndicesEq 3 m),
          gagliardoSqIntegral σ (e ⁻¹' Ω)
              (U' ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩) ≤
            ENNReal.ofReal C * ∑ γ : multiIndicesEq 3 m,
              gagliardoSqIntegral σ Ω
                (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) := by
  obtain ⟨C, hC_nn, hmain⟩ := hasMultiIndexWeakDerivOn_comp_affineIsometryEquiv (n := 3) m
  refine ⟨C, hC_nn, fun e Ω u U hjet ↦ ?_⟩
  obtain ⟨hall, hae⟩ := hasRealSobolevJetOn_iff.mp hjet
  obtain ⟨U', hU'_wd, hU'_ae, hU'_zero, hU'_lp, hU'_gag⟩ := hmain e Ω u U
    (fun α ↦ ⟨hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn.mp (hall α).1, (hall α).2⟩) hae
  refine ⟨U', hasRealSobolevJetOn_iff.mpr ⟨fun α ↦
    ⟨hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn.mpr (hU'_wd α).1, (hU'_wd α).2⟩, hU'_ae⟩,
    hU'_zero, hU'_lp, fun σ α ↦ ?_⟩
  simpa only [gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral] using hU'_gag 3 σ α

/-! ### Part 2: Unified Zero-Extension for Weak Jets and Gagliardo Seminorms -/

private lemma euclidMultiIndexDeriv_congr_eventuallyEq {n : ℕ} :
    ∀ (k : ℕ) (α : Fin n → ℕ) (_hα : multiIndexAbs α = k)
      {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)},
      ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ → φ =ᶠ[𝓝 x] ψ →
      euclidMultiIndexDeriv α φ x = euclidMultiIndexDeriv α ψ x := by
  intro k; induction k with
  | zero =>
    intro α hα φ ψ x _ _ h
    have hα0 : α = 0 := by
      ext i; have hle : α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [← multiIndexAbs_apply, hα] at hle; simp only [Pi.zero_apply]; omega
    subst hα0; simp [euclidMultiIndexDeriv_zero, h.self_of_nhds]
  | succ k ih =>
    intro α hα φ ψ x hφ hψ h
    obtain ⟨i, α', hα_eq, hα'_abs⟩ := exists_steinPeel_mIdx_gen hα
    have hpeel : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ f →
        euclidMultiIndexDeriv α f = euclidMultiIndexDeriv α' (euclidCoordDeriv i f) := fun f hf ↦ by
      have hi : α i = α' i + 1 := by simpa [unitMultiIndex_self] using congrFun hα_eq i
      have hu : Function.update α i (α' i) = α' := by
        ext j; by_cases hj : j = i <;> simp [hj, unitMultiIndex_of_ne, congrFun hα_eq]
      simpa [hu] using euclidMultiIndexDeriv_peel i hi (hf.of_le (by simp))
    rw [hpeel φ hφ, hpeel ψ hψ]
    refine ih α' hα'_abs (contDiff_euclidCoordDeriv i (hφ.of_le (by simp)))
      (contDiff_euclidCoordDeriv i (hψ.of_le (by simp))) ?_
    exact (eventually_eventually_nhds.mpr h).mono fun y hy ↦ by
      simp [euclidCoordDeriv_apply, Filter.EventuallyEq.fderiv_eq hy]

private lemma hasMultiIndexWeakDerivOn_mono_meas {n : ℕ} {S Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hSΩ : S ⊆ Ω) {m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : multiIndicesLe n m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ∀ α : multiIndicesLe n m,
      HasMultiIndexWeakDerivOn Ω α.1 u (U α) ∧ MemLp (U α) 2 (volume.restrict Ω))
    (hae : U ⟨0, by simp⟩ =ᵐ[volume.restrict Ω] u) :
    (∀ α : multiIndicesLe n m,
      HasMultiIndexWeakDerivOn S α.1 u (U α) ∧ MemLp (U α) 2 (volume.restrict S)) ∧
    (U ⟨0, by simp⟩ =ᵐ[volume.restrict S] u) := by
  refine ⟨fun α ↦ ⟨⟨(hU α).1.1.mono_set hSΩ, (hU α).1.2.1.mono_set hSΩ,
      fun φ hφ_cs hφ_cd hφ_ts ↦ ?_⟩,
      (hU α).2.mono_measure (Measure.restrict_mono hSΩ le_rfl)⟩,
    ae_restrict_of_ae_restrict_of_subset hSΩ hae⟩
  have hind_eq : ∀ (f g : EuclideanSpace ℝ (Fin n) → ℝ), (tsupport g ⊆ S) →
      ∫ x in S, f x * g x = ∫ x in Ω, f x * g x := fun f g hg ↦ by
    rw [← Measure.restrict_restrict_of_subset hSΩ, ← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hg hm)]
  rw [hind_eq u (euclidMultiIndexDeriv α.1 φ)
      ((tsupport_euclidMultiIndexDeriv_subset α.1 φ).trans hφ_ts),
    hind_eq (U α) φ hφ_ts]
  exact (hU α).1.2.2 φ hφ_cs hφ_cd (hφ_ts.trans hSΩ)

/-- Dimension-generic weak-derivative zero-extension across a cutoff support inside `S ⊆ T`. -/
theorem hasMultiIndexWeakDerivOn_indicator_of_cutoff {n : ℕ}
    {S T K : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S) (hST : S ⊆ T)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_ts : tsupport χ ∩ T ⊆ S) (hχ_one : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1)
    {m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : multiIndicesLe n m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ∀ α : multiIndicesLe n m,
      HasMultiIndexWeakDerivOn S α.1 u (U α) ∧ MemLp (U α) 2 (volume.restrict S))
    (hae : U ⟨0, by simp⟩ =ᵐ[volume.restrict S] u)
    (hsupp : ∀ x ∈ S, x ∉ K → u x = 0 ∧ ∀ α : multiIndicesLe n m, U α x = 0) :
    (∀ α : multiIndicesLe n m,
      HasMultiIndexWeakDerivOn T α.1 (S.indicator u) (fun x ↦ S.indicator (U α) x) ∧
        MemLp (S.indicator (U α)) 2 (volume.restrict T)) ∧
    (S.indicator (U ⟨0, by simp⟩) =ᵐ[volume.restrict T] S.indicator u) := by
  have hind_lp : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, MemLp f 2 (volume.restrict S) →
      MemLp (S.indicator f) 2 (volume.restrict T) := fun {f} hf ↦
    ((memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr hf).restrict T
  have hu_lp : MemLp (S.indicator u) 2 (volume.restrict T) :=
    hind_lp ((hU ⟨0, by simp⟩).2.ae_eq hae)
  refine ⟨fun α ↦ ⟨⟨
      locallyIntegrableOn_of_locallyIntegrable_restrict (hu_lp.locallyIntegrable one_le_two),
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hind_lp (hU α).2).locallyIntegrable one_le_two),
      fun φ hφ_cs hφ_cd hφ_ts ↦ ?_⟩, hind_lp (hU α).2⟩, ?_⟩
  · let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x * φ x
    have hψ_cs : HasCompactSupport ψ := hφ_cs.mul_left
    have hψ_cd : ContDiff ℝ ∞ ψ := hχ_cd.mul hφ_cd
    have hψ_ts : tsupport ψ ⊆ S :=
      (subset_inter tsupport_mul_subset_left (tsupport_mul_subset_right.trans hφ_ts)).trans hχ_ts
    have hψ_eq_K : ∀ x ∈ K, ψ =ᶠ[𝓝 x] φ := fun x hx ↦
      (hχ_one x hx).mono fun y hy ↦ by simp [ψ, hy]
    have hind_int : ∀ (f g h : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ x ∈ S, x ∈ K → g x = h x) → (∀ x ∈ S, x ∉ K → f x = 0) →
        ∫ x in T, S.indicator f x * g x = ∫ x in S, f x * h x := fun f g h hK_eq h_zero ↦ by
      rw [← Measure.restrict_restrict_of_subset hST, ← integral_indicator hS.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hxS : x ∈ S
      · by_cases hxK : x ∈ K
        · simp [hxS, hK_eq x hxS hxK]
        · simp [hxS, h_zero x hxS hxK]
      · simp [hxS]
    rw [hind_int u (euclidMultiIndexDeriv α.1 φ) (euclidMultiIndexDeriv α.1 ψ)
        (fun x _ hxK ↦ (euclidMultiIndexDeriv_congr_eventuallyEq (multiIndexAbs α.1) α.1 rfl
          hψ_cd hφ_cd (hψ_eq_K x hxK)).symm)
        (fun x hxS hxK ↦ (hsupp x hxS hxK).1),
      hind_int (U α) φ ψ (fun x _ hxK ↦ (hψ_eq_K x hxK).self_of_nhds.symm)
        (fun x hxS hxK ↦ (hsupp x hxS hxK).2 α)]
    exact (hU α).1.2.2 ψ hψ_cs hψ_cd hψ_ts
  · exact ae_restrict_of_ae (by
      filter_upwards [(ae_restrict_iff' hS.measurableSet).mp hae] with x hx
      by_cases hxS : x ∈ S <;> simp [hxS, hx])

/-- Unified weak-derivative zero-extension on $\mathbb{R}^3$: if `S ⊆ T` are open,
`χ ∈ C^∞(ℝ³)` satisfies `tsupport χ ∩ T ⊆ S` and `χ =ᶠ[𝓝 x] 1` for every `x ∈ K`, and a real
$H^m(S)$ jet `(u, U)` vanishes outside `K` on `S`, then extending `(u, U)` by zero to `T` yields an
$H^m(T)$ jet. -/
theorem hasRealSobolevJetOn_indicator_of_cutoff {S T K : Set Euclid3} (hS : IsOpen S)
    (hST : S ⊆ T) {χ : Euclid3 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_ts : tsupport χ ∩ T ⊆ S) (hχ_one : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1)
    {m : ℕ} {u : Euclid3 → ℝ} {U : multiIndicesLe 3 m → Euclid3 → ℝ}
    (hjet : HasRealSobolevJetOn S m u U)
    (hsupp : ∀ x ∈ S, x ∉ K → u x = 0 ∧ ∀ α : multiIndicesLe 3 m, U α x = 0) :
    HasRealSobolevJetOn T m (S.indicator u) (fun α ↦ S.indicator (U α)) := by
  obtain ⟨hall, hae⟩ := hasRealSobolevJetOn_iff.mp hjet
  obtain ⟨hU', hae'⟩ := hasMultiIndexWeakDerivOn_indicator_of_cutoff hS hST hχ_cd hχ_ts hχ_one
    (fun α ↦ ⟨hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn.mp (hall α).1, (hall α).2⟩)
    hae hsupp
  exact hasRealSobolevJetOn_iff.mpr
    ⟨fun α ↦ ⟨hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn.mpr (hU' α).1, (hU' α).2⟩, hae'⟩

private lemma lintegral_outer_shift_le_euclid {n : ℕ} {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) :
    ∫⁻ h in {h : EuclideanSpace ℝ (Fin n) | R < ‖h‖}, (‖h‖ₑ ^ ((n : ℝ) + 2 * σ))⁻¹ ≤
      ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {h : EuclideanSpace ℝ (Fin n) | R * (2 : ℝ) ^ k < ‖h‖ ∧ ‖h‖ ≤ R * (2 : ℝ) ^ (k + 1)}
  have hcov : {h : EuclideanSpace ℝ (Fin n) | R < ‖h‖} ⊆ ⋃ k : ℕ, S k := fun h hh ↦ by
    have hex : ∃ m : ℕ, ‖h‖ ≤ R * (2 : ℝ) ^ m := by
      obtain ⟨m, hm⟩ := exists_nat_gt (‖h‖ / R)
      have h1 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      exact ⟨m, by linarith [(div_lt_iff₀ hR).mp (hm.trans h1)]⟩
    classical
    let m := Nat.find hex
    have hm_spec : ‖h‖ ≤ R * (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by
      have : ‖h‖ ≤ R := by simpa [h0] using hm_spec
      linarith [show R < ‖h‖ from hh]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    rw [hk] at hm_spec
    exact mem_iUnion.mpr ⟨k, not_le.mp (Nat.find_min hex (show k < m by omega)), hm_spec⟩
  have hn2 : 0 < (n : ℝ) + 2 * σ := by positivity
  have hq_lt : (2 : ℝ) ^ (-2 * σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_pos : 0 < (2 : ℝ) ^ (-2 * σ) := Real.rpow_pos_of_pos (by norm_num) _
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-2 * σ) := sub_pos.mpr hq_lt
  have hstep : ∀ k : ℕ, ∫⁻ h in S k, (‖h‖ₑ ^ ((n : ℝ) + 2 * σ))⁻¹ ≤
      ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ n) * ENNReal.ofReal ((2 : ℝ) ^ (-2 * σ)) ^ k *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun k ↦ by
    have hRk_pos : 0 < R * (2 : ℝ) ^ k := by positivity
    have hRk1_pos : 0 < R * (2 : ℝ) ^ (k + 1) := by positivity
    have hsub : S k ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R * (2 : ℝ) ^ (k + 1)) :=
      fun h hh ↦ by rw [mem_closedBall, dist_zero_right]; exact hh.2
    have hbd : ∀ h ∈ S k, (‖h‖ₑ ^ ((n : ℝ) + 2 * σ))⁻¹ ≤
        (ENNReal.ofReal (R * (2 : ℝ) ^ k) ^ ((n : ℝ) + 2 * σ))⁻¹ := fun h hh ↦
      ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
        (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hh.1.le) hn2.le)
    have hvol : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R * (2 : ℝ) ^ (k + 1))) =
        ENNReal.ofReal ((R * (2 : ℝ) ^ (k + 1)) ^ n) *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin n)) hRk1_pos.le,
        finrank_euclideanSpace_fin]
    calc ∫⁻ h in S k, (‖h‖ₑ ^ ((n : ℝ) + 2 * σ))⁻¹
        ≤ (ENNReal.ofReal (R * (2 : ℝ) ^ k) ^ ((n : ℝ) + 2 * σ))⁻¹ * volume (S k) := by
          rw [← setLIntegral_const]
          exact setLIntegral_mono_ae' (by measurability) (Eventually.of_forall hbd)
      _ ≤ (ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ ((n : ℝ) + 2 * σ)))⁻¹ *
            (ENNReal.ofReal ((R * (2 : ℝ) ^ (k + 1)) ^ n) *
              volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
          rw [ENNReal.ofReal_rpow_of_pos hRk_pos, ← hvol]
          exact mul_le_mul_right (measure_mono hsub) _
      _ = ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ n) *
            ENNReal.ofReal ((2 : ℝ) ^ (-2 * σ)) ^ k *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          rw [← mul_assoc]; congr 1
          rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hRk_pos _),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_pos_of_pos hRk_pos _).le),
            ← ENNReal.ofReal_pow hq_pos.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 : (R * (2 : ℝ) ^ k) ^ ((n : ℝ) + 2 * σ) =
              R ^ ((n : ℝ) + 2 * σ) * ((2 : ℝ) ^ k) ^ ((n : ℝ) + 2 * σ) :=
            Real.mul_rpow hR.le (by positivity)
          have h2 : (R * (2 : ℝ) ^ (k + 1)) ^ n =
              R ^ (n : ℝ) * (2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ (n : ℝ) := by
            rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow, pow_succ (2 : ℝ) k, mul_pow]; ring
          have h3 : (R ^ ((n : ℝ) + 2 * σ))⁻¹ * R ^ (n : ℝ) = R ^ (-2 * σ) := by
            rw [← Real.rpow_neg hR.le, ← Real.rpow_add hR]; congr 1; ring
          have h4 : (((2 : ℝ) ^ k) ^ ((n : ℝ) + 2 * σ))⁻¹ * ((2 : ℝ) ^ k) ^ (n : ℝ) =
              ((2 : ℝ) ^ (-2 * σ)) ^ k := by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
              ← Real.rpow_add (by norm_num), ← Real.rpow_natCast _ k,
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [h1, h2, mul_inv]; linear_combination
            (2 : ℝ) ^ n * (((2 : ℝ) ^ k) ^ ((n : ℝ) + 2 * σ))⁻¹ * ((2 : ℝ) ^ k) ^ (n : ℝ) * h3 +
            R ^ (-2 * σ) * (2 : ℝ) ^ n * h4
  calc ∫⁻ h in {h : EuclideanSpace ℝ (Fin n) | R < ‖h‖}, (‖h‖ₑ ^ ((n : ℝ) + 2 * σ))⁻¹
      ≤ ∑' k : ℕ, ∫⁻ h in S k, (‖h‖ₑ ^ ((n : ℝ) + 2 * σ))⁻¹ :=
        (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ n) *
          ENNReal.ofReal ((2 : ℝ) ^ (-2 * σ)) ^ k *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := tsum_le_tsum hstep
    _ = ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_left]; simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ hq_pos.le, ← ENNReal.ofReal_inv_of_pos h1q_pos, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Dimension-generic fractional Gagliardo zero-extension across a positive gap `δ > 0` between
the support `K ⊆ S` and `T \ S` in `EuclideanSpace ℝ (Fin n)`. -/
theorem gagliardoSeminorm_indicator_le {n : ℕ} {σ δ : ℝ} (hσ0 : 0 < σ) (hδ : 0 < δ)
    {S T K : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : S ⊆ T) (hgap : ∀ x ∈ K, ∀ y ∈ T \ S, δ ≤ ‖x - y‖) :
    ∃ C ≥ 0, ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, AEMeasurable u (volume.restrict S) →
      (∀ x ∈ S, x ∉ K → u x = 0) →
      gagliardoSeminorm n σ 2 T volume (S.indicator u) ^ (2 : ℝ) ≤
        gagliardoSeminorm n σ 2 S volume u ^ (2 : ℝ) +
          ENNReal.ofReal C * ∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ) := by
  have hdiff_pt : ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)),
      ‖gagliardoDiffQuotient n σ 2 v (x, y)‖ₑ ^ (2 : ℝ) =
        ‖v x - v y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * σ) := fun v x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [gagliardoDiffQuotient_apply]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hden_pos : 0 < ‖x - y‖ ^ (((n : ℝ) + σ * 2) / 2) := Real.rpow_pos_of_pos hpos _
      rw [gagliardoDiffQuotient_apply]; dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hden_pos,
        ENNReal.ofReal_div_of_pos hden_pos, ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
        ← Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.rpow_mul,
        ofReal_norm]
      congr 2; ring
  let V₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hV₁_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal V₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let c_out : ℝ := (δ / 2) ^ (-2 * σ) * (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹ * V₁
  have h1q : 0 < 1 - (2 : ℝ) ^ (-2 * σ) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hc_out_nn : 0 ≤ c_out := by
    have := ENNReal.toReal_nonneg (a := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    positivity
  refine ⟨2 * c_out, by positivity, fun {u} hu hsupp ↦ ?_⟩
  let A_gap : Set (EuclideanSpace ℝ (Fin n)) := {h : EuclideanSpace ℝ (Fin n) | δ / 2 < ‖h‖}
  have hAgap_meas : MeasurableSet A_gap :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  let K_gap : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    A_gap.indicator (fun h ↦ (‖h‖ₑ ^ ((n : ℝ) + 2 * σ))⁻¹)
  have hKgap_meas : Measurable K_gap :=
    ((continuous_eNorm.measurable.pow_const ((n : ℝ) + 2 * σ)).inv).indicator hAgap_meas
  have hKgap_int : ∫⁻ h : EuclideanSpace ℝ (Fin n), K_gap h ≤ ENNReal.ofReal c_out := by
    rw [lintegral_indicator hAgap_meas]
    refine (lintegral_outer_shift_le_euclid hσ0 (half_pos hδ)).trans_eq ?_
    rw [hV₁_eq, ← ENNReal.ofReal_mul (by positivity)]
  have hpt : ∀ q ∈ T ×ˢ T,
      ‖gagliardoDiffQuotient n σ 2 (S.indicator u) q‖ₑ ^ (2 : ℝ) ≤
        (S ×ˢ S).indicator (fun p ↦ ‖gagliardoDiffQuotient n σ 2 u p‖ₑ ^ (2 : ℝ)) q +
        S.indicator (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) q.1 * K_gap (q.2 - q.1) +
        S.indicator (fun y ↦ ‖u y‖ₑ ^ (2 : ℝ)) q.2 * K_gap (q.1 - q.2) := by
    rintro ⟨x, y⟩ ⟨hxT, hyT⟩
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · simp only [hdiff_pt, indicator_of_mem hxS, indicator_of_mem hyS,
        indicator_of_mem (mk_mem_prod hxS hyS)]
      exact le_self_add.trans le_self_add
    · simp only [hdiff_pt, indicator_of_mem hxS, indicator_of_notMem hyS, sub_zero]
      by_cases hxK : x ∈ K
      · have hdist : δ / 2 < ‖y - x‖ := by
          have h1 := hgap x hxK y ⟨hyT, hyS⟩; rw [norm_sub_rev] at h1; linarith
        simp only [K_gap, indicator_of_mem (show y - x ∈ A_gap from hdist)]
        rw [show ‖u x‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * σ) =
          ‖u x‖ₑ ^ (2 : ℝ) * (‖y - x‖ₑ ^ ((n : ℝ) + 2 * σ))⁻¹ by rw [eNorm_sub_rev, div_eq_mul_inv]]
        exact le_add_self.trans le_self_add
      · simp [hsupp x hxS hxK]
    · simp only [hdiff_pt, indicator_of_notMem hxS, indicator_of_mem hyS, zero_sub, eNorm_neg]
      by_cases hyK : y ∈ K
      · have hdist : δ / 2 < ‖x - y‖ := by
          have h1 := hgap y hyK x ⟨hxT, hxS⟩; rw [norm_sub_rev] at h1; linarith
        simp only [K_gap, indicator_of_mem (show x - y ∈ A_gap from hdist)]
        rw [div_eq_mul_inv]; exact le_add_self
      · simp [hsupp y hyS hyK]
    · simp [indicator_of_notMem hxS, indicator_of_notMem hyS]
  have hu_ind : AEMeasurable (S.indicator (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ))) (volume.restrict T) :=
    ((aemeasurable_indicator_iff hS).mpr (hu.eNorm.pow_const (2 : ℝ))).mono_measure
      Measure.restrict_le_self
  have hm1 : AEMeasurable ((S ×ˢ S).indicator
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖gagliardoDiffQuotient n σ 2 u p‖ₑ ^ (2 : ℝ)))
      ((volume.restrict T).prod (volume.restrict T)) := by
    have h1 := aemeasurable_gagliardoDiffQuotient_sq_gen n σ S hu
    rw [Measure.prod_restrict, ← aemeasurable_indicator_iff (hS.prod hS)] at h1
    exact h1.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hm2 : AEMeasurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      S.indicator (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) q.1 * K_gap (q.2 - q.1))
      ((volume.restrict T).prod (volume.restrict T)) :=
    (hu_ind.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst)).mul
      (hKgap_meas.comp (continuous_snd.sub continuous_fst).measurable).aemeasurable
  have hm3 : AEMeasurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      S.indicator (fun y ↦ ‖u y‖ₑ ^ (2 : ℝ)) q.2 * K_gap (q.1 - q.2))
      ((volume.restrict T).prod (volume.restrict T)) :=
    (hu_ind.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd)).mul
      (hKgap_meas.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable
  have hrow : ∀ x : EuclideanSpace ℝ (Fin n),
      ∫⁻ y in T, S.indicator (fun z ↦ ‖u z‖ₑ ^ (2 : ℝ)) x * K_gap (y - x) ≤
        S.indicator (fun z ↦ ‖u z‖ₑ ^ (2 : ℝ)) x * ENNReal.ofReal c_out := fun x ↦ by
    have hK_m : Measurable (fun y ↦ K_gap (y - x)) := hKgap_meas.comp (measurable_sub_const x)
    rw [lintegral_const_mul _ hK_m]
    exact mul_le_mul_right ((setLIntegral_le_lintegral T _).trans
      ((measurePreserving_sub_right volume x).lintegral_comp hKgap_meas ▸ hKgap_int)) _
  have hcol : ∫⁻ x in T, S.indicator (fun z ↦ ‖u z‖ₑ ^ (2 : ℝ)) x * ENNReal.ofReal c_out =
      ENNReal.ofReal c_out * ∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_congr fun _ ↦ mul_comm _ _, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator hS, Measure.restrict_restrict_of_subset hST]
  have hterm1 : ∫⁻ q, (S ×ˢ S).indicator (fun p ↦ ‖gagliardoDiffQuotient n σ 2 u p‖ₑ ^ (2 : ℝ)) q
      ∂((volume.restrict T).prod (volume.restrict T)) =
      gagliardoSeminorm n σ 2 S volume u ^ (2 : ℝ) := by
    rw [lintegral_indicator (hS.prod hS), Measure.prod_restrict,
      Measure.restrict_restrict_of_subset (Set.prod_mono hST hST), ← Measure.prod_restrict,
      ← gagliardoSeminorm_rpow_two_eq]
  have hterm2 : ∫⁻ q, S.indicator (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) q.1 * K_gap (q.2 - q.1)
      ∂((volume.restrict T).prod (volume.restrict T)) ≤
      ENNReal.ofReal c_out * ∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_prod _ hm2]; exact (lintegral_mono hrow).trans_eq hcol
  have hterm3 : ∫⁻ q, S.indicator (fun y ↦ ‖u y‖ₑ ^ (2 : ℝ)) q.2 * K_gap (q.1 - q.2)
      ∂((volume.restrict T).prod (volume.restrict T)) ≤
      ENNReal.ofReal c_out * ∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_prod_symm _ hm3]; exact (lintegral_mono hrow).trans_eq hcol
  have hae_TT : ∀ᵐ q ∂((volume.restrict T).prod (volume.restrict T)), q ∈ T ×ˢ T := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (hT.prod hT)
  have hsum_int := (lintegral_add_left' (hm1.add hm2)
      (fun q ↦ S.indicator (fun y ↦ ‖u y‖ₑ ^ (2 : ℝ)) q.2 * K_gap (q.1 - q.2))).trans
    (congrArg (· + _) (lintegral_add_left' hm1
      (fun q ↦ S.indicator (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) q.1 * K_gap (q.2 - q.1))))
  rw [gagliardoSeminorm_rpow_two_eq]
  calc ∫⁻ q, ‖gagliardoDiffQuotient n σ 2 (S.indicator u) q‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict T).prod (volume.restrict T))
      ≤ _ := lintegral_mono_ae (hae_TT.mono hpt)
    _ = _ := hsum_int
    _ ≤ gagliardoSeminorm n σ 2 S volume u ^ (2 : ℝ) +
          ENNReal.ofReal c_out * (∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ)) +
          ENNReal.ofReal c_out * (∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ)) := by
        rw [hterm1]; exact add_le_add (add_le_add le_rfl hterm2) hterm3
    _ = gagliardoSeminorm n σ 2 S volume u ^ (2 : ℝ) +
          ENNReal.ofReal (2 * c_out) * ∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ) := by
        rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add hc_out_nn hc_out_nn, ← two_mul]

/-- Unified fractional Gagliardo zero-extension across a positive gap `δ > 0` between the
support `K ⊆ S` and `T \ S` on $\mathbb{R}^3$. -/
theorem gagliardoSqIntegral_indicator_le {σ δ : ℝ} (hσ0 : 0 < σ) (hδ : 0 < δ)
    {S T K : Set Euclid3} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T)
    (hgap : ∀ x ∈ K, ∀ y ∈ T \ S, δ ≤ ‖x - y‖) :
    ∃ C ≥ 0, ∀ {u : Euclid3 → ℝ}, AEMeasurable u (volume.restrict S) →
      (∀ x ∈ S, x ∉ K → u x = 0) →
      gagliardoSqIntegral σ T (S.indicator u) ≤
        gagliardoSqIntegral σ S u + ENNReal.ofReal C * ∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ) := by
  simpa only [gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral] using
    gagliardoSeminorm_indicator_le (n := 3) hσ0 hδ hS hT hST hgap

/-- Dimension-generic interior zero-extension on an open set `Ω ⊆ EuclideanSpace ℝ (Fin n)`
for any weak-derivative Sobolev jet supported in a compact subset `K ⊆ Ω`: exact $L^2$
preservation and (for $\sigma > 0$) Gagliardo stability. -/
theorem hasMultiIndexWeakDerivOn_interior_zeroExt {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (m : ℕ) :
    (∀ {v : EuclideanSpace ℝ (Fin n) → ℝ}
      {V : multiIndicesLe n m → EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ α : multiIndicesLe n m,
        HasMultiIndexWeakDerivOn Ω α.1 v (V α) ∧ MemLp (V α) 2 (volume.restrict Ω)) →
      (V ⟨0, by simp⟩ =ᵐ[volume.restrict Ω] v) →
      (∀ x ∈ Ω, x ∉ K → v x = 0 ∧ ∀ α : multiIndicesLe n m, V α x = 0) →
      (∀ α : multiIndicesLe n m,
        HasMultiIndexWeakDerivOn univ α.1 (Ω.indicator v) (fun x ↦ Ω.indicator (V α) x) ∧
          MemLp (Ω.indicator (V α)) 2 volume) ∧
      (Ω.indicator v =ᵐ[volume.restrict Ω] v) ∧
      ∀ α : multiIndicesLe n m,
        lpNorm (Ω.indicator (V α)) 2 volume = lpNorm (V α) 2 (volume.restrict Ω)) ∧
    ∀ {σ : ℝ}, 0 < σ → ∃ C ≥ 0,
      ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ}
        {V : multiIndicesLe n m → EuclideanSpace ℝ (Fin n) → ℝ},
        (∀ α : multiIndicesLe n m,
          HasMultiIndexWeakDerivOn Ω α.1 v (V α) ∧ MemLp (V α) 2 (volume.restrict Ω)) →
        (∀ x ∈ Ω, x ∉ K → v x = 0 ∧ ∀ α : multiIndicesLe n m, V α x = 0) →
        ∀ α : multiIndicesLe n m,
          gagliardoSeminorm n σ 2 univ volume (Ω.indicator (V α)) ^ (2 : ℝ) ≤
            gagliardoSeminorm n σ 2 Ω volume (V α) ^ (2 : ℝ) +
              ENNReal.ofReal C * ∫⁻ x in Ω, ‖V α x‖ₑ ^ (2 : ℝ) := by
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_ts⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hΩ hKΩ
  have hgap_ex : ∃ δ > 0,
      ∀ x ∈ K, ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) \ Ω, δ ≤ ‖x - y‖ := by
    by_cases hKne : K.Nonempty
    · by_cases hΩc : Ωᶜ.Nonempty
      · obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt Ωᶜ).continuousOn
        have hx₀_not : x₀ ∉ closure Ωᶜ := by
          rw [hΩ.isClosed_compl.closure_eq]; exact notMem_compl_iff.mpr (hKΩ hx₀K)
        refine ⟨infDist x₀ Ωᶜ, (infDist_pos_iff_notMem_closure hΩc).mp hx₀_not, fun x hxK y hy ↦
          ((hx₀min hxK).trans (infDist_le_dist_of_mem hy.2)).trans_eq (dist_eq_norm x y)⟩
      · exact ⟨1, zero_lt_one, fun _ _ y hy ↦ False.elim (hΩc ⟨y, hy.2⟩)⟩
    · exact ⟨1, zero_lt_one, fun x hxK _ _ ↦ False.elim (hKne ⟨x, hxK⟩)⟩
  obtain ⟨δ, hδ, hgap⟩ := hgap_ex
  refine ⟨fun {v V} hU hae hsupp ↦ ?_, fun {σ} hσ0 ↦ ?_⟩
  · obtain ⟨hU', _⟩ := hasMultiIndexWeakDerivOn_indicator_of_cutoff hΩ (subset_univ Ω) hχ_cd
      (by simpa only [inter_univ] using hχ_ts) hχ_one hU hae hsupp
    refine ⟨fun α ↦ ⟨(hU' α).1, by simpa only [Measure.restrict_univ] using (hU' α).2⟩,
      (ae_restrict_iff' hΩ.measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ indicator_of_mem hx v),
      fun α ↦ ?_⟩
    rw [← toReal_eLpNorm, ← toReal_eLpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
  · obtain ⟨C, hC_nn, hind⟩ := gagliardoSeminorm_indicator_le (n := n) hσ0 hδ hΩ.measurableSet
      MeasurableSet.univ (subset_univ Ω) hgap
    exact ⟨C, hC_nn, fun {v V} hU hsupp α ↦
      hind (hU α).2.aestronglyMeasurable.aemeasurable fun x hxΩ hxK ↦ (hsupp x hxΩ hxK).2 α⟩

/-- Interior zero-extension on an open set `Ω ⊆ ℝ³` for any real $H^m(\Omega)$ jet supported in
a compact subset `K ⊆ Ω`: exact $L^2$ preservation and (for $\sigma > 0$) Gagliardo stability. -/
theorem hasRealSobolevJetOn_interior_zeroExt {Ω K : Set Euclid3} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (m : ℕ) :
    (∀ {v : Euclid3 → ℝ} {V : multiIndicesLe 3 m → Euclid3 → ℝ},
      HasRealSobolevJetOn Ω m v V →
      (∀ x ∈ Ω, x ∉ K → v x = 0 ∧ ∀ α : multiIndicesLe 3 m, V α x = 0) →
      HasRealSobolevJetOn univ m (Ω.indicator v) (fun α ↦ Ω.indicator (V α)) ∧
      (Ω.indicator v =ᵐ[volume.restrict Ω] v) ∧
      ∀ α : multiIndicesLe 3 m,
        lpNorm (Ω.indicator (V α)) 2 volume = lpNorm (V α) 2 (volume.restrict Ω)) ∧
    ∀ {σ : ℝ}, 0 < σ → ∃ C ≥ 0,
      ∀ {v : Euclid3 → ℝ} {V : multiIndicesLe 3 m → Euclid3 → ℝ},
        HasRealSobolevJetOn Ω m v V →
        (∀ x ∈ Ω, x ∉ K → v x = 0 ∧ ∀ α : multiIndicesLe 3 m, V α x = 0) →
        ∀ α : multiIndicesLe 3 m,
          gagliardoSqIntegral σ univ (Ω.indicator (V α)) ≤
            gagliardoSqIntegral σ Ω (V α) + ENNReal.ofReal C * ∫⁻ x in Ω, ‖V α x‖ₑ ^ (2 : ℝ) := by
  obtain ⟨hmain, hgag⟩ := hasMultiIndexWeakDerivOn_interior_zeroExt hΩ hK hKΩ m
  refine ⟨fun {v V} hjet hsupp ↦ ?_, fun {σ} hσ0 ↦ ?_⟩
  · obtain ⟨hall, hae⟩ := hasRealSobolevJetOn_iff.mp hjet
    obtain ⟨hU', hae', hlp⟩ := hmain
      (fun α ↦ ⟨hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn.mp (hall α).1, (hall α).2⟩)
      hae hsupp
    refine ⟨hasRealSobolevJetOn_iff.mpr ⟨fun α ↦
      ⟨hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn.mpr (hU' α).1,
        by simpa only [Measure.restrict_univ] using (hU' α).2⟩, ?_⟩, hae', hlp⟩
    exact ae_restrict_of_ae (by
      filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hae] with x hx
      by_cases hxΩ : x ∈ Ω <;> simp [hxΩ, hx])
  · obtain ⟨C, hC_nn, hC⟩ := hgag hσ0
    exact ⟨C, hC_nn, fun {v V} hjet hsupp α ↦ by
      obtain ⟨hall, _⟩ := hasRealSobolevJetOn_iff.mp hjet
      simpa only [gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral] using
        hC (fun β ↦ ⟨hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn.mp (hall β).1,
          (hall β).2⟩) hsupp α⟩

/-! ### Part 3: Localized Boundary Chart Stein Extension -/

/-- Exact chart-domain identification inside `ball 0 r₀` in arbitrary dimension `n`:
`C.fromCoord ⁻¹' (Ω ∩ ball C.center r₀)` equals
`{y | C.profile (tangentialCoord y) < verticalCoord y} ∩ ball 0 r₀`. -/
lemma fromCoord_preimage_inter_ball_eq {n : ℕ} (C : BoundaryGraphChart n)
    {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hC : C.MatchesCylinder r₀ M Ω) :
    C.fromCoord ⁻¹' (Ω ∩ ball C.center r₀) =
      {y : EuclideanSpace ℝ (Fin n) | C.profile (tangentialCoord y) < verticalCoord y} ∩
        ball 0 r₀ := by
  have hC1 := (BoundaryGraphChart.matchesCylinder_iff.mp hC).1
  ext y; simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, sub_zero, mem_ofPred_eq]
  have hdist : ‖C.fromCoord y - C.center‖ = ‖y‖ := by
    rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C.rotation.symm.norm_map]
  have hcyl : ‖y‖ < r₀ → y ∈ boundaryCylinder n r₀ M := fun hyr ↦ by
    have h1 := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM
      (show C.fromCoord y ∈ ball C.center r₀ by rw [mem_ball, dist_eq_norm, hdist]; exact hyr)
    rwa [C.toCoord_fromCoord] at h1
  rw [hdist]; constructor
  · rintro ⟨hyΩ, hyr⟩
    have hmem : y ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M :=
      ⟨C.mem_image_toCoord.mpr hyΩ, hcyl hyr⟩
    rw [hC1] at hmem; exact ⟨hmem.2, hyr⟩
  · rintro ⟨hyepi, hyr⟩
    have hmem : y ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M := by rw [hC1]; exact ⟨hcyl hyr, hyepi⟩
    exact ⟨C.mem_image_toCoord.mp hmem.1, hyr⟩

private lemma sum_multiIndicesEq_le_sum_multiIndicesLe_real {k m : ℕ} (hk : k ≤ m)
    {f : multiIndicesLe 3 m → ℝ} (hf : ∀ β, 0 ≤ f β) :
    ∑ γ : multiIndicesEq 3 k,
        f ⟨γ.1, mem_multiIndicesLe.mpr ((mem_multiIndicesEq.mp γ.2).le.trans hk)⟩ ≤
      ∑ β : multiIndicesLe 3 m, f β := by
  let g : multiIndicesEq 3 k → multiIndicesLe 3 m :=
    fun γ ↦ ⟨γ.1, mem_multiIndicesLe.mpr ((mem_multiIndicesEq.mp γ.2).le.trans hk)⟩
  have hinj : Function.Injective g :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : multiIndicesLe 3 m ↦ x.1) h)
  rw [← Finset.sum_image (f := f) (g := g) (fun _ _ _ _ h ↦ hinj h)]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- Localized fractional-order Stein Sobolev extension through a single `BoundaryGraphChart 3`
for any real $H^m(\Omega)$ jet supported inside `closedBall C.center (r₀ / 2)` with
$\sigma \in (0, 1)$. -/
theorem hasRealSobolevJetOn_boundaryChart_ext_frac {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (C : BoundaryGraphChart 3) {r₀ M σ : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hC : C.MatchesCylinder r₀ M Ω) (m : ℕ) :
    ∃ K ≥ 0, ∀ (v : Euclid3 → ℝ) (V : multiIndicesLe 3 m → Euclid3 → ℝ),
      HasRealSobolevJetOn Ω m v V →
      (∀ x ∈ Ω, x ∉ closedBall C.center (r₀ / 2) →
        v x = 0 ∧ ∀ α : multiIndicesLe 3 m, V α x = 0) →
      ∃ (w : Euclid3 → ℝ) (W : multiIndicesLe 3 m → Euclid3 → ℝ),
        HasRealSobolevJetOn univ m w W ∧
        (w =ᵐ[volume.restrict Ω] v) ∧
        (∀ α : multiIndicesLe 3 m,
          lpNorm (W α) 2 volume ≤
            K * ∑ β : multiIndicesLe 3 m, lpNorm (V β) 2 (volume.restrict Ω)) ∧
        ∀ α : multiIndicesEq 3 m,
          gagliardoSqIntegral σ univ
              (W ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩) ≤
            ENNReal.ofReal K *
              ((∑ β : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖V β x‖ₑ ^ (2 : ℝ)) +
               ∑ γ : multiIndicesEq 3 m,
                 gagliardoSqIntegral σ Ω
                   (V ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩)) := by
  let Ω_loc : Set Euclid3 := Ω ∩ ball C.center r₀
  let E : Set Euclid3 := epigraph3 C.profile
  let E_loc : Set Euclid3 := E ∩ ball (0 : Euclid3) r₀
  have hΩ_loc_open : IsOpen Ω_loc := hΩ.inter isOpen_ball
  have hE_open : IsOpen E := isOpen_epigraph3 (continuous_of_lipschitz_profile hM.le hlip)
  have hE_loc_open : IsOpen E_loc := hE_open.inter isOpen_ball
  let e_from := boundaryGraphChartFromCoordEquiv C
  let e_to := boundaryGraphChartToCoordEquiv C
  have hpre_from : e_from ⁻¹' Ω_loc = E_loc := by
    rw [coe_boundaryGraphChartFromCoordEquiv]
    have h1 := fromCoord_preimage_inter_ball_eq C hr₀ hM.le hC
    rwa [← epigraph3_eq_verticalCoord] at h1
  have hpre_to : e_to ⁻¹' E_loc = Ω_loc := by
    rw [coe_boundaryGraphChartToCoordEquiv]
    ext x; change C.toCoord x ∈ E_loc ↔ x ∈ Ω_loc
    have h1 : C.fromCoord ⁻¹' Ω_loc = E_loc := coe_boundaryGraphChartFromCoordEquiv C ▸ hpre_from
    rw [← h1, mem_preimage, C.fromCoord_toCoord]
  let K_E : Set Euclid3 := closedBall (0 : Euclid3) (r₀ / 2) ∩ E
  let χ : ContDiffBump (0 : Euclid3) := ⟨5 * r₀ / 8, 3 * r₀ / 4, by linarith, by linarith⟩
  have hχ_ts : tsupport χ ∩ E ⊆ E_loc := fun y ⟨hyχ, hyE⟩ ↦ ⟨hyE, mem_ball.mpr
    ((mem_closedBall.mp (χ.tsupport_eq ▸ hyχ)).trans_lt (by change 3 * r₀ / 4 < r₀; linarith))⟩
  have hχ_one : ∀ y ∈ K_E, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy ↦
    χ.eventuallyEq_one_of_mem_ball (mem_ball.mpr ((mem_closedBall.mp hy.1).trans_lt
      (by change r₀ / 2 < 5 * r₀ / 8; linarith)))
  have hgap_E : ∀ x ∈ K_E, ∀ y ∈ E \ E_loc, r₀ / 2 ≤ ‖x - y‖ :=
    fun x ⟨hx_cb, _⟩ y ⟨hyE, hy_not⟩ ↦ by
      have hx_le : ‖x‖ ≤ r₀ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx_cb
      have hy_ge : r₀ ≤ ‖y‖ := by
        by_contra hlt; exact hy_not ⟨hyE, by simpa [mem_ball, dist_eq_norm] using not_le.mp hlt⟩
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
      rw [norm_sub_rev] at htri; linarith
  let η : ContDiffBump C.center := ⟨r₀ / 2, 3 * r₀ / 4, by linarith, by linarith⟩
  obtain ⟨C_iso, hC_iso_nn, hiso⟩ := hasRealSobolevJetOn_comp_affineIsometryEquiv m
  obtain ⟨C_ind, hC_ind_nn, hind_gag⟩ := gagliardoSqIntegral_indicator_le hσ0 (half_pos hr₀)
    hE_loc_open.measurableSet hE_open.measurableSet inter_subset_left hgap_E
  obtain ⟨C_ext, hC_ext_nn, hext⟩ :=
    steinEpigraphExt_fractional_jet hM hlip m (m + 2) le_rfl hσ0 hσ1
  have hh1_univ := gagliardoSqIntegral_univ_le_of_hasRealSobolevJetOn_one hσ0 hσ1
  obtain ⟨c_η, C_η, hC_η_nn, _, hmul_η⟩ :=
    exists_leibniz_jet_mul_smooth_fractional_of_h1 (Ω := univ) hσ0 hσ1
      (by simpa only [Measure.restrict_univ] using hh1_univ) η η.contDiff η.hasCompactSupport m
  let N_m : ℝ := (Fintype.card (multiIndicesLe 3 m) : ℝ)
  let N_eq : ℝ := (Fintype.card (multiIndicesEq 3 m) : ℝ)
  let K_V3 : ℝ := C_ext * N_m * C_iso
  let K_V4 : ℝ := C_iso * N_m * K_V3
  let K_lp : ℝ := C_η * N_m * K_V4
  let K₂ : ℝ := max ((1 + C_ind) * (C_iso ^ 2 * N_m)) C_iso
  let K_V4_gag : ℝ := C_iso * N_eq * (C_ext * N_eq * K₂)
  let K_gag : ℝ := C_η * (N_m * (K_V4 ^ 2 * N_m) + K_V4_gag)
  let K : ℝ := max K_lp K_gag
  refine ⟨K, (by positivity : 0 ≤ K_lp).trans (le_max_left _ _), fun v V hjet hsupp ↦ ?_⟩
  obtain ⟨hjet_all, hae⟩ := hasRealSobolevJetOn_iff.mp hjet
  have hjet_loc : HasRealSobolevJetOn Ω_loc m v V := by
    obtain ⟨hU', hae'⟩ := hasMultiIndexWeakDerivOn_mono_meas hΩ_loc_open.measurableSet
      inter_subset_left (fun α ↦ ⟨hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn.mp
        (hjet_all α).1, (hjet_all α).2⟩) hae
    exact hasRealSobolevJetOn_iff.mpr ⟨fun α ↦
      ⟨hasMultiIndexWeakDeriv_iff_hasMultiIndexWeakDerivOn.mpr (hU' α).1, (hU' α).2⟩, hae'⟩
  obtain ⟨V₁, hV₁_jet_raw, hV₁_zero, hV₁_lp_raw, hV₁_gag_raw⟩ := hiso e_from Ω_loc v V hjet_loc
  rw [hpre_from] at hV₁_jet_raw hV₁_lp_raw hV₁_gag_raw
  have he_from_coe : (e_from : Euclid3 → Euclid3) = C.fromCoord :=
    coe_boundaryGraphChartFromCoordEquiv C
  rw [show v ∘ e_from = v ∘ C.fromCoord from congrArg (v ∘ ·) he_from_coe] at hV₁_jet_raw
  have hV₁_supp : ∀ y ∈ E_loc, y ∉ K_E →
      (v ∘ C.fromCoord) y = 0 ∧ ∀ α : multiIndicesLe 3 m, V₁ α y = 0 := fun y hyE_loc hyKE ↦ by
    have hx_mem : C.fromCoord y ∈ Ω_loc := by
      rw [← he_from_coe]; exact (Set.ext_iff.mp hpre_from y).mpr hyE_loc
    have hx_not_cb : C.fromCoord y ∉ closedBall C.center (r₀ / 2) := fun hmem ↦ hyKE ⟨by
      have h1 : ‖C.fromCoord y - C.center‖ ≤ r₀ / 2 := by
        simpa [mem_closedBall, dist_eq_norm] using hmem
      rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C.rotation.symm.norm_map] at h1
      simpa [mem_closedBall, dist_eq_norm] using h1, hyE_loc.1⟩
    have hv0 := hsupp (C.fromCoord y) hx_mem.1 hx_not_cb
    exact ⟨hv0.1, hV₁_zero y fun β ↦ by simpa [he_from_coe] using hv0.2 β⟩
  let v₂ : Euclid3 → ℝ := E_loc.indicator (v ∘ C.fromCoord)
  let V₂ : multiIndicesLe 3 m → Euclid3 → ℝ := fun α ↦ E_loc.indicator (V₁ α)
  have hV₂_jet : HasRealSobolevJetOn E m v₂ V₂ :=
    hasRealSobolevJetOn_indicator_of_cutoff hE_loc_open inter_subset_left χ.contDiff hχ_ts
      hχ_one hV₁_jet_raw hV₁_supp
  have hV₂_bd : ∃ R : ℝ, ∀ᵐ y ∂volume.restrict E, R < ‖y‖ → v₂ y = 0 :=
    ⟨r₀, Eventually.of_forall fun y hy ↦ indicator_of_notMem (fun hm ↦ by
      linarith [show ‖y‖ < r₀ by simpa [mem_ball, dist_eq_norm] using hm.2]) _⟩
  obtain ⟨V₃, hV₃_jet, hV₃_ae, hV₃_lp, hV₃_gag⟩ := hext v₂ V₂ hV₂_jet hV₂_bd
  let v₃ : Euclid3 → ℝ := steinEpigraphExt C.profile M (m + 2) v₂
  obtain ⟨V₄, hV₄_jet_raw, _, hV₄_lp_raw, hV₄_gag_raw⟩ := hiso e_to univ v₃ V₃ hV₃_jet
  rw [preimage_univ, show v₃ ∘ e_to = v₃ ∘ C.toCoord from
    congrArg (v₃ ∘ ·) (coe_boundaryGraphChartToCoordEquiv C)] at hV₄_jet_raw
  rw [preimage_univ] at hV₄_lp_raw hV₄_gag_raw
  let v₄ : Euclid3 → ℝ := v₃ ∘ C.toCoord
  obtain ⟨hW_jet, hW_lp_raw, hW_gag_raw⟩ := hmul_η v₄ V₄ hV₄_jet_raw
  let w : Euclid3 → ℝ := fun x ↦ η x * v₄ x
  let W : multiIndicesLe 3 m → Euclid3 → ℝ := fun α x ↦ ∑ β : multiIndicesLe 3 m, c_η α β x * V₄ β x
  have hv₃_eq_v₂ : v₃ =ᵐ[volume.restrict E] v₂ :=
    (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset (subset_univ E)
      (hasRealSobolevJetOn_iff.mp hV₃_jet).2)).trans
      ((show V₃ ⟨0, by simp⟩ =ᵐ[volume.restrict E] V₂ ⟨0, by simp⟩ from hV₃_ae ⟨0, by simp⟩).trans
        (hasRealSobolevJetOn_iff.mp hV₂_jet).2)
  have hmp_to : MeasurePreserving C.toCoord (volume.restrict Ω_loc) (volume.restrict E_loc) := by
    have h1 := (affineIsometryEquiv_measurePreserving e_to).restrict_preimage_emb
      (affineIsometryEquiv_measurableEmbedding e_to) E_loc
    rwa [hpre_to, coe_boundaryGraphChartToCoordEquiv] at h1
  have hv₄_eq_loc : v₄ =ᵐ[volume.restrict Ω_loc] v := by
    refine (hmp_to.quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hv₃_eq_v₂)).trans
      ((ae_restrict_iff' hΩ_loc_open.measurableSet).mpr (Eventually.of_forall fun x hx ↦ ?_))
    have hxE : C.toCoord x ∈ E_loc := by
      rw [← coe_boundaryGraphChartToCoordEquiv C]; exact (Set.ext_iff.mp hpre_to x).mpr hx
    simp [v₂, indicator_of_mem hxE, C.fromCoord_toCoord]
  have hw_ae : w =ᵐ[volume.restrict Ω] v := by
    refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
    filter_upwards [(ae_restrict_iff' hΩ_loc_open.measurableSet).mp hv₄_eq_loc] with x hx_loc hxΩ
    by_cases hcb : x ∈ closedBall C.center (r₀ / 2)
    · simp [w, η.one_of_mem_closedBall (by simpa [η] using hcb),
        hx_loc ⟨hxΩ, mem_ball.mpr ((mem_closedBall.mp hcb).trans_lt (by linarith))⟩]
    · have hv0 : v x = 0 := (hsupp x hxΩ hcb).1
      by_cases hb : x ∈ ball C.center r₀
      · simp [w, hx_loc ⟨hxΩ, hb⟩, hv0]
      · simp [w, η.zero_of_le_dist (show η.rOut ≤ dist x C.center by
          have : r₀ ≤ dist x C.center := by simpa [mem_ball] using hb
          change 3 * r₀ / 4 ≤ _; linarith), hv0]
  let S_lp : ℝ := ∑ β : multiIndicesLe 3 m, lpNorm (V β) 2 (volume.restrict Ω)
  have hS_lp_nn : 0 ≤ S_lp := Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg
  have hV_loc_lp : ∀ β : multiIndicesLe 3 m,
      lpNorm (V β) 2 (volume.restrict Ω_loc) ≤ lpNorm (V β) 2 (volume.restrict Ω) := fun β ↦ by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hjet_all β).2.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
  have hV₁_lp : ∀ α : multiIndicesLe 3 m,
      lpNorm (V₁ α) 2 (volume.restrict E_loc) ≤ C_iso * S_lp := fun α ↦ by
    have hk : multiIndexAbs α.1 ≤ m := mem_multiIndicesLe.mp α.2
    refine (hV₁_lp_raw (multiIndexAbs α.1) hk α rfl).trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun γ _ ↦ hV_loc_lp _).trans
        (sum_multiIndicesEq_le_sum_multiIndicesLe_real hk fun _ ↦ lpNorm_nonneg)) hC_iso_nn)
  have hV₂_lp_eq : ∀ α : multiIndicesLe 3 m,
      lpNorm (V₂ α) 2 (volume.restrict E) = lpNorm (V₁ α) 2 (volume.restrict E_loc) := fun α ↦ by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict hE_loc_open.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict_of_subset inter_subset_left]
  have hV₃_lp_bd : ∀ α : multiIndicesLe 3 m, lpNorm (V₃ α) 2 volume ≤ K_V3 * S_lp := fun α ↦ by
    have hk : multiIndexAbs α.1 ≤ m := mem_multiIndicesLe.mp α.2
    have hsum := (sum_multiIndicesEq_le_sum_multiIndicesLe_real hk fun _ ↦ lpNorm_nonneg).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun β _ ↦ (hV₂_lp_eq β).trans_le (hV₁_lp β)).trans_eq
        (by rw [Finset.card_univ, nsmul_eq_mul]))
    exact ((hV₃_lp (multiIndexAbs α.1) hk α rfl).trans
      (mul_le_mul_of_nonneg_left hsum hC_ext_nn)).trans_eq (by ring)
  have hV₄_lp_bd : ∀ α : multiIndicesLe 3 m, lpNorm (V₄ α) 2 volume ≤ K_V4 * S_lp := fun α ↦ by
    have hk : multiIndexAbs α.1 ≤ m := mem_multiIndicesLe.mp α.2
    have h1 := hV₄_lp_raw (multiIndexAbs α.1) hk α rfl; simp only [Measure.restrict_univ] at h1
    have hsum := (sum_multiIndicesEq_le_sum_multiIndicesLe_real hk fun _ ↦ lpNorm_nonneg).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun β _ ↦ hV₃_lp_bd β).trans_eq
        (by rw [Finset.card_univ, nsmul_eq_mul]))
    exact (h1.trans (mul_le_mul_of_nonneg_left hsum hC_iso_nn)).trans_eq (by ring)
  have hW_lp_final : ∀ α : multiIndicesLe 3 m, lpNorm (W α) 2 volume ≤ K * S_lp := fun α ↦ by
    have hsum := (Finset.sum_le_card_nsmul _ _ _ fun β _ ↦ hV₄_lp_bd β).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul])
    have hW_lp := by simpa only [Measure.restrict_univ] using hW_lp_raw α
    exact ((hW_lp.trans (mul_le_mul_of_nonneg_left hsum hC_η_nn)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_lp_nn)
  let S_sq : ℝ≥0∞ := ∑ β : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖V β x‖ₑ ^ (2 : ℝ)
  let S_gag : ℝ≥0∞ := ∑ γ : multiIndicesEq 3 m,
    gagliardoSqIntegral σ Ω (V ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩)
  have hV₁_sq : ∀ α : multiIndicesLe 3 m,
      ∫⁻ y in E_loc, ‖V₁ α y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C_iso ^ 2 * N_m) * S_sq := fun α ↦
    lintegral_enorm_sq_le_of_lpNorm_sum ((hasRealSobolevJetOn_iff.mp hV₁_jet_raw).1 α).2
      (fun β ↦ (hjet_all β).2) (hV₁_lp α)
  have hV₂_sq : ∀ α : multiIndicesLe 3 m,
      ∫⁻ y in E, ‖V₂ α y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C_iso ^ 2 * N_m) * S_sq := fun α ↦ by
    rw [lintegral_enorm_sq_eq_lpNorm_sq ((hasRealSobolevJetOn_iff.mp hV₂_jet).1 α).2, hV₂_lp_eq α,
      ← lintegral_enorm_sq_eq_lpNorm_sq ((hasRealSobolevJetOn_iff.mp hV₁_jet_raw).1 α).2]
    exact hV₁_sq α
  have hV₄_sq : ∀ α : multiIndicesLe 3 m,
      ∫⁻ x : Euclid3, ‖V₄ α x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (K_V4 ^ 2 * N_m) * S_sq := fun α ↦
    lintegral_enorm_sq_le_of_lpNorm_sum
      (by simpa [Measure.restrict_univ] using ((hasRealSobolevJetOn_iff.mp hV₄_jet_raw).1 α).2)
      (fun β ↦ (hjet_all β).2) (hV₄_lp_bd α)
  have hV₂_comb : ∀ γ : multiIndicesEq 3 m,
      let γ' : multiIndicesLe 3 m := ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩
      (∫⁻ y in E, ‖V₂ γ' y‖ₑ ^ (2 : ℝ)) + gagliardoSqIntegral σ E (V₂ γ') ≤
        ENNReal.ofReal K₂ * (S_sq + S_gag) := fun γ ↦ by
    let γ' : multiIndicesLe 3 m := ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩
    have hV₁_g : gagliardoSqIntegral σ E_loc (V₁ γ') ≤ ENNReal.ofReal C_iso * S_gag :=
      (hV₁_gag_raw σ γ).trans (mul_le_mul_right (Finset.sum_le_sum fun δ _ ↦
        gagliardoSqIntegral_mono_set σ inter_subset_left _) _)
    have hV₂_g := hind_gag
      ((hasRealSobolevJetOn_iff.mp hV₁_jet_raw).1 γ').2.aestronglyMeasurable.aemeasurable
      fun y hyE hyK ↦ (hV₁_supp y hyE hyK).2 γ'
    calc (∫⁻ y in E, ‖V₂ γ' y‖ₑ ^ (2 : ℝ)) + gagliardoSqIntegral σ E (V₂ γ')
        ≤ ENNReal.ofReal (C_iso ^ 2 * N_m) * S_sq + (ENNReal.ofReal C_iso * S_gag +
            ENNReal.ofReal C_ind * (ENNReal.ofReal (C_iso ^ 2 * N_m) * S_sq)) :=
          add_le_add (hV₂_sq γ') (hV₂_g.trans (add_le_add hV₁_g (mul_le_mul_right (hV₁_sq γ') _)))
      _ = ENNReal.ofReal ((1 + C_ind) * (C_iso ^ 2 * N_m)) * S_sq +
            ENNReal.ofReal C_iso * S_gag := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_ind_nn, one_add_mul,
            ENNReal.ofReal_add (by positivity) (by positivity)]
          ring
      _ ≤ ENNReal.ofReal K₂ * (S_sq + S_gag) := by
          rw [mul_add]; exact add_le_add
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  have hV₃_gag_bd : ∀ γ : multiIndicesEq 3 m, gagliardoSqIntegral σ univ
      (V₃ ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) ≤
      ENNReal.ofReal (C_ext * N_eq * K₂) * (S_sq + S_gag) := fun γ ↦
    ((hV₃_gag γ).trans (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun δ _ ↦
      hV₂_comb δ) _)).trans_eq (by
        rw [Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
          show (Fintype.card (multiIndicesEq 3 m) : ℝ≥0∞) = ENNReal.ofReal N_eq by simp [N_eq],
          ← ENNReal.ofReal_mul hC_ext_nn, ← ENNReal.ofReal_mul (by positivity)])
  have hV₄_gag_bd : ∀ α : multiIndicesEq 3 m, gagliardoSqIntegral σ univ
      (V₄ ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩) ≤
      ENNReal.ofReal K_V4_gag * (S_sq + S_gag) := fun α ↦
    ((hV₄_gag_raw σ α).trans (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun γ _ ↦
      hV₃_gag_bd γ) _)).trans_eq (by
        rw [Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
          show (Fintype.card (multiIndicesEq 3 m) : ℝ≥0∞) = ENNReal.ofReal N_eq by simp [N_eq],
          ← ENNReal.ofReal_mul hC_iso_nn, ← ENNReal.ofReal_mul (by positivity)])
  refine ⟨w, W, hW_jet, hw_ae, hW_lp_final, fun α ↦ ?_⟩
  have hsum_V₄_sq : ∑ β : multiIndicesLe 3 m, ∫⁻ x : Euclid3, ‖V₄ β x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (N_m * (K_V4 ^ 2 * N_m)) * S_sq :=
    (Finset.sum_le_card_nsmul _ _ _ fun β _ ↦ hV₄_sq β).trans_eq (by
      rw [Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        show (Fintype.card (multiIndicesLe 3 m) : ℝ≥0∞) = ENNReal.ofReal N_m by simp [N_m],
        ← ENNReal.ofReal_mul (by positivity)])
  have hW_gag := by simpa only [Measure.restrict_univ] using hW_gag_raw α
  calc gagliardoSqIntegral σ univ
          (W ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩)
      ≤ ENNReal.ofReal C_η * (ENNReal.ofReal (N_m * (K_V4 ^ 2 * N_m)) * (S_sq + S_gag) +
            ENNReal.ofReal K_V4_gag * (S_sq + S_gag)) :=
        hW_gag.trans (mul_le_mul_right (add_le_add
          (hsum_V₄_sq.trans (mul_le_mul_right le_self_add _)) (hV₄_gag_bd α)) _)
    _ = ENNReal.ofReal K_gag * (S_sq + S_gag) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul hC_η_nn]
    _ ≤ ENNReal.ofReal K * (S_sq + S_gag) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

/-- Localized integer-order Stein Sobolev extension through a single `BoundaryGraphChart 3`
for any real $H^m(\Omega)$ jet supported inside `closedBall C.center (r₀ / 2)`. -/
theorem hasRealSobolevJetOn_boundaryChart_ext_int {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (C : BoundaryGraphChart 3) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hC : C.MatchesCylinder r₀ M Ω) (m : ℕ) :
    ∃ K ≥ 0, ∀ (v : Euclid3 → ℝ) (V : multiIndicesLe 3 m → Euclid3 → ℝ),
      HasRealSobolevJetOn Ω m v V →
      (∀ x ∈ Ω, x ∉ closedBall C.center (r₀ / 2) →
        v x = 0 ∧ ∀ α : multiIndicesLe 3 m, V α x = 0) →
      ∃ (w : Euclid3 → ℝ) (W : multiIndicesLe 3 m → Euclid3 → ℝ),
        HasRealSobolevJetOn univ m w W ∧
        (w =ᵐ[volume.restrict Ω] v) ∧
        ∀ α : multiIndicesLe 3 m,
          lpNorm (W α) 2 volume ≤
            K * ∑ β : multiIndicesLe 3 m, lpNorm (V β) 2 (volume.restrict Ω) := by
  obtain ⟨K, hK_nn, hfrac⟩ :=
    hasRealSobolevJetOn_boundaryChart_ext_frac hΩ C hr₀ hM (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hlip hC m
  exact ⟨K, hK_nn, fun v V hjet hsupp ↦ by
    obtain ⟨w, W, hW, hae, hlp, _⟩ := hfrac v V hjet hsupp; exact ⟨w, W, hW, hae, hlp⟩⟩

end SteinChartLocalization

end PaperLib.MeasureTheory
