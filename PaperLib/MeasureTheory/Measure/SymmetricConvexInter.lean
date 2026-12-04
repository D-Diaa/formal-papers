/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real

import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Intersection Volume of Translated Origin-Symmetric Convex Sets

In a finite-dimensional real inner product space $E$ equipped with its canonical Borel Lebesgue
measure, the intersection of two origin-symmetric convex null-measurable sets $K$ and $L$ achieves
its maximum volume when both sets are centered at the origin: for every $a, b \in E$,
$\mathrm{vol}((a + K) \cap (b + L)) \le \mathrm{vol}(K \cap L)$.

The proof combines translation and reflection invariance of Lebesgue measure with the
multiplicative Brunn--Minkowski inequality at weight $\theta = 1/2$: setting
$A = K \cap (u + L)$, the reflection $-A$ has the same measure as $A$, and origin-symmetry
together with convexity of $K$ and $L$ yields
$\tfrac{1}{2} A + \tfrac{1}{2} (-A) \subseteq K \cap L$. The same bound passes immediately to
real-valued volumes (under finiteness of $\mathrm{vol}(K \cap L)$) and to images under continuous
linear equivalences $T, S : E \simeq_L[\mathbb{R}] E$.

## Main results

- `MeasureTheory.volume_inter_vadd_le_of_convex_symmetric`: for origin-symmetric convex
  null-measurable sets `K, L ⊆ E` and `u : E`, `volume (K ∩ (u +ᵥ L)) ≤ volume (K ∩ L)`.
- `MeasureTheory.volume_vadd_inter_vadd_le_of_convex_symmetric`: two-sided translation version
  `volume ((a +ᵥ K) ∩ (b +ᵥ L)) ≤ volume (K ∩ L)` for all `a, b : E`.
- `MeasureTheory.volume_real_vadd_inter_vadd_le_of_convex_symmetric`: real-valued volume version
  assuming `volume (K ∩ L) ≠ ⊤`.
- `MeasureTheory.volume_vadd_image_inter_vadd_image_le`: affine-image version
  `volume ((a +ᵥ T '' K) ∩ (b +ᵥ S '' L)) ≤ volume (T '' K ∩ S '' L)` for continuous linear
  equivalences `T, S : E ≃L[ℝ] E`.

## References

- T. W. Anderson, *The Integral of a Symmetric Unimodal Function over a Symmetric Convex Set and
  Some Probability Inequalities*, Proceedings of the American Mathematical Society (1955),
  `doi:10.1090/s0002-9939-1955-0069229-1`.
- R. J. Gardner, *The Brunn-Minkowski inequality*, Bulletin of the American Mathematical Society
  (2002), `doi:10.1090/s0273-0979-02-00941-2`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`, `ISBN 0-521-46576-1`.
- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996,
  `doi:10.1007/978-3-642-62010-2`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace MeasureTheory

section AlgebraicHelpers

private lemma neg_inter_vadd_eq {E : Type*} [AddCommGroup E] {K L : Set E}
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hL_sym : ∀ x ∈ L, -x ∈ L) (u : E) :
    -(K ∩ (u +ᵥ L)) = K ∩ ((-u) +ᵥ L) := by
  ext x
  simp only [mem_neg, mem_inter_iff, mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨hxK, y, hyL, hxy⟩
    refine ⟨by simpa using hK_sym (-x) hxK, -y, hL_sym y hyL, ?_⟩
    rw [← neg_neg x, ← hxy]
    abel
  · rintro ⟨hxK, y, hyL, hxy⟩
    exact ⟨hK_sym x hxK, -y, hL_sym y hyL, by rw [← hxy]; abel⟩

private lemma half_smul_add_half_smul_neg_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K L : Set E} (hK_conv : Convex ℝ K) (hL_conv : Convex ℝ L)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hL_sym : ∀ x ∈ L, -x ∈ L) (u : E) :
    (1 / 2 : ℝ) • (K ∩ (u +ᵥ L)) + (1 / 2 : ℝ) • (-(K ∩ (u +ᵥ L))) ⊆ K ∩ L := by
  rintro z ⟨a, ha, b, hb, rfl⟩
  rcases ha with ⟨x, ⟨hxK, x', hx'L, rfl⟩, rfl⟩
  rcases hb with ⟨y, hyneg, rfl⟩
  rw [neg_inter_vadd_eq hK_sym hL_sym u] at hyneg
  rcases hyneg with ⟨hyK, y', hy'L, rfl⟩
  have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_add : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  refine ⟨hK_conv hxK hyK hhalf_nonneg hhalf_nonneg hhalf_add, ?_⟩
  have hcomb : (1 / 2 : ℝ) • (u +ᵥ x') + (1 / 2 : ℝ) • ((-u) +ᵥ y') =
      (1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • y' := by
    simp only [vadd_eq_add, smul_add, smul_neg]
    abel
  dsimp only
  rw [hcomb]
  exact hL_conv hx'L hy'L hhalf_nonneg hhalf_nonneg hhalf_add

end AlgebraicHelpers

section SymmetricConvexInter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translating one of two origin-symmetric convex null-measurable sets in a finite-dimensional
real inner product space cannot increase the Lebesgue measure of their intersection. -/
theorem volume_inter_vadd_le_of_convex_symmetric {K L : Set E}
    (hK_conv : Convex ℝ K) (hL_conv : Convex ℝ L)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hL_sym : ∀ x ∈ L, -x ∈ L)
    (hK_meas : NullMeasurableSet K volume) (hL_meas : NullMeasurableSet L volume)
    (u : E) :
    volume (K ∩ (u +ᵥ L)) ≤ volume (K ∩ L) := by
  set A : Set E := K ∩ (u +ᵥ L)
  have hA_meas : NullMeasurableSet A volume := hK_meas.inter (hL_meas.vadd u)
  have hnegA_meas : NullMeasurableSet (-A) volume :=
    hA_meas.preimage (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hBM := TauCeti.volume_rpow_mul_volume_rpow_le (A := A) hnegA_meas
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, Measure.measure_neg volume A] at hBM
  have hlhs : volume A ^ (1 / 2 : ℝ) * volume A ^ (1 / 2 : ℝ) = volume A := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  rw [hlhs] at hBM
  exact hBM.trans (measure_mono (half_smul_add_half_smul_neg_subset
    hK_conv hL_conv hK_sym hL_sym u))

/-- Independently translating two origin-symmetric convex null-measurable sets in a
finite-dimensional real inner product space cannot increase the Lebesgue measure of their
intersection. -/
theorem volume_vadd_inter_vadd_le_of_convex_symmetric {K L : Set E}
    (hK_conv : Convex ℝ K) (hL_conv : Convex ℝ L)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hL_sym : ∀ x ∈ L, -x ∈ L)
    (hK_meas : NullMeasurableSet K volume) (hL_meas : NullMeasurableSet L volume)
    (a b : E) :
    volume ((a +ᵥ K) ∩ (b +ᵥ L)) ≤ volume (K ∩ L) := by
  have hshift : (a +ᵥ K) ∩ (b +ᵥ L) = a +ᵥ (K ∩ ((b - a) +ᵥ L)) := by
    rw [vadd_set_inter, vadd_vadd, add_sub_cancel]
  rw [hshift, measure_vadd]
  exact volume_inter_vadd_le_of_convex_symmetric
    hK_conv hL_conv hK_sym hL_sym hK_meas hL_meas (b - a)

/-- Real-valued version of `MeasureTheory.volume_vadd_inter_vadd_le_of_convex_symmetric`,
assuming the centered intersection `K ∩ L` has finite Lebesgue measure. -/
theorem volume_real_vadd_inter_vadd_le_of_convex_symmetric {K L : Set E}
    (hK_conv : Convex ℝ K) (hL_conv : Convex ℝ L)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hL_sym : ∀ x ∈ L, -x ∈ L)
    (hK_meas : NullMeasurableSet K volume) (hL_meas : NullMeasurableSet L volume)
    (hKL_fin : volume (K ∩ L) ≠ ⊤) (a b : E) :
    volume.real ((a +ᵥ K) ∩ (b +ᵥ L)) ≤ volume.real (K ∩ L) := by
  simpa only [measureReal_def] using ENNReal.toReal_mono hKL_fin
    (volume_vadd_inter_vadd_le_of_convex_symmetric
      hK_conv hL_conv hK_sym hL_sym hK_meas hL_meas a b)

private lemma nullMeasurableSet_image_continuousLinearEquiv
    (T : E ≃L[ℝ] E) {s : Set E} (hs : NullMeasurableSet s volume) :
    NullMeasurableSet (T '' s) volume := by
  obtain ⟨t, ht, hst⟩ := hs
  refine ⟨T '' t, T.toEquiv.image_eq_preimage_symm t ▸ ht.preimage T.symm.continuous.measurable, ?_⟩
  rw [← measure_symmDiff_eq_zero_iff] at hst ⊢
  rw [← Set.image_symmDiff T.injective]
  change volume (T.toLinearMap '' symmDiff s t) = 0
  rw [Measure.addHaar_image_linearMap volume T.toLinearMap, hst, mul_zero]

/-- Translating images of two origin-symmetric convex null-measurable sets under continuous
linear equivalences `T, S : E ≃L[ℝ] E` cannot increase the Lebesgue measure of their
intersection. -/
theorem volume_vadd_image_inter_vadd_image_le {K L : Set E}
    (hK_conv : Convex ℝ K) (hL_conv : Convex ℝ L)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hL_sym : ∀ x ∈ L, -x ∈ L)
    (hK_meas : NullMeasurableSet K volume) (hL_meas : NullMeasurableSet L volume)
    (T S : E ≃L[ℝ] E) (a b : E) :
    volume ((a +ᵥ T '' K) ∩ (b +ᵥ S '' L)) ≤ volume (T '' K ∩ S '' L) := by
  refine volume_vadd_inter_vadd_le_of_convex_symmetric
    (hK_conv.linear_image T.toLinearMap) (hL_conv.linear_image S.toLinearMap)
    ?_ ?_ (nullMeasurableSet_image_continuousLinearEquiv T hK_meas)
    (nullMeasurableSet_image_continuousLinearEquiv S hL_meas) a b
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK_sym x hx, map_neg T x⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hL_sym y hy, map_neg S y⟩

end SymmetricConvexInter

end MeasureTheory
