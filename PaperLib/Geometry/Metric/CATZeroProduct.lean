module

public import PaperLib.Geometry.Metric.BusemannSpace
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Metric.RealTree.Projection
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Topology.MetricSpace.CATZero

/-!
# Finite $\ell^2$ Products of Geodesic Spaces, $\mathrm{CAT}(0)$ Spaces, and Metric Trees

This module establishes that finite $\ell^2$ products (`PiLp 2` and `WithLp 2`) preserve geodesic
spaces and $\mathrm{CAT}(0)$ spaces (in the Bruhat--Tits midpoint formulation of
`TauCeti.IsCATZeroSpace`), and in particular that finite $\ell^2$ products of metric trees
($\mathbb{R}$-trees) are $\mathrm{CAT}(0)$ spaces.

To preserve global typeclass hygiene, all product preservation results are exported as explicit
theorems rather than global instances on `PiLp` or `WithLp`.

## Main declarations

- `PiLp.isGeodesicSpace_two`: finite $\ell^2$ products of geodesic pseudometric spaces are
  geodesic.
- `PiLp.isCATZeroSpace_two`: finite $\ell^2$ products of $\mathrm{CAT}(0)$ pseudometric spaces are
  $\mathrm{CAT}(0)$.
- `PiLp.isCATZeroSpace_two_of_isRealTree`: finite $\ell^2$ products of metric trees are
  $\mathrm{CAT}(0)$.
- `WithLp.isGeodesicSpace_two`, `WithLp.isCATZeroSpace_two`,
  `WithLp.isCATZeroSpace_two_of_isRealTree`: binary $\ell^2$ product counterparts on
  `WithLp 2 (X × Y)`.
- `Metric.StarTree.completeSpace`: every star tree `Metric.StarTree ι` is a complete metric space.
- `Metric.isCATZeroSpace_withLp_two_starTree`, `Metric.completeSpace_withLp_two_starTree`,
  `Metric.isCATZeroSpace_piLp_fin_two_starTree`, `Metric.completeSpace_piLp_fin_two_starTree`:
  concrete complete $\mathrm{CAT}(0)$ product-of-trees witnesses.
- `Metric.not_isCATZeroSpace_real_prod`: sharpness witness showing that the $\ell^\infty$ product
  `ℝ × ℝ` is not a $\mathrm{CAT}(0)$ space.

## Axioms

Standard Lean axioms only.
-/

public section

open Filter Set
open scoped Topology

/-! ### Private distance and midpoint helpers -/

private lemma piLp_dist_two_eq_sqrt {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x y : PiLp 2 X) :
    dist x y = Real.sqrt (∑ i : ι, dist (x i) (y i) ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] using
    PiLp.dist_eq_sum (p := 2) (by norm_num) x y

private lemma piLp_dist_two_sq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x y : PiLp 2 X) :
    dist x y ^ 2 = ∑ i : ι, dist (x i) (y i) ^ 2 := by
  rw [piLp_dist_two_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma withLp_prod_dist_two_eq_sqrt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (x y : WithLp 2 (X × Y)) :
    dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] using
    WithLp.prod_dist_eq_add (p := 2) (by norm_num) x y

private lemma withLp_prod_dist_two_sq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [withLp_prod_dist_two_eq_sqrt, Real.sq_sqrt (by positivity)]

private lemma eq_half_of_two_mul_sq_add_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (htri : c ≤ a + b) (h : 2 * a ^ 2 + 2 * b ^ 2 - c ^ 2 ≤ 0) :
    a = c / 2 ∧ b = c / 2 := by
  have hsq : (a - b) ^ 2 ≤ 0 := by nlinarith
  have hab : a = b := by nlinarith [sq_nonneg (a - b)]
  have hsum : a + b = c := by nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma coord_midpoint_of_piLp_two {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {x y m : PiLp 2 X}
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) (i : ι) :
    dist (x i) (m i) = dist (x i) (y i) / 2 ∧ dist (m i) (y i) = dist (x i) (y i) / 2 := by
  have hxm_sq : ∑ j : ι, dist (x j) (m j) ^ 2 = (∑ j : ι, dist (x j) (y j) ^ 2) / 4 := by
    have h := congr_arg (fun r : ℝ ↦ r ^ 2) hx
    rw [piLp_dist_two_sq, div_pow, piLp_dist_two_sq] at h
    linarith
  have hmy_sq : ∑ j : ι, dist (m j) (y j) ^ 2 = (∑ j : ι, dist (x j) (y j) ^ 2) / 4 := by
    have h := congr_arg (fun r : ℝ ↦ r ^ 2) hy
    rw [piLp_dist_two_sq, div_pow, piLp_dist_two_sq] at h
    linarith
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ 2 * dist (x j) (m j) ^ 2 + 2 * dist (m j) (y j) ^ 2 - dist (x j) (y j) ^ 2 := by
    intro j _
    have htri := dist_triangle (x j) (m j) (y j)
    nlinarith [sq_nonneg (dist (x j) (m j) - dist (m j) (y j)),
      dist_nonneg (x := x j) (y := y j),
      dist_nonneg (x := x j) (y := m j), dist_nonneg (x := m j) (y := y j)]
  have hsum : ∑ j : ι, (2 * dist (x j) (m j) ^ 2 + 2 * dist (m j) (y j) ^ 2 -
      dist (x j) (y j) ^ 2) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  exact eq_half_of_two_mul_sq_add_le dist_nonneg dist_nonneg dist_nonneg
    (dist_triangle (x i) (m i) (y i)) hzero.le

/-! ### Finite $\ell^2$ products (`PiLp 2`) -/

namespace PiLp

/-- A finite $\ell^2$ product of geodesic pseudometric spaces is a geodesic space. -/
theorem isGeodesicSpace_two {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ i, PseudoMetricSpace (X i)] [∀ i, TauCeti.IsGeodesicSpace (X i)] :
    TauCeti.IsGeodesicSpace (PiLp 2 X) where
  exists_isGeodesicSegment x y := by
    choose γ hγ using fun i : ι ↦
      TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (x i) (y i)
    refine ⟨fun t ↦ WithLp.toLp 2 (fun i ↦ γ i t), ?_, ?_, ?_⟩
    · ext i
      exact (hγ i).source
    · ext i
      exact (hγ i).target
    · intro s hs t ht
      rw [piLp_dist_two_eq_sqrt, piLp_dist_two_eq_sqrt]
      have hterm : ∀ i : ι, dist ((WithLp.toLp 2 fun j ↦ γ j s) i)
          ((WithLp.toLp 2 fun j ↦ γ j t) i) ^ 2 = |s - t| ^ 2 * dist (x i) (y i) ^ 2 := by
        intro i
        rw [PiLp.toLp_apply, PiLp.toLp_apply, (hγ i).dist_eq s hs t ht, mul_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- A finite $\ell^2$ product of $\mathrm{CAT}(0)$ pseudometric spaces is a $\mathrm{CAT}(0)$
space. -/
theorem isCATZeroSpace_two {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ i, PseudoMetricSpace (X i)] [∀ i, TauCeti.IsCATZeroSpace (X i)] :
    TauCeti.IsCATZeroSpace (PiLp 2 X) where
  toIsGeodesicSpace := PiLp.isGeodesicSpace_two X
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    have hcoord : ∀ i : ι, dist (z i) (m i) ^ 2 ≤
        (dist (z i) (x i) ^ 2 + dist (z i) (y i) ^ 2) / 2 - dist (x i) (y i) ^ 2 / 4 := by
      intro i
      obtain ⟨hxi, hyi⟩ := coord_midpoint_of_piLp_two hx hy i
      exact TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hxi hyi (z i)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hcoord i
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib] at hsum
    simpa only [piLp_dist_two_sq] using hsum

/-- A finite $\ell^2$ product of metric trees ($\mathbb{R}$-trees) is a $\mathrm{CAT}(0)$
space. -/
theorem isCATZeroSpace_two_of_isRealTree {ι : Type*} [Fintype ι] (T : ι → Type*)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)] :
    TauCeti.IsCATZeroSpace (PiLp 2 T) := by
  let _ : ∀ i, TauCeti.IsCATZeroSpace (T i) := fun _ ↦ Metric.IsRealTree.toIsCATZeroSpace
  exact PiLp.isCATZeroSpace_two T

end PiLp

/-! ### Binary $\ell^2$ products (`WithLp 2 (X × Y)`) -/

namespace WithLp

/-- The binary $\ell^2$ product of two geodesic pseudometric spaces is a geodesic space. -/
theorem isGeodesicSpace_two (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y] :
    TauCeti.IsGeodesicSpace (WithLp 2 (X × Y)) where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.fst y.fst
    obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.snd y.snd
    refine ⟨fun t ↦ WithLp.toLp 2 (γ₁ t, γ₂ t),
      (WithLp.equiv 2 (X × Y)).injective (Prod.ext hγ₁.source hγ₂.source),
      (WithLp.equiv 2 (X × Y)).injective (Prod.ext hγ₁.target hγ₂.target), fun s hs t ht ↦ ?_⟩
    rw [withLp_prod_dist_two_eq_sqrt, withLp_prod_dist_two_eq_sqrt, WithLp.toLp_fst,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd, hγ₁.dist_eq s hs t ht,
      hγ₂.dist_eq s hs t ht,
      show (|s - t| * dist x.fst y.fst) ^ 2 + (|s - t| * dist x.snd y.snd) ^ 2 =
        |s - t| ^ 2 * (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- The binary $\ell^2$ product of two $\mathrm{CAT}(0)$ pseudometric spaces is a $\mathrm{CAT}(0)$
space. -/
theorem isCATZeroSpace_two (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [TauCeti.IsCATZeroSpace X] [TauCeti.IsCATZeroSpace Y] :
    TauCeti.IsCATZeroSpace (WithLp 2 (X × Y)) where
  toIsGeodesicSpace := WithLp.isGeodesicSpace_two X Y
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    have hxm_sq : dist x.fst m.fst ^ 2 + dist x.snd m.snd ^ 2 =
        (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) / 4 := by
      have h := congr_arg (fun r : ℝ ↦ r ^ 2) hx
      rw [withLp_prod_dist_two_sq, div_pow, withLp_prod_dist_two_sq] at h
      linarith
    have hmy_sq : dist m.fst y.fst ^ 2 + dist m.snd y.snd ^ 2 =
        (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) / 4 := by
      have h := congr_arg (fun r : ℝ ↦ r ^ 2) hy
      rw [withLp_prod_dist_two_sq, div_pow, withLp_prod_dist_two_sq] at h
      linarith
    have h1_nn : 0 ≤ 2 * dist x.fst m.fst ^ 2 + 2 * dist m.fst y.fst ^ 2 -
        dist x.fst y.fst ^ 2 := by
      have htri := dist_triangle x.fst m.fst y.fst
      nlinarith [sq_nonneg (dist x.fst m.fst - dist m.fst y.fst),
        dist_nonneg (x := x.fst) (y := y.fst),
        dist_nonneg (x := x.fst) (y := m.fst), dist_nonneg (x := m.fst) (y := y.fst)]
    have h2_nn : 0 ≤ 2 * dist x.snd m.snd ^ 2 + 2 * dist m.snd y.snd ^ 2 -
        dist x.snd y.snd ^ 2 := by
      have htri := dist_triangle x.snd m.snd y.snd
      nlinarith [sq_nonneg (dist x.snd m.snd - dist m.snd y.snd),
        dist_nonneg (x := x.snd) (y := y.snd),
        dist_nonneg (x := x.snd) (y := m.snd), dist_nonneg (x := m.snd) (y := y.snd)]
    obtain ⟨hx1, hy1⟩ := eq_half_of_two_mul_sq_add_le dist_nonneg dist_nonneg dist_nonneg
      (dist_triangle x.fst m.fst y.fst) (by linarith)
    obtain ⟨hx2, hy2⟩ := eq_half_of_two_mul_sq_add_le dist_nonneg dist_nonneg dist_nonneg
      (dist_triangle x.snd m.snd y.snd) (by linarith)
    have hcn1 := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx1 hy1 z.fst
    have hcn2 := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx2 hy2 z.snd
    rw [withLp_prod_dist_two_sq, withLp_prod_dist_two_sq, withLp_prod_dist_two_sq,
      withLp_prod_dist_two_sq]
    linarith

/-- The binary $\ell^2$ product of two metric trees ($\mathbb{R}$-trees) is a $\mathrm{CAT}(0)$
space. -/
theorem isCATZeroSpace_two_of_isRealTree (T₁ T₂ : Type*) [MetricSpace T₁] [Metric.IsRealTree T₁]
    [MetricSpace T₂] [Metric.IsRealTree T₂] :
    TauCeti.IsCATZeroSpace (WithLp 2 (T₁ × T₂)) := by
  let _ : TauCeti.IsCATZeroSpace T₁ := Metric.IsRealTree.toIsCATZeroSpace
  let _ : TauCeti.IsCATZeroSpace T₂ := Metric.IsRealTree.toIsCATZeroSpace
  exact WithLp.isCATZeroSpace_two T₁ T₂

end WithLp

/-! ### Completeness of star trees and positive/negative witnesses -/

namespace Metric

/-- Every star tree `Metric.StarTree ι` is a complete metric space. -/
theorem StarTree.completeSpace (ι : Type*) : CompleteSpace (StarTree ι) :=
  inferInstance

/-- Positive witness: the $\ell^2$ product of two $3$-spoke star trees is a $\mathrm{CAT}(0)$
metric space. -/
theorem isCATZeroSpace_withLp_two_starTree :
    TauCeti.IsCATZeroSpace (WithLp 2 (StarTree (Fin 3) × StarTree (Fin 3))) :=
  WithLp.isCATZeroSpace_two_of_isRealTree (StarTree (Fin 3)) (StarTree (Fin 3))

/-- Completeness witness: the $\ell^2$ product of two $3$-spoke star trees is complete (hence a
Hadamard space together with `Metric.isCATZeroSpace_withLp_two_starTree`). -/
theorem completeSpace_withLp_two_starTree :
    CompleteSpace (WithLp 2 (StarTree (Fin 3) × StarTree (Fin 3))) := by
  let _ : CompleteSpace (StarTree (Fin 3)) := StarTree.completeSpace (Fin 3)
  infer_instance

/-- Positive witness: the $3$-fold $\ell^2$ product of $3$-spoke star trees is a $\mathrm{CAT}(0)$
metric space. -/
theorem isCATZeroSpace_piLp_fin_two_starTree :
    TauCeti.IsCATZeroSpace (PiLp 2 (fun _ : Fin 3 ↦ StarTree (Fin 3))) :=
  PiLp.isCATZeroSpace_two_of_isRealTree (fun _ : Fin 3 ↦ StarTree (Fin 3))

/-- Completeness witness: the $3$-fold $\ell^2$ product of $3$-spoke star trees is complete (hence
a Hadamard space together with `Metric.isCATZeroSpace_piLp_fin_two_starTree`). -/
theorem completeSpace_piLp_fin_two_starTree :
    CompleteSpace (PiLp 2 (fun _ : Fin 3 ↦ StarTree (Fin 3))) := by
  let _ : CompleteSpace (StarTree (Fin 3)) := StarTree.completeSpace (Fin 3)
  infer_instance

/-- Sharpness witness: the $\ell^\infty$ product `ℝ × ℝ` is not a $\mathrm{CAT}(0)$ space,
demonstrating that the $\ell^2$ metric in `PiLp.isCATZeroSpace_two` and
`WithLp.isCATZeroSpace_two` is essential. -/
theorem not_isCATZeroSpace_real_prod : ¬ TauCeti.IsCATZeroSpace (ℝ × ℝ) := by
  intro h
  have hcn := h.dist_sq_le_of_dist_eq_half
    (x := ((1 : ℝ), (0 : ℝ))) (y := ((-1 : ℝ), (0 : ℝ))) (m := ((0 : ℝ), (0 : ℝ)))
    (by norm_num [Prod.dist_eq, Real.dist_eq])
    (by norm_num [Prod.dist_eq, Real.dist_eq])
    ((0 : ℝ), (1 : ℝ))
  norm_num [Prod.dist_eq, Real.dist_eq] at hcn

end Metric
