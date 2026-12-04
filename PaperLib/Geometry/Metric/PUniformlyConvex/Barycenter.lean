module

public import PaperLib.Geometry.Metric.PUniformlyConvex.Basic

import PaperLib.Geometry.Metric.ComparisonAngle.CATZero
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# $p$-Uniformly Convex Functions, $p$-Barycenters, and Metric Projections

This module develops convex-geometric and variational infrastructure on $p$-uniformly convex metric
spaces over `PaperLib.Geometry.Metric.PUniformlyConvex.Basic`:

- Reverse bridge from $2$-uniform convexity with constant $2$ to $\mathrm{CAT}(0)$
  (`Metric.IsPUniformlyConvexSpace.toIsCATZeroSpace`), distance-characterization uniqueness along
  `Metric.pUniformGeodesic` (`Metric.eq_pUniformGeodesic_of_dist_eq`), geodesic convexity
  membership (`Metric.IsGeodesicallyConvex.pUniformGeodesic_mem`), and compactness, closedness, and
  geodesic convexity of geodesic segment images (`Metric.isCompact_image_pUniformGeodesic`,
  `Metric.isClosed_image_pUniformGeodesic`, `Metric.isGeodesicallyConvex_range_pUniformGeodesic`).
- $p$-uniformly convex functions (`Metric.IsPUniformlyConvexFun`), algebraic closure under addition,
  nonnegative scalar multiplication, and nonnegative weighted finite sums, $p$-uniform convexity of
  $y \mapsto d(y, z)^p$ (`Metric.isPUniformlyConvexFun_dist_rpow`), and polynomial growth away from
  a global minimizer (`Metric.IsPUniformlyConvexFun.add_mul_dist_rpow_le`,
  `Metric.IsPUniformlyConvexFun.eq_of_isMinOn`).
- Existence, uniqueness, minimality, constant-family evaluation, and $2$-uniformly convex two-point
  geodesic recovery for $p$-barycenters (`Metric.existsUnique_pBarycenter`, `Metric.pBarycenter`,
  `Metric.pBarycenter_const`, `Metric.pBarycenter_finTwo`), together with a symmetric-weight
  midpoint theorem (`Metric.pBarycenter_finTwo_half`), a $4$-uniformly convex separation witness on
  $\mathbb{R}$ (`Metric.pBarycenter_real_four_finTwo_ne`), and a $3$-point evaluation on
  `EuclideanSpace ℝ (Fin 2)` (`Metric.pBarycenter_euclidean_fin2_three`).
- Perpendicularity of geodesic segments (`Metric.IsPerpAt`), symmetric perpendicularity
  (`Metric.IsSymmetricPerp`), the theorem that every $\mathrm{CAT}(0)$ metric space is symmetric
  perpendicular (`TauCeti.IsCATZeroSpace.instIsSymmetricPerp`), and concrete positive and negative
  witnesses (`Metric.isSymmetricPerp_innerProductSpace`, `Metric.isSymmetricPerp_real`,
  `Metric.isPerpAt_euclidean_fin2_axes`, `Metric.not_isPerpAt_real_unit_segments`).
- Chebyshev nearest-point metric projections onto nonempty closed geodesically convex subsets
  (`Metric.existsUnique_pUniformProj`, `Metric.pUniformProj`), the symmetric-perpendicular
  variational inequality (`Metric.dist_pUniformProj_rpow_add_le`), and convex-hull containment of
  $p$-barycenters (`Metric.pBarycenter_mem_of_isGeodesicallyConvex`).

## Main declarations

- `Metric.IsPUniformlyConvexSpace.toIsCATZeroSpace`, `Metric.eq_pUniformGeodesic_of_dist_eq`,
  `Metric.IsGeodesicallyConvex.pUniformGeodesic_mem`,
  `Metric.isGeodesicallyConvex_range_pUniformGeodesic`: $\mathrm{CAT}(0)$ bridge and geodesic image
  convexity.
- `Metric.IsPUniformlyConvexFun`, `Metric.isPUniformlyConvexFun_dist_rpow`,
  `Metric.IsPUniformlyConvexFun.add_mul_dist_rpow_le`, `Metric.IsPUniformlyConvexFun.eq_of_isMinOn`:
  $p$-uniformly convex functions and minimizer growth.
- `Metric.IsPerpAt`, `Metric.IsSymmetricPerp`,
  `TauCeti.IsCATZeroSpace.instIsSymmetricPerp`: geodesic perpendicularity and symmetry in
  $\mathrm{CAT}(0)$ metric spaces.
- `Metric.existsUnique_pBarycenter`, `Metric.pBarycenter`, `Metric.pBarycenter_finTwo`:
  $p$-barycenters in complete $p$-uniformly convex metric spaces.
- `Metric.existsUnique_pUniformProj`, `Metric.pUniformProj`, `Metric.dist_pUniformProj_rpow_add_le`,
  `Metric.pBarycenter_mem_of_isGeodesicallyConvex`: nearest-point metric projections and convex-set
  invariance of $p$-barycenters.
-/

open Filter Set
open scoped Topology

namespace Metric

@[expose] public section

/-! ### Private analytic helpers -/

private lemma lineMap_mem_Icc_zero_one {a b t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap a b t ∈ Icc (0 : ℝ) 1 := by
  rw [AffineMap.lineMap_apply_ring']
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h1a : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  have h1b : 0 ≤ 1 - b := sub_nonneg.2 hb.2
  constructor <;> nlinarith [ht.1, ha.1, hb.1]

private lemma add_le_of_forall_Ioo_add_mul_le {a b d : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, a + t * b ≤ d) : a + b ≤ d := by
  have htend : Tendsto (fun t : ℝ ↦ a + t * b) (𝓝[<] 1) (𝓝 (a + b)) := by
    simpa only [one_mul] using
      ((Continuous.tendsto (f := fun t : ℝ ↦ a + t * b) (by fun_prop) 1).mono_left
        nhdsWithin_le_nhds)
  have _ : Filter.NeBot (𝓝[<] (1 : ℝ)) := nhdsWithin_Iio_neBot le_rfl
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact h t ht

private lemma tendsto_of_le_of_lt_add_inv_succ {f : ℕ → ℝ} {L : ℝ}
    (hge : ∀ n, L ≤ f n) (hlt : ∀ n, f n < L + 1 / (n + 1 : ℝ)) :
    Tendsto f atTop (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hge
    fun n ↦ (hlt n).le
  simpa only [add_zero] using
    (tendsto_const_nhds (x := L)).add tendsto_one_div_add_atTop_nhds_zero_nat

private lemma eq_of_pos_mul_dist_rpow_le_zero {X : Type*} [MetricSpace X] {p a : ℝ}
    (hp : 0 < p) (ha : 0 < a) {x y : X} (hle : a * dist x y ^ p ≤ 0) : x = y := by
  have hnn : 0 ≤ a * dist x y ^ p := mul_nonneg ha.le (Real.rpow_nonneg dist_nonneg p)
  have hpow0 : dist x y ^ p = 0 := (mul_eq_zero.1 (le_antisymm hle hnn)).resolve_left ha.ne'
  exact dist_eq_zero.1 ((Real.rpow_eq_zero dist_nonneg hp.ne').1 hpow0)

/-! ### Uniqueness and Convexity Bridges -/

/-- Every $2$-uniformly convex pseudometric space with constant $c = 2$ is a $\mathrm{CAT}(0)$
pseudometric space. -/
theorem IsPUniformlyConvexSpace.toIsCATZeroSpace {X : Type*} [PseudoMetricSpace X]
    [IsPUniformlyConvexSpace 2 2 X] : TauCeti.IsCATZeroSpace X := by
  rw [TauCeti.isCATZeroSpace_iff_dist_sq_le]
  intro γ x y hγ z t ht
  have h := IsPUniformlyConvexSpace.dist_rpow_le (p := 2) (c := 2) (z := z) hγ t ht
  simpa only [Real.rpow_two, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using h

/-- In a $p$-uniformly convex metric space, any point $w$ satisfying $d(x, w) = t \, d(x, y)$ and
$d(w, y) = (1 - t) \, d(x, y)$ for $t \in [0, 1]$ coincides with `Metric.pUniformGeodesic x y t`. -/
theorem eq_pUniformGeodesic_of_dist_eq {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] {x w y : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hxw : dist x w = t * dist x y) (hwy : dist w y = (1 - t) * dist x y) :
    w = pUniformGeodesic x y t := by
  set u := pUniformGeodesic x y t
  set m := pUniformGeodesic u w (1 / 2)
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have hc0 : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxu : dist x u = t * dist x y := dist_pUniformGeodesic_source x y ht
  have huy : dist u y = (1 - t) * dist x y := dist_pUniformGeodesic_target x y ht
  have hc8 : (c / 2) * (1 / 2 : ℝ) * (1 - 1 / 2) = c / 8 := by ring
  have hx_m : dist x m ^ p ≤ (t * dist x y) ^ p - (c / 8) * dist u w ^ p := by
    have h := dist_pUniformGeodesic_rpow_le (p := p) (c := c) u w x hhalf
    rw [hxu, hxw, hc8] at h
    linarith
  have hy_m : dist y m ^ p ≤ ((1 - t) * dist x y) ^ p - (c / 8) * dist u w ^ p := by
    have h := dist_pUniformGeodesic_rpow_le (p := p) (c := c) u w y hhalf
    rw [dist_comm y u, huy, dist_comm y w, hwy, hc8] at h
    linarith
  by_contra hne
  have hd_pos : 0 < dist u w := dist_pos.2 (Ne.symm hne)
  have hpen : 0 < (c / 8) * dist u w ^ p :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hd_pos p)
  have hxm_lt : dist x m < t * dist x y :=
    (Real.rpow_lt_rpow_iff dist_nonneg (mul_nonneg ht.1 dist_nonneg) hp0).1 (by linarith)
  have hym_lt : dist y m < (1 - t) * dist x y :=
    (Real.rpow_lt_rpow_iff dist_nonneg (mul_nonneg (sub_nonneg.2 ht.2) dist_nonneg) hp0).1
      (by linarith)
  have htri : dist x y ≤ dist x m + dist y m := by
    simpa only [dist_comm y m] using dist_triangle x m y
  linarith

/-- If $C$ is geodesically convex in a geodesic pseudometric space and $x, y \in C$, then
`Metric.pUniformGeodesic x y t ∈ C` for all $t \in [0, 1]$. -/
theorem IsGeodesicallyConvex.pUniformGeodesic_mem {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {C : Set X} (hC : IsGeodesicallyConvex C)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pUniformGeodesic x y t ∈ C :=
  isGeodesicallyConvex_iff.1 hC (isGeodesicSegment_pUniformGeodesic x y) hx hy t ht

/-- The image `Metric.pUniformGeodesic x y '' Icc 0 1` is compact in any geodesic pseudometric
space. -/
theorem isCompact_image_pUniformGeodesic {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] (x y : X) :
    IsCompact (pUniformGeodesic x y '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image_of_continuousOn (isGeodesicSegment_pUniformGeodesic x y).continuousOn

/-- The image `Metric.pUniformGeodesic x y '' Icc 0 1` is closed in any geodesic metric space. -/
theorem isClosed_image_pUniformGeodesic {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] (x y : X) :
    IsClosed (pUniformGeodesic x y '' Icc (0 : ℝ) 1) :=
  (isCompact_image_pUniformGeodesic x y).isClosed

/-- In a $p$-uniformly convex metric space, the geodesic segment image
`Metric.pUniformGeodesic x y '' Icc 0 1` is geodesically convex. -/
theorem isGeodesicallyConvex_range_pUniformGeodesic {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] (x y : X) :
    IsGeodesicallyConvex (pUniformGeodesic x y '' Icc (0 : ℝ) 1) := by
  rw [isGeodesicallyConvex_iff]
  intro γ u v hγ ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩ t ht
  rw [← hau, ← hbv] at hγ
  have hseg := (isGeodesicSegment_pUniformGeodesic x y).comp_lineMap ha hb
  have heq : γ t = pUniformGeodesic x y (AffineMap.lineMap a b t) :=
    IsPUniformlyConvexSpace.eqOn_of_isGeodesicSegment (p := p) (c := c) hγ hseg ht
  rw [heq]
  exact ⟨AffineMap.lineMap a b t, lineMap_mem_Icc_zero_one ha hb ht, rfl⟩

/-! ### $p$-Uniformly Convex Functions and Symmetric Perpendicularity -/

section PUniformlyConvexFun

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]

/-- A real-valued function $f : X \to \mathbb{R}$ on a geodesic pseudometric space is
*$p$-uniformly convex with constant $m$* if for all $x, y \in X$ and $t \in [0, 1]$,
$f([y, x](t)) \le t \, f(x) + (1 - t) \, f(y) - \frac{m}{2} t (1 - t) \, d(x, y)^p$. -/
def IsPUniformlyConvexFun (p m : ℝ) (f : X → ℝ) : Prop :=
  ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1,
    f (pUniformGeodesic y x t) ≤
      t * f x + (1 - t) * f y - (m / 2) * t * (1 - t) * dist x y ^ p

/-- Definitional equality for `Metric.IsPUniformlyConvexFun`. -/
theorem isPUniformlyConvexFun_def (p m : ℝ) (f : X → ℝ) :
    IsPUniformlyConvexFun p m f =
      (∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1,
        f (pUniformGeodesic y x t) ≤
          t * f x + (1 - t) * f y - (m / 2) * t * (1 - t) * dist x y ^ p) :=
  rfl

/-- Logical characterization of `Metric.IsPUniformlyConvexFun`. -/
@[simp, grind =]
theorem isPUniformlyConvexFun_iff {p m : ℝ} {f : X → ℝ} :
    IsPUniformlyConvexFun p m f ↔
      ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1,
        f (pUniformGeodesic y x t) ≤
          t * f x + (1 - t) * f y - (m / 2) * t * (1 - t) * dist x y ^ p :=
  Iff.rfl

/-- Sum of two $p$-uniformly convex functions is $p$-uniformly convex with the sum of their
constants. -/
theorem IsPUniformlyConvexFun.add {p m₁ m₂ : ℝ} {f g : X → ℝ}
    (hf : IsPUniformlyConvexFun p m₁ f) (hg : IsPUniformlyConvexFun p m₂ g) :
    IsPUniformlyConvexFun p (m₁ + m₂) (f + g) := by
  intro x y t ht
  have h1 := hf x y t ht
  have h2 := hg x y t ht
  simp only [Pi.add_apply]
  linarith

/-- Nonnegative scalar multiple of a $p$-uniformly convex function is $p$-uniformly convex. -/
theorem IsPUniformlyConvexFun.smul {p m a : ℝ} {f : X → ℝ} (ha : 0 ≤ a)
    (hf : IsPUniformlyConvexFun p m f) :
    IsPUniformlyConvexFun p (a * m) (a • f) := by
  intro x y t ht
  have h := mul_le_mul_of_nonneg_left (hf x y t ht) ha
  have hrhs :
      a * (t * f x + (1 - t) * f y - m / 2 * t * (1 - t) * dist x y ^ p) =
        t * (a * f x) + (1 - t) * (a * f y) -
          (a * m) / 2 * t * (1 - t) * dist x y ^ p := by
    ring
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- Finite weighted sum of $p$-uniformly convex functions with nonnegative weights is
$p$-uniformly convex. -/
theorem IsPUniformlyConvexFun.sum {ι : Type*} {s : Finset ι} {p : ℝ} {w m : ι → ℝ}
    {f : ι → X → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, IsPUniformlyConvexFun p (m i) (f i)) :
    IsPUniformlyConvexFun p (∑ i ∈ s, w i * m i) (fun x ↦ ∑ i ∈ s, w i * f i x) := by
  intro x y t ht
  have hsum :
      ∑ i ∈ s, w i * f i (pUniformGeodesic y x t) ≤
        ∑ i ∈ s,
          (t * (w i * f i x) + (1 - t) * (w i * f i y) -
            (w i * m i / 2) * t * (1 - t) * dist x y ^ p) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hf i hi x y t ht) (hw i hi)
    have hrhs :
        w i * (t * f i x + (1 - t) * f i y - m i / 2 * t * (1 - t) * dist x y ^ p) =
          t * (w i * f i x) + (1 - t) * (w i * f i y) -
            (w i * m i / 2) * t * (1 - t) * dist x y ^ p := by
      ring
    linarith
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_div] using hsum

/-- Polynomial growth away from a global minimizer of a $p$-uniformly convex function: if
$f(x) \le f(z)$ for all $z \in X$, then $f(x) + \frac{m}{2} d(x, y)^p \le f(y)$ for every
$y \in X$. -/
theorem IsPUniformlyConvexFun.add_mul_dist_rpow_le {p m : ℝ} {f : X → ℝ}
    (hf : IsPUniformlyConvexFun p m f) {x : X} (hmin : ∀ z, f x ≤ f z) (y : X) :
    f x + (m / 2) * dist x y ^ p ≤ f y := by
  refine add_le_of_forall_Ioo_add_mul_le fun t ht ↦ ?_
  have h1 := hf x y t ⟨ht.1.le, ht.2.le⟩
  have h2 : f x ≤ f (pUniformGeodesic y x t) := hmin _
  have h1t : 0 < 1 - t := sub_pos.2 ht.2
  have hmul : (1 - t) * (f x + t * ((m / 2) * dist x y ^ p)) ≤ (1 - t) * f y := by
    have hid :
        (1 - t) * (f x + t * ((m / 2) * dist x y ^ p)) =
          (1 - t) * f x + (m / 2) * t * (1 - t) * dist x y ^ p := by
      ring
    linarith
  exact le_of_mul_le_mul_left hmul h1t

end PUniformlyConvexFun

/-- Any two global minimizers of a $p$-uniformly convex function with $p > 0$ and $m > 0$ on a
geodesic metric space coincide. -/
theorem IsPUniformlyConvexFun.eq_of_isMinOn {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {p m : ℝ} (hp : 0 < p) (hm : 0 < m) {f : X → ℝ}
    (hf : IsPUniformlyConvexFun p m f) {x y : X}
    (hx : IsMinOn f univ x) (hy : IsMinOn f univ y) : x = y := by
  have h1 := hf.add_mul_dist_rpow_le (isMinOn_univ_iff.1 hx) y
  have h2 : f y ≤ f x := hy (mem_univ x)
  exact eq_of_pos_mul_dist_rpow_le_zero hp (half_pos hm) (by linarith)

/-- In a $p$-uniformly convex pseudometric space with constant $c$, the $p$-th power distance
function $y \mapsto d(y, z)^p$ is $p$-uniformly convex with constant $c$. -/
theorem isPUniformlyConvexFun_dist_rpow {p c : ℝ} {X : Type*} [PseudoMetricSpace X]
    [IsPUniformlyConvexSpace p c X] (z : X) :
    IsPUniformlyConvexFun p c (fun y ↦ dist y z ^ p) := by
  intro x y t ht
  have h := IsPUniformlyConvexSpace.dist_rpow_le (p := p) (c := c) (z := z)
    (isGeodesicSegment_pUniformGeodesic y x) t ht
  rw [dist_comm z (pUniformGeodesic y x t), dist_comm z y, dist_comm z x, dist_comm y x] at h
  linarith

section Perpendicularity

variable {X : Type*} [PseudoMetricSpace X]

/-- Two curves $\gamma, \eta : \mathbb{R} \to X$ are *perpendicular at $q$* (`IsPerpAt γ η q`)
if $q \in \gamma([0, 1]) \cap \eta([0, 1])$ and $d(\gamma(s), q) \le d(\gamma(s), \eta(t))$ for
all $s, t \in [0, 1]$. -/
def IsPerpAt (γ η : ℝ → X) (q : X) : Prop :=
  q ∈ γ '' Icc 0 1 ∧ q ∈ η '' Icc 0 1 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) q ≤ dist (γ s) (η t)

/-- Definitional equality for `Metric.IsPerpAt`. -/
theorem isPerpAt_def (γ η : ℝ → X) (q : X) :
    IsPerpAt γ η q =
      (q ∈ γ '' Icc 0 1 ∧ q ∈ η '' Icc 0 1 ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) q ≤ dist (γ s) (η t)) :=
  rfl

/-- Logical characterization of `Metric.IsPerpAt`. -/
@[simp, grind =]
theorem isPerpAt_iff {γ η : ℝ → X} {q : X} :
    IsPerpAt γ η q ↔
      q ∈ γ '' Icc 0 1 ∧ q ∈ η '' Icc 0 1 ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) q ≤ dist (γ s) (η t) :=
  Iff.rfl

/-- When $\gamma(0) = q$ and $\eta(0) = q$, `Metric.IsPerpAt γ η q` simplifies to the pointwise
distance inequality $d(\gamma(s), q) \le d(\gamma(s), \eta(t))$ for $s, t \in [0, 1]$. -/
theorem isPerpAt_zero {γ η : ℝ → X} {q : X} (hγ0 : γ 0 = q) (hη0 : η 0 = q) :
    IsPerpAt γ η q ↔
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) q ≤ dist (γ s) (η t) := by
  simp only [isPerpAt_iff, mem_image]
  refine ⟨fun h ↦ h.2.2, fun h ↦
    ⟨⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩, ⟨0, left_mem_Icc.2 zero_le_one, hη0⟩, h⟩⟩

end Perpendicularity

/-- A pseudometric space $(X, d)$ is *symmetric perpendicular* if $\gamma \perp_q \eta$ implies
$\eta \perp_q \gamma$ for all constant-speed minimizing geodesic segments $\gamma, \eta$ with
common point $q$. -/
class IsSymmetricPerp (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Symmetry of perpendicularity for constant-speed minimizing geodesic segments. -/
  symm_perp : ∀ {γ η : ℝ → X} {x₁ y₁ x₂ y₂ q : X},
    TauCeti.IsGeodesicSegment γ x₁ y₁ → TauCeti.IsGeodesicSegment η x₂ y₂ →
      IsPerpAt γ η q → IsPerpAt η γ q

/-- Definitional equality for `Metric.IsSymmetricPerp`. -/
theorem isSymmetricPerp_def (X : Type*) [PseudoMetricSpace X] :
    IsSymmetricPerp X =
      (∀ {γ η : ℝ → X} {x₁ y₁ x₂ y₂ q : X},
        TauCeti.IsGeodesicSegment γ x₁ y₁ → TauCeti.IsGeodesicSegment η x₂ y₂ →
          IsPerpAt γ η q → IsPerpAt η γ q) :=
  propext ⟨fun h ↦ h.symm_perp, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Metric.IsSymmetricPerp`. -/
@[simp, grind =]
theorem isSymmetricPerp_iff {X : Type*} [PseudoMetricSpace X] :
    IsSymmetricPerp X ↔
      ∀ {γ η : ℝ → X} {x₁ y₁ x₂ y₂ q : X},
        TauCeti.IsGeodesicSegment γ x₁ y₁ → TauCeti.IsGeodesicSegment η x₂ y₂ →
          IsPerpAt γ η q → IsPerpAt η γ q :=
  ⟨fun h ↦ h.symm_perp, fun h ↦ ⟨h⟩⟩

/-- Symmetry of `Metric.IsPerpAt` along geodesic segments in a symmetric perpendicular space. -/
theorem IsPerpAt.symm {X : Type*} [PseudoMetricSpace X] [IsSymmetricPerp X]
    {γ η : ℝ → X} {x₁ y₁ x₂ y₂ q : X}
    (hγ : TauCeti.IsGeodesicSegment γ x₁ y₁) (hη : TauCeti.IsGeodesicSegment η x₂ y₂)
    (hperp : IsPerpAt γ η q) : IsPerpAt η γ q :=
  IsSymmetricPerp.symm_perp hγ hη hperp

/-! ### Existence and Uniqueness of $p$-Barycenters -/

section PBarycenter

/-- Any nonnegative weighted finite sum (with weights summing to $1$) of $p$-th power distance
functions $y \mapsto d(y, x_i)^p$ in a $p$-uniformly convex pseudometric space is $p$-uniformly
convex with constant $c$. -/
theorem isPUniformlyConvexFun_weightedSum_dist_rpow {p c : ℝ} {X : Type*} [PseudoMetricSpace X]
    [IsPUniformlyConvexSpace p c X] {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → X) :
    IsPUniformlyConvexFun p c (fun y ↦ ∑ i ∈ s, w i * dist y (x i) ^ p) := by
  have h := IsPUniformlyConvexFun.sum hw
    (fun i _ ↦ isPUniformlyConvexFun_dist_rpow (p := p) (c := c) (x i))
  have hc_eq : ∑ i ∈ s, w i * c = c := by
    rw [← Finset.sum_mul, hsum, one_mul]
  rwa [hc_eq] at h

/-- In a complete $p$-uniformly convex metric space, every nonempty finite weighted family of
points (with nonnegative weights summing to $1$) admits a unique global minimizer of
$y \mapsto \sum_{i \in s} w_i \, d(y, x_i)^p$. -/
theorem existsUnique_pBarycenter {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → X) :
    ∃! y : X, IsMinOn (fun z ↦ ∑ i ∈ s, w i * dist z (x i) ^ p) univ y := by
  let F : X → ℝ := fun z ↦ ∑ i ∈ s, w i * dist z (x i) ^ p
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hc : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hF_puc : IsPUniformlyConvexFun p c F :=
    isPUniformlyConvexFun_weightedSum_dist_rpow hw hsum x
  have hF_nonneg (z : X) : 0 ≤ F z :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg dist_nonneg p)
  obtain ⟨i₀, _⟩ := hs
  have hrange_ne : (range F).Nonempty := ⟨F (x i₀), x i₀, rfl⟩
  have hrange_bdd : BddBelow (range F) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hF_nonneg z⟩
  set I := sInf (range F)
  have hchoose (n : ℕ) : ∃ z : X, F z < I + 1 / (n + 1 : ℝ) := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (csInf_lt_iff hrange_bdd hrange_ne).1
      (lt_add_of_pos_right I (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    exact ⟨z, hz⟩
  choose u hu_lt using hchoose
  have hu_ge (n : ℕ) : I ≤ F (u n) := csInf_le hrange_bdd ⟨u n, rfl⟩
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc8 : 0 < c / 8 := by positivity
    have htarget : 0 < (c / 8) * ε ^ p := mul_pos hc8 (Real.rpow_pos_of_pos hε p)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt htarget
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmid := hF_puc (u j) (u k) (1 / 2) hhalf
    have hc8_eq : (c / 2) * (1 / 2 : ℝ) * (1 - 1 / 2) = c / 8 := by ring
    rw [hc8_eq] at hmid
    have hIm : I ≤ F (pUniformGeodesic (u k) (u j) (1 / 2)) :=
      csInf_le hrange_bdd ⟨_, rfl⟩
    have hinv_j : (1 / (j + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
    have hinv_k : (1 / (k + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hFj : F (u j) < I + 1 / (N + 1 : ℝ) := (hu_lt j).trans_le (by linarith)
    have hFk : F (u k) < I + 1 / (N + 1 : ℝ) := (hu_lt k).trans_le (by linarith)
    have hpow_lt : (c / 8) * dist (u j) (u k) ^ p < (c / 8) * ε ^ p := by linarith
    have hdist_pow : dist (u j) (u k) ^ p < ε ^ p :=
      (mul_lt_mul_iff_right₀ hc8).1 hpow_lt
    exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le hp0).1 hdist_pow
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hF_cont : Continuous F := by
    have hterm (i : ι) : Continuous (fun z : X ↦ w i * dist z (x i) ^ p) :=
      continuous_const.mul ((Real.continuous_rpow_const hp0.le).comp
        (continuous_id.dist continuous_const))
    fun_prop
  have hFy_lim : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F y)) :=
    (hF_cont.continuousAt.tendsto).comp hy
  have hI_lim : Tendsto (fun n ↦ F (u n)) atTop (𝓝 I) :=
    tendsto_of_le_of_lt_add_inv_succ hu_ge hu_lt
  have hFy_eq : F y = I := tendsto_nhds_unique hFy_lim hI_lim
  have hy_min : IsMinOn F univ y := fun z _ ↦ hFy_eq ▸ csInf_le hrange_bdd ⟨z, rfl⟩
  exact ⟨y, hy_min, fun z hz ↦ hF_puc.eq_of_isMinOn hp0 hc hz hy_min⟩

/-- The unique $p$-barycenter ${}_p\!\oplus_{i \in s} w_i x_i$ of a finite nonempty weighted family
of points in a complete $p$-uniformly convex metric space. -/
noncomputable def pBarycenter {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → X) : X :=
  (existsUnique_pBarycenter (p := p) (c := c) hs hw hsum x).choose

/-- Definitional equality for `Metric.pBarycenter`. -/
theorem pBarycenter_def {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → X) :
    pBarycenter (p := p) (c := c) hs hw hsum x =
      (existsUnique_pBarycenter (p := p) (c := c) hs hw hsum x).choose :=
  rfl

/-- The $p$-barycenter minimizes $z \mapsto \sum_{i \in s} w_i \, d(z, x_i)^p$ globally on $X$. -/
theorem pBarycenter_isMinOn {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → X) :
    IsMinOn (fun z ↦ ∑ i ∈ s, w i * dist z (x i) ^ p) univ
      (pBarycenter (p := p) (c := c) hs hw hsum x) :=
  (existsUnique_pBarycenter (p := p) (c := c) hs hw hsum x).choose_spec.1

/-- Any global minimizer of $z \mapsto \sum_{i \in s} w_i \, d(z, x_i)^p$ equals
`Metric.pBarycenter`. -/
theorem eq_pBarycenter_of_isMinOn {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → X) {y : X}
    (hy : IsMinOn (fun z ↦ ∑ i ∈ s, w i * dist z (x i) ^ p) univ y) :
    y = pBarycenter (p := p) (c := c) hs hw hsum x :=
  (existsUnique_pBarycenter (p := p) (c := c) hs hw hsum x).choose_spec.2 y hy

/-- The $p$-barycenter of a family taking a constant value $a$ on $s$ equals $a$. -/
theorem pBarycenter_eq_of_const {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → X) {a : X}
    (hx : ∀ i ∈ s, x i = a) :
    pBarycenter (p := p) (c := c) hs hw hsum x = a := by
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have ha_min : IsMinOn (fun z ↦ ∑ i ∈ s, w i * dist z (x i) ^ p) univ a := by
    intro z _
    have h0 : ∑ i ∈ s, w i * dist a (x i) ^ p = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hx i hi, dist_self, Real.zero_rpow hp0.ne', mul_zero]
    change ∑ i ∈ s, w i * dist a (x i) ^ p ≤ ∑ i ∈ s, w i * dist z (x i) ^ p
    rw [h0]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg dist_nonneg p)
  exact (eq_pBarycenter_of_isMinOn (p := p) (c := c) hs hw hsum x ha_min).symm

/-- The $p$-barycenter of the constant family `fun _ ↦ a` equals $a$. -/
@[simp]
theorem pBarycenter_const {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (a : X) :
    pBarycenter (p := p) (c := c) hs hw hsum (fun _ ↦ a) = a :=
  pBarycenter_eq_of_const hs hw hsum (fun _ ↦ a) fun _ _ ↦ rfl

/-- For $p = 2$, the $2$-barycenter of two points $x_0, x_1$ with weights $w_0 = 1 - t$ and
$w_1 = t$ ($t \in [0, 1]$) equals `Metric.pUniformGeodesic (x 0) (x 1) t`. -/
theorem pBarycenter_finTwo {c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace 2 c X] {w : Fin 2 → ℝ}
    (hs : (Finset.univ : Finset (Fin 2)).Nonempty)
    (hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i)
    (hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1) (x : Fin 2 → X)
    {t : ℝ} (hw0 : w 0 = 1 - t) (hw1 : w 1 = t) :
    pBarycenter (p := 2) (c := c) hs hw hsum x = pUniformGeodesic (x 0) (x 1) t := by
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ w 0 := hw 0 (Finset.mem_univ 0)
    have h1 : 0 ≤ w 1 := hw 1 (Finset.mem_univ 1)
    rw [hw0] at h0
    rw [hw1] at h1
    exact ⟨h1, by linarith⟩
  set u := pUniformGeodesic (x 0) (x 1) t
  have hu_min : IsMinOn (fun z ↦ ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      w i * dist z (x i) ^ (2 : ℝ)) univ u := by
    intro z _
    simp only [Fin.sum_univ_two, hw0, hw1, Real.rpow_two]
    have hux0 : dist u (x 0) = t * dist (x 0) (x 1) := by
      rw [dist_comm, dist_pUniformGeodesic_source (x 0) (x 1) ht]
    have hux1 : dist u (x 1) = (1 - t) * dist (x 0) (x 1) :=
      dist_pUniformGeodesic_target (x 0) (x 1) ht
    have htri : dist (x 0) (x 1) ≤ dist z (x 0) + dist z (x 1) := by
      simpa only [dist_comm (x 0) z] using dist_triangle (x 0) z (x 1)
    have htri_sq : dist (x 0) (x 1) ^ 2 ≤ (dist z (x 0) + dist z (x 1)) ^ 2 := by
      nlinarith [dist_nonneg (x := x 0) (y := x 1)]
    have ht1t : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    calc (1 - t) * dist u (x 0) ^ 2 + t * dist u (x 1) ^ 2
        = t * (1 - t) * dist (x 0) (x 1) ^ 2 := by rw [hux0, hux1]; ring
      _ ≤ t * (1 - t) * (dist z (x 0) + dist z (x 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left htri_sq ht1t
      _ ≤ (1 - t) * dist z (x 0) ^ 2 + t * dist z (x 1) ^ 2 := by
          have hsq : 0 ≤ ((1 - t) * dist z (x 0) - t * dist z (x 1)) ^ 2 := sq_nonneg _
          have hid :
              (1 - t) * dist z (x 0) ^ 2 + t * dist z (x 1) ^ 2 -
                t * (1 - t) * (dist z (x 0) + dist z (x 1)) ^ 2 =
                ((1 - t) * dist z (x 0) - t * dist z (x 1)) ^ 2 := by
            ring
          linarith
  exact (eq_pBarycenter_of_isMinOn (p := 2) (c := c) hs hw hsum x hu_min).symm

/-- For every $p \in (1, \infty)$, the symmetric two-point $p$-barycenter ($w_0 = w_1 = 1 / 2$)
recovers the geodesic midpoint `Metric.pUniformGeodesic (x 0) (x 1) (1 / 2)`. -/
theorem pBarycenter_finTwo_half {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {w : Fin 2 → ℝ}
    (hs : (Finset.univ : Finset (Fin 2)).Nonempty)
    (hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i)
    (hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1) (x : Fin 2 → X)
    (hw0 : w 0 = 1 / 2) (hw1 : w 1 = 1 / 2) :
    pBarycenter (p := p) (c := c) hs hw hsum x = pUniformGeodesic (x 0) (x 1) (1 / 2) := by
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set u := pUniformGeodesic (x 0) (x 1) (1 / 2)
  have hu_min : IsMinOn (fun z ↦ ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      w i * dist z (x i) ^ p) univ u := by
    intro z _
    simp only [Fin.sum_univ_two, hw0, hw1]
    have hux0 : dist u (x 0) = (1 / 2 : ℝ) * dist (x 0) (x 1) := by
      rw [dist_comm, dist_pUniformGeodesic_source (x 0) (x 1) hhalf]
    have hux1 : dist u (x 1) = (1 / 2 : ℝ) * dist (x 0) (x 1) := by
      have h := dist_pUniformGeodesic_target (x 0) (x 1) hhalf
      norm_num at h
      exact h
    have htri : (1 / 2 : ℝ) * dist (x 0) (x 1) ≤
        (1 / 2 : ℝ) * dist z (x 0) + (1 / 2 : ℝ) * dist z (x 1) := by
      have ht := dist_triangle (x 0) z (x 1)
      rw [dist_comm (x 0) z] at ht
      linarith
    have hpow_le :
        ((1 / 2 : ℝ) * dist (x 0) (x 1)) ^ p ≤
          ((1 / 2 : ℝ) * dist z (x 0) + (1 / 2 : ℝ) * dist z (x 1)) ^ p :=
      Real.rpow_le_rpow (by positivity) htri hp0.le
    have hconv := (convexOn_rpow hp.le).2 (mem_Ici.2 (dist_nonneg (x := z) (y := x 0)))
      (mem_Ici.2 (dist_nonneg (x := z) (y := x 1))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    calc (1 / 2 : ℝ) * dist u (x 0) ^ p + (1 / 2 : ℝ) * dist u (x 1) ^ p
        = ((1 / 2 : ℝ) * dist (x 0) (x 1)) ^ p := by rw [hux0, hux1]; ring
      _ ≤ ((1 / 2 : ℝ) * dist z (x 0) + (1 / 2 : ℝ) * dist z (x 1)) ^ p := hpow_le
      _ ≤ (1 / 2 : ℝ) * dist z (x 0) ^ p + (1 / 2 : ℝ) * dist z (x 1) ^ p := hconv
  exact (eq_pBarycenter_of_isMinOn (p := p) (c := c) hs hw hsum x hu_min).symm

/-- Separation witness showing that for $p = 4$ on $\mathbb{R}$, an asymmetric two-point
$4$-barycenter with weights $(2 / 3, 1 / 3)$ differs from
`Metric.pUniformGeodesic (x 0) (x 1) (1 / 3)`. -/
theorem pBarycenter_real_four_finTwo_ne :
    let _ : IsPUniformlyConvexSpace 4 (1 / 2) ℝ := isPUniformlyConvexSpace_real_four
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let hs : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    let hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
      intro i _; fin_cases i <;> norm_num [w]
    let hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by
      simp [w]; norm_num
    pBarycenter (p := 4) (c := 1 / 2) hs hw hsum x ≠ pUniformGeodesic (x 0) (x 1) (1 / 3) := by
  have _ : IsPUniformlyConvexSpace 4 (1 / 2) ℝ := isPUniformlyConvexSpace_real_four
  intro _ w x hs hw hsum heq
  have hmin := pBarycenter_isMinOn (p := 4) (c := 1 / 2) hs hw hsum x (mem_univ (1 / 2 : ℝ))
  have hgeo : pUniformGeodesic (x 0) (x 1) (1 / 3) = (1 / 3 : ℝ) := by
    rw [← (TauCeti.isGeodesicSegment_lineMap (x 0) (x 1)).eq_pUniformGeodesic (p := 4)
      (c := 1 / 2) ⟨by norm_num, by norm_num⟩, AffineMap.lineMap_apply_ring']
    simp [x]
  rw [heq, hgeo] at hmin
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, Fin.reduceEq, ite_false, w, x,
    Real.dist_eq, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hmin
  norm_num at hmin

end PBarycenter

/-! ### Symmetric Perpendicularity of $\mathrm{CAT}(0)$ Spaces -/

section CATZeroPerp

private lemma isPerpAt_zero_symm_of_isCATZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {q a b : X} {γ η : ℝ → X}
    (hγ : TauCeti.IsGeodesicSegment γ q a) (hη : TauCeti.IsGeodesicSegment η q b)
    (hperp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) q ≤ dist (γ s) (η t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, dist (η t) q ≤ dist (η t) (γ s) := by
  intro t ht s hs
  rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
  · rw [← ht0, hη.source, dist_self]
    exact dist_nonneg
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
  · rw [← hs0, hγ.source]
  by_cases ha : a = q
  · have hds : dist (γ s) q = 0 := by
      rw [dist_comm, hγ.dist_source_apply hs, ha, dist_self, mul_zero]
    rw [dist_eq_zero.1 hds]
  by_cases hb : b = q
  · have hdt : dist (η t) q = 0 := by
      rw [dist_comm, hη.dist_source_apply ht, hb, dist_self, mul_zero]
    rw [hdt]
    exact dist_nonneg
  have ha_pos : 0 < dist q a := dist_pos.2 (Ne.symm ha)
  have hb_pos : 0 < dist q b := dist_pos.2 (Ne.symm hb)
  have hsIoc : s ∈ Ioc (0 : ℝ) 1 := ⟨hs_pos, hs.2⟩
  have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨ht_pos, ht.2⟩
  have hcos_le : comparisonCos q (γ s) (η t) ≤ 0 := by
    have hv_bound : ∀ v ∈ Ioo (0 : ℝ) t,
        comparisonCos q (γ s) (η t) ≤ v * (dist q b / (2 * s * dist q a)) := by
      intro v hv
      have hvIoc : v ∈ Ioc (0 : ℝ) 1 := ⟨hv.1, hv.2.le.trans ht.2⟩
      have hvIcc : v ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hvIoc
      have hanti := comparisonCos_anti_of_isCATZeroSpace ha hb hγ hη hsIoc hsIoc hvIoc htIoc
        le_rfl hv.2.le
      have hdist_le := hperp s hs v hvIcc
      have hsq : dist q (γ s) ^ 2 ≤ dist (γ s) (η v) ^ 2 := by
        rw [dist_comm q (γ s)]
        nlinarith [dist_nonneg (x := γ s) (y := q)]
      have hqs : dist q (γ s) = s * dist q a := hγ.dist_source_apply hs
      have hqv : dist q (η v) = v * dist q b := hη.dist_source_apply hvIcc
      have hden : 0 < 2 * dist q (γ s) * dist q (η v) := by
        rw [hqs, hqv]
        exact mul_pos (mul_pos two_pos (mul_pos hs_pos ha_pos)) (mul_pos hv.1 hb_pos)
      have hnum :
          dist q (γ s) ^ 2 + dist q (η v) ^ 2 - dist (γ s) (η v) ^ 2 ≤ dist q (η v) ^ 2 := by
        linarith
      have hcmp :
          comparisonCos q (γ s) (η v) ≤ dist q (η v) ^ 2 / (2 * dist q (γ s) * dist q (η v)) := by
        rw [comparisonCos_def]
        exact div_le_div_of_nonneg_right hnum hden.le
      have hsimpl :
          dist q (η v) ^ 2 / (2 * dist q (γ s) * dist q (η v)) =
            v * (dist q b / (2 * s * dist q a)) := by
        rw [hqs, hqv]
        have hsne : s ≠ 0 := hs_pos.ne'
        have hvne : v ≠ 0 := hv.1.ne'
        have hane : dist q a ≠ 0 := ha_pos.ne'
        have hbne : dist q b ≠ 0 := hb_pos.ne'
        field_simp
      linarith
    have htend :
        Tendsto (fun v : ℝ ↦ v * (dist q b / (2 * s * dist q a))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using
        ((Continuous.tendsto (f := fun v : ℝ ↦ v * (dist q b / (2 * s * dist q a)))
          (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
    have _ : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with v hv
    exact hv_bound v hv
  have hden : 0 < 2 * dist q (γ s) * dist q (η t) := by
    rw [hγ.dist_source_apply hs, hη.dist_source_apply ht]
    positivity
  rw [comparisonCos_def, div_nonpos_iff] at hcos_le
  have hnum_nonpos : dist q (γ s) ^ 2 + dist q (η t) ^ 2 - dist (γ s) (η t) ^ 2 ≤ 0 := by
    rcases hcos_le with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · exact h1
  have hsq : dist (η t) q ^ 2 ≤ dist (η t) (γ s) ^ 2 := by
    rw [dist_comm (η t) q, dist_comm (η t) (γ s)]
    nlinarith [sq_nonneg (dist q (γ s))]
  nlinarith [dist_nonneg (x := η t) (y := q), dist_nonneg (x := η t) (y := γ s)]

end CATZeroPerp

/-- Every $\mathrm{CAT}(0)$ metric space is symmetric perpendicular. -/
instance _root_.TauCeti.IsCATZeroSpace.instIsSymmetricPerp {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] : IsSymmetricPerp X where
  symm_perp {γ η x₁ y₁ x₂ y₂ q} hγ hη hperp := by
    rcases isPerpAt_iff.1 hperp with ⟨⟨s₀, hs₀, hγs₀⟩, ⟨t₀, ht₀, hηt₀⟩, hdist⟩
    rw [isPerpAt_iff]
    refine ⟨⟨t₀, ht₀, hηt₀⟩, ⟨s₀, hs₀, hγs₀⟩, fun t ht s hs ↦ ?_⟩
    let γ' : ℝ → X := fun u ↦ γ (AffineMap.lineMap s₀ s u)
    let η' : ℝ → X := fun v ↦ η (AffineMap.lineMap t₀ t v)
    have hγ' : TauCeti.IsGeodesicSegment γ' q (γ s) := by
      simpa only [hγs₀] using hγ.comp_lineMap hs₀ hs
    have hη' : TauCeti.IsGeodesicSegment η' q (η t) := by
      simpa only [hηt₀] using hη.comp_lineMap ht₀ ht
    have hperp' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        dist (γ' u) q ≤ dist (γ' u) (η' v) :=
      fun u hu v hv ↦
        hdist _ (lineMap_mem_Icc_zero_one hs₀ hs hu) _ (lineMap_mem_Icc_zero_one ht₀ ht hv)
    have hsymm := isPerpAt_zero_symm_of_isCATZeroSpace hγ' hη' hperp'
      1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    simpa only [γ', η', AffineMap.lineMap_apply_one] using hsymm

/-! ### Concrete Witnesses and Negative Separation Examples -/

/-- Every real inner product space is symmetric perpendicular. -/
theorem isSymmetricPerp_innerProductSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsSymmetricPerp E :=
  inferInstance

/-- The real line $\mathbb{R}$ is symmetric perpendicular. -/
theorem isSymmetricPerp_real : IsSymmetricPerp ℝ :=
  inferInstance

/-- Positive concrete evaluation of a $3$-point $2$-barycenter in `EuclideanSpace ℝ (Fin 2)`:
the equal-weight $2$-barycenter of $(0, 0)$, $(3, 0)$, and $(0, 3)$ is $(1, 1)$. -/
theorem pBarycenter_euclidean_fin2_three :
    let _ : IsPUniformlyConvexSpace 2 2 (EuclideanSpace ℝ (Fin 2)) :=
      isPUniformlyConvexSpace_innerProductSpace _
    let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      match i with
      | 0 => 0
      | 1 => EuclideanSpace.single 0 3
      | 2 => EuclideanSpace.single 1 3
    let hs : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
    let hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun _ _ ↦ by norm_num [w]
    let hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp [w]
    pBarycenter (p := 2) (c := 2) hs hw hsum x =
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 := by
  have hE : IsPUniformlyConvexSpace 2 2 (EuclideanSpace ℝ (Fin 2)) :=
    isPUniformlyConvexSpace_innerProductSpace _
  intro _ w x hs hw hsum
  set a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hdist_sq (u v : EuclideanSpace ℝ (Fin 2)) :
      dist u v ^ (2 : ℝ) = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [Real.rpow_two, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs]
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = 1 := by simp [a]
  have ha_min :
      IsMinOn (fun z ↦ ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i * dist z (x i) ^ (2 : ℝ))
        univ a := by
    intro z _
    change (∑ i ∈ (Finset.univ : Finset (Fin 3)), w i * dist a (x i) ^ (2 : ℝ)) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i * dist z (x i) ^ (2 : ℝ)
    simp only [Fin.sum_univ_three, w, x, hdist_sq]
    have hx00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have hx01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    have hx10 : (EuclideanSpace.single 0 (3 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 3 := by simp
    have hx11 : (EuclideanSpace.single 0 (3 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
    have hx20 : (EuclideanSpace.single 1 (3 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
    have hx21 : (EuclideanSpace.single 1 (3 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 3 := by simp
    rw [ha0, ha1, hx00, hx01, hx10, hx11, hx20, hx21]
    have hdiff :
        ((1 / 3 : ℝ) * ((z 0 - 0) ^ 2 + (z 1 - 0) ^ 2) +
          (1 / 3 : ℝ) * ((z 0 - 3) ^ 2 + (z 1 - 0) ^ 2) +
          (1 / 3 : ℝ) * ((z 0 - 0) ^ 2 + (z 1 - 3) ^ 2)) -
          ((1 / 3 : ℝ) * ((1 - 0) ^ 2 + (1 - 0) ^ 2) +
          (1 / 3 : ℝ) * ((1 - 3) ^ 2 + (1 - 0) ^ 2) +
          (1 / 3 : ℝ) * ((1 - 0) ^ 2 + (1 - 3) ^ 2)) =
          (z 0 - 1) ^ 2 + (z 1 - 1) ^ 2 := by
      ring
    nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1 - 1)]
  exact (eq_pBarycenter_of_isMinOn (p := 2) (c := 2) hs hw hsum x ha_min).symm

/-- Positive witness of `Metric.IsPerpAt` for the two coordinate axes segments in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isPerpAt_euclidean_fin2_axes :
    IsPerpAt
      (AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1))
      (AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 1))
      (0 : EuclideanSpace ℝ (Fin 2)) := by
  rw [isPerpAt_zero (AffineMap.lineMap_apply_zero _ _) (AffineMap.lineMap_apply_zero _ _)]
  intro s hs t ht
  have hsq :
      dist (AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) s) 0 ^ 2 ≤
        dist (AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) s)
          (AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 1) t) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [AffineMap.lineMap_apply_module', Real.dist_eq, Fin.isValue, PiLp.zero_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_zero]
    have h00 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
    have h01 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
    have h10 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
    have h11 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp
    rw [h00, h01, h10, h11]
    norm_num
    exact sq_nonneg t
  nlinarith [dist_nonneg (x := AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace.single 0 1) s) (y := 0),
    dist_nonneg (x := AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 1) s)
      (y := AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 1) t)]

/-- Negative witness showing that two coinciding unit segments on $\mathbb{R}$ are not
perpendicular at $0$. -/
theorem not_isPerpAt_real_unit_segments :
    ¬ IsPerpAt (AffineMap.lineMap (0 : ℝ) 1) (AffineMap.lineMap (0 : ℝ) 1) (0 : ℝ) := by
  intro h
  have hle := h.2.2 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
  simp only [AffineMap.lineMap_apply_one, Real.dist_eq, sub_zero, abs_one, dist_self] at hle
  linarith

/-! ### Chebyshev Metric Projections and Convex-Hull Containment of $p$-Barycenters -/

section Projection

/-- For a nonempty closed geodesically convex subset $C$ of a complete $p$-uniformly convex metric
space, every $x \in X$ admits a unique closest point in $C$. -/
theorem existsUnique_pUniformProj {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) :
    ∃! y : X, y ∈ C ∧ ∀ z ∈ C, dist x y ≤ dist x z := by
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hc : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have hp0 : 0 < p := zero_lt_one.trans hp
  set D := infDist x C
  have hD : 0 ≤ D := infDist_nonneg
  have hchoose (n : ℕ) : ∃ z ∈ C, dist x z < D + 1 / (n + 1 : ℝ) :=
    (infDist_lt_iff hC_ne).1 (lt_add_of_pos_right D (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
  choose u huC hud using hchoose
  have hu_ge (n : ℕ) : D ≤ dist x (u n) := infDist_le_dist_of_mem (huC n)
  have hdist_lim : Tendsto (fun n ↦ dist x (u n)) atTop (𝓝 D) :=
    tendsto_of_le_of_lt_add_inv_succ hu_ge hud
  have hrpow_lim : Tendsto (fun n ↦ dist x (u n) ^ p) atTop (𝓝 (D ^ p)) :=
    ((Real.continuous_rpow_const hp0.le).continuousAt.tendsto).comp hdist_lim
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc8 : 0 < c / 8 := by positivity
    have hdelta : 0 < (c / 8) * ε ^ p := mul_pos hc8 (Real.rpow_pos_of_pos hε p)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hrpow_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right (D ^ p) hdelta)))
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hm : pUniformGeodesic (u j) (u k) (1 / 2) ∈ C :=
      hC_conv.pUniformGeodesic_mem (huC j) (huC k) hhalf
    have hDm : D ^ p ≤ dist x (pUniformGeodesic (u j) (u k) (1 / 2)) ^ p :=
      Real.rpow_le_rpow hD (infDist_le_dist_of_mem hm) hp0.le
    have hcmp := dist_pUniformGeodesic_rpow_le (p := p) (c := c) (u j) (u k) x hhalf
    have hc8_eq : (c / 2) * (1 / 2 : ℝ) * (1 - 1 / 2) = c / 8 := by ring
    rw [hc8_eq] at hcmp
    have hj_lt : dist x (u j) ^ p < D ^ p + (c / 8) * ε ^ p := hN j hj
    have hk_lt : dist x (u k) ^ p < D ^ p + (c / 8) * ε ^ p := hN k hk
    have hpow_lt : (c / 8) * dist (u j) (u k) ^ p < (c / 8) * ε ^ p := by linarith
    have hdist_pow : dist (u j) (u k) ^ p < ε ^ p :=
      (mul_lt_mul_iff_right₀ hc8).1 hpow_lt
    exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le hp0).1 hdist_pow
  obtain ⟨y, hyC, huy⟩ := cauchySeq_tendsto_of_isComplete hC_closed.isComplete huC hu_cauchy
  have huy_dist : Tendsto (fun n ↦ dist x (u n)) atTop (𝓝 (dist x y)) :=
    ((continuous_const.dist continuous_id).continuousAt.tendsto).comp huy
  have hxy_eq : dist x y = D := tendsto_nhds_unique huy_dist hdist_lim
  have hy_min : ∀ z ∈ C, dist x y ≤ dist x z := fun z hz ↦ hxy_eq ▸ infDist_le_dist_of_mem hz
  refine ⟨y, ⟨hyC, hy_min⟩, fun y' ⟨hy'C, hy'_min⟩ ↦ ?_⟩
  have heq : dist x y' = dist x y := le_antisymm (hy'_min y hyC) (hy_min y' hy'C)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : pUniformGeodesic y y' (1 / 2) ∈ C := hC_conv.pUniformGeodesic_mem hyC hy'C hhalf
  have hdm : dist x y ^ p ≤ dist x (pUniformGeodesic y y' (1 / 2)) ^ p :=
    Real.rpow_le_rpow dist_nonneg (hy_min _ hm) hp0.le
  have hcmp := dist_pUniformGeodesic_rpow_le (p := p) (c := c) y y' x hhalf
  have hc8_eq : (c / 2) * (1 / 2 : ℝ) * (1 - 1 / 2) = c / 8 := by ring
  rw [hc8_eq, heq] at hcmp
  exact (eq_of_pos_mul_dist_rpow_le_zero (a := c / 8) hp0 (by positivity) (by linarith)).symm

/-- The Chebyshev nearest-point projection $P_C(x) \in C$ of $x \in X$ onto a nonempty closed
geodesically convex subset $C$ of a complete $p$-uniformly convex metric space. -/
noncomputable def pUniformProj {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) : X :=
  (existsUnique_pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x).choose

/-- Definitional equality for `Metric.pUniformProj`. -/
theorem pUniformProj_def {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) :
    pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x =
      (existsUnique_pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x).choose :=
  rfl

/-- The nearest-point projection `Metric.pUniformProj` lies in $C$. -/
theorem pUniformProj_mem {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) :
    pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x ∈ C :=
  (existsUnique_pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x).choose_spec.1.1

/-- Every point $z \in C$ is at least as far from $x$ as
`Metric.pUniformProj hC_ne hC_closed hC_conv x`. -/
theorem dist_pUniformProj_le {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) {z : X} (hz : z ∈ C) :
    dist x (pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x) ≤ dist x z :=
  (existsUnique_pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x).choose_spec.1.2 z hz

/-- Any point $y \in C$ minimizing distance to $x$ over $C$ equals `Metric.pUniformProj`. -/
theorem eq_pUniformProj_of_dist_le {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) {x y : X} (hyC : y ∈ C)
    (hmin : ∀ z ∈ C, dist x y ≤ dist x z) :
    y = pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x :=
  (existsUnique_pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x).choose_spec.2 y
    ⟨hyC, hmin⟩

/-- The distance from $x$ to `Metric.pUniformProj hC_ne hC_closed hC_conv x` equals
`Metric.infDist x C`. -/
theorem dist_pUniformProj_eq_infDist {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) :
    dist x (pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x) = infDist x C :=
  le_antisymm
    ((le_infDist hC_ne).2 fun _ hz ↦ dist_pUniformProj_le hC_ne hC_closed hC_conv x hz)
    (infDist_le_dist_of_mem (pUniformProj_mem hC_ne hC_closed hC_conv x))

/-- The nearest-point projection onto $C$ fixes every point of $C$. -/
@[simp, grind =]
theorem pUniformProj_eq_self {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) {x : X} (hx : x ∈ C) :
    pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x = x := by
  have hle := dist_pUniformProj_le (p := p) (c := c) hC_ne hC_closed hC_conv x hx
  rw [dist_self] at hle
  exact (dist_le_zero.1 hle).symm

/-- In a complete $p$-uniformly convex metric space that is symmetric perpendicular, the projection
$P_C(x)$ onto a nonempty closed geodesically convex subset $C$ satisfies
$d(P_C(x), y)^p + \frac{c}{2} d(x, P_C(x))^p \le d(x, y)^p$ for all $y \in C$. -/
theorem dist_pUniformProj_rpow_add_le {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] [IsSymmetricPerp X] {C : Set X} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : IsGeodesicallyConvex C) (x : X) {y : X}
    (hy : y ∈ C) :
    dist (pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x) y ^ p +
      (c / 2) * dist x (pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x) ^ p ≤
      dist x y ^ p := by
  set q := pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x
  have hqC : q ∈ C := pUniformProj_mem hC_ne hC_closed hC_conv x
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  let γ := pUniformGeodesic x q
  let η := pUniformGeodesic q y
  have hperp : IsPerpAt γ η q := by
    rw [isPerpAt_iff]
    refine ⟨⟨1, right_mem_Icc.2 zero_le_one, pUniformGeodesic_one x q⟩,
      ⟨0, left_mem_Icc.2 zero_le_one, pUniformGeodesic_zero q y⟩, fun s hs t ht ↦ ?_⟩
    have hηtC : η t ∈ C := hC_conv.pUniformGeodesic_mem hqC hy ht
    have hq_min : dist x q ≤ dist x (η t) := dist_pUniformProj_le hC_ne hC_closed hC_conv x hηtC
    have htri : dist x (η t) ≤ dist x (γ s) + dist (γ s) (η t) := dist_triangle x (γ s) (η t)
    have hxs : dist x (γ s) = s * dist x q := dist_pUniformGeodesic_source x q hs
    have hsq : dist (γ s) q = (1 - s) * dist x q := dist_pUniformGeodesic_target x q hs
    linarith
  have hsymm : IsPerpAt η γ q :=
    hperp.symm (isGeodesicSegment_pUniformGeodesic x q) (isGeodesicSegment_pUniformGeodesic q y)
  have hdist_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist q y ≤ dist y (pUniformGeodesic q x t) := by
    have h1 := hsymm.2.2 1 (right_mem_Icc.2 zero_le_one) (1 - t)
      ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    dsimp only [γ, η] at h1
    rw [pUniformGeodesic_one q y, pUniformGeodesic_symm (p := p) (c := c) ht] at h1
    simpa only [dist_comm q y] using h1
  refine add_le_of_forall_Ioo_add_mul_le fun u hu ↦ ?_
  set t := 1 - u
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hu.2, sub_lt_self _ hu.1⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hpow_le : dist q y ^ p ≤ dist y (pUniformGeodesic q x t) ^ p :=
    Real.rpow_le_rpow dist_nonneg (hdist_le t htI) hp0.le
  have hcmp := dist_pUniformGeodesic_rpow_le (p := p) (c := c) q x y htI
  rw [dist_comm y q, dist_comm y x] at hcmp
  have h1t : 1 - t = u := by ring
  have hmul : t * (dist q y ^ p + u * ((c / 2) * dist x q ^ p)) ≤ t * dist x y ^ p := by
    have hid :
        t * (dist q y ^ p + u * ((c / 2) * dist x q ^ p)) =
          t * dist q y ^ p + (c / 2) * t * (1 - t) * dist q x ^ p := by
      rw [h1t, dist_comm x q]
      ring
    linarith
  exact le_of_mul_le_mul_left hmul ht.1

/-- In a complete $p$-uniformly convex metric space that is symmetric perpendicular, the
$p$-barycenter of any nonempty finite weighted family of points belonging to a closed geodesically
convex set $C$ also belongs to $C$. -/
theorem pBarycenter_mem_of_isGeodesicallyConvex {p c : ℝ} {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] [IsSymmetricPerp X] {C : Set X}
    (hC_closed : IsClosed C) (hC_conv : IsGeodesicallyConvex C) {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    {x : ι → X} (hxC : ∀ i ∈ s, x i ∈ C) :
    pBarycenter (p := p) (c := c) hs hw hsum x ∈ C := by
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have hc : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have ⟨i₀, hi₀⟩ := hs
  have hC_ne : C.Nonempty := ⟨x i₀, hxC i₀ hi₀⟩
  set z := pBarycenter (p := p) (c := c) hs hw hsum x
  set z' := pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv z
  have hz'C : z' ∈ C := pUniformProj_mem hC_ne hC_closed hC_conv z
  have hsum_le :
      ∑ i ∈ s, w i * dist z' (x i) ^ p + (c / 2) * dist z z' ^ p ≤
        ∑ i ∈ s, w i * dist z (x i) ^ p := by
    have hpt :
        ∑ i ∈ s, (w i * dist z' (x i) ^ p + w i * ((c / 2) * dist z z' ^ p)) ≤
          ∑ i ∈ s, w i * dist z (x i) ^ p := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hproj :=
        dist_pUniformProj_rpow_add_le (p := p) (c := c) hC_ne hC_closed hC_conv z (hxC i hi)
      have hmul := mul_le_mul_of_nonneg_left hproj (hw i hi)
      linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at hpt
    exact hpt
  have hmin : ∑ i ∈ s, w i * dist z (x i) ^ p ≤ ∑ i ∈ s, w i * dist z' (x i) ^ p :=
    pBarycenter_isMinOn hs hw hsum x (mem_univ z')
  have hzz' : z = z' := eq_of_pos_mul_dist_rpow_le_zero hp0 (half_pos hc) (by linarith)
  rwa [hzz']

end Projection

end

end Metric
