module

public import PaperLib.Geometry.Metric.ReshetnyakGluing.Gluing

/-!
# Finite $L^p$ Products, Metric Dilation, and $\mathrm{CAT}(0)$ Permanence

Foundational permanence results for finite $L^p$ products `PiLp p X`, positive metric rescalings
on a fixed carrier, and single-point metric gluings over `Mathlib.Analysis.Normed.Lp.PiLp` and
`PaperLib.Geometry.Metric.ReshetnyakGluing.Gluing`:

- Explicit $L^2$ distance identities (`PiLp.dist_sq_eq_sum`, `PiLp.dist_eq_sqrt_sum`) for
  finite $L^2$ products of arbitrary pseudometric spaces, together with the $\ell^2$ reverse
  triangle inequality (`Real.abs_sqrt_sum_sq_sub_le`).
- Topological and properness instances on `PiLp p X` (scoped in namespace `PiLp`): compactness
  (`PiLp.instCompactSpace`), connectedness (`PiLp.instConnectedSpace`), path-connectedness
  (`PiLp.instPathConnectedSpace`), and properness (`PiLp.instProperSpace`, $1 \le p$).
- Geodesic and $\mathrm{CAT}(0)$ permanence for finite $L^2$ products (scoped in namespace `PiLp`:
  `PiLp.instIsGeodesicSpace`, `PiLp.instIsCATZeroSpace`).
- Transfer of geodesic and $\mathrm{CAT}(0)$ structures under metric rescaling $d_2 = L \cdot d_1$
  (`Metric.isGeodesicSpace_of_dist_eq_mul`, `Metric.isCATZeroSpace_of_dist_eq_mul`), plus
  compactness (`Metric.MetricGlue.instCompactSpace`) and single-point geodesic / $\mathrm{CAT}(0)$
  gluing (`Metric.MetricGlue.isGeodesicSpace_point`, `Metric.MetricGlue.isCATZeroSpace_point`).
  (Singleton geodesic convexity is already exported in
  `PaperLib.Geometry.Metric.GeodesicConvexHull` as `Metric.isGeodesicallyConvex_singleton`;
  here we prove it privately for `Unit`-constant maps to avoid duplicate theorem names.)
- Positive and negative witnesses (`Metric.isCATZeroSpace_piLp_Icc_finThree`,
  `Metric.not_isCATZeroSpace_piLp_Icc_pair_discrete`).

## Main declarations

- `PiLp.dist_sq_eq_sum`, `PiLp.dist_eq_sqrt_sum`, `Real.abs_sqrt_sum_sq_sub_le`.
- `PiLp.instCompactSpace`, `PiLp.instConnectedSpace`, `PiLp.instPathConnectedSpace`,
  `PiLp.instProperSpace`.
- `PiLp.instIsGeodesicSpace`, `PiLp.instIsCATZeroSpace`.
- `Metric.isGeodesicSpace_of_dist_eq_mul`, `Metric.isCATZeroSpace_of_dist_eq_mul`.
- `Metric.MetricGlue.instCompactSpace`, `Metric.MetricGlue.isGeodesicSpace_point`,
  `Metric.MetricGlue.isCATZeroSpace_point`.
- `Metric.isCATZeroSpace_piLp_Icc_finThree`,
  `Metric.not_isCATZeroSpace_piLp_Icc_pair_discrete`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

/-! ### Distance identities, reverse triangle inequality, topology, and properness on `PiLp` -/

namespace PiLp

/-- In a finite $L^2$ product `PiLp 2 X` of pseudometric spaces, the squared distance equals the
sum of the squared coordinate distances. -/
theorem dist_sq_eq_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x y : PiLp 2 X) :
    dist x y ^ 2 = ∑ i : ι, dist (x i) (y i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [show ((∑ i : ι, dist (x i) (y i) ^ 2) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) =
      ((∑ i : ι, dist (x i) (y i) ^ 2) ^ (1 / (2 : ℝ))) ^ ((2 : ℕ) : ℝ) from
    (Real.rpow_natCast _ 2).symm, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num

/-- In a finite $L^2$ product `PiLp 2 X` of pseudometric spaces, the distance equals the square
root of the sum of squared coordinate distances. -/
theorem dist_eq_sqrt_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x y : PiLp 2 X) :
    dist x y = Real.sqrt (∑ i : ι, dist (x i) (y i) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_sum]

/-- An $L^p$ product `PiLp p X` of compact topological spaces is compact. -/
scoped instance instCompactSpace (p : ℝ≥0∞) {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] :
    CompactSpace (PiLp p X) :=
  (homeomorph p X).symm.compactSpace

/-- An $L^p$ product `PiLp p X` of connected topological spaces is connected. -/
scoped instance instConnectedSpace (p : ℝ≥0∞) {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ConnectedSpace (X i)] :
    ConnectedSpace (PiLp p X) :=
  (homeomorph p X).symm.surjective.connectedSpace (homeomorph p X).symm.continuous

/-- An $L^p$ product `PiLp p X` of path-connected topological spaces is path-connected. -/
scoped instance instPathConnectedSpace (p : ℝ≥0∞) {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, PathConnectedSpace (X i)] :
    PathConnectedSpace (PiLp p X) :=
  (homeomorph p X).symm.pathConnectedSpace

/-- A finite $L^p$ product `PiLp p X` ($1 \le p$) of proper pseudometric spaces is proper. -/
scoped instance instProperSpace {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, ProperSpace (X i)] :
    ProperSpace (PiLp p X) where
  isCompact_closedBall x r :=
    ((homeomorph p X).isCompact_preimage.2
      (isCompact_univ_pi fun i ↦ isCompact_closedBall (x i) r)).of_isClosed_subset
      Metric.isClosed_closedBall fun y hy i _ ↦ by
        rw [Metric.mem_closedBall] at hy ⊢
        exact (dist_apply_le y x i).trans hy

end PiLp

namespace Real

/-- The finite-dimensional $\ell^2$ reverse triangle inequality: for any finite index type `ι` and
functions `a b : ι → ℝ`, the difference of their Euclidean norms is bounded by the Euclidean norm
of `a - b`. -/
theorem abs_sqrt_sum_sq_sub_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    |Real.sqrt (∑ i : ι, a i ^ 2) - Real.sqrt (∑ i : ι, b i ^ 2)| ≤
      Real.sqrt (∑ i : ι, (a i - b i) ^ 2) := by
  let u : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 a
  let v : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 b
  have hu : ‖u‖ = Real.sqrt (∑ i : ι, a i ^ 2) := by simp [PiLp.norm_eq_of_L2, u]
  have hv : ‖v‖ = Real.sqrt (∑ i : ι, b i ^ 2) := by simp [PiLp.norm_eq_of_L2, v]
  have huv : ‖u - v‖ = Real.sqrt (∑ i : ι, (a i - b i) ^ 2) := by
    simp [PiLp.norm_eq_of_L2, u, v]
  rw [← hu, ← hv, ← huv]
  exact abs_norm_sub_norm_le u v

end Real

/-! ### Geodesic and $\mathrm{CAT}(0)$ permanence for finite $L^2$ products and metric dilation -/

namespace PiLp

open TauCeti

/-- A finite $L^2$ product `PiLp 2 X` of geodesic pseudometric spaces is a geodesic space. -/
scoped instance instIsGeodesicSpace {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, IsGeodesicSpace (X i)] :
    IsGeodesicSpace (PiLp 2 X) where
  exists_isGeodesicSegment x y := by
    classical
    choose γ hγ using fun i ↦ IsGeodesicSpace.exists_isGeodesicSegment (x i) (y i)
    refine ⟨fun t ↦ WithLp.toLp 2 fun i ↦ γ i t,
      PiLp.ext fun i ↦ (hγ i).source,
      PiLp.ext fun i ↦ (hγ i).target, fun s hs t ht ↦ ?_⟩
    have hsq : dist (WithLp.toLp 2 fun i ↦ γ i s) (WithLp.toLp 2 fun i ↦ γ i t) ^ 2 =
        (|s - t| * dist x y) ^ 2 := by
      simp only [PiLp.dist_sq_eq_sum, mul_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hγ i).dist_eq s hs t ht, mul_pow]
    nlinarith [dist_nonneg (x := WithLp.toLp 2 fun i ↦ γ i s) (y := WithLp.toLp 2 fun i ↦ γ i t),
      mul_nonneg (abs_nonneg (s - t)) (dist_nonneg (x := x) (y := y))]

/-- A finite $L^2$ product `PiLp 2 X` of $\mathrm{CAT}(0)$ pseudometric spaces is a
$\mathrm{CAT}(0)$ space. -/
scoped instance instIsCATZeroSpace {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, IsCATZeroSpace (X i)] :
    IsCATZeroSpace (PiLp 2 X) where
  toIsGeodesicSpace := instIsGeodesicSpace
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    have hsum_le : ∑ i : ι, dist (x i) (y i) ^ 2 ≤
        ∑ i : ι, (2 * (dist (x i) (m i) ^ 2 + dist (m i) (y i) ^ 2) -
          (dist (x i) (m i) - dist (m i) (y i)) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have htri := pow_le_pow_left₀ dist_nonneg (dist_triangle (x i) (m i) (y i)) 2
      linarith
    have hLHS : ∑ i : ι, dist (x i) (y i) ^ 2 = dist x y ^ 2 := (PiLp.dist_sq_eq_sum x y).symm
    have hxm : ∑ i : ι, dist (x i) (m i) ^ 2 = dist x y ^ 2 / 4 := by
      rw [← PiLp.dist_sq_eq_sum x m, hx]; ring
    have hmy : ∑ i : ι, dist (m i) (y i) ^ 2 = dist x y ^ 2 / 4 := by
      rw [← PiLp.dist_sq_eq_sum m y, hy]; ring
    have hdiff_zero : ∑ i : ι, (dist (x i) (m i) - dist (m i) (y i)) ^ 2 = 0 := by
      have h1 : ∑ i : ι, (2 * (dist (x i) (m i) ^ 2 + dist (m i) (y i) ^ 2) -
          (dist (x i) (m i) - dist (m i) (y i)) ^ 2) =
          dist x y ^ 2 - ∑ i : ι, (dist (x i) (m i) - dist (m i) (y i)) ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hxm, hmy]
        ring
      have hnn : 0 ≤ ∑ i : ι, (dist (x i) (m i) - dist (m i) (y i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have htri_zero : ∑ i : ι, (2 * (dist (x i) (m i) ^ 2 + dist (m i) (y i) ^ 2) -
        dist (x i) (y i) ^ 2) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hxm, hmy, hLHS]
      ring
    have hdiff_pt (i : ι) : dist (x i) (m i) = dist (m i) (y i) := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).1 hdiff_zero i
        (Finset.mem_univ i)
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 h)
    have htri_pt (i : ι) :
        2 * (dist (x i) (m i) ^ 2 + dist (m i) (y i) ^ 2) = dist (x i) (y i) ^ 2 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        have htri := pow_le_pow_left₀ dist_nonneg (dist_triangle (x j) (m j) (y j)) 2
        nlinarith [sq_nonneg (dist (x j) (m j) - dist (m j) (y j))]).1 htri_zero i
          (Finset.mem_univ i)
      linarith
    have hcn_pt (i : ι) : dist (z i) (m i) ^ 2 ≤
        (dist (z i) (x i) ^ 2 + dist (z i) (y i) ^ 2) / 2 - dist (x i) (y i) ^ 2 / 4 := by
      refine IsCATZeroSpace.dist_sq_le_of_dist_eq_half ?_ ?_ (z i)
      · have h1 := hdiff_pt i
        have h2 := htri_pt i
        have hsq : (2 * dist (x i) (m i)) ^ 2 = dist (x i) (y i) ^ 2 := by
          rw [← h1] at h2; linarith
        nlinarith [dist_nonneg (x := x i) (y := m i), dist_nonneg (x := x i) (y := y i)]
      · have h1 := hdiff_pt i
        have h2 := htri_pt i
        have hsq : (2 * dist (m i) (y i)) ^ 2 = dist (x i) (y i) ^ 2 := by
          rw [h1] at h2; linarith
        nlinarith [dist_nonneg (x := m i) (y := y i), dist_nonneg (x := x i) (y := y i)]
    simp only [PiLp.dist_sq_eq_sum]
    calc ∑ i : ι, dist (z i) (m i) ^ 2
        ≤ ∑ i : ι, ((dist (z i) (x i) ^ 2 + dist (z i) (y i) ^ 2) / 2 -
            dist (x i) (y i) ^ 2 / 4) := Finset.sum_le_sum fun i _ ↦ hcn_pt i
      _ = (∑ i : ι, dist (z i) (x i) ^ 2 + ∑ i : ι, dist (z i) (y i) ^ 2) / 2 -
            (∑ i : ι, dist (x i) (y i) ^ 2) / 4 := by
          simp only [div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul]

end PiLp

namespace Metric

open TauCeti

/-- Transferring `TauCeti.IsGeodesicSpace` between two pseudometrics on the same carrier `X`
satisfying `d₂(x, y) = L * d₁(x, y)` for some `L : ℝ`. -/
theorem isGeodesicSpace_of_dist_eq_mul {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    (L : ℝ) (hd : ∀ x y, @dist X m₂.toDist x y = L * @dist X m₁.toDist x y)
    (h₁ : @IsGeodesicSpace X m₁) : @IsGeodesicSpace X m₂ :=
  @IsGeodesicSpace.mk X m₂ fun x y ↦ by
    obtain ⟨γ, hsrc, hdst, hdeq⟩ := @IsGeodesicSpace.exists_isGeodesicSegment X m₁ h₁ x y
    refine ⟨γ, @IsGeodesicSegment.mk X m₂ γ x y hsrc hdst fun s hs t ht ↦ ?_⟩
    rw [hd, hd, hdeq s hs t ht]
    ring

/-- Transferring `TauCeti.IsCATZeroSpace` between two pseudometrics on the same carrier `X`
satisfying `d₂(x, y) = L * d₁(x, y)` for some `L : ℝ`. -/
theorem isCATZeroSpace_of_dist_eq_mul {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    (L : ℝ) (hd : ∀ x y, @dist X m₂.toDist x y = L * @dist X m₁.toDist x y)
    (h₁ : @IsCATZeroSpace X m₁) : @IsCATZeroSpace X m₂ :=
  @IsCATZeroSpace.mk X m₂
    (isGeodesicSpace_of_dist_eq_mul m₁ m₂ L hd h₁.toIsGeodesicSpace)
    fun {x y m} hx hy z ↦ by
      rcases le_or_gt L 0 with hL0 | hL
      · have hzero (u v : X) : @dist X m₂.toDist u v = 0 := by
          have hnn2 : 0 ≤ @dist X m₂.toDist u v := @dist_nonneg X m₂ u v
          have hnn1 : 0 ≤ @dist X m₁.toDist u v := @dist_nonneg X m₁ u v
          have hle : L * @dist X m₁.toDist u v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL0 hnn1
          linarith [hd u v]
        change @dist X m₂.toDist z m ^ 2 ≤
          (@dist X m₂.toDist z x ^ 2 + @dist X m₂.toDist z y ^ 2) / 2 -
            @dist X m₂.toDist x y ^ 2 / 4
        rw [hzero z m, hzero z x, hzero z y, hzero x y]
        norm_num
      · have hx' : @dist X m₁.toDist x m = @dist X m₁.toDist x y / 2 := by
          have hxx := hx
          change @dist X m₂.toDist x m = @dist X m₂.toDist x y / 2 at hxx
          rw [hd, hd] at hxx
          exact mul_left_cancel₀ hL.ne' (by linarith)
        have hy' : @dist X m₁.toDist m y = @dist X m₁.toDist x y / 2 := by
          have hyy := hy
          change @dist X m₂.toDist m y = @dist X m₂.toDist x y / 2 at hyy
          rw [hd, hd] at hyy
          exact mul_left_cancel₀ hL.ne' (by linarith)
        have hcn := @IsCATZeroSpace.dist_sq_le_of_dist_eq_half X m₁ h₁ x y m hx' hy' z
        have hmul := mul_le_mul_of_nonneg_left hcn (sq_nonneg L)
        change @dist X m₂.toDist z m ^ 2 ≤
          (@dist X m₂.toDist z x ^ 2 + @dist X m₂.toDist z y ^ 2) / 2 -
            @dist X m₂.toDist x y ^ 2 / 4
        rw [hd, hd, hd, hd]
        nlinarith

end Metric

/-! ### Compactness and single-point gluing on `PaperLib.Metric.MetricGlue` -/

namespace Metric
namespace MetricGlue

open PaperLib.Metric (MetricGlue)
open PaperLib.Metric.MetricGlue

universe u v w

private lemma isGeodesicallyConvex_singleton_range {X : Type*} [MetricSpace X] (p : X) :
    IsGeodesicallyConvex (range fun _ : Unit ↦ p) := by
  rw [range_const, isGeodesicallyConvex_iff]
  rintro γ a b hγ ha hb t ht
  rw [mem_singleton_iff] at ha hb ⊢
  rw [ha, hb] at hγ
  exact (dist_eq_zero.mp (by simpa only [dist_self, mul_zero] using hγ.dist_source_apply ht)).symm

/-- Gluing two compact pseudometric spaces along a nonempty seam yields a compact space. -/
instance instCompactSpace {X₁ : Type u} {X₂ : Type v} {A : Type w}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace A]
    [CompactSpace X₁] [CompactSpace X₂] [Nonempty A]
    {i₁ : A → X₁} {i₂ : A → X₂} (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    CompactSpace (MetricGlue hi₁ hi₂) where
  isCompact_univ := by
    have huniv : (Set.univ : Set (MetricGlue hi₁ hi₂)) =
        (inl hi₁ hi₂ '' Set.univ) ∪ (inr hi₁ hi₂ '' Set.univ) := by
      ext p
      simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
      induction p using ind with
      | hl x => exact Or.inl ⟨x, rfl⟩
      | hr y => exact Or.inr ⟨y, rfl⟩
    rw [huniv]
    exact (isCompact_univ.image
      (PaperLib.Metric.MetricGlue.isometry_inl hi₁ hi₂).continuous).union
      (isCompact_univ.image (PaperLib.Metric.MetricGlue.isometry_inr hi₁ hi₂).continuous)

/-- Gluing two geodesic pseudometric spaces at a single point yields a geodesic space. -/
theorem isGeodesicSpace_point {X₁ : Type u} {X₂ : Type v}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    [TauCeti.IsGeodesicSpace X₁] [TauCeti.IsGeodesicSpace X₂]
    {p₁ : X₁} {p₂ : X₂}
    (hi₁ : Isometry (fun _ : Unit ↦ p₁)) (hi₂ : Isometry (fun _ : Unit ↦ p₂)) :
    TauCeti.IsGeodesicSpace (MetricGlue hi₁ hi₂) :=
  isGeodesicSpace_of_exists_minimizer hi₁ hi₂ fun _ _ ↦
    ⟨(), le_antisymm (le_seamDist fun _ ↦ le_rfl) (seamDist_le _ _ ())⟩

/-- Gluing two $\mathrm{CAT}(0)$ metric spaces at a single point yields a $\mathrm{CAT}(0)$ metric
space. -/
theorem isCATZeroSpace_point {X₁ : Type u} {X₂ : Type v}
    [MetricSpace X₁] [MetricSpace X₂]
    [TauCeti.IsCATZeroSpace X₁] [TauCeti.IsCATZeroSpace X₂]
    {p₁ : X₁} {p₂ : X₂}
    (hi₁ : Isometry (fun _ : Unit ↦ p₁)) (hi₂ : Isometry (fun _ : Unit ↦ p₂)) :
    TauCeti.IsCATZeroSpace (MetricGlue hi₁ hi₂) :=
  isCATZeroSpace hi₁ hi₂ (isGeodesicallyConvex_singleton_range p₁)
    (isGeodesicallyConvex_singleton_range p₂)

end MetricGlue
end Metric

/-! ### Nontrivial positive and negative witnesses -/

namespace Metric

open TauCeti
open scoped PaperLib.Metric PaperLib.WithLp PiLp

/-- Positive witness: the $3$-cube `PiLp 2 (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)` is a proper
$\mathrm{CAT}(0)$ metric space. -/
theorem isCATZeroSpace_piLp_Icc_finThree :
    IsCATZeroSpace (PiLp 2 (fun _ : Fin 3 ↦ Icc (0 : ℝ) 1)) ∧
      ProperSpace (PiLp 2 (fun _ : Fin 3 ↦ Icc (0 : ℝ) 1)) :=
  ⟨inferInstance, inferInstance⟩

/-- Negative witness: the $L^2$ product of `[0, 1]` and `{0, 1}` is neither geodesic nor
$\mathrm{CAT}(0)$. -/
theorem not_isCATZeroSpace_piLp_Icc_pair_discrete :
    ¬ IsGeodesicSpace
        (PiLp 2 (fun i : Fin 2 ↦ ((![Icc (0 : ℝ) 1, ({0, 1} : Set ℝ)] : Fin 2 → Set ℝ) i))) ∧
      ¬ IsCATZeroSpace
        (PiLp 2 (fun i : Fin 2 ↦ ((![Icc (0 : ℝ) 1, ({0, 1} : Set ℝ)] : Fin 2 → Set ℝ) i))) := by
  have hnot : ¬ IsGeodesicSpace
      (PiLp 2 (fun i : Fin 2 ↦ ((![Icc (0 : ℝ) 1, ({0, 1} : Set ℝ)] : Fin 2 → Set ℝ) i))) := by
    intro hgeo
    let X : Fin 2 → Type :=
      fun i ↦ ((![Icc (0 : ℝ) 1, ({0, 1} : Set ℝ)] : Fin 2 → Set ℝ) i)
    let x : PiLp 2 X := WithLp.toLp 2 fun i ↦ match i with
      | ⟨0, _⟩ => (⟨0, left_mem_Icc.2 zero_le_one⟩ : X 0)
      | ⟨1, _⟩ => (⟨0, Or.inl rfl⟩ : X 1)
    let y : PiLp 2 X := WithLp.toLp 2 fun i ↦ match i with
      | ⟨0, _⟩ => (⟨0, left_mem_Icc.2 zero_le_one⟩ : X 0)
      | ⟨1, _⟩ => (⟨1, Or.inr rfl⟩ : X 1)
    obtain ⟨γ, hγ⟩ := hgeo.exists_isGeodesicSegment x y
    have hdxy : dist x y = 1 := by
      have hsq : dist x y ^ 2 = 1 := by
        have h1 : dist (x 0) (y 0) = 0 := by
          change dist (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)
            ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0
          exact dist_self _
        have h2 : dist (x 1) (y 1) = 1 := by
          change dist (⟨0, Or.inl rfl⟩ : ({0, 1} : Set ℝ)) ⟨1, Or.inr rfl⟩ = 1
          rw [Subtype.dist_eq, Real.dist_eq]
          norm_num
        rw [PiLp.dist_sq_eq_sum, Fin.sum_univ_two, h1, h2]
        norm_num
      nlinarith [dist_nonneg (x := x) (y := y)]
    have hm : dist x (γ (1 / 2)) = 1 / 2 ∧ dist (γ (1 / 2)) y = 1 / 2 := by
      have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rw [hγ.dist_source_apply hmem, hγ.dist_apply_target hmem, hdxy]
      constructor <;> norm_num
    have h01 : (γ (1 / 2) 1 : ℝ) = 0 ∨ (γ (1 / 2) 1 : ℝ) = 1 :=
      (γ (1 / 2) 1).2.imp id Set.mem_singleton_iff.1
    rcases h01 with h0 | h1
    · have hge : dist (γ (1 / 2) 1) (y 1) ≤ dist (γ (1 / 2)) y :=
        PiLp.dist_apply_le (γ (1 / 2)) y 1
      have hd1 : dist (γ (1 / 2) 1) (y 1) = 1 := by
        change |(γ (1 / 2) 1 : ℝ) - (y 1 : ℝ)| = 1
        rw [h0]
        change |(0 : ℝ) - 1| = 1
        norm_num
      linarith
    · have hge : dist (x 1) (γ (1 / 2) 1) ≤ dist x (γ (1 / 2)) :=
        PiLp.dist_apply_le x (γ (1 / 2)) 1
      have hd0 : dist (x 1) (γ (1 / 2) 1) = 1 := by
        change |(x 1 : ℝ) - (γ (1 / 2) 1 : ℝ)| = 1
        rw [h1]
        change |(0 : ℝ) - 1| = 1
        norm_num
      linarith
  exact ⟨hnot, fun hcat ↦ hnot hcat.toIsGeodesicSpace⟩

end Metric
