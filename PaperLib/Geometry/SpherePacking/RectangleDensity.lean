module

public import PaperLib.Geometry.SpherePacking.TruncatedVoronoi

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Equal-Disk Packing Density Bounds in Axis-Aligned Rectangles

Definitions and sharp Thue-type density bounds for equal-radius disk packings in axis-aligned
rectangles `[0, W] × [0, H]`, proved by nine-tile dihedral reflection of finite `1`-separated
point sets into `ℝ²` and truncated Voronoi area comparison.

## Main declarations

- **Rectangle disk packings**: `EuclideanGeometry.IsDiskPackingInRectangle`,
  `EuclideanGeometry.isDiskPackingInRectangle_def`,
  `EuclideanGeometry.isDiskPackingInRectangle_iff`,
  `EuclideanGeometry.IsDiskPackingInRectangle.inj_centers`,
  `EuclideanGeometry.isDiskPackingInRectangle_iff_ball`.
- **Separated point counting in rectangles**:
  `EuclideanGeometry.ncard_le_of_isSeparated_subset_rectangle`.
- **Rectangle disk-packing density bounds**:
  `EuclideanGeometry.card_mul_sq_le_of_isDiskPackingInRectangle`,
  `EuclideanGeometry.card_mul_area_le_of_isDiskPackingInRectangle`.
- **Concrete non-vacuity and sharpness witnesses**:
  `EuclideanGeometry.exists_isDiskPackingInRectangle_four_unit`,
  `EuclideanGeometry.not_isDiskPackingInRectangle_five_unit`.
-/

@[expose] public section

namespace EuclideanGeometry

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Pointwise Real Topology

/-! ### Equal-disk packings in axis-aligned rectangles -/

section RectanglePackingDef

/-- A center map `c : ι → ℝ²` forms an equal-disk packing of radius `r` in the axis-aligned
rectangle `[0, W] × [0, H]` if `0 ≤ W`, `0 ≤ H`, `0 < r`, every center lies at distance at least
`r` from all four sides of `[0, W] × [0, H]`, and distinct indices have centers at Euclidean
distance at least `2 * r`. -/
def IsDiskPackingInRectangle (W H r : ℝ) {ι : Type*}
    (c : ι → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ W ∧ 0 ≤ H ∧ 0 < r ∧
    (∀ i, r ≤ c i 0 ∧ c i 0 ≤ W - r ∧ r ≤ c i 1 ∧ c i 1 ≤ H - r) ∧
    (∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j))

/-- Definitional unfolding of `IsDiskPackingInRectangle`. -/
theorem isDiskPackingInRectangle_def (W H r : ℝ) {ι : Type*}
    (c : ι → EuclideanSpace ℝ (Fin 2)) :
    IsDiskPackingInRectangle W H r c =
      (0 ≤ W ∧ 0 ≤ H ∧ 0 < r ∧
        (∀ i, r ≤ c i 0 ∧ c i 0 ≤ W - r ∧ r ≤ c i 1 ∧ c i 1 ≤ H - r) ∧
        (∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j))) := rfl

/-- Coordinate characterization of `IsDiskPackingInRectangle`. -/
@[simp, grind =]
theorem isDiskPackingInRectangle_iff {W H r : ℝ} {ι : Type*}
    {c : ι → EuclideanSpace ℝ (Fin 2)} :
    IsDiskPackingInRectangle W H r c ↔
      0 ≤ W ∧ 0 ≤ H ∧ 0 < r ∧
        (∀ i, r ≤ c i 0 ∧ c i 0 ≤ W - r ∧ r ≤ c i 1 ∧ c i 1 ≤ H - r) ∧
        (∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) := Iff.rfl

/-- Distinct indices in an equal-disk rectangle packing have distinct centers. -/
theorem IsDiskPackingInRectangle.inj_centers {W H r : ℝ} {ι : Type*}
    {c : ι → EuclideanSpace ℝ (Fin 2)} (hc : IsDiskPackingInRectangle W H r c) :
    Function.Injective c := by
  intro i j hij
  by_contra hne
  have hdist : 2 * r ≤ dist (c i) (c j) := hc.2.2.2.2 i j hne
  rw [hij, dist_self] at hdist
  linarith [hc.2.2.1]

private lemma dist_sq_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma closedBall_subset_rect_iff {W H r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin 2)} :
    Metric.closedBall x r ⊆
        {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ z 0 ≤ W ∧ 0 ≤ z 1 ∧ z 1 ≤ H} ↔
      r ≤ x 0 ∧ x 0 ≤ W - r ∧ r ≤ x 1 ∧ x 1 ≤ H - r := by
  constructor
  · intro hsub
    have hmem : ∀ δ₀ δ₁ : ℝ, δ₀ ^ 2 + δ₁ ^ 2 ≤ r ^ 2 →
        WithLp.toLp 2 ![x 0 + δ₀, x 1 + δ₁] ∈ Metric.closedBall x r := by
      intro δ₀ δ₁ hδ
      rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, dist_sq_fin_two]
      simpa [add_sub_cancel_left] using hδ
    have h0l : 0 ≤ x 0 + -r := (hsub (hmem (-r) 0 (by ring_nf; exact le_rfl))).1
    have h0u : x 0 + r ≤ W := (hsub (hmem r 0 (by ring_nf; exact le_rfl))).2.1
    have h1l : 0 ≤ x 1 + -r := (hsub (hmem 0 (-r) (by ring_nf; exact le_rfl))).2.2.1
    have h1u : x 1 + r ≤ H := (hsub (hmem 0 r (by ring_nf; exact le_rfl))).2.2.2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0l, h0u, h1l, h1u⟩ z hz
    rw [Metric.mem_closedBall] at hz
    have hk : ∀ k : Fin 2, |z k - x k| ≤ r := fun k ↦ by
      have hle : |z k - x k| ≤ dist z x := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) k
      exact hle.trans hz
    obtain ⟨hz0l, hz0u⟩ := abs_le.mp (hk 0)
    obtain ⟨hz1l, hz1u⟩ := abs_le.mp (hk 1)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma disjoint_ball_iff_two_mul_le {r : ℝ} {x y : EuclideanSpace ℝ (Fin 2)} :
    Disjoint (Metric.ball x r) (Metric.ball y r) ↔ 2 * r ≤ dist x y := by
  constructor
  · intro hdisj
    by_contra! hlt
    let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (x + y)
    have hmx : dist m x < r := by
      have hsub : m - x = (1 / 2 : ℝ) • (y - x) := by dsimp only [m]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm,
        dist_comm]
      linarith
    have hmy : dist m y < r := by
      have hsub : m - y = (1 / 2 : ℝ) • (x - y) := by dsimp only [m]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
      linarith
    exact Set.disjoint_left.mp hdisj (Metric.mem_ball.mpr hmx) (Metric.mem_ball.mpr hmy)
  · intro hle
    rw [Set.disjoint_left]
    intro z hzx hzy
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at htri
    linarith [Metric.mem_ball.mp hzx, Metric.mem_ball.mp hzy]

/-- Equivalence between `IsDiskPackingInRectangle` and geometric packing of closed disks inside
`[0, W] × [0, H]` with pairwise disjoint open interiors. -/
theorem isDiskPackingInRectangle_iff_ball {W H r : ℝ} {ι : Type*}
    {c : ι → EuclideanSpace ℝ (Fin 2)} :
    IsDiskPackingInRectangle W H r c ↔
      0 ≤ W ∧ 0 ≤ H ∧ 0 < r ∧
        (∀ i, Metric.closedBall (c i) r ⊆
          {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ z 0 ≤ W ∧ 0 ≤ z 1 ∧ z 1 ≤ H}) ∧
        Pairwise fun i j ↦ Disjoint (Metric.ball (c i) r) (Metric.ball (c j) r) := by
  rw [isDiskPackingInRectangle_iff]
  constructor
  · rintro ⟨hW, hH, hr, hbox, hsep⟩
    refine ⟨hW, hH, hr, fun i ↦ (closedBall_subset_rect_iff hr.le).mpr (hbox i), ?_⟩
    intro i j hij
    exact disjoint_ball_iff_two_mul_le.mpr (hsep i j hij)
  · rintro ⟨hW, hH, hr, hball, hdisj⟩
    refine ⟨hW, hH, hr, fun i ↦ (closedBall_subset_rect_iff hr.le).mp (hball i), ?_⟩
    intro i j hij
    exact disjoint_ball_iff_two_mul_le.mp (hdisj hij)

end RectanglePackingDef

/-! ### Nine-tile reflection and rectangle counting for 1-separated sets -/

section RectangleSeparatedCount

private def reflect1D (L : ℝ) (k : Fin 3) (t : ℝ) : ℝ :=
  match k with
  | 0 => -t
  | 1 => t
  | 2 => 2 * L - t

private lemma abs_reflect1D_sub_self (L : ℝ) (k : Fin 3) (t₁ t₂ : ℝ) :
    |reflect1D L k t₁ - reflect1D L k t₂| = |t₁ - t₂| := by
  fin_cases k
  · simp only [reflect1D]
    rw [show -t₁ - -t₂ = -(t₁ - t₂) by ring, abs_neg]
  · simp [reflect1D]
  · simp only [reflect1D]
    rw [show (2 * L - t₁) - (2 * L - t₂) = -(t₁ - t₂) by ring, abs_neg]

private lemma one_le_abs_reflect1D_sub_of_ne {L t₁ t₂ : ℝ} (hL : 1 ≤ L)
    (ht₁ : 1 / 2 ≤ t₁ ∧ t₁ ≤ L - 1 / 2) (ht₂ : 1 / 2 ≤ t₂ ∧ t₂ ≤ L - 1 / 2)
    {k₁ k₂ : Fin 3} (hne : k₁ ≠ k₂) :
    1 ≤ |reflect1D L k₁ t₁ - reflect1D L k₂ t₂| := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp only [reflect1D]
  · exact absurd rfl hne
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · exact absurd rfl hne
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · exact absurd rfl hne

private def tileReflect (W H : ℝ) (p : Fin 3 × Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![reflect1D W p.1 (x 0), reflect1D H p.2 (x 1)]

private lemma tileReflect_center (W H : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tileReflect W H (1, 1) x = x := by
  ext i
  fin_cases i <;> rfl

private lemma dist_tileReflect_self (W H : ℝ) (p : Fin 3 × Fin 3)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (tileReflect W H p x) (tileReflect W H p y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_fin_two, dist_sq_fin_two]
  simp only [tileReflect, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← sq_abs (reflect1D W p.1 (x 0) - reflect1D W p.1 (y 0)),
    ← sq_abs (reflect1D H p.2 (x 1) - reflect1D H p.2 (y 1)),
    abs_reflect1D_sub_self, abs_reflect1D_sub_self, sq_abs, sq_abs]

private lemma one_le_dist_tileReflect_of_ne {W H : ℝ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : 1 / 2 ≤ x 0 ∧ x 0 ≤ W - 1 / 2 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ H - 1 / 2)
    (hy : 1 / 2 ≤ y 0 ∧ y 0 ≤ W - 1 / 2 ∧ 1 / 2 ≤ y 1 ∧ y 1 ≤ H - 1 / 2)
    {p q : Fin 3 × Fin 3} (hne : p ≠ q) :
    1 ≤ dist (tileReflect W H p x) (tileReflect W H q y) := by
  have hcoord : ∀ k : Fin 2,
      |(tileReflect W H p x - tileReflect W H q y) k| ≤
        dist (tileReflect W H p x) (tileReflect W H q y) := fun k ↦ by
    simpa [dist_eq_norm, Real.norm_eq_abs] using
      PiLp.norm_apply_le (tileReflect W H p x - tileReflect W H q y) k
  by_cases hp1 : p.1 = q.1
  · have hp2 : p.2 ≠ q.2 := fun h ↦ hne (Prod.ext hp1 h)
    refine le_trans ?_ (hcoord 1)
    simpa [tileReflect] using
      one_le_abs_reflect1D_sub_of_ne hH ⟨hx.2.2.1, hx.2.2.2⟩ ⟨hy.2.2.1, hy.2.2.2⟩ hp2
  · refine le_trans ?_ (hcoord 0)
    simpa [tileReflect] using
      one_le_abs_reflect1D_sub_of_ne hW ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ hp1

private lemma truncatedVoronoiCell_reflected_subset_rect {W H : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hbox : ∀ x ∈ X, 1 / 2 ≤ x 0 ∧ x 0 ≤ W - 1 / 2 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ H - 1 / 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ X) :
    truncatedVoronoiCell (⋃ p : Fin 3 × Fin 3, tileReflect W H p '' X) x ⊆
      {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ z 0 ≤ W ∧ 0 ≤ z 1 ∧ z 1 ≤ H} := by
  let Xtilde : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ p : Fin 3 × Fin 3, tileReflect W H p '' X
  intro z hz
  have hvor : ∀ y ∈ Xtilde, y ≠ x → dist z x < dist z y := (mem_truncatedVoronoiCell_iff.mp hz).2
  obtain ⟨hx0l, hx0u, hx1l, hx1u⟩ := hbox x hx
  have hmem : ∀ p : Fin 3 × Fin 3, tileReflect W H p x ∈ Xtilde := fun p ↦
    Set.mem_iUnion.mpr ⟨p, x, hx, rfl⟩
  have hz0l : 0 ≤ z 0 := by
    let y := tileReflect W H (0, 1) x
    have hy_ne : y ≠ x := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp only [y, tileReflect, reflect1D, Matrix.cons_val_zero] at h0
      linarith
    have hsq : dist z x ^ 2 < dist z y ^ 2 := by
      have hlt := hvor y (hmem (0, 1)) hy_ne
      gcongr
    rw [dist_sq_fin_two, dist_sq_fin_two] at hsq
    simp only [y, tileReflect, reflect1D, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    have hprod : 0 < 4 * x 0 * z 0 := by linarith
    have hx0_pos : 0 < x 0 := by linarith
    nlinarith
  have hz0u : z 0 ≤ W := by
    let y := tileReflect W H (2, 1) x
    have hy_ne : y ≠ x := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp only [y, tileReflect, reflect1D, Matrix.cons_val_zero] at h0
      linarith
    have hsq : dist z x ^ 2 < dist z y ^ 2 := by
      have hlt := hvor y (hmem (2, 1)) hy_ne
      gcongr
    rw [dist_sq_fin_two, dist_sq_fin_two] at hsq
    simp only [y, tileReflect, reflect1D, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    have hprod : 0 < 4 * (W - x 0) * (W - z 0) := by linarith
    have hWx_pos : 0 < W - x 0 := by linarith
    nlinarith
  have hz1l : 0 ≤ z 1 := by
    let y := tileReflect W H (1, 0) x
    have hy_ne : y ≠ x := fun h ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp only [y, tileReflect, reflect1D, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      linarith
    have hsq : dist z x ^ 2 < dist z y ^ 2 := by
      have hlt := hvor y (hmem (1, 0)) hy_ne
      gcongr
    rw [dist_sq_fin_two, dist_sq_fin_two] at hsq
    simp only [y, tileReflect, reflect1D, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    have hprod : 0 < 4 * x 1 * z 1 := by linarith
    have hx1_pos : 0 < x 1 := by linarith
    nlinarith
  have hz1u : z 1 ≤ H := by
    let y := tileReflect W H (1, 2) x
    have hy_ne : y ≠ x := fun h ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp only [y, tileReflect, reflect1D, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      linarith
    have hsq : dist z x ^ 2 < dist z y ^ 2 := by
      have hlt := hvor y (hmem (1, 2)) hy_ne
      gcongr
    rw [dist_sq_fin_two, dist_sq_fin_two] at hsq
    simp only [y, tileReflect, reflect1D, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    have hprod : 0 < 4 * (H - x 1) * (H - z 1) := by linarith
    have hHx_pos : 0 < H - x 1 := by linarith
    nlinarith
  exact ⟨hz0l, hz0u, hz1l, hz1u⟩

private lemma volume_real_rect {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) :
    MeasureTheory.volume.real
        {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ z 0 ≤ W ∧ 0 ≤ z 1 ∧ z 1 ≤ H} = W * H := by
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ z 0 ≤ W ∧ 0 ≤ z 1 ∧ z 1 ≤ H}
  let sides : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Icc 0 W else Set.Icc 0 H
  have hpre : MeasurableEquiv.toLp 2 (Fin 2 → ℝ) ⁻¹' R = Set.univ.pi sides := by
    ext v
    simp only [R, Set.mem_preimage, MeasurableEquiv.coe_toLp, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, true_implies]
    constructor
    · intro ⟨h00, h01, h10, h11⟩ i
      fin_cases i
      · exact ⟨h00, h01⟩
      · exact ⟨h10, h11⟩
    · intro h
      exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩
  have hmeas_pi : MeasurableSet (Set.univ.pi sides) :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
  have hmeas_R : MeasurableSet R := by
    rw [← (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableSet_preimage, hpre]
    exact hmeas_pi
  have hvol : volume R = ENNReal.ofReal (W * H) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hmeas_R.nullMeasurableSet]
    change volume (MeasurableEquiv.toLp 2 (Fin 2 → ℝ) ⁻¹' R) = _
    rw [hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_two]
    simp only [sides, ↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul hW]
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal (mul_nonneg hW hH)]

/-- **Thue's rectangle point-counting bound**: any finite `1`-separated subset `X` of the inset
rectangle `[1/2, W - 1/2] × [1/2, H - 1/2]` (`W ≥ 1`, `H ≥ 1`) satisfies
`X.ncard ≤ (2 / √3) * (W * H)`. -/
theorem ncard_le_of_isSeparated_subset_rectangle (W H : ℝ) (hW : 1 ≤ W) (hH : 1 ≤ H)
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    (hbox : ∀ x ∈ X, 1 / 2 ≤ x 0 ∧ x 0 ≤ W - 1 / 2 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ H - 1 / 2)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) :
    (X.ncard : ℝ) ≤ (2 / Real.sqrt 3) * (W * H) := by
  let Xtilde : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ p : Fin 3 × Fin 3, tileReflect W H p '' X
  have hXtilde_fin : Xtilde.Finite := Set.finite_iUnion fun p ↦ hX.image (tileReflect W H p)
  have hX_sub : X ⊆ Xtilde := fun x hx ↦
    Set.mem_iUnion.mpr ⟨(1, 1), x, hx, tileReflect_center W H x⟩
  have hXtilde_sep : ∀ a ∈ Xtilde, ∀ b ∈ Xtilde, a ≠ b → 1 ≤ dist a b := by
    rintro a ha b hb hab
    rcases Set.mem_iUnion.mp ha with ⟨p, x, hx, rfl⟩
    rcases Set.mem_iUnion.mp hb with ⟨q, y, hy, rfl⟩
    by_cases hpq : p = q
    · subst hpq
      rw [dist_tileReflect_self]
      exact hsep x hx y hy fun hxy ↦ hab (congrArg (tileReflect W H p) hxy)
    · exact one_le_dist_tileReflect_of_ne hW hH (hbox x hx) (hbox y hy) hpq
  let Rect : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | 0 ≤ z 0 ∧ z 0 ≤ W ∧ 0 ≤ z 1 ∧ z 1 ≤ H}
  have hsub : (⋃ x ∈ hX.toFinset, truncatedVoronoiCell Xtilde x) ⊆ Rect := by
    intro z hz
    simp only [Set.mem_iUnion, hX.mem_toFinset, exists_prop] at hz
    rcases hz with ⟨x, hx, hzx⟩
    exact truncatedVoronoiCell_reflected_subset_rect hbox hx hzx
  have hdisj : (hX.toFinset : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      (truncatedVoronoiCell Xtilde) :=
    (pairwiseDisjoint_truncatedVoronoiCell Xtilde).subset (by simpa [hX.coe_toFinset] using hX_sub)
  have hmeas : ∀ x ∈ hX.toFinset, MeasurableSet (truncatedVoronoiCell Xtilde x) := fun x _ ↦
    (isOpen_truncatedVoronoiCell hXtilde_fin x).measurableSet
  have hsum_le : (∑ x ∈ hX.toFinset, volume (truncatedVoronoiCell Xtilde x)) ≤ volume Rect := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono hsub
  have hW0 : 0 ≤ W := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hRect_real : volume.real Rect = W * H := volume_real_rect hW0 hH0
  have hRect_fin : volume Rect ≠ ⊤ := by
    intro htop
    have h0 : volume.real Rect = 0 := by simp [MeasureTheory.measureReal_def, htop]
    nlinarith
  have hsum_real :
      ∑ x ∈ hX.toFinset, volume.real (truncatedVoronoiCell Xtilde x) ≤ volume.real Rect := by
    simp_rw [MeasureTheory.measureReal_def]
    rw [← ENNReal.toReal_sum fun x hx ↦ ne_top_of_le_ne_top hRect_fin
      (le_trans (Finset.single_le_sum (fun _ _ ↦ by positivity) hx) hsum_le)]
    exact ENNReal.toReal_mono hRect_fin hsum_le
  have hcard_mul : (X.ncard : ℝ) * (Real.sqrt 3 / 2) ≤ W * H := by
    calc (X.ncard : ℝ) * (Real.sqrt 3 / 2)
        = (hX.toFinset.card : ℝ) * (Real.sqrt 3 / 2) := by
          rw [← Set.ncard_coe_finset, hX.coe_toFinset]
      _ = ∑ _ ∈ hX.toFinset, (Real.sqrt 3 / 2) := by simp
      _ ≤ ∑ x ∈ hX.toFinset, volume.real (truncatedVoronoiCell Xtilde x) :=
        Finset.sum_le_sum fun x hx ↦
          measure_real_truncatedVoronoiCell_ge hXtilde_fin hXtilde_sep
            (hX_sub (hX.mem_toFinset.mp hx))
      _ ≤ volume.real Rect := hsum_real
      _ = W * H := hRect_real
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [← le_div_iff₀ (by positivity)] at hcard_mul
  calc (X.ncard : ℝ)
      ≤ (W * H) / (Real.sqrt 3 / 2) := hcard_mul
    _ = (2 / Real.sqrt 3) * (W * H) := by ring

end RectangleSeparatedCount

/-! ### Rectangle disk-packing density bounds and sharpness witnesses -/

section RectangleDensityBounds

/-- **Thue's squared-radius packing bound in a rectangle**: any finite family of `N` equal-radius
disks of radius `r` packed in `[0, W] × [0, H]` satisfies `N * r ^ 2 ≤ (1 / (2 * √3)) * (W * H)`. -/
theorem card_mul_sq_le_of_isDiskPackingInRectangle {ι : Type*} [Fintype ι] {W H r : ℝ}
    {c : ι → EuclideanSpace ℝ (Fin 2)} (hc : IsDiskPackingInRectangle W H r c) :
    (Fintype.card ι : ℝ) * r ^ 2 ≤ (1 / (2 * Real.sqrt 3)) * (W * H) := by
  have hinj : Function.Injective c := hc.inj_centers
  obtain ⟨hW0, hH0, hr, hbox, hsep⟩ := hc
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    obtain ⟨hi0l, hi0u, hi1l, hi1u⟩ := hbox i₀
    have h2rW : 2 * r ≤ W := by linarith
    have h2rH : 2 * r ≤ H := by linarith
    have h2r_pos : 0 < 2 * r := by linarith
    let W' : ℝ := W / (2 * r)
    let H' : ℝ := H / (2 * r)
    have hW' : 1 ≤ W' := (one_le_div h2r_pos).mpr h2rW
    have hH' : 1 ≤ H' := (one_le_div h2r_pos).mpr h2rH
    let s : ℝ := 1 / (2 * r)
    have hs_pos : 0 < s := by positivity
    let f : ι → EuclideanSpace ℝ (Fin 2) := fun i ↦ s • c i
    have hf_inj : Function.Injective f := fun i j hij ↦
      hinj (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hs_pos.ne' hij)
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.range f
    have hX_fin : X.Finite := Set.finite_range f
    have hX_box :
        ∀ x ∈ X, 1 / 2 ≤ x 0 ∧ x 0 ≤ W' - 1 / 2 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ H' - 1 / 2 := by
      rintro x ⟨i, rfl⟩
      obtain ⟨h0l, h0u, h1l, h1u⟩ := hbox i
      have h0l' : 1 / 2 ≤ s * c i 0 := by
        rw [show (1 / 2 : ℝ) = s * r by dsimp only [s]; field_simp]
        exact mul_le_mul_of_nonneg_left h0l hs_pos.le
      have h0u' : s * c i 0 ≤ W' - 1 / 2 := by
        rw [show W' - 1 / 2 = s * (W - r) by dsimp only [W', s]; field_simp]
        exact mul_le_mul_of_nonneg_left h0u hs_pos.le
      have h1l' : 1 / 2 ≤ s * c i 1 := by
        rw [show (1 / 2 : ℝ) = s * r by dsimp only [s]; field_simp]
        exact mul_le_mul_of_nonneg_left h1l hs_pos.le
      have h1u' : s * c i 1 ≤ H' - 1 / 2 := by
        rw [show H' - 1 / 2 = s * (H - r) by dsimp only [H', s]; field_simp]
        exact mul_le_mul_of_nonneg_left h1u hs_pos.le
      exact ⟨h0l', h0u', h1l', h1u'⟩
    have hX_sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y := by
      rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hij
      have hij' : i ≠ j := fun h ↦ hij (congrArg f h)
      have hd : 2 * r ≤ dist (c i) (c j) := hsep i j hij'
      have hdist : dist (f i) (f j) = s * dist (c i) (c j) := by
        dsimp only [f]
        rw [dist_smul₀, Real.norm_of_nonneg hs_pos.le]
      rw [hdist, show (1 : ℝ) = s * (2 * r) by dsimp only [s]; field_simp]
      exact mul_le_mul_of_nonneg_left hd hs_pos.le
    have hncard : (X.ncard : ℝ) ≤ (2 / Real.sqrt 3) * (W' * H') :=
      ncard_le_of_isSeparated_subset_rectangle W' H' hW' hH' hX_fin hX_box hX_sep
    have hcard_eq : X.ncard = Fintype.card ι := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card]
    rw [hcard_eq] at hncard
    have hmul : (Fintype.card ι : ℝ) * r ^ 2 ≤ (2 / Real.sqrt 3) * (W' * H') * r ^ 2 :=
      mul_le_mul_of_nonneg_right hncard (sq_nonneg r)
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hr_ne : r ≠ 0 := hr.ne'
    have hrhs : (2 / Real.sqrt 3) * (W' * H') * r ^ 2 = (1 / (2 * Real.sqrt 3)) * (W * H) := by
      dsimp only [W', H']
      field_simp
    exact hmul.trans_eq hrhs
  · rw [not_nonempty_iff] at hne
    simp only [Fintype.card_eq_zero, CharP.cast_eq_zero, zero_mul]
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity

/-- **Thue's area density bound in a rectangle**: any finite family of `N` equal-radius disks of
radius `r` packed in `[0, W] × [0, H]` has total disk area `N * (π * r ^ 2)` at most
`(π / (2 * √3)) * (W * H)`. -/
theorem card_mul_area_le_of_isDiskPackingInRectangle {ι : Type*} [Fintype ι] {W H r : ℝ}
    {c : ι → EuclideanSpace ℝ (Fin 2)} (hc : IsDiskPackingInRectangle W H r c) :
    (Fintype.card ι : ℝ) * (Real.pi * r ^ 2) ≤ (Real.pi / (2 * Real.sqrt 3)) * (W * H) := by
  have hsq := card_mul_sq_le_of_isDiskPackingInRectangle hc
  have hmul := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
  calc (Fintype.card ι : ℝ) * (Real.pi * r ^ 2)
      = Real.pi * ((Fintype.card ι : ℝ) * r ^ 2) := by ring
    _ ≤ Real.pi * ((1 / (2 * Real.sqrt 3)) * (W * H)) := hmul
    _ = (Real.pi / (2 * Real.sqrt 3)) * (W * H) := by ring

private def fourUnitCenters (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => WithLp.toLp 2 ![1, 1]
  | 1 => WithLp.toLp 2 ![3, 1]
  | 2 => WithLp.toLp 2 ![1, 3]
  | 3 => WithLp.toLp 2 ![3, 3]

/-- Non-vacuity witness: four unit disks (`r = 1`) admit a packing in `[0, 4] × [0, 4]`. -/
theorem exists_isDiskPackingInRectangle_four_unit :
    ∃ c : Fin 4 → EuclideanSpace ℝ (Fin 2), IsDiskPackingInRectangle 4 4 1 c := by
  refine ⟨fourUnitCenters, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [fourUnitCenters] <;> norm_num
  · intro i j hij
    rw [← sq_le_sq₀ (by norm_num) dist_nonneg, dist_sq_fin_two]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [fourUnitCenters]; norm_num
    · simp [fourUnitCenters]; norm_num
    · simp [fourUnitCenters]; norm_num
    · simp [fourUnitCenters]; norm_num
    · exact absurd rfl hij
    · simp [fourUnitCenters]; norm_num
    · simp [fourUnitCenters]; norm_num
    · simp [fourUnitCenters]; norm_num
    · simp [fourUnitCenters]; norm_num
    · exact absurd rfl hij
    · simp [fourUnitCenters]; norm_num
    · simp [fourUnitCenters]; norm_num
    · simp [fourUnitCenters]; norm_num
    · simp [fourUnitCenters]; norm_num
    · exact absurd rfl hij

/-- Sharpness counterexample: no five unit disks (`r = 1`) can pack in `[0, 4] × [0, 4]`, since
Thue's rectangle density bound forces `5 ≤ 8 / √3`, i.e. `75 ≤ 64`. -/
theorem not_isDiskPackingInRectangle_five_unit :
    ¬ ∃ c : Fin 5 → EuclideanSpace ℝ (Fin 2), IsDiskPackingInRectangle 4 4 1 c := by
  rintro ⟨c, hc⟩
  have hle := card_mul_sq_le_of_isDiskPackingInRectangle hc
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_pow, mul_one] at hle
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : 5 * Real.sqrt 3 ≤ 8 := by
    rw [show (1 / (2 * Real.sqrt 3)) * (4 * 4) = 8 / Real.sqrt 3 by ring,
      le_div_iff₀ hsqrt_pos] at hle
    exact hle
  have hsq : (5 * Real.sqrt 3) ^ 2 ≤ 8 ^ 2 := by gcongr
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end RectangleDensityBounds

end EuclideanGeometry
