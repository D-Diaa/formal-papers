module

public import PaperLib.Analysis.PDE.DispersiveDivergence.PointwiseConvergence
public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Single-Scale Cantor Cube Trees, Frostman Measures, and Parabolic Rescaling

Nested multi-scale Cantor cube trees constructed from sequences of separated single-scale cube
families in $\mathbb{R}^n$, their canonical pushforward probability measures, an exact
$\alpha''$-Frostman measure criterion under uniform single-scale counting bounds and scale slack,
and parabolic rescaling with spatial translation in
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`, all proved under standard Lean axioms.

## Main declarations

* `PaperLib.DispersiveDivergence.closedInfCube`,
  `PaperLib.DispersiveDivergence.SingleScaleCubeFamily`,
  `PaperLib.DispersiveDivergence.cubeMap`: closed $\ell^\infty$ cubes, separated single-scale cube
  families in $[0, 1]^n$, and affine cube similarities.
* `PaperLib.DispersiveDivergence.levelRadius`, `PaperLib.DispersiveDivergence.levelSide`,
  `PaperLib.DispersiveDivergence.levelCenter`, `PaperLib.DispersiveDivergence.levelCorner`,
  `PaperLib.DispersiveDivergence.levelCube`, `PaperLib.DispersiveDivergence.levelUnion`,
  `PaperLib.DispersiveDivergence.cantorLimitSet`,
  `PaperLib.DispersiveDivergence.cantorCodingMap`:
  nested multi-scale Cantor cube tree, compact limit set, and continuous coding map.
* `PaperLib.DispersiveDivergence.cantorProductMeasure`,
  `PaperLib.DispersiveDivergence.cantorLimitMeasure`:
  canonical infinite-product uniform measure and its pushforward on $\mathbb{R}^n$.
* `PaperLib.DispersiveDivergence.isCompact_cantorLimitSet`,
  `PaperLib.DispersiveDivergence.isProbabilityMeasure_cantorLimitMeasure`,
  `PaperLib.DispersiveDivergence.cantorLimitMeasure_compl_cantorLimitSet`,
  `PaperLib.DispersiveDivergence.isFrostmanMeasure_cantorLimitMeasure`:
  compactness, full-support probability law, and exact $\alpha''$-Frostman bound.
* `PaperLib.DispersiveDivergence.exists_parabolicRescalePacket`:
  parabolic rescaling and spatial translation of Schrödinger frequency packets in
  `PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
* R. Lucà and K. M. Rogers, *Coherence on fractals versus pointwise convergence for the
  Schrödinger equation*, Comm. Math. Phys. **351** (2017), no. 1, 341–359,
  DOI `10.1007/s00220-016-2722-8`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

public section

noncomputable section

namespace PaperLib.DispersiveDivergence

/-! ### Closed $\ell^\infty$ cubes, single-scale families, and affine similarities -/

/-- Closed $\ell^\infty$ cube centered at `c` with half-side length `r`. -/
def closedInfCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i - c i| ≤ r}

/-- Unfolding lemma for `closedInfCube`. -/
theorem closedInfCube_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    closedInfCube c r = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i - c i| ≤ r} := by
  unfold closedInfCube; rfl

/-- Membership criterion for `closedInfCube`. -/
@[grind =]
theorem mem_closedInfCube_iff {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ closedInfCube c r ↔ ∀ i : Fin n, |x i - c i| ≤ r := Iff.rfl

/-- The center belongs to any closed $\ell^\infty$ cube of nonnegative radius. -/
theorem center_mem_closedInfCube {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    c ∈ closedInfCube c r := fun i ↦ by simp [hr]

/-- Monotonicity of `closedInfCube` in the radius. -/
theorem closedInfCube_mono {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedInfCube c r₁ ⊆ closedInfCube c r₂ := fun _ hx i ↦ (hx i).trans h

/-- Every closed $\ell^\infty$ cube is closed. -/
theorem isClosed_closedInfCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsClosed (closedInfCube c r) := by
  rw [show closedInfCube c r = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i - c i| ≤ r} by
    ext x; simp [mem_closedInfCube_iff]]
  exact isClosed_iInter fun i ↦
    isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).sub continuous_const).abs
      continuous_const

/-- Every closed Euclidean ball is contained in the closed $\ell^\infty$ cube of the same center
and radius. -/
theorem closedBall_subset_closedInfCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Metric.closedBall c r ⊆ closedInfCube c r := fun x hx i ↦ by
  rw [show |x i - c i| = ‖(x - c) i‖ by simp [Real.norm_eq_abs]]
  exact (PiLp.norm_apply_le (x - c) i).trans (by simpa [dist_eq_norm] using hx)

/-- Every closed $\ell^\infty$ cube of nonnegative radius $r$ is contained in the closed Euclidean
ball of radius $\sqrt{n}\, r$. -/
theorem closedInfCube_subset_closedBall {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) : closedInfCube c r ⊆ Metric.closedBall c (Real.sqrt n * r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖x - c‖ ^ 2 ≤ (Real.sqrt n * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ i : Fin n, ‖(x - c) i‖ ^ 2
        ≤ ∑ _i : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |(x - c) i| ≤ r := by simpa using hx i
          simpa [Real.norm_eq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg hr])
      _ = (n : ℝ) * r ^ 2 := by simp
  have hsr : 0 ≤ Real.sqrt n * r := mul_nonneg (Real.sqrt_nonneg _) hr
  nlinarith [norm_nonneg (x - c), sq_nonneg (‖x - c‖ - Real.sqrt n * r)]

/-- Every closed $\ell^\infty$ cube is compact. -/
theorem isCompact_closedInfCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsCompact (closedInfCube c r) := by
  by_cases hr : 0 ≤ r
  · exact (isCompact_closedBall c (Real.sqrt n * r)).of_isClosed_subset
      (isClosed_closedInfCube c r) (closedInfCube_subset_closedBall c hr)
  · by_cases hn : n = 0
    · subst hn
      exact (isCompact_closedBall c 0).of_isClosed_subset (isClosed_closedInfCube c r)
        fun x _ ↦ by simp [Subsingleton.elim x c]
    · have hempty : closedInfCube c r = ∅ := by
        ext x; simp only [mem_closedInfCube_iff, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, by linarith [abs_nonneg (x ⟨0, Nat.pos_of_ne_zero hn⟩ -
          c ⟨0, Nat.pos_of_ne_zero hn⟩)]⟩
      rw [hempty]; exact isCompact_empty

/-- Two closed $\ell^\infty$ cubes whose centers differ by strictly more than the sum of their
radii in some coordinate are disjoint. -/
theorem closedInfCube_disjoint_of_sep {n : ℕ} {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (h : ∃ i : Fin n, r₁ + r₂ < |c₁ i - c₂ i|) :
    Disjoint (closedInfCube c₁ r₁) (closedInfCube c₂ r₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases h with ⟨i, hi⟩
  have htri : |c₁ i - c₂ i| ≤ |c₁ i - x i| + |x i - c₂ i| := abs_sub_le _ _ _
  rw [abs_sub_comm (c₁ i) (x i)] at htri
  linarith [hx₁ i, hx₂ i]

/-- Lebesgue volume of a closed $\ell^\infty$ cube of nonnegative half-side length $r$. -/
theorem volume_closedInfCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedInfCube c r) = ENNReal.ofReal ((2 * r) ^ n) := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  let box : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Set.Icc (c i - r) (c i + r)
  have hpre : closedInfCube c r = e ⁻¹' box := by
    ext x
    simp only [mem_closedInfCube_iff, mem_preimage, box, Set.mem_univ_pi, Set.mem_Icc, e,
      MeasurableEquiv.coe_toLp_symm]
    refine forall_congr' fun i ↦ ?_
    rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) box = ENNReal.ofReal ((2 * r) ^ n)
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, show ∀ i : Fin n, c i + r - (c i - r) = 2 * r by intro i; ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by linarith)]

/-- A separated single-scale family of closed $\ell^\infty$ cubes inside $[0, 1]^n$. -/
structure SingleScaleCubeFamily (n : ℕ) where
  /-- Number of cubes in the family. -/
  card : ℕ
  /-- The family is nonempty. -/
  card_pos : 0 < card
  /-- Cube centers indexed by `Fin card`. -/
  center : Fin card → EuclideanSpace ℝ (Fin n)
  /-- Common $\ell^\infty$ half-side length of the cubes. -/
  radius : ℝ
  /-- Positivity of the cube half-side length. -/
  radius_pos : 0 < radius
  /-- Upper bound ensuring strong contraction at each scale. -/
  radius_le : radius ≤ 1 / 8
  /-- Every cube is contained in the unit cube $[0, 1]^n$. -/
  subset_unit : ∀ j, closedInfCube (center j) radius ⊆
    {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}
  /-- Distinct cube centers are separated in $\ell^\infty$ by at least $3$ times the radius. -/
  separated : ∀ j₁ j₂, j₁ ≠ j₂ → ∃ i : Fin n, 3 * radius ≤ |center j₁ i - center j₂ i|

/-- Affine similarity mapping $[0, 1]^n$ bijectively onto `closedInfCube c r`. -/
def cubeMap {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  c + WithLp.toLp 2 (fun i : Fin n ↦ r * (2 * x i - 1))

/-- Unfolding lemma for `cubeMap`. -/
theorem cubeMap_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    cubeMap c r = fun x ↦ c + WithLp.toLp 2 (fun i : Fin n ↦ r * (2 * x i - 1)) := by
  unfold cubeMap; rfl

/-- Coordinate evaluation of `cubeMap`. -/
@[grind =]
theorem cubeMap_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cubeMap c r x i = c i + r * (2 * x i - 1) := by
  unfold cubeMap; rfl

private def cubeMapInv {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ ((y i - c i) / r + 1) / 2)

private lemma cubeMap_cubeMapInv {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) : cubeMap c r (cubeMapInv c r y) = y := by
  ext i; simp only [cubeMap_apply, cubeMapInv]; field_simp [hr]; ring

/-- Coordinatewise difference scaling of `cubeMap`. -/
theorem cubeMap_sub {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cubeMap c r x i - cubeMap c r y i = (2 * r) * (x i - y i) := by
  simp only [cubeMap_apply]; ring

/-- Composition law for affine cube similarities. -/
theorem cubeMap_comp {n : ℕ} (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cubeMap c₁ r₁ (cubeMap c₂ r₂ x) = cubeMap (cubeMap c₁ r₁ c₂) (2 * r₁ * r₂) x := by
  ext i; simp only [cubeMap_apply]; ring

/-- Image of the unit cube $[0, 1]^n$ under `cubeMap c r`. -/
theorem cubeMap_image_unitCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    cubeMap c r '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} =
      closedInfCube c r := by
  have hmem : ∀ x : EuclideanSpace ℝ (Fin n),
      cubeMap c r x ∈ closedInfCube c r ↔ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    simp only [mem_closedInfCube_iff, cubeMap_apply, add_sub_cancel_left, abs_mul,
      abs_of_pos hr, Set.mem_Icc]
    refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : |2 * x i - 1| ≤ 1 := by nlinarith
      rw [abs_le] at h1; constructor <;> linarith
    · have h1 : |2 * x i - 1| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      nlinarith
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hmem x).mpr hx, fun hy ↦
    ⟨cubeMapInv c r y, (hmem _).mp (by rwa [cubeMap_cubeMapInv c hr.ne']),
      cubeMap_cubeMapInv c hr.ne' y⟩⟩

/-- Image of a closed $\ell^\infty$ cube under `cubeMap c r`. -/
theorem cubeMap_image_closedInfCube {n : ℕ} (c z : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) (ρ : ℝ) :
    cubeMap c r '' closedInfCube z ρ = closedInfCube (cubeMap c r z) (2 * r * ρ) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ i ↦ ?_, fun hy ↦ ⟨cubeMapInv c r y, fun i ↦ ?_,
    cubeMap_cubeMapInv c hr.ne' y⟩⟩
  · subst hxy; rw [cubeMap_sub, abs_mul, abs_of_pos (by linarith : 0 < 2 * r)]
    exact mul_le_mul_of_nonneg_left (hx i) (by linarith)
  · have hi := hy i
    rw [← cubeMap_cubeMapInv c hr.ne' y, cubeMap_sub, abs_mul,
      abs_of_pos (by linarith : 0 < 2 * r)] at hi
    nlinarith

private lemma closedInfCube_inter_nonempty_cubeMap_iff {n : ℕ} (c z x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) (ρ R : ℝ) :
    (closedInfCube (cubeMap c r z) (2 * r * ρ) ∩ closedInfCube x R).Nonempty ↔
      (closedInfCube z ρ ∩ closedInfCube (cubeMapInv c r x) (R / (2 * r))).Nonempty := by
  have h2r : 0 < 2 * r := by linarith
  constructor
  · rintro ⟨y, hy₁, hy₂⟩
    refine ⟨cubeMapInv c r y, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := hy₁ i
      rw [← cubeMap_cubeMapInv c hr.ne' y, cubeMap_sub, abs_mul, abs_of_pos h2r] at hi
      nlinarith
    · have hi := hy₂ i
      rw [← cubeMap_cubeMapInv c hr.ne' y, ← cubeMap_cubeMapInv c hr.ne' x,
        cubeMap_sub, abs_mul, abs_of_pos h2r] at hi
      exact (le_div_iff₀' h2r).mpr hi
  · rintro ⟨u, hu₁, hu₂⟩
    refine ⟨cubeMap c r u, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [cubeMap_sub, abs_mul, abs_of_pos h2r]; exact mul_le_mul_of_nonneg_left (hu₁ i) h2r.le
    · rw [← cubeMap_cubeMapInv c hr.ne' x, cubeMap_sub, abs_mul, abs_of_pos h2r]
      exact (le_div_iff₀' h2r).mp (hu₂ i)

/-! ### Nested multi-scale Cantor cube tree -/

/-- Half-side length of level-$k$ cubes in the nested Cantor tree generated by `F`. -/
def levelRadius {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => 2 * levelRadius F k * (F k).radius

/-- Base case of `levelRadius`. -/
@[simp, grind =]
theorem levelRadius_zero {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    levelRadius F 0 = 1 / 2 := by unfold levelRadius; rfl

/-- Recursive step of `levelRadius`. -/
@[simp, grind =]
theorem levelRadius_succ {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    levelRadius F (k + 1) = 2 * levelRadius F k * (F k).radius := by conv_lhs => unfold levelRadius

/-- Every level radius is strictly positive. -/
theorem levelRadius_pos {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    0 < levelRadius F k := by
  induction k with
  | zero => rw [levelRadius_zero]; norm_num
  | succ k ih => rw [levelRadius_succ]; exact mul_pos (mul_pos two_pos ih) (F k).radius_pos

private lemma levelRadius_succ_le_quarter {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    levelRadius F (k + 1) ≤ (1 / 4 : ℝ) * levelRadius F k := by
  rw [levelRadius_succ]; nlinarith [levelRadius_pos F k, (F k).radius_le]

private lemma levelRadius_le_quarter_pow {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    levelRadius F k ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
  induction k with
  | zero => rw [levelRadius_zero]; norm_num
  | succ k ih =>
    calc levelRadius F (k + 1) ≤ (1 / 4 : ℝ) * levelRadius F k := levelRadius_succ_le_quarter F k
      _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by ring

/-- The level radii converge to $0$ as $k \to \infty$. -/
theorem tendsto_levelRadius {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    Tendsto (levelRadius F) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (levelRadius_pos F k).le) (levelRadius_le_quarter_pow F) ?_
  have hq : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hq.const_mul (1 / 2 : ℝ)

/-- Full side length $2 \cdot \mathrm{levelRadius}\, F\, k$ of level-$k$ cubes. -/
def levelSide {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) : ℝ := 2 * levelRadius F k

/-- Unfolding lemma for `levelSide`. -/
theorem levelSide_def {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    levelSide F k = 2 * levelRadius F k := by unfold levelSide; rfl

/-- Level-$0$ side length is $1$. -/
@[simp, grind =]
theorem levelSide_zero {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) : levelSide F 0 = 1 := by
  rw [levelSide_def, levelRadius_zero]; norm_num

/-- Recursive step of `levelSide`. -/
@[simp, grind =]
theorem levelSide_succ {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    levelSide F (k + 1) = levelSide F k * (2 * (F k).radius) := by
  rw [levelSide_def, levelSide_def, levelRadius_succ]; ring

/-- Every level side length is strictly positive. -/
theorem levelSide_pos {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) : 0 < levelSide F k := by
  rw [levelSide_def]; linarith [levelRadius_pos F k]

/-- Product representation of `levelSide`. -/
theorem levelSide_eq_prod {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    levelSide F k = ∏ j : Fin k, (2 * (F j).radius) := by
  induction k with
  | zero => simp
  | succ k ih => rw [levelSide_succ, Fin.prod_univ_castSucc, ih]; rfl

/-- Center of the level-$k$ cube indexed by a finite word `w`. -/
def levelCenter {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    (k : ℕ) → ((j : Fin k) → Fin (F j).card) → EuclideanSpace ℝ (Fin n)
  | 0, _ => WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  | k + 1, w =>
    cubeMap (levelCenter F k (fun j ↦ w j.castSucc)) (levelRadius F k)
      ((F k).center (w (Fin.last k)))

/-- Base case of `levelCenter`. -/
@[simp, grind =]
theorem levelCenter_zero {n : ℕ} (F : ℕ → SingleScaleCubeFamily n)
    (w : (j : Fin 0) → Fin (F j).card) :
    levelCenter F 0 w = WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)) := by unfold levelCenter; rfl

/-- Recursive step of `levelCenter`. -/
@[simp, grind =]
theorem levelCenter_succ {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin (k + 1)) → Fin (F j).card) :
    levelCenter F (k + 1) w =
      cubeMap (levelCenter F k (fun j ↦ w j.castSucc)) (levelRadius F k)
        ((F k).center (w (Fin.last k))) := by conv_lhs => unfold levelCenter

/-- Lower-left corner of the level-$k$ cube indexed by `w`. -/
def levelCorner {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin k) → Fin (F j).card) : EuclideanSpace ℝ (Fin n) :=
  levelCenter F k w - levelRadius F k • WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Unfolding lemma for `levelCorner`. -/
theorem levelCorner_def {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin k) → Fin (F j).card) :
    levelCorner F k w = levelCenter F k w - levelRadius F k • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
  unfold levelCorner; rfl

/-- Level-$0$ lower-left corner is $0$. -/
@[simp, grind =]
theorem levelCorner_zero {n : ℕ} (F : ℕ → SingleScaleCubeFamily n)
    (w : (j : Fin 0) → Fin (F j).card) : levelCorner F 0 w = 0 := by
  ext i; simp [levelCorner_def]

/-- Closed $\ell^\infty$ cube at level $k$ indexed by a finite word `w`. -/
def levelCube {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin k) → Fin (F j).card) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedInfCube (levelCenter F k w) (levelRadius F k)

/-- Unfolding lemma for `levelCube`. -/
theorem levelCube_def {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin k) → Fin (F j).card) :
    levelCube F k w = closedInfCube (levelCenter F k w) (levelRadius F k) := by
  unfold levelCube; rfl

/-- Membership criterion for `levelCube`. -/
@[grind =]
theorem mem_levelCube_iff {n : ℕ} {F : ℕ → SingleScaleCubeFamily n} {k : ℕ}
    {w : (j : Fin k) → Fin (F j).card} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ levelCube F k w ↔ ∀ i : Fin n, |x i - levelCenter F k w i| ≤ levelRadius F k := Iff.rfl

/-- Corner-and-side parametrization of a level-$k$ cube. -/
theorem levelCube_eq_corner_add_side {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin k) → Fin (F j).card) :
    levelCube F k w =
      {x | ∃ y : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          x = levelCorner F k w + levelSide F k • y} := by
  rw [levelCube_def, ← cubeMap_image_unitCube (levelCenter F k w) (levelRadius_pos F k)]
  ext x
  simp only [mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  have hmap : cubeMap (levelCenter F k w) (levelRadius F k) y =
      levelCorner F k w + levelSide F k • y := by
    ext i
    simp only [cubeMap_apply, levelCorner_def, levelSide_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hmap, eq_comm]

/-- A child level-$(k+1)$ cube is contained in its parent level-$k$ cube. -/
theorem levelCube_succ_subset {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin (k + 1)) → Fin (F j).card) :
    levelCube F (k + 1) w ⊆ levelCube F k (fun j ↦ w j.castSucc) := by
  rw [levelCube_def, levelCube_def, levelCenter_succ, levelRadius_succ,
    ← cubeMap_image_closedInfCube (levelCenter F k (fun j ↦ w j.castSucc))
      ((F k).center (w (Fin.last k))) (levelRadius_pos F k) (F k).radius,
    ← cubeMap_image_unitCube (levelCenter F k (fun j ↦ w j.castSucc)) (levelRadius_pos F k)]
  exact Set.image_mono ((F k).subset_unit (w (Fin.last k)))

private def extendWord {n : ℕ} {F : ℕ → SingleScaleCubeFamily n} {k : ℕ}
    (w : (j : Fin k) → Fin (F j).card) (d : Fin (F k).card) :
    (j : Fin (k + 1)) → Fin (F j).card :=
  fun j ↦ if h : j.1 < k then w ⟨j.1, h⟩ else
    cast (congrArg (fun m ↦ Fin (F m).card) (Nat.eq_of_lt_succ_of_not_lt j.2 h).symm) d

private lemma levelCube_subset_of_le {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) {k m : ℕ}
    (hkm : k ≤ m) (w : (j : Fin m) → Fin (F j).card) :
    levelCube F m w ⊆ levelCube F k (fun j ↦ w ⟨j.1, lt_of_lt_of_le j.2 hkm⟩) := by
  induction m with
  | zero => cases Nat.eq_zero_of_le_zero hkm; rfl
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; rfl
    · exact (levelCube_succ_subset F m w).trans
        (ih (Nat.le_of_lt_succ (lt_of_le_of_ne hkm h)) (fun j ↦ w j.castSucc))

private lemma levelCenter_separated {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) {k : ℕ}
    {w₁ w₂ : (j : Fin k) → Fin (F j).card} (hne : w₁ ≠ w₂) :
    ∃ i : Fin n, 3 * levelRadius F k ≤ |levelCenter F k w₁ i - levelCenter F k w₂ i| := by
  induction k with
  | zero => exact (hne (funext fun j ↦ j.elim0)).elim
  | succ k ih =>
    let p₁ : (j : Fin k) → Fin (F j).card := fun j ↦ w₁ j.castSucc
    let p₂ : (j : Fin k) → Fin (F j).card := fun j ↦ w₂ j.castSucc
    by_cases hp : p₁ = p₂
    · have hlast : w₁ (Fin.last k) ≠ w₂ (Fin.last k) := fun hEq ↦
        hne (funext fun j ↦ Fin.lastCases hEq (fun j' ↦ congrFun hp j') j)
      rcases (F k).separated _ _ hlast with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [levelCenter_succ, levelCenter_succ, show (fun j : Fin k ↦ w₁ j.castSucc) =
        (fun j : Fin k ↦ w₂ j.castSucc) from hp, cubeMap_sub, abs_mul,
        abs_of_pos (by linarith [levelRadius_pos F k] : 0 < 2 * levelRadius F k),
        levelRadius_succ]
      nlinarith [levelRadius_pos F k]
    · rcases ih hp with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hc₁ := levelCube_succ_subset F k w₁
        (center_mem_closedInfCube (levelRadius_pos F (k + 1)).le) i
      have hc₂ := levelCube_succ_subset F k w₂
        (center_mem_closedInfCube (levelRadius_pos F (k + 1)).le) i
      have h1 := abs_sub_le (levelCenter F k p₁ i) (levelCenter F (k + 1) w₁ i)
        (levelCenter F k p₂ i)
      have h2 := abs_sub_le (levelCenter F (k + 1) w₁ i) (levelCenter F (k + 1) w₂ i)
        (levelCenter F k p₂ i)
      rw [abs_sub_comm (levelCenter F k p₁ i) (levelCenter F (k + 1) w₁ i)] at h1
      linarith [levelRadius_succ_le_quarter F k, levelRadius_pos F (k + 1)]

/-- Distinct level-$k$ cubes are pairwise disjoint. -/
theorem levelCube_disjoint {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) {k : ℕ}
    {w₁ w₂ : (j : Fin k) → Fin (F j).card} (hne : w₁ ≠ w₂) :
    Disjoint (levelCube F k w₁) (levelCube F k w₂) := by
  rcases levelCenter_separated F hne with ⟨i, hi⟩
  exact closedInfCube_disjoint_of_sep ⟨i, by linarith [levelRadius_pos F k]⟩

/-- Union of all level-$k$ cubes. -/
def levelUnion {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) := ⋃ w : (j : Fin k) → Fin (F j).card, levelCube F k w

/-- Unfolding lemma for `levelUnion`. -/
theorem levelUnion_def {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    levelUnion F k = ⋃ w : (j : Fin k) → Fin (F j).card, levelCube F k w := by
  unfold levelUnion; rfl

/-- Membership criterion for `levelUnion`. -/
@[grind =]
theorem mem_levelUnion_iff {n : ℕ} {F : ℕ → SingleScaleCubeFamily n} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ levelUnion F k ↔ ∃ w : (j : Fin k) → Fin (F j).card, x ∈ levelCube F k w := by
  simp [levelUnion_def]

/-- Nested Cantor limit set $\bigcap_k \bigcup_w Q_{k,w}$. -/
def cantorLimitSet {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    Set (EuclideanSpace ℝ (Fin n)) := ⋂ k : ℕ, levelUnion F k

/-- Unfolding lemma for `cantorLimitSet`. -/
theorem cantorLimitSet_def {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    cantorLimitSet F = ⋂ k : ℕ, levelUnion F k := by unfold cantorLimitSet; rfl

/-- Membership criterion for `cantorLimitSet`. -/
@[grind =]
theorem mem_cantorLimitSet_iff {n : ℕ} {F : ℕ → SingleScaleCubeFamily n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cantorLimitSet F ↔ ∀ k : ℕ, x ∈ levelUnion F k := by simp [cantorLimitSet_def]

/-- The Cantor limit set is closed. -/
theorem isClosed_cantorLimitSet {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    IsClosed (cantorLimitSet F) :=
  isClosed_iInter fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closedInfCube _ _

/-- The Cantor limit set is compact. -/
theorem isCompact_cantorLimitSet {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    IsCompact (cantorLimitSet F) := by
  let w0 : (j : Fin 0) → Fin (F j).card := fun j ↦ j.elim0
  refine (isCompact_closedInfCube (levelCenter F 0 w0) (levelRadius F 0)).of_isClosed_subset
    (isClosed_cantorLimitSet F) fun x hx ↦ ?_
  rcases mem_levelUnion_iff.mp (mem_cantorLimitSet_iff.mp hx 0) with ⟨w, hw⟩
  rwa [show w = w0 from funext fun j ↦ j.elim0] at hw

/-- Coding map sending an infinite address $\omega$ to the unique limit point of the nested
centers `levelCenter F k (fun j ↦ ω j)`. -/
def cantorCodingMap {n : ℕ} (F : ℕ → SingleScaleCubeFamily n)
    (ω : (k : ℕ) → Fin (F k).card) : EuclideanSpace ℝ (Fin n) :=
  limUnder atTop fun k ↦ levelCenter F k (fun j : Fin k ↦ ω j)

/-- Unfolding lemma for `cantorCodingMap`. -/
theorem cantorCodingMap_def {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    cantorCodingMap F = fun ω ↦ limUnder atTop fun k ↦ levelCenter F k (fun j : Fin k ↦ ω j) := by
  unfold cantorCodingMap; rfl

/-- The sequence of nested cube centers converges to `cantorCodingMap F ω`. -/
theorem tendsto_levelCenter_cantorCodingMap {n : ℕ} (F : ℕ → SingleScaleCubeFamily n)
    (ω : (k : ℕ) → Fin (F k).card) :
    Tendsto (fun k ↦ levelCenter F k (fun j : Fin k ↦ ω j)) atTop (𝓝 (cantorCodingMap F ω)) := by
  have hcauchy : CauchySeq fun k ↦ levelCenter F k (fun j : Fin k ↦ ω j) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun k ↦ 2 * (Real.sqrt n * levelRadius F k)) atTop (𝓝 0) := by
      simpa using ((tendsto_levelRadius F).const_mul (Real.sqrt n)).const_mul 2
    rcases Metric.tendsto_atTop.mp htend ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have hbk := Metric.mem_closedBall.mp <|
      closedInfCube_subset_closedBall _ (levelRadius_pos F N).le <|
      levelCube_subset_of_le F hk (fun j : Fin k ↦ ω j)
        (center_mem_closedInfCube (levelRadius_pos F k).le)
    have hbm := Metric.mem_closedBall.mp <|
      closedInfCube_subset_closedBall _ (levelRadius_pos F N).le <|
      levelCube_subset_of_le F hm (fun j : Fin m ↦ ω j)
        (center_mem_closedInfCube (levelRadius_pos F m).le)
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity [levelRadius_pos F N])] at h1
    have htri := dist_triangle (levelCenter F k (fun j : Fin k ↦ ω j))
      (levelCenter F N (fun j : Fin N ↦ ω j)) (levelCenter F m (fun j : Fin m ↦ ω j))
    rw [dist_comm (levelCenter F N _) (levelCenter F m _)] at htri
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  simpa [cantorCodingMap_def, hx.limUnder_eq] using hx

/-- For every level $k$, `cantorCodingMap F ω` lies in the level-$k$ cube indexed by the
length-$k$ prefix of `ω`. -/
theorem cantorCodingMap_mem_levelCube {n : ℕ} (F : ℕ → SingleScaleCubeFamily n)
    (ω : (k : ℕ) → Fin (F k).card) (k : ℕ) :
    cantorCodingMap F ω ∈ levelCube F k (fun j : Fin k ↦ ω j) := by
  refine (isClosed_closedInfCube _ _).mem_of_tendsto
    (tendsto_levelCenter_cantorCodingMap F ω) (Filter.eventually_atTop.mpr ⟨k, fun m hm ↦ ?_⟩)
  exact levelCube_subset_of_le F hm (fun j : Fin m ↦ ω j)
    (center_mem_closedInfCube (levelRadius_pos F m).le)

/-- Every point in the image of `cantorCodingMap F` lies in `cantorLimitSet F`. -/
theorem cantorCodingMap_mem_cantorLimitSet {n : ℕ} (F : ℕ → SingleScaleCubeFamily n)
    (ω : (k : ℕ) → Fin (F k).card) : cantorCodingMap F ω ∈ cantorLimitSet F :=
  mem_cantorLimitSet_iff.mpr fun k ↦
    mem_levelUnion_iff.mpr ⟨fun j : Fin k ↦ ω j, cantorCodingMap_mem_levelCube F ω k⟩

/-- The coding map `cantorCodingMap F` is continuous for the product topology. -/
theorem continuous_cantorCodingMap {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    Continuous (cantorCodingMap F) := by
  rw [continuous_iff_continuousAt]
  intro ω
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  have htend : Tendsto (fun m ↦ 2 * (Real.sqrt n * levelRadius F m)) atTop (𝓝 0) := by
    simpa using ((tendsto_levelRadius F).const_mul (Real.sqrt n)).const_mul 2
  rcases Metric.tendsto_atTop.mp htend δ hδ with ⟨M, hM⟩
  let V : Set ((m : ℕ) → Fin (F m).card) := (Finset.range M : Set ℕ).pi fun m ↦ {ω m}
  have hV_open : IsOpen V :=
    isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
  refine Filter.mem_of_superset (hV_open.mem_nhds (by simp [V])) fun ω' hω' ↦ ?_
  have hpref : (fun j : Fin M ↦ ω' j) = (fun j : Fin M ↦ ω j) :=
    funext fun j ↦ by simpa [V] using hω' j.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2))
  have hb1 := Metric.mem_closedBall.mp <|
    closedInfCube_subset_closedBall _ (levelRadius_pos F M).le <|
    (hpref ▸ cantorCodingMap_mem_levelCube F ω' M)
  have hb2 := Metric.mem_closedBall.mp <|
    closedInfCube_subset_closedBall _ (levelRadius_pos F M).le <|
    cantorCodingMap_mem_levelCube F ω M
  have h1 := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity [levelRadius_pos F M])] at h1
  have htri := dist_triangle (cantorCodingMap F ω') (levelCenter F M (fun j : Fin M ↦ ω j))
    (cantorCodingMap F ω)
  rw [dist_comm (levelCenter F M _) (cantorCodingMap F ω)] at htri
  exact lt_of_le_of_lt (htri.trans (by linarith)) h1

/-! ### Cantor product measure, pushforward measure, and $\alpha''$-Frostman theorem -/

/-- Cylinder set of infinite words agreeing with a finite prefix `w` on `Fin k`. -/
def cantorCylinder {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin k) → Fin (F j).card) : Set ((m : ℕ) → Fin (F m).card) :=
  {ω | ∀ j : Fin k, ω j = w j}

/-- Unfolding lemma for `cantorCylinder`. -/
theorem cantorCylinder_def {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin k) → Fin (F j).card) :
    cantorCylinder F k w = {ω | ∀ j : Fin k, ω j = w j} := by unfold cantorCylinder; rfl

/-- Membership criterion for `cantorCylinder`. -/
@[grind =]
theorem mem_cantorCylinder_iff {n : ℕ} {F : ℕ → SingleScaleCubeFamily n} {k : ℕ}
    {w : (j : Fin k) → Fin (F j).card} {ω : (m : ℕ) → Fin (F m).card} :
    ω ∈ cantorCylinder F k w ↔ ∀ j : Fin k, ω j = w j := Iff.rfl

/-- Canonical infinite-product uniform probability measure on the address space
`(k : ℕ) → Fin (F k).card`. -/
def cantorProductMeasure {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    Measure ((k : ℕ) → Fin (F k).card) :=
  Measure.infinitePi fun k ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin (F k).card))

/-- Unfolding lemma for `cantorProductMeasure`. -/
theorem cantorProductMeasure_def {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    cantorProductMeasure F =
      Measure.infinitePi fun k ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin (F k).card)) :=
  by unfold cantorProductMeasure; rfl

/-- `cantorProductMeasure F` is a probability measure. -/
theorem isProbabilityMeasure_cantorProductMeasure {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    IsProbabilityMeasure (cantorProductMeasure F) := by
  have _ : ∀ k, NeZero (F k).card := fun k ↦ ⟨(F k).card_pos.ne'⟩
  refine ⟨?_⟩
  have huniv : (univ : Set ((k : ℕ) → Fin (F k).card)) =
      ((∅ : Finset ℕ) : Set ℕ).pi fun _ ↦ univ := by simp
  rw [cantorProductMeasure_def, huniv, Measure.infinitePi_pi _ (by simp)]; simp

/-- Mass of a depth-$k$ cylinder under `cantorProductMeasure F`. -/
theorem cantorProductMeasure_cantorCylinder {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w : (j : Fin k) → Fin (F j).card) :
    cantorProductMeasure F (cantorCylinder F k w) = (∏ j : Fin k, ((F j).card : ℝ≥0∞))⁻¹ := by
  have _ : ∀ m, NeZero (F m).card := fun m ↦ ⟨(F m).card_pos.ne'⟩
  let t : (m : ℕ) → Set (Fin (F m).card) := fun m ↦ if h : m < k then {w ⟨m, h⟩} else Set.univ
  have hset : cantorCylinder F k w = (Finset.range k : Set ℕ).pi t := by
    ext ω
    simp only [mem_cantorCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    exact ⟨fun h m hm ↦ by simpa [hm] using h ⟨m, hm⟩, fun h j ↦ by simpa [j.2] using h j.1 j.2⟩
  rw [cantorProductMeasure_def, hset, Measure.infinitePi_pi _ (fun m _ ↦ by
    dsimp only [t]; split_ifs <;> [exact MeasurableSet.singleton _; exact MeasurableSet.univ])]
  have hprod : ∏ m ∈ Finset.range k,
      Measure.uniformOfFinset (Finset.univ : Finset (Fin (F m).card)) (t m) =
      ∏ j : Fin k, (((F j).card : ℝ≥0∞))⁻¹ := by
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [t, j.2, Measure.uniformOfFinset_apply, Finset.filter_eq', one_div]
  rw [hprod, ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _))]

/-- Pushforward Cantor measure on `EuclideanSpace ℝ (Fin n)`. -/
def cantorLimitMeasure {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    Measure (EuclideanSpace ℝ (Fin n)) := (cantorProductMeasure F).map (cantorCodingMap F)

/-- Unfolding lemma for `cantorLimitMeasure`. -/
theorem cantorLimitMeasure_def {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    cantorLimitMeasure F = (cantorProductMeasure F).map (cantorCodingMap F) := by
  unfold cantorLimitMeasure; rfl

/-- `cantorLimitMeasure F` is a Borel probability measure. -/
theorem isProbabilityMeasure_cantorLimitMeasure {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    IsProbabilityMeasure (cantorLimitMeasure F) := by
  have hprob := isProbabilityMeasure_cantorProductMeasure F
  refine ⟨?_⟩
  rw [cantorLimitMeasure_def, Measure.map_apply (continuous_cantorCodingMap F).measurable .univ,
    preimage_univ, hprob.measure_univ]

/-- `cantorLimitMeasure F` assigns full mass $1$ to `cantorLimitSet F`. -/
theorem cantorLimitMeasure_cantorLimitSet {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    cantorLimitMeasure F (cantorLimitSet F) = 1 := by
  have hprob := isProbabilityMeasure_cantorProductMeasure F
  have hpre : cantorCodingMap F ⁻¹' cantorLimitSet F = univ :=
    eq_univ_of_forall (cantorCodingMap_mem_cantorLimitSet F)
  rw [cantorLimitMeasure_def, Measure.map_apply (continuous_cantorCodingMap F).measurable
    (isClosed_cantorLimitSet F).measurableSet, hpre, hprob.measure_univ]

/-- `cantorLimitMeasure F` vanishes outside `cantorLimitSet F`. -/
theorem cantorLimitMeasure_compl_cantorLimitSet {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) :
    cantorLimitMeasure F (cantorLimitSet F)ᶜ = 0 := by
  have hpre : cantorCodingMap F ⁻¹' (cantorLimitSet F)ᶜ = ∅ :=
    eq_empty_of_forall_notMem fun ω hω ↦ hω (cantorCodingMap_mem_cantorLimitSet F ω)
  rw [cantorLimitMeasure_def, Measure.map_apply (continuous_cantorCodingMap F).measurable
    (isClosed_cantorLimitSet F).measurableSet.compl, hpre, measure_empty]

private lemma card_intersecting_levelCubes_le {n : ℕ} (F : ℕ → SingleScaleCubeFamily n)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≤ levelRadius F k) :
    (@Finset.filter ((j : Fin k) → Fin (F j).card)
      (fun w ↦ (levelCube F k w ∩ closedInfCube x r).Nonempty)
      (Classical.decPred _) Finset.univ).card ≤ 3 ^ n := by
  classical
  let S := @Finset.filter ((j : Fin k) → Fin (F j).card)
    (fun w ↦ (levelCube F k w ∩ closedInfCube x r).Nonempty)
    (Classical.decPred _) Finset.univ
  have hrad_pos : 0 < levelRadius F k := levelRadius_pos F k
  have hsub : ⋃ w ∈ S, levelCube F k w ⊆ closedInfCube x (3 * levelRadius F k) := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨w, hw, hzw⟩
    rcases (Finset.mem_filter.mp hw).2 with ⟨y, hyw, hyx⟩
    intro i
    have h1 := abs_sub_le (z i) (levelCenter F k w i) (x i)
    have h2 := abs_sub_le (levelCenter F k w i) (y i) (x i)
    rw [abs_sub_comm (levelCenter F k w i) (y i)] at h2
    linarith [hzw i, hyw i, hyx i]
  have hvol_le : ∑ w ∈ S, volume (levelCube F k w) ≤
      volume (closedInfCube x (3 * levelRadius F k)) := by
    rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ levelCube_disjoint F hne)
      (fun _ _ ↦ (isClosed_closedInfCube _ _).measurableSet)]
    exact measure_mono hsub
  have hvol_w : ∀ w ∈ S, volume (levelCube F k w) = ENNReal.ofReal ((2 * levelRadius F k) ^ n) :=
    fun _ _ ↦ volume_closedInfCube _ hrad_pos.le
  rw [Finset.sum_congr rfl hvol_w, Finset.sum_const, nsmul_eq_mul,
    volume_closedInfCube _ (by linarith)] at hvol_le
  have hrhs : ENNReal.ofReal ((2 * (3 * levelRadius F k)) ^ n) =
      ((3 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * levelRadius F k) ^ n) := by
    rw [show (2 * (3 * levelRadius F k)) ^ n = (3 : ℝ) ^ n * (2 * levelRadius F k) ^ n by
      rw [← mul_pow]; ring, ENNReal.ofReal_mul (by positivity)]
    simp [ENNReal.ofReal_pow]
  rw [hrhs] at hvol_le
  have hpos_vol : ENNReal.ofReal ((2 * levelRadius F k) ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hcard_enn : (S.card : ℝ≥0∞) ≤ ((3 ^ n : ℕ) : ℝ≥0∞) := by
    rwa [ENNReal.mul_le_mul_iff_left hpos_vol ENNReal.ofReal_ne_top] at hvol_le
  exact_mod_cast hcard_enn

private lemma levelWeight_le_levelSide_rpow {n : ℕ} (F : ℕ → SingleScaleCubeFamily n)
    {α'' α' C₀ : ℝ} (hα''0 : 0 < α'') (hα_lt : α'' < α') (hC₀ : 0 < C₀)
    (hcount : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      (F k).radius ≤ r → r ≤ 1 →
      ((@Finset.filter (Fin (F k).card)
        (fun j ↦ (closedInfCube ((F k).center j) (F k).radius ∩ closedInfCube z r).Nonempty)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ C₀ * ((F k).card : ℝ) * r ^ α')
    (hslack : ∀ k : ℕ, C₀ * (2 * (F k).radius) ^ (α' - α'') ≤ 1) (k : ℕ) :
    (∏ j : Fin k, ((F j).card : ℝ))⁻¹ ≤ (levelSide F k) ^ α'' := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, mul_inv, levelSide_succ,
      Real.mul_rpow (levelSide_pos F k).le (by linarith [(F k).radius_pos])]
    have hcard_pos : (0 : ℝ) < ((F k).card : ℝ) := Nat.cast_pos.mpr (F k).card_pos
    have hstep : ((F k).card : ℝ)⁻¹ ≤ (2 * (F k).radius) ^ α'' := by
      let j₀ : Fin (F k).card := ⟨0, (F k).card_pos⟩
      have hj₀ : j₀ ∈ @Finset.filter (Fin (F k).card)
          (fun j ↦ (closedInfCube ((F k).center j) (F k).radius ∩
            closedInfCube ((F k).center j₀) (F k).radius).Nonempty)
          (Classical.decPred _) Finset.univ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(F k).center j₀, center_mem_closedInfCube (F k).radius_pos.le,
          center_mem_closedInfCube (F k).radius_pos.le⟩
      have hcard_ge : (1 : ℝ) ≤
          ((@Finset.filter (Fin (F k).card)
            (fun j ↦ (closedInfCube ((F k).center j) (F k).radius ∩
              closedInfCube ((F k).center j₀) (F k).radius).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨j₀, hj₀⟩
      have h1 : (1 : ℝ) ≤ C₀ * ((F k).card : ℝ) * (F k).radius ^ α' :=
        hcard_ge.trans (hcount k ((F k).center j₀) (F k).radius le_rfl
          (by linarith [(F k).radius_le]))
      have h2 : (F k).radius ^ α' ≤ (2 * (F k).radius) ^ α' :=
        Real.rpow_le_rpow (F k).radius_pos.le (by linarith [(F k).radius_pos]) (by linarith)
      have h3 : (1 : ℝ) ≤ C₀ * ((F k).card : ℝ) * (2 * (F k).radius) ^ α' := h1.trans (by gcongr)
      have h4 : ((F k).card : ℝ)⁻¹ ≤ C₀ * (2 * (F k).radius) ^ α' := by
        rw [inv_eq_one_div, div_le_iff₀ hcard_pos]; linarith
      rw [show (2 * (F k).radius) ^ α' =
          (2 * (F k).radius) ^ (α' - α'') * (2 * (F k).radius) ^ α'' by
        rw [← Real.rpow_add (by linarith [(F k).radius_pos]), sub_add_cancel], ← mul_assoc] at h4
      exact h4.trans (mul_le_of_le_one_left
        (Real.rpow_nonneg (by linarith [(F k).radius_pos]) _) (hslack k))
    exact mul_le_mul ih hstep (by positivity) (Real.rpow_nonneg (levelSide_pos F k).le _)

private lemma cantorLimitMeasure_closedInfCube_le {n : ℕ} (F : ℕ → SingleScaleCubeFamily n)
    {α'' α' C₀ : ℝ} (hα''0 : 0 < α'') (hα_lt : α'' < α') (hC₀ : 0 < C₀)
    (hcount : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      (F k).radius ≤ r → r ≤ 1 →
      ((@Finset.filter (Fin (F k).card)
        (fun j ↦ (closedInfCube ((F k).center j) (F k).radius ∩ closedInfCube z r).Nonempty)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ C₀ * ((F k).card : ℝ) * r ^ α')
    (hslack : ∀ k : ℕ, C₀ * (2 * (F k).radius) ^ (α' - α'') ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    cantorLimitMeasure F (closedInfCube x r) ≤ ENNReal.ofReal ((3 : ℝ) ^ n * C₀ * r ^ α'') := by
  classical
  have hex : ∃ m : ℕ, levelRadius F m ≤ r := by
    rcases Metric.tendsto_atTop.mp (tendsto_levelRadius F) r hr0 with ⟨m, hm⟩
    have h1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (levelRadius_pos F m)] at h1
    exact ⟨m, h1.le⟩
  let m := Nat.find hex
  have hm_le : levelRadius F m ≤ r := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, levelRadius_zero] at hm_le; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk_le : levelRadius F (k + 1) ≤ r := by rw [hk] at hm_le; exact hm_le
  have hk_gt : r < levelRadius F k := by
    by_contra h; push Not at h; exact Nat.find_min hex (by omega : k < m) h
  let S := @Finset.filter ((j : Fin k) → Fin (F j).card)
    (fun w ↦ (levelCube F k w ∩ closedInfCube x r).Nonempty)
    (Classical.decPred _) Finset.univ
  let T : ((j : Fin k) → Fin (F j).card) → Finset (Fin (F k).card) := fun w ↦
    @Finset.filter (Fin (F k).card)
      (fun d ↦ (levelCube F (k + 1) (extendWord w d) ∩ closedInfCube x r).Nonempty)
      (Classical.decPred _) Finset.univ
  have hpre_sub : cantorCodingMap F ⁻¹' closedInfCube x r ⊆
      ⋃ w ∈ S, ⋃ d ∈ T w, cantorCylinder F (k + 1) (extendWord w d) := by
    intro ω hω
    let w : (j : Fin k) → Fin (F j).card := fun j ↦ ω j.1
    let d : Fin (F k).card := ω k
    have hwd : (fun j : Fin (k + 1) ↦ ω j.1) = extendWord w d := by
      funext j
      by_cases hj : j.1 < k
      · simp [extendWord, hj, w]
      · have hjk : j.1 = k := Nat.eq_of_lt_succ_of_not_lt j.2 hj
        cases j with | mk val hlt => dsimp only at hjk; subst hjk; simp [extendWord, d]
    have hw_mem : w ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨cantorCodingMap F ω, cantorCodingMap_mem_levelCube F ω k, hω⟩
    have hd_mem : d ∈ T w := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨cantorCodingMap F ω, hwd ▸ cantorCodingMap_mem_levelCube F ω (k + 1), hω⟩
    exact Set.mem_iUnion₂.mpr ⟨w, hw_mem, Set.mem_iUnion₂.mpr ⟨d, hd_mem, fun j ↦ congrFun hwd j⟩⟩
  have hmeas_le : cantorLimitMeasure F (closedInfCube x r) ≤
      ∑ w ∈ S, ∑ d ∈ T w, cantorProductMeasure F (cantorCylinder F (k + 1) (extendWord w d)) := by
    rw [cantorLimitMeasure_def,
      Measure.map_apply (continuous_cantorCodingMap F).measurable
        (isClosed_closedInfCube x r).measurableSet]
    exact (measure_mono hpre_sub).trans
      ((measure_biUnion_finset_le S _).trans
        (Finset.sum_le_sum fun w _ ↦ measure_biUnion_finset_le (T w) _))
  have hcyl_val : ∀ w d, cantorProductMeasure F (cantorCylinder F (k + 1) (extendWord w d)) =
      ENNReal.ofReal ((∏ j : Fin (k + 1), ((F j).card : ℝ))⁻¹) := fun w d ↦ by
    have hpos : 0 < ∏ j : Fin (k + 1), ((F j).card : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (F j).card_pos
    rw [cantorProductMeasure_cantorCylinder, ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Nat.cast_nonneg _)]
    simp
  have hsum_eq :
      ∑ w ∈ S, ∑ d ∈ T w, cantorProductMeasure F (cantorCylinder F (k + 1) (extendWord w d)) =
      ENNReal.ofReal ((∑ w ∈ S, ((T w).card : ℝ)) *
        (∏ j : Fin (k + 1), ((F j).card : ℝ))⁻¹) := by
    simp only [hcyl_val, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
    simp
  rw [hsum_eq] at hmeas_le
  refine hmeas_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hr_ge : (F k).radius ≤ r / levelSide F k := by
    rw [le_div_iff₀ (levelSide_pos F k), levelSide_def]; linarith [levelRadius_succ F k]
  have hr_le : r / levelSide F k ≤ 1 := by
    rw [div_le_one (levelSide_pos F k), levelSide_def]; linarith [levelRadius_pos F k]
  have hTw_le : ∀ w ∈ S, ((T w).card : ℝ) ≤ C₀ * ((F k).card : ℝ) * (r / levelSide F k) ^ α' := by
    intro w _
    have hfeq : T w = @Finset.filter (Fin (F k).card)
        (fun d ↦ (closedInfCube ((F k).center d) (F k).radius ∩
          closedInfCube (cubeMapInv (levelCenter F k w) (levelRadius F k) x)
            (r / levelSide F k)).Nonempty)
        (Classical.decPred _) Finset.univ := by
      ext d
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcube : levelCube F (k + 1) (extendWord w d) =
          closedInfCube (cubeMap (levelCenter F k w) (levelRadius F k) ((F k).center d))
            (2 * levelRadius F k * (F k).radius) := by
        rw [levelCube_def, levelCenter_succ, levelRadius_succ,
          show (fun j : Fin k ↦ extendWord w d j.castSucc) = w from
            funext fun j ↦ by simp [extendWord, j.2],
          show extendWord w d (Fin.last k) = d by simp [extendWord]]
      rw [hcube, levelSide_def]
      exact closedInfCube_inter_nonempty_cubeMap_iff (levelCenter F k w) ((F k).center d) x
        (levelRadius_pos F k) (F k).radius r
    rw [hfeq]; exact hcount k _ _ hr_ge hr_le
  have hS_le : (S.card : ℝ) ≤ (3 : ℝ) ^ n := by
    exact_mod_cast card_intersecting_levelCubes_le F k x hk_gt.le
  have hwt := levelWeight_le_levelSide_rpow F hα''0 hα_lt hC₀ hcount hslack k
  have hcard_pos : (0 : ℝ) < ((F k).card : ℝ) := Nat.cast_pos.mpr (F k).card_pos
  have hrpow_le : (r / levelSide F k) ^ α' ≤ (r / levelSide F k) ^ α'' :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hr0 (levelSide_pos F k)) hr_le hα_lt.le
  have hterm : ∀ w ∈ S, ((T w).card : ℝ) * (∏ j : Fin (k + 1), ((F j).card : ℝ))⁻¹ ≤
      C₀ * r ^ α'' := fun w hw ↦ by
    rw [Fin.prod_univ_castSucc, mul_inv]
    calc ((T w).card : ℝ) * ((∏ j : Fin k, ((F j).card : ℝ))⁻¹ * ((F k).card : ℝ)⁻¹)
        ≤ (C₀ * ((F k).card : ℝ) * (r / levelSide F k) ^ α') *
          ((∏ j : Fin k, ((F j).card : ℝ))⁻¹ * ((F k).card : ℝ)⁻¹) := by
          gcongr; exact hTw_le w hw
      _ = C₀ * (∏ j : Fin k, ((F j).card : ℝ))⁻¹ * (r / levelSide F k) ^ α' := by
          field_simp [hcard_pos.ne']
      _ ≤ C₀ * (levelSide F k) ^ α'' * (r / levelSide F k) ^ α'' := by
          have hnn : 0 ≤ C₀ * (levelSide F k) ^ α'' :=
            mul_nonneg hC₀.le (Real.rpow_nonneg (levelSide_pos F k).le _)
          have hrnn : 0 ≤ (r / levelSide F k) ^ α' :=
            Real.rpow_nonneg (div_nonneg hr0.le (levelSide_pos F k).le) _
          gcongr
      _ = C₀ * r ^ α'' := by
          rw [Real.div_rpow hr0.le (levelSide_pos F k).le]
          field_simp [(Real.rpow_pos_of_pos (levelSide_pos F k) α'').ne']
  calc (∑ w ∈ S, ((T w).card : ℝ)) * (∏ j : Fin (k + 1), ((F j).card : ℝ))⁻¹
      = ∑ w ∈ S, ((T w).card : ℝ) * (∏ j : Fin (k + 1), ((F j).card : ℝ))⁻¹ :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _w ∈ S, C₀ * r ^ α'' := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (C₀ * r ^ α'') := by simp
    _ ≤ (3 : ℝ) ^ n * (C₀ * r ^ α'') := by gcongr
    _ = (3 : ℝ) ^ n * C₀ * r ^ α'' := by ring

/-- **$\alpha''$-Frostman theorem for nested Cantor cube measures**: under uniform single-scale
$\alpha'$-counting bounds and scale slack $C_0 (2 \rho_k)^{\alpha' - \alpha''} \le 1$, the
pushforward Cantor measure `cantorLimitMeasure F` is an $\alpha''$-Frostman measure at all
scales. -/
theorem isFrostmanMeasure_cantorLimitMeasure {n : ℕ}
    (F : ℕ → SingleScaleCubeFamily n) {α'' α' C₀ : ℝ}
    (hα''0 : 0 < α'') (hα_lt : α'' < α') (hC₀ : 0 < C₀)
    (hcount : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      (F k).radius ≤ r → r ≤ 1 →
      ((@Finset.filter (Fin (F k).card)
        (fun j ↦ (closedInfCube ((F k).center j) (F k).radius ∩ closedInfCube z r).Nonempty)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ C₀ * ((F k).card : ℝ) * r ^ α')
    (hslack : ∀ k : ℕ, C₀ * (2 * (F k).radius) ^ (α' - α'') ≤ 1) :
    ∃ C_F : ℝ≥0∞, C_F ≠ ⊤ ∧
      MeasureTheory.IsFrostmanMeasure (cantorLimitMeasure F) α'' C_F ⊤ := by
  let C_real : ℝ := max ((2 : ℝ) ^ α'') ((3 : ℝ) ^ n * C₀)
  have hC_pos : 0 < C_real := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos α'') (le_max_left _ _)
  refine ⟨ENNReal.ofReal C_real, ENNReal.ofReal_ne_top,
    MeasureTheory.isFrostmanMeasure_iff.mpr ⟨ENNReal.zero_lt_top, ENNReal.ofReal_ne_top,
      fun x ρ _ ↦ ?_⟩⟩
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have hzero : cantorLimitMeasure F (Metric.closedEBall x 0) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      rw [zero_add]
      have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 3 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hpow : Tendsto (fun m : ℕ ↦ ((1 : ℝ) / (m + 3 : ℝ)) ^ α'') atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hα''0.ne'] using
          (Real.continuousAt_rpow_const 0 α'' (Or.inr hα''0.le)).tendsto.comp hinv
      have htend : Tendsto (fun m : ℕ ↦ (3 : ℝ) ^ n * C₀ * ((1 / (m + 3 : ℝ)) ^ α''))
          atTop (𝓝 0) := by simpa using hpow.const_mul ((3 : ℝ) ^ n * C₀)
      rcases Metric.tendsto_atTop.mp htend ε (by exact_mod_cast hε) with ⟨m, hm⟩
      let r : ℝ := 1 / (m + 3 : ℝ)
      have hr0 : 0 < r := by positivity
      have hrhalf : r < 1 / 2 := by
        dsimp only [r]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      have hsub : Metric.closedEBall x 0 ⊆ closedInfCube x r := fun y hy ↦ by
        have hyx : y = x := by simpa [Metric.mem_closedEBall] using hy
        exact hyx ▸ center_mem_closedInfCube hr0.le
      have h1 := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact ((measure_mono hsub).trans
        (cantorLimitMeasure_closedInfCube_le F hα''0 hα_lt hC₀ hcount hslack x hr0 hrhalf)).trans
        ((ENNReal.ofReal_le_ofReal h1.le).trans (by simp))
    rw [hzero]; exact bot_le
  · by_cases hρtop : ρ = ⊤
    · subst hρtop
      rw [ENNReal.top_rpow_of_pos hα''0, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
      exact le_top
    · let r : ℝ := ρ.toReal
      have hr0 : 0 < r := ENNReal.toReal_pos hρ0 hρtop
      rw [← ENNReal.ofReal_toReal hρtop, ENNReal.ofReal_rpow_of_pos hr0,
        ← ENNReal.ofReal_mul hC_pos.le]
      by_cases hhalf : 1 / 2 ≤ r
      · calc cantorLimitMeasure F (Metric.closedEBall x (ENNReal.ofReal r))
            ≤ cantorLimitMeasure F Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := (isProbabilityMeasure_cantorLimitMeasure F).measure_univ
          _ = ENNReal.ofReal ((2 : ℝ) ^ α'' * (1 / 2 : ℝ) ^ α'') := by
              rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          _ ≤ ENNReal.ofReal (C_real * r ^ α'') :=
              ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)
      · push Not at hhalf
        have hsub : Metric.closedEBall x (ENNReal.ofReal r) ⊆ closedInfCube x r := by
          rw [Metric.closedEBall_ofReal hr0.le]; exact closedBall_subset_closedInfCube x r
        refine (measure_mono hsub).trans
          ((cantorLimitMeasure_closedInfCube_le F hα''0 hα_lt hC₀ hcount hslack x hr0 hhalf).trans
            (ENNReal.ofReal_le_ofReal ?_))
        gcongr; exact le_max_right _ _

/-! ### Parabolic rescaling in `PaperLib.DispersiveDivergence.DispersiveSobolevSpace` -/

/-- Parabolic rescaling and spatial translation of an integrable frequency packet in
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`: for $s \ge 0$, $z \in \mathbb{R}^n$,
and $0 < L \le 1$, the rescaled modulated packet $g(\xi) = L^n e^{-i\langle z, \xi\rangle} f(L\xi)$
belongs to $H^s(\mathbb{R}^n) \cap L^1(\mathbb{R}^n)$, satisfies
$\|g\|_{H^s}^2 \le L^{n - 2s}\|f\|_{H^s}^2$, and shifts the Schrödinger phase
$(x, t) \mapsto (z + Lx, L^2 t)$. -/
theorem exists_parabolicRescalePacket {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : DispersiveSobolevSpace n s)
    (hf_int : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (z : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) :
    ∃ g : DispersiveSobolevSpace n s,
      Integrable (g : EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      ‖g‖ ^ 2 ≤ L ^ ((n : ℝ) - 2 * s) * ‖f‖ ^ 2 ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.I * ((⟪z + L • x, ξ⟫_ℝ + (L ^ 2 * t) * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ =
        ∫ η : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.I * ((⟪x, η⟫_ℝ + t * ‖η‖ ^ 2 : ℝ) : ℂ)) * f η := by
  let μ := dispersiveSobolevWeightMeasure n s
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n)
  have hμ_eq : μ = volume.withDensity w := rfl
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      (((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun ξ ↦ Or.inl (by positivity : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0))).div_const _).measurable
  have hw_pos : ∀ ξ, 0 < w ξ := fun ξ ↦
    ENNReal.ofReal_pos.mpr
      (div_pos (Real.rpow_pos_of_pos (by positivity) s) (by positivity [Real.pi_pos]))
  let gFun : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    ((L ^ n : ℝ) : ℂ) * Complex.exp (-(Complex.I * (⟪z, ξ⟫_ℝ : ℂ))) * f (L • ξ)
  have hphase_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((L ^ n : ℝ) : ℂ) * Complex.exp (-(Complex.I * (⟪z, ξ⟫_ℝ : ℂ)))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))).neg)
  have hgFun_int : Integrable gFun volume := by
    refine (hf_int.comp_smul hL0.ne').bdd_mul (c := L ^ n) hphase_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show -(Complex.I * (⟪z, ξ⟫_ℝ : ℂ)) = ((-⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hgFun_norm : ∀ ξ, ‖gFun ξ‖ₑ = ENNReal.ofReal (L ^ n) * ‖f (L • ξ)‖ₑ := fun ξ ↦ by
    dsimp only [gFun]
    have hexp : ‖Complex.exp (-(Complex.I * (⟪z, ξ⟫_ℝ : ℂ)))‖ₑ = 1 := by
      rw [show -(Complex.I * (⟪z, ξ⟫_ℝ : ℂ)) = ((-⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, eNorm_eq_nnNorm, Complex.nnNorm_exp_ofReal_mul_I, ENNReal.coe_one]
    have hLn : ‖((L ^ n : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (L ^ n) := by
      rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg (by positivity),
        ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rw [eNorm_mul, eNorm_mul, hexp, hLn, mul_one]
  have hgFun_meas_μ : AEStronglyMeasurable gFun μ :=
    hμ_eq ▸ hgFun_int.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume w)
  have hwt_ineq : ∀ ξ : EuclideanSpace ℝ (Fin n),
      w ξ ≤ ENNReal.ofReal (L ^ (-2 * s)) * w (L • ξ) := fun ξ ↦ by
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL0.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbase : 1 + ‖ξ‖ ^ 2 ≤ L ^ (-2 : ℝ) * (1 + ‖L • ξ‖ ^ 2) := by
      have hL2 : L ^ 2 ≤ 1 := by nlinarith
      have hnorm : ‖L • ξ‖ ^ 2 = L ^ 2 * ‖ξ‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hL0.le, mul_pow]
      have hpow : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL0.le, Real.rpow_natCast]
      rw [hpow, hnorm, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hrpow : (1 + ‖ξ‖ ^ 2) ^ s ≤ L ^ (-2 * s) * (1 + ‖L • ξ‖ ^ 2) ^ s := by
      calc (1 + ‖ξ‖ ^ 2) ^ s
          ≤ (L ^ (-2 : ℝ) * (1 + ‖L • ξ‖ ^ 2)) ^ s :=
            Real.rpow_le_rpow (by positivity) hbase hs
        _ = (L ^ (-2 : ℝ)) ^ s * (1 + ‖L • ξ‖ ^ 2) ^ s :=
            Real.mul_rpow (Real.rpow_nonneg hL0.le _) (by positivity)
        _ = L ^ (-2 * s) * (1 + ‖L • ξ‖ ^ 2) ^ s := by rw [← Real.rpow_mul hL0.le]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hrpow (by positivity [Real.pi_pos])
  have hlintegral_bound : ∫⁻ ξ, ‖gFun ξ‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (L ^ ((n : ℝ) - 2 * s)) * ∫⁻ η, ‖f η‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [hμ_eq,
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
        ((hgFun_int.aestronglyMeasurable.eNorm).pow_const 2),
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
        ((hf_int.aestronglyMeasurable.eNorm).pow_const 2)]
    have hpt : ∀ ξ, w ξ * ‖gFun ξ‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (L ^ (2 * n) * L ^ (-2 * s)) * (w (L • ξ) * ‖f (L • ξ)‖ₑ ^ (2 : ℝ)) := by
      intro ξ
      rw [hgFun_norm ξ, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < L ^ n),
        show (L ^ n) ^ (2 : ℝ) = L ^ (2 * n) by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm]]
      calc w ξ * (ENNReal.ofReal (L ^ (2 * n)) * ‖f (L • ξ)‖ₑ ^ (2 : ℝ))
          ≤ (ENNReal.ofReal (L ^ (-2 * s)) * w (L • ξ)) *
            (ENNReal.ofReal (L ^ (2 * n)) * ‖f (L • ξ)‖ₑ ^ (2 : ℝ)) := by
            gcongr; exact hwt_ineq ξ
        _ = ENNReal.ofReal (L ^ (2 * n) * L ^ (-2 * s)) *
            (w (L • ξ) * ‖f (L • ξ)‖ₑ ^ (2 : ℝ)) := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
    calc ∫⁻ ξ, w ξ * ‖gFun ξ‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ ξ, ENNReal.ofReal (L ^ (2 * n) * L ^ (-2 * s)) *
            (w (L • ξ) * ‖f (L • ξ)‖ₑ ^ (2 : ℝ)) ∂volume := lintegral_mono hpt
      _ = ENNReal.ofReal (L ^ (2 * n) * L ^ (-2 * s)) *
            ∫⁻ ξ, w (L • ξ) * ‖f (L • ξ)‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (L ^ (2 * n) * L ^ (-2 * s)) *
            (ENNReal.ofReal |(L ^ n)⁻¹| * ∫⁻ η, w η * ‖f η‖ₑ ^ (2 : ℝ) ∂volume) := by
          congr 1
          simpa [finrank_euclideanSpace_fin] using
            (Measure.lintegral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
              (fun η ↦ w η * ‖f η‖ₑ ^ (2 : ℝ)) hL0.ne')
      _ = ENNReal.ofReal (L ^ ((n : ℝ) - 2 * s)) *
            ∫⁻ η, w η * ‖f η‖ₑ ^ (2 : ℝ) ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [abs_of_pos (by positivity : 0 < (L ^ n)⁻¹)]
          have h1 : L ^ (2 * n) * (L ^ n)⁻¹ = L ^ (n : ℝ) := by
            rw [Real.rpow_natCast, show 2 * n = n + n by ring, pow_add]
            field_simp [(pow_pos hL0 n).ne']
          calc L ^ (2 * n) * L ^ (-2 * s) * (L ^ n)⁻¹
              = (L ^ (2 * n) * (L ^ n)⁻¹) * L ^ (-2 * s) := by ring
            _ = L ^ (n : ℝ) * L ^ (-2 * s) := by rw [h1]
            _ = L ^ ((n : ℝ) - 2 * s) := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hf_meas_μ : AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin n) → ℂ) μ :=
    Lp.aestronglyMeasurable f
  have hf_l2_lt : ∫⁻ η, ‖f η‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    have hnorm := (Lp.memLp f).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf_meas_μ]
      at hnorm
    simp only [ENNReal.toReal_ofNat] at hnorm
    have hpow : ((∫⁻ η, ‖f η‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) hnorm.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] at hpow
  have hg_mem : MemLp gFun 2 μ := by
    rw [memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hgFun_meas_μ]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (hlintegral_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_l2_lt)).ne
  let g : DispersiveSobolevSpace n s := hg_mem.toLp gFun
  have hg_ae_μ : (g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[μ] gFun := hg_mem.coeFn_toLp
  have hg_ae_vol : (g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] gFun :=
    ((ae_withDensity_iff hw_meas).mp hg_ae_μ).mono fun ξ hξ ↦ hξ (hw_pos ξ).ne'
  refine ⟨g, hgFun_int.congr hg_ae_vol.symm, ?_, ?_⟩
  · have hnorm_sq : ∀ (h : DispersiveSobolevSpace n s)
        (hFun : EuclideanSpace ℝ (Fin n) → ℂ),
        (h : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[μ] hFun → AEStronglyMeasurable hFun μ →
        ∫⁻ ξ, ‖hFun ξ‖ₑ ^ (2 : ℝ) ∂μ < ⊤ →
        ENNReal.ofReal (‖h‖ ^ 2) = ∫⁻ ξ, ‖hFun ξ‖ₑ ^ (2 : ℝ) ∂μ := fun h hFun hae hm hlt ↦ by
      rw [show ‖h‖ ^ 2 = (eLpNorm h 2 μ).toReal ^ 2 by rw [Lp.norm_def],
        eLpNorm_congr_ae hae,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
        ENNReal.ofReal_toReal hlt.ne]
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ L ^ ((n : ℝ) - 2 * s) * ‖f‖ ^ 2),
      ENNReal.ofReal_mul (Real.rpow_nonneg hL0.le _),
      hnorm_sq g gFun hg_ae_μ hgFun_meas_μ
        (hlintegral_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_l2_lt)),
      hnorm_sq f f Filter.EventuallyEq.rfl hf_meas_μ hf_l2_lt]
    exact hlintegral_bound
  · intro t x
    have hae : (fun ξ ↦
        Complex.exp (Complex.I * ((⟪z + L • x, ξ⟫_ℝ + (L ^ 2 * t) * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ)
        =ᵐ[volume] fun ξ ↦ ((L ^ n : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((⟪x, L • ξ⟫_ℝ + t * ‖L • ξ‖ ^ 2 : ℝ) : ℂ)) * f (L • ξ)) :=
      hg_ae_vol.mono fun ξ hξ ↦ by
        dsimp only; rw [hξ]; dsimp only [gFun]
        have hphase : Complex.exp (Complex.I * ((⟪z + L • x, ξ⟫_ℝ +
          (L ^ 2 * t) * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (⟪z, ξ⟫_ℝ : ℂ))) =
            Complex.exp (Complex.I * ((⟪x, L • ξ⟫_ℝ + t * ‖L • ξ‖ ^ 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_right,
            show (L ^ 2 * t) * ‖ξ‖ ^ 2 = t * ‖L • ξ‖ ^ 2 by
              rw [norm_smul, Real.norm_of_nonneg hL0.le, mul_pow]; ring]
          push_cast; ring
        calc _ = ((L ^ n : ℝ) : ℂ) *
              ((Complex.exp (Complex.I * ((⟪z + L • x, ξ⟫_ℝ + (L ^ 2 * t) * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * (⟪z, ξ⟫_ℝ : ℂ)))) * f (L • ξ)) := by ring
          _ = _ := by rw [hphase]
    rw [integral_congr_ae hae, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun η ↦ Complex.exp (Complex.I * ((⟪x, η⟫_ℝ + t * ‖η‖ ^ 2 : ℝ) : ℂ)) * f η) L
        (hR := hL0.le)]
    simp only [finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_pow]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (pow_pos hL0 n).ne'), one_mul]

end PaperLib.DispersiveDivergence

end

end
