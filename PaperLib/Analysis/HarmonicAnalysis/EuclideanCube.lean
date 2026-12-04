module

public import PaperLib.Analysis.Normed.QuasiSeminormDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Axis-Parallel Euclidean Cubes, Dyadic Cubes, Normalized Measures, and Cube Comparison Factors

In real-variable harmonic analysis on `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`), Muckenhoupt weights,
Littlewood–Paley decompositions, Frazier–Jawerth `φ`-transforms, and almost-diagonal operators are
governed by axis-parallel cubes `Q ⊂ ℝⁿ` of center `x_Q` and side length `ℓ(Q) > 0`, dyadic cubes
`Q ∈ mathscr{D}_j(ℝⁿ)` of side length `2^{-j}`, normalized cube probability measures `dx / |Q|`,
and the three-parameter **cube comparison factor**
`B_{a,b,c}(Q, R) = (1 + ℓ(R)/ℓ(Q))^a (1 + ℓ(Q)/ℓ(R))^b (1 + ‖x_Q - x_R‖ / max(ℓ(Q), ℓ(R)))^c`.

This module develops:

1. **Axis-parallel Euclidean cubes** (`MeasureTheory.EuclideanCube n`):
   - Half-open carrier `Q.toSet`, measurability, nonemptiness (`Q.center ∈ Q.toSet`), exact
     Lebesgue measure `volume Q.toSet = ENNReal.ofReal (Q.side ^ n)` (`> 0` and `< ∞`), concentric
     dilation `Q.dilate r hr`, and canonical enclosing cube `Q.enclosing R` containing both `Q` and
     `R` with side length `max Q.side R.side + 2 * ‖Q.center - R.center‖`.
2. **Normalized cube probability measure** (`Q.normalizedMeasure`):
   - `(volume Q.toSet)⁻¹ • volume.restrict Q.toSet` equipped with an automatic
     `IsProbabilityMeasure` instance.
3. **Dyadic Euclidean cubes** (`MeasureTheory.DyadicEuclideanCube n`, `toCube`):
   - Parametrized by scale `j : ℤ` (side length `2 ^ (-j)`) and position `m : Fin n → ℤ`, proving
     exact set equality with `WithLp.ofLp ⁻¹' TauCeti.dyadicCube (-j) m`, pairwise disjointness at
     fixed scale `j`, unique scale-`j` covering (`dyadicAt n j x`), and `(n - 1) + 1` slice cubes
     `dyadicSlice` (`Q(I, k) = I × [k ℓ(I), (k + 1) ℓ(I))`).
4. **Cube comparison factors and dual-norm reversal** (`MeasureTheory.cubeComparisonFactor`):
   - Strict positivity, `1 ≤` bound for `a, b, c ≥ 0`, diagonal value `2 ^ (a + b)`, parameter-swap
     symmetry `B_{a,b,c}(R, Q) = B_{b,a,c}(Q, R)`, equal-side reduction, enclosing-cube side ratio
     bound, and dual-norm reversal (`ρ_Q ≤ C B_{a,b,c}(Q, R) ρ_R` implies
     `ρ_Q^* ≤ C B_{b,a,c}(Q, R) ρ_R^*`).

## Main declarations

* `MeasureTheory.EuclideanCube`, `MeasureTheory.EuclideanCube.toSet`,
  `MeasureTheory.EuclideanCube.volume_toSet`, `MeasureTheory.EuclideanCube.normalizedMeasure`,
  `MeasureTheory.EuclideanCube.instIsProbabilityMeasureNormalizedMeasure`,
  `MeasureTheory.EuclideanCube.dilate`, `MeasureTheory.EuclideanCube.enclosing`: Euclidean cubes,
  normalized probability measures, dilations, and enclosing cubes.
* `MeasureTheory.DyadicEuclideanCube`, `MeasureTheory.DyadicEuclideanCube.toCube`,
  `MeasureTheory.DyadicEuclideanCube.toSet_eq_preimage_dyadicCube`,
  `MeasureTheory.DyadicEuclideanCube.dyadicAt`,
  `MeasureTheory.DyadicEuclideanCube.dyadicSlice`: dyadic cubes and hyperplane-slice cubes.
* `MeasureTheory.cubeComparisonFactor`, `MeasureTheory.cubeComparisonFactor_swap`,
  `MeasureTheory.eDualNorm_le_cubeComparisonFactor_swap`: `B_{a,b,c}(Q, R)` comparison calculus and
  dual-norm swap symmetry.
-/

public section

noncomputable section

open NormedSpace
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Axis-Parallel Euclidean Cubes and Normalized Measures -/

/-- An **axis-parallel cube** `Q` in `EuclideanSpace ℝ (Fin n)` with center `center` (`x_Q`) and
strictly positive side length `side` (`ℓ(Q) > 0`). -/
@[ext]
structure EuclideanCube (n : ℕ) where
  /-- The geometric center `x_Q` of the cube. -/
  center : EuclideanSpace ℝ (Fin n)
  /-- The side length `ℓ(Q)` of the cube. -/
  side : ℝ
  /-- Side lengths of cubes are strictly positive. -/
  side_pos : 0 < side

namespace EuclideanCube

variable {n : ℕ}

/-- Side length of a cube is nonnegative. -/
theorem side_nonneg (Q : EuclideanCube n) : 0 ≤ Q.side := Q.side_pos.le

/-- Side length of a cube is nonzero. -/
theorem side_ne_zero (Q : EuclideanCube n) : Q.side ≠ 0 := Q.side_pos.ne'

/-- The canonical half-open point set `∏ᵢ [x_{Q,i} - ℓ(Q)/2, x_{Q,i} + ℓ(Q)/2)` of `Q`. -/
def toSet (Q : EuclideanCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, Q.center.ofLp i - Q.side / 2 ≤ x.ofLp i ∧
    x.ofLp i < Q.center.ofLp i + Q.side / 2}

theorem toSet_def (Q : EuclideanCube n) :
    Q.toSet = {x | ∀ i : Fin n, Q.center.ofLp i - Q.side / 2 ≤ x.ofLp i ∧
      x.ofLp i < Q.center.ofLp i + Q.side / 2} := by
  rfl

theorem mem_toSet_iff {Q : EuclideanCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.toSet ↔ ∀ i : Fin n, Q.center.ofLp i - Q.side / 2 ≤ x.ofLp i ∧
      x.ofLp i < Q.center.ofLp i + Q.side / 2 := by
  rfl

/-- `Q.toSet` is the preimage under `WithLp.ofLp` of a coordinate product of half-open intervals. -/
theorem toSet_eq_preimage_pi (Q : EuclideanCube n) :
    Q.toSet = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹'
      (Set.univ.pi fun i : Fin n ↦
        Set.Ico (Q.center.ofLp i - Q.side / 2) (Q.center.ofLp i + Q.side / 2)) := by
  ext x
  simp [toSet]

/-- The center `Q.center` belongs to `Q.toSet`. -/
theorem center_mem_toSet (Q : EuclideanCube n) : Q.center ∈ Q.toSet := by
  intro i
  have h := Q.side_pos
  constructor <;> linarith

/-- Every cube is nonempty. -/
theorem nonempty_toSet (Q : EuclideanCube n) : Q.toSet.Nonempty :=
  ⟨Q.center, Q.center_mem_toSet⟩

/-- Every cube is Borel measurable in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurableSet_toSet (Q : EuclideanCube n) : MeasurableSet Q.toSet := by
  rw [toSet_eq_preimage_pi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable

/-- Exact `n`-dimensional Lebesgue volume of `Q.toSet`: `volume Q.toSet = ℓ(Q)^n`. -/
@[simp]
theorem volume_toSet (Q : EuclideanCube n) :
    volume Q.toSet = ENNReal.ofReal (Q.side ^ n) := by
  rw [toSet_eq_preimage_pi,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  have hlen : ∀ i : Fin n,
      (Q.center.ofLp i + Q.side / 2) - (Q.center.ofLp i - Q.side / 2) = Q.side :=
    fun _ ↦ by ring
  simp [hlen, ENNReal.ofReal_pow Q.side_nonneg]

/-- Every Euclidean cube has strictly positive Lebesgue measure. -/
theorem volume_toSet_pos (Q : EuclideanCube n) : 0 < volume Q.toSet := by
  rw [volume_toSet]
  exact ENNReal.ofReal_pos.mpr (pow_pos Q.side_pos n)

/-- Every Euclidean cube has finite Lebesgue measure. -/
theorem volume_toSet_ne_top (Q : EuclideanCube n) : volume Q.toSet ≠ ∞ := by
  rw [volume_toSet]
  exact ENNReal.ofReal_ne_top

/-- Concentric dilation `r Q` (`r > 0`) keeping `Q.center` fixed and scaling `Q.side` by `r`. -/
def dilate (Q : EuclideanCube n) (r : ℝ) (hr : 0 < r) : EuclideanCube n where
  center := Q.center
  side := r * Q.side
  side_pos := mul_pos hr Q.side_pos

@[simp]
theorem dilate_center (Q : EuclideanCube n) (r : ℝ) (hr : 0 < r) :
    (Q.dilate r hr).center = Q.center := by
  rfl

@[simp]
theorem dilate_side (Q : EuclideanCube n) (r : ℝ) (hr : 0 < r) :
    (Q.dilate r hr).side = r * Q.side := by
  rfl

/-- The **normalized Lebesgue probability measure** `dx / |Q|` supported on `Q.toSet`. -/
def normalizedMeasure (Q : EuclideanCube n) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume Q.toSet)⁻¹ • volume.restrict Q.toSet

theorem normalizedMeasure_def (Q : EuclideanCube n) :
    Q.normalizedMeasure = (volume Q.toSet)⁻¹ • volume.restrict Q.toSet := by
  rfl

/-- `Q.normalizedMeasure` is a probability measure on `EuclideanSpace ℝ (Fin n)`. -/
instance instIsProbabilityMeasureNormalizedMeasure (Q : EuclideanCube n) :
    IsProbabilityMeasure Q.normalizedMeasure := by
  constructor
  rw [normalizedMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel Q.volume_toSet_pos.ne' Q.volume_toSet_ne_top]

/-- Canonical **enclosing cube** containing any two cubes `Q, R`, centered at their midpoint with
side length `max Q.side R.side + 2 * ‖Q.center - R.center‖`. -/
def enclosing (Q R : EuclideanCube n) : EuclideanCube n where
  center := (2⁻¹ : ℝ) • (Q.center + R.center)
  side := max Q.side R.side + 2 * ‖Q.center - R.center‖
  side_pos := by
    have h1 : 0 < max Q.side R.side := lt_max_of_lt_left Q.side_pos
    have h2 : 0 ≤ 2 * ‖Q.center - R.center‖ := by positivity
    linarith

private lemma coord_sub_le_norm (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

/-- `Q.toSet` is contained in `(Q.enclosing R).toSet`. -/
theorem subset_enclosing_left (Q R : EuclideanCube n) :
    Q.toSet ⊆ (Q.enclosing R).toSet := by
  intro x hx i
  have hxi := hx i
  have hdiff : |Q.center.ofLp i - R.center.ofLp i| ≤ ‖Q.center - R.center‖ :=
    coord_sub_le_norm Q.center R.center i
  rw [abs_le] at hdiff
  have hm : max Q.side R.side ≥ Q.side := le_max_left _ _
  have h_cent : (Q.enclosing R).center.ofLp i = (Q.center.ofLp i + R.center.ofLp i) / 2 := by
    simp [enclosing]
    ring
  have h_side : (Q.enclosing R).side = max Q.side R.side + 2 * ‖Q.center - R.center‖ := rfl
  rw [h_cent, h_side]
  constructor <;> linarith [hxi.1, hxi.2, hdiff.1, hdiff.2, hm]

/-- `R.toSet` is contained in `(Q.enclosing R).toSet`. -/
theorem subset_enclosing_right (Q R : EuclideanCube n) :
    R.toSet ⊆ (Q.enclosing R).toSet := by
  intro x hx i
  have hxi := hx i
  have hdiff : |Q.center.ofLp i - R.center.ofLp i| ≤ ‖Q.center - R.center‖ :=
    coord_sub_le_norm Q.center R.center i
  rw [abs_le] at hdiff
  have hm : max Q.side R.side ≥ R.side := le_max_right _ _
  have h_cent : (Q.enclosing R).center.ofLp i = (Q.center.ofLp i + R.center.ofLp i) / 2 := by
    simp [enclosing]
    ring
  have h_side : (Q.enclosing R).side = max Q.side R.side + 2 * ‖Q.center - R.center‖ := rfl
  rw [h_cent, h_side]
  constructor <;> linarith [hxi.1, hxi.2, hdiff.1, hdiff.2, hm]

/-- Geometric side-ratio bound for `Q.enclosing R`:
`(Q.enclosing R).side ≤ 2 * max Q.side R.side * (1 + ‖Q.center - R.center‖ / max Q.side R.side)`. -/
theorem enclosing_side_le (Q R : EuclideanCube n) :
    (Q.enclosing R).side ≤
      2 * max Q.side R.side * (1 + ‖Q.center - R.center‖ / max Q.side R.side) := by
  have hm_pos : 0 < max Q.side R.side := lt_max_of_lt_left Q.side_pos
  have h_eq : max Q.side R.side * (‖Q.center - R.center‖ / max Q.side R.side) =
      ‖Q.center - R.center‖ := mul_div_cancel₀ _ hm_pos.ne'
  have h_side : (Q.enclosing R).side = max Q.side R.side + 2 * ‖Q.center - R.center‖ := rfl
  nlinarith

end EuclideanCube

/-! ### Dyadic Euclidean Cubes (`mathscr{D}_j(ℝⁿ)`) -/

/-- A **dyadic cube** `Q ∈ mathscr{D}_j(ℝⁿ)` at Littlewood–Paley frequency scale `j : ℤ` (spatial
side length `2 ^ (-j)`) and integer grid coordinate `m : Fin n → ℤ`. -/
@[ext]
structure DyadicEuclideanCube (n : ℕ) where
  /-- Frequency scale `j : ℤ`, corresponding to spatial side length `2 ^ (-j)`. -/
  scale : ℤ
  /-- Integer grid coordinate `m : Fin n → ℤ`. -/
  coord : Fin n → ℤ

namespace DyadicEuclideanCube

variable {n : ℕ}

/-- Spatial side length `2 ^ (-Q.scale)` of a dyadic cube `Q`. -/
def side (Q : DyadicEuclideanCube n) : ℝ := (2 : ℝ) ^ (-Q.scale)

theorem side_pos (Q : DyadicEuclideanCube n) : 0 < Q.side :=
  zpow_pos two_pos (-Q.scale)

/-- Geometric center `(mᵢ + 1/2) 2^{-j}` of a dyadic cube `Q` in `EuclideanSpace ℝ (Fin n)`. -/
def center (Q : DyadicEuclideanCube n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ((Q.coord i : ℝ) + 2⁻¹) * Q.side

/-- Canonical embedding viewing a dyadic cube `Q` as an `EuclideanCube n`. -/
def toCube (Q : DyadicEuclideanCube n) : EuclideanCube n where
  center := Q.center
  side := Q.side
  side_pos := Q.side_pos

@[simp]
theorem toCube_side (Q : DyadicEuclideanCube n) : Q.toCube.side = (2 : ℝ) ^ (-Q.scale) := by
  rfl

@[simp]
theorem toCube_center_ofLp (Q : DyadicEuclideanCube n) (i : Fin n) :
    Q.toCube.center.ofLp i = ((Q.coord i : ℝ) + 2⁻¹) * (2 : ℝ) ^ (-Q.scale) := by
  rfl

/-- Exact set-theoretic bridge to `TauCeti.dyadicCube`:
`Q.toCube.toSet = WithLp.ofLp ⁻¹' TauCeti.dyadicCube (-Q.scale) Q.coord`. -/
theorem toSet_eq_preimage_dyadicCube (Q : DyadicEuclideanCube n) :
    Q.toCube.toSet = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' TauCeti.dyadicCube (-Q.scale) Q.coord := by
  ext x
  rw [EuclideanCube.mem_toSet_iff, Set.mem_preimage, TauCeti.dyadicCube_eq_pi, Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  rw [Set.mem_Ico, toCube_center_ofLp, toCube_side]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Two dyadic cubes of the same frequency scale `j` are disjoint iff their coordinates differ. -/
theorem disjoint_toSet_iff (j : ℤ) (m m' : Fin n → ℤ) :
    Disjoint (DyadicEuclideanCube.mk j m).toCube.toSet
      (DyadicEuclideanCube.mk j m').toCube.toSet ↔ m ≠ m' := by
  rw [toSet_eq_preimage_dyadicCube, toSet_eq_preimage_dyadicCube]
  have hsurj : Function.Surjective (@WithLp.ofLp 2 (Fin n → ℝ)) :=
    (WithLp.equiv 2 (Fin n → ℝ)).surjective
  rw [Set.disjoint_preimage_iff hsurj, TauCeti.disjoint_dyadicCube]

/-- The unique dyadic cube at scale `j : ℤ` containing `x : EuclideanSpace ℝ (Fin n)`. -/
def dyadicAt (n : ℕ) (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) : DyadicEuclideanCube n where
  scale := j
  coord := TauCeti.dyadicIndex (-j) x.ofLp

@[simp]
theorem dyadicAt_scale (n : ℕ) (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (dyadicAt n j x).scale = j := by
  rfl

/-- Every point `x ∈ ℝⁿ` belongs to `(dyadicAt n j x).toCube.toSet`. -/
theorem mem_dyadicAt (n : ℕ) (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (dyadicAt n j x).toCube.toSet := by
  rw [toSet_eq_preimage_dyadicCube]
  exact TauCeti.mem_dyadicCube_dyadicIndex (-j) x.ofLp

/-- Hyperplane-slice dyadic lift `Q(I, k) = I × [k ℓ(I), (k + 1) ℓ(I))` mapping a dyadic cube `I`
on `ℝⁿ` and vertical index `k : ℤ` to a dyadic cube on `ℝ^{n + 1}` of the same scale. -/
def dyadicSlice {m : ℕ} (I : DyadicEuclideanCube m) (k : ℤ) : DyadicEuclideanCube (m + 1) where
  scale := I.scale
  coord := Fin.snoc I.coord k

@[simp]
theorem dyadicSlice_scale {m : ℕ} (I : DyadicEuclideanCube m) (k : ℤ) :
    (dyadicSlice I k).scale = I.scale := by
  rfl

@[simp]
theorem dyadicSlice_side {m : ℕ} (I : DyadicEuclideanCube m) (k : ℤ) :
    (dyadicSlice I k).side = I.side := by
  rfl

end DyadicEuclideanCube

/-! ### Frazier–Jawerth–Roudenko Cube Comparison Factor `B_{a,b,c}(Q, R)` -/

section ComparisonFactor

variable {n : ℕ}

/-- The three-parameter **cube comparison factor**
`B_{a,b,c}(Q, R) = (1 + ℓ(R)/ℓ(Q))^a * (1 + ℓ(Q)/ℓ(R))^b * (1 + ‖x_Q - x_R‖ / max(ℓ(Q), ℓ(R)))^c`
governing relative size and relative distance between two Euclidean cubes `Q, R`. -/
def cubeComparisonFactor (a b c : ℝ) (Q R : EuclideanCube n) : ℝ :=
  (1 + R.side / Q.side) ^ a * (1 + Q.side / R.side) ^ b *
    (1 + ‖Q.center - R.center‖ / max Q.side R.side) ^ c

theorem cubeComparisonFactor_def (a b c : ℝ) (Q R : EuclideanCube n) :
    cubeComparisonFactor a b c Q R =
      (1 + R.side / Q.side) ^ a * (1 + Q.side / R.side) ^ b *
        (1 + ‖Q.center - R.center‖ / max Q.side R.side) ^ c := by
  rfl

/-- `B_{a,b,c}(Q, R)` is strictly positive for all real parameters `a, b, c : ℝ`. -/
theorem cubeComparisonFactor_pos (a b c : ℝ) (Q R : EuclideanCube n) :
    0 < cubeComparisonFactor a b c Q R := by
  rw [cubeComparisonFactor_def]
  have h1 : 0 < 1 + R.side / Q.side := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg R.side_nonneg Q.side_nonneg)
  have h2 : 0 < 1 + Q.side / R.side := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg Q.side_nonneg R.side_nonneg)
  have h3 : 0 < 1 + ‖Q.center - R.center‖ / max Q.side R.side :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (norm_nonneg _) (le_max_of_le_left Q.side_nonneg))
  positivity

/-- When `a, b, c ≥ 0`, `1 ≤ B_{a,b,c}(Q, R)`. -/
theorem one_le_cubeComparisonFactor {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (Q R : EuclideanCube n) : 1 ≤ cubeComparisonFactor a b c Q R := by
  rw [cubeComparisonFactor_def]
  have h1 : 1 ≤ (1 + R.side / Q.side) ^ a :=
    Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg R.side_nonneg Q.side_nonneg)) ha
  have h2 : 1 ≤ (1 + Q.side / R.side) ^ b :=
    Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg Q.side_nonneg R.side_nonneg)) hb
  have h3 : 1 ≤ (1 + ‖Q.center - R.center‖ / max Q.side R.side) ^ c :=
    Real.one_le_rpow (le_add_of_nonneg_right
      (div_nonneg (norm_nonneg _) (le_max_of_le_left Q.side_nonneg))) hc
  calc
    (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ (1 + R.side / Q.side) ^ a * (1 + Q.side / R.side) ^ b *
          (1 + ‖Q.center - R.center‖ / max Q.side R.side) ^ c := by
      gcongr

/-- Diagonal evaluation: `B_{a,b,c}(Q, Q) = 2 ^ (a + b)`. -/
@[simp]
theorem cubeComparisonFactor_self (a b c : ℝ) (Q : EuclideanCube n) :
    cubeComparisonFactor a b c Q Q = (2 : ℝ) ^ (a + b) := by
  rw [cubeComparisonFactor_def, div_self Q.side_ne_zero, sub_self, norm_zero, zero_div, add_zero,
    Real.one_rpow, mul_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_add two_pos]

/-- **Parameter-Swap Symmetry**: swapping `Q` and `R` swaps `a` and `b`:
`B_{a,b,c}(R, Q) = B_{b,a,c}(Q, R)`. -/
theorem cubeComparisonFactor_swap (a b c : ℝ) (Q R : EuclideanCube n) :
    cubeComparisonFactor a b c R Q = cubeComparisonFactor b a c Q R := by
  rw [cubeComparisonFactor_def, cubeComparisonFactor_def, norm_sub_rev, max_comm]
  ring

/-- Equal-side reduction: when `Q.side = R.side`,
`B_{a,b,c}(Q, R) = 2 ^ (a + b) * (1 + ‖Q.center - R.center‖ / Q.side) ^ c`. -/
theorem cubeComparisonFactor_of_side_eq (a b c : ℝ) {Q R : EuclideanCube n}
    (hside : Q.side = R.side) :
    cubeComparisonFactor a b c Q R =
      (2 : ℝ) ^ (a + b) * (1 + ‖Q.center - R.center‖ / Q.side) ^ c := by
  rw [cubeComparisonFactor_def, ← hside, div_self Q.side_ne_zero, max_self,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_add two_pos]

/-- **Dual-Norm Comparison Transfer**: If a cube-indexed family of extended quasi-norms
`ρ : EuclideanCube n → X → ℝ≥0∞` satisfies `ρ Q x ≤ C * B_{a,b,c}(Q, R) * ρ R x` (`0 < C`) for all
cubes `Q, R` and vectors `x : X`, then the dual norms on `StrongDual 𝕜 X` satisfy
`eDualNorm (ρ Q) x' ≤ C * B_{b,a,c}(Q, R) * eDualNorm (ρ R) x'`. -/
theorem eDualNorm_le_cubeComparisonFactor_swap {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ρ : EuclideanCube n → X → ℝ≥0∞) {a b c : ℝ} {C : ℝ≥0} (hC : 0 < C)
    (hbound : ∀ (Q R : EuclideanCube n) (x : X),
      ρ Q x ≤ (C : ℝ≥0∞) * ENNReal.ofReal (cubeComparisonFactor a b c Q R) * ρ R x)
    (Q R : EuclideanCube n) (x' : StrongDual 𝕜 X) :
    eDualNorm (ρ Q) x' ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (cubeComparisonFactor b a c Q R) * eDualNorm (ρ R) x' := by
  rw [← cubeComparisonFactor_swap a b c Q R]
  let K : ℝ≥0∞ := (C : ℝ≥0∞) * ENNReal.ofReal (cubeComparisonFactor a b c R Q)
  have hK0 : K ≠ 0 :=
    mul_ne_zero (by simpa using hC.ne')
      (ENNReal.ofReal_pos.mpr (cubeComparisonFactor_pos a b c R Q)).ne'
  have hKtop : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  rw [eDualNorm_def]
  refine iSup₂_le fun x hx ↦ ?_
  have hRQ : ρ R x ≤ K * ρ Q x := hbound R Q x
  calc
    ‖x' x‖ₑ / ρ Q x = (K * ‖x' x‖ₑ) / (K * ρ Q x) :=
      (ENNReal.mul_div_mul_left (‖x' x‖ₑ) (ρ Q x) hK0 hKtop).symm
    _ ≤ (K * ‖x' x‖ₑ) / ρ R x := ENNReal.div_le_div_left hRQ (K * ‖x' x‖ₑ)
    _ = K * (‖x' x‖ₑ / ρ R x) := by simp only [div_eq_mul_inv, mul_assoc]
    _ ≤ K * eDualNorm (ρ R) x' := by
      rw [eDualNorm_def]
      exact mul_le_mul_right (le_iSup₂ (f := fun (z : X) (_ : z ≠ 0) ↦ ‖x' z‖ₑ / ρ R z) x hx) K

end ComparisonFactor

end MeasureTheory
