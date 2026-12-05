module

public import PaperLib.Combinatorics.PlanarUnitDistanceDensity.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Croft's Turtle Construction and Lower Bounds on Unit-Distance-Free Density

Formalization of Croft's 1967 planar unit-distance-free set construction (`croftTile` and
`croftSet`) in `EuclideanSpace ℝ (Fin 2)` and the resulting explicit density lower bound `0.22936`:

1. **Croft's turtle tile and hexagonal lattice**: `croftHalfWidth` (`h = 483 / 1000`),
   the three strip directions `croftDir` (`(1, 0)`, `(1/2, √3/2)`, `(-1/2, √3/2)`), the open
   truncated disc `croftTile`, the hexagonal lattice step `croftLatticeStep` (`L = 1 + 2 h`),
   basis vectors `croftVec₀`, `croftVec₁`, and the periodic open set `croftSet`.
2. **Openness, measurability, disjointness, and unit-distance-freeness**:
   `isOpen_croftTile`, `isOpen_croftSet`, `measurableSet_croftSet`,
   `pairwise_disjoint_croftTile_translates` (using the Eisenstein norm `a² + ab + b² ≥ 1`), and
   `isUnitDistFree_croftSet` (handling `a² + ab + b² = 0`, `= 1`, and `≥ 3` since `2` is not
   represented).
3. **Volume lower bound on Croft's tile**: sixfold `π / 3`-rotational decomposition
   `B(0, 1/2) ⊆ croftTile ∪ ⋃ k, rot_k '' cap₀`, Tonelli integration of the circular cap `cap₀`,
   quadratic upper bound `√(1/4 - x²) ≤ t^(1/2) - (1/2) t^(3/2)` (`t = 1/2 - x`), and numerical
   verification `volume croftTile / ((√3 / 2) L²) > 22936 / 100000`.
4. **Upper density and finite independence ratio lower bounds**: fundamental-parallelogram
   covering inside `planarBall` and `planarSquare` yields `22936 / 100000 ≤ upperDensityBallNat
   croftSet` and `22936 / 100000 ≤ upperDensitySquareNat croftSet`, whence
   `croft_le_m1BallNat`, `croft_le_m1BallReal`, `croft_le_m1SquareNat`, `croft_le_m1SquareReal`,
   `croft_le_worstFiniteIndepRatio`, and `croft_mul_le_minUnitDistIndepNum`.

## Main declarations

- `EuclideanGeometry.croftHalfWidth`, `EuclideanGeometry.croftDir`, `EuclideanGeometry.croftTile`,
  `EuclideanGeometry.croftLatticeStep`, `EuclideanGeometry.croftVec₀`,
  `EuclideanGeometry.croftVec₁`, `EuclideanGeometry.croftSet`
- `EuclideanGeometry.isOpen_croftTile`, `EuclideanGeometry.isOpen_croftSet`,
  `EuclideanGeometry.measurableSet_croftSet`
- `EuclideanGeometry.pairwise_disjoint_croftTile_translates`,
  `EuclideanGeometry.isUnitDistFree_croftSet`
- `EuclideanGeometry.croftTile_volume_gt`, `EuclideanGeometry.croftTile_density_gt`
- `EuclideanGeometry.croft_le_upperDensityBallNat`,
  `EuclideanGeometry.croft_le_upperDensitySquareNat`
- `EuclideanGeometry.croft_le_m1BallNat`, `EuclideanGeometry.croft_le_m1BallReal`,
  `EuclideanGeometry.croft_le_m1SquareNat`, `EuclideanGeometry.croft_le_m1SquareReal`,
  `EuclideanGeometry.croft_le_worstFiniteIndepRatio`,
  `EuclideanGeometry.croft_mul_le_minUnitDistIndepNum`
-/

public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Croft's turtle tile, hexagonal lattice, and periodic unit-distance-free set -/

section CroftDefinitions

/-- Half-width `483 / 1000` of the three central strips defining Croft's turtle tile. -/
@[expose] noncomputable def croftHalfWidth : ℝ := 483 / 1000

theorem croftHalfWidth_def : croftHalfWidth = 483 / 1000 := rfl

/-- The three unit strip-normal directions at angles `0`, `π / 3`, and `2π / 3` used in
Croft's turtle tile. -/
@[expose] noncomputable def croftDir : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2], !₂[-1 / 2, Real.sqrt 3 / 2]]

theorem croftDir_def :
    croftDir = ![!₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2], !₂[-1 / 2, Real.sqrt 3 / 2]] := rfl

@[simp, grind =] theorem croftDir_zero : croftDir 0 = !₂[1, 0] := rfl

@[simp, grind =] theorem croftDir_one : croftDir 1 = !₂[1 / 2, Real.sqrt 3 / 2] := rfl

@[simp, grind =] theorem croftDir_two : croftDir 2 = !₂[-1 / 2, Real.sqrt 3 / 2] := rfl

private lemma norm_sq_toLp_two (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]

@[simp] theorem norm_croftDir (k : Fin 3) : ‖croftDir k‖ = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  have hsq : ‖croftDir k‖ ^ 2 = 1 := by
    rcases hk with rfl | rfl | rfl
    · rw [croftDir_zero, norm_sq_toLp_two]; norm_num
    · rw [croftDir_one, norm_sq_toLp_two]; linear_combination 1 / 4 * h3
    · rw [croftDir_two, norm_sq_toLp_two]; linear_combination 1 / 4 * h3
  nlinarith [norm_nonneg (croftDir k)]

/-- Croft's open turtle tile: the open disc `B(0, 1 / 2)` intersected with the three open strips
`|⟪x, croftDir k⟫_ℝ| < 483 / 1000`. -/
@[expose] noncomputable def croftTile : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 (1 / 2) ∩
    ⋂ k : Fin 3, { x : EuclideanSpace ℝ (Fin 2) | |⟪x, croftDir k⟫_ℝ| < croftHalfWidth }

theorem croftTile_def : croftTile = Metric.ball 0 (1 / 2) ∩
    ⋂ k : Fin 3, { x : EuclideanSpace ℝ (Fin 2) | |⟪x, croftDir k⟫_ℝ| < croftHalfWidth } := rfl

theorem mem_croftTile_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ croftTile ↔ ‖x‖ < 1 / 2 ∧ ∀ k : Fin 3, |⟪x, croftDir k⟫_ℝ| < croftHalfWidth := by
  simp [croftTile_def, dist_zero_right]

/-- Croft's turtle tile is contained in the centered open disc of radius `1 / 2`. -/
theorem croftTile_subset_ball_half :
    croftTile ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := Set.inter_subset_left

/-- Hexagonal lattice step `L = 1 + 2 * (483 / 1000) = 1966 / 1000`. -/
@[expose] noncomputable def croftLatticeStep : ℝ := 1 + 2 * croftHalfWidth

theorem croftLatticeStep_def : croftLatticeStep = 1 + 2 * croftHalfWidth := rfl

/-- Exact rational value `1966 / 1000` of `croftLatticeStep`. -/
@[simp, grind =] theorem croftLatticeStep_eq : croftLatticeStep = 1966 / 1000 := by
  rw [croftLatticeStep_def, croftHalfWidth_def]; norm_num

/-- First hexagonal lattice basis vector `L • (1, 0)`. -/
@[expose] noncomputable def croftVec₀ : EuclideanSpace ℝ (Fin 2) := croftLatticeStep • croftDir 0

theorem croftVec₀_def : croftVec₀ = croftLatticeStep • croftDir 0 := rfl

/-- Second hexagonal lattice basis vector `L • (1 / 2, √3 / 2)`. -/
@[expose] noncomputable def croftVec₁ : EuclideanSpace ℝ (Fin 2) := croftLatticeStep • croftDir 1

theorem croftVec₁_def : croftVec₁ = croftLatticeStep • croftDir 1 := rfl

/-- Croft's periodic unit-distance-free planar set, obtained by translating `croftTile` over the
hexagonal lattice `ℤ • croftVec₀ + ℤ • croftVec₁`. -/
@[expose] noncomputable def croftSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ (a : ℤ) (b : ℤ), (fun x ↦ x + a • croftVec₀ + b • croftVec₁) '' croftTile

theorem croftSet_def :
    croftSet = ⋃ (a : ℤ) (b : ℤ), (fun x ↦ x + a • croftVec₀ + b • croftVec₁) '' croftTile :=
  rfl

theorem mem_croftSet_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ croftSet ↔ ∃ a b : ℤ, ∃ x ∈ croftTile, x + a • croftVec₀ + b • croftVec₁ = y := by
  simp [croftSet_def]

private lemma translate_croftTile_eq (v : EuclideanSpace ℝ (Fin 2)) :
    (fun x ↦ x + v) '' croftTile = (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - v) ⁻¹' croftTile := by
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y - v, hy, sub_add_cancel y v⟩⟩
  rw [Set.mem_preimage]; rwa [show y - v = x by dsimp only at hxy; rw [← hxy]; abel]

/-- Croft's turtle tile is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_croftTile : IsOpen croftTile := by
  rw [croftTile_def]
  refine Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun k ↦ ?_)
  exact isOpen_lt ((continuous_id.inner (continuous_const : Continuous
    fun _ : EuclideanSpace ℝ (Fin 2) ↦ croftDir k)).abs) continuous_const

/-- Croft's periodic set is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_croftSet : IsOpen croftSet := by
  rw [croftSet_def]
  refine isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦ ?_
  rw [show (fun x ↦ x + a • croftVec₀ + b • croftVec₁) '' croftTile =
      (fun x ↦ x + (a • croftVec₀ + b • croftVec₁)) '' croftTile by ext y; simp [add_assoc],
    translate_croftTile_eq]
  exact isOpen_croftTile.preimage (continuous_id.sub continuous_const)

/-- Croft's periodic set is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_croftSet : MeasurableSet croftSet := isOpen_croftSet.measurableSet

end CroftDefinitions

/-! ### Lattice norm estimates, pairwise disjointness, and unit-distance-freeness -/

section UnitDistFreeProof

private lemma croft_lattice_coords (a b : ℤ) :
    a • croftVec₀ + b • croftVec₁ = !₂[croftLatticeStep * ((a : ℝ) + (b : ℝ) / 2),
      croftLatticeStep * (Real.sqrt 3 / 2 * (b : ℝ))] := by
  ext i
  rw [PiLp.add_apply, croftVec₀_def, croftVec₁_def,
    ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  fin_cases i <;> simp <;> ring

private lemma norm_sq_croftLattice (a b : ℤ) :
    ‖a • croftVec₀ + b • croftVec₁‖ ^ 2 =
      croftLatticeStep ^ 2 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [croft_lattice_coords, norm_sq_toLp_two]
  linear_combination 1 / 4 * croftLatticeStep ^ 2 * (b : ℝ) ^ 2 * h3

private lemma int_hex_quad_cases {a b : ℤ} (h : (a, b) ≠ (0, 0)) :
    a ^ 2 + a * b + b ^ 2 = 1 ∨ 3 ≤ a ^ 2 + a * b + b ^ 2 := by
  have h4 : 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
  have hpos : 1 ≤ a ^ 2 + a * b + b ^ 2 := by
    by_contra! hle
    have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a + b)]
    subst hb0
    exact h (Prod.ext (by nlinarith) rfl)
  by_cases h1 : a ^ 2 + a * b + b ^ 2 = 1
  · exact Or.inl h1
  · refine Or.inr ?_; by_contra! hlt
    have h2 : a ^ 2 + a * b + b ^ 2 = 2 := by omega
    have hb1 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a + b)]
    have hb2 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
    interval_cases b
    · have ha1 : -1 ≤ a := (by nlinarith); have ha2 : a ≤ 2 := (by nlinarith)
      interval_cases a <;> norm_num at h2
    · have ha1 : -1 ≤ a := (by nlinarith); have ha2 : a ≤ 1 := (by nlinarith)
      interval_cases a <;> norm_num at h2
    · have ha1 : -2 ≤ a := (by nlinarith); have ha2 : a ≤ 1 := (by nlinarith)
      interval_cases a <;> norm_num at h2

private lemma inner_croftDir_self (k : Fin 3) : ⟪croftDir k, croftDir k⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_croftDir, one_pow]

private lemma croftVec_sub_eq : croftVec₁ - croftVec₀ = croftLatticeStep • croftDir 2 := by
  ext i; rw [PiLp.sub_apply, croftVec₀_def, croftVec₁_def]
  fin_cases i
  · simp; ring
  · simp

private lemma hex_quad_eq_one_proj {a b : ℤ} (h : a ^ 2 + a * b + b ^ 2 = 1) :
    ∃ k : Fin 3, |⟪a • croftVec₀ + b • croftVec₁, croftDir k⟫_ℝ| = croftLatticeStep := by
  have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 := by linear_combination 4 * h
  have hb1 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a + b)]
  have hb2 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
  have hL : 0 ≤ croftLatticeStep := by rw [croftLatticeStep_eq]; norm_num
  interval_cases b
  · have ha1 : 0 ≤ a := by nlinarith
    have ha2 : a ≤ 1 := by nlinarith
    interval_cases a
    · refine ⟨1, ?_⟩
      simp only [zero_smul, neg_one_smul, zero_add, inner_neg_left, abs_neg]
      rw [croftVec₁_def, real_inner_smul_left, inner_croftDir_self, mul_one, abs_of_nonneg hL]
    · refine ⟨2, ?_⟩
      have hw : (1 : ℤ) • croftVec₀ + (-1 : ℤ) • croftVec₁ = -(croftLatticeStep • croftDir 2) := by
        rw [one_smul, neg_one_smul, ← sub_eq_add_neg, ← neg_sub, croftVec_sub_eq]
      rw [hw, inner_neg_left, abs_neg, real_inner_smul_left, inner_croftDir_self, mul_one,
        abs_of_nonneg hL]
  · have ha1 : -1 ≤ a := by nlinarith
    have ha2 : a ≤ 1 := by nlinarith
    interval_cases a
    · refine ⟨0, ?_⟩
      simp only [zero_smul, add_zero, neg_one_smul, inner_neg_left, abs_neg]
      rw [croftVec₀_def, real_inner_smul_left, inner_croftDir_self, mul_one, abs_of_nonneg hL]
    · norm_num at h
    · refine ⟨0, ?_⟩
      simp only [zero_smul, add_zero, one_smul]
      rw [croftVec₀_def, real_inner_smul_left, inner_croftDir_self, mul_one, abs_of_nonneg hL]
  · have ha1 : -1 ≤ a := by nlinarith
    have ha2 : a ≤ 0 := by nlinarith
    interval_cases a
    · refine ⟨2, ?_⟩
      have hw : (-1 : ℤ) • croftVec₀ + (1 : ℤ) • croftVec₁ = croftLatticeStep • croftDir 2 := by
        rw [one_smul, neg_one_smul, neg_add_eq_sub, croftVec_sub_eq]
      rw [hw, real_inner_smul_left, inner_croftDir_self, mul_one, abs_of_nonneg hL]
    · refine ⟨1, ?_⟩
      simp only [zero_smul, zero_add, one_smul]
      rw [croftVec₁_def, real_inner_smul_left, inner_croftDir_self, mul_one, abs_of_nonneg hL]

/-- Lattice translates of `croftTile` by distinct pairs `(a, b) ≠ (a', b')` in `ℤ × ℤ` are
pairwise disjoint. -/
theorem pairwise_disjoint_croftTile_translates :
    Pairwise fun p q : ℤ × ℤ ↦
      Disjoint ((fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) '' croftTile)
        ((fun x ↦ x + q.1 • croftVec₀ + q.2 • croftVec₁) '' croftTile) := by
  intro p q hpq
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyEq⟩
  dsimp only at hyEq
  have hw_eq : (p.1 - q.1) • croftVec₀ + (p.2 - q.2) • croftVec₁ = y - x := by
    rw [sub_smul, sub_smul]
    calc p.1 • croftVec₀ - q.1 • croftVec₀ + (p.2 • croftVec₁ - q.2 • croftVec₁)
        = (x + p.1 • croftVec₀ + p.2 • croftVec₁) - (x + q.1 • croftVec₀ + q.2 • croftVec₁) := by
            abel
      _ = (y + q.1 • croftVec₀ + q.2 • croftVec₁) - (x + q.1 • croftVec₀ + q.2 • croftVec₁) := by
            rw [← hyEq]
      _ = y - x := by abel
  have hpq' : (p.1 - q.1, p.2 - q.2) ≠ (0, 0) := fun h ↦ by
    apply hpq; ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> omega
  have hquad : (1 : ℝ) ≤ ((p.1 - q.1 : ℤ) : ℝ) ^ 2 + (p.1 - q.1 : ℤ) * (p.2 - q.2 : ℤ) +
      ((p.2 - q.2 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast (match int_hex_quad_cases hpq' with
      | Or.inl h1 => h1.ge | Or.inr h3 => by omega)
  have hw_gt : 1 < ‖(p.1 - q.1) • croftVec₀ + (p.2 - q.2) • croftVec₁‖ ^ 2 := by
    rw [norm_sq_croftLattice]
    have hL : 1 < croftLatticeStep ^ 2 := by rw [croftLatticeStep_eq]; norm_num
    nlinarith [sq_nonneg ((p.1 - q.1 : ℤ) : ℝ)]
  have hyx_lt : ‖y - x‖ < 1 := by
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ < 1 / 2 + 1 / 2 := add_lt_add (mem_croftTile_iff.mp hy).1 (mem_croftTile_iff.mp hx).1
      _ = 1 := by norm_num
  have hyx_sq_lt : ‖y - x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (y - x)]
  rw [hw_eq] at hw_gt; linarith

/-- Croft's periodic set `croftSet` is unit-distance-free in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnitDistFree_croftSet : IsUnitDistFree croftSet := by
  rw [isUnitDistFree_iff]
  intro x' hx' y' hy'
  obtain ⟨a, b, x, hx, rfl⟩ := mem_croftSet_iff.mp hx'
  obtain ⟨a', b', y, hy, rfl⟩ := mem_croftSet_iff.mp hy'
  let da := a - a'
  let db := b - b'
  let w := da • croftVec₀ + db • croftVec₁
  let dvec := (x + a • croftVec₀ + b • croftVec₁) - (y + a' • croftVec₀ + b' • croftVec₁)
  have hdiff : dvec = w + (x - y) := by simp only [dvec, w, da, db, sub_smul]; abel
  by_cases h0 : (da, db) = (0, 0)
  · obtain ⟨hda, hdb⟩ := Prod.mk.inj h0
    have hw0 : w = 0 := by simp [w, hda, hdb]
    have hfree := isUnitDistFree_ball_half (0 : EuclideanSpace ℝ (Fin 2))
      x (croftTile_subset_ball_half hx) y (croftTile_subset_ball_half hy)
    simpa [dist_eq_norm, dvec, hdiff, hw0] using hfree
  · rcases int_hex_quad_cases h0 with h1 | h3
    · obtain ⟨k, hk⟩ := hex_quad_eq_one_proj h1
      have hx_k := (mem_croftTile_iff.mp hx).2 k
      have hy_k := (mem_croftTile_iff.mp hy).2 k
      have hinner_eq : ⟪w, croftDir k⟫_ℝ =
          ⟪dvec, croftDir k⟫_ℝ - ⟪x, croftDir k⟫_ℝ + ⟪y, croftDir k⟫_ℝ := by
        conv_rhs => rw [hdiff, inner_add_left, inner_sub_left]
        ring
      have htri : |⟪w, croftDir k⟫_ℝ| ≤
          |⟪dvec, croftDir k⟫_ℝ| + |⟪x, croftDir k⟫_ℝ| + |⟪y, croftDir k⟫_ℝ| := by
        rw [hinner_eq]
        linarith [abs_add_le (⟪dvec, croftDir k⟫_ℝ - ⟪x, croftDir k⟫_ℝ) ⟪y, croftDir k⟫_ℝ,
          abs_sub ⟪dvec, croftDir k⟫_ℝ ⟪x, croftDir k⟫_ℝ]
      have hL : croftLatticeStep - 2 * croftHalfWidth = 1 := by rw [croftLatticeStep_def]; ring
      have hproj_gt : 1 < |⟪dvec, croftDir k⟫_ℝ| := by linarith
      have hcs : |⟪dvec, croftDir k⟫_ℝ| ≤ dist (x + a • croftVec₀ + b • croftVec₁)
          (y + a' • croftVec₀ + b' • croftVec₁) := by
        rw [dist_eq_norm]
        simpa [dvec, norm_croftDir] using abs_real_inner_le_norm dvec (croftDir k)
      linarith
    · have h3r : (3 : ℝ) ≤ (da : ℝ) ^ 2 + (da : ℝ) * (db : ℝ) + (db : ℝ) ^ 2 := by
        exact_mod_cast h3
      have hw_sq : 4 < ‖w‖ ^ 2 := by
        dsimp only [w]; rw [norm_sq_croftLattice]
        have hL : (4 : ℝ) < 3 * croftLatticeStep ^ 2 := by rw [croftLatticeStep_eq]; norm_num
        nlinarith [sq_nonneg croftLatticeStep]
      have hw_gt : 2 < ‖w‖ := by nlinarith [norm_nonneg w]
      have hxy_lt : ‖x - y‖ < 1 := (norm_sub_le x y).trans_lt (by
        linarith [(mem_croftTile_iff.mp hx).1, (mem_croftTile_iff.mp hy).1])
      have htri : ‖w‖ ≤ ‖w + (x - y)‖ + ‖x - y‖ := by
        have h := norm_sub_le (w + (x - y)) (x - y)
        rwa [add_sub_cancel_right] at h
      have hdist_gt : 1 < dist (x + a • croftVec₀ + b • croftVec₁)
          (y + a' • croftVec₀ + b' • croftVec₁) := by
        rw [dist_eq_norm, show (x + a • croftVec₀ + b • croftVec₁) -
            (y + a' • croftVec₀ + b' • croftVec₁) = dvec from rfl, hdiff]
        linarith
      linarith

end UnitDistFreeProof

/-! ### Volume lower bound on Croft's turtle tile via rotational symmetry and Tonelli -/

section TileVolume

private noncomputable def croftRot :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := fun v ↦ !₂[1 / 2 * v 0 - Real.sqrt 3 / 2 * v 1,
        Real.sqrt 3 / 2 * v 0 + 1 / 2 * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun v ↦ !₂[1 / 2 * v 0 + Real.sqrt 3 / 2 * v 1,
        -(Real.sqrt 3 / 2) * v 0 + 1 / 2 * v 1]
      left_inv := fun v ↦ by
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        ext i; fin_cases i <;> simp <;>
          [linear_combination 1 / 4 * v 0 * h3; linear_combination 1 / 4 * v 1 * h3]
      right_inv := fun v ↦ by
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        ext i; fin_cases i <;> simp <;>
          [linear_combination 1 / 4 * v 0 * h3; linear_combination 1 / 4 * v 1 * h3] }
  norm_map' v := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1; simp only [Fin.isValue, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) / 4 * h3

@[simp] private lemma croftRot_apply (v : EuclideanSpace ℝ (Fin 2)) :
    croftRot v = !₂[1 / 2 * v 0 - Real.sqrt 3 / 2 * v 1,
      Real.sqrt 3 / 2 * v 0 + 1 / 2 * v 1] := rfl

private noncomputable def croftRotPow :
    ℕ → (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  | 0 => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  | n + 1 => (croftRotPow n).trans croftRot

private lemma croftRotPow_croftDir_zero :
    (croftRotPow 0 (croftDir 0) = croftDir 0) ∧ (croftRotPow 1 (croftDir 0) = croftDir 1) ∧
    (croftRotPow 2 (croftDir 0) = croftDir 2) ∧ (croftRotPow 3 (croftDir 0) = -croftDir 0) ∧
    (croftRotPow 4 (croftDir 0) = -croftDir 1) ∧ (croftRotPow 5 (croftDir 0) = -croftDir 2) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr0 : croftRot (croftDir 0) = croftDir 1 := by ext i; fin_cases i <;> simp
  have hr1 : croftRot (croftDir 1) = croftDir 2 := by
    rw [croftDir_one, croftRot_apply, croftDir_two]
    congr 1; funext i; fin_cases i
    · change 1 / 2 * (1 / 2) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = -1 / 2
      rw [show Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 4 by ring, h3]
      norm_num
    · change Real.sqrt 3 / 2 * (1 / 2) + 1 / 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 / 2; ring
  have hr2 : croftRot (croftDir 2) = -croftDir 0 := by
    rw [croftDir_two, croftRot_apply, croftDir_zero]
    ext i; fin_cases i
    · change 1 / 2 * (-1 / 2) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = -(1 : ℝ)
      rw [show Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 4 by ring, h3]
      norm_num
    · change Real.sqrt 3 / 2 * (-1 / 2) + 1 / 2 * (Real.sqrt 3 / 2) = -(0 : ℝ); ring
  have hpow0 : croftRotPow 0 (croftDir 0) = croftDir 0 := rfl
  have hpow1 : croftRotPow 1 (croftDir 0) = croftDir 1 := hr0
  have hpow2 : croftRotPow 2 (croftDir 0) = croftDir 2 := by
    change croftRot (croftRotPow 1 (croftDir 0)) = croftDir 2; rw [hpow1, hr1]
  have hpow3 : croftRotPow 3 (croftDir 0) = -croftDir 0 := by
    change croftRot (croftRotPow 2 (croftDir 0)) = -croftDir 0; rw [hpow2, hr2]
  have hpow4 : croftRotPow 4 (croftDir 0) = -croftDir 1 := by
    change croftRot (croftRotPow 3 (croftDir 0)) = -croftDir 1; rw [hpow3, map_neg, hr0]
  have hpow5 : croftRotPow 5 (croftDir 0) = -croftDir 2 := by
    change croftRot (croftRotPow 4 (croftDir 0)) = -croftDir 2; rw [hpow4, map_neg, hr1]
  exact ⟨hpow0, hpow1, hpow2, hpow3, hpow4, hpow5⟩

private noncomputable def croftCap : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) | croftHalfWidth ≤ x 0 }

private lemma measurableSet_croftCap : MeasurableSet croftCap :=
  Metric.isOpen_ball.measurableSet.inter
    (measurableSet_le measurable_const ((PiLp.continuous_apply 2 _ 0).measurable))

private lemma inner_croftDir_zero (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, croftDir 0⟫_ℝ = x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

private lemma ball_half_subset_croftTile_union_caps :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
      croftTile ∪ ⋃ k : Fin 6, (croftRotPow k.val) '' croftCap := by
  intro x hx
  by_cases htile : x ∈ croftTile
  · exact Or.inl htile
  · refine Or.inr ?_
    have hx_norm : ‖x‖ < 1 / 2 := by simpa [dist_zero_right] using Metric.mem_ball.mp hx
    have hnot : ¬ ∀ j : Fin 3, |⟪x, croftDir j⟫_ℝ| < croftHalfWidth := fun hall ↦
      htile (mem_croftTile_iff.mpr ⟨hx_norm, hall⟩)
    rw [not_forall] at hnot; obtain ⟨j, hj⟩ := hnot; rw [not_lt] at hj
    have hmem_cap : ∀ k : Fin 6,
        croftHalfWidth ≤ ⟪x, croftRotPow k.val (croftDir 0)⟫_ℝ →
        x ∈ (croftRotPow k.val) '' croftCap := fun k hk ↦ by
      refine ⟨(croftRotPow k.val).symm x, ⟨?_, ?_⟩, (croftRotPow k.val).apply_symm_apply x⟩
      · simpa [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx_norm
      · rw [← inner_croftDir_zero, LinearIsometryEquiv.inner_map_eq_flip,
          LinearIsometryEquiv.symm_symm]
        exact hk
    rcases le_abs.mp hj with hj_pos | hj_neg
    · fin_cases j
      · exact Set.mem_iUnion.mpr ⟨0, hmem_cap 0 (croftRotPow_croftDir_zero.1.symm ▸ hj_pos)⟩
      · exact Set.mem_iUnion.mpr ⟨1, hmem_cap 1 (croftRotPow_croftDir_zero.2.1.symm ▸ hj_pos)⟩
      · exact Set.mem_iUnion.mpr ⟨2, hmem_cap 2 (croftRotPow_croftDir_zero.2.2.1.symm ▸ hj_pos)⟩
    · have hneg : ∀ (k : Fin 6) (j0 : Fin 3),
          croftRotPow k.val (croftDir 0) = -croftDir j0 →
          croftHalfWidth ≤ -⟪x, croftDir j0⟫_ℝ → x ∈ ⋃ m : Fin 6, (croftRotPow m.val) '' croftCap :=
        fun k j0 hk hj0 ↦ Set.mem_iUnion.mpr ⟨k, hmem_cap k (by
          rw [hk, inner_neg_right]; exact hj0)⟩
      fin_cases j
      · exact hneg 3 0 croftRotPow_croftDir_zero.2.2.2.1 hj_neg
      · exact hneg 4 1 croftRotPow_croftDir_zero.2.2.2.2.1 hj_neg
      · exact hneg 5 2 croftRotPow_croftDir_zero.2.2.2.2.2 hj_neg

private lemma volume_ball_half_le_croftTile_add_six_caps :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))).toReal ≤
      (volume croftTile).toReal + 6 * (volume croftCap).toReal := by
  have hball_ne : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) ≠ ⊤ := by
    simpa [planarBall_def] using volume_planarBall_ne_top (1 / 2)
  have htile_ne : volume croftTile ≠ ⊤ :=
    ne_top_of_le_ne_top hball_ne (measure_mono croftTile_subset_ball_half)
  have hcap_ne : volume croftCap ≠ ⊤ :=
    ne_top_of_le_ne_top hball_ne (measure_mono fun _ h ↦ h.1)
  have hrot_vol : ∀ k : Fin 6, volume ((croftRotPow k.val) '' croftCap) = volume croftCap := by
    intro k
    have himg : (croftRotPow k.val) '' croftCap = (croftRotPow k.val).symm ⁻¹' croftCap := by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (by simpa using hx),
        fun hy ↦ ⟨_, hy, (croftRotPow k.val).apply_symm_apply y⟩⟩
    rw [himg]
    exact (croftRotPow k.val).symm.measurePreserving.measure_preimage
      measurableSet_croftCap.nullMeasurableSet
  have hmeas : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) ≤
      volume croftTile + 6 * volume croftCap := by
    refine (measure_mono ball_half_subset_croftTile_union_caps).trans ((measure_union_le _ _).trans
      ((add_le_add_right (measure_iUnion_fintype_le _ _) _).trans_eq ?_))
    simp_rw [hrot_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨htile_ne, ENNReal.mul_ne_top (by norm_num) hcap_ne⟩) hmeas
  rwa [ENNReal.toReal_add htile_ne (ENNReal.mul_ne_top (by norm_num) hcap_ne),
    ENNReal.toReal_mul, show (6 : ENNReal).toReal = 6 by norm_num] at hreal

private lemma volume_croftCap_eq_lintegral :
    volume croftCap =
      ∫⁻ x in Set.Ioc croftHalfWidth (1 / 2), ENNReal.ofReal (2 * Real.sqrt (1 / 4 - x ^ 2)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1 / 4 ∧ croftHalfWidth ≤ p.1 }
  have hS_meas : MeasurableSet S :=
    (isOpen_Iio.preimage ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet.inter
      (isClosed_Ici.preimage continuous_fst).measurableSet
  have hpre : croftCap = e ⁻¹' S := by
    ext x
    have hnorm : ‖x‖ < 1 / 2 ↔ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 < 1 / 4 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        ← sq_lt_sq₀ (norm_nonneg x) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    simp only [croftCap, Metric.mem_ball, dist_zero_right, Set.mem_preimage, S]
    change (‖x‖ < 1 / 2 ∧ croftHalfWidth ≤ x.ofLp 0) ↔
      (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 < 1 / 4 ∧ croftHalfWidth ≤ x.ofLp 0)
    rw [hnorm]
  rw [hpre, he.measure_preimage hS_meas.nullMeasurableSet]
  change (volume.prod volume) S = _
  rw [Measure.prod_apply hS_meas]
  have hhalf_nn : (0 : ℝ) ≤ croftHalfWidth := by rw [croftHalfWidth_def]; norm_num
  have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      (Set.Ico croftHalfWidth (1 / 2)).indicator
        (fun t ↦ ENNReal.ofReal (2 * Real.sqrt (1 / 4 - t ^ 2))) x := fun x ↦ by
    by_cases hx : x ∈ Set.Ico croftHalfWidth (1 / 2)
    · rw [Set.indicator_of_mem hx]
      have hx_nn : 0 ≤ x := hhalf_nn.trans hx.1
      have hpos : 0 < 1 / 4 - x ^ 2 := by nlinarith [hx.2]
      have hset : Prod.mk x ⁻¹' S =
          Set.Ioo (-Real.sqrt (1 / 4 - x ^ 2)) (Real.sqrt (1 / 4 - x ^ 2)) := by
        ext y; simp only [Set.mem_preimage, S, Set.mem_Ioo, ← abs_lt]
        rw [← Real.sqrt_sq_eq_abs y, Real.sqrt_lt_sqrt_iff (sq_nonneg y)]
        exact ⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, hx.1⟩⟩
      rw [hset, Real.volume_Ioo]; congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' S = ∅ := by
        ext y; simp only [Set.mem_preimage, S, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hlt, hle⟩
        have hxge : 1 / 2 ≤ x := not_lt.mp fun h ↦ hx ⟨hle, h⟩
        nlinarith [sq_nonneg y]
      rw [hempty, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Ico, MeasureTheory.restrict_Ico_eq_restrict_Ioc]

private lemma volume_croftCap_toReal_le : (volume croftCap).toReal ≤ 2941 / 1000000 := by
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ 2 * Real.sqrt (1 / 4 - x ^ 2)) volume
      croftHalfWidth (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hle_ab : croftHalfWidth ≤ 1 / 2 := by rw [croftHalfWidth_def]; norm_num
  have heq : volume croftCap =
      ENNReal.ofReal (∫ x in croftHalfWidth..(1 / 2), 2 * Real.sqrt (1 / 4 - x ^ 2)) := by
    rw [volume_croftCap_eq_lintegral, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_ab).mp hint1)
      (ae_of_all _ fun _ ↦ by positivity), intervalIntegral.integral_of_le hle_ab]
  have hnonneg : 0 ≤ ∫ x in croftHalfWidth..(1 / 2), 2 * Real.sqrt (1 / 4 - x ^ 2) :=
    intervalIntegral.integral_nonneg hle_ab fun _ _ ↦ by positivity
  have htoReal : (volume croftCap).toReal =
      2 * ∫ x in croftHalfWidth..(1 / 2), Real.sqrt (1 / 4 - x ^ 2) := by
    rw [heq, ENNReal.toReal_ofReal hnonneg, intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ) - (1 / 2 : ℝ) * t ^ (3 / 2 : ℝ)
  have hcont_g : Continuous (fun x : ℝ ↦ g (1 / 2 - x)) :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)).sub
      (continuous_const.mul
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)))
  have hpoint : ∀ x ∈ Set.Icc croftHalfWidth (1 / 2),
      Real.sqrt (1 / 4 - x ^ 2) ≤ g (1 / 2 - x) := fun x hx ↦ by
    let t := 1 / 2 - x
    have ht0 : 0 ≤ t := sub_nonneg.mpr hx.2
    have ht_le : t ≤ 17 / 1000 := by
      have h1 := hx.1; rw [croftHalfWidth_def] at h1; dsimp only [t]; linarith
    have hsq_le : 1 / 4 - x ^ 2 ≤ t * (1 - t / 2) ^ 2 := by
      have hid : 1 / 4 - x ^ 2 = t * (1 - t) := by dsimp only [t]; ring
      rw [hid]; nlinarith [sq_nonneg t]
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    have hrhs : Real.sqrt (t * (1 - t / 2) ^ 2) = g t := by
      rw [Real.sqrt_mul ht0, Real.sqrt_sq (by linarith), Real.sqrt_eq_rpow]
      dsimp only [g]
      rcases eq_or_lt_of_le ht0 with h0 | htpos
      · rw [← h0]; simp
      · have h32 : t * t ^ (1 / 2 : ℝ) = t ^ (3 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one t]
          rw [← Real.rpow_add htpos]; norm_num
        linarith
    exact hsqrt_le.trans_eq hrhs
  have hmono : ∫ x in croftHalfWidth..(1 / 2), Real.sqrt (1 / 4 - x ^ 2) ≤
      ∫ x in croftHalfWidth..(1 / 2), g (1 / 2 - x) :=
    intervalIntegral.integral_mono_on hle_ab
      ((Continuous.sqrt (by fun_prop)).intervalIntegrable _ _)
      (hcont_g.intervalIntegrable _ _) hpoint
  have hcomp : ∫ x in croftHalfWidth..(1 / 2), g (1 / 2 - x) =
      ∫ t in (0 : ℝ)..(17 / 1000), g t := by
    rw [intervalIntegral.integral_comp_sub_left g (1 / 2)]
    congr 1 <;> [norm_num; (rw [croftHalfWidth_def]; norm_num)]
  have heval : ∫ t in (0 : ℝ)..(17 / 1000), g t =
      (2 / 3 : ℝ) * (17 / 1000 : ℝ) ^ (3 / 2 : ℝ) -
        (1 / 5 : ℝ) * (17 / 1000 : ℝ) ^ (5 / 2 : ℝ) := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) volume 0 (17 / 1000) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (3 / 2 : ℝ)) volume
        0 (17 / 1000) :=
      (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).intervalIntegrable _ _
    dsimp only [g]
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    ring_nf
  have hsqrt_u : Real.sqrt (17 / 1000) < 130385 / 1000000 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hu32 : (17 / 1000 : ℝ) ^ (3 / 2 : ℝ) = (17 / 1000) * Real.sqrt (17 / 1000) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num)]
    simp
  have hu52 : (17 / 1000 : ℝ) ^ (5 / 2 : ℝ) = (17 / 1000) ^ 2 * Real.sqrt (17 / 1000) := by
    rw [Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num)]
    simp
  have hnum : (2 / 3 : ℝ) * (17 / 1000 : ℝ) ^ (3 / 2 : ℝ) -
      (1 / 5 : ℝ) * (17 / 1000 : ℝ) ^ (5 / 2 : ℝ) ≤ 14705 / 10000000 := by
    rw [hu32, hu52]
    have hcoeff : (2 / 3 : ℝ) * (17 / 1000) - (1 / 5 : ℝ) * (17 / 1000) ^ 2 =
        169133 / 15000000 := by norm_num
    nlinarith
  linarith [htoReal, hmono, hcomp, heval, hnum]

/-- Volume lower bound on Croft's turtle tile:
`(22936 / 100000) * ((√3 / 2) * croftLatticeStep²) < (volume croftTile).toReal`. -/
theorem croftTile_volume_gt :
    (22936 : ℝ) / 100000 * (Real.sqrt 3 / 2 * croftLatticeStep ^ 2) <
      (volume croftTile).toReal := by
  have hball : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))).toReal =
      Real.pi * (1 / 2) ^ 2 := by
    simpa [planarBall_def] using volume_planarBall_toReal (r := (1 / 2 : ℝ)) (by norm_num)
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have htile_gt : (0.7677519 : ℝ) < (volume croftTile).toReal := by
    have hle := volume_ball_half_le_croftTile_add_six_caps
    have hcap := volume_croftCap_toReal_le
    rw [hball] at hle; linarith
  have hsqrt3 : Real.sqrt 3 < 1732051 / 1000000 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hfund_lt : Real.sqrt 3 / 2 * croftLatticeStep ^ 2 < 3347324 / 1000000 := by
    rw [croftLatticeStep_eq]; nlinarith
  have hprod : (22936 : ℝ) / 100000 * (Real.sqrt 3 / 2 * croftLatticeStep ^ 2) <
      (22936 : ℝ) / 100000 * (3347324 / 1000000) := mul_lt_mul_of_pos_left hfund_lt (by norm_num)
  linarith [hprod, show (22936 : ℝ) / 100000 * (3347324 / 1000000) < 0.7677519 by norm_num]

/-- Density lower bound for Croft's turtle tile inside a hexagonal lattice fundamental cell:
`22936 / 100000 < (volume croftTile).toReal / ((√3 / 2) * croftLatticeStep²)`. -/
theorem croftTile_density_gt :
    (22936 : ℝ) / 100000 <
      (volume croftTile).toReal / (Real.sqrt 3 / 2 * croftLatticeStep ^ 2) := by
  have hpos : 0 < Real.sqrt 3 / 2 * croftLatticeStep ^ 2 := by rw [croftLatticeStep_eq]; positivity
  exact (lt_div_iff₀ hpos).mpr croftTile_volume_gt

end TileVolume

/-! ### Fundamental-parallelogram covering and upper density lower bounds -/

section DensityLowerBounds

private noncomputable def croftLatticeEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := fun u ↦ u 0 • croftVec₀ + u 1 • croftVec₁
      map_add' := fun u v ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      invFun := fun y ↦ !₂[y 0 / croftLatticeStep - y 1 / (Real.sqrt 3 * croftLatticeStep),
        y 1 / (Real.sqrt 3 / 2 * croftLatticeStep)]
      left_inv := fun u ↦ by
        have hL : croftLatticeStep ≠ 0 := by rw [croftLatticeStep_eq]; norm_num
        have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        ext i; fin_cases i
        · simp [croftVec₀_def, croftVec₁_def]; field_simp; ring
        · simp [croftVec₀_def, croftVec₁_def]; field_simp
      right_inv := fun y ↦ by
        have hL : croftLatticeStep ≠ 0 := by rw [croftLatticeStep_eq]; norm_num
        have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        ext i; fin_cases i
        · simp [croftVec₀_def, croftVec₁_def]; field_simp; ring
        · simp [croftVec₀_def, croftVec₁_def]; field_simp }
  continuous_toFun :=
    ((PiLp.continuous_apply 2 _ 0).smul continuous_const).add
      ((PiLp.continuous_apply 2 _ 1).smul continuous_const)
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact ((PiLp.continuous_apply 2 _ 0).div_const _).sub
        ((PiLp.continuous_apply 2 _ 1).div_const _)
    · exact (PiLp.continuous_apply 2 _ 1).div_const _

@[simp] private lemma croftLatticeEquiv_apply (u : EuclideanSpace ℝ (Fin 2)) :
    croftLatticeEquiv u = u 0 • croftVec₀ + u 1 • croftVec₁ := rfl

private def croftUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  WithLp.equiv 2 (Fin 2 → ℝ) ⁻¹' Set.pi Set.univ (fun _ ↦ Set.Ico 0 1)

private noncomputable def croftFundDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  croftLatticeEquiv '' croftUnitSquare

private lemma volume_croftUnitSquare : volume croftUnitSquare = 1 := by
  change volume ((@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
      Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) = 1
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private lemma det_croftLatticeEquiv :
    LinearMap.det (croftLatticeEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Real.sqrt 3 / 2 * croftLatticeStep ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b croftLatticeEquiv 0 0 = croftLatticeStep := by
    simp [b, LinearMap.toMatrix_apply, croftVec₀_def]
  have h01 : LinearMap.toMatrix b b croftLatticeEquiv 0 1 = croftLatticeStep / 2 := by
    simp [b, LinearMap.toMatrix_apply, croftVec₁_def]; ring
  have h10 : LinearMap.toMatrix b b croftLatticeEquiv 1 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, croftVec₀_def]
  have h11 : LinearMap.toMatrix b b croftLatticeEquiv 1 1 = Real.sqrt 3 / 2 * croftLatticeStep := by
    simp [b, LinearMap.toMatrix_apply, croftVec₁_def]; ring
  rw [h00, h01, h10, h11]; ring

private lemma volume_croftFundDomain :
    volume croftFundDomain = ENNReal.ofReal (Real.sqrt 3 / 2 * croftLatticeStep ^ 2) := by
  have hpos : 0 ≤ Real.sqrt 3 / 2 * croftLatticeStep ^ 2 := by positivity
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (croftLatticeEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  change volume (f '' croftUnitSquare) = _
  rw [Measure.addHaar_image_linearMap volume f croftUnitSquare,
    det_croftLatticeEquiv, abs_of_nonneg hpos, volume_croftUnitSquare, mul_one]

private lemma norm_lt_four_of_mem_croftFundDomain {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ croftFundDomain) : ‖u‖ < 4 := by
  rcases hu with ⟨t, ht, rfl⟩
  simp only [croftUnitSquare, Set.mem_preimage, Set.mem_univ_pi, WithLp.equiv_apply,
    Set.mem_Ico] at ht
  have hLnn : 0 ≤ croftLatticeStep := by rw [croftLatticeStep_eq]; norm_num
  have hv0 : ‖croftVec₀‖ = croftLatticeStep := by
    rw [croftVec₀_def, norm_smul, norm_croftDir, mul_one, Real.norm_eq_abs, abs_of_nonneg hLnn]
  have hv1 : ‖croftVec₁‖ = croftLatticeStep := by
    rw [croftVec₁_def, norm_smul, norm_croftDir, mul_one, Real.norm_eq_abs, abs_of_nonneg hLnn]
  have hsum_le : ‖croftLatticeEquiv t‖ ≤ |t 0| * croftLatticeStep + |t 1| * croftLatticeStep :=
    (norm_add_le _ _).trans (by simp_rw [norm_smul, Real.norm_eq_abs, hv0, hv1]; rfl)
  rw [abs_of_nonneg (ht 0).1, abs_of_nonneg (ht 1).1] at hsum_le
  have hL : croftLatticeStep = 1966 / 1000 := croftLatticeStep_eq
  nlinarith [(ht 0).2, (ht 1).2]

private lemma exists_croftFundDomain_cover {z : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hz0 : |z 0| ≤ r) (hz1 : |z 1| ≤ r) :
    ∃ a b : ℤ, a ∈ Finset.Icc (-(⌈2 * r⌉ + 1)) (⌈2 * r⌉ + 1) ∧
      b ∈ Finset.Icc (-(⌈2 * r⌉ + 1)) (⌈2 * r⌉ + 1) ∧
      z ∈ (fun x ↦ x + a • croftVec₀ + b • croftVec₁) '' croftFundDomain := by
  let y := croftLatticeEquiv.symm z
  let a : ℤ := ⌊y 0⌋; let b : ℤ := ⌊y 1⌋
  have hy_mem : y - !₂[(a : ℝ), (b : ℝ)] ∈ croftUnitSquare := by
    simp only [croftUnitSquare, Set.mem_preimage, Set.mem_univ_pi, WithLp.equiv_apply, Set.mem_Ico]
    intro i; fin_cases i
    · exact ⟨sub_nonneg.mpr (Int.floor_le (y 0)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    · exact ⟨sub_nonneg.mpr (Int.floor_le (y 1)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hz_mem : z ∈ (fun x ↦ x + a • croftVec₀ + b • croftVec₁) '' croftFundDomain := by
    refine ⟨croftLatticeEquiv (y - !₂[(a : ℝ), (b : ℝ)]), ⟨_, hy_mem, rfl⟩, ?_⟩
    have hlin : croftLatticeEquiv (y - !₂[(a : ℝ), (b : ℝ)]) +
        croftLatticeEquiv !₂[(a : ℝ), (b : ℝ)] = croftLatticeEquiv y := by
      rw [← map_add, sub_add_cancel]
    have hab_eq : croftLatticeEquiv !₂[(a : ℝ), (b : ℝ)] = a • croftVec₀ + b • croftVec₁ := by
      simp [Int.cast_smul_eq_zsmul ℝ]
    dsimp only; rw [add_assoc, ← hab_eq, hlin, croftLatticeEquiv.apply_symm_apply]
  have h1 : 1 ≤ croftLatticeStep := by rw [croftLatticeStep_eq]; norm_num
  have hsqrt3_gt : (1.7 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : 1 ≤ Real.sqrt 3 * croftLatticeStep := by rw [croftLatticeStep_eq]; nlinarith
  have h3 : 1 ≤ Real.sqrt 3 / 2 * croftLatticeStep := by rw [croftLatticeStep_eq]; nlinarith
  have hy0_bd : |y 0| ≤ 2 * r := by
    change |z 0 / croftLatticeStep - z 1 / (Real.sqrt 3 * croftLatticeStep)| ≤ 2 * r
    calc |z 0 / croftLatticeStep - z 1 / (Real.sqrt 3 * croftLatticeStep)|
        ≤ |z 0 / croftLatticeStep| + |z 1 / (Real.sqrt 3 * croftLatticeStep)| := abs_sub _ _
      _ = |z 0| / croftLatticeStep + |z 1| / (Real.sqrt 3 * croftLatticeStep) := by
          rw [abs_div, abs_div, abs_of_pos (show 0 < croftLatticeStep by linarith),
            abs_of_pos (show 0 < Real.sqrt 3 * croftLatticeStep by linarith)]
      _ ≤ |z 0| / 1 + |z 1| / 1 := add_le_add
          (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one h1)
          (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one h2)
      _ ≤ 2 * r := by rw [div_one, div_one]; linarith
  have hy1_bd : |y 1| ≤ 2 * r := by
    change |z 1 / (Real.sqrt 3 / 2 * croftLatticeStep)| ≤ 2 * r
    rw [abs_div, abs_of_pos (show 0 < Real.sqrt 3 / 2 * croftLatticeStep by linarith)]
    calc |z 1| / (Real.sqrt 3 / 2 * croftLatticeStep)
        ≤ |z 1| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one h3
      _ ≤ 2 * r := by rw [div_one]; linarith
  have hfloor_mem : ∀ w : ℝ, |w| ≤ 2 * r →
      ⌊w⌋ ∈ Finset.Icc (-(⌈2 * r⌉ + 1)) (⌈2 * r⌉ + 1) := fun w hw ↦ by
    rw [Finset.mem_Icc]; have hw' := abs_le.mp hw
    have hceil := Int.le_ceil (2 * r); refine ⟨?_, ?_⟩
    · have hfl := Int.sub_one_lt_floor w
      exact_mod_cast (show (-(⌈2 * r⌉ + 1 : ℤ) : ℝ) < (⌊w⌋ : ℝ) by push_cast; linarith).le
    · have hfl := Int.floor_le w
      exact_mod_cast (show (⌊w⌋ : ℝ) ≤ (⌈2 * r⌉ + 1 : ℤ) by push_cast; linarith)
  exact ⟨a, b, hfloor_mem (y 0) hy0_bd, hfloor_mem (y 1) hy1_bd, hz_mem⟩

private lemma volume_translate_eq (v : EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) : volume ((fun x ↦ x + v) '' s) = volume s := by
  have himg : (fun x ↦ x + v) '' s = (fun y ↦ y + -v) ⁻¹' s := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y + -v, hy, neg_add_cancel_right y v⟩⟩
    rw [Set.mem_preimage]
    rwa [show y + -v = x by dsimp only at hxy; rw [← hxy, add_neg_cancel_right]]
  rw [himg, measure_preimage_add_right]

private lemma croft_le_window_upperDensity
    (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) (hWtop : ∀ r, volume (W r) ≠ ⊤)
    (hWbd : ∀ {r}, 0 ≤ r → ∀ z ∈ W r, |z 0| ≤ r ∧ |z 1| ≤ r)
    (hWgrow : ∀ {r z y}, z ∈ W r → ‖y - z‖ < 5 → y ∈ W (r + 5))
    (hWpos : ∀ n : ℕ, 6 ≤ n → 0 < (volume (W (n : ℝ))).toReal)
    (hWtends : Filter.Tendsto (fun n : ℕ ↦
        (volume (W ((n : ℝ) - 5))).toReal / (volume (W (n : ℝ))).toReal) Filter.atTop (nhds 1))
    (hBdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (volume (croftSet ∩ W (n : ℝ))).toReal / (volume (W (n : ℝ))).toReal)) :
    (22936 : ℝ) / 100000 ≤ Filter.limsup (fun n : ℕ ↦
      (volume (croftSet ∩ W (n : ℝ))).toReal / (volume (W (n : ℝ))).toReal) Filter.atTop := by
  classical
  have hratio_ge : ∀ n : ℕ, 6 ≤ n →
      ((volume croftTile).toReal / (Real.sqrt 3 / 2 * croftLatticeStep ^ 2)) *
        ((volume (W ((n : ℝ) - 5))).toReal / (volume (W (n : ℝ))).toReal) ≤
      (volume (croftSet ∩ W (n : ℝ))).toReal / (volume (W (n : ℝ))).toReal := fun n hn ↦ by
    let r : ℝ := (n : ℝ) - 5
    have hr : 0 ≤ r := by have h6 : (6 : ℝ) ≤ n := (by exact_mod_cast hn); dsimp only [r]; linarith
    let K : ℤ := ⌈2 * r⌉ + 1
    let S : Finset (ℤ × ℤ) := (Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter fun p ↦
      ∃ z ∈ W r, z ∈ (fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) '' croftFundDomain
    have hcover : W r ⊆ ⋃ p ∈ S,
        (fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) '' croftFundDomain := by
      intro z hz; obtain ⟨hz0, hz1⟩ := hWbd hr z hz
      obtain ⟨a, b, ha, hb, hmem⟩ := exists_croftFundDomain_cover hr hz0 hz1
      exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, z, hz, hmem⟩, hmem⟩
    have hvol_trans : ∀ (s : Set (EuclideanSpace ℝ (Fin 2))) (p : ℤ × ℤ),
        volume ((fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) '' s) = volume s := fun s p ↦ by
      rw [show (fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) =
          (fun x ↦ x + (p.1 • croftVec₀ + p.2 • croftVec₁)) by ext x; simp [add_assoc],
        volume_translate_eq]
    have hvol_Wr_le : (volume (W r)).toReal ≤
        (S.card : ℝ) * (Real.sqrt 3 / 2 * croftLatticeStep ^ 2) := by
      have henn : volume (W r) ≤
          (S.card : ENNReal) * ENNReal.ofReal (Real.sqrt 3 / 2 * croftLatticeStep ^ 2) :=
        (measure_mono hcover).trans ((measure_biUnion_finset_le S _).trans_eq (by
          simp_rw [hvol_trans croftFundDomain, volume_croftFundDomain, Finset.sum_const,
            nsmul_eq_mul]))
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) henn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at hreal
    have htile_sub : ∀ p ∈ S,
        (fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) '' croftTile ⊆
          croftSet ∩ W (n : ℝ) := fun p hp y hy ↦ by
      rcases hy with ⟨x, hx, rfl⟩
      refine ⟨mem_croftSet_iff.mpr ⟨p.1, p.2, x, hx, rfl⟩, ?_⟩
      obtain ⟨z, hzW, u, huF, hzEq⟩ := (Finset.mem_filter.mp hp).2; dsimp only at hzEq
      have hnorm : ‖(x + p.1 • croftVec₀ + p.2 • croftVec₁) - z‖ < 5 := by
        rw [show (x + p.1 • croftVec₀ + p.2 • croftVec₁) - z = x - u by rw [← hzEq]; abel]
        calc ‖x - u‖ ≤ ‖x‖ + ‖u‖ := norm_sub_le x u
          _ < 1 / 2 + 4 := add_lt_add (mem_croftTile_iff.mp hx).1
              (norm_lt_four_of_mem_croftFundDomain huF)
          _ < 5 := by norm_num
      exact (show r + 5 = (n : ℝ) by dsimp only [r]; ring) ▸ hWgrow hzW hnorm
    have hmeas_trans_tile : ∀ p : ℤ × ℤ, MeasurableSet
        ((fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) '' croftTile) := fun p ↦ by
      rw [show (fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) '' croftTile =
          (fun x ↦ x + (p.1 • croftVec₀ + p.2 • croftVec₁)) '' croftTile by ext y; simp [add_assoc],
        translate_croftTile_eq]
      exact (isOpen_croftTile.preimage (continuous_id.sub continuous_const)).measurableSet
    have hcard_tile_le : (S.card : ℝ) * (volume croftTile).toReal ≤
        (volume (croftSet ∩ W (n : ℝ))).toReal := by
      have henn : (S.card : ENNReal) * volume croftTile ≤ volume (croftSet ∩ W (n : ℝ)) := by
        calc (S.card : ENNReal) * volume croftTile
            = ∑ p ∈ S, volume ((fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) '' croftTile) := by
              simp_rw [hvol_trans croftTile, Finset.sum_const, nsmul_eq_mul]
          _ = volume (⋃ p ∈ S, (fun x ↦ x + p.1 • croftVec₀ + p.2 • croftVec₁) '' croftTile) :=
              (measure_biUnion_finset (pairwise_disjoint_croftTile_translates.set_pairwise _)
                fun p _ ↦ hmeas_trans_tile p).symm
          _ ≤ volume (croftSet ∩ W (n : ℝ)) := measure_mono (Set.iUnion₂_subset htile_sub)
      have hreal := ENNReal.toReal_mono (ne_top_of_le_ne_top (hWtop (n : ℝ))
        (measure_mono Set.inter_subset_right)) henn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    have hfund_pos : 0 < Real.sqrt 3 / 2 * croftLatticeStep ^ 2 := by
      rw [croftLatticeStep_eq]; positivity
    have hS_ge : (volume (W r)).toReal / (Real.sqrt 3 / 2 * croftLatticeStep ^ 2) ≤ (S.card : ℝ) :=
      (div_le_iff₀ hfund_pos).mpr hvol_Wr_le
    have hmul : ((volume croftTile).toReal / (Real.sqrt 3 / 2 * croftLatticeStep ^ 2)) *
        (volume (W r)).toReal ≤ (volume (croftSet ∩ W (n : ℝ))).toReal := by
      calc ((volume croftTile).toReal / (Real.sqrt 3 / 2 * croftLatticeStep ^ 2)) *
            (volume (W r)).toReal
          = (volume croftTile).toReal *
              ((volume (W r)).toReal / (Real.sqrt 3 / 2 * croftLatticeStep ^ 2)) := by ring
        _ ≤ (volume croftTile).toReal * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hS_ge ENNReal.toReal_nonneg
        _ ≤ (volume (croftSet ∩ W (n : ℝ))).toReal := mul_comm (S.card : ℝ) _ ▸ hcard_tile_le
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (hWpos n hn)]
    exact hmul
  let d₀ := (volume croftTile).toReal / (Real.sqrt 3 / 2 * croftLatticeStep ^ 2)
  have htend_prod : Filter.Tendsto (fun n : ℕ ↦
      d₀ * ((volume (W ((n : ℝ) - 5))).toReal / (volume (W (n : ℝ))).toReal))
      Filter.atTop (nhds d₀) := by
    simpa only [mul_one] using Filter.Tendsto.const_mul d₀ hWtends
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (22936 : ℝ) / 100000 ≤
      (volume (croftSet ∩ W (n : ℝ))).toReal / (volume (W (n : ℝ))).toReal := by
    filter_upwards [Filter.eventually_ge_atTop 6,
      htend_prod (lt_mem_nhds croftTile_density_gt)] with n hn hlt
    exact hlt.le.trans (hratio_ge n hn)
  exact Filter.le_limsup_of_frequently_le hev.frequently hBdd

private lemma tendsto_one_sub_five_div_sq :
    Filter.Tendsto (fun n : ℕ ↦ (1 - 5 / (n : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 5 / (n : ℝ)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simpa using h.pow 2

/-- Upper density of `croftSet` over centered open discs of integer radius is at least
`22936 / 100000`. -/
theorem croft_le_upperDensityBallNat : (22936 : ℝ) / 100000 ≤ upperDensityBallNat croftSet := by
  rw [upperDensityBallNat_def]
  refine croft_le_window_upperDensity planarBall volume_planarBall_ne_top ?_ ?_ ?_ ?_
    (isBoundedUnder_upperDensityBallNat croftSet)
  · intro r hr z hz; rw [mem_planarBall_iff] at hz
    simpa [Real.norm_eq_abs] using And.intro ((PiLp.norm_apply_le z 0).trans hz.le)
      ((PiLp.norm_apply_le z 1).trans hz.le)
  · intro r z y hz hyz; rw [mem_planarBall_iff] at hz ⊢
    calc ‖y‖ = ‖z + (y - z)‖ := by congr 1; abel
      _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
      _ < r + 5 := add_lt_add hz hyz
  · intro n hn; rw [volume_planarBall_toReal (Nat.cast_nonneg n)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
  · refine Filter.Tendsto.congr' ?_ tendsto_one_sub_five_div_sq
    filter_upwards [Filter.eventually_ge_atTop 5] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hr_nn : 0 ≤ (n : ℝ) - 5 := by have h5 : (5 : ℝ) ≤ n := (by exact_mod_cast hn); linarith
    rw [volume_planarBall_toReal hr_nn, volume_planarBall_toReal (Nat.cast_nonneg n)]; field_simp

/-- Upper density of `croftSet` over centered closed squares of integer half-side is at least
`22936 / 100000`. -/
theorem croft_le_upperDensitySquareNat :
    (22936 : ℝ) / 100000 ≤ upperDensitySquareNat croftSet := by
  rw [upperDensitySquareNat_def]
  refine croft_le_window_upperDensity planarSquare volume_planarSquare_ne_top ?_ ?_ ?_ ?_
    (isBoundedUnder_upperDensitySquareNat croftSet)
  · intro r hr z hz; rw [mem_planarSquare_iff] at hz
    exact ⟨abs_le.mpr (hz 0), abs_le.mpr (hz 1)⟩
  · intro r z y hz hyz; rw [mem_planarSquare_iff] at hz ⊢
    intro i
    have hi : |y i - z i| ≤ ‖y - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) i
    have hbd := abs_le.mp (hi.trans hyz.le); have hzi := hz i; constructor <;> linarith
  · intro n hn; rw [volume_planarSquare_toReal (Nat.cast_nonneg n)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
  · refine Filter.Tendsto.congr' ?_ tendsto_one_sub_five_div_sq
    filter_upwards [Filter.eventually_ge_atTop 5] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hr_nn : 0 ≤ (n : ℝ) - 5 := by have h5 : (5 : ℝ) ≤ n := (by exact_mod_cast hn); linarith
    rw [volume_planarSquare_toReal hr_nn, volume_planarSquare_toReal (Nat.cast_nonneg n)]
    field_simp

/-- Croft's lower bound on the supremal unit-distance-free upper density over integer-radius discs:
`22936 / 100000 ≤ m1BallNat`. -/
theorem croft_le_m1BallNat : (22936 : ℝ) / 100000 ≤ m1BallNat := by
  rw [m1BallNat_def]
  refine croft_le_upperDensityBallNat.trans (le_csSup ?_ ⟨croftSet,
    measurableSet_croftSet.nullMeasurableSet, isUnitDistFree_croftSet, rfl⟩)
  exact ⟨1, by rintro _ ⟨A, _, _, rfl⟩; exact upperDensityBallNat_le_one A⟩

/-- Croft's lower bound on the supremal unit-distance-free upper density over real-radius discs:
`22936 / 100000 ≤ m1BallReal`. -/
theorem croft_le_m1BallReal : (22936 : ℝ) / 100000 ≤ m1BallReal :=
  croft_le_m1BallNat.trans m1BallNat_le_m1BallReal

/-- Croft's lower bound on the supremal unit-distance-free upper density over integer-side squares:
`22936 / 100000 ≤ m1SquareNat`. -/
theorem croft_le_m1SquareNat : (22936 : ℝ) / 100000 ≤ m1SquareNat := by
  rw [m1SquareNat_def]
  refine croft_le_upperDensitySquareNat.trans (le_csSup ?_ ⟨croftSet,
    measurableSet_croftSet.nullMeasurableSet, isUnitDistFree_croftSet, rfl⟩)
  exact ⟨1, by rintro _ ⟨A, _, _, rfl⟩; exact upperDensitySquareNat_le_one A⟩

/-- Croft's lower bound on the supremal unit-distance-free upper density over real-side squares:
`22936 / 100000 ≤ m1SquareReal`. -/
theorem croft_le_m1SquareReal : (22936 : ℝ) / 100000 ≤ m1SquareReal :=
  croft_le_m1SquareNat.trans m1SquareNat_le_m1SquareReal

/-- Croft's lower bound on the worst finite planar unit-distance independence ratio:
`22936 / 100000 ≤ worstFiniteIndepRatio`. -/
theorem croft_le_worstFiniteIndepRatio : (22936 : ℝ) / 100000 ≤ worstFiniteIndepRatio :=
  croft_le_m1BallNat.trans m1BallNat_le_worstFiniteIndepRatio

/-- Every `n`-point planar configuration contains a unit-distance-free subset of size at least
`(22936 / 100000) * n`. -/
theorem croft_mul_le_minUnitDistIndepNum :
    ∀ n : ℕ, ((22936 : ℝ) / 100000) * n ≤ minUnitDistIndepNum n := fun n ↦
  (mul_le_mul_of_nonneg_right croft_le_worstFiniteIndepRatio (Nat.cast_nonneg n)).trans
    (worstFiniteIndepRatio_mul_le_minUnitDistIndepNum n)

end DensityLowerBounds

end EuclideanGeometry
