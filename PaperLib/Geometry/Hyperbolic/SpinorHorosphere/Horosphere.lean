module

public import PaperLib.Geometry.Hyperbolic.SpinorHorosphere.UpperHalfSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Horospheres, Geodesics, Signed Distance, and Tangency in Hyperbolic Upper Half-Space

Paper-independent foundational geometry of horospheres in three-dimensional hyperbolic upper
half-space `Metric.PoincareHalfSpace ℂ`:

1. **Horospheres and horoballs**: parameterization of horospheres `Horosphere` by conformal
   boundary center `center : OnePoint ℂ` and positive Euclidean scale/height `scale : ℝ`,
   point-set realizations `points`, `horoball`, and `openHoroball`, and injectivity of `points`.
2. **Basepoints and canonical lifts**: distinguished reference horosphere `Horosphere.ref` at `∞`
   of height `1`, canonical upper point `Horosphere.basePoint`, and `SL(2, ℂ)` lift
   `Horosphere.baseLift` satisfying `H.baseLift • quatOrigin = H.basePoint` and
   `moebiusBoundary H.baseLift ∞ = H.center`.
3. **Isometric `SL(2, ℂ)` action**: explicit action of `SL(2, ℂ)` on `Horosphere`, exact
   equivalence `p ∈ (g • H).points ↔ g⁻¹ • p ∈ H.points` (and likewise for horoballs),
   `MulAction` laws, transitivity via `H.baseLift • Horosphere.ref = H`.
4. **Geodesics, signed distance, and tangency**: unit-speed vertical geodesic
   `verticalGeodesic`, canonical boundary-lifting matrices `canonicalGeodesicLift` and oriented
   geodesics `orientedGeodesic`, `SL(2, ℂ)`-invariant symmetric signed distance
   `Horosphere.signedDist` with closed-form exponential formulas, and tangency
   `Horosphere.IsTangent` characterized both by unique intersection and in boundary coordinates.

## Main declarations

- `HyperbolicGeometry.UpperHalfSpace.Horosphere`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.points`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.horoball`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.openHoroball`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.points_injective`
- `HyperbolicGeometry.UpperHalfSpace.Horosphere.ref`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.basePoint`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.baseLift`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.baseLift_smul_quatOrigin`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.moebiusBoundary_baseLift_infty`
- `HyperbolicGeometry.UpperHalfSpace.Horosphere.instSMulSL2Horosphere`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.mem_smul_points_iff`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.instMulActionSL2Horosphere`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.baseLift_smul_ref`
- `HyperbolicGeometry.UpperHalfSpace.verticalGeodesic`,
  `HyperbolicGeometry.UpperHalfSpace.isometry_verticalGeodesic`,
  `HyperbolicGeometry.UpperHalfSpace.canonicalGeodesicLift`,
  `HyperbolicGeometry.UpperHalfSpace.exists_diagSL2_of_moebiusBoundary_eq`,
  `HyperbolicGeometry.UpperHalfSpace.orientedGeodesic`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.signedDist`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.signedDist_symm`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.signedDist_smul`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.IsTangent`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.isTangent_iff_unique_inter`,
  `HyperbolicGeometry.UpperHalfSpace.Horosphere.isTangent_iff_coord`
-/

public section

open scoped ComplexConjugate Matrix MatrixGroups Quaternion
open Metric Metric.PoincareHalfSpace OnePoint

namespace HyperbolicGeometry.UpperHalfSpace

private lemma sl2_det_eq_one (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe; rwa [Matrix.det_fin_two] at h

private lemma sl2_inv_entry_zero_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g⁻¹ 0 0 = g 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

private lemma sl2_inv_entry_zero_one (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g⁻¹ 0 1 = -g 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

private lemma sl2_inv_entry_one_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g⁻¹ 1 0 = -g 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

private lemma sl2_inv_entry_one_one (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

private lemma log_eq_zero_iff_of_pos {x : ℝ} (hx : 0 < x) : Real.log x = 0 ↔ x = 1 :=
  ⟨fun h ↦ by rw [← Real.exp_log hx, h, Real.exp_zero], fun h ↦ by rw [h, Real.log_one]⟩

/-! ### Horospheres, horoballs, and injectivity of point sets -/

/-- A horosphere in `Metric.PoincareHalfSpace ℂ`, parameterized by its conformal boundary center
`center : OnePoint ℂ` and its positive Euclidean scale `scale : ℝ` (horizontal height at `∞`,
or Euclidean diameter at a finite center `c : ℂ`). -/
@[ext] structure Horosphere where
  /-- Conformal boundary center of the horosphere in `OnePoint ℂ`. -/
  center : OnePoint ℂ
  /-- Positive Euclidean scale (height if `center = ∞`, Euclidean diameter if finite). -/
  scale : ℝ
  /-- Positivity of the Euclidean scale parameter. -/
  scale_pos : 0 < scale

namespace Horosphere

/-- Conformal boundary center of `Horosphere.mk c s hs`. -/
@[simp] theorem center_mk (c : OnePoint ℂ) (s : ℝ) (hs : 0 < s) :
    (Horosphere.mk c s hs).center = c := (rfl)

/-- Positive scale parameter of `Horosphere.mk c s hs`. -/
@[simp] theorem scale_mk (c : OnePoint ℂ) (s : ℝ) (hs : 0 < s) :
    (Horosphere.mk c s hs).scale = s := (rfl)

/-- Point-set realization of a horosphere `H` inside `Metric.PoincareHalfSpace ℂ`:
horizontal plane `{p | p.height = H.scale}` when `H.center = ∞`, and tangent Euclidean sphere
`{p | ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 = H.scale * p.height}` when `H.center = c`. -/
def points (H : Horosphere) : Set (PoincareHalfSpace ℂ) :=
  OnePoint.rec
    {p : PoincareHalfSpace ℂ | p.height = H.scale}
    (fun c ↦ {p : PoincareHalfSpace ℂ | ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 = H.scale * p.height})
    H.center

/-- Definitional formula for `Horosphere.points`. -/
theorem points_def (H : Horosphere) :
    H.points = OnePoint.rec
      {p : PoincareHalfSpace ℂ | p.height = H.scale}
      (fun c ↦ {p : PoincareHalfSpace ℂ | ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 = H.scale * p.height})
      H.center := (rfl)

/-- Closed horoball bounded by `H` inside `Metric.PoincareHalfSpace ℂ`. -/
def horoball (H : Horosphere) : Set (PoincareHalfSpace ℂ) :=
  OnePoint.rec
    {p : PoincareHalfSpace ℂ | H.scale ≤ p.height}
    (fun c ↦ {p : PoincareHalfSpace ℂ | ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 ≤ H.scale * p.height})
    H.center

/-- Definitional formula for `Horosphere.horoball`. -/
theorem horoball_def (H : Horosphere) :
    H.horoball = OnePoint.rec
      {p : PoincareHalfSpace ℂ | H.scale ≤ p.height}
      (fun c ↦ {p : PoincareHalfSpace ℂ | ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 ≤ H.scale * p.height})
      H.center := (rfl)

/-- Open horoball bounded by `H` inside `Metric.PoincareHalfSpace ℂ`. -/
def openHoroball (H : Horosphere) : Set (PoincareHalfSpace ℂ) :=
  OnePoint.rec
    {p : PoincareHalfSpace ℂ | H.scale < p.height}
    (fun c ↦ {p : PoincareHalfSpace ℂ | ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 < H.scale * p.height})
    H.center

/-- Definitional formula for `Horosphere.openHoroball`. -/
theorem openHoroball_def (H : Horosphere) :
    H.openHoroball = OnePoint.rec
      {p : PoincareHalfSpace ℂ | H.scale < p.height}
      (fun c ↦ {p : PoincareHalfSpace ℂ | ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 < H.scale * p.height})
      H.center := (rfl)

/-- Membership in `(⟨∞, s, hs⟩ : Horosphere).points`. -/
@[simp, grind =] theorem mem_points_infty (s : ℝ) (hs : 0 < s) (p : PoincareHalfSpace ℂ) :
    p ∈ (⟨∞, s, hs⟩ : Horosphere).points ↔ p.height = s := Iff.rfl

/-- Membership in `(⟨(c : OnePoint ℂ), s, hs⟩ : Horosphere).points`. -/
@[simp, grind =] theorem mem_points_coe (c : ℂ) (s : ℝ) (hs : 0 < s)
    (p : PoincareHalfSpace ℂ) :
    p ∈ (⟨(c : OnePoint ℂ), s, hs⟩ : Horosphere).points ↔
      ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 = s * p.height := Iff.rfl

/-- Membership in `H.points` when `H.center = ∞`. -/
theorem mem_points_of_center_eq_infty {H : Horosphere} (hc : H.center = ∞)
    (p : PoincareHalfSpace ℂ) : p ∈ H.points ↔ p.height = H.scale := by
  cases H; dsimp at hc; subst hc; rfl

/-- Membership in `H.points` when `H.center = (c : OnePoint ℂ)`. -/
theorem mem_points_of_center_eq_coe {H : Horosphere} {c : ℂ} (hc : H.center = (c : OnePoint ℂ))
    (p : PoincareHalfSpace ℂ) :
    p ∈ H.points ↔ ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 = H.scale * p.height := by
  cases H; dsimp at hc; subst hc; rfl

/-- General membership characterization for `Horosphere.points`. -/
theorem mem_points_iff (H : Horosphere) (p : PoincareHalfSpace ℂ) :
    p ∈ H.points ↔
      (H.center = ∞ ∧ p.height = H.scale) ∨
      (∃ c : ℂ, H.center = (c : OnePoint ℂ) ∧
        ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 = H.scale * p.height) := by
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec <;> simp

/-- Membership in `(⟨∞, s, hs⟩ : Horosphere).horoball`. -/
@[simp, grind =] theorem mem_horoball_infty (s : ℝ) (hs : 0 < s) (p : PoincareHalfSpace ℂ) :
    p ∈ (⟨∞, s, hs⟩ : Horosphere).horoball ↔ s ≤ p.height := Iff.rfl

/-- Membership in `(⟨(c : OnePoint ℂ), s, hs⟩ : Horosphere).horoball`. -/
@[simp, grind =] theorem mem_horoball_coe (c : ℂ) (s : ℝ) (hs : 0 < s)
    (p : PoincareHalfSpace ℂ) :
    p ∈ (⟨(c : OnePoint ℂ), s, hs⟩ : Horosphere).horoball ↔
      ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 ≤ s * p.height := Iff.rfl

/-- Membership in `H.horoball` when `H.center = ∞`. -/
theorem mem_horoball_of_center_eq_infty {H : Horosphere} (hc : H.center = ∞)
    (p : PoincareHalfSpace ℂ) : p ∈ H.horoball ↔ H.scale ≤ p.height := by
  cases H; dsimp at hc; subst hc; rfl

/-- Membership in `H.horoball` when `H.center = (c : OnePoint ℂ)`. -/
theorem mem_horoball_of_center_eq_coe {H : Horosphere} {c : ℂ} (hc : H.center = (c : OnePoint ℂ))
    (p : PoincareHalfSpace ℂ) :
    p ∈ H.horoball ↔ ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 ≤ H.scale * p.height := by
  cases H; dsimp at hc; subst hc; rfl

/-- General membership characterization for `Horosphere.horoball`. -/
theorem mem_horoball_iff (H : Horosphere) (p : PoincareHalfSpace ℂ) :
    p ∈ H.horoball ↔
      (H.center = ∞ ∧ H.scale ≤ p.height) ∨
      (∃ c : ℂ, H.center = (c : OnePoint ℂ) ∧
        ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 ≤ H.scale * p.height) := by
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec <;> simp

/-- Membership in `(⟨∞, s, hs⟩ : Horosphere).openHoroball`. -/
@[simp, grind =] theorem mem_openHoroball_infty (s : ℝ) (hs : 0 < s) (p : PoincareHalfSpace ℂ) :
    p ∈ (⟨∞, s, hs⟩ : Horosphere).openHoroball ↔ s < p.height := Iff.rfl

/-- Membership in `(⟨(c : OnePoint ℂ), s, hs⟩ : Horosphere).openHoroball`. -/
@[simp, grind =] theorem mem_openHoroball_coe (c : ℂ) (s : ℝ) (hs : 0 < s)
    (p : PoincareHalfSpace ℂ) :
    p ∈ (⟨(c : OnePoint ℂ), s, hs⟩ : Horosphere).openHoroball ↔
      ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 < s * p.height := Iff.rfl

/-- Membership in `H.openHoroball` when `H.center = ∞`. -/
theorem mem_openHoroball_of_center_eq_infty {H : Horosphere} (hc : H.center = ∞)
    (p : PoincareHalfSpace ℂ) : p ∈ H.openHoroball ↔ H.scale < p.height := by
  cases H; dsimp at hc; subst hc; rfl

/-- Membership in `H.openHoroball` when `H.center = (c : OnePoint ℂ)`. -/
theorem mem_openHoroball_of_center_eq_coe {H : Horosphere} {c : ℂ}
    (hc : H.center = (c : OnePoint ℂ)) (p : PoincareHalfSpace ℂ) :
    p ∈ H.openHoroball ↔ ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 < H.scale * p.height := by
  cases H; dsimp at hc; subst hc; rfl

/-- General membership characterization for `Horosphere.openHoroball`. -/
theorem mem_openHoroball_iff (H : Horosphere) (p : PoincareHalfSpace ℂ) :
    p ∈ H.openHoroball ↔
      (H.center = ∞ ∧ H.scale < p.height) ∨
      (∃ c : ℂ, H.center = (c : OnePoint ℂ) ∧
        ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 < H.scale * p.height) := by
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec <;> simp

/-- Every horosphere is contained in its closed horoball. -/
theorem points_subset_horoball (H : Horosphere) : H.points ⊆ H.horoball := by
  intro p hp
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty => exact le_of_eq (Eq.symm (by simpa using hp))
  | coe c => exact le_of_eq (by simpa using hp)

/-- Every open horoball is contained in its closed horoball. -/
theorem openHoroball_subset_horoball (H : Horosphere) : H.openHoroball ⊆ H.horoball := by
  intro p hp
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty => exact le_of_lt (by simpa using hp)
  | coe c => exact le_of_lt (by simpa using hp)

/-- A horosphere and its open horoball are disjoint. -/
theorem disjoint_points_openHoroball (H : Horosphere) : Disjoint H.points H.openHoroball := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty =>
    have h1 : p.height = scale := by simpa using hp1
    have h2 : scale < p.height := by simpa using hp2
    linarith
  | coe c =>
    have h1 : ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 = scale * p.height := by simpa using hp1
    have h2 : ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 < scale * p.height := by simpa using hp2
    linarith

/-- Every horosphere contains at least two distinct points of `Metric.PoincareHalfSpace ℂ`. -/
theorem points_nontrivial (H : Horosphere) : ∃ p q : PoincareHalfSpace ℂ,
    p ∈ H.points ∧ q ∈ H.points ∧ p ≠ q := by
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty =>
    let p : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((0 : ℂ), scale), scale_pos⟩
    let q : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((1 : ℂ), scale), scale_pos⟩
    refine ⟨p, q, by simp [p], by simp [q], fun h ↦ ?_⟩
    have hf : (0 : ℂ) = 1 := congrArg (fun r : PoincareHalfSpace ℂ ↦ r.1.fst) h
    norm_num at hf
  | coe c =>
    let p : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 (c, scale), scale_pos⟩
    let q : PoincareHalfSpace ℂ :=
      ofSubtype ⟨WithLp.toLp 2 (c + ((scale / 2 : ℝ) : ℂ), scale / 2),
        by rw [mem_upperHalfSpaceSet_iff, WithLp.toLp_snd]; positivity⟩
    refine ⟨p, q, ?_, ?_, fun h ↦ ?_⟩
    · simp [p, sq]
    · simp only [q, mem_points_coe, val_ofSubtype, WithLp.toLp_fst, add_sub_cancel_left,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, height_ofSubtype, WithLp.toLp_snd]
      ring
    · have hh : scale = scale / 2 := congrArg height h
      linarith

/-- Two horospheres with identical point sets in `Metric.PoincareHalfSpace ℂ` are equal. -/
theorem points_injective : Function.Injective Horosphere.points := by
  rintro ⟨c₁, s₁, hs₁⟩ ⟨c₂, s₂, hs₂⟩ hpts
  induction c₁ using OnePoint.rec with
  | infty =>
    induction c₂ using OnePoint.rec with
    | infty =>
      let p : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((0 : ℂ), s₁), hs₁⟩
      have hp₂ : p ∈ (⟨∞, s₂, hs₂⟩ : Horosphere).points := hpts ▸ (by simp [p])
      have hs : s₁ = s₂ := by simpa [p] using hp₂
      subst hs; rfl
    | coe c₂ =>
      exfalso
      let p : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 (c₂ + ((s₂ + 1 : ℝ) : ℂ), s₁), hs₁⟩
      have hp₂ : p ∈ (⟨(c₂ : OnePoint ℂ), s₂, hs₂⟩ : Horosphere).points := hpts ▸ (by simp [p])
      have heq : (s₂ + 1) ^ 2 + s₁ ^ 2 = s₂ * s₁ := by
        simpa [p, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_eq_abs, sq_abs] using hp₂
      nlinarith [sq_nonneg (s₂ - s₁ / 2), hs₁, hs₂]
  | coe c₁ =>
    induction c₂ using OnePoint.rec with
    | infty =>
      exfalso
      let p : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 (c₁ + ((s₁ + 1 : ℝ) : ℂ), s₂), hs₂⟩
      have hp₁ : p ∈ (⟨(c₁ : OnePoint ℂ), s₁, hs₁⟩ : Horosphere).points :=
        hpts.symm ▸ (by simp [p])
      have heq : (s₁ + 1) ^ 2 + s₂ ^ 2 = s₁ * s₂ := by
        simpa [p, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_eq_abs, sq_abs] using hp₁
      nlinarith [sq_nonneg (s₁ - s₂ / 2), hs₁, hs₂]
    | coe c₂ =>
      let p₁ : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 (c₁, s₁), hs₁⟩
      let p₂ : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 (c₂, s₂), hs₂⟩
      have hp₁' : p₁ ∈ (⟨(c₂ : OnePoint ℂ), s₂, hs₂⟩ : Horosphere).points :=
        hpts ▸ (by simp [p₁, sq])
      have hp₂' : p₂ ∈ (⟨(c₁ : OnePoint ℂ), s₁, hs₁⟩ : Horosphere).points :=
        hpts.symm ▸ (by simp [p₂, sq])
      have heq₁ : ‖c₁ - c₂‖ ^ 2 + s₁ ^ 2 = s₂ * s₁ := by simpa [p₁] using hp₁'
      have heq₂ : ‖c₂ - c₁‖ ^ 2 + s₂ ^ 2 = s₁ * s₂ := by simpa [p₂] using hp₂'
      have hs₁_le : s₁ ≤ s₂ :=
        le_of_mul_le_mul_right (by nlinarith [sq_nonneg ‖c₁ - c₂‖]) hs₁
      have hs₂_le : s₂ ≤ s₁ :=
        le_of_mul_le_mul_right (by nlinarith [sq_nonneg ‖c₂ - c₁‖]) hs₂
      have hs : s₁ = s₂ := le_antisymm hs₁_le hs₂_le
      have hc : c₁ = c₂ :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [hs])))
      subst hs hc; rfl

/-- Distinct concentric horospheres have disjoint point sets. -/
theorem disjoint_points_of_center_eq {H₁ H₂ : Horosphere} (hc : H₁.center = H₂.center)
    (hne : H₁ ≠ H₂) : Disjoint H₁.points H₂.points := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have hscale : H₁.scale ≠ H₂.scale := fun h ↦ hne (Horosphere.ext hc h)
  cases H₁ with | mk c₁ s₁ hs₁ =>
  cases H₂ with | mk c₂ s₂ hs₂ =>
  dsimp at hc hscale; subst hc
  induction c₁ using OnePoint.rec with
  | infty =>
    have h1 : p.height = s₁ := by simpa using hp₁
    have h2 : p.height = s₂ := by simpa using hp₂
    exact hscale (h1.symm.trans h2)
  | coe c =>
    have h1 : ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 = s₁ * p.height := by simpa using hp₁
    have h2 : ‖p.1.fst - c‖ ^ 2 + p.height ^ 2 = s₂ * p.height := by simpa using hp₂
    exact hscale (mul_right_cancel₀ p.height_pos.ne' (h1.symm.trans h2))

/-! ### Reference horosphere, canonical basepoint, and canonical `SL(2, ℂ)` lift -/

/-- Reference horosphere `H_ref = (∞, 1)`, passing through `quatOrigin = (0, 1)`. -/
def ref : Horosphere := ⟨∞, 1, one_pos⟩

/-- Boundary center of `Horosphere.ref` is `∞`. -/
@[simp, grind =] theorem ref_center : ref.center = ∞ := (rfl)

/-- Scale of `Horosphere.ref` is `1`. -/
@[simp, grind =] theorem ref_scale : ref.scale = 1 := (rfl)

/-- Canonical basepoint on a horosphere `H`: `(0, H.scale)` if `H.center = ∞`, and `(c, H.scale)`
if `H.center = c`. -/
noncomputable def basePoint (H : Horosphere) : PoincareHalfSpace ℂ :=
  ofSubtype ⟨WithLp.toLp 2 (OnePoint.rec (0 : ℂ) id H.center, H.scale), H.scale_pos⟩

/-- Definitional formula for `Horosphere.basePoint`. -/
theorem basePoint_def (H : Horosphere) :
    H.basePoint =
      ofSubtype ⟨WithLp.toLp 2 (OnePoint.rec (0 : ℂ) id H.center, H.scale), H.scale_pos⟩ :=
  (rfl)

/-- Height coordinate of `H.basePoint` equals `H.scale`. -/
@[simp, grind =] theorem basePoint_height (H : Horosphere) : H.basePoint.height = H.scale :=
  (rfl)

/-- Horizontal complex coordinate of `H.basePoint` when `H.center = ∞`. -/
theorem basePoint_fst_of_center_eq_infty {H : Horosphere} (hc : H.center = ∞) :
    H.basePoint.1.fst = 0 := by cases H; dsimp at hc; subst hc; rfl

/-- Horizontal complex coordinate of `H.basePoint` when `H.center = (c : OnePoint ℂ)`. -/
theorem basePoint_fst_of_center_eq_coe {H : Horosphere} {c : ℂ}
    (hc : H.center = (c : OnePoint ℂ)) : H.basePoint.1.fst = c := by
  cases H; dsimp at hc; subst hc; rfl

/-- Horizontal complex coordinate of `(⟨∞, s, hs⟩ : Horosphere).basePoint`. -/
@[simp, grind =] theorem basePoint_fst_infty (s : ℝ) (hs : 0 < s) :
    (⟨∞, s, hs⟩ : Horosphere).basePoint.1.fst = 0 := (rfl)

/-- Horizontal complex coordinate of `(⟨(c : OnePoint ℂ), s, hs⟩ : Horosphere).basePoint`. -/
@[simp, grind =] theorem basePoint_fst_coe (c : ℂ) (s : ℝ) (hs : 0 < s) :
    (⟨(c : OnePoint ℂ), s, hs⟩ : Horosphere).basePoint.1.fst = c := (rfl)

/-- The canonical basepoint of `Horosphere.ref` is `quatOrigin`. -/
@[simp, grind =] theorem basePoint_ref : ref.basePoint = quatOrigin := by
  rw [ext_iff, quatOrigin_fst, quatOrigin_height]; exact ⟨rfl, rfl⟩

/-- Every horosphere contains its canonical basepoint. -/
theorem basePoint_mem_points (H : Horosphere) : H.basePoint ∈ H.points := by
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec <;> simp [sq]

/-- Canonical `SL(2, ℂ)` lift mapping `Horosphere.ref` to `H`: `borelSL2 H.basePoint` when
`H.center = ∞`, and `borelSL2 H.basePoint * rotSL2 (π / 2)` when `H.center` is finite. -/
noncomputable def baseLift (H : Horosphere) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  OnePoint.rec
    (borelSL2 H.basePoint)
    (fun _ ↦ borelSL2 H.basePoint * rotSL2 (Real.pi / 2))
    H.center

/-- Definitional formula for `Horosphere.baseLift`. -/
theorem baseLift_def (H : Horosphere) :
    H.baseLift = OnePoint.rec
      (borelSL2 H.basePoint)
      (fun _ ↦ borelSL2 H.basePoint * rotSL2 (Real.pi / 2))
      H.center := (rfl)

/-- Explicit formula for `H.baseLift` when `H.center = ∞`. -/
theorem baseLift_of_center_eq_infty {H : Horosphere} (hc : H.center = ∞) :
    H.baseLift = borelSL2 H.basePoint := by cases H; dsimp at hc; subst hc; rfl

/-- Explicit formula for `H.baseLift` when `H.center = (c : OnePoint ℂ)`. -/
theorem baseLift_of_center_eq_coe {H : Horosphere} {c : ℂ} (hc : H.center = (c : OnePoint ℂ)) :
    H.baseLift = borelSL2 H.basePoint * rotSL2 (Real.pi / 2) := by
  cases H; dsimp at hc; subst hc; rfl

/-- Canonical lift of the reference horosphere `Horosphere.ref` is `1`. -/
@[simp, grind =] theorem baseLift_ref : ref.baseLift = 1 := by
  rw [baseLift_of_center_eq_infty rfl, basePoint_ref, borelSL2_quatOrigin]

private lemma rotSL2_smul_quatOrigin (θ : ℝ) : rotSL2 θ • quatOrigin = quatOrigin := by
  rw [smul_quatOrigin_eq_iff, rotSL2_def, Matrix.specialUnitaryGroup.coe_toSL]
  exact (su2Rot θ).2

/-- `H.baseLift` maps `quatOrigin` to `H.basePoint`. -/
@[simp, grind =] theorem baseLift_smul_quatOrigin (H : Horosphere) :
    H.baseLift • quatOrigin = H.basePoint := by
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty => rw [baseLift_of_center_eq_infty rfl, borelSL2_smul_quatOrigin]
  | coe c =>
    rw [baseLift_of_center_eq_coe rfl, mul_smul, rotSL2_smul_quatOrigin,
      borelSL2_smul_quatOrigin]

/-- Under `moebiusBoundary H.baseLift`, `∞` maps to `H.center`. -/
theorem moebiusBoundary_baseLift_infty (H : Horosphere) :
    moebiusBoundary H.baseLift ∞ = H.center := by
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty =>
    rw [baseLift_of_center_eq_infty rfl, moebiusBoundary_infty, borelSL2_apply_one_zero]; simp
  | coe c =>
    rw [baseLift_of_center_eq_coe rfl, moebiusBoundary_mul]
    have hrot : moebiusBoundary (rotSL2 (Real.pi / 2)) ∞ = ((0 : ℂ) : OnePoint ℂ) := by
      rw [moebiusBoundary_infty, coe_rotSL2, su2Rot_apply_one_zero, su2Rot_apply_zero_zero,
        Real.sin_pi_div_two, Real.cos_pi_div_two]; simp
    have hborel : moebiusBoundary (borelSL2 (⟨(c : OnePoint ℂ), scale, scale_pos⟩ :
        Horosphere).basePoint) ((0 : ℂ) : OnePoint ℂ) = (c : OnePoint ℂ) := by
      have hsqrt : (Real.sqrt scale : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr scale_pos).ne'
      rw [moebiusBoundary_coe, borelSL2_apply_one_zero, borelSL2_apply_one_one,
        borelSL2_apply_zero_zero, borelSL2_apply_zero_one, basePoint_height, basePoint_fst_coe]
      simp only [mul_zero, zero_add, one_div, inv_eq_zero, hsqrt, ↓reduceIte, div_inv_eq_mul]
      congr 1; field_simp [hsqrt]
    rw [hrot, hborel]

/-! ### Isometric `SL(2, ℂ)` action on horospheres and horoballs -/

/-- Left action of `SL(2, ℂ)` on `Horosphere`, preserving point sets via `g • p`. -/
noncomputable instance instSMulSL2Horosphere :
    SMul (Matrix.SpecialLinearGroup (Fin 2) ℂ) Horosphere where
  smul g H :=
    ⟨moebiusBoundary g H.center,
      OnePoint.rec
        (if g 1 0 = 0 then H.scale * ‖g 0 0‖ ^ 2 else (H.scale * ‖g 1 0‖ ^ 2)⁻¹)
        (fun c ↦ if g 1 0 * c + g 1 1 = 0 then (H.scale * ‖g 1 0‖ ^ 2)⁻¹
          else H.scale / ‖g 1 0 * c + g 1 1‖ ^ 2)
        H.center,
      by
        have hdet := sl2_det_eq_one g
        have hscale := H.scale_pos
        cases H with | mk center scale scale_pos =>
        induction center using OnePoint.rec with
        | infty =>
          change 0 < if g 1 0 = 0 then scale * ‖g 0 0‖ ^ 2 else (scale * ‖g 1 0‖ ^ 2)⁻¹
          split_ifs with hc
          · have had : g 0 0 * g 1 1 = 1 := by simpa [hc] using hdet
            exact mul_pos hscale (sq_pos_of_pos (norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one had)))
          · exact inv_pos.mpr (mul_pos hscale (sq_pos_of_pos (norm_pos_iff.mpr hc)))
        | coe c =>
          change 0 < if g 1 0 * c + g 1 1 = 0 then (scale * ‖g 1 0‖ ^ 2)⁻¹
            else scale / ‖g 1 0 * c + g 1 1‖ ^ 2
          split_ifs with hden
          · have hc0 : g 1 0 ≠ 0 := fun hz ↦ by
              have hd0 : g 1 1 = 0 := by simpa [hz] using hden
              simp [hz, hd0] at hdet
            exact inv_pos.mpr (mul_pos hscale (sq_pos_of_pos (norm_pos_iff.mpr hc0)))
          · exact div_pos hscale (sq_pos_of_pos (norm_pos_iff.mpr hden))⟩

/-- Boundary center of `g • H` is `moebiusBoundary g H.center`. -/
@[simp, grind =] theorem smul_center (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H : Horosphere) :
    (g • H).center = moebiusBoundary g H.center := (rfl)

/-- Scale of `g • H` when `H.center = ∞` and `g 1 0 = 0`. -/
theorem smul_scale_infty_of_eq_zero {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} {H : Horosphere}
    (hc : H.center = ∞) (h10 : g 1 0 = 0) : (g • H).scale = H.scale * ‖g 0 0‖ ^ 2 := by
  cases H with | mk center scale scale_pos =>
  dsimp at hc; subst hc; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h h10)

/-- Scale of `g • H` when `H.center = ∞` and `g 1 0 ≠ 0`. -/
theorem smul_scale_infty_of_ne_zero {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} {H : Horosphere}
    (hc : H.center = ∞) (h10 : g 1 0 ≠ 0) : (g • H).scale = (H.scale * ‖g 1 0‖ ^ 2)⁻¹ := by
  cases H with | mk center scale scale_pos =>
  dsimp at hc; subst hc; exact ite_eq_right_iff.mpr fun h ↦ False.elim (h10 h)

/-- Scale of `g • H` when `H.center = (c : OnePoint ℂ)` and `g 1 0 * c + g 1 1 = 0`. -/
theorem smul_scale_coe_of_eq_zero {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} {H : Horosphere}
    {c : ℂ} (hc : H.center = (c : OnePoint ℂ)) (hden : g 1 0 * c + g 1 1 = 0) :
    (g • H).scale = (H.scale * ‖g 1 0‖ ^ 2)⁻¹ := by
  cases H with | mk center scale scale_pos =>
  dsimp at hc; subst hc; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hden)

/-- Scale of `g • H` when `H.center = (c : OnePoint ℂ)` and `g 1 0 * c + g 1 1 ≠ 0`. -/
theorem smul_scale_coe_of_ne_zero {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} {H : Horosphere}
    {c : ℂ} (hc : H.center = (c : OnePoint ℂ)) (hden : g 1 0 * c + g 1 1 ≠ 0) :
    (g • H).scale = H.scale / ‖g 1 0 * c + g 1 1‖ ^ 2 := by
  cases H with | mk center scale scale_pos =>
  dsimp at hc; subst hc; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hden h)

private noncomputable def radRatio (H : Horosphere) (p : PoincareHalfSpace ℂ) : ℝ :=
  OnePoint.rec
    (H.scale / p.height)
    (fun c ↦ (‖p.1.fst - c‖ ^ 2 + p.height ^ 2) / (H.scale * p.height))
    H.center

private lemma radRatio_infty {H : Horosphere} (hc : H.center = ∞) (p : PoincareHalfSpace ℂ) :
    radRatio H p = H.scale / p.height := by cases H; dsimp at hc; subst hc; rfl

private lemma radRatio_coe {H : Horosphere} {c : ℂ} (hc : H.center = (c : OnePoint ℂ))
    (p : PoincareHalfSpace ℂ) :
    radRatio H p = (‖p.1.fst - c‖ ^ 2 + p.height ^ 2) / (H.scale * p.height) := by
  cases H; dsimp at hc; subst hc; rfl

private lemma normSq_toQuaternion_sub_ofComplex (r : PoincareHalfSpace ℂ) (c : ℂ) :
    Quaternion.normSq (toQuaternion r - Quaternion.ofComplex c) =
      ‖r.1.fst - c‖ ^ 2 + r.height ^ 2 := by
  have hsub : toQuaternion r - Quaternion.ofComplex c =
      Quaternion.ofComplex (r.1.fst - c) +
        Quaternion.ofComplex (r.height : ℂ) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by
    rw [toQuaternion_eq_cayleyDickson, map_sub]; abel
  have hq : Quaternion.ofComplex (r.1.fst - c) +
        Quaternion.ofComplex (r.height : ℂ) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) =
      (⟨(r.1.fst - c).re, (r.1.fst - c).im, r.height, 0⟩ : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.coe_jUnit]
    change (⟨(r.1.fst - c).re, (r.1.fst - c).im, 0, 0⟩ : ℍ[ℝ]) +
        (⟨r.height, 0, 0, 0⟩ : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = _
    ext <;> simp
  rw [hsub, hq, Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]; ring

private lemma toQuaternion_inv_smul_sub_mul_quatAutomorphy
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) (p : PoincareHalfSpace ℂ) :
    (toQuaternion (g⁻¹ • p) - Quaternion.ofComplex c) * quatAutomorphy g⁻¹ p =
      Quaternion.ofComplex (g 1 0 * c + g 1 1) * toQuaternion p -
        Quaternion.ofComplex (g 0 0 * c + g 0 1) := by
  have h00 := sl2_inv_entry_zero_zero g
  have h01 := sl2_inv_entry_zero_one g
  have h10 := sl2_inv_entry_one_zero g
  have h11 := sl2_inv_entry_one_one g
  rw [sub_mul, toQuaternion_smul_mul_quatAutomorphy, quatAutomorphy_def, h00, h01, h10, h11,
    mul_add, ← mul_assoc, ← map_mul, ← map_mul, mul_comm c (-g 1 0), mul_comm c (g 0 0)]
  simp only [neg_mul, map_neg, map_add, map_mul, add_mul]
  abel

private lemma radRatio_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H : Horosphere)
    (p : PoincareHalfSpace ℂ) : radRatio (g • H) p = radRatio H (g⁻¹ • p) := by
  have hdet := sl2_det_eq_one g
  have hJ_pos : 0 < Quaternion.normSq (quatAutomorphy g⁻¹ p) := normSq_quatAutomorphy_pos g⁻¹ p
  have hJ_ne : Quaternion.normSq (quatAutomorphy g⁻¹ p) ≠ 0 := hJ_pos.ne'
  have ht_ne : p.height ≠ 0 := p.height_pos.ne'
  have hscale_ne : H.scale ≠ 0 := H.scale_pos.ne'
  have hh_inv : (g⁻¹ • p).height = p.height / Quaternion.normSq (quatAutomorphy g⁻¹ p) :=
    smul_height_eq_div_normSq g⁻¹ p
  have hJ_eq : Quaternion.normSq (quatAutomorphy g⁻¹ p) =
      ‖-(g 1 0) * p.1.fst + g 0 0‖ ^ 2 + ‖-(g 1 0)‖ ^ 2 * p.height ^ 2 := by
    rw [normSq_quatAutomorphy, sl2_inv_entry_one_zero, sl2_inv_entry_one_one]
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty =>
    by_cases hc : g 1 0 = 0
    · have had : g 0 0 * g 1 1 = 1 := by simpa [hc] using hdet
      have ha_norm_ne : ‖g 0 0‖ ≠ 0 := norm_ne_zero_iff.mpr (left_ne_zero_of_mul_eq_one had)
      have hcenter : (g • (⟨∞, scale, scale_pos⟩ : Horosphere)).center = ∞ := by simp [hc]
      have hscale_eq : (g • (⟨∞, scale, scale_pos⟩ : Horosphere)).scale =
          scale * ‖g 0 0‖ ^ 2 := smul_scale_infty_of_eq_zero rfl hc
      rw [radRatio_infty hcenter, hscale_eq, radRatio_infty rfl, hh_inv, hJ_eq]
      simp [hc]; field_simp [ha_norm_ne, ht_ne]
    · have hc_norm_ne : ‖g 1 0‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      have hcenter : (g • (⟨∞, scale, scale_pos⟩ : Horosphere)).center =
          ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ) := by simp [hc]
      have hscale_eq : (g • (⟨∞, scale, scale_pos⟩ : Horosphere)).scale =
          (scale * ‖g 1 0‖ ^ 2)⁻¹ := smul_scale_infty_of_ne_zero rfl hc
      have hJ_factor : Quaternion.normSq (quatAutomorphy g⁻¹ p) =
          ‖g 1 0‖ ^ 2 * (‖p.1.fst - g 0 0 / g 1 0‖ ^ 2 + p.height ^ 2) := by
        have hlin : -(g 1 0) * p.1.fst + g 0 0 = (-g 1 0) * (p.1.fst - g 0 0 / g 1 0) := by
          field_simp [hc]; ring
        rw [hJ_eq, hlin, norm_mul, norm_neg, mul_pow]; ring
      rw [radRatio_coe hcenter, hscale_eq, radRatio_infty rfl, hh_inv, hJ_factor]
      field_simp [hc_norm_ne, ht_ne, hscale_ne]
  | coe c =>
    by_cases hden : g 1 0 * c + g 1 1 = 0
    · have hc0 : g 1 0 ≠ 0 := fun hz ↦ by
        have hd0 : g 1 1 = 0 := by simpa [hz] using hden
        simp [hz, hd0] at hdet
      have hc0_norm_ne : ‖g 1 0‖ ≠ 0 := norm_ne_zero_iff.mpr hc0
      have hnum : g 0 0 * c + g 0 1 = -(g 1 0)⁻¹ := by
        have hd : g 1 1 = -(g 1 0 * c) := eq_neg_of_add_eq_zero_right hden
        rw [hd] at hdet
        apply mul_right_cancel₀ hc0
        rw [neg_mul, inv_mul_cancel₀ hc0]
        linear_combination -hdet
      have hquat := toQuaternion_inv_smul_sub_mul_quatAutomorphy g c p
      rw [hden, hnum, map_zero, zero_mul, zero_sub, map_neg, map_inv₀, neg_neg] at hquat
      have hnsq := congrArg Quaternion.normSq hquat
      rw [map_mul, normSq_toQuaternion_sub_ofComplex, Quaternion.normSq_inv,
        Quaternion.normSq_ofComplex] at hnsq
      have hcenter : (g • (⟨(c : OnePoint ℂ), scale, scale_pos⟩ : Horosphere)).center = ∞ := by
        simp [hden]
      have hscale_eq : (g • (⟨(c : OnePoint ℂ), scale, scale_pos⟩ : Horosphere)).scale =
          (scale * ‖g 1 0‖ ^ 2)⁻¹ := smul_scale_coe_of_eq_zero rfl hden
      have hnum_lhs : ‖(g⁻¹ • p).1.fst - c‖ ^ 2 + (g⁻¹ • p).height ^ 2 =
          (‖g 1 0‖ ^ 2 * Quaternion.normSq (quatAutomorphy g⁻¹ p))⁻¹ := by
        apply mul_right_cancel₀ hJ_ne
        rw [hnsq, mul_inv, inv_mul_cancel_right₀ hJ_ne]
      rw [radRatio_infty hcenter, hscale_eq, radRatio_coe rfl, hnum_lhs, hh_inv]
      field_simp [hc0_norm_ne, hJ_ne, ht_ne, hscale_ne]
    · have hden_norm_ne : ‖g 1 0 * c + g 1 1‖ ≠ 0 := norm_ne_zero_iff.mpr hden
      let w : ℂ := g 1 0 * c + g 1 1
      let c' : ℂ := (g 0 0 * c + g 0 1) / w
      have hc'_eq : g 0 0 * c + g 0 1 = w * c' := by
        dsimp [c', w]; exact (mul_div_cancel₀ _ hden).symm
      have hquat := toQuaternion_inv_smul_sub_mul_quatAutomorphy g c p
      rw [show g 1 0 * c + g 1 1 = w from rfl, hc'_eq, map_mul, ← mul_sub] at hquat
      have hnsq := congrArg Quaternion.normSq hquat
      rw [map_mul, map_mul, normSq_toQuaternion_sub_ofComplex, normSq_toQuaternion_sub_ofComplex,
        Quaternion.normSq_ofComplex] at hnsq
      have hcenter : (g • (⟨(c : OnePoint ℂ), scale, scale_pos⟩ : Horosphere)).center =
          (c' : OnePoint ℂ) := by simp [hden, c', w]
      have hscale_eq : (g • (⟨(c : OnePoint ℂ), scale, scale_pos⟩ : Horosphere)).scale =
          scale / ‖w‖ ^ 2 := smul_scale_coe_of_ne_zero rfl hden
      have hnum_lhs : ‖(g⁻¹ • p).1.fst - c‖ ^ 2 + (g⁻¹ • p).height ^ 2 =
          ‖w‖ ^ 2 * (‖p.1.fst - c'‖ ^ 2 + p.height ^ 2) /
            Quaternion.normSq (quatAutomorphy g⁻¹ p) := by
        apply mul_right_cancel₀ hJ_ne
        rw [div_mul_cancel₀ _ hJ_ne, hnsq]
      rw [radRatio_coe hcenter, hscale_eq, radRatio_coe rfl, hnum_lhs, hh_inv]
      field_simp [hden_norm_ne, hJ_ne, ht_ne, hscale_ne]

private lemma mem_points_iff_radRatio_eq_one (H : Horosphere) (p : PoincareHalfSpace ℂ) :
    p ∈ H.points ↔ radRatio H p = 1 := by
  have ht : 0 < p.height := p.height_pos
  have hs : 0 < H.scale := H.scale_pos
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty =>
    rw [mem_points_infty, radRatio_infty rfl, div_eq_one_iff_eq ht.ne', eq_comm]
  | coe c =>
    rw [mem_points_coe, radRatio_coe rfl, div_eq_one_iff_eq (mul_pos hs ht).ne']

private lemma mem_horoball_iff_radRatio_le_one (H : Horosphere) (p : PoincareHalfSpace ℂ) :
    p ∈ H.horoball ↔ radRatio H p ≤ 1 := by
  have ht : 0 < p.height := p.height_pos
  have hs : 0 < H.scale := H.scale_pos
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty => rw [mem_horoball_infty, radRatio_infty rfl, div_le_one ht]
  | coe c => rw [mem_horoball_coe, radRatio_coe rfl, div_le_one (mul_pos hs ht)]

private lemma mem_openHoroball_iff_radRatio_lt_one (H : Horosphere) (p : PoincareHalfSpace ℂ) :
    p ∈ H.openHoroball ↔ radRatio H p < 1 := by
  have ht : 0 < p.height := p.height_pos
  have hs : 0 < H.scale := H.scale_pos
  cases H with | mk center scale scale_pos =>
  induction center using OnePoint.rec with
  | infty => rw [mem_openHoroball_infty, radRatio_infty rfl, div_lt_one ht]
  | coe c => rw [mem_openHoroball_coe, radRatio_coe rfl, div_lt_one (mul_pos hs ht)]

/-- Point-set equivariance of the `SL(2, ℂ)` action on horospheres:
`p ∈ (g • H).points ↔ g⁻¹ • p ∈ H.points`. -/
theorem mem_smul_points_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H : Horosphere)
    (p : PoincareHalfSpace ℂ) : p ∈ (g • H).points ↔ g⁻¹ • p ∈ H.points := by
  rw [mem_points_iff_radRatio_eq_one, mem_points_iff_radRatio_eq_one, radRatio_smul]

/-- Closed horoball equivariance of the `SL(2, ℂ)` action:
`p ∈ (g • H).horoball ↔ g⁻¹ • p ∈ H.horoball`. -/
theorem mem_smul_horoball_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H : Horosphere)
    (p : PoincareHalfSpace ℂ) : p ∈ (g • H).horoball ↔ g⁻¹ • p ∈ H.horoball := by
  rw [mem_horoball_iff_radRatio_le_one, mem_horoball_iff_radRatio_le_one, radRatio_smul]

/-- Open horoball equivariance of the `SL(2, ℂ)` action:
`p ∈ (g • H).openHoroball ↔ g⁻¹ • p ∈ H.openHoroball`. -/
theorem mem_smul_openHoroball_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H : Horosphere)
    (p : PoincareHalfSpace ℂ) : p ∈ (g • H).openHoroball ↔ g⁻¹ • p ∈ H.openHoroball := by
  rw [mem_openHoroball_iff_radRatio_lt_one, mem_openHoroball_iff_radRatio_lt_one, radRatio_smul]

/-- Left group action `MulAction` of `SL(2, ℂ)` on `Horosphere`. -/
noncomputable instance instMulActionSL2Horosphere :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) Horosphere where
  one_smul H := points_injective <| Set.ext fun p ↦ by
    rw [mem_smul_points_iff, inv_one, one_smul]
  mul_smul g₁ g₂ H := points_injective <| Set.ext fun p ↦ by
    rw [mem_smul_points_iff, mem_smul_points_iff, mem_smul_points_iff, mul_inv_rev, mul_smul]

/-- Negating `g ∈ SL(2, ℂ)` leaves its action on `Horosphere` unchanged. -/
@[simp, grind =] theorem neg_smul_horosphere (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (H : Horosphere) : (-g) • H = g • H :=
  points_injective <| Set.ext fun p ↦ by
    rw [mem_smul_points_iff, mem_smul_points_iff, inv_neg, neg_smul]

/-- Every horosphere `H` equals `H.baseLift • Horosphere.ref`. -/
@[simp, grind =] theorem baseLift_smul_ref (H : Horosphere) : H.baseLift • ref = H := by
  apply Horosphere.ext
  · rw [smul_center, ref_center, moebiusBoundary_baseLift_infty]
  · cases H with | mk center scale scale_pos =>
    induction center using OnePoint.rec with
    | infty =>
      rw [baseLift_of_center_eq_infty rfl,
        smul_scale_infty_of_eq_zero ref_center (borelSL2_apply_one_zero _)]
      simp [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt scale_pos.le]
    | coe c =>
      have hsqrt_pos : 0 < Real.sqrt scale := Real.sqrt_pos.mpr scale_pos
      have h10 : (⟨(c : OnePoint ℂ), scale, scale_pos⟩ : Horosphere).baseLift 1 0 =
          ((Real.sqrt scale)⁻¹ : ℂ) := by
        rw [baseLift_of_center_eq_coe rfl]
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          borelSL2_apply_one_zero, borelSL2_apply_one_one, coe_rotSL2,
          su2Rot_apply_zero_zero, su2Rot_apply_one_zero, Real.cos_pi_div_two,
          Real.sin_pi_div_two]
        simp [basePoint_height]
      have h10_ne : (⟨(c : OnePoint ℂ), scale, scale_pos⟩ : Horosphere).baseLift 1 0 ≠ 0 := by
        rw [h10]; simp [hsqrt_pos.ne']
      rw [smul_scale_infty_of_ne_zero ref_center h10_ne, h10]
      simp [Real.norm_of_nonneg hsqrt_pos.le, Real.sq_sqrt scale_pos.le]

/-- `SL(2, ℂ)` acts transitively on `Horosphere`. -/
instance instIsPretransitiveSL2Horosphere :
    MulAction.IsPretransitive (Matrix.SpecialLinearGroup (Fin 2) ℂ) Horosphere :=
  .of_orbit fun H ↦ ⟨H.baseLift, H.baseLift_smul_ref⟩

end Horosphere

/-! ### Geodesics, signed distance between horospheres, and tangency -/

/-- Unit-speed vertical geodesic `t ↦ (0, exp (-t))` in `Metric.PoincareHalfSpace ℂ`,
oriented from `∞` (`t → -∞`) toward `0` (`t → +∞`). -/
noncomputable def verticalGeodesic (t : ℝ) : PoincareHalfSpace ℂ :=
  ofSubtype ⟨WithLp.toLp 2 ((0 : ℂ), Real.exp (-t)), Real.exp_pos (-t)⟩

/-- Definitional formula for `verticalGeodesic`. -/
theorem verticalGeodesic_def (t : ℝ) :
    verticalGeodesic t = ofSubtype ⟨WithLp.toLp 2 ((0 : ℂ), Real.exp (-t)), Real.exp_pos (-t)⟩ :=
  (rfl)

/-- Horizontal coordinate of `verticalGeodesic t` is `0`. -/
@[simp, grind =] theorem verticalGeodesic_fst (t : ℝ) : (verticalGeodesic t).1.fst = 0 := (rfl)

/-- Height coordinate of `verticalGeodesic t` is `Real.exp (-t)`. -/
@[simp, grind =] theorem verticalGeodesic_height (t : ℝ) :
    (verticalGeodesic t).height = Real.exp (-t) := (rfl)

/-- At `t = 0`, `verticalGeodesic 0` passes through `quatOrigin`. -/
@[simp, grind =] theorem verticalGeodesic_zero : verticalGeodesic 0 = quatOrigin := by
  rw [ext_iff]; simp

/-- Exact hyperbolic distance along `verticalGeodesic`:
`dist (verticalGeodesic s) (verticalGeodesic t) = |s - t|`. -/
theorem dist_verticalGeodesic (s t : ℝ) :
    dist (verticalGeodesic s) (verticalGeodesic t) = |s - t| := by
  let τ : ℝ → UpperHalfPlane := fun u ↦ ⟨⟨0, Real.exp (-u)⟩, Real.exp_pos (-u)⟩
  have himg : ∀ u, upperHalfPlaneToQuatHalfSpace (τ u) = verticalGeodesic u := fun u ↦ by
    rw [ext_iff]; simp [τ]
  rw [← himg s, ← himg t, dist_upperHalfPlaneToQuatHalfSpace,
    UpperHalfPlane.dist_of_re_eq (by simp [τ]), Real.dist_eq]
  change |Real.log (Real.exp (-s)) - Real.log (Real.exp (-t))| = |s - t|
  rw [Real.log_exp, Real.log_exp, show -s - -t = -(s - t) by ring, abs_neg]

/-- `verticalGeodesic : ℝ → Metric.PoincareHalfSpace ℂ` is a global metric isometry. -/
theorem isometry_verticalGeodesic : Isometry verticalGeodesic :=
  Isometry.of_dist_eq dist_verticalGeodesic

/-- Canonical `SL(2, ℂ)` matrix sending `∞ ↦ z₁` and `0 ↦ z₂` for distinct boundary points
`z₁ ≠ z₂` in `OnePoint ℂ`. -/
noncomputable def canonicalGeodesicLift (z₁ z₂ : OnePoint ℂ) (hz : z₁ ≠ z₂) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  OnePoint.rec
    (fun hz' ↦ OnePoint.rec (fun h ↦ False.elim (h rfl))
      (fun c₂ _ ↦ ⟨Matrix.of ![![1, c₂], ![0, 1]], by simp⟩) z₂ hz')
    (fun c₁ hz' ↦ OnePoint.rec
      (fun _ ↦ ⟨Matrix.of ![![c₁, -1], ![1, 0]], by simp⟩)
      (fun c₂ h ↦ ⟨Matrix.of ![![c₁ / (c₁ - c₂), c₂], ![1 / (c₁ - c₂), 1]], by
        have hne : c₁ - c₂ ≠ 0 :=
          sub_ne_zero.mpr (fun heq ↦ h (congrArg ((↑) : ℂ → OnePoint ℂ) heq))
        rw [Matrix.det_fin_two_of]; field_simp [hne]⟩) z₂ hz')
    z₁ hz

/-- Explicit matrix of `canonicalGeodesicLift ∞ (c₂ : OnePoint ℂ) hz`. -/
theorem canonicalGeodesicLift_infty_coe (c₂ : ℂ) (hz : ∞ ≠ (c₂ : OnePoint ℂ)) :
    (canonicalGeodesicLift ∞ (c₂ : OnePoint ℂ) hz : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![1, c₂], ![0, 1]] := (rfl)

/-- Explicit matrix of `canonicalGeodesicLift (c₁ : OnePoint ℂ) ∞ hz`. -/
theorem canonicalGeodesicLift_coe_infty (c₁ : ℂ) (hz : (c₁ : OnePoint ℂ) ≠ ∞) :
    (canonicalGeodesicLift (c₁ : OnePoint ℂ) ∞ hz : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![c₁, -1], ![1, 0]] := (rfl)

/-- Explicit matrix of `canonicalGeodesicLift (c₁ : OnePoint ℂ) (c₂ : OnePoint ℂ) hz`. -/
theorem canonicalGeodesicLift_coe_coe (c₁ c₂ : ℂ)
    (hz : (c₁ : OnePoint ℂ) ≠ (c₂ : OnePoint ℂ)) :
    (canonicalGeodesicLift (c₁ : OnePoint ℂ) (c₂ : OnePoint ℂ) hz :
        Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![c₁ / (c₁ - c₂), c₂], ![1 / (c₁ - c₂), 1]] := (rfl)

/-- `canonicalGeodesicLift z₁ z₂ hz` maps `∞` to `z₁`. -/
theorem moebiusBoundary_canonicalGeodesicLift_infty (z₁ z₂ : OnePoint ℂ)
    (hz : z₁ ≠ z₂) : moebiusBoundary (canonicalGeodesicLift z₁ z₂ hz) ∞ = z₁ := by
  induction z₁ using OnePoint.rec with
  | infty =>
    induction z₂ using OnePoint.rec with
    | infty => exact False.elim (hz rfl)
    | coe c₂ =>
      have h10 : canonicalGeodesicLift ∞ (c₂ : OnePoint ℂ) hz 1 0 = 0 := rfl
      simp [moebiusBoundary_infty, h10]
  | coe c₁ =>
    induction z₂ using OnePoint.rec with
    | infty =>
      have h00 : canonicalGeodesicLift (c₁ : OnePoint ℂ) ∞ hz 0 0 = c₁ := rfl
      have h10 : canonicalGeodesicLift (c₁ : OnePoint ℂ) ∞ hz 1 0 = 1 := rfl
      simp [moebiusBoundary_infty, h00, h10]
    | coe c₂ =>
      have hne : c₁ - c₂ ≠ 0 :=
        sub_ne_zero.mpr (fun heq ↦ hz (congrArg ((↑) : ℂ → OnePoint ℂ) heq))
      have h00 : canonicalGeodesicLift (c₁ : OnePoint ℂ) (c₂ : OnePoint ℂ) hz 0 0 =
          c₁ / (c₁ - c₂) := rfl
      have h10 : canonicalGeodesicLift (c₁ : OnePoint ℂ) (c₂ : OnePoint ℂ) hz 1 0 =
          1 / (c₁ - c₂) := rfl
      rw [moebiusBoundary_infty, h00, h10]
      simp only [one_div_ne_zero hne, ↓reduceIte]; congr 1; field_simp [hne]

/-- `canonicalGeodesicLift z₁ z₂ hz` maps `0` to `z₂`. -/
theorem moebiusBoundary_canonicalGeodesicLift_zero (z₁ z₂ : OnePoint ℂ)
    (hz : z₁ ≠ z₂) :
    moebiusBoundary (canonicalGeodesicLift z₁ z₂ hz) ((0 : ℂ) : OnePoint ℂ) = z₂ := by
  induction z₁ using OnePoint.rec with
  | infty =>
    induction z₂ using OnePoint.rec with
    | infty => exact False.elim (hz rfl)
    | coe c₂ =>
      have h01 : canonicalGeodesicLift ∞ (c₂ : OnePoint ℂ) hz 0 1 = c₂ := rfl
      have h11 : canonicalGeodesicLift ∞ (c₂ : OnePoint ℂ) hz 1 1 = 1 := rfl
      simp [moebiusBoundary_coe, h01, h11]
  | coe c₁ =>
    induction z₂ using OnePoint.rec with
    | infty =>
      have h11 : canonicalGeodesicLift (c₁ : OnePoint ℂ) ∞ hz 1 1 = 0 := rfl
      simp [moebiusBoundary_coe, h11]
    | coe c₂ =>
      have h01 : canonicalGeodesicLift (c₁ : OnePoint ℂ) (c₂ : OnePoint ℂ) hz 0 1 = c₂ := rfl
      have h11 : canonicalGeodesicLift (c₁ : OnePoint ℂ) (c₂ : OnePoint ℂ) hz 1 1 = 1 := rfl
      simp [moebiusBoundary_coe, h01, h11]

/-- Any `g ∈ SL(2, ℂ)` mapping `∞ ↦ z₁` and `0 ↦ z₂` factors uniquely up to a diagonal matrix as
`canonicalGeodesicLift z₁ z₂ hz * diagSL2 u` for some `u : ℂˣ`. -/
theorem exists_diagSL2_of_moebiusBoundary_eq {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {z₁ z₂ : OnePoint ℂ} (hz : z₁ ≠ z₂)
    (h₁ : moebiusBoundary g ∞ = z₁) (h₂ : moebiusBoundary g ((0 : ℂ) : OnePoint ℂ) = z₂) :
    ∃ u : ℂˣ, g = canonicalGeodesicLift z₁ z₂ hz * diagSL2 u := by
  let g₀ := canonicalGeodesicLift z₁ z₂ hz
  let k := g₀⁻¹ * g
  have hk_inf : moebiusBoundary k ∞ = ∞ := by
    rw [show k = g₀⁻¹ * g from rfl, moebiusBoundary_mul, h₁,
      ← moebiusBoundary_canonicalGeodesicLift_infty z₁ z₂ hz, moebiusBoundary_inv_apply]
  have hk_zero : moebiusBoundary k ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [show k = g₀⁻¹ * g from rfl, moebiusBoundary_mul, h₂,
      ← moebiusBoundary_canonicalGeodesicLift_zero z₁ z₂ hz, moebiusBoundary_inv_apply]
  have hk10 : k 1 0 = 0 := by
    by_contra hne
    simp [moebiusBoundary_infty, hne] at hk_inf
  have hk00_mul_11 : k 0 0 * k 1 1 = 1 := by simpa [hk10] using sl2_det_eq_one k
  have hk11_ne : k 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hk00_mul_11
  have hk01 : k 0 1 = 0 := by
    simpa [moebiusBoundary_coe, hk11_ne] using hk_zero
  let u : ℂˣ := ⟨k 0 0, k 1 1, hk00_mul_11, by rw [mul_comm, hk00_mul_11]⟩
  refine ⟨u, ?_⟩
  have hk_eq : k = diagSL2 u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, hk10, hk01]
  rw [← hk_eq]; simp [k, g₀]

/-- Oriented unit-speed geodesic connecting `z₁` (`t → -∞`) to `z₂` (`t → +∞`) in
`Metric.PoincareHalfSpace ℂ`. -/
noncomputable def orientedGeodesic (z₁ z₂ : OnePoint ℂ) (hz : z₁ ≠ z₂) (t : ℝ) :
    PoincareHalfSpace ℂ :=
  canonicalGeodesicLift z₁ z₂ hz • verticalGeodesic t

/-- Definitional formula for `orientedGeodesic`. -/
theorem orientedGeodesic_def (z₁ z₂ : OnePoint ℂ) (hz : z₁ ≠ z₂) (t : ℝ) :
    orientedGeodesic z₁ z₂ hz t = canonicalGeodesicLift z₁ z₂ hz • verticalGeodesic t := (rfl)

/-- Distance formula along `orientedGeodesic z₁ z₂ hz`. -/
theorem dist_orientedGeodesic (z₁ z₂ : OnePoint ℂ) (hz : z₁ ≠ z₂) (s t : ℝ) :
    dist (orientedGeodesic z₁ z₂ hz s) (orientedGeodesic z₁ z₂ hz t) = |s - t| := by
  rw [orientedGeodesic_def, orientedGeodesic_def, PoincareHalfSpace.dist_smul,
    dist_verticalGeodesic]

/-- `orientedGeodesic z₁ z₂ hz` is a global metric isometry `ℝ → Metric.PoincareHalfSpace ℂ`. -/
theorem isometry_orientedGeodesic (z₁ z₂ : OnePoint ℂ) (hz : z₁ ≠ z₂) :
    Isometry (orientedGeodesic z₁ z₂ hz) :=
  Isometry.of_dist_eq (dist_orientedGeodesic z₁ z₂ hz)

namespace Horosphere

/-- Unique intersection time of `verticalGeodesic` with a horosphere centered at `∞`. -/
theorem verticalGeodesic_mem_points_of_infty {H : Horosphere} (hc : H.center = ∞) (t : ℝ) :
    verticalGeodesic t ∈ H.points ↔ t = -Real.log H.scale := by
  rw [mem_points_of_center_eq_infty hc, verticalGeodesic_height]
  exact ⟨fun h ↦ by have hl := congrArg Real.log h; rw [Real.log_exp] at hl; linarith,
    fun h ↦ by rw [h, neg_neg, Real.exp_log H.scale_pos]⟩

/-- Unique intersection time of `verticalGeodesic` with a horosphere centered at `0`. -/
theorem verticalGeodesic_mem_points_of_zero {H : Horosphere}
    (hc : H.center = ((0 : ℂ) : OnePoint ℂ)) (t : ℝ) :
    verticalGeodesic t ∈ H.points ↔ t = -Real.log H.scale := by
  rw [mem_points_of_center_eq_coe hc, verticalGeodesic_fst, verticalGeodesic_height,
    sub_zero, norm_zero, zero_pow two_ne_zero, zero_add, sq,
    mul_left_inj' (Real.exp_pos (-t)).ne']
  exact ⟨fun h ↦ by have hl := congrArg Real.log h; rw [Real.log_exp] at hl; linarith,
    fun h ↦ by rw [h, neg_neg, Real.exp_log H.scale_pos]⟩

/-- Signed hyperbolic distance between two horospheres with distinct conformal centers.
Positive when the horoballs are disjoint, zero when tangent, and negative when they overlap. -/
noncomputable def signedDist (H₁ H₂ : Horosphere) (hc : H₁.center ≠ H₂.center) : ℝ :=
  let g := canonicalGeodesicLift H₁.center H₂.center hc
  Real.log ((g⁻¹ • H₁).scale / (g⁻¹ • H₂).scale)

/-- Definitional formula for `Horosphere.signedDist`. -/
theorem signedDist_def (H₁ H₂ : Horosphere) (hc : H₁.center ≠ H₂.center) :
    signedDist H₁ H₂ hc =
      let g := canonicalGeodesicLift H₁.center H₂.center hc
      Real.log ((g⁻¹ • H₁).scale / (g⁻¹ • H₂).scale) := (rfl)

private lemma canonicalGeodesicLift_inv_smul_center_left (H₁ H₂ : Horosphere)
    (hc : H₁.center ≠ H₂.center) :
    ((canonicalGeodesicLift H₁.center H₂.center hc)⁻¹ • H₁).center = ∞ := by
  rw [smul_center]
  nth_rw 2 [← moebiusBoundary_canonicalGeodesicLift_infty H₁.center H₂.center hc]
  rw [moebiusBoundary_inv_apply]

private lemma canonicalGeodesicLift_inv_smul_center_right (H₁ H₂ : Horosphere)
    (hc : H₁.center ≠ H₂.center) :
    ((canonicalGeodesicLift H₁.center H₂.center hc)⁻¹ • H₂).center =
      ((0 : ℂ) : OnePoint ℂ) := by
  rw [smul_center]
  nth_rw 2 [← moebiusBoundary_canonicalGeodesicLift_zero H₁.center H₂.center hc]
  rw [moebiusBoundary_inv_apply]

/-- Exact intersection time of `orientedGeodesic H₁.center H₂.center hc` with `H₁`. -/
theorem orientedGeodesic_mem_points_left_iff (H₁ H₂ : Horosphere) (hc : H₁.center ≠ H₂.center)
    (t : ℝ) :
    orientedGeodesic H₁.center H₂.center hc t ∈ H₁.points ↔
      t = -Real.log ((canonicalGeodesicLift H₁.center H₂.center hc)⁻¹ • H₁).scale := by
  have hmem : orientedGeodesic H₁.center H₂.center hc t ∈ H₁.points ↔
      verticalGeodesic t ∈ ((canonicalGeodesicLift H₁.center H₂.center hc)⁻¹ • H₁).points := by
    rw [orientedGeodesic_def, mem_smul_points_iff, inv_inv]
  rw [hmem, verticalGeodesic_mem_points_of_infty
    (canonicalGeodesicLift_inv_smul_center_left H₁ H₂ hc)]

/-- Exact intersection time of `orientedGeodesic H₁.center H₂.center hc` with `H₂`. -/
theorem orientedGeodesic_mem_points_right_iff (H₁ H₂ : Horosphere) (hc : H₁.center ≠ H₂.center)
    (t : ℝ) :
    orientedGeodesic H₁.center H₂.center hc t ∈ H₂.points ↔
      t = -Real.log ((canonicalGeodesicLift H₁.center H₂.center hc)⁻¹ • H₂).scale := by
  have hmem : orientedGeodesic H₁.center H₂.center hc t ∈ H₂.points ↔
      verticalGeodesic t ∈ ((canonicalGeodesicLift H₁.center H₂.center hc)⁻¹ • H₂).points := by
    rw [orientedGeodesic_def, mem_smul_points_iff, inv_inv]
  rw [hmem, verticalGeodesic_mem_points_of_zero
    (canonicalGeodesicLift_inv_smul_center_right H₁ H₂ hc)]

/-- The signed distance equals the difference `t₂ - t₁` between the unique intersection times of
`orientedGeodesic H₁.center H₂.center hc` with `H₂` and `H₁`. -/
theorem signedDist_eq_inter_time_sub {H₁ H₂ : Horosphere} (hc : H₁.center ≠ H₂.center)
    {t₁ t₂ : ℝ} (ht₁ : orientedGeodesic H₁.center H₂.center hc t₁ ∈ H₁.points)
    (ht₂ : orientedGeodesic H₁.center H₂.center hc t₂ ∈ H₂.points) :
    signedDist H₁ H₂ hc = t₂ - t₁ := by
  rw [orientedGeodesic_mem_points_left_iff] at ht₁
  rw [orientedGeodesic_mem_points_right_iff] at ht₂
  let g := canonicalGeodesicLift H₁.center H₂.center hc
  rw [signedDist_def, Real.log_div (g⁻¹ • H₁).scale_pos.ne' (g⁻¹ • H₂).scale_pos.ne', ht₁, ht₂]
  ring

/-- Closed-form signed distance when `H₁` is centered at `∞` and `H₂` at `c₂ : ℂ`. -/
theorem signedDist_infty_coe {H₁ H₂ : Horosphere} (h₁ : H₁.center = ∞)
    {c₂ : ℂ} (h₂ : H₂.center = (c₂ : OnePoint ℂ)) (hc : H₁.center ≠ H₂.center) :
    signedDist H₁ H₂ hc = Real.log (H₁.scale / H₂.scale) := by
  cases H₁ with | mk center₁ scale₁ pos₁ =>
  cases H₂ with | mk center₂ scale₂ pos₂ =>
  dsimp at h₁ h₂; subst h₁ h₂
  let g := canonicalGeodesicLift ∞ (c₂ : OnePoint ℂ) hc
  have hg_inv_10 : g⁻¹ 1 0 = 0 := by
    rw [sl2_inv_entry_one_zero]; change -(canonicalGeodesicLift ∞ (c₂ : OnePoint ℂ) hc 1 0) = 0
    rw [canonicalGeodesicLift_infty_coe]; simp
  have hg_inv_00 : g⁻¹ 0 0 = 1 := by
    rw [sl2_inv_entry_zero_zero]; change canonicalGeodesicLift ∞ (c₂ : OnePoint ℂ) hc 1 1 = 1
    rw [canonicalGeodesicLift_infty_coe]; simp
  have hg_inv_11 : g⁻¹ 1 1 = 1 := by
    rw [sl2_inv_entry_one_one]; change canonicalGeodesicLift ∞ (c₂ : OnePoint ℂ) hc 0 0 = 1
    rw [canonicalGeodesicLift_infty_coe]; simp
  have hden : g⁻¹ 1 0 * c₂ + g⁻¹ 1 1 ≠ 0 := by rw [hg_inv_10, hg_inv_11]; simp
  have hs₁ : (g⁻¹ • (⟨∞, scale₁, pos₁⟩ : Horosphere)).scale = scale₁ := by
    rw [smul_scale_infty_of_eq_zero rfl hg_inv_10, hg_inv_00]; simp
  have hs₂ : (g⁻¹ • (⟨(c₂ : OnePoint ℂ), scale₂, pos₂⟩ : Horosphere)).scale = scale₂ := by
    rw [smul_scale_coe_of_ne_zero rfl hden, hg_inv_10, hg_inv_11]; simp
  rw [signedDist_def]; dsimp only; rw [show canonicalGeodesicLift ∞ (↑c₂) hc = g from rfl, hs₁, hs₂]

/-- Closed-form signed distance when `H₁` is centered at `c₁ : ℂ` and `H₂` at `∞`. -/
theorem signedDist_coe_infty {H₁ H₂ : Horosphere} {c₁ : ℂ} (h₁ : H₁.center = (c₁ : OnePoint ℂ))
    (h₂ : H₂.center = ∞) (hc : H₁.center ≠ H₂.center) :
    signedDist H₁ H₂ hc = Real.log (H₂.scale / H₁.scale) := by
  cases H₁ with | mk center₁ scale₁ pos₁ =>
  cases H₂ with | mk center₂ scale₂ pos₂ =>
  dsimp at h₁ h₂; subst h₁ h₂
  let g := canonicalGeodesicLift (c₁ : OnePoint ℂ) ∞ hc
  have hg_inv_10 : g⁻¹ 1 0 = -1 := by
    rw [sl2_inv_entry_one_zero]; change -(canonicalGeodesicLift (c₁ : OnePoint ℂ) ∞ hc 1 0) = -1
    rw [canonicalGeodesicLift_coe_infty]; simp
  have hg_inv_11 : g⁻¹ 1 1 = c₁ := by
    rw [sl2_inv_entry_one_one]; change canonicalGeodesicLift (c₁ : OnePoint ℂ) ∞ hc 0 0 = c₁
    rw [canonicalGeodesicLift_coe_infty]; simp
  have hden : g⁻¹ 1 0 * c₁ + g⁻¹ 1 1 = 0 := by rw [hg_inv_10, hg_inv_11]; ring
  have hg_inv_10_ne : g⁻¹ 1 0 ≠ 0 := by rw [hg_inv_10]; norm_num
  have hs₁ : (g⁻¹ • (⟨(c₁ : OnePoint ℂ), scale₁, pos₁⟩ : Horosphere)).scale = scale₁⁻¹ := by
    rw [smul_scale_coe_of_eq_zero rfl hden, hg_inv_10]; simp
  have hs₂ : (g⁻¹ • (⟨∞, scale₂, pos₂⟩ : Horosphere)).scale = scale₂⁻¹ := by
    rw [smul_scale_infty_of_ne_zero rfl hg_inv_10_ne, hg_inv_10]; simp
  rw [signedDist_def]; dsimp only
  rw [show canonicalGeodesicLift (↑c₁) ∞ hc = g from rfl, hs₁, hs₂, inv_div_inv]

/-- Closed-form signed distance when `H₁` and `H₂` have distinct finite centers `c₁, c₂ : ℂ`. -/
theorem signedDist_coe_coe {H₁ H₂ : Horosphere} {c₁ c₂ : ℂ}
    (h₁ : H₁.center = (c₁ : OnePoint ℂ)) (h₂ : H₂.center = (c₂ : OnePoint ℂ))
    (hc : H₁.center ≠ H₂.center) :
    signedDist H₁ H₂ hc = Real.log (‖c₁ - c₂‖ ^ 2 / (H₁.scale * H₂.scale)) := by
  cases H₁ with | mk center₁ scale₁ pos₁ =>
  cases H₂ with | mk center₂ scale₂ pos₂ =>
  dsimp at h₁ h₂; subst h₁ h₂
  have hne : c₁ - c₂ ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ hc (congrArg ((↑) : ℂ → OnePoint ℂ) heq))
  let g := canonicalGeodesicLift (c₁ : OnePoint ℂ) (c₂ : OnePoint ℂ) hc
  have hg_inv_10 : g⁻¹ 1 0 = -(1 / (c₁ - c₂)) := by
    rw [sl2_inv_entry_one_zero]
    change -(canonicalGeodesicLift (c₁ : OnePoint ℂ) (c₂ : OnePoint ℂ) hc 1 0) = _
    rw [canonicalGeodesicLift_coe_coe]; simp
  have hg_inv_11 : g⁻¹ 1 1 = c₁ / (c₁ - c₂) := by
    rw [sl2_inv_entry_one_one]
    change canonicalGeodesicLift (c₁ : OnePoint ℂ) (c₂ : OnePoint ℂ) hc 0 0 = _
    rw [canonicalGeodesicLift_coe_coe]; simp
  have hden₁ : g⁻¹ 1 0 * c₁ + g⁻¹ 1 1 = 0 := by
    rw [hg_inv_10, hg_inv_11]; field_simp [hne]; ring
  have hden₂ : g⁻¹ 1 0 * c₂ + g⁻¹ 1 1 = 1 := by
    rw [hg_inv_10, hg_inv_11]; field_simp [hne]; ring
  have hden₂_ne : g⁻¹ 1 0 * c₂ + g⁻¹ 1 1 ≠ 0 := by rw [hden₂]; exact one_ne_zero
  have hs₁ : (g⁻¹ • (⟨(c₁ : OnePoint ℂ), scale₁, pos₁⟩ : Horosphere)).scale =
      ‖c₁ - c₂‖ ^ 2 / scale₁ := by
    rw [smul_scale_coe_of_eq_zero rfl hden₁, hg_inv_10]
    simp [norm_neg, one_div]; ring
  have hs₂ : (g⁻¹ • (⟨(c₂ : OnePoint ℂ), scale₂, pos₂⟩ : Horosphere)).scale = scale₂ := by
    rw [smul_scale_coe_of_ne_zero rfl hden₂_ne, hden₂]; simp
  rw [signedDist_def]; dsimp only
  rw [show canonicalGeodesicLift (↑c₁) (↑c₂) hc = g from rfl, hs₁, hs₂, div_div]

private lemma exp_half_log {x : ℝ} (hx : 0 < x) : Real.exp (Real.log x / 2) = Real.sqrt x := by
  rw [← sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _), ← Real.exp_nat_mul, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, Real.exp_log hx, Real.sq_sqrt hx.le]

/-- Exponential half-distance formula when `H₁` is centered at `∞` and `H₂` at `c₂ : ℂ`. -/
theorem exp_half_signedDist_infty_coe {H₁ H₂ : Horosphere} (h₁ : H₁.center = ∞)
    {c₂ : ℂ} (h₂ : H₂.center = (c₂ : OnePoint ℂ)) (hc : H₁.center ≠ H₂.center) :
    Real.exp (signedDist H₁ H₂ hc / 2) = Real.sqrt (H₁.scale / H₂.scale) := by
  rw [signedDist_infty_coe h₁ h₂ hc, exp_half_log (div_pos H₁.scale_pos H₂.scale_pos)]

/-- Exponential half-distance formula when `H₁` is centered at `c₁ : ℂ` and `H₂` at `∞`. -/
theorem exp_half_signedDist_coe_infty {H₁ H₂ : Horosphere} {c₁ : ℂ}
    (h₁ : H₁.center = (c₁ : OnePoint ℂ)) (h₂ : H₂.center = ∞) (hc : H₁.center ≠ H₂.center) :
    Real.exp (signedDist H₁ H₂ hc / 2) = Real.sqrt (H₂.scale / H₁.scale) := by
  rw [signedDist_coe_infty h₁ h₂ hc, exp_half_log (div_pos H₂.scale_pos H₁.scale_pos)]

/-- Exponential half-distance formula when `H₁` and `H₂` have distinct finite centers. -/
theorem exp_half_signedDist_coe_coe {H₁ H₂ : Horosphere} {c₁ c₂ : ℂ}
    (h₁ : H₁.center = (c₁ : OnePoint ℂ)) (h₂ : H₂.center = (c₂ : OnePoint ℂ))
    (hc : H₁.center ≠ H₂.center) :
    Real.exp (signedDist H₁ H₂ hc / 2) = ‖c₁ - c₂‖ / Real.sqrt (H₁.scale * H₂.scale) := by
  have hne : c₁ - c₂ ≠ 0 := fun h ↦ hc (by rw [h₁, h₂, sub_eq_zero.mp h])
  have hpos : 0 < ‖c₁ - c₂‖ ^ 2 / (H₁.scale * H₂.scale) :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (mul_pos H₁.scale_pos H₂.scale_pos)
  rw [signedDist_coe_coe h₁ h₂ hc, exp_half_log hpos,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Symmetry of the signed distance between horospheres. -/
theorem signedDist_symm (H₁ H₂ : Horosphere) (hc : H₁.center ≠ H₂.center) :
    signedDist H₁ H₂ hc = signedDist H₂ H₁ hc.symm := by
  rcases H₁ with ⟨c₁, s₁, hs₁⟩
  rcases H₂ with ⟨c₂, s₂, hs₂⟩
  induction c₁ using OnePoint.rec with
  | infty =>
    induction c₂ using OnePoint.rec with
    | infty => exact False.elim (hc rfl)
    | coe c₂ => rw [signedDist_infty_coe rfl rfl hc, signedDist_coe_infty rfl rfl hc.symm]
  | coe c₁ =>
    induction c₂ using OnePoint.rec with
    | infty => rw [signedDist_coe_infty rfl rfl hc, signedDist_infty_coe rfl rfl hc.symm]
    | coe c₂ =>
      rw [signedDist_coe_coe rfl rfl hc, signedDist_coe_coe rfl rfl hc.symm, norm_sub_rev,
        mul_comm s₁ s₂]

/-- `SL(2, ℂ)`-invariance of the signed distance between horospheres. -/
theorem signedDist_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H₁ H₂ : Horosphere)
    (hc : H₁.center ≠ H₂.center) :
    signedDist (g • H₁) (g • H₂) (fun h ↦ hc (moebiusBoundary_injective g (by simpa using h))) =
      signedDist H₁ H₂ hc := by
  have hc' : (g • H₁).center ≠ (g • H₂).center :=
    fun h ↦ hc (moebiusBoundary_injective g (by simpa using h))
  let g₁ := canonicalGeodesicLift H₁.center H₂.center hc
  let g₂ := canonicalGeodesicLift (g • H₁).center (g • H₂).center hc'
  have hinf : moebiusBoundary (g * g₁) ∞ = (g • H₁).center := by
    rw [moebiusBoundary_mul, moebiusBoundary_canonicalGeodesicLift_infty, smul_center]
  have hzero : moebiusBoundary (g * g₁) ((0 : ℂ) : OnePoint ℂ) = (g • H₂).center := by
    rw [moebiusBoundary_mul, moebiusBoundary_canonicalGeodesicLift_zero, smul_center]
  obtain ⟨u, hu⟩ := exists_diagSL2_of_moebiusBoundary_eq hc' hinf hzero
  have hconj : g₂⁻¹ * g = diagSL2 u * g₁⁻¹ := by
    calc g₂⁻¹ * g = g₂⁻¹ * (g * g₁) * g₁⁻¹ := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      _ = g₂⁻¹ * (g₂ * diagSL2 u) * g₁⁻¹ := by rw [← hu]
      _ = diagSL2 u * g₁⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have h1_eq : g₂⁻¹ • (g • H₁) = diagSL2 u • (g₁⁻¹ • H₁) := by rw [← mul_smul, hconj, mul_smul]
  have h2_eq : g₂⁻¹ • (g • H₂) = diagSL2 u • (g₁⁻¹ • H₂) := by rw [← mul_smul, hconj, mul_smul]
  have hc1 := canonicalGeodesicLift_inv_smul_center_left H₁ H₂ hc
  have hc2 := canonicalGeodesicLift_inv_smul_center_right H₁ H₂ hc
  have hs1 : (diagSL2 u • (g₁⁻¹ • H₁)).scale = (g₁⁻¹ • H₁).scale * ‖(u : ℂ)‖ ^ 2 := by
    rw [smul_scale_infty_of_eq_zero hc1 (diagSL2_apply_one_zero u), diagSL2_apply_zero_zero]
  have hs2 : (diagSL2 u • (g₁⁻¹ • H₂)).scale = (g₁⁻¹ • H₂).scale * ‖(u : ℂ)‖ ^ 2 := by
    have hden : diagSL2 u 1 0 * (0 : ℂ) + diagSL2 u 1 1 ≠ 0 := by simp [Units.ne_zero u]
    rw [smul_scale_coe_of_ne_zero hc2 hden, diagSL2_apply_one_zero, diagSL2_apply_one_one,
      mul_zero, zero_add, Units.val_inv_eq_inv_val, norm_inv, inv_pow, div_inv_eq_mul]
  have hu_ne : ‖(u : ℂ)‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr u.ne_zero)).ne'
  rw [signedDist_def, signedDist_def]
  change Real.log ((g₂⁻¹ • (g • H₁)).scale / (g₂⁻¹ • (g • H₂)).scale) =
    Real.log ((g₁⁻¹ • H₁).scale / (g₁⁻¹ • H₂).scale)
  rw [h1_eq, h2_eq, hs1, hs2, mul_div_mul_right _ _ hu_ne]

/-- Whenever `0 ≤ signedDist H₁ H₂ hc`, the hyperbolic distance between any points in their
closed horoballs is bounded below by `signedDist H₁ H₂ hc`. -/
theorem signedDist_le_dist_of_mem_horoball {H₁ H₂ : Horosphere} (hc : H₁.center ≠ H₂.center)
    (hnonneg : 0 ≤ signedDist H₁ H₂ hc) {p q : PoincareHalfSpace ℂ}
    (hp : p ∈ H₁.horoball) (hq : q ∈ H₂.horoball) : signedDist H₁ H₂ hc ≤ dist p q := by
  let g := canonicalGeodesicLift H₁.center H₂.center hc
  let p' := g⁻¹ • p
  let q' := g⁻¹ • q
  have hp' : p' ∈ (g⁻¹ • H₁).horoball := by simpa [p', mem_smul_horoball_iff] using hp
  have hq' : q' ∈ (g⁻¹ • H₂).horoball := by simpa [q', mem_smul_horoball_iff] using hq
  have hc1 := canonicalGeodesicLift_inv_smul_center_left H₁ H₂ hc
  have hc2 := canonicalGeodesicLift_inv_smul_center_right H₁ H₂ hc
  have hp_le : (g⁻¹ • H₁).scale ≤ p'.height := (mem_horoball_of_center_eq_infty hc1 p').mp hp'
  have hq_le : q'.height ≤ (g⁻¹ • H₂).scale := by
    have hq_mem := (mem_horoball_of_center_eq_coe hc2 q').mp hq'
    have hsq : q'.height * q'.height ≤ (g⁻¹ • H₂).scale * q'.height := by
      nlinarith [sq_nonneg ‖q'.1.fst - 0‖]
    exact le_of_mul_le_mul_right hsq q'.height_pos
  have hratio_ge : (g⁻¹ • H₁).scale / (g⁻¹ • H₂).scale ≤ p'.height / q'.height :=
    calc (g⁻¹ • H₁).scale / (g⁻¹ • H₂).scale ≤ p'.height / (g⁻¹ • H₂).scale :=
          div_le_div_of_nonneg_right hp_le (g⁻¹ • H₂).scale_pos.le
      _ ≤ p'.height / q'.height := div_le_div_of_nonneg_left p'.height_pos.le q'.height_pos hq_le
  have hlog_le : signedDist H₁ H₂ hc ≤ Real.log (p'.height / q'.height) := by
    rw [signedDist_def]
    exact Real.log_le_log (div_pos (g⁻¹ • H₁).scale_pos (g⁻¹ • H₂).scale_pos) hratio_ge
  have hlog_nonneg : 0 ≤ Real.log (p'.height / q'.height) := hnonneg.trans hlog_le
  have hcosh_le : Real.cosh (Real.log (p'.height / q'.height)) ≤ Real.cosh (dist p' q') := by
    have hp_pos := p'.height_pos
    have hq_pos := q'.height_pos
    have hden_pos : 0 < 2 * p'.height * q'.height := by positivity
    rw [Real.cosh_eq, Real.exp_log (div_pos hp_pos hq_pos), Real.exp_neg,
      Real.exp_log (div_pos hp_pos hq_pos), inv_div, cosh_dist, WithLp.prod_dist_eq_of_L2,
      Real.sq_sqrt (by positivity), Real.dist_eq, sq_abs]
    have h1 : (p'.height / q'.height + q'.height / p'.height) / 2 =
        1 + (p'.height - q'.height) ^ 2 / (2 * p'.height * q'.height) := by
      field_simp [hp_pos.ne', hq_pos.ne']; ring
    rw [h1]
    gcongr
    change (p'.1.snd - q'.1.snd) ^ 2 ≤ dist p'.1.fst q'.1.fst ^ 2 + (p'.1.snd - q'.1.snd) ^ 2
    linarith [sq_nonneg (dist p'.1.fst q'.1.fst)]
  have hdist_le : Real.log (p'.height / q'.height) ≤ dist p' q' :=
    (Real.cosh_strictMonoOn.le_iff_le (Set.mem_Ici.mpr hlog_nonneg)
      (Set.mem_Ici.mpr dist_nonneg)).mp hcosh_le
  rw [PoincareHalfSpace.dist_smul] at hdist_le
  linarith

/-- Two horospheres are tangent if they have distinct conformal centers and zero signed
hyperbolic distance. -/
def IsTangent (H₁ H₂ : Horosphere) : Prop :=
  ∃ hc : H₁.center ≠ H₂.center, signedDist H₁ H₂ hc = 0

/-- Definitional characterization of `Horosphere.IsTangent`. -/
theorem isTangent_def (H₁ H₂ : Horosphere) :
    H₁.IsTangent H₂ ↔ ∃ hc : H₁.center ≠ H₂.center, signedDist H₁ H₂ hc = 0 := Iff.rfl

/-- Tangent horospheres have distinct conformal boundary centers. -/
theorem IsTangent.center_ne {H₁ H₂ : Horosphere} (h : H₁.IsTangent H₂) :
    H₁.center ≠ H₂.center := h.1

/-- Tangent horospheres have signed distance `0`. -/
theorem IsTangent.signedDist_eq_zero {H₁ H₂ : Horosphere} (h : H₁.IsTangent H₂)
    (hc : H₁.center ≠ H₂.center := h.center_ne) : signedDist H₁ H₂ hc = 0 := by
  obtain ⟨_, h0⟩ := (isTangent_def H₁ H₂).mp h
  exact h0

/-- Tangency of horospheres is symmetric. -/
theorem isTangent_symm (H₁ H₂ : Horosphere) : H₁.IsTangent H₂ ↔ H₂.IsTangent H₁ :=
  ⟨fun ⟨hc, h0⟩ ↦ ⟨hc.symm, by rw [← signedDist_symm]; exact h0⟩,
   fun ⟨hc, h0⟩ ↦ ⟨hc.symm, by rw [← signedDist_symm]; exact h0⟩⟩

/-- Tangency of horospheres is preserved by `SL(2, ℂ)`. -/
theorem isTangent_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H₁ H₂ : Horosphere) :
    (g • H₁).IsTangent (g • H₂) ↔ H₁.IsTangent H₂ := by
  constructor
  · rintro ⟨hc', h0⟩
    have hc : H₁.center ≠ H₂.center := fun h ↦ hc' (by simp [h])
    refine ⟨hc, ?_⟩
    rw [← signedDist_smul g H₁ H₂ hc]; exact h0
  · rintro ⟨hc, h0⟩
    have hc' : (g • H₁).center ≠ (g • H₂).center :=
      fun h ↦ hc (moebiusBoundary_injective g (by simpa using h))
    refine ⟨hc', ?_⟩
    rw [signedDist_smul g H₁ H₂ hc]; exact h0

/-- Two horospheres are tangent if and only if their point sets intersect in a unique point of
`Metric.PoincareHalfSpace ℂ`. -/
theorem isTangent_iff_unique_inter (H₁ H₂ : Horosphere) :
    H₁.IsTangent H₂ ↔ ∃! p : PoincareHalfSpace ℂ, p ∈ H₁.points ∧ p ∈ H₂.points := by
  by_cases hc : H₁.center = H₂.center
  · constructor
    · rintro ⟨hne, -⟩; exact False.elim (hne hc)
    · rintro ⟨p, ⟨hp₁, hp₂⟩, huniq⟩
      by_cases heq : H₁ = H₂
      · subst heq
        obtain ⟨a, b, ha, hb, hab⟩ := points_nontrivial H₁
        exact False.elim (hab ((huniq a ⟨ha, ha⟩).trans (huniq b ⟨hb, hb⟩).symm))
      · exact (Set.disjoint_left.mp (disjoint_points_of_center_eq hc heq) hp₁ hp₂).elim
  · let g := canonicalGeodesicLift H₁.center H₂.center hc
    let H₁' := g⁻¹ • H₁
    let H₂' := g⁻¹ • H₂
    have hc1 : H₁'.center = ∞ := canonicalGeodesicLift_inv_smul_center_left H₁ H₂ hc
    have hc2 : H₂'.center = ((0 : ℂ) : OnePoint ℂ) :=
      canonicalGeodesicLift_inv_smul_center_right H₁ H₂ hc
    have huniq_eq : (∃! p : PoincareHalfSpace ℂ, p ∈ H₁.points ∧ p ∈ H₂.points) ↔
        (∃! q : PoincareHalfSpace ℂ, q ∈ H₁'.points ∧ q ∈ H₂'.points) := by
      constructor
      · rintro ⟨p, ⟨hp₁, hp₂⟩, huniq⟩
        refine ⟨g⁻¹ • p, ⟨by simpa [H₁', mem_smul_points_iff] using hp₁,
          by simpa [H₂', mem_smul_points_iff] using hp₂⟩, fun q ⟨hq₁, hq₂⟩ ↦ ?_⟩
        have hgp := huniq (g • q) ⟨by simpa [H₁', mem_smul_points_iff] using hq₁,
          by simpa [H₂', mem_smul_points_iff] using hq₂⟩
        rw [← hgp, inv_smul_smul]
      · rintro ⟨q, ⟨hq₁, hq₂⟩, huniq⟩
        refine ⟨g • q, ⟨by simpa [H₁', mem_smul_points_iff] using hq₁,
          by simpa [H₂', mem_smul_points_iff] using hq₂⟩, fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
        have hgp := huniq (g⁻¹ • p) ⟨by simpa [H₁', mem_smul_points_iff] using hp₁,
          by simpa [H₂', mem_smul_points_iff] using hp₂⟩
        rw [← hgp, smul_inv_smul]
    rw [huniq_eq]
    have hs1_pos : 0 < H₁'.scale := H₁'.scale_pos
    have hs2_pos : 0 < H₂'.scale := H₂'.scale_pos
    have hlog_eq : signedDist H₁ H₂ hc = 0 ↔ H₁'.scale = H₂'.scale := by
      rw [signedDist_def]
      change Real.log (H₁'.scale / H₂'.scale) = 0 ↔ H₁'.scale = H₂'.scale
      rw [log_eq_zero_iff_of_pos (div_pos hs1_pos hs2_pos), div_eq_one_iff_eq hs2_pos.ne']
    rw [isTangent_def]
    constructor
    · rintro ⟨_, h0⟩
      have hscale : H₁'.scale = H₂'.scale := hlog_eq.mp h0
      let q₀ : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((0 : ℂ), H₁'.scale), hs1_pos⟩
      refine ⟨q₀, ⟨(mem_points_of_center_eq_infty hc1 q₀).mpr rfl, ?_⟩, fun q ⟨hq₁, hq₂⟩ ↦ ?_⟩
      · rw [mem_points_of_center_eq_coe hc2]; simp [q₀, hscale, sq]
      · have hht : q.height = H₁'.scale := (mem_points_of_center_eq_infty hc1 q).mp hq₁
        have hsphere := (mem_points_of_center_eq_coe hc2 q).mp hq₂
        have hnorm : ‖q.1.fst‖ = 0 := sq_eq_zero_iff.mp <| by
          rw [sub_zero] at hsphere; nlinarith [hht, hscale]
        exact ext_iff.mpr ⟨norm_eq_zero.mp hnorm, hht⟩
    · rintro ⟨q, ⟨hq₁, hq₂⟩, huniq⟩
      have hht : q.height = H₁'.scale := (mem_points_of_center_eq_infty hc1 q).mp hq₁
      have hsphere : ‖q.1.fst‖ ^ 2 + H₁'.scale ^ 2 = H₂'.scale * H₁'.scale := by
        simpa [hht, sub_zero] using (mem_points_of_center_eq_coe hc2 q).mp hq₂
      have hle : H₁'.scale ≤ H₂'.scale :=
        le_of_mul_le_mul_right (by nlinarith [sq_nonneg ‖q.1.fst‖]) hs1_pos
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        let r : ℝ := Real.sqrt ((H₂'.scale - H₁'.scale) * H₁'.scale)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hlt) hs1_pos)
        let q₁ : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((r : ℂ), H₁'.scale), hs1_pos⟩
        let q₂ : PoincareHalfSpace ℂ :=
          ofSubtype ⟨WithLp.toLp 2 (((-r : ℝ) : ℂ), H₁'.scale), hs1_pos⟩
        have hr_sq : r ^ 2 = (H₂'.scale - H₁'.scale) * H₁'.scale :=
          Real.sq_sqrt (mul_pos (sub_pos.mpr hlt) hs1_pos).le
        have hq₁_mem₁ : q₁ ∈ H₁'.points := (mem_points_of_center_eq_infty hc1 q₁).mpr rfl
        have hq₂_mem₁ : q₂ ∈ H₁'.points := (mem_points_of_center_eq_infty hc1 q₂).mpr rfl
        have hq₁_mem₂ : q₁ ∈ H₂'.points := by
          rw [mem_points_of_center_eq_coe hc2]
          change ‖((r : ℂ) - 0)‖ ^ 2 + H₁'.scale ^ 2 = H₂'.scale * H₁'.scale
          rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, hr_sq]
          ring
        have hq₂_mem₂ : q₂ ∈ H₂'.points := by
          rw [mem_points_of_center_eq_coe hc2]
          change ‖(((-r : ℝ) : ℂ) - 0)‖ ^ 2 + H₁'.scale ^ 2 = H₂'.scale * H₁'.scale
          rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq, hr_sq]
          ring
        have hq12 : q₁ = q₂ :=
          (huniq q₁ ⟨hq₁_mem₁, hq₁_mem₂⟩).trans (huniq q₂ ⟨hq₂_mem₁, hq₂_mem₂⟩).symm
        have hfst : (r : ℂ) = ((-r : ℝ) : ℂ) :=
          congrArg (fun p : PoincareHalfSpace ℂ ↦ p.1.fst) hq12
        have hrr : r = -r := Complex.ofReal_injective hfst
        linarith
      · exact ⟨hc, hlog_eq.mpr heq⟩

/-- Variant of `isTangent_iff_unique_inter` including `H₁ ≠ H₂` explicitly. -/
theorem isTangent_iff_ne_and_unique_inter (H₁ H₂ : Horosphere) :
    H₁.IsTangent H₂ ↔ H₁ ≠ H₂ ∧ ∃! p : PoincareHalfSpace ℂ, p ∈ H₁.points ∧ p ∈ H₂.points := by
  rw [isTangent_iff_unique_inter]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  intro heq; subst heq
  obtain ⟨p, -, huniq⟩ := h
  obtain ⟨a, b, ha, hb, hab⟩ := points_nontrivial H₁
  exact hab ((huniq a ⟨ha, ha⟩).trans (huniq b ⟨hb, hb⟩).symm)

/-- No two horospheres centered at `∞` are tangent. -/
theorem not_isTangent_infty_infty {H₁ H₂ : Horosphere} (h₁ : H₁.center = ∞)
    (h₂ : H₂.center = ∞) : ¬ H₁.IsTangent H₂ :=
  fun h ↦ h.center_ne (h₁.trans h₂.symm)

/-- Coordinate tangency criterion for `(∞, h₁)` and `(c₂, d₂)`. -/
theorem isTangent_infty_coe_iff {H₁ H₂ : Horosphere} (h₁ : H₁.center = ∞)
    {c₂ : ℂ} (h₂ : H₂.center = (c₂ : OnePoint ℂ)) : H₁.IsTangent H₂ ↔ H₁.scale = H₂.scale := by
  have hc : H₁.center ≠ H₂.center := by rw [h₁, h₂]; exact OnePoint.infty_ne_coe c₂
  rw [isTangent_def]
  constructor
  · rintro ⟨_, h0⟩
    rwa [signedDist_infty_coe h₁ h₂ hc,
      log_eq_zero_iff_of_pos (div_pos H₁.scale_pos H₂.scale_pos),
      div_eq_one_iff_eq H₂.scale_pos.ne'] at h0
  · intro heq
    refine ⟨hc, ?_⟩
    rw [signedDist_infty_coe h₁ h₂ hc, heq, div_self H₂.scale_pos.ne', Real.log_one]

/-- Coordinate tangency criterion for `(c₁, d₁)` and `(∞, h₂)`. -/
theorem isTangent_coe_infty_iff {H₁ H₂ : Horosphere} {c₁ : ℂ}
    (h₁ : H₁.center = (c₁ : OnePoint ℂ)) (h₂ : H₂.center = ∞) :
    H₁.IsTangent H₂ ↔ H₁.scale = H₂.scale := by
  rw [isTangent_symm, isTangent_infty_coe_iff h₂ h₁, eq_comm]

/-- Coordinate tangency criterion for `(c₁, d₁)` and `(c₂, d₂)`:
tangent if and only if `c₁ ≠ c₂ ∧ ‖c₁ - c₂‖ ^ 2 = d₁ * d₂`. -/
theorem isTangent_coe_coe_iff {H₁ H₂ : Horosphere} {c₁ c₂ : ℂ}
    (h₁ : H₁.center = (c₁ : OnePoint ℂ)) (h₂ : H₂.center = (c₂ : OnePoint ℂ)) :
    H₁.IsTangent H₂ ↔ c₁ ≠ c₂ ∧ ‖c₁ - c₂‖ ^ 2 = H₁.scale * H₂.scale := by
  rw [isTangent_def]
  constructor
  · rintro ⟨hc, h0⟩
    have hc_ne : c₁ ≠ c₂ := fun heq ↦ hc (by rw [h₁, h₂, heq])
    rw [signedDist_coe_coe h₁ h₂ hc,
      log_eq_zero_iff_of_pos (div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne)))
        (mul_pos H₁.scale_pos H₂.scale_pos)),
      div_eq_one_iff_eq (mul_pos H₁.scale_pos H₂.scale_pos).ne'] at h0
    exact ⟨hc_ne, h0⟩
  · rintro ⟨hc_ne, heq⟩
    have hc : H₁.center ≠ H₂.center := by
      rw [h₁, h₂]; exact fun h ↦ hc_ne (OnePoint.coe_eq_coe.mp h)
    refine ⟨hc, ?_⟩
    rw [signedDist_coe_coe h₁ h₂ hc, heq,
      div_self (mul_pos H₁.scale_pos H₂.scale_pos).ne', Real.log_one]

/-- Unified coordinate criterion for tangency of two horospheres. -/
theorem isTangent_iff_coord (H₁ H₂ : Horosphere) :
    H₁.IsTangent H₂ ↔
      (H₁.center = ∞ ∧ (∃ c₂ : ℂ, H₂.center = (c₂ : OnePoint ℂ)) ∧ H₁.scale = H₂.scale) ∨
      ((∃ c₁ : ℂ, H₁.center = (c₁ : OnePoint ℂ)) ∧ H₂.center = ∞ ∧ H₁.scale = H₂.scale) ∨
      (∃ c₁ c₂ : ℂ, H₁.center = (c₁ : OnePoint ℂ) ∧ H₂.center = (c₂ : OnePoint ℂ) ∧
        c₁ ≠ c₂ ∧ ‖c₁ - c₂‖ ^ 2 = H₁.scale * H₂.scale) := by
  cases h₁ : H₁.center using OnePoint.rec with
  | infty =>
    cases h₂ : H₂.center using OnePoint.rec with
    | infty => simp only [not_isTangent_infty_infty h₁ h₂]; simp
    | coe c₂ => simp only [isTangent_infty_coe_iff h₁ h₂]; simp
  | coe c₁ =>
    cases h₂ : H₂.center using OnePoint.rec with
    | infty => simp only [isTangent_coe_infty_iff h₁ h₂]; simp
    | coe c₂ => simp only [isTangent_coe_coe_iff h₁ h₂]; simp

end Horosphere

end HyperbolicGeometry.UpperHalfSpace

end
