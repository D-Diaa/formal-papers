module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Gnomonic Descent and Minimum Attainment for Real Frame Functions on `S²`

This module defines nonnegative real frame functions on the Euclidean unit sphere `S² ⊆ ℝ³`,
introduces the azimuthal gnomonic descent function `PaperLib.VonNeumannAlgebra.frameDescent`,
develops the Pythagorean spiral descent estimates of Gleason (1957) and Cooke--Keane--Moran
(1985), and proves unconditionally under standard Lean axioms that every nonnegative real frame
function on `S²` attains its global minimum.

## Main definitions

* `PaperLib.VonNeumannAlgebra.IsRealFrameFunction`: nonnegative even functions on `S²` whose sum
  over every orthonormal triple equals a constant weight `W`.
* `PaperLib.VonNeumannAlgebra.frameDescent`: the gnomonic descent function
  `u ↦ W + f e₂ - f u - f (rot90 u)` around the north pole `e₂ = (0, 0, 1)`.

## Main results

* `PaperLib.VonNeumannAlgebra.IsRealFrameFunction.{nonneg, neg, sum_eq, le_weight, weight_nonneg,
  comp_linearIsometryEquiv, sub_const, weight_sub, add_one_sub_inner_sq}`: basic algebraic and
  orthogonal-invariance API.
* `PaperLib.VonNeumannAlgebra.frameDescent_isRealFrameFunction`,
  `PaperLib.VonNeumannAlgebra.frameDescent_le`,
  `PaperLib.VonNeumannAlgebra.frameDescent_of_z_eq_one`,
  `PaperLib.VonNeumannAlgebra.frameDescent_eq_of_z_zero`,
  `PaperLib.VonNeumannAlgebra.exists_frameDescent_add_eq`,
  `PaperLib.VonNeumannAlgebra.add_frameDescent_le`,
  `PaperLib.VonNeumannAlgebra.frameDescent_mono_of_eq_zero`: frame-function properties and
  monotonicity under vanishing at the north pole.
* `PaperLib.VonNeumannAlgebra.IsRealFrameFunction.exists_isMinOn`: every nonnegative real frame
  function on `S²` attains its global minimum.

## References

* A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. **6**
  (1957), 885–893.
* R. Cooke, M. Keane, and W. Moran, *An elementary proof of Gleason's theorem*, Math. Proc.
  Cambridge Philos. Soc. **98** (1985), 117–128.
-/

public section

noncomputable section

namespace PaperLib.VonNeumannAlgebra

open scoped InnerProductSpace Matrix Topology
open Metric Filter

/-- A nonnegative real frame function of weight `W` on the Euclidean unit sphere
`S² ⊆ ℝ³` is a nonnegative antipodally invariant function whose sum over every
orthonormal triple equals `W`. -/
@[expose] def IsRealFrameFunction
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (W : ℝ) : Prop :=
  (∀ u, 0 ≤ f u) ∧
  (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    f ⟨-u.1, mem_sphere_zero_iff_norm.mpr
      (by rw [norm_neg, mem_sphere_zero_iff_norm.mp u.2])⟩ = f u) ∧
  ∀ u₁ u₂ u₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
    ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
    ⟪(u₂ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
    f u₁ + f u₂ + f u₃ = W

/-- Definitional unfolding of `IsRealFrameFunction`. -/
theorem isRealFrameFunction_def
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (W : ℝ) :
    IsRealFrameFunction f W =
      ((∀ u, 0 ≤ f u) ∧
      (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f ⟨-u.1, mem_sphere_zero_iff_norm.mpr
          (by rw [norm_neg, mem_sphere_zero_iff_norm.mp u.2])⟩ = f u) ∧
      ∀ u₁ u₂ u₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
        ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
        ⟪(u₂ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
        f u₁ + f u₂ + f u₃ = W) :=
  rfl

/-- Characterization of `IsRealFrameFunction` as a conjunction of nonnegativity, evenness,
and constancy of sums over orthonormal triples. -/
theorem isRealFrameFunction_iff
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ} :
    IsRealFrameFunction f W ↔
      (∀ u, 0 ≤ f u) ∧
      (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f ⟨-u.1, mem_sphere_zero_iff_norm.mpr
          (by rw [norm_neg, mem_sphere_zero_iff_norm.mp u.2])⟩ = f u) ∧
      ∀ u₁ u₂ u₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
        ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
        ⟪(u₂ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
        f u₁ + f u₂ + f u₃ = W :=
  Iff.rfl

/-! ### Private Euclidean `ℝ³` and `S²` Geometry Helpers -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def mkVec (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

private lemma mkVec_zero (x y z : ℝ) : mkVec x y z 0 = x := rfl

private lemma mkVec_one (x y z : ℝ) : mkVec x y z 1 = y := rfl

private lemma mkVec_two (x y z : ℝ) : mkVec x y z 2 = z := rfl

private lemma norm_sq_eq_coords (u : E3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_coords (u v : E3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma mem_sphere_iff_coords (u : E3) :
    u ∈ S2 ↔ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    have h2 : ‖u‖ ^ 2 = 1 := by rw [h]; ring
    linarith [norm_sq_eq_coords u]
  · intro h
    have h2 : ‖u‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq_coords]; linarith
    exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp h2

private lemma coords_sq_sum (u : S2) :
    u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 :=
  (mem_sphere_iff_coords u.1).mp u.2

private lemma inner_sq_le_one (u v : S2) : ⟪u.1, v.1⟫_ℝ ^ 2 ≤ 1 := by
  have hcs : |⟪u.1, v.1⟫_ℝ| ≤ ‖u.1‖ * ‖v.1‖ := abs_real_inner_le_norm u.1 v.1
  rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp v.2, mul_one] at hcs
  have hsq : |⟪u.1, v.1⟫_ℝ| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg ⟪u.1, v.1⟫_ℝ]
  simpa [sq_abs] using hsq

private lemma one_sub_inner_sq_nonneg (u v : S2) : 0 ≤ 1 - ⟪u.1, v.1⟫_ℝ ^ 2 := by
  linarith [inner_sq_le_one u v]

private def mkS2 (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : S2 :=
  ⟨mkVec x y z, (mem_sphere_iff_coords (mkVec x y z)).mpr h⟩

private lemma mkS2_zero (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkS2 x y z h).1 0 = x := rfl

private lemma mkS2_one (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkS2 x y z h).1 1 = y := rfl

private lemma mkS2_two (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkS2 x y z h).1 2 = z := rfl

private lemma S2_ext {u v : S2}
    (h0 : u.1 0 = v.1 0) (h1 : u.1 1 = v.1 1) (h2 : u.1 2 = v.1 2) : u = v := by
  apply Subtype.ext
  ext i
  fin_cases i <;> assumption

private def negS2 (u : S2) : S2 :=
  ⟨-u.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp u.2])⟩

private lemma negS2_apply (u : S2) (i : Fin 3) : (negS2 u).1 i = -u.1 i := rfl

private def e0 : S2 := mkS2 1 0 0 (by ring)

private def e1 : S2 := mkS2 0 1 0 (by ring)

private def e2 : S2 := mkS2 0 0 1 (by ring)

/-- Quarter-turn rotation around the north pole `e₂ = (0, 0, 1)`. -/
private def rot90 (u : S2) : S2 :=
  mkS2 (-u.1 1) (u.1 0) (u.1 2) (by linarith [coords_sq_sum u])

private lemma rot90_negS2 (u : S2) : rot90 (negS2 u) = negS2 (rot90 u) := by
  apply S2_ext <;> simp [rot90, negS2, mkS2, mkVec]

private lemma rot90_e2 : rot90 e2 = e2 := by
  apply S2_ext <;> simp [rot90, e2, mkS2, mkVec]

private lemma inner_rot90 (u v : S2) : ⟪(rot90 u).1, (rot90 v).1⟫_ℝ = ⟪u.1, v.1⟫_ℝ := by
  rw [inner_eq_coords, inner_eq_coords]
  simp only [rot90, mkS2_zero, mkS2_one, mkS2_two]
  ring

/-- Unit vector orthogonal to `u` in `span {e₂, u}` (with nonnegative third coordinate). -/
private def uStar (u : S2) : S2 :=
  if h : u.1 0 = 0 ∧ u.1 1 = 0 then e0
  else
    let r := Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2)
    mkS2 (-u.1 2 * u.1 0 / r) (-u.1 2 * u.1 1 / r) r (by
      have hpos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
        rcases not_and_or.mp h with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.1 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.1 0)]
      have hr : r ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := Real.sq_sqrt hpos.le
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hu := coords_sq_sum u
      field_simp [hr0]
      nlinarith [hr, hu])

/-- Equatorial projection of `u` (defaulting to `e₀` at the poles). -/
private def eHoriz (u : S2) : S2 :=
  if h : u.1 0 = 0 ∧ u.1 1 = 0 then e0
  else
    let r := Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2)
    mkS2 (u.1 0 / r) (u.1 1 / r) 0 (by
      have hpos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
        rcases not_and_or.mp h with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.1 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.1 0)]
      have hr : r ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := Real.sq_sqrt hpos.le
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hr0]
      linarith [hr])

private lemma uStar_z_sq (u : S2) : (uStar u).1 2 ^ 2 = 1 - u.1 2 ^ 2 := by
  unfold uStar
  split_ifs with h
  · have hu := coords_sq_sum u
    rw [h.1, h.2] at hu
    simp only [e0, mkS2_two]
    linarith
  · have hpos : 0 ≤ u.1 0 ^ 2 + u.1 1 ^ 2 := by positivity
    simp only [mkS2_two, Real.sq_sqrt hpos]
    linarith [coords_sq_sum u]

private lemma eHoriz_z (u : S2) : (eHoriz u).1 2 = 0 := by
  unfold eHoriz
  split_ifs <;> rfl

private lemma inner_u_uStar (u : S2) : ⟪u.1, (uStar u).1⟫_ℝ = 0 := by
  unfold uStar
  split_ifs with h
  · rw [inner_eq_coords, h.1, h.2]
    simp only [e0, mkS2_zero, mkS2_one, mkS2_two]
    ring
  · have hpos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
      rcases not_and_or.mp h with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.1 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.1 0)]
    have hr : Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2) ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 :=
      Real.sq_sqrt hpos.le
    have hr0 : Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [inner_eq_coords]
    simp only [mkS2_zero, mkS2_one, mkS2_two]
    field_simp [hr0]
    rw [hr]; ring

private lemma inner_u_rot90_eHoriz (u : S2) : ⟪u.1, (rot90 (eHoriz u)).1⟫_ℝ = 0 := by
  unfold eHoriz
  split_ifs with h
  · rw [inner_eq_coords, h.1, h.2]
    simp only [rot90, e0, mkS2_zero, mkS2_one, mkS2_two]
    ring
  · rw [inner_eq_coords]
    simp only [rot90, mkS2_zero, mkS2_one, mkS2_two]
    ring

private lemma inner_uStar_rot90_eHoriz (u : S2) :
    ⟪(uStar u).1, (rot90 (eHoriz u)).1⟫_ℝ = 0 := by
  unfold uStar eHoriz
  split_ifs with h
  · rw [inner_eq_coords]
    simp only [rot90, e0, mkS2_zero, mkS2_one, mkS2_two]
    ring
  · rw [inner_eq_coords]
    simp only [rot90, mkS2_zero, mkS2_one, mkS2_two]
    ring

private lemma inner_e2_of_z_zero {v : S2} (hv : v.1 2 = 0) : ⟪e2.1, v.1⟫_ℝ = 0 := by
  rw [inner_eq_coords, hv]
  simp only [e2, mkS2_zero, mkS2_one, mkS2_two]
  ring

private lemma inner_self_rot90_of_z_zero {v : S2} (hv : v.1 2 = 0) :
    ⟪v.1, (rot90 v).1⟫_ℝ = 0 := by
  rw [inner_eq_coords, hv]
  simp only [rot90, mkS2_zero, mkS2_one, mkS2_two]
  ring

/-- Unit cross product `n × w` for orthogonal unit vectors `n, w ∈ S²`. -/
private def crossS2 (n w : S2) (hnw : ⟪n.1, w.1⟫_ℝ = 0) : S2 :=
  mkS2
    (n.1 1 * w.1 2 - n.1 2 * w.1 1)
    (n.1 2 * w.1 0 - n.1 0 * w.1 2)
    (n.1 0 * w.1 1 - n.1 1 * w.1 0)
    (by
      have hn := coords_sq_sum n
      have hw := coords_sq_sum w
      rw [inner_eq_coords] at hnw
      nlinarith [sq_nonneg (n.1 0 * w.1 0 + n.1 1 * w.1 1 + n.1 2 * w.1 2)])

private lemma inner_left_crossS2 (n w : S2) (hnw : ⟪n.1, w.1⟫_ℝ = 0) :
    ⟪n.1, (crossS2 n w hnw).1⟫_ℝ = 0 := by
  rw [inner_eq_coords]
  simp only [crossS2, mkS2_zero, mkS2_one, mkS2_two]
  ring

private lemma inner_right_crossS2 (n w : S2) (hnw : ⟪n.1, w.1⟫_ℝ = 0) :
    ⟪w.1, (crossS2 n w hnw).1⟫_ℝ = 0 := by
  rw [inner_eq_coords]
  simp only [crossS2, mkS2_zero, mkS2_one, mkS2_two]
  ring

/-- Step 4: Construct an explicit orthonormal triple on `S²` with prescribed third
coordinates `(a, b, c)` satisfying `a² + b² + c² = 1`. -/
private lemma exists_ortho_triple_of_z (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ∃ u₁ u₂ u₃ : S2,
      ⟪u₁.1, u₂.1⟫_ℝ = 0 ∧ ⟪u₁.1, u₃.1⟫_ℝ = 0 ∧ ⟪u₂.1, u₃.1⟫_ℝ = 0 ∧
      u₁.1 2 = a ∧ u₂.1 2 = b ∧ u₃.1 2 = c := by
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨e0, e1, mkS2 0 0 c (by rw [hab.1, hab.2] at h; linarith), ?_, ?_, ?_,
      ?_, ?_, rfl⟩
    · rw [inner_eq_coords]; simp only [e0, e1, mkS2_zero, mkS2_one, mkS2_two]; ring
    · rw [inner_eq_coords]; simp only [e0, mkS2_zero, mkS2_one, mkS2_two]; ring
    · rw [inner_eq_coords]; simp only [e1, mkS2_zero, mkS2_one, mkS2_two]; ring
    · simp only [e0, mkS2_two, hab.1]
    · simp only [e1, mkS2_two, hab.2]
  · have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp hab with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
    set r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    let u₁ : S2 := mkS2 (-b / r) (-a * c / r) a (by field_simp [hr0]; nlinarith [hr, h])
    let u₂ : S2 := mkS2 (a / r) (-b * c / r) b (by field_simp [hr0]; nlinarith [hr, h])
    let u₃ : S2 := mkS2 0 r c (by nlinarith [hr, h])
    refine ⟨u₁, u₂, u₃, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · rw [inner_eq_coords]
      simp only [u₁, u₂, mkS2_zero, mkS2_one, mkS2_two]
      field_simp [hr0]
      rw [hr]; linear_combination b * a * h
    · rw [inner_eq_coords]
      simp only [u₁, u₃, mkS2_zero, mkS2_one, mkS2_two]
      field_simp [hr0]
      ring
    · rw [inner_eq_coords]
      simp only [u₂, u₃, mkS2_zero, mkS2_one, mkS2_two]
      field_simp [hr0]
      ring

/-- Explicit linear isometry equivalence of `ℝ³` sending `e₂ = (0, 0, 1)` to any unit vector `p`. -/
private lemma exists_linearIsometryEquiv_e2_eq (p : S2) :
    ∃ U : E3 ≃ₗᵢ[ℝ] E3, U e2.1 = p.1 := by
  let q₀ : S2 := rot90 (eHoriz p)
  let q₁ : S2 := uStar p
  let q₂ : S2 := p
  have h01 : ⟪q₀.1, q₁.1⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_uStar_rot90_eHoriz p
  have h02 : ⟪q₀.1, q₂.1⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_u_rot90_eHoriz p
  have h12 : ⟪q₁.1, q₂.1⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_u_uStar p
  let f : E3 →ₗ[ℝ] E3 :=
    { toFun := fun v ↦ v 0 • q₀.1 + v 1 • q₁.1 + v 2 • q₂.1
      map_add' := fun v w ↦ by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hf_norm : ∀ v : E3, ‖f v‖ = ‖v‖ := by
    intro v
    have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change ⟪v 0 • q₀.1 + v 1 • q₁.1 + v 2 • q₂.1,
        v 0 • q₀.1 + v 1 • q₁.1 + v 2 • q₂.1⟫_ℝ = ⟪v, v⟫_ℝ
      have h10 : ⟪q₁.1, q₀.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
      have h20 : ⟪q₂.1, q₀.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h02
      have h21 : ⟪q₂.1, q₁.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h01, h02, h12, h10, h20, h21, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        mem_sphere_zero_iff_norm.mp q₀.2, mem_sphere_zero_iff_norm.mp q₁.2,
        mem_sphere_zero_iff_norm.mp q₂.2]
      rw [norm_sq_eq_coords]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let fi : E3 →ₗᵢ[ℝ] E3 := ⟨f, hf_norm⟩
  have hbij : Function.Bijective fi :=
    (LinearMap.injective_iff_surjective.mp fi.injective) |> fun hs ↦ ⟨fi.injective, hs⟩
  refine ⟨LinearIsometryEquiv.ofSurjective fi hbij.2, ?_⟩
  change f e2.1 = p.1
  change e2.1 0 • q₀.1 + e2.1 1 • q₁.1 + e2.1 2 • q₂.1 = p.1
  simp only [e2, mkS2_zero, mkS2_one, mkS2_two, zero_smul, one_smul, zero_add, q₂]

/-- Parseval's identity for an orthonormal triple on `S²`. -/
private lemma parseval_triple (u₁ u₂ u₃ w : S2)
    (h12 : ⟪u₁.1, u₂.1⟫_ℝ = 0) (h13 : ⟪u₁.1, u₃.1⟫_ℝ = 0) (h23 : ⟪u₂.1, u₃.1⟫_ℝ = 0) :
    ⟪u₁.1, w.1⟫_ℝ ^ 2 + ⟪u₂.1, w.1⟫_ℝ ^ 2 + ⟪u₃.1, w.1⟫_ℝ ^ 2 = 1 := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦
    match i with | 0 => u₁.1 j | 1 => u₂.1 j | 2 => u₃.1 j
  have hQQT : Q * Qᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
    · linarith [coords_sq_sum u₁]
    · rw [← inner_eq_coords]; exact h12
    · rw [← inner_eq_coords]; exact h13
    · rw [← inner_eq_coords, real_inner_comm]; exact h12
    · linarith [coords_sq_sum u₂]
    · rw [← inner_eq_coords]; exact h23
    · rw [← inner_eq_coords, real_inner_comm]; exact h13
    · rw [← inner_eq_coords, real_inner_comm]; exact h23
    · linarith [coords_sq_sum u₃]
  have hQTQ : Qᵀ * Q = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hQQT
  have hcomp : ∀ i j : Fin 3, (Qᵀ * Q) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j ↦
    congrArg (fun M ↦ M i j) hQTQ
  have h00 := hcomp 0 0; have h11 := hcomp 1 1; have h22 := hcomp 2 2
  have h01 := hcomp 0 1; have h02 := hcomp 0 2; have h12' := hcomp 1 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
    Fin.reduceEq, ↓reduceIte] at h00 h11 h22 h01 h02 h12'
  dsimp only [Q] at h00 h11 h22 h01 h02 h12'
  rw [inner_eq_coords, inner_eq_coords, inner_eq_coords]
  have hw := coords_sq_sum w
  calc
    (u₁.1 0 * w.1 0 + u₁.1 1 * w.1 1 + u₁.1 2 * w.1 2) ^ 2 +
      (u₂.1 0 * w.1 0 + u₂.1 1 * w.1 1 + u₂.1 2 * w.1 2) ^ 2 +
      (u₃.1 0 * w.1 0 + u₃.1 1 * w.1 1 + u₃.1 2 * w.1 2) ^ 2
      = (u₁.1 0 * u₁.1 0 + u₂.1 0 * u₂.1 0 + u₃.1 0 * u₃.1 0) * w.1 0 ^ 2 +
        (u₁.1 1 * u₁.1 1 + u₂.1 1 * u₂.1 1 + u₃.1 1 * u₃.1 1) * w.1 1 ^ 2 +
        (u₁.1 2 * u₁.1 2 + u₂.1 2 * u₂.1 2 + u₃.1 2 * u₃.1 2) * w.1 2 ^ 2 +
        2 * (u₁.1 0 * u₁.1 1 + u₂.1 0 * u₂.1 1 + u₃.1 0 * u₃.1 1) * (w.1 0 * w.1 1) +
        2 * (u₁.1 0 * u₁.1 2 + u₂.1 0 * u₂.1 2 + u₃.1 0 * u₃.1 2) * (w.1 0 * w.1 2) +
        2 * (u₁.1 1 * u₁.1 2 + u₂.1 1 * u₂.1 2 + u₃.1 1 * u₃.1 2) * (w.1 1 * w.1 2) := by ring
    _ = 1 := by rw [h00, h11, h22, h01, h02, h12']; linarith

/-! ### Basic Public API for `IsRealFrameFunction` -/

/-- A real frame function is nonnegative everywhere on `S²`. -/
theorem IsRealFrameFunction.nonneg
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 ≤ f u :=
  hf.1 u

/-- A real frame function is even (antipodally invariant). -/
theorem IsRealFrameFunction.neg
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    f ⟨-u.1, mem_sphere_zero_iff_norm.mpr
      (by rw [norm_neg, mem_sphere_zero_iff_norm.mp u.2])⟩ = f u :=
  hf.2.1 u

/-- The sum of a real frame function over any orthonormal triple equals its weight. -/
theorem IsRealFrameFunction.sum_eq
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W)
    {u₁ u₂ u₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h12 : ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (h13 : ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (h23 : ⟪(u₂ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0) :
    f u₁ + f u₂ + f u₃ = W :=
  hf.2.2 u₁ u₂ u₃ h12 h13 h23

/-- Every value of a nonnegative real frame function is bounded above by its weight `W`. -/
theorem IsRealFrameFunction.le_weight
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    f u ≤ W := by
  have hsum := hf.sum_eq (inner_u_uStar u) (inner_u_rot90_eHoriz u) (inner_uStar_rot90_eHoriz u)
  linarith [hf.nonneg (uStar u), hf.nonneg (rot90 (eHoriz u))]

/-- The weight of a nonnegative real frame function is nonnegative. -/
theorem IsRealFrameFunction.weight_nonneg
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W) : 0 ≤ W :=
  (hf.nonneg e2).trans (hf.le_weight e2)

/-- Precomposing a real frame function with an orthogonal linear isometry of `ℝ³` yields
a real frame function of the same weight. -/
theorem IsRealFrameFunction.comp_linearIsometryEquiv
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsRealFrameFunction
      (fun u ↦ f ⟨U u.1, mem_sphere_zero_iff_norm.mpr
        (by rw [U.norm_map, mem_sphere_zero_iff_norm.mp u.2])⟩) W := by
  refine ⟨fun u ↦ hf.nonneg _, fun u ↦ ?_, fun u₁ u₂ u₃ h12 h13 h23 ↦ ?_⟩
  · have hneg :
        (⟨U (-u.1), mem_sphere_zero_iff_norm.mpr
          (by rw [U.norm_map, norm_neg, mem_sphere_zero_iff_norm.mp u.2])⟩ : S2) =
        negS2 ⟨U u.1, mem_sphere_zero_iff_norm.mpr
          (by rw [U.norm_map, mem_sphere_zero_iff_norm.mp u.2])⟩ := by
      apply Subtype.ext
      exact U.map_neg u.1
    dsimp only
    rw [hneg]
    exact hf.neg _
  · exact hf.sum_eq (by rw [U.inner_map_map, h12]) (by rw [U.inner_map_map, h13])
      (by rw [U.inner_map_map, h23])

/-- Subtracting a lower bound `c` from a real frame function of weight `W` produces a real
frame function of weight `W - 3 * c`. -/
theorem IsRealFrameFunction.sub_const
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W c : ℝ}
    (hf : IsRealFrameFunction f W) (hc : ∀ u, c ≤ f u) :
    IsRealFrameFunction (fun u ↦ f u - c) (W - 3 * c) := by
  refine ⟨fun u ↦ sub_nonneg.mpr (hc u), fun u ↦ by dsimp only; rw [hf.neg u],
    fun u₁ u₂ u₃ h12 h13 h23 ↦ ?_⟩
  linarith [hf.sum_eq h12 h13 h23]

/-- Reflecting a real frame function `f` of weight `W` across `W` gives a real frame
function `u ↦ W - f u` of weight `2 * W`. -/
theorem IsRealFrameFunction.weight_sub
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W) :
    IsRealFrameFunction (fun u ↦ W - f u) (2 * W) := by
  refine ⟨fun u ↦ sub_nonneg.mpr (hf.le_weight u), fun u ↦ by dsimp only; rw [hf.neg u],
    fun u₁ u₂ u₃ h12 h13 h23 ↦ ?_⟩
  linarith [hf.sum_eq h12 h13 h23]

/-- Adding a nonnegative multiple `c * (1 - ⟪u, u₀⟫_ℝ ^ 2)` to a real frame function of
weight `W` yields a real frame function of weight `W + 2 * c`. -/
theorem IsRealFrameFunction.add_one_sub_inner_sq
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W c : ℝ}
    (hf : IsRealFrameFunction f W)
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hc : 0 ≤ c) :
    IsRealFrameFunction
      (fun u ↦ f u + c * (1 - ⟪(u : EuclideanSpace ℝ (Fin 3)),
        (u₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2))
      (W + 2 * c) := by
  refine ⟨fun u ↦ by nlinarith [hf.nonneg u, one_sub_inner_sq_nonneg u u₀], fun u ↦ ?_,
    fun u₁ u₂ u₃ h12 h13 h23 ↦ ?_⟩
  · simp only [hf.neg u, inner_neg_left, neg_sq]
  · have hp := parseval_triple u₁ u₂ u₃ u₀ h12 h13 h23
    have hs := hf.sum_eq h12 h13 h23
    nlinarith

/-! ### Step 1: The Descent Function -/

private def descentFn (f : S2 → ℝ) (W : ℝ) (u : S2) : ℝ :=
  W + f e2 - f u - f (rot90 u)

private lemma frame_add_uStar {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W) (u : S2) :
    f u + f (uStar u) = f e2 + f (eHoriz u) := by
  have h1 := hf.sum_eq (inner_u_uStar u) (inner_u_rot90_eHoriz u) (inner_uStar_rot90_eHoriz u)
  have h2 := hf.sum_eq (inner_e2_of_z_zero (eHoriz_z u))
    (inner_e2_of_z_zero (by simp only [rot90, mkS2_two, eHoriz_z]))
    (inner_self_rot90_of_z_zero (eHoriz_z u))
  linarith

private lemma frame_rot90_add_uStar {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (u : S2) : f (rot90 u) + f (rot90 (uStar u)) = f e2 + f (rot90 (eHoriz u)) := by
  have h1 := hf.sum_eq
    (by rw [inner_rot90]; exact inner_u_uStar u)
    (by rw [inner_rot90]; exact inner_u_rot90_eHoriz u)
    (by rw [inner_rot90]; exact inner_uStar_rot90_eHoriz u)
  have h2 := hf.sum_eq (u₁ := e2) (u₂ := rot90 (eHoriz u)) (u₃ := rot90 (rot90 (eHoriz u)))
    (by rw [← rot90_e2, inner_rot90]; exact inner_e2_of_z_zero (eHoriz_z u))
    (by
      rw [← rot90_e2, inner_rot90]
      exact inner_e2_of_z_zero (by simp only [rot90, mkS2_two, eHoriz_z]))
    (by rw [inner_rot90]; exact inner_self_rot90_of_z_zero (eHoriz_z u))
  linarith

private lemma descentFn_eq_star {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W) (u : S2) :
    descentFn f W u = f (uStar u) + f (rot90 (uStar u)) := by
  have h1 := frame_add_uStar hf u
  have h2 := frame_rot90_add_uStar hf u
  have h3 := hf.sum_eq (inner_e2_of_z_zero (eHoriz_z u))
    (inner_e2_of_z_zero (by simp only [rot90, mkS2_two, eHoriz_z]))
    (inner_self_rot90_of_z_zero (eHoriz_z u))
  unfold descentFn
  linarith

private lemma descentFn_nonneg {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W) (u : S2) :
    0 ≤ descentFn f W u := by
  rw [descentFn_eq_star hf u]
  linarith [hf.nonneg (uStar u), hf.nonneg (rot90 (uStar u))]

private lemma descentFn_add_star {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W) (u : S2) :
    descentFn f W u + descentFn f W (uStar u) = W + f e2 := by
  rw [descentFn_eq_star hf u]
  unfold descentFn
  ring

private lemma le_descentFn_star {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W) (u : S2) :
    f u ≤ descentFn f W (uStar u) := by
  have hadd := descentFn_add_star hf u
  unfold descentFn at hadd ⊢
  linarith [hf.nonneg (rot90 u)]

private lemma descentFn_le {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W) (u : S2) :
    descentFn f W u ≤ W + f e2 := by
  unfold descentFn
  linarith [hf.nonneg u, hf.nonneg (rot90 u)]

private lemma descentFn_e2 {f : S2 → ℝ} {W : ℝ} :
    descentFn f W e2 = W - f e2 := by
  unfold descentFn
  rw [rot90_e2]
  ring

private lemma descentFn_eq_of_z_zero {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    {v : S2} (hv : v.1 2 = 0) : descentFn f W v = 2 * f e2 := by
  have hsum := hf.sum_eq (inner_e2_of_z_zero hv)
    (inner_e2_of_z_zero (by simp only [rot90, mkS2_two, hv]))
    (inner_self_rot90_of_z_zero hv)
  unfold descentFn
  linarith

private lemma descentFn_isRealFrameFunction {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W) :
    IsRealFrameFunction (descentFn f W) (W + 3 * f e2) := by
  refine ⟨descentFn_nonneg hf, fun u ↦ ?_, fun u₁ u₂ u₃ h12 h13 h23 ↦ ?_⟩
  · unfold descentFn
    change W + f e2 - f (negS2 u) - f (rot90 (negS2 u)) = W + f e2 - f u - f (rot90 u)
    rw [rot90_negS2]
    dsimp only [negS2]
    rw [hf.neg u, hf.neg (rot90 u)]
  · have h1 := hf.sum_eq h12 h13 h23
    have h2 := hf.sum_eq (by rw [inner_rot90]; exact h12)
      (by rw [inner_rot90]; exact h13) (by rw [inner_rot90]; exact h23)
    unfold descentFn
    linarith

/-! ### Step 2: One-Step Gnomonic Descent -/

private lemma descentFn_step {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    {u w : S2} (hu : 0 < u.1 2) (hgn : w.1 2 = u.1 2 * ⟪u.1, w.1⟫_ℝ) :
    descentFn f W w ≤ descentFn f W u + 2 * f e2 := by
  by_cases hp : u.1 0 = 0 ∧ u.1 1 = 0
  · have hu2 : u.1 2 = 1 := by
      have hsq := coords_sq_sum u
      rw [hp.1, hp.2] at hsq
      nlinarith
    have hue2 : u = e2 := S2_ext hp.1 hp.2 hu2
    rw [hue2, descentFn_e2]
    linarith [descentFn_le hf w]
  · have hpos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
      rcases not_and_or.mp hp with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.1 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.1 0)]
    set r := Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2)
    have hr : r ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := Real.sq_sqrt hpos.le
    have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    let v : S2 := rot90 (eHoriz u)
    let n : S2 := uStar u
    have hnw : ⟪n.1, w.1⟫_ℝ = 0 := by
      have hn_eq : n.1 0 = -u.1 2 * u.1 0 / r ∧ n.1 1 = -u.1 2 * u.1 1 / r ∧ n.1 2 = r := by
        simp only [n, uStar, hp, ↓reduceDIte, mkS2_zero, mkS2_one, mkS2_two, r, and_self]
      rw [inner_eq_coords, hn_eq.1, hn_eq.2.1, hn_eq.2.2]
      rw [inner_eq_coords] at hgn
      have hu_sq := coords_sq_sum u
      field_simp [hr0]
      rw [hr]
      linear_combination w.1 2 * hu_sq + hgn
    let w' : S2 := crossS2 n w hnw
    have hdh := descentFn_isRealFrameFunction hf
    have hsum1 := hdh.sum_eq (inner_u_rot90_eHoriz u) (inner_u_uStar u)
      (by rw [real_inner_comm]; exact inner_uStar_rot90_eHoriz u)
    have hsum2 := hdh.sum_eq (inner_right_crossS2 n w hnw) (by rw [real_inner_comm]; exact hnw)
      (by rw [real_inner_comm]; exact inner_left_crossS2 n w hnw)
    have hvz : v.1 2 = 0 := by simp only [v, rot90, mkS2_two, eHoriz_z]
    have hdv := descentFn_eq_of_z_zero hf hvz
    have hdw' := descentFn_nonneg hf w'
    linarith

/-! ### Step 3: Gnomonic Map and Pythagorean Spiral -/

private def gnomInv (p : ℝ × ℝ) : S2 :=
  let d := Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)
  mkS2 (p.1 / d) (p.2 / d) (1 / d) (by
    have hpos : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
    have hd : d ^ 2 = 1 + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hpos.le
    have hd0 : d ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hd0]
    linarith [hd])

private lemma gnomInv_z_pos (p : ℝ × ℝ) : 0 < (gnomInv p).1 2 := by
  simp only [gnomInv, mkS2_two]
  positivity

private lemma gnomInv_gnomProj {u : S2} (hu : 0 < u.1 2) :
    gnomInv (u.1 0 / u.1 2, u.1 1 / u.1 2) = u := by
  have hu2 : u.1 2 ≠ 0 := hu.ne'
  have hsq : 1 + (u.1 0 / u.1 2) ^ 2 + (u.1 1 / u.1 2) ^ 2 = (u.1 2)⁻¹ ^ 2 := by
    have h := coords_sq_sum u
    field_simp [hu2]
    linarith
  have hd : Real.sqrt (1 + (u.1 0 / u.1 2) ^ 2 + (u.1 1 / u.1 2) ^ 2) = (u.1 2)⁻¹ := by
    rw [hsq, Real.sqrt_sq (inv_nonneg.mpr hu.le)]
  apply S2_ext <;> simp only [gnomInv, mkS2_zero, mkS2_one, mkS2_two, hd] <;> field_simp [hu2]

private lemma gnomInv_ortho_cond {p q : ℝ × ℝ}
    (h : p.1 * (q.1 - p.1) + p.2 * (q.2 - p.2) = 0) :
    (gnomInv q).1 2 = (gnomInv p).1 2 * ⟪(gnomInv p).1, (gnomInv q).1⟫_ℝ := by
  set d₁ := Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)
  set d₂ := Real.sqrt (1 + q.1 ^ 2 + q.2 ^ 2)
  have hd₁ : d₁ ^ 2 = 1 + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hd₁0 : d₁ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd₂0 : d₂ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [inner_eq_coords]
  simp only [gnomInv, mkS2_zero, mkS2_one, mkS2_two]
  field_simp [hd₁0, hd₂0]
  nlinarith [hd₁, h]

private def tanStep (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - t * p.2, p.2 + t * p.1)

private lemma descentFn_tanStep {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (t : ℝ) (p : ℝ × ℝ) :
    descentFn f W (gnomInv (tanStep t p)) ≤ descentFn f W (gnomInv p) + 2 * f e2 := by
  apply descentFn_step hf (gnomInv_z_pos p)
  apply gnomInv_ortho_cond
  simp only [tanStep]
  ring

private lemma descentFn_tanStep_iterate {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (N : ℕ) (t : ℝ) (p : ℝ × ℝ) :
    descentFn f W (gnomInv ((tanStep t)^[N] p)) ≤
      descentFn f W (gnomInv p) + 2 * (N : ℝ) * f e2 := by
  induction N generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := descentFn_tanStep hf t ((tanStep t)^[n] p)
    have h2 := ih p
    push_cast
    linarith

private lemma descentFn_radial_scale {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (p : ℝ × ℝ) {c : ℝ} (hc : 1 ≤ c) :
    descentFn f W (gnomInv (c * p.1, c * p.2)) ≤ descentFn f W (gnomInv p) + 4 * f e2 := by
  set s := Real.sqrt (c - 1)
  have hs : s ^ 2 = c - 1 := Real.sq_sqrt (sub_nonneg.mpr hc)
  have hstep : tanStep (-s) (tanStep s p) = (c * p.1, c * p.2) := by
    ext
    · simp only [tanStep]; linear_combination p.1 * hs
    · simp only [tanStep]; linear_combination p.2 * hs
  rw [← hstep]
  have h1 := descentFn_tanStep hf (-s) (tanStep s p)
  have h2 := descentFn_tanStep hf s p
  linarith

private lemma tanStep_polar (ρ θ α : ℝ) (hcos : Real.cos α ≠ 0) :
    tanStep (Real.tan α) (ρ * Real.cos θ, ρ * Real.sin θ) =
      (ρ / Real.cos α * Real.cos (θ + α), ρ / Real.cos α * Real.sin (θ + α)) := by
  ext <;> simp only [tanStep, Real.tan_eq_sin_div_cos, Real.cos_add, Real.sin_add] <;>
    field_simp [hcos]

private lemma tanStep_iterate_polar (k : ℕ) (ρ θ α : ℝ) (hcos : Real.cos α ≠ 0) :
    (tanStep (Real.tan α))^[k] (ρ * Real.cos θ, ρ * Real.sin θ) =
      (ρ / Real.cos α ^ k * Real.cos (θ + k * α),
       ρ / Real.cos α ^ k * Real.sin (θ + k * α)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, tanStep_polar _ _ α hcos]
    ext
    · push_cast
      rw [pow_succ, div_div, show θ + (n + 1 : ℝ) * α = θ + n * α + α by ring]
    · push_cast
      rw [pow_succ, div_div, show θ + (n + 1 : ℝ) * α = θ + n * α + α by ring]

private lemma exists_polar (p : ℝ × ℝ) (hp : 0 < p.1 ^ 2 + p.2 ^ 2) :
    ∃ θ : ℝ,
      p.1 = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.cos θ ∧
      p.2 = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.sin θ := by
  set ρ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr hp
  have hρ2 : ρ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hp.le
  have hle : |p.1 / ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos hρpos, div_le_one hρpos]
    have h1 : |p.1| ^ 2 ≤ ρ ^ 2 := by rw [sq_abs, hρ2]; nlinarith [sq_nonneg p.2]
    nlinarith [abs_nonneg p.1]
  have hlo : -1 ≤ p.1 / ρ := (abs_le.mp hle).1
  have hhi : p.1 / ρ ≤ 1 := (abs_le.mp hle).2
  set α := Real.arccos (p.1 / ρ)
  have hcos : Real.cos α = p.1 / ρ := Real.cos_arccos hlo hhi
  have hsin : Real.sin α = |p.2| / ρ := by
    rw [Real.sin_arccos]
    have heq : 1 - (p.1 / ρ) ^ 2 = (|p.2| / ρ) ^ 2 := by
      have hρ0 : ρ ≠ 0 := hρpos.ne'
      rw [div_pow, div_pow, sq_abs]
      field_simp [hρ0]
      linarith [hρ2]
    rw [heq, Real.sqrt_sq (by positivity)]
  by_cases hy : 0 ≤ p.2
  · refine ⟨α, ?_, ?_⟩
    · rw [hcos]; field_simp [hρpos.ne']
    · rw [hsin, abs_of_nonneg hy]; field_simp [hρpos.ne']
  · refine ⟨-α, ?_, ?_⟩
    · rw [Real.cos_neg, hcos]; field_simp [hρpos.ne']
    · rw [Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge hy)]; field_simp [hρpos.ne']

private lemma exists_angle_diff (θ₁ θ₂ : ℝ) :
    ∃ Δ : ℝ, |Δ| ≤ Real.pi ∧
      Real.cos (θ₁ + Δ) = Real.cos θ₂ ∧ Real.sin (θ₁ + Δ) = Real.sin θ₂ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ₂ - θ₁ + Real.pi) / (2 * Real.pi)⌋
  refine ⟨θ₂ - θ₁ - k * (2 * Real.pi), ?_, ?_, ?_⟩
  · have h1 : (k : ℝ) ≤ (θ₂ - θ₁ + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have h2 : (θ₂ - θ₁ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hpi] at h1
    rw [div_lt_iff₀ hpi] at h2
    rw [abs_le]
    constructor <;> linarith
  · have heq : θ₁ + (θ₂ - θ₁ - k * (2 * Real.pi)) = θ₂ + (-k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  · have heq : θ₁ + (θ₂ - θ₁ - k * (2 * Real.pi)) = θ₂ + (-k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [heq, Real.sin_add_int_mul_two_pi]

private lemma bernoulli_sub_le_pow (N : ℕ) {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - (N : ℝ) * a ≤ (1 - a) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    have h2 : (1 - (n : ℝ) * a) * (1 - a) ≤ (1 - a) ^ n * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1
    push_cast
    nlinarith [sq_nonneg a]

private lemma descentFn_gnomonic_spiral {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (p q : ℝ × ℝ) (hp : 0 < p.1 ^ 2 + p.2 ^ 2) (hq : 0 < q.1 ^ 2 + q.2 ^ 2)
    (N : ℕ) (hN : 3 ≤ N)
    (hratio : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤
      1 - Real.pi ^ 2 / (2 * (N : ℝ))) :
    descentFn f W (gnomInv q) ≤ descentFn f W (gnomInv p) + 2 * ((N : ℝ) + 2) * f e2 := by
  set ρp := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  set ρq := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hρp : 0 < ρp := Real.sqrt_pos.mpr hp
  have hρq : 0 < ρq := Real.sqrt_pos.mpr hq
  obtain ⟨θ₁, hp1, hp2⟩ := exists_polar p hp
  obtain ⟨θ₂, hq1, hq2⟩ := exists_polar q hq
  obtain ⟨Δ, hΔ, hcosΔ, hsinΔ⟩ := exists_angle_diff θ₁ θ₂
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set α := Δ / (N : ℝ)
  have hα_sq : α ^ 2 ≤ Real.pi ^ 2 / (N : ℝ) ^ 2 := by
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : |Δ| ^ 2 ≤ Real.pi ^ 2 := by nlinarith [abs_nonneg Δ, Real.pi_pos]
    simpa [sq_abs] using h1
  have hpi_sq : Real.pi ^ 2 < 10 := by
    have hlt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have ha_le : α ^ 2 / 2 ≤ 1 := by
    have h1 : Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have h2 : α ^ 2 / 2 ≤ Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hα_sq (show (0 : ℝ) ≤ (N : ℝ) ^ 2 by positivity)
      field_simp [hNpos.ne'] at this ⊢
      nlinarith [hα_sq]
    linarith
  have hcos_lb : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 0 < Real.cos α := by
    have h1 : Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have h2 : α ^ 2 / 2 ≤ Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) := by
      have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      calc α ^ 2 / 2 ≤ (Real.pi ^ 2 / (N : ℝ) ^ 2) / 2 := by linarith
        _ = Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) := by ring
    linarith
  have hpow_lb : 1 - Real.pi ^ 2 / (2 * (N : ℝ)) ≤ Real.cos α ^ N := by
    have hb := bernoulli_sub_le_pow N (by positivity : 0 ≤ α ^ 2 / 2) ha_le
    have hmono : (1 - α ^ 2 / 2) ^ N ≤ Real.cos α ^ N :=
      pow_le_pow_left₀ (by linarith) hcos_lb N
    have hna : (N : ℝ) * (α ^ 2 / 2) ≤ Real.pi ^ 2 / (2 * (N : ℝ)) := by
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      calc (N : ℝ) * (α ^ 2 / 2) ≤ (N : ℝ) * ((Real.pi ^ 2 / (N : ℝ) ^ 2) / 2) := by
            nlinarith [hα_sq]
        _ = Real.pi ^ 2 / (2 * (N : ℝ)) := by field_simp [hNne]
    linarith
  have hcosN_pos : 0 < Real.cos α ^ N := pow_pos hcos_pos N
  set ρ₁ := ρp / Real.cos α ^ N
  have hρ₁_pos : 0 < ρ₁ := div_pos hρp hcosN_pos
  have hρ₁_le : ρ₁ ≤ ρq := by
    rw [div_le_iff₀ hcosN_pos]
    have h1 : ρp / ρq ≤ Real.cos α ^ N := hratio.trans hpow_lb
    rw [div_le_iff₀ hρq] at h1
    nlinarith
  have hiter_eq : (tanStep (Real.tan α))^[N] p =
      (ρ₁ * Real.cos θ₂, ρ₁ * Real.sin θ₂) := by
    have hp_eq : p = (ρp * Real.cos θ₁, ρp * Real.sin θ₁) := Prod.ext hp1 hp2
    rw [hp_eq, tanStep_iterate_polar N ρp θ₁ α hcos_pos.ne']
    have hangle : θ₁ + (N : ℝ) * α = θ₁ + Δ := by
      simp only [α]
      field_simp [hNpos.ne']
    rw [hangle, hcosΔ, hsinΔ]
  have h1 := descentFn_tanStep_iterate hf N (Real.tan α) p
  rw [hiter_eq] at h1
  have hc : 1 ≤ ρq / ρ₁ := (one_le_div hρ₁_pos).mpr hρ₁_le
  have h2 := descentFn_radial_scale hf (ρ₁ * Real.cos θ₂, ρ₁ * Real.sin θ₂) hc
  have hq_eq : (ρq / ρ₁ * (ρ₁ * Real.cos θ₂), ρq / ρ₁ * (ρ₁ * Real.sin θ₂)) = q := by
    ext
    · rw [hq1]; field_simp [hρ₁_pos.ne']; ring
    · rw [hq2]; field_simp [hρ₁_pos.ne']; ring
  rw [hq_eq] at h2
  linarith

/-- Corollary A: Fixed 32-step gnomonic bound whenever the squared gnomonic radius grows by
at least a factor of `3 / 2`. -/
private lemma descentFn_le_add_64 {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    {u w : S2} (hu : 0 < u.1 2) (hw : 0 < w.1 2)
    (hr : (3 / 2 : ℝ) * ((1 - u.1 2 ^ 2) / u.1 2 ^ 2) ≤ (1 - w.1 2 ^ 2) / w.1 2 ^ 2) :
    descentFn f W w ≤ descentFn f W u + 64 * f e2 := by
  by_cases hp0 : u.1 0 = 0 ∧ u.1 1 = 0
  · have hu2 : u.1 2 = 1 := by
      have hsq := coords_sq_sum u
      rw [hp0.1, hp0.2] at hsq
      nlinarith
    have hue2 : u = e2 := S2_ext hp0.1 hp0.2 hu2
    rw [hue2, descentFn_e2]
    linarith [descentFn_le hf w, hf.nonneg e2]
  · set p : ℝ × ℝ := (u.1 0 / u.1 2, u.1 1 / u.1 2)
    set q : ℝ × ℝ := (w.1 0 / w.1 2, w.1 1 / w.1 2)
    have hp_sq : p.1 ^ 2 + p.2 ^ 2 = (1 - u.1 2 ^ 2) / u.1 2 ^ 2 := by
      have hsq := coords_sq_sum u
      simp only [p]
      field_simp [hu.ne']
      linarith
    have hq_sq : q.1 ^ 2 + q.2 ^ 2 = (1 - w.1 2 ^ 2) / w.1 2 ^ 2 := by
      have hsq := coords_sq_sum w
      simp only [q]
      field_simp [hw.ne']
      linarith
    have hp_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      have h0 : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
        rcases not_and_or.mp hp0 with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.1 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.1 0)]
      rw [hp_sq]
      have hsq := coords_sq_sum u
      exact div_pos (by linarith) (sq_pos_of_pos hu)
    have hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := by linarith
    have hratio_sq : (p.1 ^ 2 + p.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ≤ 2 / 3 := by
      rw [div_le_iff₀ hq_pos]
      linarith
    have hratio_le : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ 5 / 6 := by
      rw [← Real.sqrt_div hp_pos.le]
      have h1 : (p.1 ^ 2 + p.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ≤ (5 / 6 : ℝ) ^ 2 := by linarith
      calc Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))
          ≤ Real.sqrt ((5 / 6 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 5 / 6 := Real.sqrt_sq (by norm_num)
    have hpi_bound : (5 / 6 : ℝ) ≤ 1 - Real.pi ^ 2 / (2 * (30 : ℕ)) := by
      have hlt : Real.pi < 3.15 := Real.pi_lt_d2
      push_cast
      nlinarith [Real.pi_pos]
    have hsp := descentFn_gnomonic_spiral hf p q hp_pos hq_pos 30 (by norm_num)
      (hratio_le.trans hpi_bound)
    rw [gnomInv_gnomProj hu, gnomInv_gnomProj hw] at hsp
    norm_num at hsp
    linarith

/-- Corollary B: When `f e₂ = 0`, the descent function is monotone in `z²`. -/
private lemma descentFn_mono_of_zero {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (he2 : f e2 = 0) {u w : S2} (hzw : w.1 2 ^ 2 < u.1 2 ^ 2) :
    descentFn f W w ≤ descentFn f W u := by
  by_cases hw0 : w.1 2 = 0
  · rw [descentFn_eq_of_z_zero hf hw0, he2, mul_zero]
    exact descentFn_nonneg hf u
  · have hdh := descentFn_isRealFrameFunction hf
    let u' : S2 := if 0 ≤ u.1 2 then u else negS2 u
    let w' : S2 := if 0 ≤ w.1 2 then w else negS2 w
    have hu'_val : descentFn f W u' = descentFn f W u := by
      dsimp only [u']; split_ifs with h
      · rfl
      · exact hdh.neg u
    have hw'_val : descentFn f W w' = descentFn f W w := by
      dsimp only [w']; split_ifs with h
      · rfl
      · exact hdh.neg w
    have hu'_pos : 0 < u'.1 2 := by
      dsimp only [u']; split_ifs with h
      · have hne : u.1 2 ≠ 0 := by
          intro hz; rw [hz] at hzw; nlinarith [sq_nonneg (w.1 2)]
        exact lt_of_le_of_ne h hne.symm
      · simp only [negS2_apply]; linarith
    have hw'_pos : 0 < w'.1 2 := by
      dsimp only [w']; split_ifs with h
      · exact lt_of_le_of_ne h (Ne.symm hw0)
      · simp only [negS2_apply]; linarith
    have hzw' : w'.1 2 ^ 2 < u'.1 2 ^ 2 := by
      have h1 : u'.1 2 ^ 2 = u.1 2 ^ 2 := by
        dsimp only [u']; split_ifs <;> simp [negS2_apply]
      have h2 : w'.1 2 ^ 2 = w.1 2 ^ 2 := by
        dsimp only [w']; split_ifs <;> simp [negS2_apply]
      rw [h1, h2]; exact hzw
    rw [← hu'_val, ← hw'_val]
    by_cases hp0 : u'.1 0 = 0 ∧ u'.1 1 = 0
    · have hu2 : u'.1 2 = 1 := by
        have hsq := coords_sq_sum u'
        rw [hp0.1, hp0.2] at hsq; nlinarith
      have hue2 : u' = e2 := S2_ext hp0.1 hp0.2 hu2
      rw [hue2, descentFn_e2, he2]
      linarith [descentFn_le hf w']
    · set p : ℝ × ℝ := (u'.1 0 / u'.1 2, u'.1 1 / u'.1 2)
      set q : ℝ × ℝ := (w'.1 0 / w'.1 2, w'.1 1 / w'.1 2)
      have hp_sq : p.1 ^ 2 + p.2 ^ 2 = (1 - u'.1 2 ^ 2) / u'.1 2 ^ 2 := by
        have hsq := coords_sq_sum u'
        simp only [p]; field_simp [hu'_pos.ne']; linarith
      have hq_sq : q.1 ^ 2 + q.2 ^ 2 = (1 - w'.1 2 ^ 2) / w'.1 2 ^ 2 := by
        have hsq := coords_sq_sum w'
        simp only [q]; field_simp [hw'_pos.ne']; linarith
      have hp_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
        have h0 : 0 < u'.1 0 ^ 2 + u'.1 1 ^ 2 := by
          rcases not_and_or.mp hp0 with h0 | h1
          · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u'.1 1)]
          · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u'.1 0)]
        rw [hp_sq]
        exact div_pos (by linarith [coords_sq_sum u']) (sq_pos_of_pos hu'_pos)
      have hlt_sq : p.1 ^ 2 + p.2 ^ 2 < q.1 ^ 2 + q.2 ^ 2 := by
        rw [hp_sq, hq_sq, div_lt_div_iff₀ (sq_pos_of_pos hu'_pos) (sq_pos_of_pos hw'_pos)]
        nlinarith
      have hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := hp_pos.trans hlt_sq
      have hratio_lt : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) < 1 := by
        rw [div_lt_one (Real.sqrt_pos.mpr hq_pos)]
        exact Real.sqrt_lt_sqrt hp_pos.le hlt_sq
      have hgap : 0 < 1 - Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) :=
        sub_pos.mpr hratio_lt
      obtain ⟨M, hM⟩ := exists_nat_gt
        (Real.pi ^ 2 / (2 * (1 - Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2))))
      let N := max 3 M
      have hN3 : 3 ≤ N := le_max_left 3 M
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hNM : (M : ℝ) ≤ N := by exact_mod_cast le_max_right 3 M
      have hbound : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤
          1 - Real.pi ^ 2 / (2 * (N : ℝ)) := by
        have h1 : Real.pi ^ 2 / (2 * (N : ℝ)) <
            1 - Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ (by positivity)] at hM
          nlinarith
        linarith
      have hsp := descentFn_gnomonic_spiral hf p q hp_pos hq_pos N hN3 hbound
      rw [gnomInv_gnomProj hu'_pos, gnomInv_gnomProj hw'_pos, he2, mul_zero, add_zero] at hsp
      exact hsp

/-! ### Step 5: Halving Iteration and Minimum Attainment -/

private lemma descentFn_halving_step {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    {w : S2} (hw0 : 0 < w.1 2 ^ 2) (hw3 : w.1 2 ^ 2 ≤ 1 / 3) :
    ∃ v : S2, v.1 2 ^ 2 = 3 * w.1 2 ^ 2 ∧
      descentFn f W w ≤ descentFn f W v / 2 + 65 * f e2 := by
  have hdh := descentFn_isRealFrameFunction hf
  let w' : S2 := if 0 ≤ w.1 2 then w else negS2 w
  have hw'_val : descentFn f W w' = descentFn f W w := by
    dsimp only [w']; split_ifs with h
    · rfl
    · exact hdh.neg w
  have hw'_pos : 0 < w'.1 2 := by
    dsimp only [w']; split_ifs with h
    · exact lt_of_le_of_ne h (fun h0 ↦ by rw [← h0] at hw0; norm_num at hw0)
    · simp only [negS2_apply]; linarith
  have hw'_sq : w'.1 2 ^ 2 = w.1 2 ^ 2 := by
    dsimp only [w']; split_ifs <;> simp [negS2_apply]
  set s := w.1 2 ^ 2
  set s' := (3 / 2 : ℝ) * s
  have hs'_pos : 0 < s' := by positivity
  have h12s' : 0 ≤ 1 - 2 * s' := by simp only [s']; linarith
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hv₁, hv₂, hv₃⟩ :=
    exists_ortho_triple_of_z (Real.sqrt s') (Real.sqrt s') (Real.sqrt (1 - 2 * s')) (by
      rw [Real.sq_sqrt hs'_pos.le, Real.sq_sqrt h12s']; ring)
  have hv₁_pos : 0 < v₁.1 2 := by rw [hv₁]; exact Real.sqrt_pos.mpr hs'_pos
  have hv₂_pos : 0 < v₂.1 2 := by rw [hv₂]; exact Real.sqrt_pos.mpr hs'_pos
  have hratio : (3 / 2 : ℝ) * ((1 - s') / s') ≤ (1 - s) / s := by
    have hsne : s ≠ 0 := hw0.ne'
    have hs'ne : s' ≠ 0 := hs'_pos.ne'
    rw [show (3 / 2 : ℝ) * ((1 - s') / s') = (1 - s') / s by
      simp only [s']; field_simp [hsne]]
    exact div_le_div_of_nonneg_right (by simp only [s']; linarith) hw0.le
  have hr1 : (3 / 2 : ℝ) * ((1 - v₁.1 2 ^ 2) / v₁.1 2 ^ 2) ≤
      (1 - w'.1 2 ^ 2) / w'.1 2 ^ 2 := by
    rw [hv₁, Real.sq_sqrt hs'_pos.le, hw'_sq]; exact hratio
  have hr2 : (3 / 2 : ℝ) * ((1 - v₂.1 2 ^ 2) / v₂.1 2 ^ 2) ≤
      (1 - w'.1 2 ^ 2) / w'.1 2 ^ 2 := by
    rw [hv₂, Real.sq_sqrt hs'_pos.le, hw'_sq]; exact hratio
  have hb1 := descentFn_le_add_64 hf hv₁_pos hw'_pos hr1
  have hb2 := descentFn_le_add_64 hf hv₂_pos hw'_pos hr2
  have hsum := hdh.sum_eq h12 h13 h23
  have hstar := descentFn_add_star hf v₃
  refine ⟨uStar v₃, ?_, ?_⟩
  · rw [uStar_z_sq, hv₃, Real.sq_sqrt h12s']
    simp only [s', s]
    ring
  · linarith [hw'_val]

private lemma descentFn_le_of_z_sq_le_pow {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (m : ℕ) : ∀ w : S2, w.1 2 ^ 2 ≤ (3 : ℝ)⁻¹ ^ m →
      descentFn f W w ≤ (W + f e2) / 2 ^ m + 130 * f e2 := by
  induction m with
  | zero =>
    intro w _
    simp only [pow_zero, div_one]
    linarith [descentFn_le hf w, hf.nonneg e2]
  | succ k ih =>
    intro w hw
    by_cases hw0 : w.1 2 = 0
    · rw [descentFn_eq_of_z_zero hf hw0]
      have hW : 0 ≤ W + f e2 := by linarith [hf.weight_nonneg, hf.nonneg e2]
      have hdiv : 0 ≤ (W + f e2) / 2 ^ (k + 1) := by positivity
      linarith [hf.nonneg e2]
    · have hw_pos : 0 < w.1 2 ^ 2 := sq_pos_of_ne_zero hw0
      have hpow_le : (3 : ℝ)⁻¹ ^ (k + 1) ≤ 1 / 3 := by
        rw [pow_succ']
        have h1 : (3 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      obtain ⟨v, hv_sq, hstep⟩ := descentFn_halving_step hf hw_pos (hw.trans hpow_le)
      have hv_bound : v.1 2 ^ 2 ≤ (3 : ℝ)⁻¹ ^ k := by
        rw [hv_sq]
        have : 3 * (3 : ℝ)⁻¹ ^ (k + 1) = (3 : ℝ)⁻¹ ^ k := by
          rw [pow_succ']; ring
        nlinarith
      have hih := ih v hv_bound
      rw [pow_succ, ← div_div]
      linarith

private lemma le_of_one_sub_z_sq_le_pow {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (m : ℕ) {u : S2} (hu : 1 - u.1 2 ^ 2 ≤ (3 : ℝ)⁻¹ ^ m) :
    f u ≤ (W + f e2) / 2 ^ m + 130 * f e2 := by
  have h1 := le_descentFn_star hf u
  have h2 := descentFn_le_of_z_sq_le_pow hf m (uStar u) (by rw [uStar_z_sq]; exact hu)
  linarith

private lemma le_of_one_sub_inner_sq_le_pow {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (m : ℕ) (p u : S2) (h : 1 - ⟪u.1, p.1⟫_ℝ ^ 2 ≤ (3 : ℝ)⁻¹ ^ m) :
    f u ≤ (W + f p) / 2 ^ m + 130 * f p := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_e2_eq p
  let g : S2 → ℝ := fun v ↦ f ⟨U v.1, mem_sphere_zero_iff_norm.mpr
    (by rw [U.norm_map, mem_sphere_zero_iff_norm.mp v.2])⟩
  have hg : IsRealFrameFunction g W := hf.comp_linearIsometryEquiv U
  let u' : S2 := ⟨U.symm u.1, mem_sphere_zero_iff_norm.mpr
    (by rw [U.symm.norm_map, mem_sphere_zero_iff_norm.mp u.2])⟩
  have hge2 : g e2 = f p := by
    simp only [g]
    congr 1
    exact Subtype.ext hU
  have hgu' : g u' = f u := by
    simp only [g, u']
    congr 1
    exact Subtype.ext (U.apply_symm_apply u.1)
  have hu'2 : u'.1 2 = ⟪u.1, p.1⟫_ℝ := by
    have he2_inner : ⟪u'.1, e2.1⟫_ℝ = u'.1 2 := by
      rw [inner_eq_coords]; simp only [e2, mkS2_zero, mkS2_one, mkS2_two]; ring
    rw [← he2_inner, ← hU, ← U.inner_map_map]
    simp only [u', LinearIsometryEquiv.apply_symm_apply]
  have hres := le_of_one_sub_z_sq_le_pow hg m (u := u') (by rw [hu'2]; exact h)
  rw [hgu', hge2] at hres
  exact hres

/-- Every nonnegative real frame function on `S²` attains its global minimum. -/
theorem IsRealFrameFunction.exists_isMinOn
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W) :
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsMinOn f Set.univ p := by
  set μ := sInf (Set.range f)
  have hne : (Set.range f).Nonempty := ⟨f e2, e2, rfl⟩
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨u, rfl⟩; exact hf.nonneg u⟩
  have hμ_le : ∀ u : S2, μ ≤ f u := fun u ↦ csInf_le hbdd ⟨u, rfl⟩
  let f₀ : S2 → ℝ := fun u ↦ f u - μ
  have hf₀ : IsRealFrameFunction f₀ (W - 3 * μ) := hf.sub_const hμ_le
  have hex : ∀ n : ℕ, ∃ p : S2, f₀ p < ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hlt : μ < μ + ((n : ℝ) + 1)⁻¹ := by
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    obtain ⟨y, ⟨p, rfl⟩, hy⟩ := (csInf_lt_iff hbdd hne).mp hlt
    exact ⟨p, by simp only [f₀]; linarith⟩
  choose p hp using hex
  have hcomp : IsCompact (Set.univ : Set S2) := isCompact_univ
  obtain ⟨p₀, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun n ↦ Set.mem_univ (p n))
  have hf₀_lim : Tendsto (fun k ↦ f₀ (p (φ k))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact h1.comp hφ_mono.tendsto_atTop
    exact squeeze_zero (fun k ↦ hf₀.nonneg _) (fun k ↦ (hp (φ k)).le) hinv
  have hbound_m : ∀ m : ℕ, f₀ p₀ ≤ (W - 3 * μ) / 2 ^ m := by
    intro m
    have hinner_lim : Tendsto (fun k ↦ 1 - ⟪p₀.1, (p (φ k)).1⟫_ℝ ^ 2) atTop (𝓝 0) := by
      have hcont : Continuous (fun q : S2 ↦ 1 - ⟪p₀.1, q.1⟫_ℝ ^ 2) := by
        fun_prop
      have h0 := hcont.continuousAt.tendsto.comp hφ_lim
      have hval : 1 - ⟪p₀.1, p₀.1⟫_ℝ ^ 2 = 0 := by
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p₀.2]; ring
      simpa [Function.comp_def, hval] using h0
    have hev : ∀ᶠ k in atTop, 1 - ⟪p₀.1, (p (φ k)).1⟫_ℝ ^ 2 ≤ (3 : ℝ)⁻¹ ^ m := by
      have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ m := by positivity
      exact (hinner_lim.eventually (gt_mem_nhds hpos)).mono fun k hk ↦ hk.le
    have hle_ev : ∀ᶠ k in atTop,
        f₀ p₀ ≤ (W - 3 * μ + f₀ (p (φ k))) / 2 ^ m + 130 * f₀ (p (φ k)) :=
      hev.mono fun k hk ↦ le_of_one_sub_inner_sq_le_pow hf₀ m (p (φ k)) p₀ hk
    have hrhs_lim :
        Tendsto (fun k ↦ (W - 3 * μ + f₀ (p (φ k))) / 2 ^ m + 130 * f₀ (p (φ k)))
          atTop (𝓝 ((W - 3 * μ) / 2 ^ m)) := by
      have h1 := ((tendsto_const_nhds (x := W - 3 * μ).add hf₀_lim).div_const (2 ^ m : ℝ)).add
        (tendsto_const_nhds (x := (130 : ℝ)).mul hf₀_lim)
      simpa using h1
    exact ge_of_tendsto hrhs_lim hle_ev
  have hf₀_p0_le : f₀ p₀ ≤ 0 := by
    have hlim : Tendsto (fun m : ℕ ↦ (W - 3 * μ) / 2 ^ m) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul : Tendsto (fun m : ℕ ↦ (W - 3 * μ) * ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hpow
      refine hmul.congr fun m ↦ ?_
      rw [inv_pow, div_eq_mul_inv]
    exact ge_of_tendsto' hlim hbound_m
  refine ⟨p₀, fun u _ ↦ ?_⟩
  have hf₀_p0 : f p₀ ≤ μ := by simp only [f₀] at hf₀_p0_le; linarith
  exact hf₀_p0.trans (hμ_le u)


/-! ### Public API for the Gnomonic Descent Function -/

private lemma eq_e2_of_z_eq_one {p : S2} (hp : p.1 2 = 1) : p = e2 := by
  have hsq := coords_sq_sum p
  rw [hp] at hsq
  have h0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
  have h1 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
  exact S2_ext h0 h1 hp

/-- The gnomonic descent function associated to a frame function `f` of weight `W` about the
north pole `e₂ = (0, 0, 1)`, defined by `u ↦ W + f e₂ - f u - f (rot90 u)`. -/
def frameDescent (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (W : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  descentFn f W u

/-- Explicit coordinate unfolding of `PaperLib.VonNeumannAlgebra.frameDescent`. -/
theorem frameDescent_def (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (W : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p.1 2 = 1)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hq0 : q.1 0 = -u.1 1) (hq1 : q.1 1 = u.1 0) (hq2 : q.1 2 = u.1 2) :
    frameDescent f W u = W + f p - f u - f q := by
  have hp_eq : p = e2 := eq_e2_of_z_eq_one hp
  have hq_eq : q = rot90 u := S2_ext hq0 hq1 hq2
  rw [hp_eq, hq_eq]
  rfl

/-- `frameDescent f W` is again a nonnegative real frame function of weight `W + 3 * f p`
where `p = (0, 0, 1)` is the north pole. -/
theorem frameDescent_isRealFrameFunction
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p.1 2 = 1) :
    IsRealFrameFunction (frameDescent f W) (W + 3 * f p) := by
  rw [eq_e2_of_z_eq_one hp]
  exact descentFn_isRealFrameFunction hf

/-- Upper bound `frameDescent f W u ≤ W + f p` at every `u ∈ S²`. -/
theorem frameDescent_le
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p.1 2 = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    frameDescent f W u ≤ W + f p := by
  rw [eq_e2_of_z_eq_one hp]
  exact descentFn_le hf u

/-- Value of `frameDescent f W` at the north pole `p = (0, 0, 1)`. -/
theorem frameDescent_of_z_eq_one
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p.1 2 = 1) :
    frameDescent f W p = W - f p := by
  rw [eq_e2_of_z_eq_one hp]
  exact descentFn_e2

/-- Value of `frameDescent f W` on the equator `v₂ = 0`. -/
theorem frameDescent_eq_of_z_zero
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p.1 2 = 1)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv : v.1 2 = 0) :
    frameDescent f W v = 2 * f p := by
  rw [eq_e2_of_z_eq_one hp]
  exact descentFn_eq_of_z_zero hf hv

/-- Meridional complementarity for `frameDescent`: every `u ∈ S²` has a partner `v ∈ S²` with
`v₂² = 1 - u₂²` and `frameDescent f W u + frameDescent f W v = W + f p`. -/
theorem exists_frameDescent_add_eq
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p.1 2 = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      v.1 2 ^ 2 = 1 - u.1 2 ^ 2 ∧
      frameDescent f W u + frameDescent f W v = W + f p := by
  rw [eq_e2_of_z_eq_one hp]
  exact ⟨uStar u, uStar_z_sq u, descentFn_add_star hf u⟩

/-- Nonnegativity bound `f u + frameDescent f W u ≤ W + f p` at every `u ∈ S²`. -/
theorem add_frameDescent_le
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p.1 2 = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    f u + frameDescent f W u ≤ W + f p := by
  rw [eq_e2_of_z_eq_one hp]
  change f u + descentFn f W u ≤ W + f e2
  unfold descentFn
  linarith [hf.nonneg (rot90 u)]

/-- When a nonnegative real frame function `f` vanishes at the north pole `p = (0, 0, 1)`,
its gnomonic descent function `frameDescent f W` is monotone in `u₂²`. -/
theorem frameDescent_mono_of_eq_zero
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p.1 2 = 1) (hp0 : f p = 0)
    {u w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hzw : w.1 2 ^ 2 < u.1 2 ^ 2) :
    frameDescent f W w ≤ frameDescent f W u := by
  rw [eq_e2_of_z_eq_one hp] at hp0
  exact descentFn_mono_of_zero hf hp0 hzw

end PaperLib.VonNeumannAlgebra
