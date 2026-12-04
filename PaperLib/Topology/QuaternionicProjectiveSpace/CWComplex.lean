module

public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.QuaternionicProjectiveSpace.Basic

import TauCeti.Data.Fin.Basic

/-!
# The CW Structure on Quaternionic Projective Space

Quaternionic projective space `HPⁿ` (`TauCeti.QuaternionicProjectiveSpace`), defined as the
quotient of the unit sphere `S⁴ⁿ⁺³ ⊆ ℍⁿ⁺¹` (`PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)`) by the right
multiplication action of the unit quaternions `S³ ⊆ ℍ`, carries a classical finite CW structure
with exactly one cell in each dimension `0, 4, 8, …, 4n` and no cells in other dimensions
(`TauCeti.QuaternionicProjectiveSpace.cwComplex`).

Writing `HPⁱ ⊆ HPⁿ` for the classes of unit vectors whose coordinates strictly above `i` vanish,
the open `4i`-cell `HPⁱ \ HPⁱ⁻¹` (`TauCeti.QuaternionicProjectiveSpace.openCell`) consists of the
classes `[y]` of unit vectors with `yᵢ ≠ 0` and `yⱼ = 0` for all `j > i`. Its characteristic map
(`TauCeti.QuaternionicProjectiveSpace.cellMap`) transports the closed sup-norm unit ball of
`Fin (4i) → ℝ` onto the closed Euclidean unit ball of `ℍⁱ` via the gauge-rescaled radial
homeomorphism `ContinuousLinearEquiv.unitBallHomeomorph` associated to the real coordinate
equivalence `TauCeti.quaternionPiLpRealCoords`, lifts each vector `v ∈ D⁴ⁱ ⊆ ℍⁱ` to the hemisphere
unit vector `(v, √(1 - ‖v‖²), 0, …, 0) ∈ S⁴ⁿ⁺³`
(`TauCeti.QuaternionicProjectiveSpace.hemispherePoint`), and projects to `HPⁿ`.

Every class `[y]` in the open `4i`-cell admits a unique representative on `S⁴ⁿ⁺³` whose `i`-th
coordinate is real and positive, obtained by multiplying `y` on the right by the unit quaternion
`‖yᵢ‖ • yᵢ⁻¹`. Thus `cellMap` restricts to a homeomorphism from the open ball `ball 0 1` onto
`openCell n i`, while mapping the boundary sphere `sphere 0 1` into the union of lower-dimensional
open cells `openCell n i'` (`i' < i`).

## Main declarations

- `TauCeti.quaternionPiLpRealCoords`: continuous `ℝ`-linear equivalence
  `(PiLp 2 fun _ : Fin i ↦ ℍ) ≃L[ℝ] (Fin m → ℝ)` for `4 * i = m`, with `_def`,
  `quaternionPiLpRealCoords_apply`, and `quaternionPiLpRealCoords_symm_apply`.
- `TauCeti.QuaternionicProjectiveSpace.hemispherePoint`: hemisphere lift from `ℍᵏ` to `ℍⁿ⁺¹`, with
  `hemispherePoint_def`, `hemispherePoint_apply_of_lt`, `hemispherePoint_apply_of_eq`,
  `hemispherePoint_apply_of_gt`, `continuous_hemispherePoint`, and `norm_hemispherePoint`.
- `TauCeti.QuaternionicProjectiveSpace.openCell`: the open `4i`-cell `HPⁱ \ HPⁱ⁻¹`, with
  `openCell_def`, `mk_mem_openCell_iff`, `disjoint_openCell`, `exists_lt_mk_mem_openCell`,
  `iUnion_openCell`, `openCell_zero`, and `nonempty_openCell`.
- `TauCeti.QuaternionicProjectiveSpace.cellMap`: the characteristic partial equivalence of the
  `4i`-cell, with `cellMap_source`, `cellMap_target`, `cellMap_apply`, `cellMap_symm_mk`,
  `image_cellMap_ball`, `continuousOn_cellMap`, `continuousOn_cellMap_symm`, and
  `exists_lt_cellMap_mem_openCell`.
- `TauCeti.QuaternionicProjectiveSpace.cwComplex`: the classical CW structure on
  `(Set.univ : Set (QuaternionicProjectiveSpace n))`, together with `map_cwComplex`,
  `finite_cwComplex`, `nat_card_cell_cwComplex`, and `finiteCWType`.
-/

public section

noncomputable section

open Metric MulOpposite Set Topology Topology.RelCWComplex
open scoped ENNReal Quaternion RightActions

namespace TauCeti

/-- Real coordinates of the quaternionic `L²` space `PiLp 2 (fun _ : Fin i ↦ ℍ)` as a continuous
`ℝ`-linear equivalence onto `Fin m → ℝ` when `4 * i = m`, induced by the standard real basis
`Quaternion.orthonormalBasisOneIJK` on each quaternionic coordinate along
`finProdFinEquiv.trans (finCongr hm)`. -/
def quaternionPiLpRealCoords {i m : ℕ} (hm : 4 * i = m) :
    (PiLp 2 fun _ : Fin i ↦ ℍ) ≃L[ℝ] (Fin m → ℝ) :=
  ((Quaternion.orthonormalBasisOneIJK.toBasis.smulTower (PiLp.basisFun 2 ℍ (Fin i))).reindex
    (finProdFinEquiv.trans (finCongr hm))).equivFun.toContinuousLinearEquiv

/-- Unfolding formula for `quaternionPiLpRealCoords`. -/
theorem quaternionPiLpRealCoords_def {i m : ℕ} (hm : 4 * i = m) :
    quaternionPiLpRealCoords hm =
      ((Quaternion.orthonormalBasisOneIJK.toBasis.smulTower (PiLp.basisFun 2 ℍ (Fin i))).reindex
        (finProdFinEquiv.trans (finCongr hm))).equivFun.toContinuousLinearEquiv := by
  rfl

/-- Evaluating `quaternionPiLpRealCoords hm v` at `Fin.cast hm (finProdFinEquiv (a, j))` extracts
the `a`-th real component (`1, i, j, k`) of `v j`. -/
@[simp, grind =]
theorem quaternionPiLpRealCoords_apply {i m : ℕ} (hm : 4 * i = m)
    (v : PiLp 2 fun _ : Fin i ↦ ℍ) (a : Fin 4) (j : Fin i) :
    quaternionPiLpRealCoords hm v (Fin.cast hm (finProdFinEquiv (a, j))) =
      Quaternion.orthonormalBasisOneIJK.repr (v j) a := by
  simp [quaternionPiLpRealCoords, Module.Basis.smulTower_repr]

/-- The inverse of `quaternionPiLpRealCoords hm` reconstructs the `j`-th quaternion coordinate from
its four real components along `finProdFinEquiv (a, j)`. -/
@[simp, grind =]
theorem quaternionPiLpRealCoords_symm_apply {i m : ℕ} (hm : 4 * i = m)
    (x : Fin m → ℝ) (j : Fin i) :
    (quaternionPiLpRealCoords hm).symm x j =
      Quaternion.orthonormalBasisOneIJK.repr.symm
        (WithLp.toLp 2 fun a : Fin 4 ↦ x (Fin.cast hm (finProdFinEquiv (a, j)))) := by
  apply Quaternion.orthonormalBasisOneIJK.repr.injective
  ext a
  have h := quaternionPiLpRealCoords_apply hm ((quaternionPiLpRealCoords hm).symm x) a j
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply, ← h]

namespace QuaternionicProjectiveSpace

section Cells

variable {n : ℕ}

variable (n) in
/-- The hemisphere lift in `ℍⁿ⁺¹` over a vector `v ∈ ℍᵏ`: coordinates strictly below `k` agree
with `v`, coordinate `k` is the nonnegative real quaternion `(√(1 - ‖v‖²) : ℝ)`, and coordinates
strictly above `k` vanish. When `k ≤ n` and `‖v‖ ≤ 1`, this vector has unit norm
(`norm_hemispherePoint`). -/
def hemispherePoint {k : ℕ} (v : PiLp 2 fun _ : Fin k ↦ ℍ) : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ :=
  WithLp.toLp 2 fun j : Fin (n + 1) ↦
    if h : (j : ℕ) < k then v ⟨j, h⟩
    else if (j : ℕ) = k then ((Real.sqrt (1 - ‖v‖ ^ 2) : ℝ) : ℍ)
    else 0

/-- Unfolding formula for `hemispherePoint`. -/
theorem hemispherePoint_def (n : ℕ) {k : ℕ} (v : PiLp 2 fun _ : Fin k ↦ ℍ) :
    hemispherePoint n v = WithLp.toLp 2 fun j : Fin (n + 1) ↦
      if h : (j : ℕ) < k then v ⟨j, h⟩
      else if (j : ℕ) = k then ((Real.sqrt (1 - ‖v‖ ^ 2) : ℝ) : ℍ)
      else 0 := by
  rfl

/-- Below index `k`, the coordinates of `hemispherePoint n v` agree with `v`. -/
@[simp, grind =]
theorem hemispherePoint_apply_of_lt {k : ℕ} (v : PiLp 2 fun _ : Fin k ↦ ℍ) {j : Fin (n + 1)}
    (hj : (j : ℕ) < k) : hemispherePoint n v j = v ⟨j, hj⟩ := by
  simp [hemispherePoint, hj]

/-- At index `k`, the coordinate of `hemispherePoint n v` is `(√(1 - ‖v‖²) : ℝ)`. -/
theorem hemispherePoint_apply_of_eq {k : ℕ} (v : PiLp 2 fun _ : Fin k ↦ ℍ) {j : Fin (n + 1)}
    (hj : (j : ℕ) = k) :
    hemispherePoint n v j = ((Real.sqrt (1 - ‖v‖ ^ 2) : ℝ) : ℍ) := by
  simp [hemispherePoint, hj]

/-- Above index `k`, the coordinates of `hemispherePoint n v` vanish. -/
@[simp, grind =]
theorem hemispherePoint_apply_of_gt {k : ℕ} (v : PiLp 2 fun _ : Fin k ↦ ℍ) {j : Fin (n + 1)}
    (hj : k < (j : ℕ)) : hemispherePoint n v j = 0 := by
  simp [hemispherePoint, hj.not_gt, hj.ne']

/-- The hemisphere lift `hemispherePoint n` is continuous. -/
theorem continuous_hemispherePoint {k : ℕ} :
    Continuous (hemispherePoint n : (PiLp 2 fun _ : Fin k ↦ ℍ) → _) := by
  refine (PiLp.continuous_toLp _ _).comp <| continuous_pi fun j ↦ ?_
  split_ifs with h1 h2
  · exact PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℍ) ⟨j, h1⟩
  · exact Quaternion.continuous_coe.comp (by fun_prop)
  · exact continuous_const

/-- For `k ≤ n`, `hemispherePoint n` maps the closed unit ball of `ℍᵏ` into the unit sphere of
`ℍⁿ⁺¹`. -/
theorem norm_hemispherePoint {k : ℕ} {v : PiLp 2 fun _ : Fin k ↦ ℍ} (hk : k ≤ n)
    (hv : ‖v‖ ≤ 1) : ‖hemispherePoint n v‖ = 1 := by
  have hsq : ‖hemispherePoint n v‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_eq_sum_castLE_add ⟨k, by omega⟩ _
      fun j hj ↦ by rw [hemispherePoint_apply_of_gt v hj, norm_zero, sq, zero_mul],
      hemispherePoint_apply_of_eq v rfl, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by nlinarith [norm_nonneg v] : 0 ≤ 1 - ‖v‖ ^ 2)]
    have hc (j : Fin k) : hemispherePoint n v (Fin.castLE (by omega) j) = v j := by
      simp [hemispherePoint]
    simp only [hc, ← PiLp.norm_sq_eq_of_L2 _ v]
    ring
  nlinarith [norm_nonneg (hemispherePoint n v)]

/-- Truncation onto the first `i` quaternionic coordinates of `ℍⁿ⁺¹`. -/
private def truncate (i : Fin (n + 1)) (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    PiLp 2 fun _ : Fin i ↦ ℍ :=
  WithLp.toLp 2 fun j : Fin i ↦ y (Fin.castLE i.is_lt.le j)

private theorem continuous_truncate (i : Fin (n + 1)) : Continuous (truncate (n := n) i) :=
  (PiLp.continuous_toLp _ _).comp <| continuous_pi fun _ ↦ PiLp.continuous_apply _ _ _

private theorem truncate_op_smul (i : Fin (n + 1)) (q : ℍ)
    (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    truncate i (y <• q) = truncate i y <• q :=
  PiLp.ext fun j ↦ by simp [truncate]

private theorem truncate_hemispherePoint (i : Fin (n + 1)) (v : PiLp 2 fun _ : Fin i ↦ ℍ) :
    truncate i (hemispherePoint n v) = v :=
  PiLp.ext fun j ↦ by simp [truncate]

private theorem norm_truncate_sq_add_sq {i : Fin (n + 1)} {y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ}
    (hy : ∀ j : Fin (n + 1), i < j → y j = 0) :
    ‖truncate i y‖ ^ 2 + ‖y i‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_eq_sum_castLE_add i _ fun j hj ↦ by rw [hy j hj, norm_zero, sq, zero_mul]]
  simp [truncate]

/-- The unit right-phase factor `‖a‖ • a⁻¹` rotating a nonzero quaternion `a` onto the positive
real axis under right multiplication (`mul_rightPhase`). -/
private def rightPhase (a : ℍ) : ℍ :=
  (‖a‖ : ℝ) • a⁻¹

private theorem mul_rightPhase {a : ℍ} (ha : a ≠ 0) :
    a * rightPhase a = ((‖a‖ : ℝ) : ℍ) := by
  rw [rightPhase, Algebra.mul_smul_comm, mul_inv_cancel₀ ha, ← Quaternion.coe_mul_eq_smul, mul_one]

private theorem norm_rightPhase {a : ℍ} (ha : a ≠ 0) : ‖rightPhase a‖ = 1 := by
  rw [rightPhase, norm_smul, Real.norm_eq_abs, abs_norm, norm_inv,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 ha)]

private theorem mul_rightPhase_mul {q : ℍ} (hq : ‖q‖ = 1) (a : ℍ) :
    q * rightPhase (a * q) = rightPhase a := by
  have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (by rw [hq]; exact one_ne_zero)
  rw [rightPhase, rightPhase, norm_mul, hq, mul_one, mul_inv_rev, Algebra.mul_smul_comm,
    mul_inv_cancel_left₀ hq0]

private theorem rightPhase_coe_of_pos {r : ℝ} (hr : 0 < r) : rightPhase (r : ℍ) = 1 := by
  have hr0 : (r : ℍ) ≠ 0 := (Quaternion.coe_inj (y := 0)).not.2 hr.ne'
  apply mul_left_cancel₀ hr0
  rw [mul_rightPhase hr0, mul_one, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos hr]

private theorem continuousAt_rightPhase {a : ℍ} (ha : a ≠ 0) : ContinuousAt rightPhase a :=
  continuous_norm.continuousAt.smul (continuousAt_inv₀ ha)

variable (n) in
/-- The open `4i`-cell of `HPⁿ`: the equivalence classes of unit vectors in `ℍⁿ⁺¹` whose `i`-th
coordinate is nonzero and whose coordinates strictly above `i` vanish. -/
def openCell (i : Fin (n + 1)) : Set (QuaternionicProjectiveSpace n) :=
  mk n '' {y | (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) i ≠ 0 ∧
    ∀ j : Fin (n + 1), i < j → (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j = 0}

/-- Unfolding formula for `openCell`. -/
theorem openCell_def (n : ℕ) (i : Fin (n + 1)) :
    openCell n i = mk n '' {y | (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) i ≠ 0 ∧
      ∀ j : Fin (n + 1), i < j → (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j = 0} := by
  rfl

/-- The projective class of a unit vector `y` belongs to `openCell n i` if and only if `yᵢ ≠ 0`
and `yⱼ = 0` for all `j > i`. -/
@[simp, grind =]
theorem mk_mem_openCell_iff {i : Fin (n + 1)}
    {y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} :
    mk n y ∈ openCell n i ↔ (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) i ≠ 0 ∧
      ∀ j : Fin (n + 1), i < j → (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j = 0 := by
  refine ⟨?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
  rintro ⟨y', hy', h⟩
  obtain ⟨q, rfl⟩ := (mk_eq_mk_iff n y y').1 h.symm
  have hq : (q : ℍ) ≠ 0 := ne_zero_of_mem_unit_sphere q
  simpa [Sphere.coe_op_sphere_smul, hq] using hy'

/-- Distinct open cells of `HPⁿ` are disjoint. -/
theorem disjoint_openCell {i i' : Fin (n + 1)} (h : i ≠ i') :
    Disjoint (openCell n i) (openCell n i') := by
  wlog hlt : i < i' generalizing i i'
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  refine Set.disjoint_left.2 fun p hp hp' ↦ ?_
  obtain ⟨y, rfl⟩ := mk_surjective n p
  exact (mk_mem_openCell_iff.1 hp').1 ((mk_mem_openCell_iff.1 hp).2 i' hlt)

/-- The class of a unit vector whose coordinates from `k` onwards vanish belongs to `openCell n i`
for some `i < k`, namely the index of its last nonzero coordinate. -/
theorem exists_lt_mk_mem_openCell (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) {k : ℕ}
    (hy : ∀ j : Fin (n + 1), k ≤ j → (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j = 0) :
    ∃ i : Fin (n + 1), (i : ℕ) < k ∧ mk n y ∈ openCell n i := by
  classical
  set S := Finset.univ.filter fun j : Fin (n + 1) ↦
    (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j ≠ 0
  have hS : S.Nonempty := by
    by_contra hS
    have h0 : (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) = 0 := PiLp.ext fun j ↦ by
      by_contra hj
      exact hS ⟨j, by simpa [S] using hj⟩
    simpa [h0] using norm_eq_of_mem_sphere y
  have hmem := Finset.mem_filter.1 (S.max'_mem hS)
  refine ⟨S.max' hS, ?_, mk_mem_openCell_iff.2 ⟨hmem.2, fun j hj ↦ ?_⟩⟩
  · by_contra hk
    exact hmem.2 (hy _ (not_lt.1 hk))
  · by_contra hj'
    exact (S.le_max' j (by simpa [S] using hj')).not_gt hj

/-- The open cells `openCell n i` (`0 ≤ i ≤ n`) cover `HPⁿ`. -/
theorem iUnion_openCell : (⋃ i : Fin (n + 1), openCell n i) = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  obtain ⟨y, rfl⟩ := mk_surjective n p
  obtain ⟨i, -, hi⟩ :=
    exists_lt_mk_mem_openCell y (k := n + 1) fun j hj ↦ absurd j.is_lt hj.not_gt
  exact mem_iUnion.2 ⟨i, hi⟩

/-- The `0`-cell `openCell n 0` is the singleton consisting of the basepoint `[e₀]`. -/
theorem openCell_zero :
    openCell n 0 = {mk n ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩} := by
  ext p
  obtain ⟨y, rfl⟩ := mk_surjective n p
  simp only [mk_mem_openCell_iff, mem_singleton_iff, mk_eq_mk_iff]
  constructor
  · rintro ⟨hy0, hy⟩
    have hnorm : ‖y.1 0‖ = 1 := by
      have hsq := norm_truncate_sq_add_sq (i := (0 : Fin (n + 1))) hy
      have htr : truncate (n := n) 0 y.1 = 0 := PiLp.ext fun j ↦ j.elim0
      rw [htr, norm_zero, norm_eq_of_mem_sphere y] at hsq
      nlinarith [norm_nonneg (y.1 0)]
    refine ⟨⟨y.1 0, mem_sphere_zero_iff_norm.2 hnorm⟩, Subtype.ext <| PiLp.ext fun j ↦ ?_⟩
    rcases eq_or_ne j 0 with rfl | hj
    · simp [Sphere.coe_op_sphere_smul]
    · have hpos : (0 : Fin (n + 1)) < j := Fin.pos_iff_ne_zero.2 hj
      have h0 : (WithLp.toLp 2 (Pi.single 0 (1 : ℍ)) : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j = 0 := by
        rw [PiLp.toLp_apply, Pi.single_eq_of_ne hj]
      rw [Sphere.coe_op_sphere_smul, PiLp.smul_apply, h0, smul_zero, hy j hpos]
  · rintro ⟨q, rfl⟩
    have hq : (q : ℍ) ≠ 0 := ne_zero_of_mem_unit_sphere q
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simpa [Sphere.coe_op_sphere_smul] using hq
    · rw [Sphere.coe_op_sphere_smul, PiLp.smul_apply, PiLp.toLp_apply, Pi.single_eq_of_ne hj.ne',
        smul_zero]

/-- Every open `4i`-cell of `HPⁿ` is nonempty, witnessed by the standard basis vector `eᵢ`. -/
theorem nonempty_openCell (i : Fin (n + 1)) : (openCell n i).Nonempty := by
  classical
  refine ⟨mk n ⟨WithLp.toLp 2 (Pi.single i 1), by simp⟩, mk_mem_openCell_iff.2 ⟨?_, fun j hj ↦ ?_⟩⟩
  · simp
  · rw [PiLp.toLp_apply, Pi.single_eq_of_ne hj.ne']

/-- In particular, for `n + 1`, the open `4`-cell `openCell (n + 1) 1` is nonempty. -/
instance instNonemptyOpenCellOne : Nonempty (openCell (n + 1) 1) :=
  (nonempty_openCell (n := n + 1) 1).to_subtype

private def cellChart (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) : Fin m → ℝ :=
  (quaternionPiLpRealCoords hm).unitBallHomeomorph (truncate i y.1 <• rightPhase (y.1 i))

private theorem cellChart_op_smul (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (q : sphere (0 : ℍ) 1) (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    cellChart i hm (y <• q) = cellChart i hm y := by
  have hmul :
      truncate i (y <• q).1 <• rightPhase ((y <• q).1 i) =
        truncate i y.1 <• rightPhase (y.1 i) := by
    rw [Sphere.coe_op_sphere_smul, unop_op, truncate_op_smul, PiLp.smul_apply, op_smul_eq_mul,
      op_smul_op_smul, mul_rightPhase_mul (norm_eq_of_mem_sphere q)]
  rw [cellChart, cellChart, hmul]

private def cellMapInv (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    QuaternionicProjectiveSpace n → (Fin m → ℝ) :=
  QuaternionicProjectiveSpace.lift n (cellChart i hm) (cellChart_op_smul i hm)

private theorem cellMapInv_mk (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    cellMapInv i hm (mk n y) =
      (quaternionPiLpRealCoords hm).unitBallHomeomorph (truncate i y.1 <• rightPhase (y.1 i)) :=
  QuaternionicProjectiveSpace.lift_mk n _ (cellChart_op_smul i hm) y

private def cellSpherePoint (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (x : closedBall (0 : Fin m → ℝ) 1) : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
  ⟨hemispherePoint n ((quaternionPiLpRealCoords hm).unitBallHomeomorph.symm x),
    mem_sphere_zero_iff_norm.2 (norm_hemispherePoint i.is_le
      ((quaternionPiLpRealCoords hm).norm_unitBallHomeomorph_symm_le_one_iff.2
        (mem_closedBall_zero_iff.1 x.2)))⟩

private theorem hemispherePoint_truncate_op_smul_rightPhase {i : Fin (n + 1)}
    {y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} (hyi : y.1 i ≠ 0)
    (hy : ∀ j : Fin (n + 1), i < j → y.1 j = 0) :
    hemispherePoint n (truncate i y.1 <• rightPhase (y.1 i)) =
      y.1 <• rightPhase (y.1 i) := by
  have hnorm := norm_truncate_sq_add_sq hy
  rw [norm_eq_of_mem_sphere y, one_pow] at hnorm
  have hw : ‖truncate i y.1 <• rightPhase (y.1 i)‖ = ‖truncate i y.1‖ := by
    rw [norm_smul, norm_op, norm_rightPhase hyi, one_mul]
  refine PiLp.ext fun j ↦ ?_
  rcases lt_trichotomy (j : ℕ) i with h | h | h
  · rw [hemispherePoint_apply_of_lt _ h]
    simp [truncate, Fin.castLE]
  · have hji : j = i := Fin.ext h
    have hsq : 1 - ‖truncate i y.1‖ ^ 2 = ‖y.1 i‖ ^ 2 := by linarith
    rw [hemispherePoint_apply_of_eq _ h, hw, hji, PiLp.smul_apply, op_smul_eq_mul,
      mul_rightPhase hyi, hsq, Real.sqrt_sq (norm_nonneg _)]
  · rw [hemispherePoint_apply_of_gt _ h, PiLp.smul_apply, hy j (Fin.lt_def.2 h), smul_zero]

/-- The characteristic partial equivalence of the `4i`-cell of `HPⁿ` for `4 * i = m`. On the
closed sup-norm unit ball `closedBall 0 1` of `Fin m → ℝ`, it applies the inverse radial
homeomorphism onto the Euclidean unit disk of `ℍⁱ`, lifts to the upper hemisphere via
`hemispherePoint`, and projects to `HPⁿ` (`cellMap_apply`). Its restriction to `ball 0 1` is a
bijection onto `openCell n i`. -/
def cellMap (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    PartialEquiv (Fin m → ℝ) (QuaternionicProjectiveSpace n) where
  toFun x := by
    classical
    exact if hx : x ∈ closedBall 0 1 then mk n (cellSpherePoint i hm ⟨x, hx⟩)
      else mk n ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩
  invFun := cellMapInv i hm
  source := ball 0 1
  target := openCell n i
  map_source' x hx := by
    classical
    rw [dite_eq_left (ball_subset_closedBall hx), mk_mem_openCell_iff]
    refine ⟨?_, fun j hj ↦ hemispherePoint_apply_of_gt _ hj⟩
    set v := (quaternionPiLpRealCoords hm).unitBallHomeomorph.symm x
    have hv : ‖v‖ < 1 := by simpa [v] using hx
    rw [cellSpherePoint, hemispherePoint_apply_of_eq _ rfl]
    have hpos : 0 < Real.sqrt (1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
    exact (Quaternion.coe_inj (y := 0)).not.2 hpos.ne'
  map_target' p hp := by
    obtain ⟨y, rfl⟩ := mk_surjective n p
    obtain ⟨hyi, hy⟩ := mk_mem_openCell_iff.1 hp
    have hnorm := norm_truncate_sq_add_sq hy
    rw [norm_eq_of_mem_sphere y] at hnorm
    simp only [cellMapInv_mk, mem_ball_zero_iff,
      ContinuousLinearEquiv.norm_unitBallHomeomorph_lt_one_iff, norm_smul, norm_op,
      norm_rightPhase hyi, one_mul]
    nlinarith [norm_nonneg (truncate i y.1), norm_pos_iff.2 hyi]
  left_inv' x hx := by
    classical
    set v := (quaternionPiLpRealCoords hm).unitBallHomeomorph.symm x
    have hv : ‖v‖ < 1 := by simpa [v] using hx
    have hpos : 0 < Real.sqrt (1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
    rw [dite_eq_left (ball_subset_closedBall hx), cellMapInv_mk, cellSpherePoint,
      hemispherePoint_apply_of_eq _ rfl, rightPhase_coe_of_pos hpos, op_one, one_smul,
      truncate_hemispherePoint, Homeomorph.apply_symm_apply]
  right_inv' p hp := by
    classical
    obtain ⟨y, rfl⟩ := mk_surjective n p
    obtain ⟨hyi, hy⟩ := mk_mem_openCell_iff.1 hp
    have hnorm := norm_truncate_sq_add_sq hy
    rw [norm_eq_of_mem_sphere y, one_pow] at hnorm
    have hx : cellMapInv i hm (mk n y) ∈ closedBall 0 1 := by
      rw [cellMapInv_mk, mem_closedBall_zero_iff,
        ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff, norm_smul, norm_op,
        norm_rightPhase hyi, one_mul]
      nlinarith [norm_nonneg (truncate i y.1), norm_nonneg (y.1 i)]
    let q : sphere (0 : ℍ) 1 :=
      ⟨rightPhase (y.1 i), mem_sphere_zero_iff_norm.2 (norm_rightPhase hyi)⟩
    have key : cellSpherePoint i hm ⟨_, hx⟩ = y <• q := Subtype.ext <| by
      simp only [cellSpherePoint, cellMapInv_mk, Homeomorph.symm_apply_apply,
        Sphere.coe_op_sphere_smul, unop_op, q]
      exact hemispherePoint_truncate_op_smul_rightPhase hyi hy
    rw [dite_eq_left hx, key, mk_op_smul]

/-- The source of `cellMap i hm` is the open unit ball `ball 0 1`. -/
@[simp, grind =]
theorem cellMap_source (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    (cellMap (n := n) i hm).source = ball 0 1 := by
  rfl

/-- The target of `cellMap i hm` is `openCell n i`. -/
@[simp, grind =]
theorem cellMap_target (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    (cellMap (n := n) i hm).target = openCell n i := by
  rfl

/-- On the closed unit ball `closedBall 0 1`, `cellMap i hm` evaluates via the inverse radial
homeomorphism of `quaternionPiLpRealCoords hm`, `hemispherePoint`, and the quotient map `mk n`. -/
theorem cellMap_apply (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) {x : Fin m → ℝ}
    (hx : x ∈ closedBall 0 1) :
    cellMap (n := n) i hm x = mk n ⟨hemispherePoint n
      ((quaternionPiLpRealCoords hm).unitBallHomeomorph.symm x),
      mem_sphere_zero_iff_norm.2 (norm_hemispherePoint i.is_le
        ((quaternionPiLpRealCoords hm).norm_unitBallHomeomorph_symm_le_one_iff.2
          (mem_closedBall_zero_iff.1 hx)))⟩ := by
  classical
  exact dite_eq_left (t := fun hx' : x ∈ closedBall 0 1 ↦ mk n (cellSpherePoint i hm ⟨x, hx'⟩))
    (e := fun _ ↦ mk n ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩) hx

/-- The inverse of `cellMap i hm` sends the projective class `mk n y` to the first `i` coordinates
of `y` multiplied on the right by `(‖yᵢ‖ : ℝ) • yᵢ⁻¹`, read in the sup-norm ball via
`unitBallHomeomorph`. -/
theorem cellMap_symm_mk (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    (cellMap (n := n) i hm).symm (mk n y) =
      (quaternionPiLpRealCoords hm).unitBallHomeomorph
        ((WithLp.toLp 2 fun j : Fin i ↦ y.1 (Fin.castLE i.is_lt.le j)) <•
          ((‖y.1 i‖ : ℝ) • (y.1 i)⁻¹)) := by
  exact cellMapInv_mk i hm y

/-- The characteristic map `cellMap i hm` carries `ball 0 1` onto `openCell n i`. -/
theorem image_cellMap_ball (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    cellMap (n := n) i hm '' ball 0 1 = openCell n i :=
  (cellMap (n := n) i hm).image_source_eq_target

/-- The characteristic map `cellMap i hm` is continuous on `closedBall 0 1`. -/
theorem continuousOn_cellMap (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    ContinuousOn (cellMap (n := n) i hm) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (cellSpherePoint (n := n) i hm) := (continuous_hemispherePoint.comp
    ((Homeomorph.continuous _).comp continuous_subtype_val)).subtype_mk _
  exact ((continuous_mk n).comp hc).congr fun x ↦ (cellMap_apply i hm x.2).symm

/-- The inverse of `cellMap i hm` is continuous on `(cellMap i hm).target = openCell n i`. -/
theorem continuousOn_cellMap_symm (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    ContinuousOn (cellMap (n := n) i hm).symm (cellMap (n := n) i hm).target := by
  intro p hp
  obtain ⟨y, rfl⟩ := mk_surjective n p
  have hyi := (mk_mem_openCell_iff.1 hp).1
  have hc : Continuous fun y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦ y.1 i :=
    (PiLp.continuous_apply _ _ _).comp continuous_subtype_val
  refine (continuousAt_lift n (cellChart_op_smul i hm) ?_).continuousWithinAt
  exact (Homeomorph.continuous _).continuousAt.comp
    (((MulOpposite.continuous_op.continuousAt.comp ((continuousAt_rightPhase hyi).comp
      (f := fun y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦ y.1 i) hc.continuousAt)).smul
      ((continuous_truncate i).comp continuous_subtype_val).continuousAt))

/-- On the boundary sphere `sphere 0 1`, `cellMap i hm` lands in lower-dimensional open cells
`openCell n i'` with `i' < i`. -/
theorem exists_lt_cellMap_mem_openCell (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    {x : Fin m → ℝ} (hx : x ∈ sphere 0 1) :
    ∃ i' : Fin (n + 1), i' < i ∧ cellMap (n := n) i hm x ∈ openCell n i' := by
  have hv : ‖(quaternionPiLpRealCoords hm).unitBallHomeomorph.symm x‖ = 1 := by
    simpa using hx
  rw [cellMap_apply i hm (sphere_subset_closedBall hx)]
  refine exists_lt_mk_mem_openCell _ fun j hj ↦ ?_
  rcases hj.eq_or_lt with h | h
  · rw [hemispherePoint_apply_of_eq _ h.symm, hv]
    simp
  · exact hemispherePoint_apply_of_gt _ h

variable (n) in
private abbrev Cell (m : ℕ) : Type := {i : Fin (n + 1) // 4 * (i : ℕ) = m}

private theorem pairwiseDisjoint_cellMap :
    (univ : Set (Σ m, Cell n m)).PairwiseDisjoint
      (fun c ↦ cellMap (n := n) c.2.1 c.2.2 '' ball 0 1) := by
  rintro ⟨m, i, hi⟩ - ⟨m', i', hi'⟩ - hne
  simp only [Function.onFun, image_cellMap_ball]
  refine disjoint_openCell fun h ↦ hne ?_
  subst h hi hi'
  rfl

private theorem mapsTo_cellMap (m : ℕ) (c : Cell n m) :
    MapsTo (cellMap (n := n) c.1 c.2) (sphere 0 1)
      (⋃ (k < m) (c' : Cell n k), cellMap (n := n) c'.1 c'.2 '' closedBall 0 1) := by
  intro x hx
  obtain ⟨i', hi', hx'⟩ := exists_lt_cellMap_mem_openCell _ c.2 hx
  rw [← image_cellMap_ball i' rfl] at hx'
  have hlt : 4 * (i' : ℕ) < m := by
    have := Fin.lt_def.1 hi'
    have := c.2
    omega
  exact mem_iUnion₂.2 ⟨_, hlt, mem_iUnion.2 ⟨⟨i', rfl⟩, image_mono ball_subset_closedBall hx'⟩⟩

variable (n) in
/-- The classical CW structure on `HPⁿ` (`(univ : Set (QuaternionicProjectiveSpace n))`) with one
cell in each dimension `0, 4, 8, …, 4n` and no cells in other dimensions: the characteristic map
of the `4i`-cell is `cellMap i`, identifying `ball 0 1` with `openCell n i = HPⁱ \ HPⁱ⁻¹` and
attaching along `S⁴ⁱ⁻¹ → HPⁱ⁻¹`. -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set (QuaternionicProjectiveSpace n)) :=
  CWComplex.mkFinite _ (Cell n) (fun _ c ↦ cellMap c.1 c.2)
    (Filter.eventually_atTop.2 ⟨4 * n + 1, fun _ hm ↦
      ⟨fun c ↦ absurd c.2 (by have := c.1.is_lt; omega)⟩⟩)
    (fun _ ↦ inferInstance) (fun _ _ ↦ rfl) (fun _ c ↦ continuousOn_cellMap c.1 c.2)
    (fun _ c ↦ continuousOn_cellMap_symm c.1 c.2) pairwiseDisjoint_cellMap mapsTo_cellMap <| by
      refine eq_univ_of_forall fun p ↦ ?_
      obtain ⟨y, rfl⟩ := mk_surjective n p
      obtain ⟨i, -, hi⟩ :=
        exists_lt_mk_mem_openCell y (k := n + 1) fun j hj ↦ absurd j.is_lt hj.not_gt
      rw [← image_cellMap_ball i rfl] at hi
      exact mem_iUnion₂.2 ⟨_, ⟨i, rfl⟩, image_mono ball_subset_closedBall hi⟩

/-- The characteristic map of the `4i`-cell of `cwComplex n` is `cellMap i rfl`. -/
theorem map_cwComplex (i : Fin (n + 1))
    (c : let _ := cwComplex n; cell (univ : Set (QuaternionicProjectiveSpace n)) (4 * (i : ℕ))) :
    let _ := cwComplex n
    map (C := univ) (4 * (i : ℕ)) c = cellMap i rfl := by
  change Cell n (4 * (i : ℕ)) at c
  obtain ⟨i', hi'⟩ := c
  obtain rfl : i' = i := Fin.ext (by omega)
  rfl

/-- The classical CW structure `cwComplex n` on `HPⁿ` is finite. -/
theorem finite_cwComplex :
    let _ := cwComplex n
    RelCWComplex.Finite (univ : Set (QuaternionicProjectiveSpace n)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- The CW structure `cwComplex n` on `HPⁿ` has one cell in each dimension `m ≤ 4n` divisible by
`4`, and zero cells in all other dimensions. -/
theorem nat_card_cell_cwComplex (m : ℕ) :
    let _ := cwComplex n
    Nat.card (cell (univ : Set (QuaternionicProjectiveSpace n)) m) =
      if 4 ∣ m ∧ m ≤ 4 * n then 1 else 0 := by
  change Nat.card (Cell n m) = _
  split_ifs with h
  · obtain ⟨⟨k, rfl⟩, hk⟩ := h
    exact Nat.card_eq_one_iff_exists.2 ⟨⟨⟨k, by omega⟩, by simp⟩,
      fun c ↦ Subtype.ext (Fin.ext (by have := c.2; simp; omega))⟩
  · have : IsEmpty (Cell n m) := ⟨fun c ↦ h ⟨⟨c.1, c.2.symm⟩, by
      have := c.1.is_lt; have := c.2; omega⟩⟩
    exact Nat.card_of_isEmpty

/-- Quaternionic projective space `HPⁿ` has finite CW type. -/
instance finiteCWType : FiniteCWType (QuaternionicProjectiveSpace n) :=
  let _ := cwComplex n
  have := finite_cwComplex (n := n)
  (Homeomorph.Set.univ _).symm.finiteCWType

end Cells

end QuaternionicProjectiveSpace

end TauCeti

end
