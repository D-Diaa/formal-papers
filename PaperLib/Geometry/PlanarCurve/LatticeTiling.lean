module

public import PaperLib.Geometry.PlanarCurve.ConvexArcInjectivity
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Lattice Tilings and Sharp Curve-Tile Intersection Bounds

Affine planar lattice tilings and sharp curve-tile intersection bounds for `n`-convex curves in
`EuclideanSpace ℝ (Fin 2)` on top of `PaperLib.Geometry.PlanarCurve.ConvexArcInjectivity`:

1. **Half-open unit square and affine lattice tiles**: `Geometry.unitHalfOpenSquare`,
   `Geometry.latticeTile`, `Geometry.latticeTileSet`, and `Geometry.latticeTileIntersectionCount`,
   with floor-coordinate characterization, disjoint partition of `ℝ²`, Borel measurability,
   connectedness, exact Lebesgue volume `|det Q| / K^2`, affine pullback reduction to the standard
   unit grid, finiteness on bounded sets, monotonicity, and finite-union subadditivity.
2. **Coordinate-monotone, convex-arc, and `n`-convex intersection bounds**: the integer-score `+ 3`
   bound on coordinate-monotone segments
   (`Geometry.latticeTileIntersectionCount_unit_le_of_coord_monotone`), the `+ 15` bound on
   continuous injective convex curve arcs
   (`Geometry.latticeTileIntersectionCount_unit_le_of_isConvexCurveArc`), and the affine `n`-convex
   bound `√2 * K * L + 15 * n` (`Geometry.latticeTileIntersectionCount_le_of_isNConvexCurve`, with
   weakened `+ 19 * n + 1` corollary).
3. **Unit-square boundary and concrete witnesses**: the counterclockwise parametrization
   `Geometry.unitSquareLoop` of `∂([0, 1]²)` and exact linear-image length
   `2 * (‖A e₀‖ + ‖A e₁‖)` (`Geometry.curveLength_comp_matrix_unitSquareLoop`), `1`-convexity of
   unit-circle arcs (`Geometry.isNConvexCurve_unitCircleArc`), non-convex-arc witness for the full
   sine period (`Geometry.not_isConvexCurveArc_sinWave`), and exact `2K + 1` tile count on the
   translated diagonal (`Geometry.latticeTileIntersectionCount_translatedDiagonal`) witnessing
   sharpness of the leading factor `√2`.

## Main declarations

* `Geometry.unitHalfOpenSquare`, `Geometry.latticeTile`, `Geometry.latticeTileSet`,
  `Geometry.latticeTileIntersectionCount`, `Geometry.mem_latticeTile_iff`,
  `Geometry.pairwise_disjoint_latticeTile`, `Geometry.iUnion_latticeTile_eq_univ`,
  `Geometry.existsUnique_mem_latticeTile`, `Geometry.measurableSet_latticeTile`,
  `Geometry.isConnected_latticeTile`, `Geometry.latticeTile_nonempty`,
  `Geometry.convex_latticeTile`, `Geometry.volume_latticeTile`,
  `Geometry.latticeTileSet_eq_unit_zero`, `Geometry.finite_latticeTileSet_of_isBounded`
* `Geometry.latticeTileIntersectionCount_unit_le_of_coord_monotone`,
  `Geometry.latticeTileIntersectionCount_unit_le_of_isConvexCurveArc`,
  `Geometry.latticeTileIntersectionCount_le_of_isNConvexCurve`,
  `Geometry.latticeTileIntersectionCount_le_of_isNConvexCurve_add_nineteen`
* `Geometry.unitSquareLoop`, `Geometry.image_unitSquareLoop_Icc_zero_four`,
  `Geometry.isNConvexCurve_unitSquareLoop`, `Geometry.curveLength_comp_matrix_unitSquareLoop`,
  `Geometry.isNConvexCurve_unitCircleArc`, `Geometry.not_isConvexCurveArc_sinWave`,
  `Geometry.latticeTileIntersectionCount_translatedDiagonal`
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Geometry

/-! ### Part 1: Half-Open Unit Square and Affine Lattice Tiles -/

section LatticeTiles

/-- The half-open unit square `[0, 1) × [0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitHalfOpenSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1}

theorem unitHalfOpenSquare_def : unitHalfOpenSquare =
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1} := by
  rfl

@[simp, grind =] theorem mem_unitHalfOpenSquare_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitHalfOpenSquare ↔ p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1 := by
  rfl

/-- `unitHalfOpenSquare` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_unitHalfOpenSquare : Convex ℝ unitHalfOpenSquare := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitHalfOpenSquare_iff] at hx hy ⊢
  have hc (i : Fin 2) (hxi : x i ∈ Ico (0 : ℝ) 1) (hyi : y i ∈ Ico (0 : ℝ) 1) :
      (a • x + b • y) i ∈ Ico (0 : ℝ) 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith [hxi.1, hyi.1], ?_⟩
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [zero_add] at hab; subst hab; simp [hyi.2]
    · nlinarith [hxi.2, hyi.2]
  exact ⟨hc 0 hx.1 hy.1, hc 1 hx.2 hy.2⟩

/-- `unitHalfOpenSquare` is Borel measurable. -/
theorem measurableSet_unitHalfOpenSquare : MeasurableSet unitHalfOpenSquare := by
  rw [show unitHalfOpenSquare = (EuclideanSpace.proj (𝕜 := ℝ) 0 ⁻¹' Ico 0 1) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) 1 ⁻¹' Ico 0 1) by ext p; simp [unitHalfOpenSquare_def]]
  exact ((measurableSet_Ico).preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable).inter
    ((measurableSet_Ico).preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable)

/-- The Lebesgue volume of `unitHalfOpenSquare` is `1`. -/
@[simp] theorem volume_unitHalfOpenSquare : volume unitHalfOpenSquare = 1 := by
  have hpre : unitHalfOpenSquare =
      WithLp.ofLp ⁻¹' (Set.pi univ (fun _ : Fin 2 ↦ Ico (0 : ℝ) 1)) := by
    ext p; simp only [mem_unitHalfOpenSquare_iff, mem_preimage, mem_univ_pi]
    exact ⟨fun hp i ↦ by fin_cases i <;> [exact hp.1; exact hp.2], fun hp ↦ ⟨hp 0, hp 1⟩⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet), volume_pi_pi]
  simp [Real.volume_Ico]

/-- Affine lattice tile `K⁻¹ (Q (k + z) + v)` indexed by `k : Fin 2 → ℤ` for `z ∈ [0, 1)²`. -/
noncomputable def latticeTile (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (K : ℕ) (k : Fin 2 → ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun z ↦ (K : ℝ)⁻¹ •
    (Matrix.toEuclideanLin Q (WithLp.toLp 2 (fun i ↦ (k i : ℝ)) + z) + v)) ''
      unitHalfOpenSquare

theorem latticeTile_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ)
    (k : Fin 2 → ℤ) : latticeTile Q v K k = (fun z ↦ (K : ℝ)⁻¹ •
      (Matrix.toEuclideanLin Q (WithLp.toLp 2 (fun i ↦ (k i : ℝ)) + z) + v)) ''
        unitHalfOpenSquare := by
  rfl

private lemma continuous_latticeTileMap (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (k : Fin 2 → ℤ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (K : ℝ)⁻¹ • (Matrix.toEuclideanLin Q (WithLp.toLp 2 (fun i ↦ (k i : ℝ)) + z) + v)) :=
  (continuous_const (y := (K : ℝ)⁻¹)).smul
    (((Matrix.toEuclideanLin Q).continuous_of_finiteDimensional.comp
      (continuous_const.add continuous_id)).add continuous_const)

private lemma toEuclideanLin_one_apply (w : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) w = w := by ext i; simp

private lemma toEuclideanLin_inv_mul {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) : Matrix.toEuclideanLin Q⁻¹ (Matrix.toEuclideanLin Q w) = w := by
  ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul Q (Ne.isUnit hQ), Matrix.one_mulVec]

private lemma toEuclideanLin_mul_inv {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) : Matrix.toEuclideanLin Q (Matrix.toEuclideanLin Q⁻¹ w) = w := by
  ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv Q (Ne.isUnit hQ), Matrix.one_mulVec]

/-- Characterization of membership in `latticeTile Q v K k` via coordinatewise integer floors. -/
theorem mem_latticeTile_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    {v : EuclideanSpace ℝ (Fin 2)} {K : ℕ} (hK : 0 < K) {k : Fin 2 → ℤ}
    {x : EuclideanSpace ℝ (Fin 2)} : x ∈ latticeTile Q v K k ↔
      ∀ i : Fin 2, ⌊((K : ℝ) • Matrix.toEuclideanLin Q⁻¹ x - Matrix.toEuclideanLin Q⁻¹ v) i⌋ =
        k i := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [latticeTile_def]; constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [mem_unitHalfOpenSquare_iff] at hz
    rw [show (K : ℝ) • Matrix.toEuclideanLin Q⁻¹
        ((K : ℝ)⁻¹ • (Matrix.toEuclideanLin Q (WithLp.toLp 2 (fun j ↦ (k j : ℝ)) + z) + v)) -
        Matrix.toEuclideanLin Q⁻¹ v = WithLp.toLp 2 (fun j ↦ (k j : ℝ)) + z by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hK_ne, one_smul, map_add,
        toEuclideanLin_inv_mul hQ, add_sub_cancel_right]]
    have hzi : z i ∈ Ico (0 : ℝ) 1 := by fin_cases i <;> [exact hz.1; exact hz.2]
    change ⌊(k i : ℝ) + z i⌋ = k i
    exact Int.floor_eq_iff.mpr ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
  · intro hk
    let y := (K : ℝ) • Matrix.toEuclideanLin Q⁻¹ x - Matrix.toEuclideanLin Q⁻¹ v
    let z := y - WithLp.toLp 2 (fun i ↦ (k i : ℝ))
    have hc (i : Fin 2) : z i ∈ Ico (0 : ℝ) 1 := by
      have hfl := Int.floor_eq_iff.mp (hk i); change y i - (k i : ℝ) ∈ Ico (0 : ℝ) 1
      exact ⟨by linarith [hfl.1], by linarith [hfl.2]⟩
    refine ⟨z, (mem_unitHalfOpenSquare_iff).mpr ⟨hc 0, hc 1⟩, ?_⟩
    dsimp only; rw [add_sub_cancel]; dsimp only [y]
    rw [map_sub, map_smul, toEuclideanLin_mul_inv hQ, toEuclideanLin_mul_inv hQ,
      sub_add_cancel, smul_smul, inv_mul_cancel₀ hK_ne, one_smul]

/-- Distinct lattice tiles `latticeTile Q v K k` are pairwise disjoint. -/
theorem pairwise_disjoint_latticeTile {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) {K : ℕ} (hK : 0 < K) :
    Pairwise (Function.onFun Disjoint (latticeTile Q v K)) := fun _ _ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_latticeTile_iff hQ hK] at hx₁ hx₂; exact hne (funext fun i ↦ (hx₁ i).symm.trans (hx₂ i))

/-- The lattice tiles `latticeTile Q v K k` cover `EuclideanSpace ℝ (Fin 2)`. -/
theorem iUnion_latticeTile_eq_univ {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) {K : ℕ} (hK : 0 < K) :
    ⋃ k : Fin 2 → ℤ, latticeTile Q v K k = univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨_, (mem_latticeTile_iff hQ hK).mpr fun _ ↦ rfl⟩

/-- Every point of `EuclideanSpace ℝ (Fin 2)` lies in a unique lattice tile. -/
theorem existsUnique_mem_latticeTile {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) {K : ℕ} (hK : 0 < K) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃! k : Fin 2 → ℤ, x ∈ latticeTile Q v K k := by
  exact ⟨_, (mem_latticeTile_iff hQ hK).mpr fun _ ↦ rfl, fun _ hk ↦
    funext fun i ↦ ((mem_latticeTile_iff hQ hK).mp hk i).symm⟩

/-- Every lattice tile `latticeTile Q v K k` is Borel measurable. -/
theorem measurableSet_latticeTile (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (K : ℕ) (k : Fin 2 → ℤ) : MeasurableSet (latticeTile Q v K k) := by
  let box (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)) ∧ p 1 ∈ Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1))}
  have hcov : unitHalfOpenSquare = ⋃ n : ℕ, box n := by
    ext p; simp only [mem_unitHalfOpenSquare_iff, mem_iUnion, box, mem_ofPred_eq, mem_Ico, mem_Icc]
    refine ⟨fun ⟨⟨hp0_ge, hp0_lt⟩, ⟨hp1_ge, hp1_lt⟩⟩ ↦ ?_,
      fun ⟨n, ⟨hp0_ge, _⟩, ⟨hp1_ge, _⟩⟩ ↦
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        ⟨⟨hp0_ge, by linarith⟩, ⟨hp1_ge, by linarith⟩⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hp0_lt) (sub_pos.mpr hp1_lt))
    exact ⟨n, ⟨hp0_ge, by linarith [(lt_min_iff.mp hn).1]⟩,
      ⟨hp1_ge, by linarith [(lt_min_iff.mp hn).2]⟩⟩
  have hcomp (n : ℕ) : IsCompact (box n) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
      (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 2, fun p hp ↦ Real.le_sqrt_of_sq_le ?_⟩)
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [show p 0 ^ 2 ≤ 1 by nlinarith [hp.1.1, hp.1.2],
      show p 1 ^ 2 ≤ 1 by nlinarith [hp.2.1, hp.2.2]]
  rw [latticeTile_def, hcov, Set.image_iUnion]
  exact MeasurableSet.iUnion fun n ↦
    ((hcomp n).image (continuous_latticeTileMap Q v K k)).isClosed.measurableSet

/-- Every lattice tile `latticeTile Q v K k` is connected. -/
theorem isConnected_latticeTile (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (K : ℕ) (k : Fin 2 → ℤ) : IsConnected (latticeTile Q v K k) := by
  rw [latticeTile_def]
  exact (convex_unitHalfOpenSquare.isConnected ⟨0, by simp⟩).image _
    (continuous_latticeTileMap Q v K k).continuousOn

/-- Every lattice tile `latticeTile Q v K k` is nonempty. -/
theorem latticeTile_nonempty (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (K : ℕ) (k : Fin 2 → ℤ) : (latticeTile Q v K k).Nonempty :=
  (isConnected_latticeTile Q v K k).nonempty

/-- Every lattice tile `latticeTile Q v K k` is convex. -/
theorem convex_latticeTile (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (K : ℕ) (k : Fin 2 → ℤ) : Convex ℝ (latticeTile Q v K k) := by
  rw [latticeTile_def]
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦
        (K : ℝ)⁻¹ • (Matrix.toEuclideanLin Q (WithLp.toLp 2 (fun i ↦ (k i : ℝ)) + z) + v)
      linear := (K : ℝ)⁻¹ • (Matrix.toEuclideanLin Q : _ →ₗ[ℝ] _)
      map_vadd' := fun x z ↦ by
        simp only [vadd_eq_add, map_add, LinearMap.smul_apply, smul_add]
        abel }
  exact convex_unitHalfOpenSquare.affine_image f

/-- The Lebesgue volume of `latticeTile Q v K k` equals `|det Q| / K^2`. -/
theorem volume_latticeTile {Q : Matrix (Fin 2) (Fin 2) ℝ} (_hQ : Q.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) {K : ℕ} (_hK : 0 < K) (k : Fin 2 → ℤ) :
    volume (latticeTile Q v K k) = ENNReal.ofReal (|Q.det| / (K : ℝ) ^ 2) := by
  let c := (K : ℝ)⁻¹ • (Matrix.toEuclideanLin Q (WithLp.toLp 2 (fun i ↦ (k i : ℝ))) + v)
  let A := (K : ℝ)⁻¹ • Q
  have htile : latticeTile Q v K k =
      (fun w ↦ w + c) '' (Matrix.toEuclideanLin A '' unitHalfOpenSquare) := by
    rw [latticeTile_def, Set.image_image]; refine Set.image_congr fun z _ ↦ ?_
    dsimp only [c, A]; rw [map_add, smul_add, smul_add]
    rw [show Matrix.toEuclideanLin ((K : ℝ)⁻¹ • Q) z = (K : ℝ)⁻¹ • Matrix.toEuclideanLin Q z by
      ext i; simp [Matrix.toLpLin_apply]]; module
  rw [htile, Set.image_add_right]
  change volume ((fun w ↦ w - c) ⁻¹' (Matrix.toEuclideanLin A '' unitHalfOpenSquare)) = _
  rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ w - c) = fun w ↦ w + -c from
      funext fun w ↦ sub_eq_add_neg w c, MeasureTheory.measure_preimage_add_right volume (-c),
    MeasureTheory.Measure.addHaar_image_linearMap volume (Matrix.toEuclideanLin A :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)), volume_unitHalfOpenSquare, mul_one]
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have hcomp : (Matrix.toEuclideanLin A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (e.symm : _ →ₗ[ℝ] _) ∘ₗ Matrix.toLin' A ∘ₗ (e.symm.symm : _ →ₗ[ℝ] _) := by
    ext x i; simp [e, Matrix.toLpLin_apply]
  rw [hcomp, LinearMap.det_conj (Matrix.toLin' A) e.symm, LinearMap.det_toLin',
    show A.det = (K : ℝ)⁻¹ ^ 2 * Q.det by simp [A, Fintype.card_fin],
    abs_mul, abs_pow, abs_inv, Nat.abs_cast, inv_pow, div_eq_inv_mul]

/-- The set of lattice tile indices `k : Fin 2 → ℤ` whose tile intersects `S`. -/
def latticeTileSet (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : Set (Fin 2 → ℤ) :=
  {k | (latticeTile Q v K k ∩ S).Nonempty}

theorem latticeTileSet_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    latticeTileSet Q v K S = {k | (latticeTile Q v K k ∩ S).Nonempty} := by
  rfl

@[simp, grind =] theorem mem_latticeTileSet_iff {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} {K : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))} {k : Fin 2 → ℤ} :
    k ∈ latticeTileSet Q v K S ↔ (latticeTile Q v K k ∩ S).Nonempty := by
  rfl

/-- Number of lattice tiles in `latticeTile Q v K` intersecting `S`. -/
noncomputable def latticeTileIntersectionCount (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (latticeTileSet Q v K S).ncard

theorem latticeTileIntersectionCount_def (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    latticeTileIntersectionCount Q v K S = (latticeTileSet Q v K S).ncard := by
  rfl

/-- Pulling back by `Q⁻¹` reduces `latticeTileSet Q v K S` to unit matrix `1`. -/
theorem latticeTileSet_image_inv_eq {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    latticeTileSet Q v K S =
      latticeTileSet 1 (Matrix.toEuclideanLin Q⁻¹ v) K (Matrix.toEuclideanLin Q⁻¹ '' S) := by
  ext k; simp only [mem_latticeTileSet_iff, Set.Nonempty, mem_inter_iff, latticeTile_def, mem_image]
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, hxS⟩
    exact ⟨_, ⟨z, hz, by rw [toEuclideanLin_one_apply, map_smul, map_add,
      toEuclideanLin_inv_mul hQ]⟩, ⟨_, hxS, rfl⟩⟩
  · rintro ⟨y, ⟨z, hz, hyz⟩, ⟨x, hxS, rfl⟩⟩
    have hinv := congrArg (Matrix.toEuclideanLin Q) hyz
    rw [toEuclideanLin_one_apply, map_smul, map_add, toEuclideanLin_mul_inv hQ,
      toEuclideanLin_mul_inv hQ] at hinv
    exact ⟨x, ⟨z, hz, hinv⟩, hxS⟩

/-- Subtracting `(K : ℝ)⁻¹ • v` reduces `latticeTileSet Q v K S` to zero offset `v = 0`. -/
theorem latticeTileSet_translate_eq (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (K : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    latticeTileSet Q v K S = latticeTileSet Q 0 K ((fun x ↦ x - (K : ℝ)⁻¹ • v) '' S) := by
  ext k; simp only [mem_latticeTileSet_iff, Set.Nonempty, mem_inter_iff, latticeTile_def,
    mem_image, add_zero]
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, hxS⟩
    exact ⟨_, ⟨z, hz, rfl⟩, ⟨_, hxS, by rw [smul_add, add_sub_cancel_right]⟩⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, ⟨x, hxS, hxy⟩⟩
    exact ⟨x, ⟨z, hz, by rw [smul_add, add_comm ((K : ℝ)⁻¹ • _), ← eq_add_of_sub_eq' hxy]⟩, hxS⟩

/-- Combined reduction to unit lattice with zero offset. -/
theorem latticeTileSet_eq_unit_zero {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    latticeTileSet Q v K S = latticeTileSet 1 0 K
      ((fun x ↦ Matrix.toEuclideanLin Q⁻¹ x - (K : ℝ)⁻¹ • Matrix.toEuclideanLin Q⁻¹ v) '' S) := by
  rw [latticeTileSet_image_inv_eq hQ, latticeTileSet_translate_eq, Set.image_image]

/-- A bounded planar set intersects only finitely many lattice tiles. -/
theorem finite_latticeTileSet_of_isBounded {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) {K : ℕ} (hK : 0 < K) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Bornology.IsBounded S) : (latticeTileSet Q v K S).Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let M : ℝ := (K : ℝ) * (‖Q⁻¹‖ * max R 0) + ‖Matrix.toEuclideanLin Q⁻¹ v‖ + 1
  refine (Set.Finite.pi' fun _ ↦ finite_Icc (-⌈M⌉ - 1) (⌈M⌉ + 1)).subset fun k hk ↦ ?_
  obtain ⟨x, hx_tile, hxS⟩ := (mem_latticeTileSet_iff).mp hk
  have hfl := (mem_latticeTile_iff hQ hK).mp hx_tile
  have hx_norm : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hxS)).trans (le_max_left R 0)
  intro i; let y := (K : ℝ) • Matrix.toEuclideanLin Q⁻¹ x - Matrix.toEuclideanLin Q⁻¹ v
  have hy_norm : ‖y‖ ≤ M := calc
    ‖y‖ ≤ ‖(K : ℝ) • Matrix.toEuclideanLin Q⁻¹ x‖ + ‖Matrix.toEuclideanLin Q⁻¹ v‖ := norm_sub_le _ _
    _ = (K : ℝ) * ‖Matrix.toEuclideanLin Q⁻¹ x‖ + ‖Matrix.toEuclideanLin Q⁻¹ v‖ := by
          rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
    _ ≤ (K : ℝ) * (‖Q⁻¹‖ * ‖x‖) + ‖Matrix.toEuclideanLin Q⁻¹ v‖ := by
          gcongr; exact norm_toEuclideanLin_apply_le_frobeniusNorm Q⁻¹ x
    _ ≤ (K : ℝ) * (‖Q⁻¹‖ * max R 0) + ‖Matrix.toEuclideanLin Q⁻¹ v‖ := by gcongr
    _ ≤ M := by dsimp [M]; linarith
  have hy_coord := (PiLp.norm_apply_le y i).trans hy_norm
  have hki := Int.floor_eq_iff.mp (hfl i); have hM_le := Int.le_ceil M
  refine ⟨?_, ?_⟩
  · have : ((-⌈M⌉ - 1 : ℤ) : ℝ) < (k i : ℝ) + 1 := by
      push_cast; linarith [(abs_le.mp hy_coord).1, hki.2, hM_le]
    exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast this)
  · have : (k i : ℝ) ≤ ((⌈M⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [(abs_le.mp hy_coord).2, hki.1, hM_le]
    exact_mod_cast this

/-- Monotonicity of `latticeTileIntersectionCount` under subset inclusion. -/
theorem latticeTileIntersectionCount_mono (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ) {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hST : S ⊆ T) (hT : (latticeTileSet Q v K T).Finite) :
    latticeTileIntersectionCount Q v K S ≤ latticeTileIntersectionCount Q v K T := by
  rw [latticeTileIntersectionCount_def, latticeTileIntersectionCount_def]
  exact Set.ncard_le_ncard
    (fun _ hk ↦ by
      obtain ⟨x, hxt, hxS⟩ := (mem_latticeTileSet_iff).mp hk
      exact (mem_latticeTileSet_iff).mpr ⟨x, hxt, hST hxS⟩)
    hT

/-- Monotonicity of `latticeTileIntersectionCount` for bounded planar sets. -/
theorem latticeTileIntersectionCount_mono_of_isBounded {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.det ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) {K : ℕ} (hK : 0 < K)
    {S T : Set (EuclideanSpace ℝ (Fin 2))} (hST : S ⊆ T) (hT : Bornology.IsBounded T) :
    latticeTileIntersectionCount Q v K S ≤ latticeTileIntersectionCount Q v K T :=
  latticeTileIntersectionCount_mono Q v K hST (finite_latticeTileSet_of_isBounded hQ v hK hT)

/-- Subadditivity of `latticeTileIntersectionCount` under finite unions. -/
theorem latticeTileIntersectionCount_union_le (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (S T : Set (EuclideanSpace ℝ (Fin 2))) :
    latticeTileIntersectionCount Q v K (S ∪ T) ≤
      latticeTileIntersectionCount Q v K S + latticeTileIntersectionCount Q v K T := by
  have hunion : latticeTileSet Q v K (S ∪ T) = latticeTileSet Q v K S ∪ latticeTileSet Q v K T := by
    ext k; simp only [mem_latticeTileSet_iff, mem_union, Set.Nonempty, mem_inter_iff]
    exact ⟨fun ⟨x, hxt, h⟩ ↦ h.elim (fun hs ↦ Or.inl ⟨x, hxt, hs⟩) (fun ht ↦ Or.inr ⟨x, hxt, ht⟩),
      fun h ↦ h.elim (fun ⟨x, hxt, hs⟩ ↦ ⟨x, hxt, Or.inl hs⟩)
        (fun ⟨x, hxt, ht⟩ ↦ ⟨x, hxt, Or.inr ht⟩)⟩
  rw [latticeTileIntersectionCount_def, latticeTileIntersectionCount_def,
    latticeTileIntersectionCount_def, hunion]
  exact Set.ncard_union_le _ _

end LatticeTiles

/-! ### Part 2: Coordinate-Monotone, Convex-Arc, and `n`-Convex Tile-Intersection Bounds -/

section TileBounds

/-- Monotone subinterval lattice-tile bound: on `[u, v]` where both coordinates of `γ` are
monotone or antitone, `γ '' Icc u v` hits at most `K * (|γ v 0 - γ u 0| + |γ v 1 - γ u 1|) + 3`
unit tiles. -/
theorem latticeTileIntersectionCount_unit_le_of_coord_monotone {u v : ℝ} (huv : u ≤ v)
    {K : ℕ} (hK : 0 < K) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm0 : MonotoneOn (fun t ↦ (γ t) 0) (Icc u v) ∨ AntitoneOn (fun t ↦ (γ t) 0) (Icc u v))
    (hm1 : MonotoneOn (fun t ↦ (γ t) 1) (Icc u v) ∨ AntitoneOn (fun t ↦ (γ t) 1) (Icc u v)) :
    (latticeTileSet 1 0 K (γ '' Icc u v)).Finite ∧
      (latticeTileIntersectionCount 1 0 K (γ '' Icc u v) : ℝ) ≤
        (K : ℝ) * (|(γ v) 0 - (γ u) 0| + |(γ v) 1 - (γ u) 1|) + 3 := by
  classical
  let sgn : Fin 2 → ℤ := fun i ↦ if MonotoneOn (fun t ↦ (γ t) i) (Icc u v) then 1 else -1
  have hsgn_ne (i : Fin 2) : sgn i ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hfl_eq (t : ℝ) (k : Fin 2 → ℤ) :
      γ t ∈ latticeTile 1 0 K k ↔ ∀ i : Fin 2, k i = ⌊(K : ℝ) * (γ t) i⌋ := by
    rw [mem_latticeTile_iff (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0) hK]
    refine forall_congr' fun i ↦ ?_
    rw [show ((K : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ (γ t) -
        Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0) i = (K : ℝ) * (γ t) i by
      rw [inv_one, map_zero, sub_zero, toEuclideanLin_one_apply, PiLp.smul_apply, smul_eq_mul],
      eq_comm]
  have hmono_coord (i : Fin 2) : ∀ t₁ ∈ Icc u v, ∀ t₂ ∈ Icc u v, t₁ ≤ t₂ →
      sgn i * ⌊(K : ℝ) * (γ t₁) i⌋ ≤ sgn i * ⌊(K : ℝ) * (γ t₂) i⌋ := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    have hmi : MonotoneOn (fun t ↦ (γ t) i) (Icc u v) ∨
        AntitoneOn (fun t ↦ (γ t) i) (Icc u v) := by fin_cases i <;> assumption
    dsimp [sgn]; split_ifs with hm
    · simpa using Int.floor_mono (mul_le_mul_of_nonneg_left (hm ht₁ ht₂ h12) (Nat.cast_nonneg K))
    · have := Int.floor_mono (mul_le_mul_of_nonneg_left
        ((hmi.resolve_left hm) ht₁ ht₂ h12) (Nat.cast_nonneg K))
      linarith
  let score : (Fin 2 → ℤ) → ℤ := fun k ↦ sgn 0 * k 0 + sgn 1 * k 1
  let S : ℝ → ℤ := fun t ↦ sgn 0 * ⌊(K : ℝ) * (γ t) 0⌋ + sgn 1 * ⌊(K : ℝ) * (γ t) 1⌋
  have hS_mono : ∀ t₁ ∈ Icc u v, ∀ t₂ ∈ Icc u v, t₁ ≤ t₂ → S t₁ ≤ S t₂ := fun t₁ ht₁ t₂ ht₂ h12 ↦
    add_le_add (hmono_coord 0 t₁ ht₁ t₂ ht₂ h12) (hmono_coord 1 t₁ ht₁ t₂ ht₂ h12)
  have hmaps : MapsTo score (latticeTileSet 1 0 K (γ '' Icc u v))
      (Finset.Icc (S u) (S v) : Set ℤ) := fun k hk ↦ by
    obtain ⟨_, hkt, t, ht, rfl⟩ := (mem_latticeTileSet_iff).mp hk
    have hk_eq := (hfl_eq t k).mp hkt
    rw [Finset.mem_coe, Finset.mem_Icc,
      show score k = S t by dsimp [score, S]; rw [hk_eq 0, hk_eq 1]]
    exact ⟨hS_mono u (left_mem_Icc.mpr huv) t ht ht.1,
      hS_mono t ht v (right_mem_Icc.mpr huv) ht.2⟩
  have hinj : InjOn score (latticeTileSet 1 0 K (γ '' Icc u v)) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    obtain ⟨_, hk₁t, t₁, ht₁, rfl⟩ := (mem_latticeTileSet_iff).mp hk₁
    obtain ⟨_, hk₂t, t₂, ht₂, rfl⟩ := (mem_latticeTileSet_iff).mp hk₂
    have h1 := (hfl_eq t₁ k₁).mp hk₁t; have h2 := (hfl_eq t₂ k₂).mp hk₂t
    have hxy : sgn 0 * k₁ 0 = sgn 0 * k₂ 0 ∧ sgn 1 * k₁ 1 = sgn 1 * k₂ 1 := by
      rcases le_total t₁ t₂ with hle | hle
      · have hx := hmono_coord 0 t₁ ht₁ t₂ ht₂ hle; have hy := hmono_coord 1 t₁ ht₁ t₂ ht₂ hle
        rw [← h1 0, ← h2 0] at hx; rw [← h1 1, ← h2 1] at hy; dsimp [score] at heq
        exact ⟨by omega, by omega⟩
      · have hx := hmono_coord 0 t₂ ht₂ t₁ ht₁ hle; have hy := hmono_coord 1 t₂ ht₂ t₁ ht₁ hle
        rw [← h1 0, ← h2 0] at hx; rw [← h1 1, ← h2 1] at hy; dsimp [score] at heq
        exact ⟨by omega, by omega⟩
    ext i; fin_cases i <;> [exact mul_left_cancel₀ (hsgn_ne 0) hxy.1;
      exact mul_left_cancel₀ (hsgn_ne 1) hxy.2]
  refine ⟨(Finset.finite_toSet _).of_injOn hmaps hinj, ?_⟩
  have hncard : (latticeTileIntersectionCount 1 0 K (γ '' Icc u v) : ℝ) ≤
      (Finset.Icc (S u) (S v)).card := by
    exact_mod_cast (by
      rw [latticeTileIntersectionCount_def, ← Set.ncard_coe_finset (Finset.Icc (S u) (S v))]
      exact Set.ncard_le_ncard_of_injOn score hmaps hinj (Finset.finite_toSet _))
  have hSuv := hS_mono u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv
  have hcard_real : ((Finset.Icc (S u) (S v)).card : ℝ) = (S v - S u : ℤ) + 1 := by
    rw [← Int.cast_natCast, show ((Finset.Icc (S u) (S v)).card : ℤ) = S v + 1 - S u by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]]; push_cast; ring
  have hdiff (i : Fin 2) :
      ((sgn i * ⌊(K : ℝ) * (γ v) i⌋ - sgn i * ⌊(K : ℝ) * (γ u) i⌋ : ℤ) : ℝ) ≤
        (K : ℝ) * |(γ v) i - (γ u) i| + 1 := by
    have hmi : MonotoneOn (fun t ↦ (γ t) i) (Icc u v) ∨
        AntitoneOn (fun t ↦ (γ t) i) (Icc u v) := by fin_cases i <;> assumption
    have hfu := Int.sub_one_lt_floor ((K : ℝ) * (γ u) i)
    have hfu' := Int.floor_le ((K : ℝ) * (γ u) i)
    have hfv := Int.sub_one_lt_floor ((K : ℝ) * (γ v) i)
    have hfv' := Int.floor_le ((K : ℝ) * (γ v) i)
    dsimp [sgn]; split_ifs with hm
    · have hle := hm (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
      push_cast; rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    · have hle := (hmi.resolve_left hm) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
      push_cast; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  have hS_diff : ((S v - S u : ℤ) : ℝ) ≤
      (K : ℝ) * (|(γ v) 0 - (γ u) 0| + |(γ v) 1 - (γ u) 1|) + 2 := by
    rw [show (S v - S u : ℤ) = (sgn 0 * ⌊(K : ℝ) * (γ v) 0⌋ - sgn 0 * ⌊(K : ℝ) * (γ u) 0⌋) +
      (sgn 1 * ⌊(K : ℝ) * (γ v) 1⌋ - sgn 1 * ⌊(K : ℝ) * (γ u) 1⌋) by dsimp [S]; ring, Int.cast_add]
    linarith [hdiff 0, hdiff 1]
  linarith

private lemma abs_add_abs_le_sqrt_two_mul_norm (p : EuclideanSpace ℝ (Fin 2)) :
    |p 0| + |p 1| ≤ Real.sqrt 2 * ‖p‖ := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]
  nlinarith [sq_nonneg (|p 0| - |p 1|), sq_abs (p 0), sq_abs (p 1)]

private lemma latticeTileIntersectionCount_iUnion_le_sum {m : ℕ}
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ)
    (A : Fin m → Set (EuclideanSpace ℝ (Fin 2))) :
    latticeTileIntersectionCount Q v K (⋃ j : Fin m, A j) ≤
      ∑ j : Fin m, latticeTileIntersectionCount Q v K (A j) := by
  induction m with
  | zero => simp [latticeTileIntersectionCount_def, latticeTileSet_def]
  | succ m ih =>
    have hU : (⋃ j : Fin (m + 1), A j) = (⋃ j : Fin m, A j.castSucc) ∪ A (Fin.last m) := by
      ext x; simp [Fin.exists_fin_succ']
    rw [hU, Fin.sum_univ_castSucc]
    exact (latticeTileIntersectionCount_union_le Q v K
      (⋃ j : Fin m, A j.castSucc) (A (Fin.last m))).trans
      (add_le_add (ih fun j ↦ A j.castSucc) le_rfl)

private lemma latticeTileIntersectionCount_partition_le {m : ℕ} (hm : 1 ≤ m)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) (K : ℕ)
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {τ : Fin (m + 1) → ℝ}
    (hτ_mono : StrictMono τ) (hτ0 : τ 0 = a) (hτm : τ (Fin.last m) = b)
    (hrect : eVariationOn γ (Icc a b) < ⊤) {C B : ℝ}
    (hpiece : ∀ j : Fin m, (latticeTileIntersectionCount Q v K
      (γ '' Icc (τ j.castSucc) (τ j.succ)) : ℝ) ≤
        C * (eVariationOn γ (Icc (τ j.castSucc) (τ j.succ))).toReal + B) :
    (latticeTileIntersectionCount Q v K (γ '' Icc a b) : ℝ) ≤
      C * (curveLength ((Icc a b).domRestrict γ)).toReal + (m : ℝ) * B := by
  have himg_cov : γ '' Icc a b = ⋃ j : Fin m, γ '' Icc (τ j.castSucc) (τ j.succ) := by
    rw [← Set.image_iUnion, ← Icc_eq_iUnion_partition hm hτ_mono, hτ0, hτm]
  have hsum_count : (latticeTileIntersectionCount Q v K (γ '' Icc a b) : ℝ) ≤
      ∑ j : Fin m, (latticeTileIntersectionCount Q v K
        (γ '' Icc (τ j.castSucc) (τ j.succ)) : ℝ) := by
    exact_mod_cast (himg_cov ▸ latticeTileIntersectionCount_iUnion_le_sum Q v K _)
  have hfin_var : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      curveLength ((Icc (τ j.castSucc) (τ j.succ)).domRestrict γ) ≠ ⊤ := fun j _ ↦ by
    rw [curveLength_domRestrict]
    exact ((eVariationOn.mono _ (hτ0 ▸ hτm ▸ Icc_subset_Icc (hτ_mono.monotone (Fin.zero_le _))
      (hτ_mono.monotone (Fin.le_last _)))).trans_lt hrect).ne
  have htoReal_sum : (curveLength ((Icc a b).domRestrict γ)).toReal =
      ∑ j : Fin m, (eVariationOn γ (Icc (τ j.castSucc) (τ j.succ))).toReal := by
    rw [← hτ0, ← hτm, curveLength_domRestrict_partition γ hτ_mono, ENNReal.toReal_sum hfin_var]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [curveLength_domRestrict]
  calc (latticeTileIntersectionCount Q v K (γ '' Icc a b) : ℝ)
      ≤ ∑ j : Fin m, (C * (eVariationOn γ (Icc (τ j.castSucc) (τ j.succ))).toReal + B) :=
        hsum_count.trans (Finset.sum_le_sum fun j _ ↦ hpiece j)
    _ = C * (curveLength ((Icc a b).domRestrict γ)).toReal + (m : ℝ) * B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← htoReal_sum, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]

/-- Unit lattice tile intersection bound for any continuous injective convex curve arc. -/
theorem latticeTileIntersectionCount_unit_le_of_isConvexCurveArc {a b : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hab : a < b) (hcont : ContinuousOn β (Icc a b))
    (hinj : InjOn β (Ioo a b)) (harc : IsConvexCurveArc (β '' Icc a b)) {K : ℕ} (hK : 0 < K) :
    (latticeTileIntersectionCount 1 0 K (β '' Icc a b) : ℝ) ≤
      Real.sqrt 2 * (K : ℝ) * (curveLength ((Icc a b).domRestrict β)).toReal + 15 := by
  obtain ⟨m, hm_ge, hm_le, τ, hτ_mono, hτ0, hτm, hcoord⟩ :=
    exists_subdivision_coord_monotone_of_isConvexCurveArc hab hcont hinj harc
  have hrect := isRectifiableCurve_domRestrict_of_isConvexCurveArc hab hcont hinj harc
  rw [isRectifiableCurve_iff, curveLength_domRestrict] at hrect
  have hbound := latticeTileIntersectionCount_partition_le hm_ge 1 0 K hτ_mono hτ0 hτm hrect
    (C := Real.sqrt 2 * (K : ℝ)) (B := 3) fun j ↦ by
      have hpiece := (latticeTileIntersectionCount_unit_le_of_coord_monotone
        (hτ_mono j.castSucc_lt_succ).le hK (hcoord j 0) (hcoord j 1)).2
      have hnorm := abs_add_abs_le_sqrt_two_mul_norm (β (τ j.succ) - β (τ j.castSucc))
      simp only [PiLp.sub_apply] at hnorm
      have hle := eVariationOn.mono β (hτ0 ▸ hτm ▸ Icc_subset_Icc (hτ_mono.monotone (Fin.zero_le _))
        (hτ_mono.monotone (Fin.le_last _)) : Icc (τ j.castSucc) (τ j.succ) ⊆ Icc a b)
      have hed := ENNReal.toReal_mono (hle.trans_lt hrect).ne
        (eVariationOn.edist_le β (left_mem_Icc.mpr (hτ_mono j.castSucc_lt_succ).le)
          (right_mem_Icc.mpr (hτ_mono j.castSucc_lt_succ).le))
      rw [edist_dist, dist_eq_norm, norm_sub_rev, ENNReal.toReal_ofReal (norm_nonneg _)] at hed
      have hlen := hnorm.trans (mul_le_mul_of_nonneg_left hed (Real.sqrt_nonneg 2))
      nlinarith [mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg K)]
  have hm_real : (m : ℝ) ≤ 5 := by exact_mod_cast hm_le
  linarith

/-- Affine lattice-tile intersection bound for `n`-convex curves:
if `Q.det ≠ 0`, `0 < K`, `IsNConvexCurve n a b β`, and `HasFiniteSelfIntersections a b β`, then
the number of tiles of `latticeTile Q v K` met by `β '' Icc a b` is at most
`√2 * K * L + 15 * n`, where `L` is the length of `Q⁻¹ ∘ β` on `[a, b]`. -/
theorem latticeTileIntersectionCount_le_of_isNConvexCurve
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0) (v : EuclideanSpace ℝ (Fin 2))
    {K n : ℕ} (hK : 0 < K) {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNConvexCurve n a b β) (hfin : HasFiniteSelfIntersections a b β) :
    (latticeTileIntersectionCount Q v K (β '' Icc a b) : ℝ) ≤
      Real.sqrt 2 * (K : ℝ) *
        (curveLength ((Icc a b).domRestrict (fun s ↦ Matrix.toEuclideanLin Q⁻¹ (β s)))).toReal +
        15 * (n : ℝ) := by
  let c := (K : ℝ)⁻¹ • Matrix.toEuclideanLin Q⁻¹ v
  let L_inv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearMap := Matrix.toEuclideanLin Q⁻¹, invFun := Matrix.toEuclideanLin Q,
      left_inv := toEuclideanLin_mul_inv hQ, right_inv := toEuclideanLin_inv_mul hQ }
  let e := L_inv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (-c))
  have he_apply (x : EuclideanSpace ℝ (Fin 2)) : e x = Matrix.toEuclideanLin Q⁻¹ x - c := by
    simp only [e, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      AffineEquiv.vaddConst_apply, vadd_eq_add, L_inv, LinearEquiv.coe_mk, sub_eq_add_neg]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e (β t)
  have hcount_eq : latticeTileIntersectionCount Q v K (β '' Icc a b) =
      latticeTileIntersectionCount 1 0 K (γ '' Icc a b) := by
    rw [latticeTileIntersectionCount_def, latticeTileIntersectionCount_def,
      latticeTileSet_eq_unit_zero hQ, Set.image_image]; simp only [γ, he_apply, c]
  have hγ := h.comp_affineEquiv e; have hfin_γ := hfin.comp_injective e.injective
  have hrect_γ := isRectifiableCurve_domRestrict_of_isNConvexCurve_of_hasFiniteSelfIntersections hγ
    hfin_γ
  rw [isRectifiableCurve_iff, curveLength_domRestrict] at hrect_γ
  have hn_pos := hγ.pos
  rw [isNConvexCurve_iff] at hγ; rcases hγ with ⟨_, hcont_γ, t, ht_mono, ht0, htn, harc_γ⟩
  have hbound := latticeTileIntersectionCount_partition_le hn_pos 1 0 K ht_mono ht0 htn hrect_γ
    (C := Real.sqrt 2 * (K : ℝ)) (B := 15) fun j ↦ by
      have hj_sub : Icc (t j.castSucc) (t j.succ) ⊆ Icc a b := Icc_subset_Icc
        (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) (htn ▸ ht_mono.monotone (Fin.le_last _))
      have hinj_j := injOn_Ioo_of_isConvexCurveArc_of_hasFiniteSelfIntersections
        (ht_mono j.castSucc_lt_succ) (hcont_γ.mono hj_sub) (harc_γ j) (hfin_γ.mono_Ioo
          (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) (htn ▸ ht_mono.monotone (Fin.le_last _)))
      have hb := latticeTileIntersectionCount_unit_le_of_isConvexCurveArc
        (ht_mono j.castSucc_lt_succ) (hcont_γ.mono hj_sub) hinj_j (harc_γ j) hK
      rwa [curveLength_domRestrict] at hb
  have hlen_eq : curveLength ((Icc a b).domRestrict γ) =
      curveLength ((Icc a b).domRestrict (fun s ↦ Matrix.toEuclideanLin Q⁻¹ (β s))) := by
    rw [curveLength_domRestrict, curveLength_domRestrict, eVariationOn, eVariationOn]
    simp_rw [show ∀ x y : ℝ, edist (γ x) (γ y) =
        edist (Matrix.toEuclideanLin Q⁻¹ (β x)) (Matrix.toEuclideanLin Q⁻¹ (β y)) from fun x y ↦ by
      simp only [γ, he_apply, edist_dist, dist_eq_norm, sub_sub_sub_cancel_right]]
  rw [← hcount_eq, hlen_eq] at hbound; linarith

/-- Weakened `+ 19 * n + 1` form of the affine lattice-tile intersection bound for `n`-convex
curves. -/
theorem latticeTileIntersectionCount_le_of_isNConvexCurve_add_nineteen
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0) (v : EuclideanSpace ℝ (Fin 2))
    {K n : ℕ} (hK : 0 < K) {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNConvexCurve n a b β) (hfin : HasFiniteSelfIntersections a b β) :
    (latticeTileIntersectionCount Q v K (β '' Icc a b) : ℝ) ≤
      Real.sqrt 2 * (K : ℝ) *
        (curveLength ((Icc a b).domRestrict (fun s ↦ Matrix.toEuclideanLin Q⁻¹ (β s)))).toReal +
        19 * (n : ℝ) + 1 := by
  have h15 := latticeTileIntersectionCount_le_of_isNConvexCurve hQ v hK h hfin
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith

end TileBounds

/-! ### Part 3: Unit Square Boundary and Concrete Witnesses -/

section UnitSquareAndWitnesses

/-- Piecewise-linear parametrization tracing `[0, 1]²`'s boundary counterclockwise on `[0, 4]`. -/
noncomputable def unitSquareLoop (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then !₂[t, 0] else if t ≤ 2 then !₂[1, t - 1]
  else if t ≤ 3 then !₂[3 - t, 1] else !₂[0, 4 - t]

theorem unitSquareLoop_def (t : ℝ) : unitSquareLoop t = if t ≤ 1 then !₂[t, 0] else
    if t ≤ 2 then !₂[1, t - 1] else if t ≤ 3 then !₂[3 - t, 1] else !₂[0, 4 - t] := by
  rfl

@[simp] theorem unitSquareLoop_zero : unitSquareLoop 0 = 0 := by
  ext i; fin_cases i <;> simp [unitSquareLoop]

@[simp] theorem unitSquareLoop_one : unitSquareLoop 1 = !₂[1, 0] := by simp [unitSquareLoop]

@[simp] theorem unitSquareLoop_two : unitSquareLoop 2 = !₂[1, 1] := by
  simp [unitSquareLoop]; norm_num

@[simp] theorem unitSquareLoop_three : unitSquareLoop 3 = !₂[0, 1] := by
  simp [unitSquareLoop]; norm_num

@[simp] theorem unitSquareLoop_four : unitSquareLoop 4 = 0 := by
  ext i; fin_cases i <;> simp [unitSquareLoop] <;> norm_num

private lemma unitSquareLoop_of_le_one {t : ℝ} (ht : t ≤ 1) : unitSquareLoop t = !₂[t, 0] := by
  dsimp [unitSquareLoop]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma unitSquareLoop_of_mem_Icc_12 {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    unitSquareLoop t = !₂[1, t - 1] := by
  dsimp [unitSquareLoop]; split_ifs with h1
  · have : t = 1 := le_antisymm h1 ht.1; subst this; ext i; fin_cases i <;> simp
  · rfl
  all_goals exfalso; linarith [ht.2]

private lemma unitSquareLoop_of_mem_Icc_23 {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    unitSquareLoop t = !₂[3 - t, 1] := by
  dsimp [unitSquareLoop]; split_ifs with h1 h2
  · exfalso; linarith [ht.1]
  · have : t = 2 := le_antisymm h2 ht.1; subst this; ext i; fin_cases i <;> (simp; norm_num)
  · rfl
  · exfalso; linarith [ht.2]

private lemma unitSquareLoop_of_mem_Icc_34 {t : ℝ} (ht : t ∈ Icc (3 : ℝ) 4) :
    unitSquareLoop t = !₂[0, 4 - t] := by
  dsimp [unitSquareLoop]; split_ifs with h1 h2 h3
  · exfalso; linarith [ht.1]
  · exfalso; linarith [ht.1]
  · have : t = 3 := le_antisymm h3 ht.1; subst this; ext i; fin_cases i <;> simp; norm_num
  · rfl

private def ofLpHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) :=
  { toEquiv := WithLp.equiv 2 (Fin 2 → ℝ), continuous_toFun := PiLp.continuous_ofLp 2 _,
    continuous_invFun := PiLp.continuous_toLp 2 _ }

private lemma preimage_unitHalfOpenSquare :
    unitHalfOpenSquare = ofLpHomeo ⁻¹' Set.pi univ (fun _ : Fin 2 ↦ Ico (0 : ℝ) 1) := by
  ext p; simp only [mem_unitHalfOpenSquare_iff, mem_preimage, mem_univ_pi]
  exact ⟨fun hp i ↦ by fin_cases i <;> [exact hp.1; exact hp.2], fun hp ↦ ⟨hp 0, hp 1⟩⟩

private lemma closure_unitHalfOpenSquare : closure unitHalfOpenSquare =
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1} := by
  rw [preimage_unitHalfOpenSquare, ← ofLpHomeo.preimage_closure, closure_pi_set]
  simp only [closure_Ico zero_ne_one]; ext p; simp only [mem_preimage, mem_univ_pi, mem_ofPred_eq]
  exact ⟨fun hp ↦ ⟨hp 0, hp 1⟩, fun hp i ↦ by fin_cases i <;> [exact hp.1; exact hp.2]⟩

private lemma interior_unitHalfOpenSquare : interior unitHalfOpenSquare =
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1} := by
  rw [preimage_unitHalfOpenSquare, ← ofLpHomeo.preimage_interior,
    interior_pi_set Set.finite_univ, interior_Ico]
  ext p; simp only [mem_preimage, mem_univ_pi, mem_ofPred_eq]
  exact ⟨fun hp ↦ ⟨hp 0, hp 1⟩, fun hp i ↦ by fin_cases i <;> [exact hp.1; exact hp.2]⟩

/-- The image of `[0, 4]` under `unitSquareLoop` is `frontier unitHalfOpenSquare`. -/
theorem image_unitSquareLoop_Icc_zero_four :
    unitSquareLoop '' Icc 0 4 = frontier unitHalfOpenSquare := by
  rw [frontier, closure_unitHalfOpenSquare, interior_unitHalfOpenSquare]
  ext p; simp only [mem_image, mem_Icc, Set.mem_sdiff, mem_Ioo]; constructor
  · rintro ⟨t, ⟨ht0, ht4⟩, rfl⟩
    rcases le_or_gt t 1 with h1 | h1
    · rw [unitSquareLoop_of_le_one h1]
      exact ⟨⟨⟨ht0, h1⟩, ⟨le_rfl, zero_le_one⟩⟩, fun h ↦ by simp at h⟩
    · rcases le_or_gt t 2 with h2 | h2
      · rw [unitSquareLoop_of_mem_Icc_12 ⟨h1.le, h2⟩]
        exact ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨by change 0 ≤ t - 1; linarith,
          by change t - 1 ≤ 1; linarith⟩⟩, fun h ↦ by have h0 := h.1.2; simp at h0⟩
      · rcases le_or_gt t 3 with h3 | h3
        · rw [unitSquareLoop_of_mem_Icc_23 ⟨h2.le, h3⟩]
          exact ⟨⟨⟨by change 0 ≤ 3 - t; linarith, by change 3 - t ≤ 1; linarith⟩,
            ⟨zero_le_one, le_rfl⟩⟩, fun h ↦ by have h0 := h.2.2; simp at h0⟩
        · rw [unitSquareLoop_of_mem_Icc_34 ⟨h3.le, ht4⟩]
          exact ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨by change 0 ≤ 4 - t; linarith,
            by change 4 - t ≤ 1; linarith⟩⟩, fun h ↦ by have h0 := h.1.1; simp at h0⟩
  · rintro ⟨⟨⟨hp0_ge, hp0_le⟩, ⟨hp1_ge, hp1_le⟩⟩, hnot⟩
    by_cases h01 : p 1 = 0
    · refine ⟨p 0, ⟨hp0_ge, by linarith⟩, ?_⟩
      rw [unitSquareLoop_of_le_one hp0_le]; ext i; fin_cases i <;> simp [h01]
    · by_cases h10 : p 0 = 1
      · refine ⟨1 + p 1, ⟨by linarith, by linarith⟩, ?_⟩
        rw [unitSquareLoop_of_mem_Icc_12 ⟨by linarith, by linarith⟩]
        ext i; fin_cases i <;> simp [h10]
      · by_cases h11 : p 1 = 1
        · refine ⟨3 - p 0, ⟨by linarith, by linarith⟩, ?_⟩
          rw [unitSquareLoop_of_mem_Icc_23 ⟨by linarith, by linarith⟩]
          ext i; fin_cases i <;> simp [h11]
        · have hp0_0 : p 0 = 0 := by
            by_contra h00; exact hnot ⟨⟨lt_of_le_of_ne hp0_ge (Ne.symm h00),
              lt_of_le_of_ne hp0_le h10⟩, ⟨lt_of_le_of_ne hp1_ge (Ne.symm h01),
              lt_of_le_of_ne hp1_le h11⟩⟩
          refine ⟨4 - p 1, ⟨by linarith, by linarith⟩, ?_⟩
          rw [unitSquareLoop_of_mem_Icc_34 ⟨by linarith, by linarith⟩]
          ext i; fin_cases i <;> simp [hp0_0]

/-- `unitSquareLoop` is continuous on `[0, 4]`. -/
theorem continuousOn_unitSquareLoop : ContinuousOn unitSquareLoop (Icc 0 4) := by
  have hpair {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t ↦ !₂[f t, g t]) := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> simpa using ‹_›)
  have hc02 : ContinuousOn unitSquareLoop (Icc 0 2) := by
    rw [← Icc_union_Icc_eq_Icc zero_le_one one_le_two]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
      ⟨(hpair continuous_id continuous_const).continuousOn.congr
        fun _ (ht : _ ∈ Icc 0 1) ↦ unitSquareLoop_of_le_one ht.2,
      (hpair continuous_const (continuous_id.sub continuous_const)).continuousOn.congr
        fun _ (ht : _ ∈ Icc 1 2) ↦ unitSquareLoop_of_mem_Icc_12 ht⟩
  have hc24 : ContinuousOn unitSquareLoop (Icc 2 4) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
      ⟨(hpair (continuous_const.sub continuous_id) continuous_const).continuousOn.congr
        fun _ (ht : _ ∈ Icc 2 3) ↦ unitSquareLoop_of_mem_Icc_23 ht,
      (hpair continuous_const (continuous_const.sub continuous_id)).continuousOn.congr
        fun _ (ht : _ ∈ Icc 3 4) ↦ unitSquareLoop_of_mem_Icc_34 ht⟩
  rw [← Icc_union_Icc_eq_Icc zero_le_two (by norm_num : (2 : ℝ) ≤ 4)]
  exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hc02, hc24⟩

/-- `unitSquareLoop` is injective on `(0, 4)`. -/
theorem injOn_unitSquareLoop_Ioo : InjOn unitSquareLoop (Ioo 0 4) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  have hc1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
  dsimp only [unitSquareLoop] at hc0 hc1
  split_ifs at hc0 hc1 with h1 h2 h3 h4 h5 h6 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  all_goals linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]

/-- `unitSquareLoop` is a `1`-convex curve on `[0, 4]`. -/
theorem isNConvexCurve_unitSquareLoop : IsNConvexCurve 1 0 4 unitSquareLoop := by
  rw [isNConvexCurve_one_iff]; refine ⟨by norm_num, continuousOn_unitSquareLoop, ?_⟩
  rw [isConvexCurveArc_iff]
  exact ⟨unitHalfOpenSquare, convex_unitHalfOpenSquare, image_unitSquareLoop_Icc_zero_four.le⟩

/-- Exact length of the image of `unitSquareLoop` under any `2 × 2` real matrix `A`:
`2 * (‖A e₀‖ + ‖A e₁‖)`. -/
theorem curveLength_comp_matrix_unitSquareLoop (A : Matrix (Fin 2) (Fin 2) ℝ) :
    curveLength ((Icc 0 4).domRestrict (fun t ↦ Matrix.toEuclideanLin A (unitSquareLoop t))) =
      ENNReal.ofReal (2 * (‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖ +
        ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖)) := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let τ : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
  have hτ_mono : StrictMono τ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [τ] <;> norm_num
  have hseg (u v : ℝ) (huv : u ≤ v) (p w : EuclideanSpace ℝ (Fin 2))
      (h : ∀ t ∈ Icc u v, unitSquareLoop t = p + (t - u) • w) :
      curveLength ((Icc u v).domRestrict (fun t ↦ Matrix.toEuclideanLin A (unitSquareLoop t))) =
        ENNReal.ofReal ((v - u) * ‖Matrix.toEuclideanLin A w‖) :=
    curveLength_domRestrict_affine_segment huv _ (Matrix.toEuclideanLin A p)
      (Matrix.toEuclideanLin A w) fun t ht ↦ by rw [h t ht, map_add, map_smul]
  have hv0 := hseg 0 1 zero_le_one 0 e₀ fun t ht ↦ by
    rw [unitSquareLoop_of_le_one ht.2, sub_zero, zero_add]; ext i; fin_cases i <;> simp [e₀]
  have hv1 := hseg 1 2 one_le_two e₀ e₁ fun t ht ↦ by
    rw [unitSquareLoop_of_mem_Icc_12 ht]; ext i; fin_cases i <;> simp [e₀, e₁]
  have hv2 := hseg 2 3 (by norm_num) (e₀ + e₁) (-e₀) fun t ht ↦ by
    rw [unitSquareLoop_of_mem_Icc_23 ht]; ext i; fin_cases i <;> simp [e₀, e₁]; ring
  have hv3 := hseg 3 4 (by norm_num) e₁ (-e₁) fun t ht ↦ by
    rw [unitSquareLoop_of_mem_Icc_34 ht]; ext i; fin_cases i <;> simp [e₁]; ring
  rw [show Icc (0 : ℝ) 4 = Icc (τ 0) (τ (Fin.last 4)) by rfl,
    curveLength_domRestrict_partition _ hτ_mono, Fin.sum_univ_four,
    show Icc (τ (0 : Fin 4).castSucc) (τ (0 : Fin 4).succ) = Icc 0 1 from rfl,
    show Icc (τ (1 : Fin 4).castSucc) (τ (1 : Fin 4).succ) = Icc 1 2 from rfl,
    show Icc (τ (2 : Fin 4).castSucc) (τ (2 : Fin 4).succ) = Icc 2 3 from rfl,
    show Icc (τ (3 : Fin 4).castSucc) (τ (3 : Fin 4).succ) = Icc 3 4 from rfl,
    hv0, hv1, hv2, hv3]
  simp_rw [map_neg, norm_neg]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Positive witness: on any nondegenerate interval `[a, b]` (`a < b`), the unit-circle
parametrization `t ↦ !₂[cos t, sin t]` is `1`-convex. -/
theorem isNConvexCurve_unitCircleArc {a b : ℝ} (hab : a < b) :
    IsNConvexCurve 1 a b (fun t ↦ !₂[Real.cos t, Real.sin t]) := by
  rw [isNConvexCurve_one_iff]
  have hcont : ContinuousOn (fun t ↦ !₂[Real.cos t, Real.sin t]) (Icc a b) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])).continuousOn
  refine ⟨hab, hcont, isConvexCurveArc_iff.mpr ⟨Metric.closedBall 0 1, convex_closedBall _ _, ?_⟩⟩
  rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
  rintro _ ⟨t, _, rfl⟩; rw [Metric.mem_sphere, dist_zero_right]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  simpa [sq] using Real.cos_sq_add_sin_sq t

/-- Negative witness: the sine graph `t ↦ !₂[t, sin t]` over `[0, 2π]` is not a single convex
curve arc. -/
theorem not_isConvexCurveArc_sinWave :
    ¬ IsConvexCurveArc ((fun t ↦ !₂[t, Real.sin t]) '' Icc 0 (2 * Real.pi)) := by
  rw [isConvexCurveArc_iff]; rintro ⟨K, hK, hsub⟩
  have h0_mem : !₂[(0 : ℝ), 0] ∈ frontier K := by simpa using hsub ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩
  have hpi_mem : !₂[Real.pi, 0] ∈ frontier K := by
    simpa using hsub ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, rfl⟩
  have h2pi_mem : !₂[2 * Real.pi, 0] ∈ frontier K := by
    simpa using hsub ⟨2 * Real.pi, ⟨by positivity, le_rfl⟩, rfl⟩
  have htop_fr : !₂[Real.pi / 2, 1] ∈ frontier K := by
    simpa [Real.sin_pi_div_two] using
      hsub ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, rfl⟩
  have hbot_mem : !₂[3 * Real.pi / 2, -1] ∈ closure K := by
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    simpa [hsin] using (hsub ⟨3 * Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, rfl⟩).1
  by_cases hKint : (interior K).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hKint
    have hex_zero : ∃ r ∈ interior K, r 1 = 0 := by
      rcases lt_trichotomy (q₀ 1) 0 with hneg | hzero | hpos
      · have hden : 0 < 1 - q₀ 1 := by linarith
        let t := (-q₀ 1) / (1 - q₀ 1); have := div_mul_cancel₀ (-q₀ 1) hden.ne'
        exact ⟨(1 - t) • q₀ + t • !₂[Real.pi / 2, 1], hK.combo_interior_closure_mem_interior hq₀
          htop_fr.1 (sub_pos.mpr ((div_lt_one hden).mpr (by linarith)))
          (div_nonneg (by linarith) hden.le) (sub_add_cancel _ _),
          by change (1 - t) * q₀ 1 + t * 1 = 0; linarith⟩
      · exact ⟨q₀, hq₀, hzero⟩
      · have hden : 0 < q₀ 1 + 1 := by linarith
        let t := q₀ 1 / (q₀ 1 + 1); have := div_mul_cancel₀ (q₀ 1) hden.ne'
        exact ⟨(1 - t) • q₀ + t • !₂[3 * Real.pi / 2, -1], hK.combo_interior_closure_mem_interior
          hq₀ hbot_mem (sub_pos.mpr ((div_lt_one hden).mpr (by linarith)))
          (div_nonneg hpos.le hden.le) (sub_add_cancel _ _),
          by change (1 - t) * q₀ 1 + t * (-1) = 0; linarith⟩
    obtain ⟨r, hr_int, hr1⟩ := hex_zero
    have hhit {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ closure K) (hq1 : q 1 = 0) {μ : ℝ}
        (h0 : 0 < μ) (h1 : μ < 1) (h0eq : (1 - μ) * r 0 + μ * q 0 = Real.pi) : False := by
      have hcomb : (1 - μ) • r + μ • q = !₂[Real.pi, 0] := by
        ext i; fin_cases i
        · exact h0eq
        · change (1 - μ) * r 1 + μ * q 1 = 0; rw [hr1, hq1]; ring
      exact hpi_mem.2 (hcomb ▸ hK.combo_interior_closure_mem_interior hr_int hq
        (sub_pos.mpr h1) h0.le (sub_add_cancel _ _))
    rcases lt_trichotomy (r 0) Real.pi with hlt | heq | hgt
    · have hden : 0 < 2 * Real.pi - r 0 := by linarith [Real.pi_pos]
      have := div_mul_cancel₀ (Real.pi - r 0) hden.ne'
      exact hhit h2pi_mem.1 rfl (div_pos (sub_pos.mpr hlt) hden)
        ((div_lt_one hden).mpr (by linarith [Real.pi_pos]))
        (by change (1 - (Real.pi - r 0) / (2 * Real.pi - r 0)) * r 0 +
          (Real.pi - r 0) / (2 * Real.pi - r 0) * (2 * Real.pi) = Real.pi; linarith)
    · exact hpi_mem.2 ((by ext i; fin_cases i <;> [exact heq; exact hr1] : r = !₂[Real.pi, 0]) ▸
        hr_int)
    · have hden : 0 < r 0 := Real.pi_pos.trans hgt
      have := div_mul_cancel₀ (r 0 - Real.pi) hden.ne'
      exact hhit h0_mem.1 rfl (div_pos (sub_pos.mpr hgt) hden)
        ((div_lt_one hden).mpr (sub_lt_self _ Real.pi_pos))
        (by change (1 - (r 0 - Real.pi) / r 0) * r 0 + (r 0 - Real.pi) / r 0 * 0 = Real.pi
            linarith)
  · rw [not_nonempty_iff_eq_empty] at hKint
    have hK_ne : K.Nonempty := by
      by_contra hKe; rw [not_nonempty_iff_eq_empty.mp hKe, frontier_empty] at h0_mem; exact h0_mem
    obtain ⟨x₀, w, _, hspan⟩ := frontier_subset_span_of_interior_empty hK hKint hK_ne
    obtain ⟨r₀, hr₀⟩ := Submodule.mem_span_singleton.mp (hspan _ h0_mem)
    obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp (hspan _ hpi_mem)
    obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp (hspan _ htop_fr)
    have hdiff1 : (r₁ - r₀) • w = !₂[Real.pi, 0] := by
      rw [sub_smul, hr₁, hr₀]; ext i; fin_cases i <;> simp
    have hdiff2 : (r₂ - r₀) • w = !₂[Real.pi / 2, 1] := by
      rw [sub_smul, hr₂, hr₀]; ext i; fin_cases i <;> simp
    have hc10 : (r₁ - r₀) * w 0 = Real.pi := by simpa using congrArg (· 0) hdiff1
    have hc11 : (r₁ - r₀) * w 1 = 0 := by simpa using congrArg (· 1) hdiff1
    have hc21 : (r₂ - r₀) * w 1 = 1 := by simpa using congrArg (· 1) hdiff2
    have hw1 : w 1 = 0 := (mul_eq_zero.mp hc11).resolve_left fun h ↦ by
      rw [h, zero_mul] at hc10; exact Real.pi_pos.ne' hc10.symm
    rw [hw1, mul_zero] at hc21; norm_num at hc21

/-- Sharpness witness: for every `K ≥ 1`, the translated diagonal `t ↦ !₂[t, t + (2K)⁻¹]` on
`[0, 1]` hits `2 * K + 1` unit lattice tiles while having curve length `√2`. -/
theorem latticeTileIntersectionCount_translatedDiagonal {K : ℕ} (hK : 0 < K) :
    latticeTileIntersectionCount 1 0 K
        ((fun t : ℝ ↦ !₂[t, t + (2 * (K : ℝ))⁻¹]) '' Icc 0 1) = 2 * K + 1 ∧
      curveLength ((Icc 0 1).domRestrict
        (fun t : ℝ ↦ !₂[t, t + (2 * (K : ℝ))⁻¹])) = ENNReal.ofReal (Real.sqrt 2) := by
  classical
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, t + (2 * (K : ℝ))⁻¹]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  let A := Finset.image (fun j : ℕ ↦ ![(j : ℤ), (j : ℤ)]) (Finset.range (K + 1))
  let B := Finset.image (fun j : ℕ ↦ ![(j : ℤ), (j : ℤ) + 1]) (Finset.range K)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hkA
    obtain ⟨j₂, _, hj2⟩ := Finset.mem_image.mp hkB
    have h0 := congrFun hj2 0; have h1 := congrFun hj2 1; simp at h0 h1; omega
  have hA_card : A.card = K + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by have h0 := congrFun h 0; simp at h0; omega,
      Finset.card_range]
  have hB_card : B.card = K := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by have h0 := congrFun h 0; simp at h0; omega,
      Finset.card_range]
  have hpre (t : ℝ) : (K : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ (γ t) -
      Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 =
        !₂[(K : ℝ) * t, (K : ℝ) * t + 1 / 2] := by
    rw [inv_one, map_zero, sub_zero, toEuclideanLin_one_apply]
    ext i; fin_cases i
    · simp [γ, PiLp.smul_apply, smul_eq_mul]
    · change (K : ℝ) * (t + (2 * (K : ℝ))⁻¹) = (K : ℝ) * t + 1 / 2
      field_simp [hK_ne]
  have hmem_tile (t : ℝ) (k : Fin 2 → ℤ) :
      γ t ∈ latticeTile 1 0 K k ↔ k 0 = ⌊(K : ℝ) * t⌋ ∧ k 1 = ⌊(K : ℝ) * t + 1 / 2⌋ := by
    rw [mem_latticeTile_iff (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0) hK, hpre t]
    exact ⟨fun h ↦ ⟨(h 0).symm, (h 1).symm⟩, fun ⟨hk0, hk1⟩ i ↦ by
      fin_cases i <;> [exact hk0.symm; exact hk1.symm]⟩
  have hset_eq : latticeTileSet 1 0 K (γ '' Icc 0 1) = (A ∪ B : Finset (Fin 2 → ℤ)) := by
    ext k; simp only [mem_latticeTileSet_iff, Set.Nonempty, mem_inter_iff, mem_image,
      Finset.mem_coe, Finset.mem_union, A, B, Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨_, hkt, t, ht, rfl⟩; rw [hmem_tile] at hkt
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · left; refine ⟨K, Nat.lt_succ_self K, ?_⟩
        have hfl : ⌊(K : ℝ) * 1 + 1 / 2⌋ = (K : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        ext i; fin_cases i <;> [simpa using hkt.1.symm; exact (hkt.2.trans hfl).symm]
      · have hj_nn := Int.floor_nonneg.mpr (mul_nonneg hK_pos.le ht.1)
        have hj_lt := Int.floor_lt.mpr (by exact_mod_cast (by nlinarith : (K : ℝ) * t < K))
        let j := ⌊(K : ℝ) * t⌋.toNat
        have hj_eq : (j : ℤ) = ⌊(K : ℝ) * t⌋ := Int.toNat_of_nonneg hj_nn
        have hfl_lo : (j : ℝ) ≤ (K : ℝ) * t := by exact_mod_cast hj_eq ▸ Int.floor_le _
        have hfl_hi : (K : ℝ) * t < (j : ℝ) + 1 := by
          exact_mod_cast hj_eq ▸ Int.lt_floor_add_one _
        by_cases hhalf : (K : ℝ) * t < (j : ℝ) + 1 / 2
        · left; refine ⟨j, by omega, ?_⟩
          have hfl1 : ⌊(K : ℝ) * t + 1 / 2⌋ = (j : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          ext i; fin_cases i <;> [simpa [hj_eq] using hkt.1.symm; simpa [← hfl1] using hkt.2.symm]
        · push Not at hhalf; right; refine ⟨j, by omega, ?_⟩
          have hfl1 : ⌊(K : ℝ) * t + 1 / 2⌋ = (j : ℤ) + 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          ext i; fin_cases i <;> [simpa [hj_eq] using hkt.1.symm; simpa [← hfl1] using hkt.2.symm]
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · let t := (j : ℝ) / (K : ℝ); have hmul : (K : ℝ) * t = (j : ℝ) := mul_div_cancel₀ _ hK_ne
        have hfl : ⌊(K : ℝ) * t + 1 / 2⌋ = (j : ℤ) := by
          rw [hmul]; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        refine ⟨γ t, ⟨(hmem_tile t _).mpr ⟨by simp [hmul], hfl.symm⟩,
          t, ⟨div_nonneg (Nat.cast_nonneg j) hK_pos.le,
            div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ hj) hK_pos.le⟩, rfl⟩⟩
      · let t := ((j : ℝ) + 1 / 2) / (K : ℝ)
        have hmul : (K : ℝ) * t = (j : ℝ) + 1 / 2 := mul_div_cancel₀ _ hK_ne
        have hj1 : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hj
        have hfl0 : ⌊(K : ℝ) * t⌋ = (j : ℤ) := by
          rw [hmul]; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hfl1 : ⌊(K : ℝ) * t + 1 / 2⌋ = (j : ℤ) + 1 := by
          rw [hmul, show (j : ℝ) + 1 / 2 + 1 / 2 = ((j + 1 : ℤ) : ℝ) by push_cast; ring,
            Int.floor_intCast]
        refine ⟨γ t, ⟨(hmem_tile t _).mpr ⟨hfl0.symm, by simpa using hfl1.symm⟩,
          t, ⟨div_nonneg (by positivity) hK_pos.le,
            div_le_one_of_le₀ (by linarith) hK_pos.le⟩, rfl⟩⟩
  refine ⟨?_, ?_⟩
  · rw [latticeTileIntersectionCount_def, hset_eq, Set.ncard_coe_finset,
      Finset.card_union_of_disjoint hdisj, hA_card, hB_card]; omega
  · have hnorm : ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
      rw [Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        Fin.sum_univ_two]; simp; norm_num
    rw [curveLength_domRestrict_affine_segment zero_le_one γ !₂[0, (2 * (K : ℝ))⁻¹] !₂[1, 1]
      (fun t _ ↦ by ext i; fin_cases i <;> [simp [γ]; (simp [γ]; ring)]), hnorm]; norm_num

end UnitSquareAndWitnesses

end Geometry

end
