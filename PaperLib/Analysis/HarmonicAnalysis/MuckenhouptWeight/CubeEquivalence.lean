module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.IndividualWeight
import TauCeti.MeasureTheory.Integral.Average

/-!
# Euclidean Half-Open Cubes and Cube–Ball Equivalence of Muckenhoupt $A_1$ and $A_p$ Weights

This module develops axis-aligned half-open cubes `EuclideanSpace.halfOpenCube x r` in
`EuclideanSpace ℝ (Fin n)` (their measurability, exact Lebesgue volume, metric diameter, nested
inclusions with Euclidean open and closed balls, equivalence with corner-parametrized cubes
$\prod_j [a_j, a_j + \ell)$, and the one-dimensional linear isometry equivalence
`EuclideanSpace.finOneEquiv`), introduces the cube-based Muckenhoupt $A_1$ and $A_p$
characteristics and weight classes on `EuclideanSpace ℝ (Fin n)` with respect to Lebesgue measure,
proves two-sided quantitative constant bounds and exact equivalences between cube-based and
ball-based $A_1$ and $A_p$ weights in positive dimension, establishes one-dimensional transfer
equivalences along `EuclideanSpace.finOneEquiv`, and provides nontrivial positive and negative
witnesses.

## Main declarations

* `EuclideanSpace.halfOpenCube`, `EuclideanSpace.measurableSet_halfOpenCube`,
  `EuclideanSpace.volume_halfOpenCube`, `EuclideanSpace.diam_halfOpenCube`,
  `EuclideanSpace.ball_subset_halfOpenCube`, `EuclideanSpace.halfOpenCube_subset_closedBall`,
  `EuclideanSpace.halfOpenCube_subset_ball`, `EuclideanSpace.setOf_Ico_eq_halfOpenCube`,
  `EuclideanSpace.exists_pos_halfOpenCube_iff`, `EuclideanSpace.iSup_halfOpenCube_eq_iSup_Ico`:
  axis-aligned half-open cubes in `EuclideanSpace ℝ (Fin n)`, geometry, volume, and corner
  reparametrization.
* `EuclideanSpace.finOneEquiv`, `EuclideanSpace.measurePreserving_finOneEquiv`: canonical 1D
  linear isometry equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ` and volume preservation.
* `MeasureTheory.IsCubeMuckenhouptOneWith`, `MeasureTheory.cubeMuckenhouptOneConst`,
  `MeasureTheory.IsCubeMuckenhouptOne`, `MeasureTheory.cubeMuckenhouptConst`,
  `MeasureTheory.IsCubeMuckenhouptWeight`: cube-based $A_1$ and $A_p$ characteristics and weights.
* `MeasureTheory.cubeMuckenhouptOneConst_le_mul_muckenhouptOneConst`,
  `MeasureTheory.muckenhouptOneConst_le_mul_cubeMuckenhouptOneConst`,
  `MeasureTheory.isCubeMuckenhouptOne_iff_isMuckenhouptOne`,
  `MeasureTheory.cubeMuckenhouptConst_le_mul_muckenhouptConst`,
  `MeasureTheory.muckenhouptConst_le_mul_cubeMuckenhouptConst`,
  `MeasureTheory.isCubeMuckenhouptWeight_iff_isMuckenhouptWeight`: quantitative two-sided constant
  bounds and exact equivalences between cube-based and ball-based $A_1$ and $A_p$ classes.
* `MeasureTheory.muckenhouptOneConst_comp_finOneEquiv`,
  `MeasureTheory.isMuckenhouptOne_comp_finOneEquiv_iff`,
  `MeasureTheory.muckenhouptConst_comp_finOneEquiv`,
  `MeasureTheory.isMuckenhouptWeight_comp_finOneEquiv_iff`: 1D transfer identities and
  equivalences along `EuclideanSpace.finOneEquiv`.
* `MeasureTheory.exists_isCubeMuckenhouptOne`, `MeasureTheory.exists_not_isCubeMuckenhouptOne`,
  `MeasureTheory.exists_isCubeMuckenhouptWeight`,
  `MeasureTheory.exists_not_isCubeMuckenhouptWeight`: nontrivial witnesses on
  `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace EuclideanSpace

/-! ### 1. Axis-Aligned Half-Open Cubes and 1D Linear Isometry Equivalence -/

section HalfOpenCube

/-- Axis-aligned half-open cube $\prod_{j = 0}^{n - 1} [x_j - r, x_j + r)$ in
`EuclideanSpace ℝ (Fin n)` with center `x` and half-sidelength `r`. -/
def halfOpenCube {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ j, -r ≤ y j - x j ∧ y j - x j < r}

/-- Definitional unfolding of `EuclideanSpace.halfOpenCube`. -/
theorem halfOpenCube_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    halfOpenCube x r = {y | ∀ j, -r ≤ y j - x j ∧ y j - x j < r} := rfl

@[simp, grind =]
theorem mem_halfOpenCube {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    y ∈ halfOpenCube x r ↔ ∀ j, -r ≤ y j - x j ∧ y j - x j < r := Iff.rfl

/-- The center `x` belongs to `halfOpenCube x r` whenever `0 < r`. -/
theorem mem_halfOpenCube_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    x ∈ halfOpenCube x r :=
  fun _ ↦ ⟨by linarith, by linarith⟩

private lemma setOf_Ico_preimage_toLp {n : ℕ} (a b : Fin n → ℝ) :
    {y : EuclideanSpace ℝ (Fin n) | ∀ j, a j ≤ y j ∧ y j < b j} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' (univ.pi fun j : Fin n ↦ Ico (a j) (b j)) := by
  ext y; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ico]; rfl

private lemma volume_setOf_Ico_euclidean {n : ℕ} (a b : Fin n → ℝ) :
    volume {y : EuclideanSpace ℝ (Fin n) | ∀ j, a j ≤ y j ∧ y j < b j} =
      ∏ j : Fin n, ENNReal.ofReal (b j - a j) := by
  rw [setOf_Ico_preimage_toLp,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]

/-- Reparametrization of `halfOpenCube x r` as the corner-based half-open cube with lower corner
`j ↦ x j - r` and sidelength `2 * r`. -/
theorem halfOpenCube_eq_setOf_Ico {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    halfOpenCube x r = {y | ∀ j, x j - r ≤ y j ∧ y j < (x j - r) + 2 * r} := by
  ext y; simp only [mem_halfOpenCube, mem_ofPred_eq]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Reparametrization of any corner-based half-open axis-aligned cube
`{y | ∀ j, a j ≤ y j ∧ y j < a j + ℓ}` as `halfOpenCube x (ℓ / 2)` with center
`x j = a j + ℓ / 2`. -/
theorem setOf_Ico_eq_halfOpenCube {n : ℕ} (a : Fin n → ℝ) (ℓ : ℝ) :
    {y : EuclideanSpace ℝ (Fin n) | ∀ j, a j ≤ y j ∧ y j < a j + ℓ} =
      halfOpenCube (WithLp.toLp 2 fun j ↦ a j + ℓ / 2) (ℓ / 2) := by
  ext y; simp only [mem_ofPred_eq, mem_halfOpenCube]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Equivalence between nondegenerate center-parametrized half-open cubes (`0 < r`) and
corner-parametrized half-open axis-aligned cubes (`0 < ℓ`). -/
theorem exists_pos_halfOpenCube_iff {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) :
    (∃ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Q = halfOpenCube x r) ↔
      ∃ (a : Fin n → ℝ) (ℓ : ℝ), 0 < ℓ ∧ Q = {y | ∀ j, a j ≤ y j ∧ y j < a j + ℓ} := by
  refine ⟨fun ⟨x, r, hr, hQ⟩ ↦ ⟨fun j ↦ x j - r, 2 * r, by positivity, ?_⟩,
    fun ⟨a, ℓ, hℓ, hQ⟩ ↦ ⟨WithLp.toLp 2 fun j ↦ a j + ℓ / 2, ℓ / 2, half_pos hℓ, ?_⟩⟩
  · rw [hQ, halfOpenCube_eq_setOf_Ico]
  · rw [hQ, setOf_Ico_eq_halfOpenCube]

/-- Supremum invariance between center-parametrized half-open cubes (`0 < r`) and
corner-parametrized half-open axis-aligned cubes (`0 < ℓ`). -/
theorem iSup_halfOpenCube_eq_iSup_Ico {n : ℕ} {α : Type*} [CompleteLattice α]
    (F : Set (EuclideanSpace ℝ (Fin n)) → α) :
    (⨆ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r), F (halfOpenCube x r)) =
      ⨆ (a : Fin n → ℝ) (ℓ : ℝ) (_ : 0 < ℓ), F {y | ∀ j, a j ≤ y j ∧ y j < a j + ℓ} := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x r ↦ iSup_le fun hr ↦ ?_
    rw [halfOpenCube_eq_setOf_Ico]
    exact le_iSup₂_of_le (fun j ↦ x j - r) (2 * r)
      (le_iSup (fun _ : 0 < 2 * r ↦ F {y | ∀ j, x j - r ≤ y j ∧ y j < (x j - r) + 2 * r})
        (by positivity))
  · refine iSup₂_le fun a ℓ ↦ iSup_le fun hℓ ↦ ?_
    rw [setOf_Ico_eq_halfOpenCube]
    exact le_iSup₂_of_le (WithLp.toLp 2 fun j ↦ a j + ℓ / 2) (ℓ / 2)
      (le_iSup (fun _ : 0 < ℓ / 2 ↦ _) (half_pos hℓ))

/-- Every half-open cube `halfOpenCube x r` in `EuclideanSpace ℝ (Fin n)` is Borel measurable. -/
theorem measurableSet_halfOpenCube {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    MeasurableSet (halfOpenCube x r) := by
  rw [halfOpenCube_eq_setOf_Ico, setOf_Ico_preimage_toLp]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable

/-- Exact Lebesgue volume of `halfOpenCube x r` (`0 ≤ r`) in `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_halfOpenCube {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (halfOpenCube x r) = ENNReal.ofReal ((2 * r) ^ n) := by
  rw [halfOpenCube_eq_setOf_Ico, volume_setOf_Ico_euclidean]
  have hsub : ∀ j : Fin n, x j - r + 2 * r - (x j - r) = 2 * r := fun _ ↦ by ring
  simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg zero_le_two hr)]

/-- Every open Euclidean ball `ball x r` is contained in `halfOpenCube x r`. -/
theorem ball_subset_halfOpenCube {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ball x r ⊆ halfOpenCube x r := fun y hy j ↦ by
  have hj : |y j - x j| < r := by
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (y - x) j).trans_lt (by simpa [dist_eq_norm] using mem_ball.mp hy)
  exact ⟨(abs_lt.mp hj).1.le, (abs_lt.mp hj).2⟩

/-- Every half-open cube `halfOpenCube x r` (`0 ≤ r`) is contained in the closed Euclidean ball
`closedBall x (√n * r)`. -/
theorem halfOpenCube_subset_closedBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) :
    halfOpenCube x r ⊆ closedBall x (Real.sqrt n * r) := fun y hy ↦ by
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ j : Fin n, ‖(y - x) j‖ ^ 2 ≤ (n : ℝ) * r ^ 2 := by
    calc ∑ j : Fin n, ‖(y - x) j‖ ^ 2
      _ ≤ ∑ _j : Fin n, r ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hj := hy j
          have habs : ‖(y - x) j‖ ≤ r := by
            simpa [Real.norm_eq_abs] using abs_le.mpr ⟨hj.1, hj.2.le⟩
          nlinarith [norm_nonneg ((y - x) j)]
      _ = (n : ℝ) * r ^ 2 := by simp
  calc Real.sqrt (∑ j : Fin n, ‖(y - x) j‖ ^ 2)
    _ ≤ Real.sqrt ((n : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt n * r := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hr]

/-- In positive dimension (`[NeZero n]`), every half-open cube `halfOpenCube x r` (`0 < r`) is
contained in the open Euclidean ball `ball x (2 * √n * r)`. -/
theorem halfOpenCube_subset_ball {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    halfOpenCube x r ⊆ ball x (2 * Real.sqrt n * r) := by
  have hn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  exact (halfOpenCube_subset_closedBall x hr.le).trans (closedBall_subset_ball (by nlinarith))

/-- In positive dimension (`[NeZero n]`), the metric diameter of `halfOpenCube x r` (`0 ≤ r`)
equals `2 * √n * r`. -/
theorem diam_halfOpenCube {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) :
    Metric.diam (halfOpenCube x r) = 2 * Real.sqrt n * r := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦ ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ j : Fin n, ‖(y - z) j‖ ^ 2 ≤ (n : ℝ) * (2 * r) ^ 2 := by
      calc ∑ j : Fin n, ‖(y - z) j‖ ^ 2
        _ ≤ ∑ _j : Fin n, (2 * r) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hyj := hy j; have hzj := hz j
            have habs : ‖(y - z) j‖ ≤ 2 * r := by
              simpa [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith [norm_nonneg ((y - z) j)]
        _ = (n : ℝ) * (2 * r) ^ 2 := by simp
    calc Real.sqrt (∑ j : Fin n, ‖(y - z) j‖ ^ 2)
      _ ≤ Real.sqrt ((n : ℝ) * (2 * r) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt n * r := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]; ring
  · rcases hr.eq_or_lt with rfl | hr_pos
    · rw [mul_zero]; exact Metric.diam_nonneg
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
      let δ : ℝ := min r (ε / (2 * Real.sqrt n))
      have hδ_pos : 0 < δ := lt_min hr_pos (div_pos hε (by positivity))
      have hδ_le_r : δ ≤ r := min_le_left _ _
      have hδ_eps : Real.sqrt n * δ < ε := by
        calc Real.sqrt n * δ ≤ Real.sqrt n * (ε / (2 * Real.sqrt n)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hn.le
          _ = ε / 2 := by field_simp [hn.ne']
          _ < ε := half_lt_self hε
      let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ x j - r
      let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ x j + r - δ
      have hy : y ∈ halfOpenCube x r := fun j ↦ by
        dsimp only [y]; exact ⟨by linarith, by linarith⟩
      have hz : z ∈ halfOpenCube x r := fun j ↦ by
        dsimp only [z]; exact ⟨by linarith, by linarith⟩
      have hbdd : Bornology.IsBounded (halfOpenCube x r) :=
        isBounded_closedBall.subset (halfOpenCube_subset_closedBall x hr_pos.le)
      have hdist : dist y z = 2 * Real.sqrt n * r - Real.sqrt n * δ := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have hcoord : ∀ j : Fin n, ‖(y - z) j‖ ^ 2 = (2 * r - δ) ^ 2 := fun j ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          dsimp only [y, z]
          ring
        simp_rw [hcoord]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by linarith)]
        ring
      have hle := Metric.dist_le_diam_of_mem hbdd hy hz
      linarith

end HalfOpenCube

section FinOneEquiv

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ` via
evaluation at coordinate `0`. -/
noncomputable def finOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    change |x 0| = ‖x‖
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- Definitional unfolding of `EuclideanSpace.finOneEquiv`. -/
theorem finOneEquiv_def : ⇑finOneEquiv = fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := rfl

@[simp, grind =]
theorem finOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) : finOneEquiv x = x 0 := rfl

@[simp, grind =]
theorem finOneEquiv_symm_apply (t : ℝ) : finOneEquiv.symm t = WithLp.toLp 2 fun _ ↦ t := rfl

/-- `EuclideanSpace.finOneEquiv` preserves Lebesgue measure between `EuclideanSpace ℝ (Fin 1)` and
`ℝ`. -/
theorem measurePreserving_finOneEquiv : MeasurePreserving finOneEquiv volume volume :=
  finOneEquiv.measurePreserving

end FinOneEquiv

end EuclideanSpace

namespace MeasureTheory

/-! ### 2. Cube-Based Muckenhoupt $A_1$ and $A_p$ Characteristics and Weights -/

section CubeDefinitions

/-- A weight `w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞` satisfies the cube Muckenhoupt $A_1$ condition
with constant `C : ℝ≥0` if on every half-open cube `Q = halfOpenCube x r` (`0 < r`),
`⨍⁻_Q w ≤ C * essInf_Q w`. -/
def IsCubeMuckenhouptOneWith {n : ℕ} (C : ℝ≥0) (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
    ⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume ≤
      (C : ℝ≥0∞) * essInf w (volume.restrict (EuclideanSpace.halfOpenCube x r))

/-- Definitional unfolding of `MeasureTheory.IsCubeMuckenhouptOneWith`. -/
theorem isCubeMuckenhouptOneWith_def {n : ℕ} (C : ℝ≥0) (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsCubeMuckenhouptOneWith C w =
      (∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume ≤
          (C : ℝ≥0∞) * essInf w (volume.restrict (EuclideanSpace.halfOpenCube x r))) := rfl

@[simp, grind =]
theorem isCubeMuckenhouptOneWith_iff {n : ℕ} {C : ℝ≥0} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    IsCubeMuckenhouptOneWith C w ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume ≤
          (C : ℝ≥0∞) * essInf w (volume.restrict (EuclideanSpace.halfOpenCube x r)) := Iff.rfl

/-- Monotonicity of `IsCubeMuckenhouptOneWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsCubeMuckenhouptOneWith.mono {n : ℕ} {C₁ C₂ : ℝ≥0}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : IsCubeMuckenhouptOneWith C₁ w) (hC : C₁ ≤ C₂) : IsCubeMuckenhouptOneWith C₂ w :=
  fun x _ hr ↦ (h x hr).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)

/-- Almost-everywhere congruence of `IsCubeMuckenhouptOneWith`. -/
theorem IsCubeMuckenhouptOneWith.congr_ae {n : ℕ} {C : ℝ≥0}
    {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : IsCubeMuckenhouptOneWith C w₁) (heq : w₁ =ᵐ[volume] w₂) :
    IsCubeMuckenhouptOneWith C w₂ := fun x r hr ↦ by
  have hr_ae : w₁ =ᵐ[volume.restrict (EuclideanSpace.halfOpenCube x r)] w₂ :=
    ae_restrict_of_ae heq
  rw [← laverage_congr hr_ae, ← essInf_congr_ae hr_ae]
  exact h x hr

/-- The cube-based Muckenhoupt $A_1$ characteristic on `EuclideanSpace ℝ (Fin n)`:
`sup_{x, r > 0} (⨍⁻_{halfOpenCube x r} w) * (essInf_{halfOpenCube x r} w)⁻¹`. -/
noncomputable def cubeMuckenhouptOneConst {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
    (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume) *
      (essInf w (volume.restrict (EuclideanSpace.halfOpenCube x r)))⁻¹

/-- Definitional unfolding of `MeasureTheory.cubeMuckenhouptOneConst`. -/
theorem cubeMuckenhouptOneConst_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    cubeMuckenhouptOneConst w =
      ⨆ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume) *
          (essInf w (volume.restrict (EuclideanSpace.halfOpenCube x r)))⁻¹ := rfl

/-- Every half-open cube `halfOpenCube x r` (`0 < r`) has $A_1$ ratio at most
`cubeMuckenhouptOneConst w`. -/
theorem mul_essInf_inv_le_cubeMuckenhouptOneConst {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume) *
        (essInf w (volume.restrict (EuclideanSpace.halfOpenCube x r)))⁻¹ ≤
      cubeMuckenhouptOneConst w :=
  le_iSup₂_of_le x r (le_iSup (fun _ : 0 < r ↦ _) hr)

/-- Universal cube-ratio bound characterization of `MeasureTheory.cubeMuckenhouptOneConst`. -/
theorem cubeMuckenhouptOneConst_le_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {K : ℝ≥0∞} :
    cubeMuckenhouptOneConst w ≤ K ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume) *
          (essInf w (volume.restrict (EuclideanSpace.halfOpenCube x r)))⁻¹ ≤ K :=
  ⟨fun h x _ hr ↦ (mul_essInf_inv_le_cubeMuckenhouptOneConst w x hr).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup_le fun hr ↦ h x hr⟩

/-- Almost-everywhere congruence of `cubeMuckenhouptOneConst`. -/
theorem cubeMuckenhouptOneConst_congr_ae {n : ℕ} {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (heq : w₁ =ᵐ[volume] w₂) :
    cubeMuckenhouptOneConst w₁ = cubeMuckenhouptOneConst w₂ := by
  rw [cubeMuckenhouptOneConst_def, cubeMuckenhouptOneConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hr_ae : w₁ =ᵐ[volume.restrict (EuclideanSpace.halfOpenCube x r)] w₂ :=
    ae_restrict_of_ae heq
  rw [laverage_congr hr_ae, essInf_congr_ae hr_ae]

/-- If `IsCubeMuckenhouptOneWith C w` holds, then `cubeMuckenhouptOneConst w ≤ C`. -/
theorem cubeMuckenhouptOneConst_le_of_isCubeMuckenhouptOneWith {n : ℕ} {C : ℝ≥0}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (h : IsCubeMuckenhouptOneWith C w) :
    cubeMuckenhouptOneConst w ≤ C := by
  refine cubeMuckenhouptOneConst_le_iff.mpr fun x r hr ↦ ?_
  let Q := EuclideanSpace.halfOpenCube x r
  have hQ : ⨍⁻ y in Q, w y ∂volume ≤ (C : ℝ≥0∞) * essInf w (volume.restrict Q) := h x hr
  rcases eq_or_ne (essInf w (volume.restrict Q)) 0 with he0 | he0
  · have havg0 : ⨍⁻ y in Q, w y ∂volume = 0 :=
      nonpos_iff_eq_zero.mp (by rwa [he0, mul_zero] at hQ)
    rw [havg0, zero_mul]; exact zero_le
  rcases eq_or_ne (essInf w (volume.restrict Q)) ∞ with hetop | hetop
  · rw [hetop, ENNReal.inv_top, mul_zero]; exact zero_le
  · exact (mul_le_mul_left hQ _).trans_eq
      (by rw [mul_assoc, ENNReal.mul_inv_cancel he0 hetop, mul_one])

/-- A weight `w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞` belongs to the cube Muckenhoupt $A_1$ class
`IsCubeMuckenhouptOne` if `w` is Lebesgue-almost everywhere measurable, `0 < w < ∞` almost
everywhere, and `IsCubeMuckenhouptOneWith C w` holds for some `C : ℝ≥0`. -/
def IsCubeMuckenhouptOne {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧
    ∃ C : ℝ≥0, IsCubeMuckenhouptOneWith C w

/-- Definitional unfolding of `MeasureTheory.IsCubeMuckenhouptOne`. -/
theorem isCubeMuckenhouptOne_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsCubeMuckenhouptOne w = (AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧
      ∃ C : ℝ≥0, IsCubeMuckenhouptOneWith C w) := rfl

@[simp, grind =]
theorem isCubeMuckenhouptOne_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    IsCubeMuckenhouptOne w ↔ AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧
      ∃ C : ℝ≥0, IsCubeMuckenhouptOneWith C w := Iff.rfl

/-- Characterization of `IsCubeMuckenhouptOne` via finiteness of `cubeMuckenhouptOneConst`. -/
theorem isCubeMuckenhouptOne_iff_cubeMuckenhouptOneConst_lt_top {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    IsCubeMuckenhouptOne w ↔
      AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧
        cubeMuckenhouptOneConst w < ∞ := by
  rw [isCubeMuckenhouptOne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hw ↦
    ⟨fun ⟨C, hC⟩ ↦
      (cubeMuckenhouptOneConst_le_of_isCubeMuckenhouptOneWith hC).trans_lt ENNReal.coe_lt_top,
    fun hlt ↦ ⟨(cubeMuckenhouptOneConst w).toNNReal, fun x r hr ↦ ?_⟩⟩
  let Q := EuclideanSpace.halfOpenCube x r
  have hQ0 : volume Q ≠ 0 := by
    rw [EuclideanSpace.volume_halfOpenCube x hr.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have : (ae (volume.restrict Q)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hQ0)
  obtain ⟨_, h1, h2⟩ := ((ae_essInf_le (f := w) (μ := volume.restrict Q)).and
    (ae_restrict_of_ae (hw.mono fun _ h ↦ h.2))).exists
  have he_lt : essInf w (volume.restrict Q) < ∞ := h1.trans_lt h2
  have hbd := mul_essInf_inv_le_cubeMuckenhouptOneConst w x hr
  rw [ENNReal.coe_toNNReal hlt.ne]
  rcases eq_or_ne (essInf w (volume.restrict Q)) 0 with he0 | he0
  · rcases eq_or_ne (⨍⁻ y in Q, w y ∂volume) 0 with ha0 | ha0
    · rw [ha0]; exact zero_le
    · rw [he0, ENNReal.inv_zero, ENNReal.mul_top ha0] at hbd
      exact (hlt.ne (top_le_iff.mp hbd)).elim
  · calc ⨍⁻ y in Q, w y ∂volume
      _ = (⨍⁻ y in Q, w y ∂volume) * ((essInf w (volume.restrict Q))⁻¹ *
            essInf w (volume.restrict Q)) := by
          rw [ENNReal.inv_mul_cancel he0 he_lt.ne, mul_one]
      _ = ((⨍⁻ y in Q, w y ∂volume) * (essInf w (volume.restrict Q))⁻¹) *
            essInf w (volume.restrict Q) := (mul_assoc _ _ _).symm
      _ ≤ cubeMuckenhouptOneConst w * essInf w (volume.restrict Q) :=
          mul_le_mul_left hbd _

/-- Finiteness of `cubeMuckenhouptOneConst` characterizes `IsCubeMuckenhouptOne` under
`0 < w < ∞` almost everywhere. -/
theorem cubeMuckenhouptOneConst_lt_top_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw_meas : AEMeasurable w volume) (hw : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    cubeMuckenhouptOneConst w < ∞ ↔ IsCubeMuckenhouptOne w := by
  rw [isCubeMuckenhouptOne_iff_cubeMuckenhouptOneConst_lt_top]
  exact ⟨fun h ↦ ⟨hw_meas, hw, h⟩, fun h ↦ h.2.2⟩

/-- Almost-everywhere congruence of `IsCubeMuckenhouptOne`. -/
theorem IsCubeMuckenhouptOne.congr_ae {n : ℕ} {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : IsCubeMuckenhouptOne w₁) (heq : w₁ =ᵐ[volume] w₂) : IsCubeMuckenhouptOne w₂ := by
  rcases isCubeMuckenhouptOne_iff.mp h with ⟨hm, hpos, C, hC⟩
  exact isCubeMuckenhouptOne_iff.mpr
    ⟨hm.congr heq, by filter_upwards [hpos, heq] with x hx hxw; rwa [← hxw], C, hC.congr_ae heq⟩

/-- The cube-based Muckenhoupt $A_p$ characteristic on `EuclideanSpace ℝ (Fin n)`:
`sup_{x, r > 0} (⨍⁻_Q w) * (⨍⁻_Q w ^ (-1 / (p - 1))) ^ (p - 1)` over `Q = halfOpenCube x r`. -/
noncomputable def cubeMuckenhouptConst {n : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ℝ≥0∞ :=
  ⨆ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
    (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume) *
      (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1)

/-- Definitional unfolding of `MeasureTheory.cubeMuckenhouptConst`. -/
theorem cubeMuckenhouptConst_def {n : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    cubeMuckenhouptConst p w =
      ⨆ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume) *
          (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) :=
  rfl

/-- Every half-open cube `halfOpenCube x r` (`0 < r`) has $A_p$ average product at most
`cubeMuckenhouptConst p w`. -/
theorem mul_rpow_setLAverage_le_cubeMuckenhouptConst {n : ℕ} (p : ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume) *
        (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤
      cubeMuckenhouptConst p w :=
  le_iSup₂_of_le x r (le_iSup (fun _ : 0 < r ↦ _) hr)

/-- Universal cube-product bound characterization of `MeasureTheory.cubeMuckenhouptConst`. -/
theorem cubeMuckenhouptConst_le_iff {n : ℕ} {p : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {K : ℝ≥0∞} :
    cubeMuckenhouptConst p w ≤ K ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ∂volume) *
          (⨍⁻ y in EuclideanSpace.halfOpenCube x r, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤
            K :=
  ⟨fun h x _ hr ↦ (mul_rpow_setLAverage_le_cubeMuckenhouptConst p w x hr).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup_le fun hr ↦ h x hr⟩

/-- Almost-everywhere congruence of `cubeMuckenhouptConst`. -/
theorem cubeMuckenhouptConst_congr_ae {n : ℕ} {p : ℝ} {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (heq : w₁ =ᵐ[volume] w₂) :
    cubeMuckenhouptConst p w₁ = cubeMuckenhouptConst p w₂ := by
  rw [cubeMuckenhouptConst_def, cubeMuckenhouptConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hr_ae : w₁ =ᵐ[volume.restrict (EuclideanSpace.halfOpenCube x r)] w₂ :=
    ae_restrict_of_ae heq
  have hrp : (fun y ↦ w₁ y ^ (-(1 / (p - 1)))) =ᵐ[volume.restrict (EuclideanSpace.halfOpenCube x r)]
      (fun y ↦ w₂ y ^ (-(1 / (p - 1)))) := hr_ae.mono fun y hy ↦ by dsimp; rw [hy]
  rw [laverage_congr hr_ae, laverage_congr hrp]

/-- A weight `w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞` belongs to the cube Muckenhoupt $A_p$ class
`IsCubeMuckenhouptWeight p` if `w` is Lebesgue-almost everywhere measurable, `0 < w < ∞` almost
everywhere, and `cubeMuckenhouptConst p w < ∞`. -/
def IsCubeMuckenhouptWeight {n : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ cubeMuckenhouptConst p w < ∞

/-- Definitional unfolding of `MeasureTheory.IsCubeMuckenhouptWeight`. -/
theorem isCubeMuckenhouptWeight_def {n : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsCubeMuckenhouptWeight p w =
      (AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧
        cubeMuckenhouptConst p w < ∞) := rfl

@[simp, grind =]
theorem isCubeMuckenhouptWeight_iff {n : ℕ} {p : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    IsCubeMuckenhouptWeight p w ↔
      AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧
        cubeMuckenhouptConst p w < ∞ := Iff.rfl

/-- Almost-everywhere congruence of `IsCubeMuckenhouptWeight`. -/
theorem IsCubeMuckenhouptWeight.congr_ae {n : ℕ} {p : ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : IsCubeMuckenhouptWeight p w₁) (heq : w₁ =ᵐ[volume] w₂) :
    IsCubeMuckenhouptWeight p w₂ :=
  ⟨h.1.congr heq, by filter_upwards [h.2.1, heq] with x hx hxw; rwa [← hxw],
    cubeMuckenhouptConst_congr_ae heq ▸ h.2.2⟩

end CubeDefinitions

/-! ### 3. Quantitative Cube–Ball Comparisons and Exact Equivalences -/

section CubeBallEquivalence

private lemma mul_essInf_inv_le_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s ⊆ t) (ht : μ t ≠ ∞) {C : ℝ≥0∞} (hrat : μ t / μ s ≤ C)
    (w : α → ℝ≥0∞) :
    (⨍⁻ y in s, w y ∂μ) * (essInf w (μ.restrict s))⁻¹ ≤
      C * ((⨍⁻ y in t, w y ∂μ) * (essInf w (μ.restrict t))⁻¹) := by
  have havg : ⨍⁻ y in s, w y ∂μ ≤ C * ⨍⁻ y in t, w y ∂μ :=
    (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hst ht).trans
      (mul_le_mul_left hrat _)
  have hinf : (essInf w (μ.restrict s))⁻¹ ≤ (essInf w (μ.restrict t))⁻¹ :=
    ENNReal.inv_le_inv.mpr <| essInf_antitone_measure
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hst le_rfl))
  calc (⨍⁻ y in s, w y ∂μ) * (essInf w (μ.restrict s))⁻¹
    _ ≤ (C * ⨍⁻ y in t, w y ∂μ) * (essInf w (μ.restrict t))⁻¹ :=
        mul_le_mul havg hinf zero_le zero_le
    _ = C * ((⨍⁻ y in t, w y ∂μ) * (essInf w (μ.restrict t))⁻¹) := mul_assoc _ _ _

private lemma mul_rpow_setLAverage_le_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {s t : Set α} (hst : s ⊆ t) (ht : μ t ≠ ∞)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞) (hrat : μ t / μ s ≤ C) (w : α → ℝ≥0∞) :
    (⨍⁻ y in s, w y ∂μ) * (⨍⁻ y in s, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤
      C ^ p * ((⨍⁻ y in t, w y ∂μ) * (⨍⁻ y in t, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : ⨍⁻ y in s, w y ∂μ ≤ C * ⨍⁻ y in t, w y ∂μ :=
    (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hst ht).trans (mul_le_mul_left hrat _)
  have h2 : (⨍⁻ y in s, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤
      C ^ (p - 1) * (⨍⁻ y in t, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
    calc (⨍⁻ y in s, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)
      _ ≤ (C * ⨍⁻ y in t, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
          ENNReal.rpow_le_rpow
            ((TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hst ht).trans
              (mul_le_mul_left hrat _)) hp1.le
      _ = C ^ (p - 1) * (⨍⁻ y in t, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
          ENNReal.mul_rpow_of_nonneg _ _ hp1.le
  calc (⨍⁻ y in s, w y ∂μ) * (⨍⁻ y in s, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)
    _ ≤ (C * ⨍⁻ y in t, w y ∂μ) *
          (C ^ (p - 1) * (⨍⁻ y in t, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) :=
        mul_le_mul h1 h2 zero_le zero_le
    _ = (C * C ^ (p - 1)) *
          ((⨍⁻ y in t, w y ∂μ) * (⨍⁻ y in t, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) := by ring
    _ = C ^ p *
          ((⨍⁻ y in t, w y ∂μ) * (⨍⁻ y in t, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) := by
        have hCp : C * C ^ (p - 1) = C ^ p := by
          have h := (ENNReal.rpow_add (x := C) 1 (p - 1) hC0 hCtop).symm
          rwa [ENNReal.rpow_one, add_sub_cancel] at h
        rw [hCp]

private lemma two_mul_sqrt_pos (n : ℕ) [NeZero n] : 0 < 2 * Real.sqrt n := by
  have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  positivity

private lemma volume_ball_two_sqrt_mul {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    volume (ball x (2 * Real.sqrt n * r)) =
      ENNReal.ofReal ((2 * Real.sqrt n) ^ n) * volume (ball x r) := by
  have hn := two_mul_sqrt_pos n
  rw [(volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_ball_of_pos x (mul_pos hn hr),
    (volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_ball_of_pos x hr,
    finrank_euclideanSpace_fin, mul_pow, ENNReal.ofReal_mul (pow_nonneg hn.le _), mul_assoc]

private lemma volume_ball_div_halfOpenCube_le {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    volume (ball x (2 * Real.sqrt n * r)) / volume (EuclideanSpace.halfOpenCube x r) ≤
      ENNReal.ofReal ((2 * Real.sqrt n) ^ n) :=
  (ENNReal.div_le_div_left (measure_mono (EuclideanSpace.ball_subset_halfOpenCube x r)) _).trans_eq
    (by rw [volume_ball_two_sqrt_mul x hr,
      ENNReal.mul_div_cancel_right (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne])

private lemma volume_halfOpenCube_div_ball_le {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    volume (EuclideanSpace.halfOpenCube x r) / volume (ball x r) ≤
      ENNReal.ofReal ((2 * Real.sqrt n) ^ n) :=
  (ENNReal.div_le_div_right
      (measure_mono (EuclideanSpace.halfOpenCube_subset_ball x hr)) _).trans_eq
    (by rw [volume_ball_two_sqrt_mul x hr,
      ENNReal.mul_div_cancel_right (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne])

/-- Quantitative cube-to-ball bound for the $A_1$ characteristic in positive dimension
(`[NeZero n]`): `cubeMuckenhouptOneConst w ≤ (2 * √n) ^ n * muckenhouptOneConst volume w`. -/
theorem cubeMuckenhouptOneConst_le_mul_muckenhouptOneConst {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw_pos : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    cubeMuckenhouptOneConst w ≤
      ENNReal.ofReal ((2 * Real.sqrt n) ^ n) * muckenhouptOneConst volume w := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.sqrt n) ^ n)
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (two_mul_sqrt_pos n) n)).ne'
  rcases eq_or_ne (muckenhouptOneConst volume w) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top hC0]; exact le_top
  let K : ℝ≥0 := (muckenhouptOneConst volume w).toNNReal
  have hK : IsMuckenhouptOneWith K volume w := by
    rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hfin]
    exact ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw_pos
  refine cubeMuckenhouptOneConst_le_iff.mpr fun x r hr ↦ ?_
  refine (mul_essInf_inv_le_of_subset (EuclideanSpace.halfOpenCube_subset_ball x hr)
    measure_ball_lt_top.ne (volume_ball_div_halfOpenCube_le x hr) w).trans ?_
  exact (mul_le_mul_right (mul_essInf_inv_le_of_isMuckenhouptOneWith hK x
    (2 * Real.sqrt n * r)) C).trans_eq (by rw [ENNReal.coe_toNNReal hfin])

/-- Quantitative ball-to-cube bound for the $A_1$ characteristic in positive dimension
(`[NeZero n]`): `muckenhouptOneConst volume w ≤ (2 * √n) ^ n * cubeMuckenhouptOneConst w`. -/
theorem muckenhouptOneConst_le_mul_cubeMuckenhouptOneConst {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw_pos : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    muckenhouptOneConst volume w ≤
      ENNReal.ofReal ((2 * Real.sqrt n) ^ n) * cubeMuckenhouptOneConst w := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.sqrt n) ^ n)
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (two_mul_sqrt_pos n) n)).ne'
  rcases eq_or_ne (cubeMuckenhouptOneConst w) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top hC0]; exact le_top
  refine (muckenhouptOneConst_le_iff hw_pos).mpr ?_
  refine ae_uncenteredMaximalFunction_le_of_ball_essInf_le hw_pos
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) fun x r hr ↦ ?_
  exact (mul_essInf_inv_le_of_subset (EuclideanSpace.ball_subset_halfOpenCube x r)
    (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (EuclideanSpace.halfOpenCube_subset_ball x hr)))
    (volume_halfOpenCube_div_ball_le x hr) w).trans
      (mul_le_mul_right (mul_essInf_inv_le_cubeMuckenhouptOneConst w x hr) C)

/-- Exact equivalence between cube-based and ball-based $A_1$ weight classes on
`EuclideanSpace ℝ (Fin n)` (`[NeZero n]`). -/
theorem isCubeMuckenhouptOne_iff_isMuckenhouptOne {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    IsCubeMuckenhouptOne w ↔ IsMuckenhouptOne volume w := by
  rw [isCubeMuckenhouptOne_iff_cubeMuckenhouptOneConst_lt_top,
    isMuckenhouptOne_iff_muckenhouptOneConst_lt_top]
  refine and_congr_right fun _ ↦ and_congr_right fun hw_pos ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (muckenhouptOneConst_le_mul_cubeMuckenhouptOneConst hw_pos).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  · exact (cubeMuckenhouptOneConst_le_mul_muckenhouptOneConst hw_pos).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

/-- Quantitative cube-to-ball bound for the $A_p$ characteristic (`1 < p`, `[NeZero n]`):
`cubeMuckenhouptConst p w ≤ ((2 * √n) ^ n) ^ p * muckenhouptConst volume p w`. -/
theorem cubeMuckenhouptConst_le_mul_muckenhouptConst {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p)
    (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    cubeMuckenhouptConst p w ≤
      ENNReal.ofReal ((2 * Real.sqrt n) ^ n) ^ p * muckenhouptConst volume p w := by
  have hn := two_mul_sqrt_pos n
  have hC0 : ENNReal.ofReal ((2 * Real.sqrt n) ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hn n)).ne'
  refine cubeMuckenhouptConst_le_iff.mpr fun x r hr ↦ ?_
  exact (mul_rpow_setLAverage_le_of_subset hp (EuclideanSpace.halfOpenCube_subset_ball x hr)
    measure_ball_lt_top.ne hC0 ENNReal.ofReal_ne_top
    (volume_ball_div_halfOpenCube_le x hr) w).trans
      (mul_le_mul_right (mul_rpow_setLAverage_le_muckenhouptConst volume p w x (mul_pos hn hr)) _)

/-- Quantitative ball-to-cube bound for the $A_p$ characteristic (`1 < p`, `[NeZero n]`):
`muckenhouptConst volume p w ≤ ((2 * √n) ^ n) ^ p * cubeMuckenhouptConst p w`. -/
theorem muckenhouptConst_le_mul_cubeMuckenhouptConst {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p)
    (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    muckenhouptConst volume p w ≤
      ENNReal.ofReal ((2 * Real.sqrt n) ^ n) ^ p * cubeMuckenhouptConst p w := by
  have hC0 : ENNReal.ofReal ((2 * Real.sqrt n) ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos (two_mul_sqrt_pos n) n)).ne'
  refine muckenhouptConst_le_iff.mpr fun x r hr ↦ ?_
  exact (mul_rpow_setLAverage_le_of_subset hp (EuclideanSpace.ball_subset_halfOpenCube x r)
    (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (EuclideanSpace.halfOpenCube_subset_ball x hr))) hC0 ENNReal.ofReal_ne_top
    (volume_halfOpenCube_div_ball_le x hr) w).trans
      (mul_le_mul_right (mul_rpow_setLAverage_le_cubeMuckenhouptConst p w x hr) _)

/-- Exact equivalence between cube-based and ball-based $A_p$ weight classes (`1 < p`) on
`EuclideanSpace ℝ (Fin n)` (`[NeZero n]`). -/
theorem isCubeMuckenhouptWeight_iff_isMuckenhouptWeight {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    IsCubeMuckenhouptWeight p w ↔ IsMuckenhouptWeight volume p w := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hCp_lt : ENNReal.ofReal ((2 * Real.sqrt n) ^ n) ^ p < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
  rw [isCubeMuckenhouptWeight_iff, isMuckenhouptWeight_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (muckenhouptConst_le_mul_cubeMuckenhouptConst hp w).trans_lt (ENNReal.mul_lt_top hCp_lt h)
  · exact (cubeMuckenhouptConst_le_mul_muckenhouptConst hp w).trans_lt (ENNReal.mul_lt_top hCp_lt h)

end CubeBallEquivalence

/-! ### 4. One-Dimensional Transfer along `EuclideanSpace.finOneEquiv` -/

section FinOneTransfer

private lemma preimage_finOneEquiv_ball (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    EuclideanSpace.finOneEquiv ⁻¹' ball (EuclideanSpace.finOneEquiv x) r = ball x r := by
  ext y
  simp only [mem_preimage, mem_ball, dist_eq_norm, ← map_sub, EuclideanSpace.finOneEquiv.norm_map]

private lemma setLAverage_ball_comp_finOneEquiv (g : ℝ → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    ⨍⁻ y in ball x r, g (EuclideanSpace.finOneEquiv y) ∂volume =
      ⨍⁻ t in ball (EuclideanSpace.finOneEquiv x) r, g t ∂volume := by
  let hm : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    EuclideanSpace.finOneEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : volume.map hm = (1 : ℝ≥0∞) • (volume : Measure ℝ) := by
    rw [one_smul]; exact EuclideanSpace.measurePreserving_finOneEquiv.map_eq
  rw [← preimage_finOneEquiv_ball x r]
  exact TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap one_ne_zero ENNReal.one_ne_top g _

private lemma uncenteredMaximalFunction_comp_finOneEquiv (w : ℝ → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.uncenteredMaximalFunction volume (w ∘ EuclideanSpace.finOneEquiv) x =
      TauCeti.uncenteredMaximalFunction volume w (EuclideanSpace.finOneEquiv x) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.uncenteredMaximalFunction_le fun y r hxy ↦ ?_
    simp only [Function.comp_apply, eNorm_eq_self, setLAverage_ball_comp_finOneEquiv]
    have hx' : EuclideanSpace.finOneEquiv x ∈ ball (EuclideanSpace.finOneEquiv y) r := by
      rwa [← mem_preimage, preimage_finOneEquiv_ball]
    simpa only [eNorm_eq_self] using
      TauCeti.setLAverage_le_uncenteredMaximalFunction volume w hx'
  · refine TauCeti.uncenteredMaximalFunction_le fun c r hxc ↦ ?_
    let y := EuclideanSpace.finOneEquiv.symm c
    have hyc : EuclideanSpace.finOneEquiv y = c := EuclideanSpace.finOneEquiv.apply_symm_apply c
    have hxy : x ∈ ball y r := by
      rw [← preimage_finOneEquiv_ball y r, hyc]; exact hxc
    rw [← hyc]
    simp only [eNorm_eq_self, ← setLAverage_ball_comp_finOneEquiv]
    simpa only [Function.comp_apply, eNorm_eq_self] using
      TauCeti.setLAverage_le_uncenteredMaximalFunction volume (w ∘ EuclideanSpace.finOneEquiv) hxy

/-- Exact preservation of `muckenhouptOneConst` under `EuclideanSpace.finOneEquiv`. -/
theorem muckenhouptOneConst_comp_finOneEquiv (w : ℝ → ℝ≥0∞) :
    muckenhouptOneConst volume (w ∘ EuclideanSpace.finOneEquiv) = muckenhouptOneConst volume w := by
  let hm : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    EuclideanSpace.finOneEquiv.toHomeomorph.toMeasurableEquiv
  have hmap_eq : Measure.map hm volume = volume :=
    EuclideanSpace.measurePreserving_finOneEquiv.map_eq
  rw [muckenhouptOneConst_def, muckenhouptOneConst_def]
  congr 1; ext K; simp only [mem_ofPred_eq, Function.comp_apply,
    uncenteredMaximalFunction_comp_finOneEquiv]
  exact (hm.measurableEmbedding.ae_map_iff (p := fun t ↦
    TauCeti.uncenteredMaximalFunction volume w t ≤ K * w t)).symm.trans (by rw [hmap_eq])

/-- 1D transfer equivalence for `IsMuckenhouptOne` along `EuclideanSpace.finOneEquiv`. -/
theorem isMuckenhouptOne_comp_finOneEquiv_iff {w : ℝ → ℝ≥0∞} :
    IsMuckenhouptOne volume (w ∘ EuclideanSpace.finOneEquiv) ↔ IsMuckenhouptOne volume w := by
  let hm : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    EuclideanSpace.finOneEquiv.toHomeomorph.toMeasurableEquiv
  have hmap_eq : Measure.map hm volume = volume :=
    EuclideanSpace.measurePreserving_finOneEquiv.map_eq
  rw [isMuckenhouptOne_iff_muckenhouptOneConst_lt_top,
    isMuckenhouptOne_iff_muckenhouptOneConst_lt_top, muckenhouptOneConst_comp_finOneEquiv]
  have hae_meas : AEMeasurable (w ∘ hm) volume ↔ AEMeasurable w volume := by
    rw [← hm.measurableEmbedding.aemeasurable_map_iff, hmap_eq]
  have hae_pos : (∀ᵐ x ∂volume, 0 < w (hm x) ∧ w (hm x) < ∞) ↔
      (∀ᵐ t ∂volume, 0 < w t ∧ w t < ∞) :=
    (hm.measurableEmbedding.ae_map_iff (p := fun t ↦ 0 < w t ∧ w t < ∞)).symm.trans
      (by rw [hmap_eq])
  exact and_congr hae_meas (and_congr hae_pos Iff.rfl)

/-- Exact preservation of `muckenhouptConst` under `EuclideanSpace.finOneEquiv`. -/
theorem muckenhouptConst_comp_finOneEquiv (p : ℝ) (w : ℝ → ℝ≥0∞) :
    muckenhouptConst volume p (w ∘ EuclideanSpace.finOneEquiv) = muckenhouptConst volume p w := by
  rw [muckenhouptConst_def, muckenhouptConst_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x r ↦ iSup_le fun hr ↦ ?_
    simp only [Function.comp_apply]
    rw [setLAverage_ball_comp_finOneEquiv w x r,
      setLAverage_ball_comp_finOneEquiv (fun t ↦ w t ^ (-(1 / (p - 1)))) x r]
    exact mul_rpow_setLAverage_le_muckenhouptConst volume p w (EuclideanSpace.finOneEquiv x) hr
  · refine iSup₂_le fun c r ↦ iSup_le fun hr ↦ ?_
    let x := EuclideanSpace.finOneEquiv.symm c
    have hxc : EuclideanSpace.finOneEquiv x = c := EuclideanSpace.finOneEquiv.apply_symm_apply c
    rw [← hxc, ← setLAverage_ball_comp_finOneEquiv w x r,
      ← setLAverage_ball_comp_finOneEquiv (fun t ↦ w t ^ (-(1 / (p - 1)))) x r]
    exact mul_rpow_setLAverage_le_muckenhouptConst volume p (w ∘ EuclideanSpace.finOneEquiv) x hr

/-- 1D transfer equivalence for `IsMuckenhouptWeight` along `EuclideanSpace.finOneEquiv`. -/
theorem isMuckenhouptWeight_comp_finOneEquiv_iff {p : ℝ} {w : ℝ → ℝ≥0∞} :
    IsMuckenhouptWeight volume p (w ∘ EuclideanSpace.finOneEquiv) ↔
      IsMuckenhouptWeight volume p w := by
  let hm : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    EuclideanSpace.finOneEquiv.toHomeomorph.toMeasurableEquiv
  have hmap_eq : Measure.map hm volume = volume :=
    EuclideanSpace.measurePreserving_finOneEquiv.map_eq
  rw [isMuckenhouptWeight_iff, isMuckenhouptWeight_iff, muckenhouptConst_comp_finOneEquiv]
  have hae_meas : AEMeasurable (w ∘ hm) volume ↔ AEMeasurable w volume := by
    rw [← hm.measurableEmbedding.aemeasurable_map_iff, hmap_eq]
  have hae_pos : (∀ᵐ x ∂volume, 0 < w (hm x) ∧ w (hm x) < ∞) ↔
      (∀ᵐ t ∂volume, 0 < w t ∧ w t < ∞) :=
    (hm.measurableEmbedding.ae_map_iff (p := fun t ↦ 0 < w t ∧ w t < ∞)).symm.trans
      (by rw [hmap_eq])
  exact and_congr hae_meas (and_congr hae_pos Iff.rfl)

end FinOneTransfer

/-! ### 5. Nontrivial Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin n)` -/

section Witnesses

private noncomputable def expCoordWeight {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (x 0))

private lemma measurable_expCoordWeight {n : ℕ} [NeZero n] :
    Measurable (expCoordWeight (n := n)) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    (EuclideanSpace.proj (0 : Fin n)).continuous.measurable)

private lemma pos_lt_top_expCoordWeight {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    0 < expCoordWeight x ∧ expCoordWeight x < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩

private lemma not_isCubeMuckenhouptWeight_expCoordWeight {n : ℕ} [NeZero n] {p : ℝ}
    (hp : 1 < p) :
    ¬ IsCubeMuckenhouptWeight p (expCoordWeight (n := n)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  intro hw
  have hfin := (isCubeMuckenhouptWeight_iff.mp hw).2.2
  let c : ℝ := ((4 : ℝ) ^ n)⁻¹ ^ p
  have hc_pos : 0 < c := by positivity
  let R : ℝ :=
    max 1 (Real.log (((cubeMuckenhouptConst p (expCoordWeight (n := n))).toReal + 1) / c))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Q := EuclideanSpace.halfOpenCube (0 : EuclideanSpace ℝ (Fin n)) (2 * R)
  let c₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j = 0 then R else 0
  let c₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j = 0 then -R else 0
  let Q₁ := EuclideanSpace.halfOpenCube c₁ (R / 2)
  let Q₂ := EuclideanSpace.halfOpenCube c₂ (R / 2)
  have hQ₁_sub : Q₁ ⊆ Q := fun y hy j ↦ by
    have hj := hy j
    simp only [c₁, PiLp.zero_apply, sub_zero] at hj ⊢
    rcases eq_or_ne j 0 with rfl | h0
    · simp only [↓reduceIte] at hj; exact ⟨by linarith, by linarith⟩
    · simp only [h0, ↓reduceIte] at hj; exact ⟨by linarith, by linarith⟩
  have hQ₂_sub : Q₂ ⊆ Q := fun y hy j ↦ by
    have hj := hy j
    simp only [c₂, PiLp.zero_apply, sub_zero] at hj ⊢
    rcases eq_or_ne j 0 with rfl | h0
    · simp only [↓reduceIte] at hj; exact ⟨by linarith, by linarith⟩
    · simp only [h0, ↓reduceIte] at hj; exact ⟨by linarith, by linarith⟩
  have hQ_vol : volume Q = ENNReal.ofReal ((4 * R) ^ n) := by
    dsimp only [Q]
    rw [EuclideanSpace.volume_halfOpenCube 0 (by positivity : 0 ≤ 2 * R),
      show 2 * (2 * R) = 4 * R by ring]
  have hQ₁_vol : volume Q₁ = ENNReal.ofReal (R ^ n) := by
    dsimp only [Q₁]
    rw [EuclideanSpace.volume_halfOpenCube c₁ (by positivity : 0 ≤ R / 2),
      mul_div_cancel₀ R two_ne_zero]
  have hQ₂_vol : volume Q₂ = ENNReal.ofReal (R ^ n) := by
    dsimp only [Q₂]
    rw [EuclideanSpace.volume_halfOpenCube c₂ (by positivity : 0 ≤ R / 2),
      mul_div_cancel₀ R two_ne_zero]
  have hRn_ne : R ^ n ≠ 0 := pow_ne_zero n hR.ne'
  have havg₁ : ENNReal.ofReal (((4 : ℝ) ^ n)⁻¹ * Real.exp (R / 2)) ≤
      ⨍⁻ y in Q, expCoordWeight y ∂volume := by
    have hpt : ∀ y ∈ Q₁, ENNReal.ofReal (Real.exp (R / 2)) ≤ expCoordWeight y := fun y hy ↦ by
      have hy0 := hy 0
      simp only [c₁, ↓reduceIte] at hy0
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    have h1 : ENNReal.ofReal (Real.exp (R / 2)) * volume Q₁ ≤
        ∫⁻ y in Q, expCoordWeight y ∂volume := by
      calc ENNReal.ofReal (Real.exp (R / 2)) * volume Q₁
        _ = ∫⁻ _y in Q₁, ENNReal.ofReal (Real.exp (R / 2)) ∂volume := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Q₁, expCoordWeight y ∂volume :=
            setLIntegral_mono' (EuclideanSpace.measurableSet_halfOpenCube _ _) hpt
        _ ≤ ∫⁻ y in Q, expCoordWeight y ∂volume := lintegral_mono_set hQ₁_sub
    rw [setLAverage_eq]
    refine le_trans ?_ (ENNReal.div_le_div_right h1 _)
    rw [hQ₁_vol, hQ_vol, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_pow, mul_div_mul_right _ _ hRn_ne, inv_mul_eq_div]
  have havg₂ : ENNReal.ofReal (((4 : ℝ) ^ n)⁻¹ * Real.exp ((R / 2) / (p - 1))) ≤
      ⨍⁻ y in Q, expCoordWeight y ^ (-(1 / (p - 1))) ∂volume := by
    have hpt : ∀ y ∈ Q₂,
        ENNReal.ofReal (Real.exp ((R / 2) / (p - 1))) ≤
          expCoordWeight y ^ (-(1 / (p - 1))) := fun y hy ↦ by
      have hy0 := hy 0
      simp only [c₂, ↓reduceIte] at hy0
      dsimp [expCoordWeight]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr <| by
        rw [div_le_iff₀ hp1]
        have : -y 0 ≥ R / 2 := by linarith
        calc R / 2 ≤ -y 0 := this
          _ = y 0 * -(1 / (p - 1)) * (p - 1) := by field_simp [hp1.ne'])
    have h2 : ENNReal.ofReal (Real.exp ((R / 2) / (p - 1))) * volume Q₂ ≤
        ∫⁻ y in Q, expCoordWeight y ^ (-(1 / (p - 1))) ∂volume := by
      calc ENNReal.ofReal (Real.exp ((R / 2) / (p - 1))) * volume Q₂
        _ = ∫⁻ _y in Q₂, ENNReal.ofReal (Real.exp ((R / 2) / (p - 1))) ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Q₂, expCoordWeight y ^ (-(1 / (p - 1))) ∂volume :=
            setLIntegral_mono' (EuclideanSpace.measurableSet_halfOpenCube _ _) hpt
        _ ≤ ∫⁻ y in Q, expCoordWeight y ^ (-(1 / (p - 1))) ∂volume :=
            lintegral_mono_set hQ₂_sub
    rw [setLAverage_eq]
    refine le_trans ?_ (ENNReal.div_le_div_right h2 _)
    rw [hQ₂_vol, hQ_vol, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_pow, mul_div_mul_right _ _ hRn_ne, inv_mul_eq_div]
  have hprod : ENNReal.ofReal (c * Real.exp R) ≤
      cubeMuckenhouptConst p (expCoordWeight (n := n)) := by
    refine le_trans ?_
      (mul_rpow_setLAverage_le_cubeMuckenhouptConst p _ 0 (by positivity : 0 < 2 * R))
    refine le_trans ?_ (mul_le_mul havg₁ (ENNReal.rpow_le_rpow havg₂ hp1.le) zero_le zero_le)
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hexp_eq : (Real.exp ((R / 2) / (p - 1))) ^ (p - 1) = Real.exp (R / 2) := by
      rw [← Real.exp_mul, div_mul_cancel₀ _ hp1.ne']
    have hpow_eq : ((4 : ℝ) ^ n)⁻¹ * (((4 : ℝ) ^ n)⁻¹) ^ (p - 1) = c := by
      dsimp [c]
      have hpos4 : 0 < ((4 : ℝ) ^ n)⁻¹ := by positivity
      calc ((4 : ℝ) ^ n)⁻¹ * (((4 : ℝ) ^ n)⁻¹) ^ (p - 1)
        _ = (((4 : ℝ) ^ n)⁻¹) ^ (1 : ℝ) * (((4 : ℝ) ^ n)⁻¹) ^ (p - 1) := by rw [Real.rpow_one]
        _ = (((4 : ℝ) ^ n)⁻¹) ^ (1 + (p - 1)) := (Real.rpow_add hpos4 _ _).symm
        _ = (((4 : ℝ) ^ n)⁻¹) ^ p := by congr 1; ring
    rw [Real.mul_rpow (by positivity) (by positivity), hexp_eq,
      show ((4 : ℝ) ^ n)⁻¹ * Real.exp (R / 2) * ((((4 : ℝ) ^ n)⁻¹) ^ (p - 1) * Real.exp (R / 2)) =
        (((4 : ℝ) ^ n)⁻¹ * (((4 : ℝ) ^ n)⁻¹) ^ (p - 1)) * (Real.exp (R / 2) * Real.exp (R / 2))
        by ring,
      hpow_eq, ← Real.exp_add, add_halves]
  have hgt : cubeMuckenhouptConst p (expCoordWeight (n := n)) <
      ENNReal.ofReal (c * Real.exp R) := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hR_ge : Real.log (((cubeMuckenhouptConst p (expCoordWeight (n := n))).toReal + 1) / c) ≤
        R := le_max_right _ _
    have hexp_ge := Real.exp_le_exp.mpr hR_ge
    rw [Real.exp_log (div_pos (by positivity) hc_pos)] at hexp_ge
    have hmul := mul_le_mul_of_nonneg_left hexp_ge hc_pos.le
    rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
    linarith
  exact (not_le_of_gt hgt) hprod

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`): there exists a weight
in `IsCubeMuckenhouptOne`. -/
theorem exists_isCubeMuckenhouptOne {n : ℕ} [NeZero n] :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, IsCubeMuckenhouptOne w :=
  ⟨fun _ ↦ 1, isCubeMuckenhouptOne_iff_isMuckenhouptOne.mpr
    (isMuckenhouptOne_const volume zero_lt_one ENNReal.one_lt_top)⟩

/-- Nontrivial negative witness on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`): there exists an
almost-everywhere positive, finite, measurable weight that is not in `IsCubeMuckenhouptOne`. -/
theorem exists_not_isCubeMuckenhouptOne {n : ℕ} [NeZero n] :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ ¬ IsCubeMuckenhouptOne w := by
  refine ⟨expCoordWeight, measurable_expCoordWeight.aemeasurable,
    .of_forall pos_lt_top_expCoordWeight, fun h1 ↦ ?_⟩
  exact not_isCubeMuckenhouptWeight_expCoordWeight one_lt_two
    ((isCubeMuckenhouptWeight_iff_isMuckenhouptWeight one_lt_two).mpr
      ((isCubeMuckenhouptOne_iff_isMuckenhouptOne.mp h1).isMuckenhouptWeight one_lt_two))

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`): for every `1 < p`,
there exists a weight in `IsCubeMuckenhouptWeight p`. -/
theorem exists_isCubeMuckenhouptWeight {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, IsCubeMuckenhouptWeight p w :=
  ⟨fun _ ↦ 1, (isCubeMuckenhouptWeight_iff_isMuckenhouptWeight hp).mpr
    (isMuckenhouptWeight_const volume hp zero_lt_one ENNReal.one_lt_top)⟩

/-- Nontrivial negative witness on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`): for every `1 < p`,
there exists an almost-everywhere positive, finite, measurable weight that is not in
`IsCubeMuckenhouptWeight p`. -/
theorem exists_not_isCubeMuckenhouptWeight {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧
        ¬ IsCubeMuckenhouptWeight p w :=
  ⟨expCoordWeight, measurable_expCoordWeight.aemeasurable,
    .of_forall pos_lt_top_expCoordWeight, not_isCubeMuckenhouptWeight_expCoordWeight hp⟩

end Witnesses

end MeasureTheory

end
