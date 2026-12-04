module

public import PaperLib.Analysis.HarmonicAnalysis.EuclideanCube
public import PaperLib.Topology.MetricSpace.BiLipschitz

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Rotated Cubes, Bi-Lipschitz Quasicubes, and Two-Weight Fractional Muckenhoupt Characteristics

In two-weight singular integral theory on `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`), possibly in the
presence of common point masses and non-doubling Borel measures, Muckenhoupt conditions are built
from fractional Poisson tails with holes and from punctured cube masses across families of rotated
cubes and globally bi-Lipschitz quasicubes `H = Ω(Q)`.

This module develops:

1. **Rotated cubes and measure pullbacks** (`MeasureTheory.rotatedCubeSet`,
   `MeasureTheory.IsRotatedCube`, `MeasureTheory.rotatedCubeFamily`,
   `MeasureTheory.measurePullback`).
2. **Bi-Lipschitz quasicubes** (`MeasureTheory.quasicubeSet`, `MeasureTheory.quasicubeFamily`,
   `MeasureTheory.quasicubeCenter`, `MeasureTheory.quasicubeVolSide`,
   `MeasureTheory.quasicubeDilate`), proving Borel measurability, boundedness, positive finite
   Lebesgue measure, and two-sided comparability between `|H|^{1/n}` and `ℓ(Q)`.
3. **Fractional Poisson and reproducing Poisson integrals** (`MeasureTheory.eFractionalPoisson`,
   `MeasureTheory.eReproducingPoisson`, `MeasureTheory.quasicubePoisson`,
   `MeasureTheory.quasicubeReproducingPoisson`, `MeasureTheory.cubePoisson`,
   `MeasureTheory.cubeReproducingPoisson`).
4. **Common point masses, punctured masses, and maximum-atom attainment**
   (`MeasureTheory.commonPointMasses`, `MeasureTheory.puncturedMass`,
   `MeasureTheory.exists_mem_eq_iSup_singleton_measure`).
5. **Two-weight fractional Muckenhoupt characteristics** (`MeasureTheory.quasicubeOneTailedA2`,
   `MeasureTheory.quasicubeDualOneTailedA2`, `MeasureTheory.quasicubePuncturedA2`,
   `MeasureTheory.quasicubeDualPuncturedA2`, `MeasureTheory.quasicubeCombinedA2`, and their
   Euclidean specializations `MeasureTheory.oneTailedA2`, `MeasureTheory.dualOneTailedA2`,
   `MeasureTheory.puncturedA2`, `MeasureTheory.dualPuncturedA2`, `MeasureTheory.combinedA2`),
   including swap symmetry, Borel-restriction monotonicity, and non-vacuous Dirac witnesses.

## Main declarations

* `MeasureTheory.rotatedCubeSet`, `MeasureTheory.IsRotatedCube`, `MeasureTheory.rotatedCubeFamily`:
  rotated half-open cubes `a + U Q` in `EuclideanSpace ℝ (Fin n)`.
* `MeasureTheory.measurePullback`, `MeasureTheory.quasicubeSet`, `MeasureTheory.quasicubeFamily`,
  `MeasureTheory.quasicubeCenter`, `MeasureTheory.quasicubeVolSide`,
  `MeasureTheory.quasicubeDilate`: bi-Lipschitz quasicubes and volume-scale comparability.
* `MeasureTheory.eFractionalPoisson`, `MeasureTheory.eReproducingPoisson`,
  `MeasureTheory.quasicubePoisson`, `MeasureTheory.quasicubeReproducingPoisson`: fractional and
  reproducing Poisson integrals.
* `MeasureTheory.commonPointMasses`, `MeasureTheory.puncturedMass`,
  `MeasureTheory.exists_mem_eq_iSup_singleton_measure`: common atoms and punctured measure mass.
* `MeasureTheory.quasicubeOneTailedA2`, `MeasureTheory.quasicubeDualOneTailedA2`,
  `MeasureTheory.quasicubePuncturedA2`, `MeasureTheory.quasicubeDualPuncturedA2`,
  `MeasureTheory.quasicubeCombinedA2`, `MeasureTheory.oneTailedA2`,
  `MeasureTheory.dualOneTailedA2`, `MeasureTheory.puncturedA2`, `MeasureTheory.dualPuncturedA2`,
  `MeasureTheory.combinedA2`: two-weight fractional Muckenhoupt characteristics with holes and
  punctures.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Rotated Cubes, Pullback Measures, and Bi-Lipschitz Quasicubes -/

/-- Rotated half-open Euclidean cube `a + U '' Q.toSet` in `EuclideanSpace ℝ (Fin n)` associated to
a translation `a`, an orthogonal linear isometry `U`, and an axis-parallel cube `Q`. -/
def rotatedCubeSet {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun x ↦ a + U x) '' Q.toSet

/-- Definitional expansion of `rotatedCubeSet`. -/
theorem rotatedCubeSet_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) :
    rotatedCubeSet a U Q = (fun x ↦ a + U x) '' Q.toSet :=
  rfl

/-- Predicate that `E ⊆ ℝⁿ` is a **rotated half-open cube** `a + U Q`. -/
def IsRotatedCube {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (a : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n), E = rotatedCubeSet a U Q

/-- Definitional expansion of `IsRotatedCube`. -/
theorem isRotatedCube_def {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsRotatedCube E =
      (∃ (a : EuclideanSpace ℝ (Fin n))
        (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (Q : EuclideanCube n), E = rotatedCubeSet a U Q) :=
  rfl

/-- Logical characterization of `IsRotatedCube`. -/
@[simp, grind =]
theorem isRotatedCube_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} :
    IsRotatedCube E ↔
      ∃ (a : EuclideanSpace ℝ (Fin n))
        (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (Q : EuclideanCube n), E = rotatedCubeSet a U Q :=
  Iff.rfl

/-- The family of all rotated half-open cubes in `EuclideanSpace ℝ (Fin n)`. -/
def rotatedCubeFamily (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {E | IsRotatedCube E}

/-- Definitional expansion of `rotatedCubeFamily`. -/
theorem rotatedCubeFamily_def (n : ℕ) :
    rotatedCubeFamily n = {E | IsRotatedCube E} :=
  rfl

@[simp]
theorem mem_rotatedCubeFamily_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} :
    E ∈ rotatedCubeFamily n ↔ IsRotatedCube E :=
  Iff.rfl

/-- Every axis-parallel cube `Q.toSet` is a rotated cube (`a = 0`, `U = id`). -/
theorem EuclideanCube.isRotatedCube_toSet {n : ℕ} (Q : EuclideanCube n) :
    IsRotatedCube Q.toSet :=
  ⟨0, LinearIsometryEquiv.refl ℝ _, Q, by simp [rotatedCubeSet]⟩

/-- Every rotated cube is Borel measurable in `EuclideanSpace ℝ (Fin n)`. -/
theorem IsRotatedCube.measurableSet {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsRotatedCube E) : MeasurableSet E := by
  obtain ⟨a, U, Q, rfl⟩ := hE
  let φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (U.toHomeomorph).trans (Homeomorph.addLeft a)
  change MeasurableSet (φ '' Q.toSet)
  exact (φ.toMeasurableEquiv).measurableSet_image.mpr Q.measurableSet_toSet

/-- Pullback measure `F^* μ := (F⁻¹)_# μ = Measure.map F.symm μ` along `F : X ≃ Y`. -/
def measurePullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (F : X ≃ Y) (μ : Measure Y) : Measure X :=
  Measure.map F.symm μ

/-- Definitional expansion of `measurePullback`. -/
theorem measurePullback_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (F : X ≃ Y) (μ : Measure Y) :
    measurePullback F μ = Measure.map F.symm μ :=
  rfl

/-- When `F : X ≃ Y` is `(K₁, K₂)`-bi-Lipschitz between Borel metric spaces,
`(F^* μ)(E) = μ(F '' E)` for every subset `E ⊆ X`. -/
theorem measurePullback_apply_of_biLipschitzWith {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K₁ K₂ : ℝ≥0} {F : X ≃ Y} (hF : BiLipschitzWith K₁ K₂ F)
    (μ : Measure Y) (E : Set X) :
    measurePullback F μ E = μ (F '' E) := by
  let hsymm : Homeomorph Y X :=
    { toEquiv := F.symm
      continuous_toFun := (Equiv.biLipschitzWith_symm hF).continuous
      continuous_invFun := hF.continuous }
  rw [measurePullback_def]
  change Measure.map hsymm.toMeasurableEquiv μ E = μ (F '' E)
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext y
  simp [hsymm]

/-- Underlying point set `Ω(Q) = Ω '' Q.toSet` of an `Ω`-quasicube. -/
def quasicubeSet {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  Ω '' Q.toSet

/-- Definitional expansion of `quasicubeSet`. -/
theorem quasicubeSet_def {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) :
    quasicubeSet Ω Q = Ω '' Q.toSet :=
  rfl

@[simp]
theorem quasicubeSet_refl {n : ℕ} (Q : EuclideanCube n) :
    quasicubeSet (Equiv.refl _) Q = Q.toSet := by
  simp [quasicubeSet]

/-- Full family `Ω 𝒬ⁿ` of all `Ω`-quasicubes in `EuclideanSpace ℝ (Fin n)`. -/
def quasicubeFamily {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) :
    Set (Set (EuclideanSpace ℝ (Fin n))) :=
  range (quasicubeSet Ω)

/-- Definitional expansion of `quasicubeFamily`. -/
theorem quasicubeFamily_def {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) :
    quasicubeFamily Ω = range (quasicubeSet Ω) :=
  rfl

/-- Quasicube center `c_H = Ω(c_Q)` of `H = Ω(Q)`. -/
def quasicubeCenter {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) : EuclideanSpace ℝ (Fin n) :=
  Ω Q.center

/-- Definitional expansion of `quasicubeCenter`. -/
theorem quasicubeCenter_def {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) :
    quasicubeCenter Ω Q = Ω Q.center :=
  rfl

/-- Lebesgue volume side scale `a_H = |H|^{1/n}` of `H = Ω(Q)`. -/
def quasicubeVolSide {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) : ℝ :=
  (volume.real (quasicubeSet Ω Q)) ^ ((n : ℝ)⁻¹)

/-- Definitional expansion of `quasicubeVolSide`. -/
theorem quasicubeVolSide_def {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) :
    quasicubeVolSide Ω Q = (volume.real (quasicubeSet Ω Q)) ^ ((n : ℝ)⁻¹) :=
  rfl

/-- For the identity map in dimension `n ≥ 1`, `quasicubeVolSide (Equiv.refl _) Q = Q.side`. -/
@[simp]
theorem quasicubeVolSide_refl {n : ℕ} (hn : 1 ≤ n) (Q : EuclideanCube n) :
    quasicubeVolSide (Equiv.refl _) Q = Q.side := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [quasicubeVolSide_def, quasicubeSet_refl, Measure.real, Q.volume_toSet,
    ENNReal.toReal_ofReal (pow_nonneg Q.side_nonneg n), ← Real.rpow_natCast,
    ← Real.rpow_mul Q.side_nonneg, mul_inv_cancel₀ hn0, Real.rpow_one]

/-- Concentric quasicube dilation `γ H := Ω(γ Q)` (`γ > 0`). -/
def quasicubeDilate {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) (γ : ℝ) (hγ : 0 < γ) : Set (EuclideanSpace ℝ (Fin n)) :=
  quasicubeSet Ω (Q.dilate γ hγ)

/-- Definitional expansion of `quasicubeDilate`. -/
theorem quasicubeDilate_def {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) (γ : ℝ) (hγ : 0 < γ) :
    quasicubeDilate Ω Q γ hγ = quasicubeSet Ω (Q.dilate γ hγ) :=
  rfl

private lemma ball_subset_cube_toSet {n : ℕ} (Q : EuclideanCube n) :
    Metric.ball Q.center (Q.side / 2) ⊆ Q.toSet := by
  intro x hx
  rw [Q.mem_toSet_iff]
  intro i
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hcoord : |x.ofLp i - Q.center.ofLp i| ≤ ‖x - Q.center‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - Q.center) i
  have hlt : |x.ofLp i - Q.center.ofLp i| < Q.side / 2 := lt_of_le_of_lt hcoord hx
  rw [abs_lt] at hlt
  constructor <;> linarith

private lemma cube_toSet_subset_ball {n : ℕ} (hn : 1 ≤ n) (Q : EuclideanCube n) :
    Q.toSet ⊆ Metric.ball Q.center ((n : ℝ) * Q.side) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖x - Q.center‖ ^ 2 ≤ (n : ℝ) * (Q.side / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      (∑ i : Fin n, ‖(x - Q.center).ofLp i‖ ^ 2)
        ≤ ∑ _i : Fin n, (Q.side / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi := Q.mem_toSet_iff.mp hx i
          have habs : |x.ofLp i - Q.center.ofLp i| ≤ Q.side / 2 :=
            abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
          simpa [Real.norm_eq_abs, sq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (n : ℝ) * (Q.side / 2) ^ 2 := by simp
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hstrict : (n : ℝ) * (Q.side / 2) ^ 2 < ((n : ℝ) * Q.side) ^ 2 := by
    have hpos : 0 < Q.side ^ 2 := sq_pos_of_pos Q.side_pos
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Nat.cast_nonneg n) Q.side_nonneg)
    (lt_of_le_of_lt hsq hstrict)

/-- Every bi-Lipschitz quasicube `Ω(Q)` (`1 ≤ n`) is Borel measurable, bounded, and has strictly
positive, finite Lebesgue measure with `quasicubeVolSide Ω Q > 0`. -/
theorem biLipschitz_quasicube_measurable_volume_pos_lt_top {n : ℕ} (hn : 1 ≤ n)
    {K₁ K₂ : ℝ≥0} {Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)}
    (hΩ : BiLipschitzWith K₁ K₂ Ω) (Q : EuclideanCube n) :
    MeasurableSet (quasicubeSet Ω Q) ∧
      Bornology.IsBounded (quasicubeSet Ω Q) ∧
      0 < volume (quasicubeSet Ω Q) ∧
      volume (quasicubeSet Ω Q) < ⊤ ∧
      0 < quasicubeVolSide Ω Q := by
  have _hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0 : e₀ ≠ 0 := by
    intro h
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h
    simp [e₀] at this
  have hK₁_pos : (0 : ℝ) < K₁ := by
    have hd := (biLipschitzWith_iff_dist.mp hΩ e₀ 0).1
    have hd_pos : 0 < dist e₀ 0 := dist_pos.mpr he0
    by_contra hle
    have hK0 : (K₁ : ℝ) = 0 := le_antisymm (not_lt.mp hle) K₁.2
    rw [hK0, zero_mul] at hd
    linarith
  have hK₂_pos : (0 : ℝ) < K₂ := by
    have hd := (biLipschitzWith_iff_dist.mp hΩ e₀ 0).2
    have hΩ_ne : Ω e₀ ≠ Ω 0 := hΩ.injective.ne he0
    have hd_pos : 0 < dist (Ω e₀) (Ω 0) := dist_pos.mpr hΩ_ne
    by_contra hle
    have hK0 : (K₂ : ℝ) = 0 := le_antisymm (not_lt.mp hle) K₂.2
    rw [hK0, zero_mul] at hd
    linarith
  let hhomeo : Homeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    { toEquiv := Ω
      continuous_toFun := hΩ.continuous
      continuous_invFun := (Equiv.biLipschitzWith_symm hΩ).continuous }
  have hmeas : MeasurableSet (quasicubeSet Ω Q) := by
    change MeasurableSet (hhomeo.toMeasurableEquiv '' Q.toSet)
    exact (hhomeo.toMeasurableEquiv).measurableSet_image.mpr Q.measurableSet_toSet
  have hball_in : Metric.ball (Ω Q.center) (Q.side / (2 * K₁)) ⊆ quasicubeSet Ω Q := by
    intro y hy
    refine ⟨Ω.symm y, ball_subset_cube_toSet Q ?_, Ω.apply_symm_apply y⟩
    rw [Metric.mem_ball] at hy ⊢
    have hanti := (biLipschitzWith_iff_dist.mp hΩ (Ω.symm y) Q.center).1
    rw [Ω.apply_symm_apply] at hanti
    have hmul : (K₁ : ℝ) * dist y (Ω Q.center) < Q.side / 2 := by
      calc
        (K₁ : ℝ) * dist y (Ω Q.center) < (K₁ : ℝ) * (Q.side / (2 * K₁)) :=
          mul_lt_mul_of_pos_left hy hK₁_pos
        _ = Q.side / 2 := by field_simp [hK₁_pos.ne']
    exact lt_of_le_of_lt hanti hmul
  have hball_out : quasicubeSet Ω Q ⊆ Metric.ball (Ω Q.center) ((K₂ : ℝ) * ((n : ℝ) * Q.side)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball]
    have hx_ball : dist x Q.center < (n : ℝ) * Q.side :=
      Metric.mem_ball.mp (cube_toSet_subset_ball hn Q hx)
    have hlip := (biLipschitzWith_iff_dist.mp hΩ x Q.center).2
    exact lt_of_le_of_lt hlip (mul_lt_mul_of_pos_left hx_ball hK₂_pos)
  have hvol_pos : 0 < volume (quasicubeSet Ω Q) :=
    lt_of_lt_of_le
      (Metric.measure_ball_pos volume (Ω Q.center) (div_pos Q.side_pos (mul_pos two_pos hK₁_pos)))
      (measure_mono hball_in)
  have hvol_lt_top : volume (quasicubeSet Ω Q) < ⊤ :=
    lt_of_le_of_lt (measure_mono hball_out) measure_ball_lt_top
  have hbdd : Bornology.IsBounded (quasicubeSet Ω Q) :=
    Metric.isBounded_ball.subset hball_out
  have hreal_pos : 0 < volume.real (quasicubeSet Ω Q) :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  exact ⟨hmeas, hbdd, hvol_pos, hvol_lt_top, Real.rpow_pos_of_pos hreal_pos _⟩

/-! ### 2. Fractional Poisson Integrals, Common Atoms, and Punctured Masses -/

/-- Extended-nonnegative **fractional Poisson integral**
`P^α(a, c; ν) = ∫⁻ x, a / (a + ‖x - c‖)^{n + 1 - α} dν(x)` on `ℝⁿ`. -/
def eFractionalPoisson {n : ℕ} (α a : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (a / (a + ‖x - c‖) ^ ((n : ℝ) + 1 - α)) ∂ν

/-- Definitional expansion of `eFractionalPoisson`. -/
theorem eFractionalPoisson_def {n : ℕ} (α a : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    eFractionalPoisson α a c ν =
      ∫⁻ x, ENNReal.ofReal (a / (a + ‖x - c‖) ^ ((n : ℝ) + 1 - α)) ∂ν :=
  rfl

/-- Extended-nonnegative **reproducing Poisson integral**
`𝒫^α(a, c; ν) = ∫⁻ y, (a / (a + ‖y - c‖)^2)^{n - α} dν(y)` on `ℝⁿ`. -/
def eReproducingPoisson {n : ℕ} (α a : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((a / (a + ‖y - c‖) ^ 2) ^ ((n : ℝ) - α)) ∂ν

/-- Definitional expansion of `eReproducingPoisson`. -/
theorem eReproducingPoisson_def {n : ℕ} (α a : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    eReproducingPoisson α a c ν =
      ∫⁻ y, ENNReal.ofReal ((a / (a + ‖y - c‖) ^ 2) ^ ((n : ℝ) - α)) ∂ν :=
  rfl

/-- Quasicube **fractional Poisson integral** `P^α(H, ν)` for `H = Ω(Q)`. -/
def quasicubePoisson {n : ℕ} (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) (ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  eFractionalPoisson α (quasicubeVolSide Ω Q) (quasicubeCenter Ω Q) ν

/-- Definitional expansion of `quasicubePoisson`. -/
theorem quasicubePoisson_def {n : ℕ} (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubePoisson α Ω Q ν =
      eFractionalPoisson α (quasicubeVolSide Ω Q) (quasicubeCenter Ω Q) ν :=
  rfl

/-- Quasicube **reproducing Poisson integral** `𝒫^α(H, ν)` for `H = Ω(Q)`. -/
def quasicubeReproducingPoisson {n : ℕ} (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) (ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  eReproducingPoisson α (quasicubeVolSide Ω Q) (quasicubeCenter Ω Q) ν

/-- Definitional expansion of `quasicubeReproducingPoisson`. -/
theorem quasicubeReproducingPoisson_def {n : ℕ} (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (Q : EuclideanCube n) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubeReproducingPoisson α Ω Q ν =
      eReproducingPoisson α (quasicubeVolSide Ω Q) (quasicubeCenter Ω Q) ν :=
  rfl

/-- Euclidean cube **fractional Poisson integral** `P^α(Q, ν)`. -/
def cubePoisson {n : ℕ} (α : ℝ) (Q : EuclideanCube n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  eFractionalPoisson α Q.side Q.center ν

/-- Definitional expansion of `cubePoisson`. -/
theorem cubePoisson_def {n : ℕ} (α : ℝ) (Q : EuclideanCube n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    cubePoisson α Q ν = eFractionalPoisson α Q.side Q.center ν :=
  rfl

/-- Euclidean cube **reproducing Poisson integral** `𝒫^α(Q, ν)`. -/
def cubeReproducingPoisson {n : ℕ} (α : ℝ) (Q : EuclideanCube n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  eReproducingPoisson α Q.side Q.center ν

/-- Definitional expansion of `cubeReproducingPoisson`. -/
theorem cubeReproducingPoisson_def {n : ℕ} (α : ℝ) (Q : EuclideanCube n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    cubeReproducingPoisson α Q ν = eReproducingPoisson α Q.side Q.center ν :=
  rfl

@[simp]
theorem quasicubePoisson_refl {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (Q : EuclideanCube n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubePoisson α (Equiv.refl _) Q ν = cubePoisson α Q ν := by
  simp [quasicubePoisson, cubePoisson, quasicubeVolSide_refl hn, quasicubeCenter]

@[simp]
theorem quasicubeReproducingPoisson_refl {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (Q : EuclideanCube n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubeReproducingPoisson α (Equiv.refl _) Q ν = cubeReproducingPoisson α Q ν := by
  simp [quasicubeReproducingPoisson, cubeReproducingPoisson, quasicubeVolSide_refl hn,
    quasicubeCenter]

/-- Monotonicity of `eReproducingPoisson` in the measure argument. -/
theorem eReproducingPoisson_mono {n : ℕ} (α a : ℝ) (c : EuclideanSpace ℝ (Fin n))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))} (h : ν₁ ≤ ν₂) :
    eReproducingPoisson α a c ν₁ ≤ eReproducingPoisson α a c ν₂ :=
  lintegral_mono' h le_rfl

/-- Set of **common point masses** `𝔓(σ, ω) = {p ∈ X : σ({p}) > 0 ∧ ω({p}) > 0}`. -/
def commonPointMasses {X : Type*} [MeasurableSpace X] (σ ω : Measure X) : Set X :=
  {p | 0 < σ {p} ∧ 0 < ω {p}}

/-- Definitional expansion of `commonPointMasses`. -/
theorem commonPointMasses_def {X : Type*} [MeasurableSpace X] (σ ω : Measure X) :
    commonPointMasses σ ω = {p | 0 < σ {p} ∧ 0 < ω {p}} :=
  rfl

@[simp]
theorem mem_commonPointMasses_iff {X : Type*} [MeasurableSpace X] {σ ω : Measure X} {p : X} :
    p ∈ commonPointMasses σ ω ↔ 0 < σ {p} ∧ 0 < ω {p} :=
  Iff.rfl

/-- Symmetry of `commonPointMasses`: `𝔓(ω, σ) = 𝔓(σ, ω)`. -/
theorem commonPointMasses_comm {X : Type*} [MeasurableSpace X] (σ ω : Measure X) :
    commonPointMasses ω σ = commonPointMasses σ ω := by
  ext p; simp [and_comm]

/-- **Punctured measure mass** `μ(E, P) = μ(E) - ⨆_{p ∈ E ∩ P} μ({p})` in `ℝ≥0∞`. -/
def puncturedMass {X : Type*} [MeasurableSpace X] (μ : Measure X) (P E : Set X) : ℝ≥0∞ :=
  μ E - ⨆ p ∈ E ∩ P, μ {p}

/-- Definitional expansion of `puncturedMass`. -/
theorem puncturedMass_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (P E : Set X) :
    puncturedMass μ P E = μ E - ⨆ p ∈ E ∩ P, μ {p} :=
  rfl

@[simp]
theorem puncturedMass_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (P E : Set X) :
    puncturedMass μ P E ≤ μ E :=
  tsub_le_self

@[simp]
theorem puncturedMass_of_disjoint {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {P E : Set X} (h : E ∩ P = ∅) :
    puncturedMass μ P E = μ E := by
  simp [puncturedMass, h]

/-- **Attainment of Largest Atom Mass**: in any measurable singleton space, if `μ E < ⊤` and `S ⊆ E`
is nonempty, there exists `p ∈ S` attaining `μ {p} = ⨆ q ∈ S, μ {q}`. -/
theorem exists_mem_eq_iSup_singleton_measure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) {E S : Set X}
    (hSE : S ⊆ E) (hfin : μ E < ⊤) (hSne : S.Nonempty) :
    ∃ p ∈ S, μ {p} = ⨆ q ∈ S, μ {q} := by
  classical
  set M : ℝ≥0∞ := ⨆ q ∈ S, μ {q}
  have hM_le : M ≤ μ E := iSup₂_le fun q hq ↦ measure_mono (singleton_subset_iff.mpr (hSE hq))
  have hM_lt_top : M < ⊤ := lt_of_le_of_lt hM_le hfin
  rcases eq_or_ne M 0 with hM0 | hMpos
  · obtain ⟨p, hp⟩ := hSne
    have hp_le : μ {p} ≤ M := le_iSup₂ (f := fun q (_ : q ∈ S) ↦ μ {q}) p hp
    have hp0 : μ {p} = 0 := le_bot_iff.mp (hp_le.trans hM0.le)
    exact ⟨p, hp, hp0.trans hM0.symm⟩
  · have hhalf_lt : M / 2 < M := ENNReal.half_lt_self hMpos hM_lt_top.ne
    have hhalf_pos : 0 < M / 2 := ENNReal.div_pos hMpos (by norm_num)
    let T : Set X := {q ∈ S | M / 2 < μ {q}}
    have hT_ne : T.Nonempty := by
      obtain ⟨q, hq⟩ := lt_iSup_iff.mp hhalf_lt
      obtain ⟨hqS, hqM⟩ := lt_iSup_iff.mp hq
      exact ⟨q, hqS, hqM⟩
    have hT_fin : T.Finite := by
      by_contra hinf
      obtain ⟨F, hFT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
        (Nat.floor ((μ E / (M / 2)).toReal) + 2)
      have hdisj : (F : Set X).PairwiseDisjoint (fun x : X ↦ ({x} : Set X)) :=
        fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy
      have hsum_le : (∑ x ∈ F, μ {x}) ≤ μ E := by
        rw [← measure_biUnion_finset hdisj fun x _ ↦ measurableSet_singleton x]
        exact measure_mono (iUnion₂_subset fun x hx ↦ singleton_subset_iff.mpr (hSE (hFT hx).1))
      have hsum_ge : (F.card : ℝ≥0∞) * (M / 2) ≤ ∑ x ∈ F, μ {x} := by
        calc
          (F.card : ℝ≥0∞) * (M / 2) = ∑ _x ∈ F, (M / 2) := by simp
          _ ≤ ∑ x ∈ F, μ {x} := Finset.sum_le_sum fun x hx ↦ (hFT hx).2.le
      have hdiv_lt : (F.card : ℝ≥0∞) ≤ μ E / (M / 2) :=
        ENNReal.le_div_iff_mul_le (Or.inl hhalf_pos.ne') (Or.inl (lt_trans hhalf_lt hM_lt_top).ne)
          |>.mpr (hsum_ge.trans hsum_le)
      have hdiv_fin : μ E / (M / 2) < ⊤ :=
        ENNReal.div_lt_top hfin.ne hhalf_pos.ne'
      have hreal := ENNReal.toReal_mono hdiv_fin.ne hdiv_lt
      rw [ENNReal.toReal_natCast, hcard] at hreal
      have hlt_succ : (μ E / (M / 2)).toReal < (Nat.floor (μ E / (M / 2)).toReal : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      push_cast at hreal
      linarith
    obtain ⟨p, hpT, hpmax⟩ :=
      hT_fin.toFinset.exists_max_image (fun q ↦ μ {q}) (hT_fin.toFinset_nonempty.mpr hT_ne)
    rw [Set.Finite.mem_toFinset] at hpT
    refine ⟨p, hpT.1, le_antisymm (le_iSup₂ (f := fun q (_ : q ∈ S) ↦ μ {q}) p hpT.1) ?_⟩
    refine iSup₂_le fun q hqS ↦ ?_
    by_cases hqT : M / 2 < μ {q}
    · exact hpmax q (hT_fin.mem_toFinset.mpr ⟨hqS, hqT⟩)
    · exact (not_lt.mp hqT).trans hpT.2.le

/-! ### 3. Two-Weight Fractional Muckenhoupt Characteristics -/

/-- Forward **quasicube one-tailed Muckenhoupt characteristic with a hole**:
`𝒜_{2,Ω}^α(σ, ω) = ⨆_Q (ω(H) / a_H^{n - α}) * 𝒫^α(H, 1_{H^c} σ)` (`H = Ω(Q)`). -/
def quasicubeOneTailedA2 (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ Q : EuclideanCube n,
    (ω (quasicubeSet Ω Q) / ENNReal.ofReal (quasicubeVolSide Ω Q ^ ((n : ℝ) - α))) *
      quasicubeReproducingPoisson α Ω Q (σ.restrict (quasicubeSet Ω Q)ᶜ)

/-- Definitional expansion of `quasicubeOneTailedA2`. -/
theorem quasicubeOneTailedA2_def (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubeOneTailedA2 n α Ω σ ω =
      ⨆ Q : EuclideanCube n,
        (ω (quasicubeSet Ω Q) / ENNReal.ofReal (quasicubeVolSide Ω Q ^ ((n : ℝ) - α))) *
          quasicubeReproducingPoisson α Ω Q (σ.restrict (quasicubeSet Ω Q)ᶜ) :=
  rfl

/-- Dual **quasicube one-tailed Muckenhoupt characteristic with a hole**:
`𝒜_{2,Ω}^{α,*}(σ, ω) = 𝒜_{2,Ω}^α(ω, σ)`. -/
def quasicubeDualOneTailedA2 (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  quasicubeOneTailedA2 n α Ω ω σ

/-- Definitional expansion of `quasicubeDualOneTailedA2`. -/
theorem quasicubeDualOneTailedA2_def (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubeDualOneTailedA2 n α Ω σ ω = quasicubeOneTailedA2 n α Ω ω σ :=
  rfl

/-- Unstarred **quasicube punctured Muckenhoupt characteristic** (puncturing `σ`):
`A_{2,Ω}^{α,punct}(σ, ω) = ⨆_Q σ(H, 𝔓) * ω(H) / a_H^{2(n - α)}` (`H = Ω(Q)`). -/
def quasicubePuncturedA2 (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ Q : EuclideanCube n,
    (puncturedMass σ (commonPointMasses σ ω) (quasicubeSet Ω Q) * ω (quasicubeSet Ω Q)) /
      ENNReal.ofReal (quasicubeVolSide Ω Q ^ (2 * ((n : ℝ) - α)))

/-- Definitional expansion of `quasicubePuncturedA2`. -/
theorem quasicubePuncturedA2_def (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubePuncturedA2 n α Ω σ ω =
      ⨆ Q : EuclideanCube n,
        (puncturedMass σ (commonPointMasses σ ω) (quasicubeSet Ω Q) * ω (quasicubeSet Ω Q)) /
          ENNReal.ofReal (quasicubeVolSide Ω Q ^ (2 * ((n : ℝ) - α))) :=
  rfl

/-- Starred **quasicube punctured Muckenhoupt characteristic** (puncturing `ω`):
`A_{2,Ω}^{α,*,punct}(σ, ω) = A_{2,Ω}^{α,punct}(ω, σ)`. -/
def quasicubeDualPuncturedA2 (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  quasicubePuncturedA2 n α Ω ω σ

/-- Definitional expansion of `quasicubeDualPuncturedA2`. -/
theorem quasicubeDualPuncturedA2_def (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubeDualPuncturedA2 n α Ω σ ω = quasicubePuncturedA2 n α Ω ω σ :=
  rfl

/-- Combined **quasicube Muckenhoupt characteristic**:
`𝔄_{2,Ω}^α = 𝒜_{2,Ω}^α + 𝒜_{2,Ω}^{α,*} + A_{2,Ω}^{α,punct} + A_{2,Ω}^{α,*,punct}`. -/
def quasicubeCombinedA2 (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  quasicubeOneTailedA2 n α Ω σ ω + quasicubeDualOneTailedA2 n α Ω σ ω +
    quasicubePuncturedA2 n α Ω σ ω + quasicubeDualPuncturedA2 n α Ω σ ω

/-- Definitional expansion of `quasicubeCombinedA2`. -/
theorem quasicubeCombinedA2_def (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubeCombinedA2 n α Ω σ ω =
      quasicubeOneTailedA2 n α Ω σ ω + quasicubeDualOneTailedA2 n α Ω σ ω +
        quasicubePuncturedA2 n α Ω σ ω + quasicubeDualPuncturedA2 n α Ω σ ω :=
  rfl

/-- Swap symmetry of `quasicubeCombinedA2`: `𝔄_{2,Ω}^α(ω, σ) = 𝔄_{2,Ω}^α(σ, ω)`. -/
theorem quasicubeCombinedA2_symm (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    quasicubeCombinedA2 n α Ω ω σ = quasicubeCombinedA2 n α Ω σ ω := by
  simp only [quasicubeCombinedA2_def, quasicubeDualOneTailedA2_def, quasicubeDualPuncturedA2_def]
  ac_rfl

/-- Euclidean (`Ω = id`) forward **one-tailed Muckenhoupt characteristic with a hole** `𝒜_2^α`. -/
def oneTailedA2 (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  quasicubeOneTailedA2 n α (Equiv.refl _) σ ω

/-- Definitional expansion of `oneTailedA2`. -/
theorem oneTailedA2_def (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    oneTailedA2 n α σ ω = quasicubeOneTailedA2 n α (Equiv.refl _) σ ω :=
  rfl

/-- Euclidean (`Ω = id`) dual **one-tailed Muckenhoupt characteristic with a hole** `𝒜_2^{α,*}`. -/
def dualOneTailedA2 (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  quasicubeDualOneTailedA2 n α (Equiv.refl _) σ ω

/-- Definitional expansion of `dualOneTailedA2`. -/
theorem dualOneTailedA2_def (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    dualOneTailedA2 n α σ ω = quasicubeDualOneTailedA2 n α (Equiv.refl _) σ ω :=
  rfl

/-- Euclidean (`Ω = id`) unstarred **punctured Muckenhoupt characteristic** `A_2^{α,punct}`. -/
def puncturedA2 (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  quasicubePuncturedA2 n α (Equiv.refl _) σ ω

/-- Definitional expansion of `puncturedA2`. -/
theorem puncturedA2_def (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    puncturedA2 n α σ ω = quasicubePuncturedA2 n α (Equiv.refl _) σ ω :=
  rfl

/-- Euclidean (`Ω = id`) starred **punctured Muckenhoupt characteristic** `A_2^{α,*,punct}`. -/
def dualPuncturedA2 (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  quasicubeDualPuncturedA2 n α (Equiv.refl _) σ ω

/-- Definitional expansion of `dualPuncturedA2`. -/
theorem dualPuncturedA2_def (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    dualPuncturedA2 n α σ ω = quasicubeDualPuncturedA2 n α (Equiv.refl _) σ ω :=
  rfl

/-- Euclidean (`Ω = id`) **combined Muckenhoupt characteristic** `𝔄_2^α`. -/
def combinedA2 (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  quasicubeCombinedA2 n α (Equiv.refl _) σ ω

/-- Definitional expansion of `combinedA2`. -/
theorem combinedA2_def (n : ℕ) (α : ℝ) (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    combinedA2 n α σ ω = quasicubeCombinedA2 n α (Equiv.refl _) σ ω :=
  rfl

/-- Monotonicity of the two one-tailed Muckenhoupt constants under restriction `ω.restrict E`. -/
theorem quasicubeOneTailedA2_restrict_le (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) (E : Set (EuclideanSpace ℝ (Fin n))) :
    quasicubeOneTailedA2 n α Ω σ (ω.restrict E) ≤ quasicubeOneTailedA2 n α Ω σ ω ∧
      quasicubeDualOneTailedA2 n α Ω σ (ω.restrict E) ≤
        quasicubeDualOneTailedA2 n α Ω σ ω := by
  constructor
  · refine iSup_le fun Q ↦ ?_
    have hle : (ω.restrict E) (quasicubeSet Ω Q) ≤ ω (quasicubeSet Ω Q) :=
      Measure.restrict_le_self (s := E) _
    exact le_trans (by gcongr) (le_iSup _ Q)
  · refine iSup_le fun Q ↦ ?_
    have hrest : (ω.restrict E).restrict (quasicubeSet Ω Q)ᶜ ≤
        ω.restrict (quasicubeSet Ω Q)ᶜ :=
      Measure.restrict_mono subset_rfl Measure.restrict_le_self
    have hP : quasicubeReproducingPoisson α Ω Q
        ((ω.restrict E).restrict (quasicubeSet Ω Q)ᶜ) ≤
        quasicubeReproducingPoisson α Ω Q (ω.restrict (quasicubeSet Ω Q)ᶜ) :=
      eReproducingPoisson_mono _ _ _ hrest
    exact le_trans (by gcongr) (le_iSup _ Q)

/-- **Common-Point-Mass Non-Vacuity Witness**: for a single shared Dirac mass `σ = ω = δ_p` at
`p ∈ ℝⁿ`, both holes and punctured masses vanish on every quasicube, so
`quasicubeCombinedA2 n α Ω (Measure.dirac p) (Measure.dirac p) = 0`. -/
theorem quasicubeCombinedA2_dirac_self (n : ℕ) (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    quasicubeCombinedA2 n α Ω (Measure.dirac p) (Measure.dirac p) = 0 := by
  have hone : quasicubeOneTailedA2 n α Ω (Measure.dirac p) (Measure.dirac p) = 0 := by
    rw [quasicubeOneTailedA2_def]
    refine le_antisymm (iSup_le fun Q ↦ ?_) zero_le
    by_cases hp : p ∈ quasicubeSet Ω Q
    · have hrest : (Measure.dirac p).restrict (quasicubeSet Ω Q)ᶜ = 0 := by
        rw [Measure.restrict_eq_zero]
        simp [hp]
      simp [quasicubeReproducingPoisson, eReproducingPoisson, hrest]
    · have hsub : quasicubeSet Ω Q ⊆ ({p} : Set (EuclideanSpace ℝ (Fin n)))ᶜ :=
        fun x hx hxp ↦ hp (mem_singleton_iff.mp hxp ▸ hx)
      have h0' : Measure.dirac p (quasicubeSet Ω Q) = 0 :=
        measure_mono_null hsub (by simp)
      simp [h0']
  have hpunct : quasicubePuncturedA2 n α Ω (Measure.dirac p) (Measure.dirac p) = 0 := by
    rw [quasicubePuncturedA2_def]
    refine le_antisymm (iSup_le fun Q ↦ ?_) zero_le
    by_cases hp : p ∈ quasicubeSet Ω Q
    · have hp_comm : p ∈ quasicubeSet Ω Q ∩ commonPointMasses (Measure.dirac p) (Measure.dirac p) :=
        ⟨hp, by simp, by simp⟩
      have hge : (1 : ℝ≥0∞) ≤
          ⨆ q ∈ quasicubeSet Ω Q ∩ commonPointMasses (Measure.dirac p) (Measure.dirac p),
            Measure.dirac p {q} := by
        refine le_trans ?_
          (le_iSup₂ (f := fun q (_ : q ∈ _) ↦ Measure.dirac p {q}) p hp_comm)
        simp
      have hle1 : Measure.dirac p (quasicubeSet Ω Q) ≤ 1 :=
        (measure_mono (subset_univ _)).trans (by simp)
      have hp0 : puncturedMass (Measure.dirac p)
          (commonPointMasses (Measure.dirac p) (Measure.dirac p)) (quasicubeSet Ω Q) = 0 :=
        tsub_eq_zero_iff_le.mpr (hle1.trans hge)
      simp [hp0]
    · have hsub : quasicubeSet Ω Q ⊆ ({p} : Set (EuclideanSpace ℝ (Fin n)))ᶜ :=
        fun x hx hxp ↦ hp (mem_singleton_iff.mp hxp ▸ hx)
      have h0' : Measure.dirac p (quasicubeSet Ω Q) = 0 :=
        measure_mono_null hsub (by simp)
      simp [h0']
  simp [quasicubeCombinedA2_def, quasicubeDualOneTailedA2_def, quasicubeDualPuncturedA2_def,
    hone, hpunct]

end MeasureTheory
