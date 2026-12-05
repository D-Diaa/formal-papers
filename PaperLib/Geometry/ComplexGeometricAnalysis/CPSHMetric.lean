/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarChernCurvature
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Positively Curved Line Bundles, Continuous Plurisubharmonic Metrics, and Darvas--Mabuchi Geometry

Constructs the real first Chern curvature two-form `HermitianLineMetric.chernTwoForm`, positivity
and differential-geometric ampleness (`HermitianLineMetric.IsPositivelyCurved`,
`HolomorphicLineBundle.IsAmple`), additive continuous Hermitian metrics
(`ContinuousHermitianMetric`) with global differences, constant shifts, pointwise maxima, and
global section norms, continuous plurisubharmonic metrics (`CPSHMetric`), normalized Monge--Ampère
probability measures on compact manifolds (`SmoothPositiveMetric.maMeasure`), smooth $L^p$ Finsler
path lengths and Darvas $d_p$ distances (`darvasDist`, `DarvasCPSH`), and Perron--Bremermann
Mabuchi geodesic envelopes (`mabuchiGeodesic`), together with exact zero-dimensional point
evaluations and $p < 1$ triangle-inequality sharpness counterexamples.

## Main declarations

* `AlgebraicGeometry.Kollar.HermitianLineMetric.chernTwoForm`,
  `AlgebraicGeometry.Kollar.HermitianLineMetric.IsPositivelyCurved`,
  `AlgebraicGeometry.Kollar.HolomorphicLineBundle.IsAmple`: real Chern `(1, 1)`-form
  `Re ((i / 2π) Θ(L, h))` and Kodaira ampleness.
* `AlgebraicGeometry.Kollar.ContinuousHermitianMetric`,
  `AlgebraicGeometry.Kollar.ContinuousHermitianMetric.addConst`,
  `AlgebraicGeometry.Kollar.ContinuousHermitianMetric.subMetric`,
  `AlgebraicGeometry.Kollar.ContinuousHermitianMetric.ofHermitianLineMetric`,
  `AlgebraicGeometry.Kollar.ContinuousHermitianMetric.pointwiseNormSq`: additive continuous
  metrics and global section norms.
* `AlgebraicGeometry.Kollar.ContinuousHermitianMetric.IsPlurisubharmonic`,
  `AlgebraicGeometry.Kollar.CPSHMetric`,
  `AlgebraicGeometry.Kollar.cpshMetricTrivialPUnitEquivReal`: continuous plurisubharmonic metrics
  with closure under shifts and pointwise maxima and the zero-dimensional `PUnit` equivalence.
* `AlgebraicGeometry.Kollar.SmoothPositiveMetric`,
  `AlgebraicGeometry.Kollar.SmoothPositiveMetric.maMeasure`,
  `AlgebraicGeometry.Kollar.smoothCurveFinslerLength`,
  `AlgebraicGeometry.Kollar.smoothFinslerDist`, `AlgebraicGeometry.Kollar.darvasDist`,
  `AlgebraicGeometry.Kollar.DarvasCPSH`, `AlgebraicGeometry.Kollar.mabuchiGeodesic`: Darvas $d_p$
  distances and Mabuchi subgeodesic envelopes.
* `AlgebraicGeometry.Kollar.isPositivelyCurved_trivial_punit`,
  `AlgebraicGeometry.Kollar.isAmple_trivial_punit`,
  `AlgebraicGeometry.Kollar.darvasDist_trivial_punit`,
  `AlgebraicGeometry.Kollar.mabuchiGeodesic_trivial_punit`,
  `AlgebraicGeometry.Kollar.exists_rpow_norm_triangle_counterexample_of_lt_one`: zero-dimensional
  exact model and $p < 1$ triangle-inequality sharpness witness.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

/-! ### 1. Real First Chern Curvature Two-Form and Ampleness -/

section RealChernAndAmpleness

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]

namespace HermitianLineMetric

/-- The real first Chern curvature two-form `ω_h = Re ((i / (2π)) • Θ(L, h))` of a smooth
Hermitian metric `h` on a holomorphic line bundle `L`. -/
def chernTwoForm {L : HolomorphicLineBundle (Fin n → ℂ) X} (h : HermitianLineMetric L) :
    SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) X :=
  SmoothForm.mapCoeff Complex.reCLM ((Complex.I / (2 * Real.pi : ℂ)) • (chernCurvature h).1)

/-- Definitional formula for `HermitianLineMetric.chernTwoForm`. -/
theorem chernTwoForm_def {L : HolomorphicLineBundle (Fin n → ℂ) X} (h : HermitianLineMetric L) :
    h.chernTwoForm =
      SmoothForm.mapCoeff Complex.reCLM
        ((Complex.I / (2 * Real.pi : ℂ)) • (chernCurvature h).1) := rfl

/-- Pointwise bilinear evaluation of `HermitianLineMetric.chernTwoForm`. -/
@[grind =]
theorem chernTwoForm_eval₂ {L : HolomorphicLineBundle (Fin n → ℂ) X} (h : HermitianLineMetric L)
    (x : X) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    h.chernTwoForm.eval₂ x u v =
      ((Complex.I / (2 * Real.pi : ℂ)) * (chernCurvature h).1.1 x ![u, v]).re := by
  rw [chernTwoForm_def, SmoothBundleForm.eval₂_apply, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, Complex.reCLM_apply, smul_eq_mul]

/-- The real Chern curvature two-form of the trivial constant-`1` metric vanishes. -/
@[simp]
theorem chernTwoForm_trivial :
    (HermitianLineMetric.trivial (Fin n → ℂ) X).chernTwoForm = 0 := by
  rw [chernTwoForm_def, chernCurvature_trivial]
  ext x v
  simp

/-- A smooth Hermitian metric `h` on `L` is **positively curved** when its real first Chern
curvature two-form `h.chernTwoForm` is a Kähler form on `X`. -/
def IsPositivelyCurved {L : HolomorphicLineBundle (Fin n → ℂ) X}
    (h : HermitianLineMetric L) : Prop :=
  h.chernTwoForm.IsKahler (Fin n → ℂ)

/-- Definitional unfolding of `HermitianLineMetric.IsPositivelyCurved`. -/
theorem isPositivelyCurved_def {L : HolomorphicLineBundle (Fin n → ℂ) X}
    (h : HermitianLineMetric L) :
    h.IsPositivelyCurved = h.chernTwoForm.IsKahler (Fin n → ℂ) := rfl

/-- Equivalence characterization of `HermitianLineMetric.IsPositivelyCurved`. -/
@[simp, grind =]
theorem isPositivelyCurved_iff {L : HolomorphicLineBundle (Fin n → ℂ) X}
    {h : HermitianLineMetric L} :
    h.IsPositivelyCurved ↔ h.chernTwoForm.IsKahler (Fin n → ℂ) := Iff.rfl

end HermitianLineMetric

/-- A holomorphic line bundle `L` is **ample** (in the differential-geometric Kodaira sense)
when it admits a positively curved smooth Hermitian fiber metric. -/
def HolomorphicLineBundle.IsAmple (L : HolomorphicLineBundle (Fin n → ℂ) X) : Prop :=
  ∃ h : HermitianLineMetric L, h.IsPositivelyCurved

/-- Definitional unfolding of `HolomorphicLineBundle.IsAmple`. -/
theorem HolomorphicLineBundle.isAmple_def (L : HolomorphicLineBundle (Fin n → ℂ) X) :
    L.IsAmple = ∃ h : HermitianLineMetric L, h.IsPositivelyCurved := rfl

/-- Equivalence characterization of `HolomorphicLineBundle.IsAmple`. -/
@[simp, grind =]
theorem HolomorphicLineBundle.isAmple_iff {L : HolomorphicLineBundle (Fin n → ℂ) X} :
    L.IsAmple ↔ ∃ h : HermitianLineMetric L, h.IsPositivelyCurved := Iff.rfl

end RealChernAndAmpleness

/-! ### 2. Continuous Hermitian Metrics and Plurisubharmonicity -/

section ContinuousMetrics

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- A **continuous Hermitian metric** on a holomorphic line bundle `L`, stored in additive local
weight notation `φ_i ∈ C(L.cover i, ℝ)` transforming via `φ_j = φ_i - log ‖g_{ij}‖` on overlaps. -/
@[ext]
structure ContinuousHermitianMetric (L : HolomorphicLineBundle (Fin n → ℂ) X) where
  /-- Continuous local additive real weight `φ_i` on `L.cover i`. -/
  weight : ∀ i : L.ι, C(L.cover i, ℝ)
  /-- Overlap transformation law: `φ_j(x) = φ_i(x) - log ‖g_{ij}(x)‖`. -/
  compat : ∀ i j (x : X) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j),
    weight j ⟨x, hj⟩ = weight i ⟨x, hi⟩ - Real.log ‖L.cocycle i j x‖

namespace ContinuousHermitianMetric

variable {L : HolomorphicLineBundle (Fin n → ℂ) X}

/-- Shift a continuous Hermitian metric `φ` by an additive real constant `c`. -/
def addConst (φ : ContinuousHermitianMetric L) (c : ℝ) : ContinuousHermitianMetric L where
  weight i := φ.weight i + ContinuousMap.const (L.cover i) c
  compat i j x hi hj := by
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    linarith [φ.compat i j x hi hj]

/-- Definitional local weight of `ContinuousHermitianMetric.addConst`. -/
@[simp, grind =]
theorem addConst_weight (φ : ContinuousHermitianMetric L) (c : ℝ) (i : L.ι)
    (x : L.cover i) :
    (φ.addConst c).weight i x = φ.weight i x + c := rfl

/-- Adding `0` leaves a continuous Hermitian metric unchanged. -/
@[simp]
theorem addConst_zero (φ : ContinuousHermitianMetric L) : φ.addConst 0 = φ := by
  ext i x; simp

/-- Successive constant shifts add. -/
@[simp]
theorem addConst_addConst (φ : ContinuousHermitianMetric L) (c₁ c₂ : ℝ) :
    (φ.addConst c₁).addConst c₂ = φ.addConst (c₁ + c₂) := by
  ext i x; simp [add_assoc]

/-- The **global continuous difference** `φ - ψ ∈ C(X, ℝ)` of two continuous Hermitian metrics on
`L`, locally given by `φ_i(x) - ψ_i(x)`. -/
def subMetric (φ ψ : ContinuousHermitianMetric L) : C(X, ℝ) :=
  ContinuousMap.liftCover (fun i : L.ι ↦ (L.cover i : Set X))
    (fun i ↦ φ.weight i - ψ.weight i)
    (fun i j x hi hj ↦ by
      simp only [ContinuousMap.sub_apply]
      rw [φ.compat j i x hj hi, ψ.compat j i x hj hi]
      ring)
    (fun x ↦ let ⟨i, hi⟩ := L.exists_mem_cover x; ⟨i, (L.cover i).isOpen.mem_nhds hi⟩)

/-- Local evaluation of `ContinuousHermitianMetric.subMetric` on any trivializing open `L.cover i`.
-/
theorem subMetric_apply (φ ψ : ContinuousHermitianMetric L) {i : L.ι} {x : X}
    (hx : x ∈ L.cover i) :
    φ.subMetric ψ x = φ.weight i ⟨x, hx⟩ - ψ.weight i ⟨x, hx⟩ :=
  ContinuousMap.liftCover_coe (S := fun j : L.ι ↦ (L.cover j : Set X))
    (φ := fun j ↦ φ.weight j - ψ.weight j) (i := i) ⟨x, hx⟩

/-- Adding a constant to the first metric shifts `subMetric` by that constant. -/
@[simp]
theorem subMetric_addConst_left (φ ψ : ContinuousHermitianMetric L) (c : ℝ) :
    (φ.addConst c).subMetric ψ = φ.subMetric ψ + ContinuousMap.const X c := by
  ext x
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  rw [ContinuousMap.add_apply, ContinuousMap.const_apply, subMetric_apply _ _ hi,
    subMetric_apply _ _ hi, addConst_weight]
  ring

/-- Pointwise partial order on `ContinuousHermitianMetric L`: `φ ≤ ψ` iff `φ_i ≤ ψ_i` everywhere. -/
instance : LE (ContinuousHermitianMetric L) where
  le φ ψ := ∀ (i : L.ι) (x : L.cover i), φ.weight i x ≤ ψ.weight i x

/-- Equivalence characterization of `φ ≤ ψ` on `ContinuousHermitianMetric L`. -/
@[simp, grind =]
theorem le_iff {φ ψ : ContinuousHermitianMetric L} :
    φ ≤ ψ ↔ ∀ (i : L.ι) (x : L.cover i), φ.weight i x ≤ ψ.weight i x := Iff.rfl

instance : PartialOrder (ContinuousHermitianMetric L) where
  le := (· ≤ ·)
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ i x := (h₁₂ i x).trans (h₂₃ i x)
  le_antisymm _ _ h₁₂ h₂₁ :=
    ContinuousHermitianMetric.ext (funext fun i ↦ ContinuousMap.ext fun x ↦
      le_antisymm (h₁₂ i x) (h₂₁ i x))

/-- Pointwise maximum of two continuous Hermitian metrics on `L`. -/
def maxMetric (φ ψ : ContinuousHermitianMetric L) : ContinuousHermitianMetric L where
  weight i := ⟨fun x ↦ max (φ.weight i x) (ψ.weight i x),
    (φ.weight i).continuous.max (ψ.weight i).continuous⟩
  compat i j x hi hj := by
    change max (φ.weight j ⟨x, hj⟩) (ψ.weight j ⟨x, hj⟩) =
      max (φ.weight i ⟨x, hi⟩) (ψ.weight i ⟨x, hi⟩) - Real.log ‖L.cocycle i j x‖
    rw [φ.compat i j x hi hj, ψ.compat i j x hi hj]
    exact max_sub_sub_right _ _ _

/-- Local weight of `ContinuousHermitianMetric.maxMetric`. -/
@[simp, grind =]
theorem maxMetric_weight (φ ψ : ContinuousHermitianMetric L) (i : L.ι) (x : L.cover i) :
    (φ.maxMetric ψ).weight i x = max (φ.weight i x) (ψ.weight i x) := rfl

/-- Embed a smooth Hermitian fiber metric `h` as a continuous Hermitian metric with local additive
weights `-(1/2) * log (h_i)`. -/
def ofHermitianLineMetric (h : HermitianLineMetric L) : ContinuousHermitianMetric L where
  weight i := ⟨fun x ↦ -(1 / 2 : ℝ) * Real.log (h.weight i x),
    continuous_const.mul (Continuous.log (h.smooth_weight i).continuous
      fun x ↦ (h.weight_pos i x).ne')⟩
  compat i j x hi hj := by
    change -(1 / 2 : ℝ) * Real.log (h.weight j ⟨x, hj⟩) =
      -(1 / 2 : ℝ) * Real.log (h.weight i ⟨x, hi⟩) - Real.log ‖L.cocycle i j x‖
    have hgn : ‖L.cocycle i j x‖ ≠ 0 := norm_ne_zero_iff.mpr (L.cocycle_ne_zero i j x hi hj)
    have hpos_i : 0 < h.weight i ⟨x, hi⟩ := h.weight_pos i ⟨x, hi⟩
    rw [h.compat i j x hi hj, Real.log_mul (pow_ne_zero 2 hgn) hpos_i.ne',
      Real.log_pow, Nat.cast_ofNat]
    ring

/-- Local additive weight of `ContinuousHermitianMetric.ofHermitianLineMetric`. -/
@[simp, grind =]
theorem ofHermitianLineMetric_weight (h : HermitianLineMetric L) (i : L.ι) (x : L.cover i) :
    (ofHermitianLineMetric h).weight i x = -(1 / 2 : ℝ) * Real.log (h.weight i x) := rfl

/-- Pointwise norm squared `|s|_{kφ}² ∈ C(X, ℝ)` of a global holomorphic section `s` of `L^{⊗ k}`
with respect to a continuous Hermitian metric `φ` on `L`. -/
def pointwiseNormSq (φ : ContinuousHermitianMetric L) (k : ℕ)
    (s : HolomorphicSection (L.npow k)) : C(X, ℝ) :=
  ContinuousMap.liftCover (fun i : L.ι ↦ (L.cover i : Set X))
    (fun i ↦
      { toFun := fun x ↦
          ‖(s.sec i : L.cover i → ℂ) x‖ ^ 2 * Real.exp (-2 * (k : ℝ) * φ.weight i x)
        continuous_toFun := by
          have hs_cont : Continuous (fun x : L.cover i ↦ ‖(s.sec i : L.cover i → ℂ) x‖ ^ 2) :=
            ((s.holomorphic i).continuous.norm).pow 2
          have hexp_cont : Continuous
              (fun x : L.cover i ↦ Real.exp (-2 * (k : ℝ) * φ.weight i x)) :=
            Real.continuous_exp.comp (continuous_const.mul (φ.weight i).continuous)
          exact hs_cont.mul hexp_cont })
    (fun i j x hi hj ↦ by
      let si : ℂ := (s.sec i : L.cover i → ℂ) ⟨x, hi⟩
      let sj : ℂ := (s.sec j : L.cover j → ℂ) ⟨x, hj⟩
      change ‖si‖ ^ 2 * Real.exp (-2 * (k : ℝ) * φ.weight i ⟨x, hi⟩) =
        ‖sj‖ ^ 2 * Real.exp (-2 * (k : ℝ) * φ.weight j ⟨x, hj⟩)
      have hs : sj = L.cocycle j i x ^ k * si := s.compat j i x hj hi
      have hmul : L.cocycle i j x * L.cocycle j i x = 1 := L.cocycle_mul_symm i j x hi hj
      have hg_pos : 0 < ‖L.cocycle i j x‖ :=
        norm_pos_iff.mpr (L.cocycle_ne_zero i j x hi hj)
      have hnorm_mul : ‖L.cocycle i j x‖ * ‖L.cocycle j i x‖ = 1 := by
        rw [← norm_mul, hmul, norm_one]
      have hcompat := φ.compat i j x hi hj
      have hexp : Real.exp (-2 * (k : ℝ) * φ.weight j ⟨x, hj⟩) =
          Real.exp (-2 * (k : ℝ) * φ.weight i ⟨x, hi⟩) * ‖L.cocycle i j x‖ ^ (2 * k) := by
        have hexp_pow : Real.exp (Real.log ‖L.cocycle i j x‖ * ((2 * k : ℕ) : ℝ)) =
            ‖L.cocycle i j x‖ ^ (2 * k) := by
          rw [Real.exp_mul, Real.exp_log hg_pos, Real.rpow_natCast]
        rw [hcompat,
          show -2 * (k : ℝ) * (φ.weight i ⟨x, hi⟩ - Real.log ‖L.cocycle i j x‖) =
            -2 * (k : ℝ) * φ.weight i ⟨x, hi⟩ +
              (Real.log ‖L.cocycle i j x‖ * ((2 * k : ℕ) : ℝ)) by push_cast; ring,
          Real.exp_add, hexp_pow]
      have hnorm_pow : ‖sj‖ ^ 2 * ‖L.cocycle i j x‖ ^ (2 * k) = ‖si‖ ^ 2 := by
        have h2k : ‖L.cocycle i j x‖ ^ (2 * k) = (‖L.cocycle i j x‖ ^ k) ^ 2 := by
          rw [mul_comm 2 k, pow_mul]
        rw [hs, norm_mul, norm_pow, mul_pow, h2k]
        have h1 : (‖L.cocycle j i x‖ ^ k) ^ 2 * (‖L.cocycle i j x‖ ^ k) ^ 2 = 1 := by
          calc (‖L.cocycle j i x‖ ^ k) ^ 2 * (‖L.cocycle i j x‖ ^ k) ^ 2
              = ((‖L.cocycle i j x‖ * ‖L.cocycle j i x‖) ^ k) ^ 2 := by ring
            _ = 1 := by rw [hnorm_mul, one_pow, one_pow]
        calc (‖L.cocycle j i x‖ ^ k) ^ 2 * ‖si‖ ^ 2 * (‖L.cocycle i j x‖ ^ k) ^ 2
            = ((‖L.cocycle j i x‖ ^ k) ^ 2 * (‖L.cocycle i j x‖ ^ k) ^ 2) * ‖si‖ ^ 2 := by ring
          _ = ‖si‖ ^ 2 := by rw [h1, one_mul]
      rw [hexp]
      calc ‖si‖ ^ 2 * Real.exp (-2 * (k : ℝ) * φ.weight i ⟨x, hi⟩)
          = (‖sj‖ ^ 2 * ‖L.cocycle i j x‖ ^ (2 * k)) *
              Real.exp (-2 * (k : ℝ) * φ.weight i ⟨x, hi⟩) := by rw [hnorm_pow]
        _ = ‖sj‖ ^ 2 * (Real.exp (-2 * (k : ℝ) * φ.weight i ⟨x, hi⟩) *
              ‖L.cocycle i j x‖ ^ (2 * k)) := by ring)
    (fun x ↦ let ⟨i, hi⟩ := L.exists_mem_cover x; ⟨i, (L.cover i).isOpen.mem_nhds hi⟩)

/-- Local evaluation of `ContinuousHermitianMetric.pointwiseNormSq` on `L.cover i`. -/
theorem pointwiseNormSq_apply (φ : ContinuousHermitianMetric L) (k : ℕ)
    (s : HolomorphicSection (L.npow k)) {i : L.ι} {x : X} (hx : x ∈ L.cover i) :
    φ.pointwiseNormSq k s x =
      ‖(s.sec i : L.cover i → ℂ) ⟨x, hx⟩‖ ^ 2 * Real.exp (-2 * (k : ℝ) * φ.weight i ⟨x, hx⟩) :=
  ContinuousMap.liftCover_coe (S := fun j : L.ι ↦ (L.cover j : Set X)) (i := i) ⟨x, hx⟩

/-- Local coordinate lift of `φ.weight i` along `e.symm`, extended by `0` outside `L.cover i`. -/
def chartWeightEReal (φ : ContinuousHermitianMetric L) (i : L.ι)
    (e : OpenPartialHomeomorph X (Fin n → ℂ)) (z : Fin n → ℂ) : EReal := by
  classical
  exact if hz : e.symm z ∈ L.cover i then ((φ.weight i ⟨e.symm z, hz⟩ : ℝ) : EReal) else 0

/-- On points `z` with `e.symm z ∈ L.cover i`, `chartWeightEReal` equals
`φ.weight i ⟨e.symm z, hz⟩`. -/
theorem chartWeightEReal_of_mem (φ : ContinuousHermitianMetric L) (i : L.ι)
    (e : OpenPartialHomeomorph X (Fin n → ℂ)) {z : Fin n → ℂ} (hz : e.symm z ∈ L.cover i) :
    φ.chartWeightEReal i e z = ((φ.weight i ⟨e.symm z, hz⟩ : ℝ) : EReal) := by
  classical
  dsimp only [chartWeightEReal]
  rw [dite_eq_left hz]

/-- A continuous Hermitian metric `φ` on `L` is **plurisubharmonic** when in every holomorphic
local chart `e : X → Fin n → ℂ` and every trivializing open `L.cover i`, the coordinate expression
`z ↦ φ_i(e⁻¹ z)` is plurisubharmonic on `e.target ∩ e.symm ⁻¹' (e.source ∩ L.cover i)`. -/
def IsPlurisubharmonic (φ : ContinuousHermitianMetric L) : Prop :=
  ∀ (i : L.ι) (e : OpenPartialHomeomorph X (Fin n → ℂ)),
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e e.source →
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e.symm e.target →
    Complex.IsPlurisubharmonicOn (φ.chartWeightEReal i e)
      (e.target ∩ e.symm ⁻¹' (e.source ∩ (L.cover i : Set X)))

/-- Definitional unfolding of `ContinuousHermitianMetric.IsPlurisubharmonic`. -/
theorem isPlurisubharmonic_def (φ : ContinuousHermitianMetric L) :
    φ.IsPlurisubharmonic =
      ∀ (i : L.ι) (e : OpenPartialHomeomorph X (Fin n → ℂ)),
        ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e e.source →
        ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e.symm e.target →
        Complex.IsPlurisubharmonicOn (φ.chartWeightEReal i e)
          (e.target ∩ e.symm ⁻¹' (e.source ∩ (L.cover i : Set X))) := rfl

/-- Equivalence characterization of `ContinuousHermitianMetric.IsPlurisubharmonic`. -/
@[simp, grind =]
theorem isPlurisubharmonic_iff {φ : ContinuousHermitianMetric L} :
    φ.IsPlurisubharmonic ↔
      ∀ (i : L.ι) (e : OpenPartialHomeomorph X (Fin n → ℂ)),
        ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e e.source →
        ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e.symm e.target →
        Complex.IsPlurisubharmonicOn (φ.chartWeightEReal i e)
          (e.target ∩ e.symm ⁻¹' (e.source ∩ (L.cover i : Set X))) := Iff.rfl

/-- Adding a real constant preserves plurisubharmonicity of a continuous Hermitian metric. -/
theorem IsPlurisubharmonic.addConst {φ : ContinuousHermitianMetric L}
    (hφ : φ.IsPlurisubharmonic) (c : ℝ) : (φ.addConst c).IsPlurisubharmonic := by
  intro i e he he'
  let U : Set (Fin n → ℂ) := e.target ∩ e.symm ⁻¹' (e.source ∩ (L.cover i : Set X))
  have hbase := hφ i e he he'
  have hconst := Complex.isPlurisubharmonicOn_coe_const (V := Fin n → ℂ) c U
  refine (hbase.add hconst).congr fun z hz ↦ ?_
  have hz_cov : e.symm z ∈ L.cover i := hz.2.2
  rw [Pi.add_apply, φ.chartWeightEReal_of_mem i e hz_cov,
    (φ.addConst c).chartWeightEReal_of_mem i e hz_cov, addConst_weight, EReal.coe_add]

/-- Pointwise maximum of two continuous plurisubharmonic Hermitian metrics is plurisubharmonic. -/
theorem IsPlurisubharmonic.maxMetric {φ ψ : ContinuousHermitianMetric L}
    (hφ : φ.IsPlurisubharmonic) (hψ : ψ.IsPlurisubharmonic) :
    (φ.maxMetric ψ).IsPlurisubharmonic := by
  intro i e he he'
  refine ((hφ i e he he').max (hψ i e he he')).congr fun z hz ↦ ?_
  have hz_cov : e.symm z ∈ L.cover i := hz.2.2
  dsimp only
  rw [φ.chartWeightEReal_of_mem i e hz_cov, ψ.chartWeightEReal_of_mem i e hz_cov,
    (φ.maxMetric ψ).chartWeightEReal_of_mem i e hz_cov, maxMetric_weight]
  rcases le_total (φ.weight i ⟨e.symm z, hz_cov⟩) (ψ.weight i ⟨e.symm z, hz_cov⟩) with hle | hle
  · rw [max_eq_right hle, max_eq_right (EReal.coe_le_coe_iff.mpr hle)]
  · rw [max_eq_left hle, max_eq_left (EReal.coe_le_coe_iff.mpr hle)]

end ContinuousHermitianMetric

/-- A **continuous plurisubharmonic Hermitian metric** (`φ ∈ CPSH(X, L)`) on a holomorphic line
bundle `L`. -/
@[ext]
structure CPSHMetric (L : HolomorphicLineBundle (Fin n → ℂ) X) extends
    ContinuousHermitianMetric L where
  /-- Plurisubharmonicity in every holomorphic local chart and trivializing open. -/
  isPlurisubharmonic : toContinuousHermitianMetric.IsPlurisubharmonic

namespace CPSHMetric

variable {L : HolomorphicLineBundle (Fin n → ℂ) X}

/-- Shift a `CPSHMetric` by an additive real constant `c`. -/
def addConst (φ : CPSHMetric L) (c : ℝ) : CPSHMetric L where
  toContinuousHermitianMetric := φ.toContinuousHermitianMetric.addConst c
  isPlurisubharmonic := φ.isPlurisubharmonic.addConst c

/-- Definitional local weight of `CPSHMetric.addConst`. -/
@[simp, grind =]
theorem addConst_weight (φ : CPSHMetric L) (c : ℝ) (i : L.ι) (x : L.cover i) :
    (φ.addConst c).weight i x = φ.weight i x + c := rfl

/-- Adding `0` leaves a `CPSHMetric` unchanged. -/
@[simp]
theorem addConst_zero (φ : CPSHMetric L) : φ.addConst 0 = φ :=
  CPSHMetric.ext (funext fun i ↦ ContinuousMap.ext fun x ↦ add_zero (φ.weight i x))

/-- Successive constant shifts on `CPSHMetric` add. -/
@[simp]
theorem addConst_addConst (φ : CPSHMetric L) (c₁ c₂ : ℝ) :
    (φ.addConst c₁).addConst c₂ = φ.addConst (c₁ + c₂) :=
  CPSHMetric.ext (funext fun i ↦ ContinuousMap.ext fun x ↦ add_assoc (φ.weight i x) c₁ c₂)

instance : LE (CPSHMetric L) where
  le φ ψ := φ.toContinuousHermitianMetric ≤ ψ.toContinuousHermitianMetric

/-- Equivalence characterization of `φ ≤ ψ` on `CPSHMetric L`. -/
@[simp, grind =]
theorem le_iff {φ ψ : CPSHMetric L} :
    φ ≤ ψ ↔ ∀ (i : L.ι) (x : L.cover i), φ.weight i x ≤ ψ.weight i x := Iff.rfl

instance : PartialOrder (CPSHMetric L) where
  le := (· ≤ ·)
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ i x := (h₁₂ i x).trans (h₂₃ i x)
  le_antisymm _ _ h₁₂ h₂₁ :=
    CPSHMetric.ext (funext fun i ↦ ContinuousMap.ext fun x ↦ le_antisymm (h₁₂ i x) (h₂₁ i x))

/-- Pointwise supremum `max(φ, ψ)` of two `CPSHMetric`s. -/
def sup (φ ψ : CPSHMetric L) : CPSHMetric L where
  toContinuousHermitianMetric :=
    φ.toContinuousHermitianMetric.maxMetric ψ.toContinuousHermitianMetric
  isPlurisubharmonic := φ.isPlurisubharmonic.maxMetric ψ.isPlurisubharmonic

/-- Local weight of `CPSHMetric.sup`. -/
@[simp, grind =]
theorem sup_weight (φ ψ : CPSHMetric L) (i : L.ι) (x : L.cover i) :
    (φ.sup ψ).weight i x = max (φ.weight i x) (ψ.weight i x) := rfl

end CPSHMetric

end ContinuousMetrics

/-! ### 3. Smooth Positive Metrics, Darvas `d_p` Distance, and Mabuchi Geodesics -/

section DarvasAndMabuchi

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Type synonym for `CPSHMetric L` paired with a fixed Darvas exponent `p : ℝ`. -/
def DarvasCPSH (L : HolomorphicLineBundle (Fin n → ℂ) X) (_p : ℝ) : Type := CPSHMetric L

namespace DarvasCPSH

variable {L : HolomorphicLineBundle (Fin n → ℂ) X} {p : ℝ}

/-- Equivalence identifying `DarvasCPSH L p` with `CPSHMetric L`. -/
def toCPSHEquiv : DarvasCPSH L p ≃ CPSHMetric L := Equiv.refl _

/-- Forward map `DarvasCPSH L p → CPSHMetric L`. -/
def toCPSH (φ : DarvasCPSH L p) : CPSHMetric L := toCPSHEquiv φ

/-- Inverse map `CPSHMetric L → DarvasCPSH L p`. -/
def ofCPSH (φ : CPSHMetric L) : DarvasCPSH L p := toCPSHEquiv.symm φ

@[simp] theorem toCPSH_ofCPSH (φ : CPSHMetric L) : toCPSH (ofCPSH (p := p) φ) = φ := rfl

@[simp] theorem ofCPSH_toCPSH (φ : DarvasCPSH L p) : ofCPSH (toCPSH φ) = φ := rfl

end DarvasCPSH

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]

/-- A **smooth positively curved Hermitian metric** `ψ ∈ H⁺(X, L)` on a holomorphic line bundle
`L`. -/
@[ext]
structure SmoothPositiveMetric (L : HolomorphicLineBundle (Fin n → ℂ) X) where
  /-- Underlying smooth Hermitian fiber metric. -/
  metric : HermitianLineMetric L
  /-- Positivity of the real first Chern curvature two-form `metric.chernTwoForm`. -/
  isPositivelyCurved : metric.IsPositivelyCurved

namespace SmoothPositiveMetric

variable {L : HolomorphicLineBundle (Fin n → ℂ) X}

/-- Underlying continuous Hermitian metric of a smooth positive metric. -/
def toContinuousHermitianMetric (ψ : SmoothPositiveMetric L) : ContinuousHermitianMetric L :=
  ContinuousHermitianMetric.ofHermitianLineMetric ψ.metric

/-- Shift a smooth positive metric by an additive constant `c` (multiplying fiber weight by
`exp (-2c)`). -/
def addConst (ψ : SmoothPositiveMetric L) (c : ℝ) : SmoothPositiveMetric L :=
  let m : HermitianLineMetric L :=
    { weight := fun i x ↦ Real.exp (-2 * c) * ψ.metric.weight i x
      smooth_weight := fun i ↦ contMDiff_const.mul (ψ.metric.smooth_weight i)
      weight_pos := fun i x ↦ mul_pos (Real.exp_pos _) (ψ.metric.weight_pos i x)
      compat := fun i j x hi hj ↦ by
        rw [ψ.metric.compat i j x hi hj]
        ring }
  ⟨m, by
    have hlog : ∀ i : L.ι,
        logWeightForm m ⊤ i =
          smoothZeroTypeForm (E := Fin n → ℂ) (U := (⊤ ⊓ L.cover i : Opens X))
            (fun _ ↦ ((-2 * c : ℝ) : ℂ)) contMDiff_const +
            logWeightForm ψ.metric ⊤ i := by
      intro i
      apply Subtype.ext; apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
      let vE : Fin 0 → (Fin n → ℂ) := v
      change (logWeightForm m ⊤ i).1.1 x vE =
        (smoothZeroTypeForm (E := Fin n → ℂ) (U := (⊤ ⊓ L.cover i : Opens X))
          (fun _ ↦ ((-2 * c : ℝ) : ℂ)) contMDiff_const).1.1 x vE +
          (logWeightForm ψ.metric ⊤ i).1.1 x vE
      rw [logWeightForm_apply, smoothZeroTypeForm_apply, logWeightForm_apply]
      dsimp only [m]
      rw [Real.log_mul (Real.exp_pos _).ne' (ψ.metric.weight_pos i ⟨x.1, x.2.2⟩).ne',
        Real.log_exp, Complex.ofReal_add]
    have hconn : ∀ i : L.ι, connectionForm m ⊤ i = connectionForm ψ.metric ⊤ i := by
      intro i
      rw [connectionForm_def, connectionForm_def, hlog i, map_add]
      have hconst0 : delType 0 0
          (smoothZeroTypeForm (E := Fin n → ℂ) (U := (⊤ ⊓ L.cover i : Opens X))
            (fun _ ↦ ((-2 * c : ℝ) : ℂ)) contMDiff_const) = 0 := by
        apply Subtype.ext; apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
        let vE : Fin ((0 + 1) + 0) → (Fin n → ℂ) := v
        have h1 := delType_apply 0 0
          (smoothZeroTypeForm (E := Fin n → ℂ) (U := (⊤ ⊓ L.cover i : Opens X))
            (fun _ ↦ ((-2 * c : ℝ) : ℂ)) contMDiff_const) x vE
        have h2 := del_smoothZeroForm_apply (E := Fin n → ℂ) (U := (⊤ ⊓ L.cover i : Opens X))
          (fun _ ↦ ((-2 * c : ℝ) : ℂ)) contMDiff_const x (v 0)
        have hv : (fun k : Fin 1 ↦ (v (Fin.cast (by rfl) k) : TangentSpace 𝓘(ℝ, Fin n → ℂ) x)) =
            ![v 0] := funext fun a ↦ by fin_cases a; rfl
        refine h1.trans ?_
        change ((ofComplexManifold (Fin n → ℂ) (⊤ ⊓ L.cover i : Opens X)).del
          (smoothZeroForm (fun _ ↦ ((-2 * c : ℝ) : ℂ)) contMDiff_const)).1 x
            (fun k : Fin 1 ↦ (v (Fin.cast (by rfl) k) : TangentSpace 𝓘(ℝ, Fin n → ℂ) x)) = 0
        rw [hv, h2]
        simp [mvfderiv, mfderiv_const]
      rw [hconst0, zero_add]
    have hcurv : chernCurvature m = chernCurvature ψ.metric := by
      apply Subtype.ext; apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
      obtain ⟨i, hi⟩ := L.exists_mem_cover x
      rw [chernCurvature_apply m ⊤ i ⟨x, trivial, hi⟩ v,
        chernCurvature_apply ψ.metric ⊤ i ⟨x, trivial, hi⟩ v,
        localCurvatureForm_def, localCurvatureForm_def, hconn i]
    have htwo : m.chernTwoForm = ψ.metric.chernTwoForm := by
      rw [HermitianLineMetric.chernTwoForm_def, HermitianLineMetric.chernTwoForm_def, hcurv]
    rw [HermitianLineMetric.isPositivelyCurved_iff, htwo]
    exact ψ.isPositivelyCurved⟩

/-- Canonical Kähler volume measure `ω_ψ^n / n!` associated to a positively curved smooth
Hermitian metric `ψ`. -/
def kahlerMeasure [MeasurableSpace X] [LindelofSpace X]
    (ψ : SmoothPositiveMetric L) : Measure X :=
  have : FiniteDimensional ℝ (Fin n → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin n → ℂ)
  Measure.map WithMetric.ofWithMetric
    (riemannianVolume 𝓘(ℝ, Fin n → ℂ)
      (WithMetric ψ.isPositivelyCurved.toContMDiffRiemannianMetric))

/-- Definitional unfolding of `SmoothPositiveMetric.kahlerMeasure`. -/
theorem kahlerMeasure_def [MeasurableSpace X] [LindelofSpace X]
    (ψ : SmoothPositiveMetric L) :
    ψ.kahlerMeasure =
      have : FiniteDimensional ℝ (Fin n → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin n → ℂ)
      Measure.map WithMetric.ofWithMetric
        (riemannianVolume 𝓘(ℝ, Fin n → ℂ)
          (WithMetric ψ.isPositivelyCurved.toContMDiffRiemannianMetric)) := rfl

/-- Total mass of `SmoothPositiveMetric.kahlerMeasure` equals the Riemannian total volume. -/
theorem kahlerMeasure_univ [MeasurableSpace X] [BorelSpace X] [LindelofSpace X]
    (ψ : SmoothPositiveMetric L) :
    ψ.kahlerMeasure Set.univ =
      have : FiniteDimensional ℝ (Fin n → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin n → ℂ)
      riemannianVolume 𝓘(ℝ, Fin n → ℂ)
        (WithMetric ψ.isPositivelyCurved.toContMDiffRiemannianMetric) Set.univ := by
  have : FiniteDimensional ℝ (Fin n → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin n → ℂ)
  rw [kahlerMeasure_def,
    Measure.map_apply WithMetric.continuous_ofWithMetric.measurable MeasurableSet.univ,
    Set.preimage_univ]

/-- On a nonempty compact manifold, `SmoothPositiveMetric.kahlerMeasure Set.univ` is strictly
positive. -/
theorem kahlerMeasure_univ_pos [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    (ψ : SmoothPositiveMetric L) : 0 < ψ.kahlerMeasure Set.univ := by
  have : FiniteDimensional ℝ (Fin n → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin n → ℂ)
  have : Nonempty (WithMetric ψ.isPositivelyCurved.toContMDiffRiemannianMetric) :=
    (WithMetric.equiv _).nonempty
  rw [kahlerMeasure_univ, ← ofReal_riemannianTotalVolume]
  exact ENNReal.ofReal_pos.mpr riemannianTotalVolume_pos

/-- Normalized Monge--Ampère probability measure `MA(ψ) = (∫_X ω_ψ^n / n!)⁻¹ • (ω_ψ^n / n!)` of
a positively curved smooth Hermitian metric `ψ` on a compact complex manifold. -/
def maMeasure [MeasurableSpace X] [CompactSpace X]
    (ψ : SmoothPositiveMetric L) : Measure X :=
  (ψ.kahlerMeasure Set.univ)⁻¹ • ψ.kahlerMeasure

/-- Definitional unfolding of `SmoothPositiveMetric.maMeasure`. -/
theorem maMeasure_def [MeasurableSpace X] [CompactSpace X]
    (ψ : SmoothPositiveMetric L) :
    ψ.maMeasure = (ψ.kahlerMeasure Set.univ)⁻¹ • ψ.kahlerMeasure := rfl

/-- On a nonempty compact manifold, `SmoothPositiveMetric.maMeasure` is a probability measure. -/
theorem isProbabilityMeasure_maMeasure [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [Nonempty X] (ψ : SmoothPositiveMetric L) : IsProbabilityMeasure ψ.maMeasure := by
  have : FiniteDimensional ℝ (Fin n → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin n → ℂ)
  have hfin : ψ.kahlerMeasure Set.univ ≠ ⊤ := by
    rw [kahlerMeasure_univ]
    exact measure_ne_top _ Set.univ
  have hpos := ψ.kahlerMeasure_univ_pos
  refine ⟨?_⟩
  rw [maMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hfin]

/-- A sequence `ψ : ℕ → SmoothPositiveMetric L` **decreases pointwise** to a continuous
plurisubharmonic metric `φ : CPSHMetric L` when each local additive weight decreases monotonically
and converges pointwise to `φ.weight i x`. -/
def DecreasesTo (ψ : ℕ → SmoothPositiveMetric L) (φ : CPSHMetric L) : Prop :=
  ∀ (i : L.ι) (x : L.cover i),
    Antitone (fun k ↦ -(1 / 2 : ℝ) * Real.log ((ψ k).metric.weight i x)) ∧
      Tendsto (fun k ↦ -(1 / 2 : ℝ) * Real.log ((ψ k).metric.weight i x)) atTop
        (nhds (φ.weight i x))

end SmoothPositiveMetric

/-- A smooth path `γ : ℝ → SmoothPositiveMetric L` is an **admissible smooth positive curve**
joining `ψ₀` to `ψ₁` when `γ 0 = ψ₀`, `γ 1 = ψ₁`, and every local additive weight
`t ↦ -(1/2) * log ((γ t).metric.weight i x)` is `C^∞` on `ℝ`. -/
def IsSmoothPositivePath {L : HolomorphicLineBundle (Fin n → ℂ) X}
    (ψ₀ ψ₁ : SmoothPositiveMetric L) (γ : ℝ → SmoothPositiveMetric L) : Prop :=
  γ 0 = ψ₀ ∧ γ 1 = ψ₁ ∧
    ∀ (i : L.ι) (x : L.cover i),
      ContDiff ℝ ∞ (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((γ t).metric.weight i x))

/-- Global velocity `φ̇_γ(t) : X → ℝ` along an admissible smooth path `γ`, defined pointwise on
each `L.cover i` as `deriv (fun s ↦ -(1/2) * log ((γ s).metric.weight i x)) t`. -/
def smoothCurveVelocity {L : HolomorphicLineBundle (Fin n → ℂ) X}
    (γ : ℝ → SmoothPositiveMetric L) (t : ℝ) (x : X) : ℝ :=
  let i := Classical.choose (L.exists_mem_cover x)
  let hi := Classical.choose_spec (L.exists_mem_cover x)
  deriv (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((γ s).metric.weight i ⟨x, hi⟩)) t

/-- Independence of `smoothCurveVelocity` on the choice of trivializing open `L.cover i`. -/
theorem smoothCurveVelocity_eq_deriv {L : HolomorphicLineBundle (Fin n → ℂ) X}
    (γ : ℝ → SmoothPositiveMetric L) (t : ℝ) {i : L.ι} {x : X} (hx : x ∈ L.cover i) :
    smoothCurveVelocity γ t x =
      deriv (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((γ s).metric.weight i ⟨x, hx⟩)) t := by
  let j := Classical.choose (L.exists_mem_cover x)
  let hj := Classical.choose_spec (L.exists_mem_cover x)
  have hfun : (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((γ s).metric.weight j ⟨x, hj⟩)) =
      fun s : ℝ ↦
        -(1 / 2 : ℝ) * Real.log ((γ s).metric.weight i ⟨x, hx⟩) - Real.log ‖L.cocycle i j x‖ := by
    funext s
    exact (ContinuousHermitianMetric.ofHermitianLineMetric (γ s).metric).compat i j x hx hj
  change deriv (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((γ s).metric.weight j ⟨x, hj⟩)) t = _
  rw [hfun, deriv_sub_const]

/-- Normalized `L^p` Finsler length of a smooth curve `γ : ℝ → SmoothPositiveMetric L`:
`∫ t in (0 : ℝ)..1, (∫ x, |φ̇_γ(t)(x)| ^ p ∂(γ t).maMeasure) ^ p⁻¹`. -/
def smoothCurveFinslerLength [MeasurableSpace X] [CompactSpace X]
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (p : ℝ)
    (γ : ℝ → SmoothPositiveMetric L) : ℝ :=
  ∫ t in (0 : ℝ)..1, (∫ x, |smoothCurveVelocity γ t x| ^ p ∂(γ t).maMeasure) ^ p⁻¹

/-- Definitional formula for `smoothCurveFinslerLength`. -/
theorem smoothCurveFinslerLength_def [MeasurableSpace X] [CompactSpace X]
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (p : ℝ) (γ : ℝ → SmoothPositiveMetric L) :
    smoothCurveFinslerLength L p γ =
      ∫ t in (0 : ℝ)..1, (∫ x, |smoothCurveVelocity γ t x| ^ p ∂(γ t).maMeasure) ^ p⁻¹ := rfl

/-- Smooth `L^p` Finsler distance `d_p^∘(ψ₀, ψ₁)` between two positively curved smooth Hermitian
metrics (`sInf` over admissible smooth positive paths when `1 ≤ p` and the path set is nonempty,
guarded by `0` otherwise). -/
def smoothFinslerDist [MeasurableSpace X] [CompactSpace X]
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (p : ℝ)
    (ψ₀ ψ₁ : SmoothPositiveMetric L) : ℝ := by
  classical
  let S : Set ℝ :=
    {l : ℝ | ∃ γ : ℝ → SmoothPositiveMetric L,
      IsSmoothPositivePath ψ₀ ψ₁ γ ∧ l = smoothCurveFinslerLength L p γ}
  exact if 1 ≤ p ∧ S.Nonempty then sInf S else 0

/-- Evaluation of `smoothFinslerDist` when `1 ≤ p` and an admissible smooth positive path exists.
-/
theorem smoothFinslerDist_of_nonempty [MeasurableSpace X] [CompactSpace X]
    {L : HolomorphicLineBundle (Fin n → ℂ) X} {p : ℝ} (hp : 1 ≤ p)
    {ψ₀ ψ₁ : SmoothPositiveMetric L}
    (hne : ({l : ℝ | ∃ γ : ℝ → SmoothPositiveMetric L,
      IsSmoothPositivePath ψ₀ ψ₁ γ ∧ l = smoothCurveFinslerLength L p γ} : Set ℝ).Nonempty) :
    smoothFinslerDist L p ψ₀ ψ₁ =
      sInf {l : ℝ | ∃ γ : ℝ → SmoothPositiveMetric L,
        IsSmoothPositivePath ψ₀ ψ₁ γ ∧ l = smoothCurveFinslerLength L p γ} := by
  classical
  dsimp only [smoothFinslerDist]
  exact ite_eq_left ⟨hp, hne⟩

/-- **Darvas `d_p` distance** on `CPSHMetric L`: for `1 ≤ p`, whenever there exist sequences
`ψ₀, ψ₁ : ℕ → SmoothPositiveMetric L` decreasing pointwise to `φ₀, φ₁` such that
`smoothFinslerDist L p (ψ₀ k) (ψ₁ k)` converges to some limit `l`, evaluate to that limit;
otherwise guarded by `0`. -/
def darvasDist [MeasurableSpace X] [CompactSpace X]
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (p : ℝ) (φ₀ φ₁ : CPSHMetric L) : ℝ := by
  classical
  exact if h : 1 ≤ p ∧
      ∃ (ψ₀ ψ₁ : ℕ → SmoothPositiveMetric L) (l : ℝ),
        SmoothPositiveMetric.DecreasesTo ψ₀ φ₀ ∧
        SmoothPositiveMetric.DecreasesTo ψ₁ φ₁ ∧
          Tendsto (fun k ↦ smoothFinslerDist L p (ψ₀ k) (ψ₁ k)) atTop (nhds l)
  then Classical.choose (Classical.choose_spec (Classical.choose_spec h.2))
  else 0

/-- Specification lemma for `darvasDist`: when `1 ≤ p` and decreasing smooth positive
approximations `(ψ₀, ψ₁)` converge uniquely in `smoothFinslerDist`, `darvasDist` equals that
common limit. -/
theorem darvasDist_eq_of_tendsto_unique [MeasurableSpace X] [CompactSpace X]
    {L : HolomorphicLineBundle (Fin n → ℂ) X} {p : ℝ} (hp : 1 ≤ p)
    {φ₀ φ₁ : CPSHMetric L} {l₀ : ℝ}
    (huniq : ∀ (ψ₀ ψ₁ : ℕ → SmoothPositiveMetric L) (l : ℝ),
      SmoothPositiveMetric.DecreasesTo ψ₀ φ₀ →
      SmoothPositiveMetric.DecreasesTo ψ₁ φ₁ →
        Tendsto (fun k ↦ smoothFinslerDist L p (ψ₀ k) (ψ₁ k)) atTop (nhds l) → l = l₀)
    (hex : ∃ (ψ₀ ψ₁ : ℕ → SmoothPositiveMetric L),
      SmoothPositiveMetric.DecreasesTo ψ₀ φ₀ ∧
      SmoothPositiveMetric.DecreasesTo ψ₁ φ₁ ∧
        Tendsto (fun k ↦ smoothFinslerDist L p (ψ₀ k) (ψ₁ k)) atTop (nhds l₀)) :
    darvasDist L p φ₀ φ₁ = l₀ := by
  classical
  have hcond : 1 ≤ p ∧
      ∃ (ψ₀ ψ₁ : ℕ → SmoothPositiveMetric L) (l : ℝ),
        SmoothPositiveMetric.DecreasesTo ψ₀ φ₀ ∧
        SmoothPositiveMetric.DecreasesTo ψ₁ φ₁ ∧
          Tendsto (fun k ↦ smoothFinslerDist L p (ψ₀ k) (ψ₁ k)) atTop (nhds l) :=
    let ⟨ψ₀, ψ₁, h0, h1, ht⟩ := hex
    ⟨hp, ψ₀, ψ₁, l₀, h0, h1, ht⟩
  dsimp only [darvasDist]
  rw [dite_eq_left hcond]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hcond.2))
  exact huniq _ _ _ hspec.1 hspec.2.1 hspec.2.2

end DarvasAndMabuchi

section MabuchiEnvelope

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Product-chart coordinate lift of a strip family `Φ : ℝ → CPSHMetric L`. -/
def stripChartWeightEReal {L : HolomorphicLineBundle (Fin n → ℂ) X}
    (Φ : ℝ → CPSHMetric L) (i : L.ι) (e : OpenPartialHomeomorph X (Fin n → ℂ))
    (p : (Fin n → ℂ) × ℂ) : EReal :=
  (Φ p.2.re).toContinuousHermitianMetric.chartWeightEReal i e p.1

/-- An **admissible strip subgeodesic** joining `φ₀, φ₁ : CPSHMetric L`: a family
`Φ : ℝ → CPSHMetric L` whose local coordinate lifts `(z, w) ↦ Φ (w.re).weight i (e⁻¹ z)` are
plurisubharmonic on product charts with the open unit strip `{w : ℂ | w.re ∈ Set.Ioo 0 1}`,
bounded above at `0⁺` by `φ₀` and at `1⁻` by `φ₁`. -/
def IsStripSubgeodesic {L : HolomorphicLineBundle (Fin n → ℂ) X}
    (φ₀ φ₁ : CPSHMetric L) (Φ : ℝ → CPSHMetric L) : Prop :=
  (∀ (i : L.ι) (e : OpenPartialHomeomorph X (Fin n → ℂ)),
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e e.source →
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e.symm e.target →
    Complex.IsPlurisubharmonicOn (stripChartWeightEReal Φ i e)
      ((e.target ∩ e.symm ⁻¹' (e.source ∩ (L.cover i : Set X))) ×ˢ
        {w : ℂ | w.re ∈ Set.Ioo (0 : ℝ) 1})) ∧
  (∀ (i : L.ι) (x : L.cover i) (ε : ℝ), 0 < ε →
    ∃ U ∈ 𝓝 x, ∃ δ > 0, ∀ y ∈ U, ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      (Φ s).weight i y ≤ φ₀.weight i x + ε) ∧
  (∀ (i : L.ι) (x : L.cover i) (ε : ℝ), 0 < ε →
    ∃ U ∈ 𝓝 x, ∃ δ > 0, ∀ y ∈ U, ∀ s ∈ Set.Ioo (1 - δ : ℝ) 1,
      (Φ s).weight i y ≤ φ₁.weight i x + ε)

/-- **Mabuchi geodesic envelope** `t ↦ φ_t` joining `φ₀, φ₁ : CPSHMetric L`: returns `φ₀` for
`t ≤ 0`, `φ₁` for `1 ≤ t`, and for `t ∈ (0, 1)` the pointwise supremum over all admissible strip
subgeodesics whenever that pointwise supremum defines a `CPSHMetric L` (guarded by `φ₀` otherwise).
-/
def mabuchiGeodesic (L : HolomorphicLineBundle (Fin n → ℂ) X)
    (φ₀ φ₁ : CPSHMetric L) (t : ℝ) : CPSHMetric L := by
  classical
  exact if t ≤ 0 then φ₀
  else if 1 ≤ t then φ₁
  else
    if h : ∃ ψ : CPSHMetric L, ∀ (i : L.ι) (x : L.cover i),
        ψ.weight i x = sSup ((fun Φ : ℝ → CPSHMetric L ↦ (Φ t).weight i x) ''
          {Φ | IsStripSubgeodesic φ₀ φ₁ Φ})
    then Classical.choose h
    else φ₀

/-- At `t ≤ 0`, `mabuchiGeodesic L φ₀ φ₁ t = φ₀`. -/
@[simp]
theorem mabuchiGeodesic_of_nonpos {L : HolomorphicLineBundle (Fin n → ℂ) X}
    (φ₀ φ₁ : CPSHMetric L) {t : ℝ} (ht : t ≤ 0) :
    mabuchiGeodesic L φ₀ φ₁ t = φ₀ := by
  classical
  dsimp only [mabuchiGeodesic]
  exact ite_eq_left ht

/-- At `1 ≤ t`, `mabuchiGeodesic L φ₀ φ₁ t = φ₁`. -/
@[simp]
theorem mabuchiGeodesic_of_one_le {L : HolomorphicLineBundle (Fin n → ℂ) X}
    (φ₀ φ₁ : CPSHMetric L) {t : ℝ} (ht : 1 ≤ t) :
    mabuchiGeodesic L φ₀ φ₁ t = φ₁ := by
  classical
  have ht0 : ¬ t ≤ 0 := by linarith
  dsimp only [mabuchiGeodesic]
  rw [ite_eq_right ht0, ite_eq_left ht]

/-- Specification lemma for `mabuchiGeodesic` at `t ∈ (0, 1)` when the pointwise supremum envelope
is realized by a `CPSHMetric L`. -/
theorem mabuchiGeodesic_weight_of_exists {L : HolomorphicLineBundle (Fin n → ℂ) X}
    {φ₀ φ₁ : CPSHMetric L} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h : ∃ ψ : CPSHMetric L, ∀ (i : L.ι) (x : L.cover i),
      ψ.weight i x =
        sSup ((fun Φ : ℝ → CPSHMetric L ↦ (Φ t).weight i x) '' {Φ | IsStripSubgeodesic φ₀ φ₁ Φ}))
    (i : L.ι) (x : L.cover i) :
    (mabuchiGeodesic L φ₀ φ₁ t).weight i x =
      sSup ((fun Φ : ℝ → CPSHMetric L ↦ (Φ t).weight i x) ''
        {Φ | IsStripSubgeodesic φ₀ φ₁ Φ}) := by
  classical
  dsimp only [mabuchiGeodesic]
  rw [ite_eq_right (not_le.mpr ht0), ite_eq_right (not_le.mpr ht1), dite_eq_left h]
  exact Classical.choose_spec h i x

end MabuchiEnvelope

/-! ### 4. Zero-Dimensional Exact Model (`PUnit`) and `p < 1` Sharpness Witness -/

section ZeroDimAndSharpness

/-- Zero-dimensional `ChartedSpace (Fin 0 → ℂ)` structure on the one-point type `PUnit`. -/
local instance instChartedSpaceFinZeroPUnit : ChartedSpace (Fin 0 → ℂ) PUnit :=
  ChartedSpace.ofDiscreteTopology

/-- Zero-dimensional complex manifold structure on `PUnit`. -/
local instance instIsManifoldFinZeroPUnit : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ PUnit :=
  IsManifold.of_discreteTopology ∞

/-- Trivializing index `PUnit.unit` of `HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit`. -/
abbrev trivialIdxPUnit : (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).ι :=
  PUnit.unit

private lemma eq_trivialIdxPUnit (i : (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).ι) :
    i = trivialIdxPUnit := by
  cases i; rfl

/-- On any zero-dimensional complex manifold, the zero smooth two-form is Kähler. -/
private lemma isKahler_zero_fin_zero {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin 0 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ X] :
    (0 : SmoothTwoForm 𝓘(ℝ, Fin 0 → ℂ) X).IsKahler (Fin 0 → ℂ) := by
  rw [SmoothTwoForm.isKahler_iff]
  refine ⟨SmoothForm.isClosed_zero, ⟨SmoothTwoForm.invariant_iff.mpr fun _ _ _ ↦ ?_,
    SmoothTwoForm.tames_iff.mpr fun x v hv ↦ ?_⟩⟩
  · simp
  · have : Subsingleton (TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :=
      inferInstanceAs (Subsingleton (Fin 0 → ℂ))
    exact absurd (Subsingleton.elim v 0) hv

/-- On the zero-dimensional one-point complex manifold `PUnit`, the trivial constant-`1` metric
on `HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit` is positively curved. -/
theorem isPositivelyCurved_trivial_punit :
    (HermitianLineMetric.trivial (Fin 0 → ℂ) PUnit).IsPositivelyCurved := by
  rw [HermitianLineMetric.isPositivelyCurved_iff, HermitianLineMetric.chernTwoForm_trivial]
  exact isKahler_zero_fin_zero

/-- On `PUnit`, the trivial holomorphic line bundle is ample. -/
theorem isAmple_trivial_punit :
    (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).IsAmple :=
  ⟨HermitianLineMetric.trivial (Fin 0 → ℂ) PUnit, isPositivelyCurved_trivial_punit⟩

/-- On any `0`-dimensional complex manifold (`n = 0`), every `ContinuousHermitianMetric` is
plurisubharmonic because the model space `Fin 0 → ℂ` is a `Subsingleton`. -/
theorem ContinuousHermitianMetric.isPlurisubharmonic_of_zero {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin 0 → ℂ) X] {L : HolomorphicLineBundle (Fin 0 → ℂ) X}
    (φ : ContinuousHermitianMetric L) :
    φ.IsPlurisubharmonic := by
  intro i e _ _
  by_cases hU : (e.target ∩ e.symm ⁻¹' (e.source ∩ (L.cover i : Set X))).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hU
    have hcov : e.symm z₀ ∈ L.cover i := hz₀.2.2
    let c : ℝ := φ.weight i ⟨e.symm z₀, hcov⟩
    refine (Complex.isPlurisubharmonicOn_coe_const (V := Fin 0 → ℂ) c _).congr fun z _ ↦ ?_
    have hz_eq : z = z₀ := Subsingleton.elim z z₀
    subst hz_eq
    exact (φ.chartWeightEReal_of_mem i e hcov).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hU]
    exact Complex.isPlurisubharmonicOn_empty _

/-- Bijective equivalence between `CPSHMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit)`
and `ℝ` given by evaluating the single local weight at `PUnit.unit`. -/
def cpshMetricTrivialPUnitEquivReal :
    CPSHMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) ≃ ℝ where
  toFun φ := φ.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩
  invFun c :=
    { weight := fun _ ↦ ContinuousMap.const _ c
      compat := fun _ _ _ _ _ ↦ by
        change c = c - Real.log ‖(1 : ℂ)‖
        simp
      isPlurisubharmonic := ContinuousHermitianMetric.isPlurisubharmonic_of_zero _ }
  left_inv φ := CPSHMetric.ext <| funext fun i ↦ by
    obtain rfl := eq_trivialIdxPUnit i
    refine ContinuousMap.ext fun x ↦ ?_
    have hx : x = ⟨PUnit.unit, trivial⟩ := Subtype.ext (Subsingleton.elim x.1 PUnit.unit)
    rw [hx]
    rfl
  right_inv _ := rfl

/-- Evaluation lemma for `cpshMetricTrivialPUnitEquivReal`. -/
@[simp, grind =]
theorem cpshMetricTrivialPUnitEquivReal_apply
    (φ : CPSHMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit)) :
    cpshMetricTrivialPUnitEquivReal φ = φ.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩ := rfl

/-- Inverse evaluation lemma for `cpshMetricTrivialPUnitEquivReal`. -/
@[simp, grind =]
theorem cpshMetricTrivialPUnitEquivReal_symm_weight (c : ℝ)
    (i : (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).ι)
    (x : (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).cover i) :
    (cpshMetricTrivialPUnitEquivReal.symm c).weight i x = c := rfl

private noncomputable def punitSmoothPositiveMetric (c : ℝ) :
    SmoothPositiveMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) :=
  (SmoothPositiveMetric.mk
    (HermitianLineMetric.trivial (Fin 0 → ℂ) PUnit) isPositivelyCurved_trivial_punit).addConst c

private lemma punitSmoothPositiveMetric_weight (c : ℝ)
    (i : (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).ι)
    (x : (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).cover i) :
    (punitSmoothPositiveMetric c).metric.weight i x = Real.exp (-2 * c) := by
  change Real.exp (-2 * c) * (HermitianLineMetric.trivial (Fin 0 → ℂ) PUnit).weight i x =
    Real.exp (-2 * c)
  rw [HermitianLineMetric.trivial_weight, mul_one]

private lemma punit_maMeasure_univ
    (ψ : SmoothPositiveMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit)) :
    ψ.maMeasure Set.univ = 1 :=
  ψ.isProbabilityMeasure_maMeasure.measure_univ

private lemma punit_smoothCurveFinslerLength_ge
    {ψ₀ ψ₁ : SmoothPositiveMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit)}
    {p : ℝ} (hp : 1 ≤ p)
    {γ : ℝ → SmoothPositiveMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit)}
    (hγ : IsSmoothPositivePath ψ₀ ψ₁ γ) :
    |(-(1 / 2 : ℝ) * Real.log (ψ₁.metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩)) -
        (-(1 / 2 : ℝ) * Real.log (ψ₀.metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩))| ≤
      smoothCurveFinslerLength (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) p γ := by
  let g : ℝ → ℝ :=
    fun t ↦ -(1 / 2 : ℝ) * Real.log ((γ t).metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩)
  have hg_smooth : ContDiff ℝ ∞ g := hγ.2.2 trivialIdxPUnit ⟨PUnit.unit, trivial⟩
  have hvel : ∀ t : ℝ,
      (∫ x : PUnit, |smoothCurveVelocity γ t x| ^ p ∂(γ t).maMeasure) ^ p⁻¹ = |deriv g t| := by
    intro t
    have hx_eq : ∀ x : PUnit,
        |smoothCurveVelocity γ t x| ^ p = |deriv g t| ^ p := fun x ↦ by
      have hx' : x = PUnit.unit := Subsingleton.elim x PUnit.unit
      subst hx'
      rw [smoothCurveVelocity_eq_deriv γ t (i := trivialIdxPUnit) (x := PUnit.unit) trivial]
    simp_rw [hx_eq]
    rw [integral_const, smul_eq_mul, Measure.real_def, punit_maMeasure_univ, ENNReal.toReal_one,
      one_mul, Real.rpow_rpow_inv (abs_nonneg _) (by linarith)]
  have hftc : ∫ t in (0 : ℝ)..1, deriv g t = g 1 - g 0 :=
    intervalIntegral.integral_deriv_of_contDiffOn_Icc (hg_smooth.of_le (by simp)).contDiffOn
      zero_le_one
  have hg0 : g 0 =
      -(1 / 2 : ℝ) * Real.log (ψ₀.metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩) := by
    dsimp [g]; rw [hγ.1]
  have hg1 : g 1 =
      -(1 / 2 : ℝ) * Real.log (ψ₁.metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩) := by
    dsimp [g]; rw [hγ.2.1]
  rw [← hg1, ← hg0, ← hftc, smoothCurveFinslerLength_def]
  simp_rw [hvel]
  exact intervalIntegral.abs_integral_le_integral_abs zero_le_one

private lemma punit_smoothFinslerDist_eq
    (ψ₀ ψ₁ : SmoothPositiveMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit))
    {p : ℝ} (hp : 1 ≤ p) :
    smoothFinslerDist (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) p ψ₀ ψ₁ =
      |(-(1 / 2 : ℝ) * Real.log (ψ₀.metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩)) -
        (-(1 / 2 : ℝ) * Real.log (ψ₁.metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩))| := by
  let a : ℝ := -(1 / 2 : ℝ) * Real.log (ψ₀.metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩)
  let b : ℝ := -(1 / 2 : ℝ) * Real.log (ψ₁.metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩)
  let γ_aff : ℝ → SmoothPositiveMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) :=
    fun t ↦ if t = 0 then ψ₀ else if t = 1 then ψ₁ else
      punitSmoothPositiveMetric ((1 - t) * a + t * b)
  have hγ_eq : ∀ t : ℝ,
      -(1 / 2 : ℝ) * Real.log ((γ_aff t).metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩) =
        (1 - t) * a + t * b := fun t ↦ by
    by_cases ht0 : t = 0
    · subst ht0; dsimp only [γ_aff]; rw [ite_eq_left rfl]; ring
    · by_cases ht1 : t = 1
      · subst ht1; dsimp only [γ_aff]; rw [ite_eq_right ht0, ite_eq_left rfl]; ring
      · dsimp only [γ_aff]
        rw [ite_eq_right ht0, ite_eq_right ht1, punitSmoothPositiveMetric_weight, Real.log_exp]
        ring
  have hγ_path : IsSmoothPositivePath ψ₀ ψ₁ γ_aff := by
    refine ⟨by simp [γ_aff], by simp [γ_aff], fun i x ↦ ?_⟩
    obtain rfl := eq_trivialIdxPUnit i
    rw [show x = ⟨PUnit.unit, trivial⟩ from Subtype.ext (Subsingleton.elim x.1 PUnit.unit)]
    simp_rw [hγ_eq]
    exact ((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)
  have hlen_aff :
      smoothCurveFinslerLength (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) p γ_aff =
        |a - b| := by
    have hvel : ∀ t : ℝ,
        (∫ x : PUnit, |smoothCurveVelocity γ_aff t x| ^ p ∂(γ_aff t).maMeasure) ^ p⁻¹ =
          |b - a| := fun t ↦ by
      have hx_eq : ∀ x : PUnit, |smoothCurveVelocity γ_aff t x| ^ p = |b - a| ^ p := fun x ↦ by
        obtain rfl : x = PUnit.unit := Subsingleton.elim x PUnit.unit
        rw [smoothCurveVelocity_eq_deriv γ_aff t (i := trivialIdxPUnit) (x := PUnit.unit) trivial]
        simp_rw [hγ_eq]
        have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (((0 - 1) * a) + (1 * b)) t :=
            (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul_const a).add
              ((hasDerivAt_id t).mul_const b)
          convert h1 using 1; ring
        rw [hd.deriv]
      simp_rw [hx_eq, integral_const, smul_eq_mul, Measure.real_def, punit_maMeasure_univ,
        ENNReal.toReal_one, one_mul, Real.rpow_rpow_inv (abs_nonneg _) (by linarith)]
    rw [smoothCurveFinslerLength_def]
    simp_rw [hvel, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, abs_sub_comm]
  let S : Set ℝ :=
    {l : ℝ | ∃ γ : ℝ → SmoothPositiveMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit),
      IsSmoothPositivePath ψ₀ ψ₁ γ ∧
        l = smoothCurveFinslerLength (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) p γ}
  have hS_ne : S.Nonempty := ⟨_, ⟨γ_aff, hγ_path, rfl⟩⟩
  rw [smoothFinslerDist_of_nonempty hp hS_ne]
  refine le_antisymm (csInf_le ⟨|a - b|, ?_⟩ ⟨γ_aff, hγ_path, hlen_aff.symm⟩)
    (le_csInf hS_ne ?_)
  · rintro l ⟨γ, hγ, rfl⟩
    rw [abs_sub_comm]
    exact punit_smoothCurveFinslerLength_ge hp hγ
  · rintro l ⟨γ, hγ, rfl⟩
    rw [abs_sub_comm]
    exact punit_smoothCurveFinslerLength_ge hp hγ

/-- **Exact Darvas distance on the zero-dimensional point model**: for `X = PUnit`,
`L = HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit`, and `1 ≤ p`,
`darvasDist L p φ₀ φ₁ = |cpshMetricTrivialPUnitEquivReal φ₀ - cpshMetricTrivialPUnitEquivReal φ₁|`.
-/
theorem darvasDist_trivial_punit
    {p : ℝ} (hp : 1 ≤ p)
    (φ₀ φ₁ : CPSHMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit)) :
    darvasDist (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) p φ₀ φ₁ =
      |cpshMetricTrivialPUnitEquivReal φ₀ - cpshMetricTrivialPUnitEquivReal φ₁| := by
  let L := HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit
  let c₀ : ℝ := cpshMetricTrivialPUnitEquivReal φ₀
  let c₁ : ℝ := cpshMetricTrivialPUnitEquivReal φ₁
  refine darvasDist_eq_of_tendsto_unique hp ?_ ?_
  · intro ψ₀ ψ₁ l h0 h1 ht
    have ht_eval : Tendsto
        (fun k ↦
          |(-(1 / 2 : ℝ) *
              Real.log ((ψ₀ k).metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩)) -
            (-(1 / 2 : ℝ) *
              Real.log ((ψ₁ k).metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩))|)
        atTop (nhds |c₀ - c₁|) :=
      ((h0 trivialIdxPUnit ⟨PUnit.unit, trivial⟩).2.sub
        (h1 trivialIdxPUnit ⟨PUnit.unit, trivial⟩).2).abs
    have hdist_eq : (fun k ↦ smoothFinslerDist L p (ψ₀ k) (ψ₁ k)) =
        fun k ↦
          |(-(1 / 2 : ℝ) *
              Real.log ((ψ₀ k).metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩)) -
            (-(1 / 2 : ℝ) *
              Real.log ((ψ₁ k).metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩))| :=
      funext fun k ↦ punit_smoothFinslerDist_eq (ψ₀ k) (ψ₁ k) hp
    rw [hdist_eq] at ht
    exact tendsto_nhds_unique ht ht_eval
  · refine ⟨fun _ ↦ punitSmoothPositiveMetric c₀, fun _ ↦ punitSmoothPositiveMetric c₁,
      fun i x ↦ ⟨fun _ _ _ ↦ le_rfl, ?_⟩, fun i x ↦ ⟨fun _ _ _ ↦ le_rfl, ?_⟩, ?_⟩
    · obtain rfl := eq_trivialIdxPUnit i
      have hx : x = ⟨PUnit.unit, trivial⟩ := Subtype.ext (Subsingleton.elim x.1 PUnit.unit)
      rw [hx]
      have hfn : (fun _ : ℕ ↦ -(1 / 2 : ℝ) * Real.log
          ((punitSmoothPositiveMetric c₀).metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩)) =
          fun _ ↦ φ₀.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩ := funext fun _ ↦ by
        rw [punitSmoothPositiveMetric_weight, Real.log_exp]
        change -(1 / 2 : ℝ) * (-2 * φ₀.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩) = _
        ring
      rw [hfn]
      exact tendsto_const_nhds
    · obtain rfl := eq_trivialIdxPUnit i
      have hx : x = ⟨PUnit.unit, trivial⟩ := Subtype.ext (Subsingleton.elim x.1 PUnit.unit)
      rw [hx]
      have hfn : (fun _ : ℕ ↦ -(1 / 2 : ℝ) * Real.log
          ((punitSmoothPositiveMetric c₁).metric.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩)) =
          fun _ ↦ φ₁.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩ := funext fun _ ↦ by
        rw [punitSmoothPositiveMetric_weight, Real.log_exp]
        change -(1 / 2 : ℝ) * (-2 * φ₁.weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩) = _
        ring
      rw [hfn]
      exact tendsto_const_nhds
    · have hconst : (fun _ : ℕ ↦
          smoothFinslerDist L p (punitSmoothPositiveMetric c₀) (punitSmoothPositiveMetric c₁)) =
          fun _ ↦ |c₀ - c₁| := funext fun _ ↦ by
        rw [punit_smoothFinslerDist_eq _ _ hp, punitSmoothPositiveMetric_weight,
          punitSmoothPositiveMetric_weight, Real.log_exp, Real.log_exp]
        congr 1; ring
      rw [hconst]
      exact tendsto_const_nhds

private lemma isPlurisubharmonicOn_affine_re (α β : ℝ) :
    Complex.IsPlurisubharmonicOn (fun w : ℂ ↦ ((α + β * w.re : ℝ) : EReal)) Set.univ := by
  have hcont : ContinuousOn (fun w : ℂ ↦ α + β * w.re) Set.univ :=
    (continuous_const.add (continuous_const.mul Complex.continuous_re)).continuousOn
  rw [Complex.isPlurisubharmonicOn_coe_iff hcont]
  intro w _ v _
  have havg : Real.circleAverage (fun ζ : ℂ ↦ α + β * (w + ζ • v).re) 0 1 = α + β * w.re := by
    rw [Real.circleAverage_def]
    have hper : (fun θ : ℝ ↦ α + β * (w + circleMap 0 1 θ • v).re) =
        fun θ : ℝ ↦ (α + β * w.re) + ((β * v.re) * Real.cos θ + (-β * v.im) * Real.sin θ) := by
      funext θ
      simp [circleMap, smul_eq_mul, Complex.exp_mul_I, Complex.mul_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      ring
    have hint_cos : IntervalIntegrable (fun θ : ℝ ↦ (β * v.re) * Real.cos θ) volume
        0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi)
    have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ (-β * v.im) * Real.sin θ) volume
        0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 (2 * Real.pi)
    rw [hper, intervalIntegral.integral_add intervalIntegrable_const (hint_cos.add hint_sin),
      intervalIntegral.integral_add hint_cos hint_sin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin, intervalIntegral.integral_const]
    simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero, sub_self,
      mul_zero, add_zero, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  exact havg.ge

private lemma strip_psh_le_affine_on_Icc {g : ℝ → ℝ}
    (hg_psh : Complex.IsPlurisubharmonicOn (fun w : ℂ ↦ (g w.re : EReal))
      {w : ℂ | w.re ∈ Set.Ioo (0 : ℝ) 1})
    {a b A B : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hga : g a ≤ A) (hgb : g b ≤ B) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    g t ≤ ((b - t) / (b - a)) * A + ((t - a) / (b - a)) * B := by
  let lin : ℝ → ℝ := fun s ↦ ((b - s) / (b - a)) * A + ((s - a) / (b - a)) * B
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlin_eq : ∀ s : ℝ, -lin s =
      (-(b * A - a * B) / (b - a)) + ((A - B) / (b - a)) * s := fun s ↦ by
    dsimp only [lin]
    field_simp [hba.ne']
    ring
  have hneg_lin_psh : Complex.IsPlurisubharmonicOn (fun w : ℂ ↦ ((-lin w.re : ℝ) : EReal))
      Set.univ := by
    have h1 := isPlurisubharmonicOn_affine_re (-(b * A - a * B) / (b - a)) ((A - B) / (b - a))
    refine h1.congr fun w _ ↦ ?_
    dsimp only
    rw [← hlin_eq w.re]
  let F : ℂ → EReal := fun w ↦ ((g w.re - lin w.re : ℝ) : EReal)
  have hF_psh : Complex.IsPlurisubharmonicOn F {w : ℂ | w.re ∈ Set.Ioo (0 : ℝ) 1} := by
    refine (hg_psh.add (hneg_lin_psh.mono (Set.subset_univ _))).congr fun w _ ↦ ?_
    rw [Pi.add_apply, ← EReal.coe_add]
    dsimp only [F]
    rw [sub_eq_add_neg]
  let h : ℝ → ℝ := fun s ↦ g s - lin s
  have hh_a : h a ≤ 0 := by
    dsimp [h, lin]; rw [div_self hba.ne', sub_self, zero_div, one_mul, zero_mul, add_zero]; linarith
  have hh_b : h b ≤ 0 := by
    dsimp [h, lin]; rw [sub_self, zero_div, zero_mul, div_self hba.ne', one_mul, zero_add]; linarith
  have hh_usc : UpperSemicontinuousOn (fun s : ℝ ↦ (h s : EReal)) (Set.Icc a b) := by
    refine hF_psh.upperSemicontinuousOn.comp Complex.continuous_ofReal.continuousOn fun s hs ↦ ?_
    change (s : ℂ).re ∈ Set.Ioo 0 1; rw [Complex.ofReal_re]
    exact ⟨ha0.trans_le hs.1, hs.2.trans_lt hb1⟩
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := hh_usc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) isCompact_Icc
  have hmax_le : ∀ s ∈ Set.Icc a b, h s ≤ h s₀ := fun s hs ↦
    EReal.coe_le_coe_iff.mp (isMaxOn_iff.mp hs₀_max s hs)
  have hs₀_nonpos : h s₀ ≤ 0 := by
    rcases hs₀_mem.1.eq_or_lt with rfl | hs₀_gt
    · exact hh_a
    rcases hs₀_mem.2.eq_or_lt with rfl | hs₀_lt
    · exact hh_b
    let Sab : Set ℂ := {w : ℂ | w.re ∈ Set.Ioo a b}
    have hSab_open : IsOpen Sab := isOpen_Ioo.preimage Complex.continuous_re
    have hSab_conn : IsConnected Sab := by
      have himg : Sab = (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
          (Set.Ioo a b ×ˢ (Set.univ : Set ℝ)) := by
        ext w; refine ⟨fun hw ↦ ⟨(w.re, w.im), ⟨hw, trivial⟩, Complex.re_add_im w⟩, ?_⟩
        rintro ⟨⟨x, y⟩, ⟨hx, -⟩, rfl⟩; change ((x : ℂ) + (y : ℂ) * Complex.I).re ∈ Set.Ioo a b
        simpa using hx
      rw [himg]
      exact (isConnected_Ioo hab).prod isConnected_univ |>.image _
        ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    have hF_Sab : Complex.IsPlurisubharmonicOn F Sab :=
      hF_psh.mono fun _ hw ↦ ⟨ha0.trans hw.1, hw.2.trans hb1⟩
    have hs₀_Sab : (s₀ : ℂ) ∈ Sab := by
      change (s₀ : ℂ).re ∈ Set.Ioo a b; rw [Complex.ofReal_re]; exact ⟨hs₀_gt, hs₀_lt⟩
    have hF_max : ∀ w ∈ Sab, F w ≤ F (s₀ : ℂ) := fun w hw ↦ by
      change ((g w.re - lin w.re : ℝ) : EReal) ≤ ((g (s₀ : ℂ).re - lin (s₀ : ℂ).re : ℝ) : EReal)
      rw [Complex.ofReal_re, EReal.coe_le_coe_iff]; exact hmax_le w.re ⟨hw.1.le, hw.2.le⟩
    have hconst := hF_Sab.eq_of_le_of_isConnected hSab_open hSab_conn hs₀_Sab hF_max
    by_contra! hpos
    have ha_usc := hh_usc a ⟨le_rfl, hab.le⟩ ((h s₀ / 2 : ℝ) : EReal)
      (EReal.coe_lt_coe_iff.mpr (by linarith))
    have h_filter : ∀ᶠ s in 𝓝[Set.Ioo a b] a, (h s : EReal) < ((h s₀ / 2 : ℝ) : EReal) :=
      nhdsWithin_mono a Set.Ioo_subset_Icc_self ha_usc
    have : NeBot (𝓝[Set.Ioo a b] a) := left_nhdsWithin_Ioo_neBot hab
    obtain ⟨s₁, hs₁_lt, hs₁_mem⟩ := (h_filter.and self_mem_nhdsWithin).exists
    have hs₁_eq := hconst (s₁ : ℂ) (by change (s₁ : ℂ).re ∈ Set.Ioo a b; rwa [Complex.ofReal_re])
    change ((g (s₁ : ℂ).re - lin (s₁ : ℂ).re : ℝ) : EReal) =
      ((g (s₀ : ℂ).re - lin (s₀ : ℂ).re : ℝ) : EReal) at hs₁_eq
    rw [Complex.ofReal_re, Complex.ofReal_re, EReal.coe_eq_coe_iff] at hs₁_eq
    linarith [EReal.coe_lt_coe_iff.mp hs₁_lt, show g s₁ - lin s₁ = h s₁ from rfl,
      show g s₀ - lin s₀ = h s₀ from rfl]
  have ht_le : h t ≤ 0 := (hmax_le t ht).trans hs₀_nonpos
  dsimp [h, lin] at ht_le
  linarith

/-- **Exact Mabuchi geodesic on the zero-dimensional point model**: for `X = PUnit`,
`L = HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit`, and `t ∈ [0, 1]`,
`cpshMetricTrivialPUnitEquivReal (mabuchiGeodesic L φ₀ φ₁ t) = (1 - t) * c₀ + t * c₁`. -/
theorem mabuchiGeodesic_trivial_punit
    (φ₀ φ₁ : CPSHMetric (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cpshMetricTrivialPUnitEquivReal
        (mabuchiGeodesic (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) φ₀ φ₁ t) =
      (1 - t) * cpshMetricTrivialPUnitEquivReal φ₀ + t * cpshMetricTrivialPUnitEquivReal φ₁ := by
  let L := HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit
  set c₀ : ℝ := cpshMetricTrivialPUnitEquivReal φ₀
  set c₁ : ℝ := cpshMetricTrivialPUnitEquivReal φ₁
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [mabuchiGeodesic_of_nonpos φ₀ φ₁ le_rfl]; ring
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [mabuchiGeodesic_of_one_le φ₀ φ₁ le_rfl]; ring
  have haff_sub : IsStripSubgeodesic φ₀ φ₁
      (fun s ↦ cpshMetricTrivialPUnitEquivReal.symm ((1 - s) * c₀ + s * c₁)) := by
    refine ⟨fun i e _ _ ↦ ?_, fun i x ε hε ↦ ?_, fun i x ε hε ↦ ?_⟩
    · have hfn : stripChartWeightEReal
          (fun s ↦ cpshMetricTrivialPUnitEquivReal.symm ((1 - s) * c₀ + s * c₁)) i e =
          fun p : (Fin 0 → ℂ) × ℂ ↦
            ((c₀ + (c₁ - c₀) * (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ℂ p).re : ℝ) : EReal) := by
        funext p
        obtain rfl := eq_trivialIdxPUnit i
        have hcov : e.symm p.1 ∈ L.cover trivialIdxPUnit := trivial
        rw [stripChartWeightEReal, ContinuousHermitianMetric.chartWeightEReal_of_mem _ _ _ hcov,
          cpshMetricTrivialPUnitEquivReal_symm_weight, ContinuousLinearMap.coe_snd']
        congr 1; ring
      rw [hfn]
      exact ((isPlurisubharmonicOn_affine_re c₀ (c₁ - c₀)).comp_continuousLinearMap
        (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ℂ)).mono (Set.subset_univ _)
    · refine ⟨Set.univ, Filter.univ_mem, ε / (|c₁ - c₀| + 1), by positivity, fun y _ s hs ↦ ?_⟩
      obtain rfl := eq_trivialIdxPUnit i
      have hx : x = ⟨PUnit.unit, trivial⟩ := Subtype.ext (Subsingleton.elim x.1 PUnit.unit)
      rw [hx, cpshMetricTrivialPUnitEquivReal_symm_weight]
      have hs_abs : s * (c₁ - c₀) ≤ ε := calc
        s * (c₁ - c₀) ≤ s * |c₁ - c₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hs.1.le
        _ ≤ (ε / (|c₁ - c₀| + 1)) * |c₁ - c₀| :=
          mul_le_mul_of_nonneg_right hs.2.le (abs_nonneg _)
        _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (c₁ - c₀)]
      change (1 - s) * c₀ + s * c₁ ≤ c₀ + ε
      linarith
    · refine ⟨Set.univ, Filter.univ_mem, ε / (|c₀ - c₁| + 1), by positivity, fun y _ s hs ↦ ?_⟩
      obtain rfl := eq_trivialIdxPUnit i
      have hx : x = ⟨PUnit.unit, trivial⟩ := Subtype.ext (Subsingleton.elim x.1 PUnit.unit)
      rw [hx, cpshMetricTrivialPUnitEquivReal_symm_weight]
      have h1s : 1 - s < ε / (|c₀ - c₁| + 1) := by linarith [hs.1]
      have h1s_pos : 0 < 1 - s := by linarith [hs.2]
      have hs_abs : (1 - s) * (c₀ - c₁) ≤ ε := calc
        (1 - s) * (c₀ - c₁) ≤ (1 - s) * |c₀ - c₁| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h1s_pos.le
        _ ≤ (ε / (|c₀ - c₁| + 1)) * |c₀ - c₁| :=
          mul_le_mul_of_nonneg_right h1s.le (abs_nonneg _)
        _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (c₀ - c₁)]
      change (1 - s) * c₀ + s * c₁ ≤ c₁ + ε
      linarith
  have hsub_le : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ Φ : ℝ → CPSHMetric L, IsStripSubgeodesic φ₀ φ₁ Φ →
      cpshMetricTrivialPUnitEquivReal (Φ s) ≤ (1 - s) * c₀ + s * c₁ := by
    intro s hs Φ hΦ
    let g : ℝ → ℝ := fun u ↦ cpshMetricTrivialPUnitEquivReal (Φ u)
    let pt : PUnit.{1} := PUnit.unit
    have hpsh_prod := hΦ.1 trivialIdxPUnit (chartAt (Fin 0 → ℂ) pt)
      contMDiffOn_chart contMDiffOn_chart_symm
    let incl : ℂ →L[ℂ] (Fin 0 → ℂ) × ℂ := ContinuousLinearMap.inr ℂ (Fin 0 → ℂ) ℂ
    have hpsh_S : Complex.IsPlurisubharmonicOn (fun w : ℂ ↦ (g w.re : EReal))
        {w : ℂ | w.re ∈ Set.Ioo (0 : ℝ) 1} := by
      have hcomp := hpsh_prod.comp_continuousLinearMap incl
      have hset : incl ⁻¹' (((chartAt (Fin 0 → ℂ) pt).target ∩
          (chartAt (Fin 0 → ℂ) pt).symm ⁻¹'
            ((chartAt (Fin 0 → ℂ) pt).source ∩ (L.cover trivialIdxPUnit : Set PUnit.{1}))) ×ˢ
          {w : ℂ | w.re ∈ Set.Ioo (0 : ℝ) 1}) = {w : ℂ | w.re ∈ Set.Ioo (0 : ℝ) 1} := by
        ext w
        refine ⟨fun hw ↦ hw.2, fun hw ↦ ⟨⟨?_, ?_, trivial⟩, hw⟩⟩
        · rw [Subsingleton.elim (incl w).1 (chartAt (Fin 0 → ℂ) pt pt)]
          exact mem_chart_target (Fin 0 → ℂ) pt
        · rw [Subsingleton.elim ((chartAt (Fin 0 → ℂ) pt).symm (incl w).1) pt]
          exact mem_chart_source (Fin 0 → ℂ) pt
      rw [hset] at hcomp
      refine hcomp.congr fun w _ ↦ ?_
      have hcov : (chartAt (Fin 0 → ℂ) pt).symm (incl w).1 ∈ L.cover trivialIdxPUnit :=
        trivial
      dsimp only
      rw [stripChartWeightEReal,
        ContinuousHermitianMetric.chartWeightEReal_of_mem _ _ _ hcov]
      have hpt : (⟨(chartAt (Fin 0 → ℂ) pt).symm (incl w).1, hcov⟩ :
          L.cover trivialIdxPUnit) = ⟨pt, trivial⟩ :=
        Subtype.ext (Subsingleton.elim _ pt)
      have hw_re : (incl w).2.re = w.re := rfl
      rw [hpt, hw_re]
      rfl
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let M : ℝ := |c₀| + |c₁| + ε + 1
    let η : ℝ := min (min (s / 2) ((1 - s) / 2)) (ε / (8 * M))
    have hM_pos : 0 < M := by positivity
    have hη_pos : 0 < η := lt_min (lt_min (half_pos hs.1) (half_pos (sub_pos.mpr hs.2)))
      (div_pos hε (by positivity))
    obtain ⟨U₀, hU₀, δ₀, hδ₀, hbd₀⟩ :=
      hΦ.2.1 trivialIdxPUnit ⟨PUnit.unit, trivial⟩ (ε / 2) (half_pos hε)
    obtain ⟨U₁, hU₁, δ₁, hδ₁, hbd₁⟩ :=
      hΦ.2.2 trivialIdxPUnit ⟨PUnit.unit, trivial⟩ (ε / 2) (half_pos hε)
    let a : ℝ := min (η / 2) (δ₀ / 2)
    let b : ℝ := max (1 - η / 2) (1 - δ₁ / 2)
    have ha_pos : 0 < a := lt_min (half_pos hη_pos) (half_pos hδ₀)
    have ha_η : a < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
    have ha_s : a < s := by
      have h1 : η ≤ s / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hs.1]
    have hb_lt1 : b < 1 := max_lt (by linarith) (by linarith)
    have hb_η : 1 - η < b := (by linarith : 1 - η < 1 - η / 2).trans_le (le_max_left _ _)
    have hs_b : s < b := by
      have h1 : η ≤ (1 - s) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hs.2]
    have hab : a < b := ha_s.trans hs_b
    have hga : g a ≤ c₀ + ε / 2 :=
      hbd₀ _ (mem_of_mem_nhds hU₀) a ⟨ha_pos, (min_le_right _ _).trans_lt (half_lt_self hδ₀)⟩
    have hgb : g b ≤ c₁ + ε / 2 :=
      hbd₁ _ (mem_of_mem_nhds hU₁) b
        ⟨(by linarith : 1 - δ₁ < 1 - δ₁ / 2).trans_le (le_max_right _ _), hb_lt1⟩
    have hgs := strip_psh_le_affine_on_Icc hpsh_S ha_pos hab hb_lt1 hga hgb ⟨ha_s.le, hs_b.le⟩
    have hba_gt : 1 / 2 < b - a := by
      have h1 : η ≤ s / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : η ≤ (1 - s) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hdiff_coeff : |((s - a) / (b - a)) - s| ≤ 4 * η := by
      have hrew : (s - a) / (b - a) - s = (s * (1 - b) - a * (1 - s)) / (b - a) := by
        field_simp [(sub_pos.mpr hab).ne']; ring
      rw [hrew, abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)]
      have hnum : |s * (1 - b) - a * (1 - s)| ≤ 2 * η := by
        have h_one_b : 0 < 1 - b := sub_pos.mpr hb_lt1
        have h_one_b_le : 1 - b < η := by linarith [hb_η]
        have h_s1 : 0 < 1 - s := sub_pos.mpr hs.2
        have h_s1_le : 1 - s ≤ 1 := by linarith [hs.1]
        calc |s * (1 - b) - a * (1 - s)|
            ≤ |s * (1 - b)| + |a * (1 - s)| := abs_sub _ _
          _ = s * (1 - b) + a * (1 - s) := by
              rw [abs_of_pos (mul_pos hs.1 h_one_b), abs_of_pos (mul_pos ha_pos h_s1)]
          _ ≤ 1 * η + η * 1 := add_le_add
              (mul_le_mul hs.2.le h_one_b_le.le h_one_b.le zero_le_one)
              (mul_le_mul ha_η.le h_s1_le h_s1.le hη_pos.le)
          _ = 2 * η := by ring
      nlinarith
    have hsum1 : (b - s) / (b - a) = 1 - (s - a) / (b - a) := by
      field_simp [(sub_pos.mpr hab).ne']; ring
    rw [hsum1] at hgs
    have hlin_err : (1 - (s - a) / (b - a)) * (c₀ + ε / 2) + ((s - a) / (b - a)) * (c₁ + ε / 2) -
        ((1 - s) * c₀ + s * c₁ + ε / 2) = (((s - a) / (b - a)) - s) * (c₁ - c₀) := by ring
    have herr_le : (((s - a) / (b - a)) - s) * (c₁ - c₀) ≤ ε / 2 := calc
      (((s - a) / (b - a)) - s) * (c₁ - c₀)
          ≤ |((s - a) / (b - a)) - s| * |c₁ - c₀| := by
            simpa only [abs_mul] using le_abs_self ((((s - a) / (b - a)) - s) * (c₁ - c₀))
        _ ≤ (4 * η) * M := mul_le_mul hdiff_coeff
            (by dsimp [M]; linarith [abs_sub c₁ c₀]) (abs_nonneg _) (by positivity)
        _ ≤ (4 * (ε / (8 * M))) * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
              hM_pos.le
        _ = ε / 2 := by field_simp [hM_pos.ne']; ring
    change g s ≤ (1 - s) * c₀ + s * c₁ + ε
    linarith
  have hsup_eq : ∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 →
      sSup ((fun Φ : ℝ → CPSHMetric L ↦ (Φ s).weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩) ''
        {Φ | IsStripSubgeodesic φ₀ φ₁ Φ}) = (1 - s) * c₀ + s * c₁ := by
    intro s hs
    let S_val := (fun Φ : ℝ → CPSHMetric L ↦ (Φ s).weight trivialIdxPUnit ⟨PUnit.unit, trivial⟩) ''
      {Φ | IsStripSubgeodesic φ₀ φ₁ Φ}
    have hmem : (1 - s) * c₀ + s * c₁ ∈ S_val :=
      ⟨_, haff_sub, cpshMetricTrivialPUnitEquivReal_symm_weight _ _ _⟩
    have hbdd : BddAbove S_val := ⟨(1 - s) * c₀ + s * c₁, by
      rintro _ ⟨Φ, hΦ, rfl⟩
      exact hsub_le s hs Φ hΦ⟩
    refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup hbdd hmem)
    rintro _ ⟨Φ, hΦ, rfl⟩
    exact hsub_le s hs Φ hΦ
  have hex : ∃ ψ : CPSHMetric L, ∀ (i : L.ι) (x : L.cover i),
      ψ.weight i x =
        sSup ((fun Φ : ℝ → CPSHMetric L ↦ (Φ t).weight i x) ''
          {Φ | IsStripSubgeodesic φ₀ φ₁ Φ}) := by
    refine ⟨cpshMetricTrivialPUnitEquivReal.symm ((1 - t) * c₀ + t * c₁), fun i x ↦ ?_⟩
    obtain rfl : i = trivialIdxPUnit := eq_trivialIdxPUnit i
    have hx : x = ⟨PUnit.unit, trivial⟩ := Subtype.ext (Subsingleton.elim x.1 PUnit.unit)
    rw [hx, cpshMetricTrivialPUnitEquivReal_symm_weight, hsup_eq t ⟨ht0, ht1⟩]
  rw [cpshMetricTrivialPUnitEquivReal_apply, mabuchiGeodesic_weight_of_exists ht0 ht1 hex,
    hsup_eq t ⟨ht0, ht1⟩]

/-- **Sharpness of `p ≥ 1` for the triangle inequality**: for every `0 < p < 1`, the normalized
two-point `L^p` functional `a ↦ ((|a 0| ^ p + |a 1| ^ p) / 2) ^ p⁻¹` violates the triangle
inequality on `(![1, 0], ![0, 1])`. -/
theorem exists_rpow_norm_triangle_counterexample_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ u v : Fin 2 → ℝ,
      (((|(u + v) 0| ^ p + |(u + v) 1| ^ p) / 2) ^ p⁻¹) >
        (((|u 0| ^ p + |u 1| ^ p) / 2) ^ p⁻¹) +
          (((|v 0| ^ p + |v 1| ^ p) / 2) ^ p⁻¹) := by
  refine ⟨![1, 0], ![0, 1], ?_⟩
  have h0p : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp0.ne'
  have h1p : (1 : ℝ) ^ p = 1 := Real.one_rpow p
  have hsum : (![(1 : ℝ), 0] + ![0, 1] : Fin 2 → ℝ) = ![1, 1] := by
    ext i; fin_cases i <;> simp
  rw [hsum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, abs_zero, h0p, h1p]
  have h2_inv : (1 / 2 : ℝ) ^ p⁻¹ < (1 / 2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      ((one_lt_inv₀ hp0).mpr hp1)
  rw [Real.rpow_one] at h2_inv
  have hlhs : (((1 + 1 : ℝ) / 2) ^ p⁻¹) = 1 := by norm_num
  have hrhs_eq : (((1 + 0 : ℝ) / 2) ^ p⁻¹) = (1 / 2 : ℝ) ^ p⁻¹ := by norm_num
  have hother : (((0 + 1 : ℝ) / 2) ^ p⁻¹) = (1 / 2 : ℝ) ^ p⁻¹ := by norm_num
  rw [hlhs, hrhs_eq, hother]
  linarith

end ZeroDimAndSharpness

end AlgebraicGeometry.Kollar

end
