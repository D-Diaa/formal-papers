/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Escobar.ConformalPair
public import TauCeti.Analysis.Sobolev.Trace.Extension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Plain Sobolev Trace Quotient, Mean-Zero Gauge, and Half-Space Trace Functional

This module develops the homogeneous plain Sobolev boundary trace quotient `T_M(u)` on the
mean-zero subspace `H¹_#(M)` of a compact Riemannian manifold with smooth boundary `(M, g)` of
ambient dimension `d = n + 1 ≥ 3`, the algebraic deficit comparison between squared and critical
powers, the Euclidean half-space plain trace quotient on `ℝ^{n+1}_+`, and a constructive
non-vacuity witness on `FlatClosedBall n`.

## Main results

* Plain trace exponent: `PaperLib.Escobar.plainTraceExp`, `PaperLib.Escobar.two_mul_plainTraceExp`,
  `PaperLib.Escobar.one_lt_plainTraceExp`, `PaperLib.Escobar.plainTraceExp_pos`.
* Mean-zero Sobolev subspace and projection: `PaperLib.Escobar.meanZeroSubmodule`,
  `PaperLib.Escobar.mem_meanZeroSubmodule_iff`, `PaperLib.Escobar.isClosed_meanZeroSubmodule`,
  `PaperLib.Escobar.ofSmooth_mem_meanZeroSubmodule_iff`, `PaperLib.Escobar.meanZeroProj`,
  `PaperLib.Escobar.meanZeroProj_mem_meanZeroSubmodule`,
  `PaperLib.Escobar.dirichletForm_meanZeroProj`.
* Plain trace quotient and sharp constant: `PaperLib.Escobar.plainTraceQuotient`,
  `PaperLib.Escobar.plainTraceQuotient_nonneg`, `PaperLib.Escobar.plainTraceQuotient_smul`,
  `PaperLib.Escobar.plainTraceSharpConstant`.
* Deficit power comparison: `PaperLib.Escobar.squared_vs_critical_power_deficit`.
* Half-space trace quotient: `PaperLib.Escobar.halfSpaceOpen`,
  `PaperLib.Escobar.halfSpaceTraceQuotient`, `PaperLib.Escobar.halfSpaceTraceQuotient_nonneg`,
  `PaperLib.Escobar.halfSpaceTraceQuotient_smul`.
* Constructive witness on `FlatClosedBall n` (`n ≥ 2`): `PaperLib.Escobar.flatClosedBallCoordZero`,
  `PaperLib.Escobar.flatClosedBallMeanZeroWitness`,
  `PaperLib.Escobar.flatClosedBallMeanZeroWitness_mem_meanZeroSubmodule`,
  `PaperLib.Escobar.dirichletForm_flatClosedBallMeanZeroWitness`,
  `PaperLib.Escobar.plainTraceQuotient_flatClosedBallMeanZeroWitness_pos`.
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace PaperLib.Escobar

/-! ### Plain Trace Exponent and Algebraic Deficit Lemma -/

section PlainExponent

/-- The plain trace denominator exponent `α = 2^*_∂ / 2 = (d - 1) / (d - 2)`. -/
def plainTraceExp (d : ℕ) : ℝ := ((d : ℝ) - 1) / ((d : ℝ) - 2)

theorem plainTraceExp_def (d : ℕ) :
    plainTraceExp d = ((d : ℝ) - 1) / ((d : ℝ) - 2) := by rfl

theorem two_mul_plainTraceExp (d : ℕ) : 2 * plainTraceExp d = traceCritExp d := by
  rw [plainTraceExp_def, traceCritExp_def]; ring

theorem plainTraceExp_pos {d : ℕ} (hd : 2 < d) : 0 < plainTraceExp d := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [plainTraceExp_def]; exact div_pos (by linarith) (by linarith)

theorem one_lt_plainTraceExp {d : ℕ} (hd : 2 < d) : 1 < plainTraceExp d := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [plainTraceExp_def, one_lt_div (by linarith)]; linarith

/-- **Squared vs. critical power deficit comparison**: for `q ≥ 2`, `C_tr > 0`, `K = C_tr⁻¹`, and
`0 ≤ b` with `K² b² ≤ 1`, one has `C_tr^q (1 - K² b²) ≤ C_tr^q - b^q`. -/
theorem squared_vs_critical_power_deficit {q C_tr b : ℝ} (hq : 2 ≤ q) (hC : 0 < C_tr)
    (hb : 0 ≤ b) (hKb : C_tr⁻¹ ^ 2 * b ^ 2 ≤ 1) :
    C_tr ^ q * (1 - C_tr⁻¹ ^ 2 * b ^ 2) ≤ C_tr ^ q - b ^ q := by
  set t : ℝ := C_tr⁻¹ * b
  have ht0 : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hC.le) hb
  have ht2 : t ^ 2 ≤ 1 := by simpa [t, mul_pow] using hKb
  have ht1 : t ≤ 1 := by nlinarith
  have hpow : t ^ q ≤ t ^ (2 : ℝ) := by
    rcases ht0.eq_or_lt with h0 | ht0'
    · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge ht0' ht1 hq
  rw [Real.rpow_two] at hpow
  have hbq : b ^ q = C_tr ^ q * t ^ q := by
    rw [← Real.mul_rpow hC.le ht0]
    congr 1; simp only [t]; field_simp [hC.ne']
  have hle : b ^ q ≤ C_tr ^ q * (C_tr⁻¹ ^ 2 * b ^ 2) := by
    rw [hbq]; simpa [t, mul_pow] using mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hC.le q)
  linarith

end PlainExponent

/-! ### Mean-Zero Subspace `H¹_#(M)` and Plain Trace Quotient on Compact Manifolds -/

section ManifoldPlainTrace

open TauCeti TauCeti.Manifold

section MeanZeroGauge

/-- The continuous linear integral functional `u ↦ ∫_M (toLp u) dV` on `H¹(M)`. -/
private def meanFunctional (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) 1 M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] :
    SobolevH1 (𝓡∂ (n + 1)) M →L[ℝ] ℝ :=
  (innerSL ℝ (SobolevH1.toLp (SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯)))).comp
    SobolevH1.toLp

private lemma meanFunctional_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) 1 M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    meanFunctional n M u =
      ∫ x, SobolevH1.toLp u x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
  rw [meanFunctional, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_comm, SobolevH1.inner_toLp_ofSmooth_right]
  simp

/-- The closed mean-zero Sobolev subspace `H¹_#(M) = {u ∈ H¹(M) | ∫_M u dV = 0}`. -/
def meanZeroSubmodule (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) 1 M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] :
    Submodule ℝ (SobolevH1 (𝓡∂ (n + 1)) M) :=
  LinearMap.ker (meanFunctional n M).toLinearMap

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

@[simp]
theorem mem_meanZeroSubmodule_iff (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    u ∈ meanZeroSubmodule n M ↔
      ∫ x, SobolevH1.toLp u x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M = 0 := by
  simp [meanZeroSubmodule, LinearMap.mem_ker, meanFunctional_apply]

theorem isClosed_meanZeroSubmodule :
    IsClosed (meanZeroSubmodule n M : Set (SobolevH1 (𝓡∂ (n + 1)) M)) :=
  (meanFunctional n M).isClosed_ker

theorem ofSmooth_mem_meanZeroSubmodule_iff (u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯) :
    SobolevH1.ofSmooth u ∈ meanZeroSubmodule n M ↔
      ∫ x, u x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M = 0 := by
  rw [mem_meanZeroSubmodule_iff, integral_congr_ae (SobolevH1.toLp_ofSmooth_ae_eq u)]

/-- Projection onto the mean-zero gauge by subtracting the volume average of `u`. -/
def meanZeroProj (u : SobolevH1 (𝓡∂ (n + 1)) M) : SobolevH1 (𝓡∂ (n + 1)) M :=
  u - ((∫ x, SobolevH1.toLp u x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) /
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real Set.univ) •
    SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯)

theorem meanZeroProj_def (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    meanZeroProj (n := n) u =
      u - ((∫ x, SobolevH1.toLp u x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) /
          (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real Set.univ) •
        SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯) := by rfl

theorem meanZeroProj_mem_meanZeroSubmodule [Nonempty M] (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    meanZeroProj (n := n) u ∈ meanZeroSubmodule n M := by
  let μ := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hvol : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' (measure_ne_top μ Set.univ)
  have h1 : meanFunctional n M (SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯)) =
      μ.real Set.univ := by
    rw [meanFunctional_apply,
      integral_congr_ae (SobolevH1.toLp_ofSmooth_ae_eq (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯))]
    simp [μ]
  change meanFunctional n M (meanZeroProj (n := n) u) = 0
  rw [meanZeroProj_def, map_sub, map_smul, smul_eq_mul, h1, meanFunctional_apply,
    div_mul_cancel₀ _ hvol.ne', sub_self]

theorem dirichletForm_meanZeroProj (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    SobolevH1.dirichletForm (meanZeroProj (n := n) u) (meanZeroProj (n := n) u) =
      SobolevH1.dirichletForm u u := by
  rw [meanZeroProj_def]
  set c := (∫ x, SobolevH1.toLp u x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) /
    (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real Set.univ
  set e := SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯)
  have heR (w : SobolevH1 (𝓡∂ (n + 1)) M) : SobolevH1.dirichletForm w e = 0 :=
    SobolevH1.dirichletForm_ofSmooth_one w
  have heL (w : SobolevH1 (𝓡∂ (n + 1)) M) : SobolevH1.dirichletForm e w = 0 := by
    rw [SobolevH1.dirichletForm_comm]; exact heR w
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    heR, heL, mul_zero, sub_zero]

end MeanZeroGauge

section PlainTraceQuotient

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The homogeneous plain Sobolev trace quotient
`T_M(u) = (∫_{∂M} |Tr u|^q dσ) / (∫_M |∇u|² dV)^α` on `H¹(M)`. -/
def plainTraceQuotient (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) : ℝ :=
  (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) /
    (SobolevH1.dirichletForm u u) ^ plainTraceExp (n + 1)

theorem plainTraceQuotient_def (hTr : HasBoundaryTraceL2 n M) :
    plainTraceQuotient hTr = fun u ↦
      (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) /
        (SobolevH1.dirichletForm u u) ^ plainTraceExp (n + 1) := by rfl

@[simp]
theorem plainTraceQuotient_apply (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    plainTraceQuotient hTr u =
      (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) /
        (SobolevH1.dirichletForm u u) ^ plainTraceExp (n + 1) := by rfl

theorem plainTraceQuotient_nonneg (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    0 ≤ plainTraceQuotient hTr u := by
  rw [plainTraceQuotient_apply]
  exact div_nonneg (integral_nonneg fun _ ↦ by positivity)
    (Real.rpow_nonneg (SobolevH1.dirichletForm_self_nonneg u) _)

theorem plainTraceQuotient_smul (hTr : HasBoundaryTraceL2 n M) {c : ℝ}
    (hc : c ≠ 0) (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    plainTraceQuotient hTr (c • u) = plainTraceQuotient hTr u := by
  have hnum : (∫ y : ↥((𝓡∂ (n + 1)).boundary M),
      |boundaryTraceL2 hTr (c • u) y| ^ traceCritExp (n + 1)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) =
      |c| ^ traceCritExp (n + 1) *
        ∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
    have hae : (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
        |boundaryTraceL2 hTr (c • u) y| ^ traceCritExp (n + 1)) =ᵐ[
          TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)]
        fun y ↦ |c| ^ traceCritExp (n + 1) * |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1) := by
      rw [map_smul]; filter_upwards [Lp.coeFn_smul c (boundaryTraceL2 hTr u)] with y hy
      simp only [hy, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact Real.mul_rpow (abs_nonneg c) (abs_nonneg _)
    rw [integral_congr_ae hae, integral_const_mul]
  have hden : (SobolevH1.dirichletForm (c • u) (c • u)) ^ plainTraceExp (n + 1) =
      |c| ^ traceCritExp (n + 1) * (SobolevH1.dirichletForm u u) ^ plainTraceExp (n + 1) := by
    have hD : SobolevH1.dirichletForm (c • u) (c • u) = |c| ^ 2 * SobolevH1.dirichletForm u u := by
      simp only [map_smul, smul_apply, smul_eq_mul, sq_abs]
      ring
    rw [hD, Real.mul_rpow (sq_nonneg _) (SobolevH1.dirichletForm_self_nonneg u),
      ← Real.rpow_natCast |c| 2, ← Real.rpow_mul (abs_nonneg c), Nat.cast_ofNat,
      two_mul_plainTraceExp]
  have hc_pow : |c| ^ traceCritExp (n + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  rw [plainTraceQuotient_apply, plainTraceQuotient_apply, hnum, hden,
    mul_div_mul_left _ _ hc_pow]

/-- The sharp plain Sobolev trace constant on the mean-zero subspace `H¹_#(M)`. -/
def plainTraceSharpConstant (hTr : HasBoundaryTraceL2 n M) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ meanZeroSubmodule n M,
    SobolevH1.dirichletForm u u ≠ 0 ∧ r = plainTraceQuotient hTr u}

theorem plainTraceSharpConstant_def (hTr : HasBoundaryTraceL2 n M) :
    plainTraceSharpConstant hTr =
      sSup {r : ℝ | ∃ u ∈ meanZeroSubmodule n M,
        SobolevH1.dirichletForm u u ≠ 0 ∧ r = plainTraceQuotient hTr u} := by rfl

end PlainTraceQuotient

end ManifoldPlainTrace

/-! ### Euclidean Half-Space Plain Trace Quotient -/

section HalfSpacePlainTrace

open TauCeti

/-- The open Euclidean half-space `ℝ^{d+1}_+ = {x ∈ ℝ × ℝ^d | 0 < x_0}`. -/
abbrev halfSpaceOpen (d : ℕ) :
    TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  TauCeti.normalHalfSpace 0

theorem halfSpaceOpen_def (d : ℕ) :
    halfSpaceOpen d = TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin d)) 0 := by rfl

/-- The homogeneous plain trace quotient on the Euclidean half-space `ℝ^{n+1}_+`:
`T_{ℝ^{n+1}_+}(u) = (∫_{ℝ^n} |Tr u|^q dy) / (∫_{ℝ^{n+1}_+} |∇u|² dx)^α`. -/
def halfSpaceTraceQuotient {n : ℕ}
    (u : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) (halfSpaceOpen n) 2) :
    ℝ :=
  (∫ y : EuclideanSpace ℝ (Fin n),
      |W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u y| ^ traceCritExp (n + 1) ∂volume) /
    (‖W1p.gradient u‖ ^ 2) ^ plainTraceExp (n + 1)

theorem halfSpaceTraceQuotient_def (n : ℕ) :
    halfSpaceTraceQuotient (n := n) =
      fun u : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))))
          (halfSpaceOpen n) 2 ↦
        (∫ y : EuclideanSpace ℝ (Fin n),
            |W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u y| ^ traceCritExp (n + 1) ∂volume) /
          (‖W1p.gradient u‖ ^ 2) ^ plainTraceExp (n + 1) := by rfl

@[simp]
theorem halfSpaceTraceQuotient_apply {n : ℕ}
    (u : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) (halfSpaceOpen n) 2) :
    halfSpaceTraceQuotient u =
      (∫ y : EuclideanSpace ℝ (Fin n),
          |W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u y| ^ traceCritExp (n + 1) ∂volume) /
        (‖W1p.gradient u‖ ^ 2) ^ plainTraceExp (n + 1) := by rfl

theorem halfSpaceTraceQuotient_nonneg {n : ℕ}
    (u : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) (halfSpaceOpen n) 2) :
    0 ≤ halfSpaceTraceQuotient u := by
  rw [halfSpaceTraceQuotient_apply]
  exact div_nonneg (integral_nonneg fun _ ↦ by positivity) (Real.rpow_nonneg (sq_nonneg _) _)

private lemma halfSpaceTrace_smul_norm_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (c q : ℝ) (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    (∫ y : E, |W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (c • u) y| ^ q ∂volume) =
      |c| ^ q * ∫ y : E, |W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u y| ^ q ∂volume := by
  have hae : (fun y : E ↦ |W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (c • u) y| ^ q) =ᵐ[volume]
      fun y ↦ |c| ^ q * |W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u y| ^ q := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u)] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact Real.mul_rpow (abs_nonneg c) (abs_nonneg _)
  exact (integral_congr_ae hae).trans (integral_const_mul _ _)

private lemma w1p_gradient_norm_sq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} (c : ℝ) (w : W1p mu Ω 2) :
    ‖W1p.gradient (c • w)‖ ^ 2 = |c| ^ 2 * ‖W1p.gradient w‖ ^ 2 := by
  have hgrad : W1p.gradient (c • w) = c • W1p.gradient w := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow]

theorem halfSpaceTraceQuotient_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) (halfSpaceOpen n) 2) :
    halfSpaceTraceQuotient (c • u) = halfSpaceTraceQuotient u := by
  have hnum := halfSpaceTrace_smul_norm_integral c (traceCritExp (n + 1)) u
  have hden : (‖W1p.gradient (c • u)‖ ^ 2) ^ plainTraceExp (n + 1) =
      |c| ^ traceCritExp (n + 1) * (‖W1p.gradient u‖ ^ 2) ^ plainTraceExp (n + 1) := by
    rw [w1p_gradient_norm_sq_smul,
      Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast |c| 2,
      ← Real.rpow_mul (abs_nonneg c), Nat.cast_ofNat, two_mul_plainTraceExp]
  have hc_pow : |c| ^ traceCritExp (n + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  rw [halfSpaceTraceQuotient_apply, halfSpaceTraceQuotient_apply, hnum, hden,
    mul_div_mul_left _ _ hc_pow]

end HalfSpacePlainTrace

/-! ### Constructive Mean-Zero Non-Vacuity Witness on `FlatClosedBall n` -/

section FlatClosedBallPlainWitness

open TauCeti TauCeti.Manifold

/-- The first ambient coordinate `x ↦ x_0` as a smooth function on `FlatClosedBall n`. -/
def flatClosedBallCoordZero (n : ℕ) : C^∞⟮𝓡∂ (n + 1), FlatClosedBall n; ℝ⟯ :=
  ⟨fun x ↦ flatClosedBallVal n x ⟨0, Nat.succ_pos n⟩,
    contMDiff_comp_flatClosedBallVal
      ((EuclideanSpace.proj (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))).contDiff)⟩

@[simp]
theorem flatClosedBallCoordZero_apply (n : ℕ) (x : FlatClosedBall n) :
    flatClosedBallCoordZero n x = flatClosedBallVal n x ⟨0, Nat.succ_pos n⟩ := by rfl

/-- The mean-zero projection of `x ↦ x_0` in `H¹(FlatClosedBall n)`. -/
def flatClosedBallMeanZeroWitness (n : ℕ) :
    SobolevH1 (𝓡∂ (n + 1)) (FlatClosedBall n) :=
  meanZeroProj (n := n) (SobolevH1.ofSmooth (flatClosedBallCoordZero n))

theorem flatClosedBallMeanZeroWitness_def (n : ℕ) :
    flatClosedBallMeanZeroWitness n =
      meanZeroProj (n := n) (SobolevH1.ofSmooth (flatClosedBallCoordZero n)) := by rfl

theorem flatClosedBallMeanZeroWitness_mem_meanZeroSubmodule (n : ℕ) :
    flatClosedBallMeanZeroWitness n ∈ meanZeroSubmodule n (FlatClosedBall n) := by
  have : Nonempty (FlatClosedBall n) :=
    ⟨WithMetric.toWithMetric (flatClosedBallMetric n) ⟨0, by simp⟩⟩
  exact meanZeroProj_mem_meanZeroSubmodule _

private lemma norm_mgradient_flatClosedBallCoordZero (n : ℕ) (x : FlatClosedBall n) :
    ‖mgradient (𝓡∂ (n + 1)) (flatClosedBallCoordZero n) x‖ = 1 := by
  let i0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let f : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj i0
  have hf_eq : (flatClosedBallCoordZero n : FlatClosedBall n → ℝ) = (f : _ → ℝ) ∘
      flatClosedBallVal n := by ext z; rfl
  have hmg_f : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (f : _ → ℝ) (flatClosedBallVal n x)) =
      EuclideanSpace.single i0 (1 : ℝ) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have h1 := (inner_tangentSpace_vectorSpace
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (f : _ → ℝ) (flatClosedBallVal n x))
      ((NormedSpace.fromTangentSpace (flatClosedBallVal n x)).symm v)).symm
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h1
    refine h1.trans ((inner_mgradient_model_space (f : _ → ℝ) (flatClosedBallVal n x) v).trans ?_)
    rw [f.hasFDerivAt.fderiv]
    simp [f, EuclideanSpace.inner_single_left]
  have hmf : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) x
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallCoordZero n) x)) =
      EuclideanSpace.single i0 (1 : ℝ) := by
    rw [hf_eq, (isLocalRiemannianIsometry_flatClosedBallVal n).mfderiv_mgradient_comp
      ((f.contDiff (n := (∞ : ℕ∞ω))).contMDiff.mdifferentiable (by simp) _), hmg_f]
  rw [norm_eq_sqrt_real_inner, ← (isLocalRiemannianIsometry_flatClosedBallVal n).inner_mfderiv x,
    inner_tangentSpace_vectorSpace, hmf, EuclideanSpace.inner_single_left]
  simp

/-- Exact Dirichlet energy of `flatClosedBallMeanZeroWitness n`: it equals the volume of
`FlatClosedBall n` and is strictly positive. -/
theorem dirichletForm_flatClosedBallMeanZeroWitness (n : ℕ) :
    SobolevH1.dirichletForm (flatClosedBallMeanZeroWitness n) (flatClosedBallMeanZeroWitness n) =
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)).real Set.univ := by
  rw [flatClosedBallMeanZeroWitness_def, dirichletForm_meanZeroProj,
    SobolevH1.dirichletForm_ofSmooth]
  simp only [real_inner_self_eq_norm_sq, norm_mgradient_flatClosedBallCoordZero, one_pow,
    integral_const, smul_eq_mul, mul_one]

private lemma integral_pos_of_continuous_nonneg_of_ne_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [Measure.IsOpenPosMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (hint : Integrable f μ) (hnonneg : ∀ x, 0 ≤ f x)
    {x₀ : X} (hx₀ : f x₀ ≠ 0) :
    0 < ∫ x, f x ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg hnonneg) fun hzero ↦ ?_
  have hae0 : f =ᵐ[μ] (0 : X → ℝ) := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hzero.symm
  have hopen : IsOpen {x | f x ≠ 0} := isOpen_ne_fun hf continuous_const
  exact (hopen.measure_pos μ ⟨x₀, hx₀⟩).ne' (ae_iff.mp hae0)

private lemma boundary_trace_rpow_flatClosedBallMeanZeroWitness_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < ∫ y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)),
      |boundaryTraceL2 (hasBoundaryTraceL2_flatClosedBall n) (flatClosedBallMeanZeroWitness n) y| ^
        traceCritExp (n + 1)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) := by
  let μ := TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)
  let σ := TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))
  let m : ℝ := (∫ x, SobolevH1.toLp (SobolevH1.ofSmooth (flatClosedBallCoordZero n)) x ∂μ) /
    μ.real Set.univ
  let g : C^∞⟮𝓡∂ (n + 1), FlatClosedBall n; ℝ⟯ :=
    flatClosedBallCoordZero n - m • (1 : C^∞⟮𝓡∂ (n + 1), FlatClosedBall n; ℝ⟯)
  have hEq_u : flatClosedBallMeanZeroWitness n = SobolevH1.ofSmooth g := by
    rw [flatClosedBallMeanZeroWitness_def, meanZeroProj_def]
    simp only [g, map_sub, map_smul, m, μ]
  have hq : 0 < traceCritExp (n + 1) := traceCritExp_pos (by omega)
  have hae : (fun y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) ↦
      |boundaryTraceL2 (hasBoundaryTraceL2_flatClosedBall n) (flatClosedBallMeanZeroWitness n)
        y| ^ traceCritExp (n + 1)) =ᵐ[σ] fun y ↦ |g y.1| ^ traceCritExp (n + 1) := by
    rw [hEq_u]
    filter_upwards [boundaryTraceL2_ofSmooth_ae_eq (hasBoundaryTraceL2_flatClosedBall n) g]
      with y hy
    rw [hy]
  rw [integral_congr_ae hae]
  let hfun : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) → ℝ :=
    fun y ↦ |g y.1| ^ traceCritExp (n + 1)
  have hcont : Continuous hfun :=
    ((map_continuous g).comp continuous_subtype_val).abs.rpow_const fun _ ↦ Or.inr hq.le
  let i0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  have hint : Integrable hfun σ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable ((1 + |m|) ^ traceCritExp (n + 1))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hg_bd : |g y.1| ≤ 1 + |m| := by
      have hx0 : |flatClosedBallVal n y.1 i0| ≤ 1 :=
        (PiLp.norm_apply_le (flatClosedBallVal n y.1) i0).trans
          (norm_flatClosedBallVal_le n y.1)
      have hg_eq : g y.1 = flatClosedBallVal n y.1 i0 - m := by
        change flatClosedBallCoordZero n y.1 - m * 1 = flatClosedBallVal n y.1 i0 - m
        rw [flatClosedBallCoordZero_apply]; ring
      rw [hg_eq]
      linarith [abs_sub (flatClosedBallVal n y.1 i0) m]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hg_bd hq.le
  let e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_single_left]; simp [e0]
  let pPos : FlatClosedBall n :=
    WithMetric.toWithMetric (flatClosedBallMetric n) ⟨e0, by simp [he0_norm]⟩
  let pNeg : FlatClosedBall n :=
    WithMetric.toWithMetric (flatClosedBallMetric n) ⟨-e0, by simp [he0_norm]⟩
  have hpPos_bd : pPos ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) := by
    rw [mem_boundary_flatClosedBall_iff, flatClosedBallVal_toWithMetric]; exact he0_norm
  have hpNeg_bd : pNeg ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) := by
    rw [mem_boundary_flatClosedBall_iff, flatClosedBallVal_toWithMetric, norm_neg]
    exact he0_norm
  have hgp : g pPos = 1 - m := by
    change flatClosedBallCoordZero n pPos - m * 1 = 1 - m
    rw [flatClosedBallCoordZero_apply, flatClosedBallVal_toWithMetric]
    simp [e0, i0]
  have hgn : g pNeg = -1 - m := by
    change flatClosedBallCoordZero n pNeg - m * 1 = -1 - m
    rw [flatClosedBallCoordZero_apply, flatClosedBallVal_toWithMetric]
    simp [e0, i0]
  have hne : ∃ y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)), hfun y ≠ 0 := by
    by_cases hm : 1 - m = 0
    · refine ⟨⟨pNeg, hpNeg_bd⟩, ?_⟩
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (by rw [hgn]; linarith)) _).ne'
    · refine ⟨⟨pPos, hpPos_bd⟩, ?_⟩
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (by rw [hgp]; exact hm)) _).ne'
  obtain ⟨y₀, hy₀⟩ := hne
  exact integral_pos_of_continuous_nonneg_of_ne_zero hcont hint
    (fun y ↦ Real.rpow_nonneg (abs_nonneg (g y.1)) _) hy₀

/-- Constructive non-vacuity: on `FlatClosedBall n` (`n ≥ 2`), `flatClosedBallMeanZeroWitness n`
lies in `H¹_#` and has strictly positive plain trace quotient. -/
theorem plainTraceQuotient_flatClosedBallMeanZeroWitness_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < plainTraceQuotient (hasBoundaryTraceL2_flatClosedBall n)
      (flatClosedBallMeanZeroWitness n) := by
  let μ := TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)
  have hNE : Nonempty (FlatClosedBall n) :=
    ⟨WithMetric.toWithMetric (flatClosedBallMetric n) ⟨0, by simp⟩⟩
  have hvol_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' (measure_ne_top μ Set.univ)
  rw [plainTraceQuotient_apply, dirichletForm_flatClosedBallMeanZeroWitness]
  exact div_pos (boundary_trace_rpow_flatClosedBallMeanZeroWitness_pos n hn)
    (Real.rpow_pos_of_pos hvol_pos _)

end FlatClosedBallPlainWitness

end PaperLib.Escobar

end
