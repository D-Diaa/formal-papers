/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelStarDomain
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Tubular Boundary-Flattening Charts and Reflection Primitives

Constructs even/odd hyperplane reflection primitives across $\{y_0 = 0\}$ in $\mathbb{R}^{n+1}$
for principal divergence-form matrix coefficients and Lipschitz scalar forcing functions
(including a Lipschitz vector potential `oddForcingPotential` solving $\mathrm{div}\, G =
-f_{\mathrm{odd}}$ weakly on $B(0, R)$), together with local tubular normal-geodesic
boundary-flattening $C^\infty$-diffeomorphisms `TubularChart D Q` near every boundary point
$Q \in \partial D$ of a `SmoothStarDomain` in $\mathbb{R}^3$.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace Matrix
open scoped ContDiff Gradient Laplacian Distributions NNReal ENNReal

namespace PaperLib.Analysis.PDE

/-! ### Section 1: Reflection across $\{y_0 = 0\}$ and coefficient/forcing reflection -/

private lemma abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    |x i| ≤ ‖x‖ :=
  Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i

private def e0 {n : ℕ} : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)

private def setCoord0 {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Function.update y.ofLp 0 s)

private lemma setCoord0_apply_zero {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    setCoord0 y s 0 = s := by
  simp [setCoord0]

private lemma setCoord0_apply_ne {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ)
    {j : Fin (n + 1)} (hj : j ≠ 0) : setCoord0 y s j = y j := by
  simp [setCoord0, hj]

private lemma setCoord0_self {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    setCoord0 y (y 0) = y := by
  ext j; by_cases hj : j = 0 <;> simp [setCoord0, hj]

private lemma setCoord0_eq_add_smul_e0 {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    setCoord0 y = fun s : ℝ ↦ setCoord0 y 0 + s • e0 := by
  ext s j; by_cases hj : j = 0 <;> simp [setCoord0, e0, hj]

private lemma norm_setCoord0_sq_add {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    ‖setCoord0 y s‖ ^ 2 + y 0 ^ 2 = ‖y‖ ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1))),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖y j‖ ^ 2) (Finset.mem_univ (0 : Fin (n + 1)))]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [setCoord0_apply_zero]
  have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), setCoord0 y s j ^ 2 =
      ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), y j ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [setCoord0_apply_ne y s (Finset.ne_of_mem_erase hj)]
  rw [hrest]; ring

private lemma norm_setCoord0_le_of_abs_le {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))} {s : ℝ}
    (hs : |s| ≤ |y 0|) : ‖setCoord0 y s‖ ≤ ‖y‖ := by
  have hsq : ‖setCoord0 y s‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h := norm_setCoord0_sq_add y s
    have hs2 : s ^ 2 ≤ y 0 ^ 2 := sq_le_sq.mpr hs
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma norm_setCoord0_sub_setCoord0 {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    ‖setCoord0 y s - setCoord0 x s‖ ≤ ‖y - x‖ := by
  have hsq : ‖setCoord0 y s - setCoord0 x s‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    by_cases hj : j = 0
    · subst hj; simp [setCoord0, sq_nonneg]
    · simp [setCoord0, hj]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

public lemma volume_hyperplane0 {n : ℕ} :
    volume ({y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 = 0} :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin (n + 1))).toLinearMap
  have hS : S ≠ ⊤ := by
    intro htop
    have hmem : (e0 (n := n)) ∈ S := htop ▸ Submodule.mem_top
    have h0 : (e0 (n := n)) 0 = 0 := hmem
    simp [e0] at h0
  have heq : ({y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 = 0} :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) = (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) := rfl
  rw [heq]
  exact Measure.addHaar_submodule volume S hS

/-- Linear isometry reflection across $\{y_0 = 0\}$ in $\mathbb{R}^{n+1}$ reversing coordinate
`0` and fixing all remaining coordinates. -/
public def refl0 {n : ℕ} :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun y := setCoord0 y (-y 0)
  invFun y := setCoord0 y (-y 0)
  map_add' x y := by
    ext j; by_cases hj : j = 0 <;> simp [setCoord0, hj]
    ring
  map_smul' c x := by
    ext j; by_cases hj : j = 0 <;> simp [setCoord0, hj]
  left_inv y := by
    ext j; by_cases hj : j = 0 <;> simp [setCoord0, hj]
  right_inv y := by
    ext j; by_cases hj : j = 0 <;> simp [setCoord0, hj]
  norm_map' y := by
    have hsq : ‖setCoord0 y (-y 0)‖ ^ 2 = ‖y‖ ^ 2 := by
      have h := norm_setCoord0_sq_add y (-y 0)
      linarith [show (-y 0) ^ 2 = y 0 ^ 2 by ring]
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.ge)

public lemma refl0_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    refl0 y j = if j = 0 then -y 0 else y j := by
  by_cases hj : j = 0 <;> simp [refl0, setCoord0, hj]

public lemma refl0_apply_zero {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    refl0 y 0 = -y 0 := by
  simp [refl0, setCoord0]

public lemma refl0_apply_ne {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) {j : Fin (n + 1)}
    (hj : j ≠ 0) : refl0 y j = y j := by
  simp [refl0, setCoord0, hj]

@[simp] public lemma refl0_refl0 {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    refl0 (refl0 y) = y :=
  refl0.left_inv y

public lemma refl0_symm {n : ℕ} : (refl0 (n := n)).symm = refl0 := by
  ext x j
  rw [← refl0_refl0 ((refl0 (n := n)).symm x), refl0.apply_symm_apply]

public lemma refl0_eq_self_of_zero {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y 0 = 0) : refl0 y = y := by
  ext j; by_cases hj : j = 0 <;> simp [refl0, setCoord0, hj, hy]

private lemma refl0_setCoord0 {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    refl0 (setCoord0 y s) = setCoord0 y (-s) := by
  ext j; by_cases hj : j = 0 <;> simp [refl0, setCoord0, hj]

public lemma fderiv_refl0 {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (refl0 (n := n) : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) y = refl0.toContinuousLinearMap :=
  refl0.toContinuousLinearMap.fderiv

public lemma opNorm_fderiv_refl0 {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖fderiv ℝ (refl0 (n := n) : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) y‖ ≤ 1 := by
  rw [fderiv_refl0]
  exact refl0.toLinearIsometry.norm_toContinuousLinearMap_le

public lemma abs_det_fderiv_refl0 {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    |(fderiv ℝ (refl0 (n := n) : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) y).det| = 1 := by
  rw [fderiv_refl0]
  have h1 : (refl0 (n := n)).toContinuousLinearMap.toLinearMap.comp
      (refl0 (n := n)).toContinuousLinearMap.toLinearMap = LinearMap.id := by
    ext x; exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp _) (refl0_refl0 x)
  have hdet := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  have hsq : |(refl0 (n := n)).toContinuousLinearMap.det| ^ 2 = 1 := by
    rw [sq_abs]; nlinarith
  nlinarith [abs_nonneg (refl0 (n := n)).toContinuousLinearMap.det]

public lemma refl0_measurePreserving {n : ℕ} :
    MeasurePreserving (refl0 (n := n)) volume volume :=
  refl0.measurePreserving

/-- Matrix representation `diag(-1, 1, ..., 1)` of coordinate-`0` reflection `refl0`. -/
public def reflM {n : ℕ} : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun j ↦ if j = 0 then (-1 : ℝ) else 1

public lemma toEuclideanCLM_reflMat {n : ℕ} :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (reflM (n := n)) =
      (refl0 (n := n)).toContinuousLinearMap := by
  ext y j
  change ((reflM (n := n)).mulVec y.ofLp) j = refl0 y j
  by_cases hj : j = 0 <;> simp [reflM, Matrix.mulVec_diagonal, refl0, setCoord0, hj]

public lemma reflMat_mul_reflMat {n : ℕ} : reflM (n := n) * reflM = 1 := by
  ext i j
  rw [reflM, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; by_cases hi : i = 0 <;> simp [hi]
  · simp [hij]

public lemma reflMat_transpose {n : ℕ} : (reflM (n := n))ᵀ = reflM := by
  simp [reflM]

public lemma reflMat_mulVec {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) reflM y = refl0 y := by
  rw [toEuclideanCLM_reflMat]; rfl

public lemma matrixBilinearForm_conj_reflMat {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    TauCeti.PDE.matrixBilinearForm (reflM * A * reflM) η ξ =
      TauCeti.PDE.matrixBilinearForm A (refl0 η) (refl0 ξ) := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.matrixBilinearForm_apply]
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) (reflM * A * reflM) =
      refl0.toContinuousLinearMap ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) A ∘L
        refl0.toContinuousLinearMap := by
    rw [map_mul, map_mul, toEuclideanCLM_reflMat]; rfl
  change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (reflM * A * reflM) ξ, η⟫_ℝ =
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A (refl0 ξ), refl0 η⟫_ℝ
  rw [hM]
  change ⟪refl0 (Matrix.toEuclideanCLM (𝕜 := ℝ) A (refl0 ξ)), η⟫_ℝ =
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A (refl0 ξ), refl0 η⟫_ℝ
  rw [← refl0.inner_map_map, refl0_refl0]

public lemma norm_matrixBilinearForm_conj_reflMat_sub {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ‖TauCeti.PDE.matrixBilinearForm (reflM (n := n) * A * reflM (n := n)) -
        TauCeti.PDE.matrixBilinearForm (reflM (n := n) * B * reflM (n := n))‖ =
      ‖TauCeti.PDE.matrixBilinearForm A - TauCeti.PDE.matrixBilinearForm B‖ := by
  have hle : ∀ X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      ‖TauCeti.PDE.matrixBilinearForm (reflM (n := n) * X * reflM (n := n)) -
          TauCeti.PDE.matrixBilinearForm (reflM (n := n) * Y * reflM (n := n))‖ ≤
        ‖TauCeti.PDE.matrixBilinearForm X - TauCeti.PDE.matrixBilinearForm Y‖ := by
    intro X Y
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    have hval : ((TauCeti.PDE.matrixBilinearForm (reflM (n := n) * X * reflM (n := n)) -
        TauCeti.PDE.matrixBilinearForm (reflM (n := n) * Y * reflM (n := n))) η) ξ =
        ((TauCeti.PDE.matrixBilinearForm X - TauCeti.PDE.matrixBilinearForm Y)
          (refl0 η)) (refl0 ξ) := by
      simp only [sub_apply, matrixBilinearForm_conj_reflMat]
    rw [hval]
    calc ‖((TauCeti.PDE.matrixBilinearForm X - TauCeti.PDE.matrixBilinearForm Y)
            (refl0 η)) (refl0 ξ)‖
        ≤ ‖(TauCeti.PDE.matrixBilinearForm X - TauCeti.PDE.matrixBilinearForm Y) (refl0 η)‖ *
            ‖refl0 ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖TauCeti.PDE.matrixBilinearForm X - TauCeti.PDE.matrixBilinearForm Y‖ * ‖refl0 η‖) *
            ‖refl0 ξ‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖TauCeti.PDE.matrixBilinearForm X - TauCeti.PDE.matrixBilinearForm Y‖ * ‖η‖ * ‖ξ‖ := by
          rw [refl0.norm_map, refl0.norm_map]
  refine le_antisymm (hle A B) ?_
  have hA : reflM (n := n) * (reflM (n := n) * A * reflM (n := n)) * reflM (n := n) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, reflMat_mul_reflMat, Matrix.one_mul,
      Matrix.mul_assoc, reflMat_mul_reflMat, Matrix.mul_one]
  have hB : reflM (n := n) * (reflM (n := n) * B * reflM (n := n)) * reflM (n := n) = B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, reflMat_mul_reflMat, Matrix.one_mul,
      Matrix.mul_assoc, reflMat_mul_reflMat, Matrix.mul_one]
  simpa only [hA, hB] using
    hle (reflM (n := n) * A * reflM (n := n)) (reflM (n := n) * B * reflM (n := n))

/-- Even/odd reflection of a matrix coefficient field `a` across $\{y_0 = 0\}$ in
$\mathbb{R}^{n+1}$. -/
public def reflectCoeff {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  if 0 ≤ y 0 then a y else reflM (n := n) * a (refl0 y) * reflM (n := n)

public lemma reflectCoeff_of_nonneg {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : 0 ≤ y 0) : reflectCoeff a y = a y := by
  simp [reflectCoeff, hy]

public lemma reflectCoeff_of_neg {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y 0 < 0) :
    reflectCoeff a y = reflM (n := n) * a (refl0 y) * reflM (n := n) := by
  simp [reflectCoeff, not_le.mpr hy]

public lemma uniformlyEllipticOn_reflectCoeff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : TauCeti.PDE.UniformlyEllipticOn S a lam Lam) (hS : MapsTo refl0 S S) :
    TauCeti.PDE.UniformlyEllipticOn S (reflectCoeff a) lam Lam := by
  rw [TauCeti.PDE.uniformlyEllipticOn_iff] at ha ⊢
  refine ⟨ha.1, ha.2.1, fun y hy ↦ ?_⟩
  by_cases hy0 : 0 ≤ y 0
  · rw [reflectCoeff_of_nonneg _ hy0]; exact ha.2.2 hy
  · push Not at hy0
    rw [reflectCoeff_of_neg _ hy0]
    obtain ⟨hlow, hup⟩ := ha.2.2 (hS hy)
    refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
    · have hq : Matrix.toQuadraticForm' (reflM (n := n) * a (refl0 y) * reflM (n := n)) ξ =
          Matrix.toQuadraticForm' (a (refl0 y)) (refl0 ξ) := by
        rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
        have hb := matrixBilinearForm_conj_reflMat (a (refl0 y)) ξ ξ
        rwa [TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.matrixBilinearForm_apply] at hb
      rw [hq, ← refl0.norm_map ξ]; exact hlow (refl0 ξ)
    · have hb := matrixBilinearForm_conj_reflMat (a (refl0 y)) η ξ
      rw [TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.matrixBilinearForm_apply] at hb
      rw [hb, ← refl0.norm_map η, ← refl0.norm_map ξ]; exact hup (refl0 η) (refl0 ξ)

public lemma lipschitzOnWith_reflectCoeff {n : ℕ} {R : ℝ} {K : ℝ≥0}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hK : LipschitzOnWith K (fun y ↦ TauCeti.PDE.matrixBilinearForm (a y))
      (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R))
    (hblk : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      y 0 = 0 → reflM * a y * reflM = a y) :
    LipschitzOnWith K (fun y ↦ TauCeti.PDE.matrixBilinearForm (reflectCoeff a y))
      (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hK ⊢
  have hmaps : MapsTo refl0 (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)
      (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) := fun y hy ↦ by
    simpa [mem_ball_zero_iff] using hy
  have hcross : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      0 ≤ x 0 → y 0 < 0 →
      dist (TauCeti.PDE.matrixBilinearForm (reflectCoeff a x))
        (TauCeti.PDE.matrixBilinearForm (reflectCoeff a y)) ≤ K * dist x y := by
    intro x hx y hy hx0 hy0
    have hden : 0 < x 0 - y 0 := by linarith
    set t : ℝ := x 0 / (x 0 - y 0)
    have ht0 : 0 ≤ t := div_nonneg hx0 hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    set z : EuclideanSpace ℝ (Fin (n + 1)) := (1 - t) • x + t • y
    have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R :=
      convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R hx hy (by linarith) ht0 (by ring)
    have hz0 : z 0 = 0 := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      field_simp [hden.ne']; ring
    have hz_refl : refl0 z = z := refl0_eq_self_of_zero hz0
    have hxz : x - z = t • (x - y) := by simp only [z, sub_smul, one_smul, smul_sub]; abel
    have hzy : z - y = (1 - t) • (x - y) := by simp only [z, sub_smul, one_smul, smul_sub]; abel
    have hdist_sum : dist x z + dist z y = dist x y := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hxz, hzy, norm_smul, norm_smul,
        Real.norm_of_nonneg ht0, Real.norm_of_nonneg (by linarith)]
      ring
    have h1 : dist (TauCeti.PDE.matrixBilinearForm (reflectCoeff a x))
        (TauCeti.PDE.matrixBilinearForm (a z)) ≤ K * dist x z := by
      rw [reflectCoeff_of_nonneg _ hx0]; exact hK x hx z hz_ball
    have h2 : dist (TauCeti.PDE.matrixBilinearForm (a z))
        (TauCeti.PDE.matrixBilinearForm (reflectCoeff a y)) ≤ K * dist z y := by
      calc dist (TauCeti.PDE.matrixBilinearForm (a z))
            (TauCeti.PDE.matrixBilinearForm (reflectCoeff a y))
          = dist (TauCeti.PDE.matrixBilinearForm (reflM (n := n) * a (refl0 z) * reflM (n := n)))
              (TauCeti.PDE.matrixBilinearForm (reflM (n := n) * a (refl0 y) * reflM (n := n))) := by
            rw [reflectCoeff_of_neg _ hy0, hz_refl, hblk z hz_ball hz0]
        _ = dist (TauCeti.PDE.matrixBilinearForm (a (refl0 z)))
              (TauCeti.PDE.matrixBilinearForm (a (refl0 y))) := by
            rw [dist_eq_norm, norm_matrixBilinearForm_conj_reflMat_sub (a (refl0 z)) (a (refl0 y)),
              ← dist_eq_norm]
        _ ≤ K * dist (refl0 z) (refl0 y) := hK (refl0 z) (hmaps hz_ball) (refl0 y) (hmaps hy)
        _ = K * dist z y := by rw [refl0.isometry.dist_eq z y]
    calc dist (TauCeti.PDE.matrixBilinearForm (reflectCoeff a x))
          (TauCeti.PDE.matrixBilinearForm (reflectCoeff a y))
        ≤ dist (TauCeti.PDE.matrixBilinearForm (reflectCoeff a x))
            (TauCeti.PDE.matrixBilinearForm (a z)) +
          dist (TauCeti.PDE.matrixBilinearForm (a z))
            (TauCeti.PDE.matrixBilinearForm (reflectCoeff a y)) := dist_triangle _ _ _
      _ ≤ K * dist x z + K * dist z y := add_le_add h1 h2
      _ = K * dist x y := by rw [← mul_add, hdist_sum]
  intro x hx y hy
  by_cases hx0 : 0 ≤ x 0
  · by_cases hy0 : 0 ≤ y 0
    · rw [reflectCoeff_of_nonneg _ hx0, reflectCoeff_of_nonneg _ hy0]; exact hK x hx y hy
    · exact hcross x hx y hy hx0 (not_le.mp hy0)
  · by_cases hy0 : 0 ≤ y 0
    · rw [dist_comm, dist_comm x y]; exact hcross y hy x hx hy0 (not_le.mp hx0)
    · rw [reflectCoeff_of_neg _ (not_le.mp hx0), reflectCoeff_of_neg _ (not_le.mp hy0),
        dist_eq_norm, norm_matrixBilinearForm_conj_reflMat_sub, ← dist_eq_norm,
        ← refl0.isometry.dist_eq x y]
      exact hK (refl0 x) (hmaps hx) (refl0 y) (hmaps hy)

/-- Odd reflection of a scalar forcing `f` across $\{y_0 = 0\}$ in $\mathbb{R}^{n+1}$. -/
public def oddForcing {n : ℕ} (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if 0 ≤ y 0 then f y else -f (refl0 y)

public lemma oddForcing_of_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : 0 ≤ y 0) : oddForcing f y = f y := by
  simp [oddForcing, hy]

public lemma oddForcing_of_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y 0 < 0) :
    oddForcing f y = -f (refl0 y) := by
  simp [oddForcing, not_le.mpr hy]

/-- Lipschitz vector field `G` with `div G = -oddForcing f` on `ball 0 R` in
$\mathbb{R}^{n+1}$. -/
public def oddForcingPotential {n : ℕ} (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (-(∫ s in (0 : ℝ)..(y 0), oddForcing f (setCoord0 y s))) • e0

public lemma exists_lipschitzOnWith_oddForcingPotential {n : ℕ} {R : ℝ} (hR : 0 < R)
    {Kf : ℝ≥0} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : LipschitzOnWith Kf f (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ {y | 0 ≤ y 0})) :
    ∃ KG : ℝ≥0,
      LipschitzOnWith KG (oddForcingPotential f)
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) ∧
      ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, isOpen_ball⟩, ℝ),
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          ⟪oddForcingPotential f y,
            ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
            oddForcing f y * (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S : Set E := ball (0 : E) R ∩ {y : E | 0 ≤ y 0}
  let L : ℝ := Kf
  have hL_nn : 0 ≤ L := Kf.coe_nonneg
  let M : ℝ := ‖f 0‖ + L * R
  have hM_nn : 0 ≤ M := by positivity
  have h0_mem : (0 : E) ∈ S := ⟨mem_ball_self hR, by simp⟩
  have hM : ∀ z ∈ S, ‖f z‖ ≤ M := fun z hz ↦ by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hf) z hz 0 h0_mem
    rw [Real.dist_eq, dist_zero_right] at hd
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz.1).le
    calc ‖f z‖ = ‖(f z - f 0) + f 0‖ := by ring_nf
      _ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_add_le _ _
      _ ≤ L * ‖z‖ + ‖f 0‖ := add_le_add hd le_rfl
      _ ≤ L * R + ‖f 0‖ := add_le_add (mul_le_mul_of_nonneg_left hzR hL_nn) le_rfl
      _ = M := by ring
  have hmem_S_pos : ∀ {y : E} {s : ℝ}, y ∈ ball (0 : E) R → |s| ≤ |y 0| → 0 ≤ s →
      setCoord0 y s ∈ S := fun {y} {s} hy hs hs0 ↦
    ⟨mem_ball_zero_iff.mpr ((norm_setCoord0_le_of_abs_le hs).trans_lt (mem_ball_zero_iff.mp hy)),
      show 0 ≤ setCoord0 y s 0 by rwa [setCoord0_apply_zero]⟩
  have hmem_S_neg : ∀ {y : E} {s : ℝ}, y ∈ ball (0 : E) R → |s| ≤ |y 0| → s ≤ 0 →
      setCoord0 y (-s) ∈ S := fun hy hs hs0 ↦
    hmem_S_pos hy (by simpa [abs_neg] using hs) (neg_nonneg.mpr hs0)
  have hodd_bd : ∀ {y : E} {s : ℝ}, y ∈ ball (0 : E) R → |s| ≤ |y 0| →
      ‖oddForcing f (setCoord0 y s)‖ ≤ M := by
    intro y s hy hs
    by_cases h0 : 0 ≤ s
    · rw [oddForcing_of_nonneg _ (by rwa [setCoord0_apply_zero])]
      exact hM _ (hmem_S_pos hy hs h0)
    · push Not at h0
      rw [oddForcing_of_neg _ (by rwa [setCoord0_apply_zero]), refl0_setCoord0, norm_neg]
      exact hM _ (hmem_S_neg hy hs h0.le)
  have habs_uIoc : ∀ {a b c s : ℝ}, |a| ≤ c → |b| ≤ c → s ∈ uIoc a b → |s| ≤ c :=
    fun ha hb hs ↦ by
      rw [mem_uIoc] at hs; rw [abs_le]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1],
          by linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]⟩
  have hset_cont : ∀ y : E, Continuous (setCoord0 y) := fun y ↦ by
    rw [setCoord0_eq_add_smul_e0]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hint_seg : ∀ (y : E), y ∈ ball (0 : E) R →
      ∀ a b : ℝ, |a| ≤ |y 0| → |b| ≤ |y 0| →
      IntervalIntegrable (fun s ↦ oddForcing f (setCoord0 y s)) volume a b := by
    intro y hy a b ha hb
    have hcont_pos : ContinuousOn (fun s ↦ f (setCoord0 y s)) (Icc 0 |y 0|) :=
      hf.continuousOn.comp (hset_cont y).continuousOn fun s hs ↦
        hmem_S_pos hy (abs_le.mpr ⟨by linarith [hs.1, abs_nonneg (y 0)], hs.2⟩) hs.1
    have hcont_neg : ContinuousOn (fun s ↦ -f (setCoord0 y (-s))) (Icc (-|y 0|) 0) :=
      (hcont_pos.comp continuous_neg.continuousOn
        fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg
    have hmeas_sum : AEStronglyMeasurable
        (fun s ↦ (Icc 0 |y 0|).indicator (fun t ↦ f (setCoord0 y t)) s +
          (Ico (-|y 0|) 0).indicator (fun t ↦ -f (setCoord0 y (-t))) s) volume :=
      ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hcont_pos.aestronglyMeasurable measurableSet_Icc)).add
        ((aestronglyMeasurable_indicator_iff measurableSet_Ico).mpr
          ((hcont_neg.mono Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico))
    have hmeas : AEStronglyMeasurable (fun s ↦ oddForcing f (setCoord0 y s))
        (volume.restrict (uIoc a b)) := by
      refine (hmeas_sum.mono_measure Measure.restrict_le_self).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      have hs_abs : |s| ≤ |y 0| := habs_uIoc ha hb hs
      rcases le_or_gt 0 s with hs0 | hs0
      · have hm1 : s ∈ Icc 0 |y 0| := ⟨hs0, (abs_le.mp hs_abs).2⟩
        have hm2 : s ∉ Ico (-|y 0|) 0 := fun h ↦ not_le.mpr h.2 hs0
        rw [indicator_of_mem hm1, indicator_of_notMem hm2, add_zero,
          oddForcing_of_nonneg _ (by rwa [setCoord0_apply_zero])]
      · have hm1 : s ∉ Icc 0 |y 0| := fun h ↦ not_lt.mpr h.1 hs0
        have hm2 : s ∈ Ico (-|y 0|) 0 := ⟨(abs_le.mp hs_abs).1, hs0⟩
        rw [indicator_of_notMem hm1, indicator_of_mem hm2, zero_add,
          oddForcing_of_neg _ (by rwa [setCoord0_apply_zero]), refl0_setCoord0]
    have hbd_ae : ∀ᵐ s ∂volume.restrict (uIoc a b), ‖oddForcing f (setCoord0 y s)‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      exact hodd_bd hy (habs_uIoc ha hb hs)
    exact ⟨Integrable.of_bound (hmeas.mono_set Ioc_subset_uIoc) M
        (ae_mono (Measure.restrict_mono Ioc_subset_uIoc le_rfl) hbd_ae),
      Integrable.of_bound (hmeas.mono_set Ioc_subset_uIoc') M
        (ae_mono (Measure.restrict_mono Ioc_subset_uIoc' le_rfl) hbd_ae)⟩
  let G0 : E → ℝ := fun y ↦ -(∫ s in (0 : ℝ)..(y 0), oddForcing f (setCoord0 y s))
  have hG_eq : oddForcingPotential f = fun y ↦ G0 y • e0 := rfl
  have hG0_same : ∀ a ∈ ball (0 : E) R, ∀ b ∈ ball (0 : E) R, |a 0| ≤ |b 0| →
      |G0 b - G0 a| ≤ (M + R * L) * ‖b - a‖ := by
    intro a ha b hb hab
    have ha0_abs : |a 0| ≤ R := (abs_coord_le_norm a 0).trans (mem_ball_zero_iff.mp ha).le
    have hsplit : ∫ s in (0 : ℝ)..(b 0), oddForcing f (setCoord0 b s) =
        (∫ s in (0 : ℝ)..(a 0), oddForcing f (setCoord0 b s)) +
          ∫ s in (a 0)..(b 0), oddForcing f (setCoord0 b s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_seg b hb 0 (a 0) (by simp) hab)
        (hint_seg b hb (a 0) (b 0) hab le_rfl)).symm
    have hdiff_eq : G0 b - G0 a =
        -((∫ s in (a 0)..(b 0), oddForcing f (setCoord0 b s)) +
          ∫ s in (0 : ℝ)..(a 0),
            (oddForcing f (setCoord0 b s) - oddForcing f (setCoord0 a s))) := by
      dsimp only [G0]
      rw [hsplit, intervalIntegral.integral_sub
        (hint_seg b hb 0 (a 0) (by simp) hab)
        (hint_seg a ha 0 (a 0) (by simp) le_rfl)]
      ring
    have hterm1 : |∫ s in (a 0)..(b 0), oddForcing f (setCoord0 b s)| ≤ M * ‖b - a‖ :=
      calc |∫ s in (a 0)..(b 0), oddForcing f (setCoord0 b s)|
          ≤ M * |b 0 - a 0| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
                hodd_bd hb (habs_uIoc hab le_rfl hs)
        _ ≤ M * ‖b - a‖ := mul_le_mul_of_nonneg_left (abs_coord_le_norm (b - a) 0) hM_nn
    have hterm2 : |∫ s in (0 : ℝ)..(a 0),
        (oddForcing f (setCoord0 b s) - oddForcing f (setCoord0 a s))| ≤
          R * L * ‖b - a‖ := by
      have hbd : ∀ s ∈ uIoc (0 : ℝ) (a 0),
          ‖oddForcing f (setCoord0 b s) - oddForcing f (setCoord0 a s)‖ ≤ L * ‖b - a‖ := by
        intro s hs
        have hs_a : |s| ≤ |a 0| := habs_uIoc (by simp) le_rfl hs
        have hs_b : |s| ≤ |b 0| := hs_a.trans hab
        by_cases h0 : 0 ≤ s
        · rw [oddForcing_of_nonneg _ (by rwa [setCoord0_apply_zero]),
            oddForcing_of_nonneg _ (by rwa [setCoord0_apply_zero]), ← dist_eq_norm]
          have hd := (lipschitzOnWith_iff_dist_le_mul.mp hf)
            (setCoord0 b s) (hmem_S_pos hb hs_b h0) (setCoord0 a s) (hmem_S_pos ha hs_a h0)
          rw [dist_eq_norm] at hd
          exact hd.trans (mul_le_mul_of_nonneg_left (norm_setCoord0_sub_setCoord0 a b s) hL_nn)
        · push Not at h0
          rw [oddForcing_of_neg _ (by rwa [setCoord0_apply_zero]),
            oddForcing_of_neg _ (by rwa [setCoord0_apply_zero]),
            refl0_setCoord0, refl0_setCoord0, neg_sub_neg, ← dist_eq_norm]
          have hd := (lipschitzOnWith_iff_dist_le_mul.mp hf)
            (setCoord0 a (-s)) (hmem_S_neg ha hs_a h0.le)
            (setCoord0 b (-s)) (hmem_S_neg hb hs_b h0.le)
          rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (setCoord0 a (-s)) (setCoord0 b (-s))] at hd
          exact hd.trans
            (mul_le_mul_of_nonneg_left (norm_setCoord0_sub_setCoord0 a b (-s)) hL_nn)
      calc |∫ s in (0 : ℝ)..(a 0),
            (oddForcing f (setCoord0 b s) - oddForcing f (setCoord0 a s))|
          ≤ (L * ‖b - a‖) * |a 0 - 0| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = |a 0| * L * ‖b - a‖ := by rw [sub_zero]; ring
        _ ≤ R * L * ‖b - a‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha0_abs hL_nn) (norm_nonneg _)
    rw [hdiff_eq, abs_neg]
    exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans (by ring_nf; exact le_rfl))
  have hG0_lip : LipschitzOnWith (M + R * L).toNNReal G0 (ball (0 : E) R) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y hy x hx
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    rcases le_total |x 0| |y 0| with hxy | hyx
    · exact hG0_same x hx y hy hxy
    · rw [abs_sub_comm, norm_sub_rev]; exact hG0_same y hy x hx hyx
  have he0_norm : ‖(e0 (n := n))‖ = 1 := by simp [e0]
  have hG_lip : LipschitzOnWith (M + R * L).toNNReal (oddForcingPotential f)
      (ball (0 : E) R) := by
    have hG0' := lipschitzOnWith_iff_dist_le_mul.mp hG0_lip
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y hy x hx
    rw [hG_eq, dist_eq_norm, ← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
      ← Real.dist_eq]
    exact hG0' y hy x hx
  refine ⟨(M + R * L).toNNReal, hG_lip, fun φ ↦ ?_⟩
  let B : Opens E := ⟨ball (0 : E) R, isOpen_ball⟩
  have hloc : LocallyLipschitzOn (B : Set E) G0 := fun x _ ↦
    ⟨(M + R * L).toNNReal, B, self_mem_nhdsWithin, hG0_lip⟩
  have hae_deriv : ∀ᵐ y ∂volume, y ∈ (B : Set E) →
      HasLineDerivAt ℝ G0 (-oddForcing f y) y e0 := by
    have hae0 : ∀ᵐ (y : E) ∂volume, y 0 ≠ 0 := by
      rw [ae_iff]; simpa using volume_hyperplane0 (n := n)
    filter_upwards [hae0] with y hy0 hyB
    have hderiv_at : HasDerivAt (fun t : ℝ ↦ G0 (y + t • (e0 : E))) (-oddForcing f y) 0 := by
      have heq_t : (fun t : ℝ ↦ G0 (y + t • (e0 : E))) =
          fun t ↦ -(∫ s in (0 : ℝ)..(y 0 + t), oddForcing f (setCoord0 y s)) := by
        ext t
        have hcoord : ∀ s, setCoord0 (y + t • (e0 : E)) s = setCoord0 y s := fun s ↦ by
          ext j; by_cases hj : j = 0 <;> simp [E, setCoord0, e0, hj]
        have hy0t : (y + t • (e0 : E)) 0 = y 0 + t := by simp [E, e0]
        dsimp only [G0]; rw [hy0t]; simp only [hcoord]
      rw [heq_t]
      have hopen_nbhd : IsOpen ((setCoord0 y) ⁻¹' ball (0 : E) R ∩ {s : ℝ | s ≠ 0}) :=
        (isOpen_ball.preimage (hset_cont y)).inter isOpen_ne
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen_nbhd (y 0)
        ⟨by rwa [mem_preimage, setCoord0_self], hy0⟩
      have hev_cont : ContinuousOn (fun s ↦ oddForcing f (setCoord0 y s)) (ball (y 0) ε) := by
        rcases lt_or_gt_of_ne hy0 with hneg | hpos
        · have hsub_Iio : ball (y 0) ε ⊆ Iio 0 := fun s hs ↦ by
            by_contra hge
            exact (hε_sub (by
              rw [Metric.mem_ball, Real.dist_eq] at hs ⊢
              rw [zero_sub, abs_neg, abs_of_neg hneg]
              linarith [(abs_lt.mp hs).2, not_lt.mp hge])).2 rfl
          have hcont_neg : ContinuousOn (fun s ↦ -f (setCoord0 y (-s))) (ball (y 0) ε) :=
            (hf.continuousOn.comp ((hset_cont y).comp continuous_neg).continuousOn fun s hs ↦ by
              have hnorm : ‖setCoord0 y (-s)‖ = ‖setCoord0 y s‖ := by
                rw [← refl0_setCoord0, refl0.norm_map]
              have hs_neg : s < 0 := hsub_Iio hs
              exact ⟨by simpa [mem_ball_zero_iff, hnorm] using mem_ball_zero_iff.mp (hε_sub hs).1,
                show 0 ≤ setCoord0 y (-s) 0 by rw [setCoord0_apply_zero]; linarith⟩).neg
          exact hcont_neg.congr fun s hs ↦ by
            rw [oddForcing_of_neg _ (by rw [setCoord0_apply_zero]; exact hsub_Iio hs),
              refl0_setCoord0]
        · have hsub_Ioi : ball (y 0) ε ⊆ Ioi 0 := fun s hs ↦ by
            by_contra hle
            exact (hε_sub (by
              rw [Metric.mem_ball, Real.dist_eq] at hs ⊢
              rw [zero_sub, abs_neg, abs_of_pos hpos]
              linarith [(abs_lt.mp hs).1, not_lt.mp hle])).2 rfl
          have hcont_pos : ContinuousOn (fun s ↦ f (setCoord0 y s)) (ball (y 0) ε) :=
            hf.continuousOn.comp (hset_cont y).continuousOn fun s hs ↦
              ⟨(hε_sub hs).1, show 0 ≤ setCoord0 y s 0 by
                rw [setCoord0_apply_zero]; exact (show 0 < s from hsub_Ioi hs).le⟩
          exact hcont_pos.congr fun s hs ↦ by
            rw [oddForcing_of_nonneg _ (by
              rw [setCoord0_apply_zero]; exact (show 0 < s from hsub_Ioi hs).le)]
      have hftc := intervalIntegral.integral_hasDerivAt_right
        (hint_seg y hyB 0 (y 0) (by simp) le_rfl)
        ⟨ball (y 0) ε, Metric.ball_mem_nhds _ hε_pos,
          hev_cont.aestronglyMeasurable isOpen_ball.measurableSet⟩
        (hev_cont.continuousAt (Metric.ball_mem_nhds _ hε_pos))
      have hlin : HasDerivAt (fun t : ℝ ↦ y 0 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (y 0)
      have hftc' : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, oddForcing f (setCoord0 y s))
          (oddForcing f (setCoord0 y (y 0))) (y 0 + 0) := by simpa using hftc
      have hcomp := (hftc'.comp (0 : ℝ) hlin).neg
      rw [mul_one, setCoord0_self] at hcomp
      exact hcomp
    exact hderiv_at
  have hwld := hloc.hasWeakLineDerivOn hae_deriv
  have hibp := hwld.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hlhs : ∫ y in ball (0 : E) R,
      ⟪oddForcingPotential f y, ∇ (φ : E → ℝ) y⟫_ℝ =
      ∫ y, lineDeriv ℝ (φ : E → ℝ) y e0 • G0 y := by
    have hr : ∫ y, lineDeriv ℝ (φ : E → ℝ) y e0 • G0 y =
        ∫ y in ball (0 : E) R, lineDeriv ℝ (φ : E → ℝ) y e0 • G0 y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      have hnot : y ∉ tsupport (φ : E → ℝ) := fun hm ↦ hy (φ.tsupport_subset hm)
      have hev : (φ : E → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset ((isClosed_tsupport (φ : E → ℝ)).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      have hld0 : lineDeriv ℝ (φ : E → ℝ) y e0 = 0 := by
        rw [(φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, hev.fderiv_eq,
          fderiv_const_apply, zero_apply]
      rw [hld0, zero_smul]
    rw [hr]
    refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
    rw [hG_eq, inner_smul_left, conj_trivial, smul_eq_mul, mul_comm,
      (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv,
      ← InnerProductSpace.toDual_symm_apply, real_inner_comm]
    rfl
  have hrhs : -∫ y, (φ : E → ℝ) y • (-oddForcing f y) =
      ∫ y in ball (0 : E) R, oddForcing f y * (φ : E → ℝ) y := by
    have hr : ∫ y, (φ : E → ℝ) y • (-oddForcing f y) =
        ∫ y in ball (0 : E) R, (φ : E → ℝ) y • (-oddForcing f y) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        have hnot : y ∉ tsupport (φ : E → ℝ) := fun hm ↦ hy (φ.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]).symm
    rw [hr]
    simp only [smul_eq_mul, mul_neg, integral_neg, neg_neg]
    refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ mul_comm _ _
  exact hlhs.trans (hibp.trans hrhs)

/-! ### Section 2: Tubular boundary-flattening diffeomorphism at $Q \in \partial D$ -/

/-- Explicit orthonormal frame `{θ₀, τ₁, τ₂}` in `Euclid3` extending any unit vector `θ₀`. -/
private lemma exists_orthonormal_frame {θ₀ : Euclid3} (hθ₀ : ‖θ₀‖ = 1) :
    ∃ τ₁ τ₂ : Euclid3,
      ‖τ₁‖ = 1 ∧ ‖τ₂‖ = 1 ∧
      ⟪θ₀, τ₁⟫_ℝ = 0 ∧ ⟪θ₀, τ₂⟫_ℝ = 0 ∧ ⟪τ₁, τ₂⟫_ℝ = 0 := by
  let v : Euclid3 := if |θ₀ 0| ≤ 3 / 4 then EuclideanSpace.single 0 1
    else EuclideanSpace.single 1 1
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; split_ifs <;> simp
  have hθ_sq : θ₀ 0 ^ 2 + θ₀ 1 ^ 2 + θ₀ 2 ^ 2 = 1 := by
    have h1 : ‖θ₀‖ ^ 2 = 1 := by rw [hθ₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hv_inner : |⟪v, θ₀⟫_ℝ| ≤ 3 / 4 := by
    dsimp only [v]
    split_ifs with h
    · simpa [EuclideanSpace.inner_single_left] using h
    · push Not at h
      have h0sq : (3 / 4 : ℝ) ^ 2 < θ₀ 0 ^ 2 := by nlinarith [sq_abs (θ₀ 0)]
      have h1sq : θ₀ 1 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [sq_nonneg (θ₀ 2)]
      have h1abs : |θ₀ 1| ≤ 3 / 4 := by
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt h1sq).trans_eq (Real.sqrt_sq (by norm_num))
      simpa [EuclideanSpace.inner_single_left] using h1abs
  let u₁ : Euclid3 := v - ⟪v, θ₀⟫_ℝ • θ₀
  have hu₁_orth : ⟪θ₀, u₁⟫_ℝ = 0 := by
    simp only [u₁, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hθ₀, one_pow,
      mul_one, real_inner_comm v θ₀, sub_self]
  have hu₁_norm_sq : ‖u₁‖ ^ 2 = 1 - ⟪v, θ₀⟫_ℝ ^ 2 := by
    rw [show u₁ = v - ⟪v, θ₀⟫_ℝ • θ₀ from rfl, norm_sub_sq_real, hv_norm, norm_smul, hθ₀,
      mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]; ring
  have hu₁_pos : 0 < ‖u₁‖ := by
    have : (0 : ℝ) < ‖u₁‖ ^ 2 := by
      rw [hu₁_norm_sq]
      nlinarith [sq_abs ⟪v, θ₀⟫_ℝ, abs_nonneg ⟪v, θ₀⟫_ℝ]
    exact pos_of_mul_pos_left (by simpa [sq] using this) (norm_nonneg u₁)
  let τ₁ : Euclid3 := ‖u₁‖⁻¹ • u₁
  have hτ₁_norm : ‖τ₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₁_pos.le), inv_mul_cancel₀ hu₁_pos.ne']
  have hθτ₁ : ⟪θ₀, τ₁⟫_ℝ = 0 := by rw [inner_smul_right, hu₁_orth, mul_zero]
  let τ₂ : Euclid3 := WithLp.toLp 2 ![θ₀ 1 * τ₁ 2 - θ₀ 2 * τ₁ 1,
    θ₀ 2 * τ₁ 0 - θ₀ 0 * τ₁ 2, θ₀ 0 * τ₁ 1 - θ₀ 1 * τ₁ 0]
  have hτ₁_sq : τ₁ 0 ^ 2 + τ₁ 1 ^ 2 + τ₁ 2 ^ 2 = 1 := by
    have h1 : ‖τ₁‖ ^ 2 = 1 := by rw [hτ₁_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hdot0 : θ₀ 0 * τ₁ 0 + θ₀ 1 * τ₁ 1 + θ₀ 2 * τ₁ 2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hθτ₁
    simpa [mul_comm] using hθτ₁
  have hτ₂_norm : ‖τ₂‖ = 1 := by
    have hsq : ‖τ₂‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [τ₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      have hlag : (θ₀ 1 * τ₁ 2 - θ₀ 2 * τ₁ 1) ^ 2 + (θ₀ 2 * τ₁ 0 - θ₀ 0 * τ₁ 2) ^ 2 +
          (θ₀ 0 * τ₁ 1 - θ₀ 1 * τ₁ 0) ^ 2 =
          (θ₀ 0 ^ 2 + θ₀ 1 ^ 2 + θ₀ 2 ^ 2) * (τ₁ 0 ^ 2 + τ₁ 1 ^ 2 + τ₁ 2 ^ 2) -
          (θ₀ 0 * τ₁ 0 + θ₀ 1 * τ₁ 1 + θ₀ 2 * τ₁ 2) ^ 2 := by ring
      rw [hlag, hθ_sq, hτ₁_sq, hdot0]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hθτ₂ : ⟪θ₀, τ₂⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [τ₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, star_trivial]; ring
  have hτ₁τ₂ : ⟪τ₁, τ₂⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [τ₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, star_trivial]; ring
  exact ⟨τ₁, τ₂, hτ₁_norm, hτ₂_norm, hθτ₁, hθτ₂, hτ₁τ₂⟩

/-- If an invertible linear map `M` on `Euclid3` satisfies `‖M e₀‖ = 1` and `M e₀ ⊥ M e₁, M e₂`,
then its pullback principal matrix `|det M| • M⁻¹ M⁻ᵀ` commutes with `reflM`. -/
private lemma reflMat_mul_pullbackPrincipal_mul_reflMat {Φ : Euclid3 → Euclid3} {y : Euclid3}
    (hdet : (fderiv ℝ Φ y).det ≠ 0)
    (he0_norm : ‖fderiv ℝ Φ y e0‖ = 1)
    (horth : ∀ j : Fin 3, j ≠ 0 →
      ⟪fderiv ℝ Φ y (EuclideanSpace.single j 1), fderiv ℝ Φ y e0⟫_ℝ = 0) :
    reflM * TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) y * reflM =
      TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) y := by
  set L : Euclid3 →L[ℝ] Euclid3 := fderiv ℝ Φ y
  set M : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L
  have hLM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = L := StarAlgEquiv.apply_symm_apply _ _
  have hMdet : M.det ≠ 0 := by
    rwa [← Matrix.det_toEuclideanCLM, hLM]
  have hA_eq : TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) y =
      |L.det| • (M⁻¹ * M⁻¹ᵀ) := by
    rw [TauCeti.PDE.pullbackPrincipal_apply, Matrix.mul_one]
  set G : Matrix (Fin 3) (Fin 3) ℝ := Mᵀ * M
  have hG_inv : G * (M⁻¹ * M⁻¹ᵀ) = 1 := by
    calc (Mᵀ * M) * (M⁻¹ * M⁻¹ᵀ) = Mᵀ * (M * M⁻¹) * M⁻¹ᵀ := by simp [Matrix.mul_assoc]
      _ = Mᵀ * M⁻¹ᵀ := by
        rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet), Matrix.mul_one]
      _ = (M⁻¹ * M)ᵀ := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet), Matrix.transpose_one]
  have hG_e0 : Matrix.toEuclideanCLM (𝕜 := ℝ) G e0 = e0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    have hGw : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G e0, w⟫_ℝ = ⟪L e0, L w⟫_ℝ := by
      have hGclm : Matrix.toEuclideanCLM (𝕜 := ℝ) G = L.adjoint ∘L L := by
        have hMt : Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ = L.adjoint := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM, hLM]
        change Matrix.toEuclideanCLM (𝕜 := ℝ) (Mᵀ * M) = L.adjoint ∘L L
        rw [map_mul, hMt, hLM]; rfl
      rw [hGclm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [hGw]
    have hw_exp : w = ∑ j : Fin 3, w j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    rw [hw_exp, map_sum, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right, inner_smul_right]
    by_cases hj : j = 0
    · subst hj
      change w 0 * ⟪L e0, L e0⟫_ℝ = w 0 * ⟪e0, e0⟫_ℝ
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he0_norm,
        show ‖e0‖ = 1 by simp [e0]]
    · rw [real_inner_comm, horth j hj, mul_zero]
      have h0j : ⟪e0, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
        simp [e0, EuclideanSpace.inner_single_right, Ne.symm hj]
      rw [h0j, mul_zero]
  set B : Matrix (Fin 3) (Fin 3) ℝ := M⁻¹ * M⁻¹ᵀ
  have hB_symm : Bᵀ = B := by
    simp [B, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hB_e0 : Matrix.toEuclideanCLM (𝕜 := ℝ) B e0 = e0 := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (G * B) e0 = e0 := by
      rw [hG_inv, map_one]; rfl
    have hGB : Matrix.toEuclideanCLM (𝕜 := ℝ) G (Matrix.toEuclideanCLM (𝕜 := ℝ) B e0) = e0 := by
      simpa [map_mul] using h1
    have hG_inj : Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) G) := by
      have hGdet : G.det ≠ 0 := by simp [G, Matrix.det_mul, Matrix.det_transpose, hMdet]
      intro u v huv
      have hinv := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹) huv
      have hL1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) G) =
          ContinuousLinearMap.id ℝ Euclid3 := by
        change Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) G = 1
        rw [← map_mul, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hGdet), map_one]
      have hu := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T u) hL1
      have hv := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T v) hL1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      exact hu.symm.trans (hinv.trans hv)
    exact hG_inj (hGB.trans hG_e0.symm)
  have hRBR : reflM * B * reflM = B := by
    apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
    apply ContinuousLinearMap.ext; intro v
    have hv_exp : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    rw [hv_exp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (reflM * B * reflM) =
        refl0.toContinuousLinearMap ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) B ∘L
          refl0.toContinuousLinearMap := by
      rw [map_mul, map_mul, toEuclideanCLM_reflMat]; rfl
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (reflM * B * reflM) (EuclideanSpace.single j 1) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) B (EuclideanSpace.single j 1)
    rw [hmul]
    by_cases hj : j = 0
    · subst hj
      change refl0 (Matrix.toEuclideanCLM (𝕜 := ℝ) B (refl0 e0)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) B e0
      have hre0 : refl0 (e0 : Euclid3) = -(e0 : Euclid3) := by
        ext i; fin_cases i <;> simp [e0, refl0, setCoord0]
      rw [hre0, map_neg, hB_e0, map_neg, hre0, neg_neg]
    · set ej : Euclid3 := EuclideanSpace.single j (1 : ℝ)
      change refl0 (Matrix.toEuclideanCLM (𝕜 := ℝ) B (refl0 ej)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) B ej
      have hrej : refl0 ej = ej := refl0_eq_self_of_zero (by
        simp [ej, Ne.symm hj])
      rw [hrej]
      refine refl0_eq_self_of_zero ?_
      have h0 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B ej, e0⟫_ℝ = 0 := by
        have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) B).adjoint =
            Matrix.toEuclideanCLM (𝕜 := ℝ) B := by
          rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hB_symm]
        rw [← ContinuousLinearMap.adjoint_inner_right, hadj, hB_e0]
        simp [ej, e0, EuclideanSpace.inner_single_left, hj]
      simpa [e0, EuclideanSpace.inner_single_right] using h0
  rw [hA_eq, Matrix.mul_smul, Matrix.smul_mul, hRBR]

/-- Bundle for a local tubular boundary-flattening chart at $Q \in \partial D$. -/
public structure TubularChart (D : SmoothStarDomain) (Q : Euclid3) where
  /-- Chart radius scale $\delta > 0$. -/
  δ : ℝ
  hδ_pos : 0 < δ
  /-- Forward boundary-flattening map $\Phi : B(0, 4\delta) \to U$. -/
  Φ : Euclid3 → Euclid3
  /-- Inverse chart map $\Psi : U \to B(0, 4\delta)$. -/
  Ψ : Euclid3 → Euclid3
  /-- Open neighborhood $U \ni Q$ in $\mathbb{R}^3$. -/
  U : Opens Euclid3
  hΦ_cd : ContDiff ℝ ∞ Φ
  hΦ0 : Φ 0 = Q
  hQ_U : Q ∈ (U : Set Euclid3)
  hmaps_Φ : MapsTo Φ (ball (0 : Euclid3) (4 * δ)) U
  hmaps_Ψ : MapsTo Ψ U (ball (0 : Euclid3) (4 * δ))
  hleft : LeftInvOn Ψ Φ (ball (0 : Euclid3) (4 * δ))
  hright : RightInvOn Ψ Φ U
  hΨ_cd : ContDiffOn ℝ ∞ Ψ U
  /-- Upper derivative norm bound for $\Phi$ on $B(0, 4\delta)$. -/
  LΦ : ℝ
  /-- Upper derivative norm bound for $\Psi$ on $U$. -/
  LΨ : ℝ
  /-- Lower Jacobian determinant bound for $\Phi$ on $B(0, 4\delta)$. -/
  cΦ : ℝ
  /-- Lower Jacobian determinant bound for $\Psi$ on $U$. -/
  cΨ : ℝ
  hcΦ_pos : 0 < cΦ
  hcΨ_pos : 0 < cΨ
  hLΦ : ∀ y ∈ ball (0 : Euclid3) (4 * δ), ‖fderiv ℝ Φ y‖ ≤ LΦ
  hLΨ : ∀ x ∈ (U : Set Euclid3), ‖fderiv ℝ Ψ x‖ ≤ LΨ
  hdetΦ : ∀ y ∈ ball (0 : Euclid3) (4 * δ), cΦ ≤ |(fderiv ℝ Φ y).det|
  hdetΨ : ∀ x ∈ (U : Set Euclid3), cΨ ≤ |(fderiv ℝ Ψ x).det|
  hopen_iff : ∀ y ∈ ball (0 : Euclid3) (4 * δ), Φ y ∈ D.openSet ↔ 0 < y 0
  hbdry_iff : ∀ y ∈ ball (0 : Euclid3) (4 * δ), Φ y ∈ frontier D.openSet ↔ y 0 = 0
  hblk : ∀ y ∈ ball (0 : Euclid3) (4 * δ), y 0 = 0 →
    reflM * TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) y * reflM =
      TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) y

private noncomputable def tubularParam (D : SmoothStarDomain) (θ₀ τ₁ τ₂ : Euclid3) :
    Euclid3 → Euclid3 :=
  fun y ↦
    let p := θ₀ + y 1 • τ₁ + y 2 • τ₂
    (D.ρ p / ‖p‖) • p

private noncomputable def tubularMap (D : SmoothStarDomain) (θ₀ τ₁ τ₂ : Euclid3) :
    Euclid3 → Euclid3 :=
  fun y ↦ tubularParam D θ₀ τ₁ τ₂ y - y 0 • D.outwardNormal (tubularParam D θ₀ τ₁ τ₂ y)

private lemma hasDerivAt_add_smul_zero (y v : Euclid3) :
    HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const v
    rwa [one_smul] at h
  exact h1.const_add y

private lemma contDiff_affine_plane (θ₀ τ₁ τ₂ : Euclid3) :
    ContDiff ℝ ∞ (fun y : Euclid3 ↦ θ₀ + y 1 • τ₁ + y 2 • τ₂) := by
  let L : Euclid3 →L[ℝ] Euclid3 :=
    (EuclideanSpace.proj (1 : Fin 3)).smulRight τ₁ +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight τ₂
  have heq : (fun y : Euclid3 ↦ θ₀ + y 1 • τ₁ + y 2 • τ₂) = fun y ↦ θ₀ + L y := by
    funext y; ext i; simp [L, add_assoc]
  rw [heq]
  exact contDiff_const.add L.contDiff

private lemma affine_plane_ne_zero {θ₀ τ₁ τ₂ : Euclid3}
    (hθ₀_norm : ‖θ₀‖ = 1) (hτ₁ : ‖τ₁‖ = 1) (hτ₂ : ‖τ₂‖ = 1)
    (hθτ₁ : ⟪θ₀, τ₁⟫_ℝ = 0) (hθτ₂ : ⟪θ₀, τ₂⟫_ℝ = 0) (hτ₁τ₂ : ⟪τ₁, τ₂⟫_ℝ = 0)
    (y : Euclid3) : θ₀ + y 1 • τ₁ + y 2 • τ₂ ≠ 0 := by
  have h1 : ⟪θ₀, y 1 • τ₁ + y 2 • τ₂⟫_ℝ = 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hθτ₁, hθτ₂]; ring
  have h2 : ‖y 1 • τ₁ + y 2 • τ₂‖ ^ 2 = y 1 ^ 2 + y 2 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hτ₁, hτ₂, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      inner_smul_right, hτ₁τ₂]; ring
  have h3 : ‖θ₀ + y 1 • τ₁ + y 2 • τ₂‖ ^ 2 = 1 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [show θ₀ + y 1 • τ₁ + y 2 • τ₂ = θ₀ + (y 1 • τ₁ + y 2 • τ₂) by abel, norm_add_sq_real,
      hθ₀_norm, one_pow, h1, h2]; ring
  intro h0; rw [h0, norm_zero] at h3; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]

private lemma tubularParam_basic (D : SmoothStarDomain) {Q θ₀ τ₁ τ₂ : Euclid3}
    (hQ : Q ∈ frontier D.openSet) (hθ₀ : θ₀ = ‖Q‖⁻¹ • Q) (hθ₀_norm : ‖θ₀‖ = 1)
    (hτ₁ : ‖τ₁‖ = 1) (hτ₂ : ‖τ₂‖ = 1)
    (hθτ₁ : ⟪θ₀, τ₁⟫_ℝ = 0) (hθτ₂ : ⟪θ₀, τ₂⟫_ℝ = 0) (hτ₁τ₂ : ⟪τ₁, τ₂⟫_ℝ = 0) :
    let γ := tubularParam D θ₀ τ₁ τ₂
    ContDiff ℝ ∞ γ ∧ (∀ y, γ y ≠ 0) ∧ (∀ y, D.gauge (γ y) = 1) ∧ γ 0 = Q ∧
      (∀ y v, ⟪fderiv ℝ γ y v, D.outwardNormal (γ y)⟫_ℝ = 0) := by
  have hQ0 : Q ≠ 0 := D.frontier_subset_compl_zero hQ
  have hQn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  let p : Euclid3 → Euclid3 := fun y ↦ θ₀ + y 1 • τ₁ + y 2 • τ₂
  have hp_cd : ContDiff ℝ ∞ p := contDiff_affine_plane θ₀ τ₁ τ₂
  have hp_ne : ∀ y : Euclid3, p y ≠ 0 :=
    affine_plane_ne_zero hθ₀_norm hτ₁ hτ₂ hθτ₁ hθτ₂ hτ₁τ₂
  have hnp : ContDiff ℝ ∞ (fun y ↦ ‖p y‖) := by
    rw [contDiff_iff_contDiffAt]; intro y
    exact (contDiffAt_norm ℝ (hp_ne y)).comp y hp_cd.contDiffAt
  have hγ_cd : ContDiff ℝ ∞ (tubularParam D θ₀ τ₁ τ₂) :=
    ((D.hρ_contDiffOn.comp_contDiff hp_cd hp_ne).div hnp
      (fun y ↦ norm_ne_zero_iff.mpr (hp_ne y))).smul hp_cd
  have hγ_ne : ∀ y, tubularParam D θ₀ τ₁ τ₂ y ≠ 0 := fun y ↦
    smul_ne_zero (div_pos (D.ρ_pos (hp_ne y)) (norm_pos_iff.mpr (hp_ne y))).ne' (hp_ne y)
  have hγ_gauge : ∀ y, D.gauge (tubularParam D θ₀ τ₁ τ₂ y) = 1 := fun y ↦ by
    have hc : 0 < D.ρ (p y) / ‖p y‖ := div_pos (D.ρ_pos (hp_ne y)) (norm_pos_iff.mpr (hp_ne y))
    change D.gauge ((D.ρ (p y) / ‖p y‖) • p y) = 1
    rw [D.gauge_smul hc, D.gauge_apply, div_mul_div_cancel₀ (norm_pos_iff.mpr (hp_ne y)).ne',
      div_self (D.ρ_pos (hp_ne y)).ne']
  have hγ0 : tubularParam D θ₀ τ₁ τ₂ 0 = Q := by
    have hp0 : p 0 = θ₀ := by simp [p]
    have hρθ : D.ρ θ₀ = ‖Q‖ := by
      rw [hθ₀, D.hρ_hom _ (inv_pos.mpr hQn) Q hQ0, D.norm_eq_ρ_of_mem_frontier hQ]
    change (D.ρ (p 0) / ‖p 0‖) • p 0 = Q
    rw [hp0, hθ₀_norm, div_one, hρθ, hθ₀, smul_smul, mul_inv_cancel₀ hQn.ne', one_smul]
  have hγ_orth : ∀ y v,
      ⟪fderiv ℝ (tubularParam D θ₀ τ₁ τ₂) y v,
        D.outwardNormal (tubularParam D θ₀ τ₁ τ₂ y)⟫_ℝ = 0 := fun y v ↦ by
    have hc : (fun z ↦ D.gauge (tubularParam D θ₀ τ₁ τ₂ z)) = fun _ ↦ (1 : ℝ) :=
      funext hγ_gauge
    have hfd : fderiv ℝ (fun z ↦ D.gauge (tubularParam D θ₀ τ₁ τ₂ z)) y = 0 := by
      rw [hc]; exact fderiv_const_apply (1 : ℝ)
    have hchain := (D.contDiffOn_gauge.differentiableOn (by simp) _ (hγ_ne y)
      |>.differentiableAt (isOpen_compl_singleton.mem_nhds (hγ_ne y))).hasFDerivAt.comp y
      (hγ_cd.differentiable (by simp) y).hasFDerivAt
    have h0 : fderiv ℝ D.gauge (tubularParam D θ₀ τ₁ τ₂ y)
        (fderiv ℝ (tubularParam D θ₀ τ₁ τ₂) y v) = 0 := by
      have := congrArg (fun L : Euclid3 →L[ℝ] ℝ ↦ L v) (hchain.fderiv.symm.trans hfd)
      simpa [ContinuousLinearMap.comp_apply] using this
    rw [D.outwardNormal_apply, inner_smul_right, real_inner_comm, inner_gradReal_eq_fderiv, h0,
      mul_zero]
  exact ⟨hγ_cd, hγ_ne, hγ_gauge, hγ0, hγ_orth⟩

private lemma tubularParam_fderiv_zero (D : SmoothStarDomain) {θ₀ τ₁ τ₂ : Euclid3}
    (hθ₀_norm : ‖θ₀‖ = 1) (hτ₁ : ‖τ₁‖ = 1) (hτ₂ : ‖τ₂‖ = 1)
    (hθτ₁ : ⟪θ₀, τ₁⟫_ℝ = 0) (hθτ₂ : ⟪θ₀, τ₂⟫_ℝ = 0) (hτ₁τ₂ : ⟪τ₁, τ₂⟫_ℝ = 0)
    (hγ_cd : ContDiff ℝ ∞ (tubularParam D θ₀ τ₁ τ₂)) {j : Fin 3} (hj : j ≠ 0) :
    ∃ c : ℝ, fderiv ℝ (tubularParam D θ₀ τ₁ τ₂) 0 (EuclideanSpace.single j 1) =
      D.ρ θ₀ • (if j = 1 then τ₁ else τ₂) + c • θ₀ := by
  set ej : Euclid3 := EuclideanSpace.single j 1
  let p : Euclid3 → Euclid3 := fun y ↦ θ₀ + y 1 • τ₁ + y 2 • τ₂
  have hp_cd : ContDiff ℝ ∞ p := contDiff_affine_plane θ₀ τ₁ τ₂
  have hp_ne : ∀ y : Euclid3, p y ≠ 0 :=
    affine_plane_ne_zero hθ₀_norm hτ₁ hτ₂ hθτ₁ hθτ₂ hτ₁τ₂
  have hnp : ContDiff ℝ ∞ (fun y ↦ ‖p y‖) := by
    rw [contDiff_iff_contDiffAt]; intro y
    exact (contDiffAt_norm ℝ (hp_ne y)).comp y hp_cd.contDiffAt
  let s : ℝ → ℝ := fun t ↦ D.ρ (p (t • ej)) / ‖p (t • ej)‖
  have hs_diff : DifferentiableAt ℝ s 0 := by
    have hline_d : DifferentiableAt ℝ (fun t : ℝ ↦ t • ej) 0 :=
      (differentiableAt_id (x := (0 : ℝ))).smul_const ej
    have hρp : ContDiff ℝ ∞ (fun y ↦ D.ρ (p y)) :=
      D.hρ_contDiffOn.comp_contDiff hp_cd hp_ne
    have hρd : DifferentiableAt ℝ (fun t : ℝ ↦ D.ρ (p (t • ej))) 0 :=
      DifferentiableAt.comp (f := fun t : ℝ ↦ t • ej) (g := fun y ↦ D.ρ (p y)) 0
        (hρp.differentiable (by simp) ((0 : ℝ) • ej)) hline_d
    have hnd : DifferentiableAt ℝ (fun t : ℝ ↦ ‖p (t • ej)‖) 0 :=
      DifferentiableAt.comp (f := fun t : ℝ ↦ t • ej) (g := fun y ↦ ‖p y‖) 0
        (hnp.differentiable (by simp) ((0 : ℝ) • ej)) hline_d
    exact hρd.div hnd (by simp [p, hθ₀_norm])
  have hp_deriv : HasDerivAt (fun t : ℝ ↦ p (t • ej)) (if j = 1 then τ₁ else τ₂) 0 := by
    have heq : (fun t : ℝ ↦ p (t • ej)) = fun t ↦ θ₀ + t • (if j = 1 then τ₁ else τ₂) := by
      funext t; fin_cases j
      · exact absurd rfl hj
      · simp [p, ej]
      · simp [p, ej]
    rw [heq]; exact hasDerivAt_add_smul_zero θ₀ (if j = 1 then τ₁ else τ₂)
  have hprod := hs_diff.hasDerivAt.smul hp_deriv
  have hline : HasDerivAt (fun t : ℝ ↦ t • ej) ej 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const ej; rwa [one_smul] at h
  have hfd0 : HasFDerivAt (tubularParam D θ₀ τ₁ τ₂)
      (fderiv ℝ (tubularParam D θ₀ τ₁ τ₂) 0) ((0 : ℝ) • ej) := by
    rw [zero_smul]; exact (hγ_cd.differentiable (by simp) 0).hasFDerivAt
  have h2 := hfd0.comp_hasDerivAt (0 : ℝ) hline
  have hγ_eq : (tubularParam D θ₀ τ₁ τ₂ ∘ fun t : ℝ ↦ t • ej) = fun t ↦ s t • p (t • ej) := by
    funext t; simp [tubularParam, p, s]
  rw [hγ_eq] at h2
  have huniq := h2.unique hprod
  have hs0 : s 0 = D.ρ θ₀ := by simp [s, p, hθ₀_norm]
  have hp0 : p ((0 : ℝ) • ej) = θ₀ := by simp [p]
  exact ⟨deriv s 0, by rw [huniq, hs0, hp0, add_comm]⟩

private lemma exists_tubularMap_props (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) :
    ∃ Φ : Euclid3 → Euclid3,
      ContDiff ℝ ∞ Φ ∧
      Φ 0 = Q ∧
      (∀ y : Euclid3, y 0 = 0 → D.gauge (Φ y) = 1) ∧
      (∀ y : Euclid3, ‖fderiv ℝ Φ y e0‖ = 1) ∧
      fderiv ℝ Φ 0 e0 = -D.outwardNormal Q ∧
      (∀ y : Euclid3, y 0 = 0 → ∀ j : Fin 3, j ≠ 0 →
        ⟪fderiv ℝ Φ y (EuclideanSpace.single j 1), fderiv ℝ Φ y e0⟫_ℝ = 0) ∧
      LinearMap.ker (fderiv ℝ Φ 0).toLinearMap = ⊥ := by
  have hQ0 : Q ≠ 0 := D.frontier_subset_compl_zero hQ
  have hQn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  obtain ⟨θ₀, hθ₀_def⟩ : ∃ θ₀ : Euclid3, θ₀ = ‖Q‖⁻¹ • Q := ⟨_, rfl⟩
  have hθ₀_norm : ‖θ₀‖ = 1 := by
    rw [hθ₀_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQn.le), inv_mul_cancel₀ hQn.ne']
  obtain ⟨τ₁, τ₂, hτ₁, hτ₂, hθτ₁, hθτ₂, hτ₁τ₂⟩ := exists_orthonormal_frame hθ₀_norm
  obtain ⟨hγ_cd, hγ_ne, hγ_gauge, hγ0, hγ_orth⟩ :=
    tubularParam_basic D (θ₀ := θ₀) hQ hθ₀_def hθ₀_norm hτ₁ hτ₂ hθτ₁ hθτ₂ hτ₁τ₂
  let γ := tubularParam D θ₀ τ₁ τ₂
  let Φ := tubularMap D θ₀ τ₁ τ₂
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    hγ_cd.sub ((EuclideanSpace.proj (0 : Fin 3)).contDiff.smul
      (D.contDiffOn_outwardNormal.comp_contDiff hγ_cd hγ_ne))
  have hΦ0 : Φ 0 = Q := by
    change tubularParam D θ₀ τ₁ τ₂ 0 - (0 : Euclid3) 0 • D.outwardNormal (γ 0) = Q
    rw [hγ0]; simp
  have hΦ_bdry : ∀ y : Euclid3, y 0 = 0 → Φ y = γ y := fun y hy ↦ by
    change γ y - y 0 • D.outwardNormal (γ y) = γ y
    rw [hy, zero_smul, sub_zero]
  have hΦ_fderiv_e0 : ∀ y : Euclid3, fderiv ℝ Φ y e0 = -D.outwardNormal (γ y) := fun y ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Φ (y + t • (e0 : Euclid3)))
        (-D.outwardNormal (γ y)) 0 := by
      have heq : (fun t : ℝ ↦ Φ (y + t • (e0 : Euclid3))) =
          fun t ↦ γ y + t • (-D.outwardNormal (γ y)) - y 0 • D.outwardNormal (γ y) := by
        funext t
        have hγt : γ (y + t • (e0 : Euclid3)) = γ y := by simp [γ, tubularParam, e0]
        have hy0t : (y + t • (e0 : Euclid3)) 0 = y 0 + t := by simp [e0]
        change γ (y + t • (e0 : Euclid3)) -
          (y + t • (e0 : Euclid3)) 0 • D.outwardNormal (γ (y + t • (e0 : Euclid3))) = _
        rw [hγt, hy0t, add_smul, smul_neg]; abel
      rw [heq]
      exact (hasDerivAt_add_smul_zero (γ y) (-D.outwardNormal (γ y))).sub_const _
    have hfd : HasFDerivAt Φ (fderiv ℝ Φ y) (y + (0 : ℝ) • (e0 : Euclid3)) := by
      rw [zero_smul, add_zero]; exact (hΦ_cd.differentiable (by simp) y).hasFDerivAt
    have hc := hfd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul_zero y (e0 : Euclid3))
    change HasDerivAt (fun t : ℝ ↦ Φ (y + t • (e0 : Euclid3))) _ 0 at hc
    exact hc.unique hd
  have hΦ_tang : ∀ y : Euclid3, y 0 = 0 → ∀ j : Fin 3, j ≠ 0 →
      fderiv ℝ Φ y (EuclideanSpace.single j 1) = fderiv ℝ γ y (EuclideanSpace.single j 1) := by
    intro y hy j hj
    set ej : Euclid3 := EuclideanSpace.single j 1
    have heq : (fun t : ℝ ↦ Φ (y + t • ej)) = fun t ↦ γ (y + t • ej) := by
      funext t; exact hΦ_bdry (y + t • ej) (by simp [ej, hy, Ne.symm hj])
    have hfd1 : HasFDerivAt Φ (fderiv ℝ Φ y) (y + (0 : ℝ) • ej) := by
      rw [zero_smul, add_zero]; exact (hΦ_cd.differentiable (by simp) y).hasFDerivAt
    have hfd2 : HasFDerivAt γ (fderiv ℝ γ y) (y + (0 : ℝ) • ej) := by
      rw [zero_smul, add_zero]; exact (hγ_cd.differentiable (by simp) y).hasFDerivAt
    have h1 := hfd1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul_zero y ej)
    have h2 := hfd2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul_zero y ej)
    change HasDerivAt (fun t : ℝ ↦ Φ (y + t • ej)) _ 0 at h1
    change HasDerivAt (fun t : ℝ ↦ γ (y + t • ej)) _ 0 at h2
    rw [heq] at h1; exact h1.unique h2
  have hΦ_orth : ∀ y : Euclid3, y 0 = 0 → ∀ j : Fin 3, j ≠ 0 →
      ⟪fderiv ℝ Φ y (EuclideanSpace.single j 1), fderiv ℝ Φ y e0⟫_ℝ = 0 := fun y hy j hj ↦ by
    rw [hΦ_tang y hy j hj, hΦ_fderiv_e0, inner_neg_right, hγ_orth, neg_zero]
  have hker : LinearMap.ker (fderiv ℝ Φ 0).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have hv_exp : v = v 0 • e0 + v 1 • EuclideanSpace.single 1 1 +
        v 2 • EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp [e0]
    have hsum : v 0 • fderiv ℝ Φ 0 e0 + v 1 • fderiv ℝ Φ 0 (EuclideanSpace.single 1 1) +
        v 2 • fderiv ℝ Φ 0 (EuclideanSpace.single 2 1) = 0 := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← hv_exp]; exact hv
    have hv0_eq : v 0 = 0 := by
      have hinner := congrArg (fun w ↦ ⟪w, fderiv ℝ Φ 0 e0⟫_ℝ) hsum
      have ho1 := hΦ_orth 0 rfl 1 (by decide)
      have ho2 := hΦ_orth 0 rfl 2 (by decide)
      have hne0 : ‖fderiv ℝ Φ 0 e0‖ = 1 := by
        rw [hΦ_fderiv_e0, norm_neg, D.norm_outwardNormal (hγ_ne 0)]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hne0, ho1, ho2, inner_zero_left] at hinner
      linarith
    obtain ⟨c₁, hc₁⟩ :=
      tubularParam_fderiv_zero D hθ₀_norm hτ₁ hτ₂ hθτ₁ hθτ₂ hτ₁τ₂ hγ_cd (j := 1) (by decide)
    obtain ⟨c₂, hc₂⟩ :=
      tubularParam_fderiv_zero D hθ₀_norm hτ₁ hτ₂ hθτ₁ hθτ₂ hτ₁τ₂ hγ_cd (j := 2) (by decide)
    rw [← hΦ_tang 0 rfl 1 (by decide)] at hc₁
    rw [← hΦ_tang 0 rfl 2 (by decide)] at hc₂
    simp only [ite_true] at hc₁
    simp only [show (2 : Fin 3) ≠ 1 by decide, ite_false] at hc₂
    rw [hv0_eq, zero_smul, zero_add, hc₁, hc₂] at hsum
    have hρpos : 0 < D.ρ θ₀ := D.ρ_pos (fun h0 ↦ by
      rw [h0, norm_zero] at hθ₀_norm; norm_num at hθ₀_norm)
    have hv1 : v 1 = 0 := by
      have h1 := congrArg (fun w ↦ ⟪w, τ₁⟫_ℝ) hsum
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hτ₁, hθτ₁, real_inner_comm τ₁ τ₂,
        hτ₁τ₂, inner_zero_left] at h1
      exact (mul_eq_zero.mp (by linarith : v 1 * D.ρ θ₀ = 0)).resolve_right hρpos.ne'
    have hv2 : v 2 = 0 := by
      have h2 := congrArg (fun w ↦ ⟪w, τ₂⟫_ℝ) hsum
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hτ₂, hθτ₂, hτ₁τ₂,
        inner_zero_left] at h2
      exact (mul_eq_zero.mp (by linarith : v 2 * D.ρ θ₀ = 0)).resolve_right hρpos.ne'
    ext i; fin_cases i <;> assumption
  refine ⟨Φ, hΦ_cd, hΦ0, fun y hy ↦ by rw [hΦ_bdry y hy, hγ_gauge],
    fun y ↦ by rw [hΦ_fderiv_e0, norm_neg, D.norm_outwardNormal (hγ_ne y)],
    by rw [hΦ_fderiv_e0]; exact congrArg (fun z ↦ -D.outwardNormal z) hγ0, hΦ_orth, hker⟩

private lemma exists_cle_of_det_ne_zero (L : Euclid3 →L[ℝ] Euclid3) (hd : L.det ≠ 0) :
    ∃ f' : Euclid3 ≃L[ℝ] Euclid3, (f' : Euclid3 →L[ℝ] Euclid3) = L := by
  set M := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = L :=
    StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℝ)) L
  have hMdet : M.det ≠ 0 := by rwa [← Matrix.det_toEuclideanCLM, hM]
  set Linv : Euclid3 →L[ℝ] Euclid3 := Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
  have hLR : L.comp Linv = ContinuousLinearMap.id ℝ Euclid3 := by
    rw [← hM]; change Matrix.toEuclideanCLM (𝕜 := ℝ) M * Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet), map_one]
  have hRL : Linv.comp L = ContinuousLinearMap.id ℝ Euclid3 := by
    rw [← hM]; change Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) M = 1
    rw [← map_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet), map_one]
  exact ⟨ContinuousLinearEquiv.equivOfInverse L Linv
    (fun v ↦ by simpa using congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T v) hRL)
    (fun v ↦ by simpa using congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T v) hLR),
    by ext v; rfl⟩

private lemma gauge_sign_on_ball (D : SmoothStarDomain) {Φ : Euclid3 → Euclid3} {R : ℝ}
    (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_bdry_gauge : ∀ y : Euclid3, y 0 = 0 → D.gauge (Φ y) = 1)
    (hΦ_ne : ∀ y ∈ ball (0 : Euclid3) R, Φ y ≠ 0)
    (hderiv_neg : ∀ y ∈ ball (0 : Euclid3) R, fderiv ℝ (D.gauge ∘ Φ) y e0 < 0)
    {y : Euclid3} (hy : y ∈ ball (0 : Euclid3) R) :
    (0 < y 0 → D.gauge (Φ y) < 1) ∧ (y 0 = 0 → D.gauge (Φ y) = 1) ∧
      (y 0 < 0 → 1 < D.gauge (Φ y)) := by
  have h0_eq : D.gauge (Φ (setCoord0 y 0)) = 1 := hΦ_bdry_gauge _ (setCoord0_apply_zero y 0)
  have hseg_in : ∀ t ∈ uIcc (0 : ℝ) (y 0), setCoord0 y t ∈ ball (0 : Euclid3) R := fun t ht ↦ by
    have ht_abs : |t| ≤ |y 0| := by
      rw [mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self _)
      · rw [abs_of_nonpos h2]; linarith [neg_le_abs (y 0)]
    exact mem_ball_zero_iff.mpr
      ((norm_setCoord0_le_of_abs_le ht_abs).trans_lt (mem_ball_zero_iff.mp hy))
  have hderiv_line : ∀ t ∈ uIcc (0 : ℝ) (y 0),
      HasDerivAt (fun s : ℝ ↦ (D.gauge ∘ Φ) (setCoord0 y s))
        (fderiv ℝ (D.gauge ∘ Φ) (setCoord0 y t) e0) t := by
    intro t ht
    have hne := hΦ_ne _ (hseg_in t ht)
    have hd_h : DifferentiableAt ℝ (D.gauge ∘ Φ) (setCoord0 y t) :=
      ((D.contDiffOn_gauge.differentiableOn (by simp) _ hne).differentiableAt
        (isOpen_compl_singleton.mem_nhds hne)).comp _ (hΦ_cd.differentiable (by simp) _)
    have hd_s : HasDerivAt (fun s : ℝ ↦ setCoord0 y s) e0 t := by
      rw [setCoord0_eq_add_smul_e0]
      have h1 := (hasDerivAt_id t).smul_const (e0 (n := 2))
      rw [one_smul] at h1
      exact h1.const_add (setCoord0 y 0)
    exact hd_h.hasFDerivAt.comp_hasDerivAt t hd_s
  refine ⟨fun hpos ↦ ?_, fun h0 ↦ hΦ_bdry_gauge y h0, fun hneg ↦ ?_⟩
  · have hlt := strictAntiOn_of_deriv_neg (convex_Icc 0 (y 0))
      (fun t ht ↦ (hderiv_line t (by rwa [uIcc_of_le hpos.le])).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ uIcc (0 : ℝ) (y 0) := by rw [uIcc_of_le hpos.le]; exact interior_subset ht
        rw [(hderiv_line t ht').deriv]; exact hderiv_neg _ (hseg_in t ht'))
    have := hlt (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos
    simpa only [Function.comp_apply, setCoord0_self, h0_eq] using this
  · have hlt := strictAntiOn_of_deriv_neg (convex_Icc (y 0) 0)
      (fun t ht ↦ (hderiv_line t (by rwa [uIcc_of_ge hneg.le])).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ uIcc (0 : ℝ) (y 0) := by rw [uIcc_of_ge hneg.le]; exact interior_subset ht
        rw [(hderiv_line t ht').deriv]; exact hderiv_neg _ (hseg_in t ht'))
    have := hlt (left_mem_Icc.mpr hneg.le) (right_mem_Icc.mpr hneg.le) hneg
    simpa only [Function.comp_apply, setCoord0_self, h0_eq] using this

private lemma exists_local_inverse_tubular (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) {Φ : Euclid3 → Euclid3}
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ0 : Φ 0 = Q)
    (hΦ_e0_zero : fderiv ℝ Φ 0 e0 = -D.outwardNormal Q)
    (hker : LinearMap.ker (fderiv ℝ Φ 0).toLinearMap = ⊥) :
    ∃ (e : OpenPartialHomeomorph Euclid3 Euclid3) (r0 : ℝ),
      0 < r0 ∧ (e : Euclid3 → Euclid3) = Φ ∧
      0 < |(fderiv ℝ Φ 0).det| ∧
      ∀ y ∈ ball (0 : Euclid3) r0,
        y ∈ e.source ∧ Φ y ≠ 0 ∧ fderiv ℝ (D.gauge ∘ Φ) y e0 < 0 ∧
          |(fderiv ℝ Φ 0).det| / 2 ≤ |(fderiv ℝ Φ y).det| := by
  have hQ0 : Q ≠ 0 := D.frontier_subset_compl_zero hQ
  have hinj0 : Function.Injective (fderiv ℝ Φ 0).toLinearMap := LinearMap.ker_eq_bot.mp hker
  have hbij0 : Function.Bijective (fderiv ℝ Φ 0).toLinearMap :=
    ⟨hinj0, LinearMap.injective_iff_surjective.mp hinj0⟩
  obtain ⟨f', hf'_coe⟩ : ∃ f' : Euclid3 ≃L[ℝ] Euclid3,
      (f' : Euclid3 →L[ℝ] Euclid3) = fderiv ℝ Φ 0 :=
    ⟨(LinearEquiv.ofBijective (fderiv ℝ Φ 0).toLinearMap hbij0).toContinuousLinearEquiv,
      by ext v; rfl⟩
  have hf' : HasFDerivAt Φ (f' : Euclid3 →L[ℝ] Euclid3) 0 := by
    rw [hf'_coe]; exact (hΦ_cd.differentiable (by simp) 0).hasFDerivAt
  obtain ⟨e, he_coe, h0_src⟩ : ∃ e : OpenPartialHomeomorph Euclid3 Euclid3,
      (e : Euclid3 → Euclid3) = Φ ∧ (0 : Euclid3) ∈ e.source :=
    ⟨hΦ_cd.contDiffAt.toOpenPartialHomeomorph Φ hf' (by simp),
      hΦ_cd.contDiffAt.toOpenPartialHomeomorph_coe hf' (by simp),
      hΦ_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp)⟩
  have hΦ_ne_nhds : ∀ᶠ y in 𝓝 (0 : Euclid3), Φ y ≠ 0 :=
    hΦ_cd.continuous.continuousAt.eventually_ne (by rw [hΦ0]; exact hQ0)
  have hh_deriv0 : fderiv ℝ (D.gauge ∘ Φ) 0 e0 < 0 := by
    have hch := ((D.contDiffOn_gauge.differentiableOn (by simp) (Φ 0) (by rw [hΦ0]; exact hQ0))
      |>.differentiableAt (isOpen_compl_singleton.mem_nhds (by rw [hΦ0]; exact hQ0))).hasFDerivAt
      |>.comp 0 (hΦ_cd.differentiable (by simp) 0).hasFDerivAt
    have hval : fderiv ℝ (D.gauge ∘ Φ) 0 e0 = -‖gradReal D.gauge Q‖ := by
      rw [hch.fderiv, ContinuousLinearMap.comp_apply, hΦ_e0_zero, hΦ0,
        ← inner_gradReal_eq_fderiv, inner_neg_right, D.outwardNormal_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, inv_mul_eq_div, sq, mul_div_cancel_left₀ _
          (D.norm_gradReal_gauge_pos hQ0).ne']
    rw [hval]; linarith [D.norm_gradReal_gauge_pos hQ0]
  have hdet0 : 0 < |(fderiv ℝ Φ 0).det| := by
    rw [abs_pos]; intro hd0
    have h1 : (f' : Euclid3 →L[ℝ] Euclid3).toLinearMap.comp
        (f'.symm : Euclid3 →L[ℝ] Euclid3).toLinearMap = LinearMap.id := by
      ext v i; simp
    have hinv := congrArg LinearMap.det h1
    rw [LinearMap.det_comp, LinearMap.det_id] at hinv
    change (f' : Euclid3 →L[ℝ] Euclid3).det * (f'.symm : Euclid3 →L[ℝ] Euclid3).det = 1 at hinv
    rw [hf'_coe, hd0, zero_mul] at hinv; norm_num at hinv
  have hcont_dh : ContinuousAt (fun y ↦ fderiv ℝ (D.gauge ∘ Φ) y e0) 0 := by
    have hcd1 : ContDiffAt ℝ 1 (D.gauge ∘ Φ) 0 :=
      (D.contDiffOn_gauge.contDiffAt (isOpen_compl_singleton.mem_nhds (by rw [hΦ0]; exact hQ0))
        |>.comp 0 hΦ_cd.contDiffAt).of_le (by simp)
    exact (hcd1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hcont_detΦ : ContinuousAt (fun y ↦ |(fderiv ℝ Φ y).det|) 0 :=
    (ContinuousLinearMap.continuous_det.comp (hΦ_cd.continuous_fderiv (by simp))).continuousAt.abs
  have hev_all : ∀ᶠ y in 𝓝 (0 : Euclid3),
      y ∈ e.source ∧ Φ y ≠ 0 ∧ fderiv ℝ (D.gauge ∘ Φ) y e0 < 0 ∧
        |(fderiv ℝ Φ 0).det| / 2 ≤ |(fderiv ℝ Φ y).det| := by
    filter_upwards [e.open_source.mem_nhds h0_src, hΦ_ne_nhds,
      hcont_dh.eventually (Iio_mem_nhds hh_deriv0),
      hcont_detΦ.eventually (Ici_mem_nhds (half_lt_self hdet0))]
      with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.eventually_nhds_iff.mp hev_all
  exact ⟨e, r0, hr0_pos, he_coe, hdet0, fun y hy ↦ hr0 (mem_ball.mp hy)⟩

private lemma tubular_symm_props {Φ : Euclid3 → Euclid3} {e : OpenPartialHomeomorph Euclid3 Euclid3}
    {r0 : ℝ} (hΦ_cd : ContDiff ℝ ∞ Φ) (he_coe : (e : Euclid3 → Euclid3) = Φ)
    (hsrc : ∀ y ∈ ball (0 : Euclid3) r0, y ∈ e.source)
    (hdet_ne : ∀ y ∈ ball (0 : Euclid3) r0, (fderiv ℝ Φ y).det ≠ 0)
    {y : Euclid3} (hy : y ∈ ball (0 : Euclid3) r0) :
    ContDiffAt ℝ ∞ e.symm (Φ y) ∧
      |(fderiv ℝ e.symm (Φ y)).det| * |(fderiv ℝ Φ y).det| = 1 := by
  obtain ⟨fy', hfy'⟩ := exists_cle_of_det_ne_zero (fderiv ℝ Φ y) (hdet_ne y hy)
  have hsy : y ∈ e.source := hsrc y hy
  have hinv : e.symm (Φ y) = y := by rw [← he_coe]; exact e.left_inv hsy
  have htgt : Φ y ∈ e.target := by rw [← he_coe]; exact e.map_source hsy
  have hcd : ContDiffAt ℝ ∞ e.symm (Φ y) := by
    refine e.contDiffAt_symm (f₀' := fy') htgt ?_ ?_
    · rw [he_coe, hinv, hfy']; exact (hΦ_cd.differentiable (by simp) y).hasFDerivAt
    · rw [he_coe, hinv]; exact hΦ_cd.contDiffAt
  have hlr : (e.symm ∘ Φ) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_source.mem_nhds hsy] with z hz
    rw [← he_coe]; exact e.left_inv hz
  have hch := (hcd.differentiableAt (by simp)).hasFDerivAt.comp y
    (hΦ_cd.differentiable (by simp) y).hasFDerivAt
  have hcomp : (fderiv ℝ e.symm (Φ y)).comp (fderiv ℝ Φ y) =
      ContinuousLinearMap.id ℝ Euclid3 := by
    rw [← hch.fderiv, hlr.fderiv_eq, fderiv_id]
  have hdet := congrArg ContinuousLinearMap.det hcomp
  change LinearMap.det ((fderiv ℝ e.symm (Φ y)).toLinearMap.comp
    (fderiv ℝ Φ y).toLinearMap) = LinearMap.det (LinearMap.id : Euclid3 →ₗ[ℝ] Euclid3) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  exact ⟨hcd, by rw [← abs_mul, hdet, abs_one]⟩

public lemma exists_tubularChart (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) : Nonempty (TubularChart D Q) := by
  obtain ⟨Φ, hΦ_cd, hΦ0, hΦ_bdry_gauge, hΦ_e0_norm, hΦ_e0_zero, hΦ_orth, hker⟩ :=
    exists_tubularMap_props D hQ
  obtain ⟨e, r0, hr0_pos, he_coe, hdet0, hr0⟩ :=
    exists_local_inverse_tubular D hQ hΦ_cd hΦ0 hΦ_e0_zero hker
  set δ : ℝ := r0 / 5
  have hδ_pos : 0 < δ := by positivity
  have hcb_sub : closedBall (0 : Euclid3) (4 * δ) ⊆ ball (0 : Euclid3) r0 :=
    closedBall_subset_ball (by dsimp [δ]; linarith)
  have hB_sub : ball (0 : Euclid3) (4 * δ) ⊆ e.source := fun y hy ↦
    (hr0 y (hcb_sub (ball_subset_closedBall hy))).1
  let U : Opens Euclid3 := ⟨Φ '' ball (0 : Euclid3) (4 * δ),
    he_coe ▸ e.isOpen_image_of_subset_source isOpen_ball hB_sub⟩
  have hleft : LeftInvOn e.symm Φ (ball (0 : Euclid3) (4 * δ)) := fun y hy ↦ by
    rw [← he_coe]; exact e.left_inv (hB_sub hy)
  have hsymm : ∀ y ∈ ball (0 : Euclid3) r0,
      ContDiffAt ℝ ∞ e.symm (Φ y) ∧
        |(fderiv ℝ e.symm (Φ y)).det| * |(fderiv ℝ Φ y).det| = 1 := fun y hy ↦
    tubular_symm_props hΦ_cd he_coe (fun z hz ↦ (hr0 z hz).1)
      (fun z hz ↦ abs_pos.mp ((half_pos hdet0).trans_le (hr0 z hz).2.2.2)) hy
  obtain ⟨LΦ, hLΦ_cl⟩ := (isCompact_closedBall (0 : Euclid3) (4 * δ)).exists_bound_of_continuousOn
    (hΦ_cd.continuous_fderiv (by simp)).continuousOn
  have hΨ_open_nbhd : IsOpen (Φ '' ball (0 : Euclid3) r0) :=
    he_coe ▸ e.isOpen_image_of_subset_source isOpen_ball fun y hy ↦ (hr0 y hy).1
  have hΨ_cd_big : ContDiffOn ℝ ∞ e.symm (Φ '' ball (0 : Euclid3) r0) := by
    rintro x ⟨y, hy, rfl⟩; exact (hsymm y hy).1.contDiffWithinAt
  obtain ⟨LΨ, hLΨ_cl⟩ := ((isCompact_closedBall (0 : Euclid3) (4 * δ)).image
    hΦ_cd.continuous).exists_bound_of_continuousOn
    ((hΨ_cd_big.continuousOn_fderiv_of_isOpen hΨ_open_nbhd (by simp)).mono
      (image_mono hcb_sub))
  obtain ⟨MΦ_det, hMΦ_det⟩ :=
    (isCompact_closedBall (0 : Euclid3) (4 * δ)).exists_bound_of_continuousOn
      ((ContinuousLinearMap.continuous_det.comp
        (hΦ_cd.continuous_fderiv (by simp))).abs).continuousOn
  have hMΦ_pos : 0 < max MΦ_det 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdetΨ_lb : ∀ y ∈ ball (0 : Euclid3) (4 * δ),
      (max MΦ_det 1)⁻¹ ≤ |(fderiv ℝ e.symm (Φ y)).det| := fun y hy ↦ by
    have habs := (hsymm y (hcb_sub (ball_subset_closedBall hy))).2
    have hup : |(fderiv ℝ Φ y).det| ≤ max MΦ_det 1 := by
      have h1 := hMΦ_det y (ball_subset_closedBall hy)
      rw [Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_left _ _)
    rw [inv_le_iff_one_le_mul₀ hMΦ_pos]
    calc (1 : ℝ) = |(fderiv ℝ e.symm (Φ y)).det| * |(fderiv ℝ Φ y).det| := habs.symm
      _ ≤ |(fderiv ℝ e.symm (Φ y)).det| * max MΦ_det 1 :=
        mul_le_mul_of_nonneg_left hup (abs_nonneg _)
  have hgauge_strict : ∀ y ∈ ball (0 : Euclid3) (4 * δ),
      (0 < y 0 → D.gauge (Φ y) < 1) ∧ (y 0 = 0 → D.gauge (Φ y) = 1) ∧
        (y 0 < 0 → 1 < D.gauge (Φ y)) := fun y hy ↦
    gauge_sign_on_ball D hΦ_cd hΦ_bdry_gauge
      (fun z hz ↦ (hr0 z (hcb_sub (ball_subset_closedBall hz))).2.1)
      (fun z hz ↦ (hr0 z (hcb_sub (ball_subset_closedBall hz))).2.2.1) hy
  refine ⟨⟨δ, hδ_pos, Φ, e.symm, U, hΦ_cd, hΦ0, ⟨0, mem_ball_self (by positivity), hΦ0⟩,
    fun y hy ↦ ⟨y, hy, rfl⟩,
    by rintro x ⟨y, hy, rfl⟩; rwa [hleft hy],
    hleft,
    by rintro x ⟨y, hy, rfl⟩; rw [hleft hy],
    by rintro x ⟨y, hy, rfl⟩
       exact (hsymm y (hcb_sub (ball_subset_closedBall hy))).1.contDiffWithinAt,
    LΦ, LΨ, |(fderiv ℝ Φ 0).det| / 2, (max MΦ_det 1)⁻¹,
    half_pos hdet0, inv_pos.mpr hMΦ_pos,
    fun y hy ↦ hLΦ_cl y (ball_subset_closedBall hy),
    fun x hx ↦ hLΨ_cl x (by
      rcases hx with ⟨y, hy, rfl⟩; exact ⟨y, ball_subset_closedBall hy, rfl⟩),
    fun y hy ↦ (hr0 y (hcb_sub (ball_subset_closedBall hy))).2.2.2,
    fun x hx ↦ by rcases hx with ⟨y, hy, rfl⟩; exact hdetΨ_lb y hy,
    fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy hy0 ↦ ?_⟩⟩
  · rw [D.mem_openSet_iff]
    constructor
    · intro hmem
      rcases lt_trichotomy (y 0) 0 with hn | hz | hp
      · linarith [(hgauge_strict y hy).2.2 hn, hmem]
      · linarith [(hgauge_strict y hy).2.1 hz, hmem]
      · exact hp
    · exact (hgauge_strict y hy).1
  · rw [D.frontier_openSet_eq, mem_ofPred_eq]
    constructor
    · intro h1
      rcases lt_trichotomy (y 0) 0 with hn | hz | hp
      · linarith [(hgauge_strict y hy).2.2 hn]
      · exact hz
      · linarith [(hgauge_strict y hy).1 hp]
    · exact (hgauge_strict y hy).2.1
  · have hdet_ne : (fderiv ℝ Φ y).det ≠ 0 :=
      abs_pos.mp ((half_pos hdet0).trans_le (hr0 y (hcb_sub (ball_subset_closedBall hy))).2.2.2)
    exact reflMat_mul_pullbackPrincipal_mul_reflMat hdet_ne (hΦ_e0_norm y) (hΦ_orth y hy0)

/-! ### Section 3: Local $C^1$ up-to-the-boundary regularity near $Q \in \partial D$ -/

public lemma lipschitzOnWith_matrixBilinearForm_pullbackPrincipal
    {D : SmoothStarDomain} {Q : Euclid3} (C : TubularChart D Q) :
    ∃ Ka : ℝ≥0,
      LipschitzOnWith Ka
        (fun y ↦ TauCeti.PDE.matrixBilinearForm
          (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1) y))
        (ball (0 : Euclid3) (2 * C.δ)) := by
  set B4 : Set Euclid3 := ball (0 : Euclid3) (4 * C.δ)
  have hΦ_det_ne : ∀ y ∈ B4, (fderiv ℝ C.Φ y).det ≠ 0 := fun y hy ↦
    abs_pos.mp (C.hcΦ_pos.trans_le (C.hdetΦ y hy))
  have hdet_cd : ContDiffOn ℝ 1 (fun y ↦ |(fderiv ℝ C.Φ y).det|) B4 := by
    intro y hy
    have hfd : ContDiffAt ℝ 1 (fun z ↦ (fderiv ℝ C.Φ z).det) y :=
      (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := Euclid3) (r := 1)).contDiffAt.comp y
        ((C.hΦ_cd.fderiv_right (m := 1) (by simp)).contDiffAt)
    have hne := hΦ_det_ne y hy
    rcases lt_or_gt_of_ne hne with hn | hp
    · have hev : (fun z ↦ |(fderiv ℝ C.Φ z).det|) =ᶠ[𝓝 y] fun z ↦ -(fderiv ℝ C.Φ z).det :=
        (hfd.continuousAt.eventually (Iio_mem_nhds hn)).mono fun z hz ↦ abs_of_neg hz
      exact (hfd.neg.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : (fun z ↦ |(fderiv ℝ C.Φ z).det|) =ᶠ[𝓝 y] fun z ↦ (fderiv ℝ C.Φ z).det :=
        (hfd.continuousAt.eventually (Ioi_mem_nhds hp)).mono fun z hz ↦ abs_of_pos hz
      exact (hfd.congr_of_eventuallyEq hev).contDiffWithinAt
  let P : Euclid3 → (Euclid3 →L[ℝ] Euclid3) := fun y ↦ fderiv ℝ C.Ψ (C.Φ y)
  have hP_cd : ContDiffOn ℝ 1 P B4 := by
    have hΨf : ContDiffOn ℝ 1 (fderiv ℝ C.Ψ) C.U :=
      C.hΨ_cd.fderiv_of_isOpen C.U.isOpen (by simp)
    exact hΨf.comp (C.hΦ_cd.of_le (by simp)).contDiffOn C.hmaps_Φ
  let adjL : (Euclid3 →L[ℝ] Euclid3) →L[ℝ] (Euclid3 →L[ℝ] Euclid3) :=
    LinearMap.toContinuousLinearMap
      { toFun := ContinuousLinearMap.adjoint
        map_add' := fun A B ↦ map_add ContinuousLinearMap.adjoint A B
        map_smul' := fun c A ↦ by
          change ContinuousLinearMap.adjoint (c • A) = c • ContinuousLinearMap.adjoint A
          rw [map_smulₛₗ]; simp }
  let innerB : (Euclid3 →L[ℝ] Euclid3) →L[ℝ] (Euclid3 →L[ℝ] Euclid3 →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun S ↦ LinearMap.toContinuousLinearMap
          { toFun := fun η ↦ (innerSL ℝ η).comp S
            map_add' := fun η₁ η₂ ↦ by ext ξ; simp
            map_smul' := fun c η ↦ by ext ξ; simp }
        map_add' := fun S₁ S₂ ↦ by ext η ξ; simp
        map_smul' := fun c S ↦ by ext η ξ; simp }
  have hM_eq : EqOn
      (fun y ↦ TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1) y))
      (fun y ↦ |(fderiv ℝ C.Φ y).det| • innerB ((P y).comp (adjL (P y)))) B4 := by
    intro y hy
    have hrinv : (fderiv ℝ C.Φ y).comp (P y) = ContinuousLinearMap.id ℝ Euclid3 := by
      have hev : (C.Φ ∘ C.Ψ) =ᶠ[𝓝 (C.Φ y)] id :=
        Filter.mem_of_superset (C.U.isOpen.mem_nhds (C.hmaps_Φ hy)) fun x hx ↦ C.hright hx
      have hΦ_at : HasFDerivAt C.Φ (fderiv ℝ C.Φ y) (C.Ψ (C.Φ y)) := by
        rw [C.hleft hy]; exact (C.hΦ_cd.differentiable (by simp) y).hasFDerivAt
      have hch := hΦ_at.comp (C.Φ y)
        ((C.hΨ_cd.differentiableOn (by simp) (C.Φ y) (C.hmaps_Φ hy)).differentiableAt
          (C.U.isOpen.mem_nhds (C.hmaps_Φ hy))).hasFDerivAt
      rw [← hch.fderiv, hev.fderiv_eq, fderiv_id]
    set M := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ C.Φ y)
    have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = fderiv ℝ C.Φ y :=
      StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℝ)) (fderiv ℝ C.Φ y)
    have hdetM : M.det ≠ 0 := by rw [← Matrix.det_toEuclideanCLM, hM]; exact hΦ_det_ne y hy
    have hinv_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ = P y := by
      have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).comp
          (fderiv ℝ C.Φ y) = ContinuousLinearMap.id ℝ Euclid3 := by
        rw [← hM]; change Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) M = 1
        rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM), map_one]
      calc Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
          = (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).comp
              ((fderiv ℝ C.Φ y).comp (P y)) := by rw [hrinv, ContinuousLinearMap.comp_id]
        _ = ((Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).comp
              (fderiv ℝ C.Φ y)).comp (P y) := by rw [ContinuousLinearMap.comp_assoc]
        _ = P y := by rw [h1, ContinuousLinearMap.id_comp]
    have htr_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ᵀ = adjL (P y) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
        hinv_eq]; rfl
    ext η ξ
    rw [TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.pullbackPrincipal_apply, Matrix.mul_one]
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (|(fderiv ℝ C.Φ y).det| •
        (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ C.Φ y))⁻¹ *
          ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ C.Φ y))⁻¹ᵀ)) ξ, η⟫_ℝ =
      |(fderiv ℝ C.Φ y).det| * ⟪η, (P y) ((adjL (P y)) ξ)⟫_ℝ
    rw [map_smul, map_mul, hinv_eq, htr_eq]
    simp only [smul_apply, inner_smul_left, conj_trivial]; rw [real_inner_comm]; rfl
  have hM_cd : ContDiffOn ℝ 1 (fun y ↦ TauCeti.PDE.matrixBilinearForm
      (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1) y)) B4 := by
    refine ContDiffOn.congr ?_ hM_eq
    have hcomp_cd : ContDiffOn ℝ 1 (fun y ↦ (P y).comp (adjL (P y))) B4 :=
      hP_cd.clm_comp (adjL.contDiff.comp_contDiffOn hP_cd)
    exact hdet_cd.smul (innerB.contDiff.comp_contDiffOn hcomp_cd)
  have hcl_sub : closedBall (0 : Euclid3) (2 * C.δ) ⊆ B4 :=
    closedBall_subset_ball (by linarith [C.hδ_pos])
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Euclid3) (2 * C.δ)).exists_bound_of_continuousOn
    ((hM_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hcl_sub)
  have hK_nn : 0 ≤ K :=
    (norm_nonneg _).trans (hK 0 (mem_closedBall_self (by positivity [C.hδ_pos])))
  refine ⟨K.toNNReal, (Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y hy ↦ (hM_cd.differentiableOn one_ne_zero y (hcl_sub hy)).differentiableAt
      (isOpen_ball.mem_nhds (hcl_sub hy)))
    (fun y hy ↦ (Real.le_toNNReal_iff_coe_le hK_nn).mpr (hK y hy))
    (convex_closedBall 0 (2 * C.δ))).mono ball_subset_closedBall⟩

end PaperLib.Analysis.PDE

end
