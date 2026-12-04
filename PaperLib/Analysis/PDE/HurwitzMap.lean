/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Levi-Civita and 8D Hurwitz Quadratic Maps, Quaternionic Fiber Action, and Laplacian Intertwining

This module develops the 2D Levi-Civita quadratic map `ℝ² → ℝ²` and the 8D Hurwitz (quaternionic
Hopf) quadratic map `ℝ⁸ → ℝ⁵`, together with the `8 × 8` Hurwitz–Radon similarity matrix, the
quaternionic `S³` fiber action on `ℝ⁸`, harmonicity, and exact Euclidean Laplacian intertwining
identities for normed-space-valued `C²` functions.

## Main declarations

* `HurwitzMap.leviCivitaMap`, `HurwitzMap.norm_leviCivitaMap`,
  `HurwitzMap.leviCivitaMap_surjective`, `HurwitzMap.contDiff_leviCivitaMap`,
  `HurwitzMap.laplacian_leviCivitaMap`, `HurwitzMap.laplacian_comp_leviCivitaMap`:
  the 2D Levi-Civita map `(u₀, u₁) ↦ (u₀² - u₁², 2 u₀ u₁)`, norm-square law, surjectivity,
  `ℤ/2ℤ` sign invariance, harmonicity, and Laplacian intertwining
  `Δ (f ∘ leviCivitaMap) u = (4 * ‖u‖ ^ 2) • Δ f (leviCivitaMap u)`.
* `HurwitzMap.hurwitzMatrix`, `HurwitzMap.hurwitzMatrix_mul_transpose`,
  `HurwitzMap.transpose_mul_hurwitzMatrix`, `HurwitzMap.sum_deriv_hurwitzMatrix_col`:
  the `8 × 8` Hurwitz–Radon linear matrix `H(u)` satisfying `H(u) H(u)ᵀ = ‖u‖² I₈`,
  `H(u)ᵀ H(u) = ‖u‖² I₈`, and the divergence-free identity `∑ ν, ∂(H_{μ,ν})/∂u_ν = 0`.
* `HurwitzMap.hurwitzMap`, `HurwitzMap.norm_hurwitzMap`, `HurwitzMap.hurwitzMap_surjective`,
  `HurwitzMap.contDiff_hurwitzMap`: the 8D Hurwitz quadratic map `ℝ⁸ → ℝ⁵` with Euler norm-square
  identity `‖hurwitzMap u‖ = ‖u‖ ^ 2` and surjectivity onto `ℝ⁵`.
* `HurwitzMap.hurwitzFiberGen`, `HurwitzMap.hurwitzQuatAct`, `HurwitzMap.norm_hurwitzQuatAct`,
  `HurwitzMap.hurwitzMap_hurwitzQuatAct`: the skew-symmetric quaternionic generators `G₀, G₁, G₂`
  on `ℝ⁸` (`G_a² = -I₈`, `[G₀, G₁] = -2 G₂` and cyclic permutations) and the 4D quaternionic
  scaling/fiber action satisfying `‖hurwitzQuatAct q u‖ = ‖q‖ * ‖u‖` and
  `hurwitzMap (hurwitzQuatAct q u) = (‖q‖ ^ 2) • hurwitzMap u` (hence `S³` fiber invariance when
  `‖q‖ = 1`).
* `HurwitzMap.hurwitzFDeriv`, `HurwitzMap.hasFDerivAt_hurwitzMap`,
  `HurwitzMap.fderiv_comp_hurwitzMap_fiberVec`, `HurwitzMap.laplacian_hurwitzMap`,
  `HurwitzMap.laplacian_comp_hurwitzMap`: Fréchet derivative of `hurwitzMap`, annihilation of
  horizontal pullbacks along the three fiber vector fields, harmonicity `Δ hurwitzMap u = 0`, and
  exact Laplacian intertwining `Δ (f ∘ hurwitzMap) u = (4 * ‖u‖ ^ 2) • Δ f (hurwitzMap u)`.
-/

public section
noncomputable section

namespace HurwitzMap

open ContinuousLinearMap Filter InnerProductSpace Laplacian Topology
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### Local Euclidean Norm and Quadratic Intertwining Helpers -/

private lemma forall_fin2 {P : Fin 2 → Prop} :
    (∀ i : Fin 2, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by
    fin_cases i
    · exact h0
    · exact h1⟩

private lemma forall_fin5 {P : Fin 5 → Prop} :
    (∀ j : Fin 5, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ j ↦ by
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4⟩

private lemma norm_sq_euc2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_euc4 (q : EuclideanSpace ℝ (Fin 4)) :
    ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_euc5 (x : EuclideanSpace ℝ (Fin 5)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_euc8 (u : EuclideanSpace ℝ (Fin 8)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 +
      u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma fderiv_fderiv_apply_eq_fderiv_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {z : E}
    (hg : ContDiffAt ℝ 2 g z) (v w : E) :
    fderiv ℝ (fderiv ℝ g) z v w = fderiv ℝ (fun x ↦ fderiv ℝ g x w) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h := ((ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  simpa [Function.comp_def] using congrArg (fun L ↦ L v) h.symm

private lemma laplacian_eq_zero_of_quadratic {D d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Lleft : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hCD : ContDiff ℝ ∞ Φ)
    (hFD : ∀ u, HasFDerivAt Φ (L u) u)
    (hLeft : ∀ v x, L x v = Lleft v x)
    (hSelf : ∀ v, Lleft v v = (2 : ℝ) • Φ v)
    (hSum : ∑ j : Fin D, Φ (EuclideanSpace.basisFun (Fin D) ℝ j) = 0)
    (u : EuclideanSpace ℝ (Fin D)) :
    Δ Φ u = 0 := by
  let b := EuclideanSpace.basisFun (Fin D) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis Φ b) u]
  have hCD2 : ContDiffAt ℝ 2 Φ u := (hCD.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hterm : ∀ j : Fin D, iteratedFDeriv ℝ 2 Φ u ![b j, b j] = (2 : ℝ) • Φ (b j) := fun j ↦ by
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ Φ) u (b j) (b j) = _
    rw [fderiv_fderiv_apply_eq_fderiv_apply hCD2,
      show (fun x ↦ fderiv ℝ Φ x (b j)) = Lleft (b j) from
        funext fun x ↦ by rw [(hFD x).fderiv, hLeft],
      (Lleft (b j)).hasFDerivAt.fderiv, hSelf]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.smul_sum, hSum, smul_zero]

private lemma laplacian_comp_of_quadratic {D d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Lleft : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hCD : ContDiff ℝ ∞ Φ)
    (hFD : ∀ u, HasFDerivAt Φ (L u) u)
    (hLeft : ∀ v x, L x v = Lleft v x)
    (hSelf : ∀ v, Lleft v v = (2 : ℝ) • Φ v)
    (hSum : ∑ j : Fin D, Φ (EuclideanSpace.basisFun (Fin D) ℝ j) = 0)
    {u : EuclideanSpace ℝ (Fin D)}
    (hOrth : ∀ a c : Fin d,
      ∑ j : Fin D, L u (EuclideanSpace.basisFun (Fin D) ℝ j) a *
          L u (EuclideanSpace.basisFun (Fin D) ℝ j) c =
        if a = c then 4 * ‖u‖ ^ 2 else 0)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffAt ℝ 2 f (Φ u)) :
    Δ (f ∘ Φ) u = (4 * ‖u‖ ^ 2) • Δ f (Φ u) := by
  let bD := EuclideanSpace.basisFun (Fin D) ℝ
  let bd := EuclideanSpace.basisFun (Fin d) ℝ
  have hcomp : ContDiffAt ℝ 2 (f ∘ Φ) u :=
    hf.comp u (hCD.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have h2ne : (2 : WithTop ℕ∞) ≠ 0 := by simp
  have hD1 : ∀ᶠ x in 𝓝 u, fderiv ℝ (f ∘ Φ) x = (fderiv ℝ f (Φ x)).comp (L x) := by
    filter_upwards [hCD.continuous.continuousAt.eventually (hf.eventually (by simp))] with x hx
    exact ((hx.differentiableAt h2ne).hasFDerivAt.comp x (hFD x)).fderiv
  have hterm : ∀ j : Fin D,
      iteratedFDeriv ℝ 2 (f ∘ Φ) u ![bD j, bD j] =
        fderiv ℝ (fderiv ℝ f) (Φ u) (L u (bD j)) (L u (bD j)) +
          fderiv ℝ f (Φ u) ((2 : ℝ) • Φ (bD j)) := fun j ↦ by
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ (f ∘ Φ)) u (bD j) (bD j) = _
    rw [fderiv_fderiv_apply_eq_fderiv_apply hcomp]
    have hev : (fun x ↦ fderiv ℝ (f ∘ Φ) x (bD j)) =ᶠ[𝓝 u]
        fun x ↦ fderiv ℝ f (Φ x) (Lleft (bD j) x) := by
      filter_upwards [hD1] with x hx
      simp [hx, hLeft]
    rw [hev.fderiv_eq]
    have hdf : HasFDerivAt (fun x ↦ fderiv ℝ f (Φ x))
        ((fderiv ℝ (fderiv ℝ f) (Φ u)).comp (L u)) u :=
      (((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp u (hFD u))
    rw [(hdf.clm_apply (Lleft (bD j)).hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hSelf]
    rw [← hLeft (bD j) u, add_comm]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ Φ) bD) u,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f bd) (Φ u)]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← map_sum, ← Finset.smul_sum, hSum,
    smul_zero, map_zero, add_zero]
  set H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] F :=
    fderiv ℝ (fderiv ℝ f) (Φ u)
  have hexpand : ∀ v : EuclideanSpace ℝ (Fin d),
      H v v = ∑ a : Fin d, ∑ c : Fin d, (v a * v c) • H (bd a) (bd c) := fun v ↦ by
    have hv : v = ∑ a : Fin d, v a • bd a := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp [bd, EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, sum_apply, map_smul, smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : (∑ a : Fin d, ∑ j : Fin D, ∑ c : Fin d,
      (L u (bD j) a * L u (bD j) c) • H (bd a) (bd c)) =
    ∑ a : Fin d, ∑ c : Fin d,
      (∑ j : Fin D, L u (bD j) a * L u (bD j) c) • H (bd a) (bd c) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_smul ..).symm
  rw [hswap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsum : (∑ c : Fin d, (∑ j : Fin D, L u (bD j) a * L u (bD j) c) • H (bd a) (bd c)) =
      ∑ c : Fin d, (if a = c then 4 * ‖u‖ ^ 2 else 0) • H (bd a) (bd c) :=
    Finset.sum_congr rfl fun c _ ↦ by rw [hOrth a c]
  rw [hsum, Finset.sum_eq_single a (fun c _ hca ↦ by simp [Ne.symm hca]) (by simp),
    ite_eq_left rfl, iteratedFDeriv_two_apply]
  rfl

/-! ### 1. The 2D Levi-Civita Quadratic Map -/

/-- The 2D Levi-Civita quadratic map `ℝ² → ℝ²`, corresponding to complex squaring
`(u₀ + i u₁) ↦ (u₀² - u₁², 2 u₀ u₁)`. -/
def leviCivitaMap (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0 ^ 2 - u 1 ^ 2, 2 * (u 0 * u 1)]

theorem leviCivitaMap_def (u : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaMap u = WithLp.toLp 2 ![u 0 ^ 2 - u 1 ^ 2, 2 * (u 0 * u 1)] := by
  rw [leviCivitaMap]

@[simp]
theorem leviCivitaMap_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaMap u 0 = u 0 ^ 2 - u 1 ^ 2 := by
  rw [leviCivitaMap]; rfl

@[simp]
theorem leviCivitaMap_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaMap u 1 = 2 * (u 0 * u 1) := by
  rw [leviCivitaMap]; rfl

@[simp]
theorem leviCivitaMap_zero : leviCivitaMap 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem leviCivitaMap_neg (u : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaMap (-u) = leviCivitaMap u := by
  ext i; fin_cases i <;> simp

/-- Exact Euclidean norm identity for the Levi-Civita map: `‖leviCivitaMap u‖ = ‖u‖ ^ 2`. -/
@[simp]
theorem norm_leviCivitaMap (u : EuclideanSpace ℝ (Fin 2)) :
    ‖leviCivitaMap u‖ = ‖u‖ ^ 2 := by
  have hsq : ‖leviCivitaMap u‖ ^ 2 = (‖u‖ ^ 2) ^ 2 := by
    rw [norm_sq_euc2, norm_sq_euc2]
    simp only [leviCivitaMap_apply_zero, leviCivitaMap_apply_one]
    ring
  nlinarith [norm_nonneg (leviCivitaMap u), sq_nonneg ‖u‖]

@[simp]
theorem leviCivitaMap_eq_zero_iff (u : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaMap u = 0 ↔ u = 0 := by
  rw [← norm_eq_zero, norm_leviCivitaMap, sq_eq_zero_iff, norm_eq_zero]

/-- The 2D Levi-Civita map is surjective onto `ℝ²`. -/
theorem leviCivitaMap_surjective : Function.Surjective leviCivitaMap := by
  intro x
  by_cases hpos : 0 < ‖x‖ + x 0
  · let a := Real.sqrt ((‖x‖ + x 0) / 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (half_pos hpos)
    have ha2 : a ^ 2 = (‖x‖ + x 0) / 2 := Real.sq_sqrt (by positivity)
    have ha4 : 4 * a ^ 4 = (‖x‖ + x 0) ^ 2 := by nlinarith [ha2]
    have hx2 : x 1 ^ 2 = ‖x‖ ^ 2 - x 0 ^ 2 := by linarith [norm_sq_euc2 x]
    refine ⟨WithLp.toLp 2 ![a, x 1 / (2 * a)], ?_⟩
    ext i; revert i; refine forall_fin2.2 ⟨?_, ?_⟩
    · rw [leviCivitaMap_apply_zero]
      change a ^ 2 - (x 1 / (2 * a)) ^ 2 = x 0
      field_simp [ha.ne']; nlinarith [ha2, ha4, hx2]
    · rw [leviCivitaMap_apply_one]
      change 2 * (a * (x 1 / (2 * a))) = x 1
      field_simp [ha.ne']
  · have hnorm_ge : 0 ≤ ‖x‖ - x 0 := by
      have h0 : |x 0| ≤ ‖x‖ := by
        have := norm_sq_euc2 x
        nlinarith [sq_nonneg (x 1), norm_nonneg x, sq_abs (x 0)]
      linarith [le_abs_self (x 0)]
    have hx1_sq : x 1 ^ 2 ≤ 0 := by
      have hprod : (‖x‖ + x 0) * (‖x‖ - x 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) hnorm_ge
      linarith [norm_sq_euc2 x, hprod]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), hx1_sq]
    have hx0_nonpos : x 0 ≤ 0 := by linarith [norm_nonneg x, not_lt.mp hpos]
    refine ⟨WithLp.toLp 2 ![0, Real.sqrt (-x 0)], ?_⟩
    ext i; revert i; refine forall_fin2.2 ⟨?_, ?_⟩
    · rw [leviCivitaMap_apply_zero]
      change 0 ^ 2 - Real.sqrt (-x 0) ^ 2 = x 0
      rw [Real.sq_sqrt (by linarith)]; ring
    · rw [leviCivitaMap_apply_one]
      change 2 * (0 * Real.sqrt (-x 0)) = x 1
      simp [hx1]

/-- Global smoothness of `leviCivitaMap`. -/
theorem contDiff_leviCivitaMap : ContDiff ℝ ∞ leviCivitaMap := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hpi : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦
      e (leviCivitaMap u) i) := by
    refine contDiff_pi.2 (forall_fin2.2 ⟨?_, ?_⟩)
    · have heq : (fun u ↦ e (leviCivitaMap u) 0) = fun u ↦ p0 u ^ 2 - p1 u ^ 2 := by
        ext u; simp [e, p0, p1]
      rw [heq]; exact (p0.contDiff.pow 2).sub (p1.contDiff.pow 2)
    · have heq : (fun u ↦ e (leviCivitaMap u) 1) = fun u ↦ 2 * (p0 u * p1 u) := by
        ext u; simp [e, p0, p1]
      rw [heq]; exact contDiff_const.mul (p0.contDiff.mul p1.contDiff)
  simpa [Function.comp_def] using e.symm.contDiff.comp hpi

/-- Explicit Fréchet derivative of `leviCivitaMap` at `u ∈ ℝ²`. -/
def leviCivitaFDeriv (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ WithLp.toLp 2 ![2 * (u 0 * h 0 - u 1 * h 1), 2 * (u 0 * h 1 + u 1 * h 0)]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp]
theorem leviCivitaFDeriv_apply_zero (u h : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaFDeriv u h 0 = 2 * (u 0 * h 0 - u 1 * h 1) := by
  rw [leviCivitaFDeriv]; rfl

@[simp]
theorem leviCivitaFDeriv_apply_one (u h : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaFDeriv u h 1 = 2 * (u 0 * h 1 + u 1 * h 0) := by
  rw [leviCivitaFDeriv]; rfl

private def leviCivitaFDerivLeft (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ leviCivitaFDeriv x v
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma leviCivitaFDerivLeft_apply (v x : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaFDeriv x v = leviCivitaFDerivLeft v x := rfl

private lemma leviCivitaFDerivLeft_self (v : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaFDerivLeft v v = (2 : ℝ) • leviCivitaMap v := by
  ext i
  change leviCivitaFDeriv v v i = 2 * leviCivitaMap v i
  fin_cases i <;> simp <;> ring

/-- Pointwise Fréchet differentiability of `leviCivitaMap`. -/
theorem hasFDerivAt_leviCivitaMap (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt leviCivitaMap (leviCivitaFDeriv u) u := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun i ↦ (ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp (leviCivitaFDeriv u))
  have hpi : HasFDerivAt (fun x i ↦ e (leviCivitaMap x) i) (ContinuousLinearMap.pi g) u := by
    rw [hasFDerivAt_pi]; refine forall_fin2.2 ⟨?_, ?_⟩
    · have heq : (fun x ↦ e (leviCivitaMap x) 0) = fun x ↦ p 0 x ^ 2 - p 1 x ^ 2 := by
        ext x; simp [e, p]
      rw [heq]
      exact ((((p 0).hasFDerivAt (x := u)).pow 2).sub
          (((p 1).hasFDerivAt (x := u)).pow 2)).congr_fderiv
        (by ext h; simp [g, e, p]; ring)
    · have heq : (fun x ↦ e (leviCivitaMap x) 1) = fun x ↦ 2 * (p 0 x * p 1 x) := by
        ext x; simp [e, p]
      rw [heq]
      exact ((((p 0).hasFDerivAt (x := u)).mul
          ((p 1).hasFDerivAt (x := u))).const_mul 2).congr_fderiv
        (by ext h; simp [g, e, p]; ring)
  have hcomp := e.symm.hasFDerivAt.comp u hpi
  change HasFDerivAt (fun x ↦ e.symm (fun i ↦ e (leviCivitaMap x) i)) _ u at hcomp
  rw [show (fun x ↦ e.symm (fun i ↦ e (leviCivitaMap x) i)) = leviCivitaMap from
    funext fun _ ↦ by simp] at hcomp
  exact hcomp.congr_fderiv (by ext h i; fin_cases i <;> simp [g, e])

private lemma sum_leviCivitaMap_basis :
    ∑ j : Fin 2, leviCivitaMap (EuclideanSpace.basisFun (Fin 2) ℝ j) = 0 := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
  fin_cases i <;> dsimp only <;> simp [EuclideanSpace.basisFun_apply]

/-- Harmonicity of `leviCivitaMap` on `ℝ²`. -/
theorem laplacian_leviCivitaMap (u : EuclideanSpace ℝ (Fin 2)) :
    Δ leviCivitaMap u = 0 :=
  laplacian_eq_zero_of_quadratic contDiff_leviCivitaMap hasFDerivAt_leviCivitaMap
    leviCivitaFDerivLeft_apply leviCivitaFDerivLeft_self sum_leviCivitaMap_basis u

/-- **Exact Levi-Civita Laplacian intertwining**: for every normed-space-valued function
`f : ℝ² → F` that is `C²` at `leviCivitaMap u`,
`Δ (f ∘ leviCivitaMap) u = (4 * ‖u‖ ^ 2) • Δ f (leviCivitaMap u)`. -/
theorem laplacian_comp_leviCivitaMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} {u : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (leviCivitaMap u)) :
    Δ (f ∘ leviCivitaMap) u = (4 * ‖u‖ ^ 2) • Δ f (leviCivitaMap u) := by
  refine laplacian_comp_of_quadratic contDiff_leviCivitaMap hasFDerivAt_leviCivitaMap
    leviCivitaFDerivLeft_apply leviCivitaFDerivLeft_self
    sum_leviCivitaMap_basis (fun a c ↦ ?_) hf
  rw [norm_sq_euc2, Fin.sum_univ_two]
  fin_cases a <;> fin_cases c <;> dsimp only <;>
    simp [EuclideanSpace.basisFun_apply] <;> ring

/-! ### 2. The 8 × 8 Hurwitz–Radon Matrix and 8D Hurwitz Quadratic Map -/

private def hurwitzRow (u : EuclideanSpace ℝ (Fin 8)) : Fin 8 → Fin 8 → ℝ
  | 0 => ![ u 0,  u 1,  u 2,  u 3, -u 4, -u 5, -u 6, -u 7]
  | 1 => ![ u 4,  u 5, -u 6, -u 7,  u 0,  u 1, -u 2, -u 3]
  | 2 => ![ u 5, -u 4,  u 7, -u 6, -u 1,  u 0, -u 3,  u 2]
  | 3 => ![ u 6,  u 7,  u 4,  u 5,  u 2,  u 3,  u 0,  u 1]
  | 4 => ![ u 7, -u 6, -u 5,  u 4,  u 3, -u 2, -u 1,  u 0]
  | 5 => ![ u 1, -u 0,  u 3, -u 2,  u 5, -u 4,  u 7, -u 6]
  | 6 => ![ u 2, -u 3, -u 0,  u 1, -u 6,  u 7,  u 4, -u 5]
  | 7 => ![ u 3,  u 2, -u 1, -u 0, -u 7, -u 6,  u 5,  u 4]

/-- The `8 × 8` Hurwitz–Radon linear matrix `H(u)` whose first five rows generate the 8D-to-5D
Hurwitz quadratic map `(H(u) *ᵥ u)_{0..4}` and whose last three rows annihilate `u` and span the
quaternionic `S³` fiber tangent space. -/
def hurwitzMatrix (u : EuclideanSpace ℝ (Fin 8)) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of (hurwitzRow u)

theorem hurwitzMatrix_def (u : EuclideanSpace ℝ (Fin 8)) (r c : Fin 8) :
    hurwitzMatrix u r c =
      (Matrix.of ![![ u 0,  u 1,  u 2,  u 3, -u 4, -u 5, -u 6, -u 7],
                   ![ u 4,  u 5, -u 6, -u 7,  u 0,  u 1, -u 2, -u 3],
                   ![ u 5, -u 4,  u 7, -u 6, -u 1,  u 0, -u 3,  u 2],
                   ![ u 6,  u 7,  u 4,  u 5,  u 2,  u 3,  u 0,  u 1],
                   ![ u 7, -u 6, -u 5,  u 4,  u 3, -u 2, -u 1,  u 0],
                   ![ u 1, -u 0,  u 3, -u 2,  u 5, -u 4,  u 7, -u 6],
                   ![ u 2, -u 3, -u 0,  u 1, -u 6,  u 7,  u 4, -u 5],
                   ![ u 3,  u 2, -u 1, -u 0, -u 7, -u 6,  u 5,  u 4]]) r c := by
  rw [hurwitzMatrix]
  fin_cases r <;> rfl

private lemma hurwitzMatrix_eq_row (u : EuclideanSpace ℝ (Fin 8)) (r c : Fin 8) :
    hurwitzMatrix u r c = hurwitzRow u r c := by
  rw [hurwitzMatrix]; rfl

/-- The 8D Hurwitz (quaternionic Hopf) quadratic map `ℝ⁸ → ℝ⁵`. -/
def hurwitzMap (u : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 4 ^ 2 - u 5 ^ 2 - u 6 ^ 2 - u 7 ^ 2,
    2 * (u 0 * u 4 + u 1 * u 5 - u 2 * u 6 - u 3 * u 7),
    2 * (u 0 * u 5 - u 1 * u 4 + u 2 * u 7 - u 3 * u 6),
    2 * (u 0 * u 6 + u 1 * u 7 + u 2 * u 4 + u 3 * u 5),
    2 * (u 0 * u 7 - u 1 * u 6 - u 2 * u 5 + u 3 * u 4)]

theorem hurwitzMap_def (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMap u = WithLp.toLp 2 ![
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 4 ^ 2 - u 5 ^ 2 - u 6 ^ 2 - u 7 ^ 2,
      2 * (u 0 * u 4 + u 1 * u 5 - u 2 * u 6 - u 3 * u 7),
      2 * (u 0 * u 5 - u 1 * u 4 + u 2 * u 7 - u 3 * u 6),
      2 * (u 0 * u 6 + u 1 * u 7 + u 2 * u 4 + u 3 * u 5),
      2 * (u 0 * u 7 - u 1 * u 6 - u 2 * u 5 + u 3 * u 4)] := by
  rw [hurwitzMap]

@[simp]
theorem hurwitzMap_apply_zero (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMap u 0 =
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 4 ^ 2 - u 5 ^ 2 - u 6 ^ 2 - u 7 ^ 2 := by
  rw [hurwitzMap]; rfl

@[simp]
theorem hurwitzMap_apply_one (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMap u 1 = 2 * (u 0 * u 4 + u 1 * u 5 - u 2 * u 6 - u 3 * u 7) := by
  rw [hurwitzMap]; rfl

@[simp]
theorem hurwitzMap_apply_two (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMap u 2 = 2 * (u 0 * u 5 - u 1 * u 4 + u 2 * u 7 - u 3 * u 6) := by
  rw [hurwitzMap]; rfl

@[simp]
theorem hurwitzMap_apply_three (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMap u 3 = 2 * (u 0 * u 6 + u 1 * u 7 + u 2 * u 4 + u 3 * u 5) := by
  rw [hurwitzMap]; rfl

@[simp]
theorem hurwitzMap_apply_four (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMap u 4 = 2 * (u 0 * u 7 - u 1 * u 6 - u 2 * u 5 + u 3 * u 4) := by
  rw [hurwitzMap]; rfl

@[simp]
theorem hurwitzMap_zero : hurwitzMap 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Rows `0..4` of `hurwitzMatrix u *ᵥ u` reproduce `hurwitzMap u`. -/
theorem hurwitzMatrix_mul_vec_apply_lt_five (u : EuclideanSpace ℝ (Fin 8)) (j : Fin 5) :
    (hurwitzMatrix u *ᵥ WithLp.ofLp u) ⟨j.val, by omega⟩ = hurwitzMap u j := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hurwitzMatrix_eq_row]
  fin_cases j <;> dsimp only [hurwitzRow] <;> simp <;> ring

/-- Rows `5..7` of `hurwitzMatrix u *ᵥ u` vanish identically. -/
theorem hurwitzMatrix_mul_vec_apply_ge_five (u : EuclideanSpace ℝ (Fin 8)) (a : Fin 3) :
    (hurwitzMatrix u *ᵥ WithLp.ofLp u) ⟨a.val + 5, by omega⟩ = 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hurwitzMatrix_eq_row]
  fin_cases a <;> dsimp only [hurwitzRow] <;> simp <;> ring

private lemma hurwitzRow_dot (u : EuclideanSpace ℝ (Fin 8)) (i j : Fin 8) :
    ∑ k : Fin 8, hurwitzRow u i k * hurwitzRow u j k =
      if i = j then ‖u‖ ^ 2 else 0 := by
  rw [norm_sq_euc8, Fin.sum_univ_eight]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    fin_cases i <;> dsimp [hurwitzRow] <;> ring
  · rw [ite_eq_right hij]
    fin_cases i <;> fin_cases j <;> first | contradiction | (dsimp [hurwitzRow]; ring)

private lemma hurwitzCol_dot (u : EuclideanSpace ℝ (Fin 8)) (i j : Fin 8) :
    ∑ k : Fin 8, hurwitzRow u k i * hurwitzRow u k j =
      if i = j then ‖u‖ ^ 2 else 0 := by
  rw [norm_sq_euc8, Fin.sum_univ_eight]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    fin_cases i <;> dsimp [hurwitzRow] <;> ring
  · rw [ite_eq_right hij]
    fin_cases i <;> fin_cases j <;> first | contradiction | (dsimp [hurwitzRow]; ring)

/-- Row orthogonality of the Hurwitz–Radon matrix: `H(u) * H(u)ᵀ = ‖u‖² • I₈`. -/
theorem hurwitzMatrix_mul_transpose (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMatrix u * (hurwitzMatrix u)ᵀ = (‖u‖ ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hurwitzMatrix_eq_row, hurwitzRow_dot,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Column orthogonality of the Hurwitz–Radon matrix: `H(u)ᵀ * H(u) = ‖u‖² • I₈`. -/
theorem transpose_mul_hurwitzMatrix (u : EuclideanSpace ℝ (Fin 8)) :
    (hurwitzMatrix u)ᵀ * hurwitzMatrix u = (‖u‖ ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hurwitzMatrix_eq_row, hurwitzCol_dot,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Divergence-free property of every row of `hurwitzMatrix`: `∑ ν, ∂(H_{μ,ν})/∂u_ν = 0`. -/
theorem sum_deriv_hurwitzMatrix_col (u : EuclideanSpace ℝ (Fin 8)) (μ : Fin 8) :
    ∑ ν : Fin 8, deriv (fun t : ℝ ↦
      hurwitzMatrix (u + t • EuclideanSpace.basisFun (Fin 8) ℝ ν) μ ν) 0 = 0 := by
  have hlin_add : ∀ c : ℝ, deriv (fun t : ℝ ↦ c + t) 0 = 1 := fun _ ↦ by simp
  have hlin_neg : ∀ c : ℝ, deriv (fun t : ℝ ↦ -t + -c) 0 = -1 := fun _ ↦ by simp
  have hterm : ∀ ν : Fin 8,
      deriv (fun t : ℝ ↦ hurwitzMatrix (u + t • EuclideanSpace.basisFun (Fin 8) ℝ ν) μ ν) 0 =
        hurwitzRow (EuclideanSpace.basisFun (Fin 8) ℝ ν) μ ν := fun ν ↦ by
    simp only [hurwitzMatrix_eq_row]
    fin_cases μ <;> fin_cases ν <;> dsimp [hurwitzRow] <;>
      simp [EuclideanSpace.basisFun_apply, hlin_add, hlin_neg]
  simp_rw [hterm, Fin.sum_univ_eight]
  fin_cases μ <;> dsimp [hurwitzRow] <;> simp [EuclideanSpace.basisFun_apply]

/-- **Euler `(8, 5)` norm-square identity**: `‖hurwitzMap u‖ = ‖u‖ ^ 2` for all `u ∈ ℝ⁸`. -/
@[simp]
theorem norm_hurwitzMap (u : EuclideanSpace ℝ (Fin 8)) :
    ‖hurwitzMap u‖ = ‖u‖ ^ 2 := by
  have hsq : ‖hurwitzMap u‖ ^ 2 = (‖u‖ ^ 2) ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc8]
    simp only [hurwitzMap_apply_zero, hurwitzMap_apply_one, hurwitzMap_apply_two,
      hurwitzMap_apply_three, hurwitzMap_apply_four]
    ring
  nlinarith [norm_nonneg (hurwitzMap u), sq_nonneg ‖u‖]

@[simp]
theorem hurwitzMap_eq_zero_iff (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMap u = 0 ↔ u = 0 := by
  rw [← norm_eq_zero, norm_hurwitzMap, sq_eq_zero_iff, norm_eq_zero]

/-- Surjectivity of `hurwitzMap : ℝ⁸ → ℝ⁵`. -/
theorem hurwitzMap_surjective : Function.Surjective hurwitzMap := by
  intro x
  by_cases hpos : 0 < ‖x‖ + x 0
  · let a := Real.sqrt ((‖x‖ + x 0) / 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (half_pos hpos)
    have ha2 : a ^ 2 = (‖x‖ + x 0) / 2 := Real.sq_sqrt (by positivity)
    have ha4 : 4 * a ^ 4 = (‖x‖ + x 0) ^ 2 := by nlinarith [ha2]
    have hx2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 = ‖x‖ ^ 2 - x 0 ^ 2 := by
      linarith [norm_sq_euc5 x]
    refine ⟨WithLp.toLp 2 ![a, 0, 0, 0,
      x 1 / (2 * a), x 2 / (2 * a), x 3 / (2 * a), x 4 / (2 * a)], ?_⟩
    ext j; revert j; refine forall_fin5.2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hurwitzMap_apply_zero]
      change a ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 - (x 1 / (2 * a)) ^ 2 - (x 2 / (2 * a)) ^ 2 -
        (x 3 / (2 * a)) ^ 2 - (x 4 / (2 * a)) ^ 2 = x 0
      field_simp [ha.ne']; nlinarith [ha2, ha4, hx2]
    · rw [hurwitzMap_apply_one]
      change 2 * (a * (x 1 / (2 * a)) + 0 * (x 2 / (2 * a)) -
        0 * (x 3 / (2 * a)) - 0 * (x 4 / (2 * a))) = x 1
      field_simp [ha.ne']; ring
    · rw [hurwitzMap_apply_two]
      change 2 * (a * (x 2 / (2 * a)) - 0 * (x 1 / (2 * a)) +
        0 * (x 4 / (2 * a)) - 0 * (x 3 / (2 * a))) = x 2
      field_simp [ha.ne']; ring
    · rw [hurwitzMap_apply_three]
      change 2 * (a * (x 3 / (2 * a)) + 0 * (x 4 / (2 * a)) +
        0 * (x 1 / (2 * a)) + 0 * (x 2 / (2 * a))) = x 3
      field_simp [ha.ne']; ring
    · rw [hurwitzMap_apply_four]
      change 2 * (a * (x 4 / (2 * a)) - 0 * (x 3 / (2 * a)) -
        0 * (x 2 / (2 * a)) + 0 * (x 1 / (2 * a))) = x 4
      field_simp [ha.ne']; ring
  · have hnorm_ge : 0 ≤ ‖x‖ - x 0 := by
      have h0 : |x 0| ≤ ‖x‖ := by
        have := norm_sq_euc5 x
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4),
          norm_nonneg x, sq_abs (x 0)]
      linarith [le_abs_self (x 0)]
    have hrest_sq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ 0 := by
      have hprod : (‖x‖ + x 0) * (‖x‖ - x 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) hnorm_ge
      linarith [norm_sq_euc5 x, hprod]
    have hx1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), hrest_sq]
    have hx2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), hrest_sq]
    have hx3 : x 3 = 0 := by
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), hrest_sq]
    have hx4 : x 4 = 0 := by
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), hrest_sq]
    have hx0_nonpos : x 0 ≤ 0 := by linarith [norm_nonneg x, not_lt.mp hpos]
    refine ⟨WithLp.toLp 2 ![0, 0, 0, 0, Real.sqrt (-x 0), 0, 0, 0], ?_⟩
    ext j; revert j; refine forall_fin5.2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hurwitzMap_apply_zero]
      change 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 - Real.sqrt (-x 0) ^ 2 - 0 ^ 2 - 0 ^ 2 - 0 ^ 2 = x 0
      rw [Real.sq_sqrt (by linarith)]; ring
    · simp [hx1]
    · simp [hx2]
    · simp [hx3]
    · simp [hx4]

/-! ### 3. Quaternionic `S³` Fiber Generators and Scaling-Isometric Fiber Action -/

private def fiberGenRow : Fin 3 → Fin 8 → Fin 8 → ℝ
  | 0, 0 => ![ 0,  1,  0,  0,  0,  0,  0,  0]
  | 0, 1 => ![-1,  0,  0,  0,  0,  0,  0,  0]
  | 0, 2 => ![ 0,  0,  0,  1,  0,  0,  0,  0]
  | 0, 3 => ![ 0,  0, -1,  0,  0,  0,  0,  0]
  | 0, 4 => ![ 0,  0,  0,  0,  0,  1,  0,  0]
  | 0, 5 => ![ 0,  0,  0,  0, -1,  0,  0,  0]
  | 0, 6 => ![ 0,  0,  0,  0,  0,  0,  0,  1]
  | 0, 7 => ![ 0,  0,  0,  0,  0,  0, -1,  0]
  | 1, 0 => ![ 0,  0,  1,  0,  0,  0,  0,  0]
  | 1, 1 => ![ 0,  0,  0, -1,  0,  0,  0,  0]
  | 1, 2 => ![-1,  0,  0,  0,  0,  0,  0,  0]
  | 1, 3 => ![ 0,  1,  0,  0,  0,  0,  0,  0]
  | 1, 4 => ![ 0,  0,  0,  0,  0,  0, -1,  0]
  | 1, 5 => ![ 0,  0,  0,  0,  0,  0,  0,  1]
  | 1, 6 => ![ 0,  0,  0,  0,  1,  0,  0,  0]
  | 1, 7 => ![ 0,  0,  0,  0,  0, -1,  0,  0]
  | 2, 0 => ![ 0,  0,  0,  1,  0,  0,  0,  0]
  | 2, 1 => ![ 0,  0,  1,  0,  0,  0,  0,  0]
  | 2, 2 => ![ 0, -1,  0,  0,  0,  0,  0,  0]
  | 2, 3 => ![-1,  0,  0,  0,  0,  0,  0,  0]
  | 2, 4 => ![ 0,  0,  0,  0,  0,  0,  0, -1]
  | 2, 5 => ![ 0,  0,  0,  0,  0,  0, -1,  0]
  | 2, 6 => ![ 0,  0,  0,  0,  0,  1,  0,  0]
  | 2, 7 => ![ 0,  0,  0,  0,  1,  0,  0,  0]

/-- The three `8 × 8` skew-symmetric orthogonal quaternionic fiber generator matrices `G₀, G₁, G₂`
induced by rows `5, 6, 7` of `hurwitzMatrix`. -/
def hurwitzFiberGen (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of (fiberGenRow a)

private lemma hurwitzFiberGen_eq_row (a : Fin 3) (μ ν : Fin 8) :
    hurwitzFiberGen a μ ν = fiberGenRow a μ ν := by
  rw [hurwitzFiberGen]; rfl

theorem hurwitzFiberGen_def (a : Fin 3) (μ ν : Fin 8) :
    hurwitzFiberGen a μ ν =
      hurwitzMatrix (EuclideanSpace.basisFun (Fin 8) ℝ ν) ⟨a.val + 5, by omega⟩ μ := by
  rw [hurwitzFiberGen_eq_row, hurwitzMatrix_eq_row]
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
    dsimp [fiberGenRow, hurwitzRow] <;> simp [EuclideanSpace.basisFun_apply]

/-- The `a`-th tangent fiber vector field on `ℝ⁸`, equal to row `5 + a` of `hurwitzMatrix u`. -/
def hurwitzFiberVec (a : Fin 3) (u : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (hurwitzFiberGen a *ᵥ WithLp.ofLp u)

theorem hurwitzFiberVec_def (a : Fin 3) (u : EuclideanSpace ℝ (Fin 8)) (μ : Fin 8) :
    hurwitzFiberVec a u μ = hurwitzMatrix u ⟨a.val + 5, by omega⟩ μ := by
  rw [hurwitzFiberVec, hurwitzMatrix_eq_row]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hurwitzFiberGen_eq_row]
  fin_cases a <;> fin_cases μ <;> dsimp [fiberGenRow, hurwitzRow] <;> ring

private lemma hurwitzFiberVec_eq_row (a : Fin 3) (u : EuclideanSpace ℝ (Fin 8)) (μ : Fin 8) :
    hurwitzFiberVec a u μ = hurwitzRow u ⟨a.val + 5, by omega⟩ μ := by
  rw [hurwitzFiberVec_def, hurwitzMatrix_eq_row]

/-- The 4-parameter quaternionic action `q • u = q₀ u + q₁ G₀ u + q₂ G₁ u + q₃ G₂ u` on `ℝ⁸`,
restricting for unit `q ∈ S³` to the isometric `SU(2)` fiber action of `hurwitzMap`. -/
def hurwitzQuatAct (q : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) :=
  q 0 • u + q 1 • hurwitzFiberVec 0 u + q 2 • hurwitzFiberVec 1 u + q 3 • hurwitzFiberVec 2 u

theorem hurwitzQuatAct_def (q : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzQuatAct q u =
      q 0 • u + q 1 • hurwitzFiberVec 0 u + q 2 • hurwitzFiberVec 1 u +
        q 3 • hurwitzFiberVec 2 u := by
  rw [hurwitzQuatAct]

/-- Skew-symmetry of the fiber generators `G_aᵀ = -G_a`. -/
theorem transpose_hurwitzFiberGen (a : Fin 3) :
    (hurwitzFiberGen a)ᵀ = -hurwitzFiberGen a := by
  ext μ ν
  rw [Matrix.transpose_apply, Matrix.neg_apply, hurwitzFiberGen_eq_row, hurwitzFiberGen_eq_row]
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;> dsimp [fiberGenRow] <;> norm_num

/-- Complex-structure identity `G_a * G_a = -I₈` for each fiber generator `a ∈ {0, 1, 2}`. -/
theorem hurwitzFiberGen_sq (a : Fin 3) :
    hurwitzFiberGen a * hurwitzFiberGen a = -(1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext μ ν
  rw [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.neg_apply, Matrix.one_apply]
  simp only [hurwitzFiberGen_eq_row]
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;> dsimp [fiberGenRow] <;> norm_num

/-- Quaternionic anti-multiplication law `G₀ * G₁ = -G₂`. -/
theorem hurwitzFiberGen_zero_mul_one :
    hurwitzFiberGen 0 * hurwitzFiberGen 1 = -hurwitzFiberGen 2 := by
  ext μ ν
  rw [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.neg_apply]
  simp only [hurwitzFiberGen_eq_row]
  fin_cases μ <;> fin_cases ν <;> dsimp [fiberGenRow] <;> norm_num

/-- Lie bracket `[G₀, G₁] = -2 • G₂` of the fiber generators. -/
theorem commutator_hurwitzFiberGen_zero_one :
    hurwitzFiberGen 0 * hurwitzFiberGen 1 - hurwitzFiberGen 1 * hurwitzFiberGen 0 =
      (-2 : ℝ) • hurwitzFiberGen 2 := by
  ext μ ν
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight,
    Fin.sum_univ_eight, Matrix.smul_apply, smul_eq_mul]
  simp only [hurwitzFiberGen_eq_row]
  fin_cases μ <;> fin_cases ν <;> dsimp [fiberGenRow] <;> norm_num

/-- Lie bracket `[G₁, G₂] = -2 • G₀` of the fiber generators. -/
theorem commutator_hurwitzFiberGen_one_two :
    hurwitzFiberGen 1 * hurwitzFiberGen 2 - hurwitzFiberGen 2 * hurwitzFiberGen 1 =
      (-2 : ℝ) • hurwitzFiberGen 0 := by
  ext μ ν
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight,
    Fin.sum_univ_eight, Matrix.smul_apply, smul_eq_mul]
  simp only [hurwitzFiberGen_eq_row]
  fin_cases μ <;> fin_cases ν <;> dsimp [fiberGenRow] <;> norm_num

/-- Lie bracket `[G₂, G₀] = -2 • G₁` of the fiber generators. -/
theorem commutator_hurwitzFiberGen_two_zero :
    hurwitzFiberGen 2 * hurwitzFiberGen 0 - hurwitzFiberGen 0 * hurwitzFiberGen 2 =
      (-2 : ℝ) • hurwitzFiberGen 1 := by
  ext μ ν
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight,
    Fin.sum_univ_eight, Matrix.smul_apply, smul_eq_mul]
  simp only [hurwitzFiberGen_eq_row]
  fin_cases μ <;> fin_cases ν <;> dsimp [fiberGenRow] <;> norm_num

private lemma hurwitzQuatAct_coord (q : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 8)) (μ : Fin 8) :
    hurwitzQuatAct q u μ =
      q 0 * u μ + q 1 * hurwitzRow u 5 μ + q 2 * hurwitzRow u 6 μ + q 3 * hurwitzRow u 7 μ := by
  rw [hurwitzQuatAct_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hurwitzFiberVec_eq_row]
  rfl

/-- Norm multiplicativity of the quaternionic action: `‖hurwitzQuatAct q u‖ = ‖q‖ * ‖u‖`. -/
@[simp]
theorem norm_hurwitzQuatAct (q : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 8)) :
    ‖hurwitzQuatAct q u‖ = ‖q‖ * ‖u‖ := by
  have hsq : ‖hurwitzQuatAct q u‖ ^ 2 = (‖q‖ * ‖u‖) ^ 2 := by
    rw [mul_pow, norm_sq_euc8 (hurwitzQuatAct q u), norm_sq_euc4 q, norm_sq_euc8 u]
    simp only [hurwitzQuatAct_coord]
    dsimp [hurwitzRow]
    ring
  have hprod_nn : 0 ≤ ‖q‖ * ‖u‖ := mul_nonneg (norm_nonneg q) (norm_nonneg u)
  nlinarith [norm_nonneg (hurwitzQuatAct q u), hprod_nn, hsq]

/-- Exact homogeneity/fiber law: `hurwitzMap (hurwitzQuatAct q u) = (‖q‖ ^ 2) • hurwitzMap u`. -/
theorem hurwitzMap_hurwitzQuatAct (q : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMap (hurwitzQuatAct q u) = (‖q‖ ^ 2) • hurwitzMap u := by
  ext j; revert j
  refine forall_fin5.2 ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [PiLp.smul_apply, smul_eq_mul, norm_sq_euc4 q]
  · simp only [hurwitzMap_apply_zero, hurwitzQuatAct_coord]; dsimp [hurwitzRow]; ring
  · simp only [hurwitzMap_apply_one, hurwitzQuatAct_coord]; dsimp [hurwitzRow]; ring
  · simp only [hurwitzMap_apply_two, hurwitzQuatAct_coord]; dsimp [hurwitzRow]; ring
  · simp only [hurwitzMap_apply_three, hurwitzQuatAct_coord]; dsimp [hurwitzRow]; ring
  · simp only [hurwitzMap_apply_four, hurwitzQuatAct_coord]; dsimp [hurwitzRow]; ring

/-- **Isometric `S³` fiber invariance**: every unit quaternion `q ∈ ℝ⁴` (`‖q‖ = 1`) preserves
`hurwitzMap`. -/
theorem hurwitzMap_hurwitzQuatAct_of_norm_eq_one {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1)
    (u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzMap (hurwitzQuatAct q u) = hurwitzMap u := by
  rw [hurwitzMap_hurwitzQuatAct, hq, one_pow, one_smul]

/-! ### 4. Fréchet Derivative, Fiber Annihilation, and 8D-to-5D Laplacian Intertwining -/

/-- Global smoothness of `hurwitzMap`. -/
theorem contDiff_hurwitzMap : ContDiff ℝ ∞ hurwitzMap := by
  let e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] (Fin 5 → ℝ) := EuclideanSpace.equiv (Fin 5) ℝ
  let p : Fin 8 → EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
    fun μ ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 ↦ ℝ) μ
  have hpi : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 8) ↦ fun j : Fin 5 ↦
      e (hurwitzMap u) j) := by
    refine contDiff_pi.2 (forall_fin5.2 ⟨?_, ?_, ?_, ?_, ?_⟩)
    · have heq : (fun u ↦ e (hurwitzMap u) 0) = fun u ↦
          p 0 u ^ 2 + p 1 u ^ 2 + p 2 u ^ 2 + p 3 u ^ 2 -
          p 4 u ^ 2 - p 5 u ^ 2 - p 6 u ^ 2 - p 7 u ^ 2 := by ext u; simp [e, p]
      rw [heq]; fun_prop
    · have heq : (fun u ↦ e (hurwitzMap u) 1) = fun u ↦
          2 * (p 0 u * p 4 u + p 1 u * p 5 u - p 2 u * p 6 u - p 3 u * p 7 u) := by
        ext u; simp [e, p]
      rw [heq]; fun_prop
    · have heq : (fun u ↦ e (hurwitzMap u) 2) = fun u ↦
          2 * (p 0 u * p 5 u - p 1 u * p 4 u + p 2 u * p 7 u - p 3 u * p 6 u) := by
        ext u; simp [e, p]
      rw [heq]; fun_prop
    · have heq : (fun u ↦ e (hurwitzMap u) 3) = fun u ↦
          2 * (p 0 u * p 6 u + p 1 u * p 7 u + p 2 u * p 4 u + p 3 u * p 5 u) := by
        ext u; simp [e, p]
      rw [heq]; fun_prop
    · have heq : (fun u ↦ e (hurwitzMap u) 4) = fun u ↦
          2 * (p 0 u * p 7 u - p 1 u * p 6 u - p 2 u * p 5 u + p 3 u * p 4 u) := by
        ext u; simp [e, p]
      rw [heq]; fun_prop
  simpa [Function.comp_def] using e.symm.contDiff.comp hpi

/-- Explicit Fréchet derivative `2 H_{0..4}(u)` of `hurwitzMap` at `u ∈ ℝ⁸`. -/
def hurwitzFDeriv (u : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ WithLp.toLp 2 (fun j : Fin 5 ↦
        2 * ∑ μ : Fin 8, hurwitzMatrix u ⟨j.val, by omega⟩ μ * h μ)
      map_add' := fun x y ↦ by
        ext j
        change 2 * ∑ μ : Fin 8, hurwitzMatrix u ⟨j.val, by omega⟩ μ * (x μ + y μ) =
          2 * ∑ μ : Fin 8, hurwitzMatrix u ⟨j.val, by omega⟩ μ * x μ +
            2 * ∑ μ : Fin 8, hurwitzMatrix u ⟨j.val, by omega⟩ μ * y μ
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ ↦ by ring }

@[simp]
theorem hurwitzFDeriv_apply (u h : EuclideanSpace ℝ (Fin 8)) (j : Fin 5) :
    hurwitzFDeriv u h j = 2 * ∑ μ : Fin 8, hurwitzMatrix u ⟨j.val, by omega⟩ μ * h μ := by
  rw [hurwitzFDeriv]; rfl

private lemma hurwitzFDeriv_eq_row_sum (u h : EuclideanSpace ℝ (Fin 8)) (j : Fin 5) :
    hurwitzFDeriv u h j = 2 * ∑ μ : Fin 8, hurwitzRow u ⟨j.val, by omega⟩ μ * h μ := by
  rw [hurwitzFDeriv_apply]
  simp_rw [hurwitzMatrix_eq_row]

private def hurwitzFDerivLeft (v : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ hurwitzFDeriv u v
      map_add' := fun x y ↦ by
        ext j
        simp only [PiLp.add_apply, hurwitzFDeriv_eq_row_sum, Fin.sum_univ_eight]
        fin_cases j <;> dsimp [hurwitzRow] <;> ring
      map_smul' := fun c x ↦ by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, hurwitzFDeriv_eq_row_sum,
          Fin.sum_univ_eight]
        fin_cases j <;> dsimp [hurwitzRow] <;> ring }

private lemma hurwitzFDerivLeft_apply (v u : EuclideanSpace ℝ (Fin 8)) :
    hurwitzFDeriv u v = hurwitzFDerivLeft v u := rfl

private lemma hurwitzFDerivLeft_self (v : EuclideanSpace ℝ (Fin 8)) :
    hurwitzFDerivLeft v v = (2 : ℝ) • hurwitzMap v := by
  ext j
  change hurwitzFDeriv v v j = 2 * hurwitzMap v j
  rw [hurwitzFDeriv_eq_row_sum, Fin.sum_univ_eight]
  fin_cases j <;> dsimp only [hurwitzRow] <;> simp <;> ring

/-- Pointwise Fréchet differentiability of `hurwitzMap` (`∂x_j / ∂u_μ = 2 H_{j,μ}`). -/
theorem hasFDerivAt_hurwitzMap (u : EuclideanSpace ℝ (Fin 8)) :
    HasFDerivAt hurwitzMap (hurwitzFDeriv u) u := by
  let e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] (Fin 5 → ℝ) := EuclideanSpace.equiv (Fin 5) ℝ
  let p : Fin 8 → EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
    fun μ ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 ↦ ℝ) μ
  let g : Fin 5 → EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
    fun j ↦ (ContinuousLinearMap.proj j).comp (e.toContinuousLinearMap.comp (hurwitzFDeriv u))
  have hpi : HasFDerivAt (fun x j ↦ e (hurwitzMap x) j) (ContinuousLinearMap.pi g) u := by
    rw [hasFDerivAt_pi]; refine forall_fin5.2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · have heq : (fun x ↦ e (hurwitzMap x) 0) = fun x ↦
          p 0 x ^ 2 + p 1 x ^ 2 + p 2 x ^ 2 + p 3 x ^ 2 -
          p 4 x ^ 2 - p 5 x ^ 2 - p 6 x ^ 2 - p 7 x ^ 2 := by ext x; simp [e, p]
      rw [heq]
      exact (((((((((p 0).hasFDerivAt (x := u)).pow 2).add
          (((p 1).hasFDerivAt (x := u)).pow 2)).add
          (((p 2).hasFDerivAt (x := u)).pow 2)).add
          (((p 3).hasFDerivAt (x := u)).pow 2)).sub
          (((p 4).hasFDerivAt (x := u)).pow 2)).sub
          (((p 5).hasFDerivAt (x := u)).pow 2)).sub
          (((p 6).hasFDerivAt (x := u)).pow 2) |>.sub
          (((p 7).hasFDerivAt (x := u)).pow 2)).congr_fderiv
        (by
          ext h
          change _ = hurwitzFDeriv u h 0
          rw [hurwitzFDeriv_eq_row_sum, Fin.sum_univ_eight]
          dsimp [hurwitzRow, p]; simp; ring)
    · have heq : (fun x ↦ e (hurwitzMap x) 1) = fun x ↦
          2 * (p 0 x * p 4 x + p 1 x * p 5 x - p 2 x * p 6 x - p 3 x * p 7 x) := by
        ext x; simp [e, p]
      rw [heq]
      exact ((((((p 0).hasFDerivAt (x := u)).mul ((p 4).hasFDerivAt (x := u))).add
          (((p 1).hasFDerivAt (x := u)).mul ((p 5).hasFDerivAt (x := u)))).sub
          (((p 2).hasFDerivAt (x := u)).mul ((p 6).hasFDerivAt (x := u))) |>.sub
          (((p 3).hasFDerivAt (x := u)).mul ((p 7).hasFDerivAt (x := u)))).const_mul 2
          |>.congr_fderiv
          (by
            ext h
            change _ = hurwitzFDeriv u h 1
            rw [hurwitzFDeriv_eq_row_sum, Fin.sum_univ_eight]
            dsimp [hurwitzRow, p]; simp; ring))
    · have heq : (fun x ↦ e (hurwitzMap x) 2) = fun x ↦
          2 * (p 0 x * p 5 x - p 1 x * p 4 x + p 2 x * p 7 x - p 3 x * p 6 x) := by
        ext x; simp [e, p]
      rw [heq]
      exact ((((((p 0).hasFDerivAt (x := u)).mul ((p 5).hasFDerivAt (x := u))).sub
          (((p 1).hasFDerivAt (x := u)).mul ((p 4).hasFDerivAt (x := u)))).add
          (((p 2).hasFDerivAt (x := u)).mul ((p 7).hasFDerivAt (x := u))) |>.sub
          (((p 3).hasFDerivAt (x := u)).mul ((p 6).hasFDerivAt (x := u)))).const_mul 2
          |>.congr_fderiv
          (by
            ext h
            change _ = hurwitzFDeriv u h 2
            rw [hurwitzFDeriv_eq_row_sum, Fin.sum_univ_eight]
            dsimp [hurwitzRow, p]; simp; ring))
    · have heq : (fun x ↦ e (hurwitzMap x) 3) = fun x ↦
          2 * (p 0 x * p 6 x + p 1 x * p 7 x + p 2 x * p 4 x + p 3 x * p 5 x) := by
        ext x; simp [e, p]
      rw [heq]
      exact ((((((p 0).hasFDerivAt (x := u)).mul ((p 6).hasFDerivAt (x := u))).add
          (((p 1).hasFDerivAt (x := u)).mul ((p 7).hasFDerivAt (x := u)))).add
          (((p 2).hasFDerivAt (x := u)).mul ((p 4).hasFDerivAt (x := u))) |>.add
          (((p 3).hasFDerivAt (x := u)).mul ((p 5).hasFDerivAt (x := u)))).const_mul 2
          |>.congr_fderiv
          (by
            ext h
            change _ = hurwitzFDeriv u h 3
            rw [hurwitzFDeriv_eq_row_sum, Fin.sum_univ_eight]
            dsimp [hurwitzRow, p]; simp; ring))
    · have heq : (fun x ↦ e (hurwitzMap x) 4) = fun x ↦
          2 * (p 0 x * p 7 x - p 1 x * p 6 x - p 2 x * p 5 x + p 3 x * p 4 x) := by
        ext x; simp [e, p]
      rw [heq]
      exact ((((((p 0).hasFDerivAt (x := u)).mul ((p 7).hasFDerivAt (x := u))).sub
          (((p 1).hasFDerivAt (x := u)).mul ((p 6).hasFDerivAt (x := u)))).sub
          (((p 2).hasFDerivAt (x := u)).mul ((p 5).hasFDerivAt (x := u))) |>.add
          (((p 3).hasFDerivAt (x := u)).mul ((p 4).hasFDerivAt (x := u)))).const_mul 2
          |>.congr_fderiv
          (by
            ext h
            change _ = hurwitzFDeriv u h 4
            rw [hurwitzFDeriv_eq_row_sum, Fin.sum_univ_eight]
            dsimp [hurwitzRow, p]; simp; ring))
  have hcomp := e.symm.hasFDerivAt.comp u hpi
  change HasFDerivAt (fun x ↦ e.symm (fun j ↦ e (hurwitzMap x) j)) _ u at hcomp
  rw [show (fun x ↦ e.symm (fun j ↦ e (hurwitzMap x) j)) = hurwitzMap from
    funext fun _ ↦ by simp] at hcomp
  exact hcomp.congr_fderiv (by ext h j; simp [g, e])

/-- Every pullback `f ∘ hurwitzMap` has zero directional derivative along all three `S³` fiber
tangent vectors `hurwitzFiberVec a u`. -/
theorem fderiv_comp_hurwitzMap_fiberVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 5) → F} {u : EuclideanSpace ℝ (Fin 8)}
    (hf : DifferentiableAt ℝ f (hurwitzMap u)) (a : Fin 3) :
    fderiv ℝ (f ∘ hurwitzMap) u (hurwitzFiberVec a u) = 0 := by
  rw [(hf.hasFDerivAt.comp u (hasFDerivAt_hurwitzMap u)).fderiv, ContinuousLinearMap.comp_apply]
  suffices hurwitzFDeriv u (hurwitzFiberVec a u) = 0 by rw [this, map_zero]
  ext j
  let j8 : Fin 8 := ⟨j.val, by omega⟩
  let a8 : Fin 8 := ⟨a.val + 5, by omega⟩
  have horth := congrFun (congrFun (hurwitzMatrix_mul_transpose u) j8) a8
  have hne : j8 ≠ a8 := by
    intro h; have := Fin.mk.inj h; omega
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    hne, ite_false, smul_zero] at horth
  rw [hurwitzFDeriv_apply]
  simp_rw [hurwitzFiberVec_def]
  change 2 * ∑ μ : Fin 8, hurwitzMatrix u j8 μ * hurwitzMatrix u a8 μ = 0
  rw [horth, mul_zero]

private lemma sum_hurwitzMap_basis :
    ∑ μ : Fin 8, hurwitzMap (EuclideanSpace.basisFun (Fin 8) ℝ μ) = 0 := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_eight]
  fin_cases j <;> dsimp only <;> simp [EuclideanSpace.basisFun_apply]

/-- Harmonicity of `hurwitzMap` on `ℝ⁸`: `Δ hurwitzMap u = 0`. -/
theorem laplacian_hurwitzMap (u : EuclideanSpace ℝ (Fin 8)) :
    Δ hurwitzMap u = 0 :=
  laplacian_eq_zero_of_quadratic contDiff_hurwitzMap hasFDerivAt_hurwitzMap
    hurwitzFDerivLeft_apply hurwitzFDerivLeft_self sum_hurwitzMap_basis u

/-- **Exact 8D-to-5D Hurwitz Laplacian intertwining**: for every normed-space-valued function
`f : ℝ⁵ → F` that is `C²` at `hurwitzMap u`,
`Δ (f ∘ hurwitzMap) u = (4 * ‖u‖ ^ 2) • Δ f (hurwitzMap u)`. -/
theorem laplacian_comp_hurwitzMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 5) → F} {u : EuclideanSpace ℝ (Fin 8)}
    (hf : ContDiffAt ℝ 2 f (hurwitzMap u)) :
    Δ (f ∘ hurwitzMap) u = (4 * ‖u‖ ^ 2) • Δ f (hurwitzMap u) := by
  refine laplacian_comp_of_quadratic contDiff_hurwitzMap hasFDerivAt_hurwitzMap
    hurwitzFDerivLeft_apply hurwitzFDerivLeft_self sum_hurwitzMap_basis (fun a c ↦ ?_) hf
  let a8 : Fin 8 := ⟨a.val, by omega⟩
  let c8 : Fin 8 := ⟨c.val, by omega⟩
  have hrow := congrFun (congrFun (hurwitzMatrix_mul_transpose u) a8) c8
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hrow
  have hterm : ∀ μ : Fin 8,
      hurwitzFDeriv u (EuclideanSpace.basisFun (Fin 8) ℝ μ) a *
        hurwitzFDeriv u (EuclideanSpace.basisFun (Fin 8) ℝ μ) c =
        4 * (hurwitzMatrix u a8 μ * hurwitzMatrix u c8 μ) :=
    fun μ ↦ by
      rw [hurwitzFDeriv_apply, hurwitzFDeriv_apply]
      rw [Finset.sum_eq_single μ
        (fun ν _ hν ↦ by simp [EuclideanSpace.basisFun_apply, hν])
        (by simp), Finset.sum_eq_single μ
        (fun ν _ hν ↦ by simp [EuclideanSpace.basisFun_apply, hν]) (by simp)]
      have hb1 : (EuclideanSpace.basisFun (Fin 8) ℝ μ) μ = 1 := by
        simp [EuclideanSpace.basisFun_apply]
      rw [hb1]
      change (2 * (hurwitzMatrix u a8 μ * 1)) * (2 * (hurwitzMatrix u c8 μ * 1)) =
        4 * (hurwitzMatrix u a8 μ * hurwitzMatrix u c8 μ)
      ring
  simp_rw [hterm, ← Finset.mul_sum]
  change 4 * ∑ x : Fin 8, hurwitzMatrix u a8 x * hurwitzMatrix u c8 x = _
  rw [hrow]
  by_cases hac : a = c
  · subst hac; simp [a8, c8]
  · have hne : a8 ≠ c8 := fun h ↦ hac (Fin.ext (Fin.mk.inj h))
    simp [hac, hne]

end HurwitzMap
