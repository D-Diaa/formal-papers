/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.FiniteDim

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Backward-Shift Resolvent Evaluation and Continuous Unimodular Functions

This module establishes two bridges between Hardy model space operator theory and classical
complex/harmonic analysis on the unit disc $\mathbb{D}$ and unit circle $\mathbb{T}$:

1. **Backward-shift resolvent disk evaluation**: for every $u \in H^2(\mathbb{T})$ and
   $z \in \mathbb{D}$, the operator $I - z S^*$ is invertible in $\mathcal{B}(H^2(\mathbb{T}))$
   and reproduces the holomorphic disk function via
   $$F_u(z) = \langle e_0, (I - z S^*)^{-1} u \rangle,$$
   together with its restriction to closed $S^*$-invariant subspaces (in particular model spaces
   $K_\theta$ with compressed shift $S_\theta^*$), its Hilbert-basis matrix representation
   $F_u(z) = \langle \mathrm{repr}_b(e_0), (I - z M_b)^{-1} \mathrm{repr}_b(u) \rangle$, and the
   identification $(I - \bar{z} S)^{-1} e_0 = k_z$.
2. **Continuous unimodular disk and boundary functions are finite Blaschke products**:
   - Any function $\phi \colon \mathbb{C} \to \mathbb{C}$ holomorphic on $B(0, 1)$, continuous on
     $\overline{B(0, 1)}$, and unimodular on $S^1$ coincides on $\overline{B(0, 1)}$ with a
     finite Blaschke product.
   - By Poisson boundary recovery (`TauCeti.HardySpace.diskFunction_eq_integral_poissonKernel` and
     `TauCeti.tendsto_planarPoissonIntegral`), the holomorphic disk function $F_x$ of any
     $x \in H^2(\mathbb{T})$ agreeing almost everywhere with a continuous function $g$ on
     $\mathbb{T}$ extends continuously to $\overline{B(0, 1)}$ with boundary values $g$.
   - Consequently, an inner multiplier $\theta \in L^\infty(\mathbb{T})$ is a finite Blaschke
     product if and only if it admits a continuous representative on $\mathbb{T}$, and every
     $x \in H^2(\mathbb{T})$ agreeing almost everywhere with a continuous unimodular function on
     $\mathbb{T}$ equals $T_B e_0$ for a finite Blaschke product $B$.

## Main declarations

- `HardyModelSpace.norm_hardyShift`, `HardyModelSpace.norm_adjoint_hardyShift`:
  $\|S\| = \|S^*\| = 1$.
- `HardyModelSpace.isUnit_one_sub_smul_adjoint_hardyShift`,
  `HardyModelSpace.diskFunction_eq_inner_hardyBasis_zero_inverse_one_sub_adjoint_hardyShift`,
  `HardyModelSpace.diskFunction_eq_inner_hardyBasis_zero_of_sub_smul_adjoint_hardyShift`:
  backward-shift resolvent evaluation $F_u(z) = \langle e_0, (I - z S^*)^{-1} u \rangle$.
- `HardyModelSpace.inverse_one_sub_smul_adjoint_hardyShift_mem_of_isClosed`,
  `HardyModelSpace.isUnit_one_sub_smul_of_coe_eq_adjoint_hardyShift`,
  `HardyModelSpace.coe_inverse_one_sub_smul_of_coe_eq_adjoint_hardyShift`,
  `HardyModelSpace.diskFunction_eq_inner_orthogonalProjectionOnto_hardyBasis_zero_inverse`,
  `HardyModelSpace.diskFunction_eq_inner_modelKernel_zero_inverse_one_sub_adjoint_compressedShift`,
  `HardyModelSpace.diskFunction_eq_inner_hilbertBasis_inverse`: subspace restriction, model-space
  compressed-shift form, and general orthonormal-basis matrix representation.
- `HardyModelSpace.inverse_one_sub_smul_hardyShift_hardyBasis_zero`:
  $(I - \bar{z} S)^{-1} e_0 = k_z$.
- `HardyModelSpace.exists_eq_finiteBlaschke_closedBall_of_diffContOnCl_of_norm_eq_one`:
  analytic on $B(0, 1)$, continuous on $\overline{B(0, 1)}$, unimodular on $S^1$ $\implies$ finite
  Blaschke product.
- `HardyModelSpace.tendsto_diskFunction_nhdsWithin_ball_of_ae_eq_continuous`,
  `HardyModelSpace.continuousOn_closedBall_diskFunction_of_ae_eq_continuous`:
  continuous boundary extension of $F_x$ via Poisson integrals.
- `HardyModelSpace.isFiniteBlaschkeProduct_of_continuousOn_closedBall_diskFunction`,
  `HardyModelSpace.isFiniteBlaschkeProduct_of_isInnerMultiplier_of_ae_eq_continuous`,
  `HardyModelSpace.isFiniteBlaschkeProduct_iff_isInnerMultiplier_and_exists_continuous`,
  `HardyModelSpace.exists_finiteBlaschke_of_hardySpace_of_ae_eq_continuous`:
  characterization of continuous inner multipliers and continuous unimodular $H^2(\mathbb{T})$
  functions as finite Blaschke products.
- `HardyModelSpace.not_exists_continuous_ae_eq_atomicSingularInner`: negative witness showing that
  atomic singular inner functions admit no continuous boundary representative.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace HardyModelSpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 1))

private lemma coe_toeplitz_hardyBasis_zero_ae {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra) :
    ((toeplitz θ (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (θ : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ]
  filter_upwards [Lp.multiplicationOperator_ae θ ((hardyBasis 0 : HardySpace) : L2T),
    coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, coe_fourierBasis]
  simp only [Nat.cast_zero]
  rw [h0, fourier_zero, smul_eq_mul, mul_one]

private lemma norm_one_sub_conj_mul_ge_of_norm_le_one {a z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
  have hmul : ‖starRingEnd ℂ a * z‖ ≤ ‖a‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg a) hz
  have htri : ‖(1 : ℂ)‖ - ‖starRingEnd ℂ a * z‖ ≤ ‖1 - starRingEnd ℂ a * z‖ :=
    norm_sub_norm_le 1 (starRingEnd ℂ a * z)
  rw [norm_one] at htri
  linarith

private lemma norm_blaschkeFactor_eq_one_on_sphere {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖(z - a) / (1 - starRingEnd ℂ a * z)‖ = 1 := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hden_ne : 1 - starRingEnd ℂ a * z ≠ 0 := by
    have h := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a) hz1.le
    exact norm_pos_iff.mp (by linarith)
  have hsq : ‖z - a‖ ^ 2 = ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    have hnormSq : Complex.normSq (z - a) = Complex.normSq (1 - starRingEnd ℂ a * z) := by
      have hzz : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1, one_pow, Complex.ofReal_one]
      have hsub := congrArg Complex.re
        (show (z - a) * starRingEnd ℂ (z - a) =
            (1 - starRingEnd ℂ a * z) * starRingEnd ℂ (1 - starRingEnd ℂ a * z) by
          simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          linear_combination (1 - a * starRingEnd ℂ a) * hzz)
      simpa only [Complex.mul_conj, Complex.ofReal_re] using hsub
    simpa only [Complex.normSq_eq_norm_sq] using hnormSq
  have hnorm_eq : ‖z - a‖ = ‖1 - starRingEnd ℂ a * z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hden_ne)]

private lemma adjoint_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) :
    ∀ n : ℕ, ContinuousLinearMap.adjoint (T ^ n) = (ContinuousLinearMap.adjoint T) ^ n
  | 0 => by
    rw [pow_zero, pow_zero]
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp
  | n + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      adjoint_pow T n, pow_succ, ContinuousLinearMap.mul_def]

private lemma ring_inverse_apply_eq_of_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : IsUnit T) {u v : E} (hTv : T v = u) :
    Ring.inverse T u = v := by
  obtain ⟨unit, rfl⟩ := hT
  rw [Ring.inverse_unit, ← hTv]
  calc
    (↑unit⁻¹ : E →L[ℂ] E) ((unit : E →L[ℂ] E) v) =
        ((↑(unit⁻¹ * unit) : E →L[ℂ] E) v) := rfl
    _ = v := by simp

private lemma apply_ring_inverse_of_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : IsUnit T) (u : E) :
    T (Ring.inverse T u) = u := by
  obtain ⟨unit, rfl⟩ := hT
  rw [Ring.inverse_unit]
  calc
    (unit : E →L[ℂ] E) ((↑unit⁻¹ : E →L[ℂ] E) u) =
        ((↑(unit * unit⁻¹) : E →L[ℂ] E) u) := rfl
    _ = u := by simp

/-! ### Backward-Shift Resolvent and Disk Evaluation -/

section BackwardShiftResolvent

/-- The unilateral forward shift on $H^2(\mathbb{T})$ has operator norm $1$. -/
@[scoped simp]
theorem norm_hardyShift : ‖hardyShift‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul, norm_hardyShift_apply]
  · have h1 : ‖hardyBasis 0‖ = 1 := hardyBasis.orthonormal.norm_eq_one 0
    have hle := ContinuousLinearMap.le_opNorm hardyShift (hardyBasis 0)
    rwa [norm_hardyShift_apply, h1, mul_one] at hle

/-- The backward shift $S^*$ on $H^2(\mathbb{T})$ has operator norm $1$. -/
theorem norm_adjoint_hardyShift : ‖ContinuousLinearMap.adjoint hardyShift‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, norm_hardyShift]

/-- For every $z \in \mathbb{D}$, $I - z S^*$ is a unit in $\mathcal{B}(H^2(\mathbb{T}))$. -/
theorem isUnit_one_sub_smul_adjoint_hardyShift {z : ℂ} (hz : ‖z‖ < 1) :
    IsUnit (1 - z • ContinuousLinearMap.adjoint hardyShift) := by
  refine isUnit_one_sub_of_norm_lt_one ?_
  rwa [norm_smul, norm_adjoint_hardyShift, mul_one]

/-- Neumann series of $(I - z S^*)^{-1}$ in $\mathcal{B}(H^2(\mathbb{T}))$ for $|z| < 1$. -/
theorem hasSum_pow_smul_adjoint_hardyShift_inverse {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (z • ContinuousLinearMap.adjoint hardyShift) ^ n)
      (Ring.inverse (1 - z • ContinuousLinearMap.adjoint hardyShift)) := by
  refine hasSum_geom_series_inverse _ ?_
  rwa [norm_smul, norm_adjoint_hardyShift, mul_one]

/-- Neumann series of $(I - z S^*)^{-1} u$ in $H^2(\mathbb{T})$ for $|z| < 1$. -/
theorem hasSum_pow_smul_adjoint_hardyShift_apply {z : ℂ} (hz : ‖z‖ < 1) (u : HardySpace) :
    HasSum (fun n : ℕ ↦ z ^ n • (ContinuousLinearMap.adjoint hardyShift ^ n) u)
      (Ring.inverse (1 - z • ContinuousLinearMap.adjoint hardyShift) u) := by
  let ev : (HardySpace →L[ℂ] HardySpace) →L[ℂ] HardySpace :=
    ContinuousLinearMap.apply ℂ HardySpace u
  have h := ev.hasSum (hasSum_pow_smul_adjoint_hardyShift_inverse hz)
  refine h.congr_fun fun n ↦ ?_
  rw [smul_pow]
  rfl

/-- **Backward-shift resolvent disk evaluation**: for every $u \in H^2(\mathbb{T})$ and
$z \in \mathbb{D}$,
$$F_u(z) = \langle e_0, (I - z S^*)^{-1} u \rangle.$$ -/
theorem diskFunction_eq_inner_hardyBasis_zero_inverse_one_sub_adjoint_hardyShift
    (u : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    u.diskFunction z =
      ⟪hardyBasis 0,
        Ring.inverse (1 - z • ContinuousLinearMap.adjoint hardyShift) u⟫_ℂ := by
  let inner0 : HardySpace →L[ℂ] ℂ := innerSL ℂ (hardyBasis 0)
  have hsum_inner := inner0.hasSum (hasSum_pow_smul_adjoint_hardyShift_apply hz u)
  have hsum_disk := u.hasSum_diskFunction hz
  refine hsum_disk.unique (hsum_inner.congr_fun fun n ↦ ?_)
  have h_eq :
      ⟪hardyBasis 0, z ^ n • (ContinuousLinearMap.adjoint hardyShift ^ n) u⟫_ℂ =
        fourierCoeff (u : L2T) n * z ^ n := by
    rw [inner_smul_right, ← adjoint_pow hardyShift n,
      ContinuousLinearMap.adjoint_inner_right, hardyShift_pow_hardyBasis, add_zero,
      ← HilbertBasis.repr_apply_apply, hardyBasis_repr, mul_comm]
  exact h_eq.symm

/-- Uniqueness characterization of $(I - z S^*)^{-1} u$ for $|z| < 1$. -/
theorem eq_inverse_one_sub_smul_adjoint_hardyShift_of_sub {u v : HardySpace} {z : ℂ}
    (hz : ‖z‖ < 1) (hv : v - z • ContinuousLinearMap.adjoint hardyShift v = u) :
    v = Ring.inverse (1 - z • ContinuousLinearMap.adjoint hardyShift) u := by
  have h1 : (1 - z • ContinuousLinearMap.adjoint hardyShift) v = u := by
    simpa [sub_apply, one_apply_eq_self, smul_apply] using hv
  exact (ring_inverse_apply_eq_of_isUnit (isUnit_one_sub_smul_adjoint_hardyShift hz) h1).symm

/-- Equation form of backward-shift resolvent disk evaluation: if $v - z S^* v = u$ with $|z| < 1$,
then $F_u(z) = \langle e_0, v \rangle$. -/
theorem diskFunction_eq_inner_hardyBasis_zero_of_sub_smul_adjoint_hardyShift
    {u v : HardySpace} {z : ℂ} (hz : ‖z‖ < 1)
    (hv : v - z • ContinuousLinearMap.adjoint hardyShift v = u) :
    u.diskFunction z = ⟪hardyBasis 0, v⟫_ℂ := by
  rw [diskFunction_eq_inner_hardyBasis_zero_inverse_one_sub_adjoint_hardyShift u hz,
    ← eq_inverse_one_sub_smul_adjoint_hardyShift_of_sub hz hv]

/-- Any closed $S^*$-invariant subspace $K \le H^2(\mathbb{T})$ is invariant under the resolvent
$(I - z S^*)^{-1}$ for $|z| < 1$. -/
theorem inverse_one_sub_smul_adjoint_hardyShift_mem_of_isClosed
    {K : Submodule ℂ HardySpace} (hKc : IsClosed (K : Set HardySpace))
    (hKinv : ∀ f ∈ K, ContinuousLinearMap.adjoint hardyShift f ∈ K)
    {u : HardySpace} (hu : u ∈ K) {z : ℂ} (hz : ‖z‖ < 1) :
    Ring.inverse (1 - z • ContinuousLinearMap.adjoint hardyShift) u ∈ K := by
  have hpow_mem : ∀ n : ℕ, (ContinuousLinearMap.adjoint hardyShift ^ n) u ∈ K := by
    intro n
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ']
      exact hKinv _ ih
  have hterm_mem : ∀ n : ℕ, z ^ n • (ContinuousLinearMap.adjoint hardyShift ^ n) u ∈ K :=
    fun n ↦ K.smul_mem (z ^ n) (hpow_mem n)
  have hsum := hasSum_pow_smul_adjoint_hardyShift_apply hz u
  refine hKc.mem_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
  exact K.sum_mem fun n _ ↦ hterm_mem n

/-- For any complete (i.e., closed) subspace $K \le H^2(\mathbb{T})$ and continuous operator
$T \colon K \to K$ realizing the restriction of $S^*$, $I - z T$ is a unit in $\mathcal{B}(K)$
for $|z| < 1$. -/
theorem isUnit_one_sub_smul_of_coe_eq_adjoint_hardyShift
    {K : Submodule ℂ HardySpace} [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : ∀ u : K, (T u : HardySpace) = ContinuousLinearMap.adjoint hardyShift (u : HardySpace))
    {z : ℂ} (hz : ‖z‖ < 1) :
    IsUnit (1 - z • T) := by
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    calc
      ‖T u‖ = ‖(T u : HardySpace)‖ := rfl
      _ = ‖ContinuousLinearMap.adjoint hardyShift (u : HardySpace)‖ := by rw [hT u]
      _ ≤ ‖ContinuousLinearMap.adjoint hardyShift‖ * ‖(u : HardySpace)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖u‖ := by rw [norm_adjoint_hardyShift, one_mul]; rfl
  refine isUnit_one_sub_of_norm_lt_one ?_
  rw [norm_smul]
  calc
    ‖z‖ * ‖T‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hT_norm (norm_nonneg z)
    _ < 1 := by rwa [mul_one]

/-- The resolvent $(I - z T)^{-1}$ of a restriction $T$ of $S^*$ to a complete subspace
$K \le H^2(\mathbb{T})$ agrees with the restriction of $(I - z S^*)^{-1}$ for $|z| < 1$. -/
theorem coe_inverse_one_sub_smul_of_coe_eq_adjoint_hardyShift
    {K : Submodule ℂ HardySpace} [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : ∀ u : K, (T u : HardySpace) = ContinuousLinearMap.adjoint hardyShift (u : HardySpace))
    {z : ℂ} (hz : ‖z‖ < 1) (u : K) :
    ((Ring.inverse (1 - z • T) u : K) : HardySpace) =
      Ring.inverse (1 - z • ContinuousLinearMap.adjoint hardyShift) (u : HardySpace) := by
  let v : K := Ring.inverse (1 - z • T) u
  have hv_eq : (1 - z • T) v = u :=
    apply_ring_inverse_of_isUnit (isUnit_one_sub_smul_of_coe_eq_adjoint_hardyShift hT hz) u
  have hv_sub :
      (v : HardySpace) - z • ContinuousLinearMap.adjoint hardyShift (v : HardySpace) =
        (u : HardySpace) := by
    have hv' := congrArg (fun f : K ↦ (f : HardySpace)) hv_eq
    simpa [sub_apply, one_apply_eq_self, smul_apply, hT v] using hv'
  exact eq_inverse_one_sub_smul_adjoint_hardyShift_of_sub hz hv_sub

/-- Subspace resolvent evaluation: for any complete subspace $K \le H^2(\mathbb{T})$ and
$T \colon K \to K$ realizing $S^*|_K$, $F_u(z) = \langle P_K e_0, (I - z T)^{-1} u \rangle$ for
all $u \in K$ and $|z| < 1$. -/
theorem diskFunction_eq_inner_orthogonalProjectionOnto_hardyBasis_zero_inverse
    {K : Submodule ℂ HardySpace} [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : ∀ u : K, (T u : HardySpace) = ContinuousLinearMap.adjoint hardyShift (u : HardySpace))
    (u : K) {z : ℂ} (hz : ‖z‖ < 1) :
    (u : HardySpace).diskFunction z =
      ⟪K.orthogonalProjectionOnto (hardyBasis 0), Ring.inverse (1 - z • T) u⟫_ℂ := by
  let v : K := Ring.inverse (1 - z • T) u
  have hinner :
      ⟪K.orthogonalProjectionOnto (hardyBasis 0), v⟫_ℂ = ⟪hardyBasis 0, (v : HardySpace)⟫_ℂ := by
    simp
  rw [hinner, coe_inverse_one_sub_smul_of_coe_eq_adjoint_hardyShift hT hz u]
  exact diskFunction_eq_inner_hardyBasis_zero_inverse_one_sub_adjoint_hardyShift (u : HardySpace) hz

/-- For $\theta \in H^\infty(\mathbb{T})$ and $|z| < 1$, $I - z S_\theta^*$ is a unit in
$\mathcal{B}(K_\theta)$. -/
theorem isUnit_one_sub_smul_adjoint_compressedShift
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : θ ∈ hardyMultiplierAlgebra) {z : ℂ} (hz : ‖z‖ < 1) :
    IsUnit (1 - z • ContinuousLinearMap.adjoint (compressedShift θ)) :=
  isUnit_one_sub_smul_of_coe_eq_adjoint_hardyShift (coe_adjoint_compressedShift_apply hθ) hz

/-- The resolvent $(I - z S_\theta^*)^{-1}$ on $K_\theta$ agrees with the restriction of
$(I - z S^*)^{-1}$ for every $\theta \in H^\infty(\mathbb{T})$ and $|z| < 1$. -/
theorem coe_inverse_one_sub_smul_adjoint_compressedShift
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : θ ∈ hardyMultiplierAlgebra) {z : ℂ} (hz : ‖z‖ < 1) (u : hardyModelSpace θ) :
    ((Ring.inverse (1 - z • ContinuousLinearMap.adjoint (compressedShift θ)) u :
        hardyModelSpace θ) : HardySpace) =
      Ring.inverse (1 - z • ContinuousLinearMap.adjoint hardyShift) (u : HardySpace) :=
  coe_inverse_one_sub_smul_of_coe_eq_adjoint_hardyShift (coe_adjoint_compressedShift_apply hθ) hz u

/-- Model-space version of backward-shift resolvent evaluation: for
$\theta \in H^\infty(\mathbb{T})$, $u \in K_\theta$, and $|z| < 1$,
$$F_u(z) = \langle k_0^\theta, (I - z S_\theta^*)^{-1} u \rangle.$$ -/
theorem diskFunction_eq_inner_modelKernel_zero_inverse_one_sub_adjoint_compressedShift
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (u : hardyModelSpace θ) {z : ℂ} (hz : ‖z‖ < 1) :
    (u : HardySpace).diskFunction z =
      ⟪modelReproducingKernel θ ⟨0, Metric.mem_ball_self zero_lt_one⟩,
        Ring.inverse (1 - z • ContinuousLinearMap.adjoint (compressedShift θ)) u⟫_ℂ := by
  let v : hardyModelSpace θ :=
    Ring.inverse (1 - z • ContinuousLinearMap.adjoint (compressedShift θ)) u
  have hv_inner :
      ⟪modelReproducingKernel θ ⟨0, Metric.mem_ball_self zero_lt_one⟩, v⟫_ℂ =
        ⟪hardyBasis 0, (v : HardySpace)⟫_ℂ := by
    have h0 : fourierCoeff ((v : HardySpace) : L2T) ((0 : ℕ) : ℤ) =
        hardyBasis.repr (v : HardySpace) 0 := (hardyBasis_repr (v : HardySpace) 0).symm
    rw [inner_modelReproducingKernel θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ v,
      HardySpace.diskFunction_apply_zero]
    simpa [Nat.cast_zero, HilbertBasis.repr_apply_apply] using h0
  rw [hv_inner, coe_inverse_one_sub_smul_adjoint_compressedShift hθ hz u]
  exact diskFunction_eq_inner_hardyBasis_zero_inverse_one_sub_adjoint_hardyShift (u : HardySpace) hz

/-- Orthonormal-basis matrix form of the backward-shift resolvent formula: for any Hilbert basis
$b$ of $H^2(\mathbb{T})$, with $M_b = \mathrm{repr}_b \circ S^* \circ \mathrm{repr}_b^{-1}$ on
$\ell^2(\iota)$, $I - z M_b$ is invertible for $|z| < 1$ and
$$F_u(z) = \langle \mathrm{repr}_b(e_0), (I - z M_b)^{-1} \mathrm{repr}_b(u) \rangle_{\ell^2}.$$ -/
theorem diskFunction_eq_inner_hilbertBasis_inverse {ι : Type*}
    (b : HilbertBasis ι ℂ HardySpace) (u : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    IsUnit (1 - z •
      (b.repr.toLinearIsometry.toContinuousLinearMap.comp
        ((ContinuousLinearMap.adjoint hardyShift).comp
          b.repr.symm.toLinearIsometry.toContinuousLinearMap))) ∧
      u.diskFunction z =
        ⟪b.repr (hardyBasis 0),
          Ring.inverse (1 - z •
            (b.repr.toLinearIsometry.toContinuousLinearMap.comp
              ((ContinuousLinearMap.adjoint hardyShift).comp
                b.repr.symm.toLinearIsometry.toContinuousLinearMap)))
            (b.repr u)⟫_ℂ := by
  let M : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    b.repr.toLinearIsometry.toContinuousLinearMap.comp
      ((ContinuousLinearMap.adjoint hardyShift).comp
        b.repr.symm.toLinearIsometry.toContinuousLinearMap)
  have hM_norm : ‖M‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    change ‖b.repr (ContinuousLinearMap.adjoint hardyShift (b.repr.symm x))‖ ≤ ‖x‖
    rw [b.repr.norm_map]
    calc
      ‖ContinuousLinearMap.adjoint hardyShift (b.repr.symm x)‖
        ≤ ‖ContinuousLinearMap.adjoint hardyShift‖ * ‖b.repr.symm x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = 1 * ‖x‖ := by rw [norm_adjoint_hardyShift, b.repr.symm.norm_map]
      _ = ‖x‖ := one_mul _
  have hzM : ‖z • M‖ < 1 := by
    rw [norm_smul]
    calc
      ‖z‖ * ‖M‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hM_norm (norm_nonneg z)
      _ < 1 := by rwa [mul_one]
  have hunitM : IsUnit (1 - z • M) := isUnit_one_sub_of_norm_lt_one hzM
  refine ⟨hunitM, ?_⟩
  let v : HardySpace := Ring.inverse (1 - z • ContinuousLinearMap.adjoint hardyShift) u
  have hv_eq : v - z • ContinuousLinearMap.adjoint hardyShift v = u := by
    have h1 := apply_ring_inverse_of_isUnit (isUnit_one_sub_smul_adjoint_hardyShift hz) u
    simpa [sub_apply, one_apply_eq_self, smul_apply] using h1
  have hMv : (1 - z • M) (b.repr v) = b.repr u := by
    rw [sub_apply, one_apply_eq_self, smul_apply]
    change b.repr v - z • b.repr (ContinuousLinearMap.adjoint hardyShift (b.repr.symm (b.repr v))) =
      b.repr u
    rw [b.repr.symm_apply_apply, ← map_smul, ← map_sub, hv_eq]
  rw [ring_inverse_apply_eq_of_isUnit hunitM hMv, b.repr.inner_map_map]
  exact diskFunction_eq_inner_hardyBasis_zero_inverse_one_sub_adjoint_hardyShift u hz

/-- Resolvent representation of the Szegő kernel: $(I - \bar{z} S)^{-1} e_0 = k_z$ for
$|z| < 1$. -/
theorem inverse_one_sub_smul_hardyShift_hardyBasis_zero {z : ℂ} (hz : ‖z‖ < 1) :
    Ring.inverse (1 - starRingEnd ℂ z • hardyShift) (hardyBasis 0) =
      HardySpace.reproducingKernel ⟨z, mem_ball_zero_iff.mpr hz⟩ := by
  have hzS : ‖starRingEnd ℂ z • hardyShift‖ < 1 := by
    rw [norm_smul, Complex.norm_conj, norm_hardyShift, mul_one]
    exact hz
  have hsum := (ContinuousLinearMap.apply ℂ HardySpace (hardyBasis 0)).hasSum
    (hasSum_geom_series_inverse _ hzS)
  have hsum' : HasSum (fun n : ℕ ↦ (starRingEnd ℂ z) ^ n • hardyBasis n)
      (Ring.inverse (1 - starRingEnd ℂ z • hardyShift) (hardyBasis 0)) := by
    refine hsum.congr_fun fun n ↦ ?_
    rw [ContinuousLinearMap.apply_apply, smul_pow, smul_apply, hardyShift_pow_hardyBasis, add_zero]
  apply hardyBasis.repr.injective
  ext n
  have hinner := (innerSL ℂ (hardyBasis n)).hasSum hsum'
  have hterm : (fun m : ℕ ↦ innerSL ℂ (hardyBasis n) ((starRingEnd ℂ z) ^ m • hardyBasis m)) =
      fun m : ℕ ↦ if m = n then (starRingEnd ℂ z) ^ n else 0 := by
    ext m
    rw [innerSL_apply_apply, inner_smul_right, ← HilbertBasis.repr_apply_apply,
      HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]
  rw [hterm] at hinner
  have hval : ⟪hardyBasis n, Ring.inverse (1 - starRingEnd ℂ z • hardyShift) (hardyBasis 0)⟫_ℂ =
      (starRingEnd ℂ z) ^ n :=
    hinner.unique (hasSum_ite_eq n _)
  rw [HilbertBasis.repr_apply_apply, hval, HardySpace.hardyBasis_repr_reproducingKernel]

end BackwardShiftResolvent

/-! ### Continuous Unimodular Disk and Boundary Functions Are Finite Blaschke Products -/

section ContinuousUnimodularBlaschke

private lemma exists_eq_const_of_no_zeros {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_cont : ContinuousOn φ (Metric.closedBall 0 1))
    (hφ_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ z‖ = 1)
    (hφ_nz : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ≠ 0) :
    ∃ u : Circle, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, φ z = (u : ℂ) := by
  have hφ_nz_cl : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, φ z ≠ 0 := by
    intro z hz
    rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
    · exact hφ_nz z (mem_ball_zero_iff.mpr hlt)
    · exact norm_ne_zero_iff.mp (by rw [hφ_sphere z (mem_sphere_zero_iff_norm.mpr heq)]; norm_num)
  have hφ_dc : DiffContOnCl ℂ φ (Metric.ball 0 1) :=
    ⟨hφ_diff, by rwa [closure_ball 0 one_ne_zero]⟩
  have hinv_dc : DiffContOnCl ℂ φ⁻¹ (Metric.ball 0 1) :=
    ⟨hφ_diff.inv hφ_nz, by
      rw [closure_ball 0 one_ne_zero]
      exact hφ_cont.inv₀ hφ_nz_cl⟩
  have hnorm_le : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦ by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hφ_dc (fun w hw ↦ ?_)
      (by rwa [closure_ball 0 one_ne_zero])
    rw [frontier_ball 0 one_ne_zero] at hw
    exact (hφ_sphere w hw).le
  have hinv_le : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ⁻¹ z‖ ≤ 1 := fun z hz ↦ by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv_dc (fun w hw ↦ ?_)
      (by rwa [closure_ball 0 one_ne_zero])
    rw [frontier_ball 0 one_ne_zero] at hw
    change ‖(φ w)⁻¹‖ ≤ 1
    rw [norm_inv, hφ_sphere w hw, inv_one]
  have hnorm_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ z‖ = 1 := fun z hz ↦ by
    refine le_antisymm (hnorm_le z hz) ?_
    have hinv := hinv_le z hz
    change ‖(φ z)⁻¹‖ ≤ 1 at hinv
    rw [norm_inv] at hinv
    have hpos : 0 < ‖φ z‖ := norm_pos_iff.mpr (hφ_nz_cl z hz)
    exact (inv_le_one_iff₀.mp hinv).resolve_left hpos.not_ge
  have h0_norm : ‖φ 0‖ = 1 := hnorm_eq 0 (mem_closedBall_self zero_le_one)
  have hmax : IsMaxOn (norm ∘ φ) (Metric.ball (0 : ℂ) 1) 0 := fun z hz ↦ by
    change ‖φ z‖ ≤ ‖φ 0‖
    rw [h0_norm]
    exact hnorm_le z (ball_subset_closedBall hz)
  have hconst := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hφ_dc (mem_ball_self zero_lt_one) hmax
  refine ⟨⟨φ 0, mem_sphere_zero_iff_norm.mpr h0_norm⟩, fun z hz ↦ ?_⟩
  exact hconst (by rwa [closure_ball 0 one_ne_zero])

private lemma exists_mem_ball_ne_zero_of_sphere {φ : ℂ → ℂ}
    (hφ_cont : ContinuousOn φ (Metric.closedBall 0 1))
    (hφ_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ z‖ = 1) :
    ∃ w ∈ Metric.ball (0 : ℂ) 1, φ w ≠ 0 := by
  have h1_sph : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have h1_cl : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := sphere_subset_closedBall h1_sph
  have h1_ne : φ 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hφ_sphere 1 h1_sph]; norm_num)
  have hev_cl : ∀ᶠ z in nhdsWithin 1 (Metric.closedBall (0 : ℂ) 1), φ z ≠ 0 :=
    (hφ_cont 1 h1_cl).eventually_ne h1_ne
  have hev_ball : ∀ᶠ z in nhdsWithin 1 (Metric.ball (0 : ℂ) 1), φ z ≠ 0 :=
    hev_cl.filter_mono (nhdsWithin_mono 1 ball_subset_closedBall)
  have h1_closure : (1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rwa [closure_ball 0 one_ne_zero]
  have hnebot : (nhdsWithin (1 : ℂ) (Metric.ball (0 : ℂ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp h1_closure
  obtain ⟨w, hw_ne, hw_ball⟩ := (hev_ball.and self_mem_nhdsWithin).exists
  exact ⟨w, hw_ball, hw_ne⟩

private lemma finite_zeros_ball_and_order_ne_top {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_cont : ContinuousOn φ (Metric.closedBall 0 1))
    (hφ_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ z‖ = 1) :
    {z ∈ Metric.ball (0 : ℂ) 1 | φ z = 0}.Finite ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt φ z ≠ ⊤ := by
  obtain ⟨w₀, hw₀_ball, hw₀_ne⟩ := exists_mem_ball_ne_zero_of_sphere hφ_cont hφ_sphere
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball 0 1) := hφ_diff.analyticOnNhd isOpen_ball
  have hord_ne_top : ∀ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt φ z ≠ ⊤ := by
    intro z hz htop
    have hev0 : ∀ᶠ w in 𝓝 z, φ w = 0 := analyticOrderAt_eq_top.mp htop
    have hzero := hφ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz hev0
    exact hw₀_ne (hzero hw₀_ball)
  let Z : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | φ z = 0}
  have hZ_eq : Z = Metric.closedBall (0 : ℂ) 1 ∩ φ ⁻¹' {0} := by
    ext z
    constructor
    · rintro ⟨hz, hfz⟩
      exact ⟨ball_subset_closedBall hz, hfz⟩
    · rintro ⟨hz, hfz⟩
      rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
      · exact ⟨mem_ball_zero_iff.mpr hlt, hfz⟩
      · exfalso
        have hs : z ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
        have h1 := hφ_sphere z hs
        change φ z = 0 at hfz
        rw [hfz, norm_zero] at h1
        norm_num at h1
  have hZ_closed : IsClosed Z := by
    rw [hZ_eq]
    exact hφ_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hZ_compact : IsCompact Z :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hZ_closed
      (fun z hz ↦ ball_subset_closedBall hz.1)
  have hZ_fin : Z.Finite := by
    by_contra hinf
    obtain ⟨z₀, hz₀_Z, hacc⟩ :=
      (Set.not_finite.mp hinf).exists_accPt_of_subset_isCompact hZ_compact Subset.rfl
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, φ z = 0 := by
      rw [accPt_iff_frequently_nhdsNE] at hacc
      exact hacc.mono fun z hz ↦ hz.2
    rcases (hφ_an z₀ hz₀_Z.1).eventually_eq_zero_or_eventually_ne_zero with hev0 | hevne
    · have hzero := hφ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hz₀_Z.1 hev0
      exact hw₀_ne (hzero hw₀_ball)
    · exact hfreq hevne
  exact ⟨hZ_fin, hord_ne_top⟩

private lemma exists_eq_finiteBlaschke_of_orderSum :
    ∀ n : ℕ, ∀ {φ : ℂ → ℂ},
      DifferentiableOn ℂ φ (Metric.ball 0 1) →
      ContinuousOn φ (Metric.closedBall 0 1) →
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ z‖ = 1) →
      ∀ (hZ_fin : {z ∈ Metric.ball (0 : ℂ) 1 | φ z = 0}.Finite),
      (∀ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt φ z ≠ ⊤) →
      ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt φ z ≤ n →
      ∃ (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)),
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
          φ z = (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
            (z - a.1) / (1 - starRingEnd ℂ a.1 * z)).prod
  | n, φ, hφ_diff, hφ_cont, hφ_sphere, hZ_fin, hord, hsum => by
    rcases Finset.eq_empty_or_nonempty hZ_fin.toFinset with hempty | hne
    · have hnz : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ≠ 0 := by
        intro z hz hfz
        have hmem : z ∈ hZ_fin.toFinset := hZ_fin.mem_toFinset.mpr ⟨hz, hfz⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty z hmem
      obtain ⟨u, hu⟩ := exists_eq_const_of_no_zeros hφ_diff hφ_cont hφ_sphere hnz
      exact ⟨u, [], fun z hz ↦ by simp [hu z hz]⟩
    · obtain ⟨a, ha_mem⟩ := hne
      obtain ⟨ha_ball, hφa⟩ := hZ_fin.mem_toFinset.mp ha_mem
      have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_ball
      have ha_ord_pos : 0 < analyticOrderNatAt φ a := by
        have hne0 : analyticOrderAt φ a ≠ 0 :=
          (hφ_diff.analyticOnNhd isOpen_ball a ha_ball).analyticOrderAt_ne_zero.mpr hφa
        have hcast : (analyticOrderNatAt φ a : ℕ∞) = analyticOrderAt φ a :=
          ENat.natCast_toNat (hord a ha_ball)
        by_contra hle
        have h0 : analyticOrderNatAt φ a = 0 := Nat.eq_zero_of_not_pos hle
        rw [h0, Nat.cast_zero] at hcast
        exact hne0 hcast.symm
      have hn_pos : 0 < n := by
        have hle : analyticOrderNatAt φ a ≤ ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt φ z :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha_mem
        omega
      let k := n - 1
      have hk_eq : n = k + 1 := by omega
      let φ₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope φ a z
      have hdslope_diff : DifferentiableOn ℂ (dslope φ a) (Metric.ball 0 1) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha_ball)).mpr hφ_diff
      have hφ₁_diff : DifferentiableOn ℂ φ₁ (Metric.ball 0 1) :=
        ((differentiableOn_const 1).sub
          ((differentiableOn_const _).mul differentiableOn_id)).mul hdslope_diff
      have hdslope_cont : ContinuousOn (dslope φ a) (Metric.closedBall 0 1) :=
        (continuousOn_dslope (closedBall_mem_nhds_of_mem ha_ball)).2
          ⟨hφ_cont, hφ_diff.differentiableAt (isOpen_ball.mem_nhds ha_ball)⟩
      have hφ₁_cont : ContinuousOn φ₁ (Metric.closedBall 0 1) :=
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id))).mul hdslope_cont
      have hfactor : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
          φ z = ((z - a) / (1 - starRingEnd ℂ a * z)) * φ₁ z := by
        intro z hz
        have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
        have hden_ne : 1 - starRingEnd ℂ a * z ≠ 0 := by
          have h := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a) hz1
          exact norm_pos_iff.mp (by linarith)
        dsimp [φ₁]
        calc
          φ z = (z - a) • dslope φ a z := (sub_smul_dslope_of_zero hφa z).symm
          _ = (z - a) * dslope φ a z := smul_eq_mul _ _
          _ = ((z - a) / (1 - starRingEnd ℂ a * z)) * (1 - starRingEnd ℂ a * z) * dslope φ a z := by
                rw [div_mul_cancel₀ _ hden_ne]
          _ = ((z - a) / (1 - starRingEnd ℂ a * z)) * ((1 - starRingEnd ℂ a * z) * dslope φ a z) :=
                mul_assoc _ _ _
      have hφ₁_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ₁ z‖ = 1 := by
        intro z hz
        have hfac := hfactor z (sphere_subset_closedBall hz)
        have hb1 := norm_blaschkeFactor_eq_one_on_sphere ha_norm hz
        have hφ1 := hφ_sphere z hz
        rw [hfac, norm_mul, hb1, one_mul] at hφ1
        exact hφ1
      obtain ⟨hZ1_fin, hord1⟩ := finite_zeros_ball_and_order_ne_top hφ₁_diff hφ₁_cont hφ₁_sphere
      have hZ1_sub : hZ1_fin.toFinset ⊆ hZ_fin.toFinset := by
        intro z hz
        rw [hZ1_fin.mem_toFinset] at hz
        rw [hZ_fin.mem_toFinset]
        refine ⟨hz.1, ?_⟩
        rw [hfactor z (ball_subset_closedBall hz.1), hz.2, mul_zero]
      have hord_rel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          analyticOrderNatAt φ z =
            (if z = a then 1 else 0) + analyticOrderNatAt φ₁ z := by
        intro z hz
        let ba : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
        have hden_an : AnalyticAt ℂ (fun w ↦ (1 - starRingEnd ℂ a * w)⁻¹) z := by
          have hden_ne : 1 - starRingEnd ℂ a * z ≠ 0 := by
            have h := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a)
              (mem_ball_zero_iff.mp hz).le
            exact norm_pos_iff.mp (by linarith)
          exact ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).inv hden_ne
        have hlin_an : AnalyticAt ℂ (fun w ↦ w - a) z := analyticAt_id.sub analyticAt_const
        have hba_an : AnalyticAt ℂ ba z := hlin_an.mul hden_an
        have hba_ord : analyticOrderAt ba z = (if z = a then (1 : ℕ∞) else 0) := by
          have hba_eq : ba = (fun w ↦ w - a) * (fun w ↦ (1 - starRingEnd ℂ a * w)⁻¹) :=
            funext fun w ↦ div_eq_mul_inv _ _
          rw [hba_eq, analyticOrderAt_mul hlin_an hden_an]
          have hden_ne : (1 - starRingEnd ℂ a * z)⁻¹ ≠ 0 := inv_ne_zero (by
            have h := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a)
              (mem_ball_zero_iff.mp hz).le
            exact norm_pos_iff.mp (by linarith))
          have hden_ord : analyticOrderAt (fun w ↦ (1 - starRingEnd ℂ a * w)⁻¹) z = 0 :=
            not_ne_iff.mp (mt hden_an.analyticOrderAt_ne_zero.mp hden_ne)
          rw [hden_ord, add_zero]
          by_cases hza : z = a
          · subst hza; simp
          · have hlin_ord : analyticOrderAt (fun w ↦ w - a) z = 0 :=
              not_ne_iff.mp (mt hlin_an.analyticOrderAt_ne_zero.mp (sub_ne_zero.mpr hza))
            simp [hza, hlin_ord]
        have hba_ne_top : analyticOrderAt ba z ≠ ⊤ := by
          rw [hba_ord]; split_ifs <;> simp
        have hφ₁_an : AnalyticAt ℂ φ₁ z := hφ₁_diff.analyticOnNhd isOpen_ball z hz
        have hcongr : φ =ᶠ[𝓝 z] ba * φ₁ := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact hfactor w (ball_subset_closedBall hw)
        rw [analyticOrderNatAt, analyticOrderAt_congr hcongr,
          analyticOrderAt_mul hba_an hφ₁_an, ENat.toNat_add hba_ne_top (hord1 z hz), hba_ord]
        by_cases hza : z = a <;> simp [hza, analyticOrderNatAt]
      have hsum1 : ∑ z ∈ hZ1_fin.toFinset, analyticOrderNatAt φ₁ z ≤ k := by
        have hle_big : ∑ z ∈ hZ1_fin.toFinset, analyticOrderNatAt φ₁ z ≤
            ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt φ₁ z :=
          Finset.sum_le_sum_of_subset_of_nonneg hZ1_sub fun _ _ _ ↦ Nat.zero_le _
        have hsum_eq :
            ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt φ z =
              1 + ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt φ₁ z := by
          calc
            ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt φ z
              = ∑ z ∈ hZ_fin.toFinset,
                  ((if z = a then 1 else 0) + analyticOrderNatAt φ₁ z) := by
                    refine Finset.sum_congr rfl fun z hz ↦ ?_
                    exact hord_rel z (hZ_fin.mem_toFinset.mp hz).1
            _ = (∑ z ∈ hZ_fin.toFinset, (if z = a then 1 else 0)) +
                  ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt φ₁ z := Finset.sum_add_distrib
            _ = 1 + ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt φ₁ z := by
                  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd ha_mem h]
        omega
      obtain ⟨u, as, has⟩ := exists_eq_finiteBlaschke_of_orderSum k
        hφ₁_diff hφ₁_cont hφ₁_sphere hZ1_fin hord1 hsum1
      refine ⟨u, ⟨a, ha_ball⟩ :: as, fun z hz ↦ ?_⟩
      rw [hfactor z hz, has z hz, List.map_cons, List.prod_cons]
      ring

/-- **Continuous unimodular disk functions are finite Blaschke products**: any function
$\phi \colon \mathbb{C} \to \mathbb{C}$ holomorphic on $B(0, 1)$, continuous on
$\overline{B(0, 1)}$, and unimodular on $S^1$ agrees on $\overline{B(0, 1)}$ with a finite
Blaschke product $u \prod_{a \in A} \frac{z - a}{1 - \bar{a} z}$ ($u \in S^1$, $A$ finite in
$\mathbb{D}$). -/
theorem exists_eq_finiteBlaschke_closedBall_of_diffContOnCl_of_norm_eq_one {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_cont : ContinuousOn φ (Metric.closedBall 0 1))
    (hφ_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ z‖ = 1) :
    ∃ (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)),
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        φ z = (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
          (z - a.1) / (1 - starRingEnd ℂ a.1 * z)).prod := by
  obtain ⟨hZ_fin, hord⟩ := finite_zeros_ball_and_order_ne_top hφ_diff hφ_cont hφ_sphere
  exact exists_eq_finiteBlaschke_of_orderSum
    (∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt φ z) hφ_diff hφ_cont hφ_sphere hZ_fin hord le_rfl

/-- **Poisson boundary convergence for continuous boundary Hardy functions**: if
$x \in H^2(\mathbb{T})$ agrees almost everywhere with a continuous function
$g \colon \mathbb{T} \to \mathbb{C}$, then $F_x(w) \to g(t)$ as $w \to e^{2\pi i t}$ from
inside the open unit disc $\mathbb{D}$. -/
theorem tendsto_diskFunction_nhdsWithin_ball_of_ae_eq_continuous (x : HardySpace)
    {g : UnitAddCircle → ℂ} (hg : Continuous g)
    (hxg : (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle] g)
    (t : UnitAddCircle) :
    Tendsto x.diskFunction
      (nhdsWithin (AddCircle.toCircle t : ℂ) (Metric.ball 0 1)) (𝓝 (g t)) := by
  classical
  let eT := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let gCircle : Circle → ℂ := g ∘ eT.symm
  let gC : ℂ → ℂ := fun z ↦
    if hz : ‖z‖ = 1 then gCircle ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ else 0
  have hgC_cont : ContinuousOn gC (Metric.sphere (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : (Metric.sphere (0 : ℂ) 1).domRestrict gC =
        fun z : Metric.sphere (0 : ℂ) 1 ↦
          gCircle ⟨z.1, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp z.2)⟩ := by
      ext z
      have hz1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      simp [Set.domRestrict, gC, hz1]
    rw [hrestrict]
    exact hg.comp (eT.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
  have hgC_toC : ∀ s : UnitAddCircle, gC (toC s) = g s := by
    intro s
    have hs1 : ‖toC s‖ = 1 := Circle.norm_coe (AddCircle.toCircle s)
    have heT : (⟨toC s, mem_sphere_zero_iff_norm.mpr hs1⟩ : Circle) = eT s := by
      ext
      simp [eT, AddCircle.homeomorphCircle_apply, toC]
    simp [gC, hs1, gCircle, heT]
  have hdisk_re_im : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (x.diskFunction w).re = planarPoissonIntegral (fun z ↦ (gC z).re) 0 1 w ∧
      (x.diskFunction w).im = planarPoissonIntegral (fun z ↦ (gC z).im) 0 1 w := by
    intro w hw
    have hK_cont : ContinuousOn (poissonKernel (0 : ℂ) w) (Metric.sphere 0 1) :=
      TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := Metric.sphere 0 1) fun h ↦
        (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)
    have hdisk_avg : x.diskFunction w =
        Real.circleAverage (fun z ↦ poissonKernel 0 w z • gC z) 0 1 := by
      rw [HardySpace.diskFunction_eq_integral_poissonKernel x hw]
      calc
        ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) • (x : L2T) s ∂μT
          = ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) • gC (toC s) ∂μT := by
              refine integral_congr_ae ?_
              filter_upwards [hxg] with s hs
              rw [hs, hgC_toC s]
        _ = Real.circleAverage (fun z ↦ poissonKernel 0 w z • gC z) 0 1 := by
              have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
                (fun z : ℂ ↦ poissonKernel 0 w z • gC z) 0 1
              simpa [Complex.ofReal_one, one_mul, add_zero] using h
    have hci_cont : ContinuousOn (fun z ↦ poissonKernel 0 w z • gC z)
        (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact hK_cont.smul hgC_cont
    have hci : CircleIntegrable (fun z ↦ poissonKernel 0 w z • gC z) 0 1 :=
      hci_cont.circleIntegrable'
    have hre : (Real.circleAverage (fun z ↦ poissonKernel 0 w z • gC z) 0 1).re =
        planarPoissonIntegral (fun z ↦ (gC z).re) 0 1 w := by
      rw [planarPoissonIntegral_def, Real.circleAverage_def, Real.circleAverage_def,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hci]
      simp [Complex.real_smul, smul_eq_mul]
    have him : (Real.circleAverage (fun z ↦ poissonKernel 0 w z • gC z) 0 1).im =
        planarPoissonIntegral (fun z ↦ (gC z).im) 0 1 w := by
      rw [planarPoissonIntegral_def, Real.circleAverage_def, Real.circleAverage_def,
        Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hci]
      simp [Complex.real_smul, smul_eq_mul]
    rw [hdisk_avg]
    exact ⟨hre, him⟩
  have hre_cont : ContinuousOn (fun z ↦ (gC z).re) (Metric.sphere (0 : ℂ) 1) :=
    Complex.continuous_re.comp_continuousOn hgC_cont
  have him_cont : ContinuousOn (fun z ↦ (gC z).im) (Metric.sphere (0 : ℂ) 1) :=
    Complex.continuous_im.comp_continuousOn hgC_cont
  have ht_sph : toC t ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hlim_re : Tendsto (fun w ↦ (x.diskFunction w).re)
      (nhdsWithin (toC t) (Metric.ball 0 1)) (𝓝 (g t).re) := by
    have hp := TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1)
      (g := fun z ↦ (gC z).re) (by rwa [abs_one]) (by rwa [abs_one])
    rw [abs_one, hgC_toC t] at hp
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hdisk_re_im w hw).1.symm
  have hlim_im : Tendsto (fun w ↦ (x.diskFunction w).im)
      (nhdsWithin (toC t) (Metric.ball 0 1)) (𝓝 (g t).im) := by
    have hp := TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1)
      (g := fun z ↦ (gC z).im) (by rwa [abs_one]) (by rwa [abs_one])
    rw [abs_one, hgC_toC t] at hp
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hdisk_re_im w hw).2.symm
  have hlim : Tendsto (fun w ↦ ((x.diskFunction w).re : ℂ) +
      ((x.diskFunction w).im : ℂ) * Complex.I)
      (nhdsWithin (toC t) (Metric.ball 0 1))
      (𝓝 (((g t).re : ℂ) + ((g t).im : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_re).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_im).mul_const Complex.I)
  simpa only [Complex.re_add_im] using hlim

/-- **Continuous closed-disc extension of continuous-boundary Hardy functions**: if
$x \in H^2(\mathbb{T})$ agrees almost everywhere with a continuous function
$g \colon \mathbb{T} \to \mathbb{C}$, then $F_x$ extends continuously to $\overline{B(0, 1)}$
with boundary value $g(t)$ at $e^{2\pi i t}$. -/
theorem continuousOn_closedBall_diskFunction_of_ae_eq_continuous (x : HardySpace)
    {g : UnitAddCircle → ℂ} (hg : Continuous g)
    (hxg : (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle] g) :
    ∃ φ : ℂ → ℂ,
      Set.EqOn x.diskFunction φ (Metric.ball 0 1) ∧
      ContinuousOn φ (Metric.closedBall 0 1) ∧
      ∀ t : UnitAddCircle, φ (AddCircle.toCircle t : ℂ) = g t := by
  classical
  let eT := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let gCircle : Circle → ℂ := g ∘ eT.symm
  let φ (w : ℂ) : ℂ :=
    if w ∈ Metric.ball (0 : ℂ) 1 then x.diskFunction w
    else if hw : ‖w‖ = 1 then gCircle ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
    else 0
  have hφ_eq : Set.EqOn x.diskFunction φ (Metric.ball 0 1) := fun w hw ↦ by
    dsimp only [φ]
    split_ifs
    rfl
  have hφ_toC : ∀ t : UnitAddCircle, φ (toC t) = g t := fun t ↦ by
    have hnot : toC t ∉ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Circle.norm_coe]
      exact lt_irrefl 1
    have ht1 : ‖toC t‖ = 1 := Circle.norm_coe (AddCircle.toCircle t)
    have heT : (⟨toC t, mem_sphere_zero_iff_norm.mpr ht1⟩ : Circle) = eT t := by
      ext; simp [eT, AddCircle.homeomorphCircle_apply, toC]
    dsimp only [φ]
    split_ifs
    simp only [gCircle, Function.comp_apply, heT, eT.symm_apply_apply]
  have hφ_sph : ContinuousOn φ (Metric.sphere (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : (Metric.sphere (0 : ℂ) 1).domRestrict φ =
        fun z : Metric.sphere (0 : ℂ) 1 ↦
          gCircle ⟨z.1, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp z.2)⟩ := by
      ext z
      have hz1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      have hnot : (z : ℂ) ∉ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hz1]; exact lt_irrefl 1
      dsimp only [Set.domRestrict_apply, φ]
      split_ifs
      rfl
    rw [hrestrict]
    exact hg.comp (eT.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
  have hφ_cont : ContinuousOn φ (Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with hlt | heq
    · have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      have hev : φ =ᶠ[𝓝 w] x.diskFunction := by
        filter_upwards [isOpen_ball.mem_nhds hw_ball] with z hz
        exact (hφ_eq hz).symm
      exact ((x.analyticOnNhd_diskFunction w hw_ball).continuousAt.congr
        hev.symm).continuousWithinAt
    · have hw_sph : w ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
      let t : UnitAddCircle := eT.symm ⟨w, hw_sph⟩
      have ht_eq : toC t = w := by
        have h := eT.apply_symm_apply ⟨w, hw_sph⟩
        simpa [t, toC, eT, AddCircle.homeomorphCircle_apply] using congrArg Subtype.val h
      have hcl_eq : Metric.closedBall (0 : ℂ) 1 = Metric.ball 0 1 ∪ Metric.sphere 0 1 := by
        ext z; simp [le_iff_lt_or_eq]
      rw [ContinuousWithinAt, hcl_eq, nhdsWithin_union, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hlim : Tendsto x.diskFunction (nhdsWithin (toC t) (Metric.ball 0 1)) (𝓝 (g t)) :=
          tendsto_diskFunction_nhdsWithin_ball_of_ae_eq_continuous x hg hxg t
        rw [ht_eq, ← hφ_toC t, ht_eq] at hlim
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ hφ_eq hz)
      · exact hφ_sph w hw_sph
  exact ⟨φ, hφ_eq, hφ_cont, hφ_toC⟩

/-- If an analytic multiplier $\theta \in H^\infty(\mathbb{T})$ has a disk function
$F_{T_\theta e_0}$ extending continuously to $\overline{B(0, 1)}$ with unimodular values on
$S^1$, then $\theta$ is a finite Blaschke product. -/
theorem isFiniteBlaschkeProduct_of_continuousOn_closedBall_diskFunction
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    {φ : ℂ → ℂ}
    (hφ_eq : Set.EqOn (toeplitz θ (hardyBasis 0)).diskFunction φ (Metric.ball 0 1))
    (hφ_cont : ContinuousOn φ (Metric.closedBall 0 1))
    (hφ_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ z‖ = 1) :
    IsFiniteBlaschkeProduct θ := by
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    (toeplitz θ (hardyBasis 0)).differentiableOn_diskFunction.congr
      (fun z hz ↦ (hφ_eq hz).symm)
  obtain ⟨u, as, has⟩ :=
    exists_eq_finiteBlaschke_closedBall_of_diffContOnCl_of_norm_eq_one hφ_diff hφ_cont hφ_sphere
  refine ⟨u, as, ?_⟩
  refine eq_of_eqOn_diskFunction_toeplitz hθ
    (isInnerMultiplier_blaschkeProductMultiplier u as).mem_hardyMultiplierAlgebra fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [hφ_eq hz, has z (ball_subset_closedBall hz),
    diskFunction_toeplitz_blaschkeProductMultiplier u as hz1]

/-- Any inner multiplier $\theta \in L^\infty(\mathbb{T})$ admitting a continuous representative on
$\mathbb{T}$ is a finite Blaschke product. -/
theorem isFiniteBlaschkeProduct_of_isInnerMultiplier_of_ae_eq_continuous
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {g : UnitAddCircle → ℂ} (hg : Continuous g)
    (hθg : (θ : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] g) :
    IsFiniteBlaschkeProduct θ := by
  let x : HardySpace := toeplitz θ (hardyBasis 0)
  have hx_ae : (x : L2T) =ᵐ[μT] g :=
    (coe_toeplitz_hardyBasis_zero_ae hθ.mem_hardyMultiplierAlgebra).trans hθg
  have hg1_ae : (fun t : UnitAddCircle ↦ ‖g t‖) =ᵐ[μT] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hθg, hθ.ae_norm_eq_one] with t htg ht1
    rw [← htg, ht1]
  have hg1 : ∀ t : UnitAddCircle, ‖g t‖ = 1 :=
    congrFun ((hg.norm.ae_eq_iff_eq μT continuous_const).mp hg1_ae)
  obtain ⟨φ, hφ_eq, hφ_cont, hφ_toC⟩ :=
    continuousOn_closedBall_diskFunction_of_ae_eq_continuous x hg hx_ae
  refine isFiniteBlaschkeProduct_of_continuousOn_closedBall_diskFunction
    hθ.mem_hardyMultiplierAlgebra hφ_eq hφ_cont fun z hz ↦ ?_
  let eT := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let t : UnitAddCircle := eT.symm ⟨z, hz⟩
  have ht_eq : toC t = z := by
    have h := eT.apply_symm_apply ⟨z, hz⟩
    simpa [t, toC, eT, AddCircle.homeomorphCircle_apply] using congrArg Subtype.val h
  rw [← ht_eq, hφ_toC t, hg1 t]

/-- Any inner multiplier with a continuous representative on $\mathbb{T}$ has a
finite-dimensional model space $K_\theta$. -/
theorem finiteDimensional_hardyModelSpace_of_isInnerMultiplier_of_ae_eq_continuous
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {g : UnitAddCircle → ℂ} (hg : Continuous g)
    (hθg : (θ : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] g) :
    FiniteDimensional ℂ (hardyModelSpace θ) :=
  (finiteDimensional_hardyModelSpace_iff_isFiniteBlaschkeProduct hθ).mpr
    (isFiniteBlaschkeProduct_of_isInnerMultiplier_of_ae_eq_continuous hθ hg hθg)

private lemma exists_continuous_ae_eq_blaschkeProductMultiplier (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) :
    Continuous (fun t : UnitAddCircle ↦ (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
      (toC t - a.1) / (1 - starRingEnd ℂ a.1 * toC t)).prod) ∧
      (blaschkeProductMultiplier u as : UnitAddCircle → ℂ) =ᵐ[μT]
        fun t : UnitAddCircle ↦ (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
          (toC t - a.1) / (1 - starRingEnd ℂ a.1 * toC t)).prod := by
  refine ⟨?_, ?_⟩
  · refine continuous_const.mul ?_
    induction as with
    | nil => simp [continuous_const]
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons]
      have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
      have hfac : Continuous fun t : UnitAddCircle ↦
          (toC t - a.1) / (1 - starRingEnd ℂ a.1 * toC t) :=
        (cont_toC.sub continuous_const).div
          (continuous_const.sub (continuous_const.mul cont_toC)) fun t ↦ by
            have h := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a.1) (z := toC t)
              (Circle.norm_coe _).le
            exact norm_pos_iff.mp (by linarith)
      exact hfac.mul ih
  · have hprod_ae : ∀ as' : List (Metric.ball (0 : ℂ) 1),
        ((as'.map fun a : Metric.ball (0 : ℂ) 1 ↦ blaschkeFactorLp a.1).prod :
            UnitAddCircle → ℂ) =ᵐ[μT]
          fun t ↦ (as'.map fun a : Metric.ball (0 : ℂ) 1 ↦
            (toC t - a.1) / (1 - starRingEnd ℂ a.1 * toC t)).prod := by
      intro as'
      induction as' with
      | nil =>
        refine (Lp.coeFn_one (μ := μT) :
          ((1 : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 1).mono fun t ht ↦ ?_
        simpa only [List.map_nil, List.prod_nil, Pi.one_apply] using ht
      | cons a as' ih =>
        simp only [List.map_cons, List.prod_cons]
        have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
        filter_upwards [Lp.coeFn_mul (blaschkeFactorLp a.1)
          (as'.map fun b : Metric.ball (0 : ℂ) 1 ↦ blaschkeFactorLp b.1).prod,
          coeFn_blaschkeFactorLp ha, ih] with t hm hba has'
        rw [hm, Pi.mul_apply, hba, has']
    filter_upwards [Lp.coeFn_smul (u : ℂ)
      (as.map fun a : Metric.ball (0 : ℂ) 1 ↦ blaschkeFactorLp a.1).prod,
      hprod_ae as] with t hsm hp
    rw [blaschkeProductMultiplier_def, hsm, Pi.smul_apply, smul_eq_mul, hp]

/-- **Characterization of continuous inner multipliers**: an element
$\theta \in L^\infty(\mathbb{T})$ is a finite Blaschke product if and only if $\theta$ is an
inner multiplier admitting a continuous representative on $\mathbb{T}$. -/
theorem isFiniteBlaschkeProduct_iff_isInnerMultiplier_and_exists_continuous
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsFiniteBlaschkeProduct θ ↔
      IsInnerMultiplier θ ∧
        ∃ g : UnitAddCircle → ℂ, Continuous g ∧
          (θ : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] g := by
  constructor
  · rintro ⟨u, as, rfl⟩
    obtain ⟨hg_cont, hB_ae⟩ := exists_continuous_ae_eq_blaschkeProductMultiplier u as
    exact ⟨isInnerMultiplier_blaschkeProductMultiplier u as, _, hg_cont, hB_ae⟩
  · rintro ⟨hθ, g, hg, hθg⟩
    exact isFiniteBlaschkeProduct_of_isInnerMultiplier_of_ae_eq_continuous hθ hg hθg

/-- **Continuous unimodular $H^2(\mathbb{T})$ functions are finite Blaschke products**: if
$x \in H^2(\mathbb{T})$ agrees almost everywhere with a continuous unimodular function
$g \colon \mathbb{T} \to \mathbb{C}$, then there exist $u \in S^1$ and a finite list $A$ in
$\mathbb{D}$ such that $x = T_{B_{u, A}} e_0$, $g(t) = B_{u, A}(e^{2\pi i t})$ everywhere on
$\mathbb{T}$, and $F_x(w) = B_{u, A}(w)$ on $\mathbb{D}$. -/
theorem exists_finiteBlaschke_of_hardySpace_of_ae_eq_continuous (x : HardySpace)
    {g : UnitAddCircle → ℂ} (hg : Continuous g)
    (hxg : (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle] g)
    (hg1 : ∀ t : UnitAddCircle, ‖g t‖ = 1) :
    ∃ (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)),
      x = toeplitz (blaschkeProductMultiplier u as) (hardyBasis 0) ∧
      (∀ t : UnitAddCircle, g t = (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
        ((AddCircle.toCircle t : ℂ) - a.1) /
          (1 - starRingEnd ℂ a.1 * (AddCircle.toCircle t : ℂ))).prod) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        x.diskFunction w = (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
          (w - a.1) / (1 - starRingEnd ℂ a.1 * w)).prod) := by
  have hg_memLp : MemLp g ∞ μT :=
    memLp_top_of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ (hg1 t).le)
  let θ : LinfT := hg_memLp.toLp g
  have hθg : (θ : UnitAddCircle → ℂ) =ᵐ[μT] g := hg_memLp.coeFn_toLp
  have hθx : (θ : UnitAddCircle → ℂ) =ᵐ[μT] (x : L2T) := hθg.trans hxg.symm
  have hθ_alg : θ ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    have hcoeff := congrFun (fourierCoeff_congr_ae hθx) n
    rw [hcoeff]
    exact HardySpace.fourierCoeff_eq_zero x hn
  have hθ_in : IsInnerMultiplier θ := by
    rw [isInnerMultiplier_iff]
    refine ⟨hθ_alg, ?_⟩
    filter_upwards [hθg] with t ht
    rw [ht, hg1 t]
  obtain ⟨u, as, hθ_eq⟩ :=
    isFiniteBlaschkeProduct_of_isInnerMultiplier_of_ae_eq_continuous hθ_in hg hθg
  have hx_eq : x = toeplitz (blaschkeProductMultiplier u as) (hardyBasis 0) := by
    have htoe : ((toeplitz θ (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (x : L2T) :=
      (coe_toeplitz_hardyBasis_zero_ae hθ_alg).trans hθx
    have hx_θ : toeplitz θ (hardyBasis 0) = x := Subtype.ext (Lp.ext htoe)
    rw [← hx_θ, hθ_eq]
  obtain ⟨hgB_cont, hBgB⟩ := exists_continuous_ae_eq_blaschkeProductMultiplier u as
  have hggB_ae : g =ᵐ[μT] fun t : UnitAddCircle ↦ (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
      (toC t - a.1) / (1 - starRingEnd ℂ a.1 * toC t)).prod :=
    hθg.symm.trans (by rw [hθ_eq]; exact hBgB)
  have hggB := (hg.ae_eq_iff_eq μT hgB_cont).mp hggB_ae
  refine ⟨u, as, hx_eq, ?_, ?_⟩
  · intro t
    exact congrFun hggB t
  · intro w hw
    rw [hx_eq, diskFunction_toeplitz_blaschkeProductMultiplier u as (mem_ball_zero_iff.mp hw)]

/-- Variant of `HardyModelSpace.exists_finiteBlaschke_of_hardySpace_of_ae_eq_continuous` assuming
almost-everywhere unimodularity on $\mathbb{T}$ in $L^2(\mathbb{T})$. -/
theorem exists_finiteBlaschke_of_hardySpace_of_ae_eq_continuous_of_ae_norm_eq_one
    (x : HardySpace) {g : UnitAddCircle → ℂ} (hg : Continuous g)
    (hxg : (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle] g)
    (hx1 : ∀ᵐ t : UnitAddCircle ∂(AddCircle.haarAddCircle (T := 1)),
      ‖(x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ = 1) :
    ∃ (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)),
      x = toeplitz (blaschkeProductMultiplier u as) (hardyBasis 0) ∧
      (∀ t : UnitAddCircle, g t = (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
        ((AddCircle.toCircle t : ℂ) - a.1) /
          (1 - starRingEnd ℂ a.1 * (AddCircle.toCircle t : ℂ))).prod) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        x.diskFunction w = (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
          (w - a.1) / (1 - starRingEnd ℂ a.1 * w)).prod) := by
  have hg1_ae : (fun t : UnitAddCircle ↦ ‖g t‖) =ᵐ[μT] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hxg, hx1] with t htx ht1
    rw [← htx, ht1]
  have hg1 : ∀ t : UnitAddCircle, ‖g t‖ = 1 :=
    congrFun ((hg.norm.ae_eq_iff_eq μT continuous_const).mp hg1_ae)
  exact exists_finiteBlaschke_of_hardySpace_of_ae_eq_continuous x hg hxg hg1

/-! ### Positive and Negative Witnesses -/

/-- Positive witness: every nonnegative Fourier monomial $e_n$ ($n \in \mathbb{N}$) is a finite
Blaschke product via its continuous representative `fourier (n : ℤ)`. -/
theorem isFiniteBlaschkeProduct_fourierLp_natCast (n : ℕ) :
    IsFiniteBlaschkeProduct (fourierLp (T := 1) ∞ (n : ℤ)) :=
  isFiniteBlaschkeProduct_of_isInnerMultiplier_of_ae_eq_continuous
    (isInnerMultiplier_fourierLp_natCast n)
    (fourier (T := 1) (n : ℤ)).continuous
    (coeFn_fourierLp (T := 1) ∞ (n : ℤ))

/-- Negative witness: for every $c > 0$, the atomic singular inner multiplier $S_c$ admits no
continuous representative on $\mathbb{T}$. -/
theorem not_exists_continuous_ae_eq_atomicSingularInner {c : ℝ} (hc : 0 < c) :
    ¬ ∃ g : UnitAddCircle → ℂ, Continuous g ∧
      (atomicSingularInner c : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] g := by
  rintro ⟨g, hg, hcg⟩
  exact not_isFiniteBlaschkeProduct_atomicSingularInner hc
    (isFiniteBlaschkeProduct_of_isInnerMultiplier_of_ae_eq_continuous
      (isInnerMultiplier_atomicSingularInner c hc.le) hg hcg)

/-- Negative witness: for every $c > 0$, the disk function $F_{T_{S_c} e_0}$ of the atomic
singular inner multiplier $S_c$ admits no continuous extension to $\overline{B(0, 1)}$ with
unimodular values on $S^1$. -/
theorem not_exists_continuousOn_closedBall_diskFunction_atomicSingularInner {c : ℝ} (hc : 0 < c) :
    ¬ ∃ φ : ℂ → ℂ,
      Set.EqOn (toeplitz (atomicSingularInner c) (hardyBasis 0)).diskFunction φ
        (Metric.ball 0 1) ∧
      ContinuousOn φ (Metric.closedBall 0 1) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ z‖ = 1 := by
  rintro ⟨φ, hφ_eq, hφ_cont, hφ_sph⟩
  exact not_isFiniteBlaschkeProduct_atomicSingularInner hc
    (isFiniteBlaschkeProduct_of_continuousOn_closedBall_diskFunction
      (isInnerMultiplier_atomicSingularInner c hc.le).mem_hardyMultiplierAlgebra
      hφ_eq hφ_cont hφ_sph)

end ContinuousUnimodularBlaschke

end HardyModelSpace
