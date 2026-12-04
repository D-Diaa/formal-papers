/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.Superconnection
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Fredholm.DeterminantLine.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bismut–Levi-Civita Superconnections and Quillen Transgression

Develops the Bismut–Levi-Civita superconnection, exponential Quillen superconnection transgression
on complete normed superalgebras, Quillen metric determinant lines, and finite-dimensional
concentration witnesses:

1. **Bismut–Levi-Civita superconnection, degree rescaling, and Quillen metric determinant lines**:
   `quillenSuperconnection`, `bismutSuperconnection`, `bismutDegreeRescaling`, the rescaling
   identity `sqrt_smul_bismutDegreeRescaling_eq`, `hasDerivAt_bismutSuperconnection`, and
   `quillenSlabNorm` with spectral slab cutoff invariance via `Superalgebra.quillenSlabScaleEquiv`
   and `ContinuousLinearMap.detLineStabilizationEquiv`.
2. **Exponential Quillen superconnection transgression theorem**:
   `dM_supertrace_exp_neg_eq_zero` and `quillen_superconnection_transgression` proved under standard
   Lean axioms on any complete normed `ℝ`-superalgebra, establishing `d_B`-closedness of
   `Str(exp(-F_t))`, Duhamel–Quillen differentiation `∂_t Str(exp(-F_t)) = -d_B Str(A'_t e^{-F_t})`,
   and exact cohomological constancy across `[t₁, t₂]`.
3. **Finite-dimensional Quillen superconnection concentration witness and jumping-kernel
   sharpness**: `finiteDimQuillenSupertrace`, `tendsto_finite_dim_quillen_supertrace`,
   an unnamed non-degenerate rank `(2, 1)` superconnection concentration `example`, and
   `quillen_superconnection_jumping_kernel_sharpness` proved under standard Lean axioms.

## Main definitions

- `PaperLib.Geometry.IndexTheory.quillenSuperconnection`,
  `PaperLib.Geometry.IndexTheory.bismutSuperconnection`,
  `PaperLib.Geometry.IndexTheory.bismutDegreeRescaling`,
  `PaperLib.Geometry.IndexTheory.quillenSlabNorm`.
- `PaperLib.Geometry.IndexTheory.finiteDimQuillenSupertrace`.

## Main results

- `PaperLib.Geometry.IndexTheory.sqrt_smul_bismutDegreeRescaling_eq`,
  `PaperLib.Geometry.IndexTheory.hasDerivAt_bismutSuperconnection`,
  `PaperLib.Geometry.IndexTheory.quillenSlabNorm_transition_isometry`,
  `PaperLib.Geometry.IndexTheory.fredholm_detLine_stabilization_and_finrank`.
- `PaperLib.Geometry.IndexTheory.dM_supertrace_exp_neg_eq_zero`,
  `PaperLib.Geometry.IndexTheory.quillen_superconnection_transgression`.
- `PaperLib.Geometry.IndexTheory.tendsto_finite_dim_quillen_supertrace`,
  `PaperLib.Geometry.IndexTheory.quillen_superconnection_jumping_kernel_sharpness`.

## References

- N. Berline, E. Getzler, and M. Vergne (1992), *Heat Kernels and Dirac Operators*, Grundlehren
  der mathematischen Wissenschaften 298, Springer, Chapters 9–10.
- J.-M. Bismut (1986), *The Atiyah–Singer index theorem for families of Dirac operators: Two heat
  equation proofs*, Invent. Math. 83, 91–151.
- D. Quillen (1985), *Superconnections and the Chern character*, Topology 24, 89–95.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Module Set Topology
open scoped Nat TensorProduct

namespace PaperLib.Geometry.IndexTheory

open TauCeti

/-! ### 1. Bismut–Levi-Civita Superconnection, Degree Rescaling, and Quillen Slab Metric -/

section BismutSuperconnectionDefs

/-- Scaled Quillen superconnection `∇ + √t • V` associated to a degree-`1` connection component
`conn1` and degree-`0` odd bundle endomorphism / fiberwise Dirac operator `dirac0`. -/
def quillenSuperconnection {A : Type*} [AddCommGroup A] [Module ℝ A]
    (conn1 dirac0 : A) (t : ℝ) : A :=
  conn1 + Real.sqrt t • dirac0

/-- Definitional unfolding of `quillenSuperconnection`. -/
theorem quillenSuperconnection_def {A : Type*} [AddCommGroup A] [Module ℝ A]
    (conn1 dirac0 : A) (t : ℝ) :
    quillenSuperconnection conn1 dirac0 t = conn1 + Real.sqrt t • dirac0 := by
  rfl

/-- At `t = 0`, `quillenSuperconnection conn1 dirac0 0` reduces to `conn1`. -/
@[simp, grind =]
theorem quillenSuperconnection_zero {A : Type*} [AddCommGroup A] [Module ℝ A]
    (conn1 dirac0 : A) :
    quillenSuperconnection conn1 dirac0 0 = conn1 := by
  simp [quillenSuperconnection]

/-- At `t = 1`, `quillenSuperconnection conn1 dirac0 1` equals `conn1 + dirac0`. -/
@[simp, grind =]
theorem quillenSuperconnection_one {A : Type*} [AddCommGroup A] [Module ℝ A]
    (conn1 dirac0 : A) :
    quillenSuperconnection conn1 dirac0 1 = conn1 + dirac0 := by
  simp [quillenSuperconnection]

/-- The **Bismut–Levi-Civita superconnection**
`𝔸_t = √t • D_b + ∇^{π_* E, u} - (1 / (4 √t)) • c(T)` decomposed into its horizontal form-degree
`0`, `1`, and `2` odd components `(dirac0, conn1, cliffCurv2)`. -/
def bismutSuperconnection {A : Type*} [AddCommGroup A] [Module ℝ A]
    (dirac0 conn1 cliffCurv2 : A) (t : ℝ) : A :=
  Real.sqrt t • dirac0 + conn1 - (1 / (4 * Real.sqrt t)) • cliffCurv2

/-- Definitional unfolding of `bismutSuperconnection`. -/
theorem bismutSuperconnection_def {A : Type*} [AddCommGroup A] [Module ℝ A]
    (dirac0 conn1 cliffCurv2 : A) (t : ℝ) :
    bismutSuperconnection dirac0 conn1 cliffCurv2 t =
      Real.sqrt t • dirac0 + conn1 - (1 / (4 * Real.sqrt t)) • cliffCurv2 := by
  rfl

/-- Unscaled Bismut superconnection at `t = 1`: `D_b + ∇^{π_* E, u} - (1 / 4) • c(T)`. -/
@[simp, grind =]
theorem bismutSuperconnection_one {A : Type*} [AddCommGroup A] [Module ℝ A]
    (dirac0 conn1 cliffCurv2 : A) :
    bismutSuperconnection dirac0 conn1 cliffCurv2 1 =
      dirac0 + conn1 - (1 / 4 : ℝ) • cliffCurv2 := by
  simp [bismutSuperconnection]

/-- When the horizontal distribution curvature `c(T)` vanishes (`cliffCurv2 = 0`),
`bismutSuperconnection` reduces to `quillenSuperconnection`. -/
@[simp, grind =]
theorem bismutSuperconnection_zero_cliffCurv {A : Type*} [AddCommGroup A] [Module ℝ A]
    (dirac0 conn1 : A) (t : ℝ) :
    bismutSuperconnection dirac0 conn1 0 t = quillenSuperconnection conn1 dirac0 t := by
  simp [bismutSuperconnection, quillenSuperconnection, add_comm]

/-- Odd superalgebra parity of `bismutSuperconnection` whenever its horizontal form-degree `0`,
`1`, and `2` pieces lie in the odd subspace `𝒜 1`. -/
theorem bismutSuperconnection_mem_one {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} {dirac0 conn1 cliffCurv2 : A}
    (h0 : dirac0 ∈ 𝒜 1) (h1 : conn1 ∈ 𝒜 1) (h2 : cliffCurv2 ∈ 𝒜 1) (t : ℝ) :
    bismutSuperconnection dirac0 conn1 cliffCurv2 t ∈ 𝒜 1 :=
  sub_mem (add_mem (Submodule.smul_mem _ _ h0) h1) (Submodule.smul_mem _ _ h2)

/-- Horizontal exterior-degree rescaling operator `δ_t(x₀ + x₁ + x₂) = x₀ + t^{-1/2} x₁ + t^{-1} x₂`
conjugating the unscaled Bismut superconnection `𝔸₁` to `t^{-1/2} 𝔸_t`. -/
def bismutDegreeRescaling {A : Type*} [AddCommGroup A] [Module ℝ A]
    (x0 x1 x2 : A) (t : ℝ) : A :=
  x0 + (Real.sqrt t)⁻¹ • x1 + t⁻¹ • x2

/-- Definitional unfolding of `bismutDegreeRescaling`. -/
theorem bismutDegreeRescaling_def {A : Type*} [AddCommGroup A] [Module ℝ A]
    (x0 x1 x2 : A) (t : ℝ) :
    bismutDegreeRescaling x0 x1 x2 t = x0 + (Real.sqrt t)⁻¹ • x1 + t⁻¹ • x2 := by
  rfl

/-- **Bismut rescaling conjugacy identity**: for `0 < t`, multiplying
`bismutDegreeRescaling dirac0 conn1 (-(1 / 4) • cliffCurv2) t` by `√t` recovers
`bismutSuperconnection dirac0 conn1 cliffCurv2 t` (`√t • δ_t(𝔸₁) = 𝔸_t`). -/
theorem sqrt_smul_bismutDegreeRescaling_eq {A : Type*} [AddCommGroup A] [Module ℝ A]
    (dirac0 conn1 cliffCurv2 : A) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t • bismutDegreeRescaling dirac0 conn1 (-(1 / 4 : ℝ) • cliffCurv2) t =
      bismutSuperconnection dirac0 conn1 cliffCurv2 t := by
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hc1 : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hsq_pos.ne'
  have hc2 : Real.sqrt t * (t⁻¹ * (-(1 / 4 : ℝ))) = -(1 / (4 * Real.sqrt t)) := by
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hsq_pos.ne')
    calc Real.sqrt t * (t⁻¹ * (-(1 / 4 : ℝ))) * (4 * Real.sqrt t)
        = -(t⁻¹ * (Real.sqrt t * Real.sqrt t)) := by ring
      _ = -(t⁻¹ * t) := by rw [Real.mul_self_sqrt ht.le]
      _ = -1 := by rw [inv_mul_cancel₀ ht.ne']
      _ = -(1 / (4 * Real.sqrt t)) * (4 * Real.sqrt t) := by
          rw [neg_mul, one_div_mul_cancel (mul_ne_zero (by norm_num) hsq_pos.ne')]
  calc Real.sqrt t • bismutDegreeRescaling dirac0 conn1 (-(1 / 4 : ℝ) • cliffCurv2) t
      = Real.sqrt t • dirac0 + (Real.sqrt t * (Real.sqrt t)⁻¹) • conn1 +
          (Real.sqrt t * (t⁻¹ * (-(1 / 4 : ℝ)))) • cliffCurv2 := by
        rw [bismutDegreeRescaling_def, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          mul_assoc]
    _ = Real.sqrt t • dirac0 + conn1 - (1 / (4 * Real.sqrt t)) • cliffCurv2 := by
        rw [hc1, one_smul, hc2, neg_smul, sub_eq_add_neg]
    _ = bismutSuperconnection dirac0 conn1 cliffCurv2 t := (bismutSuperconnection_def _ _ _ _).symm

/-- Time derivative of `bismutSuperconnection` for `0 < t`:
`∂_t 𝔸_t = (1 / (2 √t)) • D_b + (1 / (8 t √t)) • c(T)`. -/
theorem hasDerivAt_bismutSuperconnection {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (dirac0 conn1 cliffCurv2 : A) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bismutSuperconnection dirac0 conn1 cliffCurv2)
      ((1 / (2 * Real.sqrt t)) • dirac0 + (1 / (8 * t * Real.sqrt t)) • cliffCurv2) t := by
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hd_term1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt s • dirac0 + conn1)
      ((1 / (2 * Real.sqrt t)) • dirac0) t := by
    simpa using (hd_sqrt.smul_const dirac0).add_const conn1
  have hd_four : HasDerivAt (fun s : ℝ ↦ 4 * Real.sqrt s) (4 * (1 / (2 * Real.sqrt t))) t := by
    simpa using hd_sqrt.const_mul 4
  have hfour_ne : 4 * Real.sqrt t ≠ 0 := mul_ne_zero (by norm_num) hsq_pos.ne'
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (4 * Real.sqrt s)⁻¹)
      (-(1 / (8 * t * Real.sqrt t))) t := by
    refine (hd_four.inv hfour_ne).congr_deriv ?_
    have hsq : (4 * Real.sqrt t) ^ 2 = 16 * t := by
      calc (4 * Real.sqrt t) ^ 2 = 16 * (Real.sqrt t ^ 2) := by ring
        _ = 16 * t := by rw [Real.sq_sqrt ht.le]
    rw [hsq]
    field_simp [ht.ne', hsq_pos.ne']
    ring
  have hd_sub : HasDerivAt
      (fun s : ℝ ↦ (Real.sqrt s • dirac0 + conn1) - (4 * Real.sqrt s)⁻¹ • cliffCurv2)
      ((1 / (2 * Real.sqrt t)) • dirac0 - (-(1 / (8 * t * Real.sqrt t))) • cliffCurv2) t :=
    hd_term1.sub (hd_inv.smul_const cliffCurv2)
  have hfn : bismutSuperconnection dirac0 conn1 cliffCurv2 =
      fun s : ℝ ↦ (Real.sqrt s • dirac0 + conn1) - (4 * Real.sqrt s)⁻¹ • cliffCurv2 := by
    ext s; simp [bismutSuperconnection_def, one_div]
  rw [hfn]
  exact hd_sub.congr_deriv (by rw [neg_smul, sub_neg_eq_add])

/-- Slab-regularized Quillen determinant norm `(∏_{N₁ ≤ n < N₂} √(lam n))⁻¹ * ‖v‖` on a
one-dimensional determinant line `L` truncated at eigenvalue index `N₂`. -/
def quillenSlabNorm {L : Type*} [SeminormedAddCommGroup L]
    (lam : ℕ → ℝ) (N₁ N₂ : ℕ) (v : L) : ℝ :=
  (Superalgebra.quillenSpectralSlabFactor lam N₁ N₂)⁻¹ * ‖v‖

/-- Definitional unfolding of `quillenSlabNorm`. -/
theorem quillenSlabNorm_def {L : Type*} [SeminormedAddCommGroup L]
    (lam : ℕ → ℝ) (N₁ N₂ : ℕ) (v : L) :
    quillenSlabNorm lam N₁ N₂ v =
      (Superalgebra.quillenSpectralSlabFactor lam N₁ N₂)⁻¹ * ‖v‖ := by
  rfl

/-- Pullback compatibility of `quillenSlabNorm` under `Superalgebra.quillenSlabScaleEquiv`. -/
@[grind =]
theorem quillenSlabNorm_quillenSlabScaleEquiv {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (N₁ N₂ : ℕ) (v : L) :
    quillenSlabNorm lam N₁ N₂ (Superalgebra.quillenSlabScaleEquiv ℂ L hlam N₁ N₂ v) = ‖v‖ :=
  Superalgebra.inv_mul_norm_quillenSlabScaleEquiv ℂ L hlam N₁ N₂ v

/-- **Quillen metric slab-cutoff invariance**: for `N₁ ≤ N₂ ≤ N₃`, the slab transition isomorphism
`Superalgebra.quillenSlabScaleEquiv ℂ L hlam N₂ N₃` is an isometry from `quillenSlabNorm lam N₁ N₂`
to `quillenSlabNorm lam N₁ N₃`. -/
theorem quillenSlabNorm_transition_isometry {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) {N₁ N₂ N₃ : ℕ} (h₁₂ : N₁ ≤ N₂) (h₂₃ : N₂ ≤ N₃)
    (w : L) :
    quillenSlabNorm lam N₁ N₃ (Superalgebra.quillenSlabScaleEquiv ℂ L hlam N₂ N₃ w) =
      quillenSlabNorm lam N₁ N₂ w := by
  have hpos₁₂ := Superalgebra.quillenSpectralSlabFactor_pos hlam N₁ N₂
  have hpos₂₃ := Superalgebra.quillenSpectralSlabFactor_pos hlam N₂ N₃
  rw [quillenSlabNorm_def, quillenSlabNorm_def, Superalgebra.norm_quillenSlabScaleEquiv,
    ← Superalgebra.quillenSpectralSlabFactor_mul lam h₁₂ h₂₃]
  field_simp [hpos₁₂.ne', hpos₂₃.ne']

/-- Stabilized complex Quillen determinant line equivalence for a Fredholm chiral fiber operator
`Dpos : E →L[ℂ] F` and finite-dimensional surjective stabilizer `D₂ : Λ →L[ℂ] F`, combined with
one-dimensionality `finrank ℂ Dpos.detLine = 1`. -/
theorem fredholm_detLine_stabilization_and_finrank {E Λ F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    [FiniteDimensional ℂ Λ] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Dpos : E →L[ℂ] F} (hFred : Dpos.IsFredholm) {D₂ : Λ →L[ℂ] F}
    (hSurj : Function.Surjective (Dpos.coprod D₂)) :
    Module.finrank ℂ (Dpos : E →ₗ[ℂ] F).detLine = 1 ∧
      Nonempty (TauCeti.detLine ℂ (Dpos.coprod D₂).ker ⊗[ℂ]
        Module.Dual ℂ (TauCeti.detLine ℂ Λ) ≃ₗ[ℂ] (Dpos : E →ₗ[ℂ] F).detLine) := by
  let _ : FiniteDimensional ℂ Dpos.ker := hFred.finite_ker
  exact ⟨(Dpos : E →ₗ[ℂ] F).finrank_detLine,
    ⟨ContinuousLinearMap.detLineStabilizationEquiv Dpos D₂ hSurj⟩⟩

end BismutSuperconnectionDefs

/-! ### 2. Exponential Quillen Superconnection Transgression on Complete Normed Superalgebras -/

section ExponentialQuillenTransgression

private lemma hasDerivAt_pow_noncomm_curve {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {g : ℝ → A} {g' : A} {t : ℝ} (hg : HasDerivAt g g' t) :
    ∀ k : ℕ, HasDerivAt (fun s ↦ g s ^ k)
      (∑ j ∈ Finset.range k, g t ^ j * g' * g t ^ (k - 1 - j)) t
  | 0 => by simpa using hasDerivAt_const t (1 : A)
  | k + 1 => by
    have ih := hasDerivAt_pow_noncomm_curve hg k
    have hmul : HasDerivAt (fun s ↦ g s ^ k * g s)
        ((∑ j ∈ Finset.range k, g t ^ j * g' * g t ^ (k - 1 - j)) * g t + g t ^ k * g') t :=
      ih.mul hg
    have hfn : (fun s ↦ g s ^ (k + 1)) = fun s ↦ g s ^ k * g s :=
      funext fun s ↦ pow_succ (g s) k
    have hsum : (∑ j ∈ Finset.range (k + 1), g t ^ j * g' * g t ^ (k - j)) =
        (∑ j ∈ Finset.range k, g t ^ j * g' * g t ^ (k - 1 - j)) * g t + g t ^ k * g' := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      rw [hsub, pow_succ, ← mul_assoc]
    simpa only [Nat.add_sub_cancel, hfn, hsum] using hmul

private lemma norm_pow_le_max_one {A : Type*} [NormedRing A] {x : A} {R : ℝ}
    (hR0 : 0 ≤ R) (hx : ‖x‖ ≤ R) (m : ℕ) :
    ‖x ^ m‖ ≤ max 1 ‖(1 : A)‖ * R ^ m := by
  rcases m with _ | m
  · simp
  · have h1 : 1 ≤ max 1 ‖(1 : A)‖ := le_max_left 1 _
    calc ‖x ^ (m + 1)‖ ≤ ‖x‖ ^ (m + 1) := norm_pow_le' x (Nat.succ_pos m)
      _ ≤ R ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg x) hx (m + 1)
      _ = 1 * R ^ (m + 1) := (one_mul _).symm
      _ ≤ max 1 ‖(1 : A)‖ * R ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hR0 (m + 1))

private lemma continuous_exp_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : Continuous (NormedSpace.exp : A → A) :=
  continuous_iff_continuousAt.mpr fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt

/-- **`d_M`-closedness of the exponential superconnection Chern character**: on a complete normed
`ℝ`-superalgebra `(A, 𝒜)` with continuous differential-compatible supertrace `(τ, dA, dM)`, if
`D ∈ 𝒜 1` and `F ∈ 𝒜 0` satisfy `covariantSuperderivation 𝒜 dA D F = 0`, then
`dM (τ (NormedSpace.exp (-F))) = 0`. -/
theorem dM_supertrace_exp_neg_eq_zero {A M : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜]
    {τ : A →L[ℝ] M} {dA : A →ₗ[ℝ] A} {dM : M →L[ℝ] M} {D F : A}
    (hcompat : Superalgebra.IsDiffCompatibleSupertrace 𝒜 τ.toLinearMap dA dM.toLinearMap)
    (hD : D ∈ 𝒜 1) (hF : F ∈ 𝒜 0)
    (hBianchi : Superalgebra.covariantSuperderivation 𝒜 dA D F = 0) :
    dM (τ (NormedSpace.exp (-F))) = 0 := by
  have hnegF : -F ∈ 𝒜 0 := neg_mem hF
  have hBneg : Superalgebra.covariantSuperderivation 𝒜 dA D (-F) = 0 := by
    rw [map_neg, hBianchi, neg_zero]
  have hexp : NormedSpace.exp (-F) = ∑' n : ℕ, (n !⁻¹ : ℝ) • (-F) ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) (-F)
  have hsum : Summable (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (-F) ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (-F)
  change (dM.comp τ) (NormedSpace.exp (-F)) = 0
  rw [hexp, (dM.comp τ).map_tsum hsum]
  have hzero : (fun n : ℕ ↦ (dM.comp τ) ((n !⁻¹ : ℝ) • (-F) ^ n)) = fun _ ↦ 0 := by
    ext n
    rw [ContinuousLinearMap.comp_apply, map_smul, map_smul]
    have hz := Superalgebra.dM_supertrace_pow_eq_zero hcompat hD hnegF hBneg n
    change (n !⁻¹ : ℝ) • dM.toLinearMap (τ.toLinearMap ((-F) ^ n)) = 0
    rw [hz, smul_zero]
  rw [hzero, tsum_zero]

/-- **Quillen Superconnection Transgression Formula and Closedness** (proved under standard Lean
axioms): for every `C¹` family of odd superconnections `At` on an open set `U ⊆ ℝ` in a complete
normed `ℝ`-superalgebra `(A, 𝒜)` with curvature `Ft s = dA (At s) + superconnectionCurvature (At s)`
and differential-compatible continuous supertrace `(τ, dA, dM)` (`dA² = 0`):
1. The exponential Chern character `τ (exp (-Ft t))` is `dM`-closed at every `t ∈ U`;
2. `s ↦ τ (exp (-Ft s))` is differentiable at every `t ∈ U` with exact transgression derivative
   `-dM (τ (At' t * exp (-Ft t)))`;
3. On every closed segment `uIcc t₁ t₂ ⊆ U`,
   `τ (exp (-Ft t₂)) - τ (exp (-Ft t₁)) = -dM (∫ s in t₁..t₂, τ (At' s * exp (-Ft s)))`, so the
   cohomology class modulo `range dM` is independent of `t`. -/
theorem quillen_superconnection_transgression {A M : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜]
    {τ : A →L[ℝ] M} {dA : A →ₗ[ℝ] A} {dM : M →L[ℝ] M}
    (hcompat : Superalgebra.IsDiffCompatibleSupertrace 𝒜 τ.toLinearMap dA dM.toLinearMap)
    (hdA_sq : ∀ x : A, dA (dA x) = 0)
    {U : Set ℝ} (hU : IsOpen U) {At At' Ft : ℝ → A}
    (hAt_odd : ∀ s ∈ U, At s ∈ 𝒜 1) (hAt'_odd : ∀ s ∈ U, At' s ∈ 𝒜 1)
    (hFt_eq : ∀ s ∈ U, Ft s = dA (At s) + Superalgebra.superconnectionCurvature (At s))
    (hFt_cont : ContinuousOn Ft U) (hAt'_cont : ContinuousOn At' U)
    (hFt_deriv : ∀ s ∈ U,
      HasDerivAt Ft (Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)) s)
    (hnabla_cont : ContinuousOn
      (fun s ↦ Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)) U) :
    (∀ t ∈ U, dM (τ (NormedSpace.exp (-Ft t))) = 0) ∧
      (∀ t ∈ U, HasDerivAt (fun s ↦ τ (NormedSpace.exp (-Ft s)))
        (-dM (τ (At' t * NormedSpace.exp (-Ft t)))) t) ∧
      (∀ t₁ t₂ : ℝ, uIcc t₁ t₂ ⊆ U →
        τ (NormedSpace.exp (-Ft t₂)) - τ (NormedSpace.exp (-Ft t₁)) =
          -dM (∫ s in t₁..t₂, τ (At' s * NormedSpace.exp (-Ft s)))) ∧
      (∀ t₁ t₂ : ℝ, uIcc t₁ t₂ ⊆ U →
        τ (NormedSpace.exp (-Ft t₂)) - τ (NormedSpace.exp (-Ft t₁)) ∈
          LinearMap.range dM.toLinearMap) := by
  have hBianchi_all : ∀ s ∈ U, Ft s ∈ 𝒜 0 ∧
      Superalgebra.covariantSuperderivation 𝒜 dA (At s) (Ft s) = 0 := fun s hs ↦ by
    rw [hFt_eq s hs]
    exact Superalgebra.covariantSuperderivation_dA_add_curvature_eq_zero
      hcompat.isSuperderivation hdA_sq (hAt_odd s hs)
  have hclosed : ∀ t ∈ U, dM (τ (NormedSpace.exp (-Ft t))) = 0 := fun t ht ↦
    dM_supertrace_exp_neg_eq_zero hcompat (hAt_odd t ht) (hBianchi_all t ht).1
      (hBianchi_all t ht).2
  have hderiv : ∀ t ∈ U, HasDerivAt (fun s ↦ τ (NormedSpace.exp (-Ft s)))
      (-dM (τ (At' t * NormedSpace.exp (-Ft t)))) t := by
    intro t ht
    obtain ⟨ε, hε, hball_U⟩ := Metric.isOpen_iff.mp hU t ht
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hcball_U : Metric.closedBall t δ ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball_U
    have hcomp_K : IsCompact (Metric.closedBall t δ) := isCompact_closedBall t δ
    obtain ⟨R₀, hR₀⟩ := hcomp_K.exists_bound_of_continuousOn (hFt_cont.mono hcball_U)
    obtain ⟨C₀, hC₀⟩ := hcomp_K.exists_bound_of_continuousOn (hnabla_cont.mono hcball_U)
    let R : ℝ := max 0 R₀
    let C : ℝ := max 0 C₀
    have hR_nonneg : 0 ≤ R := le_max_left 0 R₀
    let K₁ : ℝ := max 1 ‖(1 : A)‖
    let g : ℕ → ℝ → M := fun n s ↦ τ ((n !⁻¹ : ℝ) • (-Ft s) ^ n)
    let g' : ℕ → ℝ → M := fun n s ↦ match n with
      | 0 => 0
      | k + 1 => -dM (τ ((k !⁻¹ : ℝ) • (At' s * (-Ft s) ^ k)))
    let u : ℕ → ℝ := fun n ↦ match n with
      | 0 => 0
      | k + 1 => (‖τ‖ * K₁ ^ 2 * C) * (R ^ k / (k ! : ℝ))
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff 1]
      exact (Real.summable_pow_div_factorial R).mul_left (‖τ‖ * K₁ ^ 2 * C)
    have hV_open : IsOpen (Metric.ball t δ) := Metric.isOpen_ball
    have hV_pre : IsPreconnected (Metric.ball t δ) := by
      rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo
    have hg_deriv : ∀ n : ℕ, ∀ s ∈ Metric.ball t δ, HasDerivAt (g n) (g' n s) s := by
      intro n s hsV
      have hsU : s ∈ U := hcball_U (Metric.ball_subset_closedBall hsV)
      cases n with
      | zero =>
        have hconst : g 0 = fun _ ↦ τ ((1 : ℝ) • (1 : A)) := by ext r; simp [g]
        rw [hconst]; exact hasDerivAt_const s (τ ((1 : ℝ) • (1 : A)))
      | succ k =>
        have hneg_deriv : HasDerivAt (fun r ↦ -Ft r)
            (-Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)) s :=
          (hFt_deriv s hsU).neg
        have hpow_d := hasDerivAt_pow_noncomm_curve hneg_deriv (k + 1)
        simp only [Nat.add_sub_cancel] at hpow_d
        have hsmul_d := hpow_d.const_smul (((k + 1)!⁻¹ : ℝ))
        have hτ_d : HasDerivAt (g (k + 1))
            (τ (((k + 1)!⁻¹ : ℝ) • ∑ j ∈ Finset.range (k + 1),
              (-Ft s) ^ j * (-Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)) *
                (-Ft s) ^ (k - j))) s := by
          simpa [g] using (hasDerivAt_const s τ).clm_apply hsmul_d
        have hnegF_mem : -Ft s ∈ 𝒜 0 := neg_mem (hBianchi_all s hsU).1
        have hnegF_bianchi : Superalgebra.covariantSuperderivation 𝒜 dA (At s) (-Ft s) = 0 := by
          rw [map_neg, (hBianchi_all s hsU).2, neg_zero]
        have htrans := Superalgebra.supertrace_sum_covariantSuperderivation_succ_eq hcompat
          (hAt_odd s hsU) hnegF_mem hnegF_bianchi (hAt'_odd s hsU) k
        have hsum_neg : (∑ j ∈ Finset.range (k + 1),
            (-Ft s) ^ j * (-Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)) *
              (-Ft s) ^ (k - j)) =
            -(∑ j ∈ Finset.range (k + 1),
              (-Ft s) ^ j * Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s) *
                (-Ft s) ^ (k - j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_neg, neg_mul]
        have hval : τ (((k + 1)!⁻¹ : ℝ) • ∑ j ∈ Finset.range (k + 1),
            (-Ft s) ^ j * (-Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)) *
              (-Ft s) ^ (k - j)) = g' (k + 1) s := by
          rw [hsum_neg, map_smul, map_neg, smul_neg]
          change -(((k + 1)!⁻¹ : ℝ) • τ.toLinearMap _) = _
          rw [htrans, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          have hfac : ((k + 1)!⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ) = (k !⁻¹ : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hk_ne : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hk_ne, hk1_ne]
          rw [hfac]
          dsimp only [g']
          rw [← map_smul, ← map_smul]; rfl
        rwa [hval] at hτ_d
    have hg'_bound : ∀ n : ℕ, ∀ s ∈ Metric.ball t δ, ‖g' n s‖ ≤ u n := by
      intro n s hsV
      have hsK : s ∈ Metric.closedBall t δ := Metric.ball_subset_closedBall hsV
      have hsU : s ∈ U := hcball_U hsK
      cases n with
      | zero => simp [g', u]
      | succ k =>
        have hF_le : ‖-Ft s‖ ≤ R := by
          rw [norm_neg]; exact (hR₀ s hsK).trans (le_max_right 0 R₀)
        have hnab_le : ‖Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)‖ ≤ C :=
          (hC₀ s hsK).trans (le_max_right 0 C₀)
        have hnegF_mem : -Ft s ∈ 𝒜 0 := neg_mem (hBianchi_all s hsU).1
        have hnegF_bianchi : Superalgebra.covariantSuperderivation 𝒜 dA (At s) (-Ft s) = 0 := by
          rw [map_neg, (hBianchi_all s hsU).2, neg_zero]
        have htrans := Superalgebra.supertrace_sum_covariantSuperderivation_succ_eq hcompat
          (hAt_odd s hsU) hnegF_mem hnegF_bianchi (hAt'_odd s hsU) k
        have heq_g' : g' (k + 1) s = -(((k + 1)!⁻¹ : ℝ) • τ (∑ j ∈ Finset.range (k + 1),
            (-Ft s) ^ j * Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s) *
              (-Ft s) ^ (k - j))) := by
          change _ = -(((k + 1)!⁻¹ : ℝ) • τ.toLinearMap _)
          rw [htrans, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          have hfac : ((k + 1)!⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ) = (k !⁻¹ : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hk_ne : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hk_ne, hk1_ne]
          rw [hfac]
          dsimp only [g']
          rw [← map_smul, ← map_smul]; rfl
        rw [heq_g', norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsum_norm : ‖∑ j ∈ Finset.range (k + 1),
            (-Ft s) ^ j * Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s) *
              (-Ft s) ^ (k - j)‖ ≤ ((k + 1 : ℕ) : ℝ) * (K₁ ^ 2 * C * R ^ k) := by
          calc ‖∑ j ∈ Finset.range (k + 1),
                (-Ft s) ^ j * Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s) *
                  (-Ft s) ^ (k - j)‖
              ≤ ∑ j ∈ Finset.range (k + 1),
                  ‖(-Ft s) ^ j * Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s) *
                    (-Ft s) ^ (k - j)‖ := norm_sum_le _ _
            _ ≤ ∑ _j ∈ Finset.range (k + 1), (K₁ ^ 2 * C * R ^ k) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
                have h1 := norm_pow_le_max_one hR_nonneg hF_le j
                have h2 := norm_pow_le_max_one hR_nonneg hF_le (k - j)
                have hmul1 : ‖(-Ft s) ^ j *
                    Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s) *
                    (-Ft s) ^ (k - j)‖ ≤
                    ‖(-Ft s) ^ j‖ * ‖Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)‖ *
                      ‖(-Ft s) ^ (k - j)‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
                have hmul2 : ‖(-Ft s) ^ j‖ *
                    ‖Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)‖ *
                    ‖(-Ft s) ^ (k - j)‖ ≤ (K₁ * R ^ j) * C * (K₁ * R ^ (k - j)) := by
                  have ha : ‖(-Ft s) ^ j‖ *
                      ‖Superalgebra.covariantSuperderivation 𝒜 dA (At s) (At' s)‖ ≤
                      (K₁ * R ^ j) * C :=
                    mul_le_mul h1 hnab_le (norm_nonneg _)
                      (mul_nonneg (le_trans zero_le_one (le_max_left 1 _)) (pow_nonneg hR_nonneg j))
                  exact mul_le_mul ha h2 (norm_nonneg _) (by positivity)
                have hexp_k : (K₁ * R ^ j) * C * (K₁ * R ^ (k - j)) = K₁ ^ 2 * C * R ^ k := by
                  have hpow : R ^ j * R ^ (k - j) = R ^ k := by
                    rw [← pow_add, Nat.add_sub_of_le hjk]
                  calc (K₁ * R ^ j) * C * (K₁ * R ^ (k - j))
                      = K₁ ^ 2 * C * (R ^ j * R ^ (k - j)) := by ring
                    _ = K₁ ^ 2 * C * R ^ k := by rw [hpow]
                exact hmul1.trans (hmul2.trans_eq hexp_k)
            _ = ((k + 1 : ℕ) : ℝ) * (K₁ ^ 2 * C * R ^ k) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hτ_le := (τ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg τ))
        have hmul_le := mul_le_mul_of_nonneg_left hτ_le (inv_nonneg.mpr (Nat.cast_nonneg (k + 1)!))
        have hrhs : ((k + 1)!⁻¹ : ℝ) * (‖τ‖ * (((k + 1 : ℕ) : ℝ) * (K₁ ^ 2 * C * R ^ k))) =
            u (k + 1) := by
          dsimp only [u]
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hk_ne : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk_ne, hk1_ne]
        exact hmul_le.trans_eq hrhs
    have htV : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
    have hg0_sum : Summable (fun n : ℕ ↦ g n t) :=
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (-Ft t)).mapL τ
    have htsum_d := hasDerivAt_tsum_of_isPreconnected hu_sum hV_open hV_pre hg_deriv hg'_bound
      htV hg0_sum htV
    have hfun_eq : (fun z : ℝ ↦ ∑' n : ℕ, g n z) = fun s : ℝ ↦ τ (NormedSpace.exp (-Ft s)) := by
      ext z
      have hsum_z : Summable (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (-Ft z) ^ n) :=
        NormedSpace.expSeries_summable' (𝕂 := ℝ) (-Ft z)
      rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (-Ft z), τ.map_tsum hsum_z]
    have hg'_sum : Summable (fun n : ℕ ↦ g' n t) :=
      Summable.of_norm_bounded hu_sum fun n ↦ hg'_bound n t htV
    have hval_eq : (∑' n : ℕ, g' n t) = -dM (τ (At' t * NormedSpace.exp (-Ft t))) := by
      rw [hg'_sum.tsum_eq_zero_add]
      have hg'0 : g' 0 t = 0 := rfl
      rw [hg'0, zero_add]
      let L : A →L[ℝ] M := (-dM.comp τ).comp (ContinuousLinearMap.mul ℝ A (At' t))
      have hterm_L : (fun k : ℕ ↦ g' (k + 1) t) = fun k : ℕ ↦ L ((k !⁻¹ : ℝ) • (-Ft t) ^ k) := by
        ext k
        dsimp only [g', L]
        rw [ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_smul_comm]
      have hexp_sum : Summable (fun k : ℕ ↦ (k !⁻¹ : ℝ) • (-Ft t) ^ k) :=
        NormedSpace.expSeries_summable' (𝕂 := ℝ) (-Ft t)
      rw [hterm_L, ← L.map_tsum hexp_sum, ← congrFun (NormedSpace.exp_eq_tsum ℝ) (-Ft t)]
      rfl
    rwa [hfun_eq, hval_eq] at htsum_d
  have hint_eq : ∀ t₁ t₂ : ℝ, uIcc t₁ t₂ ⊆ U →
      τ (NormedSpace.exp (-Ft t₂)) - τ (NormedSpace.exp (-Ft t₁)) =
        -dM (∫ s in t₁..t₂, τ (At' s * NormedSpace.exp (-Ft s))) := by
    intro t₁ t₂ hsub
    have hcont_inner : ContinuousOn (fun s : ℝ ↦ τ (At' s * NormedSpace.exp (-Ft s)))
        (uIcc t₁ t₂) := by
      have hexp_cont : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp (-Ft s)) (uIcc t₁ t₂) :=
        continuous_exp_real.comp_continuousOn (hFt_cont.mono hsub).neg
      exact τ.continuous.comp_continuousOn ((hAt'_cont.mono hsub).mul hexp_cont)
    have hint_inner : IntervalIntegrable (fun s : ℝ ↦ τ (At' s * NormedSpace.exp (-Ft s)))
        volume t₁ t₂ :=
      hcont_inner.intervalIntegrable
    have hint_outer : IntervalIntegrable (fun s : ℝ ↦ -dM (τ (At' s * NormedSpace.exp (-Ft s))))
        volume t₁ t₂ :=
      ((-dM).continuous.comp_continuousOn hcont_inner).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (hsub hs)) hint_outer
    rw [← hftc]
    have hcomm := (-dM).intervalIntegral_comp_comm hint_inner
    simpa only [neg_apply] using hcomm
  refine ⟨hclosed, hderiv, hint_eq, fun t₁ t₂ hsub ↦ ?_⟩
  rw [hint_eq t₁ t₂ hsub]
  exact ⟨-(∫ s in t₁..t₂, τ (At' s * NormedSpace.exp (-Ft s))), by simp⟩

end ExponentialQuillenTransgression

/-! ### 3. Finite-Dimensional Quillen Superconnection Witness and Jumping-Kernel Sharpness -/

section FiniteDimSuperconnectionWitness

/-- Finite-dimensional graded Quillen heat supertrace `Str(e^{-𝔸_t²})` for `𝔸_t = ∇ + √t • V`
decomposed into constant-rank kernel modes `(f_ker_pos, f_ker_neg)` on `ker V^+ ⊕ ker V^-` and
strictly positive `V²` spectral-gap modes `lam_orth` on `(ker V)^⊥` with curvature offsets
`(f_orth_pos, f_orth_neg)`. -/
def finiteDimQuillenSupertrace {ι_kp ι_kn ι_orth : Type*} [Fintype ι_kp] [Fintype ι_kn]
    [Fintype ι_orth] (f_ker_pos : ι_kp → ℝ) (f_ker_neg : ι_kn → ℝ)
    (f_orth_pos f_orth_neg lam_orth : ι_orth → ℝ) (t : ℝ) : ℝ :=
  ((∑ a : ι_kp, Real.exp (-f_ker_pos a)) - ∑ b : ι_kn, Real.exp (-f_ker_neg b)) +
    ((∑ i : ι_orth, Real.exp (-(f_orth_pos i + t * lam_orth i))) -
      ∑ i : ι_orth, Real.exp (-(f_orth_neg i + t * lam_orth i)))

/-- Definitional unfolding of `finiteDimQuillenSupertrace`. -/
theorem finiteDimQuillenSupertrace_def {ι_kp ι_kn ι_orth : Type*} [Fintype ι_kp] [Fintype ι_kn]
    [Fintype ι_orth] (f_ker_pos : ι_kp → ℝ) (f_ker_neg : ι_kn → ℝ)
    (f_orth_pos f_orth_neg lam_orth : ι_orth → ℝ) (t : ℝ) :
    finiteDimQuillenSupertrace f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth t =
      ((∑ a : ι_kp, Real.exp (-f_ker_pos a)) - ∑ b : ι_kn, Real.exp (-f_ker_neg b)) +
        ((∑ i : ι_orth, Real.exp (-(f_orth_pos i + t * lam_orth i))) -
          ∑ i : ι_orth, Real.exp (-(f_orth_neg i + t * lam_orth i))) := by
  rfl

/-- At `t = 0`, `finiteDimQuillenSupertrace` evaluates to the full graded bundle Chern character
`Tr(e^{-F^{E^+}}) - Tr(e^{-F^{E^-}})`. -/
@[simp, grind =]
theorem finiteDimQuillenSupertrace_zero {ι_kp ι_kn ι_orth : Type*} [Fintype ι_kp] [Fintype ι_kn]
    [Fintype ι_orth] (f_ker_pos : ι_kp → ℝ) (f_ker_neg : ι_kn → ℝ)
    (f_orth_pos f_orth_neg lam_orth : ι_orth → ℝ) :
    finiteDimQuillenSupertrace f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth 0 =
      ((∑ a : ι_kp, Real.exp (-f_ker_pos a)) + ∑ i : ι_orth, Real.exp (-f_orth_pos i)) -
        ((∑ b : ι_kn, Real.exp (-f_ker_neg b)) + ∑ i : ι_orth, Real.exp (-f_orth_neg i)) := by
  simp only [finiteDimQuillenSupertrace_def, zero_mul, add_zero]
  ring

private lemma tendsto_sum_univ_zero {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i : ι, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ i : ι, f i t) atTop (𝓝 0) := by
  classical
  suffices ∀ s : Finset ι, Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a).add ih

/-- **General Finite-Dimensional Quillen Concentration Limits (`t → 0⁺` and `t → +∞`)**
(proved under standard Lean axioms): whenever every mode of `V²` on `(ker V)^⊥` is strictly
positive (`0 < lam_orth i`), `finiteDimQuillenSupertrace` converges as `t → 0⁺` to
`Tr(e^{-F^{E^+}}) - Tr(e^{-F^{E^-}})` and concentrates exponentially as `t → +∞` onto the kernel
difference `Tr(e^{-F^{ker V^+}}) - Tr(e^{-F^{ker V^-}})`. -/
theorem tendsto_finite_dim_quillen_supertrace {ι_kp ι_kn ι_orth : Type*} [Fintype ι_kp]
    [Fintype ι_kn] [Fintype ι_orth] (f_ker_pos : ι_kp → ℝ) (f_ker_neg : ι_kn → ℝ)
    (f_orth_pos f_orth_neg lam_orth : ι_orth → ℝ) (hlam : ∀ i : ι_orth, 0 < lam_orth i) :
    Tendsto (finiteDimQuillenSupertrace f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth)
        (𝓝[>] 0)
        (𝓝 (((∑ a : ι_kp, Real.exp (-f_ker_pos a)) + ∑ i : ι_orth, Real.exp (-f_orth_pos i)) -
          ((∑ b : ι_kn, Real.exp (-f_ker_neg b)) + ∑ i : ι_orth, Real.exp (-f_orth_neg i)))) ∧
      Tendsto (finiteDimQuillenSupertrace f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth)
        atTop
        (𝓝 ((∑ a : ι_kp, Real.exp (-f_ker_pos a)) - ∑ b : ι_kn, Real.exp (-f_ker_neg b))) := by
  have hcont : Continuous
      (finiteDimQuillenSupertrace f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth) := by
    unfold finiteDimQuillenSupertrace
    fun_prop
  have ht0 : Tendsto
      (finiteDimQuillenSupertrace f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth) (𝓝[>] 0)
      (𝓝 (((∑ a : ι_kp, Real.exp (-f_ker_pos a)) + ∑ i : ι_orth, Real.exp (-f_orth_pos i)) -
        ((∑ b : ι_kn, Real.exp (-f_ker_neg b)) + ∑ i : ι_orth, Real.exp (-f_orth_neg i)))) := by
    rw [← finiteDimQuillenSupertrace_zero f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdecay : ∀ f : ι_orth → ℝ,
      Tendsto (fun t : ℝ ↦ ∑ i : ι_orth, Real.exp (-(f i + t * lam_orth i))) atTop (𝓝 0) := by
    intro f
    refine tendsto_sum_univ_zero fun i ↦ ?_
    have hlin : Tendsto (fun t : ℝ ↦ t * lam_orth i) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (hlam i) tendsto_id
    have haff : Tendsto (fun t : ℝ ↦ f i + t * lam_orth i) atTop atTop :=
      tendsto_const_nhds.add_atTop hlin
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp haff)
  have hinf : Tendsto
      (finiteDimQuillenSupertrace f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth) atTop
      (𝓝 ((∑ a : ι_kp, Real.exp (-f_ker_pos a)) - ∑ b : ι_kn, Real.exp (-f_ker_neg b))) := by
    let c₀ : ℝ := (∑ a : ι_kp, Real.exp (-f_ker_pos a)) - ∑ b : ι_kn, Real.exp (-f_ker_neg b)
    have hsum := (tendsto_const_nhds (x := c₀)).add ((hdecay f_orth_pos).sub (hdecay f_orth_neg))
    have hfn : finiteDimQuillenSupertrace f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth =
        fun x : ℝ ↦ c₀ + ((∑ i : ι_orth, Real.exp (-(f_orth_pos i + x * lam_orth i))) -
          ∑ i : ι_orth, Real.exp (-(f_orth_neg i + x * lam_orth i))) :=
      funext (finiteDimQuillenSupertrace_def f_ker_pos f_ker_neg f_orth_pos f_orth_neg lam_orth)
    rw [hfn]
    simpa only [sub_zero, add_zero] using hsum
  exact ⟨ht0, hinf⟩

/-- Odd endomorphism `V((x₁, x₂), y) = ((0, y), x₂)` on the `ℤ/2`-graded vector space
`E^+ ⊕ E^- = (ℝ × ℝ) × ℝ`, with `1`-dimensional `ker V^+ = ℝ × {0}` and `0`-dimensional `ker V^-`.
-/
private def witnessRank21OddMap : Module.End ℝ ((ℝ × ℝ) × ℝ) where
  toFun p := ((0, p.2), p.1.2)
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp

/-- Pointwise evaluation of `witnessRank21OddMap`. -/
private theorem witnessRank21OddMap_apply (p : (ℝ × ℝ) × ℝ) :
    witnessRank21OddMap p = ((0, p.2), p.1.2) := by
  rfl

/-- **Non-Degenerate Witness: Finite-Dimensional Quillen Superconnection `𝔸_t = ∇ + √t • V`
Concentrating on `ker V`** (proved under standard Lean axioms):
1. On `E = E^+ ⊕ E^- = (ℝ × ℝ) × ℝ`, `witnessRank21OddMap` is odd of parity `1`, squares to the
   projection `((x₁, x₂), y) ↦ ((0, x₂), y)` onto `(ker V)^⊥` with `Str(V²) = 0` whereas
   `Str(1_E) = 2 - 1 = 1` (`index V^+ = 1`);
2. For any curvature eigenvalues `(f₁, f₂⁺, f₂⁻)`, the graded supertrace converges as `t → 0⁺` to
   `(e^{-f₁} + e^{-f₂⁺}) - e^{-f₂⁻}` and concentrates as `t → +∞` onto `ch(ker V^+) - ch(ker V^-) =
   e^{-f₁}`;
3. On a `0`-dimensional fiber, the Bismut–Freed factor `2πi` satisfies
   `(2πi) * ((i / (2π)) * Ω) = -Ω` (`R^{E^∨} = -R^E`). -/
example (f₁ f₂_pos f₂_neg : ℝ) (Ω : ℂ) :
    witnessRank21OddMap ∈ TauCeti.LinearMap.homogeneousSubmodule (R := ℝ) (S := ℝ)
        (Superalgebra.prodGrading ℝ (ℝ × ℝ) ℝ) (Superalgebra.prodGrading ℝ (ℝ × ℝ) ℝ) 1 ∧
      PaperLib.Superalgebra.supertrace (Superalgebra.prodGrading ℝ (ℝ × ℝ) ℝ) 1 = 1 ∧
      PaperLib.Superalgebra.supertrace (Superalgebra.prodGrading ℝ (ℝ × ℝ) ℝ)
        (witnessRank21OddMap ^ 2) = 0 ∧
      Tendsto (finiteDimQuillenSupertrace (fun _ : Unit ↦ f₁) (fun e : Empty ↦ e.elim)
          (fun _ : Unit ↦ f₂_pos) (fun _ : Unit ↦ f₂_neg) (fun _ : Unit ↦ 1))
        (𝓝[>] 0) (𝓝 ((Real.exp (-f₁) + Real.exp (-f₂_pos)) - Real.exp (-f₂_neg))) ∧
      Tendsto (finiteDimQuillenSupertrace (fun _ : Unit ↦ f₁) (fun e : Empty ↦ e.elim)
          (fun _ : Unit ↦ f₂_pos) (fun _ : Unit ↦ f₂_neg) (fun _ : Unit ↦ 1))
        atTop (𝓝 (Real.exp (-f₁))) ∧
      (2 * (Real.pi : ℂ) * Complex.I) * ((Complex.I / (2 * (Real.pi : ℂ))) * Ω) = -Ω := by
  have hodd : witnessRank21OddMap ∈ TauCeti.LinearMap.homogeneousSubmodule (R := ℝ) (S := ℝ)
      (Superalgebra.prodGrading ℝ (ℝ × ℝ) ℝ) (Superalgebra.prodGrading ℝ (ℝ × ℝ) ℝ) 1 := by
    refine TauCeti.LinearMap.mem_homogeneousSubmodule.mpr
      (TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_)
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [zero_add, Superalgebra.mem_prodGrading_one_iff, witnessRank21OddMap_apply,
        (Superalgebra.mem_prodGrading_zero_iff ℝ (ℝ × ℝ) ℝ).mp hx]
      rfl
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, Superalgebra.mem_prodGrading_zero_iff,
        witnessRank21OddMap_apply]
      have hx1 : x.1 = 0 := (Superalgebra.mem_prodGrading_one_iff ℝ (ℝ × ℝ) ℝ).mp hx
      simp [hx1]
  have hstr_one :
      PaperLib.Superalgebra.supertrace (Superalgebra.prodGrading ℝ (ℝ × ℝ) ℝ) 1 = 1 := by
    rw [Module.End.one_eq_id, PaperLib.Superalgebra.supertrace_id,
      PaperLib.Superalgebra.superdim_prodGrading, Module.finrank_prod, Module.finrank_self]
    norm_num
  have hstr_sq : PaperLib.Superalgebra.supertrace (Superalgebra.prodGrading ℝ (ℝ × ℝ) ℝ)
      (witnessRank21OddMap ^ 2) = 0 := by
    have hτ := (Superalgebra.isSupertraceMap_supertrace
      (Superalgebra.prodGrading ℝ (ℝ × ℝ) ℝ)).map_mul_of_mem hodd hodd
    rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, ← sq] at hτ
    linarith
  have hlim := tendsto_finite_dim_quillen_supertrace (fun _ : Unit ↦ f₁) (fun e : Empty ↦ e.elim)
    (fun _ : Unit ↦ f₂_pos) (fun _ : Unit ↦ f₂_neg) (fun _ : Unit ↦ 1) (fun _ ↦ zero_lt_one)
  simp only [Fintype.univ_punit, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty,
    zero_add, sub_zero] at hlim
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hbf_sign : (2 * (Real.pi : ℂ) * Complex.I) *
      ((Complex.I / (2 * (Real.pi : ℂ))) * Ω) = -Ω := by
    field_simp [hpi_ne]
    linear_combination Ω * Complex.I_sq
  exact ⟨hodd, hstr_one, hstr_sq, hlim.1, hlim.2, hbf_sign⟩

/-- **Hypothesis-Sharpness Counterexample (Jumping-Kernel Discontinuity at `t → +∞`)**
(proved under standard Lean axioms): along the `1`-parameter endomorphism family `V_b = b • id`
(`b ∈ ℝ`) whose kernel dimension jumps at `b = 0`, `lim_{t → +∞} exp(-t b²) = 0` for every
`b ≠ 0`, whereas `lim_{t → +∞} exp(-t * 0²) = 1 ≠ 0`, demonstrating that smooth `t → +∞`
concentration onto `ker V` fails without the constant-rank kernel hypothesis. -/
theorem quillen_superconnection_jumping_kernel_sharpness :
    (∀ b : ℝ, b ≠ 0 → Tendsto (fun t : ℝ ↦ Real.exp (-t * b ^ 2)) atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (-t * (0 : ℝ) ^ 2)) atTop (𝓝 1) := by
  refine ⟨fun b hb ↦ ?_, by simp⟩
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hlin : Tendsto (fun t : ℝ ↦ t * b ^ 2) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hb2 tendsto_id
  have hneg : Tendsto (fun t : ℝ ↦ -t * b ^ 2) atTop atBot := by
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hlin
  exact Real.tendsto_exp_atBot.comp hneg

end FiniteDimSuperconnectionWitness

end PaperLib.Geometry.IndexTheory
