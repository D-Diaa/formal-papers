module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HermiteTaylorApprox

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourth-Order Broken-Hessian Symmetric and Nonsymmetric Interior Penalty DG

This module develops the fourth-order broken-Hessian interior penalty discontinuous Galerkin (IPDG)
method on arbitrary 1D strict interval subdivisions `x : Fin (N + 1) → ℝ` (`a = x_0 < … < x_N = b`)
for the clamped fourth-order boundary-value problem
`u'''' = f` in `(a, b)`, `u(a) = u'(a) = u(b) = u'(b) = 0`:

1. **Mesh-step quantities, DG energy norm `‖·‖_{DG}`, and IPDG bilinear form `B_h^ε`**:
   defining local element lengths `cellWidth hx i = x_{i+1} - x_i`, local interface length scale
   `nodeLengthScale hx n`, maximum mesh size `meshSize hx`, mesh quasi-uniformity ratio, the
   fourth-order broken-Hessian DG energy norm `dgBiharmonicNormSq hx σ₀ σ₁ v` combining cellwise
   `L²` second derivatives with `h_n^{-3} [v(x_n)]² + h_n^{-1} [v'(x_n)]²` jump penalties across all
   mesh nodes `x_0, …, x_N`, and the unified bilinear form `biharmonicIPBilinear hx ε σ₀ σ₁`
   parameterized by symmetry sign `ε ∈ ℝ` (`ε = -1` SIPG, `ε = 1` NIPG, `ε = 0` IIPG).
2. **Exact fourth-order consistency and Galerkin orthogonality**:
   proving via `sum_cell_fourthDeriv_mul_eq_bilinear_ibp` and vanishing interior jumps
   `nodeJump_brokenHsOfGlobal_interior_eq_zero` that every global solution `u ∈ IntervalHs a b s`
   (`s ≥ 4`) with clamped boundary traces `u(a) = u'(a) = u(b) = u'(b) = 0` satisfies
   `biharmonicIPBilinear hx ε σ₀ σ₁ (brokenHsOfGlobal hx u) v = ∑_i ∫_{I_i} u^{(4)} v` for all
   `v ∈ BrokenHs hx s`.
3. **Discrete coercivity on `BrokenHsPolySpace hx s k`**:
   * unconditional coercivity `biharmonicIPBilinear hx 1 σ₀ σ₁ v v = dgBiharmonicNormSq hx σ₀ σ₁ v`
     for NIPG (`ε = 1`) whenever `σ₀, σ₁ > 0`,
   * coercivity `biharmonicIPBilinear hx ε σ₀ σ₁ v v ≥ (1 / 2) * dgBiharmonicNormSq hx σ₀ σ₁ v`
     for general `ε` (including SIPG `ε = -1`) above an explicit inverse-trace threshold
     `σ₀ ≥ σ₀^*(k, ε)`, `σ₁ ≥ σ₁^*(k, ε)`, together with discrete well-posedness (existence and
     uniqueness of `u_h ∈ BrokenHsPolySpace hx s k`) and a sharp 1-cell cubic counterexample showing
     SIPG loses coercivity when `(σ₀, σ₁)` is too small.

## Main declarations

* `cellWidth`, `nodeLengthScale`, `meshSize`, `dgBiharmonicNormSq`, `dgBiharmonicNorm`
* `biharmonicIPBilinear`
* `biharmonicIPBilinear_consistency`, `biharmonicIPBilinear_galerkin_orthogonality`
* `biharmonicIPBilinear_nipg_coercive`, `exists_biharmonicIPBilinear_coercive`,
  `existsUnique_discrete_biharmonicIP`, `sipg_not_coercive_small_penalty`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Polynomial

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Mesh Length Scales, Broken-Hessian DG Energy Norm, and IPDG Bilinear Form -/

/-- Width `h_i = x_{i+1} - x_i > 0` of the `i`-th mesh cell `I_i = (x_i, x_{i+1})`. -/
@[expose] def cellWidth {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (_hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) : ℝ :=
  x i.succ - x i.castSucc

/-- Definitional formula for `cellWidth`. -/
theorem cellWidth_def {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) :
    cellWidth hx i = x i.succ - x i.castSucc := rfl

/-- Strict positivity of `cellWidth hx i`. -/
theorem cellWidth_pos {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) :
    0 < cellWidth hx i :=
  sub_pos.mpr (hx.apply_castSucc_lt_succ i)

/-- Local mesh length scale `h_n > 0` at node `x_n` (`n : Fin (N + 1)`, `N ≥ 1`): equals `h_0` at
`x_0`, `min(h_{n-1}, h_n)` at interior nodes `1 ≤ n < N`, and `h_{N-1}` at `x_N`. -/
@[expose] def nodeLengthScale {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (n : Fin (N + 1)) : ℝ :=
  if hn0 : n.1 = 0 then cellWidth hx ⟨0, NeZero.pos N⟩
  else if hnN : n.1 < N then
    min (cellWidth hx ⟨n.1 - 1, by omega⟩) (cellWidth hx ⟨n.1, hnN⟩)
  else cellWidth hx ⟨N - 1, by have := NeZero.pos N; omega⟩

/-- Definitional formula for `nodeLengthScale`. -/
theorem nodeLengthScale_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (n : Fin (N + 1)) :
    nodeLengthScale hx n =
      if hn0 : n.1 = 0 then cellWidth hx ⟨0, NeZero.pos N⟩
      else if hnN : n.1 < N then
        min (cellWidth hx ⟨n.1 - 1, by omega⟩) (cellWidth hx ⟨n.1, hnN⟩)
      else cellWidth hx ⟨N - 1, by have := NeZero.pos N; omega⟩ := rfl

/-- Strict positivity of `nodeLengthScale hx n`. -/
theorem nodeLengthScale_pos {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (n : Fin (N + 1)) :
    0 < nodeLengthScale hx n := by
  rw [nodeLengthScale_def]
  split_ifs
  · exact cellWidth_pos hx _
  · exact lt_min (cellWidth_pos hx _) (cellWidth_pos hx _)
  · exact cellWidth_pos hx _

/-- Maximum cell width `h = max_{0 ≤ i < N} h_i > 0` of a nonempty 1D mesh (`N ≥ 1`). -/
@[expose] def meshSize {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) : ℝ :=
  Finset.univ.sup' ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩ (cellWidth hx)

/-- Definitional formula for `meshSize`. -/
theorem meshSize_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) :
    meshSize hx = Finset.univ.sup' ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩ (cellWidth hx) := rfl

/-- Every cell width is bounded above by `meshSize hx`. -/
theorem cellWidth_le_meshSize {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) :
    cellWidth hx i ≤ meshSize hx :=
  Finset.le_sup' (cellWidth hx) (Finset.mem_univ i)

/-- Strict positivity of `meshSize hx`. -/
theorem meshSize_pos {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) :
    0 < meshSize hx :=
  (cellWidth_pos hx ⟨0, NeZero.pos N⟩).trans_le (cellWidth_le_meshSize hx _)

/-- Squared fourth-order broken-Hessian DG energy norm
`‖v‖_{DG}² = ∑_i ∫_{I_i} (v'')² + ∑_n (σ₀ h_n^{-3} [v(x_n)]² + σ₁ h_n^{-1} [v'(x_n)]²)`. -/
@[expose] noncomputable def dgBiharmonicNormSq {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (σ₀ σ₁ : ℝ) {s : ℝ} (v : BrokenHs hx s) : ℝ :=
  (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2) +
  ∑ n : Fin (N + 1),
    (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v) ^ 2 +
      σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v) ^ 2)

/-- Definitional formula for `dgBiharmonicNormSq`. -/
theorem dgBiharmonicNormSq_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (σ₀ σ₁ : ℝ) {s : ℝ} (v : BrokenHs hx s) :
    dgBiharmonicNormSq hx σ₀ σ₁ v =
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2) +
      ∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v) ^ 2 +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v) ^ 2) := rfl

/-- Nonnegativity of `dgBiharmonicNormSq` for nonnegative penalty parameters `σ₀, σ₁ ≥ 0`. -/
theorem dgBiharmonicNormSq_nonneg {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {σ₀ σ₁ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁)
    {s : ℝ} (v : BrokenHs hx s) :
    0 ≤ dgBiharmonicNormSq hx σ₀ σ₁ v := by
  rw [dgBiharmonicNormSq_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun n _ ↦ ?_)
  have hpos := nodeLengthScale_pos hx n
  positivity

/-- Fourth-order broken-Hessian DG energy norm `‖v‖_{DG} = √(dgBiharmonicNormSq hx σ₀ σ₁ v)`. -/
@[expose] noncomputable def dgBiharmonicNorm {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (σ₀ σ₁ : ℝ) {s : ℝ} (v : BrokenHs hx s) : ℝ :=
  Real.sqrt (dgBiharmonicNormSq hx σ₀ σ₁ v)

/-- Definitional formula for `dgBiharmonicNorm`. -/
theorem dgBiharmonicNorm_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (σ₀ σ₁ : ℝ) {s : ℝ} (v : BrokenHs hx s) :
    dgBiharmonicNorm hx σ₀ σ₁ v = Real.sqrt (dgBiharmonicNormSq hx σ₀ σ₁ v) := rfl

/-- Volume Hessian bilinear form `∑_i ∫_{I_i} w'' v''` on `BrokenHs hx s`. -/
noncomputable def brokenHessianVolumeBilinear {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} :
    BrokenHs hx s →ₗ[ℝ] BrokenHs hx s →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun w v ↦ ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t)
    (fun w₁ w₂ v ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      set d₁ := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w₁).1
      set d₂ := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w₂).1
      set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1
      have hae : (fun t ↦
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i (w₁ + w₂)).1 t *
            dv t) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
          fun t ↦ d₁ t * dv t + d₂ t * dv t := by
        rw [map_add, Submodule.coe_add, map_add]
        filter_upwards [Lp.coeFn_add d₁ d₂] with t ht
        change (d₁ + d₂ : Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) t * dv t =
          d₁ t * dv t + d₂ t * dv t
        rw [ht, Pi.add_apply, add_mul]
      rw [integral_congr_ae hae]
      exact integral_add ((Lp.memLp d₁).integrable_mul (Lp.memLp dv))
        ((Lp.memLp d₂).integrable_mul (Lp.memLp dv)))
    (fun c w v ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1
      set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1
      have hae : (fun t ↦
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i (c • w)).1 t *
            dv t) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
          fun t ↦ c * (dw t * dv t) := by
        rw [map_smul, Submodule.coe_smul, map_smul]
        filter_upwards [Lp.coeFn_smul c dw] with t ht
        change (c • dw : Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) t * dv t =
          c * (dw t * dv t)
        rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_congr_ae hae, integral_const_mul])
    (fun w v₁ v₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1
      set d₁ := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v₁).1
      set d₂ := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v₂).1
      have hae : (fun t ↦
          dw t * wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
            (brokenCell hx i (v₁ + v₂)).1 t) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
          fun t ↦ dw t * d₁ t + dw t * d₂ t := by
        rw [map_add, Submodule.coe_add, map_add]
        filter_upwards [Lp.coeFn_add d₁ d₂] with t ht
        change dw t * (d₁ + d₂ : Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) t =
          dw t * d₁ t + dw t * d₂ t
        rw [ht, Pi.add_apply, mul_add]
      rw [integral_congr_ae hae]
      exact integral_add ((Lp.memLp dw).integrable_mul (Lp.memLp d₁))
        ((Lp.memLp dw).integrable_mul (Lp.memLp d₂)))
    (fun c w v ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1
      set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1
      have hae : (fun t ↦
          dw t * wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
            (brokenCell hx i (c • v)).1 t) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
          fun t ↦ c * (dw t * dv t) := by
        rw [map_smul, Submodule.coe_smul, map_smul]
        filter_upwards [Lp.coeFn_smul c dv] with t ht
        change dw t * (c • dv : Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) t =
          c * (dw t * dv t)
        rw [ht, Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul])

/-- Interface bilinear pairing `∑_n ℓ₁_n(w) ℓ₂_n(v)` induced by two nodewise linear functionals. -/
private noncomputable def nodeRankOneBilinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {M : ℕ} (L₁ L₂ : Fin M → V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  ∑ n : Fin M, LinearMap.compl₂ (LinearMap.mul ℝ ℝ ∘ₗ L₁ n) (L₂ n)

@[simp] private lemma nodeRankOneBilinear_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    {M : ℕ} (L₁ L₂ : Fin M → V →ₗ[ℝ] ℝ) (w v : V) :
    nodeRankOneBilinear L₁ L₂ w v = ∑ n : Fin M, L₁ n w * L₂ n v := by
  simp [nodeRankOneBilinear]

/-- Fourth-order broken-Hessian interior penalty bilinear form `B_h^ε(w, v)` on `BrokenHs hx s`
with symmetry parameter `ε ∈ ℝ` (`ε = -1` SIPG, `ε = 1` NIPG, `ε = 0` IIPG) and penalty parameters
`(σ₀, σ₁)`:
`B_h^ε(w, v) = ∑_i ∫_{I_i} w'' v'' + ∑_n ({w'''}[v] - ε {v'''}[w])`
`  - ∑_n ({w''}[v'] - ε {v''}[w']) + ∑_n (σ₀ h_n^{-3} [w][v] + σ₁ h_n^{-1} [w'][v'])`. -/
noncomputable def biharmonicIPBilinear {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (ε σ₀ σ₁ : ℝ) {s : ℝ} :
    BrokenHs hx s →ₗ[ℝ] BrokenHs hx s →ₗ[ℝ] ℝ :=
  brokenHessianVolumeBilinear hx +
    (nodeRankOneBilinear (nodeAvg hx 3) (nodeJump hx 0) -
      ε • (nodeRankOneBilinear (nodeAvg hx 3) (nodeJump hx 0)).flip) -
    (nodeRankOneBilinear (nodeAvg hx 2) (nodeJump hx 1) -
      ε • (nodeRankOneBilinear (nodeAvg hx 2) (nodeJump hx 1)).flip) +
    nodeRankOneBilinear (fun n ↦ (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3) • nodeJump hx 0 n)
      (nodeJump hx 0) +
    nodeRankOneBilinear (fun n ↦ (σ₁ * (nodeLengthScale hx n)⁻¹) • nodeJump hx 1 n)
      (nodeJump hx 1)

/-- Explicit formula for `biharmonicIPBilinear hx ε σ₀ σ₁ w v`. -/
theorem biharmonicIPBilinear_apply {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (ε σ₀ σ₁ : ℝ) {s : ℝ}
    (w v : BrokenHs hx s) :
    biharmonicIPBilinear hx ε σ₀ σ₁ w v =
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) +
      (∑ n : Fin (N + 1),
        (nodeAvg hx 3 n w * nodeJump hx 0 n v - ε * (nodeAvg hx 3 n v * nodeJump hx 0 n w))) -
      (∑ n : Fin (N + 1),
        (nodeAvg hx 2 n w * nodeJump hx 1 n v - ε * (nodeAvg hx 2 n v * nodeJump hx 1 n w))) +
      (∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w * nodeJump hx 0 n v) +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w * nodeJump hx 1 n v))) := by
  have hvol : brokenHessianVolumeBilinear hx w v =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t := rfl
  rw [biharmonicIPBilinear]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.flip_apply,
    hvol, nodeRankOneBilinear_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hs1 : (∑ n : Fin (N + 1),
      (nodeAvg hx 3 n w * nodeJump hx 0 n v - ε * (nodeAvg hx 3 n v * nodeJump hx 0 n w))) =
      (∑ n : Fin (N + 1), nodeAvg hx 3 n w * nodeJump hx 0 n v) -
        ∑ n : Fin (N + 1), ε * (nodeAvg hx 3 n v * nodeJump hx 0 n w) :=
    Finset.sum_sub_distrib _ _
  have hs2 : (∑ n : Fin (N + 1),
      (nodeAvg hx 2 n w * nodeJump hx 1 n v - ε * (nodeAvg hx 2 n v * nodeJump hx 1 n w))) =
      (∑ n : Fin (N + 1), nodeAvg hx 2 n w * nodeJump hx 1 n v) -
        ∑ n : Fin (N + 1), ε * (nodeAvg hx 2 n v * nodeJump hx 1 n w) :=
    Finset.sum_sub_distrib _ _
  have hs3 : (∑ n : Fin (N + 1),
      (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w * nodeJump hx 0 n v) +
        σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w * nodeJump hx 1 n v))) =
      (∑ n : Fin (N + 1), σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * nodeJump hx 0 n w *
          nodeJump hx 0 n v) +
        ∑ n : Fin (N + 1), σ₁ * (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n w *
          nodeJump hx 1 n v := by
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)
      (Finset.sum_congr rfl fun _ _ ↦ ?_) <;> ring
  rw [hs1, hs2, hs3]
  ring

/-- Symmetry of the SIPG bilinear form (`ε = -1`):
`biharmonicIPBilinear hx (-1) σ₀ σ₁ w v = biharmonicIPBilinear hx (-1) σ₀ σ₁ v w`. -/
theorem biharmonicIPBilinear_sipg_symm {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (σ₀ σ₁ : ℝ) {s : ℝ}
    (w v : BrokenHs hx s) :
    biharmonicIPBilinear hx (-1) σ₀ σ₁ w v = biharmonicIPBilinear hx (-1) σ₀ σ₁ v w := by
  rw [biharmonicIPBilinear_apply, biharmonicIPBilinear_apply]
  have hvol : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t :=
    Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hs1 : (∑ n : Fin (N + 1),
      (nodeAvg hx 3 n w * nodeJump hx 0 n v - (-1) * (nodeAvg hx 3 n v * nodeJump hx 0 n w))) =
      ∑ n : Fin (N + 1),
        (nodeAvg hx 3 n v * nodeJump hx 0 n w - (-1) * (nodeAvg hx 3 n w * nodeJump hx 0 n v)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ n : Fin (N + 1),
      (nodeAvg hx 2 n w * nodeJump hx 1 n v - (-1) * (nodeAvg hx 2 n v * nodeJump hx 1 n w))) =
      ∑ n : Fin (N + 1),
        (nodeAvg hx 2 n v * nodeJump hx 1 n w - (-1) * (nodeAvg hx 2 n w * nodeJump hx 1 n v)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs3 : (∑ n : Fin (N + 1),
      (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w * nodeJump hx 0 n v) +
        σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w * nodeJump hx 1 n v))) =
      ∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v * nodeJump hx 0 n w) +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v * nodeJump hx 1 n w)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hvol, hs1, hs2, hs3]

/-! ### 2. Exact Fourth-Order Consistency and Galerkin Orthogonality -/

/-- All nodewise jumps `[u(x_n)]` and `[u'(x_n)]` (`n = 0, …, N`) vanish for a global `H^s(a, b)`
function (`s ≥ 4`) satisfying homogeneous clamped boundary conditions
`u(a) = u'(a) = u(b) = u'(b) = 0`. -/
theorem nodeJump_brokenHsOfGlobal_clamped_eq_zero {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    (u : IntervalHs a b s)
    (hua0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hua1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0) :
    (∀ n : Fin (N + 1), nodeJump hx 0 n (brokenHsOfGlobal hx s u) = 0) ∧
    (∀ n : Fin (N + 1), nodeJump hx 1 n (brokenHsOfGlobal hx s u) = 0) := by
  have hs0 : 0 ≤ s := by linarith
  have hab : a < b := hx.lt_of_pos (NeZero.pos N)
  have hjump : ∀ (j : ℕ) (_ : (j : ℝ) + 1 / 2 < s)
      (_ : intervalHsTrace hab j u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0)
      (_ : intervalHsTrace hab j u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0)
      (n : Fin (N + 1)),
      nodeJump hx j n (brokenHsOfGlobal hx s u) = 0 := by
    intro j hj ha0 hb0 n
    by_cases hn0 : n.1 = 0
    · have hnz : n = 0 := Fin.ext hn0
      subst hnz
      let i0 : Fin N := ⟨0, NeZero.pos N⟩
      rw [nodeJump_zero_node]
      have h0 : brokenTraceRight hx j 0 (NeZero.pos N) (brokenHsOfGlobal hx s u) = 0 := by
        rw [brokenTraceRight_apply (hx := hx) (j := j) (n := 0) (hn := NeZero.pos N),
          brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal]
        have hi0_eq : (⟨(0 : Fin (N + 1)).1, NeZero.pos N⟩ : Fin N) = i0 := Fin.ext rfl
        have hmem_l : a ≤ x i0.castSucc := (hx.isIntervalSubdivision.mem_Icc i0.castSucc).1
        have hmem_r : x i0.succ ≤ b := (hx.isIntervalSubdivision.mem_Icc i0.succ).2
        rw [hi0_eq, intervalHsTrace_intervalHsRestrict hmem_l
            (hx.apply_castSucc_lt_succ i0) hmem_r hs0 hj]
        have hcast0 : i0.castSucc = 0 := Fin.ext rfl
        have hpt : (⟨x i0.castSucc,
            (hx.isIntervalSubdivision.mem_Icc i0.castSucc).1.trans
              (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i0).le).1,
            (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i0).le).2.trans
              (hx.isIntervalSubdivision.mem_Icc i0.succ).2⟩ : Icc a b) =
            ⟨a, left_mem_Icc.mpr hab.le⟩ :=
          Subtype.ext (by simpa [hcast0] using hx.isIntervalSubdivision.apply_zero)
        have ha0' : (intervalHsTrace hab j u)
            ⟨x i0.castSucc,
              (hx.isIntervalSubdivision.mem_Icc i0.castSucc).1.trans
                (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i0).le).1,
              (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i0).le).2.trans
                (hx.isIntervalSubdivision.mem_Icc i0.succ).2⟩ = 0 := by
          rw [hpt]; exact ha0
        exact ha0'
      rw [h0, neg_zero]
    · by_cases hnN : n.1 < N
      · exact nodeJump_brokenHsOfGlobal_interior_eq_zero hx hs0 hj u n (Nat.pos_of_ne_zero hn0) hnN
      · have hn_last : n = Fin.last N := Fin.ext (by have := n.2; simp only [Fin.val_last]; omega)
        subst hn_last
        let iL : Fin N := ⟨N - 1, by have := NeZero.pos N; omega⟩
        rw [nodeJump_last_node, brokenTraceLeft_apply]
        change brokenCellTrace hx j iL (brokenHsOfGlobal hx s u)
          ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩ = 0
        rw [brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
          intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc iL.castSucc).1
            (hx.apply_castSucc_lt_succ iL) (hx.isIntervalSubdivision.mem_Icc iL.succ).2 hs0 hj]
        have hsucc_last : iL.succ = Fin.last N := by
          ext; dsimp [iL]; have := NeZero.pos N; omega
        have hpt : (⟨x iL.succ,
            (hx.isIntervalSubdivision.mem_Icc iL.castSucc).1.trans
              (right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le).1,
            (right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le).2.trans
              (hx.isIntervalSubdivision.mem_Icc iL.succ).2⟩ : Icc a b) =
            ⟨b, right_mem_Icc.mpr hab.le⟩ :=
          Subtype.ext (by simpa [hsucc_last] using hx.isIntervalSubdivision.apply_last)
        rw [hpt]; exact hb0
  exact ⟨hjump 0 (by norm_num; linarith) hua0 hub0,
    hjump 1 (by norm_num; linarith) hua1 hub1⟩

/-- **Exact fourth-order IPDG consistency**: for any global `u ∈ IntervalHs a b s` (`s ≥ 4`)
satisfying homogeneous clamped boundary conditions `u(a) = u'(a) = u(b) = u'(b) = 0`, and any
test function `v ∈ BrokenHs hx s`,
`biharmonicIPBilinear hx ε σ₀ σ₁ (brokenHsOfGlobal hx s u) v`
`  = ∑_i ∫_{I_i} (u^{(4)}|_{I_i}) v = ∫_{a}^{b} u^{(4)} v`. -/
theorem biharmonicIPBilinear_consistency {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (ε σ₀ σ₁ : ℝ) {s : ℝ} (hs : 4 ≤ s)
    (u : IntervalHs a b s)
    (hua0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hua1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (v : BrokenHs hx s) :
    biharmonicIPBilinear hx ε σ₀ σ₁ (brokenHsOfGlobal hx s u) v =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4
          (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t * v.1 t := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨hj0, hj1⟩ := nodeJump_brokenHsOfGlobal_clamped_eq_zero hx hs u hua0 hub0 hua1 hub1
  have hibp := sum_cell_fourthDeriv_mul_eq_bilinear_ibp hx hs (brokenHsOfGlobal hx s u) v
  have hv_cell : ∀ i : Fin N,
      ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4
          (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 t =
      ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4
          (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t * v.1 t := fun i ↦ by
    refine integral_congr_ae ?_
    rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]
    filter_upwards [brokenCell_value_ae_eq hx i v] with t ht
    rw [ht]
  simp_rw [hv_cell] at hibp
  rw [hibp, biharmonicIPBilinear_apply]
  have hj2_int : ∀ (n : Fin (N + 1)), 0 < n.1 → n.1 < N →
      nodeJump hx 2 n (brokenHsOfGlobal hx s u) = 0 := fun n hn0 hnN ↦
    nodeJump_brokenHsOfGlobal_interior_eq_zero hx hs0 (by norm_num; linarith) u n hn0 hnN
  have hj3_int : ∀ (n : Fin (N + 1)), 0 < n.1 → n.1 < N →
      nodeJump hx 3 n (brokenHsOfGlobal hx s u) = 0 := fun n hn0 hnN ↦
    nodeJump_brokenHsOfGlobal_interior_eq_zero hx hs0 (by norm_num; linarith) u n hn0 hnN
  have hsum2_zero : (∑ n : Fin (N + 1),
      (if _ : n.1 = 0 ∨ ¬n.1 < N then (0 : ℝ)
       else nodeAvg hx 0 n v * nodeJump hx 3 n (brokenHsOfGlobal hx s u))) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h
      rw [hj3_int n (Nat.pos_of_ne_zero h.1) h.2, mul_zero]
  have hsum4_zero : (∑ n : Fin (N + 1),
      (if _ : n.1 = 0 ∨ ¬n.1 < N then (0 : ℝ)
       else nodeAvg hx 1 n v * nodeJump hx 2 n (brokenHsOfGlobal hx s u))) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h
      rw [hj2_int n (Nat.pos_of_ne_zero h.1) h.2, mul_zero]
  have h2eq : (∑ n : Fin (N + 1), (nodeAvg hx 3 n (brokenHsOfGlobal hx s u) * nodeJump hx 0 n v +
      if h : n.1 = 0 ∨ ¬n.1 < N then (0 : ℝ)
      else nodeAvg hx 0 n v * nodeJump hx 3 n (brokenHsOfGlobal hx s u))) =
      (∑ n : Fin (N + 1), nodeAvg hx 3 n (brokenHsOfGlobal hx s u) * nodeJump hx 0 n v) +
      (∑ n : Fin (N + 1), if h : n.1 = 0 ∨ ¬n.1 < N then (0 : ℝ)
      else nodeAvg hx 0 n v * nodeJump hx 3 n (brokenHsOfGlobal hx s u)) :=
    Finset.sum_add_distrib
  have h4eq : (∑ n : Fin (N + 1), (nodeAvg hx 2 n (brokenHsOfGlobal hx s u) * nodeJump hx 1 n v +
      if h : n.1 = 0 ∨ ¬n.1 < N then (0 : ℝ)
      else nodeAvg hx 1 n v * nodeJump hx 2 n (brokenHsOfGlobal hx s u))) =
      (∑ n : Fin (N + 1), nodeAvg hx 2 n (brokenHsOfGlobal hx s u) * nodeJump hx 1 n v) +
      (∑ n : Fin (N + 1), if h : n.1 = 0 ∨ ¬n.1 < N then (0 : ℝ)
      else nodeAvg hx 1 n v * nodeJump hx 2 n (brokenHsOfGlobal hx s u)) :=
    Finset.sum_add_distrib
  rw [h2eq, h4eq, hsum2_zero, hsum4_zero, add_zero, add_zero]
  simp only [hj0, hj1, mul_zero, zero_mul, sub_zero, add_zero, Finset.sum_const_zero]

/-- **Galerkin orthogonality**: if `u ∈ IntervalHs a b s` (`s ≥ 4`) satisfies homogeneous clamped
boundary conditions and `u_h ∈ BrokenHsPolySpace hx s k` satisfies the discrete variational problem
`∀ v_h ∈ BrokenHsPolySpace hx s k, B_h^ε(u_h, v_h) = ∑_i ∫_{I_i} (u^{(4)}|_{I_i}) v_h`, then
`B_h^ε(brokenHsOfGlobal hx s u - u_h, v_h) = 0` for all `v_h ∈ BrokenHsPolySpace hx s k`. -/
theorem biharmonicIPBilinear_galerkin_orthogonality {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (ε σ₀ σ₁ : ℝ)
    {s : ℝ} (hs : 4 ≤ s) {k : ℕ} (u : IntervalHs a b s)
    (hua0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hua1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (u_h : BrokenHsPolySpace hx s k)
    (huh : ∀ v_h : BrokenHsPolySpace hx s k,
      biharmonicIPBilinear hx ε σ₀ σ₁ u_h.1 v_h.1 =
        ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4
            (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t * v_h.1.1 t)
    (v_h : BrokenHsPolySpace hx s k) :
    biharmonicIPBilinear hx ε σ₀ σ₁ (brokenHsOfGlobal hx s u - u_h.1) v_h.1 = 0 := by
  rw [map_sub, LinearMap.sub_apply,
    biharmonicIPBilinear_consistency hx ε σ₀ σ₁ hs u hua0 hub0 hua1 hub1 v_h.1, huh v_h, sub_self]

/-! ### 3. Discrete Coercivity, Well-Posedness, and SIPG Penalty Sharpness -/

/-- **Unconditional NIPG coercivity (`ε = 1`)**: for every `v ∈ BrokenHs hx s` (even without
polynomial inverse inequalities!), the antisymmetric flux pairings cancel identically on the
diagonal:
`biharmonicIPBilinear hx 1 σ₀ σ₁ v v = dgBiharmonicNormSq hx σ₀ σ₁ v`. -/
theorem biharmonicIPBilinear_nipg_coercive {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (σ₀ σ₁ : ℝ) {s : ℝ} (v : BrokenHs hx s) :
    biharmonicIPBilinear hx 1 σ₀ σ₁ v v = dgBiharmonicNormSq hx σ₀ σ₁ v := by
  rw [biharmonicIPBilinear_apply, dgBiharmonicNormSq_def]
  have hvol : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ (sq _).symm)
  have hpen : (∑ n : Fin (N + 1),
      (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v * nodeJump hx 0 n v) +
        σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v * nodeJump hx 1 n v))) =
      ∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v) ^ 2 +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [one_mul, sub_self, Finset.sum_const_zero, add_zero, sub_zero, hvol, hpen]

/-- Cellwise evaluation of `wkpIntervalDeriv` on `brokenPolyOfTuple` whenever `(j : ℝ) + 1/2 < s`
(`0 ≤ s`): agrees a.e. on `I_i` with `(Polynomial.derivative^[j] (P i).1).eval`. -/
lemma wkpIntervalDeriv_brokenPolyOfTuple_ae_eq {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 0 ≤ s) {k j : ℕ}
    (hj : (j : ℝ) + 1 / 2 < s) (P : Fin N → Polynomial.degreeLE ℝ k) (i : Fin N) :
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j
      (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (x i.castSucc) (x i.succ))]
      fun t ↦ (Polynomial.derivative^[j] (P i).1).eval t := by
  have hi := hx.apply_castSucc_lt_succ i
  rw [brokenCell_brokenPolyOfTuple]
  filter_upwards [wkpIntervalDeriv_ae_eq_intervalHsTrace hi hs hj
      (intervalHsOfPolynomial (x i.castSucc) (x i.succ) s (P i).1),
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht, intervalHsTrace_intervalHsOfPolynomial hi hs hj]
  have hproj : ((projIcc (x i.castSucc) (x i.succ) hi.le t :
      Icc (x i.castSucc) (x i.succ)) : ℝ) = t := by
    rw [projIcc_of_mem hi.le (Ioo_subset_Icc_self htI)]
  rw [hproj]

/-- Global sum bound for squared node averages
`(nodeAvg hx (2 + m) n v)² * (nodeLengthScale hx n)^{1 + 2m}` (`m = 0` for `{v''}`, `m = 1`
for `{v'''}`) on `v ∈ BrokenHsPolySpace hx s k` (`s > 7/2`) in terms of cellwise
`∫_{I_i} (v'')²`. -/
lemma exists_sum_nodeAvg_sq_le_volume {k m : ℕ} (hm : m ≤ 1) :
    ∃ C_inv > 0, ∀ {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (_hs : 7 / 2 < s)
      (v : BrokenHsPolySpace hx s k),
      ∑ n : Fin (N + 1),
        (nodeLengthScale hx n) ^ (1 + 2 * m) * (nodeAvg hx (2 + m) n v.1) ^ 2 ≤
      C_inv * ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2 := by
  obtain ⟨C_pt, hCpt_pos, hinv⟩ := exists_eval_iteratedDeriv_poly_sq_le k m
  refine ⟨2 * C_pt, by positivity, fun {N} _ {a b x} hx {s} hs v ↦ ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hj2 : (2 : ℝ) + 1 / 2 < s := by linarith
  have hj_m : ((2 + m : ℕ) : ℝ) + 1 / 2 < s := by
    have : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    push_cast; linarith
  obtain ⟨P, rfl⟩ := brokenPolyOfTuple_surjective hx s k v
  have hcell_int : ∀ i : Fin N,
      ∫ t in Ioo (x i.castSucc) (x i.succ),
        ((Polynomial.derivative^[2] (P i).1).eval t) ^ 2 =
      ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
          (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 t) ^ 2 := fun i ↦
    integral_congr_ae ((wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 hj2 P i).symm.mono
      fun t ht ↦ by
        have ht' : (Polynomial.derivative^[2] (P i).1).eval t =
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
              (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 t := ht
        dsimp only
        rw [ht'])
  have hcell_pt : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      ((brokenCellTrace hx (2 + m) i (brokenPolyOfTuple hx s k P).1) p) ^ 2 ≤
        C_pt * (cellWidth hx i)⁻¹ ^ (1 + 2 * m) *
          ∫ t in Ioo (x i.castSucc) (x i.succ),
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
              (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 t) ^ 2 := by
    intro i p
    rw [brokenCellTrace_brokenPolyOfTuple hx hs0 hj_m P i p, ← hcell_int i]
    have hdeg2 : (Polynomial.derivative^[2] (P i).1) ∈ Polynomial.degreeLE ℝ k := by
      have hp := (P i).2
      rw [Polynomial.mem_degreeLE] at hp ⊢
      exact Polynomial.degree_derivative_le.trans (Polynomial.degree_derivative_le.trans hp)
    have hit_eq : Polynomial.derivative^[2 + m] (P i).1 =
        Polynomial.derivative^[m] (Polynomial.derivative^[2] (P i).1) := by
      rw [Nat.add_comm 2 m, Function.iterate_add_apply]
    rw [hit_eq]
    have hbd := hinv (hx.apply_castSucc_lt_succ i) (Polynomial.derivative^[2] (P i).1) hdeg2 p.1 p.2
    rw [← cellWidth_def hx i] at hbd
    simpa only [Nat.add_comm (2 * m) 1] using hbd
  let Icell : Fin N → ℝ := fun i ↦ ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
      (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 t) ^ 2
  have hI_nn : ∀ i, 0 ≤ Icell i := fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hnode : ∀ n : Fin (N + 1),
      (nodeLengthScale hx n) ^ (1 + 2 * m) *
        (nodeAvg hx (2 + m) n (brokenPolyOfTuple hx s k P).1) ^ 2 ≤
      C_pt * ((if hn0 : n.1 = 0 then 0 else Icell ⟨n.1 - 1, by have := n.2; omega⟩) +
        (if hnN : n.1 < N then Icell ⟨n.1, hnN⟩ else 0)) := by
    intro n
    have hn_pos := nodeLengthScale_pos hx n
    rw [nodeAvg_def hx s (2 + m) n, nodeLengthScale_def hx n]
    split_ifs with hn0 hnN
    · let i0 : Fin N := ⟨0, NeZero.pos N⟩
      have heq_idx : (⟨n.1, hnN⟩ : Fin N) = i0 := Fin.ext hn0
      rw [brokenTraceRight_apply]
      have h1 := hcell_pt ⟨n.1, hnN⟩ ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc,
        left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
      rw [heq_idx] at h1 ⊢
      have hcw_pos := cellWidth_pos hx i0
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hcw_pos.le (1 + 2 * m))
      have hcancel : (cellWidth hx i0) ^ (1 + 2 * m) *
          (C_pt * (cellWidth hx i0)⁻¹ ^ (1 + 2 * m) * Icell i0) = C_pt * Icell i0 := by
        calc (cellWidth hx i0) ^ (1 + 2 * m) *
              (C_pt * (cellWidth hx i0)⁻¹ ^ (1 + 2 * m) * Icell i0)
            = C_pt * (((cellWidth hx i0 * (cellWidth hx i0)⁻¹) ^ (1 + 2 * m)) * Icell i0) := by
                rw [mul_pow]; ring
          _ = C_pt * Icell i0 := by rw [mul_inv_cancel₀ hcw_pos.ne', one_pow, one_mul]
      rw [zero_add]
      exact hmul.trans_eq hcancel
    · exfalso; exact hnN (hn0 ▸ NeZero.pos N)
    · let iL : Fin N := ⟨n.1 - 1, by omega⟩
      have hnN' : n.1 < N := by omega
      let iR : Fin N := ⟨n.1, hnN'⟩
      simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      have havg_sq : (1 / 2 * (brokenTraceLeft hx (2 + m) n (Nat.pos_of_ne_zero hn0)
          (brokenPolyOfTuple hx s k P).1 +
          brokenTraceRight hx (2 + m) n hnN' (brokenPolyOfTuple hx s k P).1)) ^ 2 ≤
          1 / 2 * (brokenTraceLeft hx (2 + m) n (Nat.pos_of_ne_zero hn0)
            (brokenPolyOfTuple hx s k P).1) ^ 2 +
          1 / 2 * (brokenTraceRight hx (2 + m) n hnN'
            (brokenPolyOfTuple hx s k P).1) ^ 2 := by
        set xL := brokenTraceLeft hx (2 + m) n (Nat.pos_of_ne_zero hn0)
          (brokenPolyOfTuple hx s k P).1
        set xR := brokenTraceRight hx (2 + m) n hnN' (brokenPolyOfTuple hx s k P).1
        nlinarith [sq_nonneg (xL - xR)]
      have hL_bd := hcell_pt iL ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩
      have hR_bd := hcell_pt iR ⟨x iR.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iR).le⟩
      have hmin_pos : 0 < min (cellWidth hx iL) (cellWidth hx iR) :=
        lt_min (cellWidth_pos hx iL) (cellWidth_pos hx iR)
      have hL_scale : (min (cellWidth hx iL) (cellWidth hx iR)) ^ (1 + 2 * m) *
          ((cellWidth hx iL)⁻¹ ^ (1 + 2 * m)) ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg hmin_pos.le (inv_nonneg.mpr (cellWidth_pos hx iL).le))
          ((mul_inv_le_iff₀ (cellWidth_pos hx iL)).mpr (by rw [one_mul]; exact min_le_left _ _))
      have hR_scale : (min (cellWidth hx iL) (cellWidth hx iR)) ^ (1 + 2 * m) *
          ((cellWidth hx iR)⁻¹ ^ (1 + 2 * m)) ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg hmin_pos.le (inv_nonneg.mpr (cellWidth_pos hx iR).le))
          ((mul_inv_le_iff₀ (cellWidth_pos hx iR)).mpr (by rw [one_mul]; exact min_le_right _ _))
      rw [brokenTraceLeft_apply, brokenTraceRight_apply] at havg_sq
      have hstep1 := mul_le_mul_of_nonneg_left havg_sq (pow_nonneg hmin_pos.le (1 + 2 * m))
      have hL_term : (min (cellWidth hx iL) (cellWidth hx iR)) ^ (1 + 2 * m) *
          (1 / 2 * ((brokenCellTrace hx (2 + m) iL (brokenPolyOfTuple hx s k P).1)
            ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩) ^ 2) ≤
          1 / 2 * (C_pt * Icell iL) := by
        have hm1 := mul_le_mul_of_nonneg_left hL_bd
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (pow_nonneg hmin_pos.le (1 + 2 * m)))
        have hm2 : 1 / 2 * C_pt * Icell iL *
            ((min (cellWidth hx iL) (cellWidth hx iR)) ^ (1 + 2 * m) *
              (cellWidth hx iL)⁻¹ ^ (1 + 2 * m)) ≤ 1 / 2 * C_pt * Icell iL * 1 :=
          mul_le_mul_of_nonneg_left hL_scale (mul_nonneg (by positivity) (hI_nn iL))
        linarith
      have hR_term : (min (cellWidth hx iL) (cellWidth hx iR)) ^ (1 + 2 * m) *
          (1 / 2 * ((brokenCellTrace hx (2 + m) iR (brokenPolyOfTuple hx s k P).1)
            ⟨x iR.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iR).le⟩) ^ 2) ≤
          1 / 2 * (C_pt * Icell iR) := by
        have hm1 := mul_le_mul_of_nonneg_left hR_bd
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (pow_nonneg hmin_pos.le (1 + 2 * m)))
        have hm2 : 1 / 2 * C_pt * Icell iR *
            ((min (cellWidth hx iL) (cellWidth hx iR)) ^ (1 + 2 * m) *
              (cellWidth hx iR)⁻¹ ^ (1 + 2 * m)) ≤ 1 / 2 * C_pt * Icell iR * 1 :=
          mul_le_mul_of_nonneg_left hR_scale (mul_nonneg (by positivity) (hI_nn iR))
        linarith
      rw [brokenTraceLeft_apply, brokenTraceRight_apply]
      have hL_eq : (⟨n.1 - 1, by omega⟩ : Fin N) = iL := rfl
      have hR_eq : (⟨n.1, hnN'⟩ : Fin N) = iR := rfl
      have hI_nn_L : 0 ≤ Icell iL := hI_nn iL
      have hI_nn_R : 0 ≤ Icell iR := hI_nn iR
      dsimp only [iL, iR] at hL_term hR_term hI_nn_L hI_nn_R
      linarith [mul_nonneg hCpt_pos.le hI_nn_L, mul_nonneg hCpt_pos.le hI_nn_R]
    · have hn_eq : n.1 = N := by have := n.2; omega
      let iL : Fin N := ⟨N - 1, by have := NeZero.pos N; omega⟩
      have heq_idx : (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N) = iL :=
        Fin.ext (by dsimp [iL]; omega)
      rw [brokenTraceLeft_apply]
      have h1 := hcell_pt ⟨n.1 - 1, by omega⟩ ⟨x (⟨n.1 - 1, by omega⟩ : Fin N).succ,
        right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
      rw [heq_idx] at h1 ⊢
      have hcw_pos := cellWidth_pos hx iL
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hcw_pos.le (1 + 2 * m))
      have hcancel : (cellWidth hx iL) ^ (1 + 2 * m) *
          (C_pt * (cellWidth hx iL)⁻¹ ^ (1 + 2 * m) * Icell iL) = C_pt * Icell iL := by
        calc (cellWidth hx iL) ^ (1 + 2 * m) *
              (C_pt * (cellWidth hx iL)⁻¹ ^ (1 + 2 * m) * Icell iL)
            = C_pt * (((cellWidth hx iL * (cellWidth hx iL)⁻¹) ^ (1 + 2 * m)) * Icell iL) := by
                rw [mul_pow]; ring
          _ = C_pt * Icell iL := by rw [mul_inv_cancel₀ hcw_pos.ne', one_pow, one_mul]
      rw [add_zero]
      exact hmul.trans_eq hcancel
  have hsum_L : (∑ n : Fin (N + 1),
      if hn0 : n.1 = 0 then (0 : ℝ) else Icell ⟨n.1 - 1, by have := n.2; omega⟩) =
      ∑ i : Fin N, Icell i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
      Nat.add_sub_cancel, Fin.eta]
  have hsum_R : (∑ n : Fin (N + 1),
      if hnN : n.1 < N then Icell ⟨n.1, hnN⟩ else 0) = ∑ i : Fin N, Icell i := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
      lt_self_iff_false, add_zero]
  calc ∑ n : Fin (N + 1),
        (nodeLengthScale hx n) ^ (1 + 2 * m) *
          (nodeAvg hx (2 + m) n (brokenPolyOfTuple hx s k P).1) ^ 2
      ≤ ∑ n : Fin (N + 1),
          C_pt * ((if hn0 : n.1 = 0 then 0 else Icell ⟨n.1 - 1, by have := n.2; omega⟩) +
            (if hnN : n.1 < N then Icell ⟨n.1, hnN⟩ else 0)) :=
        Finset.sum_le_sum fun n _ ↦ hnode n
    _ = 2 * C_pt * ∑ i : Fin N, Icell i := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_L, hsum_R]; ring

/-- **Discrete coercivity of `biharmonicIPBilinear` on `BrokenHsPolySpace hx s k` for general `ε`**:
for every polynomial degree `k` and symmetry parameter `ε ∈ ℝ`, there exist explicit positive
penalty thresholds `σ₀_min > 0` and `σ₁_min > 0` depending only on `(k, ε)` (mesh-independent!)
such that whenever `σ₀ ≥ σ₀_min`, `σ₁ ≥ σ₁_min`, and `s > 7/2`, every discrete function
`v ∈ BrokenHsPolySpace hx s k` satisfies
`(1 / 2) * dgBiharmonicNormSq hx σ₀ σ₁ v.1 ≤ biharmonicIPBilinear hx ε σ₀ σ₁ v.1 v.1`. -/
theorem exists_biharmonicIPBilinear_coercive (k : ℕ) (ε : ℝ) :
    ∃ σ₀_min > 0, ∃ σ₁_min > 0,
      ∀ {σ₀ σ₁ : ℝ}, σ₀_min ≤ σ₀ → σ₁_min ≤ σ₁ →
      ∀ {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
        (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (_hs : 7 / 2 < s)
        (v : BrokenHsPolySpace hx s k),
        (1 / 2 : ℝ) * dgBiharmonicNormSq hx σ₀ σ₁ v.1 ≤
          biharmonicIPBilinear hx ε σ₀ σ₁ v.1 v.1 := by
  obtain ⟨C₁, hC₁_pos, havg3⟩ := exists_sum_nodeAvg_sq_le_volume (k := k) (m := 1) le_rfl
  obtain ⟨C₀, hC₀_pos, havg2⟩ := exists_sum_nodeAvg_sq_le_volume (k := k) (m := 0) (Nat.zero_le 1)
  refine ⟨1 + 2 * (1 - ε) ^ 2 * C₁, by positivity,
    1 + 2 * (1 - ε) ^ 2 * C₀, by positivity,
    fun {σ₀ σ₁} hσ₀ hσ₁ {N} _ {a b x} hx {s} hs v ↦ ?_⟩
  have hσ₀_pos : 0 ≤ σ₀ := by linarith [show (0 : ℝ) < 1 + 2 * (1 - ε) ^ 2 * C₁ by positivity]
  have hσ₁_pos : 0 ≤ σ₁ := by linarith [show (0 : ℝ) < 1 + 2 * (1 - ε) ^ 2 * C₀ by positivity]
  rw [biharmonicIPBilinear_apply, dgBiharmonicNormSq_def]
  have hvol_eq : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ (sq _).symm)
  rw [hvol_eq]
  set Vol := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2
  have hyoung3 : ∀ n : Fin (N + 1),
      -(1 / (4 * C₁) * ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n v.1) ^ 2) +
        (1 - ε) ^ 2 * C₁ * ((nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2)) ≤
      nodeAvg hx 3 n v.1 * nodeJump hx 0 n v.1 -
        ε * (nodeAvg hx 3 n v.1 * nodeJump hx 0 n v.1) := by
    intro n
    have hn_pos := nodeLengthScale_pos hx n
    set h := nodeLengthScale hx n
    set A := nodeAvg hx 3 n v.1
    set J := nodeJump hx 0 n v.1
    have hsq : 0 ≤ (h ^ 3 * A + 2 * C₁ * (1 - ε) * J) ^ 2 := sq_nonneg _
    have hpos_den : 0 < 4 * C₁ * h ^ 3 := by positivity
    have hdiv := div_nonneg hsq hpos_den.le
    have hid : (h ^ 3 * A + 2 * C₁ * (1 - ε) * J) ^ 2 / (4 * C₁ * h ^ 3) =
        1 / (4 * C₁) * (h ^ 3 * A ^ 2) +
          (1 - ε) ^ 2 * C₁ * (h⁻¹ ^ 3 * J ^ 2) + (A * J - ε * (A * J)) := by
      field_simp [hC₁_pos.ne', hn_pos.ne']; ring
    linarith
  have hyoung2 : ∀ n : Fin (N + 1),
      nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1 -
        ε * (nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1) ≤
      1 / (4 * C₀) * (nodeLengthScale hx n * (nodeAvg hx 2 n v.1) ^ 2) +
        (1 - ε) ^ 2 * C₀ * ((nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2) := by
    intro n
    have hn_pos := nodeLengthScale_pos hx n
    set h := nodeLengthScale hx n
    set A := nodeAvg hx 2 n v.1
    set J := nodeJump hx 1 n v.1
    have hsq : 0 ≤ (h * A - 2 * C₀ * (1 - ε) * J) ^ 2 := sq_nonneg _
    have hpos_den : 0 < 4 * C₀ * h := by positivity
    have hdiv := div_nonneg hsq hpos_den.le
    have hid : (h * A - 2 * C₀ * (1 - ε) * J) ^ 2 / (4 * C₀ * h) =
        1 / (4 * C₀) * (h * A ^ 2) +
          (1 - ε) ^ 2 * C₀ * (h⁻¹ * J ^ 2) - (A * J - ε * (A * J)) := by
      field_simp [hC₀_pos.ne', hn_pos.ne']; ring
    linarith
  have hsum3 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hyoung3 n
  have hsum2 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hyoung2 n
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum2
  have hb3 : 1 / (4 * C₁) * (∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 *
      (nodeAvg hx 3 n v.1) ^ 2) ≤ (1 / 4 : ℝ) * Vol := by
    have h := mul_le_mul_of_nonneg_left (havg3 hx hs v) (by positivity : (0 : ℝ) ≤ 1 / (4 * C₁))
    refine h.trans_eq ?_
    change 1 / (4 * C₁) * (C₁ * Vol) = (1 / 4 : ℝ) * Vol
    field_simp [hC₁_pos.ne']
  have hb2 : 1 / (4 * C₀) * (∑ n : Fin (N + 1), nodeLengthScale hx n *
      (nodeAvg hx 2 n v.1) ^ 2) ≤ (1 / 4 : ℝ) * Vol := by
    have havg2' : ∑ n : Fin (N + 1), nodeLengthScale hx n * (nodeAvg hx 2 n v.1) ^ 2 ≤
        C₀ * Vol := by
      simpa using havg2 hx hs v
    have h := mul_le_mul_of_nonneg_left havg2' (by positivity : (0 : ℝ) ≤ 1 / (4 * C₀))
    refine h.trans_eq ?_
    field_simp [hC₀_pos.ne']
  have hpen_diff : (1 / 2 : ℝ) * (∑ n : Fin (N + 1),
      (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2 +
        σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2)) +
      (1 - ε) ^ 2 * C₁ * (∑ n : Fin (N + 1),
        (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2) +
      (1 - ε) ^ 2 * C₀ * (∑ n : Fin (N + 1),
        (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2) ≤
      ∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1 * nodeJump hx 0 n v.1) +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1 * nodeJump hx 1 n v.1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hn0 : 0 ≤ (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2 := by
      have := nodeLengthScale_pos hx n; positivity
    have hn1 : 0 ≤ (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2 := by
      have := nodeLengthScale_pos hx n; positivity
    have hsq0 : nodeJump hx 0 n v.1 * nodeJump hx 0 n v.1 = (nodeJump hx 0 n v.1) ^ 2 := (sq _).symm
    have hsq1 : nodeJump hx 1 n v.1 * nodeJump hx 1 n v.1 = (nodeJump hx 1 n v.1) ^ 2 := (sq _).symm
    rw [hsq0, hsq1]
    have hmul0 : (1 / 2 * σ₀ + (1 - ε) ^ 2 * C₁) *
        ((nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2) ≤
        σ₀ * ((nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hn0
    have hmul1 : (1 / 2 * σ₁ + (1 - ε) ^ 2 * C₀) *
        ((nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2) ≤
        σ₁ * ((nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hn1
    linarith
  linarith

/-- Positive definiteness of `dgBiharmonicNormSq` on `BrokenHsPolySpace hx s k`: if `σ₀, σ₁ > 0`
and `dgBiharmonicNormSq hx σ₀ σ₁ v.1 = 0` for `v ∈ BrokenHsPolySpace hx s k` (`s > 7/2`), then
`v = 0`! -/
theorem eq_zero_of_dgBiharmonicNormSq_eq_zero {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    {s : ℝ} (hs : 7 / 2 < s) {k : ℕ} (v : BrokenHsPolySpace hx s k)
    (hz : dgBiharmonicNormSq hx σ₀ σ₁ v.1 = 0) :
    v = 0 := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨P, rfl⟩ := brokenPolyOfTuple_surjective hx s k v
  rw [dgBiharmonicNormSq_def] at hz
  have hvol_nn : 0 ≤ ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
        (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 t) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hpen_nn : ∀ n : Fin (N + 1),
      0 ≤ σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 *
          (nodeJump hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2 +
        σ₁ * (nodeLengthScale hx n)⁻¹ *
          (nodeJump hx 1 n (brokenPolyOfTuple hx s k P).1) ^ 2 := fun n ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hsum_pen_nn := Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) ↦ hpen_nn n
  have hvol_zero : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
        (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 t) ^ 2) = 0 := by linarith
  have hpen_zero : (∑ n : Fin (N + 1),
      (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 *
          (nodeJump hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2 +
        σ₁ * (nodeLengthScale hx n)⁻¹ *
          (nodeJump hx 1 n (brokenPolyOfTuple hx s k P).1) ^ 2)) = 0 := by linarith
  have hP_dd_zero : ∀ i : Fin N, (P i).1.derivative.derivative = 0 := by
    intro i
    have hi_int_zero : ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
          (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 t) ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (f := fun m ↦ ∫ t in Ioo (x m.castSucc) (x m.succ),
            (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ 2
              (brokenCell hx m (brokenPolyOfTuple hx s k P).1).1 t) ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq hvol_zero)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hp_int_zero : ∫ t in Ioo (x i.castSucc) (x i.succ),
        ((P i).1.derivative.derivative.eval t) ^ 2 = 0 := by
      rw [← hi_int_zero]
      have hj2' : (2 : ℝ) + 1 / 2 < s := by linarith
      exact integral_congr_ae
        ((wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 hj2' P i).symm.mono
          fun t ht ↦ by
            have ht' : (Polynomial.derivative^[2] (P i).1).eval t =
                wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
                  (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 t := ht
            dsimp only
            rw [← ht']
            rfl)
    set Q := (P i).1.derivative.derivative
    have hcont : Continuous fun t ↦ (Q.eval t) ^ 2 := by
      have hQ_cont : Continuous fun t ↦ Q.eval t := by
        refine Q.induction_on (fun c ↦ ?_) (fun p q hp hq ↦ ?_) (fun n a h ↦ ?_)
        · simp only [Polynomial.eval_C]; exact continuous_const
        · simp only [Polynomial.eval_add]; exact hp.add hq
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow]
          exact continuous_const.mul (continuous_pow _)
      exact (continuous_pow 2).comp hQ_cont
    have hint : IntegrableOn (fun t ↦ (Q.eval t) ^ 2) (Ioo (x i.castSucc) (x i.succ)) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp
      hp_int_zero
    have heq_on : EqOn (fun t ↦ (Q.eval t) ^ 2) 0 (Ioo (x i.castSucc) (x i.succ)) :=
      Measure.eqOn_open_of_ae_eq hae0 isOpen_Ioo hcont.continuousOn continuousOn_const
    by_contra hQ_ne
    have hfin : (Ioo (x i.castSucc) (x i.succ)).Infinite :=
      Ioo_infinite (hx.apply_castSucc_lt_succ i)
    refine hfin (Set.Finite.subset (Q.roots.toFinset.finite_toSet) fun t ht ↦ ?_)
    have hQt : Q.eval t = 0 := sq_eq_zero_iff.mp (heq_on ht)
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hQt))
  have hj0_zero : ∀ n : Fin (N + 1), nodeJump hx 0 n (brokenPolyOfTuple hx s k P).1 = 0 := by
    intro n
    have hn_zero : σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 *
        (nodeJump hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2 +
        σ₁ * (nodeLengthScale hx n)⁻¹ *
        (nodeJump hx 1 n (brokenPolyOfTuple hx s k P).1) ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun m _ ↦ hpen_nn m) (Finset.mem_univ n)).trans_eq hpen_zero)
        (hpen_nn n)
    have hn_pos := nodeLengthScale_pos hx n
    have h1 : 0 ≤ σ₁ * (nodeLengthScale hx n)⁻¹ *
        (nodeJump hx 1 n (brokenPolyOfTuple hx s k P).1) ^ 2 := by positivity
    have hc : 0 < σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 := by positivity
    have hsq0 : (nodeJump hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hsq0
  have hj1_zero : ∀ n : Fin (N + 1), nodeJump hx 1 n (brokenPolyOfTuple hx s k P).1 = 0 := by
    intro n
    have hn_zero : σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 *
        (nodeJump hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2 +
        σ₁ * (nodeLengthScale hx n)⁻¹ *
        (nodeJump hx 1 n (brokenPolyOfTuple hx s k P).1) ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun m _ ↦ hpen_nn m) (Finset.mem_univ n)).trans_eq hpen_zero)
        (hpen_nn n)
    have hn_pos := nodeLengthScale_pos hx n
    have h0 : 0 ≤ σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 *
        (nodeJump hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2 := by positivity
    have hc : 0 < σ₁ * (nodeLengthScale hx n)⁻¹ := by positivity
    have hsq1 : (nodeJump hx 1 n (brokenPolyOfTuple hx s k P).1) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hsq1
  have hP_zero_of_left : ∀ i : Fin N,
      (P i).1.eval (x i.castSucc) = 0 → (P i).1.derivative.eval (x i.castSucc) = 0 →
      P i = 0 := by
    intro i h0 h1
    apply Subtype.ext
    have hdd := hP_dd_zero i
    have hd_const : ∃ c₁, (P i).1.derivative = Polynomial.C c₁ :=
      ⟨(P i).1.derivative.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero
        (Polynomial.derivative_eq_zero.mp hdd)⟩
    obtain ⟨c₁, hc₁⟩ := hd_const
    have hc₁0 : c₁ = 0 := by rw [hc₁, Polynomial.eval_C] at h1; exact h1
    rw [hc₁0, map_zero] at hc₁
    have hp_const : (P i).1 = Polynomial.C ((P i).1.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hc₁)
    have hc₀0 : (P i).1.coeff 0 = 0 := by rw [hp_const, Polynomial.eval_C] at h0; exact h0
    rw [hp_const, hc₀0, map_zero]; rfl
  have hP_all_zero : ∀ (m : ℕ) (hm : m < N), P ⟨m, hm⟩ = 0 := by
    intro m
    induction m with
    | zero =>
        intro hm
        refine hP_zero_of_left ⟨0, hm⟩ ?_ ?_
        · have hz := hj0_zero 0
          rw [nodeJump_zero_node] at hz
          have hr : brokenTraceRight hx 0 0 (NeZero.pos N) (brokenPolyOfTuple hx s k P).1 =
              (P ⟨0, hm⟩).1.eval (x (⟨0, hm⟩ : Fin N).castSucc) := by
            rw [brokenTraceRight_apply (hx := hx) (j := 0) (n := 0) (hn := NeZero.pos N),
              brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)]
            rfl
          linarith
        · have hz := hj1_zero 0
          rw [nodeJump_zero_node] at hz
          have hr : brokenTraceRight hx 1 0 (NeZero.pos N) (brokenPolyOfTuple hx s k P).1 =
              (P ⟨0, hm⟩).1.derivative.eval (x (⟨0, hm⟩ : Fin N).castSucc) := by
            rw [brokenTraceRight_apply (hx := hx) (j := 1) (n := 0) (hn := NeZero.pos N),
              brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)]
            rfl
          linarith
    | succ m ih =>
        intro hm
        have hm_prev : m < N := Nat.lt_of_succ_lt hm
        have hprev0 : (P ⟨m, hm_prev⟩).1 = 0 := congrArg Subtype.val (ih hm_prev)
        refine hP_zero_of_left ⟨m + 1, hm⟩ ?_ ?_
        · have hz := hj0_zero ⟨m + 1, by omega⟩
          rw [nodeJump_def] at hz
          have hne0 : (⟨m + 1, by omega⟩ : Fin (N + 1)).1 ≠ 0 := by simp
          have hltN : (⟨m + 1, by omega⟩ : Fin (N + 1)).1 < N := hm
          simp only [hne0, ↓reduceDIte, hltN] at hz
          simp only [LinearMap.sub_apply, brokenTraceLeft_apply, brokenTraceRight_apply] at hz
          rw [brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith),
            brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)] at hz
          simp only [Nat.add_sub_cancel, Function.iterate_zero, id_eq, hprev0,
            Polynomial.eval_zero, zero_sub, neg_eq_zero] at hz
          exact hz
        · have hz := hj1_zero ⟨m + 1, by omega⟩
          rw [nodeJump_def] at hz
          have hne0 : (⟨m + 1, by omega⟩ : Fin (N + 1)).1 ≠ 0 := by simp
          have hltN : (⟨m + 1, by omega⟩ : Fin (N + 1)).1 < N := hm
          simp only [hne0, ↓reduceDIte, hltN] at hz
          simp only [LinearMap.sub_apply, brokenTraceLeft_apply, brokenTraceRight_apply] at hz
          rw [brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith),
            brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)] at hz
          simp only [Nat.add_sub_cancel, Function.iterate_one, hprev0,
            Polynomial.derivative_zero, Polynomial.eval_zero, zero_sub, neg_eq_zero] at hz
          exact hz
  have hP_eq_zero : P = 0 := funext fun i ↦ hP_all_zero i.1 i.2
  rw [hP_eq_zero, map_zero]

/-- **Discrete well-posedness of fourth-order broken-Hessian IPDG**: whenever `biharmonicIPBilinear`
is coercive on `BrokenHsPolySpace hx s k` (`s > 7/2`, `σ₀, σ₁ > 0`), for every linear functional
`F : BrokenHsPolySpace hx s k →ₗ[ℝ] ℝ` there exists a unique `u_h ∈ BrokenHsPolySpace hx s k`
satisfying `∀ v_h : BrokenHsPolySpace hx s k, biharmonicIPBilinear hx ε σ₀ σ₁ u_h.1 v_h.1 = F v_h`.
-/
theorem existsUnique_discrete_biharmonicIP {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (ε : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ} {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      α * dgBiharmonicNormSq hx σ₀ σ₁ v.1 ≤ biharmonicIPBilinear hx ε σ₀ σ₁ v.1 v.1)
    (F : BrokenHsPolySpace hx s k →ₗ[ℝ] ℝ) :
    ∃! u_h : BrokenHsPolySpace hx s k,
      ∀ v_h : BrokenHsPolySpace hx s k,
        biharmonicIPBilinear hx ε σ₀ σ₁ u_h.1 v_h.1 = F v_h := by
  let V := BrokenHsPolySpace hx s k
  let T : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
    { toFun := fun u_h ↦
        { toFun := fun v_h ↦ biharmonicIPBilinear hx ε σ₀ σ₁ u_h.1 v_h.1
          map_add' := fun v₁ v₂ ↦ map_add _ v₁.1 v₂.1
          map_smul' := fun c v₁ ↦ map_smul _ c v₁.1 }
      map_add' := fun u₁ u₂ ↦ by
        ext v_h
        change biharmonicIPBilinear hx ε σ₀ σ₁ (u₁.1 + u₂.1) v_h.1 =
          biharmonicIPBilinear hx ε σ₀ σ₁ u₁.1 v_h.1 +
          biharmonicIPBilinear hx ε σ₀ σ₁ u₂.1 v_h.1
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun c u₁ ↦ by
        ext v_h
        change biharmonicIPBilinear hx ε σ₀ σ₁ (c • u₁.1) v_h.1 =
          c • biharmonicIPBilinear hx ε σ₀ σ₁ u₁.1 v_h.1
        rw [map_smul, LinearMap.smul_apply] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u_h huh
    have hdiag : biharmonicIPBilinear hx ε σ₀ σ₁ u_h.1 u_h.1 = 0 :=
      LinearMap.congr_fun huh u_h
    have hle := hcoerc u_h
    rw [hdiag] at hle
    have hnn := dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le u_h.1
    have hnorm0 : dgBiharmonicNormSq hx σ₀ σ₁ u_h.1 = 0 := by nlinarith
    exact eq_zero_of_dgBiharmonicNormSq_eq_zero hx hσ₀ hσ₁ hs u_h hnorm0
  have hfinrank : Module.finrank ℝ V = Module.finrank ℝ (Module.Dual ℝ V) :=
    (Subspace.dual_finrank_eq).symm
  have hbij : Function.Bijective T :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
  obtain ⟨u_h, huh⟩ := hbij.2 F
  refine ⟨u_h, fun v_h ↦ LinearMap.congr_fun huh v_h, fun w_h hwh ↦ hinj ?_⟩
  ext v_h; exact (hwh v_h).trans (LinearMap.congr_fun huh v_h).symm

/-- **Sharpness of the SIPG penalty threshold (`ε = -1`)**: on the 1-cell mesh `x = ![0, 1]` with
`k ≥ 2`, if `σ₁ < 2`, there exists a nonzero quadratic broken polynomial
`v ∈ BrokenHsPolySpace hx s k` (`v(t) = t^2 - t`, satisfying `v(0) = v(1) = 0`, `v'(0) = -1`,
`v'(1) = 1`, `v''(t) = 2`) for which `biharmonicIPBilinear hx (-1) σ₀ σ₁ v.1 v.1 < 0` regardless
of how large `σ₀` is. -/
theorem sipg_not_coercive_small_penalty {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 7 / 2 < s)
    (σ₀ : ℝ) {σ₁ : ℝ} (hσ₁ : σ₁ < 2) :
    let x : Fin 2 → ℝ := ![0, 1]
    have hx : Order.IsStrictIntervalSubdivision x 0 1 :=
      (Order.isStrictIntervalSubdivision_iff (s := x) (a := (0 : ℝ)) (b := 1)).mpr
        ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [x], rfl, rfl⟩
    ∃ v : BrokenHsPolySpace hx s k, v ≠ 0 ∧
      biharmonicIPBilinear hx (-1) σ₀ σ₁ v.1 v.1 < 0 := by
  intro x hx
  have hs0 : 0 ≤ s := by linarith
  let q : ℝ[X] := Polynomial.X ^ 2 - Polynomial.X
  have hq_deg : q ∈ Polynomial.degreeLE ℝ k := by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.degree_X_pow]; exact WithBot.coe_le_coe.mpr hk
    · rw [Polynomial.degree_X]; exact WithBot.coe_le_coe.mpr (by omega : 1 ≤ k)
  let P : Fin 1 → Polynomial.degreeLE ℝ k := fun _ ↦ ⟨q, hq_deg⟩
  let v := brokenPolyOfTuple hx s k P
  have hqd1 : q.derivative = Polynomial.C 2 * Polynomial.X - 1 := by
    dsimp [q]; simp [Polynomial.derivative_pow]
  have hqd2 : q.derivative.derivative = Polynomial.C 2 := by
    rw [hqd1]; simp
  have hv_ne : v ≠ 0 := by
    intro hv0
    have htr := brokenCellTrace_brokenPolyOfTuple hx hs0 (j := 2) (by norm_num; linarith) P 0
      ⟨0, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ 0).le⟩
    change brokenCellTrace hx 2 0 v.1 _ = _ at htr
    rw [hv0, Submodule.coe_zero, map_zero, ContinuousMap.zero_apply] at htr
    simp [P, hqd2] at htr
  refine ⟨v, hv_ne, ?_⟩
  rw [biharmonicIPBilinear_apply]
  have hx0_cast : x (0 : Fin 1).castSucc = 0 := rfl
  have hx0_succ : x (0 : Fin 1).succ = 1 := rfl
  have hvol : (∑ i : Fin 1, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) = 4 := by
    rw [Fin.sum_univ_one]
    have hae := wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 (j := 2) (by norm_num; linarith) P 0
    have hae_mul : (fun t ↦
        wkpIntervalDeriv (x (0 : Fin 1).castSucc) (x (0 : Fin 1).succ) ⌊s⌋₊ 2
          (brokenCell hx 0 v.1).1 t *
        wkpIntervalDeriv (x (0 : Fin 1).castSucc) (x (0 : Fin 1).succ) ⌊s⌋₊ 2
          (brokenCell hx 0 v.1).1 t) =ᵐ[volume.restrict (Ioo (x (0 : Fin 1).castSucc)
            (x (0 : Fin 1).succ))] fun _ ↦ (4 : ℝ) := by
      filter_upwards [hae] with t ht
      dsimp [v] at ht ⊢
      rw [ht]
      simp [P, hqd2]
      norm_num
    rw [integral_congr_ae hae_mul, hx0_cast, hx0_succ, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo]
    norm_num
  have hj0_0 : nodeJump hx 0 0 v.1 = 0 := by
    rw [nodeJump_zero_node, neg_eq_zero, brokenTraceRight_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)]
    simp [P, q, x]
  have hj0_1 : nodeJump hx 0 1 v.1 = 0 := by
    change nodeJump hx 0 (Fin.last 1) v.1 = 0
    rw [nodeJump_last_node, brokenTraceLeft_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)]
    simp [P, q, x]
  have hj1_0 : nodeJump hx 1 0 v.1 = 1 := by
    rw [nodeJump_zero_node, brokenTraceRight_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)]
    simp only [P, Function.iterate_one, hqd1, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    norm_num [x]
  have hj1_1 : nodeJump hx 1 1 v.1 = 1 := by
    change nodeJump hx 1 (Fin.last 1) v.1 = 1
    rw [nodeJump_last_node, brokenTraceLeft_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)]
    simp only [P, Function.iterate_one, hqd1, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    norm_num [x]
  have ha2_0 : nodeAvg hx 2 0 v.1 = 2 := by
    rw [nodeAvg_zero_node, brokenTraceRight_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)]
    simp [P, Function.iterate_succ, hqd2]
  have ha2_1 : nodeAvg hx 2 1 v.1 = 2 := by
    change nodeAvg hx 2 (Fin.last 1) v.1 = 2
    rw [nodeAvg_last_node, brokenTraceLeft_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs0 (by norm_num; linarith)]
    simp [P, Function.iterate_succ, hqd2]
  have hcw0 : cellWidth hx 0 = 1 := by
    rw [cellWidth_def]; change x 1 - x 0 = 1; norm_num [x]
  have hls_0 : nodeLengthScale hx 0 = 1 := by
    rw [nodeLengthScale_def]; simp [hcw0]
  have hls_1 : nodeLengthScale hx 1 = 1 := by
    rw [nodeLengthScale_def]; simp [hcw0]
  rw [hvol, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [hj0_0, hj0_1, hj1_0, hj1_1, ha2_0, ha2_1, hls_0, hls_1]
  have h_eq : (4 : ℝ) +
      ((nodeAvg hx 3 0 v.1 * 0 - (-1 : ℝ) * (nodeAvg hx 3 0 v.1 * 0)) +
        (nodeAvg hx 3 1 v.1 * 0 - (-1 : ℝ) * (nodeAvg hx 3 1 v.1 * 0))) -
      ((2 * 1 - (-1 : ℝ) * (2 * 1)) + (2 * 1 - (-1 : ℝ) * (2 * 1))) +
      ((σ₀ * 1⁻¹ ^ 3 * (0 * 0) + σ₁ * 1⁻¹ * (1 * 1)) +
        (σ₀ * 1⁻¹ ^ 3 * (0 * 0) + σ₁ * 1⁻¹ * (1 * 1))) = 2 * σ₁ - 4 := by
    ring
  change (4 : ℝ) +
      ((nodeAvg hx 3 0 v.1 * 0 - (-1 : ℝ) * (nodeAvg hx 3 0 v.1 * 0)) +
        (nodeAvg hx 3 1 v.1 * 0 - (-1 : ℝ) * (nodeAvg hx 3 1 v.1 * 0))) -
      ((2 * 1 - (-1 : ℝ) * (2 * 1)) + (2 * 1 - (-1 : ℝ) * (2 * 1))) +
      ((σ₀ * 1⁻¹ ^ 3 * (0 * 0) + σ₁ * 1⁻¹ * (1 * 1)) +
        (σ₀ * 1⁻¹ ^ 3 * (0 * 0) + σ₁ * 1⁻¹ * (1 * 1))) < 0
  rw [h_eq]
  linarith

end NumericalAnalysis.DiscontinuousGalerkin
