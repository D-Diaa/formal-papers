module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Local Polynomial Interpolation: Grids, Design Matrix, and Polynomial Reproduction

Multi-index monomial feature vectors, uniform hypercube grids, compactly supported smoothing
kernels, local polynomial design matrices and interpolation weights, and exact algebraic
reproduction of multivariate polynomials of degree $\le l$ on $[0, 1]^d$.

## Main declarations

* `Statistics.dataCube`, `Statistics.interiorDataCube`: unit hypercube $[0, 1]^d$ and interior
  hypercube $[h, 1 - h]^d$.
* `Statistics.multiIndexDeg`, `Statistics.multiIndexFact`, `Statistics.monomialTerm`,
  `Statistics.multiIndexSet`, `Statistics.polyBasisVec`: multi-index monomial basis
  $U(u) = [u^s / s! : |s| \le l]^{\mathrm{T}}$.
* `Statistics.uniformGrid`, `Statistics.card_uniformGrid`,
  `Statistics.uniformGrid_subset_dataCube`: uniform grid $\mathcal{G}_m = \{0, 1/m, \dots,
  (m - 1)/m\}^d \subseteq [0, 1]^d$ of cardinality $m^d$.
* `Statistics.IsLocalPolyKernel`, `Statistics.boxcarKernel`,
  `Statistics.isLocalPolyKernel_boxcarKernel`: compactly supported bounded smoothing kernels
  satisfying $K_{\min}\mathbf{1}_{[-\Delta, \Delta]} \le K \le K_{\max}\mathbf{1}_{[-1, 1]}$.
* `Statistics.localDesignMatrix`, `Statistics.localPolyWeightVec`, `Statistics.localPolyWeight`,
  `Statistics.localPolyApprox`: local polynomial design matrix $B(x)$, interpolation weights
  $w_y^\star(x)$, and approximator $\hat{\varphi}(x) = \sum_{y \in \mathcal{G}_m} \varphi(y)
  w_y^\star(x)$.
* `Statistics.localPolyApprox_poly_eq`: exact reproduction of all polynomials of total degree
  $\le l$ whenever $B(x)$ is invertible.
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators

namespace Statistics

/-! ### 1. Hypercubes, Multi-Indices, and Uniform Grids -/

/-- Unit data hypercube `[0, 1]^d` in `Fin d → ℝ`. -/
def dataCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.Icc (0 : Fin d → ℝ) 1

/-- Interior data hypercube `[h, 1 - h]^d` in `Fin d → ℝ`. -/
def interiorDataCube (d : ℕ) (h : ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ : Fin d ↦ h) (fun _ : Fin d ↦ 1 - h)

/-- Defining formula for `Statistics.dataCube`. -/
theorem dataCube_def (d : ℕ) : dataCube d = Set.Icc (0 : Fin d → ℝ) 1 := by rw [dataCube]

/-- Defining formula for `Statistics.interiorDataCube`. -/
theorem interiorDataCube_def (d : ℕ) (h : ℝ) :
    interiorDataCube d h = Set.Icc (fun _ : Fin d ↦ h) (fun _ : Fin d ↦ 1 - h) := by
  rw [interiorDataCube]

/-- Every point of `interiorDataCube d h` lies in `dataCube d` whenever `0 ≤ h`. -/
theorem interiorDataCube_subset_dataCube (d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    interiorDataCube d h ⊆ dataCube d := by
  intro x hx
  rw [interiorDataCube_def, Set.mem_Icc] at hx
  rw [dataCube_def, Set.mem_Icc]
  refine ⟨fun j ↦ hh.trans (hx.1 j), fun j ↦ (hx.2 j).trans ?_⟩
  simp only [Pi.one_apply]
  linarith

/-- Monotonicity of `interiorDataCube`: if `h₁ ≤ h₂`, then `[h₂, 1 - h₂]^d ⊆ [h₁, 1 - h₁]^d`. -/
theorem interiorDataCube_subset_interiorDataCube (d : ℕ) {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) :
    interiorDataCube d h₂ ⊆ interiorDataCube d h₁ := by
  intro x hx
  rw [interiorDataCube_def, Set.mem_Icc] at hx ⊢
  exact ⟨fun j ↦ hle.trans (hx.1 j), fun j ↦ (hx.2 j).trans (by linarith)⟩

/-- Total degree `|s| = ∑_{j=1}^d s_j` of a multi-index `s : Fin d → ℕ`. -/
def multiIndexDeg {d : ℕ} (s : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, s j

/-- Defining formula for `Statistics.multiIndexDeg`. -/
theorem multiIndexDeg_def {d : ℕ} (s : Fin d → ℕ) : multiIndexDeg s = ∑ j : Fin d, s j := by
  rw [multiIndexDeg]

/-- Multi-index factorial `s! = ∏_{j=1}^d s_j!`. -/
def multiIndexFact {d : ℕ} (s : Fin d → ℕ) : ℕ :=
  ∏ j : Fin d, Nat.factorial (s j)

/-- Defining formula for `Statistics.multiIndexFact`. -/
theorem multiIndexFact_def {d : ℕ} (s : Fin d → ℕ) :
    multiIndexFact s = ∏ j : Fin d, Nat.factorial (s j) := by rw [multiIndexFact]

/-- Multi-index factorials are always at least `1`. -/
theorem one_le_multiIndexFact {d : ℕ} (s : Fin d → ℕ) : 1 ≤ multiIndexFact s := by
  rw [multiIndexFact_def]
  exact Finset.one_le_prod fun j _ ↦ Nat.factorial_pos (s j)

/-- Multivariate monomial `u^s = ∏_{j=1}^d u_j^{s_j}` on `Fin d → ℝ`. -/
def monomialTerm {d : ℕ} (u : Fin d → ℝ) (s : Fin d → ℕ) : ℝ :=
  ∏ j : Fin d, (u j) ^ (s j)

/-- Defining formula for `Statistics.monomialTerm`. -/
theorem monomialTerm_def {d : ℕ} (u : Fin d → ℝ) (s : Fin d → ℕ) :
    monomialTerm u s = ∏ j : Fin d, (u j) ^ (s j) := by rw [monomialTerm]

/-- Finite set of multi-indices `s : Fin d → ℕ` of total degree `|s| ≤ l`. -/
def multiIndexSet (d l : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ range (l + 1)).filter fun s ↦ multiIndexDeg s ≤ l

/-- Defining formula for `Statistics.multiIndexSet`. -/
theorem multiIndexSet_def (d l : ℕ) :
    multiIndexSet d l =
      (Fintype.piFinset fun _ : Fin d ↦ range (l + 1)).filter fun s ↦ multiIndexDeg s ≤ l := by
  rw [multiIndexSet]

/-- Membership characterization for `Statistics.multiIndexSet`. -/
@[simp]
theorem mem_multiIndexSet_iff {d l : ℕ} {s : Fin d → ℕ} :
    s ∈ multiIndexSet d l ↔ multiIndexDeg s ≤ l := by
  rw [multiIndexSet_def, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  have hj : s j ≤ ∑ i : Fin d, s i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (s i)) (Finset.mem_univ j)
  exact hj.trans h

/-- The zero multi-index belongs to `multiIndexSet d l`. -/
theorem zero_mem_multiIndexSet (d l : ℕ) : (0 : Fin d → ℕ) ∈ multiIndexSet d l := by
  rw [mem_multiIndexSet_iff, multiIndexDeg_def]
  simp

/-- Monomial feature vector `U(u) = [u^s / s! : |s| ≤ l]^T`. -/
def polyBasisVec (d l : ℕ) (u : Fin d → ℝ) (s : multiIndexSet d l) : ℝ :=
  monomialTerm u s.1 / (multiIndexFact s.1 : ℝ)

/-- Defining formula for `Statistics.polyBasisVec`. -/
theorem polyBasisVec_def (d l : ℕ) (u : Fin d → ℝ) (s : multiIndexSet d l) :
    polyBasisVec d l u s = monomialTerm u s.1 / (multiIndexFact s.1 : ℝ) := by rw [polyBasisVec]

/-- At `u = 0`, `polyBasisVec d l 0` is the unit basis vector at the zero multi-index. -/
theorem polyBasisVec_zero (d l : ℕ) (s : multiIndexSet d l) :
    polyBasisVec d l 0 s = if s.1 = 0 then 1 else 0 := by
  rw [polyBasisVec_def, monomialTerm_def, multiIndexFact_def]
  by_cases hs : s.1 = 0
  · rw [hs]; simp
  · have hex : ∃ j : Fin d, s.1 j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hs (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hprod : ∏ j : Fin d, ((0 : Fin d → ℝ) j) ^ (s.1 j) = 0 :=
      prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hprod, zero_div]
    simp [hs]

/-- Uniform grid `𝒢_m = {0, 1/m, ..., (m - 1)/m}^d ⊆ [0, 1]^d`. -/
def uniformGrid (d m : ℕ) : Finset (Fin d → ℝ) :=
  Fintype.piFinset fun _ : Fin d ↦ (range m).image fun k : ℕ ↦ (k : ℝ) / (m : ℝ)

/-- Defining formula for `Statistics.uniformGrid`. -/
theorem uniformGrid_def (d m : ℕ) :
    uniformGrid d m =
      Fintype.piFinset fun _ : Fin d ↦ (range m).image fun k : ℕ ↦ (k : ℝ) / (m : ℝ) := by
  rw [uniformGrid]

/-- Cardinality of the uniform grid: `(uniformGrid d m).card = m ^ d` for `0 < m`. -/
theorem card_uniformGrid {d m : ℕ} (hm : 0 < m) : (uniformGrid d m).card = m ^ d := by
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hinj : Set.InjOn (fun k : ℕ ↦ (k : ℝ) / (m : ℝ)) (Finset.range m) := by
    intro a _ b _ hab
    exact Nat.cast_injective ((div_left_inj₀ hm0).1 hab)
  rw [uniformGrid_def, Fintype.card_piFinset]
  simp [card_image_of_injOn hinj]

/-- Every point of `uniformGrid d m` lies in `dataCube d = [0, 1]^d`. -/
theorem uniformGrid_subset_dataCube (d m : ℕ) {u : Fin d → ℝ} (hu : u ∈ uniformGrid d m) :
    u ∈ dataCube d := by
  rw [uniformGrid_def, Fintype.mem_piFinset] at hu
  rw [dataCube_def, Set.mem_Icc]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨k, _, hk_eq⟩ := mem_image.1 (hu j)
    rw [← hk_eq, Pi.zero_apply]
    positivity
  · obtain ⟨k, hk, hk_eq⟩ := mem_image.1 (hu j)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hk
    · rw [← hk_eq, Pi.one_apply, div_le_one (Nat.cast_pos.2 hm)]
      exact Nat.cast_le.2 (Nat.le_of_lt (Finset.mem_range.1 hk))

/-! ### 2. Smoothing Kernels, Design Matrix, Weights, and Polynomial Reproduction -/

/-- A univariate smoothing kernel `K : ℝ → ℝ` satisfies the local-polynomial kernel regularity
conditions with parameters `(Kmin, Kmax, Δ)` if `0 < Kmin ≤ Kmax`, `0 < Δ ≤ 1`,
`0 ≤ K t ≤ Kmax` everywhere, `K t = 0` for `|t| > 1`, and `K t ≥ Kmin` for `|t| ≤ Δ`. -/
def IsLocalPolyKernel (K : ℝ → ℝ) (Kmin Kmax Δ : ℝ) : Prop :=
  0 < Kmin ∧ Kmin ≤ Kmax ∧ 0 < Δ ∧ Δ ≤ 1 ∧
    (∀ t : ℝ, 0 ≤ K t) ∧ (∀ t : ℝ, K t ≤ Kmax) ∧
    (∀ t : ℝ, 1 < |t| → K t = 0) ∧ (∀ t : ℝ, |t| ≤ Δ → Kmin ≤ K t)

/-- Defining formula for `Statistics.IsLocalPolyKernel`. -/
theorem isLocalPolyKernel_def (K : ℝ → ℝ) (Kmin Kmax Δ : ℝ) :
    IsLocalPolyKernel K Kmin Kmax Δ =
      (0 < Kmin ∧ Kmin ≤ Kmax ∧ 0 < Δ ∧ Δ ≤ 1 ∧
        (∀ t : ℝ, 0 ≤ K t) ∧ (∀ t : ℝ, K t ≤ Kmax) ∧
        (∀ t : ℝ, 1 < |t| → K t = 0) ∧ (∀ t : ℝ, |t| ≤ Δ → Kmin ≤ K t)) := by
  rw [IsLocalPolyKernel]

/-- Standard boxcar kernel `K(t) = 1` on `[-1, 1]` and `0` elsewhere. -/
def boxcarKernel (t : ℝ) : ℝ :=
  if |t| ≤ 1 then 1 else 0

/-- Defining formula for `Statistics.boxcarKernel`. -/
theorem boxcarKernel_def (t : ℝ) : boxcarKernel t = if |t| ≤ 1 then 1 else 0 := by
  rw [boxcarKernel]

/-- The boxcar kernel satisfies `IsLocalPolyKernel boxcarKernel 1 1 1`. -/
theorem isLocalPolyKernel_boxcarKernel : IsLocalPolyKernel boxcarKernel 1 1 1 := by
  rw [isLocalPolyKernel_def]
  refine ⟨by norm_num, le_rfl, by norm_num, le_rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [boxcarKernel_def]; split_ifs <;> norm_num
  · rw [boxcarKernel_def]; split_ifs <;> norm_num
  · rw [boxcarKernel_def]; simp [not_le.2 ht]
  · rw [boxcarKernel_def]; simp [ht]

/-- Local polynomial design matrix
`B(x) = (1 / (m * h)^d) * ∑_{y ∈ 𝒢_m} (∏_{j=1}^d K((y_j - x_j)/h)) U((y-x)/h) U((y-x)/h)^T`. -/
def localDesignMatrix (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ) (x : Fin d → ℝ) :
    Matrix (multiIndexSet d l) (multiIndexSet d l) ℝ :=
  (1 / ((m : ℝ) * h) ^ d) • ∑ y ∈ uniformGrid d m,
    (∏ j : Fin d, K ((y j - x j) / h)) •
      vecMulVec (polyBasisVec d l (fun j ↦ (y j - x j) / h))
        (polyBasisVec d l (fun j ↦ (y j - x j) / h))

/-- Defining formula for `Statistics.localDesignMatrix`. -/
theorem localDesignMatrix_def (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ) (x : Fin d → ℝ) :
    localDesignMatrix K d l m h x =
      (1 / ((m : ℝ) * h) ^ d) • ∑ y ∈ uniformGrid d m,
        (∏ j : Fin d, K ((y j - x j) / h)) •
          vecMulVec (polyBasisVec d l (fun j ↦ (y j - x j) / h))
            (polyBasisVec d l (fun j ↦ (y j - x j) / h)) := by rw [localDesignMatrix]

/-- Interpolation weight vector `w_y(x)` for `y ∈ 𝒢_m`. -/
def localPolyWeightVec (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ) (x y : Fin d → ℝ) :
    multiIndexSet d l → ℝ :=
  ((1 / ((m : ℝ) * h) ^ d) * ∏ j : Fin d, K ((y j - x j) / h)) •
    ((localDesignMatrix K d l m h x)⁻¹.mulVec (polyBasisVec d l (fun j ↦ (y j - x j) / h)))

/-- Defining formula for `Statistics.localPolyWeightVec`. -/
theorem localPolyWeightVec_def (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ) (x y : Fin d → ℝ) :
    localPolyWeightVec K d l m h x y =
      ((1 / ((m : ℝ) * h) ^ d) * ∏ j : Fin d, K ((y j - x j) / h)) •
        ((localDesignMatrix K d l m h x)⁻¹.mulVec
          (polyBasisVec d l (fun j ↦ (y j - x j) / h))) := by rw [localPolyWeightVec]

/-- Scalar local polynomial interpolation weight `w_y^⋆(x) = [w_y(x)]_{s = 0}`. -/
def localPolyWeight (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ) (x y : Fin d → ℝ) : ℝ :=
  localPolyWeightVec K d l m h x y ⟨0, zero_mem_multiIndexSet d l⟩

/-- Defining formula for `Statistics.localPolyWeight`. -/
theorem localPolyWeight_def (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ) (x y : Fin d → ℝ) :
    localPolyWeight K d l m h x y =
      localPolyWeightVec K d l m h x y ⟨0, zero_mem_multiIndexSet d l⟩ := by rw [localPolyWeight]

/-- Coordinate-wise local polynomial approximator `φ̂(x) = ∑_{y ∈ 𝒢_m} φ(y) * w_y^⋆(x)`. -/
def localPolyApprox (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ y ∈ uniformGrid d m, φ y * localPolyWeight K d l m h x y

/-- Defining formula for `Statistics.localPolyApprox`. -/
theorem localPolyApprox_def (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    localPolyApprox K d l m h φ x =
      ∑ y ∈ uniformGrid d m, φ y * localPolyWeight K d l m h x y := by rw [localPolyApprox]

/-- **Exact polynomial reproduction:** whenever `IsUnit (localDesignMatrix K d l m h x).det`,
the local polynomial interpolator reproduces every polynomial of total degree `≤ l`
(and in particular constants, so `∑_{y ∈ 𝒢_m} w_y^⋆(x) = 1`). -/
theorem localPolyApprox_poly_eq {K : ℝ → ℝ} {d l m : ℕ} {h : ℝ} {x : Fin d → ℝ}
    (hdet : IsUnit (localDesignMatrix K d l m h x).det)
    (c : multiIndexSet d l → ℝ) :
    localPolyApprox K d l m h
      (fun y ↦ ∑ s : multiIndexSet d l, c s * polyBasisVec d l (fun j ↦ (y j - x j) / h) s) x =
      ∑ s : multiIndexSet d l, c s * polyBasisVec d l 0 s := by
  set B := localDesignMatrix K d l m h x
  have hinv : B⁻¹ * B = 1 := nonsing_inv_mul B hdet
  have hmoment : ∀ r : multiIndexSet d l,
      ∑ y ∈ uniformGrid d m,
        polyBasisVec d l (fun j ↦ (y j - x j) / h) r * localPolyWeight K d l m h x y =
        polyBasisVec d l 0 r := by
    intro r
    set s₀ : multiIndexSet d l := ⟨0, zero_mem_multiIndexSet d l⟩
    have hentry := congrFun (congrFun hinv s₀) r
    rw [Matrix.one_apply] at hentry
    have hif : (if s₀ = r then (1 : ℝ) else 0) = if r.1 = 0 then 1 else 0 := by
      congr 1
      exact propext ⟨fun h ↦ (congrArg Subtype.val h).symm,
        fun h ↦ Subtype.ext h.symm⟩
    rw [hif] at hentry
    have hsum_entry : (B⁻¹ * B) s₀ r =
        ∑ y ∈ uniformGrid d m,
          polyBasisVec d l (fun j ↦ (y j - x j) / h) r * localPolyWeight K d l m h x y := by
      rw [Matrix.mul_apply]
      simp only [B, localDesignMatrix_def, localPolyWeight_def, localPolyWeightVec_def,
        Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Matrix.mulVec, dotProduct,
        smul_eq_mul, Pi.smul_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      refine sum_congr rfl fun k _ ↦ by ring
    rw [polyBasisVec_zero]
    exact hsum_entry.symm.trans hentry
  rw [localPolyApprox_def]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, hmoment s]

end Statistics

end
