module

public import PaperLib.NumberTheory.Automorphic.ShimuraConfluentFunction
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Cyclotomic Algebraicity and Bounded Denominators of Hermitian Siegel-Eisenstein Series

Arithmetic theory of Fourier coefficients of holomorphic Hermitian Siegel-Eisenstein series on
$U(r, r)$ ($r \ge 2$) over CM quadratic extensions, following Braun (1949), Shimura (1982, 1997,
Thms. 16.2 and 17.7), Hironaka's local polynomials, and Harris's cyclotomic reciprocity framework.

## Main declarations
* `Automorphic.SiegelFourierAlgebraicity.SiegelEisensteinWeight`,
  `Automorphic.SiegelFourierAlgebraicity.HermitianFourierIndex`,
  `Automorphic.SiegelFourierAlgebraicity.HironakaLocalFactor`,
  `Automorphic.SiegelFourierAlgebraicity.HermitianLocalDecomposition`,
  `Automorphic.SiegelFourierAlgebraicity.GlobalBernoulliFactor`,
  `Automorphic.SiegelFourierAlgebraicity.HasBoundedCyclotomicDenom`,
  `Automorphic.SiegelFourierAlgebraicity.holomorphicSiegelFourierTerm`.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Automorphic.SiegelFourierAlgebraicity
open Automorphic.ShimuraConfluentFunction

/-! ### Convergent Weight Range and Weil Threshold on Unitary $U(r, r)$ -/

/-- Weil's absolute convergence threshold `2 * r` on the Hermitian unitary group `U(r, r)`. -/
def weilConvergenceThreshold (r : ℕ) : ℕ := 2 * r
@[scoped simp]
theorem weilConvergenceThreshold_apply (r : ℕ) : weilConvergenceThreshold r = 2 * r := by rfl
/-- Unitary convergence threshold `2 * r` strictly exceeds symplectic `r + 1` for `r ≥ 2`. -/
theorem unitary_threshold_gt_symplectic_threshold {r : ℕ} (hr : 2 ≤ r) :
    r + 1 < weilConvergenceThreshold r := by
  rw [weilConvergenceThreshold_apply]
  omega
/-- Weight and base-field invariants `(k, D_{E/F}, [F : ℚ])` for Hermitian Eisenstein series. -/
structure SiegelEisensteinWeight (r : ℕ) where
  /-- Parallel scalar holomorphic weight `k` of the Hermitian Eisenstein series. -/
  scalarWeight : ℕ
  /-- Norm `N_{F/ℚ}(𝔡_{E/F}) ≥ 2` of the relative CM discriminant ideal. -/
  cmDiscriminant : ℕ
  /-- Degree `[F : ℚ] ≥ 1` of the totally real base number field `F`. -/
  degreeBaseField : ℕ
/-- Extensionality for `SiegelEisensteinWeight`. -/
@[scoped ext] theorem SiegelEisensteinWeight.ext {r : ℕ} {W₁ W₂ : SiegelEisensteinWeight r}
    (h₁ : W₁.scalarWeight = W₂.scalarWeight) (h₂ : W₁.cmDiscriminant = W₂.cmDiscriminant)
    (h₃ : W₁.degreeBaseField = W₂.degreeBaseField) : W₁ = W₂ :=
  match W₁, W₂, h₁, h₂, h₃ with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Archimedean determinant exponent `k - r` in the Gamma-normalized Fourier expansion. -/
def SiegelEisensteinWeight.archimedeanShift {r : ℕ} (W : SiegelEisensteinWeight r) : ℕ :=
  W.scalarWeight - r
@[scoped simp]
theorem SiegelEisensteinWeight.archimedeanShift_apply {r : ℕ} (W : SiegelEisensteinWeight r) :
    W.archimedeanShift = W.scalarWeight - r := by rfl
/-- Total parallel archimedean shift `[F : ℚ] * (k - r)` across real places of `F`. -/
def SiegelEisensteinWeight.hilbertShift {r : ℕ} (W : SiegelEisensteinWeight r) : ℕ :=
  W.degreeBaseField * (W.scalarWeight - r)
/-- Rank-`r` relative CM discriminant lattice norm `D_{E/F} ^ r`. -/
def SiegelEisensteinWeight.discLatticeNorm {r : ℕ} (W : SiegelEisensteinWeight r) : ℕ :=
  W.cmDiscriminant ^ r
/-- Convergent Hermitian Eisenstein weight: `2 ≤ r`, `2r < k`, `1 < D_{E/F}`, `1 ≤ [F : ℚ]`. -/
def IsConvergentHermitianWeight {r : ℕ} (W : SiegelEisensteinWeight r) : Prop :=
  2 ≤ r ∧ 2 * r < W.scalarWeight ∧ 1 < W.cmDiscriminant ∧ 1 ≤ W.degreeBaseField
private lemma IsConvergentHermitianWeight.rank_lt_weight {r : ℕ} {W : SiegelEisensteinWeight r}
    (hW : IsConvergentHermitianWeight W) : r < W.scalarWeight := by
  have h1 : 2 ≤ r := hW.1
  have h2 : 2 * r < W.scalarWeight := hW.2.1
  omega
/-- Archimedean shift bounds `r < k - r`, `0 < k - r`, and `(k : ℤ) - r = ↑(k - r)`. -/
theorem IsConvergentHermitianWeight.archimedeanShift_bounds {r : ℕ}
    {W : SiegelEisensteinWeight r} (hW : IsConvergentHermitianWeight W) :
    r < W.archimedeanShift ∧ 0 < W.archimedeanShift ∧
      (W.scalarWeight : ℤ) - (r : ℤ) = (W.archimedeanShift : ℤ) := by
  rw [SiegelEisensteinWeight.archimedeanShift_apply]
  have h1 : 2 ≤ r := hW.1
  have h2 : 2 * r < W.scalarWeight := hW.2.1
  exact ⟨by omega, by omega, by omega⟩
/-- Positivity bounds `r < [F : ℚ] * (k - r)` and `4 ≤ D_{E/F} ^ r` for any convergent weight. -/
theorem IsConvergentHermitianWeight.hilbertShift_bounds {r : ℕ}
    {W : SiegelEisensteinWeight r} (hW : IsConvergentHermitianWeight W) :
    r < W.hilbertShift ∧ 4 ≤ W.discLatticeNorm := by
  have hshift : r < W.scalarWeight - r := (hW.archimedeanShift_bounds).1
  have hmul : W.scalarWeight - r ≤ W.degreeBaseField * (W.scalarWeight - r) :=
    Nat.le_mul_of_pos_left _ hW.2.2.2
  have hpow : 2 ^ 2 ≤ W.cmDiscriminant ^ r :=
    le_trans (Nat.pow_le_pow_left hW.2.2.1 2)
      (Nat.pow_le_pow_right (lt_trans zero_lt_one hW.2.2.1) hW.1)
  exact ⟨lt_of_lt_of_le hshift hmul, hpow⟩
/-- Concrete weight-`6` Gaussian Hermitian Eisenstein parameters on `U(2, 2)` over `ℚ(i) / ℚ`. -/
def gaussianWeightRankTwo : SiegelEisensteinWeight 2 :=
  { scalarWeight := 6, cmDiscriminant := 4, degreeBaseField := 1 }
/-- Concrete weight-`8` Hermitian Eisenstein parameters on `U(2, 2)` over a quadratic base. -/
def octicWeightRankTwo : SiegelEisensteinWeight 2 :=
  { scalarWeight := 8, cmDiscriminant := 7, degreeBaseField := 2 }
/-- Concrete weight-`8` Hermitian Eisenstein parameters on `U(3, 3)` over a cubic base field. -/
def hermitianWeightRankThree : SiegelEisensteinWeight 3 :=
  { scalarWeight := 8, cmDiscriminant := 11, degreeBaseField := 3 }
/-- Boundary weight-`4` parameters `k = 2r` on `U(2, 2)` sitting at Weil's convergence wall. -/
def boundaryWeightRankTwo : SiegelEisensteinWeight 2 :=
  { scalarWeight := 4, cmDiscriminant := 5, degreeBaseField := 1 }
/-- Producer certifying `IsConvergentHermitianWeight` for `gaussianWeightRankTwo`. -/
theorem isConvergentHermitianWeight_gaussianWeightRankTwo :
    IsConvergentHermitianWeight gaussianWeightRankTwo := by
  simp [IsConvergentHermitianWeight, gaussianWeightRankTwo]

/-! ### Imaginary-Quadratic CM Orders and Nondegenerate Integral Hermitian Lattice Indices -/

/-- Imaginary-quadratic generator `τ ∈ ℂ` with `Im τ ≠ 0`, even trace, and integer norm. -/
def IsCMOrderGenerator (τ : ℂ) : Prop :=
  τ.im ≠ 0 ∧ ∃ s n : ℤ, τ + star τ = 2 * (s : ℂ) ∧ τ * star τ = (n : ℂ)
/-- The Gaussian imaginary unit `i ∈ ℂ` generates the CM order `ℤ[i]`. -/
theorem isCMOrderGenerator_I : IsCMOrderGenerator Complex.I :=
  ⟨by simp, 0, 1, by simp, by simp⟩
/-- Membership of `z ∈ ℂ` in the quadratic lattice `ℤ + ℤ · τ`. -/
def InCMOrder (τ z : ℂ) : Prop := ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * τ
@[scoped simp] theorem inCMOrder_zero (τ : ℂ) : InCMOrder τ 0 := ⟨0, 0, by simp⟩
@[scoped simp] theorem inCMOrder_one (τ : ℂ) : InCMOrder τ 1 := ⟨1, 0, by simp⟩
private lemma inCMOrder_intCast (τ : ℂ) (m : ℤ) : InCMOrder τ (m : ℂ) := ⟨m, 0, by simp⟩
private lemma inCMOrder_natCast (τ : ℂ) (n : ℕ) : InCMOrder τ (n : ℂ) := ⟨(n : ℤ), 0, by simp⟩
private lemma inCMOrder_add {τ z₁ z₂ : ℂ} (hz₁ : InCMOrder τ z₁) (hz₂ : InCMOrder τ z₂) :
    InCMOrder τ (z₁ + z₂) := by
  obtain ⟨a₁, b₁, rfl⟩ := hz₁
  obtain ⟨a₂, b₂, rfl⟩ := hz₂
  refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
  push_cast
  ring
private lemma cmGenerator_star_and_sq {τ : ℂ} (hτ : IsCMOrderGenerator τ) :
    ∃ s n : ℤ, star τ = 2 * (s : ℂ) - τ ∧ τ ^ 2 = 2 * (s : ℂ) * τ - (n : ℂ) := by
  obtain ⟨_, s, n, htr, hnm⟩ := hτ
  have hstar : star τ = 2 * (s : ℂ) - τ := by linear_combination htr
  have hmul : τ * (2 * (s : ℂ) - τ) = (n : ℂ) := by rw [← hstar, hnm]
  exact ⟨s, n, hstar, by linear_combination -hmul⟩
private lemma inCMOrder_conj {τ z : ℂ} (hτ : IsCMOrderGenerator τ) (hz : InCMOrder τ z) :
    InCMOrder τ (star z) := by
  obtain ⟨s, _, hstar, _⟩ := cmGenerator_star_and_sq hτ
  obtain ⟨a, b, rfl⟩ := hz
  refine ⟨a + 2 * b * s, -b, ?_⟩
  have hst : star ((a : ℂ) + (b : ℂ) * τ) = (a : ℂ) + (b : ℂ) * star τ := by
    simp only [star_add, star_mul, star_intCast]
    ring
  rw [hst, hstar]
  push_cast
  ring
private lemma inCMOrder_mul {τ z₁ z₂ : ℂ} (hτ : IsCMOrderGenerator τ)
    (hz₁ : InCMOrder τ z₁) (hz₂ : InCMOrder τ z₂) : InCMOrder τ (z₁ * z₂) := by
  obtain ⟨s, n, _, hsq⟩ := cmGenerator_star_and_sq hτ
  obtain ⟨a₁, b₁, rfl⟩ := hz₁
  obtain ⟨a₂, b₂, rfl⟩ := hz₂
  refine ⟨a₁ * a₂ - b₁ * b₂ * n, a₁ * b₂ + b₁ * a₂ + 2 * b₁ * b₂ * s, ?_⟩
  have hexp : ((a₁ : ℂ) + (b₁ : ℂ) * τ) * ((a₂ : ℂ) + (b₂ : ℂ) * τ) =
      (a₁ : ℂ) * (a₂ : ℂ) + ((a₁ : ℂ) * (b₂ : ℂ) + (b₁ : ℂ) * (a₂ : ℂ)) * τ +
        (b₁ : ℂ) * (b₂ : ℂ) * τ ^ 2 := by ring
  rw [hexp, hsq]
  push_cast
  ring
private lemma inCMOrder_finset_sum {ι : Type*} (τ : ℂ) (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, InCMOrder τ (f i)) : InCMOrder τ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inCMOrder_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
private lemma inCMOrder_finset_prod {ι : Type*} {τ : ℂ} (hτ : IsCMOrderGenerator τ)
    (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, InCMOrder τ (f i)) : InCMOrder τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact inCMOrder_mul hτ (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
private lemma inCMOrder_det {r : ℕ} {τ : ℂ} (hτ : IsCMOrderGenerator τ)
    (M : Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i j : Fin r, InCMOrder τ (M i j)) :
    InCMOrder τ M.det := by
  rw [Matrix.det_apply]
  refine inCMOrder_finset_sum τ Finset.univ _ (fun σ _ ↦ ?_)
  have hprod : InCMOrder τ (∏ i : Fin r, M (σ i) i) :=
    inCMOrder_finset_prod hτ Finset.univ _ (fun i _ ↦ hM (σ i) i)
  simpa [Units.smul_def, zsmul_eq_mul] using inCMOrder_mul hτ (inCMOrder_intCast τ _) hprod
private lemma inCMOrder_eq_intCast_of_im_zero {τ z : ℂ} (hτ : τ.im ≠ 0)
    (hz : InCMOrder τ z) (him : z.im = 0) : ∃ m : ℤ, z = (m : ℂ) := by
  obtain ⟨a, b, rfl⟩ := hz
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    zero_mul, zero_add, add_zero] at him
  have hb : b = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hτ)
  exact ⟨a, by simp [hb]⟩
private lemma inCMOrder_trace_half_integral {τ w z : ℂ} (hτ : IsCMOrderGenerator τ)
    (hw : InCMOrder τ w) (h2z : InCMOrder τ (2 * z)) :
    ∃ m : ℤ, w * z + star w * star z = (m : ℂ) := by
  obtain ⟨s, n, hstar, hsq⟩ := cmGenerator_star_and_sq hτ
  obtain ⟨a, b, rfl⟩ := hw
  obtain ⟨c, d, hcd⟩ := h2z
  have hz : z = ((c : ℂ) + (d : ℂ) * τ) / 2 := by linear_combination hcd / 2
  have hsz : star z = ((c : ℂ) + (d : ℂ) * star τ) / 2 := by
    rw [hz]
    simp only [div_eq_mul_inv, star_mul, star_add, star_intCast, star_inv₀, star_ofNat]
    ring
  have hsw : star ((a : ℂ) + (b : ℂ) * τ) = (a : ℂ) + (b : ℂ) * star τ := by
    simp only [star_add, star_mul, star_intCast]
    ring
  refine ⟨a * c + (a * d + b * c) * s + b * d * (2 * s ^ 2 - n), ?_⟩
  rw [hsw, hsz, hz, hstar]
  push_cast
  linear_combination (b : ℂ) * (d : ℂ) * hsq
/-- Hermitian Fourier lattice index `(B, τ, det(2B))` on `U(r, r)`. -/
structure HermitianFourierIndex (r : ℕ) where
  /-- Underlying `r × r` complex matrix representing the Hermitian form `B`. -/
  matrix : Matrix (Fin r) (Fin r) ℂ
  /-- Imaginary-quadratic generator `τ ∈ ℂ` of the CM ring `ℤ[τ]`. -/
  cmGenerator : ℂ
  /-- Positive integer determinant norm `det(2B)` of the scaled lattice matrix. -/
  scaledDetNorm : ℕ
/-- Extensionality for `HermitianFourierIndex`. -/
@[scoped ext] theorem HermitianFourierIndex.ext {r : ℕ} {B₁ B₂ : HermitianFourierIndex r}
    (h₁ : B₁.matrix = B₂.matrix) (h₂ : B₁.cmGenerator = B₂.cmGenerator)
    (h₃ : B₁.scaledDetNorm = B₂.scaledDetNorm) : B₁ = B₂ :=
  match B₁, B₂, h₁, h₂, h₃ with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Trace-dual half-integrality over `ℤ[τ]`: integer diagonal and `2 M_{ij} ∈ ℤ[τ]`. -/
def IsTraceDualCMMatrix {r : ℕ} (τ : ℂ) (M : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  IsCMOrderGenerator τ ∧ (∀ i : Fin r, ∃ m : ℤ, M i i = (m : ℂ)) ∧
    ∀ i j : Fin r, InCMOrder τ (2 * M i j)
/-- Positive-definite trace-dual half-integral Hermitian index `B ∈ Herm_r(𝒪)^+` (`r ≥ 2`). -/
def IsIntegralPosDefHermitian {r : ℕ} (B : HermitianFourierIndex r) : Prop :=
  2 ≤ r ∧ B.matrix.PosDef ∧ 0 < B.scaledDetNorm ∧
    ((2 : ℂ) • B.matrix).det = (B.scaledDetNorm : ℂ) ∧
    IsTraceDualCMMatrix B.cmGenerator B.matrix
private lemma posDef_nat_smul {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.PosDef)
    {p : ℕ} (hp : 0 < p) : ((p : ℂ) • M).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul, star_natCast]
    have hHer : star (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.1 i) j
    rw [hHer, mul_comm]
  · have hpC : (0 : ℂ) < (p : ℂ) := by
      rw [Complex.pos_iff]
      exact ⟨by exact_mod_cast hp, by simp⟩
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ((p : ℂ) • M) i j * xj) =
          (p : ℂ) * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr (fun i _ ↦ Finsupp.sum_congr (fun j _ ↦ ?_))
      ring
    rw [hsum]
    exact mul_pos hpC (hM.2 hx)
/-- For positive-definite `M` with `2 M_{ij} ∈ ℤ[τ]`, `det(2 • M)` is a positive integer. -/
theorem exists_pos_nat_det_two_smul_of_posDef {r : ℕ} {τ : ℂ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hτ : IsCMOrderGenerator τ) (hM : M.PosDef) (h2M : ∀ i j : Fin r, InCMOrder τ (2 * M i j)) :
    ∃ N : ℕ, 0 < N ∧ ((2 : ℂ) • M).det = (N : ℂ) := by
  have h2Pos : ((2 : ℂ) • M).PosDef := by simpa using posDef_nat_smul hM (show 0 < 2 by omega)
  have hdetPos : (0 : ℂ) < ((2 : ℂ) • M).det := h2Pos.det_pos
  rw [Complex.pos_iff] at hdetPos
  have hInOrder : InCMOrder τ ((2 : ℂ) • M).det :=
    inCMOrder_det hτ ((2 : ℂ) • M) (fun i j ↦ h2M i j)
  obtain ⟨m, hm⟩ := inCMOrder_eq_intCast_of_im_zero hτ.1 hInOrder hdetPos.2.symm
  have hre : (0 : ℝ) < (m : ℝ) := by
    have h1 := hdetPos.1
    rw [hm] at h1
    simpa using h1
  have hm_pos : 0 < m := Int.cast_pos.mp hre
  refine ⟨m.toNat, by omega, ?_⟩
  have hm_nat : ((m.toNat : ℤ) : ℂ) = (m : ℂ) := by
    congr 1
    omega
  rw [hm]
  exact hm_nat.symm
/-- Congruence action `B ↦ Uᴴ * B * U` of `M_r(ℂ)` on `r × r` Hermitian matrices. -/
def congruenceMatrixAct {r : ℕ} (U B : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Uᴴ * B * U
@[scoped simp] theorem congruenceMatrixAct_one {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) :
    congruenceMatrixAct 1 B = B := by simp [congruenceMatrixAct]
/-- Under congruence `B ↦ Uᴴ * B * U`, the determinant transforms by `|det U|² = normSq(det U)`. -/
theorem det_congruenceMatrixAct {r : ℕ} (U B : Matrix (Fin r) (Fin r) ℂ) :
    (congruenceMatrixAct U B).det = (Complex.normSq U.det : ℂ) * B.det := by
  rw [congruenceMatrixAct, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hnorm : star U.det * U.det = (Complex.normSq U.det : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hassoc : star U.det * B.det * U.det = (star U.det * U.det) * B.det := by ring
  rw [hassoc, hnorm]
/-- Predicate asserting that `U ∈ M_r(ℤ[τ])` is unimodular over the CM order `ℤ[τ]`. -/
def IsUnimodularCMMatrix {r : ℕ} (τ : ℂ) (U : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  (∀ i j : Fin r, InCMOrder τ (U i j)) ∧ Complex.normSq U.det = 1
/-- The identity matrix `1 ∈ M_r(ℂ)` is unimodular over every quadratic lattice `ℤ[τ]`. -/
theorem isUnimodularCMMatrix_one {r : ℕ} (τ : ℂ) :
    IsUnimodularCMMatrix τ (1 : Matrix (Fin r) (Fin r) ℂ) := by
  refine ⟨fun i j ↦ ?_, by simp⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]
private lemma IsUnimodularCMMatrix.isUnit_det {r : ℕ} {τ : ℂ} {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : IsUnimodularCMMatrix τ U) : IsUnit U.det := by
  refine Ne.isUnit (fun h0 ↦ ?_)
  have hn : Complex.normSq U.det = 0 := by rw [h0, Complex.normSq_zero]
  linarith [hU.2]
/-- Unimodular congruence action of `U ∈ GL_r(ℤ[τ])` on a `HermitianFourierIndex`. -/
def HermitianFourierIndex.unimodularAct {r : ℕ} (U : Matrix (Fin r) (Fin r) ℂ)
    (B : HermitianFourierIndex r) : HermitianFourierIndex r :=
  { matrix := congruenceMatrixAct U B.matrix, cmGenerator := B.cmGenerator,
    scaledDetNorm := B.scaledDetNorm }
/-- Positive integer scalar action `B ↦ p • B` on a `HermitianFourierIndex`. -/
def scaleHermitianIndex {r : ℕ} (p : ℕ) (B : HermitianFourierIndex r) : HermitianFourierIndex r :=
  { matrix := (p : ℂ) • B.matrix, cmGenerator := B.cmGenerator,
    scaledDetNorm := p ^ r * B.scaledDetNorm }
/-- Scaling by `p ≥ 1` preserves `IsIntegralPosDefHermitian` and scales `det(2B)` by `p ^ r`. -/
theorem IsIntegralPosDefHermitian.scale {r : ℕ} {B : HermitianFourierIndex r} {p : ℕ}
    (hB : IsIntegralPosDefHermitian B) (hp : 0 < p) :
    IsIntegralPosDefHermitian (scaleHermitianIndex p B) := by
  obtain ⟨hr, hPos, hNormPos, hDet2, hτ, hDiag, hHalf⟩ := hB
  have hpPos : ((p : ℂ) • B.matrix).PosDef := posDef_nat_smul hPos hp
  have hpDet2 : ((2 : ℂ) • ((p : ℂ) • B.matrix)).det = ((p ^ r * B.scaledDetNorm : ℕ) : ℂ) := by
    have hcomm : (2 : ℂ) • ((p : ℂ) • B.matrix) = (p : ℂ) • ((2 : ℂ) • B.matrix) := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcomm, Matrix.det_smul, Fintype.card_fin, hDet2]
    push_cast
    ring
  refine ⟨hr, hpPos, Nat.mul_pos (Nat.pow_pos hp) hNormPos, hpDet2, hτ, fun i ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hDiag i
    refine ⟨(p : ℤ) * m, ?_⟩
    simp only [scaleHermitianIndex, Matrix.smul_apply, smul_eq_mul, hm]
    push_cast
    ring
  · simp only [scaleHermitianIndex, Matrix.smul_apply, smul_eq_mul]
    have heq : 2 * ((p : ℂ) * B.matrix i j) = (p : ℂ) * (2 * B.matrix i j) := by ring
    rw [heq]
    exact inCMOrder_mul hτ (inCMOrder_natCast B.cmGenerator p) (hHalf i j)
private lemma exists_intCast_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ x ∈ s, ∃ m : ℤ, f x = (m : ℂ)) : ∃ m : ℤ, ∑ x ∈ s, f x = (m : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨m₁, hm₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨m₂, hm₂⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    refine ⟨m₁ + m₂, ?_⟩
    rw [hm₁, hm₂]
    push_cast
    ring
/-- Unimodular `GL_r(ℤ[τ])`-congruence preserves `IsIntegralPosDefHermitian` and `det(2B)`. -/
theorem IsIntegralPosDefHermitian.unimodularAct {r : ℕ} {B : HermitianFourierIndex r}
    {U : Matrix (Fin r) (Fin r) ℂ} (hB : IsIntegralPosDefHermitian B)
    (hU : IsUnimodularCMMatrix B.cmGenerator U) :
    IsIntegralPosDefHermitian (B.unimodularAct U) := by
  obtain ⟨hr, hPos, hNormPos, hDet2, hτ, hDiag, hHalf⟩ := hB
  have hUnitU : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr hU.isUnit_det
  have hCongPos : (congruenceMatrixAct U B.matrix).PosDef := by
    rw [congruenceMatrixAct, ← Matrix.star_eq_conjTranspose]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hUnitU).mpr hPos
  have hCongDet2 : ((2 : ℂ) • congruenceMatrixAct U B.matrix).det = (B.scaledDetNorm : ℂ) := by
    have hsmul : (2 : ℂ) • congruenceMatrixAct U B.matrix =
        congruenceMatrixAct U ((2 : ℂ) • B.matrix) := by simp [congruenceMatrixAct]
    rw [hsmul, det_congruenceMatrixAct, hU.2, Complex.ofReal_one, one_mul, hDet2]
  have hCongHalf : ∀ i j : Fin r,
      InCMOrder B.cmGenerator (2 * (congruenceMatrixAct U B.matrix) i j) := by
    intro i j
    simp only [congruenceMatrixAct, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    refine inCMOrder_finset_sum B.cmGenerator Finset.univ _ (fun k _ ↦ ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine inCMOrder_finset_sum B.cmGenerator Finset.univ _ (fun l _ ↦ ?_)
    have heq : 2 * (star (U l i) * B.matrix l k * U k j) =
        star (U l i) * (2 * B.matrix l k) * U k j := by ring
    rw [heq]
    exact inCMOrder_mul hτ (inCMOrder_mul hτ (inCMOrder_conj hτ (hU.1 l i)) (hHalf l k)) (hU.1 k j)
  have hCongDiag : ∀ i : Fin r, ∃ m : ℤ, (congruenceMatrixAct U B.matrix) i i = (m : ℂ) := by
    intro i
    have hHerm : B.matrix.IsHermitian := hPos.isHermitian
    have hQuad : ∀ s : Finset (Fin r),
        ∃ m : ℤ, (∑ k ∈ s, ∑ j ∈ s, star (U j i) * B.matrix j k * U k i) = (m : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert a t ha ih =>
        have hstep : (∑ k ∈ insert a t, ∑ j ∈ insert a t, star (U j i) * B.matrix j k * U k i) =
              B.matrix a a * (star (U a i) * U a i) +
                (∑ k ∈ t, ((star (U a i) * U k i) * B.matrix a k +
                  star (star (U a i) * U k i) * star (B.matrix a k))) +
                (∑ k ∈ t, ∑ j ∈ t, star (U j i) * B.matrix j k * U k i) := by
          have hinner : (∑ k ∈ t, ∑ j ∈ insert a t, star (U j i) * B.matrix j k * U k i) =
              (∑ k ∈ t, star (U a i) * B.matrix a k * U k i) +
                (∑ k ∈ t, ∑ j ∈ t, star (U j i) * B.matrix j k * U k i) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun k _ ↦ Finset.sum_insert ha)
          have hpair : (∑ j ∈ t, star (U j i) * B.matrix j a * U a i) +
              (∑ k ∈ t, star (U a i) * B.matrix a k * U k i) =
              ∑ k ∈ t, ((star (U a i) * U k i) * B.matrix a k +
                star (star (U a i) * U k i) * star (B.matrix a k)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun k _ ↦ ?_)
            have hBak : B.matrix k a = star (B.matrix a k) := by
              simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hHerm k) a).symm
            rw [hBak]
            simp only [star_mul, star_star]
            ring
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hinner, ← hpair]
          ring
        obtain ⟨m₁, hm₁⟩ := hDiag a
        have hnormIn : InCMOrder B.cmGenerator (star (U a i) * U a i) :=
          inCMOrder_mul hτ (inCMOrder_conj hτ (hU.1 a i)) (hU.1 a i)
        have hnormIm : (star (U a i) * U a i).im = 0 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
        obtain ⟨m₂, hm₂⟩ := inCMOrder_eq_intCast_of_im_zero hτ.1 hnormIn hnormIm
        obtain ⟨m₃, hm₃⟩ := exists_intCast_finset_sum t
          (fun k ↦ (star (U a i) * U k i) * B.matrix a k +
            star (star (U a i) * U k i) * star (B.matrix a k))
          (fun k _ ↦ inCMOrder_trace_half_integral hτ
            (inCMOrder_mul hτ (inCMOrder_conj hτ (hU.1 a i)) (hU.1 k i)) (hHalf a k))
        obtain ⟨m₄, hm₄⟩ := ih
        refine ⟨m₁ * m₂ + m₃ + m₄, ?_⟩
        rw [hstep, hm₁, hm₂, hm₃, hm₄]
        push_cast
        ring
    simpa [congruenceMatrixAct, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      using hQuad Finset.univ
  exact ⟨hr, hCongPos, hNormPos, hCongDet2, hτ, hCongDiag, hCongHalf⟩
/-- Concrete non-diagonal Gaussian Hermitian lattice index on `U(2, 2)` with `det(2B) = 14`. -/
noncomputable def gaussianIndexRankTwo : HermitianFourierIndex 2 :=
  { matrix := Matrix.of ![![1, (1 + Complex.I) / 2], ![(1 - Complex.I) / 2, 4]],
    cmGenerator := Complex.I, scaledDetNorm := 14 }
/-- Concrete non-diagonal Hermitian lattice index on `U(2, 2)` over `ℤ[2i]` with `det(2B) = 72`. -/
def octicIndexRankTwo : HermitianFourierIndex 2 :=
  { matrix := Matrix.of ![![2, 2 * Complex.I], ![-2 * Complex.I, 11]],
    cmGenerator := 2 * Complex.I, scaledDetNorm := 72 }
/-- Concrete non-diagonal Hermitian lattice index on `U(3, 3)` over `ℤ[1 + i]` (`det(2B) = 40`). -/
noncomputable def hermitianIndexRankThree : HermitianFourierIndex 3 :=
  { matrix := Matrix.of ![![1, (1 + Complex.I) / 2, 0], ![(1 - Complex.I) / 2, 3, 0], ![0, 0, 2]],
    cmGenerator := 1 + Complex.I, scaledDetNorm := 40 }
/-- Degenerate rank-`2` Hermitian matrix `[[1, 1], [1, 1]]` of determinant `0`. -/
def singularIndexRankTwo : HermitianFourierIndex 2 :=
  { matrix := Matrix.of ![![1, 1], ![1, 1]], cmGenerator := 3 * Complex.I, scaledDetNorm := 1 }
/-- Non-identity rank-`2` unimodular shear matrix `[[1, i], [0, 1]]` over `ℤ[i]`. -/
def gaussianShearUnimod2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 1]]
/-- Non-identity rank-`3` unimodular upper-triangular matrix over `ℤ[1 + i]`. -/
def eisensteinShearUnimod3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 1 + Complex.I, 0], ![0, 1, 1], ![0, 0, 1]]

/-! ### Hironaka-Siegel Local Representation Polynomials and Exact Denominator Cancellation -/

/-- Evaluates an integer polynomial `P ∈ ℤ[X]` in `ℚ` at the integer power `q ^ z` (`z ∈ ℤ`). -/
noncomputable def evalPolyAtZPow (P : Polynomial ℤ) (q : ℕ) (z : ℤ) : ℚ :=
  (P.map (Int.castRingHom ℚ)).eval ((q : ℚ) ^ z)
@[scoped simp]
theorem evalPolyAtZPow_one (q : ℕ) (z : ℤ) : evalPolyAtZPow 1 q z = 1 := by simp [evalPolyAtZPow]
/-- Degree-cleared integer `∑_{j=0}^{deg P} coeff(P, j) * q^{s * (deg P - j)}`. -/
def clearedPolyInt (P : Polynomial ℤ) (q s : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (q : ℤ) ^ (s * (P.natDegree - j))
/-- Clearing `P(q^{-s})` (`P ∈ ℤ[X]`, `2 ≤ q`) by `q^{s * deg P}` yields an exact integer. -/
theorem pow_natDegree_mul_evalPolyAtNegPow_eq_intCast (P : Polynomial ℤ) {q : ℕ} (hq : 2 ≤ q)
    (s : ℕ) :
    (q : ℚ) ^ (s * P.natDegree) * evalPolyAtZPow P q (-(s : ℤ)) = (clearedPolyInt P q s : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [evalPolyAtZPow, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum,
    clearedPolyInt, Int.cast_sum]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have hjle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : ((s * P.natDegree : ℕ) : ℤ) + -(s : ℤ) * (j : ℤ) =
      ((s * (P.natDegree - j) : ℕ) : ℤ) := by
    have hsub : ((P.natDegree - j : ℕ) : ℤ) = (P.natDegree : ℤ) - (j : ℤ) := by omega
    conv_rhs => rw [Nat.cast_mul, hsub]
    push_cast
    ring
  have hzpow : (q : ℚ) ^ (s * P.natDegree) * (((q : ℚ) ^ (-(s : ℤ))) ^ j) =
      (q : ℚ) ^ (s * (P.natDegree - j)) := by
    rw [← zpow_natCast (q : ℚ) (s * P.natDegree), ← zpow_natCast ((q : ℚ) ^ (-(s : ℤ))) j,
      ← zpow_mul, ← zpow_add₀ hq0, hexp, zpow_natCast]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  linear_combination (P.coeff j : ℚ) * hzpow
/-- Local Hironaka-Siegel representation factor at a finite prime place `v` of norm `q_v`. -/
structure HironakaLocalFactor where
  /-- Residue field cardinality `q_v = N(v) ≥ 2` of the finite place `v`. -/
  primeNorm : ℕ
  /-- Nonnegative `v`-adic valuation `e_v(B) = ord_v(det(2B) D_{E/F})`. -/
  detValuation : ℕ
  /-- Local Hironaka-Siegel defect polynomial `F_{v, B}(X) ∈ ℤ[X]`. -/
  defectPoly : Polynomial ℤ
/-- Extensionality for `HironakaLocalFactor`. -/
@[scoped ext] theorem HironakaLocalFactor.ext {L₁ L₂ : HironakaLocalFactor}
    (h₁ : L₁.primeNorm = L₂.primeNorm) (h₂ : L₁.detValuation = L₂.detValuation)
    (h₃ : L₁.defectPoly = L₂.defectPoly) : L₁ = L₂ :=
  match L₁, L₂, h₁, h₂, h₃ with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Normalized Hironaka factor: `2 ≤ q_v`, `F_{v, B}(0) = 1`, and `deg F_{v, B} ≤ e_v(B)`. -/
def IsNormalizedHironakaFactor (L : HironakaLocalFactor) : Prop :=
  2 ≤ L.primeNorm ∧ L.defectPoly.coeff 0 = 1 ∧ L.defectPoly.natDegree ≤ L.detValuation
/-- Unramified good-place Hironaka factor (`e_v(B) = 0`, `F_{v, B}(X) = 1`) at norm `q`. -/
noncomputable def unramifiedHironakaFactor (q : ℕ) : HironakaLocalFactor :=
  { primeNorm := q, detValuation := 0, defectPoly := 1 }
/-- At every unramified place where `e_v(B) = 0`, any normalized Hironaka polynomial equals `1`. -/
theorem IsNormalizedHironakaFactor.defectPoly_eq_one
    {L : HironakaLocalFactor} (hL : IsNormalizedHironakaFactor L) (h0 : L.detValuation = 0) :
    L.defectPoly = 1 := by
  have hle : L.defectPoly.natDegree ≤ L.detValuation := hL.2.2
  have hdeg0 : L.defectPoly.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hL.2.1, Polynomial.C_1]
/-- Local Hironaka rational value `F_{v, B}(q_v^{r - k})` at rank `r` and scalar weight `k`. -/
noncomputable def HironakaLocalFactor.localSiegelValue (L : HironakaLocalFactor) (r k : ℕ) : ℚ :=
  evalPolyAtZPow L.defectPoly L.primeNorm ((r : ℤ) - (k : ℤ))
/-- Local `v`-adic archimedean determinant factor `q_v^{e_v(B) * (k - r)}` in `ℚ`. -/
def HironakaLocalFactor.localDetWeightPower (L : HironakaLocalFactor) (r k : ℕ) : ℚ :=
  (L.primeNorm : ℚ) ^ ((L.detValuation : ℤ) * ((k : ℤ) - (r : ℤ)))
/-- Cancelled local Shimura-Braun factor `q_v^{e_v(B)(k - r)} * F_{v, B}(q_v^{r - k})`. -/
noncomputable def HironakaLocalFactor.cancelledLocalFactor (L : HironakaLocalFactor)
    (r k : ℕ) : ℚ := L.localDetWeightPower r k * L.localSiegelValue r k
/-- Explicit integer `∑_{j=0}^{e_v(B)} coeff(F_{v, B}, j) * q_v^{(e_v(B) - j)(k - r)}`. -/
def HironakaLocalFactor.cancelledLocalInt (L : HironakaLocalFactor) (r k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (L.detValuation + 1),
    L.defectPoly.coeff j * (L.primeNorm : ℤ) ^ ((L.detValuation - j) * (k - r))
@[scoped simp] theorem HironakaLocalFactor.localSiegelValue_unramified (q r k : ℕ) :
    (unramifiedHironakaFactor q).localSiegelValue r k = 1 := by
  simp [unramifiedHironakaFactor, HironakaLocalFactor.localSiegelValue]
@[scoped simp] theorem HironakaLocalFactor.localDetWeightPower_unramified (q r k : ℕ) :
    (unramifiedHironakaFactor q).localDetWeightPower r k = 1 := by
  simp [unramifiedHironakaFactor, HironakaLocalFactor.localDetWeightPower]
@[scoped simp] theorem HironakaLocalFactor.cancelledLocalFactor_unramified (q r k : ℕ) :
    (unramifiedHironakaFactor q).cancelledLocalFactor r k = 1 := by
  simp [HironakaLocalFactor.cancelledLocalFactor,
    HironakaLocalFactor.localDetWeightPower_unramified,
    HironakaLocalFactor.localSiegelValue_unramified]
/-- Shimura-Braun local cancellation: `q_v^{e_v(k - r)} F_{v, B}(q_v^{r - k}) ∈ ℤ` (`r ≤ k`). -/
theorem HironakaLocalFactor.cancelledLocalFactor_eq_intCast (L : HironakaLocalFactor) {r k : ℕ}
    (hq : 2 ≤ L.primeNorm) (hdeg : L.defectPoly.natDegree ≤ L.detValuation) (hrk : r ≤ k) :
    L.cancelledLocalFactor r k = (L.cancelledLocalInt r k : ℚ) := by
  have hq0 : (L.primeNorm : ℚ) ≠ 0 := by exact_mod_cast (show L.primeNorm ≠ 0 by omega)
  rw [HironakaLocalFactor.cancelledLocalFactor, HironakaLocalFactor.localDetWeightPower,
    HironakaLocalFactor.localSiegelValue, evalPolyAtZPow, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℚ) (Nat.succ_le_succ hdeg), Finset.mul_sum,
    HironakaLocalFactor.cancelledLocalInt, Int.cast_sum]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have hjle : j ≤ L.detValuation := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : (L.detValuation : ℤ) * ((k : ℤ) - (r : ℤ)) + ((r : ℤ) - (k : ℤ)) * (j : ℤ) =
      (((L.detValuation - j) * (k - r) : ℕ) : ℤ) := by
    have hsub1 : ((L.detValuation - j : ℕ) : ℤ) = (L.detValuation : ℤ) - (j : ℤ) := by omega
    have hsub2 : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := by omega
    rw [Nat.cast_mul, hsub1, hsub2]
    ring
  have hzpow : (L.primeNorm : ℚ) ^ ((L.detValuation : ℤ) * ((k : ℤ) - (r : ℤ))) *
      (((L.primeNorm : ℚ) ^ ((r : ℤ) - (k : ℤ))) ^ j) =
      (L.primeNorm : ℚ) ^ ((L.detValuation - j) * (k - r)) := by
    rw [← zpow_natCast ((L.primeNorm : ℚ) ^ ((r : ℤ) - (k : ℤ))) j, ← zpow_mul,
      ← zpow_add₀ hq0, hexp, zpow_natCast]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  linear_combination (L.defectPoly.coeff j : ℚ) * hzpow
/-- Normalized local integrality and unramified specialization for any convergent weight. -/
theorem IsNormalizedHironakaFactor.cancelledLocal_convergent {r : ℕ}
    {W : SiegelEisensteinWeight r} {L : HironakaLocalFactor}
    (hL : IsNormalizedHironakaFactor L) (hW : IsConvergentHermitianWeight W) :
    L.cancelledLocalFactor r W.scalarWeight = (L.cancelledLocalInt r W.scalarWeight : ℚ) ∧
      (L.detValuation = 0 → L.cancelledLocalInt r W.scalarWeight = 1) := by
  refine ⟨L.cancelledLocalFactor_eq_intCast hL.1 hL.2.2 (le_of_lt hW.rank_lt_weight), fun h0 ↦ ?_⟩
  simp [HironakaLocalFactor.cancelledLocalInt, h0, hL.2.1]
/-- Dyadic (`q_v = 2`, `e_v = 1`) concrete Hironaka factor `1 + 3 X`. -/
noncomputable def dyadicHironakaFactor : HironakaLocalFactor :=
  { primeNorm := 2, detValuation := 1, defectPoly := 1 + 3 * Polynomial.X }
/-- Septenary (`q_v = 7`, `e_v = 1`) concrete Hironaka factor `1 - 4 X`. -/
noncomputable def septenaryHironakaFactor : HironakaLocalFactor :=
  { primeNorm := 7, detValuation := 1, defectPoly := 1 - 4 * Polynomial.X }
/-- Dyadic valuation-`3` (`q_v = 2`, `e_v = 3`) Hironaka factor `1 + 2 X - X^2 + 5 X^3`. -/
noncomputable def dyadicCubicValHironakaFactor : HironakaLocalFactor :=
  { primeNorm := 2, detValuation := 3,
    defectPoly := 1 + 2 * Polynomial.X - Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 }
/-- Pentadic (`q_v = 5`, `e_v = 1`) concrete Hironaka factor `1 + 4 X`. -/
noncomputable def pentadicHironakaFactor : HironakaLocalFactor :=
  { primeNorm := 5, detValuation := 1, defectPoly := 1 + 4 * Polynomial.X }
/-- Ternary valuation-`2` (`q_v = 3`, `e_v = 2`) concrete Hironaka factor `1 - 2 X + 5 X^2`. -/
noncomputable def ternaryQuadraticValHironakaFactor : HironakaLocalFactor :=
  { primeNorm := 3, detValuation := 2, defectPoly := 1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2 }

/-! ### Finite Euler Products, Global Bernoulli Factors, and Uniform Bounded Denominators -/

/-- Finite Euler product `∏_{v ∈ Ls} F_{v, B}(q_v^{r - k})` of local Hironaka values in `ℚ`. -/
noncomputable def eulerSiegelProduct (Ls : List HironakaLocalFactor) (r k : ℕ) : ℚ :=
  (Ls.map (fun L ↦ L.localSiegelValue r k)).prod
/-- Exact integer product `∏_{v ∈ Ls} cancelledLocalInt(L, r, k)` across bad places. -/
def cancelledEulerInt (Ls : List HironakaLocalFactor) (r k : ℕ) : ℤ :=
  (Ls.map (fun L ↦ L.cancelledLocalInt r k)).prod
@[scoped simp] theorem eulerSiegelProduct_nil (r k : ℕ) : eulerSiegelProduct [] r k = 1 := by
  simp [eulerSiegelProduct]
@[scoped simp] theorem eulerSiegelProduct_cons (L : HironakaLocalFactor)
    (Ls : List HironakaLocalFactor) (r k : ℕ) :
    eulerSiegelProduct (L :: Ls) r k = L.localSiegelValue r k * eulerSiegelProduct Ls r k := by
  simp [eulerSiegelProduct]
@[scoped simp] theorem cancelledEulerInt_nil (r k : ℕ) : cancelledEulerInt [] r k = 1 := by
  simp [cancelledEulerInt]
@[scoped simp] theorem cancelledEulerInt_cons (L : HironakaLocalFactor)
    (Ls : List HironakaLocalFactor) (r k : ℕ) :
    cancelledEulerInt (L :: Ls) r k = L.cancelledLocalInt r k * cancelledEulerInt Ls r k := by
  simp [cancelledEulerInt]
/-- Adjoining an unramified place leaves `eulerSiegelProduct` and `cancelledEulerInt` fixed. -/
theorem eulerProduct_cons_unramified (q : ℕ) (Ls : List HironakaLocalFactor) (r k : ℕ) :
    eulerSiegelProduct (unramifiedHironakaFactor q :: Ls) r k = eulerSiegelProduct Ls r k ∧
      cancelledEulerInt (unramifiedHironakaFactor q :: Ls) r k = cancelledEulerInt Ls r k := by
  refine ⟨?_, ?_⟩
  · rw [eulerSiegelProduct_cons, HironakaLocalFactor.localSiegelValue_unramified, one_mul]
  · simp [unramifiedHironakaFactor, HironakaLocalFactor.cancelledLocalInt]
private lemma list_detPow_mul_eulerSiegelProduct (Ls : List HironakaLocalFactor) {r k : ℕ}
    (hLs : ∀ L ∈ Ls, IsNormalizedHironakaFactor L) (hrk : r ≤ k) :
    (((Ls.map (fun L ↦ L.primeNorm ^ L.detValuation)).prod : ℕ) : ℚ) ^ ((k : ℤ) - (r : ℤ)) *
        eulerSiegelProduct Ls r k = (cancelledEulerInt Ls r k : ℚ) := by
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    have hL : IsNormalizedHironakaFactor L := hLs L (List.mem_cons_self ..)
    have hRest : ∀ M ∈ Ls, IsNormalizedHironakaFactor M :=
      fun M hM ↦ hLs M (List.mem_cons_of_mem L hM)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_pow,
      eulerSiegelProduct_cons, cancelledEulerInt_cons, Int.cast_mul]
    rw [mul_zpow, ← zpow_natCast (L.primeNorm : ℚ) L.detValuation, ← zpow_mul]
    have hLcancel : L.cancelledLocalFactor r k = (L.cancelledLocalInt r k : ℚ) :=
      L.cancelledLocalFactor_eq_intCast hL.1 hL.2.2 hrk
    rw [HironakaLocalFactor.cancelledLocalFactor, HironakaLocalFactor.localDetWeightPower]
      at hLcancel
    linear_combination (((Ls.map (fun x ↦ x.primeNorm ^ x.detValuation)).prod : ℕ) : ℚ) ^
        ((k : ℤ) - (r : ℤ)) * eulerSiegelProduct Ls r k * hLcancel +
      (L.cancelledLocalInt r k : ℚ) * ih hRest
/-- Global-to-local Siegel decomposition pairing `B` with its bad-place Hironaka factors. -/
structure HermitianLocalDecomposition (r : ℕ) where
  /-- Nondegenerate Hermitian Fourier lattice index `B`. -/
  fourierIndex : HermitianFourierIndex r
  /-- Finite list of local Hironaka representation factors at bad prime places. -/
  localFactors : List HironakaLocalFactor
/-- Extensionality for `HermitianLocalDecomposition`. -/
@[scoped ext]
theorem HermitianLocalDecomposition.ext {r : ℕ} {D₁ D₂ : HermitianLocalDecomposition r}
    (h₁ : D₁.fourierIndex = D₂.fourierIndex) (h₂ : D₁.localFactors = D₂.localFactors) : D₁ = D₂ :=
  match D₁, D₂, h₁, h₂ with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Compatible decomposition: `B > 0`, normalized nodup factors, prime-power product `= det(2B)`. -/
def IsCompatibleLocalDecomposition {r : ℕ} (D : HermitianLocalDecomposition r) : Prop :=
  IsIntegralPosDefHermitian D.fourierIndex ∧
    (∀ L ∈ D.localFactors, IsNormalizedHironakaFactor L) ∧
    (D.localFactors.map (fun L ↦ L.primeNorm)).Nodup ∧
    (D.localFactors.map (fun L ↦ L.primeNorm ^ L.detValuation)).prod =
      D.fourierIndex.scaledDetNorm
/-- Action of a unimodular matrix `U ∈ GL_r(ℤ[τ])` on a `HermitianLocalDecomposition`. -/
def HermitianLocalDecomposition.unimodularAct {r : ℕ} (U : Matrix (Fin r) (Fin r) ℂ)
    (D : HermitianLocalDecomposition r) : HermitianLocalDecomposition r :=
  { fourierIndex := D.fourierIndex.unimodularAct U, localFactors := D.localFactors }
/-- Unimodular `GL_r(ℤ[τ])`-congruence preserves `IsCompatibleLocalDecomposition`. -/
theorem IsCompatibleLocalDecomposition.unimodularAct {r : ℕ}
    {D : HermitianLocalDecomposition r} {U : Matrix (Fin r) (Fin r) ℂ}
    (hD : IsCompatibleLocalDecomposition D)
    (hU : IsUnimodularCMMatrix D.fourierIndex.cmGenerator U) :
    IsCompatibleLocalDecomposition (D.unimodularAct U) :=
  ⟨hD.1.unimodularAct hU, hD.2.1, hD.2.2.1, hD.2.2.2⟩
/-- Global cancellation: `(det(2B))^{k - r} ∏_v F_{v, B}(q_v^{r - k}) ∈ ℤ` for `r ≤ k`. -/
theorem scaledDetNorm_pow_mul_eulerSiegelProduct_eq_intCast {r k : ℕ}
    {D : HermitianLocalDecomposition r} (hD : IsCompatibleLocalDecomposition D) (hrk : r ≤ k) :
    (D.fourierIndex.scaledDetNorm : ℚ) ^ ((k : ℤ) - (r : ℤ)) *
        eulerSiegelProduct D.localFactors r k = (cancelledEulerInt D.localFactors r k : ℚ) := by
  rw [← hD.2.2.2]
  exact list_detPow_mul_eulerSiegelProduct D.localFactors hD.2.1 hrk
/-- Complex determinant form of global Shimura-Braun Euler-Hironaka cancellation (`r ≤ k`). -/
theorem complex_det_two_smul_mul_eulerSiegelProduct_eq_intCast {r k : ℕ}
    {D : HermitianLocalDecomposition r} (hD : IsCompatibleLocalDecomposition D) (hrk : r ≤ k) :
    ((2 : ℂ) • D.fourierIndex.matrix).det ^ (k - r) * (eulerSiegelProduct D.localFactors r k : ℂ) =
      (cancelledEulerInt D.localFactors r k : ℂ) := by
  have hdet : ((2 : ℂ) • D.fourierIndex.matrix).det = (D.fourierIndex.scaledDetNorm : ℂ) :=
    hD.1.2.2.2.1
  have hsub : (k : ℤ) - (r : ℤ) = ((k - r : ℕ) : ℤ) := by omega
  have hrat := scaledDetNorm_pow_mul_eulerSiegelProduct_eq_intCast hD hrk
  rw [hsub, zpow_natCast] at hrat
  have hcast : ((D.fourierIndex.scaledDetNorm : ℂ) ^ (k - r)) *
      (eulerSiegelProduct D.localFactors r k : ℂ) =
      (cancelledEulerInt D.localFactors r k : ℂ) := by exact_mod_cast hrat
  rw [hdet, hcast]
/-- Concrete rank-`2` Gaussian decomposition (`det(2B) = 14 = 2^1 * 7^1`). -/
noncomputable def gaussianDecompositionRankTwo : HermitianLocalDecomposition 2 :=
  { fourierIndex := gaussianIndexRankTwo,
    localFactors := [dyadicHironakaFactor, septenaryHironakaFactor] }
/-- Concrete rank-`2` octic-weight decomposition (`det(2B) = 72 = 2^3 * 3^2`). -/
noncomputable def octicDecompositionRankTwo : HermitianLocalDecomposition 2 :=
  { fourierIndex := octicIndexRankTwo,
    localFactors := [dyadicCubicValHironakaFactor, ternaryQuadraticValHironakaFactor] }
/-- Concrete rank-`3` Hermitian decomposition (`det(2B) = 40 = 2^3 * 5^1`). -/
noncomputable def hermitianDecompositionRankThree : HermitianLocalDecomposition 3 :=
  { fourierIndex := hermitianIndexRankThree,
    localFactors := [dyadicCubicValHironakaFactor, pentadicHironakaFactor] }
/-- Global Bernoulli-Hurwitz-Clausen-von Staudt factor depending solely on `(r, k, E/F)`. -/
structure GlobalBernoulliFactor where
  /-- Nonzero integer numerator arising from generalized Bernoulli-Hurwitz critical values. -/
  bernoulliNum : ℤ
  /-- Positive Clausen-von Staudt integer denominator depending only on `(r, k, E/F)`. -/
  clausenDenom : ℕ
  /-- Cyclotomic level conductor `m ≥ 2` of the ambient cyclotomic field `ℚ(ζ_m)`. -/
  cyclotomicConductor : ℕ
/-- Extensionality for `GlobalBernoulliFactor`. -/
@[scoped ext] theorem GlobalBernoulliFactor.ext {G₁ G₂ : GlobalBernoulliFactor}
    (h₁ : G₁.bernoulliNum = G₂.bernoulliNum) (h₂ : G₁.clausenDenom = G₂.clausenDenom)
    (h₃ : G₁.cyclotomicConductor = G₂.cyclotomicConductor) : G₁ = G₂ :=
  match G₁, G₂, h₁, h₂, h₃ with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Rational value `bernoulliNum / clausenDenom ∈ ℚ` of the global Bernoulli factor. -/
def GlobalBernoulliFactor.rationalFactor (G : GlobalBernoulliFactor) : ℚ :=
  (G.bernoulliNum : ℚ) / (G.clausenDenom : ℚ)
/-- Admissibility predicate for a nonzero global Bernoulli factor. -/
def IsNonzeroBernoulliFactor (G : GlobalBernoulliFactor) : Prop :=
  G.bernoulliNum ≠ 0 ∧ 0 < G.clausenDenom ∧ 2 ≤ G.cyclotomicConductor
private lemma IsNonzeroBernoulliFactor.rationalFactor_ne_zero {G : GlobalBernoulliFactor}
    (hG : IsNonzeroBernoulliFactor G) : G.rationalFactor ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr hG.1) (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hG.2.1))
/-- Concrete global Bernoulli factor for `(r = 2, k = 6)` over `ℚ(i) / ℚ`. -/
def gaussianWeightSixBernoulli : GlobalBernoulliFactor :=
  { bernoulliNum := -64, clausenDenom := 45, cyclotomicConductor := 4 }
/-- Concrete global Bernoulli factor for `(r = 2, k = 8)` at level conductor `7`. -/
def octicWeightEightBernoulli : GlobalBernoulliFactor :=
  { bernoulliNum := 256, clausenDenom := 425, cyclotomicConductor := 7 }
/-- Concrete global Bernoulli factor for `(r = 3, k = 8)` at level conductor `11`. -/
def rankThreeWeightEightBernoulli : GlobalBernoulliFactor :=
  { bernoulliNum := -512, clausenDenom := 1575, cyclotomicConductor := 11 }
/-- Normalized Siegel-Eisenstein Fourier coefficient `C_glob(G) (det(2B))^{k - r} ∏_v F_v`. -/
noncomputable def normalizedSiegelCoeff {r : ℕ}
    (W : SiegelEisensteinWeight r) (G : GlobalBernoulliFactor)
    (D : HermitianLocalDecomposition r) : ℚ :=
  G.rationalFactor * ((D.fourierIndex.scaledDetNorm : ℚ) ^ ((W.scalarWeight : ℤ) - (r : ℤ)) *
    eulerSiegelProduct D.localFactors r W.scalarWeight)
/-- Braun-Shimura formula equating `normalizedSiegelCoeff` to `C_glob(G) * cancelledEulerInt`. -/
theorem normalizedSiegelCoeff_eq_cancelled {r : ℕ} {W : SiegelEisensteinWeight r}
    (hW : IsConvergentHermitianWeight W) (G : GlobalBernoulliFactor)
    {D : HermitianLocalDecomposition r} (hD : IsCompatibleLocalDecomposition D) :
    normalizedSiegelCoeff W G D =
      G.rationalFactor * (cancelledEulerInt D.localFactors r W.scalarWeight : ℚ) := by
  rw [normalizedSiegelCoeff,
    scaledDetNorm_pow_mul_eulerSiegelProduct_eq_intCast hD (le_of_lt hW.rank_lt_weight)]
/-- Clausen-von Staudt bounded denominators: `G.clausenDenom` clears all compatible `D`. -/
theorem braun_shimura_bounded_denominators_clausen {r : ℕ} {W : SiegelEisensteinWeight r}
    (hW : IsConvergentHermitianWeight W) {G : GlobalBernoulliFactor}
    (hG : IsNonzeroBernoulliFactor G) : G.rationalFactor ≠ 0 ∧ 0 < G.clausenDenom ∧
      ∀ D : HermitianLocalDecomposition r, IsCompatibleLocalDecomposition D →
        ∃ n : ℤ, (G.clausenDenom : ℚ) * normalizedSiegelCoeff W G D = (n : ℚ) := by
  refine ⟨hG.rationalFactor_ne_zero, hG.2.1, fun D hD ↦
    ⟨G.bernoulliNum * cancelledEulerInt D.localFactors r W.scalarWeight, ?_⟩⟩
  rw [normalizedSiegelCoeff_eq_cancelled hW G hD, GlobalBernoulliFactor.rationalFactor]
  have hden0 : (G.clausenDenom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hG.2.1)
  push_cast
  linear_combination (cancelledEulerInt D.localFactors r W.scalarWeight : ℚ) *
    mul_div_cancel₀ (G.bernoulliNum : ℚ) hden0
/-- Reduced denominator `G.rationalFactor.den > 0` clears `normalizedSiegelCoeff` uniformly. -/
theorem braun_shimura_bounded_denominators_reduced {r : ℕ} {W : SiegelEisensteinWeight r}
    (hW : IsConvergentHermitianWeight W) (G : GlobalBernoulliFactor) : 0 < G.rationalFactor.den ∧
      ∀ D : HermitianLocalDecomposition r, IsCompatibleLocalDecomposition D →
        ∃ n : ℤ, (G.rationalFactor.den : ℚ) * normalizedSiegelCoeff W G D = (n : ℚ) := by
  refine ⟨G.rationalFactor.pos,
    fun D hD ↦ ⟨G.rationalFactor.num * cancelledEulerInt D.localFactors r W.scalarWeight, ?_⟩⟩
  rw [normalizedSiegelCoeff_eq_cancelled hW G hD]
  push_cast
  linear_combination (cancelledEulerInt D.localFactors r W.scalarWeight : ℚ) *
    Rat.mul_den_eq_num G.rationalFactor
/-- Complex `ℚ`-algebraicity and cleared `ℤ`-integrality of `normalizedSiegelCoeff`. -/
theorem normalizedSiegelCoeff_isAlgebraic_complex {r : ℕ} {W : SiegelEisensteinWeight r}
    (hW : IsConvergentHermitianWeight W) (G : GlobalBernoulliFactor)
    {D : HermitianLocalDecomposition r} (hD : IsCompatibleLocalDecomposition D) :
    IsAlgebraic ℚ (algebraMap ℚ ℂ (normalizedSiegelCoeff W G D)) ∧
      IsIntegral ℤ ((G.rationalFactor.den : ℂ) *
        algebraMap ℚ ℂ (normalizedSiegelCoeff W G D)) := by
  refine ⟨isAlgebraic_algebraMap (normalizedSiegelCoeff W G D), ?_⟩
  obtain ⟨_, hclear⟩ := braun_shimura_bounded_denominators_reduced hW G
  obtain ⟨n, hn⟩ := hclear D hD
  have hmap := congr_arg (algebraMap ℚ ℂ) hn
  have hcast : (G.rationalFactor.den : ℂ) * algebraMap ℚ ℂ (normalizedSiegelCoeff W G D) =
      algebraMap ℤ ℂ n := by simpa [map_mul, map_natCast, map_intCast] using hmap
  rw [hcast]
  exact isIntegral_algebraMap
/-- Unimodular `GL_r(ℤ[τ])`-invariance of `normalizedSiegelCoeff` under `B ↦ Uᴴ B U`. -/
theorem unimodular_invariance_normalizedSiegelCoeff {r : ℕ} (W : SiegelEisensteinWeight r)
    (G : GlobalBernoulliFactor) (D : HermitianLocalDecomposition r)
    (U : Matrix (Fin r) (Fin r) ℂ) :
    normalizedSiegelCoeff W G (D.unimodularAct U) = normalizedSiegelCoeff W G D := by rfl

/-! ### Cyclotomic Fourier Expansions, Shimura Reciprocity, and Hecke Linear Combinations -/

private lemma isIntegral_finset_sum_int {ι A : Type*} [CommRing A] (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, IsIntegral ℤ (f i)) : IsIntegral ℤ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegral_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
/-- Bounded cyclotomic denominator in `ℚ(ζ_m)`: `0 < M` and `M * c` integral over `ℤ`. -/
def HasBoundedCyclotomicDenom (m : ℕ) (M : ℕ) (c : CyclotomicField m ℚ) : Prop :=
  0 < M ∧ IsIntegral ℤ ((M : CyclotomicField m ℚ) * c)
/-- Every bounded-denominator cyclotomic coefficient in `ℚ(ζ_m)` is algebraic over `ℚ`. -/
theorem HasBoundedCyclotomicDenom.isAlgebraic {m M : ℕ}
    {c : CyclotomicField m ℚ} (hc : HasBoundedCyclotomicDenom m M c) : IsAlgebraic ℚ c := by
  have hM0 : (M : CyclotomicField m ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc.1)
  have halg : Algebra.IsAlgebraic ℚ (CyclotomicField m ℚ) :=
    NumberField.isAlgebraic (CyclotomicField m ℚ)
  rw [← inv_mul_cancel_left₀ hM0 c]
  exact (halg.isAlgebraic _).mul (halg.isAlgebraic _)
/-- Uniform `B`-independent cyclotomic denominator bound `G.rationalFactor.den` in `ℚ(ζ_m)`. -/
theorem hasBoundedCyclotomicDenom_normalizedSiegelCoeff (m : ℕ) {r : ℕ}
    {W : SiegelEisensteinWeight r} (hW : IsConvergentHermitianWeight W)
    (G : GlobalBernoulliFactor) {D : HermitianLocalDecomposition r}
    (hD : IsCompatibleLocalDecomposition D) : HasBoundedCyclotomicDenom m G.rationalFactor.den
      (algebraMap ℚ (CyclotomicField m ℚ) (normalizedSiegelCoeff W G D)) := by
  obtain ⟨hpos, hclear⟩ := braun_shimura_bounded_denominators_reduced hW G
  obtain ⟨n, hn⟩ := hclear D hD
  refine ⟨hpos, ?_⟩
  have hmap := congr_arg (algebraMap ℚ (CyclotomicField m ℚ)) hn
  have hcast : (G.rationalFactor.den : CyclotomicField m ℚ) *
          algebraMap ℚ (CyclotomicField m ℚ) (normalizedSiegelCoeff W G D) =
        algebraMap ℤ (CyclotomicField m ℚ) n := by
    simpa [map_mul, map_natCast, map_intCast] using hmap
  rw [hcast]
  exact isIntegral_algebraMap
/-- Uniform cyclotomic denominator bound `G.clausenDenom` at `m = G.cyclotomicConductor`. -/
theorem hasBoundedCyclotomicDenom_at_conductor {r : ℕ} {W : SiegelEisensteinWeight r}
    (hW : IsConvergentHermitianWeight W) {G : GlobalBernoulliFactor}
    (hG : IsNonzeroBernoulliFactor G) {D : HermitianLocalDecomposition r}
    (hD : IsCompatibleLocalDecomposition D) : 2 ≤ G.cyclotomicConductor ∧
      HasBoundedCyclotomicDenom G.cyclotomicConductor G.clausenDenom
        (algebraMap ℚ (CyclotomicField G.cyclotomicConductor ℚ) (normalizedSiegelCoeff W G D)) := by
  obtain ⟨_, hpos, hclear⟩ := braun_shimura_bounded_denominators_clausen hW hG
  obtain ⟨n, hn⟩ := hclear D hD
  refine ⟨hG.2.2, hpos, ?_⟩
  have hmap := congr_arg (algebraMap ℚ (CyclotomicField G.cyclotomicConductor ℚ)) hn
  have hcast : (G.clausenDenom : CyclotomicField G.cyclotomicConductor ℚ) *
      algebraMap ℚ (CyclotomicField G.cyclotomicConductor ℚ) (normalizedSiegelCoeff W G D) =
        algebraMap ℤ (CyclotomicField G.cyclotomicConductor ℚ) n := by
    simpa [map_mul, map_natCast, map_intCast] using hmap
  rw [hcast]
  exact isIntegral_algebraMap
/-- Coefficientwise Galois action of `σ ∈ Gal(ℚ(ζ_m) / ℚ)` on a cyclotomic Fourier expansion. -/
def galoisActFourier {Idx : Type*} (m : ℕ) (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ)
    (a : Idx → CyclotomicField m ℚ) : Idx → CyclotomicField m ℚ := fun B ↦ σ (a B)
@[scoped simp] theorem galoisActFourier_refl {Idx : Type*} (m : ℕ)
    (a : Idx → CyclotomicField m ℚ) : galoisActFourier m AlgEquiv.refl a = a := by rfl
/-- Composition compatibility and rational pointwise invariance of `galoisActFourier`. -/
theorem galoisActFourier_trans_and_rat {Idx : Type*} (m : ℕ)
    (σ τ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ)
    (a : Idx → CyclotomicField m ℚ) (q : Idx → ℚ) :
    galoisActFourier m (σ.trans τ) a = galoisActFourier m τ (galoisActFourier m σ a) ∧
      galoisActFourier m σ (fun B ↦ algebraMap ℚ (CyclotomicField m ℚ) (q B)) =
        fun B ↦ algebraMap ℚ (CyclotomicField m ℚ) (q B) := by
  refine ⟨rfl, ?_⟩
  ext B
  simp [galoisActFourier]
/-- Galois automorphisms of `ℚ(ζ_m)` preserve the exact uniform denominator bound `M`. -/
theorem HasBoundedCyclotomicDenom.map_galois {m : ℕ} {M : ℕ}
    (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ)
    {c : CyclotomicField m ℚ} (hc : HasBoundedCyclotomicDenom m M c) :
    HasBoundedCyclotomicDenom m M (σ c) := by
  refine ⟨hc.1, ?_⟩
  have hcomm : (M : CyclotomicField m ℚ) * σ c = σ ((M : CyclotomicField m ℚ) * c) := by
    rw [map_mul, map_natCast]
  rw [hcomm]
  exact IsIntegral.map σ hc.2
/-- Shimura reciprocity action of `u ∈ (ℤ / mℤ)ˣ` on `c : ZMod m → ℚ` via `a ↦ c(u⁻¹ a)`. -/
def shimuraReciprocityAct (m : ℕ) (u : (ZMod m)ˣ) (c : ZMod m → ℚ) : ZMod m → ℚ :=
  fun a ↦ c (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * a)
@[scoped simp] theorem shimuraReciprocityAct_one (m : ℕ) (c : ZMod m → ℚ) :
    shimuraReciprocityAct m 1 c = c := by
  ext a
  simp [shimuraReciprocityAct]
/-- Multiplicative group action law for `shimuraReciprocityAct` under `(ZMod m)ˣ`. -/
theorem shimuraReciprocityAct_mul (m : ℕ) (u v : (ZMod m)ˣ) (c : ZMod m → ℚ) :
    shimuraReciprocityAct m (u * v) c =
      shimuraReciprocityAct m u (shimuraReciprocityAct m v c) := by
  ext a
  simp [shimuraReciprocityAct, mul_inv_rev, mul_assoc]
/-- Evaluates `c : ZMod m → ℚ` at `ζ ∈ ℚ(ζ_m)` as `∑_a c(a) ζ^{a.val}`. -/
noncomputable def evalCyclotomicSum (m : ℕ) [NeZero m] (ζ : CyclotomicField m ℚ)
    (c : ZMod m → ℚ) : CyclotomicField m ℚ :=
  ∑ a : ZMod m, algebraMap ℚ (CyclotomicField m ℚ) (c a) * ζ ^ a.val
private lemma root_pow_mod_eq {R : Type*} [CommMonoid R] {m : ℕ} {ζ : R}
    (hζ : ζ ^ m = 1) (n : ℕ) : ζ ^ n = ζ ^ (n % m) := by
  conv_lhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]
/-- Shimura reciprocity: substituting `ζ ↦ ζ^{u.val}` acts on `c` via `shimuraReciprocityAct`. -/
theorem evalCyclotomicSum_pow_unit_eq_shimuraReciprocityAct (m : ℕ) [NeZero m]
    {ζ : CyclotomicField m ℚ} (hζ : ζ ^ m = 1) (u : (ZMod m)ˣ) (c : ZMod m → ℚ) :
    evalCyclotomicSum m (ζ ^ ((u : ZMod m).val)) c =
      evalCyclotomicSum m ζ (shimuraReciprocityAct m u c) := by
  rw [evalCyclotomicSum, evalCyclotomicSum]
  refine Fintype.sum_equiv u.mulLeft _ _ (fun a ↦ ?_)
  have hmul : u.mulLeft a = (u : ZMod m) * a := rfl
  have hinv : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * ((u : ZMod m) * a) = a := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hpow : (ζ ^ (u : ZMod m).val) ^ a.val = ζ ^ ((u : ZMod m) * a).val := by
    rw [← pow_mul, root_pow_mod_eq hζ, ← ZMod.val_mul]
  simp only [shimuraReciprocityAct, hmul, hinv, hpow]
/-- Shimura reciprocity preserves uniform denominator bound `M` on root-of-unity sums. -/
theorem hasBoundedCyclotomicDenom_shimuraReciprocityAct (m : ℕ) [NeZero m] {M : ℕ}
    (hM : 0 < M) {ζ : CyclotomicField m ℚ} (hζ : ζ ^ m = 1) (u : (ZMod m)ˣ)
    {c : ZMod m → ℚ} (hc : ∀ a : ZMod m, ∃ n : ℤ, (M : ℚ) * c a = (n : ℚ)) :
    HasBoundedCyclotomicDenom m M (evalCyclotomicSum m ζ (shimuraReciprocityAct m u c)) := by
  refine ⟨hM, ?_⟩
  have hζpow : IsIntegral ℤ (ζ ^ m) := by
    rw [hζ]
    exact isIntegral_one
  have hζInt : IsIntegral ℤ ζ := IsIntegral.of_pow (NeZero.pos m) hζpow
  rw [evalCyclotomicSum, Finset.mul_sum]
  refine isIntegral_finset_sum_int Finset.univ _ (fun a _ ↦ ?_)
  obtain ⟨na, hna⟩ := hc (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * a)
  have hmap := congr_arg (algebraMap ℚ (CyclotomicField m ℚ)) hna
  have hcoeff : (M : CyclotomicField m ℚ) *
          algebraMap ℚ (CyclotomicField m ℚ) (shimuraReciprocityAct m u c a) =
        algebraMap ℤ (CyclotomicField m ℚ) na := by
    simpa [shimuraReciprocityAct, map_mul, map_natCast, map_intCast] using hmap
  have hterm : (M : CyclotomicField m ℚ) *
          (algebraMap ℚ (CyclotomicField m ℚ) (shimuraReciprocityAct m u c a) * ζ ^ a.val) =
        algebraMap ℤ (CyclotomicField m ℚ) na * ζ ^ a.val := by rw [← mul_assoc, hcoeff]
  rw [hterm]
  exact isIntegral_algebraMap.mul (hζInt.pow a.val)
/-- Elementary Hecke scaling term pairing a positive coset multiplier `a ≥ 1` with `c ∈ ℤ`. -/
structure HeckeScalingTerm where
  /-- Positive integer coset scaling factor `a ≥ 1` acting on indices via `B ↦ a • B`. -/
  cosetScale : ℕ
  /-- Integer Hecke coset weight `c ∈ ℤ`. -/
  heckeCoeff : ℤ
/-- Extensionality for `HeckeScalingTerm`. -/
@[scoped ext] theorem HeckeScalingTerm.ext {T₁ T₂ : HeckeScalingTerm}
    (h₁ : T₁.cosetScale = T₂.cosetScale) (h₂ : T₁.heckeCoeff = T₂.heckeCoeff) : T₁ = T₂ :=
  match T₁, T₂, h₁, h₂ with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Concrete dyadic Hecke scaling term (`cosetScale = 2`, `heckeCoeff = 3`). -/
def dyadicHeckeTerm : HeckeScalingTerm := { cosetScale := 2, heckeCoeff := 3 }
/-- Concrete ternary Hecke scaling term (`cosetScale = 3`, `heckeCoeff = -5`). -/
def ternaryHeckeTerm : HeckeScalingTerm := { cosetScale := 3, heckeCoeff := -5 }
/-- Hecke coset scaling operator on rational Fourier expansions over `HermitianFourierIndex r`. -/
def heckeScalingAct {r : ℕ} (ops : List HeckeScalingTerm)
    (a : HermitianFourierIndex r → ℚ) (B : HermitianFourierIndex r) : ℚ :=
  (ops.map (fun t ↦ (t.heckeCoeff : ℚ) * a (scaleHermitianIndex t.cosetScale B))).sum
@[scoped simp] theorem heckeScalingAct_nil {r : ℕ} (a : HermitianFourierIndex r → ℚ)
    (B : HermitianFourierIndex r) : heckeScalingAct [] a B = 0 := by simp [heckeScalingAct]
/-- Hecke coset operators preserve uniform rational denominator bound `M` on `Herm_r(𝒪)^+`. -/
theorem heckeScalingAct_preserves_bounded_denom {r : ℕ} (ops : List HeckeScalingTerm)
    (hops : ∀ t ∈ ops, 0 < t.cosetScale) {M : ℕ} (hM : 0 < M) {a : HermitianFourierIndex r → ℚ}
    (ha : ∀ B : HermitianFourierIndex r, IsIntegralPosDefHermitian B →
      ∃ n : ℤ, (M : ℚ) * a B = (n : ℚ)) :
    0 < M ∧ ∀ B : HermitianFourierIndex r, IsIntegralPosDefHermitian B →
      ∃ n : ℤ, (M : ℚ) * heckeScalingAct ops a B = (n : ℚ) := by
  refine ⟨hM, fun B hB ↦ ?_⟩
  induction ops with
  | nil => exact ⟨0, by simp⟩
  | cons t ts ih =>
    have ht : 0 < t.cosetScale := hops t (List.mem_cons_self ..)
    obtain ⟨n₁, hn₁⟩ := ha (scaleHermitianIndex t.cosetScale B) (hB.scale ht)
    obtain ⟨n₂, hn₂⟩ := ih (fun s hs ↦ hops s (List.mem_cons_of_mem t hs))
    refine ⟨t.heckeCoeff * n₁ + n₂, ?_⟩
    simp only [heckeScalingAct, List.map_cons, List.sum_cons] at hn₂ ⊢
    push_cast
    linear_combination (t.heckeCoeff : ℚ) * hn₁ + hn₂
/-- Finite `𝒪_{ℚ(ζ_m)}`-integral linear combinations preserve uniform denominator bound `M`. -/
theorem cyclotomic_integral_comb_preserves_bounded_denom {Idx ι : Type*} (m : ℕ)
    (s : Finset ι) {M : ℕ} (hM : 0 < M) (w : ι → CyclotomicField m ℚ)
    (hw : ∀ i ∈ s, IsIntegral ℤ (w i)) (f : ι → Idx → CyclotomicField m ℚ)
    (hf : ∀ i ∈ s, ∀ B : Idx, HasBoundedCyclotomicDenom m M (f i B)) (B : Idx) :
    HasBoundedCyclotomicDenom m M (∑ i ∈ s, w i * f i B) := by
  refine ⟨hM, ?_⟩
  rw [Finset.mul_sum]
  refine isIntegral_finset_sum_int s _ (fun i hi ↦ ?_)
  have heq : (M : CyclotomicField m ℚ) * (w i * f i B) =
      w i * ((M : CyclotomicField m ℚ) * f i B) := by ring
  rw [heq]
  exact (hw i hi).mul (hf i hi B).2
/-- Sum of cyclotomic coefficients with bounds `M₁, M₂` has denominator bounded by `M₁ * M₂`. -/
theorem HasBoundedCyclotomicDenom.add_mul_denom {m M₁ M₂ : ℕ} {c₁ c₂ : CyclotomicField m ℚ}
    (h₁ : HasBoundedCyclotomicDenom m M₁ c₁) (h₂ : HasBoundedCyclotomicDenom m M₂ c₂) :
    HasBoundedCyclotomicDenom m (M₁ * M₂) (c₁ + c₂) := by
  refine ⟨Nat.mul_pos h₁.1 h₂.1, ?_⟩
  have h1int : IsIntegral ℤ (algebraMap ℤ (CyclotomicField m ℚ) (M₂ : ℤ) *
      ((M₁ : CyclotomicField m ℚ) * c₁)) := isIntegral_algebraMap.mul h₁.2
  have h2int : IsIntegral ℤ (algebraMap ℤ (CyclotomicField m ℚ) (M₁ : ℤ) *
      ((M₂ : CyclotomicField m ℚ) * c₂)) := isIntegral_algebraMap.mul h₂.2
  have heq : ((M₁ * M₂ : ℕ) : CyclotomicField m ℚ) * (c₁ + c₂) =
      algebraMap ℤ (CyclotomicField m ℚ) (M₂ : ℤ) * ((M₁ : CyclotomicField m ℚ) * c₁) +
        algebraMap ℤ (CyclotomicField m ℚ) (M₁ : ℤ) * ((M₂ : CyclotomicField m ℚ) * c₂) := by
    simp only [Nat.cast_mul, map_natCast]
    ring
  rw [heq]
  exact h1int.add h2int

/-! ### Archimedean-Arithmetic Shimura-Braun Period Assembly -/

/-- Convergent weights `W` (`k > 2r`) lie in Shimura's regular locus with `Γ_r^{Herm}(k) ≠ 0`. -/
theorem IsConvergentHermitianWeight.isRegularHermitianGamma {r : ℕ}
    {W : SiegelEisensteinWeight r} (hW : IsConvergentHermitianWeight W) :
    IsRegularHermitianGamma r (W.scalarWeight : ℂ) ∧
      hermitianGamma r (W.scalarWeight : ℂ) ≠ 0 := by
  have h1 : 2 ≤ r := hW.1
  have h2 : 2 * r < W.scalarWeight := hW.2.1
  have hre : (r : ℝ) - 1 < ((W.scalarWeight : ℂ)).re := by
    rw [Complex.natCast_re]
    have hlt : r < W.scalarWeight := by omega
    have hcast : (r : ℝ) < (W.scalarWeight : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  have hreg := isRegularHermitianGamma_of_re_gt hre
  exact ⟨hreg, hermitianGamma_ne_zero hreg⟩
/-- Analytic holomorphic Siegel-Whittaker `(B, W)`-mode pairing Euler-Hironaka and Whittaker. -/
noncomputable def holomorphicSiegelFourierTerm {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    (W : SiegelEisensteinWeight r) (G : GlobalBernoulliFactor) (D : HermitianLocalDecomposition r)
    (Z : TubeDomainPoint r) : ℂ :=
  algebraMap ℚ ℂ (G.rationalFactor * eulerSiegelProduct D.localFactors r W.scalarWeight) *
    ((2 : ℂ) ^ (r * (W.scalarWeight - r)) * whittakerTubeMode E Z D.fourierIndex.matrix
        { alpha := (W.scalarWeight : ℂ), beta := 0 })
/-- Shimura-Braun factorization into `normalizedSiegelCoeff` and `(2π)^{rk} Γ_r^{Herm}(k)⁻¹ e_B`. -/
theorem holomorphicSiegelFourierTerm_eq_normalized {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {W : SiegelEisensteinWeight r} (hW : IsConvergentHermitianWeight W)
    (G : GlobalBernoulliFactor) {D : HermitianLocalDecomposition r}
    (hD : IsCompatibleLocalDecomposition D) {Z : TubeDomainPoint r} (hZ : IsTubeDomainPoint Z) :
    holomorphicSiegelFourierTerm E W G D Z = algebraMap ℚ ℂ (normalizedSiegelCoeff W G D) *
        ((2 * (Real.pi : ℂ)) ^ ((r : ℂ) * (W.scalarWeight : ℂ)) *
          (hermitianGamma r (W.scalarWeight : ℂ))⁻¹ *
          tubeExpCharacter D.fourierIndex.matrix Z) := by
  have hreg := hW.isRegularHermitianGamma.1
  have hB : D.fourierIndex.matrix.PosDef := hD.1.2.1
  have hrk : r ≤ W.scalarWeight := le_of_lt hW.rank_lt_weight
  have hexpC : (W.scalarWeight : ℂ) - (r : ℂ) = ((W.scalarWeight - r : ℕ) : ℂ) := by
    exact_mod_cast (show (W.scalarWeight : ℤ) - (r : ℤ) = ((W.scalarWeight - r : ℕ) : ℤ) by omega)
  have hexpZ : (W.scalarWeight : ℤ) - (r : ℤ) = ((W.scalarWeight - r : ℕ) : ℤ) := by omega
  have hdet2 : (2 : ℂ) ^ r * D.fourierIndex.matrix.det = (D.fourierIndex.scaledDetNorm : ℂ) := by
    have hsmul : ((2 : ℂ) • D.fourierIndex.matrix).det = (2 : ℂ) ^ r * D.fourierIndex.matrix.det :=
      by rw [Matrix.det_smul, Fintype.card_fin]
    exact hsmul.symm.trans hD.1.2.2.2.1
  have hpow2B : (2 : ℂ) ^ (r * (W.scalarWeight - r)) *
      (((D.fourierIndex.matrix.det).re : ℝ) : ℂ) ^ ((W.scalarWeight : ℂ) - (r : ℂ)) =
      (D.fourierIndex.scaledDetNorm : ℂ) ^ (W.scalarWeight - r) := by
    rw [posDef_det_ofReal_re hB, hexpC, Complex.cpow_natCast, pow_mul, ← mul_pow, hdet2]
  rw [holomorphicSiegelFourierTerm, whittakerTubeMode_beta_zero_posDef E hZ hreg hB,
    normalizedSiegelCoeff, hexpZ, zpow_natCast]
  simp only [map_mul, map_pow, map_natCast]
  linear_combination algebraMap ℚ ℂ G.rationalFactor *
    algebraMap ℚ ℂ (eulerSiegelProduct D.localFactors r W.scalarWeight) *
    ((2 * (Real.pi : ℂ)) ^ ((r : ℂ) * (W.scalarWeight : ℂ)) *
      (hermitianGamma r (W.scalarWeight : ℂ))⁻¹ *
      tubeExpCharacter D.fourierIndex.matrix Z) * hpow2B
/-- Horizontal translation law and vertical cusp decay for `holomorphicSiegelFourierTerm`. -/
theorem holomorphicSiegelFourierTerm_translate_and_decay {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {W : SiegelEisensteinWeight r} (hW : IsConvergentHermitianWeight W)
    (G : GlobalBernoulliFactor) {D : HermitianLocalDecomposition r}
    (hD : IsCompatibleLocalDecomposition D) (S : Matrix (Fin r) (Fin r) ℂ) {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : holomorphicSiegelFourierTerm E W G D (tubeTranslate S Z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (D.fourierIndex.matrix * S).trace) *
        holomorphicSiegelFourierTerm E W G D Z ∧
      Filter.Tendsto (fun t : ℝ ↦ holomorphicSiegelFourierTerm E W G D
        (tubeScale t Z)) Filter.atTop (nhds 0) := by
  refine ⟨?_, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  · simp only [holomorphicSiegelFourierTerm, whittakerTubeMode_tubeTranslate]
    ring
  · let C : ℂ := algebraMap ℚ ℂ (normalizedSiegelCoeff W G D) *
      ((2 * (Real.pi : ℂ)) ^ ((r : ℂ) * (W.scalarWeight : ℂ)) *
        (hermitianGamma r (W.scalarWeight : ℂ))⁻¹)
    have hB : D.fourierIndex.matrix.PosDef := hD.1.2.1
    have hrate : 0 < 2 * Real.pi * hermitianTrace D.fourierIndex.matrix Z.imagPart :=
      mul_pos (mul_pos two_pos Real.pi_pos)
        (hermitianTrace_pos_of_posDef hZ hB)
    have hexp : Filter.Tendsto (fun t : ℝ ↦ ‖C‖ * Real.exp (-(2 * Real.pi * hermitianTrace
          D.fourierIndex.matrix Z.imagPart) * t)) Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = ‖C‖ * 0 by ring]
      exact Filter.Tendsto.const_mul ‖C‖ (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) Filter.tendsto_id))
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hZt := isTubeDomainPoint_tubeScale hZ ht
    rw [holomorphicSiegelFourierTerm_eq_normalized E hW G hD hZt, ← mul_assoc]
    change ‖C‖ * Real.exp (-(2 * Real.pi * hermitianTrace D.fourierIndex.matrix Z.imagPart) * t) =
      ‖C * tubeExpCharacter D.fourierIndex.matrix
        (tubeScale t Z)‖
    rw [norm_mul C (tubeExpCharacter D.fourierIndex.matrix (tubeScale t Z)),
      norm_tubeExpCharacter_eq hZt hB.isHermitian, imagPart_tubeScale,
      hermitianTrace_smul_real_right]
    congr 2
    ring

/-! ### Concrete Ground Verifications (`r = 2, 3`, `k = 6, 8`) and Sharpness Refutations -/

/-- Admissibility and distinct shifts for concrete weights (`r = 2, 3`) and Bernoulli factors. -/
theorem concrete_weights_and_bernoulli_admissible :
    IsConvergentHermitianWeight gaussianWeightRankTwo ∧
      IsConvergentHermitianWeight octicWeightRankTwo ∧
      IsConvergentHermitianWeight hermitianWeightRankThree ∧
      gaussianWeightRankTwo.archimedeanShift = 4 ∧ octicWeightRankTwo.archimedeanShift = 6 ∧
      hermitianWeightRankThree.archimedeanShift = 5 ∧
      IsNonzeroBernoulliFactor gaussianWeightSixBernoulli ∧
      IsNonzeroBernoulliFactor octicWeightEightBernoulli ∧
      IsNonzeroBernoulliFactor rankThreeWeightEightBernoulli := by
  simp [IsConvergentHermitianWeight, SiegelEisensteinWeight.archimedeanShift,
    IsNonzeroBernoulliFactor, gaussianWeightRankTwo, octicWeightRankTwo, hermitianWeightRankThree,
    gaussianWeightSixBernoulli, octicWeightEightBernoulli, rankThreeWeightEightBernoulli]
private lemma natDegree_linear_le (c : ℤ) : (1 + Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
  le_trans (Polynomial.natDegree_add_le _ _) (by
    simp only [Polynomial.natDegree_one, zero_le, sup_of_le_right]
    exact le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X]))
private lemma natDegree_term_le (c : ℤ) (n : ℕ) :
    (Polynomial.C c * Polynomial.X ^ n).natDegree ≤ n :=
  le_trans Polynomial.natDegree_mul_le (by simp)
/-- Normalization verification for all five concrete Hironaka factors (`q_v ∈ {2, 3, 5, 7}`). -/
theorem concrete_hironaka_factors_normalized : IsNormalizedHironakaFactor dyadicHironakaFactor ∧
      IsNormalizedHironakaFactor septenaryHironakaFactor ∧
      IsNormalizedHironakaFactor dyadicCubicValHironakaFactor ∧
      IsNormalizedHironakaFactor pentadicHironakaFactor ∧
      IsNormalizedHironakaFactor ternaryQuadraticValHironakaFactor := by
  refine ⟨⟨by decide, by simp [dyadicHironakaFactor], natDegree_linear_le 3⟩,
    ⟨by decide, by simp [septenaryHironakaFactor], ?_⟩,
    ⟨by decide, by simp [dyadicCubicValHironakaFactor], ?_⟩,
    ⟨by decide, by simp [pentadicHironakaFactor], natDegree_linear_le 4⟩,
    ⟨by decide, by simp [ternaryQuadraticValHironakaFactor], ?_⟩⟩
  · have hsub : (1 - 4 * Polynomial.X : Polynomial ℤ) = 1 + Polynomial.C (-4) * Polynomial.X := by
      simp [sub_eq_add_neg]
    rw [septenaryHironakaFactor, hsub]
    exact natDegree_linear_le (-4)
  · have hrew : dyadicCubicValHironakaFactor.defectPoly =
        ((1 + Polynomial.C 2 * Polynomial.X) + Polynomial.C (-1) * Polynomial.X ^ 2) +
          Polynomial.C 5 * Polynomial.X ^ 3 := by
      simp [dyadicCubicValHironakaFactor, sub_eq_add_neg]
    rw [hrew, dyadicCubicValHironakaFactor]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (natDegree_term_le 5 3))
    refine le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (natDegree_linear_le 2) (by decide))
        (le_trans (natDegree_term_le (-1) 2) (by decide)))
  · have hrew : ternaryQuadraticValHironakaFactor.defectPoly =
        (1 + Polynomial.C (-2) * Polynomial.X) + Polynomial.C 5 * Polynomial.X ^ 2 := by
      simp [ternaryQuadraticValHironakaFactor, sub_eq_add_neg]
    rw [hrew, ternaryQuadraticValHironakaFactor]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (natDegree_linear_le (-2)) (by decide)) (natDegree_term_le 5 2))
private lemma posDef_of_cholesky {r : ℕ} {L D M : Matrix (Fin r) (Fin r) ℂ}
    (hL : L.det = 1) (hD : D.PosDef) (hM : star L * D * L = M) : M.PosDef := by
  have hUnit : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (hL.symm ▸ isUnit_one)
  rw [← hM]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hUnit).mpr hD
/-- Non-diagonal `gaussianIndexRankTwo` is positive-definite and trace-dual over `ℤ[i]`. -/
theorem isIntegralPosDefHermitian_gaussianIndexRankTwo :
    IsIntegralPosDefHermitian gaussianIndexRankTwo := by
  have hτ : IsCMOrderGenerator Complex.I := isCMOrderGenerator_I
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, (1 + Complex.I) / 2], ![0, 1]]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, (7 : ℂ) / 2]
  have hDpos : D.PosDef :=
    Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by simp, by norm_num [Complex.pos_iff]⟩)
  have hchol : star L * D * L = gaussianIndexRankTwo.matrix := by
    rw [← Matrix.ext_iff]
    norm_num [Fin.forall_fin_two, L, D, gaussianIndexRankTwo, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff, map_ofNat]
  have hPos : gaussianIndexRankTwo.matrix.PosDef :=
    posDef_of_cholesky (by simp [L, Matrix.det_fin_two]) hDpos hchol
  have hDet2 : ((2 : ℂ) • gaussianIndexRankTwo.matrix).det = 14 := by
    rw [Matrix.det_smul, Fintype.card_fin, gaussianIndexRankTwo, Matrix.det_fin_two]
    norm_num [Complex.ext_iff]
  exact ⟨by decide, hPos, by decide,
    by simpa [gaussianIndexRankTwo] using hDet2, hτ, Fin.forall_fin_two.mpr
      ⟨⟨1, by simp [gaussianIndexRankTwo]⟩, ⟨4, by simp [gaussianIndexRankTwo]⟩⟩,
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨⟨2, 0, by norm_num [gaussianIndexRankTwo]⟩,
      ⟨1, 1, by norm_num [gaussianIndexRankTwo, Complex.ext_iff]⟩⟩, Fin.forall_fin_two.mpr
      ⟨⟨1, -1, by norm_num [gaussianIndexRankTwo, Complex.ext_iff]⟩,
       ⟨8, 0, by norm_num [gaussianIndexRankTwo]⟩⟩⟩⟩
/-- Producer certifying `IsTraceDualCMMatrix` for `gaussianIndexRankTwo`. -/
theorem isTraceDualCMMatrix_gaussianIndexRankTwo :
    IsTraceDualCMMatrix gaussianIndexRankTwo.cmGenerator gaussianIndexRankTwo.matrix :=
  isIntegralPosDefHermitian_gaussianIndexRankTwo.2.2.2.2
private lemma isIntegralPosDefHermitian_octicIndexRankTwo :
    IsIntegralPosDefHermitian octicIndexRankTwo := by
  have hτ : IsCMOrderGenerator (2 * Complex.I) :=
    ⟨by simp, 0, 4, by simp, by norm_num [Complex.ext_iff]⟩
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 1]]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 9]
  have hDpos : D.PosDef := Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  have hchol : star L * D * L = octicIndexRankTwo.matrix := by
    rw [← Matrix.ext_iff]
    norm_num [Fin.forall_fin_two, L, D, octicIndexRankTwo, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff]
  have hPos : octicIndexRankTwo.matrix.PosDef :=
    posDef_of_cholesky (by simp [L, Matrix.det_fin_two]) hDpos hchol
  have hDet2 : ((2 : ℂ) • octicIndexRankTwo.matrix).det = 72 := by
    rw [Matrix.det_smul, Fintype.card_fin, octicIndexRankTwo, Matrix.det_fin_two]
    norm_num [Complex.ext_iff]
  exact ⟨by decide, hPos, by decide,
    by simpa [octicIndexRankTwo] using hDet2, hτ, Fin.forall_fin_two.mpr
      ⟨⟨2, by simp [octicIndexRankTwo]⟩, ⟨11, by simp [octicIndexRankTwo]⟩⟩,
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨⟨4, 0, by norm_num [octicIndexRankTwo]⟩,
      ⟨0, 2, by norm_num [octicIndexRankTwo, Complex.ext_iff]⟩⟩, Fin.forall_fin_two.mpr
      ⟨⟨0, -2, by norm_num [octicIndexRankTwo, Complex.ext_iff]⟩,
       ⟨22, 0, by norm_num [octicIndexRankTwo]⟩⟩⟩⟩
private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl
private lemma isIntegralPosDefHermitian_hermitianIndexRankThree :
    IsIntegralPosDefHermitian hermitianIndexRankThree := by
  have hτ : IsCMOrderGenerator (1 + Complex.I) :=
    ⟨by simp, 1, 2, by norm_num [Complex.ext_iff], by norm_num [Complex.ext_iff]⟩
  let L : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, (1 + Complex.I) / 2, 0], ![0, 1, 0], ![0, 0, 1]]
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, (5 : ℂ) / 2, 2]
  have hDpos : D.PosDef := Matrix.PosDef.diagonal
    (forall_fin_three.mpr ⟨by simp, by norm_num [Complex.pos_iff], by simp⟩)
  have hchol : star L * D * L = hermitianIndexRankThree.matrix := by
    rw [← Matrix.ext_iff]
    norm_num [forall_fin_three, L, D, hermitianIndexRankThree, Matrix.mul_apply,
      Fin.sum_univ_three, Complex.ext_iff, map_ofNat]
  have hPos : hermitianIndexRankThree.matrix.PosDef :=
    posDef_of_cholesky (by simp [L, Matrix.det_fin_three]) hDpos hchol
  have hDet2 : ((2 : ℂ) • hermitianIndexRankThree.matrix).det = 40 := by
    rw [Matrix.det_smul, Fintype.card_fin, hermitianIndexRankThree, Matrix.det_fin_three]
    norm_num [Complex.ext_iff]
  exact ⟨by decide, hPos, by decide,
    by simpa [hermitianIndexRankThree] using hDet2, hτ, forall_fin_three.mpr
      ⟨⟨1, by simp [hermitianIndexRankThree]⟩, ⟨3, by simp [hermitianIndexRankThree]⟩,
       ⟨2, by simp [hermitianIndexRankThree]⟩⟩,
    forall_fin_three.mpr ⟨forall_fin_three.mpr ⟨⟨2, 0, by norm_num [hermitianIndexRankThree]⟩,
      ⟨0, 1, by norm_num [hermitianIndexRankThree, Complex.ext_iff]⟩,
      ⟨0, 0, by norm_num [hermitianIndexRankThree]⟩⟩, forall_fin_three.mpr
      ⟨⟨2, -1, by norm_num [hermitianIndexRankThree, Complex.ext_iff]⟩,
       ⟨6, 0, by norm_num [hermitianIndexRankThree]⟩,
       ⟨0, 0, by norm_num [hermitianIndexRankThree]⟩⟩, forall_fin_three.mpr
      ⟨⟨0, 0, by norm_num [hermitianIndexRankThree]⟩,
       ⟨0, 0, by norm_num [hermitianIndexRankThree]⟩,
       ⟨4, 0, by norm_num [hermitianIndexRankThree]⟩⟩⟩⟩
/-- Ground witnesses for CM orders (`2i, 1 + i`), trace-dual lattices, and unimodular shears. -/
theorem concrete_cm_orders_and_unimodular_shears :
    IsCMOrderGenerator octicIndexRankTwo.cmGenerator ∧
      IsCMOrderGenerator hermitianIndexRankThree.cmGenerator ∧
      InCMOrder Complex.I (3 + 2 * Complex.I) ∧ InCMOrder (1 + Complex.I) (5 - Complex.I) ∧
      IsTraceDualCMMatrix octicIndexRankTwo.cmGenerator octicIndexRankTwo.matrix ∧
      IsTraceDualCMMatrix hermitianIndexRankThree.cmGenerator hermitianIndexRankThree.matrix ∧
      IsUnimodularCMMatrix Complex.I gaussianShearUnimod2 ∧ gaussianShearUnimod2 ≠ 1 ∧
      IsUnimodularCMMatrix (1 + Complex.I) eisensteinShearUnimod3 ∧ eisensteinShearUnimod3 ≠ 1 := by
  have hI2 := isIntegralPosDefHermitian_octicIndexRankTwo
  have hI3 := isIntegralPosDefHermitian_hermitianIndexRankThree
  have hin1 : InCMOrder Complex.I (3 + 2 * Complex.I) := ⟨3, 2, by norm_num⟩
  have hin2 : InCMOrder (1 + Complex.I) (5 - Complex.I) := by
    refine ⟨6, -1, ?_⟩
    push_cast
    ring
  have hu2 : IsUnimodularCMMatrix Complex.I gaussianShearUnimod2 := by
    refine ⟨Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
      ⟨⟨1, 0, by simp [gaussianShearUnimod2]⟩, ⟨0, 1, by simp [gaussianShearUnimod2]⟩⟩,
      Fin.forall_fin_two.mpr ⟨⟨0, 0, by simp [gaussianShearUnimod2]⟩,
      ⟨1, 0, by simp [gaussianShearUnimod2]⟩⟩⟩, ?_⟩
    simp [gaussianShearUnimod2, Matrix.det_fin_two]
  have hne2 : gaussianShearUnimod2 ≠ 1 :=
    fun h1 ↦ by simpa [gaussianShearUnimod2] using congr_fun (congr_fun h1 0) 1
  have hu3 : IsUnimodularCMMatrix (1 + Complex.I) eisensteinShearUnimod3 := by
    refine ⟨forall_fin_three.mpr ⟨forall_fin_three.mpr
      ⟨⟨1, 0, by simp [eisensteinShearUnimod3]⟩, ⟨0, 1, by simp [eisensteinShearUnimod3]⟩,
       ⟨0, 0, by simp [eisensteinShearUnimod3]⟩⟩, forall_fin_three.mpr
      ⟨⟨0, 0, by simp [eisensteinShearUnimod3]⟩, ⟨1, 0, by simp [eisensteinShearUnimod3]⟩,
       ⟨1, 0, by simp [eisensteinShearUnimod3]⟩⟩, forall_fin_three.mpr
      ⟨⟨0, 0, by simp [eisensteinShearUnimod3]⟩, ⟨0, 0, by simp [eisensteinShearUnimod3]⟩,
       ⟨1, 0, by simp [eisensteinShearUnimod3]⟩⟩⟩, ?_⟩
    simp [eisensteinShearUnimod3, Matrix.det_fin_three]
  have hne3 : eisensteinShearUnimod3 ≠ 1 :=
    fun h1 ↦ by simpa [eisensteinShearUnimod3] using congr_fun (congr_fun h1 1) 2
  exact ⟨hI2.2.2.2.2.1, hI3.2.2.2.2.1, hin1, hin2, hI2.2.2.2.2, hI3.2.2.2.2, hu2, hne2, hu3, hne3⟩
private lemma mk_compat_two {r : ℕ} {B : HermitianFourierIndex r} {L₁ L₂ : HironakaLocalFactor}
    (hB : IsIntegralPosDefHermitian B) (hL₁ : IsNormalizedHironakaFactor L₁)
    (hL₂ : IsNormalizedHironakaFactor L₂) (hne : L₁.primeNorm ≠ L₂.primeNorm)
    (hprod : L₁.primeNorm ^ L₁.detValuation * (L₂.primeNorm ^ L₂.detValuation * 1) =
      B.scaledDetNorm) :
    IsCompatibleLocalDecomposition { fourierIndex := B, localFactors := [L₁, L₂] } := by
  refine ⟨hB, ?_, by simp [hne], hprod⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro L (rfl | rfl)
  · exact hL₁
  · exact hL₂
/-- Joint verification of Hermitian lattices, decompositions, Hecke terms, and cyclotomic bounds. -/
theorem concrete_decompositions_and_hecke_bounded :
    IsIntegralPosDefHermitian gaussianIndexRankTwo ∧ IsIntegralPosDefHermitian octicIndexRankTwo ∧
      IsIntegralPosDefHermitian hermitianIndexRankThree ∧
      IsCompatibleLocalDecomposition gaussianDecompositionRankTwo ∧
      IsCompatibleLocalDecomposition octicDecompositionRankTwo ∧
      IsCompatibleLocalDecomposition hermitianDecompositionRankThree ∧
      0 < dyadicHeckeTerm.cosetScale ∧ 0 < ternaryHeckeTerm.cosetScale ∧
      HasBoundedCyclotomicDenom gaussianWeightSixBernoulli.cyclotomicConductor
        gaussianWeightSixBernoulli.clausenDenom
        (algebraMap ℚ (CyclotomicField gaussianWeightSixBernoulli.cyclotomicConductor ℚ)
          (normalizedSiegelCoeff gaussianWeightRankTwo gaussianWeightSixBernoulli
            gaussianDecompositionRankTwo)) ∧
      HasBoundedCyclotomicDenom rankThreeWeightEightBernoulli.cyclotomicConductor
        rankThreeWeightEightBernoulli.clausenDenom
        (algebraMap ℚ (CyclotomicField rankThreeWeightEightBernoulli.cyclotomicConductor ℚ)
          (normalizedSiegelCoeff hermitianWeightRankThree rankThreeWeightEightBernoulli
            hermitianDecompositionRankThree)) ∧
      (∃ n : ℤ, (425 : ℚ) * normalizedSiegelCoeff octicWeightRankTwo
        octicWeightEightBernoulli octicDecompositionRankTwo = (n : ℚ)) := by
  have hc := concrete_hironaka_factors_normalized
  have hwb := concrete_weights_and_bernoulli_admissible
  have hI1 := isIntegralPosDefHermitian_gaussianIndexRankTwo
  have hI2 := isIntegralPosDefHermitian_octicIndexRankTwo
  have hI3 := isIntegralPosDefHermitian_hermitianIndexRankThree
  have hD1 : IsCompatibleLocalDecomposition gaussianDecompositionRankTwo :=
    mk_compat_two hI1 hc.1 hc.2.1 (by decide) (by decide)
  have hD2 : IsCompatibleLocalDecomposition octicDecompositionRankTwo :=
    mk_compat_two hI2 hc.2.2.1 hc.2.2.2.2 (by decide) (by decide)
  have hD3 : IsCompatibleLocalDecomposition hermitianDecompositionRankThree :=
    mk_compat_two hI3 hc.2.2.1 hc.2.2.2.1 (by decide) (by decide)
  exact ⟨hI1, hI2, hI3, hD1, hD2, hD3, by decide, by decide,
    (hasBoundedCyclotomicDenom_at_conductor hwb.1 hwb.2.2.2.2.2.2.1 hD1).2,
    (hasBoundedCyclotomicDenom_at_conductor hwb.2.2.1 hwb.2.2.2.2.2.2.2.2 hD3).2,
    (braun_shimura_bounded_denominators_clausen hwb.2.1 hwb.2.2.2.2.2.2.2.1).2.2
      octicDecompositionRankTwo hD2⟩
private lemma fourierTerm_ne_zero {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {W : SiegelEisensteinWeight r} (hW : IsConvergentHermitianWeight W)
    {G : GlobalBernoulliFactor} (hG : IsNonzeroBernoulliFactor G)
    {D : HermitianLocalDecomposition r} (hD : IsCompatibleLocalDecomposition D)
    {Z : TubeDomainPoint r} (hZ : IsTubeDomainPoint Z)
    (hc : cancelledEulerInt D.localFactors r W.scalarWeight ≠ 0) :
    holomorphicSiegelFourierTerm E W G D Z ≠ 0 := by
  rw [holomorphicSiegelFourierTerm_eq_normalized E hW G hD hZ]
  have hn : algebraMap ℚ ℂ (normalizedSiegelCoeff W G D) ≠ 0 := by
    rw [map_ne_zero, normalizedSiegelCoeff_eq_cancelled hW G hD]
    exact mul_ne_zero hG.rationalFactor_ne_zero (Int.cast_ne_zero.mpr hc)
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : tubeExpCharacter D.fourierIndex.matrix Z ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_tubeExpCharacter_eq hZ hD.1.2.1.isHermitian).trans_ne
      (Real.exp_pos _).ne')
  exact mul_ne_zero hn (mul_ne_zero (mul_ne_zero
    (fun h0 ↦ h2pi ((Complex.cpow_eq_zero_iff _ _).mp h0).1)
    (inv_ne_zero hW.isRegularHermitianGamma.2)) hexp)
/-- Non-vanishing of concrete rank-`2` and rank-`3` holomorphic Siegel-Whittaker Fourier terms. -/
theorem concrete_siegel_whittaker_bridge_nonvanishing :
    holomorphicSiegelFourierTerm linearWhittakerEnvelope2 gaussianWeightRankTwo
        gaussianWeightSixBernoulli gaussianDecompositionRankTwo offDiagTubePoint2 ≠ 0 ∧
      holomorphicSiegelFourierTerm cubicWhittakerEnvelope3 hermitianWeightRankThree
        rankThreeWeightEightBernoulli hermitianDecompositionRankThree diagTubePoint3 ≠ 0 := by
  have hwb := concrete_weights_and_bernoulli_admissible
  have hdh := concrete_decompositions_and_hecke_bounded
  refine ⟨fourierTerm_ne_zero _ hwb.1 hwb.2.2.2.2.2.2.1 hdh.2.2.2.1
    isTubeDomainPoint_offDiagTubePoint2.2.2 ?_, fourierTerm_ne_zero _ hwb.2.2.1
    hwb.2.2.2.2.2.2.2.2 hdh.2.2.2.2.2.1 isTubeDomainPoint_diagTubePoint3.2.2 ?_⟩
  · simp [gaussianDecompositionRankTwo, gaussianWeightRankTwo, cancelledEulerInt,
      HironakaLocalFactor.cancelledLocalInt, dyadicHironakaFactor, septenaryHironakaFactor,
      Finset.sum_range_succ, Polynomial.coeff_one]
  · simp [hermitianDecompositionRankThree, hermitianWeightRankThree, cancelledEulerInt,
      HironakaLocalFactor.cancelledLocalInt, dyadicCubicValHironakaFactor, pentadicHironakaFactor,
      Finset.sum_range_succ, sub_eq_add_neg, add_assoc, Polynomial.coeff_one, Polynomial.coeff_X]
private lemma rat_mul_inv_pow_not_int {M q s : ℕ} (hM : 0 < M) (hq : 2 ≤ q) (hs : 0 < s) :
    ∀ n : ℤ, (M : ℚ) * ((q : ℚ) ^ (-((M * s : ℕ) : ℤ))) ≠ (n : ℚ) := by
  intro n hn
  have hpow_gt : M < q ^ (M * s) := by
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : 2 ^ M ≤ q ^ M := Nat.pow_le_pow_left hq M
    have h3 : q ^ M ≤ q ^ (M * s) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right M hs)
    omega
  have hqpos : (0 : ℚ) < (q : ℚ) ^ (M * s) := by positivity
  have hx_eq : (M : ℚ) * ((q : ℚ) ^ (-((M * s : ℕ) : ℤ))) = (M : ℚ) / ((q : ℚ) ^ (M * s)) := by
    rw [div_eq_mul_inv, zpow_neg, zpow_natCast]
  have hx_pos : (0 : ℚ) < (n : ℚ) := by
    rw [← hn, hx_eq]
    exact div_pos (by exact_mod_cast hM) hqpos
  have hx_lt_one : (n : ℚ) < 1 := by
    rw [← hn, hx_eq, div_lt_one hqpos]
    exact_mod_cast hpow_gt
  have hn_pos : 0 < n := Int.cast_pos.mp hx_pos
  have hn_lt : n < 1 := by exact_mod_cast hx_lt_one
  omega
/-- Sharpness I: dropping `deg F_{v, B} ≤ e_v(B)` destroys any `B`-independent bound `M`. -/
theorem sharpness_degree_excess_unbounded_denom {q r k : ℕ} (hq : 2 ≤ q) (hrk : r < k)
    (ev : ℕ) {M : ℕ} (hM : 0 < M) : ∃ L : HironakaLocalFactor,
      L.primeNorm = q ∧ L.detValuation = ev ∧ L.defectPoly.coeff 0 = 1 ∧
        ev < L.defectPoly.natDegree ∧ ∀ n : ℤ, (M : ℚ) * L.cancelledLocalFactor r k ≠ (n : ℚ) := by
  let d : ℕ := ev + M
  let P : Polynomial ℤ := 1 + Polynomial.X ^ d
  have hd_pos : 0 < d := by omega
  have hP0 : P.coeff 0 = 1 := by simp [P, Polynomial.coeff_X_pow, hd_pos.ne]
  have hPdeg : P.natDegree = d := by
    have hlt : (1 : Polynomial ℤ).natDegree < (Polynomial.X ^ d : Polynomial ℤ).natDegree := by
      simp [hd_pos]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hev_lt : ev < P.natDegree := by
    rw [hPdeg]
    omega
  refine ⟨⟨q, ev, P⟩, rfl, rfl, hP0, hev_lt, fun n hn ↦ ?_⟩
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have heval : evalPolyAtZPow P q ((r : ℤ) - (k : ℤ)) =
      1 + ((q : ℚ) ^ ((r : ℤ) - (k : ℤ))) ^ d := by simp [evalPolyAtZPow, P]
  have hsub : (k : ℤ) - (r : ℤ) = ((k - r : ℕ) : ℤ) := by omega
  have hexp1 : (ev : ℤ) * ((k : ℤ) - (r : ℤ)) = ((ev * (k - r) : ℕ) : ℤ) := by
    rw [hsub, Nat.cast_mul]
  have hexp2 : (ev : ℤ) * ((k : ℤ) - (r : ℤ)) + ((r : ℤ) - (k : ℤ)) * (d : ℤ) =
      -((M * (k - r) : ℕ) : ℤ) := by
    have hdZ : (d : ℤ) = (ev : ℤ) + (M : ℤ) := by simp [d]
    rw [hdZ, Nat.cast_mul, ← hsub]
    ring
  have hcancel : (HironakaLocalFactor.mk q ev P).cancelledLocalFactor r k =
      (((q : ℤ) ^ (ev * (k - r)) : ℤ) : ℚ) + (q : ℚ) ^ (-((M * (k - r) : ℕ) : ℤ)) := by
    rw [HironakaLocalFactor.cancelledLocalFactor, HironakaLocalFactor.localDetWeightPower,
      HironakaLocalFactor.localSiegelValue, heval]
    simp only [mul_add, mul_one]
    rw [← zpow_natCast ((q : ℚ) ^ ((r : ℤ) - (k : ℤ))) d, ← zpow_mul, ← zpow_add₀ hq0, hexp2]
    congr 1
    rw [hexp1, zpow_natCast, Int.cast_pow, Int.cast_natCast]
  rw [hcancel, mul_add] at hn
  have hrem : (M : ℚ) * (q : ℚ) ^ (-((M * (k - r) : ℕ) : ℤ)) =
      ((n - (M : ℤ) * (q : ℤ) ^ (ev * (k - r)) : ℤ) : ℚ) := by
    push_cast at hn ⊢
    linarith
  exact rat_mul_inv_pow_not_int hM hq (show 0 < k - r by omega) _ hrem
/-- Sharpness II: sub-threshold weights `k < r` admit no `B`-independent clearing bound `M`. -/
theorem sharpness_subthreshold_weight_unbounded_denom {q r k : ℕ} (hq : 2 ≤ q) (hkr : k < r)
    {M : ℕ} (hM : 0 < M) :
    ∃ L : HironakaLocalFactor, IsNormalizedHironakaFactor L ∧ L.primeNorm = q ∧
        ∀ n : ℤ, (M : ℚ) * L.cancelledLocalFactor r k ≠ (n : ℚ) := by
  refine ⟨⟨q, M, 1⟩, ⟨hq, by simp, by simp⟩, rfl, fun n hn ↦ ?_⟩
  have hsub : ((r - k : ℕ) : ℤ) = (r : ℤ) - (k : ℤ) := by omega
  have hexp : (M : ℤ) * ((k : ℤ) - (r : ℤ)) = -((M * (r - k) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hsub]
    ring
  have hval : (HironakaLocalFactor.mk q M 1).cancelledLocalFactor r k =
      (q : ℚ) ^ (-((M * (r - k) : ℕ) : ℤ)) := by
    rw [HironakaLocalFactor.cancelledLocalFactor, HironakaLocalFactor.localDetWeightPower,
      HironakaLocalFactor.localSiegelValue]
    simp only [evalPolyAtZPow_one, mul_one]
    rw [hexp]
  rw [hval] at hn
  exact rat_mul_inv_pow_not_int hM hq (show 0 < r - k by omega) n hn
/-- Boundary weight `k = 4 = 2r` exceeds `r + 1 = 3` yet fails `IsConvergentHermitianWeight`. -/
theorem sharpness_boundary_weight_not_convergent : 2 + 1 < boundaryWeightRankTwo.scalarWeight ∧
    ¬ IsConvergentHermitianWeight boundaryWeightRankTwo ∧ ∀ {r : ℕ} (W : SiegelEisensteinWeight r),
      W.scalarWeight ≤ 2 * r → ¬ IsConvergentHermitianWeight W :=
  ⟨by decide, fun h ↦ absurd h.2.1 (by decide), fun _ _ h ↦ absurd h.2.1 (by omega)⟩
/-- Degenerate `singularIndexRankTwo` (`det = 0`) refutes `IsIntegralPosDefHermitian`. -/
theorem sharpness_singular_index_not_posDef : singularIndexRankTwo.matrix.IsHermitian ∧
    singularIndexRankTwo.matrix.det = 0 ∧ ¬ IsUnit singularIndexRankTwo.matrix.det ∧
    ¬ singularIndexRankTwo.matrix.PosDef ∧ ¬ IsIntegralPosDefHermitian singularIndexRankTwo ∧
    ∀ {r : ℕ} (B : HermitianFourierIndex r),
      B.matrix.det = 0 → ¬ IsIntegralPosDefHermitian B := by
  have hHer : singularIndexRankTwo.matrix.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    norm_num [Fin.forall_fin_two, singularIndexRankTwo]
  have hDet0 : singularIndexRankTwo.matrix.det = 0 := by
    simp [singularIndexRankTwo, Matrix.det_fin_two]
  have hNotUnit : ¬ IsUnit singularIndexRankTwo.matrix.det := hDet0 ▸ not_isUnit_zero
  have hNotPos : ¬ singularIndexRankTwo.matrix.PosDef :=
    fun hPos ↦ hNotUnit ((Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit)
  have hUniv : ∀ {r : ℕ} (B : HermitianFourierIndex r),
      B.matrix.det = 0 → ¬ IsIntegralPosDefHermitian B := fun B h0 hInt ↦
    not_isUnit_zero (h0 ▸ (Matrix.isUnit_iff_isUnit_det B.matrix).mp hInt.2.1.isUnit)
  exact ⟨hHer, hDet0, hNotUnit, hNotPos, hUniv singularIndexRankTwo hDet0, hUniv⟩

end Automorphic.SiegelFourierAlgebraicity
