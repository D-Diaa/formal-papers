module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Unitary Matrix Doubling Positivity and Schur Cubature

This module formalizes finite-dimensional algebraic and discrete-cubature models of local
unitary doubling identities for $(U(n), U(m))$ under standard Lean axioms. No continuous Haar
measure, topological Schwartz space, or non-archimedean local-field integration is imported;
the doubling pairings are finite weighted sums over unitary matrices capturing the underlying
Bochner--Gram, Schur--Hadamard, seesaw-factorization, and single-coset collapse identities.

## Main declarations

* `IsUnitaryMatrix`, `IsNonnegDoublingPair`, `IsThetaStableRange`, `IsStableThetaPair`,
  `criticalDoublingPoint`, `criticalDoublingPoint_nonneg_iff`, `hermInner`, `vecNormSq`,
  `normSq_hermInner_le`, `IsUnitaryRep`, `matrixCoeff`, `bochnerGram_matrixCoeff_eq_vecNormSq`,
  `IsPosDefUnitaryKernel`, `isPosDefUnitaryKernel_hadamard_matrixCoeff`: concrete unitary
  matrices, doubling rank predicates (distinguishing $n \le m$, the classical theta stable
  range $2n \le m$, and the restricted condition $2 \le n \le m$), unitary representations,
  Bochner--Gram positivity, and the Schur--Hadamard product theorem.
* `archGaussian`, `weilSchwartzAct`, `gaussWeilFunc`, `gaussWeilSection`,
  `seesawDoublingIntegral_eq_theta_normSq`, `ramifiedDoublingIntegral_collapse`,
  `exists_ramified_test_section_pos_of_pos`, `archGaussianDoublingIntegral_pos_of_theta`,
  `multiPlaceDoublingProduct_re_pos`, `exists_det_gram_ne_zero_iff_le`: Frobenius/Gaussian
  matrix kernels, finite-cubature seesaw factorization, single-coset collapse and positivity,
  finite-product positivity, and the Gram-determinant rank obstruction.
-/

@[expose] public section

namespace RepresentationTheory.MatrixDoublingPositivity

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

/-! ### 1. Concrete Unitary Matrices, Stable Theta Ranks, and Hermitian Inner Products -/

/-- Unbundled predicate asserting that $g \in M_n(\mathbb{C})$ belongs to $U(n)$. -/
def IsUnitaryMatrix (n : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  g * g.conjTranspose = 1 ∧ g.conjTranspose * g = 1
/-- Nonnegative critical-point rank condition $n \le m$, equivalent to $s_0(n, m) \ge 0$. -/
def IsNonnegDoublingPair (n m : ℕ) : Prop := n ≤ m
/-- Classical Howe--Li theta stable range $2 n \le m$ for the unitary dual pair
$(U(n), U(m))$. -/
def IsThetaStableRange (n m : ℕ) : Prop := 2 * n ≤ m
/-- Restricted nonnegative doubling rank condition $2 \le n \le m$ (excluding $n \le 1$;
distinct from the classical theta stable range `IsThetaStableRange` $2 n \le m$). -/
def IsStableThetaPair (n m : ℕ) : Prop := 2 ≤ n ∧ n ≤ m
/-- Critical Siegel--Weil doubling evaluation point $s_0 = (m - n) / 2 \in \mathbb{R}$. -/
def criticalDoublingPoint (n m : ℕ) : ℝ := ((m : ℝ) - (n : ℝ)) / 2
@[scoped simp] theorem isUnitaryMatrix_one (n : ℕ) : IsUnitaryMatrix n 1 := by
  exact ⟨by simp, by simp⟩
theorem isUnitaryMatrix_conjTranspose {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) : IsUnitaryMatrix n g.conjTranspose := by
  exact ⟨by simpa using hg.2, by simpa using hg.1⟩
theorem isUnitaryMatrix_mul {n : ℕ} {g h : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) (hh : IsUnitaryMatrix n h) : IsUnitaryMatrix n (g * h) := by
  have hright : (g * h) * (g * h).conjTranspose = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      g * h * (h.conjTranspose * g.conjTranspose)
        = g * (h * h.conjTranspose) * g.conjTranspose := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hh.1, Matrix.mul_one, hg.1]
  exact ⟨hright, mul_eq_one_comm.mp hright⟩
theorem inv_eq_conjTranspose_of_isUnitaryMatrix {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) : g⁻¹ = g.conjTranspose := Matrix.inv_eq_right_inv hg.1
theorem isUnitaryMatrix_inv {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) : IsUnitaryMatrix n g⁻¹ := by
  rw [inv_eq_conjTranspose_of_isUnitaryMatrix hg]
  exact isUnitaryMatrix_conjTranspose hg
theorem normSq_det_of_isUnitaryMatrix {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) : Complex.normSq g.det = 1 := by
  have hdet : (g * g.conjTranspose).det = (1 : Matrix (Fin n) (Fin n) ℂ).det := by rw [hg.1]
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj]
  exact hdet
private lemma rpow_normSq_det_of_isUnitaryMatrix {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) (s₀ : ℝ) : Real.rpow (Complex.normSq g.det) s₀ = 1 := by
  rw [normSq_det_of_isUnitaryMatrix hg]
  exact Real.one_rpow s₀
theorem isNonnegDoublingPair_of_isThetaStableRange {n m : ℕ}
    (hnm : IsThetaStableRange n m) : IsNonnegDoublingPair n m := by
  unfold IsThetaStableRange at hnm
  unfold IsNonnegDoublingPair
  omega
theorem isNonnegDoublingPair_of_isStableThetaPair {n m : ℕ}
    (hnm : IsStableThetaPair n m) : IsNonnegDoublingPair n m :=
  hnm.2
theorem criticalDoublingPoint_nonneg_iff (n m : ℕ) :
    0 ≤ criticalDoublingPoint n m ↔ IsNonnegDoublingPair n m := by
  unfold criticalDoublingPoint IsNonnegDoublingPair
  constructor
  · intro h
    have hle : (n : ℝ) ≤ (m : ℝ) := by linarith
    exact Nat.cast_le.mp hle
  · intro h
    linarith [show (n : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr h]
theorem criticalDoublingPoint_nonneg_of_le {n m : ℕ} (hnm : n ≤ m) :
    0 ≤ criticalDoublingPoint n m :=
  (criticalDoublingPoint_nonneg_iff n m).mpr hnm
theorem criticalDoublingPoint_nonneg {n m : ℕ} (hnm : IsStableThetaPair n m) :
    0 ≤ criticalDoublingPoint n m :=
  criticalDoublingPoint_nonneg_of_le hnm.2
@[scoped simp] theorem criticalDoublingPoint_self (n : ℕ) : criticalDoublingPoint n n = 0 := by
  unfold criticalDoublingPoint
  ring
/-- Standard Hermitian inner product $\langle x, y \rangle = \sum_k x_k \overline{y_k}$ on
$\mathbb{C}^d$, linear in the first argument and conjugate-linear in the second. -/
def hermInner {d : ℕ} (x y : Fin d → ℂ) : ℂ := ∑ k : Fin d, x k * star (y k)
/-- Squared Euclidean norm $\|x\|^2 = \sum_k |x_k|^2$ on $\mathbb{C}^d$. -/
def vecNormSq {d : ℕ} (x : Fin d → ℂ) : ℝ := ∑ k : Fin d, Complex.normSq (x k)
@[scoped simp] theorem hermInner_zero_left {d : ℕ} (y : Fin d → ℂ) : hermInner 0 y = 0 := by
  simp [hermInner]
@[scoped simp] theorem hermInner_zero_right {d : ℕ} (x : Fin d → ℂ) : hermInner x 0 = 0 := by
  simp [hermInner]
private lemma hermInner_add_left {d : ℕ} (x₁ x₂ y : Fin d → ℂ) :
    hermInner (x₁ + x₂) y = hermInner x₁ y + hermInner x₂ y := by
  simp [hermInner, add_mul, Finset.sum_add_distrib]
private lemma hermInner_add_right {d : ℕ} (x y₁ y₂ : Fin d → ℂ) :
    hermInner x (y₁ + y₂) = hermInner x y₁ + hermInner x y₂ := by
  simp [hermInner, mul_add, Finset.sum_add_distrib]
private lemma hermInner_smul_left {d : ℕ} (a : ℂ) (x y : Fin d → ℂ) :
    hermInner (a • x) y = a * hermInner x y := by
  simp [hermInner, Finset.mul_sum, mul_assoc]
private lemma hermInner_smul_right {d : ℕ} (a : ℂ) (x y : Fin d → ℂ) :
    hermInner x (a • y) = star a * hermInner x y := by
  unfold hermInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring
private lemma hermInner_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin d → ℂ) (y : Fin d → ℂ) :
    hermInner (∑ i ∈ s, f i) y = ∑ i ∈ s, hermInner (f i) y := by
  unfold hermInner
  trans ∑ k : Fin d, ∑ i ∈ s, f i k * star (y k)
  · exact Finset.sum_congr rfl fun k hk => by rw [Finset.sum_apply, Finset.sum_mul]
  · exact Finset.sum_comm
private lemma hermInner_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (x : Fin d → ℂ) (g : ι → Fin d → ℂ) :
    hermInner x (∑ j ∈ s, g j) = ∑ j ∈ s, hermInner x (g j) := by
  unfold hermInner
  trans ∑ k : Fin d, ∑ j ∈ s, x k * star (g j k)
  · exact Finset.sum_congr rfl fun k hk => by rw [Finset.sum_apply, star_sum, Finset.mul_sum]
  · exact Finset.sum_comm
@[scoped simp] theorem star_hermInner {d : ℕ} (x y : Fin d → ℂ) :
    star (hermInner x y) = hermInner y x := by
  unfold hermInner
  rw [star_sum]
  exact Finset.sum_congr rfl fun k hk => by simp [mul_comm]
@[scoped simp] theorem hermInner_self_eq_vecNormSq {d : ℕ} (x : Fin d → ℂ) :
    hermInner x x = Complex.ofReal (vecNormSq x) := by
  unfold hermInner vecNormSq
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k hk => Complex.mul_conj (x k)
@[scoped simp] theorem hermInner_self_im {d : ℕ} (x : Fin d → ℂ) : (hermInner x x).im = 0 := by
  rw [hermInner_self_eq_vecNormSq]
  exact Complex.ofReal_im (vecNormSq x)
@[scoped simp] theorem hermInner_self_re {d : ℕ} (x : Fin d → ℂ) :
    (hermInner x x).re = vecNormSq x := by
  rw [hermInner_self_eq_vecNormSq]
  exact Complex.ofReal_re (vecNormSq x)
theorem vecNormSq_nonneg {d : ℕ} (x : Fin d → ℂ) : 0 ≤ vecNormSq x := by
  exact Finset.sum_nonneg fun k hk => Complex.normSq_nonneg (x k)
theorem vecNormSq_eq_zero_iff {d : ℕ} (x : Fin d → ℂ) : vecNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro hzero
    have hall : ∀ k ∈ (Finset.univ : Finset (Fin d)), Complex.normSq (x k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k hk => Complex.normSq_nonneg (x k)).mp hzero
    ext k
    exact Complex.normSq_eq_zero.mp (hall k (Finset.mem_univ k))
  · intro hx
    subst hx
    simp [vecNormSq]
private lemma vecNormSq_pos_of_ne_zero {d : ℕ} {x : Fin d → ℂ} (hx : x ≠ 0) : 0 < vecNormSq x :=
  lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm fun hz => hx ((vecNormSq_eq_zero_iff x).mp hz))
/-- Hermitian Cauchy--Schwarz inequality $|\langle x, y \rangle|^2 \le \|x\|^2 \|y\|^2$. -/
theorem normSq_hermInner_le {d : ℕ} (x y : Fin d → ℂ) :
    Complex.normSq (hermInner x y) ≤ vecNormSq x * vecNormSq y := by
  by_cases hy : y = 0
  · subst hy
    simp [vecNormSq]
  · have hypos : 0 < vecNormSq y := vecNormSq_pos_of_ne_zero hy
    let c : ℂ := hermInner x y
    let ny : ℂ := Complex.ofReal (vecNormSq y)
    let z : Fin d → ℂ := ny • x + (-c) • y
    have hz_nonneg : 0 ≤ vecNormSq z := vecNormSq_nonneg z
    have hcc : c * star c = Complex.ofReal (Complex.normSq c) := Complex.mul_conj c
    have hz_calc : hermInner z z =
        Complex.ofReal (vecNormSq y * (vecNormSq x * vecNormSq y - Complex.normSq c)) := by
      have hexp : hermInner z z =
          ny * star ny * hermInner x x + ny * star (-c) * c +
          (-c) * star ny * hermInner y x + (-c) * star (-c) * hermInner y y := by
        simp only [z, c, hermInner_add_left, hermInner_add_right,
          hermInner_smul_left, hermInner_smul_right]
        ring
      rw [hexp, (star_hermInner x y).symm, star_neg, show star ny = ny by simp [ny],
        hermInner_self_eq_vecNormSq, hermInner_self_eq_vecNormSq]
      simp only [ny]
      push_cast
      linear_combination (-Complex.ofReal (vecNormSq y)) * hcc
    have hz_re : vecNormSq z = vecNormSq y * (vecNormSq x * vecNormSq y - Complex.normSq c) := by
      rw [← hermInner_self_re z, hz_calc, Complex.ofReal_re]
    rw [hz_re] at hz_nonneg
    linarith [nonneg_of_mul_nonneg_right hz_nonneg hypos]
/-! ### 2. Unitary Group Representations, Matrix Coefficients, and Bochner--Gram Positivity -/

/-- Type of matrix-indexed actions $M_n(\mathbb{C}) \to (\mathbb{C}^d \to \mathbb{C}^d)$. -/
abbrev UnitaryAct (n d : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ → (Fin d → ℂ) → (Fin d → ℂ)
/-- Unbundled predicate asserting that $\pi$ restricts to a unitary representation of $U(n)$. -/
def IsUnitaryRep (n d : ℕ) (π : UnitaryAct n d) : Prop := (∀ v : Fin d → ℂ, π 1 v = v) ∧
  (∀ g : Matrix (Fin n) (Fin n) ℂ, IsUnitaryMatrix n g →
    ∀ a b : ℂ, ∀ u w : Fin d → ℂ, π g (a • u + b • w) = a • π g u + b • π g w) ∧
  (∀ g h : Matrix (Fin n) (Fin n) ℂ, IsUnitaryMatrix n g → IsUnitaryMatrix n h →
    ∀ v : Fin d → ℂ, π (g * h) v = π g (π h v)) ∧
  (∀ g : Matrix (Fin n) (Fin n) ℂ, IsUnitaryMatrix n g →
    ∀ u w : Fin d → ℂ, hermInner (π g u) (π g w) = hermInner u w)
/-- Matrix coefficient $c_{v, w}(g) = \langle \pi(g) v, w \rangle$ of an action $\pi$. -/
def matrixCoeff {n d : ℕ} (π : UnitaryAct n d) (v w : Fin d → ℂ)
    (g : Matrix (Fin n) (Fin n) ℂ) : ℂ := hermInner (π g v) w
/-- Defining unitary representation of $U(n)$ on $\mathbb{C}^n$ via $v \mapsto g v$. -/
def stdUnitaryRep (n : ℕ) : UnitaryAct n n := fun g v => g.mulVec v
theorem isUnitaryRep_std (n : ℕ) : IsUnitaryRep n n (stdUnitaryRep n) := by
  refine ⟨fun v => by simp [stdUnitaryRep], ?_, ?_, ?_⟩
  · intro g hg a b u w
    simp [stdUnitaryRep, Matrix.mulVec_add, Matrix.mulVec_smul]
  · intro g h hg hh v
    simp [stdUnitaryRep, Matrix.mulVec_mulVec]
  · intro g hg u w
    unfold stdUnitaryRep hermInner
    have hsum : (∑ k : Fin n, g.mulVec u k * star (g.mulVec w k)) =
        ∑ i : Fin n, ∑ j : Fin n, u i * star (w j) * (g.conjTranspose * g) j i := by
      trans ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, g k i * u i * (star (g k j) * star (w j))
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [star_mul']
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => by ring
    rw [hsum, hg.2]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Fintype.sum_eq_single i fun j hji => by rw [Matrix.one_apply_ne hji, mul_zero]]
    simp
theorem matrixCoeff_diag_one {n d : ℕ} {π : UnitaryAct n d} (hπ : IsUnitaryRep n d π)
    (v : Fin d → ℂ) : matrixCoeff π v v 1 = Complex.ofReal (vecNormSq v) := by
  unfold matrixCoeff
  rw [hπ.1 v, hermInner_self_eq_vecNormSq]
theorem matrixCoeff_diag_one_re_pos {n d : ℕ} {π : UnitaryAct n d}
    (hπ : IsUnitaryRep n d π) {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < (matrixCoeff π v v 1).re := by
  rw [matrixCoeff_diag_one hπ, Complex.ofReal_re]
  exact vecNormSq_pos_of_ne_zero hv
private lemma vecNormSq_act_of_isUnitaryRep {n d : ℕ} {π : UnitaryAct n d}
    (hπ : IsUnitaryRep n d π) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) (v : Fin d → ℂ) : vecNormSq (π g v) = vecNormSq v := by
  apply Complex.ofReal_injective
  rw [← hermInner_self_eq_vecNormSq, ← hermInner_self_eq_vecNormSq]
  exact hπ.2.2.2 g hg v v
private lemma hermInner_act_inv_of_isUnitaryRep {n d : ℕ} {π : UnitaryAct n d}
    (hπ : IsUnitaryRep n d π) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) (u w : Fin d → ℂ) : hermInner (π g⁻¹ u) w = hermInner u (π g w) := by
  calc
    hermInner (π g⁻¹ u) w
      = hermInner (π g (π g⁻¹ u)) (π g w) := (hπ.2.2.2 g hg (π g⁻¹ u) w).symm
    _ = hermInner (π (g * g⁻¹) u) (π g w) := by rw [← hπ.2.2.1 g g⁻¹ hg (isUnitaryMatrix_inv hg) u]
    _ = hermInner u (π g w) := by rw [inv_eq_conjTranspose_of_isUnitaryMatrix hg, hg.1, hπ.1 u]
private lemma matrixCoeff_inv_mul {n d : ℕ} {π : UnitaryAct n d}
    (hπ : IsUnitaryRep n d π) {g₁ g₂ : Matrix (Fin n) (Fin n) ℂ}
    (hg₁ : IsUnitaryMatrix n g₁) (hg₂ : IsUnitaryMatrix n g₂) (v : Fin d → ℂ) :
    matrixCoeff π v v (g₁⁻¹ * g₂) = hermInner (π g₂ v) (π g₁ v) := by
  unfold matrixCoeff
  rw [hπ.2.2.1 g₁⁻¹ g₂ (isUnitaryMatrix_inv hg₁) hg₂ v]
  exact hermInner_act_inv_of_isUnitaryRep hπ hg₁ (π g₂ v) v
theorem matrixCoeff_inv_eq_star {n d : ℕ} {π : UnitaryAct n d} (hπ : IsUnitaryRep n d π)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnitaryMatrix n g) (v w : Fin d → ℂ) :
    matrixCoeff π v w g⁻¹ = star (matrixCoeff π w v g) := by
  unfold matrixCoeff
  rw [hermInner_act_inv_of_isUnitaryRep hπ hg, star_hermInner]
theorem matrixCoeff_diag_inv_eq_star {n d : ℕ} {π : UnitaryAct n d} (hπ : IsUnitaryRep n d π)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnitaryMatrix n g) (v : Fin d → ℂ) :
    matrixCoeff π v v g⁻¹ = star (matrixCoeff π v v g) := matrixCoeff_inv_eq_star hπ hg v v
theorem normSq_matrixCoeff_le {n d : ℕ} {π : UnitaryAct n d} (hπ : IsUnitaryRep n d π)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnitaryMatrix n g) (v w : Fin d → ℂ) :
    Complex.normSq (matrixCoeff π v w g) ≤ vecNormSq v * vecNormSq w := by
  calc
    Complex.normSq (hermInner (π g v) w)
      ≤ vecNormSq (π g v) * vecNormSq w := normSq_hermInner_le (π g v) w
    _ = vecNormSq v * vecNormSq w := by rw [vecNormSq_act_of_isUnitaryRep hπ hg v]
/-- Bochner--Gram Hermitian identity
$\sum_{i, j} \overline{a_i} a_j \langle \pi(g_i^{-1} g_j) v, v \rangle =
\|\sum_j a_j \pi(g_j) v\|^2$. -/
theorem bochnerGram_matrixCoeff_eq_vecNormSq {n d r : ℕ} {π : UnitaryAct n d}
    (hπ : IsUnitaryRep n d π) (v : Fin d → ℂ) (a : Fin r → ℂ)
    (g : Fin r → Matrix (Fin n) (Fin n) ℂ) (hg : ∀ i : Fin r, IsUnitaryMatrix n (g i)) :
    (∑ i : Fin r, ∑ j : Fin r, star (a i) * a j * matrixCoeff π v v ((g i)⁻¹ * g j)) =
      Complex.ofReal (vecNormSq (∑ j : Fin r, a j • π (g j) v)) := by
  rw [← hermInner_self_eq_vecNormSq, hermInner_sum_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hermInner_sum_left]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hermInner_smul_right, hermInner_smul_left, matrixCoeff_inv_mul hπ (hg i) (hg j) v]
  ring
theorem bochnerGram_matrixCoeff_nonneg {n d r : ℕ} {π : UnitaryAct n d}
    (hπ : IsUnitaryRep n d π) (v : Fin d → ℂ) (a : Fin r → ℂ)
    (g : Fin r → Matrix (Fin n) (Fin n) ℂ) (hg : ∀ i : Fin r, IsUnitaryMatrix n (g i)) :
    (∑ i : Fin r, ∑ j : Fin r, star (a i) * a j * matrixCoeff π v v ((g i)⁻¹ * g j)).im = 0 ∧
    0 ≤ (∑ i : Fin r, ∑ j : Fin r, star (a i) * a j * matrixCoeff π v v ((g i)⁻¹ * g j)).re := by
  rw [bochnerGram_matrixCoeff_eq_vecNormSq hπ v a g hg]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact vecNormSq_nonneg _
/-! ### 3. Positive-Definite Unitary Kernels and Schur--Hadamard Product Theorem -/

/-- Unbundled Bochner positive-definiteness predicate for a Hermitian kernel on $U(n)$. -/
def IsPosDefUnitaryKernel (n : ℕ) (K : Matrix (Fin n) (Fin n) ℂ → ℂ) : Prop :=
  (∀ g : Matrix (Fin n) (Fin n) ℂ, IsUnitaryMatrix n g → K g⁻¹ = star (K g)) ∧
  (∀ (r : ℕ) (a : Fin r → ℂ) (g : Fin r → Matrix (Fin n) (Fin n) ℂ),
    (∀ i : Fin r, IsUnitaryMatrix n (g i)) →
    (∑ i : Fin r, ∑ j : Fin r, star (a i) * a j * K ((g i)⁻¹ * g j)).im = 0 ∧
    0 ≤ (∑ i : Fin r, ∑ j : Fin r, star (a i) * a j * K ((g i)⁻¹ * g j)).re)
theorem isPosDefUnitaryKernel_matrixCoeff {n d : ℕ} {π : UnitaryAct n d}
    (hπ : IsUnitaryRep n d π) (v : Fin d → ℂ) : IsPosDefUnitaryKernel n (matrixCoeff π v v) := by
  exact ⟨fun g hg => matrixCoeff_diag_inv_eq_star hπ hg v,
    fun r a g hg => bochnerGram_matrixCoeff_nonneg hπ v a g hg⟩
/-- Finite Gram Schur--Hadamard product identity. -/
theorem schurHadamard_gram_eq_sum_normSq {r d₁ d₂ : ℕ}
    (u : Fin r → Fin d₁ → ℂ) (w : Fin r → Fin d₂ → ℂ) (a : Fin r → ℂ) :
    (∑ i : Fin r, ∑ j : Fin r,
      star (a i) * a j * (hermInner (u j) (u i) * hermInner (w j) (w i))) =
      Complex.ofReal (∑ p : Fin d₁, ∑ q : Fin d₂,
        Complex.normSq (∑ j : Fin r, a j * u j p * w j q)) := by
  rw [Complex.ofReal_sum Finset.univ]
  trans ∑ i : Fin r, ∑ j : Fin r, ∑ p : Fin d₁, ∑ q : Fin d₂,
      (a j * u j p * w j q) * star (a i * u i p * w i q)
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    unfold hermInner
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [star_mul']
    ring
  · rw [Finset.sum_comm]
    trans ∑ j : Fin r, ∑ p : Fin d₁, ∑ q : Fin d₂, ∑ i : Fin r,
        (a j * u j p * w j q) * star (a i * u i p * w i q)
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p hp => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Complex.ofReal_sum Finset.univ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => (Finset.mul_sum _ _ _).symm
private lemma isPosDefUnitaryKernel_add {n : ℕ} {K₁ K₂ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hK₁ : IsPosDefUnitaryKernel n K₁) (hK₂ : IsPosDefUnitaryKernel n K₂) :
    IsPosDefUnitaryKernel n (fun g => K₁ g + K₂ g) := by
  refine ⟨fun g hg => ?_, fun r a g hg => ?_⟩
  · dsimp only
    rw [hK₁.1 g hg, hK₂.1 g hg, star_add]
  · dsimp only
    simp only [mul_add, Finset.sum_add_distrib]
    rcases hK₁.2 r a g hg with ⟨him₁, hre₁⟩
    rcases hK₂.2 r a g hg with ⟨him₂, hre₂⟩
    refine ⟨by rw [Complex.add_im, him₁, him₂, add_zero], ?_⟩
    rw [Complex.add_re]
    linarith
private lemma isPosDefUnitaryKernel_real_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {K : Matrix (Fin n) (Fin n) ℂ → ℂ} (hK : IsPosDefUnitaryKernel n K) :
    IsPosDefUnitaryKernel n (fun g => Complex.ofReal c * K g) := by
  refine ⟨fun g hg => ?_, fun r a g hg => ?_⟩
  · dsimp only
    rw [hK.1 g hg, star_mul', Complex.star_def, Complex.conj_ofReal]
  · dsimp only
    have hpull : ∀ i j : Fin r, star (a i) * a j * (Complex.ofReal c * K ((g i)⁻¹ * g j)) =
        Complex.ofReal c * (star (a i) * a j * K ((g i)⁻¹ * g j)) := fun i j => by ring
    simp only [hpull, ← Finset.mul_sum]
    rcases hK.2 r a g hg with ⟨him, hre⟩
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, zero_mul, add_zero]
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
      exact mul_nonneg hc hre
/-- Schur--Hadamard product theorem for paired unitary matrix coefficients on $U(n)$. -/
theorem isPosDefUnitaryKernel_hadamard_matrixCoeff {n d₁ d₂ : ℕ}
    {π₁ : UnitaryAct n d₁} {π₂ : UnitaryAct n d₂}
    (hπ₁ : IsUnitaryRep n d₁ π₁) (hπ₂ : IsUnitaryRep n d₂ π₂)
    (v₁ : Fin d₁ → ℂ) (v₂ : Fin d₂ → ℂ) :
    IsPosDefUnitaryKernel n (fun g => matrixCoeff π₁ v₁ v₁ g * matrixCoeff π₂ v₂ v₂ g) := by
  refine ⟨fun g hg => ?_, fun r a g hg => ?_⟩
  · dsimp only
    rw [matrixCoeff_diag_inv_eq_star hπ₁ hg v₁, matrixCoeff_diag_inv_eq_star hπ₂ hg v₂, star_mul']
  · dsimp only
    have hrewrite : (∑ i : Fin r, ∑ j : Fin r,
        star (a i) * a j *
          (matrixCoeff π₁ v₁ v₁ ((g i)⁻¹ * g j) * matrixCoeff π₂ v₂ v₂ ((g i)⁻¹ * g j))) =
        Complex.ofReal (∑ p : Fin d₁, ∑ q : Fin d₂,
          Complex.normSq (∑ j : Fin r, a j * π₁ (g j) v₁ p * π₂ (g j) v₂ q)) := by
      trans ∑ i : Fin r, ∑ j : Fin r, star (a i) * a j *
          (hermInner (π₁ (g j) v₁) (π₁ (g i) v₁) * hermInner (π₂ (g j) v₂) (π₂ (g i) v₂))
      · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [matrixCoeff_inv_mul hπ₁ (hg i) (hg j) v₁, matrixCoeff_inv_mul hπ₂ (hg i) (hg j) v₂]
      · exact schurHadamard_gram_eq_sum_normSq (fun j => π₁ (g j) v₁) (fun j => π₂ (g j) v₂) a
    rw [hrewrite]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq => Complex.normSq_nonneg _
/-! ### 4. Local Weil / Oscillator Matrix Sections on $M_{n \times m}(\mathbb{C})$ -/

/-- Flattens a rectangular matrix $A \in M_{n \times m}(\mathbb{C})$ into $\mathbb{C}^{n m}$. -/
def matToVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : Fin (n * m) → ℂ :=
  fun idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
/-- Reshapes a vector $u \in \mathbb{C}^{n m}$ into $M_{n \times m}(\mathbb{C})$. -/
def vecToMat {n m : ℕ} (u : Fin (n * m) → ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  fun i j => u (finProdFinEquiv (i, j))
@[scoped simp] theorem vecToMat_matToVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    vecToMat (matToVec A) = A := by
  ext i j
  simp [vecToMat, matToVec]
@[scoped simp] theorem matToVec_vecToMat {n m : ℕ} (u : Fin (n * m) → ℂ) :
    matToVec (vecToMat u) = u := by
  ext idx
  exact congrArg u (finProdFinEquiv.apply_symm_apply idx)
/-- Frobenius Hermitian inner product $\mathrm{Tr}(X Y^*)$ on $M_{n \times m}(\mathbb{C})$. -/
def matHermInner {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) ℂ) : ℂ :=
  Matrix.trace (X * Y.conjTranspose)
/-- Squared Frobenius norm $\sum_{i, j} |X_{i, j}|^2$ on $M_{n \times m}(\mathbb{C})$. -/
def matFrobNormSq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, Complex.normSq (X i j)
private lemma matHermInner_eq_sum {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) ℂ) :
    matHermInner X Y = ∑ i : Fin n, ∑ j : Fin m, X i j * star (Y i j) := by
  unfold matHermInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
private lemma hermInner_matToVec {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℂ) :
    hermInner (matToVec A) (matToVec B) = matHermInner A B := by
  unfold hermInner matToVec
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [matHermInner_eq_sum, Fintype.sum_prod_type]
private lemma vecNormSq_matToVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    vecNormSq (matToVec A) = matFrobNormSq A := by
  unfold vecNormSq matToVec matFrobNormSq
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  exact Fintype.sum_prod_type _
@[scoped simp] theorem matHermInner_self_eq_frobNormSq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) :
    matHermInner X X = Complex.ofReal (matFrobNormSq X) := by
  rw [← hermInner_matToVec, hermInner_self_eq_vecNormSq, vecNormSq_matToVec]
@[scoped simp] theorem star_matHermInner {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) ℂ) :
    star (matHermInner X Y) = matHermInner Y X := by
  rw [← hermInner_matToVec, star_hermInner, hermInner_matToVec]
private lemma matFrobNormSq_nonneg {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) :
    0 ≤ matFrobNormSq X := by
  rw [← vecNormSq_matToVec]
  exact vecNormSq_nonneg (matToVec X)
private lemma matFrobNormSq_pos_of_ne_zero {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℂ}
    (hX : X ≠ 0) : 0 < matFrobNormSq X := by
  rw [← vecNormSq_matToVec]
  refine vecNormSq_pos_of_ne_zero fun hz => hX ?_
  rw [← vecToMat_matToVec X, hz]
  ext i j
  rfl
private lemma matHermInner_leftMul_unitary {n m : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) (X Y : Matrix (Fin n) (Fin m) ℂ) :
    matHermInner (g * X) (g * Y) = matHermInner X Y := by
  unfold matHermInner
  rw [Matrix.conjTranspose_mul]
  calc
    Matrix.trace (g * X * (Y.conjTranspose * g.conjTranspose))
      = Matrix.trace (g * (X * Y.conjTranspose * g.conjTranspose)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (X * Y.conjTranspose * g.conjTranspose * g) :=
          Matrix.trace_mul_comm g (X * Y.conjTranspose * g.conjTranspose)
    _ = Matrix.trace (X * Y.conjTranspose * (g.conjTranspose * g)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (X * Y.conjTranspose) := by rw [hg.2, Matrix.mul_one]
private lemma matHermInner_rightMul_unitary {n m : ℕ} {h : Matrix (Fin m) (Fin m) ℂ}
    (hh : IsUnitaryMatrix m h) (X Y : Matrix (Fin n) (Fin m) ℂ) :
    matHermInner (X * h) (Y * h) = matHermInner X Y := by
  unfold matHermInner
  rw [Matrix.conjTranspose_mul]
  calc
    Matrix.trace (X * h * (h.conjTranspose * Y.conjTranspose))
      = Matrix.trace (X * (h * h.conjTranspose) * Y.conjTranspose) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (X * Y.conjTranspose) := by rw [hh.1, Matrix.mul_one]
theorem matFrobNormSq_biInvariant {n m : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    {h : Matrix (Fin m) (Fin m) ℂ} (hg : IsUnitaryMatrix n g) (hh : IsUnitaryMatrix m h)
    (X : Matrix (Fin n) (Fin m) ℂ) : matFrobNormSq (g * X * h) = matFrobNormSq X := by
  apply Complex.ofReal_injective
  rw [← matHermInner_self_eq_frobNormSq, ← matHermInner_self_eq_frobNormSq,
    matHermInner_rightMul_unitary hh (g * X) (g * X), matHermInner_leftMul_unitary hg X X]
/-- Gaussian matrix envelope $e^{-\pi \mathrm{Tr}(X X^*)}$ on $M_{n \times m}(\mathbb{C})$. -/
def archGaussian {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : ℝ :=
  Real.exp (-Real.pi * matFrobNormSq X)
@[scoped simp] theorem archGaussian_zero (n m : ℕ) :
    archGaussian (0 : Matrix (Fin n) (Fin m) ℂ) = 1 := by
  simp [archGaussian, matFrobNormSq]
theorem archGaussian_pos {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : 0 < archGaussian X :=
  Real.exp_pos _
theorem archGaussian_biInvariant {n m : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    {h : Matrix (Fin m) (Fin m) ℂ} (hg : IsUnitaryMatrix n g) (hh : IsUnitaryMatrix m h)
    (X : Matrix (Fin n) (Fin m) ℂ) : archGaussian (g.conjTranspose * X * h) = archGaussian X := by
  unfold archGaussian
  rw [matFrobNormSq_biInvariant (isUnitaryMatrix_conjTranspose hg) hh X]
/-- Geometric Schrödinger--Weil action $(\omega(g, h)\varphi)(X) = \varphi(g^* X h)$. -/
def weilSchwartzAct {n m : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (h : Matrix (Fin m) (Fin m) ℂ)
    (φ : Matrix (Fin n) (Fin m) ℂ → ℂ) (X : Matrix (Fin n) (Fin m) ℂ) : ℂ :=
  φ (g.conjTranspose * X * h)
@[scoped simp] theorem weilSchwartzAct_one {n m : ℕ} (φ : Matrix (Fin n) (Fin m) ℂ → ℂ) :
    weilSchwartzAct 1 1 φ = φ := by
  ext X
  simp [weilSchwartzAct]
theorem weilSchwartzAct_mul {n m : ℕ} (g₁ g₂ : Matrix (Fin n) (Fin n) ℂ)
    (h₁ h₂ : Matrix (Fin m) (Fin m) ℂ) (φ : Matrix (Fin n) (Fin m) ℂ → ℂ) :
    weilSchwartzAct (g₁ * g₂) (h₁ * h₂) φ = weilSchwartzAct g₁ h₁ (weilSchwartzAct g₂ h₂ φ) := by
  ext X
  simp [weilSchwartzAct, Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- First-order affine-Gaussian matrix function
$(c + \mathrm{Tr}(X A^*)) e^{-\pi \|X\|_F^2}$ on $M_{n \times m}(\mathbb{C})$. -/
def gaussWeilFunc {n m : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin m) ℂ)
    (X : Matrix (Fin n) (Fin m) ℂ) : ℂ :=
  (c + matHermInner X A) * Complex.ofReal (archGaussian X)
theorem weilSchwartzAct_gaussWeilFunc {n m : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    {h : Matrix (Fin m) (Fin m) ℂ} (hg : IsUnitaryMatrix n g) (hh : IsUnitaryMatrix m h)
    (c : ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    weilSchwartzAct g h (gaussWeilFunc c A) = gaussWeilFunc c (g * A * h.conjTranspose) := by
  ext X
  unfold weilSchwartzAct gaussWeilFunc
  rw [archGaussian_biInvariant hg hh X]
  have htr : matHermInner (g.conjTranspose * X * h) A =
      matHermInner X (g * A * h.conjTranspose) := by
    unfold matHermInner
    calc
      Matrix.trace (g.conjTranspose * X * h * A.conjTranspose)
        = Matrix.trace (g.conjTranspose * (X * h * A.conjTranspose)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (X * h * A.conjTranspose * g.conjTranspose) :=
            Matrix.trace_mul_comm g.conjTranspose (X * h * A.conjTranspose)
      _ = Matrix.trace (X * (g * A * h.conjTranspose).conjTranspose) := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [htr]
/-- Linearized oscillator representation of $U(n)$ on $\mathbb{C}^{n m}$. -/
def weilLinRep (n m : ℕ) : UnitaryAct n (n * m) := fun g u => matToVec (g * vecToMat u)
theorem isUnitaryRep_weilLin (n m : ℕ) : IsUnitaryRep n (n * m) (weilLinRep n m) := by
  refine ⟨fun u => by simp [weilLinRep], ?_, ?_, ?_⟩
  · intro g hg a b u w
    ext idx
    have hlin : vecToMat (a • u + b • w) = a • vecToMat u + b • vecToMat w := by
      ext i j
      simp [vecToMat]
    simp [weilLinRep, hlin, matToVec, Matrix.mul_add, Matrix.mul_smul]
  · intro g h hg hh u
    simp [weilLinRep, Matrix.mul_assoc]
  · intro g hg u w
    unfold weilLinRep
    rw [hermInner_matToVec, matHermInner_leftMul_unitary hg,
      ← hermInner_matToVec, matToVec_vecToMat, matToVec_vecToMat]
/-- Finite-dimensional Gaussian Weil matrix-coefficient kernel $\Phi_{(c, A)}(g)$ on
$M_n(\mathbb{C})$. -/
def gaussWeilSection {n m : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin m) ℂ)
    (g : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Complex.ofReal (Complex.normSq c) + Complex.ofReal ((2 * Real.pi)⁻¹) * matHermInner (g * A) A
private lemma gaussWeilSection_eq_matrixCoeff {n m : ℕ} (c : ℂ)
    (A : Matrix (Fin n) (Fin m) ℂ) (g : Matrix (Fin n) (Fin n) ℂ) :
    gaussWeilSection c A g = Complex.ofReal (Complex.normSq c) +
      Complex.ofReal ((2 * Real.pi)⁻¹) *
        matrixCoeff (weilLinRep n m) (matToVec A) (matToVec A) g := by
  unfold gaussWeilSection matrixCoeff weilLinRep
  rw [vecToMat_matToVec, hermInner_matToVec]
theorem gaussWeilSection_one {n m : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    gaussWeilSection c A 1 =
      Complex.ofReal (Complex.normSq c + (2 * Real.pi)⁻¹ * matFrobNormSq A) := by
  unfold gaussWeilSection
  rw [Matrix.one_mul, matHermInner_self_eq_frobNormSq]
  push_cast
  ring
theorem gaussWeilSection_one_re_pos {n m : ℕ} {c : ℂ} {A : Matrix (Fin n) (Fin m) ℂ}
    (hne : c ≠ 0 ∨ A ≠ 0) : 0 < (gaussWeilSection c A 1).re := by
  rw [gaussWeilSection_one, Complex.ofReal_re]
  have hpi : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  rcases hne with hc | hA
  · linarith [Complex.normSq_pos.mpr hc, mul_nonneg (le_of_lt hpi) (matFrobNormSq_nonneg A)]
  · linarith [Complex.normSq_nonneg c, mul_pos hpi (matFrobNormSq_pos_of_ne_zero hA)]
theorem gaussWeilSection_inv_eq_star {n m : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin m) ℂ)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnitaryMatrix n g) :
    gaussWeilSection c A g⁻¹ = star (gaussWeilSection c A g) := by
  rw [gaussWeilSection_eq_matrixCoeff, gaussWeilSection_eq_matrixCoeff,
    matrixCoeff_diag_inv_eq_star (isUnitaryRep_weilLin n m) hg (matToVec A),
    star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
theorem isPosDefUnitaryKernel_paired_gaussWeil {n d m : ℕ} {π : UnitaryAct n d}
    (hπ : IsUnitaryRep n d π) (v : Fin d → ℂ) (c : ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    IsPosDefUnitaryKernel n (fun g => matrixCoeff π v v g * gaussWeilSection c A g) := by
  have heq : (fun g => matrixCoeff π v v g * gaussWeilSection c A g) =
      fun g => Complex.ofReal (Complex.normSq c) * matrixCoeff π v v g +
        Complex.ofReal ((2 * Real.pi)⁻¹) *
          (matrixCoeff π v v g * matrixCoeff (weilLinRep n m) (matToVec A) (matToVec A) g) := by
    ext g
    rw [gaussWeilSection_eq_matrixCoeff]
    ring
  rw [heq]
  exact isPosDefUnitaryKernel_add
    (isPosDefUnitaryKernel_real_smul (Complex.normSq_nonneg c)
      (isPosDefUnitaryKernel_matrixCoeff hπ v))
    (isPosDefUnitaryKernel_real_smul (le_of_lt (inv_pos.mpr (by positivity)))
      (isPosDefUnitaryKernel_hadamard_matrixCoeff hπ (isUnitaryRep_weilLin n m) v (matToVec A)))
theorem isPosDefUnitaryKernel_gaussWeilSection {n m : ℕ} (c : ℂ)
    (A : Matrix (Fin n) (Fin m) ℂ) : IsPosDefUnitaryKernel n (gaussWeilSection c A) := by
  let trivAct : UnitaryAct n 1 := fun g v => v
  have htriv : IsUnitaryRep n 1 trivAct :=
    ⟨fun v => rfl, fun g hg a b u w => rfl, fun g h hg hh v => rfl, fun g hg u w => rfl⟩
  have heq : gaussWeilSection c A =
      fun g => matrixCoeff trivAct (fun i => 1) (fun i => 1) g * gaussWeilSection c A g := by
    ext g
    simp [matrixCoeff, trivAct, hermInner]
  rw [heq]
  exact isPosDefUnitaryKernel_paired_gaussWeil htriv (fun i => 1) c A
/-! ### 5. Kudla--Rallis Seesaw Doubling Factorization and Signed-Shift Schur Cubature -/

/-- Unbundled Schur-orthogonality cubature predicate for a unitary action $\pi$ on $U(n)$. -/
def IsSchurCubature (n d r : ℕ) (π : UnitaryAct n d)
    (g : Fin r → Matrix (Fin n) (Fin n) ℂ) (μ : Fin r → ℝ) (deg : ℝ) : Prop :=
  0 < deg ∧
  (∀ k : Fin r, IsUnitaryMatrix n (g k) ∧ 0 < μ k) ∧
  (∀ u u' w w' : Fin d → ℂ,
    (∑ k : Fin r, Complex.ofReal (μ k) * matrixCoeff π u u' (g k) *
      star (matrixCoeff π w w' (g k))) =
      Complex.ofReal (deg⁻¹) * hermInner u w * star (hermInner u' w'))
/-- Unbundled Howe theta intertwining family $L_\alpha : \mathbb{C}^d \hookrightarrow
\mathbb{C}^{d_W}$ of pairwise orthogonal isometric $U(n)$-equivariant embeddings. -/
def IsThetaIntertwining (n d dW q : ℕ) (π : UnitaryAct n d) (ω : UnitaryAct n dW)
    (L : Fin q → (Fin d → ℂ) → (Fin dW → ℂ)) : Prop :=
  (∀ α : Fin q, ∀ a b : ℂ, ∀ u w : Fin d → ℂ, L α (a • u + b • w) = a • L α u + b • L α w) ∧
  (∀ α β : Fin q, ∀ u w : Fin d → ℂ,
    hermInner (L α u) (L β w) = if α = β then hermInner u w else 0) ∧
  (∀ α : Fin q, ∀ g : Matrix (Fin n) (Fin n) ℂ, IsUnitaryMatrix n g →
    ∀ v : Fin d → ℂ, L α (π g v) = ω g (L α v))
/-- Local Howe theta pairing $\Theta_L(\varphi, v)_\alpha = \langle \varphi, L_\alpha v \rangle$. -/
def howeThetaPairing {d dW q : ℕ} (L : Fin q → (Fin d → ℂ) → (Fin dW → ℂ))
    (φ : Fin dW → ℂ) (v : Fin d → ℂ) : Fin q → ℂ := fun α => hermInner φ (L α v)
theorem howeThetaPairing_equivariant {n d dW q : ℕ} {π : UnitaryAct n d} {ω : UnitaryAct n dW}
    {L : Fin q → (Fin d → ℂ) → (Fin dW → ℂ)} (hω : IsUnitaryRep n dW ω)
    (hInt : IsThetaIntertwining n d dW q π ω L) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitaryMatrix n g) (φ : Fin dW → ℂ) (v : Fin d → ℂ) :
    howeThetaPairing L (ω g φ) (π g v) = howeThetaPairing L φ v := by
  ext α
  unfold howeThetaPairing
  rw [hInt.2.2 α g hg v, hω.2.2.2 g hg φ (L α v)]
/-- Finite-sum seesaw doubling pairing $Z^*(s_0, v, \Phi_\varphi)$ over weighted matrices. -/
def seesawDoublingIntegral {n d dW r : ℕ} (π : UnitaryAct n d) (ω : UnitaryAct n dW)
    (g : Fin r → Matrix (Fin n) (Fin n) ℂ) (μ : Fin r → ℝ)
    (s₀ : ℝ) (v : Fin d → ℂ) (φ : Fin dW → ℂ) : ℂ :=
  Complex.ofReal ((1 + s₀)⁻¹) *
    ∑ k : Fin r, Complex.ofReal (μ k * Real.rpow (Complex.normSq (g k).det) s₀) *
      matrixCoeff π v v (g k) * star (matrixCoeff ω φ φ (g k))
/-- Finite-dimensional seesaw factorization identity for a Schur cubature and
theta intertwining family. -/
theorem seesawDoublingIntegral_eq_theta_normSq {n d dW q r : ℕ}
    {π : UnitaryAct n d} {ω : UnitaryAct n dW} {L : Fin q → (Fin d → ℂ) → (Fin dW → ℂ)}
    {g : Fin r → Matrix (Fin n) (Fin n) ℂ} {μ : Fin r → ℝ} {deg : ℝ}
    (hω : IsUnitaryRep n dW ω) (hInt : IsThetaIntertwining n d dW q π ω L)
    (hCub : IsSchurCubature n d r π g μ deg)
    (s₀ : ℝ) (v : Fin d → ℂ) (u : Fin q → Fin d → ℂ) :
    seesawDoublingIntegral π ω g μ s₀ v (∑ α : Fin q, L α (u α)) =
      Complex.ofReal ((1 + s₀)⁻¹ * deg⁻¹ *
        vecNormSq (howeThetaPairing L (∑ α : Fin q, L α (u α)) v)) := by
  let φ : Fin dW → ℂ := ∑ α : Fin q, L α (u α)
  have htheta : ∀ α : Fin q, howeThetaPairing L φ v α = hermInner (u α) v := by
    intro α
    unfold howeThetaPairing
    simp only [φ, hermInner_sum_left]
    rw [Fintype.sum_eq_single α fun β hβα => by
      rw [hInt.2.1 β α (u β) v]
      simp [hβα]]
    rw [hInt.2.1 α α (u α) v]
    simp
  have hω_act : ∀ k : Fin r, ω (g k) φ = ∑ α : Fin q, L α (π (g k) (u α)) := by
    intro k
    have hgk : IsUnitaryMatrix n (g k) := (hCub.2.1 k).1
    have hsum_ω : ∀ s : Finset (Fin q),
        ω (g k) (∑ α ∈ s, L α (u α)) = ∑ α ∈ s, ω (g k) (L α (u α)) := by
      intro s
      refine Finset.induction_on s (by simpa using hω.2.1 (g k) hgk 0 0 0 0) ?_
      intro α s hα ih
      rw [Finset.sum_insert hα]
      have hadd : ω (g k) (L α (u α) + ∑ x ∈ s, L x (u x)) =
          ω (g k) (L α (u α)) + ω (g k) (∑ x ∈ s, L x (u x)) := by
        simpa using hω.2.1 (g k) hgk 1 1 (L α (u α)) (∑ x ∈ s, L x (u x))
      rw [hadd, ih, Finset.sum_insert hα]
    change ω (g k) (∑ α ∈ Finset.univ, L α (u α)) = _
    rw [hsum_ω]
    exact Finset.sum_congr rfl fun α hα => (hInt.2.2 α (g k) hgk (u α)).symm
  have hφ_coeff : ∀ k : Fin r,
      matrixCoeff ω φ φ (g k) = ∑ α : Fin q, matrixCoeff π (u α) (u α) (g k) := by
    intro k
    unfold matrixCoeff
    rw [hω_act k, hermInner_sum_left]
    refine Finset.sum_congr rfl fun α hα => ?_
    simp only [φ, hermInner_sum_right]
    rw [Fintype.sum_eq_single α fun β hβα => by
      rw [hInt.2.1 α β (π (g k) (u α)) (u β)]
      simp [Ne.symm hβα]]
    rw [hInt.2.1 α α (π (g k) (u α)) (u α)]
    simp
  unfold seesawDoublingIntegral
  have hsum_eval :
      (∑ k : Fin r, Complex.ofReal (μ k * Real.rpow (Complex.normSq (g k).det) s₀) *
        matrixCoeff π v v (g k) * star (matrixCoeff ω φ φ (g k))) =
      Complex.ofReal (deg⁻¹ * vecNormSq (howeThetaPairing L φ v)) := by
    trans ∑ k : Fin r, ∑ α : Fin q,
        Complex.ofReal (μ k) * matrixCoeff π v v (g k) * star (matrixCoeff π (u α) (u α) (g k))
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [rpow_normSq_det_of_isUnitaryMatrix (hCub.2.1 k).1 s₀, mul_one, hφ_coeff k, star_sum,
        Finset.mul_sum]
    · rw [Finset.sum_comm]
      unfold vecNormSq
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [hCub.2.2 v v (u α) (u α), htheta α, ← star_hermInner (u α) v]
      have hnorm : star (hermInner (u α) v) * hermInner (u α) v =
          Complex.ofReal (Complex.normSq (hermInner (u α) v)) := by
        rw [mul_comm]
        exact Complex.mul_conj (hermInner (u α) v)
      rw [star_star, mul_assoc, hnorm, ← Complex.ofReal_mul]
  change Complex.ofReal ((1 + s₀)⁻¹) * _ =
    Complex.ofReal ((1 + s₀)⁻¹ * deg⁻¹ * vecNormSq (howeThetaPairing L φ v))
  rw [hsum_eval, ← Complex.ofReal_mul, mul_assoc]
theorem seesawDoublingIntegral_pos_of_theta_ne_zero {n d dW q r : ℕ}
    {π : UnitaryAct n d} {ω : UnitaryAct n dW} {L : Fin q → (Fin d → ℂ) → (Fin dW → ℂ)}
    {g : Fin r → Matrix (Fin n) (Fin n) ℂ} {μ : Fin r → ℝ} {deg : ℝ}
    (hω : IsUnitaryRep n dW ω) (hInt : IsThetaIntertwining n d dW q π ω L)
    (hCub : IsSchurCubature n d r π g μ deg)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (v : Fin d → ℂ) (u : Fin q → Fin d → ℂ)
    (htheta : howeThetaPairing L (∑ α : Fin q, L α (u α)) v ≠ 0) :
    (seesawDoublingIntegral π ω g μ s₀ v (∑ α : Fin q, L α (u α))).im = 0 ∧
    0 < (seesawDoublingIntegral π ω g μ s₀ v (∑ α : Fin q, L α (u α))).re := by
  rw [seesawDoublingIntegral_eq_theta_normSq hω hInt hCub s₀ v u]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact mul_pos (mul_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr hCub.1))
    (vecNormSq_pos_of_ne_zero htheta)
/-- Cyclic index addition $(i + t) \bmod n$ on $\mathrm{Fin}\,n$. -/
def cycAdd {n : ℕ} (t i : Fin n) : Fin n :=
  ⟨(i.1 + t.1) % n, Nat.mod_lt (i.1 + t.1) (Nat.zero_lt_of_lt i.2)⟩
private def cycSub {n : ℕ} (t k : Fin n) : Fin n :=
  ⟨(k.1 + n - t.1) % n, Nat.mod_lt (k.1 + n - t.1) (Nat.zero_lt_of_lt k.2)⟩
private lemma cycAdd_cycSub {n : ℕ} (t k : Fin n) : cycAdd t (cycSub t k) = k := by
  ext
  simp only [cycAdd, cycSub]
  have ht : t.1 < n := t.2
  have hk : k.1 < n := k.2
  rw [Nat.mod_add_mod, show k.1 + n - t.1 + t.1 = k.1 + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hk]
private lemma cycSub_cycAdd {n : ℕ} (t i : Fin n) : cycSub t (cycAdd t i) = i := by
  ext
  simp only [cycAdd, cycSub]
  have ht : t.1 < n := t.2
  have hi : i.1 < n := i.2
  by_cases hlt : i.1 + t.1 < n
  · rw [Nat.mod_eq_of_lt hlt, show i.1 + t.1 + n - t.1 = i.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hmod : (i.1 + t.1) % n = i.1 + t.1 - n := by
      conv_lhs => rw [show i.1 + t.1 = (i.1 + t.1 - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show i.1 + t.1 - n + n - t.1 = i.1 by omega, Nat.mod_eq_of_lt hi]
private lemma cycAdd_comm {n : ℕ} (a b : Fin n) : cycAdd a b = cycAdd b a := by
  ext
  simp [cycAdd, Nat.add_comm]
private def cycShiftEquiv {n : ℕ} (i : Fin n) : Fin n ≃ Fin n where
  toFun t := cycAdd t i
  invFun k := cycSub i k
  left_inv t := by
    dsimp only
    rw [cycAdd_comm, cycSub_cycAdd]
  right_inv k := by
    dsimp only
    rw [cycAdd_comm, cycAdd_cycSub]
/-- Sign value $\pm 1 \in \mathbb{C}$ associated to a Boolean coordinate. -/
def signVal (b : Bool) : ℂ := if b then -1 else 1
private lemma star_signVal : ∀ b : Bool, star (signVal b) = signVal b :=
  Bool.rec (by simp [signVal]) (by simp [signVal])
private lemma signVal_mul_self : ∀ b : Bool, signVal b * signVal b = 1 :=
  Bool.rec (by norm_num [signVal]) (by norm_num [signVal])
private lemma signVal_not : ∀ b : Bool, signVal (!b) = -signVal b :=
  Bool.rec (by norm_num [signVal]) (by norm_num [signVal])
private lemma flipSignAt_invol {n : ℕ} (i : Fin n) (ε : Fin n → Bool) :
    Function.update (Function.update ε i (!ε i)) i (!Function.update ε i (!ε i) i) = ε := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp
  · simp [hki]
private def flipSignAt {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun ε := Function.update ε i (!ε i)
  invFun ε := Function.update ε i (!ε i)
  left_inv := flipSignAt_invol i
  right_inv := flipSignAt_invol i
private lemma sum_signVal_mul_orthog {n : ℕ} (i j : Fin n) :
    (∑ ε : Fin n → Bool, signVal (ε i) * signVal (ε j)) = if i = j then (2 : ℂ) ^ n else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [show (∑ ε : Fin n → Bool, signVal (ε i) * signVal (ε i)) = ∑ ε : Fin n → Bool, (1 : ℂ) from
      Finset.sum_congr rfl fun ε hε => signVal_mul_self (ε i)]
    simp
  · simp only [hij, ↓reduceIte]
    let S : ℂ := ∑ ε : Fin n → Bool, signVal (ε i) * signVal (ε j)
    have hflip : S = -S := by
      dsimp only [S]
      conv_lhs => rw [← Equiv.sum_comp (flipSignAt i)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε hε => ?_
      rw [show flipSignAt i ε i = !ε i by simp [flipSignAt],
        show flipSignAt i ε j = ε j by simp [flipSignAt, Ne.symm hij], signVal_not]
      ring
    linear_combination (1 / 2 : ℂ) * hflip
/-- Signed cyclic-shift matrix $g_{\varepsilon, t} \in U(n)$. -/
def signedShiftMat (n : ℕ) (ε : Fin n → Bool) (t : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if cycAdd t i = j then signVal (ε i) else 0
theorem isUnitaryMatrix_signedShiftMat (n : ℕ) (ε : Fin n → Bool) (t : Fin n) :
    IsUnitaryMatrix n (signedShiftMat n ε t) := by
  have hright : signedShiftMat n ε t * (signedShiftMat n ε t).conjTranspose = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, signedShiftMat, Matrix.one_apply]
    rw [Fintype.sum_eq_single (cycAdd t i) fun j hji => by simp [Ne.symm hji]]
    simp only [↓reduceIte]
    by_cases hik : i = k
    · subst hik
      simp [star_signVal, signVal_mul_self]
    · have hne : cycAdd t k ≠ cycAdd t i := fun heq => hik (by
        have hsub := congrArg (cycSub t) heq
        rw [cycSub_cycAdd, cycSub_cycAdd] at hsub
        exact hsub.symm)
      simp [hik, hne]
  exact ⟨hright, mul_eq_one_comm.mp hright⟩
private lemma signedShiftMat_mulVec (n : ℕ) (ε : Fin n → Bool) (t : Fin n)
    (v : Fin n → ℂ) (i : Fin n) :
    (signedShiftMat n ε t).mulVec v i = signVal (ε i) * v (cycAdd t i) := by
  simp only [Matrix.mulVec, dotProduct, signedShiftMat]
  rw [Fintype.sum_eq_single (cycAdd t i) fun j hji => by simp [Ne.symm hji]]
  simp
/-- Equivalence indexing the $2^n n$ signed cyclic shifts by $\mathrm{Fin}\,(2^n n)$. -/
def signedShiftIndexEquiv (n : ℕ) : ((Fin n → Bool) × Fin n) ≃ Fin (2 ^ n * n) :=
  ((Fintype.equivFin (Fin n → Bool)).trans (finCongr (by simp))).prodCongr
    (Equiv.refl (Fin n)) |>.trans finProdFinEquiv
/-- Indexed family of $2^n \cdot n$ unitary signed cyclic-shift matrices in $U(n)$. -/
def signedShiftNode (n : ℕ) (k : Fin (2 ^ n * n)) : Matrix (Fin n) (Fin n) ℂ :=
  signedShiftMat n ((signedShiftIndexEquiv n).symm k).1 ((signedShiftIndexEquiv n).symm k).2
/-- Uniform probability cubature weights $(2^n \cdot n)^{-1}$ on the $2^n n$ signed shifts. -/
def signedShiftWeight (n : ℕ) : Fin (2 ^ n * n) → ℝ :=
  Function.const (Fin (2 ^ n * n)) (((2 ^ n * n : ℕ) : ℝ))⁻¹
/-- Exact Schur-orthogonality cubature theorem for $\pi_{\mathrm{std}}$ over $H_n \le U(n)$. -/
theorem isSchurCubature_signedShift {n : ℕ} (hn : 0 < n) :
    IsSchurCubature n n (2 ^ n * n) (stdUnitaryRep n)
      (signedShiftNode n) (signedShiftWeight n) (n : ℝ) := by
  have hn_real : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard_pos : 0 < ((2 ^ n * n : ℕ) : ℝ) := by
    push_cast
    positivity
  refine ⟨hn_real, fun k => ⟨isUnitaryMatrix_signedShiftMat n _ _, inv_pos.mpr hcard_pos⟩, ?_⟩
  intro u u' w w'
  unfold signedShiftNode signedShiftWeight
  dsimp only [Function.const]
  rw [← Equiv.sum_comp (signedShiftIndexEquiv n)]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hinner_eval :
      (∑ ε : Fin n → Bool, ∑ t : Fin n,
        matrixCoeff (stdUnitaryRep n) u u' (signedShiftMat n ε t) *
          star (matrixCoeff (stdUnitaryRep n) w w' (signedShiftMat n ε t))) =
      (2 : ℂ) ^ n * hermInner u w * star (hermInner u' w') := by
    trans ∑ t : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (u (cycAdd t i) * star (u' i) * (star (w (cycAdd t j)) * w' j)) *
          (∑ ε : Fin n → Bool, signVal (ε i) * signVal (ε j))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      trans ∑ ε : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
          (u (cycAdd t i) * star (u' i) * (star (w (cycAdd t j)) * w' j)) *
            (signVal (ε i) * signVal (ε j))
      · refine Finset.sum_congr rfl fun ε hε => ?_
        unfold matrixCoeff stdUnitaryRep hermInner
        simp only [signedShiftMat_mulVec, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [star_mul', star_star, star_signVal]
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j hj => (Finset.mul_sum _ _ _).symm
    · trans ∑ t : Fin n, ∑ i : Fin n,
          (2 : ℂ) ^ n * (u (cycAdd t i) * star (w (cycAdd t i))) * (star (u' i) * w' i)
      · refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun i hi => ?_
        rw [Fintype.sum_eq_single i fun j hji => by
          rw [sum_signVal_mul_orthog]
          simp [Ne.symm hji]]
        rw [sum_signVal_mul_orthog]
        simp only [↓reduceIte]
        ring
      · rw [Finset.sum_comm]
        trans ∑ i : Fin n, (2 : ℂ) ^ n * hermInner u w * (star (u' i) * w' i)
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hshift : (∑ t : Fin n, u (cycAdd t i) * star (w (cycAdd t i))) = hermInner u w :=
            Equiv.sum_comp (cycShiftEquiv i) (fun k => u k * star (w k))
          rw [← hshift, Finset.mul_sum, Finset.sum_mul]
        · rw [← Finset.mul_sum]
          congr 1
          unfold hermInner
          rw [star_sum]
          exact Finset.sum_congr rfl fun i hi => by simp [mul_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [hinner_eval]
  have hpow_ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hinv_cast : Complex.ofReal (((2 ^ n * n : ℕ) : ℝ)⁻¹) * (2 : ℂ) ^ n =
      Complex.ofReal ((n : ℝ)⁻¹) := by
    push_cast
    field_simp [hpow_ne, hn_ne]
  linear_combination (hermInner u w * star (hermInner u' w')) * hinv_cast
/-- Column-embedding matrix placing $v \in \mathbb{C}^n$ in column $\alpha \in \mathrm{Fin}\,m$. -/
def colEmbedMat (n m : ℕ) (α : Fin m) (v : Fin n → ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  fun i j => if j = α then v i else 0
/-- Canonical $U(n)$-equivariant column intertwiner family into the linearized Weil space. -/
def weilColIntertwiner (n m : ℕ) (α : Fin m) (v : Fin n → ℂ) : Fin (n * m) → ℂ :=
  matToVec (colEmbedMat n m α v)
theorem isThetaIntertwining_weilCol (n m : ℕ) :
    IsThetaIntertwining n n (n * m) m (stdUnitaryRep n) (weilLinRep n m)
      (weilColIntertwiner n m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α a b u w
    ext idx
    dsimp only [weilColIntertwiner, matToVec, colEmbedMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hcol : (finProdFinEquiv.symm idx).2 = α
    · simp only [hcol, ↓reduceIte]
    · simp only [hcol, ↓reduceIte]
      ring
  · intro α β u w
    unfold weilColIntertwiner
    rw [hermInner_matToVec, matHermInner_eq_sum]
    by_cases hαβ : α = β
    · subst hαβ
      simp only [↓reduceIte]
      unfold hermInner colEmbedMat
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Fintype.sum_eq_single α fun j hjα => by simp [hjα]]
      simp
    · simp only [hαβ, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      unfold colEmbedMat
      by_cases hjα : j = α
      · subst hjα
        simp [hαβ]
      · simp [hjα]
  · intro α g hg v
    unfold weilColIntertwiner weilLinRep stdUnitaryRep
    rw [vecToMat_matToVec]
    congr 1
    ext i j
    simp only [colEmbedMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    by_cases hjα : j = α
    · subst hjα
      simp
    · simp [hjα]
private lemma matToVec_eq_sum_weilColIntertwiner {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    matToVec A = ∑ α : Fin m, weilColIntertwiner n m α (fun i => A i α) := by
  ext idx
  rw [Finset.sum_apply, Fintype.sum_eq_single (finProdFinEquiv.symm idx).2]
  · dsimp only [weilColIntertwiner, matToVec, colEmbedMat]
    simp only [↓reduceIte]
  · intro α hne
    dsimp only [weilColIntertwiner, matToVec, colEmbedMat]
    simp only [Ne.symm hne, ↓reduceIte]

/-! ### 6. Ramified Congruence Collapse, Archimedean Positivity, and Bad-Set Products -/

/-- First coordinate basis vector $e_0 = (1, 0, \dots, 0) \in \mathbb{C}^n$. -/
def firstBasisVec (n : ℕ) : Fin n → ℂ := fun i => if i.1 = 0 then 1 else 0
private lemma firstBasisVec_ne_zero {n : ℕ} (hn : 0 < n) : firstBasisVec n ≠ 0 := by
  intro hz
  have h0 : firstBasisVec n ⟨0, hn⟩ = 0 := congrFun hz ⟨0, hn⟩
  simp [firstBasisVec] at h0
@[scoped simp] theorem vecNormSq_firstBasisVec {n : ℕ} (hn : 0 < n) :
    vecNormSq (firstBasisVec n) = 1 := by
  unfold vecNormSq firstBasisVec
  rw [Fintype.sum_eq_single ⟨0, hn⟩ fun i hi0 => by
    simp [show i.1 ≠ 0 from fun hv => hi0 (Fin.ext hv)]]
  simp
/-- Mirabolic unitary subgroup $K_1(n) = \{g \in U(n) \mid g e_0 = e_0\}$. -/
def IsMirabolicUnitary (n : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsUnitaryMatrix n g ∧ g.mulVec (firstBasisVec n) = firstBasisVec n
/-- Unbundled subgroup predicate inside $U(n)$ (modeling a congruence subgroup). -/
def IsCongruenceSubgroup (n : ℕ) (memK : Matrix (Fin n) (Fin n) ℂ → Prop) : Prop := memK 1 ∧
  (∀ g : Matrix (Fin n) (Fin n) ℂ, memK g → IsUnitaryMatrix n g) ∧
  (∀ g : Matrix (Fin n) (Fin n) ℂ, memK g → memK g⁻¹) ∧
  (∀ g h : Matrix (Fin n) (Fin n) ℂ, memK g → memK h → memK (g * h))
/-- Unbundled predicate asserting that $v \ne 0$ is fixed by a unitary subgroup $K$. -/
def IsCongruenceInvariantVec (n d : ℕ) (memK : Matrix (Fin n) (Fin n) ℂ → Prop)
    (π : UnitaryAct n d) (v : Fin d → ℂ) : Prop :=
  v ≠ 0 ∧ ∀ g : Matrix (Fin n) (Fin n) ℂ, memK g → π g v = v
theorem isCongruenceSubgroup_mirabolic (n : ℕ) :
    IsCongruenceSubgroup n (IsMirabolicUnitary n) := by
  refine ⟨⟨isUnitaryMatrix_one n, by simp⟩, fun g hg => hg.1, ?_, ?_⟩
  · intro g hg
    refine ⟨isUnitaryMatrix_inv hg.1, ?_⟩
    calc
      g⁻¹.mulVec (firstBasisVec n)
        = g⁻¹.mulVec (g.mulVec (firstBasisVec n)) := by rw [hg.2]
      _ = (g⁻¹ * g).mulVec (firstBasisVec n) := by rw [Matrix.mulVec_mulVec]
      _ = firstBasisVec n := by
            rw [inv_eq_conjTranspose_of_isUnitaryMatrix hg.1, hg.1.2, Matrix.one_mulVec]
  · intro g h hg hh
    exact ⟨isUnitaryMatrix_mul hg.1 hh.1, by rw [← Matrix.mulVec_mulVec, hh.2, hg.2]⟩
theorem isCongruenceInvariantVec_firstBasis {n : ℕ} (hn : 0 < n) :
    IsCongruenceInvariantVec n n (IsMirabolicUnitary n) (stdUnitaryRep n) (firstBasisVec n) := by
  exact ⟨firstBasisVec_ne_zero hn, fun g hg => hg.2⟩
/-- Indicator matrix section supported on a unitary subgroup $K$ scaled by
$\|\varphi\|_F^2$. -/
def congruenceWeilSection {n m : ℕ} (memK : Matrix (Fin n) (Fin n) ℂ → Prop)
    (φ : Matrix (Fin n) (Fin m) ℂ) (g : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  @ite ℂ (memK g) (Classical.propDecidable (memK g)) (Complex.ofReal (matFrobNormSq φ)) 0
theorem congruenceWeilSection_one {n m : ℕ} {memK : Matrix (Fin n) (Fin n) ℂ → Prop}
    (hK : IsCongruenceSubgroup n memK) (φ : Matrix (Fin n) (Fin m) ℂ) :
    congruenceWeilSection memK φ 1 = Complex.ofReal (matFrobNormSq φ) := by
  simp [congruenceWeilSection, hK.1]
theorem congruenceWeilSection_inv_eq_star {n m : ℕ} {memK : Matrix (Fin n) (Fin n) ℂ → Prop}
    (hK : IsCongruenceSubgroup n memK) (φ : Matrix (Fin n) (Fin m) ℂ)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnitaryMatrix n g) :
    congruenceWeilSection memK φ g⁻¹ = star (congruenceWeilSection memK φ g) := by
  unfold congruenceWeilSection
  have hiff : memK g⁻¹ ↔ memK g := by
    refine ⟨fun hinv => ?_, hK.2.2.1 g⟩
    have hinv2 : memK g⁻¹⁻¹ := hK.2.2.1 g⁻¹ hinv
    rwa [inv_eq_conjTranspose_of_isUnitaryMatrix (isUnitaryMatrix_inv hg),
      inv_eq_conjTranspose_of_isUnitaryMatrix hg, Matrix.conjTranspose_conjTranspose] at hinv2
  by_cases hmem : memK g
  · simp [hmem, hiff.mpr hmem]
  · simp [hmem, show ¬ memK g⁻¹ from fun hi => hmem (hiff.mp hi)]
/-- Finite coset-representative doubling sum paired with a subgroup-supported section. -/
def ramifiedDoublingIntegral {n d m r : ℕ} (π : UnitaryAct n d)
    (memK : Matrix (Fin n) (Fin n) ℂ → Prop) (volK : ℝ)
    (g : Fin r → Matrix (Fin n) (Fin n) ℂ) (s₀ : ℝ)
    (v : Fin d → ℂ) (φ : Matrix (Fin n) (Fin m) ℂ) : ℂ :=
  ∑ i : Fin r, Complex.ofReal (volK * Real.rpow (Complex.normSq (g i).det) s₀) *
    matrixCoeff π v v (g i) * star (congruenceWeilSection memK φ (g i))
/-- Single-coset collapse identity for a subgroup-supported doubling sum. -/
theorem ramifiedDoublingIntegral_collapse {n d m r : ℕ}
    {π : UnitaryAct n d} {memK : Matrix (Fin n) (Fin n) ℂ → Prop}
    (hK : IsCongruenceSubgroup n memK) {v : Fin d → ℂ}
    (hv : IsCongruenceInvariantVec n d memK π v) (volK : ℝ)
    (g : Fin r → Matrix (Fin n) (Fin n) ℂ) (i₀ : Fin r) (hi₀ : memK (g i₀))
    (hcoset : ∀ i : Fin r, i ≠ i₀ → ¬ memK (g i)) (s₀ : ℝ) (φ : Matrix (Fin n) (Fin m) ℂ) :
    ramifiedDoublingIntegral π memK volK g s₀ v φ =
      Complex.ofReal (volK * vecNormSq v * matFrobNormSq φ) := by
  unfold ramifiedDoublingIntegral
  rw [Fintype.sum_eq_single i₀ fun i hine => by simp [congruenceWeilSection, hcoset i hine]]
  have hcoeff : matrixCoeff π v v (g i₀) = Complex.ofReal (vecNormSq v) := by
    unfold matrixCoeff
    rw [hv.2 (g i₀) hi₀, hermInner_self_eq_vecNormSq]
  have hsec : congruenceWeilSection memK φ (g i₀) = Complex.ofReal (matFrobNormSq φ) := by
    simp [congruenceWeilSection, hi₀]
  rw [rpow_normSq_det_of_isUnitaryMatrix (hK.2.1 (g i₀) hi₀) s₀, mul_one, hcoeff, hsec,
    Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring
/-- Partial identity matrix $I_{n \times m} \in M_{n \times m}(\mathbb{C})$. -/
def partialIdMat (n m : ℕ) : Matrix (Fin n) (Fin m) ℂ := fun i j => if i.1 = j.1 then 1 else 0
private lemma partialIdMat_ne_zero {n m : ℕ} (hnm : IsStableThetaPair n m) :
    partialIdMat n m ≠ 0 := by
  rcases hnm with ⟨hn2, hle⟩
  intro hz
  have h00 : partialIdMat n m ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 :=
    congrFun (congrFun hz ⟨0, by omega⟩) ⟨0, by omega⟩
  simp [partialIdMat] at h00
/-- Ramified non-archimedean test-vector positivity theorem for every $s_0 \in \mathbb{R}$. -/
theorem exists_ramified_test_section_pos {n d m r : ℕ}
    {π : UnitaryAct n d} {memK : Matrix (Fin n) (Fin n) ℂ → Prop}
    (hnm : IsStableThetaPair n m) (hK : IsCongruenceSubgroup n memK)
    {v : Fin d → ℂ} (hv : IsCongruenceInvariantVec n d memK π v) {volK : ℝ} (hvol : 0 < volK)
    (g : Fin r → Matrix (Fin n) (Fin n) ℂ) (i₀ : Fin r) (hi₀ : memK (g i₀))
    (hcoset : ∀ i : Fin r, i ≠ i₀ → ¬ memK (g i)) (s₀ : ℝ) :
    ∃ φ : Matrix (Fin n) (Fin m) ℂ, φ ≠ 0 ∧
      (ramifiedDoublingIntegral π memK volK g s₀ v φ).im = 0 ∧
      0 < (ramifiedDoublingIntegral π memK volK g s₀ v φ).re := by
  have hφ_pos : 0 < matFrobNormSq (partialIdMat n m) :=
    matFrobNormSq_pos_of_ne_zero (partialIdMat_ne_zero hnm)
  refine ⟨partialIdMat n m, partialIdMat_ne_zero hnm, ?_⟩
  rw [ramifiedDoublingIntegral_collapse hK hv volK g i₀ hi₀ hcoset s₀ (partialIdMat n m)]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact mul_pos (mul_pos hvol (vecNormSq_pos_of_ne_zero hv.1)) hφ_pos
/-- Archimedean Gaussian normalized local doubling integral on $U(n)$. -/
def archGaussianDoublingIntegral {n m : ℕ} (s₀ : ℝ) (v : Fin n → ℂ)
    (A : Matrix (Fin n) (Fin m) ℂ) : ℂ :=
  Complex.ofReal ((2 * Real.pi)⁻¹) *
    seesawDoublingIntegral (stdUnitaryRep n) (weilLinRep n m)
      (signedShiftNode n) (signedShiftWeight n) s₀ v (matToVec A)
theorem archGaussianDoublingIntegral_eq_theta {n m : ℕ} (hnm : IsStableThetaPair n m) (s₀ : ℝ)
    (v : Fin n → ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    archGaussianDoublingIntegral s₀ v A =
      Complex.ofReal ((2 * Real.pi)⁻¹ * (1 + s₀)⁻¹ * (n : ℝ)⁻¹ *
        vecNormSq (howeThetaPairing (weilColIntertwiner n m) (matToVec A) v)) := by
  have hn : 0 < n := by
    rcases hnm with ⟨hn2, hle⟩
    omega
  unfold archGaussianDoublingIntegral
  rw [matToVec_eq_sum_weilColIntertwiner A,
    seesawDoublingIntegral_eq_theta_normSq (isUnitaryRep_weilLin n m)
      (isThetaIntertwining_weilCol n m) (isSchurCubature_signedShift hn) s₀ v (fun α i => A i α),
    ← matToVec_eq_sum_weilColIntertwiner A, ← Complex.ofReal_mul]
  congr 1
  ring
/-- J.-S. Li's archimedean Gaussian / minimal $K$-type test-vector positivity theorem. -/
theorem archGaussianDoublingIntegral_pos_of_theta {n m : ℕ}
    (hnm : IsStableThetaPair n m) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (v : Fin n → ℂ) (A : Matrix (Fin n) (Fin m) ℂ)
    (htheta : howeThetaPairing (weilColIntertwiner n m) (matToVec A) v ≠ 0) :
    (archGaussianDoublingIntegral s₀ v A).im = 0 ∧
    0 < (archGaussianDoublingIntegral s₀ v A).re := by
  have hn : 0 < (n : ℝ) := by
    have hn2 : 2 ≤ n := hnm.1
    exact_mod_cast (show 0 < n by omega)
  rw [archGaussianDoublingIntegral_eq_theta hnm s₀ v A]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact mul_pos
    (mul_pos (mul_pos (inv_pos.mpr (by positivity)) (inv_pos.mpr (by linarith))) (inv_pos.mpr hn))
    (vecNormSq_pos_of_ne_zero htheta)
theorem exists_archGaussian_test_section_pos {n m : ℕ}
    (hnm : IsStableThetaPair n m) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {v : Fin n → ℂ} (hv : v ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin m) ℂ, A ≠ 0 ∧
      (archGaussianDoublingIntegral s₀ v A).im = 0 ∧
      0 < (archGaussianDoublingIntegral s₀ v A).re := by
  have hm0 : 0 < m := by
    rcases hnm with ⟨hn2, hle⟩
    omega
  let α₀ : Fin m := ⟨0, hm0⟩
  let A : Matrix (Fin n) (Fin m) ℂ := colEmbedMat n m α₀ v
  have hA_ne : A ≠ 0 := fun hz => hv (by
    ext i
    simpa [A, colEmbedMat] using congrFun (congrFun hz i) α₀)
  have htheta_ne : howeThetaPairing (weilColIntertwiner n m) (matToVec A) v ≠ 0 := by
    intro hz
    have h0 : howeThetaPairing (weilColIntertwiner n m) (matToVec A) v α₀ = 0 := congrFun hz α₀
    have heval : howeThetaPairing (weilColIntertwiner n m) (matToVec A) v α₀ =
        Complex.ofReal (vecNormSq v) := by
      unfold howeThetaPairing
      change hermInner (weilColIntertwiner n m α₀ v) (weilColIntertwiner n m α₀ v) = _
      rw [(isThetaIntertwining_weilCol n m).2.1 α₀ α₀ v v]
      simp [hermInner_self_eq_vecNormSq]
    rw [heval] at h0
    exact (ne_of_gt (vecNormSq_pos_of_ne_zero hv)) (Complex.ofReal_injective h0)
  exact ⟨A, hA_ne, archGaussianDoublingIntegral_pos_of_theta hnm hs₀ v A htheta_ne⟩
/-- Multi-place finite bad-set product positivity theorem. -/
theorem multiPlaceDoublingProduct_re_pos {ι : Type*} (S : Finset ι) (Z : ι → ℂ)
    (hZ : ∀ w ∈ S, (Z w).im = 0 ∧ 0 < (Z w).re) :
    (∏ w ∈ S, Z w).im = 0 ∧ 0 < (∏ w ∈ S, Z w).re := by
  have heq : (∏ w ∈ S, Z w) = Complex.ofReal (∏ w ∈ S, (Z w).re) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun w hw => ?_
    apply Complex.ext
    · simp
    · simpa using (hZ w hw).1
  rw [heq]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact Finset.prod_pos fun w hw => (hZ w hw).2
theorem badPlacePartitionProduct_pos {ι : Type*} (S : Finset ι) (isArch : ι → Bool)
    (Zram Zarch : ι → ℂ)
    (hram : ∀ w ∈ S, isArch w = false → (Zram w).im = 0 ∧ 0 < (Zram w).re)
    (harch : ∀ w ∈ S, isArch w = true → (Zarch w).im = 0 ∧ 0 < (Zarch w).re) :
    (∏ w ∈ S, if isArch w then Zarch w else Zram w).im = 0 ∧
    0 < (∏ w ∈ S, if isArch w then Zarch w else Zram w).re := by
  refine multiPlaceDoublingProduct_re_pos S (fun w => if isArch w then Zarch w else Zram w) ?_
  intro w hw
  by_cases his : isArch w = true
  · simpa [his] using harch w hw his
  · have hfalse : isArch w = false := Bool.eq_false_iff.mpr his
    simpa [hfalse] using hram w hw hfalse

/-! ### 7. Higher-Rank Ground Instances and Sharpness / Singular Rank Counterexamples -/

/-- Rational-Gaussian 2-plane Givens unitary rotation matrix in $U(n)$. -/
def givensRotMat (n : ℕ) (p q : Fin n) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    if (i = p ∧ j = p) ∨ (i = q ∧ j = q) then (3 : ℂ) / 5
    else if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (4 : ℂ) / 5 * Complex.I
    else if i = j then 1 else 0
private lemma givensRotMat_symm_pq (n : ℕ) (p q : Fin n) :
    givensRotMat n p q = givensRotMat n q p := by
  ext i j
  unfold givensRotMat
  by_cases h1 : (i = p ∧ j = p) ∨ (i = q ∧ j = q)
  · simp [h1, h1.symm]
  · have h1' : ¬ ((i = q ∧ j = q) ∨ (i = p ∧ j = p)) := fun h => h1 h.symm
    by_cases h2 : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
    · simp [h1, h1', h2, h2.symm]
    · simp [h1, h1', h2, show ¬ ((i = q ∧ j = p) ∨ (i = p ∧ j = q)) from fun h => h2 h.symm]
private lemma givensRot_row_p {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (k : Fin n) :
    (givensRotMat n p q * (givensRotMat n p q).conjTranspose) p k =
      (1 : Matrix (Fin n) (Fin n) ℂ) p k := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  rw [← Finset.add_sum_erase (Finset.univ.erase p) _
    (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest : (∑ j ∈ (Finset.univ.erase p).erase q,
      givensRotMat n p q p j * star (givensRotMat n p q k j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjp : j ≠ p := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
    have hjq : j ≠ q := (Finset.mem_erase.mp hj).1
    simp [givensRotMat, hjp, hjq, hjp.symm, hpq]
  rw [hrest, add_zero]
  have hgpp : givensRotMat n p q p p = 3 / 5 := by simp [givensRotMat]
  have hgpq : givensRotMat n p q p q = 4 / 5 * Complex.I := by simp [givensRotMat, hpq, hpq.symm]
  have hgqp : givensRotMat n p q q p = 4 / 5 * Complex.I := by simp [givensRotMat, hpq, hpq.symm]
  have hgqq : givensRotMat n p q q q = 3 / 5 := by simp [givensRotMat]
  by_cases hkp : k = p
  · subst hkp
    rw [hgpp, hgpq, Matrix.one_apply_eq]
    simp only [star_div₀, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    linear_combination (-(16 / 25 : ℂ)) * Complex.I_sq
  · by_cases hkq : k = q
    · subst hkq
      rw [hgpp, hgqp, hgpq, hgqq, Matrix.one_apply_ne hpq]
      simp only [star_div₀, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
      ring
    · simp [givensRotMat, hpq, hpq.symm, hkp, hkq, Ne.symm hkp]
theorem isUnitaryMatrix_givensRotMat {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    IsUnitaryMatrix n (givensRotMat n p q) := by
  have hright : givensRotMat n p q * (givensRotMat n p q).conjTranspose = 1 := by
    ext i k
    by_cases hip : i = p
    · subst hip
      exact givensRot_row_p hpq k
    · by_cases hiq : i = q
      · subst hiq
        rw [givensRotMat_symm_pq n p i]
        exact givensRot_row_p hpq.symm k
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Fintype.sum_eq_single i fun j hji => by simp [givensRotMat, hip, hiq, Ne.symm hji]]
        have hdiag : givensRotMat n p q i i = 1 := by simp [givensRotMat, hip, hiq]
        rw [hdiag, one_mul]
        by_cases hik : i = k
        · subst hik
          simp [hdiag]
        · simp [givensRotMat, hip, hiq, hik, Ne.symm hik]
  exact ⟨hright, mul_eq_one_comm.mp hright⟩
theorem isUnitaryMatrix_groundRot2 :
    IsUnitaryMatrix 2 (givensRotMat 2 ⟨0, by decide⟩ ⟨1, by decide⟩) :=
  isUnitaryMatrix_givensRotMat (by decide)
theorem isUnitaryMatrix_groundRot3 :
    IsUnitaryMatrix 3 (givensRotMat 3 ⟨0, by decide⟩ ⟨1, by decide⟩) :=
  isUnitaryMatrix_givensRotMat (by decide)
private lemma givensRotMat_fixes_firstBasis {n : ℕ} {p q : Fin n}
    (hp0 : p.1 ≠ 0) (hq0 : q.1 ≠ 0) :
    (givensRotMat n p q).mulVec (firstBasisVec n) = firstBasisVec n := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  have hn0 : 0 < n := Nat.zero_lt_of_lt p.2
  rw [Fintype.sum_eq_single ⟨0, hn0⟩ fun j hj0 => by
    simp [firstBasisVec, show j.1 ≠ 0 from fun hv => hj0 (Fin.ext hv)]]
  have hp_ne : ⟨0, hn0⟩ ≠ p := fun h => hp0 (congrArg Fin.val h).symm
  have hq_ne : ⟨0, hn0⟩ ≠ q := fun h => hq0 (congrArg Fin.val h).symm
  by_cases hi0 : i = ⟨0, hn0⟩
  · subst hi0
    simp [givensRotMat, firstBasisVec, hp_ne, hq_ne]
  · simp [givensRotMat, firstBasisVec, hp_ne, hq_ne, hi0,
      show i.1 ≠ 0 from fun hv => hi0 (Fin.ext hv)]
theorem isMirabolicUnitary_ground2 :
    IsMirabolicUnitary 2 (signedShiftMat 2 (fun i => decide (i.1 = 1)) ⟨0, by decide⟩) := by
  refine ⟨isUnitaryMatrix_signedShiftMat 2 _ _, ?_⟩
  ext i
  rw [signedShiftMat_mulVec]
  fin_cases i
  · simp [cycAdd, signVal, firstBasisVec]
  · simp [cycAdd, signVal, firstBasisVec]
theorem isMirabolicUnitary_ground3 :
    IsMirabolicUnitary 3 (givensRotMat 3 ⟨1, by decide⟩ ⟨2, by decide⟩) :=
  ⟨isUnitaryMatrix_givensRotMat (by decide), givensRotMat_fixes_firstBasis (by decide) (by decide)⟩
theorem isStableThetaPair_2_2 : IsStableThetaPair 2 2 := ⟨by decide, by decide⟩
theorem isStableThetaPair_2_3 : IsStableThetaPair 2 3 := ⟨by decide, by decide⟩
theorem isStableThetaPair_3_4 : IsStableThetaPair 3 4 := ⟨by decide, by decide⟩
theorem isUnitaryRep_std_2 : IsUnitaryRep 2 2 (stdUnitaryRep 2) := isUnitaryRep_std 2
theorem isUnitaryRep_weilLin_3_4 : IsUnitaryRep 3 12 (weilLinRep 3 4) := isUnitaryRep_weilLin 3 4
/-- Ground paired Schur--Hadamard kernel at $(n, m) = (2, 3)$. -/
def groundPairedKernel23 (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  matrixCoeff (stdUnitaryRep 2) (firstBasisVec 2) (firstBasisVec 2) g *
    gaussWeilSection 1 (partialIdMat 2 3) g
/-- Ground paired Schur--Hadamard kernel at $(n, m) = (3, 4)$. -/
def groundPairedKernel34 (g : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  matrixCoeff (stdUnitaryRep 3) (firstBasisVec 3) (firstBasisVec 3) g *
    gaussWeilSection 1 (partialIdMat 3 4) g
theorem isPosDefUnitaryKernel_ground23 : IsPosDefUnitaryKernel 2 groundPairedKernel23 :=
  isPosDefUnitaryKernel_paired_gaussWeil (isUnitaryRep_std 2) (firstBasisVec 2) 1 (partialIdMat 2 3)
theorem isPosDefUnitaryKernel_ground34 : IsPosDefUnitaryKernel 3 groundPairedKernel34 :=
  isPosDefUnitaryKernel_paired_gaussWeil (isUnitaryRep_std 3) (firstBasisVec 3) 1 (partialIdMat 3 4)
theorem isSchurCubature_signedShift_2 :
    IsSchurCubature 2 2 8 (stdUnitaryRep 2) (signedShiftNode 2) (signedShiftWeight 2) 2 :=
  isSchurCubature_signedShift (n := 2) (by decide)
theorem isSchurCubature_signedShift_3 :
    IsSchurCubature 3 3 24 (stdUnitaryRep 3) (signedShiftNode 3) (signedShiftWeight 3) 3 :=
  isSchurCubature_signedShift (n := 3) (by decide)
theorem isThetaIntertwining_weil_2_3 :
    IsThetaIntertwining 2 2 6 3 (stdUnitaryRep 2) (weilLinRep 2 3) (weilColIntertwiner 2 3) :=
  isThetaIntertwining_weilCol 2 3
theorem isThetaIntertwining_weil_3_4 :
    IsThetaIntertwining 3 3 12 4 (stdUnitaryRep 3) (weilLinRep 3 4) (weilColIntertwiner 3 4) :=
  isThetaIntertwining_weilCol 3 4
theorem isCongruenceSubgroup_mirabolic_2 : IsCongruenceSubgroup 2 (IsMirabolicUnitary 2) :=
  isCongruenceSubgroup_mirabolic 2
theorem isCongruenceSubgroup_mirabolic_3 : IsCongruenceSubgroup 3 (IsMirabolicUnitary 3) :=
  isCongruenceSubgroup_mirabolic 3
theorem isCongruenceInvariantVec_ground2 :
    IsCongruenceInvariantVec 2 2 (IsMirabolicUnitary 2) (stdUnitaryRep 2) (firstBasisVec 2) :=
  isCongruenceInvariantVec_firstBasis (by decide)
theorem isCongruenceInvariantVec_ground3 :
    IsCongruenceInvariantVec 3 3 (IsMirabolicUnitary 3) (stdUnitaryRep 3) (firstBasisVec 3) :=
  isCongruenceInvariantVec_firstBasis (by decide)
private lemma theta_partialId_firstBasis_ne_zero {n m : ℕ} (hnm : IsStableThetaPair n m) :
    howeThetaPairing (weilColIntertwiner n m) (matToVec (partialIdMat n m))
      (firstBasisVec n) ≠ 0 := by
  rcases hnm with ⟨hn2, hle⟩
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  intro hz
  have h0 : howeThetaPairing (weilColIntertwiner n m) (matToVec (partialIdMat n m))
      (firstBasisVec n) ⟨0, hm0⟩ = 0 := congrFun hz ⟨0, hm0⟩
  unfold howeThetaPairing weilColIntertwiner at h0
  rw [hermInner_matToVec, matHermInner_eq_sum] at h0
  rw [Fintype.sum_eq_single ⟨0, hn0⟩ fun i hi0 => Finset.sum_eq_zero fun j hj => by
    simp [colEmbedMat, firstBasisVec, show i.1 ≠ 0 from fun hv => hi0 (Fin.ext hv)]] at h0
  rw [Fintype.sum_eq_single ⟨0, hm0⟩ fun j hj0 => by simp [colEmbedMat, hj0]] at h0
  simp [partialIdMat, colEmbedMat, firstBasisVec] at h0
theorem groundDoublingPos_2_2 : 0 < (archGaussianDoublingIntegral (criticalDoublingPoint 2 2)
      (firstBasisVec 2) (partialIdMat 2 2)).re :=
  (archGaussianDoublingIntegral_pos_of_theta isStableThetaPair_2_2
    (criticalDoublingPoint_nonneg isStableThetaPair_2_2) (firstBasisVec 2) (partialIdMat 2 2)
    (theta_partialId_firstBasis_ne_zero isStableThetaPair_2_2)).2
theorem groundDoublingPos_2_3 : 0 < (archGaussianDoublingIntegral (criticalDoublingPoint 2 3)
      (firstBasisVec 2) (partialIdMat 2 3)).re :=
  (archGaussianDoublingIntegral_pos_of_theta isStableThetaPair_2_3
    (criticalDoublingPoint_nonneg isStableThetaPair_2_3) (firstBasisVec 2) (partialIdMat 2 3)
    (theta_partialId_firstBasis_ne_zero isStableThetaPair_2_3)).2
theorem groundDoublingPos_3_4 : 0 < (archGaussianDoublingIntegral (criticalDoublingPoint 3 4)
      (firstBasisVec 3) (partialIdMat 3 4)).re :=
  (archGaussianDoublingIntegral_pos_of_theta isStableThetaPair_3_4
    (criticalDoublingPoint_nonneg isStableThetaPair_3_4) (firstBasisVec 3) (partialIdMat 3 4)
    (theta_partialId_firstBasis_ne_zero isStableThetaPair_3_4)).2
/-- Sharpness counterexample (i): exact vanishing when $v$ is orthogonal to the Howe theta image. -/
theorem archGaussianDoublingIntegral_zero_of_orthog {n m : ℕ}
    (hnm : IsStableThetaPair n m) (s₀ : ℝ) (v : Fin n → ℂ) (A : Matrix (Fin n) (Fin m) ℂ)
    (horth : howeThetaPairing (weilColIntertwiner n m) (matToVec A) v = 0) :
    archGaussianDoublingIntegral s₀ v A = 0 := by
  rw [archGaussianDoublingIntegral_eq_theta hnm s₀ v A, horth,
    (vecNormSq_eq_zero_iff 0).mpr rfl, mul_zero, Complex.ofReal_zero]
/-- Nonzero rectangular matrix supported at $(1, 0)$, orthogonal to $e_0$. -/
def orthogTestMat (n m : ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  fun i j => if i.1 = 1 ∧ j.1 = 0 then 1 else 0
theorem groundOrthogVanishing_2_3 (s₀ : ℝ) : firstBasisVec 2 ≠ 0 ∧ orthogTestMat 2 3 ≠ 0 ∧
      archGaussianDoublingIntegral s₀ (firstBasisVec 2) (orthogTestMat 2 3) = 0 := by
  refine ⟨firstBasisVec_ne_zero (by decide), ?_, ?_⟩
  · intro hz
    have h10 : orthogTestMat 2 3 ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 :=
      congrFun (congrFun hz ⟨1, by decide⟩) ⟨0, by decide⟩
    simp [orthogTestMat] at h10
  · refine archGaussianDoublingIntegral_zero_of_orthog isStableThetaPair_2_3 s₀
      (firstBasisVec 2) (orthogTestMat 2 3) ?_
    ext α
    unfold howeThetaPairing weilColIntertwiner
    rw [hermInner_matToVec, matHermInner_eq_sum]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    fin_cases i
    · simp [orthogTestMat]
    · simp [colEmbedMat, firstBasisVec]
/-- Rank-deficiency determinant theorem: if $m < n$, then $\det(A B) = 0$. -/
theorem det_mul_eq_zero_of_lt {n m : ℕ} (hm : m < n)
    (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) : (A * B).det = 0 := by
  let Apad : Matrix (Fin n) (Fin n) ℂ := fun i k => if hk : k.1 < m then A i ⟨k.1, hk⟩ else 0
  let Bpad : Matrix (Fin n) (Fin n) ℂ := fun k j => if hk : k.1 < m then B ⟨k.1, hk⟩ j else 0
  have hmul : A * B = Apad * Bpad := by
    ext i j
    dsimp only [Matrix.mul_apply]
    let emb : Fin m ↪ Fin n :=
      ⟨fun r => ⟨r.1, lt_trans r.2 hm⟩, fun r₁ r₂ heq => Fin.ext (Fin.mk.inj heq)⟩
    symm
    have hsub : (∑ k : Fin n, Apad i k * Bpad k j) =
        ∑ k ∈ Finset.map emb Finset.univ, Apad i k * Bpad k j := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k hk_univ hk_not
      have hnot_lt : ¬ k.1 < m := fun hk_lt =>
        hk_not (Finset.mem_map.mpr ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [Apad, hnot_lt]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : (emb r).1 < m := r.2
    simp only [Apad, Bpad, hr_lt, ↓reduceDIte]
    rfl
  rw [hmul, Matrix.det_mul,
    Matrix.det_eq_zero_of_column_eq_zero ⟨m, hm⟩ fun i => by simp [Apad], zero_mul]
/-- J.-S. Li's singular Gram-determinant obstruction: for $m < n$, $\det(X X^*) = 0$. -/
theorem det_gram_eq_zero_of_lt {n m : ℕ} (hm : m < n) (X : Matrix (Fin n) (Fin m) ℂ) :
    (X * X.conjTranspose).det = 0 := det_mul_eq_zero_of_lt hm X X.conjTranspose
theorem not_isStableThetaPair_2_1 : ¬ IsStableThetaPair 2 1 := by
  rintro ⟨hn, hm⟩
  omega
theorem det_gram_eq_zero_2_1 (X : Matrix (Fin 2) (Fin 1) ℂ) : (X * X.conjTranspose).det = 0 :=
  det_gram_eq_zero_of_lt (by decide) X
private lemma partialIdMat_mul_conjTranspose {n m : ℕ} (hnm : n ≤ m) :
    partialIdMat n m * (partialIdMat n m).conjTranspose = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, partialIdMat, Matrix.one_apply]
  rw [Fintype.sum_eq_single ⟨i.1, lt_of_lt_of_le i.2 hnm⟩ fun j hji => by
    simp [show i.1 ≠ j.1 from fun hv => hji (Fin.ext hv.symm)]]
  simp only [↓reduceIte]
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik, show k.1 ≠ i.1 from fun hv => hik (Fin.ext hv.symm)]
/-- Exact rank dichotomy for Hermitian Gram determinants on $M_{n \times m}(\mathbb{C})$. -/
theorem exists_det_gram_ne_zero_iff_le (n m : ℕ) :
    (∃ X : Matrix (Fin n) (Fin m) ℂ, (X * X.conjTranspose).det ≠ 0) ↔ n ≤ m := by
  constructor
  · rintro ⟨X, hdet⟩
    by_contra hnot
    exact hdet (det_gram_eq_zero_of_lt (Nat.lt_of_not_ge hnot) X)
  · intro hnm
    refine ⟨partialIdMat n m, ?_⟩
    rw [partialIdMat_mul_conjTranspose hnm, Matrix.det_one]
    exact one_ne_zero

end

end RepresentationTheory.MatrixDoublingPositivity

end
