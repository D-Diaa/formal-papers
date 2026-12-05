module

public import PaperLib.Analysis.HarmonicAnalysis.QuaternionicHarmonic.QuatPolynomialHarmonic

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Highest Weight Quaternionic Harmonic Polynomials

Canonical highest weight vectors $p_{a,b} \in \mathcal{H}_{a+b}(\mathbb{H}^n)$, explicit Lie
algebra generator actions, Casimir eigenvalues on $p_{a,b}$, algebraic classification of highest
weight vectors, and Cartan weight-maximizing existence in nonzero invariant subspaces for $n \ge 2$
(Wang 2010, *J. Geom. Phys.* 60; Wang 2019, *Linear Algebra Appl.* 562;
Ahrens–Cowling–Martini–Müller 2020, *Math. Z.* 294; Fulton–Harris 2004).

## Main declarations

* `PaperLib.Quaternion.quatPolyLieLeft_spnBasisH`, `PaperLib.Quaternion.quatPolyLieLeft_spnBasisX`,
    `PaperLib.Quaternion.quatPolyLieLeft_spnBasisXNeg`,
  `PaperLib.Quaternion.quatPolyLieLeft_spnBasisY`,
    `PaperLib.Quaternion.quatPolyLieLeft_spnBasisYNeg`,
  `PaperLib.Quaternion.quatPolyLieLeft_spnBasisU`,
    `PaperLib.Quaternion.quatPolyLieLeft_spnBasisUNeg`,
  `PaperLib.Quaternion.quatPolyLieRight_sl2BasisH`,
    `PaperLib.Quaternion.quatPolyLieRight_sl2BasisU`,
  `PaperLib.Quaternion.quatPolyLieRight_sl2BasisUNeg`.
* `PaperLib.Quaternion.quatHighestWeightPoly`, `PaperLib.Quaternion.quatHighestWeightPoly_def`,
  `PaperLib.Quaternion.isHomogeneous_quatHighestWeightPoly`,
  `PaperLib.Quaternion.quatPolyLaplacian_quatHighestWeightPoly`,
  `PaperLib.Quaternion.quatHighestWeightPoly_mem_harmonicQuatPolySubmodule`,
    `PaperLib.Quaternion.quatHighestWeightPoly_ne_zero`,
  `PaperLib.Quaternion.quatHighestWeightPoly_ne_zero_sphere`,
  `PaperLib.Quaternion.quatPolyCasimirRight_quatHighestWeightPoly`,
  `PaperLib.Quaternion.quatPolyCasimirLeft_quatHighestWeightPoly`.
* `PaperLib.Quaternion.eq_smul_quatHighestWeightPoly_of_annihilated`,
  `PaperLib.Quaternion.exists_quatHighestWeightPoly_mem_of_invariant`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric MulOpposite Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace RightActions

namespace PaperLib.Quaternion

open _root_.Quaternion

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma ite_and_zero_poly {n : ℕ} {P Q : Prop} [Decidable P] [Decidable Q]
    (a : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    (if P ∧ Q then a else 0) = if P then (if Q then a else 0) else 0 := by
  split_ifs <;> simp_all

private lemma quatPolyLieLeft_zero_right {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : quatPolyLieLeft M 0 = 0 := by
  rw [← quatPolyLieLeftDerivation_apply, map_zero]

private lemma quatPolyLieLeft_neg_right {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft M (-P) = -quatPolyLieLeft M P := by
  rw [← quatPolyLieLeftDerivation_apply, map_neg, quatPolyLieLeftDerivation_apply]

private lemma quatPolyLieLeft_ite {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    {C : Prop} [Decidable C] (P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft M (if C then P else Q) =
      if C then quatPolyLieLeft M P else quatPolyLieLeft M Q := by split_ifs <;> rfl

private lemma quatPolyLieRight_zero_right {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ) :
    quatPolyLieRight (n := n) N 0 = 0 := by
  rw [← quatPolyLieRightDerivation_apply, map_zero]

private lemma quatPolyLieRight_neg_right {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRight N (-P) = -quatPolyLieRight N P := by
  rw [← quatPolyLieRightDerivation_apply, map_neg, quatPolyLieRightDerivation_apply]

/-! ### 3. Highest Weight Vectors $p_{a,b}$, Algebraic Classification, and Existence -/

section HighestWeight

private lemma quatPolyEuler_smul_poly {n : ℕ} (A' : Fin 2) (c : ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyEuler A' (c • P) = c • quatPolyEuler A' P := by
  simp only [MvPolynomial.smul_eq_C_mul, quatPolyEuler_def, quatPolyWirtinger_def,
    MvPolynomial.pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quatPolyLieLeft_spnBasis_eval {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (P R : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
    (h : ∀ q, quatLieActionLeft M (quatPolyEval P) q = quatPolyEval R q) :
    quatPolyLieLeft M P = R :=
  quatPolyEval_injective n (funext fun q ↦ by rw [← quatLieActionLeft_quatPolyEval, h q])

private lemma quatPolyLieRight_sl2_eval {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (P R : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
    (h : ∀ q, quatLieActionRight N (quatPolyEval P) q = quatPolyEval R q) :
    quatPolyLieRight N P = R :=
  quatPolyEval_injective n (funext fun q ↦ by rw [← quatLieActionRight_quatPolyEval, h q])

theorem quatPolyLieLeft_spnBasisH {n : ℕ} (i : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (spnBasisH n i) P = ∑ A' : Fin 2,
      (MvPolynomial.X (Sum.inl i, A') * quatPolyWirtinger (Sum.inl i) A' P -
       MvPolynomial.X (Sum.inr i, A') * quatPolyWirtinger (Sum.inr i) A' P) :=
  quatPolyLieLeft_spnBasis_eval _ P _ fun _ ↦ by
    rw [quatLieActionLeft_spnBasisH, quatPolyEval_sum]; simp [Finset.sum_sub_distrib]

theorem quatPolyLieLeft_spnBasisX {n : ℕ} (i j : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (spnBasisX n i j) P = ∑ A' : Fin 2,
      (MvPolynomial.X (Sum.inl i, A') * quatPolyWirtinger (Sum.inl j) A' P -
       MvPolynomial.X (Sum.inr j, A') * quatPolyWirtinger (Sum.inr i) A' P) :=
  quatPolyLieLeft_spnBasis_eval _ P _ fun _ ↦ by
    rw [quatLieActionLeft_spnBasisX, quatPolyEval_sum]; simp [Finset.sum_sub_distrib]

theorem quatPolyLieLeft_spnBasisXNeg {n : ℕ} (i j : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (spnBasisXNeg n i j) P = ∑ A' : Fin 2,
      (MvPolynomial.X (Sum.inl j, A') * quatPolyWirtinger (Sum.inl i) A' P -
       MvPolynomial.X (Sum.inr i, A') * quatPolyWirtinger (Sum.inr j) A' P) :=
  quatPolyLieLeft_spnBasis_eval _ P _ fun _ ↦ by
    rw [quatLieActionLeft_spnBasisXNeg, quatPolyEval_sum]; simp [Finset.sum_sub_distrib]

theorem quatPolyLieLeft_spnBasisY {n : ℕ} (i j : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (spnBasisY n i j) P = ∑ A' : Fin 2,
      (MvPolynomial.X (Sum.inl i, A') * quatPolyWirtinger (Sum.inr j) A' P +
       MvPolynomial.X (Sum.inl j, A') * quatPolyWirtinger (Sum.inr i) A' P) :=
  quatPolyLieLeft_spnBasis_eval _ P _ fun _ ↦ by
    rw [quatLieActionLeft_spnBasisY, quatPolyEval_sum]; simp [Finset.sum_add_distrib]

theorem quatPolyLieLeft_spnBasisYNeg {n : ℕ} (i j : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (spnBasisYNeg n i j) P = ∑ A' : Fin 2,
      (MvPolynomial.X (Sum.inr i, A') * quatPolyWirtinger (Sum.inl j) A' P +
       MvPolynomial.X (Sum.inr j, A') * quatPolyWirtinger (Sum.inl i) A' P) :=
  quatPolyLieLeft_spnBasis_eval _ P _ fun _ ↦ by
    rw [quatLieActionLeft_spnBasisYNeg, quatPolyEval_sum]; simp [Finset.sum_add_distrib]

theorem quatPolyLieLeft_spnBasisU {n : ℕ} (i : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) : quatPolyLieLeft (spnBasisU n i) P =
      ∑ A' : Fin 2, MvPolynomial.X (Sum.inl i, A') * quatPolyWirtinger (Sum.inr i) A' P :=
  quatPolyLieLeft_spnBasis_eval _ P _ fun _ ↦ by
    rw [quatLieActionLeft_spnBasisU, quatPolyEval_sum]; simp

theorem quatPolyLieLeft_spnBasisUNeg {n : ℕ} (i : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) : quatPolyLieLeft (spnBasisUNeg n i) P =
      ∑ A' : Fin 2, MvPolynomial.X (Sum.inr i, A') * quatPolyWirtinger (Sum.inl i) A' P :=
  quatPolyLieLeft_spnBasis_eval _ P _ fun _ ↦ by
    rw [quatLieActionLeft_spnBasisUNeg, quatPolyEval_sum]; simp

theorem quatPolyLieRight_sl2BasisH {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRight sl2BasisH P = quatPolyEuler 0 P - quatPolyEuler 1 P :=
  quatPolyLieRight_sl2_eval _ P _ fun _ ↦ by rw [quatLieActionRight_sl2BasisH]; simp

theorem quatPolyLieRight_sl2BasisU {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRight sl2BasisU P =
      ∑ A : Fin n ⊕ Fin n, MvPolynomial.X (A, 0) * quatPolyWirtinger A 1 P :=
  quatPolyLieRight_sl2_eval _ P _ fun _ ↦ by
    rw [quatLieActionRight_sl2BasisU, quatPolyEval_sum]; simp

theorem quatPolyLieRight_sl2BasisUNeg {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRight sl2BasisUNeg P =
      ∑ A : Fin n ⊕ Fin n, MvPolynomial.X (A, 1) * quatPolyWirtinger A 0 P :=
  quatPolyLieRight_sl2_eval _ P _ fun _ ↦ by
    rw [quatLieActionRight_sl2BasisUNeg, quatPolyEval_sum]; simp

/-- Canonical highest weight polynomial
$p_{a,b}(z) = (z_0^{0'})^{a - b} (z_0^{0'} z_1^{1'} - z_0^{1'} z_1^{0'})^b$
for $n \ge 1$ (vanishing for $n = 0$, and vanishing for $n = 1, b > 0$). -/
def quatHighestWeightPoly (n a b : ℕ) : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  if hn : 0 < n then
    let i₀ : Fin n := ⟨0, hn⟩; let i₁ : Fin n := ⟨1 % n, Nat.mod_lt 1 hn⟩
    MvPolynomial.X (Sum.inl i₀, 0) ^ (a - b) *
      (MvPolynomial.X (Sum.inl i₀, 0) * MvPolynomial.X (Sum.inl i₁, 1) -
       MvPolynomial.X (Sum.inl i₀, 1) * MvPolynomial.X (Sum.inl i₁, 0)) ^ b
  else 0

theorem quatHighestWeightPoly_def (n a b : ℕ) :
    quatHighestWeightPoly n a b =
      if hn : 0 < n then
        let i₀ : Fin n := ⟨0, hn⟩; let i₁ : Fin n := ⟨1 % n, Nat.mod_lt 1 hn⟩
        MvPolynomial.X (Sum.inl i₀, 0) ^ (a - b) *
          (MvPolynomial.X (Sum.inl i₀, 0) * MvPolynomial.X (Sum.inl i₁, 1) -
           MvPolynomial.X (Sum.inl i₀, 1) * MvPolynomial.X (Sum.inl i₁, 0)) ^ b
      else 0 := (rfl)

private lemma quatHighestWeightPoly_pos {n a b : ℕ} (hn : 0 < n) :
    quatHighestWeightPoly n a b =
      MvPolynomial.X (Sum.inl (⟨0, hn⟩ : Fin n), (0 : Fin 2)) ^ (a - b) *
        (MvPolynomial.X (Sum.inl (⟨0, hn⟩ : Fin n), (0 : Fin 2)) *
          MvPolynomial.X (Sum.inl (⟨1 % n, Nat.mod_lt 1 hn⟩ : Fin n), (1 : Fin 2)) -
         MvPolynomial.X (Sum.inl (⟨0, hn⟩ : Fin n), (1 : Fin 2)) *
          MvPolynomial.X (Sum.inl (⟨1 % n, Nat.mod_lt 1 hn⟩ : Fin n), (0 : Fin 2))) ^ b := by
  rw [quatHighestWeightPoly_def]; split_ifs; rfl

/-- For $n \ge 2$ and $b \le a$ (or $n \ge 1$ and $b = 0$), $p_{a,b}$ is homogeneous of degree
$a + b$. -/
theorem isHomogeneous_quatHighestWeightPoly {n a b : ℕ}
    (h : (2 ≤ n ∧ b ≤ a) ∨ (0 < n ∧ b = 0)) :
    (quatHighestWeightPoly n a b).IsHomogeneous (a + b) := by
  have hn : 0 < n := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rw [quatHighestWeightPoly_pos hn]
  have hx (k : Fin n) (A' : Fin 2) :=
    MvPolynomial.isHomogeneous_X ℂ ((Sum.inl k, A') : (Fin n ⊕ Fin n) × Fin 2)
  have hD := ((hx ⟨0, hn⟩ 0).mul (hx ⟨1 % n, Nat.mod_lt 1 hn⟩ 1)).sub
    ((hx ⟨0, hn⟩ 1).mul (hx ⟨1 % n, Nat.mod_lt 1 hn⟩ 0))
  have hdeg : 1 * (a - b) + 2 * b = a + b := by rcases h with ⟨_, hba⟩ | ⟨_, rfl⟩ <;> omega
  rw [← hdeg]; exact ((hx _ _).pow (a - b)).mul (hD.pow b)

private lemma quatPolyWirtinger_inr_quatHighestWeightPoly (n a b : ℕ) (i : Fin n) (A' : Fin 2) :
    quatPolyWirtinger (Sum.inr i) A' (quatHighestWeightPoly n a b) = 0 := by
  by_cases hn : 0 < n <;> [rw [quatHighestWeightPoly_pos hn]; skip] <;>
    simp [quatHighestWeightPoly_def, hn]

/-- Every $p_{a,b}$ is harmonic: $\Delta_{\mathrm{poly}} p_{a,b} = 0$. -/
theorem quatPolyLaplacian_quatHighestWeightPoly (n a b : ℕ) :
    quatPolyLaplacian (quatHighestWeightPoly n a b) = 0 := by
  rw [quatPolyLaplacian_def]
  have hz (A B : Fin n ⊕ Fin n) : MvPolynomial.C (quatSympJ (Fin n) A B) *
      quatPolyWirtinger A 0 (quatPolyWirtinger B 1 (quatHighestWeightPoly n a b)) = 0 := by
    rcases A with i | i <;> rcases B with j | j
    · simp
    · simp [quatPolyWirtinger_inr_quatHighestWeightPoly]
    · rw [quatPolyWirtinger_comm, quatPolyWirtinger_inr_quatHighestWeightPoly, map_zero, mul_zero]
    · simp [quatPolyWirtinger_inr_quatHighestWeightPoly]
  simp [hz]

theorem quatHighestWeightPoly_mem_harmonicQuatPolySubmodule {n a b : ℕ} (hn : 2 ≤ n) (hba : b ≤ a) :
    quatHighestWeightPoly n a b ∈ harmonicQuatPolySubmodule n (a + b) :=
  mem_harmonicQuatPolySubmodule_iff.mpr
    ⟨isHomogeneous_quatHighestWeightPoly (Or.inl ⟨hn, hba⟩),
      quatPolyLaplacian_quatHighestWeightPoly n a b⟩

private noncomputable def hwSamplePt (n : ℕ) (c : ℝ) : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] :=
  WithLp.toLp 2 fun k : Fin n ↦
    if k.val = 0 then (c : ℍ[ℝ]) else if k.val = 1 then ⟨0, 0, c, 0⟩ else 0

private lemma quatPolyEval_hwSamplePt {n a b : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    quatPolyEval (quatHighestWeightPoly n a b) (hwSamplePt n c) =
      (c : ℂ) ^ (a - b) * (-((c : ℂ) * c)) ^ b := by
  have hn0 : 0 < n := by omega
  have h1m : (1 % n : ℕ) = 1 := Nat.mod_eq_of_lt hn
  rw [quatHighestWeightPoly_pos hn0, quatPolyEval_def]
  have hx00 : quatComplexCoord n (hwSamplePt n c) (Sum.inl ⟨0, hn0⟩, 0) = (c : ℂ) := by
    simp [hwSamplePt, Complex.ext_iff]
  have hx01 : quatComplexCoord n (hwSamplePt n c) (Sum.inl ⟨0, hn0⟩, 1) = 0 := by
    simp [hwSamplePt, Complex.ext_iff]
  have hx10 : quatComplexCoord n (hwSamplePt n c) (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn0⟩, 0) = 0 := by
    simp [hwSamplePt, h1m, Complex.ext_iff]
  have hx11 : quatComplexCoord n (hwSamplePt n c) (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn0⟩, 1) =
      -(c : ℂ) := by
    simp [hwSamplePt, h1m, Complex.ext_iff]
  simp [map_mul, map_pow, map_sub, hx00, hx01, hx10, hx11]

/-- Nonvanishing of $p_{a,b}$ for $n \ge 2$, witnessed at $q_0 = (1, \mathbf{j}, 0, \dots)$. -/
theorem quatHighestWeightPoly_ne_zero {n a b : ℕ} (hn : 2 ≤ n) :
    quatHighestWeightPoly n a b ≠ 0 := by
  have hev := quatPolyEval_hwSamplePt (a := a) (b := b) hn 1
  intro h0; rw [h0, quatPolyEval_zero] at hev
  exact mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (by norm_num)) hev.symm

/-- Nonvanishing of $p_{a,b}$ on the unit sphere $S^{4n-1}$ for $n \ge 2$. -/
theorem quatHighestWeightPoly_ne_zero_sphere {n a b : ℕ} (hn : 2 ≤ n) :
    ∃ q ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatPolyEval (quatHighestWeightPoly n a b) q ≠ 0 := by
  have hn0 : 0 < n := by omega
  let c : ℝ := (Real.sqrt 2)⁻¹
  refine ⟨hwSamplePt n c, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
  · have hsq : ‖hwSamplePt n c‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have h01 : (⟨0, hn0⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn0⟩ : Fin n)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
        Finset.sum_eq_zero fun x hx ↦ by
          have hx0 : x.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
            (Fin.ext h)
          have hx1 : x.val ≠ 1 := fun h ↦ Finset.ne_of_mem_erase hx (Fin.ext h)
          simp [hwSamplePt, hx0, hx1], add_zero, sq, sq,
        ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self]
      simp [hwSamplePt, Quaternion.normSq_def', ← two_mul, c]
    nlinarith [norm_nonneg (hwSamplePt n c)]
  · rw [quatPolyEval_hwSamplePt hn c]
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity [c])
    exact mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero hc0 hc0)))

private lemma spnBasisX_deriv_X {n : ℕ} (i j k : Fin n) (A' : Fin 2) :
    quatPolyLieLeftDerivation (spnBasisX n i j) (MvPolynomial.X (Sum.inl k, A')) =
      if k = j then MvPolynomial.X (Sum.inl i, A') else 0 := by
  rw [quatPolyLieLeftDerivation_apply, quatPolyLieLeft_spnBasisX]
  rcases fin2_eq A' with rfl | rfl <;> simp [eq_comm]

/-- Raising generators $X_{i,j}$ ($i < j$) annihilate $p_{a,b}$. -/
theorem quatPolyLieLeft_spnBasisX_quatHighestWeightPoly {n a b : ℕ} {i j : Fin n} (hij : i < j) :
    quatPolyLieLeft (spnBasisX n i j) (quatHighestWeightPoly n a b) = 0 := by
  by_cases hn : 0 < n
  · rw [← quatPolyLieLeftDerivation_apply, quatHighestWeightPoly_pos hn]
    have hj0 : j ≠ ⟨0, hn⟩ := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij)
    have h0d (A' : Fin 2) : quatPolyLieLeftDerivation (spnBasisX n i j)
        (MvPolynomial.X (Sum.inl ⟨0, hn⟩, A')) = 0 := by
      rw [spnBasisX_deriv_X, ite_eq_right]; exact fun h ↦ hj0 h.symm
    have hdet : quatPolyLieLeftDerivation (spnBasisX n i j)
        (MvPolynomial.X (Sum.inl ⟨0, hn⟩, 0) *
          MvPolynomial.X (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn⟩, 1) -
          MvPolynomial.X (Sum.inl ⟨0, hn⟩, 1) *
          MvPolynomial.X (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn⟩, 0)) = 0 := by
      simp only [map_sub, Derivation.leibniz, h0d, smul_zero, add_zero, spnBasisX_deriv_X]
      split_ifs with h1j
      · have h2 : 2 ≤ n := by
          by_contra hlt; have : n = 1 := by omega
          subst this; exact absurd hij (not_lt_of_ge (by omega : j ≤ i))
        have hj1 : j.val = 1 := by
          have := (congrArg Fin.val h1j).symm; dsimp at this; rwa [Nat.mod_eq_of_lt h2] at this
        have hi0 : i = ⟨0, hn⟩ := Fin.ext (by
          have hijv : i.val < j.val := hij
          change j.val = 1 at hj1; dsimp; omega)
        rw [hi0]; simp only [smul_eq_mul]; ring
      · simp
    simp only [Derivation.leibniz, Derivation.leibniz_pow, h0d 0, hdet, smul_zero, add_zero]
  · simp [quatPolyLieLeft_spnBasisX, quatHighestWeightPoly_def, hn]

/-- Raising generators $Y_{i,j}$ ($i < j$) annihilate $p_{a,b}$. -/
theorem quatPolyLieLeft_spnBasisY_quatHighestWeightPoly {n a b : ℕ} (i j : Fin n) :
    quatPolyLieLeft (spnBasisY n i j) (quatHighestWeightPoly n a b) = 0 := by
  simp [quatPolyLieLeft_spnBasisY, quatPolyWirtinger_inr_quatHighestWeightPoly]

/-- Long root generators $U_i$ annihilate $p_{a,b}$. -/
theorem quatPolyLieLeft_spnBasisU_quatHighestWeightPoly {n a b : ℕ} (i : Fin n) :
    quatPolyLieLeft (spnBasisU n i) (quatHighestWeightPoly n a b) = 0 := by
  simp [quatPolyLieLeft_spnBasisU, quatPolyWirtinger_inr_quatHighestWeightPoly]

/-- Right raising generator $U$ annihilates $p_{a,b}$. -/
theorem quatPolyLieRight_sl2BasisU_quatHighestWeightPoly (n a b : ℕ) :
    quatPolyLieRight sl2BasisU (quatHighestWeightPoly n a b) = 0 := by
  by_cases hn : 0 < n
  · rw [← quatPolyLieRightDerivation_apply]
    have hX (k : Fin n) (A' : Fin 2) :
        quatPolyLieRightDerivation (n := n) sl2BasisU (MvPolynomial.X (Sum.inl k, A')) =
          if A' = 1 then MvPolynomial.X (Sum.inl k, 0) else 0 := by
      rw [quatPolyLieRightDerivation_apply, quatPolyLieRight_sl2BasisU]
      simp [ite_and_zero_poly, eq_comm]
    simp only [quatHighestWeightPoly_pos hn, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      hX, ↓reduceIte, zero_ne_one, smul_eq_mul]; ring
  · simp [quatHighestWeightPoly_def, hn, quatPolyLieRight_sl2BasisU]

private lemma deriv_hw_weight {n a b : ℕ} (hn : 0 < n)
    (D : Derivation ℂ (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
      (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)) {cx cd : ℕ}
    (hx : D (MvPolynomial.X (Sum.inl ⟨0, hn⟩, (0 : Fin 2))) =
      (cx : ℂ) • MvPolynomial.X (Sum.inl ⟨0, hn⟩, 0))
    (hd : D (MvPolynomial.X (Sum.inl ⟨0, hn⟩, 0) *
        MvPolynomial.X (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn⟩, 1) -
        MvPolynomial.X (Sum.inl ⟨0, hn⟩, 1) *
        MvPolynomial.X (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn⟩, 0)) =
      (cd : ℂ) • (MvPolynomial.X (Sum.inl ⟨0, hn⟩, 0) *
        MvPolynomial.X (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn⟩, 1) -
        MvPolynomial.X (Sum.inl ⟨0, hn⟩, 1) *
        MvPolynomial.X (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn⟩, 0))) :
    D (quatHighestWeightPoly n a b) =
      ((cx * (a - b) + cd * b : ℕ) : ℂ) • quatHighestWeightPoly n a b := by
  set x00 := (MvPolynomial.X (Sum.inl (⟨0, hn⟩ : Fin n), (0 : Fin 2)) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
  set detP := x00 * MvPolynomial.X (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn⟩, 1) -
    MvPolynomial.X (Sum.inl ⟨0, hn⟩, 1) * MvPolynomial.X (Sum.inl ⟨1 % n, Nat.mod_lt 1 hn⟩, 0)
  rw [quatHighestWeightPoly_pos hn, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.leibniz_pow, hx, hd]
  have hterm (k c : ℕ) (u v : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
      u • (k • v ^ (k - 1) • ((c : ℂ) • v)) = ((c * k : ℕ) : ℂ) • (u * v ^ k) := by
    have hpow : v * ((k : ℕ) • v ^ (k - 1)) = (k : ℕ) • v ^ k := by
      rcases k with _ | k <;> [simp; rw [Nat.succ_sub_one, nsmul_eq_mul, nsmul_eq_mul,
        mul_left_comm, ← pow_succ']]
    simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
    rw [show u * (↑k * (v ^ (k - 1) * (MvPolynomial.C (c : ℂ) * v))) =
        MvPolynomial.C (c : ℂ) * (u * (v * (↑k * v ^ (k - 1)))) by ring,
      ← nsmul_eq_mul, hpow, nsmul_eq_mul, Nat.cast_mul, map_mul, ← MvPolynomial.C_eq_natCast]; ring
  rw [hterm b cd _ detP, hterm (a - b) cx _ x00, mul_comm (detP ^ b), ← add_smul,
    add_comm ((cd * b : ℕ) : ℂ), ← Nat.cast_add]

private def quatPolyEulerDeriv {n : ℕ} (A' : Fin 2) :
    Derivation ℂ (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
      (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) where
  toFun := quatPolyEuler A'
  map_add' P Q := by simp [quatPolyEuler_def, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c P := by simp [quatPolyEuler_smul_poly]
  map_one_eq_zero' := by simp [quatPolyEuler_def]
  leibniz' P Q := by
    change quatPolyEuler A' (P * Q) = P • quatPolyEuler A' Q + Q • quatPolyEuler A' P
    simp only [quatPolyEuler_def, quatPolyWirtinger_mul, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma euler_deriv_X {n : ℕ} (A' : Fin 2) (v : (Fin n ⊕ Fin n) × Fin 2) :
    quatPolyEulerDeriv (n := n) A' (MvPolynomial.X v) =
      if v.2 = A' then MvPolynomial.X v else 0 := by
  change quatPolyEuler A' (MvPolynomial.X v) = _; rcases v with ⟨A₀, B₀⟩
  simp only [quatPolyEuler_def, quatPolyWirtinger_X, mul_ite, mul_one, mul_zero, ite_and_zero_poly]
  rw [Finset.sum_eq_single A₀ (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : B₀ = A' <;> simp [h, Ne.symm]

/-- $R^{0'} p_{a,b} = a \cdot p_{a,b}$ for $n \ge 2, b \le a$ (or $n \ge 1, b = 0$). -/
theorem quatPolyEuler_zero_quatHighestWeightPoly {n a b : ℕ}
    (h : (2 ≤ n ∧ b ≤ a) ∨ (0 < n ∧ b = 0)) :
    quatPolyEuler 0 (quatHighestWeightPoly n a b) = (a : ℂ) • quatHighestWeightPoly n a b := by
  have hn : 0 < n := by rcases h with ⟨h2, _⟩ | ⟨hn, _⟩ <;> omega
  have hd := deriv_hw_weight (a := a) (b := b) hn (quatPolyEulerDeriv 0) (cx := 1) (cd := 1)
    (by simp [euler_deriv_X]) (by simp [map_sub, Derivation.leibniz, euler_deriv_X]; ring)
  change quatPolyEuler 0 (quatHighestWeightPoly n a b) = _ at hd
  rw [hd]; congr 2; rcases h with ⟨_, hba⟩ | ⟨_, rfl⟩ <;> omega

/-- $R^{1'} p_{a,b} = b \cdot p_{a,b}$ for $n \ge 2$ (or $n \ge 1, b = 0$). -/
theorem quatPolyEuler_one_quatHighestWeightPoly {n a b : ℕ} (h : 2 ≤ n ∨ (0 < n ∧ b = 0)) :
    quatPolyEuler 1 (quatHighestWeightPoly n a b) = (b : ℂ) • quatHighestWeightPoly n a b := by
  have hn : 0 < n := by rcases h with h2 | ⟨hn, _⟩ <;> omega
  have hd := deriv_hw_weight (a := a) (b := b) hn (quatPolyEulerDeriv 1) (cx := 0) (cd := 1)
    (by simp [euler_deriv_X]) (by simp [map_sub, Derivation.leibniz, euler_deriv_X]; ring)
  change quatPolyEuler 1 (quatHighestWeightPoly n a b) = _ at hd
  rcases h with _ | ⟨_, rfl⟩ <;> simpa using hd

/-- $\pi_{\mathrm{poly}}(H') p_{a,b} = (a - b) p_{a,b}$. -/
theorem quatPolyLieRight_sl2BasisH_quatHighestWeightPoly {n a b : ℕ} (hba : b ≤ a)
    (h : 2 ≤ n ∨ (0 < n ∧ b = 0)) :
    quatPolyLieRight sl2BasisH (quatHighestWeightPoly n a b) =
      ((a - b : ℕ) : ℂ) • quatHighestWeightPoly n a b := by
  have h1 : (2 ≤ n ∧ b ≤ a) ∨ (0 < n ∧ b = 0) := h.elim (fun h2 ↦ Or.inl ⟨h2, hba⟩) Or.inr
  rw [quatPolyLieRight_sl2BasisH, quatPolyEuler_zero_quatHighestWeightPoly h1,
    quatPolyEuler_one_quatHighestWeightPoly h, ← sub_smul, ← Nat.cast_sub hba]

theorem quatPolyLieLeft_spnBasisH_of_ge_two_quatHighestWeightPoly {n a b : ℕ} (hn : 2 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) :
    quatPolyLieLeft (spnBasisH n k) (quatHighestWeightPoly n a b) = 0 := by
  have hn0 : 0 < n := by omega
  have hne0 : k ≠ ⟨0, hn0⟩ := fun he ↦ by have h := congrArg Fin.val he; dsimp at h; omega
  have hne1 : k ≠ ⟨1 % n, Nat.mod_lt 1 hn0⟩ := fun he ↦ by
    have h := congrArg Fin.val he; dsimp at h; rw [Nat.mod_eq_of_lt hn] at h; omega
  rw [quatPolyLieLeft_spnBasisH, quatHighestWeightPoly_pos hn0]; simp [hne0, hne1]

private lemma spnBasisH_deriv_X {n : ℕ} (i : Fin n) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatPolyLieLeftDerivation (spnBasisH n i) (MvPolynomial.X (A, A')) =
      if A = Sum.inl i then MvPolynomial.X (A, A')
      else if A = Sum.inr i then -MvPolynomial.X (A, A') else 0 := by
  rw [quatPolyLieLeftDerivation_apply, quatPolyLieLeft_spnBasisH]
  rcases A with k | k <;> by_cases hk : k = i <;> rcases fin2_eq A' with rfl | rfl <;>
    simp [hk, Ne.symm]

theorem quatPolyLieLeft_spnBasisH_zero_quatHighestWeightPoly {n a b : ℕ}
    (h : (2 ≤ n ∧ b ≤ a) ∨ (0 < n ∧ b = 0)) :
    let hn : 0 < n := by rcases h with ⟨h2, _⟩ | ⟨hn, _⟩ <;> omega
    quatPolyLieLeft (spnBasisH n ⟨0, hn⟩) (quatHighestWeightPoly n a b) =
      (a : ℂ) • quatHighestWeightPoly n a b := by
  intro hn; rw [← quatPolyLieLeftDerivation_apply]
  rcases h with ⟨h2, hba⟩ | ⟨_, rfl⟩
  · have h01 : (⟨1 % n, Nat.mod_lt 1 hn⟩ : Fin n) ≠ ⟨0, hn⟩ := by
      simp [Fin.ext_iff, Nat.mod_eq_of_lt h2]
    have hd := deriv_hw_weight (a := a) (b := b) hn
      (quatPolyLieLeftDerivation (spnBasisH n ⟨0, hn⟩)) (cx := 1) (cd := 1)
      (by rw [spnBasisH_deriv_X]; simp)
      (by simp only [map_sub, Derivation.leibniz, spnBasisH_deriv_X, ↓reduceIte, Sum.inl.injEq,
          h01, reduceCtorEq, smul_eq_mul, mul_zero, zero_add, Nat.cast_one, one_smul]; ring)
    rw [hd]; congr 2; omega
  · have h0 : quatHighestWeightPoly n a 0 =
        MvPolynomial.X (Sum.inl (⟨0, hn⟩ : Fin n), (0 : Fin 2)) ^ a := by
      simp [quatHighestWeightPoly_pos hn]
    rw [h0]; rcases a with _ | a
    · simp
    · rw [Derivation.leibniz_pow, spnBasisH_deriv_X]
      simp only [↓reduceIte, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul,
        MvPolynomial.smul_eq_C_mul, map_add, map_natCast, map_one, Nat.add_sub_cancel]
      rw [mul_comm (MvPolynomial.X (Sum.inl (⟨0, hn⟩ : Fin n), (0 : Fin 2)) ^ a), ← pow_succ']

theorem quatPolyLieLeft_spnBasisH_one_quatHighestWeightPoly {n a b : ℕ} (hn : 2 ≤ n) :
    quatPolyLieLeft (spnBasisH n ⟨1, hn⟩) (quatHighestWeightPoly n a b) =
      (b : ℂ) • quatHighestWeightPoly n a b := by
  have hn0 : 0 < n := by omega
  have h1m : (⟨1 % n, Nat.mod_lt 1 hn0⟩ : Fin n) = ⟨1, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
  have h01 : (⟨0, hn0⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
  rw [← quatPolyLieLeftDerivation_apply]
  have hd := deriv_hw_weight (a := a) (b := b) hn0
    (quatPolyLieLeftDerivation (spnBasisH n ⟨1, hn⟩)) (cx := 0) (cd := 1)
    (by rw [spnBasisH_deriv_X]; simp [h01])
    (by simp only [map_sub, Derivation.leibniz, spnBasisH_deriv_X, h1m, ↓reduceIte, Sum.inl.injEq,
        h01, reduceCtorEq, smul_eq_mul, mul_zero, add_zero, Nat.cast_one, one_smul])
  simpa using hd

private lemma quatPolySympD_quatHighestWeightPoly {n a b : ℕ} (h : 2 ≤ n ∨ (0 < n ∧ b = 0)) :
    quatPolySympD (quatHighestWeightPoly n a b) = -(b : ℂ) • quatHighestWeightPoly n a b := by
  have h1 := quatPolyLieRight_sl2BasisUNeg_sl2BasisU (quatHighestWeightPoly n a b)
  rw [quatPolyLieRight_sl2BasisU_quatHighestWeightPoly, ← quatPolyLieRightDerivation_apply,
    map_zero, quatPolyEuler_one_quatHighestWeightPoly h] at h1
  rw [eq_neg_of_add_eq_zero_right h1.symm, neg_smul]

/-- $\mathrm{Sp}(1)$ Casimir eigenvalue on $p_{a,b}$:
$\Delta_{\mathrm{poly}}^R p_{a,b} = \bigl((a-b)^2 + 2(a-b)\bigr) p_{a,b}$. -/
theorem quatPolyCasimirRight_quatHighestWeightPoly {n a b : ℕ} (hba : b ≤ a)
    (h : 2 ≤ n ∨ (0 < n ∧ b = 0)) :
    quatPolyCasimirRight (quatHighestWeightPoly n a b) =
      ((((a - b) ^ 2 + 2 * (a - b) : ℕ) : ℂ)) • quatHighestWeightPoly n a b := by
  have h1 : (2 ≤ n ∧ b ≤ a) ∨ (0 < n ∧ b = 0) := h.elim (fun h2 ↦ Or.inl ⟨h2, hba⟩) Or.inr
  have hE0 := quatPolyEuler_zero_quatHighestWeightPoly (n := n) (a := a) (b := b) h1
  have hE1 := quatPolyEuler_one_quatHighestWeightPoly (n := n) (a := a) (b := b) h
  have hD := quatPolySympD_quatHighestWeightPoly (n := n) (a := a) (b := b) h
  rw [quatPolyCasimirRight_eq_poly, hD, hE0, hE1, quatPolyEuler_smul_poly, quatPolyEuler_smul_poly,
    quatPolyEuler_smul_poly, quatPolyEuler_smul_poly, hE0, hE1,
    show (4 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 4 from
      (map_ofNat MvPolynomial.C 4).symm,
    show (2 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 2 from
      (map_ofNat MvPolynomial.C 2).symm,
    ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul]
  simp only [smul_smul, ← add_smul, ← sub_smul]
  congr 1; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hba]
  ring

/-- $\mathrm{Sp}(n)$ Casimir eigenvalue on $p_{a,b}$:
$\Delta_{\mathrm{poly}}^L p_{a,b} = \bigl(a^2 + b^2 + 2na + 2(n-1)b\bigr) p_{a,b}$. -/
theorem quatPolyCasimirLeft_quatHighestWeightPoly {n a b : ℕ} (hn : 2 ≤ n) (hba : b ≤ a) :
    quatPolyCasimirLeft (quatHighestWeightPoly n a b) =
      (((a ^ 2 + b ^ 2 + 2 * n * a + 2 * (n - 1) * b : ℕ) : ℂ)) •
        quatHighestWeightPoly n a b := by
  have hE0 := quatPolyEuler_zero_quatHighestWeightPoly (n := n) (a := a) (b := b) (Or.inl ⟨hn, hba⟩)
  have hE1 := quatPolyEuler_one_quatHighestWeightPoly (n := n) (a := a) (b := b) (Or.inl hn)
  have hD := quatPolySympD_quatHighestWeightPoly (n := n) (a := a) (b := b) (Or.inl hn)
  rw [quatPolyCasimirLeft_eq_poly, quatPolyLaplacian_quatHighestWeightPoly, mul_zero, neg_zero,
    zero_add, hD, hE0, hE1, quatPolyEuler_smul_poly, quatPolyEuler_smul_poly, hE0, hE1,
    show (2 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 2 from
      (map_ofNat MvPolynomial.C 2).symm,
    ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul]
  simp only [smul_smul, ← add_smul]
  congr 1
  have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hn1]; ring

private lemma quatPolyWirtinger_eq_zero_iff_support {n : ℕ} (A : Fin n ⊕ Fin n) (A' : Fin 2)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyWirtinger A A' P = 0 ↔ ∀ m ∈ P.support, m (A, A') = 0 := by
  constructor
  · intro h m hm; by_contra hnz
    have hm' : m = (m - Finsupp.single (A, A') 1) + Finsupp.single (A, A') 1 :=
      (Finsupp.sub_add_single_one_cancel hnz).symm
    have hc := congrArg (fun Q ↦ Q.coeff (m - Finsupp.single (A, A') 1)) h
    rw [quatPolyWirtinger_def, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
    change _ = 0 at hc; rw [← hm', mul_eq_zero] at hc
    rcases hc with h0 | h0
    · exact MvPolynomial.mem_support_iff.mp hm h0
    · norm_cast at h0
  · intro h; ext m
    rw [quatPolyWirtinger_def, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    change _ = 0; rw [mul_eq_zero]; left; by_contra hm
    have := h _ (MvPolynomial.mem_support_iff.mpr hm); simp at this

private lemma dvd_of_X_mul_eq_X_mul {σ : Type*} {u v : σ} (huv : u ≠ v)
    {A B : MvPolynomial σ ℂ} (h : MvPolynomial.X u * A = MvPolynomial.X v * B) :
    MvPolynomial.X v ∣ A :=
  (MvPolynomial.prime_X.dvd_or_dvd ⟨B, h⟩).resolve_left fun hX ↦
    huv (MvPolynomial.X_dvd_X.mp hX).symm

private lemma eq_neg_X_mul_and_X_mul_of_sum_eq_zero {n : ℕ} {u v : (Fin n ⊕ Fin n) × Fin 2}
    (huv : u ≠ v) {A B : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ}
    (h : MvPolynomial.X u * A + MvPolynomial.X v * B = 0) :
    ∃ R, A = -MvPolynomial.X v * R ∧ B = MvPolynomial.X u * R := by
  have heq : MvPolynomial.X u * A = MvPolynomial.X v * (-B) := by linear_combination h
  obtain ⟨S, hS⟩ := dvd_of_X_mul_eq_X_mul huv heq
  refine ⟨-S, by rw [hS]; ring, ?_⟩
  have h1 : MvPolynomial.X v * (MvPolynomial.X u * S) = MvPolynomial.X v * (-B) := by
    linear_combination heq - congrArg (MvPolynomial.X u * ·) hS
  have h2 := mul_left_cancel₀ (MvPolynomial.X_ne_zero v) h1
  rw [mul_neg, h2, neg_neg]

private lemma det_inl_ne_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    MvPolynomial.X (Sum.inl i, (0 : Fin 2)) * MvPolynomial.X (Sum.inl j, 1) -
      MvPolynomial.X (Sum.inl i, 1) * MvPolynomial.X (Sum.inl j, 0) ≠
      (0 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) := by
  intro hd
  have hev := congrArg (MvPolynomial.eval fun v ↦
    if v = (Sum.inl i, 0) ∨ v = (Sum.inl j, 1) then (1 : ℂ) else 0) hd
  simp [hij] at hev

private lemma X_mul_quatPolyWirtinger_coeff {n : ℕ} (A : Fin n ⊕ Fin n) (A' : Fin 2)
    (Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (m : ((Fin n ⊕ Fin n) × Fin 2) →₀ ℕ) :
    (MvPolynomial.X (A, A') * quatPolyWirtinger A A' Q).coeff m =
      (m (A, A') : ℂ) * Q.coeff m := by
  have hxm : MvPolynomial.X (A, A') * quatPolyWirtinger A A' Q =
      ∑ s ∈ Q.support, (s (A, A') : ℂ) • MvPolynomial.monomial s (Q.coeff s) := by
    conv_lhs => rw [Q.as_sum, quatPolyWirtinger_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.X_mul_pderiv_monomial, Nat.cast_smul_eq_nsmul]
  rw [hxm, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]

private lemma quatPolyWirtinger_of_annihilated_X_Y_U {n : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hΔ : quatPolyLaplacian P = 0)
    (hX : ∀ i j : Fin n, i < j → quatPolyLieLeft (spnBasisX n i j) P = 0)
    (hY : ∀ i j : Fin n, i < j → quatPolyLieLeft (spnBasisY n i j) P = 0)
    (hU : ∀ i : Fin n, quatPolyLieLeft (spnBasisU n i) P = 0) :
    (∀ (k : Fin n) (A' : Fin 2), quatPolyWirtinger (Sum.inr k) A' P = 0) ∧
    (∀ (k : Fin n), 2 ≤ k.val → ∀ (A' : Fin 2),
      quatPolyWirtinger (Sum.inl k) A' P = 0) := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hUk (k : Fin n) : ∃ R, quatPolyWirtinger (Sum.inr k) 0 P =
      -MvPolynomial.X (Sum.inl k, 1) * R ∧
      quatPolyWirtinger (Sum.inr k) 1 P = MvPolynomial.X (Sum.inl k, 0) * R := by
    have h0 := hU k; rw [quatPolyLieLeft_spnBasisU, Fin.sum_univ_two] at h0
    exact eq_neg_X_mul_and_X_mul_of_sum_eq_zero (by simp) h0
  choose R hR0 hR1 using hUk
  have hReq (k : Fin n) : R k = R ⟨0, hn0⟩ := by
    have hRij (i j : Fin n) (hij : i < j) : R i = R j := by
      have hy := hY i j hij
      rw [quatPolyLieLeft_spnBasisY, Fin.sum_univ_two, hR0 i, hR1 i, hR0 j, hR1 j] at hy
      have hfac : (MvPolynomial.X (Sum.inl i, 0) * MvPolynomial.X (Sum.inl j, 1) -
          MvPolynomial.X (Sum.inl i, 1) * MvPolynomial.X (Sum.inl j, 0)) * (R i - R j) = 0 := by
        linear_combination hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (det_inl_ne_zero i j (ne_of_lt hij)))
    rcases eq_or_ne k ⟨0, hn0⟩ with rfl | hk0
    · rfl
    · exact (hRij ⟨0, hn0⟩ k (Fin.pos_iff_ne_zero.mpr hk0)).symm
  set R₀ := R ⟨0, hn0⟩
  have hR₀_zero : R₀ = 0 := by
    have hsum : quatPolyLaplacian P = 4 * ((2 * n : ℂ) • R₀ + ∑ i : Fin n, ∑ A' : Fin 2,
        MvPolynomial.X (Sum.inl i, A') * quatPolyWirtinger (Sum.inl i) A' R₀) := by
      rw [quatPolyLaplacian_def]; congr 1
      have hsplit : (∑ A, ∑ B, MvPolynomial.C (quatSympJ (Fin n) A B) *
          quatPolyWirtinger A 0 (quatPolyWirtinger B 1 P)) = ∑ i : Fin n,
          (quatPolyWirtinger (Sum.inl i) 0 (quatPolyWirtinger (Sum.inr i) 1 P) -
            quatPolyWirtinger (Sum.inr i) 0 (quatPolyWirtinger (Sum.inl i) 1 P)) := by
        simp only [Fintype.sum_sum_type, quatSympJ_apply_inl_inl, quatSympJ_apply_inl_inr,
          quatSympJ_apply_inr_inl, quatSympJ_apply_inr_inr, map_zero, zero_mul,
          Finset.sum_const_zero, zero_add, add_zero, apply_ite MvPolynomial.C, map_one, map_neg,
          ite_mul, one_mul, neg_one_mul, Fintype.sum_ite_eq]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hterm (i : Fin n) : quatPolyWirtinger (Sum.inl i) 0 (quatPolyWirtinger (Sum.inr i) 1 P) -
          quatPolyWirtinger (Sum.inr i) 0 (quatPolyWirtinger (Sum.inl i) 1 P) = 2 • R₀ +
          ∑ A' : Fin 2, MvPolynomial.X (Sum.inl i, A') * quatPolyWirtinger (Sum.inl i) A' R₀ := by
        rw [quatPolyWirtinger_comm (Sum.inr i) (Sum.inl i) 0 1 P, hR1 i, hR0 i, hReq i,
          quatPolyWirtinger_mul, quatPolyWirtinger_X, quatPolyWirtinger_mul, map_neg,
          quatPolyWirtinger_X, Fin.sum_univ_two]
        simp; ring
      rw [hsplit]; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      push_cast; rw [mul_comm (n : ℂ) 2]
    rw [hsum] at hΔ
    have h4 : (2 * n : ℂ) • R₀ + ∑ i : Fin n, ∑ A' : Fin 2,
        MvPolynomial.X (Sum.inl i, A') * quatPolyWirtinger (Sum.inl i) A' R₀ = 0 :=
      (mul_eq_zero.mp hΔ).resolve_left (by norm_num)
    by_contra hne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
    have hc := congrArg (fun Q ↦ Q.coeff m) h4
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_sum, X_mul_quatPolyWirtinger_coeff, AddMonoidAlgebra.coeff_zero] at hc
    change _ = 0 at hc; simp only [← Finset.sum_mul, ← add_mul, mul_eq_zero] at hc
    rcases hc with hsum0 | h0
    · norm_cast at hsum0; omega
    · exact MvPolynomial.mem_support_iff.mp hm h0
  have hinr (k : Fin n) (A' : Fin 2) : quatPolyWirtinger (Sum.inr k) A' P = 0 := by
    rcases fin2_eq A' with rfl | rfl <;> simp [hR0 k, hR1 k, hReq k, hR₀_zero]
  refine ⟨hinr, fun k hk A' ↦ ?_⟩
  have hX_inl (i : Fin n) (hik : i < k) : ∃ T,
      quatPolyWirtinger (Sum.inl k) 0 P = -MvPolynomial.X (Sum.inl i, 1) * T ∧
      quatPolyWirtinger (Sum.inl k) 1 P = MvPolynomial.X (Sum.inl i, 0) * T := by
    have hx := hX i k hik
    simp only [quatPolyLieLeft_spnBasisX, hinr, mul_zero, sub_zero, Fin.sum_univ_two] at hx
    exact eq_neg_X_mul_and_X_mul_of_sum_eq_zero (by simp) hx
  obtain ⟨T₀, hT00, hT01⟩ := hX_inl ⟨0, hn0⟩ (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨T₁, hT10, hT11⟩ := hX_inl ⟨1, hn⟩ (Fin.mk_lt_mk.mpr (by omega))
  have heq1 : MvPolynomial.X (Sum.inl (⟨0, hn0⟩ : Fin n), (0 : Fin 2)) * T₀ =
      MvPolynomial.X (Sum.inl (⟨1, hn⟩ : Fin n), 0) * T₁ := hT01.symm.trans hT11
  obtain ⟨S, hS⟩ := dvd_of_X_mul_eq_X_mul (by simp [Fin.ext_iff]) heq1
  have hT1eq : T₁ = MvPolynomial.X (Sum.inl ⟨0, hn0⟩, 0) * S :=
    (mul_left_cancel₀ (MvPolynomial.X_ne_zero (Sum.inl ⟨1, hn⟩, (0 : Fin 2)))
      (by linear_combination heq1 - congrArg (MvPolynomial.X (Sum.inl ⟨0, hn0⟩, 0) * ·) hS)).symm
  have h01eq : (MvPolynomial.X (Sum.inl (⟨0, hn0⟩ : Fin n), 0) *
      MvPolynomial.X (Sum.inl ⟨1, hn⟩, 1) -
      MvPolynomial.X (Sum.inl (⟨0, hn0⟩ : Fin n), 1) * MvPolynomial.X (Sum.inl ⟨1, hn⟩, 0)) *
      S = 0 := by
    have heq0 : -MvPolynomial.X (Sum.inl (⟨0, hn0⟩ : Fin n), 1) * T₀ =
        -MvPolynomial.X (Sum.inl (⟨1, hn⟩ : Fin n), 1) * T₁ := hT00.symm.trans hT10
    rw [hS, hT1eq] at heq0; linear_combination heq0
  have hS0 : S = 0 :=
    (mul_eq_zero.mp h01eq).resolve_left (det_inl_ne_zero ⟨0, hn0⟩ ⟨1, hn⟩ (by simp [Fin.ext_iff]))
  have hT00' : T₀ = 0 := by rw [hS, hS0, mul_zero]
  rcases fin2_eq A' with rfl | rfl <;> simp [hT00, hT01, hT00']

/-- Algebraic highest weight classification for `n ≥ 2`: every harmonic polynomial annihilated by
all positive root generators $X_{i,j}$ ($i < j$), $Y_{i,j}$ ($i < j$), $U_i$, and $U$, and having
$\mathfrak{sp}(n)$-Cartan weights $(a, b, 0, \dots, 0)$ with $a, b \in \mathbb{N}$, satisfies
$b \le a$ when $P \ne 0$ and is a scalar multiple of `quatHighestWeightPoly n a b`. -/
theorem eq_smul_quatHighestWeightPoly_of_annihilated {n a b : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ}
    (hΔ : quatPolyLaplacian P = 0)
    (hX : ∀ i j : Fin n, i < j → quatPolyLieLeft (spnBasisX n i j) P = 0)
    (hY : ∀ i j : Fin n, i < j → quatPolyLieLeft (spnBasisY n i j) P = 0)
    (hU : ∀ i : Fin n, quatPolyLieLeft (spnBasisU n i) P = 0)
    (hUr : quatPolyLieRight sl2BasisU P = 0)
    (hH0 : quatPolyLieLeft (spnBasisH n ⟨0, by omega⟩) P = (a : ℂ) • P)
    (hH1 : quatPolyLieLeft (spnBasisH n ⟨1, hn⟩) P = (b : ℂ) • P) :
    (P ≠ 0 → b ≤ a) ∧ ∃ c : ℂ, P = c • quatHighestWeightPoly n a b := by
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩; let i₁ : Fin n := ⟨1, hn⟩
  let D : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
    MvPolynomial.X (Sum.inl i₀, 0) * MvPolynomial.X (Sum.inl i₁, 1) -
      MvPolynomial.X (Sum.inl i₀, 1) * MvPolynomial.X (Sum.inl i₁, 0)
  have hDne : D ≠ 0 := det_inl_ne_zero i₀ i₁ (by simp [i₀, i₁, Fin.ext_iff])
  have hD_simp : quatHighestWeightPoly n 1 1 = D := by
    simp [quatHighestWeightPoly_pos hn0, Nat.mod_eq_of_lt hn, i₀, i₁, D]
  suffices key : ∀ b a : ℕ, ∀ Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ,
      quatPolyLaplacian Q = 0 →
      (∀ i j : Fin n, i < j → quatPolyLieLeft (spnBasisX n i j) Q = 0) →
      (∀ i j : Fin n, i < j → quatPolyLieLeft (spnBasisY n i j) Q = 0) →
      (∀ i : Fin n, quatPolyLieLeft (spnBasisU n i) Q = 0) →
      quatPolyLieRight sl2BasisU Q = 0 →
      quatPolyLieLeft (spnBasisH n i₀) Q = (a : ℂ) • Q →
      quatPolyLieLeft (spnBasisH n i₁) Q = (b : ℂ) • Q →
      (Q ≠ 0 → b ≤ a) ∧ ∃ c : ℂ, Q = c • quatHighestWeightPoly n a b from
    key b a P hΔ hX hY hU hUr hH0 hH1
  intro b; induction b with
  | zero =>
    intro a Q hQΔ hQX hQY hQU hQUr hQH0 hQH1
    obtain ⟨hinr, hge2⟩ := quatPolyWirtinger_of_annihilated_X_Y_U hn hQΔ hQX hQY hQU
    have hH1_zero : MvPolynomial.X (Sum.inl i₁, 0) * quatPolyWirtinger (Sum.inl i₁) 0 Q +
        MvPolynomial.X (Sum.inl i₁, 1) * quatPolyWirtinger (Sum.inl i₁) 1 Q = 0 := by
      simpa [quatPolyLieLeft_spnBasisH, hinr, Fin.sum_univ_two] using hQH1
    have hX01 : MvPolynomial.X (Sum.inl i₀, 0) * quatPolyWirtinger (Sum.inl i₁) 0 Q +
        MvPolynomial.X (Sum.inl i₀, 1) * quatPolyWirtinger (Sum.inl i₁) 1 Q = 0 := by
      simpa [quatPolyLieLeft_spnBasisX, hinr, Fin.sum_univ_two] using
        hQX i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨R, hR0, hR1⟩ := eq_neg_X_mul_and_X_mul_of_sum_eq_zero (by simp) hX01
    have hRzero : R = 0 := (mul_eq_zero.mp (show D * R = 0 by
      rw [hR0, hR1] at hH1_zero; linear_combination hH1_zero)).resolve_left hDne
    have h1_0 : quatPolyWirtinger (Sum.inl i₁) 0 Q = 0 := by rw [hR0, hRzero, mul_zero]
    have h1_1 : quatPolyWirtinger (Sum.inl i₁) 1 Q = 0 := by rw [hR1, hRzero, mul_zero]
    have hUr0 : MvPolynomial.X (Sum.inl i₀, 0) * quatPolyWirtinger (Sum.inl i₀) 1 Q = 0 := by
      rw [quatPolyLieRight_sl2BasisU, Fintype.sum_sum_type] at hQUr
      have hsum0 : ∑ k : Fin n, MvPolynomial.X (Sum.inl k, 0) *
          quatPolyWirtinger (Sum.inl k) 1 Q =
          MvPolynomial.X (Sum.inl i₀, 0) * quatPolyWirtinger (Sum.inl i₀) 1 Q :=
        Finset.sum_eq_single i₀ (fun k _ hk ↦ by
          have hk2 : 2 ≤ k.val ∨ k = i₁ := by
            have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
            rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hne) with hk1 | hk1
            · exact Or.inr (Fin.ext hk1.symm)
            · exact Or.inl hk1
          rcases hk2 with hge | rfl
          · simp [hge2 k hge 1]
          · simp [h1_1])
          (fun h ↦ absurd (Finset.mem_univ _) h)
      simpa [hinr, hsum0] using hQUr
    have h0_1 : quatPolyWirtinger (Sum.inl i₀) 1 Q = 0 :=
      (mul_eq_zero.mp hUr0).resolve_left (MvPolynomial.X_ne_zero _)
    have hsupp (m) (hm : m ∈ Q.support) :
        m = Finsupp.single (Sum.inl i₀, 0) (m (Sum.inl i₀, 0)) := by
      ext ⟨A, A'⟩; rcases A with k | k
      · by_cases hk0 : k = i₀
        · subst hk0; rcases fin2_eq A' with rfl | rfl
          · simp
          · simp [(quatPolyWirtinger_eq_zero_iff_support _ _ Q).mp h0_1 m hm]
        · have hk1 : k = i₁ ∨ 2 ≤ k.val := by
            have hne : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
            rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hne) with hk1 | hk1
            · exact Or.inl (Fin.ext hk1.symm)
            · exact Or.inr hk1
          rcases hk1 with rfl | hk2
          · rcases fin2_eq A' with rfl | rfl <;>
              simp [(quatPolyWirtinger_eq_zero_iff_support _ _ Q).mp h1_0 m hm,
                (quatPolyWirtinger_eq_zero_iff_support _ _ Q).mp h1_1 m hm, hk0]
          · simp [(quatPolyWirtinger_eq_zero_iff_support _ _ Q).mp (hge2 k hk2 A') m hm, hk0]
      · simp [(quatPolyWirtinger_eq_zero_iff_support _ _ Q).mp (hinr k A') m hm]
    have hH0eq : MvPolynomial.X (Sum.inl i₀, 0) * quatPolyWirtinger (Sum.inl i₀) 0 Q =
        (a : ℂ) • Q := by simpa [quatPolyLieLeft_spnBasisH, hinr, h0_1, Fin.sum_univ_two] using hQH0
    have hm_deg (m) (hm : m ∈ Q.support) : m (Sum.inl i₀, 0) = a := by
      have hc := congrArg (fun P ↦ P.coeff m) hH0eq
      rw [X_mul_quatPolyWirtinger_coeff, MvPolynomial.coeff_smul, smul_eq_mul, ← sub_eq_zero,
        ← sub_mul, mul_eq_zero] at hc
      exact_mod_cast (sub_eq_zero.mp (hc.resolve_right (MvPolynomial.mem_support_iff.mp hm)))
    refine ⟨fun _ ↦ Nat.zero_le a, Q.coeff (Finsupp.single (Sum.inl i₀, 0) a), ?_⟩
    rw [show quatHighestWeightPoly n a 0 = MvPolynomial.X (Sum.inl i₀, 0) ^ a from by
        simp [quatHighestWeightPoly_pos hn0, i₀],
      MvPolynomial.smul_eq_C_mul, MvPolynomial.X_pow_eq_monomial]
    ext m; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]; split_ifs with hm
    · subst hm; ring
    · by_contra hnz
      have hms := MvPolynomial.mem_support_iff.mpr fun h0 ↦ hnz (by rw [h0, mul_zero])
      exact hm ((hsupp m hms).trans (by rw [hm_deg m hms])).symm
  | succ b ih =>
    intro a Q hQΔ hQX hQY hQU hQUr hQH0 hQH1
    obtain ⟨hinr, hge2⟩ := quatPolyWirtinger_of_annihilated_X_Y_U hn hQΔ hQX hQY hQU
    have hX01 : MvPolynomial.X (Sum.inl i₀, 0) * quatPolyWirtinger (Sum.inl i₁) 0 Q +
        MvPolynomial.X (Sum.inl i₀, 1) * quatPolyWirtinger (Sum.inl i₁) 1 Q = 0 := by
      simpa [quatPolyLieLeft_spnBasisX, hinr, Fin.sum_univ_two] using
        hQX i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨R, hR0, hR1⟩ := eq_neg_X_mul_and_X_mul_of_sum_eq_zero (by simp) hX01
    have hDQ : D * R = ((b + 1 : ℕ) : ℂ) • Q := by
      have h1 := hQH1; rw [quatPolyLieLeft_spnBasisH, Fin.sum_univ_two, hinr, hinr] at h1
      simp only [mul_zero, sub_zero, hR0, hR1] at h1; linear_combination h1
    have hbnz : ((b + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    set Q' : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ := (((b + 1 : ℕ) : ℂ)⁻¹) • R
    have hQ_eq : Q = D * Q' := by
      have h1 : (((b + 1 : ℕ) : ℂ)⁻¹) • (D * R) = Q := by
        rw [hDQ, smul_smul, inv_mul_cancel₀ hbnz, one_smul]
      simpa [Q', Algebra.smul_def, mul_left_comm] using h1.symm
    have hQ'inr (k : Fin n) (A' : Fin 2) : quatPolyWirtinger (Sum.inr k) A' Q' = 0 := by
      have := hinr k A'; rw [hQ_eq, quatPolyWirtinger_mul] at this
      have hD0 : quatPolyWirtinger (Sum.inr k) A' D = 0 := by simp [D, quatPolyWirtinger_X, map_sub]
      rw [hD0, zero_mul, zero_add] at this; exact (mul_eq_zero.mp this).resolve_left hDne
    have hD_der (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (hM : quatPolyLieLeft M D = 0)
        (hMQ : quatPolyLieLeft M Q = 0) : quatPolyLieLeft M Q' = 0 := by
      have h := hMQ; rw [hQ_eq, ← quatPolyLieLeftDerivation_apply, Derivation.leibniz,
        quatPolyLieLeftDerivation_apply, quatPolyLieLeftDerivation_apply, hM, smul_zero,
        add_zero, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hDne
    have hD_X (i j : Fin n) (hij : i < j) : quatPolyLieLeft (spnBasisX n i j) D = 0 := by
      simpa [hD_simp] using quatPolyLieLeft_spnBasisX_quatHighestWeightPoly (a := 1) (b := 1) hij
    have hD_Y (i j : Fin n) : quatPolyLieLeft (spnBasisY n i j) D = 0 := by
      simpa [hD_simp] using quatPolyLieLeft_spnBasisY_quatHighestWeightPoly (a := 1) (b := 1) i j
    have hD_U (i : Fin n) : quatPolyLieLeft (spnBasisU n i) D = 0 := by
      simpa [hD_simp] using quatPolyLieLeft_spnBasisU_quatHighestWeightPoly (a := 1) (b := 1) i
    have hD_Ur : quatPolyLieRight sl2BasisU D = 0 := by
      simpa [hD_simp] using quatPolyLieRight_sl2BasisU_quatHighestWeightPoly n 1 1
    have hQ'Δ : quatPolyLaplacian Q' = 0 := by
      rw [quatPolyLaplacian_def]; simp only [
        show ∀ A B, MvPolynomial.C (quatSympJ (Fin n) A B) *
          quatPolyWirtinger A 0 (quatPolyWirtinger B 1 Q') = 0 from fun A B ↦ by
            rcases A with i | i <;> rcases B with j | j
            · simp
            · simp [hQ'inr]
            · rw [quatPolyWirtinger_comm, hQ'inr, map_zero, mul_zero]
            · simp [hQ'inr], Finset.sum_const_zero, mul_zero]
    have hQ'Ur : quatPolyLieRight sl2BasisU Q' = 0 := by
      have h := hQUr; rw [hQ_eq, ← quatPolyLieRightDerivation_apply, Derivation.leibniz,
        quatPolyLieRightDerivation_apply, quatPolyLieRightDerivation_apply, hD_Ur, smul_zero,
        add_zero, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hDne
    have hD_H0 : quatPolyLieLeft (spnBasisH n i₀) D = D := by
      simpa [hD_simp] using quatPolyLieLeft_spnBasisH_zero_quatHighestWeightPoly
        (n := n) (a := 1) (b := 1) (Or.inl ⟨hn, le_rfl⟩)
    have hD_H1 : quatPolyLieLeft (spnBasisH n i₁) D = D := by
      simpa [hD_simp] using quatPolyLieLeft_spnBasisH_one_quatHighestWeightPoly (a := 1) (b := 1) hn
    have hD_shift (k : Fin n) (hDk : quatPolyLieLeft (spnBasisH n k) D = D) (c : ℕ)
        (hQk : quatPolyLieLeft (spnBasisH n k) Q = ((c + 1 : ℕ) : ℂ) • Q) :
        quatPolyLieLeft (spnBasisH n k) Q' = (c : ℂ) • Q' := by
      have h := hQk; rw [hQ_eq, ← quatPolyLieLeftDerivation_apply, Derivation.leibniz,
        quatPolyLieLeftDerivation_apply, quatPolyLieLeftDerivation_apply, hDk] at h
      simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, add_smul, one_smul] at h
      rw [MvPolynomial.smul_eq_C_mul] at h ⊢
      exact mul_left_cancel₀ hDne (by linear_combination h)
    have hQ'H1 := hD_shift i₁ hD_H1 b hQH1
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hH0neg : quatPolyLieLeft (spnBasisH n i₀) Q' = -Q' := by
        have h := hQH0; rw [hQ_eq, ← quatPolyLieLeftDerivation_apply, Derivation.leibniz,
          quatPolyLieLeftDerivation_apply, quatPolyLieLeftDerivation_apply, hD_H0] at h
        simp only [Nat.cast_zero, zero_smul, smul_eq_mul] at h
        exact mul_left_cancel₀ hDne (by linear_combination h)
      have hQ'zero : Q' = 0 := by
        by_contra hnz; obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hnz
        have h1 : (quatPolyLieLeft (spnBasisH n i₀) Q').coeff m =
            ((m (Sum.inl i₀, 0) + m (Sum.inl i₀, 1) : ℕ) : ℂ) * Q'.coeff m := by
          rw [quatPolyLieLeft_spnBasisH, Fin.sum_univ_two]
          simp only [hQ'inr, mul_zero, sub_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            X_mul_quatPolyWirtinger_coeff, Nat.cast_add]; ring
        have hc := congrArg (fun P ↦ P.coeff m) hH0neg
        rw [h1, MvPolynomial.coeff_neg, ← add_eq_zero_iff_eq_neg,
          ← add_one_mul _ (Q'.coeff m), mul_eq_zero] at hc
        rcases hc with hsum0 | h0
        · norm_cast at hsum0
        · exact MvPolynomial.mem_support_iff.mp hm h0
      rw [hQ_eq, hQ'zero, mul_zero]; exact ⟨fun h0 ↦ absurd rfl h0, 0, by simp⟩
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      have hQ'H0 := hD_shift i₀ hD_H0 a' hQH0
      obtain ⟨hle, c, hc⟩ := ih a' Q' hQ'Δ (fun i j hij ↦ hD_der _ (hD_X i j hij) (hQX i j hij))
        (fun i j hij ↦ hD_der _ (hD_Y i j) (hQY i j hij))
        (fun i ↦ hD_der _ (hD_U i) (hQU i)) hQ'Ur hQ'H0 hQ'H1
      refine ⟨fun hQ0 ↦ Nat.succ_le_succ (hle fun h0 ↦ hQ0 (by rw [hQ_eq, h0, mul_zero])), c, ?_⟩
      rw [hQ_eq, hc, mul_smul_comm]
      have hhw : D * quatHighestWeightPoly n a' b = quatHighestWeightPoly n (a' + 1) (b + 1) := by
        rw [quatHighestWeightPoly_pos hn0, quatHighestWeightPoly_pos hn0]
        simp only [Nat.mod_eq_of_lt hn, i₀, i₁, D, Nat.add_sub_add_right, pow_succ]; ring
      rw [hhw]

private lemma spnBasisH_monomial_eigen {n : ℕ} (k : Fin n) (m : ((Fin n ⊕ Fin n) × Fin 2) →₀ ℕ)
    (r : ℂ) : quatPolyLieLeft (spnBasisH n k) (MvPolynomial.monomial m r) =
      (((m (Sum.inl k, 0) + m (Sum.inl k, 1) : ℤ) -
        (m (Sum.inr k, 0) + m (Sum.inr k, 1) : ℤ) : ℤ) : ℂ) • MvPolynomial.monomial m r := by
  rw [quatPolyLieLeft_spnBasisH, Fin.sum_univ_two]
  simp only [quatPolyWirtinger_def, MvPolynomial.X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [sub_add_sub_comm, ← add_smul, ← add_smul, ← sub_smul]; push_cast; rfl

private lemma sl2BasisH_monomial_eigen {n : ℕ} (m : ((Fin n ⊕ Fin n) × Fin 2) →₀ ℕ) (r : ℂ) :
    quatPolyLieRight sl2BasisH (MvPolynomial.monomial m r :
      MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = (((∑ A : Fin n ⊕ Fin n, m (A, 0) : ℤ) -
        (∑ A : Fin n ⊕ Fin n, m (A, 1) : ℤ) : ℤ) : ℂ) • MvPolynomial.monomial m r := by
  rw [quatPolyLieRight_sl2BasisH, quatPolyEuler_def, quatPolyEuler_def]
  simp only [quatPolyWirtinger_def, MvPolynomial.X_mul_pderiv_monomial,
    ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.sum_smul, ← sub_smul]; push_cast; rfl

private lemma isSemisimple_of_diag_monomial {n d : ℕ}
    (T : Module.End ℂ (MvPolynomial.homogeneousSubmodule ((Fin n ⊕ Fin n) × Fin 2) ℂ d))
    (hdiag : ∀ (m : ((Fin n ⊕ Fin n) × Fin 2) →₀ ℕ) (r : ℂ)
      (hm : (MvPolynomial.monomial m r : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) ∈
        MvPolynomial.homogeneousSubmodule ((Fin n ⊕ Fin n) × Fin 2) ℂ d),
      ∃ μ : ℂ, T ⟨MvPolynomial.monomial m r, hm⟩ = μ • ⟨MvPolynomial.monomial m r, hm⟩) :
    T.IsSemisimple := by
  refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (eq_top_iff.mpr fun ⟨p, hp⟩ _ ↦ ?_)
  have hmem (m) (hm : m ∈ p.support) : (MvPolynomial.monomial m (p.coeff m) :
      MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) ∈
      MvPolynomial.homogeneousSubmodule ((Fin n ⊕ Fin n) × Fin 2) ℂ d := fun t ht ↦ by
    have hc : ((MvPolynomial.monomial m (p.coeff m) :
        MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)).coeff t ≠ 0 := ht
    rw [MvPolynomial.coeff_monomial] at hc; split_ifs at hc with hmt
    · subst hmt; exact hp (MvPolynomial.mem_support_iff.mp hm)
    · exact absurd rfl hc
  have hsum : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule ((Fin n ⊕ Fin n) × Fin 2) ℂ d) =
      ∑ m ∈ p.support.attach, ⟨MvPolynomial.monomial m.1 (p.coeff m.1), hmem m.1 m.2⟩ := by
    ext x; simp only [Submodule.coe_sum, MvPolynomial.coeff_sum]
    conv_lhs => rw [p.as_sum]
    rw [MvPolynomial.coeff_sum]
    exact (Finset.sum_attach p.support fun m ↦ (MvPolynomial.monomial m (p.coeff m)).coeff x).symm
  rw [hsum]; refine Submodule.sum_mem _ fun m _ ↦ ?_
  obtain ⟨μ, hμ⟩ := hdiag m.1 (p.coeff m.1) (hmem m.1 m.2)
  exact Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.mpr hμ)

private lemma spnBasisH_X_apply {n : ℕ} (k : Fin n) (B : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatPolyLieLeft (spnBasisH n k) (MvPolynomial.X (B, A')) =
      if B = Sum.inl k then MvPolynomial.X (B, A')
      else if B = Sum.inr k then -MvPolynomial.X (B, A') else 0 := by
  simpa using spnBasisH_deriv_X k B A'

private lemma spnBasisH_deriv_comm {n : ℕ} (k : Fin n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (c : ℂ)
    (hX : ∀ (A : Fin n ⊕ Fin n) (A' : Fin 2),
      quatPolyLieLeft (spnBasisH n k) (quatPolyLieLeft M (MvPolynomial.X (A, A'))) -
        quatPolyLieLeft M (quatPolyLieLeft (spnBasisH n k) (MvPolynomial.X (A, A'))) =
        c • quatPolyLieLeft M (MvPolynomial.X (A, A')))
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (spnBasisH n k) (quatPolyLieLeft M P) -
      quatPolyLieLeft M (quatPolyLieLeft (spnBasisH n k) P) = c • quatPolyLieLeft M P := by
  have heq : ⁅quatPolyLieLeftDerivation (spnBasisH n k), quatPolyLieLeftDerivation M⁆ =
      c • quatPolyLieLeftDerivation M :=
    MvPolynomial.derivation_ext fun ⟨A, A'⟩ ↦ by simpa [Derivation.commutator_apply] using hX A A'
  simpa [Derivation.commutator_apply] using congrArg (fun D ↦ D P) heq

private lemma spnBasisH_comm_X {n : ℕ} (k i j : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (spnBasisH n k) (quatPolyLieLeft (spnBasisX n i j) P) -
      quatPolyLieLeft (spnBasisX n i j) (quatPolyLieLeft (spnBasisH n k) P) =
      (((if k = i then (1 : ℤ) else 0) - if k = j then 1 else 0 : ℤ) : ℂ) •
        quatPolyLieLeft (spnBasisX n i j) P := by
  refine spnBasisH_deriv_comm k (spnBasisX n i j) _ (fun A A' ↦ ?_) P
  have hx (B : Fin n ⊕ Fin n) : quatPolyLieLeft (spnBasisX n i j) (MvPolynomial.X (B, A')) =
      if B = Sum.inl j then MvPolynomial.X (Sum.inl i, A')
      else if B = Sum.inr i then -MvPolynomial.X (Sum.inr j, A') else 0 := by
    rw [quatPolyLieLeft_spnBasisX]
    rcases B with r | r
    · rcases eq_or_ne r j with rfl | h <;> rcases fin2_eq A' with rfl | rfl <;>
        [simp; simp; simp [h, h.symm]; simp [h, h.symm]]
    · rcases eq_or_ne r i with rfl | h <;> rcases fin2_eq A' with rfl | rfl <;>
        [simp; simp; simp [h, h.symm]; simp [h, h.symm]]
  simp only [hx, spnBasisH_X_apply, quatPolyLieLeft_ite, quatPolyLieLeft_neg_right,
    quatPolyLieLeft_zero_right]
  rcases A with r | r
  · simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
    by_cases hrj : r = j
    · simp only [hrj, ↓reduceIte]; by_cases hki : i = k <;> by_cases hkj : j = k <;>
        [simp [hki, hkj]; simp [hki, hkj, Ne.symm hkj];
         simp [hki, Ne.symm hki, hkj]; simp [hki, Ne.symm hki, hkj, Ne.symm hkj]]
    · simp [hrj]
  · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    by_cases hri : r = i
    · simp only [hri, ↓reduceIte]; by_cases hki : i = k <;> by_cases hkj : j = k <;>
        [simp [hki, hkj]; simp [hki, hkj, Ne.symm hkj];
         simp [hki, Ne.symm hki, hkj]; simp [hki, Ne.symm hki, hkj, Ne.symm hkj]]
    · simp [hri]

private lemma spnBasisH_comm_Y {n : ℕ} (k i j : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (spnBasisH n k) (quatPolyLieLeft (spnBasisY n i j) P) -
      quatPolyLieLeft (spnBasisY n i j) (quatPolyLieLeft (spnBasisH n k) P) =
      (((if k = i then (1 : ℤ) else 0) + if k = j then 1 else 0 : ℤ) : ℂ) •
        quatPolyLieLeft (spnBasisY n i j) P := by
  refine spnBasisH_deriv_comm k (spnBasisY n i j) _ (fun A A' ↦ ?_) P
  have hy (B : Fin n ⊕ Fin n) : quatPolyLieLeft (spnBasisY n i j) (MvPolynomial.X (B, A')) =
      (if B = Sum.inr j then MvPolynomial.X (Sum.inl i, A') else 0) +
      (if B = Sum.inr i then MvPolynomial.X (Sum.inl j, A') else 0) := by
    rw [quatPolyLieLeft_spnBasisY]
    rcases B with r | r
    · rcases fin2_eq A' with rfl | rfl <;> simp
    · rcases eq_or_ne r j with rfl | hj
      · rcases eq_or_ne r i with rfl | hi <;> rcases fin2_eq A' with rfl | rfl <;>
          [simp; simp; simp [hi, hi.symm]; simp [hi, hi.symm]]
      · rcases eq_or_ne r i with rfl | hi <;> rcases fin2_eq A' with rfl | rfl <;>
          [simp [hj, hj.symm]; simp [hj, hj.symm];
           simp [hj, hj.symm, hi, hi.symm]; simp [hj, hj.symm, hi, hi.symm]]
  have hadd (M Q R) : quatPolyLieLeft (n := n) M (Q + R) =
      quatPolyLieLeft M Q + quatPolyLieLeft M R := by
    simp only [← quatPolyLieLeftDerivation_apply, map_add]
  simp only [hy, spnBasisH_X_apply, hadd, quatPolyLieLeft_ite, quatPolyLieLeft_neg_right,
    quatPolyLieLeft_zero_right]
  rcases A with r | r
  · simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]; split_ifs <;> simp_all
  · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]; split_ifs <;> simp_all; module

private lemma spnBasisH_comm_U {n : ℕ} (k i : Fin n)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (spnBasisH n k) (quatPolyLieLeft (spnBasisU n i) P) -
      quatPolyLieLeft (spnBasisU n i) (quatPolyLieLeft (spnBasisH n k) P) =
      ((if k = i then (2 : ℤ) else 0 : ℤ) : ℂ) • quatPolyLieLeft (spnBasisU n i) P := by
  refine spnBasisH_deriv_comm k (spnBasisU n i) _ (fun A A' ↦ ?_) P
  have hu (B : Fin n ⊕ Fin n) : quatPolyLieLeft (spnBasisU n i) (MvPolynomial.X (B, A')) =
      if B = Sum.inr i then MvPolynomial.X (Sum.inl i, A') else 0 := by
    rw [quatPolyLieLeft_spnBasisU]
    rcases B with r | r
    · rcases fin2_eq A' with rfl | rfl <;> simp
    · rcases eq_or_ne r i with rfl | hi <;> rcases fin2_eq A' with rfl | rfl <;>
        [simp; simp; simp [hi, hi.symm]; simp [hi, hi.symm]]
  simp only [hu, spnBasisH_X_apply, quatPolyLieLeft_ite, quatPolyLieLeft_neg_right,
    quatPolyLieLeft_zero_right]
  rcases A with r | r
  · simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]; split_ifs <;> simp_all
  · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]; split_ifs <;> simp_all; module

/-- Existence of a highest weight vector $p_{a,b} \in V$ ($b \le a$, $a + b = d$) in any nonzero
$\mathfrak{sp}(2n,\mathbb{C}) \oplus \mathfrak{sl}(2,\mathbb{C})$-invariant subspace
$V \subseteq \mathcal{H}_d(\mathbb{H}^n)$ when $n \ge 2$. -/
theorem exists_quatHighestWeightPoly_mem_of_invariant {n d : ℕ} (hn : 2 ≤ n)
    (V : Submodule ℂ (harmonicQuatPolySubmodule n d)) (hV : V ≠ ⊥)
    (hH : ∀ (k : Fin n) (P : harmonicQuatPolySubmodule n d), P ∈ V →
      ⟨quatPolyLieLeft (spnBasisH n k) P.1,
        quatPolyLieLeft_mem_harmonicQuatPolySubmodule (spnBasisH_mem_sp n k) P.2⟩ ∈ V)
    (hX : ∀ (i j : Fin n) (P : harmonicQuatPolySubmodule n d), P ∈ V →
      ⟨quatPolyLieLeft (spnBasisX n i j) P.1,
        quatPolyLieLeft_mem_harmonicQuatPolySubmodule (spnBasisX_mem_sp n i j) P.2⟩ ∈ V)
    (hY : ∀ (i j : Fin n) (P : harmonicQuatPolySubmodule n d), P ∈ V →
      ⟨quatPolyLieLeft (spnBasisY n i j) P.1,
        quatPolyLieLeft_mem_harmonicQuatPolySubmodule (spnBasisY_mem_sp n i j) P.2⟩ ∈ V)
    (hU : ∀ (i : Fin n) (P : harmonicQuatPolySubmodule n d), P ∈ V →
      ⟨quatPolyLieLeft (spnBasisU n i) P.1,
        quatPolyLieLeft_mem_harmonicQuatPolySubmodule (spnBasisU_mem_sp n i) P.2⟩ ∈ V)
    (hHr : ∀ (P : harmonicQuatPolySubmodule n d), P ∈ V →
      ⟨quatPolyLieRight sl2BasisH P.1,
        quatPolyLieRight_mem_harmonicQuatPolySubmodule sl2BasisH_mem_sl P.2⟩ ∈ V)
    (hUr : ∀ (P : harmonicQuatPolySubmodule n d), P ∈ V →
      ⟨quatPolyLieRight sl2BasisU P.1,
        quatPolyLieRight_mem_harmonicQuatPolySubmodule sl2BasisU_mem_sl P.2⟩ ∈ V) :
    ∃ (a b : ℕ) (hba : b ≤ a) (hab : a + b = d),
      (⟨quatHighestWeightPoly n a b,
        hab ▸ quatHighestWeightPoly_mem_harmonicQuatPolySubmodule hn hba⟩ :
          harmonicQuatPolySubmodule n d) ∈ V := by
  let H_d := harmonicQuatPolySubmodule n d
  let P_d := MvPolynomial.homogeneousSubmodule ((Fin n ⊕ Fin n) × Fin 2) ℂ d
  let opH_Pd (k : Fin n) : Module.End ℂ P_d :=
    { toFun := fun P ↦ ⟨quatPolyLieLeft (spnBasisH n k) P.1, isHomogeneous_quatPolyLieLeft _ P.2⟩
      map_add' := fun P Q ↦ Subtype.ext (by
        change quatPolyLieLeft _ (P.1 + Q.1) = quatPolyLieLeft _ P.1 + quatPolyLieLeft _ Q.1
        simp_rw [← quatPolyLieLeftDerivation_apply, map_add])
      map_smul' := fun c P ↦ Subtype.ext (by
        change quatPolyLieLeft _ (c • P.1) = c • quatPolyLieLeft _ P.1
        simp_rw [← quatPolyLieLeftDerivation_apply, Derivation.map_smul]) }
  let opHr_Pd : Module.End ℂ P_d :=
    { toFun := fun P ↦ ⟨quatPolyLieRight sl2BasisH P.1, isHomogeneous_quatPolyLieRight _ P.2⟩
      map_add' := fun P Q ↦ Subtype.ext (by
        change quatPolyLieRight _ (P.1 + Q.1) = quatPolyLieRight _ P.1 + quatPolyLieRight _ Q.1
        simp_rw [← quatPolyLieRightDerivation_apply, map_add])
      map_smul' := fun c P ↦ Subtype.ext (by
        change quatPolyLieRight _ (c • P.1) = c • quatPolyLieRight _ P.1
        simp_rw [← quatPolyLieRightDerivation_apply, Derivation.map_smul]) }
  have hSS_PdH (k : Fin n) : (opH_Pd k).IsSemisimple :=
    isSemisimple_of_diag_monomial (opH_Pd k) fun m r _ ↦
      ⟨_, Subtype.ext (spnBasisH_monomial_eigen k m r)⟩
  have hSS_PdHr : opHr_Pd.IsSemisimple :=
    isSemisimple_of_diag_monomial opHr_Pd fun m r _ ↦
      ⟨_, Subtype.ext (sl2BasisH_monomial_eigen m r)⟩
  let V_Pd : Submodule ℂ P_d :=
    V.map (Submodule.inclusion (fun _ hP ↦ (mem_harmonicQuatPolySubmodule_iff.mp hP).1 : H_d ≤ P_d))
  have hV_Pd_invH (k : Fin n) : ∀ x ∈ V_Pd, opH_Pd k x ∈ V_Pd := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨⟨quatPolyLieLeft (spnBasisH n k) P.1,
      quatPolyLieLeft_mem_harmonicQuatPolySubmodule (spnBasisH_mem_sp n k) P.2⟩, hH k P hP, rfl⟩
  have hV_Pd_invHr : ∀ x ∈ V_Pd, opHr_Pd x ∈ V_Pd := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨⟨quatPolyLieRight sl2BasisH P.1,
      quatPolyLieRight_mem_harmonicQuatPolySubmodule sl2BasisH_mem_sl P.2⟩, hHr P hP, rfl⟩
  have hV_diagHr : ⨆ μ : ℂ, Module.End.eigenspace (opHr_Pd.restrict hV_Pd_invHr) μ = ⊤ :=
    Module.End.IsSemisimple.iSup_eigenspace_eq_top (hSS_PdHr.restrict hV_Pd_invHr)
  have h_eig_intH (k : Fin n) {μ : ℂ} {p : P_d} (hp : p ≠ 0) (he : opH_Pd k p = μ • p) :
      ∃ z ∈ Finset.Icc (-(d : ℤ)) d, μ = (z : ℂ) := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (fun h0 ↦ hp (Subtype.ext h0))
    have hcoeff : ((opH_Pd k p).1).coeff m = (((m (Sum.inl k, 0) + m (Sum.inl k, 1) : ℤ) -
        (m (Sum.inr k, 0) + m (Sum.inr k, 1) : ℤ) : ℤ) : ℂ) * p.1.coeff m := by
      change (quatPolyLieLeft (spnBasisH n k) p.1).coeff m = _
      rw [quatPolyLieLeft_spnBasisH, Fin.sum_univ_two]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
        X_mul_quatPolyWirtinger_coeff]; push_cast; ring
    have hec := congrArg (fun Q : P_d ↦ Q.1.coeff m) he
    rw [hcoeff, show (μ • p).1.coeff m = μ * p.1.coeff m from MvPolynomial.coeff_smul _ _ _,
      ← sub_eq_zero, ← sub_mul, mul_eq_zero] at hec
    have hmeq : μ = (((m (Sum.inl k, 0) + m (Sum.inl k, 1) : ℤ) -
        (m (Sum.inr k, 0) + m (Sum.inr k, 1) : ℤ) : ℤ) : ℂ) :=
      (sub_eq_zero.mp (hec.resolve_right (MvPolynomial.mem_support_iff.mp hm))).symm
    have hmdeg : m.sum (fun _ e ↦ e) = d := by
      simpa [Finsupp.weight_apply] using p.2 (MvPolynomial.mem_support_iff.mp hm)
    have hle_sum (v₁ v₂ : (Fin n ⊕ Fin n) × Fin 2) (hne : v₁ ≠ v₂) : m v₁ + m v₂ ≤ d := by
      rw [← hmdeg, Finsupp.sum]
      calc m v₁ + m v₂ = ∑ v ∈ ({v₁, v₂} : Finset _), m v := (Finset.sum_pair hne).symm
        _ ≤ ∑ v ∈ m.support ∪ {v₁, v₂}, m v :=
            Finset.sum_le_sum_of_subset Finset.subset_union_right
        _ = ∑ v ∈ m.support, m v :=
            (Finset.sum_subset Finset.subset_union_left fun v _ hnv ↦
              Finsupp.notMem_support_iff.mp hnv).symm
    have hinl_le := hle_sum (Sum.inl k, (0 : Fin 2)) (Sum.inl k, 1) (by simp)
    have hinr_le := hle_sum (Sum.inr k, (0 : Fin 2)) (Sum.inr k, 1) (by simp)
    exact ⟨_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmeq⟩
  have h_eig_intHr {μ : ℂ} {p : P_d} (hp : p ≠ 0) (he : opHr_Pd p = μ • p) :
      ∃ z ∈ Finset.Icc (-(d : ℤ)) d, μ = (z : ℂ) := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (fun h0 ↦ hp (Subtype.ext h0))
    have hcoeff : (opHr_Pd p).1.coeff m = ((((∑ A : Fin n ⊕ Fin n, m (A, 0) : ℕ) : ℤ) -
        ((∑ A : Fin n ⊕ Fin n, m (A, 1) : ℕ) : ℤ) : ℤ) : ℂ) * p.1.coeff m := by
      change (quatPolyLieRight sl2BasisH p.1).coeff m = _
      rw [quatPolyLieRight_sl2BasisH, quatPolyEuler_def, quatPolyEuler_def]
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, X_mul_quatPolyWirtinger_coeff,
        ← Finset.sum_mul, ← sub_mul]; push_cast; rfl
    have hec := congrArg (fun Q : P_d ↦ Q.1.coeff m) he
    rw [hcoeff, show (μ • p).1.coeff m = μ * p.1.coeff m from MvPolynomial.coeff_smul _ _ _,
      ← sub_eq_zero, ← sub_mul, mul_eq_zero] at hec
    have hmeq : μ = ((((∑ A : Fin n ⊕ Fin n, m (A, 0) : ℕ) : ℤ) -
        ((∑ A : Fin n ⊕ Fin n, m (A, 1) : ℕ) : ℤ) : ℤ) : ℂ) :=
      (sub_eq_zero.mp (hec.resolve_right (MvPolynomial.mem_support_iff.mp hm))).symm
    have hmdeg : m.sum (fun _ e ↦ e) = d := by
      simpa [Finsupp.weight_apply] using p.2 (MvPolynomial.mem_support_iff.mp hm)
    have hsum_eq : ∑ A : Fin n ⊕ Fin n, m (A, 0) + ∑ A : Fin n ⊕ Fin n, m (A, 1) = d := by
      calc ∑ A, m (A, 0) + ∑ A, m (A, 1)
          = ∑ A, ∑ B', m (A, B') := by simp [Fin.sum_univ_two, Finset.sum_add_distrib]
        _ = ∑ v : (Fin n ⊕ Fin n) × Fin 2, m v := (Fintype.sum_prod_type _).symm
        _ = ∑ v ∈ m.support, m v :=
            (Finset.sum_subset (Finset.subset_univ _) fun v _ hnv ↦
              Finsupp.notMem_support_iff.mp hnv).symm
        _ = d := hmdeg
    exact ⟨_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmeq⟩
  let weightSpace (lam : Fin n → ℤ) (mu : ℤ) : Submodule ℂ V_Pd :=
    (⨅ k : Fin n, Module.End.eigenspace ((opH_Pd k).restrict (hV_Pd_invH k)) (lam k : ℂ)) ⊓
      Module.End.eigenspace (opHr_Pd.restrict hV_Pd_invHr) (mu : ℂ)
  have hcomm_H_H (k₁ k₂ : Fin n) : Commute (opH_Pd k₁) (opH_Pd k₂) := by
    ext ⟨p, hp⟩ m
    have heq : ⁅quatPolyLieLeftDerivation (spnBasisH n k₁),
        quatPolyLieLeftDerivation (spnBasisH n k₂)⁆ = 0 := by
      refine MvPolynomial.derivation_ext fun ⟨A, A'⟩ ↦ ?_
      simp only [Derivation.commutator_apply, FunLike.coe_zero, Pi.zero_apply,
        quatPolyLieLeftDerivation_apply, spnBasisH_X_apply, quatPolyLieLeft_ite,
        quatPolyLieLeft_neg_right, quatPolyLieLeft_zero_right]
      rcases A with r | r <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte] <;>
        split_ifs <;> simp_all
    have hp0 := congrArg (fun D ↦ D p) heq
    simp only [Derivation.commutator_apply, FunLike.coe_zero, Pi.zero_apply,
      quatPolyLieLeftDerivation_apply, sub_eq_zero] at hp0
    exact congrArg (fun Q ↦ Q.coeff m) hp0
  have hcomm_H_Hr (k : Fin n) : Commute (opH_Pd k) opHr_Pd := by
    ext ⟨p, hp⟩ m
    exact congrArg (fun Q ↦ Q.coeff m)
      (quatPolyLieLeft_quatPolyLieRight_comm (spnBasisH n k) sl2BasisH p)
  have hV_Pd_ne_bot : (⊤ : Submodule ℂ V_Pd) ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]; obtain ⟨P, hPV, hP0⟩ := (Submodule.ne_bot_iff V).mp hV
    exact ⟨⟨⟨P.1, (mem_harmonicQuatPolySubmodule_iff.mp P.2).1⟩, ⟨P, hPV, rfl⟩⟩, trivial,
      fun h ↦ hP0 (Subtype.ext (congrArg (fun y : V_Pd ↦ y.1.1) h))⟩
  have h_exists_joint : ∃ (lam : Fin n → ℤ) (mu : ℤ),
      (∀ k, lam k ∈ Finset.Icc (-(d : ℤ)) d) ∧ mu ∈ Finset.Icc (-(d : ℤ)) d ∧
      weightSpace lam mu ≠ ⊥ := by
    have hstep : ∀ (m : ℕ) (hm : m ≤ n), ∃ (lam : Fin m → ℤ) (mu : ℤ),
        (∀ k : Fin m, lam k ∈ Finset.Icc (-(d : ℤ)) d) ∧ mu ∈ Finset.Icc (-(d : ℤ)) d ∧
        ((⨅ k : Fin m, Module.End.eigenspace
            ((opH_Pd ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩).restrict (hV_Pd_invH _)) (lam k : ℂ)) ⊓
          Module.End.eigenspace (opHr_Pd.restrict hV_Pd_invHr) (mu : ℂ)) ≠ ⊥ := by
      intro m; induction m with
      | zero =>
        intro hm
        have htop_Hr : (⊤ : Submodule ℂ V_Pd) ≤ ⨆ mu ∈ Finset.Icc (-(d : ℤ)) d,
            Module.End.eigenspace (opHr_Pd.restrict hV_Pd_invHr) (mu : ℂ) := by
          rw [← hV_diagHr, iSup_le_iff]; intro c
          by_cases hc : Module.End.eigenspace (opHr_Pd.restrict hV_Pd_invHr) c = ⊥
          · simp [hc]
          · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hc
            rw [Module.End.mem_eigenspace_iff] at hv
            obtain ⟨z, hz, rfl⟩ := h_eig_intHr (p := v.1) (fun h ↦ hv0 (Subtype.ext h))
              (Subtype.ext (congrArg (fun y : V_Pd ↦ y.1.1) hv))
            exact le_iSup₂_of_le z hz le_rfl
        have hne : ∃ mu ∈ Finset.Icc (-(d : ℤ)) d,
            Module.End.eigenspace (opHr_Pd.restrict hV_Pd_invHr) (mu : ℂ) ≠ ⊥ := by
          by_contra hall; push Not at hall
          exact hV_Pd_ne_bot (le_bot_iff.mp (htop_Hr.trans (iSup₂_le fun z hz ↦ (hall z hz).le)))
        obtain ⟨mu, hmu, hbot⟩ := hne
        exact ⟨Fin.elim0, mu, fun k ↦ Fin.elim0 k, hmu, by simpa using hbot⟩
      | succ m ih =>
        intro hm; obtain ⟨lam0, mu, hlam0, hmu, hWne⟩ := ih (Nat.le_of_succ_le hm)
        let W : Submodule ℂ V_Pd := (⨅ k : Fin m, Module.End.eigenspace
            ((opH_Pd ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_succ_le hm)⟩).restrict
              (hV_Pd_invH _)) (lam0 k : ℂ)) ⊓
          Module.End.eigenspace (opHr_Pd.restrict hV_Pd_invHr) (mu : ℂ)
        let k₀ : Fin n := ⟨m, hm⟩
        have hW_inv : ∀ x ∈ W, ((opH_Pd k₀).restrict (hV_Pd_invH k₀)) x ∈ W := by
          intro x hx; rw [Submodule.mem_inf, Submodule.mem_iInf] at hx ⊢
          refine ⟨fun j ↦ Module.End.mem_eigenspace_iff.mpr ?_,
            Module.End.mem_eigenspace_iff.mpr ?_⟩
          · have h1 := congrArg (fun y : V_Pd ↦ y.1.1)
              (Module.End.mem_eigenspace_iff.mp (hx.1 j))
            have hc := congrArg (fun f : Module.End ℂ P_d ↦ (f x.1).1)
              (hcomm_H_H ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ k₀).eq
            apply Subtype.ext; apply Subtype.ext
            calc (((opH_Pd ⟨j.1, _⟩).restrict (hV_Pd_invH _)
                    ((opH_Pd k₀).restrict (hV_Pd_invH k₀) x)).1).1
                = ((opH_Pd ⟨j.1, _⟩) (opH_Pd k₀ x.1)).1 := rfl
              _ = ((opH_Pd k₀) (opH_Pd ⟨j.1, _⟩ x.1)).1 := hc
              _ = quatPolyLieLeft (spnBasisH n k₀) ((lam0 j : ℂ) • x.1.1) := congrArg _ h1
              _ = (lam0 j : ℂ) • ((opH_Pd k₀ x.1).1) := by
                rw [← quatPolyLieLeftDerivation_apply, Derivation.map_smul,
                  quatPolyLieLeftDerivation_apply]; rfl
          · have h1 := congrArg (fun y : V_Pd ↦ y.1.1) (Module.End.mem_eigenspace_iff.mp hx.2)
            have hc := congrArg (fun f : Module.End ℂ P_d ↦ (f x.1).1) (hcomm_H_Hr k₀).eq
            apply Subtype.ext; apply Subtype.ext
            calc (opHr_Pd.restrict hV_Pd_invHr ((opH_Pd k₀).restrict (hV_Pd_invH k₀) x)).1.1
                = (opHr_Pd (opH_Pd k₀ x.1)).1 := rfl
              _ = (opH_Pd k₀ (opHr_Pd x.1)).1 := hc.symm
              _ = quatPolyLieLeft (spnBasisH n k₀) ((mu : ℂ) • x.1.1) := congrArg _ h1
              _ = (mu : ℂ) • ((opH_Pd k₀ x.1).1) := by
                rw [← quatPolyLieLeftDerivation_apply, Derivation.map_smul,
                  quatPolyLieLeftDerivation_apply]; rfl
        let fW : Module.End ℂ W := ((opH_Pd k₀).restrict (hV_Pd_invH k₀)).restrict hW_inv
        have hSS_res : fW.IsSemisimple :=
          Module.End.IsSemisimple.restrict hW_inv
            (Module.End.IsSemisimple.restrict (hV_Pd_invH k₀) (hSS_PdH k₀))
        have htop_W : (⊤ : Submodule ℂ W) ≤
            ⨆ c ∈ Finset.Icc (-(d : ℤ)) d, fW.eigenspace (c : ℂ) := by
          rw [← hSS_res.iSup_eigenspace_eq_top, iSup_le_iff]; intro c
          by_cases hc : fW.eigenspace c = ⊥
          · simp [hc]
          · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hc
            rw [Module.End.mem_eigenspace_iff] at hv
            obtain ⟨z, hz, rfl⟩ := h_eig_intH k₀ (p := v.1.1)
              (fun h ↦ hv0 (Subtype.ext (Subtype.ext h)))
              (Subtype.ext (congrArg (fun y : W ↦ y.1.1.1) hv))
            exact le_iSup₂_of_le z hz le_rfl
        have hW_top_ne : (⊤ : Submodule ℂ W) ≠ ⊥ := by
          rw [Submodule.ne_bot_iff]; obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hWne
          exact ⟨⟨v, hv⟩, trivial, fun h ↦ hv0 (congrArg Subtype.val h)⟩
        have hne_W : ∃ z ∈ Finset.Icc (-(d : ℤ)) d, fW.eigenspace (z : ℂ) ≠ ⊥ := by
          by_contra hall; push Not at hall
          exact hW_top_ne (le_bot_iff.mp (htop_W.trans (iSup₂_le fun z hz ↦ (hall z hz).le)))
        obtain ⟨z₀, hz₀, hzne⟩ := hne_W
        obtain ⟨⟨v, hvW⟩, hv_eig, hv0⟩ := (Submodule.ne_bot_iff _).mp hzne
        rw [Module.End.mem_eigenspace_iff] at hv_eig
        refine ⟨Fin.snoc lam0 z₀, mu,
          Fin.lastCases (by simpa using hz₀) (fun j ↦ by simpa using hlam0 j), hmu, ?_⟩
        rw [Submodule.ne_bot_iff]; refine ⟨v, ?_, fun h ↦ hv0 (Subtype.ext h)⟩
        rw [Submodule.mem_inf, Submodule.mem_iInf] at hvW ⊢
        refine ⟨Fin.lastCases ?_ (fun j ↦ ?_), hvW.2⟩
        · rw [Fin.snoc_last, Module.End.mem_eigenspace_iff]; exact congrArg Subtype.val hv_eig
        · rw [Fin.snoc_castSucc]; exact hvW.1 j
    obtain ⟨lam, mu, hlam, hmu, hne⟩ := hstep n le_rfl
    exact ⟨lam, mu, hlam, hmu, by simpa [weightSpace] using hne⟩
  let S_wt := (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(d : ℤ)) d) ×ˢ
    Finset.Icc (-(d : ℤ)) d
  let T_wt := S_wt.filter fun p ↦ weightSpace p.1 p.2 ≠ ⊥
  have hT_ne : T_wt.Nonempty := by
    obtain ⟨lam, mu, hlam, hmu, hne⟩ := h_exists_joint
    exact ⟨(lam, mu), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr hlam, hmu⟩, hne⟩⟩
  let score : ((Fin n → ℤ) × ℤ) → ℤ := fun p ↦ p.2 + ∑ k : Fin n, (3 : ℤ) ^ (n - k.1) * p.1 k
  obtain ⟨⟨lam, mu⟩, hmem, hmax⟩ := T_wt.exists_max_image score hT_ne
  obtain ⟨⟨P_pd, ⟨P_H, hP_V, hP_eq⟩⟩, hP_wt, hP_ne0⟩ :=
    (Submodule.ne_bot_iff _).mp (Finset.mem_filter.mp hmem).2
  have hP_val : P_H.1 = P_pd.1 := congrArg Subtype.val hP_eq
  have hP_nz : P_H.1 ≠ 0 := fun h0 ↦ hP_ne0 (Subtype.ext (Subtype.ext (hP_val.symm.trans h0)))
  have hP_eigH (k : Fin n) : quatPolyLieLeft (spnBasisH n k) P_H.1 = (lam k : ℂ) • P_H.1 := by
    have h1 := hP_wt; rw [Submodule.mem_inf, Submodule.mem_iInf] at h1
    have hk := congrArg (fun y : V_Pd ↦ y.1.1) (Module.End.mem_eigenspace_iff.mp (h1.1 k))
    change quatPolyLieLeft (spnBasisH n k) P_pd.1 = (lam k : ℂ) • P_pd.1 at hk
    rwa [← hP_val] at hk
  have hP_eigHr : quatPolyLieRight sl2BasisH P_H.1 = (mu : ℂ) • P_H.1 := by
    have h1 := hP_wt; rw [Submodule.mem_inf] at h1
    have hk := congrArg (fun y : V_Pd ↦ y.1.1) (Module.End.mem_eigenspace_iff.mp h1.2)
    change quatPolyLieRight sl2BasisH P_pd.1 = (mu : ℂ) • P_pd.1 at hk
    rwa [← hP_val] at hk
  have h_zero_of_score_gt {lam' : Fin n → ℤ} {mu' : ℤ} {Q : H_d} (hQV : Q ∈ V)
      (hQH : ∀ k, quatPolyLieLeft (spnBasisH n k) Q.1 = (lam' k : ℂ) • Q.1)
      (hQHr : quatPolyLieRight sl2BasisH Q.1 = (mu' : ℂ) • Q.1)
      (hgt : score (lam, mu) < score (lam', mu')) : Q.1 = 0 := by
    by_contra hQ0
    let q_pd : V_Pd := ⟨⟨Q.1, (mem_harmonicQuatPolySubmodule_iff.mp Q.2).1⟩, ⟨Q, hQV, rfl⟩⟩
    have hq_ne0 : q_pd ≠ 0 := fun h ↦ hQ0 (congrArg (fun y : V_Pd ↦ y.1.1) h)
    have hq_wt : q_pd ∈ weightSpace lam' mu' := by
      rw [Submodule.mem_inf, Submodule.mem_iInf]
      refine ⟨fun k ↦ Module.End.mem_eigenspace_iff.mpr ?_,
        Module.End.mem_eigenspace_iff.mpr ?_⟩ <;> ext m
      · exact congrArg (fun R ↦ R.coeff m) (hQH k)
      · exact congrArg (fun R ↦ R.coeff m) hQHr
    have hlam' (k) : lam' k ∈ Finset.Icc (-(d : ℤ)) d := by
      obtain ⟨z, hz, hzc⟩ := h_eig_intH k (p := q_pd.1) (fun h ↦ hq_ne0 (Subtype.ext h))
        (Subtype.ext (hQH k))
      have : lam' k = z := by exact_mod_cast hzc
      rwa [this]
    have hmu' : mu' ∈ Finset.Icc (-(d : ℤ)) d := by
      obtain ⟨z, hz, hzc⟩ := h_eig_intHr (p := q_pd.1) (fun h ↦ hq_ne0 (Subtype.ext h))
        (Subtype.ext hQHr)
      have : mu' = z := by exact_mod_cast hzc
      rwa [this]
    exact absurd (hmax (lam', mu') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr hlam', hmu'⟩, (Submodule.ne_bot_iff _).mpr ⟨q_pd, hq_wt, hq_ne0⟩⟩))
      (not_le_of_gt hgt)
  have hshift {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (Q : H_d) (hQV : Q ∈ V)
      (hQeq : Q.1 = quatPolyLieLeft M P_H.1) {δ : Fin n → ℤ}
      (hcomm : ∀ k : Fin n, quatPolyLieLeft (spnBasisH n k) Q.1 -
          quatPolyLieLeft M (quatPolyLieLeft (spnBasisH n k) P_H.1) = (δ k : ℂ) • Q.1)
      (hpos : 0 < ∑ k : Fin n, (3 : ℤ) ^ (n - k.1) * δ k) : Q.1 = 0 := by
    have hQH (k : Fin n) : quatPolyLieLeft (spnBasisH n k) Q.1 = ((lam k + δ k : ℤ) : ℂ) • Q.1 := by
      have hsub := hcomm k
      rw [hP_eigH k, ← quatPolyLieLeftDerivation_apply M, Derivation.map_smul,
        quatPolyLieLeftDerivation_apply, ← hQeq] at hsub
      rw [sub_eq_iff_eq_add, ← add_smul] at hsub; push_cast at hsub ⊢; rwa [add_comm]
    have hQHr : quatPolyLieRight sl2BasisH Q.1 = (mu : ℂ) • Q.1 := by
      rw [hQeq, ← quatPolyLieLeft_quatPolyLieRight_comm, hP_eigHr,
        ← quatPolyLieLeftDerivation_apply, Derivation.map_smul, quatPolyLieLeftDerivation_apply]
    have hgt : score (lam, mu) < score (fun k ↦ lam k + δ k, mu) := by
      dsimp only [score]; simp only [mul_add, Finset.sum_add_distrib]; linarith
    exact h_zero_of_score_gt hQV hQH hQHr hgt
  have hP_X (i j : Fin n) (hij : i < j) : quatPolyLieLeft (spnBasisX n i j) P_H.1 = 0 :=
    hshift ⟨_, quatPolyLieLeft_mem_harmonicQuatPolySubmodule (spnBasisX_mem_sp n i j) P_H.2⟩
      (hX i j P_H hP_V) rfl (fun k ↦ spnBasisH_comm_X k i j P_H.1) (by
        simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have hlt : n - j.1 < n - i.1 := by have : i.1 < j.1 := hij; omega
        have hpow : (3 : ℤ) ^ (n - j.1) < (3 : ℤ) ^ (n - i.1) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith)
  have hP_Y (i j : Fin n) (hij : i < j) : quatPolyLieLeft (spnBasisY n i j) P_H.1 = 0 :=
    hshift ⟨_, quatPolyLieLeft_mem_harmonicQuatPolySubmodule (spnBasisY_mem_sp n i j) P_H.2⟩
      (hY i j P_H hP_V) rfl (fun k ↦ spnBasisH_comm_Y k i j P_H.1) (by
        simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have hpi : (0 : ℤ) < (3 : ℤ) ^ (n - i.1) := by positivity
        have hpj : (0 : ℤ) < (3 : ℤ) ^ (n - j.1) := by positivity
        linarith)
  have hP_U (i : Fin n) : quatPolyLieLeft (spnBasisU n i) P_H.1 = 0 :=
    hshift ⟨_, quatPolyLieLeft_mem_harmonicQuatPolySubmodule (spnBasisU_mem_sp n i) P_H.2⟩
      (hU i P_H hP_V) rfl (fun k ↦ spnBasisH_comm_U k i P_H.1) (by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hpi : (0 : ℤ) < (3 : ℤ) ^ (n - i.1) := by positivity
        linarith)
  have hP_Ur : quatPolyLieRight sl2BasisU P_H.1 = 0 := by
    let Q : H_d := ⟨quatPolyLieRight sl2BasisU P_H.1,
      quatPolyLieRight_mem_harmonicQuatPolySubmodule sl2BasisU_mem_sl P_H.2⟩
    refine h_zero_of_score_gt (hUr P_H hP_V) (fun k ↦ ?_) (mu' := mu + 2) ?_
      (by dsimp only [score]; linarith)
    · rw [quatPolyLieLeft_quatPolyLieRight_comm, hP_eigH k, ← quatPolyLieRightDerivation_apply,
        Derivation.map_smul, quatPolyLieRightDerivation_apply]
    · have hc : ⁅quatPolyLieRightDerivation (n := n) sl2BasisH,
          quatPolyLieRightDerivation (n := n) sl2BasisU⁆ =
          (2 : ℂ) • quatPolyLieRightDerivation (n := n) sl2BasisU := by
        refine MvPolynomial.derivation_ext fun ⟨A, A'⟩ ↦ ?_
        have hU (B' : Fin 2) : quatPolyLieRight (n := n) sl2BasisU (MvPolynomial.X (A, B')) =
            if B' = 1 then MvPolynomial.X (A, 0) else 0 := by
          rw [quatPolyLieRight_sl2BasisU]; rcases fin2_eq B' with rfl | rfl <;> simp [eq_comm]
        have hH (B' : Fin 2) : quatPolyLieRight (n := n) sl2BasisH (MvPolynomial.X (A, B')) =
            if B' = 0 then MvPolynomial.X (A, 0) else -MvPolynomial.X (A, 1) := by
          rw [quatPolyLieRight_sl2BasisH, quatPolyEuler_def, quatPolyEuler_def]
          rcases fin2_eq B' with rfl | rfl <;> simp
        rcases fin2_eq A' with rfl | rfl
        · simp only [Derivation.commutator_apply, smul_apply, quatPolyLieRightDerivation_apply,
            hU, zero_ne_one, ↓reduceIte, hH 0, quatPolyLieRight_zero_right, smul_zero, sub_self]
        · simp only [Derivation.commutator_apply, smul_apply, quatPolyLieRightDerivation_apply,
            hU, ↓reduceIte, hH 0, hH 1, one_ne_zero, quatPolyLieRight_neg_right, sub_neg_eq_add]
          rw [two_smul]
      have hsub := congrArg (fun D ↦ D P_H.1) hc
      simp only [Derivation.commutator_apply, smul_apply, quatPolyLieRightDerivation_apply] at hsub
      change quatPolyLieRight sl2BasisH Q.1 -
          quatPolyLieRight sl2BasisU (quatPolyLieRight sl2BasisH P_H.1) = (2 : ℂ) • Q.1 at hsub
      rw [hP_eigHr, ← quatPolyLieRightDerivation_apply sl2BasisU, Derivation.map_smul,
        quatPolyLieRightDerivation_apply] at hsub
      rw [sub_eq_iff_eq_add, ← add_smul, add_comm (2 : ℂ)] at hsub
      push_cast at hsub ⊢; exact hsub
  have hPH := mem_harmonicQuatPolySubmodule_iff.mp P_H.2
  obtain ⟨hinr, _⟩ := quatPolyWirtinger_of_annihilated_X_Y_U hn hPH.2 hP_X hP_Y hP_U
  have hlam_nonneg (k : Fin n) : 0 ≤ lam k := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP_nz
    have hcoeff : (quatPolyLieLeft (spnBasisH n k) P_H.1).coeff m =
        ((m (Sum.inl k, 0) + m (Sum.inl k, 1) : ℕ) : ℂ) * P_H.1.coeff m := by
      rw [quatPolyLieLeft_spnBasisH, Fin.sum_univ_two]
      simp only [hinr, mul_zero, sub_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        X_mul_quatPolyWirtinger_coeff, Nat.cast_add]; ring
    have hc := congrArg (fun P ↦ P.coeff m) (hP_eigH k)
    rw [hcoeff, MvPolynomial.coeff_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul, mul_eq_zero] at hc
    have hmeq : (lam k : ℂ) = ((m (Sum.inl k, 0) + m (Sum.inl k, 1) : ℕ) : ℂ) :=
      (sub_eq_zero.mp (hc.resolve_right (MvPolynomial.mem_support_iff.mp hm))).symm
    have hz : lam k = (m (Sum.inl k, 0) + m (Sum.inl k, 1) : ℕ) := by exact_mod_cast hmeq
    omega
  have hn0 : 0 < n := by omega
  let a : ℕ := (lam ⟨0, hn0⟩).toNat; let b : ℕ := (lam ⟨1, hn⟩).toNat
  have ha : (a : ℤ) = lam ⟨0, hn0⟩ := Int.toNat_of_nonneg (hlam_nonneg ⟨0, hn0⟩)
  have hb : (b : ℤ) = lam ⟨1, hn⟩ := Int.toNat_of_nonneg (hlam_nonneg ⟨1, hn⟩)
  obtain ⟨hle, c, hc⟩ := eq_smul_quatHighestWeightPoly_of_annihilated hn hPH.2 hP_X hP_Y hP_U
    hP_Ur (by rw [hP_eigH ⟨0, hn0⟩, ← ha]; rfl) (by rw [hP_eigH ⟨1, hn⟩, ← hb]; rfl)
  have hba : b ≤ a := hle hP_nz
  have hc0 : c ≠ 0 := fun h0 ↦ hP_nz (by rw [hc, h0, zero_smul])
  have hab : a + b = d := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP_nz
    have hdeg_P : Finsupp.weight 1 m = d := hPH.1 (MvPolynomial.mem_support_iff.mp hm)
    have hdeg_hw : Finsupp.weight 1 m = a + b :=
      isHomogeneous_quatHighestWeightPoly (Or.inl ⟨hn, hba⟩) (d := m) fun hm0 ↦
        MvPolynomial.mem_support_iff.mp hm
          (by rw [hc, MvPolynomial.coeff_smul, smul_eq_mul, hm0, mul_zero])
    exact hdeg_hw.symm.trans hdeg_P
  refine ⟨a, b, hba, hab, ?_⟩
  subst hab
  have hmem : (⟨quatHighestWeightPoly n a b,
      quatHighestWeightPoly_mem_harmonicQuatPolySubmodule hn hba⟩ : H_d) = c⁻¹ • P_H := by
    ext; rw [Submodule.coe_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [hmem]; exact V.smul_mem c⁻¹ hP_V

end HighestWeight

end PaperLib.Quaternion
