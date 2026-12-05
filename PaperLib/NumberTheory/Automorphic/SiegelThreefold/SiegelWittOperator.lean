/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelKoecherBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSatakeStrata
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelCuspExpand

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Diagonal Embedding $\mathbb{H}_1^2 \hookrightarrow \mathbb{H}_2$ and Witt Restriction

Classical theory of the diagonal Humbert surface $H_1 = \{z = 0\} \subset \mathbb{H}_2$ and the
Witt restriction operator $W : M_k(\Gamma_2) \to \mathrm{Sym}^2(M_k(\Gamma_1))$: the diagonal
embeddings $\mathbb{H}_1 \times \mathbb{H}_1 \hookrightarrow \mathbb{H}_2$ and
$\mathrm{SL}_2 \times \mathrm{SL}_2 \hookrightarrow \mathrm{Sp}_4$ with automorphy-factor
factorization, the bivariate elliptic modular ring `BiEllipticExp` and its symmetric subalgebra
$\mathrm{Sym}^2$, the explicit Witt Fourier-coefficient convolution
$c_{n_1, n_2}(W f) = \sum_{r^2 \le 4 n_1 n_2} a(n_1, r/2, n_2)$, compatibility of $W$ with the
swap involution $\tau_1 \leftrightarrow \tau_2$, the Siegel $\Phi$-operator, and Fourier--Jacobi
expansions, the higher $z$-Taylor moments along $H_1$ with the exact Leibniz rule and automatic
order-$\ge 2$ vanishing for even weights, integral-domain cancellation on $M_\bullet(\Gamma_2)$,
the $\chi_{10}$ divisibility characterization of $\ker(W)$, and the analytic Humbert-surface
vanishing theorem, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `wittUpperHalfEmbed`, `wittAutomorphyMat`: diagonal embedding
  $\mathbb{H}_1 \times \mathbb{H}_1 \hookrightarrow \mathbb{H}_2$ and automorphy factor $C Z + D$.
* `BiEllipticExp`, `BiEllipticExp.swap`, `symBiEllipticSubmodule`, `ellipticTensor`: bivariate
  elliptic modular $q$-expansions, $\tau_1 \leftrightarrow \tau_2$ involution, symmetric
  subalgebra $\mathrm{Sym}^2$, and tensor product $f \otimes g$.
* `wittOperator`, `wittKernel`: Witt restriction operator $W$ and its kernel $\ker(W)$.
* `humbertTaylorCoeff`: $j$-th $z$-Taylor moment along the Humbert surface $H_1 = \{z = 0\}$.

## Main results

* `wittUpperHalfEmbed_injective`, `wittUpperHalfEmbed_swap`, `satakeSL2PairEmbed_injective`,
  `det_wittAutomorphyMat_diag`: diagonal embedding geometry and automorphy factorization.
* `wittOperator_swap`, `wittOperator_mem_sym`, `wittOperator_mul`, `wittOperator_evalRightZero`,
  `wittOperator_evalLeftZero`, `wittOperator_eq_zero_of_odd`, `eval_wittUpperHalfEmbed`:
  algebraic and analytic structure of $W : M_k(\Gamma_2) \to \mathrm{Sym}^2(M_k(\Gamma_1))$.
* `wittKernel_le_cuspSubmodule`, `humbertTaylorCoeff_parity_vanish`, `humbertTaylorCoeff_mul`,
  `humbertTaylorCoeff_two_of_ker`, `SiegelModularExp.mul_eq_zero_iff`,
  `chi10_divisibility_properties`, `wittOperator_eq_zero_iff_eval_diag_eq_zero`: Humbert
  surface vanishing, Igusa quadratic leading-term factorization, and $\chi_{10}$ divisibility.

## References

* E. Witt, *Eine Identität zwischen Modulformen zweiten Grades*, Abh. Math. Sem. Hansischen Univ.
  **14** (1941), 323--337, doi:10.1007/BF02940750.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin,
  1983, Ch. I--II, doi:10.1007/978-3-642-68649-8.
* J.-I. Igusa, *On Siegel modular forms of genus two*, Amer. J. Math. **84** (1962), 175--200,
  doi:10.2307/2372812.
* J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Universitext, Springer, Berlin, 2008, Part 3, §§3--6, doi:10.1007/978-3-540-74119-0.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped Matrix

/-! ### 1. Diagonal Embeddings $\mathbb{H}_1^2 \hookrightarrow \mathbb{H}_2$ and $\mathrm{SL}_2$ -/

section DiagonalEmbedding

/-- Diagonal Humbert embedding $\mathbb{H}_1 \times \mathbb{H}_1 \hookrightarrow \mathbb{H}_2$,
$(\tau_1, \tau_2) \mapsto \mathrm{diag}(\tau_1, \tau_2)$. -/
def wittUpperHalfEmbed (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) : SiegelUpperHalf2 :=
  SiegelUpperHalf2.diag τ₁ τ₂ h₁ h₂

/-- Injectivity of the diagonal embedding $\mathbb{H}_1 \times \mathbb{H}_1 \hookrightarrow
\mathbb{H}_2$. -/
theorem wittUpperHalfEmbed_injective {τ₁ τ₂ τ₁' τ₂' : ℂ}
    (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) (h₁' : 0 < τ₁'.im) (h₂' : 0 < τ₂'.im)
    (hEq : wittUpperHalfEmbed τ₁ τ₂ h₁ h₂ = wittUpperHalfEmbed τ₁' τ₂' h₁' h₂') :
    τ₁ = τ₁' ∧ τ₂ = τ₂' :=
  ⟨by simpa [wittUpperHalfEmbed] using congrArg SiegelUpperHalf2.tau1 hEq,
   by simpa [wittUpperHalfEmbed] using congrArg SiegelUpperHalf2.tau2 hEq⟩

/-- The diagonal image lies on the Humbert surface $H_1 = \{Z \in \mathbb{H}_2 \mid z = 0\}$. -/
theorem wittUpperHalfEmbed_z_eq_zero (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    (wittUpperHalfEmbed τ₁ τ₂ h₁ h₂).z = 0 :=
  SiegelUpperHalf2.diag_z τ₁ τ₂ h₁ h₂

/-- Swap compatibility on $\mathbb{H}_1 \times \mathbb{H}_1 \hookrightarrow \mathbb{H}_2$:
swapping diagonal entries exchanges $\tau_1 \leftrightarrow \tau_2$. -/
theorem wittUpperHalfEmbed_swap (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    (wittUpperHalfEmbed τ₁ τ₂ h₁ h₂).swap = wittUpperHalfEmbed τ₂ τ₁ h₂ h₁ := by
  ext <;> simp [wittUpperHalfEmbed]

/-- Injectivity of the block-diagonal symplectic embedding
$\mathrm{SL}_2(R) \times \mathrm{SL}_2(R) \hookrightarrow \mathrm{Sp}_4(R)$. -/
theorem satakeSL2PairEmbed_injective (R : Type*) [CommRing R] :
    Function.Injective (satakeSL2PairEmbed R) := by
  intro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
  have h1 := satakeSL2PairEmbed_blocks A₁ B₁
  have h2 := satakeSL2PairEmbed_blocks A₂ B₂
  have hA : Matrix.diagonal ![A₁.val 0 0, B₁.val 0 0] =
      Matrix.diagonal ![A₂.val 0 0, B₂.val 0 0] := by rw [← h1.1, ← h2.1, h]
  have hB : Matrix.diagonal ![A₁.val 0 1, B₁.val 0 1] =
      Matrix.diagonal ![A₂.val 0 1, B₂.val 0 1] := by rw [← h1.2.1, ← h2.2.1, h]
  have hC : Matrix.diagonal ![A₁.val 1 0, B₁.val 1 0] =
      Matrix.diagonal ![A₂.val 1 0, B₂.val 1 0] := by rw [← h1.2.2.1, ← h2.2.2.1, h]
  have hD : Matrix.diagonal ![A₁.val 1 1, B₁.val 1 1] =
      Matrix.diagonal ![A₂.val 1 1, B₂.val 1 1] := by rw [← h1.2.2.2, ← h2.2.2.2, h]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · ext i j; fin_cases i <;> fin_cases j
    · simpa using congrFun (congrFun hA 0) 0
    · simpa using congrFun (congrFun hB 0) 0
    · simpa using congrFun (congrFun hC 0) 0
    · simpa using congrFun (congrFun hD 0) 0
  · ext i j; fin_cases i <;> fin_cases j
    · simpa using congrFun (congrFun hA 1) 1
    · simpa using congrFun (congrFun hB 1) 1
    · simpa using congrFun (congrFun hC 1) 1
    · simpa using congrFun (congrFun hD 1) 1

/-- Siegel automorphy factor matrix $J(g, Z) = C Z + D \in M_2(\mathbb{C})$ for
$g \in \mathrm{Sp}_4(\mathbb{C})$ and $Z \in \mathbb{H}_2$. -/
def wittAutomorphyMat (g : SatakeSp4 ℂ) (Z : SiegelUpperHalf2) : Matrix (Fin 2) (Fin 2) ℂ :=
  g.blockC * Z.toMat + g.blockD

/-- Along the Humbert surface $H_1$, the automorphy matrix of $\iota(A, B)$ splits diagonally as
$\mathrm{diag}(c_1 \tau_1 + d_1,\, c_2 \tau_2 + d_2)$. -/
theorem wittAutomorphyMat_diag (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    wittAutomorphyMat (satakeSL2PairEmbed ℂ (A, B)) (wittUpperHalfEmbed τ₁ τ₂ h₁ h₂) =
      Matrix.diagonal ![A.val 1 0 * τ₁ + A.val 1 1, B.val 1 0 * τ₂ + B.val 1 1] := by
  have hb := satakeSL2PairEmbed_blocks A B
  unfold wittAutomorphyMat
  rw [hb.2.2.1, hb.2.2.2, wittUpperHalfEmbed, SiegelUpperHalf2.toMat_diag,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  congr 1; ext i; fin_cases i <;> simp

/-- **Automorphy Determinant Factorization**:
$\det(C \cdot \mathrm{diag}(\tau_1, \tau_2) + D) = (c_1 \tau_1 + d_1)(c_2 \tau_2 + d_2)$. -/
theorem det_wittAutomorphyMat_diag (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    (wittAutomorphyMat (satakeSL2PairEmbed ℂ (A, B)) (wittUpperHalfEmbed τ₁ τ₂ h₁ h₂)).det =
      (A.val 1 0 * τ₁ + A.val 1 1) * (B.val 1 0 * τ₂ + B.val 1 1) := by
  rw [wittAutomorphyMat_diag, Matrix.det_diagonal, Fin.prod_univ_two]; simp

end DiagonalEmbedding

/-! ### 2. Bivariate Modular Expansions `BiEllipticExp` and $\mathrm{Sym}^2$ Subalgebra -/

section BiEllipticSpace

/-- Formal bivariate $q$-expansion $\sum_{n_1, n_2 \ge 0} c(n_1, n_2) q_1^{n_1} q_2^{n_2}$
representing functions on $\mathbb{H}_1 \times \mathbb{H}_1$. -/
@[ext]
structure BiEllipticExp (R : Type*) [CommRing R] where
  /-- Bivariate Fourier coefficient $c(n_1, n_2)$ at $(n_1, n_2) \in \mathbb{N}^2$. -/
  coeff : ℕ → ℕ → R

namespace BiEllipticExp

variable {R : Type*} [CommRing R]

/-- Commutative ring structure on `BiEllipticExp R` under bivariate Cauchy product. -/
instance instCommRing : CommRing (BiEllipticExp R) where
  zero := ⟨fun _ _ ↦ 0⟩
  one := ⟨fun n₁ n₂ ↦ if n₁ = 0 ∧ n₂ = 0 then 1 else 0⟩
  add F G := ⟨fun n₁ n₂ ↦ F.coeff n₁ n₂ + G.coeff n₁ n₂⟩
  neg F := ⟨fun n₁ n₂ ↦ -F.coeff n₁ n₂⟩
  sub F G := ⟨fun n₁ n₂ ↦ F.coeff n₁ n₂ - G.coeff n₁ n₂⟩
  mul F G := ⟨fun n₁ n₂ ↦
    ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
      F.coeff p.1 q.1 * G.coeff p.2 q.2⟩
  nsmul m F := ⟨fun n₁ n₂ ↦ (m : R) * F.coeff n₁ n₂⟩
  zsmul z F := ⟨fun n₁ n₂ ↦ (z : R) * F.coeff n₁ n₂⟩
  add_assoc _ _ _ := by ext n₁ n₂; exact add_assoc _ _ _
  zero_add _ := by ext n₁ n₂; exact zero_add _
  add_zero _ := by ext n₁ n₂; exact add_zero _
  neg_add_cancel _ := by ext n₁ n₂; exact neg_add_cancel _
  add_comm _ _ := by ext n₁ n₂; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext n₁ n₂; exact sub_eq_add_neg _ _
  nsmul_zero F := by ext n₁ n₂; change ((0 : ℕ) : R) * _ = 0; simp
  nsmul_succ m F := by
    ext n₁ n₂; change ((m + 1 : ℕ) : R) * _ = (m : R) * _ + _; simp [add_mul]
  zsmul_zero' F := by ext n₁ n₂; change ((0 : ℤ) : R) * _ = 0; simp
  zsmul_succ' m F := by
    ext n₁ n₂; change ((Int.ofNat m.succ : ℤ) : R) * _ = ((Int.ofNat m : ℤ) : R) * _ + _
    simp only [Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one, Int.cast_natCast]
    ring
  zsmul_neg' m F := by
    ext n₁ n₂; change ((Int.negSucc m : ℤ) : R) * _ = -(((Int.ofNat m.succ : ℤ) : R) * _)
    simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one,
      Int.cast_natCast]; ring
  left_distrib F G H := by
    ext n₁ n₂
    change ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        F.coeff p.1 q.1 * (G.coeff p.2 q.2 + H.coeff p.2 q.2) =
      (∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        F.coeff p.1 q.1 * G.coeff p.2 q.2) +
      ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        F.coeff p.1 q.1 * H.coeff p.2 q.2
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib F G H := by
    ext n₁ n₂
    change ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        (F.coeff p.1 q.1 + G.coeff p.1 q.1) * H.coeff p.2 q.2 =
      (∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        F.coeff p.1 q.1 * H.coeff p.2 q.2) +
      ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        G.coeff p.1 q.1 * H.coeff p.2 q.2
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul F := by
    ext n₁ n₂
    change ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
      (0 : R) * F.coeff p.2 q.2 = 0
    simp
  mul_zero F := by
    ext n₁ n₂
    change ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
      F.coeff p.1 q.1 * (0 : R) = 0
    simp
  one_mul F := by
    ext n₁ n₂
    change ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
      (if p.1 = 0 ∧ q.1 = 0 then (1 : R) else 0) * F.coeff p.2 q.2 = F.coeff n₁ n₂
    rw [Finset.sum_eq_single (0, n₁)]
    · rw [Finset.sum_eq_single (0, n₂)]
      · simp
      · intro q hq hne; rw [Finset.mem_antidiagonal] at hq
        have hq1 : q.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
        simp [hq1]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n₂)) hnot
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [hp1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n₁)) hnot
  mul_one F := by
    ext n₁ n₂
    change ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
      F.coeff p.1 q.1 * (if p.2 = 0 ∧ q.2 = 0 then (1 : R) else 0) = F.coeff n₁ n₂
    rw [Finset.sum_eq_single (n₁, 0)]
    · rw [Finset.sum_eq_single (n₂, 0)]
      · simp
      · intro q hq hne; rw [Finset.mem_antidiagonal] at hq
        have hq2 : q.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
        simp [hq2]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n₂)) hnot
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      simp [hp2]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n₁)) hnot
  mul_comm F G := by
    ext n₁ n₂
    change ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        F.coeff p.1 q.1 * G.coeff p.2 q.2 =
      ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        G.coeff p.1 q.1 * F.coeff p.2 q.2
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  mul_assoc F G H := by
    ext n₁ n₂
    change ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        (∑ p' ∈ Finset.antidiagonal p.1, ∑ q' ∈ Finset.antidiagonal q.1,
          F.coeff p'.1 q'.1 * G.coeff p'.2 q'.2) * H.coeff p.2 q.2 =
      ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        F.coeff p.1 q.1 * (∑ p' ∈ Finset.antidiagonal p.2, ∑ q' ∈ Finset.antidiagonal q.2,
          G.coeff p'.1 q'.1 * H.coeff p'.2 q'.2)
    have hL : ∀ a b : ℕ, ∑ p ∈ Finset.antidiagonal a, ∑ q ∈ Finset.antidiagonal b,
        (∑ p' ∈ Finset.antidiagonal p.1, ∑ q' ∈ Finset.antidiagonal q.1,
          F.coeff p'.1 q'.1 * G.coeff p'.2 q'.2) * H.coeff p.2 q.2 =
        ∑ p ∈ Finset.antidiagonal a, ∑ p' ∈ Finset.antidiagonal p.1,
          ∑ q ∈ Finset.antidiagonal b, ∑ q' ∈ Finset.antidiagonal q.1,
            F.coeff p'.1 q'.1 * G.coeff p'.2 q'.2 * H.coeff p.2 q.2 := fun a b ↦ by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    have hR : ∀ a b : ℕ, ∑ p ∈ Finset.antidiagonal a, ∑ q ∈ Finset.antidiagonal b,
        F.coeff p.1 q.1 * (∑ p' ∈ Finset.antidiagonal p.2, ∑ q' ∈ Finset.antidiagonal q.2,
          G.coeff p'.1 q'.1 * H.coeff p'.2 q'.2) =
        ∑ p ∈ Finset.antidiagonal a, ∑ p' ∈ Finset.antidiagonal p.2,
          ∑ q ∈ Finset.antidiagonal b, ∑ q' ∈ Finset.antidiagonal q.2,
            F.coeff p.1 q.1 * (G.coeff p'.1 q'.1 * H.coeff p'.2 q'.2) := fun a b ↦ by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hL, hR]
    have hreidx : ∀ (m : ℕ) (φ : ℕ → ℕ → ℕ → R),
        ∑ p ∈ Finset.antidiagonal m, ∑ p' ∈ Finset.antidiagonal p.1, φ p'.1 p'.2 p.2 =
        ∑ p ∈ Finset.antidiagonal m, ∑ p' ∈ Finset.antidiagonal p.2, φ p.1 p'.1 p'.2 := by
      intro m φ; rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
        (fun x hx ↦ by simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
                       exact ⟨by omega, trivial⟩)
        (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
          have h1 : x₁.2.1 = x₂.2.1 := congrArg (fun z ↦ z.1.1) hEq
          have h2 : x₁.2.2 = x₂.2.2 := congrArg (fun z ↦ z.2.1) hEq
          have h3 : x₁.1.2 = x₂.1.2 := congrArg (fun z ↦ z.2.2) hEq
          exact Sigma.ext (Prod.ext (by omega) h3) (heq_of_eq (Prod.ext h1 h2)))
        (fun y hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
          exact ⟨⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩,
            by simp only [Finset.mem_sigma, Finset.mem_antidiagonal]; exact ⟨by omega, trivial⟩,
            Sigma.ext (Prod.ext rfl hy.2) (heq_of_eq rfl)⟩)
        (fun _ _ ↦ rfl)
    rw [hreidx n₁ (fun a b c ↦ ∑ q ∈ Finset.antidiagonal n₂, ∑ q' ∈ Finset.antidiagonal q.1,
      F.coeff a q'.1 * G.coeff b q'.2 * H.coeff c q.2)]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [hreidx n₂ (fun a b c ↦ F.coeff p.1 a * G.coeff p'.1 b * H.coeff p'.2 c)]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ mul_assoc _ _ _

/-- $R$-module structure on `BiEllipticExp R`. -/
instance instModule : Module R (BiEllipticExp R) where
  smul c F := ⟨fun n₁ n₂ ↦ c * F.coeff n₁ n₂⟩
  one_smul _ := by ext n₁ n₂; exact one_mul _
  mul_smul _ _ _ := by ext n₁ n₂; exact mul_assoc _ _ _
  smul_zero _ := by ext n₁ n₂; exact mul_zero _
  smul_add _ _ _ := by ext n₁ n₂; exact mul_add _ _ _
  add_smul _ _ _ := by ext n₁ n₂; exact add_mul _ _ _
  zero_smul _ := by ext n₁ n₂; exact zero_mul _

@[simp] theorem zero_coeff (n₁ n₂ : ℕ) : (0 : BiEllipticExp R).coeff n₁ n₂ = 0 := by rfl

@[simp] theorem one_coeff (n₁ n₂ : ℕ) :
    (1 : BiEllipticExp R).coeff n₁ n₂ = if n₁ = 0 ∧ n₂ = 0 then 1 else 0 := by rfl

@[simp] theorem add_coeff (F G : BiEllipticExp R) (n₁ n₂ : ℕ) :
    (F + G).coeff n₁ n₂ = F.coeff n₁ n₂ + G.coeff n₁ n₂ := by rfl

@[simp] theorem smul_coeff (c : R) (F : BiEllipticExp R) (n₁ n₂ : ℕ) :
    (c • F).coeff n₁ n₂ = c * F.coeff n₁ n₂ := by rfl

@[simp] theorem mul_coeff (F G : BiEllipticExp R) (n₁ n₂ : ℕ) :
    (F * G).coeff n₁ n₂ = ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
      F.coeff p.1 q.1 * G.coeff p.2 q.2 := by rfl

/-- Involution $\tau_1 \leftrightarrow \tau_2$ swapping bivariate Fourier indices. -/
def swap (F : BiEllipticExp R) : BiEllipticExp R := ⟨fun n₁ n₂ ↦ F.coeff n₂ n₁⟩

@[simp] theorem swap_coeff (F : BiEllipticExp R) (n₁ n₂ : ℕ) :
    F.swap.coeff n₁ n₂ = F.coeff n₂ n₁ := by rfl

@[simp] theorem swap_swap (F : BiEllipticExp R) : F.swap.swap = F := by ext n₁ n₂; rfl

theorem swap_add (F G : BiEllipticExp R) : (F + G).swap = F.swap + G.swap := by ext n₁ n₂; rfl

theorem swap_smul (c : R) (F : BiEllipticExp R) : (c • F).swap = c • F.swap := by ext n₁ n₂; rfl

theorem swap_one : (1 : BiEllipticExp R).swap = 1 := by
  ext n₁ n₂; simp only [swap_coeff, one_coeff, and_comm]

theorem swap_mul (F G : BiEllipticExp R) : (F * G).swap = F.swap * G.swap := by
  ext n₁ n₂; simp only [swap_coeff, mul_coeff]; rw [Finset.sum_comm]

end BiEllipticExp

end BiEllipticSpace

section BiEllipticMaps

namespace BiEllipticExp

/-- Symmetric subalgebra $\mathrm{Sym}^2$ of bivariate expansions fixed by $\tau_1 \leftrightarrow
\tau_2$. -/
def symBiEllipticSubmodule (R : Type*) [CommRing R] : Submodule R (BiEllipticExp R) where
  carrier := {F | F.swap = F}
  add_mem' {F G} hF hG := by
    change (F + G).swap = F + G; rw [swap_add, hF, hG]
  zero_mem' := by ext n₁ n₂; rfl
  smul_mem' c {F} hF := by
    change (c • F).swap = c • F; rw [swap_smul, hF]

/-- Closure of $\mathrm{Sym}^2$ under bivariate multiplication. -/
theorem symBiEllipticSubmodule_mul {R : Type*} [CommRing R] {F G : BiEllipticExp R}
    (hF : F ∈ symBiEllipticSubmodule R) (hG : G ∈ symBiEllipticSubmodule R) :
    F * G ∈ symBiEllipticSubmodule R := by
  change (F * G).swap = F * G; rw [swap_mul, hF, hG]

/-- Tensor product bilinear map $f \otimes g : M_k(\Gamma_1) \times M_k(\Gamma_1) \to
\mathrm{BiEllipticExp}$ with $(f \otimes g)(n_1, n_2) = c_f(n_1) c_g(n_2)$. -/
def ellipticTensor (R : Type*) [CommRing R] :
    EllipticModularExp R →ₗ[R] EllipticModularExp R →ₗ[R] BiEllipticExp R where
  toFun f :=
    { toFun := fun g ↦ ⟨fun n₁ n₂ ↦ f.coeff n₁ * g.coeff n₂⟩
      map_add' := fun g₁ g₂ ↦ by ext n₁ n₂; exact mul_add _ _ _
      map_smul' := fun c g ↦ by
        ext n₁ n₂; simp only [EllipticModularExp.smul_coeff, RingHom.id_apply, smul_coeff]; ring }
  map_add' f₁ f₂ := by ext g n₁ n₂; exact add_mul _ _ _
  map_smul' c f := by
    ext g n₁ n₂; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply, EllipticModularExp.smul_coeff, smul_coeff]; ring

/-- Right boundary evaluation $F \mapsto F(\tau_1, i\infty)$ with coefficient $n \mapsto c(n, 0)$.
-/
def evalRightZero (R : Type*) [CommRing R] : BiEllipticExp R →ₗ[R] EllipticModularExp R where
  toFun F := ⟨fun n ↦ F.coeff n 0⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl

/-- Left boundary evaluation $F \mapsto F(i\infty, \tau_2)$ with coefficient $n \mapsto c(0, n)$. -/
def evalLeftZero (R : Type*) [CommRing R] : BiEllipticExp R →ₗ[R] EllipticModularExp R where
  toFun F := ⟨fun n ↦ F.coeff 0 n⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl

variable {R : Type*} [CommRing R]

@[simp] theorem ellipticTensor_coeff (f g : EllipticModularExp R) (n₁ n₂ : ℕ) :
    (ellipticTensor R f g).coeff n₁ n₂ = f.coeff n₁ * g.coeff n₂ := by rfl

/-- Swap compatibility on tensors: $(f \otimes g)^{\mathrm{swap}} = g \otimes f$. -/
theorem ellipticTensor_swap (f g : EllipticModularExp R) :
    (ellipticTensor R f g).swap = ellipticTensor R g f := by
  ext n₁ n₂; exact mul_comm _ _

/-- Multiplicativity of tensor products: $(f_1 \otimes g_1)(f_2 \otimes g_2) =
(f_1 f_2) \otimes (g_1 g_2)$. -/
theorem ellipticTensor_mul (f₁ g₁ f₂ g₂ : EllipticModularExp R) :
    ellipticTensor R f₁ g₁ * ellipticTensor R f₂ g₂ =
      ellipticTensor R (f₁ * f₂) (g₁ * g₂) := by
  ext n₁ n₂
  simp only [mul_coeff, ellipticTensor_coeff, EllipticModularExp.mul_coeff,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Every diagonal tensor $f \otimes f$ lies in $\mathrm{Sym}^2$. -/
theorem ellipticTensor_self_mem_sym (f : EllipticModularExp R) :
    ellipticTensor R f f ∈ symBiEllipticSubmodule R :=
  ellipticTensor_swap f f

@[simp] theorem evalRightZero_coeff (F : BiEllipticExp R) (n : ℕ) :
    (evalRightZero R F).coeff n = F.coeff n 0 := by rfl

@[simp] theorem evalLeftZero_coeff (F : BiEllipticExp R) (n : ℕ) :
    (evalLeftZero R F).coeff n = F.coeff 0 n := by rfl

/-- Left boundary evaluation equals right boundary evaluation after swapping variables. -/
theorem evalLeftZero_eq_evalRightZero_swap (F : BiEllipticExp R) :
    evalLeftZero R F = evalRightZero R F.swap := by ext n; rfl

/-- Right boundary evaluation is multiplicative. -/
theorem evalRightZero_mul (F G : BiEllipticExp R) :
    evalRightZero R (F * G) = evalRightZero R F * evalRightZero R G := by
  ext n; simp [evalRightZero_coeff, mul_coeff, EllipticModularExp.mul_coeff]

/-- Analytic bivariate Fourier series evaluation
$F(\tau_1, \tau_2) = \sum_{n_1, n_2 \ge 0} c(n_1, n_2) e^{2\pi i (n_1 \tau_1 + n_2 \tau_2)}$. -/
noncomputable def eval (F : BiEllipticExp ℂ) (τ₁ τ₂ : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, F.coeff p.1 p.2 *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((p.1 : ℂ) * τ₁ + (p.2 : ℂ) * τ₂))

/-- Over an integral domain $R$, `BiEllipticExp R` has no zero divisors. -/
theorem mul_eq_zero_iff [IsDomain R] {F G : BiEllipticExp R} :
    F * G = 0 ↔ F = 0 ∨ G = 0 := by
  refine ⟨fun hmul ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  by_contra hboth; push Not at hboth; obtain ⟨hF, hG⟩ := hboth
  have hexMin : ∀ {P : ℕ → Prop}, (∃ n, P n) → ∃ n₀, P n₀ ∧ ∀ m < n₀, ¬ P m := by
    intro P ⟨n, hn⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : ∃ m < n, P m
      · obtain ⟨m, hm, hPm⟩ := hlt; exact ih m hm hPm
      · exact ⟨n, hn, fun m hm hPm ↦ hlt ⟨m, hm, hPm⟩⟩
  have hexF : ∃ n₁ : ℕ, ∃ n₂ : ℕ, F.coeff n₁ n₂ ≠ 0 := by
    by_contra h; push Not at h; exact hF (by ext n₁ n₂; exact h n₁ n₂)
  have hexG : ∃ n₁ : ℕ, ∃ n₂ : ℕ, G.coeff n₁ n₂ ≠ 0 := by
    by_contra h; push Not at h; exact hG (by ext n₁ n₂; exact h n₁ n₂)
  obtain ⟨a₁, ha₁_ex, ha₁_min'⟩ := hexMin hexF
  obtain ⟨a₂, ha_ne, ha₂_min'⟩ := hexMin ha₁_ex
  obtain ⟨b₁, hb₁_ex, hb₁_min'⟩ := hexMin hexG
  obtain ⟨b₂, hb_ne, hb₂_min'⟩ := hexMin hb₁_ex
  have ha₁_min : ∀ m₁ < a₁, ∀ m₂, F.coeff m₁ m₂ = 0 := fun m₁ hm₁ m₂ ↦ by
    by_contra hne; exact ha₁_min' m₁ hm₁ ⟨m₂, hne⟩
  have ha₂_min : ∀ m₂ < a₂, F.coeff a₁ m₂ = 0 := fun m₂ hm₂ ↦ by
    by_contra hne; exact ha₂_min' m₂ hm₂ hne
  have hb₁_min : ∀ m₁ < b₁, ∀ m₂, G.coeff m₁ m₂ = 0 := fun m₁ hm₁ m₂ ↦ by
    by_contra hne; exact hb₁_min' m₁ hm₁ ⟨m₂, hne⟩
  have hb₂_min : ∀ m₂ < b₂, G.coeff b₁ m₂ = 0 := fun m₂ hm₂ ↦ by
    by_contra hne; exact hb₂_min' m₂ hm₂ hne
  have hzero : (F * G).coeff (a₁ + b₁) (a₂ + b₂) = 0 := by rw [hmul]; rfl
  rw [mul_coeff, Finset.sum_eq_single (a₁, b₁)] at hzero
  · rw [Finset.sum_eq_single (a₂, b₂)] at hzero
    · exact mul_ne_zero ha_ne hb_ne hzero
    · intro q hq hne; rw [Finset.mem_antidiagonal] at hq
      by_cases hlt : q.1 < a₂
      · rw [ha₂_min q.1 hlt, zero_mul]
      · have hgt : q.2 < b₂ := by
          have hne1 : q.1 ≠ a₂ := fun heq ↦ hne (Prod.ext heq (by omega))
          omega
        rw [hb₂_min q.2 hgt, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : a₂ + b₂ = a₂ + b₂)) hnot
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hlt : p.1 < a₁
    · rw [ha₁_min p.1 hlt, zero_mul]
    · have hgt : p.2 < b₁ := by
        have hne1 : p.1 ≠ a₁ := fun heq ↦ hne (Prod.ext heq (by omega))
        omega
      rw [hb₁_min p.2 hgt, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a₁ + b₁ = a₁ + b₁)) hnot

end BiEllipticExp

end BiEllipticMaps

/-! ### 3. Witt Restriction Operator $W : M_k(\Gamma_2) \to \mathrm{Sym}^2(M_k(\Gamma_1))$ -/

section WittOperatorSection

/-- **Witt Restriction Operator** $W : M_k(\Gamma_2) \to \mathrm{Sym}^2(M_k(\Gamma_1))$,
computing the diagonal Fourier-coefficient convolution
$c_{n_1, n_2}(W f) = \sum_{r^2 \le 4 n_1 n_2} a(n_1, r/2, n_2)$. -/
def wittOperator (k : ℕ) (R : Type*) [CommRing R] :
    SiegelModularExp k R →ₗ[R] BiEllipticExp R where
  toFun f := ⟨fun n₁ n₂ ↦
    ∑ r ∈ koecherOffDiagRange n₁ n₂, f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩⟩
  map_add' f g := by ext n₁ n₂; exact Finset.sum_add_distrib
  map_smul' c f := by
    ext n₁ n₂; simp only [SiegelModularExp.smul_coeff, RingHom.id_apply, BiEllipticExp.smul_coeff]
    exact (Finset.mul_sum _ _ _).symm

/-- $W$ sends the constant unit $1 \in M_0(\Gamma_2)$ to $1 \in \mathrm{BiEllipticExp}$. -/
theorem wittOperator_one (R : Type*) [CommRing R] :
    wittOperator 0 R (SiegelModularExp.one R) = 1 := by
  ext n₁ n₂
  simp only [wittOperator, LinearMap.coe_mk, AddHom.coe_mk, BiEllipticExp.one_coeff,
    SiegelModularExp.one_coeff]
  by_cases h0 : n₁ = 0 ∧ n₂ = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp [KoecherSym2.ext_iff]
  · simp only [h0, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ : KoecherSym2) ≠ 0 := fun h ↦ h0
      ⟨by have h1 := congrArg KoecherSym2.n h
          rw [KoecherSym2.zero_n] at h1; exact Int.ofNat_eq_zero.mp h1,
       by have h2 := congrArg KoecherSym2.m h
          rw [KoecherSym2.zero_m] at h2; exact Int.ofNat_eq_zero.mp h2⟩
    simp [hne]

variable {k k₁ k₂ : ℕ} {R : Type*} [CommRing R]

@[simp] theorem wittOperator_coeff (f : SiegelModularExp k R) (n₁ n₂ : ℕ) :
    (wittOperator k R f).coeff n₁ n₂ =
      ∑ r ∈ koecherOffDiagRange n₁ n₂, f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ := by rfl

/-- **Involution Compatibility ($\tau_1 \leftrightarrow \tau_2$)**: $(W f)^{\mathrm{swap}} = W f$
for every weight $k$ and every $f \in M_k(\Gamma_2)$. -/
theorem wittOperator_swap (f : SiegelModularExp k R) :
    (wittOperator k R f).swap = wittOperator k R f := by
  ext n₁ n₂
  simp only [BiEllipticExp.swap_coeff, wittOperator_coeff]
  rw [koecherOffDiagRange_comm n₂ n₁]
  refine Finset.sum_bij (fun r _ ↦ -r)
    (fun r hr ↦ (neg_mem_koecherOffDiagRange_iff n₁ n₂ r).mpr hr)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun r hr ↦ ⟨-r, (neg_mem_koecherOffDiagRange_iff n₁ n₂ r).mpr hr, neg_neg r⟩)
    (fun r _ ↦ ?_)
  simpa only [neg_neg] using f.coeff_swap_neg ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩

/-- The image of $W$ lies inside the symmetric subalgebra $\mathrm{Sym}^2(M_k(\Gamma_1))$. -/
theorem wittOperator_mem_sym (f : SiegelModularExp k R) :
    wittOperator k R f ∈ BiEllipticExp.symBiEllipticSubmodule R :=
  wittOperator_swap f

/-- **Compatibility of $W$ with $\Phi$ (Right Boundary)**:
$(W f)(\tau_1, i\infty) = \Phi(f)(\tau_1)$. -/
theorem wittOperator_evalRightZero (f : SiegelModularExp k R) :
    BiEllipticExp.evalRightZero R (wittOperator k R f) = siegelPhiMap k R f := by
  ext n
  simp only [BiEllipticExp.evalRightZero_coeff, wittOperator_coeff, koecherOffDiagRange_zero_right,
    Finset.sum_singleton, siegelPhiMap_coeff]
  congr 1; ext <;> simp

/-- **Compatibility of $W$ with $\Phi$ (Left Boundary)**:
$(W f)(i\infty, \tau_2) = \Phi(f)(\tau_2)$. -/
theorem wittOperator_evalLeftZero (f : SiegelModularExp k R) :
    BiEllipticExp.evalLeftZero R (wittOperator k R f) = siegelPhiMap k R f := by
  rw [BiEllipticExp.evalLeftZero_eq_evalRightZero_swap, wittOperator_swap,
    wittOperator_evalRightZero]

/-- $W$ sends genus-$2$ cusp forms to bivariate forms vanishing on both boundary axes
$n_1 = 0$ and $n_2 = 0$. -/
theorem wittOperator_cuspidal_boundary {f : SiegelModularExp k R}
    (hf : f ∈ siegelCuspSubmodule k R) (n : ℕ) :
    (wittOperator k R f).coeff n 0 = 0 ∧ (wittOperator k R f).coeff 0 n = 0 := by
  rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker] at hf
  exact ⟨congrArg (fun g ↦ g.coeff n) ((wittOperator_evalRightZero f).trans hf),
    congrArg (fun g ↦ g.coeff n) ((wittOperator_evalLeftZero f).trans hf)⟩

/-- Compatibility of $W$ with Fourier--Jacobi projections:
$c_{n_1, n_2}(W f) = \sum_{r^2 \le 4 n_1 n_2} (\phi_{n_2} f)(n_1, r)$. -/
theorem wittOperator_eq_sum_fourierJacobi (f : SiegelModularExp k R) (n₁ n₂ : ℕ) :
    (wittOperator k R f).coeff n₁ n₂ =
      ∑ r ∈ koecherOffDiagRange n₁ n₂, (fourierJacobiProj k n₂ R f).coeff n₁ r := by
  simp only [wittOperator_coeff, fourierJacobiProj_coeff]

/-- **Odd-Weight Vanishing on $H_1$**: for odd weight $k$ (with $2$ a non-zero-divisor in $R$),
$W(f) = 0$ identically on the Humbert surface $H_1$. -/
theorem wittOperator_eq_zero_of_odd (hk : Odd k) (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (f : SiegelModularExp k R) : wittOperator k R f = 0 := by
  ext n₁ n₂; apply h2
  have hneg : ∑ r ∈ koecherOffDiagRange n₁ n₂, f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ =
      ∑ r ∈ koecherOffDiagRange n₁ n₂, f.coeff ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩ :=
    Finset.sum_bij (fun r _ ↦ -r)
      (fun r hr ↦ (neg_mem_koecherOffDiagRange_iff n₁ n₂ r).mpr hr)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun r hr ↦ ⟨-r, (neg_mem_koecherOffDiagRange_iff n₁ n₂ r).mpr hr, neg_neg r⟩)
      (fun r _ ↦ by simp)
  have hparity : ∀ r : ℤ,
      f.coeff ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩ = -f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ := fun r ↦ by
    have h := f.coeff_flipOffDiag ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩
    have hEq : (⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ : KoecherSym2).flipOffDiag = ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩ := by
      ext <;> simp
    rw [hEq, hk.neg_one_pow, neg_one_mul] at h; exact h
  simp only [wittOperator_coeff]
  calc 2 * ∑ r ∈ koecherOffDiagRange n₁ n₂, f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩
      = (∑ r ∈ koecherOffDiagRange n₁ n₂, f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩) +
        (∑ r ∈ koecherOffDiagRange n₁ n₂, f.coeff ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩) := by
          rw [← hneg, two_mul]
    _ = ∑ r ∈ koecherOffDiagRange n₁ n₂,
          (f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ + f.coeff ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩) :=
          Finset.sum_add_distrib.symm
    _ = 0 := Finset.sum_eq_zero fun r _ ↦ by rw [hparity r, add_neg_cancel]

/-- **Analytic Diagonal Restriction Theorem**: for any $f \in M_k(\Gamma_2, \mathbb{C})$ whose
Fourier series is absolutely summable at $\mathrm{diag}(\tau_1, \tau_2)$,
$f(\mathrm{diag}(\tau_1, \tau_2)) = (W f)(\tau_1, \tau_2)$. -/
theorem eval_wittUpperHalfEmbed (f : SiegelModularExp k ℂ) (τ₁ τ₂ : ℂ)
    (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im)
    (hsumm : Summable fun T : KoecherSym2 ↦
      f.coeff T * koecherExp T (wittUpperHalfEmbed τ₁ τ₂ h₁ h₂)) :
    f.eval (wittUpperHalfEmbed τ₁ τ₂ h₁ h₂) = (wittOperator k ℂ f).eval τ₁ τ₂ := by
  rw [SiegelModularExp.eval_eq]; unfold BiEllipticExp.eval
  let π : KoecherSym2 → ℕ × ℕ := fun T ↦ (T.n.toNat, T.m.toNat)
  rw [← (hsumm.hasSum.tsum_fiberwise π).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hfiber : ∀ T : π ⁻¹' {p},
      f.coeff T.val * koecherExp T.val (wittUpperHalfEmbed τ₁ τ₂ h₁ h₂) =
      if T.val.IsPosSemidef then
        f.coeff T.val *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((p.1 : ℂ) * τ₁ + (p.2 : ℂ) * τ₂))
      else 0 := fun ⟨T, hT⟩ ↦ by
    have hT' : π T = p := hT
    by_cases hpsd : T.IsPosSemidef
    · have hpsd' := (KoecherSym2.isPosSemidef_iff T).mp hpsd
      have hn : (T.n : ℂ) = (p.1 : ℂ) := by
        have h1 : T.n.toNat = p.1 := congrArg Prod.fst hT'
        exact_mod_cast (Int.toNat_of_nonneg hpsd'.1).symm.trans (congrArg Int.ofNat h1)
      have hm : (T.m : ℂ) = (p.2 : ℂ) := by
        have h2 : T.m.toNat = p.2 := congrArg Prod.snd hT'
        exact_mod_cast (Int.toNat_of_nonneg hpsd'.2.1).symm.trans (congrArg Int.ofNat h2)
      simp only [hpsd, ↓reduceIte, wittUpperHalfEmbed, koecherExp_diag, hn, hm]
      congr 1; rw [← Complex.exp_add]; congr 1; ring
    · simp only [hpsd, ↓reduceIte, f.support_psd T hpsd, zero_mul]
  simp_rw [hfiber]
  let emb : ℤ → π ⁻¹' {p} := fun r ↦
    ⟨⟨(p.1 : ℤ), r, (p.2 : ℤ)⟩, Prod.ext (Int.toNat_natCast p.1) (Int.toNat_natCast p.2)⟩
  rw [tsum_eq_sum (s := (koecherOffDiagRange p.1 p.2).image emb)]
  · rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ congrArg (fun x ↦ x.val.r) h),
      wittOperator_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hpsd : (⟨(p.1 : ℤ), r, (p.2 : ℤ)⟩ : KoecherSym2).IsPosSemidef :=
      (KoecherSym2.isPosSemidef_iff _).mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _,
        by rw [KoecherSym2.disc_eq]; linarith [(mem_koecherOffDiagRange_iff p.1 p.2 r).mp hr]⟩
    simp [emb, hpsd]
  · rintro ⟨T, hT⟩ hnot
    have hT' : π T = p := hT
    split_ifs with hpsd
    · exfalso; apply hnot
      have hpsd' := (KoecherSym2.isPosSemidef_iff T).mp hpsd
      have h1 : T.n.toNat = p.1 := congrArg Prod.fst hT'
      have h2 : T.m.toNat = p.2 := congrArg Prod.snd hT'
      have hTn : T.n = (p.1 : ℤ) := by rw [← h1, Int.toNat_of_nonneg hpsd'.1]
      have hTm : T.m = (p.2 : ℤ) := by rw [← h2, Int.toNat_of_nonneg hpsd'.2.1]
      have hr : T.r ∈ koecherOffDiagRange p.1 p.2 := by
        rw [mem_koecherOffDiagRange_iff]
        have hd := hpsd'.2.2; rw [KoecherSym2.disc_eq, hTn, hTm] at hd; linarith
      refine Finset.mem_image.mpr ⟨T.r, hr, Subtype.ext ?_⟩
      ext <;> simp [emb, hTn, hTm]
    · rfl

end WittOperatorSection

/-! ### 4. Higher $z$-Taylor Moments, Kernel of $W$, Humbert Surface $H_1$, and $\chi_{10}$ -/

section HumbertSurfaceAndKernel

/-- The $j$-th $z$-Taylor moment along the Humbert surface $H_1 = \{z = 0\}$:
$(\partial_z^{(j)} f)(n_1, n_2) = \sum_{r^2 \le 4 n_1 n_2} r^j a(n_1, r/2, n_2)$. -/
def humbertTaylorCoeff (j k : ℕ) (R : Type*) [CommRing R] :
    SiegelModularExp k R →ₗ[R] BiEllipticExp R where
  toFun f := ⟨fun n₁ n₂ ↦
    ∑ r ∈ koecherOffDiagRange n₁ n₂, (r : R) ^ j * f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩⟩
  map_add' f g := by
    ext n₁ n₂; simp only [SiegelModularExp.add_coeff, BiEllipticExp.add_coeff, mul_add]
    exact Finset.sum_add_distrib
  map_smul' c f := by
    ext n₁ n₂; simp only [SiegelModularExp.smul_coeff, RingHom.id_apply, BiEllipticExp.smul_coeff,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- The $0$-th Humbert Taylor moment coincides with the Witt operator $W$. -/
theorem humbertTaylorCoeff_zero (k : ℕ) (R : Type*) [CommRing R] :
    humbertTaylorCoeff 0 k R = wittOperator k R := by
  ext f n₁ n₂; simp [humbertTaylorCoeff, wittOperator]

/-- Kernel $\ker(W) \subseteq M_k(\Gamma_2)$ of the Witt restriction operator (forms vanishing
identically on the Humbert surface $H_1$). -/
def wittKernel (k : ℕ) (R : Type*) [CommRing R] : Submodule R (SiegelModularExp k R) :=
  LinearMap.ker (wittOperator k R)

/-- Every form in $\ker(W)$ is a genus-$2$ cusp form: $\ker(W) \subseteq S_k(\Gamma_2)$. -/
theorem wittKernel_le_cuspSubmodule (k : ℕ) (R : Type*) [CommRing R] :
    wittKernel k R ≤ siegelCuspSubmodule k R := by
  intro f hf
  rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker, ← wittOperator_evalRightZero]
  rw [wittKernel, LinearMap.mem_ker] at hf
  rw [hf, map_zero]

variable {j k k₁ k₂ : ℕ} {R : Type*} [CommRing R]

@[simp] theorem humbertTaylorCoeff_coeff (j : ℕ) (f : SiegelModularExp k R) (n₁ n₂ : ℕ) :
    (humbertTaylorCoeff j k R f).coeff n₁ n₂ =
      ∑ r ∈ koecherOffDiagRange n₁ n₂, (r : R) ^ j * f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ := by rfl

/-- Involution parity of the $j$-th Humbert Taylor moment:
$(\partial_z^{(j)} f)^{\mathrm{swap}} = (-1)^j \partial_z^{(j)} f$. -/
theorem humbertTaylorCoeff_swap (j : ℕ) (f : SiegelModularExp k R) :
    (humbertTaylorCoeff j k R f).swap = (-1 : R) ^ j • humbertTaylorCoeff j k R f := by
  ext n₁ n₂
  simp only [BiEllipticExp.swap_coeff, BiEllipticExp.smul_coeff, humbertTaylorCoeff_coeff,
    Finset.mul_sum]
  rw [koecherOffDiagRange_comm n₂ n₁]
  refine Finset.sum_bij (fun r _ ↦ -r)
    (fun r hr ↦ (neg_mem_koecherOffDiagRange_iff n₁ n₂ r).mpr hr)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun r hr ↦ ⟨-r, (neg_mem_koecherOffDiagRange_iff n₁ n₂ r).mpr hr, neg_neg r⟩)
    (fun r _ ↦ ?_)
  have hsw : f.coeff ⟨(n₂ : ℤ), r, (n₁ : ℤ)⟩ = f.coeff ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩ := by
    simpa only [neg_neg] using f.coeff_swap_neg ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩
  have hpow : ((-r : ℤ) : R) ^ j = (-1 : R) ^ j * (r : R) ^ j := by
    rw [Int.cast_neg, neg_eq_neg_one_mul, mul_pow]
  rw [hsw, hpow, ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp

/-- **Automatic Order-$\ge 2$ Vanishing for Even Weight**: if $k$ is even, $j$ is odd, and $2$ is
a non-zero-divisor in $R$, then $\partial_z^{(j)} f = 0$. -/
theorem humbertTaylorCoeff_parity_vanish (hk : Even k) (hj : Odd j)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) (f : SiegelModularExp k R) :
    humbertTaylorCoeff j k R f = 0 := by
  ext n₁ n₂; apply h2
  have hneg : ∑ r ∈ koecherOffDiagRange n₁ n₂, (r : R) ^ j * f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ =
      ∑ r ∈ koecherOffDiagRange n₁ n₂, ((-r : ℤ) : R) ^ j * f.coeff ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩ :=
    Finset.sum_bij (fun r _ ↦ -r)
      (fun r hr ↦ (neg_mem_koecherOffDiagRange_iff n₁ n₂ r).mpr hr)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun r hr ↦ ⟨-r, (neg_mem_koecherOffDiagRange_iff n₁ n₂ r).mpr hr, neg_neg r⟩)
      (fun r _ ↦ by simp)
  have hterm : ∀ r : ℤ,
      ((-r : ℤ) : R) ^ j * f.coeff ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩ =
      -((r : R) ^ j * f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩) := fun r ↦ by
    have hf := f.coeff_flipOffDiag ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩
    have hEq : (⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ : KoecherSym2).flipOffDiag = ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩ := by
      ext <;> simp
    rw [hEq, hk.neg_one_pow, one_mul] at hf
    rw [hf, Int.cast_neg, neg_eq_neg_one_mul, mul_pow, hj.neg_one_pow]; ring
  simp only [humbertTaylorCoeff_coeff]
  calc 2 * ∑ r ∈ koecherOffDiagRange n₁ n₂, (r : R) ^ j * f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩
      = (∑ r ∈ koecherOffDiagRange n₁ n₂, (r : R) ^ j * f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩) +
        (∑ r ∈ koecherOffDiagRange n₁ n₂,
          ((-r : ℤ) : R) ^ j * f.coeff ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩) := by rw [← hneg, two_mul]
    _ = ∑ r ∈ koecherOffDiagRange n₁ n₂,
          ((r : R) ^ j * f.coeff ⟨(n₁ : ℤ), r, (n₂ : ℤ)⟩ +
           ((-r : ℤ) : R) ^ j * f.coeff ⟨(n₁ : ℤ), -r, (n₂ : ℤ)⟩) := Finset.sum_add_distrib.symm
    _ = 0 := Finset.sum_eq_zero fun r _ ↦ by rw [hterm r, add_neg_cancel]

/-- **Exact Leibniz Rule along the Humbert Surface $H_1$**:
$\partial_z^{(j)}(f \cdot g) = \sum_{i=0}^j \binom{j}{i} \partial_z^{(i)}(f) \cdot
\partial_z^{(j-i)}(g)$. -/
theorem humbertTaylorCoeff_mul (j : ℕ) (f : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R) :
    humbertTaylorCoeff j (k₁ + k₂) R (f.mul g) =
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : R) • (humbertTaylorCoeff i k₁ R f * humbertTaylorCoeff (j - i) k₂ R g) := by
  ext n₁ n₂
  have hsum_coeff : ∀ (s : Finset ℕ) (F : ℕ → BiEllipticExp R),
      (∑ i ∈ s, F i).coeff n₁ n₂ = ∑ i ∈ s, (F i).coeff n₁ n₂ := fun s F ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, BiEllipticExp.add_coeff, ih]
  rw [hsum_coeff]
  simp only [humbertTaylorCoeff_coeff, SiegelModularExp.mul_coeff, BiEllipticExp.smul_coeff,
    BiEllipticExp.mul_coeff, Finset.mul_sum, Finset.sum_mul]
  have hRHS_swap :
      (∑ i ∈ Finset.range (j + 1), ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        ∑ r₂ ∈ koecherOffDiagRange p.2 q.2, ∑ r₁ ∈ koecherOffDiagRange p.1 q.1,
          (j.choose i : R) *
            ((r₁ : R) ^ i * f.coeff ⟨(p.1 : ℤ), r₁, (q.1 : ℤ)⟩ *
              ((r₂ : R) ^ (j - i) * g.coeff ⟨(p.2 : ℤ), r₂, (q.2 : ℤ)⟩))) =
      ∑ p ∈ Finset.antidiagonal n₁, ∑ q ∈ Finset.antidiagonal n₂,
        ∑ r₁ ∈ koecherOffDiagRange p.1 q.1, ∑ r₂ ∈ koecherOffDiagRange p.2 q.2,
          ((r₁ + r₂ : ℤ) : R) ^ j *
            (f.coeff ⟨(p.1 : ℤ), r₁, (q.1 : ℤ)⟩ * g.coeff ⟨(p.2 : ℤ), r₂, (q.2 : ℤ)⟩) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
    trans ∑ r₂ ∈ koecherOffDiagRange p.2 q.2, ∑ r₁ ∈ koecherOffDiagRange p.1 q.1,
      ((r₁ + r₂ : ℤ) : R) ^ j *
        (f.coeff ⟨(p.1 : ℤ), r₁, (q.1 : ℤ)⟩ * g.coeff ⟨(p.2 : ℤ), r₂, (q.2 : ℤ)⟩)
    · refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Int.cast_add, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_comm
  rw [hRHS_swap]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ ↦
      ⟨⟨⟨(x.2.n.toNat, n₁ - x.2.n.toNat), (x.2.m.toNat, n₂ - x.2.m.toNat)⟩, x.2.r⟩, x.1 - x.2.r⟩)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, mem_koecherOffDiagRange_iff, mem_koecherDecompFinset_iff] at hx
    obtain ⟨_, hS1, hS2⟩ := hx
    rw [KoecherSym2.isPosSemidef_iff] at hS1 hS2
    have hn1 := hS1.1; have hm1 := hS1.2.1; have hn2 := hS2.1; have hm2 := hS2.2.1
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, mem_koecherOffDiagRange_iff,
      KoecherSym2.sub_n, KoecherSym2.sub_m] at hn2 hm2 ⊢
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · have hd1 := hS1.2.2; rw [KoecherSym2.disc_eq] at hd1
      rw [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hm1]; linarith
    · have hd2 := hS2.2.2
      simp only [KoecherSym2.disc_eq, KoecherSym2.sub_n, KoecherSym2.sub_r,
        KoecherSym2.sub_m] at hd2
      have hcast1 : ((n₁ - x.2.n.toNat : ℕ) : ℤ) = (n₁ : ℤ) - x.2.n := by omega
      have hcast2 : ((n₂ - x.2.m.toNat : ℕ) : ℤ) = (n₂ : ℤ) - x.2.m := by omega
      rw [hcast1, hcast2]; linarith
  · intro x₁ hx₁ x₂ hx₂ hEq
    simp only [Finset.mem_sigma, mem_koecherDecompFinset_iff] at hx₁ hx₂
    have h1 := (KoecherSym2.isPosSemidef_iff _).mp hx₁.2.1
    have h2 := (KoecherSym2.isPosSemidef_iff _).mp hx₂.2.1
    have hn : x₁.2.n.toNat = x₂.2.n.toNat := congrArg (fun z ↦ z.1.1.1.1) hEq
    have hm : x₁.2.m.toNat = x₂.2.m.toNat := congrArg (fun z ↦ z.1.1.2.1) hEq
    have hr1 : x₁.2.r = x₂.2.r := congrArg (fun z ↦ z.1.2) hEq
    have hr2 : x₁.1 - x₁.2.r = x₂.1 - x₂.2.r := congrArg (fun z ↦ z.2) hEq
    have hS : x₁.2 = x₂.2 := by
      have := h1.1; have := h1.2.1; have := h2.1; have := h2.2.1
      ext <;> omega
    exact Sigma.ext (by omega) (heq_of_eq hS)
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, mem_koecherOffDiagRange_iff] at hy
    obtain ⟨⟨⟨hp, hq⟩, hr1⟩, hr2⟩ := hy
    let S₁ : KoecherSym2 := ⟨(y.1.1.1.1 : ℤ), y.1.2, (y.1.1.2.1 : ℤ)⟩
    let S₂ : KoecherSym2 := ⟨(y.1.1.1.2 : ℤ), y.2, (y.1.1.2.2 : ℤ)⟩
    have hS1 : S₁.IsPosSemidef :=
      (KoecherSym2.isPosSemidef_iff _).mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _,
        by rw [KoecherSym2.disc_eq]; simp only [S₁]; linarith⟩
    have hS2 : S₂.IsPosSemidef :=
      (KoecherSym2.isPosSemidef_iff _).mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _,
        by rw [KoecherSym2.disc_eq]; simp only [S₂]; linarith⟩
    have hsum : (S₁ + S₂).IsPosSemidef := KoecherSym2.IsPosSemidef.add hS1 hS2
    have hsum_eq : S₁ + S₂ = ⟨(n₁ : ℤ), y.1.2 + y.2, (n₂ : ℤ)⟩ := by
      ext <;> simp [S₁, S₂] <;> omega
    have hsub_eq : (⟨(n₁ : ℤ), y.1.2 + y.2, (n₂ : ℤ)⟩ : KoecherSym2) - S₁ = S₂ := by
      rw [← hsum_eq, add_sub_cancel_left]
    refine ⟨⟨y.1.2 + y.2, S₁⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_koecherOffDiagRange_iff, mem_koecherDecompFinset_iff]
      refine ⟨?_, hS1, by rwa [hsub_eq]⟩
      have hd := ((KoecherSym2.isPosSemidef_iff _).mp hsum).2.2
      rw [hsum_eq, KoecherSym2.disc_eq] at hd; linarith
    · refine Sigma.ext (Sigma.ext (Sigma.ext
        (Prod.ext (Int.toNat_natCast _) (by dsimp only [S₁]; rw [Int.toNat_natCast]; omega))
        (heq_of_eq (Prod.ext (Int.toNat_natCast _)
          (by dsimp only [S₁]; rw [Int.toNat_natCast]; omega))))
        (heq_of_eq rfl)) (heq_of_eq (by dsimp only [S₁]; omega))
  · intro x hx
    simp only [Finset.mem_sigma, mem_koecherDecompFinset_iff] at hx
    obtain ⟨_, hS1, hS2⟩ := hx
    rw [KoecherSym2.isPosSemidef_iff] at hS1 hS2
    simp only [KoecherSym2.sub_n, KoecherSym2.sub_m] at hS2
    have hSn : (x.2.n.toNat : ℤ) = x.2.n := Int.toNat_of_nonneg hS1.1
    have hSm : (x.2.m.toNat : ℤ) = x.2.m := Int.toNat_of_nonneg hS1.2.1
    have hTSn : ((n₁ - x.2.n.toNat : ℕ) : ℤ) = (n₁ : ℤ) - x.2.n := by
      have := hS1.1; have := hS2.1; omega
    have hTSm : ((n₂ - x.2.m.toNat : ℕ) : ℤ) = (n₂ : ℤ) - x.2.m := by
      have := hS1.2.1; have := hS2.2.1; omega
    have hS_eq : (⟨(x.2.n.toNat : ℤ), x.2.r, (x.2.m.toNat : ℤ)⟩ : KoecherSym2) = x.2 := by
      ext <;> simp [hSn, hSm]
    have hTS_eq : (⟨((n₁ - x.2.n.toNat : ℕ) : ℤ), x.1 - x.2.r,
        ((n₂ - x.2.m.toNat : ℕ) : ℤ)⟩ : KoecherSym2) =
        (⟨(n₁ : ℤ), x.1, (n₂ : ℤ)⟩ : KoecherSym2) - x.2 := by ext <;> simp [hTSn, hTSm]
    simp only [add_sub_cancel, hS_eq, hTS_eq]

/-- **Multiplicativity of the Witt Operator**: $W(f \cdot g) = W(f) \cdot W(g)$. -/
theorem wittOperator_mul (f : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R) :
    wittOperator (k₁ + k₂) R (f.mul g) = wittOperator k₁ R f * wittOperator k₂ R g := by
  have h := humbertTaylorCoeff_mul 0 f g
  simpa only [zero_add, humbertTaylorCoeff_zero, Finset.range_one, Finset.sum_singleton,
    Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_zero] using h

/-- Ideal closure of $\ker(W)$: if $f \in \ker(W)$, then $f \cdot g \in \ker(W)$. -/
theorem wittKernel_mul_left {f : SiegelModularExp k₁ R} (hf : f ∈ wittKernel k₁ R)
    (g : SiegelModularExp k₂ R) : f.mul g ∈ wittKernel (k₁ + k₂) R := by
  rw [wittKernel, LinearMap.mem_ker, wittOperator_mul]
  rw [wittKernel, LinearMap.mem_ker] at hf
  rw [hf, zero_mul]

/-- Right ideal closure of $\ker(W)$: if $g \in \ker(W)$, then $f \cdot g \in \ker(W)$. -/
theorem wittKernel_mul_right (f : SiegelModularExp k₁ R) {g : SiegelModularExp k₂ R}
    (hg : g ∈ wittKernel k₂ R) : f.mul g ∈ wittKernel (k₁ + k₂) R := by
  rw [wittKernel, LinearMap.mem_ker, wittOperator_mul]
  rw [wittKernel, LinearMap.mem_ker] at hg
  rw [hg, mul_zero]

/-- **Igusa Quadratic Leading-Term Factorization**: if $f \in \ker(W)$ and $\partial_z^{(1)} f = 0$,
then $\partial_z^{(2)}(f \cdot h) = \partial_z^{(2)}(f) \cdot W(h)$ for every $h \in M_{k_2}$. -/
theorem humbertTaylorCoeff_two_of_ker {f : SiegelModularExp k₁ R}
    (hf0 : f ∈ wittKernel k₁ R) (hf1 : humbertTaylorCoeff 1 k₁ R f = 0)
    (h : SiegelModularExp k₂ R) :
    humbertTaylorCoeff 2 (k₁ + k₂) R (f.mul h) =
      humbertTaylorCoeff 2 k₁ R f * wittOperator k₂ R h := by
  rw [humbertTaylorCoeff_mul 2 f h]
  have hsum : Finset.range 3 = {0, 1, 2} := by decide
  rw [hsum, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  have hf0' : wittOperator k₁ R f = 0 := hf0
  simp [humbertTaylorCoeff_zero, hf0', hf1]

/-- Over an integral domain $R$, graded multiplication on `SiegelModularExp` has no zero divisors
(guaranteeing uniqueness of quotients in $\chi_{10}$-divisibility). -/
theorem SiegelModularExp.mul_eq_zero_iff [IsDomain R] {f : SiegelModularExp k₁ R}
    {g : SiegelModularExp k₂ R} : f.mul g = 0 ↔ f = 0 ∨ g = 0 := by
  refine ⟨fun hmul ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl <;> (ext T; simp [SiegelModularExp.mul_coeff])⟩
  by_contra hboth; push Not at hboth; obtain ⟨hf, hg⟩ := hboth
  have hexMinNat : ∀ {P : ℕ → Prop}, (∃ n, P n) → ∃ n₀, P n₀ ∧ ∀ m < n₀, ¬ P m := by
    intro P ⟨n, hn⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : ∃ m < n, P m
      · obtain ⟨m, hm, hPm⟩ := hlt; exact ih m hm hPm
      · exact ⟨n, hn, fun m hm hPm ↦ hlt ⟨m, hm, hPm⟩⟩
  have hexMinInt : ∀ (s : Finset ℤ) (P : ℤ → Prop), (∃ r ∈ s, P r) →
      ∃ r₀ ∈ s, P r₀ ∧ ∀ r ∈ s, P r → r₀ ≤ r := by
    intro s P
    induction s using Finset.cons_induction with
    | empty => rintro ⟨_, h, _⟩; exact absurd h (Finset.notMem_empty _)
    | cons x t hx ih =>
      rintro ⟨r, hr, hPr⟩
      by_cases hex : ∃ y ∈ t, P y
      · obtain ⟨r₀, hr₀t, hPr₀, hmin⟩ := ih hex
        by_cases hPx : P x
        · by_cases hle : x ≤ r₀
          · refine ⟨x, Finset.mem_cons_self _ _, hPx, fun y hy hPy ↦ ?_⟩
            rcases Finset.mem_cons.mp hy with rfl | hyt
            · exact le_rfl
            · exact hle.trans (hmin y hyt hPy)
          · refine ⟨r₀, Finset.mem_cons_of_mem hr₀t, hPr₀, fun y hy hPy ↦ ?_⟩
            rcases Finset.mem_cons.mp hy with rfl | hyt
            · omega
            · exact hmin y hyt hPy
        · refine ⟨r₀, Finset.mem_cons_of_mem hr₀t, hPr₀, fun y hy hPy ↦ ?_⟩
          rcases Finset.mem_cons.mp hy with rfl | hyt
          · exact absurd hPy hPx
          · exact hmin y hyt hPy
      · rcases Finset.mem_cons.mp hr with rfl | hrt
        · refine ⟨r, Finset.mem_cons_self _ _, hPr, fun y hy hPy ↦ ?_⟩
          rcases Finset.mem_cons.mp hy with rfl | hyt
          · exact le_rfl
          · exact absurd ⟨y, hyt, hPy⟩ hex
        · exact absurd ⟨r, hrt, hPr⟩ hex
  have lexMin : ∀ {k : ℕ} (φ : SiegelModularExp k R), φ ≠ 0 →
      ∃ T₀ : KoecherSym2, T₀.IsPosSemidef ∧ φ.coeff T₀ ≠ 0 ∧
        ∀ S : KoecherSym2, φ.coeff S ≠ 0 →
          T₀.trace < S.trace ∨ (T₀.trace = S.trace ∧ T₀.n < S.n) ∨
          (T₀.trace = S.trace ∧ T₀.n = S.n ∧ T₀.r ≤ S.r) := by
    intro k φ hφ
    have hexTr : ∃ N : ℕ, ∃ T : KoecherSym2,
        T.IsPosSemidef ∧ T.trace = (N : ℤ) ∧ φ.coeff T ≠ 0 := by
      by_contra h; push Not at h; apply hφ; ext T
      by_cases hpsd : T.IsPosSemidef
      · have hpsd' := (KoecherSym2.isPosSemidef_iff T).mp hpsd
        have htr : 0 ≤ T.trace := by rw [KoecherSym2.trace_eq]; exact add_nonneg hpsd'.1 hpsd'.2.1
        exact h T.trace.toNat T hpsd (Int.toNat_of_nonneg htr).symm
      · exact φ.support_psd T hpsd
    obtain ⟨N, hN_spec, hN_min⟩ := hexMinNat hexTr
    have hexN : ∃ a : ℕ, ∃ T : KoecherSym2, T.IsPosSemidef ∧ T.trace = (N : ℤ) ∧
        T.n = (a : ℤ) ∧ φ.coeff T ≠ 0 := by
      obtain ⟨T, hpsd, htr, hne⟩ := hN_spec
      have hpsd' := (KoecherSym2.isPosSemidef_iff T).mp hpsd
      exact ⟨T.n.toNat, T, hpsd, htr, (Int.toNat_of_nonneg hpsd'.1).symm, hne⟩
    obtain ⟨a, ha_spec, ha_min⟩ := hexMinNat hexN
    have hexR : ∃ r ∈ koecherOffDiagRange a (N - a),
        φ.coeff ⟨(a : ℤ), r, ((N - a : ℕ) : ℤ)⟩ ≠ 0 := by
      obtain ⟨T, hpsd, htr, hn, hne⟩ := ha_spec
      have hpsd' := (KoecherSym2.isPosSemidef_iff T).mp hpsd
      have hm : T.m = ((N - a : ℕ) : ℤ) := by
        have := hpsd'.2.1; rw [KoecherSym2.trace_eq] at htr; omega
      have hr : T.r ∈ koecherOffDiagRange a (N - a) := by
        rw [mem_koecherOffDiagRange_iff]; have hd := hpsd'.2.2
        rw [KoecherSym2.disc_eq, hn, hm] at hd; linarith
      have hTeq : (⟨(a : ℤ), T.r, ((N - a : ℕ) : ℤ)⟩ : KoecherSym2) = T :=
        KoecherSym2.ext hn.symm rfl hm.symm
      exact ⟨T.r, hr, by rwa [hTeq]⟩
    obtain ⟨r₀, hr₀_in, hr₀_ne, hr₀_min⟩ := hexMinInt _ _ hexR
    let T₀ : KoecherSym2 := ⟨(a : ℤ), r₀, ((N - a : ℕ) : ℤ)⟩
    have ha_le : a ≤ N := by
      obtain ⟨T, hpsd, htr, hn, _⟩ := ha_spec
      have := ((KoecherSym2.isPosSemidef_iff T).mp hpsd).2.1
      rw [KoecherSym2.trace_eq] at htr; omega
    have hT₀_tr : T₀.trace = (N : ℤ) := by rw [KoecherSym2.trace_eq]; dsimp only [T₀]; omega
    have hT₀_psd : T₀.IsPosSemidef :=
      (KoecherSym2.isPosSemidef_iff _).mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, by
        rw [KoecherSym2.disc_eq]; dsimp only [T₀]
        linarith [(mem_koecherOffDiagRange_iff a (N - a) r₀).mp hr₀_in]⟩
    refine ⟨T₀, hT₀_psd, hr₀_ne, fun S hSne ↦ ?_⟩
    have hSpsd : S.IsPosSemidef := by
      by_contra hnot; exact hSne (φ.support_psd S hnot)
    have hSpsd' := (KoecherSym2.isPosSemidef_iff S).mp hSpsd
    have hStr_ge : (N : ℤ) ≤ S.trace := by
      have htr0 : 0 ≤ S.trace := by rw [KoecherSym2.trace_eq]; exact add_nonneg hSpsd'.1 hSpsd'.2.1
      by_contra hlt; push Not at hlt
      exact hN_min S.trace.toNat (by omega) ⟨S, hSpsd, (Int.toNat_of_nonneg htr0).symm, hSne⟩
    rcases lt_or_eq_of_le (hT₀_tr ▸ hStr_ge) with hlt | heq_tr
    · exact Or.inl hlt
    · have hSn_ge : (a : ℤ) ≤ S.n := by
        by_contra hlt; push Not at hlt
        exact ha_min S.n.toNat (by omega)
          ⟨S, hSpsd, hT₀_tr ▸ heq_tr.symm, (Int.toNat_of_nonneg hSpsd'.1).symm, hSne⟩
      rcases lt_or_eq_of_le (show T₀.n ≤ S.n from hSn_ge) with hlt_n | heq_n
      · exact Or.inr (Or.inl ⟨heq_tr, hlt_n⟩)
      · refine Or.inr (Or.inr ⟨heq_tr, heq_n, ?_⟩)
        have hSm : S.m = ((N - a : ℕ) : ℤ) := by
          have := hSpsd'.2.1; rw [KoecherSym2.trace_eq, KoecherSym2.trace_eq] at heq_tr
          dsimp only [T₀] at heq_tr heq_n; omega
        have hSr_in : S.r ∈ koecherOffDiagRange a (N - a) := by
          rw [mem_koecherOffDiagRange_iff]
          have hd := hSpsd'.2.2; rw [KoecherSym2.disc_eq, ← heq_n, hSm] at hd
          dsimp only [T₀] at hd; linarith
        have hSeq : (⟨(a : ℤ), S.r, ((N - a : ℕ) : ℤ)⟩ : KoecherSym2) = S :=
          KoecherSym2.ext heq_n rfl hSm.symm
        exact hr₀_min S.r hSr_in (by rwa [hSeq])
  obtain ⟨S₀, hS₀psd, hS₀ne, hS₀min⟩ := lexMin f hf
  obtain ⟨T₀, hT₀psd, hT₀ne, hT₀min⟩ := lexMin g hg
  have hzero : (f.mul g).coeff (S₀ + T₀) = 0 := by rw [hmul]; rfl
  rw [SiegelModularExp.mul_coeff, Finset.sum_eq_single S₀] at hzero
  · rw [add_sub_cancel_left] at hzero; exact mul_ne_zero hS₀ne hT₀ne hzero
  · intro S _ hSne
    by_cases hfS : f.coeff S = 0
    · rw [hfS, zero_mul]
    · by_cases hgS : g.coeff (S₀ + T₀ - S) = 0
      · rw [hgS, mul_zero]
      · exfalso
        have h1 := hS₀min S hfS
        have h2 := hT₀min (S₀ + T₀ - S) hgS
        have htr_sum : S.trace + (S₀ + T₀ - S).trace = S₀.trace + T₀.trace := by
          simp only [KoecherSym2.trace_eq, KoecherSym2.sub_n, KoecherSym2.sub_m,
            KoecherSym2.add_n, KoecherSym2.add_m]; ring
        have hn_sum : S.n + (S₀ + T₀ - S).n = S₀.n + T₀.n := by simp
        have hr_sum : S.r + (S₀ + T₀ - S).r = S₀.r + T₀.r := by simp
        have hm_sum : S.m + (S₀ + T₀ - S).m = S₀.m + T₀.m := by simp
        have hSeq : S = S₀ := by
          rcases h1 with ht1 | ⟨ht1, hn1⟩ | ⟨ht1, hn1, hr1⟩ <;>
            rcases h2 with ht2 | ⟨ht2, hn2⟩ | ⟨ht2, hn2, hr2⟩ <;>
            try omega
          ext
          · omega
          · omega
          · rw [KoecherSym2.trace_eq, KoecherSym2.trace_eq] at ht1; omega
        exact hSne hSeq
  · intro hnot
    exact absurd ((mem_koecherDecompFinset_iff (S₀ + T₀) S₀).mpr
      ⟨hS₀psd, by rwa [add_sub_cancel_left]⟩) hnot

/-- **Igusa $\chi_{10}$ Divisibility Characterization of $\ker(W)$**: for any even-weight
generator $\chi_{10} \in \ker(W_{10})$ with nonvanishing quadratic Humbert Taylor moment
$\partial_z^{(2)}(\chi_{10}) \ne 0$ over an integral domain $R$ with $2 \ne 0$:
(1) every multiple $\chi_{10} \cdot h$ lies in $\ker(W) \subseteq S_{10+k}(\Gamma_2)$;
(2) quotients by $\chi_{10}$ are unique;
(3) $\partial_z^{(2)}(\chi_{10} \cdot h) = \partial_z^{(2)}(\chi_{10}) \cdot W(h)$;
(4) $\partial_z^{(2)}(\chi_{10} \cdot h) = 0 \iff h \in \ker(W)$ (order-$\ge 4$ vanishing on $H_1$
iff $h$ vanishes on $H_1$). -/
theorem chi10_divisibility_properties [IsDomain R] (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (χ₁₀ : SiegelModularExp 10 R) (hχker : χ₁₀ ∈ wittKernel 10 R)
    (hχ2 : humbertTaylorCoeff 2 10 R χ₁₀ ≠ 0) :
    (∀ h : SiegelModularExp k R, χ₁₀.mul h ∈ wittKernel (10 + k) R ∧
      χ₁₀.mul h ∈ siegelCuspSubmodule (10 + k) R) ∧
    (∀ h₁ h₂ : SiegelModularExp k R, χ₁₀.mul h₁ = χ₁₀.mul h₂ → h₁ = h₂) ∧
    (∀ h : SiegelModularExp k R,
      humbertTaylorCoeff 2 (10 + k) R (χ₁₀.mul h) =
        humbertTaylorCoeff 2 10 R χ₁₀ * wittOperator k R h) ∧
    (∀ h : SiegelModularExp k R,
      humbertTaylorCoeff 2 (10 + k) R (χ₁₀.mul h) = 0 ↔ h ∈ wittKernel k R) := by
  have hχ_ne : χ₁₀ ≠ 0 := fun h0 ↦ hχ2 (by rw [h0, map_zero])
  have hχ1 : humbertTaylorCoeff 1 10 R χ₁₀ = 0 :=
    humbertTaylorCoeff_parity_vanish ⟨5, rfl⟩ ⟨0, rfl⟩ h2 χ₁₀
  have hlead : ∀ h : SiegelModularExp k R,
      humbertTaylorCoeff 2 (10 + k) R (χ₁₀.mul h) =
        humbertTaylorCoeff 2 10 R χ₁₀ * wittOperator k R h :=
    fun h ↦ humbertTaylorCoeff_two_of_ker hχker hχ1 h
  refine ⟨fun h ↦ ⟨wittKernel_mul_left hχker h,
      wittKernel_le_cuspSubmodule _ _ (wittKernel_mul_left hχker h)⟩,
    fun h₁ h₂ hEq ↦ ?_, hlead, fun h ↦ ?_⟩
  · have hsub : χ₁₀.mul (h₁ - h₂) = 0 := by
      have hadd : χ₁₀.mul (h₁ - h₂) + χ₁₀.mul h₂ = χ₁₀.mul h₂ := by
        rw [← SiegelModularExp.mul_add, sub_add_cancel, hEq]
      exact add_eq_right.mp hadd
    exact sub_eq_zero.mp ((SiegelModularExp.mul_eq_zero_iff.mp hsub).resolve_left hχ_ne)
  · rw [hlead h, BiEllipticExp.mul_eq_zero_iff]
    exact ⟨fun hor ↦ hor.resolve_left hχ2, fun hker ↦ Or.inr hker⟩

/-- Helper: $1$-variable Fourier series uniqueness on $i \mathbb{R}_{>0}$ via exponential decay. -/
private theorem elliptic_coeff_eq_zero_of_eval_imag_eq_zero (c : ℕ → ℂ) (y₀ : ℝ)
    (hsumm : Summable fun n : ℕ ↦ ‖c n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * y₀))
    (hvanish : ∀ t : ℝ, y₀ ≤ t →
      ∑' n : ℕ, c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (Complex.I * t)) = 0) :
    ∀ n : ℕ, c n = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind m ih =>
    let F : ℝ → ℕ → ℂ := fun t k ↦
      c k * Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) - (m : ℂ)) * (Complex.I * max t y₀))
    let g : ℕ → ℂ := fun k ↦ if k = m then c m else 0
    have hbound : Summable fun k : ℕ ↦
        ‖c k‖ * Real.exp (-2 * Real.pi * ((k : ℝ) - (m : ℝ)) * y₀) := by
      have hrew : (fun k : ℕ ↦ ‖c k‖ * Real.exp (-2 * Real.pi * ((k : ℝ) - (m : ℝ)) * y₀)) =
          fun k ↦ Real.exp (2 * Real.pi * (m : ℝ) * y₀) *
            (‖c k‖ * Real.exp (-2 * Real.pi * (k : ℝ) * y₀)) := funext fun k ↦ by
        rw [show -2 * Real.pi * ((k : ℝ) - (m : ℝ)) * y₀ =
            2 * Real.pi * (m : ℝ) * y₀ + (-2 * Real.pi * (k : ℝ) * y₀) by ring, Real.exp_add]
        ring
      rw [hrew]; exact hsumm.mul_left _
    have hexp_norm : ∀ (t : ℝ) (k : ℕ),
        ‖F t k‖ = ‖c k‖ * Real.exp (-2 * Real.pi * ((k : ℝ) - (m : ℝ)) * max t y₀) := fun t k ↦ by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) - (m : ℂ)) * (Complex.I * max t y₀) =
          ((-2 * Real.pi * ((k : ℝ) - (m : ℝ)) * max t y₀ : ℝ) : ℂ) := by
        push_cast; linear_combination 2 * (Real.pi : ℂ) * ((k : ℂ) - (m : ℂ)) *
          ((max t y₀ : ℝ) : ℂ) * Complex.I_sq
      simp only [F, norm_mul, harg, Complex.norm_exp_ofReal]
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ∑' k : ℕ, F t k)
        Filter.atTop (nhds (∑' k : ℕ, g k)) := by
      refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦ ?_)
        (Filter.Eventually.of_forall fun t k ↦ ?_)
      · by_cases hkm : k = m
        · subst hkm; have hconst : ∀ t : ℝ, F t k = c k := fun t ↦ by simp [F]
          simp only [g, ↓reduceIte, hconst]; exact tendsto_const_nhds
        · by_cases hlt : k < m
          · have h0 : c k = 0 := ih k hlt
            have hF0 : ∀ t : ℝ, F t k = 0 := fun t ↦ by simp [F, h0]
            simp only [g, hkm, ↓reduceIte, hF0]; exact tendsto_const_nhds
          · have hgt : (0 : ℝ) < (k : ℝ) - (m : ℝ) := by
              have : m < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkm)
              have : (m : ℝ) < (k : ℝ) := by exact_mod_cast this
              linarith
            simp only [g, hkm, ↓reduceIte]
            rw [tendsto_zero_iff_norm_tendsto_zero]
            simp_rw [hexp_norm]
            have hmax : Filter.Tendsto (fun t : ℝ ↦ max t y₀) Filter.atTop Filter.atTop :=
              Filter.tendsto_atTop_mono (fun t ↦ le_max_left t y₀) Filter.tendsto_id
            have hneg : -2 * Real.pi * ((k : ℝ) - (m : ℝ)) < 0 := by
              nlinarith [Real.pi_pos, hgt]
            simpa only [Function.comp_def, mul_zero] using
              (Real.tendsto_exp_atBot.comp
                (Filter.Tendsto.const_mul_atTop_of_neg hneg hmax)).const_mul ‖c k‖
      · by_cases hlt : k < m
        · simp only [F, ih k hlt, zero_mul, norm_zero]; positivity
        · rw [hexp_norm]
          have hnn : (0 : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
            have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hlt
            linarith
          have hle : y₀ ≤ max t y₀ := le_max_right t y₀
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hle hnn])) (norm_nonneg _)
    have hsum_g : ∑' k : ℕ, g k = c m := by
      rw [tsum_eq_single m (fun k hk ↦ by simp [g, hk])]; simp [g]
    have hF_zero : ∀ t : ℝ, y₀ ≤ t → ∑' k : ℕ, F t k = 0 := fun t ht ↦ by
      have hfac : ∀ k : ℕ, F t k =
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (Complex.I * t))) *
            (c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (Complex.I * t))) := by
        intro k; simp only [F, max_eq_left ht]
        symm; rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
      simp_rw [hfac, tsum_mul_left, hvanish t ht, mul_zero]
    have hlim0 : Filter.Tendsto (fun t : ℝ ↦ ∑' k : ℕ, F t k) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨y₀, fun t ht ↦ (hF_zero t ht).symm⟩)
    rw [hsum_g] at hlim; exact tendsto_nhds_unique hlim hlim0

/-- **Analytic Humbert-Surface Kernel Characterization**: for $f \in M_k(\Gamma_2, \mathbb{C})$
with an absolutely summable Fourier majorant on the imaginary diagonal
$\{\mathrm{diag}(i t_1, i t_2) \mid t_1, t_2 \ge y_0\}$, $f \in \ker(W)$ iff
$f(\mathrm{diag}(i t_1, i t_2)) = 0$ for all $t_1, t_2 \ge y_0$. -/
theorem wittOperator_eq_zero_iff_eval_diag_eq_zero (f : SiegelModularExp k ℂ)
    (y₀ : ℝ) (hy₀ : 0 < y₀)
    (hsumm : Summable fun T : KoecherSym2 ↦
      ‖f.coeff T‖ * Real.exp (-2 * Real.pi * ((T.n : ℝ) * y₀ + (T.m : ℝ) * y₀))) :
    f ∈ wittKernel k ℂ ↔
      ∀ (t₁ t₂ : ℝ) (ht₁ : y₀ ≤ t₁) (ht₂ : y₀ ≤ t₂),
        f.eval (wittUpperHalfEmbed (Complex.I * (t₁ : ℂ)) (Complex.I * (t₂ : ℂ))
          (by simpa using lt_of_lt_of_le hy₀ ht₁)
          (by simpa using lt_of_lt_of_le hy₀ ht₂)) = 0 := by
  have hnorm_at : ∀ (t₁ t₂ : ℝ) (ht₁ : y₀ ≤ t₁) (ht₂ : y₀ ≤ t₂),
      Summable fun T : KoecherSym2 ↦
        ‖f.coeff T * koecherExp T (wittUpperHalfEmbed (Complex.I * (t₁ : ℂ)) (Complex.I * (t₂ : ℂ))
          (by simpa using lt_of_lt_of_le hy₀ ht₁)
          (by simpa using lt_of_lt_of_le hy₀ ht₂))‖ := fun t₁ t₂ ht₁ ht₂ ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun T ↦ ?_) hsumm
    by_cases hpsd : T.IsPosSemidef
    · have hpsd' := (KoecherSym2.isPosSemidef_iff T).mp hpsd
      simp only [norm_mul, norm_koecherExp, wittUpperHalfEmbed, koecherTraceIm_diag,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        one_mul, mul_zero, zero_add]
      have hn0 : (0 : ℝ) ≤ (T.n : ℝ) := by exact_mod_cast hpsd'.1
      have hm0 : (0 : ℝ) ≤ (T.m : ℝ) := by exact_mod_cast hpsd'.2.1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left ht₁ hn0,
          mul_le_mul_of_nonneg_left ht₂ hm0])) (norm_nonneg _)
    · simp only [f.support_psd T hpsd, zero_mul, norm_zero]; positivity
  constructor
  · intro hf t₁ t₂ ht₁ ht₂
    have hf0 : wittOperator k ℂ f = 0 := hf
    rw [eval_wittUpperHalfEmbed f _ _ _ _ (Summable.of_norm (hnorm_at t₁ t₂ ht₁ ht₂)), hf0]
    simp [BiEllipticExp.eval]
  · intro hvanish
    rw [wittKernel, LinearMap.mem_ker]
    have hbi_summ : Summable fun p : ℕ × ℕ ↦
        ‖(wittOperator k ℂ f).coeff p.1 p.2‖ *
          Real.exp (-2 * Real.pi * ((p.1 : ℝ) * y₀ + (p.2 : ℝ) * y₀)) := by
      let π : KoecherSym2 → ℕ × ℕ := fun T ↦ (T.n.toNat, T.m.toNat)
      have hfib_summ : Summable fun p : ℕ × ℕ ↦
          ∑' x : π ⁻¹' {p},
            ‖f.coeff x.val‖ * Real.exp (-2 * Real.pi * ((x.val.n : ℝ) * y₀ + (x.val.m : ℝ) * y₀)) :=
        (hsumm.hasSum.tsum_fiberwise π).summable
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hfib_summ
      let emb : ℤ → π ⁻¹' {p} := fun r ↦
        ⟨⟨(p.1 : ℤ), r, (p.2 : ℤ)⟩, Prod.ext (Int.toNat_natCast p.1) (Int.toNat_natCast p.2)⟩
      calc ‖(wittOperator k ℂ f).coeff p.1 p.2‖ *
              Real.exp (-2 * Real.pi * ((p.1 : ℝ) * y₀ + (p.2 : ℝ) * y₀))
          ≤ (∑ r ∈ koecherOffDiagRange p.1 p.2, ‖f.coeff ⟨(p.1 : ℤ), r, (p.2 : ℤ)⟩‖) *
              Real.exp (-2 * Real.pi * ((p.1 : ℝ) * y₀ + (p.2 : ℝ) * y₀)) := by
              gcongr; exact norm_sum_le _ _
        _ = ∑ r ∈ koecherOffDiagRange p.1 p.2,
              ‖f.coeff (emb r).val‖ *
                Real.exp (-2 * Real.pi * (((emb r).val.n : ℝ) * y₀ +
                  ((emb r).val.m : ℝ) * y₀)) := by
              rw [Finset.sum_mul]; rfl
        _ = ∑ x ∈ (koecherOffDiagRange p.1 p.2).image emb,
              ‖f.coeff x.val‖ *
                Real.exp (-2 * Real.pi * ((x.val.n : ℝ) * y₀ + (x.val.m : ℝ) * y₀)) :=
              (Finset.sum_image (f := fun x : π ⁻¹' {p} ↦ ‖f.coeff x.val‖ *
                Real.exp (-2 * Real.pi * ((x.val.n : ℝ) * y₀ + (x.val.m : ℝ) * y₀)))
                (fun r₁ _ r₂ _ h ↦ congrArg (fun x : π ⁻¹' {p} ↦ x.val.r) h)).symm
        _ ≤ ∑' x : π ⁻¹' {p},
              ‖f.coeff x.val‖ *
                Real.exp (-2 * Real.pi * ((x.val.n : ℝ) * y₀ + (x.val.m : ℝ) * y₀)) :=
              Summable.sum_le_tsum ((koecherOffDiagRange p.1 p.2).image emb)
                (fun _ _ ↦ by positivity) (hsumm.subtype (fun x ↦ x ∈ π ⁻¹' {p}))
    have hrow_summ : ∀ (t₂ : ℝ), y₀ ≤ t₂ → ∀ n₁ : ℕ,
        Summable fun n₂ : ℕ ↦ ‖(wittOperator k ℂ f).coeff n₁ n₂‖ *
          Real.exp (-2 * Real.pi * (n₂ : ℝ) * t₂) := fun t₂ ht₂ n₁ ↦ by
      have hslice : Summable fun n₂ : ℕ ↦
          ‖(wittOperator k ℂ f).coeff n₁ n₂‖ *
            Real.exp (-2 * Real.pi * ((n₁ : ℝ) * y₀ + (n₂ : ℝ) * y₀)) :=
        hbi_summ.comp_injective (i := fun n₂ ↦ (n₁, n₂)) (fun _ _ h ↦ congrArg Prod.snd h)
      have hmul : Summable fun n₂ : ℕ ↦
          ‖(wittOperator k ℂ f).coeff n₁ n₂‖ * Real.exp (-2 * Real.pi * (n₂ : ℝ) * y₀) := by
        have hEq : (fun n₂ : ℕ ↦ ‖(wittOperator k ℂ f).coeff n₁ n₂‖ *
            Real.exp (-2 * Real.pi * (n₂ : ℝ) * y₀)) =
            fun n₂ ↦ Real.exp (2 * Real.pi * (n₁ : ℝ) * y₀) *
              (‖(wittOperator k ℂ f).coeff n₁ n₂‖ *
                Real.exp (-2 * Real.pi * ((n₁ : ℝ) * y₀ + (n₂ : ℝ) * y₀))) := funext fun n₂ ↦ by
          rw [show -2 * Real.pi * (n₂ : ℝ) * y₀ =
              2 * Real.pi * (n₁ : ℝ) * y₀ + (-2 * Real.pi * ((n₁ : ℝ) * y₀ + (n₂ : ℝ) * y₀))
              by ring, Real.exp_add]; ring
        rw [hEq]; exact hslice.mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n₂ ↦ ?_) hmul
      have hnn : 0 ≤ 2 * Real.pi * (n₂ : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    have hexp1_norm : ∀ (n : ℕ) (t : ℝ),
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (Complex.I * t))‖ =
          Real.exp (-2 * Real.pi * (n : ℝ) * t) := fun n t ↦ by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (Complex.I * t) =
          ((-2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) := by
        push_cast; linear_combination 2 * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) * Complex.I_sq
      rw [harg, Complex.norm_exp_ofReal]
    have hinner_vanish : ∀ (t₂ : ℝ), y₀ ≤ t₂ → ∀ n₁ : ℕ,
        ∑' n₂ : ℕ, (wittOperator k ℂ f).coeff n₁ n₂ *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (Complex.I * t₂)) = 0 := by
      intro t₂ ht₂
      let c₁ : ℕ → ℂ := fun n₁ ↦ ∑' n₂ : ℕ, (wittOperator k ℂ f).coeff n₁ n₂ *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (Complex.I * t₂))
      have hc₁_summ : Summable fun n₁ : ℕ ↦ ‖c₁ n₁‖ * Real.exp (-2 * Real.pi * (n₁ : ℝ) * y₀) := by
        have houter : Summable fun n₁ : ℕ ↦
            ∑' n₂ : ℕ, ‖(wittOperator k ℂ f).coeff n₁ n₂‖ *
              Real.exp (-2 * Real.pi * ((n₁ : ℝ) * y₀ + (n₂ : ℝ) * y₀)) :=
          hbi_summ.prod
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n₁ ↦ ?_) houter
        have hnorm_row : Summable fun n₂ : ℕ ↦ ‖(wittOperator k ℂ f).coeff n₁ n₂ *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (Complex.I * t₂))‖ := by
          simpa only [norm_mul, hexp1_norm] using hrow_summ t₂ ht₂ n₁
        have hnorm_c₁ : ‖c₁ n₁‖ ≤ ∑' n₂ : ℕ, ‖(wittOperator k ℂ f).coeff n₁ n₂‖ *
            Real.exp (-2 * Real.pi * (n₂ : ℝ) * y₀) := by
          have hts := norm_tsum_le_tsum_norm hnorm_row
          refine hts.trans (Summable.tsum_le_tsum (fun n₂ ↦ ?_) hnorm_row
            (hrow_summ y₀ le_rfl n₁))
          rw [norm_mul, hexp1_norm]
          have hnn : 0 ≤ 2 * Real.pi * (n₂ : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
        calc ‖c₁ n₁‖ * Real.exp (-2 * Real.pi * (n₁ : ℝ) * y₀)
            ≤ (∑' n₂ : ℕ, ‖(wittOperator k ℂ f).coeff n₁ n₂‖ *
                Real.exp (-2 * Real.pi * (n₂ : ℝ) * y₀)) *
                Real.exp (-2 * Real.pi * (n₁ : ℝ) * y₀) := by gcongr
          _ = ∑' n₂ : ℕ, ‖(wittOperator k ℂ f).coeff n₁ n₂‖ *
                Real.exp (-2 * Real.pi * ((n₁ : ℝ) * y₀ + (n₂ : ℝ) * y₀)) := by
              rw [← tsum_mul_right]
              refine tsum_congr fun n₂ ↦ ?_
              rw [show -2 * Real.pi * ((n₁ : ℝ) * y₀ + (n₂ : ℝ) * y₀) =
                  -2 * Real.pi * (n₂ : ℝ) * y₀ + (-2 * Real.pi * (n₁ : ℝ) * y₀) by ring,
                Real.exp_add]; ring
      refine elliptic_coeff_eq_zero_of_eval_imag_eq_zero c₁ y₀ hc₁_summ fun t₁ ht₁ ↦ ?_
      have hdiag := hvanish t₁ t₂ ht₁ ht₂
      rw [eval_wittUpperHalfEmbed f _ _ _ _ (Summable.of_norm (hnorm_at t₁ t₂ ht₁ ht₂))] at hdiag
      unfold BiEllipticExp.eval at hdiag
      have hprod_summ : Summable fun p : ℕ × ℕ ↦ (wittOperator k ℂ f).coeff p.1 p.2 *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((p.1 : ℂ) * (Complex.I * t₁) + (p.2 : ℂ) * (Complex.I * t₂))) := by
        refine Summable.of_norm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hbi_summ)
        have harg : 2 * (Real.pi : ℂ) * Complex.I *
            ((p.1 : ℂ) * (Complex.I * t₁) + (p.2 : ℂ) * (Complex.I * t₂)) =
            ((-2 * Real.pi * ((p.1 : ℝ) * t₁ + (p.2 : ℝ) * t₂) : ℝ) : ℂ) := by
          push_cast; linear_combination
            (2 * (Real.pi : ℂ) * ((p.1 : ℂ) * (t₁ : ℂ) + (p.2 : ℂ) * (t₂ : ℂ))) * Complex.I_sq
        rw [norm_mul, harg, Complex.norm_exp_ofReal]
        have h1 : 0 ≤ 2 * Real.pi * (p.1 : ℝ) := by positivity
        have h2 : 0 ≤ 2 * Real.pi * (p.2 : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
      rw [hprod_summ.tsum_prod] at hdiag
      rw [← hdiag]; refine tsum_congr fun n₁ ↦ ?_
      simp only [c₁, ← tsum_mul_right]
      refine tsum_congr fun n₂ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    ext n₁ n₂
    exact elliptic_coeff_eq_zero_of_eval_imag_eq_zero (fun m ↦ (wittOperator k ℂ f).coeff n₁ m)
      y₀ (hrow_summ y₀ le_rfl n₁) (fun t₂ ht₂ ↦ hinner_vanish t₂ ht₂ n₁) n₂

end HumbertSurfaceAndKernel

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
