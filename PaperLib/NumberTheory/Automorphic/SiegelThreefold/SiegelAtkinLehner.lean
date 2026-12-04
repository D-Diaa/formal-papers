/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelParamodBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelParamodular

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Paramodular Atkin--Lehner Involutions, Local Root Numbers, and Unramified Hecke Commutation

Formalizes the local paramodular Atkin--Lehner involution $u_n \in \mathrm{GSp}_4(\mathbb{Q}_p)$
of Roberts and Schmidt, its involutive action and sign eigenvalues on paramodular newforms, its
compatibility with local root numbers $\epsilon(1/2, \pi)$ for Iwahori-spherical and Steinberg
types via explicit symplectic Weil--Deligne data, and its commutation with unramified Hecke
operators $T(q), T_1(q^2)$ at primes $q \ne p$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Paramodular Atkin--Lehner Matrix $u_n \in \mathrm{GSp}_4(\mathbb{Q}_p)$**: defines the
   anti-diagonal symplectic similitude matrix $u_n = \begin{pmatrix} 0 & s \\ -p^n s & 0
   \end{pmatrix}$ of similitude $p^n$, establishes its exact conjugation action on $4 \times 4$
   matrices, proves that $u_n$ normalizes $K(p^n)$, satisfies $u_n^2 = -p^n I_4 \in Z \cdot K(p^n)$
   and $u_0 \in K(1)$, and exchanges the paramodular lattice pair $(L_n, L_n^\vee)$ via
   $u_n(L_n) = p^n L_n^\vee$.
2. **Involution on $V(n)$, Sign Eigenvalues, and Level-Raising Intertwining**: builds the linear
   operator `paramodALOp ρ n : V(n) →ₗ[K] V(n)`, proves $u_n^2 = \mathrm{id}$ under trivial
   central character, forces eigenvalues $\varepsilon \in \{+1, -1\}$ on every eigenvector and
   uniquely on every $1$-dimensional newform line (with $\varepsilon = +1$ at level $0$), splits
   $V(n) = V(n)_+ \oplus V(n)_-$ whenever $2 \ne 0$ in $K$, and proves Roberts--Schmidt Lemma 3.2.2
   intertwining $u_{n+2} \circ \eta = \eta \circ u_n$, $u_{n+1} \circ \theta' = \theta \circ u_n$,
   and $u_{n+1} \circ \theta = \theta' \circ u_n$.
3. **Local Root Numbers $\epsilon(1/2, \pi)$ for Iwahori-Spherical and Steinberg Types**: defines
   $4$-dimensional symplectic Weil--Deligne pairs $(F, N)$ with $F \in \mathrm{GSp}_4(K)$,
   $\mu(F) = q$, $N \in \mathfrak{sp}_4(K)$, and $F N = q^{-1} N F$, defines the conductor
   $a(F, N) = 4 - \dim \ker N$ and root number $\epsilon(1/2, F, N) = \det(-q^{-1} F \mid
   K^4 / \ker N)$ via `LinearMap.det`, proves the general unramified quadratic-twist sign law
   $\epsilon(1/2, -F, N) = (-1)^{a(F, N)} \epsilon(1/2, F, N)$, and explicitly realizes all six
   generic Iwahori-spherical and Steinberg types (I, IIa, IIIa, IVa, Va, VIa), verifying exact
   agreement with the paramodular Atkin--Lehner newform signs in Roberts--Schmidt Table A.9.
4. **Commutation with Unramified Hecke Operators $T(q), T_1(q^2)$ at $q \ne p$**: constructs
   the diagonal Hecke generators $\Delta(q) = \mathrm{diag}(1, 1, q, q)$ and
   $\Delta_1(q^2) = \mathrm{diag}(1, q, q^2, q)$, proves $\Delta(q), \Delta_1(q^2) \in K_p(p^n)$
   and $u_{p, n} \in K_q(1)$ for distinct primes $p \ne q$ (hence double-coset invariance
   $u_{p, n} (K_q \Delta K_q) u_{p, n}^{-1} = K_q \Delta K_q$), and proves exact operator
   commutation on both two-place tensor products $V_p \otimes_K V_q$ and general commuting
   unramified Hecke actions, preserving simultaneous Hecke and Atkin--Lehner eigenspaces.
5. **Ground Realizations ($p = 2, 3, 5, 7$) and Four-Way Sharpness Suite**: verifies explicit
   matrix, Steinberg root-number, and cross-prime Hecke compatibility realizations alongside four
   sharpness obstructions.

## Main definitions

* `paramodALMatField`, `paramodALMat`, `ParamodTrivialCentralChar`, `paramodALOp`,
  `paramodALEigenspace`.
* `ParamodIsSympWD`, `paramodWDConductor`, `paramodWDQuotEnd`, `paramodWDRootNumber`,
  `paramodWDFrobDiag`, `paramodWDMonoIIa`, `paramodWDMonoIIIa`, `paramodWDMonoIVa`,
  `paramodWDMonoVaVIa`, `paramodIwahoriALSign`.
* `paramodHeckeTMat`, `paramodHeckeT1Mat`, `paramodHeckeDoubleCoset`, `paramodLocalHeckeOp`.

## Main results

* `paramod_alMatField_sq_and_conj`, `paramod_alMat_normalizes_and_involutive`.
* `paramod_alOp_involutive_and_eigenvalues`, `paramod_alOp_newform_sign_and_splitting`,
  `paramod_alOp_intertwines_level_raising`.
* `paramod_wd_quadTwist_rootNumber`, `paramod_wd_iwahori_rootNumbers_and_steinberg`.
* `paramod_hecke_cross_prime_membership_and_doubleCoset`,
  `paramod_alOp_commutes_unramified_hecke`.
* `paramod_al_ground_realizations_primes`, `paramod_al_sharpness_suite`.

## References

* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Mathematics
  **1918**, Springer-Verlag, Berlin, 2007, Ch. 2--5 and Table A.9,
  doi:10.1007/978-3-540-73324-9.
* A. O. L. Atkin and J. Lehner, *Hecke operators on $\Gamma_0(m)$*, Math. Ann. **185** (1970),
  134--160, doi:10.1007/BF01359701.
* A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of $W$-operators*,
  Invent. Math. **48** (1978), 221--243, doi:10.1007/BF01390245.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-642-70341-6.
* W. T. Gan and S. Takeda, *The local Langlands conjecture for $\mathrm{GSp}(4)$*, Ann. of Math.
  **173** (2011), 1841--1882, doi:10.4007/annals.2011.173.3.12.

## Tags

Atkin-Lehner involution, paramodular group, GSp(4), local root number, Steinberg representation,
Weil-Deligne representation, unramified Hecke operators
-/

public section

open Matrix Finset
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. The Paramodular Atkin--Lehner Matrix $u_n \in \mathrm{GSp}_4(\mathbb{Q}_p)$ -/

section AtkinLehnerMatrix

private lemma al_sympJ_eq (R : Type*) [Ring R] :
    paramodSympJ R = paramodMat4
      (paramodVec4 0 0 1 0) (paramodVec4 0 0 0 1)
      (paramodVec4 (-1) 0 0 0) (paramodVec4 0 (-1) 0 0) := rfl

private lemma al_fin4_all {P : Fin 4 → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3) : ∀ i, P i :=
  fun i ↦ by fin_cases i; exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma al_rev0 : Fin.rev (0 : Fin 4) = 3 := rfl
private lemma al_rev1 : Fin.rev (1 : Fin 4) = 2 := rfl
private lemma al_rev2 : Fin.rev (2 : Fin 4) = 1 := rfl
private lemma al_rev3 : Fin.rev (3 : Fin 4) = 0 := rfl

private lemma al_mat4_all {α : Type*} {A B : Matrix (Fin 4) (Fin 4) α}
    (h0 : A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 0 3 = B 0 3)
    (h1 : A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧ A 1 3 = B 1 3)
    (h2 : A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 ∧ A 2 3 = B 2 3)
    (h3 : A 3 0 = B 3 0 ∧ A 3 1 = B 3 1 ∧ A 3 2 = B 3 2 ∧ A 3 3 = B 3 3) : A = B :=
  Matrix.ext (al_fin4_all ⟨al_fin4_all h0, al_fin4_all h1, al_fin4_all h2, al_fin4_all h3⟩)

private lemma al_paramodExp_eval (n : ℕ) (i j : Fin 4) :
    paramodExp n i j = paramodMat4
      (paramodVec4 0 (n : ℤ) 0 0) (paramodVec4 0 0 0 (-(n : ℤ)))
      (paramodVec4 0 (n : ℤ) 0 0) (paramodVec4 (n : ℤ) (n : ℤ) (n : ℤ) 0) i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Generic Atkin--Lehner matrix $u(N) = \begin{pmatrix} 0 & s \\ -N s & 0 \end{pmatrix}
\in \mathrm{GSp}_4(K)$ of similitude $N \in K^\times$, where $s = \begin{pmatrix} 0 & 1 \\ 1 & 0
\end{pmatrix}$. -/
@[expose]
def paramodALMatField (K : Type*) [Field K] (N : Kˣ) : ParamodGSp4 K where
  mat := paramodMat4
    (paramodVec4 0 0 0 1)
    (paramodVec4 0 0 1 0)
    (paramodVec4 0 (-(N : K)) 0 0)
    (paramodVec4 (-(N : K)) 0 0 0)
  sim := N
  is_symp := by
    change _ * paramodSympJ K * _ = _
    rw [al_sympJ_eq]
    refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    all_goals
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Fin.sum_univ_four, smul_eq_mul, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
        paramodVec4_two, paramodVec4_three]; ring)

/-- Matrix projection of `paramodALMatField`. -/
@[simp] theorem paramodALMatField_mat (K : Type*) [Field K] (N : Kˣ) :
    (paramodALMatField K N).mat = paramodMat4
      (paramodVec4 0 0 0 1) (paramodVec4 0 0 1 0)
      (paramodVec4 0 (-(N : K)) 0 0) (paramodVec4 (-(N : K)) 0 0 0) := rfl

/-- Similitude projection of `paramodALMatField`. -/
@[simp] theorem paramodALMatField_sim (K : Type*) [Field K] (N : Kˣ) :
    (paramodALMatField K N).sim = N := rfl

/-- Local paramodular Atkin--Lehner involution matrix $u_n \in \mathrm{GSp}_4(\mathbb{Q}_p)$ of
level $p^n$ and similitude $p^n$. -/
@[expose]
noncomputable def paramodALMat (p : ℕ) [hp : Fact p.Prime] (n : ℕ) : ParamodGSp4 ℚ_[p] :=
  paramodALMatField ℚ_[p]
    (Units.mk0 ((p : ℚ_[p]) ^ (n : ℤ)) (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)))

/-- Matrix projection of `paramodALMat`. -/
@[simp] theorem paramodALMat_mat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (paramodALMat p n).mat = paramodMat4
      (paramodVec4 0 0 0 1) (paramodVec4 0 0 1 0)
      (paramodVec4 0 (-((p : ℚ_[p]) ^ (n : ℤ))) 0 0)
      (paramodVec4 (-((p : ℚ_[p]) ^ (n : ℤ))) 0 0 0) := rfl

/-- Similitude projection of `paramodALMat`. -/
@[simp] theorem paramodALMat_sim (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((paramodALMat p n).sim : ℚ_[p]) = (p : ℚ_[p]) ^ (n : ℤ) := rfl

/-- Exact square and entrywise conjugation formula for $u(N) \in \mathrm{GSp}_4(K)$:
$u(N)^2 = (-N) I_4$ lies in the scalar center and conjugation sends entry $(i, j)$ to a scaled
copy of entry $(3 - i, 3 - j)$. -/
theorem paramod_alMatField_sq_and_conj (K : Type*) [Field K] (N : Kˣ) (g : ParamodGSp4 K) :
    paramodALMatField K N * paramodALMatField K N = paramodCenterMat (-N) ∧
      ∀ i j : Fin 4,
        (paramodALMatField K N * g * (paramodALMatField K N)⁻¹).mat i j =
          (paramodVec4
            (paramodVec4 1 1 (-((N : K)⁻¹)) (-((N : K)⁻¹)) j)
            (paramodVec4 1 1 (-((N : K)⁻¹)) (-((N : K)⁻¹)) j)
            (paramodVec4 (-(N : K)) (-(N : K)) 1 1 j)
            (paramodVec4 (-(N : K)) (-(N : K)) 1 1 j) i) *
            g.mat (Fin.rev i) (Fin.rev j) := by
  have hN : (N : K) * (N : K)⁻¹ = 1 := mul_inv_cancel₀ N.ne_zero
  have hcancel : ∀ x : K, (N : K) * x * (N : K)⁻¹ = x := fun x ↦ by
    rw [mul_right_comm, hN, one_mul]
  refine ⟨?_, fun i j ↦ ?_⟩
  · ext : 1
    · rw [paramodGSp4_mul_mat, paramodCenterMat_mat]
      refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
      all_goals
        simp [Matrix.mul_apply, Fin.sum_univ_four]
    · ext; rw [paramodGSp4_mul_sim, paramodCenterMat_sim]; simp
  · revert i j
    refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩ <;> refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals
      (simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodALMatField_mat,
        paramodALMatField_sim, al_sympJ_eq, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.neg_apply, Matrix.smul_apply, Fin.sum_univ_four, smul_eq_mul, paramodMat4_apply,
        paramodVec4_zero, paramodVec4_one, paramodVec4_two, paramodVec4_three, al_rev0, al_rev1,
        al_rev2, al_rev3, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul,
        mul_neg, neg_neg, inv_mul_cancel₀ N.ne_zero, hcancel]; first | done | ring)

/-- Exact paramodular Atkin--Lehner normalizer, involutive, level-$0$, and lattice-duality
properties:
(i) $u_n g u_n^{-1} \in K(p^n) \iff g \in K(p^n)$;
(ii) $u_n^2 = (-p^n) I_4 \in Z(\mathrm{GSp}_4(\mathbb{Q}_p))$;
(iii) $u_n^2 \in Z(\mathrm{GSp}_4(\mathbb{Q}_p)) \cdot K(p^n)$;
(iv) $u_0 \in K(1)$;
(v) $v \in L_n \iff p^{-n} u_n v \in L_n^\vee$. -/
theorem paramod_alMat_normalizes_and_involutive (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (∀ g : ParamodGSp4 ℚ_[p],
        paramodALMat p n * g * (paramodALMat p n)⁻¹ ∈ paramodGroup p n ↔ g ∈ paramodGroup p n) ∧
      (paramodALMat p n * paramodALMat p n =
        paramodCenterMat (-(Units.mk0 ((p : ℚ_[p]) ^ (n : ℤ))
          (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))))) ∧
      (∃ z ∈ paramodCenterSubgroup ℚ_[p], ∃ k ∈ paramodGroup p n,
        paramodALMat p n * paramodALMat p n = z * k) ∧
      (paramodALMat p 0 ∈ paramodGroup p 0) ∧
      (∀ v : Fin 4 → ℚ_[p], ParamodInLattice p n v ↔
        ParamodInDualLattice p n
          ((p : ℚ_[p]) ^ (-(n : ℤ)) • ((paramodALMat p n).mat *ᵥ v))) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  set uN : ℚ_[p]ˣ := Units.mk0 ((p : ℚ_[p]) ^ (n : ℤ)) (zpow_ne_zero _ hpq)
  have hsq : paramodALMat p n * paramodALMat p n = paramodCenterMat (-uN) :=
    (paramod_alMatField_sq_and_conj ℚ_[p] uN 1).1
  have hdir : ∀ g ∈ paramodGroup p n,
      paramodALMat p n * g * (paramodALMat p n)⁻¹ ∈ paramodGroup p n := by
    intro g hg
    rw [paramodGroup_mem_iff] at hg ⊢
    refine ⟨by simp [hg.1], fun i j ↦ ?_⟩
    have hmul := (paramod_alMatField_sq_and_conj ℚ_[p] uN g).2 i j
    change (paramodALMat p n * g * (paramodALMat p n)⁻¹).mat i j = _ at hmul
    rw [hmul, norm_mul]; clear hmul
    have hsub := hg.2 (Fin.rev i) (Fin.rev j)
    revert i j
    refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩ <;> refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals
      (intro hsub
       simp only [al_paramodExp_eval, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
         paramodVec4_two, paramodVec4_three, al_rev0, al_rev1, al_rev2, al_rev3, uN,
         Units.val_mk0] at hsub ⊢
       first
         | (rw [norm_one, one_mul]; exact hsub)
         | (rw [norm_neg, norm_inv, Padic.norm_p_zpow, ← zpow_neg, neg_neg]
            exact (mul_le_mul_of_nonneg_left hsub (paramod_padic_zpow_nonneg p _)).trans
              (by rw [← zpow_add₀ hp0]; exact paramod_padic_zpow_mono (by omega)))
         | (rw [norm_neg, Padic.norm_p_zpow]
            exact (mul_le_mul_of_nonneg_left hsub (paramod_padic_zpow_nonneg p _)).trans
              (by rw [← zpow_add₀ hp0]; exact paramod_padic_zpow_mono (by omega))))
  refine ⟨?_, hsq, ⟨paramodCenterMat (-uN), ⟨-uN, rfl⟩, 1, one_mem _, by rw [hsq, mul_one]⟩,
    ?_, ?_⟩
  · intro g
    have hcomm : paramodALMat p n * (paramodALMat p n * g * (paramodALMat p n)⁻¹) *
        (paramodALMat p n)⁻¹ = g := by
      have hc := (paramod_gsp4_center_comm_and_sim ℚ_[p] (-uN) g).1
      calc paramodALMat p n * (paramodALMat p n * g * (paramodALMat p n)⁻¹) *
            (paramodALMat p n)⁻¹
          = (paramodALMat p n * paramodALMat p n) * g *
              (paramodALMat p n * paramodALMat p n)⁻¹ := by group
        _ = paramodCenterMat (-uN) * g * (paramodCenterMat (-uN))⁻¹ := by rw [hsq]
        _ = g * paramodCenterMat (-uN) * (paramodCenterMat (-uN))⁻¹ := by rw [hc]
        _ = g := by group
    exact ⟨fun h ↦ hcomm ▸ hdir _ h, hdir g⟩
  · rw [paramod_level_zero_eq_integral]
    refine ⟨by simp, al_fin4_all ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals simp
  · intro v
    have hmv : ∀ i : Fin 4,
        ((p : ℚ_[p]) ^ (-(n : ℤ)) • ((paramodALMat p n).mat *ᵥ v)) i =
          paramodVec4 ((p : ℚ_[p]) ^ (-(n : ℤ)) * v 3) ((p : ℚ_[p]) ^ (-(n : ℤ)) * v 2)
            (-v 1) (-v 0) i := by
      have hmul : (p : ℚ_[p]) ^ (-(n : ℤ)) * (p : ℚ_[p]) ^ (n : ℤ) = 1 := by
        rw [← zpow_add₀ hpq, neg_add_cancel, zpow_zero]
      refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
      all_goals
        simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          paramodALMat_mat, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
          paramodVec4_two, paramodVec4_three, smul_eq_mul, zero_mul, add_zero, zero_add,
          one_mul, mul_neg, neg_mul, ← mul_assoc, hmul]
    have hscale : ∀ x : ℚ_[p],
        ‖(p : ℚ_[p]) ^ (-(n : ℤ)) * x‖ ≤ (p : ℝ) ^ (n : ℤ) ↔ ‖x‖ ≤ 1 := fun x ↦ by
      rw [norm_mul, Padic.norm_p_zpow, neg_neg]
      have hpos : (0 : ℝ) < (p : ℝ) ^ (n : ℤ) := zpow_pos (paramod_padic_pos_real p) _
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hscale3 : ∀ x : ℚ_[p],
        ‖(p : ℚ_[p]) ^ (-(n : ℤ)) * x‖ ≤ 1 ↔ ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := fun x ↦ by
      rw [norm_mul, Padic.norm_p_zpow, neg_neg]
      have hpos : (0 : ℝ) < (p : ℝ) ^ (n : ℤ) := zpow_pos (paramod_padic_pos_real p) _
      have hprod : (p : ℝ) ^ (n : ℤ) * (p : ℝ) ^ (-(n : ℤ)) = 1 := by
        rw [← zpow_add₀ hp0, add_neg_cancel, zpow_zero]
      constructor
      · intro h
        have := mul_le_mul_of_nonneg_left h (paramod_padic_zpow_nonneg p (-(n : ℤ)))
        rw [← mul_assoc, mul_comm ((p : ℝ) ^ (-(n : ℤ))), hprod, one_mul, mul_one] at this
        exact this
      · intro h
        calc (p : ℝ) ^ (n : ℤ) * ‖x‖ ≤ (p : ℝ) ^ (n : ℤ) * (p : ℝ) ^ (-(n : ℤ)) :=
              mul_le_mul_of_nonneg_left h hpos.le
          _ = 1 := hprod
    let w : Fin 4 → ℚ_[p] := (p : ℚ_[p]) ^ (-(n : ℤ)) • ((paramodALMat p n).mat *ᵥ v)
    change (‖v 0‖ ≤ 1 ∧ ‖v 1‖ ≤ 1 ∧ ‖v 2‖ ≤ 1 ∧ ‖v 3‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ↔
      (‖w 0‖ ≤ 1 ∧ ‖w 1‖ ≤ (p : ℝ) ^ (n : ℤ) ∧ ‖w 2‖ ≤ 1 ∧ ‖w 3‖ ≤ 1)
    have h0 : w 0 = (p : ℚ_[p]) ^ (-(n : ℤ)) * v 3 := hmv 0
    have h1 : w 1 = (p : ℚ_[p]) ^ (-(n : ℤ)) * v 2 := hmv 1
    have h2 : w 2 = -v 1 := hmv 2
    have h3 : w 3 = -v 0 := hmv 3
    rw [h0, h1, h2, h3]
    simp only [norm_neg, hscale, hscale3]
    tauto

end AtkinLehnerMatrix

/-! ### 2. Involution on $V(n)$, Sign Eigenvalues, and Level-Raising Intertwining -/

section AtkinLehnerOperator

/-- Trivial central character condition on a representation
$\rho : \mathrm{GSp}_4(\mathbb{Q}_p) \to \mathrm{End}_K(V)$. -/
@[expose]
def ParamodTrivialCentralChar {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) : Prop :=
  ∀ z : ℚ_[p]ˣ, ρ (paramodCenterMat z) = LinearMap.id

/-- The local Atkin--Lehner linear endomorphism $u_n : V(n) \to V(n)$ on $K(p^n)$-fixed vectors,
acting by $v \mapsto \rho(u_n) v$. -/
@[expose]
noncomputable def paramodALOp {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) :
    paramodFixedSubspace ρ n →ₗ[K] paramodFixedSubspace ρ n where
  toFun v :=
    ⟨ρ (paramodALMat p n) v.1, fun k hk ↦ by
      have hconj : (paramodALMat p n)⁻¹ * k * paramodALMat p n ∈ paramodGroup p n := by
        rw [← (paramod_alMat_normalizes_and_involutive p n).1]
        have heq : paramodALMat p n * ((paramodALMat p n)⁻¹ * k * paramodALMat p n) *
            (paramodALMat p n)⁻¹ = k := by group
        rwa [heq]
      calc ρ k (ρ (paramodALMat p n) v.1)
          = ρ (k * paramodALMat p n) v.1 := by rw [map_mul]; rfl
        _ = ρ (paramodALMat p n * ((paramodALMat p n)⁻¹ * k * paramodALMat p n)) v.1 := by
            congr 1; group
        _ = ρ (paramodALMat p n) (ρ ((paramodALMat p n)⁻¹ * k * paramodALMat p n) v.1) := by
            rw [map_mul]; rfl
        _ = ρ (paramodALMat p n) v.1 := by rw [v.2 _ hconj]⟩
  map_add' x y := Subtype.ext (map_add (ρ (paramodALMat p n)) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (ρ (paramodALMat p n)) c x.1)

/-- Underlying vector evaluation of `paramodALOp`. -/
@[simp] theorem paramodALOp_val {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) (v : paramodFixedSubspace ρ n) :
    (paramodALOp ρ n v).1 = ρ (paramodALMat p n) v.1 := rfl

/-- The $\varepsilon$-eigenspace of the Atkin--Lehner involution $u_n$ inside $V(n)$. -/
@[expose]
noncomputable def paramodALEigenspace {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) (ε : K) :
    Submodule K (paramodFixedSubspace ρ n) :=
  LinearMap.ker (paramodALOp ρ n - ε • LinearMap.id)

/-- Membership in `paramodALEigenspace ρ n ε` is exact eigenvector equality
$u_n v = \varepsilon v$. -/
@[simp] theorem mem_paramodALEigenspace {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) (ε : K) (v : paramodFixedSubspace ρ n) :
    v ∈ paramodALEigenspace ρ n ε ↔ paramodALOp ρ n v = ε • v := by
  simp [paramodALEigenspace, sub_eq_zero]

/-- Exact involutive law and sign-eigenvalue restriction for `paramodALOp`: under trivial central
character, $u_n^2 = \mathrm{id}$ on $V(n)$, $u_n$ is bijective, and every nonzero eigenvector of
$u_n$ has eigenvalue $\varepsilon \in \{+1, -1\}$. -/
theorem paramod_alOp_involutive_and_eigenvalues {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (hcc : ParamodTrivialCentralChar ρ) (n : ℕ) :
    (paramodALOp ρ n).comp (paramodALOp ρ n) = LinearMap.id ∧
      Function.Bijective (paramodALOp ρ n) ∧
      ∀ (v : paramodFixedSubspace ρ n) (ε : K),
        v ≠ 0 → paramodALOp ρ n v = ε • v → ε = 1 ∨ ε = -1 := by
  have hinv : (paramodALOp ρ n).comp (paramodALOp ρ n) = LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, paramodALOp_val]
    calc ρ (paramodALMat p n) (ρ (paramodALMat p n) v.1)
        = ρ (paramodALMat p n * paramodALMat p n) v.1 := by rw [map_mul]; rfl
      _ = ρ (paramodCenterMat _) v.1 := by
          rw [(paramod_alMat_normalizes_and_involutive p n).2.1]
      _ = v.1 := by rw [hcc]; rfl
  refine ⟨hinv, Function.Involutive.bijective
    (fun v ↦ by simpa using LinearMap.congr_fun hinv v), ?_⟩
  intro v ε hv heig
  have hsq : (ε * ε) • v = (1 : K) • v := by
    calc (ε * ε) • v = ε • (ε • v) := mul_smul ε ε v
      _ = ε • paramodALOp ρ n v := by rw [heig]
      _ = paramodALOp ρ n (ε • v) := (map_smul _ _ _).symm
      _ = paramodALOp ρ n (paramodALOp ρ n v) := by rw [heig]
      _ = v := by simpa using LinearMap.congr_fun hinv v
      _ = (1 : K) • v := (one_smul K v).symm
  have hzero : (ε * ε - 1) • v = 0 := by rw [sub_smul, hsq, sub_self]
  have hfac : (ε - 1) * (ε + 1) = 0 := by
    have := (smul_eq_zero.mp hzero).resolve_right hv
    linear_combination this
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- Sign eigenvalue on $1$-dimensional newform lines, triviality at level $0$, and $\pm 1$
eigenspace direct-sum splitting:
(i) whenever $\dim_K V(n) = 1$, there is a unique sign $\varepsilon \in \{+1, -1\}$ with
$u_n v = \varepsilon v$ for all $v \in V(n)$;
(ii) at level $0$ (spherical vectors), $u_0 = \mathrm{id}$, forcing $\varepsilon = +1$;
(iii) whenever $2 \ne 0$ in $K$, $V(n) = V(n)_+ \oplus V(n)_-$. -/
theorem paramod_alOp_newform_sign_and_splitting {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (hcc : ParamodTrivialCentralChar ρ) :
    (∀ n : ℕ, Module.finrank K (paramodFixedSubspace ρ n) = 1 →
      ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
        ∀ v : paramodFixedSubspace ρ n, paramodALOp ρ n v = ε • v) ∧
    (paramodALOp ρ 0 = LinearMap.id) ∧
    (∀ n : ℕ, (2 : K) ≠ 0 →
      paramodALEigenspace ρ n 1 ⊔ paramodALEigenspace ρ n (-1) = ⊤ ∧
        Disjoint (paramodALEigenspace ρ n 1) (paramodALEigenspace ρ n (-1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hdim
    have hpos : 0 < Module.finrank K (paramodFixedSubspace ρ n) := by omega
    have hfin : Module.Finite K (paramodFixedSubspace ρ n) := Module.finite_of_finrank_pos hpos
    have hnt : Nontrivial (paramodFixedSubspace ρ n) := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : paramodFixedSubspace ρ n)
    have hspan : Submodule.span K ({v₀} : Set (paramodFixedSubspace ρ n)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv₀).trans hdim.symm)
    have hmem : paramodALOp ρ n v₀ ∈ Submodule.span K ({v₀} : Set (paramodFixedSubspace ρ n)) := by
      rw [hspan]; trivial
    obtain ⟨ε, hε⟩ := Submodule.mem_span_singleton.mp hmem
    have hpm := (paramod_alOp_involutive_and_eigenvalues ρ hcc n).2.2 v₀ ε hv₀ hε.symm
    refine ⟨ε, hpm, fun w ↦ ?_⟩
    have hw : w ∈ Submodule.span K ({v₀} : Set (paramodFixedSubspace ρ n)) := by
      rw [hspan]; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, ← hε, smul_comm]
  · ext v
    simp only [paramodALOp_val, LinearMap.id_apply]
    exact v.2 (paramodALMat p 0) (paramod_alMat_normalizes_and_involutive p 0).2.2.2.1
  · intro n h2
    have hu2 : ∀ v : paramodFixedSubspace ρ n,
        paramodALOp ρ n (paramodALOp ρ n v) = v := fun v ↦ by
      simpa using LinearMap.congr_fun (paramod_alOp_involutive_and_eigenvalues ρ hcc n).1 v
    refine ⟨eq_top_iff.mpr fun v _ ↦ ?_, ?_⟩
    · let vpos : paramodFixedSubspace ρ n := (2 : K)⁻¹ • (v + paramodALOp ρ n v)
      let vneg : paramodFixedSubspace ρ n := (2 : K)⁻¹ • (v - paramodALOp ρ n v)
      have hvpos : vpos ∈ paramodALEigenspace ρ n 1 := by
        rw [mem_paramodALEigenspace, one_smul]
        simp only [vpos, map_smul, map_add, hu2, add_comm]
      have hvneg : vneg ∈ paramodALEigenspace ρ n (-1) := by
        rw [mem_paramodALEigenspace, neg_one_smul]
        simp only [vneg, map_smul, map_sub, hu2, ← smul_neg, neg_sub]
      have hsum : vpos + vneg = v := by
        simp only [vpos, vneg, ← smul_add, add_add_sub_cancel, ← two_smul K v, smul_smul,
          inv_mul_cancel₀ h2, one_smul]
      rw [← hsum]
      exact Submodule.add_mem_sup hvpos hvneg
    · rw [Submodule.disjoint_def]
      intro v hv1 hv2
      rw [mem_paramodALEigenspace, one_smul] at hv1
      rw [mem_paramodALEigenspace, neg_one_smul] at hv2
      have htwo : (2 : K) • v = 0 := by
        calc (2 : K) • v = v + v := two_smul K v
          _ = paramodALOp ρ n v + v := by rw [hv1]
          _ = (-v) + v := by rw [hv2]
          _ = 0 := neg_add_cancel v
      exact (smul_eq_zero.mp htwo).resolve_left h2

/-- Roberts--Schmidt Lemma 3.2.2 intertwining between the Atkin--Lehner involution and the
level-raising operators $\eta, \theta', \theta$:
(i) matrix relations $u_{n+2} \eta = (p I_4) \eta u_n$, $u_{n+1} \theta'_n(o) = \theta(o) u_n$,
and $u_{n+1} \theta(o) = (p I_4) \theta'_n(o) u_n$;
(ii) operator relations under trivial central character:
$u_{n+2} \circ \eta = \eta \circ u_n$, $u_{n+1} \circ \theta' = \theta \circ u_n$, and
$u_{n+1} \circ \theta = \theta' \circ u_n$. -/
theorem paramod_alOp_intertwines_level_raising {p : ℕ} [hp : Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (hcc : ParamodTrivialCentralChar ρ) (n : ℕ) :
    let zP : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)
    (paramodALMat p (n + 2) * paramodEtaMat p =
        paramodCenterMat zP * paramodEtaMat p * paramodALMat p n) ∧
    (∀ o : Option (ZMod p),
        paramodALMat p (n + 1) * paramodThetaPrimeCoset p n o =
          paramodThetaCoset p o * paramodALMat p n) ∧
    (∀ o : Option (ZMod p),
        paramodALMat p (n + 1) * paramodThetaCoset p o =
          paramodCenterMat zP * paramodThetaPrimeCoset p n o * paramodALMat p n) ∧
    ((paramodALOp ρ (n + 2)).comp (paramodEtaOp ρ n) =
        (paramodEtaOp ρ n).comp (paramodALOp ρ n)) ∧
    ((paramodALOp ρ (n + 1)).comp (paramodThetaPrimeOp ρ n) =
        (paramodThetaOp ρ n).comp (paramodALOp ρ n)) ∧
    ((paramodALOp ρ (n + 1)).comp (paramodThetaOp ρ n) =
        (paramodThetaPrimeOp ρ n).comp (paramodALOp ρ n)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set zP : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) hpq
  have hz1 : (p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) = (p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) := by
    rw [Nat.cast_add, Nat.cast_one, zpow_add₀ hpq, zpow_one, mul_comm]
  have hz2 : (p : ℚ_[p]) ^ ((n + 2 : ℕ) : ℤ) =
      (p : ℚ_[p]) * (p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) := by
    rw [Nat.cast_add, Nat.cast_ofNat, zpow_add₀ hpq, zpow_two]; ring
  have hinv_p : (p : ℚ_[p]) * (p : ℚ_[p])⁻¹ = 1 := mul_inv_cancel₀ hpq
  have heta : paramodALMat p (n + 2) * paramodEtaMat p =
      paramodCenterMat zP * paramodEtaMat p * paramodALMat p n := by
    have h30 : -((p : ℚ_[p]) ^ ((n + 2 : ℕ) : ℤ)) =
        -((p : ℚ_[p]) * ((p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ))) := by rw [hz2]; ring
    have h21 : -((p : ℚ_[p]) * ((p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ)) * (p : ℚ_[p])⁻¹) =
        -((p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ)) := by
      congr 1
      calc (p : ℚ_[p]) * ((p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ)) * (p : ℚ_[p])⁻¹
          = (p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) * ((p : ℚ_[p]) * (p : ℚ_[p])⁻¹) := by ring
        _ = (p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) := by rw [hinv_p, mul_one]
    ext : 1
    · apply Matrix.ext
      refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩ <;> refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
      all_goals
        (simp only [paramodGSp4_mul_mat, paramodALMat_mat, paramodEtaMat_mat, paramodCenterMat_mat,
          Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_four, smul_eq_mul,
          paramodMat4_apply, paramodVec4_zero, paramodVec4_one, paramodVec4_two, paramodVec4_three,
          zP, Units.val_mk0, ite_true, ite_false, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul,
          add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_zero, hinv_p, h21, h30];
         first | done | ring)
    · ext
      simp only [paramodGSp4_mul_sim, Units.val_mul, paramodALMat_sim, paramodEtaMat_sim,
        paramodCenterMat_sim, mul_one, zP, Units.val_mk0]
      exact hz2
  have htp : ∀ o : Option (ZMod p),
      paramodALMat p (n + 1) * paramodThetaPrimeCoset p n o =
        paramodThetaCoset p o * paramodALMat p n := by
    intro o
    have hpn : (p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ)) = 1 := by
      rw [Nat.cast_add, Nat.cast_one, ← zpow_add₀ hpq]; norm_num
    ext : 1
    · cases o with
      | some c =>
        have h20 : -((p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) *
            ((c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ)))) = -(c.val : ℚ_[p]) := by
          rw [← hz1]
          calc -((p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) *
                ((c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ))))
              = -(c.val : ℚ_[p]) *
                  ((p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ))) := by ring
            _ = -(c.val : ℚ_[p]) := by rw [hpn, mul_one]
        apply Matrix.ext
        refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩ <;> refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
        all_goals
          simp only [paramodGSp4_mul_mat, paramodALMat_mat, paramodThetaPrimeCoset_mat_some,
            paramodThetaCoset_mat_some, Matrix.mul_apply, Fin.sum_univ_four, paramodMat4_apply,
            paramodVec4_zero, paramodVec4_one, paramodVec4_two, paramodVec4_three, mul_zero,
            zero_mul, add_zero, zero_add, mul_one, neg_mul, mul_neg, neg_zero, h20, hz1]
      | none =>
        have h20 : (p : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) *
            (p : ℚ_[p]) ^ (-((n + 1 : ℕ) : ℤ)) = 1 := by
          rw [← hz1, ← zpow_add₀ hpq, add_neg_cancel, zpow_zero]
        apply Matrix.ext
        refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩ <;> refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
        all_goals
          simp only [paramodGSp4_mul_mat, paramodALMat_mat, paramodThetaPrimeCoset_mat_none,
            paramodThetaCoset_mat_none, Matrix.mul_apply, Fin.sum_univ_four, paramodMat4_apply,
            paramodVec4_zero, paramodVec4_one, paramodVec4_two, paramodVec4_three, mul_zero,
            zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg, neg_zero,
            h20, hz1]
    · ext
      simp only [paramodGSp4_mul_sim, Units.val_mul, paramodALMat_sim, paramodThetaPrimeCoset_sim,
        paramodThetaCoset_sim, mul_one]
      exact hz1
  have ht : ∀ o : Option (ZMod p),
      paramodALMat p (n + 1) * paramodThetaCoset p o =
        paramodCenterMat zP * paramodThetaPrimeCoset p n o * paramodALMat p n := by
    intro o
    set uN : ℚ_[p]ˣ := Units.mk0 ((p : ℚ_[p]) ^ (n : ℤ)) (zpow_ne_zero _ hpq)
    set uN1 : ℚ_[p]ˣ := Units.mk0 ((p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ)) (zpow_ne_zero _ hpq)
    have hsq1 : paramodALMat p (n + 1) * paramodALMat p (n + 1) = paramodCenterMat (-uN1) :=
      (paramod_alMat_normalizes_and_involutive p (n + 1)).2.1
    have hsq0 : paramodALMat p n * paramodALMat p n = paramodCenterMat (-uN) :=
      (paramod_alMat_normalizes_and_involutive p n).2.1
    have hmul_z : (-uN1) = zP * (-uN) := by
      ext; simp only [Units.val_neg, Units.val_mul, uN1, uN, zP, Units.val_mk0, mul_neg]
      exact congrArg Neg.neg hz1
    have hcenter_mul : paramodCenterMat (-uN1) = paramodCenterMat zP * paramodCenterMat (-uN) := by
      rw [hmul_z]; exact map_mul (paramodCenterHom ℚ_[p]) zP (-uN)
    have hc1 := (paramod_gsp4_center_comm_and_sim ℚ_[p] (-uN)
      (paramodThetaPrimeCoset p n o)).1
    have hstep : paramodALMat p (n + 1) * (paramodThetaCoset p o * paramodALMat p n) =
        paramodCenterMat zP * paramodThetaPrimeCoset p n o *
          (paramodALMat p n * paramodALMat p n) := by
      rw [← htp o, ← mul_assoc, hsq1, hcenter_mul, mul_assoc, hc1, ← mul_assoc, hsq0]
    have hcancel := congrArg (· * (paramodALMat p n)⁻¹) hstep
    simpa [mul_assoc] using hcancel
  refine ⟨heta, htp, ht, ?_, ?_, ?_⟩
  · ext v
    simp only [LinearMap.comp_apply, paramodALOp_val, paramodEtaOp_val]
    calc ρ (paramodALMat p (n + 2)) (ρ (paramodEtaMat p) v.1)
        = ρ (paramodALMat p (n + 2) * paramodEtaMat p) v.1 := by rw [map_mul]; rfl
      _ = ρ (paramodCenterMat zP * paramodEtaMat p * paramodALMat p n) v.1 := by rw [heta]
      _ = ρ (paramodCenterMat zP) (ρ (paramodEtaMat p) (ρ (paramodALMat p n) v.1)) := by
          simp only [map_mul]; rfl
      _ = ρ (paramodEtaMat p) (ρ (paramodALMat p n) v.1) := by rw [hcc]; rfl
  · ext v
    simp only [LinearMap.comp_apply, paramodALOp_val, paramodThetaPrimeOp_val, paramodThetaOp_val,
      map_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    calc ρ (paramodALMat p (n + 1)) (ρ (paramodThetaPrimeCoset p n o) v.1)
        = ρ (paramodALMat p (n + 1) * paramodThetaPrimeCoset p n o) v.1 := by rw [map_mul]; rfl
      _ = ρ (paramodThetaCoset p o * paramodALMat p n) v.1 := by rw [htp o]
      _ = ρ (paramodThetaCoset p o) (ρ (paramodALMat p n) v.1) := by rw [map_mul]; rfl
  · ext v
    simp only [LinearMap.comp_apply, paramodALOp_val, paramodThetaPrimeOp_val, paramodThetaOp_val,
      map_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    calc ρ (paramodALMat p (n + 1)) (ρ (paramodThetaCoset p o) v.1)
        = ρ (paramodALMat p (n + 1) * paramodThetaCoset p o) v.1 := by rw [map_mul]; rfl
      _ = ρ (paramodCenterMat zP * paramodThetaPrimeCoset p n o * paramodALMat p n) v.1 := by
          rw [ht o]
      _ = ρ (paramodCenterMat zP)
            (ρ (paramodThetaPrimeCoset p n o) (ρ (paramodALMat p n) v.1)) := by
          simp only [map_mul]; rfl
      _ = ρ (paramodThetaPrimeCoset p n o) (ρ (paramodALMat p n) v.1) := by rw [hcc]; rfl

end AtkinLehnerOperator

/-! ### 3. Local Root Numbers $\epsilon(1/2, \pi)$ for Iwahori-Spherical and Steinberg Types -/

section LocalRootNumbers

/-- Predicate asserting that $(F, N)$ is an unramified $4$-dimensional symplectic Weil--Deligne
pair over $K$ with Frobenius similitude $q \in K^\times$: $\mu(F) = q$, $N \in \mathfrak{sp}_4(K)$
($N^T J + J N = 0$), $N^4 = 0$, and $F N = q^{-1} N F$. -/
@[expose]
def ParamodIsSympWD {K : Type*} [Field K] (F : ParamodGSp4 K) (N : Matrix (Fin 4) (Fin 4) K)
    (q : Kˣ) : Prop :=
  F.sim = q ∧
    Nᵀ * paramodSympJ K + paramodSympJ K * N = 0 ∧
    N ^ 4 = 0 ∧
    F.mat * N = ((q : K)⁻¹) • (N * F.mat)

private lemma wd_frob_preserves_ker {K : Type*} [Field K] {F : ParamodGSp4 K}
    {N : Matrix (Fin 4) (Fin 4) K} {q : Kˣ} (hWD : ParamodIsSympWD F N q) :
    LinearMap.ker (Matrix.toLin' N) ≤
      Submodule.comap (Matrix.toLin' F.mat) (LinearMap.ker (Matrix.toLin' N)) := by
  intro v hv
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  rw [LinearMap.mem_ker] at hv
  change N *ᵥ (F.mat *ᵥ v) = 0
  have h1 : F.mat *ᵥ (N *ᵥ v) = 0 := by
    change F.mat *ᵥ (Matrix.toLin' N v) = 0
    rw [hv, Matrix.mulVec_zero]
  have h2 : ((q : K)⁻¹) • (N *ᵥ (F.mat *ᵥ v)) = 0 := by
    rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← hWD.2.2.2, ← Matrix.mulVec_mulVec]
    exact h1
  exact (smul_eq_zero.mp h2).resolve_left (inv_ne_zero q.ne_zero)

/-- Artin / paramodular conductor $a(N) = \dim_K (K^4 / \ker N) = 4 - \dim_K \ker N$ of a
nilpotent monodromy operator $N \in \mathfrak{sp}_4(K)$. -/
@[expose]
noncomputable def paramodWDConductor {K : Type*} [Field K] (N : Matrix (Fin 4) (Fin 4) K) : ℕ :=
  Module.finrank K ((Fin 4 → K) ⧸ LinearMap.ker (Matrix.toLin' N))

/-- Induced normalized Frobenius endomorphism $(-q^{-1} F)$ on the quotient $K^4 / \ker N$. -/
@[expose]
noncomputable def paramodWDQuotEnd {K : Type*} [Field K] (F : ParamodGSp4 K)
    (N : Matrix (Fin 4) (Fin 4) K) (q : Kˣ) (hWD : ParamodIsSympWD F N q) :
    ((Fin 4 → K) ⧸ LinearMap.ker (Matrix.toLin' N)) →ₗ[K]
      ((Fin 4 → K) ⧸ LinearMap.ker (Matrix.toLin' N)) :=
  (-((q : K)⁻¹)) •
    Submodule.mapQ (LinearMap.ker (Matrix.toLin' N)) (LinearMap.ker (Matrix.toLin' N))
      (Matrix.toLin' F.mat) (by exact wd_frob_preserves_ker hWD)

/-- Deligne's exact local root number
$\epsilon(1/2, (F, N)) = \det(-q^{-1} F \mid K^4 / \ker N)$ for an unramified symplectic
Weil--Deligne pair $(F, N)$. -/
@[expose]
noncomputable def paramodWDRootNumber {K : Type*} [Field K] (F : ParamodGSp4 K)
    (N : Matrix (Fin 4) (Fin 4) K) (q : Kˣ) (hWD : ParamodIsSympWD F N q) : K :=
  LinearMap.det (paramodWDQuotEnd F N q hWD)

/-- General unramified quadratic-twist law for local root numbers: replacing $F$ by $-F$ preserves
symplectic Weil--Deligne admissibility and multiplies $\epsilon(1/2, (F, N))$ by
$(-1)^{a(N)}$. -/
theorem paramod_wd_quadTwist_rootNumber {K : Type*} [Field K] (F : ParamodGSp4 K)
    (N : Matrix (Fin 4) (Fin 4) K) (q : Kˣ) (hWD : ParamodIsSympWD F N q) :
    ∃ hTw : ParamodIsSympWD (paramodCenterMat (-1 : Kˣ) * F) N q,
      paramodWDRootNumber (paramodCenterMat (-1 : Kˣ) * F) N q hTw =
        (-1 : K) ^ (paramodWDConductor N) * paramodWDRootNumber F N q hWD := by
  have hTw : ParamodIsSympWD (paramodCenterMat (-1 : Kˣ) * F) N q := by
    refine ⟨by simp [hWD.1], hWD.2.1, hWD.2.2.1, ?_⟩
    rw [paramodGSp4_mul_mat, paramodCenterMat_mat]
    simp only [Units.val_neg, Units.val_one, neg_one_smul, neg_mul, Matrix.mul_neg,
      Matrix.one_mul, hWD.2.2.2, smul_neg]
  refine ⟨hTw, ?_⟩
  have hqend : paramodWDQuotEnd (paramodCenterMat (-1 : Kˣ) * F) N q hTw =
      (-1 : K) • paramodWDQuotEnd F N q hWD := by
    apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [paramodWDQuotEnd, LinearMap.smul_apply, LinearMap.neg_apply, Submodule.mapQ_apply,
      paramodGSp4_mul_mat, paramodCenterMat_mat, Units.val_neg, Units.val_one, neg_one_smul,
      neg_mul, Matrix.one_mul, map_neg, Submodule.Quotient.mk_neg, smul_neg]
  rw [paramodWDRootNumber, hqend, LinearMap.det_smul]
  rfl

/-- Diagonal matrix $\mathrm{diag}(d_0, d_1, d_2, d_3) \in \mathrm{GSp}_4(K)$ of similitude $q$
when $d_0 d_2 = d_1 d_3 = q$. -/
@[expose]
def paramodWDFrobDiag {K : Type*} [Field K] (d0 d1 d2 d3 : K) (q : Kˣ)
    (h02 : d0 * d2 = q) (h13 : d1 * d3 = q) : ParamodGSp4 K where
  mat := paramodMat4
    (paramodVec4 d0 0 0 0) (paramodVec4 0 d1 0 0)
    (paramodVec4 0 0 d2 0) (paramodVec4 0 0 0 d3)
  sim := q
  is_symp := by
    change _ * paramodSympJ K * _ = _
    rw [al_sympJ_eq]
    have h20 : -(d2 * d0) = -((q : K)) := by rw [mul_comm, h02]
    have h31 : -(d3 * d1) = -((q : K)) := by rw [mul_comm, h13]
    refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Fin.sum_univ_four, smul_eq_mul, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
        paramodVec4_two, paramodVec4_three, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, neg_mul, mul_neg, h02, h13, h20, h31]

/-- Matrix projection of `paramodWDFrobDiag`. -/
@[simp] theorem paramodWDFrobDiag_mat {K : Type*} [Field K] (d0 d1 d2 d3 : K) (q : Kˣ)
    (h02 : d0 * d2 = q) (h13 : d1 * d3 = q) :
    (paramodWDFrobDiag d0 d1 d2 d3 q h02 h13).mat = paramodMat4
      (paramodVec4 d0 0 0 0) (paramodVec4 0 d1 0 0)
      (paramodVec4 0 0 d2 0) (paramodVec4 0 0 0 d3) := rfl

/-- Similitude projection of `paramodWDFrobDiag`. -/
@[simp] theorem paramodWDFrobDiag_sim {K : Type*} [Field K] (d0 d1 d2 d3 : K) (q : Kˣ)
    (h02 : d0 * d2 = q) (h13 : d1 * d3 = q) :
    (paramodWDFrobDiag d0 d1 d2 d3 q h02 h13).sim = q := rfl

/-- Symplectic monodromy matrix $E_{1, 3} \in \mathfrak{sp}_4(K)$ for Type IIa (conductor $1$). -/
@[expose]
def paramodWDMonoIIa (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  paramodMat4 (paramodVec4 0 0 0 0) (paramodVec4 0 0 0 1)
    (paramodVec4 0 0 0 0) (paramodVec4 0 0 0 0)

/-- Symplectic monodromy matrix $E_{0, 3} + E_{1, 2} \in \mathfrak{sp}_4(K)$ for Type IIIa
(conductor $2$). -/
@[expose]
def paramodWDMonoIIIa (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  paramodMat4 (paramodVec4 0 0 0 1) (paramodVec4 0 0 1 0)
    (paramodVec4 0 0 0 0) (paramodVec4 0 0 0 0)

/-- Symplectic monodromy matrix $E_{0, 1} + E_{1, 3} - E_{3, 2} \in \mathfrak{sp}_4(K)$ for the
Steinberg Type IVa (single $4$-dimensional Jordan block, conductor $3$). -/
@[expose]
def paramodWDMonoIVa (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  paramodMat4 (paramodVec4 0 1 0 0) (paramodVec4 0 0 0 1)
    (paramodVec4 0 0 0 0) (paramodVec4 0 0 (-1) 0)

/-- Symplectic monodromy matrix $E_{0, 2} + E_{1, 3} \in \mathfrak{sp}_4(K)$ for Types Va and VIa
(conductor $2$). -/
@[expose]
def paramodWDMonoVaVIa (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  paramodMat4 (paramodVec4 0 0 1 0) (paramodVec4 0 0 0 1)
    (paramodVec4 0 0 0 0) (paramodVec4 0 0 0 0)

/-- Atkin--Lehner newform sign $\varepsilon_\pi \in \{+1, -1\}$ attached to each generic
Iwahori-spherical type in Roberts--Schmidt Table A.9, parameterized by the unramified quadratic
character sign $\eta \in \{+1, -1\}$ for Types IIa and IVa. -/
@[expose]
def paramodIwahoriALSign (t : ParamodIwahoriType) (η : ℤ) : ℤ :=
  match t with
  | .typeI => 1
  | .typeIIa => -η
  | .typeIIIa => 1
  | .typeIVa => -η
  | .typeVa => -1
  | .typeVIa => 1
  | _ => 1

private lemma wd_quot_det_of_proj {K : Type*} [Field K] {a : ℕ} {F : ParamodGSp4 K}
    {N : Matrix (Fin 4) (Fin 4) K} {q : Kˣ} (hWD : ParamodIsSympWD F N q)
    (proj : (Fin 4 → K) →ₗ[K] (Fin a → K))
    (hker : LinearMap.ker proj = LinearMap.ker (Matrix.toLin' N))
    (hsurj : Function.Surjective proj) (d : Fin a → K)
    (hdiag : ∀ v : Fin 4 → K, proj ((-((q : K)⁻¹)) • (F.mat *ᵥ v)) =
      Matrix.diagonal d *ᵥ proj v) :
    paramodWDConductor N = a ∧ paramodWDRootNumber F N q hWD = ∏ i : Fin a, d i := by
  let e : ((Fin 4 → K) ⧸ LinearMap.ker (Matrix.toLin' N)) ≃ₗ[K] (Fin a → K) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)
  refine ⟨by rw [paramodWDConductor, LinearEquiv.finrank_eq e, Module.finrank_fin_fun], ?_⟩
  have he : ∀ u : Fin 4 → K, e (Submodule.Quotient.mk u) = proj u := fun _ ↦ rfl
  have hconj : (e : _ →ₗ[K] _).comp ((paramodWDQuotEnd F N q hWD).comp (e.symm : _ →ₗ[K] _)) =
      Matrix.toLin' (Matrix.diagonal d) := by
    apply LinearMap.ext; intro x
    obtain ⟨v, hv⟩ := e.surjective x
    rw [← hv, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    simp only [paramodWDQuotEnd, LinearMap.smul_apply, Submodule.mapQ_apply, map_smul, he,
      Matrix.toLin'_apply]
    simpa [map_smul] using hdiag w
  rw [paramodWDRootNumber, ← LinearMap.det_conj (paramodWDQuotEnd F N q hWD) e, hconj,
    LinearMap.det_toLin', Matrix.det_diagonal]

private lemma wd_diag_2d_rootNumber {K : Type*} [Field K] {d0 d1 d2 d3 : K} {q : Kˣ}
    {h02 : d0 * d2 = q} {h13 : d1 * d3 = q} {N : Matrix (Fin 4) (Fin 4) K}
    (hWD : ParamodIsSympWD (paramodWDFrobDiag d0 d1 d2 d3 q h02 h13) N q)
    (hker_iff : ∀ v : Fin 4 → K, (v 2 = 0 ∧ v 3 = 0) ↔ N *ᵥ v = 0) :
    paramodWDConductor N = 2 ∧
      paramodWDRootNumber (paramodWDFrobDiag d0 d1 d2 d3 q h02 h13) N q hWD =
        (-((q : K)⁻¹ * d2)) * (-((q : K)⁻¹ * d3)) := by
  let proj : (Fin 4 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v i ↦ if i = 0 then v 2 else v 3
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl }
  have hker : LinearMap.ker proj = LinearMap.ker (Matrix.toLin' N) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply, ← hker_iff v]
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply]
    exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
      fun ⟨h2, h3⟩ i ↦ by fin_cases i <;> simp [h2, h3]⟩
  have hsurj : Function.Surjective proj := fun y ↦
    ⟨paramodVec4 0 0 (y 0) (y 1), by ext i; fin_cases i <;> rfl⟩
  have hres := wd_quot_det_of_proj hWD proj hker hsurj
    (fun i ↦ if i = 0 then -((q : K)⁻¹ * d2) else -((q : K)⁻¹ * d3)) (fun v ↦ by
      ext i; rw [Matrix.mulVec_diagonal]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;>
      · simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, paramodWDFrobDiag_mat, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
          paramodVec4_two, paramodVec4_three, Pi.smul_apply, smul_eq_mul, ite_true, ite_false,
          Fin.isValue, Fin.reduceEq]; ring)
  simpa [Fin.prod_univ_two] using hres

private lemma wd_exists_intro {P : Prop} {Q : P → Prop} (hP : P) (hQ : ∀ h : P, Q h) :
    ∃ h : P, Q h := ⟨hP, hQ hP⟩

private lemma wd_nilp_sq_zero {K : Type*} [Field K] (N : Matrix (Fin 4) (Fin 4) K)
    (h2 : N * N = 0) : N ^ 4 = 0 := by
  have h4 : N ^ 4 = (N * N) * (N * N) := by simp [pow_succ, mul_assoc]
  rw [h4, h2, zero_mul]

/-- Exact compatibility of local root numbers $\epsilon(1/2, \pi)$ with paramodular conductors
and Atkin--Lehner newform signs across all six generic Iwahori-spherical and Steinberg types
(I, IIa, IIIa, IVa, Va, VIa) over any field $K$: each type is realized by an explicit symplectic
Weil--Deligne pair $(F, N)$ with exact conductor $(0, 1, 2, 3, 2, 2)$ and exact root number
$(+1, -\eta, +1, -\eta, -1, +1)$. -/
theorem paramod_wd_iwahori_rootNumbers_and_steinberg {K : Type*} [Field K] (q α β : Kˣ)
    (η : K) (hη : η * η = 1) :
    (let FI := paramodWDFrobDiag (α : K) (β : K) ((q : K) * (α : K)⁻¹) ((q : K) * (β : K)⁻¹) q
        (by rw [mul_comm (q : K), ← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul])
        (by rw [mul_comm (q : K), ← mul_assoc, mul_inv_cancel₀ β.ne_zero, one_mul])
      ∃ h : ParamodIsSympWD FI 0 q,
        paramodWDConductor (0 : Matrix (Fin 4) (Fin 4) K) = 0 ∧
        paramodWDRootNumber FI 0 q h = 1) ∧
    (let FIIa := paramodWDFrobDiag (α : K) η ((q : K) * (α : K)⁻¹) ((q : K) * η) q
        (by rw [mul_comm (q : K), ← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul])
        (by calc η * ((q : K) * η) = (q : K) * (η * η) := by ring
              _ = q := by rw [hη, mul_one])
      ∃ h : ParamodIsSympWD FIIa (paramodWDMonoIIa K) q,
        paramodWDConductor (paramodWDMonoIIa K) = 1 ∧
        paramodWDRootNumber FIIa (paramodWDMonoIIa K) q h = -η) ∧
    (let FIIIa := paramodWDFrobDiag (α : K) (α : K)⁻¹ ((q : K) * (α : K)⁻¹) ((q : K) * α) q
        (by rw [mul_comm (q : K), ← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul])
        (by rw [mul_comm (q : K), ← mul_assoc, inv_mul_cancel₀ α.ne_zero, one_mul])
      ∃ h : ParamodIsSympWD FIIIa (paramodWDMonoIIIa K) q,
        paramodWDConductor (paramodWDMonoIIIa K) = 2 ∧
        paramodWDRootNumber FIIIa (paramodWDMonoIIIa K) q h = 1) ∧
    (let FIVa := paramodWDFrobDiag (η * (q : K)⁻¹) η (η * (q : K) ^ 2) (η * (q : K)) q
        (by calc (η * (q : K)⁻¹) * (η * (q : K) ^ 2)
                = (η * η) * ((q : K)⁻¹ * (q : K)) * (q : K) := by ring
              _ = q := by rw [hη, inv_mul_cancel₀ q.ne_zero]; ring)
        (by calc η * (η * (q : K)) = (η * η) * (q : K) := by ring
              _ = q := by rw [hη, one_mul])
      ∃ h : ParamodIsSympWD FIVa (paramodWDMonoIVa K) q,
        paramodWDConductor (paramodWDMonoIVa K) = 3 ∧
        paramodWDRootNumber FIVa (paramodWDMonoIVa K) q h = -η) ∧
    (let FVa := paramodWDFrobDiag η (-η) ((q : K) * η) (-((q : K) * η)) q
        (by calc η * ((q : K) * η) = (q : K) * (η * η) := by ring
              _ = q := by rw [hη, mul_one])
        (by calc (-η) * (-((q : K) * η)) = (q : K) * (η * η) := by ring
              _ = q := by rw [hη, mul_one])
      ∃ h : ParamodIsSympWD FVa (paramodWDMonoVaVIa K) q,
        paramodWDConductor (paramodWDMonoVaVIa K) = 2 ∧
        paramodWDRootNumber FVa (paramodWDMonoVaVIa K) q h = -1) ∧
    (let FVIa := paramodWDFrobDiag η η ((q : K) * η) ((q : K) * η) q
        (by calc η * ((q : K) * η) = (q : K) * (η * η) := by ring
              _ = q := by rw [hη, mul_one])
        (by calc η * ((q : K) * η) = (q : K) * (η * η) := by ring
              _ = q := by rw [hη, mul_one])
      ∃ h : ParamodIsSympWD FVIa (paramodWDMonoVaVIa K) q,
        paramodWDConductor (paramodWDMonoVaVIa K) = 2 ∧
        paramodWDRootNumber FVIa (paramodWDMonoVaVIa K) q h = 1) := by
  have hqi : (q : K)⁻¹ * (q : K) = 1 := inv_mul_cancel₀ q.ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨rfl, by simp, by simp, by simp⟩, ?_, ?_⟩
    · have hker : LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin 4) (Fin 4) K)) = ⊤ := by
        ext v; simp
      have hsub : Subsingleton ((Fin 4 → K) ⧸
          LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin 4) (Fin 4) K))) := by
        rw [hker]; infer_instance
      rw [paramodWDConductor, Module.finrank_zero_of_subsingleton]
    · have hker : LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin 4) (Fin 4) K)) = ⊤ := by
        ext v; simp
      have hsub : Subsingleton ((Fin 4 → K) ⧸
          LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin 4) (Fin 4) K))) := by
        rw [hker]; infer_instance
      exact LinearMap.det_eq_one_of_subsingleton _
  · refine wd_exists_intro ?_ fun hWD ↦ ?_
    · refine ⟨rfl, ?_, wd_nilp_sq_zero _ (by
        refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        all_goals simp [paramodWDMonoIIa, Matrix.mul_apply, Fin.sum_univ_four]), ?_⟩
      · rw [al_sympJ_eq]
        refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        all_goals (simp only [paramodWDMonoIIa, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_four, paramodMat4_apply,
          paramodVec4_zero, paramodVec4_one, paramodVec4_two, paramodVec4_three]; ring)
      · refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        all_goals simp only [paramodWDFrobDiag_mat, paramodWDMonoIIa, Matrix.mul_apply,
          Matrix.smul_apply, Fin.sum_univ_four, smul_eq_mul, paramodMat4_apply, paramodVec4_zero,
          paramodVec4_one, paramodVec4_two, paramodVec4_three, mul_zero, zero_mul, add_zero,
          zero_add, one_mul, mul_one, ← mul_assoc, hqi]
    · let proj : (Fin 4 → K) →ₗ[K] (Fin 1 → K) :=
        { toFun := fun v _ ↦ v 3, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hker : LinearMap.ker proj = LinearMap.ker (Matrix.toLin' (paramodWDMonoIIa K)) := by
        ext v
        simp only [LinearMap.mem_ker, proj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply,
          paramodWDMonoIIa, funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        exact ⟨fun hv i ↦ by fin_cases i <;> simp [hv 0], fun hv _ ↦ by simpa using hv 1⟩
      have hsurj : Function.Surjective proj := fun y ↦
        ⟨paramodVec4 0 0 0 (y 0), by ext i; fin_cases i; rfl⟩
      have hres := wd_quot_det_of_proj hWD proj hker hsurj (fun _ ↦ -η) (fun v ↦ by
        ext i; rw [Matrix.mulVec_diagonal]; fin_cases i
        simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, paramodWDFrobDiag_mat, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
          paramodVec4_two, paramodVec4_three, Pi.smul_apply, smul_eq_mul, zero_mul,
          add_zero, zero_add]
        linear_combination -(η * v 3) * hqi)
      simpa using hres
  · refine wd_exists_intro ?_ fun hWD ↦ ?_
    · refine ⟨rfl, ?_, wd_nilp_sq_zero _ (by
        refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        all_goals simp [paramodWDMonoIIIa, Matrix.mul_apply, Fin.sum_univ_four]), ?_⟩
      · rw [al_sympJ_eq]
        refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        all_goals (simp only [paramodWDMonoIIIa, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_four, paramodMat4_apply,
          paramodVec4_zero, paramodVec4_one, paramodVec4_two, paramodVec4_three]; ring)
      · refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        all_goals simp only [paramodWDFrobDiag_mat, paramodWDMonoIIIa, Matrix.mul_apply,
          Matrix.smul_apply, Fin.sum_univ_four, smul_eq_mul, paramodMat4_apply, paramodVec4_zero,
          paramodVec4_one, paramodVec4_two, paramodVec4_three, mul_zero, zero_mul, add_zero,
          zero_add, one_mul, mul_one, ← mul_assoc, hqi]
    · have hres := wd_diag_2d_rootNumber hWD (fun v ↦ by
        simp only [paramodWDMonoIIIa, funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]
        exact ⟨fun ⟨h2, h3⟩ i ↦ by fin_cases i <;> simp [h2, h3],
          fun h ↦ ⟨by simpa using h 1, by simpa using h 0⟩⟩)
      refine ⟨hres.1, ?_⟩
      rw [hres.2]
      calc -((q : K)⁻¹ * ((q : K) * (α : K)⁻¹)) * -((q : K)⁻¹ * ((q : K) * (α : K)))
          = (((q : K)⁻¹ * (q : K)) * ((q : K)⁻¹ * (q : K))) * ((α : K)⁻¹ * (α : K)) := by ring
        _ = 1 := by rw [hqi, inv_mul_cancel₀ α.ne_zero]; ring
  · refine wd_exists_intro ?_ fun hWD ↦ ?_
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [al_sympJ_eq]
        refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        all_goals (simp only [paramodWDMonoIVa, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_four, paramodMat4_apply,
          paramodVec4_zero, paramodVec4_one, paramodVec4_two, paramodVec4_three]; ring)
      · have h2 : paramodWDMonoIVa K ^ 2 =
            paramodMat4 (paramodVec4 0 0 0 1) (paramodVec4 0 0 (-1) 0)
              (paramodVec4 0 0 0 0) (paramodVec4 0 0 0 0) := by
          rw [pow_two]
          refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
          all_goals simp [paramodWDMonoIVa, Matrix.mul_apply, Fin.sum_univ_four]
        have h4 : paramodWDMonoIVa K ^ 4 = paramodWDMonoIVa K ^ 2 * paramodWDMonoIVa K ^ 2 := by
          simp [pow_succ, mul_assoc]
        rw [h4, h2]
        refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        all_goals simp [Matrix.mul_apply, Fin.sum_univ_four]
      · have h13 : (q : K)⁻¹ * (η * (q : K)) = η := by linear_combination η * hqi
        have h32 : (q : K)⁻¹ * (η * (q : K) ^ 2) = η * (q : K) := by
          linear_combination η * (q : K) * hqi
        refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        all_goals (simp only [paramodWDFrobDiag_mat, paramodWDMonoIVa, Matrix.mul_apply,
          Matrix.smul_apply, Fin.sum_univ_four, smul_eq_mul, paramodMat4_apply, paramodVec4_zero,
          paramodVec4_one, paramodVec4_two, paramodVec4_three, mul_zero, zero_mul, add_zero,
          zero_add, one_mul, mul_one, mul_neg, neg_mul, neg_zero, h13, h32]; first | done | ring)
    · let proj : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
        { toFun := fun v i ↦ match i with | ⟨0, _⟩ => v 1 | ⟨1, _⟩ => v 2 | ⟨2, _⟩ => v 3
          map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl }
      have hker : LinearMap.ker proj = LinearMap.ker (Matrix.toLin' (paramodWDMonoIVa K)) := by
        ext v
        simp only [LinearMap.mem_ker, proj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply,
          paramodWDMonoIVa, funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        refine ⟨fun hv i ↦ by fin_cases i <;> simp [hv 0, hv 1, hv 2], fun hv i ↦ ?_⟩
        fin_cases i
        · simpa using hv 0
        · simpa using hv 3
        · simpa using hv 1
      have hsurj : Function.Surjective proj := fun y ↦
        ⟨paramodVec4 0 (y 0) (y 1) (y 2), by ext i; fin_cases i <;> rfl⟩
      let d : Fin 3 → K := fun i ↦
        match i with | ⟨0, _⟩ => -(η * (q : K)⁻¹) | ⟨1, _⟩ => -(η * (q : K)) | ⟨2, _⟩ => -η
      have hres := wd_quot_det_of_proj hWD proj hker hsurj d (fun v ↦ by
        ext i; rw [Matrix.mulVec_diagonal]; fin_cases i
        · simp only [proj, d, LinearMap.coe_mk, AddHom.coe_mk, paramodWDFrobDiag_mat, Matrix.mulVec,
            dotProduct, Fin.sum_univ_four, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
            paramodVec4_two, paramodVec4_three, Pi.smul_apply, smul_eq_mul, zero_mul,
            add_zero, zero_add]
          ring
        · simp only [proj, d, LinearMap.coe_mk, AddHom.coe_mk, paramodWDFrobDiag_mat, Matrix.mulVec,
            dotProduct, Fin.sum_univ_four, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
            paramodVec4_two, paramodVec4_three, Pi.smul_apply, smul_eq_mul, zero_mul,
            add_zero, zero_add]
          linear_combination -(η * (q : K) * v 2) * hqi
        · simp only [proj, d, LinearMap.coe_mk, AddHom.coe_mk, paramodWDFrobDiag_mat, Matrix.mulVec,
            dotProduct, Fin.sum_univ_four, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
            paramodVec4_two, paramodVec4_three, Pi.smul_apply, smul_eq_mul, zero_mul,
            add_zero, zero_add]
          linear_combination -(η * v 3) * hqi)
      refine ⟨hres.1, ?_⟩
      rw [hres.2, Fin.prod_univ_three]; dsimp [d]
      calc -(η * (q : K)⁻¹) * -(η * (q : K)) * -η
          = -(η * η) * ((q : K)⁻¹ * (q : K)) * η := by ring
        _ = -η := by rw [hη, hqi]; ring
  · have hlie : (paramodWDMonoVaVIa K)ᵀ * paramodSympJ K +
        paramodSympJ K * paramodWDMonoVaVIa K = 0 := by
      rw [al_sympJ_eq]
      refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
      all_goals (simp only [paramodWDMonoVaVIa, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_four, paramodMat4_apply,
        paramodVec4_zero, paramodVec4_one, paramodVec4_two, paramodVec4_three]; ring)
    have hnilp : paramodWDMonoVaVIa K ^ 4 = 0 := wd_nilp_sq_zero _ (by
      refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
      all_goals simp [paramodWDMonoVaVIa, Matrix.mul_apply, Fin.sum_univ_four])
    have hkerV : ∀ v : Fin 4 → K, (v 2 = 0 ∧ v 3 = 0) ↔ paramodWDMonoVaVIa K *ᵥ v = 0 := fun v ↦ by
      simp only [paramodWDMonoVaVIa, funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
      exact ⟨fun ⟨h2, h3⟩ i ↦ by fin_cases i <;> simp [h2, h3],
        fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩
    refine ⟨wd_exists_intro ?_ fun hWD1 ↦ ?_, wd_exists_intro ?_ fun hWD2 ↦ ?_⟩
    · refine ⟨rfl, hlie, hnilp, ?_⟩
      refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
      all_goals simp only [paramodWDFrobDiag_mat, paramodWDMonoVaVIa, Matrix.mul_apply,
        Matrix.smul_apply, Fin.sum_univ_four, smul_eq_mul, paramodMat4_apply, paramodVec4_zero,
        paramodVec4_one, paramodVec4_two, paramodVec4_three, mul_zero, zero_mul, add_zero,
        zero_add, one_mul, mul_one, mul_neg, neg_zero, ← mul_assoc, hqi]
    · have hres1 := wd_diag_2d_rootNumber hWD1 hkerV
      exact ⟨hres1.1, by
        rw [hres1.2]; linear_combination -((q : K)⁻¹ * (q : K) + 1) * η * η * hqi - hη⟩
    · refine ⟨rfl, hlie, hnilp, ?_⟩
      refine al_mat4_all ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
      all_goals simp only [paramodWDFrobDiag_mat, paramodWDMonoVaVIa, Matrix.mul_apply,
        Matrix.smul_apply, Fin.sum_univ_four, smul_eq_mul, paramodMat4_apply, paramodVec4_zero,
        paramodVec4_one, paramodVec4_two, paramodVec4_three, mul_zero, zero_mul, add_zero,
        zero_add, one_mul, mul_one, ← mul_assoc, hqi]
    · have hres2 := wd_diag_2d_rootNumber hWD2 hkerV
      exact ⟨hres2.1, by
        rw [hres2.2]; linear_combination ((q : K)⁻¹ * (q : K) + 1) * η * η * hqi + hη⟩
end LocalRootNumbers

/-! ### 4. Commutation with Unramified Hecke Operators $T(q), T_1(q^2)$ at $q \ne p$ -/

section UnramifiedHeckeCommutation

/-- Standard unramified Siegel Hecke generator $\Delta(q) = \mathrm{diag}(1, 1, q, q)
\in \mathrm{GSp}_4(K)$ of similitude $q$ (defining $T(q) = K_q \Delta(q) K_q$). -/
@[expose]
def paramodHeckeTMat (K : Type*) [Field K] (q : Kˣ) : ParamodGSp4 K :=
  paramodWDFrobDiag 1 1 (q : K) (q : K) q (one_mul _) (one_mul _)

/-- Matrix projection of `paramodHeckeTMat`. -/
@[simp] theorem paramodHeckeTMat_mat (K : Type*) [Field K] (q : Kˣ) :
    (paramodHeckeTMat K q).mat = paramodMat4
      (paramodVec4 1 0 0 0) (paramodVec4 0 1 0 0)
      (paramodVec4 0 0 (q : K) 0) (paramodVec4 0 0 0 (q : K)) := rfl

/-- Similitude projection of `paramodHeckeTMat`. -/
@[simp] theorem paramodHeckeTMat_sim (K : Type*) [Field K] (q : Kˣ) :
    (paramodHeckeTMat K q).sim = q := rfl

/-- Standard unramified Siegel Hecke generator $\Delta_1(q^2) = \mathrm{diag}(1, q, q^2, q)
\in \mathrm{GSp}_4(K)$ of similitude $q^2$ (defining $T_1(q^2) = K_q \Delta_1(q^2) K_q$). -/
@[expose]
def paramodHeckeT1Mat (K : Type*) [Field K] (q : Kˣ) : ParamodGSp4 K :=
  paramodWDFrobDiag 1 (q : K) ((q : K) ^ 2) (q : K) (q * q)
    (by simp [pow_two]) (by simp)

/-- Matrix projection of `paramodHeckeT1Mat`. -/
@[simp] theorem paramodHeckeT1Mat_mat (K : Type*) [Field K] (q : Kˣ) :
    (paramodHeckeT1Mat K q).mat = paramodMat4
      (paramodVec4 1 0 0 0) (paramodVec4 0 (q : K) 0 0)
      (paramodVec4 0 0 ((q : K) ^ 2) 0) (paramodVec4 0 0 0 (q : K)) := rfl

/-- Similitude projection of `paramodHeckeT1Mat`. -/
@[simp] theorem paramodHeckeT1Mat_sim (K : Type*) [Field K] (q : Kˣ) :
    (paramodHeckeT1Mat K q).sim = q * q := rfl

/-- Unramified spherical double coset $K_q \cdot g \cdot K_q \subset \mathrm{GSp}_4(\mathbb{Q}_q)$
where $K_q = K_q(1) = \mathrm{GSp}_4(\mathbb{Z}_q)$. -/
@[expose]
def paramodHeckeDoubleCoset (q : ℕ) [Fact q.Prime] (g : ParamodGSp4 ℚ_[q]) :
    Set (ParamodGSp4 ℚ_[q]) :=
  { x | ∃ k₁ ∈ paramodGroup q 0, ∃ k₂ ∈ paramodGroup q 0, x = k₁ * g * k₂ }

/-- Local Hecke operator on $K_q(1)$-fixed vectors defined by a finite family of left-coset
representatives `reps : ι → ParamodGSp4 ℚ_[q]` closed under left $K_q(1)$-permutation. -/
@[expose]
def paramodLocalHeckeOp {q : ℕ} [Fact q.Prime] {K : Type*} {V : Type*} {ι : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (ρ : ParamodGSp4 ℚ_[q] →* (V →ₗ[K] V)) (reps : ι → ParamodGSp4 ℚ_[q])
    (hperm : ∀ k ∈ paramodGroup q 0, ∃ σ : Equiv.Perm ι,
      ∀ i : ι, (reps (σ i))⁻¹ * (k * reps i) ∈ paramodGroup q 0) :
    paramodFixedSubspace ρ 0 →ₗ[K] paramodFixedSubspace ρ 0 where
  toFun v :=
    ⟨∑ i : ι, ρ (reps i) v.1, fun k hk ↦ by
      obtain ⟨σ, hσ⟩ := hperm k hk
      rw [map_sum]
      calc ∑ i : ι, ρ k (ρ (reps i) v.1)
          = ∑ i : ι, ρ (reps (σ i)) v.1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc ρ k (ρ (reps i) v.1) = ρ (k * reps i) v.1 := by rw [map_mul]; rfl
              _ = ρ (reps (σ i) * ((reps (σ i))⁻¹ * (k * reps i))) v.1 := by congr 1; group
              _ = ρ (reps (σ i)) (ρ ((reps (σ i))⁻¹ * (k * reps i)) v.1) := by rw [map_mul]; rfl
              _ = ρ (reps (σ i)) v.1 := by rw [v.2 _ (hσ i)]
        _ = ∑ i : ι, ρ (reps i) v.1 := Equiv.sum_comp σ (fun i ↦ ρ (reps i) v.1)⟩
  map_add' x y := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' c x := Subtype.ext (by simp [Finset.smul_sum])

/-- Underlying vector evaluation of `paramodLocalHeckeOp`. -/
@[simp] theorem paramodLocalHeckeOp_val {q : ℕ} [Fact q.Prime] {K : Type*} {V : Type*} {ι : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (ρ : ParamodGSp4 ℚ_[q] →* (V →ₗ[K] V)) (reps : ι → ParamodGSp4 ℚ_[q])
    (hperm : ∀ k ∈ paramodGroup q 0, ∃ σ : Equiv.Perm ι,
      ∀ i : ι, (reps (σ i))⁻¹ * (k * reps i) ∈ paramodGroup q 0)
    (v : paramodFixedSubspace ρ 0) :
    (paramodLocalHeckeOp ρ reps hperm v).1 = ∑ i : ι, ρ (reps i) v.1 := rfl

private lemma padic_norm_distinct_prime_eq_one {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hne : p ≠ q) : ‖(q : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out hq.out).mpr hne)

/-- Cross-prime local compatibility for distinct primes $p \ne q$:
(i) both unramified Hecke generators $\Delta(q)$ and $\Delta_1(q^2)$ belong to $K_p(p^n)$ at the
ramified place $p$ for every $n \ge 0$;
(ii) the rational Atkin--Lehner matrix $u_{p, n}$ belongs to $K_q(1) = \mathrm{GSp}_4(\mathbb{Z}_q)$
at the unramified place $q$;
(iii) conjugation by $u_{p, n}$ preserves both spherical double cosets $K_q \Delta(q) K_q$ and
$K_q \Delta_1(q^2) K_q$ identically. -/
theorem paramod_hecke_cross_prime_membership_and_doubleCoset (p q : ℕ)
    [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p ≠ q) (n : ℕ) :
    let qP : ℚ_[p]ˣ := Units.mk0 (q : ℚ_[p]) (by exact_mod_cast hq.out.ne_zero)
    let pQ : ℚ_[q]ˣ := Units.mk0 ((p : ℚ_[q]) ^ (n : ℤ))
      (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
    let qQ : ℚ_[q]ˣ := Units.mk0 (q : ℚ_[q]) (by exact_mod_cast hq.out.ne_zero)
    paramodHeckeTMat ℚ_[p] qP ∈ paramodGroup p n ∧
      paramodHeckeT1Mat ℚ_[p] qP ∈ paramodGroup p n ∧
      paramodALMatField ℚ_[q] pQ ∈ paramodGroup q 0 ∧
      (∀ x : ParamodGSp4 ℚ_[q],
        paramodALMatField ℚ_[q] pQ * x * (paramodALMatField ℚ_[q] pQ)⁻¹ ∈
          paramodHeckeDoubleCoset q (paramodHeckeTMat ℚ_[q] qQ) ↔
            x ∈ paramodHeckeDoubleCoset q (paramodHeckeTMat ℚ_[q] qQ)) ∧
      (∀ x : ParamodGSp4 ℚ_[q],
        paramodALMatField ℚ_[q] pQ * x * (paramodALMatField ℚ_[q] pQ)⁻¹ ∈
          paramodHeckeDoubleCoset q (paramodHeckeT1Mat ℚ_[q] qQ) ↔
            x ∈ paramodHeckeDoubleCoset q (paramodHeckeT1Mat ℚ_[q] qQ)) := by
  have hqp : ‖(q : ℚ_[p])‖ = 1 := padic_norm_distinct_prime_eq_one hne
  have hpq : ‖(p : ℚ_[q])‖ = 1 := padic_norm_distinct_prime_eq_one hne.symm
  set qP : ℚ_[p]ˣ := Units.mk0 (q : ℚ_[p]) (by exact_mod_cast hq.out.ne_zero)
  set pQ : ℚ_[q]ˣ := Units.mk0 ((p : ℚ_[q]) ^ (n : ℤ))
    (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  set qQ : ℚ_[q]ˣ := Units.mk0 (q : ℚ_[q]) (by exact_mod_cast hq.out.ne_zero)
  have huq : paramodALMatField ℚ_[q] pQ ∈ paramodGroup q 0 := by
    rw [paramod_level_zero_eq_integral]
    refine ⟨by simp [pQ, hpq], al_fin4_all ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals simp [pQ, hpq]
  have hdc : ∀ (g x : ParamodGSp4 ℚ_[q]),
      paramodALMatField ℚ_[q] pQ * x * (paramodALMatField ℚ_[q] pQ)⁻¹ ∈
        paramodHeckeDoubleCoset q g ↔ x ∈ paramodHeckeDoubleCoset q g := by
    intro g x
    constructor
    · rintro ⟨k₁, hk₁, k₂, hk₂, hx⟩
      refine ⟨(paramodALMatField ℚ_[q] pQ)⁻¹ * k₁, mul_mem (inv_mem huq) hk₁,
        k₂ * paramodALMatField ℚ_[q] pQ, mul_mem hk₂ huq, ?_⟩
      calc x = (paramodALMatField ℚ_[q] pQ)⁻¹ *
              (paramodALMatField ℚ_[q] pQ * x * (paramodALMatField ℚ_[q] pQ)⁻¹) *
              paramodALMatField ℚ_[q] pQ := by group
        _ = (paramodALMatField ℚ_[q] pQ)⁻¹ * (k₁ * g * k₂) * paramodALMatField ℚ_[q] pQ := by
            rw [hx]
        _ = (paramodALMatField ℚ_[q] pQ)⁻¹ * k₁ * g * (k₂ * paramodALMatField ℚ_[q] pQ) := by group
    · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
      exact ⟨paramodALMatField ℚ_[q] pQ * k₁, mul_mem huq hk₁,
        k₂ * (paramodALMatField ℚ_[q] pQ)⁻¹, mul_mem hk₂ (inv_mem huq), by group⟩
  refine ⟨?_, ?_, huq, hdc _, hdc _⟩
  · rw [paramodGroup_mem_iff]
    refine ⟨by simp [qP, hqp], al_fin4_all ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals (rw [al_paramodExp_eval]; simp [qP, hqp])
  · rw [paramodGroup_mem_iff]
    refine ⟨by simp [qP, hqp], al_fin4_all ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      refine al_fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals (rw [al_paramodExp_eval]; simp [qP, hqp])

/-- Exact commutation of the paramodular Atkin--Lehner involution $u_n$ with unramified Hecke
operators $T(q), T_1(q^2)$ at primes $q \ne p$:
(i) on any two-place representation $V_p \otimes_K V_q$, the local Atkin--Lehner action
$u_n \otimes \mathrm{id}$ commutes with $\mathrm{id} \otimes T_q$ for every unramified Hecke
operator $T_q$ on $V_q^{K_q(1)}$, and agrees with the diagonal action $u_n \otimes \rho_q(u_{p,n})$;
(ii) on any single space $V$ equipped with commuting $\mathrm{GSp}_4(\mathbb{Q}_p)$- and
$\mathrm{GSp}_4(\mathbb{Q}_q)$-actions, every unramified Hecke operator $T_q$ preserves $V(n)$,
commutes with `paramodALOp ρ_p n`, and leaves both $\pm 1$ Atkin--Lehner eigenspaces invariant,
while `paramodALOp ρ_p n` preserves every $T_q$-eigenspace. -/
theorem paramod_alOp_commutes_unramified_hecke {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hne : p ≠ q) (n : ℕ) {K : Type*} [Field K] :
    (∀ {Vp Vq : Type*} [AddCommGroup Vp] [Module K Vp] [AddCommGroup Vq] [Module K Vq]
        (ρp : ParamodGSp4 ℚ_[p] →* (Vp →ₗ[K] Vp))
        (ρq : ParamodGSp4 ℚ_[q] →* (Vq →ₗ[K] Vq))
        (Tq : paramodFixedSubspace ρq 0 →ₗ[K] paramodFixedSubspace ρq 0),
        (TensorProduct.map (paramodALOp ρp n) LinearMap.id).comp
          (TensorProduct.map LinearMap.id Tq) =
        (TensorProduct.map LinearMap.id Tq).comp
          (TensorProduct.map (paramodALOp ρp n) LinearMap.id) ∧
        ∀ (vp : paramodFixedSubspace ρp n) (vq : paramodFixedSubspace ρq 0),
          let pQ : ℚ_[q]ˣ := Units.mk0 ((p : ℚ_[q]) ^ (n : ℤ))
            (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
          ρq (paramodALMatField ℚ_[q] pQ) vq.1 = vq.1 ∧
            TensorProduct.map (paramodALOp ρp n) LinearMap.id (vp ⊗ₜ[K] vq) =
              (paramodALOp ρp n vp) ⊗ₜ[K] vq) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module K V]
        (ρp : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V))
        (T : V →ₗ[K] V) (_hcomm : ∀ g : ParamodGSp4 ℚ_[p], T.comp (ρp g) = (ρp g).comp T),
        ∀ (v : paramodFixedSubspace ρp n),
          (∀ k ∈ paramodGroup p n, ρp k (T v.1) = T v.1) ∧
          (ρp (paramodALMat p n) (T v.1) = T (paramodALOp ρp n v).1) ∧
          (∀ ε : K, v ∈ paramodALEigenspace ρp n ε →
            ρp (paramodALMat p n) (T v.1) = ε • T v.1) ∧
          (∀ lam : K, T v.1 = lam • v.1 →
            T (paramodALOp ρp n v).1 = lam • (paramodALOp ρp n v).1)) := by
  refine ⟨?_, ?_⟩
  · intro Vp Vq _ _ _ _ ρp ρq Tq
    refine ⟨?_, fun vp vq ↦ ?_⟩
    · ext x y
      simp
    · set pQ : ℚ_[q]ˣ := Units.mk0 ((p : ℚ_[q]) ^ (n : ℤ))
        (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
      have huq := (paramod_hecke_cross_prime_membership_and_doubleCoset p q hne n).2.2.1
      exact ⟨vq.2 (paramodALMatField ℚ_[q] pQ) huq, rfl⟩
  · intro V _ _ ρp T hcomm v
    have hT : ∀ g : ParamodGSp4 ℚ_[p], ∀ x : V, T (ρp g x) = ρp g (T x) := fun g x ↦
      LinearMap.congr_fun (hcomm g) x
    refine ⟨fun k hk ↦ by rw [← hT k v.1, v.2 k hk], (hT (paramodALMat p n) v.1).symm, ?_, ?_⟩
    · intro ε hε
      rw [mem_paramodALEigenspace] at hε
      have hv : ρp (paramodALMat p n) v.1 = ε • v.1 := congrArg Subtype.val hε
      rw [← hT (paramodALMat p n) v.1, hv, map_smul]
    · intro lam hlam
      rw [paramodALOp_val, hT (paramodALMat p n) v.1, hlam, map_smul]

end UnramifiedHeckeCommutation

/-! ### 5. Ground Realizations ($p = 2, 3, 5, 7$) and Four-Way Sharpness Suite -/

section GroundRealizationsAndSharpness

/-- Prime-parametric ground realizations at $p \in \{2, 3, 5, 7\}$ and distinct primes $q \ne p$:
exact involutive squares $u_1^2 = -p I_4$, cross-prime inclusions $\Delta(q), \Delta_1(q^2) \in
K_p(p)$ and $u_{p, 1} \in K_q(1)$, and exact untwisted/twisted Steinberg root numbers
$(a, \epsilon) = (3, -1)$ and $(3, +1)$ over $\mathbb{Q}$. -/
theorem paramod_al_ground_realizations_primes :
    (have : Fact (Nat.Prime 2) := ⟨by norm_num⟩;
     have : Fact (Nat.Prime 3) := ⟨by norm_num⟩;
      paramodALMat 2 0 ∈ paramodGroup 2 0 ∧
      paramodHeckeTMat ℚ_[2] (Units.mk0 (3 : ℚ_[2]) (by norm_num)) ∈ paramodGroup 2 1 ∧
      paramodHeckeT1Mat ℚ_[2] (Units.mk0 (3 : ℚ_[2]) (by norm_num)) ∈ paramodGroup 2 1 ∧
      paramodWDConductor (paramodWDMonoIVa ℚ) = 3 ∧
      ∃ h : ParamodIsSympWD (paramodWDFrobDiag ((2 : ℚ)⁻¹) 1 4 2 (Units.mk0 2 (by norm_num))
          (by norm_num) (by norm_num)) (paramodWDMonoIVa ℚ) (Units.mk0 2 (by norm_num)),
        paramodWDRootNumber _ (paramodWDMonoIVa ℚ) _ h = -1) ∧
    (have : Fact (Nat.Prime 3) := ⟨by norm_num⟩;
     have : Fact (Nat.Prime 5) := ⟨by norm_num⟩;
      paramodALMat 3 0 ∈ paramodGroup 3 0 ∧
      paramodHeckeTMat ℚ_[3] (Units.mk0 (5 : ℚ_[3]) (by norm_num)) ∈ paramodGroup 3 1 ∧
      ∃ h : ParamodIsSympWD (paramodWDFrobDiag (-(3 : ℚ)⁻¹) (-1) (-9) (-3)
          (Units.mk0 3 (by norm_num)) (by norm_num) (by norm_num)) (paramodWDMonoIVa ℚ)
          (Units.mk0 3 (by norm_num)),
        paramodWDRootNumber _ (paramodWDMonoIVa ℚ) _ h = 1) ∧
    (have : Fact (Nat.Prime 5) := ⟨by norm_num⟩;
     have : Fact (Nat.Prime 7) := ⟨by norm_num⟩;
      paramodALMat 5 0 ∈ paramodGroup 5 0 ∧
      paramodHeckeTMat ℚ_[5] (Units.mk0 (7 : ℚ_[5]) (by norm_num)) ∈ paramodGroup 5 1 ∧
      paramodIwahoriALSign .typeIVa 1 = -1 ∧ paramodIwahoriALSign .typeVa 1 = -1 ∧
      paramodIwahoriALSign .typeVIa 1 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hcp := paramod_hecke_cross_prime_membership_and_doubleCoset 2 3 (by decide) 1
    obtain ⟨h, hc, hr⟩ := (paramod_wd_iwahori_rootNumbers_and_steinberg
      (Units.mk0 (2 : ℚ) (by norm_num)) 1 1 1 (mul_one 1)).2.2.2.1
    have hFeq : paramodWDFrobDiag ((2 : ℚ)⁻¹) 1 4 2 (Units.mk0 2 (by norm_num))
        (by norm_num) (by norm_num) =
        paramodWDFrobDiag (1 * (2 : ℚ)⁻¹) 1 (1 * (2 : ℚ) ^ 2) (1 * 2)
          (Units.mk0 2 (by norm_num)) (by norm_num) (by norm_num) := by
      ext : 1
      · change paramodMat4 (paramodVec4 ((2 : ℚ)⁻¹) 0 0 0) (paramodVec4 0 1 0 0)
            (paramodVec4 0 0 4 0) (paramodVec4 0 0 0 2) =
          paramodMat4 (paramodVec4 (1 * (2 : ℚ)⁻¹) 0 0 0) (paramodVec4 0 1 0 0)
            (paramodVec4 0 0 (1 * (2 : ℚ) ^ 2) 0) (paramodVec4 0 0 0 (1 * 2))
        norm_num
      · rfl
    refine ⟨(paramod_alMat_normalizes_and_involutive 2 0).2.2.2.1, hcp.1, hcp.2.1, hc,
      hFeq.symm ▸ h, ?_⟩
    simpa [hFeq] using hr
  · dsimp only
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hcp := paramod_hecke_cross_prime_membership_and_doubleCoset 3 5 (by decide) 1
    obtain ⟨h, _, hr⟩ := (paramod_wd_iwahori_rootNumbers_and_steinberg
      (Units.mk0 (3 : ℚ) (by norm_num)) 1 1 (-1) (by norm_num)).2.2.2.1
    have hFeq : paramodWDFrobDiag (-(3 : ℚ)⁻¹) (-1) (-9) (-3) (Units.mk0 3 (by norm_num))
        (by norm_num) (by norm_num) =
        paramodWDFrobDiag ((-1) * (3 : ℚ)⁻¹) (-1) ((-1) * (3 : ℚ) ^ 2) ((-1) * 3)
          (Units.mk0 3 (by norm_num)) (by norm_num) (by norm_num) := by
      ext : 1
      · change paramodMat4 (paramodVec4 (-(3 : ℚ)⁻¹) 0 0 0) (paramodVec4 0 (-1) 0 0)
            (paramodVec4 0 0 (-9) 0) (paramodVec4 0 0 0 (-3)) =
          paramodMat4 (paramodVec4 ((-1) * (3 : ℚ)⁻¹) 0 0 0) (paramodVec4 0 (-1) 0 0)
            (paramodVec4 0 0 ((-1) * (3 : ℚ) ^ 2) 0) (paramodVec4 0 0 0 ((-1) * 3))
        norm_num
      · rfl
    refine ⟨(paramod_alMat_normalizes_and_involutive 3 0).2.2.2.1, hcp.1, hFeq.symm ▸ h, ?_⟩
    simpa [hFeq] using hr
  · dsimp only
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have hcp := paramod_hecke_cross_prime_membership_and_doubleCoset 5 7 (by decide) 1
    exact ⟨(paramod_alMat_normalizes_and_involutive 5 0).2.2.2.1, hcp.1, rfl, rfl, rfl⟩

/-- Four-way sharpness obstructions for paramodular Atkin--Lehner theory:
(i) $u_n \notin K(p^n)$ for every $n \ge 1$ (since $\|\mu(u_n)\|_p = p^{-n} < 1$);
(ii) $u_n$ fails to normalize $K(p^m)$ whenever $m \ne n$ (witnessed by $s_m \in K(p^m)$);
(iii) the ramified Hecke matrix $\Delta(p)$ never lies in $K(p^n)$ (so $q \ne p$ is sharp);
(iv) dropping trivial central character breaks involutivity $u_1^2 = \mathrm{id}$ (witnessed by
the similitude character $\rho(g) = \mu(g) \cdot \mathrm{id}$ on $\mathbb{Q}_p$). -/
theorem paramod_al_sharpness_suite (p : ℕ) [hp : Fact p.Prime] :
    (∀ n : ℕ, 1 ≤ n → paramodALMat p n ∉ paramodGroup p n) ∧
    (∀ n m : ℕ, n ≠ m →
      paramodALMat p n * paramodCosetS p m * (paramodALMat p n)⁻¹ ∉ paramodGroup p m) ∧
    (∀ n : ℕ,
      paramodHeckeTMat ℚ_[p] (Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)) ∉
        paramodGroup p n) ∧
    (∃ ρ : ParamodGSp4 ℚ_[p] →* (ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]),
      ρ (paramodALMat p 1 * paramodALMat p 1) ≠ LinearMap.id) := by
  have hp1 := paramod_padic_one_lt_real p
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn hmem
    have hsim := ((paramodGroup_mem_iff p n _).mp hmem).1
    rw [paramodALMat_sim, Padic.norm_p_zpow] at hsim
    have hlt : (p : ℝ) ^ (-(n : ℤ)) < 1 := by
      simpa using zpow_lt_zpow_right₀ hp1 (by omega : -(n : ℤ) < 0)
    linarith
  · intro n m hne hmem
    set uN : ℚ_[p]ˣ := Units.mk0 ((p : ℚ_[p]) ^ (n : ℤ)) (zpow_ne_zero _ hpq)
    have hconj := (paramod_alMatField_sq_and_conj ℚ_[p] uN (paramodCosetS p m)).2
    have hm13 : (paramodCosetS p m).mat 1 3 = -((p : ℚ_[p]) ^ (-(m : ℤ))) := rfl
    have hm31 : (paramodCosetS p m).mat 3 1 = (p : ℚ_[p]) ^ (m : ℤ) := rfl
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h20 := ((paramodGroup_mem_iff p m _).mp hmem).2 2 0
      have he20 := hconj 2 0
      change (paramodALMat p n * paramodCosetS p m * (paramodALMat p n)⁻¹).mat 2 0 = _ at he20
      rw [he20, al_paramodExp_eval] at h20
      simp only [paramodMat4_apply, paramodVec4_zero, paramodVec4_two,
        al_rev0, al_rev2, uN, Units.val_mk0, hm13, neg_zero,
        zpow_zero] at h20
      rw [norm_mul, norm_neg, norm_neg, Padic.norm_p_zpow, Padic.norm_p_zpow, neg_neg,
        ← zpow_add₀ hp0] at h20
      have hbad : (1 : ℝ) < (p : ℝ) ^ (-(n : ℤ) + (m : ℤ)) := by
        simpa using zpow_lt_zpow_right₀ hp1 (by omega : (0 : ℤ) < -(n : ℤ) + (m : ℤ))
      linarith
    · have h02 := ((paramodGroup_mem_iff p m _).mp hmem).2 0 2
      have he02 := hconj 0 2
      change (paramodALMat p n * paramodCosetS p m * (paramodALMat p n)⁻¹).mat 0 2 = _ at he02
      rw [he02, al_paramodExp_eval] at h02
      simp only [paramodMat4_apply, paramodVec4_zero, paramodVec4_two,
        al_rev0, al_rev2, uN, Units.val_mk0, hm31, neg_zero,
        zpow_zero] at h02
      rw [norm_mul, norm_neg, norm_inv, Padic.norm_p_zpow, Padic.norm_p_zpow, ← zpow_neg,
        neg_neg, ← zpow_add₀ hp0] at h02
      have hbad : (1 : ℝ) < (p : ℝ) ^ ((n : ℤ) + -(m : ℤ)) := by
        simpa using zpow_lt_zpow_right₀ hp1 (by omega : (0 : ℤ) < (n : ℤ) + -(m : ℤ))
      linarith
  · intro n hmem
    have hsim := ((paramodGroup_mem_iff p n _).mp hmem).1
    simp only [paramodHeckeTMat_sim, Units.val_mk0, Padic.norm_p] at hsim
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  · let ρ : ParamodGSp4 ℚ_[p] →* (ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) :=
      { toFun := fun g ↦ (g.sim : ℚ_[p]) • LinearMap.id
        map_one' := by ext; simp
        map_mul' := fun g₁ g₂ ↦ by ext; simp [mul_comm] }
    refine ⟨ρ, fun heq ↦ ?_⟩
    have h1 := LinearMap.congr_fun heq (1 : ℚ_[p])
    simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
      paramodGSp4_mul_sim, Units.val_mul, paramodALMat_sim, Nat.cast_one, zpow_one,
      smul_eq_mul, mul_one] at h1
    have hnorm : ‖(p : ℚ_[p]) * (p : ℚ_[p])‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, Padic.norm_p] at hnorm
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (paramod_padic_pos_real p)
    nlinarith

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
