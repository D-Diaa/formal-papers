/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auxiliary Prime Systems, Frobenius Projectors, and Dual Selmer Annihilation

This module develops the linear-algebraic, arithmetic, and power-series foundations of
Taylor–Wiles auxiliary prime systems, split Frobenius spectral idempotents, inductive dual
Selmer annihilation under Chebotarev–adequacy separation, Greenberg–Wiles tangent dimension
accounting, and patched power-series cotangent locking following Thorne (2012) and
Clozel–Harris–Taylor (2008).

## Main declarations

* `TaylorWilesNorm`, `diamondOrder`, `TaylorWilesSet`, `auxNormProd`: level-$N$ split prime
  congruences $q \equiv 1 \pmod{l^N}$ for $l \ge 3$, tower monotonicity, norm lower bounds
  $1 + l^N \le q$, coprimality $\gcd(l, q) = 1$, multiplicative closure, finite auxiliary place
  sets, and tame inertia diamond orders $(l^N)^r = l^{N r}$.
* `IsSpectralIdempotent`, `complementProjector`, `lagrangeProjector`, `HasTwoEigenvalues`,
  `frobCoordIdempotent`: commuting Frobenius idempotents, block-trace commutation, and guarded
  Lagrange linear eigenspace projectors $(\alpha - \beta)^{-1}(F - \beta I)$.
* `matrixTraceFunctional`, `killedDualSelmer`, `SeparatesSelmer`, `TraceSeparates`: local cocycle
  trace functionals, single-prime hyperplane cutting $\dim(S \cap \ker \lambda_v) + 1 = \dim S$,
  inductive dual Selmer annihilation, and exact cardinality-$r$ auxiliary set padding.
* `IsGreenbergWiles`, `selmerDualRank`, `selmerPrimalRank`, `patchedAugIdeal`,
  `patchedLinearCoeff`, `patchedCotangentMap`: Greenberg–Wiles primal/dual Euler-characteristic
  accounting and cotangent coordinate extraction on $R[[X_1, \dots, X_r]]$.
* `groundNormMap`, `frobTwoFive`, `groundProjMap`, `groundDiagEmbed`, `groundLocEval`,
  `degenerateLocEval`: explicit ground realizations over $\mathbb{Q}$ at $l = 5, N = 2$ and
  sharpness counterexamples for insufficient cardinality, non-separating local images, and strict
  level-$N$ congruence refinement.

## References

* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu 11 (2012), 855–920, Proposition 4.4 and §§4–5.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $l$-adic lifts of automorphic
  mod $l$ Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181, §§2.4–2.5 and
  Proposition 2.5.9.
-/

public section

namespace PaperLib.NumberTheory.GaloisDeformation.AuxiliaryPrimeKill

/-! ### 1. Level-$N$ Taylor–Wiles Split Prime Congruences and Auxiliary Sets -/

/-- Level-$N$ Taylor–Wiles prime-norm congruence $q \equiv 1 \pmod{l^N}$ with odd residual
characteristic $l \ge 3$ and nontrivial prime norm $q > 1$. -/
@[expose] def TaylorWilesNorm (l N q : ℕ) : Prop := 3 ≤ l ∧ 1 < q ∧ Nat.ModEq (l ^ N) q 1

/-- Order $(l^N)^r$ of the maximal $l^N$-quotient $\Delta_Q \simeq (\mathbb{Z}/l^N\mathbb{Z})^r$
of tame inertia across $r$ level-$N$ Taylor–Wiles auxiliary places. -/
@[expose] def diamondOrder (l N r : ℕ) : ℕ := (l ^ N) ^ r

/-- Predicate asserting that every place $v \in Q$ has residue norm satisfying the level-$N$
Taylor–Wiles split congruence modulo $l^N$. -/
@[expose]
def TaylorWilesSet {Place : Type*} (l N : ℕ) (normOf : Place → ℕ) (Q : Finset Place) : Prop :=
  ∀ v ∈ Q, TaylorWilesNorm l N (normOf v)

/-- Auxiliary conductor norm $\prod_{v \in Q} q_v$ attached to a finite set $Q$ of places. -/
@[expose]
def auxNormProd {Place : Type*} (normOf : Place → ℕ) (Q : Finset Place) : ℕ := Q.prod normOf

/-- Explicit construction of `TaylorWilesNorm l N (1 + m * l ^ N)` for $l \ge 3$ and $m \ge 1$. -/
theorem taylorWilesNorm_of_mul_add_one {l N m : ℕ} (hl : 3 ≤ l) (hm : 1 ≤ m) :
    TaylorWilesNorm l N (1 + m * l ^ N) := by
  refine ⟨hl, ?_, ?_⟩
  · have hpow : 1 ≤ l ^ N := Nat.one_le_pow N l (by omega)
    have hmul : 1 ≤ m * l ^ N := Nat.mul_pos hm hpow
    omega
  · rw [Nat.ModEq, Nat.add_mul_mod_self_right]

/-- Tower monotonicity of Taylor–Wiles prime norms: a level-$N$ congruence implies level $M$
whenever $M \le N$. -/
theorem taylorWilesNorm_mono_level {l M N q : ℕ} (hMN : M ≤ N) (h : TaylorWilesNorm l N q) :
    TaylorWilesNorm l M q :=
  ⟨h.1, h.2.1, Nat.ModEq.of_dvd (Nat.pow_dvd_pow l hMN) h.2.2⟩

/-- Divisibility form of a level-$N$ Taylor–Wiles prime norm: $q = 1 + m \cdot l^N$ for some
positive multiplier $m \ge 1$. -/
theorem exists_pos_mul_of_taylorWilesNorm {l N q : ℕ} (h : TaylorWilesNorm l N q) :
    ∃ m : ℕ, 1 ≤ m ∧ q = 1 + m * l ^ N := by
  rcases h with ⟨hl, hq, hmod⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨q - 1, by omega, ?_⟩
    simp only [pow_zero, mul_one]
    omega
  · have hlpow : 1 < l ^ N := by
      calc
        1 < 3 := by omega
        _ ≤ l ^ 1 := by simpa using hl
        _ ≤ l ^ N := Nat.pow_le_pow_right (by omega) hN
    have hrem : q % l ^ N = 1 := by
      rw [Nat.ModEq] at hmod
      rw [hmod, Nat.mod_eq_of_lt hlpow]
    refine ⟨q / l ^ N, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (q / l ^ N) with hdiv0 | hpos
      · have hdecomp := Nat.mod_add_div q (l ^ N)
        rw [hrem, hdiv0, mul_zero, add_zero] at hdecomp
        omega
      · exact hpos
    · have hdecomp := Nat.mod_add_div q (l ^ N)
      rw [hrem, mul_comm] at hdecomp
      exact hdecomp.symm

/-- Every level-$N$ Taylor–Wiles prime norm satisfies the lower bound $1 + l^N \le q$. -/
theorem one_add_pow_le_of_taylorWilesNorm {l N q : ℕ} (h : TaylorWilesNorm l N q) :
    1 + l ^ N ≤ q := by
  rcases exists_pos_mul_of_taylorWilesNorm h with ⟨m, hm, rfl⟩
  have hle : 1 * l ^ N ≤ m * l ^ N := Nat.mul_le_mul_right (l ^ N) hm
  omega

/-- At positive level $N \ge 1$, any Taylor–Wiles prime norm $q$ is coprime to $l$. -/
theorem coprime_of_taylorWilesNorm {l N q : ℕ} (hN : 1 ≤ N) (h : TaylorWilesNorm l N q) :
    Nat.Coprime l q := by
  rcases exists_pos_mul_of_taylorWilesNorm h with ⟨m, _, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hrew : 1 + m * l ^ (k + 1) = m * l ^ k * l + 1 := by ring
  rw [hrew, Nat.coprime_comm]
  exact (Nat.coprime_mul_right_add_left 1 l (m * l ^ k)).mpr (Nat.coprime_one_left l)

/-- Multiplicative closure of `TaylorWilesNorm l N` under norm products $q_1 q_2$. -/
theorem taylorWilesNorm_mul {l N q₁ q₂ : ℕ}
    (h₁ : TaylorWilesNorm l N q₁) (h₂ : TaylorWilesNorm l N q₂) :
    TaylorWilesNorm l N (q₁ * q₂) := by
  refine ⟨h₁.1, ?_, by simpa using h₁.2.2.mul h₂.2.2⟩
  have hq₁ : 2 ≤ q₁ := h₁.2.1
  have hq₂ : 2 ≤ q₂ := h₂.2.1
  nlinarith

/-- The diamond group order $(l^N)^r$ equals $l^{N r}$. -/
theorem diamondOrder_eq_pow_mul (l N r : ℕ) : diamondOrder l N r = l ^ (N * r) := by
  unfold diamondOrder
  rw [← pow_mul]

/-- Base normalization of `diamondOrder` at $r = 0$ auxiliary primes. -/
@[scoped simp] theorem diamondOrder_zero_right (l N : ℕ) : diamondOrder l N 0 = 1 :=
  pow_zero (l ^ N)

/-- The empty set of places vacuously forms a level-$N$ Taylor–Wiles set. -/
theorem taylorWilesSet_empty {Place : Type*} (l N : ℕ) (normOf : Place → ℕ) :
    TaylorWilesSet l N normOf ∅ :=
  fun v hv => False.elim (Finset.notMem_empty v hv)

/-- Subset stability of `TaylorWilesSet`. -/
theorem taylorWilesSet_subset {Place : Type*} {l N : ℕ} {normOf : Place → ℕ}
    {Q₁ Q₂ : Finset Place} (hsub : Q₁ ⊆ Q₂) (hQ₂ : TaylorWilesSet l N normOf Q₂) :
    TaylorWilesSet l N normOf Q₁ :=
  fun v hv => hQ₂ v (hsub hv)

/-- Union stability of `TaylorWilesSet`. -/
theorem taylorWilesSet_union {Place : Type*} [DecidableEq Place] {l N : ℕ} {normOf : Place → ℕ}
    {Q₁ Q₂ : Finset Place}
    (h₁ : TaylorWilesSet l N normOf Q₁) (h₂ : TaylorWilesSet l N normOf Q₂) :
    TaylorWilesSet l N normOf (Q₁ ∪ Q₂) := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv₁ | hv₂
  · exact h₁ v hv₁
  · exact h₂ v hv₂

/-- Empty-product normalization of `auxNormProd`. -/
@[scoped simp] theorem auxNormProd_empty {Place : Type*} (normOf : Place → ℕ) :
    auxNormProd normOf ∅ = 1 := Finset.prod_empty

/-- Every nonempty Taylor–Wiles auxiliary set has total conductor norm $\prod_{v \in Q} q_v$
satisfying `TaylorWilesNorm l N`. -/
theorem taylorWilesNorm_auxNormProd {Place : Type*} {l N : ℕ}
    {normOf : Place → ℕ} {Q : Finset Place} (hQne : Q.Nonempty)
    (hQ : TaylorWilesSet l N normOf Q) :
    TaylorWilesNorm l N (auxNormProd normOf Q) := by
  induction Q using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hQne)
  | cons a s ha ih =>
    rw [auxNormProd, Finset.prod_cons]
    have ha_norm : TaylorWilesNorm l N (normOf a) := hQ a (Finset.mem_cons_self a s)
    have hs_set : TaylorWilesSet l N normOf s :=
      fun u hu => hQ u (Finset.mem_cons.mpr (Or.inr hu))
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa [auxNormProd] using ha_norm
    · exact taylorWilesNorm_mul ha_norm (ih hs_ne hs_set)

/-! ### 2. Split Frobenius Eigenvalues and Spectral Idempotent Projections -/

/-- Matrix $P \in M_n(K)$ is a nonzero spectral idempotent commuting with the Frobenius matrix
$F \in M_n(K)$. -/
@[expose] def IsSpectralIdempotent {n : ℕ} {K : Type*} [CommRing K]
    (F P : Matrix (Fin n) (Fin n) K) : Prop :=
  P * P = P ∧ F * P = P * F ∧ P ≠ 0

/-- Complementary matrix projector $1 - P$ isolating the complementary Frobenius block. -/
@[expose] def complementProjector {n : ℕ} {K : Type*} [Ring K]
    (P : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := 1 - P

/-- Guarded Lagrange linear projector $(\alpha - \beta)^{-1}(F - \beta I)$ isolating the
$\alpha$-eigenspace from a distinct $\beta$-eigenspace. -/
@[expose] noncomputable def lagrangeProjector {n : ℕ} {K : Type*} [Field K] (α β : K) (hNe : α ≠ β)
    (F : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (Units.mk0 (α - β) (sub_ne_zero.mpr hNe))⁻¹ • (F - Polynomial.aeval F (Polynomial.C β))

/-- Quadratic Frobenius annihilation $(F - \alpha I)(F - \beta I) = 0$ expressing a split
two-eigenvalue Frobenius action. -/
@[expose] def HasTwoEigenvalues {n : ℕ} {K : Type*} [CommRing K] (α β : K)
    (F : Matrix (Fin n) (Fin n) K) : Prop :=
  (F - Polynomial.aeval F (Polynomial.C α)) * (F - Polynomial.aeval F (Polynomial.C β)) = 0

/-- Coordinate diagonal idempotent $E_{ii} = \mathrm{diag}(e_i)$ projecting onto the $i$-th basis
line of $K^n$. -/
@[expose]
def frobCoordIdempotent {n : ℕ} (K : Type*) [Semiring K] (i : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (Pi.single i 1 : Fin n → K)

/-- Partition of unity $P + (1 - P) = 1$ for a projector and its complement. -/
@[scoped simp] theorem add_complementProjector {n : ℕ} {K : Type*} [Ring K]
    (P : Matrix (Fin n) (Fin n) K) :
    P + complementProjector P = 1 := by
  unfold complementProjector
  abel

/-- Left block decomposition $A = P A + (1 - P) A$ induced by any matrix $P$. -/
theorem eq_mul_add_complementProjector_mul {n : ℕ} {K : Type*} [Ring K]
    (P A : Matrix (Fin n) (Fin n) K) :
    A = P * A + complementProjector P * A := by
  rw [← add_mul, add_complementProjector, one_mul]

/-- Idempotence $(1 - P)^2 = 1 - P$ of the complementary projector when $P^2 = P$. -/
theorem complementProjector_idem {n : ℕ} {K : Type*} [Ring K]
    {P : Matrix (Fin n) (Fin n) K} (hP : P * P = P) :
    complementProjector P * complementProjector P = complementProjector P := by
  unfold complementProjector
  rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, hP]
  abel

/-- If $P$ is a spectral idempotent for $F$ and $P \ne 1$, then $1 - P$ is also a spectral
idempotent for $F$. -/
theorem isSpectralIdempotent_complementProjector {n : ℕ} {K : Type*} [CommRing K]
    {F P : Matrix (Fin n) (Fin n) K} (hSpec : IsSpectralIdempotent F P) (hNeOne : P ≠ 1) :
    IsSpectralIdempotent F (complementProjector P) := by
  rcases hSpec with ⟨hIdem, hComm, _⟩
  refine ⟨complementProjector_idem hIdem, ?_, ?_⟩
  · unfold complementProjector
    rw [mul_sub, sub_mul, mul_one, one_mul, hComm]
  · unfold complementProjector
    intro hZero
    exact hNeOne (sub_eq_zero.mp hZero).symm

private theorem trace_mul_commutator_eq_zero_of_comm {n : ℕ} {K : Type*} [CommRing K]
    {P A : Matrix (Fin n) (Fin n) K} (hPA : P * A = A * P) (B : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (P * (A * B - B * A)) = 0 := by
  rw [mul_sub, Matrix.trace_sub]
  have hrew : P * (A * B) = A * (P * B) := by
    rw [← mul_assoc, hPA, mul_assoc]
  rw [hrew, Matrix.trace_mul_comm A (P * B), mul_assoc, sub_self]

/-- Projected commutator trace vanishing along a spectral idempotent $P$ of $F$:
$\mathrm{tr}(P (F B - B F)) = 0$. -/
theorem trace_spectralIdempotent_commutator_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    {F P : Matrix (Fin n) (Fin n) K} (hSpec : IsSpectralIdempotent F P)
    (B : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (P * (F * B - B * F)) = 0 :=
  trace_mul_commutator_eq_zero_of_comm hSpec.2.1.symm B

/-- Clearing the unit denominator on `lagrangeProjector`:
$(\alpha - \beta) P_{\alpha,\beta}(F) = F - \beta I$. -/
theorem smul_lagrangeProjector {n : ℕ} {K : Type*} [Field K] (α β : K) (hNe : α ≠ β)
    (F : Matrix (Fin n) (Fin n) K) :
    (α - β) • lagrangeProjector α β hNe F = F - Polynomial.aeval F (Polynomial.C β) := by
  unfold lagrangeProjector
  rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr hNe), one_smul]

private theorem aeval_C_eq_smul_one {n : ℕ} {K : Type*} [CommRing K] (c : K)
    (F : Matrix (Fin n) (Fin n) K) :
    Polynomial.aeval F (Polynomial.C c) = c • (1 : Matrix (Fin n) (Fin n) K) := by
  rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

/-- Every matrix commutes with its Lagrange linear projector. -/
theorem mul_lagrangeProjector_comm {n : ℕ} {K : Type*} [Field K] (α β : K) (hNe : α ≠ β)
    (F : Matrix (Fin n) (Fin n) K) :
    F * lagrangeProjector α β hNe F = lagrangeProjector α β hNe F * F := by
  unfold lagrangeProjector
  rw [aeval_C_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

/-- Complementary Lagrange projectors for $(\alpha, \beta)$ and $(\beta, \alpha)$ sum to the
identity matrix $1$. -/
theorem lagrangeProjector_add_swap_eq_one {n : ℕ} {K : Type*} [Field K] (α β : K) (hNe : α ≠ β)
    (F : Matrix (Fin n) (Fin n) K) :
    lagrangeProjector α β hNe F + lagrangeProjector β α hNe.symm F = 1 := by
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hNe
  apply smul_right_injective (Matrix (Fin n) (Fin n) K) hsub
  dsimp only
  rw [smul_add, smul_lagrangeProjector]
  have hneg : α - β = -(β - α) := by ring
  have hsecond : (α - β) • lagrangeProjector β α hNe.symm F =
      -(F - Polynomial.aeval F (Polynomial.C α)) := by
    rw [hneg, neg_smul, smul_lagrangeProjector]
  rw [hsecond, aeval_C_eq_smul_one, aeval_C_eq_smul_one]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  · simp [hij]

/-- Under `HasTwoEigenvalues α β F`, the Lagrange projectors for $(\alpha, \beta)$ and
$(\beta, \alpha)$ are mutually orthogonal. -/
theorem lagrangeProjector_mul_swap_eq_zero {n : ℕ} {K : Type*} [Field K] {α β : K}
    (hNe : α ≠ β) {F : Matrix (Fin n) (Fin n) K} (hTwo : HasTwoEigenvalues α β F) :
    lagrangeProjector α β hNe F * lagrangeProjector β α hNe.symm F = 0 := by
  have hsub₁ : α - β ≠ 0 := sub_ne_zero.mpr hNe
  have hsub₂ : β - α ≠ 0 := sub_ne_zero.mpr hNe.symm
  apply smul_right_injective (Matrix (Fin n) (Fin n) K) hsub₁
  apply smul_right_injective (Matrix (Fin n) (Fin n) K) hsub₂
  dsimp only
  rw [smul_zero, smul_zero, ← Matrix.smul_mul, ← Matrix.mul_smul,
    smul_lagrangeProjector, smul_lagrangeProjector]
  have hpoly : (Polynomial.X - Polynomial.C β) * (Polynomial.X - Polynomial.C α) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := mul_comm _ _
  have haeval := congrArg (Polynomial.aeval F) hpoly
  simp only [map_mul, map_sub, Polynomial.aeval_X] at haeval
  rw [haeval]
  exact hTwo

/-- Under `HasTwoEigenvalues α β F`, `lagrangeProjector α β hNe F` is idempotent. -/
theorem lagrangeProjector_idem_of_hasTwoEigenvalues {n : ℕ} {K : Type*} [Field K] {α β : K}
    (hNe : α ≠ β) {F : Matrix (Fin n) (Fin n) K} (hTwo : HasTwoEigenvalues α β F) :
    lagrangeProjector α β hNe F * lagrangeProjector α β hNe F = lagrangeProjector α β hNe F := by
  have hsum := lagrangeProjector_add_swap_eq_one α β hNe F
  have horth := lagrangeProjector_mul_swap_eq_zero hNe hTwo
  calc
    lagrangeProjector α β hNe F * lagrangeProjector α β hNe F
      = lagrangeProjector α β hNe F *
          (lagrangeProjector α β hNe F + lagrangeProjector β α hNe.symm F) := by
        rw [mul_add, horth, add_zero]
    _ = lagrangeProjector α β hNe F * 1 := by rw [hsum]
    _ = lagrangeProjector α β hNe F := mul_one _

/-- Under `HasTwoEigenvalues α β F`, $F$ acts on `lagrangeProjector α β hNe F` by the scalar
eigenvalue $\alpha$. -/
theorem mul_lagrangeProjector_eq_smul {n : ℕ} {K : Type*} [Field K]
    {α β : K} (hNe : α ≠ β) {F : Matrix (Fin n) (Fin n) K} (hTwo : HasTwoEigenvalues α β F) :
    F * lagrangeProjector α β hNe F = α • lagrangeProjector α β hNe F := by
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hNe
  apply smul_right_injective (Matrix (Fin n) (Fin n) K) hsub
  dsimp only
  rw [← Matrix.mul_smul, smul_comm, smul_lagrangeProjector]
  have hzero : (F - α • (1 : Matrix (Fin n) (Fin n) K)) *
      (F - Polynomial.aeval F (Polynomial.C β)) = 0 := by
    rw [← aeval_C_eq_smul_one]
    exact hTwo
  rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at hzero
  exact hzero

/-- Under `HasTwoEigenvalues α β F` and $F \ne \beta I$, `lagrangeProjector α β hNe F` is a
nonzero spectral idempotent of $F$. -/
theorem isSpectralIdempotent_lagrangeProjector {n : ℕ} {K : Type*} [Field K] {α β : K}
    (hNe : α ≠ β) {F : Matrix (Fin n) (Fin n) K} (hTwo : HasTwoEigenvalues α β F)
    (hNotScalar : F ≠ Polynomial.aeval F (Polynomial.C β)) :
    IsSpectralIdempotent F (lagrangeProjector α β hNe F) := by
  refine ⟨lagrangeProjector_idem_of_hasTwoEigenvalues hNe hTwo,
    mul_lagrangeProjector_comm α β hNe F, ?_⟩
  intro hZero
  have hsmul := smul_lagrangeProjector α β hNe F
  rw [hZero, smul_zero] at hsmul
  exact hNotScalar (sub_eq_zero.mp hsmul.symm)

/-- A diagonal matrix whose entries all lie in $\{\alpha, \beta\}$ satisfies
`HasTwoEigenvalues α β`. -/
theorem hasTwoEigenvalues_diagonal_of_or {n : ℕ} {K : Type*} [CommRing K] {α β : K}
    (d : Fin n → K) (hd : ∀ i : Fin n, d i = α ∨ d i = β) :
    HasTwoEigenvalues α β (Matrix.diagonal d) := by
  unfold HasTwoEigenvalues
  rw [aeval_C_eq_smul_one, aeval_C_eq_smul_one]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rcases hd i with hα | hβ
      · rw [hα, sub_self, zero_mul]
      · rw [hβ, sub_self, mul_zero]
    · intro k _ hki
      simp [Matrix.diagonal_apply_ne' _ hki, Matrix.one_apply_ne' hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : i = k
    · subst hki
      simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    · simp [Matrix.diagonal_apply_ne _ hki, Matrix.one_apply_ne hki]

private theorem frobCoordIdempotent_idem {n : ℕ} (K : Type*) [Semiring K] (i : Fin n) :
    frobCoordIdempotent K i * frobCoordIdempotent K i = frobCoordIdempotent K i := by
  unfold frobCoordIdempotent
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [Pi.single_eq_of_ne hji]

/-- Trace normalization $\mathrm{tr}(E_{ii}) = 1$ for `frobCoordIdempotent K i`. -/
@[scoped simp] theorem trace_frobCoordIdempotent {n : ℕ} (K : Type*) [Semiring K] (i : Fin n) :
    Matrix.trace (frobCoordIdempotent K i) = 1 := by
  unfold frobCoordIdempotent
  rw [Matrix.trace_diagonal, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact Pi.single_eq_of_ne hji 1
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Every diagonal matrix has `frobCoordIdempotent K i` as a spectral idempotent over any
nontrivial commutative ring. -/
theorem isSpectralIdempotent_frobCoordIdempotent {n : ℕ} {K : Type*} [CommRing K]
    [Nontrivial K] (d : Fin n → K) (i : Fin n) :
    IsSpectralIdempotent (Matrix.diagonal d) (frobCoordIdempotent K i) := by
  refine ⟨frobCoordIdempotent_idem K i, ?_, ?_⟩
  · unfold frobCoordIdempotent
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    exact mul_comm (d j) ((Pi.single i 1 : Fin n → K) j)
  · intro hZero
    have htr := congrArg Matrix.trace hZero
    rw [trace_frobCoordIdempotent, Matrix.trace_zero] at htr
    exact one_ne_zero htr

/-- Evaluating `lagrangeProjector` on a binary diagonal matrix with entries in $\{\alpha, \beta\}$
recovers the indicator diagonal projector onto $\{i \mid d_i = \alpha\}$. -/
theorem lagrangeProjector_diagonal_eq {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {α β : K} (hNe : α ≠ β) (d : Fin n → K) (hd : ∀ i : Fin n, d i = α ∨ d i = β) :
    lagrangeProjector α β hNe (Matrix.diagonal d) =
      Matrix.diagonal (fun i => if d i = α then 1 else 0) := by
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hNe
  apply smul_right_injective (Matrix (Fin n) (Fin n) K) hsub
  dsimp only
  rw [smul_lagrangeProjector, aeval_C_eq_smul_one]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rcases hd i with hα | hβ
    · rw [hα]
      simp
    · rw [hβ]
      simp [hNe.symm]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-! ### 3. Local Cocycle Functionals and Inductive Dual Selmer Annihilation -/

/-- Local matrix-trace linear functional sending $\psi \in W$ to the projected trace
$\mathrm{tr}(P \cdot \mathrm{res}(\psi))$ along a Frobenius projector $P$. -/
@[expose] def matrixTraceFunctional {n : ℕ} {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W]
    (P : Matrix (Fin n) (Fin n) K) (res : W →ₗ[K] Matrix (Fin n) (Fin n) K) : W →ₗ[K] K where
  toFun ψ := Matrix.trace (P * res ψ)
  map_add' ψ₁ ψ₂ := by rw [map_add, mul_add, Matrix.trace_add]
  map_smul' c ψ := by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

/-- Auxiliary-killed dual Selmer subspace $S_0 \cap \bigcap_{v \in Q} \ker(\mathrm{locEval}_v)$
obtained by imposing triviality of projected local dual Selmer classes at $v \in Q$. -/
@[expose] def killedDualSelmer {Place K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (locEval : Place → (W →ₗ[K] K)) (Q : Finset Place) (S₀ : Submodule K W) : Submodule K W :=
  S₀ ⊓ Q.inf (fun v => LinearMap.ker (locEval v))

/-- Chebotarev–adequacy separation condition on a candidate pool of places: every nonzero dual
Selmer class $\psi \in S_0$ is detected by `locEval v ψ ≠ 0` at some $v \in \mathrm{pool}$. -/
@[expose] def SeparatesSelmer {Place K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (locEval : Place → (W →ₗ[K] K)) (pool : Finset Place) (S₀ : Submodule K W) : Prop :=
  ∀ ψ ∈ S₀, ψ ≠ 0 → ∃ v ∈ pool, locEval v ψ ≠ 0

/-- Matrix-trace separation condition for Frobenius projectors $P_v$ and local restriction maps
$\mathrm{res}_v : W \to M_n(K)$ across a candidate place pool. -/
@[expose] def TraceSeparates {n : ℕ} {Place K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (projOf : Place → Matrix (Fin n) (Fin n) K)
    (resOf : Place → (W →ₗ[K] Matrix (Fin n) (Fin n) K))
    (pool : Finset Place) (S₀ : Submodule K W) : Prop :=
  ∀ ψ ∈ S₀, ψ ≠ 0 → ∃ v ∈ pool, Matrix.trace (projOf v * resOf v ψ) ≠ 0

/-- Pointwise evaluation formula for `matrixTraceFunctional`. -/
@[scoped simp] theorem matrixTraceFunctional_apply {n : ℕ} {K W : Type*} [CommRing K]
    [AddCommGroup W] [Module K W] (P : Matrix (Fin n) (Fin n) K)
    (res : W →ₗ[K] Matrix (Fin n) (Fin n) K) (ψ : W) :
    matrixTraceFunctional P res ψ = Matrix.trace (P * res ψ) := rfl

/-- Decomposition of the full local trace $\mathrm{tr}(\mathrm{res}(\psi))$ across a
projector $P$ and its complement $1 - P$. -/
theorem matrixTraceFunctional_add_complement {n : ℕ} {K W : Type*} [CommRing K]
    [AddCommGroup W] [Module K W] (P : Matrix (Fin n) (Fin n) K)
    (res : W →ₗ[K] Matrix (Fin n) (Fin n) K) (ψ : W) :
    matrixTraceFunctional P res ψ + matrixTraceFunctional (complementProjector P) res ψ =
      Matrix.trace (res ψ) := by
  rw [matrixTraceFunctional_apply, matrixTraceFunctional_apply, ← Matrix.trace_add, ← add_mul,
    add_complementProjector, one_mul]

/-- Membership characterization for `killedDualSelmer`: a class lies in the killed dual Selmer
subspace if and only if it lies in $S_0$ and vanishes under `locEval v` for all $v \in Q$. -/
theorem mem_killedDualSelmer_iff {Place K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {locEval : Place → (W →ₗ[K] K)} {Q : Finset Place} {S₀ : Submodule K W} {ψ : W} :
    ψ ∈ killedDualSelmer locEval Q S₀ ↔ ψ ∈ S₀ ∧ ∀ v ∈ Q, locEval v ψ = 0 := by
  unfold killedDualSelmer
  rw [Submodule.mem_inf, Submodule.mem_finsetInf]
  rfl

/-- Killing at the empty auxiliary set $\emptyset$ leaves the dual Selmer space $S_0$ unchanged. -/
@[scoped simp] theorem killedDualSelmer_empty {Place K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] (locEval : Place → (W →ₗ[K] K)) (S₀ : Submodule K W) :
    killedDualSelmer locEval ∅ S₀ = S₀ := by
  unfold killedDualSelmer
  rw [Finset.inf_empty, inf_top_eq]

/-- Antitonicity of `killedDualSelmer` in the auxiliary prime set $Q$. -/
theorem killedDualSelmer_anti {Place K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (locEval : Place → (W →ₗ[K] K)) {Q₁ Q₂ : Finset Place} (hsub : Q₁ ⊆ Q₂)
    (S₀ : Submodule K W) :
    killedDualSelmer locEval Q₂ S₀ ≤ killedDualSelmer locEval Q₁ S₀ := by
  intro ψ hψ
  rw [mem_killedDualSelmer_iff] at hψ ⊢
  exact ⟨hψ.1, fun v hv => hψ.2 v (hsub hv)⟩

/-- Adjoining a single auxiliary place $v$ intersects the killed dual Selmer subspace with the
local kernel $\ker(\mathrm{locEval}_v)$. -/
theorem killedDualSelmer_insert {Place K W : Type*} [DecidableEq Place] [Field K]
    [AddCommGroup W] [Module K W] (locEval : Place → (W →ₗ[K] K)) (v : Place)
    (Q : Finset Place) (S₀ : Submodule K W) :
    killedDualSelmer locEval (insert v Q) S₀ =
      killedDualSelmer locEval Q S₀ ⊓ LinearMap.ker (locEval v) := by
  unfold killedDualSelmer
  rw [Finset.inf_insert]
  ac_rfl

private theorem finrank_inf_ker_add_one {Place K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (locEval : Place → (W →ₗ[K] K)) (S : Submodule K W)
    (v : Place) {ψ : W} (hψ : ψ ∈ S) (hne : locEval v ψ ≠ 0) :
    Module.finrank K ↥(S ⊓ LinearMap.ker (locEval v)) + 1 = Module.finrank K ↥S := by
  let g : ↥S →ₗ[K] K := (locEval v).domRestrict S
  have hg_ne : g ⟨ψ, hψ⟩ ≠ 0 := hne
  have hrange : LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(c * (g ⟨ψ, hψ⟩)⁻¹) • ⟨ψ, hψ⟩, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hg_ne, mul_one]
  have hrk : Module.finrank K ↥(LinearMap.range g) = 1 := by
    rw [hrange, finrank_top K K, Module.finrank_self]
  let e : ↥(LinearMap.ker g) ≃ₗ[K] ↥(S ⊓ LinearMap.ker (locEval v)) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_eq : Module.finrank K ↥(LinearMap.ker g) =
      Module.finrank K ↥(S ⊓ LinearMap.ker (locEval v)) := e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  omega

/-- Single-prime hyperplane dimension drop: if $\psi \in S$ satisfies
$\mathrm{locEval}_v(\psi) \ne 0$, killing at $\{v\}$ drops the $K$-dimension by $1$. -/
theorem finrank_killedDualSelmer_singleton_add_one {Place K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (locEval : Place → (W →ₗ[K] K))
    (S : Submodule K W) (v : Place) {ψ : W} (hψ : ψ ∈ S) (hne : locEval v ψ ≠ 0) :
    Module.finrank K ↥(killedDualSelmer locEval {v} S) + 1 = Module.finrank K ↥S := by
  unfold killedDualSelmer
  rw [Finset.inf_singleton]
  exact finrank_inf_ker_add_one locEval S v hψ hne

/-- Inductive step dimension drop upon inserting an auxiliary place $v$ that nontrivially
evaluates some surviving class $\psi \in \mathrm{killedDualSelmer}(Q, S_0)$. -/
theorem finrank_killedDualSelmer_insert_add_one {Place K W : Type*} [DecidableEq Place] [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (locEval : Place → (W →ₗ[K] K))
    (Q : Finset Place) (S₀ : Submodule K W) (v : Place) {ψ : W}
    (hψ : ψ ∈ killedDualSelmer locEval Q S₀) (hne : locEval v ψ ≠ 0) :
    Module.finrank K ↥(killedDualSelmer locEval (insert v Q) S₀) + 1 =
      Module.finrank K ↥(killedDualSelmer locEval Q S₀) := by
  rw [killedDualSelmer_insert]
  exact finrank_inf_ker_add_one locEval (killedDualSelmer locEval Q S₀) v hψ hne

private theorem finrank_le_finrank_inf_ker_add_one {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (S : Submodule K W) (f : W →ₗ[K] K) :
    Module.finrank K ↥S ≤ Module.finrank K ↥(S ⊓ LinearMap.ker f) + 1 := by
  by_cases hall : ∀ ψ ∈ S, f ψ = 0
  · have heq : S ⊓ LinearMap.ker f = S := by
      rw [inf_eq_left]
      exact fun ψ hψ => hall ψ hψ
    rw [heq]
    omega
  · push Not at hall
    rcases hall with ⟨ψ, hψ, hne⟩
    have hdrop := finrank_inf_ker_add_one (fun _ : Bool => f) S true hψ hne
    change Module.finrank K ↥(S ⊓ LinearMap.ker f) + 1 = Module.finrank K ↥S at hdrop
    omega

/-- Dimension lower bound across any finite auxiliary set $Q$: each auxiliary place cuts out at
most a hyperplane, so $\dim S_0 \le \dim(\mathrm{killedDualSelmer}(Q, S_0)) + |Q|$. -/
theorem finrank_le_killedDualSelmer_add_card {Place K W : Type*}
    [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (locEval : Place → (W →ₗ[K] K)) (Q : Finset Place) (S₀ : Submodule K W) :
    Module.finrank K ↥S₀ ≤ Module.finrank K ↥(killedDualSelmer locEval Q S₀) + Q.card := by
  classical
  induction Q using Finset.cons_induction with
  | empty =>
    rw [killedDualSelmer_empty, Finset.card_empty, add_zero]
  | cons v s hv ih =>
    rw [Finset.cons_eq_insert, Finset.card_insert_of_notMem hv, killedDualSelmer_insert]
    have hstep := finrank_le_finrank_inf_ker_add_one (killedDualSelmer locEval s S₀) (locEval v)
    omega

private theorem separatesSelmer_mono_subspace {Place K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {locEval : Place → (W →ₗ[K] K)} {pool : Finset Place} {S₁ S₂ : Submodule K W}
    (hS : S₁ ≤ S₂) (hSep : SeparatesSelmer locEval pool S₂) :
    SeparatesSelmer locEval pool S₁ :=
  fun ψ hψ hne => hSep ψ (hS hψ) hne

/-- Conversely, if `killedDualSelmer locEval Q S₀ = ⊥` for some $Q \subseteq \mathrm{pool}$,
then `pool` necessarily satisfies `SeparatesSelmer locEval pool S₀`. -/
theorem separatesSelmer_of_killedDualSelmer_eq_bot {Place K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {locEval : Place → (W →ₗ[K] K)} {Q pool : Finset Place}
    {S₀ : Submodule K W} (hsub : Q ⊆ pool) (hkill : killedDualSelmer locEval Q S₀ = ⊥) :
    SeparatesSelmer locEval pool S₀ := by
  intro ψ hψ hne
  by_contra hall
  push Not at hall
  have hmem : ψ ∈ killedDualSelmer locEval Q S₀ := by
    rw [mem_killedDualSelmer_iff]
    exact ⟨hψ, fun v hv => hall v (hsub hv)⟩
  rw [hkill, Submodule.mem_bot] at hmem
  exact hne hmem

/-- Matrix-trace separation `TraceSeparates` directly implies `SeparatesSelmer` for the family
of `matrixTraceFunctional` maps. -/
theorem separatesSelmer_of_traceSeparates {n : ℕ} {Place K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {projOf : Place → Matrix (Fin n) (Fin n) K}
    {resOf : Place → (W →ₗ[K] Matrix (Fin n) (Fin n) K)} {pool : Finset Place}
    {S₀ : Submodule K W} (hTr : TraceSeparates projOf resOf pool S₀) :
    SeparatesSelmer (fun v => matrixTraceFunctional (projOf v) (resOf v)) pool S₀ :=
  hTr

private theorem exists_finset_kill_of_finrank_eq {Place K W : Type*}
    [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (locEval : Place → (W →ₗ[K] K)) (pool : Finset Place) :
    ∀ (d : ℕ) (S : Submodule K W), Module.finrank K ↥S = d →
      SeparatesSelmer locEval pool S →
      ∃ Q ⊆ pool, Q.card ≤ d ∧ killedDualSelmer locEval Q S = ⊥ := by
  classical
  intro d
  induction d with
  | zero =>
    intro S hd _
    refine ⟨∅, Finset.empty_subset pool, Nat.zero_le 0, ?_⟩
    rw [killedDualSelmer_empty]
    exact Submodule.finrank_eq_zero.mp hd
  | succ d ih =>
    intro S hd hSep
    have hSne : S ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hd
      omega
    obtain ⟨ψ, hψ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
    obtain ⟨v, hv_pool, hv_eval⟩ := hSep ψ hψ hne
    let S' : Submodule K W := S ⊓ LinearMap.ker (locEval v)
    have hd' : Module.finrank K ↥S' = d := by
      have hdrop := finrank_inf_ker_add_one locEval S v hψ hv_eval
      change Module.finrank K ↥S' + 1 = Module.finrank K ↥S at hdrop
      omega
    have hSep' : SeparatesSelmer locEval pool S' :=
      separatesSelmer_mono_subspace inf_le_left hSep
    obtain ⟨Q', hQ'_sub, hQ'_card, hQ'_kill⟩ := ih S' hd' hSep'
    refine ⟨insert v Q', Finset.insert_subset_iff.mpr ⟨hv_pool, hQ'_sub⟩, ?_, ?_⟩
    · exact le_trans (Finset.card_insert_le v Q') (Nat.succ_le_succ hQ'_card)
    · ext u
      rw [killedDualSelmer_insert, Submodule.mem_inf, mem_killedDualSelmer_iff, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨huS, huQ'⟩, huv⟩
        have hu' : u ∈ killedDualSelmer locEval Q' S' := by
          rw [mem_killedDualSelmer_iff]
          exact ⟨⟨huS, huv⟩, huQ'⟩
        rw [hQ'_kill, Submodule.mem_bot] at hu'
        exact hu'
      · rintro rfl
        exact ⟨⟨S.zero_mem, fun _ _ => map_zero _⟩, map_zero _⟩

/-- **Inductive Dual Selmer Annihilation Theorem** (Thorne Proposition 4.4 / Clozel–Harris–Taylor
Proposition 2.5.9): if `pool` separates nonzero classes in $S_0$, there exists an auxiliary subset
$Q \subseteq \mathrm{pool}$ of cardinality $|Q| \le \dim_K S_0$ killing $S_0$. -/
theorem exists_finset_killedDualSelmer_eq_bot {Place K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (locEval : Place → (W →ₗ[K] K))
    (pool : Finset Place) (S₀ : Submodule K W) (hSep : SeparatesSelmer locEval pool S₀) :
    ∃ Q ⊆ pool, Q.card ≤ Module.finrank K ↥S₀ ∧ killedDualSelmer locEval Q S₀ = ⊥ :=
  exists_finset_kill_of_finrank_eq locEval pool (Module.finrank K ↥S₀) S₀ rfl hSep

/-- Exact-cardinality Taylor–Wiles auxiliary set selection: under `SeparatesSelmer locEval pool S₀`
and $\dim_K S_0 \le r \le |\mathrm{pool}|$, there exists $Q \subseteq \mathrm{pool}$ of exact
cardinality $|Q| = r$ such that `killedDualSelmer locEval Q S₀ = ⊥`. -/
theorem exists_card_eq_killedDualSelmer_eq_bot {Place K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (locEval : Place → (W →ₗ[K] K))
    (pool : Finset Place) (S₀ : Submodule K W) (r : ℕ)
    (hSep : SeparatesSelmer locEval pool S₀) (hr_low : Module.finrank K ↥S₀ ≤ r)
    (hr_high : r ≤ pool.card) :
    ∃ Q ⊆ pool, Q.card = r ∧ killedDualSelmer locEval Q S₀ = ⊥ := by
  classical
  obtain ⟨Q₀, hQ₀_sub, hQ₀_card, hQ₀_kill⟩ :=
    exists_finset_killedDualSelmer_eq_bot locEval pool S₀ hSep
  have hdiff_le : r - Q₀.card ≤ (pool \ Q₀).card := by
    rw [Finset.card_sdiff_of_subset hQ₀_sub]
    omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hdiff_le
  refine ⟨Q₀ ∪ E, ?_, ?_, ?_⟩
  · exact Finset.union_subset hQ₀_sub (le_trans hE_sub Finset.sdiff_subset)
  · have hdisj : Disjoint Q₀ E :=
      Disjoint.mono_right hE_sub disjoint_sdiff_self_right
    rw [Finset.card_union_of_disjoint hdisj, hE_card]
    have hle : Q₀.card ≤ r := le_trans hQ₀_card hr_low
    omega
  · rw [← le_bot_iff]
    exact le_trans (killedDualSelmer_anti locEval Finset.subset_union_left S₀)
      (le_of_eq hQ₀_kill)

/-- Matrix-trace version of exact-cardinality dual Selmer annihilation: if Frobenius projectors
$P_v$ and local restriction maps $\mathrm{res}_v$ satisfy `TraceSeparates` on a level-$N$
Taylor–Wiles pool, there exists a level-$N$ Taylor–Wiles set $Q \subseteq \mathrm{pool}$ of exact
size $r$ killing $S_0$. -/
theorem exists_taylorWilesSet_card_eq_trace_kill {n : ℕ} {Place K W : Type*}
    [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (l N : ℕ)
    (normOf : Place → ℕ) (projOf : Place → Matrix (Fin n) (Fin n) K)
    (resOf : Place → (W →ₗ[K] Matrix (Fin n) (Fin n) K)) (pool : Finset Place)
    (S₀ : Submodule K W) (r : ℕ) (hPool : TaylorWilesSet l N normOf pool)
    (hTr : TraceSeparates projOf resOf pool S₀) (hr_low : Module.finrank K ↥S₀ ≤ r)
    (hr_high : r ≤ pool.card) :
    ∃ Q ⊆ pool, TaylorWilesSet l N normOf Q ∧ Q.card = r ∧
      killedDualSelmer (fun v => matrixTraceFunctional (projOf v) (resOf v)) Q S₀ = ⊥ := by
  obtain ⟨Q, hQ_sub, hQ_card, hQ_kill⟩ :=
    exists_card_eq_killedDualSelmer_eq_bot
      (fun v => matrixTraceFunctional (projOf v) (resOf v))
      pool S₀ r (separatesSelmer_of_traceSeparates hTr) hr_low hr_high
  exact ⟨Q, hQ_sub, taylorWilesSet_subset hQ_sub hPool, hQ_card, hQ_kill⟩

/-! ### 4. Greenberg–Wiles Tangent Accounting and Patched Power-Series Rings -/

/-- Greenberg–Wiles Euler-characteristic identity relating auxiliary-relaxed primal Selmer rank,
auxiliary-restricted dual Selmer rank, and $|Q|$. -/
@[expose] def IsGreenbergWiles {Place : Type*} (h1Primal h1Dual : Finset Place → ℕ)
    (Q : Finset Place) : Prop :=
  h1Primal Q + h1Dual ∅ = h1Primal ∅ + Q.card + h1Dual Q

/-- Auxiliary-restricted dual Selmer dimension $\dim_K(\mathrm{killedDualSelmer}(Q, S_0))$ at
an auxiliary place set $Q$. -/
@[expose]
noncomputable def selmerDualRank {Place K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (locEval : Place → (W →ₗ[K] K)) (S₀ : Submodule K W) (Q : Finset Place) : ℕ :=
  Module.finrank K ↥(killedDualSelmer locEval Q S₀)

/-- Self-dual polarized primal Selmer dimension $|Q| + \mathrm{selmerDualRank}(Q)$ attached to an
initial Selmer subspace $S_0$ and local functionals `locEval`. -/
@[expose]
noncomputable def selmerPrimalRank {Place K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (locEval : Place → (W →ₗ[K] K)) (S₀ : Submodule K W) (Q : Finset Place) : ℕ :=
  Q.card + selmerDualRank locEval S₀ Q

/-- Augmentation ideal $\ker(\mathrm{constantCoeff})$ of the $r$-variable patched power-series
ring $R[[X_1, \dots, X_r]]$. -/
@[expose] noncomputable def patchedAugIdeal (r : ℕ) (R : Type*) [CommRing R] :
    Ideal (MvPowerSeries (Fin r) R) :=
  RingHom.ker MvPowerSeries.constantCoeff

/-- Linear $R$-functional extracting the coefficient of $X_i$ in $R[[X_1, \dots, X_r]]$. -/
@[expose] noncomputable def patchedLinearCoeff (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) :
    MvPowerSeries (Fin r) R →ₗ[R] R :=
  MvPowerSeries.coeff (Finsupp.single i 1)

/-- Full linear cotangent coordinate map $R[[X_1, \dots, X_r]] \to R^r$ assembling all $r$
degree-$1$ variable coefficients. -/
@[expose] noncomputable def patchedCotangentMap (r : ℕ) (R : Type*) [CommRing R] :
    MvPowerSeries (Fin r) R →ₗ[R] (Fin r → R) :=
  LinearMap.pi (patchedLinearCoeff r R)

/-- In a self-dual polarized setting $h^1_{\Sigma}(\emptyset) = h^1_{\Sigma^*}(\emptyset)$,
killing the dual Selmer group $h^1_{\Sigma_Q^*}(Q) = 0$ locks $h^1_{\Sigma_Q}(Q) = |Q|$. -/
theorem primal_eq_card_of_isGreenbergWiles_kill {Place : Type*}
    {h1Primal h1Dual : Finset Place → ℕ} {Q : Finset Place}
    (hGW : IsGreenbergWiles h1Primal h1Dual Q) (hBal : h1Primal ∅ = h1Dual ∅)
    (hKill : h1Dual Q = 0) :
    h1Primal Q = Q.card := by
  unfold IsGreenbergWiles at hGW
  omega

/-- When adjoining $v \notin Q$ drops the dual Selmer rank by $1$, Greenberg–Wiles balance leaves
the primal Selmer rank unchanged. -/
theorem primal_invariant_of_dual_drop {Place : Type*} [DecidableEq Place]
    {h1Primal h1Dual : Finset Place → ℕ} {Q : Finset Place} {v : Place} (hv : v ∉ Q)
    (hGW₁ : IsGreenbergWiles h1Primal h1Dual Q)
    (hGW₂ : IsGreenbergWiles h1Primal h1Dual (insert v Q))
    (hDrop : h1Dual (insert v Q) + 1 = h1Dual Q) :
    h1Primal (insert v Q) = h1Primal Q := by
  unfold IsGreenbergWiles at hGW₁ hGW₂
  rw [Finset.card_insert_of_notMem hv] at hGW₂
  omega

/-- When adjoining $v \notin Q$ leaves the dual Selmer rank unchanged (e.g. after dual
annihilation), Greenberg–Wiles balance increments the primal Selmer rank by $1$. -/
theorem primal_succ_of_dual_unchanged {Place : Type*} [DecidableEq Place]
    {h1Primal h1Dual : Finset Place → ℕ} {Q : Finset Place} {v : Place} (hv : v ∉ Q)
    (hGW₁ : IsGreenbergWiles h1Primal h1Dual Q)
    (hGW₂ : IsGreenbergWiles h1Primal h1Dual (insert v Q))
    (hEq : h1Dual (insert v Q) = h1Dual Q) :
    h1Primal (insert v Q) = h1Primal Q + 1 := by
  unfold IsGreenbergWiles at hGW₁ hGW₂
  rw [Finset.card_insert_of_notMem hv] at hGW₂
  omega

/-- Vanishing of `selmerDualRank` is equivalent to full annihilation of the dual Selmer space. -/
theorem selmerDualRank_eq_zero_iff {Place K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (locEval : Place → (W →ₗ[K] K))
    (S₀ : Submodule K W) (Q : Finset Place) :
    selmerDualRank locEval S₀ Q = 0 ↔ killedDualSelmer locEval Q S₀ = ⊥ :=
  Submodule.finrank_eq_zero

/-- At $Q = \emptyset$, `selmerPrimalRank` agrees with `selmerDualRank` (polarized self-duality). -/
@[scoped simp] theorem selmerPrimalRank_empty {Place K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] (locEval : Place → (W →ₗ[K] K)) (S₀ : Submodule K W) :
    selmerPrimalRank locEval S₀ ∅ = selmerDualRank locEval S₀ ∅ := by
  unfold selmerPrimalRank
  rw [Finset.card_empty, zero_add]

/-- Concrete verification of `IsGreenbergWiles` for `selmerPrimalRank` paired with
`selmerDualRank`. -/
theorem isGreenbergWiles_selmerPrimalRank {Place K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] (locEval : Place → (W →ₗ[K] K)) (S₀ : Submodule K W) (Q : Finset Place) :
    IsGreenbergWiles (selmerPrimalRank locEval S₀) (selmerDualRank locEval S₀) Q := by
  unfold IsGreenbergWiles selmerPrimalRank
  rw [Finset.card_empty, zero_add]
  omega

/-- The auxiliary-relaxed primal rank `selmerPrimalRank locEval S₀ Q` is always bounded below by
the initial dimension $\dim_K S_0$. -/
theorem finrank_le_selmerPrimalRank {Place K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (locEval : Place → (W →ₗ[K] K))
    (S₀ : Submodule K W) (Q : Finset Place) :
    Module.finrank K ↥S₀ ≤ selmerPrimalRank locEval S₀ Q := by
  unfold selmerPrimalRank selmerDualRank
  have hle := finrank_le_killedDualSelmer_add_card locEval Q S₀
  omega

/-- Whenever `killedDualSelmer locEval Q S₀ = ⊥`, `selmerPrimalRank locEval S₀ Q = Q.card`. -/
theorem selmerPrimalRank_eq_card_of_kill {Place K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] (locEval : Place → (W →ₗ[K] K))
    (S₀ : Submodule K W) {Q : Finset Place} (hKill : killedDualSelmer locEval Q S₀ = ⊥) :
    selmerPrimalRank locEval S₀ Q = Q.card := by
  unfold selmerPrimalRank selmerDualRank
  rw [hKill, finrank_bot, add_zero]

/-- Combined Taylor–Wiles tangent locking: under `SeparatesSelmer locEval pool S₀` and
$\dim_K S_0 \le r \le |\mathrm{pool}|$, there exists $Q \subseteq \mathrm{pool}$ with $|Q| = r$,
trivial dual Selmer space, and relaxed primal tangent dimension locked to $r$. -/
theorem exists_card_eq_selmerPrimalRank_locked {Place K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (locEval : Place → (W →ₗ[K] K))
    (pool : Finset Place) (S₀ : Submodule K W) (r : ℕ)
    (hSep : SeparatesSelmer locEval pool S₀) (hr_low : Module.finrank K ↥S₀ ≤ r)
    (hr_high : r ≤ pool.card) :
    ∃ Q ⊆ pool, Q.card = r ∧ killedDualSelmer locEval Q S₀ = ⊥ ∧
      selmerPrimalRank locEval S₀ Q = r := by
  obtain ⟨Q, hQ_sub, hQ_card, hQ_kill⟩ :=
    exists_card_eq_killedDualSelmer_eq_bot locEval pool S₀ r hSep hr_low hr_high
  refine ⟨Q, hQ_sub, hQ_card, hQ_kill, ?_⟩
  rw [selmerPrimalRank_eq_card_of_kill locEval S₀ hQ_kill, hQ_card]

/-- Membership in `patchedAugIdeal r R` is equivalent to vanishing constant term. -/
theorem mem_patchedAugIdeal_iff {r : ℕ} {R : Type*} [CommRing R]
    {f : MvPowerSeries (Fin r) R} :
    f ∈ patchedAugIdeal r R ↔ MvPowerSeries.constantCoeff f = 0 := Iff.rfl

/-- Every coordinate power-series generator $X_i$ lies in `patchedAugIdeal r R`. -/
theorem X_mem_patchedAugIdeal {r : ℕ} (R : Type*) [CommRing R] (i : Fin r) :
    MvPowerSeries.X i ∈ patchedAugIdeal r R := by
  rw [mem_patchedAugIdeal_iff]
  exact MvPowerSeries.constantCoeff_X i

/-- `patchedLinearCoeff r R i` evaluates to $1$ on the matching variable $X_i$. -/
@[scoped simp] theorem patchedLinearCoeff_X_self {r : ℕ} (R : Type*) [CommRing R] (i : Fin r) :
    patchedLinearCoeff r R i (MvPowerSeries.X i) = 1 := by
  unfold patchedLinearCoeff
  simp [MvPowerSeries.coeff_X]

/-- `patchedLinearCoeff r R i` vanishes on any distinct variable $X_j$ ($i \ne j$). -/
theorem patchedLinearCoeff_X_of_ne {r : ℕ} (R : Type*) [CommRing R] {i j : Fin r}
    (hne : i ≠ j) :
    patchedLinearCoeff r R i (MvPowerSeries.X j) = 0 := by
  unfold patchedLinearCoeff
  rw [MvPowerSeries.coeff_X]
  split_ifs with heq
  · have hval := DFunLike.congr_fun heq i
    simp [hne] at hval
  · rfl

/-- `patchedLinearCoeff r R i` vanishes on every constant power series `C c`. -/
@[scoped simp] theorem patchedLinearCoeff_C {r : ℕ} (R : Type*) [CommRing R] (i : Fin r) (c : R) :
    patchedLinearCoeff r R i (MvPowerSeries.C c) = 0 := by
  unfold patchedLinearCoeff
  rw [MvPowerSeries.coeff_C]
  split_ifs with hzero
  · have hval := DFunLike.congr_fun hzero i
    rw [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hval
    exact False.elim (one_ne_zero hval)
  · rfl

/-- Quadratic augmentation annihilation: if both $f$ and $g$ lie in `patchedAugIdeal r R`, then
all linear coefficients of the product $f g$ vanish. -/
theorem patchedLinearCoeff_mul_eq_zero {r : ℕ} {R : Type*} [CommRing R] (i : Fin r)
    {f g : MvPowerSeries (Fin r) R} (hf : f ∈ patchedAugIdeal r R)
    (hg : g ∈ patchedAugIdeal r R) :
    patchedLinearCoeff r R i (f * g) = 0 := by
  rw [mem_patchedAugIdeal_iff] at hf hg
  unfold patchedLinearCoeff
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  have hi : p.1 i + p.2 i = 1 := by
    have h := DFunLike.congr_fun hp i
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
    exact h
  rcases Nat.eq_zero_or_pos (p.1 i) with h1 | h1
  · have hp1 : p.1 = 0 := by
      ext j
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hj : j = i
      · rw [hj]
        exact h1
      · have h := DFunLike.congr_fun hp j
        rw [Finsupp.add_apply] at h
        simp [hj] at h
        omega
    rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf, zero_mul]
  · have hp2 : p.2 = 0 := by
      ext j
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hj : j = i
      · rw [hj]
        omega
      · have h := DFunLike.congr_fun hp j
        rw [Finsupp.add_apply] at h
        simp [hj] at h
        omega
    rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg, mul_zero]

/-- Coordinate evaluation of `patchedCotangentMap`. -/
@[scoped simp] theorem patchedCotangentMap_apply {r : ℕ} (R : Type*) [CommRing R]
    (f : MvPowerSeries (Fin r) R) (i : Fin r) :
    patchedCotangentMap r R f i = patchedLinearCoeff r R i f := rfl

/-- Explicit linear section of `patchedCotangentMap`: evaluating on $\sum_{j=1}^r v_j X_j$
recovers every target cotangent vector $v \in R^r$. -/
theorem patchedCotangentMap_sum_smul_X {r : ℕ} {R : Type*} [CommRing R] (v : Fin r → R) :
    patchedCotangentMap r R
      (Finset.univ.sum fun j : Fin r => v j • (MvPowerSeries.X j : MvPowerSeries (Fin r) R)) =
        v := by
  ext i
  rw [patchedCotangentMap_apply, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, patchedLinearCoeff_X_self, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [map_smul, patchedLinearCoeff_X_of_ne R hji.symm, smul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Surjectivity of `patchedCotangentMap r R` onto $R^r$. -/
theorem surjective_patchedCotangentMap (r : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (patchedCotangentMap r R) :=
  fun v => ⟨Finset.univ.sum fun j : Fin r => v j • MvPowerSeries.X j,
    patchedCotangentMap_sum_smul_X v⟩

/-- Over a field $K$, the range of `patchedCotangentMap r K` is finite-dimensional of exact
$K$-dimension $r$, matching the $r$ power-series generators of $K[[X_1, \dots, X_r]]$. -/
theorem finrank_range_patchedCotangentMap (r : ℕ) (K : Type*) [Field K] :
    FiniteDimensional K ↥(LinearMap.range (patchedCotangentMap r K)) ∧
      Module.finrank K ↥(LinearMap.range (patchedCotangentMap r K)) = r := by
  refine ⟨inferInstance, ?_⟩
  have htop : LinearMap.range (patchedCotangentMap r K) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_patchedCotangentMap r K)
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-! ### 5. Concrete Ground Realizations and Sharpness Counterexamples -/

/-- Explicit norm assignment $0 \mapsto 101, 1 \mapsto 151$ realizing two distinct level-$2$
Taylor–Wiles prime norms at odd residual characteristic $l = 5$ ($5^2 = 25$). -/
@[expose] def groundNormMap : Fin 2 → ℕ := ![101, 151]

/-- Explicit split $2 \times 2$ Frobenius matrix $\mathrm{diag}(2, 5)$ over $\mathbb{Q}$ with
distinct eigenvalues $2 \ne 5$. -/
@[expose] def frobTwoFive : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![2, 5]

/-- Explicit spectral projectors $P_0 = \mathrm{diag}(1, 0)$ and $P_1 = \mathrm{diag}(0, 1)$ over
$\mathbb{Q}$ indexed by `Fin 2`. -/
@[expose] def groundProjMap (v : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.diagonal (Pi.single v 1 : Fin 2 → ℚ)

/-- Diagonal $\mathbb{Q}$-linear embedding $(x, y) \mapsto \mathrm{diag}(x, y)$ realizing a
two-dimensional dual Selmer space $\mathbb{Q} \times \mathbb{Q}$ inside $M_2(\mathbb{Q})$. -/
@[expose] def groundDiagEmbed : (ℚ × ℚ) →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun p := Matrix.diagonal ![p.1, p.2]
  map_add' p q := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  map_smul' c p := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp

/-- Concrete local matrix-trace functionals on $\mathbb{Q} \times \mathbb{Q}$ extracted via
`groundProjMap v` and `groundDiagEmbed`. -/
@[expose] def groundLocEval (v : Fin 2) : (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  matrixTraceFunctional (groundProjMap v) groundDiagEmbed

/-- Infinite family of non-separating local functionals $(x, y) \mapsto (n + 1) x$ on
$\mathbb{Q} \times \mathbb{Q}$ all vanishing along the line $\{0\} \times \mathbb{Q}$. -/
@[expose] def degenerateLocEval (n : ℕ) : (ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun p := ((n : ℚ) + 1) * p.1
  map_add' p q := by
    change ((n : ℚ) + 1) * (p.1 + q.1) = ((n : ℚ) + 1) * p.1 + ((n : ℚ) + 1) * q.1
    ring
  map_smul' c p := by
    change ((n : ℚ) + 1) * (c * p.1) = c * (((n : ℚ) + 1) * p.1)
    ring

/-- Ground verification that $q_0 = 101 = 1 + 4 \cdot 25$ satisfies `TaylorWilesNorm 5 2 101`. -/
theorem taylorWilesNorm_five_two_101 : TaylorWilesNorm 5 2 101 := by
  simpa using taylorWilesNorm_of_mul_add_one (l := 5) (N := 2) (m := 4) (by omega) (by omega)

/-- Ground verification that $q_1 = 151 = 1 + 6 \cdot 25$ satisfies `TaylorWilesNorm 5 2 151`. -/
theorem taylorWilesNorm_five_two_151 : TaylorWilesNorm 5 2 151 := by
  simpa using taylorWilesNorm_of_mul_add_one (l := 5) (N := 2) (m := 6) (by omega) (by omega)

/-- The two-element place set `Finset.univ : Finset (Fin 2)` under `groundNormMap` is a concrete
level-$2$ Taylor–Wiles auxiliary set for $l = 5$. -/
theorem taylorWilesSet_groundNormMap : TaylorWilesSet 5 2 groundNormMap Finset.univ := by
  intro v _
  fin_cases v
  · exact taylorWilesNorm_five_two_101
  · exact taylorWilesNorm_five_two_151

/-- Concrete auxiliary conductor norm product $101 \cdot 151 = 15251$ on `groundNormMap`. -/
theorem auxNormProd_groundNormMap : auxNormProd groundNormMap Finset.univ = 15251 := by
  unfold auxNormProd groundNormMap
  rw [Fin.prod_univ_two]
  norm_num

/-- Concrete tame inertia diamond order $(5^2)^2 = 625$ at $l = 5, N = 2, r = 2$. -/
theorem diamondOrder_five_two_two : diamondOrder 5 2 2 = 625 := by norm_num [diamondOrder]

/-- Trace normalization $\mathrm{tr}(\mathrm{groundDiagEmbed}(1, 0)) = 1$. -/
theorem groundDiagEmbed_one_zero_trace : Matrix.trace (groundDiagEmbed (1, 0)) = 1 := by
  unfold groundDiagEmbed
  simp [Matrix.trace_diagonal, Fin.sum_univ_two]

/-- Injectivity of the diagonal matrix realization `groundDiagEmbed`. -/
theorem injective_groundDiagEmbed : Function.Injective groundDiagEmbed := by
  intro p q hpq
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hpq
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 1) hpq
  simp only [groundDiagEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

/-- Explicit evaluation of `groundLocEval 0` extracting the first coordinate $p_1$. -/
@[scoped simp] theorem groundLocEval_zero_apply (p : ℚ × ℚ) : groundLocEval 0 p = p.1 := by
  unfold groundLocEval groundProjMap groundDiagEmbed
  simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- Explicit evaluation of `groundLocEval 1` extracting the second coordinate $p_2$. -/
@[scoped simp] theorem groundLocEval_one_apply (p : ℚ × ℚ) : groundLocEval 1 p = p.2 := by
  unfold groundLocEval groundProjMap groundDiagEmbed
  simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- Concrete verification of `TraceSeparates` on the 2D space $\mathbb{Q} \times \mathbb{Q}$. -/
theorem traceSeparates_groundPair :
    TraceSeparates groundProjMap (fun _ => groundDiagEmbed) Finset.univ
      (⊤ : Submodule ℚ (ℚ × ℚ)) := by
  intro p _ hp
  by_cases hp1 : p.1 = 0
  · have hp2 : p.2 ≠ 0 := fun hp2 => hp (Prod.ext hp1 hp2)
    refine ⟨1, Finset.mem_univ 1, ?_⟩
    have hev := groundLocEval_one_apply p
    rw [groundLocEval, matrixTraceFunctional_apply] at hev
    rw [hev]
    exact hp2
  · refine ⟨0, Finset.mem_univ 0, ?_⟩
    have hev := groundLocEval_zero_apply p
    rw [groundLocEval, matrixTraceFunctional_apply] at hev
    rw [hev]
    exact hp1

/-- Concrete verification of `SeparatesSelmer` on $\mathbb{Q} \times \mathbb{Q}$ for
`groundLocEval`. -/
theorem separatesSelmer_groundLocEval :
    SeparatesSelmer groundLocEval Finset.univ (⊤ : Submodule ℚ (ℚ × ℚ)) :=
  separatesSelmer_of_traceSeparates traceSeparates_groundPair

/-- Single-prime step on $\mathbb{Q} \times \mathbb{Q}$: killing at $\{0\}$ drops dimension from
$2$ to $1$. -/
theorem finrank_killedDualSelmer_groundZero :
    FiniteDimensional ℚ ↥(killedDualSelmer groundLocEval {0} ⊤) ∧
      Module.finrank ℚ ↥(killedDualSelmer groundLocEval {0} ⊤) = 1 := by
  refine ⟨inferInstance, ?_⟩
  have htop : Module.finrank ℚ ↥(⊤ : Submodule ℚ (ℚ × ℚ)) = 2 := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_self]
  have hdrop := finrank_killedDualSelmer_singleton_add_one groundLocEval ⊤ 0
    (ψ := (1, 0)) Submodule.mem_top (by simp)
  omega

/-- Full two-prime annihilation of the 2D dual Selmer space $\mathbb{Q} \times \mathbb{Q}$ under
`groundLocEval`. -/
theorem killedDualSelmer_groundLocEval_univ :
    killedDualSelmer groundLocEval Finset.univ ⊤ = ⊥ := by
  ext p
  rw [mem_killedDualSelmer_iff, Submodule.mem_bot]
  constructor
  · rintro ⟨_, hall⟩
    have h0 := hall 0 (Finset.mem_univ 0)
    have h1 := hall 1 (Finset.mem_univ 1)
    rw [groundLocEval_zero_apply] at h0
    rw [groundLocEval_one_apply] at h1
    exact Prod.ext h0 h1
  · rintro rfl
    exact ⟨Submodule.mem_top, fun _ _ => map_zero _⟩

/-- Locked primal Selmer dimension `selmerPrimalRank = 2` after killing
$\mathbb{Q} \times \mathbb{Q}$ at `Finset.univ`. -/
theorem selmerPrimalRank_groundLocEval_univ :
    selmerPrimalRank groundLocEval ⊤ Finset.univ = 2 := by
  rw [selmerPrimalRank_eq_card_of_kill groundLocEval ⊤ killedDualSelmer_groundLocEval_univ]
  simp

/-- Quadratic eigenvalue annihilation `(F - 2I)(F - 5I) = 0` for `frobTwoFive`. -/
theorem hasTwoEigenvalues_frobTwoFive : HasTwoEigenvalues 2 5 frobTwoFive := by
  apply hasTwoEigenvalues_diagonal_of_or
  intro i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The Lagrange projector `lagrangeProjector 2 5` applied to `frobTwoFive` equals
`groundProjMap 0 = diag(1, 0)`. -/
theorem lagrangeProjector_frobTwoFive_eq :
    lagrangeProjector 2 5 (by norm_num) frobTwoFive = groundProjMap 0 := by
  unfold frobTwoFive groundProjMap
  rw [lagrangeProjector_diagonal_eq (by norm_num)]
  · congr 1
    ext i
    fin_cases i
    · simp
    · simp
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Concrete verification that `lagrangeProjector 2 5 _ frobTwoFive` is a spectral idempotent of
`frobTwoFive`. -/
theorem isSpectralIdempotent_frobTwoFive :
    IsSpectralIdempotent frobTwoFive (lagrangeProjector 2 5 (by norm_num) frobTwoFive) := by
  rw [lagrangeProjector_frobTwoFive_eq]
  exact isSpectralIdempotent_frobCoordIdempotent ![2, 5] 0

/-- Both coordinate projectors `groundProjMap 0` and `groundProjMap 1` are spectral idempotents of
`frobTwoFive`. -/
theorem isSpectralIdempotent_groundProjMap (v : Fin 2) :
    IsSpectralIdempotent frobTwoFive (groundProjMap v) :=
  isSpectralIdempotent_frobCoordIdempotent ![2, 5] v

/-- **Sharpness (a) — General Cardinality Obstruction**: whenever $|Q| < \dim_K S_0$, the auxiliary
set $Q$ has too few places to annihilate $S_0$, so `killedDualSelmer locEval Q S₀ ≠ ⊥`. -/
theorem killedDualSelmer_ne_bot_of_card_lt_finrank {Place K W : Type*}
    [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (locEval : Place → (W →ₗ[K] K)) {Q : Finset Place} {S₀ : Submodule K W}
    (hlt : Q.card < Module.finrank K ↥S₀) :
    killedDualSelmer locEval Q S₀ ≠ ⊥ := by
  intro hbot
  have hle := finrank_le_killedDualSelmer_add_card locEval Q S₀
  rw [hbot, finrank_bot, zero_add] at hle
  omega

/-- **Sharpness (a) — Concrete Realization**: a single auxiliary place $\{v\}$ of cardinality
$1 < 2$ can never kill $\mathbb{Q} \times \mathbb{Q}$ under `groundLocEval`. -/
theorem killedDualSelmer_groundSingleton_ne_bot (v : Fin 2) :
    killedDualSelmer groundLocEval {v} ⊤ ≠ ⊥ := by
  apply killedDualSelmer_ne_bot_of_card_lt_finrank
  rw [Finset.card_singleton, finrank_top, Module.finrank_prod, Module.finrank_self]
  omega

/-- Pointwise evaluation formula for `degenerateLocEval`. -/
@[scoped simp] theorem degenerateLocEval_apply (n : ℕ) (p : ℚ × ℚ) :
    degenerateLocEval n p = ((n : ℚ) + 1) * p.1 := rfl

/-- **Sharpness (b) — Failure of Separation**: no finite pool $P \subseteq \mathbb{N}$ separates
$\mathbb{Q} \times \mathbb{Q}$ under `degenerateLocEval`. -/
theorem not_separatesSelmer_degenerateLocEval (pool : Finset ℕ) :
    ¬ SeparatesSelmer degenerateLocEval pool ⊤ := by
  intro hSep
  rcases hSep (0, 1) Submodule.mem_top (by simp) with ⟨n, _, hne⟩
  simp at hne

/-- **Sharpness (b) — Non-Annihilation For Arbitrarily Large $Q$**: without Chebotarev–adequacy
separation, `killedDualSelmer degenerateLocEval Q ⊤ ≠ ⊥` for every finite subset
$Q \subseteq \mathbb{N}$, regardless of how large $|Q|$ is. -/
theorem killedDualSelmer_degenerateLocEval_ne_bot (Q : Finset ℕ) :
    killedDualSelmer degenerateLocEval Q ⊤ ≠ ⊥ := by
  intro hbot
  have hmem : ((0 : ℚ), (1 : ℚ)) ∈ killedDualSelmer degenerateLocEval Q ⊤ := by
    rw [mem_killedDualSelmer_iff]
    exact ⟨Submodule.mem_top, fun n _ => by simp⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact (by simp : ((0 : ℚ), (1 : ℚ)) ≠ 0) hmem

/-- **Sharpness (c) — Level-$1$ Split Norm Witness**: $q = 7 \equiv 1 \pmod 3$ satisfies
`TaylorWilesNorm 3 1 7`. -/
theorem taylorWilesNorm_three_one_seven : TaylorWilesNorm 3 1 7 := by
  simpa using taylorWilesNorm_of_mul_add_one (l := 3) (N := 1) (m := 2) (by omega) (by omega)

/-- **Sharpness (c) — Failure of Level-$2$ Lifting**: $q = 7 \not\equiv 1 \pmod 9$ fails
`TaylorWilesNorm 3 2 7`, showing the level-$N$ Taylor–Wiles filtration is strictly descending. -/
theorem not_taylorWilesNorm_three_two_seven : ¬ TaylorWilesNorm 3 2 7 := by
  rintro ⟨_, _, hmod⟩
  rw [Nat.ModEq] at hmod
  norm_num at hmod

/-- **Sharpness (c) — General Tower Strictness**: for every odd prime $l \ge 3$ and every level
$N$, the minimal norm $q = 1 + l^N$ satisfies `TaylorWilesNorm l N (1 + l ^ N)` but never lifts
to level $N + 1$. -/
theorem taylorWilesNorm_strict_tower {l N : ℕ} (hl : 3 ≤ l) :
    TaylorWilesNorm l N (1 + l ^ N) ∧ ¬ TaylorWilesNorm l (N + 1) (1 + l ^ N) := by
  refine ⟨?_, ?_⟩
  · have h := taylorWilesNorm_of_mul_add_one (l := l) (N := N) (m := 1) hl (by omega)
    simpa using h
  · intro hnext
    have hlow := one_add_pow_le_of_taylorWilesNorm hnext
    have hpos : 1 ≤ l ^ N := Nat.one_le_pow N l (by omega)
    have hlt : l ^ N < l ^ (N + 1) := by
      rw [pow_succ]
      nlinarith
    omega

/-! ### 6. Cross-Module Synthesis: Thorne Adequacy to Taylor–Wiles Selmer Annihilation -/

/-- Chebotarev Frobenius-projector realization condition linking semisimple images of a
residual representation $\rho$ and a global cocycle matrix evaluation $\Phi$ to local
Frobenius projectors on a candidate auxiliary prime pool. -/
@[expose] def IsChebotarevPool {n : ℕ} {G Place K W : Type*} [CommRing K] [Group G]
    [AddCommGroup W] [Module K W]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (Φ : W →ₗ[K] Matrix (Fin n) (Fin n) K)
    (projOf : Place → Matrix (Fin n) (Fin n) K)
    (resOf : Place → (W →ₗ[K] Matrix (Fin n) (Fin n) K))
    (pool : Finset Place) (S₀ : Submodule K W) : Prop :=
  (∀ ψ ∈ S₀, ψ ≠ 0 → Φ ψ ≠ 0) ∧
    ∀ A ∈ PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.semisimpleImages ρ,
      ∀ ψ ∈ S₀,
        PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.tracePairing A (Φ ψ) ≠ 0 →
          ∃ v ∈ pool, Matrix.trace (projOf v * resOf v ψ) ≠ 0

/-- Full Chebotarev surjectivity onto a finite residual group $G$ realizes
`IsChebotarevPool` over `Finset.univ` whenever $\Phi$ is injective on $S_0$. -/
theorem isChebotarevPool_univ {n : ℕ} {G K W : Type*} [CommRing K] [Group G] [Fintype G]
    [AddCommGroup W] [Module K W]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (Φ : W →ₗ[K] Matrix (Fin n) (Fin n) K) (S₀ : Submodule K W)
    (hInj : ∀ ψ ∈ S₀, ψ ≠ 0 → Φ ψ ≠ 0) :
    IsChebotarevPool ρ Φ (fun g => (ρ g).1) (fun _ => Φ) Finset.univ S₀ := by
  refine ⟨hInj, fun A hA ψ _ hTr => ?_⟩
  rcases hA with ⟨g, _, rfl⟩
  exact ⟨g, Finset.mem_univ g, hTr⟩

/-- Under Thorne adequacy of $\rho$, every nonzero matrix $B \in M_n(K)$ pairs nontrivially
under the bilinear trace form with at least one separably semisimple image in $\rho(G)$. -/
theorem exists_semisimple_trace_of_adequate {n : ℕ} {G K : Type*}
    [Field K] [Group G] {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    (hAdq : PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.IsThorneAdequate ρ)
    {B : Matrix (Fin n) (Fin n) K} (hB : B ≠ 0) :
    ∃ A ∈ PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.semisimpleImages ρ,
      PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.tracePairing A B ≠ 0 :=
  PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.exists_mem_tracePairing_ne_zero
    hAdq.2.2 hB

/-- Thorne adequacy-to-separation synthesis (Thorne 2012, Prop. 4.4): if $\rho$ is Thorne
adequate and `(pool, projOf, resOf)` satisfies `IsChebotarevPool`, then `TraceSeparates`
holds on $S_0$. -/
theorem traceSeparates_of_adequate_pool {n : ℕ} {G Place K W : Type*}
    [Field K] [Group G] [AddCommGroup W] [Module K W]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    {Φ : W →ₗ[K] Matrix (Fin n) (Fin n) K}
    {projOf : Place → Matrix (Fin n) (Fin n) K}
    {resOf : Place → (W →ₗ[K] Matrix (Fin n) (Fin n) K)}
    {pool : Finset Place} {S₀ : Submodule K W}
    (hAdq : PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.IsThorneAdequate ρ)
    (hCheb : IsChebotarevPool ρ Φ projOf resOf pool S₀) :
    TraceSeparates projOf resOf pool S₀ := by
  intro ψ hψ hNe
  obtain ⟨A, hA_mem, hTr_ne⟩ :=
    exists_semisimple_trace_of_adequate hAdq (hCheb.1 ψ hψ hNe)
  exact hCheb.2 A hA_mem ψ hψ hTr_ne

/-- Complete Thorne adequacy Selmer-killing theorem (Thorne 2012, Thm. 2.20 & Prop. 4.4):
for any Thorne-adequate residual representation $\rho$ and Chebotarev-realized level-$N$
Taylor–Wiles pool, there exists a level-$N$ auxiliary set $Q \subseteq \mathrm{pool}$ of exact
cardinality $r$ annihilating the entire dual Selmer subspace $S_0$. -/
theorem exists_twSet_kill_of_adequate {n : ℕ} {G Place K W : Type*}
    [Field K] [Group G] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (l N : ℕ) (normOf : Place → ℕ)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    {Φ : W →ₗ[K] Matrix (Fin n) (Fin n) K}
    (projOf : Place → Matrix (Fin n) (Fin n) K)
    (resOf : Place → (W →ₗ[K] Matrix (Fin n) (Fin n) K))
    (pool : Finset Place) (S₀ : Submodule K W) (r : ℕ)
    (hPool : TaylorWilesSet l N normOf pool)
    (hAdq : PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.IsThorneAdequate ρ)
    (hCheb : IsChebotarevPool ρ Φ projOf resOf pool S₀)
    (hr_low : Module.finrank K ↥S₀ ≤ r) (hr_high : r ≤ pool.card) :
    ∃ Q ⊆ pool, TaylorWilesSet l N normOf Q ∧ Q.card = r ∧
      killedDualSelmer (fun v => matrixTraceFunctional (projOf v) (resOf v)) Q S₀ = ⊥ :=
  exists_taylorWilesSet_card_eq_trace_kill l N normOf projOf resOf pool S₀ r hPool
    (traceSeparates_of_adequate_pool hAdq hCheb) hr_low hr_high

/-- Clozel–Harris–Taylor bigness Selmer-killing corollary (CHT 2008, Prop. 2.5.9): every
CHT-big residual representation $\rho$ is Thorne adequate and therefore admits a level-$N$
Taylor–Wiles auxiliary set $Q \subseteq \mathrm{pool}$ of cardinality $r$ annihilating $S_0$. -/
theorem exists_twSet_kill_of_isBigRep {n : ℕ} {G Place K W : Type*}
    [Field K] [Group G] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (l N : ℕ) (normOf : Place → ℕ)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    {Φ : W →ₗ[K] Matrix (Fin n) (Fin n) K}
    (projOf : Place → Matrix (Fin n) (Fin n) K)
    (resOf : Place → (W →ₗ[K] Matrix (Fin n) (Fin n) K))
    (pool : Finset Place) (S₀ : Submodule K W) (r : ℕ)
    (hPool : TaylorWilesSet l N normOf pool)
    (hBig : PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.IsBigRep ρ)
    (hCheb : IsChebotarevPool ρ Φ projOf resOf pool S₀)
    (hr_low : Module.finrank K ↥S₀ ≤ r) (hr_high : r ≤ pool.card) :
    ∃ Q ⊆ pool, TaylorWilesSet l N normOf Q ∧ Q.card = r ∧
      killedDualSelmer (fun v => matrixTraceFunctional (projOf v) (resOf v)) Q S₀ = ⊥ :=
  exists_twSet_kill_of_adequate l N normOf projOf resOf pool S₀ r hPool
    (PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace.isThorneAdequate_of_isBigRep hBig)
    hCheb hr_low hr_high

/-- Ground failure of `TaylorWilesSet` at level $N = 3$ for `groundNormMap`. -/
theorem not_taylorWilesSet_three_groundNormMap :
    ¬ TaylorWilesSet 5 3 groundNormMap Finset.univ := by
  intro hSet
  rcases hSet 0 (Finset.mem_univ 0) with ⟨_, _, hmod⟩
  rw [groundNormMap, Nat.ModEq] at hmod
  norm_num at hmod

/-- Ground negative witnesses for `HasTwoEigenvalues` and `IsSpectralIdempotent` on
`frobTwoFive`. -/
theorem not_eigenvalues_and_spectral_frobTwoFive :
    ¬ HasTwoEigenvalues 2 3 frobTwoFive ∧
      ¬ IsSpectralIdempotent frobTwoFive (Matrix.single (0 : Fin 2) 1 (1 : ℚ)) := by
  refine ⟨fun hTwo => ?_, fun hSpec => ?_⟩
  · unfold HasTwoEigenvalues at hTwo
    rw [aeval_C_eq_smul_one, aeval_C_eq_smul_one] at hTwo
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 1) hTwo
    simp [frobTwoFive, Matrix.mul_apply, Fin.sum_univ_two] at h11
    norm_num at h11
  · have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) hSpec.1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Ground singleton failure of `TraceSeparates` and `SeparatesSelmer` on $\mathbb{Q} \times
\mathbb{Q}$. -/
theorem not_separates_ground_singleton :
    ¬ TraceSeparates groundProjMap (fun _ => groundDiagEmbed) {0}
        (⊤ : Submodule ℚ (ℚ × ℚ)) ∧
      ¬ SeparatesSelmer groundLocEval {0} (⊤ : Submodule ℚ (ℚ × ℚ)) := by
  have hnot : ¬ SeparatesSelmer groundLocEval {0} (⊤ : Submodule ℚ (ℚ × ℚ)) := by
    rintro hSep
    rcases hSep (0, 1) Submodule.mem_top (by simp) with ⟨v, hv, hne⟩
    rw [Finset.mem_singleton] at hv
    subst hv
    exact hne (groundLocEval_zero_apply (0, 1))
  exact ⟨fun hTr => hnot (separatesSelmer_of_traceSeparates hTr), hnot⟩

/-- Ground positive and negative witnesses for `IsGreenbergWiles` over `Fin 2`. -/
theorem isGreenbergWiles_ground_and_not_zero :
    IsGreenbergWiles (selmerPrimalRank groundLocEval ⊤)
        (selmerDualRank groundLocEval ⊤) Finset.univ ∧
      ¬ IsGreenbergWiles (fun _ : Finset (Fin 2) => 0) (fun _ => 0) Finset.univ :=
  ⟨isGreenbergWiles_selmerPrimalRank groundLocEval ⊤ Finset.univ, by
    unfold IsGreenbergWiles
    simp⟩

/-- Ground positive and negative witnesses for `IsChebotarevPool` in rank $2$ over $\mathbb{Q}$. -/
theorem isChebotarevPool_ground_and_not_zero :
    IsChebotarevPool (AdequateSpanTrace.dihedralFourRep ℚ) groundDiagEmbed
        (fun g => (AdequateSpanTrace.dihedralFourRep ℚ g).1) (fun _ => groundDiagEmbed)
        Finset.univ (⊤ : Submodule ℚ (ℚ × ℚ)) ∧
      ¬ IsChebotarevPool (AdequateSpanTrace.dihedralFourRep ℚ) groundDiagEmbed
        (fun g => (AdequateSpanTrace.dihedralFourRep ℚ g).1) (fun _ => 0)
        Finset.univ (⊤ : Submodule ℚ (ℚ × ℚ)) := by
  refine ⟨isChebotarevPool_univ _ _ _ fun ψ _ hψ h0 =>
    hψ (injective_groundDiagEmbed (h0.trans groundDiagEmbed.map_zero.symm)), fun hCheb => ?_⟩
  have hTr := traceSeparates_of_adequate_pool
    AdequateSpanTrace.rational_dihedralFour_adequate_and_not_big.1 hCheb
  rcases hTr (1, 0) Submodule.mem_top (by simp) with ⟨_, _, hv⟩
  simp at hv

end PaperLib.NumberTheory.GaloisDeformation.AuxiliaryPrimeKill

end
