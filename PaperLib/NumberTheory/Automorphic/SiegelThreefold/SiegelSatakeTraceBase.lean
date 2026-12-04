/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.GaloisRepresentations.EichlerShimuraRelation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Siegel Primes, Graded Lefschetz Traces, and Diagonal Satake Power Sums

Provides elementary unramified-place predicates (`IsUnramifiedSiegelPrime`, `UnramifiedPlace`),
alternating graded Frobenius--Hecke Lefschetz traces (`frobHeckeTrace`, `gradedLefschetzTrace`),
and diagonal Satake characteristic-polynomial and power-sum identities (`satakeDiagMatrix`,
`satakeFrobEndo`, `satakePowerSum`, `satakeEulerPoly`, `charpolyRev_satakeMatrix`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped BigOperators Polynomial
open NumberTheory.GaloisRepresentations

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSatakeTraceBase

/-- Unramified prime predicate for the level-`N` genus-`2` Siegel modular threefold with
`ℤ_[ℓ]`-coefficients: `q` is prime and coprime to `2 * N * ℓ`. -/
def IsUnramifiedSiegelPrime (N ℓ q : ℕ) : Prop :=
  q.Prime ∧ Nat.Coprime q (2 * N * ℓ)

/-- Primality of an unramified Siegel prime. -/
theorem IsUnramifiedSiegelPrime.prime {N ℓ q : ℕ} (h : IsUnramifiedSiegelPrime N ℓ q) :
    q.Prime :=
  h.1

/-- Every unramified Siegel prime is odd (`q ≠ 2`). -/
theorem IsUnramifiedSiegelPrime.ne_two {N ℓ q : ℕ} (h : IsUnramifiedSiegelPrime N ℓ q) :
    q ≠ 2 := by
  intro hq2
  subst hq2
  have h2 : Nat.Coprime 2 2 := h.2.coprime_dvd_right ⟨N * ℓ, by ring⟩
  norm_num at h2

/-- Every unramified Siegel prime is distinct from the coefficient prime `ℓ`. -/
theorem IsUnramifiedSiegelPrime.ne_adic {N ℓ q : ℕ} (h : IsUnramifiedSiegelPrime N ℓ q) :
    ℓ ≠ q := by
  intro heq
  subst heq
  have hℓ : Nat.Coprime ℓ ℓ := h.2.coprime_dvd_right ⟨2 * N, by ring⟩
  rw [Nat.coprime_self] at hℓ
  exact h.1.ne_one hℓ

/-- Coprimality `Nat.Coprime ℓ q` for any unramified Siegel prime `q`. -/
theorem IsUnramifiedSiegelPrime.coprime_adic {N ℓ q : ℕ} (h : IsUnramifiedSiegelPrime N ℓ q) :
    Nat.Coprime ℓ q :=
  (h.2.coprime_dvd_right ⟨2 * N, by ring⟩).symm

/-- Invertibility of `(q : ℤ_[ℓ])` for any unramified Siegel prime `q`. -/
theorem IsUnramifiedSiegelPrime.isUnit_padicInt {N ℓ q : ℕ} [Fact ℓ.Prime]
    (h : IsUnramifiedSiegelPrime N ℓ q) : IsUnit (q : ℤ_[ℓ]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact h.coprime_adic

/-- Compatibility with `EichlerShimuraRelation.IsGoodPrime (2 * N) ℓ q` whenever `1 ≤ N`. -/
theorem IsUnramifiedSiegelPrime.isGoodPrime_two_mul {N ℓ q : ℕ} [Fact ℓ.Prime]
    (hN : 1 ≤ N) (h : IsUnramifiedSiegelPrime N ℓ q) :
    EichlerShimuraRelation.IsGoodPrime (2 * N) ℓ q :=
  ⟨⟨by omega, Fact.out⟩, h.1.two_le, h.1, h.2⟩

/-- Guarded arithmetic predicate for an unramified good place $(p, \ell, q, j)$ requiring $p$
prime, $\ell$ coprime to $p$, residue cardinality $q \ge 2$, and Frobenius power $j \ge 1$. -/
def UnramifiedPlace (p l q j : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Coprime l p ∧ 2 ≤ q ∧ 1 ≤ j

/-- Constructor assembling `UnramifiedPlace p l q j` from `[Fact p.Prime]`, $\gcd(\ell, p) = 1$,
residue-cardinality bound $2 \le q$, and positive Frobenius iteration $1 \le j$. -/
theorem unramifiedPlace_of_fact (p l q j : ℕ) [Fact p.Prime]
    (hlp : Nat.Coprime l p) (hq : 2 ≤ q) (hj : 1 ≤ j) :
    UnramifiedPlace p l q j :=
  ⟨Fact.out, hlp, hq, hj⟩

/-- Every unramified good place satisfies strict inequalities $1 < q$ and $1 < q^j$. -/
theorem UnramifiedPlace.one_lt_q_pow {p l q j : ℕ} (hp : UnramifiedPlace p l q j) :
    1 < q ∧ 1 < q ^ j := by
  have hq : 1 < q := Nat.lt_of_lt_of_le (by decide) hp.2.2.1
  have hj : j ≠ 0 := by
    have hj1 : 1 ≤ j := hp.2.2.2
    omega
  exact ⟨hq, one_lt_pow₀ hq hj⟩

/-- When the $\ell$-adic coefficient characteristic $\ell$ is prime, `UnramifiedPlace p l q j`
guarantees $p \neq \ell$. -/
theorem UnramifiedPlace.ne_ell {p l q j : ℕ} (hp : UnramifiedPlace p l q j)
    (hl : Nat.Prime l) : p ≠ l := by
  intro heq
  subst heq
  have hcop : Nat.Coprime p p := hp.2.1
  rw [Nat.coprime_self] at hcop
  exact hp.1.ne_one hcop

/-- Joint Frobenius--Hecke linear endomorphism $F^j \circ T$ acting on a $K$-module $V$ at
Frobenius iteration power $j \in \mathbb{N}$. -/
def frobHeckeEndo {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (F T : V →ₗ[K] V) (j : ℕ) : V →ₗ[K] V := (F ^ j) ∘ₗ T

/-- Genuine `LinearMap.trace` of the joint Frobenius--Hecke endomorphism $F^j \circ T$ on a
$K$-module $V$. -/
noncomputable def frobHeckeTrace {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (F T : V →ₗ[K] V) (j : ℕ) : K :=
  LinearMap.trace K V (frobHeckeEndo F T j)

/-- When the Frobenius operator $F$ commutes with the Hecke operator $T$, every iterate $F^j$
commutes with $T$, so $F^j \circ T = T \circ F^j$. -/
theorem frobHeckeEndo_comm {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {F T : V →ₗ[K] V} (hcomm : Commute F T) (j : ℕ) :
    frobHeckeEndo F T j = T ∘ₗ (F ^ j) := by
  unfold frobHeckeEndo
  exact hcomm.pow_left j

/-- Vanishing of the Frobenius--Hecke trace when the away-from-$p$ Hecke operator $T$ is zero. -/
@[scoped simp] theorem frobHeckeTrace_zero_right {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (F : V →ₗ[K] V) (j : ℕ) :
    frobHeckeTrace F 0 j = 0 := by
  unfold frobHeckeTrace frobHeckeEndo
  simp

/-- Additivity of `frobHeckeTrace` in the away-from-$p$ Hecke test endomorphism $T_1 + T_2$. -/
theorem frobHeckeTrace_add_right {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (F T₁ T₂ : V →ₗ[K] V) (j : ℕ) :
    frobHeckeTrace F (T₁ + T₂) j = frobHeckeTrace F T₁ j + frobHeckeTrace F T₂ j := by
  unfold frobHeckeTrace frobHeckeEndo
  rw [LinearMap.comp_add, map_add]

/-- Scalar linearity of `frobHeckeTrace` in the away-from-$p$ Hecke endomorphism $c \cdot T$. -/
theorem frobHeckeTrace_smul_right {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (F T : V →ₗ[K] V) (c : K) (j : ℕ) :
    frobHeckeTrace F (c • T) j = c * frobHeckeTrace F T j := by
  unfold frobHeckeTrace frobHeckeEndo
  rw [LinearMap.comp_smul, map_smul, smul_eq_mul]

/-- Cyclic trace symmetry identifying $\mathrm{tr}(F^j \circ T)$ with $\mathrm{tr}(T \circ F^j)$
on any finite free $K$-module $V$. -/
theorem frobHeckeTrace_eq_swap {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V] (F T : V →ₗ[K] V) (j : ℕ) :
    frobHeckeTrace F T j = LinearMap.trace K V (T ∘ₗ (F ^ j)) := by
  unfold frobHeckeTrace frobHeckeEndo
  exact LinearMap.trace_comp_comm' T (F ^ j)

/-- Evaluating `frobHeckeTrace` at the identity Hecke operator recovers
$\mathrm{tr}(F^j \mid V)$. -/
@[scoped simp] theorem frobHeckeTrace_id_right {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (F : V →ₗ[K] V) (j : ℕ) :
    frobHeckeTrace F LinearMap.id j = LinearMap.trace K V (F ^ j) := by
  unfold frobHeckeTrace frobHeckeEndo
  rw [LinearMap.comp_id]

/-- Direct-sum additivity of `frobHeckeTrace` across product representations $V \times W$. -/
theorem frobHeckeTrace_prodMap {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Free K W] [Module.Finite K W]
    (FV TV : V →ₗ[K] V) (FW TW : W →ₗ[K] W) (j : ℕ) :
    frobHeckeTrace (LinearMap.prodMap FV FW) (LinearMap.prodMap TV TW) j =
      frobHeckeTrace FV TV j + frobHeckeTrace FW TW j := by
  unfold frobHeckeTrace frobHeckeEndo
  have hpow : (LinearMap.prodMap FV FW) ^ j = LinearMap.prodMap (FV ^ j) (FW ^ j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro x
      cases x
      rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih]
      rfl
  rw [hpow]
  exact LinearMap.trace_prodMap' ((FV ^ j) ∘ₗ TV) ((FW ^ j) ∘ₗ TW)

/-- Invariance of `frobHeckeTrace` under conjugation by any $K$-linear equivalence
$e : V \simeq_K W$. -/
theorem frobHeckeTrace_conj {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (F T : V →ₗ[K] V) (j : ℕ) :
    frobHeckeTrace (e.conj F) (e.conj T) j = frobHeckeTrace F T j := by
  unfold frobHeckeTrace frobHeckeEndo
  have hpow : (e.conj F) ^ j = e.conj (F ^ j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro y
      simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      apply LinearMap.ext
      intro y
      simp [LinearEquiv.conj_apply]
  rw [hpow]
  have hcomp : e.conj (F ^ j) ∘ₗ e.conj T = e.conj ((F ^ j) ∘ₗ T) := by
    apply LinearMap.ext
    intro y
    simp [LinearEquiv.conj_apply]
  rw [hcomp, LinearMap.trace_conj']

/-- Alternating graded Lefschetz trace $\sum_{d < m} (-1)^d \mathrm{tr}(F_d^j \circ T_d \mid V_d)$
across a finite family of graded intersection-cohomology modules. -/
noncomputable def gradedLefschetzTrace {K : Type*} [CommRing K] {m : ℕ}
    {V : Fin m → Type*} [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
    (F T : ∀ d, V d →ₗ[K] V d) (j : ℕ) : K :=
  ∑ d : Fin m, ((-1 : K) ^ (d : ℕ)) * frobHeckeTrace (F d) (T d) j

/-- Vanishing of the alternating graded Lefschetz trace when all graded Hecke operators vanish. -/
@[scoped simp] theorem gradedLefschetzTrace_zero_right {K : Type*} [CommRing K] {m : ℕ}
    {V : Fin m → Type*} [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
    (F : ∀ d, V d →ₗ[K] V d) (j : ℕ) :
    gradedLefschetzTrace F (fun _ ↦ 0) j = 0 := by
  unfold gradedLefschetzTrace
  simp

/-- Linearity of `gradedLefschetzTrace` under addition of graded Hecke endomorphism families. -/
theorem gradedLefschetzTrace_add_right {K : Type*} [CommRing K] {m : ℕ}
    {V : Fin m → Type*} [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
    (F T₁ T₂ : ∀ d, V d →ₗ[K] V d) (j : ℕ) :
    gradedLefschetzTrace F (fun d ↦ T₁ d + T₂ d) j =
      gradedLefschetzTrace F T₁ j + gradedLefschetzTrace F T₂ j := by
  unfold gradedLefschetzTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [frobHeckeTrace_add_right, mul_add]

/-- Scalar linearity of `gradedLefschetzTrace` under scaling graded Hecke operators by $c \in K$. -/
theorem gradedLefschetzTrace_smul_right {K : Type*} [CommRing K] {m : ℕ}
    {V : Fin m → Type*} [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
    (F T : ∀ d, V d →ₗ[K] V d) (c : K) (j : ℕ) :
    gradedLefschetzTrace F (fun d ↦ c • T d) j = c * gradedLefschetzTrace F T j := by
  unfold gradedLefschetzTrace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [frobHeckeTrace_smul_right]
  ring

/-- Cyclic symmetry of `gradedLefschetzTrace` on finite free graded intersection-cohomology
pieces $(V_d)_{d < m}$. -/
theorem gradedLefschetzTrace_eq_swap {K : Type*} [CommRing K] {m : ℕ}
    {V : Fin m → Type*} [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
    [∀ d, Module.Free K (V d)] [∀ d, Module.Finite K (V d)]
    (F T : ∀ d, V d →ₗ[K] V d) (j : ℕ) :
    gradedLefschetzTrace F T j =
      ∑ d : Fin m, ((-1 : K) ^ (d : ℕ)) * LinearMap.trace K (V d) (T d ∘ₗ (F d ^ j)) := by
  unfold gradedLefschetzTrace
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [frobHeckeTrace_eq_swap]

/-- Middle-degree concentration: when a Hecke projector annihilates every degree $d \neq d_0$,
`gradedLefschetzTrace` reduces to $(-1)^{d_0} \mathrm{tr}(F_{d_0}^j \circ T_{d_0} \mid V_{d_0})$. -/
theorem gradedLefschetzTrace_concentrated {K : Type*} [CommRing K] {m : ℕ}
    {V : Fin m → Type*} [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
    (F T : ∀ d, V d →ₗ[K] V d) (j : ℕ) (d₀ : Fin m)
    (hvan : ∀ d : Fin m, d ≠ d₀ → T d = 0) :
    gradedLefschetzTrace F T j = ((-1 : K) ^ (d₀ : ℕ)) * frobHeckeTrace (F d₀) (T d₀) j := by
  unfold gradedLefschetzTrace
  refine Finset.sum_eq_single d₀ (fun d _ hne ↦ ?_) (fun hnot ↦ ?_)
  · rw [hvan d hne, frobHeckeTrace_zero_right, mul_zero]
  · exact False.elim (hnot (Finset.mem_univ d₀))

/-- Diagonal $n \times n$ Satake matrix $\mathrm{diag}(\alpha_0, \dots, \alpha_{n-1})$ attached to
an unramified Satake parameter tuple $\alpha : \mathrm{Fin}\, n \to K$. -/
def satakeDiagMatrix {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal α

/-- Unramified Satake--Frobenius linear endomorphism on $K^n$ induced by `satakeDiagMatrix α`. -/
def satakeFrobEndo {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    (Fin n → K) →ₗ[K] (Fin n → K) :=
  Matrix.toLin' (satakeDiagMatrix α)

/-- Coordinatewise action of `satakeFrobEndo α` scaling component $i$ by $\alpha_i$. -/
@[scoped simp] theorem satakeFrobEndo_apply {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) (v : Fin n → K) (i : Fin n) :
    satakeFrobEndo α v i = α i * v i := by
  unfold satakeFrobEndo satakeDiagMatrix
  simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- Any two diagonal Satake--Hecke operators `satakeFrobEndo α` and `satakeFrobEndo β` commute. -/
theorem commute_satakeFrobEndo {K : Type*} [CommRing K] {n : ℕ} (α β : Fin n → K) :
    Commute (satakeFrobEndo α) (satakeFrobEndo β) := by
  change satakeFrobEndo α ∘ₗ satakeFrobEndo β = satakeFrobEndo β ∘ₗ satakeFrobEndo α
  apply LinearMap.ext
  intro v
  funext i
  simp only [LinearMap.coe_comp, Function.comp_apply, satakeFrobEndo_apply]
  ring

/-- Iterating `satakeFrobEndo α` to the $j$-th power produces `satakeFrobEndo (fun i ↦ α i ^ j)`. -/
theorem satakeFrobEndo_pow {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (j : ℕ) :
    satakeFrobEndo α ^ j = satakeFrobEndo (fun i ↦ (α i) ^ j) := by
  induction j with
  | zero =>
    apply LinearMap.ext
    intro v
    funext i
    simp [Module.End.one_eq_id]
  | succ d ih =>
    rw [pow_succ, ih]
    apply LinearMap.ext
    intro v
    funext i
    change satakeFrobEndo (fun m ↦ (α m) ^ d) (satakeFrobEndo α v) i =
      satakeFrobEndo (fun m ↦ (α m) ^ (d + 1)) v i
    simp only [satakeFrobEndo_apply, pow_succ]
    ring

/-- Unramified Satake power-sum $\sum_{i < n} \alpha_i^j \in K$ of degree $j \in \mathbb{N}$. -/
def satakePowerSum {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (j : ℕ) : K :=
  ∑ i : Fin n, (α i) ^ j

/-- At exponent $j = 0$, the Satake power-sum $\sum_{i < n} \alpha_i^0$ equals $(n : K)$. -/
@[scoped simp] theorem satakePowerSum_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    satakePowerSum α 0 = (n : K) := by
  unfold satakePowerSum
  simp

/-- At exponent $j = 1$, `satakePowerSum α 1` equals the sum of Satake eigenvalues
$\sum_{i < n} \alpha_i$. -/
@[scoped simp] theorem satakePowerSum_one {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    satakePowerSum α 1 = ∑ i : Fin n, α i := by
  unfold satakePowerSum
  simp

/-- Fundamental trace identity: `LinearMap.trace` of `(satakeFrobEndo α) ^ j` on $K^n$ equals
`satakePowerSum α j`. -/
theorem trace_satakeFrobEndo_pow {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) (j : ℕ) :
    LinearMap.trace K (Fin n → K) (satakeFrobEndo α ^ j) = satakePowerSum α j := by
  rw [satakeFrobEndo_pow]
  unfold satakeFrobEndo satakeDiagMatrix satakePowerSum
  rw [Matrix.trace_toLin'_eq, Matrix.trace_diagonal]

/-- Joint `frobHeckeTrace` of `satakeFrobEndo α` and diagonal Hecke operator `satakeFrobEndo β`
equals $\sum_{i < n} \alpha_i^j \beta_i$. -/
theorem frobHeckeTrace_satake {K : Type*} [CommRing K] {n : ℕ}
    (α β : Fin n → K) (j : ℕ) :
    frobHeckeTrace (satakeFrobEndo α) (satakeFrobEndo β) j = ∑ i : Fin n, (α i) ^ j * β i := by
  unfold frobHeckeTrace frobHeckeEndo
  rw [satakeFrobEndo_pow]
  have hcomp : satakeFrobEndo (fun i ↦ (α i) ^ j) ∘ₗ satakeFrobEndo β =
      satakeFrobEndo (fun i ↦ (α i) ^ j * β i) := by
    apply LinearMap.ext
    intro v
    funext i
    simp only [LinearMap.coe_comp, Function.comp_apply, satakeFrobEndo_apply]
    ring
  rw [hcomp]
  unfold satakeFrobEndo satakeDiagMatrix
  rw [Matrix.trace_toLin'_eq, Matrix.trace_diagonal]

/-- Non-scalarity of `satakeFrobEndo α`: whenever two eigenvalues $\alpha_{i_1} \neq \alpha_{i_2}$
are distinct, `satakeFrobEndo α` is not a scalar multiple of the identity map. -/
theorem satakeFrobEndo_ne_smul_id {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) {i₁ i₂ : Fin n} (hne : α i₁ ≠ α i₂) (c : K) :
    satakeFrobEndo α ≠ c • LinearMap.id := by
  intro hscal
  have h₁ := congrFun (LinearMap.congr_fun hscal (fun _ : Fin n ↦ (1 : K))) i₁
  have h₂ := congrFun (LinearMap.congr_fun hscal (fun _ : Fin n ↦ (1 : K))) i₂
  simp only [satakeFrobEndo_apply, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq, Pi.smul_apply, smul_eq_mul, mul_one] at h₁ h₂
  exact hne (h₁.trans h₂.symm)

/-- Reciprocal Satake characteristic polynomial $\prod_{i < n} (1 - \alpha_i X) \in K[X]$
governing the local unramified Euler factor at $p$. -/
noncomputable def satakeEulerPoly {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) : K[X] :=
  ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)

/-- Evaluating `satakeEulerPoly α` at any $x \in K$ yields $\prod_{i < n} (1 - \alpha_i x)$. -/
theorem eval_satakeEulerPoly {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (x : K) :
    (satakeEulerPoly α).eval x = ∏ i : Fin n, (1 - α i * x) := by
  unfold satakeEulerPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- At $x = 0$, the reciprocal Satake characteristic polynomial evaluates to $1 \in K$. -/
@[scoped simp] theorem eval_zero_satakeEulerPoly {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) : (satakeEulerPoly α).eval 0 = 1 := by
  rw [eval_satakeEulerPoly]
  simp

/-- Identification of `satakeEulerPoly α` with the reversed characteristic polynomial
`(satakeDiagMatrix α).charpolyRev`. -/
theorem charpolyRev_satakeMatrix {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    (satakeDiagMatrix α).charpolyRev = satakeEulerPoly α := by
  unfold Matrix.charpolyRev satakeDiagMatrix satakeEulerPoly
  have hmat : (1 : Matrix (Fin n) (Fin n) K[X]) -
        (Polynomial.X : K[X]) • (Matrix.diagonal α).map Polynomial.C =
      Matrix.diagonal (fun i : Fin n ↦ 1 - Polynomial.C (α i) * Polynomial.X) := by
    ext i k
    by_cases hik : i = k
    · subst hik
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.map_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [mul_comm]
    · simp [Matrix.one_apply_ne hik, Matrix.diagonal_apply_ne _ hik]
  rw [hmat, Matrix.det_diagonal]

/-- Linear coefficient of the $j$-th Adams reciprocal Euler polynomial equals the negated
Satake power-sum trace $-\sum_{i < n} \alpha_i^j$. -/
theorem coeff_one_satakeEulerPoly {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (j : ℕ) :
    (satakeEulerPoly (fun i ↦ (α i) ^ j)).coeff 1 = -satakePowerSum α j ∧
      (satakeEulerPoly (fun i ↦ (α i) ^ j)).coeff 1 =
        -LinearMap.trace K (Fin n → K) (satakeFrobEndo α ^ j) := by
  rw [← charpolyRev_satakeMatrix, Matrix.coeff_charpolyRev_eq_neg_trace,
    trace_satakeFrobEndo_pow]
  unfold satakeDiagMatrix satakePowerSum
  rw [Matrix.trace_diagonal]
  exact ⟨rfl, rfl⟩

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSatakeTraceBase

end
