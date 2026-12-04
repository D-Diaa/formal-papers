/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GreenbergControl.PontryaginDualBase
public import PaperLib.NumberTheory.Iwasawa.Nakayama
public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import TauCeti.RingTheory.Polynomial.Distinguished
public import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
public import TauCeti.RingTheory.QuotSMulTop

/-!
# Discrete Iwasawa Tower Modules, Compact Nakayama, and Greenberg–Mazur $\Lambda$-Torsion

Building on `PontryaginDualBase`, this module develops the $\Lambda = \mathbb{Z}_p\llbracket X
\rrbracket$-module theory of discrete $p$-primary Iwasawa tower modules and their Pontryagin duals
$X_\infty = \mathrm{Hom}_{\mathbb{Z}_p}(M, \mathbb{Q}_p / \mathbb{Z}_p)$:

1. **Discrete Iwasawa tower modules and local nilpotency of $T = \gamma - 1$**:
   `DiscreteIwasawaTowerModule` packages a $p$-primary torsion $\mathbb{Z}_p$-module $M$ with an
   automorphism $\gamma$ whose $p$-power iterates fix every element; continuous discrete
   `Multiplicative ℤ_[p]`-actions satisfy this via `existsUnique_stabilizer_eq_padicIntClosedLevel`
   and `ofContinuousAction`. Whenever $p^a m = 0$ and $\gamma^{p^b}(m) = m$,
   $T^{a p^b}(m) = 0$ (`exists_pow_gamma_sub_id_eq_zero`), with converse `ofLocallyNilpotent`.
2. **Canonical $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$-module structure on $M$**:
   Local nilpotency evaluates formal power series on $M$ (`instModulePowerSeriesDiscrete`,
   `powerSeries_smul_eq_sum_of_pow_eq_zero`, `X_smul_discrete`,
   `one_add_X_pow_sub_one_smul_discrete`), inducing the contragredient $\Lambda$-action on
   `PadicPontryaginDual p M` from `PontryaginDualBase`.
3. **Coinvariant–invariant duality, compact Nakayama, and Greenberg–Mazur $\Lambda$-torsion**:
   For $\omega_n(X) = (1 + X)^{p^n} - 1$ (`omegaPoly`), $X_\infty / \omega_n X_\infty \simeq_\Lambda
   (M^{\Gamma_n})^\vee$ (`quotSMulTopOmegaDualEquiv`, `quotSMulTopXDualEquiv`). Lifting finite
   coinvariants proves compact Nakayama (`module_finite_dual_of_finite_invariants`), and
   `Iwasawa.isTorsion_of_isTorsion_quotSMulTop_X` yields Greenberg–Mazur $\Lambda$-torsion
   (`isTorsion_and_finite_dual_of_finite_base_selmer`).
4. **Concrete witnesses and infinite-invariants non-torsion counterexample**:
   Instantiates `PruferCyclotomicTower` ($\mu = 0, \lambda = 1$), `TrivialFiniteTower`, and
   `BackwardShiftPrufer`, proving `exists_infinite_invariants_non_torsion_dual`
   ($M^\Gamma \simeq \mathbb{Q}_p / \mathbb{Z}_p$ infinite, $X_\infty \simeq_\Lambda \Lambda$).

All results rely exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* R. Greenberg (1989), *Iwasawa theory for $p$-adic representations*, Adv. Stud. Pure Math. 17.
* R. Greenberg (1999), *Iwasawa theory for elliptic curves*, LNM 1716, Springer, 51–144.
* B. Mazur (1972), *Rational points of abelian varieties with values in towers of number fields*,
  Invent. Math. 18, 183–266.
-/

public section

open Iwasawa IsLocalRing PowerSeries
open scoped Pointwise Polynomial PowerSeries

namespace PaperLib.Iwasawa.PontryaginIwasawa

/-! ### 1. Discrete Iwasawa Tower Modules and Local Nilpotency of $T = \gamma - 1$ -/

section DiscreteTowerAndLocalNilpotency

private lemma end_pow_succ_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (k : ℕ) (x : M) : (f ^ (k + 1)) x = f ((f ^ k) x) :=
  DFunLike.congr_fun (pow_succ' f k) x

private lemma equiv_pow_succ_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] M) (k : ℕ) (x : M) : (e ^ (k + 1)) x = e ((e ^ k) x) :=
  DFunLike.congr_fun (pow_succ' e k) x

/-- A **discrete $p$-primary Iwasawa tower module** over $\mathbb{Z}_p$ is a $\mathbb{Z}_p$-module
$M$ equipped with a $\mathbb{Z}_p$-linear automorphism $\gamma$ such that every element of $M$ is
annihilated by a power of $p$ and fixed by $\gamma^{p^b}$ for some level $b \in \mathbb{N}$. -/
class DiscreteIwasawaTowerModule (p : ℕ) [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p] M] where
  /-- Distinguished $\mathbb{Z}_p$-linear automorphism $\gamma : M \simeq_{\mathbb{Z}_p} M$. -/
  gamma : M ≃ₗ[ℤ_[p]] M
  /-- $p$-primary torsion condition: every $m \in M$ is killed by $p^a$ for some $a$. -/
  exists_pow_p_smul_eq_zero : ∀ m : M, ∃ a : ℕ, ((p : ℤ_[p]) ^ a) • m = 0
  /-- Discrete/smooth tower condition: every $m \in M$ is fixed by $\gamma^{p^b}$ for some $b$. -/
  exists_gamma_pow_eq_self : ∀ m : M, ∃ b : ℕ, (gamma ^ (p ^ b)) m = m

/-- The Iwasawa shift endomorphism $T = \gamma - 1 : M \to_{\mathbb{Z}_p} M$. -/
@[expose]
noncomputable def shiftOp (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]
    [DiscreteIwasawaTowerModule p M] : M →ₗ[ℤ_[p]] M :=
  (DiscreteIwasawaTowerModule.gamma (p := p)).toLinearMap - LinearMap.id

@[simp] theorem shiftOp_apply (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [DiscreteIwasawaTowerModule p M] (m : M) :
    shiftOp p M m = DiscreteIwasawaTowerModule.gamma (p := p) m - m := rfl

/-- **Open stabilizer classification for discrete continuous `Multiplicative ℤ_[p]`-actions.** For
any discrete topological space $M$ with a continuous action of `Multiplicative ℤ_[p]`, the
stabilizer of any $m \in M$ coincides with `padicIntClosedLevel p b` ($p^b \mathbb{Z}_p$) for a
unique level $b \in \mathbb{N}$. -/
theorem existsUnique_stabilizer_eq_padicIntClosedLevel (p : ℕ) [Fact p.Prime] {M : Type*}
    [TopologicalSpace M] [DiscreteTopology M] [MulAction (Multiplicative ℤ_[p]) M]
    [ContinuousSMul (Multiplicative ℤ_[p]) M] (m : M) :
    ∃! b : ℕ, MulAction.stabilizer (Multiplicative ℤ_[p]) m =
      (padicIntClosedLevel p b).toSubgroup := by
  let U : OpenSubgroup (Multiplicative ℤ_[p]) :=
    { MulAction.stabilizer (Multiplicative ℤ_[p]) m with
      isOpen' := (isOpen_discrete ({m} : Set M)).preimage (continuous_id.smul continuous_const) }
  let H : ClosedSubgroup (Multiplicative ℤ_[p]) := ⟨U.toSubgroup, U.isClosed⟩
  rcases closedSubgroup_padicInt_eq_bot_or_existsUnique p H with hbot | ⟨b, hb, huniq⟩
  · exfalso
    have hopen : IsOpen (Multiplicative.ofAdd ⁻¹' (U : Set (Multiplicative ℤ_[p]))) :=
      U.isOpen.preimage continuous_ofAdd
    have h0 : (0 : ℤ_[p]) ∈ Multiplicative.ofAdd ⁻¹' (U : Set (Multiplicative ℤ_[p])) := U.one_mem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    have hmem_ball : ((p : ℤ_[p]) ^ k) ∈ Metric.ball (0 : ℤ_[p]) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖(p : ℤ_[p]) ^ k‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
        (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr (Ideal.mem_span_singleton_self _)
      exact lt_of_le_of_lt hle hk
    have hmemH : Multiplicative.ofAdd ((p : ℤ_[p]) ^ k) ∈ H := hball hmem_ball
    rw [hbot, ClosedSubgroup.mem_bot] at hmemH
    have hp0 : ((p : ℤ_[p]) ^ k) = 0 := congrArg Multiplicative.toAdd hmemH
    exact pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp0
  · refine ⟨b, congrArg ClosedSubgroup.toSubgroup hb, fun c hc ↦ huniq c ?_⟩
    exact ClosedSubgroup.toSubgroup_injective hc

/-- Every discrete $p$-primary torsion $\mathbb{Z}_p$-module $M$ carrying a commuting continuous
action of `Multiplicative ℤ_[p]` canonically forms a `DiscreteIwasawaTowerModule` with
$\gamma = \mathrm{ofAdd}(1)$. -/
@[instance_reducible, expose]
noncomputable def DiscreteIwasawaTowerModule.ofContinuousAction (p : ℕ) [Fact p.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (Multiplicative ℤ_[p]) M] [SMulCommClass (Multiplicative ℤ_[p]) ℤ_[p] M]
    [ContinuousSMul (Multiplicative ℤ_[p]) M]
    (htors : ∀ m : M, ∃ a : ℕ, ((p : ℤ_[p]) ^ a) • m = 0) :
    DiscreteIwasawaTowerModule p M where
  gamma := DistribMulAction.toLinearEquiv ℤ_[p] M (Multiplicative.ofAdd (1 : ℤ_[p]))
  exists_pow_p_smul_eq_zero := htors
  exists_gamma_pow_eq_self m := by
    obtain ⟨b, hb, _⟩ := existsUnique_stabilizer_eq_padicIntClosedLevel p m
    refine ⟨b, ?_⟩
    have hiter : ∀ k : ℕ,
        ((DistribMulAction.toLinearEquiv ℤ_[p] M (Multiplicative.ofAdd (1 : ℤ_[p]))) ^ k) m =
          ((Multiplicative.ofAdd (1 : ℤ_[p])) ^ k) • m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [equiv_pow_succ_apply, ih, pow_succ', mul_smul]
        rfl
    rw [hiter (p ^ b)]
    have hmem : (Multiplicative.ofAdd (1 : ℤ_[p])) ^ (p ^ b) ∈
        MulAction.stabilizer (Multiplicative ℤ_[p]) m := by
      rw [hb]
      change (Multiplicative.ofAdd (1 : ℤ_[p])) ^ (p ^ b) ∈ padicIntClosedLevel p b
      rw [mem_padicIntClosedLevel_iff, toAdd_pow, toAdd_ofAdd, nsmul_one, Nat.cast_pow]
    exact hmem

/-- **Local Nilpotency Theorem (quantitative form).** Let $M$ be a $\mathbb{Z}_p$-module and
$\gamma : M \to_{\mathbb{Z}_p} M$ a $\mathbb{Z}_p$-linear endomorphism. If $p^a \cdot m = 0$ and
$\gamma^{p^b}(m) = m$, then $(\gamma - 1)^{a \cdot p^b}(m) = 0$. -/
theorem exists_pow_gamma_sub_id_eq_zero (p : ℕ) [hp : Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] (γ : M →ₗ[ℤ_[p]] M) {m : M} {a b : ℕ}
    (ha : ((p : ℤ_[p]) ^ a) • m = 0) (hb : (γ ^ (p ^ b)) m = m) :
    (((γ - LinearMap.id : M →ₗ[ℤ_[p]] M) ^ (a * p ^ b)) m) = 0 := by
  let T : M →ₗ[ℤ_[p]] M := γ - LinearMap.id
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (Polynomial.X : ℤ_[p][X]) 1 b
  have hpoly : ((Polynomial.X + 1 : ℤ_[p][X]) ^ (p ^ b) - 1) =
      Polynomial.X ^ (p ^ b) + (p : ℤ_[p]) • (Polynomial.X * r) := by
    rw [hr, one_pow, mul_one, Algebra.smul_def, Polynomial.algebraMap_eq]
    simp only [Polynomial.C_eq_natCast]
    ring
  let R : M →ₗ[ℤ_[p]] M := Polynomial.aeval T (Polynomial.X * r)
  have haeval_gamma : Polynomial.aeval T (Polynomial.X + 1 : ℤ_[p][X]) = γ := by
    rw [map_add, Polynomial.aeval_X, map_one]
    change (γ - LinearMap.id) + LinearMap.id = γ
    exact sub_add_cancel γ LinearMap.id
  have hstep : ∀ x : M, (γ ^ (p ^ b)) x = x → (T ^ (p ^ b)) x = -((p : ℤ_[p]) • R x) := by
    intro x hx
    have hev := DFunLike.congr_fun
      (congrArg (fun P : ℤ_[p][X] ↦ (Polynomial.aeval T P : M →ₗ[ℤ_[p]] M)) hpoly) x
    change ((Polynomial.aeval T ((Polynomial.X + 1) ^ (p ^ b) - 1)) : M →ₗ[ℤ_[p]] M) x =
      ((Polynomial.aeval T (Polynomial.X ^ (p ^ b) + (p : ℤ_[p]) • (Polynomial.X * r))) :
        M →ₗ[ℤ_[p]] M) x at hev
    rw [map_sub, map_pow, haeval_gamma, map_one, map_add, map_pow, Polynomial.aeval_X,
      map_smul] at hev
    change (γ ^ (p ^ b)) x - x = (T ^ (p ^ b)) x + (p : ℤ_[p]) • R x at hev
    rw [hx, sub_self] at hev
    exact eq_neg_of_add_eq_zero_left hev.symm
  have hcomm : γ ^ (p ^ b) * T ^ (p ^ b) = T ^ (p ^ b) * γ ^ (p ^ b) := by
    have hc : Polynomial.aeval T ((Polynomial.X + 1 : ℤ_[p][X]) ^ (p ^ b) *
        Polynomial.X ^ (p ^ b)) =
        Polynomial.aeval T (Polynomial.X ^ (p ^ b) * (Polynomial.X + 1 : ℤ_[p][X]) ^ (p ^ b)) :=
      congrArg (Polynomial.aeval T) (mul_comm _ _)
    rw [map_mul, map_mul, map_pow, map_pow, haeval_gamma, Polynomial.aeval_X] at hc
    exact hc
  change (T ^ (a * p ^ b)) m = 0
  induction a generalizing m with
  | zero =>
    rw [pow_zero, one_smul] at ha
    rw [zero_mul, pow_zero, ha]
    rfl
  | succ a ih =>
    let m' : M := (T ^ (p ^ b)) m
    have hm'_p : ((p : ℤ_[p]) ^ a) • m' = 0 := by
      change ((p : ℤ_[p]) ^ a) • (T ^ (p ^ b)) m = 0
      rw [hstep m hb, smul_neg, smul_smul, ← pow_succ, ← map_smul, ha, map_zero, neg_zero]
    have hm'_fix : (γ ^ (p ^ b)) m' = m' := by
      have hmul_eq : (γ ^ (p ^ b)) ((T ^ (p ^ b)) m) = (T ^ (p ^ b)) ((γ ^ (p ^ b)) m) :=
        DFunLike.congr_fun hcomm m
      change (γ ^ (p ^ b)) ((T ^ (p ^ b)) m) = m'
      rw [hmul_eq, hb]
    have hih := ih hm'_p hm'_fix
    rw [Nat.succ_mul, pow_add]
    exact hih

/-- Every element of a `DiscreteIwasawaTowerModule` is annihilated by a power of
$T = \gamma - 1$. -/
theorem exists_pow_shiftOp_eq_zero (p : ℕ) [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [DiscreteIwasawaTowerModule p M] (m : M) :
    ∃ N : ℕ, ((shiftOp p M) ^ N) m = 0 := by
  obtain ⟨a, ha⟩ := DiscreteIwasawaTowerModule.exists_pow_p_smul_eq_zero (p := p) m
  obtain ⟨b, hb⟩ := DiscreteIwasawaTowerModule.exists_gamma_pow_eq_self (p := p) m
  have hb' :
      ((DiscreteIwasawaTowerModule.gamma (p := p) (M := M)).toLinearMap ^ (p ^ b)) m = m := by
    have hpow : ∀ k : ℕ,
        ((DiscreteIwasawaTowerModule.gamma (p := p) (M := M)).toLinearMap ^ k) =
          ((DiscreteIwasawaTowerModule.gamma (p := p) (M := M)) ^ k).toLinearMap := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        ext x
        rw [end_pow_succ_apply, ih]
        simp only [LinearEquiv.coe_toLinearMap, equiv_pow_succ_apply]
    rw [hpow]
    exact hb
  exact ⟨a * p ^ b, exists_pow_gamma_sub_id_eq_zero p
    (DiscreteIwasawaTowerModule.gamma (p := p) (M := M)).toLinearMap ha hb'⟩

/-- Polynomial congruence helper for `ofLocallyNilpotent`: for all $d, k \in \mathbb{N}$,
$(1 + X)^{p^{d + k}} - 1 \in (X^{p^d}, p^{k + 1}) \trianglelefteq \mathbb{Z}_p[X]$. -/
theorem one_add_X_pow_prime_pow_decomp (p : ℕ) [hp : Fact p.Prime] (d k : ℕ) :
    ∃ A B : ℤ_[p][X], ((1 + Polynomial.X : ℤ_[p][X]) ^ (p ^ (d + k)) - 1) =
      Polynomial.X ^ (p ^ d) * A + (p : ℤ_[p]) ^ (k + 1) • B := by
  induction k with
  | zero =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (Polynomial.X : ℤ_[p][X]) 1 d
    refine ⟨1, Polynomial.X * r, ?_⟩
    rw [Nat.add_zero, pow_one, mul_one, add_comm (1 : ℤ_[p][X]) Polynomial.X, hr, one_pow,
      mul_one, Algebra.smul_def, Polynomial.algebraMap_eq]
    simp only [Polynomial.C_eq_natCast]
    ring
  | succ k ih =>
    obtain ⟨A, B, hAB⟩ := ih
    let Y : ℤ_[p][X] := (1 + Polynomial.X) ^ (p ^ (d + k)) - 1
    have hY_pow : (1 + Polynomial.X : ℤ_[p][X]) ^ (p ^ (d + (k + 1))) - 1 =
        (Y + 1) ^ p - 1 := by
      have hexp : p ^ (d + (k + 1)) = p ^ (d + k) * p := by rw [← add_assoc, pow_succ]
      have hY1 : Y + 1 = (1 + Polynomial.X) ^ (p ^ (d + k)) := sub_add_cancel _ 1
      rw [hexp, pow_mul, hY1]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out Y 1 1
    simp only [pow_one, one_pow, mul_one] at hr
    let u : ℤ_[p][X] := Polynomial.X ^ (p ^ d) * A
    let v : ℤ_[p][X] := Polynomial.C ((p : ℤ_[p]) ^ (k + 1)) * B
    have hY_uv : Y = u + v := by
      change (1 + Polynomial.X) ^ (p ^ (d + k)) - 1 =
        Polynomial.X ^ (p ^ d) * A + Polynomial.C ((p : ℤ_[p]) ^ (k + 1)) * B
      rw [hAB, Algebra.smul_def, Polynomial.algebraMap_eq]
    obtain ⟨C, hC⟩ : u ∣ (u + v) ^ p - v ^ p := by
      have hdvd := sub_dvd_pow_sub_pow (u + v) v p
      rwa [add_sub_cancel_right] at hdvd
    have hv_pow : v ^ p = Polynomial.C ((p : ℤ_[p]) ^ (k + 2)) *
        (Polynomial.C ((p : ℤ_[p]) ^ ((k + 1) * p - (k + 2))) * B ^ p) := by
      have hle : k + 2 ≤ (k + 1) * p := by
        have hp2 : 2 ≤ p := hp.out.two_le
        calc k + 2 ≤ (k + 1) * 2 := by omega
          _ ≤ (k + 1) * p := Nat.mul_le_mul_left (k + 1) hp2
      rw [mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul, ← pow_add,
        Nat.add_sub_of_le hle]
    refine ⟨A * C + (p : ℤ_[p]) • (A * r), B * r +
      Polynomial.C ((p : ℤ_[p]) ^ ((k + 1) * p - (k + 2))) * B ^ p, ?_⟩
    rw [hY_pow, hr, hY_uv]
    have hC' : (u + v) ^ p = v ^ p + Polynomial.X ^ (p ^ d) * (A * C) := by
      calc (u + v) ^ p = ((u + v) ^ p - v ^ p) + v ^ p := (sub_add_cancel _ _).symm
        _ = u * C + v ^ p := by rw [hC]
        _ = v ^ p + Polynomial.X ^ (p ^ d) * (A * C) := by
            change Polynomial.X ^ (p ^ d) * A * C + v ^ p = _
            ring
    rw [hC', hv_pow]
    simp only [u, v, Algebra.smul_def, Polynomial.algebraMap_eq, map_pow, Polynomial.C_eq_natCast]
    ring

/-- **Converse of Local Nilpotency.** Any $p$-primary torsion $\mathbb{Z}_p$-module $M$ equipped
with a locally nilpotent $\mathbb{Z}_p$-linear endomorphism $T : M \to M$ admits a canonical
`DiscreteIwasawaTowerModule` structure with $\gamma = 1 + T$ and `shiftOp = T`. -/
@[instance_reducible, expose]
noncomputable def DiscreteIwasawaTowerModule.ofLocallyNilpotent (p : ℕ) [hp : Fact p.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] (T : M →ₗ[ℤ_[p]] M)
    (htors : ∀ m : M, ∃ a : ℕ, ((p : ℤ_[p]) ^ a) • m = 0)
    (hnil : ∀ m : M, ∃ N : ℕ, (T ^ N) m = 0) :
    DiscreteIwasawaTowerModule p M := by
  let g : M →ₗ[ℤ_[p]] M := LinearMap.id + T
  have htel : ∀ (N : ℕ) (x : M),
      g (∑ j ∈ Finset.range N, (-1 : ℤ_[p]) ^ j • ((T ^ j) x)) =
        x - (-1 : ℤ_[p]) ^ N • ((T ^ N) x) := by
    intro N x
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, map_add, ih, map_smul]
      have hstepN : ((T ^ (N + 1)) x) = T ((T ^ N) x) := DFunLike.congr_fun (pow_succ' T N) x
      change (x - (-1 : ℤ_[p]) ^ N • ((T ^ N) x)) +
        (-1 : ℤ_[p]) ^ N • ((T ^ N) x + T ((T ^ N) x)) =
        x - (-1 : ℤ_[p]) ^ (N + 1) • ((T ^ (N + 1)) x)
      rw [smul_add, pow_succ (-1 : ℤ_[p]), mul_neg_one, neg_smul, hstepN]
      abel
  have hcomm_g : ∀ (j : ℕ) (x : M), (T ^ j) (g x) = g ((T ^ j) x) := by
    intro j x
    have hmul : (T ^ j) * g = g * (T ^ j) := by
      change (T ^ j) * (1 + T) = (1 + T) * (T ^ j)
      rw [mul_add, mul_one, add_mul, one_mul, ← pow_succ, ← pow_succ']
    exact DFunLike.congr_fun hmul x
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨N, hN⟩ := hnil x
    have hsum : ∑ j ∈ Finset.range N, (-1 : ℤ_[p]) ^ j • ((T ^ j) (g x)) =
        g (∑ j ∈ Finset.range N, (-1 : ℤ_[p]) ^ j • ((T ^ j) x)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hcomm_g]
    rw [hx] at hsum
    simp only [map_zero, smul_zero, Finset.sum_const_zero] at hsum
    rw [htel N x, hN, smul_zero, sub_zero] at hsum
    exact hsum.symm
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨N, hN⟩ := hnil y
    refine ⟨∑ j ∈ Finset.range N, (-1 : ℤ_[p]) ^ j • ((T ^ j) y), ?_⟩
    rw [htel N y, hN, smul_zero, sub_zero]
  let γ : M ≃ₗ[ℤ_[p]] M := LinearEquiv.ofBijective g ⟨hinj, hsurj⟩
  refine
    { gamma := γ
      exists_pow_p_smul_eq_zero := htors
      exists_gamma_pow_eq_self := fun m ↦ ?_ }
  obtain ⟨a, ha⟩ := htors m
  obtain ⟨N, hN⟩ := hnil m
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rw [pow_zero, one_smul] at ha
    exact ⟨0, by rw [ha, map_zero]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ha_pos.ne'
    obtain ⟨A, B, hAB⟩ := one_add_X_pow_prime_pow_decomp p N k
    refine ⟨N + k, ?_⟩
    have hTpN : (T ^ (p ^ N)) m = 0 := by
      have hle : N ≤ p ^ N := le_of_lt (Nat.lt_pow_self hp.out.one_lt)
      obtain ⟨d, hd⟩ : ∃ d, p ^ N = d + N := ⟨p ^ N - N, (Nat.sub_add_cancel hle).symm⟩
      rw [hd, pow_add]
      exact (LinearMap.map_zero (T ^ d)) ▸ congrArg (T ^ d) hN
    have hγ_pow : ∀ (r : ℕ) (z : M), (γ ^ r) z =
        ((Polynomial.aeval T ((1 + Polynomial.X : ℤ_[p][X]) ^ r)) : M →ₗ[ℤ_[p]] M) z := by
      intro r
      induction r with
      | zero =>
        intro z
        rw [pow_zero, pow_zero, map_one]
        rfl
      | succ r ihr =>
        intro z
        have hstepγ : (γ ^ (r + 1)) z = γ ((γ ^ r) z) := DFunLike.congr_fun (pow_succ' γ r) z
        rw [hstepγ, ihr, pow_succ', map_mul, map_add, map_one, Polynomial.aeval_X]
        rfl
    have hAB' : ((1 + Polynomial.X : ℤ_[p][X]) ^ (p ^ (N + k)) - 1) =
        A * Polynomial.X ^ (p ^ N) + (p : ℤ_[p]) ^ (k + 1) • B := by
      rw [hAB, mul_comm (Polynomial.X ^ (p ^ N)) A]
    have hev := DFunLike.congr_fun
      (congrArg (fun P : ℤ_[p][X] ↦ (Polynomial.aeval T P : M →ₗ[ℤ_[p]] M)) hAB') m
    change ((Polynomial.aeval T ((1 + Polynomial.X : ℤ_[p][X]) ^ (p ^ (N + k)) - 1)) :
      M →ₗ[ℤ_[p]] M) m =
      ((Polynomial.aeval T (A * Polynomial.X ^ (p ^ N) + (p : ℤ_[p]) ^ (k + 1) • B)) :
        M →ₗ[ℤ_[p]] M) m at hev
    rw [map_sub, map_one, map_add, map_mul, map_pow (Polynomial.aeval T) Polynomial.X,
      Polynomial.aeval_X, map_smul] at hev
    have hev' : (γ ^ (p ^ (N + k))) m - m =
        (Polynomial.aeval T A) ((T ^ (p ^ N)) m) +
          (Polynomial.aeval T B) (((p : ℤ_[p]) ^ (k + 1)) • m) := by
      rw [hγ_pow (p ^ (N + k)) m]
      simpa [LinearMap.map_smul] using hev
    rw [hTpN, ha, map_zero, map_zero, add_zero] at hev'
    exact sub_eq_zero.mp hev'

@[simp] theorem ofLocallyNilpotent_shiftOp (p : ℕ) [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] (T : M →ₗ[ℤ_[p]] M)
    (htors : ∀ m : M, ∃ a : ℕ, ((p : ℤ_[p]) ^ a) • m = 0)
    (hnil : ∀ m : M, ∃ N : ℕ, (T ^ N) m = 0) :
    @shiftOp p _ M _ _ (DiscreteIwasawaTowerModule.ofLocallyNilpotent p M T htors hnil) = T := by
  let _ := DiscreteIwasawaTowerModule.ofLocallyNilpotent p M T htors hnil
  ext m
  change (m + T m) - m = T m
  exact add_sub_cancel_left m (T m)

end DiscreteTowerAndLocalNilpotency

/-! ### 2. Canonical $\Lambda$-Module Structure on $M$ and $X_\infty = M^\vee$ -/

section LambdaModuleStructure

section DiscreteModule

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  [DiscreteIwasawaTowerModule p M]

/-- Truncated formal power-series evaluation $\sum_{j < N} f_j T^j(m)$ on a
`DiscreteIwasawaTowerModule`. -/
@[expose] noncomputable def powerSeriesActTrunc (f : ℤ_[p]⟦X⟧) (m : M) (N : ℕ) : M :=
  ∑ j ∈ Finset.range N, PowerSeries.coeff j f • (((shiftOp p M) ^ j) m)

theorem shiftOp_pow_eq_zero_of_le {m : M} {N₀ j : ℕ}
    (hN₀ : ((shiftOp p M) ^ N₀) m = 0) (hle : N₀ ≤ j) :
    ((shiftOp p M) ^ j) m = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + N₀ := ⟨j - N₀, (Nat.sub_add_cancel hle).symm⟩
  rw [pow_add]
  change ((shiftOp p M) ^ d) (((shiftOp p M) ^ N₀) m) = 0
  rw [hN₀, map_zero]

theorem powerSeriesActTrunc_eq_of_le (f : ℤ_[p]⟦X⟧) {m : M} {N₀ N : ℕ}
    (hN₀ : ((shiftOp p M) ^ N₀) m = 0) (hle : N₀ ≤ N) :
    powerSeriesActTrunc f m N = powerSeriesActTrunc f m N₀ := by
  symm
  refine Finset.sum_subset (Finset.range_mono hle) fun j _ hnot ↦ ?_
  have hjle : N₀ ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)
  rw [shiftOp_pow_eq_zero_of_le hN₀ hjle, smul_zero]

theorem powerSeriesActTrunc_congr (f : ℤ_[p]⟦X⟧) {m : M} {N₁ N₂ : ℕ}
    (h₁ : ((shiftOp p M) ^ N₁) m = 0) (h₂ : ((shiftOp p M) ^ N₂) m = 0) :
    powerSeriesActTrunc f m N₁ = powerSeriesActTrunc f m N₂ := by
  rw [← powerSeriesActTrunc_eq_of_le f h₁ (le_max_left N₁ N₂),
    ← powerSeriesActTrunc_eq_of_le f h₂ (le_max_right N₁ N₂)]

/-- Canonical $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$-module structure on a
`DiscreteIwasawaTowerModule`, evaluating formal power series at the locally nilpotent operator
$T = \gamma - 1$. -/
noncomputable scoped instance instModulePowerSeriesDiscrete : Module (ℤ_[p]⟦X⟧) M where
  smul f m := powerSeriesActTrunc f m (Classical.choose (exists_pow_shiftOp_eq_zero p m))
  one_smul m := by
    let N₀ := Classical.choose (exists_pow_shiftOp_eq_zero p m)
    have hN₀ : ((shiftOp p M) ^ N₀) m = 0 := Classical.choose_spec (exists_pow_shiftOp_eq_zero p m)
    have hN₁ : ((shiftOp p M) ^ (N₀ + 1)) m = 0 :=
      shiftOp_pow_eq_zero_of_le hN₀ (Nat.le_succ N₀)
    change powerSeriesActTrunc 1 m N₀ = m
    rw [powerSeriesActTrunc_congr 1 hN₀ hN₁]
    unfold powerSeriesActTrunc
    rw [Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range N₀,
        PowerSeries.coeff (k + 1) (1 : ℤ_[p]⟦X⟧) • (((shiftOp p M) ^ (k + 1)) m) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [PowerSeries.coeff_one]
    rw [htail, zero_add, PowerSeries.coeff_zero_eq_constantCoeff, map_one, one_smul, pow_zero]
    rfl
  mul_smul f g m := by
    let N := Classical.choose (exists_pow_shiftOp_eq_zero p m)
    have hN : ((shiftOp p M) ^ N) m = 0 := Classical.choose_spec (exists_pow_shiftOp_eq_zero p m)
    let gm := powerSeriesActTrunc g m N
    have hcomm_pow : ∀ (a b : ℕ) (x : M),
        ((shiftOp p M) ^ a) (((shiftOp p M) ^ b) x) = ((shiftOp p M) ^ (a + b)) x := fun a b _ ↦ by
      rw [pow_add]
      rfl
    have hNgm : ((shiftOp p M) ^ N) gm = 0 := by
      unfold gm powerSeriesActTrunc
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, hcomm_pow, add_comm N j, ← hcomm_pow, hN, map_zero, smul_zero]
    change powerSeriesActTrunc (f * g) m N =
      powerSeriesActTrunc f gm (Classical.choose (exists_pow_shiftOp_eq_zero p gm))
    rw [powerSeriesActTrunc_congr f (Classical.choose_spec (exists_pow_shiftOp_eq_zero p gm)) hNgm]
    unfold gm powerSeriesActTrunc
    have hlhs : ∑ s ∈ Finset.range N, PowerSeries.coeff s (f * g) • (((shiftOp p M) ^ s) m) =
        ∑ x ∈ (Finset.range N).sigma Finset.antidiagonal,
          (PowerSeries.coeff x.2.1 f * PowerSeries.coeff x.2.2 g) •
            (((shiftOp p M) ^ (x.2.1 + x.2.2)) m) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [PowerSeries.coeff_mul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun ij hij ↦ by rw [Finset.mem_antidiagonal.mp hij]
    have hrhs : ∑ i ∈ Finset.range N, PowerSeries.coeff i f • (((shiftOp p M) ^ i)
          (∑ j ∈ Finset.range N, PowerSeries.coeff j g • (((shiftOp p M) ^ j) m))) =
        ∑ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij ↦ ij.1 + ij.2 < N),
          (PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g) •
            (((shiftOp p M) ^ (ij.1 + ij.2)) m) := by
      trans ∑ ij ∈ Finset.range N ×ˢ Finset.range N,
          (PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g) •
            (((shiftOp p M) ^ (ij.1 + ij.2)) m)
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_smul, hcomm_pow]
      · symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij_prod hnot ↦ ?_
        have hge : N ≤ ij.1 + ij.2 := Nat.le_of_not_lt fun hlt ↦
          hnot (Finset.mem_filter.mpr ⟨hij_prod, hlt⟩)
        rw [shiftOp_pow_eq_zero_of_le hN hge, smul_zero]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
      have hs : x.2.1 + x.2.2 < N := hx.2 ▸ hx.1
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨lt_of_le_of_lt (Nat.le_add_right _ _) hs,
        lt_of_le_of_lt (Nat.le_add_left _ _) hs⟩, hs⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
      have hs : x₁.1 = x₂.1 :=
        hx₁.2.symm.trans ((congrArg (fun pair : ℕ × ℕ ↦ pair.1 + pair.2) heq).trans hx₂.2)
      exact Sigma.ext hs (heq_of_eq heq)
    · intro ij hij
      rw [Finset.mem_filter] at hij
      exact ⟨⟨ij.1 + ij.2, ij⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hij.2,
        Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩
  smul_zero f := by
    have h0 : ((shiftOp p M) ^ 0) (0 : M) = 0 := rfl
    change powerSeriesActTrunc f (0 : M)
      (Classical.choose (exists_pow_shiftOp_eq_zero p (0 : M))) = 0
    rw [powerSeriesActTrunc_congr f
      (Classical.choose_spec (exists_pow_shiftOp_eq_zero p (0 : M))) h0]
    rfl
  smul_add f m₁ m₂ := by
    let N₁ := Classical.choose (exists_pow_shiftOp_eq_zero p m₁)
    let N₂ := Classical.choose (exists_pow_shiftOp_eq_zero p m₂)
    let N₁₂ := Classical.choose (exists_pow_shiftOp_eq_zero p (m₁ + m₂))
    let N := max (max N₁ N₂) N₁₂
    have h₁ : ((shiftOp p M) ^ N) m₁ = 0 :=
      shiftOp_pow_eq_zero_of_le (Classical.choose_spec (exists_pow_shiftOp_eq_zero p m₁))
        (le_trans (le_max_left N₁ N₂) (le_max_left _ _))
    have h₂ : ((shiftOp p M) ^ N) m₂ = 0 :=
      shiftOp_pow_eq_zero_of_le (Classical.choose_spec (exists_pow_shiftOp_eq_zero p m₂))
        (le_trans (le_max_right N₁ N₂) (le_max_left _ _))
    have h₁₂ : ((shiftOp p M) ^ N) (m₁ + m₂) = 0 := by rw [map_add, h₁, h₂, add_zero]
    change powerSeriesActTrunc f (m₁ + m₂) N₁₂ =
      powerSeriesActTrunc f m₁ N₁ + powerSeriesActTrunc f m₂ N₂
    rw [powerSeriesActTrunc_congr f
      (Classical.choose_spec (exists_pow_shiftOp_eq_zero p (m₁ + m₂))) h₁₂,
      powerSeriesActTrunc_congr f (Classical.choose_spec (exists_pow_shiftOp_eq_zero p m₁)) h₁,
      powerSeriesActTrunc_congr f (Classical.choose_spec (exists_pow_shiftOp_eq_zero p m₂)) h₂]
    unfold powerSeriesActTrunc
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, smul_add]
  add_smul f g m := by
    change powerSeriesActTrunc (f + g) m _ = powerSeriesActTrunc f m _ + powerSeriesActTrunc g m _
    unfold powerSeriesActTrunc
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, add_smul]
  zero_smul m := by
    change powerSeriesActTrunc 0 m _ = 0
    unfold powerSeriesActTrunc
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_zero, zero_smul]

/-- Universal truncation formula for the $\Lambda$-action on a `DiscreteIwasawaTowerModule`: for
any $N$ with $T^N m = 0$, $f \cdot m = \sum_{j = 0}^{N - 1} f_j T^j(m)$. -/
theorem powerSeries_smul_eq_sum_of_pow_eq_zero (f : ℤ_[p]⟦X⟧) {m : M} {N : ℕ}
    (hN : ((shiftOp p M) ^ N) m = 0) :
    f • m = ∑ j ∈ Finset.range N, PowerSeries.coeff j f • (((shiftOp p M) ^ j) m) := by
  change powerSeriesActTrunc f m (Classical.choose (exists_pow_shiftOp_eq_zero p m)) =
    powerSeriesActTrunc f m N
  exact powerSeriesActTrunc_congr f (Classical.choose_spec (exists_pow_shiftOp_eq_zero p m)) hN

/-- Constant power series `C c` act as the underlying $\mathbb{Z}_p$-scalar `c`. -/
@[scoped simp]
theorem C_smul_discrete (c : ℤ_[p]) (m : M) :
    (PowerSeries.C c : ℤ_[p]⟦X⟧) • m = c • m := by
  obtain ⟨N₀, hN₀⟩ := exists_pow_shiftOp_eq_zero p m
  have hN₁ : ((shiftOp p M) ^ (N₀ + 1)) m = 0 := shiftOp_pow_eq_zero_of_le hN₀ (Nat.le_succ N₀)
  rw [powerSeries_smul_eq_sum_of_pow_eq_zero (PowerSeries.C c) hN₁, Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range N₀,
      PowerSeries.coeff (k + 1) (PowerSeries.C c : ℤ_[p]⟦X⟧) •
        (((shiftOp p M) ^ (k + 1)) m) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp
  rw [htail, zero_add, PowerSeries.coeff_zero_C, pow_zero]
  rfl

/-- Scalar compatibility between $\mathbb{Z}_p$ and $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$
on a `DiscreteIwasawaTowerModule`. -/
scoped instance instIsScalarTowerPowerSeriesDiscrete : IsScalarTower ℤ_[p] (ℤ_[p]⟦X⟧) M where
  smul_assoc c f m := by
    have hcf : c • f = (PowerSeries.C c : ℤ_[p]⟦X⟧) * f := by
      rw [← algebraMap_smul (ℤ_[p]⟦X⟧) c f, PowerSeries.algebraMap_eq, smul_eq_mul]
    rw [hcf, mul_smul, C_smul_discrete]

/-- Coerced polynomials $P \in \mathbb{Z}_p[X] \subseteq \mathbb{Z}_p\llbracket X \rrbracket$ act
via `Polynomial.aeval (shiftOp p M) P`. -/
theorem coe_polynomial_smul (P : ℤ_[p][X]) (m : M) :
    (P : ℤ_[p]⟦X⟧) • m = (Polynomial.aeval (shiftOp p M) P) m := by
  obtain ⟨N₀, hN₀⟩ := exists_pow_shiftOp_eq_zero p m
  let N := max N₀ (P.natDegree + 1)
  have hN : ((shiftOp p M) ^ N) m = 0 := shiftOp_pow_eq_zero_of_le hN₀ (le_max_left _ _)
  rw [powerSeries_smul_eq_sum_of_pow_eq_zero (P : ℤ_[p]⟦X⟧) hN, Polynomial.aeval_eq_sum_range]
  have hsub : Finset.range (P.natDegree + 1) ⊆ Finset.range N :=
    Finset.range_mono (le_max_right _ _)
  rw [LinearMap.sum_apply]
  refine (Finset.sum_subset hsub fun j _ hnot ↦ ?_).symm.trans ?_
  · have hdeg : P.natDegree < j := by
      have hge : P.natDegree + 1 ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)
      omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_smul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_coe, LinearMap.smul_apply]

/-- The indeterminate $X \in \mathbb{Z}_p\llbracket X \rrbracket$ acts on $M$ as
$T = \gamma - 1$. -/
@[simp] theorem X_smul_discrete (m : M) :
    (X : ℤ_[p]⟦X⟧) • m = DiscreteIwasawaTowerModule.gamma (p := p) m - m := by
  have hX : (X : ℤ_[p]⟦X⟧) = ((Polynomial.X : ℤ_[p][X]) : ℤ_[p]⟦X⟧) := Polynomial.coe_X.symm
  rw [hX, coe_polynomial_smul, Polynomial.aeval_X, shiftOp_apply]

/-- Powers $X^k \in \mathbb{Z}_p\llbracket X \rrbracket$ act as $T^k = (\gamma - 1)^k$. -/
theorem X_pow_smul_discrete (k : ℕ) (m : M) :
    ((X : ℤ_[p]⟦X⟧) ^ k) • m = (((shiftOp p M) ^ k) m) := by
  have hXk : ((X : ℤ_[p]⟦X⟧) ^ k) = (((Polynomial.X ^ k : ℤ_[p][X]) : ℤ_[p]⟦X⟧)) := by
    rw [Polynomial.coe_pow, Polynomial.coe_X]
  rw [hXk, coe_polynomial_smul, map_pow, Polynomial.aeval_X]

/-- For every $k \in \mathbb{N}$, $(1 + X)^k - 1 \in \mathbb{Z}_p\llbracket X \rrbracket$ acts as
$\gamma^k - 1$ on $M$. -/
theorem one_add_X_pow_sub_one_smul_discrete (k : ℕ) (m : M) :
    (((1 + X) ^ k - 1 : ℤ_[p]⟦X⟧)) • m =
      ((DiscreteIwasawaTowerModule.gamma (p := p)) ^ k) m - m := by
  have hcoe : (((1 + X) ^ k - 1 : ℤ_[p]⟦X⟧)) =
      ((((1 + Polynomial.X) ^ k - 1 : ℤ_[p][X]) : ℤ_[p]⟦X⟧)) := by
    rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X]
  rw [hcoe, coe_polynomial_smul, map_sub, map_pow, map_add, map_one, Polynomial.aeval_X]
  have h1 : (1 : M →ₗ[ℤ_[p]] M) + shiftOp p M =
      (DiscreteIwasawaTowerModule.gamma (p := p)).toLinearMap := by
    change LinearMap.id + ((DiscreteIwasawaTowerModule.gamma (p := p)).toLinearMap -
      LinearMap.id) = _
    exact add_sub_cancel _ _
  rw [h1]
  have hpow : ∀ (r : ℕ) (x : M),
      (((DiscreteIwasawaTowerModule.gamma (p := p)).toLinearMap ^ r) x) =
        ((DiscreteIwasawaTowerModule.gamma (p := p)) ^ r) x := by
    intro r
    induction r with
    | zero => exact fun _ ↦ rfl
    | succ r ih =>
      intro x
      rw [end_pow_succ_apply, ih, equiv_pow_succ_apply]
      rfl
  change (((DiscreteIwasawaTowerModule.gamma (p := p)).toLinearMap ^ k) m) - m = _
  rw [hpow]

end DiscreteModule

end LambdaModuleStructure

/-! ### 3. Coinvariant–Invariant Duality, Compact Nakayama, and Greenberg–Mazur $\Lambda$-Torsion -/

section CoinvariantDualityAndTorsion

/-- The $n$-th cyclotomic distinguished element
$\omega_n(X) = (1 + X)^{p^n} - 1 \in \mathbb{Z}_p\llbracket X \rrbracket$. -/
@[expose] noncomputable def omegaPoly (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p]⟦X⟧ :=
  (1 + X) ^ (p ^ n) - 1

@[simp] theorem omegaPoly_zero (p : ℕ) [Fact p.Prime] : omegaPoly p 0 = (X : ℤ_[p]⟦X⟧) := by
  simp [omegaPoly]

@[simp] theorem constantCoeff_omegaPoly (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (omegaPoly p n).constantCoeff = 0 := by simp [omegaPoly]

/-- Every $\omega_n(X) = (1 + X)^{p^n} - 1$ belongs to the maximal ideal of
$\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem omegaPoly_mem_maximalIdeal (p : ℕ) [Fact p.Prime] (n : ℕ) :
    omegaPoly p n ∈ maximalIdeal (ℤ_[p]⟦X⟧) :=
  one_add_X_pow_sub_one_mem_maximalIdeal (p ^ n)

section TowerDuality

variable (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]
  [DiscreteIwasawaTowerModule p M]

@[simp] theorem omegaPoly_smul_discrete (n : ℕ) (m : M) :
    omegaPoly p n • m = ((DiscreteIwasawaTowerModule.gamma (p := p)) ^ (p ^ n)) m - m :=
  one_add_X_pow_sub_one_smul_discrete (p ^ n) m

/-- The $n$-th layer invariant $\Lambda$-submodule
$M^{\Gamma_n} = \{m \in M \mid \gamma^{p^n}(m) = m\}$. -/
@[expose] noncomputable def layerInvariants (n : ℕ) : Submodule (ℤ_[p]⟦X⟧) M where
  carrier := {m : M | ((DiscreteIwasawaTowerModule.gamma (p := p)) ^ (p ^ n)) m = m}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := by
    change ((DiscreteIwasawaTowerModule.gamma (p := p)) ^ (p ^ n)) (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' f x hx := by
    change ((DiscreteIwasawaTowerModule.gamma (p := p)) ^ (p ^ n)) (f • x) = f • x
    rw [← sub_eq_zero, ← omegaPoly_smul_discrete p M n (f • x), smul_comm,
      omegaPoly_smul_discrete p M n x, hx, sub_self, smul_zero]

/-- The base $\Gamma$-invariant $\Lambda$-submodule $M^\Gamma = M^{\Gamma_0} = \{m \in M \mid
\gamma(m) = m\}$. -/
@[expose] noncomputable def baseInvariants : Submodule (ℤ_[p]⟦X⟧) M :=
  layerInvariants p M 0

variable {p M}

@[simp] theorem mem_layerInvariants_iff {n : ℕ} {m : M} :
    m ∈ layerInvariants p M n ↔
      ((DiscreteIwasawaTowerModule.gamma (p := p)) ^ (p ^ n)) m = m :=
  Iff.rfl

@[simp] theorem mem_baseInvariants_iff {m : M} :
    m ∈ baseInvariants p M ↔ DiscreteIwasawaTowerModule.gamma (p := p) m = m := by
  change ((DiscreteIwasawaTowerModule.gamma (p := p)) ^ (p ^ 0)) m = m ↔ _
  rw [pow_zero, pow_one]

/-- Identification of $M^{\Gamma_n}$ with the $\omega_n$-torsion submodule $M[\omega_n]$. -/
theorem layerInvariants_eq_ker_omegaPoly (n : ℕ) :
    layerInvariants p M n = LinearMap.ker (LinearMap.lsmul (ℤ_[p]⟦X⟧) M (omegaPoly p n)) := by
  ext m
  rw [mem_layerInvariants_iff, LinearMap.mem_ker, LinearMap.lsmul_apply,
    omegaPoly_smul_discrete p M n, sub_eq_zero]

/-- Identification of $M^\Gamma$ with the $X$-torsion submodule $M[X]$. -/
theorem baseInvariants_eq_ker_X :
    baseInvariants p M = LinearMap.ker (LinearMap.lsmul (ℤ_[p]⟦X⟧) M (X : ℤ_[p]⟦X⟧)) := by
  rw [baseInvariants, layerInvariants_eq_ker_omegaPoly, omegaPoly_zero]

/-- Monotonicity of layer invariants: $M^\Gamma \le M^{\Gamma_n}$ for every $n \in \mathbb{N}$. -/
theorem baseInvariants_le_layerInvariants (n : ℕ) :
    baseInvariants p M ≤ layerInvariants p M n := by
  intro m hm
  rw [mem_baseInvariants_iff] at hm
  rw [mem_layerInvariants_iff]
  have hiter : ∀ k : ℕ, ((DiscreteIwasawaTowerModule.gamma (p := p)) ^ k) m = m := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [equiv_pow_succ_apply, ih, hm]
  exact hiter (p ^ n)

/-- **Canonical Coinvariant–Invariant Pontryagin Duality at Level $n$.** For every $n \in
\mathbb{N}$, the $\omega_n$-coinvariants of $X_\infty = M^\vee$ are $\Lambda$-linearly isomorphic
to the Pontryagin dual of $M^{\Gamma_n}$. -/
@[expose] noncomputable def quotSMulTopOmegaDualEquiv (n : ℕ) :
    QuotSMulTop (omegaPoly p n) (PadicPontryaginDual p M) ≃ₗ[ℤ_[p]⟦X⟧]
      PadicPontryaginDual p (layerInvariants p M n) :=
  quotSMulTopDualSubmoduleEquiv (layerInvariants_eq_ker_omegaPoly n)

@[simp] theorem quotSMulTopOmegaDualEquiv_mk (n : ℕ) (χ : PadicPontryaginDual p M)
    (x : layerInvariants p M n) :
    quotSMulTopOmegaDualEquiv n (Submodule.Quotient.mk χ) x = χ x.1 := by
  simp [quotSMulTopOmegaDualEquiv]

/-- **Canonical Base Coinvariant–Invariant Pontryagin Duality ($n = 0$).** The $X$-coinvariants of
$X_\infty = M^\vee$ are $\Lambda$-linearly isomorphic to the Pontryagin dual of $M^\Gamma$. -/
@[expose] noncomputable def quotSMulTopXDualEquiv :
    QuotSMulTop (X : ℤ_[p]⟦X⟧) (PadicPontryaginDual p M) ≃ₗ[ℤ_[p]⟦X⟧]
      PadicPontryaginDual p (baseInvariants p M) :=
  quotSMulTopDualSubmoduleEquiv baseInvariants_eq_ker_X

@[simp] theorem quotSMulTopXDualEquiv_mk (χ : PadicPontryaginDual p M) (x : baseInvariants p M) :
    quotSMulTopXDualEquiv (Submodule.Quotient.mk χ) x = χ x.1 := by
  simp [quotSMulTopXDualEquiv]

/-- When $M^{\Gamma_n}$ is finite, $\#(X_\infty / \omega_n X_\infty) = \#(M^{\Gamma_n})$. -/
theorem natCard_quotSMulTop_omegaPoly_dual (n : ℕ) [Finite (layerInvariants p M n)] :
    Nat.card (QuotSMulTop (omegaPoly p n) (PadicPontryaginDual p M)) =
      Nat.card (layerInvariants p M n) := by
  rw [Nat.card_congr (quotSMulTopOmegaDualEquiv n).toEquiv, natCard_padicPontryaginDual_eq]

/-- When $M^\Gamma$ is finite, $\#(X_\infty / X X_\infty) = \#(M^\Gamma)$. -/
theorem natCard_quotSMulTop_X_dual [Finite (baseInvariants p M)] :
    Nat.card (QuotSMulTop (X : ℤ_[p]⟦X⟧) (PadicPontryaginDual p M)) =
      Nat.card (baseInvariants p M) := by
  rw [Nat.card_congr quotSMulTopXDualEquiv.toEquiv, natCard_padicPontryaginDual_eq]

/-- **Compact Nakayama Lemma for Pontryagin Duals of Discrete Iwasawa Modules.** If the base
$\Gamma$-invariants $M^\Gamma = M[\omega_0]$ are finite, then the Pontryagin dual
$X_\infty = \mathrm{PadicPontryaginDual}\, p\, M$ is a finitely generated module over
$\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem module_finite_dual_of_finite_invariants (hfin : Finite (baseInvariants p M)) :
    Module.Finite (ℤ_[p]⟦X⟧) (PadicPontryaginDual p M) := by
  classical
  let _ : Finite (baseInvariants p M) := hfin
  let Q := QuotSMulTop (X : ℤ_[p]⟦X⟧) (PadicPontryaginDual p M)
  have _ : Finite Q := Finite.of_equiv _ quotSMulTopXDualEquiv.symm.toEquiv
  let _ : Fintype Q := Fintype.ofFinite Q
  let IX : Submodule (ℤ_[p]⟦X⟧) (PadicPontryaginDual p M) :=
    (X : ℤ_[p]⟦X⟧) • (⊤ : Submodule (ℤ_[p]⟦X⟧) (PadicPontryaginDual p M))
  have hsurj : ∀ q : Q, ∃ s : PadicPontryaginDual p M, IX.mkQ s = q := Submodule.mkQ_surjective IX
  choose rep hrep using hsurj
  have hdiv : ∀ ψ : PadicPontryaginDual p M,
      ∃ ψ' : PadicPontryaginDual p M, ψ = rep (IX.mkQ ψ) + (X : ℤ_[p]⟦X⟧) • ψ' := by
    intro ψ
    have hker : IX.mkQ (ψ - rep (IX.mkQ ψ)) = 0 := by rw [map_sub, hrep, sub_self]
    have hmem : ψ - rep (IX.mkQ ψ) ∈ IX := (Submodule.Quotient.mk_eq_zero IX).mp hker
    rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
    obtain ⟨ψ', _, hψ'⟩ := hmem
    exact ⟨ψ', eq_add_of_sub_eq' hψ'.symm⟩
  choose next hnext using hdiv
  let S : Finset (PadicPontryaginDual p M) := Finset.univ.image rep
  refine ⟨⟨S, eq_top_iff.mpr fun χ _ ↦ ?_⟩⟩
  let seq : ℕ → PadicPontryaginDual p M := fun k ↦ (next^[k]) χ
  have hexp : ∀ N : ℕ, χ =
      (∑ k ∈ Finset.range N, ((X : ℤ_[p]⟦X⟧) ^ k) • rep (IX.mkQ (seq k))) +
        ((X : ℤ_[p]⟦X⟧) ^ N) • seq N := by
    intro N
    induction N with
    | zero => simp [seq]
    | succ N ih =>
      have hstep : seq N = rep (IX.mkQ (seq N)) + (X : ℤ_[p]⟦X⟧) • seq (N + 1) := by
        simpa [seq, Function.iterate_succ_apply'] using hnext (seq N)
      have hsmul : ((X : ℤ_[p]⟦X⟧) ^ N) • seq N =
          ((X : ℤ_[p]⟦X⟧) ^ N) • rep (IX.mkQ (seq N)) +
            ((X : ℤ_[p]⟦X⟧) ^ (N + 1)) • seq (N + 1) := by
        conv_lhs => rw [hstep]
        rw [smul_add, smul_smul, ← pow_succ]
      rw [ih, hsmul, Finset.sum_range_succ, add_assoc]
  let fq : Q → ℤ_[p]⟦X⟧ := fun q ↦
    PowerSeries.mk fun k ↦ if IX.mkQ (seq k) = q then (1 : ℤ_[p]) else 0
  have hχ_eq : χ = ∑ q : Q, fq q • rep q := by
    ext m
    obtain ⟨N, hN⟩ := exists_pow_shiftOp_eq_zero p m
    have hlhs : χ m = ∑ k ∈ Finset.range N, rep (IX.mkQ (seq k)) (((shiftOp p M) ^ k) m) := by
      conv_lhs => rw [hexp N]
      rw [PadicPontryaginDual.add_apply, PadicPontryaginDual.sum_apply, powerSeries_smul_dual_apply,
        X_pow_smul_discrete, hN, map_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [powerSeries_smul_dual_apply, X_pow_smul_discrete]
    have hrhs : (∑ q : Q, fq q • rep q) m =
        ∑ k ∈ Finset.range N, rep (IX.mkQ (seq k)) (((shiftOp p M) ^ k) m) := by
      rw [PadicPontryaginDual.sum_apply]
      trans ∑ q : Q, ∑ k ∈ Finset.range N,
          if IX.mkQ (seq k) = q then rep q (((shiftOp p M) ^ k) m) else 0
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [powerSeries_smul_dual_apply, powerSeries_smul_eq_sum_of_pow_eq_zero (fq q) hN,
          map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PowerSeries.coeff_mk]
        split_ifs
        · rw [one_smul]
        · rw [zero_smul, map_zero]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hlhs.trans hrhs.symm
  rw [hχ_eq]
  refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ (fq q) ?_
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem rep (Finset.mem_univ q)))

/-- Compact Nakayama from finiteness at any tower layer $n \in \mathbb{N}$. -/
theorem module_finite_dual_of_finite_layerInvariants {n : ℕ}
    (hfin : Finite (layerInvariants p M n)) :
    Module.Finite (ℤ_[p]⟦X⟧) (PadicPontryaginDual p M) := by
  let _ : Finite (layerInvariants p M n) := hfin
  have hinj : Function.Injective
      (Submodule.inclusion (baseInvariants_le_layerInvariants (p := p) (M := M) n)) :=
    Submodule.inclusion_injective _
  exact module_finite_dual_of_finite_invariants (Finite.of_injective _ hinj)

/-- **Greenberg–Mazur $\Lambda$-Torsion Criterion (invariant form).** If $M^\Gamma$ is finite, then
$X_\infty = \mathrm{PadicPontryaginDual}\, p\, M$ is both finitely generated and torsion over
$\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem isTorsion_and_finite_dual_of_finite_invariants (hfin : Finite (baseInvariants p M)) :
    Module.Finite (ℤ_[p]⟦X⟧) (PadicPontryaginDual p M) ∧
      Module.IsTorsion (ℤ_[p]⟦X⟧) (PadicPontryaginDual p M) := by
  let _ : Finite (baseInvariants p M) := hfin
  have hfg : Module.Finite (ℤ_[p]⟦X⟧) (PadicPontryaginDual p M) :=
    module_finite_dual_of_finite_invariants hfin
  let Q := QuotSMulTop (X : ℤ_[p]⟦X⟧) (PadicPontryaginDual p M)
  have _ : Finite Q := Finite.of_equiv _ quotSMulTopXDualEquiv.symm.toEquiv
  have hQtors : Module.IsTorsion ℤ_[p] Q := by
    intro q
    have hpos : 0 < Nat.card Q := Nat.card_pos
    have hc0 : ((Nat.card Q : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    refine ⟨⟨((Nat.card Q : ℕ) : ℤ_[p]), mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_⟩
    change ((Nat.card Q : ℕ) : ℤ_[p]) • q = 0
    rw [Nat.cast_smul_eq_nsmul]
    exact card_nsmul_eq_zero'
  exact ⟨hfg, isTorsion_of_isTorsion_quotSMulTop_X hQtors⟩

/-- **Greenberg–Mazur $\Lambda$-Torsion Theorem (Selmer control form).** Let $M$ be a discrete
$p$-primary Iwasawa tower module (such as $\mathrm{Sel}_{\mathrm{Gr}}(K_\infty, A)$), let $S_0$ be
a finite abelian group (such as $\mathrm{Sel}_{\mathrm{Gr}}(K, A)$), and let
$s_0 : S_0 \to M^\Gamma$ be an additive control homomorphism with finite cokernel. Then
$X_\infty = \mathrm{PadicPontryaginDual}\, p\, M$ is both a finitely generated and a torsion
$\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$-module. -/
theorem isTorsion_and_finite_dual_of_finite_base_selmer {S₀ : Type*} [AddCommGroup S₀]
    [Finite S₀] (s₀ : S₀ →+ baseInvariants p M) [Finite (baseInvariants p M ⧸ s₀.range)] :
    Module.Finite (ℤ_[p]⟦X⟧) (PadicPontryaginDual p M) ∧
      Module.IsTorsion (ℤ_[p]⟦X⟧) (PadicPontryaginDual p M) := by
  have _ : Finite s₀.range := Finite.of_surjective s₀.rangeRestrict s₀.rangeRestrict_surjective
  have hfinInv : Finite (baseInvariants p M) :=
    (finite_and_natCard_of_addSubgroup s₀.range).1
  exact isTorsion_and_finite_dual_of_finite_invariants hfinInv

/-- Quantitative coinvariant bound from base Selmer control: if $S_0$ and $\mathrm{coker}(s_0 :
S_0 \to M^\Gamma)$ are finite, then
$\#(X_\infty / X X_\infty) \le \# S_0 \cdot \#\mathrm{coker}(s_0)$. -/
theorem natCard_quotSMulTop_X_dual_le_of_control {S₀ : Type*} [AddCommGroup S₀]
    [Finite S₀] (s₀ : S₀ →+ baseInvariants p M) [Finite (baseInvariants p M ⧸ s₀.range)] :
    Nat.card (QuotSMulTop (X : ℤ_[p]⟦X⟧) (PadicPontryaginDual p M)) ≤
      Nat.card S₀ * Nat.card (baseInvariants p M ⧸ s₀.range) := by
  have _ : Finite s₀.range := Finite.of_surjective s₀.rangeRestrict s₀.rangeRestrict_surjective
  obtain ⟨hfinInv, hcardInv⟩ := finite_and_natCard_of_addSubgroup s₀.range
  let _ : Finite (baseInvariants p M) := hfinInv
  rw [natCard_quotSMulTop_X_dual, hcardInv, mul_comm]
  exact Nat.mul_le_mul_right _
    (Nat.card_le_card_of_surjective s₀.rangeRestrict s₀.rangeRestrict_surjective)

end TowerDuality

end CoinvariantDualityAndTorsion

/-! ### 4. Concrete Tower Producers and the Infinite-Selmer Non-Torsion Counterexample -/

section ConcreteWitnessesAndCounterexample

/-- **Concrete Producer 1 (`PruferCyclotomicTower`).** The $p$-adic Prüfer module
$\mathbb{Q}_p / \mathbb{Z}_p$ equipped with the cyclotomic-type automorphism
$\gamma(q) = (1 + p) \cdot q$, so that $T = \gamma - 1$ acts as multiplication by $p$. -/
structure PruferCyclotomicTower (p : ℕ) [Fact p.Prime] : Type where
  /-- Underlying class in $\mathbb{Q}_p / \mathbb{Z}_p$. -/
  val : PadicPrufer p

namespace PruferCyclotomicTower

noncomputable instance instAddCommGroup {p : ℕ} [Fact p.Prime] :
    AddCommGroup (PruferCyclotomicTower p) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

noncomputable instance instModulePadicInt {p : ℕ} [Fact p.Prime] :
    Module ℤ_[p] (PruferCyclotomicTower p) :=
  AddEquiv.module ℤ_[p] ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Tautological $\mathbb{Z}_p$-linear equivalence with `PadicPrufer p`. -/
@[expose] noncomputable def equivPadicPrufer (p : ℕ) [Fact p.Prime] :
    PruferCyclotomicTower p ≃ₗ[ℤ_[p]] PadicPrufer p :=
  { Equiv.mk val mk (fun _ ↦ rfl) (fun _ ↦ rfl) with
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

@[simp] theorem val_zero {p : ℕ} [Fact p.Prime] : (0 : PruferCyclotomicTower p).val = 0 := rfl

@[simp] theorem val_add {p : ℕ} [Fact p.Prime] (x y : PruferCyclotomicTower p) :
    (x + y).val = x.val + y.val := rfl

@[simp] theorem val_smul {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) (x : PruferCyclotomicTower p) :
    (c • x).val = c • x.val := rfl

/-- `PruferCyclotomicTower p` is a `DiscreteIwasawaTowerModule` with $T(x) = p \cdot x$ and
$\gamma(x) = (1 + p) \cdot x$. -/
noncomputable instance instDiscreteIwasawaTowerModule (p : ℕ) [Fact p.Prime] :
    DiscreteIwasawaTowerModule p (PruferCyclotomicTower p) :=
  DiscreteIwasawaTowerModule.ofLocallyNilpotent p (PruferCyclotomicTower p)
    (DistribSMul.toLinearMap ℤ_[p] (PruferCyclotomicTower p) (p : ℤ_[p]))
    (fun x ↦ by
      obtain ⟨a, ha⟩ := PadicPrufer.exists_pow_p_smul_eq_zero p x.val
      exact ⟨a, congrArg mk ha⟩)
    (fun x ↦ by
      obtain ⟨N, hN⟩ := PadicPrufer.exists_pow_p_smul_eq_zero p x.val
      refine ⟨N, ?_⟩
      have hpow : ∀ j : ℕ,
          (((DistribSMul.toLinearMap ℤ_[p] (PruferCyclotomicTower p) (p : ℤ_[p])) ^ j) x).val =
            ((p : ℤ_[p]) ^ j) • x.val := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have hstepP :
              (((DistribSMul.toLinearMap ℤ_[p] (PruferCyclotomicTower p) (p : ℤ_[p])) ^ (j + 1))
                x) =
                (DistribSMul.toLinearMap ℤ_[p] (PruferCyclotomicTower p) (p : ℤ_[p]))
                  (((DistribSMul.toLinearMap ℤ_[p] (PruferCyclotomicTower p) (p : ℤ_[p])) ^ j) x) :=
            DFunLike.congr_fun (pow_succ' _ j) x
          rw [hstepP]
          change (p : ℤ_[p]) • (((DistribSMul.toLinearMap ℤ_[p] (PruferCyclotomicTower p)
            (p : ℤ_[p])) ^ j) x).val = ((p : ℤ_[p]) ^ (j + 1)) • x.val
          rw [ih, pow_succ', mul_smul]
      exact congrArg mk ((hpow N).trans hN))

theorem shiftOp_pruferCyclotomicTower {p : ℕ} [Fact p.Prime] (x : PruferCyclotomicTower p) :
    shiftOp p (PruferCyclotomicTower p) x = (p : ℤ_[p]) • x := by
  rw [ofLocallyNilpotent_shiftOp]
  rfl

/-- The base invariant submodule `(PruferCyclotomicTower p)^Γ` is finite of exact cardinality
$p$. -/
theorem finite_and_card_baseInvariants (p : ℕ) [hp : Fact p.Prime] :
    Finite (baseInvariants p (PruferCyclotomicTower p)) ∧
      Nat.card (baseInvariants p (PruferCyclotomicTower p)) = p := by
  have hmem : ∀ x : PruferCyclotomicTower p,
      x ∈ baseInvariants p (PruferCyclotomicTower p) ↔ (p : ℤ_[p]) • x.val = 0 := by
    intro x
    rw [baseInvariants_eq_ker_X, LinearMap.mem_ker, LinearMap.lsmul_apply, X_smul_discrete,
      ← shiftOp_apply, shiftOp_pruferCyclotomicTower]
    exact ⟨congrArg val, congrArg mk⟩
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}
  let fwd : (ℤ_[p] ⧸ I) →ₗ[ℤ_[p]] baseInvariants p (PruferCyclotomicTower p) :=
    I.liftQ
      { toFun z := ⟨mk (z • PadicPrufer.invPow p 1), (hmem _).mpr <| by
          rw [smul_comm, ← pow_one (p : ℤ_[p]), PadicPrufer.pow_p_smul_invPow_self, smul_zero]⟩
        map_add' z₁ z₂ := Subtype.ext (congrArg mk (add_smul z₁ z₂ _))
        map_smul' c z := Subtype.ext (congrArg mk (mul_smul c z _)) }
      fun z hz ↦ by
        rw [LinearMap.mem_ker]
        refine Subtype.ext (congrArg mk ?_)
        have hdvd : (p : ℤ_[p]) ^ 1 ∣ z := by
          rw [pow_one]
          exact Ideal.mem_span_singleton.mp hz
        exact (PadicPrufer.smul_invPow_eq_zero_iff p 1 z).mpr hdvd
  have hinj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective I q
    have hz : z • PadicPrufer.invPow p 1 = 0 := congrArg (fun u ↦ u.1.val) hq
    have hdvd := (PadicPrufer.smul_invPow_eq_zero_iff p 1 z).mp hz
    rw [pow_one] at hdvd
    exact (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.mem_span_singleton.mpr hdvd)
  have hsurj : Function.Surjective fwd := by
    intro u
    have hu : ((p : ℤ_[p]) ^ 1) • u.1.val = 0 := by
      rw [pow_one]
      exact (hmem u.1).mp u.2
    obtain ⟨z, hz⟩ := PadicPrufer.exists_eq_smul_invPow_of_pow_p_smul_eq_zero p hu
    exact ⟨Submodule.Quotient.mk z, Subtype.ext (congrArg mk hz)⟩
  let e := LinearEquiv.ofBijective fwd ⟨hinj, hsurj⟩
  have _ : Finite (ℤ_[p] ⧸ I) :=
    PadicInt.finite_quotient_span (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine ⟨Finite.of_equiv _ e.toEquiv, ?_⟩
  rw [← Nat.card_congr e.toEquiv]
  have h1 : I = Ideal.span {(p : ℤ_[p]) ^ 1} := by rw [pow_one]
  rw [h1, Nat.card_congr (PadicInt.quotientSpanPowEquivZMod 1).toEquiv, Nat.card_zmod, pow_one]

/-- Explicit $\Lambda$-linear isomorphism identifying the Pontryagin dual of
`PruferCyclotomicTower p` with the horizontal Weierstrass quotient
$\mathbb{Z}_p\llbracket X \rrbracket / (X - p)$. -/
@[expose] noncomputable def dualEquivQuotientXSubP (p : ℕ) [Fact p.Prime] :
    (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})
      ≃ₗ[ℤ_[p]⟦X⟧] PadicPontryaginDual p (PruferCyclotomicTower p) := by
  let F : ℤ_[p][X] := Polynomial.X - Polynomial.C (p : ℤ_[p])
  let J : Ideal (ℤ_[p]⟦X⟧) := Ideal.span {(F : ℤ_[p]⟦X⟧)}
  let χ₀ : PadicPontryaginDual p (PruferCyclotomicTower p) :=
    PadicPontryaginDual.ofLinearMap (equivPadicPrufer p).toLinearMap
  let evalHom : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] PadicPontryaginDual p (PruferCyclotomicTower p) :=
    LinearMap.toSpanSingleton (ℤ_[p]⟦X⟧) _ χ₀
  have hker : J ≤ LinearMap.ker evalHom := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    ext x
    rw [powerSeries_smul_dual_apply]
    change χ₀ (((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) • x) = 0
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, sub_smul, X_smul_discrete,
      ← shiftOp_apply, shiftOp_pruferCyclotomicTower, C_smul_discrete, sub_self, map_zero]
  let Φ : (ℤ_[p]⟦X⟧ ⧸ J) →ₗ[ℤ_[p]⟦X⟧] PadicPontryaginDual p (PruferCyclotomicTower p) :=
    J.liftQ evalHom hker
  have hsurj : Function.Surjective Φ := by
    intro χ
    let z : ℤ_[p] := (padicPontryaginDualPruferEquiv p).symm
      (dualEquiv (equivPadicPrufer p).symm χ)
    refine ⟨Submodule.Quotient.mk (PowerSeries.C z), ?_⟩
    ext ⟨qv⟩
    change χ₀ (PowerSeries.C z • mk qv) = χ (mk qv)
    rw [C_smul_discrete]
    have hz : padicPontryaginDualPruferEquiv p z = dualEquiv (equivPadicPrufer p).symm χ :=
      (padicPontryaginDualPruferEquiv p).apply_symm_apply _
    exact DFunLike.congr_fun hz qv
  have hE : F.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    simpa [F] using TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible
      (PadicInt.irreducible_p (p := p)) Nat.one_pos
  have hF : F.IsDistinguishedAt (maximalIdeal ℤ_[p]) :=
    ⟨hE.isWeaklyEisensteinAt, Polynomial.monic_X_sub_C _⟩
  have hH := hF.isWeierstrassFactorizationAt
  have _ : Module.Finite ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ J) := hH.finite_quotient
  have _ : Module.Free ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ J) := hH.free_quotient
  have hrank : Module.finrank ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ J) = Module.finrank ℤ_[p] ℤ_[p] := by
    rw [hH.finrank_quotient, Polynomial.natDegree_X_sub_C, Module.finrank_self]
  let eJ : (ℤ_[p]⟦X⟧ ⧸ J) ≃ₗ[ℤ_[p]] ℤ_[p] := LinearEquiv.ofFinrankEq _ _ hrank
  let eDual : PadicPontryaginDual p (PruferCyclotomicTower p) ≃ₗ[ℤ_[p]] ℤ_[p] :=
    (dualEquiv (equivPadicPrufer p).symm).trans (padicPontryaginDualPruferEquiv p).symm
  let endo : (ℤ_[p]⟦X⟧ ⧸ J) →ₗ[ℤ_[p]] (ℤ_[p]⟦X⟧ ⧸ J) :=
    eJ.symm.toLinearMap.comp (eDual.toLinearMap.comp (Φ.restrictScalars ℤ_[p]))
  have hendo_surj : Function.Surjective endo :=
    eJ.symm.surjective.comp (eDual.surjective.comp hsurj)
  have hendo_inj : Function.Injective endo :=
    OrzechProperty.injective_of_surjective_endomorphism endo hendo_surj
  have hinj : Function.Injective Φ := fun a b hab ↦
    hendo_inj (congrArg (fun u ↦ eJ.symm (eDual u)) hab)
  exact LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩

end PruferCyclotomicTower

/-- Summary witness for `PruferCyclotomicTower p`: infinite discrete carrier, finite base
invariants of order $p$, and finitely generated $\Lambda$-torsion Pontryagin dual with $\mu = 0$
and $\lambda = 1$. -/
private theorem pruferCyclotomicTower_witness (p : ℕ) [Fact p.Prime] :
    ¬ Finite (PruferCyclotomicTower p) ∧
      Finite (baseInvariants p (PruferCyclotomicTower p)) ∧
      Nat.card (baseInvariants p (PruferCyclotomicTower p)) = p ∧
      Module.Finite (ℤ_[p]⟦X⟧) (PadicPontryaginDual p (PruferCyclotomicTower p)) ∧
      Module.IsTorsion (ℤ_[p]⟦X⟧) (PadicPontryaginDual p (PruferCyclotomicTower p)) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (PadicPontryaginDual p (PruferCyclotomicTower p)) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p]
        (PadicPontryaginDual p (PruferCyclotomicTower p)) = 1 := by
  have hnotfin : ¬ Finite (PruferCyclotomicTower p) := fun _ ↦
    not_finite_padicPrufer p (Finite.of_equiv _ (PruferCyclotomicTower.equivPadicPrufer p).toEquiv)
  obtain ⟨hfin0, hcard0⟩ := PruferCyclotomicTower.finite_and_card_baseInvariants p
  obtain ⟨hfg, htors⟩ := isTorsion_and_finite_dual_of_finite_invariants hfin0
  let e := PruferCyclotomicTower.dualEquivQuotientXSubP p
  have hiso := TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective e.symm.bijective
  obtain ⟨_, _, _, _, hmu0, hlam1, _⟩ := padicInt_quotient_X_sub_p_mu_zero_witness p
  have hmu : TauCeti.Iwasawa.muInvariant ℤ_[p]
      (PadicPontryaginDual p (PruferCyclotomicTower p)) = 0 := by
    rw [hiso.muInvariant_eq, hmu0]
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p]
      (PadicPontryaginDual p (PruferCyclotomicTower p)) = 1 := by
    rw [hiso.lambdaInvariant_eq, hlam1]
  exact ⟨hnotfin, hfin0, hcard0, hfg, htors, hmu, hlam⟩

/-- **Concrete Producer 2 (`TrivialFiniteTower`).** The finite cyclic module
$\mathbb{Z}_p / (p^k)$ with trivial tower action $\gamma = \mathrm{id}$ ($T = 0$). -/
structure TrivialFiniteTower (p : ℕ) [Fact p.Prime] (k : ℕ) : Type where
  /-- Underlying residue class in $\mathbb{Z}_p / (p^k)$. -/
  val : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}

namespace TrivialFiniteTower

noncomputable instance instAddCommGroup {p : ℕ} [Fact p.Prime] {k : ℕ} :
    AddCommGroup (TrivialFiniteTower p k) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

noncomputable instance instModulePadicInt {p : ℕ} [Fact p.Prime] {k : ℕ} :
    Module ℤ_[p] (TrivialFiniteTower p k) :=
  AddEquiv.module ℤ_[p] ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

instance instFinite (p : ℕ) [hp : Fact p.Prime] (k : ℕ) : Finite (TrivialFiniteTower p k) := by
  have _ : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}) :=
    PadicInt.finite_quotient_span (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  exact Finite.of_equiv (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k})
    ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

noncomputable instance instDiscreteIwasawaTowerModule (p : ℕ) [Fact p.Prime] (k : ℕ) :
    DiscreteIwasawaTowerModule p (TrivialFiniteTower p k) where
  gamma := LinearEquiv.refl ℤ_[p] (TrivialFiniteTower p k)
  exists_pow_p_smul_eq_zero := exists_pow_p_smul_eq_zero_of_finite p
  exists_gamma_pow_eq_self _ := ⟨0, rfl⟩

end TrivialFiniteTower

/-- Summary witness for `TrivialFiniteTower p k`: finite $\Lambda$-torsion Pontryagin dual of exact
cardinality $p^k$. -/
private theorem trivialFiniteTower_witness (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Finite (PadicPontryaginDual p (TrivialFiniteTower p k)) ∧
      Nat.card (PadicPontryaginDual p (TrivialFiniteTower p k)) = p ^ k ∧
      Module.Finite (ℤ_[p]⟦X⟧) (PadicPontryaginDual p (TrivialFiniteTower p k)) ∧
      Module.IsTorsion (ℤ_[p]⟦X⟧) (PadicPontryaginDual p (TrivialFiniteTower p k)) := by
  have hfinBase : Finite (baseInvariants p (TrivialFiniteTower p k)) := Subtype.finite
  obtain ⟨hfg, htors⟩ := isTorsion_and_finite_dual_of_finite_invariants hfinBase
  have hcard : Nat.card (PadicPontryaginDual p (TrivialFiniteTower p k)) = p ^ k := by
    rw [natCard_padicPontryaginDual_eq]
    let e : TrivialFiniteTower p k ≃ (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}) :=
      ⟨TrivialFiniteTower.val, TrivialFiniteTower.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_congr (PadicInt.quotientSpanPowEquivZMod k).toEquiv,
      Nat.card_zmod]
  exact ⟨inferInstance, hcard, hfg, htors⟩

/-- **Sharpness Counterexample Carrier (`BackwardShiftPrufer`).** The countable direct sum
$\bigoplus_{k \in \mathbb{N}} \mathbb{Q}_p / \mathbb{Z}_p$ (`ℕ →₀ PadicPrufer p`), on which
$T = \gamma - 1$ acts as the backward shift $(T m)_k = m_{k + 1}$. -/
structure BackwardShiftPrufer (p : ℕ) [Fact p.Prime] : Type where
  /-- Underlying finitely supported sequence in `ℕ →₀ PadicPrufer p`. -/
  val : ℕ →₀ PadicPrufer p

namespace BackwardShiftPrufer

noncomputable instance instAddCommGroup {p : ℕ} [Fact p.Prime] :
    AddCommGroup (BackwardShiftPrufer p) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

noncomputable instance instModulePadicInt {p : ℕ} [Fact p.Prime] :
    Module ℤ_[p] (BackwardShiftPrufer p) :=
  AddEquiv.module ℤ_[p] ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Tautological $\mathbb{Z}_p$-linear equivalence with `ℕ →₀ PadicPrufer p`. -/
@[expose] noncomputable def equivFinsupp (p : ℕ) [Fact p.Prime] :
    BackwardShiftPrufer p ≃ₗ[ℤ_[p]] (ℕ →₀ PadicPrufer p) :=
  { Equiv.mk val mk (fun _ ↦ rfl) (fun _ ↦ rfl) with
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

/-- Backward shift $\mathbb{Z}_p$-linear endomorphism on `ℕ →₀ PadicPrufer p` sending
`single 0 q ↦ 0` and `single (k + 1) q ↦ single k q`. -/
@[expose] noncomputable def rawShift (p : ℕ) [Fact p.Prime] :
    (ℕ →₀ PadicPrufer p) →ₗ[ℤ_[p]] (ℕ →₀ PadicPrufer p) :=
  Finsupp.lsum ℤ_[p] fun
    | 0 => 0
    | k + 1 => Finsupp.lsingle k

@[simp] theorem rawShift_single_zero {p : ℕ} [Fact p.Prime] (q : PadicPrufer p) :
    rawShift p (Finsupp.single 0 q) = 0 := by simp [rawShift]

@[simp] theorem rawShift_single_succ {p : ℕ} [Fact p.Prime] (k : ℕ) (q : PadicPrufer p) :
    rawShift p (Finsupp.single (k + 1) q) = Finsupp.single k q := by simp [rawShift]

/-- Coordinate evaluation of `rawShift`: `(rawShift p v) k = v (k + 1)`. -/
@[simp] theorem rawShift_apply {p : ℕ} [Fact p.Prime] (v : ℕ →₀ PadicPrufer p) (k : ℕ) :
    rawShift p v k = v (k + 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | single n q =>
    cases n with
    | zero =>
      rw [rawShift_single_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne (Nat.succ_ne_zero k)]
    | succ n =>
      rw [rawShift_single_succ, Finsupp.single_apply, Finsupp.single_apply]
      simp

/-- Iterated `rawShift` on basis elements: `(rawShift^j) (single i q) = single (i - j) q` for
$j \le i$ and $0$ for $i < j$. -/
theorem rawShift_pow_single {p : ℕ} [Fact p.Prime] (j i : ℕ) (q : PadicPrufer p) :
    ((rawShift p ^ j) (Finsupp.single i q)) =
      if j ≤ i then Finsupp.single (i - j) q else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [end_pow_succ_apply, ih]
    split_ifs with h1 h2
    · obtain ⟨d, hd⟩ : ∃ d, i - j = d + 1 := ⟨i - (j + 1), by omega⟩
      rw [hd, rawShift_single_succ, show d = i - (j + 1) by omega]
    · obtain rfl : i = j := by omega
      rw [Nat.sub_self, rawShift_single_zero]
    · omega
    · rw [map_zero]

theorem exists_rawShift_pow_eq_zero {p : ℕ} [Fact p.Prime] (v : ℕ →₀ PadicPrufer p) :
    ∃ N : ℕ, ((rawShift p ^ N) v) = 0 := by
  suffices h : ∀ N : ℕ, v.support.sup id < N → ((rawShift p ^ N) v) = 0 from
    ⟨v.support.sup id + 1, h _ (Nat.lt_succ_self _)⟩
  intro N hN
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [rawShift_pow_single]
  have hnle : ¬ N ≤ i := not_le_of_gt (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hN)
  simp [hnle]

/-- Transported backward shift endomorphism on `BackwardShiftPrufer p`. -/
@[expose] noncomputable def shiftEndo (p : ℕ) [Fact p.Prime] :
    BackwardShiftPrufer p →ₗ[ℤ_[p]] BackwardShiftPrufer p :=
  (equivFinsupp p).symm.toLinearMap.comp ((rawShift p).comp (equivFinsupp p).toLinearMap)

/-- `BackwardShiftPrufer p` forms a `DiscreteIwasawaTowerModule` with $T = \mathrm{shiftEndo}$. -/
noncomputable instance instDiscreteIwasawaTowerModule (p : ℕ) [Fact p.Prime] :
    DiscreteIwasawaTowerModule p (BackwardShiftPrufer p) :=
  DiscreteIwasawaTowerModule.ofLocallyNilpotent p (BackwardShiftPrufer p) (shiftEndo p)
    (fun m ↦ (exists_pow_p_smul_finsupp p (PadicPrufer.exists_pow_p_smul_eq_zero p) m.val).imp
      fun _ ha ↦ congrArg mk ha)
    (fun m ↦ (exists_rawShift_pow_eq_zero m.val).imp fun N hN ↦ by
      have hpow : ∀ j : ℕ, (((shiftEndo p) ^ j) m).val = ((rawShift p ^ j) m.val) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [DFunLike.congr_fun (pow_succ' (shiftEndo p) j) m,
            DFunLike.congr_fun (pow_succ' (rawShift p) j) m.val]
          exact congrArg (rawShift p) ih
      exact congrArg mk ((hpow N).trans hN))

theorem shiftOp_backwardShiftPrufer {p : ℕ} [Fact p.Prime] :
    shiftOp p (BackwardShiftPrufer p) = shiftEndo p :=
  ofLocallyNilpotent_shiftOp p (shiftEndo p) _ _

/-- The base invariants `(BackwardShiftPrufer p)^Γ = ker(T)` are $\mathbb{Z}_p$-linearly
isomorphic to $\mathbb{Q}_p / \mathbb{Z}_p$ via inclusion at coordinate $0$. -/
@[expose] noncomputable def pruferEquivBaseInvariants (p : ℕ) [Fact p.Prime] :
    PadicPrufer p ≃ₗ[ℤ_[p]] baseInvariants p (BackwardShiftPrufer p) := by
  have hmem : ∀ m : BackwardShiftPrufer p,
      m ∈ baseInvariants p (BackwardShiftPrufer p) ↔ ∀ k : ℕ, m.val (k + 1) = 0 := by
    intro m
    rw [baseInvariants_eq_ker_X, LinearMap.mem_ker, LinearMap.lsmul_apply, X_smul_discrete,
      ← shiftOp_apply, shiftOp_backwardShiftPrufer]
    constructor
    · intro hm k
      have hv : rawShift p m.val = 0 := congrArg val hm
      simpa using congrArg (fun u : ℕ →₀ PadicPrufer p ↦ u k) hv
    · intro hk
      refine congrArg mk (Finsupp.ext fun k ↦ ?_)
      change rawShift p m.val k = 0
      rw [rawShift_apply, hk k]
  let fwd : PadicPrufer p →ₗ[ℤ_[p]] baseInvariants p (BackwardShiftPrufer p) :=
    { toFun q := ⟨mk (Finsupp.single 0 q), (hmem _).mpr fun k ↦
        Finsupp.single_eq_of_ne (Nat.succ_ne_zero k)⟩
      map_add' q₁ q₂ := Subtype.ext (congrArg mk (Finsupp.single_add 0 q₁ q₂))
      map_smul' c q := Subtype.ext (congrArg mk (Finsupp.smul_single c 0 q).symm) }
  have hinj : Function.Injective fwd := fun q₁ q₂ hq ↦ by
    have hv := congrArg (fun u : baseInvariants p (BackwardShiftPrufer p) ↦ u.1.val 0) hq
    simpa [fwd] using hv
  have hsurj : Function.Surjective fwd := fun u ↦ by
    refine ⟨u.1.val 0, Subtype.ext (congrArg mk (Finsupp.ext fun k ↦ ?_))⟩
    cases k with
    | zero => simp
    | succ k =>
      rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero k), (hmem u.1).mp u.2 k]
  exact LinearEquiv.ofBijective fwd ⟨hinj, hsurj⟩

/-- The base invariants `(BackwardShiftPrufer p)^Γ` are infinite. -/
theorem not_finite_baseInvariants (p : ℕ) [Fact p.Prime] :
    ¬ Finite (baseInvariants p (BackwardShiftPrufer p)) := fun _ ↦
  not_finite_padicPrufer p (Finite.of_equiv _ (pruferEquivBaseInvariants p).symm.toEquiv)

/-- **Canonical $\Lambda$-module isomorphism
$\mathbb{Z}_p\llbracket X \rrbracket \simeq_\Lambda (\mathrm{BackwardShiftPrufer}\, p)^\vee$.**
Evaluation at the coordinate-$0$ functional $\chi_0(m) = m_0$ identifies $\Lambda$
isomorphically with the Pontryagin dual of the backward-shift Prüfer module. -/
@[expose] noncomputable def dualEquivPowerSeries (p : ℕ) [Fact p.Prime] :
    (ℤ_[p]⟦X⟧) ≃ₗ[ℤ_[p]⟦X⟧] PadicPontryaginDual p (BackwardShiftPrufer p) := by
  let χhead : PadicPontryaginDual p (BackwardShiftPrufer p) :=
    PadicPontryaginDual.ofLinearMap
      ((Finsupp.lapply (R := ℤ_[p]) 0).comp (equivFinsupp p).toLinearMap)
  have hact : ∀ (f : ℤ_[p]⟦X⟧) (k : ℕ) (q : PadicPrufer p),
      (f • χhead) (mk (Finsupp.single k q)) = PowerSeries.coeff k f • q := by
    intro f k q
    have hpow : ∀ j : ℕ,
        (((shiftOp p (BackwardShiftPrufer p)) ^ j) (mk (Finsupp.single k q))).val =
          ((rawShift p ^ j) (Finsupp.single k q)) := by
      intro j
      rw [shiftOp_backwardShiftPrufer]
      induction j with
      | zero => rfl
      | succ j ih =>
        have hs1 : (((shiftEndo p) ^ (j + 1)) (mk (Finsupp.single k q))) =
            (shiftEndo p) (((shiftEndo p) ^ j) (mk (Finsupp.single k q))) :=
          DFunLike.congr_fun (pow_succ' (shiftEndo p) j) _
        have hs2 : ((rawShift p ^ (j + 1)) (Finsupp.single k q)) =
            rawShift p ((rawShift p ^ j) (Finsupp.single k q)) :=
          DFunLike.congr_fun (pow_succ' (rawShift p) j) _
        rw [hs1, hs2]
        change rawShift p (((shiftEndo p ^ j) (mk (Finsupp.single k q))).val) = _
        rw [ih]
    have hN : ((shiftOp p (BackwardShiftPrufer p)) ^ (k + 1)) (mk (Finsupp.single k q)) = 0 := by
      refine congrArg mk ((hpow (k + 1)).trans ?_)
      have hnle : ¬ k + 1 ≤ k := Nat.not_le_of_gt (Nat.lt_succ_self k)
      rw [rawShift_pow_single]
      simp [hnle]
    rw [powerSeries_smul_dual_apply, powerSeries_smul_eq_sum_of_pow_eq_zero f hN]
    change (∑ j ∈ Finset.range (k + 1),
      PowerSeries.coeff j f • (((shiftOp p (BackwardShiftPrufer p)) ^ j)
        (mk (Finsupp.single k q)))).val 0 = PowerSeries.coeff k f • q
    have hval_sum : ∀ (A : Finset ℕ) (g : ℕ → BackwardShiftPrufer p),
        (∑ j ∈ A, g j).val = ∑ j ∈ A, (g j).val := by
      intro A g
      classical
      induction A using Finset.cons_induction with
      | empty => rfl
      | cons a s has ihs =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ihs]
        rfl
    have hsum_eval : ∀ (A : Finset ℕ) (h : ℕ → (ℕ →₀ PadicPrufer p)),
        (∑ j ∈ A, h j) 0 = ∑ j ∈ A, h j 0 :=
      fun A h ↦ map_sum (Finsupp.lapply (R := ℤ_[p]) (0 : ℕ)) h A
    rw [hval_sum, hsum_eval]
    trans ∑ j ∈ Finset.range (k + 1), if j = k then PowerSeries.coeff k f • q else 0
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      change (PowerSeries.coeff j f • (((shiftOp p (BackwardShiftPrufer p)) ^ j)
        (mk (Finsupp.single k q))).val) 0 = _
      rw [hpow j, rawShift_pow_single]
      simp only [hjle, ↓reduceIte, Finsupp.smul_apply]
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hne : k - j ≠ 0 := by omega
        rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
        simp [hjk]
    · simp
  let Ψ : (ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] PadicPontryaginDual p (BackwardShiftPrufer p) :=
    LinearMap.toSpanSingleton (ℤ_[p]⟦X⟧) _ χhead
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine PowerSeries.ext fun k ↦ ?_
    rw [map_zero]
    apply (padicPontryaginDualPruferEquiv p).injective
    refine DFunLike.ext _ _ fun (q : PadicPrufer p) ↦ ?_
    rw [padicPontryaginDualPruferEquiv_apply, map_zero, PadicPontryaginDual.zero_apply,
      ← hact f k q]
    exact DFunLike.congr_fun hf (mk (Finsupp.single k q))
  have hsurj : Function.Surjective Ψ := by
    intro χ
    let coeffSeq : ℕ → ℤ_[p] := fun k ↦
      (padicPontryaginDualPruferEquiv p).symm
        (PadicPontryaginDual.ofLinearMap
          ((PadicPontryaginDual.ofLinearMap.symm χ).comp
            ((equivFinsupp p).symm.toLinearMap.comp (Finsupp.lsingle k))))
    let f : ℤ_[p]⟦X⟧ := PowerSeries.mk coeffSeq
    refine ⟨f, ?_⟩
    have heq_f : ((PadicPontryaginDual.ofLinearMap.symm (f • χhead)).comp
        (equivFinsupp p).symm.toLinearMap) =
        ((PadicPontryaginDual.ofLinearMap.symm χ).comp (equivFinsupp p).symm.toLinearMap) := by
      refine Finsupp.lhom_ext' fun k ↦ ?_
      refine LinearMap.ext fun (q : PadicPrufer p) ↦ ?_
      change (f • χhead) (mk (Finsupp.single k q)) = χ (mk (Finsupp.single k q))
      rw [hact f k q, PowerSeries.coeff_mk]
      have hk := (padicPontryaginDualPruferEquiv p).apply_symm_apply
        (PadicPontryaginDual.ofLinearMap
          ((PadicPontryaginDual.ofLinearMap.symm χ).comp
            ((equivFinsupp p).symm.toLinearMap.comp (Finsupp.lsingle k))))
      exact DFunLike.congr_fun hk q
    ext m
    exact DFunLike.congr_fun heq_f m.val
  exact LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩

end BackwardShiftPrufer

/-- **Sharpness of Base-Selmer Finiteness (`exists_infinite_invariants_non_torsion_dual`).** The
discrete $p$-primary Iwasawa tower module `BackwardShiftPrufer p`
($\bigoplus_{k \in \mathbb{N}} \mathbb{Q}_p / \mathbb{Z}_p$ with backward shift $T$) has infinite
$\Gamma$-invariants $M^\Gamma \simeq \mathbb{Q}_p / \mathbb{Z}_p$, while its Pontryagin dual
$X_\infty = \mathrm{PadicPontryaginDual}\, p\, (\mathrm{BackwardShiftPrufer}\, p)$ is finitely
generated of rank $1$ (canonically $\Lambda$-isomorphic to $\Lambda = \mathbb{Z}_p\llbracket X
\rrbracket$) and **not** a torsion $\Lambda$-module. -/
theorem exists_infinite_invariants_non_torsion_dual (p : ℕ) [Fact p.Prime] :
    ¬ Finite (baseInvariants p (BackwardShiftPrufer p)) ∧
      Module.Finite (ℤ_[p]⟦X⟧) (PadicPontryaginDual p (BackwardShiftPrufer p)) ∧
      Nonempty (PadicPontryaginDual p (BackwardShiftPrufer p) ≃ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧) ∧
      ¬ Module.IsTorsion (ℤ_[p]⟦X⟧) (PadicPontryaginDual p (BackwardShiftPrufer p)) := by
  let e := BackwardShiftPrufer.dualEquivPowerSeries p
  have hfg : Module.Finite (ℤ_[p]⟦X⟧) (PadicPontryaginDual p (BackwardShiftPrufer p)) :=
    Module.Finite.equiv e
  obtain ⟨_, hnottors, _, _, _, _⟩ := padicInt_powerSeries_non_torsion_witness p
  have hnotDualTors :
      ¬ Module.IsTorsion (ℤ_[p]⟦X⟧) (PadicPontryaginDual p (BackwardShiftPrufer p)) := by
    intro htors
    exact hnottors (htors.of_surjective e.symm.surjective)
  exact ⟨BackwardShiftPrufer.not_finite_baseInvariants p, hfg, ⟨e.symm⟩, hnotDualTors⟩

end ConcreteWitnessesAndCounterexample

end PaperLib.Iwasawa.PontryaginIwasawa
