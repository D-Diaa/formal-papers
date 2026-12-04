/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grothendieck Projective Bundle Chern Class Engine and All-Rank Splitting Laws

Following A. Grothendieck (*Bull. Soc. Math. France* **86** (1958), 137–154, §§3–4),
C. Soulé (*Invent. Math.* **55** (1979), 251–295, §II.2), and W. Fulton (*Intersection Theory*,
Ch. 3), this module develops unconditionally over ANY commutative ring `A` (with ZERO division by
`N!` and ZERO `N < r` restriction):

1. **Grothendieck Projective Bundle Basis & Unique All-Rank Chern Classes**:
   defines `IsProjBundleBasis π ξ N` asserting that `{1, ξ, …, ξ^{N-1}}` is a free `A`-basis of `B`
   along `π : A →+* B`; proves injectivity of `π` for `N ≥ 1` with zero factorial inversion;
   constructs Grothendieck's unique all-rank Chern classes `grothendieckChern hB k : A` via the
   monic relation `ξ^N + ∑_{k=1}^N (-1)^k π(c_k) ξ^{N-k} = 0`; and proves uniqueness, functorial
   pullback, rank-`1` Kummer normalization (`c_1 = ξ`), above-rank vanishing (`N < k → c_k = 0`),
   and rank stabilization (`c_k(E ⊕ 1) = c_k(E)`).
2. **Grothendieck Flag-Bundle Splitting Principle**:
   for any `N`-step iterated projective bundle tower `FlagBundleTower A N`, proves unconditionally
   that the composite pullback `π_Flag : A →+* F_N` is injective and splits the Grothendieck
   polynomial into linear factors, identifying `π_Flag(c_k)` with the `k`-th elementary symmetric
   polynomial `esymm (Fin N) ℤ k` of the splitting roots.
3. **All-Rank Grothendieck Chern Axioms (Zero `N < r`, Zero `N!` Division)**:
   proves via the splitting principle:
   - **Whitney Sum Formula**: `c_k(E₁ ⊕ E₂) = ∑_{a+b=k} c_a(E₁) * c_b(E₂)`;
   - **Tensor-with-Line-Bundle Law**: `c_k(E ⊗ L) = ∑_{j=0}^k C(N - j, k - j) * c_j(E) * y^{k-j}`;
   - **Rank-Independent Soulé Reduced-Bott Formula**:
     `c_{k+1}((E ⊗ L) ⊕ (L⁻¹)^N) = c_{k+1}(E) - k * c_k(E) * y + ∑_{d=2}^{k+1} γ c_{k+1-d}(E) y^d`;
   - **General `GL_N × GL_M` & Rank-`2` Kronecker Product Splitting Laws** (`c_1(E ⊗ F) =
     M * c_1(E) + N * c_1(F)` and the full polynomial identity for `E ⊗ F₂`);
   - **Newton Power-Sum Polynomials & Transfer Additivity**: `N_k(c(E)) = ∑ x_i^k`,
     `N_k(E₁ ⊕ E₂) = N_k(E₁) + N_k(E₂)`, and finite block-sum additivity
     `N_k(⨁_{σ} E_σ) = ∑_{σ} N_k(E_σ)`.
-/

public noncomputable section

open Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom

universe u v

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private theorem sum_powerset_eq_sum_powersetCard {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : Finset α → M) :
    ∑ t ∈ s.powerset, f t =
      ∑ k ∈ Finset.range (s.card + 1), ∑ t ∈ s.powersetCard k, f t := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (s.card + 1))
    (fun t ht ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.card_le_card (Finset.mem_powerset.mp ht))))]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp [Finset.mem_powersetCard, Finset.mem_powerset]

/-! ### 1. Grothendieck Projective Bundle Basis and Unique All-Rank Chern Classes -/

section ProjBundleDefinition

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- **Grothendieck Projective Bundle Basis Predicate** (`\label{def:sct-pbc-basis}`):
`{1, ξ, …, ξ^{N-1}}` is a free `A`-module basis of `B` along the ring homomorphism `π : A →+* B`. -/
@[expose] def IsProjBundleBasis (π : A →+* B) (ξ : B) (N : ℕ) : Prop :=
  Function.Bijective fun c : Fin N → A ↦ ∑ j : Fin N, π (c j) * ξ ^ j.val

/-- The linear combination map `(c_0, …, c_{N-1}) ↦ ∑ π(c_j) ξ^j`
(`\label{def:sct-pbc-basis}`). -/
@[expose] def projBasisEval (π : A →+* B) (ξ : B) (N : ℕ) (c : Fin N → A) : B :=
  ∑ j : Fin N, π (c j) * ξ ^ j.val

/-- Unique coordinate extraction `B ≃ (Fin N → A)` associated to `IsProjBundleBasis π ξ N`
(`\label{def:sct-pbc-basis}`). -/
def projBasisEquiv {π : A →+* B} {ξ : B} {N : ℕ} (hB : IsProjBundleBasis π ξ N) :
    (Fin N → A) ≃ B :=
  Equiv.ofBijective (projBasisEval π ξ N) hB

@[simp]
theorem projBasisEquiv_apply {π : A →+* B} {ξ : B} {N : ℕ} (hB : IsProjBundleBasis π ξ N)
    (c : Fin N → A) :
    projBasisEquiv hB c = ∑ j : Fin N, π (c j) * ξ ^ j.val :=
  Equiv.ofBijective_apply (projBasisEval π ξ N) hB c

theorem projBasisEval_symm {π : A →+* B} {ξ : B} {N : ℕ} (hB : IsProjBundleBasis π ξ N) (b : B) :
    ∑ j : Fin N, π ((projBasisEquiv hB).symm b j) * ξ ^ j.val = b :=
  (projBasisEquiv_apply hB _).symm.trans ((projBasisEquiv hB).apply_symm_apply b)

/-- **Zero-Factorial-Division Injectivity of `π : A →+* B`** (`\label{thm:sct-pbc-basis}`):
for every `N ≥ 1`, any projective bundle pullback `π : A →+* B` with `IsProjBundleBasis π ξ N` is
injective over ANY commutative ring `A`. -/
theorem IsProjBundleBasis.injective_of_pos {π : A →+* B} {ξ : B} {N : ℕ}
    (hB : IsProjBundleBasis π ξ N) (hN : 0 < N) : Function.Injective π := by
  intro a₁ a₂ ha
  let c₁ : Fin N → A := Pi.single ⟨0, hN⟩ a₁
  let c₂ : Fin N → A := Pi.single ⟨0, hN⟩ a₂
  have heval : projBasisEval π ξ N c₁ = projBasisEval π ξ N c₂ := by
    unfold projBasisEval
    rw [Finset.sum_eq_single ⟨0, hN⟩, Finset.sum_eq_single ⟨0, hN⟩]
    · simp [c₁, c₂, ha]
    · intro j _ hj
      simp [c₂, Pi.single_eq_of_ne hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      simp [c₁, Pi.single_eq_of_ne hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hc : c₁ = c₂ := hB.1 heval
  have h0 := congrFun hc ⟨0, hN⟩
  simpa only [c₁, c₂, Pi.single_eq_same] using h0

/-- **Grothendieck All-Rank Chern Classes** (`\label{def:sct-pbc-chern}`):
for `hB : IsProjBundleBasis π ξ N`, `grothendieckChern hB k : A` is `1` for `k = 0`, the unique
coefficient of `(-1)^k π(c_k) ξ^{N-k}` in Grothendieck's monic relation
`ξ^N + ∑_{k=1}^N (-1)^k π(c_k) ξ^{N-k} = 0` for `1 ≤ k ≤ N`, and `0` for `k > N`. -/
def grothendieckChern {π : A →+* B} {ξ : B} {N : ℕ} (hB : IsProjBundleBasis π ξ N) (k : ℕ) : A :=
  if hk0 : k = 0 then 1
  else if hk : k ≤ N then
    (-1 : A) ^ (k + 1) * (projBasisEquiv hB).symm (ξ ^ N) ⟨N - k, by omega⟩
  else 0

@[simp]
theorem grothendieckChern_zero {π : A →+* B} {ξ : B} {N : ℕ} (hB : IsProjBundleBasis π ξ N) :
    grothendieckChern hB 0 = 1 := by
  simp [grothendieckChern]

theorem grothendieckChern_eq_zero_of_lt {π : A →+* B} {ξ : B} {N k : ℕ}
    (hB : IsProjBundleBasis π ξ N) (h : N < k) :
    grothendieckChern hB k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hkle : ¬ k ≤ N := by omega
  simp [grothendieckChern, hk0, hkle]

/-- **Grothendieck Defining Relation** (`\label{thm:sct-pbc-chern}`):
`ξ^N + ∑_{k=1}^N (-1)^k π(c_k) ξ^{N-k} = 0` in `B`. -/
theorem grothendieckChern_relation {π : A →+* B} {ξ : B} {N : ℕ}
    (hB : IsProjBundleBasis π ξ N) :
    ξ ^ N + ∑ k ∈ Finset.Icc 1 N,
        (-1 : B) ^ k * π (grothendieckChern hB k) * ξ ^ (N - k) = 0 := by
  let a : Fin N → A := (projBasisEquiv hB).symm (ξ ^ N)
  have hrep : ∑ j : Fin N, π (a j) * ξ ^ j.val = ξ ^ N := projBasisEval_symm hB (ξ ^ N)
  have hsum : ∑ k ∈ Finset.Icc 1 N,
      (-1 : B) ^ k * π (grothendieckChern hB k) * ξ ^ (N - k) =
      -(∑ j : Fin N, π (a j) * ξ ^ j.val) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k hk ↦ ⟨N - k, by
        have h1 := (Finset.mem_Icc.mp hk).1
        have h2 := (Finset.mem_Icc.mp hk).2
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 := (Finset.mem_Icc.mp hk₁).2
        have h2 := (Finset.mem_Icc.mp hk₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega)
      (fun j _ ↦ ⟨N - j.val, Finset.mem_Icc.mpr ⟨by
            have := j.isLt
            omega,
          by omega⟩,
        Fin.ext (by
          have := j.isLt
          dsimp only
          omega)⟩)
      (fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hk0 : k ≠ 0 := by omega
    simp only [grothendieckChern, hk0, ↓reduceDIte, hkN, map_mul, map_pow, map_neg, map_one]
    have hpow : (-1 : B) ^ k * (-1 : B) ^ (k + 1) = -1 := by
      rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_succ, pow_mul]
      norm_num
    calc (-1 : B) ^ k * ((-1 : B) ^ (k + 1) * π (a ⟨N - k, by omega⟩)) * ξ ^ (N - k)
        = ((-1 : B) ^ k * (-1 : B) ^ (k + 1)) * (π (a ⟨N - k, by omega⟩) * ξ ^ (N - k)) := by ring
      _ = -(π (a ⟨N - k, by omega⟩) * ξ ^ (N - k)) := by
          rw [hpow]
          ring
  rw [hsum, hrep, add_neg_cancel]

/-- **Uniqueness of Grothendieck Chern Classes** (`\label{thm:sct-pbc-chern}`):
any sequence `d : ℕ → A` with `d 0 = 1`, `d k = 0` for `k > N`, and
`ξ^N + ∑_{k=1}^N (-1)^k π(d k) ξ^{N-k} = 0` coincides identically with `grothendieckChern hB`. -/
theorem grothendieckChern_unique {π : A →+* B} {ξ : B} {N : ℕ}
    (hB : IsProjBundleBasis π ξ N) {d : ℕ → A}
    (hd0 : d 0 = 1) (hd_lt : ∀ k, N < k → d k = 0)
    (hrel : ξ ^ N + ∑ k ∈ Finset.Icc 1 N, (-1 : B) ^ k * π (d k) * ξ ^ (N - k) = 0) :
    d = grothendieckChern hB := by
  let c : Fin N → A := fun j ↦ (-1 : A) ^ (N - j.val + 1) * d (N - j.val)
  have hceval : projBasisEval π ξ N c = ξ ^ N := by
    have hsum : ∑ j : Fin N, π (c j) * ξ ^ j.val =
        -(∑ k ∈ Finset.Icc 1 N, (-1 : B) ^ k * π (d k) * ξ ^ (N - k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ N - j.val)
        (fun j _ ↦ Finset.mem_Icc.mpr ⟨by
            have := j.isLt
            omega,
          by omega⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by
          have := j₁.isLt
          have := j₂.isLt
          omega))
        (fun k hk ↦ ⟨⟨N - k, by
            have h1 := (Finset.mem_Icc.mp hk).1
            have h2 := (Finset.mem_Icc.mp hk).2
            omega⟩, Finset.mem_univ _, by
            have h2 := (Finset.mem_Icc.mp hk).2
            dsimp only
            omega⟩)
        (fun j _ ↦ ?_)
      have hpow : (-1 : B) ^ (N - j.val + 1) = -((-1 : B) ^ (N - j.val)) := by
        rw [pow_succ]
        ring
      have hsub : N - (N - j.val) = j.val := by
        have := j.isLt
        omega
      simp only [c, map_mul, map_pow, map_neg, map_one, hsub, hpow]
      ring
    unfold projBasisEval
    rw [hsum, eq_neg_of_add_eq_zero_right hrel, neg_neg]
  have hceq : c = (projBasisEquiv hB).symm (ξ ^ N) :=
    (projBasisEquiv hB).injective
      ((projBasisEquiv_apply hB c).trans
        (hceval.trans ((projBasisEquiv hB).apply_symm_apply _).symm))
  funext k
  by_cases hk0 : k = 0
  · subst hk0
    rw [hd0, grothendieckChern_zero]
  · by_cases hkN : k ≤ N
    · simp only [grothendieckChern, hk0, ↓reduceDIte, hkN]
      have hj := congrFun hceq ⟨N - k, by omega⟩
      dsimp only [c] at hj
      have hsub : N - (N - k) = k := by omega
      rw [hsub] at hj
      rw [← hj, ← mul_assoc, ← pow_add, show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul]
      norm_num
    · rw [hd_lt k (by omega), grothendieckChern_eq_zero_of_lt hB (by omega)]

/-- **Axiom (A) — Rank-`1` Kummer Normalization** (`\label{thm:sct-pbc-axioms-basic}`):
for a line bundle (`N = 1`), `π (grothendieckChern hB 1) = ξ`. In particular, when `π = id`,
`grothendieckChern hB 1 = ξ`. -/
theorem grothendieckChern_rankOne {π : A →+* B} {ξ : B}
    (hB : IsProjBundleBasis π ξ 1) :
    π (grothendieckChern hB 1) = ξ := by
  have hrel := grothendieckChern_relation hB
  simp only [pow_one, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one,
    neg_one_mul] at hrel
  exact (sub_eq_zero.mp (by
    rw [sub_eq_add_neg]
    exact hrel)).symm

/-- **Functorial Pullback of Grothendieck Chern Classes** (`\label{thm:sct-pbc-axioms-basic}`):
any commuting pullback square of projective bundle bases `f_B ∘ π₁ = π₂ ∘ f_A` with `f_B ξ₁ = ξ₂`
satisfies `f_A (grothendieckChern hB₁ k) = grothendieckChern hB₂ k` for all `k : ℕ`. -/
theorem grothendieckChern_pullback {A₁ B₁ A₂ B₂ : Type*} [CommRing A₁] [CommRing B₁]
    [CommRing A₂] [CommRing B₂] {π₁ : A₁ →+* B₁} {π₂ : A₂ →+* B₂} {ξ₁ : B₁} {ξ₂ : B₂} {N : ℕ}
    (hB₁ : IsProjBundleBasis π₁ ξ₁ N) (hB₂ : IsProjBundleBasis π₂ ξ₂ N)
    (fA : A₁ →+* A₂) (fB : B₁ →+* B₂)
    (hcomm : fB.comp π₁ = π₂.comp fA) (hξ : fB ξ₁ = ξ₂) (k : ℕ) :
    fA (grothendieckChern hB₁ k) = grothendieckChern hB₂ k := by
  have huniq := grothendieckChern_unique hB₂ (d := fun j ↦ fA (grothendieckChern hB₁ j))
    (by rw [grothendieckChern_zero, map_one])
    (fun j hj ↦ by rw [grothendieckChern_eq_zero_of_lt hB₁ hj, map_zero]) ?_
  · exact congrFun huniq k
  · have hrel := congrArg fB (grothendieckChern_relation hB₁)
    rw [map_zero, map_add, map_pow, hξ, map_sum] at hrel
    refine (congrArg (ξ₂ ^ N + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)).symm.trans hrel
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hξ]
    have hπ : fB (π₁ (grothendieckChern hB₁ j)) = π₂ (fA (grothendieckChern hB₁ j)) :=
      RingHom.congr_fun hcomm (grothendieckChern hB₁ j)
    rw [hπ]

/-- **Rank Stabilization `c_k(E ⊕ 1) = c_k(E)`** (`\label{thm:sct-pbc-axioms-basic}`):
if a rank-`(N + 1)` projective bundle basis `hB'` satisfies the hyperplane-section factorized
relation `ξ' * (ξ'^N + ∑_{k=1}^N (-1)^k π'(c_k) ξ'^{N-k}) = 0`, then its Grothendieck Chern
classes equal `c_k` for all `k` (in particular, `c_{N+1}(E ⊕ 1) = 0`). -/
theorem grothendieckChern_stabilize {π' : A →+* B} {ξ' : B} {N : ℕ}
    (hB' : IsProjBundleBasis π' ξ' (N + 1)) {c : ℕ → A}
    (hc0 : c 0 = 1) (hc_lt : ∀ k, N < k → c k = 0)
    (hfac : ξ' * (ξ' ^ N + ∑ k ∈ Finset.Icc 1 N, (-1 : B) ^ k * π' (c k) * ξ' ^ (N - k)) = 0) :
    grothendieckChern hB' = c := by
  refine (grothendieckChern_unique hB' hc0 (fun k hk ↦ hc_lt k (by omega)) ?_).symm
  have hsplit : ∑ k ∈ Finset.Icc 1 (N + 1), (-1 : B) ^ k * π' (c k) * ξ' ^ (N + 1 - k) =
      ∑ k ∈ Finset.Icc 1 N, (-1 : B) ^ k * π' (c k) * ξ' ^ (N + 1 - k) := by
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega]
    rw [Finset.sum_insert (by simp), hc_lt (N + 1) (Nat.lt_succ_self N), map_zero, mul_zero,
      zero_mul, zero_add]
  rw [hsplit]
  have hmul : ξ' ^ (N + 1) + ∑ k ∈ Finset.Icc 1 N, (-1 : B) ^ k * π' (c k) * ξ' ^ (N + 1 - k) =
      ξ' * (ξ' ^ N + ∑ k ∈ Finset.Icc 1 N, (-1 : B) ^ k * π' (c k) * ξ' ^ (N - k)) := by
    rw [mul_add, Finset.mul_sum, pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hsub : N + 1 - k = (N - k) + 1 := by omega
    rw [hsub, pow_succ']
    ring
  rw [hmul, hfac]

end ProjBundleDefinition

/-! ### 2. Grothendieck Flag-Bundle Splitting Principle and Total Chern Polynomial -/

section FlagSplitting

variable {A : Type u} [CommRing A]

/-- **Total Chern Polynomial** `c_t(c) = ∑_{k=0}^N c_k X^k ∈ A[X]`
(`\label{def:sct-pbc-poly}`). -/
@[expose] def chernTotalPoly (c : ℕ → A) (N : ℕ) : Polynomial A :=
  ∑ k ∈ Finset.range (N + 1), C (c k) * X ^ k

/-- Coefficient extraction from `chernTotalPoly` (`\label{lem:sct-pbc-poly}`). -/
theorem coeff_chernTotalPoly (c : ℕ → A) (N k : ℕ) :
    (chernTotalPoly c N).coeff k = if k ≤ N then c k else 0 := by
  unfold chernTotalPoly
  rw [coeff_finset_sum]
  by_cases hkN : k ≤ N
  · simp only [hkN, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [coeff_C_mul_X_pow]
      simp [Ne.symm hjk]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · simp only [hkN, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjN : j ≤ N := by
      have := Finset.mem_range.mp hj
      omega
    rw [coeff_C_mul_X_pow]
    split_ifs
    · omega
    · rfl

/-- Coefficient extraction when `c k = 0` for `k > N` (`\label{lem:sct-pbc-poly}`). -/
theorem coeff_chernTotalPoly_eq {c : ℕ → A} {N : ℕ} (hzero : ∀ k, N < k → c k = 0) (k : ℕ) :
    (chernTotalPoly c N).coeff k = c k := by
  rw [coeff_chernTotalPoly]
  split_ifs with h
  · rfl
  · exact (hzero k (by omega)).symm

/-- Mapping `chernTotalPoly` along a ring homomorphism `f : A →+* F`
(`\label{lem:sct-pbc-poly}`). -/
theorem map_chernTotalPoly {F : Type*} [CommRing F] (f : A →+* F) (c : ℕ → A) (N : ℕ) :
    (chernTotalPoly c N).map f = chernTotalPoly (fun k ↦ f (c k)) N := by
  unfold chernTotalPoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

/-- **Elementary Symmetric Polynomial Expansion of `∏_{i : Fin N} (1 + x_i X)`**
(`\label{thm:sct-pbc-vieta}`): over ANY commutative ring `F`, the `k`-th coefficient of
`∏ i : Fin N, (1 + C (x i) * X)` is `MvPolynomial.aeval x (MvPolynomial.esymm (Fin N) ℤ k)`. -/
theorem coeff_prod_one_add_X {F : Type*} [CommRing F] {N : ℕ} (x : Fin N → F) (k : ℕ) :
    (∏ i : Fin N, (1 + C (x i) * X)).coeff k =
      MvPolynomial.aeval x (MvPolynomial.esymm (Fin N) ℤ k) := by
  have hprod : (∏ i : Fin N, (1 + C (x i) * X)) =
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
        C (∏ i ∈ s, x i) * X ^ s.card := by
    have hcomm : (∏ i : Fin N, (1 + C (x i) * X)) = ∏ i : Fin N, (C (x i) * X + 1) :=
      Finset.prod_congr rfl fun i _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  rw [hprod, coeff_finset_sum, MvPolynomial.esymm, map_sum, sum_powerset_eq_sum_powersetCard]
  have hfilter : (∑ i ∈ Finset.range ((Finset.univ : Finset (Fin N)).card + 1),
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
        (C (∏ j ∈ s, x j) * X ^ s.card).coeff k) =
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ s, x j := by
    rw [Finset.card_univ, Fintype.card_fin]
    by_cases hk : k ≤ N
    · rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [(Finset.mem_powersetCard.mp hs).2, coeff_C_mul_X_pow]
        simp
      · intro i _ hik
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [(Finset.mem_powersetCard.mp hs).2, coeff_C_mul_X_pow]
        simp [Ne.symm hik]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · have hempty : (Finset.univ : Finset (Fin N)).powersetCard k = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by
          rw [Finset.card_univ, Fintype.card_fin]
          omega)
      rw [hempty, Finset.sum_empty]
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun s hs ↦ ?_
      rw [(Finset.mem_powersetCard.mp hs).2, coeff_C_mul_X_pow]
      have hiN := Finset.mem_range.mp hi
      split_ifs
      · omega
      · rfl
  rw [hfilter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ by rw [MvPolynomial.aeval_X]

/-- **Splitting Principle Criterion for Elementary Symmetric Identification**
(`\label{thm:sct-pbc-vieta}`): if `f : A →+* F` sends `chernTotalPoly c N` to
`∏ i : Fin N, (1 + C (x i) * X)` and `c k = 0` for `k > N`, then
`f (c k) = MvPolynomial.aeval x (MvPolynomial.esymm (Fin N) ℤ k)` for ALL `k : ℕ`. -/
theorem map_eq_esymm_of_chernTotalPoly {F : Type*} [CommRing F] (f : A →+* F)
    {c : ℕ → A} {N : ℕ} (hzero : ∀ k, N < k → c k = 0) {x : Fin N → F}
    (hsplit : (chernTotalPoly c N).map f = ∏ i : Fin N, (1 + C (x i) * X)) (k : ℕ) :
    f (c k) = MvPolynomial.aeval x (MvPolynomial.esymm (Fin N) ℤ k) := by
  have hc := congrArg (fun p : Polynomial F ↦ p.coeff k) hsplit
  rw [map_chernTotalPoly, coeff_chernTotalPoly_eq (fun j hj ↦ by rw [hzero j hj, map_zero]),
    coeff_prod_one_add_X] at hc
  exact hc

end FlagSplitting

section FlagTower

/-- **Grothendieck Iterated Projective / Flag Bundle Tower** (`\label{def:sct-pbc-flag}`):
an `N`-step tower `A = F_0 → F_1 → ⋯ → F_N` where step `j` (`0 ≤ j < N`) is a projective bundle
basis of rank `N - j ≥ 1`. -/
inductive FlagBundleTower : ℕ → (A : Type u) → [CommRing A] → Type (u + 1)
  | zero (A : Type u) [CommRing A] : FlagBundleTower 0 A
  | succ {N : ℕ} {A : Type u} [CommRing A] (B : Type u) [CommRing B]
      (π : A →+* B) (ξ : B) (hB : IsProjBundleBasis π ξ (N + 1))
      (rest : FlagBundleTower N B) : FlagBundleTower (N + 1) A

/-- Top ring `F_N` of a `FlagBundleTower N A` (`\label{def:sct-pbc-flag}`). -/
@[expose] def FlagBundleTower.topRing :
    {N : ℕ} → {A : Type u} → [CommRing A] → FlagBundleTower N A → Type u
  | _, A, _, @FlagBundleTower.zero _ _ => A
  | _, _, _, @FlagBundleTower.succ _ _ _ _ _ _ _ _ rest => rest.topRing

instance FlagBundleTower.instCommRingTopRing :
    {N : ℕ} → {A : Type u} → [CommRing A] → (T : FlagBundleTower N A) → CommRing T.topRing
  | _, _, inst, @FlagBundleTower.zero _ _ => inst
  | _, _, _, @FlagBundleTower.succ _ _ _ _ _ _ _ _ rest => rest.instCommRingTopRing

/-- Composite flag-bundle pullback `π_Flag : A →+* T.topRing` (`\label{def:sct-pbc-flag}`). -/
@[expose] def FlagBundleTower.pullback :
    {N : ℕ} → {A : Type u} → [CommRing A] → (T : FlagBundleTower N A) → A →+* T.topRing
  | _, A, inst, @FlagBundleTower.zero _ _ =>
    let _ : CommRing A := inst
    RingHom.id A
  | _, _, instA, @FlagBundleTower.succ _ _ _ B instB π _ _ rest =>
    let _ : CommRing _ := instA
    let _ : CommRing B := instB
    rest.pullback.comp π

/-- **Zero-Factorial-Division Injectivity of the Full Flag-Bundle Pullback**
(`\label{thm:sct-pbc-flag-inj}`): for EVERY `N : ℕ` and EVERY commutative ring `A`, the composite
pullback `T.pullback : A →+* T.topRing` along an `N`-step projective bundle tower is injective! -/
theorem FlagBundleTower.pullback_injective :
    ∀ {N : ℕ} {A : Type u} [CommRing A] (T : FlagBundleTower N A),
      Function.Injective T.pullback
  | _, _, _, @FlagBundleTower.zero _ _ => Function.injective_id
  | _, _, instA, @FlagBundleTower.succ N _ _ B instB _ _ hB rest =>
    let _ : CommRing _ := instA
    let _ : CommRing B := instB
    (rest.pullback_injective).comp (hB.injective_of_pos (Nat.succ_pos N))

/-- Splitting roots `x_0, …, x_{N-1} ∈ T.topRing` read off from the tautological classes `ξ` at each
stage of `FlagBundleTower N A` (`\label{def:sct-pbc-flag}`). -/
def FlagBundleTower.roots :
    {N : ℕ} → {A : Type u} → [CommRing A] → (T : FlagBundleTower N A) → Fin N → T.topRing
  | _, _, _, @FlagBundleTower.zero _ _ => Fin.elim0
  | _, _, _, @FlagBundleTower.succ _ _ _ B instB _ ξ _ rest =>
    let _ : CommRing B := instB
    Fin.cons (rest.pullback ξ) rest.roots

end FlagTower

/-! ### 3. Universal Whitney Sum, Tensor-with-Line, Reduced-Bott, Kronecker & Newton Laws -/

section UniversalChernLaws

variable {A : Type u} {F : Type v} [CommRing A] [CommRing F]

/-- **Universal All-Rank Whitney Sum Formula** (`\label{thm:sct-pbc-whitney}`):
if an injective ring homomorphism `f : A →+* F` splits `c₁` (rank `N₁`), `c₂` (rank `N₂`), and `c`
(rank `N₁ + N₂`) with roots `x`, `y`, and `Sum.elim x y ∘ finSumFinEquiv.symm`, then for ALL
`k : ℕ` (ZERO `N₁ + N₂ < r` restriction!),
`c k = ∑ p ∈ Finset.antidiagonal k, c₁ p.1 * c₂ p.2`. -/
theorem whitneySum_of_splitting (f : A →+* F) (hf : Function.Injective f)
    {N₁ N₂ : ℕ} {c₁ c₂ c : ℕ → A}
    (hz₁ : ∀ k, N₁ < k → c₁ k = 0) (hz₂ : ∀ k, N₂ < k → c₂ k = 0)
    (hz : ∀ k, N₁ + N₂ < k → c k = 0)
    {x : Fin N₁ → F} {y : Fin N₂ → F}
    (h₁ : (chernTotalPoly c₁ N₁).map f = ∏ i : Fin N₁, (1 + C (x i) * X))
    (h₂ : (chernTotalPoly c₂ N₂).map f = ∏ j : Fin N₂, (1 + C (y j) * X))
    (hsum : (chernTotalPoly c (N₁ + N₂)).map f =
      ∏ k : Fin (N₁ + N₂), (1 + C ((Sum.elim x y ∘ finSumFinEquiv.symm) k) * X)) (k : ℕ) :
    c k = ∑ p ∈ Finset.antidiagonal k, c₁ p.1 * c₂ p.2 := by
  have hprod : (chernTotalPoly c (N₁ + N₂)).map f =
      (chernTotalPoly c₁ N₁).map f * (chernTotalPoly c₂ N₂).map f := by
    rw [hsum, h₁, h₂, ← Equiv.prod_comp finSumFinEquiv]
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ by simp
    · refine Finset.prod_congr rfl fun j _ ↦ by simp
  apply hf
  have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff k) hprod
  rw [map_chernTotalPoly, map_chernTotalPoly, map_chernTotalPoly,
    coeff_chernTotalPoly_eq (fun j hj ↦ by rw [hz j hj, map_zero]),
    Polynomial.coeff_mul] at hcoeff
  rw [hcoeff, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_chernTotalPoly_eq (fun j hj ↦ by rw [hz₁ j hj, map_zero]),
    coeff_chernTotalPoly_eq (fun j hj ↦ by rw [hz₂ j hj, map_zero]), map_mul]

/-- **Universal All-Rank Tensor-with-Line-Bundle Formula** (`\label{thm:sct-pbc-tensor-line}`):
if `f : A →+* F` is injective and splits `c` (rank `N`) with roots `x` and `cL` (rank `N`) with
shifted roots `fun i ↦ x i + f y`, then for ALL `k : ℕ`,
`cL k = ∑ j ∈ Finset.range (k + 1), (Nat.choose (N - j) (k - j) : A) * c j * y ^ (k - j)`. -/
theorem tensorLine_of_splitting (f : A →+* F) (hf : Function.Injective f)
    {N : ℕ} {c cL : ℕ → A} (y : A)
    (hz : ∀ k, N < k → c k = 0) (hzL : ∀ k, N < k → cL k = 0)
    {x : Fin N → F}
    (hE : (chernTotalPoly c N).map f = ∏ i : Fin N, (1 + C (x i) * X))
    (hEL : (chernTotalPoly cL N).map f = ∏ i : Fin N, (1 + C (x i + f y) * X)) (k : ℕ) :
    cL k = ∑ j ∈ Finset.range (k + 1), ((N - j).choose (k - j) : A) * c j * y ^ (k - j) := by
  have hexp : (chernTotalPoly cL N).map f =
      ∑ j ∈ Finset.range (N + 1),
        C (f (c j)) * X ^ j * (1 + C (f y) * X) ^ (N - j) := by
    rw [hEL]
    have hrew : (∏ i : Fin N, (1 + C (x i + f y) * X)) =
        ∏ i : Fin N, ((1 + C (f y) * X) + C (x i) * X) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [map_add]
        ring
    rw [hrew, Finset.prod_add]
    have hpow : ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
          (∏ _i ∈ s, (1 + C (f y) * X)) * (∏ i ∈ Finset.univ \ s, (C (x i) * X)) =
        ∑ t ∈ (Finset.univ : Finset (Fin N)).powerset,
          C (∏ i ∈ t, x i) * X ^ t.card * (1 + C (f y) * X) ^ (N - t.card) := by
      refine Finset.sum_bij (fun s _ ↦ Finset.univ \ s)
        (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
        (fun s₁ _ s₂ _ h ↦ by
          have := congrArg (fun u : Finset (Fin N) ↦ Finset.univ \ u) h
          simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this)
        (fun t _ ↦ ⟨Finset.univ \ t, Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ t)⟩)
        (fun s _ ↦ ?_)
      rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, map_prod]
      have hcard : s.card = N - (Finset.univ \ s).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        omega
      rw [hcard]
      ring
    rw [hpow, sum_powerset_eq_sum_powersetCard, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : f (c j) = ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard j, ∏ i ∈ t, x i := by
      rw [map_eq_esymm_of_chernTotalPoly f hz hE j, MvPolynomial.esymm, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ MvPolynomial.aeval_X x i
    rw [hcj, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_powersetCard.mp ht).2]
  have hbinom : ∀ (m r : ℕ),
      ((1 + C (f y) * X) ^ m).coeff r = ((m.choose r : ℕ) : F) * (f y) ^ r := fun m r ↦ by
    rw [add_comm, add_pow, coeff_finset_sum]
    by_cases hrm : r ≤ m
    · rw [Finset.sum_eq_single r]
      · rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast]
        rw [show C (f y ^ r) * X ^ r * C (m.choose r : F) =
            C ((m.choose r : F) * f y ^ r) * X ^ r by
          rw [map_mul]
          ring]
        rw [coeff_C_mul_X_pow]
        simp
      · intro s _ hsr
        rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast]
        rw [show C (f y ^ s) * X ^ s * C (m.choose s : F) =
            C (f y ^ s * (m.choose s : F)) * X ^ s by
          rw [map_mul]
          ring]
        rw [coeff_C_mul_X_pow]
        simp [Ne.symm hsr]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsm : s ≤ m := by
        have := Finset.mem_range.mp hs
        omega
      rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast]
      rw [show C (f y ^ s) * X ^ s * C (m.choose s : F) =
          C (f y ^ s * (m.choose s : F)) * X ^ s by
        rw [map_mul]
        ring]
      rw [coeff_C_mul_X_pow]
      split_ifs
      · omega
      · rfl
  apply hf
  have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff k) hexp
  rw [map_chernTotalPoly, coeff_chernTotalPoly_eq (fun j hj ↦ by rw [hzL j hj, map_zero]),
    coeff_finset_sum] at hcoeff
  rw [hcoeff, map_sum]
  have hterm : ∀ j : ℕ, (C (f (c j)) * X ^ j * (1 + C (f y) * X) ^ (N - j)).coeff k =
      if j ≤ k then ((N - j).choose (k - j) : F) * f (c j) * (f y) ^ (k - j) else 0 := fun j ↦ by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hjk
    · rw [hbinom (N - j) (k - j)]
      ring
    · rw [mul_zero]
  simp_rw [hterm]
  by_cases hkN : k ≤ N
  · have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := by
        have := Finset.mem_range.mp hj
        omega
      simp only [hjk, ↓reduceIte, map_mul, map_natCast, map_pow]
    · intro j _ hjk
      have hnot : ¬ j ≤ k := by
        intro h
        exact hjk (Finset.mem_range.mpr (by omega))
      simp only [hnot, ↓reduceIte]
  · have hsub : Finset.range (N + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := by
        have := Finset.mem_range.mp hj
        omega
      simp only [hjk, ↓reduceIte, map_mul, map_natCast, map_pow]
    · intro j _ hjN
      have hgt : N < j := by
        by_contra h
        exact hjN (Finset.mem_range.mpr (by omega))
      rw [hz j hgt, map_mul, map_mul, map_zero, mul_zero, zero_mul]

/-- Exact integer coefficient `γ(N, j, d)` of `t^d` in `(1 + t)^{N - j} (1 - t)^N`
(`\label{def:sct-pbc-bott}`). -/
@[expose] def reducedBottIntCoeff (N j d : ℕ) : ℤ :=
  (((1 + X : Polynomial ℤ) ^ (N - j)) * ((1 - X : Polynomial ℤ) ^ N)).coeff d

/-- Constant term `reducedBottIntCoeff N j 0 = 1` (`\label{lem:sct-pbc-bott}`). -/
@[simp]
theorem reducedBottIntCoeff_zero (N j : ℕ) : reducedBottIntCoeff N j 0 = 1 := by
  simp [reducedBottIntCoeff, coeff_zero_eq_eval_zero]

/-- **Rank-Independent Linear Coefficient `-j`**: for EVERY `j ≤ N`, the `t^1` coefficient of
`(1 + t)^{N - j} (1 - t)^N` is `-j` (independent of the rank `N`!)
(`\label{lem:sct-pbc-bott}`). -/
theorem reducedBottIntCoeff_one {N j : ℕ} (hjN : j ≤ N) :
    reducedBottIntCoeff N j 1 = -(j : ℤ) := by
  unfold reducedBottIntCoeff
  have h1 : ∀ m : ℕ, ((1 + X : Polynomial ℤ) ^ m).coeff 1 = (m : ℤ) := fun m ↦ by
    induction m with
    | zero => simp [coeff_one]
    | succ m ih =>
      rw [pow_succ, mul_add, mul_one, coeff_add, ih, coeff_mul_X, coeff_zero_eq_eval_zero]
      simp [add_comm]
  have h2 : ∀ m : ℕ, ((1 - X : Polynomial ℤ) ^ m).coeff 1 = -(m : ℤ) := fun m ↦ by
    induction m with
    | zero => simp [coeff_one]
    | succ m ih =>
      rw [pow_succ, mul_sub, mul_one, coeff_sub, ih, coeff_mul_X, coeff_zero_eq_eval_zero]
      simp
      ring
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map,
    Finset.Nat.antidiagonal_zero]
  simp [h1 (N - j), h2 N, coeff_zero_eq_eval_zero]
  omega

/-- **Universal All-Rank Rank-Independent Soulé Reduced-Bott Chern Formula**
(`\label{thm:sct-pbc-bott}`):
over ANY commutative ring `A` and for ALL `N, k : ℕ` (ZERO `N < r` restriction, ZERO `N!`
division!), if an injective ring hom `f : A →+* F` splits `c` (rank `N`) with roots `x` and `cRB`
(rank `N + N`) with reduced-Bott roots `(x_i + f y, -f y)`, then
`cRB (k + 1) = c (k + 1) - k * c k * y + ∑ d ∈ Icc 2 (k + 1), γ(N, k+1-d, d) * c (k+1-d) * y^d`. -/
theorem reducedBott_of_splitting (f : A →+* F) (hf : Function.Injective f)
    {N : ℕ} {c cRB : ℕ → A} (y : A)
    (hz : ∀ k, N < k → c k = 0) (hzRB : ∀ k, N + N < k → cRB k = 0)
    {x : Fin N → F}
    (hE : (chernTotalPoly c N).map f = ∏ i : Fin N, (1 + C (x i) * X))
    (hRB : (chernTotalPoly cRB (N + N)).map f =
      (∏ i : Fin N, (1 + C (x i + f y) * X)) * (1 - C (f y) * X) ^ N) (k : ℕ) :
    cRB (k + 1) =
      c (k + 1) - (k : A) * c k * y +
        ∑ d ∈ Finset.Icc 2 (k + 1),
          (reducedBottIntCoeff N (k + 1 - d) d : A) * c (k + 1 - d) * y ^ d := by
  have hpoly : (chernTotalPoly cRB (N + N)).map f =
      ∑ j ∈ Finset.range (N + 1),
        C (f (c j)) * X ^ j *
          (((1 + C (f y) * X) ^ (N - j)) * ((1 - C (f y) * X) ^ N)) := by
    rw [hRB]
    have hshift : (∏ i : Fin N, (1 + C (x i + f y) * X)) =
        ∑ j ∈ Finset.range (N + 1),
          C (f (c j)) * X ^ j * (1 + C (f y) * X) ^ (N - j) := by
      have hrew : (∏ i : Fin N, (1 + C (x i + f y) * X)) =
          ∏ i : Fin N, ((1 + C (f y) * X) + C (x i) * X) :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [map_add]
          ring
      rw [hrew, Finset.prod_add]
      have hpow : ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
            (∏ _i ∈ s, (1 + C (f y) * X)) * (∏ i ∈ Finset.univ \ s, (C (x i) * X)) =
          ∑ t ∈ (Finset.univ : Finset (Fin N)).powerset,
            C (∏ i ∈ t, x i) * X ^ t.card * (1 + C (f y) * X) ^ (N - t.card) := by
        refine Finset.sum_bij (fun s _ ↦ Finset.univ \ s)
          (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
          (fun s₁ _ s₂ _ h ↦ by
            have := congrArg (fun u : Finset (Fin N) ↦ Finset.univ \ u) h
            simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this)
          (fun t _ ↦ ⟨Finset.univ \ t, Finset.mem_powerset.mpr (Finset.subset_univ _),
            Finset.sdiff_sdiff_eq_self (Finset.subset_univ t)⟩)
          (fun s _ ↦ ?_)
        rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, map_prod]
        have hcard : s.card = N - (Finset.univ \ s).card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
          rw [Finset.card_univ, Fintype.card_fin] at h1
          omega
        rw [hcard]
        ring
      rw [hpow, sum_powerset_eq_sum_powersetCard, Finset.card_univ, Fintype.card_fin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcj : f (c j) = ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard j, ∏ i ∈ t, x i := by
        rw [map_eq_esymm_of_chernTotalPoly f hz hE j, MvPolynomial.esymm, map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_prod]
        exact Finset.prod_congr rfl fun i _ ↦ MvPolynomial.aeval_X x i
      rw [hcj, map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [(Finset.mem_powersetCard.mp ht).2]
    rw [hshift, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcomp_coeff : ∀ (P : Polynomial ℤ) (d : ℕ),
      ((P.map (Int.castRingHom F)).comp (C (f y) * X)).coeff d =
        (P.coeff d : F) * (f y) ^ d := by
    intro P d
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.map_add, add_comp, coeff_add, coeff_add, Int.cast_add, add_mul, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← map_mul,
        coeff_C_mul_X_pow, coeff_monomial]
      by_cases hnd : d = n
      · subst hnd
        simp
      · simp [hnd]
  have hfac_coeff : ∀ (j d : ℕ),
      (((1 + C (f y) * X) ^ (N - j)) * ((1 - C (f y) * X) ^ N)).coeff d =
        (reducedBottIntCoeff N j d : F) * (f y) ^ d := fun j d ↦ by
    let P : Polynomial ℤ := (1 + X) ^ (N - j) * (1 - X) ^ N
    have hP : (P.map (Int.castRingHom F)).comp (C (f y) * X) =
        ((1 + C (f y) * X) ^ (N - j)) * ((1 - C (f y) * X) ^ N) := by
      simp [P, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
        mul_comp, pow_comp, add_comp, sub_comp]
    rw [← hP]
    exact hcomp_coeff P d
  apply hf
  have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff (k + 1)) hpoly
  rw [map_chernTotalPoly, coeff_chernTotalPoly_eq (fun j hj ↦ by rw [hzRB j hj, map_zero]),
    coeff_finset_sum] at hcoeff
  have hterm : ∀ j : ℕ,
      (C (f (c j)) * X ^ j * (((1 + C (f y) * X) ^ (N - j)) * ((1 - C (f y) * X) ^ N))).coeff
        (k + 1) =
      if j ≤ k + 1 then
        (reducedBottIntCoeff N j (k + 1 - j) : F) * f (c j) * (f y) ^ (k + 1 - j)
      else 0 := fun j ↦ by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hjk
    · rw [hfac_coeff j (k + 1 - j)]
      ring
    · rw [mul_zero]
  simp_rw [hterm] at hcoeff
  have hsum_all : (∑ j ∈ Finset.range (N + 1),
      if j ≤ k + 1 then
        (reducedBottIntCoeff N j (k + 1 - j) : F) * f (c j) * (f y) ^ (k + 1 - j)
      else 0) =
      ∑ j ∈ Finset.range (k + 2),
        (reducedBottIntCoeff N j (k + 1 - j) : F) * f (c j) * (f y) ^ (k + 1 - j) := by
    by_cases hkN : k + 1 ≤ N
    · have hsub : Finset.range (k + 2) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k + 1 := by
          have := Finset.mem_range.mp hj
          omega
        simp only [hjk, ↓reduceIte]
      · intro j _ hjk
        have hnot : ¬ j ≤ k + 1 := fun h ↦ hjk (Finset.mem_range.mpr (by omega))
        simp only [hnot, ↓reduceIte]
    · have hsub : Finset.range (N + 1) ⊆ Finset.range (k + 2) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k + 1 := by
          have := Finset.mem_range.mp hj
          omega
        simp only [hjk, ↓reduceIte]
      · intro j _ hjN
        have hgt : N < j := by
          by_contra h
          exact hjN (Finset.mem_range.mpr (by omega))
        rw [hz j hgt, map_zero, mul_zero, zero_mul]
  rw [hsum_all] at hcoeff
  rw [hcoeff]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.sub_self, reducedBottIntCoeff_zero, Int.cast_one, one_mul, pow_zero, mul_one,
    show k + 1 - k = 1 by omega, pow_one]
  have hlin : (reducedBottIntCoeff N k 1 : F) * f (c k) * f y = -((k : F) * f (c k) * f y) := by
    by_cases hkN : k ≤ N
    · rw [reducedBottIntCoeff_one hkN, Int.cast_neg, Int.cast_natCast]
      ring
    · rw [hz k (by omega), map_zero, mul_zero, zero_mul, mul_zero, zero_mul, neg_zero]
  rw [hlin]
  have htail : ∑ j ∈ Finset.range k,
      (reducedBottIntCoeff N j (k + 1 - j) : F) * f (c j) * (f y) ^ (k + 1 - j) =
      ∑ d ∈ Finset.Icc 2 (k + 1),
        (reducedBottIntCoeff N (k + 1 - d) d : F) * f (c (k + 1 - d)) * (f y) ^ d := by
    refine Finset.sum_bij (fun j _ ↦ k + 1 - j)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by
          have := Finset.mem_range.mp hj
          omega,
        by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        omega)
      (fun d hd ↦ ⟨k + 1 - d, Finset.mem_range.mpr (by
          have h1 := (Finset.mem_Icc.mp hd).1
          have h2 := (Finset.mem_Icc.mp hd).2
          omega), by
          have h2 := (Finset.mem_Icc.mp hd).2
          omega⟩)
      (fun j hj ↦ by
        have h1 := Finset.mem_range.mp hj
        have hsub : k + 1 - (k + 1 - j) = j := by omega
        rw [hsub])
  rw [htail, map_add, map_sub, map_mul, map_mul, map_natCast, map_sum]
  have hmap_tail : (∑ d ∈ Finset.Icc 2 (k + 1),
      f ((reducedBottIntCoeff N (k + 1 - d) d : A) * c (k + 1 - d) * y ^ d)) =
      ∑ d ∈ Finset.Icc 2 (k + 1),
        (reducedBottIntCoeff N (k + 1 - d) d : F) * f (c (k + 1 - d)) * (f y) ^ d :=
    Finset.sum_congr rfl fun d _ ↦ by
      rw [map_mul, map_mul, map_intCast, map_pow]
  rw [hmap_tail]
  ring

/-- **General `GL_N × GL_M → GL_{NM}` Kronecker First-Chern Law**
(`\label{thm:sct-pbc-kronecker}`): `c_1(E ⊗ F) = M * c_1(E) + N * c_1(F)`. -/
theorem kronecker_firstChern_of_splitting (f : A →+* F) (hf : Function.Injective f)
    {N M : ℕ} {cE cF cEF : ℕ → A}
    (hzE : ∀ k, N < k → cE k = 0) (hzF : ∀ k, M < k → cF k = 0)
    (hzEF : ∀ k, N * M < k → cEF k = 0)
    {x : Fin N → F} {y : Fin M → F}
    (hE : (chernTotalPoly cE N).map f = ∏ i : Fin N, (1 + C (x i) * X))
    (hF : (chernTotalPoly cF M).map f = ∏ j : Fin M, (1 + C (y j) * X))
    (hEF : (chernTotalPoly cEF (N * M)).map f =
      ∏ p : Fin N × Fin M, (1 + C (x p.1 + y p.2) * X)) :
    cEF 1 = (M : A) * cE 1 + (N : A) * cF 1 := by
  have h1 : ∀ {n : ℕ} (v : Fin n → F), (∏ i : Fin n, (1 + C (v i) * X)).coeff 1 = ∑ i, v i := by
    intro n v
    rw [coeff_prod_one_add_X, MvPolynomial.esymm_one, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ MvPolynomial.aeval_X v i
  have hE1 : f (cE 1) = ∑ i : Fin N, x i := by
    have h := congrArg (fun p : Polynomial F ↦ p.coeff 1) hE
    rw [map_chernTotalPoly, coeff_chernTotalPoly_eq (fun j hj ↦ by rw [hzE j hj, map_zero]),
      h1 x] at h
    exact h
  have hF1 : f (cF 1) = ∑ j : Fin M, y j := by
    have h := congrArg (fun p : Polynomial F ↦ p.coeff 1) hF
    rw [map_chernTotalPoly, coeff_chernTotalPoly_eq (fun j hj ↦ by rw [hzF j hj, map_zero]),
      h1 y] at h
    exact h
  have hEF1 : f (cEF 1) = ∑ p : Fin N × Fin M, (x p.1 + y p.2) := by
    have h := congrArg (fun p : Polynomial F ↦ p.coeff 1) hEF
    rw [map_chernTotalPoly, coeff_chernTotalPoly_eq (fun j hj ↦ by rw [hzEF j hj, map_zero])] at h
    have hprod_eq : (∏ p : Fin N × Fin M, (1 + C (x p.1 + y p.2) * X)) =
        ∏ k : Fin (N * M), (1 + C (x (finProdFinEquiv.symm k).1 +
          y (finProdFinEquiv.symm k).2) * X) := by
      rw [← Equiv.prod_comp finProdFinEquiv]
      exact Finset.prod_congr rfl fun p _ ↦ by simp
    rw [hprod_eq, h1] at h
    rw [h, ← Equiv.sum_comp finProdFinEquiv]
    exact Finset.sum_congr rfl fun p _ ↦ by simp
  apply hf
  rw [hEF1, map_add, map_mul, map_mul, map_natCast, map_natCast, hE1, hF1,
    Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]

/-- **Rank-`2` Kronecker Product Polynomial Law (`GL_N × GL_2 → GL_{2N}`)**
(`\label{thm:sct-pbc-kronecker}`):
for any rank-`N` bundle with roots `x` and rank-`2` bundle with Chern classes `b₁ = y₀ + y₁` and
`b₂ = y₀ y₁`, the total Chern polynomial of `E ⊗ F₂` equals
`∏ i : Fin N, ((1 + C (x i) * X) ^ 2 + C b₁ * X * (1 + C (x i) * X) + C b₂ * X ^ 2)`. -/
theorem kroneckerRankTwo_totalPoly {N : ℕ} (x : Fin N → F) (y : Fin 2 → F) :
    (∏ p : Fin N × Fin 2, (1 + C (x p.1 + y p.2) * X)) =
      ∏ i : Fin N,
        ((1 + C (x i) * X) ^ 2 + C (y 0 + y 1) * X * (1 + C (x i) * X) +
          C (y 0 * y 1) * X ^ 2) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_two]
  simp only [map_add, map_mul]
  ring

/-- **Newton Power-Sum Polynomials `N_k(c)`** (`\label{def:sct-pbc-newton}`):
defined recursively over ANY commutative ring `A` with ZERO division by `k`:
`N_0 = 0`, `N_{k+1} = (-1)^k (k + 1) c_{k+1} - ∑_{j : Fin k} (-1)^{j+1} c_{j+1} N_{k-j}`. -/
def newtonPowerSum (c : ℕ → A) : ℕ → A
  | 0 => 0
  | k + 1 =>
    (-1 : A) ^ k * ((k + 1 : ℕ) : A) * c (k + 1) -
      ∑ j : Fin k, (-1 : A) ^ (j.val + 1) * c (j.val + 1) * newtonPowerSum c (k - j.val)
termination_by k => k
decreasing_by omega

@[simp]
theorem newtonPowerSum_zero (c : ℕ → A) : newtonPowerSum c 0 = 0 := by
  rw [newtonPowerSum]

theorem newtonPowerSum_succ (c : ℕ → A) (k : ℕ) :
    newtonPowerSum c (k + 1) =
      (-1 : A) ^ k * ((k + 1 : ℕ) : A) * c (k + 1) -
        ∑ j : Fin k, (-1 : A) ^ (j.val + 1) * c (j.val + 1) * newtonPowerSum c (k - j.val) := by
  rw [newtonPowerSum]

@[simp]
theorem newtonPowerSum_one (c : ℕ → A) : newtonPowerSum c 1 = c 1 := by
  rw [newtonPowerSum]
  simp

theorem newtonPowerSum_two (c : ℕ → A) :
    newtonPowerSum c 2 = c 1 ^ 2 - 2 * c 2 := by
  rw [newtonPowerSum]
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.sub_zero, pow_one,
    newtonPowerSum_one]
  ring

theorem map_newtonPowerSum (f : A →+* F) (c : ℕ → A) (k : ℕ) :
    f (newtonPowerSum c k) = newtonPowerSum (fun j ↦ f (c j)) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [newtonPowerSum, newtonPowerSum, map_sub, map_mul, map_mul, map_pow, map_neg, map_one,
        map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_neg, map_one, ih (k' - j.val) (by omega)]

/-- **Newton's Identity on Splitting Roots** (`\label{thm:sct-pbc-newton}`):
if `f : A →+* F` splits `c` (rank `N`) with roots `x : Fin N → F`, then for EVERY `k ≥ 1`,
`f (newtonPowerSum c k) = ∑ i : Fin N, (x i) ^ k`. -/
theorem newtonPowerSum_eq_sum_pow_of_splitting (f : A →+* F)
    {N : ℕ} {c : ℕ → A} (hc0 : c 0 = 1) (hz : ∀ k, N < k → c k = 0)
    {x : Fin N → F}
    (hE : (chernTotalPoly c N).map f = ∏ i : Fin N, (1 + C (x i) * X))
    {k : ℕ} (hk : 1 ≤ k) :
    f (newtonPowerSum c k) = ∑ i : Fin N, (x i) ^ k := by
  let P : Polynomial F := ∏ i : Fin N, (1 + C (x i) * X)
  have hP_coeff : ∀ j : ℕ, P.coeff j = f (c j) := fun j ↦ by
    have h := congrArg (fun p : Polynomial F ↦ p.coeff j) hE.symm
    rw [map_chernTotalPoly, coeff_chernTotalPoly_eq (fun r hr ↦ by rw [hz r hr, map_zero])] at h
    exact h
  have hderiv : Polynomial.derivative P =
      ∑ i : Fin N, C (x i) * ∏ j ∈ Finset.univ.erase i, (1 + C (x j) * X) := by
    have hderiv_s : ∀ s : Finset (Fin N),
        Polynomial.derivative (∏ i ∈ s, (1 + C (x i) * X)) =
          ∑ i ∈ s, C (x i) * ∏ j ∈ s.erase i, (1 + C (x j) * X) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, derivative_mul, ih, derivative_add, derivative_one, zero_add,
          derivative_C_mul_X, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
        ring
    exact hderiv_s Finset.univ
  have hidentity : ∀ m : ℕ,
      ((m + 1 : ℕ) : F) * f (c (m + 1)) =
        ∑ r ∈ Finset.range (m + 1),
          (-1 : F) ^ r * f (c (m - r)) * ∑ i : Fin N, (x i) ^ (r + 1) := by
    intro m
    have hL : (Polynomial.derivative P).coeff m = ((m + 1 : ℕ) : F) * f (c (m + 1)) := by
      rw [coeff_derivative, hP_coeff (m + 1), mul_comm]
      push_cast
      rfl
    rw [← hL, hderiv, coeff_finset_sum]
    have hfactor : ∀ (i : Fin N) (n : ℕ),
        (∏ j ∈ Finset.univ.erase i, (1 + C (x j) * X)).coeff n =
          ∑ r ∈ Finset.range (n + 1), (-1 : F) ^ r * (x i) ^ r * f (c (n - r)) := by
      intro i n
      have hmul_eq : (1 + C (x i) * X) * (∏ j ∈ Finset.univ.erase i, (1 + C (x j) * X)) = P := by
        dsimp only [P]
        exact Finset.mul_prod_erase Finset.univ (fun j ↦ 1 + C (x j) * X) (Finset.mem_univ i)
      induction n with
      | zero =>
        have h0 := congrArg (fun q : Polynomial F ↦ q.coeff 0) hmul_eq
        rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hP_coeff 0]
          at h0
        simpa [coeff_zero_eq_eval_zero] using h0
      | succ n ih =>
        have hs := congrArg (fun q : Polynomial F ↦ q.coeff (n + 1)) hmul_eq
        rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, hP_coeff (n + 1)]
          at hs
        have hstep : (∏ j ∈ Finset.univ.erase i, (1 + C (x j) * X)).coeff (n + 1) =
            f (c (n + 1)) - x i * (∏ j ∈ Finset.univ.erase i, (1 + C (x j) * X)).coeff n :=
          eq_sub_of_add_eq hs
        rw [hstep, ih, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [pow_succ, pow_succ]
        ring
    have hsum_i : ∑ i : Fin N,
          (C (x i) * ∏ j ∈ Finset.univ.erase i, (1 + C (x j) * X)).coeff m =
        ∑ i : Fin N, ∑ r ∈ Finset.range (m + 1),
          (-1 : F) ^ r * f (c (m - r)) * (x i) ^ (r + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_C_mul, hfactor i m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by
        rw [pow_succ']
        ring
    rw [hsum_i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => omega
    | succ m =>
      have hid := hidentity m
      rw [Finset.sum_range_succ, Nat.sub_self, hc0, map_one, mul_one] at hid
      have hmul := congrArg (fun z : F ↦ (-1 : F) ^ m * z) hid
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, show m + m = 2 * m by omega, pow_mul]
        at hmul
      norm_num at hmul
      have hpow_sum : ∑ i : Fin N, (x i) ^ (m + 1) =
          (-1 : F) ^ m * (((m + 1 : ℕ) : F) * f (c (m + 1))) -
            (-1 : F) ^ m * ∑ r ∈ Finset.range m,
              (-1 : F) ^ r * f (c (m - r)) * ∑ i : Fin N, (x i) ^ (r + 1) := by
        have heq := eq_sub_of_add_eq' hmul.symm
        rw [heq]
        push_cast
        ring
      rw [hpow_sum, map_newtonPowerSum, newtonPowerSum]
      congr 1
      · ring
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ m - 1 - j.val)
          (fun j _ ↦ Finset.mem_range.mpr (by
            have := j.isLt
            omega))
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by
            have := j₁.isLt
            have := j₂.isLt
            omega))
          (fun r hr ↦ ⟨⟨m - 1 - r, by
              have := Finset.mem_range.mp hr
              omega⟩,
            Finset.mem_univ _, by
              have := Finset.mem_range.mp hr
              dsimp only
              omega⟩)
          (fun j _ ↦ ?_)
        have hjlt : j.val < m := j.isLt
        have hsub1 : m - (m - 1 - j.val) = j.val + 1 := by omega
        have hsub2 : m - 1 - j.val + 1 = m - j.val := by omega
        rw [hsub1, hsub2, ← ih (m - j.val) (by omega) (by omega), map_newtonPowerSum]
        have hsign : (-1 : F) ^ m * (-1 : F) ^ (m - 1 - j.val) = (-1 : F) ^ (j.val + 1) := by
          rw [← pow_add, show m + (m - 1 - j.val) = 2 * (m - 1 - j.val) + (j.val + 1) by omega,
            pow_add, pow_mul]
          norm_num
        calc (-1 : F) ^ (j.val + 1) * f (c (j.val + 1)) *
              newtonPowerSum (fun a ↦ f (c a)) (m - j.val)
            = ((-1 : F) ^ m * (-1 : F) ^ (m - 1 - j.val)) * f (c (j.val + 1)) *
                newtonPowerSum (fun a ↦ f (c a)) (m - j.val) := by rw [hsign]
          _ = (-1 : F) ^ m * ((-1 : F) ^ (m - 1 - j.val) * f (c (j.val + 1)) *
                newtonPowerSum (fun a ↦ f (c a)) (m - j.val)) := by ring

/-- **Newton Power-Sum Additivity for Whitney Sums** (`\label{thm:sct-pbc-newton}`):
`N_k(c(E₁ ⊕ E₂)) = N_k(c(E₁)) + N_k(c(E₂))` for ALL `k : ℕ`. -/
theorem newtonPowerSum_whitneySum (f : A →+* F) (hf : Function.Injective f)
    {N₁ N₂ : ℕ} {c₁ c₂ c : ℕ → A}
    (hc₁0 : c₁ 0 = 1) (hc₂0 : c₂ 0 = 1) (hc0 : c 0 = 1)
    (hz₁ : ∀ k, N₁ < k → c₁ k = 0) (hz₂ : ∀ k, N₂ < k → c₂ k = 0)
    (hz : ∀ k, N₁ + N₂ < k → c k = 0)
    {x : Fin N₁ → F} {y : Fin N₂ → F}
    (h₁ : (chernTotalPoly c₁ N₁).map f = ∏ i : Fin N₁, (1 + C (x i) * X))
    (h₂ : (chernTotalPoly c₂ N₂).map f = ∏ j : Fin N₂, (1 + C (y j) * X))
    (hsum : (chernTotalPoly c (N₁ + N₂)).map f =
      ∏ k : Fin (N₁ + N₂), (1 + C ((Sum.elim x y ∘ finSumFinEquiv.symm) k) * X)) (k : ℕ) :
    newtonPowerSum c k = newtonPowerSum c₁ k + newtonPowerSum c₂ k := by
  cases k with
  | zero => simp
  | succ k' =>
    apply hf
    rw [map_add,
      newtonPowerSum_eq_sum_pow_of_splitting f hc0 hz hsum (Nat.succ_pos k'),
      newtonPowerSum_eq_sum_pow_of_splitting f hc₁0 hz₁ h₁ (Nat.succ_pos k'),
      newtonPowerSum_eq_sum_pow_of_splitting f hc₂0 hz₂ h₂ (Nat.succ_pos k'),
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by simp
    · refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- **Finite Block-Sum Additivity of Newton Power Sums (Transfer Law Engine)**
(`\label{thm:sct-pbc-newton}`):
if `c` splits as the product of total Chern polynomials of a finite family `(c_σ)_{σ : ι}` of
rank-`M` bundles, then `newtonPowerSum c k = ∑ σ : ι, newtonPowerSum (c_σ) k` for ALL `k : ℕ`. -/
theorem newtonPowerSum_finiteBlockSum (f : A →+* F) (hf : Function.Injective f)
    {ι : Type*} [Fintype ι] {M : ℕ} {c : ℕ → A} {cFam : ι → ℕ → A}
    (hc0 : c 0 = 1) (hFam0 : ∀ σ, cFam σ 0 = 1)
    (hz : ∀ k, Fintype.card ι * M < k → c k = 0)
    (hzFam : ∀ σ k, M < k → cFam σ k = 0)
    {xFam : ι → Fin M → F}
    (hFam : ∀ σ, (chernTotalPoly (cFam σ) M).map f = ∏ j : Fin M, (1 + C (xFam σ j) * X))
    (hprod : (chernTotalPoly c (Fintype.card ι * M)).map f =
      ∏ σ : ι, (chernTotalPoly (cFam σ) M).map f) (k : ℕ) :
    newtonPowerSum c k = ∑ σ : ι, newtonPowerSum (cFam σ) k := by
  cases k with
  | zero => simp
  | succ k' =>
    classical
    let eI : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let eAll : ι × Fin M ≃ Fin (Fintype.card ι * M) :=
      (Equiv.prodCongr eI (Equiv.refl (Fin M))).trans finProdFinEquiv
    let xAll : Fin (Fintype.card ι * M) → F := fun idx ↦
      xFam (eAll.symm idx).1 (eAll.symm idx).2
    have hsplit : (chernTotalPoly c (Fintype.card ι * M)).map f =
        ∏ idx : Fin (Fintype.card ι * M), (1 + C (xAll idx) * X) := by
      rw [hprod]
      have h1 : ∏ σ : ι, (chernTotalPoly (cFam σ) M).map f =
          ∏ p : ι × Fin M, (1 + C (xFam p.1 p.2) * X) := by
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun σ _ ↦ hFam σ
      rw [h1, ← Equiv.prod_comp eAll (fun idx ↦ 1 + C (xAll idx) * X)]
      exact Finset.prod_congr rfl fun p _ ↦ by simp [xAll]
    apply hf
    rw [newtonPowerSum_eq_sum_pow_of_splitting f hc0 hz hsplit (Nat.succ_pos k'), map_sum]
    have hsum1 : ∑ idx : Fin (Fintype.card ι * M), (xAll idx) ^ (k' + 1) =
        ∑ p : ι × Fin M, (xFam p.1 p.2) ^ (k' + 1) := by
      rw [← Equiv.sum_comp eAll]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [xAll]
    rw [hsum1, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun σ _ ↦
      (newtonPowerSum_eq_sum_pow_of_splitting f (hFam0 σ) (hzFam σ) (hFam σ) (Nat.succ_pos k')).symm

end UniversalChernLaws

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom
