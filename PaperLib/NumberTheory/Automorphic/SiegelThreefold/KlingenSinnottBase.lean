/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.FittingIdeal.BaseChange

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Complete-DVR Power-Series Evaluation, Exact Fitting Specialization, and Unramified Length Scaling

Provides the complete-DVR commutative algebra and Iwasawa Fitting-ideal specialization machinery
underlying equivariant Stickelberger-to-Fitting descent over arbitrary unramified finite free DVR
extensions `𝒪 / ℤ_[ℓ]`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Complete-Local-Ring Power-Series Evaluation**: constructs
   `evalAtMaximalIdeal α hα : 𝒪⟦X⟧ →+* 𝒪` for any `α ∈ IsLocalRing.maximalIdeal 𝒪` over any
   `maximalIdeal 𝒪`-adically complete local ring `𝒪`, proves `evalAtMaximalIdeal_C`,
   `evalAtMaximalIdeal_X`, and `RingHom.ker (evalAtMaximalIdeal α hα) = Ideal.span {X - C α}`.
2. **Exact Fitting-Ideal Specialization**: proves that `QuotSMulTop (X - C α) M` is finitely
   generated over `𝒪`, establishes the canonical base-change isomorphism
   `QuotSMulTop (X - C α) M ≃ₗ[𝒪] 𝒪 ⊗[𝒪⟦X⟧] M`, proves exact Fitting specialization
   `Fitt_k^𝒪(QuotSMulTop (X - C α) M) = (Fitt_k^{𝒪⟦X⟧}(M)).map (evalAtMaximalIdeal α hα)`,
   and deduces Mazur--Wiles / Greither Fitting containment
   `Ideal.span {η} ≤ Fitt_0^𝒪(QuotSMulTop (X - C α) M)` from
   `Ideal.span {f} ≤ charIdeal 𝒪⟦X⟧ M` for pseudo-null-free torsion `𝒪⟦X⟧`-modules.
3. **DVR Fitting-Length Identity and Unramified `ℤ_[ℓ]`-Length Scaling**: proves
   `Module.length 𝒪 N = Module.length 𝒪 (𝒪 ⧸ Fitt_0^𝒪(N)) < ⊤` for every finitely generated
   torsion `𝒪`-module `N`, deduces finiteness and colength upper bounds from
   `Ideal.span {η} ≤ Fitt_0^𝒪(N)` (`η ≠ 0`), and proves exact `ℤ_[ℓ]`-length scaling
   `Module.length ℤ_[ℓ] N = Module.finrank ℤ_[ℓ] 𝒪 * Module.length 𝒪 N` together with
   `Nat.card N = ℓ ^ (Module.length ℤ_[ℓ] N).toNat` for unramified DVR extensions `𝒪 / ℤ_[ℓ]`.

## Main definitions

* `evalAtMaximalIdeal`: complete-local-ring evaluation homomorphism `𝒪⟦X⟧ →+* 𝒪` at any
  `α ∈ IsLocalRing.maximalIdeal 𝒪`.

## Main results

* `evalAtMaximalIdeal_C`, `evalAtMaximalIdeal_X`, `ker_evalAtMaximalIdeal`: ring-hom and kernel
  characterization of `evalAtMaximalIdeal`.
* `stickelberger_quotSMulTop_finite`, `fittingIdeal_quotSMulTop_X_sub_C_eq_map_dvr`,
  `fittingIdeal_zero_quotSMulTop_X_sub_C_ge_of_charIdeal_ge`: exact Fitting-ideal specialization
  over general complete local rings and complete DVRs.
* `dvr_length_eq_length_quot_fittingIdeal_zero`, `dvr_finite_length_of_span_le_fittingIdeal`,
  `length_padicInt_eq_finrank_mul_length_unramified`: DVR length-Fitting equality and unramified
  `ℤ_[ℓ]`-length / cardinality transfer.

## References

* C. Greither, *Class groups of abelian fields, and the main conjecture*, Ann. Inst. Fourier
  **42** (1992), 449--499.
* B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*, Invent. Math.
  **76** (1984), 179--330.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, New York, 1997.
-/

public section

noncomputable section

open IsDiscreteValuationRing IsLocalRing PowerSeries
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open scoped BigOperators PowerSeries TensorProduct Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Complete-Local-Ring Power-Series Evaluation -/

section CompleteDvrEvaluationAndFitting

private def partialEvalSum {𝒪 : Type*} [CommRing 𝒪] (α : 𝒪) (f : 𝒪⟦X⟧) (n : ℕ) : 𝒪 :=
  ∑ k ∈ Finset.range n, PowerSeries.coeff k f * α ^ k

private lemma partialEvalSum_cauchy {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) (f : 𝒪⟦X⟧) :
    ∀ {m n : ℕ}, m ≤ n →
      partialEvalSum α f m ≡ partialEvalSum α f n
        [SMOD (maximalIdeal 𝒪 ^ m • (⊤ : Submodule 𝒪 𝒪))] := by
  intro m n hmn
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hdiff : partialEvalSum α f m - partialEvalSum α f n =
      -(∑ k ∈ Finset.Ico m n, PowerSeries.coeff k f * α ^ k) := by
    dsimp only [partialEvalSum]
    rw [Finset.sum_Ico_eq_sub _ hmn]
    ring
  rw [hdiff]
  refine neg_mem (Ideal.sum_mem _ fun k hk ↦ ?_)
  have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hmk (Ideal.pow_mem_pow hα k))

private lemma exists_evalAtMaximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) (f : 𝒪⟦X⟧) :
    ∃ L : 𝒪, ∀ n : ℕ, partialEvalSum α f n - L ∈ maximalIdeal 𝒪 ^ n := by
  obtain ⟨L, hL⟩ := (inferInstance : IsPrecomplete (maximalIdeal 𝒪) 𝒪).prec
    (partialEvalSum_cauchy hα f)
  refine ⟨L, fun n ↦ ?_⟩
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hL n

private def evalAtMaximalIdealFun {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] (α : 𝒪) (hα : α ∈ maximalIdeal 𝒪) (f : 𝒪⟦X⟧) : 𝒪 :=
  (exists_evalAtMaximalIdeal hα f).choose

private lemma partialEvalSum_sub_evalFun_mem {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) (f : 𝒪⟦X⟧) (n : ℕ) :
    partialEvalSum α f n - evalAtMaximalIdealFun α hα f ∈ maximalIdeal 𝒪 ^ n :=
  (exists_evalAtMaximalIdeal hα f).choose_spec n

private lemma eq_of_sub_mem_maximalIdeal_pow {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {x y : 𝒪}
    (h : ∀ n : ℕ, x - y ∈ maximalIdeal 𝒪 ^ n) : x = y := by
  apply sub_eq_zero.mp
  refine (inferInstance : IsHausdorff (maximalIdeal 𝒪) 𝒪).haus (x - y) fun n ↦ ?_
  simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using h n

private lemma evalAtMaximalIdealFun_unique {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) (f : 𝒪⟦X⟧) {L : 𝒪}
    (hL : ∀ n : ℕ, partialEvalSum α f n - L ∈ maximalIdeal 𝒪 ^ n) :
    evalAtMaximalIdealFun α hα f = L := by
  apply eq_of_sub_mem_maximalIdeal_pow
  intro n
  have h1 := partialEvalSum_sub_evalFun_mem hα f n
  have h2 := hL n
  have hdiff : evalAtMaximalIdealFun α hα f - L =
      (partialEvalSum α f n - L) - (partialEvalSum α f n - evalAtMaximalIdealFun α hα f) := by
    ring
  rw [hdiff]
  exact sub_mem h2 h1

/-- **Complete-Local-Ring Evaluation Homomorphism**: for any `α ∈ maximalIdeal 𝒪` in an
`maximalIdeal 𝒪`-adically complete local ring `𝒪`, evaluates every formal power series
`f = ∑ a_k X^k ∈ 𝒪⟦X⟧` at `α` as the unique `maximalIdeal 𝒪`-adic limit of its partial sums. -/
def evalAtMaximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] (α : 𝒪) (hα : α ∈ maximalIdeal 𝒪) : 𝒪⟦X⟧ →+* 𝒪 where
  toFun := evalAtMaximalIdealFun α hα
  map_zero' := by
    apply evalAtMaximalIdealFun_unique hα 0
    intro n
    simp [partialEvalSum]
  map_one' := by
    apply evalAtMaximalIdealFun_unique hα 1
    intro n
    cases n with
    | zero => simp [partialEvalSum]
    | succ m =>
      have h1 : partialEvalSum α 1 (m + 1) = 1 := by
        dsimp only [partialEvalSum]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [PowerSeries.coeff_one, hk]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
      rw [h1, sub_self]
      exact zero_mem _
  map_add' f g := by
    apply evalAtMaximalIdealFun_unique hα (f + g)
    intro n
    have hsum : partialEvalSum α (f + g) n = partialEvalSum α f n + partialEvalSum α g n := by
      dsimp only [partialEvalSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_add, add_mul]
    rw [hsum, show partialEvalSum α f n + partialEvalSum α g n -
        (evalAtMaximalIdealFun α hα f + evalAtMaximalIdealFun α hα g) =
        (partialEvalSum α f n - evalAtMaximalIdealFun α hα f) +
        (partialEvalSum α g n - evalAtMaximalIdealFun α hα g) by ring]
    exact add_mem (partialEvalSum_sub_evalFun_mem hα f n) (partialEvalSum_sub_evalFun_mem hα g n)
  map_mul' f g := by
    apply evalAtMaximalIdealFun_unique hα (f * g)
    intro n
    set sf := partialEvalSum α f n
    set sg := partialEvalSum α g n
    set ef := evalAtMaximalIdealFun α hα f
    set eg := evalAtMaximalIdealFun α hα g
    have h1 : sf * sg - ef * eg ∈ maximalIdeal 𝒪 ^ n := by
      rw [show sf * sg - ef * eg = (sf - ef) * sg + ef * (sg - eg) by ring]
      exact add_mem (Ideal.mul_mem_right _ _ (partialEvalSum_sub_evalFun_mem hα f n))
        (Ideal.mul_mem_left _ _ (partialEvalSum_sub_evalFun_mem hα g n))
    have h2 : partialEvalSum α (f * g) n - sf * sg ∈ maximalIdeal 𝒪 ^ n := by
      let term : ℕ × ℕ → 𝒪 := fun ij ↦ PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g *
        α ^ (ij.1 + ij.2)
      have hprod : sf * sg = ∑ ij ∈ Finset.range n ×ˢ Finset.range n, term ij := by
        dsimp only [sf, sg, partialEvalSum]
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        dsimp only [term]
        rw [pow_add]
        ring
      have hfg : partialEvalSum α (f * g) n =
          ∑ ij ∈ (Finset.range n ×ˢ Finset.range n).filter (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < n),
            term ij := by
        dsimp only [partialEvalSum]
        have hcoeff : ∀ k : ℕ, PowerSeries.coeff k (f * g) * α ^ k =
            ∑ ij ∈ Finset.antidiagonal k, term ij := fun k ↦ by
          rw [PowerSeries.coeff_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          dsimp only [term]
          rw [Finset.mem_antidiagonal.mp hij]
        simp_rw [hcoeff]
        rw [← Finset.sum_biUnion]
        · congr 1
          ext ⟨a, b⟩
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
            Finset.mem_filter, Finset.mem_product]
          exact ⟨fun ⟨k, _hk, _hab⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩,
            fun ⟨⟨_, _⟩, hab⟩ ↦ ⟨a + b, hab, rfl⟩⟩
        · intro k₁ _ k₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro ij h1 h2
          exact hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))
      rw [hprod, hfg]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n)
        (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < n) term
      rw [← hsplit, sub_add_cancel_left]
      refine neg_mem (Ideal.sum_mem _ fun ij hij ↦ ?_)
      have hge : n ≤ ij.1 + ij.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hij).2
      exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hge (Ideal.pow_mem_pow hα _))
    have htot : partialEvalSum α (f * g) n - ef * eg =
        (partialEvalSum α (f * g) n - sf * sg) + (sf * sg - ef * eg) := by ring
    rw [htot]
    exact add_mem h2 h1

/-- Constant power series evaluate to themselves under `evalAtMaximalIdeal`. -/
@[simp]
theorem evalAtMaximalIdeal_C {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) (r : 𝒪) :
    evalAtMaximalIdeal α hα (PowerSeries.C r) = r := by
  change evalAtMaximalIdealFun α hα (PowerSeries.C r) = r
  apply evalAtMaximalIdealFun_unique hα (PowerSeries.C r)
  intro n
  cases n with
  | zero => simp [partialEvalSum]
  | succ m =>
    have hr : partialEvalSum α (PowerSeries.C r) (m + 1) = r := by
      dsimp only [partialEvalSum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [PowerSeries.coeff_C, hk]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
    rw [hr, sub_self]
    exact zero_mem _

/-- The indeterminate `X` evaluates to `α` under `evalAtMaximalIdeal α hα`. -/
@[simp]
theorem evalAtMaximalIdeal_X {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) :
    evalAtMaximalIdeal α hα PowerSeries.X = α := by
  change evalAtMaximalIdealFun α hα PowerSeries.X = α
  apply evalAtMaximalIdealFun_unique hα PowerSeries.X
  intro n
  rcases n with _ | _ | m
  · simp [partialEvalSum]
  · change (∑ k ∈ Finset.range 1, PowerSeries.coeff k PowerSeries.X * α ^ k) - α ∈
      maximalIdeal 𝒪 ^ 1
    simp only [Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X, zero_mul,
      zero_sub, pow_one]
    exact neg_mem hα
  · have hX : partialEvalSum α PowerSeries.X (m + 2) = α := by
      dsimp only [partialEvalSum]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k _ hk; simp [PowerSeries.coeff_X, hk]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
    rw [hX, sub_self]
    exact zero_mem _

/-- **Kernel of `evalAtMaximalIdeal`**: over any `maximalIdeal 𝒪`-adically complete local ring `𝒪`,
`RingHom.ker (evalAtMaximalIdeal α hα) = Ideal.span {X - C α}`. -/
theorem ker_evalAtMaximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) :
    RingHom.ker (evalAtMaximalIdeal α hα) = Ideal.span {PowerSeries.X - PowerSeries.C α} := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [Ideal.mem_span_singleton]
    let q : 𝒪⟦X⟧ :=
      PowerSeries.mk fun n ↦ evalAtMaximalIdeal α hα (PowerSeries.mk fun k ↦ coeff (n + 1 + k) f)
    refine ⟨q, ?_⟩
    have htail : ∀ n : ℕ,
        evalAtMaximalIdeal α hα (PowerSeries.mk fun k ↦ coeff (n + k) f) =
          coeff n f +
            α * evalAtMaximalIdeal α hα (PowerSeries.mk fun k ↦ coeff (n + 1 + k) f) := by
      intro n
      have hser : (PowerSeries.mk fun k ↦ coeff (n + k) f) =
          PowerSeries.C (coeff n f) +
            PowerSeries.X * (PowerSeries.mk fun k ↦ coeff (n + 1 + k) f) := by
        ext k
        cases k with
        | zero => simp
        | succ m =>
          rw [coeff_mk, map_add, coeff_C, ite_eq_right (Nat.succ_ne_zero m), zero_add,
            coeff_succ_X_mul, coeff_mk]
          exact congrArg (fun j ↦ coeff j f) (by omega)
      have hev := congrArg (evalAtMaximalIdeal α hα) hser
      rwa [map_add, map_mul, evalAtMaximalIdeal_C, evalAtMaximalIdeal_X] at hev
    have hf0 : (PowerSeries.mk fun k ↦ coeff (0 + k) f) = f := by
      ext k; simp
    ext n
    cases n with
    | zero =>
      have h0 := htail 0
      rw [hf0, hf] at h0
      rw [sub_mul, map_sub, coeff_zero_X_mul, zero_sub, coeff_C_mul, coeff_mk]
      linear_combination -h0
    | succ m =>
      have hm := htail (m + 1)
      rw [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_mk, coeff_mk]
      linear_combination -hm
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, evalAtMaximalIdeal_X,
      evalAtMaximalIdeal_C, sub_self]

/-! ### 2. Exact Fitting-Ideal Specialization and DVR Length Transfer -/

/-- Over a complete local ring `𝒪`, if `M` is finitely generated over `𝒪⟦X⟧` with compatible
`𝒪`-action, then the specialization `QuotSMulTop (X - C α) M` is finitely generated over `𝒪`. -/
theorem stickelberger_quotSMulTop_finite {𝒪 M : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) :
    Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) := by
  let τ : 𝒪⟦X⟧ := PowerSeries.X - PowerSeries.C α
  have hsmul : ∀ (f : 𝒪⟦X⟧) (q : QuotSMulTop τ M), f • q = (evalAtMaximalIdeal α hα f) • q := by
    intro f q
    have hmem : f - PowerSeries.C (evalAtMaximalIdeal α hα f) ∈ Ideal.span {τ} := by
      rw [← ker_evalAtMaximalIdeal hα, RingHom.mem_ker, map_sub, evalAtMaximalIdeal_C, sub_self]
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      apply sub_eq_zero.mp
      have hC : (evalAtMaximalIdeal α hα f) • (Submodule.Quotient.mk m : QuotSMulTop τ M) =
          PowerSeries.C (evalAtMaximalIdeal α hα f) • Submodule.Quotient.mk m := by
        rw [← algebraMap_smul 𝒪⟦X⟧]; rfl
      rw [hC, ← sub_smul, hg, mul_comm, mul_smul]
      change Submodule.Quotient.mk (g • (τ • m)) = (0 : QuotSMulTop τ M)
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem _ g ⟨m, Submodule.mem_top, rfl⟩
  have hfinQ : Module.Finite 𝒪⟦X⟧ (QuotSMulTop τ M) :=
    Module.Finite.of_surjective (Submodule.mkQ (τ • (⊤ : Submodule 𝒪⟦X⟧ M)))
      (Submodule.mkQ_surjective _)
  obtain ⟨s, hs⟩ := hfinQ.fg_top
  suffices hspan : ∀ q : QuotSMulTop τ M, q ∈ Submodule.span 𝒪 (s : Set (QuotSMulTop τ M)) from
    Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun q _ ↦ hspan q⟩
  intro q
  have hq : q ∈ Submodule.span 𝒪⟦X⟧ (s : Set (QuotSMulTop τ M)) := hs.symm ▸ Submodule.mem_top
  induction hq using Submodule.span_induction with
  | mem _ hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul f x _ hx => rw [hsmul f x]; exact Submodule.smul_mem _ _ hx

/-- **Exact Fitting-Ideal Specialization over General Complete Local Rings**: for any finitely
generated `𝒪⟦X⟧`-module `M` with compatible `𝒪`-action, `α ∈ maximalIdeal 𝒪`, and `k : ℕ`,
`Fitt_k^𝒪(QuotSMulTop (X - C α) M) = (Fitt_k^{𝒪⟦X⟧}(M)).map (evalAtMaximalIdeal α hα)`. -/
theorem fittingIdeal_quotSMulTop_X_sub_C_eq_map_dvr {𝒪 M : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) (k : ℕ) :
    let _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
      stickelberger_quotSMulTop_finite hα
    TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) k =
      (TauCeti.fittingIdeal 𝒪⟦X⟧ M k).map (evalAtMaximalIdeal α hα) := by
  dsimp only
  let _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
    stickelberger_quotSMulTop_finite hα
  let τ : 𝒪⟦X⟧ := PowerSeries.X - PowerSeries.C α
  let ev : 𝒪⟦X⟧ →+* 𝒪 := evalAtMaximalIdeal α hα
  let _ : Algebra 𝒪⟦X⟧ 𝒪 := ev.toAlgebra
  have hsmul : ∀ (f : 𝒪⟦X⟧) (q : QuotSMulTop τ M), f • q = (ev f) • q := by
    intro f q
    have hmem : f - PowerSeries.C (ev f) ∈ Ideal.span {τ} := by
      rw [← ker_evalAtMaximalIdeal hα, RingHom.mem_ker, map_sub, evalAtMaximalIdeal_C]
      exact sub_self (ev f)
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      apply sub_eq_zero.mp
      have hC : (ev f) • (Submodule.Quotient.mk m : QuotSMulTop τ M) =
          PowerSeries.C (ev f) • Submodule.Quotient.mk m := by
        rw [← algebraMap_smul 𝒪⟦X⟧]; rfl
      rw [hC, ← sub_smul, hg, mul_comm, mul_smul]
      change Submodule.Quotient.mk (g • (τ • m)) = (0 : QuotSMulTop τ M)
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem _ g ⟨m, Submodule.mem_top, rfl⟩
  have hbase : ∀ (r : 𝒪) (m : M),
      (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] (r • m) = r • ((1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m) := fun r m ↦ by
    have hr : r • m = PowerSeries.C r • m := (algebraMap_smul 𝒪⟦X⟧ r m).symm
    rw [hr, ← TensorProduct.smul_tmul]
    change (ev (PowerSeries.C r) * (1 : 𝒪)) ⊗ₜ[𝒪⟦X⟧] m = _
    rw [show ev (PowerSeries.C r) = r from evalAtMaximalIdeal_C hα r, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let φ : M →ₗ[𝒪] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    { toFun := fun m ↦ (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m
      map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add 1 m₁ m₂
      map_smul' := fun r m ↦ by simpa using hbase r m }
  have hφ_ker : (τ • (⊤ : Submodule 𝒪⟦X⟧ M)).restrictScalars 𝒪 ≤ LinearMap.ker φ := by
    rintro _ ⟨m, -, rfl⟩
    change (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] (τ • m) = 0
    rw [← TensorProduct.smul_tmul]
    change (ev τ * (1 : 𝒪)) ⊗ₜ[𝒪⟦X⟧] m = 0
    have hτ0 : ev τ = 0 := by
      rw [← RingHom.mem_ker, ker_evalAtMaximalIdeal hα]
      exact Ideal.mem_span_singleton_self τ
    rw [hτ0, zero_mul, TensorProduct.zero_tmul]
  let toTensor : QuotSMulTop τ M →ₗ[𝒪] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    Submodule.liftQ ((τ • (⊤ : Submodule 𝒪⟦X⟧ M)).restrictScalars 𝒪) φ hφ_ker
  let bil : 𝒪 →ₗ[𝒪⟦X⟧] (M →ₗ[𝒪⟦X⟧] QuotSMulTop τ M) :=
    { toFun := fun r ↦
        { toFun := fun m ↦ r • (Submodule.Quotient.mk m : QuotSMulTop τ M)
          map_add' := fun m₁ m₂ ↦ by rw [Submodule.Quotient.mk_add, smul_add]
          map_smul' := fun f m ↦ by
            change r • (Submodule.Quotient.mk (f • m) : QuotSMulTop τ M) =
              f • (r • (Submodule.Quotient.mk m : QuotSMulTop τ M))
            rw [Submodule.Quotient.mk_smul, hsmul f, hsmul f, smul_comm] }
      map_add' := fun r₁ r₂ ↦ by ext m; exact add_smul r₁ r₂ _
      map_smul' := fun f r ↦ by
        ext m
        change (ev f * r) • (Submodule.Quotient.mk m : QuotSMulTop τ M) =
          f • (r • (Submodule.Quotient.mk m : QuotSMulTop τ M))
        rw [hsmul f, mul_smul] }
  let fromTensorAdd : (𝒪 ⊗[𝒪⟦X⟧] M) →ₗ[𝒪⟦X⟧] QuotSMulTop τ M := TensorProduct.lift bil
  let fromTensor : (𝒪 ⊗[𝒪⟦X⟧] M) →ₗ[𝒪] QuotSMulTop τ M :=
    { toFun := fromTensorAdd
      map_add' := fromTensorAdd.map_add
      map_smul' := fun r t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s m =>
          change fromTensorAdd ((r * s) ⊗ₜ[𝒪⟦X⟧] m) = r • fromTensorAdd (s ⊗ₜ[𝒪⟦X⟧] m)
          simp only [fromTensorAdd, TensorProduct.lift.tmul, bil, LinearMap.coe_mk,
            AddHom.coe_mk, mul_smul]
        | add t₁ t₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  let e : QuotSMulTop τ M ≃ₗ[𝒪] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    LinearEquiv.ofLinearMap toTensor fromTensor
      (by
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul r m =>
          change toTensor (fromTensor (r ⊗ₜ[𝒪⟦X⟧] m)) = r ⊗ₜ[𝒪⟦X⟧] m
          have hfr : fromTensor (r ⊗ₜ[𝒪⟦X⟧] m) =
              r • (Submodule.Quotient.mk m : QuotSMulTop τ M) := rfl
          rw [hfr, map_smul]
          change r • ((1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m) = r ⊗ₜ[𝒪⟦X⟧] m
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂])
      (by
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | H m =>
          change (1 : 𝒪) • (Submodule.Quotient.mk m : QuotSMulTop τ M) = Submodule.Quotient.mk m
          rw [one_smul])
  rw [TauCeti.fittingIdeal_congr e k, TauCeti.fittingIdeal_baseChange]
  rfl

/-- **Mazur--Wiles / Greither Fitting Containment under Specialization**: for a finitely generated
torsion pseudo-null-free `𝒪⟦X⟧`-module `M` over a complete DVR `𝒪` satisfying
`Ideal.span {f} ≤ charIdeal 𝒪⟦X⟧ M` (i.e. `char_Λ(M) ∣ (f)`) with
`evalAtMaximalIdeal α hα f = (u : 𝒪) * η` (`u : 𝒪ˣ`), we have
`Ideal.span {η} ≤ Fitt_0^𝒪(QuotSMulTop (X - C α) M)`. -/
theorem fittingIdeal_zero_quotSMulTop_X_sub_C_ge_of_charIdeal_ge {𝒪 M : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪) {f : 𝒪⟦X⟧} {u : 𝒪ˣ} {η : 𝒪}
    (hdiv : Ideal.span {f} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M)
    (heval : evalAtMaximalIdeal α hα f = (u : 𝒪) * η) :
    let _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
      stickelberger_quotSMulTop_finite hα
    Ideal.span {η} ≤
      TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) 0 := by
  dsimp only
  let _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
    stickelberger_quotSMulTop_finite hα
  have hfit_eq : TauCeti.fittingIdeal 𝒪⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM).mpr inferInstance
  rw [fittingIdeal_quotSMulTop_X_sub_C_eq_map_dvr hα 0, hfit_eq]
  calc Ideal.span {η}
      = Ideal.span {(u : 𝒪) * η} := (Ideal.span_singleton_mul_left_unit u.isUnit η).symm
    _ = Ideal.span {evalAtMaximalIdeal α hα f} := by rw [heval]
    _ = (Ideal.span {f}).map (evalAtMaximalIdeal α hα) := by
          rw [Ideal.map_span, Set.image_singleton]
    _ ≤ (TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M).map (evalAtMaximalIdeal α hα) := Ideal.map_mono hdiv

private lemma fittingIdeal_pi_fin_zero {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (M : Fin n → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
      [∀ i, Module.Finite R (M i)],
      TauCeti.fittingIdeal R (∀ i : Fin n, M i) 0 =
        ∏ i : Fin n, TauCeti.fittingIdeal R (M i) 0
  | 0, M, _, _, _ => by
    let e0 : (∀ i : Fin 0, M i) ≃ₗ[R] (R ⧸ (⊤ : Ideal R)) :=
      { toFun := fun _ ↦ 0
        invFun := fun _ i ↦ Fin.elim0 i
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun q ↦ by
          induction q using Submodule.Quotient.induction_on with
          | H r => symm; rw [Submodule.Quotient.mk_eq_zero]; trivial }
    rw [TauCeti.fittingIdeal_congr e0 0, TauCeti.fittingIdeal_quotient_zero,
      Finset.univ_eq_empty, Finset.prod_empty, Ideal.one_eq_top]
  | n + 1, M, _, _, _ => by
    let eS : (∀ i : Fin (n + 1), M i) ≃ₗ[R] (M 0 × ∀ j : Fin n, M j.succ) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun f ↦ funext fun i ↦ by refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [TauCeti.fittingIdeal_congr eS 0, TauCeti.fittingIdeal_prod_zero,
      fittingIdeal_pi_fin_zero (fun j : Fin n ↦ M j.succ), Fin.prod_univ_succ]

/-- Over a DVR `𝒪`, every finitely generated torsion module `N` has strictly finite `𝒪`-length
equal to the colength of its zeroth Fitting ideal: `Module.length 𝒪 N < ⊤` and
`Module.length 𝒪 N = Module.length 𝒪 (𝒪 ⧸ Fitt_0^𝒪(N))`. -/
theorem dvr_length_eq_length_quot_fittingIdeal_zero {𝒪 N : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup N] [Module 𝒪 N] [Module.Finite 𝒪 N]
    (hN : Module.IsTorsion 𝒪 N) :
    Module.length 𝒪 N < ⊤ ∧
      Module.length 𝒪 N = Module.length 𝒪 (𝒪 ⧸ TauCeti.fittingIdeal 𝒪 N 0) := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hN
  have hI : ∀ i : ι, 𝒪 ∙ q i ^ k i = maximalIdeal 𝒪 ^ k i := fun i ↦ by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlen : Module.length 𝒪 N = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [e.length_eq, (DirectSum.linearEquivFunOnFintype 𝒪 ι _).length_eq,
      Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (k i), dvr_length_quot_maximalIdeal 𝒪, mul_one]
  have hfit : TauCeti.fittingIdeal 𝒪 N 0 = maximalIdeal 𝒪 ^ (∑ i : ι, k i) := by
    let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let eFin : N ≃ₗ[𝒪] (∀ j : Fin (Fintype.card ι), 𝒪 ⧸ 𝒪 ∙ q (σ.symm j) ^ k (σ.symm j)) :=
      e.trans <| (DirectSum.linearEquivFunOnFintype 𝒪 ι _).trans
        (LinearEquiv.piCongrLeft' 𝒪 (fun i ↦ 𝒪 ⧸ 𝒪 ∙ q i ^ k i) σ)
    rw [TauCeti.fittingIdeal_congr eFin 0, fittingIdeal_pi_fin_zero]
    have hsum_eq : ∑ j : Fin (Fintype.card ι), k (σ.symm j) = ∑ i : ι, k i :=
      Equiv.sum_comp σ.symm k
    rw [← hsum_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [TauCeti.fittingIdeal_congr (Submodule.quotEquivOfEq _ _ (hI (σ.symm j))) 0,
      TauCeti.fittingIdeal_quotient_zero]
  have hlen_fit :
      Module.length 𝒪 (𝒪 ⧸ TauCeti.fittingIdeal 𝒪 N 0) = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [(Submodule.quotEquivOfEq _ _ hfit).length_eq,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (∑ i : ι, k i), dvr_length_quot_maximalIdeal 𝒪, mul_one]
  exact ⟨hlen ▸ ENat.natCast_lt_top _, hlen.trans hlen_fit.symm⟩

/-- Over a DVR `𝒪`, whenever `Ideal.span {η} ≤ Fitt_0^𝒪(N)` with `η ≠ 0` and `Module.Finite 𝒪 N`,
`N` is `𝒪`-torsion of strictly finite length bounded by `Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) < ⊤`.
-/
theorem dvr_finite_length_of_span_le_fittingIdeal {𝒪 N : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup N] [Module 𝒪 N] [Module.Finite 𝒪 N]
    {η : 𝒪} (hη : η ≠ 0) (hle : Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 N 0) :
    Module.IsTorsion 𝒪 N ∧
      Module.length 𝒪 N < ⊤ ∧
      Module.length 𝒪 N ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) ∧
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) < ⊤ := by
  have hfit_ne : TauCeti.fittingIdeal 𝒪 N 0 ≠ ⊥ := fun hbot ↦
    hη (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp (hbot ▸ hle)))
  have htors : Module.IsTorsion 𝒪 N :=
    TauCeti.Iwasawa.fittingIdeal_zero_ne_bot_iff_isTorsion.mp hfit_ne
  obtain ⟨hfinN, hlen_eq⟩ := dvr_length_eq_length_quot_fittingIdeal_zero htors
  have hle_len : Module.length 𝒪 N ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) := by
    rw [hlen_eq]
    exact dvr_ideal_le_iff_length_quot_ge.mp hle
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨v, hv⟩ := ideal_eq_span_pow_irreducible (mt Ideal.span_singleton_eq_bot.mp hη) hϖ
  have hη_max : Ideal.span {η} = maximalIdeal 𝒪 ^ v := by
    rw [hv, (irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow]
  have hη_len : Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) = (v : ℕ∞) := by
    rw [(Submodule.quotEquivOfEq _ _ hη_max).length_eq, dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 v,
      dvr_length_quot_maximalIdeal 𝒪, mul_one]
  exact ⟨htors, hfinN, hle_len, hη_len ▸ ENat.natCast_lt_top v⟩

/-- Every finitely generated torsion `ℤ_[ℓ]`-module `M` has cardinality
`Nat.card M = ℓ ^ (Module.length ℤ_[ℓ] M).toNat`. -/
theorem natCard_eq_prime_pow_length_padicInt {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] (hM : Module.IsTorsion ℤ_[ℓ] M) :
    Nat.card M = ℓ ^ (Module.length ℤ_[ℓ] M).toNat := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hM
  have hI : ∀ i : ι, ℤ_[ℓ] ∙ q i ^ k i = Ideal.span {(ℓ : ℤ_[ℓ]) ^ k i} := fun i ↦ by
    rw [Ideal.submodule_span_eq, ← Ideal.span_singleton_pow, ← (hq i).maximalIdeal_eq,
      PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
  have hI_max : ∀ i : ι, ℤ_[ℓ] ∙ q i ^ k i = maximalIdeal ℤ_[ℓ] ^ k i := fun i ↦ by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlen : Module.length ℤ_[ℓ] M = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [e.length_eq, (DirectSum.linearEquivFunOnFintype ℤ_[ℓ] ι _).length_eq,
      Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (hI_max i)).length_eq,
      dvr_length_quot_maximalIdeal_pow ℤ_[ℓ] ℤ_[ℓ] (k i), dvr_length_quot_maximalIdeal ℤ_[ℓ],
      mul_one]
  have hcard_q : ∀ i : ι, Nat.card (ℤ_[ℓ] ⧸ ℤ_[ℓ] ∙ q i ^ k i) = ℓ ^ k i := fun i ↦ by
    have _ : NeZero (ℓ ^ k i) := ⟨pow_ne_zero (k i) hℓ.out.ne_zero⟩
    have hsurj : Function.Surjective (PadicInt.toZModPow (p := ℓ) (k i)) := fun z ↦
      ⟨(z.val : ℤ_[ℓ]), by simp⟩
    let eqv : (ℤ_[ℓ] ⧸ ℤ_[ℓ] ∙ q i ^ k i) ≃ ZMod (ℓ ^ k i) :=
      (Submodule.quotEquivOfEq _ _ (hI i)).toEquiv.trans <|
        (Submodule.quotEquivOfEq _ _ (PadicInt.ker_toZModPow (k i)).symm).toEquiv.trans
          (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, ZMod.card]
  have hcardM : Nat.card M = ∏ i : ι, Nat.card (ℤ_[ℓ] ⧸ ℤ_[ℓ] ∙ q i ^ k i) := by
    rw [Nat.card_congr (e.toEquiv.trans (DirectSum.linearEquivFunOnFintype ℤ_[ℓ] ι _).toEquiv),
      Nat.card_pi]
  rw [hcardM, hlen, ENat.toNat_natCast, Finset.prod_congr rfl (fun i _ ↦ hcard_q i),
    Finset.prod_pow_eq_pow_sum]

/-- **Unramified `ℤ_[ℓ]`-Length Scaling and Exact Cardinality Formula**: for an unramified finite
free DVR extension `𝒪 / ℤ_[ℓ]` (`Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪`) and any finitely generated
torsion `𝒪`-module `N`, `Module.length ℤ_[ℓ] N = finrank ℤ_[ℓ] 𝒪 * Module.length 𝒪 N < ⊤` and
`Nat.card N = ℓ ^ (Module.length ℤ_[ℓ] N).toNat`. -/
theorem length_padicInt_eq_finrank_mul_length_unramified {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪] [Module.Free ℤ_[ℓ] 𝒪]
    (hunram : Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪)
    {N : Type*} [AddCommGroup N] [Module 𝒪 N] [Module.Finite 𝒪 N]
    [Module ℤ_[ℓ] N] [IsScalarTower ℤ_[ℓ] 𝒪 N] (hN : Module.IsTorsion 𝒪 N) :
    Module.length ℤ_[ℓ] N = (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) * Module.length 𝒪 N ∧
      Module.length ℤ_[ℓ] N < ⊤ ∧
      Nat.card N = ℓ ^ (Module.length ℤ_[ℓ] N).toNat := by
  classical
  let r : ℕ := Module.finrank ℤ_[ℓ] 𝒪
  let b : Module.Basis (Fin r) ℤ_[ℓ] 𝒪 := Module.finBasis ℤ_[ℓ] 𝒪
  have hres_len : Module.length ℤ_[ℓ] (𝒪 ⧸ maximalIdeal 𝒪) = (r : ℕ∞) := by
    let I : Ideal ℤ_[ℓ] := maximalIdeal ℤ_[ℓ]
    have hI_eq : I = Ideal.span {(ℓ : ℤ_[ℓ])} := PadicInt.maximalIdeal_eq_span_p
    let f : 𝒪 →ₗ[ℤ_[ℓ]] (Fin r → ℤ_[ℓ] ⧸ I) :=
      LinearMap.pi fun i ↦ I.mkQ.comp (b.coord i)
    have hf_surj : Function.Surjective f := fun q ↦ by
      choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (q i)
      refine ⟨∑ j : Fin r, a j • b j, funext fun i ↦ ?_⟩
      change Ideal.Quotient.mk I (b.coord i (∑ j : Fin r, a j • b j)) = q i
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, ha i]
      · intro j _ hji
        rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hji.symm, smul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hf_ker : LinearMap.ker f = (maximalIdeal 𝒪).restrictScalars ℤ_[ℓ] := by
      ext x
      rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, ← hunram, Ideal.mem_span_singleton]
      constructor
      · intro hx
        have hcoord : ∀ i : Fin r, ∃ c : ℤ_[ℓ], b.repr x i = (ℓ : ℤ_[ℓ]) * c := fun i ↦ by
          have hi : Ideal.Quotient.mk I (b.repr x i) = 0 := congrFun hx i
          rw [Ideal.Quotient.eq_zero_iff_mem, hI_eq, Ideal.mem_span_singleton] at hi
          exact hi
        choose c hc using hcoord
        refine ⟨∑ i : Fin r, c i • b i, ?_⟩
        conv_lhs => rw [← b.sum_repr x]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hc i, mul_smul, ← algebraMap_smul 𝒪 (ℓ : ℤ_[ℓ]), map_natCast, smul_eq_mul]
      · rintro ⟨y, rfl⟩
        funext i
        change Ideal.Quotient.mk I (b.coord i ((ℓ : 𝒪) * y)) = 0
        have hsm : (ℓ : 𝒪) * y = (ℓ : ℤ_[ℓ]) • y := by
          rw [← algebraMap_smul 𝒪 (ℓ : ℤ_[ℓ]), map_natCast, smul_eq_mul]
        rw [hsm, map_smul, Ideal.Quotient.eq_zero_iff_mem, hI_eq, Ideal.mem_span_singleton]
        exact ⟨b.coord i y, rfl⟩
    let eRes : (𝒪 ⧸ maximalIdeal 𝒪) ≃ₗ[ℤ_[ℓ]] (Fin r → ℤ_[ℓ] ⧸ I) :=
      (Submodule.Quotient.restrictScalarsEquiv ℤ_[ℓ] (maximalIdeal 𝒪)).symm.trans <|
        (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans
          (LinearMap.quotKerEquivOfSurjective f hf_surj)
    rw [eRes.length_eq, Module.length_pi_of_fintype]
    simp only [I, dvr_length_quot_maximalIdeal ℤ_[ℓ], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hN
  have hI : ∀ i : ι, 𝒪 ∙ q i ^ k i = maximalIdeal 𝒪 ^ k i := fun i ↦ by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlenO : Module.length 𝒪 N = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [e.length_eq, (DirectSum.linearEquivFunOnFintype 𝒪 ι _).length_eq,
      Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (k i), dvr_length_quot_maximalIdeal 𝒪, mul_one]
  have hlenZ : Module.length ℤ_[ℓ] N = ((r * ∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [(e.restrictScalars ℤ_[ℓ]).length_eq,
      ((DirectSum.linearEquivFunOnFintype 𝒪 ι _).restrictScalars ℤ_[ℓ]).length_eq,
      Module.length_pi_of_fintype, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [((Submodule.quotEquivOfEq _ _ (hI i)).restrictScalars ℤ_[ℓ]).length_eq,
      dvr_length_quot_maximalIdeal_pow ℤ_[ℓ] 𝒪 (k i), hres_len, mul_comm]
  have hscale : Module.length ℤ_[ℓ] N = (r : ℕ∞) * Module.length 𝒪 N := by
    rw [hlenZ, hlenO, Nat.cast_mul]
  have hlt : Module.length ℤ_[ℓ] N < ⊤ := hlenZ ▸ ENat.natCast_lt_top _
  have _ : Module.Finite ℤ_[ℓ] N := Module.Finite.trans 𝒪 N
  have hN_torsZ : Module.IsTorsion ℤ_[ℓ] N := fun x ↦ by
    obtain ⟨⟨a, ha⟩, hax⟩ := @hN x
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have hℓ_irr : Irreducible (ℓ : 𝒪) := (irreducible_iff_uniformizer (ℓ : 𝒪)).mpr hunram.symm
    obtain ⟨v, u, hu⟩ := eq_unit_mul_pow_irreducible ha0 hℓ_irr
    have hpv_ne : (ℓ : ℤ_[ℓ]) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
    refine ⟨⟨(ℓ : ℤ_[ℓ]) ^ v, mem_nonZeroDivisors_of_ne_zero hpv_ne⟩, ?_⟩
    change ((ℓ : ℤ_[ℓ]) ^ v) • x = 0
    have hsm : ((ℓ : ℤ_[ℓ]) ^ v) • x = ((ℓ : 𝒪) ^ v) • x := by
      rw [← algebraMap_smul 𝒪 ((ℓ : ℤ_[ℓ]) ^ v), map_pow, map_natCast]
    have hinv : ((ℓ : 𝒪) ^ v) = ((u⁻¹ : 𝒪ˣ) : 𝒪) * a := by
      rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
    change a • x = 0 at hax
    rw [hsm, hinv, mul_smul, hax, smul_zero]
  exact ⟨hscale, hlt, natCard_eq_prime_pow_length_padicInt hN_torsZ⟩

end CompleteDvrEvaluationAndFitting

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
