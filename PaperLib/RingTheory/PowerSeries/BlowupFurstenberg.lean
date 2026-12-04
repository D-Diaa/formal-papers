/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import PaperLib.Computability.Circuit.ImplicitRootClosure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate Blowup Form of Furstenberg's Diagonal Identity

This module establishes the multivariate polynomial blowup form of Furstenberg's diagonal identity
inside `namespace PaperLib.PowerSeries`. For a polynomial $P(x, y)$ factoring in formal power
series as $(y - \psi(x))^e Q(x, y)$ with $\psi(0) = 0$ and $\gamma = Q(0, 0) \neq 0$, applying the
blowup substitution $x_i \mapsto x_i t y$, $y \mapsto y$ divides out $y^e$ at the polynomial level
from both $P(x t y, y)$ and $y^2 (\partial_y P)(x t y, y)$, and the truncated geometric series in
$1 - \gamma^{-1} D$ extracts each homogeneous component of $\psi$ as a $[t^r y^r]$ coefficient.

## Main definitions

* `PaperLib.PowerSeries.blowPoly`: the algebra homomorphism `x_i ↦ x_i * t * y`, `y ↦ y`.

## Main results

* `PaperLib.PowerSeries.blowup_furstenberg_extract`: polynomial $y^e$-factorization and exact
  $[t^r y^r]$ extraction of the degree-$r$ homogeneous component of $\psi$.

## References

* P. Bürgisser, *The complexity of factors of multivariate polynomials*, Foundations of
  Computational Mathematics **4** (2004), 369--396. `doi:10.1007/s10208-002-0059-5`.
* H. Furstenberg, *Algebraic functions over finite fields*, Journal of Algebra **7** (1967),
  271--277. `doi:10.1016/0021-8693(67)90061-0`.
-/

public section

namespace PaperLib.PowerSeries

open Finset MvPolynomial PaperLib.Computability.Circuit

private noncomputable def finsuppOfFun {α : Type*} [Fintype α] (f : α → ℕ) : α →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm f

@[simp]
private theorem finsuppOfFun_apply {α : Type*} [Fintype α] (f : α → ℕ) (a : α) :
    finsuppOfFun f a = f a :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) a

/-- Exponent embedding `(Fin (n + 1) →₀ ℕ) →+ (Fin (n + 2) →₀ ℕ)` realizing `x_i ↦ x_i * t * y`,
`y ↦ y`. -/
private noncomputable def blowExp (n : ℕ) : (Fin (n + 1) →₀ ℕ) →+ (Fin (n + 2) →₀ ℕ) where
  toFun s :=
    finsuppOfFun <|
      Fin.lastCases ((∑ i : Fin n, s i.castSucc) + s (Fin.last n))
        (Fin.lastCases (∑ i : Fin n, s i.castSucc) fun i => s i.castSucc)
  map_zero' := by
    ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k <;> simp
  map_add' s₁ s₂ := by
    ext k
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
    · simp only [Finsupp.coe_add, Pi.add_apply, finsuppOfFun_apply, Fin.lastCases_last,
        sum_add_distrib]
      omega
    · simp [sum_add_distrib]
    · simp

private theorem blowExp_injective (n : ℕ) : Function.Injective (blowExp n) := by
  intro s₁ s₂ h
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · have ht := DFunLike.congr_fun h (Fin.last n).castSucc
    have hy := DFunLike.congr_fun h (Fin.last (n + 1))
    simp only [blowExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, finsuppOfFun_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last] at ht hy
    omega
  · have hi := DFunLike.congr_fun h i.castSucc.castSucc
    simpa [blowExp] using hi

private theorem blowExp_mem_iff {n : ℕ} (c : Fin (n + 2) →₀ ℕ) :
    (∃ s, blowExp n s = c) ↔
      c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
      c (Fin.last n).castSucc ≤ c (Fin.last (n + 1)) := by
  constructor
  · rintro ⟨s, rfl⟩
    simp [blowExp]
  · rintro ⟨ht, hle⟩
    refine ⟨finsuppOfFun <|
      Fin.lastCases (c (Fin.last (n + 1)) - c (Fin.last n).castSucc)
        (fun i => c i.castSucc.castSucc), ?_⟩
    ext k
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
    · simp only [blowExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, finsuppOfFun_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc]
      omega
    · simp [blowExp, ht]
    · simp [blowExp]

private theorem X_eq_monomial {E : Type*} [CommRing E] {σ : Type*} (s : σ) :
    (MvPowerSeries.X s : MvPowerSeries σ E) = MvPowerSeries.monomial (Finsupp.single s 1) 1 := by
  classical
  ext c
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial]

/-- Coefficientwise blowup `S(x, y) ↦ S(x t y, y)` on `MvPowerSeries`. -/
private noncomputable def blowPSFun {E : Type*} [CommRing E] {n : ℕ}
    (S : MvPowerSeries (Fin (n + 1)) E) : MvPowerSeries (Fin (n + 2)) E :=
  fun c =>
    if c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
        c (Fin.last n).castSucc ≤ c (Fin.last (n + 1)) then
      MvPowerSeries.coeff
        (finsuppOfFun <|
          Fin.lastCases (c (Fin.last (n + 1)) - c (Fin.last n).castSucc)
            (fun i => c i.castSucc.castSucc)) S
    else 0

private theorem coeff_blowPSFun {E : Type*} [CommRing E] {n : ℕ}
    (S : MvPowerSeries (Fin (n + 1)) E) (c : Fin (n + 2) →₀ ℕ) :
    MvPowerSeries.coeff c (blowPSFun S) =
      if c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
          c (Fin.last n).castSucc ≤ c (Fin.last (n + 1)) then
        MvPowerSeries.coeff
          (finsuppOfFun <|
            Fin.lastCases (c (Fin.last (n + 1)) - c (Fin.last n).castSucc)
              (fun i => c i.castSucc.castSucc)) S
      else 0 := rfl

/-- Power-series blowup `S(x, y) ↦ S(x t y, y)` defined directly on monomials via `blowExp`. -/
private noncomputable def blowPS {E : Type*} [CommRing E] {n : ℕ} :
    MvPowerSeries (Fin (n + 1)) E →+* MvPowerSeries (Fin (n + 2)) E where
  toFun := blowPSFun
  map_one' := by
    ext c
    rw [coeff_blowPSFun, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases hc0 : c = 0
    · subst hc0
      have hz : (finsuppOfFun fun i => Fin.lastCases 0 (fun _ : Fin n => 0) i) = 0 := by
        ext k; refine Fin.lastCases ?_ (fun _ => ?_) k <;> simp
      simp [hz]
    · rw [ite_eq_right hc0]
      split_ifs with hc hs0
      · exfalso; apply hc0
        ext k
        refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
        · have h1 := DFunLike.congr_fun hs0 (Fin.last n)
          have h2 (i : Fin n) := DFunLike.congr_fun hs0 i.castSucc
          simp only [finsuppOfFun_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
            Finsupp.coe_zero, Pi.zero_apply] at h1 h2
          have ht0 : c (Fin.last n).castSucc = 0 := by rw [hc.1]; simp [h2]
          simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        · rw [hc.1]; refine Finset.sum_eq_zero fun i _ => ?_
          have h2 := DFunLike.congr_fun hs0 i.castSucc; simpa using h2
        · have h2 := DFunLike.congr_fun hs0 i.castSucc; simpa using h2
      · rfl
      · rfl
  map_mul' S₁ S₂ := by
    ext c
    rw [coeff_blowPSFun, MvPowerSeries.coeff_mul]
    by_cases hc : c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
        c (Fin.last n).castSucc ≤ c (Fin.last (n + 1))
    · rw [ite_eq_left hc]
      set s : Fin (n + 1) →₀ ℕ := finsuppOfFun <|
        Fin.lastCases (c (Fin.last (n + 1)) - c (Fin.last n).castSucc)
          (fun i => c i.castSucc.castSucc)
      have hs_eq : blowExp n s = c := by
        ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
        · simp [blowExp, s]; omega
        · simp [blowExp, s, hc.1]
        · simp [blowExp, s]
      rw [MvPowerSeries.coeff_mul]
      refine (Finset.sum_bij_ne_zero (fun p _ _ => (blowExp n p.1, blowExp n p.2))
        ?_ ?_ ?_ ?_)
      · intro p hp _
        rw [HasAntidiagonal.mem_antidiagonal] at hp ⊢
        rw [← map_add, hp, hs_eq]
      · intro p₁ _ _ p₂ _ _ h
        exact Prod.ext (blowExp_injective n (congrArg Prod.fst h))
          (blowExp_injective n (congrArg Prod.snd h))
      · intro q hq hne
        have hq1 : q.1 (Fin.last n).castSucc = ∑ i : Fin n, q.1 i.castSucc.castSucc ∧
            q.1 (Fin.last n).castSucc ≤ q.1 (Fin.last (n + 1)) := by
          by_contra h1; apply hne
          rw [coeff_blowPSFun, ite_eq_right h1, zero_mul]
        have hq2 : q.2 (Fin.last n).castSucc = ∑ i : Fin n, q.2 i.castSucc.castSucc ∧
            q.2 (Fin.last n).castSucc ≤ q.2 (Fin.last (n + 1)) := by
          by_contra h2; apply hne
          rw [coeff_blowPSFun S₂, ite_eq_right h2, mul_zero]
        obtain ⟨s₁, hs₁⟩ := (blowExp_mem_iff q.1).mpr hq1
        obtain ⟨s₂, hs₂⟩ := (blowExp_mem_iff q.2).mpr hq2
        refine ⟨(s₁, s₂), ?_, ?_, Prod.ext hs₁ hs₂⟩
        · rw [HasAntidiagonal.mem_antidiagonal] at hq ⊢
          exact blowExp_injective n (by rw [map_add, hs₁, hs₂, hq, hs_eq])
        · intro h0; apply hne
          have hv1 : MvPowerSeries.coeff q.1 (blowPSFun S₁) = MvPowerSeries.coeff s₁ S₁ := by
            rw [coeff_blowPSFun, ite_eq_left hq1]
            refine congrArg (fun u => MvPowerSeries.coeff u S₁) ?_
            apply blowExp_injective n; rw [hs₁]
            ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
            · simp [blowExp]; omega
            · simp [blowExp, hq1.1]
            · simp [blowExp]
          have hv2 : MvPowerSeries.coeff q.2 (blowPSFun S₂) = MvPowerSeries.coeff s₂ S₂ := by
            rw [coeff_blowPSFun, ite_eq_left hq2]
            refine congrArg (fun u => MvPowerSeries.coeff u S₂) ?_
            apply blowExp_injective n; rw [hs₂]
            ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
            · simp [blowExp]; omega
            · simp [blowExp, hq2.1]
            · simp [blowExp]
          rw [hv1, hv2, h0]
      · intro p _ _
        have h1 := (blowExp_mem_iff (blowExp n p.1)).mp ⟨p.1, rfl⟩
        have h2 := (blowExp_mem_iff (blowExp n p.2)).mp ⟨p.2, rfl⟩
        rw [coeff_blowPSFun, coeff_blowPSFun, ite_eq_left h1, ite_eq_left h2]
        have hp1 : (finsuppOfFun <|
            Fin.lastCases ((blowExp n p.1) (Fin.last (n +
              1)) - (blowExp n p.1) (Fin.last n).castSucc)
              fun i => (blowExp n p.1) i.castSucc.castSucc) = p.1 := by
          ext k; refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [blowExp]
        have hp2 : (finsuppOfFun <|
            Fin.lastCases ((blowExp n p.2) (Fin.last (n +
              1)) - (blowExp n p.2) (Fin.last n).castSucc)
              fun i => (blowExp n p.2) i.castSucc.castSucc) = p.2 := by
          ext k; refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [blowExp]
        rw [hp1, hp2]
    · rw [ite_eq_right hc]
      symm
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq' : q.1 + q.2 = c := HasAntidiagonal.mem_antidiagonal.mp (by convert hq)
      by_cases hq1 : q.1 (Fin.last n).castSucc = ∑ i : Fin n, q.1 i.castSucc.castSucc ∧
          q.1 (Fin.last n).castSucc ≤ q.1 (Fin.last (n + 1))
      · by_cases hq2 : q.2 (Fin.last n).castSucc = ∑ i : Fin n, q.2 i.castSucc.castSucc ∧
            q.2 (Fin.last n).castSucc ≤ q.2 (Fin.last (n + 1))
        · exfalso; apply hc; rw [← hq']
          refine ⟨?_, ?_⟩
          · simp only [Finsupp.coe_add, Pi.add_apply, sum_add_distrib, hq1.1, hq2.1]
          · simp only [Finsupp.coe_add, Pi.add_apply]; omega
        · rw [coeff_blowPSFun S₂, ite_eq_right hq2, mul_zero]
      · rw [coeff_blowPSFun S₁, ite_eq_right hq1, zero_mul]
  map_zero' := by ext c; rw [coeff_blowPSFun, MvPowerSeries.coeff_zero]; split_ifs <;> simp
  map_add' S₁ S₂ := by
    ext c; rw [map_add, coeff_blowPSFun, coeff_blowPSFun, coeff_blowPSFun, map_add]
    split_ifs <;> simp

private theorem coeff_blowPS {E : Type*} [CommRing E] {n : ℕ}
    (S : MvPowerSeries (Fin (n + 1)) E) (c : Fin (n + 2) →₀ ℕ) :
    MvPowerSeries.coeff c (blowPS S) =
      if c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
          c (Fin.last n).castSucc ≤ c (Fin.last (n + 1)) then
        MvPowerSeries.coeff
          (finsuppOfFun <|
            Fin.lastCases (c (Fin.last (n + 1)) - c (Fin.last n).castSucc)
              (fun i => c i.castSucc.castSucc)) S
      else 0 := rfl

private theorem blowPS_C {E : Type*} [CommRing E] {n : ℕ} (a : E) :
    blowPS (MvPowerSeries.C a : MvPowerSeries (Fin (n + 1)) E) = MvPowerSeries.C a := by
  ext c
  rw [coeff_blowPS, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  by_cases hc0 : c = 0
  · subst hc0
    have hz : (finsuppOfFun fun i => Fin.lastCases 0 (fun _ : Fin n => 0) i) = 0 := by
      ext k; refine Fin.lastCases ?_ (fun _ => ?_) k <;> simp
    simp [hz]
  · rw [ite_eq_right hc0]
    split_ifs with hc hs0
    · exfalso; apply hc0; ext k
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
      · have h1 := DFunLike.congr_fun hs0 (Fin.last n)
        have h2 (i : Fin n) := DFunLike.congr_fun hs0 i.castSucc
        simp only [finsuppOfFun_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          Finsupp.coe_zero, Pi.zero_apply] at h1 h2
        have ht0 : c (Fin.last n).castSucc = 0 := by rw [hc.1]; simp [h2]
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      · rw [hc.1]; refine sum_eq_zero fun i _ => ?_
        have h2 := DFunLike.congr_fun hs0 i.castSucc; simpa using h2
      · have h2 := DFunLike.congr_fun hs0 i.castSucc; simpa using h2
    · rfl
    · rfl

private theorem blowPS_X_last {E : Type*} [CommRing E] {n : ℕ} :
    blowPS (MvPowerSeries.X (Fin.last n) : MvPowerSeries (Fin (n + 1)) E) =
      MvPowerSeries.X (Fin.last (n + 1)) := by
  ext c
  rw [coeff_blowPS, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases hcy : c = Finsupp.single (Fin.last (n + 1)) 1
  · subst hcy
    have hc : (Finsupp.single (Fin.last (n + 1)) 1) (Fin.last n).castSucc =
        ∑ i : Fin n, (Finsupp.single (Fin.last (n + 1)) 1) i.castSucc.castSucc ∧
        (Finsupp.single (Fin.last (n + 1)) 1) (Fin.last n).castSucc ≤
        (Finsupp.single (Fin.last (n + 1)) 1) (Fin.last (n + 1)) := by
      refine ⟨?_, ?_⟩
      · simp [Fin.castSucc_ne_last]
      · simp [Fin.castSucc_ne_last]
    rw [ite_eq_left hc, ite_eq_left rfl, ite_eq_left]
    ext k; refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [Fin.castSucc_ne_last]
    · simp [Fin.castSucc_ne_last]
  · rw [ite_eq_right hcy]
    split_ifs with hc hs
    · exfalso; apply hcy
      have h1 := DFunLike.congr_fun hs (Fin.last n)
      have h2 (i : Fin n) := DFunLike.congr_fun hs i.castSucc
      simp only [finsuppOfFun_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _)] at h1 h2
      have ht0 : c (Fin.last n).castSucc = 0 := by rw [hc.1]; simp [h2]
      ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
      · simp; omega
      · simp [Fin.castSucc_ne_last, ht0]
      · simp [Fin.castSucc_ne_last, h2]
    · rfl
    · rfl

private theorem blowPS_X_castSucc {E : Type*} [CommRing E] {n : ℕ} (i : Fin n) :
    blowPS (MvPowerSeries.X i.castSucc : MvPowerSeries (Fin (n + 1)) E) =
      MvPowerSeries.X i.castSucc.castSucc * MvPowerSeries.X (Fin.last n).castSucc *
        MvPowerSeries.X (Fin.last (n + 1)) := by
  have hrhs : (MvPowerSeries.X i.castSucc.castSucc * MvPowerSeries.X (Fin.last n).castSucc *
      MvPowerSeries.X (Fin.last (n + 1)) : MvPowerSeries (Fin (n + 2)) E) =
      MvPowerSeries.monomial (blowExp n (Finsupp.single i.castSucc 1)) 1 := by
    rw [X_eq_monomial, X_eq_monomial, X_eq_monomial, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, one_mul, one_mul]
    refine congrArg (fun u => MvPowerSeries.monomial u (1 : E)) ?_
    ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) k
    · simp [blowExp, Finsupp.single_apply, Fin.castSucc_ne_last]
    · simp [blowExp, Finsupp.single_apply, Fin.castSucc_ne_last]
    · simp only [blowExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, finsuppOfFun_apply,
        Fin.lastCases_castSucc, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      have h1 : (Fin.last n).castSucc ≠ j.castSucc.castSucc :=
        fun h => (Fin.castSucc_ne_last j) (Fin.castSucc_injective _ h).symm
      have h2 : Fin.last (n + 1) ≠ j.castSucc.castSucc := (Fin.castSucc_ne_last _).symm
      simp [h1, h2]
  rw [hrhs]
  ext c
  rw [coeff_blowPS, MvPowerSeries.coeff_monomial]
  by_cases hce : c = blowExp n (Finsupp.single i.castSucc 1)
  · subst hce
    have hc := (blowExp_mem_iff _).mp ⟨Finsupp.single i.castSucc 1, rfl⟩
    rw [ite_eq_left hc, ite_eq_left rfl, MvPowerSeries.coeff_X, ite_eq_left]
    apply blowExp_injective n
    ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) k <;> simp [blowExp]
  · rw [ite_eq_right hce]
    split_ifs with hc
    · rw [MvPowerSeries.coeff_X, ite_eq_right]
      intro hs; apply hce
      rw [← hs]
      ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) k
      · simp [blowExp]; omega
      · simp [blowExp, hc.1]
      · simp [blowExp]
    · rfl

private theorem blowPS_support_le {E : Type*} [CommRing E] {n : ℕ}
    (S : MvPowerSeries (Fin (n + 1)) E) (c : Fin (n + 2) →₀ ℕ)
    (h : MvPowerSeries.coeff c (blowPS S) ≠ 0) :
    c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
    c (Fin.last n).castSucc ≤ c (Fin.last (n + 1)) := by
  by_contra hnot
  apply h
  rw [coeff_blowPS, ite_eq_right hnot]

/-- Polynomial blowup algebra homomorphism `x_i ↦ x_i * t * y`, `y ↦ y`. -/
@[expose] noncomputable def blowPoly {E : Type*} [CommRing E] {n : ℕ} :
    MvPolynomial (Fin (n + 1)) E →ₐ[E] MvPolynomial (Fin (n + 2)) E :=
  aeval (Fin.lastCases (X (Fin.last (n + 1))) fun i =>
    X i.castSucc.castSucc * X (Fin.last n).castSucc * X (Fin.last (n + 1)))

theorem blowPoly_C {E : Type*} [CommRing E] {n : ℕ} (c : E) :
    blowPoly (E := E) (n := n) (C c) = C c := by
  simp [blowPoly]

@[simp] theorem blowPoly_X_last {E : Type*} [CommRing E] {n : ℕ} :
    blowPoly (E := E) (n := n) (X (Fin.last n)) = X (Fin.last (n + 1)) := by
  simp [blowPoly]

@[simp] theorem blowPoly_X_castSucc {E : Type*} [CommRing E] {n : ℕ} (i : Fin n) :
    blowPoly (E := E) (n := n) (X i.castSucc) =
      X i.castSucc.castSucc * X (Fin.last n).castSucc * X (Fin.last (n + 1)) := by
  simp [blowPoly]

private theorem coe_blowPoly {E : Type*} [CommRing E] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) E) :
    (blowPoly P : MvPowerSeries (Fin (n + 2)) E) = blowPS (P : MvPowerSeries (Fin (n + 1)) E) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [blowPoly, aeval_C, algebraMap_eq, MvPolynomial.coe_C, MvPolynomial.coe_C, blowPS_C]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coe_add, MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul, map_mul, hp]
    congr 1
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [blowPoly, blowPS_X_last]
    · simp [blowPoly, blowPS_X_castSucc]

private noncomputable def psPDerivLast {E : Type*} [CommRing E] {n : ℕ}
    (S : MvPowerSeries (Fin (n + 1)) E) : MvPowerSeries (Fin (n + 1)) E :=
  fun s => ((s (Fin.last n) + 1 : ℕ) : E) *
    MvPowerSeries.coeff (s + Finsupp.single (Fin.last n) 1) S

private theorem coeff_psPDerivLast {E : Type*} [CommRing E] {n : ℕ}
    (S : MvPowerSeries (Fin (n + 1)) E) (s : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff s (psPDerivLast S) =
      ((s (Fin.last n) + 1 : ℕ) : E) *
        MvPowerSeries.coeff (s + Finsupp.single (Fin.last n) 1) S := rfl

private theorem psPDerivLast_mul {E : Type*} [CommRing E] {n : ℕ}
    (S T : MvPowerSeries (Fin (n + 1)) E) :
    psPDerivLast (S * T) = psPDerivLast S * T + S * psPDerivLast T := by
  classical
  ext s
  rw [coeff_psPDerivLast, map_add, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul, Finset.mul_sum]
  have hlhs : ∀ pq ∈ antidiagonal (s + Finsupp.single (Fin.last n) 1),
      ((s (Fin.last n) + 1 : ℕ) : E) * (MvPowerSeries.coeff pq.1 S * MvPowerSeries.coeff pq.2 T) =
      ((pq.1 (Fin.last n) : ℕ) : E) * MvPowerSeries.coeff pq.1 S * MvPowerSeries.coeff pq.2 T +
      MvPowerSeries.coeff pq.1 S * (((pq.2 (Fin.last n) : ℕ) : E) * MvPowerSeries.coeff pq.2 T)
        := by
    intro pq hpq
    rw [HasAntidiagonal.mem_antidiagonal] at hpq
    have hsum : pq.1 (Fin.last n) + pq.2 (Fin.last n) = s (Fin.last n) + 1 := by
      have := DFunLike.congr_fun hpq (Fin.last n); simpa using this
    have hcast : ((s (Fin.last n) + 1 : ℕ) : E) =
        ((pq.1 (Fin.last n) : ℕ) : E) + ((pq.2 (Fin.last n) : ℕ) : E) := by
      rw [← hsum, Nat.cast_add]
    rw [hcast]; ring
  rw [Finset.sum_congr rfl hlhs, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_bij_ne_zero (fun pq _ _ => (pq.1 - Finsupp.single (Fin.last n) 1, pq.2))
      ?_ ?_ ?_ ?_
    · intro pq hpq hne
      rw [HasAntidiagonal.mem_antidiagonal] at hpq ⊢
      have hpos : 1 ≤ pq.1 (Fin.last n) := by
        by_contra h0; apply hne
        have hz : pq.1 (Fin.last n) = 0 := by omega
        simp [hz]
      ext k; have hk := DFunLike.congr_fun hpq k
      by_cases hkl : k = Fin.last n
      · subst hkl; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same] at hk ⊢; omega
      · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_of_ne hkl, tsub_zero, add_zero] at hk ⊢; exact hk
    · intro p₁ _ hne₁ p₂ _ hne₂ h
      have h1 : 1 ≤ p₁.1 (Fin.last n) := by
        by_contra h0; apply hne₁
        have hz : p₁.1 (Fin.last n) = 0 := by omega
        simp [hz]
      have h2 : 1 ≤ p₂.1 (Fin.last n) := by
        by_contra h0; apply hne₂
        have hz : p₂.1 (Fin.last n) = 0 := by omega
        simp [hz]
      obtain ⟨h1eq, h2eq⟩ := Prod.mk.inj h
      refine Prod.ext ?_ h2eq
      ext k; have hk := DFunLike.congr_fun h1eq k
      by_cases hkl : k = Fin.last n
      · subst hkl; simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hk; omega
      · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hkl,
          tsub_zero] at hk; exact hk
    · intro q hq hne
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      refine ⟨(q.1 + Finsupp.single (Fin.last n) 1, q.2), ?_, ?_, ?_⟩
      · rw [HasAntidiagonal.mem_antidiagonal, add_right_comm, hq]
      · intro h0; apply hne
        rw [coeff_psPDerivLast]
        simpa [Finsupp.add_apply] using h0
      · exact Prod.ext (by ext k; simp) rfl
    · intro pq _ hne
      have hpos : 1 ≤ pq.1 (Fin.last n) := by
        by_contra h0; apply hne
        have hz : pq.1 (Fin.last n) = 0 := by omega
        simp [hz]
      have hrec : pq.1 - Finsupp.single (Fin.last n) 1 + Finsupp.single (Fin.last n) 1 = pq.1 := by
        ext k; by_cases hkl : k = Fin.last n
        · subst hkl; simp; omega
        · simp [Finsupp.single_eq_of_ne hkl]
      rw [coeff_psPDerivLast, hrec]
      have hnum : (pq.1 - Finsupp.single (Fin.last n) 1 : Fin (n + 1) →₀ ℕ) (Fin.last n) + 1 =
          pq.1 (Fin.last n) := by
        simp; omega
      rw [hnum]
  · refine Finset.sum_bij_ne_zero (fun pq _ _ => (pq.1, pq.2 - Finsupp.single (Fin.last n) 1))
      ?_ ?_ ?_ ?_
    · intro pq hpq hne
      rw [HasAntidiagonal.mem_antidiagonal] at hpq ⊢
      have hpos : 1 ≤ pq.2 (Fin.last n) := by
        by_contra h0; apply hne
        have hz : pq.2 (Fin.last n) = 0 := by omega
        simp [hz]
      ext k; have hk := DFunLike.congr_fun hpq k
      by_cases hkl : k = Fin.last n
      · subst hkl; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same] at hk ⊢; omega
      · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_of_ne hkl, tsub_zero, add_zero] at hk ⊢; exact hk
    · intro p₁ _ hne₁ p₂ _ hne₂ h
      have h1 : 1 ≤ p₁.2 (Fin.last n) := by
        by_contra h0; apply hne₁
        have hz : p₁.2 (Fin.last n) = 0 := by omega
        simp [hz]
      have h2 : 1 ≤ p₂.2 (Fin.last n) := by
        by_contra h0; apply hne₂
        have hz : p₂.2 (Fin.last n) = 0 := by omega
        simp [hz]
      obtain ⟨h1eq, h2eq⟩ := Prod.mk.inj h
      refine Prod.ext h1eq ?_
      ext k; have hk := DFunLike.congr_fun h2eq k
      by_cases hkl : k = Fin.last n
      · subst hkl; simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hk; omega
      · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hkl,
          tsub_zero] at hk; exact hk
    · intro q hq hne
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      refine ⟨(q.1, q.2 + Finsupp.single (Fin.last n) 1), ?_, ?_, ?_⟩
      · rw [HasAntidiagonal.mem_antidiagonal, ← add_assoc, hq]
      · intro h0; apply hne
        rw [coeff_psPDerivLast]
        simpa [Finsupp.add_apply] using h0
      · exact Prod.ext rfl (by ext k; simp)
    · intro pq _ hne
      have hpos : 1 ≤ pq.2 (Fin.last n) := by
        by_contra h0; apply hne
        have hz : pq.2 (Fin.last n) = 0 := by omega
        simp [hz]
      have hrec : pq.2 - Finsupp.single (Fin.last n) 1 + Finsupp.single (Fin.last n) 1 = pq.2 := by
        ext k; by_cases hkl : k = Fin.last n
        · subst hkl; simp; omega
        · simp [Finsupp.single_eq_of_ne hkl]
      rw [coeff_psPDerivLast, hrec]
      have hnum : (pq.2 - Finsupp.single (Fin.last n) 1 : Fin (n + 1) →₀ ℕ) (Fin.last n) + 1 =
          pq.2 (Fin.last n) := by
        simp; omega
      rw [hnum]

private theorem psPDerivLast_pow {E : Type*} [CommRing E] {n : ℕ}
    (S : MvPowerSeries (Fin (n + 1)) E) (e : ℕ) :
    psPDerivLast (S ^ e) = (e : E) • (S ^ (e - 1) * psPDerivLast S) := by
  induction e with
  | zero =>
    ext s
    rw [pow_zero, Nat.cast_zero, zero_smul, coeff_psPDerivLast, MvPowerSeries.coeff_zero,
      MvPowerSeries.coeff_one, ite_eq_right]
    · simp
    · intro h0; have := DFunLike.congr_fun h0 (Fin.last n); simp at this
  | succ k ih =>
    rw [pow_succ, psPDerivLast_mul, ih]
    rcases k with _ | k'
    · simp [pow_zero]
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [pow_succ]
      simp only [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
      ring

private theorem psPDerivLast_X_sub_rename {E : Type*} [CommRing E] {n : ℕ}
    (ψ : MvPowerSeries (Fin n) E) :
    psPDerivLast (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) = 1 := by
  ext s
  rw [coeff_psPDerivLast, map_sub, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one]
  have hren0 : MvPowerSeries.coeff (s + Finsupp.single (Fin.last n) 1)
      (MvPowerSeries.rename Fin.castSucc ψ) = 0 := by
    rw [MvPowerSeries.coeff_rename_eq_zero]
    rintro ⟨u, hu⟩
    have := DFunLike.congr_fun hu (Fin.last n)
    simp [Finsupp.mapDomain_of_notMem_range] at this
  rw [hren0, sub_zero]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · rw [ite_eq_right hs0, ite_eq_right]
    · simp
    · intro h; apply hs0
      ext k; have hk := DFunLike.congr_fun h k
      by_cases hkl : k = Fin.last n
      · subst hkl; simp at hk; omega
      · simpa [Finsupp.single_eq_of_ne hkl] using hk

private theorem psPDerivLast_coe {E : Type*} [CommRing E] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) E) :
    psPDerivLast (P : MvPowerSeries (Fin (n + 1)) E) =
      (MvPolynomial.pderiv (Fin.last n) P : MvPowerSeries (Fin (n + 1)) E) := by
  ext s
  rw [coeff_psPDerivLast, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_pderiv, mul_comm, Nat.cast_add, Nat.cast_one]

private theorem coeff_mul_ty_ge {E : Type*} [CommRing E] {n k : ℕ}
    {A B : MvPowerSeries (Fin (n + 2)) E}
    (hA : ∀ c, MvPowerSeries.coeff c A ≠ 0 →
      k ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1))) :
    ∀ c, MvPowerSeries.coeff c (A * B) ≠ 0 →
      k ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1)) := by
  classical
  intro c hc
  rw [MvPowerSeries.coeff_mul] at hc
  obtain ⟨pq, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hA pq.1 (left_ne_zero_of_mul hne)
  rw [HasAntidiagonal.mem_antidiagonal] at hpq
  have ht := DFunLike.congr_fun hpq (Fin.last n).castSucc
  have hy := DFunLike.congr_fun hpq (Fin.last (n + 1))
  simp only [Finsupp.coe_add, Pi.add_apply] at ht hy
  omega

private theorem coeff_pow_ty_ge {E : Type*} [CommRing E] {n : ℕ}
    {A : MvPowerSeries (Fin (n + 2)) E}
    (hA : ∀ c, MvPowerSeries.coeff c A ≠ 0 →
      1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1))) :
    ∀ (k : ℕ) (c : Fin (n + 2) →₀ ℕ), MvPowerSeries.coeff c (A ^ k) ≠ 0 →
      k ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1)) := by
  classical
  intro k
  induction k with
  | zero => intro c _; omega
  | succ k ih =>
    intro c hc
    rw [pow_succ, MvPowerSeries.coeff_mul] at hc
    obtain ⟨pq, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have h1 := ih pq.1 (left_ne_zero_of_mul hne)
    have h2 := hA pq.2 (right_ne_zero_of_mul hne)
    rw [HasAntidiagonal.mem_antidiagonal] at hpq
    have ht := DFunLike.congr_fun hpq (Fin.last n).castSucc
    have hy := DFunLike.congr_fun hpq (Fin.last (n + 1))
    simp only [Finsupp.coe_add, Pi.add_apply] at ht hy
    omega

private theorem exists_div_X_last_pow {E : Type*} [CommRing E] {n e : ℕ}
    {P : MvPolynomial (Fin (n + 2)) E}
    (h : ∀ c, P.coeff c ≠ 0 → e ≤ c (Fin.last (n + 1))) :
    ∃ D : MvPolynomial (Fin (n + 2)) E, P = MvPolynomial.X (Fin.last (n + 1)) ^ e * D := by
  classical
  let D : MvPolynomial (Fin (n + 2)) E :=
    ∑ c ∈ P.support, monomial (c - Finsupp.single (Fin.last (n + 1)) e) (P.coeff c)
  refine ⟨D, ?_⟩
  conv_lhs => rw [P.as_sum]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  refine congrArg (fun u => monomial u (P.coeff c)) ?_
  have hle := h c (Finsupp.mem_support_iff.mp hc)
  ext k; by_cases hkl : k = Fin.last (n + 1)
  · subst hkl; simp; omega
  · simp [Finsupp.single_eq_of_ne hkl]

private theorem coeff_lastVariableEquiv_coeff {E : Type*} [CommRing E] {m : ℕ}
    (P : MvPolynomial (Fin (m + 1)) E) (b : ℕ) (s : Fin m →₀ ℕ) :
    ((lastVariableEquiv E m P).coeff b).coeff s =
      P.coeff (finsuppOfFun <| Fin.lastCases b fun i => s i) := by
  classical
  have hmon (d : Fin (m + 1) →₀ ℕ) (r : E) :
      lastVariableEquiv E m (monomial d r) =
        Polynomial.C (monomial (finsuppOfFun fun i : Fin m => d i.castSucc) r) *
          Polynomial.X ^ d (Fin.last m) := by
    rw [monomial_eq, map_mul, lastVariableEquiv_C, Finsupp.prod, map_prod]
    have hsplit : d.support =
        (if d (Fin.last m) = 0 then ∅ else {Fin.last m}) ∪ d.support.erase (Fin.last m) := by
      ext k; by_cases hkl : k = Fin.last m
      · subst hkl; by_cases h0 : d (Fin.last m) = 0 <;> simp [Finsupp.mem_support_iff, h0]
      · by_cases h0 : d (Fin.last m) = 0 <;> simp [Finsupp.mem_support_iff, h0]
    have hdisj : Disjoint (if d (Fin.last m) = 0 then (∅ : Finset (Fin (m + 1))) else {Fin.last m})
        (d.support.erase (Fin.last m)) := by split_ifs <;> simp
    rw [hsplit, prod_union hdisj]
    have h1 : ∏ k ∈ (if d (Fin.last m) = 0 then (∅ : Finset (Fin (m + 1))) else {Fin.last m}),
        lastVariableEquiv E m (X k ^ d k) = Polynomial.X ^ d (Fin.last m) := by
      split_ifs with h0
      · simp [h0]
      · simp [lastVariableEquiv_X_last]
    have h2 : ∏ k ∈ d.support.erase (Fin.last m), lastVariableEquiv E m (X k ^ d k) =
        Polynomial.C (∏ i ∈ (finsuppOfFun fun i : Fin m => d i.castSucc).support,
          (X i : MvPolynomial (Fin m) E) ^ d i.castSucc) := by
      rw [map_prod]
      refine Finset.prod_bij (fun (k : Fin (m + 1)) (hk : k ∈ d.support.erase (Fin.last m)) =>
          (⟨k.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
            (fun heq => (mem_erase.mp hk).1 (Fin.ext heq))⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro k hk
        have hlt : k.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
          (fun heq => (mem_erase.mp hk).1 (Fin.ext heq))
        have hcs : (⟨k.1, hlt⟩ : Fin m).castSucc = k := Fin.ext rfl
        simp [Finsupp.mem_support_iff, hcs, Finsupp.mem_support_iff.mp (mem_erase.mp hk).2]
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        refine ⟨i.castSucc, mem_erase.mpr ⟨Fin.castSucc_ne_last i, ?_⟩, rfl⟩
        exact Finsupp.mem_support_iff.mpr (by simpa [Finsupp.mem_support_iff] using hi)
      · intro k hk
        have hlt : k.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
          (fun heq => (mem_erase.mp hk).1 (Fin.ext heq))
        have hcs : (⟨k.1, hlt⟩ : Fin m).castSucc = k := Fin.ext rfl
        have hX : lastVariableEquiv E m (X k) = Polynomial.C (X (⟨k.1, hlt⟩ : Fin m)) := by
          convert lastVariableEquiv_X_castSucc (R := E) (⟨k.1, hlt⟩ : Fin m); exact hcs.symm
        rw [map_pow, hX, Polynomial.C_pow, hcs]
    rw [h1, h2, mul_left_comm, ← map_mul, mul_comm, monomial_eq, Finsupp.prod]
    congr 2
  conv_lhs => rw [P.as_sum, map_sum]
  rw [show (∑ x ∈ P.support, lastVariableEquiv E m (monomial x (P.coeff x))).coeff b =
      Polynomial.lcoeff _ b (∑ x ∈ P.support, lastVariableEquiv E m (monomial x (P.coeff x))) from
      rfl,
    map_sum, MvPolynomial.coeff_sum]
  simp only [Polynomial.lcoeff_apply]
  set e : Fin (m + 1) →₀ ℕ := finsuppOfFun <| Fin.lastCases b fun i => s i
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · rw [hmon, Polynomial.coeff_C_mul_X_pow, ite_eq_left (by simp [e]), coeff_monomial,
      ite_eq_left]
      ext i; simp [e]
    · intro d _ hde
      rw [hmon, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hdb
      · rw [coeff_monomial, ite_eq_right]
        intro hs; apply hde; ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [e, hdb]
        · simpa [e] using DFunLike.congr_fun hs i
      · simp
    · intro h; exact False.elim (h he)
  · rw [MvPolynomial.notMem_support_iff.mp he]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [hmon, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hdb
    · rw [coeff_monomial, ite_eq_right]
      intro hs; apply he
      have hde : d = e := by
        ext k; refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [e, hdb]
        · simpa [e] using DFunLike.congr_fun hs i
      exact hde ▸ hd
    · simp

private theorem bivarLastCoeff_coeff {E : Type*} [CommRing E] {n : ℕ} (a b : ℕ)
    (H : MvPolynomial (Fin (n + 2)) E) (s : Fin n →₀ ℕ) :
    (bivarLastCoeff a b H).coeff s =
      H.coeff (finsuppOfFun <| Fin.lastCases b (Fin.lastCases a fun i => s i)) :=
  coeff_bivarLastCoeff a b H s

/-- **Multivariate polynomial Furstenberg blowup extraction.**
Given `P_sh(x, y) = (y - ψ(x))^e * Q(x, y)` with `ψ(0) = 0`, `γ = Q(0, 0) ≠ 0`, and `e ≥ 1`
over a characteristic-zero field `E`, there exist polynomials `D_poly, N_poly` with
`blowPoly P_sh = y^e * D_poly` and `y^2 * blowPoly (∂_y P_sh) = y^e * N_poly` such that for every
`r ≥ 1`, letting `R_poly = 1 - γ⁻¹ * D_poly` and
`H_poly = (e * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k`, the `[t^r y^r]` coefficient
`bivarLastCoeff r r H_poly` equals the degree-`r` homogeneous part of `ψ`. -/
theorem blowup_furstenberg_extract {E : Type*} [Field E] [CharZero E] {n e : ℕ}
    (he1 : 1 ≤ e) {P_sh : MvPolynomial (Fin (n + 1)) E}
    {ψ : MvPowerSeries (Fin n) E} {Q : MvPowerSeries (Fin (n + 1)) E}
    (hψ0 : MvPowerSeries.constantCoeff ψ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : (P_sh : MvPowerSeries (Fin (n + 1)) E) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) ^ e * Q) :
    let γ : E := MvPowerSeries.constantCoeff Q
    ∃ D_poly N_poly : MvPolynomial (Fin (n + 2)) E,
      blowPoly P_sh = MvPolynomial.X (Fin.last (n + 1)) ^ e * D_poly ∧
      MvPolynomial.X (Fin.last (n + 1)) ^ 2 * blowPoly (MvPolynomial.pderiv (Fin.last n) P_sh) =
        MvPolynomial.X (Fin.last (n + 1)) ^ e * N_poly ∧
      ∀ r : ℕ, 1 ≤ r →
        let R_poly : MvPolynomial (Fin (n + 2)) E := 1 - MvPolynomial.C γ⁻¹ * D_poly
        let H_poly : MvPolynomial (Fin (n + 2)) E :=
          MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
        ∀ s : Fin n →₀ ℕ,
          (bivarLastCoeff r r H_poly).coeff s =
            if s.degree = r then MvPowerSeries.coeff s ψ else 0 := by
  intro γ
  set y : MvPowerSeries (Fin (n + 2)) E := MvPowerSeries.X (Fin.last (n + 1))
  let Ψ₁ : MvPowerSeries (Fin (n + 2)) E := fun c =>
    if c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
        c (Fin.last n).castSucc = c (Fin.last (n + 1)) + 1 then
      MvPowerSeries.coeff (finsuppOfFun fun i : Fin n => c i.castSucc.castSucc) ψ
    else 0
  have hΨ₁_coeff (c : Fin (n + 2) →₀ ℕ) :
      MvPowerSeries.coeff c Ψ₁ =
        if c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
            c (Fin.last n).castSucc = c (Fin.last (n + 1)) + 1 then
          MvPowerSeries.coeff (finsuppOfFun fun i : Fin n => c i.castSucc.castSucc) ψ
        else 0 := rfl
  have hΨ₁_supp : ∀ c, MvPowerSeries.coeff c Ψ₁ ≠ 0 →
      c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
      c (Fin.last n).castSucc = c (Fin.last (n + 1)) + 1 := by
    intro c hc; by_contra hnot; apply hc; rw [hΨ₁_coeff, ite_eq_right hnot]
  have hΨ₁_0 : MvPowerSeries.constantCoeff Ψ₁ = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hΨ₁_coeff, ite_eq_right]; simp
  have hyΨ₁ : y * Ψ₁ = blowPS (MvPowerSeries.rename Fin.castSucc ψ) := by
    ext c
    have hmul : MvPowerSeries.coeff c (y * Ψ₁) =
        if 1 ≤ c (Fin.last (n + 1)) then
          MvPowerSeries.coeff (c - Finsupp.single (Fin.last (n + 1)) 1) Ψ₁
        else 0 := by
      rw [show y = MvPowerSeries.monomial (Finsupp.single (Fin.last (n + 1)) 1) 1 from
        X_eq_monomial _, MvPowerSeries.coeff_monomial_mul]
      by_cases h1 : 1 ≤ c (Fin.last (n + 1))
      · rw [ite_eq_left (Finsupp.single_le_iff.mpr h1), ite_eq_left h1, one_mul]
      · rw [ite_eq_right (fun h => h1 (Finsupp.single_le_iff.mp h)), ite_eq_right h1]
    rw [hmul, hΨ₁_coeff, coeff_blowPS]
    have hnot_zero : ∀ u : Fin n →₀ ℕ, u = 0 → MvPowerSeries.coeff u ψ = 0 := by
      rintro u rfl; exact hψ0
    by_cases hc : c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
        c (Fin.last n).castSucc ≤ c (Fin.last (n + 1))
    · rw [ite_eq_left hc]
      set s_in : Fin (n + 1) →₀ ℕ := finsuppOfFun <|
        Fin.lastCases (c (Fin.last (n + 1)) - c (Fin.last n).castSucc)
          (fun i => c i.castSucc.castSucc)
      by_cases hcy : c (Fin.last n).castSucc = c (Fin.last (n + 1))
      · have hs_last : s_in (Fin.last n) = 0 := by simp [s_in, hcy]
        have hs_eq : s_in = Finsupp.embDomain Fin.castSuccEmb
            (finsuppOfFun fun i : Fin n => c i.castSucc.castSucc) := by
          ext k; refine Fin.lastCases ?_ (fun i => ?_) k
          · rw [hs_last, Finsupp.embDomain_of_notMem_range]
            rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
          · simpa [s_in] using (Finsupp.embDomain_apply_self Fin.castSuccEmb
              (finsuppOfFun fun i : Fin n => c i.castSucc.castSucc) i).symm
        rw [hs_eq, show (MvPowerSeries.rename Fin.castSucc ψ) =
          MvPowerSeries.rename Fin.castSuccEmb ψ from rfl, MvPowerSeries.coeff_embDomain_rename]
        by_cases hy1 : 1 ≤ c (Fin.last (n + 1))
        · rw [ite_eq_left hy1, ite_eq_left]
          · congr 1; ext i; simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _)]
          · refine ⟨?_, ?_⟩
            · simp only [Finsupp.coe_tsub, Pi.sub_apply,
                Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _), tsub_zero]; exact hc.1
            · simp only [Finsupp.coe_tsub, Pi.sub_apply,
                Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _), Finsupp.single_eq_same,
                tsub_zero]; omega
        · rw [ite_eq_right hy1]
          have hc0 : (finsuppOfFun fun i : Fin n => c i.castSucc.castSucc) = 0 := by
            ext i; simp only [finsuppOfFun_apply, Finsupp.coe_zero, Pi.zero_apply]
            have hsum0 : ∑ j : Fin n, c j.castSucc.castSucc = 0 := by omega
            exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j : Fin n =>
              c j.castSucc.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum0)
          exact (hnot_zero _ hc0).symm
      · have hren0 : MvPowerSeries.coeff s_in (MvPowerSeries.rename Fin.castSucc ψ) = 0 := by
          rw [MvPowerSeries.coeff_rename_eq_zero]
          rintro ⟨u, hu⟩
          have := DFunLike.congr_fun hu (Fin.last n)
          simp only [Finsupp.mapDomain_of_notMem_range, Set.mem_range, Fin.castSucc_ne_last,
            exists_false, not_false_eq_true, s_in, finsuppOfFun_apply, Fin.lastCases_last] at this
          omega
        rw [hren0]
        split_ifs with hy1 hcond
        · exfalso; simp only [Finsupp.coe_tsub, Pi.sub_apply,
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _), Finsupp.single_eq_same,
            tsub_zero] at hcond; omega
        · rfl
        · rfl
    · rw [ite_eq_right hc]
      split_ifs with hy1 hcond
      · exfalso; apply hc
        simp only [Finsupp.coe_tsub, Pi.sub_apply,
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _), Finsupp.single_eq_same,
          tsub_zero] at hcond
        exact ⟨hcond.1, by omega⟩
      · rfl
      · rfl
  set U : MvPowerSeries (Fin (n + 2)) E := 1 - Ψ₁
  set Q₁ : MvPowerSeries (Fin (n + 2)) E := blowPS Q
  set D_ps : MvPowerSeries (Fin (n + 2)) E := U ^ e * Q₁
  set N_ps : MvPowerSeries (Fin (n + 2)) E :=
    y * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁ + y * U ^ e * blowPS (psPDerivLast Q))
  have hPblow_ps : (blowPoly P_sh : MvPowerSeries (Fin (n + 2)) E) = y ^ e * D_ps := by
    rw [coe_blowPoly, hfac, map_mul, map_pow, map_sub, blowPS_X_last, ← hyΨ₁]
    have hyU : y - y * Ψ₁ = y * U := by ring
    rw [hyU, mul_pow]; ring
  have hdPblow_ps : (((MvPolynomial.X (Fin.last (n + 1)) ^ 2 *
      blowPoly (MvPolynomial.pderiv (Fin.last n) P_sh) : MvPolynomial (Fin (n + 2)) E)) :
      MvPowerSeries (Fin (n + 2)) E) = y ^ e * N_ps := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X, coe_blowPoly,
      ← psPDerivLast_coe, hfac, psPDerivLast_mul, psPDerivLast_pow, psPDerivLast_X_sub_rename,
      mul_one, Algebra.smul_def, MvPowerSeries.algebraMap_apply, map_add, map_mul, map_mul,
      map_mul, blowPS_C, map_pow, map_pow, map_sub, blowPS_X_last, ← hyΨ₁]
    have hyU : y - y * Ψ₁ = y * U := by ring
    rw [hyU, mul_pow, mul_pow]
    have he_eq : y ^ 2 * (MvPowerSeries.C (e : E) * (y ^ (e - 1) * U ^ (e - 1)) * Q₁) =
        y ^ e * (y * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁)) := by
      have hpow : y ^ 2 * y ^ (e - 1) = y ^ e * y := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      calc y ^ 2 * (MvPowerSeries.C (e : E) * (y ^ (e - 1) * U ^ (e - 1)) * Q₁)
          = (y ^ 2 * y ^ (e - 1)) * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁) := by ring
        _ = (y ^ e * y) * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁) := by rw [hpow]
        _ = y ^ e * (y * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁)) := by ring
    change y ^ 2 * (MvPowerSeries.C (e : E) * (y ^ (e - 1) * U ^ (e - 1)) * Q₁ +
      (y ^ e * U ^ e) * blowPS (psPDerivLast Q)) = y ^ e * N_ps
    rw [mul_add, he_eq]; ring
  have hy_ge_of_mul_pow {S : MvPowerSeries (Fin (n + 2)) E} :
      ∀ c, MvPowerSeries.coeff c (y ^ e * S) ≠ 0 → e ≤ c (Fin.last (n + 1)) := by
    intro c hc
    have hpow : y ^ e = MvPowerSeries.monomial (Finsupp.single (Fin.last (n + 1)) e) 1 := by
      rw [show y = MvPowerSeries.monomial (Finsupp.single (Fin.last (n + 1)) 1) 1 from
        X_eq_monomial _, MvPowerSeries.monomial_pow, one_pow,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hpow, MvPowerSeries.coeff_monomial_mul] at hc
    by_contra hlt
    apply hc; rw [ite_eq_right]; intro hle
    exact hlt (Finsupp.single_le_iff.mp hle)
  obtain ⟨D_poly, hD_poly⟩ := exists_div_X_last_pow (e := e) (P := blowPoly P_sh)
    (fun c hc => hy_ge_of_mul_pow c (by rwa [← hPblow_ps, MvPolynomial.coeff_coe]))
  obtain ⟨N_poly, hN_poly⟩ := exists_div_X_last_pow (e := e)
    (P := MvPolynomial.X (Fin.last (n + 1)) ^ 2 * blowPoly (MvPolynomial.pderiv (Fin.last n) P_sh))
    (fun c hc => hy_ge_of_mul_pow c (by rwa [← hdPblow_ps, MvPolynomial.coeff_coe]))
  have hy_pow_ne : y ^ e ≠ 0 := by
    intro h0
    have := congrArg (MvPowerSeries.coeff (Finsupp.single (Fin.last (n + 1)) e)) h0
    have hpow : y ^ e = MvPowerSeries.monomial (Finsupp.single (Fin.last (n + 1)) e) 1 := by
      rw [show y = MvPowerSeries.monomial (Finsupp.single (Fin.last (n + 1)) 1) 1 from
        X_eq_monomial _, MvPowerSeries.monomial_pow, one_pow,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hpow, MvPowerSeries.coeff_monomial, ite_eq_left rfl, MvPowerSeries.coeff_zero] at this
    exact one_ne_zero this
  have hD_coe : (D_poly : MvPowerSeries (Fin (n + 2)) E) = D_ps := by
    apply mul_left_cancel₀ hy_pow_ne
    rw [← hPblow_ps, hD_poly, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  have hN_coe : (N_poly : MvPowerSeries (Fin (n + 2)) E) = N_ps := by
    apply mul_left_cancel₀ hy_pow_ne
    rw [← hdPblow_ps, hN_poly, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  refine ⟨D_poly, N_poly, hD_poly, hN_poly, ?_⟩
  intro r hr1
  dsimp only
  set R_poly : MvPolynomial (Fin (n + 2)) E := 1 - MvPolynomial.C γ⁻¹ * D_poly
  set H_poly : MvPolynomial (Fin (n + 2)) E :=
    MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
  set R_ps : MvPowerSeries (Fin (n + 2)) E := 1 - MvPowerSeries.C γ⁻¹ * D_ps
  have hR_coe : (R_poly : MvPowerSeries (Fin (n + 2)) E) = R_ps := by
    change MvPolynomial.coeToMvPowerSeries.ringHom R_poly = R_ps
    simp only [R_poly, R_ps, map_sub, map_one, map_mul]
    rw [show MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C γ⁻¹ :
        MvPolynomial (Fin (n + 2)) E) = MvPowerSeries.C γ⁻¹ from MvPolynomial.coe_C _,
      show MvPolynomial.coeToMvPowerSeries.ringHom D_poly = D_ps from hD_coe]
  have hU0 : MvPowerSeries.constantCoeff U = 1 := by simp [U, hΨ₁_0]
  have hQ₁0 : MvPowerSeries.constantCoeff Q₁ = γ := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_blowPS, ite_eq_left (by simp)]
    rw [show γ = MvPowerSeries.coeff 0 Q from rfl]
    refine congrArg (fun u => MvPowerSeries.coeff u Q) ?_
    ext k; refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
  have hD0 : MvPowerSeries.constantCoeff D_ps = γ := by simp [D_ps, hU0, hQ₁0]
  have hR0 : MvPowerSeries.constantCoeff R_ps = 0 := by
    simp only [R_ps, map_sub, map_one, map_mul, MvPowerSeries.constantCoeff_C, hD0]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ hQ0).symm
  have hR_supp : ∀ c, MvPowerSeries.coeff c R_ps ≠ 0 →
      1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1)) := by
    have hD_supp : ∀ c, MvPowerSeries.coeff c D_ps ≠ 0 →
        c = 0 ∨ 1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1)) := by
      have hU_supp : ∀ c, MvPowerSeries.coeff c U ≠ 0 →
          c = 0 ∨ 1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1)) := by
        intro c hc
        by_cases hc0 : c = 0
        · exact Or.inl hc0
        · right
          rw [show U = 1 - Ψ₁ from rfl, map_sub, MvPowerSeries.coeff_one, ite_eq_right hc0,
            zero_sub, neg_ne_zero] at hc
          have h1 := (hΨ₁_supp c hc).2; omega
      have hmul_supp : ∀ {A B : MvPowerSeries (Fin (n + 2)) E},
          (∀ c, MvPowerSeries.coeff c A ≠ 0 →
            c = 0 ∨ 1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1))) →
          (∀ c, MvPowerSeries.coeff c B ≠ 0 →
            c = 0 ∨ 1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1))) →
          ∀ c, MvPowerSeries.coeff c (A * B) ≠ 0 →
            c = 0 ∨ 1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1)) := by
        classical
        intro A B hA hB c hc
        rw [MvPowerSeries.coeff_mul] at hc
        obtain ⟨pq, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        rw [HasAntidiagonal.mem_antidiagonal] at hpq
        rcases hA pq.1 (left_ne_zero_of_mul hne) with h1 | h1
        · rcases hB pq.2 (right_ne_zero_of_mul hne) with h2 | h2
          · left; rw [← hpq, h1, h2, add_zero]
          · right; rw [← hpq, h1, zero_add]; exact h2
        · right
          have ht := DFunLike.congr_fun hpq (Fin.last n).castSucc
          have hy := DFunLike.congr_fun hpq (Fin.last (n + 1))
          simp only [Finsupp.coe_add, Pi.add_apply] at ht hy; omega
      have hUe_supp : ∀ (k : ℕ) (c : Fin (n + 2) →₀ ℕ), MvPowerSeries.coeff c (U ^ k) ≠ 0 →
          c = 0 ∨ 1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1)) := by
        intro k; induction k with
        | zero =>
          intro c hc; left; by_contra hc0
          rw [pow_zero, MvPowerSeries.coeff_one, ite_eq_right hc0] at hc; exact hc rfl
        | succ k ih => rw [pow_succ]; exact hmul_supp ih hU_supp
      have hQ₁_supp : ∀ c, MvPowerSeries.coeff c Q₁ ≠ 0 →
          c = 0 ∨ 1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1)) := by
        intro c hc
        have hsup := blowPS_support_le Q c hc
        by_cases ht0 : c (Fin.last n).castSucc = 0 ∧ c (Fin.last (n + 1)) = 0
        · left; ext k
          refine Fin.lastCases ht0.2 (Fin.lastCases ht0.1 fun i => ?_) k
          have hsum0 : ∑ j : Fin n, c j.castSucc.castSucc = 0 := by rw [← hsup.1, ht0.1]
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j : Fin n =>
            c j.castSucc.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum0)
        · right; omega
      exact hmul_supp (hUe_supp e) hQ₁_supp
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hc hR0
    rw [show R_ps = 1 - MvPowerSeries.C γ⁻¹ * D_ps from rfl, map_sub, MvPowerSeries.coeff_one,
      ite_eq_right hc0, zero_sub, neg_ne_zero, MvPowerSeries.coeff_C_mul] at hc
    exact (hD_supp c (right_ne_zero_of_mul hc)).resolve_left hc0
  set V : MvPowerSeries (Fin (n + 2)) E := U.invOfUnit 1
  have hUV : U * V = 1 := MvPowerSeries.mul_invOfUnit U 1 (by simpa using hU0)
  set Qinv : MvPowerSeries (Fin (n + 1)) E := Q.invOfUnit (Units.mk0 γ hQ0)
  have hQQinv : Q * Qinv = 1 := MvPowerSeries.mul_invOfUnit Q (Units.mk0 γ hQ0) rfl
  have hQ₁inv : Q₁ * blowPS Qinv = 1 := by
    rw [show Q₁ = blowPS Q from rfl, ← map_mul, hQQinv, map_one]
  set W_ps : MvPowerSeries (Fin (n + 2)) E :=
    y * V + MvPowerSeries.C (e : E)⁻¹ * y ^ 2 * blowPS (psPDerivLast Q * Qinv)
  have he_ne : (e : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDW : D_ps * W_ps = MvPowerSeries.C (e : E)⁻¹ * N_ps := by
    have hUe : U ^ e * V = U ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_assoc, hUV, mul_one]
    have heinv : MvPowerSeries.C (e : E)⁻¹ * MvPowerSeries.C (e : E) =
        (1 : MvPowerSeries (Fin (n + 2)) E) := by
      rw [← map_mul, inv_mul_cancel₀ he_ne, map_one]
    calc D_ps * W_ps
        = y * (U ^ e * V) * Q₁ +
            MvPowerSeries.C (e : E)⁻¹ * y ^ 2 * U ^ e * (Q₁ * blowPS Qinv) *
              blowPS (psPDerivLast Q) := by
          simp only [D_ps, W_ps, map_mul]; ring
      _ = y * U ^ (e - 1) * Q₁ +
            MvPowerSeries.C (e : E)⁻¹ * y ^ 2 * U ^ e * blowPS (psPDerivLast Q) := by
          rw [hUe, hQ₁inv, mul_one]
      _ = MvPowerSeries.C (e : E)⁻¹ * N_ps := by
          calc y * U ^ (e - 1) * Q₁ +
                MvPowerSeries.C (e : E)⁻¹ * y ^ 2 * U ^ e * blowPS (psPDerivLast Q)
              = (MvPowerSeries.C (e : E)⁻¹ * MvPowerSeries.C (e : E)) *
                  (y * U ^ (e - 1) * Q₁) +
                MvPowerSeries.C (e : E)⁻¹ * (y * (y * U ^ e * blowPS (psPDerivLast Q))) := by
                rw [heinv, one_mul]; ring
            _ = MvPowerSeries.C (e : E)⁻¹ * N_ps := by simp only [N_ps]; ring
  have hH_sub_W : (H_poly : MvPowerSeries (Fin (n + 2)) E) - W_ps =
      -(R_ps ^ (2 * r + 1) * W_ps) := by
    have hH_coe : (H_poly : MvPowerSeries (Fin (n + 2)) E) =
        MvPowerSeries.C ((e : E) * γ)⁻¹ * N_ps * ∑ k ∈ range (2 * r + 1), R_ps ^ k := by
      change MvPolynomial.coeToMvPowerSeries.ringHom H_poly = _
      simp only [H_poly, map_mul, map_sum, map_pow]
      have hC : MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C ((e : E) * γ)⁻¹ :
          MvPolynomial (Fin (n + 2)) E) = MvPowerSeries.C ((e : E) * γ)⁻¹ := MvPolynomial.coe_C _
      rw [hC, show MvPolynomial.coeToMvPowerSeries.ringHom N_poly = N_ps from hN_coe]
      congr 1; refine sum_congr rfl fun k _ => ?_
      rw [show MvPolynomial.coeToMvPowerSeries.ringHom R_poly = R_ps from hR_coe]
    have hgeom : (1 - R_ps) * ∑ k ∈ range (2 * r + 1), R_ps ^ k = 1 - R_ps ^ (2 * r + 1) := by
      rw [mul_comm]; exact geom_sum_mul_neg R_ps (2 * r + 1)
    have h1R : 1 - R_ps = MvPowerSeries.C γ⁻¹ * D_ps := by simp [R_ps]
    have hcoef : MvPowerSeries.C ((e : E) * γ)⁻¹ * N_ps = (1 - R_ps) * W_ps := by
      rw [mul_inv, mul_comm (e : E)⁻¹, map_mul, mul_assoc, ← hDW, ← mul_assoc, ← h1R]
    rw [hH_coe, hcoef, mul_right_comm, hgeom]; ring
  have hV_sub : V - ∑ k ∈ range (2 * r + 1), Ψ₁ ^ k = Ψ₁ ^ (2 * r + 1) * V := by
    have hgeom : U * ∑ k ∈ range (2 * r + 1), Ψ₁ ^ k = 1 - Ψ₁ ^ (2 * r + 1) := by
      rw [show U = 1 - Ψ₁ from rfl, mul_comm]; exact geom_sum_mul_neg Ψ₁ (2 * r + 1)
    calc V - ∑ k ∈ range (2 * r + 1), Ψ₁ ^ k
        = (1 - U * ∑ k ∈ range (2 * r + 1), Ψ₁ ^ k) * V := by
          rw [sub_mul, one_mul, mul_right_comm, hUV, one_mul]
      _ = Ψ₁ ^ (2 * r + 1) * V := by rw [hgeom]; ring
  have hΨ₁_pow_rel : ∀ (k : ℕ) (c : Fin (n + 2) →₀ ℕ),
      MvPowerSeries.coeff c (Ψ₁ ^ k) ≠ 0 →
      c (Fin.last n).castSucc = c (Fin.last (n + 1)) + k := by
    classical
    intro k; induction k with
    | zero =>
      intro c hc; rw [pow_zero, MvPowerSeries.coeff_one] at hc
      by_cases hc0 : c = 0
      · subst hc0; simp
      · exact False.elim (hc (ite_eq_right hc0))
    | succ k ih =>
      intro c hc
      rw [pow_succ, MvPowerSeries.coeff_mul] at hc
      obtain ⟨pq, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have h1 := ih pq.1 (left_ne_zero_of_mul hne)
      have h2 := (hΨ₁_supp pq.2 (right_ne_zero_of_mul hne)).2
      rw [HasAntidiagonal.mem_antidiagonal] at hpq
      have ht := DFunLike.congr_fun hpq (Fin.last n).castSucc
      have hy := DFunLike.congr_fun hpq (Fin.last (n + 1))
      simp only [Finsupp.coe_add, Pi.add_apply] at ht hy
      omega
  intro s
  rw [bivarLastCoeff_coeff]
  set c : Fin (n + 2) →₀ ℕ := finsuppOfFun <| Fin.lastCases r (Fin.lastCases r fun i => s i)
  have hct : c (Fin.last n).castSucc = r := by simp [c]
  have hcy : c (Fin.last (n + 1)) = r := by simp [c]
  have hH_eq_W : H_poly.coeff c = MvPowerSeries.coeff c W_ps := by
    have hdiff0 : MvPowerSeries.coeff c ((H_poly : MvPowerSeries (Fin (n + 2)) E) - W_ps) = 0 := by
      rw [hH_sub_W, map_neg, neg_eq_zero]
      by_contra hne
      have hge := coeff_mul_ty_ge (coeff_pow_ty_ge hR_supp (2 * r + 1)) c hne
      omega
    have := sub_eq_zero.mp (by simpa using hdiff0)
    simpa [MvPolynomial.coeff_coe] using this
  rw [hH_eq_W]
  have hQterm0 : MvPowerSeries.coeff c
      (MvPowerSeries.C (e : E)⁻¹ * y ^ 2 * blowPS (psPDerivLast Q * Qinv)) = 0 := by
    rw [mul_assoc, MvPowerSeries.coeff_C_mul]
    have h0 : MvPowerSeries.coeff c (y ^ 2 * blowPS (psPDerivLast Q * Qinv)) = 0 := by
      have hpow : y ^ 2 = MvPowerSeries.monomial (Finsupp.single (Fin.last (n + 1)) 2) 1 := by
        rw [show y = MvPowerSeries.monomial (Finsupp.single (Fin.last (n + 1)) 1) 1 from
          X_eq_monomial _, MvPowerSeries.monomial_pow, one_pow,
          Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hpow, MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle
      · rw [one_mul]
        by_contra hne
        have hsup := (blowPS_support_le _ _ hne).2
        have hle2 : 2 ≤ c (Fin.last (n + 1)) := Finsupp.single_le_iff.mp hle
        simp only [Finsupp.coe_tsub, Pi.sub_apply,
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _), Finsupp.single_eq_same,
          tsub_zero] at hsup
        omega
      · rfl
    rw [h0, mul_zero]
  rw [show W_ps = y * V + _ from rfl, map_add, hQterm0, add_zero]
  have hV_trunc : MvPowerSeries.coeff c (y * V) =
      MvPowerSeries.coeff c (y * ∑ k ∈ range (2 * r + 1), Ψ₁ ^ k) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← mul_sub, hV_sub, mul_left_comm]
    by_contra hne
    have hΨ_ty : ∀ d, MvPowerSeries.coeff d Ψ₁ ≠ 0 →
        1 ≤ d (Fin.last n).castSucc + d (Fin.last (n + 1)) := by
      intro d hd; have := (hΨ₁_supp d hd).2; omega
    have hge := coeff_mul_ty_ge (coeff_pow_ty_ge hΨ_ty (2 * r + 1)) c hne
    omega
  rw [hV_trunc, Finset.mul_sum, map_sum, Finset.sum_eq_single 1]
  · rw [pow_one, hyΨ₁, coeff_blowPS]
    have hsum_c : ∑ i : Fin n, c i.castSucc.castSucc = s.degree := by
      change ∑ i : Fin n, c i.castSucc.castSucc = ∑ i ∈ s.support, s i
      rw [sum_subset (subset_univ s.support)
        (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
      refine sum_congr rfl fun i _ => by simp [c]
    by_cases hsr : s.degree = r
    · rw [ite_eq_left hsr, ite_eq_left ⟨by rw [hct, hsum_c, hsr], by omega⟩]
      have hs_eq : (finsuppOfFun <|
          Fin.lastCases (c (Fin.last (n + 1)) - c (Fin.last n).castSucc)
            fun i => c i.castSucc.castSucc) = Finsupp.embDomain Fin.castSuccEmb s := by
        ext k; refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [finsuppOfFun_apply, Fin.lastCases_last, hct, hcy, Nat.sub_self,
            Finsupp.embDomain_of_notMem_range]
          rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
        · simpa [c] using (Finsupp.embDomain_apply_self Fin.castSuccEmb s i).symm
      rw [hs_eq, show (MvPowerSeries.rename Fin.castSucc ψ) =
        MvPowerSeries.rename Fin.castSuccEmb ψ from rfl, MvPowerSeries.coeff_embDomain_rename]
    · rw [ite_eq_right hsr, ite_eq_right]
      rintro ⟨ht, _⟩; exact hsr (by omega)
  · intro k _ hk1
    rw [show y = MvPowerSeries.monomial (Finsupp.single (Fin.last (n + 1)) 1) 1 from
      X_eq_monomial _, MvPowerSeries.coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]
      by_contra hne
      have hrel := hΨ₁_pow_rel k _ hne
      have h1 : 1 ≤ c (Fin.last (n + 1)) := Finsupp.single_le_iff.mp hle
      simp only [Finsupp.coe_tsub, Pi.sub_apply,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _), Finsupp.single_eq_same,
        tsub_zero] at hrel
      omega
    · rfl
  · intro h1; exact False.elim (h1 (mem_range.mpr (by omega)))

end PaperLib.PowerSeries
