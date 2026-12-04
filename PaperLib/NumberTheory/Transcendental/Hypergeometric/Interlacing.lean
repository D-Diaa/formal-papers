/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.FactorialRatio
public import TauCeti.RingTheory.PowerSeries.Rescale

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Sort
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Beukers–Heckman Interlacing Parameters for Balanced Integral Factorial Ratios

This module extracts the reduced generalized hypergeometric parameters
$(\boldsymbol{\alpha}, \boldsymbol{\beta}) \in (\mathbb{Q} \cap (0, 1])^m$ attached to a strictly
positive, balanced, integral factorial ratio pair $(\mathbf{c}, \mathbf{d}) \in \mathbb{N}^\ell
\times \mathbb{N}^{\ell + 1}$ whose Landau step function $u_{\mathbf{c}, \mathbf{d}}(x) \ge 0$
for all $x \in \mathbb{R}$, establishing:

1. **Pochhammer factorization**: rewriting `term c d n` as
   `C ^ n * hypergeomCoeff α β n` for an explicit positive scale `C > 0`.
2. **Strict interlacing and reflection symmetry**:
   $0 < \alpha_0 < \beta_0 < \alpha_1 < \beta_1 < \dots < \alpha_{m - 1} < \beta_{m - 1} = 1$,
   together with $\alpha_{m - 1 - i} = 1 - \alpha_i$ and $\beta_{m - 2 - j} = 1 - \beta_j$, so
   $\sum_j \beta_j - \sum_i \alpha_i = 1 / 2$.
3. **Integral cyclotomic companion polynomials**: the monic polynomials
   $P(T) = \prod_i (T - e^{2\pi i \alpha_i})$ and $Q(T) = \prod_j (T - e^{2\pi i \beta_j})$ lie in
   $\mathbb{Z}[T]$ with $|P(0)| = |Q(0)| = 1$.

## Main definitions

* `PaperLib.Hypergeometric.hypergeomCoeff`, `PaperLib.Hypergeometric.hypergeomSeries`: normalized
  generalized hypergeometric coefficients and formal power series ${}_m F_{m - 1}$.
* `PaperLib.Hypergeometric.InterlacingPair`: bundled strictly interlacing, symmetric rational
  parameters together with their integral companion polynomials $P, Q \in \mathbb{Z}[T]$.

## Main results

* `PaperLib.Hypergeometric.exists_interlacingPair_of_landauStep_nonneg`: extracts
  `InterlacingPair` and the rescaled series identity `series c d = PowerSeries.rescale C
  (hypergeomSeries data.α data.β)` from strict positivity, balance, and Landau step nonnegativity.

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95 (1989), no. 2, 325–354. DOI: 10.1007/BF01393900.
* F. Rodriguez-Villegas, *Integral ratios of factorials and algebraic hypergeometric functions*,
  Oberwolfach Reports 2 (2005), 1814–1816; arXiv:math/0701362.
* J. W. Bober, *Factorial ratios, hypergeometric series, and a family of step functions*,
  J. Lond. Math. Soc. (2) 79 (2009), no. 2, 422–444. DOI: 10.1112/jlms/jdn078.

## Tags

factorial ratio, hypergeometric series, Pochhammer symbol, interlacing, cyclotomic polynomial
-/

public section

open Finset
open scoped Nat Polynomial PowerSeries

namespace PaperLib.Hypergeometric

/-- Normalized generalized hypergeometric coefficient
`∏ i, (α i)_n / ∏ j, (β j)_n` in `ℚ`, where `(a)_n = (ascPochhammer ℚ n).eval a`. -/
noncomputable def hypergeomCoeff {m : ℕ} (α β : Fin m → ℚ) (n : ℕ) : ℚ :=
  (∏ i : Fin m, (ascPochhammer ℚ n).eval (α i)) /
    (∏ j : Fin m, (ascPochhammer ℚ n).eval (β j))

/-- Definitional unfolding of `PaperLib.Hypergeometric.hypergeomCoeff`. -/
theorem hypergeomCoeff_def {m : ℕ} (α β : Fin m → ℚ) (n : ℕ) :
    hypergeomCoeff α β n =
      (∏ i : Fin m, (ascPochhammer ℚ n).eval (α i)) /
        (∏ j : Fin m, (ascPochhammer ℚ n).eval (β j)) := by
  rw [hypergeomCoeff]

/-- Formal generalized hypergeometric series
`${}_m F_{m - 1}(\alpha; \beta; X) = \sum_{n \ge 0} \mathrm{hypergeomCoeff}(\alpha, \beta, n) X^n`
in `ℚ⟦X⟧`. -/
noncomputable def hypergeomSeries {m : ℕ} (α β : Fin m → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (hypergeomCoeff α β)

/-- Definitional unfolding of `PaperLib.Hypergeometric.hypergeomSeries`. -/
theorem hypergeomSeries_def {m : ℕ} (α β : Fin m → ℚ) :
    hypergeomSeries α β = PowerSeries.mk (hypergeomCoeff α β) := by
  rw [hypergeomSeries]

@[simp]
theorem coeff_hypergeomSeries {m : ℕ} (α β : Fin m → ℚ) (n : ℕ) :
    PowerSeries.coeff n (hypergeomSeries α β) = hypergeomCoeff α β n := by
  rw [hypergeomSeries_def, PowerSeries.coeff_mk]

/-- Bundled Beukers–Heckman interlacing data for a balanced integral factorial ratio with
$\kappa = \ell + 1$: strictly interlacing, reflection-symmetric rational parameter tuples
`α, β : Fin m → ℚ` (`m ≥ 1`) together with monic integer polynomials `polyA, polyB : ℤ[X]` whose
complex roots are `exp (2 π i α i)` and `exp (2 π i β j)`. -/
structure InterlacingPair where
  /-- Order `m ≥ 1` of the reduced hypergeometric equation. -/
  m : ℕ
  /-- Positivity of the order `m`. -/
  hm : 0 < m
  /-- Upper rational hypergeometric parameters `0 < α 0 < ... < α (m - 1) < 1`. -/
  α : Fin m → ℚ
  /-- Lower rational hypergeometric parameters `0 < β 0 < ... < β (m - 1) = 1`. -/
  β : Fin m → ℚ
  /-- All upper parameters are strictly positive. -/
  α_pos : ∀ i : Fin m, 0 < α i
  /-- Interlacing inequality `α i < β i` for every `i`. -/
  α_lt_β : ∀ i : Fin m, α i < β i
  /-- Interlacing inequality `β i < α (i + 1)` for every `i + 1 < m`. -/
  β_lt_α_succ : ∀ (i : Fin m) (hi : i.1 + 1 < m), β i < α ⟨i.1 + 1, hi⟩
  /-- The last lower parameter equals `1`. -/
  β_last : β ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 1
  /-- Reflection symmetry of `α` around `1 / 2`. -/
  α_symm : ∀ i : Fin m, α ⟨m - 1 - i.1, by omega⟩ = 1 - α i
  /-- Reflection symmetry of `β 0, ..., β (m - 2)` around `1 / 2`. -/
  β_symm : ∀ (j : Fin m) (hj : j.1 + 1 < m), β ⟨m - 2 - j.1, by omega⟩ = 1 - β j
  /-- Monic integer polynomial with roots `exp (2 π i α i)`. -/
  polyA : ℤ[X]
  /-- Monic integer polynomial with roots `exp (2 π i β j)`. -/
  polyB : ℤ[X]
  /-- `polyA` is monic. -/
  polyA_monic : polyA.Monic
  /-- `polyB` is monic. -/
  polyB_monic : polyB.Monic
  /-- Degree of `polyA` equals `m`. -/
  polyA_natDegree : polyA.natDegree = m
  /-- Degree of `polyB` equals `m`. -/
  polyB_natDegree : polyB.natDegree = m
  /-- Constant term of `polyA` has absolute value `1`. -/
  polyA_eval_zero_abs : |polyA.eval 0| = 1
  /-- Constant term of `polyB` has absolute value `1`. -/
  polyB_eval_zero_abs : |polyB.eval 0| = 1
  /-- Complex factorization of `polyA`. -/
  polyA_eq_prod : polyA.map (Int.castRingHom ℂ) =
    ∏ i : Fin m, (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (α i : ℂ))))
  /-- Complex factorization of `polyB`. -/
  polyB_eq_prod : polyB.map (Int.castRingHom ℂ) =
    ∏ j : Fin m, (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (β j : ℂ))))

namespace InterlacingPair

theorem α_strictMono (D : InterlacingPair) : StrictMono D.α := by
  intro i j hij
  have hstep : ∀ k : ℕ, ∀ hk : k + 1 < D.m, D.α ⟨k, by omega⟩ < D.α ⟨k + 1, hk⟩ := fun k hk ↦
    (D.α_lt_β ⟨k, by omega⟩).trans (D.β_lt_α_succ ⟨k, by omega⟩ hk)
  have haux : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < D.m),
      D.α ⟨a, by omega⟩ ≤ D.α ⟨a + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; simp
    | succ d ih =>
      intro a ha
      exact (ih a (by omega)).trans (hstep (a + d) ha).le
  have hlt : D.α ⟨i.1, i.2⟩ < D.α ⟨i.1 + 1, by omega⟩ := hstep i.1 (by omega)
  have hle : D.α ⟨i.1 + 1, by omega⟩ ≤ D.α ⟨(i.1 + 1) + (j.1 - (i.1 + 1)), by omega⟩ :=
    haux (j.1 - (i.1 + 1)) (i.1 + 1) (by omega)
  have hfin : (⟨(i.1 + 1) + (j.1 - (i.1 + 1)), by omega⟩ : Fin D.m) = j := by
    ext; dsimp; omega
  rw [hfin] at hle
  exact hlt.trans_le hle

theorem β_strictMono (D : InterlacingPair) : StrictMono D.β := by
  intro i j hij
  have hstep : ∀ k : ℕ, ∀ hk : k + 1 < D.m, D.β ⟨k, by omega⟩ < D.β ⟨k + 1, hk⟩ := fun k hk ↦
    (D.β_lt_α_succ ⟨k, by omega⟩ hk).trans (D.α_lt_β ⟨k + 1, hk⟩)
  have haux : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < D.m),
      D.β ⟨a, by omega⟩ ≤ D.β ⟨a + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; simp
    | succ d ih =>
      intro a ha
      exact (ih a (by omega)).trans (hstep (a + d) ha).le
  have hlt : D.β ⟨i.1, i.2⟩ < D.β ⟨i.1 + 1, by omega⟩ := hstep i.1 (by omega)
  have hle : D.β ⟨i.1 + 1, by omega⟩ ≤ D.β ⟨(i.1 + 1) + (j.1 - (i.1 + 1)), by omega⟩ :=
    haux (j.1 - (i.1 + 1)) (i.1 + 1) (by omega)
  have hfin : (⟨(i.1 + 1) + (j.1 - (i.1 + 1)), by omega⟩ : Fin D.m) = j := by
    ext; dsimp; omega
  rw [hfin] at hle
  exact hlt.trans_le hle

theorem β_pos (D : InterlacingPair) (j : Fin D.m) : 0 < D.β j :=
  (D.α_pos j).trans (D.α_lt_β j)

theorem β_le_one (D : InterlacingPair) (j : Fin D.m) : D.β j ≤ 1 := by
  rw [← D.β_last]
  exact D.β_strictMono.monotone (show j ≤ ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩ by
    change j.1 ≤ D.m - 1; omega)

theorem α_lt_one (D : InterlacingPair) (i : Fin D.m) : D.α i < 1 :=
  (D.α_lt_β i).trans_le (D.β_le_one i)

theorem α_ne_β (D : InterlacingPair) (i j : Fin D.m) : D.α i ≠ D.β j := by
  intro heq
  rcases le_or_gt i j with hij | hji
  · exact ne_of_lt ((D.α_strictMono.monotone hij).trans_lt (D.α_lt_β j)) heq
  · have hsucc : j.1 + 1 ≤ i.1 := hji
    have hlt : D.β j < D.α ⟨j.1 + 1, by omega⟩ := D.β_lt_α_succ j (by omega)
    have hle : D.α ⟨j.1 + 1, by omega⟩ ≤ D.α i :=
      D.α_strictMono.monotone (show (⟨j.1 + 1, by omega⟩ : Fin D.m) ≤ i from hsucc)
    exact ne_of_gt (hlt.trans_le hle) heq

theorem sum_α (D : InterlacingPair) : ∑ i : Fin D.m, D.α i = (D.m : ℚ) / 2 := by
  let σ : Equiv.Perm (Fin D.m) :=
    { toFun := fun i ↦ ⟨D.m - 1 - i.1, by omega⟩
      invFun := fun i ↦ ⟨D.m - 1 - i.1, by omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  have h1 : ∑ i : Fin D.m, D.α (σ i) = ∑ i : Fin D.m, D.α i := Equiv.sum_comp σ D.α
  have h2 : ∑ i : Fin D.m, D.α (σ i) = ∑ i : Fin D.m, (1 - D.α i) :=
    Finset.sum_congr rfl fun i _ ↦ D.α_symm i
  rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h1
  linarith

theorem sum_β (D : InterlacingPair) : ∑ j : Fin D.m, D.β j = ((D.m : ℚ) + 1) / 2 := by
  let last : Fin D.m := ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩
  have hsplit : ∑ j : Fin D.m, D.β j =
      (∑ j ∈ Finset.univ.erase last, D.β j) + D.β last :=
    (Finset.sum_erase_add Finset.univ D.β (Finset.mem_univ last)).symm
  have hsum_er : ∑ j ∈ Finset.univ.erase last, D.β j =
      ∑ k : Fin (D.m - 1), D.β ⟨k.1, by omega⟩ := by
    refine Finset.sum_bij
      (fun j hj ↦ (⟨j.1, by
        have hne : j ≠ last := (Finset.mem_erase.mp hj).1
        have hval : j.1 ≠ D.m - 1 := fun h ↦ hne (Fin.ext h)
        omega⟩ : Fin (D.m - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin (D.m - 1) → ℕ) hab))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  let τ : Equiv.Perm (Fin (D.m - 1)) :=
    { toFun := fun k ↦ ⟨D.m - 2 - k.1, by omega⟩
      invFun := fun k ↦ ⟨D.m - 2 - k.1, by omega⟩
      left_inv := fun k ↦ by ext; dsimp; omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  have h1 : ∑ k : Fin (D.m - 1), D.β ⟨(τ k).1, by omega⟩ =
      ∑ k : Fin (D.m - 1), D.β ⟨k.1, by omega⟩ :=
    Equiv.sum_comp τ (fun k : Fin (D.m - 1) ↦ D.β ⟨k.1, by omega⟩)
  have h2 : ∑ k : Fin (D.m - 1), D.β ⟨(τ k).1, by omega⟩ =
      ∑ k : Fin (D.m - 1), (1 - D.β ⟨k.1, by omega⟩) :=
    Finset.sum_congr rfl fun k _ ↦
      D.β_symm ⟨k.1, by omega⟩ (by have := D.hm; have := k.2; dsimp; omega)
  rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h1
  have hcast : ((D.m - 1 : ℕ) : ℚ) = (D.m : ℚ) - 1 := by
    rw [Nat.cast_sub D.hm, Nat.cast_one]
  rw [hsplit, hsum_er, D.β_last]
  linarith

theorem sum_β_sub_sum_α (D : InterlacingPair) :
    (∑ j : Fin D.m, D.β j) - (∑ i : Fin D.m, D.α i) = 1 / 2 := by
  rw [D.sum_β, D.sum_α]
  ring

end InterlacingPair

/-! ### Auxiliary lemmas: Pochhammer factorization and roots of unity -/

section Aux

private lemma multiset_map_sum {ι α β : Type*} (s : Finset ι)
    (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Multiset.map_add, ih]

private lemma multiset_filter_sum {ι α : Type*} (s : Finset ι)
    (f : ι → Multiset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Multiset.filter_add, ih]

private lemma multiset_prod_sum {ι α : Type*} [CommMonoid α] (s : Finset ι)
    (f : ι → Multiset α) :
    (∑ i ∈ s, f i).prod = ∏ i ∈ s, (f i).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.prod_add, ih]

private lemma isCoprime_multiset_prod_left {R : Type*} [CommSemiring R] {s : Multiset R} {y : R}
    (h : ∀ x ∈ s, IsCoprime x y) : IsCoprime s.prod y := by
  induction s using Multiset.induction_on with
  | empty => simpa using isCoprime_one_left
  | @cons a s ih =>
    rw [Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul_left
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private lemma isCoprime_multiset_prod_right {R : Type*} [CommSemiring R] {x : R} {s : Multiset R}
    (h : ∀ y ∈ s, IsCoprime x y) : IsCoprime x s.prod :=
  (isCoprime_multiset_prod_left fun y hy ↦ (h y hy).symm).symm

private lemma ascPochhammer_eval_pos {q : ℚ} (hq : 0 < q) (n : ℕ) :
    0 < (ascPochhammer ℚ n).eval q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma factorial_mul_eq_pow_mul_prod_ascPochhammer {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ((k * n)! : ℚ) =
      (k : ℚ) ^ (k * n) * ∏ r ∈ Finset.Icc 1 k, (ascPochhammer ℚ n).eval ((r : ℚ) / (k : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (k * (n + 1))! = (k * n)! * ∏ r ∈ Finset.Icc 1 k, (k * n + r) := by
      have h1 : 1 ≤ k * n + 1 := by omega
      have h2 : k * n + 1 ≤ k * (n + 1) + 1 := by nlinarith
      have hshift : ∏ x ∈ Finset.Ico (k * n + 1) (k * (n + 1) + 1), x =
          ∏ r ∈ Finset.Icc 1 k, (k * n + r) := by
        refine Finset.prod_bij (fun x _ ↦ x - k * n) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_Ico] at hx
          rw [Finset.mem_Icc]
          have : k * (n + 1) = k * n + k := by ring
          omega
        · intro a ha b hb hab
          rw [Finset.mem_Ico] at ha hb
          omega
        · intro r hr
          rw [Finset.mem_Icc] at hr
          refine ⟨k * n + r, Finset.mem_Ico.mpr ?_, by omega⟩
          have : k * (n + 1) = k * n + k := by ring
          omega
        · intro x hx
          rw [Finset.mem_Ico] at hx
          omega
      calc
        (k * (n + 1))! = ∏ x ∈ Finset.Ico 1 (k * (n + 1) + 1), x :=
          (Finset.prod_Ico_id_eq_factorial _).symm
        _ = (∏ x ∈ Finset.Ico 1 (k * n + 1), x) *
              ∏ x ∈ Finset.Ico (k * n + 1) (k * (n + 1) + 1), x :=
          (Finset.prod_Ico_consecutive id h1 h2).symm
        _ = (k * n)! * ∏ r ∈ Finset.Icc 1 k, (k * n + r) := by
          rw [Finset.prod_Ico_id_eq_factorial, hshift]
    have hcast : ((k * (n + 1))! : ℚ) =
        ((k * n)! : ℚ) * ∏ r ∈ Finset.Icc 1 k, ((k : ℚ) * (n : ℚ) + (r : ℚ)) := by
      exact_mod_cast hsplit
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : ∏ r ∈ Finset.Icc 1 k, ((k : ℚ) * (n : ℚ) + (r : ℚ)) =
        (k : ℚ) ^ k * ∏ r ∈ Finset.Icc 1 k, ((r : ℚ) / (k : ℚ) + (n : ℚ)) := by
      have hpow : (k : ℚ) ^ k = ∏ _r ∈ Finset.Icc 1 k, (k : ℚ) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      field_simp [hk_ne]
      ring
    rw [hcast, ih, hstep]
    have hprod_succ :
        ∏ r ∈ Finset.Icc 1 k, (ascPochhammer ℚ (n + 1)).eval ((r : ℚ) / (k : ℚ)) =
          (∏ r ∈ Finset.Icc 1 k, (ascPochhammer ℚ n).eval ((r : ℚ) / (k : ℚ))) *
            ∏ r ∈ Finset.Icc 1 k, ((r : ℚ) / (k : ℚ) + (n : ℚ)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ ascPochhammer_succ_eval n ((r : ℚ) / (k : ℚ))
    rw [hprod_succ, mul_add, mul_one, pow_add]
    ring

private lemma prod_Icc_X_sub_exp_eq_X_pow_sub_one {k : ℕ} (hk : 0 < k) :
    ∏ r ∈ Finset.Icc 1 k,
      (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * ((r : ℚ) / (k : ℚ))))) =
      (Polynomial.X : ℂ[X]) ^ k - 1 := by
  let ζ : ℕ → ℂ := fun r ↦ Complex.exp (2 * Real.pi * Complex.I * ((r : ℚ) / (k : ℚ)))
  have hζ_pow : ∀ r : ℕ, (ζ r) ^ k = 1 := fun r ↦ by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (k : ℂ) * (2 * Real.pi * Complex.I * ((r : ℚ) / (k : ℚ) : ℂ)) =
        (r : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hk_ne]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I r
  have hζ_inj : Set.InjOn ζ (Finset.Icc 1 k : Set ℕ) := by
    intro r hr s hs heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hr hs
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨n, hn⟩ := heq
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (((r : ℚ) / (k : ℚ) : ℚ) : ℂ) = (((s : ℚ) / (k : ℚ) : ℚ) : ℂ) + (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      have hn' : 2 * Real.pi * Complex.I * ((r : ℚ) / (k : ℚ) : ℂ) =
          2 * Real.pi * Complex.I * (((s : ℚ) / (k : ℚ) : ℂ) + (n : ℂ)) := by
        rw [mul_add]; linear_combination hn
      simpa [Rat.cast_div, Rat.cast_natCast] using hn'
    have hq : (r : ℚ) / (k : ℚ) = (s : ℚ) / (k : ℚ) + (n : ℚ) := by exact_mod_cast hdiv
    have hzk : (r : ℤ) = (s : ℤ) + n * (k : ℤ) := by
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : (r : ℚ) = (s : ℚ) + (n : ℚ) * (k : ℚ) := by
        have := congrArg (· * (k : ℚ)) hq
        field_simp [hk_ne] at this
        linarith
      exact_mod_cast hmul
    have hlt1 : -(k : ℤ) < (r : ℤ) - (s : ℤ) := by omega
    have hlt2 : (r : ℤ) - (s : ℤ) < (k : ℤ) := by omega
    have hn0 : n = 0 := by nlinarith
    subst hn0
    simp only [zero_mul, add_zero] at hzk
    omega
  have hdvd : ∏ r ∈ Finset.Icc 1 k, (Polynomial.X - Polynomial.C (ζ r)) ∣
      (Polynomial.X : ℂ[X]) ^ k - 1 := by
    refine Finset.prod_dvd_of_coprime ?_ fun r _ ↦ ?_
    · intro r hr s hs hrs
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hrs (hζ_inj hr hs h)))
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, hζ_pow r, sub_self]
  have hmon1 : (∏ r ∈ Finset.Icc 1 k, (Polynomial.X - Polynomial.C (ζ r))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (ζ r)
  have hmon2 : ((Polynomial.X : ℂ[X]) ^ k - 1).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hdeg1 : (∏ r ∈ Finset.Icc 1 k, (Polynomial.X - Polynomial.C (ζ r))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (ζ r)]
    simp
  have hdeg2 : ((Polynomial.X : ℂ[X]) ^ k - 1).natDegree = k := by
    rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C]
  exact Polynomial.eq_of_monic_of_associated hmon1 hmon2
    (associated_of_dvd_dvd hdvd (by
      obtain ⟨q, hq⟩ := hdvd
      have hq_mon : q.Monic := hmon1.of_mul_monic_left (hq ▸ hmon2)
      have hq_deg : q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hq
        rw [hdeg2, Polynomial.natDegree_mul hmon1.ne_zero hq_mon.ne_zero, hdeg1] at this
        omega
      have hq_eq : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
      rw [hq, hq_eq, mul_one]))

private lemma floor_mul_eq_card_Icc_div_le {k : ℕ} (hk : 0 < k) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    ⌊(k : ℝ) * x⌋ =
      (((Finset.Icc 1 k).filter fun r : ℕ ↦ ((r : ℚ) / (k : ℚ) : ℝ) ≤ x).card : ℤ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnn : 0 ≤ ⌊(k : ℝ) * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hk_pos.le hx0)
  let N : ℕ := ⌊(k : ℝ) * x⌋.toNat
  have hN_cast : (N : ℤ) = ⌊(k : ℝ) * x⌋ := Int.toNat_of_nonneg hnn
  have hN_lt_k : N < k := by
    have hreal : (N : ℝ) < (k : ℝ) := by
      have h1 : (N : ℝ) = (⌊(k : ℝ) * x⌋ : ℝ) := by exact_mod_cast hN_cast
      rw [h1]
      exact (Int.floor_le _).trans_lt (by nlinarith)
    exact_mod_cast hreal
  have hfilt : (Finset.Icc 1 k).filter (fun r : ℕ ↦ ((r : ℚ) / (k : ℚ) : ℝ) ≤ x) =
      Finset.Icc 1 N := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hr1, _⟩, hle⟩
      refine ⟨hr1, ?_⟩
      have hmul : (r : ℝ) ≤ (k : ℝ) * x := by
        have hle' : (r : ℝ) / (k : ℝ) ≤ x := by simpa [Rat.cast_div, Rat.cast_natCast] using hle
        rwa [div_le_iff₀ hk_pos, mul_comm] at hle'
      have hint : (r : ℤ) ≤ ⌊(k : ℝ) * x⌋ := Int.le_floor.mpr (by exact_mod_cast hmul)
      rw [← hN_cast] at hint
      exact_mod_cast hint
    · rintro ⟨hr1, hrN⟩
      refine ⟨⟨hr1, by omega⟩, ?_⟩
      have hle' : (r : ℝ) / (k : ℝ) ≤ x := by
        rw [div_le_iff₀ hk_pos]
        have h1 : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrN
        have h2 : (N : ℝ) = (⌊(k : ℝ) * x⌋ : ℝ) := by exact_mod_cast hN_cast
        have h3 : (⌊(k : ℝ) * x⌋ : ℝ) ≤ (k : ℝ) * x := Int.floor_le _
        linarith
      simpa [Rat.cast_div, Rat.cast_natCast] using hle'
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel, hN_cast]

private lemma multiset_symm_Icc_div {k : ℕ} (hk : 0 < k) :
    let M : Multiset ℚ := ((Finset.Icc 1 k).val.map fun r : ℕ ↦ (r : ℚ) / (k : ℚ)).filter (· < 1)
    M.map (fun q ↦ 1 - q) = M := by
  intro M
  have hM : M = (Finset.Ico 1 k).val.map fun r : ℕ ↦ (r : ℚ) / (k : ℚ) := by
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
    dsimp only [M]
    rw [Multiset.filter_map]
    congr 1
    have hfilt : (Finset.Icc 1 k).filter (fun r : ℕ ↦ (r : ℚ) / (k : ℚ) < 1) = Finset.Ico 1 k := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, _⟩, hlt⟩
        rw [div_lt_one hk_pos] at hlt
        exact ⟨h1, by exact_mod_cast hlt⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, by omega⟩, ?_⟩
        rw [div_lt_one hk_pos]
        exact_mod_cast h2
    simpa [Finset.filter_val] using congrArg Finset.val hfilt
  rw [hM, Multiset.map_map]
  have hbij : (Finset.Ico 1 k).val.map (fun r : ℕ ↦ k - r) = (Finset.Ico 1 k).val := by
    have hnd : ((Finset.Ico 1 k).val.map (fun r : ℕ ↦ k - r)).Nodup := by
      refine Multiset.Nodup.map_on ?_ (Finset.Ico 1 k).nodup
      intro a ha b hb hab
      rw [Finset.mem_val, Finset.mem_Ico] at ha hb
      omega
    have hsub : ∀ x, x ∈ (Finset.Ico 1 k).val.map (fun r : ℕ ↦ k - r) ↔
        x ∈ (Finset.Ico 1 k).val := by
      intro x
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Ico]
      constructor
      · rintro ⟨r, ⟨h1, h2⟩, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨k - x, ⟨by omega, by omega⟩, by omega⟩
    ext x
    by_cases hx : x ∈ (Finset.Ico 1 k).val
    · rw [Multiset.count_eq_one_of_mem hnd ((hsub x).mpr hx),
        Multiset.count_eq_one_of_mem (Finset.Ico 1 k).nodup hx]
    · rw [Multiset.count_eq_zero.mpr (mt (hsub x).mp hx), Multiset.count_eq_zero.mpr hx]
  calc
    (Finset.Ico 1 k).val.map ((fun q ↦ 1 - q) ∘ fun r : ℕ ↦ (r : ℚ) / (k : ℚ))
      = (Finset.Ico 1 k).val.map (fun r : ℕ ↦ ((k - r : ℕ) : ℚ) / (k : ℚ)) := by
          refine Multiset.map_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_val, Finset.mem_Ico] at hr
          have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Function.comp_apply, Nat.cast_sub hr.2.le]
          field_simp [hk_ne]
    _ = ((Finset.Ico 1 k).val.map fun r : ℕ ↦ k - r).map (fun r : ℕ ↦ (r : ℚ) / (k : ℚ)) := by
          rw [Multiset.map_map]; rfl
    _ = (Finset.Ico 1 k).val.map (fun r : ℕ ↦ (r : ℚ) / (k : ℚ)) := by rw [hbij]

private lemma isIntegral_exp_two_pi_I_rat (q : ℚ) :
    IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) := by
  let N : ℕ := q.den
  have hN : 0 < N := q.pos
  refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
    ← Complex.exp_nat_mul]
  have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (q : ℂ)) =
      (q.num : ℂ) * (2 * Real.pi * Complex.I) := by
    have hq : (N : ℚ) * q = (q.num : ℚ) := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      dsimp only [N]
      calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [q.num_div_den]
        _ = (q.num : ℚ) := mul_div_cancel₀ _ hden
    have hqc : (N : ℂ) * (q : ℂ) = (q.num : ℂ) := by exact_mod_cast hq
    linear_combination (2 * Real.pi * Complex.I) * hqc
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, sub_self]

private lemma exists_int_eq_of_isIntegral_rat {q : ℚ} (hq : IsIntegral ℤ q) :
    ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨f, hf_mon, hf_ev⟩ := hq
  let n : ℕ := f.natDegree
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hmul : (q.den : ℚ) ^ n * Polynomial.eval₂ (algebraMap ℤ ℚ) q f = 0 := by
    rw [hf_ev, mul_zero]
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (q.den : ℚ) ^ n * ((algebraMap ℤ ℚ) (f.coeff i) * q ^ i) =
        (((f.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) : ℤ)) : ℚ) := by
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    have hpow : (q.den : ℚ) ^ n = (q.den : ℚ) ^ (n - i) * (q.den : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    calc (q.den : ℚ) ^ n * ((algebraMap ℤ ℚ) (f.coeff i) * q ^ i)
        = ((q.den : ℚ) ^ (n - i) * (q.den : ℚ) ^ i) *
            ((f.coeff i : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) ^ i) := by
              rw [hpow, ← hq_eq]; simp
      _ = (((f.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) : ℤ)) : ℚ) := by
            rw [div_pow]; push_cast; field_simp [hden_ne]
  have hsumQ : ∑ i ∈ Finset.range (n + 1),
      (((f.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) : ℤ)) : ℚ) = 0 := by
    rw [← Finset.sum_congr rfl hterm]
    exact hmul
  have hsumZ : ∑ i ∈ Finset.range (n + 1), f.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) = 0 := by
    have : ((∑ i ∈ Finset.range (n + 1), f.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) : ℤ) : ℚ) =
        0 := by simpa using hsumQ
    exact_mod_cast this
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    show f.coeff n = 1 from hf_mon, one_mul] at hsumZ
  have hdvdZ : (q.den : ℤ) ∣ q.num ^ n := by
    have hdiv_sum : (q.den : ℤ) ∣
        ∑ i ∈ Finset.range n, f.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have heq : q.num ^ n =
        -(∑ i ∈ Finset.range n, f.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i)) := by linarith
    rw [heq]
    exact dvd_neg.mpr hdiv_sum
  have hdvdN : q.den ∣ q.num.natAbs ^ n := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvdZ
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ n) := q.reduced.symm.pow_right n
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvdN))
  refine ⟨q.num, ?_⟩
  calc (q.num : ℚ) = (q.num : ℚ) / (q.den : ℚ) := by rw [hden1, Nat.cast_one, div_one]
    _ = q := q.num_div_den

private lemma exists_int_poly_of_map_eq_prod_roots_of_unity (pQ : ℚ[X]) (S : Multiset ℚ)
    (hmap : pQ.map (Rat.castHom ℂ) =
      (S.map fun q : ℚ ↦
        (Polynomial.X : ℂ[X]) -
          Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)))).prod) :
    ∃ pZ : ℤ[X], pZ.map (Int.castRingHom ℚ) = pQ := by
  have hint_coeff : ∀ n : ℕ, IsIntegral ℤ ((pQ.coeff n : ℚ) : ℂ) := by
    intro n
    have h1 : ((pQ.coeff n : ℚ) : ℂ) = (pQ.map (Rat.castHom ℂ)).coeff n := by simp
    rw [h1, hmap]
    have hprod_int : ∀ T : Multiset ℚ, ∀ k : ℕ,
        IsIntegral ℤ ((T.map fun q : ℚ ↦
          (Polynomial.X : ℂ[X]) -
            Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)))).prod.coeff k) := by
      intro T
      induction T using Multiset.induction_on with
      | empty =>
        intro k
        by_cases hk : k = 0
        · subst hk; simpa using isIntegral_one
        · simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one, hk, ↓reduceIte]
          exact isIntegral_zero
      | @cons a T ih =>
        intro k
        rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.X_mul,
          Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        refine IsIntegral.sub ?_ (IsIntegral.mul (isIntegral_exp_two_pi_I_rat a) (ih k))
        cases k with
        | zero => simp [isIntegral_zero]
        | succ k => rw [Polynomial.coeff_mul_X]; exact ih k
    exact hprod_int S n
  have hex_int : ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = pQ.coeff n := fun n ↦ by
    obtain ⟨f, hf_mon, hf_ev⟩ := hint_coeff n
    have hQ : IsIntegral ℤ (pQ.coeff n) := by
      refine ⟨f, hf_mon, ?_⟩
      apply Rat.cast_injective (α := ℂ)
      have hhom := Polynomial.hom_eval₂ f (algebraMap ℤ ℚ) (Rat.castHom ℂ) (pQ.coeff n)
      have hcomp : (Rat.castHom ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := by ext; simp
      rw [hcomp] at hhom
      change (Rat.castHom ℂ) (f.eval₂ (algebraMap ℤ ℚ) (pQ.coeff n)) = (Rat.castHom ℂ) 0
      rw [hhom, map_zero]
      exact hf_ev
    exact exists_int_eq_of_isIntegral_rat hQ
  choose z hz using hex_int
  refine ⟨∑ n ∈ Finset.range (pQ.natDegree + 1), Polynomial.monomial n (z n), ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Int.coe_castRingHom]
  by_cases hn : n < pQ.natDegree + 1
  · rw [Finset.sum_eq_single n (fun b _ hbn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hbn)
      (fun h ↦ absurd (Finset.mem_range.mpr hn) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hz n]
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := Finset.mem_range.mp hb; omega,
      Int.cast_zero, pQ.coeff_eq_zero_of_natDegree_lt (by omega)]

end Aux

/-! ### Extraction of `InterlacingPair` from balanced Landau-nonnegative factorial ratios -/

/-- Main extraction theorem: for any strictly positive balanced tuple pair
`(c : Fin ℓ → ℕ, d : Fin (ℓ + 1) → ℕ)` whose Landau step function is everywhere nonnegative, there
exist strictly interlacing, reflection-symmetric rational parameters `D : InterlacingPair` and a
positive rational scale `C > 0` such that
`series c d = PowerSeries.rescale C (hypergeomSeries D.α D.β)`. -/
theorem exists_interlacingPair_of_landauStep_nonneg {ℓ : ℕ}
    {c : Fin ℓ → ℕ} {d : Fin (ℓ + 1) → ℕ}
    (hc : ∀ i, 0 < c i) (hd : ∀ j, 0 < d j)
    (hb : PaperLib.FactorialRatio.IsBalanced c d)
    (hlandau : ∀ x : ℝ, 0 ≤ PaperLib.FactorialRatio.landauStep c d x) :
    ∃ (D : InterlacingPair) (C : ℚ), 0 < C ∧
      PaperLib.FactorialRatio.series c d =
        PowerSeries.rescale C (hypergeomSeries D.α D.β) := by
  -- 1. Build the raw and cancelled multisets of fractions in `(0, 1]`.
  let block : ℕ → Multiset ℚ := fun k ↦ (Finset.Icc 1 k).val.map fun r : ℕ ↦ (r : ℚ) / (k : ℚ)
  let MA₀ : Multiset ℚ := ∑ i : Fin ℓ, block (c i)
  let MB₀ : Multiset ℚ := ∑ j : Fin (ℓ + 1), block (d j)
  let G : Multiset ℚ := MA₀ ∩ MB₀
  let MA : Multiset ℚ := MA₀ - MB₀
  let MB : Multiset ℚ := MB₀ - MA₀
  have hMA₀_eq : MA₀ = MA + G := by dsimp only [MA, G]; rw [Multiset.sub_add_inter]
  have hMB₀_eq : MB₀ = MB + G := by
    dsimp only [MB, G]; rw [Multiset.inter_comm, Multiset.sub_add_inter]
  have hblock_card : ∀ k : ℕ, (block k).card = k := fun k ↦ by simp [block]
  have hcard₀ : MA₀.card = MB₀.card := by
    simp only [MA₀, MB₀, Multiset.card_sum, hblock_card]
    exact (PaperLib.FactorialRatio.isBalanced_iff c d).mp hb
  have hcard_eq : MA.card = MB.card := by
    have h1 := congrArg Multiset.card hMA₀_eq
    have h2 := congrArg Multiset.card hMB₀_eq
    simp only [Multiset.card_add] at h1 h2; omega
  have hdisj : Disjoint MA MB := by
    rw [Multiset.disjoint_iff_ne]
    rintro a ha _ hb_mem rfl
    have hca : 0 < MA.count a := Multiset.count_pos.mpr ha
    have hcb : 0 < MB.count a := Multiset.count_pos.mpr hb_mem
    simp only [MA, MB, Multiset.count_sub] at hca hcb; omega
  have hblock_pos : ∀ {k : ℕ}, 0 < k → ∀ q ∈ block k, 0 < q ∧ q ≤ 1 := by
    intro k hk q hq
    simp only [block, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc] at hq
    obtain ⟨r, ⟨hr1, hrk⟩, rfl⟩ := hq
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
    exact ⟨div_pos (by exact_mod_cast hr1) hk_pos, (div_le_one hk_pos).mpr (by exact_mod_cast hrk)⟩
  have hblock_count_one : ∀ {k : ℕ}, 0 < k → (block k).count (1 : ℚ) = 1 := by
    intro k hk
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [block]
    rw [Multiset.count_map]
    have hfilt : (Finset.Icc 1 k).filter (fun r : ℕ ↦ (1 : ℚ) = (r : ℚ) / (k : ℚ)) = {k} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1⟩
        have hmul : (r : ℚ) = (k : ℚ) := by have := (eq_div_iff hk_ne).mp h1; linarith
        exact_mod_cast hmul
      · rintro rfl; exact ⟨⟨hk, le_rfl⟩, (div_self hk_ne).symm⟩
    simpa [Finset.filter_val] using congrArg Multiset.card (congrArg Finset.val hfilt)
  have hMA₀_count_one : MA₀.count (1 : ℚ) = ℓ := by
    simp [MA₀, Multiset.count_sum', fun i ↦ hblock_count_one (hc i)]
  have hMB₀_count_one : MB₀.count (1 : ℚ) = ℓ + 1 := by
    simp [MB₀, Multiset.count_sum', fun j ↦ hblock_count_one (hd j)]
  have hMA_count_one : MA.count (1 : ℚ) = 0 := by
    simp [MA, Multiset.count_sub, hMA₀_count_one, hMB₀_count_one]
  have hMB_count_one : MB.count (1 : ℚ) = 1 := by
    simp [MB, Multiset.count_sub, hMA₀_count_one, hMB₀_count_one]
  have h1_mem_MB : (1 : ℚ) ∈ MB := Multiset.count_pos.mp (by omega)
  let m : ℕ := MA.card
  have hm_pos : 0 < m := by
    have : 0 < MB.card := Multiset.card_pos_iff_exists_mem.mpr ⟨1, h1_mem_MB⟩
    omega
  have hMA_mem_Ioo : ∀ q ∈ MA, 0 < q ∧ q < 1 := by
    intro q hq
    have hq0 : q ∈ MA₀ :=
      Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self MA₀ MB₀)) hq
    rw [Multiset.mem_sum] at hq0
    obtain ⟨i, _, hi⟩ := hq0
    obtain ⟨hpos, hle⟩ := hblock_pos (hc i) q hi
    refine ⟨hpos, lt_of_le_of_ne hle fun h1 ↦ ?_⟩
    subst h1; exact absurd (Multiset.count_pos.mpr hq) (by omega)
  let MB' : Multiset ℚ := MB.erase 1
  have hMB_eq_cons : MB = 1 ::ₘ MB' := (Multiset.cons_erase h1_mem_MB).symm
  have hMB'_card : MB'.card = m - 1 := by
    have := congrArg Multiset.card hMB_eq_cons; rw [Multiset.card_cons] at this; omega
  have hMB'_mem_Ioo : ∀ q ∈ MB', 0 < q ∧ q < 1 := by
    intro q hq
    have hq0 : q ∈ MB₀ :=
      Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self MB₀ MA₀))
        (Multiset.mem_of_mem_erase hq)
    rw [Multiset.mem_sum] at hq0
    obtain ⟨j, _, hj⟩ := hq0
    obtain ⟨hpos, hle⟩ := hblock_pos (hd j) q hj
    refine ⟨hpos, lt_of_le_of_ne hle fun h1 ↦ ?_⟩
    subst h1
    have hcnt : MB'.count 1 = 0 := by simp [MB', Multiset.count_erase_self, hMB_count_one]
    exact absurd (Multiset.count_pos.mpr hq) (by omega)
  -- 2. Reflection symmetry `q ↦ 1 - q` of `MA` and `MB'`.
  let inv1 : ℚ ≃ ℚ :=
    { toFun := fun q ↦ 1 - q, invFun := fun q ↦ 1 - q
      left_inv := fun q ↦ by ring, right_inv := fun q ↦ by ring }
  have hcount_inv : ∀ (M : Multiset ℚ) (q : ℚ), (M.map inv1).count q = M.count (1 - q) := by
    intro M q
    rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
    congr 1
    exact Multiset.filter_congr fun a _ ↦ by dsimp [inv1]; constructor <;> intro h <;> linarith
  have hMA₀_lt1_symm : (MA₀.filter (· < 1)).map inv1 = MA₀.filter (· < 1) := by
    simp only [MA₀, multiset_filter_sum, multiset_map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ multiset_symm_Icc_div (hc i)
  have hMB₀_lt1_symm : (MB₀.filter (· < 1)).map inv1 = MB₀.filter (· < 1) := by
    simp only [MB₀, multiset_filter_sum, multiset_map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ multiset_symm_Icc_div (hd j)
  have hMA_count_symm : ∀ q : ℚ, MA.count (1 - q) = MA.count q := by
    intro q
    by_cases hq : 0 < q ∧ q < 1
    · have h1q : 1 - q < 1 := by linarith
      have hA := congrArg (Multiset.count q) hMA₀_lt1_symm
      have hB := congrArg (Multiset.count q) hMB₀_lt1_symm
      rw [hcount_inv, Multiset.count_filter, Multiset.count_filter] at hA hB
      simp only [h1q, hq.2, ↓reduceIte] at hA hB
      simp only [MA, Multiset.count_sub, hA, hB]
    · have h0a : MA.count q = 0 := Multiset.count_eq_zero.mpr fun hm ↦ hq (hMA_mem_Ioo q hm)
      have h0b : MA.count (1 - q) = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
        obtain ⟨h1, h2⟩ := hMA_mem_Ioo (1 - q) hm; exact hq ⟨by linarith, by linarith⟩
      rw [h0a, h0b]
  have hMB'_count_symm : ∀ q : ℚ, MB'.count (1 - q) = MB'.count q := by
    intro q
    by_cases hq : 0 < q ∧ q < 1
    · have h1q : 1 - q < 1 := by linarith
      have hA := congrArg (Multiset.count q) hMA₀_lt1_symm
      have hB := congrArg (Multiset.count q) hMB₀_lt1_symm
      rw [hcount_inv, Multiset.count_filter, Multiset.count_filter] at hA hB
      simp only [h1q, hq.2, ↓reduceIte] at hA hB
      simp only [MB', Multiset.count_erase_of_ne (ne_of_lt hq.2),
        Multiset.count_erase_of_ne (ne_of_lt h1q), MB, Multiset.count_sub, hA, hB]
    · have h0a : MB'.count q = 0 := Multiset.count_eq_zero.mpr fun hm ↦ hq (hMB'_mem_Ioo q hm)
      have h0b : MB'.count (1 - q) = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
        obtain ⟨h1, h2⟩ := hMB'_mem_Ioo (1 - q) hm; exact hq ⟨by linarith, by linarith⟩
      rw [h0a, h0b]
  -- 3. Express `landauStep c d x` for `x ∈ [0, 1)` in terms of `MA` and `MB'`.
  have hlandau_eq : ∀ x : ℚ, 0 ≤ x → x < 1 →
      PaperLib.FactorialRatio.landauStep c d (x : ℝ) =
        ((MA.filter (· ≤ x)).card : ℤ) - ((MB'.filter (· ≤ x)).card : ℤ) := by
    intro x hx0 hx1
    have hx0R : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
    have hx1R : (x : ℝ) < 1 := by exact_mod_cast hx1
    have hblock_filt : ∀ {k : ℕ}, 0 < k →
        ⌊(k : ℝ) * (x : ℝ)⌋ = (((block k).filter (· ≤ x)).card : ℤ) := by
      intro k hk
      rw [floor_mul_eq_card_Icc_div_le hk hx0R hx1R]
      dsimp only [block]
      rw [Multiset.filter_map, Multiset.card_map]
      congr 1
      change ((Finset.Icc 1 k).val.filter fun r : ℕ ↦ ((r : ℚ) / (k : ℚ) : ℝ) ≤ (x : ℝ)).card =
        ((Finset.Icc 1 k).val.filter fun r : ℕ ↦ (r : ℚ) / (k : ℚ) ≤ x).card
      congr 1
      exact Multiset.filter_congr fun r _ ↦ by exact_mod_cast Iff.rfl
    have h1 : PaperLib.FactorialRatio.landauStep c d (x : ℝ) =
        ((MA₀.filter (· ≤ x)).card : ℤ) - ((MB₀.filter (· ≤ x)).card : ℤ) := by
      rw [PaperLib.FactorialRatio.landauStep_def]
      have hA : ∑ i : Fin ℓ, ⌊(c i : ℝ) * (x : ℝ)⌋ = ((MA₀.filter (· ≤ x)).card : ℤ) := by
        simp only [MA₀, multiset_filter_sum, Multiset.card_sum, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hblock_filt (hc i)
      have hB : ∑ j : Fin (ℓ + 1), ⌊(d j : ℝ) * (x : ℝ)⌋ = ((MB₀.filter (· ≤ x)).card : ℤ) := by
        simp only [MB₀, multiset_filter_sum, Multiset.card_sum, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hblock_filt (hd j)
      rw [hA, hB]
    have hfilt_cons : (1 ::ₘ MB').filter (· ≤ x) = MB'.filter (· ≤ x) := by
      rw [Multiset.filter_cons]; simp [not_le.mpr hx1]
    rw [h1, hMA₀_eq, hMB₀_eq, Multiset.filter_add, Multiset.filter_add,
      Multiset.card_add, Multiset.card_add, hMB_eq_cons, hfilt_cons]
    push_cast; ring
  -- 4. Sum of `landauStep` at `x` and `1 - x` equals `1` away from `S`.
  let S : Finset ℚ := MA.toFinset ∪ MB'.toFinset
  have hS_mem_Ioo : ∀ q ∈ S, 0 < q ∧ q < 1 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hA | hB
    · exact hMA_mem_Ioo q (Multiset.mem_toFinset.mp hA)
    · exact hMB'_mem_Ioo q (Multiset.mem_toFinset.mp hB)
  have hS_symm : ∀ q : ℚ, 1 - q ∈ S ↔ q ∈ S := fun q ↦ by
    simp only [S, Finset.mem_union, Multiset.mem_toFinset, ← Multiset.count_pos,
      hMA_count_symm, hMB'_count_symm]
  have hlandau_01 : ∀ x : ℚ, 0 < x → x < 1 → x ∉ S →
      PaperLib.FactorialRatio.landauStep c d (x : ℝ) = 0 ∨
        PaperLib.FactorialRatio.landauStep c d (x : ℝ) = 1 := by
    intro x hx0 hx1 hxS
    have hcomp_card : ∀ (M : Multiset ℚ), (∀ q : ℚ, M.count (1 - q) = M.count q) → x ∉ M →
        (M.filter (· ≤ x)).card + (M.filter (· ≤ 1 - x)).card = M.card := by
      intro M hMsym hxM
      have hmap_eq : M.map inv1 = M := by ext q; rw [hcount_inv, hMsym]
      have h2 : (M.filter (· ≤ 1 - x)).card = (M.filter (fun q ↦ x ≤ q)).card := by
        have hinv : (M.filter (· ≤ 1 - x)).map inv1 = (M.map inv1).filter (fun q ↦ x ≤ q) := by
          rw [Multiset.filter_map]; congr 1
          refine Multiset.filter_congr fun q _ ↦ ?_
          simp only [Function.comp_apply, inv1, Equiv.coe_fn_mk]
          constructor <;> intro h <;> linarith
        rw [← Multiset.card_map inv1, hinv, hmap_eq]
      have hlt_eq : M.filter (· ≤ x) = M.filter (· < x) :=
        Multiset.filter_congr fun q hq ↦ ⟨fun h ↦ lt_of_le_of_ne h fun he ↦ hxM (he ▸ hq), le_of_lt⟩
      rw [h2, hlt_eq]
      have hpart := Multiset.filter_add_not (fun q : ℚ ↦ q < x) M
      have hnot : M.filter (fun q : ℚ ↦ ¬ q < x) = M.filter (fun q ↦ x ≤ q) :=
        Multiset.filter_congr fun _ _ ↦ not_lt
      rw [hnot] at hpart
      simpa only [Multiset.card_add] using congrArg Multiset.card hpart
    have hA_sum := hcomp_card MA hMA_count_symm fun h ↦
      hxS (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
    have hB_sum := hcomp_card MB' hMB'_count_symm fun h ↦
      hxS (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
    have hsum1 : PaperLib.FactorialRatio.landauStep c d (x : ℝ) +
        PaperLib.FactorialRatio.landauStep c d ((1 - x : ℚ) : ℝ) = 1 := by
      rw [hlandau_eq x hx0.le hx1, hlandau_eq (1 - x) (by linarith) (by linarith)]
      have hm1 : (m : ℤ) - ((m - 1 : ℕ) : ℤ) = 1 := by omega
      have hA' : ((MA.filter (· ≤ x)).card : ℤ) + ((MA.filter (· ≤ 1 - x)).card : ℤ) = (m : ℤ) := by
        exact_mod_cast hA_sum
      have hB' : ((MB'.filter (· ≤ x)).card : ℤ) + ((MB'.filter (· ≤ 1 - x)).card : ℤ) =
          ((m - 1 : ℕ) : ℤ) := by exact_mod_cast (hB_sum.trans hMB'_card)
      linarith
    have hnn1 := hlandau (x : ℝ)
    have hnn2 := hlandau ((1 - x : ℚ) : ℝ)
    omega
  -- 5. Sort `S` and step across its elements to deduce multiplicity 1 and strict interlacing.
  let N : ℕ := S.card
  have hN_pos : 0 < N := by
    obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.mp hm_pos
    exact Finset.card_pos.mpr ⟨q, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hq)⟩
  let emb : Fin N ↪o ℚ := S.orderEmbOfFin rfl
  let s : Fin N → ℚ := fun k ↦ emb k
  have hs_strict : StrictMono s := emb.strictMono
  have hs_mem : ∀ k : Fin N, s k ∈ S := fun k ↦ Finset.orderEmbOfFin_mem S rfl k
  have hs_surj : ∀ q ∈ S, ∃ k : Fin N, s k = q := fun q hq ↦ by
    have hrange : Set.range emb = (S : Set ℚ) := Finset.range_orderEmbOfFin S rfl
    exact Set.mem_range.mp (hrange.symm ▸ hq)
  let mid : Fin (N + 1) → ℚ := fun k ↦
    if h0 : k.1 = 0 then s ⟨0, hN_pos⟩ / 2
    else if hN : k.1 = N then (s ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ + 1) / 2
    else (s ⟨k.1 - 1, by omega⟩ + s ⟨k.1, by omega⟩) / 2
  have hmid_lt : ∀ k : Fin N, mid k.castSucc < s k := by
    intro k; have hk := k.2; dsimp only [mid]; split_ifs with h0 hN
    · have hk0 : k = ⟨0, hN_pos⟩ := Fin.ext (by simpa using h0)
      rw [hk0]; linarith [(hS_mem_Ioo _ (hs_mem ⟨0, hN_pos⟩)).1]
    · simp only [Fin.val_castSucc] at hN; omega
    · simp only [Fin.val_castSucc] at h0 hN ⊢
      have hlt : s ⟨k.1 - 1, by omega⟩ < s k := hs_strict (by change k.1 - 1 < k.1; omega)
      linarith
  have hs_lt_mid : ∀ k : Fin N, s k < mid k.succ := by
    intro k; have hk := k.2; dsimp only [mid]; split_ifs with h0 hN
    · simp at h0
    · simp only [Fin.val_succ] at hN
      have hkl : k = ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [hkl]; linarith [(hS_mem_Ioo _ (hs_mem ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩)).2]
    · simp only [Fin.val_succ] at h0 hN ⊢
      have hlt : s k < s ⟨k.1 + 1, by omega⟩ := hs_strict (by change k.1 < k.1 + 1; omega)
      have heq : (⟨k.1 + 1 - 1, by omega⟩ : Fin N) = k := Fin.ext (by simp)
      rw [heq]; linarith
  have hmid_mem_Ioo : ∀ k : Fin (N + 1), 0 < mid k ∧ mid k < 1 := by
    intro k; dsimp only [mid]; split_ifs with h0 hN
    · obtain ⟨h1, h2⟩ := hS_mem_Ioo _ (hs_mem ⟨0, hN_pos⟩); constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hS_mem_Ioo _ (hs_mem ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩)
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hS_mem_Ioo _ (hs_mem ⟨k.1 - 1, by omega⟩)
      obtain ⟨h3, h4⟩ := hS_mem_Ioo _ (hs_mem ⟨k.1, by omega⟩)
      constructor <;> linarith
  have hmid_not_mem : ∀ k : Fin (N + 1), mid k ∉ S := by
    intro k hmem
    obtain ⟨j, hj⟩ := hs_surj (mid k) hmem
    by_cases hjk : j.1 < k.1
    · have h1 : s j ≤ s ⟨k.1 - 1, by omega⟩ := hs_strict.monotone (by change j.1 ≤ k.1 - 1; omega)
      have h2 : s ⟨k.1 - 1, by omega⟩ < mid k := by
        have := hs_lt_mid ⟨k.1 - 1, by omega⟩
        have hk' : (⟨k.1 - 1, by omega⟩ : Fin N).succ = k := Fin.ext (by dsimp; omega)
        rwa [hk'] at this
      linarith
    · have h1 : s ⟨k.1, by omega⟩ ≤ s j := hs_strict.monotone (by change k.1 ≤ j.1; omega)
      have h2 : mid k < s ⟨k.1, by omega⟩ := by
        have := hmid_lt ⟨k.1, by omega⟩
        have hk' : (⟨k.1, by omega⟩ : Fin N).castSucc = k := Fin.ext rfl
        rwa [hk'] at this
      linarith
  have hfilt_step : ∀ (M : Multiset ℚ), (∀ q ∈ M, q ∈ S) → ∀ k : Fin N,
      (M.filter (· ≤ mid k.succ)).card = (M.filter (· ≤ mid k.castSucc)).card + M.count (s k) := by
    intro M hMS k
    have hsplit : M.filter (· ≤ mid k.succ) =
        M.filter (· ≤ mid k.castSucc) + M.filter (· = s k) := by
      ext q
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      by_cases hqM : q ∈ M
      · obtain ⟨j, rfl⟩ := hs_surj q (hMS q hqM)
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · have h1 : s j ≤ mid k.castSucc := by
            have hle : s j ≤ s ⟨k.1 - 1, by omega⟩ :=
              hs_strict.monotone (by change j.1 ≤ k.1 - 1; omega)
            have hlt' : s ⟨k.1 - 1, by omega⟩ < mid k.castSucc := by
              have := hs_lt_mid ⟨k.1 - 1, by omega⟩
              have hk' : (⟨k.1 - 1, by omega⟩ : Fin N).succ = k.castSucc :=
                Fin.ext (by dsimp; omega)
              rwa [hk'] at this
            linarith
          have h2 : s j ≤ mid k.succ := h1.trans ((hmid_lt k).trans (hs_lt_mid k)).le
          have hne : s j ≠ s k := ne_of_lt (hs_strict hlt)
          simp only [h2, h1, hne, ↓reduceIte, add_zero]
        · have h1 : ¬ s j ≤ mid j.castSucc := not_le.mpr (hmid_lt j)
          have h2 : s j ≤ mid j.succ := (hs_lt_mid j).le
          simp only [h2, h1, ↓reduceIte, zero_add]
        · have h1 : ¬ s j ≤ mid k.succ := not_le.mpr (by
            have hle : s ⟨k.1 + 1, by omega⟩ ≤ s j :=
              hs_strict.monotone (by change k.1 + 1 ≤ j.1; omega)
            have hlt' : mid k.succ < s ⟨k.1 + 1, by omega⟩ := by
              have := hmid_lt ⟨k.1 + 1, by omega⟩
              have hk' : (⟨k.1 + 1, by omega⟩ : Fin N).castSucc = k.succ := Fin.ext rfl
              rwa [hk'] at this
            linarith)
          have h2 : ¬ s j ≤ mid k.castSucc := not_le.mpr (by
            have := (hmid_lt k).trans (hs_lt_mid k); linarith [not_le.mp h1])
          have hne : s j ≠ s k := ne_of_gt (hs_strict hgt)
          simp only [h1, h2, hne, ↓reduceIte, add_zero]
      · simp [Multiset.count_eq_zero.mpr hqM]
    rw [hsplit, Multiset.card_add, Multiset.count_eq_card_filter_eq]
    congr 2; exact Multiset.filter_congr fun q _ ↦ eq_comm
  have hMA_in_S : ∀ q ∈ MA, q ∈ S := fun q hq ↦
    Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hq)
  have hMB'_in_S : ∀ q ∈ MB', q ∈ S := fun q hq ↦
    Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hq)
  have hstep_landau : ∀ k : Fin N,
      PaperLib.FactorialRatio.landauStep c d (mid k.succ : ℝ) -
        PaperLib.FactorialRatio.landauStep c d (mid k.castSucc : ℝ) =
      (MA.count (s k) : ℤ) - (MB'.count (s k) : ℤ) := by
    intro k
    rw [hlandau_eq _ (hmid_mem_Ioo k.succ).1.le (hmid_mem_Ioo k.succ).2,
      hlandau_eq _ (hmid_mem_Ioo k.castSucc).1.le (hmid_mem_Ioo k.castSucc).2,
      hfilt_step MA hMA_in_S k, hfilt_step MB' hMB'_in_S k]
    push_cast; ring
  have hmid0_val : PaperLib.FactorialRatio.landauStep c d (mid 0 : ℝ) = 0 := by
    rw [hlandau_eq _ (hmid_mem_Ioo 0).1.le (hmid_mem_Ioo 0).2]
    have hfilt0 : ∀ (M : Multiset ℚ), (∀ q ∈ M, q ∈ S) → M.filter (· ≤ mid 0) = 0 := by
      intro M hMS
      rw [Multiset.filter_eq_nil]
      intro q hqM
      obtain ⟨j, rfl⟩ := hs_surj q (hMS q hqM)
      exact not_le.mpr ((hmid_lt ⟨0, hN_pos⟩).trans_le
        (hs_strict.monotone (by change 0 ≤ j.1; omega)))
    rw [hfilt0 MA hMA_in_S, hfilt0 MB' hMB'_in_S]; simp
  have hmid_parity : ∀ k : ℕ, (hk : k ≤ N) →
      PaperLib.FactorialRatio.landauStep c d (mid ⟨k, by omega⟩ : ℝ) = ((k % 2 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => intro _; simpa using hmid0_val
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := hstep_landau ⟨k, by omega⟩
      have h01 := hlandau_01 (mid ⟨k + 1, by omega⟩) (hmid_mem_Ioo _).1 (hmid_mem_Ioo _).2
        (hmid_not_mem _)
      have hne_zero : (MA.count (s ⟨k, by omega⟩) : ℤ) - (MB'.count (s ⟨k, by omega⟩) : ℤ) ≠ 0 := by
        rcases Finset.mem_union.mp (hs_mem ⟨k, by omega⟩) with hA | hB
        · have hca : 0 < MA.count (s ⟨k, by omega⟩) :=
            Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hA)
          have hcb : MB'.count (s ⟨k, by omega⟩) = 0 := Multiset.count_eq_zero.mpr fun hm ↦
            Multiset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mp hA)
              (Multiset.mem_of_mem_erase hm)
          omega
        · have hcb : 0 < MB'.count (s ⟨k, by omega⟩) :=
            Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hB)
          have hca : MA.count (s ⟨k, by omega⟩) = 0 := Multiset.count_eq_zero.mpr fun hm ↦
            Multiset.disjoint_left.mp hdisj hm
              (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.mp hB))
          omega
      have hcast_succ : (⟨k, by omega⟩ : Fin N).succ = ⟨k + 1, by omega⟩ := rfl
      have hcast_prev : (⟨k, by omega⟩ : Fin N).castSucc = ⟨k, by omega⟩ := rfl
      rw [hcast_succ, hcast_prev, hprev] at hstep; omega
  have hcount_even_odd : ∀ k : Fin N,
      (k.1 % 2 = 0 → MA.count (s k) = 1 ∧ MB'.count (s k) = 0) ∧
      (k.1 % 2 = 1 → MA.count (s k) = 0 ∧ MB'.count (s k) = 1) := by
    intro k
    have hstep := hstep_landau k
    have h1 := hmid_parity k.1 (by omega)
    have h2 := hmid_parity (k.1 + 1) (by omega)
    have hcast_succ : k.succ = ⟨k.1 + 1, by omega⟩ := rfl
    have hcast_prev : k.castSucc = ⟨k.1, by omega⟩ := rfl
    rw [hcast_succ, hcast_prev, h1, h2] at hstep
    have hdisj_k : MA.count (s k) = 0 ∨ MB'.count (s k) = 0 := by
      by_cases hA : s k ∈ MA
      · right; exact Multiset.count_eq_zero.mpr fun hm ↦
          Multiset.disjoint_left.mp hdisj hA (Multiset.mem_of_mem_erase hm)
      · left; exact Multiset.count_eq_zero.mpr hA
    constructor <;> intro hp <;> omega
  have hmidN_val :
      PaperLib.FactorialRatio.landauStep c d (mid ⟨N, Nat.lt_succ_self N⟩ : ℝ) = 1 := by
    rw [hlandau_eq _ (hmid_mem_Ioo _).1.le (hmid_mem_Ioo _).2]
    have hfiltN : ∀ (M : Multiset ℚ), (∀ q ∈ M, q ∈ S) →
        M.filter (· ≤ mid ⟨N, Nat.lt_succ_self N⟩) = M := by
      intro M hMS; rw [Multiset.filter_eq_self]; intro q hqM
      obtain ⟨j, rfl⟩ := hs_surj q (hMS q hqM)
      have hle : s j ≤ s ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ :=
        hs_strict.monotone (by change j.1 ≤ N - 1; omega)
      have hlt : s ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ < mid ⟨N, Nat.lt_succ_self N⟩ := by
        have := hs_lt_mid ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩
        have hlast : (⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ : Fin N).succ =
            ⟨N, Nat.lt_succ_self N⟩ := by ext; dsimp; omega
        rwa [hlast] at this
      exact hle.trans hlt.le
    rw [hfiltN MA hMA_in_S, hfiltN MB' hMB'_in_S, hMB'_card]
    change (m : ℤ) - ((m - 1 : ℕ) : ℤ) = 1; omega
  have hN_odd : N % 2 = 1 := by
    have h := hmid_parity N le_rfl; rw [hmidN_val] at h; omega
  -- Sum the counts over `S` to get `N = 2 * m - 1`.
  have hsum_counts : ∀ (M : Multiset ℚ), (∀ q ∈ M, q ∈ S) →
      ∑ k : Fin N, M.count (s k) = M.card := by
    intro M hMS
    have h1 : ∑ q ∈ S, M.count q = M.card := by
      rw [← Multiset.toFinset_sum_count_eq M]
      refine (Finset.sum_subset (fun q hq ↦ hMS q (Multiset.mem_toFinset.mp hq))
        fun q _ hqM ↦ Multiset.count_eq_zero.mpr (fun hm ↦ hqM (Multiset.mem_toFinset.mpr hm))).symm
    rw [← h1]
    refine Finset.sum_bij (fun k _ ↦ s k) (fun k _ ↦ hs_mem k)
      (fun a _ b _ hab ↦ hs_strict.injective hab)
      (fun q hq ↦ by obtain ⟨k, rfl⟩ := hs_surj q hq; exact ⟨k, Finset.mem_univ k, rfl⟩)
      (fun _ _ ↦ rfl)
  have hN_eq : N = 2 * m - 1 := by
    have hsum_add : ∑ k : Fin N, (MA.count (s k) + MB'.count (s k)) = N := by
      have hterm : ∀ k : Fin N, MA.count (s k) + MB'.count (s k) = 1 := fun k ↦ by
        rcases Nat.mod_two_eq_zero_or_one k.1 with h0 | h1
        · obtain ⟨ha, hb'⟩ := (hcount_even_odd k).1 h0; omega
        · obtain ⟨ha, hb'⟩ := (hcount_even_odd k).2 h1; omega
      simp [hterm]
    rw [Finset.sum_add_distrib, hsum_counts MA hMA_in_S,
      hsum_counts MB' hMB'_in_S, hMB'_card] at hsum_add
    change m + (m - 1) = N at hsum_add; omega
  -- 6. Symmetry of `s` under index reversal.
  have hs_symm : ∀ k : Fin N, s ⟨N - 1 - k.1, by omega⟩ = 1 - s k := by
    let rev : Fin N → ℚ := fun k ↦ 1 - s ⟨N - 1 - k.1, by omega⟩
    have hrev_strict : StrictMono rev := fun a b hab ↦ by
      dsimp only [rev]
      have hlt : s ⟨N - 1 - b.1, by omega⟩ < s ⟨N - 1 - a.1, by omega⟩ :=
        hs_strict (by change N - 1 - b.1 < N - 1 - a.1; omega)
      linarith
    have hrev_eq : rev = s :=
      Finset.orderEmbOfFin_unique (s := S) rfl (fun k ↦ (hS_symm _).mpr (hs_mem _)) hrev_strict
    intro k
    have h := congrFun hrev_eq ⟨N - 1 - k.1, by omega⟩
    dsimp only [rev] at h
    have hfin : (⟨N - 1 - (N - 1 - k.1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
    rw [hfin] at h; exact h.symm
  -- 7. Define `α, β : Fin m → ℚ` and identify `MA` and `MB` with their images.
  let α : Fin m → ℚ := fun i ↦ s ⟨2 * i.1, by omega⟩
  let β : Fin m → ℚ := fun j ↦
    if hj : j.1 + 1 < m then s ⟨2 * j.1 + 1, by omega⟩ else 1
  have hMA_eq_map : MA = Finset.univ.val.map α := by
    ext q; rw [Multiset.count_map]
    by_cases hqS : q ∈ S
    · obtain ⟨k, rfl⟩ := hs_surj q hqS
      rcases Nat.mod_two_eq_zero_or_one k.1 with heven | hodd
      · rw [(hcount_even_odd k).1 heven |>.1]
        have hfilt : (Finset.univ.filter fun i : Fin m ↦ s k = α i) = {⟨k.1 / 2, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, α]
          constructor
          · intro h
            have h2 := congrArg Fin.val (hs_strict.injective h); dsimp at h2; ext; dsimp; omega
          · rintro rfl; congr 1; ext; dsimp; omega
        simpa [Finset.filter_val] using congrArg Multiset.card (congrArg Finset.val hfilt).symm
      · rw [(hcount_even_odd k).2 hodd |>.1]
        have hfilt : (Finset.univ.filter fun i : Fin m ↦ s k = α i) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, α]
          intro h; have h2 := congrArg Fin.val (hs_strict.injective h); dsimp at h2; omega
        simpa [Finset.filter_val] using congrArg Multiset.card (congrArg Finset.val hfilt).symm
    · rw [Multiset.count_eq_zero.mpr fun hm ↦ hqS (hMA_in_S q hm)]
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ q = α i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, α]
        intro h; exact hqS (h ▸ hs_mem _)
      simpa [Finset.filter_val] using congrArg Multiset.card (congrArg Finset.val hfilt).symm
  have hMB_eq_map : MB = Finset.univ.val.map β := by
    ext q
    rw [Multiset.count_map]
    by_cases hq1 : q = 1
    · subst hq1
      rw [hMB_count_one]
      have hfilt : (Finset.univ.filter fun j : Fin m ↦ (1 : ℚ) = β j) =
          {⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, β]
        constructor
        · intro h
          split_ifs at h with hj
          · exact absurd h.symm (ne_of_lt (hS_mem_Ioo _ (hs_mem _)).2)
          · ext; dsimp; omega
        · rintro rfl
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          simp only [hnot, ↓reduceDIte]
      simpa [Finset.filter_val] using congrArg Multiset.card (congrArg Finset.val hfilt).symm
    · rw [show MB.count q = MB'.count q by rw [hMB_eq_cons, Multiset.count_cons_of_ne hq1]]
      by_cases hqS : q ∈ S
      · obtain ⟨k, rfl⟩ := hs_surj q hqS
        rcases Nat.mod_two_eq_zero_or_one k.1 with heven | hodd
        · rw [(hcount_even_odd k).1 heven |>.2]
          have hfilt : (Finset.univ.filter fun j : Fin m ↦ s k = β j) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, β]
            split_ifs with hj
            · intro h; have h2 := congrArg Fin.val (hs_strict.injective h); dsimp at h2; omega
            · exact hq1
          simpa [Finset.filter_val] using congrArg Multiset.card (congrArg Finset.val hfilt).symm
        · rw [(hcount_even_odd k).2 hodd |>.2]
          have hfilt : (Finset.univ.filter fun j : Fin m ↦ s k = β j) = {⟨k.1 / 2, by omega⟩} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, β]
            constructor
            · intro h
              split_ifs at h with hj
              · have h2 := congrArg Fin.val (hs_strict.injective h); dsimp at h2; ext; dsimp; omega
              · exact absurd h hq1
            · rintro rfl
              have hlt : k.1 / 2 + 1 < m := by omega
              simp only [hlt, ↓reduceDIte]
              congr 1; ext; dsimp; omega
          simpa [Finset.filter_val] using congrArg Multiset.card (congrArg Finset.val hfilt).symm
      · rw [Multiset.count_eq_zero.mpr fun hm ↦ hqS (hMB'_in_S q hm)]
        have hfilt : (Finset.univ.filter fun j : Fin m ↦ q = β j) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, β]
          split_ifs with hj
          · intro h; exact hqS (h ▸ hs_mem _)
          · exact hq1
        simpa [Finset.filter_val] using congrArg Multiset.card (congrArg Finset.val hfilt).symm
  -- 8. Build the integral companion polynomials `polyA, polyB : ℤ[X]`.
  let rootC : ℚ → ℂ := fun q ↦ Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))
  let linC : ℚ → ℂ[X] := fun q ↦ Polynomial.X - Polynomial.C (rootC q)
  let A₀Z : ℤ[X] := ∏ i : Fin ℓ, (Polynomial.X ^ c i - 1)
  let B₀Z : ℤ[X] := ∏ j : Fin (ℓ + 1), (Polynomial.X ^ d j - 1)
  let A₀Q : ℚ[X] := A₀Z.map (Int.castRingHom ℚ)
  let B₀Q : ℚ[X] := B₀Z.map (Int.castRingHom ℚ)
  have hA₀Z_mon : A₀Z.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_pow_sub_C 1 (hc i).ne'
  have hB₀Z_mon : B₀Z.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_pow_sub_C 1 (hd j).ne'
  have hA₀Q_mon : A₀Q.Monic := hA₀Z_mon.map _
  have hB₀Q_mon : B₀Q.Monic := hB₀Z_mon.map _
  have hA₀C : A₀Q.map (Rat.castHom ℂ) = (MA₀.map linC).prod := by
    have hcomp : A₀Q.map (Rat.castHom ℂ) = A₀Z.map (Int.castRingHom ℂ) := by
      rw [Polynomial.map_map]; congr 1
    rw [hcomp]
    simp only [A₀Z, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, MA₀, multiset_map_sum, multiset_prod_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← prod_Icc_X_sub_exp_eq_X_pow_sub_one (hc i), Finset.prod_eq_multiset_prod]
    simp [block, linC, rootC, Multiset.map_map]
  have hB₀C : B₀Q.map (Rat.castHom ℂ) = (MB₀.map linC).prod := by
    have hcomp : B₀Q.map (Rat.castHom ℂ) = B₀Z.map (Int.castRingHom ℂ) := by
      rw [Polynomial.map_map]; congr 1
    rw [hcomp]
    simp only [B₀Z, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, MB₀, multiset_map_sum, multiset_prod_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← prod_Icc_X_sub_exp_eq_X_pow_sub_one (hd j), Finset.prod_eq_multiset_prod]
    simp [block, linC, rootC, Multiset.map_map]
  let gQ : ℚ[X] := EuclideanDomain.gcd A₀Q B₀Q
  have hgQ_ne : gQ ≠ 0 := fun h0 ↦ hA₀Q_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  let gMon : ℚ[X] := Polynomial.C (gQ.leadingCoeff)⁻¹ * gQ
  have hgMon_mon : gMon.Monic := by
    have hne : gQ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgQ_ne
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hne]
  have hgMon_dvd_A : gMon ∣ A₀Q := by
    obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left A₀Q B₀Q
    have hne : gQ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgQ_ne
    refine ⟨Polynomial.C gQ.leadingCoeff * u, ?_⟩
    dsimp only [gMon]
    calc A₀Q = gQ * u := hu
      _ = Polynomial.C (gQ.leadingCoeff⁻¹ * gQ.leadingCoeff) * (gQ * u) := by
            rw [inv_mul_cancel₀ hne, map_one, one_mul]
      _ = Polynomial.C gQ.leadingCoeff⁻¹ * gQ * (Polynomial.C gQ.leadingCoeff * u) := by
            rw [map_mul]; ring
  have hgMon_dvd_B : gMon ∣ B₀Q := by
    obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right A₀Q B₀Q
    have hne : gQ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgQ_ne
    refine ⟨Polynomial.C gQ.leadingCoeff * v, ?_⟩
    dsimp only [gMon]
    calc B₀Q = gQ * v := hv
      _ = Polynomial.C (gQ.leadingCoeff⁻¹ * gQ.leadingCoeff) * (gQ * v) := by
            rw [inv_mul_cancel₀ hne, map_one, one_mul]
      _ = Polynomial.C gQ.leadingCoeff⁻¹ * gQ * (Polynomial.C gQ.leadingCoeff * v) := by
            rw [map_mul]; ring
  obtain ⟨pQ, hpQ_mul⟩ := hgMon_dvd_A
  obtain ⟨qQ, hqQ_mul⟩ := hgMon_dvd_B
  have hpQ_mon : pQ.Monic := hgMon_mon.of_mul_monic_left (hpQ_mul ▸ hA₀Q_mon)
  have hqQ_mon : qQ.Monic := hgMon_mon.of_mul_monic_left (hqQ_mul ▸ hB₀Q_mon)
  have hcop_pqQ : IsCoprime pQ qQ := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A₀Q B₀Q
    refine ⟨Polynomial.C gQ.leadingCoeff⁻¹ * EuclideanDomain.gcdA A₀Q B₀Q,
      Polynomial.C gQ.leadingCoeff⁻¹ * EuclideanDomain.gcdB A₀Q B₀Q, ?_⟩
    apply mul_left_cancel₀ hgMon_mon.ne_zero
    calc
      gMon * (Polynomial.C gQ.leadingCoeff⁻¹ * EuclideanDomain.gcdA A₀Q B₀Q * pQ +
          Polynomial.C gQ.leadingCoeff⁻¹ * EuclideanDomain.gcdB A₀Q B₀Q * qQ)
        = Polynomial.C gQ.leadingCoeff⁻¹ *
            (A₀Q * EuclideanDomain.gcdA A₀Q B₀Q + B₀Q * EuclideanDomain.gcdB A₀Q B₀Q) := by
          rw [hpQ_mul, hqQ_mul]; ring
      _ = Polynomial.C gQ.leadingCoeff⁻¹ * gQ := by rw [← hbez]
      _ = gMon * 1 := by simp [gMon]
  let PC : ℂ[X] := (MA.map linC).prod
  let QC : ℂ[X] := (MB.map linC).prod
  let GC : ℂ[X] := (G.map linC).prod
  have hPC_mon : PC.Monic :=
    Polynomial.monic_multiset_prod_of_monic MA linC fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQC_mon : QC.Monic :=
    Polynomial.monic_multiset_prod_of_monic MB linC fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hGC_mon : GC.Monic :=
    Polynomial.monic_multiset_prod_of_monic G linC fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hcop_PQ : IsCoprime PC QC := by
    refine isCoprime_multiset_prod_left fun f hf ↦ isCoprime_multiset_prod_right fun g hg ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hf
    obtain ⟨b, hb', rfl⟩ := Multiset.mem_map.mp hg
    refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ?_))
    intro heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hqC : (a : ℂ) = (b : ℂ) + (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
    have hqQ : a = b + (k : ℚ) := by exact_mod_cast hqC
    obtain ⟨ha0, ha1⟩ := hMA_mem_Ioo a ha
    have hb_bounds : 0 < b ∧ b ≤ 1 := by
      by_cases hb1 : b = 1
      · subst hb1; norm_num
      · have hb'' : b ∈ MB' := (Multiset.mem_cons.mp (hMB_eq_cons ▸ hb')).resolve_left hb1
        exact ⟨(hMB'_mem_Ioo b hb'').1, (hMB'_mem_Ioo b hb'').2.le⟩
    have hk0 : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℚ) < (k : ℚ) by linarith)
      have h2' : k < 1 := by exact_mod_cast (show (k : ℚ) < 1 by linarith)
      omega
    have hab : a = b := by simpa [hk0] using hqQ
    exact Multiset.disjoint_left.mp hdisj ha (hab ▸ hb')
  have hA₀C_split : A₀Q.map (Rat.castHom ℂ) = GC * PC := by
    rw [hA₀C, hMA₀_eq, Multiset.map_add, Multiset.prod_add, mul_comm]
  have hB₀C_split : B₀Q.map (Rat.castHom ℂ) = GC * QC := by
    rw [hB₀C, hMB₀_eq, Multiset.map_add, Multiset.prod_add, mul_comm]
  have hcross : pQ.map (Rat.castHom ℂ) * QC = qQ.map (Rat.castHom ℂ) * PC := by
    have h1 : gMon.map (Rat.castHom ℂ) * pQ.map (Rat.castHom ℂ) = GC * PC := by
      rw [← Polynomial.map_mul, ← hpQ_mul, hA₀C_split]
    have h2 : gMon.map (Rat.castHom ℂ) * qQ.map (Rat.castHom ℂ) = GC * QC := by
      rw [← Polynomial.map_mul, ← hqQ_mul, hB₀C_split]
    have h3 : (gMon.map (Rat.castHom ℂ) * GC) * (pQ.map (Rat.castHom ℂ) * QC) =
        (gMon.map (Rat.castHom ℂ) * GC) * (qQ.map (Rat.castHom ℂ) * PC) := by
      calc (gMon.map (Rat.castHom ℂ) * GC) * (pQ.map (Rat.castHom ℂ) * QC)
          = (gMon.map (Rat.castHom ℂ) * pQ.map (Rat.castHom ℂ)) * (GC * QC) := by ring
        _ = (GC * PC) * (gMon.map (Rat.castHom ℂ) * qQ.map (Rat.castHom ℂ)) := by rw [h1, ← h2]
        _ = (gMon.map (Rat.castHom ℂ) * GC) * (qQ.map (Rat.castHom ℂ) * PC) := by ring
    exact mul_left_cancel₀ (mul_ne_zero (hgMon_mon.map _).ne_zero hGC_mon.ne_zero) h3
  have hpQ_map_eq : pQ.map (Rat.castHom ℂ) = PC := by
    have hdvd1 : PC ∣ pQ.map (Rat.castHom ℂ) :=
      hcop_PQ.dvd_of_dvd_mul_right ⟨qQ.map (Rat.castHom ℂ), by linear_combination hcross⟩
    have hdvd2 : pQ.map (Rat.castHom ℂ) ∣ PC :=
      (hcop_pqQ.map (Polynomial.mapRingHom (Rat.castHom ℂ))).dvd_of_dvd_mul_left
        ⟨QC, by simp only [Polynomial.coe_mapRingHom]; linear_combination -hcross⟩
    exact Polynomial.eq_of_monic_of_associated (hpQ_mon.map _) hPC_mon
      (associated_of_dvd_dvd hdvd2 hdvd1)
  have hqQ_map_eq : qQ.map (Rat.castHom ℂ) = QC := by
    have h1 := hcross
    rw [hpQ_map_eq, mul_comm PC QC] at h1
    exact (mul_right_cancel₀ hPC_mon.ne_zero h1).symm
  obtain ⟨polyA, hpolyA_Q⟩ := exists_int_poly_of_map_eq_prod_roots_of_unity pQ MA hpQ_map_eq
  obtain ⟨polyB, hpolyB_Q⟩ := exists_int_poly_of_map_eq_prod_roots_of_unity qQ MB hqQ_map_eq
  have hpolyA_C : polyA.map (Int.castRingHom ℂ) =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (rootC (α i))) := by
    have hcomp : polyA.map (Int.castRingHom ℂ) =
        (polyA.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) := by rw [Polynomial.map_map]; congr 1
    rw [hcomp, hpolyA_Q, hpQ_map_eq]; dsimp only [PC]; rw [hMA_eq_map, Multiset.map_map]; rfl
  have hpolyB_C : polyB.map (Int.castRingHom ℂ) =
      ∏ j : Fin m, (Polynomial.X - Polynomial.C (rootC (β j))) := by
    have hcomp : polyB.map (Int.castRingHom ℂ) =
        (polyB.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) := by rw [Polynomial.map_map]; congr 1
    rw [hcomp, hpolyB_Q, hqQ_map_eq]; dsimp only [QC]; rw [hMB_eq_map, Multiset.map_map]; rfl
  have hpolyA_mon : polyA.Monic := by
    change polyA.leadingCoeff = 1
    apply Int.cast_injective (α := ℚ)
    have hlc := Polynomial.leadingCoeff_map_of_injective
      (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) polyA
    rw [hpolyA_Q] at hlc
    simpa [hpQ_mon.leadingCoeff] using hlc.symm
  have hpolyB_mon : polyB.Monic := by
    change polyB.leadingCoeff = 1
    apply Int.cast_injective (α := ℚ)
    have hlc := Polynomial.leadingCoeff_map_of_injective
      (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) polyB
    rw [hpolyB_Q] at hlc
    simpa [hqQ_mon.leadingCoeff] using hlc.symm
  have hpolyA_deg : polyA.natDegree = m := by
    have h1 : (polyA.map (Int.castRingHom ℂ)).natDegree = polyA.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    rw [← h1, hpolyA_C, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hpolyB_deg : polyB.natDegree = m := by
    have h1 : (polyB.map (Int.castRingHom ℂ)).natDegree = polyB.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    rw [← h1, hpolyB_C, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hnorm_rootC : ∀ q : ℚ, ‖rootC q‖ = 1 := fun q ↦ by
    dsimp only [rootC]
    rw [show (2 * Real.pi * Complex.I * (q : ℂ)) = ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hpolyA_ev0 : |polyA.eval 0| = 1 := by
    have hnorm : ‖((polyA.eval 0 : ℤ) : ℂ)‖ = 1 := by
      have hev : ((polyA.eval 0 : ℤ) : ℂ) = (polyA.map (Int.castRingHom ℂ)).eval 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_map, Int.coe_castRingHom]
      rw [hev, hpolyA_C, Polynomial.eval_prod, norm_prod]
      exact Finset.prod_eq_one fun i _ ↦ by simp [hnorm_rootC]
    rw [Complex.norm_intCast] at hnorm
    exact_mod_cast hnorm
  have hpolyB_ev0 : |polyB.eval 0| = 1 := by
    have hnorm : ‖((polyB.eval 0 : ℤ) : ℂ)‖ = 1 := by
      have hev : ((polyB.eval 0 : ℤ) : ℂ) = (polyB.map (Int.castRingHom ℂ)).eval 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_map, Int.coe_castRingHom]
      rw [hev, hpolyB_C, Polynomial.eval_prod, norm_prod]
      exact Finset.prod_eq_one fun j _ ↦ by simp [hnorm_rootC]
    rw [Complex.norm_intCast] at hnorm
    exact_mod_cast hnorm
  -- 9. Assemble `InterlacingPair` and verify the Pochhammer rescaling identity.
  let D : InterlacingPair :=
    { m := m, hm := hm_pos, α := α, β := β
      α_pos := fun i ↦ (hS_mem_Ioo _ (hs_mem _)).1
      α_lt_β := fun i ↦ by
        dsimp only [α, β]
        split_ifs with hi
        · exact hs_strict (by change 2 * i.1 < 2 * i.1 + 1; omega)
        · exact (hS_mem_Ioo _ (hs_mem _)).2
      β_lt_α_succ := fun i hi ↦ by
        dsimp only [α, β]
        simp only [hi, ↓reduceDIte]
        exact hs_strict (by change 2 * i.1 + 1 < 2 * (i.1 + 1); omega)
      β_last := by
        dsimp only [β]
        have hnot : ¬ (m - 1 + 1 < m) := by omega
        simp only [hnot, ↓reduceDIte]
      α_symm := fun i ↦ by
        dsimp only [α]
        have h := hs_symm ⟨2 * i.1, by omega⟩
        have hfin : (⟨2 * (m - 1 - i.1), by omega⟩ : Fin N) = ⟨N - 1 - 2 * i.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, h]
      β_symm := fun j hj ↦ by
        dsimp only [β]
        have hj' : m - 2 - j.1 + 1 < m := by omega
        simp only [hj', hj, ↓reduceDIte]
        have h := hs_symm ⟨2 * j.1 + 1, by omega⟩
        have hfin : (⟨2 * (m - 2 - j.1) + 1, by omega⟩ : Fin N) =
            ⟨N - 1 - (2 * j.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, h]
      polyA := polyA, polyB := polyB
      polyA_monic := hpolyA_mon, polyB_monic := hpolyB_mon
      polyA_natDegree := hpolyA_deg, polyB_natDegree := hpolyB_deg
      polyA_eval_zero_abs := hpolyA_ev0, polyB_eval_zero_abs := hpolyB_ev0
      polyA_eq_prod := hpolyA_C, polyB_eq_prod := hpolyB_C }
  let C : ℚ := (∏ i : Fin ℓ, (c i : ℚ) ^ c i) / (∏ j : Fin (ℓ + 1), (d j : ℚ) ^ d j)
  have hC_pos : 0 < C :=
    div_pos (Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hc i)) _)
      (Finset.prod_pos fun j _ ↦ pow_pos (Nat.cast_pos.mpr (hd j)) _)
  refine ⟨D, C, hC_pos, ?_⟩
  ext n
  rw [PaperLib.FactorialRatio.coeff_series, PowerSeries.coeff_rescale, coeff_hypergeomSeries,
    PaperLib.FactorialRatio.term_eq_prod_div, hypergeomCoeff_def]
  have hnum : (∏ i : Fin ℓ, ((c i * n)! : ℚ)) =
      (∏ i : Fin ℓ, (c i : ℚ) ^ c i) ^ n *
        (MA₀.map fun q ↦ (ascPochhammer ℚ n).eval q).prod := by
    have h1 : ∀ i : Fin ℓ, ((c i * n)! : ℚ) =
        ((c i : ℚ) ^ c i) ^ n * ((block (c i)).map fun q ↦ (ascPochhammer ℚ n).eval q).prod := by
      intro i
      rw [factorial_mul_eq_pow_mul_prod_ascPochhammer (hc i) n, pow_mul,
        Finset.prod_eq_multiset_prod]
      simp [block, Multiset.map_map]
    rw [Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_mul_distrib, Finset.prod_pow]
    simp [MA₀, multiset_map_sum, multiset_prod_sum]
  have hden : (∏ j : Fin (ℓ + 1), ((d j * n)! : ℚ)) =
      (∏ j : Fin (ℓ + 1), (d j : ℚ) ^ d j) ^ n *
        (MB₀.map fun q ↦ (ascPochhammer ℚ n).eval q).prod := by
    have h1 : ∀ j : Fin (ℓ + 1), ((d j * n)! : ℚ) =
        ((d j : ℚ) ^ d j) ^ n * ((block (d j)).map fun q ↦ (ascPochhammer ℚ n).eval q).prod := by
      intro j
      rw [factorial_mul_eq_pow_mul_prod_ascPochhammer (hd j) n, pow_mul,
        Finset.prod_eq_multiset_prod]
      simp [block, Multiset.map_map]
    rw [Finset.prod_congr rfl fun j _ ↦ h1 j, Finset.prod_mul_distrib, Finset.prod_pow]
    simp [MB₀, multiset_map_sum, multiset_prod_sum]
  have hG_pos : 0 < (G.map fun q ↦ (ascPochhammer ℚ n).eval q).prod := by
    refine Multiset.prod_pos fun x hx ↦ ?_
    obtain ⟨q, hqG, rfl⟩ := Multiset.mem_map.mp hx
    have hqA0 : q ∈ MA₀ :=
      Multiset.mem_of_subset (Multiset.subset_of_le Multiset.inter_le_left) hqG
    rw [Multiset.mem_sum] at hqA0
    obtain ⟨i, _, hi⟩ := hqA0
    exact ascPochhammer_eval_pos (hblock_pos (hc i) q hi).1 n
  have hMA_prod : (MA.map fun q ↦ (ascPochhammer ℚ n).eval q).prod =
      ∏ i : Fin m, (ascPochhammer ℚ n).eval (D.α i) := by
    rw [hMA_eq_map, Multiset.map_map]; rfl
  have hMB_prod : (MB.map fun q ↦ (ascPochhammer ℚ n).eval q).prod =
      ∏ j : Fin m, (ascPochhammer ℚ n).eval (D.β j) := by
    rw [hMB_eq_map, Multiset.map_map]; rfl
  rw [hnum, hden, hMA₀_eq, hMB₀_eq, Multiset.map_add, Multiset.map_add,
    Multiset.prod_add, Multiset.prod_add, hMA_prod, hMB_prod]
  dsimp only [C]
  rw [div_pow]
  have hG_ne : (G.map fun q ↦ (ascPochhammer ℚ n).eval q).prod ≠ 0 := hG_pos.ne'
  have hden_d_ne : (∏ j : Fin (ℓ + 1), (d j : ℚ) ^ d j) ^ n ≠ 0 :=
    pow_ne_zero n (Finset.prod_pos fun j _ ↦ pow_pos (Nat.cast_pos.mpr (hd j)) _).ne'
  have hMB_ne : (∏ j : Fin m, (ascPochhammer ℚ n).eval (D.β j)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ ascPochhammer_eval_pos (D.β_pos j) n).ne'
  field_simp [hG_ne, hden_d_ne, hMB_ne]
  have hcancel : (∏ j : Fin m, (ascPochhammer ℚ n).eval (D.β j)) *
      (∏ j : Fin m, (ascPochhammer ℚ n).eval (D.β j))⁻¹ = 1 := mul_inv_cancel₀ hMB_ne
  linear_combination
    -(((∏ x : Fin ℓ, (c x : ℚ) ^ c x) ^ n *
      ∏ i : Fin m, (ascPochhammer ℚ n).eval (D.α i)) * hcancel)

end PaperLib.Hypergeometric
