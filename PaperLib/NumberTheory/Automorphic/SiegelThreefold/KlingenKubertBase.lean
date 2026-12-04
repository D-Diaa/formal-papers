/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kubert–Lang Ordinary Distributions, Universal Module $U_m$, and Reduced-Set Spanning

Foundational framework for the one-dimensional Kubert–Lang theory of universal ordinary
distributions on $\mathbb{Q}/\mathbb{Z}$ and finite level rings $\mathbb{Z}/m\mathbb{Z}$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ordinary and Weight-$w$ Distributions on $\mathbb{Q}/\mathbb{Z}$ and
   $\mathbb{Z}/m\mathbb{Z}$**: defines `kubertLangQZ` ($\mathbb{Q}/\mathbb{Z}$), weight-$w$ and
   ordinary distribution relations $n^w \sum_{k=0}^{n-1} f(\overline{(x+k)/n}) = f(\overline{x})$,
   proves prime-generation equivalences for $\mathbb{Q}/\mathbb{Z}$ and $\mathbb{Z}/m\mathbb{Z}$,
   defines finite-level restriction `kubertLangLevelOfQZ`, punctured distributions on
   $(\mathbb{Z}/m\mathbb{Z}) \setminus \{0\}$, and level compatibility along $m \mid M$.
2. **Universal Ordinary Distribution $U_m$ and Punctured Quotient $U_m^\circ$**: constructs
   $U_m = (\mathbb{Z}/m\mathbb{Z} \to_0 \mathbb{Z}) / \mathcal{R}_m$ and $U_m^\circ = U_m /
   \mathbb{Z}[0]$ with their universal properties (`kubertLangUniversalLiftEquiv`,
   `kubertLangPuncturedLift`).
3. **Kubert Reduced Basis Set $Z_m$ and Spanning Theorem**: defines the CRT reduced set
   $Z_m \subseteq \mathbb{Z}/m\mathbb{Z}$ of elements whose $p$-primary coordinate lies below
   $(p - 1) p^{v_p(m) - 1}$ for every prime $p \mid m$, proves $|Z_m| = \varphi(m)$, and proves
   by well-founded induction on $(\mathrm{addOrderOf}(x), \mathrm{bad}(x))$ that $Z_m$ spans
   $U_m$ over $\mathbb{Z}$.

## References

* D. S. Kubert, *The universal ordinary distribution*, Bull. Soc. Math. France **107** (1979),
  179–202.
* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften
  **244**, Springer, 1981, Chapter 1.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 12.
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Ordinary and Weight-$w$ Distributions on $\mathbb{Q}/\mathbb{Z}$ and
$\mathbb{Z}/m\mathbb{Z}$ -/

section Distributions

/-- The quotient additive group $\mathbb{Q}/\mathbb{Z}$, realized as
`ℚ ⧸ (Int.castAddHom ℚ).range`. -/
abbrev kubertLangQZ : Type :=
  ℚ ⧸ (Int.castAddHom ℚ).range

/-- Canonical projection $\mathbb{Q} \to \mathbb{Q}/\mathbb{Z}$. -/
@[expose] def kubertLangToQZ : ℚ →+ kubertLangQZ :=
  QuotientAddGroup.mk' (Int.castAddHom ℚ).range

/-- Two rationals map to the same class in `kubertLangQZ` iff their difference is an integer. -/
theorem kubertLang_toQZ_eq_iff (x y : ℚ) :
    kubertLangToQZ x = kubertLangToQZ y ↔ ∃ z : ℤ, (z : ℚ) = y - x := by
  change QuotientAddGroup.mk (s := (Int.castAddHom ℚ).range) x = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by simpa [sub_eq_add_neg, add_comm] using hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by simpa [sub_eq_add_neg, add_comm] using hz⟩⟩

/-- Every rational number equals its fractional part in `kubertLangQZ`. -/
theorem kubertLang_toQZ_fract (x : ℚ) :
    kubertLangToQZ (Int.fract x) = kubertLangToQZ x :=
  (kubertLang_toQZ_eq_iff _ _).mpr ⟨⌊x⌋, by rw [Int.fract]; ring⟩

/-- A function $f : \mathbb{Q}/\mathbb{Z} \to A$ is a **weight-$w$ Kubert–Lang distribution** if
$n^w \cdot \sum_{k=0}^{n-1} f(\overline{(x + k)/n}) = f(\overline{x})$ for all $n \ge 1$ and
$x \in \mathbb{Q}$. -/
@[expose] def kubertLangIsWeightDistrib {A : Type*} [AddCommMonoid A] (w : ℕ)
    (f : kubertLangQZ → A) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x : ℚ,
    (n ^ w) • ∑ k ∈ Finset.range n, f (kubertLangToQZ ((x + (k : ℚ)) / (n : ℚ))) =
      f (kubertLangToQZ x)

/-- A function $f : \mathbb{Q}/\mathbb{Z} \to A$ is an **ordinary distribution** if
$\sum_{k=0}^{n-1} f(\overline{(x+k)/n}) = f(\overline{x})$ for all $n \ge 1$ and $x \in
\mathbb{Q}$. -/
@[expose] def kubertLangIsOrdinaryDistrib {A : Type*} [AddCommMonoid A]
    (f : kubertLangQZ → A) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x : ℚ,
    ∑ k ∈ Finset.range n, f (kubertLangToQZ ((x + (k : ℚ)) / (n : ℚ))) =
      f (kubertLangToQZ x)

/-- Weight-$0$ distributions coincide identically with ordinary distributions. -/
theorem kubertLang_isWeightDistrib_zero_iff {A : Type*} [AddCommMonoid A]
    (f : kubertLangQZ → A) :
    kubertLangIsWeightDistrib 0 f ↔ kubertLangIsOrdinaryDistrib f := by
  simp only [kubertLangIsWeightDistrib, kubertLangIsOrdinaryDistrib, pow_zero, one_nsmul]

private lemma kubertLang_sum_range_mul {A : Type*} [AddCommMonoid A] (a b : ℕ) (g : ℕ → A) :
    ∑ k ∈ Finset.range (a * b), g k =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, g (i + a * j) := by
  by_cases ha : a = 0
  · subst ha; simp
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun k ↦ ⟨k % a, k / a⟩) (fun p ↦ p.1 + a * p.2)
    (fun k hk ↦ Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k ha0),
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_range.mp hk))⟩)
    (fun p hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2 ⊢
      calc p.1 + a * p.2 < a + a * p.2 := Nat.add_lt_add_right h1 _
        _ = a * (p.2 + 1) := by ring
        _ ≤ a * b := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h2))
    (fun k _ ↦ Nat.mod_add_div k a)
    (fun p hp ↦ by
      have h1 : p.1 < a := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
      ext
      · exact (Nat.add_mul_mod_self_left p.1 a p.2).trans (Nat.mod_eq_of_lt h1)
      · rw [Nat.add_mul_div_left _ _ ha0, Nat.div_eq_of_lt h1, zero_add])
    (fun k _ ↦ congrArg g (Nat.mod_add_div k a).symm)

/-- **Prime-generation equivalence for weight-$w$ distributions on $\mathbb{Q}/\mathbb{Z}$**:
$f$ satisfies the weight-$w$ distribution relation for all $n \ge 1$ iff it satisfies it for every
prime $p$. -/
theorem kubertLang_isWeightDistrib_iff_prime {A : Type*} [AddCommMonoid A] (w : ℕ)
    (f : kubertLangQZ → A) :
    kubertLangIsWeightDistrib w f ↔
      ∀ (p : ℕ), p.Prime → ∀ x : ℚ,
        (p ^ w) • ∑ k ∈ Finset.range p, f (kubertLangToQZ ((x + (k : ℚ)) / (p : ℚ))) =
          f (kubertLangToQZ x) := by
  refine ⟨fun hf p hp x ↦ hf p hp.pos x, fun hprime n hn ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x
    by_cases hn1 : n = 1
    · subst hn1
      simp only [one_pow, one_nsmul, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
        add_zero, Nat.cast_one, div_one]
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      set p := n.minFac; set m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hpm; omega
      have hm_lt : m < n := by have := hp.two_le; nlinarith
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [← hpm, mul_pow, mul_comm (p ^ w) (m ^ w), mul_nsmul,
        kubertLang_sum_range_mul p m, Finset.smul_sum]
      have hinner : ∀ i ∈ Finset.range p,
          (m ^ w) • ∑ j ∈ Finset.range m,
              f (kubertLangToQZ ((x + ((i + p * j : ℕ) : ℚ)) / ((p * m : ℕ) : ℚ))) =
            f (kubertLangToQZ ((x + (i : ℚ)) / (p : ℚ))) := fun i _ ↦ by
        have harg : ∀ j : ℕ, (x + ((i + p * j : ℕ) : ℚ)) / ((p * m : ℕ) : ℚ) =
            (((x + (i : ℚ)) / (p : ℚ)) + (j : ℚ)) / (m : ℚ) := fun j ↦ by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; field_simp [hp_ne, hm_ne]; ring
        simp_rw [harg]; exact ih m hm_lt hm_pos ((x + (i : ℚ)) / (p : ℚ))
      rw [Finset.sum_congr rfl hinner]; exact hprime p hp x

/-- **Prime-generation equivalence for ordinary distributions on $\mathbb{Q}/\mathbb{Z}$**. -/
theorem kubertLang_isOrdinaryDistrib_iff_prime {A : Type*} [AddCommMonoid A]
    (f : kubertLangQZ → A) :
    kubertLangIsOrdinaryDistrib f ↔
      ∀ (p : ℕ), p.Prime → ∀ x : ℚ,
        ∑ k ∈ Finset.range p, f (kubertLangToQZ ((x + (k : ℚ)) / (p : ℚ))) =
          f (kubertLangToQZ x) := by
  simpa only [kubertLang_isWeightDistrib_zero_iff, pow_zero, one_nsmul] using
    kubertLang_isWeightDistrib_iff_prime 0 f

/-- Finite-level ordinary distribution predicate on `ZMod m`: for every positive divisor `d ∣ m`
and every `b : ZMod m`, `∑ k ∈ Finset.range d, f (b + k * (m / d)) = f (d * b)`. -/
@[expose] def kubertLangIsLevelDistrib {A : Type*} [AddCommMonoid A] (m : ℕ)
    (f : ZMod m → A) : Prop :=
  ∀ (d : ℕ), d ∣ m → 0 < d → ∀ b : ZMod m,
    ∑ k ∈ Finset.range d, f (b + ((k * (m / d) : ℕ) : ZMod m)) = f ((d : ZMod m) * b)

/-- **Prime-generation equivalence for finite-level ordinary distributions on `ZMod m`**. -/
theorem kubertLang_isLevelDistrib_iff_prime {A : Type*} [AddCommMonoid A] {m : ℕ}
    (f : ZMod m → A) :
    kubertLangIsLevelDistrib m f ↔
      ∀ (p : ℕ), p.Prime → p ∣ m → ∀ b : ZMod m,
        ∑ k ∈ Finset.range p, f (b + ((k * (m / p) : ℕ) : ZMod m)) =
          f ((p : ZMod m) * b) := by
  refine ⟨fun hf p hp hpm b ↦ hf p hpm hp.pos b, fun hprime d hd hd0 ↦ ?_⟩
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro b
    by_cases hd1 : d = 1
    · subst hd1
      simp only [Finset.range_one, Finset.sum_singleton, zero_mul, Nat.cast_zero, add_zero,
        Nat.cast_one, one_mul]
    · have hp : d.minFac.Prime := Nat.minFac_prime hd1
      set p := d.minFac; set q := d / p
      have hpq : p * q = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hpq; omega
      have hq_lt : q < d := by have := hp.two_le; nlinarith
      have hp_m : p ∣ m := (Nat.minFac_dvd d).trans hd
      have hq_m : q ∣ m := ⟨p * (m / d), by
        rw [← mul_assoc, mul_comm q p, hpq, Nat.mul_div_cancel' hd]⟩
      have hdiv_pq : m / q = p * (m / d) := Nat.eq_of_mul_eq_mul_right hq_pos (by
        rw [Nat.div_mul_cancel hq_m, mul_right_comm, hpq, Nat.mul_div_cancel' hd])
      have hdiv_p : q * (m / d) = m / p := Nat.eq_of_mul_eq_mul_right hp.pos (by
        rw [Nat.div_mul_cancel hp_m, mul_right_comm, mul_comm q p, hpq, Nat.mul_div_cancel' hd])
      rw [show Finset.range d = Finset.range (q * p) by rw [mul_comm, hpq],
        kubertLang_sum_range_mul q p]
      have hstep : ∀ i ∈ Finset.range q,
          ∑ j ∈ Finset.range p, f (b + (((i + q * j) * (m / d) : ℕ) : ZMod m)) =
            f ((p : ZMod m) * b + ((i * (m / q) : ℕ) : ZMod m)) := fun i _ ↦ by
        have hterm : ∀ j ∈ Finset.range p,
            b + (((i + q * j) * (m / d) : ℕ) : ZMod m) =
              (b + ((i * (m / d) : ℕ) : ZMod m)) + ((j * (m / p) : ℕ) : ZMod m) :=
          fun j _ ↦ by
          rw [add_mul, mul_right_comm q j, hdiv_p, mul_comm (m / p) j, Nat.cast_add, add_assoc]
        rw [Finset.sum_congr rfl (fun j hj ↦ congrArg f (hterm j hj)),
          hprime p hp hp_m (b + ((i * (m / d) : ℕ) : ZMod m))]
        congr 1; rw [mul_add, ← Nat.cast_mul, hdiv_pq, ← Nat.mul_left_comm]
      rw [Finset.sum_congr rfl hstep, ih q hq_lt hq_m hq_pos ((p : ZMod m) * b)]
      congr 1; rw [← mul_assoc, ← Nat.cast_mul, mul_comm q p, hpq]

/-- Restricting a function on $\mathbb{Q}/\mathbb{Z}$ to level $m \ge 1$ via
$a \mapsto \overline{a.\mathrm{val} / m}$. -/
@[expose] def kubertLangLevelOfQZ {A : Type*} (m : ℕ) (f : kubertLangQZ → A)
    (a : ZMod m) : A :=
  f (kubertLangToQZ ((a.val : ℚ) / (m : ℚ)))

/-- `kubertLangLevelOfQZ` evaluates `f` at `(n : ℚ) / (m : ℚ)` for any natural number `n`. -/
theorem kubertLang_levelOfQZ_natCast {A : Type*} {m : ℕ} [NeZero m]
    (f : kubertLangQZ → A) (n : ℕ) :
    kubertLangLevelOfQZ m f (n : ZMod m) = f (kubertLangToQZ ((n : ℚ) / (m : ℚ))) := by
  unfold kubertLangLevelOfQZ
  congr 1; rw [kubertLang_toQZ_eq_iff, ZMod.val_natCast]
  refine ⟨(n / m : ℕ), ?_⟩
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hdiv : ((n % m : ℕ) : ℚ) + (m : ℚ) * ((n / m : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast Nat.mod_add_div n m
  rw [Int.cast_natCast]; field_simp [hm0]; linarith

/-- Any ordinary distribution on $\mathbb{Q}/\mathbb{Z}$ restricts to a level-$m$ ordinary
distribution on $\mathbb{Z}/m\mathbb{Z}$ for every $m \ge 1$. -/
theorem kubertLang_isLevelDistrib_levelOfQZ {A : Type*} [AddCommMonoid A]
    {m : ℕ} [NeZero m] {f : kubertLangQZ → A} (hf : kubertLangIsOrdinaryDistrib f) :
    kubertLangIsLevelDistrib m (kubertLangLevelOfQZ m f) := by
  intro d hd hd0 b
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have hdm : ((m / d : ℕ) : ℚ) * (d : ℚ) = (m : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hterm : ∀ k ∈ Finset.range d,
      kubertLangLevelOfQZ m f (b + ((k * (m / d) : ℕ) : ZMod m)) =
        f (kubertLangToQZ ((((d * b.val : ℕ) : ℚ) / (m : ℚ) + (k : ℚ)) / (d : ℚ))) := by
    intro k _
    have hcast : b + ((k * (m / d) : ℕ) : ZMod m) = ((b.val + k * (m / d) : ℕ) : ZMod m) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hcast, kubertLang_levelOfQZ_natCast]
    congr 2; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; field_simp [hm_ne, hd_ne]; nlinarith
  rw [Finset.sum_congr rfl hterm, hf d hd0 (((d * b.val : ℕ) : ℚ) / (m : ℚ))]
  rw [show (d : ZMod m) * b = ((d * b.val : ℕ) : ZMod m) by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val],
    kubertLang_levelOfQZ_natCast]

/-- Compatibility embedding `ZMod m →+ ZMod M` sending `a ↦ (M / m) * a` for `m ∣ M`. -/
def kubertLangEmbedLevel {m M : ℕ} (h : m ∣ M) : ZMod m →+ ZMod M where
  toFun a := ((M / m : ℕ) : ZMod M) * (a.val : ZMod M)
  map_zero' := by simp
  map_add' a b := by
    by_cases hm : m = 0
    · subst hm; simp
    have _ : NeZero m := ⟨hm⟩
    have hM : M = (M / m) * m := (Nat.div_mul_cancel h).symm
    have hcast : (((M / m) * (a + b).val : ℕ) : ZMod M) =
        (((M / m) * (a.val + b.val) : ℕ) : ZMod M) := by
      rw [ZMod.val_add]
      conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) m, mul_add, ← mul_assoc, ← hM]
      simp [Nat.cast_add, Nat.cast_mul]
    simpa only [Nat.cast_mul, Nat.cast_add, mul_add] using hcast

/-- Pulling back a level-$M$ ordinary distribution along `kubertLangEmbedLevel (m ∣ M)` yields a
level-$m$ ordinary distribution. -/
theorem kubertLang_isLevelDistrib_comp_embedLevel {A : Type*} [AddCommMonoid A]
    {m M : ℕ} (h : m ∣ M) {f : ZMod M → A}
    (hf : kubertLangIsLevelDistrib M f) :
    kubertLangIsLevelDistrib m (fun a ↦ f (kubertLangEmbedLevel h a)) := by
  intro d hd hd0 b
  have hdM : d ∣ M := hd.trans h
  have hratio : M / d = (M / m) * (m / d) := Nat.eq_of_mul_eq_mul_right hd0 (by
    rw [Nat.div_mul_cancel hdM, mul_assoc, Nat.div_mul_cancel hd, Nat.div_mul_cancel h])
  have hterm : ∀ k ∈ Finset.range d,
      kubertLangEmbedLevel h (b + ((k * (m / d) : ℕ) : ZMod m)) =
        kubertLangEmbedLevel h b + ((k * (M / d) : ℕ) : ZMod M) := fun k _ ↦ by
    rw [map_add]; congr 1
    change ((M / m : ℕ) : ZMod M) * (((k * (m / d) : ℕ) : ZMod m).val : ZMod M) =
      ((k * (M / d) : ℕ) : ZMod M)
    have hcast : (((M / m) * ((k * (m / d)) % m) : ℕ) : ZMod M) =
        (((M / m) * (k * (m / d)) : ℕ) : ZMod M) := by
      have hM : M = (M / m) * m := (Nat.div_mul_cancel h).symm
      conv_rhs => rw [← Nat.mod_add_div (k * (m / d)) m, mul_add, ← mul_assoc, ← hM]
      simp [Nat.cast_add, Nat.cast_mul]
    rw [ZMod.val_natCast, ← Nat.cast_mul, hcast, hratio, Nat.mul_left_comm]
  rw [Finset.sum_congr rfl (fun k hk ↦ congrArg f (hterm k hk)), hf d hdM hd0]
  congr 1; rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

/-- Every fiber point `b + k * (m / d)` is nonzero in `ZMod m` when `d ∣ m` and `d * b ≠ 0`. -/
theorem kubertLang_fiber_ne_zero {m d : ℕ} (hd : d ∣ m) {b : ZMod m}
    (hb : (d : ZMod m) * b ≠ 0) (k : ℕ) : b + ((k * (m / d) : ℕ) : ZMod m) ≠ 0 := fun h0 ↦
  hb (by
    have hmul := congrArg ((d : ZMod m) * ·) h0
    rw [mul_zero, mul_add, ← Nat.cast_mul, Nat.mul_left_comm, Nat.mul_div_cancel' hd,
      Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hmul
    exact hmul)

/-- For `d ∣ m` (`d > 0`) and `1 ≤ k < d`, the $d$-torsion point `k * (m / d)` is nonzero in
`ZMod m`. -/
theorem kubertLang_ico_mul_ne_zero {m d k : ℕ} [NeZero m] (hd : d ∣ m) (hd0 : 0 < d)
    (hk : k ∈ Finset.Ico 1 d) : ((k * (m / d) : ℕ) : ZMod m) ≠ 0 := by
  have hk' := Finset.mem_Ico.mp hk
  have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hd) hd0
  have hlt : k * (m / d) < m :=
    (Nat.mul_lt_mul_of_pos_right hk'.2 hmd_pos).trans_eq (Nat.mul_div_cancel' hd)
  intro h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  have := Nat.mul_pos hk'.1 hmd_pos; omega

/-- Punctured finite-level ordinary distribution predicate on `{a : ZMod m // a ≠ 0}`: for every
positive divisor `d ∣ m` and `b : ZMod m` with `d * b ≠ 0`,
`∑ k ∈ Finset.range d, f ⟨b + k * (m / d), _⟩ = f ⟨d * b, _⟩`. -/
@[expose] def kubertLangIsPuncturedLevelDistrib {A : Type*} [AddCommMonoid A] (m : ℕ)
    (f : {a : ZMod m // a ≠ 0} → A) : Prop :=
  ∀ (d : ℕ) (hd : d ∣ m) (_ : 0 < d) (b : ZMod m) (hb : (d : ZMod m) * b ≠ 0),
    ∑ k ∈ Finset.range d,
      f ⟨b + ((k * (m / d) : ℕ) : ZMod m), kubertLang_fiber_ne_zero hd hb k⟩ =
      f ⟨(d : ZMod m) * b, hb⟩

end Distributions

/-! ### 2. Universal Ordinary Distribution $U_m$, Punctured $U_m^\circ$, and Reduced Set $Z_m$ -/

section UniversalModuleAndSpan

/-- Relation submodule $\mathcal{R}_m \subseteq (\mathrm{ZMod}\ m \to_0 \mathbb{Z})$ generated by
all level-$m$ ordinary distribution relations $[d b] - \sum_{k=0}^{d-1} [b + k (m / d)]$. -/
def kubertLangRelSubmodule (m : ℕ) : Submodule ℤ (ZMod m →₀ ℤ) :=
  Submodule.span ℤ
    { x | ∃ (d : ℕ) (_ : d ∣ m) (_ : 0 < d) (b : ZMod m),
      x = Finsupp.single ((d : ZMod m) * b) 1 -
        ∑ k ∈ Finset.range d, Finsupp.single (b + ((k * (m / d) : ℕ) : ZMod m)) 1 }

/-- The universal ordinary distribution module $U_m = \mathbb{Z}[\mathbb{Z}/m\mathbb{Z}] /
\mathcal{R}_m$ at level $m$. -/
abbrev kubertLangUniversalModule (m : ℕ) : Type :=
  (ZMod m →₀ ℤ) ⧸ kubertLangRelSubmodule m

/-- Canonical generator $[a] \in U_m$ attached to $a \in \mathbb{Z}/m\mathbb{Z}$. -/
def kubertLangUniversalGen (m : ℕ) (a : ZMod m) : kubertLangUniversalModule m :=
  Submodule.Quotient.mk (Finsupp.single a 1)

/-- The canonical generator map $a \mapsto [a]$ is a level-$m$ ordinary distribution. -/
theorem kubertLang_universalGen_isLevelDistrib (m : ℕ) :
    kubertLangIsLevelDistrib m (kubertLangUniversalGen m) := by
  intro d hd hd0 b
  have hq : Submodule.Quotient.mk (p := kubertLangRelSubmodule m)
      (Finsupp.single ((d : ZMod m) * b) 1 -
        ∑ k ∈ Finset.range d, Finsupp.single (b + ((k * (m / d) : ℕ) : ZMod m)) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨d, hd, hd0, b, rfl⟩)
  rw [Submodule.Quotient.mk_sub, sub_eq_zero] at hq
  change (Submodule.mkQ (kubertLangRelSubmodule m)) _ =
    (Submodule.mkQ (kubertLangRelSubmodule m)) _ at hq
  rw [map_sum] at hq
  exact hq.symm

private lemma kubertLang_addMonoidHom_ext {m : ℕ} {A : Type*} [AddCommGroup A]
    {φ ψ : kubertLangUniversalModule m →+ A}
    (h : ∀ a, φ (kubertLangUniversalGen m a) = ψ (kubertLangUniversalGen m a)) :
    φ = ψ := by
  ext x
  refine Submodule.Quotient.induction_on _ x fun v ↦ ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw =>
    change φ (Submodule.Quotient.mk u + Submodule.Quotient.mk w) =
      ψ (Submodule.Quotient.mk u + Submodule.Quotient.mk w)
    rw [map_add, map_add, hu, hw]
  | single a c =>
    have hsmul : Submodule.Quotient.mk (p := kubertLangRelSubmodule m) (Finsupp.single a c) =
        c • kubertLangUniversalGen m a := by
      rw [kubertLangUniversalGen, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    rw [hsmul, map_zsmul, map_zsmul, h a]

/-- **Universal property of $U_m$**: additive homomorphisms $U_m \to^+ A$ are in canonical
bijection with level-$m$ ordinary distributions $f : \mathbb{Z}/m\mathbb{Z} \to A$. -/
def kubertLangUniversalLiftEquiv (m : ℕ) {A : Type*} [AddCommGroup A] :
    (kubertLangUniversalModule m →+ A) ≃
      { f : ZMod m → A // kubertLangIsLevelDistrib m f } where
  toFun φ := ⟨fun a ↦ φ (kubertLangUniversalGen m a), fun d hd hd0 b ↦ by
    rw [← map_sum, kubertLang_universalGen_isLevelDistrib m d hd hd0 b]⟩
  invFun f :=
    (Submodule.liftQ (kubertLangRelSubmodule m) (Finsupp.linearCombination ℤ f.1) (by
      rw [kubertLangRelSubmodule, Submodule.span_le]
      rintro x ⟨d, hd, hd0, b, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sum]
      simp only [Finsupp.linearCombination_single, one_smul]
      rw [sub_eq_zero, f.2 d hd hd0 b])).toAddMonoidHom
  left_inv φ := kubertLang_addMonoidHom_ext fun a ↦ by
    change (Finsupp.linearCombination ℤ (fun x ↦ φ (kubertLangUniversalGen m x)))
      (Finsupp.single a 1) = φ (kubertLangUniversalGen m a)
    simp only [Finsupp.linearCombination_single, one_smul]
  right_inv f := Subtype.ext <| funext fun a ↦ by
    change (Finsupp.linearCombination ℤ f.1) (Finsupp.single a 1) = f.1 a
    simp only [Finsupp.linearCombination_single, one_smul]

/-- Evaluation of the universal lift on generators: `lift(f)([a]) = f(a)`. -/
@[simp]
theorem kubertLang_universalLift_gen {m : ℕ} {A : Type*} [AddCommGroup A]
    (f : { f : ZMod m → A // kubertLangIsLevelDistrib m f }) (a : ZMod m) :
    (kubertLangUniversalLiftEquiv m).symm f (kubertLangUniversalGen m a) = f.1 a := by
  change (Finsupp.linearCombination ℤ f.1) (Finsupp.single a 1) = f.1 a
  simp only [Finsupp.linearCombination_single, one_smul]

/-- The punctured universal ordinary distribution $U_m^\circ = U_m / \mathbb{Z}[0]$. -/
abbrev kubertLangPuncturedUniversalModule (m : ℕ) : Type :=
  kubertLangUniversalModule m ⧸ Submodule.span ℤ {kubertLangUniversalGen m 0}

/-- Canonical generator $[a]^\circ \in U_m^\circ$ for $a \in \mathbb{Z}/m\mathbb{Z} \setminus
\{0\}$. -/
def kubertLangPuncturedUniversalGen (m : ℕ) (a : {x : ZMod m // x ≠ 0}) :
    kubertLangPuncturedUniversalModule m :=
  Submodule.Quotient.mk (kubertLangUniversalGen m a.1)

/-- **Universal property of the punctured module $U_m^\circ$**: every punctured level-$m$ ordinary
distribution $f : (\mathbb{Z}/m\mathbb{Z}) \setminus \{0\} \to A$ satisfying zero-fiber
cancellation $\sum_{k \in [1, d)} f(k \cdot (m / d)) = 0$ for every $d \mid m$ ($d > 0$) descends
canonically to a homomorphism $U_m^\circ \to^+ A$ with $\Phi([a]^\circ) = f(a)$. -/
def kubertLangPuncturedLift {m : ℕ} [NeZero m] {A : Type*} [AddCommGroup A]
    (f : {a : ZMod m // a ≠ 0} → A) (hf : kubertLangIsPuncturedLevelDistrib m f)
    (hf0 : ∀ (d : ℕ) (hd : d ∣ m) (hd0 : 0 < d),
      ∑ k ∈ (Finset.Ico 1 d).attach,
        f ⟨((k.1 * (m / d) : ℕ) : ZMod m), kubertLang_ico_mul_ne_zero hd hd0 k.2⟩ = 0) :
    kubertLangPuncturedUniversalModule m →+ A := by
  let fExt : ZMod m → A := fun a ↦ if ha : a = 0 then 0 else f ⟨a, ha⟩
  have hfExt : kubertLangIsLevelDistrib m fExt := by
    intro d hd hd0 b
    by_cases hdb : (d : ZMod m) * b = 0
    · rw [show fExt ((d : ZMod m) * b) = 0 by simp [fExt, hdb]]
      have hm_eq := Nat.mul_div_cancel' hd
      have hq_dvd : m / d ∣ b.val := Nat.dvd_of_mul_dvd_mul_left hd0 (by
        rw [hm_eq, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]; exact hdb)
      set q := b.val / (m / d)
      have hb_eq : b = ((q * (m / d) : ℕ) : ZMod m) := by
        rw [← ZMod.natCast_zmod_val b, ← Nat.mul_div_cancel' hq_dvd, mul_comm]
      have hq_comp : q + (d - q % d) = d * (q / d + 1) := by
        have h1 := Nat.div_add_mod q d; have h2 := Nat.mod_lt q hd0
        calc q + (d - q % d) = d * (q / d) + (q % d + (d - q % d)) := by omega
          _ = d * (q / d) + d := by rw [Nat.add_sub_of_le h2.le]
          _ = d * (q / d + 1) := by ring
      have hshift : ∑ k ∈ Finset.range d, fExt (b + ((k * (m / d) : ℕ) : ZMod m)) =
          ∑ k ∈ Finset.range d, fExt ((k * (m / d) : ℕ) : ZMod m) :=
        Finset.sum_nbij' (fun k ↦ (q + k) % d) (fun k ↦ (k + (d - q % d)) % d)
          (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd0))
          (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd0))
          (fun k hk ↦ by
            rw [Nat.mod_add_mod, show q + k + (d - q % d) = d * (q / d + 1) + k by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)])
          (fun k hk ↦ by
            rw [Nat.add_mod_mod, show q + (k + (d - q % d)) = d * (q / d + 1) + k by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)])
          (fun k _ ↦ by
            congr 1; rw [hb_eq, ← Nat.cast_add, ← add_mul]
            conv_lhs => rw [← Nat.mod_add_div (q + k) d, add_mul, mul_right_comm, hm_eq]
            simp [Nat.cast_add, Nat.cast_mul])
      rw [hshift, show Finset.range d = insert 0 (Finset.Ico 1 d) by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), zero_mul, Nat.cast_zero, show fExt 0 = 0 by simp [fExt],
        zero_add, ← Finset.sum_attach (Finset.Ico 1 d)]
      have hcongr : ∑ k ∈ (Finset.Ico 1 d).attach, fExt ((k.1 * (m / d) : ℕ) : ZMod m) =
          ∑ k ∈ (Finset.Ico 1 d).attach,
            f ⟨((k.1 * (m / d) : ℕ) : ZMod m), kubertLang_ico_mul_ne_zero hd hd0 k.2⟩ :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [fExt]; split_ifs with h0
          · exact absurd h0 (kubertLang_ico_mul_ne_zero hd hd0 k.2)
          · rfl
      rw [hcongr]; exact hf0 d hd hd0
    · have hcongr : ∑ k ∈ Finset.range d, fExt (b + ((k * (m / d) : ℕ) : ZMod m)) =
          ∑ k ∈ Finset.range d,
            f ⟨b + ((k * (m / d) : ℕ) : ZMod m), kubertLang_fiber_ne_zero hd hdb k⟩ :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [fExt]; split_ifs with h0
          · exact absurd h0 (kubertLang_fiber_ne_zero hd hdb k)
          · rfl
      rw [hcongr, hf d hd hd0 b hdb]
      dsimp only [fExt]; simp [hdb]
  refine (Submodule.liftQ (Submodule.span ℤ {kubertLangUniversalGen m 0})
    ((kubertLangUniversalLiftEquiv m).symm ⟨fExt, hfExt⟩).toIntLinearMap ?_).toAddMonoidHom
  rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
  change (kubertLangUniversalLiftEquiv m).symm ⟨fExt, hfExt⟩ (kubertLangUniversalGen m 0) = 0
  rw [kubertLang_universalLift_gen]; simp [fExt]

/-- Evaluation of `kubertLangPuncturedLift` on generators $[a]^\circ \in U_m^\circ$. -/
@[simp]
theorem kubertLang_puncturedLift_gen {m : ℕ} [NeZero m] {A : Type*} [AddCommGroup A]
    (f : {a : ZMod m // a ≠ 0} → A) (hf : kubertLangIsPuncturedLevelDistrib m f) (hf0)
    (a : {x : ZMod m // x ≠ 0}) :
    kubertLangPuncturedLift f hf hf0 (kubertLangPuncturedUniversalGen m a) = f a := by
  change (kubertLangUniversalLiftEquiv m).symm _ (kubertLangUniversalGen m a.1) = f a
  rw [kubertLang_universalLift_gen]; simp [a.2]

/-- The **Kubert reduced basis set** $Z_m \subseteq \mathbb{Z}/m\mathbb{Z}$: elements $x$ whose
$p$-primary component satisfies $(x \bmod p^{e_p}).\mathrm{val} < (p - 1) p^{e_p - 1}$ for every
prime $p \mid m$ ($e_p = v_p(m)$). -/
def kubertLangReducedSet (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter fun x : ZMod m ↦
    ∀ p ∈ m.primeFactors,
      (ZMod.castHom (Nat.ordProj_dvd m p) (ZMod (p ^ m.factorization p)) x).val <
        (p - 1) * p ^ (m.factorization p - 1)

/-- Zero always belongs to the Kubert reduced basis set $Z_m$ for every $m \ge 1$. -/
theorem kubertLang_zero_mem_reducedSet (m : ℕ) [NeZero m] :
    (0 : ZMod m) ∈ kubertLangReducedSet m := by
  rw [kubertLangReducedSet, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun p hp ↦ ?_⟩
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [map_zero, ZMod.val_zero]
  exact Nat.mul_pos (Nat.sub_pos_of_lt hprime.one_lt) (pow_pos hprime.pos _)

private def kubertLang_crtPrimeFactor {m p : ℕ} [NeZero m] (hp : p.Prime) :
    ZMod m ≃+* ZMod (p ^ m.factorization p) × ZMod (m / p ^ m.factorization p) :=
  (ZMod.ringEquivCongr (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm).trans
    (ZMod.chineseRemainder
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (NeZero.ne m))).pow_left _))

private lemma kubertLang_crtPrimeFactor_fst {m p : ℕ} [NeZero m] (hp : p.Prime) (x : ZMod m) :
    (kubertLang_crtPrimeFactor hp x).1 =
      ZMod.castHom (Nat.ordProj_dvd m p) (ZMod (p ^ m.factorization p)) x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  exact map_natCast (RingHom.fst (ZMod (p ^ m.factorization p)) (ZMod (m / p ^ m.factorization p)))
    x.val

private lemma kubertLang_crtPrimeFactor_snd {m p : ℕ} [NeZero m] (hp : p.Prime) (x : ZMod m) :
    (kubertLang_crtPrimeFactor hp x).2 =
      ZMod.castHom (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p))
        (ZMod (m / p ^ m.factorization p)) x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  exact map_natCast (RingHom.snd (ZMod (p ^ m.factorization p)) (ZMod (m / p ^ m.factorization p)))
    x.val

private lemma kubertLang_card_reducedSet_aux :
    ∀ m : ℕ, [NeZero m] → (kubertLangReducedSet m).card = m.totient := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; rw [kubertLangReducedSet, Nat.totient_one]
      simp only [Nat.primeFactors_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Finset.filter_true, Finset.card_univ, ZMod.card]
    · have hp : m.minFac.Prime := Nat.minFac_prime hm1
      set p := m.minFac; set e := m.factorization p; set m' := m / p ^ e
      have he_pos : 0 < e :=
        Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne m) (Nat.minFac_dvd m)
      have hm_eq : p ^ e * m' = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hm'_ne0 : m' ≠ 0 := fun h0 ↦ NeZero.ne m (by rw [← hm_eq, h0, mul_zero])
      have _ : NeZero m' := ⟨hm'_ne0⟩; have _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      have hp_ndvd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (NeZero.ne m)
      have hcop : (p ^ e).Coprime m' := (hp.coprime_iff_not_dvd.mpr hp_ndvd).pow_left e
      have hm'_lt : m' < m := by
        have h1 := one_lt_pow₀ hp.one_lt he_pos.ne'
        have h2 := Nat.pos_of_ne_zero hm'_ne0; nlinarith [hm_eq]
      let eCRT := kubertLang_crtPrimeFactor (m := m) hp
      let S₁ : Finset (ZMod (p ^ e)) :=
        Finset.univ.filter fun y : ZMod (p ^ e) ↦ y.val < (p - 1) * p ^ (e - 1)
      have hS₁_card : S₁.card = (p - 1) * p ^ (e - 1) := by
        have hbound : (p - 1) * p ^ (e - 1) ≤ p ^ e :=
          (Nat.mul_le_mul_right _ (Nat.sub_le p 1)).trans_eq
            (by rw [← pow_succ', Nat.sub_add_cancel he_pos])
        rw [← Finset.card_range ((p - 1) * p ^ (e - 1))]
        refine Finset.card_nbij' (fun y ↦ y.val) (fun k ↦ (k : ZMod (p ^ e)))
          (fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
          (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hk).trans_le hbound)]
            exact Finset.mem_range.mp hk⟩)
          (fun y _ ↦ ZMod.natCast_zmod_val y)
          (fun k hk ↦ ZMod.val_natCast_of_lt ((Finset.mem_range.mp hk).trans_le hbound))
      have hpf_pow : (p ^ e).primeFactors = {p} := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_singleton]
        exact ⟨fun ⟨hq, hd, _⟩ ↦
            (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd),
          fun h ↦ by
            subst h; exact ⟨hp, dvd_pow_self p he_pos.ne', pow_ne_zero e hp.ne_zero⟩⟩
      have hpf_eq : m.primeFactors = insert p m'.primeFactors := by
        rw [← hm_eq, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm'_ne0,
          hpf_pow, Finset.singleton_union]
      have hfac_q : ∀ q ∈ m'.primeFactors, m.factorization q = m'.factorization q :=
        fun q hq ↦ by
        have hqp : q ≠ p := fun h ↦ hp_ndvd (h ▸ Nat.dvd_of_mem_primeFactors hq)
        rw [← hm_eq, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm'_ne0,
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      have hmem_iff : ∀ x : ZMod m, x ∈ kubertLangReducedSet m ↔
          eCRT x ∈ S₁ ×ˢ kubertLangReducedSet m' := fun x ↦ by
        rw [kubertLangReducedSet, Finset.mem_filter, Finset.mem_product, Finset.mem_filter,
          kubertLangReducedSet, Finset.mem_filter]
        have hval_q : ∀ q ∈ m'.primeFactors,
            (ZMod.castHom (Nat.ordProj_dvd m' q) (ZMod (q ^ m'.factorization q)) (eCRT x).2).val =
              (ZMod.castHom (Nat.ordProj_dvd m q) (ZMod (q ^ m.factorization q)) x).val := by
          intro q hq
          rw [kubertLang_crtPrimeFactor_snd hp x, ← ZMod.natCast_zmod_val x, map_natCast,
            map_natCast, map_natCast, ZMod.val_natCast, ZMod.val_natCast, hfac_q q hq]
        refine ⟨fun ⟨_, hall⟩ ↦
            ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, fun q hq ↦ ?_⟩⟩,
          fun ⟨⟨_, hlt1⟩, ⟨_, hall2⟩⟩ ↦ ⟨Finset.mem_univ _, fun q hq ↦ ?_⟩⟩
        · rw [kubertLang_crtPrimeFactor_fst]; exact hall p (hpf_eq ▸ Finset.mem_insert_self p _)
        · rw [hval_q q hq, ← hfac_q q hq]; exact hall q (hpf_eq ▸ Finset.mem_insert_of_mem hq)
        · rcases Finset.mem_insert.mp (hpf_eq ▸ hq) with rfl | hq'
          · rwa [← kubertLang_crtPrimeFactor_fst hp x]
          · rw [← hval_q q hq', hfac_q q hq']; exact hall2 q hq'
      have hcard_eq : (kubertLangReducedSet m).card = (S₁ ×ˢ kubertLangReducedSet m').card :=
        Finset.card_nbij' (fun x ↦ eCRT x) (fun y ↦ eCRT.symm y)
          (fun x hx ↦ (hmem_iff x).mp hx)
          (fun y hy ↦ (hmem_iff (eCRT.symm y)).mpr (by simpa using hy))
          (fun x _ ↦ eCRT.symm_apply_apply x) (fun y _ ↦ eCRT.apply_symm_apply y)
      rw [hcard_eq, Finset.card_product, hS₁_card, ih m' hm'_lt, ← hm_eq,
        Nat.totient_mul hcop, Nat.totient_prime_pow hp he_pos, mul_comm (p ^ (e - 1))]

/-- The Kubert reduced set $Z_m \subseteq \mathbb{Z}/m\mathbb{Z}$ has exact cardinality
$\varphi(m)$. -/
theorem kubertLang_card_reducedSet (m : ℕ) [NeZero m] :
    (kubertLangReducedSet m).card = m.totient :=
  kubertLang_card_reducedSet_aux m

private lemma kubertLang_addOrderOf_mul_coprime {m : ℕ} {a : ℕ}
    (ha : a.Coprime m) (x : ZMod m) : addOrderOf ((a : ZMod m) * x) = addOrderOf x := by
  have hunit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr ha
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero (by
      rw [nsmul_eq_mul, mul_left_comm,
        show (addOrderOf x : ZMod m) * x = 0 by rw [← nsmul_eq_mul, addOrderOf_nsmul_eq_zero],
        mul_zero]))
    (addOrderOf_dvd_of_nsmul_eq_zero (hunit.mul_right_eq_zero.mp (by
      rw [nsmul_eq_mul, ← mul_left_comm, ← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero _)))

private lemma kubertLang_addOrderOf_crtPrimeFactor {m p : ℕ} [NeZero m] (hp : p.Prime)
    (x : ZMod m) :
    addOrderOf x = addOrderOf (kubertLang_crtPrimeFactor hp x).1 *
      addOrderOf (kubertLang_crtPrimeFactor hp x).2 := by
  have hm_eq := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have _ : NeZero (p ^ m.factorization p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have _ : NeZero (m / p ^ m.factorization p) :=
    ⟨fun h0 ↦ NeZero.ne m (by rw [← hm_eq, h0, mul_zero])⟩
  have hcop : (p ^ m.factorization p).Coprime (m / p ^ m.factorization p) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (NeZero.ne m))).pow_left _
  rw [(AddEquiv.addOrderOf_eq (kubertLang_crtPrimeFactor hp).toAddEquiv x).symm, Prod.addOrderOf]
  exact ((hcop.coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero (by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]))).coprime_dvd_right
    (addOrderOf_dvd_of_nsmul_eq_zero (by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]))).lcm_eq_mul

private lemma kubertLang_addOrderOf_primePow {p e : ℕ} (hp : p.Prime) (y : ZMod (p ^ e)) :
    addOrderOf y = if y = 0 then 1 else p ^ (e - y.val.factorization p) := by
  have _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  split_ifs with hy
  · subst hy; exact addOrderOf_zero
  · have hy_ne : y.val ≠ 0 :=
      fun h ↦ hy (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_zero])
    have hv_lt : y.val.factorization p < e := by
      by_contra hge
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hy_ne)
        ((pow_dvd_pow p (not_lt.mp hge)).trans (Nat.ordProj_dvd y.val p))) (not_le.mpr y.val_lt)
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [ZMod.addOrderOf_coe y.val (pow_ne_zero e hp.ne_zero), Nat.gcd_comm]
    have hgcd : y.val.gcd (p ^ e) = p ^ y.val.factorization p := by
      refine Nat.dvd_antisymm ?_
        (Nat.dvd_gcd (Nat.ordProj_dvd y.val p) (pow_dvd_pow p hv_lt.le))
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right y.val (p ^ e))
      rw [hk]
      exact pow_dvd_pow p
        ((hp.pow_dvd_iff_le_factorization hy_ne).mp (hk ▸ Nat.gcd_dvd_left y.val (p ^ e)))
    rw [hgcd, Nat.pow_div hv_lt.le hp.pos]

private lemma kubertLang_factorization_topDigit {p e r k : ℕ} (hp : p.Prime)
    (hr_lt : r < p ^ (e - 1)) (hk : k < p) :
    (r = 0 → k ≠ 0 → (r + k * p ^ (e - 1)).factorization p = e - 1) ∧
    (0 < r → (r + k * p ^ (e - 1)).factorization p = r.factorization p) := by
  refine ⟨fun hr0 hk0 ↦ ?_, fun hr_pos ↦ ?_⟩
  · rw [hr0, zero_add, Nat.factorization_mul hk0 (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk),
      zero_add]
  · have hv_lt : r.factorization p < e - 1 := by
      by_contra hge
      exact absurd (Nat.le_of_dvd hr_pos
        ((pow_dvd_pow p (not_lt.mp hge)).trans (Nat.ordProj_dvd r p))) (not_le.mpr hr_lt)
    have hsum_ne : r + k * p ^ (e - 1) ≠ 0 := by omega
    refine le_antisymm (by
      by_contra hgt
      have hd := (Nat.dvd_add_left (dvd_mul_of_dvd_right (pow_dvd_pow p hv_lt) k)).mp
        ((pow_dvd_pow p (not_le.mp hgt)).trans (Nat.ordProj_dvd (r + k * p ^ (e - 1)) p))
      have := (hp.pow_dvd_iff_le_factorization hr_pos.ne').mp hd; omega)
      ((hp.pow_dvd_iff_le_factorization hsum_ne).mp
        (dvd_add (Nat.ordProj_dvd r p) (dvd_mul_of_dvd_right (pow_dvd_pow p hv_lt.le) k)))

private lemma kubertLang_sum_range_mul_coprime_step {A : Type*} [AddCommMonoid A]
    {m p m' : ℕ} [NeZero p] (hcop : m'.Coprime p) (b h_p : ZMod m)
    (hp_ord : (p : ZMod m) * h_p = 0) (f : ZMod m → A) :
    ∑ k ∈ Finset.range p, f (b + ((k : ℕ) : ZMod m) * ((m' : ZMod m) * h_p)) =
      ∑ k ∈ Finset.range p, f (b + ((k : ℕ) : ZMod m) * h_p) := by
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime m' hcop
  have hmod_step : ∀ n : ℕ, ((n % p : ℕ) : ZMod m) * h_p = ((n : ℕ) : ZMod m) * h_p :=
    fun n ↦ by
    conv_rhs => rw [← Nat.mod_add_div n p, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc,
      mul_comm ((n / p : ℕ) : ZMod m) h_p, ← mul_assoc, hp_ord, zero_mul, add_zero]
  refine Finset.sum_nbij' (fun k ↦ ((k : ZMod p) * (u : ZMod p)).val)
    (fun k ↦ ((k : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)).val)
    (fun _ _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
    (fun _ _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
    (fun k hk ↦ by
      rw [ZMod.natCast_zmod_val, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        mul_one, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)])
    (fun k hk ↦ by
      rw [ZMod.natCast_zmod_val, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        mul_one, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)])
    (fun k _ ↦ by
      congr 2
      rw [show ((k : ZMod p) * (u : ZMod p)).val = (k * m') % p by
        rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ZMod.val_natCast],
        hmod_step (k * m'), Nat.cast_mul, mul_assoc])

/-- **Spanning half of the Sinnott–Kubert–Lang Theorem**: the Kubert reduced set $Z_m$ spans the
universal ordinary distribution module $U_m$ over $\mathbb{Z}$ for every $m \ge 1$. -/
theorem kubertLang_span_reducedSet_eq_top (m : ℕ) [NeZero m] :
    Submodule.span ℤ (kubertLangUniversalGen m '' (kubertLangReducedSet m : Set (ZMod m))) = ⊤
    := by
  classical
  rw [eq_top_iff]; intro u _
  refine Submodule.Quotient.induction_on _ u fun v ↦ ?_
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add w₁ w₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | single x c =>
    rw [show Submodule.Quotient.mk (p := kubertLangRelSubmodule m) (Finsupp.single x c) =
      c • kubertLangUniversalGen m x by
        rw [kubertLangUniversalGen, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
          smul_eq_mul, mul_one]]
    refine Submodule.smul_mem _ c ?_
    let bad : ZMod m → ℕ := fun y ↦ (m.primeFactors.filter fun p ↦
      ¬ ((ZMod.castHom (Nat.ordProj_dvd m p) (ZMod (p ^ m.factorization p)) y).val <
        (p - 1) * p ^ (m.factorization p - 1))).card
    let measure : ZMod m → ℕ := fun y ↦ addOrderOf y * (m.primeFactors.card + 1) + bad y
    have hbad_le : ∀ y : ZMod m, bad y ≤ m.primeFactors.card :=
      fun _ ↦ Finset.card_filter_le _ _
    have hkey : ∀ N : ℕ, ∀ y : ZMod m, measure y = N → kubertLangUniversalGen m y ∈
        Submodule.span ℤ
          (kubertLangUniversalGen m '' (kubertLangReducedSet m : Set (ZMod m))) := fun N ↦ by
      induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro y hmy
        by_cases hbad : bad y = 0
        · apply Submodule.subset_span
          refine ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun p hp ↦ ?_⟩), rfl⟩
          by_contra hnot
          have hpos : 0 < bad y :=
            Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hnot⟩⟩
          omega
        · obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad)
          obtain ⟨hp_pf, hp_notlt⟩ := Finset.mem_filter.mp hp_mem
          have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
          have _ : NeZero p := ⟨hp.ne_zero⟩
          set e := m.factorization p; set m' := m / p ^ e
          have he_pos : 0 < e :=
            Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne m) (Nat.dvd_of_mem_primeFactors hp_pf)
          have hm_eq : p ^ e * m' = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
          have hm'_ne0 : m' ≠ 0 := fun h0 ↦ NeZero.ne m (by rw [← hm_eq, h0, mul_zero])
          have _ : NeZero m' := ⟨hm'_ne0⟩
          have _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
          have hcop_pm' : p.Coprime m' :=
            hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (NeZero.ne m))
          let eCRT := kubertLang_crtPrimeFactor (m := m) hp
          set y₁ := (eCRT y).1; set y₂ := (eCRT y).2
          have hy₁_ge : (p - 1) * p ^ (e - 1) ≤ y₁.val := by
            rw [← kubertLang_crtPrimeFactor_fst hp y] at hp_notlt; exact not_lt.mp hp_notlt
          have hpe_split : p ^ e = p * p ^ (e - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel he_pos]
          have hsum_pe : (p - 1) * p ^ (e - 1) + p ^ (e - 1) = p ^ e := by
            rw [hpe_split, Nat.sub_mul, one_mul,
              Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)]
          set r := y₁.val - (p - 1) * p ^ (e - 1)
          have hy₁_lt : y₁.val < p ^ e := y₁.val_lt
          have hr_lt : r < p ^ (e - 1) := by omega
          have hy₁_eq : y₁.val = r + (p - 1) * p ^ (e - 1) := by omega
          have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ by
            have hv0 : y₁.val = 0 := by rw [h0, ZMod.val_zero]
            have := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos (e - 1)); omega
          let b : ZMod m := eCRT.symm ((r : ZMod (p ^ e)), y₂)
          let h_p : ZMod m := eCRT.symm (((p ^ (e - 1) : ℕ) : ZMod (p ^ e)), 0)
          have hfst_nat : ∀ n : ℕ, ((n : ZMod (p ^ e) × ZMod m')).1 = (n : ZMod (p ^ e)) :=
            fun n ↦ map_natCast (RingHom.fst (ZMod (p ^ e)) (ZMod m')) n
          have hsnd_nat : ∀ n : ℕ, ((n : ZMod (p ^ e) × ZMod m')).2 = (n : ZMod m') :=
            fun n ↦ map_natCast (RingHom.snd (ZMod (p ^ e)) (ZMod m')) n
          have h_p_ord : (p : ZMod m) * h_p = 0 := eCRT.injective (by
            rw [map_mul, map_natCast, map_zero, eCRT.apply_symm_apply]; ext
            · rw [Prod.fst_mul, Prod.fst_zero, hfst_nat p, ← Nat.cast_mul, ← hpe_split,
                ZMod.natCast_self]
            · simp only [Prod.snd_mul, mul_zero, Prod.snd_zero])
          have hpb_rel : kubertLangUniversalGen m ((p : ZMod m) * b) =
              ∑ k ∈ Finset.range p,
                kubertLangUniversalGen m (b + ((k : ℕ) : ZMod m) * h_p) := by
            have hdiv_p : m / p = m' * p ^ (e - 1) := Nat.eq_of_mul_eq_mul_right hp.pos (by
              rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp_pf), mul_assoc,
                ← pow_succ, Nat.sub_add_cancel he_pos, mul_comm, hm_eq])
            have hstep : ((m / p : ℕ) : ZMod m) = (m' : ZMod m) * h_p := eCRT.injective (by
              rw [hdiv_p, map_mul, map_natCast, map_natCast, eCRT.apply_symm_apply]; ext
              · rw [Prod.fst_mul, Nat.cast_mul, Prod.fst_mul, hfst_nat m', hfst_nat (p ^ (e - 1))]
              · rw [Prod.snd_mul, Nat.cast_mul, Prod.snd_mul, hsnd_nat m', ZMod.natCast_self,
                  zero_mul, mul_zero])
            rw [← kubertLang_universalGen_isLevelDistrib m p
              (Nat.dvd_of_mem_primeFactors hp_pf) hp.pos b]
            have hrew : ∀ k ∈ Finset.range p, b + ((k * (m / p) : ℕ) : ZMod m) =
                b + ((k : ℕ) : ZMod m) * ((m' : ZMod m) * h_p) := fun k _ ↦ by
              rw [Nat.cast_mul, hstep]
            rw [Finset.sum_congr rfl (fun k hk ↦ congrArg _ (hrew k hk))]
            exact kubertLang_sum_range_mul_coprime_step hcop_pm'.symm b h_p h_p_ord _
          have hy_last : b + (((p - 1 : ℕ) : ZMod m) * h_p) = y := eCRT.injective (by
            rw [map_add, map_mul, map_natCast, eCRT.apply_symm_apply, eCRT.apply_symm_apply]; ext
            · rw [Prod.fst_add, Prod.fst_mul, hfst_nat (p - 1), ← Nat.cast_mul, ← Nat.cast_add,
                ← hy₁_eq, ZMod.natCast_zmod_val]
            · simp only [Prod.snd_add, Prod.snd_mul, mul_zero, add_zero]; rfl)
          have hy_eq_sub : kubertLangUniversalGen m y =
              kubertLangUniversalGen m ((p : ZMod m) * b) -
                ∑ k ∈ Finset.range (p - 1),
                  kubertLangUniversalGen m (b + ((k : ℕ) : ZMod m) * h_p) := by
            have hsplit : ∑ k ∈ Finset.range p,
                  kubertLangUniversalGen m (b + ((k : ℕ) : ZMod m) * h_p) =
                (∑ k ∈ Finset.range (p - 1),
                  kubertLangUniversalGen m (b + ((k : ℕ) : ZMod m) * h_p)) +
                  kubertLangUniversalGen m y := by
              conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, Finset.sum_range_succ]
              rw [hy_last]
            rw [hpb_rel, hsplit]; abel
          rw [hy_eq_sub]
          have hv_top := kubertLang_factorization_topDigit (e := e) hp hr_lt
            (Nat.sub_lt hp.pos Nat.one_pos)
          refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun k hk ↦ ?_)
          · have hord_lt : addOrderOf ((p : ZMod m) * b) < addOrderOf y := by
              rw [kubertLang_addOrderOf_crtPrimeFactor (m := m) hp ((p : ZMod m) * b),
                kubertLang_addOrderOf_crtPrimeFactor (m := m) hp y, map_mul, map_natCast,
                Prod.fst_mul, Prod.snd_mul, hfst_nat p, hsnd_nat p, eCRT.apply_symm_apply,
                kubertLang_addOrderOf_mul_coprime hcop_pm' y₂]
              refine Nat.mul_lt_mul_of_pos_right ?_
                (addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite y₂))
              have hpr_lt : p * r < p ^ e := by
                rw [hpe_split]; exact Nat.mul_lt_mul_of_pos_left hr_lt hp.pos
              rw [kubertLang_addOrderOf_primePow hp, kubertLang_addOrderOf_primePow hp]
              rw [show (if (kubertLang_crtPrimeFactor hp y).1 = 0 then 1
                  else p ^ (e - (kubertLang_crtPrimeFactor hp y).1.val.factorization p)) =
                  p ^ (e - y₁.val.factorization p) from
                ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy₁_ne]
              by_cases hr0 : r = 0
              · simp only [hr0, Nat.cast_zero, mul_zero, ↓reduceIte]
                rw [hy₁_eq, hv_top.1 hr0 (Nat.sub_pos_of_lt hp.one_lt).ne',
                  show e - (e - 1) = 1 by omega, pow_one]; exact hp.one_lt
              · have hpr_ne : ((p : ZMod (p ^ e)) * (r : ZMod (p ^ e))) ≠ 0 := fun h0 ↦ by
                  have hv0 : ((p * r : ℕ) : ZMod (p ^ e)).val = 0 := by
                    rw [Nat.cast_mul, h0, ZMod.val_zero]
                  rw [ZMod.val_natCast_of_lt hpr_lt] at hv0
                  exact (mul_eq_zero.mp hv0).elim hp.ne_zero hr0
                simp only [hpr_ne, ↓reduceIte]
                rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hpr_lt,
                  Nat.factorization_mul hp.ne_zero hr0, Finsupp.add_apply, hp.factorization_self,
                  hy₁_eq, hv_top.2 (Nat.pos_of_ne_zero hr0)]
                have hv_lt : r.factorization p < e - 1 := by
                  by_contra hge
                  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0)
                    ((pow_dvd_pow p (not_lt.mp hge)).trans (Nat.ordProj_dvd r p)))
                    (not_le.mpr hr_lt)
                exact Nat.pow_lt_pow_right hp.one_lt
                  (show e - (1 + r.factorization p) < e - r.factorization p by omega)
            have hmeas_lt : measure ((p : ZMod m) * b) < N := by
              rw [← hmy]; dsimp only [measure]; have := hbad_le ((p : ZMod m) * b); nlinarith
            exact ih _ hmeas_lt _ rfl
          · rw [Finset.mem_range] at hk
            set z := b + ((k : ℕ) : ZMod m) * h_p
            have hz_crt : eCRT z = (((r + k * p ^ (e - 1) : ℕ) : ZMod (p ^ e)), y₂) := by
              dsimp only [z]
              rw [map_add, map_mul, map_natCast, eCRT.apply_symm_apply, eCRT.apply_symm_apply]; ext
              · rw [Prod.fst_add, Prod.fst_mul, hfst_nat k, Nat.cast_add, Nat.cast_mul]
              · simp only [Prod.snd_add, Prod.snd_mul, mul_zero, add_zero]
            have hz1_lt : r + k * p ^ (e - 1) < (p - 1) * p ^ (e - 1) := by
              calc r + k * p ^ (e - 1) < p ^ (e - 1) + k * p ^ (e - 1) :=
                    Nat.add_lt_add_right hr_lt _
                _ = (k + 1) * p ^ (e - 1) := by ring
                _ ≤ (p - 1) * p ^ (e - 1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
            have hz1_lt_pe : r + k * p ^ (e - 1) < p ^ e := hz1_lt.trans_le (by omega)
            have hord_le : addOrderOf z ≤ addOrderOf y := by
              rw [kubertLang_addOrderOf_crtPrimeFactor (m := m) hp z,
                kubertLang_addOrderOf_crtPrimeFactor (m := m) hp y, hz_crt]
              refine Nat.mul_le_mul_right _ ?_
              rw [kubertLang_addOrderOf_primePow hp, kubertLang_addOrderOf_primePow hp]
              rw [show (if (kubertLang_crtPrimeFactor hp y).1 = 0 then 1
                  else p ^ (e - (kubertLang_crtPrimeFactor hp y).1.val.factorization p)) =
                  p ^ (e - y₁.val.factorization p) from
                ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy₁_ne]
              by_cases hz10 : ((r + k * p ^ (e - 1) : ℕ) : ZMod (p ^ e)) = 0
              · simp only [hz10, ↓reduceIte]; exact Nat.one_le_pow _ _ hp.pos
              · simp only [hz10, ↓reduceIte]
                rw [ZMod.val_natCast_of_lt hz1_lt_pe]
                have hv_k := kubertLang_factorization_topDigit (e := e) hp hr_lt (by omega : k < p)
                by_cases hr0 : r = 0
                · have hk_ne : k ≠ 0 := fun hk0 ↦ hz10 (by simp [hr0, hk0])
                  rw [hv_k.1 hr0 hk_ne, hy₁_eq, hv_top.1 hr0 (Nat.sub_pos_of_lt hp.one_lt).ne']
                · rw [hv_k.2 (Nat.pos_of_ne_zero hr0), hy₁_eq, hv_top.2 (Nat.pos_of_ne_zero hr0)]
            have hbad_lt : bad z < bad y := by
              refine Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩)
              · rw [Finset.mem_filter] at hq ⊢; refine ⟨hq.1, ?_⟩
                by_cases hqp : q = p
                · subst hqp; exfalso; apply hq.2
                  rw [← kubertLang_crtPrimeFactor_fst hp z, hz_crt,
                    ZMod.val_natCast_of_lt hz1_lt_pe]; exact hz1_lt
                · have hq_prime := Nat.prime_of_mem_primeFactors hq.1
                  have hcop_qp : (q ^ m.factorization q).Coprime (p ^ e) :=
                    (hq_prime.coprime_iff_not_dvd.mpr fun hd ↦
                      hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hd)).pow _ _
                  have hqdvd_m' : q ^ m.factorization q ∣ m' :=
                    hcop_qp.dvd_of_dvd_mul_left
                      (show q ^ m.factorization q ∣ p ^ e * m' by
                        rw [hm_eq]; exact Nat.ordProj_dvd m q)
                  have hcast_eq :
                      ZMod.castHom (Nat.ordProj_dvd m q) (ZMod (q ^ m.factorization q)) z =
                      ZMod.castHom (Nat.ordProj_dvd m q) (ZMod (q ^ m.factorization q)) y := by
                    rw [← ZMod.castHom_comp hqdvd_m' (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p)),
                      RingHom.comp_apply, RingHom.comp_apply,
                      ← kubertLang_crtPrimeFactor_snd hp z,
                      ← kubertLang_crtPrimeFactor_snd hp y, hz_crt]
                  rw [← hcast_eq]; exact hq.2
              · have hp_in := hp_mem
                rw [← heq, Finset.mem_filter] at hp_in
                apply hp_in.2
                rw [← kubertLang_crtPrimeFactor_fst hp z, hz_crt,
                  ZMod.val_natCast_of_lt hz1_lt_pe]; exact hz1_lt
            have hmeas_lt : measure z < N := by
              rw [← hmy]; dsimp only [measure]
              rcases lt_or_eq_of_le hord_le with hlt | heq
              · have := hbad_le z; nlinarith
              · rw [heq]; omega
            exact ih _ hmeas_lt z rfl
    exact hkey (measure x) x rfl

end UniversalModuleAndSpan

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
