module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand

import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Lacunary Prime-Power Series $\Phi_{p,h}$, $\Phi_p$, and Multivariable $H$-Series

This module formalizes the generalized lacunary prime-power formal power series
$\Phi_{p,h}(X) = \sum_{k \ge 0} X^{p^{kh}}$ and $\Phi_p(X) = \sum_{k \ge 0} X^{p^k}$, their
expansion shifts, modular annihilators over $\mathbb{Z}/p\mathbb{Z}$ and
$\mathbb{Z}/p^m\mathbb{Z}$, Frobenius-power formulas, formal derivatives modulo prime powers, and
the multivariable lacunary auxiliary series $H_{b_1,\dots,b_r}(X)$ together with the multinomial
power expansion of $\Phi_p(X)^K$.

## Main declarations

- `PaperLib.PowerSeries.lacunaryPhiPow`, `PaperLib.PowerSeries.lacunaryPhi`: the formal power series
  $\Phi_{p,h}(X) = \sum_{k \ge 0} X^{p^{kh}}$ and $\Phi_p(X) = \sum_{k \ge 0} X^{p^k}$, with
  unfolding, coefficient, ring-map, constant-coefficient, and `PowerSeries.WithPiTopology`
  `HasSum` APIs.
- `PaperLib.PowerSeries.expand_lacunaryPhiPow_eq_sub`,
  `PaperLib.PowerSeries.expand_lacunaryPhi_eq_sub`: the shift identities
  $\Phi_{p,h}(X^{p^h}) = \Phi_{p,h}(X) - X$ and $\Phi_p(X^p) = \Phi_p(X) - X$.
- `PaperLib.PowerSeries.lacunaryPhiPow_pow_sub_add_X_eq_zero`,
  `PaperLib.PowerSeries.lacunaryPhi_pow_sub_add_X_eq_zero`,
  `PaperLib.PowerSeries.lacunaryPhiPow_pow_sub_add_X_pow_eq_zero`,
  `PaperLib.PowerSeries.lacunaryPhi_pow_sub_add_X_pow_eq_zero`: annihilators
  $(\Phi_{p,h}^{p^h} - \Phi_{p,h} + X)^m = 0$ over $\mathbb{Z}/p^m\mathbb{Z}$.
- `PaperLib.PowerSeries.lacunaryPhiPow_pow_pow_eq_sub_sum`,
  `PaperLib.PowerSeries.lacunaryPhi_pow_pow_eq_sub_sum`:
  iterated Frobenius power formulas over $\mathbb{Z}/p\mathbb{Z}$.
- `PaperLib.PowerSeries.derivative_lacunaryPhi_zmod_prime`,
  `PaperLib.PowerSeries.derivative_lacunaryPhi_zmod_pow`,
  `PaperLib.PowerSeries.derivative_lacunaryPhi_zmod_pow_of_one_lt`: formal derivatives of $\Phi_p$
  modulo $p$ and $p^{\beta+1}$.
- `PaperLib.PowerSeries.lacunaryHCount`, `PaperLib.PowerSeries.lacunaryH`: the multivariable
  lacunary series
  $H_{b_1,\dots,b_r}(X) = \sum_{n_1 > \cdots > n_r \ge 0} X^{b_1 p^{n_1} + \cdots + b_r p^{n_r}}$,
  with base cases, expansion characterization, and unbounded-exponent cardinality equivalence.
- `PaperLib.PowerSeries.pnatCompositions`, `PaperLib.List.prod_factorial_mul_multinomial`,
  `PaperLib.PowerSeries.lacunaryPhi_pow_eq_sum_lacunaryH`: finite compositions of positive integers
  and the multinomial expansion $\Phi_p(X)^K = \sum_{b} \binom{K}{b_1,\dots,b_r} H_b(X)$.
- `PaperLib.PowerSeries.lacunaryPhi_two_sq`, `PaperLib.PowerSeries.lacunaryPhi_three_sq`,
  `PaperLib.PowerSeries.lacunaryPhi_one_sq_ne_sum_lacunaryH`: concrete evaluations for $p = 2, 3$
  and $K = 2$, and sharpness witnesses at $p = 1$.
-/

public section

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section PhiDef

attribute [local instance 10] Classical.propDecidable

/-- The generalized lacunary prime-power formal power series
$\Phi_{p,h}(X) = \sum_{k \ge 0} X^{p^{k h}}$ over a semiring `R`. -/
noncomputable def lacunaryPhiPow (p h : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ if ∃ k : ℕ, n = p ^ (k * h) then 1 else 0

/-- Unfolding lemma for `PaperLib.PowerSeries.lacunaryPhiPow`. -/
theorem lacunaryPhiPow_def (p h : ℕ) (R : Type*) [Semiring R] :
    lacunaryPhiPow p h R = mk fun n ↦ if ∃ k : ℕ, n = p ^ (k * h) then 1 else 0 := by
  rfl

/-- Coefficient formula for `PaperLib.PowerSeries.lacunaryPhiPow`. -/
@[simp, grind =]
theorem coeff_lacunaryPhiPow (p h n : ℕ) (R : Type*) [Semiring R] :
    coeff n (lacunaryPhiPow p h R) = if ∃ k : ℕ, n = p ^ (k * h) then 1 else 0 :=
  coeff_mk n _

/-- The lacunary prime-power formal power series $\Phi_p(X) = \sum_{k \ge 0} X^{p^k}$ over a
semiring `R`. -/
noncomputable def lacunaryPhi (p : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ if ∃ k : ℕ, n = p ^ k then 1 else 0

/-- Unfolding lemma for `PaperLib.PowerSeries.lacunaryPhi`. -/
theorem lacunaryPhi_def (p : ℕ) (R : Type*) [Semiring R] :
    lacunaryPhi p R = mk fun n ↦ if ∃ k : ℕ, n = p ^ k then 1 else 0 := by
  rfl

/-- Coefficient formula for `PaperLib.PowerSeries.lacunaryPhi`. -/
@[simp, grind =]
theorem coeff_lacunaryPhi (p n : ℕ) (R : Type*) [Semiring R] :
    coeff n (lacunaryPhi p R) = if ∃ k : ℕ, n = p ^ k then 1 else 0 :=
  coeff_mk n _

end PhiDef

/-- $\Phi_p(X)$ is the specialization $h = 1$ of $\Phi_{p,h}(X)$. -/
theorem lacunaryPhi_eq_lacunaryPhiPow (p : ℕ) (R : Type*) [Semiring R] :
    lacunaryPhi p R = lacunaryPhiPow p 1 R := by
  classical
  ext n
  rw [coeff_lacunaryPhi, coeff_lacunaryPhiPow]
  by_cases h : ∃ k : ℕ, n = p ^ k
  · obtain ⟨k, rfl⟩ := h
    rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left ⟨k, by simp⟩]
  · rw [ite_eq_right h, ite_eq_right]
    simpa using h

section Map

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Changing coefficients via a ring homomorphism preserves
`PaperLib.PowerSeries.lacunaryPhiPow`. -/
@[simp]
theorem map_lacunaryPhiPow (f : R →+* S) (p h : ℕ) :
    map f (lacunaryPhiPow p h R) = lacunaryPhiPow p h S := by
  ext n
  simp [apply_ite f]

/-- Changing coefficients via a ring homomorphism preserves `PaperLib.PowerSeries.lacunaryPhi`. -/
@[simp]
theorem map_lacunaryPhi (f : R →+* S) (p : ℕ) :
    map f (lacunaryPhi p R) = lacunaryPhi p S := by
  ext n
  simp [apply_ite f]

end Map

section Coeffs

/-- When `1 ≤ p`, the constant coefficient of `PaperLib.PowerSeries.lacunaryPhiPow p h R`
vanishes. -/
theorem constantCoeff_lacunaryPhiPow {p : ℕ} (hp : 1 ≤ p) (h : ℕ) (R : Type*) [Semiring R] :
    constantCoeff (lacunaryPhiPow p h R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lacunaryPhiPow, ite_eq_right]
  rintro ⟨k, hk⟩
  exact Nat.ne_of_gt (pow_pos hp (k * h)) hk.symm

/-- When `1 ≤ p`, the constant coefficient of `PaperLib.PowerSeries.lacunaryPhi p R` vanishes. -/
theorem constantCoeff_lacunaryPhi {p : ℕ} (hp : 1 ≤ p) (R : Type*) [Semiring R] :
    constantCoeff (lacunaryPhi p R) = 0 := by
  rw [lacunaryPhi_eq_lacunaryPhiPow]
  exact constantCoeff_lacunaryPhiPow hp 1 R

/-- The linear coefficient of `PaperLib.PowerSeries.lacunaryPhi p R` is `1` for every `p`. -/
theorem coeff_one_lacunaryPhi (p : ℕ) (R : Type*) [Semiring R] :
    coeff 1 (lacunaryPhi p R) = 1 := by
  rw [coeff_lacunaryPhi, ite_eq_left ⟨0, (pow_zero p).symm⟩]

/-- For every `k : ℕ`, the coefficient of $X^{p^{kh}}$ in
`PaperLib.PowerSeries.lacunaryPhiPow p h R` is `1`. -/
theorem coeff_pow_mul_lacunaryPhiPow (p h k : ℕ) (R : Type*) [Semiring R] :
    coeff (p ^ (k * h)) (lacunaryPhiPow p h R) = 1 := by
  rw [coeff_lacunaryPhiPow, ite_eq_left ⟨k, rfl⟩]

/-- For every `k : ℕ`, the coefficient of $X^{p^k}$ in `PaperLib.PowerSeries.lacunaryPhi p R` is
`1`. -/
theorem coeff_pow_lacunaryPhi (p k : ℕ) (R : Type*) [Semiring R] :
    coeff (p ^ k) (lacunaryPhi p R) = 1 := by
  rw [coeff_lacunaryPhi, ite_eq_left ⟨k, rfl⟩]

/-- When `1 < p`, the coefficient of $X^{p^m}$ in `PaperLib.PowerSeries.lacunaryPhiPow p h R` is
`1` if `h ∣ m` and `0` otherwise. -/
theorem coeff_pow_lacunaryPhiPow_eq_ite {p h : ℕ} (hp : 1 < p) (m : ℕ)
    (R : Type*) [Semiring R] [Decidable (h ∣ m)] :
    coeff (p ^ m) (lacunaryPhiPow p h R) = if h ∣ m then 1 else 0 := by
  rw [coeff_lacunaryPhiPow]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    obtain ⟨k, hk⟩ := h1
    exact h2 ⟨k, by rw [mul_comm]; exact Nat.pow_right_injective hp hk⟩
  · exfalso
    obtain ⟨k, rfl⟩ := h2
    exact h1 ⟨k, by rw [mul_comm]⟩
  · rfl

/-- When `1 < p` and `0 < h`, multiplying the degree by $p^h$ preserves the coefficients of
`PaperLib.PowerSeries.lacunaryPhiPow p h R`. -/
theorem coeff_pow_mul_eq_coeff_lacunaryPhiPow {p h : ℕ} (hp : 1 < p) (hh : 0 < h) (n : ℕ)
    (R : Type*) [Semiring R] :
    coeff (p ^ h * n) (lacunaryPhiPow p h R) = coeff n (lacunaryPhiPow p h R) := by
  rw [coeff_lacunaryPhiPow, coeff_lacunaryPhiPow]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    obtain ⟨k, hk⟩ := h1
    rcases k with _ | k
    · have h1lt : 1 < p ^ h := one_lt_pow₀ hp hh.ne'
      have hdvd : p ^ h ∣ 1 := ⟨n, by simpa using hk.symm⟩
      exact absurd (Nat.le_of_dvd one_pos hdvd) h1lt.not_ge
    · apply h2
      refine ⟨k, Nat.mul_left_cancel (pow_pos (zero_lt_one.trans hp) h) ?_⟩
      simpa [Nat.succ_mul, pow_add, mul_comm (p ^ (k * h))] using hk
  · exfalso
    obtain ⟨k, rfl⟩ := h2
    exact h1 ⟨k + 1, by rw [Nat.add_mul, one_mul, pow_add, mul_comm (p ^ (k * h))]⟩
  · rfl

/-- When `1 < p`, multiplying the degree by `p` preserves the coefficients of
`PaperLib.PowerSeries.lacunaryPhi p R`. -/
theorem coeff_mul_eq_coeff_lacunaryPhi {p : ℕ} (hp : 1 < p) (n : ℕ) (R : Type*) [Semiring R] :
    coeff (p * n) (lacunaryPhi p R) = coeff n (lacunaryPhi p R) := by
  simpa [lacunaryPhi_eq_lacunaryPhiPow] using
    coeff_pow_mul_eq_coeff_lacunaryPhiPow hp one_pos n R

end Coeffs

section PiTopology

open scoped WithPiTopology

/-- For `1 < p` and `0 < h`, `PaperLib.PowerSeries.lacunaryPhiPow p h R` is the infinite sum of the
monomials $X^{p^{kh}}$ in `PowerSeries.WithPiTopology`. -/
theorem hasSum_lacunaryPhiPow {p h : ℕ} (hp : 1 < p) (hh : 0 < h) (R : Type*)
    [Semiring R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (p ^ (k * h))) (lacunaryPhiPow p h R) := by
  classical
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp_rw [coeff_X_pow, coeff_lacunaryPhiPow]
  have hinj : Function.Injective (fun k : ℕ ↦ p ^ (k * h)) :=
    (Nat.pow_right_injective hp).comp (mul_left_injective₀ hh.ne')
  by_cases hd : ∃ k : ℕ, d = p ^ (k * h)
  · obtain ⟨k₀, rfl⟩ := hd
    rw [ite_eq_left ⟨k₀, rfl⟩]
    have hfun : (fun k : ℕ ↦ if p ^ (k₀ * h) = p ^ (k * h) then (1 : R) else 0) =
        fun k ↦ if k = k₀ then 1 else 0 := by
      ext k
      simp [hinj.eq_iff, eq_comm]
    rw [hfun]
    exact hasSum_ite_eq k₀ (1 : R)
  · rw [ite_eq_right hd]
    have hzero : (fun k : ℕ ↦ if d = p ^ (k * h) then (1 : R) else 0) = fun _ ↦ 0 := by
      ext k
      exact ite_eq_right fun hdk ↦ hd ⟨k, hdk⟩
    rw [hzero]
    exact hasSum_zero

/-- For `1 < p`, `PaperLib.PowerSeries.lacunaryPhi p R` is the infinite sum of the monomials
$X^{p^k}$ in `PowerSeries.WithPiTopology`. -/
theorem hasSum_lacunaryPhi {p : ℕ} (hp : 1 < p) (R : Type*)
    [Semiring R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (p ^ k)) (lacunaryPhi p R) := by
  simpa [lacunaryPhi_eq_lacunaryPhiPow] using hasSum_lacunaryPhiPow hp one_pos R

end PiTopology

section ModularAndDerivative

/-- For `1 < p` and `0 < h`, expanding `PaperLib.PowerSeries.lacunaryPhiPow p h R` by $p^h$ shifts
the series by `-X`. -/
theorem expand_lacunaryPhiPow_eq_sub {p h : ℕ} (hp : 1 < p) (hh : 0 < h)
    (R : Type*) [CommRing R] :
    expand (p ^ h) (pow_pos (zero_lt_one.trans hp) h).ne' (lacunaryPhiPow p h R) =
      lacunaryPhiPow p h R - X := by
  classical
  ext n
  rw [coeff_expand, map_sub, coeff_X]
  have h1lt : 1 < p ^ h := one_lt_pow₀ hp hh.ne'
  by_cases hn1 : n = 1
  · subst hn1
    have hndvd : ¬ p ^ h ∣ 1 := fun hdvd ↦ h1lt.not_ge (Nat.le_of_dvd one_pos hdvd)
    rw [ite_eq_right hndvd, ite_eq_left rfl, coeff_lacunaryPhiPow, ite_eq_left ⟨0, by simp⟩,
      sub_self]
  · rw [ite_eq_right hn1, sub_zero]
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ (pow_pos (zero_lt_one.trans hp) h)]
      exact (coeff_pow_mul_eq_coeff_lacunaryPhiPow hp hh m R).symm
    · rw [coeff_lacunaryPhiPow, ite_eq_right]
      rintro ⟨k, rfl⟩
      rcases k with _ | k
      · exact hn1 (by simp)
      · exact hdvd ⟨p ^ (k * h), by rw [Nat.succ_mul, pow_add, mul_comm (p ^ h)]⟩

/-- For `1 < p`, expanding `PaperLib.PowerSeries.lacunaryPhi p R` by `p` shifts the series by
`-X`. -/
theorem expand_lacunaryPhi_eq_sub {p : ℕ} (hp : 1 < p) (R : Type*) [CommRing R] :
    expand p (zero_lt_one.trans hp).ne' (lacunaryPhi p R) = lacunaryPhi p R - X := by
  simpa [lacunaryPhi_eq_lacunaryPhiPow] using expand_lacunaryPhiPow_eq_sub hp one_pos R

private lemma expand_iterate_pow_eq_expand_pow {p : ℕ} (hp : p ≠ 0) (j : ℕ) (R : Type*)
    [CommRing R] (f : R⟦X⟧) :
    (expand p hp ^ j) f = expand (p ^ j) (pow_ne_zero j hp) f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgHom.mul_apply, ih]
    simpa [pow_succ'] using (expand_mul p hp (p ^ j) (pow_ne_zero j hp) f).symm

section Prime

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_expand_pow_eq_pow (j : ℕ) (f : (ZMod p)⟦X⟧) :
    expand (p ^ j) (pow_ne_zero j (Fact.out : p.Prime).ne_zero) f = f ^ p ^ j := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have h := FiniteField.PowerSeries.expand_card_pow_apply j f
  simp only [hcard] at h
  rw [← h, expand_iterate_pow_eq_expand_pow]

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for a prime `p` and `0 < h`,
`PaperLib.PowerSeries.lacunaryPhiPow p h` satisfies the Artin--Schreier-type relation
$\Phi_{p,h}^{p^h} - \Phi_{p,h} + X = 0$. -/
theorem lacunaryPhiPow_pow_sub_add_X_eq_zero {h : ℕ} (hh : 0 < h) :
    (lacunaryPhiPow p h (ZMod p)) ^ (p ^ h) - lacunaryPhiPow p h (ZMod p) + X = 0 := by
  rw [← zmod_expand_pow_eq_pow h (lacunaryPhiPow p h (ZMod p)),
    expand_lacunaryPhiPow_eq_sub (Fact.out : p.Prime).one_lt hh (ZMod p)]
  abel

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for a prime `p`, `PaperLib.PowerSeries.lacunaryPhi p` satisfies
$\Phi_p^p - \Phi_p + X = 0$. -/
theorem lacunaryPhi_pow_sub_add_X_eq_zero :
    (lacunaryPhi p (ZMod p)) ^ p - lacunaryPhi p (ZMod p) + X = 0 := by
  simpa [lacunaryPhi_eq_lacunaryPhiPow] using
    lacunaryPhiPow_pow_sub_add_X_eq_zero (p := p) one_pos

/-- Over $\mathbb{Z}/p^m\mathbb{Z}$ for any prime `p`, `0 < h`, and `m : ℕ`,
$(\Phi_{p,h}^{p^h} - \Phi_{p,h} + X)^m = 0$. -/
theorem lacunaryPhiPow_pow_sub_add_X_pow_eq_zero {h : ℕ} (hh : 0 < h) (m : ℕ) :
    ((lacunaryPhiPow p h (ZMod (p ^ m))) ^ (p ^ h) -
      lacunaryPhiPow p h (ZMod (p ^ m)) + X) ^ m = 0 := by
  let f₀ : ℤ⟦X⟧ := (lacunaryPhiPow p h ℤ) ^ (p ^ h) - lacunaryPhiPow p h ℤ + X
  have hf₀_mod : map (Int.castRingHom (ZMod p)) f₀ = 0 := by
    simp only [f₀, map_add, map_sub, map_pow, map_lacunaryPhiPow, map_X]
    exact lacunaryPhiPow_pow_sub_add_X_eq_zero hh
  have hdvd : ∀ n : ℕ, (p : ℤ) ∣ coeff n f₀ := fun n ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [coeff_map] using congrArg (coeff n) hf₀_mod
  let g : ℤ⟦X⟧ := mk fun n ↦ coeff n f₀ / (p : ℤ)
  have hfac : f₀ = ((p : ℕ) : ℤ⟦X⟧) * g := by
    ext n
    rw [coeff_natCast_mul, coeff_mk]
    exact (Int.mul_ediv_cancel' (hdvd n)).symm
  have hpow : f₀ ^ m = ((p ^ m : ℕ) : ℤ⟦X⟧) * g ^ m := by
    rw [hfac, mul_pow, ← Nat.cast_pow]
  have hmod := congrArg (map (Int.castRingHom (ZMod (p ^ m)))) hpow
  simp only [f₀, map_pow, map_add, map_sub, map_mul, map_lacunaryPhiPow, map_X,
    map_natCast] at hmod
  have hzero : ((p ^ m : ℕ) : (ZMod (p ^ m))⟦X⟧) = 0 := by
    rw [← map_natCast C, ZMod.natCast_self, map_zero]
  rw [hmod, hzero, zero_mul]

/-- Over $\mathbb{Z}/p^m\mathbb{Z}$ for any prime `p` and `m : ℕ`,
$(\Phi_p^p - \Phi_p + X)^m = 0$. -/
theorem lacunaryPhi_pow_sub_add_X_pow_eq_zero (m : ℕ) :
    ((lacunaryPhi p (ZMod (p ^ m))) ^ p - lacunaryPhi p (ZMod (p ^ m)) + X) ^ m = 0 := by
  simpa [lacunaryPhi_eq_lacunaryPhiPow] using
    lacunaryPhiPow_pow_sub_add_X_pow_eq_zero (p := p) one_pos m

/-- Iterated Frobenius power formula over $\mathbb{Z}/p\mathbb{Z}$: for `0 < h` and `α : ℕ`,
$\Phi_{p,h}^{p^{\alpha h}} = \Phi_{p,h} - \sum_{k < \alpha} X^{p^{k h}}$. -/
theorem lacunaryPhiPow_pow_pow_eq_sub_sum {h : ℕ} (hh : 0 < h) (α : ℕ) :
    (lacunaryPhiPow p h (ZMod p)) ^ (p ^ (α * h)) =
      lacunaryPhiPow p h (ZMod p) - ∑ k ∈ Finset.range α, X ^ (p ^ (k * h)) := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Nat.succ_mul, pow_add, pow_mul, ih, ← zmod_expand_pow_eq_pow h, map_sub, map_sum]
    simp only [map_pow, expand_X, ← pow_mul]
    rw [expand_lacunaryPhiPow_eq_sub (Fact.out : p.Prime).one_lt hh]
    have hpow_step : ∀ k : ℕ, (X : (ZMod p)⟦X⟧) ^ (p ^ h * p ^ (k * h)) =
        X ^ (p ^ ((k + 1) * h)) := fun k ↦ by
      rw [Nat.succ_mul, pow_add, mul_comm (p ^ (k * h))]
    simp_rw [hpow_step]
    rw [Finset.sum_range_succ', zero_mul, pow_zero, pow_one]
    abel

/-- Iterated Frobenius power formula over $\mathbb{Z}/p\mathbb{Z}$: for `α : ℕ`,
$\Phi_p^{p^\alpha} = \Phi_p - \sum_{k < \alpha} X^{p^k}$. -/
theorem lacunaryPhi_pow_pow_eq_sub_sum (α : ℕ) :
    (lacunaryPhi p (ZMod p)) ^ (p ^ α) =
      lacunaryPhi p (ZMod p) - ∑ k ∈ Finset.range α, X ^ (p ^ k) := by
  simpa [lacunaryPhi_eq_lacunaryPhiPow] using lacunaryPhiPow_pow_pow_eq_sub_sum (p := p) one_pos α

end Prime

/-- For `1 < p`, the formal derivative of `PaperLib.PowerSeries.lacunaryPhi p` modulo
$p^{\beta + 1}$ is the truncated polynomial $\sum_{k \le \beta} p^k X^{p^k - 1}$. -/
theorem derivative_lacunaryPhi_zmod_pow_of_one_lt {p : ℕ} (hp : 1 < p) (β : ℕ) :
    d⁄dX (lacunaryPhi p (ZMod (p ^ (β + 1)))) =
      ∑ k ∈ Finset.range (β + 1), C ((p ^ k : ℕ) : ZMod (p ^ (β + 1))) * X ^ (p ^ k - 1) := by
  classical
  ext n
  rw [coeff_derivative, coeff_lacunaryPhi, map_sum]
  simp_rw [coeff_C_mul, coeff_X_pow]
  have hinj : Function.Injective (fun k : ℕ ↦ p ^ k) := Nat.pow_right_injective hp
  by_cases hn : ∃ k : ℕ, n + 1 = p ^ k
  · obtain ⟨k, hk⟩ := hn
    rw [ite_eq_left ⟨k, hk⟩, one_mul, ← Nat.cast_add_one, hk]
    by_cases hklt : k < β + 1
    · rw [Finset.sum_eq_single k]
      · have _hkpos : 0 < p ^ k := pow_pos (zero_lt_one.trans hp) k
        have hnsub : n = p ^ k - 1 := by omega
        rw [ite_eq_left hnsub, mul_one]
      · intro j _ hjk
        have hjpos : 0 < p ^ j := pow_pos (zero_lt_one.trans hp) j
        have hne : n ≠ p ^ j - 1 := fun hnj ↦
          hjk (hinj (by dsimp only; rw [← hk, hnj, Nat.sub_add_cancel hjpos]))
        rw [ite_eq_right hne, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.2 hklt) hnot
    · have hkge : β + 1 ≤ k := Nat.le_of_not_lt hklt
      have hdvd : p ^ (β + 1) ∣ p ^ k := Nat.pow_dvd_pow p hkge
      rw [(ZMod.natCast_eq_zero_iff (p ^ k) (p ^ (β + 1))).2 hdvd, eq_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjpos : 0 < p ^ j := pow_pos (zero_lt_one.trans hp) j
      have hne : n ≠ p ^ j - 1 := fun hnj ↦ by
        have hkj : p ^ k = p ^ j := by rw [← hk, hnj, Nat.sub_add_cancel hjpos]
        exact hklt ((hinj hkj).symm ▸ Finset.mem_range.1 hj)
      rw [ite_eq_right hne, mul_zero]
  · rw [ite_eq_right hn, zero_mul, eq_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjpos : 0 < p ^ j := pow_pos (zero_lt_one.trans hp) j
    have hne : n ≠ p ^ j - 1 := fun hnj ↦ hn ⟨j, by omega⟩
    rw [ite_eq_right hne, mul_zero]

/-- For a prime `p`, the formal derivative of `PaperLib.PowerSeries.lacunaryPhi p` modulo
$p^{\beta + 1}$ is $\sum_{k \le \beta} p^k X^{p^k - 1}$. -/
theorem derivative_lacunaryPhi_zmod_pow {p : ℕ} [Fact p.Prime] (β : ℕ) :
    d⁄dX (lacunaryPhi p (ZMod (p ^ (β + 1)))) =
      ∑ k ∈ Finset.range (β + 1), C ((p ^ k : ℕ) : ZMod (p ^ (β + 1))) * X ^ (p ^ k - 1) :=
  derivative_lacunaryPhi_zmod_pow_of_one_lt (Fact.out : p.Prime).one_lt β

/-- For a prime `p`, the formal derivative of `PaperLib.PowerSeries.lacunaryPhi p (ZMod p)` is
`1`. -/
theorem derivative_lacunaryPhi_zmod_prime {p : ℕ} [Fact p.Prime] :
    d⁄dX (lacunaryPhi p (ZMod p)) = 1 := by
  classical
  ext n
  rw [coeff_derivative, coeff_lacunaryPhi, coeff_one]
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left ⟨0, (pow_zero p).symm⟩, ite_eq_left rfl]
    simp
  · rw [ite_eq_right hn]
    by_cases h1 : ∃ k : ℕ, n + 1 = p ^ k
    · obtain ⟨k, hk⟩ := h1
      rw [ite_eq_left ⟨k, hk⟩, one_mul]
      rcases k with _ | k
      · rw [pow_zero] at hk
        exact absurd (by omega) hn
      · have hdvd : p ∣ n + 1 := ⟨p ^ k, by rw [hk, pow_succ']⟩
        rw [← Nat.cast_add_one]
        exact (ZMod.natCast_eq_zero_iff (n + 1) p).2 hdvd
    · rw [ite_eq_right h1, zero_mul]

end ModularAndDerivative

section LacunaryH

/-- Number of strictly decreasing exponent tuples `n : Fin b.length → Fin (M + 1)` such that
`∑ i, (b[i] : ℕ) * p ^ (n i : ℕ) = M`. -/
def lacunaryHCount (p M : ℕ) (b : List ℕ+) : ℕ :=
  (Finset.univ.filter fun n : Fin b.length → Fin (M + 1) ↦
    (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
      ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = M).card

/-- Unfolding lemma for `PaperLib.PowerSeries.lacunaryHCount`. -/
theorem lacunaryHCount_def (p M : ℕ) (b : List ℕ+) :
    lacunaryHCount p M b =
      (Finset.univ.filter fun n : Fin b.length → Fin (M + 1) ↦
        (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
          ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = M).card := by
  rfl

/-- The multivariable lacunary auxiliary formal power series
$H_{b_1,\dots,b_r}(X) = \sum_{n_1 > \cdots > n_r \ge 0} X^{b_1 p^{n_1} + \cdots + b_r p^{n_r}}$. -/
noncomputable def lacunaryH (p : ℕ) (b : List ℕ+) (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun M ↦ (lacunaryHCount p M b : R)

/-- Unfolding lemma for `PaperLib.PowerSeries.lacunaryH`. -/
theorem lacunaryH_def (p : ℕ) (b : List ℕ+) (R : Type*) [Semiring R] :
    lacunaryH p b R = mk fun M ↦ (lacunaryHCount p M b : R) := by
  rfl

/-- Coefficient formula for `PaperLib.PowerSeries.lacunaryH`. -/
@[simp, grind =]
theorem coeff_lacunaryH (p M : ℕ) (b : List ℕ+) (R : Type*) [Semiring R] :
    coeff M (lacunaryH p b R) = (lacunaryHCount p M b : R) :=
  coeff_mk M _

/-- Changing coefficients via a ring homomorphism preserves `PaperLib.PowerSeries.lacunaryH`. -/
@[simp]
theorem map_lacunaryH {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : ℕ)
    (b : List ℕ+) : map f (lacunaryH p b R) = lacunaryH p b S := by
  ext M
  simp

/-- The empty-parameter auxiliary series $H_{[]}(X)$ is `1`. -/
@[simp]
theorem lacunaryH_nil (p : ℕ) (R : Type*) [Semiring R] : lacunaryH p [] R = 1 := by
  ext M
  rw [coeff_lacunaryH, coeff_one, lacunaryHCount_def]
  split_ifs with hM
  · subst hM
    have huniv : (Finset.univ.filter fun n : Fin ([] : List ℕ+).length → Fin 1 ↦
        (∀ i j : Fin ([] : List ℕ+).length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
          ∑ i : Fin ([] : List ℕ+).length, (([] : List ℕ+)[i] : ℕ) * p ^ (n i : ℕ) = 0) =
        Finset.univ := by
      ext n
      simp [Fin.eq_zero]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · have hempty : (Finset.univ.filter fun n : Fin ([] : List ℕ+).length → Fin (M + 1) ↦
        (∀ i j : Fin ([] : List ℕ+).length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
          ∑ i : Fin ([] : List ℕ+).length, (([] : List ℕ+)[i] : ℕ) * p ^ (n i : ℕ) = M) =
        ∅ := by
      ext n
      simp [Ne.symm hM]
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private lemma lt_pow_self_of_one_lt {p : ℕ} (hp : 1 < p) (k : ℕ) : k < p ^ k :=
  k.lt_pow_self hp

section SingletonH

attribute [local instance 10] Classical.propDecidable

private lemma lacunaryHCount_singleton {p : ℕ} (hp : 1 < p) (c : ℕ+) (M : ℕ) :
    lacunaryHCount p M [c] = if ∃ k : ℕ, M = (c : ℕ) * p ^ k then 1 else 0 := by
  rw [lacunaryHCount_def]
  have hinj : Function.Injective (fun k : ℕ ↦ (c : ℕ) * p ^ k) :=
    (mul_right_injective₀ c.ne_zero).comp (Nat.pow_right_injective hp)
  by_cases hM : ∃ k : ℕ, M = (c : ℕ) * p ^ k
  · obtain ⟨k, hk⟩ := hM
    rw [ite_eq_left ⟨k, hk⟩]
    have hklt : k < M + 1 := by
      have h1 : k < p ^ k := lt_pow_self_of_one_lt hp k
      have h2 : p ^ k ≤ (c : ℕ) * p ^ k := Nat.le_mul_of_pos_left _ c.pos
      omega
    let n₀ : Fin ([c].length) → Fin (M + 1) := fun _ ↦ ⟨k, hklt⟩
    have hfilt : (Finset.univ.filter fun n : Fin ([c].length) → Fin (M + 1) ↦
        (∀ i j : Fin ([c].length), i < j → (n j : ℕ) < (n i : ℕ)) ∧
          ∑ i : Fin ([c].length), ([c][i] : ℕ) * p ^ (n i : ℕ) = M) = {n₀} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_one, List.length_singleton]
      constructor
      · rintro ⟨_, hsum⟩
        ext i
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        exact hinj (hsum.trans hk)
      · rintro rfl
        refine ⟨fun i j hij ↦ absurd hij (by omega), ?_⟩
        simp [n₀, hk]
    rw [hfilt, Finset.card_singleton]
  · rw [ite_eq_right hM]
    have hempty : (Finset.univ.filter fun n : Fin ([c].length) → Fin (M + 1) ↦
        (∀ i j : Fin ([c].length), i < j → (n j : ℕ) < (n i : ℕ)) ∧
          ∑ i : Fin ([c].length), ([c][i] : ℕ) * p ^ (n i : ℕ) = M) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.sum_univ_one, List.length_singleton]
      rintro ⟨_, hsum⟩
      exact hM ⟨(n 0 : ℕ), hsum.symm⟩
    rw [hempty, Finset.card_empty]

end SingletonH

/-- For `1 < p`, the single-parameter series $H_1(X)$ equals $\Phi_p(X)$. -/
theorem lacunaryH_singleton_one {p : ℕ} (hp : 1 < p) (R : Type*) [Semiring R] :
    lacunaryH p [1] R = lacunaryPhi p R := by
  classical
  ext M
  rw [coeff_lacunaryH, lacunaryHCount_singleton hp 1 M, coeff_lacunaryPhi]
  simp

/-- For `1 < p`, the single-parameter series $H_c(X)$ equals the expansion $\Phi_p(X^c)$. -/
theorem lacunaryH_singleton {p : ℕ} (hp : 1 < p) (c : ℕ+) (R : Type*) [CommRing R] :
    lacunaryH p [c] R = expand (c : ℕ) c.ne_zero (lacunaryPhi p R) := by
  classical
  ext M
  rw [coeff_lacunaryH, lacunaryHCount_singleton hp c M, coeff_expand, coeff_lacunaryPhi]
  by_cases h1 : ∃ k : ℕ, M = (c : ℕ) * p ^ k
  · obtain ⟨k, hk⟩ := h1
    have hdvd : (c : ℕ) ∣ M := ⟨p ^ k, hk⟩
    have hdiv : ∃ j : ℕ, M / (c : ℕ) = p ^ j := ⟨k, by rw [hk, Nat.mul_div_cancel_left _ c.pos]⟩
    rw [ite_eq_left ⟨k, hk⟩, ite_eq_left hdvd, ite_eq_left hdiv, Nat.cast_one]
  · rw [ite_eq_right h1, Nat.cast_zero]
    by_cases hdvd : (c : ℕ) ∣ M
    · rw [ite_eq_left hdvd, ite_eq_right]
      rintro ⟨k, hk⟩
      obtain ⟨m, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ c.pos] at hk
      exact h1 ⟨k, by rw [hk]⟩
    · rw [ite_eq_right hdvd]

/-- Every nonempty parameter list `b ≠ []` gives a series `PaperLib.PowerSeries.lacunaryH p b R`
with zero constant coefficient. -/
theorem constantCoeff_lacunaryH_of_ne_nil (p : ℕ) {b : List ℕ+} (hb : b ≠ [])
    (R : Type*) [Semiring R] : constantCoeff (lacunaryH p b R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lacunaryH, lacunaryHCount_def]
  have hpos : 0 < b.length := List.length_pos_of_ne_nil hb
  have hempty : (Finset.univ.filter fun n : Fin b.length → Fin 1 ↦
      (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
        ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = 0) = ∅ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨_, hsum⟩
    let i₀ : Fin b.length := ⟨0, hpos⟩
    have hterm : 1 ≤ (b[i₀] : ℕ) * p ^ (n i₀ : ℕ) := by
      have hn0 : (n i₀ : ℕ) = 0 := Fin.val_eq_zero (n i₀)
      rw [hn0, pow_zero, mul_one]
      exact b[i₀].pos
    have hle : (b[i₀] : ℕ) * p ^ (n i₀ : ℕ) ≤
        ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) :=
      Finset.single_le_sum (f := fun i : Fin b.length ↦ (b[i] : ℕ) * p ^ (n i : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- For `1 < p`, `PaperLib.PowerSeries.lacunaryHCount p M b` equals the cardinality of the set of
all strictly decreasing unbounded exponent tuples `n : Fin b.length → ℕ` solving
`∑ i, (b[i] : ℕ) * p ^ n i = M`. -/
theorem lacunaryHCount_eq_card_nat {p : ℕ} (hp : 1 < p) (M : ℕ) (b : List ℕ+) :
    lacunaryHCount p M b =
      Nat.card {n : Fin b.length → ℕ //
        (∀ i j : Fin b.length, i < j → n j < n i) ∧
          ∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i = M} := by
  have hbound : ∀ (n : Fin b.length → ℕ),
      (∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i = M) → ∀ i : Fin b.length, n i < M + 1 := by
    intro n hsum i
    have h1 : n i < p ^ n i := lt_pow_self_of_one_lt hp (n i)
    have h2 : p ^ n i ≤ (b[i] : ℕ) * p ^ n i := Nat.le_mul_of_pos_left _ b[i].pos
    have h3 : (b[i] : ℕ) * p ^ n i ≤ ∑ j : Fin b.length, (b[j] : ℕ) * p ^ n j :=
      Finset.single_le_sum (f := fun j : Fin b.length ↦ (b[j] : ℕ) * p ^ n j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  let S₁ := {n : Fin b.length → Fin (M + 1) //
    (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
      ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = M}
  let S₂ := {n : Fin b.length → ℕ //
    (∀ i j : Fin b.length, i < j → n j < n i) ∧
      ∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i = M}
  let e : S₁ ≃ S₂ :=
    { toFun := fun ⟨n, hn⟩ ↦ ⟨fun i ↦ (n i : ℕ), hn⟩
      invFun := fun ⟨n, hn⟩ ↦ ⟨fun i ↦ ⟨n i, hbound n hn.2 i⟩, hn⟩
      left_inv := fun ⟨n, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.eta _ _)
      right_inv := fun ⟨n, _⟩ ↦ Subtype.ext rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, lacunaryHCount_def]

/-- For `1 < p`, the `M`-th coefficient of `PaperLib.PowerSeries.lacunaryH p b R` counts strictly
decreasing tuples `n : Fin b.length → ℕ` solving `∑ i, (b[i] : ℕ) * p ^ n i = M`. -/
theorem coeff_lacunaryH_eq_card_nat {p : ℕ} (hp : 1 < p) (M : ℕ) (b : List ℕ+)
    (R : Type*) [Semiring R] :
    coeff M (lacunaryH p b R) =
      (Nat.card {n : Fin b.length → ℕ //
        (∀ i j : Fin b.length, i < j → n j < n i) ∧
          ∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i = M} : R) := by
  rw [coeff_lacunaryH, lacunaryHCount_eq_card_nat hp M b]

end LacunaryH

section MultinomialExpansion

/-- Finite set of all compositions of `K : ℕ` into positive integers `List ℕ+`. -/
def pnatCompositions : ℕ → Finset (List ℕ+)
  | 0 => {[]}
  | K + 1 =>
    (Finset.univ : Finset (Fin (K + 1))).biUnion fun j ↦
      (pnatCompositions (K - j)).image ((⟨j.1 + 1, j.1.succ_pos⟩ : ℕ+) :: ·)
  termination_by K => K
  decreasing_by omega

/-- Membership in `PaperLib.PowerSeries.pnatCompositions K` characterizes lists of positive
integers summing to `K`. -/
@[simp]
theorem mem_pnatCompositions {K : ℕ} {b : List ℕ+} :
    b ∈ pnatCompositions K ↔ (b.map PNat.val).sum = K := by
  induction b generalizing K with
  | nil =>
    cases K with
    | zero => simp [pnatCompositions]
    | succ K => simp [pnatCompositions, Nat.zero_ne_add_one]
  | cons a t ih =>
    cases K with
    | zero =>
      simp only [pnatCompositions, Finset.mem_singleton, reduceCtorEq, List.map_cons,
        List.sum_cons, false_iff]
      have ha : 1 ≤ (a : ℕ) := a.pos
      omega
    | succ K =>
      rw [pnatCompositions]
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and,
        List.map_cons, List.sum_cons]
      constructor
      · rintro ⟨j, t', ht', hhead⟩
        cases hhead
        have ht_sum : (t.map PNat.val).sum = K - j.1 := (ih (K := K - j.1)).1 ht'
        have hjlt : j.1 ≤ K := Nat.lt_succ_iff.1 j.isLt
        change (j.1 + 1) + (t.map PNat.val).sum = K + 1
        omega
      · intro hsum
        have ha : 1 ≤ (a : ℕ) := a.pos
        have hal : (a : ℕ) - 1 < K + 1 := by omega
        have htsum : (t.map PNat.val).sum = K - ((a : ℕ) - 1) := by omega
        refine ⟨⟨(a : ℕ) - 1, hal⟩, t, (ih (K := K - ((a : ℕ) - 1))).2 htsum, ?_⟩
        congr 1
        exact PNat.coe_injective (by simp; omega)

end MultinomialExpansion

end PaperLib.PowerSeries

namespace PaperLib.List

section ListMultinomial

open scoped Nat

/-- Product of factorials times the list multinomial coefficient equals the factorial of the
sum. -/
theorem prod_factorial_mul_multinomial (l : List ℕ) :
    (l.map Nat.factorial).prod * l.multinomial = (l.sum)! := by
  induction l with
  | nil => simp [List.multinomial, Finsupp.multinomial]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.multinomial_cons, List.sum_cons]
    calc (x ! * (xs.map Nat.factorial).prod) * ((x + xs.sum).choose x * xs.multinomial)
        = (x + xs.sum).choose x * x ! * ((xs.map Nat.factorial).prod * xs.multinomial) := by
          ring
      _ = (x + xs.sum).choose x * x ! * xs.sum ! := by rw [ih]
      _ = (x + xs.sum).choose xs.sum * x ! * xs.sum ! := by rw [Nat.choose_symm_add]
      _ = (x + xs.sum)! := Nat.add_choose_mul_factorial_mul_factorial x xs.sum

end ListMultinomial

end PaperLib.List

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section MultinomialTheorem

open scoped Nat

/-- For any `b ∈ PaperLib.PowerSeries.pnatCompositions K`, the product of factorials of entries
times `(b.map PNat.val).multinomial` equals `K !`. -/
theorem prod_factorial_mul_multinomial_of_mem_pnatCompositions {K : ℕ} {b : List ℕ+}
    (hb : b ∈ pnatCompositions K) :
    ((b.map PNat.val).map Nat.factorial).prod * (b.map PNat.val).multinomial = K ! := by
  rw [PaperLib.List.prod_factorial_mul_multinomial, mem_pnatCompositions.1 hb]

private lemma list_multinomial_eq_finset_multinomial_of_range {M K : ℕ} {k : ℕ → ℕ}
    (hk_sum : ∑ n ∈ Finset.range (M + 1), k n = K)
    {exps : List ℕ} (hexps_nodup : exps.Nodup)
    (hexps_mem : ∀ m, m ∈ exps ↔ m ∈ Finset.range (M + 1) ∧ k m ≠ 0)
    (b : List ℕ+) (hb_len : b.length = exps.length)
    (hb_get : ∀ i : Fin b.length, (b[i] : ℕ) = k (exps[i]'(hb_len ▸ i.isLt))) :
    Nat.multinomial (Finset.range (M + 1)) k = (b.map PNat.val).multinomial := by
  classical
  have hsupp_sub : (Finset.range (M + 1)).filter (fun m ↦ k m ≠ 0) ⊆ Finset.range (M + 1) :=
    Finset.filter_subset _ _
  have hprod_pos : 0 < ∏ m ∈ Finset.range (M + 1), (k m)! :=
    Finset.prod_pos fun m _ ↦ Nat.factorial_pos _
  have hprod_eq : ((b.map PNat.val).map Nat.factorial).prod =
      ∏ m ∈ Finset.range (M + 1), (k m)! := by
    have hmap_exps :
        ((b.map PNat.val).map Nat.factorial).prod = (exps.map fun m ↦ (k m)!).prod := by
      have hlist : (b.map PNat.val).map Nat.factorial = exps.map fun m ↦ (k m)! := by
        refine List.ext_getElem (by simp [hb_len]) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_map]
        exact congrArg Nat.factorial (hb_get ⟨i, by simpa using hi1⟩)
      rw [hlist]
    rw [hmap_exps, ← List.prod_toFinset _ hexps_nodup]
    have htoFinset : exps.toFinset = (Finset.range (M + 1)).filter (fun m ↦ k m ≠ 0) := by
      ext m
      simp [hexps_mem]
    rw [htoFinset]
    refine Finset.prod_subset hsupp_sub fun m hm1 hm2 ↦ ?_
    have hkm : k m = 0 := by simpa [hm1] using hm2
    simp [hkm]
  have hb_sum : (b.map PNat.val).sum = K := by
    have hlist : b.map PNat.val = exps.map k := by
      refine List.ext_getElem (by simp [hb_len]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_map]
      exact hb_get ⟨i, by simpa using hi1⟩
    rw [hlist, ← List.sum_toFinset _ hexps_nodup]
    have htoFinset : exps.toFinset = (Finset.range (M + 1)).filter (fun m ↦ k m ≠ 0) := by
      ext m
      simp [hexps_mem]
    rw [htoFinset, ← hk_sum]
    refine Finset.sum_subset hsupp_sub fun m hm1 hm2 ↦ ?_
    simpa [hm1] using hm2
  have h1 : (∏ m ∈ Finset.range (M + 1), (k m)!) * Nat.multinomial (Finset.range (M + 1)) k =
      K ! := by
    rw [Nat.multinomial_spec, hk_sum]
  have h2 : (∏ m ∈ Finset.range (M + 1), (k m)!) * (b.map PNat.val).multinomial = K ! := by
    rw [← hprod_eq, PaperLib.List.prod_factorial_mul_multinomial, hb_sum]
  exact Nat.mul_left_cancel hprod_pos (h1.trans h2.symm)

private lemma list_eq_of_pairwise_gt_mem_iff {l₁ l₂ : List ℕ}
    (hl₁ : l₁.Pairwise (· > ·)) (hl₂ : l₂.Pairwise (· > ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      exfalso
      exact absurd ((hmem y).2 List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      exfalso
      exact absurd ((hmem x).1 List.mem_cons_self) List.not_mem_nil
    | cons y ys =>
      obtain ⟨hx_gt, hxs⟩ := List.pairwise_cons.1 hl₁
      obtain ⟨hy_gt, hys⟩ := List.pairwise_cons.1 hl₂
      have hxy : x = y := by
        have hx2 := (hmem x).1 List.mem_cons_self
        have hy1 := (hmem y).2 List.mem_cons_self
        rcases List.mem_cons.1 hx2 with rfl | hx_ys
        · rfl
        · rcases List.mem_cons.1 hy1 with rfl | hy_xs
          · rfl
          · exact absurd (lt_trans (hy_gt x hx_ys) (hx_gt y hy_xs)) (lt_irrefl x)
      subst hxy
      congr 1
      refine ih hxs hys fun z ↦ ?_
      have hz := hmem z
      constructor
      · intro hzx
        rcases List.mem_cons.1 (hz.1 (List.mem_cons_of_mem x hzx)) with rfl | h
        · exact absurd (hx_gt z hzx) (lt_irrefl z)
        · exact h
      · intro hzy
        rcases List.mem_cons.1 (hz.2 (List.mem_cons_of_mem x hzy)) with rfl | h
        · exact absurd (hy_gt z hzy) (lt_irrefl z)
        · exact h

private lemma pairwise_gt_reverse_sort (s : Finset ℕ) :
    ((s.sort (· ≤ ·)).reverse).Pairwise (· > ·) := by
  have hle : ((s.sort (· ≤ ·)).reverse).Pairwise (· ≥ ·) :=
    (s.pairwise_sort (· ≤ ·)).reverse
  have hne : ((s.sort (· ≤ ·)).reverse).Pairwise (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.1 (List.nodup_reverse.2 (s.sort_nodup (· ≤ ·)))
  rw [List.pairwise_iff_getElem] at hle hne ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hne i j hi hj hij).symm

private def piAntidiagExps (M : ℕ) (k : ℕ → ℕ) : List ℕ :=
  (((Finset.range (M + 1)).filter fun m ↦ k m ≠ 0).sort (· ≤ ·)).reverse

private def posMax (m : ℕ) : ℕ+ :=
  ⟨max m 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩

private def piAntidiagToList (M : ℕ) (k : ℕ → ℕ) : List ℕ+ :=
  (piAntidiagExps M k).map fun m ↦ posMax (k m)

private lemma length_piAntidiagToList (M : ℕ) (k : ℕ → ℕ) :
    (piAntidiagToList M k).length = (piAntidiagExps M k).length :=
  List.length_map _

private lemma getElem_piAntidiagToList (M : ℕ) (k : ℕ → ℕ)
    (i : Fin (piAntidiagToList M k).length) :
    (piAntidiagToList M k)[i] =
      posMax (k ((piAntidiagExps M k)[i.1]'(length_piAntidiagToList M k ▸ i.isLt))) :=
  List.getElem_map _

private def piAntidiagToSigma (M : ℕ) (k : ℕ → ℕ) :
    (b : List ℕ+) × (Fin b.length → Fin (M + 1)) :=
  ⟨piAntidiagToList M k, fun i ↦
    ⟨(piAntidiagExps M k)[i.1]'(length_piAntidiagToList M k ▸ i.isLt) % (M + 1),
      Nat.mod_lt _ M.succ_pos⟩⟩

private def sigmaToPiAntidiag {M : ℕ}
    (bn : (b : List ℕ+) × (Fin b.length → Fin (M + 1))) (m : ℕ) : ℕ :=
  ∑ i : Fin bn.1.length, if (bn.2 i : ℕ) = m then (bn.1[i] : ℕ) else 0

private lemma mem_piAntidiagExps {M : ℕ} {k : ℕ → ℕ} {m : ℕ} :
    m ∈ piAntidiagExps M k ↔ m ∈ Finset.range (M + 1) ∧ k m ≠ 0 := by
  simp [piAntidiagExps]

private lemma piAntidiagToSigma_mem {p M K : ℕ} {k : ℕ → ℕ}
    (hk : k ∈ ((Finset.range (M + 1)).piAntidiag K).filter
      (fun k ↦ ∑ n ∈ Finset.range (M + 1), k n * p ^ n = M)) :
    piAntidiagToSigma M k ∈ (pnatCompositions K).sigma (fun b ↦
      Finset.univ.filter fun n : Fin b.length → Fin (M + 1) ↦
        (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
          ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = M) := by
  rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
  rcases hk with ⟨⟨hk_sum, _⟩, hM⟩
  rw [Finset.mem_sigma, mem_pnatCompositions, Finset.mem_filter]
  set supp := (Finset.range (M + 1)).filter fun m ↦ k m ≠ 0
  have hexps_nodup : (piAntidiagExps M k).Nodup :=
    List.nodup_reverse.2 (supp.sort_nodup (· ≤ ·))
  have hsorted : (piAntidiagExps M k).Pairwise (· > ·) := pairwise_gt_reverse_sort supp
  have htoFinset : (piAntidiagExps M k).toFinset = supp := by
    ext m; simp [piAntidiagExps, supp]
  have hb_get : ∀ m ∈ piAntidiagExps M k, (posMax (k m) : ℕ) = k m := fun m hm ↦
    max_eq_left (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mem_piAntidiagExps.1 hm).2))
  have hexp_lt : ∀ (i : ℕ) (hi : i < (piAntidiagExps M k).length),
      (piAntidiagExps M k)[i] < M + 1 := fun i hi ↦
    Finset.mem_range.1 (mem_piAntidiagExps.1 (List.getElem_mem hi)).1
  have hmap_val : (piAntidiagToList M k).map PNat.val = (piAntidiagExps M k).map k := by
    rw [piAntidiagToList, List.map_map]
    refine List.map_congr_left fun m hm ↦ ?_
    exact hb_get m hm
  have hsum_K : ((piAntidiagToList M k).map PNat.val).sum = K := by
    rw [hmap_val, ← List.sum_toFinset _ hexps_nodup, htoFinset, ← hk_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm1 hm2 ↦ ?_
    simpa [supp, hm1] using hm2
  refine ⟨hsum_K, Finset.mem_univ _, ?_, ?_⟩
  · intro i j hij
    have hi : i.1 < (piAntidiagExps M k).length := length_piAntidiagToList M k ▸ i.isLt
    have hj : j.1 < (piAntidiagExps M k).length := length_piAntidiagToList M k ▸ j.isLt
    dsimp only [piAntidiagToSigma]
    rw [Nat.mod_eq_of_lt (hexp_lt _ hi), Nat.mod_eq_of_lt (hexp_lt _ hj)]
    exact List.pairwise_iff_getElem.1 hsorted i.1 j.1 hi hj hij
  · have hsum_exps :
        (∑ i : Fin (piAntidiagToList M k).length,
          ((piAntidiagToList M k)[i] : ℕ) * p ^ ((piAntidiagToSigma M k).2 i : ℕ)) =
        ∑ m ∈ supp, k m * p ^ m := by
      have hterm : ∀ i : Fin (piAntidiagToList M k).length,
          ((piAntidiagToList M k)[i] : ℕ) * p ^ ((piAntidiagToSigma M k).2 i : ℕ) =
            k ((piAntidiagExps M k)[i.1]'(length_piAntidiagToList M k ▸ i.isLt)) *
              p ^ (piAntidiagExps M k)[i.1]'(length_piAntidiagToList M k ▸ i.isLt) := by
        intro i
        have hi : i.1 < (piAntidiagExps M k).length := length_piAntidiagToList M k ▸ i.isLt
        dsimp only [piAntidiagToSigma]
        rw [Nat.mod_eq_of_lt (hexp_lt i.1 hi), getElem_piAntidiagToList,
          hb_get _ (List.getElem_mem hi)]
      simp_rw [hterm]
      have hcast :
          (∑ i : Fin (piAntidiagToList M k).length,
            k ((piAntidiagExps M k)[i.1]'(length_piAntidiagToList M k ▸ i.isLt)) *
              p ^ (piAntidiagExps M k)[i.1]'(length_piAntidiagToList M k ▸ i.isLt)) =
          ∑ i : Fin ((piAntidiagExps M k).map fun m ↦ k m * p ^ m).length,
            ((piAntidiagExps M k).map fun m ↦ k m * p ^ m)[i.1] :=
        Fintype.sum_equiv (finCongr (by simp [piAntidiagToList])) _ _ fun _ ↦ by simp
      rw [hcast, Fin.sum_univ_getElem, ← List.sum_toFinset _ hexps_nodup, htoFinset]
    change (∑ i : Fin (piAntidiagToList M k).length,
      ((piAntidiagToList M k)[i] : ℕ) * p ^ ((piAntidiagToSigma M k).2 i : ℕ)) = M
    rw [hsum_exps, ← hM]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm1 hm2 ↦ ?_
    have hkm : k m = 0 := by simpa [supp, hm1] using hm2
    simp [hkm]

private lemma sigmaToPiAntidiag_mem {p M K : ℕ}
    {bn : (b : List ℕ+) × (Fin b.length → Fin (M + 1))}
    (hbn : bn ∈ (pnatCompositions K).sigma (fun b ↦
      Finset.univ.filter fun n : Fin b.length → Fin (M + 1) ↦
        (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
          ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = M)) :
    sigmaToPiAntidiag bn ∈ ((Finset.range (M + 1)).piAntidiag K).filter
      (fun k ↦ ∑ n ∈ Finset.range (M + 1), k n * p ^ n = M) := by
  rw [Finset.mem_sigma, mem_pnatCompositions, Finset.mem_filter] at hbn
  rcases hbn with ⟨hb, _, _, hM⟩
  rw [Finset.mem_filter, Finset.mem_piAntidiag]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (∑ m ∈ Finset.range (M + 1),
        ∑ i : Fin bn.1.length, if (bn.2 i : ℕ) = m then (bn.1[i] : ℕ) else 0) = K
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin bn.1.length,
        (∑ m ∈ Finset.range (M + 1), if (bn.2 i : ℕ) = m then (bn.1[i] : ℕ) else 0) =
          (bn.1[i] : ℕ) := fun i ↦ by
      rw [Finset.sum_ite_eq]
      exact ite_eq_left (Finset.mem_range.2 (bn.2 i).isLt)
    simp_rw [hinner]
    have hlist_sum : (∑ i : Fin bn.1.length, (bn.1[i] : ℕ)) = (bn.1.map PNat.val).sum :=
      (Fintype.sum_equiv (finCongr (List.length_map PNat.val).symm) _ _ fun _ ↦ by
        simp).trans (Fin.sum_univ_getElem _)
    rw [hlist_sum, hb]
  · intro m hm
    rw [Finset.mem_range]
    by_contra hnot
    apply hm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right fun h ↦ hnot (by rw [← h]; exact (bn.2 i).isLt)
  · simp_rw [sigmaToPiAntidiag, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ i : Fin bn.1.length, (bn.1[i] : ℕ) * p ^ (bn.2 i : ℕ)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (bn.2 i : ℕ)]
      · simp
      · intro m _ hm
        simp [hm.symm]
      · intro hnot
        exact absurd (Finset.mem_range.2 (bn.2 i).isLt) hnot
    · exact hM

private lemma sigmaToPiAntidiag_left_inv {p M K : ℕ} {k : ℕ → ℕ}
    (hk : k ∈ ((Finset.range (M + 1)).piAntidiag K).filter
      (fun k ↦ ∑ n ∈ Finset.range (M + 1), k n * p ^ n = M)) :
    sigmaToPiAntidiag (piAntidiagToSigma M k) = k := by
  rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
  ext m
  dsimp [sigmaToPiAntidiag]
  set supp := (Finset.range (M + 1)).filter fun j ↦ k j ≠ 0
  have hexps_nodup : (piAntidiagExps M k).Nodup :=
    List.nodup_reverse.2 (supp.sort_nodup (· ≤ ·))
  have hexp_lt : ∀ (i : ℕ) (hi : i < (piAntidiagExps M k).length),
      (piAntidiagExps M k)[i] < M + 1 := fun i hi ↦
    Finset.mem_range.1 (mem_piAntidiagExps.1 (List.getElem_mem hi)).1
  by_cases hm : m ∈ supp
  · have hm_exps : m ∈ piAntidiagExps M k := mem_piAntidiagExps.2 (Finset.mem_filter.1 hm)
    obtain ⟨i, hi, him⟩ := List.mem_iff_getElem.1 hm_exps
    have hi' : i < (piAntidiagToList M k).length := (length_piAntidiagToList M k).symm ▸ hi
    rw [Finset.sum_eq_single ⟨i, hi'⟩]
    · change (if ((piAntidiagToSigma M k).2 ⟨i, hi'⟩ : ℕ) = m then
          ((piAntidiagToList M k)[(⟨i, hi'⟩ : Fin (piAntidiagToList M k).length)] : ℕ) else 0) = k m
      simp only [piAntidiagToSigma, him, Nat.mod_eq_of_lt (him ▸ hexp_lt i hi)]
      rw [getElem_piAntidiagToList]
      simp only [him]
      exact max_eq_left (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finset.mem_filter.1 hm).2))
    · intro j _ hji
      have hj : j.1 < (piAntidiagExps M k).length := length_piAntidiagToList M k ▸ j.isLt
      simp only [piAntidiagToSigma, Nat.mod_eq_of_lt (hexp_lt j.1 hj)]
      refine ite_eq_right fun hjm ↦ hji ?_
      have hinj := List.nodup_iff_injective_getElem.1 hexps_nodup
      have hfi := hinj (a₁ := ⟨j.1, hj⟩) (a₂ := ⟨i, hi⟩) (hjm.trans him.symm)
      exact Fin.ext (congrArg (Fin.val : Fin (piAntidiagExps M k).length → ℕ) hfi)
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · have hkm : k m = 0 := by
      by_contra hk0
      exact hm (Finset.mem_filter.2 ⟨hk.1.2 m hk0, hk0⟩)
    rw [hkm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : j.1 < (piAntidiagExps M k).length := length_piAntidiagToList M k ▸ j.isLt
    simp only [piAntidiagToSigma, Nat.mod_eq_of_lt (hexp_lt j.1 hj)]
    refine ite_eq_right fun hjm ↦ hm ?_
    exact Finset.mem_filter.2 (mem_piAntidiagExps.1 (hjm ▸ List.getElem_mem hj))

private lemma fin_fun_heq {α : Type*} {n m : ℕ} (h : n = m) (f : Fin n → α) (g : Fin m → α)
    (hfg : ∀ i : Fin n, f i = g ⟨i.1, h ▸ i.isLt⟩) : HEq f g := by
  subst h
  exact heq_of_eq (funext fun i ↦ hfg i)

private lemma piAntidiagToSigma_right_inv {p M K : ℕ}
    {bn : (b : List ℕ+) × (Fin b.length → Fin (M + 1))}
    (hbn : bn ∈ (pnatCompositions K).sigma (fun b ↦
      Finset.univ.filter fun n : Fin b.length → Fin (M + 1) ↦
        (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
          ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = M)) :
    piAntidiagToSigma M (sigmaToPiAntidiag bn) = bn := by
  rw [Finset.mem_sigma, mem_pnatCompositions, Finset.mem_filter] at hbn
  rcases hbn with ⟨_, _, hdec, _⟩
  let k := sigmaToPiAntidiag bn
  have hninj : Function.Injective bn.2 := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hij ▸ hdec i j hlt) (lt_irrefl _)
    · rfl
    · exact absurd (hij ▸ hdec j i hgt) (lt_irrefl _)
  have hk_at : ∀ i : Fin bn.1.length, k (bn.2 i : ℕ) = (bn.1[i] : ℕ) := fun i ↦ by
    dsimp [k, sigmaToPiAntidiag]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact ite_eq_right fun h ↦ hji (hninj (Fin.ext h))
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  let exps' : List ℕ := List.ofFn fun i : Fin bn.1.length ↦ (bn.2 i : ℕ)
  have hmem_exps : ∀ m, m ∈ piAntidiagExps M k ↔ m ∈ exps' := fun m ↦ by
    simp only [mem_piAntidiagExps, Finset.mem_range, exps', List.mem_ofFn]
    constructor
    · rintro ⟨_, hkm⟩
      by_contra hnot
      apply hkm
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hnot ⟨i, h⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(bn.2 i).isLt, ?_⟩
      rw [hk_at i]
      exact bn.1[i].ne_zero
  have hpair1 : (piAntidiagExps M k).Pairwise (· > ·) :=
    pairwise_gt_reverse_sort ((Finset.range (M + 1)).filter fun m ↦ k m ≠ 0)
  have hpair2 : exps'.Pairwise (· > ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [exps', List.getElem_ofFn]
    exact hdec ⟨i, by simpa [exps'] using hi⟩ ⟨j, by simpa [exps'] using hj⟩ hij
  have hexps_eq : piAntidiagExps M k = exps' :=
    list_eq_of_pairwise_gt_mem_iff hpair1 hpair2 hmem_exps
  have hlen_bn : (piAntidiagToList M k).length = bn.1.length := by
    rw [length_piAntidiagToList, hexps_eq, List.length_ofFn]
  have hb_eq : piAntidiagToList M k = bn.1 := by
    refine List.ext_getElem hlen_bn fun i hi1 hi2 ↦ ?_
    apply PNat.coe_injective
    have hi_exps' : i < exps'.length := by simpa [exps'] using hi2
    have hel : (piAntidiagExps M k)[i]'(hexps_eq ▸ hi_exps') = (bn.2 ⟨i, hi2⟩ : ℕ) := by
      simp [hexps_eq, exps']
    change ((piAntidiagToList M k)[(⟨i, hi1⟩ : Fin (piAntidiagToList M k).length)] : ℕ) = _
    rw [getElem_piAntidiagToList, hel, hk_at ⟨i, hi2⟩]
    exact max_eq_left bn.1[i].pos
  refine Sigma.ext hb_eq ?_
  refine fin_fun_heq (congrArg List.length hb_eq) _ _ fun i ↦ ?_
  ext
  have hi2 : i.1 < bn.1.length := (congrArg List.length hb_eq) ▸ i.isLt
  have hel : (piAntidiagExps M k)[i.1]'(length_piAntidiagToList M k ▸ i.isLt) =
      (bn.2 ⟨i.1, hi2⟩ : ℕ) := by
    simp [hexps_eq, exps']
  dsimp only [piAntidiagToSigma]
  rw [hel, Nat.mod_eq_of_lt (bn.2 ⟨i.1, hi2⟩).isLt]

/-- Multinomial expansion of powers of `PaperLib.PowerSeries.lacunaryPhi`: for `1 < p`, any
`K : ℕ`, and any commutative semiring `R`,
$\Phi_p(X)^K = \sum_{(b_1,\dots,b_r) \models K} \binom{K}{b_1,\dots,b_r} H_{b_1,\dots,b_r}(X)$. -/
theorem lacunaryPhi_pow_eq_sum_lacunaryH {p : ℕ} (hp : 1 < p) (K : ℕ)
    (R : Type*) [CommSemiring R] :
    lacunaryPhi p R ^ K =
      ∑ b ∈ pnatCompositions K, (b.map PNat.val).multinomial • lacunaryH p b R := by
  classical
  ext M
  let S : R⟦X⟧ := ∑ n ∈ Finset.range (M + 1), (X : R⟦X⟧) ^ (p ^ n)
  have htrunc : trunc (M + 1) (lacunaryPhi p R) = trunc (M + 1) S := by
    rw [trunc_eq_trunc_iff]
    intro d hd
    rw [coeff_lacunaryPhi]
    simp only [S, map_sum, coeff_X_pow]
    have hinj : Function.Injective (fun n : ℕ ↦ p ^ n) := Nat.pow_right_injective hp
    by_cases hpd : ∃ n : ℕ, d = p ^ n
    · obtain ⟨n₀, rfl⟩ := hpd
      have hn₀_lt : n₀ < M + 1 := (lt_pow_self_of_one_lt hp n₀).trans hd
      rw [ite_eq_left ⟨n₀, rfl⟩, Finset.sum_eq_single n₀]
      · simp
      · intro n _ hne
        exact ite_eq_right fun h ↦ hne (hinj h).symm
      · intro hnot
        exact absurd (Finset.mem_range.2 hn₀_lt) hnot
    · rw [ite_eq_right hpd]
      exact (Finset.sum_eq_zero fun n _ ↦ ite_eq_right fun h ↦ hpd ⟨n, h⟩).symm
  have hcoeff_S : coeff M (lacunaryPhi p R ^ K) = coeff M (S ^ K) :=
    coeff_eq_of_trunc_eq (trunc_pow_eq_of_trunc_eq htrunc K) M.lt_succ_self
  rw [hcoeff_S]
  have hmult : S ^ K =
      ∑ k ∈ (Finset.range (M + 1)).piAntidiag K,
        (Nat.multinomial (Finset.range (M + 1)) k : R⟦X⟧) *
          (X : R⟦X⟧) ^ (∑ n ∈ Finset.range (M + 1), k n * p ^ n) := by
    dsimp [S]
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
    refine congrArg ((X : R⟦X⟧) ^ ·) (Finset.sum_congr rfl fun n _ ↦ mul_comm _ _)
  rw [hmult, map_sum]
  simp_rw [coeff_natCast_mul, coeff_X_pow]
  have hlhs_eq :
      (∑ k ∈ (Finset.range (M + 1)).piAntidiag K,
        (Nat.multinomial (Finset.range (M + 1)) k : R) *
          if M = ∑ n ∈ Finset.range (M + 1), k n * p ^ n then 1 else 0) =
      ∑ k ∈ ((Finset.range (M + 1)).piAntidiag K).filter
          (fun k ↦ ∑ n ∈ Finset.range (M + 1), k n * p ^ n = M),
        (Nat.multinomial (Finset.range (M + 1)) k : R) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hsum : ∑ n ∈ Finset.range (M + 1), k n * p ^ n = M
    · simp [hsum]
    · simp [hsum, Ne.symm hsum]
  rw [hlhs_eq, map_sum]
  simp only [map_nsmul]
  simp only [coeff_lacunaryH, lacunaryHCount_def, nsmul_eq_mul]
  have hcard_mul (b : List ℕ+) :
      ((b.map PNat.val).multinomial : R) *
        ((Finset.univ.filter fun n : Fin b.length → Fin (M + 1) ↦
          (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
            ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = M).card : R) =
      ∑ _ ∈ (Finset.univ.filter fun n : Fin b.length → Fin (M + 1) ↦
          (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
            ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = M),
        ((b.map PNat.val).multinomial : R) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hcard_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (piAntidiagToSigma M) sigmaToPiAntidiag
    (fun _ hk ↦ piAntidiagToSigma_mem hk) (fun _ hbn ↦ sigmaToPiAntidiag_mem hbn)
    (fun _ hk ↦ sigmaToPiAntidiag_left_inv hk) (fun _ hbn ↦ piAntidiagToSigma_right_inv hbn)
    fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
  set supp := (Finset.range (M + 1)).filter fun m ↦ k m ≠ 0
  have hexps_nodup : (piAntidiagExps M k).Nodup :=
    List.nodup_reverse.2 (supp.sort_nodup (· ≤ ·))
  have hmult_eq := list_multinomial_eq_finset_multinomial_of_range hk.1.1 hexps_nodup
    (fun _ ↦ mem_piAntidiagExps) (piAntidiagToList M k) (length_piAntidiagToList M k)
    fun i ↦ by
      have hi : i.1 < (piAntidiagExps M k).length := length_piAntidiagToList M k ▸ i.isLt
      rw [getElem_piAntidiagToList]
      exact max_eq_left (Nat.succ_le_of_lt (Nat.pos_of_ne_zero
        (mem_piAntidiagExps.1 (List.getElem_mem hi)).2))
  exact congrArg Nat.cast hmult_eq

end MultinomialTheorem

section Witnesses

/-- The positive compositions of `2` are `[2]` and `[1, 1]`. -/
theorem pnatCompositions_two : pnatCompositions 2 = {[2], [1, 1]} := by
  ext b
  rw [mem_pnatCompositions, Finset.mem_insert, Finset.mem_singleton]
  rcases b with _ | ⟨a, _ | ⟨c, t⟩⟩
  · simp
  · constructor
    · intro h
      left
      congr 1
      exact PNat.coe_injective (by simpa using h)
    · rintro (h | h)
      · rw [h]; simp
      · cases h
  · constructor
    · intro h
      right
      have ha : 1 ≤ (a : ℕ) := a.pos
      have hc : 1 ≤ (c : ℕ) := c.pos
      have ht : t = [] := by
        cases t with
        | nil => rfl
        | cons d t' =>
          have hd : 1 ≤ (d : ℕ) := d.pos
          simp only [List.map_cons, List.sum_cons] at h
          omega
      subst ht
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      have ha1 : a = 1 := PNat.coe_injective (by simp only [PNat.one_coe]; omega)
      have hc1 : c = 1 := PNat.coe_injective (by simp only [PNat.one_coe]; omega)
      subst ha1 hc1
      rfl
    · rintro (h | h)
      · cases h
      · rw [h]; simp

/-- For any `1 < p` and commutative semiring `R`,
$\Phi_p(X)^2 = H_2(X) + 2 H_{1,1}(X)$. -/
theorem lacunaryPhi_sq_eq {p : ℕ} (hp : 1 < p) (R : Type*) [CommSemiring R] :
    lacunaryPhi p R ^ 2 = lacunaryH p [2] R + 2 • lacunaryH p [1, 1] R := by
  rw [lacunaryPhi_pow_eq_sum_lacunaryH hp 2 R, pnatCompositions_two, Finset.sum_pair (by decide)]
  have hm1 : ([2].map PNat.val).multinomial = 1 := by decide
  have hm2 : ([1, 1].map PNat.val).multinomial = 2 := by decide
  rw [hm1, hm2, one_nsmul]

/-- Explicit expansion of $\Phi_2(X)^2$ over `ℤ`. -/
theorem lacunaryPhi_two_sq :
    lacunaryPhi 2 ℤ ^ 2 = lacunaryH 2 [2] ℤ + 2 • lacunaryH 2 [1, 1] ℤ :=
  lacunaryPhi_sq_eq (by decide) ℤ

/-- At `p = 2`, the coefficient of $X^6$ in $\Phi_2(X)^2$ is `2` (from $6 = 2^2 + 2^1$). -/
theorem coeff_six_lacunaryPhi_two_sq : coeff 6 (lacunaryPhi 2 ℤ ^ 2) = 2 := by
  rw [lacunaryPhi_two_sq, map_add, map_nsmul, coeff_lacunaryH, coeff_lacunaryH]
  have h1 : lacunaryHCount 2 6 [2] = 0 := by decide
  have h2 : lacunaryHCount 2 6 [1, 1] = 1 := by decide
  rw [h1, h2]
  norm_num

/-- Explicit expansion of $\Phi_3(X)^2$ over `ℤ`. -/
theorem lacunaryPhi_three_sq :
    lacunaryPhi 3 ℤ ^ 2 = lacunaryH 3 [2] ℤ + 2 • lacunaryH 3 [1, 1] ℤ :=
  lacunaryPhi_sq_eq (by decide) ℤ

/-- At `p = 3`, the coefficient of $X^6$ in $\Phi_3(X)^2$ is `1` (from $6 = 2 \cdot 3^1$). -/
theorem coeff_six_lacunaryPhi_three_sq : coeff 6 (lacunaryPhi 3 ℤ ^ 2) = 1 := by
  rw [lacunaryPhi_three_sq, map_add, map_nsmul, coeff_lacunaryH, coeff_lacunaryH]
  have h1 : lacunaryHCount 3 6 [2] = 1 := by decide
  have h2 : lacunaryHCount 3 6 [1, 1] = 0 := by decide
  rw [h1, h2]
  norm_num

/-- Sharpness witness for `1 < p`: at `p = 1`, $\Phi_1(X)^2 = X^2$ fails the multinomial
expansion into `PaperLib.PowerSeries.lacunaryH 1 b ℤ` (comparing the $X^2$ coefficient gives
`1 ≠ 9`). -/
theorem lacunaryPhi_one_sq_ne_sum_lacunaryH :
    lacunaryPhi 1 ℤ ^ 2 ≠
      ∑ b ∈ pnatCompositions 2, (b.map PNat.val).multinomial • lacunaryH 1 b ℤ := by
  intro heq
  have hcoeff := congrArg (coeff 2) heq
  have hlhs : coeff 2 (lacunaryPhi 1 ℤ ^ 2) = 1 := by
    have hphi1 : lacunaryPhi 1 ℤ = X := by
      ext n
      rw [coeff_lacunaryPhi, coeff_X]
      simp
    rw [hphi1, coeff_X_pow, ite_eq_left rfl]
  have hrhs :
      coeff 2 (∑ b ∈ pnatCompositions 2,
          (b.map PNat.val).multinomial • lacunaryH 1 b ℤ) = 9 := by
    rw [pnatCompositions_two, Finset.sum_pair (by decide), map_add, map_nsmul, map_nsmul,
      coeff_lacunaryH, coeff_lacunaryH]
    have h1 : ([2].map PNat.val).multinomial = 1 := by decide
    have h2 : ([1, 1].map PNat.val).multinomial = 2 := by decide
    have hc1 : lacunaryHCount 1 2 [2] = 3 := by decide
    have hc2 : lacunaryHCount 1 2 [1, 1] = 3 := by decide
    rw [h1, h2, hc1, hc2]
    norm_num
  rw [hlhs, hrhs] at hcoeff
  norm_num at hcoeff

/-- Sharpness witness for `1 < p` on `PaperLib.PowerSeries.lacunaryH_singleton_one`: at `p = 1`,
`PaperLib.PowerSeries.lacunaryH 1 [1] ℤ` has $X^1$ coefficient `2`, whereas
`PaperLib.PowerSeries.lacunaryPhi 1 ℤ` has $X^1$ coefficient `1`. -/
theorem lacunaryH_one_singleton_one_ne : lacunaryH 1 [1] ℤ ≠ lacunaryPhi 1 ℤ := by
  intro heq
  have hcoeff := congrArg (coeff 1) heq
  rw [coeff_lacunaryH, coeff_one_lacunaryPhi] at hcoeff
  have hc : lacunaryHCount 1 1 [1] = 2 := by decide
  rw [hc] at hcoeff
  norm_num at hcoeff

end Witnesses

end PaperLib.PowerSeries
