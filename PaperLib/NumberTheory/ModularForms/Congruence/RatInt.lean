module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import PaperLib.NumberTheory.ModularForms.QuasiModular

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.Twist.Basic

/-!
# $\ell$-Integral Modular Form Expansions, Eisenstein Congruences, and Weight-$2$ Quasimodular Lifts

This module establishes the foundational arithmetic infrastructure for modulo-$\ell$ congruences
of modular and weight-$2$ quasimodular forms over $\mathbb{C}$:

1. The local subring $\mathbb{Z}_{(\ell)} \subset \mathbb{C}$ (`ModularForm.ratIntAtPrimeSubring`)
   and its ideal $\ell \mathbb{Z}_{(\ell)}$ (`ModularForm.IsRatIntModZeroAt`), together with
   unit inversion, prime-ideal cancellation, and Cauchy-product power-series cancellation.
2. Modulo-$\ell$ congruences for normalized level-$1$ Eisenstein series at primes $\ell > 3$:
   $E_{\ell - 1} \equiv 1 \pmod{\ell}$ (via von Staudt–Clausen from
   `PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator`) and
   $E_{\ell + 1} \equiv E_2 \pmod{\ell}$ (via a self-contained Voronoi/Faulhaber proof of
   Kummer's congruence $B_{\ell + 1} / (\ell + 1) \equiv B_2 / 2 = 1 / 12 \pmod{\ell}$).
3. Weight-$2$ quasimodular forms: fractional-index vanishing on $\Gamma(N)$ and $\Gamma_1(N)$
   forces a weight-$2$ quasimodular form to be modular, and any $\ell$-integral weight-$2$
   quasimodular form $g + c E_2$ ($g \in M_2(\Gamma_1(N))$, $c \in \mathbb{Q}$) lifts modulo
   $\ell$ to an $\ell$-integral modular form of weight $\ell + 1$ on $\Gamma_1(N \ell^m)$.

## Main declarations

- `ModularForm.ratIntAtPrimeSubring`, `ModularForm.ratIntAtPrimeSubring_def`,
  `ModularForm.mem_ratIntAtPrimeSubring_iff`, `ModularForm.ratCast_mem_ratIntAtPrimeSubring_iff`,
  `ModularForm.intCast_mem_ratIntAtPrimeSubring`, `ModularForm.natCast_mem_ratIntAtPrimeSubring`,
  `ModularForm.inv_mem_ratIntAtPrimeSubring`: the $\ell$-integral rational subring
  $\mathbb{Z}_{(\ell)} \subset \mathbb{C}$ and its unit closure.
- `ModularForm.IsRatIntModZeroAt`, `ModularForm.isRatIntModZeroAt_def`,
  `ModularForm.isRatIntModZeroAt_iff`, `ModularForm.isRatIntModZeroAt_ratCast_iff`,
  `ModularForm.isRatIntModZeroAt_intCast_iff`, `ModularForm.isRatIntModZeroAt_natCast_iff`,
  `ModularForm.isRatIntModZeroAt_zero`, `ModularForm.IsRatIntModZeroAt.mem_ratIntAtPrimeSubring`,
  `ModularForm.isRatIntModZeroAt_iff_inv_mul_mem`, `ModularForm.IsRatIntModZeroAt.add`,
  `ModularForm.IsRatIntModZeroAt.sub`, `ModularForm.IsRatIntModZeroAt.neg`,
  `ModularForm.IsRatIntModZeroAt.mul_left`, `ModularForm.IsRatIntModZeroAt.mul_right`,
  `ModularForm.isRatIntModZeroAt_sum`, `ModularForm.isRatIntModZeroAt_sub_symm`,
  `ModularForm.isRatIntModZeroAt_sub_trans`, `ModularForm.IsRatIntModZeroAt.of_mul`,
  `ModularForm.isRatIntModZeroAt_of_cauchyProd`,
  `ModularForm.ratIntAtPrimeSubring_five_witness_mem`,
  `ModularForm.ratIntAtPrimeSubring_five_witness_notMem`,
  `ModularForm.isRatIntModZeroAt_five_witness`,
  `ModularForm.not_isRatIntModZeroAt_five_witness`: modulo-$\ell$ vanishing ideal API,
  non-vacuity witnesses, and Cauchy-product cancellation.
- `ModularForm.isRatIntModZeroAt_neg_two_mul_div_bernoulli_pred`,
  `ModularForm.qExpansion_E_pred_mem_ratIntAtPrimeSubring`,
  `ModularForm.qExpansion_E_pred_coeff_zero`, `ModularForm.isRatIntModZeroAt_E_pred_coeff`,
  `ModularForm.isRatIntModZeroAt_bernoulli_succ_div_sub_twelfth`,
  `ModularForm.isRatIntModZeroAt_neg_two_mul_div_bernoulli_succ_sub`,
  `ModularForm.sigma_prime_modEq_sigma_one`,
  `ModularForm.qExpansion_E_succ_mem_ratIntAtPrimeSubring`,
  `ModularForm.isRatIntModZeroAt_E_succ_sub_E2`: Kummer and Eisenstein congruences modulo $\ell$.
- `ModularForm.mem_modularForm_of_quasiModular_gamma_of_not_dvd`,
  `ModularForm.mem_modularForm_of_quasiModular_gamma1_of_dvd_coeff_zero`,
  `ModularForm.exists_modularForm_congr_of_quasiModular`: fractional-index vanishing and
  modulo-$\ell$ modular lifts of weight-$2$ quasimodular forms.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Complex Matrix.SpecialLinearGroup ModularGroup EisensteinSeries CongruenceSubgroup
open scoped Manifold MatrixGroups ModularForm ArithmeticFunction.sigma Pointwise

namespace ModularForm

/-! ### 1. Canonical $\ell$-Integral Subring of $\mathbb{C}$ and Modulo-$\ell$ Vanishing -/

section RatIntSubring

/-- The subring $\mathbb{Z}_{(\ell)} \subset \mathbb{C}$ of rational numbers whose reduced
denominator is coprime to $\ell$. -/
def ratIntAtPrimeSubring (ℓ : ℕ) : Subring ℂ where
  carrier := {z : ℂ | ∃ q : ℚ, Nat.Coprime ℓ q.den ∧ (q : ℂ) = z}
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := by rintro z ⟨q, hq, rfl⟩; exact ⟨-q, by simpa using hq, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨q₁, h₁, rfl⟩ ⟨q₂, h₂, rfl⟩
    exact ⟨q₁ + q₂, (h₁.mul_right h₂).of_dvd_right (Rat.add_den_dvd q₁ q₂), by simp⟩
  mul_mem' := by
    rintro z₁ z₂ ⟨q₁, h₁, rfl⟩ ⟨q₂, h₂, rfl⟩
    exact ⟨q₁ * q₂, (h₁.mul_right h₂).of_dvd_right (Rat.mul_den_dvd q₁ q₂), by simp⟩

/-- Explicit carrier description of `ModularForm.ratIntAtPrimeSubring`. -/
theorem ratIntAtPrimeSubring_def (ℓ : ℕ) :
    (ratIntAtPrimeSubring ℓ : Set ℂ) = {z : ℂ | ∃ q : ℚ, Nat.Coprime ℓ q.den ∧ (q : ℂ) = z} :=
  (rfl)

/-- Membership criterion for `ModularForm.ratIntAtPrimeSubring`. -/
@[grind =]
theorem mem_ratIntAtPrimeSubring_iff {ℓ : ℕ} {z : ℂ} :
    z ∈ ratIntAtPrimeSubring ℓ ↔ ∃ q : ℚ, Nat.Coprime ℓ q.den ∧ (q : ℂ) = z := Iff.rfl

/-- A rational number cast to $\mathbb{C}$ lies in `ratIntAtPrimeSubring ℓ` iff its reduced
denominator is coprime to $\ell$. -/
@[simp, grind =]
theorem ratCast_mem_ratIntAtPrimeSubring_iff {ℓ : ℕ} {q : ℚ} :
    (q : ℂ) ∈ ratIntAtPrimeSubring ℓ ↔ Nat.Coprime ℓ q.den :=
  ⟨fun ⟨_, hq', heq⟩ ↦ by rwa [← Rat.cast_injective heq], fun h ↦ ⟨q, h, rfl⟩⟩

/-- Every integer lies in `ratIntAtPrimeSubring ℓ`. -/
theorem intCast_mem_ratIntAtPrimeSubring (ℓ : ℕ) (m : ℤ) :
    (m : ℂ) ∈ ratIntAtPrimeSubring ℓ := ⟨(m : ℚ), by simp, by simp⟩

/-- Every natural number lies in `ratIntAtPrimeSubring ℓ`. -/
theorem natCast_mem_ratIntAtPrimeSubring (ℓ : ℕ) (n : ℕ) :
    (n : ℂ) ∈ ratIntAtPrimeSubring ℓ := ⟨(n : ℚ), by simp, by simp⟩

/-- Predicate asserting $z \in \ell \mathbb{Z}_{(\ell)} \subset \mathbb{C}$, i.e., $z$ is a
rational number whose reduced denominator is coprime to $\ell$ and whose numerator is divisible
by $\ell$. -/
def IsRatIntModZeroAt (ℓ : ℕ) (z : ℂ) : Prop :=
  ∃ q : ℚ, Nat.Coprime ℓ q.den ∧ (ℓ : ℤ) ∣ q.num ∧ (q : ℂ) = z

/-- Definitional unfolding of `ModularForm.IsRatIntModZeroAt`. -/
theorem isRatIntModZeroAt_def (ℓ : ℕ) (z : ℂ) :
    IsRatIntModZeroAt ℓ z =
      (∃ q : ℚ, Nat.Coprime ℓ q.den ∧ (ℓ : ℤ) ∣ q.num ∧ (q : ℂ) = z) := (rfl)

/-- Unfolded equivalence characterizing `ModularForm.IsRatIntModZeroAt`. -/
@[grind =]
theorem isRatIntModZeroAt_iff {ℓ : ℕ} {z : ℂ} :
    IsRatIntModZeroAt ℓ z ↔ ∃ q : ℚ, Nat.Coprime ℓ q.den ∧ (ℓ : ℤ) ∣ q.num ∧ (q : ℂ) = z :=
  Iff.rfl

/-- Characterization of `ModularForm.IsRatIntModZeroAt` on rational numbers cast to $\mathbb{C}$. -/
@[simp, grind =]
theorem isRatIntModZeroAt_ratCast_iff {ℓ : ℕ} {q : ℚ} :
    IsRatIntModZeroAt ℓ (q : ℂ) ↔ Nat.Coprime ℓ q.den ∧ (ℓ : ℤ) ∣ q.num :=
  ⟨fun ⟨q', hcop, hdvd, heq⟩ ↦ by rw [← Rat.cast_injective heq]; exact ⟨hcop, hdvd⟩,
    fun ⟨hcop, hdvd⟩ ↦ ⟨q, hcop, hdvd, rfl⟩⟩

/-- Characterization of `ModularForm.IsRatIntModZeroAt` on integers cast to $\mathbb{C}$. -/
@[simp, grind =]
theorem isRatIntModZeroAt_intCast_iff {ℓ : ℕ} {m : ℤ} :
    IsRatIntModZeroAt ℓ (m : ℂ) ↔ (ℓ : ℤ) ∣ m := by
  have hcast : ((m : ℚ) : ℂ) = (m : ℂ) := by simp
  rw [← hcast, isRatIntModZeroAt_ratCast_iff]; simp

/-- Characterization of `ModularForm.IsRatIntModZeroAt` on natural numbers cast to $\mathbb{C}$. -/
@[simp, grind =]
theorem isRatIntModZeroAt_natCast_iff {ℓ : ℕ} {n : ℕ} :
    IsRatIntModZeroAt ℓ (n : ℂ) ↔ ℓ ∣ n := by
  have hcast : (((n : ℤ) : ℂ)) = (n : ℂ) := by simp
  rw [← hcast, isRatIntModZeroAt_intCast_iff, Int.natCast_dvd_natCast]

/-- Zero vanishes modulo $\ell$ in $\mathbb{Z}_{(\ell)}$. -/
@[simp]
theorem isRatIntModZeroAt_zero (ℓ : ℕ) : IsRatIntModZeroAt ℓ 0 :=
  ⟨0, by simp, by simp, by simp⟩

/-- Every element satisfying `IsRatIntModZeroAt ℓ` lies in `ratIntAtPrimeSubring ℓ`. -/
theorem IsRatIntModZeroAt.mem_ratIntAtPrimeSubring {ℓ : ℕ} {z : ℂ}
    (hz : IsRatIntModZeroAt ℓ z) : z ∈ ratIntAtPrimeSubring ℓ := by
  obtain ⟨q, hcop, -, rfl⟩ := hz; exact ⟨q, hcop, rfl⟩

private lemma isRatIntModZeroAt_zero_level_iff {z : ℂ} :
    IsRatIntModZeroAt 0 z ↔ z = 0 := by
  constructor
  · rintro ⟨q, -, h0, rfl⟩
    rw [Nat.cast_zero, zero_dvd_iff, Rat.num_eq_zero] at h0
    simp [h0]
  · rintro rfl
    exact isRatIntModZeroAt_zero 0

/-- For $\ell \ne 0$, $z \in \ell \mathbb{Z}_{(\ell)}$ iff $\ell^{-1} z \in \mathbb{Z}_{(\ell)}$. -/
theorem isRatIntModZeroAt_iff_inv_mul_mem {ℓ : ℕ} (hℓ : ℓ ≠ 0) {z : ℂ} :
    IsRatIntModZeroAt ℓ z ↔ ((ℓ : ℂ)⁻¹ * z) ∈ ratIntAtPrimeSubring ℓ := by
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  constructor
  · rintro ⟨q, hcop, ⟨k, hk⟩, rfl⟩
    let r : ℚ := (k : ℚ) * (q.den : ℚ)⁻¹
    have hr_eq : r = (ℓ : ℚ)⁻¹ * q := by
      have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hq, hk]; dsimp only [r]; push_cast; field_simp [hℓQ]
    have hr_den : r.den ∣ q.den := by
      simpa [r, Rat.inv_natCast_den_of_pos q.den_pos] using Rat.mul_den_dvd (k : ℚ) (q.den : ℚ)⁻¹
    refine ⟨r, hcop.of_dvd_right hr_den, ?_⟩
    rw [hr_eq]; push_cast; rfl
  · rintro ⟨r, hcop, hr⟩
    let q : ℚ := (ℓ : ℚ) * r
    have hq_cop : Nat.Coprime ℓ q.den :=
      hcop.of_dvd_right (by simpa [q] using Rat.mul_den_dvd (ℓ : ℚ) r)
    have hcross : q.num * (r.den : ℤ) = (ℓ : ℤ) * r.num * (q.den : ℤ) := by
      refine Int.cast_injective (α := ℚ) ?_
      have hmul : (q.num : ℚ) / (q.den : ℚ) = (ℓ : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by
        rw [Rat.num_div_den, Rat.num_div_den]
      have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hrd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      push_cast; field_simp [hqd, hrd] at hmul ⊢; linarith
    have hq_dvd : (ℓ : ℤ) ∣ q.num :=
      (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right
        (hcross ▸ ⟨r.num * (q.den : ℤ), by ring⟩)
    exact ⟨q, hq_cop, hq_dvd, by simp [q, hr, mul_inv_cancel_left₀ hℓC]⟩

/-- Closure of `IsRatIntModZeroAt ℓ` under addition. -/
theorem IsRatIntModZeroAt.add {ℓ : ℕ} {z₁ z₂ : ℂ}
    (h₁ : IsRatIntModZeroAt ℓ z₁) (h₂ : IsRatIntModZeroAt ℓ z₂) :
    IsRatIntModZeroAt ℓ (z₁ + z₂) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [isRatIntModZeroAt_zero_level_iff] at h₁ h₂ ⊢; simp [h₁, h₂]
  · rw [isRatIntModZeroAt_iff_inv_mul_mem hℓ] at h₁ h₂ ⊢; rw [mul_add]; exact add_mem h₁ h₂

/-- Closure of `IsRatIntModZeroAt ℓ` under subtraction. -/
theorem IsRatIntModZeroAt.sub {ℓ : ℕ} {z₁ z₂ : ℂ}
    (h₁ : IsRatIntModZeroAt ℓ z₁) (h₂ : IsRatIntModZeroAt ℓ z₂) :
    IsRatIntModZeroAt ℓ (z₁ - z₂) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [isRatIntModZeroAt_zero_level_iff] at h₁ h₂ ⊢; simp [h₁, h₂]
  · rw [isRatIntModZeroAt_iff_inv_mul_mem hℓ] at h₁ h₂ ⊢; rw [mul_sub]; exact sub_mem h₁ h₂

/-- Closure of `IsRatIntModZeroAt ℓ` under negation. -/
theorem IsRatIntModZeroAt.neg {ℓ : ℕ} {z : ℂ} (hz : IsRatIntModZeroAt ℓ z) :
    IsRatIntModZeroAt ℓ (-z) := by simpa using (isRatIntModZeroAt_zero ℓ).sub hz

/-- Ideal absorption on the left by `ratIntAtPrimeSubring ℓ`. -/
theorem IsRatIntModZeroAt.mul_left {ℓ : ℕ} {z w : ℂ}
    (hz : IsRatIntModZeroAt ℓ z) (hw : w ∈ ratIntAtPrimeSubring ℓ) :
    IsRatIntModZeroAt ℓ (w * z) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [isRatIntModZeroAt_zero_level_iff] at hz ⊢; simp [hz]
  · rw [isRatIntModZeroAt_iff_inv_mul_mem hℓ] at hz ⊢; rw [mul_left_comm]; exact mul_mem hw hz

/-- Ideal absorption on the right by `ratIntAtPrimeSubring ℓ`. -/
theorem IsRatIntModZeroAt.mul_right {ℓ : ℕ} {z w : ℂ}
    (hz : IsRatIntModZeroAt ℓ z) (hw : w ∈ ratIntAtPrimeSubring ℓ) :
    IsRatIntModZeroAt ℓ (z * w) := by rw [mul_comm]; exact hz.mul_left hw

/-- Finite sums preserve `IsRatIntModZeroAt ℓ`. -/
theorem isRatIntModZeroAt_sum {ι : Type*} {s : Finset ι} {ℓ : ℕ} {f : ι → ℂ}
    (hf : ∀ i ∈ s, IsRatIntModZeroAt ℓ (f i)) :
    IsRatIntModZeroAt ℓ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Symmetry of the modulo-$\ell$ congruence relation `IsRatIntModZeroAt ℓ (a - b)`. -/
theorem isRatIntModZeroAt_sub_symm {ℓ : ℕ} {a b : ℂ}
    (h : IsRatIntModZeroAt ℓ (a - b)) : IsRatIntModZeroAt ℓ (b - a) := by
  simpa [neg_sub] using h.neg

/-- Transitivity of the modulo-$\ell$ congruence relation `IsRatIntModZeroAt ℓ (a - b)`. -/
theorem isRatIntModZeroAt_sub_trans {ℓ : ℕ} {a b c : ℂ}
    (hab : IsRatIntModZeroAt ℓ (a - b)) (hbc : IsRatIntModZeroAt ℓ (b - c)) :
    IsRatIntModZeroAt ℓ (a - c) := by
  simpa [sub_add_sub_cancel] using hab.add hbc

/-- Units of the local ring $\mathbb{Z}_{(\ell)}$: for prime $\ell$, every element of
`ratIntAtPrimeSubring ℓ` not vanishing modulo $\ell$ has its inverse in
`ratIntAtPrimeSubring ℓ`. -/
theorem inv_mem_ratIntAtPrimeSubring {ℓ : ℕ} (hℓ : ℓ.Prime) {z : ℂ}
    (hz : z ∈ ratIntAtPrimeSubring ℓ) (hnot : ¬ IsRatIntModZeroAt ℓ z) :
    z⁻¹ ∈ ratIntAtPrimeSubring ℓ := by
  obtain ⟨q, hcop, rfl⟩ := hz
  have hndvd : ¬ (ℓ : ℤ) ∣ q.num := fun hd ↦ hnot ⟨q, hcop, hd, rfl⟩
  have hcop_num : Nat.Coprime ℓ q.num.natAbs :=
    hℓ.coprime_iff_not_dvd.mpr fun h ↦ hndvd (Int.natCast_dvd.mpr h)
  have hq_inv : q⁻¹ = Rat.divInt (q.den : ℤ) q.num := by
    rw [Rat.divInt_eq_div, inv_eq_one_div]
    nth_rw 1 [← Rat.num_div_den q]
    rw [one_div_div, Int.cast_natCast]
  have hden_dvd : (q⁻¹).den ∣ q.num.natAbs :=
    Int.natCast_dvd.mp (hq_inv ▸ Rat.den_dvd (q.den : ℤ) q.num)
  exact ⟨q⁻¹, hcop_num.of_dvd_right hden_dvd, by simp⟩

/-- Prime ideal property: for prime $\ell$, if $x \in \mathbb{Z}_{(\ell)}$ and
$xy \in \ell \mathbb{Z}_{(\ell)}$, then $x \in \ell \mathbb{Z}_{(\ell)}$ or
$y \in \ell \mathbb{Z}_{(\ell)}$. -/
theorem IsRatIntModZeroAt.of_mul {ℓ : ℕ} (hℓ : ℓ.Prime) {x y : ℂ}
    (hx : x ∈ ratIntAtPrimeSubring ℓ) (hxy : IsRatIntModZeroAt ℓ (x * y)) :
    IsRatIntModZeroAt ℓ x ∨ IsRatIntModZeroAt ℓ y := by
  by_cases hxm : IsRatIntModZeroAt ℓ x
  · exact Or.inl hxm
  · right
    have hx_ne : x ≠ 0 := fun h0 ↦ hxm (h0 ▸ isRatIntModZeroAt_zero ℓ)
    have hxinv : x⁻¹ ∈ ratIntAtPrimeSubring ℓ := inv_mem_ratIntAtPrimeSubring hℓ hx hxm
    simpa [inv_mul_cancel_left₀ hx_ne] using hxy.mul_left hxinv

/-- Cauchy-product cancellation modulo a prime $\ell$: if $A, B : \mathbb{N} \to
\mathbb{Z}_{(\ell)}$ have $B_0 \not\equiv 0 \pmod{\ell}$ and every Cauchy product coefficient
$\sum_{k=0}^n A_k B_{n-k}$ vanishes modulo $\ell$, then every $A_n$ vanishes modulo $\ell$. -/
theorem isRatIntModZeroAt_of_cauchyProd {ℓ : ℕ} (hℓ : ℓ.Prime) {A B : ℕ → ℂ}
    (hA : ∀ n, A n ∈ ratIntAtPrimeSubring ℓ) (hB : ∀ n, B n ∈ ratIntAtPrimeSubring ℓ)
    (hB0 : ¬ IsRatIntModZeroAt ℓ (B 0))
    (hprod : ∀ n, IsRatIntModZeroAt ℓ (∑ k ∈ Finset.range (n + 1), A k * B (n - k))) :
    ∀ n, IsRatIntModZeroAt ℓ (A n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hfull := hprod n
    rw [Finset.sum_range_succ, Nat.sub_self] at hfull
    have hpref : IsRatIntModZeroAt ℓ (∑ k ∈ Finset.range n, A k * B (n - k)) :=
      isRatIntModZeroAt_sum fun k hk ↦
        (ih k (Finset.mem_range.mp hk)).mul_right (hB (n - k))
    have hlast : IsRatIntModZeroAt ℓ (A n * B 0) := by
      simpa [add_sub_cancel_left] using hfull.sub hpref
    exact (hlast.of_mul hℓ (hA n)).resolve_right hB0

/-- Non-vacuity positive witness: $1/2 \in \mathbb{Z}_{(5)}$. -/
theorem ratIntAtPrimeSubring_five_witness_mem :
    ((1 / 2 : ℚ) : ℂ) ∈ ratIntAtPrimeSubring 5 := by
  rw [ratCast_mem_ratIntAtPrimeSubring_iff]; norm_num

/-- Non-vacuity negative witness: $1/5 \notin \mathbb{Z}_{(5)}$. -/
theorem ratIntAtPrimeSubring_five_witness_notMem :
    ((1 / 5 : ℚ) : ℂ) ∉ ratIntAtPrimeSubring 5 := by
  rw [ratCast_mem_ratIntAtPrimeSubring_iff]; norm_num

/-- Non-vacuity positive witness: $5/2 \in 5 \mathbb{Z}_{(5)}$. -/
theorem isRatIntModZeroAt_five_witness :
    IsRatIntModZeroAt 5 ((5 / 2 : ℚ) : ℂ) := by
  rw [isRatIntModZeroAt_ratCast_iff]; norm_num

/-- Non-vacuity negative witness: $1/2 \notin 5 \mathbb{Z}_{(5)}$. -/
theorem not_isRatIntModZeroAt_five_witness :
    ¬ IsRatIntModZeroAt 5 ((1 / 2 : ℚ) : ℂ) := by
  rw [isRatIntModZeroAt_ratCast_iff]; norm_num

end RatIntSubring

/-! ### 2. Modulo-$\ell$ Eisenstein Series Congruences for Prime $\ell > 3$ -/

section EisensteinCongruences

private lemma ratCast_div_intCast_mem_ratIntAtPrimeSubring {ℓ : ℕ} {a b : ℤ}
    (hcop : Nat.Coprime ℓ b.natAbs) :
    (((a : ℚ) / (b : ℚ) : ℚ) : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
  rw [ratCast_mem_ratIntAtPrimeSubring_iff]
  have hdvd : ((a : ℚ) / (b : ℚ)).den ∣ b.natAbs :=
    Int.natCast_dvd.mp ((Rat.divInt_eq_div a b).symm ▸ Rat.den_dvd a b)
  exact hcop.of_dvd_right hdvd

private lemma isRatIntModZeroAt_ratCast_div_intCast {ℓ : ℕ} {a b : ℤ}
    (hb : b ≠ 0) (hcop : Nat.Coprime ℓ b.natAbs) (ha : (ℓ : ℤ) ∣ a) :
    IsRatIntModZeroAt ℓ (((a : ℚ) / (b : ℚ) : ℚ) : ℂ) := by
  obtain ⟨k, rfl⟩ := ha
  have hmul : (((((ℓ : ℤ) * k : ℤ) : ℚ) / (b : ℚ) : ℚ) : ℂ) =
      (ℓ : ℂ) * (((k : ℚ) / (b : ℚ) : ℚ) : ℂ) := by
    have hbC : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
    push_cast; field_simp [hbC]
  rw [hmul]
  exact (isRatIntModZeroAt_natCast_iff.mpr dvd_rfl).mul_right
    (ratCast_div_intCast_mem_ratIntAtPrimeSubring hcop)

private lemma even_sub_one_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) : Even (ℓ - 1) := by
  obtain ⟨k, hk⟩ := hℓ.odd_of_ne_two (by omega); exact ⟨k, by omega⟩

private lemma even_add_one_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) : Even (ℓ + 1) := by
  obtain ⟨k, hk⟩ := hℓ.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩

/-- For every prime $\ell > 3$, the Eisenstein coefficient $-2(\ell - 1) / B_{\ell - 1}$ lies in
$\ell \mathbb{Z}_{(\ell)}$. -/
theorem isRatIntModZeroAt_neg_two_mul_div_bernoulli_pred {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) :
    IsRatIntModZeroAt ℓ (((-2 * ((ℓ - 1 : ℕ) : ℚ) / bernoulli (ℓ - 1) : ℚ) : ℂ)) := by
  obtain ⟨k, hk_eq⟩ := even_sub_one_of_prime hℓ h3
  have hk_two : ℓ - 1 = 2 * k := by omega
  have hden : ℓ ∣ (bernoulli (ℓ - 1)).den :=
    hk_two ▸ (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hℓ (by omega)).mpr (by rw [← hk_two])
  have hnum_ne : (bernoulli (ℓ - 1)).num ≠ 0 :=
    Rat.num_ne_zero.mpr (hk_two ▸ Bernoulli.bernoulli_two_mul_ne_zero k)
  have hcop : Nat.Coprime ℓ (bernoulli (ℓ - 1)).num.natAbs :=
    (bernoulli (ℓ - 1)).reduced.symm.of_dvd_left hden
  have hfrac : (-2 * ((ℓ - 1 : ℕ) : ℚ) / bernoulli (ℓ - 1)) =
      (((-2 * ((ℓ - 1 : ℕ) : ℤ) * ((bernoulli (ℓ - 1)).den : ℤ) : ℤ) : ℚ) /
        (((bernoulli (ℓ - 1)).num : ℤ) : ℚ)) := by
    conv_lhs => rw [← Rat.num_div_den (bernoulli (ℓ - 1))]
    have hnumQ : ((bernoulli (ℓ - 1)).num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum_ne
    have hdenQ : ((bernoulli (ℓ - 1)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli _).den_nz
    push_cast; field_simp [hnumQ, hdenQ]
  rw [hfrac]
  exact isRatIntModZeroAt_ratCast_div_intCast hnum_ne hcop
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hden) _)

/-- The constant coefficient of $E_{\ell - 1}$ equals $1$ for every prime $\ell > 3$. -/
theorem qExpansion_E_pred_coeff_zero {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) (hk : 3 ≤ ℓ - 1) :
    (UpperHalfPlane.qExpansion 1 (E hk)).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero hk (even_sub_one_of_prime hℓ h3)

/-- For every prime $\ell > 3$ and $n \ge 1$, the $n$-th $q$-expansion coefficient of
$E_{\ell - 1}$ vanishes modulo $\ell$ in $\mathbb{Z}_{(\ell)}$. -/
theorem isRatIntModZeroAt_E_pred_coeff {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) (hk : 3 ≤ ℓ - 1)
    {n : ℕ} (hn : 1 ≤ n) :
    IsRatIntModZeroAt ℓ ((UpperHalfPlane.qExpansion 1 (E hk)).coeff n) := by
  rw [EisensteinSeries.E_qExpansion_coeff hk (even_sub_one_of_prime hℓ h3) n,
    ite_eq_right (by omega : n ≠ 0)]
  have hcast : -(2 * ((ℓ - 1 : ℕ) : ℂ) / (bernoulli (ℓ - 1) : ℂ)) =
      (((-2 * ((ℓ - 1 : ℕ) : ℚ) / bernoulli (ℓ - 1) : ℚ) : ℂ)) := by push_cast; ring
  rw [hcast]
  exact (isRatIntModZeroAt_neg_two_mul_div_bernoulli_pred hℓ h3).mul_right
    (natCast_mem_ratIntAtPrimeSubring ℓ _)

/-- For every prime $\ell > 3$, every $q$-expansion coefficient of $E_{\ell - 1}$ lies in
$\mathbb{Z}_{(\ell)}$. -/
theorem qExpansion_E_pred_mem_ratIntAtPrimeSubring {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ)
    (hk : 3 ≤ ℓ - 1) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (E hk)).coeff n ∈ ratIntAtPrimeSubring ℓ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [qExpansion_E_pred_coeff_zero hℓ h3 hk]; exact one_mem _
  · exact (isRatIntModZeroAt_E_pred_coeff hℓ h3 hk hn).mem_ratIntAtPrimeSubring

private lemma sq_dvd_add_mul_pow_sub (r q ℓ n : ℕ) :
    ((ℓ : ℤ) ^ 2) ∣ ((r + ℓ * q : ℤ) ^ (n + 1) -
      ((r : ℤ) ^ (n + 1) + ((n + 1 : ℕ) : ℤ) * ℓ * q * (r : ℤ) ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨((n + 1 : ℕ) : ℤ) * (q : ℤ) ^ 2 * (r : ℤ) ^ n + t * (r + ℓ * q), ?_⟩
    push_cast at ht ⊢
    have hpow : (r + (ℓ : ℤ) * q) ^ (n + 1) =
        (r : ℤ) ^ (n + 1) + ((n : ℤ) + 1) * ℓ * q * (r : ℤ) ^ n + (ℓ : ℤ) ^ 2 * t := by
      linarith
    rw [pow_succ, hpow]; ring

private lemma sum_range_two_mul_mod_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) (m : ℕ) :
    ∑ j ∈ Finset.range ℓ, (((2 * j) % ℓ : ℕ) : ℤ) ^ m =
      ∑ j ∈ Finset.range ℓ, (j : ℤ) ^ m := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have h2ne : (2 : ZMod ℓ) ≠ 0 := fun h2 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2))
    omega
  have hinj : Set.InjOn (fun j ↦ (2 * j) % ℓ) (Finset.range ℓ) := by
    intro a ha b hb hab
    have hZ : ((2 : ZMod ℓ) * (a : ZMod ℓ)) = (2 : ZMod ℓ) * (b : ZMod ℓ) := by
      simpa [ZMod.natCast_mod] using congrArg (Nat.cast (R := ZMod ℓ)) hab
    have hval := congrArg ZMod.val (mul_left_cancel₀ h2ne hZ)
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hval
  have himg : (Finset.range ℓ).image (fun j ↦ (2 * j) % ℓ) = Finset.range ℓ :=
    Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Nat.mod_lt _ hℓ.pos))
      (by rw [Finset.card_image_of_injOn hinj])
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)]

private lemma voronoi_power_sum_congr {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) (n : ℕ) :
    IsRatIntModZeroAt ℓ
      ((((((2 : ℚ) ^ (n + 1) - 1) * ((∑ j ∈ Finset.range ℓ, (j : ℚ) ^ (n + 1)) / (ℓ : ℚ)) -
        ((n + 1 : ℕ) : ℚ) *
          (∑ j ∈ Finset.range ℓ,
            (((2 * j) / ℓ : ℕ) : ℚ) * (((2 * j) % ℓ : ℕ) : ℚ) ^ n)) : ℚ) : ℂ)) := by
  have hdvd_sum : ((ℓ : ℤ) ^ 2) ∣ ∑ j ∈ Finset.range ℓ,
      (((((2 * j) % ℓ : ℕ) : ℤ) + (ℓ : ℤ) * (((2 * j) / ℓ : ℕ) : ℤ)) ^ (n + 1) -
        ((((2 * j) % ℓ : ℕ) : ℤ) ^ (n + 1) +
          ((n + 1 : ℕ) : ℤ) * ℓ * (((2 * j) / ℓ : ℕ) : ℤ) *
            (((2 * j) % ℓ : ℕ) : ℤ) ^ n)) :=
    Finset.dvd_sum fun j _ ↦ sq_dvd_add_mul_pow_sub ((2 * j) % ℓ) ((2 * j) / ℓ) ℓ n
  have hsum_eq :
      ∑ j ∈ Finset.range ℓ,
        (((((2 * j) % ℓ : ℕ) : ℤ) + (ℓ : ℤ) * (((2 * j) / ℓ : ℕ) : ℤ)) ^ (n + 1) -
          ((((2 * j) % ℓ : ℕ) : ℤ) ^ (n + 1) +
            ((n + 1 : ℕ) : ℤ) * ℓ * (((2 * j) / ℓ : ℕ) : ℤ) *
              (((2 * j) % ℓ : ℕ) : ℤ) ^ n)) =
      ((2 : ℤ) ^ (n + 1) - 1) * (∑ j ∈ Finset.range ℓ, (j : ℤ) ^ (n + 1)) -
        ((n + 1 : ℕ) : ℤ) * ℓ *
          (∑ j ∈ Finset.range ℓ, (((2 * j) / ℓ : ℕ) : ℤ) * (((2 * j) % ℓ : ℕ) : ℤ) ^ n) := by
    have hsplit (j : ℕ) :
        (((2 * j) % ℓ : ℕ) : ℤ) + (ℓ : ℤ) * (((2 * j) / ℓ : ℕ) : ℤ) = (2 : ℤ) * (j : ℤ) := by
      exact_mod_cast Nat.mod_add_div (2 * j) ℓ
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_pow,
      ← Finset.mul_sum, sum_range_two_mul_mod_pow hℓ h3 (n + 1)]
    have hpull :
        ∑ j ∈ Finset.range ℓ,
          ((n + 1 : ℕ) : ℤ) * (ℓ : ℤ) * (((2 * j) / ℓ : ℕ) : ℤ) *
            (((2 * j) % ℓ : ℕ) : ℤ) ^ n =
        ((n + 1 : ℕ) : ℤ) * (ℓ : ℤ) *
          ∑ j ∈ Finset.range ℓ, (((2 * j) / ℓ : ℕ) : ℤ) * (((2 * j) % ℓ : ℕ) : ℤ) ^ n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]; ring
  obtain ⟨K, hK⟩ := hsum_eq ▸ hdvd_sum
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hK' : ((2 : ℚ) ^ (n + 1) - 1) * (∑ j ∈ Finset.range ℓ, (j : ℚ) ^ (n + 1)) -
      ((n + 1 : ℕ) : ℚ) * (ℓ : ℚ) *
        (∑ j ∈ Finset.range ℓ, (((2 * j) / ℓ : ℕ) : ℚ) * (((2 * j) % ℓ : ℕ) : ℚ) ^ n) =
      (ℓ : ℚ) ^ 2 * (K : ℚ) := by
    have hK0 := congrArg (Int.cast : ℤ → ℚ) hK
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one] at hK0
    exact hK0
  have hKQ :
      (((2 : ℚ) ^ (n + 1) - 1) * ((∑ j ∈ Finset.range ℓ, (j : ℚ) ^ (n + 1)) / (ℓ : ℚ)) -
        ((n + 1 : ℕ) : ℚ) *
          (∑ j ∈ Finset.range ℓ,
            (((2 * j) / ℓ : ℕ) : ℚ) * (((2 * j) % ℓ : ℕ) : ℚ) ^ n)) =
      (ℓ : ℚ) * (K : ℚ) := by field_simp [hℓQ]; linarith
  rw [hKQ]
  have hcast : (((ℓ : ℚ) * (K : ℚ) : ℚ) : ℂ) = (((ℓ : ℤ) * K : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast, isRatIntModZeroAt_intCast_iff]; exact dvd_mul_right _ _

private lemma faulhaber_succ_congr_bernoulli {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) :
    IsRatIntModZeroAt ℓ
      ((((∑ j ∈ Finset.range ℓ, (j : ℚ) ^ (ℓ + 1)) / (ℓ : ℚ) - bernoulli (ℓ + 1) : ℚ) : ℂ)) := by
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓ2Q : ((ℓ + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfaul : (∑ j ∈ Finset.range ℓ, (j : ℚ) ^ (ℓ + 1)) / (ℓ : ℚ) - bernoulli (ℓ + 1) =
      ∑ i ∈ Finset.range (ℓ + 1),
        bernoulli i * (ℓ : ℚ) ^ (ℓ + 1 - i) * (((ℓ + 2).choose i : ℚ) / ((ℓ + 2 : ℕ) : ℚ)) := by
    rw [sum_range_pow ℓ (ℓ + 1), Finset.sum_range_succ, Nat.choose_succ_self_right,
      show ℓ + 1 + 1 - (ℓ + 1) = 1 by omega, pow_one,
      show ((ℓ + 1 : ℕ) : ℚ) + 1 = ((ℓ + 2 : ℕ) : ℚ) by push_cast; ring,
      show (ℓ + 1 + 1 : ℕ) = ℓ + 2 by omega]
    have hlast : bernoulli (ℓ + 1) * ((ℓ + 2 : ℕ) : ℚ) * (ℓ : ℚ) / ((ℓ + 2 : ℕ) : ℚ) =
        bernoulli (ℓ + 1) * (ℓ : ℚ) := by
      rw [mul_assoc, mul_comm ((ℓ + 2 : ℕ) : ℚ) (ℓ : ℚ), ← mul_assoc, mul_div_cancel_right₀ _ hℓ2Q]
    rw [hlast, add_div, mul_div_cancel_right₀ _ hℓQ, add_sub_cancel_right, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < ℓ + 1 := Finset.mem_range.mp hi
    rw [show ℓ + 2 - i = (ℓ + 1 - i) + 1 by omega, pow_succ]
    field_simp [hℓQ]
  rw [hfaul, Rat.cast_sum]
  have hcop_l2 : Nat.Coprime ℓ (((ℓ + 2 : ℕ) : ℤ).natAbs) := by
    rw [Int.natAbs_natCast]
    exact hℓ.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right dvd_rfl).mp hd); omega
  refine isRatIntModZeroAt_sum fun i hi ↦ ?_
  have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hbin : ((((ℓ + 2).choose i : ℚ) / ((ℓ + 2 : ℕ) : ℚ) : ℚ) : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
    simpa using ratCast_div_intCast_mem_ratIntAtPrimeSubring
      (a := ((ℓ + 2).choose i : ℤ)) (b := ((ℓ + 2 : ℕ) : ℤ)) hcop_l2
  rw [Rat.cast_mul]
  refine IsRatIntModZeroAt.mul_right ?_ hbin
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [bernoulli_zero, one_mul, Nat.sub_zero, Rat.cast_pow, Rat.cast_natCast, pow_succ, mul_comm]
    exact (isRatIntModZeroAt_natCast_iff.mpr dvd_rfl).mul_right
      (pow_mem (natCast_mem_ratIntAtPrimeSubring ℓ ℓ) _)
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [bernoulli_one, show ℓ + 1 - 1 = ℓ by omega, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    have hcop2 : Nat.Coprime ℓ ((2 : ℤ).natAbs) :=
      hℓ.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
    have hB1 : ((-1 / 2 : ℚ) : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
      simpa using ratCast_div_intCast_mem_ratIntAtPrimeSubring (a := -1) (b := 2) hcop2
    have hℓpow : IsRatIntModZeroAt ℓ ((ℓ : ℂ) ^ ℓ) := by
      have heq : (ℓ : ℂ) ^ ℓ = (ℓ : ℂ) * (ℓ : ℂ) ^ (ℓ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hℓ.pos]
      rw [heq]
      exact (isRatIntModZeroAt_natCast_iff.mpr dvd_rfl).mul_right
        (pow_mem (natCast_mem_ratIntAtPrimeSubring ℓ ℓ) _)
    exact hℓpow.mul_left hB1
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | hodd
  · have hm_two : i = 2 * m := by omega
    by_cases hi_pred : i = ℓ - 1
    · rw [hi_pred, show ℓ + 1 - (ℓ - 1) = 2 by omega]
      have hsq : Squarefree (bernoulli (ℓ - 1)).den :=
        (hi_pred ▸ hm_two) ▸ Bernoulli.squarefree_den_bernoulli_two_mul m
      obtain ⟨d, hd⟩ : ℓ ∣ (bernoulli (ℓ - 1)).den :=
        (hi_pred ▸ hm_two) ▸ (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hℓ (by omega)).mpr
          (by rw [← hm_two, hi_pred])
      have hndvd_d : ¬ ℓ ∣ d := fun hld ↦
        hℓ.not_isUnit (hsq ℓ (hd ▸ mul_dvd_mul_left ℓ hld))
      have hd_ne : (d : ℤ) ≠ 0 := fun hd0 ↦
        (bernoulli (ℓ - 1)).den_nz (by rw [hd, Int.natCast_eq_zero.mp hd0, mul_zero])
      have heq : bernoulli (ℓ - 1) * (ℓ : ℚ) ^ 2 =
          (((ℓ : ℤ) * (bernoulli (ℓ - 1)).num : ℤ) : ℚ) / ((d : ℤ) : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den (bernoulli (ℓ - 1)), hd]
        have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd_ne
        push_cast; field_simp [hℓQ, hdQ]
      rw [heq]
      exact isRatIntModZeroAt_ratCast_div_intCast hd_ne
        (by rw [Int.natAbs_natCast]; exact hℓ.coprime_iff_not_dvd.mpr hndvd_d) (dvd_mul_right _ _)
    · have hnot_dvd : ¬ (ℓ - 1) ∣ 2 * m := fun hd ↦ by
        have hle := Nat.le_of_dvd (by omega) hd
        obtain ⟨r, hr⟩ := hℓ.odd_of_ne_two (by omega); omega
      have hB_mem : (bernoulli i : ℂ) ∈ ratIntAtPrimeSubring ℓ :=
        ratCast_mem_ratIntAtPrimeSubring_iff.mpr (hℓ.coprime_iff_not_dvd.mpr
          (hm_two ▸ mt (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hℓ (by omega)).mp hnot_dvd))
      have hpow_mod : IsRatIntModZeroAt ℓ (((ℓ : ℚ) ^ (ℓ + 1 - i) : ℚ) : ℂ) := by
        rw [show ℓ + 1 - i = (ℓ - i) + 1 by omega, pow_succ, Rat.cast_mul, Rat.cast_pow,
          Rat.cast_natCast, mul_comm]
        exact (isRatIntModZeroAt_natCast_iff.mpr dvd_rfl).mul_right
          (pow_mem (natCast_mem_ratIntAtPrimeSubring ℓ ℓ) _)
      rw [Rat.cast_mul]; exact hpow_mod.mul_left hB_mem
  · rw [bernoulli_eq_zero_of_odd hodd (by omega), zero_mul, Rat.cast_zero]
    exact isRatIntModZeroAt_zero ℓ

private lemma coprime_prime_gt_three {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) {n : ℕ}
    (hn : n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 12) : Nat.Coprime ℓ ((n : ℤ).natAbs) := by
  rw [Int.natAbs_natCast]
  have h2 : Nat.Coprime ℓ 2 :=
    hℓ.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have h3' : Nat.Coprime ℓ 3 :=
    hℓ.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  rcases hn with rfl | rfl | rfl | rfl
  · exact h2
  · exact h3'
  · exact h2.mul_right h3'
  · exact (h2.mul_right h2).mul_right h3'

/-- **Kummer's congruence for $k = 2$**: for every prime $\ell > 3$,
$B_{\ell + 1} / (\ell + 1) \equiv 1 / 12 \pmod{\ell}$ in $\mathbb{Z}_{(\ell)}$. -/
theorem isRatIntModZeroAt_bernoulli_succ_div_sub_twelfth {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) :
    IsRatIntModZeroAt ℓ
      (((bernoulli (ℓ + 1) / ((ℓ + 1 : ℕ) : ℚ) - (1 / 12 : ℚ) : ℚ) : ℂ)) := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  let S₂ : ℚ := ∑ j ∈ Finset.range ℓ, (j : ℚ) ^ 2
  let Sℓ : ℚ := ∑ j ∈ Finset.range ℓ, (j : ℚ) ^ (ℓ + 1)
  let W₁ : ℚ := ∑ j ∈ Finset.range ℓ, (((2 * j) / ℓ : ℕ) : ℚ) * (((2 * j) % ℓ : ℕ) : ℚ)
  let Wℓ : ℚ := ∑ j ∈ Finset.range ℓ, (((2 * j) / ℓ : ℕ) : ℚ) * (((2 * j) % ℓ : ℕ) : ℚ) ^ ℓ
  have hcop2 := coprime_prime_gt_three hℓ h3 (Or.inl rfl)
  have hcop3 := coprime_prime_gt_three hℓ h3 (Or.inr (Or.inl rfl))
  have hcop6 := coprime_prime_gt_three hℓ h3 (Or.inr (Or.inr (Or.inl rfl)))
  have hcop_l1 : Nat.Coprime ℓ (((ℓ + 1 : ℕ) : ℤ).natAbs) := by
    rw [Int.natAbs_natCast]
    exact hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓ.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hd)
  have hinv2 : ((2 : ℚ)⁻¹ : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
    simpa [one_div] using ratCast_div_intCast_mem_ratIntAtPrimeSubring (a := 1) (b := 2) hcop2
  have hinv3 : ((3 : ℚ)⁻¹ : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
    simpa [one_div] using ratCast_div_intCast_mem_ratIntAtPrimeSubring (a := 1) (b := 3) hcop3
  have hinv_l1 : ((((ℓ + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
    simpa [one_div] using
      ratCast_div_intCast_mem_ratIntAtPrimeSubring (a := 1) (b := ((ℓ + 1 : ℕ) : ℤ)) hcop_l1
  have hS2 : IsRatIntModZeroAt ℓ (((S₂ / (ℓ : ℚ) - (1 / 6 : ℚ) : ℚ) : ℂ)) := by
    have hfaul := sum_range_pow ℓ 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two] at hfaul
    have hval : S₂ / (ℓ : ℚ) - (1 / 6 : ℚ) = (ℓ : ℚ) * ((2 * (ℓ : ℚ) - 3) / 6) := by
      dsimp only [S₂]; rw [hfaul]; norm_num; field_simp [hℓQ]; ring
    rw [hval, Rat.cast_mul, Rat.cast_natCast]
    have hfrac : (((2 * (ℓ : ℚ) - 3) / 6 : ℚ) : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
      simpa using ratCast_div_intCast_mem_ratIntAtPrimeSubring
        (a := 2 * (ℓ : ℤ) - 3) (b := 6) hcop6
    exact (isRatIntModZeroAt_natCast_iff.mpr dvd_rfl).mul_right hfrac
  have hvor2 : IsRatIntModZeroAt ℓ ((((3 : ℚ) * (S₂ / (ℓ : ℚ)) - 2 * W₁ : ℚ) : ℂ)) := by
    simpa [S₂, W₁, show (2 : ℚ) ^ 2 - 1 = 3 by norm_num] using voronoi_power_sum_congr hℓ h3 1
  have hvor_l : IsRatIntModZeroAt ℓ
      (((((2 : ℚ) ^ (ℓ + 1) - 1) * (Sℓ / (ℓ : ℚ)) - ((ℓ + 1 : ℕ) : ℚ) * Wℓ : ℚ) : ℂ)) :=
    voronoi_power_sum_congr hℓ h3 ℓ
  have hW_congr : IsRatIntModZeroAt ℓ (((Wℓ - W₁ : ℚ) : ℂ)) := by
    have hdiff_W : Wℓ - W₁ = ∑ j ∈ Finset.range ℓ, (((2 * j) / ℓ : ℕ) : ℚ) *
        ((((2 * j) % ℓ : ℕ) : ℚ) ^ ℓ - (((2 * j) % ℓ : ℕ) : ℚ)) := by
      simp only [Wℓ, W₁, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff_W, Rat.cast_sum]
    refine isRatIntModZeroAt_sum fun j _ ↦ ?_
    rw [Rat.cast_mul]
    refine IsRatIntModZeroAt.mul_left ?_ (natCast_mem_ratIntAtPrimeSubring ℓ _)
    have hcast :
        (((((2 * j) % ℓ : ℕ) : ℚ) ^ ℓ - (((2 * j) % ℓ : ℕ) : ℚ) : ℚ) : ℂ) =
          ((((((2 * j) % ℓ : ℕ) : ℤ) ^ ℓ - (((2 * j) % ℓ : ℕ) : ℤ) : ℤ)) : ℂ) := by
      push_cast; rfl
    rw [hcast, isRatIntModZeroAt_intCast_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [ZMod.pow_card, sub_self]
  have h2pow_congr : IsRatIntModZeroAt ℓ (((((2 : ℚ) ^ (ℓ + 1) - 1) - 3 : ℚ) : ℂ)) := by
    have hcast : (((((2 : ℚ) ^ (ℓ + 1) - 1) - 3 : ℚ) : ℂ)) =
        (((2 : ℤ) ^ (ℓ + 1) - 4 : ℤ) : ℂ) := by push_cast; ring
    rw [hcast, isRatIntModZeroAt_intCast_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [pow_succ, ZMod.pow_card]; norm_num
  have hB_div_mem : ((bernoulli (ℓ + 1) / ((ℓ + 1 : ℕ) : ℚ) : ℚ) : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
    obtain ⟨k, hk⟩ := even_add_one_of_prime hℓ h3
    have hk_two : ℓ + 1 = 2 * k := by omega
    have hndvd : ¬ (ℓ - 1) ∣ 2 * k := fun hd ↦ by
      have h2 : (ℓ - 1) ∣ 2 :=
        (Nat.dvd_add_right dvd_rfl).mp (by rwa [show (ℓ - 1) + 2 = 2 * k by omega])
      have := Nat.le_of_dvd (by decide) h2; omega
    have hB_mem : (bernoulli (ℓ + 1) : ℂ) ∈ ratIntAtPrimeSubring ℓ :=
      ratCast_mem_ratIntAtPrimeSubring_iff.mpr (hℓ.coprime_iff_not_dvd.mpr
        (hk_two ▸ mt (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hℓ (by omega)).mp hndvd))
    rw [div_eq_mul_inv, Rat.cast_mul]; exact mul_mem hB_mem hinv_l1
  have hstep1 : IsRatIntModZeroAt ℓ ((((3 : ℚ) * (1 / 12 : ℚ) - W₁ : ℚ) : ℂ)) := by
    have h1 := hvor2.mul_left hinv2
    have h2 := hS2.mul_left (show ((3 / 2 : ℚ) : ℂ) ∈ ratIntAtPrimeSubring ℓ by
      simpa using ratCast_div_intCast_mem_ratIntAtPrimeSubring (a := 3) (b := 2) hcop2)
    convert h1.sub h2 using 1; push_cast; ring
  have hstep2 : IsRatIntModZeroAt ℓ
      ((((3 : ℚ) * (bernoulli (ℓ + 1) / ((ℓ + 1 : ℕ) : ℚ)) - Wℓ : ℚ) : ℂ)) := by
    have h1 := hvor_l.mul_left hinv_l1
    have h2 := ((faulhaber_succ_congr_bernoulli hℓ h3).mul_left
      (show ((((2 : ℚ) ^ (ℓ + 1) - 1) : ℚ) : ℂ) ∈ ratIntAtPrimeSubring ℓ by
        have hcast : (((2 : ℚ) ^ (ℓ + 1) - 1 : ℚ) : ℂ) = (((2 : ℤ) ^ (ℓ + 1) - 1 : ℤ) : ℂ) := by
          push_cast; rfl
        rw [hcast]; exact intCast_mem_ratIntAtPrimeSubring ℓ _)).mul_left hinv_l1
    have h3' := h2pow_congr.mul_right hB_div_mem
    have hℓ1C : (((ℓ + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ℓ)
    convert (h1.sub h2).sub h3' using 1
    dsimp only [Sℓ]
    push_cast
    field_simp [hℓ1C]
    ring
  have h3mul : IsRatIntModZeroAt ℓ
      ((((3 : ℚ) * (bernoulli (ℓ + 1) / ((ℓ + 1 : ℕ) : ℚ) - (1 / 12 : ℚ)) : ℚ) : ℂ)) := by
    convert (hstep2.add hW_congr).sub hstep1 using 1; push_cast; ring
  convert h3mul.mul_left hinv3 using 1; push_cast; ring

/-- For every prime $\ell > 3$, the Eisenstein coefficient $-2(\ell + 1) / B_{\ell + 1}$ is
congruent to $-24$ modulo $\ell$ in $\mathbb{Z}_{(\ell)}$. -/
theorem isRatIntModZeroAt_neg_two_mul_div_bernoulli_succ_sub {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h3 : 3 < ℓ) :
    IsRatIntModZeroAt ℓ (((-2 * ((ℓ + 1 : ℕ) : ℚ) / bernoulli (ℓ + 1) - (-24 : ℚ) : ℚ) : ℂ)) := by
  let x : ℚ := bernoulli (ℓ + 1) / ((ℓ + 1 : ℕ) : ℚ)
  have hkum : IsRatIntModZeroAt ℓ (((x - (1 / 12 : ℚ) : ℚ) : ℂ)) :=
    isRatIntModZeroAt_bernoulli_succ_div_sub_twelfth hℓ h3
  have h12_mem : ((1 / 12 : ℚ) : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
    simpa using ratCast_div_intCast_mem_ratIntAtPrimeSubring (a := 1) (b := 12)
      (coprime_prime_gt_three hℓ h3 (Or.inr (Or.inr (Or.inr rfl))))
  have hx_mem : (x : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
    convert add_mem hkum.mem_ratIntAtPrimeSubring h12_mem using 1; push_cast; ring
  have hx_not_zero : ¬ IsRatIntModZeroAt ℓ (x : ℂ) := fun hx0 ↦ by
    have h12_zero : IsRatIntModZeroAt ℓ ((1 / 12 : ℚ) : ℂ) := by
      convert hx0.sub hkum using 1; push_cast; ring
    rw [isRatIntModZeroAt_ratCast_iff] at h12_zero
    have hnum1 : (1 / 12 : ℚ).num = 1 := by norm_num
    rw [hnum1] at h12_zero
    exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp h12_zero.2)
  have hx_inv_mem : ((x : ℂ)⁻¹) ∈ ratIntAtPrimeSubring ℓ :=
    inv_mem_ratIntAtPrimeSubring hℓ hx_mem hx_not_zero
  have hBne : bernoulli (ℓ + 1) ≠ 0 := by
    obtain ⟨k, hk⟩ := even_add_one_of_prime hℓ h3
    rw [show ℓ + 1 = 2 * k by omega]; exact Bernoulli.bernoulli_two_mul_ne_zero k
  have hBneC : (bernoulli (ℓ + 1) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hBne
  have hℓ1C : (((ℓ + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ℓ)
  have h24_mem : ((24 : ℂ) * (x : ℂ)⁻¹) ∈ ratIntAtPrimeSubring ℓ :=
    mul_mem (natCast_mem_ratIntAtPrimeSubring ℓ 24) hx_inv_mem
  convert hkum.mul_left h24_mem using 1
  simp only [x, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_one]
  field_simp [hBneC, hℓ1C]; ring

/-- Fermat's Little Theorem for divisor sums: $\sigma_\ell(n) \equiv \sigma_1(n) \pmod{\ell}$ for
every prime $\ell$ and every $n \in \mathbb{N}$. -/
theorem sigma_prime_modEq_sigma_one {ℓ : ℕ} (hℓ : ℓ.Prime) (n : ℕ) :
    ArithmeticFunction.sigma ℓ n ≡ ArithmeticFunction.sigma 1 n [MOD ℓ] := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, pow_one]
  exact Finset.sum_congr rfl fun d _ ↦ ZMod.pow_card (d : ZMod ℓ)

private lemma analyticAt_cuspFunction_E2 :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos EisensteinSeries.E2_periodic
    E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2

private lemma e2_qExpansion_coeff (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff n =
      if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℂ) := by
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else -24 * (σ 1 m : ℂ)) •
        Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ m) (E2 τ) := fun τ ↦ by
    simpa [Function.Periodic.qParam] using EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos analyticAt_cuspFunction_E2
    hsum n).symm

/-- For every prime $\ell > 3$, every $q$-expansion coefficient of $E_{\ell + 1}$ lies in
$\mathbb{Z}_{(\ell)}$. -/
theorem qExpansion_E_succ_mem_ratIntAtPrimeSubring {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ)
    (hk : 3 ≤ ℓ + 1) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (E hk)).coeff n ∈ ratIntAtPrimeSubring ℓ := by
  rw [EisensteinSeries.E_qExpansion_coeff hk (even_add_one_of_prime hℓ h3) n]
  split_ifs with hn
  · exact one_mem _
  · have hα_diff := isRatIntModZeroAt_neg_two_mul_div_bernoulli_succ_sub hℓ h3
    have hα_mem : (((-2 * ((ℓ + 1 : ℕ) : ℚ) / bernoulli (ℓ + 1) : ℚ) : ℂ)) ∈
        ratIntAtPrimeSubring ℓ := by
      convert add_mem hα_diff.mem_ratIntAtPrimeSubring
        (intCast_mem_ratIntAtPrimeSubring ℓ (-24)) using 1
      push_cast; ring
    have hcast : -(2 * ((ℓ + 1 : ℕ) : ℂ) / (bernoulli (ℓ + 1) : ℂ)) =
        (((-2 * ((ℓ + 1 : ℕ) : ℚ) / bernoulli (ℓ + 1) : ℚ) : ℂ)) := by push_cast; ring
    rw [hcast]
    exact mul_mem hα_mem (natCast_mem_ratIntAtPrimeSubring ℓ _)

/-- For every prime $\ell > 3$, $E_{\ell + 1} \equiv E_2 \pmod{\ell}$ on all $q$-expansion
coefficients. -/
theorem isRatIntModZeroAt_E_succ_sub_E2 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ)
    (hk : 3 ≤ ℓ + 1) (n : ℕ) :
    IsRatIntModZeroAt ℓ
      ((UpperHalfPlane.qExpansion 1 (E hk)).coeff n -
        (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff n) := by
  rw [EisensteinSeries.E_qExpansion_coeff hk (even_add_one_of_prime hℓ h3) n,
    e2_qExpansion_coeff n]
  split_ifs with hn
  · simp
  · have hcast : -(2 * ((ℓ + 1 : ℕ) : ℂ) / (bernoulli (ℓ + 1) : ℂ)) =
        (((-2 * ((ℓ + 1 : ℕ) : ℚ) / bernoulli (ℓ + 1) : ℚ) : ℂ)) := by push_cast; ring
    rw [hcast, Nat.add_sub_cancel]
    have h1 : IsRatIntModZeroAt ℓ
        (((((-2 * ((ℓ + 1 : ℕ) : ℚ) / bernoulli (ℓ + 1) : ℚ) : ℂ) - (-24 : ℂ)) *
          (σ ℓ n : ℂ))) := by
      have hα := isRatIntModZeroAt_neg_two_mul_div_bernoulli_succ_sub hℓ h3
      rw [Rat.cast_sub, show ((-24 : ℚ) : ℂ) = (-24 : ℂ) by norm_num] at hα
      exact hα.mul_right (natCast_mem_ratIntAtPrimeSubring ℓ _)
    have h2 : IsRatIntModZeroAt ℓ ((-24 : ℂ) * ((σ ℓ n : ℂ) - (σ 1 n : ℂ))) := by
      have hdvd : (ℓ : ℤ) ∣ ((σ ℓ n : ℤ) - (σ 1 n : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (sigma_prime_modEq_sigma_one hℓ n), sub_self]
      have hsig : IsRatIntModZeroAt ℓ ((σ ℓ n : ℂ) - (σ 1 n : ℂ)) := by
        have heq : (σ ℓ n : ℂ) - (σ 1 n : ℂ) = (((σ ℓ n : ℤ) - (σ 1 n : ℤ) : ℤ) : ℂ) := by
          push_cast; rfl
        rw [heq, isRatIntModZeroAt_intCast_iff]; exact hdvd
      exact hsig.mul_left (by simp)
    convert h1.add h2 using 1; ring

end EisensteinCongruences

/-! ### 3. Weight-$2$ Quasimodular Forms: Fractional-Index Vanishing and Modulo-$\ell$ Lift -/

section QuasiModularCongruences

private lemma exists_modularForm_add_smul_E2 {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {f : ℍ → ℂ} (hf : f ∈ quasiModularSubmodule Γ 2 1) :
    ∃ (g : ModularForm (Γ.map (mapGL ℝ)) 2) (c : ℂ), f = (g : ℍ → ℂ) + c • E2 := by
  obtain ⟨gs, hgs⟩ := (kanekoZagierEquiv Γ 2 1).surjective ⟨f, hf⟩
  have hf_eq : f = (gs 0 : ℍ → ℂ) + (gs 1 : ℍ → ℂ) * E2 := by
    have hval := congrArg Subtype.val hgs
    rw [kanekoZagierEquiv_apply, Fin.sum_univ_two] at hval
    simpa using hval.symm
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero (gs 1)
  refine ⟨gs 0, c, ?_⟩
  ext τ; rw [hf_eq]; simp [hc]

private lemma sum_vadd_eq_zero_of_qExpansion_coeff_mul_eq_zero {h : ℝ} (hh : 0 < h)
    {a : ℕ} (ha : 0 < a) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) h)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f)
    (hcoeff : ∀ m : ℕ, (UpperHalfPlane.qExpansion h f).coeff (a * m) = 0) (τ : ℍ) :
    ∑ m : Fin a, f ((((m : ℕ) : ℝ) * (h / (a : ℝ))) +ᵥ τ) = 0 := by
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  let ζ : ℂ := Complex.exp (2 * Real.pi * I / (a : ℂ))
  have hζ : IsPrimitiveRoot ζ a := Complex.isPrimitiveRoot_exp a ha.ne'
  have hqShift (m : Fin a) (n : ℕ) :
      Function.Periodic.qParam h ((((((m : ℕ) : ℝ) * (h / (a : ℝ))) +ᵥ τ : ℍ) : ℂ)) ^ n =
        (ζ ^ n) ^ (m : ℕ) * Function.Periodic.qParam h (τ : ℂ) ^ n := by
    rw [UpperHalfPlane.coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp [haC, hhC]
  have hsum : HasSum (fun n : ℕ ↦
      ∑ m : Fin a, (UpperHalfPlane.qExpansion h f).coeff n •
        Function.Periodic.qParam h ((((((m : ℕ) : ℝ) * (h / (a : ℝ))) +ᵥ τ : ℍ) : ℂ)) ^ n)
      (∑ m : Fin a, f ((((m : ℕ) : ℝ) * (h / (a : ℝ))) +ᵥ τ)) :=
    hasSum_sum fun m _ ↦ UpperHalfPlane.hasSum_qExpansion hh hfper hfhol hfbdd _
  have hzero_term (n : ℕ) :
      ∑ m : Fin a, (UpperHalfPlane.qExpansion h f).coeff n •
        Function.Periodic.qParam h ((((((m : ℕ) : ℝ) * (h / (a : ℝ))) +ᵥ τ : ℍ) : ℂ)) ^ n = 0 := by
    by_cases hdn : a ∣ n
    · obtain ⟨k, rfl⟩ := hdn; simp [hcoeff k]
    · have hζn_ne : ζ ^ n ≠ 1 := fun h1 ↦ hdn (hζ.dvd_of_pow_eq_one n h1)
      have hgeom : ∑ m : Fin a, (ζ ^ n) ^ (m : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range]
        have hmul := geom_sum_mul (ζ ^ n) a
        rw [← pow_mul, mul_comm n a, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζn_ne)
      simp only [smul_eq_mul, hqShift, ← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum,
        hgeom, mul_zero, zero_mul]
  exact (by simpa only [hzero_term] using hsum : HasSum (fun _ : ℕ ↦ (0 : ℂ)) _).unique hasSum_zero

private lemma E2_vadd_natCast (m : ℕ) (τ : ℍ) : E2 ((m : ℝ) +ᵥ τ) = E2 τ := by
  have hp : E2 (UpperHalfPlane.ofComplex ((τ : ℂ) + (m : ℝ))) =
      E2 (UpperHalfPlane.ofComplex (τ : ℂ)) := by
    simpa [Function.comp_apply, mul_one] using (EisensteinSeries.E2_periodic.nat_mul m) (τ : ℂ)
  have h1 : UpperHalfPlane.ofComplex ((τ : ℂ) + (m : ℝ)) = (m : ℝ) +ᵥ τ := by
    rw [← UpperHalfPlane.ofComplex_apply ((m : ℝ) +ᵥ τ)]
    congr 1; rw [UpperHalfPlane.coe_vadd]; ring
  rw [← h1, hp, UpperHalfPlane.ofComplex_apply]

/-- **Fractional-index vanishing on $\Gamma(N)$**: a weight-$2$, depth-$\le 1$ quasimodular form
for $\Gamma(N)$ whose $q_N$-expansion vanishes at all integer-exponent indices ($N \mid n$) is a
honest weight-$2$ modular form for $\Gamma(N)$. -/
theorem mem_modularForm_of_quasiModular_gamma_of_not_dvd {N : ℕ} [NeZero N] {f : ℍ → ℂ}
    (hf : f ∈ quasiModularSubmodule (CongruenceSubgroup.Gamma N) 2 1)
    (hcoeff : ∀ m : ℕ, (UpperHalfPlane.qExpansion (N : ℝ) f).coeff (N * m) = 0) :
    f ∈ quasiModularSubmodule (CongruenceSubgroup.Gamma N) 2 0 := by
  obtain ⟨g, c, rfl⟩ := exists_modularForm_add_smul_E2 hf
  have hNpos : 0 < N := NeZero.pos N
  have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hNper : (N : ℝ) ∈ ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)).strictPeriods := by
    simp [CongruenceSubgroup.strictPeriods_Gamma]
  have hcusp : Fact (IsCusp OnePoint.infty ((CongruenceSubgroup.Gamma N).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods hNRpos hNper⟩
  have hper_g := SlashInvariantFormClass.periodic_comp_ofComplex g hNper
  have hper_E2 : Function.Periodic (E2 ∘ UpperHalfPlane.ofComplex) (N : ℝ) := by
    simpa [nsmul_eq_mul, mul_one] using EisensteinSeries.E2_periodic.nat_mul N
  have hper_f : Function.Periodic (((g : ℍ → ℂ) + c • E2) ∘ UpperHalfPlane.ofComplex) (N : ℝ) :=
    fun z ↦ by
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show g (UpperHalfPlane.ofComplex (z + (N : ℝ))) = g (UpperHalfPlane.ofComplex z) from
          hper_g z,
        show E2 (UpperHalfPlane.ofComplex (z + (N : ℝ))) = E2 (UpperHalfPlane.ofComplex z) from
          hper_E2 z]
  have havg (τ : ℍ) : ∑ m : Fin N, ((g : ℍ → ℂ) + c • E2) (((m : ℕ) : ℝ) +ᵥ τ) = 0 := by
    simpa [div_self hNRpos.ne', mul_one] using
      sum_vadd_eq_zero_of_qExpansion_coeff_mul_eq_zero hNRpos hNpos hper_f
        (g.holo'.add (E2_mdifferentiable.const_smul c))
        ((ModularFormClass.bdd_at_infty g).add
          (EisensteinSeries.isBoundedAtImInfty_E2.const_smul_left c))
        hcoeff τ
  have hconj (m : Fin N) :
      ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) ≤
        ConjAct.toConjAct (mapGL ℝ (ModularGroup.T ^ (m : ℕ)))⁻¹ •
          ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
    refine ⟨ModularGroup.T ^ (m : ℕ) * γ * (ModularGroup.T ^ (m : ℕ))⁻¹,
      (CongruenceSubgroup.Gamma_normal N).conj_mem γ hγ _, by simp [map_mul, map_inv, map_pow]⟩
  let G : ModularForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) 2 :=
    ∑ m : Fin N, ModularForm.restrict (hconj m)
      (ModularForm.translate g (mapGL ℝ (ModularGroup.T ^ (m : ℕ))))
  have hG_apply (τ : ℍ) : G τ = ∑ m : Fin N, g (((m : ℕ) : ℝ) +ᵥ τ) := by
    simp only [G, FunLike.coe_sum, Finset.sum_apply, ModularForm.coe_restrict,
      ModularForm.coe_translate, TauCeti.ModularGroup.mapGL_T_pow_eq_upperRightHom,
      TauCeti.ModularForm.slash_upperRightHom_apply]
  have hNc_zero : ((N : ℂ) * c) • E2 ∈ quasiModularSubmodule (CongruenceSubgroup.Gamma N) 2 0 := by
    refine mem_quasiModularSubmodule_zero_iff.mpr ⟨-G, ?_⟩
    ext τ
    have hτ := havg τ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, E2_vadd_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hτ
    simp only [FunLike.coe_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hG_apply]
    linear_combination -hτ
  have hc0 : c = 0 := by
    by_contra hne
    have hNc_ne : (N : ℂ) * c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) hne
    have hE2_mem : E2 ∈ quasiModularSubmodule (CongruenceSubgroup.Gamma N) 2 0 := by
      have hm := (quasiModularSubmodule (CongruenceSubgroup.Gamma N) 2 0).smul_mem
        (((N : ℂ) * c)⁻¹) hNc_zero
      rwa [smul_smul, inv_mul_cancel₀ hNc_ne, one_smul] at hm
    exact E2_notMem_quasiModularSubmodule_zero (CongruenceSubgroup.Gamma N) hE2_mem
  rw [hc0, zero_smul, add_zero]
  exact mem_quasiModularSubmodule_zero_iff.mpr ⟨g, rfl⟩

private lemma map_ratCast_upperRightHom (q : ℚ) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (Matrix.GeneralLinearGroup.upperRightHom q) =
      Matrix.GeneralLinearGroup.upperRightHom (q : ℝ) := by
  refine Units.ext ?_; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom]

private lemma det_upperRightHom_pos (x : ℝ) :
    0 < ((Matrix.GeneralLinearGroup.upperRightHom x : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det := by
  simp [Matrix.GeneralLinearGroup.upperRightHom]

private def E2ShiftDiff (a : ℕ) (ha : 0 < a) (L : ℕ) (haL : a * a ∣ L) (m : ℕ) :
    ModularForm ((Gamma1 L).map (mapGL ℝ)) 2 where
  toFun := E2 ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom ((m : ℝ) / a) - E2
  holo' := (E2_mdifferentiable.slash 2 _).sub E2_mdifferentiable
  bdd_at_cusps' {c} hc := by
    have hle : (Gamma1 L).map (mapGL ℝ) ≤ 𝒮ℒ := Subgroup.map_le_range _ _
    have hE := TauCeti.EisensteinSeries.isBoundedAt_E2 (hc.mono hle)
    let uRat : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.upperRightHom ((m : ℚ) / a)
    have hshift := OnePoint.isBoundedAt_rat_slash (Γ := 𝒮ℒ) 2 uRat
      (fun _ hc' ↦ TauCeti.EisensteinSeries.isBoundedAt_E2 hc') (hc.mono hle)
    rw [ModularForm.rat_slash, map_ratCast_upperRightHom] at hshift
    have hcast : (((m : ℚ) / (a : ℚ) : ℚ) : ℝ) = (m : ℝ) / (a : ℝ) := by push_cast; rfl
    rw [hcast] at hshift
    exact fun g hg ↦ by
      simpa only [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash]
        using! (hshift g hg).sub (hE g hg)
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    let u : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom ((m : ℝ) / a)
    have hγ0 : γ ∈ Gamma0 (a * a) := Gamma0_le_Gamma0_of_dvd haL (Gamma1_in_Gamma0 L hγ)
    obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ0)
    have hc : γ 1 0 = (a : ℤ) * (a : ℤ) * d := by simpa [Nat.cast_mul, mul_assoc] using hd
    have hDa : ((γ 1 1 : ℤ) : ZMod a) = 1 :=
      ((Gamma1_mem a γ).mp (Gamma1_le_Gamma1_of_dvd ((dvd_mul_left a a).trans haL) hγ)).2.1
    obtain ⟨γ', -, hC', hD', heq⟩ :=
      TauCeti.exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom (M := a) γ
        (a := (m : ℤ)) (a' := (m : ℤ)) hc (by rw [hDa]; ring)
    have heq' : u * mapGL ℝ γ = mapGL ℝ γ' * u := by simpa [u, Int.cast_natCast] using heq
    have hdefect : slAutomorphicDefect γ' ∣[(2 : ℤ)] u = slAutomorphicDefect γ := by
      ext τ
      have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      have hcC : (γ 1 0 : ℂ) = (a : ℂ) * (a : ℂ) * (d : ℂ) := by exact_mod_cast hc
      have hC'C : (γ' 1 0 : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hC'
      have hD'C : (γ' 1 1 : ℂ) = (γ 1 1 : ℂ) - (m : ℂ) * (a : ℂ) * (d : ℂ) := by
        exact_mod_cast hD'
      have hdenom : denom γ' (((m : ℝ) / (a : ℝ)) +ᵥ τ) = denom γ τ := by
        rw [ModularGroup.denom_apply (g := γ') (z := ((m : ℝ) / (a : ℝ)) +ᵥ τ),
          ModularGroup.denom_apply (g := γ) (z := τ), UpperHalfPlane.coe_vadd]
        push_cast
        rw [hC'C, hD'C, hcC]
        field_simp [haC]
        ring
      simp only [u, TauCeti.ModularForm.slash_upperRightHom_apply, slAutomorphicDefect_apply,
        hC'C, hdenom]
    have hE2_γ : E2 ∣[(2 : ℤ)] mapGL ℝ γ = E2 + (12 : ℂ) • slAutomorphicDefect γ := by
      have h := E2_slash_eq_add_twelve_smul_slAutomorphicDefect γ
      rwa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] at h
    have hE2_γ' : E2 ∣[(2 : ℤ)] mapGL ℝ γ' = E2 + (12 : ℂ) • slAutomorphicDefect γ' := by
      have h := E2_slash_eq_add_twelve_smul_slAutomorphicDefect γ'
      rwa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] at h
    rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
      ← SlashAction.slash_mul, heq', SlashAction.slash_mul, hE2_γ',
      SlashAction.add_slash, ModularForm.smul_slash_of_det_pos 2 (det_upperRightHom_pos _),
      hdefect, hE2_γ]
    abel

/-- **Fractional-index vanishing on $\Gamma_1(N)$**: if $a > 0$ and a weight-$2$, depth-$\le 1$
quasimodular form for $\Gamma_1(N)$ has $a_{a m}(f) = 0$ for all $m \in \mathbb{N}$, then $f$ is
a modular form of weight $2$ for $\Gamma_1(N)$. -/
theorem mem_modularForm_of_quasiModular_gamma1_of_dvd_coeff_zero {N a : ℕ} [NeZero N]
    (ha : 0 < a) {f : ℍ → ℂ}
    (hf : f ∈ quasiModularSubmodule (CongruenceSubgroup.Gamma1 N) 2 1)
    (hcoeff : ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff (a * m) = 0) :
    f ∈ quasiModularSubmodule (CongruenceSubgroup.Gamma1 N) 2 0 := by
  obtain ⟨g, c, rfl⟩ := exists_modularForm_add_smul_E2 hf
  have h1per := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hcusp : Fact (IsCusp OnePoint.infty ((Gamma1 N).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1per⟩
  have hper_g := SlashInvariantFormClass.periodic_comp_ofComplex g h1per
  have hper_f : Function.Periodic (((g : ℍ → ℂ) + c • E2) ∘ UpperHalfPlane.ofComplex) 1 :=
    fun z ↦ by
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show g (UpperHalfPlane.ofComplex (z + 1)) = g (UpperHalfPlane.ofComplex z) from hper_g z,
        show E2 (UpperHalfPlane.ofComplex (z + 1)) = E2 (UpperHalfPlane.ofComplex z) from
          EisensteinSeries.E2_periodic z]
  have havg (τ : ℍ) :
      ∑ m : Fin a, ((g : ℍ → ℂ) + c • E2) ((((m : ℕ) : ℝ) / (a : ℝ)) +ᵥ τ) = 0 := by
    have h0 := sum_vadd_eq_zero_of_qExpansion_coeff_mul_eq_zero one_pos ha hper_f
      (g.holo'.add (E2_mdifferentiable.const_smul c))
      ((ModularFormClass.bdd_at_infty g).add
        (EisensteinSeries.isBoundedAtImInfty_E2.const_smul_left c))
      hcoeff τ
    exact (Finset.sum_congr rfl fun m _ ↦ by rw [mul_one_div]).symm.trans h0
  let L : ℕ := N * a ^ 2
  let _ : NeZero L := ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 ha.ne')⟩
  have hNL : N * a ∣ L := ⟨a, by dsimp [L]; ring⟩
  have hML : a * a ∣ L := ⟨N, by dsimp [L]; ring⟩
  let H : ModularForm ((Gamma1 L).map (mapGL ℝ)) 2 :=
    (∑ m : Fin a, ModularForm.restrict
        (TauCeti.Gamma1_map_le_conjAct_upperRightHom hNL hML (m : ℤ))
        (ModularForm.translate g (Matrix.GeneralLinearGroup.upperRightHom (((m : ℤ) : ℝ) / a)))) +
      c • (∑ m : Fin a, E2ShiftDiff a ha L hML m)
  have hH_apply (τ : ℍ) :
      H τ = (∑ m : Fin a, g ((((m : ℕ) : ℝ) / (a : ℝ)) +ᵥ τ)) +
        c * ∑ m : Fin a, (E2 ((((m : ℕ) : ℝ) / (a : ℝ)) +ᵥ τ) - E2 τ) := by
    simp only [H, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ModularForm.coe_restrict,
      ModularForm.coe_translate, TauCeti.ModularForm.slash_upperRightHom_apply, Int.cast_natCast]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (E2 ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom (((m : ℕ) : ℝ) / a)) τ - E2 τ = _
    rw [TauCeti.ModularForm.slash_upperRightHom_apply]
  have hac_zero : ((a : ℂ) * c) • E2 ∈ quasiModularSubmodule (Gamma1 L) 2 0 := by
    refine mem_quasiModularSubmodule_zero_iff.mpr ⟨-H, ?_⟩
    ext τ
    have hτ := havg τ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hτ
    have hsub : ∑ m : Fin a, (E2 ((((m : ℕ) : ℝ) / (a : ℝ)) +ᵥ τ) - E2 τ) =
        (∑ m : Fin a, E2 ((((m : ℕ) : ℝ) / (a : ℝ)) +ᵥ τ)) - (a : ℂ) * E2 τ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp only [FunLike.coe_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hH_apply, hsub]
    linear_combination -hτ
  have hc0 : c = 0 := by
    by_contra hne
    have hac_ne : (a : ℂ) * c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') hne
    have hE2_mem : E2 ∈ quasiModularSubmodule (Gamma1 L) 2 0 := by
      have hm := (quasiModularSubmodule (Gamma1 L) 2 0).smul_mem (((a : ℂ) * c)⁻¹) hac_zero
      rwa [smul_smul, inv_mul_cancel₀ hac_ne, one_smul] at hm
    exact E2_notMem_quasiModularSubmodule_zero (Gamma1 L) hE2_mem
  rw [hc0, zero_smul, add_zero]
  exact mem_quasiModularSubmodule_zero_iff.mpr ⟨g, rfl⟩

private lemma hasSum_E2_scaleGL (d : ℕ) [NeZero d] (τ : ℍ) :
    HasSum (fun n : ℕ ↦
      (if d ∣ n then (UpperHalfPlane.qExpansion 1 E2).coeff (n / d) else 0) •
        Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n) (E2 (TauCeti.scaleGL d • τ)) := by
  have hE : HasSum (fun n : ℕ ↦
      (UpperHalfPlane.qExpansion 1 E2).coeff n •
        Function.Periodic.qParam (1 : ℝ) ((TauCeti.scaleGL d • τ : ℍ) : ℂ) ^ n)
      (E2 (TauCeti.scaleGL d • τ)) := by
    simpa [e2_qExpansion_coeff, Function.Periodic.qParam] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := TauCeti.scaleGL d • τ)
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ (NeZero.ne d)) ?_).mp ?_
  · intro n hn; have hnd : ¬ d ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩; simp [hnd]
  · refine hE.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, dvd_mul_right, ite_true,
      Nat.mul_div_right _ (NeZero.pos d), pow_mul, TauCeti.qParam_scaleGL_smul]

private lemma analyticAt_cuspFunction_E2_scaleGL (d : ℕ) [NeZero d] :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (fun τ : ℍ ↦ E2 (TauCeti.scaleGL d • τ))) 0 := by
  have hper : Function.Periodic
      ((fun τ : ℍ ↦ E2 (TauCeti.scaleGL d • τ)) ∘ UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      rw [TauCeti.scaleGL_smul_vadd, mul_one, E2_vadd_natCast]
  have hhol : MDiff (fun τ : ℍ ↦ E2 (TauCeti.scaleGL d • τ)) := by
    rw [(TauCeti.smul_slash_scaleGL_eq 2 E2).symm]
    exact (E2_mdifferentiable.slash 2 (TauCeti.scaleGL d)).const_smul _
  exact UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hhol
    (UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos (hasSum_E2_scaleGL d))

private lemma qExpansion_E2_scaleGL_coeff (d : ℕ) [NeZero d] (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ E2 (TauCeti.scaleGL d • τ))).coeff n =
      if d ∣ n then (UpperHalfPlane.qExpansion 1 E2).coeff (n / d) else 0 :=
  (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos
    (analyticAt_cuspFunction_E2_scaleGL d) (hasSum_E2_scaleGL d) n).symm

/-- **Modulo-$\ell$ modular lift of an $\ell$-integral weight-$2$ quasimodular form**:
for a prime $\ell > 3$, $g \in M_2(\Gamma_1(N))$, and $c \in \mathbb{Q}$ such that
$f = g + c E_2$ has $\ell$-integral $q$-expansion coefficients, there exist $m \in \mathbb{N}$
and a modular form $F \in M_{\ell + 1}(\Gamma_1(N \ell^m))$ with $\ell$-integral $q$-expansion
coefficients satisfying $F \equiv f \pmod{\ell}$ on all $q$-expansion coefficients. -/
theorem exists_modularForm_congr_of_quasiModular {ℓ N : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) [NeZero N]
    (g : ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) 2) (c : ℚ)
    (hf : ∀ n : ℕ,
      (UpperHalfPlane.qExpansion 1 ((g : ℍ → ℂ) + (c : ℂ) • EisensteinSeries.E2)).coeff n ∈
        ratIntAtPrimeSubring ℓ) :
    ∃ (m : ℕ)
      (F : ModularForm ((CongruenceSubgroup.Gamma1 (N * ℓ ^ m)).map (mapGL ℝ))
        ((ℓ + 1 : ℕ) : ℤ)),
      (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff n ∈ ratIntAtPrimeSubring ℓ) ∧
      (∀ n : ℕ, IsRatIntModZeroAt ℓ
        ((UpperHalfPlane.qExpansion 1 F).coeff n -
          (UpperHalfPlane.qExpansion 1
            ((g : ℍ → ℂ) + (c : ℂ) • EisensteinSeries.E2)).coeff n)) := by
  let m : ℕ := c.den.factorization ℓ
  let d : ℕ := ℓ ^ m
  have hd_ne : d ≠ 0 := pow_ne_zero m hℓ.ne_zero
  let _ : NeZero d := ⟨hd_ne⟩
  let u : ℚ := c * (d : ℚ)
  have hu_mem : (u : ℂ) ∈ ratIntAtPrimeSubring ℓ := by
    let r : ℕ := c.den / d
    have hdr : d * r = c.den := Nat.mul_div_cancel' (Nat.ordProj_dvd c.den ℓ)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦
      c.den_nz (by rw [← hdr, hr0, mul_zero])
    have hndvd_r : ¬ ℓ ∣ r := fun hlr ↦ by
      have hsucc : ℓ ^ (m + 1) ∣ c.den := by
        rw [pow_succ, ← hdr]; exact mul_dvd_mul_left d hlr
      have := (hℓ.pow_dvd_iff_le_factorization c.den_nz).mp hsucc; omega
    have hu_eq : u = (c.num : ℚ) * (r : ℚ)⁻¹ := by
      dsimp only [u]; conv_lhs => rw [← Rat.num_div_den c, ← hdr]
      have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
      have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      push_cast; field_simp [hdQ, hrQ]
    have hu_den : u.den ∣ r := by
      rw [hu_eq]
      simpa [Rat.inv_natCast_den_of_pos hr_pos] using Rat.mul_den_dvd (c.num : ℚ) (r : ℚ)⁻¹
    exact ratCast_mem_ratIntAtPrimeSubring_iff.mpr
      ((hℓ.coprime_iff_not_dvd.mpr hndvd_r).of_dvd_right hu_den)
  let L : ℕ := N * d
  have hΓN : (Gamma1 L).map (mapGL ℝ) ≤ (Gamma1 N).map (mapGL ℝ) :=
    Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd (dvd_mul_right N d))
  have hΓd : (Gamma1 L).map (mapGL ℝ) ≤ (Gamma0 d).map (mapGL ℝ) :=
    Subgroup.map_mono ((Gamma1_in_Gamma0 L).trans (Gamma0_le_Gamma0_of_dvd (dvd_mul_left d N)))
  let h : ModularForm ((Gamma1 L).map (mapGL ℝ)) 2 :=
    ModularForm.restrict hΓN g +
      (c : ℂ) • ModularForm.restrict hΓd (TauCeti.EisensteinSeries.correctedE2 d)
  let e2s : ℍ → ℂ := fun τ ↦ E2 (TauCeti.scaleGL d • τ)
  have hf_decomp : ((g : ℍ → ℂ) + (c : ℂ) • E2) = (h : ℍ → ℂ) + (u : ℂ) • e2s := by
    ext τ
    simp only [h, e2s, u, Pi.add_apply, Pi.smul_apply, FunLike.coe_add, FunLike.coe_smul,
      ModularForm.coe_restrict, TauCeti.EisensteinSeries.correctedE2_apply, smul_eq_mul,
      Rat.cast_mul, Rat.cast_natCast]
    ring
  have hana_h := ModularFormClass.analyticAt_cuspFunction_zero h one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map L)
  have hana_e2s := analyticAt_cuspFunction_E2_scaleGL d
  have hq_f : UpperHalfPlane.qExpansion 1 ((g : ℍ → ℂ) + (c : ℂ) • E2) =
      UpperHalfPlane.qExpansion 1 h + (u : ℂ) • UpperHalfPlane.qExpansion 1 e2s := by
    rw [hf_decomp, UpperHalfPlane.qExpansion_add hana_h (by
        rw [UpperHalfPlane.cuspFunction_smul hana_e2s.continuousAt]
        exact analyticAt_const.mul hana_e2s),
      UpperHalfPlane.qExpansion_smul hana_e2s]
  have hE2_mem (k : ℕ) : (UpperHalfPlane.qExpansion 1 E2).coeff k ∈ ratIntAtPrimeSubring ℓ := by
    rw [e2_qExpansion_coeff k]
    split_ifs
    · exact one_mem _
    · exact mul_mem (by simp) (natCast_mem_ratIntAtPrimeSubring ℓ _)
  have he2s_mem (n : ℕ) : (UpperHalfPlane.qExpansion 1 e2s).coeff n ∈ ratIntAtPrimeSubring ℓ := by
    rw [qExpansion_E2_scaleGL_coeff d n]
    split_ifs
    · exact hE2_mem (n / d)
    · exact zero_mem _
  have hh_mem (n : ℕ) : (UpperHalfPlane.qExpansion 1 h).coeff n ∈ ratIntAtPrimeSubring ℓ := by
    have hcoeff_f := hf n
    rw [hq_f, map_add, PowerSeries.coeff_smul, smul_eq_mul] at hcoeff_f
    simpa [add_sub_cancel_right] using sub_mem hcoeff_f (mul_mem hu_mem (he2s_mem n))
  have hk_pred : 3 ≤ ℓ - 1 := by omega
  have hk_succ : 3 ≤ ℓ + 1 := by omega
  have hle_scale : ((Gamma1 L).map (mapGL ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • 𝒮ℒ := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [TauCeti.mem_conjAct_inv_scaleGL_iff]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (Gamma0_mem.mp ((Gamma0_le_Gamma0_of_dvd (dvd_mul_left d N)) (Gamma1_in_Gamma0 L hγ)))
    exact ⟨TauCeti.conjScale d γ t ht, (TauCeti.mapGL_conjScale γ t ht).symm⟩
  let F₁ : ModularForm ((Gamma1 L).map (mapGL ℝ)) ((ℓ + 1 : ℕ) : ℤ) :=
    TauCeti.ModularForm.levelRaise d hle_scale (E hk_succ)
  let Epred_L : ModularForm ((Gamma1 L).map (mapGL ℝ)) ((ℓ - 1 : ℕ) : ℤ) :=
    ModularForm.restrict (Subgroup.map_le_range _ _) (E hk_pred)
  let F₂ : ModularForm ((Gamma1 L).map (mapGL ℝ)) ((ℓ + 1 : ℕ) : ℤ) :=
    (h.mul Epred_L).mcast (by omega : (2 : ℤ) + ((ℓ - 1 : ℕ) : ℤ) = ((ℓ + 1 : ℕ) : ℤ)) rfl
  let F : ModularForm ((Gamma1 L).map (mapGL ℝ)) ((ℓ + 1 : ℕ) : ℤ) :=
    (u : ℂ) • F₁ + F₂
  have hq_F : UpperHalfPlane.qExpansion 1 F =
      (u : ℂ) • UpperHalfPlane.qExpansion 1 F₁ +
        UpperHalfPlane.qExpansion 1 h * UpperHalfPlane.qExpansion 1 (E hk_pred) := by
    have h1L := TauCeti.one_mem_strictPeriods_Gamma1_map L
    rw [show F = (u : ℂ) • F₁ + F₂ from rfl,
      FunLike.coe_add, ModularForm.qExpansion_add one_pos h1L,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1L]
    congr 1; dsimp only [F₂]
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos h1L,
      ModularForm.coe_restrict]
  have hF₁_coeff (n : ℕ) : (UpperHalfPlane.qExpansion 1 F₁).coeff n =
      if d ∣ n then (UpperHalfPlane.qExpansion 1 (E hk_succ)).coeff (n / d) else 0 :=
    TauCeti.ModularForm.qExpansion_levelRaise_coeff one_mem_strictPeriods_SL hle_scale
      (E hk_succ) n
  refine ⟨m, F, ?_, ?_⟩
  · intro n
    rw [hq_F, map_add, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul]
    refine add_mem (mul_mem hu_mem ?_) ?_
    · rw [hF₁_coeff n]
      split_ifs
      · exact qExpansion_E_succ_mem_ratIntAtPrimeSubring hℓ h3 hk_succ (n / d)
      · exact zero_mem _
    · exact sum_mem fun ij _ ↦
        mul_mem (hh_mem ij.1) (qExpansion_E_pred_mem_ratIntAtPrimeSubring hℓ h3 hk_pred ij.2)
  · intro n
    rw [hq_F, hq_f, map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      smul_eq_mul, smul_eq_mul]
    have hdiff1 : IsRatIntModZeroAt ℓ
        ((u : ℂ) * ((UpperHalfPlane.qExpansion 1 F₁).coeff n -
          (UpperHalfPlane.qExpansion 1 e2s).coeff n)) := by
      refine IsRatIntModZeroAt.mul_left ?_ hu_mem
      rw [hF₁_coeff n, qExpansion_E2_scaleGL_coeff d n]
      split_ifs
      · exact isRatIntModZeroAt_E_succ_sub_E2 hℓ h3 hk_succ (n / d)
      · simp
    have hdiff2 : IsRatIntModZeroAt ℓ
        ((UpperHalfPlane.qExpansion 1 h * UpperHalfPlane.qExpansion 1 (E hk_pred)).coeff n -
          (UpperHalfPlane.qExpansion 1 h).coeff n) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ (UpperHalfPlane.qExpansion 1 h).coeff a *
            (UpperHalfPlane.qExpansion 1 (E hk_pred)).coeff b),
        Finset.sum_range_succ, Nat.sub_self, qExpansion_E_pred_coeff_zero hℓ h3 hk_pred,
        mul_one, add_sub_cancel_right]
      exact isRatIntModZeroAt_sum fun k hk ↦
        (isRatIntModZeroAt_E_pred_coeff hℓ h3 hk_pred
          (by have := Finset.mem_range.mp hk; omega)).mul_left (hh_mem k)
    convert hdiff1.add hdiff2 using 1; ring

end QuasiModularCongruences

end ModularForm

end
