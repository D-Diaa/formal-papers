module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Satake Parameter Predicates, Elementary Euler Bounds, and Gross Motive Factors

This module establishes the foundational complex Euler factor estimates, finite involution
positivity principle, polynomial perturbation bounds, unramified Gross motive Euler factor
$\Delta_{\mathrm{U}(m)}(q, \eta) = \prod_{k = 1}^m (1 - \eta^k q^{-k})^{-1}$, and unramified
Satake parameter predicates (`IsNonvanishingSatake`, `IsTemperedSatake`,
`IsConjugateSelfDualSatake`, `inertBaseChangeSatake`) for unitary groups $\mathrm{U}(m)$ attached
to a quadratic extension $E / F$.

## Main declarations

* `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.singleEulerFactor`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.prod_im_eq_zero_and_re_pos_of_involution`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.inv_one_sub_pow_sub_one_le`:
  elementary local Euler factor $(1 - z)^{-1}$, finite involution reality/positivity principle,
  and linearized finite-product perturbation inequalities.
* `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.grossMotiveDelta`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.grossMotiveDelta_real_pos`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.grossMotiveDelta_ne_zero`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.norm_grossMotiveDelta_sub_one_le`:
  local Gross motive Euler factor $\Delta_{\mathrm{U}(m)}(q, \eta)$, step recurrence, split/inert
  specializations, reality, strict positivity, and uniform $O(q^{-1})$ asymptotic bounds.
* `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.IsNonvanishingSatake`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.IsTemperedSatake`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.IsConjugateSelfDualSatake`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.inertBaseChangeSatake`:
  nonvanishing, tempered, and conjugate-self-dual Satake parameter predicates and unramified
  ${}^L\mathrm{U}(m) \to \mathrm{GL}_m(\mathbb{C})$ Frobenius base change.
-/

@[expose] public section

namespace UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler

open Complex Finset
open scoped Real

/-! ### Elementary Complex Euler Factors, Involution Positivity, and Perturbation Bounds -/

section SingleEulerFactor

/-- The elementary complex local Euler factor $(1 - z)^{-1}$ for $z \in \mathbb{C}$. -/
noncomputable def singleEulerFactor (z : ℂ) : ℂ := (1 - z)⁻¹

/-- Explicit inverse formula `singleEulerFactor z = (1 - z)⁻¹`. -/
theorem singleEulerFactor_eq_inv (z : ℂ) : singleEulerFactor z = (1 - z)⁻¹ := rfl

/-- At `z = 0`, `singleEulerFactor 0` evaluates to `1`. -/
@[simp]
theorem singleEulerFactor_zero : singleEulerFactor 0 = 1 := by simp [singleEulerFactor]

/-- `singleEulerFactor z` vanishes if and only if `z = 1`. -/
@[simp]
theorem singleEulerFactor_eq_zero_iff (z : ℂ) : singleEulerFactor z = 0 ↔ z = 1 := by
  rw [singleEulerFactor, inv_eq_zero, sub_eq_zero, eq_comm]

/-- For `z ≠ 1`, `singleEulerFactor z` is nonzero. -/
theorem singleEulerFactor_ne_zero {z : ℂ} (hz : z ≠ 1) : singleEulerFactor z ≠ 0 := by
  rwa [Ne, singleEulerFactor_eq_zero_iff]

/-- In the open unit disk `‖z‖ < 1`, `singleEulerFactor z` is nonzero. -/
theorem singleEulerFactor_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    singleEulerFactor z ≠ 0 := by
  refine singleEulerFactor_ne_zero fun h1 ↦ ?_
  rw [h1, norm_one] at hz
  exact lt_irrefl (1 : ℝ) hz

/-- Complex conjugation commutes with `singleEulerFactor`. -/
@[scoped simp]
theorem conj_singleEulerFactor (z : ℂ) :
    starRingEnd ℂ (singleEulerFactor z) = singleEulerFactor (starRingEnd ℂ z) := by
  simp [singleEulerFactor]

/-- Pairing `singleEulerFactor z` with its conjugate yields `(‖1 - z‖ ^ 2)⁻¹` in `ℂ`. -/
theorem singleEulerFactor_mul_conj (z : ℂ) :
    singleEulerFactor z * singleEulerFactor (starRingEnd ℂ z) = (((‖1 - z‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [← conj_singleEulerFactor, mul_conj, normSq_eq_norm_sq, singleEulerFactor, norm_inv, inv_pow,
    ofReal_inv, ofReal_pow]

/-- For any `z : ℂ` with `‖z‖ < 1`, `singleEulerFactor z` has strictly positive real part. -/
theorem singleEulerFactor_re_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (singleEulerFactor z).re := by
  rw [singleEulerFactor, inv_re]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz
    exact lt_irrefl (1 : ℝ) hz
  have hnum : 0 < (1 - z).re := by
    rw [sub_re, one_re]
    linarith [re_le_norm z]
  exact div_pos hnum (normSq_pos.mpr h1z)

/-- Quantitative perturbation bound `‖singleEulerFactor z - 1‖ ≤ ‖z‖ / (1 - ‖z‖)` for `‖z‖ < 1`. -/
theorem norm_singleEulerFactor_sub_one_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖singleEulerFactor z - 1‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz
    exact lt_irrefl (1 : ℝ) hz
  have heq : singleEulerFactor z - 1 = z / (1 - z) := by
    rw [singleEulerFactor, inv_eq_one_div, div_sub_one h1z]
    ring
  rw [heq, norm_div]
  have htri : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
  exact div_le_div_of_nonneg_left (norm_nonneg z) (sub_pos.mpr hz) htri

/-- Imaginary-pair polynomial product identity `(1 - s I) (1 + s I) = 1 + s ^ 2`. -/
theorem one_sub_mul_I_pair (s : ℂ) :
    (1 - s * Complex.I) * (1 - s * -Complex.I) = 1 + s ^ 2 := by
  calc
    (1 - s * Complex.I) * (1 - s * -Complex.I) = 1 - s ^ 2 * Complex.I ^ 2 := by ring
    _ = 1 - s ^ 2 * (-1) := by rw [I_sq]
    _ = 1 + s ^ 2 := by ring

/-- Concrete evaluation witness for `singleEulerFactor` at `z = 1 / 2`. -/
theorem singleEulerFactor_half_witness : singleEulerFactor (1 / 2 : ℂ) = 2 := by
  rw [singleEulerFactor]
  norm_num

/-- Concrete evaluation witness for `singleEulerFactor` on the conjugate imaginary pair `± I / 2`.
-/
theorem singleEulerFactor_imag_half_witness :
    singleEulerFactor (Complex.I / 2) * singleEulerFactor (-Complex.I / 2) = (4 / 5 : ℂ) := by
  rw [singleEulerFactor, singleEulerFactor, ← mul_inv]
  have hpair := one_sub_mul_I_pair (1 / 2 : ℂ)
  have heq : (1 - Complex.I / 2) * (1 - -Complex.I / 2) =
      (1 - (1 / 2 : ℂ) * Complex.I) * (1 - (1 / 2 : ℂ) * -Complex.I) := by ring
  rw [heq, hpair]
  norm_num

/-- Product of two real-positive complex numbers (`im = 0`, `0 < re`) is real and positive. -/
theorem mul_pos_re_zero_im {u v : ℂ} (hu_im : u.im = 0) (hu_re : 0 < u.re)
    (hv_im : v.im = 0) (hv_re : 0 < v.re) : (u * v).im = 0 ∧ 0 < (u * v).re := by
  rw [mul_im, mul_re, hu_im, hv_im]
  exact ⟨by ring, by linarith [mul_pos hu_re hv_re]⟩

/-- Quotient of two real-positive complex numbers (`im = 0`, `0 < re`) is real and positive. -/
theorem div_pos_re_zero_im {u v : ℂ} (hu_im : u.im = 0) (hu_re : 0 < u.re)
    (hv_im : v.im = 0) (hv_re : 0 < v.re) : (u / v).im = 0 ∧ 0 < (u / v).re := by
  have hu : u = (u.re : ℂ) := Complex.ext rfl (by simpa using hu_im)
  have hv : v = (v.re : ℂ) := Complex.ext rfl (by simpa using hv_im)
  rw [hu, hv, ← ofReal_div, ofReal_im, ofReal_re]
  exact ⟨rfl, div_pos hu_re hv_re⟩

/-- General finite-set involution reality and strict positivity principle: if `s` is stable under
an involution `τ` satisfying `f (τ x) = conj (f x)` and `0 < (f x).re` for all `x ∈ s`, then
`∏ x ∈ s, f x` has zero imaginary part and strictly positive real part. -/
theorem prod_im_eq_zero_and_re_pos_of_involution {ι : Type*}
    (s : Finset ι) (τ : ι → ι) (f : ι → ℂ) (hmem : ∀ x ∈ s, τ x ∈ s)
    (hinv : ∀ x ∈ s, τ (τ x) = x) (hconj : ∀ x ∈ s, f (τ x) = starRingEnd ℂ (f x))
    (hre : ∀ x ∈ s, 0 < (f x).re) : (∏ x ∈ s, f x).im = 0 ∧ 0 < (∏ x ∈ s, f x).re := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · by_cases hfix : τ a = a
      · let s' : Finset ι := s.erase a
        have hmem' : ∀ x ∈ s', τ x ∈ s' := fun x hx ↦ by
          have hxs : x ∈ s := mem_of_mem_erase hx
          refine mem_erase.mpr ⟨fun hτa ↦ ne_of_mem_erase hx ?_, hmem x hxs⟩
          rw [← hinv x hxs, hτa, hfix]
        obtain ⟨him', hpos'⟩ := ih s'.card (hn ▸ card_erase_lt_of_mem ha) s' hmem'
          (fun x hx ↦ hinv x (mem_of_mem_erase hx))
          (fun x hx ↦ hconj x (mem_of_mem_erase hx))
          (fun x hx ↦ hre x (mem_of_mem_erase hx)) rfl
        have hfa_im : (f a).im = 0 := conj_eq_iff_im.mp (by rw [← hconj a ha, hfix])
        rw [← mul_prod_erase s f ha]
        exact mul_pos_re_zero_im hfa_im (hre a ha) him' hpos'
      · have hτa_erase : τ a ∈ s.erase a := mem_erase.mpr ⟨hfix, hmem a ha⟩
        let s' : Finset ι := (s.erase a).erase (τ a)
        have hcard : s'.card < n :=
          hn ▸ lt_trans (card_erase_lt_of_mem hτa_erase) (card_erase_lt_of_mem ha)
        have hmem' : ∀ x ∈ s', τ x ∈ s' := fun x hx ↦ by
          have hx1 : x ∈ s.erase a := mem_of_mem_erase hx
          have hxs : x ∈ s := mem_of_mem_erase hx1
          refine mem_erase.mpr ⟨fun h1 ↦ ne_of_mem_erase hx1 ?_,
            mem_erase.mpr ⟨fun h2 ↦ ne_of_mem_erase hx ?_, hmem x hxs⟩⟩
          · rw [← hinv x hxs, h1, hinv a ha]
          · rw [← hinv x hxs, h2]
        obtain ⟨him', hpos'⟩ := ih s'.card hcard s' hmem'
          (fun x hx ↦ hinv x (mem_of_mem_erase (mem_of_mem_erase hx)))
          (fun x hx ↦ hconj x (mem_of_mem_erase (mem_of_mem_erase hx)))
          (fun x hx ↦ hre x (mem_of_mem_erase (mem_of_mem_erase hx))) rfl
        have hpair : f a * f (τ a) = ((normSq (f a) : ℝ) : ℂ) := by rw [hconj a ha, mul_conj]
        have hfa_ne : f a ≠ 0 := fun h0 ↦ by
          have hpos := hre a ha
          rw [h0, zero_re] at hpos
          exact lt_irrefl 0 hpos
        have hpair_re : 0 < (f a * f (τ a)).re := by
          rw [hpair, ofReal_re]
          exact normSq_pos.mpr hfa_ne
        rw [← mul_prod_erase s f ha, ← mul_prod_erase (s.erase a) f hτa_erase, ← mul_assoc]
        exact mul_pos_re_zero_im (by rw [hpair, ofReal_im]) hpair_re him' hpos'

/-- Monotonicity of `r ↦ r / (1 - r)` applied to `singleEulerFactor z - 1` for `‖z‖ ≤ r < 1`. -/
theorem norm_singleEulerFactor_le_rho {z : ℂ} {r : ℝ} (hr1 : r < 1) (hz : ‖z‖ ≤ r) :
    ‖singleEulerFactor z - 1‖ ≤ r / (1 - r) :=
  le_trans (norm_singleEulerFactor_sub_one_le (lt_of_le_of_lt hz hr1))
    (div_le_div₀ (le_trans (norm_nonneg z) hz) hz (sub_pos.mpr hr1) (sub_le_sub_left hz 1))

/-- Polynomial-factor perturbation bound `‖(1 - z) - 1‖ ≤ r / (1 - r)` for `‖z‖ ≤ r < 1`. -/
theorem norm_polyFactor_le_rho {z : ℂ} {r : ℝ} (hr1 : r < 1) (hz : ‖z‖ ≤ r) :
    ‖(1 - z) - 1‖ ≤ r / (1 - r) := by
  rw [show (1 - z) - 1 = -z by ring, norm_neg]
  have hr0 : 0 ≤ r := le_trans (norm_nonneg z) hz
  exact le_trans hz ((le_div_iff₀ (sub_pos.mpr hr1)).mpr (by nlinarith))

/-- Multiplicative composition law for `(1 + ρ) ^ N - 1` norm perturbation bounds. -/
theorem norm_mul_sub_one_le_pow {u v : ℂ} {ρ : ℝ} {M N : ℕ}
    (hu : ‖u - 1‖ ≤ (1 + ρ) ^ M - 1) (hv : ‖v - 1‖ ≤ (1 + ρ) ^ N - 1) :
    ‖u * v - 1‖ ≤ (1 + ρ) ^ (M + N) - 1 := by
  have hid : u * v - 1 = (u - 1) * (v - 1) + ((u - 1) + (v - 1)) := by ring
  have htri1 := norm_add_le ((u - 1) * (v - 1)) ((u - 1) + (v - 1))
  have htri2 := norm_add_le (u - 1) (v - 1)
  rw [← hid, norm_mul] at htri1
  have hmul : ‖u - 1‖ * ‖v - 1‖ ≤ ((1 + ρ) ^ M - 1) * ((1 + ρ) ^ N - 1) :=
    mul_le_mul hu hv (norm_nonneg (v - 1)) (le_trans (norm_nonneg (u - 1)) hu)
  have halg :
      ((1 + ρ) ^ M - 1) * ((1 + ρ) ^ N - 1) + (((1 + ρ) ^ M - 1) + ((1 + ρ) ^ N - 1)) =
        (1 + ρ) ^ (M + N) - 1 := by
    rw [pow_add]
    ring
  linarith

/-- Finite-product perturbation bound `‖(∏ x ∈ s, f x) - 1‖ ≤ (1 + ρ) ^ s.card - 1`. -/
theorem norm_prod_sub_one_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {ρ : ℝ} (hf : ∀ x ∈ s, ‖f x - 1‖ ≤ ρ) :
    ‖(∏ x ∈ s, f x) - 1‖ ≤ (1 + ρ) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.add_comm s.card 1]
    have ha1 : ‖f a - 1‖ ≤ (1 + ρ) ^ 1 - 1 := by
      linarith [hf a (mem_insert_self a s), pow_one (1 + ρ)]
    exact norm_mul_sub_one_le_pow ha1 (ih fun x hx ↦ hf x (mem_insert_of_mem hx))

private lemma one_sub_mul_le_one_sub_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * r ≤ (1 - r) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hr1)
    have hnr2 : 0 ≤ (N : ℝ) * (r * r) := by positivity
    nlinarith

/-- Linearized inverse-power bound `(1 + r / (1 - r)) ^ N - 1 ≤ 2 * N * r` whenever `1 ≤ N`,
`0 ≤ r`, and `N * r ≤ 1 / 2`. -/
theorem inv_one_sub_pow_sub_one_le {r : ℝ} {N : ℕ} (hN : 1 ≤ N) (hr0 : 0 ≤ r)
    (hNr : (N : ℝ) * r ≤ 1 / 2) : (1 + r / (1 - r)) ^ N - 1 ≤ 2 * (N : ℝ) * r := by
  have hr1 : r < 1 := by
    linarith [mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ N) hr0]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hbase : 1 + r / (1 - r) = (1 - r)⁻¹ := by
    field_simp [ne_of_gt h1r_pos]
    ring
  rw [hbase, inv_pow]
  have hw := one_sub_mul_le_one_sub_pow hr0 (le_of_lt hr1) N
  have hpow_ge : 1 / 2 ≤ (1 - r) ^ N := by linarith
  rw [inv_eq_one_div, div_sub_one (by linarith)]
  calc
    (1 - (1 - r) ^ N) / (1 - r) ^ N ≤ ((N : ℝ) * r) / (1 / 2) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hpow_ge
    _ = 2 * (N : ℝ) * r := by ring

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hle : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (mem_insert_self a s)
    have ha_le : f a ≤ g a := hle a (mem_insert_self a s)
    exact mul_le_mul ha_le
      (ih (fun x hx ↦ h0 x (mem_insert_of_mem hx)) (fun x hx ↦ hle x (mem_insert_of_mem hx)))
      (prod_nonneg fun x hx ↦ h0 x (mem_insert_of_mem hx)) (le_trans ha0 ha_le)

private lemma real_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h1 : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  simpa using real_prod_le_prod s (f := fun _ ↦ (1 : ℝ)) (g := f) (fun _ _ ↦ zero_le_one) h1

end SingleEulerFactor

/-! ### Unramified Quadratic Sign and Gross Motive Factor $\Delta_{\mathrm{U}(m)}(q, \eta)$ -/

section GrossMotive

/-- The local Gross motive Euler factor
$\Delta_{\mathrm{U}(m)}(q, \eta) = \prod_{k = 1}^m (1 - \eta^k q^{-k})^{-1}$. -/
noncomputable def grossMotiveDelta (m : ℕ) (q : ℝ) (η : ℤ) : ℂ :=
  ∏ k ∈ Icc 1 m, singleEulerFactor ((η : ℂ) ^ k * ((q : ℂ) ^ k)⁻¹)

/-- At rank `m = 0`, `grossMotiveDelta 0 q η = 1`. -/
@[simp]
theorem grossMotiveDelta_zero (q : ℝ) (η : ℤ) : grossMotiveDelta 0 q η = 1 := by
  simp [grossMotiveDelta]

/-- Step recurrence for the Gross motive factor from rank `m` to `m + 1`. -/
theorem grossMotiveDelta_succ (m : ℕ) (q : ℝ) (η : ℤ) :
    grossMotiveDelta (m + 1) q η =
      grossMotiveDelta m q η *
        singleEulerFactor ((η : ℂ) ^ (m + 1) * ((q : ℂ) ^ (m + 1))⁻¹) := by
  rw [grossMotiveDelta, grossMotiveDelta, prod_Icc_succ_top (Nat.succ_pos m)]

/-- Closed form of `grossMotiveDelta` at rank `m = 1`. -/
@[simp]
theorem grossMotiveDelta_one (q : ℝ) (η : ℤ) :
    grossMotiveDelta 1 q η = (1 - (η : ℂ) * (q : ℂ)⁻¹)⁻¹ := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, grossMotiveDelta_succ, grossMotiveDelta_zero, one_mul, pow_one,
    pow_one, singleEulerFactor]

/-- Closed form of `grossMotiveDelta` at rank `m = 2`. -/
theorem grossMotiveDelta_two (q : ℝ) (η : ℤ) :
    grossMotiveDelta 2 q η =
      (1 - (η : ℂ) * (q : ℂ)⁻¹)⁻¹ * (1 - (η : ℂ) ^ 2 * ((q : ℂ) ^ 2)⁻¹)⁻¹ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, grossMotiveDelta_succ, grossMotiveDelta_one,
    singleEulerFactor]

/-- Split-place specialization (`η = 1`) of `grossMotiveDelta`. -/
theorem grossMotiveDelta_split (m : ℕ) (q : ℝ) :
    grossMotiveDelta m q 1 = ∏ k ∈ Icc 1 m, (1 - ((q : ℂ) ^ k)⁻¹)⁻¹ := by
  simp [grossMotiveDelta, singleEulerFactor]

/-- Inert-place specialization (`η = -1`) of `grossMotiveDelta`. -/
theorem grossMotiveDelta_inert (m : ℕ) (q : ℝ) :
    grossMotiveDelta m q (-1) = ∏ k ∈ Icc 1 m, (1 - (-1 : ℂ) ^ k * ((q : ℂ) ^ k)⁻¹)⁻¹ := by
  simp [grossMotiveDelta, singleEulerFactor]

/-- Inert rank-one Gross motive factor $\Delta_{\mathrm{U}(1)}(q, -1) = (1 + q^{-1})^{-1}$. -/
theorem grossMotiveDelta_inert_one (q : ℝ) :
    grossMotiveDelta 1 q (-1) = (1 + (q : ℂ)⁻¹)⁻¹ := by
  rw [grossMotiveDelta_one]
  push_cast
  ring_nf

/-- Inert rank-two Gross motive factor
$\Delta_{\mathrm{U}(2)}(q, -1) = (1 + q^{-1})^{-1} (1 - q^{-2})^{-1}$. -/
theorem grossMotiveDelta_inert_two (q : ℝ) :
    grossMotiveDelta 2 q (-1) = (1 + (q : ℂ)⁻¹)⁻¹ * (1 - ((q : ℂ) ^ 2)⁻¹)⁻¹ := by
  rw [grossMotiveDelta_two]
  push_cast
  ring_nf

/-- Real-valued representation of `grossMotiveDelta m q η` inside `ℂ`. -/
theorem grossMotiveDelta_eq_ofReal (m : ℕ) (q : ℝ) (η : ℤ) :
    grossMotiveDelta m q η = ((∏ k ∈ Icc 1 m, (1 - (η : ℝ) ^ k * (q ^ k)⁻¹)⁻¹ : ℝ) : ℂ) := by
  rw [grossMotiveDelta, ofReal_prod]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [singleEulerFactor]
  push_cast
  rfl

/-- `grossMotiveDelta m q η` always has zero imaginary part. -/
@[scoped simp]
theorem grossMotiveDelta_im_eq_zero (m : ℕ) (q : ℝ) (η : ℤ) :
    (grossMotiveDelta m q η).im = 0 := by
  rw [grossMotiveDelta_eq_ofReal, ofReal_im]

/-- An integer quadratic sign `η` with `η ^ 2 = 1` has real absolute value `1`. -/
theorem eta_abs_eq_one {η : ℤ} (hη : η ^ 2 = 1) : |(η : ℝ)| = 1 := by
  have hcast : ((η : ℝ)) ^ 2 = 1 := by exact_mod_cast hη
  exact sq_eq_one_iff.mp (by rwa [sq_abs]) |>.resolve_right
    (fun hneg ↦ by linarith [abs_nonneg (η : ℝ)])

private lemma eta_term_bounds {q : ℝ} (hq : 1 < q) {η : ℤ} (hη : η ^ 2 = 1) {k : ℕ}
    (hk : 1 ≤ k) :
    -(q ^ k)⁻¹ ≤ (η : ℝ) ^ k * (q ^ k)⁻¹ ∧
      (η : ℝ) ^ k * (q ^ k)⁻¹ ≤ (q ^ k)⁻¹ ∧ (q ^ k)⁻¹ < 1 := by
  have hqinv : (q ^ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega))
  have hqinv_pos : 0 < (q ^ k)⁻¹ := by positivity
  have habs : |(η : ℝ) ^ k * (q ^ k)⁻¹| = (q ^ k)⁻¹ := by
    rw [abs_mul, abs_pow, eta_abs_eq_one hη, one_pow, one_mul, abs_of_pos hqinv_pos]
  exact ⟨by linarith [neg_abs_le ((η : ℝ) ^ k * (q ^ k)⁻¹)],
    by linarith [le_abs_self ((η : ℝ) ^ k * (q ^ k)⁻¹)], hqinv⟩

/-- For `1 < q` and `η ^ 2 = 1`, `grossMotiveDelta m q η` has strictly positive real part. -/
theorem grossMotiveDelta_real_pos {q : ℝ} (hq : 1 < q) {η : ℤ} (hη : η ^ 2 = 1) (m : ℕ) :
    0 < (grossMotiveDelta m q η).re := by
  rw [grossMotiveDelta_eq_ofReal, ofReal_re]
  refine prod_pos fun k hk ↦ ?_
  obtain ⟨_, hle, hlt⟩ := eta_term_bounds hq hη (mem_Icc.mp hk).1
  exact inv_pos.mpr (by linarith)

/-- For `1 < q` and `η ^ 2 = 1`, `grossMotiveDelta m q η` is nonzero. -/
theorem grossMotiveDelta_ne_zero {q : ℝ} (hq : 1 < q) {η : ℤ} (hη : η ^ 2 = 1) (m : ℕ) :
    grossMotiveDelta m q η ≠ 0 := by
  intro h0
  have hpos := grossMotiveDelta_real_pos hq hη m
  rw [h0, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Two-sided real Euler comparison bounds for `grossMotiveDelta m q η`. -/
theorem grossMotiveDelta_re_bounds {q : ℝ} (hq : 1 < q) {η : ℤ} (hη : η ^ 2 = 1) (m : ℕ) :
    (∏ k ∈ Icc 1 m, (1 + (q ^ k)⁻¹)⁻¹) ≤ (grossMotiveDelta m q η).re ∧
      (grossMotiveDelta m q η).re ≤ ∏ k ∈ Icc 1 m, (1 - (q ^ k)⁻¹)⁻¹ := by
  rw [grossMotiveDelta_eq_ofReal, ofReal_re]
  constructor
  · refine real_prod_le_prod (Icc 1 m) (fun k _ ↦ by positivity) fun k hk ↦ ?_
    obtain ⟨hge, hle, hlt⟩ := eta_term_bounds hq hη (mem_Icc.mp hk).1
    exact inv_anti₀ (by linarith) (by linarith)
  · refine real_prod_le_prod (Icc 1 m) (fun k hk ↦ ?_) fun k hk ↦ ?_
    · obtain ⟨_, hle, hlt⟩ := eta_term_bounds hq hη (mem_Icc.mp hk).1
      exact le_of_lt (inv_pos.mpr (by linarith))
    · obtain ⟨_, hle, hlt⟩ := eta_term_bounds hq hη (mem_Icc.mp hk).1
      exact inv_anti₀ (by linarith) (by linarith)

/-- At a split place (`η = 1`), `1 < (grossMotiveDelta m q 1).re` for `1 ≤ m` and `1 < q`. -/
theorem grossMotiveDelta_split_re_gt_one {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) :
    1 < (grossMotiveDelta m q 1).re := by
  rw [grossMotiveDelta_eq_ofReal, ofReal_re]
  have hmem1 : (1 : ℕ) ∈ Icc 1 m := mem_Icc.mpr ⟨le_refl 1, hm⟩
  rw [← mul_prod_erase (Icc 1 m) _ hmem1]
  have h1_gt : 1 < (1 - (1 : ℝ) ^ 1 * (q ^ 1)⁻¹)⁻¹ := by
    rw [one_pow, pow_one, one_mul]
    exact (one_lt_inv₀ (by linarith [inv_lt_one_of_one_lt₀ hq])).mpr
      (by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < q)])
  have hrest_ge : 1 ≤ ∏ x ∈ (Icc 1 m).erase 1, (1 - (1 : ℝ) ^ x * (q ^ x)⁻¹)⁻¹ := by
    refine real_one_le_prod ((Icc 1 m).erase 1) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp (mem_of_mem_erase hk)).1
    have hqinv_pos : 0 < (q ^ k)⁻¹ := by positivity
    have hqinv_lt : (q ^ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega))
    rw [one_pow, one_mul]
    exact le_of_lt ((one_lt_inv₀ (by linarith)).mpr (by linarith))
  nlinarith

/-- Perturbation bound `‖grossMotiveDelta m q η - 1‖ ≤ (1 + r / (1 - r)) ^ m - 1` whenever
`1 < q`, `q⁻¹ ≤ r < 1`, and `η ^ 2 = 1`. -/
theorem norm_grossMotiveDelta_le_pow {q r : ℝ} (hq : 1 < q) (hr1 : r < 1) (hqinv : q⁻¹ ≤ r)
    {η : ℤ} (hη : η ^ 2 = 1) (m : ℕ) :
    ‖grossMotiveDelta m q η - 1‖ ≤ (1 + r / (1 - r)) ^ m - 1 := by
  rw [grossMotiveDelta]
  have hraw := norm_prod_sub_one_le_pow (Icc 1 m)
    (fun k ↦ singleEulerFactor ((η : ℂ) ^ k * ((q : ℂ) ^ k)⁻¹)) fun k hk ↦ by
      refine norm_singleEulerFactor_le_rho hr1 ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hη_norm : ‖(η : ℂ)‖ = 1 := by
        rw [← ofReal_intCast, norm_real, Real.norm_eq_abs]
        exact eta_abs_eq_one hη
      rw [norm_mul, norm_pow, hη_norm, one_pow, one_mul, norm_inv, norm_pow, norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < q)]
      have hqk : q ^ 1 ≤ q ^ k := pow_le_pow_right₀ (le_of_lt hq) hk1
      rw [pow_one] at hqk
      exact le_trans (inv_anti₀ (by linarith) hqk) hqinv
  simpa using hraw

/-- Uniform $O(q^{-1})$ asymptotic bound `‖grossMotiveDelta m q η - 1‖ ≤ (q - 2)⁻¹` valid for all
ranks `m : ℕ`, `2 < q`, and `η ^ 2 = 1`. -/
theorem norm_grossMotiveDelta_sub_one_le {q : ℝ} (hq : 2 < q) {η : ℤ} (hη : η ^ 2 = 1) (m : ℕ) :
    ‖grossMotiveDelta m q η - 1‖ ≤ (q - 2)⁻¹ := by
  have hq1 : 1 < q := by linarith
  have htel : ∀ n : ℕ, (q - 1) * ∑ k ∈ Icc 1 n, (q ^ k)⁻¹ = 1 - (q ^ n)⁻¹ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos n), mul_add, ih, pow_succ, mul_inv]
      field_simp [pow_ne_zero n (by linarith : q ≠ 0), (by linarith : q ≠ 0)]
      ring
  have hq1_pos : 0 < q - 1 := by linarith
  have hq2_pos : 0 < q - 2 := by linarith
  have hsum_le : ∑ k ∈ Icc 1 m, (q ^ k)⁻¹ ≤ (q - 1)⁻¹ := by
    have hqm_pos : 0 ≤ (q ^ m)⁻¹ := by positivity
    calc
      ∑ k ∈ Icc 1 m, (q ^ k)⁻¹ = ((q - 1) * ∑ k ∈ Icc 1 m, (q ^ k)⁻¹) / (q - 1) := by
        field_simp [ne_of_gt hq1_pos]
      _ ≤ 1 / (q - 1) := div_le_div_of_nonneg_right (by linarith [htel m]) (le_of_lt hq1_pos)
      _ = (q - 1)⁻¹ := one_div (q - 1)
  have hweier : ∀ n : ℕ, 1 - ∑ k ∈ Icc 1 n, (q ^ k)⁻¹ ≤ ∏ k ∈ Icc 1 n, (1 - (q ^ k)⁻¹) :=
    fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_Icc_succ_top (Nat.succ_pos n), prod_Icc_succ_top (Nat.succ_pos n)]
        have hinv_lt : (q ^ (n + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega))
        have hinv_nn : 0 ≤ (q ^ (n + 1))⁻¹ := by positivity
        have hsum_nn : 0 ≤ ∑ k ∈ Icc 1 n, (q ^ k)⁻¹ := sum_nonneg fun _ _ ↦ by positivity
        have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - (q ^ (n + 1))⁻¹)
        nlinarith
  obtain ⟨hlow, hhigh⟩ := grossMotiveDelta_re_bounds hq1 hη m
  rw [grossMotiveDelta_eq_ofReal, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  rw [grossMotiveDelta_eq_ofReal, ofReal_re] at hlow hhigh
  have hlow_step : ∏ k ∈ Icc 1 m, (1 - (q ^ k)⁻¹) ≤ ∏ k ∈ Icc 1 m, (1 + (q ^ k)⁻¹)⁻¹ :=
    real_prod_le_prod (Icc 1 m)
      (fun k hk ↦ by
        have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
        linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega : k ≠ 0))])
      (fun k _ ↦ by
        let x : ℝ := (q ^ k)⁻¹
        have hx : 0 ≤ x := by positivity
        change 1 - x ≤ (1 + x)⁻¹
        rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg x])
  have hfrac_eq : 1 - (q - 1)⁻¹ = (q - 2) / (q - 1) := by
    field_simp [ne_of_gt hq1_pos]
    ring
  have hupper_inv : ∏ k ∈ Icc 1 m, (1 - (q ^ k)⁻¹)⁻¹ ≤ 1 + (q - 2)⁻¹ := by
    rw [prod_inv_distrib]
    calc
      (∏ k ∈ Icc 1 m, (1 - (q ^ k)⁻¹))⁻¹ ≤ ((q - 2) / (q - 1))⁻¹ :=
        inv_anti₀ (div_pos hq2_pos hq1_pos) (by linarith [hweier m])
      _ = 1 + (q - 2)⁻¹ := by
        rw [inv_div]
        field_simp [ne_of_gt hq2_pos]
        ring
  have hinv_le : (q - 1)⁻¹ ≤ (q - 2)⁻¹ := inv_anti₀ hq2_pos (by linarith)
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith [hweier m]⟩

/-- Concrete evaluation witness for `grossMotiveDelta` at a split place (`m = 2, q = 3, η = 1`). -/
theorem grossMotiveDelta_split_two_three_witness : grossMotiveDelta 2 3 1 = (27 / 16 : ℂ) := by
  rw [grossMotiveDelta_two]
  norm_num

/-- Concrete evaluation witness for `grossMotiveDelta` at an inert place (`m = 2, q = 5, η = -1`).
-/
theorem grossMotiveDelta_inert_two_five_witness : grossMotiveDelta 2 5 (-1) = (125 / 144 : ℂ) := by
  rw [grossMotiveDelta_inert_two]
  norm_num

end GrossMotive

/-! ### Unramified Satake Parameter Predicates and Frobenius Base Change -/

section SatakeParameters

/-- Predicate asserting that every coordinate of `α : Fin m → ℂ` is nonzero in `ℂ`. -/
def IsNonvanishingSatake {m : ℕ} (α : Fin m → ℂ) : Prop := ∀ i : Fin m, α i ≠ 0

/-- Coordinatewise nonvanishing projection for `IsNonvanishingSatake`. -/
theorem IsNonvanishingSatake.ne_zero {m : ℕ} {α : Fin m → ℂ} (hα : IsNonvanishingSatake α)
    (i : Fin m) : α i ≠ 0 := hα i

/-- Constructor for `IsNonvanishingSatake` from coordinatewise nonvanishing. -/
theorem isNonvanishingSatake_of_forall {m : ℕ} {α : Fin m → ℂ} (h : ∀ i : Fin m, α i ≠ 0) :
    IsNonvanishingSatake α := h

/-- The constant unit parameter `fun _ ↦ 1` satisfies `IsNonvanishingSatake`. -/
@[simp]
theorem isNonvanishingSatake_ones (m : ℕ) : IsNonvanishingSatake (fun _ : Fin m ↦ (1 : ℂ)) :=
  fun _ ↦ one_ne_zero

/-- Concrete imaginary-pair witness `![I, -I]` satisfying `IsNonvanishingSatake`. -/
theorem isNonvanishingSatake_imagPair : IsNonvanishingSatake ![Complex.I, -Complex.I] := by
  intro i
  fin_cases i
  · exact I_ne_zero
  · exact neg_ne_zero.mpr I_ne_zero

/-- `IsNonvanishingSatake` is preserved under Weyl permutations `Equiv.Perm (Fin m)`. -/
theorem IsNonvanishingSatake.comp_perm {m : ℕ} {α : Fin m → ℂ} (hα : IsNonvanishingSatake α)
    (σ : Equiv.Perm (Fin m)) : IsNonvanishingSatake (α ∘ σ) := fun i ↦ hα (σ i)

/-- `IsNonvanishingSatake` is preserved under coordinatewise inversion. -/
theorem IsNonvanishingSatake.inv {m : ℕ} {α : Fin m → ℂ} (hα : IsNonvanishingSatake α) :
    IsNonvanishingSatake (fun i ↦ (α i)⁻¹) := fun i ↦ inv_ne_zero (hα i)

/-- Temperedness predicate (`‖α i‖ = 1` for every coordinate `i`) for `α : Fin m → ℂ`. -/
def IsTemperedSatake {m : ℕ} (α : Fin m → ℂ) : Prop := ∀ i : Fin m, ‖α i‖ = 1

/-- Coordinatewise unit-norm projection for `IsTemperedSatake`. -/
theorem IsTemperedSatake.norm_eq_one {m : ℕ} {α : Fin m → ℂ} (hα : IsTemperedSatake α)
    (i : Fin m) : ‖α i‖ = 1 := hα i

/-- Constructor for `IsTemperedSatake` from coordinatewise unit norm. -/
theorem isTemperedSatake_of_forall {m : ℕ} {α : Fin m → ℂ} (h : ∀ i : Fin m, ‖α i‖ = 1) :
    IsTemperedSatake α := h

/-- Every coordinate of a tempered Satake parameter is nonzero. -/
theorem IsTemperedSatake.ne_zero {m : ℕ} {α : Fin m → ℂ} (hα : IsTemperedSatake α) (i : Fin m) :
    α i ≠ 0 := fun h0 ↦ by
  have hn := hα i
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- Every tempered Satake parameter satisfies `IsNonvanishingSatake`. -/
theorem IsTemperedSatake.isNonvanishing {m : ℕ} {α : Fin m → ℂ} (hα : IsTemperedSatake α) :
    IsNonvanishingSatake α := fun i ↦ hα.ne_zero i

/-- On the unit circle (`IsTemperedSatake α`), `(α i)⁻¹ = conj (α i)`. -/
theorem IsTemperedSatake.inv_eq_conj {m : ℕ} {α : Fin m → ℂ} (hα : IsTemperedSatake α)
    (i : Fin m) : (α i)⁻¹ = starRingEnd ℂ (α i) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_conj, normSq_eq_norm_sq, hα i, one_pow, ofReal_one]

/-- `IsTemperedSatake` is preserved under Weyl permutations `Equiv.Perm (Fin m)`. -/
theorem IsTemperedSatake.comp_perm {m : ℕ} {α : Fin m → ℂ} (hα : IsTemperedSatake α)
    (σ : Equiv.Perm (Fin m)) : IsTemperedSatake (α ∘ σ) := fun i ↦ hα (σ i)

/-- `IsTemperedSatake` is preserved under coordinatewise inversion. -/
theorem IsTemperedSatake.inv {m : ℕ} {α : Fin m → ℂ} (hα : IsTemperedSatake α) :
    IsTemperedSatake (fun i ↦ (α i)⁻¹) := fun i ↦ by rw [norm_inv, hα i, inv_one]

/-- The constant unit parameter `fun _ ↦ 1` satisfies `IsTemperedSatake`. -/
@[simp]
theorem isTemperedSatake_ones (m : ℕ) : IsTemperedSatake (fun _ : Fin m ↦ (1 : ℂ)) :=
  fun _ ↦ norm_one

/-- Concrete imaginary-pair witness `![I, -I]` satisfying `IsTemperedSatake`. -/
theorem isTemperedSatake_imagPair : IsTemperedSatake ![Complex.I, -Complex.I] := by
  intro i
  fin_cases i
  · exact norm_I
  · simp [norm_I]

/-- Conjugate-self-duality predicate `Γ (Fin.rev i) = (Γ i)⁻¹` on `Fin m → ℂ`. -/
def IsConjugateSelfDualSatake {m : ℕ} (Γ : Fin m → ℂ) : Prop :=
  ∀ i : Fin m, Γ (Fin.rev i) = (Γ i)⁻¹

/-- The constant unit parameter `fun _ ↦ 1` satisfies `IsConjugateSelfDualSatake`. -/
@[simp]
theorem isConjugateSelfDualSatake_ones (m : ℕ) :
    IsConjugateSelfDualSatake (fun _ : Fin m ↦ (1 : ℂ)) := fun _ ↦ inv_one.symm

/-- Concrete imaginary-pair witness `![I, -I]` satisfying `IsConjugateSelfDualSatake`. -/
theorem isConjugateSelfDualSatake_imagPair :
    IsConjugateSelfDualSatake ![Complex.I, -Complex.I] := by
  intro i
  fin_cases i
  · change ![Complex.I, -Complex.I] 1 = (Complex.I)⁻¹
    simp [inv_I]
  · change ![Complex.I, -Complex.I] 0 = (-Complex.I)⁻¹
    rw [inv_neg, inv_I, neg_neg]
    rfl

/-- For a tempered conjugate-self-dual Satake parameter `Γ`, `Γ (Fin.rev i) = conj (Γ i)`. -/
theorem IsConjugateSelfDualSatake.rev_eq_conj {m : ℕ} {Γ : Fin m → ℂ}
    (hΓ_sd : IsConjugateSelfDualSatake Γ) (hΓ_temp : IsTemperedSatake Γ) (i : Fin m) :
    Γ (Fin.rev i) = starRingEnd ℂ (Γ i) := by
  rw [hΓ_sd i, hΓ_temp.inv_eq_conj i]

/-- Unramified quadratic base-change map `d ↦ (i ↦ d i * (d (Fin.rev i))⁻¹)` on
${}^L\mathrm{U}(m) = \mathrm{GL}_m(\mathbb{C}) \rtimes \{1, \sigma\}$. -/
noncomputable def inertBaseChangeSatake {m : ℕ} (d : Fin m → ℂ) : Fin m → ℂ :=
  fun i ↦ d i * (d (Fin.rev i))⁻¹

/-- Coordinatewise evaluation of `inertBaseChangeSatake`. -/
@[simp]
theorem inertBaseChangeSatake_apply {m : ℕ} (d : Fin m → ℂ) (i : Fin m) :
    inertBaseChangeSatake d i = d i * (d (Fin.rev i))⁻¹ := rfl

/-- Base change of `fun _ ↦ 1` is `fun _ ↦ 1`. -/
@[simp]
theorem inertBaseChangeSatake_ones (m : ℕ) :
    inertBaseChangeSatake (fun _ : Fin m ↦ (1 : ℂ)) = fun _ ↦ 1 := by
  ext i
  simp [inertBaseChangeSatake]

/-- Concrete rank-two evaluation `inertBaseChangeSatake ![c, 1] = ![c, c⁻¹]`. -/
theorem inertBaseChangeSatake_pair_witness (c : ℂ) :
    inertBaseChangeSatake ![c, 1] = ![c, c⁻¹] := by
  ext i
  fin_cases i
  · change c * (1 : ℂ)⁻¹ = c
    simp
  · change (1 : ℂ) * c⁻¹ = c⁻¹
    simp

/-- `inertBaseChangeSatake d` is unconditionally conjugate-self-dual for every `d : Fin m → ℂ`. -/
theorem isConjugateSelfDualSatake_inertBaseChange {m : ℕ} (d : Fin m → ℂ) :
    IsConjugateSelfDualSatake (inertBaseChangeSatake d) := fun i ↦ by
  rw [inertBaseChangeSatake_apply, inertBaseChangeSatake_apply, Fin.rev_rev, mul_inv, inv_inv,
    mul_comm]

/-- `inertBaseChangeSatake` preserves `IsTemperedSatake`. -/
theorem isTemperedSatake_inertBaseChange {m : ℕ} {d : Fin m → ℂ} (hd : IsTemperedSatake d) :
    IsTemperedSatake (inertBaseChangeSatake d) := fun i ↦ by
  rw [inertBaseChangeSatake_apply, norm_mul, norm_inv, hd i, hd (Fin.rev i), inv_one, mul_one]

end SatakeParameters

end UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler
