/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Divisors
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelJacobiBase

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eichler--Zagier Index-Raising Operators $U_\ell$ and $V_\ell$ and Commutation Laws

Constructs the Eichler--Zagier index-raising operators $U_\ell : J_{k, m} \to J_{k, m \ell^2}$
and $V_\ell : J_{k, m} \to J_{k, m \ell}$ on formal Jacobi Fourier expansions over arbitrary
commutative rings $R$:

1. **Index-raising operator $U_\ell$**: defines `jacFormUOp` ($\phi(\tau, z) \mapsto
   \phi(\tau, \ell z)$), proves linearity, base-change equivariance, preservation of discriminant
   support, cuspidality, theta-decomposition invariance, and weight-$k$ parity, exact commutation
   with `jacFormParityOp`, exact Heisenberg shear intertwining $S_\lambda \circ U_\ell =
   U_\ell \circ S_{\ell \lambda}$, multiplicativity $U_{\ell_1} \circ U_{\ell_2} =
   U_{\ell_1 \ell_2}$, and commutativity $U_{\ell_1} U_{\ell_2} = U_{\ell_2} U_{\ell_1}$.
2. **Index-raising Hecke operator $V_\ell$**: defines `jacFormVOp`
   ($(V_\ell \phi)(n, r) = \sum_{a \mid \gcd(n, |r|, \ell)} a^{k - 1} c(n \ell / a^2, r / a)$,
   using truncated natural-number subtraction `k - 1`, which coincides with the classical
   weight-$k$ operator for $k \ge 1$ and evaluates with exponent `0` at $k = 0$), proves
   linearity, base-change equivariance, constant-term formula
   $(V_\ell \phi)(0, 0) = \sigma_{k - 1}(\ell) c(0, 0)$, preservation of support, cuspidality,
   theta-decomposition invariance, and weight-$k$ parity, and exact parity commutation.
3. **Exact Eichler--Zagier commutation and composition laws**: proves $V_{\ell_1} \circ
   U_{\ell_2} = U_{\ell_2} \circ V_{\ell_1}$ for all $\ell_1, \ell_2 \in \mathbb{N}$, the full
   composition law $V_{\ell_1} \circ V_{\ell_2} = \sum_{d \mid \gcd(\ell_1, \ell_2)} d^{k - 1}
   V_{\ell_1 \ell_2 / d^2} \circ U_d$ via an explicit divisor-interval bijection on each product
   fiber, coprime multiplicativity $V_{\ell_1} \circ V_{\ell_2} = V_{\ell_1 \ell_2}$, and
   unconditional commutativity $V_{\ell_1} \circ V_{\ell_2} = V_{\ell_2} \circ V_{\ell_1}$ for
   all $\ell_1, \ell_2 > 0$.

## Main definitions

* `jacFormUOp`: Eichler--Zagier index-raising operator $U_\ell : J_{k, m} \to J_{k, m \ell^2}$.
* `jacFormVOp`: Eichler--Zagier index-raising Hecke operator $V_\ell : J_{k, m} \to J_{k, m \ell}$.

## Main results

* `jacForm_uOp_isThetaInvariant`, `jacForm_parityOp_uOp`, `jacForm_shearOp_uOp`,
  `jacForm_uOp_mul_coeff`, `jacForm_uOp_comm_coeff`.
* `jacForm_vOp_isThetaInvariant`, `jacForm_parityOp_vOp`, `jacForm_vOp_uOp_comm`.
* `jacForm_vOp_vOp_comp`, `jacForm_vOp_mul_coprime`, `jacForm_vOp_comm`.

## References

* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics **55**,
  Birkhäuser, Boston, 1985, Chapter I (§4, Proposition 4.1 and Theorem 4.2).
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

section IndexRaisingOperators

variable {R S : Type*}

private lemma jacForm_ediv_ediv {r : ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (har : (a : ℤ) ∣ r) (hbr : (b : ℤ) ∣ (r / (a : ℤ))) :
    (r / (a : ℤ)) / (b : ℤ) = r / ((a * b : ℕ) : ℤ) := by
  have hab : ((a * b : ℕ) : ℤ) ∣ r := by
    rcases hbr with ⟨q, hq⟩
    exact ⟨q, by rw [← Int.mul_ediv_cancel' har, hq]; push_cast; ring⟩
  apply mul_left_cancel₀ (Int.natCast_pos.mpr (Nat.mul_pos ha hb)).ne'
  rw [Int.mul_ediv_cancel' hab]
  calc ((a * b : ℕ) : ℤ) * ((r / (a : ℤ)) / (b : ℤ))
      = (a : ℤ) * ((b : ℤ) * ((r / (a : ℤ)) / (b : ℤ))) := by push_cast; ring
    _ = (a : ℤ) * (r / (a : ℤ)) := by rw [Int.mul_ediv_cancel' hbr]
    _ = r := Int.mul_ediv_cancel' har

private lemma jacForm_div_sq_mul {n l₁ l₂ a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ha2 : a ^ 2 ∣ n * l₁) (hb2 : b ^ 2 ∣ (n * l₁ / a ^ 2) * l₂) :
    (n * l₁ / a ^ 2) * l₂ / b ^ 2 = n * (l₁ * l₂) / (a * b) ^ 2 := by
  have hab2 : (a * b) ^ 2 ∣ n * (l₁ * l₂) := by
    rw [mul_pow, ← Nat.mul_assoc, ← Nat.mul_div_cancel' ha2, Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left (a ^ 2) hb2
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.mul_pos ha hb))
  rw [Nat.mul_div_cancel' hab2]
  calc (a * b) ^ 2 * ((n * l₁ / a ^ 2) * l₂ / b ^ 2)
      = a ^ 2 * (b ^ 2 * ((n * l₁ / a ^ 2) * l₂ / b ^ 2)) := by ring
    _ = a ^ 2 * ((n * l₁ / a ^ 2) * l₂) := by rw [Nat.mul_div_cancel' hb2]
    _ = (a ^ 2 * (n * l₁ / a ^ 2)) * l₂ := by ring
    _ = n * (l₁ * l₂) := by rw [Nat.mul_div_cancel' ha2]; ring

/-- Eichler--Zagier index-raising operator $U_\ell : J_{k, m} \to J_{k, m \ell^2}$, corresponding
to $\phi(\tau, z) \mapsto \phi(\tau, \ell z)$ (vanishing for $\ell = 0$). -/
@[expose]
def jacFormUOp [Zero R] (m l : ℕ) (φ : JacFormExp m R) : JacFormExp (m * l ^ 2) R :=
  ⟨fun n r ↦ if 0 < l ∧ (l : ℤ) ∣ r then φ.coeff n (r / (l : ℤ)) else 0⟩

/-- Coefficient formula for `jacFormUOp`. -/
theorem jacForm_coeff_uOp [Zero R] (m l : ℕ) (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (jacFormUOp m l φ).coeff n r =
      if 0 < l ∧ (l : ℤ) ∣ r then φ.coeff n (r / (l : ℤ)) else 0 := rfl

/-- Coefficient of `jacFormUOp` when $\ell > 0$ and $\ell \mid r$. -/
theorem jacForm_coeff_uOp_of_dvd [Zero R] {m l : ℕ} (hl : 0 < l) (φ : JacFormExp m R)
    (n : ℕ) {r : ℤ} (hr : (l : ℤ) ∣ r) :
    (jacFormUOp m l φ).coeff n r = φ.coeff n (r / (l : ℤ)) := by
  rw [jacForm_coeff_uOp, ite_eq_left ⟨hl, hr⟩]

/-- `jacFormUOp` at $\ell = 1$ leaves Fourier coefficients unchanged. -/
theorem jacForm_uOp_one_coeff [Zero R] (m : ℕ) (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (jacFormUOp m 1 φ).coeff n r = φ.coeff n r := by
  simp [jacFormUOp]

/-- `jacFormUOp` is additive, $R$-linear, and commutes with base change. -/
theorem jacForm_uOp_add [AddCommGroup R] (m l : ℕ) (φ ψ : JacFormExp m R) :
    jacFormUOp m l (φ + ψ) = jacFormUOp m l φ + jacFormUOp m l ψ := by
  ext n r; simp only [jacFormUOp, jacForm_coeff_add]; split_ifs <;> simp

theorem jacForm_uOp_smul [CommRing R] (m l : ℕ) (c : R) (φ : JacFormExp m R) :
    jacFormUOp m l (c • φ) = c • jacFormUOp m l φ := by
  ext n r; simp only [jacFormUOp, jacForm_coeff_smul]; split_ifs <;> simp

theorem jacForm_uOp_map [CommRing R] [CommRing S] (m l : ℕ) (f : R →+* S)
    (φ : JacFormExp m R) :
    jacFormUOp m l (jacFormMap f φ) = jacFormMap f (jacFormUOp m l φ) := by
  ext n r; simp only [jacFormUOp, jacForm_coeff_map]; split_ifs <;> simp

/-- `jacFormUOp` preserves discriminant support and cuspidality. -/
theorem jacForm_uOp_supported [Zero R] {m l : ℕ} {φ : JacFormExp m R}
    (hφ : JacFormSupported m φ) : JacFormSupported (m * l ^ 2) (jacFormUOp m l φ) := by
  intro n r hneg; simp only [jacFormUOp]
  split_ifs with h
  · have hmul := jacForm_disc_uOp_scale (m := m) (n := n) h.2
    exact hφ n _ (by nlinarith [sq_pos_of_pos (Int.natCast_pos.mpr h.1)])
  · rfl

theorem jacForm_uOp_isCusp [Zero R] {m l : ℕ} {φ : JacFormExp m R} (hφ : JacFormIsCusp m φ) :
    JacFormIsCusp (m * l ^ 2) (jacFormUOp m l φ) := by
  refine ⟨jacForm_uOp_supported hφ.1, fun n r h0 ↦ ?_⟩
  simp only [jacFormUOp]
  split_ifs with h
  · have hmul := jacForm_disc_uOp_scale (m := m) (n := n) h.2
    rw [h0] at hmul
    exact hφ.2 n _ ((mul_eq_zero.mp hmul).resolve_left
      (sq_pos_of_pos (Int.natCast_pos.mpr h.1)).ne')
  · rfl

/-- `jacFormUOp` preserves theta-decomposition invariance. -/
theorem jacForm_uOp_isThetaInvariant [Zero R] {m l : ℕ} {φ : JacFormExp m R}
    (hφ : JacFormIsThetaInvariant m φ) :
    JacFormIsThetaInvariant (m * l ^ 2) (jacFormUOp m l φ) := by
  intro n₁ n₂ r₁ r₂ hnn hdisc ⟨k, hk⟩
  simp only [jacFormUOp]
  by_cases hl : 0 < l
  · have hl_diff : (l : ℤ) ∣ (r₂ - r₁) :=
      ⟨2 * (m : ℤ) * (l : ℤ) * k, by push_cast at hk; linarith⟩
    have hiff : (l : ℤ) ∣ r₁ ↔ (l : ℤ) ∣ r₂ := by
      constructor
      · intro h1; simpa using dvd_add h1 hl_diff
      · intro h2; simpa using dvd_sub h2 hl_diff
    by_cases hr1 : (l : ℤ) ∣ r₁
    · have hr2 : (l : ℤ) ∣ r₂ := hiff.mp hr1
      simp only [hl, hr1, hr2, and_self, ↓reduceIte]
      have hl_pos : (0 : ℤ) < l := Int.natCast_pos.mpr hl
      have hl2 : (0 : ℤ) < (l : ℤ) ^ 2 := sq_pos_of_pos hl_pos
      have hd1 := jacForm_disc_uOp_scale (m := m) (n := n₁) hr1
      have hd2 := jacForm_disc_uOp_scale (m := m) (n := n₂) hr2
      have hdvd' : (2 * (m : ℤ)) ∣ (r₂ / (l : ℤ) - r₁ / (l : ℤ)) := by
        refine ⟨(l : ℤ) * k, mul_left_cancel₀ hl_pos.ne' ?_⟩
        rw [mul_sub, Int.mul_ediv_cancel' hr2, Int.mul_ediv_cancel' hr1, hk]; push_cast; ring
      exact hφ n₁ n₂ _ _ (by nlinarith) (by nlinarith) hdvd'
    · have hr2 : ¬ (l : ℤ) ∣ r₂ := fun h2 ↦ hr1 (hiff.mpr h2)
      simp [hl, hr1, hr2]
  · simp [hl]

/-- `jacFormUOp` commutes with `jacFormParityOp` and preserves weight-$k$ parity. -/
theorem jacForm_parityOp_uOp [Zero R] (m l : ℕ) (φ : JacFormExp m R) :
    jacFormParityOp (jacFormUOp m l φ) = jacFormUOp m l (jacFormParityOp φ) := by
  ext n r; simp only [jacForm_coeff_parityOp, jacFormUOp, dvd_neg]
  split_ifs with h
  · rw [Int.neg_ediv_of_dvd h.2]
  · rfl

theorem jacForm_uOp_hasWeightParity [CommRing R] {k m l : ℕ} {φ : JacFormExp m R}
    (hpar : JacFormHasWeightParity k m φ) :
    JacFormHasWeightParity k (m * l ^ 2) (jacFormUOp m l φ) := fun n r ↦ by
  have := congrArg (fun ψ ↦ ψ.coeff n r) (jacForm_parityOp_uOp m l φ)
  simp only [jacForm_coeff_parityOp] at this
  rw [this]; simp only [jacFormUOp]
  split_ifs with h
  · exact hpar n (r / (l : ℤ))
  · rw [mul_zero]

/-- Exact intertwining of `jacFormUOp` and Heisenberg shear:
$S_\lambda \circ U_\ell = U_\ell \circ S_{\ell \lambda}$. -/
theorem jacForm_shearOp_uOp [Zero R] (m l : ℕ) (lam : ℤ) (φ : JacFormExp m R) :
    jacFormShearOp (m * l ^ 2) lam (jacFormUOp m l φ) =
      jacFormUOp m l (jacFormShearOp m ((l : ℤ) * lam) φ) := by
  ext n r; simp only [jacForm_coeff_shearOp, jacFormUOp]
  by_cases hl : 0 < l
  · have hl_pos : (0 : ℤ) < l := Int.natCast_pos.mpr hl
    have hl2 : (0 : ℤ) < (l : ℤ) ^ 2 := sq_pos_of_pos hl_pos
    have hdvd_iff : (l : ℤ) ∣ (r + 2 * lam * ((m * l ^ 2 : ℕ) : ℤ)) ↔ (l : ℤ) ∣ r :=
      dvd_add_left ⟨2 * lam * (m : ℤ) * (l : ℤ), by push_cast; ring⟩
    by_cases hr : (l : ℤ) ∣ r
    · have hr' : (l : ℤ) ∣ (r + 2 * lam * ((m * l ^ 2 : ℕ) : ℤ)) := hdvd_iff.mpr hr
      have hdiv_r : (r + 2 * lam * ((m * l ^ 2 : ℕ) : ℤ)) / (l : ℤ) =
          r / (l : ℤ) + 2 * ((l : ℤ) * lam) * (m : ℤ) := by
        apply mul_left_cancel₀ hl_pos.ne'
        rw [Int.mul_ediv_cancel' hr', mul_add, Int.mul_ediv_cancel' hr]; push_cast; ring
      have hmul := jacForm_disc_uOp_scale (m := m) (n := n) hr
      by_cases hnn : 0 ≤ jacFormDisc (m * l ^ 2) n r
      · have hnn' : 0 ≤ jacFormDisc m n (r / (l : ℤ)) := by nlinarith
        have hn_eq : jacFormShearN (m * l ^ 2) lam n r =
            jacFormShearN m ((l : ℤ) * lam) n (r / (l : ℤ)) := by
          apply Int.natCast_inj.mp
          rw [jacForm_shearN_cast lam hnn, jacForm_shearN_cast ((l : ℤ) * lam) hnn']
          have h1 := Int.mul_ediv_cancel' hr
          push_cast
          calc (n : ℤ) + lam * r + lam ^ 2 * ((m : ℤ) * (l : ℤ) ^ 2)
              = (n : ℤ) + lam * ((l : ℤ) * (r / (l : ℤ))) +
                  lam ^ 2 * ((m : ℤ) * (l : ℤ) ^ 2) := by rw [h1]
            _ = (n : ℤ) + (l : ℤ) * lam * (r / (l : ℤ)) +
                  ((l : ℤ) * lam) ^ 2 * (m : ℤ) := by ring
        simp only [hnn, hnn', hl, hr, hr', and_self, ↓reduceIte, hn_eq, hdiv_r]
      · have hnn' : ¬ 0 ≤ jacFormDisc m n (r / (l : ℤ)) := fun h ↦ hnn (by nlinarith)
        simp [hnn, hnn', hl, hr]
    · have hr' : ¬ (l : ℤ) ∣ (r + 2 * lam * ((m * l ^ 2 : ℕ) : ℤ)) :=
        fun h ↦ hr (hdvd_iff.mp h)
      simp only [hl, hr, hr', and_false, ↓reduceIte, ite_self]
  · simp [hl]

/-- Exact multiplicativity $U_{\ell_1} \circ U_{\ell_2} = U_{\ell_1 \ell_2}$ on coefficients. -/
theorem jacForm_uOp_mul_coeff [Zero R] (m l₁ l₂ : ℕ) (φ : JacFormExp m R)
    (n : ℕ) (r : ℤ) :
    (jacFormUOp (m * l₂ ^ 2) l₁ (jacFormUOp m l₂ φ)).coeff n r =
      (jacFormUOp m (l₁ * l₂) φ).coeff n r := by
  simp only [jacFormUOp]
  by_cases hl1 : 0 < l₁
  · by_cases hl2 : 0 < l₂
    · have hl12 : 0 < l₁ * l₂ := Nat.mul_pos hl1 hl2
      by_cases h12 : ((l₁ * l₂ : ℕ) : ℤ) ∣ r
      · have h1 : (l₁ : ℤ) ∣ r := dvd_trans ⟨(l₂ : ℤ), by push_cast; rfl⟩ h12
        have h2 : (l₂ : ℤ) ∣ (r / (l₁ : ℤ)) := by
          rcases h12 with ⟨q, hq⟩
          refine ⟨q, mul_left_cancel₀ (Int.natCast_pos.mpr hl1).ne' ?_⟩
          rw [Int.mul_ediv_cancel' h1, hq]; push_cast; ring
        simp only [hl1, hl2, hl12, h1, h2, h12, and_self, ↓reduceIte,
          jacForm_ediv_ediv hl1 hl2 h1 h2]
      · have hnot : ¬ (0 < l₁ * l₂ ∧ ((l₁ * l₂ : ℕ) : ℤ) ∣ r) := fun h ↦ h12 h.2
        rw [ite_eq_right hnot]
        by_cases h1 : (l₁ : ℤ) ∣ r
        · have h2 : ¬ (l₂ : ℤ) ∣ (r / (l₁ : ℤ)) := fun ⟨q, hq⟩ ↦
            h12 ⟨q, by rw [← Int.mul_ediv_cancel' h1, hq]; push_cast; ring⟩
          simp only [hl1, hl2, h1, h2, and_self, and_false, ↓reduceIte]
        · simp only [hl1, h1, and_false, ↓reduceIte]
    · have h0 : l₂ = 0 := Nat.eq_zero_of_not_pos hl2; subst h0; simp
  · have h0 : l₁ = 0 := Nat.eq_zero_of_not_pos hl1; subst h0; simp

/-- Commutativity of $U_{\ell_1}$ and $U_{\ell_2}$ on coefficients. -/
theorem jacForm_uOp_comm_coeff [Zero R] (m l₁ l₂ : ℕ) (φ : JacFormExp m R)
    (n : ℕ) (r : ℤ) :
    (jacFormUOp (m * l₂ ^ 2) l₁ (jacFormUOp m l₂ φ)).coeff n r =
      (jacFormUOp (m * l₁ ^ 2) l₂ (jacFormUOp m l₁ φ)).coeff n r := by
  rw [jacForm_uOp_mul_coeff, jacForm_uOp_mul_coeff]
  simp only [jacFormUOp, Nat.mul_comm l₁ l₂]

/-- Eichler--Zagier index-raising Hecke operator $V_\ell : J_{k, m} \to J_{k, m \ell}$ of weight
$k \ge 1$ and level $\ell \ge 1$ (vanishing for $\ell = 0$):
$$(V_\ell \phi)(n, r) = \sum_{a \mid \gcd(n, r, \ell)} a^{k - 1} c(n \ell / a^2, r / a).$$ -/
@[expose]
def jacFormVOp [CommRing R] (k m l : ℕ) (φ : JacFormExp m R) : JacFormExp (m * l) R :=
  ⟨fun n r ↦
    if 0 < l then
      ∑ a ∈ (Nat.gcd n (Nat.gcd r.natAbs l)).divisors,
        (a : R) ^ (k - 1) * φ.coeff (n * l / a ^ 2) (r / (a : ℤ))
    else 0⟩

/-- Coefficient formula for `jacFormVOp` when $\ell > 0$. -/
theorem jacForm_coeff_vOp_of_pos [CommRing R] {k m l : ℕ} (hl : 0 < l)
    (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (jacFormVOp k m l φ).coeff n r =
      ∑ a ∈ (Nat.gcd n (Nat.gcd r.natAbs l)).divisors,
        (a : R) ^ (k - 1) * φ.coeff (n * l / a ^ 2) (r / (a : ℤ)) := by
  simp [jacFormVOp, hl]

/-- `jacFormVOp` at $\ell = 1$ is the identity on Fourier coefficients. -/
theorem jacForm_vOp_one_coeff [CommRing R] (k m : ℕ) (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (jacFormVOp k m 1 φ).coeff n r = φ.coeff n r := by
  simp [jacFormVOp]

/-- Single-term collapse of `jacFormVOp` at primitive triples $\gcd(n, |r|, \ell) = 1$. -/
theorem jacForm_vOp_coeff_of_gcd_one [CommRing R] {k m l : ℕ} (hl : 0 < l)
    (φ : JacFormExp m R) {n : ℕ} {r : ℤ} (hprim : Nat.gcd n (Nat.gcd r.natAbs l) = 1) :
    (jacFormVOp k m l φ).coeff n r = φ.coeff (n * l) r := by
  rw [jacForm_coeff_vOp_of_pos hl, hprim, Nat.divisors_one, Finset.sum_singleton]
  simp

/-- Constant term of $V_\ell \phi$: $(V_\ell \phi)(0, 0) = \sigma_{k - 1}(\ell) \cdot c(0, 0)$. -/
theorem jacForm_vOp_coeff_zero_zero [CommRing R] {k m l : ℕ} (hl : 0 < l)
    (φ : JacFormExp m R) :
    (jacFormVOp k m l φ).coeff 0 0 =
      (∑ a ∈ l.divisors, (a : R) ^ (k - 1)) * φ.coeff 0 0 := by
  simp [jacFormVOp, hl, Finset.sum_mul]

/-- `jacFormVOp` is additive, $R$-linear, and commutes with base change. -/
theorem jacForm_vOp_add [CommRing R] (k m l : ℕ) (φ ψ : JacFormExp m R) :
    jacFormVOp k m l (φ + ψ) = jacFormVOp k m l φ + jacFormVOp k m l ψ := by
  ext n r; simp only [jacFormVOp, jacForm_coeff_add]
  split_ifs
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp

theorem jacForm_vOp_smul [CommRing R] (k m l : ℕ) (c : R) (φ : JacFormExp m R) :
    jacFormVOp k m l (c • φ) = c • jacFormVOp k m l φ := by
  ext n r; simp only [jacFormVOp, jacForm_coeff_smul, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp

theorem jacForm_vOp_map [CommRing R] [CommRing S] (k m l : ℕ) (f : R →+* S)
    (φ : JacFormExp m R) :
    jacFormVOp k m l (jacFormMap f φ) = jacFormMap f (jacFormVOp k m l φ) := by
  ext n r; simp only [jacFormVOp, jacForm_coeff_map]
  split_ifs
  · simp [map_sum, map_mul, map_pow, map_natCast]
  · simp

private lemma jacForm_mem_gcd3_divisors {n l a : ℕ} {r : ℤ} (hl : 0 < l)
    (ha : a ∈ (Nat.gcd n (Nat.gcd r.natAbs l)).divisors) :
    0 < a ∧ a ∣ n ∧ (a : ℤ) ∣ r ∧ a ∣ l := by
  rw [Nat.mem_divisors, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff] at ha
  have hap : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at ha; omega
  exact ⟨hap, ha.1.1, Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr ha.1.2.1), ha.1.2.2⟩

/-- `jacFormVOp` preserves discriminant support and cuspidality. -/
theorem jacForm_vOp_supported [CommRing R] {k m l : ℕ} {φ : JacFormExp m R}
    (hφ : JacFormSupported m φ) : JacFormSupported (m * l) (jacFormVOp k m l φ) := by
  intro n r hneg; simp only [jacFormVOp]
  split_ifs with hl
  · refine Finset.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨hap, han, har, hal⟩ := jacForm_mem_gcd3_divisors hl ha
    have hmul := jacForm_disc_vOp_scale (m := m) han har hal
    rw [hφ _ _ (by nlinarith [sq_pos_of_pos (Int.natCast_pos.mpr hap)]), mul_zero]
  · rfl

theorem jacForm_vOp_isCusp [CommRing R] {k m l : ℕ} {φ : JacFormExp m R}
    (hφ : JacFormIsCusp m φ) : JacFormIsCusp (m * l) (jacFormVOp k m l φ) := by
  refine ⟨jacForm_vOp_supported hφ.1, fun n r h0 ↦ ?_⟩
  simp only [jacFormVOp]
  split_ifs with hl
  · refine Finset.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨hap, han, har, hal⟩ := jacForm_mem_gcd3_divisors hl ha
    have hmul := jacForm_disc_vOp_scale (m := m) han har hal
    rw [h0] at hmul
    rw [hφ.2 _ _ ((mul_eq_zero.mp hmul).resolve_left
      (sq_pos_of_pos (Int.natCast_pos.mpr hap)).ne'), mul_zero]
  · rfl

private lemma jacForm_gcd_shear_eq {m l n : ℕ} {r lam : ℤ}
    (hnn : 0 ≤ jacFormDisc (m * l) n r) :
    Nat.gcd (jacFormShearN (m * l) lam n r)
      (Nat.gcd (r + 2 * lam * ((m * l : ℕ) : ℤ)).natAbs l) =
      Nat.gcd n (Nat.gcd r.natAbs l) := by
  have hdvd_iff : ∀ d : ℕ, d ∣ jacFormShearN (m * l) lam n r ∧
      d ∣ (r + 2 * lam * ((m * l : ℕ) : ℤ)).natAbs ∧ d ∣ l ↔
      d ∣ n ∧ d ∣ r.natAbs ∧ d ∣ l := by
    intro d
    constructor
    · rintro ⟨hdn', hdr', hdl⟩
      have hdl_z : (d : ℤ) ∣ (l : ℤ) := Int.ofNat_dvd.mpr hdl
      have ht1 : (d : ℤ) ∣ (2 * lam * ((m * l : ℕ) : ℤ)) :=
        dvd_trans hdl_z ⟨2 * lam * (m : ℤ), by push_cast; ring⟩
      have ht2 : (d : ℤ) ∣ (lam ^ 2 * ((m * l : ℕ) : ℤ)) :=
        dvd_trans hdl_z ⟨lam ^ 2 * (m : ℤ), by push_cast; ring⟩
      have hdr'_z : (d : ℤ) ∣ (r + 2 * lam * ((m * l : ℕ) : ℤ)) :=
        Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdr')
      have hdr_z : (d : ℤ) ∣ r := by simpa using dvd_sub hdr'_z ht1
      have hdn'_z : (d : ℤ) ∣ (jacFormShearN (m * l) lam n r : ℤ) := Int.ofNat_dvd.mpr hdn'
      rw [jacForm_shearN_cast lam hnn] at hdn'_z
      have hdn_z : (d : ℤ) ∣ (n : ℤ) := by
        have h1 := dvd_sub hdn'_z ht2
        simpa using dvd_sub h1 (dvd_mul_of_dvd_right hdr_z lam)
      exact ⟨Int.ofNat_dvd.mp hdn_z, Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdr_z), hdl⟩
    · rintro ⟨hdn, hdr, hdl⟩
      have hdl_z : (d : ℤ) ∣ (l : ℤ) := Int.ofNat_dvd.mpr hdl
      have ht1 : (d : ℤ) ∣ (2 * lam * ((m * l : ℕ) : ℤ)) :=
        dvd_trans hdl_z ⟨2 * lam * (m : ℤ), by push_cast; ring⟩
      have ht2 : (d : ℤ) ∣ (lam ^ 2 * ((m * l : ℕ) : ℤ)) :=
        dvd_trans hdl_z ⟨lam ^ 2 * (m : ℤ), by push_cast; ring⟩
      have hdr_z : (d : ℤ) ∣ r := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdr)
      have hdr'_z : (d : ℤ) ∣ (r + 2 * lam * ((m * l : ℕ) : ℤ)) := dvd_add hdr_z ht1
      have hdn'_z : (d : ℤ) ∣ (jacFormShearN (m * l) lam n r : ℤ) := by
        rw [jacForm_shearN_cast lam hnn]
        exact dvd_add (dvd_add (Int.ofNat_dvd.mpr hdn) (dvd_mul_of_dvd_right hdr_z lam)) ht2
      exact ⟨Int.ofNat_dvd.mp hdn'_z, Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdr'_z), hdl⟩
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    exact (hdvd_iff _).mp (by rw [← Nat.dvd_gcd_iff, ← Nat.dvd_gcd_iff])
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    exact (hdvd_iff _).mpr (by rw [← Nat.dvd_gcd_iff, ← Nat.dvd_gcd_iff])

/-- `jacFormVOp` preserves theta-decomposition invariance for $m > 0$ and $\ell > 0$. -/
theorem jacForm_vOp_isThetaInvariant [CommRing R] {k m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {φ : JacFormExp m R} (hφ : JacFormIsThetaInvariant m φ) :
    JacFormIsThetaInvariant (m * l) (jacFormVOp k m l φ) := by
  rw [jacForm_isThetaInvariant_iff_shear (Nat.mul_pos hm hl)]
  intro n r lam hnn
  have hgcd := jacForm_gcd_shear_eq (lam := lam) hnn
  simp only [jacFormVOp, hl, ↓reduceIte, hgcd]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨hap, han, har, hal⟩ := jacForm_mem_gcd3_divisors hl ha
  have ha' : a ∈ (Nat.gcd (jacFormShearN (m * l) lam n r)
      (Nat.gcd (r + 2 * lam * ((m * l : ℕ) : ℤ)).natAbs l)).divisors := hgcd.symm ▸ ha
  obtain ⟨_, han', har', _⟩ := jacForm_mem_gcd3_divisors hl ha'
  have hdisc1 := jacForm_disc_vOp_scale (m := m) han' har' hal
  have hdisc2 := jacForm_disc_vOp_scale (m := m) han har hal
  have ha2 : (0 : ℤ) < (a : ℤ) ^ 2 := sq_pos_of_pos (Int.natCast_pos.mpr hap)
  have hsh := jacForm_disc_shear (m := m * l) lam hnn
  have hdvd2m : (2 * (m : ℤ)) ∣
      (r / (a : ℤ) - (r + 2 * lam * ((m * l : ℕ) : ℤ)) / (a : ℤ)) := by
    rcases hal with ⟨q, hq⟩
    refine ⟨-lam * (q : ℤ), mul_left_cancel₀ (Int.natCast_pos.mpr hap).ne' ?_⟩
    rw [mul_sub, Int.mul_ediv_cancel' har, Int.mul_ediv_cancel' har']
    have hqz : (l : ℤ) = (a : ℤ) * (q : ℤ) := by exact_mod_cast hq
    push_cast; rw [hqz]; ring
  rw [hφ _ _ _ _ (by nlinarith) (by nlinarith) hdvd2m]

/-- `jacFormVOp` commutes with `jacFormParityOp` and preserves weight-$k$ parity. -/
theorem jacForm_parityOp_vOp [CommRing R] (k m l : ℕ) (φ : JacFormExp m R) :
    jacFormParityOp (jacFormVOp k m l φ) = jacFormVOp k m l (jacFormParityOp φ) := by
  ext n r; simp only [jacForm_coeff_parityOp, jacFormVOp, Int.natAbs_neg]
  split_ifs with hl
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨_, _, har, _⟩ := jacForm_mem_gcd3_divisors hl ha
    rw [Int.neg_ediv_of_dvd har]
  · rfl

theorem jacForm_vOp_hasWeightParity [CommRing R] {k m l : ℕ} {φ : JacFormExp m R}
    (hpar : JacFormHasWeightParity k m φ) :
    JacFormHasWeightParity k (m * l) (jacFormVOp k m l φ) := fun n r ↦ by
  have := congrArg (fun ψ ↦ ψ.coeff n r) (jacForm_parityOp_vOp k m l φ)
  simp only [jacForm_coeff_parityOp] at this
  rw [this]; simp only [jacFormVOp]
  split_ifs with hl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by rw [jacForm_coeff_parityOp, hpar]; ring
  · rw [mul_zero]

/-- **Exact $V_{\ell_1}$--$U_{\ell_2}$ Commutation Law**: $V_{\ell_1} \circ U_{\ell_2} =
U_{\ell_2} \circ V_{\ell_1}$ on all coefficients for all $\ell_1, \ell_2 \in \mathbb{N}$. -/
theorem jacForm_vOp_uOp_comm [CommRing R] (k m l₁ l₂ : ℕ) (φ : JacFormExp m R)
    (n : ℕ) (r : ℤ) :
    (jacFormVOp k (m * l₂ ^ 2) l₁ (jacFormUOp m l₂ φ)).coeff n r =
      (jacFormUOp (m * l₁) l₂ (jacFormVOp k m l₁ φ)).coeff n r := by
  simp only [jacFormVOp, jacFormUOp]
  by_cases hl1 : 0 < l₁
  · by_cases hl2 : 0 < l₂
    · simp only [hl1, hl2, true_and, ↓reduceIte]
      by_cases hr2 : (l₂ : ℤ) ∣ r
      · rw [ite_eq_left hr2]
        rcases hr2 with ⟨r₀, rfl⟩
        have hl2p : (0 : ℤ) < l₂ := Int.natCast_pos.mpr hl2
        rw [Int.mul_ediv_cancel_left r₀ hl2p.ne']
        simp only [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun a ha ↦ ?_
        · ext a; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          have hne1 : Nat.gcd n (Nat.gcd ((l₂ : ℤ) * r₀).natAbs l₁) ≠ 0 :=
            (Nat.gcd_pos_of_pos_right n (Nat.gcd_pos_of_pos_right _ hl1)).ne'
          have hne2 : Nat.gcd n (Nat.gcd r₀.natAbs l₁) ≠ 0 :=
            (Nat.gcd_pos_of_pos_right n (Nat.gcd_pos_of_pos_right _ hl1)).ne'
          constructor
          · rintro ⟨⟨⟨han, har, hal⟩, _⟩, ⟨q, hq⟩⟩
            have har_z : (a : ℤ) ∣ ((l₂ : ℤ) * r₀) :=
              Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr har)
            have hr0 : r₀ = (a : ℤ) * q := mul_left_cancel₀ hl2p.ne'
              (by rw [← Int.mul_ediv_cancel' har_z, hq]; ring)
            exact ⟨⟨han, Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr ⟨q, hr0⟩), hal⟩, hne2⟩
          · rintro ⟨⟨han, har0, hal⟩, _⟩
            have hap : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hal; omega
            rcases Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr har0) with ⟨q, hq⟩
            have har_z : (a : ℤ) ∣ ((l₂ : ℤ) * r₀) :=
              ⟨(l₂ : ℤ) * q, by rw [hq]; ring⟩
            refine ⟨⟨⟨han, Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr har_z), hal⟩, hne1⟩,
              ⟨q, mul_left_cancel₀ (Int.natCast_pos.mpr hap).ne' ?_⟩⟩
            rw [Int.mul_ediv_cancel' har_z, hq]; ring
        · obtain ⟨hap, _, har0, _⟩ := jacForm_mem_gcd3_divisors hl1 ha
          rcases har0 with ⟨q, hq⟩
          have har_z : (a : ℤ) ∣ ((l₂ : ℤ) * r₀) :=
            ⟨(l₂ : ℤ) * q, by rw [hq]; ring⟩
          have h1 : ((l₂ : ℤ) * r₀) / (a : ℤ) = (l₂ : ℤ) * q := by
            apply mul_left_cancel₀ (Int.natCast_pos.mpr hap).ne'
            rw [Int.mul_ediv_cancel' har_z, hq]; ring
          rw [h1, Int.mul_ediv_cancel_left q hl2p.ne', hq,
            Int.mul_ediv_cancel_left q (Int.natCast_pos.mpr hap).ne']
      · rw [ite_eq_right hr2]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        obtain ⟨_, _, har, _⟩ := jacForm_mem_gcd3_divisors hl1 ha
        have hnot : ¬ (l₂ : ℤ) ∣ (r / (a : ℤ)) := fun ⟨q, hq⟩ ↦
          hr2 ⟨(a : ℤ) * q, by rw [← Int.mul_ediv_cancel' har, hq]; ring⟩
        simp only [hnot, ↓reduceIte, mul_zero]
    · simp [hl1, hl2]
  · simp [hl1]

private lemma jacForm_gcd_mul_four_eq {g n l₁ l₂ : ℕ} (hg : 0 < g)
    (hgnl : g ∣ n * l₁) (hgll : g ∣ l₁ * l₂) :
    Nat.gcd g (Nat.gcd n (Nat.gcd l₁ (n * l₁ / g))) * Nat.gcd g l₂ =
      Nat.gcd g (Nat.gcd l₁ (Nat.gcd l₂ (l₁ * l₂ / g))) * Nat.gcd g n := by
  have h8 : (n * l₁ / g) * l₂ = (l₁ * l₂ / g) * n := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc g * ((n * l₁ / g) * l₂) = (g * (n * l₁ / g)) * l₂ := by ring
      _ = (l₁ * l₂) * n := by rw [Nat.mul_div_cancel' hgnl]; ring
      _ = (g * (l₁ * l₂ / g)) * n := by rw [Nat.mul_div_cancel' hgll]
      _ = g * ((l₁ * l₂ / g) * n) := by ring
  have hq1 : (n * l₁ / g) * g = n * l₁ := Nat.div_mul_cancel hgnl
  have hq2 : (l₁ * l₂ / g) * g = l₁ * l₂ := Nat.div_mul_cancel hgll
  have hL : ∀ d, d ∣ Nat.gcd g (Nat.gcd n (Nat.gcd l₁ (n * l₁ / g))) * Nat.gcd g l₂ ↔
      d ∣ g * g ∧ d ∣ g * l₂ ∧ d ∣ n * g ∧ d ∣ n * l₂ ∧
        d ∣ l₁ * g ∧ d ∣ l₁ * l₂ ∧ d ∣ n * l₁ ∧
        d ∣ (n * l₁ / g) * l₂ := fun d ↦ by
    rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right,
      ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, hq1]
    simp only [Nat.dvd_gcd_iff]; tauto
  have hR : ∀ d, d ∣ Nat.gcd g (Nat.gcd l₁ (Nat.gcd l₂ (l₁ * l₂ / g))) * Nat.gcd g n ↔
      d ∣ g * g ∧ d ∣ g * n ∧ d ∣ l₁ * g ∧ d ∣ l₁ * n ∧
        d ∣ l₂ * g ∧ d ∣ l₂ * n ∧ d ∣ l₁ * l₂ ∧
        d ∣ (l₁ * l₂ / g) * n := fun d ↦ by
    rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right,
      ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, hq2]
    simp only [Nat.dvd_gcd_iff]; tauto
  apply Nat.dvd_antisymm
  · rw [hR]; have h := (hL _).mp dvd_rfl
    rw [← h8, Nat.mul_comm g n, Nat.mul_comm l₁ n, Nat.mul_comm l₂ g, Nat.mul_comm l₂ n]
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩
  · rw [hL]; have h := (hR _).mp dvd_rfl
    rw [h8, Nat.mul_comm n g, Nat.mul_comm n l₂, Nat.mul_comm n l₁, Nat.mul_comm g l₂]
    exact ⟨h.1, h.2.2.2.2.1, h.2.1, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.1,
      h.2.2.2.2.2.2.2⟩

private lemma jacForm_dvd_mul_iff_div_gcd {g a b : ℕ} (hg : 0 < g) :
    g ∣ a * b ↔ (g / Nat.gcd g b) ∣ a := by
  have hgd := Nat.gcd_dvd_left g b
  have hbd := Nat.gcd_dvd_right g b
  have hp : 0 < Nat.gcd g b := Nat.gcd_pos_of_pos_left b hg
  have hcop : Nat.Coprime (g / Nat.gcd g b) (b / Nat.gcd g b) :=
    Nat.coprime_div_gcd_div_gcd hp
  have heq : g ∣ a * b ↔ (g / Nat.gcd g b) ∣ a * (b / Nat.gcd g b) := by
    constructor
    · intro h
      refine Nat.dvd_of_mul_dvd_mul_left hp ?_
      rw [Nat.mul_div_cancel' hgd]
      convert h using 1; rw [mul_left_comm, Nat.mul_div_cancel' hbd]
    · intro h
      have := Nat.mul_dvd_mul_left (Nat.gcd g b) h
      rw [Nat.mul_div_cancel' hgd] at this
      convert this using 1; rw [mul_left_comm, Nat.mul_div_cancel' hbd]
  rw [heq]; exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h _⟩

private lemma jacForm_vOp_fiber_card_eq {g n l₁ l₂ : ℕ} (hg : 0 < g)
    (hgll : g ∣ l₁ * l₂) :
    (g.divisors.filter fun a ↦
        a ∣ n ∧ a ∣ l₁ ∧ a * g ∣ n * l₁ ∧ g ∣ a * l₂).card =
      (g.divisors.filter fun d ↦
        d ∣ l₁ ∧ d ∣ l₂ ∧ d * g ∣ l₁ * l₂ ∧ g ∣ d * n).card := by
  by_cases hgnl : g ∣ n * l₁
  · set L₁ := g / Nat.gcd g l₂
    set U₁ := Nat.gcd g (Nat.gcd n (Nat.gcd l₁ (n * l₁ / g)))
    set L₂ := g / Nat.gcd g n
    set U₂ := Nat.gcd g (Nat.gcd l₁ (Nat.gcd l₂ (l₁ * l₂ / g)))
    have hL1p : 0 < L₁ := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left g l₂))
      (Nat.gcd_pos_of_pos_left l₂ hg)
    have hL2p : 0 < L₂ := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left g n))
      (Nat.gcd_pos_of_pos_left n hg)
    have hcross : U₁ * L₂ = U₂ * L₁ := by
      apply Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.gcd_pos_of_pos_left n hg) (Nat.gcd_pos_of_pos_left l₂ hg))
      calc U₁ * L₂ * (Nat.gcd g n * Nat.gcd g l₂)
          = (U₁ * Nat.gcd g l₂) * (Nat.gcd g n * L₂) := by ring
        _ = (U₂ * Nat.gcd g n) * (Nat.gcd g l₂ * L₁) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left g n),
              Nat.mul_div_cancel' (Nat.gcd_dvd_left g l₂),
              jacForm_gcd_mul_four_eq hg hgnl hgll]
        _ = U₂ * L₁ * (Nat.gcd g n * Nat.gcd g l₂) := by ring
    have hmemA : ∀ a, a ∈ g.divisors.filter
        (fun a ↦ a ∣ n ∧ a ∣ l₁ ∧ a * g ∣ n * l₁ ∧ g ∣ a * l₂) ↔
        L₁ ∣ a ∧ a ∣ U₁ := fun a ↦ by
      simp only [Finset.mem_filter, Nat.mem_divisors, jacForm_dvd_mul_iff_div_gcd hg]
      have hq : a * g ∣ n * l₁ ↔ a ∣ n * l₁ / g := by
        conv_lhs => rw [← Nat.div_mul_cancel hgnl]
        exact ⟨fun h ↦ Nat.dvd_of_mul_dvd_mul_right hg h, fun h ↦ Nat.mul_dvd_mul_right h g⟩
      rw [hq]; simp only [L₁, U₁, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h2, h3, h4, h5⟩ ↦ ⟨h5, h1, h2, h3, h4⟩,
        fun ⟨h5, h1, h2, h3, h4⟩ ↦ ⟨⟨h1, hg.ne'⟩, h2, h3, h4, h5⟩⟩
    have hmemD : ∀ d, d ∈ g.divisors.filter
        (fun d ↦ d ∣ l₁ ∧ d ∣ l₂ ∧ d * g ∣ l₁ * l₂ ∧ g ∣ d * n) ↔
        L₂ ∣ d ∧ d ∣ U₂ := fun d ↦ by
      simp only [Finset.mem_filter, Nat.mem_divisors, jacForm_dvd_mul_iff_div_gcd hg]
      have hq : d * g ∣ l₁ * l₂ ↔ d ∣ l₁ * l₂ / g := by
        conv_lhs => rw [← Nat.div_mul_cancel hgll]
        exact ⟨fun h ↦ Nat.dvd_of_mul_dvd_mul_right hg h, fun h ↦ Nat.mul_dvd_mul_right h g⟩
      rw [hq]; simp only [L₂, U₂, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h2, h3, h4, h5⟩ ↦ ⟨h5, h1, h2, h3, h4⟩,
        fun ⟨h5, h1, h2, h3, h4⟩ ↦ ⟨⟨h1, hg.ne'⟩, h2, h3, h4, h5⟩⟩
    refine Finset.card_bij (fun a _ ↦ L₂ * (a / L₁)) ?_ ?_ ?_
    · intro a ha; rw [hmemA] at ha; rw [hmemD]; refine ⟨dvd_mul_right L₂ _, ?_⟩
      rcases ha.1 with ⟨t, rfl⟩; rw [Nat.mul_div_cancel_left t hL1p]
      refine Nat.dvd_of_mul_dvd_mul_left hL1p ?_
      rw [show L₁ * (L₂ * t) = (L₁ * t) * L₂ by ring, mul_comm L₁ U₂, ← hcross]
      exact Nat.mul_dvd_mul_right ha.2 L₂
    · intro a₁ ha₁ a₂ ha₂ heq; rw [hmemA] at ha₁ ha₂
      have hq := Nat.eq_of_mul_eq_mul_left hL2p heq
      rw [← Nat.mul_div_cancel' ha₁.1, hq, Nat.mul_div_cancel' ha₂.1]
    · intro d hd; rw [hmemD] at hd
      refine ⟨L₁ * (d / L₂), ?_, ?_⟩
      · rw [hmemA]; refine ⟨dvd_mul_right L₁ _, ?_⟩
        rcases hd.1 with ⟨t, rfl⟩; rw [Nat.mul_div_cancel_left t hL2p]
        refine Nat.dvd_of_mul_dvd_mul_left hL2p ?_
        rw [show L₂ * (L₁ * t) = (L₂ * t) * L₁ by ring, mul_comm L₂ U₁, hcross]
        exact Nat.mul_dvd_mul_right hd.2 L₁
      · rw [Nat.mul_div_cancel_left _ hL1p, Nat.mul_div_cancel' hd.1]
  · have hA : g.divisors.filter
        (fun a ↦ a ∣ n ∧ a ∣ l₁ ∧ a * g ∣ n * l₁ ∧ g ∣ a * l₂) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
        hgnl (dvd_trans (dvd_mul_left g a) (Finset.mem_filter.mp ha).2.2.2.1)
    have hD : g.divisors.filter
        (fun d ↦ d ∣ l₁ ∧ d ∣ l₂ ∧ d * g ∣ l₁ * l₂ ∧ g ∣ d * n) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun d hd ↦
        hgnl (dvd_trans (Finset.mem_filter.mp hd).2.2.2.2
          (by rw [Nat.mul_comm]; exact Nat.mul_dvd_mul_left n (Finset.mem_filter.mp hd).2.1))
    rw [hA, hD]

private lemma jacForm_sum_card_mul_eq {α : Type*} [CommRing R]
    (s : Finset ℕ) (P : ℕ → Finset α) (Q : ℕ → Prop) [DecidablePred Q] (f : ℕ → R) :
    ∑ g ∈ s, ((P g).card : R) * (if Q g then f g else 0) =
      ∑ x ∈ (s.sigma P).filter (fun x ↦ Q x.1), f x.1 := by
  rw [Finset.sum_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [Finset.sum_const, nsmul_eq_mul]

/-- **Eichler--Zagier Composition Law for $V_\ell$**: for all $\ell_1, \ell_2 > 0$ and weight
$k \ge 1$,
$$(V_{\ell_1} \circ V_{\ell_2} \phi)(n, r) = \sum_{d \mid \gcd(\ell_1, \ell_2)} d^{k - 1}
(V_{\ell_1 \ell_2 / d^2} (U_d \phi))(n, r).$$ -/
theorem jacForm_vOp_vOp_comp [CommRing R] {k m l₁ l₂ : ℕ} (hl₁ : 0 < l₁)
    (hl₂ : 0 < l₂) (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (jacFormVOp k (m * l₂) l₁ (jacFormVOp k m l₂ φ)).coeff n r =
      ∑ d ∈ (Nat.gcd l₁ l₂).divisors,
        (d : R) ^ (k - 1) *
          (jacFormVOp k (m * d ^ 2) (l₁ * l₂ / d ^ 2) (jacFormUOp m d φ)).coeff n r := by
  have hl12 : 0 < l₁ * l₂ := Nat.mul_pos hl₁ hl₂
  let f : ℕ → R := fun g ↦
    (g : R) ^ (k - 1) * φ.coeff (n * (l₁ * l₂) / g ^ 2) (r / (g : ℤ))
  let PA : ℕ → Finset ℕ := fun g ↦
    g.divisors.filter fun a ↦ a ∣ n ∧ a ∣ l₁ ∧ a * g ∣ n * l₁ ∧ g ∣ a * l₂
  let PD : ℕ → Finset ℕ := fun g ↦
    g.divisors.filter fun d ↦ d ∣ l₁ ∧ d ∣ l₂ ∧ d * g ∣ l₁ * l₂ ∧ g ∣ d * n
  have hLHS : (jacFormVOp k (m * l₂) l₁ (jacFormVOp k m l₂ φ)).coeff n r =
      ∑ g ∈ (l₁ * l₂).divisors,
        ((PA g).card : R) * (if (g : ℤ) ∣ r then f g else 0) := by
    rw [jacForm_sum_card_mul_eq]
    simp only [jacFormVOp, hl₁, hl₂, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨x.1 * x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1 / y.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_sigma] at hx
      obtain ⟨hap, han, har, hal1⟩ := jacForm_mem_gcd3_divisors hl₁ hx.1
      obtain ⟨hbp, hbq, hbr, hbl2⟩ := jacForm_mem_gcd3_divisors hl₂ hx.2
      have ha2 : x.1 ^ 2 ∣ n * l₁ := by
        rcases han with ⟨q1, rfl⟩; rcases hal1 with ⟨q2, rfl⟩; exact ⟨q1 * q2, by ring⟩
      have hgr : ((x.1 * x.2 : ℕ) : ℤ) ∣ r := by
        rcases hbr with ⟨q, hq⟩
        exact ⟨q, by rw [← Int.mul_ediv_cancel' har, hq]; push_cast; ring⟩
      have hmul : x.1 * (x.1 * x.2) ∣ n * l₁ := by
        rw [← Nat.mul_div_cancel' ha2, show x.1 * (x.1 * x.2) = x.1 ^ 2 * x.2 by ring]
        exact Nat.mul_dvd_mul_left _ hbq
      simp only [Finset.mem_filter, Finset.mem_sigma, PA, Nat.mem_divisors]
      exact ⟨⟨⟨Nat.mul_dvd_mul hal1 hbl2, hl12.ne'⟩,
        ⟨dvd_mul_right x.1 x.2, (Nat.mul_pos hap hbp).ne'⟩, han, hal1, hmul,
        Nat.mul_dvd_mul_left x.1 hbl2⟩, hgr⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_sigma, PA, Nat.mem_divisors] at hy
      rcases hy with ⟨⟨⟨_, _⟩, ⟨hag, _⟩, han, hal1, hagnl, hgal2⟩, hgr⟩
      have hap : 0 < y.2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hal1; omega
      have ha2 : y.2 ^ 2 ∣ n * l₁ := by
        rcases han with ⟨q1, rfl⟩; rcases hal1 with ⟨q2, rfl⟩; exact ⟨q1 * q2, by ring⟩
      have hbq : y.1 / y.2 ∣ n * l₁ / y.2 ^ 2 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hap)
        (by rw [Nat.mul_div_cancel' ha2, show y.2 ^ 2 * (y.1 / y.2) = y.2 * (y.2 * (y.1 / y.2)) by
          ring, Nat.mul_div_cancel' hag]; exact hagnl)
      have har : (y.2 : ℤ) ∣ r := dvd_trans (Int.ofNat_dvd.mpr hag) hgr
      have hbr : ((y.1 / y.2 : ℕ) : ℤ) ∣ (r / (y.2 : ℤ)) := by
        rcases hgr with ⟨q, hq⟩
        refine ⟨q, mul_left_cancel₀ (Int.natCast_pos.mpr hap).ne' ?_⟩
        have hmul : (y.2 : ℤ) * ((y.1 / y.2 : ℕ) : ℤ) = (y.1 : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hag
        rw [Int.mul_ediv_cancel' har, hq, ← mul_assoc, hmul]
      have hbl2 : y.1 / y.2 ∣ l₂ := Nat.dvd_of_mul_dvd_mul_left hap
        (by rw [Nat.mul_div_cancel' hag]; exact hgal2)
      rw [Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨Nat.dvd_gcd han (Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr har)) hal1),
        (Nat.gcd_pos_of_pos_right n (Nat.gcd_pos_of_pos_right _ hl₁)).ne'⟩,
        ⟨Nat.dvd_gcd hbq (Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hbr)) hbl2),
        (Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hl₂)).ne'⟩⟩
    · intro x hx; rw [Finset.mem_sigma] at hx
      obtain ⟨hap, _, _, _⟩ := jacForm_mem_gcd3_divisors hl₁ hx.1
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left x.2 hap))
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_sigma, PA, Nat.mem_divisors] at hy
      exact Sigma.ext (Nat.mul_div_cancel' hy.1.2.1.1) (heq_of_eq rfl)
    · intro x hx; rw [Finset.mem_sigma] at hx
      obtain ⟨hap, han, har, hal1⟩ := jacForm_mem_gcd3_divisors hl₁ hx.1
      obtain ⟨hbp, hbq, hbr, hbl2⟩ := jacForm_mem_gcd3_divisors hl₂ hx.2
      have ha2 : x.1 ^ 2 ∣ n * l₁ := by
        rcases han with ⟨q1, rfl⟩; rcases hal1 with ⟨q2, rfl⟩; exact ⟨q1 * q2, by ring⟩
      have hb2 : x.2 ^ 2 ∣ (n * l₁ / x.1 ^ 2) * l₂ := by
        rcases hbq with ⟨q1, hq1⟩; rcases hbl2 with ⟨q2, rfl⟩
        exact ⟨q1 * q2, by rw [hq1]; ring⟩
      simp only [f, jacForm_div_sq_mul hap hbp ha2 hb2, jacForm_ediv_ediv hap hbp har hbr,
        Nat.cast_mul, mul_pow, mul_assoc]
  have hRHS : (∑ d ∈ (Nat.gcd l₁ l₂).divisors, (d : R) ^ (k - 1) *
        (jacFormVOp k (m * d ^ 2) (l₁ * l₂ / d ^ 2) (jacFormUOp m d φ)).coeff n r) =
      ∑ g ∈ (l₁ * l₂).divisors,
        ((PD g).card : R) * (if (g : ℤ) ∣ r then f g else 0) := by
    rw [jacForm_sum_card_mul_eq]
    have hstep : (∑ d ∈ (Nat.gcd l₁ l₂).divisors, (d : R) ^ (k - 1) *
        (jacFormVOp k (m * d ^ 2) (l₁ * l₂ / d ^ 2) (jacFormUOp m d φ)).coeff n r) =
      ∑ x ∈ ((Nat.gcd l₁ l₂).divisors.sigma fun d ↦
        (Nat.gcd n (Nat.gcd r.natAbs (l₁ * l₂ / d ^ 2))).divisors).filter
        (fun x ↦ (x.1 : ℤ) ∣ (r / (x.2 : ℤ))),
        ((x.1 * x.2 : ℕ) : R) ^ (k - 1) *
          φ.coeff (n * (l₁ * l₂ / x.1 ^ 2) / x.2 ^ 2) ((r / (x.2 : ℤ)) / (x.1 : ℤ)) := by
      rw [Finset.sum_filter, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Nat.mem_divisors, Nat.dvd_gcd_iff] at hd
      have hdp : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hd; omega
      have hd2 : d ^ 2 ∣ l₁ * l₂ := by
        rcases hd.1.1 with ⟨q1, rfl⟩; rcases hd.1.2 with ⟨q2, rfl⟩
        exact ⟨q1 * q2, by ring⟩
      have hqp : 0 < l₁ * l₂ / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hl12 hd2) (Nat.pow_pos hdp)
      simp only [jacFormVOp, jacFormUOp, hqp, hdp, true_and, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs
      · rw [Nat.cast_mul, mul_pow, mul_assoc]
      · rw [mul_zero, mul_zero]
    rw [hstep]
    refine Finset.sum_nbij' (fun x ↦ ⟨x.1 * x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1 / y.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors, Nat.dvd_gcd_iff] at hx
      rcases hx with ⟨⟨⟨⟨hdl1, hdl2⟩, _⟩, hcm⟩, hdrc⟩
      have hdp : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hdl1; omega
      have hd2 : x.1 ^ 2 ∣ l₁ * l₂ := by
        rcases hdl1 with ⟨q1, rfl⟩; rcases hdl2 with ⟨q2, rfl⟩; exact ⟨q1 * q2, by ring⟩
      have hqp : 0 < l₁ * l₂ / x.1 ^ 2 := Nat.div_pos (Nat.le_of_dvd hl12 hd2) (Nat.pow_pos hdp)
      obtain ⟨hcp, hcn, hcr, hcq⟩ := jacForm_mem_gcd3_divisors hqp hcm
      have hdg : x.1 * (x.1 * x.2) ∣ l₁ * l₂ := by
        rw [← Nat.mul_div_cancel' hd2, show x.1 * (x.1 * x.2) = x.1 ^ 2 * x.2 by ring]
        exact Nat.mul_dvd_mul_left _ hcq
      have hgr : ((x.1 * x.2 : ℕ) : ℤ) ∣ r := by
        rcases hdrc with ⟨q, hq⟩
        exact ⟨q, by rw [← Int.mul_ediv_cancel' hcr, hq]; push_cast; ring⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, PD, Nat.mem_divisors]
      exact ⟨⟨⟨dvd_trans (dvd_mul_left _ _) hdg, hl12.ne'⟩,
        ⟨dvd_mul_right x.1 x.2, (Nat.mul_pos hdp hcp).ne'⟩, hdl1, hdl2, hdg,
        Nat.mul_dvd_mul_left x.1 hcn⟩, hgr⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_sigma, PD, Nat.mem_divisors] at hy
      rcases hy with ⟨⟨⟨_, _⟩, ⟨hdg, hgne⟩, hdl1, hdl2, hdgl12, hgdn⟩, hgr⟩
      have hdp : 0 < y.2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hdl1; omega
      have hd2 : y.2 ^ 2 ∣ l₁ * l₂ := by
        rcases hdl1 with ⟨q1, rfl⟩; rcases hdl2 with ⟨q2, rfl⟩; exact ⟨q1 * q2, by ring⟩
      have hqp : 0 < l₁ * l₂ / y.2 ^ 2 := Nat.div_pos (Nat.le_of_dvd hl12 hd2) (Nat.pow_pos hdp)
      have hcp : 0 < y.1 / y.2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hgne) hdg) hdp
      have hcn : y.1 / y.2 ∣ n :=
        Nat.dvd_of_mul_dvd_mul_left hdp (by rw [Nat.mul_div_cancel' hdg]; exact hgdn)
      have hcq : y.1 / y.2 ∣ l₁ * l₂ / y.2 ^ 2 :=
        Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hdp)
          (by rw [Nat.mul_div_cancel' hd2,
            show y.2 ^ 2 * (y.1 / y.2) = y.2 * (y.2 * (y.1 / y.2)) by ring,
            Nat.mul_div_cancel' hdg]; exact hdgl12)
      have hcr : ((y.1 / y.2 : ℕ) : ℤ) ∣ r :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.div_dvd_of_dvd hdg)) hgr
      have hdrc : (y.2 : ℤ) ∣ (r / ((y.1 / y.2 : ℕ) : ℤ)) := by
        rcases hgr with ⟨q, hq⟩
        refine ⟨q, mul_left_cancel₀ (Int.natCast_pos.mpr hcp).ne' ?_⟩
        have hmul : ((y.1 / y.2 : ℕ) : ℤ) * (y.2 : ℤ) = (y.1 : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hdg
        rw [Int.mul_ediv_cancel' hcr, hq, ← mul_assoc, hmul]
      rw [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨⟨Nat.dvd_gcd hdl1 hdl2, (Nat.gcd_pos_of_pos_left l₂ hl₁).ne'⟩,
        ⟨Nat.dvd_gcd hcn (Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hcr)) hcq),
        (Nat.gcd_pos_of_pos_right n (Nat.gcd_pos_of_pos_right _ hqp)).ne'⟩⟩, hdrc⟩
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors, Nat.dvd_gcd_iff] at hx
      have hdp : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hx; omega
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left x.2 hdp))
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_sigma, PD, Nat.mem_divisors] at hy
      exact Sigma.ext (Nat.mul_div_cancel' hy.1.2.1.1) (heq_of_eq rfl)
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors, Nat.dvd_gcd_iff] at hx
      rcases hx with ⟨⟨⟨⟨hdl1, hdl2⟩, _⟩, hcm⟩, hdrc⟩
      have hdp : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hdl1; omega
      have hd2 : x.1 ^ 2 ∣ l₁ * l₂ := by
        rcases hdl1 with ⟨q1, rfl⟩; rcases hdl2 with ⟨q2, rfl⟩; exact ⟨q1 * q2, by ring⟩
      have hqp : 0 < l₁ * l₂ / x.1 ^ 2 := Nat.div_pos (Nat.le_of_dvd hl12 hd2) (Nat.pow_pos hdp)
      obtain ⟨hcp, hcn, hcr, hcq⟩ := jacForm_mem_gcd3_divisors hqp hcm
      have hc2 : x.2 ^ 2 ∣ (l₁ * l₂ / x.1 ^ 2) * n := by
        rcases hcn with ⟨q1, rfl⟩; rcases hcq with ⟨q2, hq2⟩
        exact ⟨q2 * q1, by rw [hq2]; ring⟩
      have hdiv_n :
          n * (l₁ * l₂ / x.1 ^ 2) / x.2 ^ 2 = n * (l₁ * l₂) / (x.1 * x.2) ^ 2 := by
        rw [Nat.mul_comm n (l₁ * l₂ / x.1 ^ 2), Nat.mul_comm n (l₁ * l₂), Nat.mul_assoc]
        exact jacForm_div_sq_mul (n := l₁) (l₁ := l₂) (l₂ := n) hdp hcp hd2 hc2
      have hdiv_r : (r / (x.2 : ℤ)) / (x.1 : ℤ) = r / ((x.1 * x.2 : ℕ) : ℤ) := by
        rw [jacForm_ediv_ediv hcp hdp hcr hdrc, Nat.mul_comm x.2 x.1]
      simp only [f, hdiv_n, hdiv_r]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [Nat.mem_divisors] at hg
  have hgp : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hg; omega
  rw [jacForm_vOp_fiber_card_eq hgp hg.1]

/-- **Coprime Multiplicativity**: when $\gcd(\ell_1, \ell_2) = 1$,
$V_{\ell_1} \circ V_{\ell_2} = V_{\ell_1 \ell_2}$ on all coefficients. -/
theorem jacForm_vOp_mul_coprime [CommRing R] {k m l₁ l₂ : ℕ} (hl₁ : 0 < l₁)
    (hl₂ : 0 < l₂) (hcop : Nat.Coprime l₁ l₂) (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (jacFormVOp k (m * l₂) l₁ (jacFormVOp k m l₂ φ)).coeff n r =
      (jacFormVOp k m (l₁ * l₂) φ).coeff n r := by
  rw [jacForm_vOp_vOp_comp hl₁ hl₂, hcop.gcd_eq_one]
  simp only [Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_pow, one_mul, Nat.div_one,
    jacFormVOp, Nat.mul_pos hl₁ hl₂, ↓reduceIte, jacForm_uOp_one_coeff]

/-- **Unconditional Commutativity of $V_{\ell_1}$ and $V_{\ell_2}$**: for ALL $\ell_1, \ell_2 > 0$,
$V_{\ell_1} \circ V_{\ell_2} = V_{\ell_2} \circ V_{\ell_1}$ on every Fourier coefficient. -/
theorem jacForm_vOp_comm [CommRing R] {k m l₁ l₂ : ℕ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (jacFormVOp k (m * l₂) l₁ (jacFormVOp k m l₂ φ)).coeff n r =
      (jacFormVOp k (m * l₁) l₂ (jacFormVOp k m l₁ φ)).coeff n r := by
  rw [jacForm_vOp_vOp_comp hl₁ hl₂, jacForm_vOp_vOp_comp hl₂ hl₁, Nat.gcd_comm l₁ l₂,
    Nat.mul_comm l₁ l₂]

end IndexRaisingOperators

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
