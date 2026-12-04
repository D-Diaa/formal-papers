module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import Mathlib.Logic.Equiv.Sum
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Addition, Cosine-Integral, and Multiplication Theorems for Bessel Functions

Neumann's addition theorem for integer-order Bessel functions of the first kind, the
product-Bessel cosine integral (DLMF 10.22.13), and the Bessel multiplication theorem
(DLMF 10.23.12), proved unconditionally over `ℂ` and `ℝ` from the Jacobi–Anger generating series
and double-series rearrangements.

## Main declarations

* `Complex.summable_besselJ_mul_besselJ`, `Complex.hasSum_besselJ_add`,
  `Complex.besselJ_add_eq_tsum`, `Real.summable_besselJ_mul_besselJ`,
  `Real.hasSum_besselJ_add`, `Real.besselJ_add_eq_tsum`, `Real.hasSum_besselJ_add_nat`,
  `Real.hasSum_besselJ_add_neg_self`, `Real.hasSum_besselJ_zero_double`:
  **Neumann's addition theorem** `J_k(z + w) = ∑_{p ∈ ℤ} J_p(z) J_{k - p}(w)`, symmetric `ℕ`
  folding, and concrete specialization identities.
* `Complex.hasSum_besselJ_mul_cos`, `Complex.integral_besselJ_mul_cos`,
  `Real.integral_besselJ_mul_cos`, `Real.integral_besselJ_zero_mul_cos_zero`,
  `Real.integral_besselJ_mul_cos_of_odd`:
  **DLMF 10.22.13 Bessel–cosine integral**
  `∫_0^π J_p(δ cos τ) cos(ℓ τ) dτ = π J_{(p+ℓ)/2}(δ/2) J_{(p-ℓ)/2}(δ/2)` for even `p + ℓ`
  and `0` for odd `p + ℓ`.
* `Complex.hasSum_besselJ_mul`, `Complex.besselJ_mul_eq_tsum`, `Real.hasSum_besselJ_mul`,
  `Real.besselJ_mul_eq_tsum`, `Real.hasSum_div_factorial_mul_besselJ`:
  **DLMF 10.23.12 Bessel multiplication theorem**
  `J_n(λ z) = λ^n ∑_{k=0}^∞ (-1)^k (λ^2 - 1)^k (z/2)^k / k! J_{n + k}(z)`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

private theorem summable_norm_besselJ_int (z : ℂ) :
    Summable fun n : ℤ ↦ ‖Complex.besselJ n z‖ := by
  have hnat : Summable fun m : ℕ ↦ ‖Complex.besselJ (m : ℂ) z‖ := by
    set C : ℝ := Real.exp ((‖z‖ / 2) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((Real.summable_pow_div_factorial (‖z‖ / 2)).mul_left C)
    have hterm_le (j : ℕ) :
        ‖(-1 : ℂ) ^ j * (z / 2) ^ (2 * j + m) / (j.factorial * (j + m).factorial)‖ ≤
          (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
        Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul]
      have hfac : (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left m j))
      calc ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * (j + m).factorial)
          ≤ ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * m.factorial) := by gcongr
        _ = (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by ring
    have hsum_dom : HasSum (fun j : ℕ ↦
        (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial))
        (C * ((‖z‖ / 2) ^ m / m.factorial)) := by
      have hexp : HasSum (fun j : ℕ ↦ ((‖z‖ / 2) ^ 2) ^ j / j.factorial) C := by
        simpa [C, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((‖z‖ / 2) ^ 2)
      exact hexp.mul_right _
    have hsub_sum := hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [← (Complex.hasSum_besselJ_natCast m z).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsub_sum).trans
      ((Summable.tsum_le_tsum hterm_le hsub_sum hsum_dom.summable).trans hsum_dom.tsum_eq.le)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun m ↦ ?_⟩
  rw [Int.cast_neg, Complex.besselJ_neg_int, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, Int.cast_natCast]

private theorem summable_besselJ_pair (z w : ℂ) :
    Summable fun q : ℤ × ℤ ↦ ‖Complex.besselJ q.1 z‖ * ‖Complex.besselJ q.2 w‖ :=
  (summable_norm_besselJ_int z).mul_of_nonneg (summable_norm_besselJ_int w)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)

private theorem summable_norm_mul_norm {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ p, 0 ≤ g p) : Summable fun p : ℤ ↦ f p * g p := by
  let diag : ℤ → ℤ × ℤ := fun p ↦ (p, p)
  exact (hf.mul_of_nonneg hg hf0 hg0).comp_injective (i := diag)
    fun _ _ hab ↦ (Prod.mk.inj hab).1

/-! ### Neumann's addition theorem -/

namespace Complex

/-- Absolute summability of the Neumann addition series `∑_{p ∈ ℤ} J_p(z) J_{k - p}(w)`. -/
theorem summable_besselJ_mul_besselJ (k : ℤ) (z w : ℂ) :
    Summable fun p : ℤ ↦ besselJ p z * besselJ (k - p) w := by
  refine Summable.of_norm ?_
  have h1 : Summable fun p : ℤ ↦ ‖besselJ p z‖ := summable_norm_besselJ_int z
  have h2 : Summable fun p : ℤ ↦ ‖besselJ ((k - p : ℤ) : ℂ) w‖ :=
    (summable_norm_besselJ_int w).comp_injective (fun _ _ hab ↦ by omega)
  refine (summable_norm_mul_norm h1 h2 (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)).congr fun p ↦ ?_
  rw [norm_mul, Int.cast_sub]

/-- **Neumann's addition theorem (complex form)**:
`∑_{p ∈ ℤ} J_p(z) J_{k - p}(w) = J_k(z + w)` for every `k : ℤ` and `z, w : ℂ`. -/
theorem hasSum_besselJ_add (k : ℤ) (z w : ℂ) :
    HasSum (fun p : ℤ ↦ besselJ p z * besselJ (k - p) w) (besselJ k (z + w)) := by
  have hpair_norm := summable_besselJ_pair z w
  have hdom : HasSum (fun q : ℤ × ℤ ↦ ∫ θ in (-Real.pi)..Real.pi,
        (besselJ q.1 z * besselJ q.2 w) * exp (((q.1 + q.2 - k : ℤ) : ℂ) * θ * I))
      (∫ θ in (-Real.pi)..Real.pi, exp (I * ((z + w) * Real.sin θ - k * θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun q _ ↦ ‖besselJ q.1 z‖ * ‖besselJ q.2 w‖) (fun q ↦ by fun_prop)
      (fun q ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hpair_norm)
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦ ?_)
    · rw [norm_mul, norm_mul, show ((q.1 + q.2 - k : ℤ) : ℂ) * θ * I =
        (((q.1 + q.2 - k : ℤ) * θ : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
    · have h1 := hasSum_jacobiAnger z θ
      have h2 := hasSum_jacobiAnger w θ
      have hn1 : Summable fun m : ℤ ↦ ‖besselJ m z * exp (I * m * θ)‖ :=
        (summable_norm_besselJ_int z).congr fun m ↦ by
          rw [norm_mul, show I * (m : ℂ) * θ = ((m * θ : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one]
      have hn2 : Summable fun m : ℤ ↦ ‖besselJ m w * exp (I * m * θ)‖ :=
        (summable_norm_besselJ_int w).congr fun m ↦ by
          rw [norm_mul, show I * (m : ℂ) * θ = ((m * θ : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one]
      have hmul := (h1.mul h2 (summable_mul_of_summable_norm hn1 hn2)).mul_right
        (exp (-I * k * θ))
      convert hmul using 1
      · ext q
        have hexp : exp (I * (q.1 : ℂ) * θ) * exp (I * (q.2 : ℂ) * θ) * exp (-I * k * θ) =
            exp (((q.1 + q.2 - k : ℤ) : ℂ) * θ * I) := by
          rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
        rw [← hexp]; ring
      · rw [← exp_add, ← exp_add]; congr 1; ring
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hrhs : (∫ θ in (-Real.pi)..Real.pi, exp (I * ((z + w) * Real.sin θ - k * θ))) =
      2 * (Real.pi : ℂ) * besselJ k (z + w) := by
    rw [besselJ_int_eq_integral k (z + w), ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  rw [hrhs] at hdom
  let emb : ℤ → ℤ × ℤ := fun p ↦ (p, k - p)
  have hinj : Function.Injective emb := fun a b hab ↦ (Prod.mk.inj hab).1
  have hz_off : ∀ q : ℤ × ℤ, q ∉ range emb →
      (∫ θ in (-Real.pi)..Real.pi,
        (besselJ q.1 z * besselJ q.2 w) * exp (((q.1 + q.2 - k : ℤ) : ℂ) * θ * I)) = 0 := by
    rintro ⟨a, b⟩ hab
    have hne : a + b - k ≠ 0 := by
      intro h
      exact hab ⟨a, Prod.ext rfl (by dsimp [emb]; omega)⟩
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I,
      ite_eq_right hne, mul_zero]
  rw [← hinj.hasSum_iff hz_off] at hdom
  convert hdom.mul_left (2 * (Real.pi : ℂ))⁻¹ using 1
  · ext p
    dsimp [emb, Function.comp_def]
    rw [show p + (k - p) - k = 0 by ring, intervalIntegral.integral_const_mul,
      TauCeti.integral_cexp_intCast_mul_mul_I, ite_eq_left rfl, Int.cast_sub]
    field_simp [hpi]
  · rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- Explicit `tsum` form of Neumann's addition theorem over `ℂ`. -/
theorem besselJ_add_eq_tsum (k : ℤ) (z w : ℂ) :
    besselJ k (z + w) = ∑' p : ℤ, besselJ p z * besselJ (k - p) w :=
  (hasSum_besselJ_add k z w).tsum_eq.symm

end Complex

namespace Real

/-- Summability of the real Neumann addition series `∑_{p ∈ ℤ} J_p(x) J_{k - p}(y)`. -/
theorem summable_besselJ_mul_besselJ (k : ℤ) (x y : ℝ) :
    Summable fun p : ℤ ↦ besselJ p x * besselJ (k - p) y := by
  have hc := Complex.summable_besselJ_mul_besselJ k (x : ℂ) (y : ℂ)
  refine Summable.of_norm (hc.norm.congr fun p ↦ ?_)
  rw [← Int.cast_sub, ← ofReal_besselJ_intCast, ← ofReal_besselJ_intCast, ← Complex.ofReal_mul,
    Complex.norm_real, Int.cast_sub]

/-- **Neumann's addition theorem (real form)**:
`∑_{p ∈ ℤ} J_p(x) J_{k - p}(y) = J_k(x + y)` for every `k : ℤ` and `x, y : ℝ`. -/
theorem hasSum_besselJ_add (k : ℤ) (x y : ℝ) :
    HasSum (fun p : ℤ ↦ besselJ p x * besselJ (k - p) y) (besselJ k (x + y)) := by
  have hc := Complex.hasSum_re (Complex.hasSum_besselJ_add k (x : ℂ) (y : ℂ))
  refine (hc.congr_fun fun p ↦ ?_).trans_eq ?_
  · rw [show (k : ℂ) - (p : ℂ) = ((k - p : ℤ) : ℂ) by push_cast; ring,
      ← ofReal_besselJ_intCast, ← ofReal_besselJ_intCast, ← Complex.ofReal_mul,
      Complex.ofReal_re, Int.cast_sub]
  · rw [← Complex.ofReal_add, ← ofReal_besselJ_intCast, Complex.ofReal_re]

/-- Explicit `tsum` form of Neumann's addition theorem over `ℝ`. -/
theorem besselJ_add_eq_tsum (k : ℤ) (x y : ℝ) :
    besselJ k (x + y) = ∑' p : ℤ, besselJ p x * besselJ (k - p) y :=
  (hasSum_besselJ_add k x y).tsum_eq.symm

/-- Symmetric `ℕ`-folded Neumann addition identity over `ℝ`:
`J_k(x + y) = ∑_{p=0}^∞ η_p J_p(x) (J_{k - p}(y) + (-1)^p J_{k + p}(y))`,
where `η_0 = 1/2` and `η_p = 1` for `p ≥ 1`. -/
theorem hasSum_besselJ_add_nat (k : ℤ) (x y : ℝ) :
    HasSum (fun p : ℕ ↦ (if p = 0 then (1 / 2 : ℝ) else 1) * besselJ p x *
      (besselJ (k - p) y + (-1 : ℝ) ^ p * besselJ (k + p) y)) (besselJ k (x + y)) := by
  let g : ℤ → ℝ := fun p ↦ besselJ p x * besselJ (k - p) y
  let f : ℕ → ℝ := fun p ↦ (if p = 0 then (1 / 2 : ℝ) else 1) * besselJ p x *
    (besselJ (k - p) y + (-1 : ℝ) ^ p * besselJ (k + p) y)
  have hg : HasSum g (besselJ k (x + y)) := hasSum_besselJ_add k x y
  let eSum : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))
      invFun := fun z ↦ match z with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc n => Sum.inr n
      left_inv := fun s ↦ by rcases s with n | n <;> rfl
      right_inv := fun z ↦ by cases z <;> simp [Int.negSucc_eq] }
  have hsum_lr : HasSum (g ∘ eSum) (besselJ k (x + y)) := eSum.hasSum_iff.mpr hg
  have hpos : Summable fun p : ℕ ↦ g (p : ℤ) :=
    hg.summable.comp_injective Nat.cast_injective
  have hneg : Summable fun p : ℕ ↦ g (-((p + 1 : ℕ) : ℤ)) :=
    hg.summable.comp_injective (fun a b hab ↦ by omega)
  have hsplit : (∑' p : ℕ, g (p : ℤ)) + (∑' p : ℕ, g (-((p + 1 : ℕ) : ℤ))) =
      besselJ k (x + y) :=
    (hpos.hasSum.sum hneg.hasSum).unique hsum_lr
  have hpos1 : HasSum (fun p : ℕ ↦ g ((p + 1 : ℕ) : ℤ)) ((∑' p : ℕ, g (p : ℤ)) - g 0) := by
    have h1 := (hasSum_nat_add_iff' 1 (f := fun p : ℕ ↦ g (p : ℤ))).mpr hpos.hasSum
    simpa only [Finset.sum_range_one, Nat.cast_zero, add_comm 1] using h1
  have hf0 : f 0 = g 0 := by
    dsimp only [f, g]
    rw [ite_eq_left rfl, pow_zero, one_mul, Nat.cast_zero, sub_zero, add_zero]
    ring_nf
  have hf1 (p : ℕ) : f (p + 1) = g ((p + 1 : ℕ) : ℤ) + g (-((p + 1 : ℕ) : ℤ)) := by
    dsimp only [f, g]
    rw [ite_eq_right (Nat.succ_ne_zero p), one_mul]
    have hnegJ : besselJ (-((p + 1 : ℕ) : ℝ)) x =
        (-1 : ℝ) ^ (p + 1) * besselJ ((p + 1 : ℕ) : ℝ) x := by
      have hb := besselJ_neg_int ((p + 1 : ℕ) : ℤ) x
      rwa [Int.cast_neg, Int.cast_natCast, zpow_natCast] at hb
    rw [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add, hnegJ]
    push_cast; ring
  have hcomb : HasSum (fun p : ℕ ↦ f (p + 1)) (besselJ k (x + y) - ∑ i ∈ Finset.range 1, f i) := by
    have hsum_eq : (∑' p : ℕ, g (p : ℤ)) - g 0 + (∑' p : ℕ, g (-((p + 1 : ℕ) : ℤ))) =
        besselJ k (x + y) - ∑ i ∈ Finset.range 1, f i := by
      rw [Finset.sum_range_one, hf0]
      linarith [hsplit]
    rw [← hsum_eq]
    exact (hpos1.add hneg.hasSum).congr_fun hf1
  exact (hasSum_nat_add_iff' 1).mp hcomb

/-- Inverse-argument specialization of Neumann's addition theorem:
`∑_{p ∈ ℤ} J_p(x) J_{k - p}(-x) = δ_{k, 0}`. -/
theorem hasSum_besselJ_add_neg_self (k : ℤ) (x : ℝ) :
    HasSum (fun p : ℤ ↦ besselJ p x * besselJ (k - p) (-x)) (if k = 0 then 1 else 0) := by
  have h := hasSum_besselJ_add k x (-x)
  rw [add_neg_cancel] at h
  have hval : besselJ (k : ℝ) 0 = if k = 0 then 1 else 0 := by
    rw [besselJ_zero]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, Int.cast_ne_zero.mpr hk]
  rwa [hval] at h

/-- Double-argument specialization at order `0`:
`∑_{p ∈ ℤ} (-1)^p J_p(x)^2 = J_0(2 x)`. -/
theorem hasSum_besselJ_zero_double (x : ℝ) :
    HasSum (fun p : ℤ ↦ (-1 : ℝ) ^ p * (besselJ p x) ^ 2) (besselJ 0 (2 * x)) := by
  have h := hasSum_besselJ_add 0 x x
  rw [← two_mul, Int.cast_zero] at h
  refine h.congr_fun fun p ↦ ?_
  rw [zero_sub, ← Int.cast_neg, besselJ_neg_int]
  ring

end Real

/-! ### DLMF 10.22.13 Bessel–cosine integral -/

namespace Complex

/-- Product-of-Bessels Fourier series expansion for `J_p(δ cos τ)` for any `p : ℤ`, `δ : ℂ`,
and `τ : ℝ`. -/
theorem hasSum_besselJ_mul_cos (p : ℤ) (δ : ℂ) (τ : ℝ) :
    HasSum (fun b : ℤ ↦ besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2) *
      exp (I * ((p - 2 * b : ℤ) : ℂ) * τ)) (besselJ p (δ * Real.cos τ)) := by
  have hpair := summable_besselJ_pair (δ / 2) (δ / 2)
  have hdom : HasSum (fun q : ℤ × ℤ ↦ ∫ θ in (-Real.pi)..Real.pi,
        (besselJ q.1 (δ / 2) * besselJ q.2 (δ / 2) * exp (I * ((q.1 - q.2 : ℤ) : ℂ) * τ)) *
          exp (((q.1 + q.2 - p : ℤ) : ℂ) * θ * I))
      (∫ θ in (-Real.pi)..Real.pi, exp (I * ((δ * Real.cos τ) * Real.sin θ - p * θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun q _ ↦ ‖besselJ q.1 (δ / 2)‖ * ‖besselJ q.2 (δ / 2)‖) (fun q ↦ by fun_prop)
      (fun q ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hpair)
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦ ?_)
    · rw [norm_mul, norm_mul, norm_mul,
        show I * ((q.1 - q.2 : ℤ) : ℂ) * τ = (((q.1 - q.2 : ℤ) * τ : ℝ) : ℂ) * I by
          push_cast; ring,
        show ((q.1 + q.2 - p : ℤ) : ℂ) * θ * I = (((q.1 + q.2 - p : ℤ) * θ : ℝ) : ℂ) * I by
          push_cast; ring,
        norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, mul_one, mul_one]
    · have h1 := hasSum_jacobiAnger (δ / 2) (θ + τ)
      have h2 := hasSum_jacobiAnger (δ / 2) (θ - τ)
      have hn1 : Summable fun m : ℤ ↦ ‖besselJ m (δ / 2) * exp (I * m * (θ + τ : ℝ))‖ :=
        (summable_norm_besselJ_int (δ / 2)).congr fun m ↦ by
          rw [norm_mul, show I * (m : ℂ) * ((θ + τ : ℝ) : ℂ) =
            ((m * (θ + τ) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one]
      have hn2 : Summable fun m : ℤ ↦ ‖besselJ m (δ / 2) * exp (I * m * (θ - τ : ℝ))‖ :=
        (summable_norm_besselJ_int (δ / 2)).congr fun m ↦ by
          rw [norm_mul, show I * (m : ℂ) * ((θ - τ : ℝ) : ℂ) =
            ((m * (θ - τ) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one]
      have hmul := (h1.mul h2 (summable_mul_of_summable_norm hn1 hn2)).mul_right
        (exp (-I * p * θ))
      convert hmul using 1
      · ext q
        have hexp : exp (I * (q.1 : ℂ) * ((θ + τ : ℝ) : ℂ)) *
            exp (I * (q.2 : ℂ) * ((θ - τ : ℝ) : ℂ)) * exp (-I * p * θ) =
            exp (I * ((q.1 - q.2 : ℤ) : ℂ) * τ) *
            exp (((q.1 + q.2 - p : ℤ) : ℂ) * θ * I) := by
          rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
        calc (besselJ (q.1 : ℂ) (δ / 2) * besselJ (q.2 : ℂ) (δ / 2) *
              exp (I * ((q.1 - q.2 : ℤ) : ℂ) * τ)) * exp (((q.1 + q.2 - p : ℤ) : ℂ) * θ * I)
            = (besselJ (q.1 : ℂ) (δ / 2) * besselJ (q.2 : ℂ) (δ / 2)) *
              (exp (I * ((q.1 - q.2 : ℤ) : ℂ) * τ) *
                exp (((q.1 + q.2 - p : ℤ) : ℂ) * θ * I)) := by ring
          _ = (besselJ (q.1 : ℂ) (δ / 2) * besselJ (q.2 : ℂ) (δ / 2)) *
              (exp (I * (q.1 : ℂ) * ((θ + τ : ℝ) : ℂ)) *
                exp (I * (q.2 : ℂ) * ((θ - τ : ℝ) : ℂ)) * exp (-I * p * θ)) := by rw [hexp]
          _ = besselJ (q.1 : ℂ) (δ / 2) * exp (I * (q.1 : ℂ) * ((θ + τ : ℝ) : ℂ)) *
              (besselJ (q.2 : ℂ) (δ / 2) * exp (I * (q.2 : ℂ) * ((θ - τ : ℝ) : ℂ))) *
              exp (-I * p * θ) := by ring
      · have htrig : Real.sin (θ + τ) + Real.sin (θ - τ) = 2 * Real.cos τ * Real.sin θ := by
          rw [Real.sin_add, Real.sin_sub]; ring
        have hsin : (Real.sin (θ + τ) : ℂ) + (Real.sin (θ - τ) : ℂ) =
            2 * (Real.cos τ : ℂ) * (Real.sin θ : ℂ) := by exact_mod_cast htrig
        rw [← exp_add, ← exp_add]
        congr 1
        rw [← mul_add, mul_assoc I (δ / 2), hsin]
        ring
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hrhs : (∫ θ in (-Real.pi)..Real.pi,
      exp (I * ((δ * Real.cos τ) * Real.sin θ - p * θ))) =
      2 * (Real.pi : ℂ) * besselJ p (δ * Real.cos τ) := by
    rw [besselJ_int_eq_integral p (δ * Real.cos τ), ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  rw [hrhs] at hdom
  let emb : ℤ → ℤ × ℤ := fun b ↦ (p - b, b)
  have hinj : Function.Injective emb := fun a b hab ↦ (Prod.mk.inj hab).2
  have hz_off : ∀ q : ℤ × ℤ, q ∉ range emb →
      (∫ θ in (-Real.pi)..Real.pi,
        (besselJ q.1 (δ / 2) * besselJ q.2 (δ / 2) * exp (I * ((q.1 - q.2 : ℤ) : ℂ) * τ)) *
          exp (((q.1 + q.2 - p : ℤ) : ℂ) * θ * I)) = 0 := by
    rintro ⟨a, b⟩ hab
    have hne : a + b - p ≠ 0 := by
      intro h
      exact hab ⟨b, Prod.ext (by dsimp [emb]; omega) rfl⟩
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I,
      ite_eq_right hne, mul_zero]
  rw [← hinj.hasSum_iff hz_off] at hdom
  convert hdom.mul_left (2 * (Real.pi : ℂ))⁻¹ using 1
  · ext b
    dsimp [emb, Function.comp_def]
    rw [show (p - b) + b - p = 0 by ring, show (p - b) - b = p - 2 * b by ring,
      intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I,
      ite_eq_left rfl]
    field_simp [hpi]
  · rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- Continuity of `Complex.besselJ (p : ℂ)` for integer orders `p : ℤ`. -/
private theorem continuous_besselJ_int_complex (p : ℤ) :
    Continuous fun w : ℂ ↦ besselJ (p : ℂ) w :=
  continuous_iff_continuousAt.mpr fun w ↦ (analyticAt_besselJ_int p w).continuousAt

/-- **DLMF 10.22.13 Bessel–cosine integral (complex form)**:
`∫_0^π J_p(δ cos τ) cos(ℓ τ) dτ` equals `π J_{(p+ℓ)/2}(δ/2) J_{(p-ℓ)/2}(δ/2)` when `p + ℓ`
is even and `0` when `p + ℓ` is odd. -/
theorem integral_besselJ_mul_cos (p ℓ : ℤ) (δ : ℂ) :
    (∫ τ in (0 : ℝ)..Real.pi, besselJ p (δ * Real.cos τ) * Real.cos (ℓ * τ)) =
      if (p + ℓ) % 2 = 0 then
        (Real.pi : ℂ) * besselJ (((p + ℓ) / 2 : ℤ) : ℂ) (δ / 2) *
          besselJ (((p - ℓ) / 2 : ℤ) : ℂ) (δ / 2)
      else 0 := by
  have hpair : Summable fun b : ℤ ↦
      ‖besselJ ((p - b : ℤ) : ℂ) (δ / 2)‖ * ‖besselJ (b : ℂ) (δ / 2)‖ := by
    have h1 : Summable fun b : ℤ ↦ ‖besselJ ((p - b : ℤ) : ℂ) (δ / 2)‖ :=
      (summable_norm_besselJ_int (δ / 2)).comp_injective (fun _ _ hab ↦ by omega)
    exact summable_norm_mul_norm h1 (summable_norm_besselJ_int (δ / 2))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hdom : HasSum (fun b : ℤ ↦ ∫ τ in (-Real.pi)..Real.pi,
        (besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2) *
          exp (I * ((p - 2 * b : ℤ) : ℂ) * τ)) * Real.cos (ℓ * τ))
      (∫ τ in (-Real.pi)..Real.pi, besselJ p (δ * Real.cos τ) * Real.cos (ℓ * τ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun b _ ↦ ‖besselJ ((p - b : ℤ) : ℂ) (δ / 2)‖ * ‖besselJ (b : ℂ) (δ / 2)‖)
      (fun b ↦ by fun_prop)
      (fun b ↦ ae_of_all _ fun τ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hpair)
      intervalIntegrable_const (ae_of_all _ fun τ _ ↦ ?_)
    · rw [norm_mul, norm_mul, norm_mul,
        show I * ((p - 2 * b : ℤ) : ℂ) * τ = (((p - 2 * b : ℤ) * τ : ℝ) : ℂ) * I by
          push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    · exact (hasSum_besselJ_mul_cos p δ τ).mul_right _
  have heven_int : (∫ τ in (-Real.pi)..Real.pi,
      besselJ p (δ * Real.cos τ) * Real.cos (ℓ * τ)) =
      2 * ∫ τ in (0 : ℝ)..Real.pi, besselJ p (δ * Real.cos τ) * Real.cos (ℓ * τ) := by
    let g : ℝ → ℂ := fun τ ↦ besselJ p (δ * Real.cos τ) * Real.cos (ℓ * τ)
    have hg_cont : Continuous g :=
      ((continuous_besselJ_int_complex p).comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hg_int (a b : ℝ) : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable a b
    have hsym : (∫ τ in (-Real.pi)..0, g τ) = ∫ τ in (0 : ℝ)..Real.pi, g τ := by
      have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g).symm
      rw [neg_zero] at h; rw [h]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp [g]
      rw [Real.cos_neg, show (ℓ : ℝ) * -τ = -(ℓ * τ) by ring, Real.cos_neg]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-Real.pi) 0)
      (hg_int 0 Real.pi), hsym, two_mul]
  have hterm (b : ℤ) : (∫ τ in (-Real.pi)..Real.pi,
        (besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2) *
          exp (I * ((p - 2 * b : ℤ) : ℂ) * τ)) * Real.cos (ℓ * τ)) =
      ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
        (if p - 2 * b + ℓ = 0 then 2 * (Real.pi : ℂ) else 0) +
      ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
        (if p - 2 * b - ℓ = 0 then 2 * (Real.pi : ℂ) else 0) := by
    have hcos (τ : ℝ) : (Real.cos (ℓ * τ) : ℂ) =
        (exp (((ℓ : ℤ) : ℂ) * τ * I) + exp (-(((ℓ : ℤ) : ℂ) * τ * I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
    have hcongr : (∫ τ in (-Real.pi)..Real.pi,
        (besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2) *
          exp (I * ((p - 2 * b : ℤ) : ℂ) * τ)) * Real.cos (ℓ * τ)) =
        ∫ τ in (-Real.pi)..Real.pi,
          ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
            exp (((p - 2 * b + ℓ : ℤ) : ℂ) * τ * I) +
          ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
            exp (((p - 2 * b - ℓ : ℤ) : ℂ) * τ * I) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [hcos τ]
      have ha : exp (I * ((p - 2 * b : ℤ) : ℂ) * τ) * exp (((ℓ : ℤ) : ℂ) * τ * I) =
          exp (((p - 2 * b + ℓ : ℤ) : ℂ) * τ * I) := by
        rw [← exp_add]; congr 1; push_cast; ring
      have hb : exp (I * ((p - 2 * b : ℤ) : ℂ) * τ) * exp (-(((ℓ : ℤ) : ℂ) * τ * I)) =
          exp (((p - 2 * b - ℓ : ℤ) : ℂ) * τ * I) := by
        rw [← exp_add]; congr 1; push_cast; ring
      linear_combination ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) *
        besselJ (b : ℂ) (δ / 2)) * (ha + hb)
    have hint1 : IntervalIntegrable (fun τ : ℝ ↦
        ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
          exp (((p - 2 * b + ℓ : ℤ) : ℂ) * τ * I)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable (-Real.pi) Real.pi
    have hint2 : IntervalIntegrable (fun τ : ℝ ↦
        ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
          exp (((p - 2 * b - ℓ : ℤ) : ℂ) * τ * I)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable (-Real.pi) Real.pi
    rw [hcongr, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      TauCeti.integral_cexp_intCast_mul_mul_I, TauCeti.integral_cexp_intCast_mul_mul_I]
  simp_rw [hterm] at hdom
  rw [heven_int] at hdom
  by_cases hev : (p + ℓ) % 2 = 0
  · rw [ite_eq_left hev]
    set b₁ : ℤ := (p + ℓ) / 2
    set b₂ : ℤ := (p - ℓ) / 2
    have hb₁ : 2 * b₁ = p + ℓ := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hev)
    have hb₂ : 2 * b₂ = p - ℓ :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
    have hpb₁ : p - b₁ = b₂ := by omega
    have hpb₂ : p - b₂ = b₁ := by omega
    set V : ℂ := (Real.pi : ℂ) * besselJ (b₁ : ℂ) (δ / 2) * besselJ (b₂ : ℂ) (δ / 2)
    have hs1 : HasSum (fun b : ℤ ↦
        ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
          (if p - 2 * b + ℓ = 0 then 2 * (Real.pi : ℂ) else 0)) V := by
      refine (hasSum_ite_eq b₁ V).congr_fun fun b ↦ ?_
      by_cases hb : b = b₁
      · subst hb
        rw [ite_eq_left (by omega), ite_eq_left rfl, hpb₁]
        simp [V]; ring
      · rw [ite_eq_right (by omega), ite_eq_right hb, mul_zero]
    have hs2 : HasSum (fun b : ℤ ↦
        ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
          (if p - 2 * b - ℓ = 0 then 2 * (Real.pi : ℂ) else 0)) V := by
      refine (hasSum_ite_eq b₂ V).congr_fun fun b ↦ ?_
      by_cases hb : b = b₂
      · subst hb
        rw [ite_eq_left (by omega), ite_eq_left rfl, hpb₂]
        simp [V]; ring
      · rw [ite_eq_right (by omega), ite_eq_right hb, mul_zero]
    have htot := hdom.unique (hs1.add hs2)
    rw [← two_mul] at htot
    exact mul_left_cancel₀ two_ne_zero htot
  · rw [ite_eq_right hev]
    have hzero : HasSum (fun b : ℤ ↦
        ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
          (if p - 2 * b + ℓ = 0 then 2 * (Real.pi : ℂ) else 0) +
        ((1 / 2 : ℂ) * besselJ ((p - b : ℤ) : ℂ) (δ / 2) * besselJ (b : ℂ) (δ / 2)) *
          (if p - 2 * b - ℓ = 0 then 2 * (Real.pi : ℂ) else 0)) (0 : ℂ) := by
      refine hasSum_zero.congr_fun fun b ↦ ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    have htot := hdom.unique hzero
    exact mul_left_cancel₀ two_ne_zero (by simpa using htot)

end Complex

namespace Real

/-- **DLMF 10.22.13 Bessel–cosine integral (real form)**:
`∫_0^π J_p(δ cos τ) cos(ℓ τ) dτ` equals `π J_{(p+ℓ)/2}(δ/2) J_{(p-ℓ)/2}(δ/2)` when `p + ℓ`
is even and `0` when `p + ℓ` is odd. -/
theorem integral_besselJ_mul_cos (p ℓ : ℤ) (δ : ℝ) :
    (∫ τ in (0 : ℝ)..π, besselJ p (δ * cos τ) * cos (ℓ * τ)) =
      if (p + ℓ) % 2 = 0 then
        π * besselJ (((p + ℓ) / 2 : ℤ) : ℝ) (δ / 2) *
          besselJ (((p - ℓ) / 2 : ℤ) : ℝ) (δ / 2)
      else 0 := by
  have hc := congrArg Complex.re (Complex.integral_besselJ_mul_cos p ℓ (δ : ℂ))
  have hint_cont : Continuous fun τ : ℝ ↦
      Complex.besselJ p ((δ : ℂ) * Real.cos τ) * Real.cos (ℓ * τ) := by
    have hb : Continuous fun w : ℂ ↦ Complex.besselJ (p : ℂ) w :=
      continuous_iff_continuousAt.mpr fun w ↦ (Complex.analyticAt_besselJ_int p w).continuousAt
    exact (hb.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_cos))).mul
      (Complex.continuous_ofReal.comp (continuous_cos.comp (continuous_const.mul continuous_id)))
  have hint : (∫ τ in (0 : ℝ)..π,
      Complex.besselJ p ((δ : ℂ) * Real.cos τ) * Real.cos (ℓ * τ)).re =
      ∫ τ in (0 : ℝ)..π, besselJ p (δ * cos τ) * cos (ℓ * τ) := by
    rw [← RCLike.re_to_complex,
      ← intervalIntegral.intervalIntegral_re (hint_cont.intervalIntegrable 0 π)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [RCLike.re_to_complex, show ((δ : ℂ) * Real.cos τ) = ((δ * cos τ : ℝ) : ℂ) by
      push_cast; rfl,
      ← ofReal_besselJ_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hint] at hc
  rw [hc]
  split_ifs with hev
  · rw [show ((δ : ℂ) / 2) = ((δ / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_besselJ_intCast, ← ofReal_besselJ_intCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp

/-- Zero-order specialization: `∫_0^π J_0(δ cos τ) dτ = π J_0(δ / 2)^2`. -/
theorem integral_besselJ_zero_mul_cos_zero (δ : ℝ) :
    (∫ τ in (0 : ℝ)..π, besselJ 0 (δ * cos τ)) = π * (besselJ 0 (δ / 2)) ^ 2 := by
  have h := integral_besselJ_mul_cos 0 0 δ
  simp only [add_zero, Int.cast_zero, Int.zero_ediv, sub_zero, zero_mul, cos_zero, mul_one] at h
  rw [h, ite_eq_left (by decide), sq, mul_assoc]

/-- Odd-parity vanishing: `∫_0^π J_p(δ cos τ) cos(ℓ τ) dτ = 0` when `(p + ℓ) % 2 ≠ 0`. -/
theorem integral_besselJ_mul_cos_of_odd {p ℓ : ℤ} (h : (p + ℓ) % 2 ≠ 0) (δ : ℝ) :
    (∫ τ in (0 : ℝ)..π, besselJ p (δ * cos τ) * cos (ℓ * τ)) = 0 := by
  rw [integral_besselJ_mul_cos, ite_eq_right h]

end Real

/-! ### DLMF 10.23.12 Bessel multiplication theorem -/

namespace Complex

private theorem hasSum_besselJ_mul_aux (n : ℕ) (lam z : ℂ) :
    let F : ℕ × ℕ → ℂ := fun p ↦ lam ^ n * ((-1 : ℂ) ^ (p.1 + p.2) * (lam ^ 2 - 1) ^ p.1 *
      (z / 2) ^ (2 * (p.1 + p.2) + n) /
      (p.1.factorial * p.2.factorial * (p.1 + p.2 + n).factorial))
    Summable F := by
  intro F
  set A : ℝ := ‖lam‖ ^ n * ‖z / 2‖ ^ n
  set u : ℝ := ‖lam ^ 2 - 1‖ * ‖z / 2‖ ^ 2
  set v : ℝ := ‖z / 2‖ ^ 2
  have hdom : Summable fun p : ℕ × ℕ ↦
      A * (u ^ p.1 / p.1.factorial) * (v ^ p.2 / p.2.factorial) := by
    have h1 := (Real.summable_pow_div_factorial u).mul_left A
    have h2 := Real.summable_pow_div_factorial v
    simpa [mul_assoc] using h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨k, j⟩ ↦ ?_)
  dsimp only [F]
  rw [norm_mul, norm_pow, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, norm_pow, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_natCast]
  have hfac : (1 : ℝ) ≤ ((k + j + n).factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos _)
  have hpow : ‖z / 2‖ ^ (2 * (k + j) + n) =
      ‖z / 2‖ ^ n * (‖z / 2‖ ^ 2) ^ k * (‖z / 2‖ ^ 2) ^ j := by
    rw [show 2 * (k + j) + n = n + 2 * k + 2 * j by omega, pow_add, pow_add, pow_mul, pow_mul]
  rw [hpow]
  calc ‖lam‖ ^ n * (‖lam ^ 2 - 1‖ ^ k * (‖z / 2‖ ^ n * (‖z / 2‖ ^ 2) ^ k * (‖z / 2‖ ^ 2) ^ j) /
          ((k.factorial : ℝ) * (j.factorial : ℝ) * ((k + j + n).factorial : ℝ)))
      ≤ ‖lam‖ ^ n * (‖lam ^ 2 - 1‖ ^ k * (‖z / 2‖ ^ n * (‖z / 2‖ ^ 2) ^ k * (‖z / 2‖ ^ 2) ^ j) /
          ((k.factorial : ℝ) * (j.factorial : ℝ) * 1)) := by gcongr
    _ = A * (u ^ k / k.factorial) * (v ^ j / j.factorial) := by
        simp only [A, u, v, mul_pow]; ring

/-- **DLMF 10.23.12 Bessel multiplication theorem (complex form)**:
`∑_{k=0}^∞ λ^n (-1)^k (λ^2 - 1)^k (z / 2)^k / k! J_{n + k}(z) = J_n(λ z)`. -/
theorem hasSum_besselJ_mul (n : ℕ) (lam z : ℂ) :
    HasSum (fun k : ℕ ↦ lam ^ n * ((-1 : ℂ) ^ k * (lam ^ 2 - 1) ^ k * (z / 2) ^ k /
      k.factorial * besselJ ((n + k : ℕ) : ℂ) z)) (besselJ n (lam * z)) := by
  let F : ℕ × ℕ → ℂ := fun p ↦ lam ^ n * ((-1 : ℂ) ^ (p.1 + p.2) * (lam ^ 2 - 1) ^ p.1 *
    (z / 2) ^ (2 * (p.1 + p.2) + n) / (p.1.factorial * p.2.factorial * (p.1 + p.2 + n).factorial))
  have hF : Summable F := hasSum_besselJ_mul_aux n lam z
  have hcol (k : ℕ) : HasSum (fun j : ℕ ↦ F (k, j))
      (lam ^ n * ((-1 : ℂ) ^ k * (lam ^ 2 - 1) ^ k * (z / 2) ^ k / k.factorial *
        besselJ ((n + k : ℕ) : ℂ) z)) := by
    have hb := (hasSum_besselJ_natCast (n + k) z).mul_left
      (lam ^ n * ((-1 : ℂ) ^ k * (lam ^ 2 - 1) ^ k * (z / 2) ^ k / k.factorial))
    refine (hb.congr_fun fun j ↦ ?_).trans_eq (by ring_nf)
    dsimp only [F]
    have hpow : (z / 2) ^ (2 * (k + j) + n) = (z / 2) ^ k * (z / 2) ^ (2 * j + (n + k)) := by
      rw [← pow_add]; congr 1; omega
    have hsign : (-1 : ℂ) ^ (k + j) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ j := pow_add _ _ _
    have hfac : ((k + j + n).factorial : ℂ) = ((j + (n + k)).factorial : ℂ) := by
      congr 2; omega
    rw [hpow, hsign, hfac]; ring
  let fib : ℕ × ℕ → ℕ := fun p ↦ p.1 + p.2
  let eFib := Equiv.sigmaFiberEquiv fib
  have hF_sig : Summable (F ∘ eFib) := eFib.summable_iff.mpr hF
  have hfib_sum (m : ℕ) : HasSum (fun p : {p : ℕ × ℕ // fib p = m} ↦ F p.1)
      ((-1 : ℂ) ^ m * (lam * z / 2) ^ (2 * m + n) / (m.factorial * (m + n).factorial)) := by
    let e2 : Fin (m + 1) ≃ {p : ℕ × ℕ // fib p = m} :=
      { toFun := fun k ↦ ⟨(k.1, m - k.1), by dsimp [fib]; omega⟩
        invFun := fun p ↦ ⟨p.1.1, by have hp : p.1.1 + p.1.2 = m := p.2; omega⟩
        left_inv := fun k ↦ Fin.ext rfl
        right_inv := fun ⟨⟨k, j⟩, hkj⟩ ↦ Subtype.ext <| Prod.ext rfl
          (by have h : k + j = m := hkj; dsimp; omega) }
    rw [← e2.hasSum_iff]
    have hsum_eq : (∑ k : Fin (m + 1), F (e2 k).1) =
        (-1 : ℂ) ^ m * (lam * z / 2) ^ (2 * m + n) / (m.factorial * (m + n).factorial) := by
      have hsum_s : (∑ k : Fin (m + 1), F (e2 k).1) =
          ∑ k ∈ Finset.range (m + 1), F (k, m - k) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ F (k, m - k))]
        rfl
      rw [hsum_s]
      have hbin := add_pow (lam ^ 2 - 1) (1 : ℂ) m
      rw [sub_add_cancel, ← pow_mul] at hbin
      have hsum_term : (∑ k ∈ Finset.range (m + 1), F (k, m - k)) =
          (-1 : ℂ) ^ m * (lam ^ n * (z / 2) ^ (2 * m + n)) / (m.factorial * (m + n).factorial) *
            (∑ k ∈ Finset.range (m + 1),
              (lam ^ 2 - 1) ^ k * (1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkm : k + (m - k) = m := Nat.add_sub_of_le hk_le
        have hch := Nat.choose_mul_factorial_mul_factorial hk_le
        have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmfac : ((m - k).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmnfac : ((m + n).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm_fac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hchC : (m.choose k : ℂ) * k.factorial * (m - k).factorial = m.factorial := by
          exact_mod_cast hch
        dsimp only [F]
        rw [hkm, one_pow, mul_one]
        field_simp [hkfac, hmfac, hmnfac, hm_fac]
        rw [← hchC]; ring
      rw [hsum_term, ← hbin]
      have hpow_lam : lam ^ n * (z / 2) ^ (2 * m + n) * lam ^ (2 * m) =
          (lam * z / 2) ^ (2 * m + n) := by
        rw [mul_div_assoc lam z 2, mul_pow, pow_add, pow_mul]; ring
      linear_combination (-1 : ℂ) ^ m / ((m.factorial : ℂ) * (m + n).factorial) * hpow_lam
    rw [← hsum_eq]
    exact hasSum_fintype fun k : Fin (m + 1) ↦ F (e2 k).1
  have hF_val : HasSum F (besselJ n (lam * z)) :=
    eFib.hasSum_iff.mp (HasSum.sigma_of_hasSum (hasSum_besselJ_natCast n (lam * z)) hfib_sum hF_sig)
  exact ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hF_val).sigma hcol

/-- Explicit `tsum` form of DLMF 10.23.12 Bessel multiplication theorem over `ℂ`. -/
theorem besselJ_mul_eq_tsum (n : ℕ) (lam z : ℂ) :
    besselJ n (lam * z) = ∑' k : ℕ, lam ^ n * ((-1 : ℂ) ^ k * (lam ^ 2 - 1) ^ k * (z / 2) ^ k /
      k.factorial * besselJ ((n + k : ℕ) : ℂ) z) :=
  (hasSum_besselJ_mul n lam z).tsum_eq.symm

end Complex

namespace Real

/-- **DLMF 10.23.12 Bessel multiplication theorem (real form)**:
`∑_{k=0}^∞ λ^n (-1)^k (λ^2 - 1)^k (x / 2)^k / k! J_{n + k}(x) = J_n(λ x)`. -/
theorem hasSum_besselJ_mul (n : ℕ) (lam x : ℝ) :
    HasSum (fun k : ℕ ↦ lam ^ n * ((-1 : ℝ) ^ k * (lam ^ 2 - 1) ^ k * (x / 2) ^ k /
      k.factorial * besselJ ((n + k : ℕ) : ℝ) x)) (besselJ n (lam * x)) := by
  have hc := Complex.hasSum_re (Complex.hasSum_besselJ_mul n (lam : ℂ) (x : ℂ))
  refine (hc.congr_fun fun k ↦ ?_).trans_eq ?_
  · have hJ : Complex.besselJ ((n + k : ℕ) : ℂ) (x : ℂ) =
        (besselJ ((n + k : ℕ) : ℝ) x : ℂ) := by
      rw [show ((n + k : ℕ) : ℂ) = (((n + k : ℕ) : ℤ) : ℂ) by norm_cast,
        ← ofReal_besselJ_intCast]
      norm_cast
    rw [hJ]
    have hre : ((lam : ℂ) ^ n * ((-1 : ℂ) ^ k * ((lam : ℂ) ^ 2 - 1) ^ k * ((x : ℂ) / 2) ^ k /
        (k.factorial : ℂ) * (besselJ ((n + k : ℕ) : ℝ) x : ℂ))) =
        ((lam ^ n * ((-1 : ℝ) ^ k * (lam ^ 2 - 1) ^ k * (x / 2) ^ k /
          (k.factorial : ℝ) * besselJ ((n + k : ℕ) : ℝ) x) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hre, Complex.ofReal_re]
  · rw [show (n : ℂ) = ((n : ℤ) : ℂ) by norm_cast, ← Complex.ofReal_mul,
      ← ofReal_besselJ_intCast, Complex.ofReal_re]
    norm_cast

/-- Explicit `tsum` form of DLMF 10.23.12 Bessel multiplication theorem over `ℝ`. -/
theorem besselJ_mul_eq_tsum (n : ℕ) (lam x : ℝ) :
    besselJ n (lam * x) = ∑' k : ℕ, lam ^ n * ((-1 : ℝ) ^ k * (lam ^ 2 - 1) ^ k * (x / 2) ^ k /
      k.factorial * besselJ ((n + k : ℕ) : ℝ) x) :=
  (hasSum_besselJ_mul n lam x).tsum_eq.symm

/-- Zero-scaling specialization at order `0`: `∑_{k=0}^∞ (x / 2)^k / k! * J_k(x) = 1`. -/
theorem hasSum_div_factorial_mul_besselJ (x : ℝ) :
    HasSum (fun k : ℕ ↦ (x / 2) ^ k / k.factorial * besselJ (k : ℝ) x) 1 := by
  have h := hasSum_besselJ_mul 0 0 x
  rw [zero_mul, besselJ_zero, ite_eq_left (by norm_num)] at h
  refine h.congr_fun fun k ↦ ?_
  rw [pow_zero, one_mul, sq, mul_zero, zero_sub, neg_pow, one_pow, mul_one,
    show (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = ((-1 : ℝ) * (-1 : ℝ)) ^ k by rw [mul_pow],
    show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_mul, zero_add]

end Real

end
