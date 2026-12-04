module

public import PaperLib.NumberTheory.Cyclotomic.Catalan.CasselsWieferich
public import PaperLib.NumberTheory.Cyclotomic.Catalan.StickelbergerAnnihilation
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.NumberTheory.Cyclotomic.Catalan.RealCyclotomicBound

open NumberField
open PaperLib.NumberTheory.Cyclotomic.Catalan.CasselsWieferich
open PaperLib.NumberTheory.Cyclotomic.Catalan.StickelbergerAnnihilation

/-!
# Real Cyclotomic Units, Runge-Type Power Series Bound, and Mihăilescu's Theorem

This module develops three components of the cyclotomic proof of Mihăilescu's theorem
(Catalan's conjecture):

1. **Real cyclotomic units and congruences modulo `q^2`**: construction of real cyclotomic units
   in the maximal totally real subring of `𝓞 (CyclotomicField p ℚ)`, together with `q`-th power
   and Frobenius congruences modulo `q^2` building on `CasselsWieferich`.
2. **Binomial power series and Runge-type remainder bounds**: explicit construction of the
   binomial series `(1 + z)^(1/q)` via generalized binomial coefficients and the Chu–Vandermonde
   identity, explicit Taylor remainder bounds, and an integrality-versus-smallness Runge bound
   for algebraic integers in cyclotomic fields.
3. **Even-exponent reductions and Mihăilescu's theorem**: unconditional proofs for `p = q`,
   `p = q = 2`, and Lebesgue's theorem (`q = 2`, `p` odd prime) via Gaussian integers and `2`-adic
   valuations, together with the clean reduction and assembly of Mihăilescu's theorem.
-/

/-! ## Section 1: Real Cyclotomic Units and Congruences Modulo `q^2` -/

/-- An element of `𝓞 (CyclotomicField p ℚ)` is *real* with respect to the Galois action `σ`
if it is fixed by complex conjugation `σ (-1)`. -/
@[nolint unusedArguments]
def IsRealCyclotomic (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (α : 𝓞 (CyclotomicField p ℚ)) : Prop :=
  σ (-1) α = α

lemma isRealCyclotomic_one (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ))) :
    IsRealCyclotomic p σ 1 := by
  simp [IsRealCyclotomic]

lemma isRealCyclotomic_intCast (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ))) (n : ℤ) :
    IsRealCyclotomic p σ (n : 𝓞 (CyclotomicField p ℚ)) := by
  simp [IsRealCyclotomic]

lemma isRealCyclotomic_mul (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (α β : 𝓞 (CyclotomicField p ℚ))
    (hα : IsRealCyclotomic p σ α) (hβ : IsRealCyclotomic p σ β) :
    IsRealCyclotomic p σ (α * β) := by
  unfold IsRealCyclotomic at *
  rw [map_mul, hα, hβ]

lemma isRealCyclotomic_pow (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (α : 𝓞 (CyclotomicField p ℚ)) (hα : IsRealCyclotomic p σ α) (n : ℕ) :
    IsRealCyclotomic p σ (α ^ n) := by
  unfold IsRealCyclotomic at *
  rw [map_pow, hα]

/-- The product of any algebraic integer with its complex conjugate is real. -/
lemma isRealCyclotomic_mul_conj (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (α : 𝓞 (CyclotomicField p ℚ)) :
    IsRealCyclotomic p σ (α * σ (-1) α) := by
  unfold IsRealCyclotomic
  rw [map_mul]
  have h : σ (-1) (σ (-1) α) = α := by
    change (σ (-1) * σ (-1)) α = α
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
    rfl
  rw [h, mul_comm]

/-- The cyclotomic unit `(1 - ζ^a) / (1 - ζ) = ∑_{i < a} ζ^i` in `𝓞 (CyclotomicField p ℚ)`. -/
noncomputable def cyclotomicUnit (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (a : (ZMod p)ˣ) : 𝓞 (CyclotomicField p ℚ) :=
  ∑ i ∈ Finset.range a.val.val, ζ ^ i

/-- Defining identity `(1 - ζ) * cyclotomicUnit p ζ a = 1 - ζ^a`. -/
lemma one_sub_zeta_mul_cyclotomicUnit (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (a : (ZMod p)ˣ) :
    (1 - ζ) * cyclotomicUnit p ζ a = 1 - ζ ^ a.val.val := by
  unfold cyclotomicUnit
  linear_combination -geom_sum_mul ζ a.val.val

/-- Every cyclotomic unit `cyclotomicUnit p ζ a` is a unit in `𝓞 (CyclotomicField p ℚ)`. -/
lemma isUnit_cyclotomicUnit (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) (a : (ZMod p)ˣ) :
    IsUnit (cyclotomicUnit p ζ a) := by
  have hp : p.Prime := Fact.out
  have huv : cyclotomicUnit p ζ a *
      (∑ j ∈ Finset.range (a⁻¹).val.val, (ζ ^ a.val.val) ^ j) = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hζ.ne_one hp.one_lt).symm)
    rw [← mul_assoc, one_sub_zeta_mul_cyclotomicUnit, mul_comm (1 - ζ ^ a.val.val),
      geom_sum_mul_neg, ← pow_mul, mul_one]
    have hmod : a.val.val * (a⁻¹).val.val % p = 1 := by
      have hcast : ((a.val.val * (a⁻¹).val.val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, Nat.cast_one]
      have h := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h
    have hpow : ζ ^ (a.val.val * (a⁻¹).val.val) = ζ := by
      rw [← Nat.div_add_mod (a.val.val * (a⁻¹).val.val) p, hmod, pow_add, pow_mul,
        hζ.pow_eq_one, one_pow, one_mul, pow_one]
    rw [hpow]
  exact ⟨⟨cyclotomicUnit p ζ a, _, huv, by rw [mul_comm, huv]⟩, rfl⟩

/-- The real cyclotomic unit `ζ^m * (1 - ζ^a) / (1 - ζ)` where `2 * m ≡ 1 - a (mod p)`. -/
noncomputable def realCyclotomicUnit (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (a : (ZMod p)ˣ) : 𝓞 (CyclotomicField p ℚ) :=
  ζ ^ (((2 : ZMod p)⁻¹ * (1 - a.val)).val) * cyclotomicUnit p ζ a

/-- Every real cyclotomic unit is a unit in `𝓞 (CyclotomicField p ℚ)`. -/
lemma isUnit_realCyclotomicUnit (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) (a : (ZMod p)ˣ) :
    IsUnit (realCyclotomicUnit p ζ a) := by
  unfold realCyclotomicUnit
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hζ_unit : IsUnit ζ :=
    ⟨⟨ζ, ζ ^ (p - 1),
      by rw [← pow_succ', Nat.sub_add_cancel hp, hζ.pow_eq_one],
      by rw [← pow_succ, Nat.sub_add_cancel hp, hζ.pow_eq_one]⟩, rfl⟩
  exact (hζ_unit.pow _).mul (isUnit_cyclotomicUnit p ζ hζ a)

/-- For an odd prime `p`, `realCyclotomicUnit p ζ a` is fixed by complex conjugation `σ (-1)`. -/
theorem isRealCyclotomic_realCyclotomicUnit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (hσ : ∀ a : (ZMod p)ˣ, σ a ζ = ζ ^ a.val.val) (a : (ZMod p)ˣ) :
    IsRealCyclotomic p σ (realCyclotomicUnit p ζ a) := by
  have hp : p.Prime := Fact.out
  have h1sub : 1 - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt).symm
  have hpow_mod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % p) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hpow : ∀ k l : ℕ, (k : ZMod p) = (l : ZMod p) → ζ ^ k = ζ ^ l := by
    intro k l hkl
    have hmod : k % p = l % p := by
      have := congr_arg ZMod.val hkl
      simpa [ZMod.val_natCast] using this
    rw [hpow_mod k, hpow_mod l, hmod]
  set m : ZMod p := (2 : ZMod p)⁻¹ * (1 - a.val)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  have h2m : (2 : ZMod p) * m = 1 - a.val := by
    simp only [m, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hσ_neg : σ (-1) ζ = ζ ^ (-1 : ZMod p).val := by
    simpa using hσ (-1)
  have hζ_mul : ζ * σ (-1) ζ = 1 := by
    rw [hσ_neg, ← pow_succ']
    have h0 : (((-1 : ZMod p).val + 1 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simp
    simpa using hpow ((-1 : ZMod p).val + 1) 0 h0
  have hpow1 : ζ * (σ (-1) ζ) ^ (m.val + a.val.val) = ζ ^ m.val := by
    rw [hσ_neg, ← pow_mul, ← pow_succ']
    apply hpow
    push_cast
    simp only [ZMod.natCast_zmod_val]
    calc (-1 : ZMod p) * (m + a.val) + 1 = -m + (1 - a.val) := by ring
      _ = -m + 2 * m := by rw [← h2m]
      _ = m := by ring
  have hpow2 : ζ * (σ (-1) ζ) ^ m.val = ζ ^ (m.val + a.val.val) := by
    rw [hσ_neg, ← pow_mul, ← pow_succ']
    apply hpow
    push_cast
    simp only [ZMod.natCast_zmod_val]
    calc (-1 : ZMod p) * m + 1 = -m + (1 - a.val) + a.val := by ring
      _ = -m + 2 * m + a.val := by rw [← h2m]
      _ = m + a.val := by ring
  have hu : (1 - ζ) * realCyclotomicUnit p ζ a = ζ ^ m.val - ζ ^ (m.val + a.val.val) := by
    unfold realCyclotomicUnit
    calc (1 - ζ) * (ζ ^ m.val * cyclotomicUnit p ζ a)
        = ζ ^ m.val * ((1 - ζ) * cyclotomicUnit p ζ a) := by ring
      _ = ζ ^ m.val * (1 - ζ ^ a.val.val) := by rw [one_sub_zeta_mul_cyclotomicUnit]
      _ = ζ ^ m.val - ζ ^ (m.val + a.val.val) := by rw [mul_sub, mul_one, ← pow_add]
  have hmul : (1 - ζ) * σ (-1) (realCyclotomicUnit p ζ a) = (1 - ζ) * realCyclotomicUnit p ζ a := by
    have h1 : (-ζ) * (1 - σ (-1) ζ) = 1 - ζ := by
      calc (-ζ) * (1 - σ (-1) ζ) = ζ * σ (-1) ζ - ζ := by ring
        _ = 1 - ζ := by rw [hζ_mul]
    calc (1 - ζ) * σ (-1) (realCyclotomicUnit p ζ a)
        = (-ζ) * ((1 - σ (-1) ζ) * σ (-1) (realCyclotomicUnit p ζ a)) := by
          rw [← mul_assoc, h1]
      _ = (-ζ) * σ (-1) ((1 - ζ) * realCyclotomicUnit p ζ a) := by
          rw [map_mul, map_sub, map_one]
      _ = (-ζ) * σ (-1) (ζ ^ m.val - ζ ^ (m.val + a.val.val)) := by rw [hu]
      _ = ζ * (σ (-1) ζ) ^ (m.val + a.val.val) - ζ * (σ (-1) ζ) ^ m.val := by
          rw [map_sub, map_pow, map_pow]; ring
      _ = ζ ^ m.val - ζ ^ (m.val + a.val.val) := by rw [hpow1, hpow2]
      _ = (1 - ζ) * realCyclotomicUnit p ζ a := hu.symm
  exact mul_left_cancel₀ h1sub hmul

/-- Any unit `ε` in `𝓞 (CyclotomicField p ℚ)` satisfies `(ε^q)^(q^(p-1) - 1) ≡ 1 (mod q^2)`. -/
lemma unit_qth_pow_modEq_one_sq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p)
    (ε : 𝓞 (CyclotomicField p ℚ)) (hε : IsUnit ε) :
    (ε ^ q) ^ (q ^ (p - 1) - 1) - 1 ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 (CyclotomicField p ℚ))} := by
  apply pow_q_pow_sub_one_modEq_one_sq p q hqp ε
  rw [Ideal.span_singleton_eq_top.mpr hε, ← Ideal.one_eq_top]
  exact isCoprime_one_left

/-- Congruence modulo `q^2`: if `α = ε * β^q` with `β` coprime to `q`, then
`α^(q^(p-1) - 1) ≡ ε^(q^(p-1) - 1) (mod q^2)`. -/
theorem real_part_congruence_mod_q_sq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p)
    (α ε β : 𝓞 (CyclotomicField p ℚ)) (hα : α = ε * β ^ q)
    (hcop : IsCoprime (Ideal.span {β}) (Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))})) :
    α ^ (q ^ (p - 1) - 1) - ε ^ (q ^ (p - 1) - 1) ∈
      Ideal.span {((q : ℤ) ^ 2 : 𝓞 (CyclotomicField p ℚ))} := by
  have h1 : α ^ (q ^ (p - 1) - 1) - ε ^ (q ^ (p - 1) - 1) =
      ε ^ (q ^ (p - 1) - 1) * ((β ^ q) ^ (q ^ (p - 1) - 1) - 1) := by
    rw [hα, mul_pow]
    ring
  rw [h1]
  exact Ideal.mul_mem_left _ _ (pow_q_pow_sub_one_modEq_one_sq p q hqp β hcop)

/-- Lifting a congruence modulo `q` to `q^2` by taking `q`-th powers: if `γ ≡ 1 (mod q)` in
`𝓞 (CyclotomicField p ℚ)`, then `γ^q ≡ 1 (mod q^2)`. -/
@[nolint unusedArguments]
lemma pow_q_sub_one_mem_span_sq_of_sub_one_mem_span (p q : ℕ) [Fact p.Prime] (_hq : q.Prime)
    (γ : 𝓞 (CyclotomicField p ℚ))
    (hγ : γ - 1 ∈ Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))}) :
    γ ^ q - 1 ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 (CyclotomicField p ℚ))} := by
  rw [Ideal.mem_span_singleton] at hγ ⊢
  obtain ⟨δ, hδ⟩ := hγ
  have hγ_eq : γ = (q : 𝓞 (CyclotomicField p ℚ)) * δ + 1 := by
    linear_combination hδ
  rw [hγ_eq, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  push_cast
  refine Finset.dvd_sum fun k _ => ?_
  rcases k with _ | k
  · simp only [zero_add, pow_one, Nat.choose_one_right]
    exact ⟨δ, by ring⟩
  · rw [mul_pow, pow_succ, pow_succ]
    exact ⟨(q : 𝓞 (CyclotomicField p ℚ)) ^ k * δ ^ (k + 1 + 1) *
      (q.choose (k + 1 + 1) : 𝓞 (CyclotomicField p ℚ)), by ring⟩

/-! ## Section 2: Binomial Power Series and Runge-Type Remainder Bounds -/

/-- Generalized binomial coefficient `C(r, n) = r(r-1)⋯(r-n+1) / n!`. -/
noncomputable def binomCoeff (r : ℝ) (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.range n, (r - (k : ℝ))) / (n.factorial : ℝ)

lemma binomCoeff_zero (r : ℝ) : binomCoeff r 0 = 1 := by
  simp [binomCoeff]

lemma binomCoeff_one (r : ℝ) : binomCoeff r 1 = r := by
  simp [binomCoeff]

lemma binomCoeff_succ (r : ℝ) (n : ℕ) :
    binomCoeff r (n + 1) = binomCoeff r n * (r - (n : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
  simp only [binomCoeff, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  rw [div_mul_eq_mul_div, div_div, mul_comm (n.factorial : ℝ)]

lemma binomCoeff_one_eq_zero (n : ℕ) (hn : 2 ≤ n) : binomCoeff 1 n = 0 := by
  unfold binomCoeff
  rw [Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr (by omega)) (by simp), zero_div]

/-- Chu–Vandermonde identity for generalized binomial coefficients. -/
lemma binomCoeff_add (r s : ℝ) (n : ℕ) :
    binomCoeff (r + s) n = ∑ k ∈ Finset.range (n + 1), binomCoeff r k * binomCoeff s (n - k) := by
  induction n with
  | zero =>
    simp [binomCoeff_zero]
  | succ n ih =>
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn1
    have hsucc : ∀ (x : ℝ) (m : ℕ),
        ((m + 1 : ℕ) : ℝ) * binomCoeff x (m + 1) = binomCoeff x m * (x - (m : ℝ)) := by
      intro x m
      rw [binomCoeff_succ, mul_div_cancel₀ _ (by positivity)]
    rw [hsucc, ih, Finset.sum_mul]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), binomCoeff r k * binomCoeff s (n - k) * (r + s - (n : ℝ)) =
          (∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * binomCoeff r (k
              + 1) * binomCoeff s (n - k)) +
          (∑ k ∈ Finset.range (n + 1), binomCoeff r k * (((n - k
              + 1 : ℕ) : ℝ) * binomCoeff s (n - k + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      rw [hsucc r k, hsucc s (n - k), hcast]
      ring
    rw [hsplit]
    have hS1 :
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * binomCoeff r (k
            + 1) * binomCoeff s (n - k) =
          ∑ k ∈ Finset.range (n + 2), (k : ℝ) * binomCoeff r k * binomCoeff s (n + 1 - k) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_add_right]
    have hS2 :
        ∑ k ∈ Finset.range (n + 1), binomCoeff r k * (((n - k
            + 1 : ℕ) : ℝ) * binomCoeff s (n - k + 1)) =
          ∑ k ∈ Finset.range (n + 2), binomCoeff r k * (((n + 1 - k : ℕ) : ℝ) * binomCoeff s (n
              + 1 - k)) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - k = n - k + 1 := by omega
      rw [hsub]
    rw [hS1, hS2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : ((n + 1 - k : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    rw [hcast]
    ring

/-- Sharp bound `|C(1/q, n)| ≤ 1 / (q * n)` for `q ≥ 2` and `n ≥ 1`. -/
lemma abs_binomCoeff_inv_le (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    |binomCoeff (1 / (q : ℝ)) n| ≤ 1 / ((q : ℝ) * (n : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  induction n, hn using Nat.le_induction with
  | base =>
    rw [binomCoeff_one, Nat.cast_one, mul_one, abs_of_pos (one_div_pos.mpr hq_pos)]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hinv_le : 1 / (q : ℝ) ≤ (k : ℝ) := by
      have h1 : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hq_ge
      linarith
    have habs_sub : |1 / (q : ℝ) - (k : ℝ)| ≤ (k : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hinv_le)]
      have : 0 < 1 / (q : ℝ) := one_div_pos.mpr hq_pos
      linarith
    rw [binomCoeff_succ, abs_div, abs_mul, abs_of_pos hk1_pos]
    calc
      |binomCoeff (1 / (q : ℝ)) k| * |1 / (q : ℝ) - (k : ℝ)| / ((k + 1 : ℕ) : ℝ)
        ≤ (1 / ((q : ℝ) * (k : ℝ))) * (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          gcongr
      _ = 1 / ((q : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
          field_simp

/-- Monotonicity `|C(1/q, n + 1)| ≤ |C(1/q, n)|` for `q ≥ 2` and `n ≥ 1`. -/
lemma abs_binomCoeff_inv_antitone (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    |binomCoeff (1 / (q : ℝ)) (n + 1)| ≤ |binomCoeff (1 / (q : ℝ)) n| := by
  rw [binomCoeff_succ, abs_div, abs_mul]
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [abs_of_pos hn1_pos, div_le_iff₀ hn1_pos]
  have hinv_pos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
  have hinv_le : 1 / (q : ℝ) ≤ 1 := by
    rw [div_le_one hq_pos]
    linarith
  have habs : |1 / (q : ℝ) - (n : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [abs_le]
    push_cast
    constructor <;> linarith
  exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)

/-- Non-vanishing of `C(1/q, n)` for `q ≥ 2` and all `n`. -/
lemma binomCoeff_inv_ne_zero (q n : ℕ) (hq : 2 ≤ q) :
    binomCoeff (1 / (q : ℝ)) n ≠ 0 := by
  unfold binomCoeff
  apply div_ne_zero
  · rw [Finset.prod_ne_zero_iff]
    intro k _
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have h1 : (0 : ℝ) < 1 / (q : ℝ) := by positivity
    have h2 : 1 / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr hq_gt
    rcases k with _ | k
    · simpa using h1.ne'
    · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- Integrality of `q^n * n! * C(1/q, n)`: clearing denominators yields an integer. -/
lemma binomCoeff_inv_mul_denom_eq_int (q n : ℕ) (hq : 1 ≤ q) :
    ((q : ℝ) ^ n * (n.factorial : ℝ)) * binomCoeff (1 / (q : ℝ)) n =
      ((∏ k ∈ Finset.range n, (1 - (k : ℤ) * (q : ℤ)) : ℤ) : ℝ) := by
  unfold binomCoeff
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_assoc, mul_div_cancel₀ _ hfac]
  have hpow : (q : ℝ) ^ n = ∏ _k ∈ Finset.range n, (q : ℝ) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [mul_sub, mul_one_div_cancel hq0, mul_comm (q : ℝ) (k : ℝ)]

/-- The degree-`N` Taylor polynomial of `(1 + z)^(1/q)`. -/
noncomputable def binomPoly (q N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (binomCoeff (1 / (q : ℝ)) n : ℂ) * z ^ n

/-- The binomial power series `∑_{n=0}^∞ C(r, n) z^n` on the open unit disk. -/
noncomputable def binomSeries (r : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (binomCoeff r n : ℂ) * z ^ n

/-- Absolute summability of the binomial series on the open unit disk `‖z‖ < 1`. -/
lemma summable_norm_binomSeries (r : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖(binomCoeff r n : ℂ) * z ^ n‖) := by
  have hc : (‖z‖ + 1) / 2 < 1 := by linarith
  apply summable_of_ratio_norm_eventually_le hc
  obtain ⟨N, hN⟩ := exists_nat_ge (|r| * ‖z‖ / ((1 - ‖z‖) / 2))
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  simp only [norm_norm]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  rw [binomCoeff_succ, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
    pow_succ]
  have hbound : |r - (n : ℝ)| / ((n + 1 : ℕ) : ℝ) * ‖z‖ ≤ (‖z‖ + 1) / 2 := by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have h1 : |r| * ‖z‖ ≤ (n : ℝ) * ((1 - ‖z‖) / 2) := by
      have hpos' : (0 : ℝ) < (1 - ‖z‖) / 2 := by linarith
      exact (div_le_iff₀ hpos').mp (le_trans hN (Nat.cast_le.mpr hn))
    have h2 : |r - (n : ℝ)| ≤ |r| + (n : ℝ) := by
      simpa [Nat.abs_cast] using abs_sub r (n : ℝ)
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have h3 : |r - (n : ℝ)| * ‖z‖ ≤ (|r| + (n : ℝ)) * ‖z‖ :=
      mul_le_mul_of_nonneg_right h2 hz0
    push_cast
    nlinarith
  calc |binomCoeff r n| * |r - (n : ℝ)| / ((n + 1 : ℕ) : ℝ) * (‖z‖ ^ n * ‖z‖)
      = (|r - (n : ℝ)| / ((n + 1 : ℕ) : ℝ) * ‖z‖) * (|binomCoeff r n| * ‖z‖ ^ n) := by ring
    _ ≤ (‖z‖ + 1) / 2 * (|binomCoeff r n| * ‖z‖ ^ n) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)

/-- Multiplicative law `(1 + z)^r * (1 + z)^s = (1 + z)^(r + s)` for the binomial series. -/
lemma binomSeries_add (r s : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    binomSeries r z * binomSeries s z = binomSeries (r + s) z := by
  unfold binomSeries
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_binomSeries r z hz) (summable_norm_binomSeries s z hz)]
  congr 1
  ext n
  rw [binomCoeff_add, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Complex.ofReal_mul]
  have hpow : z ^ k * z ^ (n - k) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)]
  calc
    (binomCoeff r k : ℂ) * z ^ k * ((binomCoeff s (n - k) : ℂ) * z ^ (n - k))
        = (binomCoeff r k : ℂ) * (binomCoeff s (n - k) : ℂ) * (z ^ k * z ^ (n - k)) := by ring
    _ = (binomCoeff r k : ℂ) * (binomCoeff s (n - k) : ℂ) * z ^ n := by rw [hpow]

/-- Power law `((1 + z)^r)^m = (1 + z)^(m * r)` for natural exponents `m`. -/
lemma binomSeries_pow (r : ℝ) (m : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    (binomSeries r z) ^ m = binomSeries ((m : ℝ) * r) z := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, binomSeries]
    symm
    rw [tsum_eq_single 0]
    · simp [binomCoeff_zero]
    · intro n hn
      have h0 : binomCoeff 0 n = 0 := by
        unfold binomCoeff
        have hmem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)
        rw [Finset.prod_eq_zero hmem (by simp), zero_div]
      simp [h0]
  | succ m ih =>
    rw [pow_succ, ih, binomSeries_add _ _ z hz]
    congr 1
    push_cast
    ring

/-- Evaluation at `r = 1`: `binomSeries 1 z = 1 + z`. -/
lemma binomSeries_one (z : ℂ) : binomSeries 1 z = 1 + z := by
  unfold binomSeries
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, binomCoeff_zero, binomCoeff_one]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [binomCoeff_one_eq_zero n hn]
    simp

/-- The binomial series for `r = 1/q` is a `q`-th root of `1 + z` on `‖z‖ < 1`. -/
theorem binomSeries_inv_pow_eq (q : ℕ) (hq : 1 ≤ q) (z : ℂ) (hz : ‖z‖ < 1) :
    (binomSeries (1 / (q : ℝ)) z) ^ q = 1 + z := by
  rw [binomSeries_pow _ _ _ hz, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)),
    binomSeries_one]

/-- Explicit Runge-type Taylor remainder bound for `(1 + z)^(1/q)`. -/
theorem norm_binomSeries_sub_binomPoly_le (q N : ℕ) (hq : 2 ≤ q) (z : ℂ) (hz : ‖z‖ < 1) :
    ‖binomSeries (1 / (q : ℝ)) z - binomPoly q N z‖ ≤
      (1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ))) * (‖z‖ ^ (N + 1) / (1 - ‖z‖)) := by
  set f : ℕ → ℂ := fun n => (binomCoeff (1 / (q : ℝ)) n : ℂ) * z ^ n
  have hf_norm : Summable (fun n => ‖f n‖) := summable_norm_binomSeries (1 / (q : ℝ)) z hz
  have hf : Summable f := hf_norm.of_norm
  have hsub : binomSeries (1 / (q : ℝ)) z - binomPoly q N z = ∑' k : ℕ, f (k + (N + 1)) := by
    change ∑' n, f n - ∑ n ∈ Finset.range (N + 1), f n = ∑' k, f (k + (N + 1))
    rw [← hf.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
  rw [hsub]
  have hf_shift : Summable (fun k : ℕ => ‖f (k + (N + 1))‖) :=
    (summable_nat_add_iff (N + 1)).2 hf_norm
  have hgeom : Summable (fun k : ℕ => (1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ)) * ‖z‖ ^ (N
      + 1)) * ‖z‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  calc
    ‖∑' k : ℕ, f (k + (N + 1))‖
        ≤ ∑' k : ℕ, ‖f (k + (N + 1))‖ := norm_tsum_le_tsum_norm hf_shift
    _ ≤ ∑' k : ℕ, (1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ)) * ‖z‖ ^ (N + 1)) * ‖z‖ ^ k := by
        refine hf_shift.tsum_le_tsum (fun k => ?_) hgeom
        simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        have h1 : |binomCoeff (1 / (q : ℝ)) (k + (N + 1))| ≤
            1 / ((q : ℝ) * ((k + (N + 1) : ℕ) : ℝ)) :=
          abs_binomCoeff_inv_le q (k + (N + 1)) hq (by omega)
        have h2 : 1 / ((q : ℝ) * ((k + (N + 1) : ℕ) : ℝ)) ≤
            1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hkn : ((N + 1 : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_add_left (N + 1) k
          exact mul_le_mul_of_nonneg_left hkn hq_pos.le
        calc
          |binomCoeff (1 / (q : ℝ)) (k + (N + 1))| * ‖z‖ ^ (k + (N + 1))
              ≤ (1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ))) * ‖z‖ ^ (k + (N + 1)) := by
                gcongr
                exact h1.trans h2
          _ = (1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ)) * ‖z‖ ^ (N + 1)) * ‖z‖ ^ k := by
                rw [pow_add]
                ring
    _ = (1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ))) * (‖z‖ ^ (N + 1) / (1 - ‖z‖)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz]
        ring

/-- Non-vanishing of the Taylor remainder on `0 < ‖z‖ < 1/2`: the degree-`N` Taylor polynomial
never equals the exact `q`-th root `binomSeries (1/q) z`. -/
lemma binomSeries_ne_binomPoly (q N : ℕ) (hq : 2 ≤ q) (z : ℂ)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 2) :
    binomSeries (1 / (q : ℝ)) z ≠ binomPoly q N z := by
  intro heq
  have hz1 : ‖z‖ < 1 := by linarith
  let f : ℕ → ℂ := fun n => (binomCoeff (1 / (q : ℝ)) n : ℂ) * z ^ n
  have hs_norm : Summable (fun n => ‖f n‖) := summable_norm_binomSeries (1 / (q : ℝ)) z hz1
  have hs : Summable f := hs_norm.of_norm
  have hsplit : binomPoly q N z + ∑' k, f (k + (N + 1)) = binomSeries (1 / (q : ℝ)) z :=
    hs.sum_add_tsum_nat_add (N + 1)
  have hrem_zero : ∑' k, f (k + (N + 1)) = 0 := by
    have : binomPoly q N z + ∑' k, f (k + (N + 1)) = binomPoly q N z + 0 := by
      rw [hsplit, heq, add_zero]
    exact add_left_cancel this
  have hs_shift : Summable (fun k => f (k + (N + 1))) :=
    hs.comp_injective (add_left_injective (N + 1))
  have hzero_add : ∑' k, f (k + (N + 1)) = f (N + 1) + ∑' k, f (k + 1 + (N + 1)) := by
    simpa [zero_add] using hs_shift.tsum_eq_zero_add
  have hf_eq : f (N + 1) = - ∑' k, f (k + 1 + (N + 1)) := by
    rw [hzero_add] at hrem_zero
    exact eq_neg_of_add_eq_zero_left hrem_zero
  have hnorm_eq : ‖f (N + 1)‖ = ‖∑' k, f (k + 1 + (N + 1))‖ := by
    rw [hf_eq, norm_neg]
  have hmono : ∀ m, N + 1 ≤ m →
      |binomCoeff (1 / (q : ℝ)) m| ≤ |binomCoeff (1 / (q : ℝ)) (N + 1)| := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      exact (abs_binomCoeff_inv_antitone q m hq (by omega)).trans ih
  set c : ℝ := |binomCoeff (1 / (q : ℝ)) (N + 1)|
  have hc_pos : 0 < c := abs_pos.mpr (binomCoeff_inv_ne_zero q (N + 1) hq)
  have hfnorm : ‖f (N + 1)‖ = c * ‖z‖ ^ (N + 1) := by
    simp [f, c]
  have hs_tail_norm : Summable (fun k => ‖f (k + 1 + (N + 1))‖) :=
    hs_norm.comp_injective (fun a b h => by omega)
  have hs_geom : Summable (fun k : ℕ => ‖z‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg z) hz1
  have htail_le : ‖∑' k, f (k + 1 + (N + 1))‖ ≤ (c * ‖z‖ ^ (N + 2)) * (1 - ‖z‖)⁻¹ := by
    calc ‖∑' k, f (k + 1 + (N + 1))‖
        ≤ ∑' k, ‖f (k + 1 + (N + 1))‖ := norm_tsum_le_tsum_norm hs_tail_norm
      _ ≤ ∑' k, (c * ‖z‖ ^ (N + 2)) * ‖z‖ ^ k := by
          refine hs_tail_norm.tsum_le_tsum (fun k => ?_) (hs_geom.mul_left _)
          have hpow : ‖z‖ ^ (k + 1 + (N + 1)) = ‖z‖ ^ (N + 2) * ‖z‖ ^ k := by
            rw [← pow_add]
            congr 1
            omega
          simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hpow]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hmono (k + 1 + (N + 1)) (by omega)) (by positivity)
      _ = (c * ‖z‖ ^ (N + 2)) * ∑' k, ‖z‖ ^ k := tsum_mul_left
      _ = (c * ‖z‖ ^ (N + 2)) * (1 - ‖z‖)⁻¹ := by
          rw [tsum_geometric_of_lt_one (norm_nonneg z) hz1]
  have hdiv_lt : ‖z‖ * (1 - ‖z‖)⁻¹ < 1 := by
    have h1 : 0 < 1 - ‖z‖ := by linarith
    rw [← div_eq_mul_inv, div_lt_one h1]
    linarith
  have hmain_pos : 0 < c * ‖z‖ ^ (N + 1) := by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    positivity
  have hstrict : (c * ‖z‖ ^ (N + 2)) * (1 - ‖z‖)⁻¹ < c * ‖z‖ ^ (N + 1) := by
    have hrew : (c * ‖z‖ ^ (N + 2)) * (1 - ‖z‖)⁻¹ = (c * ‖z‖ ^ (N + 1)) * (‖z‖ * (1 - ‖z‖)⁻¹) := by
      rw [pow_succ]
      ring
    rw [hrew]
    exact mul_lt_of_lt_one_right hmain_pos hdiv_lt
  linarith [hnorm_eq, hfnorm, htail_le, hstrict]

/-! ## Section 3: Runge-Type Integrality Bound in Cyclotomic Fields -/

/-- Specialized Taylor remainder bound at `z = -ζ / x` for a root of unity `‖ζ‖ = 1`
and integer `|x| ≥ 2`. -/
lemma runge_taylor_bound_zeta (q N : ℕ) (hq : 2 ≤ q) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (x : ℤ) (hx : 2 ≤ |x|) :
    ‖binomSeries (1 / (q : ℝ)) (-ζ / (x : ℂ)) - binomPoly q N (-ζ / (x : ℂ))‖ ≤
      1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ) * (|(x : ℝ)| - 1) * |(x : ℝ)| ^ N) := by
  have hxR : (2 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hnorm : ‖-ζ / (x : ℂ)‖ = 1 / |(x : ℝ)| := by
    rw [norm_div, norm_neg, hζ, Complex.norm_intCast]
  have hz : ‖-ζ / (x : ℂ)‖ < 1 := by
    rw [hnorm, div_lt_one (by linarith)]
    linarith
  refine (norm_binomSeries_sub_binomPoly_le q N hq (-ζ / (x : ℂ)) hz).trans_eq ?_
  rw [hnorm, div_pow, one_pow]
  have ha : |(x : ℝ)| ≠ 0 := by linarith
  have ha1 : |(x : ℝ)| - 1 ≠ 0 := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Fundamental integrality criterion: an algebraic integer in a number field whose image under
every complex embedding has absolute value strictly less than `1` must be zero. -/
lemma eq_zero_of_all_embeddings_norm_lt_one (K : Type*) [Field K] [NumberField K]
    (α : 𝓞 K) (hα : ∀ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K α)‖ < 1) :
    α = 0 := by
  have hprod : (Algebra.norm ℤ α : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (algebraMap (𝓞 K) K α) := by
    rw [← Algebra.norm_eq_prod_embeddings ℚ (E := ℂ) (algebraMap (𝓞 K) K α),
      ← Algebra.coe_norm_int α]
    simp
  have hnorm_lt : ‖(Algebra.norm ℤ α : ℂ)‖ < 1 := by
    classical
    rw [hprod, norm_prod]
    let σ₀ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀)]
    have h1 : ‖σ₀ (algebraMap (𝓞 K) K α)‖ < 1 := hα σ₀.toRingHom
    have h2 : ∏ σ ∈ Finset.univ.erase σ₀, ‖σ (algebraMap (𝓞 K) K α)‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun σ _ => le_of_lt (hα σ.toRingHom))
    have h3 : 0 ≤ ∏ σ ∈ Finset.univ.erase σ₀, ‖σ (algebraMap (𝓞 K) K α)‖ :=
      Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    nlinarith [norm_nonneg (σ₀ (algebraMap (𝓞 K) K α))]
  rw [Complex.norm_intCast] at hnorm_lt
  have hnorm_zero : Algebra.norm ℤ α = 0 := by
    have h : |Algebra.norm ℤ α| < 1 := by exact_mod_cast hnorm_lt
    have ⟨h1, h2⟩ := abs_lt.mp h
    omega
  have hq : Algebra.norm ℚ (algebraMap (𝓞 K) K α) = 0 := by
    rw [← Algebra.coe_norm_int α, hnorm_zero, Int.cast_zero]
  have hval : algebraMap (𝓞 K) K α = 0 := Algebra.norm_eq_zero_iff.mp hq
  exact Subtype.ext hval

/-- Runge-type exactness criterion: if `D * (γ - P)` is an algebraic integer in `K` and
`‖φ(γ - P)‖ < 1 / |D|` for every complex embedding `φ : K →+* ℂ`, then `γ = P`. -/
theorem runge_exact_of_small_remainder (K : Type*) [Field K] [NumberField K]
    (γ P : K) (D : ℤ) (hD : D ≠ 0)
    (hint : ∃ α : 𝓞 K, algebraMap (𝓞 K) K α = (D : K) * (γ - P))
    (hsmall : ∀ φ : K →+* ℂ, ‖φ (γ - P)‖ < 1 / |(D : ℝ)|) :
    γ = P := by
  obtain ⟨α, hα⟩ := hint
  have hD_pos : (0 : ℝ) < |(D : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hD)
  have hα0 : α = 0 := by
    apply eq_zero_of_all_embeddings_norm_lt_one K α
    intro φ
    rw [hα, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
    calc
      |(D : ℝ)| * ‖φ (γ - P)‖ < |(D : ℝ)| * (1 / |(D : ℝ)|) :=
        mul_lt_mul_of_pos_left (hsmall φ) hD_pos
      _ = 1 := mul_one_div_cancel (ne_of_gt hD_pos)
  have hmul : (D : K) * (γ - P) = 0 := by
    rw [← hα, hα0, map_zero]
  have hDK : (D : K) ≠ 0 := Int.cast_ne_zero.mpr hD
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hDK)

/-- **Runge-type power series bound in cyclotomic fields**: if `γ, P ∈ CyclotomicField p ℚ`
realize `binomSeries (1/q) (-ζ/x)` and its degree-`N` Taylor polynomial `binomPoly q N (-ζ/x)`
at every complex embedding, and `D * (γ - P)` is an algebraic integer with `D ≠ 0` and `|x| ≥ 3`,
then `q * (N + 1) * (|x| - 1) * |x|^N ≤ |D|`. -/
@[nolint unusedArguments]
theorem runge_power_series_bound (p q N : ℕ) [Fact p.Prime] (hq : 2 ≤ q)
    (x D : ℤ) (hx : 3 ≤ |x|) (hD : D ≠ 0)
    (ζ γ P : CyclotomicField p ℚ)
    (hζ : ∀ φ : CyclotomicField p ℚ →+* ℂ, ‖φ ζ‖ = 1)
    (hγ : ∀ φ : CyclotomicField p ℚ →+* ℂ,
      φ γ = binomSeries (1 / (q : ℝ)) (-φ ζ / (x : ℂ)))
    (hP : ∀ φ : CyclotomicField p ℚ →+* ℂ,
      φ P = binomPoly q N (-φ ζ / (x : ℂ)))
    (hint : ∃ α : 𝓞 (CyclotomicField p ℚ),
      algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) α = (D : _) * (γ - P)) :
    (q : ℝ) * ((N + 1 : ℕ) : ℝ) * (|(x : ℝ)| - 1) * |(x : ℝ)| ^ N ≤ |(D : ℝ)| := by
  have hxR : (3 : ℝ) ≤ |(x : ℝ)| := by
    have h : ((3 : ℤ) : ℝ) ≤ ((|x| : ℤ) : ℝ) := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have hγP : γ ≠ P := by
    intro h
    obtain ⟨φ₀⟩ : Nonempty (CyclotomicField p ℚ →+* ℂ) := inferInstance
    have h1 : φ₀ γ = φ₀ P := congrArg φ₀ h
    rw [hγ φ₀, hP φ₀] at h1
    have hζ0 : φ₀ ζ ≠ 0 := by
      intro h0
      have := hζ φ₀
      rw [h0, norm_zero] at this
      norm_num at this
    have hx0 : (x : ℂ) ≠ 0 := by
      intro h0
      have : x = 0 := Int.cast_eq_zero.mp h0
      subst this
      simp at hx
    have hz0 : -φ₀ ζ / (x : ℂ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hζ0) hx0
    have hz : ‖-φ₀ ζ / (x : ℂ)‖ < 1 / 2 := by
      rw [norm_div, norm_neg, hζ φ₀, Complex.norm_intCast]
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact binomSeries_ne_binomPoly q N hq (-φ₀ ζ / (x : ℂ)) hz0 hz h1
  have hnot : ¬ ∀ φ : CyclotomicField p ℚ →+* ℂ, ‖φ (γ - P)‖ < 1 / |(D : ℝ)| :=
    fun hsmall => hγP (runge_exact_of_small_remainder (CyclotomicField p ℚ) γ P D hD hint hsmall)
  push Not at hnot
  obtain ⟨φ, hφ⟩ := hnot
  have hbound :
      ‖φ (γ - P)‖ ≤ 1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ) * (|(x : ℝ)| - 1) * |(x : ℝ)| ^ N) := by
    rw [map_sub, hγ φ, hP φ]
    exact runge_taylor_bound_zeta q N hq (φ ζ) (hζ φ) x (by omega)
  have hle : 1 / |(D : ℝ)| ≤ 1 / ((q : ℝ) * ((N + 1 : ℕ) : ℝ) * (|(x : ℝ)| - 1) * |(x : ℝ)| ^ N) :=
    hφ.trans hbound
  have hDpos : (0 : ℝ) < |(D : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hD)
  have hMpos : 0 < (q : ℝ) * ((N + 1 : ℕ) : ℝ) * (|(x : ℝ)| - 1) * |(x : ℝ)| ^ N := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hx1 : (0 : ℝ) < |(x : ℝ)| - 1 := by linarith
    have hxpow : (0 : ℝ) < |(x : ℝ)| ^ N := by positivity
    positivity
  exact (one_div_le_one_div hDpos hMpos).mp hle

/-! ## Section 4: Even Exponents and Mihăilescu's Theorem (Catalan's Conjecture) -/

/-- Equal exponents: `x^p - y^p = 1` has no solution in positive integers for `p ≥ 2`. -/
lemma catalan_same_exp (x y : ℤ) (p : ℕ) (hx : 0 < x) (hy : 0 < y) (hp : 2 ≤ p) :
    x ^ p - y ^ p ≠ 1 := by
  have hgt : y ^ p + 1 < (y + 1) ^ p := by
    induction p, hp using Nat.le_induction with
    | base => nlinarith
    | succ k hk ih =>
      have hyk : 0 < y ^ k := pow_pos hy k
      rw [pow_succ, pow_succ]
      nlinarith
  intro h
  have hxy : y + 1 ≤ x := by
    by_contra hlt
    push Not at hlt
    have : x ^ p ≤ y ^ p := pow_le_pow_left₀ hx.le (by omega) p
    omega
  have hpow : (y + 1) ^ p ≤ x ^ p := pow_le_pow_left₀ (by omega) hxy p
  omega

/-- The case `p = 2, q = 2`: `x^2 - y^2 = 1` implies `y = 0` and `x = ±1`. -/
lemma catalan_two_two (x y : ℤ) (h : x ^ 2 - y ^ 2 = 1) :
    y = 0 ∧ (x = 1 ∨ x = -1) := by
  have hfac : (x - y) * (x + y) = 1 := by
    nlinarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (by omega)⟩

/-- Parity in Lebesgue's equation: if `p ≥ 3` is odd and `x^p - y^2 = 1`, then `x` is odd
and `y` is even. -/
lemma lebesgue_x_odd_y_even (x y : ℤ) (p : ℕ) (_hp : Odd p) (hp3 : 3 ≤ p)
    (h : x ^ p - y ^ 2 = 1) : Odd x ∧ Even y := by
  have hy : Even y := by
    by_contra hy_not_even
    rw [Int.not_even_iff_odd] at hy_not_even
    rcases hy_not_even with ⟨k, rfl⟩
    have h1 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    have hx_even : Even x := by
      by_contra hx_not_even
      rw [Int.not_even_iff_odd] at hx_not_even
      rcases hx_not_even.pow (n := p) with ⟨m, hm⟩
      omega
    rcases hx_even with ⟨m, rfl⟩
    have h4 : (4 : ℤ) ∣ (m + m) ^ p := by
      have hpow : (m + m) ^ p = 2 ^ 2 * (2 ^ (p - 2) * m ^ p) := by
        rw [show m + m = 2 * m by ring, mul_pow, ← mul_assoc, ← pow_add,
          show 2 + (p - 2) = p by omega]
      exact ⟨2 ^ (p - 2) * m ^ p, by linarith⟩
    rcases h4 with ⟨t, ht⟩
    omega
  refine ⟨?_, hy⟩
  by_contra hx_not_odd
  rw [Int.not_odd_iff_even] at hx_not_odd
  rcases hx_not_odd.pow_of_ne_zero (n := p) (by omega) with ⟨m, hm⟩
  rcases hy with ⟨k, rfl⟩
  have h1 : (k + k) ^ 2 = 4 * k ^ 2 := by ring
  omega

/-- For even `y`, the Gaussian integers `y + i` and `y - i` are coprime. -/
lemma gaussianInt_coprime_add_sub_I (y : ℤ) (hy : Even y) :
    IsCoprime (⟨y, 1⟩ : GaussianInt) ⟨y, -1⟩ := by
  rcases hy with ⟨k, rfl⟩
  refine ⟨⟨k + k, 2 * k ^ 2 - 1⟩, ⟨0, -2 * k ^ 2⟩, ?_⟩
  ext <;> simp <;> ring

/-- Factorization in `GaussianInt`: if `p` is odd, `y` is even, and `x^p = y^2 + 1`, then
`y + i = (a + b i)^p` for some integers `a, b`. -/
lemma gaussianInt_exists_pow_eq_of_odd_pow (x y : ℤ) (p : ℕ) (hp : Odd p) (hy : Even y)
    (h : x ^ p = y ^ 2 + 1) :
    ∃ a b : ℤ, (⟨a, b⟩ : GaussianInt) ^ p = ⟨y, 1⟩ := by
  have hcop : IsCoprime (⟨y, 1⟩ : GaussianInt) ⟨y, -1⟩ :=
    gaussianInt_coprime_add_sub_I y hy
  have hmul : (⟨y, 1⟩ : GaussianInt) * ⟨y, -1⟩ = (x : GaussianInt) ^ p := by
    rw [← Int.cast_pow, h]
    ext <;> simp [sq]
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  have hgcd : IsUnit (gcd (⟨y, 1⟩ : GaussianInt) ⟨y, -1⟩) := by
    obtain ⟨r, s, hrs⟩ := hcop
    exact isUnit_of_dvd_one (hrs ▸ dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) r)
      (dvd_mul_of_dvd_right (gcd_dvd_right _ _) s))
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hgcd hmul
  have hu4 : (u : GaussianInt) ^ 4 = 1 := by
    have h1 := congr_arg Zsqrtd.norm u.mul_inv
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at h1
    have hnn1 : 0 ≤ Zsqrtd.norm (u : GaussianInt) := by
      simp only [Zsqrtd.norm]
      nlinarith [sq_nonneg (u : GaussianInt).re, sq_nonneg (u : GaussianInt).im]
    have hnu : Zsqrtd.norm (u : GaussianInt) = 1 :=
      Int.eq_one_of_mul_eq_one_right hnn1 h1
    simp only [Zsqrtd.norm] at hnu
    have hre_le : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re, sq_nonneg (u : GaussianInt).im]
    have him_le : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re, sq_nonneg (u : GaussianInt).im]
    have hu_eq : (u : GaussianInt) = ⟨(u : GaussianInt).re, (u : GaussianInt).im⟩ := rfl
    rcases hre_le with ⟨hre1, hre2⟩
    rcases him_le with ⟨him1, him2⟩
    interval_cases hre : (u : GaussianInt).re <;>
    interval_cases him : (u : GaussianInt).im <;>
    try omega
    all_goals
      rw [hu_eq]
      decide
  have hv : ∃ v : GaussianInt, v ^ p = u := by
    obtain ⟨k, rfl⟩ := hp
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨u, ?_⟩
      have hpow : 2 * (m + m) + 1 = 4 * m + 1 := by omega
      rw [hpow, pow_succ, pow_mul, hu4, one_pow, one_mul]
    · refine ⟨(u : GaussianInt) ^ 3, ?_⟩
      rw [← pow_mul]
      have hpow : 3 * (2 * (2 * m + 1) + 1) = 4 * (3 * m + 2) + 1 := by omega
      rw [hpow, pow_succ, pow_mul, hu4, one_pow, one_mul]
  obtain ⟨v, hv⟩ := hv
  refine ⟨(z * v).re, (z * v).im, ?_⟩
  rw [mul_pow, hv, hu]

/-- Imaginary part of `(a + b i)^p` for odd `p`. -/
lemma gaussianInt_pow_im_eq (a b : ℤ) (p : ℕ) (hp : Odd p) :
    ((⟨a, b⟩ : GaussianInt) ^ p).im =
      b * ∑ k ∈ Finset.range ((p + 1) / 2),
        (-1 : ℤ) ^ k * (p.choose (2 * k + 1) : ℤ) * a ^ (p - 1 - 2 * k) * b ^ (2 * k) := by
  obtain ⟨r, rfl⟩ := hp
  have hsplit : (⟨a, b⟩ : GaussianInt) = ⟨0, b⟩ + ⟨a, 0⟩ := by
    ext <;> simp
  have ha : ∀ n : ℕ, (⟨a, 0⟩ : GaussianInt) ^ n = ⟨a ^ n, 0⟩ := by
    intro n
    induction n with
    | zero => ext <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      ext <;> simp [pow_succ]
  have hb_even : ∀ k : ℕ, (⟨0, b⟩ : GaussianInt) ^ (2 * k) = ⟨(-1 : ℤ) ^ k * b ^ (2 * k), 0⟩ := by
    intro k
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pow_succ, pow_succ, ih]
      ext
      · simp [pow_succ]; ring
      · simp
  have hb_odd : ∀ k : ℕ,
      (⟨0, b⟩ : GaussianInt) ^ (2 * k + 1) = ⟨0, (-1 : ℤ) ^ k * b ^ (2 * k + 1)⟩ := by
    intro k
    rw [pow_succ, hb_even]
    ext
    · simp
    · simp [pow_succ, mul_assoc]
  have hnat : ∀ n : ℕ, (n : GaussianInt) = ⟨(n : ℤ), 0⟩ := by
    intro n
    induction n with
    | zero => ext <;> simp
    | succ n ih =>
      rw [Nat.cast_succ, ih]
      ext <;> simp
  have him_sum : ∀ (s : Finset ℕ) (f : ℕ → GaussianInt),
      (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => simp [hi, ih]
  have hpair : ∀ (n : ℕ) (f : ℕ → ℤ),
      ∑ m ∈ Finset.range (2 * n), f m = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, add_assoc]
  rw [hsplit, add_pow, him_sum]
  rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, hpair,
    show (2 * (r + 1)) / 2 = r + 1 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ha, ha, hb_even, hb_odd, hnat, hnat,
    show 2 * r + 1 - (2 * k + 1) = 2 * r + 1 - 1 - 2 * k by omega]
  simp [pow_succ]
  ring

/-- From `(a + b i)^p = y + i` with `p` odd and `x^p = y^2 + 1` (with `x` odd), we get
`b^2 = 1` and `a` even. -/
lemma lebesgue_b_sq_eq_one_and_a_even (x y a b : ℤ) (p : ℕ) (hp : Odd p) (hx : Odd x)
    (hxy : x ^ p = y ^ 2 + 1) (hab : (⟨a, b⟩ : GaussianInt) ^ p = ⟨y, 1⟩) :
    b ^ 2 = 1 ∧ Even a := by
  have him : ((⟨a, b⟩ : GaussianInt) ^ p).im = 1 := by rw [hab]
  rw [gaussianInt_pow_im_eq a b p hp] at him
  have hb_dvd : b ∣ 1 := ⟨_, him.symm⟩
  have hb2 : b ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hb_dvd) with rfl | rfl <;> norm_num
  have hnorm_pow : ∀ (z : GaussianInt) (n : ℕ),
      (z ^ n).re ^ 2 + (z ^ n).im ^ 2 = (z.re ^ 2 + z.im ^ 2) ^ n := by
    intro z n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ z n, pow_succ (z.re ^ 2 + z.im ^ 2) n, ← ih]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      ring
  have hnorm : (a ^ 2 + b ^ 2) ^ p = x ^ p := by
    have h1 := hnorm_pow ⟨a, b⟩ p
    rw [hab] at h1
    dsimp only at h1
    rw [one_pow, ← hxy] at h1
    exact h1.symm
  rw [hb2] at hnorm
  refine ⟨hb2, ?_⟩
  rcases Int.even_or_odd a with ha | ha
  · exact ha
  · exfalso
    have hodd : Odd (x ^ p) := hx.pow
    rw [← hnorm] at hodd
    have heven : Even (a ^ 2 + 1) := by
      rcases ha with ⟨k, rfl⟩
      exact ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩
    have hp0 : p ≠ 0 := by
      rcases hp with ⟨k, rfl⟩
      omega
    have heven_pow : Even ((a ^ 2 + 1) ^ p) := heven.pow_of_ne_zero hp0
    exact (Int.not_even_iff_odd.mpr hodd) heven_pow

/-- `2`-adic non-vanishing lemma for Lebesgue's theorem: for an odd prime `p` and a nonzero even
integer `a`, the alternating binomial sum `∑_{m=1}^{(p-1)/2} (-1)^m C(p, 2m) a^(2m)` is nonzero. -/
lemma lebesgue_binomial_sum_ne_zero (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    ∑ m ∈ Finset.Icc 1 ((p - 1) / 2),
      (-1 : ℤ) ^ m * (p.choose (2 * m) : ℤ) * a ^ (2 * m) ≠ 0 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have exists_pow_two_mul_odd : ∀ n : ℕ, n ≠ 0 → ∃ r u : ℕ, Odd u ∧ n = 2 ^ r * u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
      · have hk : k ≠ 0 := by omega
        obtain ⟨r, u, hu, hku⟩ := ih k (by omega) hk
        exact ⟨r + 1, u, hu, by rw [pow_succ', hku]; ring⟩
      · exact ⟨0, n, hodd, by simp⟩
  have hpow : ∀ n : ℕ, 2 ≤ n → n < 2 ^ (2 * n - 2) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn1 : n = 1
      · subst hn1; norm_num
      · have h1 := ih (by omega)
        have h2 : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
        rw [h2, pow_add]
        omega
  set N : ℕ := p.choose 2 * a.natAbs ^ 2
  have hN : N ≠ 0 := by
    have hc : 0 < p.choose 2 := Nat.choose_pos (by omega)
    have ha' : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
    positivity
  obtain ⟨e, w, hw, hN_eq⟩ := exists_pow_two_mul_odd N hN
  have hnotdvd : ¬ ((2 : ℤ) ^ (e + 1) ∣ (-1 : ℤ) ^ 1 * (p.choose (2 * 1) : ℤ) * a ^ (2 * 1)) := by
    intro hdvd
    have hdvd' : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ (-1 : ℤ) ^ 1 * (p.choose (2 * 1) : ℤ) * a ^ (2 * 1) := by
      simpa using hdvd
    rw [Int.natCast_dvd] at hdvd'
    have habs : ((-1 : ℤ) ^ 1 * (p.choose (2 * 1) : ℤ) * a ^ (2 * 1)).natAbs = N := by
      simp [N, Int.natAbs_mul, Int.natAbs_pow]
    rw [habs, hN_eq, pow_succ] at hdvd'
    have h2w : 2 ∣ w := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ e) hdvd'
    rcases hw with ⟨t, rfl⟩
    omega
  have hdvd_tail : ∀ m ∈ Finset.Icc 2 ((p - 1) / 2),
      (2 : ℤ) ^ (e + 1) ∣ (-1 : ℤ) ^ m * (p.choose (2 * m) : ℤ) * a ^ (2 * m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm2 : 2 ≤ m := hm.1
    have h2mp : 2 * m ≤ p := by omega
    suffices hnat : 2 ^ (e + 1) ∣ p.choose (2 * m) * a.natAbs ^ (2 * m) by
      have : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ (-1 : ℤ) ^ m * (p.choose (2 * m) : ℤ) * a ^ (2 * m) := by
        rw [Int.natCast_dvd]
        simpa [Int.natAbs_mul, Int.natAbs_pow] using hnat
      simpa using this
    obtain ⟨r, u, hu, hm_eq⟩ := exists_pow_two_mul_odd m (by omega)
    have hu1 : 1 ≤ u := by
      rcases hu with ⟨t, rfl⟩
      omega
    have hr_lt : r < 2 * m - 2 := by
      have h1 : 2 ^ r ≤ m := by
        calc 2 ^ r = 2 ^ r * 1 := (mul_one _).symm
          _ ≤ 2 ^ r * u := Nat.mul_le_mul_left _ hu1
          _ = m := hm_eq.symm
      have h2 : 2 ^ r < 2 ^ (2 * m - 2) := lt_of_le_of_lt h1 (hpow m hm2)
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have h2a : 2 ∣ a.natAbs := by
      rcases ha with ⟨k, rfl⟩
      refine ⟨k.natAbs, ?_⟩
      have : (k + k).natAbs = (2 * k).natAbs := by ring_nf
      rw [this, Int.natAbs_mul]
      rfl
    have hdvd_a : 2 ^ (r + 1) ∣ a.natAbs ^ (2 * m - 2) :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (pow_dvd_pow_of_dvd h2a (2 * m - 2))
    have hdvd_N : 2 ^ e ∣ N := ⟨w, hN_eq⟩
    have hdvd_prod : 2 ^ r * 2 ^ (e + 1) ∣
        N * ((p - 2).choose (2 * m - 2) * a.natAbs ^ (2 * m - 2)) := by
      have hmul : 2 ^ e * 2 ^ (r + 1) ∣ N * a.natAbs ^ (2 * m - 2) :=
        mul_dvd_mul hdvd_N hdvd_a
      have hpow_eq : 2 ^ r * 2 ^ (e + 1) = 2 ^ e * 2 ^ (r + 1) := by ring
      rw [hpow_eq]
      exact dvd_trans hmul ⟨(p - 2).choose (2 * m - 2), by ring⟩
    have hchoose : p.choose (2 * m) * (m * (2 * m - 1)) =
        p.choose 2 * (p - 2).choose (2 * m - 2) := by
      have h := Nat.choose_mul (n := p) (by omega : 2 ≤ 2 * m)
      have hc2 : (2 * m).choose 2 = m * (2 * m - 1) := by
        rw [Nat.choose_two_right]
        have : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      simpa [hc2] using h
    have ha_pow : a.natAbs ^ 2 * a.natAbs ^ (2 * m - 2) = a.natAbs ^ (2 * m) := by
      rw [← pow_add]
      congr 1
      omega
    have heq : N * ((p - 2).choose (2 * m - 2) * a.natAbs ^ (2 * m - 2)) =
        2 ^ r * ((u * (2 * m - 1)) * (p.choose (2 * m) * a.natAbs ^ (2 * m))) := by
      calc N * ((p - 2).choose (2 * m - 2) * a.natAbs ^ (2 * m - 2))
          = (p.choose 2 * (p - 2).choose (2 * m - 2)) * (a.natAbs ^ 2 * a.natAbs ^ (2 * m - 2))
              := by
            dsimp only [N]; ring
        _ = (p.choose (2 * m) * (m * (2 * m - 1))) * a.natAbs ^ (2 * m) := by
            rw [← hchoose, ha_pow]
        _ = 2 ^ r * ((u * (2 * m - 1)) * (p.choose (2 * m) * a.natAbs ^ (2 * m))) := by
            rw [hm_eq]; ring
    rw [heq] at hdvd_prod
    have hdvd_mul : 2 ^ (e + 1) ∣ (u * (2 * m - 1)) * (p.choose (2 * m) * a.natAbs ^ (2 * m)) :=
      Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ r) hdvd_prod
    have hodd_prod : Odd (u * (2 * m - 1)) := hu.mul ⟨m - 1, by omega⟩
    have hcop : Nat.Coprime (2 ^ (e + 1)) (u * (2 * m - 1)) :=
      (Nat.coprime_two_left.mpr hodd_prod).pow_left (e + 1)
    exact hcop.dvd_of_dvd_mul_left hdvd_mul
  intro hsum
  have hsplit : Finset.Icc 1 ((p - 1) / 2) = insert 1 (Finset.Icc 2 ((p - 1) / 2)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hsum
  have htail : (2 : ℤ) ^ (e + 1) ∣
      ∑ m ∈ Finset.Icc 2 ((p - 1) / 2), (-1 : ℤ) ^ m * (p.choose (2 * m) : ℤ) * a ^ (2 * m) :=
    Finset.dvd_sum hdvd_tail
  have h1 : (-1 : ℤ) ^ 1 * (p.choose (2 * 1) : ℤ) * a ^ (2 * 1) =
      -(∑ m ∈ Finset.Icc 2 ((p - 1) / 2), (-1 : ℤ) ^ m * (p.choose (2 * m) : ℤ) * a ^ (2 * m)) := by
    linarith
  exact hnotdvd (h1 ▸ dvd_neg.mpr htail)

/-- **Lebesgue's Theorem (1850)**: for any odd prime `p`, the equation `x^p - y^2 = 1` has no
integer solution with `y ≠ 0` (the only integer solution is `x = 1, y = 0`). -/
theorem lebesgue_catalan_q_eq_two (x y : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : x ^ p - y ^ 2 = 1) : y = 0 ∧ x = 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hxy : x ^ p = y ^ 2 + 1 := by linarith
  obtain ⟨hx_odd, hy_even⟩ := lebesgue_x_odd_y_even x y p hp_odd hp3 h
  obtain ⟨a, b, hab⟩ := gaussianInt_exists_pow_eq_of_odd_pow x y p hp_odd hy_even hxy
  obtain ⟨hb2, ha_even⟩ := lebesgue_b_sq_eq_one_and_a_even x y a b p hp_odd hx_odd hxy hab
  set r := (p - 1) / 2
  have hpr : p = 2 * r + 1 := by
    obtain ⟨k, hk⟩ := hp_odd
    omega
  have hp1 : (p + 1) / 2 = r + 1 := by omega
  set T : ℤ := ∑ m ∈ Finset.Icc 1 r, (-1 : ℤ) ^ m * (p.choose (2 * m) : ℤ) * a ^ (2 * m)
  have hbk : ∀ k : ℕ, b ^ (2 * k) = 1 := fun k => by
    rw [pow_mul, hb2, one_pow]
  have hsum : ∑ k ∈ Finset.range ((p + 1) / 2),
      (-1 : ℤ) ^ k * (p.choose (2 * k + 1) : ℤ) * a ^ (p - 1 - 2 * k) * b ^ (2 * k) =
      (-1 : ℤ) ^ r * (1 + T) := by
    rw [hp1]
    have hsimp : ∑ k ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ k * (p.choose (2 * k + 1) : ℤ) * a ^ (p - 1 - 2 * k) * b ^ (2 * k) =
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ k * (p.choose (2 * k + 1) : ℤ) * a ^ (p - 1 - 2 * k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hbk k, mul_one]
    rw [hsimp, ← Finset.sum_range_reflect]
    have hterm : ∑ m ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r + 1 - 1 - m) * (p.choose (2 * (r + 1 - 1 - m) + 1) : ℤ) *
          a ^ (p - 1 - 2 * (r + 1 - 1 - m)) =
        ∑ m ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ r * ((-1 : ℤ) ^ m * (p.choose (2 * m) : ℤ) * a ^ (2 * m)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hmr : m ≤ r := by omega
      have hidx : r + 1 - 1 - m = r - m := by omega
      have hexp : p - 1 - 2 * (r - m) = 2 * m := by omega
      have hch : p.choose (2 * (r - m) + 1) = p.choose (2 * m) := by
        have hsub : 2 * (r - m) + 1 = p - 2 * m := by omega
        rw [hsub, Nat.choose_symm (by omega)]
      have hsign : (-1 : ℤ) ^ (r - m) = (-1 : ℤ) ^ r * (-1 : ℤ) ^ m := by
        have h1 : (-1 : ℤ) ^ (r - m) * (-1 : ℤ) ^ m = (-1 : ℤ) ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hmr]
        calc (-1 : ℤ) ^ (r - m)
            = (-1 : ℤ) ^ (r - m) * ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
          _ = ((-1 : ℤ) ^ (r - m) * (-1 : ℤ) ^ m) * (-1 : ℤ) ^ m := by ring
          _ = (-1 : ℤ) ^ r * (-1 : ℤ) ^ m := by rw [h1]
      rw [hidx, hexp, hch, hsign]
      ring
    rw [hterm, ← Finset.mul_sum]
    have hset : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [T]
  have him : ((⟨a, b⟩ : GaussianInt) ^ p).im = 1 := by
    rw [hab]
  rw [gaussianInt_pow_im_eq a b p hp_odd, hsum] at him
  set s : ℤ := b * (-1 : ℤ) ^ r
  have hs_eq : s * (1 + T) = 1 := by
    dsimp [s]
    linarith
  have hs2 : s ^ 2 = 1 := by
    dsimp [s]
    rw [mul_pow, hb2, one_mul, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have h4T : (4 : ℤ) ∣ T := by
    obtain ⟨c, hc⟩ := ha_even
    refine Finset.dvd_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have ha2 : (4 : ℤ) ∣ a ^ 2 := ⟨c ^ 2, by rw [hc]; ring⟩
    have hm2 : 2 ≤ 2 * m := by omega
    have hpow : a ^ (2 * m) = a ^ 2 * a ^ (2 * m - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hm2]
    rw [hpow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ha2 _) _
  have hT0 : T = 0 := by
    rcases sq_eq_one_iff.mp hs2 with hs1 | hs1
    · rw [hs1] at hs_eq
      linarith
    · rw [hs1] at hs_eq
      have hT2 : T = -2 := by linarith
      rw [hT2] at h4T
      omega
  have ha0 : a = 0 := by
    by_contra hne
    exact lebesgue_binomial_sum_ne_zero p hp hp2 a ha_even hne hT0
  have hy0 : y = 0 := by
    have hnorm_pow : ∀ (z : GaussianInt) (n : ℕ), Zsqrtd.norm (z ^ n) = (Zsqrtd.norm z) ^ n := by
      intro z n
      induction n with
      | zero => simp [Zsqrtd.norm_def]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih]
        simp [Zsqrtd.norm_def]
        ring
    have hnorm : Zsqrtd.norm ((⟨a, b⟩ : GaussianInt) ^ p) = Zsqrtd.norm (⟨y, 1⟩ : GaussianInt) :=
      congrArg Zsqrtd.norm hab
    rw [hnorm_pow] at hnorm
    have hnorm1 : Zsqrtd.norm (⟨a, b⟩ : GaussianInt) = 1 := by
      simp only [Zsqrtd.norm_def, ha0]
      nlinarith [hb2]
    have hnorm2 : Zsqrtd.norm (⟨y, 1⟩ : GaussianInt) = y ^ 2 + 1 := by
      simp only [Zsqrtd.norm_def]
      ring
    rw [hnorm1, one_pow, hnorm2] at hnorm
    nlinarith
  have hx1 : x = 1 := by
    have hxp : x ^ p = 1 := by
      rw [hy0] at hxy
      linarith
    have hx_pos : 0 < x := by
      by_contra hle
      push Not at hle
      have h1 : 0 ≤ (-x) ^ p := pow_nonneg (by omega) p
      rw [hp_odd.neg_pow] at h1
      linarith
    have hx_le : x ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ p := pow_le_pow_right₀ (by norm_num) hp3
      have h2 : (2 : ℤ) ^ p ≤ x ^ p := pow_le_pow_left₀ (by norm_num) (by omega) p
      linarith
    omega
  exact ⟨hy0, hx1⟩

/-- In the case `p = 2, q = 3`, every positive integer solution of `x^2 - y^3 = 1` has odd `x`. -/
lemma catalan_two_three_odd_x (x y : ℤ) (hx : 0 < x) (h : x ^ 2 - y ^ 3 = 1) : Odd x := by
  by_contra hx_odd
  rw [Int.not_odd_iff_even] at hx_odd
  obtain ⟨k, hk⟩ := hx_odd
  have hcop : IsCoprime (x - 1) (x + 1) := ⟨-k - 1, k, by linarith⟩
  have hmul : (x - 1) * (x + 1) = y ^ 3 := by linarith
  obtain ⟨u₀, c₁, hc₁⟩ := exists_associated_pow_of_mul_eq_pow
    (hcop.isRelPrime (gcd_dvd_left _ _) (gcd_dvd_right _ _)) hmul
  obtain ⟨v₀, c₂, hc₂⟩ := exists_associated_pow_of_mul_eq_pow
    (hcop.symm.isRelPrime (gcd_dvd_left _ _) (gcd_dvd_right _ _))
    (by linarith : (x + 1) * (x - 1) = y ^ 3)
  have hu : ∃ u : ℤ, u ^ 3 = x - 1 := by
    rcases Int.units_eq_one_or c₁ with rfl | rfl
    · exact ⟨u₀, by simpa using hc₁⟩
    · exact ⟨-u₀, by calc (-u₀) ^ 3 = -(u₀ ^ 3) := by ring
        _ = x - 1 := by simpa using hc₁⟩
  have hv : ∃ v : ℤ, v ^ 3 = x + 1 := by
    rcases Int.units_eq_one_or c₂ with rfl | rfl
    · exact ⟨v₀, by simpa using hc₂⟩
    · exact ⟨-v₀, by calc (-v₀) ^ 3 = -(v₀ ^ 3) := by ring
        _ = x + 1 := by simpa using hc₂⟩
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  have hu1 : 1 ≤ u := by
    by_contra hlt
    push Not at hlt
    have : u ^ 3 ≤ 0 := by nlinarith [sq_nonneg u]
    omega
  have huv : u < v := by
    by_contra hle
    push Not at hle
    have : v ^ 3 ≤ u ^ 3 := by nlinarith [sq_nonneg (2 * v + u), sq_nonneg u]
    omega
  have h1 : u + 1 ≤ v := by omega
  have h2 : (u + 1) ^ 2 ≤ v ^ 2 := by nlinarith
  have h3 : (u + 1) ^ 3 ≤ v ^ 3 := by nlinarith
  nlinarith

/-- **Reduction of Mihăilescu's Theorem**: every positive integer solution `x^p - y^q = 1`
with prime exponents `p, q` either has `p = 2` with `q` an odd prime, or has distinct odd primes
`p, q`. (The cases `p = q`, `p = q = 2`, and `q = 2` with `p` odd prime are unconditionally
eliminated.) -/
theorem mihailescu_theorem_reduction (x y : ℤ) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hx : 0 < x) (hy : 0 < y) (h : x ^ p - y ^ q = 1) :
    (p = 2 ∧ q ≠ 2) ∨ (p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q) := by
  have hpq : p ≠ q := by
    rintro rfl
    exact catalan_same_exp x y p hx hy hp.two_le h
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hy0 := (lebesgue_catalan_q_eq_two x y p hp hpq h).1
    omega
  by_cases hp2 : p = 2
  · exact Or.inl ⟨hp2, hq2⟩
  · exact Or.inr ⟨hp2, hq2, hpq⟩

/-- **Mihăilescu's Theorem (Catalan's Conjecture)** assembled from the unconditional even/equal
eliminations, Ko Chao's case (`p = 2`, `q` odd prime), and the Runge-type cyclotomic bound for
distinct odd primes: `(x, y, p, q) = (3, 2, 2, 3)` is the unique prime-exponent solution in
positive integers. -/
theorem mihailescu_theorem (x y : ℤ) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hx : 0 < x) (hy : 0 < y) (h : x ^ p - y ^ q = 1)
    (hKoChao : p = 2 → q ≠ 2 → x = 3 ∧ y = 2 ∧ q = 3)
    (hRunge : p ≠ 2 → q ≠ 2 → p ≠ q →
      ∃ (_hpF : Fact p.Prime) (γ P : CyclotomicField p ℚ) (D : ℤ),
        D ≠ 0 ∧ γ ≠ P ∧
        (∃ α : 𝓞 (CyclotomicField p ℚ),
          algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) α = (D : _) * (γ - P)) ∧
        (∀ φ : CyclotomicField p ℚ →+* ℂ, ‖φ (γ - P)‖ < 1 / |(D : ℝ)|)) :
    x = 3 ∧ y = 2 ∧ p = 2 ∧ q = 3 := by
  rcases mihailescu_theorem_reduction x y p q hp hq hx hy h with ⟨hp2, hq2⟩ | ⟨hp2, hq2, hpq⟩
  · obtain ⟨hx3, hy2, hq3⟩ := hKoChao hp2 hq2
    exact ⟨hx3, hy2, hp2, hq3⟩
  · obtain ⟨hpF, γ, P, D, hD, hne, hint, hsmall⟩ := hRunge hp2 hq2 hpq
    have : Fact p.Prime := hpF
    exact absurd (runge_exact_of_small_remainder (CyclotomicField p ℚ) γ P D hD hint hsmall) hne

end PaperLib.NumberTheory.Cyclotomic.Catalan.RealCyclotomicBound
