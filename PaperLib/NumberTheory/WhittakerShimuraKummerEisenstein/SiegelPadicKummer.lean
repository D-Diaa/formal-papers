module

public import PaperLib.NumberTheory.Padics.TeichmullerQBracket
public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.DirichletBernoulliMeasure
public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.SiegelPolynomialsIntegrality

import Mathlib.Data.Nat.Factorization.Basic

/-!
# p-Adic Siegel Eisenstein Measures and Kummer Congruences

This module constructs the bounded $p$-adic Siegel Eisenstein Fourier-coefficient measures
`siegelEisensteinMeasure` and $n$-fold constant-term measures `unitaryEisensteinConstMeasure` in
`D(ℤ_[p]ˣ, ℤ_[p])`, establishes their exact evaluation on continuous characters and power
characters along with uniform mod-`p^m` Kummer congruences, and verifies the concrete rank-1
Hurwitz--Hecke and rank-2 over $\mathbb{Q}(i)$ witnesses at `p = 5`.

## Main declarations

* `SiegelEisenstein.dirichletCharNatHom`: canonical monoid homomorphism `ℕ →* R` induced by a
  Dirichlet character `χ : DirichletCharacter R N`.
* `SiegelEisenstein.siegelLocalMeasureFactor`, `SiegelEisenstein.siegelEisensteinMeasure`,
  `SiegelEisenstein.siegelEisensteinPStabCoeff`: bounded `ℤ_[p]`-valued $p$-adic measure
  interpolating the $p$-stabilized Siegel Eisenstein Fourier coefficients `a^{(p)}(B, k, ψ₀ · χ)`
  for all `k ≥ n`.
* `SiegelEisenstein.siegelEisensteinMeasure_apply_char_mul_unitsPowCharacter`,
  `SiegelEisenstein.siegelEisensteinMeasure_kummer_congruence`,
  `SiegelEisenstein.siegelEisensteinMeasure_fin_one_eq_divisorCoeff`: exact evaluation, uniform
  mod-`p^m` Kummer congruence, and rank-1 $p$-depleted divisor-sum specialization
  `σ_{k - 1, ψ₀ · χ}^{(p)}(m)`.
* `SiegelEisenstein.unitaryEisensteinConstFactorMeasure`,
  `SiegelEisenstein.unitaryEisensteinConstMeasure`,
  `SiegelEisenstein.unitaryEisensteinConstMeasure_apply_unitsPowCharacter`,
  `SiegelEisenstein.unitaryEisensteinConstMeasure_kummer`,
  `SiegelEisenstein.unitaryEisensteinConst_n2_kummer`: $n$-fold constant-term measure
  interpolating `C_{n, k}^{(p)}(χ)` and its mod-`p^m` Kummer congruence.
* `SiegelEisenstein.hurwitzHecke_n1_series_witness`,
  `SiegelEisenstein.unitaryQ_i_n2_split_witness`: concrete $n = 1$ Hurwitz--Hecke witness and
  $n = 2$ over $\mathbb{Q}(i)$ witness at `p = 5`, covering `β = I₂`, `β = diag(1, 5)`, and
  `β = diag(1, 3)`.

## Source correspondence

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS 93, AMS, 1997;
  N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297.
-/

public noncomputable section

open Complex MeasureTheory Matrix Polynomial PowerSeries Set Topology
open TauCeti ContinuousMonoidHom PadicInt
open scoped AbstractMeasure ComplexOrder

namespace SiegelEisenstein

/-! ### 1. Bounded $p$-Adic Siegel Eisenstein Measures and Uniform Kummer Congruences -/

section PadicSiegelMeasures

/-- Monoid homomorphism `ℕ →* R` induced by a Dirichlet character `χ : DirichletCharacter R N`. -/
def dirichletCharNatHom {R : Type*} [CommRing R] {N : ℕ} (χ : DirichletCharacter R N) :
    ℕ →* R where
  toFun n := χ (n : ZMod N)
  map_one' := by simp
  map_mul' a b := by push_cast; exact map_mul χ _ _

/-- Evaluation lemma for `SiegelEisenstein.dirichletCharNatHom`. -/
@[simp, grind =]
theorem dirichletCharNatHom_apply {R : Type*} [CommRing R] {N : ℕ}
    (χ : DirichletCharacter R N) (n : ℕ) :
    dirichletCharNatHom χ n = χ (n : ZMod N) :=
  (rfl)

/-- Local convolution measure factor at a prime `q ∣ detPrimeToP p B` in `D(ℤ_[p]ˣ, ℤ_[p])`:
$$
\mu_{B, \psi_0, q}^{(p)}
:= \sum_{D \in \mathrm{HNF}_q(B)}
  \psi_0(q^{v_q(\det B) - v_q(\det D)})\,u_{q, D}^{-n}\,\delta_{u_{q, D}},
\qquad
u_{q, D} = q^{v_q(\det B) - v_q(\det D)} \in \mathbb{Z}_p^\times.
$$ -/
def siegelLocalMeasureFactor (p n : ℕ) [Fact p.Prime] (B : Matrix (Fin n) (Fin n) ℤ)
    (ψ₀ : ℕ →* ℤ_[p]) (q : ℕ) (hqp : ¬ p ∣ q) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  ∑ D ∈ hnfPrimeDivisors q B,
    let expDiff := B.det.natAbs.factorization q - D.det.natAbs.factorization q
    let u : ℤ_[p]ˣ := PadicInt.natUnitOfNotDvd p q hqp ^ expDiff
    (ψ₀ (q ^ expDiff) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ n) • AbstractMeasure.dirac ℤ_[p] u

/-- Definitional unfolding of `SiegelEisenstein.siegelLocalMeasureFactor`. -/
theorem siegelLocalMeasureFactor_def (p n : ℕ) [Fact p.Prime] (B : Matrix (Fin n) (Fin n) ℤ)
    (ψ₀ : ℕ →* ℤ_[p]) (q : ℕ) (hqp : ¬ p ∣ q) :
    siegelLocalMeasureFactor p n B ψ₀ q hqp =
      ∑ D ∈ hnfPrimeDivisors q B,
        let expDiff := B.det.natAbs.factorization q - D.det.natAbs.factorization q
        let u : ℤ_[p]ˣ := PadicInt.natUnitOfNotDvd p q hqp ^ expDiff
        (ψ₀ (q ^ expDiff) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ n) • AbstractMeasure.dirac ℤ_[p] u :=
  (rfl)

/-- Bounded $p$-adic Siegel Eisenstein Fourier-coefficient measure
`μ_{B, ψ₀}^{(p)} ∈ D(ℤ_[p]ˣ, ℤ_[p])`, obtained as the convolution product over all primes
`q ∣ detPrimeToP p B` of `siegelLocalMeasureFactor`. -/
def siegelEisensteinMeasure (p n : ℕ) [Fact p.Prime] (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : B.det ≠ 0) (ψ₀ : ℕ →* ℤ_[p]) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  ∏ q ∈ (detPrimeToP p B).primeFactors.attach,
    siegelLocalMeasureFactor p n B ψ₀ q.1 (fun hpq ↦
      (detPrimeToP_pos_and_not_dvd Fact.out hB).2 (hpq.trans (Nat.mem_primeFactors.mp q.2).2.1))

/-- Definitional unfolding of `SiegelEisenstein.siegelEisensteinMeasure`. -/
theorem siegelEisensteinMeasure_def (p n : ℕ) [Fact p.Prime] (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : B.det ≠ 0) (ψ₀ : ℕ →* ℤ_[p]) :
    siegelEisensteinMeasure p n B hB ψ₀ =
      ∏ q ∈ (detPrimeToP p B).primeFactors.attach,
        siegelLocalMeasureFactor p n B ψ₀ q.1 (fun hpq ↦
          (detPrimeToP_pos_and_not_dvd Fact.out hB).2
            (hpq.trans (Nat.mem_primeFactors.mp q.2).2.1)) :=
  (rfl)

/-- $p$-stabilized Fourier coefficient `a^{(p)}(B, k, ψ₀ · χ)` in `ℤ_[p]` for a fixed
multiplicative character `ψ₀ : ℕ →* ℤ_[p]`, continuous $p$-adic character `χ : ℤ_[p]ˣ →ₜ* ℤ_[p]`,
and weight `k ≥ n`. -/
def siegelEisensteinPStabCoeff (p n : ℕ) [Fact p.Prime] (B : Matrix (Fin n) (Fin n) ℤ)
    (ψ₀ : ℕ →* ℤ_[p]) (χ : ℤ_[p]ˣ →ₜ* ℤ_[p]) (k : ℕ) : ℤ_[p] :=
  ∏ q ∈ (detPrimeToP p B).primeFactors,
    if hqp : ¬ p ∣ q then
      ∑ D ∈ hnfPrimeDivisors q B,
        let expDiff := B.det.natAbs.factorization q - D.det.natAbs.factorization q
        ψ₀ (q ^ expDiff) * χ (PadicInt.natUnitOfNotDvd p q hqp ^ expDiff) *
          (q : ℤ_[p]) ^ (expDiff * (k - n))
    else 0

/-- Definitional unfolding of `SiegelEisenstein.siegelEisensteinPStabCoeff`. -/
theorem siegelEisensteinPStabCoeff_def (p n : ℕ) [Fact p.Prime] (B : Matrix (Fin n) (Fin n) ℤ)
    (ψ₀ : ℕ →* ℤ_[p]) (χ : ℤ_[p]ˣ →ₜ* ℤ_[p]) (k : ℕ) :
    siegelEisensteinPStabCoeff p n B ψ₀ χ k =
      ∏ q ∈ (detPrimeToP p B).primeFactors,
        if hqp : ¬ p ∣ q then
          ∑ D ∈ hnfPrimeDivisors q B,
            let expDiff := B.det.natAbs.factorization q - D.det.natAbs.factorization q
            ψ₀ (q ^ expDiff) * χ (PadicInt.natUnitOfNotDvd p q hqp ^ expDiff) *
              (q : ℤ_[p]) ^ (expDiff * (k - n))
        else 0 :=
  (rfl)

variable {p : ℕ} [Fact p.Prime]

private lemma not_dvd_primeFactors_detPrimeToP {p n : ℕ} (hp : p.Prime)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {q : ℕ}
    (hq : q ∈ (detPrimeToP p B).primeFactors) : ¬ p ∣ q := by
  have hq_dvd : q ∣ detPrimeToP p B := (Nat.mem_primeFactors.mp hq).2.1
  intro hpq
  exact (detPrimeToP_pos_and_not_dvd hp hB).2 (hpq.trans hq_dvd)

private lemma eval_continuousMonoidHom_mul_unitsPowCharacter
    (χ : ℤ_[p]ˣ →ₜ* ℤ_[p]) (u : ℤ_[p]ˣ) {n k : ℕ} (hk : n ≤ k) :
    ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ n *
        ((χ : C(ℤ_[p]ˣ, ℤ_[p])) * (PadicInt.unitsPowCharacter p k : C(ℤ_[p]ˣ, ℤ_[p]))) u =
      χ u * (u : ℤ_[p]) ^ (k - n) := by
  simp only [ContinuousMap.mul_apply, ContinuousMap.coe_ofClass, PadicInt.unitsPowCharacter_apply]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, pow_add]
  have hu : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc
    ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ n * (χ u * ((u : ℤ_[p]) ^ n * (u : ℤ_[p]) ^ r))
        = χ u * ((((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p])) ^ n * (u : ℤ_[p]) ^ r) := by
      rw [mul_pow]; ring
    _ = χ u * (u : ℤ_[p]) ^ r := by rw [hu, one_pow, one_mul]

/-- Exact interpolation theorem: for every `k ≥ n` and every continuous character
`χ : ℤ_[p]ˣ →ₜ* ℤ_[p]`, integrating `χ · x^k` against `siegelEisensteinMeasure p n B hB ψ₀`
recovers the $p$-stabilized Fourier coefficient `siegelEisensteinPStabCoeff p n B ψ₀ χ k`. -/
theorem siegelEisensteinMeasure_apply_char_mul_unitsPowCharacter {n k : ℕ} (hk : n ≤ k)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (ψ₀ : ℕ →* ℤ_[p]) (χ : ℤ_[p]ˣ →ₜ* ℤ_[p]) :
    siegelEisensteinMeasure p n B hB ψ₀
        ((χ : C(ℤ_[p]ˣ, ℤ_[p])) * (PadicInt.unitsPowCharacter p k : C(ℤ_[p]ˣ, ℤ_[p]))) =
      siegelEisensteinPStabCoeff p n B ψ₀ χ k := by
  let κ : ℤ_[p]ˣ →ₜ* ℤ_[p] := χ * PadicInt.unitsPowCharacter p k
  have hκ : (κ : C(ℤ_[p]ˣ, ℤ_[p])) =
      (χ : C(ℤ_[p]ˣ, ℤ_[p])) * (PadicInt.unitsPowCharacter p k : C(ℤ_[p]ˣ, ℤ_[p])) := by
    ext x
    simp [κ, ContinuousMonoidHom.mul_apply]
  rw [← hκ, ← ContinuousMonoidHom.characterIntegralAlgHom_apply, siegelEisensteinMeasure_def,
    map_prod, siegelEisensteinPStabCoeff_def, ← Finset.prod_attach (detPrimeToP p B).primeFactors]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hqp : ¬ p ∣ q.1 := not_dvd_primeFactors_detPrimeToP Fact.out hB q.2
  rw [dite_eq_left hqp, ContinuousMonoidHom.characterIntegralAlgHom_apply, hκ,
    siegelLocalMeasureFactor_def, ← AbstractMeasure.coe_toCLMEquiv, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, AbstractMeasure.coe_toCLMEquiv,
    AbstractMeasure.dirac_apply]
  set expDiff := B.det.natAbs.factorization q.1 - D.det.natAbs.factorization q.1
  set u : ℤ_[p]ˣ := PadicInt.natUnitOfNotDvd p q.1 hqp ^ expDiff
  have hval := eval_continuousMonoidHom_mul_unitsPowCharacter χ u hk
  have hu_val : (u : ℤ_[p]) ^ (k - n) = (q.1 : ℤ_[p]) ^ (expDiff * (k - n)) := by
    simp only [u, Units.val_pow_eq_pow_val, PadicInt.val_natUnitOfNotDvd, ← pow_mul]
  rw [mul_assoc, hval, hu_val, ← mul_assoc]

/-- Specialization to `χ = 1`: integrating `PadicInt.unitsPowCharacter p k` (`k ≥ n`) recovers
`siegelEisensteinPStabCoeff p n B ψ₀ 1 k`. -/
@[simp, grind =]
theorem siegelEisensteinMeasure_apply_unitsPowCharacter {n k : ℕ} (hk : n ≤ k)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (ψ₀ : ℕ →* ℤ_[p]) :
    siegelEisensteinMeasure p n B hB ψ₀ (PadicInt.unitsPowCharacter p k) =
      siegelEisensteinPStabCoeff p n B ψ₀ 1 k := by
  have h := siegelEisensteinMeasure_apply_char_mul_unitsPowCharacter hk B hB ψ₀ 1
  rw [show ((1 : ℤ_[p]ˣ →ₜ* ℤ_[p]) : C(ℤ_[p]ˣ, ℤ_[p])) = 1 by ext; simp, one_mul] at h
  exact h

/-- Uniform `p`-adic Kummer congruence for `siegelEisensteinPStabCoeff` with varying character and
weight: whenever `χ(x) x^k ≡ χ'(x) x^{k'} (mod p^m)` uniformly on `ℤ_[p]ˣ`, we have
`(p : ℤ_[p]) ^ m ∣ a^{(p)}(B, k, ψ₀ · χ) - a^{(p)}(B, k', ψ₀ · χ')` for all `k, k' ≥ n`. -/
theorem siegelEisensteinMeasure_kummer_congruence {n m k k' : ℕ} (hk : n ≤ k) (hk' : n ≤ k')
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (ψ₀ : ℕ →* ℤ_[p])
    (χ χ' : ℤ_[p]ˣ →ₜ* ℤ_[p])
    (hmod : ∀ x : ℤ_[p]ˣ, (p : ℤ_[p]) ^ m ∣ χ x * (x : ℤ_[p]) ^ k - χ' x * (x : ℤ_[p]) ^ k') :
    (p : ℤ_[p]) ^ m ∣
      siegelEisensteinPStabCoeff p n B ψ₀ χ k -
        siegelEisensteinPStabCoeff p n B ψ₀ χ' k' := by
  rw [← siegelEisensteinMeasure_apply_char_mul_unitsPowCharacter hk B hB ψ₀ χ,
    ← siegelEisensteinMeasure_apply_char_mul_unitsPowCharacter hk' B hB ψ₀ χ']
  exact padicMeasure_char_kummer_congruence (siegelEisensteinMeasure p n B hB ψ₀)
    (χ : C(ℤ_[p]ˣ, ℤ_[p])) (χ' : C(ℤ_[p]ˣ, ℤ_[p])) hmod

/-- Totient-modulus Kummer congruence for `siegelEisensteinPStabCoeff` at fixed `ψ₀`:
if `k ≡ k' [MOD (p ^ m).totient]` and `n ≤ k, k'`, then
`(p : ℤ_[p]) ^ m ∣ a^{(p)}(B, k, ψ₀) - a^{(p)}(B, k', ψ₀)`. -/
theorem siegelEisensteinMeasure_kummer_mod {n m k k' : ℕ} (hk : n ≤ k) (hk' : n ≤ k')
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (ψ₀ : ℕ →* ℤ_[p])
    (hmod : k ≡ k' [MOD (p ^ m).totient]) :
    (p : ℤ_[p]) ^ m ∣
      siegelEisensteinPStabCoeff p n B ψ₀ 1 k - siegelEisensteinPStabCoeff p n B ψ₀ 1 k' := by
  rw [← siegelEisensteinMeasure_apply_unitsPowCharacter hk B hB ψ₀,
    ← siegelEisensteinMeasure_apply_unitsPowCharacter hk' B hB ψ₀]
  exact padicMeasure_kummer_congruence (siegelEisensteinMeasure p n B hB ψ₀) hmod

private lemma sum_divisors_coprime_mul {R : Type*} [CommSemiring R] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) (f : ℕ → R)
    (hfmul : ∀ x y, x.Coprime y → f (x * y) = f x * f y) :
    ∑ d ∈ (a * b).divisors, f d = (∑ x ∈ a.divisors, f x) * ∑ y ∈ b.divisors, f y := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun (xy : ℕ × ℕ) _ ↦ xy.1 * xy.2)
    (fun d _ ↦ (d.gcd a, d.gcd b)) ?_ ?_ ?_ ?_ ?_
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rw [Nat.mem_divisors] at hx hy ⊢
    exact ⟨Nat.mul_dvd_mul hx.1 hy.1, mul_ne_zero ha.ne' hb.ne'⟩
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rw [Nat.mem_divisors] at hx hy
    have hxa : xy.1.Coprime b := hcop.coprime_dvd_left hx.1
    have hyb : xy.2.Coprime a := hcop.symm.coprime_dvd_left hy.1
    apply Prod.ext
    · change (xy.1 * xy.2).gcd a = xy.1
      rw [hyb.gcd_mul_right_cancel xy.1, Nat.gcd_eq_left hx.1]
    · change (xy.1 * xy.2).gcd b = xy.2
      rw [mul_comm, hxa.gcd_mul_right_cancel xy.2, Nat.gcd_eq_left hy.1]
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hdiv : d ∣ a * b := hd.1
    rw [← hcop.gcd_mul d]
    exact Nat.gcd_eq_left hdiv
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rw [Nat.mem_divisors] at hx hy
    exact (hfmul xy.1 xy.2 (hcop.coprime_dvd_left hx.1 |>.coprime_dvd_right hy.1)).symm

private lemma prod_primeFactors_sum_pow_eq_sum_divisors {R : Type*} [CommSemiring R] :
    ∀ (m : ℕ) (_hm : 0 < m) (f : ℕ → R) (_hf1 : f 1 = 1)
      (_hfmul : ∀ x y, x.Coprime y → f (x * y) = f x * f y),
      (∏ q ∈ m.primeFactors, ∑ j ∈ Finset.range (m.factorization q + 1), f (q ^ j)) =
        ∑ d ∈ m.divisors, f d := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm f hf1 hfmul
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm_gt
    · simp [hf1]
    · obtain ⟨q, hq_mem⟩ := Nat.nonempty_primeFactors.mpr hm_gt
      have hq : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
      set e := m.factorization q
      have he_pos : 0 < e := hq.factorization_pos_of_dvd hm.ne' (Nat.mem_primeFactors.mp hq_mem).2.1
      set r := m / q ^ m.factorization q
      have hr_pos : 0 < r := Nat.ordCompl_pos q hm.ne'
      have hmr : q ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
      have hcop : (q ^ e).Coprime r :=
        (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq hm.ne')).pow_left e
      have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
      have hr_lt : r < m := by
        have h1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt he_pos.ne'
        calc r = 1 * r := (one_mul r).symm
          _ < q ^ e * r := Nat.mul_lt_mul_of_pos_right h1 hr_pos
          _ = m := hmr
      have hfac_m : m.primeFactors = insert q r.primeFactors := by
        rw [← hmr, Nat.primeFactors_mul hqe_pos.ne' hr_pos.ne',
          Nat.primeFactors_prime_pow he_pos.ne' hq, Finset.singleton_union]
      have hq_not_mem : q ∉ r.primeFactors := fun hmem ↦
        Nat.not_dvd_ordCompl hq hm.ne' (Nat.mem_primeFactors.mp hmem).2.1
      have hsum_qe : (∑ j ∈ Finset.range (e + 1), f (q ^ j)) = ∑ d ∈ (q ^ e).divisors, f d := by
        rw [Nat.divisors_prime_pow hq e, Finset.sum_map]
        rfl
      have hprod_rest :
          (∏ q' ∈ r.primeFactors, ∑ j ∈ Finset.range (m.factorization q' + 1), f (q' ^ j)) =
            ∑ d ∈ r.divisors, f d := by
        have heq : ∏ q' ∈ r.primeFactors,
              ∑ j ∈ Finset.range (m.factorization q' + 1), f (q' ^ j) =
            ∏ q' ∈ r.primeFactors,
              ∑ j ∈ Finset.range (r.factorization q' + 1), f (q' ^ j) := by
          refine Finset.prod_congr rfl fun q' hq' ↦ ?_
          have hq'_prime : q'.Prime := (Nat.mem_primeFactors.mp hq').1
          have hne : q' ≠ q := fun he ↦ hq_not_mem (he ▸ hq')
          have hnot : ¬ q' ∣ q := fun hdiv ↦
            hne ((Nat.dvd_prime hq).mp hdiv |>.resolve_left hq'_prime.ne_one)
          have hmf : m.factorization q' = r.factorization q' := by
            rw [← hmr, Nat.factorization_mul hqe_pos.ne' hr_pos.ne', Finsupp.coe_add, Pi.add_apply,
              Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd hnot, mul_zero, zero_add]
          rw [hmf]
        rw [heq]
        exact ih r hr_lt hr_pos f hf1 hfmul
      rw [hfac_m, Finset.prod_insert hq_not_mem, hsum_qe, hprod_rest,
        ← sum_divisors_coprime_mul hqe_pos hr_pos hcop f hfmul, hmr]

/-- Rank-1 `n = 1` specialization: `siegelEisensteinMeasure p 1 (diag m) hB ψ₀` evaluated at
`χ * unitsPowCharacter p k` (`1 ≤ k`) equals the exact $p$-depleted divisor sum
`∑_{d ∣ m, p ∤ d} ψ₀(d) χ(d) d^{k - 1}`. -/
theorem siegelEisensteinMeasure_fin_one_eq_divisorCoeff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ψ₀ : ℕ →* ℤ_[p]) (χ : ℤ_[p]ˣ →ₜ* ℤ_[p]) :
    let B : Matrix (Fin 1) (Fin 1) ℤ := Matrix.diagonal (fun _ ↦ (m : ℤ))
    have hB : B.det ≠ 0 := by simp [B]; omega
    siegelEisensteinMeasure p 1 B hB ψ₀
        ((χ : C(ℤ_[p]ˣ, ℤ_[p])) * (PadicInt.unitsPowCharacter p k : C(ℤ_[p]ˣ, ℤ_[p]))) =
      ∑ d ∈ m.divisors.filter (fun d ↦ ¬ p ∣ d),
        if hd : ¬ p ∣ d then ψ₀ d * χ (PadicInt.natUnitOfNotDvd p d hd) * (d : ℤ_[p]) ^ (k - 1)
        else 0 := by
  intro B hB
  rw [siegelEisensteinMeasure_apply_char_mul_unitsPowCharacter hk B hB ψ₀ χ,
    siegelEisensteinPStabCoeff_def]
  have hp : p.Prime := Fact.out
  set M := detPrimeToP p B
  have hM_eq : M = m / p ^ m.factorization p := by
    simp [M, detPrimeToP_def, B]
  have hM_pos : 0 < M := (detPrimeToP_pos_and_not_dvd hp hB).1
  have hM_ndvd : ¬ p ∣ M := (detPrimeToP_pos_and_not_dvd hp hB).2
  have hBdet_nat : B.det.natAbs = m := by simp [B]
  let f : ℕ → ℤ_[p] := fun d ↦
    if hd : ¬ p ∣ d then ψ₀ d * χ (PadicInt.natUnitOfNotDvd p d hd) * (d : ℤ_[p]) ^ (k - 1) else 0
  have hf1 : f 1 = 1 := by
    have h1 : ¬ p ∣ 1 := hp.not_dvd_one
    dsimp only [f]
    rw [dite_eq_left h1]
    have hu1 : PadicInt.natUnitOfNotDvd p 1 h1 = 1 :=
      Units.ext (by simp [PadicInt.val_natUnitOfNotDvd])
    simp [hu1]
  have hfmul : ∀ x y, x.Coprime y → f (x * y) = f x * f y := by
    intro x y _
    by_cases hpx : p ∣ x
    · have hpxy : p ∣ x * y := hpx.mul_right y
      simp [f, hpx, hpxy]
    · by_cases hpy : p ∣ y
      · have hpxy : p ∣ x * y := hpy.mul_left x
        simp [f, hpy, hpxy]
      · have hpxy : ¬ p ∣ x * y := hp.dvd_mul.not.mpr (not_or.mpr ⟨hpx, hpy⟩)
        dsimp only [f]
        rw [dite_eq_left hpxy, dite_eq_left hpx, dite_eq_left hpy]
        have hu : PadicInt.natUnitOfNotDvd p (x * y) hpxy =
            PadicInt.natUnitOfNotDvd p x hpx * PadicInt.natUnitOfNotDvd p y hpy :=
          Units.ext (by simp [PadicInt.val_natUnitOfNotDvd, Nat.cast_mul])
        rw [hu, map_mul, map_mul, Nat.cast_mul, mul_pow]
        ring
  have hdiv_eq : m.divisors.filter (fun d ↦ ¬ p ∣ d) = M.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    rw [hM_eq]
    constructor
    · rintro ⟨⟨hdm, hm0⟩, hpd⟩
      refine ⟨?_, (Nat.ordCompl_pos p hm0).ne'⟩
      have hcop : Nat.Coprime d (p ^ m.factorization p) :=
        (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right _
      have hdiv_ord : d ∣ p ^ m.factorization p * (m / p ^ m.factorization p) := by
        rwa [Nat.ordProj_mul_ordCompl_eq_self m p]
      exact hcop.dvd_of_dvd_mul_left hdiv_ord
    · rintro ⟨hdM, _⟩
      refine ⟨⟨hdM.trans (Nat.ordCompl_dvd m p), by omega⟩, ?_⟩
      intro hpd
      exact hM_ndvd (hM_eq ▸ hpd.trans hdM)
  have hprod_sum :
      (∏ q ∈ M.primeFactors,
        if hqp : ¬ p ∣ q then
          ∑ D ∈ hnfPrimeDivisors q B,
            let expDiff := B.det.natAbs.factorization q - D.det.natAbs.factorization q
            ψ₀ (q ^ expDiff) * χ (PadicInt.natUnitOfNotDvd p q hqp ^ expDiff) *
              (q : ℤ_[p]) ^ (expDiff * (k - 1))
        else 0) =
      ∏ q ∈ M.primeFactors, ∑ j ∈ Finset.range (M.factorization q + 1), f (q ^ j) := by
    refine Finset.prod_congr rfl fun q hq_mem ↦ ?_
    have hq : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
    have hqp : ¬ p ∣ q := not_dvd_primeFactors_detPrimeToP hp hB hq_mem
    rw [dite_eq_left hqp]
    have hfac_eq : M.factorization q = m.factorization q := by
      have hmr : p ^ m.factorization p * M = m := by
        rw [hM_eq]
        exact Nat.ordProj_mul_ordCompl_eq_self m p
      have hne : p ≠ q := fun he ↦ hqp (he ▸ dvd_refl p)
      have hnot : ¬ q ∣ p := fun hdiv ↦
        hne ((Nat.dvd_prime hp).mp hdiv |>.resolve_left hq.ne_one).symm
      conv_rhs => rw [← hmr, Nat.factorization_mul (pow_pos hp.pos _).ne' hM_pos.ne',
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hnot, mul_zero, zero_add]
    have hset : hnfPrimeDivisors q B =
        (Finset.range (M.factorization q + 1)).image
          (fun j ↦ Matrix.diagonal (fun _ : Fin 1 ↦ (q : ℤ) ^ j)) := by
      ext D
      rw [Finset.mem_image]
      constructor
      · intro hD
        have hdet := dvd_det_of_mem_hnfPrimeDivisors hq hB hD
        rw [hBdet_nat, ← hfac_eq] at hdet
        refine ⟨D.det.natAbs.factorization q,
          Finset.mem_range.mpr (Nat.lt_succ_of_le hdet.2.2.2), ?_⟩
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp only [Matrix.diagonal_apply_eq]
        rw [← hdet.2.2.1, Matrix.det_fin_one]
      · rintro ⟨j, hj, rfl⟩
        have hj_le : j ≤ m.factorization q := by
          rw [← hfac_eq]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mem_hnfPrimeDivisors_iff hq hB, isRowHermiteNormalForm_def]
        refine ⟨⟨fun i j h ↦ absurd h (by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp),
          fun _ ↦ by simp [pow_pos (Int.natCast_pos.mpr hq.pos)],
          fun i j h ↦ absurd h (by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp)⟩,
          fun _ ↦ ⟨j, by simp⟩, ?_⟩
        obtain ⟨r, hr⟩ := (hq.pow_dvd_iff_le_factorization (by omega)).mpr hj_le
        refine ⟨Matrix.diagonal (fun _ : Fin 1 ↦ (r : ℤ)), ?_⟩
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp only [B, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq]
        push_cast [hr]; ring
    rw [hset, Finset.sum_image]
    · rw [← Finset.sum_range_reflect (fun j ↦ f (q ^ j)) (M.factorization q + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ M.factorization q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdetD : (Matrix.diagonal (fun _ : Fin 1 ↦ (q : ℤ) ^ j)).det = (q : ℤ) ^ j := by
        simp
      have hfacD :
          (Matrix.diagonal (fun _ : Fin 1 ↦ (q : ℤ) ^ j)).det.natAbs.factorization q = j := by
        rw [hdetD, show ((q : ℤ) ^ j).natAbs = q ^ j by norm_cast, Nat.factorization_pow,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq.factorization_self, mul_one]
      have hqp_pow : ¬ p ∣ q ^ (M.factorization q - j) := mt hp.dvd_of_dvd_pow hqp
      dsimp only [f]
      rw [Nat.add_sub_cancel, dite_eq_left hqp_pow, hBdet_nat, ← hfac_eq, hfacD, pow_mul]
      have hu : PadicInt.natUnitOfNotDvd p (q ^ (M.factorization q - j)) hqp_pow =
          PadicInt.natUnitOfNotDvd p q hqp ^ (M.factorization q - j) :=
        Units.ext (by simp [PadicInt.val_natUnitOfNotDvd])
      rw [hu]
      push_cast
      rfl
    · intro a _ b _ hab
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ ↦ M 0 0) hab
      simp only [Matrix.diagonal_apply_eq] at h00
      exact Nat.pow_right_injective hq.two_le (by exact_mod_cast h00)
  rw [hprod_sum, prod_primeFactors_sum_pow_eq_sum_divisors M hM_pos f hf1 hfmul, hdiv_eq]

/-- Local `j`-th constant-term measure factor in `D(ℤ_[p]ˣ, ℤ_[p])` for odd prime `p ≠ 2`,
interpolating `-(1 - χ_j(p) p^{k - j - 1}) B_{k - j, χ_j} / (2 (k - j))` (regularized by
`c^{k - j} - 1` when `χ_j = 1`). -/
def unitaryEisensteinConstFactorMeasure {n : ℕ} (hp2 : p ≠ 2) (N : Fin n → ℕ)
    (hNp : ∀ j, ¬ p ∣ N j) (χ : ∀ j : Fin n, DirichletCharacter ℤ_[p] (N j))
    (c : ℤ_[p]ˣ) (j : Fin n) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  have hp2' : ¬ p ∣ 2 := fun h2 ↦ by
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
    · exact (Fact.out : Nat.Prime p).ne_one h1
    · exact hp2 h2'
  let twoInv : ℤ_[p] := ((PadicInt.natUnitOfNotDvd p 2 hp2')⁻¹ : ℤ_[p]ˣ)
  let base : D(ℤ_[p]ˣ, ℤ_[p]) :=
    @ite _ (χ j = 1) (Classical.propDecidable _) (siegelBernoulliNumeratorMeasure c)
      (dirichletBernoulliUnitMeasure (hNp j) (χ j))
  twoInv • AbstractMeasure.weight (unitsInvPowCharacter p j.1 : C(ℤ_[p]ˣ, ℤ_[p])) base

/-- `n`-fold convolution constant-term measure `μ_{\mathrm{const}}^{(p)} ∈ D(ℤ_[p]ˣ, ℤ_[p])`
interpolating the normalized $p$-depleted constant term `C_{n, k}^{(p)}(χ)`. -/
def unitaryEisensteinConstMeasure {n : ℕ} (hp2 : p ≠ 2) (N : Fin n → ℕ)
    (hNp : ∀ j, ¬ p ∣ N j) (χ : ∀ j : Fin n, DirichletCharacter ℤ_[p] (N j))
    (c : ℤ_[p]ˣ) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  ∏ j : Fin n, unitaryEisensteinConstFactorMeasure hp2 N hNp χ c j

/-- Definitional unfolding of `SiegelEisenstein.unitaryEisensteinConstMeasure`. -/
theorem unitaryEisensteinConstMeasure_def {n : ℕ} (hp2 : p ≠ 2) (N : Fin n → ℕ)
    (hNp : ∀ j, ¬ p ∣ N j) (χ : ∀ j : Fin n, DirichletCharacter ℤ_[p] (N j))
    (c : ℤ_[p]ˣ) :
    unitaryEisensteinConstMeasure hp2 N hNp χ c =
      ∏ j : Fin n, unitaryEisensteinConstFactorMeasure hp2 N hNp χ c j :=
  (rfl)

private lemma generalizedBernoulli_one_of_eq_one {R : Type*} [CommRing R] [Algebra ℚ R]
    {M : ℕ} [NeZero M] (hM : M = 1) (r : ℕ) :
    (1 : DirichletCharacter R M).generalizedBernoulli r =
      (1 : DirichletCharacter R 1).generalizedBernoulli r := by
  subst hM
  rfl

/-- Exact evaluation of `unitaryEisensteinConstMeasure` on `PadicInt.unitsPowCharacter p k` for
all `k ≥ n` over `ℚ_[p]` (with primitive conductor `N j = 1` whenever `χ j = 1`), recovering
`C_{n, k}^{(p)}(χ)` up to the regulator `∏_{χ_j=1} (c^{k-j}-1)`. -/
theorem unitaryEisensteinConstMeasure_apply_unitsPowCharacter {n k : ℕ} (hk : n ≤ k)
    (hp2 : p ≠ 2) (N : Fin n → ℕ) [∀ j, NeZero (N j)] (hNp : ∀ j, ¬ p ∣ N j)
    (χ : ∀ j : Fin n, DirichletCharacter ℤ_[p] (N j)) (hN1 : ∀ j, χ j = 1 → N j = 1)
    (c : ℤ_[p]ˣ) :
    (unitaryEisensteinConstMeasure hp2 N hNp χ c (PadicInt.unitsPowCharacter p k) : ℚ_[p]) =
      ∏ j : Fin n,
        (@ite _ (χ j = 1) (Classical.propDecidable _)
            (((c : ℤ_[p]) : ℚ_[p]) ^ (k - j.1) - 1) 1) *
          (-(1 - ((χ j (p : ZMod (N j)) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (k - j.1 - 1)) *
            DirichletCharacter.generalizedBernoulli
              ((χ j).ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :
                DirichletCharacter ℚ_[p] (N j)) (k - j.1) /
              (2 * ((k - j.1 : ℕ) : ℚ_[p]))) := by
  have hp2' : ¬ p ∣ 2 := fun h2 ↦ by
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
    · exact (Fact.out : Nat.Prime p).ne_one h1
    · exact hp2 h2'
  have htwoInv :
      ((((PadicInt.natUnitOfNotDvd p 2 hp2')⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = (1 / 2 : ℚ_[p]) := by
    have hmul :
        ((((PadicInt.natUnitOfNotDvd p 2 hp2')⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
          (2 : ℚ_[p]) = 1 := by
      have h1 : (((PadicInt.natUnitOfNotDvd p 2 hp2')⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
          (PadicInt.natUnitOfNotDvd p 2 hp2' : ℤ_[p]) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 := congrArg (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) h1
      rw [map_mul, PadicInt.val_natUnitOfNotDvd, map_natCast, Nat.cast_ofNat, map_one] at h2
      exact h2
    exact eq_one_div_of_mul_eq_one_left hmul
  rw [unitaryEisensteinConstMeasure_def, prod_padicMeasure_eval_unitsPowCharacter]
  change (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
      (∏ j : Fin n, unitaryEisensteinConstFactorMeasure hp2 N hNp χ c j
        (PadicInt.unitsPowCharacter p k)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hjk : j.1 ≤ k := (j.isLt.le).trans hk
  have h1kj : 1 ≤ k - j.1 := by have := j.isLt; omega
  dsimp only [unitaryEisensteinConstFactorMeasure]
  change ((((PadicInt.natUnitOfNotDvd p 2 hp2')⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • AbstractMeasure.weight
      (unitsInvPowCharacter p j.1 : C(ℤ_[p]ˣ, ℤ_[p]))
      (@ite _ (χ j = 1) (Classical.propDecidable _) (siegelBernoulliNumeratorMeasure c)
        (dirichletBernoulliUnitMeasure (hNp j) (χ j))))
      (PadicInt.unitsPowCharacter p k) |> fun z ↦ (z : ℚ_[p]) = _
  rw [← AbstractMeasure.coe_toCLMEquiv, map_smul, smul_apply, smul_eq_mul,
    AbstractMeasure.coe_toCLMEquiv, weight_unitsInvPowCharacter_apply_unitsPowCharacter _ hjk,
    PadicInt.coe_mul, htwoInv]
  by_cases hj1 : χ j = 1
  · have hNj1 : N j = 1 := hN1 j hj1
    have hχp : ((χ j (p : ZMod (N j)) : ℤ_[p]) : ℚ_[p]) = 1 := by
      have hp_unit_N : IsUnit (p : ZMod (N j)) :=
        (ZMod.isUnit_iff_coprime p (N j)).mpr
          ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr (hNp j))
      rw [hj1, MulChar.one_apply hp_unit_N, PadicInt.coe_one]
    have hχQ_1 :
        ((χ j).ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :
          DirichletCharacter ℚ_[p] (N j)) = 1 := by
      rw [hj1, MulChar.ringHomComp_one]
    rw [hχp]
    by_cases h1 : k - j.1 = 1
    · simp only [hj1, ↓reduceIte]
      rw [siegelBernoulliNumeratorMeasure_apply_unitsPowCharacter c h1kj]
      simp only [h1, Nat.sub_self, pow_zero, one_mul, sub_self, neg_zero, zero_mul, zero_div,
        mul_zero]
    · have hB_triv :
          DirichletCharacter.generalizedBernoulli
              ((χ j).ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :
                DirichletCharacter ℚ_[p] (N j)) (k - j.1) =
            (bernoulli (k - j.1) : ℚ_[p]) := by
        rw [hχQ_1, generalizedBernoulli_one_of_eq_one hNj1,
          DirichletCharacter.generalizedBernoulli_modOne, bernoulli'_eq_bernoulli (k - j.1)]
        rcases Nat.even_or_odd (k - j.1) with hev | hod
        · simp [hev.neg_one_pow]
        · simp [bernoulli_eq_zero_of_odd hod (by omega)]
      rw [hB_triv]
      simp only [hj1, ↓reduceIte, siegelBernoulliNumeratorMeasure_apply_unitsPowCharacter c h1kj]
      ring
  · simp only [hj1, ↓reduceIte,
      dirichletBernoulliUnitMeasure_apply_unitsPowCharacter (hNp j) hj1 h1kj]
    ring

/-- Mod-`p^m` Kummer congruence for `unitaryEisensteinConstMeasure`: whenever
`k ≡ k' [MOD (p ^ m).totient]`, `(p : ℤ_[p]) ^ m ∣ μ_const(χ_k) - μ_const(χ_{k'})`. -/
theorem unitaryEisensteinConstMeasure_kummer {n m k k' : ℕ} (hp2 : p ≠ 2) (N : Fin n → ℕ)
    (hNp : ∀ j, ¬ p ∣ N j) (χ : ∀ j : Fin n, DirichletCharacter ℤ_[p] (N j)) (c : ℤ_[p]ˣ)
    (hmod : k ≡ k' [MOD (p ^ m).totient]) :
    (p : ℤ_[p]) ^ m ∣
      unitaryEisensteinConstMeasure hp2 N hNp χ c (PadicInt.unitsPowCharacter p k) -
        unitaryEisensteinConstMeasure hp2 N hNp χ c (PadicInt.unitsPowCharacter p k') :=
  padicMeasure_kummer_congruence (unitaryEisensteinConstMeasure hp2 N hNp χ c) hmod

/-- Integrality and mod-`p^m` Kummer congruence for the unregularized rank-2 (`n = 2`) unitary
constant term `C_{2, k}^{(p)}(1, χ₁)` when `(p - 1) ∤ k`, `p ≠ 2`, and `χ₁ ≠ 1`. -/
theorem unitaryEisensteinConst_n2_kummer {m k k' : ℕ} (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (hk : 2 ≤ k) (hk' : 2 ≤ k') (hk_ndvd : ¬ (p - 1) ∣ k) (hmod : k ≡ k' [MOD (p ^ m).totient])
    {N₁ : ℕ} [NeZero N₁] (hN₁p : ¬ p ∣ N₁) {χ₁ : DirichletCharacter ℤ_[p] N₁} (hχ₁ : χ₁ ≠ 1) :
    let val (r : ℕ) : ℚ_[p] :=
      (-(1 - (p : ℚ_[p]) ^ (r - 1)) * (bernoulli r : ℚ_[p]) / (2 * (r : ℚ_[p]))) *
        (-(1 - ((χ₁ (p : ZMod N₁) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (r - 2)) *
          DirichletCharacter.generalizedBernoulli
            (χ₁.ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :
              DirichletCharacter ℚ_[p] N₁) (r - 1) / (2 * ((r - 1 : ℕ) : ℚ_[p])))
    ∃ (hk_int : ‖val k‖ ≤ 1) (hk'_int : ‖val k'‖ ≤ 1),
      (p : ℤ_[p]) ^ m ∣ Padic.lift (val k) hk_int - Padic.lift (val k') hk'_int := by
  intro val
  have htot_dvd : p - 1 ∣ (p ^ m).totient := by
    rw [Nat.totient_prime_pow Fact.out hm]
    exact dvd_mul_left _ _
  have hk'_ndvd : ¬ (p - 1) ∣ k' := fun hd ↦ hk_ndvd ((hmod.symm.dvd_iff htot_dvd).mp hd)
  have hp2' : ¬ p ∣ 2 := fun h2 ↦ by
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
    · exact (Fact.out : Nat.Prime p).ne_one h1
    · exact hp2 h2'
  let twoInv : ℤ_[p] := ((PadicInt.natUnitOfNotDvd p 2 hp2')⁻¹ : ℤ_[p]ˣ)
  have htwoInv : (twoInv : ℚ_[p]) = (1 / 2 : ℚ_[p]) := by
    have hmul : (twoInv : ℚ_[p]) * (2 : ℚ_[p]) = 1 := by
      have h1 : twoInv * (PadicInt.natUnitOfNotDvd p 2 hp2' : ℤ_[p]) = 1 := by
        dsimp only [twoInv]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 := congrArg (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) h1
      rw [map_mul, PadicInt.val_natUnitOfNotDvd, map_natCast, Nat.cast_ofNat, map_one] at h2
      exact h2
    exact eq_one_div_of_mul_eq_one_left hmul
  have h2_norm : ‖(1 / 2 : ℚ_[p])‖ ≤ 1 := by
    rw [← htwoInv]
    exact twoInv.norm_le_one
  let μ₁ : D(ℤ_[p]ˣ, ℤ_[p]) :=
    twoInv • AbstractMeasure.weight (unitsInvPowCharacter p 1 : C(ℤ_[p]ˣ, ℤ_[p]))
      (dirichletBernoulliUnitMeasure hN₁p χ₁)
  have hμ₁_apply (r : ℕ) (hr : 2 ≤ r) :
      (μ₁ (PadicInt.unitsPowCharacter p r) : ℚ_[p]) =
        -(1 - ((χ₁ (p : ZMod N₁) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (r - 2)) *
          DirichletCharacter.generalizedBernoulli
            (χ₁.ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :
              DirichletCharacter ℚ_[p] N₁) (r - 1) / (2 * ((r - 1 : ℕ) : ℚ_[p])) := by
    dsimp only [μ₁]
    rw [← AbstractMeasure.coe_toCLMEquiv, map_smul, smul_apply, smul_eq_mul,
      AbstractMeasure.coe_toCLMEquiv,
        weight_unitsInvPowCharacter_apply_unitsPowCharacter _ (by omega),
      PadicInt.coe_mul, htwoInv,
      dirichletBernoulliUnitMeasure_apply_unitsPowCharacter hN₁p hχ₁ (by omega),
      show r - 1 - 1 = r - 2 by omega]
    ring
  have hf1_int (r : ℕ) (hr : 2 ≤ r) (hr_ndvd : ¬ (p - 1) ∣ r) :
      ‖-(1 - (p : ℚ_[p]) ^ (r - 1)) * (bernoulli r : ℚ_[p]) / (2 * (r : ℚ_[p]))‖ ≤ 1 := by
    have heq : -(1 - (p : ℚ_[p]) ^ (r - 1)) * (bernoulli r : ℚ_[p]) / (2 * (r : ℚ_[p])) =
        (1 / 2 : ℚ_[p]) * ((1 - (p : ℚ_[p]) ^ (r -
          1)) * (-(bernoulli r : ℚ_[p]) / (r : ℚ_[p]))) := by
      ring
    rw [heq, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) h2_norm).trans
      (norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one (by omega) hr_ndvd)
  have hf2_int (r : ℕ) (hr : 2 ≤ r) :
      ‖-(1 - ((χ₁ (p : ZMod N₁) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (r - 2)) *
          DirichletCharacter.generalizedBernoulli
            (χ₁.ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :
              DirichletCharacter ℚ_[p] N₁) (r - 1) / (2 * ((r - 1 : ℕ) : ℚ_[p]))‖ ≤ 1 := by
    rw [← hμ₁_apply r hr]
    exact (μ₁ (PadicInt.unitsPowCharacter p r)).norm_le_one
  have hk_int : ‖val k‖ ≤ 1 := by
    dsimp only [val]; rw [norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (hf1_int k hk hk_ndvd)).trans (hf2_int k hk)
  have hk'_int : ‖val k'‖ ≤ 1 := by
    dsimp only [val]; rw [norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (hf1_int k' hk' hk'_ndvd)).trans (hf2_int k' hk')
  refine ⟨hk_int, hk'_int, ?_⟩
  let z1 : ℤ_[p] := Padic.lift ((1 - (p : ℚ_[p]) ^ (k - 1)) * (-(bernoulli k : ℚ_[p]) / k))
    (norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one (by omega) hk_ndvd)
  let z1' : ℤ_[p] := Padic.lift ((1 - (p : ℚ_[p]) ^ (k' - 1)) * (-(bernoulli k' : ℚ_[p]) / k'))
    (norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one (by omega) hk'_ndvd)
  have hz1 : (p : ℤ_[p]) ^ m ∣ z1 - z1' :=
    padicInt_kummer_bernoulli_congruence hm (by omega) (by omega) hk_ndvd hmod
  have hz2 : (p : ℤ_[p]) ^ m ∣ μ₁ (PadicInt.unitsPowCharacter p k) -
      μ₁ (PadicInt.unitsPowCharacter p k') :=
    padicMeasure_kummer_congruence μ₁ hmod
  have hlhs : Padic.lift (val k) hk_int = twoInv * z1 * μ₁ (PadicInt.unitsPowCharacter p k) := by
    apply PadicInt.coe_inj.mp
    push_cast [PadicInt.coe_lift, z1]
    rw [htwoInv, hμ₁_apply k hk]
    dsimp only [val]
    ring
  have hrhs : Padic.lift (val k') hk'_int =
      twoInv * z1' * μ₁ (PadicInt.unitsPowCharacter p k') := by
    apply PadicInt.coe_inj.mp
    push_cast [PadicInt.coe_lift, z1']
    rw [htwoInv, hμ₁_apply k' hk']
    dsimp only [val]
    ring
  rw [hlhs, hrhs]
  have hid : twoInv * z1 * μ₁ (PadicInt.unitsPowCharacter p k) -
      twoInv * z1' * μ₁ (PadicInt.unitsPowCharacter p k') =
      twoInv * (z1 - z1') * μ₁ (PadicInt.unitsPowCharacter p k) +
        twoInv * z1' * (μ₁ (PadicInt.unitsPowCharacter p k) -
          μ₁ (PadicInt.unitsPowCharacter p k')) := by ring
  rw [hid]
  exact dvd_add ((hz1.mul_left twoInv).mul_right _) (hz2.mul_left _)

end PadicSiegelMeasures

/-! ### 2. Concrete Witnesses ($n = 1$ Hurwitz--Hecke and $n = 2$ over $\mathbb{Q}(i)$) -/

section ConcreteWitnesses

/-- Mandatory $n = 1$ Hurwitz--Hecke Eisenstein witness at `p = 5` and character `χ_{-4}`:
1. $p$-depleted constant term `C_{1, 3}^{(5)}(χ_{-4}) = 6` agrees with half the Dirichlet
   unit measure `dirichletBernoulliUnitMeasure hNp χ4 (unitsPowCharacter 5 3) / 2 = 6`.
2. $p$-stabilized Fourier coefficients `a^{(5)}(diag m, k, χ_{-4})` at `k = 3` equal `1` at
   `m = 1, 5` and `1 - 3^2` at `m = 3, 15`.
3. Exact mod-`5^2` Kummer congruences between `k = 3` and `k' = 23` (`3 ≡ 23 [MOD 20]`). -/
theorem hurwitzHecke_n1_series_witness {p : ℕ} [Fact p.Prime] (hp : p = 5)
    (hD4 : Int.IsFundamentalDiscr (-(4 : ℤ))) :
    have hNp : ¬ p ∣ 4 := by subst hp; decide
    let χ4 : DirichletCharacter ℤ_[p] 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℤ_[p])
    let ψ4 : ℕ →* ℤ_[p] := dirichletCharNatHom χ4
    let diag1 (m : ℕ) : Matrix (Fin 1) (Fin 1) ℤ := Matrix.diagonal (fun _ ↦ (m : ℤ))
    have h1 : (diag1 1).det ≠ 0 := by simp [diag1]
    have h3 : (diag1 3).det ≠ 0 := by simp [diag1]
    have h5 : (diag1 5).det ≠ 0 := by simp [diag1]
    have h15 : (diag1 15).det ≠ 0 := by simp [diag1]
    siegelEisensteinConstTerm 1 3 p (fun _ ↦ 4) (fun _ ↦ UnitaryShimura.quadChar 4 hD4) = 6 ∧
      (dirichletBernoulliUnitMeasure hNp χ4 (PadicInt.unitsPowCharacter p 3) : ℚ_[p]) / 2 = 6 ∧
      siegelEisensteinMeasure p 1 (diag1 1) h1 ψ4 (PadicInt.unitsPowCharacter p 3) = 1 ∧
      siegelEisensteinMeasure p 1 (diag1 3) h3 ψ4 (PadicInt.unitsPowCharacter p 3) =
        1 - (3 : ℤ_[p]) ^ 2 ∧
      siegelEisensteinMeasure p 1 (diag1 5) h5 ψ4 (PadicInt.unitsPowCharacter p 3) = 1 ∧
      siegelEisensteinMeasure p 1 (diag1 15) h15 ψ4 (PadicInt.unitsPowCharacter p 3) =
        1 - (3 : ℤ_[p]) ^ 2 ∧
      ((p : ℤ_[p]) ^ 2 ∣
        dirichletBernoulliUnitMeasure hNp χ4 (PadicInt.unitsPowCharacter p 3) -
          dirichletBernoulliUnitMeasure hNp χ4 (PadicInt.unitsPowCharacter p 23)) ∧
      ((p : ℤ_[p]) ^ 2 ∣
        siegelEisensteinPStabCoeff p 1 (diag1 3) ψ4 1 3 -
          siegelEisensteinPStabCoeff p 1 (diag1 3) ψ4 1 23) := by
  subst hp
  intro hNp χ4 ψ4 diag1 h1 h3 h5 h15
  have hχ_const :
      siegelEisensteinConstTerm 1 3 5 (fun _ ↦ 4) (fun _ ↦ UnitaryShimura.quadChar 4 hD4) = 6 := by
    rw [siegelEisensteinConstTerm_def, Fin.prod_univ_one]
    have h5mod : ((5 : ℕ) : ZMod 4) = 1 := by decide
    have hχ5 : UnitaryShimura.quadChar 4 hD4 ((5 : ℕ) : ZMod 4) = 1 := by
      rw [h5mod, map_one]
    have hB3 : (UnitaryShimura.quadChar 4 hD4).generalizedBernoulli 3 = (3 / 2 : ℂ) := by
      rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by omega)]
      have h4 : ((4 : ℕ) : ℂ) ^ (3 - 1) = 16 := by norm_num
      have h0 : UnitaryShimura.quadChar 4 hD4 (0 : ZMod 4) = 0 :=
        MulChar.map_nonunit _ (by decide : ¬ IsUnit (0 : ZMod 4))
      have h1' : UnitaryShimura.quadChar 4 hD4 (1 : ZMod 4) = 1 := map_one _
      have h2' : UnitaryShimura.quadChar 4 hD4 (2 : ZMod 4) = 0 :=
        MulChar.map_nonunit _ (by decide : ¬ IsUnit (2 : ZMod 4))
      have h3' : UnitaryShimura.quadChar 4 hD4 (3 : ZMod 4) = -1 := by
        have h3eq : (3 : ZMod 4) = -1 := by decide
        rw [h3eq]
        exact UnitaryShimura.quadChar_odd 4 hD4
      rw [h4, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have hv1 : ((1 : ZMod 4).val : ℚ) = 1 := by decide
      have hv3 : ((3 : ZMod 4).val : ℚ) = 3 := by decide
      have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
      simp only [h0, h1', h2', h3', hv1, hv3]
      simp only [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, Polynomial.eval_add,
        Polynomial.eval_monomial, _root_.bernoulli_zero, hb3]
      norm_num
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero, hχ5, one_mul, hB3]
    norm_num
  have hw := dirichletBernoulliUnitMeasure_chi4_five_witness (p := 5) rfl
  have hm1 : siegelEisensteinMeasure 5 1 (diag1 1) h1 ψ4 (PadicInt.unitsPowCharacter 5 3) = 1 := by
    have hev := siegelEisensteinMeasure_fin_one_eq_divisorCoeff (p := 5) (m := 1) (k := 3)
      (by omega) (by omega) ψ4 1
    rw [show ((1 : ℤ_[5]ˣ →ₜ* ℤ_[5]) : C(ℤ_[5]ˣ, ℤ_[5])) = 1 by ext; simp, one_mul] at hev
    rw [hev]
    simp [Nat.divisors_one, Finset.filter_singleton, show ¬ (5 : ℕ) ∣ 1 by decide]
  have hm3 : siegelEisensteinMeasure 5 1 (diag1 3) h3 ψ4 (PadicInt.unitsPowCharacter 5 3) =
      1 - (3 : ℤ_[5]) ^ 2 := by
    have hev := siegelEisensteinMeasure_fin_one_eq_divisorCoeff (p := 5) (m := 3) (k := 3)
      (by omega) (by omega) ψ4 1
    rw [show ((1 : ℤ_[5]ˣ →ₜ* ℤ_[5]) : C(ℤ_[5]ˣ, ℤ_[5])) = 1 by ext; simp, one_mul] at hev
    rw [hev]
    have hset : (3 : ℕ).divisors.filter (fun d ↦ ¬ 5 ∣ d) = {1, 3} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hnd1 : ¬ 5 ∣ 1 := by decide
    have hnd3 : ¬ 5 ∣ 3 := by decide
    have hχ4_3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    simp only [hnd1, hnd3, map_one, one_mul, mul_one, Nat.cast_one, one_pow]
    simp only [ψ4, dirichletCharNatHom_apply, χ4, MulChar.ringHomComp_apply, Nat.cast_ofNat,
      hχ4_3]
    norm_num
  have hm5 : siegelEisensteinMeasure 5 1 (diag1 5) h5 ψ4 (PadicInt.unitsPowCharacter 5 3) = 1 := by
    have hev := siegelEisensteinMeasure_fin_one_eq_divisorCoeff (p := 5) (m := 5) (k := 3)
      (by omega) (by omega) ψ4 1
    rw [show ((1 : ℤ_[5]ˣ →ₜ* ℤ_[5]) : C(ℤ_[5]ˣ, ℤ_[5])) = 1 by ext; simp, one_mul] at hev
    rw [hev]
    have hset : (5 : ℕ).divisors.filter (fun d ↦ ¬ 5 ∣ d) = {1} := by decide
    rw [hset, Finset.sum_singleton]
    have hnd1 : ¬ 5 ∣ 1 := by decide
    simp [hnd1]
  have hm15 : siegelEisensteinMeasure 5 1 (diag1 15) h15 ψ4 (PadicInt.unitsPowCharacter 5 3) =
      1 - (3 : ℤ_[5]) ^ 2 := by
    have hev := siegelEisensteinMeasure_fin_one_eq_divisorCoeff (p := 5) (m := 15) (k := 3)
      (by omega) (by omega) ψ4 1
    rw [show ((1 : ℤ_[5]ˣ →ₜ* ℤ_[5]) : C(ℤ_[5]ˣ, ℤ_[5])) = 1 by ext; simp, one_mul] at hev
    rw [hev]
    have hset : (15 : ℕ).divisors.filter (fun d ↦ ¬ 5 ∣ d) = {1, 3} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hnd1 : ¬ 5 ∣ 1 := by decide
    have hnd3 : ¬ 5 ∣ 3 := by decide
    have hχ4_3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    simp only [hnd1, hnd3, map_one, one_mul, mul_one, Nat.cast_one, one_pow]
    simp only [ψ4, dirichletCharNatHom_apply, χ4, MulChar.ringHomComp_apply, Nat.cast_ofNat,
      hχ4_3]
    norm_num
  refine ⟨hχ_const, ?_, hm1, hm3, hm5, hm15, hw.2, ?_⟩
  · rw [hw.1]; norm_num
  · exact siegelEisensteinMeasure_kummer_mod (p := 5) (n := 1) (m := 2) (by omega) (by omega)
      (diag1 3) h3 ψ4 (by decide)

/-- Mandatory $n = 2$ unitary Eisenstein witness over $\mathbb{Q}(i)$ (`χ₀ = 1`, `χ₁ = χ_{-4}`)
at split prime `p = 5`, covering `β = I₂`, `β = diag(1, 5)`, and `β = diag(1, 3)`:
1. Exact cancellation of `(-2πi)^8 / Γ₂(4)` against `L(4, 1) L(3, χ_{-4}^{-1})` (`= 61440`).
2. Local Siegel polynomials `F_{I₂, 5} = 1`, `F_{diag(1, 5), 5} = 1 + 25 X`,
   `F_{diag(1, 3), 3} = 1 + 9 X`, and their Euler polynomial products at `k = 4` (`1`, `26`, `10`).
3. $5$-adic evaluation of `siegelEisensteinMeasure` at `k = 6` for `diag(1, 5)` (`1`) and
   `diag(1, 3)` (`1 + 3^4`), mod-`5^2` Kummer congruence at `k = 6, k' = 26`, and constant-term
   mod-`5^2` congruence via `unitaryEisensteinConst_n2_kummer`. -/
theorem unitaryQ_i_n2_split_witness {p : ℕ} [Fact p.Prime] (hp : p = 5)
    (hD4 : Int.IsFundamentalDiscr (-(4 : ℤ))) :
    let B₁ : Matrix (Fin 2) (Fin 2) ℤ := 1
    let B₅ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, (5 : ℤ)]
    let B₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, (3 : ℤ)]
    have hB₁ : B₁.det ≠ 0 := by simp [B₁]
    have hB₅ : B₅.det ≠ 0 := by simp [B₅, Matrix.det_diagonal]
    have hB₃ : B₃.det ≠ 0 := by simp [B₃, Matrix.det_diagonal]
    let χ₁_p : DirichletCharacter ℤ_[p] 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℤ_[p])
    have hp2 : p ≠ 2 := by subst hp; decide
    have hN₁p : ¬ p ∣ 4 := by subst hp; decide
    (((-2 * Real.pi * Complex.I) ^ (2 * 4) / hermitianGamma 2 4) /
        (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)⁻¹ 4 *
          DirichletCharacter.LFunction (UnitaryShimura.quadChar 4 hD4)⁻¹ 3) = 61440) ∧
      siegelPolynomial 5 B₁ = 1 ∧
      siegelPolynomial 5 B₅ = 1 + Polynomial.C 25 * Polynomial.X ∧
      siegelPolynomial 3 B₃ = 1 + Polynomial.C 9 * Polynomial.X ∧
      siegelEisensteinEulerPolyProd 2 4 1 (1 : DirichletCharacter ℂ 1) B₁ = 1 ∧
      siegelEisensteinEulerPolyProd 2 4 1 (1 : DirichletCharacter ℂ 1) B₅ = 26 ∧
      siegelEisensteinEulerPolyProd 2 4 1 (1 : DirichletCharacter ℂ 1) B₃ = 10 ∧
      siegelEisensteinMeasure p 2 B₅ hB₅ 1 (PadicInt.unitsPowCharacter p 6) = 1 ∧
      siegelEisensteinMeasure p 2 B₃ hB₃ 1 (PadicInt.unitsPowCharacter p 6) = 1 + (3 : ℤ_[p]) ^ 4 ∧
      ((p : ℤ_[p]) ^ 2 ∣
        siegelEisensteinPStabCoeff p 2 B₃ 1 1 6 -
          siegelEisensteinPStabCoeff p 2 B₃ 1 1 26) ∧
      (let val (r : ℕ) : ℚ_[p] :=
          (-(1 - (p : ℚ_[p]) ^ (r - 1)) * (bernoulli r : ℚ_[p]) / (2 * (r : ℚ_[p]))) *
            (-(1 - ((χ₁_p (p : ZMod 4) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (r - 2)) *
              DirichletCharacter.generalizedBernoulli
                (χ₁_p.ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :
                  DirichletCharacter ℚ_[p] 4) (r - 1) / (2 * ((r - 1 : ℕ) : ℚ_[p])))
        ∃ (hk_int : ‖val 6‖ ≤ 1) (hk'_int : ‖val 26‖ ≤ 1),
          (p : ℤ_[p]) ^ 2 ∣ Padic.lift (val 6) hk_int - Padic.lift (val 26) hk'_int) := by
  subst hp
  intro B₁ B₅ B₃ hB₁ hB₅ hB₃ χ₁_p hp2 hN₁p
  have hp5 : (5 : ℕ).Prime := by decide
  have hp3 : (3 : ℕ).Prime := by decide
  have hχ₁_ne : χ₁_p ≠ 1 := by
    intro h1
    have h3 := DFunLike.congr_fun h1 (3 : ZMod 4)
    have hv : χ₁_p (3 : ZMod 4) = -1 := by
      have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      simp [χ₁_p, this]
    have hv1 : (1 : DirichletCharacter ℤ_[5] 4) (3 : ZMod 4) = 1 := MulChar.one_apply (by decide)
    rw [hv, hv1] at h3
    have h0 : (2 : ℤ_[5]) = 0 := by linear_combination -h3
    have hu : IsUnit (2 : ℤ_[5]) := PadicInt.isUnit_natCast_iff.mpr (by decide)
    exact hu.ne_zero h0
  have hper : ((-2 * Real.pi * Complex.I) ^ (2 * 4) / hermitianGamma 2 4) /
        (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)⁻¹ 4 *
          DirichletCharacter.LFunction (UnitaryShimura.quadChar 4 hD4)⁻¹ 3) = 61440 := by
    have hu := unitaryEisensteinPeriodCancel_two_four_eq hD4
    rw [unitaryEisensteinArchPeriod_def] at hu
    have hu' :
        (((2 : ℂ) ^ (2 * (2 - 1)))⁻¹ * (-2 * Real.pi * Complex.I) ^ (2 * 4) /
            hermitianGamma 2 4) /
          (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)⁻¹ 4 *
            DirichletCharacter.LFunction (UnitaryShimura.quadChar 4 hD4)⁻¹ 3) = 15360 := by
      simpa using hu
    have harch : (-2 * (Real.pi : ℂ) * Complex.I) ^ (2 * 4) / hermitianGamma 2 4 =
        4 * (((2 : ℂ) ^ (2 * (2 - 1)))⁻¹ * (-2 * Real.pi * Complex.I) ^ (2 * 4) /
          hermitianGamma 2 4) := by
      norm_num; ring
    rw [harch, mul_div_assoc, hu']
    norm_num
  have hpol1 : siegelPolynomial 5 B₁ = 1 := siegelPolynomial_one hp5
  have hpol5 : siegelPolynomial 5 B₅ = 1 + Polynomial.C 25 * Polynomial.X := by
    have h := siegelPolynomial_diag_one_prime hp5
    simpa [B₅] using h
  have hpol3 : siegelPolynomial 3 B₃ = 1 + Polynomial.C 9 * Polynomial.X := by
    have h := siegelPolynomial_diag_one_prime hp3
    simpa [B₃] using h
  have heul1 : siegelEisensteinEulerPolyProd 2 4 1 (1 : DirichletCharacter ℂ 1) B₁ = 1 :=
    siegelEisensteinEulerPolyProd_one 2 4 1 1
  have heul5 : siegelEisensteinEulerPolyProd 2 4 1 (1 : DirichletCharacter ℂ 1) B₅ = 26 := by
    rw [siegelEisensteinEulerPolyProd_def]
    have hdet5 : B₅.det.natAbs = 5 := by simp [B₅, Matrix.det_diagonal]
    rw [hdet5, hp5.primeFactors, Finset.prod_singleton, hpol5]
    have h15 : (1 : DirichletCharacter ℂ 1)⁻¹ ((5 : ℕ) : ZMod 1) = 1 := by simp
    rw [h15, one_mul]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, eq_intCast]
    norm_num
  have heul3 : siegelEisensteinEulerPolyProd 2 4 1 (1 : DirichletCharacter ℂ 1) B₃ = 10 := by
    rw [siegelEisensteinEulerPolyProd_def]
    have hdet3 : B₃.det.natAbs = 3 := by simp [B₃, Matrix.det_diagonal]
    rw [hdet3, hp3.primeFactors, Finset.prod_singleton, hpol3]
    have h13 : (1 : DirichletCharacter ℂ 1)⁻¹ ((3 : ℕ) : ZMod 1) = 1 := by simp
    rw [h13, one_mul]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, eq_intCast]
    norm_num
  have hm5 : siegelEisensteinMeasure 5 2 B₅ hB₅ 1 (PadicInt.unitsPowCharacter 5 6) = 1 := by
    rw [siegelEisensteinMeasure_apply_unitsPowCharacter (by omega), siegelEisensteinPStabCoeff_def]
    have hdet5 : detPrimeToP 5 B₅ = 1 := by
      have h : B₅.det.natAbs = 5 := by simp [B₅, Matrix.det_diagonal]
      rw [detPrimeToP_def, h, hp5.factorization_self, pow_one, Nat.div_self hp5.pos]
    rw [hdet5, Nat.primeFactors_one, Finset.prod_empty]
  have hm3 : siegelEisensteinMeasure 5 2 B₃ hB₃ 1 (PadicInt.unitsPowCharacter 5 6) =
      1 + (3 : ℤ_[5]) ^ 4 := by
    rw [siegelEisensteinMeasure_apply_unitsPowCharacter (by omega), siegelEisensteinPStabCoeff_def]
    have hdet3_nat : B₃.det.natAbs = 3 := by simp [B₃, Matrix.det_diagonal]
    have hnd3 : ¬ 5 ∣ 3 := by decide
    have hdet3 : detPrimeToP 5 B₃ = 3 := by
      have hndB₃ : ¬ 5 ∣ B₃.det.natAbs := by rw [hdet3_nat]; exact hnd3
      rw [detPrimeToP_eq_of_not_dvd hp5 hndB₃, hdet3_nat]
    rw [hdet3, hp3.primeFactors, Finset.prod_singleton]
    rw [dite_eq_left hnd3]
    have hhnf3 : hnfPrimeDivisors 3 B₃ = {1, B₃} := hnfPrimeDivisors_diag_one_prime hp3
    have hne : (1 : Matrix (Fin 2) (Fin 2) ℤ) ≠ B₃ := by
      intro heq
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) heq
      simp [B₃] at h11
    rw [hhnf3, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
    have hfac1 : (1 : Matrix (Fin 2) (Fin 2) ℤ).det.natAbs.factorization 3 = 0 := by simp
    rw [hfac1, hdet3_nat, hp3.factorization_self]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul,
      MonoidHom.one_apply, ContinuousMonoidHom.coe_one, Pi.one_apply]
    ring
  have hkum3 : (5 : ℤ_[5]) ^ 2 ∣
      siegelEisensteinPStabCoeff 5 2 B₃ 1 1 6 - siegelEisensteinPStabCoeff 5 2 B₃ 1 1 26 :=
    siegelEisensteinMeasure_kummer_mod (p := 5) (n := 2) (m := 2) (by omega) (by omega) B₃ hB₃ 1
      (by decide)
  have hkum_const := unitaryEisensteinConst_n2_kummer (p := 5) (m := 2) (k := 6) (k' := 26)
    hp2 (by omega) (by omega) (by omega) (by decide) (by decide) hN₁p hχ₁_ne
  exact ⟨hper, hpol1, hpol5, hpol3, heul1, heul5, heul3, hm5, hm3, hkum3, hkum_const⟩

end ConcreteWitnesses

end SiegelEisenstein
