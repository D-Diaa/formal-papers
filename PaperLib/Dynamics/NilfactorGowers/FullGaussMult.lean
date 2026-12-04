module

public import PaperLib.Dynamics.NilfactorGowers.DiscDensity
public import PaperLib.Dynamics.NilfactorGowers.PolyArcBridge
public import PaperLib.Dynamics.NilfactorGowers.SmoothShift

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Full Rational-Grid Gauss-Sum Multipliers and Uniform $\ell^p$ Bounds

This module defines the full rational-grid Gauss-sum multiplier `fullGaussMult d isPrime Q r`
and proves:
1. Modular periodicity helpers `cexp_poly_eq_of_modeq` and `coprime_of_modEq`.
2. Modulus-refinement identities for polynomial and reduced (prime) complete Gauss sums
   (`arithGaussAt_eq_polyGaussSum_of_dvd`, `arithGaussAt_eq_primeGaussSum_of_dvd`).
3. The scale-, modulus-, and $p$-uniform $\ell^p(\mathbb{Z}^d)$ multiplier bound
   `exists_eLpNorm_discMult_fullGaussMult_le`.
-/

open MeasureTheory Set Filter Real
open MeasureTheory.IonescuWainger MeasureTheory.GaussSampling
open MeasureTheory.PolyArcBridge MeasureTheory.DiscDensity
open MeasureTheory.MajorArcApprox MeasureTheory.WeylPrimeArcs
open scoped ENNReal NNReal BigOperators Topology

namespace MeasureTheory.PrimeGaussSplit

@[expose] public section

/-- Full rational-grid arithmetic Gauss-sum multiplier localized by $1$-periodized `smoothBump`. -/
noncomputable def fullGaussMult (d : ℕ) (isPrime : Bool) (Q : ℕ) (r : ℝ)
    (ξ : Fin d → ℝ) : ℂ :=
  ∑ θ ∈ unitFracSet d Q, arithGaussAt d isPrime θ *
    periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))

@[simp]
theorem fullGaussMult_apply (d : ℕ) (isPrime : Bool) (Q : ℕ) (r : ℝ) (ξ : Fin d → ℝ) :
    fullGaussMult d isPrime Q r ξ =
      ∑ θ ∈ unitFracSet d Q, arithGaussAt d isPrime θ *
        periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) := rfl

end

/-! ### 1. Modular Periodicity and Modulus-Refinement Identities -/

/-- Coprimality to `n` is preserved under congruence modulo `n`. -/
public theorem coprime_of_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) (hb : Nat.Coprime b n) :
    Nat.Coprime a n :=
  Nat.coprime_of_dvd fun p hp hpa hpn ↦
    hp.not_dvd_one (hb.gcd_eq_one ▸ Nat.dvd_gcd
      ((Nat.ModEq.dvd_iff (h.of_dvd hpn) (dvd_refl p)).mp hpa) hpn)

/-- Polynomial exponential phases at a rational vector `θ` are periodic modulo any multiple `Q`
of `qDen θ`. -/
public theorem cexp_poly_eq_of_modeq {d Q : ℕ} {θ : Fin d → ℚ} (hdvd : qDen θ ∣ Q)
    {r₁ r₂ : ℕ} (hmod : r₁ ≡ r₂ [MOD Q]) :
    Complex.exp (2 * Real.pi * Complex.I *
        ∑ j : Fin d, (((r₁ : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ j : Fin d, (((r₂ : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) : ℝ)) := by
  have hq_pos : (0 : ℝ) < (qDen θ : ℝ) := Nat.cast_pos.mpr (qDen_pos θ)
  have hmod_q : r₁ ≡ r₂ [MOD qDen θ] := hmod.of_dvd hdvd
  have hcoord : ∀ j : Fin d, ∃ z : ℤ,
      ((r₁ : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) -
        ((r₂ : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) = (z : ℝ) :=
    fun j ↦ by
      have hpow : r₁ ^ (j.1 + 1) ≡ r₂ ^ (j.1 + 1) [MOD qDen θ] := hmod_q.pow (j.1 + 1)
      have hz : ((qDen θ : ℤ) ∣ ((r₁ : ℤ) ^ (j.1 + 1) - (r₂ : ℤ) ^ (j.1 + 1))) := by
        have hi : ((r₁ ^ (j.1 + 1) : ℕ) : ℤ) ≡
            ((r₂ ^ (j.1 + 1) : ℕ) : ℤ) [ZMOD (qDen θ : ℤ)] :=
          Int.natCast_modEq_iff.mpr hpow
        simpa [Nat.cast_pow] using Int.modEq_iff_dvd.mp hi.symm
      obtain ⟨c, hc⟩ := hz
      refine ⟨c * canonNum θ j, ?_⟩
      have hreal : (r₁ : ℝ) ^ (j.1 + 1) - (r₂ : ℝ) ^ (j.1 + 1) =
          (qDen θ : ℝ) * (c : ℝ) := by exact_mod_cast hc
      rw [← sub_mul, hreal, rat_eq_canonNum_div_qDen θ j]
      push_cast; field_simp [hq_pos.ne']
  choose z hz using hcoord
  have hr : ∑ j : Fin d, ((r₁ : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) =
      ∑ j : Fin d, ((r₂ : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) +
        ((∑ j : Fin d, z j : ℤ) : ℝ) := by
    rw [Int.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by linarith [hz j]
  rw [hr, Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add,
    show 2 * Real.pi * Complex.I * ((∑ j : Fin d, z j : ℤ) : ℂ) =
      ((∑ j : Fin d, z j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Modulus-refinement identity for polynomial complete Gauss sums (`isPrime = false`). -/
public theorem arithGaussAt_eq_polyGaussSum_of_dvd {d Q : ℕ} (hQ : 0 < Q)
    {θ : Fin d → ℚ} (hdvd : qDen θ ∣ Q) :
    arithGaussAt d false θ = ((Q : ℂ)⁻¹) * ∑ r ∈ Finset.range Q,
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ j : Fin d, (((r : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) : ℝ)) := by
  set q := qDen θ
  have hq : 0 < q := qDen_pos θ
  set k := Q / q
  have hQk : q * k = Q := Nat.mul_div_cancel' hdvd
  have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd hQ hdvd) hq
  let F : ℕ → ℂ := fun r ↦ Complex.exp (2 * Real.pi * Complex.I *
    ∑ j : Fin d, (((r : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) : ℝ))
  have hsum : ∑ r ∈ Finset.range Q, F r = (k : ℂ) * ∑ u ∈ Finset.range q, F u := by
    have hbij : ∑ r ∈ Finset.range Q, F r =
        ∑ p ∈ Finset.range k ×ˢ Finset.range q, F (p.1 * q + p.2) := by
      refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * q + p.2) ?_ ?_ ?_ ?_).symm
      · intro ⟨t, u⟩ hp
        rcases Finset.mem_product.mp hp with ⟨ht, hu⟩
        rw [Finset.mem_range] at ht hu ⊢
        nlinarith
      · intro ⟨t₁, u₁⟩ h₁ ⟨t₂, u₂⟩ h₂ hEq
        have hu₁ : u₁ < q := Finset.mem_range.mp (Finset.mem_product.mp h₁).2
        have hu₂ : u₂ < q := Finset.mem_range.mp (Finset.mem_product.mp h₂).2
        have hmod : u₁ = u₂ := by
          have := congrArg (· % q) hEq
          simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu₁,
            Nat.mod_eq_of_lt hu₂] using this
        subst hmod
        exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq (by omega)) rfl
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨(r / q, r % q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_range.mpr (Nat.mod_lt r hq)⟩, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hq, mul_comm]; rwa [hQk]
        · rw [mul_comm, Nat.div_add_mod]
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hconst : ∀ t : ℕ,
        ∑ u ∈ Finset.range q, F (t * q + u) = ∑ u ∈ Finset.range q, F u :=
      fun t ↦ Finset.sum_congr rfl fun u _ ↦
        cexp_poly_eq_of_modeq (dvd_refl q) (by simp [Nat.ModEq, Nat.mul_add_mod_self_right])
    simp_rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbase : arithGaussAt d false θ = ((q : ℂ)⁻¹) * ∑ u ∈ Finset.range q, F u := by
    change polyGaussSum d q (canonNum θ) = _
    rw [polyGaussSum_apply]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 2; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← rat_eq_canonNum_div_qDen θ j]
  rw [hbase, hsum, ← hQk, Nat.cast_mul, mul_inv]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  ring_nf; field_simp [hk_ne]

private lemma nat_prime_dvd_finset_prod' {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

private lemma exists_coprime_lift {q Q u : ℕ} (hQ : 0 < Q) (hdvd : q ∣ Q)
    (hu : Nat.Coprime u q) :
    ∃ a < Q, Nat.Coprime a Q ∧ a % q = u % q := by
  let Pex : ℕ := ∏ p ∈ Q.primeFactors.filter (fun p ↦ ¬ p ∣ q), p
  have hcop : Nat.Coprime q Pex := by
    refine Nat.coprime_of_dvd fun p hp hpdq hpdP ↦ ?_
    obtain ⟨p', hp', hpp'⟩ := nat_prime_dvd_finset_prod' hp hpdP
    have hp'_mem := Finset.mem_filter.mp hp'
    have hpr' : Nat.Prime p' := Nat.prime_of_mem_primeFactors hp'_mem.1
    have heq : p = p' := (Nat.prime_dvd_prime_iff_eq hp hpr').mp hpp'
    exact hp'_mem.2 (heq ▸ hpdq)
  let x := (Nat.chineseRemainder hcop u 1).1
  have hx_q : x ≡ u [MOD q] := (Nat.chineseRemainder hcop u 1).2.1
  have hx_P : x ≡ 1 [MOD Pex] := (Nat.chineseRemainder hcop u 1).2.2
  refine ⟨x % Q, Nat.mod_lt x hQ, ?_, ?_⟩
  · refine Nat.coprime_of_dvd fun p hp hpr hpQ ↦ ?_
    have hpx : p ∣ x := (Nat.dvd_mod_iff hpQ).mp hpr
    by_cases hpq : p ∣ q
    · have hpu : p ∣ u := (Nat.ModEq.dvd_iff (hx_q.of_dvd hpq) (dvd_refl p)).mp hpx
      exact hp.not_dvd_one (hu.gcd_eq_one ▸ Nat.dvd_gcd hpu hpq)
    · have hp_mem : p ∈ Q.primeFactors.filter (fun p ↦ ¬ p ∣ q) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpQ, hQ.ne'⟩, hpq⟩
      have hpP : p ∣ Pex := Finset.dvd_prod_of_mem _ hp_mem
      have hp1 : p ∣ 1 := (Nat.ModEq.dvd_iff (hx_P.of_dvd hpP) (dvd_refl p)).mp hpx
      exact hp.not_dvd_one hp1
  · exact ((Nat.mod_modEq x Q).of_dvd hdvd).trans hx_q

private lemma exists_coprime_inv {Q a : ℕ} (hQ : 0 < Q) (ha : Nat.Coprime a Q) :
    ∃ b < Q, Nat.Coprime b Q ∧ (a * b) % Q = 1 % Q := by
  have hQ0 : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr hQ
  let b : ℕ := (a.gcdA Q % (Q : ℤ)).toNat
  have hb_lt : b < Q := by
    have h1 := Int.emod_nonneg (a.gcdA Q) hQ0.ne'
    have h2 := Int.emod_lt_of_pos (a.gcdA Q) hQ0
    omega
  have hb_cast : (b : ℤ) = a.gcdA Q % (Q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hQ0.ne')
  have hmodZ : ((a * b : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (Q : ℤ)] := by
    have hbez : (1 : ℤ) = (a : ℤ) * a.gcdA Q + (Q : ℤ) * a.gcdB Q := by
      have h := Nat.gcd_eq_gcd_ab a Q; rw [ha.gcd_eq_one] at h; simpa using h
    have h1 : (a : ℤ) * (b : ℤ) ≡ (a : ℤ) * a.gcdA Q [ZMOD (Q : ℤ)] :=
      (Int.ModEq.refl _).mul (hb_cast ▸ Int.mod_modEq _ _)
    have h2 : (a : ℤ) * a.gcdA Q ≡ (1 : ℤ) [ZMOD (Q : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨a.gcdB Q, by linarith⟩
    simpa [Nat.cast_mul] using h1.trans h2
  have hmodN : (a * b) % Q = 1 % Q := Int.natCast_modEq_iff.mp hmodZ
  have hb_cop : Nat.Coprime b Q := by
    refine Nat.coprime_of_dvd fun p hp hpb hpQ ↦ ?_
    have hp1 : p ∣ 1 % Q := hmodN ▸ (Nat.dvd_mod_iff hpQ).mpr (dvd_mul_of_dvd_right hpb a)
    exact hp.not_dvd_one ((Nat.dvd_mod_iff hpQ).mp hp1)
  exact ⟨b, hb_lt, hb_cop, hmodN⟩

/-- Modulus-refinement identity for reduced (prime) complete Gauss sums (`isPrime = true`). -/
public theorem arithGaussAt_eq_primeGaussSum_of_dvd {d Q : ℕ} (hQ : 0 < Q)
    {θ : Fin d → ℚ} (hdvd : qDen θ ∣ Q) :
    arithGaussAt d true θ = ((Q.totient : ℂ)⁻¹) *
      ∑ r ∈ (Finset.range Q).filter (fun r ↦ Nat.Coprime r Q),
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, (((r : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) : ℝ)) := by
  set q := qDen θ
  have hq : 0 < q := qDen_pos θ
  let SQ := (Finset.range Q).filter (fun r ↦ Nat.Coprime r Q)
  let Sq := (Finset.range q).filter (fun u ↦ Nat.Coprime u q)
  let Fib : ℕ → Finset ℕ := fun u ↦ SQ.filter (fun r ↦ r % q = u)
  have hmaps : ∀ r ∈ SQ, r % q ∈ Sq := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hq),
      coprime_of_modEq (Nat.mod_modEq r q) ((Finset.mem_filter.mp hr).2.coprime_dvd_right hdvd)⟩
  have hfib_card : ∀ u ∈ Sq, (Fib u).card = (Fib (1 % q)).card := fun u hu ↦ by
    have hu_lt : u < q := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    have hu_cop : Nat.Coprime u q := (Finset.mem_filter.mp hu).2
    obtain ⟨a, ha_lt, ha_cop, ha_mod⟩ := exists_coprime_lift hQ hdvd hu_cop
    obtain ⟨b, hb_lt, hb_cop, hab⟩ := exists_coprime_inv hQ ha_cop
    rw [Nat.mod_eq_of_lt hu_lt] at ha_mod
    have hba : (b * a) % Q = 1 % Q := by rw [mul_comm]; exact hab
    refine (Finset.card_bij (fun r _ ↦ (a * r) % Q) ?_ ?_ ?_).symm
    · intro r hr
      have hrSQ := (Finset.mem_filter.mp hr).1
      have hrc := (Finset.mem_filter.mp hrSQ).2
      have hrm : r % q = 1 % q := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQ),
          coprime_of_modEq (Nat.mod_modEq _ Q) (ha_cop.mul_left hrc)⟩, ?_⟩
      calc ((a * r) % Q) % q = (a * r) % q := Nat.mod_mod_of_dvd _ hdvd
        _ = ((a % q) * (r % q)) % q := Nat.mul_mod a r q
        _ = (u * (1 % q)) % q := by rw [ha_mod, hrm]
        _ = ((u % q) * ((1 % q) % q)) % q := Nat.mul_mod _ _ q
        _ = ((u % q) * (1 % q)) % q := by rw [Nat.mod_mod]
        _ = (u * 1) % q := (Nat.mul_mod u 1 q).symm
        _ = u := by rw [mul_one, Nat.mod_eq_of_lt hu_lt]
    · intro r₁ h₁ r₂ h₂ hEq
      have hr₁ : r₁ < Q :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
      have hr₂ : r₂ < Q :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
      have hmod : r₁ ≡ r₂ [MOD Q] := Nat.ModEq.cancel_left_of_coprime ha_cop.symm hEq
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod; exact hmod
    · intro y hy
      have hySQ := (Finset.mem_filter.mp hy).1
      have hy_lt : y < Q := Finset.mem_range.mp (Finset.mem_filter.mp hySQ).1
      have hy_cop : Nat.Coprime y Q := (Finset.mem_filter.mp hySQ).2
      have hym : y % q = u := (Finset.mem_filter.mp hy).2
      refine ⟨(b * y) % Q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQ),
          coprime_of_modEq (Nat.mod_modEq _ Q) (hb_cop.mul_left hy_cop)⟩, ?_⟩, ?_⟩
      · calc ((b * y) % Q) % q = (b * y) % q := Nat.mod_mod_of_dvd _ hdvd
          _ = ((b % q) * (y % q)) % q := Nat.mul_mod b y q
          _ = ((b % q) * (a % q)) % q := by rw [hym, ha_mod]
          _ = (b * a) % q := (Nat.mul_mod b a q).symm
          _ = ((b * a) % Q) % q := (Nat.mod_mod_of_dvd _ hdvd).symm
          _ = (1 % Q) % q := by rw [hba]
          _ = 1 % q := Nat.mod_mod_of_dvd 1 hdvd
      · calc (a * ((b * y) % Q)) % Q = ((a % Q) * (((b * y) % Q) % Q)) % Q := Nat.mul_mod _ _ Q
          _ = ((a % Q) * ((b * y) % Q)) % Q := by rw [Nat.mod_mod]
          _ = (a * (b * y)) % Q := (Nat.mul_mod _ _ Q).symm
          _ = ((a * b) * y) % Q := by rw [mul_assoc]
          _ = (((a * b) % Q) * (y % Q)) % Q := Nat.mul_mod _ _ Q
          _ = ((1 % Q) * (y % Q)) % Q := by rw [hab]
          _ = (1 * y) % Q := (Nat.mul_mod 1 y Q).symm
          _ = y := by rw [one_mul, Nat.mod_eq_of_lt hy_lt]
  let F : ℕ → ℂ := fun r ↦ Complex.exp (2 * Real.pi * Complex.I *
    ∑ j : Fin d, (((r : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) : ℝ))
  have hSQ_card : SQ.card = Q.totient := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext r; simp [SQ, Nat.coprime_comm]
  have hSq_card : Sq.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext r; simp [Sq, Nat.coprime_comm]
  have htot_eq : Q.totient = q.totient * (Fib (1 % q)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := (· % q)) (s := SQ) (t := Sq) hmaps
    rw [hSQ_card] at h1
    rw [h1, Finset.sum_congr rfl fun u hu ↦ hfib_card u hu,
      Finset.sum_const, smul_eq_mul, hSq_card]
  have hfib_pos : 0 < (Fib (1 % q)).card := by
    have hpos : 0 < Q.totient := Nat.totient_pos.mpr hQ
    rw [htot_eq] at hpos; exact Nat.pos_of_mul_pos_left hpos
  have hsum_eq : ∑ r ∈ SQ, F r = ((Fib (1 % q)).card : ℂ) * ∑ u ∈ Sq, F u := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hconst : ∀ r ∈ Fib u, F r = F u := fun r hr ↦
      cexp_poly_eq_of_modeq (dvd_refl q) (by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt]; exact (Finset.mem_filter.mp hr).2)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card u hu]
  have hbase : arithGaussAt d true θ = ((q.totient : ℂ)⁻¹) * ∑ u ∈ Sq, F u := by
    change primeGaussSum d q (canonNum θ) = _
    rw [primeGaussSum_apply]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 2; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← rat_eq_canonNum_div_qDen θ j]
  rw [hbase, hsum_eq, htot_eq, Nat.cast_mul, mul_inv]
  have hf_ne : ((Fib (1 % q)).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hfib_pos.ne'
  ring_nf; field_simp [hf_ne]

/-! ### 2. Uniform $\ell^p$ Multiplier Bound for `fullGaussMult` -/

private lemma sum_roots_of_unity {Q : ℕ} (hQ : 0 < Q) (k : ℤ) :
    ∑ t : Fin Q,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((t : ℕ) : ℂ) / (Q : ℂ)) =
      if (Q : ℤ) ∣ k then (Q : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (Q : ℂ))
  have hpow : ∀ t : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (Q : ℂ)) = ζ ^ t :=
    fun t ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
  have hsum_range : ∑ t : Fin Q,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((t : ℕ) : ℂ) / (Q : ℂ)) =
      ∑ t ∈ Finset.range Q, ζ ^ t := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (Q : ℂ))) Q]
    exact Finset.sum_congr rfl fun t _ ↦ hpow t
  rw [hsum_range]
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  split_ifs with hdvd
  · obtain ⟨c, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [Int.cast_mul, Int.cast_natCast,
        show 2 * Real.pi * Complex.I * ((Q : ℂ) * (c : ℂ)) / (Q : ℂ) =
          (c : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hQ_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨c, hc⟩ := h1
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk_eq : (k : ℂ) = (Q : ℂ) * (c : ℂ) := by
        have hmul := congrArg (· * (Q : ℂ)) hc
        rw [div_mul_cancel₀ _ hQ_ne] at hmul
        have hmul' : (2 * Real.pi * Complex.I) * (k : ℂ) =
            (2 * Real.pi * Complex.I) * ((Q : ℂ) * (c : ℂ)) := by linear_combination hmul
        exact mul_left_cancel₀ h2pi_ne hmul'
      exact hdvd ⟨c, by exact_mod_cast hk_eq⟩
    have hζQ : ζ ^ Q = 1 := by
      rw [← Complex.exp_nat_mul,
        show (Q : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (Q : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hQ_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne1, hζQ, sub_self, zero_div]

private lemma eLpNorm_discConv_le' {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (H : (Fin d → ℤ) → ℂ) {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) :
    eLpNorm (fun n : Fin d → ℤ ↦ ∑' m : Fin d → ℤ, H m * f (n - m)) p Measure.count ≤
      (∑' m : Fin d → ℤ, ‖H m‖ₑ) * eLpNorm f p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  have hptw : ∀ n : Fin d → ℤ,
      ‖∑' m : Fin d → ℤ, H m * f (n - m)‖ₑ ≤
        ∑' m : Fin d → ℤ, ‖H m‖ₑ * ‖f (n - m)‖ₑ := fun n ↦ by
    have hfin : (Function.support fun m : Fin d → ℤ ↦ H m * f (n - m)).Finite :=
      (hf.preimage (Equiv.subLeft n).injective.injOn).subset fun m hm ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hm; exact hm.2
    rw [tsum_eq_sum (s := hfin.toFinset) fun m hm ↦
      Function.notMem_support.mp (mt hfin.mem_toFinset.mpr hm)]
    refine (eNorm_sum_le _ _).trans ?_
    simp_rw [eNorm_mul]; exact sum_le_tsum _
  have hmink := TauCeti.lintegral_Lp_lintegral_le
    (μ := (Measure.count : Measure (Fin d → ℤ)))
    (ν := (Measure.count : Measure (Fin d → ℤ)))
    (f := fun n m ↦ ‖H m‖ₑ * ‖f (n - m)‖ₑ)
    (measurable_of_countable _).aemeasurable hpr1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_count_eq_tsum_rpow f hp0 hpt]
  calc (∫⁻ n, ‖∑' m : Fin d → ℤ, H m * f (n - m)‖ₑ ^ p.toReal
          ∂Measure.count) ^ (1 / p.toReal)
      ≤ (∫⁻ n, (∫⁻ m, ‖H m‖ₑ * ‖f (n - m)‖ₑ ∂Measure.count) ^ p.toReal
          ∂Measure.count) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun n ↦ by
          rw [lintegral_count]; exact ENNReal.rpow_le_rpow (hptw n) hpr0.le) (by positivity)
    _ ≤ ∫⁻ m, (∫⁻ n, (‖H m‖ₑ * ‖f (n - m)‖ₑ) ^ p.toReal ∂Measure.count) ^
          (1 / p.toReal) ∂Measure.count := hmink
    _ = ∑' m : Fin d → ℤ,
          ‖H m‖ₑ * (∑' n : Fin d → ℤ, ‖f n‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [lintegral_count]; refine tsum_congr fun m ↦ ?_; rw [lintegral_count]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
        have hsh : ∑' n : Fin d → ℤ, ‖f (n - m)‖ₑ ^ p.toReal =
            ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ p.toReal :=
          (Equiv.subRight m).tsum_eq (fun n ↦ ‖f n‖ₑ ^ p.toReal)
        rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one, hsh]
    _ = (∑' m : Fin d → ℤ, ‖H m‖ₑ) *
          (∑' n : Fin d → ℤ, ‖f n‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.tsum_mul_right

/-- Scale-, modulus-, and $p$-uniform $\ell^p(\mathbb{Z}^d)$ multiplier bound for
`fullGaussMult d isPrime Q r` when $0 < r \le 1 / (4Q)$ and $1 \le p < \infty$. -/
public theorem exists_eLpNorm_discMult_fullGaussMult_le (d : ℕ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (isPrime : Bool) {Q : ℕ}, 1 ≤ Q →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / (4 * (Q : ℝ)) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
      ∀ (f : (Fin d → ℤ) → ℂ), f.support.Finite →
        eLpNorm (discMult (fullGaussMult d isPrime Q r) f) p Measure.count ≤
          (C : ℝ≥0∞) * eLpNorm f p Measure.count := by
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_smoothKernel1D_riemann_bound
  let Cnn : ℝ≥0 := max (⟨C1, hC1_nn⟩ ^ d) 1
  refine ⟨Cnn, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun isPrime {Q} hQ1 {r} hr hrQ {p} hp hpt f hf ↦ ?_⟩
  have hQ : 0 < Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQpos_q : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hr4 : r ≤ 1 / 4 := hrQ.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    linarith)
  have hf_summ : Summable fun k : Fin d → ℤ ↦ ‖f k‖ :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun k hk ↦ by
      rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hk), norm_zero]
  let W : (Fin d → ℤ) → ℂ := fun m ↦ ∑ θ ∈ unitFracSet d Q,
    arithGaussAt d isPrime θ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * ((θ i : ℝ) : ℂ))
  have hconv : discMult (fullGaussMult d isPrime Q r) f =
      fun n : Fin d → ℤ ↦
        ∑' m : Fin d → ℤ, (W m * smoothDiscKer d r m) * f (n - m) := by
    ext n
    let SL : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-2 : ℤ) 2
    have hmb_θ : ∀ θ ∈ unitFracSet d Q,
        AEStronglyMeasurable (fun ξ ↦ arithGaussAt d isPrime θ *
            periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)))
          (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖arithGaussAt d isPrime θ *
            periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))‖ ≤ B :=
      fun θ hθ ↦ by
      have heq_on : ∀ ξ ∈ unitCube d,
          periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) =
            ∑ ℓ ∈ SL, smoothBump d r (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) :=
        fun ξ hξ ↦ by
        change (∑' ℓ : Fin d → ℤ,
            smoothBump d r (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ) / ((1 : ℕ) : ℝ))) = _
        have hdiv : ∀ ℓ : Fin d → ℤ,
            (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)) =
              fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ) := fun ℓ ↦ funext fun i ↦ by simp
        simp_rw [hdiv]
        refine tsum_eq_sum fun ℓ hℓ ↦ smoothBump_eq_zero hr ?_
        have hex : ∃ i : Fin d, ¬((-2 : ℤ) ≤ ℓ i ∧ ℓ i ≤ 2) := by
          by_contra hall; push Not at hall
          exact hℓ (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hall i))
        obtain ⟨i, hi⟩ := hex
        refine ⟨i, ?_⟩
        have hθi := (mem_unitFracSet hQ).mp hθ i
        have hθ0 : (0 : ℝ) ≤ (θ i : ℝ) := by exact_mod_cast hθi.1
        have hθ1 : (θ i : ℝ) < 1 := by exact_mod_cast hθi.2.1
        have hξi : 0 ≤ ξ i ∧ ξ i < 1 := hξ i (Set.mem_univ i)
        have hli : (3 : ℝ) ≤ |(ℓ i : ℝ)| := by
          have : (3 : ℤ) ≤ |ℓ i| := by
            rcases le_or_gt (ℓ i) 0 with hle | hgt
            · rw [abs_of_nonpos hle]; omega
            · rw [abs_of_pos hgt]; omega
          exact_mod_cast this
        have htri : |(ℓ i : ℝ)| ≤
            |ξ i - (θ i : ℝ) - (ℓ i : ℝ)| + |ξ i - (θ i : ℝ)| := by
          have h1 := abs_add_le ((ℓ i : ℝ) - (ξ i - (θ i : ℝ))) (ξ i - (θ i : ℝ))
          rw [show (ℓ i : ℝ) - (ξ i - (θ i : ℝ)) + (ξ i - (θ i : ℝ)) = (ℓ i : ℝ) by
              ring,
            abs_sub_comm (ℓ i : ℝ)] at h1
          exact h1
        have habs_diff : |ξ i - (θ i : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hcont : Continuous fun ξ : Fin d → ℝ ↦ arithGaussAt d isPrime θ *
          ∑ ℓ ∈ SL, smoothBump d r (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) :=
        continuous_const.mul (continuous_finsetSum SL fun ℓ _ ↦
          (continuous_smoothBump d r).comp (continuous_pi fun i ↦
            ((continuous_apply i).sub continuous_const).sub continuous_const))
      refine ⟨hcont.aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem (measurableSet_unitCube d) fun ξ hξ ↦ by
            dsimp only; rw [heq_on ξ hξ]),
        (SL.card : ℝ), ae_restrict_of_forall_mem (measurableSet_unitCube d) fun ξ hξ ↦ ?_⟩
      rw [heq_on ξ hξ, norm_mul]
      calc ‖arithGaussAt d isPrime θ‖ *
              ‖∑ ℓ ∈ SL, smoothBump d r (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ))‖
          ≤ 1 * ∑ ℓ ∈ SL,
              ‖smoothBump d r (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ))‖ :=
            mul_le_mul (norm_arithGaussAt_le_one d isPrime θ) (norm_sum_le _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ ∑ _ℓ ∈ SL, (1 : ℝ) := by
            rw [one_mul]; exact Finset.sum_le_sum fun ℓ _ ↦ norm_smoothBump_le_one d r _
        _ = (SL.card : ℝ) := by simp
    rw [show fullGaussMult d isPrime Q r = fun ξ ↦ ∑ θ ∈ unitFracSet d Q,
          arithGaussAt d isPrime θ *
            periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) from
        funext (fullGaussMult_apply d isPrime Q r),
      discMult_finset_sum_mult _ _ (fun θ hθ ↦ (hmb_θ θ hθ).1)
        (fun θ hθ ↦ (hmb_θ θ hθ).2) hf_summ n]
    have hterm : ∀ θ ∈ unitFracSet d Q,
        discMult (fun ξ ↦ arithGaussAt d isPrime θ *
          periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f n =
        ∑' m : Fin d → ℤ, (arithGaussAt d isPrime θ *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (m i : ℂ) * ((θ i : ℝ) : ℂ)) *
          smoothDiscKer d r m) * f (n - m) := fun θ _ ↦ by
      rw [discMult_const_mul_mult, discMult_periodize_smoothBump_eq_conv hr hr4 _ hf n,
        ← tsum_mul_left]
      exact tsum_congr fun m ↦ by ring
    rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum fun θ _ ↦ by
      refine summable_of_ne_finset_zero (s := hf.toFinset.image fun k ↦ n - k) fun m hm ↦ ?_
      have hnot : n - m ∉ f.support := fun hmem ↦ hm (Finset.mem_image.mpr
        ⟨n - m, hf.mem_toFinset.mpr hmem, sub_sub_cancel n m⟩)
      rw [Function.notMem_support.mp hnot, mul_zero]]
    refine tsum_congr fun m ↦ ?_
    dsimp only [W]; rw [Finset.sum_mul, Finset.sum_mul]
  let SQ : Finset ℕ :=
    if isPrime then (Finset.range Q).filter (fun u ↦ Nat.Coprime u Q) else Finset.range Q
  have hSQ_card_pos : 0 < SQ.card := by
    cases isPrime
    · simp [SQ, hQ]
    · have hc : ((Finset.range Q).filter (fun u ↦ Nat.Coprime u Q)).card = Q.totient := by
        rw [Nat.totient_eq_card_coprime]; congr 1; ext u; simp [Nat.coprime_comm]
      simpa [SQ, hc] using Nat.totient_pos.mpr hQ
  have hW_formula : ∀ m : Fin d → ℤ, W m = ((SQ.card : ℂ)⁻¹) * ∑ u ∈ SQ,
      if ∀ j : Fin d, (Q : ℤ) ∣ (m j + (u : ℤ) ^ (j.1 + 1)) then ((Q : ℂ) ^ d) else 0 :=
    fun m ↦ by
      have hgauss : ∀ θ ∈ unitFracSet d Q, arithGaussAt d isPrime θ =
          ((SQ.card : ℂ)⁻¹) * ∑ u ∈ SQ, Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, (((u : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) : ℝ)) := fun θ hθ ↦ by
        have hdvd : qDen θ ∣ Q :=
          qDen_dvd_of_forall_dvd fun i ↦ ((mem_unitFracSet hQ).mp hθ i).2.2
        cases isPrime
        · simpa [SQ] using arithGaussAt_eq_polyGaussSum_of_dvd hQ hdvd
        · have hc : ((Finset.range Q).filter (fun u ↦ Nat.Coprime u Q)).card = Q.totient := by
            rw [Nat.totient_eq_card_coprime]; congr 1; ext u; simp [Nat.coprime_comm]
          simpa [SQ, hc] using arithGaussAt_eq_primeGaussSum_of_dvd hQ hdvd
      dsimp only [W]
      rw [Finset.sum_congr rfl fun θ hθ ↦ by rw [hgauss θ hθ]]
      have hbij : ∑ θ ∈ unitFracSet d Q, (((SQ.card : ℂ)⁻¹) * ∑ u ∈ SQ,
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ j : Fin d, (((u : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) : ℝ))) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (m i : ℂ) * ((θ i : ℝ) : ℂ)) =
          ∑ a : Fin d → Fin Q, (((SQ.card : ℂ)⁻¹) * ∑ u ∈ SQ,
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ j : Fin d, (((u : ℝ) ^ (j.1 + 1)) * (((a j : ℕ) : ℝ) / (Q : ℝ)) : ℝ))) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (m i : ℂ) * ((((a i : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ)) := by
        refine (Finset.sum_bij (fun (a : Fin d → Fin Q) _ i ↦ ((a i : ℕ) : ℚ) / (Q : ℚ))
          ?_ ?_ ?_ ?_).symm
        · intro a _
          exact Finset.mem_image.mpr ⟨fun i ↦ (a i).1,
            Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (a i).2, rfl⟩
        · intro a₁ _ a₂ _ hEq
          funext i
          exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hQpos_q.ne').mp (congrFun hEq i)))
        · intro θ hθ
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hθ
          exact ⟨fun i ↦ ⟨a i, Finset.mem_range.mp (Fintype.mem_piFinset.mp ha i)⟩,
            Finset.mem_univ _, rfl⟩
        · intro a _; simp
      rw [hbij, Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hfactor : ∑ a : Fin d → Fin Q,
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, (((u : ℝ) ^ (j.1 + 1)) * (((a j : ℕ) : ℝ) / (Q : ℝ)) : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (m i : ℂ) * ((((a i : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ)) =
          ∏ j : Fin d, ∑ t : Fin Q, Complex.exp (2 * Real.pi * Complex.I *
            ((m j + (u : ℤ) ^ (j.1 + 1) : ℤ) : ℂ) * ((t : ℕ) : ℂ) / (Q : ℂ)) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Complex.exp_add, ← Complex.exp_sum]
        congr 1
        rw [← mul_add, Complex.ofReal_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; ring
      rw [hfactor]
      simp_rw [sum_roots_of_unity hQ]
      by_cases hall : ∀ j : Fin d, (Q : ℤ) ∣ (m j + (u : ℤ) ^ (j.1 + 1))
      · simp [hall]
      · simp only [hall, ↓reduceIte]
        push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  have hW_per : ∀ (r₀ : Fin d → Fin Q) (b : Fin d → ℤ),
      W (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)) = W (fun i ↦ (r₀ i : ℤ)) :=
    fun r₀ b ↦ by
    rw [hW_formula, hW_formula]; congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hiff :
        (∀ j : Fin d,
          (Q : ℤ) ∣ ((Q : ℤ) * b j + (r₀ j : ℤ) + (u : ℤ) ^ (j.1 + 1))) ↔
        ∀ j : Fin d, (Q : ℤ) ∣ ((r₀ j : ℤ) + (u : ℤ) ^ (j.1 + 1)) :=
      forall_congr' fun j ↦ by rw [add_assoc, Int.dvd_add_right (dvd_mul_right _ _)]
    simp only [hiff]
  have hW_sum_norm : ∑ r₀ : Fin d → Fin Q, ‖W (fun i ↦ (r₀ i : ℤ))‖ₑ =
      ENNReal.ofReal ((Q : ℝ) ^ d) := by
    have hW_norm : ∀ r₀ : Fin d → Fin Q, ‖W (fun i ↦ (r₀ i : ℤ))‖ =
        ((SQ.card : ℝ)⁻¹) * ∑ u ∈ SQ,
          if ∀ j : Fin d, (Q : ℤ) ∣ ((r₀ j : ℤ) + (u : ℤ) ^ (j.1 + 1))
          then (Q : ℝ) ^ d else 0 := fun r₀ ↦ by
      rw [hW_formula]
      have hreal : ((SQ.card : ℂ)⁻¹) * (∑ u ∈ SQ,
          if ∀ j : Fin d, (Q : ℤ) ∣ ((r₀ j : ℤ) + (u : ℤ) ^ (j.1 + 1))
          then ((Q : ℂ) ^ d) else 0) =
          ((((SQ.card : ℝ)⁻¹) * ∑ u ∈ SQ,
            if ∀ j : Fin d, (Q : ℤ) ∣ ((r₀ j : ℤ) + (u : ℤ) ^ (j.1 + 1))
            then (Q : ℝ) ^ d else 0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs
        · rw [Complex.ofReal_pow, Complex.ofReal_natCast]
        · rw [Complex.ofReal_zero]
      have hnn : 0 ≤ ((SQ.card : ℝ)⁻¹) * ∑ u ∈ SQ,
          if ∀ j : Fin d, (Q : ℤ) ∣ ((r₀ j : ℤ) + (u : ℤ) ^ (j.1 + 1))
          then (Q : ℝ) ^ d else 0 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun u _ ↦ by
            split_ifs
            · exact pow_nonneg (Nat.cast_nonneg _) _
            · exact le_rfl)
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
    have hsumR :
        ∑ r₀ : Fin d → Fin Q, ‖W (fun i ↦ (r₀ i : ℤ))‖ = (Q : ℝ) ^ d := by
      simp_rw [hW_norm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ u ∈ SQ, (∑ r₀ : Fin d → Fin Q,
          if ∀ j : Fin d, (Q : ℤ) ∣ ((r₀ j : ℤ) + (u : ℤ) ^ (j.1 + 1))
          then (Q : ℝ) ^ d else 0) = (Q : ℝ) ^ d := fun u _ ↦ by
        let r_u : Fin d → Fin Q := fun j ↦ ⟨((-(u : ℤ) ^ (j.1 + 1)) % (Q : ℤ)).toNat, by
          have h1 := Int.emod_nonneg (-(u : ℤ) ^ (j.1 + 1)) (Int.natCast_ne_zero.mpr hQ.ne')
          have h2 := Int.emod_lt_of_pos (-(u : ℤ) ^ (j.1 + 1)) (Int.natCast_pos.mpr hQ)
          omega⟩
        rw [Finset.sum_eq_single r_u]
        · have hall : ∀ j : Fin d,
              (Q : ℤ) ∣ ((r_u j : ℤ) + (u : ℤ) ^ (j.1 + 1)) := fun j ↦ by
            have hcast : (r_u j : ℤ) = (-(u : ℤ) ^ (j.1 + 1)) % (Q : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne'))
            rw [hcast]
            refine ⟨-((-(u : ℤ) ^ (j.1 + 1)) / (Q : ℤ)), ?_⟩
            linarith [Int.emod_add_mul_ediv (-(u : ℤ) ^ (j.1 + 1)) (Q : ℤ)]
          simp [hall]
        · intro r₀ _ hne
          have hnot : ¬ ∀ j : Fin d, (Q : ℤ) ∣ ((r₀ j : ℤ) + (u : ℤ) ^ (j.1 + 1)) := by
            intro hall; apply hne; funext j; apply Fin.ext
            have h1 : (r₀ j : ℤ) % (Q : ℤ) = (-(u : ℤ) ^ (j.1 + 1)) % (Q : ℤ) := by
              obtain ⟨c, hc⟩ := hall j
              have heq : (r₀ j : ℤ) = (Q : ℤ) * c + (-(u : ℤ) ^ (j.1 + 1)) := by linarith
              rw [heq, Int.mul_add_emod_self_left]
            have h2 : (r₀ j : ℤ) % (Q : ℤ) = (r₀ j : ℤ) :=
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (r₀ j).2)
            have h3 : (r_u j : ℤ) = (-(u : ℤ) ^ (j.1 + 1)) % (Q : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne'))
            have h4 : (r₀ j : ℤ) = (r_u j : ℤ) := by linarith
            exact_mod_cast h4
          simp [hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hSQ_card_pos.ne'), one_mul]
    rw [← hsumR, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    exact Finset.sum_congr rfl fun r₀ _ ↦ (ofReal_norm _).symm
  let eDiv : (Fin d → ℤ) ≃ (Fin d → Fin Q) × (Fin d → ℤ) :=
    { toFun := fun m ↦ (fun i ↦ ⟨(m i % (Q : ℤ)).toNat, by
        have h1 := Int.emod_nonneg (m i) (Int.natCast_ne_zero.mpr hQ.ne')
        have h2 := Int.emod_lt_of_pos (m i) (Int.natCast_pos.mpr hQ)
        omega⟩, fun i ↦ m i / (Q : ℤ))
      invFun := fun ⟨r₀, b⟩ i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)
      left_inv := fun m ↦ funext fun i ↦ by
        dsimp only
        rw [Int.toNat_of_nonneg (Int.emod_nonneg (m i) (Int.natCast_ne_zero.mpr hQ.ne'))]
        exact Int.mul_ediv_add_emod (m i) (Q : ℤ)
      right_inv := fun ⟨r₀, b⟩ ↦ Prod.ext
        (funext fun i ↦ Fin.ext <| by
          dsimp only
          rw [Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (r₀ i).2),
            Int.toNat_natCast])
        (funext fun i ↦ by
          dsimp only
          rw [Int.mul_add_ediv_left _ _ (Int.natCast_ne_zero.mpr hQ.ne'),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (r₀ i).2), add_zero]) }
  have hker_r0 : ∀ r₀ : Fin d → Fin Q,
      ∑' b : Fin d → ℤ,
          ‖smoothDiscKer d r (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))‖ₑ ≤
        ENNReal.ofReal (((Q : ℝ) ^ d)⁻¹) * ENNReal.ofReal (C1 ^ d) := fun r₀ ↦ by
    have hlam0 : 0 < 4 * r * (Q : ℝ) := by positivity
    have hlam1 : 4 * r * (Q : ℝ) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Q : ℝ))).mp hrQ
      linarith
    let G : Fin d → ℤ → ℝ≥0∞ := fun i n ↦ ENNReal.ofReal ((4 * r * (Q : ℝ)) *
      ‖smoothKernel1D ((4 * r * (Q : ℝ)) * ((n : ℝ) - (-((r₀ i : ℝ) / (Q : ℝ)))))‖)
    have hterm : ∀ b : Fin d → ℤ,
        ‖smoothDiscKer d r (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))‖ₑ =
          ENNReal.ofReal (((Q : ℝ) ^ d)⁻¹) * ∏ i : Fin d, G i (b i) := fun b ↦ by
      rw [← ofReal_norm, smoothDiscKer_def, norm_prod,
        ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show ((Q : ℝ) ^ d)⁻¹ = ∏ _i : Fin d, (Q : ℝ)⁻¹ by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * r)]
      have harg : 4 * r * (((Q : ℤ) * b i + (r₀ i : ℤ) : ℤ) : ℝ) =
          4 * r * (Q : ℝ) * ((b i : ℝ) - (-((r₀ i : ℝ) / (Q : ℝ)))) := by
        push_cast; field_simp [hQpos.ne']; ring
      rw [harg]; field_simp [hQpos.ne']
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, tsum_prod_pi G]
    gcongr
    calc ∏ i : Fin d, ∑' n : ℤ, G i n
        ≤ ∏ _i : Fin d, ENNReal.ofReal C1 :=
          Finset.prod_le_prod fun i _ ↦ hC1 hlam0 hlam1 (-((r₀ i : ℝ) / (Q : ℝ)))
      _ = ENNReal.ofReal (C1 ^ d) := by simp [ENNReal.ofReal_pow hC1_nn]
  have hl1 : ∑' m : Fin d → ℤ, ‖W m * smoothDiscKer d r m‖ₑ ≤ (Cnn : ℝ≥0∞) := by
    rw [← eDiv.symm.tsum_eq, tsum_prod', tsum_fintype]
    calc ∑ r₀ : Fin d → Fin Q, ∑' b : Fin d → ℤ,
            ‖W (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)) *
              smoothDiscKer d r (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))‖ₑ
        = ∑ r₀ : Fin d → Fin Q, ‖W (fun i ↦ (r₀ i : ℤ))‖ₑ *
            ∑' b : Fin d → ℤ,
              ‖smoothDiscKer d r (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))‖ₑ := by
          refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
          simp_rw [eNorm_mul, hW_per r₀]; exact ENNReal.tsum_mul_left
      _ ≤ ∑ r₀ : Fin d → Fin Q, ‖W (fun i ↦ (r₀ i : ℤ))‖ₑ *
            (ENNReal.ofReal (((Q : ℝ) ^ d)⁻¹) * ENNReal.ofReal (C1 ^ d)) :=
          Finset.sum_le_sum fun r₀ _ ↦ mul_le_mul_right (hker_r0 r₀) _
      _ = ENNReal.ofReal ((Q : ℝ) ^ d) *
            (ENNReal.ofReal (((Q : ℝ) ^ d)⁻¹) * ENNReal.ofReal (C1 ^ d)) := by
          rw [← Finset.sum_mul, hW_sum_norm]
      _ = ENNReal.ofReal (C1 ^ d) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_inv_cancel₀ (pow_pos hQpos d).ne', ENNReal.ofReal_one, one_mul]
      _ ≤ (Cnn : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (⟨C1, hC1_nn⟩ ^ d : ℝ≥0) ≤ Cnn := le_max_left _ _
          exact_mod_cast h1
  rw [hconv]
  exact (eLpNorm_discConv_le' hp hpt _ hf).trans (mul_le_mul_left hl1 _)

end MeasureTheory.PrimeGaussSplit
