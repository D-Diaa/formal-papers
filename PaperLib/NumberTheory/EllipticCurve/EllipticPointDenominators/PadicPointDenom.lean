module

public import PaperLib.NumberTheory.EllipticCurve.EllipticPointDenominators.Basic

import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# `p`-Adic Valuation and Reduction-Kernel Filtration of Elliptic Point Denominators

For an integral Weierstrass curve `E : WeierstrassCurve ℤ`, this module connects the `p`-adic
valuation `padicValNat p (pointDenom E Q)` of rational point denominators to the local kernel of
reduction at `(p)` and homogenized division polynomials:

1. **Kernel of reduction and prime divisibility**: pulling back the kernel of the `p`-adic
   nonsingular reduction homomorphism on `E(ℚ)` shows that `{Q | Q = 0 ∨ p ∣ pointDenom E Q}` is
   an additive subgroup of `(E.baseChange ℚ).toAffine.Point`.
2. **Prime-to-`p` invariance and `p`-multiple valuation steps**: multiplying a point `M` with
   `p ∣ pointDenom E M` by `q ≥ 1` with `p ∤ q` preserves `padicValNat p (pointDenom E ·)`, while
   multiplying by `p` increments `padicValNat p (pointDenom E ·)` by `1` whenever `p ≥ 3` or
   `2 ≤ padicValNat p (pointDenom E M)` (and yields `≥ 2` at `p = 2` when `2 • M ≠ 0`).
3. **Rank of apparition and non-primitive divisibility bound**: for a non-torsion point `P`, every
   prime `p` dividing some `pointDenom E (m • P)` has a unique minimal positive rank of apparition
   `r_p`, yielding the divisibility bound
   `pointDenom E (n • P) ∣ D₀ * ∏ q ∈ n.primeFactors, (q * pointDenom E ((n / q) • P))`
   whenever `n ≥ 2` and `pointDenom E (n • P)` has no primitive prime divisor.

## Main declarations

- `PaperLib.WeierstrassCurve.padicValNat_pointDenom_nsmul_eq_of_not_dvd`: prime-to-`p` valuation
  preservation along multiples.
- `PaperLib.WeierstrassCurve.padicValNat_pointDenom_prime_nsmul_eq_succ`: exact `+ 1` valuation
  jump under multiplication by `p` when `3 ≤ p` or `2 ≤ padicValNat p (pointDenom E M)`.
- `PaperLib.WeierstrassCurve.two_le_padicValNat_pointDenom_two_nsmul`: lower bound
  `2 ≤ v_2(z(2 M))` when `2 ∣ z(M)` and `2 • M ≠ 0`.
- `PaperLib.WeierstrassCurve.exists_rankOfApparition_pointDenom`: existence and uniqueness of the
  rank of apparition `r_p` of a prime `p` dividing `pointDenom E (m • P)`.
- `PaperLib.WeierstrassCurve.pointDenom_nsmul_dvd_of_no_primitive_prime_divisor`: key divisibility
  bound when `pointDenom E (n • P)` lacks a primitive prime divisor.
-/

public section

open IsDedekindDomain Polynomial
open scoped WithZero

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

/-! ### 1. Local Reduction Kernel and Prime-Denominator Subgroup -/

section LocalReductionSetup

private def primeHeightOneSpec {p : ℕ} (hp : p.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  ne_bot := by simp [hp.ne_zero]

private lemma mem_primeHeightOneSpec_iff {p : ℕ} (hp : p.Prime) (a : ℤ) :
    a ∈ (primeHeightOneSpec hp).asIdeal ↔ (p : ℤ) ∣ a :=
  Ideal.mem_span_singleton

private noncomputable local instance instDecidableEqResidueFieldPrimeHeightOneSpec
    {p : ℕ} (hp : p.Prime) :
    DecidableEq (IsLocalRing.ResidueField
      ((primeHeightOneSpec hp).valuation ℚ).valuationSubring) :=
  Classical.decEq _

private local instance instIsIntegralPrimeHeightOneSpec (E : WeierstrassCurve ℤ)
    {p : ℕ} (hp : p.Prime) :
    WeierstrassCurve.IsIntegral ((primeHeightOneSpec hp).valuation ℚ).valuationSubring
      (E.baseChange ℚ) :=
  isIntegral_of_exists_lift _
    ⟨⟨algebraMap ℤ ℚ E.a₁, (primeHeightOneSpec hp).valuation_le_one E.a₁⟩, rfl⟩
    ⟨⟨algebraMap ℤ ℚ E.a₂, (primeHeightOneSpec hp).valuation_le_one E.a₂⟩, rfl⟩
    ⟨⟨algebraMap ℤ ℚ E.a₃, (primeHeightOneSpec hp).valuation_le_one E.a₃⟩, rfl⟩
    ⟨⟨algebraMap ℤ ℚ E.a₄, (primeHeightOneSpec hp).valuation_le_one E.a₄⟩, rfl⟩
    ⟨⟨algebraMap ℤ ℚ E.a₆, (primeHeightOneSpec hp).valuation_le_one E.a₆⟩, rfl⟩

private lemma one_lt_valuation_xCoord_iff_prime_dvd (E : WeierstrassCurve ℤ)
    {p : ℕ} (hp : p.Prime) {Q : (E.baseChange ℚ).toAffine.Point} (hQ : Q ≠ 0) :
    1 < (primeHeightOneSpec hp).valuation ℚ Q.xCoord ↔ p ∣ pointDenom E Q := by
  let v := primeHeightOneSpec hp
  obtain ⟨hns, hQ_some⟩ := eq_some_pointNumX_div_pointDenom_sq_cube E hQ
  set X : ℤ := pointNumX E Q
  set d : ℕ := pointDenom E Q
  have hd_pos : 0 < d := pointDenom_pos E Q
  have hcopX : X.natAbs.Coprime d := coprime_pointNumX_pointDenom E Q
  have hxQ : Q.xCoord = algebraMap ℤ ℚ X / algebraMap ℤ ℚ (d : ℤ) ^ 2 := by
    conv_lhs => rw [hQ_some, Affine.Point.xCoord_some]
    simp [algebraMap_int_eq, X, d]
  rw [hxQ, map_div₀, map_pow]
  constructor
  · intro hgt
    by_contra hnot
    have hd_not_mem : (d : ℤ) ∉ v.asIdeal := by
      rw [mem_primeHeightOneSpec_iff hp]
      exact fun hdvd ↦ hnot (Int.natCast_dvd_natCast.mp hdvd)
    have hvd : v.valuation ℚ (algebraMap ℤ ℚ (d : ℤ)) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff_mem_primeCompl]
      exact hd_not_mem
    rw [hvd, one_pow, div_one] at hgt
    exact absurd hgt (not_lt_of_ge (v.valuation_le_one X))
  · intro hpdvd
    have hp_not_X : ¬ (p : ℤ) ∣ X := fun hpX ↦
      hp.not_dvd_one (hcopX ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpX) hpdvd)
    have hX_not_mem : X ∉ v.asIdeal := by
      rw [mem_primeHeightOneSpec_iff hp]
      exact hp_not_X
    have hvX : v.valuation ℚ (algebraMap ℤ ℚ X) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff_mem_primeCompl]
      exact hX_not_mem
    have hd_dvd : v.asIdeal ^ 1 ∣ Ideal.span {(d : ℤ)} := by
      rw [pow_one, Ideal.dvd_span_singleton, mem_primeHeightOneSpec_iff hp]
      exact Int.natCast_dvd_natCast.mpr hpdvd
    have hvd_le : v.valuation ℚ (algebraMap ℤ ℚ (d : ℤ)) ≤ WithZero.exp (-1) := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact (v.intValuation_le_pow_iff_dvd (d : ℤ) 1).mpr hd_dvd
    have hvd_lt : v.valuation ℚ (algebraMap ℤ ℚ (d : ℤ)) < 1 :=
      hvd_le.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hd_ne_q : algebraMap ℤ ℚ (d : ℤ) ≠ 0 := by
      simp [hd_pos.ne']
    have hvd_pos : 0 < v.valuation ℚ (algebraMap ℤ ℚ (d : ℤ)) :=
      zero_lt_iff.mpr ((v.valuation ℚ).ne_zero_iff.mpr hd_ne_q)
    have hpow_lt : v.valuation ℚ (algebraMap ℤ ℚ (d : ℤ)) ^ 2 < 1 := by
      rw [sq]
      calc v.valuation ℚ (algebraMap ℤ ℚ (d : ℤ)) * v.valuation ℚ (algebraMap ℤ ℚ (d : ℤ))
          < 1 * v.valuation ℚ (algebraMap ℤ ℚ (d : ℤ)) :=
            mul_lt_mul_of_pos_right hvd_lt hvd_pos
        _ = v.valuation ℚ (algebraMap ℤ ℚ (d : ℤ)) := one_mul _
        _ < 1 := hvd_lt
    rw [hvX, one_div]
    exact (one_lt_inv₀ (pow_pos hvd_pos 2)).mpr hpow_lt

private noncomputable def primeDenomSubgroup (E : WeierstrassCurve ℤ)
    {p : ℕ} (hp : p.Prime) :
    AddSubgroup (E.baseChange ℚ).toAffine.Point :=
  let w := (primeHeightOneSpec hp).valuation ℚ
  let W := (E.baseChange ℚ).toAffine
  (W.nonsingularReductionHom w).ker.map (W.nonsingularReduction w).subtype

private lemma mem_primeDenomSubgroup_iff (E : WeierstrassCurve ℤ)
    {p : ℕ} (hp : p.Prime) (Q : (E.baseChange ℚ).toAffine.Point) :
    Q ∈ primeDenomSubgroup E hp ↔ Q = 0 ∨ p ∣ pointDenom E Q := by
  let w := (primeHeightOneSpec hp).valuation ℚ
  let W := (E.baseChange ℚ).toAffine
  have hmem_pole : Q ∈ primeDenomSubgroup E hp ↔ Q = 0 ∨ 1 < w Q.xCoord := by
    constructor
    · rintro ⟨⟨Q, hQ₀⟩, hker, rfl⟩
      exact (W.mem_ker_nonsingularReductionHom_iff w ⟨Q, hQ₀⟩).mp hker
    · rintro (rfl | hx)
      · exact (primeDenomSubgroup E hp).zero_mem
      · have hQ₀ : Q ∈ W.nonsingularReduction w := W.mem_nonsingularReduction_of_one_lt w hx
        exact ⟨⟨Q, hQ₀⟩, (W.mem_ker_nonsingularReductionHom_iff w ⟨Q, hQ₀⟩).mpr (.inr hx), rfl⟩
  rw [hmem_pole]
  by_cases hQ : Q = 0
  · subst hQ
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩
  · rw [or_iff_right hQ, or_iff_right hQ]
    exact one_lt_valuation_xCoord_iff_prime_dvd E hp hQ

end LocalReductionSetup

/-! ### 2. Homogenized Division Polynomials and `p`-Adic Valuation Steps -/

section PadicValuationSteps

private lemma pow_padicValNat_dvd_self (p n : ℕ) :
    p ^ padicValNat p n ∣ n :=
  ⟨n.divMaxPow p, by rw [mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat p n).symm⟩

private lemma padicValNat_eq_iff_pow_dvd {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    padicValNat p n = k ↔ p ^ k ∣ n ∧ ¬ p ^ (k + 1) ∣ n := by
  rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn,
    Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn, ← Nat.padicValNat_def]
  omega

private lemma padicValNat_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) :
    padicValNat p n = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd h

private lemma padicValNat_mul_of_ne_zero {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [padicValNat_eq_iff_pow_dvd hp (mul_ne_zero ha hb)]
  refine ⟨?_, ?_⟩
  · rw [pow_add]
    exact mul_dvd_mul (pow_padicValNat_dvd_self p a) (pow_padicValNat_dvd_self p b)
  · intro hdvd
    have hab : p ^ (padicValNat p a + padicValNat p b) * (a.divMaxPow p * b.divMaxPow p) =
        a * b := by
      calc p ^ (padicValNat p a + padicValNat p b) * (a.divMaxPow p * b.divMaxPow p)
          = (a.divMaxPow p * p ^ padicValNat p a) *
              (b.divMaxPow p * p ^ padicValNat p b) := by rw [pow_add]; ring
        _ = a * b := by
            rw [Nat.divMaxPow_mul_pow_padicValNat, Nat.divMaxPow_mul_pow_padicValNat]
    rw [← hab, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpb
    · exact Nat.not_dvd_divMaxPow hp.one_lt ha hpa
    · exact Nat.not_dvd_divMaxPow hp.one_lt hb hpb

private lemma padicValNat_le_of_dvd_of_ne_zero {p a b : ℕ} (hp : p.Prime) (hb : b ≠ 0)
    (hab : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  obtain ⟨c, rfl⟩ := hab
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [padicValNat_mul_of_ne_zero hp ha hc]
  exact Nat.le_add_right _ _

private lemma padicValNat_prime_self {p : ℕ} (hp : p.Prime) : padicValNat p p = 1 := by
  rw [Nat.padicValNat_def]
  exact Nat.multiplicity_self hp.one_lt

private lemma one_le_padicValNat_of_prime_dvd {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0)
    (hpd : p ∣ d) :
    1 ≤ padicValNat p d := by
  simpa only [padicValNat_prime_self hp] using padicValNat_le_of_dvd_of_ne_zero hp hd hpd

private lemma prime_dvd_of_one_le_padicValNat {p d : ℕ} (h : 1 ≤ padicValNat p d) :
    p ∣ d :=
  dvd_trans (by simpa using Nat.pow_dvd_pow p h) (pow_padicValNat_dvd_self p d)

private def homEval (f : ℤ[X]) (m : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), f.coeff i * a ^ i * b ^ (m - i)

private lemma cast_homEval_eq {f : ℤ[X]} {m : ℕ} (hm : f.natDegree ≤ m) (a : ℤ) {b : ℤ}
    (hb : (b : ℚ) ≠ 0) :
    ((homEval f m a b : ℤ) : ℚ) =
      (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) * (b : ℚ) ^ m := by
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree < m + 1 :=
    (natDegree_map_le : (f.map (Int.castRingHom ℚ)).natDegree ≤ f.natDegree).trans_lt
      (Nat.lt_succ_of_le hm)
  rw [eval_eq_sum_range' hdeg, Finset.sum_mul, homEval]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  field_simp
  rw [mul_assoc _ ((b : ℚ) ^ (m - i)), ← pow_add, Nat.sub_add_cancel him]

private lemma homEval_eq_lead_add_mul {f : ℤ[X]} (m : ℕ) (a b : ℤ) :
    ∃ S : ℤ, homEval f m a b = f.coeff m * a ^ m + b * S := by
  rw [homEval, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  refine ⟨∑ i ∈ Finset.range m, f.coeff i * a ^ i * b ^ (m - 1 - i), ?_⟩
  rw [add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hexp : m - i = (m - 1 - i) + 1 := by omega
  rw [hexp, pow_succ]
  ring

private lemma homEval_ΨSq_decomp (E : WeierstrassCurve ℤ) {q : ℕ} (hq : 1 ≤ q) (a b : ℤ) :
    ∃ R : ℤ, homEval (E.ΨSq (q : ℤ)) (q ^ 2) a b =
      b * ((q : ℤ) ^ 2 * a ^ (q ^ 2 - 1) + b * R) := by
  set k : ℕ := q ^ 2 - 1
  have hk1 : k + 1 = q ^ 2 := by
    have hq2 : 1 ≤ q ^ 2 := by nlinarith
    omega
  have hdeg_lt : (E.ΨSq (q : ℤ)).natDegree < k + 1 := by
    have hle := E.natDegree_ΨSq_le (q : ℤ)
    simp only [Int.natAbs_natCast] at hle
    omega
  have hcoeff_k : (E.ΨSq (q : ℤ)).coeff k = (q : ℤ) ^ 2 := by
    have h := E.coeff_ΨSq (q : ℤ)
    simp only [Int.natAbs_natCast, Int.cast_id] at h
    exact h
  rw [← hk1, homEval, Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt hdeg_lt, zero_mul,
    zero_mul, add_zero, Finset.sum_range_succ, hcoeff_k, show k + 1 - k = 1 by omega, pow_one]
  refine ⟨∑ i ∈ Finset.range k, (E.ΨSq (q : ℤ)).coeff i * a ^ i * b ^ (k - 1 - i), ?_⟩
  have hsum : (∑ i ∈ Finset.range k, (E.ΨSq (q : ℤ)).coeff i * a ^ i * b ^ (k + 1 - i)) =
      b * (b * ∑ i ∈ Finset.range k, (E.ΨSq (q : ℤ)).coeff i * a ^ i * b ^ (k - 1 - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hexp : k + 1 - i = (k - 1 - i) + 2 := by omega
    rw [hexp, pow_add, sq]
    ring
  rw [hsum]
  ring

private lemma padicValNat_pointDenom_nsmul_step_eq (E : WeierstrassCurve ℤ)
    {M : (E.baseChange ℚ).toAffine.Point} {p q : ℕ} (hp : p.Prime) (hq : 1 ≤ q)
    (hpd : p ∣ pointDenom E M) (hqM : q • M ≠ 0) :
    ∃ (a R : ℤ), ¬ p ∣ a.natAbs ∧
      let B : ℤ := (q : ℤ) ^ 2 * a ^ (q ^ 2 - 1) + ((pointDenom E M ^ 2 : ℕ) : ℤ) * R
      B ≠ 0 ∧
      homEval (E.ΨSq (q : ℤ)) (q ^ 2) a ((pointDenom E M ^ 2 : ℕ) : ℤ) =
        ((pointDenom E M ^ 2 : ℕ) : ℤ) * B ∧
      2 * padicValNat p (pointDenom E (q • M)) =
        2 * padicValNat p (pointDenom E M) + padicValNat p B.natAbs := by
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [pointDenom_zero E] at hpd
    exact hp.not_dvd_one hpd
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hM0
  obtain ⟨x', y', hns', hqM_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hqM
  set d : ℕ := pointDenom E (.some x y hns)
  set d' : ℕ := pointDenom E (.some x' y' hns')
  have hd_pos : 0 < d := pointDenom_pos E _
  have hd'_pos : 0 < d' := pointDenom_pos E _
  have hd_dvd_d' : d ∣ d' := by
    simpa only [d, d', hqM_eq] using pointDenom_dvd_pointDenom_nsmul E (.some x y hns) q hqM
  have hpd' : p ∣ d' := dvd_trans hpd hd_dvd_d'
  have hcop_xd : x.num.natAbs.Coprime d := (coprime_num_pointRootDen E hns.left).1
  have hcop_x'd' : x'.num.natAbs.Coprime d' := (coprime_num_pointRootDen E hns'.left).1
  have hp_not_x : ¬ p ∣ x.num.natAbs := fun hpx ↦
    hp.not_dvd_one (hcop_xd ▸ Nat.dvd_gcd hpx hpd)
  have hp_not_x' : ¬ p ∣ x'.num.natAbs := fun hpx' ↦
    hp.not_dvd_one (hcop_x'd' ▸ Nat.dvd_gcd hpx' hpd')
  have hx'_num_ne : x'.num.natAbs ≠ 0 := fun h0 ↦ hp_not_x' (h0 ▸ dvd_zero p)
  set b : ℤ := ((d ^ 2 : ℕ) : ℤ)
  have hb_ne_q : (b : ℚ) ≠ 0 := by
    push_cast [b]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne')
  have hzsmul : (q : ℤ) • Affine.Point.some x y hns = Affine.Point.some x' y' hns' := by
    rwa [natCast_zsmul]
  have hid := mul_eval_ΨSq_eq_eval_Φ_of_zsmul (E.baseChange ℚ) hns hns' hzsmul
  rw [_root_.WeierstrassCurve.baseChange, _root_.WeierstrassCurve.map_ΨSq,
    _root_.WeierstrassCurve.map_Φ, algebraMap_int_eq] at hid
  have hx_eq : x = (x.num : ℚ) / (b : ℚ) := by
    have h1 := (eq_num_div_pointRootDen_sq_and_cube E hns.left).1
    push_cast [b, d]
    exact h1
  have hx'_mul : ((d' ^ 2 : ℕ) : ℚ) * x' = (x'.num : ℚ) := by
    have h1 := (eq_num_div_pointRootDen_sq_and_cube E hns'.left).1
    rw [Nat.cast_pow]
    conv_lhs => rw [h1]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd'_pos.ne'))
  have hΨ_deg : (E.ΨSq (q : ℤ)).natDegree ≤ q ^ 2 := by
    have h1 := E.natDegree_ΨSq_le (q : ℤ)
    simp only [Int.natAbs_natCast] at h1
    omega
  have hΦ_deg : (E.Φ (q : ℤ)).natDegree ≤ q ^ 2 := by
    simpa only [Int.natAbs_natCast] using E.natDegree_Φ_le (q : ℤ)
  have hcleared_q :
      (x'.num : ℚ) * ((homEval (E.ΨSq (q : ℤ)) (q ^ 2) x.num b : ℤ) : ℚ) =
        ((d' ^ 2 : ℕ) : ℚ) * ((homEval (E.Φ (q : ℤ)) (q ^ 2) x.num b : ℤ) : ℚ) := by
    rw [cast_homEval_eq hΨ_deg x.num hb_ne_q, cast_homEval_eq hΦ_deg x.num hb_ne_q, ← hx_eq,
      ← hid]
    calc (x'.num : ℚ) * (((E.ΨSq (q : ℤ)).map (Int.castRingHom ℚ)).eval x * (b : ℚ) ^ (q ^ 2))
        = (((d' ^ 2 : ℕ) : ℚ) * x') *
            (((E.ΨSq (q : ℤ)).map (Int.castRingHom ℚ)).eval x * (b : ℚ) ^ (q ^ 2)) := by
          rw [hx'_mul]
      _ = ((d' ^ 2 : ℕ) : ℚ) *
            (x' * ((E.ΨSq (q : ℤ)).map (Int.castRingHom ℚ)).eval x * (b : ℚ) ^ (q ^ 2)) := by
          ring
  have hcleared :
      x'.num * homEval (E.ΨSq (q : ℤ)) (q ^ 2) x.num b =
        ((d' ^ 2 : ℕ) : ℤ) * homEval (E.Φ (q : ℤ)) (q ^ 2) x.num b := by
    exact_mod_cast hcleared_q
  set A : ℤ := homEval (E.Φ (q : ℤ)) (q ^ 2) x.num b
  obtain ⟨S_A, hA_eq⟩ := homEval_eq_lead_add_mul (f := E.Φ (q : ℤ)) (q ^ 2) x.num b
  have hcoeff_Φ : (E.Φ (q : ℤ)).coeff (q ^ 2) = 1 := by
    simpa only [Int.natAbs_natCast] using E.coeff_Φ (q : ℤ)
  rw [hcoeff_Φ, one_mul] at hA_eq
  have hp_not_A : ¬ p ∣ A.natAbs := by
    intro hpA
    obtain ⟨kA, hkA⟩ := Int.ofNat_dvd_left.mpr hpA
    obtain ⟨kd, hkd⟩ := Int.natCast_dvd_natCast.mpr hpd
    have hpx_pow : (p : ℤ) ∣ x.num ^ (q ^ 2) :=
      ⟨kA - (p : ℤ) * kd ^ 2 * S_A, by
        have hsub : x.num ^ (q ^ 2) = A - b * S_A := by linarith [hA_eq]
        rw [hsub, hkA]
        dsimp only [b]
        push_cast
        rw [hkd]
        ring⟩
    have hpx_nat : p ∣ x.num.natAbs ^ (q ^ 2) := by
      simpa only [Int.natAbs_pow] using Int.ofNat_dvd_left.mp hpx_pow
    exact hp_not_x (hp.dvd_of_dvd_pow hpx_nat)
  have hA_ne : A.natAbs ≠ 0 := fun h0 ↦ hp_not_A (h0 ▸ dvd_zero p)
  obtain ⟨R, hW_eq⟩ := homEval_ΨSq_decomp E hq x.num b
  set B : ℤ := (q : ℤ) ^ 2 * x.num ^ (q ^ 2 - 1) + b * R
  have hnat_eq : x'.num.natAbs * (d ^ 2 * B.natAbs) = d' ^ 2 * A.natAbs := by
    have h := congrArg Int.natAbs hcleared
    rw [hW_eq] at h
    simpa only [b, Int.natAbs_mul, Int.natAbs_natCast] using h
  have hB_ne_nat : B.natAbs ≠ 0 := by
    intro hB0
    rw [hB0, mul_zero, mul_zero] at hnat_eq
    exact mul_ne_zero (pow_ne_zero 2 hd'_pos.ne') hA_ne hnat_eq.symm
  have hB_ne : B ≠ 0 := Int.natAbs_ne_zero.mp hB_ne_nat
  refine ⟨x.num, R, hp_not_x, hB_ne, hW_eq, ?_⟩
  rw [hqM_eq]
  have hv_lhs :
      padicValNat p (x'.num.natAbs * (d ^ 2 * B.natAbs)) =
        2 * padicValNat p d + padicValNat p B.natAbs := by
    rw [padicValNat_mul_of_ne_zero hp hx'_num_ne
      (mul_ne_zero (pow_ne_zero 2 hd_pos.ne') hB_ne_nat),
      padicValNat_eq_zero_of_not_dvd hp_not_x', zero_add,
      padicValNat_mul_of_ne_zero hp (pow_ne_zero 2 hd_pos.ne') hB_ne_nat,
      sq, padicValNat_mul_of_ne_zero hp hd_pos.ne' hd_pos.ne', two_mul]
  have hv_rhs : padicValNat p (d' ^ 2 * A.natAbs) = 2 * padicValNat p d' := by
    rw [padicValNat_mul_of_ne_zero hp (pow_ne_zero 2 hd'_pos.ne') hA_ne,
      padicValNat_eq_zero_of_not_dvd hp_not_A, add_zero, sq,
      padicValNat_mul_of_ne_zero hp hd'_pos.ne' hd'_pos.ne', two_mul]
  rw [hnat_eq, hv_rhs] at hv_lhs
  exact hv_lhs

/-- **Prime-to-`p` valuation invariance**: if `p` is prime, `p ∣ pointDenom E M`, `1 ≤ q`,
`¬ p ∣ q`, and `q • M ≠ 0`, then
`padicValNat p (pointDenom E (q • M)) = padicValNat p (pointDenom E M)`. -/
theorem padicValNat_pointDenom_nsmul_eq_of_not_dvd (E : WeierstrassCurve ℤ)
    {M : (E.baseChange ℚ).toAffine.Point} {p q : ℕ} (hp : p.Prime) (hq : 1 ≤ q)
    (hpq : ¬ p ∣ q) (hpd : p ∣ pointDenom E M) (hqM : q • M ≠ 0) :
    padicValNat p (pointDenom E (q • M)) = padicValNat p (pointDenom E M) := by
  obtain ⟨a, R, hp_not_a, hB_ne, -, hv_eq⟩ :=
    padicValNat_pointDenom_nsmul_step_eq E hp hq hpd hqM
  set B : ℤ := (q : ℤ) ^ 2 * a ^ (q ^ 2 - 1) + ((pointDenom E M ^ 2 : ℕ) : ℤ) * R
  have hp_not_B : ¬ p ∣ B.natAbs := by
    intro hpB
    obtain ⟨kB, hkB⟩ := Int.ofNat_dvd_left.mpr hpB
    obtain ⟨kd, hkd⟩ := Int.natCast_dvd_natCast.mpr hpd
    have hp_qa : (p : ℤ) ∣ (q : ℤ) ^ 2 * a ^ (q ^ 2 - 1) :=
      ⟨kB - (p : ℤ) * kd ^ 2 * R, by
        have hsub : (q : ℤ) ^ 2 * a ^ (q ^ 2 - 1) =
            B - ((pointDenom E M ^ 2 : ℕ) : ℤ) * R := by dsimp only [B]; ring
        rw [hsub, hkB]
        push_cast
        rw [hkd]
        ring⟩
    have hp_nat : p ∣ q ^ 2 * a.natAbs ^ (q ^ 2 - 1) := by
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
        Int.ofNat_dvd_left.mp hp_qa
    rcases hp.dvd_mul.mp hp_nat with hpq2 | hpa_pow
    · exact hpq (hp.dvd_of_dvd_pow hpq2)
    · exact hp_not_a (hp.dvd_of_dvd_pow hpa_pow)
  have hvB : padicValNat p B.natAbs = 0 := padicValNat_eq_zero_of_not_dvd hp_not_B
  change 2 * padicValNat p (pointDenom E (q • M)) =
    2 * padicValNat p (pointDenom E M) + padicValNat p B.natAbs at hv_eq
  rw [hvB, add_zero] at hv_eq
  omega

/-- **Exact `+ 1` valuation jump under multiplication by `p`**: if `p` is prime,
`p ∣ pointDenom E M`, `p • M ≠ 0`, and either `3 ≤ p` or `2 ≤ padicValNat p (pointDenom E M)`,
then `padicValNat p (pointDenom E (p • M)) = padicValNat p (pointDenom E M) + 1`. -/
theorem padicValNat_pointDenom_prime_nsmul_eq_succ (E : WeierstrassCurve ℤ)
    {M : (E.baseChange ℚ).toAffine.Point} {p : ℕ} (hp : p.Prime)
    (hpd : p ∣ pointDenom E M) (hpM : p • M ≠ 0)
    (hcond : 3 ≤ p ∨ 2 ≤ padicValNat p (pointDenom E M)) :
    padicValNat p (pointDenom E (p • M)) = padicValNat p (pointDenom E M) + 1 := by
  obtain ⟨a, R, hp_not_a, hB_ne, hW_eq, hv_eq⟩ :=
    padicValNat_pointDenom_nsmul_step_eq E hp hp.pos hpd hpM
  set d : ℕ := pointDenom E M
  have hd_pos : 0 < d := pointDenom_pos E M
  set b : ℤ := ((d ^ 2 : ℕ) : ℤ)
  set B : ℤ := (p : ℤ) ^ 2 * a ^ (p ^ 2 - 1) + b * R
  suffices hvB : padicValNat p B.natAbs = 2 by
    change 2 * padicValNat p (pointDenom E (p • M)) =
      2 * padicValNat p d + padicValNat p B.natAbs at hv_eq
    omega
  rcases hcond with hp3 | hv2
  · have hneven : ¬ Even (p : ℤ) := by
      rintro ⟨k, hk⟩
      have h2p : 2 ∣ p := by omega
      have hp2 : 2 = p := ((Nat.dvd_prime hp).mp h2p).resolve_left (by decide)
      omega
    have hΨSq_eq : E.ΨSq (p : ℤ) = E.preΨ (p : ℤ) ^ 2 := by
      rw [_root_.WeierstrassCurve.ΨSq, ite_eq_right hneven, mul_one]
    set m : ℕ := (p ^ 2 - 1) / 2
    have hm_eq : 2 * m + 1 = p ^ 2 := by
      rcases Nat.even_or_odd' p with ⟨u, rfl | rfl⟩
      · exfalso
        exact hneven ⟨u, by push_cast; ring⟩
      · have hsq1 : (2 * u + 1) ^ 2 = 2 * (2 * u ^ 2 + 2 * u) + 1 := by ring
        have hsq : (2 * u + 1) ^ 2 - 1 = 2 * (2 * u ^ 2 + 2 * u) := by omega
        dsimp only [m]
        rw [hsq, Nat.mul_div_cancel_left _ two_pos]
        ring
    have hpre_deg : (E.preΨ (p : ℤ)).natDegree ≤ m := by
      simpa only [Int.natAbs_natCast, ite_eq_right hneven] using E.natDegree_preΨ_le (p : ℤ)
    have hpre_coeff : (E.preΨ (p : ℤ)).coeff m = (p : ℤ) := by
      have h := E.coeff_preΨ (p : ℤ)
      simp only [Int.natAbs_natCast, ite_eq_right hneven, Int.cast_id] at h
      exact h
    set H : ℤ := homEval (E.preΨ (p : ℤ)) m a b
    have hb_ne_q : (b : ℚ) ≠ 0 := by
      push_cast [b]
      exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hΨ_deg : (E.ΨSq (p : ℤ)).natDegree ≤ p ^ 2 := by
      have h1 := E.natDegree_ΨSq_le (p : ℤ)
      simp only [Int.natAbs_natCast] at h1
      omega
    have hW_H_q : ((homEval (E.ΨSq (p : ℤ)) (p ^ 2) a b : ℤ) : ℚ) =
        (b : ℚ) * (H : ℚ) ^ 2 := by
      rw [cast_homEval_eq hΨ_deg a hb_ne_q, cast_homEval_eq hpre_deg a hb_ne_q, hΨSq_eq,
        Polynomial.map_pow, Polynomial.eval_pow, ← hm_eq, pow_add, pow_one, pow_mul']
      ring
    have hW_H : homEval (E.ΨSq (p : ℤ)) (p ^ 2) a b = b * H ^ 2 := by
      exact_mod_cast hW_H_q
    have hb_ne_z : b ≠ 0 := by
      dsimp only [b]
      exact Int.natCast_ne_zero.mpr (pow_ne_zero 2 hd_pos.ne')
    have hB_H : B = H ^ 2 := mul_left_cancel₀ hb_ne_z (hW_eq.symm.trans hW_H)
    have hH_ne : H.natAbs ≠ 0 := by
      intro hH0
      have hH0' : H = 0 := Int.natAbs_eq_zero.mp hH0
      rw [hH0', zero_pow two_ne_zero] at hB_H
      exact hB_ne hB_H
    obtain ⟨S_H, hH_decomp⟩ := homEval_eq_lead_add_mul (f := E.preΨ (p : ℤ)) m a b
    rw [hpre_coeff] at hH_decomp
    obtain ⟨kd, hkd⟩ := Int.natCast_dvd_natCast.mpr hpd
    have hp_dvd_H : p ∣ H.natAbs := Int.ofNat_dvd_left.mp
      ⟨a ^ m + (p : ℤ) * kd ^ 2 * S_H, by
        have h1 : H = (p : ℤ) * a ^ m + b * S_H := hH_decomp
        rw [h1]
        dsimp only [b]
        push_cast
        rw [hkd]
        ring⟩
    have hp2_not_H : ¬ p ^ 2 ∣ H.natAbs := by
      intro hp2H
      obtain ⟨kH, hkH⟩ := Int.ofNat_dvd_left.mpr hp2H
      have hpa_m : (p : ℤ) ∣ a ^ m :=
        ⟨kH - kd ^ 2 * S_H, by
          have h1 : (p : ℤ) * a ^ m = H - b * S_H := by linarith [hH_decomp]
          have h2 : (p : ℤ) * a ^ m = (p : ℤ) * ((p : ℤ) * (kH - kd ^ 2 * S_H)) := by
            rw [h1, hkH]
            dsimp only [b]
            push_cast
            rw [hkd]
            ring
          exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) h2⟩
      have hpa_nat : p ∣ a.natAbs ^ m := by
        simpa only [Int.natAbs_pow] using Int.ofNat_dvd_left.mp hpa_m
      exact hp_not_a (hp.dvd_of_dvd_pow hpa_nat)
    have hvH : padicValNat p H.natAbs = 1 :=
      (padicValNat_eq_iff_pow_dvd hp hH_ne).mpr ⟨by simpa using hp_dvd_H, hp2_not_H⟩
    have hB_abs : B.natAbs = H.natAbs * H.natAbs := by
      rw [hB_H, sq, Int.natAbs_mul]
    rw [hB_abs, padicValNat_mul_of_ne_zero hp hH_ne hH_ne, hvH]
  · have hp2_dvd_d : p ^ 2 ∣ d :=
      dvd_trans (Nat.pow_dvd_pow p hv2) (pow_padicValNat_dvd_self p d)
    obtain ⟨kd, hkd⟩ := Int.natCast_dvd_natCast.mpr hp2_dvd_d
    push_cast at hkd
    have hp2_dvd_B : p ^ 2 ∣ B.natAbs := Int.ofNat_dvd_left.mp
      ⟨a ^ (p ^ 2 - 1) + (p : ℤ) ^ 2 * kd ^ 2 * R, by
        dsimp only [B, b]
        push_cast
        rw [hkd]
        ring⟩
    have hp3_not_B : ¬ p ^ 3 ∣ B.natAbs := by
      intro hp3B
      obtain ⟨kB, hkB⟩ := Int.ofNat_dvd_left.mpr hp3B
      have hpa_pow : (p : ℤ) ∣ a ^ (p ^ 2 - 1) :=
        ⟨kB - (p : ℤ) * kd ^ 2 * R, by
          have h1 : (p : ℤ) ^ 2 * a ^ (p ^ 2 - 1) =
              (p : ℤ) ^ 2 * ((p : ℤ) * (kB - (p : ℤ) * kd ^ 2 * R)) := by
            have hsub : (p : ℤ) ^ 2 * a ^ (p ^ 2 - 1) = B - b * R := by dsimp only [B]; ring
            rw [hsub, hkB]
            dsimp only [b]
            push_cast
            rw [hkd]
            ring
          exact mul_left_cancel₀ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)) h1⟩
      have hpa_nat : p ∣ a.natAbs ^ (p ^ 2 - 1) := by
        simpa only [Int.natAbs_pow] using Int.ofNat_dvd_left.mp hpa_pow
      exact hp_not_a (hp.dvd_of_dvd_pow hpa_nat)
    exact (padicValNat_eq_iff_pow_dvd hp (Int.natAbs_ne_zero.mpr hB_ne)).mpr ⟨hp2_dvd_B, hp3_not_B⟩

/-- **Lower bound at `p = 2`**: if `2 ∣ pointDenom E M` and `2 • M ≠ 0`, then
`2 ≤ padicValNat 2 (pointDenom E (2 • M))`. -/
theorem two_le_padicValNat_pointDenom_two_nsmul (E : WeierstrassCurve ℤ)
    {M : (E.baseChange ℚ).toAffine.Point} (h2d : 2 ∣ pointDenom E M)
    (h2M : (2 : ℕ) • M ≠ 0) :
    2 ≤ padicValNat 2 (pointDenom E ((2 : ℕ) • M)) := by
  obtain ⟨a, R, -, hB_ne, -, hv_eq⟩ :=
    padicValNat_pointDenom_nsmul_step_eq E Nat.prime_two (by decide : 1 ≤ 2) h2d h2M
  set d : ℕ := pointDenom E M
  have hd_ne : d ≠ 0 := (pointDenom_pos E M).ne'
  set B : ℤ := (2 : ℤ) ^ 2 * a ^ (2 ^ 2 - 1) + ((d ^ 2 : ℕ) : ℤ) * R
  obtain ⟨kd, hkd⟩ := Int.natCast_dvd_natCast.mpr h2d
  have h4_dvd_B : 2 ^ 2 ∣ B.natAbs := Int.ofNat_dvd_left.mp
    ⟨a ^ 3 + kd ^ 2 * R, by
      dsimp only [B]
      push_cast
      rw [hkd]
      ring⟩
  have hvB_ge : 2 ≤ padicValNat 2 B.natAbs := by
    have h22 : padicValNat 2 (2 ^ 2) = 2 :=
      (padicValNat_eq_iff_pow_dvd Nat.prime_two (by decide)).mpr ⟨dvd_rfl, by decide⟩
    conv_lhs => rw [← h22]
    exact padicValNat_le_of_dvd_of_ne_zero Nat.prime_two (Int.natAbs_ne_zero.mpr hB_ne) h4_dvd_B
  have hvd_ge : 1 ≤ padicValNat 2 d := one_le_padicValNat_of_prime_dvd Nat.prime_two hd_ne h2d
  change 2 * padicValNat 2 (pointDenom E ((2 : ℕ) • M)) =
    2 * padicValNat 2 d + padicValNat 2 B.natAbs at hv_eq
  omega

private lemma padicValNat_pointDenom_mul_nsmul_eq (E : WeierstrassCurve ℤ)
    {M : (E.baseChange ℚ).toAffine.Point} {p : ℕ} (hp : p.Prime)
    (hpd : p ∣ pointDenom E M) (hcond : 3 ≤ p ∨ 2 ≤ padicValNat p (pointDenom E M)) :
    ∀ {k : ℕ}, 1 ≤ k → k • M ≠ 0 →
      padicValNat p (pointDenom E (k • M)) =
        padicValNat p (pointDenom E M) + padicValNat p k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1 hkM
    by_cases hpk : p ∣ k
    · obtain ⟨k', rfl⟩ := hpk
      have hk'_pos : 1 ≤ k' := by
        by_contra h0
        have hk'0 : k' = 0 := by omega
        rw [hk'0, mul_zero] at hk1
        omega
      have hk'_lt : k' < p * k' := lt_mul_of_one_lt_left hk'_pos hp.one_lt
      have hk'M_ne : k' • M ≠ 0 := fun h0 ↦ by
        apply hkM
        rw [mul_nsmul', h0, nsmul_zero]
      have h_ih := ih k' hk'_lt hk'_pos hk'M_ne
      have hpd_k' : p ∣ pointDenom E (k' • M) :=
        dvd_trans hpd (pointDenom_dvd_pointDenom_nsmul E M k' hk'M_ne)
      have hcond_k' : 3 ≤ p ∨ 2 ≤ padicValNat p (pointDenom E (k' • M)) := by
        rcases hcond with hp3 | hv2
        · exact Or.inl hp3
        · exact Or.inr (by omega)
      have hp_step := padicValNat_pointDenom_prime_nsmul_eq_succ E hp hpd_k'
        (by rwa [← mul_nsmul']) hcond_k'
      rw [mul_nsmul', hp_step, h_ih, padicValNat_mul_of_ne_zero hp hp.ne_zero (by omega),
        padicValNat_prime_self hp]
      omega
    · rw [padicValNat_pointDenom_nsmul_eq_of_not_dvd E hp hk1 hpk hpd hkM,
        padicValNat_eq_zero_of_not_dvd hpk, add_zero]

end PadicValuationSteps

/-! ### 3. Rank of Apparition and Non-Primitive Divisibility Bound -/

section RankOfApparitionAndDivisibility

private lemma nsmul_ne_zero_of_not_isOfFinAddOrder {G : Type*} [AddCommGroup G] {P : G}
    (hP : ¬ IsOfFinAddOrder P) {m : ℕ} (hm : 1 ≤ m) :
    m • P ≠ 0 := fun h0 ↦
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, h0⟩)

/-- **Existence and uniqueness of the rank of apparition**: for a non-torsion rational point `P` on
`E : WeierstrassCurve ℤ` and a prime `p` dividing `pointDenom E (m₀ • P)` for some `m₀ ≥ 1`, there
exists a unique `r ≥ 1` such that `p ∣ pointDenom E (m • P) ↔ r ∣ m` for every `m ≥ 1`. -/
theorem exists_rankOfApparition_pointDenom (E : WeierstrassCurve ℤ)
    {p : ℕ} (hp : p.Prime) (P : (E.baseChange ℚ).toAffine.Point) (hP : ¬ IsOfFinAddOrder P)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hpm₀ : p ∣ pointDenom E (m₀ • P)) :
    ∃! r : ℕ, 1 ≤ r ∧ ∀ m : ℕ, 1 ≤ m → (p ∣ pointDenom E (m • P) ↔ r ∣ m) := by
  classical
  have hex : ∃ r : ℕ, 1 ≤ r ∧ p ∣ pointDenom E (r • P) := ⟨m₀, hm₀, hpm₀⟩
  let r : ℕ := Nat.find hex
  have hr_spec : 1 ≤ r ∧ p ∣ pointDenom E (r • P) := Nat.find_spec hex
  have hr_iff : ∀ m : ℕ, 1 ≤ m → (p ∣ pointDenom E (m • P) ↔ r ∣ m) := by
    intro m hm1
    constructor
    · intro hpm
      let rem : ℕ := m % r
      have hdiv_mod : r * (m / r) + rem = m := Nat.div_add_mod m r
      by_contra hnot_dvd
      have hrem_ne : rem ≠ 0 := fun h0 ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
      have hrem_pos : 1 ≤ rem := Nat.pos_of_ne_zero hrem_ne
      have hrem_lt : rem < r := Nat.mod_lt m hr_spec.1
      let H := primeDenomSubgroup E hp
      have hm_mem : m • P ∈ H := (mem_primeDenomSubgroup_iff E hp _).mpr (Or.inr hpm)
      have hr_mem : r • P ∈ H := (mem_primeDenomSubgroup_iff E hp _).mpr (Or.inr hr_spec.2)
      have hq_mem : (r * (m / r)) • P ∈ H := by
        rw [mul_nsmul]
        exact H.nsmul_mem hr_mem (m / r)
      have hrem_mem : rem • P ∈ H := by
        have hadd : (r * (m / r)) • P + rem • P = m • P := by
          rw [← add_nsmul, hdiv_mod]
        have hsub : m • P - (r * (m / r)) • P = rem • P := by
          rw [← hadd, add_sub_cancel_left]
        rw [← hsub]
        exact H.sub_mem hm_mem hq_mem
      have hremP_ne : rem • P ≠ 0 := nsmul_ne_zero_of_not_isOfFinAddOrder hP hrem_pos
      have hp_rem : p ∣ pointDenom E (rem • P) :=
        ((mem_primeDenomSubgroup_iff E hp _).mp hrem_mem).resolve_left hremP_ne
      exact Nat.find_min hex hrem_lt ⟨hrem_pos, hp_rem⟩
    · intro hrm
      exact dvd_trans hr_spec.2
        (pointDenom_nsmul_dvd_of_dvd E P hrm (nsmul_ne_zero_of_not_isOfFinAddOrder hP hm1))
  refine ⟨r, ⟨hr_spec.1, hr_iff⟩, fun r' ⟨hr'1, hr'_iff⟩ ↦ ?_⟩
  have hdvd1 : r ∣ r' := (hr_iff r' hr'1).mp ((hr'_iff r' hr'1).mpr dvd_rfl)
  have hdvd2 : r' ∣ r := (hr'_iff r hr_spec.1).mp ((hr_iff r hr_spec.1).mpr dvd_rfl)
  exact Nat.dvd_antisymm hdvd2 hdvd1

private lemma dvd_of_forall_prime_padicValNat_le {a b : ℕ} (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → padicValNat p a ≤ padicValNat p b) :
    a ∣ b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha1 : a = 1
    · rw [ha1]
      exact one_dvd b
    · have ha_ne : a ≠ 0 := ha.ne'
      let p : ℕ := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      have hpa : p ∣ a := Nat.minFac_dvd a
      let e : ℕ := padicValNat p a
      have he_pos : 1 ≤ e := one_le_padicValNat_of_prime_dvd hp ha_ne hpa
      let a' : ℕ := a.divMaxPow p
      have ha_eq : a' * p ^ e = a := Nat.divMaxPow_mul_pow_padicValNat p a
      have ha'_pos : 0 < a' := by
        by_contra h0
        have ha'0 : a' = 0 := by omega
        rw [ha'0, zero_mul] at ha_eq
        omega
      have hp_pow_gt1 : 1 < p ^ e :=
        lt_of_lt_of_le hp.one_lt (by simpa using Nat.pow_le_pow_right hp.pos he_pos)
      have ha'_lt : a' < a := by
        rw [← ha_eq]
        exact lt_mul_of_one_lt_right ha'_pos hp_pow_gt1
      have hp_not_a' : ¬ p ∣ a' := Nat.not_dvd_divMaxPow hp.one_lt ha_ne
      have ha'_dvd_b : a' ∣ b := by
        refine ih a' ha'_lt ha'_pos fun q hq hqa' ↦ ?_
        have hqa : q ∣ a := dvd_trans hqa' ⟨p ^ e, ha_eq.symm⟩
        exact (padicValNat_le_of_dvd_of_ne_zero hq ha_ne ⟨p ^ e, ha_eq.symm⟩).trans (h q hq hqa)
      have hpe_dvd_b : p ^ e ∣ b :=
        dvd_trans (Nat.pow_dvd_pow p (h p hp hpa)) (pow_padicValNat_dvd_self p b)
      have hcop : a'.Coprime (p ^ e) :=
        (hp.coprime_iff_not_dvd.mpr hp_not_a').symm.pow_right e
      rw [← ha_eq]
      exact hcop.mul_dvd_of_dvd_of_dvd ha'_dvd_b hpe_dvd_b

private lemma dvd_prod_primeFactors {n q : ℕ} (hq : q ∈ n.primeFactors) (f : ℕ → ℕ) :
    f q ∣ ∏ r ∈ n.primeFactors, f r :=
  Finset.dvd_prod_of_mem f hq

/-- **Divisibility bound in the absence of a primitive prime divisor**: for a non-torsion rational
point `P` on `E : WeierstrassCurve ℤ`, there exists `D₀ > 0` (independent of `n`) such that for
every `n ≥ 2`, if `pointDenom E (n • P)` has no primitive prime divisor, then
`pointDenom E (n • P) ∣ D₀ * ∏ q ∈ n.primeFactors, (q * pointDenom E ((n / q) • P))`. -/
theorem pointDenom_nsmul_dvd_of_no_primitive_prime_divisor (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) (hP : ¬ IsOfFinAddOrder P) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ n : ℕ, 2 ≤ n →
      (¬ ∃ p : ℕ, p.Prime ∧ p ∣ pointDenom E (n • P) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ pointDenom E (k • P)) →
      pointDenom E (n • P) ∣
        D₀ * ∏ q ∈ n.primeFactors, (q * pointDenom E ((n / q) • P)) := by
  classical
  let D₀ : ℕ :=
    if h2 : ∃ m : ℕ, 1 ≤ m ∧ 2 ∣ pointDenom E (m • P) then
      let r₂ := (exists_rankOfApparition_pointDenom E Nat.prime_two P hP
        h2.choose_spec.1 h2.choose_spec.2).choose
      pointDenom E ((2 * r₂) • P)
    else 1
  have hD₀_pos : 0 < D₀ := by
    dsimp only [D₀]
    split_ifs
    · exact pointDenom_pos E _
    · exact one_pos
  refine ⟨D₀, hD₀_pos, fun n hn2 hno_ppd ↦ ?_⟩
  let P_prod : ℕ := ∏ q ∈ n.primeFactors, (q * pointDenom E ((n / q) • P))
  have hprod_pos : 0 < P_prod := Finset.prod_pos fun q hq ↦
    mul_pos (Nat.prime_of_mem_primeFactors hq).pos (pointDenom_pos E _)
  have hRHS_pos : 0 < D₀ * P_prod := mul_pos hD₀_pos hprod_pos
  refine dvd_of_forall_prime_padicValNat_le (pointDenom_pos E (n • P)) fun p hp hp_dvd ↦ ?_
  have hex_prev : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ < n ∧ p ∣ pointDenom E (k₀ • P) := by
    by_contra hnone
    push Not at hnone
    exact hno_ppd ⟨p, hp, hp_dvd, hnone⟩
  obtain ⟨k₀, hk₀1, hk₀_lt, hpk₀⟩ := hex_prev
  have hex_p : ∃! r : ℕ, 1 ≤ r ∧ ∀ m : ℕ, 1 ≤ m → (p ∣ pointDenom E (m • P) ↔ r ∣ m) :=
    exists_rankOfApparition_pointDenom E hp P hP hk₀1 hpk₀
  let r_p : ℕ := hex_p.choose
  obtain ⟨hr_p1, hr_p_iff⟩ := hex_p.choose_spec.1
  have hr_dvd_k₀ : r_p ∣ k₀ := (hr_p_iff k₀ hk₀1).mp hpk₀
  have hr_lt_n : r_p < n := lt_of_le_of_lt (Nat.le_of_dvd hk₀1 hr_dvd_k₀) hk₀_lt
  have hr_dvd_n : r_p ∣ n := (hr_p_iff n (by omega)).mp hp_dvd
  have hpr_p : p ∣ pointDenom E (r_p • P) := (hr_p_iff r_p hr_p1).mpr dvd_rfl
  obtain ⟨k, hk_eq⟩ := hr_dvd_n
  have hn_eq : n = k * r_p := by rw [hk_eq, mul_comm]
  have hk2 : 2 ≤ k := by
    by_contra hlt
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
  have hp_cases : p = 2 ∨ 3 ≤ p := by
    have := hp.two_le
    omega
  rcases hp_cases with rfl | hp3
  · have h2_ex : ∃ m : ℕ, 1 ≤ m ∧ 2 ∣ pointDenom E (m • P) := ⟨k₀, hk₀1, hpk₀⟩
    have hr₂_eq :
        (exists_rankOfApparition_pointDenom E Nat.prime_two P hP
          h2_ex.choose_spec.1 h2_ex.choose_spec.2).choose = r_p :=
      hex_p.unique
        (exists_rankOfApparition_pointDenom E Nat.prime_two P hP
          h2_ex.choose_spec.1 h2_ex.choose_spec.2).choose_spec.1
        ⟨hr_p1, hr_p_iff⟩
    have hD₀_eq : D₀ = pointDenom E ((2 * r_p) • P) := by
      simp only [D₀, h2_ex, ↓reduceDIte, hr₂_eq]
    by_cases h2k : 2 ∣ k
    · by_cases hk_eq2 : k = 2
      · rw [hk_eq2] at hn_eq
        conv_lhs => rw [hn_eq, ← hD₀_eq]
        exact padicValNat_le_of_dvd_of_ne_zero Nat.prime_two hRHS_pos.ne' (dvd_mul_right _ _)
      · obtain ⟨k', rfl⟩ := h2k
        have hk'2 : 2 ≤ k' := by omega
        let q : ℕ := k'.minFac
        have hq_prime : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd_k' : q ∣ k' := Nat.minFac_dvd k'
        obtain ⟨u, hu⟩ := hq_dvd_k'
        have hu1 : 1 ≤ u := by
          by_contra hu0
          have hu_zero : u = 0 := by omega
          rw [hu_zero, mul_zero] at hu
          omega
        have hn_u : n = (q * u) * (2 * r_p) := by rw [hn_eq, hu]; ring
        have hnq_eq : n / q = u * (2 * r_p) := by
          rw [hn_u, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]
        have hq_mem : q ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq_prime, ⟨u * (2 * r_p), by rw [hn_u]; ring⟩, by omega⟩
        let M₂ := (2 * r_p) • P
        have h2M₂_ne : (2 : ℕ) • (r_p • P) ≠ 0 := by
          rw [← mul_nsmul']
          exact nsmul_ne_zero_of_not_isOfFinAddOrder hP (by omega)
        have hv2_M₂ : 2 ≤ padicValNat 2 (pointDenom E M₂) := by
          dsimp only [M₂]
          rw [mul_nsmul']
          exact two_le_padicValNat_pointDenom_two_nsmul E hpr_p h2M₂_ne
        have h2_dvd_M₂ : 2 ∣ pointDenom E M₂ :=
          prime_dvd_of_one_le_padicValNat (by omega)
        have hvn : padicValNat 2 (pointDenom E (n • P)) =
            padicValNat 2 (pointDenom E M₂) + padicValNat 2 (q * u) := by
          have hnM : n • P = (q * u) • M₂ := by
            dsimp only [M₂]
            rw [← mul_nsmul', ← hn_u]
          rw [hnM]
          exact padicValNat_pointDenom_mul_nsmul_eq E Nat.prime_two h2_dvd_M₂ (Or.inr hv2_M₂)
            (mul_pos hq_prime.pos hu1)
            (by rw [← hnM]; exact nsmul_ne_zero_of_not_isOfFinAddOrder hP (by omega))
        have hvnq : padicValNat 2 (pointDenom E ((n / q) • P)) =
            padicValNat 2 (pointDenom E M₂) + padicValNat 2 u := by
          have hnqM : (n / q) • P = u • M₂ := by
            dsimp only [M₂]
            rw [← mul_nsmul', ← hnq_eq]
          have hnqP_ne : u • M₂ ≠ 0 := by
            rw [← hnqM, hnq_eq]
            exact nsmul_ne_zero_of_not_isOfFinAddOrder hP (by nlinarith)
          rw [hnqM]
          exact padicValNat_pointDenom_mul_nsmul_eq E Nat.prime_two h2_dvd_M₂
            (Or.inr hv2_M₂) hu1 hnqP_ne
        have hv_term : padicValNat 2 (q * pointDenom E ((n / q) • P)) =
            padicValNat 2 (pointDenom E (n • P)) := by
          rw [padicValNat_mul_of_ne_zero Nat.prime_two hq_prime.ne_zero (pointDenom_pos E _).ne',
            hvnq, hvn, padicValNat_mul_of_ne_zero Nat.prime_two hq_prime.ne_zero (by omega)]
          omega
        rw [← hv_term]
        exact padicValNat_le_of_dvd_of_ne_zero Nat.prime_two hRHS_pos.ne'
          (dvd_mul_of_dvd_right
            (dvd_prod_primeFactors hq_mem fun r ↦ r * pointDenom E ((n / r) • P)) D₀)
    · let q : ℕ := k.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      obtain ⟨u, hu⟩ := Nat.minFac_dvd k
      have hu1 : 1 ≤ u := by
        by_contra hu0
        have hu_zero : u = 0 := by omega
        rw [hu_zero, mul_zero] at hu
        omega
      have h2_not_u : ¬ 2 ∣ u := fun h2u ↦ h2k (hu ▸ dvd_mul_of_dvd_right h2u q)
      have hn_u : n = (q * u) * r_p := by rw [hn_eq, hu]
      have hnq_eq : n / q = u * r_p := by
        rw [hn_u, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]
      have hq_mem : q ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, ⟨u * r_p, by rw [hn_u]; ring⟩, by omega⟩
      have hvn : padicValNat 2 (pointDenom E (n • P)) =
          padicValNat 2 (pointDenom E (r_p • P)) := by
        have hnM : n • P = k • (r_p • P) := by rw [← mul_nsmul', ← hn_eq]
        rw [hnM]
        exact padicValNat_pointDenom_nsmul_eq_of_not_dvd E Nat.prime_two (by omega) h2k hpr_p
          (by rw [← hnM]; exact nsmul_ne_zero_of_not_isOfFinAddOrder hP (by omega))
      have hvnq : padicValNat 2 (pointDenom E ((n / q) • P)) =
          padicValNat 2 (pointDenom E (r_p • P)) := by
        have hnqM : (n / q) • P = u • (r_p • P) := by rw [← mul_nsmul', ← hnq_eq]
        have hnqP_ne : u • (r_p • P) ≠ 0 := by
          rw [← hnqM, hnq_eq]
          exact nsmul_ne_zero_of_not_isOfFinAddOrder hP (by nlinarith)
        rw [hnqM]
        exact padicValNat_pointDenom_nsmul_eq_of_not_dvd E Nat.prime_two hu1 h2_not_u hpr_p
          hnqP_ne
      rw [hvn, ← hvnq]
      exact padicValNat_le_of_dvd_of_ne_zero Nat.prime_two hRHS_pos.ne'
        (dvd_mul_of_dvd_right
          (dvd_trans (dvd_mul_left _ q)
            (dvd_prod_primeFactors hq_mem fun r ↦ r * pointDenom E ((n / r) • P))) D₀)
  · let q : ℕ := k.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    obtain ⟨u, hu⟩ := Nat.minFac_dvd k
    have hu1 : 1 ≤ u := by
      by_contra hu0
      have hu_zero : u = 0 := by omega
      rw [hu_zero, mul_zero] at hu
      omega
    have hn_u : n = (q * u) * r_p := by rw [hn_eq, hu]
    have hnq_eq : n / q = u * r_p := by
      rw [hn_u, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]
    have hq_mem : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, ⟨u * r_p, by rw [hn_u]; ring⟩, by omega⟩
    have hvn : padicValNat p (pointDenom E (n • P)) =
        padicValNat p (pointDenom E (r_p • P)) + padicValNat p (q * u) := by
      have hnM : n • P = (q * u) • (r_p • P) := by rw [← mul_nsmul', ← hn_u]
      rw [hnM]
      exact padicValNat_pointDenom_mul_nsmul_eq E hp hpr_p (Or.inl hp3)
        (mul_pos hq_prime.pos hu1)
        (by rw [← hnM]; exact nsmul_ne_zero_of_not_isOfFinAddOrder hP (by omega))
    have hvnq : padicValNat p (pointDenom E ((n / q) • P)) =
        padicValNat p (pointDenom E (r_p • P)) + padicValNat p u := by
      have hnqM : (n / q) • P = u • (r_p • P) := by rw [← mul_nsmul', ← hnq_eq]
      rw [hnqM]
      exact padicValNat_pointDenom_mul_nsmul_eq E hp hpr_p (Or.inl hp3) hu1
        (by rw [← hnqM, hnq_eq]; exact nsmul_ne_zero_of_not_isOfFinAddOrder hP (by nlinarith))
    have hv_term : padicValNat p (q * pointDenom E ((n / q) • P)) =
        padicValNat p (pointDenom E (n • P)) := by
      rw [padicValNat_mul_of_ne_zero hp hq_prime.ne_zero (pointDenom_pos E _).ne',
        hvnq, hvn, padicValNat_mul_of_ne_zero hp hq_prime.ne_zero (by omega)]
      omega
    rw [← hv_term]
    exact padicValNat_le_of_dvd_of_ne_zero hp hRHS_pos.ne'
      (dvd_mul_of_dvd_right
        (dvd_prod_primeFactors hq_mem fun r ↦ r * pointDenom E ((n / r) • P)) D₀)

end RankOfApparitionAndDivisibility

end PaperLib.WeierstrassCurve

end
