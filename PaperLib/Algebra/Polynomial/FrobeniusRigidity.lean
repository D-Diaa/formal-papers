module

public import PaperLib.Algebra.Polynomial.FrobeniusProduct
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Lagrange

import PaperLib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Small-Degree Frobenius Rigidity, Weighted Vieta Going-Up, and Torus Return Sets

This module proves the Corvaja–Ghioca–Scanlon–Zannier small-degree polynomial rigidity theorem for
`Polynomial.frobeniusLinearFactorProd` via bivariate Hasse–Schmidt differentiation, integrality and
maximal-ideal going-up specialization of `MvPolynomial.weightedVietaAlgHom`, and the unconditional
split-torus realization theorem for small-coefficient `Nat.frobeniusPowerSet` sets over `F⟮X⟯`
together with concrete positive and negative witnesses over `ZMod 3` and `ZMod 5`.

## Main declarations

* `Polynomial.eq_frobeniusLinearFactorProd_of_natDegree_le_of_eval_eq`,
  `Polynomial.digits_sum_le_of_natDegree_le_of_eval_eq`: small-degree polynomial rigidity.
* `MvPolynomial.isIntegral_weightedVietaAlgHom`,
  `MvPolynomial.exists_roots_of_ker_weightedVietaAlgHom_le`: weighted Vieta integrality & going-up.
* `MvPolynomial.lagrangeCoeffMvPoly`, `RatFunc.exists_mvPolynomial_zero_iff_mem_frobeniusPowerSet`:
  Lagrange coefficient polynomials and small-coefficient Frobenius power-set realization.
* `RatFunc.eval_ghiocaHyperplanePoly_zmod_three_two_eq_zero`,
  `RatFunc.eval_ghiocaHyperplanePoly_zmod_three_one_ne_zero`,
  `RatFunc.exists_zmod_five_small_sum_torus_return_set`,
  `Nat.six_mem_frobeniusPowerSet_five_one_one`, `Nat.three_notMem_frobeniusPowerSet_five_one_one`.
-/

namespace Polynomial

private lemma hasseDeriv_X_add_C_pow {R : Type*} [CommSemiring R] (a : R) (n r : ℕ) :
    hasseDeriv r ((X + C a : R[X]) ^ n) = (n.choose r : R[X]) * (X + C a : R[X]) ^ (n - r) := by
  induction n generalizing r with
  | zero => rcases r with _ | r <;> simp [hasseDeriv_apply_one _ (Nat.succ_pos _)]
  | succ n ih =>
    rw [pow_succ, hasseDeriv_mul]
    rcases r with _ | r
    · simp [pow_succ]
    · have h0 : (r + 1, 0) ∈ Finset.antidiagonal (r + 1) := by simp
      have h1 : (r, 1) ∈ (Finset.antidiagonal (r + 1)).erase (r + 1, 0) := by simp
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1,
        Finset.sum_eq_zero fun ij hij ↦ by
          have hij1 : ij ≠ (r, 1) := (Finset.mem_erase.mp hij).1
          have hij0 : ij ≠ (r + 1, 0) := (Finset.mem_erase.mp (Finset.mem_erase.mp hij).2).1
          have hsum : ij.1 + ij.2 = r + 1 :=
            Finset.mem_antidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hij).2).2
          have hgt : 1 < ij.2 := by
            rcases ij with ⟨u, _ | _ | v⟩
            · exact (hij0 (Prod.ext (by omega) rfl)).elim
            · exact (hij1 (Prod.ext (by omega) rfl)).elim
            · omega
          rw [map_add, hasseDeriv_X _ hgt, hasseDeriv_C _ _ (by omega), add_zero, mul_zero],
        add_zero, hasseDeriv_zero', hasseDeriv_one', map_add, derivative_X, derivative_C, add_zero,
        ih (r + 1), ih r, mul_one]
      rcases lt_or_ge n r with hlt | hge
      · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : n < r + 1),
          Nat.choose_eq_zero_of_lt (by omega : n + 1 < r + 1)]
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · simp [Nat.choose_self]
        · rw [show n - r = (n - (r + 1)) + 1 by omega,
            show n + 1 - (r + 1) = (n - (r + 1)) + 1 by omega,
            pow_succ ((X + C a : R[X])) (n - (r + 1)), Nat.choose_succ_succ n r]
          push_cast; ring

private noncomputable def coeffHasseDeriv {F : Type*} [Field F] (r : ℕ) (P : F[X][X]) : F[X][X] :=
  P.sum fun k g ↦ monomial k (hasseDeriv r g)

private lemma coeff_coeffHasseDeriv {F : Type*} [Field F] (r : ℕ) (P : F[X][X]) (k : ℕ) :
    (coeffHasseDeriv r P).coeff k = hasseDeriv r (P.coeff k) := by
  rw [coeffHasseDeriv, sum_def, finsetSum_coeff]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k (fun _ _ hne ↦ by simp [coeff_monomial, hne])
      (fun h ↦ (h hk).elim),
      coeff_monomial_same]
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      simp [coeff_monomial, show b ≠ k from fun h ↦ hk (h ▸ hb)],
      notMem_support_iff.mp hk, map_zero]

private lemma natDegree_coeffHasseDeriv_le {F : Type*} [Field F] (r : ℕ) (P : F[X][X]) :
    (coeffHasseDeriv r P).natDegree ≤ P.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_coeffHasseDeriv, coeff_eq_zero_of_natDegree_lt hk, map_zero]

private lemma eval_coeffHasseDeriv {F : Type*} [Field F] (r : ℕ) (P : F[X][X]) (a : F) :
    (coeffHasseDeriv r P).eval (C a) = hasseDeriv r (P.eval (C a)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have hadd : coeffHasseDeriv r (P + Q) = coeffHasseDeriv r P + coeffHasseDeriv r Q := by
      ext k; simp [coeff_coeffHasseDeriv]
    rw [hadd, eval_add, eval_add, map_add, hP, hQ]
  | monomial k g =>
    have hmon : coeffHasseDeriv r (monomial k g) = monomial k (hasseDeriv r g) :=
      AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ by
        rw [coeff_coeffHasseDeriv, coeff_monomial_apply, coeff_monomial_apply,
          apply_ite (hasseDeriv r), map_zero]
    rw [hmon, eval_monomial, eval_monomial, ← C_pow, mul_comm _ (C (a ^ k)),
      mul_comm g (C (a ^ k)), ← smul_eq_C_mul, ← smul_eq_C_mul, LinearMap.map_smul]

private lemma hasseDeriv_expand_card_eq_zero_of_lt {F : Type*} [Field F] [Fintype F] (g : F[X])
    {r : ℕ} (hr0 : 0 < r) (hr : r < Fintype.card F) :
    hasseDeriv r (expand F (Fintype.card F) g) = 0 := by
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨e, _, hcard⟩ := FiniteField.card F p
  have hndvd : ¬ p ^ (e : ℕ) ∣ r := Nat.not_dvd_of_pos_of_lt hr0 (by simpa [hcard] using hr)
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
  | monomial m a =>
    rw [expand_monomial, ← smul_X_eq_monomial, map_smul, hcard, pow_mul,
      hasseDeriv_pow_char_pow_eq_zero_of_not_dvd _ hndvd, smul_zero]

private lemma choose_mod_pow_prime {p e m : ℕ} [Fact p.Prime] :
    m.choose (m % (p ^ e)) ≡ 1 [MOD p] := by
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := m) (k := m % p ^ e) e
  have hlt : m % p ^ e < p ^ e := Nat.mod_lt m (Nat.pow_pos (Fact.out : p.Prime).pos)
  rw [Nat.div_eq_of_lt hlt, Nat.choose_zero_right, Int.ofNat_one, one_mul] at h1
  have hprod : ∏ i ∈ Finset.range e, (m / p ^ i % p).choose ((m % p ^ e) / p ^ i % p) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hi_lt : i < e := Finset.mem_range.mp hi
    have hsplit : p ^ e = p ^ i * p ^ (e - i) := by rw [← pow_add]; congr 1; omega
    have hsub : p ^ (e - i) = p * p ^ (e - i - 1) := by
      conv_lhs => rw [show e - i = 1 + (e - i - 1) by omega, pow_add, pow_one]
    rw [hsplit, Nat.mod_mul_right_div_self, hsub, mul_comm p, Nat.mod_mul_left_mod, Nat.choose_self]
  rw [hprod] at h1
  exact Int.natCast_modEq_iff.mp h1

private lemma exists_expand_of_hasseDeriv_eq_zero {F : Type*} [Field F] [Fintype F] {g : F[X]}
    (hvan : ∀ s, 0 < s → s < Fintype.card F → hasseDeriv s g = 0) :
    ∃ h : F[X], g = expand F (Fintype.card F) h := by
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨e, hp_prime, hcard⟩ := FiniteField.card F p
  refine ⟨contract q g, ?_⟩
  ext m
  by_cases hdvd : q ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    rw [coeff_expand_mul' hq_pos, coeff_contract hq_pos.ne', mul_comm]
  · rw [coeff_expand hq_pos, ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
    have hmod_pos : 0 < m % q := Nat.pos_of_ne_zero fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
    have hhd := congrArg (fun f : F[X] ↦ f.coeff (q * (m / q)))
      (hvan (m % q) hmod_pos (Nat.mod_lt m hq_pos))
    rw [hasseDeriv_coeff, coeff_zero, add_comm, Nat.mod_add_div] at hhd
    have hch_ne : (m.choose (m % q) : F) ≠ 0 := by
      intro h0
      have hdvd_ch : p ∣ m.choose (m % q) := (CharP.cast_eq_zero_iff F p _).mp h0
      have hmod1 : m.choose (m % q) ≡ 1 [MOD p] := by
        change m.choose (m % Fintype.card F) ≡ 1 [MOD p]
        rw [hcard]; exact choose_mod_pow_prime
      exact hp_prime.not_dvd_one ((Nat.ModEq.dvd_iff hmod1 dvd_rfl).mp hdvd_ch)
    exact (mul_eq_zero.mp hhd).resolve_left hch_ne

private lemma exists_map_expand_of_coeffHasseDeriv_eq_zero {F : Type*} [Field F] [Fintype F]
    {R : F[X][X]} (hvan : ∀ s, 0 < s → s < Fintype.card F → coeffHasseDeriv s R = 0) :
    ∃ Q : F[X][X], R = Q.map (expand F (Fintype.card F)).toRingHom ∧ Q.natDegree ≤ R.natDegree := by
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hex : ∀ k, R.coeff k = expand F q (contract q (R.coeff k)) := fun k ↦ by
    obtain ⟨h, hh⟩ := exists_expand_of_hasseDeriv_eq_zero (g := R.coeff k) fun s hs0 hsq ↦ by
      rw [← coeff_coeffHasseDeriv, hvan s hs0 hsq, coeff_zero]
    have hcon : contract q (R.coeff k) = h := by
      ext m; rw [coeff_contract hq_pos.ne', hh, coeff_expand_mul hq_pos]
    rwa [hcon]
  let Q : F[X][X] := R.sum fun k g ↦ monomial k (contract q g)
  have hQ_coeff : ∀ k, Q.coeff k = contract q (R.coeff k) := fun k ↦ by
    dsimp only [Q]; rw [sum_def, finsetSum_coeff]
    by_cases hk : k ∈ R.support
    · rw [Finset.sum_eq_single k (fun _ _ hne ↦ by simp [coeff_monomial, hne])
        (fun h ↦ (h hk).elim), coeff_monomial_same]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        simp [coeff_monomial, show b ≠ k from fun h ↦ hk (h ▸ hb)], notMem_support_iff.mp hk]
      ext m; simp [coeff_contract hq_pos.ne']
  refine ⟨Q, ?_, ?_⟩
  · ext k m
    rw [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hQ_coeff, ← hex]
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [hQ_coeff, coeff_eq_zero_of_natDegree_lt hk]
    ext m; simp [coeff_contract hq_pos.ne']

private lemma eq_zero_of_natDegree_lt_card_of_eval_C_eq_zero {F : Type*} [Field F] [Fintype F]
    {P : F[X][X]} (hdeg : P.natDegree < Fintype.card F)
    (heval : ∀ a : F, P.eval (C a) = 0) : P = 0 := by
  by_contra hP0
  refine hP0 (eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ C_injective.injOn ?_
    fun a _ ↦ heval a)
  rw [degree_eq_natDegree hP0, Finset.card_univ]; exact_mod_cast hdeg

private lemma eq_zero_of_natDegree_lt_of_eval_expand_neg_X {F : Type*} [Field F] {q : ℕ}
    (hq : 0 < q) {R : F[X][X]} (hdeg : R.natDegree < q)
    (heval : (R.map (expand F q).toRingHom).eval (-X) = 0) : R = 0 := by
  ext j m
  rw [coeff_zero, coeff_zero]
  by_cases hj : j < q
  · have hlt_map : (R.map (expand F q).toRingHom).natDegree < q :=
      lt_of_le_of_lt natDegree_map_le hdeg
    have hc := congrArg (fun g : F[X] ↦ g.coeff (q * m + j)) heval
    rw [coeff_zero, eval_eq_sum_range' hlt_map, finsetSum_coeff] at hc
    have hterm : ∀ i ∈ Finset.range q,
        (((R.map (expand F q).toRingHom).coeff i * (-X : F[X]) ^ i)).coeff (q * m + j) =
          if i = j then (-1 : F) ^ j * (R.coeff j).coeff m else 0 := by
      intro i hi
      have hi_lt : i < q := Finset.mem_range.mp hi
      have hneg : (-X : F[X]) ^ i = C ((-1 : F) ^ i) * X ^ i := by
        rw [← neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]
      rw [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hneg, mul_left_comm,
        coeff_C_mul, coeff_mul_X_pow']
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left i (q * m)) h,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.add_sub_cancel, coeff_expand_mul' hq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        split_ifs with hle
        · have hndvd : ¬ q ∣ q * m + j - i := fun ⟨u, hu⟩ ↦ hij <| by
            have hmod : (q * m + j) % q = (q * u + i) % q := by
              rw [← hu, Nat.sub_add_cancel hle]
            simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi_lt] using hmod.symm
          rw [coeff_expand hq, ite_eq_right hndvd, mul_zero]
        · exact mul_zero _
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range q) j,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hj) h] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (le_of_not_gt hj)), coeff_zero]

/-- **Corvaja–Ghioca–Scanlon–Zannier small-degree polynomial rigidity**: let `F` be a finite field
with `q = Fintype.card F`, and let `M n : ℕ` satisfy `2 * M < q`. If `P : F[X][X]` has
`P.natDegree ≤ M` and satisfies `P.eval (C a) = (X + C a) ^ n` in `F[X]` for every `a : F`, then
`P = frobeniusLinearFactorProd F n`. -/
public theorem eq_frobeniusLinearFactorProd_of_natDegree_le_of_eval_eq
    {F : Type*} [Field F] [Fintype F] {M n : ℕ} (hM : 2 * M < Fintype.card F)
    {P : F[X][X]} (hdeg : P.natDegree ≤ M)
    (heval : ∀ a : F, P.eval (C a) = (X + C a : F[X]) ^ n) :
    P = frobeniusLinearFactorProd F n := by
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  induction n using Nat.strong_induction_on generalizing M P with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [frobeniusLinearFactorProd_zero]
      refine sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_C_eq_zero ?_ fun a ↦ ?_)
      · exact (natDegree_sub_le P 1).trans_lt (by rw [natDegree_one]; omega)
      · rw [eval_sub, heval a, pow_zero, eval_one, sub_self]
    · let d := n % q
      let m := n / q
      have hd_lt_q : d < q := Nat.mod_lt n hq_pos
      have hm_lt_n : m < n := Nat.div_lt_self hn hq_gt1
      let L : F[X][X] := X + C (X : F[X])
      have hL_monic : L.Monic := monic_X_add_C _
      have hP_ne0 : P ≠ 0 := fun h0 ↦ by
        have he0 := heval 0
        rw [h0, eval_zero, C_0, add_zero] at he0
        exact pow_ne_zero n X_ne_zero he0.symm
      have hd_le_M : d ≤ M := by
        by_contra hgt
        let B := L ^ (q - d) * P
        have hB_deg : B.natDegree < q := by
          rw [(hL_monic.pow (q - d)).natDegree_mul' hP_ne0, natDegree_pow_X_add_C]
          omega
        have hB_eval : ∀ a : F, B.eval (C a) = expand F q ((X + C a : F[X]) ^ (m + 1)) := by
          intro a
          have hn_eq : (q - d) + n = q * (m + 1) := by
            have hdiv : d + q * m = n := Nat.mod_add_div n q
            rw [← hdiv, ← add_assoc, Nat.sub_add_cancel hd_lt_q.le, mul_add, mul_one, add_comm]
          rw [eval_mul, eval_pow, eval_add, eval_X, eval_C, add_comm (C a), heval a, ← pow_add,
            hn_eq, pow_mul, add_pow_card, ← C_pow, FiniteField.pow_card, map_pow, map_add,
            expand_X, expand_C]
        have hB_van : ∀ s, 0 < s → s < q → coeffHasseDeriv s B = 0 := fun s hs0 hsq ↦
          eq_zero_of_natDegree_lt_card_of_eval_C_eq_zero
            (lt_of_le_of_lt (natDegree_coeffHasseDeriv_le s B) hB_deg) fun a ↦ by
            rw [eval_coeffHasseDeriv, hB_eval a, hasseDeriv_expand_card_eq_zero_of_lt _ hs0 hsq]
        obtain ⟨R, hBR, hR_deg⟩ := exists_map_expand_of_coeffHasseDeriv_eq_zero hB_van
        have hR_eval_neg : (R.map (expand F q).toRingHom).eval (-X) = 0 := by
          rw [← hBR, eval_mul, eval_pow, eval_add, eval_X, eval_C, neg_add_cancel,
            zero_pow (by omega), zero_mul]
        have hR0 := eq_zero_of_natDegree_lt_of_eval_expand_neg_X hq_pos
          (lt_of_le_of_lt hR_deg hB_deg) hR_eval_neg
        rw [hR0, Polynomial.map_zero] at hBR
        exact mul_ne_zero (hL_monic.pow (q - d)).ne_zero hP_ne0 hBR
      have hP₀_eval : ∀ a : F, (coeffHasseDeriv d P).eval (C a) =
          expand F q ((X + C a : F[X]) ^ m) := by
        intro a
        rw [eval_coeffHasseDeriv, heval a, X_add_C_pow_eq_mod_mul_expand]
        change hasseDeriv d ((X + C a : F[X]) ^ d * expand F q ((X + C a : F[X]) ^ m)) = _
        rw [hasseDeriv_mul]
        have hmem : (d, 0) ∈ Finset.antidiagonal d := by simp
        rw [← Finset.add_sum_erase _ _ hmem, hasseDeriv_zero', hasseDeriv_X_add_C_pow,
          Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_mul]
        have hrest : ∑ ij ∈ (Finset.antidiagonal d).erase (d, 0),
            hasseDeriv ij.1 ((X + C a : F[X]) ^ d) *
              hasseDeriv ij.2 (expand F q ((X + C a : F[X]) ^ m)) = 0 := by
          refine Finset.sum_eq_zero fun ij hij ↦ ?_
          have hne : ij ≠ (d, 0) := (Finset.mem_erase.mp hij).1
          have hsum : ij.1 + ij.2 = d := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij).2
          have hij2_pos : 0 < ij.2 := by
            rcases ij with ⟨u, _ | v⟩
            · exfalso; apply hne; ext <;> omega
            · omega
          rw [hasseDeriv_expand_card_eq_zero_of_lt _ hij2_pos (by omega), mul_zero]
        rw [hrest, add_zero]
      have hP₀_deg : (coeffHasseDeriv d P).natDegree ≤ M :=
        (natDegree_coeffHasseDeriv_le d P).trans hdeg
      have hP₀_van : ∀ s, 0 < s → s < q → coeffHasseDeriv s (coeffHasseDeriv d P) = 0 :=
        fun s hs0 hsq ↦ eq_zero_of_natDegree_lt_card_of_eval_C_eq_zero
          ((natDegree_coeffHasseDeriv_le _ _).trans_lt (by omega)) fun a ↦ by
            rw [eval_coeffHasseDeriv, hP₀_eval a, hasseDeriv_expand_card_eq_zero_of_lt _ hs0 hsq]
      obtain ⟨Q, hP₀_eq, hQ_deg_le⟩ := exists_map_expand_of_coeffHasseDeriv_eq_zero hP₀_van
      have hQ_deg : Q.natDegree ≤ M := hQ_deg_le.trans hP₀_deg
      have hQ_eval : ∀ a : F, Q.eval (C a) = (X + C a : F[X]) ^ m := fun a ↦ by
        apply expand_injective hq_pos
        rw [← eval_C_map_expand, ← hP₀_eq, hP₀_eval a]
      have hQ_eq : Q = frobeniusLinearFactorProd F m := ih m hm_lt_n hM hQ_deg hQ_eval
      rw [frobeniusLinearFactorProd_of_pos F hn]
      change P = L ^ d * (frobeniusLinearFactorProd F m).map (expand F q).toRingHom
      rw [← hQ_eq]
      refine sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_C_eq_zero ?_ fun a ↦ ?_)
      · have hprod_deg : (L ^ d * Q.map (expand F q).toRingHom).natDegree < q := by
          calc (L ^ d * Q.map (expand F q).toRingHom).natDegree
              ≤ (L ^ d).natDegree + (Q.map (expand F q).toRingHom).natDegree := natDegree_mul_le
            _ ≤ d + Q.natDegree := by
              rw [natDegree_pow_X_add_C]; exact Nat.add_le_add_left natDegree_map_le d
            _ ≤ M + M := Nat.add_le_add hd_le_M hQ_deg
            _ < q := by omega
        exact (natDegree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨by omega, hprod_deg⟩)
      · rw [eval_sub, heval a, eval_mul, eval_pow, eval_add, eval_X, eval_C, add_comm (C a),
          eval_C_map_expand, hQ_eval a, ← X_add_C_pow_eq_mod_mul_expand, sub_self]

/-- Let `F` be a finite field with `q = Fintype.card F`, and let `M n : ℕ` satisfy `2 * M < q`.
If `P : F[X][X]` has `P.natDegree ≤ M` and satisfies `P.eval (C a) = (X + C a) ^ n` in `F[X]` for
every `a : F`, then `(Nat.digits q n).sum ≤ M`. -/
public theorem digits_sum_le_of_natDegree_le_of_eval_eq {F : Type*} [Field F] [Fintype F]
    {M n : ℕ} (hM : 2 * M < Fintype.card F) {P : F[X][X]} (hdeg : P.natDegree ≤ M)
    (heval : ∀ a : F, P.eval (C a) = (X + C a : F[X]) ^ n) :
    (Nat.digits (Fintype.card F) n).sum ≤ M := by
  have hP := eq_frobeniusLinearFactorProd_of_natDegree_le_of_eval_eq hM hdeg heval
  rwa [hP, natDegree_frobeniusLinearFactorProd] at hdeg

end Polynomial

namespace MvPolynomial

open scoped Polynomial

/-- Whenever every multiplicity `c j` is strictly positive, `MvPolynomial.weightedVietaAlgHom` is
an integral ring homomorphism. -/
public theorem isIntegral_weightedVietaAlgHom (R : Type*) [CommRing R] {m : ℕ} {c : Fin m → ℕ}
    (hc : ∀ j, 0 < c j) :
    (weightedVietaAlgHom R c).toRingHom.IsIntegral := by
  let φ := weightedVietaAlgHom R c
  have hX : ∀ j : Fin m, φ.toRingHom.IsIntegralElem (MvPolynomial.X j) := by
    intro j
    rw [← RingHom.IsIntegralElem.neg_iff]
    let P : (MvPolynomial (Fin (∑ i, c i)) R)[X] :=
      Polynomial.X ^ (∑ i, c i) +
        ∑ k : Fin (∑ i, c i), Polynomial.C (MvPolynomial.X k) * Polynomial.X ^ k.1
    have hP_monic : P.Monic := by
      apply Polynomial.monic_X_pow_add
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe (∑ i, c i))).mpr fun k _ ↦ ?_)
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k.1 _) (WithBot.coe_lt_coe.mpr k.2)
    refine ⟨P, hP_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    have hmap : P.map φ.toRingHom = weightedVietaPoly R c := by
      rw [weightedVietaPoly_eq_X_pow_add_sum]
      simp [P, φ, Polynomial.map_sum]
    rw [hmap, eval_neg_X_weightedVietaPoly R j (hc j)]
  intro p
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hr : φ.toRingHom (MvPolynomial.C r) = MvPolynomial.C r := weightedVietaAlgHom_C R c r
    exact hr ▸ φ.toRingHom.isIntegralElem_map
  | add p q hp hq => exact hp.add φ.toRingHom hq
  | mul_X p j hp => exact hp.mul φ.toRingHom (hX j)

/-- **Weighted Vieta going-up specialization**: let `K` be a field and `c : Fin m → ℕ` satisfy
`0 < c j` for all `j`. If `w : Fin (∑ j, c j) → K` satisfies
`RingHom.ker (weightedVietaAlgHom K c).toRingHom ≤ RingHom.ker (MvPolynomial.aeval w).toRingHom`,
then there exist a maximal ideal `Q` of `MvPolynomial (Fin m) K` and a root tuple
`ζ : Fin m → MvPolynomial (Fin m) K ⧸ Q` factoring the specialized monic polynomial:
`∏ j, (X + C (ζ j)) ^ c j = (X ^ (∑ j, c j) + ∑ k, C (w k) * X ^ k.1).map (algebraMap K _)`. -/
public theorem exists_roots_of_ker_weightedVietaAlgHom_le {K : Type*} [Field K] {m : ℕ}
    {c : Fin m → ℕ} (hc : ∀ j, 0 < c j) (w : Fin (∑ j, c j) → K)
    (hker : RingHom.ker (weightedVietaAlgHom K c).toRingHom ≤
      RingHom.ker (MvPolynomial.aeval w).toRingHom) :
    ∃ (Q : Ideal (MvPolynomial (Fin m) K)) (_ : Q.IsMaximal)
      (ζ : Fin m → MvPolynomial (Fin m) K ⧸ Q),
      ∏ j : Fin m, (Polynomial.X + Polynomial.C (ζ j)) ^ c j =
        (Polynomial.X ^ (∑ j, c j) +
          ∑ k : Fin (∑ j, c j), Polynomial.C (w k) * Polynomial.X ^ k.1).map
          (algebraMap K (MvPolynomial (Fin m) K ⧸ Q)) := by
  let φ := weightedVietaAlgHom K c
  let aevalW : MvPolynomial (Fin (∑ j, c j)) K →ₐ[K] K := MvPolynomial.aeval w
  have hsurj : Function.Surjective aevalW.toRingHom := fun x ↦ ⟨algebraMap K _ x, aevalW.commutes x⟩
  have hmax : (RingHom.ker aevalW.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective aevalW.toRingHom hsurj
  let : Algebra (MvPolynomial (Fin (∑ j, c j)) K) (MvPolynomial (Fin m) K) :=
    φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin (∑ j, c j)) K) (MvPolynomial (Fin m) K) :=
    ⟨isIntegral_weightedVietaAlgHom K hc⟩
  obtain ⟨Q, hQ_max, hQ_under⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial (Fin m) K)
      (RingHom.ker aevalW.toRingHom) hker
  have hcompat : ∀ a : MvPolynomial (Fin (∑ j, c j)) K,
      Ideal.Quotient.mk Q (φ a) = algebraMap K (MvPolynomial (Fin m) K ⧸ Q) (aevalW a) := by
    intro a
    have hmem_ker : a - algebraMap K _ (aevalW a) ∈ RingHom.ker aevalW.toRingHom := by
      simp [aevalW]
    rw [← hQ_under] at hmem_ker
    have hmem_Q : φ a - algebraMap K _ (aevalW a) ∈ Q := by
      simpa only [Ideal.mem_comap, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sub, AlgHom.commutes] using hmem_ker
    rw [← sub_eq_zero, ← Ideal.Quotient.mk_algebraMap, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem_Q
  let π : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K ⧸ Q := Ideal.Quotient.mkₐ K Q
  refine ⟨Q, hQ_max, fun j ↦ π (MvPolynomial.X j), ?_⟩
  have hmap_lhs : ∏ j : Fin m, (Polynomial.X + Polynomial.C (π (MvPolynomial.X j))) ^ c j =
      (weightedVietaPoly K c).map (Ideal.Quotient.mk Q) := by
    have hπ : π = MvPolynomial.aeval (R := K) (fun j ↦ π (MvPolynomial.X j)) := by ext; simp
    have hmk : (Ideal.Quotient.mk Q : MvPolynomial (Fin m) K →+* _) =
        ↑(MvPolynomial.aeval (R := K) (fun j ↦ π (MvPolynomial.X j))) :=
      congrArg AlgHom.toRingHom hπ
    rw [hmk, map_aeval_weightedVietaPoly]
  rw [hmap_lhs, weightedVietaPoly_eq_X_pow_add_sum]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  simpa [φ, aevalW] using hcompat (MvPolynomial.X k)

/-- Given a finite set `s : Finset ι` of interpolation indices and nodal coordinates `v : ι → F`
over a field `F`, `MvPolynomial.lagrangeCoeffMvPoly` is the linear homogeneous multivariate
polynomial `∑ i ∈ s, C ((Lagrange.basis s v i).coeff k) * X i` computing the degree-`k` coefficient
of the Lagrange interpolant through `(v i, X i)` (`i ∈ s`). -/
@[expose]
public noncomputable def lagrangeCoeffMvPoly {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → F) (k : ℕ) : MvPolynomial ι F :=
  ∑ i ∈ s, MvPolynomial.C ((Lagrange.basis s v i).coeff k) * MvPolynomial.X i

/-- Unfolding equation for `MvPolynomial.lagrangeCoeffMvPoly`. -/
public theorem lagrangeCoeffMvPoly_def {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → F) (k : ℕ) :
    lagrangeCoeffMvPoly s v k =
      ∑ i ∈ s, MvPolynomial.C ((Lagrange.basis s v i).coeff k) * MvPolynomial.X i :=
  rfl

/-- Evaluating `MvPolynomial.lagrangeCoeffMvPoly s v k` along `φ : F →+* R` and `r : ι → R`
yields the degree-`k` coefficient of `∑ i ∈ s, C (r i) * (Lagrange.basis s v i).map φ`. -/
@[simp, grind =]
public theorem eval₂_lagrangeCoeffMvPoly {F R : Type*} [Field F] [CommSemiring R] {ι : Type*}
    [DecidableEq ι] (φ : F →+* R) (s : Finset ι) (v : ι → F) (r : ι → R) (k : ℕ) :
    MvPolynomial.eval₂ φ r (lagrangeCoeffMvPoly s v k) =
      (∑ i ∈ s, Polynomial.C (r i) * (Lagrange.basis s v i).map φ).coeff k := by
  simp [lagrangeCoeffMvPoly_def, mul_comm]

end MvPolynomial

namespace RatFunc

open scoped Polynomial RatFunc

private lemma eval_sum_lagrange_basis_map {F R : Type*} [Field F] [CommRing R] {ι : Type*}
    [DecidableEq ι] {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s) (φ : F →+* R) (r : ι → R)
    {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, Polynomial.C (r j) * (Lagrange.basis s v j).map φ).eval (φ (v i)) = r i := by
  rw [Polynomial.eval_finsetSum, ← Finset.add_sum_erase _ _ hi]
  have hhead : (Polynomial.C (r i) * (Lagrange.basis s v i).map φ).eval (φ (v i)) = r i := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply,
      Lagrange.eval_basis_self hvs hi, map_one, mul_one]
  rw [hhead, add_eq_left]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply,
    Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hj).1 hi, map_zero, mul_zero]

private lemma natDegree_sum_lagrange_basis_map_le {F R : Type*} [Field F] [CommRing R] {ι : Type*}
    [DecidableEq ι] {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s) (φ : F →+* R) (r : ι → R) :
    (∑ j ∈ s, Polynomial.C (r j) * (Lagrange.basis s v j).map φ).natDegree ≤ s.card - 1 := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact Polynomial.natDegree_map_le.trans (le_of_eq (Lagrange.natDegree_basis hvs hj))

private lemma card_pow_X_add_C {F : Type*} [Field F] [Fintype F] (a : F) (r : ℕ) :
    (Polynomial.X + Polynomial.C a : F[X]) ^ (Fintype.card F ^ r) =
      Polynomial.X ^ (Fintype.card F ^ r) + Polynomial.C a := by
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨e, _, hcard⟩ := FiniteField.card F p
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, hcard, add_pow_char_pow, ← hcard, ← pow_mul, ← Polynomial.C_pow,
      FiniteField.pow_card]

private lemma eq_sum_lagrange_basis_map_of_natDegree_lt {F R : Type*} [Field F]
    [CommRing R] [IsDomain R] {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → F}
    (hvs : Set.InjOn v s) (φ : F →+* R) (hφ : Function.Injective φ) {P : R[X]}
    (hdeg : P.natDegree < s.card) :
    P = ∑ j ∈ s, Polynomial.C (P.eval (φ (v j))) * (Lagrange.basis s v j).map φ := by
  let Q := ∑ j ∈ s, Polynomial.C (P.eval (φ (v j))) * (Lagrange.basis s v j).map φ
  have hQ_deg : Q.natDegree < s.card :=
    lt_of_le_of_lt (natDegree_sum_lagrange_basis_map_le hvs φ _)
      (Nat.sub_lt (Nat.zero_lt_of_lt hdeg) zero_lt_one)
  refine sub_eq_zero.mp (by_contra fun h0 ↦ h0 <|
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s (hφ.comp_injOn hvs)
      (by rw [Polynomial.degree_eq_natDegree h0]
          exact_mod_cast (Polynomial.natDegree_sub_le P Q).trans_lt (max_lt hdeg hQ_deg))
      fun i hi ↦ by
        change (P - Q).eval (φ (v i)) = 0
        rw [Polynomial.eval_sub, eval_sum_lagrange_basis_map hvs φ _ hi, sub_self])

private lemma rootMultiplicity_frobeniusLinearFactorProd_map {F : Type*} [Field F] [Fintype F]
    {K : Type*} [Field K] (φ : F[X] →+* K) (hφ_inj : Function.Injective φ)
    (hX_ne0 : φ Polynomial.X ≠ 0)
    (htrans : ∀ r₁ r₂ : ℕ, φ Polynomial.X ^ (Fintype.card F ^ r₁) =
      φ Polynomial.X ^ (Fintype.card F ^ r₂) → r₁ = r₂)
    (n r : ℕ) :
    ((Polynomial.frobeniusLinearFactorProd F n).map φ).rootMultiplicity
      (-(φ Polynomial.X ^ (Fintype.card F ^ r))) =
      (Nat.digits (Fintype.card F) n).getD r 0 := by
  induction n using Nat.strong_induction_on generalizing φ r with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hdiv_lt : n / Fintype.card F < n := Nat.div_lt_self hn Fintype.one_lt_card
      rw [Polynomial.frobeniusLinearFactorProd_of_pos F hn, Polynomial.map_mul,
        Polynomial.rootMultiplicity_mul (mul_ne_zero
          (((Polynomial.monic_X_add_C _).pow _).map φ).ne_zero
          ((((Polynomial.monic_frobeniusLinearFactorProd F
            (n / Fintype.card F)).map _).map φ).ne_zero)),
        Nat.digits_of_two_le_of_pos hq2 hn]
      rcases r with _ | r
      · simp only [List.getD_cons_zero, pow_zero, pow_one]
        have h1 : (((Polynomial.X + Polynomial.C (Polynomial.X : F[X])) ^
            (n % Fintype.card F)).map φ).rootMultiplicity (-φ Polynomial.X) =
            n % Fintype.card F := by
          have hsub : (Polynomial.X + Polynomial.C (φ Polynomial.X)) ^ (n % Fintype.card F) =
              (Polynomial.X - Polynomial.C (-φ Polynomial.X)) ^ (n % Fintype.card F) := by
            simp [sub_neg_eq_add]
          simp [hsub, Polynomial.rootMultiplicity_X_sub_C_pow]
        have h2 : (((Polynomial.frobeniusLinearFactorProd F (n / Fintype.card F)).map
            (Polynomial.expand F (Fintype.card F)).toRingHom).map φ).rootMultiplicity
            (-φ Polynomial.X) = 0 := Polynomial.rootMultiplicity_eq_zero fun hroot ↦ by
          rw [Polynomial.IsRoot.def, Polynomial.map_map] at hroot
          obtain ⟨s, hs⟩ :=
            Polynomial.exists_pow_eq_of_eval_neg_map_frobeniusLinearFactorProd_eq_zero
              (φ.comp (Polynomial.expand F (Fintype.card F)).toRingHom) hroot
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.expand_X, map_pow, ← pow_mul, ← pow_succ'] at hs
          exact absurd (htrans 0 (s + 1) (by simpa using hs)) (by omega)
        rw [h1, h2, add_zero]
      · simp only [List.getD_cons_succ]
        have h1 : (((Polynomial.X + Polynomial.C (Polynomial.X : F[X])) ^
            (n % Fintype.card F)).map φ).rootMultiplicity
            (-(φ Polynomial.X ^ (Fintype.card F ^ (r + 1)))) = 0 :=
          Polynomial.rootMultiplicity_eq_zero fun hroot ↦ by
            rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
              Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C, pow_eq_zero_iff', neg_add_eq_zero] at hroot
            exact absurd (htrans (r + 1) 0 (by simpa using hroot.1)) (by omega)
        have h2 := ih (n / Fintype.card F) hdiv_lt
          (φ.comp (Polynomial.expand F (Fintype.card F)).toRingHom)
          (hφ_inj.comp (Polynomial.expand_injective Fintype.card_pos))
          (by
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.expand_X, map_pow]
            exact pow_ne_zero (Fintype.card F) hX_ne0)
          (fun r₁ r₂ heq ↦ by
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.expand_X, map_pow, ← pow_mul, ← pow_succ'] at heq
            exact Nat.succ.inj (htrans (r₁ + 1) (r₂ + 1) heq))
          r
        simp only [Polynomial.map_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Polynomial.expand_X, map_pow, ← pow_mul, ← pow_succ'] at h2 ⊢
        rw [h1, zero_add, h2]

private lemma getD_digits_eq_sum_fiber {F : Type*} [Field F] [Fintype F]
    {K : Type*} [Field K] (φ : F[X] →+* K) (hφ_inj : Function.Injective φ)
    (hX_ne0 : φ Polynomial.X ≠ 0)
    (htrans : ∀ r₁ r₂ : ℕ, φ Polynomial.X ^ (Fintype.card F ^ r₁) =
      φ Polynomial.X ^ (Fintype.card F ^ r₂) → r₁ = r₂)
    {m : ℕ} {c : Fin m → ℕ} {n : ℕ} {ζ : Fin m → K}
    (hprod : ∏ j : Fin m, (Polynomial.X + Polynomial.C (ζ j)) ^ c j =
      (Polynomial.frobeniusLinearFactorProd F n).map φ)
    (r : Fin m → ℕ) (hζ : ∀ j, ζ j = φ Polynomial.X ^ (Fintype.card F ^ r j))
    (s : ℕ) :
    (Nat.digits (Fintype.card F) n).getD s 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r j = s), c j := by
  rw [← rootMultiplicity_frobeniusLinearFactorProd_map φ hφ_inj hX_ne0 htrans n s, ← hprod]
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ((Polynomial.X + Polynomial.C (ζ j)) ^ c j : K[X]) ≠ 0 :=
    fun _ _ ↦ ((Polynomial.monic_X_add_C _).pow _).ne_zero
  suffices ∀ t : Finset (Fin m),
      (∏ j ∈ t, (Polynomial.X + Polynomial.C (ζ j)) ^ c j).rootMultiplicity
        (-(φ Polynomial.X ^ (Fintype.card F ^ s))) =
      ∑ j ∈ t.filter (fun j : Fin m ↦ r j = s), c j from this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (hne a (Finset.mem_univ a))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j (Finset.mem_univ j))),
      ih, Finset.filter_insert]
    by_cases hrs : r a = s
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrs h,
        Finset.sum_insert (by simpa [Finset.mem_filter] using fun h _ ↦ ha h)]
      congr 1
      rw [hζ a, hrs]
      have hsub : (Polynomial.X + Polynomial.C (φ Polynomial.X ^ Fintype.card F ^ s)) ^ c a =
          (Polynomial.X - Polynomial.C (-(φ Polynomial.X ^ Fintype.card F ^ s))) ^ c a := by
        simp [sub_neg_eq_add]
      rw [hsub, Polynomial.rootMultiplicity_X_sub_C_pow]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs]
      have h0 : ((Polynomial.X + Polynomial.C (ζ a)) ^ c a).rootMultiplicity
          (-(φ Polynomial.X ^ (Fintype.card F ^ s))) = 0 := by
        apply Polynomial.rootMultiplicity_eq_zero
        intro hroot
        rw [hζ a, Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, pow_eq_zero_iff', neg_add_eq_zero] at hroot
        exact hrs (htrans (r a) s hroot.1.symm)
      rw [h0, zero_add]

private lemma ofDigits_eq_zero_of_getD_eq_zero {b : ℕ} (l : List ℕ)
    (h : ∀ s : ℕ, l.getD s 0 = 0) : Nat.ofDigits b l = 0 := by
  induction l with
  | nil => rfl
  | cons d tl ih =>
    rw [Nat.ofDigits_cons, (by simpa using h 0 : d = 0), ih fun s ↦ by simpa using h (s + 1)]
    simp

private lemma ofDigits_eq_of_getD_eq {b : ℕ} (l₁ l₂ : List ℕ)
    (h : ∀ s : ℕ, l₁.getD s 0 = l₂.getD s 0) :
    Nat.ofDigits b l₁ = Nat.ofDigits b l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (ofDigits_eq_zero_of_getD_eq_zero l₂ fun s ↦ (h s).symm).symm
  | cons d₁ tl₁ ih₁ =>
    cases l₂ with
    | nil => exact ofDigits_eq_zero_of_getD_eq_zero (d₁ :: tl₁) h
    | cons d₂ tl₂ =>
      rw [Nat.ofDigits_cons, Nat.ofDigits_cons, (by simpa using h 0 : d₁ = d₂),
        ih₁ tl₂ fun s ↦ by simpa using h (s + 1)]

private lemma getD_listOfFn {R : ℕ} (g : ℕ → ℕ) (s : ℕ) :
    (List.ofFn (fun i : Fin R ↦ g i.1)).getD s 0 = if s < R then g s else 0 := by
  induction R generalizing g s with
  | zero => simp
  | succ R ih =>
    rw [List.ofFn_succ]
    cases s with
    | zero => simp
    | succ s =>
      simp only [List.getD_cons_succ, Nat.succ_lt_succ_iff]
      exact ih (fun t ↦ g (t + 1)) s

private lemma ofDigits_listOfFn_eq_sum {b R : ℕ} (g : ℕ → ℕ) :
    Nat.ofDigits b (List.ofFn (fun i : Fin R ↦ g i.1)) =
      ∑ s ∈ Finset.range R, g s * b ^ s := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.ofFn_succ', List.concat_eq_append, Nat.ofDigits_append, List.length_ofFn]
    simp [ih, Finset.sum_range_succ, mul_comm]

/-- **Corvaja–Ghioca–Scanlon–Zannier small-coefficient torus realization**: let `F` be a finite
field of cardinality `q = Fintype.card F`, let `0 < m`, and let `c : Fin m → ℕ` satisfy `0 < c j`
for all `j` and `2 * (∑ j, c j) < q`. Then there exist a positive torus dimension `0 < N`, a tuple
of multipliers `u : Fin N → (F⟮X⟯)ˣ`, and a finite set `S : Finset (MvPolynomial (Fin N) F⟮X⟯)` of
multivariate polynomials whose simultaneous return set
`{n : ℕ | ∀ f ∈ S, MvPolynomial.eval (fun i ↦ (u i ^ n : F⟮X⟯)) f = 0}` equals
`Nat.frobeniusPowerSet (Fintype.card F) c`. -/
public theorem exists_mvPolynomial_zero_iff_mem_frobeniusPowerSet
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 0 < m)
    {c : Fin m → ℕ} (hc : ∀ j, 0 < c j) (hsum : 2 * (∑ j, c j) < Fintype.card F) :
    ∃ (N : ℕ) (_ : 0 < N) (u : Fin N → (F⟮X⟯)ˣ) (S : Finset (MvPolynomial (Fin N) F⟮X⟯)),
      ∀ n : ℕ,
        (∀ f ∈ S, MvPolynomial.eval (fun i : Fin N ↦ ((u i ^ n : (F⟮X⟯)ˣ) : F⟮X⟯)) f = 0) ↔
          n ∈ Nat.frobeniusPowerSet (Fintype.card F) c := by
  classical
  let q := Fintype.card F
  let C := ∑ j, c j
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (hc ⟨0, hm⟩) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hq_pos : 0 < q := Fintype.card_pos
  let e : Fin q ≃ F := (Fintype.equivFin F).symm
  have hcard_le : C + 1 ≤ (Finset.univ : Finset (Fin q)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨S₀, _, hS₀_card⟩ := Finset.exists_subset_card_eq hcard_le
  have hS₀_inj : Set.InjOn e S₀ := e.injective.injOn
  let u : Fin q → (F⟮X⟯)ˣ := fun i ↦ shiftUnit (e i)
  let L_mv : ℕ → MvPolynomial (Fin q) F⟮X⟯ :=
    fun k ↦ (MvPolynomial.lagrangeCoeffMvPoly S₀ e k).map (RatFunc.C : F →+* F⟮X⟯)
  let eqLead : MvPolynomial (Fin q) F⟮X⟯ := L_mv C - 1
  let eqInterp : Fin q → MvPolynomial (Fin q) F⟮X⟯ := fun i ↦
    MvPolynomial.X i -
      ∑ k ∈ Finset.range (C + 1), MvPolynomial.C (RatFunc.C (e i ^ k)) * L_mv k
  let kerVieta : Ideal (MvPolynomial (Fin C) F⟮X⟯) :=
    RingHom.ker (MvPolynomial.weightedVietaAlgHom F⟮X⟯ c).toRingHom
  obtain ⟨G₀, hG₀_span⟩ := IsNoetherian.noetherian kerVieta
  let substVieta : MvPolynomial (Fin C) F⟮X⟯ →ₐ[F⟮X⟯] MvPolynomial (Fin q) F⟮X⟯ :=
    MvPolynomial.aeval (fun k : Fin C ↦ L_mv k.1)
  let S : Finset (MvPolynomial (Fin q) F⟮X⟯) :=
    insert eqLead (Finset.univ.image eqInterp ∪ G₀.image substVieta)
  refine ⟨q, hq_pos, u, S, fun n ↦ ?_⟩
  let val_n : Fin q → F⟮X⟯ := fun i ↦ ((u i ^ n : (F⟮X⟯)ˣ) : F⟮X⟯)
  have hval_n_eq : ∀ i : Fin q,
      val_n i = algebraMap F[X] F⟮X⟯ ((Polynomial.X + Polynomial.C (e i)) ^ n) :=
    fun i ↦ coe_shiftUnit_pow (e i) n
  let P_F : F[X][X] := ∑ j ∈ S₀,
    Polynomial.C ((Polynomial.X + Polynomial.C (e j) : F[X]) ^ n) *
      (Lagrange.basis S₀ e j).map Polynomial.C
  have hL_eval : ∀ k : ℕ,
      MvPolynomial.eval val_n (L_mv k) = algebraMap F[X] F⟮X⟯ (P_F.coeff k) := by
    intro k
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_lagrangeCoeffMvPoly]
    have hmap_poly : ∑ j ∈ S₀, Polynomial.C (val_n j) * (Lagrange.basis S₀ e j).map RatFunc.C =
        P_F.map (algebraMap F[X] F⟮X⟯) := by
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_C, hval_n_eq j, Polynomial.map_map]
      have hcomp_C : (algebraMap F[X] F⟮X⟯).comp Polynomial.C = RatFunc.C :=
        RingHom.ext RatFunc.algebraMap_C
      rw [hcomp_C]
    rw [hmap_poly, Polynomial.coeff_map]
  have hP_F_deg : P_F.natDegree ≤ C := by
    have hle := natDegree_sum_lagrange_basis_map_le hS₀_inj (Polynomial.C : F →+* F[X])
      (fun j ↦ (Polynomial.X + Polynomial.C (e j) : F[X]) ^ n)
    rwa [hS₀_card, Nat.add_sub_cancel] at hle
  have hcomp_subst : ∀ p : MvPolynomial (Fin C) F⟮X⟯,
      MvPolynomial.eval val_n (substVieta p) =
        MvPolynomial.aeval (fun k : Fin C ↦ MvPolynomial.eval val_n (L_mv k.1)) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C s => simp [substVieta]
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
    | mul_X p₁ k hp₁ =>
      rw [map_mul, map_mul, map_mul, hp₁, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  constructor
  · intro hS_zero
    have hLead0 : MvPolynomial.eval val_n eqLead = 0 :=
      hS_zero eqLead (Finset.mem_insert_self _ _)
    have hInterp0 : ∀ i : Fin q, MvPolynomial.eval val_n (eqInterp i) = 0 := fun i ↦
      hS_zero (eqInterp i) (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hVieta0 : ∀ g ∈ G₀, MvPolynomial.eval val_n (substVieta g) = 0 := fun g hg ↦
      hS_zero (substVieta g) (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
    have hP_F_eval : ∀ a : F, P_F.eval (Polynomial.C a) =
        (Polynomial.X + Polynomial.C a : F[X]) ^ n := by
      intro a
      obtain ⟨i, rfl⟩ := e.surjective a
      apply RatFunc.algebraMap_injective F
      have hi' : val_n i = MvPolynomial.eval val_n
          (∑ k ∈ Finset.range (C + 1), MvPolynomial.C (RatFunc.C (e i ^ k)) * L_mv k) :=
        sub_eq_zero.mp (by simpa only [eqInterp, map_sub, MvPolynomial.eval_X] using hInterp0 i)
      rw [← hval_n_eq i, hi', map_sum,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_F_deg), map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Polynomial.C_pow, mul_comm (P_F.coeff k), map_mul, map_mul, MvPolynomial.eval_C,
        hL_eval k, RatFunc.algebraMap_C]
    have hP_F_eq : P_F = Polynomial.frobeniusLinearFactorProd F n :=
      Polynomial.eq_frobeniusLinearFactorProd_of_natDegree_le_of_eval_eq hsum hP_F_deg hP_F_eval
    have hcoeff_C : P_F.coeff C = 1 :=
      RatFunc.algebraMap_injective F
        ((hL_eval C).symm.trans ((sub_eq_zero.mp (by simpa [eqLead] using hLead0)).trans
          (map_one _).symm))
    have hP_F_deg_eq : P_F.natDegree = C :=
      le_antisymm hP_F_deg (Polynomial.le_natDegree_of_ne_zero (hcoeff_C ▸ one_ne_zero))
    let w : Fin C → F⟮X⟯ := fun k ↦ MvPolynomial.eval val_n (L_mv k.1)
    have hker_le : kerVieta ≤ RingHom.ker (MvPolynomial.aeval w).toRingHom := by
      rw [← hG₀_span, Ideal.span_le]
      intro g hg
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← hcomp_subst g, hVieta0 g hg]
    obtain ⟨Q, hQ_max, ζ, hζ_prod⟩ :=
      MvPolynomial.exists_roots_of_ker_weightedVietaAlgHom_le hc w hker_le
    let _ : Field (MvPolynomial (Fin m) F⟮X⟯ ⧸ Q) := Ideal.Quotient.field Q
    let φ : F[X] →+* (MvPolynomial (Fin m) F⟮X⟯ ⧸ Q) :=
      (algebraMap F⟮X⟯ (MvPolynomial (Fin m) F⟮X⟯ ⧸ Q)).comp (algebraMap F[X] F⟮X⟯)
    have hφ_inj : Function.Injective φ :=
      (RingHom.injective (algebraMap F⟮X⟯ (MvPolynomial (Fin m) F⟮X⟯ ⧸ Q))).comp
        (RatFunc.algebraMap_injective F)
    have hX_ne0 : φ Polynomial.X ≠ 0 :=
      fun h0 ↦ Polynomial.X_ne_zero (hφ_inj (by simpa using h0))
    have htrans : ∀ r₁ r₂ : ℕ, φ Polynomial.X ^ (q ^ r₁) = φ Polynomial.X ^ (q ^ r₂) →
        r₁ = r₂ := fun r₁ r₂ heq ↦ by
      have hpoly : (Polynomial.X : F[X]) ^ (q ^ r₁) = (Polynomial.X : F[X]) ^ (q ^ r₂) :=
        hφ_inj (by simpa [map_pow] using heq)
      have hdeg_pow := congrArg Polynomial.natDegree hpoly
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg_pow
      exact Nat.pow_right_injective Fintype.one_lt_card hdeg_pow
    have hP_w_eq : (Polynomial.X ^ C + ∑ k : Fin C, Polynomial.C (w k) * Polynomial.X ^ k.1).map
        (algebraMap F⟮X⟯ (MvPolynomial (Fin m) F⟮X⟯ ⧸ Q)) =
        (Polynomial.frobeniusLinearFactorProd F n).map φ := by
      rw [← hP_F_eq, ← Polynomial.map_map]
      congr 1
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P_F, hP_F_deg_eq,
        Finset.sum_range_succ, hcoeff_C, map_one, one_mul, ← Fin.sum_univ_eq_sum_range, add_comm]
      simp [w, hL_eval, Polynomial.map_sum]
    rw [hP_w_eq] at hζ_prod
    have hζ_pow : ∀ j : Fin m, ∃ r : ℕ, ζ j = φ Polynomial.X ^ (q ^ r) := fun j ↦ by
      have hev0 : ((Polynomial.frobeniusLinearFactorProd F n).map φ).eval (-ζ j) = 0 := by
        rw [← hζ_prod, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          neg_add_cancel, zero_pow (hc j).ne']
      exact Polynomial.exists_pow_eq_of_eval_neg_map_frobeniusLinearFactorProd_eq_zero φ hev0
    choose r hr using hζ_pow
    have hdigits_eq : ∀ s : ℕ, (Nat.digits q n).getD s 0 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r j = s), c j :=
      fun s ↦ getD_digits_eq_sum_fiber φ hφ_inj hX_ne0 htrans hζ_prod r hr s
    let R_max : ℕ := (Nat.digits q n).length + (Finset.univ.sup r + 1)
    let g_fib : ℕ → ℕ := fun s ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r j = s), c j
    have hn_ofDigits : n = Nat.ofDigits q (List.ofFn (fun i : Fin R_max ↦ g_fib i.1)) := by
      rw [← Nat.ofDigits_digits q n]
      refine ofDigits_eq_of_getD_eq _ _ fun s ↦ ?_
      rw [hdigits_eq s, getD_listOfFn]
      by_cases hs : s < R_max
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hrj : r j = s := (Finset.mem_filter.mp hj).2
        have hr_le : r j ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ j)
        omega
    rw [ofDigits_listOfFn_eq_sum] at hn_ofDigits
    rw [Nat.mem_frobeniusPowerSet_iff]
    refine ⟨r, ?_⟩
    rw [hn_ofDigits]
    simp only [g_fib, Finset.sum_mul]
    have hrew : ∑ s ∈ Finset.range R_max,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r j = s), c j * q ^ s =
        ∑ s ∈ Finset.range R_max,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r j = s), c j * q ^ r j :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hj ↦ by
        rw [(Finset.mem_filter.mp hj).2]
    rw [hrew, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨r j, ?_, rfl⟩⟩
      have hr_le : r j ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ j)
      omega
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
        hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
  · rintro ⟨r, rfl⟩
    let z_F : Fin m → F[X] := fun j ↦ (Polynomial.X : F[X]) ^ (q ^ r j)
    let Q_F : F[X][X] := ∏ j : Fin m, (Polynomial.X + Polynomial.C (z_F j)) ^ c j
    have hQ_F_monic : Q_F.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_add_C _).pow (c j)
    have hQ_F_deg : Q_F.natDegree = C := by
      rw [Polynomial.natDegree_prod_of_monic _ _
        fun j _ ↦ (Polynomial.monic_X_add_C _).pow (c j)]
      refine Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_pow_X_add_C (c j) (z_F j)
    have hQ_F_eval : ∀ a : F, Q_F.eval (Polynomial.C a) =
        (Polynomial.X + Polynomial.C a : F[X]) ^ (∑ j : Fin m, c j * q ^ r j) := fun a ↦ by
      rw [Polynomial.eval_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        add_comm (Polynomial.C a), pow_mul', ← card_pow_X_add_C]
    have hP_eq_Q : P_F = Q_F := by
      have hlt_S₀ : Q_F.natDegree < S₀.card := by rw [hQ_F_deg, hS₀_card]; omega
      rw [eq_sum_lagrange_basis_map_of_natDegree_lt hS₀_inj (Polynomial.C : F →+* F[X])
        Polynomial.C_injective hlt_S₀]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hQ_F_eval (e j)]
    have hL_eq_Q : ∀ k : ℕ, MvPolynomial.eval val_n (L_mv k) =
        algebraMap F[X] F⟮X⟯ (Q_F.coeff k) := fun k ↦ by rw [hL_eval k, ← hP_eq_Q]
    intro f hf
    change MvPolynomial.eval val_n f = 0
    rcases Finset.mem_insert.mp hf with rfl | hf_rest
    · rw [map_sub, map_one, hL_eq_Q C, ← hQ_F_deg, hQ_F_monic.coeff_natDegree, map_one, sub_self]
    · rcases Finset.mem_union.mp hf_rest with hf_interp | hf_vieta
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf_interp
        simp only [eqInterp, map_sub, MvPolynomial.eval_X, map_sum, map_mul, MvPolynomial.eval_C]
        rw [hval_n_eq i, ← hQ_F_eval (e i),
          Polynomial.eval_eq_sum_range' (n := C + 1) (hQ_F_deg ▸ Nat.lt_succ_self C),
          map_sum, sub_eq_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Polynomial.C_pow, mul_comm (Q_F.coeff k), map_mul, RatFunc.algebraMap_C, hL_eq_Q k]
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf_vieta
        have hg_ker : g ∈ kerVieta := hG₀_span ▸ Ideal.subset_span hg
        have hvieta0 : MvPolynomial.weightedVietaAlgHom F⟮X⟯ c g = 0 := hg_ker
        let z_RF : Fin m → F⟮X⟯ := fun j ↦ algebraMap F[X] F⟮X⟯ (z_F j)
        have haeval0 : MvPolynomial.aeval z_RF (MvPolynomial.weightedVietaAlgHom F⟮X⟯ c g) = 0 := by
          rw [hvieta0, map_zero]
        rw [MvPolynomial.aeval_comp_weightedVietaAlgHom] at haeval0
        have hcoeff_z : (fun k : Fin C ↦
            (∏ j : Fin m, (Polynomial.X + Polynomial.C (z_RF j)) ^ c j).coeff k.1) =
            (fun k : Fin C ↦ MvPolynomial.eval val_n (L_mv k.1)) := by
          ext k
          rw [hL_eq_Q k.1, ← Polynomial.coeff_map, Polynomial.map_prod]
          have hprod_eq : (∏ j : Fin m, (Polynomial.X + Polynomial.C (z_RF j)) ^ c j) =
              ∏ j : Fin m, ((Polynomial.X + Polynomial.C (z_F j)) ^ c j).map
                (algebraMap F[X] F⟮X⟯) :=
            Finset.prod_congr rfl fun j _ ↦ by simp [z_RF]
          rw [hprod_eq]
        rw [hcomp_subst g, ← hcoeff_z, haeval0]

/-- Positive non-vacuity witness for Ghioca's hyperplane return set over `(ZMod 3)⟮X⟯`:
`n = 2 = 3 ^ 0 + 3 ^ 0` lies in the return set. -/
public theorem eval_ghiocaHyperplanePoly_zmod_three_two_eq_zero :
    MvPolynomial.eval
      (fun i : Fin 3 ↦ ((ghiocaUnit (ZMod 3) i ^ 2 : ((ZMod 3)⟮X⟯)ˣ) : (ZMod 3)⟮X⟯))
      (ghiocaHyperplanePoly (ZMod 3)) = 0 :=
  (eval_ghiocaHyperplanePoly_pow_eq_zero_iff (p := 3) (by decide) 2).mpr ⟨0, 0, rfl⟩

/-- Negative non-tautology witness for Ghioca's hyperplane return set over `(ZMod 3)⟮X⟯`:
`n = 1` does not lie in the return set. -/
public theorem eval_ghiocaHyperplanePoly_zmod_three_one_ne_zero :
    MvPolynomial.eval
      (fun i : Fin 3 ↦ ((ghiocaUnit (ZMod 3) i ^ 1 : ((ZMod 3)⟮X⟯)ˣ) : (ZMod 3)⟮X⟯))
      (ghiocaHyperplanePoly (ZMod 3)) ≠ 0 := by
  rw [Ne, eval_ghiocaHyperplanePoly_pow_eq_zero_iff (p := 3) (by decide)]
  rintro ⟨n₁, n₂, h⟩
  have := Nat.one_le_pow n₁ 3 (by decide); have := Nat.one_le_pow n₂ 3 (by decide); omega

/-- Concrete instance of the Corvaja–Ghioca–Scanlon–Zannier small-coefficient torus realization
over `(ZMod 5)⟮X⟯` with `m = 2`, `c = ![1, 1]`, and `2 * (1 + 1) = 4 < 5`, cutting out
`Nat.frobeniusPowerSet 5 ![1, 1]`. -/
public theorem exists_zmod_five_small_sum_torus_return_set :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (N : ℕ) (_ : 0 < N) (u : Fin N → ((ZMod 5)⟮X⟯)ˣ)
      (S : Finset (MvPolynomial (Fin N) (ZMod 5)⟮X⟯)),
      ∀ n : ℕ,
        (∀ f ∈ S, MvPolynomial.eval (fun i ↦ ((u i ^ n : ((ZMod 5)⟮X⟯)ˣ) : (ZMod 5)⟮X⟯)) f = 0) ↔
          n ∈ Nat.frobeniusPowerSet 5 ![1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa only [ZMod.card 5] using exists_mvPolynomial_zero_iff_mem_frobeniusPowerSet
    (F := ZMod 5) (by decide : 0 < 2) (by decide : ∀ j : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) j)
    (by rw [ZMod.card 5]; decide)

end RatFunc

namespace Nat

/-- Positive membership witness for the base-`5` two-term Frobenius power set:
`6 = 5 ^ 0 + 5 ^ 1 ∈ Nat.frobeniusPowerSet 5 ![1, 1]`. -/
public theorem six_mem_frobeniusPowerSet_five_one_one :
    6 ∈ frobeniusPowerSet 5 ![1, 1] :=
  ⟨![0, 1], by simp [Fin.sum_univ_two]⟩

/-- Negative non-membership witness for the base-`5` two-term Frobenius power set:
`3 ∉ Nat.frobeniusPowerSet 5 ![1, 1]`. -/
public theorem three_notMem_frobeniusPowerSet_five_one_one : 3 ∉ frobeniusPowerSet 5 ![1, 1] := by
  rintro ⟨v, hv⟩
  have hv' : 3 = 5 ^ v 0 + 5 ^ v 1 := by simpa [Fin.sum_univ_two] using hv
  exact absurd ((digits_sum_eq_two_iff (by decide : 3 ≤ 5) 3).mpr ⟨v 0, v 1, hv'⟩) (by decide)

end Nat
