module

public import PaperLib.FieldTheory.FunctionField.Cartier
public import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Logarithmic Differentials and Cartier's Criterion on Function Fields

Let $\Omega$ be a perfect field of prime characteristic $p$ and $E / \Omega$ an algebraic function
field of one variable in which $\Omega$ is integrally closed. For a unit $u \in E^\times$, its
*logarithmic Kähler differential* is $\mathrm{dlog}(u) = u^{-1} \, du \in \Omega^1_{E / \Omega}$.

This module establishes Jacobson's $p$-th power identity $(D + B)^p = D^p + \mathrm{ad}_D^{p-1}(B) +
B^p$ in associative rings of prime characteristic $p$, proves Cartier's logarithmic differential
criterion characterizing fixed points of the Kähler Cartier operator $C_{\mathrm{K\ddot{a}h}}$
as logarithmic differentials $\mathrm{dlog}(u)$, and constructs the logarithmic derivative group
isomorphism
$$
  \mathrm{Cl}^0(E)[p] \;\simeq_+\;
  \bigl\{\omega \in \Omega_E(0) \;\big|\; C(\omega) = \omega\bigr\}
$$
when $\Omega$ is algebraically closed.

## Main declarations

* `TauCeti.IsFunctionField.kaehlerDlog`, `TauCeti.IsFunctionField.kaehlerDlog_def`: the
  logarithmic Kähler differential $\mathrm{dlog}(u) = u^{-1} \, du \in \Omega^1_{E / \Omega}$ of a
  unit $u \in E^\times$.
* `TauCeti.IsFunctionField.kaehlerCartier_kaehlerDlog`,
  `TauCeti.IsFunctionField.exists_kaehlerDlog_eq_of_kaehlerCartier_eq_self`,
  `TauCeti.IsFunctionField.kaehlerCartier_eq_self_iff_exists_kaehlerDlog`: Cartier's logarithmic
  differential criterion $C_{\mathrm{K\ddot{a}h}}(\omega) = \omega \iff \exists u \in E^\times,\,
  \omega = \mathrm{dlog}(u)$.
* `TauCeti.IsFunctionField.regularCartierFixedSubgroup`,
  `TauCeti.IsFunctionField.regularCartierFixedSubgroup_def`,
  `TauCeti.IsFunctionField.mem_regularCartierFixedSubgroup_iff`: the additive subgroup
  $\Omega_E(0)^{C = \mathrm{id}}$ of global regular differentials fixed by the regular Cartier
  operator.
* `TauCeti.IsFunctionField.torsionByDegreeClassKerEquivCartierFixed`: the logarithmic derivative
  additive group isomorphism $\mathrm{Cl}^0(E)[p] \simeq_+ \Omega_E(0)^{C = \mathrm{id}}$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.IsFunctionField

open Module KaehlerDifferential AlgebraicGeometry PaperLib.FunctionField
open scoped _root_.IntermediateField WithZero

section JacobsonIdentity

private def ringAd {R : Type*} [Ring R] (u : R) : R →+ R where
  toFun x := u * x - x * u
  map_zero' := by simp
  map_add' x y := by noncomm_ring

private lemma ringAd_apply {R : Type*} [Ring R] (u x : R) : ringAd u x = u * x - x * u := (rfl)

private lemma pow_mul_eq_sum_choose_ringAd {R : Type*} [Ring R] (u x : R) (j : ℕ) :
    u ^ j * x =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : R) * (ringAd u)^[i] x * u ^ (j - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep (i : ℕ) :
        u * ((j.choose i : R) * (ringAd u)^[i] x * u ^ (j - i)) =
          (j.choose i : R) * (ringAd u)^[i + 1] x * u ^ (j - i) +
            (j.choose i : R) * (ringAd u)^[i] x * u ^ (j + 1 - i) := by
      have hcomm : u * (j.choose i : R) = (j.choose i : R) * u := (Nat.cast_commute _ u).symm
      have hu : u * (ringAd u)^[i] x = (ringAd u)^[i + 1] x + (ringAd u)^[i] x * u := by
        rw [Function.iterate_succ_apply', ringAd_apply, sub_add_cancel]
      calc
        u * ((j.choose i : R) * (ringAd u)^[i] x * u ^ (j - i))
            = (u * (j.choose i : R)) * (ringAd u)^[i] x * u ^ (j - i) := by
                simp only [mul_assoc]
        _ = (j.choose i : R) * (u * (ringAd u)^[i] x) * u ^ (j - i) := by
              rw [hcomm]; simp only [mul_assoc]
        _ = (j.choose i : R) * ((ringAd u)^[i + 1] x + (ringAd u)^[i] x * u) * u ^ (j - i) := by
              rw [hu]
        _ = (j.choose i : R) * (ringAd u)^[i + 1] x * u ^ (j - i) +
              (j.choose i : R) * (ringAd u)^[i] x * (u * u ^ (j - i)) := by noncomm_ring
        _ = (j.choose i : R) * (ringAd u)^[i + 1] x * u ^ (j - i) +
              (j.choose i : R) * (ringAd u)^[i] x * u ^ (j + 1 - i) := by
              by_cases hij : i ≤ j
              · rw [← pow_succ', show j - i + 1 = j + 1 - i by omega]
              · have hlt : j < i := by omega
                simp [Nat.choose_eq_zero_of_lt hlt]
    calc
      u ^ (j + 1) * x = u * (u ^ j * x) := by rw [pow_succ', mul_assoc]
      _ = ∑ i ∈ Finset.range (j + 1),
            u * ((j.choose i : R) * (ringAd u)^[i] x * u ^ (j - i)) := by rw [ih, Finset.mul_sum]
      _ = (∑ i ∈ Finset.range (j + 1),
              (j.choose i : R) * (ringAd u)^[i + 1] x * u ^ (j - i)) +
            ∑ i ∈ Finset.range (j + 1),
              (j.choose i : R) * (ringAd u)^[i] x * u ^ (j + 1 - i) := by
            simp_rw [hstep, Finset.sum_add_distrib]
      _ = ∑ i ∈ Finset.range (j + 2),
            ((j + 1).choose i : R) * (ringAd u)^[i] x * u ^ (j + 1 - i) := by
            rw [Finset.sum_range_succ (fun i ↦
                  (j.choose i : R) * (ringAd u)^[i + 1] x * u ^ (j - i)) j,
              Finset.sum_range_succ' (fun i ↦
                  (j.choose i : R) * (ringAd u)^[i] x * u ^ (j + 1 - i)) j]
            conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
            simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq,
              Nat.sub_zero, Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
            calc
              _ = ((∑ i ∈ Finset.range j,
                      ((j.choose i : R) * (ringAd u)^[i + 1] x * u ^ (j - i) +
                        (j.choose (i + 1) : R) * (ringAd u)^[i + 1] x *
                          u ^ (j + 1 - (i + 1)))) +
                    (ringAd u)^[j + 1] x) + x * u ^ (j + 1) := by
                      have hgrp : ∀ a b c d : R, (a + b) + (c + d) = ((a + c) + b) + d :=
                        fun a b c d ↦ by abel
                      rw [hgrp, ← Finset.sum_add_distrib]
              _ = (∑ i ∈ Finset.range j,
                    ((j + 1).choose (i + 1) : R) * (ringAd u)^[i + 1] x *
                      u ^ (j + 1 - (i + 1))) +
                  (ringAd u)^[j + 1] x + x * u ^ (j + 1) := by
                  refine congrArg (fun s ↦ (s + (ringAd u)^[j + 1] x) + x * u ^ (j + 1))
                    (Finset.sum_congr rfl fun i _ ↦ ?_)
                  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, add_mul, add_mul,
                    add_comm]

private lemma sum_Ico_choose_eq (i p : ℕ) (hip : i ≤ p) :
    ∑ j ∈ Finset.Ico i p, j.choose i = p.choose (i + 1) := by
  induction p with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hip; simp
  | succ p ih =>
    rcases eq_or_lt_of_le hip with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), Nat.choose_succ_succ, add_comm]

private lemma polynomial_derivative_pow {R : Type*} [Ring R] (U : Polynomial R) (n : ℕ) :
    (U ^ n).derivative =
      ∑ j ∈ Finset.range n, U ^ j * U.derivative * U ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Polynomial.derivative_mul, ih, Finset.mul_sum, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel, add_comm]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', show n - 1 - j = n - (j + 1) by omega]

private lemma polynomial_X_mul_C {R : Type*} [Ring R] (r : R) :
    Polynomial.X * Polynomial.C r = Polynomial.C r * Polynomial.X := by
  ext n; cases n <;> simp

private lemma ringAd_linear_iterate {R : Type*} [Ring R] (D B : R)
    (hcomm : ∀ i : ℕ, Commute B ((ringAd D)^[i] B)) (i : ℕ) :
    (ringAd (Polynomial.C D + Polynomial.C B * Polynomial.X))^[i] (Polynomial.C B) =
      Polynomial.C ((ringAd D)^[i] B) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, ringAd_apply, add_mul, mul_add,
      ← Polynomial.C_mul, ← Polynomial.C_mul]
    have h1 : Polynomial.C ((ringAd D)^[i] B) * (Polynomial.C B * Polynomial.X) =
        Polynomial.C ((ringAd D)^[i] B * B) * Polynomial.X := by
      rw [← mul_assoc, ← Polynomial.C_mul]
    have h2 : Polynomial.C B * Polynomial.X * Polynomial.C ((ringAd D)^[i] B) =
        Polynomial.C ((ringAd D)^[i] B * B) * Polynomial.X := by
      rw [mul_assoc, polynomial_X_mul_C, ← mul_assoc, ← Polynomial.C_mul, (hcomm i).eq]
    rw [h1, h2, add_sub_add_right_eq_sub, ← Polynomial.C_sub, ← ringAd_apply,
      ← Function.iterate_succ_apply' (ringAd D) i B]

private lemma eval_one_mul_C {R : Type*} [Ring R] (P : Polynomial R) (r : R) :
    Polynomial.eval 1 (P * Polynomial.C r) = Polynomial.eval 1 P * r := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [add_mul, ihp, ihq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc (Polynomial.C a),
      Commute.pow_left (polynomial_X_mul_C r) n, ← mul_assoc, ← Polynomial.C_mul]
    simp

private lemma eval_one_mul_X {R : Type*} [Ring R] (P : Polynomial R) :
    Polynomial.eval 1 (P * Polynomial.X) = Polynomial.eval 1 P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [add_mul, ihp, ihq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ]
    simp

private lemma jacobson_add_pow_char {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (D B : R) (hcomm : ∀ i : ℕ, Commute B ((ringAd D)^[i] B)) :
    (D + B) ^ p = D ^ p + (ringAd D)^[p - 1] B + B ^ p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  let U : Polynomial R := Polynomial.C D + Polynomial.C B * Polynomial.X
  have hder : (U ^ p).derivative = Polynomial.C ((ringAd D)^[p - 1] B) := by
    rw [polynomial_derivative_pow, show U.derivative = Polynomial.C B by simp [U]]
    have hexp :
        (∑ j ∈ Finset.range p, U ^ j * Polynomial.C B * U ^ (p - 1 - j)) =
          ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range (j + 1),
            (j.choose i : Polynomial R) * Polynomial.C ((ringAd D)^[i] B) * U ^ (j - i) *
              U ^ (p - 1 - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_mul_eq_sum_choose_ringAd U (Polynomial.C B) j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ringAd_linear_iterate D B hcomm i]
    rw [hexp]
    have hswap :
        (∑ j ∈ Finset.range p, ∑ i ∈ Finset.range (j + 1),
            (j.choose i : Polynomial R) * Polynomial.C ((ringAd D)^[i] B) *
              U ^ (p - 1 - i)) =
          ∑ i ∈ Finset.range p,
            ((∑ j ∈ Finset.Ico i p, j.choose i : ℕ) : Polynomial R) *
              Polynomial.C ((ringAd D)^[i] B) * U ^ (p - 1 - i) := by
      have h1 :
          (∑ j ∈ Finset.range p, ∑ i ∈ Finset.range (j + 1),
              (j.choose i : Polynomial R) * Polynomial.C ((ringAd D)^[i] B) *
                U ^ (p - 1 - i)) =
            ∑ x ∈ (Finset.range p).sigma (fun j ↦ Finset.range (j + 1)),
              (x.1.choose x.2 : Polynomial R) * Polynomial.C ((ringAd D)^[x.2] B) *
                U ^ (p - 1 - x.2) :=
        (Finset.sum_sigma (Finset.range p) (fun j ↦ Finset.range (j + 1))
          (fun x : Σ _ : ℕ, ℕ ↦
            (x.1.choose x.2 : Polynomial R) * Polynomial.C ((ringAd D)^[x.2] B) *
              U ^ (p - 1 - x.2))).symm
      have h2 :
          (∑ i ∈ Finset.range p,
              ((∑ j ∈ Finset.Ico i p, j.choose i : ℕ) : Polynomial R) *
                Polynomial.C ((ringAd D)^[i] B) * U ^ (p - 1 - i)) =
            ∑ x ∈ (Finset.range p).sigma (fun i ↦ Finset.Ico i p),
              (x.2.choose x.1 : Polynomial R) * Polynomial.C ((ringAd D)^[x.1] B) *
                U ^ (p - 1 - x.1) := by
        simp_rw [Nat.cast_sum, Finset.sum_mul]
        exact (Finset.sum_sigma (Finset.range p) (fun i ↦ Finset.Ico i p)
          (fun x : Σ _ : ℕ, ℕ ↦
            (x.2.choose x.1 : Polynomial R) * Polynomial.C ((ringAd D)^[x.1] B) *
              U ^ (p - 1 - x.1))).symm
      rw [h1, h2]
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) (fun x hx ↦ ?_) (fun x y _ _ h ↦ ?_)
        (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
      · rcases x with ⟨a, b⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢; omega
      · exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
      · rcases y with ⟨a, b⟩
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hy ⊢
        refine ⟨⟨b, a⟩, ?_, rfl⟩
        dsimp only
        omega
    have hsplit :
        (∑ j ∈ Finset.range p, ∑ i ∈ Finset.range (j + 1),
            (j.choose i : Polynomial R) * Polynomial.C ((ringAd D)^[i] B) * U ^ (j - i) *
              U ^ (p - 1 - j)) =
          ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range (j + 1),
            (j.choose i : Polynomial R) * Polynomial.C ((ringAd D)^[i] B) *
              U ^ (p - 1 - i) := by
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      have hjlt : j < p := Finset.mem_range.mp hj
      have hilt : i < j + 1 := Finset.mem_range.mp hi
      rw [mul_assoc _ (U ^ (j - i)), ← pow_add, show j - i + (p - 1 - j) = p - 1 - i by omega]
    rw [hsplit, hswap, Finset.sum_eq_single (p - 1)]
    · rw [sum_Ico_choose_eq (p - 1) p (by omega), show p - 1 + 1 = p by omega,
        Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    · intro i hi hip
      have hilt : i < p := Finset.mem_range.mp hi
      rw [sum_Ico_choose_eq i p (by omega)]
      have hp_le_fact : ∀ n : ℕ, p ∣ Nat.factorial n → p ≤ n := fun n ↦ by
        induction n with
        | zero => intro hd; simp at hd; omega
        | succ n ih =>
          intro hd
          rw [Nat.factorial_succ] at hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact Nat.le_of_dvd (Nat.succ_pos _) h1
          · exact Nat.le_succ_of_le (ih h2)
      have hdvd_choose : p ∣ p.choose (i + 1) := by
        have hfact := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ p by omega)
        have hdvd : p ∣ p.choose (i + 1) * Nat.factorial (i + 1) *
            Nat.factorial (p - (i + 1)) := by
          rw [hfact]; exact Nat.dvd_factorial hp.pos le_rfl
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · rcases hp.dvd_mul.mp h1 with h1a | h1b
          · exact h1a
          · exact absurd (hp_le_fact (i + 1) h1b) (by omega)
        · exact absurd (hp_le_fact (p - (i + 1)) h2) (by omega)
      obtain ⟨k, hk⟩ := hdvd_choose
      have hzero : ((p.choose (i + 1) : ℕ) : Polynomial R) = 0 := by
        rw [hk, Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
      rw [hzero, zero_mul, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
  have hcoeff0 : ∀ n : ℕ, (U ^ n).coeff 0 = D ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih, pow_succ]; simp [U]
  have hcoeff_top : ∀ n : ℕ, (U ^ n).coeff n = B ^ n ∧ ∀ k > n, (U ^ n).coeff k = 0 := fun n ↦ by
    induction n with
    | zero => exact ⟨by simp, fun k hk ↦ by simp [Polynomial.coeff_one, show k ≠ 0 by omega]⟩
    | succ n ih =>
      have hmul : U ^ (n + 1) = U ^ n * Polynomial.C D + U ^ n * Polynomial.C B * Polynomial.X := by
        rw [pow_succ, mul_add, ← mul_assoc]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [hmul, Polynomial.coeff_add, Polynomial.coeff_mul_C, ih.2 (n + 1) (by omega),
          zero_mul, zero_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih.1, pow_succ]
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hmul, Polynomial.coeff_add, Polynomial.coeff_mul_C, ih.2 (k' + 1) (by omega),
          zero_mul, zero_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          ih.2 k' (by omega), zero_mul]
  have hcoeff1 : (U ^ p).coeff 1 = (ringAd D)^[p - 1] B := by
    simpa [Polynomial.coeff_derivative] using congrArg (fun q : Polynomial R ↦ q.coeff 0) hder
  have hcoeff_mid : ∀ m : ℕ, 1 ≤ m → m ≤ p - 2 → (U ^ p).coeff (m + 1) = 0 := by
    intro m hm1 hm2
    have h := congrArg (fun q : Polynomial R ↦ q.coeff m) hder
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
      at h
    have hne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    let c : ℕ := (((m + 1 : ℕ) : ZMod p)⁻¹).val
    have hc_mod : ((c * (m + 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne, Nat.cast_one]
    have hmod_eq : c * (m + 1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp hc_mod
    have hc_pos : 0 < c * (m + 1) := by
      refine Nat.mul_pos (Nat.pos_of_ne_zero fun hc0 ↦ ?_) (by omega)
      rw [hc0, zero_mul] at hc_mod
      simp at hc_mod
    obtain ⟨q, hq⟩ : ∃ q, c * (m + 1) = 1 + p * q := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod_eq
      exact ⟨(c * (m + 1)) / p, by have := Nat.div_add_mod (c * (m + 1)) p; omega⟩
    have hinv : (c : R) * ((m + 1 : ℕ) : R) = 1 := by
      have hcast := congrArg (Nat.cast : ℕ → R) hq
      simpa [CharP.cast_eq_zero] using hcast
    have hcomm_m : ((m + 1 : ℕ) : R) * (U ^ p).coeff (m + 1) =
        (U ^ p).coeff (m + 1) * ((m + 1 : ℕ) : R) := (Nat.cast_commute (m + 1) _).eq
    calc
      (U ^ p).coeff (m + 1) = 1 * (U ^ p).coeff (m + 1) := (one_mul _).symm
      _ = (c : R) * (((m + 1 : ℕ) : R) * (U ^ p).coeff (m + 1)) := by rw [← mul_assoc, hinv]
      _ = 0 := by rw [hcomm_m, Nat.cast_add, Nat.cast_one, h, mul_zero]
  have hpoly :
      U ^ p = Polynomial.C (D ^ p) + Polynomial.C ((ringAd D)^[p - 1] B) * Polynomial.X +
        Polynomial.C (B ^ p) * Polynomial.X ^ p := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hcoeff0 p, hp.ne_zero.symm]
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hcoeff1, Nat.ne_of_lt hp.one_lt]
    rcases eq_or_ne k p with hk_eq | hkp
    · subst hk_eq
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [(hcoeff_top k).1, hk0, hk1.symm]
    by_cases hlt : k < p
    · have hk_mid := hcoeff_mid (k - 1) (by omega) (by omega)
      rw [show k - 1 + 1 = k by omega] at hk_mid
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hk_mid, hk0, hk1.symm, hkp]
    · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [(hcoeff_top p).2 k (by omega), hk0, hk1.symm, hkp]
  have heval := congrArg (Polynomial.eval 1) hpoly
  have hevalU : ∀ n : ℕ, Polynomial.eval 1 (U ^ n) = (D + B) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : U ^ (n + 1) = U ^ n * Polynomial.C D + U ^ n * Polynomial.C B * Polynomial.X := by
        rw [pow_succ, mul_add, ← mul_assoc]
      rw [hmul, Polynomial.eval_add, eval_one_mul_C, eval_one_mul_X, eval_one_mul_C, ih, pow_succ]
      exact (mul_add ((D + B) ^ n) D B).symm
  have hterm1 :
      Polynomial.eval 1 (Polynomial.C ((ringAd D)^[p - 1] B) * Polynomial.X) =
        (ringAd D)^[p - 1] B := by
    rw [eval_one_mul_X, Polynomial.eval_C]
  have hterm2 : Polynomial.eval 1 (Polynomial.C (B ^ p) * Polynomial.X ^ p) = B ^ p := by
    have hpow : ∀ m : ℕ, Polynomial.eval 1 (Polynomial.C (B ^ p) * Polynomial.X ^ m) = B ^ p :=
      fun m ↦ by
        induction m with
        | zero => rw [pow_zero, mul_one, Polynomial.eval_C]
        | succ m ihm => rw [pow_succ, ← mul_assoc, eval_one_mul_X, ihm]
    exact hpow p
  rw [hevalU p, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C, hterm1, hterm2]
    at heval
  exact heval

end JacobsonIdentity

section KaehlerDlogBasic

/-- The *logarithmic Kähler differential*
$\mathrm{dlog}(u) = u^{-1} \, du \in \Omega^1_{E / \Omega}$ of a unit $u \in E^\times$. -/
def kaehlerDlog {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E] (u : Eˣ) : Ω[E⁄Ω] :=
  (u⁻¹ : Eˣ).val • D Ω E u.val

/-- Definitional unfolding of `TauCeti.IsFunctionField.kaehlerDlog`. -/
theorem kaehlerDlog_def {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E] (u : Eˣ) :
    kaehlerDlog (Ω := Ω) (E := E) u = (u⁻¹ : Eˣ).val • D Ω E u.val := (rfl)

/-- The logarithmic differential of $1 \in E^\times$ vanishes. -/
@[simp, grind =]
theorem kaehlerDlog_one {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E] :
    kaehlerDlog (Ω := Ω) (E := E) 1 = 0 := by simp [kaehlerDlog]

/-- Logarithmic differentiation converts products in $E^\times$ into sums in
$\Omega^1_{E/\Omega}$. -/
theorem kaehlerDlog_mul {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E] (u v : Eˣ) :
    kaehlerDlog (Ω := Ω) (E := E) (u * v) =
      kaehlerDlog (Ω := Ω) (E := E) u + kaehlerDlog (Ω := Ω) (E := E) v := by
  rw [kaehlerDlog_def, kaehlerDlog_def, kaehlerDlog_def, mul_inv_rev, Units.val_mul, Units.val_mul,
    Derivation.leibniz, smul_add, smul_smul, smul_smul]
  have hv : (v⁻¹ : Eˣ).val * (u⁻¹ : Eˣ).val * u.val = (v⁻¹ : Eˣ).val := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hu : (v⁻¹ : Eˣ).val * (u⁻¹ : Eˣ).val * v.val = (u⁻¹ : Eˣ).val := by
    calc
      (v⁻¹ : Eˣ).val * (u⁻¹ : Eˣ).val * v.val
          = (u⁻¹ : Eˣ).val * ((v⁻¹ : Eˣ).val * v.val) := by ring
      _ = (u⁻¹ : Eˣ).val := by rw [Units.inv_mul, mul_one]
  rw [hv, hu, add_comm]

/-- Logarithmic differentiation negates inverses in $E^\times$. -/
theorem kaehlerDlog_inv {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E] (u : Eˣ) :
    kaehlerDlog (Ω := Ω) (E := E) u⁻¹ = -kaehlerDlog (Ω := Ω) (E := E) u :=
  eq_neg_of_add_eq_zero_left ((kaehlerDlog_mul u⁻¹ u).symm.trans (by simp))

/-- Logarithmic differentiation is $\mathbb{Z}$-linear on powers in $E^\times$. -/
theorem kaehlerDlog_zpow {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E] (u : Eˣ) (n : ℤ) :
    kaehlerDlog (Ω := Ω) (E := E) (u ^ n) = n • kaehlerDlog (Ω := Ω) (E := E) u := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, kaehlerDlog_mul, ih, add_zsmul, one_zsmul]
  | pred n ih => rw [zpow_sub_one, kaehlerDlog_mul, kaehlerDlog_inv, ih, sub_zsmul, one_zsmul]

/-- In characteristic $p$, the logarithmic differential of a $p$-th power vanishes. -/
@[simp, grind =]
theorem kaehlerDlog_pow_char {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E]
    (p : ℕ) [CharP Ω p] (u : Eˣ) :
    kaehlerDlog (Ω := Ω) (E := E) (u ^ p) = 0 := by
  have h : kaehlerDlog (Ω := Ω) (E := E) (u ^ (p : ℤ)) =
      (p : ℤ) • kaehlerDlog (Ω := Ω) (E := E) u := kaehlerDlog_zpow u p
  rw [zpow_natCast] at h
  rw [h, ← Int.cast_smul_eq_zsmul Ω p, Int.cast_natCast, CharP.cast_eq_zero, zero_smul]

end KaehlerDlogBasic

section LogarithmicCriterion

variable {Ω E : Type*} [Field Ω] [PerfectField Ω] [Field E] [Algebra Ω E]

/-- Every logarithmic Kähler differential $\mathrm{dlog}(u)$ ($u \in E^\times$) is fixed by the
Kähler Cartier operator $C_{\mathrm{K\ddot{a}h}}$. -/
theorem kaehlerCartier_kaehlerDlog (hE : IsFunctionField Ω E)
    (hex : IsIntegrallyClosedIn Ω E) (p : ℕ) [Fact p.Prime] [CharP Ω p] (u : Eˣ) :
    kaehlerCartier hE hex p (kaehlerDlog (Ω := Ω) (E := E) u) =
      kaehlerDlog (Ω := Ω) (E := E) u := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hunit : (u⁻¹ : Eˣ).val = ((u⁻¹ : Eˣ).val) ^ p * (u.val) ^ (p - 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_neg_one]
    congr 1; omega
  rw [kaehlerDlog_def]
  conv_lhs => rw [hunit]
  rw [mul_smul, kaehlerCartier_pow_smul, kaehlerCartier_pow_pred_smul_D]

/-- **Cartier's logarithmic differential criterion (sufficiency)**: if a Kähler differential
$\omega \in \Omega^1_{E / \Omega}$ satisfies $C_{\mathrm{K\ddot{a}h}}(\omega) = \omega$, then
$\omega = \mathrm{dlog}(u)$ for some unit $u \in E^\times$. -/
theorem exists_kaehlerDlog_eq_of_kaehlerCartier_eq_self (hE : IsFunctionField Ω E)
    (hex : IsIntegrallyClosedIn Ω E) (p : ℕ) [Fact p.Prime] [CharP Ω p] {ω : Ω[E⁄Ω]}
    (hω : kaehlerCartier hE hex p ω = ω) :
    ∃ u : Eˣ, kaehlerDlog (Ω := Ω) (E := E) u = ω := by
  have _ : CharP E p := charP_of_injective_algebraMap' Ω p
  have hp : p.Prime := Fact.out
  obtain ⟨x, hx, hsep⟩ := hE.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep
  set φ : E := (kaehlerBasisOfSeparating hx).coord () ω
  have hω_eq : ω = φ • D Ω E x := by
    simpa [φ, Module.Basis.coord_apply, kaehlerBasisOfSeparating_apply] using
      ((kaehlerBasisOfSeparating hx).sum_repr ω).symm
  let sMax : Fin p := ⟨p - 1, Nat.sub_lt hp.pos one_pos⟩
  have hφ_coeff : separatingPBasisCoeff hE p (x := x) φ sMax = φ := by
    have hC := hω
    rw [hω_eq, kaehlerCartier_smul_D_ofSeparating hE hex p hx φ] at hC
    exact smul_left_injective E (D_ne_zero_of_separating hx) hC
  let ψ : E := φ * x
  let D_x : AddMonoid.End E :=
    { toFun y := x * derivativeOfSeparating hx y
      map_add' y z := by rw [map_add, mul_add]
      map_zero' := by simp }
  have hD_leib (a b : E) : D_x (a * b) = a * D_x b + D_x a * b := by
    change x * derivativeOfSeparating hx (a * b) =
      a * (x * derivativeOfSeparating hx b) + (x * derivativeOfSeparating hx a) * b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have hD_pow_char (a : E) : D_x (a ^ p) = 0 := by
    change x * derivativeOfSeparating hx (a ^ p) = 0
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul E, CharP.cast_eq_zero, zero_smul,
      mul_zero]
  have hD_pow_x (s : ℕ) : D_x (x ^ s) = (s : E) * x ^ s := by
    change x * derivativeOfSeparating hx (x ^ s) = (s : E) * x ^ s
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rw [Derivation.leibniz_pow, derivativeOfSeparating_self, ← Nat.cast_smul_eq_nsmul E,
        smul_eq_mul, smul_eq_mul, mul_one]
      calc
        x * ((s : E) * x ^ (s - 1)) = (s : E) * (x * x ^ (s - 1)) := by ring
        _ = (s : E) * x ^ s := by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)]
  have hD_pow_char_mul (a : E) (s : ℕ) : D_x (a ^ p * x ^ s) = (s : E) * (a ^ p * x ^ s) := by
    rw [hD_leib, hD_pow_char, hD_pow_x, zero_mul, add_zero]; ring
  have hD_iter_basis (a : E) (s k : ℕ) :
      D_x^[k] (a ^ p * x ^ s) = ((s : E) ^ k) * (a ^ p * x ^ s) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hnsmul : D_x ((s : E) ^ k * (a ^ p * x ^ s)) =
          (s : E) ^ k * D_x (a ^ p * x ^ s) := by
        have h1 : D_x ((s ^ k : ℕ) • (a ^ p * x ^ s)) =
            (s ^ k : ℕ) • D_x (a ^ p * x ^ s) := map_nsmul D_x (s ^ k) (a ^ p * x ^ s)
        rw [← Nat.cast_smul_eq_nsmul E, ← Nat.cast_smul_eq_nsmul E, Nat.cast_pow,
          smul_eq_mul, smul_eq_mul] at h1
        exact h1
      rw [Function.iterate_succ_apply', ih, hnsmul, hD_pow_char_mul, ← mul_assoc,
        (pow_succ (s : E) k).symm]
  have hD_iter_pow_char (z : E) : D_x^[p] z = D_x z := by
    conv_lhs => rw [← sum_separatingPBasisCoeff_pow_mul_eq hE p (x := x) z]
    conv_rhs => rw [← sum_separatingPBasisCoeff_pow_mul_eq hE p (x := x) z]
    have hiter_sum (k : ℕ) (f : Fin p → E) :
        D_x^[k] (∑ s : Fin p, f s) = ∑ s : Fin p, D_x^[k] (f s) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ (Function.iterate_succ_apply' D_x k (f s)).symm
    rw [hiter_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hD_iter_basis, hD_pow_char_mul]
    congr 1
    have hflt : ((s : ℕ) : ZMod p) ^ p = ((s : ℕ) : ZMod p) := ZMod.pow_card _
    have hcast := congrArg (ZMod.castHom (dvd_rfl) E) hflt
    simpa only [map_pow, map_natCast] using hcast
  have hψ_rel : D_x^[p - 1] ψ + ψ ^ p = ψ := by
    have hψ_exp : ψ = ψ ^ p + ∑ s ∈ Finset.univ.erase sMax,
        (separatingPBasisCoeff hE p (x := x) φ s) ^ p * x ^ ((s : ℕ) + 1) := by
      have hmul : ψ = (∑ s : Fin p,
          (separatingPBasisCoeff hE p (x := x) φ s) ^ p * x ^ (s : ℕ)) * x := by
        rw [sum_separatingPBasisCoeff_pow_mul_eq hE p (x := x) φ]
      conv_lhs => rw [hmul]
      rw [Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sMax), hφ_coeff]
      have hmax : φ ^ p * x ^ (sMax : ℕ) * x = ψ ^ p := by
        calc
          φ ^ p * x ^ (sMax : ℕ) * x = φ ^ p * (x ^ (sMax : ℕ) * x) := by ring
          _ = φ ^ p * x ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
          _ = ψ ^ p := by rw [mul_pow]
      rw [hmax]
      exact congrArg (ψ ^ p + ·) (Finset.sum_congr rfl fun s _ ↦ by rw [pow_succ]; ring)
    have hD_zero (k : ℕ) : D_x^[k] 0 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    have hD_ψ_pow : D_x^[p - 1] (ψ ^ p) = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hp.one_lt)
      rw [hd, Function.iterate_succ_apply, hD_pow_char, hD_zero]
    have hD_tail : D_x^[p - 1] (∑ s ∈ Finset.univ.erase sMax,
        (separatingPBasisCoeff hE p (x := x) φ s) ^ p * x ^ ((s : ℕ) + 1)) =
        ∑ s ∈ Finset.univ.erase sMax,
          (separatingPBasisCoeff hE p (x := x) φ s) ^ p * x ^ ((s : ℕ) + 1) := by
      have hiter_erase (k : ℕ) (f : Fin p → E) :
          D_x^[k] (∑ s ∈ Finset.univ.erase sMax, f s) =
            ∑ s ∈ Finset.univ.erase sMax, D_x^[k] (f s) := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ (Function.iterate_succ_apply' D_x k (f s)).symm
      rw [hiter_erase]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hD_iter_basis]
      have hne : (s : ℕ) ≠ p - 1 := fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)
      have hlt : (s : ℕ) + 1 < p := by have := s.2; omega
      have hsne : (((s : ℕ) + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hlt
      have hcast := congrArg (ZMod.castHom (dvd_rfl) E) (ZMod.pow_card_sub_one_eq_one hsne)
      simp only [map_pow, map_one, map_natCast] at hcast
      rw [hcast, one_mul]
    have hiter_add (k : ℕ) (a b : E) : D_x^[k] (a + b) = D_x^[k] a + D_x^[k] b := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
    calc
      D_x^[p - 1] ψ + ψ ^ p
          = D_x^[p - 1] (ψ ^ p + ∑ s ∈ Finset.univ.erase sMax,
              (separatingPBasisCoeff hE p (x := x) φ s) ^ p * x ^ ((s : ℕ) + 1)) + ψ ^ p := by
              conv_lhs => arg 1; rw [hψ_exp]
      _ = ψ := by
          rw [hiter_add, hD_ψ_pow, hD_tail, zero_add, add_comm]
          exact hψ_exp.symm
  let mulL (y : E) : AddMonoid.End E := AddMonoidHom.mulLeft y
  let L : AddMonoid.End E := D_x - mulL ψ
  have had_mulL (y : E) : ringAd D_x (mulL y) = mulL (D_x y) := by
    ext u; change D_x (y * u) - y * D_x u = D_x y * u; rw [hD_leib]; ring
  have had_neg_iter (i : ℕ) : (ringAd D_x)^[i] (-mulL ψ) = -mulL (D_x^[i] ψ) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, ringAd_apply, mul_neg D_x,
        neg_mul (mulL (D_x^[i] ψ)), sub_neg_eq_add, neg_add_eq_sub, ← neg_sub,
        ← ringAd_apply, had_mulL, (Function.iterate_succ_apply' D_x i ψ).symm]
  have hcomm_ψ (i : ℕ) : Commute (-mulL ψ) ((ringAd D_x)^[i] (-mulL ψ)) := by
    rw [had_neg_iter]
    ext u
    change -(ψ * -((D_x^[i] ψ) * u)) = -((D_x^[i] ψ) * -(ψ * u))
    ring
  have hnat_apply (n : ℕ) (u : E) : (n : AddMonoid.End E) u = (n : E) * u := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : ((n + 1 : ℕ) : AddMonoid.End E) u =
          (n : AddMonoid.End E) u + (1 : AddMonoid.End E) u := by
        rw [Nat.cast_succ]; rfl
      have hone : (1 : AddMonoid.End E) u = u := rfl
      rw [hsucc, ih, hone, Nat.cast_succ]
      ring
  have _ : CharP (AddMonoid.End E) p := ⟨fun n ↦ by
    rw [DFunLike.ext_iff]
    constructor
    · intro h
      have h1 : (n : AddMonoid.End E) (1 : E) = (0 : AddMonoid.End E) (1 : E) := h 1
      have h0 : (0 : AddMonoid.End E) (1 : E) = 0 := rfl
      rw [hnat_apply, mul_one, h0, CharP.cast_eq_zero_iff E p] at h1
      exact h1
    · intro h u
      have hz : (0 : AddMonoid.End E) u = 0 := rfl
      rw [hz, hnat_apply, (CharP.cast_eq_zero_iff E p n).mpr h, zero_mul]⟩
  have hL_pow : L ^ p = L := by
    have hjac := jacobson_add_pow_char p D_x (-mulL ψ) hcomm_ψ
    rw [← sub_eq_add_neg, had_neg_iter] at hjac
    ext u
    have hu := DFunLike.congr_fun hjac u
    have hDp : (D_x ^ p) u = D_x u := by
      have h1 : ∀ n : ℕ, (D_x ^ n) u = D_x^[n] u := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Function.iterate_succ_apply' D_x n]
          change D_x ((D_x ^ n) u) = D_x (D_x^[n] u)
          rw [ih]
      rw [h1, hD_iter_pow_char]
    have hMp : ((-mulL ψ) ^ p) u = -(ψ ^ p * u) := by
      have h1 : ∀ n : ℕ, ((-mulL ψ) ^ n) u = (-ψ) ^ n * u := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ']
          change (-mulL ψ) (((-mulL ψ) ^ n) u) = (-ψ) ^ (n + 1) * u
          rw [ih]
          change -(ψ * ((-ψ) ^ n * u)) = (-ψ) ^ (n + 1) * u
          rw [pow_succ']
          ring
      rw [h1, neg_pow]
      have hneg1 : (-1 : E) ^ p = -1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · norm_num; exact (CharTwo.neg_eq (1 : E)).symm
        · exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
      rw [hneg1]
      ring
    have hu' : (L ^ p) u = (D_x ^ p) u + -(D_x^[p - 1] ψ * u) + ((-mulL ψ) ^ p) u :=
      hu.trans ((AddMonoidHom.add_apply _ _ u).trans
        (congrArg (· + ((-mulL ψ) ^ p) u) (AddMonoidHom.add_apply _ _ u)))
    rw [hDp, hMp] at hu'
    calc
      (L ^ p) u = D_x u - (D_x^[p - 1] ψ + ψ ^ p) * u := by linear_combination hu'
      _ = L u := by rw [hψ_rel]; rfl
  have hex_ker : ∃ u : E, u ≠ 0 ∧ L u = 0 := by
    by_contra hno; push Not at hno
    have hL_inj : Function.Injective L := fun a b hab ↦ by
      rw [← sub_eq_zero, ← map_sub] at hab
      by_contra hne; exact hno (a - b) (sub_ne_zero.mpr hne) hab
    have hL_pred (w : E) : (L ^ (p - 1)) w = w := by
      apply hL_inj
      have h1 : L ((L ^ (p - 1)) w) = (L ^ p) w := by
        rw [← Nat.sub_add_cancel hp.one_le, pow_succ']; rfl
      rw [h1, hL_pow]
    let fZ : ZMod p →+* AddMonoid.End E := ZMod.castHom (dvd_rfl) (AddMonoid.End E)
    have hfZ_apply (c : ZMod p) (u : E) : fZ c u = (c.val : E) * u := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      rw [map_natCast, hnat_apply]
    have hL_shift (k : ℕ) (u : E) :
        L (x ^ k * u) = x ^ k * ((L + fZ ((k : ℕ) : ZMod p)) u) := by
      change D_x (x ^ k * u) - ψ * (x ^ k * u) =
        x ^ k * (D_x u - ψ * u + fZ ((k : ℕ) : ZMod p) u)
      rw [map_natCast, hnat_apply, hD_leib, hD_pow_x]
      ring
    have hL_shift_pow (k j : ℕ) (u : E) :
        (L ^ j) (x ^ k * u) = x ^ k * (((L + fZ ((k : ℕ) : ZMod p)) ^ j) u) := by
      induction j generalizing u with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', pow_succ']
        change L ((L ^ j) (x ^ k * u)) =
          x ^ k * ((L + fZ ((k : ℕ) : ZMod p)) (((L + fZ ((k : ℕ) : ZMod p)) ^ j) u))
        rw [ih, hL_shift]
    let evL : Polynomial (ZMod p) →+* AddMonoid.End E := Polynomial.eval₂RingHom' fZ L (fun c ↦ by
      ext u
      change fZ c (L u) = L (fZ c u)
      simp only [hfZ_apply, ← smul_eq_mul, Nat.cast_smul_eq_nsmul E]
      exact (map_nsmul L c.val u).symm)
    have haeval (a : ZMod p) :
        evL ((Polynomial.X + Polynomial.C a) ^ (p - 1) - 1) 1 = 0 := by
      have h1 := hL_pred (x ^ a.val)
      have h1' : (L ^ (p - 1)) (x ^ a.val * 1) = x ^ a.val * 1 := by simpa only [mul_one] using h1
      rw [hL_shift_pow, ZMod.natCast_zmod_val] at h1'
      have h2 := mul_left_cancel₀ (pow_ne_zero a.val hx.ne_zero) h1'
      have hev_eq : evL ((Polynomial.X + Polynomial.C a) ^ (p - 1) - 1) =
          (L + fZ a) ^ (p - 1) - 1 := by
        rw [map_sub evL, map_pow evL, map_add evL, map_one evL]
        have hX : evL Polynomial.X = L := Polynomial.eval₂_X fZ L
        have hC : evL (Polynomial.C a) = fZ a := Polynomial.eval₂_C fZ L
        rw [hX, hC]
      rw [hev_eq]
      change ((L + fZ a) ^ (p - 1)) 1 - 1 = 0
      exact sub_eq_zero.mpr h2
    let f (a : ZMod p) : Polynomial (ZMod p) := (Polynomial.X + Polynomial.C a) ^ (p - 1) - 1
    let I : Ideal (Polynomial (ZMod p)) := Ideal.span (Set.range f)
    have h1mem : (1 : Polynomial (ZMod p)) ∈ I := by
      let g : Polynomial (ZMod p) := Submodule.IsPrincipal.generator I
      have hg_mem : g ∈ I := Submodule.IsPrincipal.generator_mem I
      have hg_dvd (a : ZMod p) : g ∣ f a := by
        obtain ⟨r, hr⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp
          (Ideal.subset_span ⟨a, rfl⟩ : f a ∈ I)
        exact ⟨r, hr.trans (mul_comm r g)⟩
      have hf0_ne : f 0 ≠ 0 := fun h0 ↦ by
        have he := congrArg (Polynomial.eval (0 : ZMod p)) h0
        simp [f, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at he
      have hg_ne : g ≠ 0 := fun hg0 ↦ hf0_ne (by
        have h0 := hg_dvd 0; rw [hg0] at h0; exact zero_dvd_iff.mp h0)
      by_cases hg_unit : IsUnit g
      · exact Ideal.eq_top_of_isUnit_mem I hg_mem hg_unit ▸ Submodule.mem_top
      · obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_unit hg_ne
        have hq_dvd_xp : q ∣ Polynomial.X ^ p - Polynomial.X := by
          refine dvd_trans (dvd_trans hq_dvd (hg_dvd 0)) ?_
          have hmul : Polynomial.X ^ p - Polynomial.X =
              Polynomial.X * ((Polynomial.X + Polynomial.C (0 : ZMod p)) ^ (p - 1) - 1) := by
            simp only [map_zero, add_zero, mul_sub, mul_one, ← pow_succ',
              Nat.sub_add_cancel hp.one_le]
          rw [hmul]; exact dvd_mul_left _ _
        have hdeg_xp : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).natDegree = p := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hp.one_lt),
            Polynomial.natDegree_X_pow]
        have hne0_xp : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0 :=
          Polynomial.ne_zero_of_natDegree_gt (by rw [hdeg_xp]; exact hp.pos)
        have hroots_eq : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).roots =
            Finset.univ.val := by
          refine (Multiset.eq_of_le_of_card_le ?_ ?_).symm
          · exact Multiset.le_iff_count.mpr fun b ↦ by
              rw [Multiset.count_eq_one_of_mem (Finset.univ : Finset (ZMod p)).nodup
                (Finset.mem_univ b), Nat.one_le_iff_ne_zero, Multiset.count_ne_zero,
                Polynomial.mem_roots hne0_xp]
              simp [ZMod.pow_card]
          · rw [Finset.card_val, Finset.card_univ, ZMod.card]
            exact (Polynomial.card_roots' _).trans (le_of_eq hdeg_xp)
        have hsplits : Polynomial.Splits (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) :=
          Polynomial.splits_iff_card_roots.mpr (by rw [hroots_eq, Finset.card_val,
            Finset.card_univ, ZMod.card, hdeg_xp])
        have hprod : Polynomial.X ^ p - Polynomial.X =
            ∏ b : ZMod p, (Polynomial.X - Polynomial.C b) := by
          have hmonic : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).Monic :=
            Polynomial.monic_X_pow_sub (by
              rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr hp.one_lt)
          have heq := hsplits.eq_prod_roots_of_monic hmonic
          rw [hroots_eq] at heq
          exact heq
        rw [hprod] at hq_dvd_xp
        have hdvd_prod : ∀ s : Finset (ZMod p),
            q ∣ ∏ b ∈ s, (Polynomial.X - Polynomial.C b) →
              ∃ b ∈ s, q ∣ (Polynomial.X - Polynomial.C b) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro h1; exact False.elim (hq_irr.not_isUnit (isUnit_of_dvd_one h1))
          | @insert b s hb ih =>
            rw [Finset.prod_insert hb]
            intro hd
            rcases hq_irr.prime.dvd_mul.mp hd with hqb | hqs
            · exact ⟨b, Finset.mem_insert_self b s, hqb⟩
            · obtain ⟨b', hb', hqb'⟩ := ih hqs
              exact ⟨b', Finset.mem_insert_of_mem hb', hqb'⟩
        obtain ⟨b, -, hq_dvd_lin⟩ := hdvd_prod Finset.univ hq_dvd_xp
        have hlin_dvd_q : (Polynomial.X - Polynomial.C b) ∣ q :=
          hq_irr.dvd_symm (Polynomial.irreducible_X_sub_C b) hq_dvd_lin
        have hlin_dvd_fb : (Polynomial.X - Polynomial.C b) ∣ f (-b) :=
          dvd_trans (dvd_trans hlin_dvd_q hq_dvd) (hg_dvd (-b))
        obtain ⟨r, hr⟩ := hlin_dvd_fb
        have heval_b := congrArg (Polynomial.eval b) hr
        simp [f, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at heval_b
    let ann : Ideal (Polynomial (ZMod p)) :=
      { carrier := {P | evL P 1 = 0}
        zero_mem' := by simp
        add_mem' {P Q} hP hQ := by
          rw [Set.mem_ofPred_eq] at hP hQ ⊢
          rw [map_add]
          exact (congrArg₂ (· + ·) hP hQ).trans (add_zero 0)
        smul_mem' P {Q} hQ := by
          rw [Set.mem_ofPred_eq] at hQ ⊢
          change evL (P * Q) 1 = 0
          rw [map_mul]
          change evL P (evL Q 1) = 0
          rw [hQ, map_zero] }
    have h1ann : (1 : Polynomial (ZMod p)) ∈ ann :=
      Ideal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact haeval a) h1mem
    exact (one_ne_zero : (1 : E) ≠ 0) (by simp [ann] at h1ann)
  obtain ⟨u, hu0, hLu⟩ := hex_ker
  refine ⟨Units.mk0 u hu0, ?_⟩
  have hDu' : derivativeOfSeparating hx u = φ * u := mul_left_cancel₀ hx.ne_zero <| by
    calc
      x * derivativeOfSeparating hx u = (φ * x) * u := sub_eq_zero.mp hLu
      _ = x * (φ * u) := by ring
  rw [kaehlerDlog_def, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_mk0,
    ← derivativeOfSeparating_smul_D hx u, hDu', smul_smul, hω_eq]
  congr 1; field_simp [hu0]

/-- **Cartier's logarithmic differential criterion**: a Kähler differential $\omega \in
\Omega^1_{E / \Omega}$ is fixed by $C_{\mathrm{K\ddot{a}h}}$ if and only if $\omega =
\mathrm{dlog}(u)$ for some unit $u \in E^\times$. -/
theorem kaehlerCartier_eq_self_iff_exists_kaehlerDlog (hE : IsFunctionField Ω E)
    (hex : IsIntegrallyClosedIn Ω E) (p : ℕ) [Fact p.Prime] [CharP Ω p] (ω : Ω[E⁄Ω]) :
    kaehlerCartier hE hex p ω = ω ↔ ∃ u : Eˣ, kaehlerDlog (Ω := Ω) (E := E) u = ω :=
  ⟨exists_kaehlerDlog_eq_of_kaehlerCartier_eq_self hE hex p,
    fun ⟨u, hu⟩ ↦ hu ▸ kaehlerCartier_kaehlerDlog hE hex p u⟩

end LogarithmicCriterion

section TorsionCartierEquiv

/-! ### Logarithmic derivative isomorphism
$\mathrm{Cl}^0(E)[p] \simeq_+ \Omega_E(0)^{C = \mathrm{id}}$ -/

/-- The additive subgroup of global regular Weil differentials $\Omega_E(0) = H^0(C, \Omega^1)$
fixed by the regular Cartier operator $C$. -/
def regularCartierFixedSubgroup {Ω E : Type*} [Field Ω] [PerfectField Ω] [Field E]
    [Algebra Ω E] (p : ℕ) [Fact p.Prime] [CharP Ω p] :
    AddSubgroup ↥(weilDifferentialFiltration (0 : Divisor Ω E)) where
  carrier := {ω | regularCartier p ω = ω}
  zero_mem' := map_zero _
  add_mem' {ω η} hω hη := by
    rw [Set.mem_ofPred_eq] at hω hη ⊢
    rw [map_add, hω, hη]
  neg_mem' {ω} hω := by
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [map_neg, hω]

/-- Definitional unfolding of `TauCeti.IsFunctionField.regularCartierFixedSubgroup`. -/
theorem regularCartierFixedSubgroup_def {Ω E : Type*} [Field Ω] [PerfectField Ω] [Field E]
    [Algebra Ω E] (p : ℕ) [Fact p.Prime] [CharP Ω p] :
    (regularCartierFixedSubgroup (Ω := Ω) (E := E) p :
      Set ↥(weilDifferentialFiltration (0 : Divisor Ω E))) = {ω | regularCartier p ω = ω} := (rfl)

/-- Membership in `regularCartierFixedSubgroup p` means being fixed by `regularCartier p`. -/
@[simp, grind =]
theorem mem_regularCartierFixedSubgroup_iff {Ω E : Type*} [Field Ω] [PerfectField Ω] [Field E]
    [Algebra Ω E] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (ω : ↥(weilDifferentialFiltration (0 : Divisor Ω E))) :
    ω ∈ regularCartierFixedSubgroup p ↔ regularCartier p ω = ω := Iff.rfl

private lemma kaehlerDlog_mem_range_map_of_ord_eq_zero {Ω E : Type*} [Field Ω] [Field E]
    [Algebra Ω E] (P : Place Ω E) {v : Eˣ} (hv0 : P.ord (v : E) = 0) :
    kaehlerDlog (Ω := Ω) (E := E) v ∈ (KaehlerDifferential.map Ω Ω P.integers E).range := by
  have hv_mem : (v : E) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hv0.ge
  have hvinv_mem : ((v⁻¹ : Eˣ) : E) ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, Units.val_inv_eq_inv_val, P.ord_inv, hv0, neg_zero]
  refine ⟨(⟨((v⁻¹ : Eˣ) : E), hvinv_mem⟩ : P.integers) •
    D Ω P.integers ⟨(v : E), hv_mem⟩, ?_⟩
  rw [map_smul, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_smul E]; rfl

/-- If $\mathrm{div}(u) = p D$, then the Weil differential corresponding to $\mathrm{dlog}(u)$
is regular everywhere. -/
lemma kaehlerDlog_mem_weilDifferentialFiltration_zero {Ω E : Type*} [Field Ω]
    [PerfectField Ω] [Field E] [Algebra Ω E] (hE : IsFunctionField Ω E)
    (hex : IsIntegrallyClosedIn Ω E) (p : ℕ) [CharP Ω p]
    {x : E} (hx : Transcendental Ω x) [Algebra.IsSeparable Ω⟮x⟯ E]
    {D : Divisor Ω E} {u : Eˣ} (hu : Divisor.principal hE u = (p : ℤ) • D) :
    (kaehlerDifferentialEquivWeilDifferentialOfSeparating hE hex hx
        (kaehlerDlog (Ω := Ω) (E := E) u) : Module.Dual Ω ↥(repartitionSpace Ω E)) ∈
      weilDifferentialFiltration (0 : Divisor Ω E) := by
  set ω := kaehlerDifferentialEquivWeilDifferentialOfSeparating hE hex hx
    (kaehlerDlog (Ω := Ω) (E := E) u)
  rcases eq_or_ne (ω : Module.Dual Ω ↥(repartitionSpace Ω E)) 0 with hω0 | hω0
  · rw [hω0]; exact Submodule.zero_mem _
  · rw [mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hE hex ω.2 hω0 0,
      WeilDivisor.le_iff]
    intro P
    rw [WeilDivisor.coeff_zero, coeff_weilDifferentialDivisor,
      ← P.mem_range_map_iff_weilDifferentialOrder_nonneg hE hex hx ω hω0,
      LinearEquiv.symm_apply_apply]
    obtain ⟨t, ht⟩ := P.exists_isUniformizer
    have ht_ord : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
    have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at ht_ord; norm_num at ht_ord
    have hord_u : P.ord (u : E) = (p : ℤ) * D.coeff P := by
      rw [← Divisor.coeff_principal hE u P, hu, WeilDivisor.coeff_zsmul]
    let tUnit : Eˣ := Units.mk0 t ht0
    let v : Eˣ := u * (tUnit ^ D.coeff P)⁻¹ ^ p
    have hv_ord : P.ord (v : E) = 0 := by
      simp only [v, tUnit, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        Units.val_zpow_eq_zpow_val, Units.val_mk0]
      rw [P.ord_mul u.ne_zero (pow_ne_zero p (inv_ne_zero (zpow_ne_zero _ ht0))),
        P.ord_pow, P.ord_inv, P.ord_zpow, ht_ord, hord_u]; ring
    have hdlog_eq : kaehlerDlog (Ω := Ω) (E := E) u = kaehlerDlog (Ω := Ω) (E := E) v := by
      have hu_eq : u = v * (tUnit ^ D.coeff P) ^ p := by simp [v]
      rw [hu_eq, kaehlerDlog_mul, kaehlerDlog_pow_char p, add_zero]
    rw [hdlog_eq]; exact kaehlerDlog_mem_range_map_of_ord_eq_zero P hv_ord

/-- If the Weil differential corresponding to $\mathrm{dlog}(u)$ is regular, then
$\mathrm{div}(u) = p D$ for some degree-zero divisor $D$. -/
lemma exists_divisor_eq_principal_of_kaehlerDlog_mem_zero {Ω E : Type*} [Field Ω]
    [IsAlgClosed Ω] [Field E] [Algebra Ω E] (hE : IsFunctionField Ω E)
    (p : ℕ) [Fact p.Prime] [CharP Ω p] {x : E} (hx : Transcendental Ω x)
    [Algebra.IsSeparable Ω⟮x⟯ E] {u : Eˣ}
    (hreg : (kaehlerDifferentialEquivWeilDifferentialOfSeparating hE
        isIntegrallyClosedIn_of_isAlgClosed hx
        (kaehlerDlog (Ω := Ω) (E := E) u) : Module.Dual Ω ↥(repartitionSpace Ω E)) ∈
      weilDifferentialFiltration (0 : Divisor Ω E)) :
    ∃ D : Divisor Ω E, Divisor.degree D = 0 ∧ (p : ℤ) • D = Divisor.principal hE u := by
  have _ : CharP E p := charP_of_injective_algebraMap' Ω p
  have hp : p.Prime := Fact.out
  let hex : IsIntegrallyClosedIn Ω E := isIntegrallyClosedIn_of_isAlgClosed
  set ω := kaehlerDifferentialEquivWeilDifferentialOfSeparating hE hex hx
    (kaehlerDlog (Ω := Ω) (E := E) u)
  rcases eq_or_ne (ω : Module.Dual Ω ↥(repartitionSpace Ω E)) 0 with hω0 | hω0
  · have hdlog0 : kaehlerDlog (Ω := Ω) (E := E) u = 0 :=
      (kaehlerDifferentialEquivWeilDifferentialOfSeparating hE hex hx).injective
        (Subtype.ext (hω0.trans (congrArg Subtype.val
          (map_zero (kaehlerDifferentialEquivWeilDifferentialOfSeparating hE hex hx))).symm))
    have hDu0 : D Ω E u.val = 0 := by
      have h1 := congrArg (u.val • ·) hdlog0
      rwa [kaehlerDlog_def, smul_smul, Units.mul_inv, one_smul, smul_zero] at h1
    obtain ⟨v, hv⟩ := (hE.D_eq_zero_iff_mem_fieldRange_frobenius p u.val).mp hDu0
    have hv0 : v ≠ 0 := fun h ↦ u.ne_zero (by rw [← hv, frobenius_def, h, zero_pow hp.ne_zero])
    let vUnit : Eˣ := Units.mk0 v hv0
    have hvpow : vUnit ^ p = u := Units.ext (by simpa [vUnit, frobenius_def] using hv)
    refine ⟨Divisor.principal hE vUnit, Divisor.degree_principal hE vUnit, ?_⟩
    rw [← hvpow, ← zpow_natCast, Divisor.principal_zpow]
  · have hdvd_all : ∀ P : Place Ω E, (p : ℤ) ∣ (Divisor.principal hE u).coeff P := by
      intro P; rw [Divisor.coeff_principal]
      have hmemP : kaehlerDlog (Ω := Ω) (E := E) u ∈
          (KaehlerDifferential.map Ω Ω P.integers E).range := by
        have hord_nonneg := WeilDivisor.coeff_le_coeff
          ((mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hE hex ω.2 hω0 0).mp
            hreg) P
        rw [WeilDivisor.coeff_zero, coeff_weilDifferentialDivisor] at hord_nonneg
        have hiff := P.mem_range_map_iff_weilDifferentialOrder_nonneg hE hex hx ω hω0
        rw [LinearEquiv.symm_apply_apply] at hiff
        exact hiff.mpr hord_nonneg
      obtain ⟨t, ht⟩ := P.exists_isUniformizer
      have ht_ord : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
      have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at ht_ord; norm_num at ht_ord
      obtain ⟨htr, hsep_t⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hE ht_ord
      have _ := hsep_t
      have _ := P.isSeparable_residueField_of_perfectField hE
      let tUnit : Eˣ := Units.mk0 t ht0
      let m : ℤ := P.ord (u : E)
      let v : Eˣ := u * (tUnit ^ m)⁻¹
      have hv_ord : P.ord (v : E) = 0 := by
        simp only [v, tUnit, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_zpow_eq_zpow_val, Units.val_mk0]
        rw [P.ord_mul u.ne_zero (inv_ne_zero (zpow_ne_zero _ ht0)), P.ord_inv, P.ord_zpow,
          ht_ord]; ring
      have hmem_t : m • kaehlerDlog (Ω := Ω) (E := E) tUnit ∈
          (KaehlerDifferential.map Ω Ω P.integers E).range := by
        have hu_eq : u = v * tUnit ^ m := by simp [v]
        have hdiff : kaehlerDlog (Ω := Ω) (E := E) u - kaehlerDlog (Ω := Ω) (E := E) v =
            m • kaehlerDlog (Ω := Ω) (E := E) tUnit := by
          rw [hu_eq, kaehlerDlog_mul, kaehlerDlog_zpow, add_sub_cancel_left]
        rw [← hdiff]
        exact Submodule.sub_mem _ hmemP (kaehlerDlog_mem_range_map_of_ord_eq_zero P hv_ord)
      rw [P.mem_range_map_iff_coord_mem_integers ht_ord htr] at hmem_t
      have hcoord : (kaehlerBasisOfSeparating htr).coord ()
          (m • kaehlerDlog (Ω := Ω) (E := E) tUnit) = (m : E) * t⁻¹ := by
        rw [kaehlerDlog_def, ← Int.cast_smul_eq_zsmul E, smul_smul, Units.val_inv_eq_inv_val,
          Units.val_mk0, map_smul, Module.Basis.coord_apply, kaehlerBasisOfSeparating_repr_D,
          derivativeOfSeparating_self, smul_eq_mul, mul_one]
      rw [hcoord, P.mem_integers_iff_ord_nonneg] at hmem_t
      by_contra hndvd
      have hm_ne : (m : E) ≠ 0 := fun hm0 ↦ hndvd ((CharP.intCast_eq_zero_iff E p m).mp hm0)
      have hm_ord : P.ord (m : E) = 0 := by
        have hmΩ : (m : E) = algebraMap Ω E (m : Ω) := (map_intCast (algebraMap Ω E) m).symm
        rw [hmΩ]
        exact P.ord_algebraMap (m : Ω)
      rw [P.ord_mul hm_ne (inv_ne_zero ht0), hm_ord, P.ord_inv, ht_ord] at hmem_t
      omega
    let D : Divisor Ω E :=
      { support := (Divisor.principal hE u).support
        toFun P := (Divisor.principal hE u).coeff P / (p : ℤ)
        mem_support_toFun P := by
          rw [WeilDivisor.mem_support_iff]
          constructor
          · intro h0 hdiv
            obtain ⟨q, hq⟩ := hdvd_all P
            rw [hq, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at hdiv
            exact h0 (by rw [hq, hdiv, mul_zero])
          · intro hne h0
            exact hne (by rw [h0, Int.zero_ediv]) }
    have hpD : (p : ℤ) • D = Divisor.principal hE u := WeilDivisor.ext fun P ↦ by
      rw [WeilDivisor.coeff_zsmul]; exact Int.mul_ediv_cancel' (hdvd_all P)
    have hdegD : Divisor.degree D = 0 :=
      (mul_eq_zero.mp (by rw [← Divisor.degree_zsmul, hpD, Divisor.degree_principal])).resolve_left
        (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact ⟨D, hdegD, hpD⟩

/-- Every $p$-torsion degree-zero divisor class $[D] \in \mathrm{Cl}^0(E)[p]$ has a representative
divisor $D$ and unit $u \in E^\times$ satisfying $\mathrm{div}(u) = p D$. -/
lemma exists_divisor_and_unit_of_mem_torsionBy_degreeClassKer {Ω E : Type*} [Field Ω]
    [Field E] [Algebra Ω E] (hE : IsFunctionField Ω E)
    (p : ℕ) (c : AddSubgroup.torsionBy (Divisor.degreeClass hE).ker (p : ℤ)) :
    ∃ (D : Divisor Ω E) (u : Eˣ),
      (Place.orderSystem hE).divisorClass D = c.1.1 ∧
        Divisor.principal hE u = (p : ℤ) • D := by
  obtain ⟨D, hD⟩ := (Place.orderSystem hE).divisorClass_surjective c.1.1
  have hcp : p • c.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp c.2
  have hc0 : (p : ℤ) • c.1.1 = 0 := by
    have h1 : (p : ℤ) • c.1.1 = p • c.1.1 := natCast_zsmul c.1.1 p
    rw [h1]
    exact congrArg
      (fun y : (Divisor.degreeClass hE).ker ↦ (y.1 : (Place.orderSystem hE).ClassGroup)) hcp
  obtain ⟨u, hu⟩ := (Divisor.divisorClass_eq_zero_iff hE).mp
    (by rw [map_zsmul, hD, hc0] : (Place.orderSystem hE).divisorClass ((p : ℤ) • D) = 0)
  exact ⟨D, u, hD, hu⟩

/-- If $[D_1] = [D_2]$ in $\mathrm{Cl}(E)$ with $\mathrm{div}(u_i) = p D_i$, then
$\mathrm{dlog}(u_1) = \mathrm{dlog}(u_2)$. -/
lemma kaehlerDlog_eq_of_divisorClass_eq_of_principal_eq {Ω E : Type*} [Field Ω]
    [IsAlgClosed Ω] [Field E] [Algebra Ω E] (hE : IsFunctionField Ω E)
    (p : ℕ) [Fact p.Prime] [CharP Ω p] {D₁ D₂ : Divisor Ω E} {u₁ u₂ : Eˣ}
    (hD : (Place.orderSystem hE).divisorClass D₁ = (Place.orderSystem hE).divisorClass D₂)
    (hu₁ : Divisor.principal hE u₁ = (p : ℤ) • D₁)
    (hu₂ : Divisor.principal hE u₂ = (p : ℤ) • D₂) :
    kaehlerDlog (Ω := Ω) (E := E) u₁ = kaehlerDlog (Ω := Ω) (E := E) u₂ := by
  have hp : p.Prime := Fact.out
  let hex : IsIntegrallyClosedIn Ω E := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨w, hw⟩ := (Divisor.divisorClass_eq_zero_iff hE).mp
    (by rw [map_sub, hD, sub_self] : (Place.orderSystem hE).divisorClass (D₁ - D₂) = 0)
  let z : Eˣ := u₁ * u₂⁻¹ * (w⁻¹) ^ p
  have hz0 : Divisor.principal hE z = 0 := by
    rw [Divisor.principal_mul, Divisor.principal_mul, Divisor.principal_inv,
      ← zpow_natCast, Divisor.principal_zpow, Divisor.principal_inv, hu₁, hu₂, hw]; module
  obtain ⟨α, hα⟩ := (Divisor.principal_eq_zero_iff hE hex z).mp hz0
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C α) (fun h0 ↦ by
    have hdeg := congrArg Polynomial.natDegree (Polynomial.eq_C_of_degree_eq_zero h0)
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_C] at hdeg
    exact hp.ne_zero hdeg)
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hβ
  have hβ0 : β ≠ 0 := fun h0 ↦ z.ne_zero (by rw [← hα, ← hβ, h0, zero_pow hp.ne_zero, map_zero])
  let cUnit : Eˣ := Units.mk0 (algebraMap Ω E β) ((map_ne_zero _).mpr hβ0)
  have hcp : cUnit ^ p = z := Units.ext (by simp [cUnit, ← map_pow, hβ, hα])
  have hu1_eq : u₁ = u₂ * (w * cUnit) ^ p := by
    have hz_def : z = u₁ * u₂⁻¹ * (w⁻¹) ^ p := rfl
    calc
      u₁ = u₁ * (u₂⁻¹ * u₂) := by rw [inv_mul_cancel, mul_one]
      _ = u₁ * (u₂⁻¹ * ((w⁻¹) ^ p * w ^ p) * u₂) := by
        rw [← mul_pow, inv_mul_cancel w, one_pow, mul_one]
      _ = z * w ^ p * u₂ := by simp only [hz_def, mul_assoc]
      _ = cUnit ^ p * w ^ p * u₂ := by rw [hcp]
      _ = u₂ * (w * cUnit) ^ p := by rw [mul_pow, mul_comm (w ^ p), mul_comm _ u₂]
  rw [hu1_eq, kaehlerDlog_mul, kaehlerDlog_pow_char p, add_zero]

/-- **Logarithmic derivative isomorphism on $p$-torsion**: for an algebraic function field
$E / \Omega$ over an algebraically closed field $\Omega$ of prime characteristic $p$, sending
$[D] \in \mathrm{Cl}^0(E)[p]$ with $pD = \mathrm{div}(u)$ to the regular Weil differential
corresponding to $\mathrm{dlog}(u) = u^{-1} \, du$ defines an additive group isomorphism
$\mathrm{Cl}^0(E)[p] \simeq_+ \Omega_E(0)^{C = \mathrm{id}}$. -/
noncomputable def torsionByDegreeClassKerEquivCartierFixed {Ω E : Type*} [Field Ω]
    [IsAlgClosed Ω] [Field E] [Algebra Ω E] (hE : IsFunctionField Ω E)
    (p : ℕ) [Fact p.Prime] [CharP Ω p] :
    AddSubgroup.torsionBy (Divisor.degreeClass hE).ker (p : ℤ) ≃+
      regularCartierFixedSubgroup (Ω := Ω) (E := E) p := by
  have _ : CharP E p := charP_of_injective_algebraMap' Ω p
  have hp : p.Prime := Fact.out
  let hexSep := hE.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let x : E := hexSep.choose
  have hx : Transcendental Ω x := hexSep.choose_spec.1
  have _ : Algebra.IsSeparable Ω⟮x⟯ E := hexSep.choose_spec.2
  let hex : IsIntegrallyClosedIn Ω E := isIntegrallyClosedIn_of_isAlgClosed
  let eKW := kaehlerDifferentialEquivWeilDifferentialOfSeparating hE hex hx
  have hex_rep : ∀ c : AddSubgroup.torsionBy (Divisor.degreeClass hE).ker (p : ℤ),
      ∃ (D : Divisor Ω E) (u : Eˣ),
        (Place.orderSystem hE).divisorClass D = c.1.1 ∧
          Divisor.principal hE u = (p : ℤ) • D :=
    exists_divisor_and_unit_of_mem_torsionBy_degreeClassKer hE p
  let repUnit (c : AddSubgroup.torsionBy (Divisor.degreeClass hE).ker (p : ℤ)) : Eˣ :=
    (hex_rep c).choose_spec.choose
  have hrep_spec (c : AddSubgroup.torsionBy (Divisor.degreeClass hE).ker (p : ℤ)) :
      ∃ D : Divisor Ω E, (Place.orderSystem hE).divisorClass D = c.1.1 ∧
        Divisor.principal hE (repUnit c) = (p : ℤ) • D :=
    ⟨(hex_rep c).choose, (hex_rep c).choose_spec.choose_spec⟩
  let toCartierFixedFun
      (c : AddSubgroup.torsionBy (Divisor.degreeClass hE).ker (p : ℤ)) :
      regularCartierFixedSubgroup (Ω := Ω) (E := E) p :=
    ⟨⟨(eKW (kaehlerDlog (Ω := Ω) (E := E) (repUnit c))).1,
      kaehlerDlog_mem_weilDifferentialFiltration_zero hE hex p hx
        (hrep_spec c).choose_spec.2⟩,
      Subtype.ext <| by
        rw [coe_regularCartier_apply, ← coe_weilCartier_apply]
        have hC := kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier
          hE hex p hx (kaehlerDlog (Ω := Ω) (E := E) (repUnit c))
        rw [kaehlerCartier_kaehlerDlog] at hC
        exact congrArg Subtype.val hC.symm⟩
  let toHom : AddSubgroup.torsionBy (Divisor.degreeClass hE).ker (p : ℤ) →+
      regularCartierFixedSubgroup (Ω := Ω) (E := E) p :=
    { toFun := toCartierFixedFun
      map_zero' := Subtype.ext <| Subtype.ext <| by
        obtain ⟨D, hD, hu⟩ := hrep_spec 0
        have h0 := kaehlerDlog_eq_of_divisorClass_eq_of_principal_eq hE p
          (hD.trans (map_zero (Place.orderSystem hE).divisorClass).symm) hu
          (by simp : Divisor.principal hE 1 = (p : ℤ) • (0 : Divisor Ω E))
        change (eKW (kaehlerDlog (Ω := Ω) (E := E) (repUnit 0))).1 = 0
        rw [h0, kaehlerDlog_one, map_zero]; rfl
      map_add' := fun c₁ c₂ ↦ by
        obtain ⟨D₁, hD₁, hu₁⟩ := hrep_spec c₁
        obtain ⟨D₂, hD₂, hu₂⟩ := hrep_spec c₂
        obtain ⟨D₁₂, hD₁₂, hu₁₂⟩ := hrep_spec (c₁ + c₂)
        have hcoe1 : ((c₁ + c₂).1 : (Divisor.degreeClass hE).ker) = c₁.1 + c₂.1 := rfl
        have hcoe2 : ((c₁ + c₂).1 : (Place.orderSystem hE).ClassGroup) =
            (c₁.1 : (Place.orderSystem hE).ClassGroup) +
              (c₂.1 : (Place.orderSystem hE).ClassGroup) :=
          (congrArg Subtype.val hcoe1).trans
            (AddSubgroup.coe_add (Divisor.degreeClass hE).ker c₁.1 c₂.1)
        have hadd := kaehlerDlog_eq_of_divisorClass_eq_of_principal_eq hE p
          (hD₁₂.trans (hcoe2.trans
            (by rw [← hD₁, ← hD₂, ← map_add (Place.orderSystem hE).divisorClass]))) hu₁₂
          (by
            rw [Divisor.principal_mul hE (repUnit c₁) (repUnit c₂), hu₁, hu₂, smul_add])
        have hspace :
            eKW (kaehlerDlog (Ω := Ω) (E := E) (repUnit (c₁ + c₂))) =
            eKW (kaehlerDlog (Ω := Ω) (E := E) (repUnit c₁)) +
            eKW (kaehlerDlog (Ω := Ω) (E := E) (repUnit c₂)) := by
          rw [hadd, kaehlerDlog_mul, map_add]
        have hdual :
            (eKW (kaehlerDlog (Ω := Ω) (E := E) (repUnit (c₁ + c₂)))).1 =
            (eKW (kaehlerDlog (Ω := Ω) (E := E) (repUnit c₁))).1 +
            (eKW (kaehlerDlog (Ω := Ω) (E := E) (repUnit c₂))).1 :=
          (congrArg Subtype.val hspace).trans (Submodule.coe_add _ _)
        let f₁ := toCartierFixedFun c₁
        let f₂ := toCartierFixedFun c₂
        have hf_sum : ((f₁ + f₂).1 : Module.Dual Ω ↥(repartitionSpace Ω E)) =
            (f₁.1 : Module.Dual Ω ↥(repartitionSpace Ω E)) +
              (f₂.1 : Module.Dual Ω ↥(repartitionSpace Ω E)) :=
          (congrArg Subtype.val (AddSubgroup.coe_add _ f₁ f₂)).trans (Submodule.coe_add f₁.1 f₂.1)
        exact Subtype.ext (Subtype.ext (hdual.trans hf_sum.symm)) }
  refine AddEquiv.ofBijective toHom ⟨fun c₁ c₂ h ↦ ?_, fun ⟨ω, hω⟩ ↦ ?_⟩
  · have hdlog : kaehlerDlog (Ω := Ω) (E := E) (repUnit c₁) =
        kaehlerDlog (Ω := Ω) (E := E) (repUnit c₂) :=
      eKW.injective (Subtype.ext (congrArg (fun y ↦ y.1.1) h))
    let u₁ := repUnit c₁
    let u₂ := repUnit c₂
    have hD_zero : D Ω E (u₁ * u₂⁻¹ : Eˣ).val = 0 := by
      have h1 := congrArg ((u₁ * u₂⁻¹ : Eˣ).val • ·)
        (by rw [kaehlerDlog_mul, kaehlerDlog_inv, hdlog, add_neg_cancel] :
          kaehlerDlog (Ω := Ω) (E := E) (u₁ * u₂⁻¹) = 0)
      rwa [kaehlerDlog_def, smul_smul, Units.mul_inv, one_smul, smul_zero] at h1
    obtain ⟨v, hv⟩ := (hE.D_eq_zero_iff_mem_fieldRange_frobenius p _).mp hD_zero
    have hv0 : v ≠ 0 := fun h0 ↦ (u₁ * u₂⁻¹).ne_zero
      (by rw [← hv, frobenius_def, h0, zero_pow hp.ne_zero])
    let vUnit : Eˣ := Units.mk0 v hv0
    have hvpow : vUnit ^ p = u₁ * u₂⁻¹ :=
      Units.ext (by simpa [vUnit, frobenius_def] using hv)
    obtain ⟨D₁, hD₁, hu₁⟩ := hrep_spec c₁
    obtain ⟨D₂, hD₂, hu₂⟩ := hrep_spec c₂
    have hp_sub : (p : ℤ) • (D₁ - D₂) = (p : ℤ) • Divisor.principal hE vUnit := by
      rw [smul_sub, ← hu₁, ← hu₂, ← Divisor.principal_div, div_eq_mul_inv, ← hvpow,
        ← zpow_natCast, Divisor.principal_zpow]
    have hsub_eq : D₁ - D₂ = Divisor.principal hE vUnit := WeilDivisor.ext fun P ↦ by
      have hP := congrArg (fun D : Divisor Ω E ↦ D.coeff P) hp_sub
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul] at hP
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hP
    exact Subtype.ext <| Subtype.ext <| by
      rw [← hD₁, ← hD₂, ← sub_eq_zero, ← map_sub, hsub_eq,
        (Divisor.divisorClass_eq_zero_iff hE).mpr ⟨vUnit, rfl⟩]
  · have hC_kaehler : kaehlerCartier hE hex p
        (eKW.symm ⟨ω.1, weilDifferentialFiltration_le_weilDifferentialSpace 0 ω.2⟩) =
        eKW.symm ⟨ω.1, weilDifferentialFiltration_le_weilDifferentialSpace 0 ω.2⟩ := by
      apply eKW.injective
      rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier,
        LinearEquiv.apply_symm_apply]
      exact Subtype.ext <| (coe_weilCartier_of_mem_zero p ω).trans (congrArg Subtype.val hω)
    obtain ⟨u, hu⟩ := exists_kaehlerDlog_eq_of_kaehlerCartier_eq_self hE hex p hC_kaehler
    have hreg_u : (eKW (kaehlerDlog (Ω := Ω) (E := E) u) :
        Module.Dual Ω ↥(repartitionSpace Ω E)) ∈
        weilDifferentialFiltration (0 : Divisor Ω E) := by
      rw [hu, LinearEquiv.apply_symm_apply]; exact ω.2
    obtain ⟨D, hdegD, huD⟩ := exists_divisor_eq_principal_of_kaehlerDlog_mem_zero hE p hx hreg_u
    let c0 : (Divisor.degreeClass hE).ker :=
      ⟨(Place.orderSystem hE).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdegD]⟩
    let c : AddSubgroup.torsionBy (Divisor.degreeClass hE).ker (p : ℤ) :=
      ⟨c0, AddSubgroup.torsionBy.nsmul_iff.mpr <| Subtype.ext <| by
        change p • (Place.orderSystem hE).divisorClass D = 0
        rw [← natCast_zsmul, ← map_zsmul, huD]
        exact (Divisor.divisorClass_eq_zero_iff hE).mpr ⟨u, rfl⟩⟩
    refine ⟨c, Subtype.ext <| Subtype.ext ?_⟩
    obtain ⟨Dc, hDc, huc⟩ := hrep_spec c
    change (eKW (kaehlerDlog (Ω := Ω) (E := E) (repUnit c))).1 = ω.1
    rw [kaehlerDlog_eq_of_divisorClass_eq_of_principal_eq hE p hDc huc huD.symm, hu,
      LinearEquiv.apply_symm_apply]

end TorsionCartierEquiv

end TauCeti.IsFunctionField
