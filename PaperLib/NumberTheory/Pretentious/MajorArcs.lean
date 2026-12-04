module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import PaperLib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Pretentious Major-Arc Gauss Sum Expansion

Layer 3 major-arc reduction for incomplete harmonic character sums:
* Supermultiplicativity of Euler's totient (`Nat.totient_mul_totient_le_totient_mul`) and the
  multiplicative divisor bound `Pretentious.sum_divisors_moebius_div_totient_le`.
* Pointwise Fourier-to-Gauss-sum expansion at reduced rationals $a_0 / m$
  (`DirichletCharacter.stdAddChar_sub_eq_sum_gaussSum`).
* Major-arc expansion (`DirichletCharacter.gauss_sum_majorArc_expansion`) decomposing
  $\sum_{1 \le h \le N} \frac{\chi^{-1}(h)}{h} \bigl(e(h a_0 / r_0) - \chi^{-1}(-1)
  e(-h a_0 / r_0)\bigr)$ into opposite-parity primitive characters $\xi \pmod r$ for $r \mid r_0$
  with weights $4\sqrt{r} / \varphi(r)$ and truncated twist sums over $N' \in [N/r_0, N]$.

## Main declarations

* `DirichletCharacter.gauss_sum_majorArc_expansion`
-/

@[expose] public section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

namespace Pretentious

private lemma sum_divisors_mul_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b)
    (f : ℕ → ℝ) :
    ∑ d ∈ (a * b).divisors, f d = ∑ x ∈ a.divisors ×ˢ b.divisors, f (x.1 * x.2) := by
  refine Finset.sum_nbij' (fun d ↦ (d.gcd a, d.gcd b)) (fun x ↦ x.1 * x.2)
    (fun d hd ↦ Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, by omega⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, by omega⟩⟩)
    (fun x hx ↦ by
      rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx1)
        (Nat.dvd_of_mem_divisors hx2), by positivity⟩)
    (fun d hd ↦ by
      have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      calc d.gcd a * d.gcd b = d.gcd (a * b) := (hcop.gcd_mul d).symm
        _ = d := Nat.gcd_eq_left hd_dvd)
    (fun x hx ↦ by
      rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      have hx1_dvd : x.1 ∣ a := Nat.dvd_of_mem_divisors hx1
      have hx2_dvd : x.2 ∣ b := Nat.dvd_of_mem_divisors hx2
      have hc1 : x.2.Coprime a := hcop.symm.coprime_dvd_left hx2_dvd
      have hc2 : x.1.Coprime b := hcop.coprime_dvd_left hx1_dvd
      ext <;> dsimp
      · rw [hc1.gcd_mul_right_cancel, Nat.gcd_eq_left hx1_dvd]
      · rw [mul_comm x.1 x.2, hc2.gcd_mul_right_cancel, Nat.gcd_eq_left hx2_dvd])
    (fun d hd ↦ by
      dsimp only
      congr 1
      have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      calc d = d.gcd (a * b) := (Nat.gcd_eq_left hd_dvd).symm
        _ = d.gcd a * d.gcd b := hcop.gcd_mul d)

private lemma totient_mul_totient_le_totient_mul {a b : ℕ} (ha : 1 ≤ a) :
    a.totient * b.totient ≤ (a * b).totient := by
  have hg_pos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have h1 : a.totient * b.totient * a.gcd b = (a.gcd b).totient * (a * b).totient :=
    (Nat.totient_gcd_mul_totient_mul a b).symm
  have h2 : (a.gcd b).totient * (a * b).totient ≤ a.gcd b * (a * b).totient :=
    Nat.mul_le_mul_right _ (Nat.totient_le _)
  exact Nat.le_of_mul_le_mul_right (by linarith) hg_pos

private noncomputable def moebiusTotientWeight (n : ℕ) : ℝ :=
  ∑ k ∈ n.divisors,
    if Squarefree k then
      ((k : ℝ) / (n : ℝ)) * (1 / (k.totient : ℝ)) *
        ∑ e ∈ k.divisors, if Squarefree e then (1 : ℝ) / e else 0
    else 0

private lemma moebiusTotientWeight_nonneg (n : ℕ) : 0 ≤ moebiusTotientWeight n := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by positivity)) (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> positivity)
  · exact le_rfl

private lemma moebiusTotientWeight_one : moebiusTotientWeight 1 = 1 := by
  simp [moebiusTotientWeight]

private lemma moebiusTotientWeight_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) :
    moebiusTotientWeight (a * b) = moebiusTotientWeight a * moebiusTotientWeight b := by
  have hterm (k₁ k₂ : ℕ) (hk₁ : k₁ ∣ a) (hk₂ : k₂ ∣ b) :
      (if Squarefree (k₁ * k₂) then
        (((k₁ * k₂ : ℕ) : ℝ) / ((a * b : ℕ) : ℝ)) * (1 / ((k₁ * k₂).totient : ℝ)) *
          ∑ e ∈ (k₁ * k₂).divisors, if Squarefree e then (1 : ℝ) / e else 0
      else 0) =
      (if Squarefree k₁ then
        ((k₁ : ℝ) / (a : ℝ)) * (1 / (k₁.totient : ℝ)) *
          ∑ e ∈ k₁.divisors, if Squarefree e then (1 : ℝ) / e else 0
      else 0) *
      (if Squarefree k₂ then
        ((k₂ : ℝ) / (b : ℝ)) * (1 / (k₂.totient : ℝ)) *
          ∑ e ∈ k₂.divisors, if Squarefree e then (1 : ℝ) / e else 0
      else 0) := by
    have hk_cop : k₁.Coprime k₂ := hcop.coprime_dvd_left hk₁ |>.coprime_dvd_right hk₂
    simp only [Nat.squarefree_mul hk_cop]
    by_cases hs₁ : Squarefree k₁ <;> by_cases hs₂ : Squarefree k₂
    · have hk₁1 : 1 ≤ k₁ := Nat.pos_of_dvd_of_pos hk₁ ha
      have hk₂1 : 1 ≤ k₂ := Nat.pos_of_dvd_of_pos hk₂ hb
      simp only [hs₁, hs₂, and_self, ↓reduceIte, Nat.totient_mul hk_cop, Nat.cast_mul]
      have hdiv : ∑ e ∈ (k₁ * k₂).divisors, (if Squarefree e then (1 : ℝ) / e else 0) =
          (∑ e₁ ∈ k₁.divisors, if Squarefree e₁ then (1 : ℝ) / e₁ else 0) *
            ∑ e₂ ∈ k₂.divisors, if Squarefree e₂ then (1 : ℝ) / e₂ else 0 := by
        rw [sum_divisors_mul_coprime hk₁1 hk₂1 hk_cop, Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun e₁ he₁ ↦ Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
        have hx_cop : e₁.Coprime e₂ :=
          hk_cop.coprime_dvd_left (Nat.dvd_of_mem_divisors he₁)
            |>.coprime_dvd_right (Nat.dvd_of_mem_divisors he₂)
        simp only [Nat.squarefree_mul hx_cop]
        by_cases h1 : Squarefree e₁ <;> by_cases h2 : Squarefree e₂ <;> simp [h1, h2, mul_comm]
      rw [hdiv]; ring
    · simp [hs₁, hs₂]
    · simp [hs₁, hs₂]
    · simp [hs₁, hs₂]
  unfold moebiusTotientWeight
  rw [sum_divisors_mul_coprime ha hb hcop, Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
  exact hterm k₁ k₂ (Nat.dvd_of_mem_divisors hk₁) (Nat.dvd_of_mem_divisors hk₂)

private lemma moebiusTotientWeight_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    moebiusTotientWeight (p ^ k) ≤ if p = 2 ∧ k = 1 then 2 else 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold moebiusTotientWeight
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  have hsplit : Finset.range (k + 1) =
      insert 0 (insert 1 ((Finset.range (k + 1)).filter (2 ≤ ·))) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; omega
  have hge2 : ∀ i ∈ (Finset.range (k + 1)).filter (2 ≤ ·),
      (if Squarefree (p ^ i) then
        (((p ^ i : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)) * (1 / ((p ^ i).totient : ℝ)) *
          ∑ e ∈ (p ^ i).divisors, if Squarefree e then (1 : ℝ) / e else 0
      else 0) = 0 := fun i hi ↦ by
    have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
    have hnsq : ¬ Squarefree (p ^ i) := by
      intro hs
      have hd : p * p ∣ p ^ i := by rw [← sq]; exact pow_dvd_pow p hi2
      exact hp.ne_one (Nat.isUnit_iff.mp (hs p hd))
    simp [hnsq]
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hzero : (∑ x ∈ (Finset.range (k + 1)).filter (2 ≤ ·),
      (if Squarefree (Function.Embedding.mk (p ^ ·) (Nat.pow_right_injective hp.two_le) x) then
        (((Function.Embedding.mk (p ^ ·) (Nat.pow_right_injective hp.two_le) x : ℕ) : ℝ) /
          ((p ^ k : ℕ) : ℝ)) *
          (1 / ((Function.Embedding.mk (p ^ ·)
            (Nat.pow_right_injective hp.two_le) x).totient : ℝ)) *
          ∑ e ∈ (Function.Embedding.mk (p ^ ·)
            (Nat.pow_right_injective hp.two_le) x).divisors,
            if Squarefree e then (1 : ℝ) / e else 0
      else 0)) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    simpa only [Function.Embedding.coeFn_mk] using hge2 i hi
  rw [hzero, add_zero]
  simp only [Function.Embedding.coeFn_mk]
  have hs1 : Squarefree 1 := squarefree_one
  have hsp : Squarefree p := hp.squarefree
  have hsum_p : ∑ e ∈ p.divisors, (if Squarefree e then (1 : ℝ) / e else 0) = 1 + 1 / (p : ℝ) := by
    rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
    simp [hsp]
  have hcalc : (if Squarefree (p ^ 0) then
        (((p ^ 0 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)) * (1 / ((p ^ 0).totient : ℝ)) *
          ∑ e ∈ (p ^ 0).divisors, if Squarefree e then (1 : ℝ) / e else 0
      else 0) +
      (if Squarefree (p ^ 1) then
        (((p ^ 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)) * (1 / ((p ^ 1).totient : ℝ)) *
          ∑ e ∈ (p ^ 1).divisors, if Squarefree e then (1 : ℝ) / e else 0
      else 0) = (2 * (p : ℝ)) / ((p : ℝ) ^ k * ((p : ℝ) - 1)) := by
    simp only [pow_zero, pow_one, hs1, hsp, ↓reduceIte, Nat.divisors_one, Finset.sum_singleton,
      Nat.totient_one, Nat.totient_prime hp, Nat.cast_one, Nat.cast_pow, hsum_p]
    have hp1_sub : (p : ℝ) - 1 ≠ 0 := by linarith
    have hcast_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [hcast_sub]; field_simp [hp_pos.ne', hp1_sub]; ring
  rw [hcalc]
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hk1 : k = 1
    · subst hk1; norm_num
    · have hk2 : 2 ≤ k := by omega
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (show 4 ≤ 2 ^ k from by
          rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) hk2)
      simp only [true_and, hk1, ↓reduceIte]
      rw [div_le_one (by positivity)]; push_cast; linarith
  · have hp3 : (3 : ℝ) ≤ p := by
      have := hp.two_le; exact_mod_cast (by omega : 3 ≤ p)
    have hfalse : ¬ (p = 2 ∧ k = 1) := fun h ↦ hp2 h.1
    simp only [hfalse, ↓reduceIte]
    have hpow : (p : ℝ) ≤ (p : ℝ) ^ k := by
      calc (p : ℝ) = (p : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1.le hk
    rw [div_le_one (by positivity)]
    nlinarith

private lemma moebiusTotientWeight_le (n : ℕ) (hn : 1 ≤ n) :
    moebiusTotientWeight n ≤ if 2 ∣ n ∧ ¬ 4 ∣ n then 2 else 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [moebiusTotientWeight_one]; simp
    · let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let k : ℕ := n.factorization p
      have hk : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
      let v : ℕ := n / p ^ k
      have hmul : p ^ k * v = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : (p ^ k).Coprime v := (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hv1 : 1 ≤ v := Nat.pos_of_ne_zero fun hv0 ↦ by rw [hv0, mul_zero] at hmul; omega
      have hv_lt : v < n := by
        rw [← hmul]; exact lt_mul_of_one_lt_left hv1 (one_lt_pow₀ hp.one_lt (by omega))
      have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hw : moebiusTotientWeight n = moebiusTotientWeight (p ^ k) * moebiusTotientWeight v := by
        rw [← hmul]; exact moebiusTotientWeight_mul hpk1 hv1 hcop
      have hpk_bd := moebiusTotientWeight_prime_pow hp hk
      have hv_bd := ih v hv_lt hv1
      rw [hw]
      by_cases hp2 : p = 2
      · have hv_odd : ¬ 2 ∣ v := by
          intro h2v
          have : p.Coprime v := hcop.coprime_dvd_left (dvd_pow_self p (by omega))
          rw [hp2] at this; exact Nat.not_coprime_of_dvd_of_dvd (by decide) dvd_rfl h2v this
        have hv_cond : ¬ (2 ∣ v ∧ ¬ 4 ∣ v) := fun h ↦ hv_odd h.1
        simp only [hv_cond, ↓reduceIte] at hv_bd
        by_cases hk1 : k = 1
        · have h2n : 2 ∣ n := by rw [← hmul, hp2, hk1, pow_one]; exact dvd_mul_right 2 v
          have h4n : ¬ 4 ∣ n := by
            intro h4
            rw [← hmul, hp2, hk1, pow_one] at h4
            have : 2 ∣ v := by
              obtain ⟨m, hm⟩ := h4; exact ⟨m, by omega⟩
            exact hv_odd this
          rw [ite_eq_left ⟨h2n, h4n⟩]
          rw [ite_eq_left ⟨hp2, hk1⟩] at hpk_bd
          exact (mul_le_mul hpk_bd hv_bd (moebiusTotientWeight_nonneg v) (by norm_num)).trans_eq
            (mul_one 2)
        · have h2n : 2 ∣ n := by
            rw [← hmul, hp2]; exact (dvd_pow_self 2 (by omega)).trans (dvd_mul_right _ _)
          have h4n : 4 ∣ n := by
            rw [← hmul, hp2]
            have : 4 ∣ 2 ^ k := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
            exact this.trans (dvd_mul_right _ _)
          rw [ite_eq_right (fun h ↦ h.2 h4n)]
          rw [ite_eq_right (fun h ↦ hk1 h.2)] at hpk_bd
          exact (mul_le_mul hpk_bd hv_bd (moebiusTotientWeight_nonneg v) zero_le_one).trans_eq
            (mul_one 1)
      · have hnot2n : ¬ 2 ∣ n := fun h2n ↦ by
          have := Nat.minFac_le_of_dvd (by decide) h2n
          have := hp.two_le
          exact hp2 (by omega)
        have hnot2v : ¬ 2 ∣ v := fun h2v ↦ hnot2n (h2v.trans (hmul ▸ dvd_mul_left v (p ^ k)))
        have h1 : ¬ (2 ∣ n ∧ ¬ 4 ∣ n) := fun h ↦ hnot2n h.1
        have h2 : ¬ (2 ∣ v ∧ ¬ 4 ∣ v) := fun h ↦ hnot2v h.1
        have h3 : ¬ (p = 2 ∧ k = 1) := fun h ↦ hp2 h.1
        simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte] at hv_bd
        simp only [h3, ↓reduceIte] at hpk_bd
        exact (mul_le_mul hpk_bd hv_bd (moebiusTotientWeight_nonneg v) zero_le_one).trans_eq
          (mul_one 1)

private lemma sum_divisors_moebius_div_totient_le (M₀ : ℕ) (hM₀ : 1 ≤ M₀) :
    ∑ d ∈ M₀.divisors,
      (if Squarefree (M₀ / d) then
        (1 / ((d : ℝ) * ((M₀ / d).totient : ℝ))) *
          ∑ e ∈ (M₀ / d).divisors, if Squarefree e then (1 : ℝ) / e else 0
      else 0) ≤ 2 := by
  have hrew : ∑ d ∈ M₀.divisors,
      (if Squarefree (M₀ / d) then
        (1 / ((d : ℝ) * ((M₀ / d).totient : ℝ))) *
          ∑ e ∈ (M₀ / d).divisors, if Squarefree e then (1 : ℝ) / e else 0
      else 0) = moebiusTotientWeight M₀ := by
    unfold moebiusTotientWeight
    refine Finset.sum_bij' (fun d _ ↦ M₀ / d) (fun k _ ↦ M₀ / k)
      (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),
        by omega⟩)
      (fun k hk ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk),
        by omega⟩)
      (fun d hd ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega))
      (fun k hk ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors hk) (by omega))
      (fun d hd ↦ ?_)
    have hd_dvd : d ∣ M₀ := Nat.dvd_of_mem_divisors hd
    have hk_pos : 0 < M₀ / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd)
      (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hmul_eq : (d : ℝ) * ((M₀ / d : ℕ) : ℝ) = M₀ := by
      exact_mod_cast Nat.mul_div_cancel' hd_dvd
    by_cases hsq : Squarefree (M₀ / d)
    · simp only [hsq, ↓reduceIte]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hm_ne : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htot_ne : ((M₀ / d).totient : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hk_pos).ne'
      rw [show ((M₀ / d : ℕ) : ℝ) / (M₀ : ℝ) = 1 / (d : ℝ) by
        rw [← hmul_eq]; field_simp [hd_ne, Nat.cast_ne_zero.mpr hk_pos.ne']]
      ring
    · simp [hsq]
  rw [hrew]
  exact (moebiusTotientWeight_le M₀ hM₀).trans (by split_ifs <;> norm_num)

private lemma gaussSum_changeLevel_stdAddChar {r m : ℕ} [NeZero r] [NeZero m]
    (hr : r ∣ m) {ξ : DirichletCharacter ℂ r} (hξ : ξ.IsPrimitive) :
    gaussSum (DirichletCharacter.changeLevel hr ξ) ZMod.stdAddChar =
      μ (m / r) * ξ (m / r) * gaussSum ξ ZMod.stdAddChar := by
  let ψ := DirichletCharacter.changeLevel hr ξ
  have hcond : ψ.conductor = r :=
    (DirichletCharacter.conductor_changeLevel ξ hr).trans
      ((DirichletCharacter.isPrimitive_def ξ).mp hξ)
  have hev := DirichletCharacter.gaussSum_stdAddChar_eq_moebius_mul_primitiveCharacter ψ
  have aux : ∀ {c r : ℕ} [NeZero c] [NeZero r] (hc : c ∣ m) (hr : r ∣ m) (hcr : c = r)
      (φ : DirichletCharacter ℂ c) (ξ : DirichletCharacter ℂ r),
      DirichletCharacter.changeLevel hc φ = DirichletCharacter.changeLevel hr ξ →
      (μ (m / c) : ℂ) * φ (m / c) * gaussSum φ ZMod.stdAddChar =
        (μ (m / r) : ℂ) * ξ (m / r) * gaussSum ξ ZMod.stdAddChar := by
    rintro c r _ _ hc hr rfl φ ξ hlift
    obtain rfl : φ = ξ := DirichletCharacter.changeLevel_injective hr hlift
    rfl
  exact hev.trans (aux ψ.conductor_dvd_level hr hcond ψ.primitiveCharacter ξ
    (DirichletCharacter.changeLevel_primitiveCharacter ψ))

private lemma stdAddChar_eq_sum_gaussSum {m : ℕ} [NeZero m] {x : ZMod m} (hx : IsUnit x) :
    (m.totient : ℂ) * ZMod.stdAddChar x =
      ∑ ψ : DirichletCharacter ℂ m, ψ⁻¹ x * gaussSum ψ ZMod.stdAddChar := by
  symm
  calc ∑ ψ : DirichletCharacter ℂ m, ψ⁻¹ x * gaussSum ψ ZMod.stdAddChar
      = ∑ ψ : DirichletCharacter ℂ m, ∑ b : ZMod m, (ψ⁻¹ x * ψ b) * ZMod.stdAddChar b := by
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        simp only [gaussSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ b : ZMod m, ZMod.stdAddChar b * ∑ ψ : DirichletCharacter ℂ m, ψ⁻¹ x * ψ b := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ψ _ ↦ by ring
    _ = ∑ b : ZMod m, ZMod.stdAddChar b * (if x = b then (m.totient : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hinv (ψ : DirichletCharacter ℂ m) : ψ⁻¹ x = ψ x⁻¹ := by
          have h1 : ψ x⁻¹ * ψ x = 1 := by
            rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hx x).mpr rfl, map_one]
          rw [MulChar.inv_apply_eq_inv']; exact inv_eq_of_mul_eq_one_left h1
        simp_rw [hinv]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx b]
    _ = (m.totient : ℂ) * ZMod.stdAddChar x := by
        simp [mul_comm]

private lemma sum_coprime_indicator_eq_sum_divisors {k M : ℕ} (hk : 1 ≤ k) (G : ℕ → ℂ) :
    ∑ h ∈ (Finset.Icc 1 M).filter (fun h ↦ h.Coprime k), G h =
      ∑ e ∈ k.divisors, (μ e : ℂ) * ∑ t ∈ Finset.Icc 1 (M / e), G (e * t) := by
  have hind (h : ℕ) : (if h.Coprime k then (1 : ℂ) else 0) =
      ∑ e ∈ k.divisors, if e ∣ h then (μ e : ℂ) else 0 := by
    have hsub : (∑ e ∈ k.divisors, if e ∣ h then (μ e : ℂ) else 0) =
        ∑ e ∈ (h.gcd k).divisors, (μ e : ℂ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext e; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨⟨ek, hk0⟩, eh⟩ ↦ ⟨⟨eh, ek⟩,
          (Nat.gcd_pos_of_pos_right h (by omega)).ne'⟩,
          fun ⟨⟨eh, ek⟩, _⟩ ↦ ⟨⟨ek, by omega⟩, eh⟩⟩) fun _ _ ↦ rfl
    rw [hsub]
    have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ (f (h.gcd k) : ℂ))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply, Int.cast_sum] at hm
    simpa [Nat.Coprime, eq_comm] using hm.symm
  calc ∑ h ∈ (Finset.Icc 1 M).filter (fun h ↦ h.Coprime k), G h
      = ∑ h ∈ Finset.Icc 1 M, (∑ e ∈ k.divisors, if e ∣ h then (μ e : ℂ) else 0) * G h := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun h _ ↦ by
          rw [← hind h]; split_ifs <;> simp
    _ = ∑ e ∈ k.divisors, (μ e : ℂ) *
          ∑ h ∈ (Finset.Icc 1 M).filter (e ∣ ·), G h := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> simp
    _ = ∑ e ∈ k.divisors, (μ e : ℂ) * ∑ t ∈ Finset.Icc 1 (M / e), G (e * t) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) (by omega)
        congr 1
        refine Finset.sum_nbij' (· / e) (e * ·)
          (fun h hh ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢
            exact ⟨Nat.div_pos (Nat.le_of_dvd hh.1.1 hh.2) he_pos,
              Nat.div_le_div_right hh.1.2⟩)
          (fun t ht ↦ by
            simp only [Finset.mem_Icc, Finset.mem_filter] at ht ⊢
            exact ⟨⟨by nlinarith, (Nat.mul_le_mul_left e ht.2).trans (Nat.mul_div_le M e)⟩,
              dvd_mul_right e t⟩)
          (fun h hh ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hh).2)
          (fun t _ ↦ Nat.mul_div_cancel_left t he_pos)
          (fun h hh ↦ by rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hh).2])

private lemma inv_apply_eq_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    χ⁻¹ a = starRingEnd ℂ (χ a) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : IsUnit a
  · have hnorm : ‖χ a‖ = 1 := by simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one ha.unit
    exact (eq_inv_of_mul_eq_one_right <| by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]).symm
  · rw [MulChar.map_nonunit χ ha, map_zero, inv_zero]

end Pretentious

namespace DirichletCharacter

/-- **Major-arc Gauss sum expansion**: for $q \ge 1$, $r_0 \ge 1$, $N \ge 1$, a Dirichlet
character $\chi \pmod q$, and $(a_0, r_0) = 1$,
$\bigl\|\sum_{1 \le h \le N} \frac{\chi^{-1}(h)}{h}\bigl(e(h a_0 / r_0) -
\chi^{-1}(-1)\, e(-h a_0 / r_0)\bigr)\bigr\|$ is bounded by the sum over divisors $r \mid r_0$ and
opposite-parity primitive characters $\xi \pmod r$ ($\xi(-1) = -\chi(-1)$) of
$\frac{4\sqrt{r}}{\varphi(r)} \max_{\max(1, N/r_0) \le N' \le N}
\bigl\|\sum_{1 \le n \le N'} \frac{\chi(n)\xi^{-1}(n)}{n}\bigr\|$. -/
theorem gauss_sum_majorArc_expansion {q r₀ N : ℕ} [NeZero q] (hr₀ : 1 ≤ r₀) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ q) {a₀ : ℤ} (hcop : IsCoprime a₀ (r₀ : ℤ)) :
    ‖∑ h ∈ Finset.Icc 1 N, (χ⁻¹ h / (h : ℂ)) *
        (CircleMethod.stdExp ((h : ℝ) * (a₀ : ℝ) / r₀) -
          χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * (a₀ : ℝ) / r₀)))‖ ≤
      ∑ r ∈ r₀.divisors, ∑ ξ ∈ primitiveFinset ℂ r,
        (if ξ (-1) = -χ (-1) then
          (4 * Real.sqrt r / (r.totient : ℝ)) *
            (Finset.Icc (max 1 (N / r₀)) N).sup'
              (Finset.nonempty_Icc.mpr (max_le hN (Nat.div_le_self N r₀)))
              (fun N' : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 N', χ n * ξ⁻¹ n / (n : ℂ)‖)
        else 0) := by
  let g (h : ℕ) : ℂ := (χ⁻¹ h / (h : ℂ)) *
    (CircleMethod.stdExp ((h : ℝ) * (a₀ : ℝ) / r₀) -
      χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * (a₀ : ℝ) / r₀)))
  have hfib : ∑ h ∈ Finset.Icc 1 N, g h =
      ∑ d ∈ r₀.divisors, ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
        g (d * h') := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : ℕ ↦ h.gcd r₀)
      (fun h _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right h r₀, by omega⟩)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ r₀ := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    refine Finset.sum_nbij' (· / d) (d * ·)
      (fun h hh ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢
        have hdh : d ∣ h := hh.2 ▸ Nat.gcd_dvd_left h r₀
        refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hh.1.1 hdh) hd_pos, Nat.div_le_div_right hh.1.2⟩, ?_⟩
        have h1 := Nat.coprime_div_gcd_div_gcd (m := h) (n := r₀) (hh.2 ▸ hd_pos)
        rwa [hh.2] at h1)
      (fun h' hh' ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hh' ⊢
        refine ⟨⟨by nlinarith, (Nat.mul_le_mul_left d hh'.1.2).trans (Nat.mul_div_le N d)⟩, ?_⟩
        rw [show r₀ = d * (r₀ / d) by exact (Nat.mul_div_cancel' hd_dvd).symm,
          Nat.gcd_mul_left, hh'.2, mul_one])
      (fun h hh ↦ Nat.mul_div_cancel' ((Finset.mem_filter.mp hh).2 ▸ Nat.gcd_dvd_left h r₀))
      (fun h' _ ↦ Nat.mul_div_cancel_left h' hd_pos)
      (fun h hh ↦ by
        rw [Nat.mul_div_cancel' ((Finset.mem_filter.mp hh).2 ▸ Nat.gcd_dvd_left h r₀)])
  have hexp_d : ∀ d ∈ r₀.divisors,
      ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)), g (d * h') =
      ∑ r ∈ (r₀ / d).divisors, ∑ ξ ∈ primitiveFinset ℂ r,
        if hr : r ∣ r₀ / d ∧ 0 < r then
          let _ : NeZero r := ⟨hr.2.ne'⟩
          (1 - χ⁻¹ (-1) * ξ (-1)) * ξ⁻¹ (a₀ : ZMod r) * gaussSum ξ ZMod.stdAddChar *
            ((χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
              (μ ((r₀ / d) / r) : ℂ) * ξ ((r₀ / d) / r)) *
            ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
              χ⁻¹ h' * ξ⁻¹ h' / (h' : ℂ)
        else 0 := fun d hd ↦ by
    classical
    have hd_dvd : d ∣ r₀ := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    let m : ℕ := r₀ / d
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hm_ne : (m.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm_pos).ne'
    have hcop_a₀_m : IsCoprime a₀ (m : ℤ) :=
      hcop.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd_dvd))
    have hterm : ∀ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime m),
        g (d * h') = ∑ ψ : DirichletCharacter ℂ m,
          (1 - χ⁻¹ (-1) * ψ (-1)) * ψ⁻¹ (a₀ : ZMod m) * gaussSum ψ ZMod.stdAddChar *
            ((χ⁻¹ d / (d : ℂ)) * ((m.totient : ℂ)⁻¹)) * (χ⁻¹ h' * ψ⁻¹ h' / (h' : ℂ)) := by
      intro h' hh'
      have hcop_h' : h'.Coprime m := (Finset.mem_filter.mp hh').2
      have hcop_x : IsUnit (((h' : ℤ) * a₀ : ℤ) : ZMod m) :=
        (ZMod.isUnit_intCast_iff_isCoprime _ m).mpr
          ((Nat.isCoprime_iff_coprime.mpr hcop_h').mul_left hcop_a₀_m).symm
      have hstd1 : CircleMethod.stdExp (((d * h' : ℕ) : ℝ) * (a₀ : ℝ) / r₀) =
          ZMod.stdAddChar (((h' : ℤ) * a₀ : ℤ) : ZMod m) := by
        rw [← CircleMethod.stdExp_div_eq_stdAddChar (q := m) ((h' : ℤ) * a₀)]
        congr 1
        have hr₀_eq : (r₀ : ℝ) = (d : ℝ) * (m : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
        rw [hr₀_eq]; push_cast; field_simp [Nat.cast_ne_zero.mpr hd_pos.ne']
      have hstd2 : CircleMethod.stdExp (-(((d * h' : ℕ) : ℝ) * (a₀ : ℝ) / r₀)) =
          ZMod.stdAddChar (-(((h' : ℤ) * a₀ : ℤ) : ZMod m)) := by
        rw [show (-((h' : ℤ) * a₀ : ℤ) : ZMod m) = (((-(h' : ℤ) * a₀ : ℤ)) : ZMod m) by
            push_cast; ring,
          ← CircleMethod.stdExp_div_eq_stdAddChar (q := m)]
        congr 1
        have hr₀_eq : (r₀ : ℝ) = (d : ℝ) * (m : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
        rw [hr₀_eq]; push_cast; field_simp [Nat.cast_ne_zero.mpr hd_pos.ne']
      have hfourier : CircleMethod.stdExp (((d * h' : ℕ) : ℝ) * (a₀ : ℝ) / r₀) -
          χ⁻¹ (-1) * CircleMethod.stdExp (-(((d * h' : ℕ) : ℝ) * (a₀ : ℝ) / r₀)) =
          ((m.totient : ℂ)⁻¹) * ∑ ψ : DirichletCharacter ℂ m,
            (1 - χ⁻¹ (-1) * ψ (-1)) * ψ⁻¹ (a₀ : ZMod m) * ψ⁻¹ h' *
              gaussSum ψ ZMod.stdAddChar := by
        rw [hstd1, hstd2]
        have he1 := Pretentious.stdAddChar_eq_sum_gaussSum hcop_x
        have he2 := Pretentious.stdAddChar_eq_sum_gaussSum hcop_x.neg
        have hlin : (m.totient : ℂ) * (ZMod.stdAddChar (((h' : ℤ) * a₀ : ℤ) : ZMod m) -
            χ⁻¹ (-1) * ZMod.stdAddChar (-(((h' : ℤ) * a₀ : ℤ) : ZMod m))) =
            ∑ ψ : DirichletCharacter ℂ m,
              (1 - χ⁻¹ (-1) * ψ (-1)) * ψ⁻¹ (a₀ : ZMod m) * ψ⁻¹ h' *
                gaussSum ψ ZMod.stdAddChar := by
          rw [mul_sub, he1, mul_left_comm, he2, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ψ _ ↦ ?_
          have hneg : ψ⁻¹ (-1 : ZMod m) = ψ (-1 : ZMod m) := by
            have h1 : ψ (-1 : ZMod m) * ψ (-1 : ZMod m) = 1 := by
              rw [← map_mul]; simp
            have hinv : ψ⁻¹ (-1 : ZMod m) = (ψ (-1 : ZMod m))⁻¹ :=
              MulChar.inv_apply_eq_inv' ψ (-1 : ZMod m)
            rw [hinv]; exact inv_eq_of_mul_eq_one_left h1
          rw [show (-(((h' : ℤ) * a₀ : ℤ) : ZMod m)) = (-1 : ZMod m) * (h' : ZMod m) *
              (a₀ : ZMod m) by push_cast; ring,
            show (((h' : ℤ) * a₀ : ℤ) : ZMod m) = (h' : ZMod m) * (a₀ : ZMod m) by
              push_cast; ring,
            map_mul, map_mul, map_mul, hneg]
          ring
        rw [← hlin, inv_mul_cancel_left₀ hm_ne]
      dsimp [g]
      rw [hfourier, Nat.cast_mul, map_mul, Nat.cast_mul, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    rw [(Fintype.sum_equiv (conductorStratificationEquiv ℂ m).symm
      (fun p ↦ ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime m),
        (1 - χ⁻¹ (-1) * (changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2.1) (-1)) *
          (changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2.1)⁻¹ (a₀ : ZMod m) *
          gaussSum (changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2.1) ZMod.stdAddChar *
          ((χ⁻¹ d / (d : ℂ)) * ((m.totient : ℂ)⁻¹)) *
          (χ⁻¹ h' * (changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2.1)⁻¹ h' / (h' : ℂ)))
      (fun ψ ↦ ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime m),
        (1 - χ⁻¹ (-1) * ψ (-1)) * ψ⁻¹ (a₀ : ZMod m) * gaussSum ψ ZMod.stdAddChar *
          ((χ⁻¹ d / (d : ℂ)) * ((m.totient : ℂ)⁻¹)) * (χ⁻¹ h' * ψ⁻¹ h' / (h' : ℂ)))
      fun p ↦ by simp only [conductorStratificationEquiv_symm_apply]).symm]
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (r₀ / d).divisors]
    refine Fintype.sum_congr _ _ fun r ↦ ?_
    dsimp only
    have hr_dvd : r.1 ∣ m := Nat.dvd_of_mem_divisors r.2
    have hr_pos : 0 < r.1 := Nat.pos_of_dvd_of_pos hr_dvd hm_pos
    have : NeZero r.1 := ⟨hr_pos.ne'⟩
    refine (Finset.sum_bij' (s := Finset.univ) (t := primitiveFinset ℂ r.1)
      (g := fun ξ : DirichletCharacter ℂ r.1 ↦
        ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime m),
          (1 - χ⁻¹ (-1) * (changeLevel hr_dvd ξ) (-1)) *
            (changeLevel hr_dvd ξ)⁻¹ (a₀ : ZMod m) *
            gaussSum (changeLevel hr_dvd ξ) ZMod.stdAddChar *
            ((χ⁻¹ d / (d : ℂ)) * ((m.totient : ℂ)⁻¹)) *
            (χ⁻¹ h' * (changeLevel hr_dvd ξ)⁻¹ h' / (h' : ℂ)))
      (fun y _ ↦ y.1) (fun ξ hξ ↦ ⟨ξ, mem_primitiveFinset_iff.mp hξ⟩)
      (fun y _ ↦ mem_primitiveFinset_iff.mpr y.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans ?_
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    have hξ_prim : ξ.IsPrimitive := mem_primitiveFinset_iff.mp hξ
    split_ifs with h_if
    swap
    · exact absurd ⟨hr_dvd, hr_pos⟩ h_if
    have hgs := Pretentious.gaussSum_changeLevel_stdAddChar hr_dvd hξ_prim
    have hneg1 : (changeLevel hr_dvd ξ) (-1 : ZMod m) = ξ (-1 : ZMod r.1) := by
      have hcop1 : IsCoprime (-1 : ℤ) (m : ℤ) := isCoprime_one_left.neg_left
      simpa using changeLevel_eq_cast_of_dvd' ξ hr_dvd hcop1
    have ha0 : (changeLevel hr_dvd ξ)⁻¹ (a₀ : ZMod m) = ξ⁻¹ (a₀ : ZMod r.1) := by
      rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv',
        changeLevel_eq_cast_of_dvd' ξ hr_dvd hcop_a₀_m]
    rw [hgs, hneg1, ha0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' hh' ↦ ?_
    have hcop_h' : IsCoprime (h' : ℤ) (m : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp hh').2
    have hh'_eq : (changeLevel hr_dvd ξ)⁻¹ (h' : ZMod m) = ξ⁻¹ (h' : ZMod r.1) := by
      rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv']
      simpa using congrArg Inv.inv (changeLevel_eq_cast_of_dvd' ξ hr_dvd hcop_h')
    rw [hh'_eq]; ring
  rw [hfib, Finset.sum_congr rfl hexp_d]
  have hswap_r : (∑ d ∈ r₀.divisors, ∑ r ∈ (r₀ / d).divisors, ∑ ξ ∈ primitiveFinset ℂ r,
      if hr : r ∣ r₀ / d ∧ 0 < r then
        let _ : NeZero r := ⟨hr.2.ne'⟩
        (1 - χ⁻¹ (-1) * ξ (-1)) * ξ⁻¹ (a₀ : ZMod r) * gaussSum ξ ZMod.stdAddChar *
          ((χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
            (μ ((r₀ / d) / r) : ℂ) * ξ ((r₀ / d) / r)) *
          ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
            χ⁻¹ h' * ξ⁻¹ h' / (h' : ℂ)
      else 0) =
      ∑ r ∈ r₀.divisors, if hr : 0 < r then
        let _ : NeZero r := ⟨hr.ne'⟩
        ∑ ξ ∈ primitiveFinset ℂ r,
          (1 - χ⁻¹ (-1) * ξ (-1)) * ξ⁻¹ (a₀ : ZMod r) * gaussSum ξ ZMod.stdAddChar *
            ∑ d ∈ (r₀ / r).divisors,
              ((χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
                (μ ((r₀ / r) / d) : ℂ) * ξ ((r₀ / r) / d)) *
              ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
                χ⁻¹ h' * ξ⁻¹ h' / (h' : ℂ)
      else 0 := by
    have hinner_swap : ∀ d ∈ r₀.divisors,
        (∑ r ∈ (r₀ / d).divisors, ∑ ξ ∈ primitiveFinset ℂ r,
          if hr : r ∣ r₀ / d ∧ 0 < r then
            let _ : NeZero r := ⟨hr.2.ne'⟩
            (1 - χ⁻¹ (-1) * ξ (-1)) * ξ⁻¹ (a₀ : ZMod r) * gaussSum ξ ZMod.stdAddChar *
              ((χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
                (μ ((r₀ / d) / r) : ℂ) * ξ ((r₀ / d) / r)) *
              ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
                χ⁻¹ h' * ξ⁻¹ h' / (h' : ℂ)
          else 0) =
        ∑ r ∈ r₀.divisors, if hr : r ∣ r₀ / d ∧ 0 < r then
          let _ : NeZero r := ⟨hr.2.ne'⟩
          ∑ ξ ∈ primitiveFinset ℂ r,
            (1 - χ⁻¹ (-1) * ξ (-1)) * ξ⁻¹ (a₀ : ZMod r) * gaussSum ξ ZMod.stdAddChar *
              ((χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
                (μ ((r₀ / r) / d) : ℂ) * ξ ((r₀ / r) / d)) *
              ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
                χ⁻¹ h' * ξ⁻¹ h' / (h' : ℂ)
        else 0 := fun d hd ↦ by
      have hd_dvd : d ∣ r₀ := Nat.dvd_of_mem_divisors hd
      have hsub : (r₀ / d).divisors ⊆ r₀.divisors := fun r hr ↦
        Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hr).trans (Nat.div_dvd_of_dvd hd_dvd),
          by omega⟩
      rw [← Finset.sum_subset hsub (fun r hr hnot ↦ by
        split_ifs with h_if
        · exact absurd (Nat.mem_divisors.mpr ⟨h_if.1, (Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd)
            (Nat.pos_of_dvd_of_pos hd_dvd (by omega))).ne'⟩) hnot
        · rfl)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_dvd : r ∣ r₀ / d := Nat.dvd_of_mem_divisors hr
      have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (Nat.div_pos
        (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega)))
      split_ifs with h_if
      swap
      · exact absurd ⟨hr_dvd, hr_pos⟩ h_if
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, mul_comm d r, ← Nat.div_div_eq_div_mul]
    rw [Finset.sum_congr rfl hinner_swap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_dvd : r ∣ r₀ := Nat.dvd_of_mem_divisors hr
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
    have : NeZero r := ⟨hr_pos.ne'⟩
    split_ifs
    have hdiv_iff : ∀ d ∈ r₀.divisors, (r ∣ r₀ / d ∧ 0 < r ↔ d ∈ (r₀ / r).divisors) :=
      fun d hd ↦ by
      rw [Nat.mem_divisors]
      refine ⟨fun ⟨hrd, _⟩ ↦ ⟨?_, (Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr_pos).ne'⟩,
        fun ⟨hdr, _⟩ ↦ ⟨?_, hr_pos⟩⟩
      · exact Nat.dvd_div_of_mul_dvd (by
          rw [mul_comm]
          exact Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hd) hrd)
      · exact Nat.dvd_div_of_mul_dvd (by
          rw [mul_comm]
          exact Nat.mul_dvd_of_dvd_div hr_dvd hdr)
    rw [show (∑ x ∈ r₀.divisors,
        if hr : r ∣ r₀ / x ∧ 0 < r then
          ∑ ξ ∈ primitiveFinset ℂ r,
            (1 - χ⁻¹ (-1) * ξ (-1)) * ξ⁻¹ (a₀ : ZMod r) * gaussSum ξ ZMod.stdAddChar *
              ((χ⁻¹ x / (x : ℂ)) * (((r₀ / x).totient : ℂ)⁻¹) *
                (μ ((r₀ / r) / x) : ℂ) * ξ ((r₀ / r) / x)) *
              ∑ h' ∈ (Finset.Icc 1 (N / x)).filter (·.Coprime (r₀ / x)),
                χ⁻¹ h' * ξ⁻¹ h' / (h' : ℂ)
        else 0) =
      ∑ x ∈ r₀.divisors,
        if r ∣ r₀ / x ∧ 0 < r then
          ∑ ξ ∈ primitiveFinset ℂ r,
            (1 - χ⁻¹ (-1) * ξ (-1)) * ξ⁻¹ (a₀ : ZMod r) * gaussSum ξ ZMod.stdAddChar *
              ((χ⁻¹ x / (x : ℂ)) * (((r₀ / x).totient : ℂ)⁻¹) *
                (μ ((r₀ / r) / x) : ℂ) * ξ ((r₀ / r) / x)) *
              ∑ h' ∈ (Finset.Icc 1 (N / x)).filter (·.Coprime (r₀ / x)),
                χ⁻¹ h' * ξ⁻¹ h' / (h' : ℂ)
        else 0 from Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl]
    rw [← Finset.sum_filter, show r₀.divisors.filter (fun d ↦ r ∣ r₀ / d ∧ 0 < r) =
        (r₀ / r).divisors by
      ext d; exact ⟨fun h ↦ (hdiv_iff d (Finset.mem_filter.mp h).1).mp (Finset.mem_filter.mp h).2,
        fun h ↦ Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans
          (Nat.div_dvd_of_dvd hr_dvd), by omega⟩, (hdiv_iff d (Nat.mem_divisors.mpr
            ⟨(Nat.dvd_of_mem_divisors h).trans (Nat.div_dvd_of_dvd hr_dvd), by omega⟩)).mpr h⟩⟩]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap_r]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
  have hr_dvd : r ∣ r₀ := Nat.dvd_of_mem_divisors hr
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
  split_ifs
  have : NeZero r := ⟨hr_pos.ne'⟩
  let M₀ : ℕ := r₀ / r
  have hM₀_pos : 1 ≤ M₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr_pos
  have hterm_reidx : (∑ ξ ∈ primitiveFinset ℂ r,
      (1 - χ⁻¹ (-1) * ξ (-1)) * ξ⁻¹ (a₀ : ZMod r) * gaussSum ξ ZMod.stdAddChar *
        ∑ d ∈ M₀.divisors,
          ((χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
            (μ (M₀ / d) : ℂ) * ξ (M₀ / d)) *
          ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
            χ⁻¹ h' * ξ⁻¹ h' / (h' : ℂ)) =
      ∑ ξ ∈ primitiveFinset ℂ r,
        (1 - χ⁻¹ (-1) * ξ⁻¹ (-1)) * ξ (a₀ : ZMod r) * gaussSum ξ⁻¹ ZMod.stdAddChar *
          ∑ d ∈ M₀.divisors,
            ((χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
              (μ (M₀ / d) : ℂ) * ξ⁻¹ (M₀ / d)) *
            ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
              χ⁻¹ h' * ξ h' / (h' : ℂ) := by
    refine Finset.sum_bij' (fun ξ _ ↦ ξ⁻¹) (fun ξ _ ↦ ξ⁻¹)
      (fun ξ hξ ↦ mem_primitiveFinset_iff.mpr (mem_primitiveFinset_iff.mp hξ).inv)
      (fun ξ hξ ↦ mem_primitiveFinset_iff.mpr (mem_primitiveFinset_iff.mp hξ).inv)
      (fun ξ _ ↦ inv_inv ξ) (fun ξ _ ↦ inv_inv ξ) (fun ξ _ ↦ by simp only [inv_inv])
  rw [hterm_reidx]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ ↦ ?_)
  have hξ_prim : ξ.IsPrimitive := mem_primitiveFinset_iff.mp hξ
  have hpar : ξ⁻¹ (-1 : ZMod r) = ξ (-1 : ZMod r) := by
    have h1 : ξ (-1 : ZMod r) * ξ (-1 : ZMod r) = 1 := by rw [← map_mul]; simp
    rw [MulChar.inv_apply_eq_inv']; exact inv_eq_of_mul_eq_one_left h1
  have hχ_sq : χ (-1 : ZMod q) * χ (-1 : ZMod q) = 1 := by rw [← map_mul]; simp
  have hχ_inv_neg : χ⁻¹ (-1 : ZMod q) = χ (-1 : ZMod q) := by
    rw [MulChar.inv_apply_eq_inv']; exact inv_eq_of_mul_eq_one_left hχ_sq
  by_cases hopp : ξ (-1) = -χ (-1)
  · simp only [hopp, ↓reduceIte]
    have hpar_val : ‖1 - χ⁻¹ (-1) * ξ⁻¹ (-1)‖ = 2 := by
      rw [hpar, hopp, hχ_inv_neg, mul_neg, sub_neg_eq_add, hχ_sq]; norm_num
    have hgs_norm : ‖gaussSum ξ⁻¹ ZMod.stdAddChar‖ = Real.sqrt r :=
      hξ_prim.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar r)
    let supN : ℝ := (Finset.Icc (max 1 (N / r₀)) N).sup'
      (Finset.nonempty_Icc.mpr (max_le hN (Nat.div_le_self N r₀)))
      (fun N' : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 N', χ n * ξ⁻¹ n / (n : ℂ)‖)
    have hsupN_nn : 0 ≤ supN :=
      (norm_nonneg _).trans (Finset.le_sup'
        (fun N' : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 N', χ n * ξ⁻¹ n / (n : ℂ)‖)
        (Finset.mem_Icc.mpr ⟨max_le hN (Nat.div_le_self N r₀), le_rfl⟩))
    have hd_sum_bd : ‖∑ d ∈ M₀.divisors,
        ((χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
          (μ (M₀ / d) : ℂ) * ξ⁻¹ (M₀ / d)) *
        ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
          χ⁻¹ h' * ξ h' / (h' : ℂ)‖ ≤
        (2 / (r.totient : ℝ)) * supN := by
      have hd_pt : ∀ d ∈ M₀.divisors,
          ‖((χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
            (μ (M₀ / d) : ℂ) * ξ⁻¹ (M₀ / d)) *
          ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
            χ⁻¹ h' * ξ h' / (h' : ℂ)‖ ≤
          ((if Squarefree (M₀ / d) then
            (1 / ((d : ℝ) * ((M₀ / d).totient : ℝ))) *
              ∑ e ∈ (M₀ / d).divisors, if Squarefree e then (1 : ℝ) / e else 0
          else 0) / (r.totient : ℝ)) * supN := fun d hd ↦ by
        have hd_dvd : d ∣ M₀ := Nat.dvd_of_mem_divisors hd
        have hk_eq : r₀ / d = r * (M₀ / d) := by
          have : d ∣ r₀ := hd_dvd.trans (Nat.div_dvd_of_dvd hr_dvd)
          have h1 : d * (r * (M₀ / d)) = d * (r₀ / d) := by
            calc d * (r * (M₀ / d)) = r * (d * (M₀ / d)) := by ring
              _ = r * M₀ := by rw [Nat.mul_div_cancel' hd_dvd]
              _ = r₀ := Nat.mul_div_cancel' hr_dvd
              _ = d * (r₀ / d) := (Nat.mul_div_cancel' this).symm
          exact (Nat.mul_left_cancel (Nat.pos_of_dvd_of_pos hd_dvd hM₀_pos) h1).symm
        have hk_pos : 1 ≤ M₀ / d :=
          Nat.div_pos (Nat.le_of_dvd hM₀_pos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hM₀_pos)
        have htot_le : r.totient * (M₀ / d).totient ≤ (r₀ / d).totient := by
          rw [hk_eq]; exact Pretentious.totient_mul_totient_le_totient_mul hr_pos
        have hcop_rw : (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)) =
            ((Finset.Icc 1 (N / d)).filter (·.Coprime (M₀ / d))).filter (·.Coprime r) := by
          ext h'; simp only [Finset.mem_filter, hk_eq, Nat.coprime_mul_iff_right, and_comm,
            and_assoc]
        have hinner_eq : (∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (r₀ / d)),
              χ⁻¹ h' * ξ h' / (h' : ℂ)) =
            ∑ h' ∈ (Finset.Icc 1 (N / d)).filter (·.Coprime (M₀ / d)),
              χ⁻¹ h' * ξ h' / (h' : ℂ) := by
          rw [hcop_rw, Finset.sum_filter]
          refine Finset.sum_congr rfl fun h' _ ↦ ?_
          by_cases hcr : h'.Coprime r
          · simp [hcr]
          · have hnu : ¬ IsUnit (h' : ZMod r) := by rwa [ZMod.isUnit_iff_coprime]
            simp [hcr, MulChar.map_nonunit ξ hnu]
        rw [hinner_eq, Pretentious.sum_coprime_indicator_eq_sum_divisors hk_pos]
        have hsum_h' : ‖∑ e ∈ (M₀ / d).divisors, (μ e : ℂ) *
            ∑ t ∈ Finset.Icc 1 ((N / d) / e),
              χ⁻¹ (e * t : ℕ) * ξ (e * t : ℕ) / ((e * t : ℕ) : ℂ)‖ ≤
            (∑ e ∈ (M₀ / d).divisors, if Squarefree e then (1 : ℝ) / e else 0) * supN := by
          rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
          have he_dvd : e ∣ M₀ / d := Nat.dvd_of_mem_divisors he
          have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hk_pos
          by_cases hsqe : Squarefree e
          · simp only [hsqe, ↓reduceIte]
            have hμe : ‖(μ e : ℂ)‖ = 1 := by
              rw [Complex.norm_intCast, ← Int.cast_abs,
                ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsqe, Int.cast_one]
            have hrew_t : (∑ t ∈ Finset.Icc 1 ((N / d) / e),
                χ⁻¹ (e * t : ℕ) * ξ (e * t : ℕ) / ((e * t : ℕ) : ℂ)) =
                (χ⁻¹ e * ξ e / (e : ℂ)) *
                  ∑ t ∈ Finset.Icc 1 (N / (d * e)), χ⁻¹ t * ξ t / (t : ℂ) := by
              rw [Nat.div_div_eq_div_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, Nat.cast_mul]; ring
            have hconj_t : ‖∑ t ∈ Finset.Icc 1 (N / (d * e)), χ⁻¹ t * ξ t / (t : ℂ)‖ =
                ‖∑ t ∈ Finset.Icc 1 (N / (d * e)), χ t * ξ⁻¹ t / (t : ℂ)‖ := by
              rw [← Complex.norm_conj, map_sum]
              congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [map_div₀, map_mul, Complex.conj_natCast, Pretentious.inv_apply_eq_conj,
                starRingEnd_self_apply, ← Pretentious.inv_apply_eq_conj ξ]
            have hle_supN : ‖∑ t ∈ Finset.Icc 1 (N / (d * e)), χ t * ξ⁻¹ t / (t : ℂ)‖ ≤ supN := by
              by_cases h0 : N / (d * e) = 0
              · simp [h0, hsupN_nn]
              · have hde_le : d * e ≤ r₀ :=
                  (Nat.mul_le_mul_left d (Nat.le_of_dvd hk_pos he_dvd)).trans
                    ((Nat.mul_div_le M₀ d).trans (Nat.div_le_self r₀ r))
                have hmem : N / (d * e) ∈ Finset.Icc (max 1 (N / r₀)) N :=
                  Finset.mem_Icc.mpr ⟨max_le (Nat.pos_of_ne_zero h0) (Nat.div_le_div_left hde_le
                    (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd_dvd hM₀_pos) he_pos)),
                    Nat.div_le_self N (d * e)⟩
                exact Finset.le_sup'
                  (fun N' : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 N', χ n * ξ⁻¹ n / (n : ℂ)‖) hmem
            rw [hrew_t, norm_mul, hμe, one_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast,
              hconj_t]
            have hce : ‖χ⁻¹ e‖ * ‖ξ e‖ ≤ 1 := by
              simpa using mul_le_mul (χ⁻¹.norm_le_one e) (ξ.norm_le_one e) (norm_nonneg _)
                zero_le_one
            exact (mul_le_mul (div_le_div_of_nonneg_right hce (Nat.cast_nonneg e)) hle_supN
              (norm_nonneg _) (by positivity)).trans_eq (by ring)
          · simp only [hsqe, ↓reduceIte, zero_mul,
              ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqe,
              Int.cast_zero, zero_mul, norm_zero, le_refl]
        by_cases hsqm : Squarefree (M₀ / d)
        · simp only [hsqm, ↓reduceIte]
          have hnorm_fac : ‖(χ⁻¹ d / (d : ℂ)) * (((r₀ / d).totient : ℂ)⁻¹) *
              (μ (M₀ / d) : ℂ) * ξ⁻¹ (M₀ / d)‖ ≤
              (1 / ((d : ℝ) * ((M₀ / d).totient : ℝ))) / (r.totient : ℝ) := by
            have hμm : ‖(μ (M₀ / d) : ℂ)‖ = 1 := by
              rw [Complex.norm_intCast, ← Int.cast_abs,
                ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsqm, Int.cast_one]
            rw [norm_mul, norm_mul, norm_mul, hμm, mul_one, norm_div, Complex.norm_natCast,
              norm_inv, Complex.norm_natCast]
            have hprod_le : (1 / (d : ℝ)) * (((r₀ / d).totient : ℝ)⁻¹) ≤
                (1 / ((d : ℝ) * ((M₀ / d).totient : ℝ))) / (r.totient : ℝ) := by
              have h1 : (((r₀ / d).totient : ℝ)⁻¹) ≤
                  ((r.totient : ℝ) * ((M₀ / d).totient : ℝ))⁻¹ :=
                inv_anti₀ (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hr_pos))
                  (Nat.cast_pos.mpr (Nat.totient_pos.mpr hk_pos))) (by exact_mod_cast htot_le)
              calc (1 / (d : ℝ)) * (((r₀ / d).totient : ℝ)⁻¹)
                  ≤ (1 / (d : ℝ)) * ((r.totient : ℝ) * ((M₀ / d).totient : ℝ))⁻¹ :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = _ := by ring
            have hd1 : ‖χ⁻¹ d‖ / (d : ℝ) ≤ 1 / (d : ℝ) :=
              div_le_div_of_nonneg_right (χ⁻¹.norm_le_one d) (Nat.cast_nonneg d)
            have h2 := mul_le_mul hd1 (le_refl (((r₀ / d).totient : ℝ)⁻¹))
              (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity)
            exact (mul_le_of_le_one_right (by positivity) (ξ⁻¹.norm_le_one _)).trans
              (h2.trans hprod_le)
          rw [norm_mul]
          exact (mul_le_mul hnorm_fac hsum_h' (norm_nonneg _) (by positivity)).trans_eq (by ring)
        · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqm, hsqm]
      calc ‖∑ d ∈ M₀.divisors, _‖
          ≤ ∑ d ∈ M₀.divisors, ((if Squarefree (M₀ / d) then
                (1 / ((d : ℝ) * ((M₀ / d).totient : ℝ))) *
                  ∑ e ∈ (M₀ / d).divisors, if Squarefree e then (1 : ℝ) / e else 0
              else 0) / (r.totient : ℝ)) * supN :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hd_pt)
        _ = (∑ d ∈ M₀.divisors, if Squarefree (M₀ / d) then
                (1 / ((d : ℝ) * ((M₀ / d).totient : ℝ))) *
                  ∑ e ∈ (M₀ / d).divisors, if Squarefree e then (1 : ℝ) / e else 0
              else 0) / (r.totient : ℝ) * supN := by
            rw [← Finset.sum_mul, ← Finset.sum_div]
        _ ≤ (2 / (r.totient : ℝ)) * supN := by
            gcongr; exact Pretentious.sum_divisors_moebius_div_totient_le M₀ hM₀_pos
    rw [norm_mul, norm_mul, norm_mul, hpar_val, hgs_norm]
    have hpre : 2 * ‖ξ (a₀ : ZMod r)‖ * Real.sqrt r ≤ 2 * Real.sqrt r := by
      have h1 : 2 * ‖ξ (a₀ : ZMod r)‖ ≤ 2 := by
        linarith [ξ.norm_le_one (a₀ : ZMod r)]
      exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    exact (mul_le_mul hpre hd_sum_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · have hχ_cases : χ (-1 : ZMod q) = 1 ∨ χ (-1 : ZMod q) = -1 := mul_self_eq_one_iff.mp hχ_sq
    have hξ_cases : ξ (-1 : ZMod r) = 1 ∨ ξ (-1 : ZMod r) = -1 :=
      mul_self_eq_one_iff.mp (by rw [← map_mul]; simp)
    have hzero : 1 - χ⁻¹ (-1) * ξ⁻¹ (-1) = 0 := by
      rw [hχ_inv_neg, hpar]
      rcases hχ_cases with hχ1 | hχ1 <;> rcases hξ_cases with hξ1 | hξ1 <;>
        simp [hχ1, hξ1] at hopp ⊢
    simp [hopp, hzero]

end DirichletCharacter
