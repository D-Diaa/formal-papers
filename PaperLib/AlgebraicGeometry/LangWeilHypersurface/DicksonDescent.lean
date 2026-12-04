/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Dickson

/-!
# Descent and ODE characterization of Dickson polynomials

This file provides the polynomial algebra ingredients for the Fried--Turnwald theorem:

1. **Algebraic-closure descent** (`Polynomial.dickson_descent`, `Polynomial.indec_descent`):
   when `char F ∤ deg f`, both affine first-kind Dickson representations and nontrivial
   polynomial decompositions descend from any extension field `K / F` back to `F`.
2. **Dickson ODE and uniqueness** (`Polynomial.dickson_one_one_ode`,
   `Polynomial.eq_C_mul_dickson_of_ode`): the first-kind Dickson polynomial `D_{p, 1}` satisfies
   `(X ^ 2 - 4) * (D') ^ 2 = p ^ 2 * (D ^ 2 - 4)`, and for `char K = 0 ∨ p < char K` this ODE
   characterizes `±D_{p, 1}` among degree-`p` polynomials.
3. **Ramification-to-Dickson recognition** (`Polynomial.dickson_of_pow_form`,
   `Polynomial.dickson_of_pell_form`): the two ramification configurations arising from
   Burnside's theorem for prime degree `p > 4` both force `f` to be an affine Dickson polynomial.
-/

namespace Polynomial

open scoped Polynomial

private theorem finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (lcoeff R n) f s

section DicksonBasics

variable {R : Type*} [CommRing R]

private theorem dickson_one_zero_param : ∀ {n : ℕ}, 1 ≤ n → dickson 1 (0 : R) n = X ^ n
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | 2, _ => by simp [sq]
  | n + 3, _ => by
    rw [dickson_add_two, C_0, zero_mul, sub_zero, dickson_one_zero_param (by omega)]
    ring

private theorem dickson_one_scaling (s : R) :
    ∀ n : ℕ, (dickson 1 (s ^ 2) n).comp (C s * X) = C (s ^ n) * dickson 1 1 n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [dickson_add_two, sub_comp, mul_comp, mul_comp, X_comp, C_comp,
      dickson_one_scaling s (n + 1), dickson_one_scaling s n, dickson_add_two, C_1, one_mul]
    simp only [map_pow, mul_sub]
    ring

private theorem dickson_one_two (a : R) : dickson 1 a 2 = X ^ 2 - C (2 * a) := by
  rw [dickson_two]
  have h31 : (3 - (1 : ℕ) : R[X]) = C 2 := by simp [C_ofNat]; norm_num
  rw [h31, ← C_mul, mul_comm a 2]

private theorem monic_and_natDegree_dickson_one [Nontrivial R] (a : R) :
    ∀ {n : ℕ}, 1 ≤ n → (dickson 1 a n).Monic ∧ (dickson 1 a n).natDegree = n
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [monic_X]
  | 2, _ => by
    rw [dickson_one_two]
    have hlt : (C (2 * a) : R[X]).degree < (X ^ 2 : R[X]).degree := by
      calc
        (C (2 * a) : R[X]).degree ≤ 0 := degree_C_le
        _ < 2 := by decide
        _ = (X ^ 2 : R[X]).degree := by simp
    refine ⟨(monic_X_pow 2).sub_of_left hlt, ?_⟩
    rw [natDegree_sub_C, natDegree_X_pow]
  | n + 3, _ => by
    obtain ⟨hm1, hd1⟩ := monic_and_natDegree_dickson_one a (n := n + 2) (by omega)
    obtain ⟨hm0, hd0⟩ := monic_and_natDegree_dickson_one a (n := n + 1) (by omega)
    rw [dickson_add_two]
    have hXmon : (X * dickson 1 a (n + 2)).Monic := monic_X.mul hm1
    have hXdeg : (X * dickson 1 a (n + 2)).natDegree = n + 3 := by
      rw [monic_X.natDegree_mul hm1, natDegree_X, hd1]
      omega
    have hlt_nat :
        (C a * dickson 1 a (n + 1)).natDegree < (X * dickson 1 a (n + 2)).natDegree := by
      have h1 := natDegree_C_mul_le a (dickson 1 a (n + 1))
      omega
    have hlt : (C a * dickson 1 a (n + 1)).degree < (X * dickson 1 a (n + 2)).degree :=
      degree_lt_degree hlt_nat
    exact ⟨hXmon.sub_of_left hlt,
      (natDegree_sub_eq_left_of_natDegree_lt hlt_nat).trans hXdeg⟩

private theorem coeff_dickson_one_self (a : R) {n : ℕ} (hn : 1 ≤ n) :
    (dickson 1 a n).coeff n = 1 := by
  nontriviality R
  obtain ⟨hm, hd⟩ := monic_and_natDegree_dickson_one a hn
  have h := hm.coeff_natDegree
  rwa [hd] at h

private theorem coeff_dickson_one_of_gt (a : R) {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) :
    (dickson 1 a n).coeff k = 0 := by
  nontriviality R
  obtain ⟨_, hd⟩ := monic_and_natDegree_dickson_one a hn
  exact coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hk)

private theorem coeff_dickson_one_sub_one (a : R) :
    ∀ {n : ℕ}, 1 ≤ n → (dickson 1 a n).coeff (n - 1) = 0
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | 2, _ => by
    rw [dickson_one_two]
    simp [coeff_X_pow]
  | n + 3, _ => by
    rw [dickson_add_two, coeff_sub, show n + 3 - 1 = (n + 1) + 1 by omega, coeff_X_mul,
      coeff_C_mul]
    have h1 : (dickson 1 a (n + 2)).coeff (n + 1) = 0 :=
      coeff_dickson_one_sub_one a (n := n + 2) (by omega)
    have h2 : (dickson 1 a (n + 1)).coeff (n + 2) = 0 :=
      coeff_dickson_one_of_gt a (n := n + 1) (by omega) (by omega)
    rw [h1, h2, mul_zero, sub_zero]

private theorem coeff_dickson_one_sub_two (a : R) :
    ∀ {n : ℕ}, 2 ≤ n → (dickson 1 a n).coeff (n - 2) = -(n : R) * a
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by
    rw [dickson_one_two]
    simp
  | n + 3, _ => by
    rw [dickson_add_two, coeff_sub, show n + 3 - 2 = n + 1 by omega, coeff_X_mul, coeff_C_mul]
    have h1 : (dickson 1 a (n + 2)).coeff n = -((n + 2 : ℕ) : R) * a := by
      simpa using coeff_dickson_one_sub_two a (n := n + 2) (by omega)
    have h2 : (dickson 1 a (n + 1)).coeff (n + 1) = 1 :=
      coeff_dickson_one_self a (n := n + 1) (by omega)
    rw [h1, h2]
    push_cast
    ring

end DicksonBasics

section Descent

private theorem coeff_comp_X_add_C_eq_zero_of_lt {K : Type*} [Field K] {r : K[X]} {b : K}
    {m k : ℕ} (hr : ∀ j, m ≤ j → r.coeff j = 0) (hk : m ≤ k) :
    (r.comp (X + C b)).coeff k = 0 := by
  by_cases hr0 : r = 0
  · simp [hr0]
  have hdeg : r.natDegree < m := by
    by_contra h
    push Not at h
    exact leadingCoeff_ne_zero.mpr hr0 (hr r.natDegree h)
  have hcomp_deg : (r.comp (X + C b)).natDegree < m := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    exact hdeg
  exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hcomp_deg hk)

private theorem dickson_comp_X_add_C_top_coeffs {K : Type*} [Field K] (a b : K) {n : ℕ}
    (hn : 3 ≤ n) :
    ((dickson 1 a n).comp (X + C b)).coeff n = 1 ∧
      ((dickson 1 a n).comp (X + C b)).coeff (n - 1) = (n : K) * b ∧
      ((dickson 1 a n).comp (X + C b)).coeff (n - 2) =
        (n.choose 2 : K) * b ^ 2 - (n : K) * a := by
  set D : K[X] := dickson 1 a n
  set r : K[X] := D - X ^ n + C ((n : K) * a) * X ^ (n - 2)
  have hD : D = X ^ n - C ((n : K) * a) * X ^ (n - 2) + r := by
    dsimp [r]
    ring
  have hr : ∀ j, n - 2 ≤ j → r.coeff j = 0 := by
    intro j hj
    dsimp [r]
    rw [coeff_X_pow, coeff_C_mul_X_pow]
    by_cases hjn : j = n
    · subst hjn
      rw [ite_eq_left rfl, ite_eq_right (by omega), coeff_dickson_one_self a (by omega)]
      ring
    · by_cases hjn1 : j = n - 1
      · subst hjn1
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          coeff_dickson_one_sub_one a (by omega)]
        ring
      · by_cases hjn2 : j = n - 2
        · subst hjn2
          rw [ite_eq_right (by omega), ite_eq_left rfl,
            coeff_dickson_one_sub_two a (by omega)]
          ring
        · have hgt : n < j := by omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
            coeff_dickson_one_of_gt a (by omega) hgt]
          ring
  have hcomp : D.comp (X + C b) =
      (X + C b) ^ n - C ((n : K) * a) * (X + C b) ^ (n - 2) + r.comp (X + C b) := by
    conv_lhs => rw [hD]
    simp only [add_comp, sub_comp, pow_comp, mul_comp, C_comp, X_comp]
  have hbin : ∀ m k, ((X + C b) ^ m).coeff k = (m.choose k : K) * b ^ (m - k) := by
    intro m k
    rw [add_pow, finset_sum_coeff]
    have hterm : ∀ i, (X ^ i * (C b) ^ (m - i) * (m.choose i : K[X])).coeff k =
        if i = k then (m.choose i : K) * b ^ (m - i) else 0 := by
      intro i
      rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ i), coeff_C_mul,
        coeff_X_pow]
      by_cases hik : i = k
      · subst hik; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right (Ne.symm hik), ite_eq_right hik]; ring
    simp_rw [hterm]
    by_cases hkm : k ≤ m
    · rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k,
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.cast_zero, zero_mul,
        Finset.sum_ite_eq' (Finset.range (m + 1)) k, ite_eq_right (by simp; omega)]
  rw [hcomp]
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_add, coeff_sub, coeff_C_mul, hbin n n, hbin (n - 2) n,
      coeff_comp_X_add_C_eq_zero_of_lt hr (by omega), Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rw [coeff_add, coeff_sub, coeff_C_mul, hbin n (n - 1), hbin (n - 2) (n - 1),
      coeff_comp_X_add_C_eq_zero_of_lt hr (by omega),
      ← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
      Nat.choose_one_right, pow_one, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rw [coeff_add, coeff_sub, coeff_C_mul, hbin n (n - 2), hbin (n - 2) (n - 2),
      coeff_comp_X_add_C_eq_zero_of_lt hr (le_refl _),
      ← Nat.choose_symm (by omega : n - 2 ≤ n), show n - (n - 2) = 2 by omega, Nat.choose_self,
      Nat.sub_self, pow_zero]
    simp

public theorem dickson_descent {F K : Type*} [Field F] [Field K] [Algebra F K]
    {f : F[X]} (hdeg : 3 ≤ f.natDegree) (hn : (f.natDegree : F) ≠ 0)
    {α a b c : K} (hα : α ≠ 0)
    (heq : f.map (algebraMap F K) =
      C α * (dickson 1 a f.natDegree).comp (X + C b) + C c) :
    ∃ α₀ a₀ b₀ c₀ : F, α₀ ≠ 0 ∧
      f = C α₀ * (dickson 1 a₀ f.natDegree).comp (X + C b₀) + C c₀ := by
  let ι := algebraMap F K
  set n := f.natDegree
  obtain ⟨hc_n, hc_n1, hc_n2⟩ := dickson_comp_X_add_C_top_coeffs a b hdeg
  have hfn : ι (f.coeff n) = α := by
    have h := congrArg (fun p : K[X] => p.coeff n) heq
    rw [coeff_map, coeff_add, coeff_C_mul, hc_n, mul_one, coeff_C, ite_eq_right (by omega),
      add_zero] at h
    exact h
  set α₀ : F := f.coeff n
  have hα₀ : α₀ ≠ 0 := fun h0 => hα (hfn ▸ by rw [h0, map_zero])
  have hfn1 : ι (f.coeff (n - 1)) = ι (α₀ * (n : F)) * b := by
    have h := congrArg (fun p : K[X] => p.coeff (n - 1)) heq
    rw [coeff_map, coeff_add, coeff_C_mul, hc_n1, coeff_C, ite_eq_right (by omega),
      add_zero, ← hfn] at h
    simpa only [map_mul, map_natCast, mul_assoc] using h
  set b₀ : F := f.coeff (n - 1) / (α₀ * (n : F))
  have hb : b = ι b₀ := by
    have hmul0 : ι (α₀ * (n : F)) ≠ 0 := by
      rw [map_ne_zero_iff ι ι.injective]
      exact mul_ne_zero hα₀ hn
    apply mul_left_cancel₀ hmul0
    rw [← hfn1, ← map_mul, mul_div_cancel₀ _ (mul_ne_zero hα₀ hn)]
  have hfn2 : ι (f.coeff (n - 2)) =
      ι α₀ * (ι ((n.choose 2 : F) * b₀ ^ 2) - ι (n : F) * a) := by
    have h := congrArg (fun p : K[X] => p.coeff (n - 2)) heq
    rw [coeff_map, coeff_add, coeff_C_mul, hc_n2, coeff_C, ite_eq_right (by omega), add_zero,
      ← hfn, hb] at h
    simpa only [map_mul, map_pow, map_natCast] using h
  set a₀ : F := ((n.choose 2 : F) * b₀ ^ 2 - f.coeff (n - 2) / α₀) / (n : F)
  have ha : a = ι a₀ := by
    have h1 : ι (n : F) * a = ι ((n.choose 2 : F) * b₀ ^ 2 - f.coeff (n - 2) / α₀) := by
      have hαk : ι α₀ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hα₀
      apply mul_left_cancel₀ hαk
      rw [map_sub, map_div₀, mul_sub, mul_div_cancel₀ _ hαk]
      linear_combination hfn2
    have hnk : ι (n : F) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hn
    apply mul_left_cancel₀ hnk
    rw [h1, ← map_mul, mul_div_cancel₀ _ hn]
  set c₀ : F := f.eval 0 - α₀ * ((dickson 1 a₀ n).comp (X + C b₀)).eval 0
  have hc : c = ι c₀ := by
    have h := congrArg (fun p : K[X] => p.eval 0) heq
    rw [eval_map, eval₂_at_zero, eval_add, eval_mul, eval_C, eval_C, ← hfn, ha, hb] at h
    have hcomp_map : (dickson 1 (ι a₀) n).comp (X + C (ι b₀)) =
        ((dickson 1 a₀ n).comp (X + C b₀)).map ι := by
      rw [Polynomial.map_comp, map_dickson, Polynomial.map_add, map_X, map_C]
    rw [hcomp_map, eval_map, eval₂_at_zero] at h
    change ι (f.coeff 0) = _ at h
    have hev0 : f.eval 0 = f.coeff 0 := (coeff_zero_eq_eval_zero f).symm
    have hdev0 : ((dickson 1 a₀ n).comp (X + C b₀)).eval 0 =
        ((dickson 1 a₀ n).comp (X + C b₀)).coeff 0 :=
      (coeff_zero_eq_eval_zero _).symm
    dsimp [c₀]
    rw [hev0, hdev0, map_sub, map_mul]
    linear_combination -h
  refine ⟨α₀, a₀, b₀, c₀, hα₀, ?_⟩
  apply Polynomial.map_injective ι ι.injective
  rw [heq, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, Polynomial.map_comp,
    map_dickson, Polynomial.map_add, map_X, map_C, ← hfn, ← ha, ← hb, ← hc]

private theorem exists_map_eq_of_coeffs_in_range {F K : Type*} [Field F] [Field K] [Algebra F K]
    {p : K[X]} (hp : ∀ k, p.coeff k ∈ Set.range (algebraMap F K)) :
    ∃ p₀ : F[X], p₀.map (algebraMap F K) = p := by
  classical
  let ι := algebraMap F K
  let f : ℕ → F := fun k => (hp k).choose
  have hf : ∀ k, ι (f k) = p.coeff k := fun k => (hp k).choose_spec
  let p₀ : F[X] := ∑ k ∈ p.support, monomial k (f k)
  refine ⟨p₀, ?_⟩
  ext k
  rw [coeff_map, finset_sum_coeff]
  simp_rw [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  by_cases hk : p.coeff k = 0
  · rw [ite_eq_right (mt mem_support_iff.mp (not_not.mpr hk)), map_zero, hk]
  · rw [ite_eq_left (mem_support_iff.mpr hk), hf k]

private theorem coeff_pow_eq_of_top_parts {K : Type*} [Field K]
    {h h_hi h_lo : K[X]} {d j e : ℕ} {a : K}
    (hh : h = h_hi + C a * X ^ (d - j) + h_lo)
    (hhi_mon : h_hi.Monic) (hhi_deg : h_hi.natDegree = d)
    (hlo : ∀ k, d - j ≤ k → h_lo.coeff k = 0)
    (hj1 : 1 ≤ j) (hjd : j < d) (he : 1 ≤ e) :
    (h ^ e).coeff (e * d - j) = (h_hi ^ e).coeff (e * d - j) + (e : K) * a := by
  set δ : K[X] := C a * X ^ (d - j) + h_lo
  have hh' : h = h_hi + δ := by rw [hh, add_assoc]
  have hδ_le : δ.natDegree ≤ d - j := by
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact natDegree_C_mul_X_pow_le _ _
    · by_cases hlo0 : h_lo = 0
      · simp [hlo0]
      · have hlt : h_lo.natDegree < d - j := by
          by_contra hge
          push Not at hge
          exact leadingCoeff_ne_zero.mpr hlo0 (hlo _ hge)
        exact hlt.le
  rw [hh', add_comm h_hi δ, add_pow, finset_sum_coeff]
  have hsplit : ∑ k ∈ Finset.range (e + 1),
      (δ ^ k * h_hi ^ (e - k) * (e.choose k : K[X])).coeff (e * d - j) =
      (δ ^ 0 * h_hi ^ (e - 0) * (e.choose 0 : K[X])).coeff (e * d - j) +
        (δ ^ 1 * h_hi ^ (e - 1) * (e.choose 1 : K[X])).coeff (e * d - j) := by
    have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (e + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset h01]
    · rw [Finset.sum_pair (by decide)]
    · intro k hk hnot
      have hk_lt : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk2 : 2 ≤ k := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        omega
      apply coeff_eq_zero_of_natDegree_lt
      calc
        (δ ^ k * h_hi ^ (e - k) * (e.choose k : K[X])).natDegree
            ≤ (δ ^ k * h_hi ^ (e - k)).natDegree + (e.choose k : K[X]).natDegree :=
          natDegree_mul_le
        _ ≤ (δ ^ k).natDegree + (h_hi ^ (e - k)).natDegree + 0 := by
          have h1 : (δ ^ k * h_hi ^ (e - k)).natDegree ≤
              (δ ^ k).natDegree + (h_hi ^ (e - k)).natDegree := natDegree_mul_le
          have h2 : (e.choose k : K[X]).natDegree = 0 := natDegree_natCast _
          omega
        _ ≤ k * (d - j) + (e - k) * d := by
          have h1 : (δ ^ k).natDegree ≤ k * δ.natDegree := natDegree_pow_le
          have h2 : k * δ.natDegree ≤ k * (d - j) := Nat.mul_le_mul_left k hδ_le
          have h3 : (h_hi ^ (e - k)).natDegree ≤ (e - k) * h_hi.natDegree := natDegree_pow_le
          rw [hhi_deg] at h3
          omega
        _ < e * d - j := by
          have hkj : k * (d - j) + k * j = k * d := by
            rw [← mul_add, Nat.sub_add_cancel hjd.le]
          have hkd : k * d + (e - k) * d = e * d := by
            rw [← add_mul, Nat.add_sub_of_le hk_lt]
          have h2j : j < k * j := by nlinarith
          omega
  rw [hsplit]
  simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_one, Nat.choose_one_right]
  congr 1
  have h1 : δ * h_hi ^ (e - 1) * (e : K[X]) =
      C ((e : K) * a) * (h_hi ^ (e - 1) * X ^ (d - j)) +
        C (e : K) * (h_lo * h_hi ^ (e - 1)) := by
    dsimp [δ]
    rw [C_mul, C_eq_natCast]
    ring
  rw [h1, coeff_add, coeff_C_mul, coeff_C_mul]
  have hlo_term : (h_lo * h_hi ^ (e - 1)).coeff (e * d - j) = 0 := by
    by_cases hlo0 : h_lo = 0
    · simp [hlo0]
    · have hlt : h_lo.natDegree < d - j := by
        by_contra hge
        push Not at hge
        exact leadingCoeff_ne_zero.mpr hlo0 (hlo _ hge)
      apply coeff_eq_zero_of_natDegree_lt
      calc
        (h_lo * h_hi ^ (e - 1)).natDegree
            ≤ h_lo.natDegree + (h_hi ^ (e - 1)).natDegree := natDegree_mul_le
        _ ≤ h_lo.natDegree + (e - 1) * d := by
          have := natDegree_pow_le (p := h_hi) (n := e - 1)
          rw [hhi_deg] at this
          omega
        _ < (d - j) + (e - 1) * d := by omega
        _ = e * d - j := by
          have : (e - 1) * d + d = e * d := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel he]
          omega
  rw [hlo_term, mul_zero, add_zero]
  have hmon_pow : (h_hi ^ (e - 1)).Monic := hhi_mon.pow (e - 1)
  have hdeg_pow : (h_hi ^ (e - 1)).natDegree = (e - 1) * d := by
    rw [hhi_mon.natDegree_pow, hhi_deg]
  have hidx : e * d - j = (e - 1) * d + (d - j) := by
    have : (e - 1) * d + d = e * d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel he]
    omega
  rw [hidx, coeff_mul_X_pow, ← hdeg_pow, hmon_pow.coeff_natDegree, mul_one]

public theorem indec_descent {F K : Type*} [Field F] [Field K] [Algebra F K]
    {f : F[X]} (hn : (f.natDegree : F) ≠ 0)
    {g h : K[X]} (hg : 2 ≤ g.natDegree) (hh : 2 ≤ h.natDegree)
    (heq : f.map (algebraMap F K) = g.comp h) :
    ∃ g₀ h₀ : F[X], 2 ≤ g₀.natDegree ∧ 2 ≤ h₀.natDegree ∧ f = g₀.comp h₀ := by
  let ι := algebraMap F K
  -- Normalize `h₁` to be monic with constant term `0`, preserving `g₁.comp h₁ = f.map ι`.
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hh; omega
  have hlu : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hh0
  let h₁ : K[X] := C h.leadingCoeff⁻¹ * (h - C (h.coeff 0))
  let g₁ : K[X] := g.comp (C h.leadingCoeff * X + C (h.coeff 0))
  have hh₁_deg : h₁.natDegree = h.natDegree := by
    dsimp [h₁]
    rw [natDegree_C_mul (inv_ne_zero hlu), natDegree_sub_C]
  have hh₁_mon : h₁.Monic := by
    dsimp [h₁]
    have hsub_lc : (h - C (h.coeff 0)).leadingCoeff = h.leadingCoeff := by
      rw [leadingCoeff, natDegree_sub_C, coeff_sub, coeff_C, ite_eq_right (by omega), sub_zero,
        leadingCoeff]
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hsub_lc, inv_mul_cancel₀ hlu]
  have hh₁_c0 : h₁.coeff 0 = 0 := by
    simp [h₁]
  have hg₁_deg : g₁.natDegree = g.natDegree := by
    dsimp [g₁]
    rw [natDegree_comp, natDegree_add_C, natDegree_C_mul hlu, natDegree_X, mul_one]
  have heq₁ : f.map ι = g₁.comp h₁ := by
    rw [heq]
    dsimp [g₁, h₁]
    rw [comp_assoc]
    congr 1
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hlu, C_1, one_mul, sub_add_cancel]
  set d := h₁.natDegree
  set e := g₁.natDegree
  have hd2 : 2 ≤ d := hh₁_deg.symm ▸ hh
  have he2 : 2 ≤ e := hg₁_deg.symm ▸ hg
  have hdeg_mul : f.natDegree = e * d := by
    have h1 := congrArg natDegree heq₁
    rw [natDegree_map_eq_of_injective ι.injective, natDegree_comp] at h1
    exact h1
  have he_ne : (e : F) ≠ 0 := by
    intro he0
    apply hn
    rw [hdeg_mul, Nat.cast_mul, he0, zero_mul]
  have hg₁0 : g₁ ≠ 0 := by
    intro h0
    have : e = 0 := by dsimp [e]; rw [h0, natDegree_zero]
    omega
  have hfc_ne : f.leadingCoeff ≠ 0 := by
    intro h0
    have hf0 : f = 0 := leadingCoeff_eq_zero.mp h0
    rw [hf0, natDegree_zero, Nat.cast_zero] at hn
    exact hn rfl
  have hg₁_lc : g₁.leadingCoeff = ι f.leadingCoeff := by
    have h1 := congrArg leadingCoeff heq₁
    rw [leadingCoeff_map_of_injective ι.injective, leadingCoeff_comp (by omega : d ≠ 0),
      hh₁_mon.leadingCoeff, one_pow, mul_one] at h1
    exact h1.symm
  -- Step 1: strong induction on `j < d` shows every coefficient `h₁.coeff (d - j)` lies in `ι`.
  have hh₁_range : ∀ j, j ≤ d → h₁.coeff (d - j) ∈ Set.range ι := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjd
      by_cases hj0 : j = 0
      · subst hj0
        rw [Nat.sub_zero]
        exact ⟨1, by rw [map_one]; exact hh₁_mon.coeff_natDegree.symm⟩
      by_cases hjeqd : j = d
      · subst hjeqd
        rw [Nat.sub_self, hh₁_c0]
        exact ⟨0, map_zero ι⟩
      have hj1 : 1 ≤ j := by omega
      have hjlt : j < d := by omega
      -- Split `h₁ = h_hi + C (h₁.coeff (d - j)) * X ^ (d - j) + h_lo`.
      let h_hi : K[X] := ∑ t ∈ Finset.range j, monomial (d - t) (h₁.coeff (d - t))
      let h_lo : K[X] := h₁ - h_hi - C (h₁.coeff (d - j)) * X ^ (d - j)
      have hh_split : h₁ = h_hi + C (h₁.coeff (d - j)) * X ^ (d - j) + h_lo := by
        dsimp [h_lo]; ring
      have hhi_coeff : ∀ k, h_hi.coeff k =
          if d - j < k ∧ k ≤ d then h₁.coeff k else 0 := by
        intro k
        dsimp [h_hi]
        rw [finset_sum_coeff]
        by_cases hk : d - j < k ∧ k ≤ d
        · rw [ite_eq_left hk, Finset.sum_eq_single (d - k)]
          · rw [coeff_monomial_apply, ite_eq_left (by omega), show d - (d - k) = k by omega]
          · intro t ht hne
            have ht' : t < j := Finset.mem_range.mp ht
            rw [coeff_monomial_apply, ite_eq_right (by omega)]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [ite_eq_right hk]
          refine Finset.sum_eq_zero fun t ht => ?_
          have ht' : t < j := Finset.mem_range.mp ht
          rw [coeff_monomial_apply, ite_eq_right (by omega)]
      have hhi_deg : h_hi.natDegree = d := by
        apply le_antisymm
        · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
          rw [hhi_coeff, ite_eq_right (by omega)]
        · refine le_natDegree_of_ne_zero ?_
          rw [hhi_coeff, ite_eq_left ⟨by omega, le_refl d⟩, hh₁_mon.coeff_natDegree]
          exact one_ne_zero
      have hhi_mon : h_hi.Monic := by
        rw [Monic, leadingCoeff, hhi_deg, hhi_coeff, ite_eq_left ⟨by omega, le_refl d⟩,
          hh₁_mon.coeff_natDegree]
      have hlo_zero : ∀ k, d - j ≤ k → h_lo.coeff k = 0 := by
        intro k hk
        dsimp [h_lo]
        rw [hhi_coeff, coeff_C_mul_X_pow]
        by_cases hkd : k ≤ d
        · by_cases hk_eq : k = d - j
          · subst hk_eq
            rw [ite_eq_right (by omega), ite_eq_left rfl]
            ring
          · rw [ite_eq_left ⟨by omega, hkd⟩, ite_eq_right hk_eq]
            ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega : d < k)]
          ring
      have hhi_in_range : ∀ k, h_hi.coeff k ∈ Set.range ι := by
        intro k
        rw [hhi_coeff]
        split_ifs with hk
        · have := ih (d - k) (by omega) (by omega)
          rwa [show d - (d - k) = k by omega] at this
        · exact ⟨0, map_zero ι⟩
      obtain ⟨h_hi₀, hh_hi₀⟩ := exists_map_eq_of_coeffs_in_range hhi_in_range
      -- Split `g₁ = C (ι f.leadingCoeff) * X ^ e + g_rem` with `g_rem.natDegree < e`.
      let g_rem : K[X] := g₁ - C (ι f.leadingCoeff) * X ^ e
      have hg₁_split : g₁ = C (ι f.leadingCoeff) * X ^ e + g_rem := by dsimp [g_rem]; ring
      have hg_rem_deg : g_rem.natDegree < e := by
        by_cases hr0 : g_rem = 0
        · simp [hr0]; omega
        · by_contra hge
          push Not at hge
          have hle : g_rem.natDegree ≤ e :=
            (natDegree_sub_le_of_le (le_refl e) (natDegree_C_mul_X_pow_le _ _)).trans
              (max_self e).le
          have heq_deg : g_rem.natDegree = e := le_antisymm hle hge
          have hlc : g_rem.coeff e = 0 := by
            dsimp [g_rem]
            rw [coeff_C_mul_X_pow, ite_eq_left rfl, ← hg₁_lc, leadingCoeff, sub_self]
          exact leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq_deg, hlc])
      have hg_rem_comp_coeff : (g_rem.comp h₁).coeff (e * d - j) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_comp, show h₁.natDegree = d from rfl]
        have : g_rem.natDegree * d ≤ (e - 1) * d := Nat.mul_le_mul_right d (by omega)
        have h1 : (e - 1) * d + d = e * d := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ e)]
        omega
      have hcoeff_eq := congrArg (fun p : K[X] => p.coeff (e * d - j)) heq₁
      rw [coeff_map, hg₁_split, add_comp, mul_comp, C_comp, pow_comp, X_comp,
        coeff_add, hg_rem_comp_coeff, add_zero, coeff_C_mul,
        coeff_pow_eq_of_top_parts hh_split hhi_mon hhi_deg hlo_zero hj1 hjlt (by omega)]
        at hcoeff_eq
      rw [← hh_hi₀, ← Polynomial.map_pow, coeff_map] at hcoeff_eq
      refine ⟨(f.coeff (e * d - j) / f.leadingCoeff -
          (h_hi₀ ^ e).coeff (e * d - j)) / (e : F), ?_⟩
      have hmul_ne : ι f.leadingCoeff * ι (e : F) ≠ 0 := by
        rw [← map_mul, map_ne_zero_iff ι ι.injective]
        exact mul_ne_zero hfc_ne he_ne
      apply mul_left_cancel₀ hmul_ne
      rw [map_div₀, map_sub, map_div₀]
      have hfck : ι f.leadingCoeff ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hfc_ne
      have hek : ι (e : F) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr he_ne
      have hcast_e : (e : K) = ι (e : F) := (map_natCast ι e).symm
      rw [hcast_e] at hcoeff_eq
      field_simp [hfck, hek]
      linear_combination hcoeff_eq
  have hh₁_all_range : ∀ k, h₁.coeff k ∈ Set.range ι := by
    intro k
    by_cases hkd : k ≤ d
    · have := hh₁_range (d - k) (by omega)
      rwa [show d - (d - k) = k by omega] at this
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : d < k)]
      exact ⟨0, map_zero ι⟩
  obtain ⟨h₀, hh₀⟩ := exists_map_eq_of_coeffs_in_range hh₁_all_range
  -- Step 2: descending induction on `t ≤ e` shows every `g₁.coeff (e - t)` lies in `ι`.
  have hg₁_range : ∀ t, t ≤ e → g₁.coeff (e - t) ∈ Set.range ι := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hte
      let g_hi : K[X] := ∑ s ∈ Finset.range t, monomial (e - s) (g₁.coeff (e - s))
      let g_lo : K[X] := g₁ - g_hi
      have hg_hi_in_range : ∀ k, g_hi.coeff k ∈ Set.range ι := by
        intro k
        dsimp [g_hi]
        rw [finset_sum_coeff]
        by_cases hk : e - t < k ∧ k ≤ e
        · rw [Finset.sum_eq_single (e - k)]
          · rw [coeff_monomial_apply, ite_eq_left (by omega), show e - (e - k) = k by omega]
            have := ih (e - k) (by omega) (by omega)
            rwa [show e - (e - k) = k by omega] at this
          · intro s hs hne
            have hs' : s < t := Finset.mem_range.mp hs
            rw [coeff_monomial_apply, ite_eq_right (by omega)]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [Finset.sum_eq_zero]
          · exact ⟨0, map_zero ι⟩
          · intro s hs
            have hs' : s < t := Finset.mem_range.mp hs
            rw [coeff_monomial_apply, ite_eq_right (by omega)]
      obtain ⟨g_hi₀, hg_hi₀⟩ := exists_map_eq_of_coeffs_in_range hg_hi_in_range
      have hg_hi_coeff : ∀ k, g_hi.coeff k =
          if e - t < k ∧ k ≤ e then g₁.coeff k else 0 := by
        intro k
        dsimp [g_hi]
        rw [finset_sum_coeff]
        by_cases hk : e - t < k ∧ k ≤ e
        · rw [ite_eq_left hk, Finset.sum_eq_single (e - k)]
          · rw [coeff_monomial_apply, ite_eq_left (by omega), show e - (e - k) = k by omega]
          · intro s hs hne
            have hs' : s < t := Finset.mem_range.mp hs
            rw [coeff_monomial_apply, ite_eq_right (by omega)]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [ite_eq_right hk]
          refine Finset.sum_eq_zero fun s hs => ?_
          have hs' : s < t := Finset.mem_range.mp hs
          rw [coeff_monomial_apply, ite_eq_right (by omega)]
      let g_rem : K[X] := g_lo - C (g₁.coeff (e - t)) * X ^ (e - t)
      have hg_lo_split : g_lo = C (g₁.coeff (e - t)) * X ^ (e - t) + g_rem := by
        dsimp [g_rem]; ring
      have hg_rem_zero : ∀ k, e - t ≤ k → g_rem.coeff k = 0 := by
        intro k hk
        dsimp [g_rem, g_lo]
        rw [hg_hi_coeff, coeff_C_mul_X_pow]
        by_cases hke : k ≤ e
        · by_cases hkeq : k = e - t
          · subst hkeq; rw [ite_eq_right (by omega), ite_eq_left rfl]; ring
          · rw [ite_eq_left ⟨by omega, hke⟩, ite_eq_right hkeq]; ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega : e < k)]
          ring
      have hg_rem_comp : (g_rem.comp h₁).coeff ((e - t) * d) = 0 := by
        by_cases hrem0 : g_rem = 0
        · simp [hrem0]
        · have hlt : g_rem.natDegree < e - t := by
            by_contra hge
            push Not at hge
            exact leadingCoeff_ne_zero.mpr hrem0 (hg_rem_zero _ hge)
          apply coeff_eq_zero_of_natDegree_lt
          rw [natDegree_comp]
          exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
      have hdiff_eq : (f - g_hi₀.comp h₀).map ι = g_lo.comp h₁ := by
        rw [Polynomial.map_sub, Polynomial.map_comp, hg_hi₀, hh₀, heq₁, ← sub_comp]
      have hpow_coeff : (h₁ ^ (e - t)).coeff ((e - t) * d) = 1 := by
        have h := (hh₁_mon.pow (e - t)).coeff_natDegree
        rwa [hh₁_mon.natDegree_pow] at h
      have hcoeff := congrArg (fun p : K[X] => p.coeff ((e - t) * d)) hdiff_eq
      rw [coeff_map, hg_lo_split, add_comp, mul_comp, C_comp, pow_comp, X_comp,
        coeff_add, hg_rem_comp, add_zero, coeff_C_mul, hpow_coeff, mul_one] at hcoeff
      exact ⟨(f - g_hi₀.comp h₀).coeff ((e - t) * d), hcoeff⟩
  have hg₁_all_range : ∀ k, g₁.coeff k ∈ Set.range ι := by
    intro k
    by_cases hke : k ≤ e
    · have := hg₁_range (e - k) (by omega)
      rwa [show e - (e - k) = k by omega] at this
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : e < k)]
      exact ⟨0, map_zero ι⟩
  obtain ⟨g₀, hg₀⟩ := exists_map_eq_of_coeffs_in_range hg₁_all_range
  refine ⟨g₀, h₀, ?_, ?_, ?_⟩
  · have h1 := natDegree_map_eq_of_injective ι.injective (p := g₀)
    rw [hg₀] at h1
    omega
  · have h1 := natDegree_map_eq_of_injective ι.injective (p := h₀)
    rw [hh₀] at h1
    omega
  · apply Polynomial.map_injective ι ι.injective
    rw [Polynomial.map_comp, hg₀, hh₀, heq₁]

end Descent

section DicksonODE

private theorem aeval_trivSqZeroExt {R : Type*} [CommRing R] (a b : R) (p : R[X]) :
    aeval (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) p =
      TrivSqZeroExt.inl (p.eval a) + TrivSqZeroExt.inr (b * (derivative p).eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq, mul_add]
    ext <;> simp [add_assoc]
  | monomial n c =>
    have hpow : ∀ k : ℕ, (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) ^ k =
        TrivSqZeroExt.inl (a ^ k) + TrivSqZeroExt.inr ((k : R) * a ^ (k - 1) * b) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        ext
        · simp [pow_succ]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul]
          cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
            ring
    rw [aeval_monomial, eval_monomial, derivative_monomial, eval_monomial, hpow n]
    ext
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simp only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul]
      ring

private theorem dickson_one_one_ode_rat (p : ℕ) :
    (X ^ 2 - 4) * (derivative (dickson 1 (1 : ℚ) p)) ^ 2 =
      C ((p : ℚ) ^ 2) * ((dickson 1 (1 : ℚ) p) ^ 2 - 4) := by
  set D : ℚ[X] := dickson 1 (1 : ℚ) p
  set P : ℚ[X] := (X ^ 2 - 4) * (derivative D) ^ 2 - C ((p : ℚ) ^ 2) * (D ^ 2 - 4)
  suffices hP : P = 0 from sub_eq_zero.mp hP
  have hroot : ∀ q : ℚ, q ≠ 0 → P.IsRoot (q + q⁻¹) := by
    intro q hq
    let u : TrivSqZeroExt ℚ ℚ := TrivSqZeroExt.inl q + TrivSqZeroExt.inr q
    let v : TrivSqZeroExt ℚ ℚ := TrivSqZeroExt.inl q⁻¹ + TrivSqZeroExt.inr (-q⁻¹)
    have huv : u * v = 1 := by
      ext
      · simp [u, v, mul_inv_cancel₀ hq]
      · simp [u, v, mul_inv_cancel₀ hq]
    have hup : u ^ p = TrivSqZeroExt.inl (q ^ p) + TrivSqZeroExt.inr ((p : ℚ) * q ^ p) := by
      have h1 : ∀ k : ℕ, u ^ k =
          TrivSqZeroExt.inl (q ^ k) + TrivSqZeroExt.inr ((k : ℚ) * q ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih]
          ext
          · simp [u, pow_succ]
          · simp only [u, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul, pow_succ,
              Nat.cast_add, Nat.cast_one]
            ring
      exact h1 p
    have hvp : v ^ p =
        TrivSqZeroExt.inl (q⁻¹ ^ p) + TrivSqZeroExt.inr (-((p : ℚ) * q⁻¹ ^ p)) := by
      have h1 : ∀ k : ℕ, v ^ k =
          TrivSqZeroExt.inl (q⁻¹ ^ k) + TrivSqZeroExt.inr (-((k : ℚ) * q⁻¹ ^ k)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih]
          ext
          · simp [v, pow_succ]
          · simp only [v, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul, pow_succ,
              Nat.cast_add, Nat.cast_one]
            ring
      exact h1 p
    have hsum : u + v = TrivSqZeroExt.inl (q + q⁻¹) + TrivSqZeroExt.inr (q - q⁻¹) := by
      ext <;> simp [u, v, sub_eq_add_neg]
    have heval := dickson_one_one_eval_add_inv u v huv p
    have hD_map : dickson 1 (1 : TrivSqZeroExt ℚ ℚ) p =
        D.map (algebraMap ℚ (TrivSqZeroExt ℚ ℚ)) := by
      rw [map_dickson, map_one]
    rw [hD_map, eval_map, ← aeval_def, hsum, aeval_trivSqZeroExt, hup, hvp] at heval
    have hfst := congrArg TrivSqZeroExt.fst heval
    have hsnd := congrArg TrivSqZeroExt.snd heval
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at hfst hsnd
    rw [IsRoot.def]
    dsimp [P]
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    have hq1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    have hqp1 : q ^ p * q⁻¹ ^ p = 1 := by rw [← mul_pow, hq1, one_pow]
    have hsq1 : (q - q⁻¹) ^ 2 = (q + q⁻¹) ^ 2 - 4 := by
      linear_combination -4 * hq1
    have hsq2 : (q ^ p - q⁻¹ ^ p) ^ 2 = (q ^ p + q⁻¹ ^ p) ^ 2 - 4 := by
      linear_combination -4 * hqp1
    have hsq_snd : (q - q⁻¹) ^ 2 * (derivative D).eval (q + q⁻¹) ^ 2 =
        (p : ℚ) ^ 2 * (q ^ p - q⁻¹ ^ p) ^ 2 := by
      have hs : (q - q⁻¹) * (derivative D).eval (q + q⁻¹) =
          (p : ℚ) * (q ^ p - q⁻¹ ^ p) := by
        linear_combination hsnd
      linear_combination (hs) * ((q - q⁻¹) * (derivative D).eval (q + q⁻¹) +
        (p : ℚ) * (q ^ p - q⁻¹ ^ p))
    rw [hsq1, hsq2, ← hfst] at hsq_snd
    linear_combination hsq_snd
  have hinf : {x : ℚ | P.IsRoot x}.Infinite := by
    let φ : ℕ → ℚ := fun m => (m + 2 : ℚ) + (m + 2 : ℚ)⁻¹
    have hlt_imp : ∀ m₁ m₂ : ℕ, m₁ < m₂ → φ m₁ < φ m₂ := by
      intro m₁ m₂ hlt
      have hm1 : (2 : ℚ) ≤ (m₁ + 2 : ℚ) := by norm_cast; omega
      have hm2 : (m₁ + 2 : ℚ) + 1 ≤ (m₂ + 2 : ℚ) := by norm_cast; omega
      have hinv1 : (m₁ + 2 : ℚ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        linarith
      have hinv2 : (0 : ℚ) < (m₂ + 2 : ℚ)⁻¹ := by positivity
      dsimp [φ]
      linarith
    have hφ_inj : Function.Injective φ := by
      intro m₁ m₂ h
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact absurd h (hlt_imp m₁ m₂ hlt).ne
      · rfl
      · exact absurd h.symm (hlt_imp m₂ m₁ hgt).ne
    refine Set.infinite_of_injective_forall_mem hφ_inj fun m => ?_
    exact hroot (m + 2 : ℚ) (by positivity)
  by_contra hne
  exact hinf (P.roots.toFinset.finite_toSet.subset fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hx))

public theorem dickson_one_one_ode (R : Type*) [CommRing R] (p : ℕ) :
    (X ^ 2 - 4) * (derivative (dickson 1 (1 : R) p)) ^ 2 =
      C ((p : R) ^ 2) * ((dickson 1 (1 : R) p) ^ 2 - 4) := by
  have hCQ : (C ((p : ℤ) ^ 2)).map (Int.castRingHom ℚ) = C ((p : ℚ) ^ 2) := by
    rw [map_C, map_pow, map_natCast]
  have hCR : (C ((p : ℤ) ^ 2)).map (Int.castRingHom R) = C ((p : R) ^ 2) := by
    rw [map_C, map_pow, map_natCast]
  have hz : (X ^ 2 - 4) * (derivative (dickson 1 (1 : ℤ) p)) ^ 2 =
      C ((p : ℤ) ^ 2) * ((dickson 1 (1 : ℤ) p) ^ 2 - 4) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat, ← derivative_map, map_dickson, map_one, hCQ]
    exact dickson_one_one_ode_rat p
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hz
  simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_ofNat, ← derivative_map, map_dickson, map_one, hCR] using hmap

private theorem natCast_ne_zero_of_le {K : Type*} [Field K] {p k : ℕ}
    (hchar : ringChar K = 0 ∨ p < ringChar K) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    (k : K) ≠ 0 := by
  rcases hchar with h0 | hlt
  · have : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact Nat.cast_ne_zero.mpr (by omega)
  · intro hk0
    have hdvd : ringChar K ∣ k := (ringChar.spec K k).mp hk0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

private theorem eq_C_mul_dickson_of_ode {K : Type*} [Field K] {p : ℕ}
    (hp : 4 < p) (hchar : ringChar K = 0 ∨ p < ringChar K)
    {P : K[X]} (hPdeg : P.natDegree = p)
    (hode : (X ^ 2 - 4) * (derivative P) ^ 2 = C ((p : K) ^ 2) * (P ^ 2 - 4)) :
    P = dickson 1 (1 : K) p ∨ P = -dickson 1 (1 : K) p := by
  have hpK : (p : K) ≠ 0 := natCast_ne_zero_of_le hchar (by omega) (le_refl p)
  have h2K : (2 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_le (k := 2) hchar (by omega) (by omega)
  have h4K : (4 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_le (k := 4) hchar (by omega) (by omega)
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hPdeg; omega
  set δ : K := P.leadingCoeff
  have hδ0 : δ ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  set P₁ : K[X] := C δ⁻¹ * P
  have hP₁_deg : P₁.natDegree = p := by
    rw [natDegree_C_mul (inv_ne_zero hδ0), hPdeg]
  have hP₁_mon : P₁.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hδ0]
  have hP₁_ode : (X ^ 2 - 4) * (derivative P₁) ^ 2 =
      C ((p : K) ^ 2) * (P₁ ^ 2 - C (4 * δ⁻¹ ^ 2)) := by
    have hd : derivative P₁ = C δ⁻¹ * derivative P := by simp [P₁]
    rw [hd, mul_pow, ← mul_assoc, mul_comm (X ^ 2 - 4), mul_assoc, hode]
    simp only [P₁, mul_pow, C_pow, C_mul, C_ofNat]
    ring
  set D : K[X] := dickson 1 (1 : K) p
  obtain ⟨hD_mon, hD_deg⟩ := monic_and_natDegree_dickson_one (1 : K) (n := p) (by omega)
  have hD_ode : (X ^ 2 - 4) * (derivative D) ^ 2 = C ((p : K) ^ 2) * (D ^ 2 - 4) :=
    dickson_one_one_ode K p
  set R : K[X] := P₁ - D
  have hR0 : R = 0 := by
    by_contra hRne
    set m := R.natDegree
    have hm_lt : m < p := by
      have hle : m ≤ p := by
        simpa [m, R] using natDegree_sub_le_of_le hP₁_deg.le hD_deg.le
      refine lt_of_le_of_ne hle fun hmp => ?_
      have hcoeff : R.coeff p = 0 := by
        dsimp [R]
        rw [← hP₁_deg, hP₁_mon.coeff_natDegree, hP₁_deg, ← hD_deg,
          hD_mon.coeff_natDegree, sub_self]
      have hlc0 : R.leadingCoeff = 0 := by
        rw [leadingCoeff, show R.natDegree = p from hmp, hcoeff]
      exact leadingCoeff_ne_zero.mpr hRne hlc0
    have hdiff : (X ^ 2 - 4) * derivative R * (derivative P₁ + derivative D) =
        C ((p : K) ^ 2) * R * (P₁ + D) + C ((p : K) ^ 2 * (4 - 4 * δ⁻¹ ^ 2)) := by
      have hdR : derivative R = derivative P₁ - derivative D := by simp [R]
      rw [hdR]
      have hsub := congrArg₂ (· - ·) hP₁_ode hD_ode
      simp only [map_sub, map_mul, C_ofNat] at hsub ⊢
      linear_combination hsub
    -- Leading term of `P₁ + D = 2 * D + R`: degree `p`, leading coeff `2`.
    have hPD_sum : P₁ + D = C 2 * D + R := by
      dsimp [R]; rw [C_ofNat]; ring
    have h2D_deg : (C (2 : K) * D).natDegree = p := by
      rw [natDegree_C_mul h2K, hD_deg]
    have hPD_deg : (P₁ + D).natDegree = p := by
      rw [hPD_sum, natDegree_add_eq_left_of_natDegree_lt (h2D_deg.symm ▸ hm_lt), h2D_deg]
    have hPD_lc : (P₁ + D).leadingCoeff = 2 := by
      rw [hPD_sum, add_comm,
        leadingCoeff_add_of_degree_lt (degree_lt_degree (h2D_deg.symm ▸ hm_lt)),
        leadingCoeff_mul, leadingCoeff_C, hD_mon.leadingCoeff, mul_one]
    have hPD_ne : P₁ + D ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hPD_deg; omega
    -- Leading term of `C (p^2) * R * (P₁ + D)`: degree `m + p`, leading coeff `p^2 * lc(R) * 2`.
    have hmain_deg : (C ((p : K) ^ 2) * R * (P₁ + D)).natDegree = m + p := by
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero 2 hpK)) hRne) hPD_ne,
        natDegree_C_mul (pow_ne_zero 2 hpK), hPD_deg]
    have hmain_lc : (C ((p : K) ^ 2) * R * (P₁ + D)).leadingCoeff =
        (p : K) ^ 2 * R.leadingCoeff * 2 := by
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hPD_lc]
    have hconst_lt : (C ((p : K) ^ 2 * (4 - 4 * δ⁻¹ ^ 2))).natDegree <
        (C ((p : K) ^ 2) * R * (P₁ + D)).natDegree := by
      rw [natDegree_C, hmain_deg]; omega
    have hrhs_deg :
        (C ((p : K) ^ 2) * R * (P₁ + D) + C ((p : K) ^ 2 * (4 - 4 * δ⁻¹ ^ 2))).natDegree =
        m + p := by
      rw [natDegree_add_eq_left_of_natDegree_lt hconst_lt, hmain_deg]
    have hrhs_lc :
        (C ((p : K) ^ 2) * R * (P₁ + D) + C ((p : K) ^ 2 * (4 - 4 * δ⁻¹ ^ 2))).leadingCoeff =
        (p : K) ^ 2 * R.leadingCoeff * 2 := by
      rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hconst_lt), hmain_lc]
    have hrhs_ne :
        C ((p : K) ^ 2) * R * (P₁ + D) + C ((p : K) ^ 2 * (4 - 4 * δ⁻¹ ^ 2)) ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hrhs_deg
      omega
    -- Split on `m = 0` vs `1 ≤ m < p`.
    by_cases hm0 : m = 0
    · have hdR0 : derivative R = 0 := by
        rw [eq_C_of_natDegree_eq_zero hm0, derivative_C]
      rw [hdR0, mul_zero, zero_mul] at hdiff
      exact hrhs_ne hdiff.symm
    · have hm1 : 1 ≤ m := by omega
      have hmK : (m : K) ≠ 0 := natCast_ne_zero_of_le hchar hm1 hm_lt.le
      have hcast_m : ((m - 1 : ℕ) : K) + 1 = (m : K) := by
        rw [show ((m - 1 : ℕ) : K) + 1 = ((m - 1 + 1 : ℕ) : K) by push_cast; rfl,
          Nat.sub_add_cancel hm1]
      have hdR_lc : (derivative R).leadingCoeff = (m : K) * R.leadingCoeff := by
        have hlc_ne : (m : K) * R.leadingCoeff ≠ 0 :=
          mul_ne_zero hmK (leadingCoeff_ne_zero.mpr hRne)
        have hdeg_dR : (derivative R).natDegree = m - 1 := by
          apply le_antisymm
          · exact natDegree_derivative_le R
          · refine le_natDegree_of_ne_zero ?_
            rw [coeff_derivative, show m - 1 + 1 = m by omega, hcast_m, mul_comm]
            exact hlc_ne
        rw [leadingCoeff, hdeg_dR, coeff_derivative, show m - 1 + 1 = m by omega, hcast_m,
          mul_comm]
        rfl
      have hcast_p : ((p - 1 : ℕ) : K) + 1 = (p : K) := by
        rw [show ((p - 1 : ℕ) : K) + 1 = ((p - 1 + 1 : ℕ) : K) by push_cast; rfl,
          Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have hderiv_mon_top : ∀ Q : K[X], Q.Monic → Q.natDegree = p →
          (derivative Q).natDegree = p - 1 ∧ (derivative Q).leadingCoeff = (p : K) := by
        intro Q hQm hQd
        have hQp : Q.coeff p = 1 := by
          have h := hQm.coeff_natDegree
          rwa [hQd] at h
        have hdeg : (derivative Q).natDegree = p - 1 := by
          apply le_antisymm
          · exact (natDegree_derivative_le Q).trans (by omega)
          · refine le_natDegree_of_ne_zero ?_
            rw [coeff_derivative, show p - 1 + 1 = p by omega, hcast_p, hQp, one_mul]
            exact hpK
        refine ⟨hdeg, ?_⟩
        rw [leadingCoeff, hdeg, coeff_derivative, show p - 1 + 1 = p by omega, hcast_p, hQp,
          one_mul]
      obtain ⟨hdP₁_deg, hdP₁_lc⟩ := hderiv_mon_top P₁ hP₁_mon hP₁_deg
      obtain ⟨hdD_deg, hdD_lc⟩ := hderiv_mon_top D hD_mon hD_deg
      have hsum_d_deg : (derivative P₁ + derivative D).natDegree = p - 1 := by
        apply le_antisymm
        · exact natDegree_add_le_of_degree_le (by rw [hdP₁_deg]) (by rw [hdD_deg])
        · refine le_natDegree_of_ne_zero ?_
          rw [coeff_add, ← hdP₁_deg, ← leadingCoeff, hdP₁_lc, hdP₁_deg, ← hdD_deg,
            ← leadingCoeff, hdD_lc]
          have : (p : K) + (p : K) = 2 * (p : K) := by ring
          rw [this]
          exact mul_ne_zero h2K hpK
      have hsum_d_lc : (derivative P₁ + derivative D).leadingCoeff = 2 * (p : K) := by
        rw [leadingCoeff, hsum_d_deg, coeff_add, ← hdP₁_deg, ← leadingCoeff, hdP₁_lc,
          hdP₁_deg, ← hdD_deg, ← leadingCoeff, hdD_lc]
        ring
      have hX2_lc : (X ^ 2 - 4 : K[X]).leadingCoeff = 1 := by
        have hlt : (4 : K[X]).degree < (X ^ 2 : K[X]).degree := by
          calc
            (4 : K[X]).degree = (C (4 : K)).degree := rfl
            _ ≤ 0 := degree_C_le
            _ < 2 := by decide
            _ = (X ^ 2 : K[X]).degree := by simp
        exact ((monic_X_pow 2).sub_of_left hlt).leadingCoeff
      have hlc_eq := congrArg leadingCoeff hdiff
      rw [leadingCoeff_mul, leadingCoeff_mul, hX2_lc, one_mul, hdR_lc, hsum_d_lc, hrhs_lc]
        at hlc_eq
      have hpm : (m : K) = (p : K) := by
        have hfac : (2 * (p : K) * R.leadingCoeff) * (m : K) =
            (2 * (p : K) * R.leadingCoeff) * (p : K) := by
          linear_combination hlc_eq
        exact mul_left_cancel₀
          (mul_ne_zero (mul_ne_zero h2K hpK) (leadingCoeff_ne_zero.mpr hRne)) hfac
      have hsub0 : ((p - m : ℕ) : K) = 0 := by
        rw [Nat.cast_sub hm_lt.le, hpm, sub_self]
      exact natCast_ne_zero_of_le hchar (by omega : 1 ≤ p - m) (by omega) hsub0
  have hP₁D : P₁ = D := sub_eq_zero.mp hR0
  rw [hP₁D] at hP₁_ode
  have hconst : C ((p : K) ^ 2 * (4 - 4 * δ⁻¹ ^ 2)) = 0 := by
    have hsub := congrArg₂ (· - ·) hP₁_ode hD_ode
    simp only [sub_self] at hsub
    have : C ((p : K) ^ 2 * (4 - 4 * δ⁻¹ ^ 2)) =
        C ((p : K) ^ 2) * (D ^ 2 - C (4 * δ⁻¹ ^ 2)) - C ((p : K) ^ 2) * (D ^ 2 - 4) := by
      simp only [C_mul, C_sub, C_ofNat]
      ring
    rw [this, ← hsub]
  have hδsq : δ ^ 2 = 1 := by
    have h0 := C_eq_zero.mp hconst
    have h1 : 4 - 4 * δ⁻¹ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hpK)
    have h2 : δ⁻¹ ^ 2 = 1 := by
      have : 4 * (1 - δ⁻¹ ^ 2) = 0 := by linear_combination h1
      have h3 := (mul_eq_zero.mp this).resolve_left h4K
      linear_combination -h3
    have h3 : (δ ^ 2) * (δ⁻¹ ^ 2) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hδ0, one_pow]
    rw [h2, mul_one] at h3
    exact h3
  have hP_eq : P = C δ * D := by
    rw [← hP₁D]
    dsimp [P₁]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hδ0, C_1, one_mul]
  rcases sq_eq_one_iff.mp hδsq with hδ1 | hδm1
  · left; simpa [hδ1] using hP_eq
  · right; simpa [hδm1] using hP_eq

end DicksonODE

section RamificationForms

/-- **Case A (single finite totally ramified point)**: if `f - C c = C α * (X - C r) ^ n`, then
`f` is an affine first-kind Dickson polynomial with parameter `a = 0`. -/
public theorem dickson_of_pow_form {K : Type*} [Field K] {f : K[X]} {c α r : K}
    (hn : 1 ≤ f.natDegree) (hα : α ≠ 0)
    (heq : f - C c = C α * (X - C r) ^ f.natDegree) :
    ∃ α' a' b' c' : K, α' ≠ 0 ∧
      f = C α' * (dickson 1 a' f.natDegree).comp (X + C b') + C c' := by
  refine ⟨α, 0, -r, c, hα, ?_⟩
  rw [dickson_one_zero_param hn, pow_comp, X_comp]
  have h1 : X + C (-r) = X - C r := by rw [map_neg, sub_eq_add_neg]
  rw [h1]
  exact eq_add_of_sub_eq heq

/-- **Case B (two finite dihedral branch points)**: if `f` of odd prime degree `p > 4`
(with `char K = 0 ∨ p < char K`) satisfies the polynomial Pell equations
`f - C c₁ = C α * (X - C r₁) * u ^ 2` and `f - C c₂ = C α * (X - C r₂) * v ^ 2` with
`c₁ ≠ c₂`, then `f` is an affine first-kind Dickson polynomial. -/
public theorem dickson_of_pell_form {K : Type*} [Field K] {f : K[X]}
    (hdeg : 4 < f.natDegree) (hchar : ringChar K = 0 ∨ f.natDegree < ringChar K)
    {c₁ c₂ α r₁ r₂ : K} {u v : K[X]} (hα : α ≠ 0) (hc : c₁ ≠ c₂)
    (hf1 : f - C c₁ = C α * (X - C r₁) * u ^ 2)
    (hf2 : f - C c₂ = C α * (X - C r₂) * v ^ 2) :
    ∃ α' a' b' c' : K, α' ≠ 0 ∧
      f = C α' * (dickson 1 a' f.natDegree).comp (X + C b') + C c' := by
  set p := f.natDegree
  have hpK : (p : K) ≠ 0 := natCast_ne_zero_of_le hchar (by omega) (le_refl p)
  have h2K : (2 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_le (k := 2) hchar (by omega) (by omega)
  have h4K : (4 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_le (k := 4) hchar (by omega) (by omega)
  have hr : r₁ ≠ r₂ := by
    intro h
    subst h
    have e1 := congrArg (eval r₁) hf1
    have e2 := congrArg (eval r₁) hf2
    simp only [eval_sub, eval_C, eval_mul, eval_X, sub_self, mul_zero, zero_mul] at e1 e2
    exact hc (by linear_combination e2 - e1)
  -- Normalize `c₁ ↦ 2`, `c₂ ↦ -2`, `r₁ ↦ 2`, `r₂ ↦ -2`.
  set γ : K := (c₁ - c₂) / 4
  set c₀ : K := (c₁ + c₂) / 2
  set lam : K := (r₁ - r₂) / 4
  set r₀ : K := (r₁ + r₂) / 2
  have hγ : γ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hc) h4K
  have hlam : lam ≠ 0 := div_ne_zero (sub_ne_zero.mpr hr) h4K
  have hc₁_eq : c₁ = c₀ + 2 * γ := by dsimp [c₀, γ]; field_simp [h2K, h4K]; ring
  have hc₂_eq : c₂ = c₀ - 2 * γ := by dsimp [c₀, γ]; field_simp [h2K, h4K]; ring
  have hr₁_eq : r₁ = r₀ + 2 * lam := by dsimp [r₀, lam]; field_simp [h2K, h4K]; ring
  have hr₂_eq : r₂ = r₀ - 2 * lam := by dsimp [r₀, lam]; field_simp [h2K, h4K]; ring
  set g : K[X] := C γ⁻¹ * (f - C c₀)
  set L : K[X] := C lam * X + C r₀
  set P : K[X] := g.comp L
  set U : K[X] := u.comp L
  set V : K[X] := v.comp L
  set β : K := γ⁻¹ * α * lam
  have hβ : β ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hγ) hα) hlam
  have hP_deg : P.natDegree = p := by
    dsimp [P, g, L]
    rw [natDegree_comp, natDegree_C_mul (inv_ne_zero hγ), natDegree_sub_C, natDegree_add_C,
      natDegree_C_mul hlam, natDegree_X, mul_one]
  have hPsub2 : P - 2 = C β * (X - 2) * U ^ 2 := by
    have hg1 : g - 2 = C (γ⁻¹ * α) * (X - C r₁) * u ^ 2 := by
      have h1 : g - 2 = C γ⁻¹ * (f - C c₁) := by
        dsimp [g]
        have hγ1 : C γ⁻¹ * C γ = 1 := by rw [← C_mul, inv_mul_cancel₀ hγ, C_1]
        rw [hc₁_eq, map_add, map_mul, C_ofNat]
        linear_combination 2 * hγ1
      rw [h1, hf1, C_mul]
      ring
    have hL1 : (X - C r₁).comp L = C lam * (X - 2) := by
      dsimp [L]
      rw [sub_comp, X_comp, C_comp, hr₁_eq, map_add, map_mul, C_ofNat]
      ring
    have hcomp := congrArg (fun q : K[X] => q.comp L) hg1
    rw [sub_comp, ofNat_comp] at hcomp
    conv_rhs at hcomp => rw [mul_comp, mul_comp, C_comp, pow_comp, hL1]
    calc
      P - 2 = C (γ⁻¹ * α) * (C lam * (X - 2)) * U ^ 2 := hcomp
      _ = C β * (X - 2) * U ^ 2 := by simp only [β, C_mul]; ring
  have hPadd2 : P + 2 = C β * (X + 2) * V ^ 2 := by
    have hg2 : g + 2 = C (γ⁻¹ * α) * (X - C r₂) * v ^ 2 := by
      have h1 : g + 2 = C γ⁻¹ * (f - C c₂) := by
        dsimp [g]
        have hγ1 : C γ⁻¹ * C γ = 1 := by rw [← C_mul, inv_mul_cancel₀ hγ, C_1]
        rw [hc₂_eq, map_sub, map_mul, C_ofNat]
        linear_combination -2 * hγ1
      rw [h1, hf2, C_mul]
      ring
    have hL2 : (X - C r₂).comp L = C lam * (X + 2) := by
      dsimp [L]
      rw [sub_comp, X_comp, C_comp, hr₂_eq, map_sub, map_mul, C_ofNat]
      ring
    have hcomp := congrArg (fun q : K[X] => q.comp L) hg2
    rw [add_comp, ofNat_comp] at hcomp
    conv_rhs at hcomp => rw [mul_comp, mul_comp, C_comp, pow_comp, hL2]
    calc
      P + 2 = C (γ⁻¹ * α) * (C lam * (X + 2)) * V ^ 2 := hcomp
      _ = C β * (X + 2) * V ^ 2 := by simp only [β, C_mul]; ring
  -- Deduce `U * V ∣ derivative P` and `deg (U * V) = p - 1 = deg (derivative P)`.
  have hU_dvd : U ∣ derivative P := by
    have hd := congrArg derivative hPsub2
    simp only [derivative_sub, derivative_ofNat, sub_zero, derivative_mul, derivative_C, zero_mul,
      zero_add, derivative_X, derivative_pow, Nat.cast_ofNat, C_ofNat] at hd
    rw [hd]
    refine ⟨C β * U + C β * (X - 2) * (2 * derivative U), ?_⟩
    ring
  have hV_dvd : V ∣ derivative P := by
    have hd := congrArg derivative hPadd2
    simp only [derivative_add, derivative_ofNat, add_zero, derivative_mul, derivative_C, zero_mul,
      zero_add, derivative_X, derivative_pow, Nat.cast_ofNat, C_ofNat] at hd
    rw [hd]
    refine ⟨C β * V + C β * (X + 2) * (2 * derivative V), ?_⟩
    ring
  have hcop : IsCoprime U V := by
    refine ⟨-(C (4⁻¹ * β) * (X - 2) * U), C (4⁻¹ * β) * (X + 2) * V, ?_⟩
    have h4 : (P + 2) - (P - 2) = 4 := by ring
    rw [hPadd2, hPsub2] at h4
    have hmul := congrArg (C (4 : K)⁻¹ * ·) h4
    have h4inv : C (4 : K)⁻¹ * (4 : K[X]) = 1 := by
      rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ h4K, C_1]
    rw [h4inv] at hmul
    rw [← hmul, C_mul]
    ring
  have hUV_dvd : U * V ∣ derivative P := hcop.mul_dvd hU_dvd hV_dvd
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; omega
  have hPsub2_ne : P - 2 ≠ 0 := by
    intro h0
    have hP2 : P = 2 := sub_eq_zero.mp h0
    have : P.natDegree = 0 := by rw [hP2]; exact natDegree_ofNat 2
    omega
  have hPadd2_ne : P + 2 ≠ 0 := by
    intro h0
    have hP2 : P = -2 := eq_neg_of_add_eq_zero_left h0
    have : P.natDegree = 0 := by rw [hP2, natDegree_neg]; exact natDegree_ofNat 2
    omega
  have hU0 : U ≠ 0 := fun h0 => hPsub2_ne (by rw [hPsub2, h0, zero_pow two_ne_zero, mul_zero])
  have hV0 : V ≠ 0 := fun h0 => hPadd2_ne (by rw [hPadd2, h0, zero_pow two_ne_zero, mul_zero])
  have hU_deg : 2 * U.natDegree + 1 = p := by
    have hd := congrArg natDegree hPsub2
    have h1 : (P - 2).natDegree = p := by
      have hC2 : (2 : K[X]) = C 2 := rfl
      rw [hC2, natDegree_sub_C, hP_deg]
    have hX2 : (X - 2 : K[X]) ≠ 0 := by
      intro h0
      have := congrArg (eval 0) h0
      simp [h2K] at this
    have hX2_deg : (X - 2 : K[X]).natDegree = 1 := by
      have hC2 : (2 : K[X]) = C 2 := rfl
      rw [hC2, natDegree_sub_C, natDegree_X]
    rw [h1, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hβ) hX2) (pow_ne_zero 2 hU0),
      natDegree_C_mul hβ, hX2_deg, natDegree_pow] at hd
    omega
  have hV_deg : 2 * V.natDegree + 1 = p := by
    have hd := congrArg natDegree hPadd2
    have h1 : (P + 2).natDegree = p := by
      have hC2 : (2 : K[X]) = C 2 := rfl
      rw [hC2, natDegree_add_C, hP_deg]
    have hX2 : (X + 2 : K[X]) ≠ 0 := by
      intro h0
      have := congrArg (eval 0) h0
      simp [h2K] at this
    have hX2_deg : (X + 2 : K[X]).natDegree = 1 := by
      have hC2 : (2 : K[X]) = C 2 := rfl
      rw [hC2, natDegree_add_C, natDegree_X]
    rw [h1, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hβ) hX2) (pow_ne_zero 2 hV0),
      natDegree_C_mul hβ, hX2_deg, natDegree_pow] at hd
    omega
  have hUV_deg : (U * V).natDegree = p - 1 := by
    rw [natDegree_mul hU0 hV0]
    omega
  have hcast_p : ((p - 1 : ℕ) : K) + 1 = (p : K) := by
    rw [show ((p - 1 : ℕ) : K) + 1 = ((p - 1 + 1 : ℕ) : K) by push_cast; rfl,
      Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hdP_deg : (derivative P).natDegree = p - 1 := by
    apply le_antisymm
    · exact (natDegree_derivative_le P).trans (by omega)
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_derivative, show p - 1 + 1 = p by omega, hcast_p, ← hP_deg, ← leadingCoeff]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP0) (by rw [hP_deg]; exact hpK)
  have hdP_ne : derivative P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdP_deg; omega
  obtain ⟨q, hq⟩ := hUV_dvd
  have hq0 : q ≠ 0 := fun h0 => hdP_ne (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg natDegree hq
    rw [hdP_deg, natDegree_mul (mul_ne_zero hU0 hV0) hq0, hUV_deg] at h1
    omega
  set κ : K := q.coeff 0
  have hqC : q = C κ := eq_C_of_natDegree_eq_zero hq_deg
  have hdP_eq : derivative P = C κ * (U * V) := by rw [hq, hqC, mul_comm]
  have hPsq : P ^ 2 - 4 = C (β ^ 2) * (X ^ 2 - 4) * (U * V) ^ 2 := by
    have hmul : (P - 2) * (P + 2) = P ^ 2 - 4 := by ring
    rw [← hmul, hPsub2, hPadd2, C_pow]
    ring
  have hκβ : κ ^ 2 = (p : K) ^ 2 * β ^ 2 := by
    have hode_raw : C (β ^ 2) * ((X ^ 2 - 4) * (derivative P) ^ 2) =
        C (κ ^ 2) * (P ^ 2 - 4) := by
      rw [hdP_eq, hPsq]
      simp only [mul_pow, C_pow]
      ring
    have hlc := congrArg leadingCoeff hode_raw
    have hdP_lc : (derivative P).leadingCoeff = (p : K) * P.leadingCoeff := by
      rw [leadingCoeff, hdP_deg, coeff_derivative, show p - 1 + 1 = p by omega, hcast_p,
        ← hP_deg, ← leadingCoeff, mul_comm]
    have hX2_lc : (X ^ 2 - 4 : K[X]).leadingCoeff = 1 := by
      have hlt : (4 : K[X]).degree < (X ^ 2 : K[X]).degree := by
        calc
          (4 : K[X]).degree = (C (4 : K)).degree := rfl
          _ ≤ 0 := degree_C_le
          _ < 2 := by decide
          _ = (X ^ 2 : K[X]).degree := by simp
      exact ((monic_X_pow 2).sub_of_left hlt).leadingCoeff
    have hPsq_lc : (P ^ 2 - 4 : K[X]).leadingCoeff = P.leadingCoeff ^ 2 := by
      have hlt : (4 : K[X]).degree < (P ^ 2 : K[X]).degree := by
        have hP20 : P ^ 2 ≠ 0 := pow_ne_zero 2 hP0
        rw [degree_eq_natDegree hP20, natDegree_pow, hP_deg]
        calc
          (4 : K[X]).degree = (C (4 : K)).degree := rfl
          _ ≤ 0 := degree_C_le
          _ < (2 * p : WithBot ℕ) := by exact_mod_cast (by omega : 0 < 2 * p)
      rw [leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_pow]
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, hX2_lc, one_mul, leadingCoeff_pow,
      hdP_lc, leadingCoeff_mul, leadingCoeff_C, hPsq_lc] at hlc
    have hPlc0 : P.leadingCoeff ^ 2 ≠ 0 := pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hP0)
    have hfac : P.leadingCoeff ^ 2 * (κ ^ 2) = P.leadingCoeff ^ 2 * ((p : K) ^ 2 * β ^ 2) := by
      linear_combination -hlc
    exact mul_left_cancel₀ hPlc0 hfac
  have hP_ode : (X ^ 2 - 4) * (derivative P) ^ 2 = C ((p : K) ^ 2) * (P ^ 2 - 4) := by
    have hode_raw : C (β ^ 2) * ((X ^ 2 - 4) * (derivative P) ^ 2) =
        C (β ^ 2) * (C ((p : K) ^ 2) * (P ^ 2 - 4)) := by
      rw [hdP_eq, hPsq]
      simp only [mul_pow, ← C_pow]
      rw [show κ ^ 2 = (p : K) ^ 2 * β ^ 2 from hκβ]
      simp only [C_mul]
      ring
    exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 hβ)) hode_raw
  -- Apply ODE uniqueness to conclude `P = ±D_{p, 1}`, then undo the affine change of variables!
  have hP_dickson := eq_C_mul_dickson_of_ode hdeg hchar hP_deg hP_ode
  have hinvL : L.comp (C lam⁻¹ * (X + C (-r₀))) = X := by
    dsimp [L]
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hlam, C_1, one_mul, map_neg, neg_add_cancel_right]
  have hscale : (dickson 1 (1 : K) p).comp (C lam⁻¹ * X) =
      C (lam⁻¹ ^ p) * dickson 1 (lam ^ 2) p := by
    have hs := dickson_one_scaling lam p
    have hcomp := congrArg (fun q : K[X] => q.comp (C lam⁻¹ * X)) hs
    have hLcancel : (C lam * X).comp (C lam⁻¹ * X) = X := by
      rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlam, C_1, one_mul]
    rw [comp_assoc, hLcancel, comp_X, mul_comp, C_comp] at hcomp
    have hmul := congrArg (C (lam⁻¹ ^ p) * ·) hcomp.symm
    rw [← mul_assoc, ← C_mul, ← mul_pow, inv_mul_cancel₀ hlam, one_pow, C_1, one_mul]
      at hmul
    exact hmul
  have hD_comp : (dickson 1 (1 : K) p).comp (C lam⁻¹ * (X + C (-r₀))) =
      C (lam⁻¹ ^ p) * (dickson 1 (lam ^ 2) p).comp (X + C (-r₀)) := by
    have hsplit : C lam⁻¹ * (X + C (-r₀)) = (C lam⁻¹ * X).comp (X + C (-r₀)) := by
      rw [mul_comp, C_comp, X_comp]
    rw [hsplit, ← comp_assoc, hscale, mul_comp, C_comp]
  have hf_of_P : f = C γ * P.comp (C lam⁻¹ * (X + C (-r₀))) + C c₀ := by
    have h1 : P.comp (C lam⁻¹ * (X + C (-r₀))) = g := by
      dsimp [P]
      rw [comp_assoc, hinvL, comp_X]
    rw [h1]
    dsimp [g]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hγ, C_1, one_mul, sub_add_cancel]
  rcases hP_dickson with hP_pos | hP_neg
  · refine ⟨γ * lam⁻¹ ^ p, lam ^ 2, -r₀, c₀,
      mul_ne_zero hγ (pow_ne_zero p (inv_ne_zero hlam)), ?_⟩
    rw [hf_of_P, hP_pos, hD_comp, ← mul_assoc, ← C_mul]
  · refine ⟨-(γ * lam⁻¹ ^ p), lam ^ 2, -r₀, c₀,
      neg_ne_zero.mpr (mul_ne_zero hγ (pow_ne_zero p (inv_ne_zero hlam))), ?_⟩
    rw [hf_of_P, hP_neg, neg_comp, hD_comp]
    simp only [map_neg, C_mul]
    ring

end RamificationForms

end Polynomial
