/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantQuotient

import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# Cardinality and Invertibility Probability of Finite-Field Circulant Matrices

Over a finite field $K$ of cardinality $q$, combining the unit-group isomorphism
$(K[X]/(X^n - 1))^\times \simeq \{a \mid \mathrm{IsUnit}(\mathrm{circ}(a))\}$
with the local unit counts of `PaperLib.LinearAlgebra.Matrix.CirculantQuotient` yields
the exact cardinality and invertibility probability of $n \times n$ circulant matrices over $K$,
sharp general bounds $(1 - q^{-1})^n \le P(n, K) \le 1 - q^{-1}$, and the exact prime-power
formula $P(p^k, K) = 1 - q^{-1}$ when $p = \mathrm{char}(K)$.

## Main declarations

* `Matrix.card_isUnit_circulant_eq_prod`, `Matrix.prob_isUnit_circulant_eq_prod`: exact
  cardinality and probability of invertible $n \times n$ circulant matrices over $K$.
* `Matrix.prob_isUnit_circulant_ge`, `Matrix.prob_isUnit_circulant_le`: sharp lower bound
  $(1 - q^{-1})^n$ and upper bound $1 - q^{-1}$.
* `Matrix.card_isUnit_circulant_of_prime_pow`, `Matrix.prob_isUnit_circulant_of_prime_pow`:
  prime-power specialization $q^n - q^{n-1}$ and $1 - q^{-1}$ when $n = p^k$
  ($p = \mathrm{char}(K)$).
-/

public section

open scoped Polynomial

namespace Matrix

section EnumerationAndProbability

private theorem natDegree_X_pow_sub_one_field (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    (Polynomial.X ^ n - 1 : K[X]).natDegree = n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hn]

private theorem monic_X_pow_sub_one_field (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    (Polynomial.X ^ n - 1 : K[X]).Monic :=
  Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)

/-- For a finite field `K` and a prime-power factorization `X ^ n - 1 = ∏ i ∈ s, f i ^ e i`
into pairwise coprime monic irreducible polynomials with `e i ≥ 1`, the number of invertible
`n × n` circulant matrices over `K` equals
`∏ i ∈ s, ((Fintype.card K) ^ ((f i).natDegree * e i) -`
`(Fintype.card K) ^ ((f i).natDegree * (e i - 1)))`. -/
theorem card_isUnit_circulant_eq_prod {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (e : ι → ℕ)
    (h_irred : ∀ i ∈ s, Irreducible (f i))
    (h_monic : ∀ i ∈ s, (f i).Monic)
    (h_pos : ∀ i ∈ s, 1 ≤ e i)
    (h_pairwise : Pairwise fun i j ↦ i ∈ s → j ∈ s → IsRelPrime (f i) (f j))
    (h_prod : Polynomial.X ^ n - 1 = ∏ i ∈ s, f i ^ e i) :
    Nat.card {a : Fin n → K // IsUnit (Matrix.circulant a)} =
      ∏ i ∈ s,
        ((Fintype.card K) ^ ((f i).natDegree * e i) -
          (Fintype.card K) ^ ((f i).natDegree * (e i - 1))) := by
  let equivUnits :
      (K[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set K[X]))ˣ ≃
        {a : Fin n → K // IsUnit (Matrix.circulant a)} :=
    { toFun := fun u ↦ ⟨circulantModEquiv K n u.1,
        (isUnit_circulantModEquiv_iff n u.1).mpr u.isUnit⟩
      invFun := fun a ↦
        ((isUnit_circulantModEquiv_iff n ((circulantModEquiv K n).symm a.1)).mp
          (by
            rw [(circulantModEquiv K n).apply_symm_apply]
            exact a.2)).unit
      left_inv := fun u ↦ Units.ext ((circulantModEquiv K n).symm_apply_apply u.1)
      right_inv := fun a ↦ Subtype.ext ((circulantModEquiv K n).apply_symm_apply a.1) }
  rw [← Nat.card_congr equivUnits]
  exact Polynomial.card_units_quotient_X_pow_sub_one
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) s f e h_irred h_monic h_pos h_pairwise h_prod

private theorem sum_natDegree_mul_eq_of_prod {K : Type*} [Field K]
    {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (e : ι → ℕ)
    (h_monic : ∀ i ∈ s, (f i).Monic)
    (h_prod : Polynomial.X ^ n - 1 = ∏ i ∈ s, f i ^ e i) :
    ∑ i ∈ s, (f i).natDegree * e i = n := by
  have hdeg := congrArg Polynomial.natDegree h_prod
  rw [natDegree_X_pow_sub_one_field K n,
    Polynomial.natDegree_prod _ _
      (fun i hi ↦ (Polynomial.Monic.pow (h_monic i hi) (e i)).ne_zero)] at hdeg
  rw [hdeg]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.Monic.natDegree_pow (h_monic i hi) (e i), mul_comm]

/-- For a finite field `K` of cardinality `q = Fintype.card K` and a prime-power factorization
`X ^ n - 1 = ∏ i ∈ s, f i ^ e i` into pairwise coprime monic irreducibles with `e i ≥ 1`, the
proportion of invertible `n × n` circulant matrices over `K` is
`∏ i ∈ s, (1 - 1 / (Fintype.card K : ℚ) ^ (f i).natDegree)`. -/
theorem prob_isUnit_circulant_eq_prod {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (e : ι → ℕ)
    (h_irred : ∀ i ∈ s, Irreducible (f i))
    (h_monic : ∀ i ∈ s, (f i).Monic)
    (h_pos : ∀ i ∈ s, 1 ≤ e i)
    (h_pairwise : Pairwise fun i j ↦ i ∈ s → j ∈ s → IsRelPrime (f i) (f j))
    (h_prod : Polynomial.X ^ n - 1 = ∏ i ∈ s, f i ^ e i) :
    (Nat.card {a : Fin n → K // IsUnit (Matrix.circulant a)} : ℚ) /
        (Fintype.card K : ℚ) ^ n =
      ∏ i ∈ s, (1 - 1 / (Fintype.card K : ℚ) ^ (f i).natDegree) := by
  rw [card_isUnit_circulant_eq_prod s f e h_irred h_monic h_pos h_pairwise h_prod]
  have hsum : ∑ i ∈ s, (f i).natDegree * e i = n :=
    sum_natDegree_mul_eq_of_prod s f e h_monic h_prod
  have hdenom : (Fintype.card K : ℚ) ^ n =
      ∏ i ∈ s, (Fintype.card K : ℚ) ^ ((f i).natDegree * e i) := by
    rw [← hsum, Finset.prod_pow_eq_pow_sum]
  rw [hdenom, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hle : (f i).natDegree * (e i - 1) ≤ (f i).natDegree * e i :=
    Nat.mul_le_mul_left _ (Nat.sub_le (e i) 1)
  have hq0 : (Fintype.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos hle), Nat.cast_pow, Nat.cast_pow,
    sub_div, div_self (pow_ne_zero _ hq0)]
  congr 1
  have hexp : (f i).natDegree * e i = (f i).natDegree * (e i - 1) + (f i).natDegree := by
    calc
      (f i).natDegree * e i = (f i).natDegree * ((e i - 1) + 1) := by
        rw [Nat.sub_add_cancel (h_pos i hi)]
      _ = (f i).natDegree * (e i - 1) + (f i).natDegree := by ring
  rw [hexp, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ hq0)]

private theorem exists_prime_pow_factorization_of_monic {K : Type*} [Field K] :
    ∀ (d : ℕ) (P : K[X]), P.Monic → P.natDegree = d → 1 ≤ d →
      ∃ (s : Finset K[X]) (e : K[X] → ℕ),
        s.Nonempty ∧
        (∀ g ∈ s, Irreducible g) ∧
        (∀ g ∈ s, g.Monic) ∧
        (∀ g ∈ s, 1 ≤ e g) ∧
        (Pairwise fun g₁ g₂ ↦ g₁ ∈ s → g₂ ∈ s → IsRelPrime g₁ g₂) ∧
        P = ∏ g ∈ s, g ^ e g := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    classical
    intro P hP hdeg hd1
    have hP_ne : P ≠ 0 := Polynomial.Monic.ne_zero hP
    have hP_not_unit : ¬ IsUnit P := by
      intro hu
      have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨g₀, hg₀_irr, hg₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hP_not_unit hP_ne
    have hg₀_ne : g₀ ≠ 0 := hg₀_irr.ne_zero
    let c : K := g₀.leadingCoeff
    have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne
    let g : K[X] := Polynomial.C c⁻¹ * g₀
    have hg_monic : g.Monic := by
      rw [Polynomial.Monic,
        Polynomial.leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hc_ne))]
      exact inv_mul_cancel₀ hc_ne
    let uC : K[X]ˣ :=
      ⟨Polynomial.C c⁻¹, Polynomial.C c,
        by rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one],
        by rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one]⟩
    have hg₀_assoc_g : Associated g₀ g := ⟨uC, mul_comm g₀ _⟩
    have hg_irr : Irreducible g := hg₀_assoc_g.irreducible hg₀_irr
    have hg_deg_pos : 1 ≤ g.natDegree := hg_irr.natDegree_pos
    have hg_dvd : g ∣ P := (hg₀_assoc_g.symm.dvd_iff_dvd_left).mpr hg₀_dvd
    rcases hg_dvd with ⟨Q, hPQ⟩
    have hQ_monic : Q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hPQ
      rw [hP, Polynomial.leadingCoeff_mul, hg_monic, one_mul] at hlc
      exact hlc.symm
    have hQ_ne : Q ≠ 0 := Polynomial.Monic.ne_zero hQ_monic
    have hdeg_add : P.natDegree = g.natDegree + Q.natDegree := by
      rw [hPQ, Polynomial.natDegree_mul (Polynomial.Monic.ne_zero hg_monic) hQ_ne]
    by_cases hQ0 : Q.natDegree = 0
    · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ0
      refine ⟨{g}, fun _ ↦ 1, Finset.singleton_nonempty g, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        rwa [hx]
      · intro x hx
        rw [Finset.mem_singleton] at hx
        rwa [hx]
      · intro _ _
        exact le_rfl
      · intro x y hne hx hy
        rw [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hne
      · simp [hPQ, hQ1]
    · have hQd1 : 1 ≤ Q.natDegree := Nat.one_le_iff_ne_zero.mpr hQ0
      have hQlt : Q.natDegree < d := by omega
      obtain ⟨s', e', _, h'_irr, h'_monic, h'_pos, h'_pair, h'_prod⟩ :=
        ih Q.natDegree hQlt Q hQ_monic rfl hQd1
      refine ⟨insert g s', fun x ↦ if x = g then (if g ∈ s' then e' g + 1 else 1) else e' x,
        Finset.insert_nonempty g s', ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hg_irr
        · exact h'_irr x hx'
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hg_monic
        · exact h'_monic x hx'
      · intro x hx
        by_cases hxg : x = g
        · simp only [hxg, ↓reduceIte]
          split_ifs with hgs
          · exact Nat.le_add_left 1 (e' g)
          · exact le_rfl
        · simp only [hxg, ↓reduceIte]
          exact h'_pos x (Finset.mem_of_mem_insert_of_ne hx hxg)
      · intro x y hne hx hy
        have hx_irr : Irreducible x := by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hg_irr
          · exact h'_irr x hx'
        have hy_irr : Irreducible y := by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hg_irr
          · exact h'_irr y hy'
        have hx_monic : x.Monic := by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hg_monic
          · exact h'_monic x hx'
        have hy_monic : y.Monic := by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hg_monic
          · exact h'_monic y hy'
        rcases hx_irr.isCoprime_or_dvd y with hcop | hdvd
        · exact hcop.isRelPrime
        · exact absurd (Polynomial.eq_of_monic_of_associated hx_monic hy_monic
            (hx_irr.associated_of_dvd hy_irr hdvd)) hne
      · by_cases hgs : g ∈ s'
        · have hins : insert g s' = s' := Finset.insert_eq_of_mem hgs
          rw [hins, hPQ, h'_prod]
          have h1 := (Finset.mul_prod_erase s' (fun x ↦ x ^ e' x) hgs).symm
          have h2 := (Finset.mul_prod_erase s'
            (fun x ↦ x ^ (if x = g then if g ∈ s' then e' g + 1 else 1 else e' x)) hgs).symm
          rw [h1, h2]
          simp only [↓reduceIte, hgs, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxg : x ≠ g := (Finset.mem_erase.mp hx).1
          simp [hxg]
        · rw [Finset.prod_insert hgs, hPQ, h'_prod]
          simp only [↓reduceIte, hgs, pow_one]
          congr 1
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxg : x ≠ g := fun h ↦ hgs (h ▸ hx)
          simp [hxg]

/-- Sharp lower bound `(1 - 1 / q) ^ n` on the proportion of invertible `n × n` circulant
matrices over a finite field `K` of cardinality `q = Fintype.card K`. -/
theorem prob_isUnit_circulant_ge {K : Type*} [Field K] [Fintype K] (n : ℕ) [NeZero n] :
    (1 - 1 / (Fintype.card K : ℚ)) ^ n ≤
      (Nat.card {a : Fin n → K // IsUnit (Matrix.circulant a)} : ℚ) /
        (Fintype.card K : ℚ) ^ n := by
  classical
  obtain ⟨s, e, _, h_irred, h_monic, h_pos, h_pairwise, h_prod⟩ :=
    exists_prime_pow_factorization_of_monic (K := K) n (Polynomial.X ^ n - 1)
      (monic_X_pow_sub_one_field K n) (natDegree_X_pow_sub_one_field K n)
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  rw [prob_isUnit_circulant_eq_prod s (fun g ↦ g) e h_irred h_monic h_pos h_pairwise h_prod]
  have hq2 : (2 : ℚ) ≤ (Fintype.card K : ℚ) := by
    exact_mod_cast Fintype.one_lt_card
  have hbase_nonneg : (0 : ℚ) ≤ 1 - 1 / (Fintype.card K : ℚ) := by
    have hle : 1 / (Fintype.card K : ℚ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hbase_le_one : 1 - 1 / (Fintype.card K : ℚ) ≤ 1 := by
    have hpos : (0 : ℚ) ≤ 1 / (Fintype.card K : ℚ) := by positivity
    linarith
  have hcard_le : s.card ≤ n := by
    have hsum := sum_natDegree_mul_eq_of_prod s (fun g ↦ g) e h_monic h_prod
    calc
      s.card = ∑ _g ∈ s, 1 := by simp
      _ ≤ ∑ g ∈ s, g.natDegree * e g := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hd1 : 1 ≤ g.natDegree := (h_irred g hg).natDegree_pos
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := h_pos g hg; omega))
      _ = n := hsum
  have hprod_le : (∏ _g ∈ s, (1 - 1 / (Fintype.card K : ℚ))) ≤
      ∏ g ∈ s, (1 - 1 / (Fintype.card K : ℚ) ^ g.natDegree) := by
    have hterm : ∀ g ∈ s,
        1 - 1 / (Fintype.card K : ℚ) ≤ 1 - 1 / (Fintype.card K : ℚ) ^ g.natDegree := by
      intro g hg
      have hd1 : 1 ≤ g.natDegree := (h_irred g hg).natDegree_pos
      have hpow : (Fintype.card K : ℚ) ^ 1 ≤ (Fintype.card K : ℚ) ^ g.natDegree :=
        pow_le_pow_right₀ (by linarith) hd1
      rw [pow_one] at hpow
      have hdiv : 1 / (Fintype.card K : ℚ) ^ g.natDegree ≤ 1 / (Fintype.card K : ℚ) :=
        one_div_le_one_div_of_le (by linarith) hpow
      exact sub_le_sub_left hdiv 1
    generalize hs : s = t
    rw [hs] at hterm
    clear hs
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 := hterm a (Finset.mem_insert_self a t)
      have h2 := ih (fun g hg ↦ hterm g (Finset.mem_insert_of_mem hg))
      have ha_nonneg : (0 : ℚ) ≤ 1 - 1 / (Fintype.card K : ℚ) ^ a.natDegree :=
        le_trans hbase_nonneg h1
      have hprod_nonneg : (0 : ℚ) ≤ ∏ _g ∈ t, (1 - 1 / (Fintype.card K : ℚ)) :=
        Finset.prod_nonneg fun _ _ ↦ hbase_nonneg
      exact mul_le_mul h1 h2 hprod_nonneg ha_nonneg
  calc
    (1 - 1 / (Fintype.card K : ℚ)) ^ n ≤ (1 - 1 / (Fintype.card K : ℚ)) ^ s.card :=
      pow_le_pow_of_le_one hbase_nonneg hbase_le_one hcard_le
    _ = ∏ _g ∈ s, (1 - 1 / (Fintype.card K : ℚ)) := by simp
    _ ≤ ∏ g ∈ s, (1 - 1 / (Fintype.card K : ℚ) ^ g.natDegree) := hprod_le

private theorem sum_ne_zero_of_isUnit_circulant {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {a : Fin n → K} (ha : IsUnit (Matrix.circulant a)) :
    ∑ j : Fin n, a j ≠ 0 := by
  intro hsum
  have hmul : Matrix.circulant a *ᵥ (fun _ : Fin n ↦ (1 : K)) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, mul_one, Pi.zero_apply]
    have hcomp := Equiv.sum_comp (Equiv.subLeft i) a
    simpa [Equiv.subLeft_apply] using hcomp.trans hsum
  rcases ha with ⟨M, hM⟩
  have hinv : ((M⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
      (M : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1 : ((M⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *ᵥ
      (M *ᵥ (fun _ : Fin n ↦ (1 : K))) =
      ((M⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *ᵥ 0 := by
    rw [hM, hmul]
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact one_ne_zero (congrFun h1 0)

/-- Sharp upper bound `1 - 1 / q` on the proportion of invertible `n × n` circulant matrices
over a finite field `K` of cardinality `q = Fintype.card K` for `n ≥ 1`. -/
theorem prob_isUnit_circulant_le {K : Type*} [Field K] [Fintype K] (n : ℕ) [NeZero n] :
    (Nat.card {a : Fin n → K // IsUnit (Matrix.circulant a)} : ℚ) /
        (Fintype.card K : ℚ) ^ n ≤
      1 - 1 / (Fintype.card K : ℚ) := by
  classical
  have hcard_le : Nat.card {a : Fin n → K // IsUnit (Matrix.circulant a)} ≤
      (Fintype.card K) ^ n - (Fintype.card K) ^ (n - 1) := by
    let fInj : {a : Fin n → K // IsUnit (Matrix.circulant a)} →
        {a : Fin n → K // ∑ j : Fin n, a j ≠ 0} :=
      fun x ↦ ⟨x.1, sum_ne_zero_of_isUnit_circulant x.2⟩
    have hinj : Function.Injective fInj := by
      intro x y h
      exact Subtype.ext (Subtype.mk.inj h)
    have hle1 : Nat.card {a : Fin n → K // IsUnit (Matrix.circulant a)} ≤
        Nat.card {a : Fin n → K // ∑ j : Fin n, a j ≠ 0} :=
      Nat.card_le_card_of_injective fInj hinj
    let φ : (Fin n → K) →ₗ[K] K :=
      { toFun := fun a ↦ ∑ j : Fin n, a j
        map_add' := fun a b ↦ Finset.sum_add_distrib
        map_smul' := fun r a ↦ by simp [Finset.mul_sum] }
    have hsurj : Function.Surjective φ := fun c ↦
      ⟨Pi.single 0 c, by simp [φ]⟩
    have hker_card : Nat.card (LinearMap.ker φ) * Fintype.card K = (Fintype.card K) ^ n := by
      have heq := LinearMap.quotKerEquivOfSurjective φ hsurj
      have h1 := (Submodule.card_eq_card_quotient_mul_card (LinearMap.ker φ)).symm
      rw [Nat.card_congr heq.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := K),
        Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h1
      exact h1
    have hker_eq : Fintype.card {a : Fin n → K // ∑ j : Fin n, a j = 0} =
        (Fintype.card K) ^ (n - 1) := by
      have hcard_ker : Nat.card (LinearMap.ker φ) =
          Fintype.card {a : Fin n → K // ∑ j : Fin n, a j = 0} := by
        rw [Nat.card_eq_fintype_card]
        rfl
      rw [hcard_ker] at hker_card
      have hn1 : n = (n - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))).symm
      conv_rhs at hker_card => rw [hn1, pow_succ]
      exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hker_card
    have hcompl := Fintype.card_subtype_compl (fun a : Fin n → K ↦ ∑ j : Fin n, a j = 0)
    simp only [Fintype.card_fun, Fintype.card_fin] at hcompl
    rw [hker_eq] at hcompl
    rw [Nat.card_eq_fintype_card (α := {a : Fin n → K // ∑ j : Fin n, a j ≠ 0})] at hle1
    exact hle1.trans_eq hcompl
  have hq0 : (Fintype.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow_le : (Fintype.card K) ^ (n - 1) ≤ (Fintype.card K) ^ n :=
    Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le n 1)
  calc
    (Nat.card {a : Fin n → K // IsUnit (Matrix.circulant a)} : ℚ) /
        (Fintype.card K : ℚ) ^ n
      ≤ (((Fintype.card K) ^ n - (Fintype.card K) ^ (n - 1) : ℕ) : ℚ) /
          (Fintype.card K : ℚ) ^ n := by
        gcongr
    _ = 1 - 1 / (Fintype.card K : ℚ) := by
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, sub_div, div_self (pow_ne_zero _ hq0)]
      congr 1
      have hn1 : n = (n - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))).symm
      conv_lhs => arg 2; rw [hn1, pow_succ]
      rw [div_mul_eq_div_div, div_self (pow_ne_zero _ hq0)]

private theorem X_pow_prime_pow_sub_one_eq {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (k : ℕ) :
    (Polynomial.X ^ (p ^ k) - 1 : K[X]) = (Polynomial.X - 1 : K[X]) ^ (p ^ k) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [sub_pow_char_pow, one_pow]

/-- When `n = p ^ k` (`k ≥ 1`) is a prime power with `p = ringChar K`, the number of invertible
`n × n` circulant matrices over a finite field `K` is `q ^ (p ^ k) - q ^ (p ^ k - 1)`. -/
theorem card_isUnit_circulant_of_prime_pow {K : Type*} [Field K] [Fintype K]
    {p : ℕ} [CharP K p] (hp : p.Prime) {k : ℕ} (_hk : 1 ≤ k) :
    Nat.card {a : Fin (p ^ k) → K // IsUnit (Matrix.circulant a)} =
      (Fintype.card K) ^ (p ^ k) - (Fintype.card K) ^ (p ^ k - 1) := by
  have hne : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have h := card_isUnit_circulant_eq_prod (K := K) (n := p ^ k) ({()} : Finset Unit)
    (fun _ ↦ Polynomial.X - 1) (fun _ ↦ p ^ k)
    (fun _ _ ↦ Polynomial.irreducible_X_sub_C 1)
    (fun _ _ ↦ Polynomial.monic_X_sub_C 1)
    (fun _ _ ↦ hpos)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (by simp [X_pow_prime_pow_sub_one_eq hp k])
  have hdeg1 : (Polynomial.X - (1 : K[X])).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : K)
  rw [hdeg1] at h
  simpa using h

/-- When `n = p ^ k` (`k ≥ 1`) is a prime power with `p = ringChar K`, the proportion of invertible
`n × n` circulant matrices over a finite field `K` is `1 - 1 / q`. -/
theorem prob_isUnit_circulant_of_prime_pow {K : Type*} [Field K] [Fintype K]
    {p : ℕ} [CharP K p] (hp : p.Prime) {k : ℕ} (_hk : 1 ≤ k) :
    (Nat.card {a : Fin (p ^ k) → K // IsUnit (Matrix.circulant a)} : ℚ) /
        (Fintype.card K : ℚ) ^ (p ^ k) =
      1 - 1 / (Fintype.card K : ℚ) := by
  have hne : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have h := prob_isUnit_circulant_eq_prod (K := K) (n := p ^ k) ({()} : Finset Unit)
    (fun _ ↦ Polynomial.X - 1) (fun _ ↦ p ^ k)
    (fun _ _ ↦ Polynomial.irreducible_X_sub_C 1)
    (fun _ _ ↦ Polynomial.monic_X_sub_C 1)
    (fun _ _ ↦ hpos)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (by simp [X_pow_prime_pow_sub_one_eq hp k])
  have hdeg1 : (Polynomial.X - (1 : K[X])).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : K)
  rw [hdeg1] at h
  simpa using h

end EnumerationAndProbability

end Matrix
