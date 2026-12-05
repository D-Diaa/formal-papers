/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.MvPolynomial.HermannSeidenberg.MonicShear
import PaperLib.RingTheory.MvPolynomial.HermannSeidenberg.LinearSystems
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hermann–Seidenberg Effective Degree Bound for Polynomial Ideal Membership

This module formalizes the Hermann–Seidenberg effective degree bound for polynomial ideal
membership over an arbitrary field `K`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Hermann–Seidenberg ideal membership**: for `k ≥ 1`, `D ≥ 1`, and polynomials
   `f_1, ..., f_s, p ∈ K[X_1, ..., X_k]` with `deg(f_i) ≤ D` and `deg(p) ≤ D'`, membership
   `p ∈ Ideal.span (Set.range f)` holds if and only if `p = ∑ i, q_i * f_i` with
   `deg(q_i) ≤ D' + 2 * (s * D) ^ (2 ^ (k - 1))`, and in fact even
   `deg(q_i) ≤ D' + 2 * (2 * D) ^ (2 ^ (k - 1))` (and `deg(q_0) ≤ D'` when `s = 1`).
2. **Generator-count-independent span-basis bound**: the subspace
   `MvPolynomial.restrictTotalDegree (Fin k) K D` has `K`-dimension at most `(D + k).choose k`,
   so any `K`-basis of `Submodule.span K (Set.range f)` has size at most `(D + k).choose k`,
   and the effective membership theorem extends to both `(D + k).choose k` bounds and arbitrary
   (possibly infinite) generating sets `S ⊆ restrictTotalDegree (Fin k) K D`.

## Main results

* `PaperLib.RingTheory.MvPolynomial.mem_ideal_span_singleton_iff_exists_totalDegree_le`:
  sharp bound `D'` for principal ideals.
* `PaperLib.RingTheory.MvPolynomial.mem_ideal_span_iff_exists_totalDegree_le_two`:
  Hermann–Seidenberg bound `D' + 2 * (2 * D) ^ (2 ^ (k - 1))` independent of `s`.
* `PaperLib.RingTheory.MvPolynomial.mem_ideal_span_iff_exists_totalDegree_le`:
  classical Hermann–Seidenberg bound `D' + 2 * (s * D) ^ (2 ^ (k - 1))`.
* `PaperLib.RingTheory.MvPolynomial.finrank_restrictTotalDegree_le`: dimension bound
  `Module.finrank K (MvPolynomial.restrictTotalDegree (Fin k) K D) ≤ (D + k).choose k`.
* `PaperLib.RingTheory.MvPolynomial.mem_ideal_span_iff_exists_totalDegree_le_choose`,
  `PaperLib.RingTheory.MvPolynomial.mem_ideal_span_set_iff_exists_totalDegree_le_choose`:
  generator-count-independent span-basis bounds for finite and arbitrary generating sets.

## References

* Grete Hermann, *Die Frage der endlich vielen Schritte in der Theorie der Polynomideale*,
  Math. Ann. **95** (1926), 736–788, DOI `10.1007/BF01206635`.
* Abraham Seidenberg, *Constructions in algebra*, Trans. Amer. Math. Soc. **197** (1974),
  273–313, DOI `10.1090/S0002-9947-1974-0349648-2`.

## Tags

Hermann-Seidenberg, ideal membership, effective degree bound, multivariate polynomial, span basis
-/

public section

namespace PaperLib.RingTheory.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Principal and Multi-Generator Effective Ideal Membership -/

section IdealMembership

/-- **Sharp bound for principal ideals**: over a field `K`, `p ∈ Ideal.span {f}` if and only if
`p = q * f` for some `q` with `q.totalDegree ≤ D'` (whenever `p.totalDegree ≤ D'`). -/
theorem mem_ideal_span_singleton_iff_exists_totalDegree_le {K σ : Type*} [Field K]
    {f p : MvPolynomial σ K} {D' : ℕ} (hp : p.totalDegree ≤ D') :
    p ∈ Ideal.span ({f} : Set (MvPolynomial σ K)) ↔
      ∃ q : MvPolynomial σ K, p = q * f ∧ q.totalDegree ≤ D' := by
  constructor
  · rw [Ideal.mem_span_singleton]
    rintro ⟨q, rfl⟩
    by_cases hf : f = 0
    · refine ⟨0, ?_, by simp⟩
      simp [hf]
    · by_cases hq : q = 0
      · refine ⟨0, ?_, by simp⟩
        simp [hq]
      · refine ⟨q, mul_comm f q, ?_⟩
        rw [totalDegree_mul_of_ne_zero hf hq] at hp
        omega
  · rintro ⟨q, rfl, _⟩
    exact Ideal.mul_mem_left _ q (Ideal.subset_span rfl)

private lemma infinite_ratFunc' (K : Type*) [Field K] : Infinite (RatFunc K) := by
  refine Infinite.of_injective
    (fun k : ℕ ↦ algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ k)) ?_
  intro a b hab
  have hpoly : (Polynomial.X ^ a : Polynomial K) = Polynomial.X ^ b :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) hab
  have hdeg := congr_arg Polynomial.natDegree hpoly
  simpa [Polynomial.natDegree_X_pow] using hdeg

private lemma totalDegree_finset_sum_le' {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i ↦ (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (totalDegree_add _ _).trans (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private lemma totalDegree_map_le' {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun e he ↦ ?_
  have hc : (MvPolynomial.map φ p).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [coeff_map] at hc
  have hpe : p.coeff e ≠ 0 := fun h0 ↦ hc (by simp [h0])
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ k ↦ k)
    (MvPolynomial.mem_support_iff.mpr hpe)

private lemma coeff_finset_sum' {S ι : Type*} [Semiring S]
    (s : Finset ι) (f : ι → Polynomial S) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma two_mul_le_two_mul_pow_two_pow {D k : ℕ} (hD : 1 ≤ D) (_hk : 1 ≤ k) :
    2 * D ≤ 2 * (2 * D) ^ (2 ^ (k - 1)) := by
  have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  calc
    2 * D = (2 * D) ^ 1 := (pow_one _).symm
    _ ≤ (2 * D) ^ (2 ^ (k - 1)) := Nat.pow_le_pow_right (by omega) hpow
    _ ≤ 2 * (2 * D) ^ (2 ^ (k - 1)) := Nat.le_mul_of_pos_left _ (by omega)

/-- **Hermann–Seidenberg effective ideal-membership bound (`2 * D` base)**: for a field `K`,
`k ≥ 1`, `D ≥ 1`, `f : Fin s → MvPolynomial (Fin k) K` with `(f i).totalDegree ≤ D`, and
`p.totalDegree ≤ D'`, `p ∈ Ideal.span (Set.range f)` if and only if `p = ∑ i, q i * f i` with
`(q i).totalDegree ≤ D' + 2 * (2 * D) ^ (2 ^ (k - 1))`. -/
theorem mem_ideal_span_iff_exists_totalDegree_le_two {K : Type*} [Field K]
    {k D s D' : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    {f : Fin s → MvPolynomial (Fin k) K} (hf : ∀ i, (f i).totalDegree ≤ D)
    {p : MvPolynomial (Fin k) K} (hp : p.totalDegree ≤ D') :
    p ∈ Ideal.span (Set.range f) ↔
      ∃ q : Fin s → MvPolynomial (Fin k) K,
        p = ∑ i, q i * f i ∧ ∀ i, (q i).totalDegree ≤ D' + 2 * (2 * D) ^ (2 ^ (k - 1)) := by
  classical
  constructor
  · intro hp_mem
    cases s with
    | zero =>
      have hrange : Set.range f = ∅ := Set.range_eq_empty f
      rw [hrange, Ideal.span_empty, Ideal.mem_bot] at hp_mem
      refine ⟨Fin.elim0, ?_, fun i ↦ Fin.elim0 i⟩
      simp [hp_mem]
    | succ s' =>
      by_cases hall : ∀ i, f i = 0
      · have hspan : Ideal.span (Set.range f) = ⊥ := by
          rw [Ideal.span_eq_bot]
          rintro _ ⟨i, rfl⟩
          exact hall i
        rw [hspan, Ideal.mem_bot] at hp_mem
        refine ⟨0, ?_, fun _ ↦ by simp⟩
        simp [hp_mem]
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        by_cases hd0 : (f i₀).totalDegree = 0
        · have hfc : f i₀ = C ((f i₀).coeff 0) :=
            MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
          have hc0 : (f i₀).coeff 0 ≠ 0 := fun h0 ↦ hi₀ (by simpa [h0] using hfc)
          let q : Fin (s' + 1) → MvPolynomial (Fin k) K :=
            fun i ↦ if i = i₀ then C ((f i₀).coeff 0)⁻¹ * p else 0
          refine ⟨q, ?_, fun i ↦ ?_⟩
          · rw [Finset.sum_eq_single i₀]
            · simp only [q, ite_true]
              have hmul : C ((f i₀).coeff 0)⁻¹ * f i₀ = 1 := by
                conv_lhs => rhs; rw [hfc]
                rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
              rw [mul_right_comm, hmul, one_mul]
            · intro i _ hne
              simp [q, hne]
            · intro hnot
              exact (hnot (Finset.mem_univ i₀)).elim
          · dsimp [q]
            split_ifs
            · refine (totalDegree_mul _ _).trans ?_
              rw [totalDegree_C, zero_add]
              exact hp.trans (Nat.le_add_right _ _)
            · simp
        · have hd₁ : 1 ≤ (f i₀).totalDegree := Nat.pos_of_ne_zero hd0
          by_cases hk1 : k = 1
          · subst hk1
            let Q := lastVarEquiv K 0 (f i₀)
            have hQ : Q ≠ 0 := fun h ↦ hi₀ ((lastVarEquiv K 0).injective (by simpa [Q] using h))
            let c₀ := Q.leadingCoeff
            have hc₀_ne : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
            have hc₀_deg : c₀.totalDegree = 0 := by
              rw [totalDegree_eq_zero_iff]
              intro _ _ x; exact Fin.elim0 x
            have hc_eq : c₀ = C (c₀.coeff 0) :=
              MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hc₀_deg
            have hc_ne : c₀.coeff 0 ≠ 0 := fun h0 ↦ hc₀_ne (by simpa [h0] using hc_eq)
            let g₁ : MvPolynomial (Fin 1) K := C (c₀.coeff 0)⁻¹ * f i₀
            have hnat_f : Q.natDegree = (f i₀).totalDegree :=
              (totalDegree_finOne_eq_natDegree (f i₀)).symm
            have hg₁_monic : (lastVarEquiv K 0 g₁).Monic := by
              dsimp [g₁]
              rw [map_mul, lastVarEquiv_C]
              have hmul_lc : C (c₀.coeff 0)⁻¹ * c₀ = 1 := by
                conv_lhs => arg 2; rw [hc_eq]
                rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
              have hnat : (Polynomial.C (C (c₀.coeff 0)⁻¹) * Q).natDegree = Q.natDegree := by
                rw [Polynomial.natDegree_C_mul_of_mul_ne_zero]
                change C (c₀.coeff 0)⁻¹ * c₀ ≠ 0
                rw [hmul_lc]; exact one_ne_zero
              rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, Polynomial.coeff_C_mul,
                Polynomial.coeff_natDegree]
              exact hmul_lc
            have hg₁_nat : (lastVarEquiv K 0 g₁).natDegree = (f i₀).totalDegree := by
              dsimp [g₁]
              rw [map_mul, lastVarEquiv_C, Polynomial.natDegree_C_mul_of_mul_ne_zero, hnat_f]
              have hmul_lc : C (c₀.coeff 0)⁻¹ * c₀ = 1 := by
                conv_lhs => arg 2; rw [hc_eq]
                rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
              change C (c₀.coeff 0)⁻¹ * c₀ ≠ 0
              rw [hmul_lc]; exact one_ne_zero
            have hg₁_deg : g₁.totalDegree = (f i₀).totalDegree := by
              rw [totalDegree_finOne_eq_natDegree, hg₁_nat]
            change p ∈ Submodule.span (MvPolynomial (Fin 1) K) (Set.range f) at hp_mem
            rw [Submodule.mem_span_range_iff_exists_fun] at hp_mem
            obtain ⟨qhat, hqhat⟩ := hp_mem
            let c_div : Fin (s' + 1) → MvPolynomial (Fin 1) K := fun i ↦ Classical.choose
              (exists_div_monic_lastVar_totalDegree_le hg₁_deg hg₁_monic hg₁_nat (qhat i))
            have hdivQ := fun i ↦ Classical.choose_spec
              (exists_div_monic_lastVar_totalDegree_le hg₁_deg hg₁_monic hg₁_nat (qhat i))
            let r_div : Fin (s' + 1) → MvPolynomial (Fin 1) K :=
              fun i ↦ Classical.choose (hdivQ i)
            have hr_spec : ∀ i, qhat i = c_div i * g₁ + r_div i ∧
                (lastVarEquiv K 0 (r_div i)).natDegree < (f i₀).totalDegree := fun i ↦ by
              have hs := Classical.choose_spec (hdivQ i)
              exact ⟨hs.1, hs.2.1 hd₁⟩
            have hr_deg : ∀ i, (r_div i).totalDegree ≤ D - 1 := fun i ↦ by
              rw [totalDegree_finOne_eq_natDegree]
              have h1 := (hr_spec i).2
              have h2 := hf i₀
              omega
            let q : Fin (s' + 1) → MvPolynomial (Fin 1) K := fun i ↦
              if i = i₀ then qhat i₀ +
                ∑ j ∈ Finset.univ.erase i₀, c_div j * C (c₀.coeff 0)⁻¹ * f j
              else r_div i
            refine ⟨q, ?_, fun i ↦ ?_⟩
            · have hp_eq : ∑ i, q i * f i = ∑ i, qhat i * f i := by
                rw [← Finset.add_sum_erase Finset.univ (fun i ↦ q i * f i) (Finset.mem_univ i₀),
                  ← Finset.add_sum_erase Finset.univ (fun i ↦ qhat i * f i) (Finset.mem_univ i₀)]
                have hq_i₀ : q i₀ = qhat i₀ +
                    ∑ j ∈ Finset.univ.erase i₀, c_div j * C (c₀.coeff 0)⁻¹ * f j := by
                  simp [q]
                rw [hq_i₀, add_mul, Finset.sum_mul, add_assoc]
                congr 1
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
                have hqj : q j = r_div j := by simp [q, hne]
                rw [hqj]
                have hsplit := (hr_spec j).1
                calc
                  c_div j * C (c₀.coeff 0)⁻¹ * f j * f i₀ + r_div j * f j =
                      (c_div j * g₁ + r_div j) * f j := by
                    dsimp [g₁]; ring
                  _ = qhat j * f j := by rw [← hsplit]
              rw [hp_eq]
              simpa [smul_eq_mul] using hqhat.symm
            · have h2D := two_mul_le_two_mul_pow_two_pow hD (le_rfl : 1 ≤ 1)
              by_cases hi : i = i₀
              · have hmul_eq : q i₀ * f i₀ =
                    p - ∑ j ∈ Finset.univ.erase i₀, q j * f j := by
                  have hsum : p = q i₀ * f i₀ + ∑ j ∈ Finset.univ.erase i₀, q j * f j := by
                    have hp_sum : ∑ j, q j * f j = p := by
                      have h1 : ∑ j, q j * f j = ∑ j, qhat j * f j := by
                        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ q j * f j)
                            (Finset.mem_univ i₀),
                          ← Finset.add_sum_erase Finset.univ (fun j ↦ qhat j * f j)
                            (Finset.mem_univ i₀)]
                        have hq_i₀ : q i₀ = qhat i₀ +
                            ∑ j ∈ Finset.univ.erase i₀, c_div j * C (c₀.coeff 0)⁻¹ * f j := by
                          simp [q]
                        rw [hq_i₀, add_mul, Finset.sum_mul, add_assoc]
                        congr 1
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun j hj ↦ ?_
                        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
                        dsimp [q]
                        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
                        calc
                          c_div j * C (c₀.coeff 0)⁻¹ * f j * f i₀ + r_div j * f j =
                              (c_div j * g₁ + r_div j) * f j := by
                            dsimp [g₁]; ring
                          _ = qhat j * f j := by rw [← (hr_spec j).1]
                      rw [h1]
                      simpa [smul_eq_mul] using hqhat
                    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ q j * f j)
                      (Finset.mem_univ i₀)] at hp_sum
                    exact hp_sum.symm
                  linear_combination -hsum
                have hprod_deg : (q i₀ * f i₀).totalDegree ≤ D' + 2 * D := by
                  rw [hmul_eq]
                  refine (totalDegree_sub _ _).trans (max_le (hp.trans (Nat.le_add_right _ _)) ?_)
                  refine (totalDegree_finset_sum_le' _ _).trans (Finset.sup_le fun j hj ↦ ?_)
                  have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
                  have hqj : q j = r_div j := by simp [q, hne]
                  rw [hqj]
                  refine (totalDegree_mul _ _).trans ?_
                  have h1 := hr_deg j
                  have h2 := hf j
                  omega
                by_cases hqi₀ : q i₀ = 0
                · rw [hi, hqi₀]; simp
                · rw [totalDegree_mul_of_ne_zero hqi₀ hi₀] at hprod_deg
                  simp only [Nat.sub_self, pow_zero, pow_one] at h2D ⊢
                  rw [hi]
                  omega
              · have hqi : q i = r_div i := by simp [q, hi]
                rw [hqi]
                simp only [Nat.sub_self, pow_zero, pow_one] at h2D ⊢
                have := hr_deg i
                omega
          · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
            let L := RatFunc K
            have : Infinite L := infinite_ratFunc' K
            let M0 : Matrix (Fin 1) (Fin (s' + 1)) (MvPolynomial (Fin (n + 2)) K) :=
              fun _ i ↦ f i
            let b0 : Fin 1 → MvPolynomial (Fin (n + 2)) K := fun _ ↦ p
            let B : ℕ := D' + 2 * (2 * D) ^ (2 ^ (n + 2 - 1))
            suffices hL : ∃ qL : Fin (s' + 1) → MvPolynomial (Fin (n + 2)) L,
                (M0.map (MvPolynomial.map (algebraMap K L))).mulVec qL =
                  MvPolynomial.map (algebraMap K L) ∘ b0 ∧ ∀ i, (qL i).totalDegree ≤ B by
              obtain ⟨q, hq_mul, hq_deg⟩ := exists_mulVec_totalDegree_le_of_fieldExtension hL
              refine ⟨q, ?_, hq_deg⟩
              have h0 := congr_fun hq_mul 0
              simpa [M0, b0, Matrix.mulVec, dotProduct, mul_comm] using h0.symm
            let RL := MvPolynomial (Fin (n + 2)) L
            let ι : MvPolynomial (Fin (n + 2)) K →+* RL :=
              _root_.MvPolynomial.map (algebraMap K L)
            let fL : Fin (s' + 1) → RL := fun i ↦ ι (f i)
            let pL : RL := ι p
            have hfL_ne : fL i₀ ≠ 0 := fun h0 ↦
              hi₀ (MvPolynomial.map_injective _ (RingHom.injective (algebraMap K L))
                (by simpa [fL, ι] using h0))
            obtain ⟨Φ, c, hc_ne, hΦ_deg, hft₁_monic, hft₁_nat, hft₁_tot⟩ :=
              exists_monic_lastVar_shear hfL_ne
            let d₁ : ℕ := (fL i₀).totalDegree
            have hd₁_le : d₁ ≤ D := (totalDegree_map_le' _ _).trans (hf i₀)
            have hd₁_pos : 1 ≤ d₁ := by
              dsimp only [d₁]
              rw [← hft₁_tot]
              by_contra h0
              have hz : (C c⁻¹ * Φ (fL i₀)).totalDegree = 0 := by omega
              have h1 : (Φ (fL i₀)).totalDegree = (fL i₀).totalDegree := hΦ_deg _
              have hc_inv : (C c⁻¹ : RL) ≠ 0 := by
                intro h
                exact inv_ne_zero hc_ne
                  (by simpa using congr_arg (fun a : RL ↦ a.coeff 0) h)
              have hΦ_ne : Φ (fL i₀) ≠ 0 := fun h ↦ hfL_ne (Φ.injective (by simpa using h))
              rw [totalDegree_mul_of_ne_zero hc_inv hΦ_ne, totalDegree_C, zero_add, h1] at hz
              have hdeg_map : (fL i₀).totalDegree = (f i₀).totalDegree := by
                refine le_antisymm (totalDegree_map_le' _ _) ?_
                refine Finset.sup_le fun e he ↦ ?_
                have hc_e : (f i₀).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
                have hc_map : (fL i₀).coeff e ≠ 0 := by
                  intro h
                  apply hc_e
                  apply (RingHom.injective (algebraMap K L))
                  dsimp [fL, ι] at h
                  rw [coeff_map] at h
                  simpa using h
                exact Finset.le_sup (f := fun s : Fin (n + 2) →₀ ℕ ↦ s.sum fun _ k ↦ k)
                  (MvPolynomial.mem_support_iff.mpr hc_map)
              omega
            let ft₁ : RL := C c⁻¹ * Φ (fL i₀)
            have hft₁_tot' : ft₁.totalDegree = d₁ := hft₁_tot
            have hft₁_monic' : (lastVarEquiv L (n + 1) ft₁).Monic := hft₁_monic
            have hft₁_nat' : (lastVarEquiv L (n + 1) ft₁).natDegree = d₁ := hft₁_nat
            let ft : Fin (s' + 1) → RL := fun i ↦ if i = i₀ then ft₁ else Φ (fL i)
            let pt : RL := Φ pL
            have hft_deg : ∀ i, (ft i).totalDegree ≤ D := fun i ↦ by
              dsimp [ft]
              split_ifs
              · exact hft₁_tot'.le.trans hd₁_le
              · rw [hΦ_deg]
                exact (totalDegree_map_le' _ _).trans (hf i)
            have hpt_deg : pt.totalDegree ≤ D' := by
              dsimp [pt]
              rw [hΦ_deg]
              exact (totalDegree_map_le' _ _).trans hp
            change p ∈ Submodule.span (MvPolynomial (Fin (n + 2)) K) (Set.range f) at hp_mem
            rw [Submodule.mem_span_range_iff_exists_fun] at hp_mem
            obtain ⟨q_init, hq_init⟩ := hp_mem
            have hpt_span : ∃ q_pt : Fin (s' + 1) → RL, pt = ∑ i, q_pt i * ft i := by
              let q_pt : Fin (s' + 1) → RL :=
                fun i ↦ if i = i₀ then C c * Φ (ι (q_init i)) else Φ (ι (q_init i))
              refine ⟨q_pt, ?_⟩
              have hpL_eq : pL = ∑ i, ι (q_init i) * fL i := by
                have := congr_arg ι hq_init
                simpa [pL, fL, map_sum, map_mul, smul_eq_mul] using this.symm
              have hpt_eq : pt = ∑ i, Φ (ι (q_init i)) * Φ (fL i) := by
                have := congr_arg Φ hpL_eq
                simpa [pt, map_sum, map_mul] using this
              rw [hpt_eq]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp [q_pt, ft]
              split_ifs with hi
              · subst hi
                dsimp [ft₁]
                have hcc : C c * C c⁻¹ = (1 : RL) := by
                  rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one]
                calc
                  Φ (ι (q_init i)) * Φ (fL i) =
                      (C c * C c⁻¹) * (Φ (ι (q_init i)) * Φ (fL i)) := by rw [hcc, one_mul]
                  _ = C c * Φ (ι (q_init i)) * (C c⁻¹ * Φ (fL i)) := by ring
              · rfl
            let q₀ : RL := Classical.choose
              (exists_div_monic_lastVar_totalDegree_le hft₁_tot' hft₁_monic' hft₁_nat' pt)
            have hdivP := Classical.choose_spec
              (exists_div_monic_lastVar_totalDegree_le hft₁_tot' hft₁_monic' hft₁_nat' pt)
            let p' : RL := Classical.choose hdivP
            have hp'_spec : pt = q₀ * ft₁ + p' ∧
                (lastVarEquiv L (n + 1) p').natDegree < d₁ ∧
                p'.totalDegree ≤ pt.totalDegree ∧
                (d₁ ≤ pt.totalDegree → q₀.totalDegree ≤ pt.totalDegree - d₁) ∧
                (pt.totalDegree < d₁ → q₀ = 0 ∧ p' = pt) := by
              have hs := Classical.choose_spec hdivP
              exact ⟨hs.1, hs.2.1 hd₁_pos, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
            have hq₀_deg : q₀.totalDegree ≤ D' := by
              by_cases hge : d₁ ≤ pt.totalDegree
              · exact (hp'_spec.2.2.2.1 hge).trans (Nat.sub_le_of_le_add (hpt_deg.trans
                  (Nat.le_add_right _ _)))
              · rw [(hp'_spec.2.2.2.2 (Nat.lt_of_not_le hge)).1, totalDegree_zero]
                exact Nat.zero_le _
            have hp'_deg : p'.totalDegree ≤ D' := hp'_spec.2.2.1.trans hpt_deg
            have hp'_span : ∃ qhat : Fin (s' + 1) → RL, p' = ∑ i, qhat i * ft i := by
              obtain ⟨q_pt, hq_pt⟩ := hpt_span
              refine ⟨fun i ↦ if i = i₀ then q_pt i₀ - q₀ else q_pt i, ?_⟩
              have hp'_eq : p' = pt - q₀ * ft₁ := by linear_combination -hp'_spec.1
              rw [hp'_eq, hq_pt]
              rw [← Finset.add_sum_erase Finset.univ (fun i ↦ q_pt i * ft i) (Finset.mem_univ i₀),
                ← Finset.add_sum_erase Finset.univ
                  (fun i ↦ (if i = i₀ then q_pt i₀ - q₀ else q_pt i) * ft i)
                  (Finset.mem_univ i₀)]
              have hfti₀ : ft i₀ = ft₁ := by simp [ft]
              simp only [ite_true]
              have hsum_eq : (∑ i ∈ Finset.univ.erase i₀,
                  (if i = i₀ then q_pt i₀ - q₀ else q_pt i) * ft i) =
                  ∑ i ∈ Finset.univ.erase i₀, q_pt i * ft i := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
                rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
              rw [hsum_eq, hfti₀]
              ring
            obtain ⟨qhat, hqhat⟩ := hp'_span
            let c_div : Fin (s' + 1) → RL := fun i ↦ Classical.choose
              (exists_div_monic_lastVar_totalDegree_le hft₁_tot' hft₁_monic' hft₁_nat' (qhat i))
            have hdivQ := fun i ↦ Classical.choose_spec
              (exists_div_monic_lastVar_totalDegree_le hft₁_tot' hft₁_monic' hft₁_nat' (qhat i))
            let r_div : Fin (s' + 1) → RL := fun i ↦ Classical.choose (hdivQ i)
            have hr_spec : ∀ i, qhat i = c_div i * ft₁ + r_div i ∧
                (lastVarEquiv L (n + 1) (r_div i)).natDegree < d₁ := fun i ↦ by
              have hs := Classical.choose_spec (hdivQ i)
              exact ⟨hs.1, hs.2.1 hd₁_pos⟩
            let qt₁ : RL := qhat i₀ +
              ∑ j ∈ Finset.univ.erase i₀, c_div j * ft j
            let qhat' : Fin (s' + 1) → RL := fun i ↦ if i = i₀ then qt₁ else r_div i
            have hqhat'_eq : p' = ∑ i, qhat' i * ft i := by
              rw [hqhat,
                ← Finset.add_sum_erase Finset.univ (fun i ↦ qhat i * ft i) (Finset.mem_univ i₀),
                ← Finset.add_sum_erase Finset.univ (fun i ↦ qhat' i * ft i) (Finset.mem_univ i₀)]
              have hfti₀ : ft i₀ = ft₁ := by simp [ft]
              have hqi₀ : qhat' i₀ = qt₁ := by simp [qhat']
              rw [hqi₀, hfti₀]
              dsimp [qt₁]
              rw [add_mul, Finset.sum_mul, add_assoc]
              congr 1
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
              have hqj : qhat' j = r_div j := by
                dsimp [qhat']
                exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
              rw [hqj]
              calc
                qhat j * ft j = (c_div j * ft₁ + r_div j) * ft j := by rw [← (hr_spec j).1]
                _ = c_div j * ft j * ft₁ + r_div j * ft j := by ring
            have hqt₁_nat : (lastVarEquiv L (n + 1) qt₁).natDegree ≤ D - 1 := by
              have hmul_eq : qt₁ * ft₁ = p' - ∑ j ∈ Finset.univ.erase i₀, r_div j * ft j := by
                rw [hqhat'_eq,
                  ← Finset.add_sum_erase Finset.univ (fun i ↦ qhat' i * ft i)
                    (Finset.mem_univ i₀)]
                have hfti₀ : ft i₀ = ft₁ := by simp [ft]
                have hqi₀ : qhat' i₀ = qt₁ := by simp [qhat']
                have hsum_eq : (∑ j ∈ Finset.univ.erase i₀, qhat' j * ft j) =
                    ∑ j ∈ Finset.univ.erase i₀, r_div j * ft j := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
                  dsimp [qhat']
                  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
                rw [hqi₀, hfti₀, hsum_eq]
                ring
              have hmul_nat : (lastVarEquiv L (n + 1) (qt₁ * ft₁)).natDegree ≤ d₁ + D - 1 := by
                rw [hmul_eq, map_sub]
                refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
                · have := hp'_spec.2.1
                  omega
                · rw [map_sum]
                  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
                  dsimp only [Function.comp_apply]
                  rw [map_mul]
                  refine Polynomial.natDegree_mul_le.trans ?_
                  have hrj := (hr_spec j).2
                  have hfj := (natDegree_lastVarEquiv_le (ft j)).trans (hft_deg j)
                  omega
              by_cases hqt0 : lastVarEquiv L (n + 1) qt₁ = 0
              · simp [hqt0]
              · rw [map_mul, mul_comm (lastVarEquiv L (n + 1) qt₁),
                  hft₁_monic'.natDegree_mul' hqt0, hft₁_nat'] at hmul_nat
                omega
            have hqhat'_nat : ∀ i, (lastVarEquiv L (n + 1) (qhat' i)).natDegree ≤ D - 1 := by
              intro i
              dsimp [qhat']
              split_ifs
              · exact hqt₁_nat
              · have := (hr_spec i).2
                omega
            let A := MvPolynomial (Fin (n + 1)) L
            let M' : Matrix (Fin (2 * D)) (Fin ((s' + 1) * D)) A := fun ν q ↦
              let i := (finProdFinEquiv.symm q).fst
              let ℓ := (finProdFinEquiv.symm q).snd
              if (ℓ : ℕ) ≤ (ν : ℕ) then
                (lastVarEquiv L (n + 1) (ft i)).coeff ((ν : ℕ) - (ℓ : ℕ))
              else 0
            let b' : Fin (2 * D) → A := fun ν ↦
              (lastVarEquiv L (n + 1) p').coeff (ν : ℕ)
            let reassemble : (Fin ((s' + 1) * D) → A) → (Fin (s' + 1) → RL) := fun u i ↦
              (lastVarEquiv L (n + 1)).symm
                (∑ ℓ : Fin D, Polynomial.C (u (finProdFinEquiv (i, ℓ))) *
                  Polynomial.X ^ (ℓ : ℕ))
            have hM'_deg : ∀ ν q, (M' ν q).totalDegree ≤ D := fun ν q ↦ by
              dsimp [M']
              split_ifs
              · exact (totalDegree_coeff_lastVarEquiv_le _ _).trans (hft_deg _)
              · simp
            have hb'_deg : ∀ ν, (b' ν).totalDegree ≤ D' := fun ν ↦
              (totalDegree_coeff_lastVarEquiv_le _ _).trans hp'_deg
            have hcoeff_reassemble : ∀ (u : Fin ((s' + 1) * D) → A) (ν : ℕ),
                (lastVarEquiv L (n + 1) (∑ i, reassemble u i * ft i)).coeff ν =
                  ∑ i : Fin (s' + 1), ∑ ℓ : Fin D,
                    (if (ℓ : ℕ) ≤ ν then
                      (lastVarEquiv L (n + 1) (ft i)).coeff (ν - (ℓ : ℕ)) *
                        u (finProdFinEquiv (i, ℓ))
                    else 0) := by
              intro u ν
              rw [map_sum, coeff_finset_sum']
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_mul, mul_comm (lastVarEquiv L (n + 1) (reassemble u i))]
              dsimp [reassemble]
              rw [AlgEquiv.apply_symm_apply, Finset.mul_sum, coeff_finset_sum']
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              rw [← mul_assoc, mul_comm (lastVarEquiv L (n + 1) (ft i)) _, mul_assoc,
                Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
              split_ifs <;> ring
            have hiff : ∀ u : Fin ((s' + 1) * D) → A,
                M'.mulVec u = b' ↔ ∑ i, reassemble u i * ft i = p' := by
              intro u
              constructor
              · intro hu
                apply (lastVarEquiv L (n + 1)).injective
                ext ν : 2
                rw [hcoeff_reassemble]
                by_cases hν : ν < 2 * D
                · have hrow := congr_fun hu ⟨ν, hν⟩
                  rw [Matrix.mulVec, dotProduct] at hrow
                  have hsum_prod : (∑ q : Fin ((s' + 1) * D), M' ⟨ν, hν⟩ q * u q) =
                      ∑ i : Fin (s' + 1), ∑ ℓ : Fin D,
                        M' ⟨ν, hν⟩ (finProdFinEquiv (i, ℓ)) * u (finProdFinEquiv (i, ℓ)) := by
                    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
                  rw [hsum_prod] at hrow
                  dsimp only [M', b'] at hrow
                  simp only [Equiv.symm_apply_apply, ite_mul, zero_mul] at hrow
                  exact hrow
                · have hν_ge : 2 * D ≤ ν := Nat.le_of_not_lt hν
                  have hRHS : (lastVarEquiv L (n + 1) p').coeff ν = 0 := by
                    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
                    have := hp'_spec.2.1
                    omega
                  rw [hRHS, Finset.sum_eq_zero]
                  intro i _
                  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
                  split_ifs with hℓ
                  · have hdegM : (lastVarEquiv L (n + 1) (ft i)).natDegree ≤ D :=
                      (natDegree_lastVarEquiv_le _).trans (hft_deg i)
                    have hℓlt : (ℓ : ℕ) < D := ℓ.isLt
                    have hlt : D < ν - (ℓ : ℕ) := by omega
                    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegM.trans_lt hlt), zero_mul]
                  · rfl
              · intro hp_eq
                refine funext fun ν ↦ ?_
                rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
                  Fintype.sum_prod_type]
                have hν := congr_arg (fun z ↦ (lastVarEquiv L (n + 1) z).coeff (ν : ℕ)) hp_eq
                rw [hcoeff_reassemble] at hν
                dsimp only [M', b']
                simp only [Equiv.symm_apply_apply, ite_mul, zero_mul]
                exact hν
            let uhat : Fin ((s' + 1) * D) → A := fun q ↦
              let i := (finProdFinEquiv.symm q).fst
              let ℓ := (finProdFinEquiv.symm q).snd
              (lastVarEquiv L (n + 1) (qhat' i)).coeff (ℓ : ℕ)
            have hreassemble_uhat : reassemble uhat = qhat' := by
              refine funext fun i ↦ ?_
              apply (lastVarEquiv L (n + 1)).injective
              dsimp [reassemble]
              rw [AlgEquiv.apply_symm_apply]
              have hnat : (lastVarEquiv L (n + 1) (qhat' i)).natDegree < D := by
                have := hqhat'_nat i
                omega
              dsimp only [uhat]
              simp only [Equiv.symm_apply_apply]
              rw [Fin.sum_univ_eq_sum_range (fun ℓ : ℕ ↦
                Polynomial.C ((lastVarEquiv L (n + 1) (qhat' i)).coeff ℓ) * Polynomial.X ^ ℓ)]
              simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
              exact ((lastVarEquiv L (n + 1) (qhat' i)).as_sum_range' D hnat).symm
            have huhat_sol : M'.mulVec uhat = b' := (hiff uhat).mpr (by
              rw [hreassemble_uhat, hqhat'_eq])
            obtain ⟨ustar, hustar_sol, hustar_deg⟩ :=
              exists_mulVec_totalDegree_le_linearSystemBound (Nat.succ_pos n) hD hM'_deg hb'_deg
                ⟨uhat, huhat_sol⟩
            let r' := (M'.map (algebraMap A (FractionRing A))).rank
            have hr'_le : r' ≤ 2 * D := by
              calc
                r' ≤ Fintype.card (Fin (2 * D)) := Matrix.rank_le_card_height _
                _ = 2 * D := Fintype.card_fin _
            let B' := linearSystemBound (n + 1) (2 * D) D D'
            have hustar_deg' : ∀ q, (ustar q).totalDegree ≤ B' := fun q ↦
              (hustar_deg q).trans (linearSystemBound_mono hr'_le le_rfl le_rfl)
            let qstar : Fin (s' + 1) → RL := reassemble ustar
            have hqstar_eq : ∑ i, qstar i * ft i = p' := (hiff ustar).mp hustar_sol
            have hqstar_deg : ∀ i, (qstar i).totalDegree ≤ B' + (D - 1) := by
              intro i
              let Pi : Polynomial A :=
                ∑ ℓ : Fin D, Polynomial.C (ustar (finProdFinEquiv (i, ℓ))) *
                  Polynomial.X ^ (ℓ : ℕ)
              have hPi_nat : Pi.natDegree ≤ D - 1 := by
                refine (Polynomial.natDegree_sum_le Finset.univ _).trans
                  (Finset.sup_le fun ℓ _ ↦ ?_)
                dsimp only [Function.comp_apply]
                refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
                refine (Polynomial.natDegree_X_pow_le _).trans ?_
                exact Nat.le_pred_of_lt ℓ.isLt
              refine totalDegree_lastVarEquiv_symm_le hPi_nat fun ν hν ↦ ?_
              have hν_lt : ν < D := by omega
              have hcoeff : Pi.coeff ν = ustar (finProdFinEquiv (i, ⟨ν, hν_lt⟩)) := by
                dsimp [Pi]
                rw [coeff_finset_sum', Finset.sum_eq_single ⟨ν, hν_lt⟩]
                · simp
                · intro ℓ _ hne
                  have hne_val : (ℓ : ℕ) ≠ ν := fun h ↦ hne (Fin.ext h)
                  simp [hne_val.symm]
                · intro hnot; exact (hnot (Finset.mem_univ _)).elim
              rw [hcoeff]
              exact hustar_deg' _
            let qbar : Fin (s' + 1) → RL := fun i ↦
              if i = i₀ then C c⁻¹ * (q₀ + qstar i₀) else qstar i
            have hqbar_eq : pt = ∑ i, qbar i * Φ (fL i) := by
              rw [hp'_spec.1, ← hqstar_eq,
                ← Finset.add_sum_erase Finset.univ (fun i ↦ qstar i * ft i) (Finset.mem_univ i₀),
                ← Finset.add_sum_erase Finset.univ (fun i ↦ qbar i * Φ (fL i))
                  (Finset.mem_univ i₀)]
              have hfti₀ : ft i₀ = ft₁ := by simp [ft]
              have hqbi₀ : qbar i₀ = C c⁻¹ * (q₀ + qstar i₀) := by simp [qbar]
              have hsum_eq : (∑ i ∈ Finset.univ.erase i₀, qbar i * Φ (fL i)) =
                  ∑ i ∈ Finset.univ.erase i₀, qstar i * ft i := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
                dsimp [qbar, ft]
                rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
                  ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
              rw [hsum_eq, hqbi₀, hfti₀]
              dsimp [ft₁]
              ring
            have hB_bound : B' + D - 1 ≤ B := by
              dsimp [B', B]
              exact linearSystemBound_pred_add_sub_one_le (by omega : 2 ≤ n + 2) hD D'
            have hqbar_deg : ∀ i, (qbar i).totalDegree ≤ B := fun i ↦ by
              dsimp [qbar]
              split_ifs
              · refine (totalDegree_mul _ _).trans ?_
                rw [totalDegree_C, zero_add]
                refine (totalDegree_add _ _).trans (max_le ?_ ?_)
                · have hB'_ge : D' + 2 * D * D ≤ B' :=
                    add_mul_le_linearSystemBound (Nat.succ_pos n) (2 * D) D D'
                  have h1 : D' ≤ B' + D - 1 := by omega
                  exact hq₀_deg.trans (h1.trans hB_bound)
                · exact (hqstar_deg i₀).trans (by omega)
              · exact (hqstar_deg i).trans (by omega)
            refine ⟨fun i ↦ Φ.symm (qbar i), ?_, fun i ↦ ?_⟩
            · refine funext fun j ↦ ?_
              fin_cases j
              simp only [Matrix.mulVec, dotProduct, Function.comp_apply, M0, b0]
              have hinv := congr_arg Φ.symm hqbar_eq
              have hpt_inv : Φ.symm pt = pL := by dsimp [pt]; simp
              rw [hpt_inv, map_sum] at hinv
              change ∑ i, ι (f i) * Φ.symm (qbar i) = pL
              rw [hinv]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_mul, AlgEquiv.symm_apply_apply]
              ring
            · have hdeg := hΦ_deg (Φ.symm (qbar i))
              rw [AlgEquiv.apply_symm_apply] at hdeg
              rw [← hdeg]
              exact hqbar_deg i
  · rintro ⟨q, rfl, _⟩
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ (q i) (Ideal.subset_span ⟨i, rfl⟩)

/-- **Hermann–Seidenberg effective degree bound for polynomial ideal membership**:
for a field `K`, `k ≥ 1`, `D ≥ 1`, `f : Fin s → MvPolynomial (Fin k) K` with
`(f i).totalDegree ≤ D`, and `p.totalDegree ≤ D'`, `p ∈ Ideal.span (Set.range f)` if and only if
`p = ∑ i, q i * f i` with `(q i).totalDegree ≤ D' + 2 * (s * D) ^ (2 ^ (k - 1))`. -/
theorem mem_ideal_span_iff_exists_totalDegree_le {K : Type*} [Field K]
    {k D s D' : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    {f : Fin s → MvPolynomial (Fin k) K} (hf : ∀ i, (f i).totalDegree ≤ D)
    {p : MvPolynomial (Fin k) K} (hp : p.totalDegree ≤ D') :
    p ∈ Ideal.span (Set.range f) ↔
      ∃ q : Fin s → MvPolynomial (Fin k) K,
        p = ∑ i, q i * f i ∧ ∀ i, (q i).totalDegree ≤ D' + 2 * (s * D) ^ (2 ^ (k - 1)) := by
  constructor
  · intro hp_mem
    cases s with
    | zero =>
      have hrange : Set.range f = ∅ := Set.range_eq_empty f
      rw [hrange, Ideal.span_empty, Ideal.mem_bot] at hp_mem
      refine ⟨Fin.elim0, ?_, fun i ↦ Fin.elim0 i⟩
      simp [hp_mem]
    | succ s' =>
      cases s' with
      | zero =>
        have hrange : Set.range f = ({f 0} : Set (MvPolynomial (Fin k) K)) := by
          ext x; constructor
          · rintro ⟨i, rfl⟩; fin_cases i; rfl
          · rintro rfl; exact ⟨0, rfl⟩
        rw [hrange] at hp_mem
        obtain ⟨q₀, hq₀, hdeg⟩ :=
          (mem_ideal_span_singleton_iff_exists_totalDegree_le hp).mp hp_mem
        refine ⟨fun _ ↦ q₀, ?_, fun _ ↦ hdeg.trans (Nat.le_add_right _ _)⟩
        simp [hq₀]
      | succ s'' =>
        obtain ⟨q, hq, hdeg⟩ :=
          (mem_ideal_span_iff_exists_totalDegree_le_two hk hD hf hp).mp hp_mem
        refine ⟨q, hq, fun i ↦ (hdeg i).trans ?_⟩
        gcongr
        omega
  · rintro ⟨q, rfl, _⟩
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ (q i) (Ideal.subset_span ⟨i, rfl⟩)

end IdealMembership

/-! ### 2. Generator-Count-Independent Bound via a Basis of the Linear Span -/

section SpanBasis

private noncomputable def finDegBoundedExponents : ∀ k : ℕ, ℕ → Finset (Fin k →₀ ℕ)
  | 0, _ => {0}
  | k + 1, D =>
    (Finset.range (D + 1)).biUnion fun j ↦
      (finDegBoundedExponents k (D - j)).map
        ⟨fun β ↦ Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i ↦ β i) j), fun β₁ β₂ h ↦ by
          ext i
          have := congr_arg (fun e : Fin (k + 1) →₀ ℕ ↦ e i.castSucc) h
          simpa using this⟩

private lemma finDegBoundedExponents_card_le (k D : ℕ) :
    (finDegBoundedExponents k D).card ≤ (D + k).choose k := by
  induction k generalizing D with
  | zero => simp [finDegBoundedExponents]
  | succ k ih =>
    rw [finDegBoundedExponents]
    refine (Finset.card_biUnion_le).trans ?_
    have hsum : (∑ j ∈ Finset.range (D + 1), (D - j + k).choose k) ≤
        (D + (k + 1)).choose (k + 1) := by
      have hrev : ∑ j ∈ Finset.range (D + 1), (D - j + k).choose k =
          ∑ m ∈ Finset.range (D + 1), (m + k).choose k := by
        rw [← Finset.sum_range_reflect (fun j ↦ (j + k).choose k) (D + 1)]
        refine Finset.sum_congr rfl fun j _ ↦ rfl
      have hsum' : ∀ D' : ℕ, (∑ m ∈ Finset.range (D' + 1), (m + k).choose k) ≤
          (D' + (k + 1)).choose (k + 1) := by
        intro D'
        induction D' with
        | zero => simp
        | succ d ihd =>
          rw [Finset.sum_range_succ]
          calc
            (∑ x ∈ Finset.range (d + 1), (x + k).choose k) + (d + 1 + k).choose k
                ≤ (d + (k + 1)).choose (k + 1) + (d + (k + 1)).choose k := by
              refine Nat.add_le_add ihd ?_
              rw [Nat.add_right_comm d 1 k, Nat.add_assoc d k 1]
            _ = (d + 1 + (k + 1)).choose (k + 1) := by
              rw [Nat.add_right_comm d 1 (k + 1), Nat.choose_succ_succ, add_comm]
      rw [hrev]
      exact hsum' D
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hsum
    rw [Finset.card_map]
    exact ih (D - j)

private lemma mem_finDegBoundedExponents_iff {k D : ℕ} (e : Fin k →₀ ℕ) :
    e ∈ finDegBoundedExponents k D ↔ e.sum (fun _ n ↦ n) ≤ D := by
  induction k generalizing D with
  | zero =>
    have he : e = 0 := Subsingleton.elim e 0
    subst he
    simp [finDegBoundedExponents]
  | succ k ih =>
    rw [finDegBoundedExponents, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, he⟩
      rw [Finset.mem_range] at hj
      rw [Finset.mem_map] at he
      obtain ⟨β, hβ, rfl⟩ := he
      rw [ih] at hβ
      change (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i ↦ β i) j)).sum (fun _ n ↦ n) ≤ D
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last]
      rw [← Finsupp.sum_fintype β (fun _ n ↦ n) (fun _ ↦ rfl)]
      omega
    · intro hle
      let j := e (Fin.last k)
      let β : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin k ↦ e i.castSucc)
      have he_sum : e.sum (fun _ n ↦ n) = β.sum (fun _ n ↦ n) + j := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc,
          Finsupp.sum_fintype β (fun _ n ↦ n) (fun _ ↦ rfl)]
        simp [β, j]
      refine ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_map.mpr ⟨β, (ih β).mpr (by omega), ?_⟩⟩
      ext i
      change (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i ↦ β i) j)) i = e i
      rw [Finsupp.equivFunOnFinite_symm_apply_apply]
      refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> simp [β, j]

/-- The `K`-vector space `MvPolynomial.restrictTotalDegree (Fin k) K D` of polynomials of total
degree at most `D` has dimension at most `(D + k).choose k`. -/
theorem finrank_restrictTotalDegree_le (K : Type*) [Field K] (k D : ℕ) :
    Module.finrank K (MvPolynomial.restrictTotalDegree (Fin k) K D) ≤ (D + k).choose k := by
  classical
  let V := MvPolynomial.restrictTotalDegree (Fin k) K D
  let v : finDegBoundedExponents k D → V := fun ⟨e, he⟩ ↦
    ⟨monomial e (1 : K), by
      rw [MvPolynomial.mem_restrictTotalDegree]
      refine Finset.sup_le fun a ha ↦ ?_
      have ha_eq : a = e := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp ha)
          (by rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim])
      rw [ha_eq]
      exact (mem_finDegBoundedExponents_iff e).mp he⟩
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p, hp⟩ _
    rw [MvPolynomial.mem_restrictTotalDegree] at hp
    have hp_sum : (⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp⟩ : V) =
        ∑ e ∈ p.support.attach,
          (p.coeff e.1) •
            v ⟨e.1, (mem_finDegBoundedExponents_iff e.1).mpr
              ((Finset.le_sup (f := fun s : Fin k →₀ ℕ ↦ s.sum fun _ n ↦ n) e.2).trans hp)⟩ := by
      have hcoe_sum : ∀ (s : Finset {x // x ∈ p.support})
          (g : {x // x ∈ p.support} → V),
          ((∑ x ∈ s, g x : V) : MvPolynomial (Fin k) K) =
            ∑ x ∈ s, (g x : MvPolynomial (Fin k) K) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, ih]
      apply Subtype.ext
      change p = _
      rw [hcoe_sum]
      simp only [Submodule.coe_smul, v]
      rw [Finset.sum_attach (f := fun e ↦ p.coeff e • monomial e (1 : K))]
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [smul_monomial, smul_eq_mul]
    have hmem : (⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp⟩ : V) ∈
        Submodule.span K (Set.range v) := by
      rw [hp_sum]
      refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨e.1, (mem_finDegBoundedExponents_iff e.1).mpr
        ((Finset.le_sup (f := fun s : Fin k →₀ ℕ ↦ s.sum fun _ n ↦ n) e.2).trans hp)⟩, rfl⟩
    exact hmem
  calc
    Module.finrank K V = Module.finrank K (Submodule.span K (Set.range v)) := by
      rw [hspan, finrank_top]
    _ ≤ (Set.range v).toFinset.card := finrank_span_le_card (Set.range v)
    _ ≤ (finDegBoundedExponents k D).card := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    _ ≤ (D + k).choose k := finDegBoundedExponents_card_le k D

/-- **Generator-count-independent Hermann–Seidenberg bound via a basis of the linear span**:
if `b : Basis (Fin r) K (Submodule.span K (Set.range f))` is any `K`-basis of the linear span of
`f_1, ..., f_s` (each of degree `≤ D`), then `r ≤ (D + k).choose k`, and
`p ∈ Ideal.span (Set.range f)` if and only if `p = ∑ i, q i * f i` with
`(q i).totalDegree ≤ D' + 2 * ((D + k).choose k * D) ^ (2 ^ (k - 1))`
(and even `D' + 2 * (2 * D) ^ (2 ^ (k - 1))`). -/
theorem mem_ideal_span_iff_exists_totalDegree_le_choose {K : Type*} [Field K]
    {k D s D' r : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    {f : Fin s → MvPolynomial (Fin k) K} (hf : ∀ i, (f i).totalDegree ≤ D)
    {p : MvPolynomial (Fin k) K} (hp : p.totalDegree ≤ D')
    (b : Module.Basis (Fin r) K (Submodule.span K (Set.range f))) :
    r ≤ (D + k).choose k ∧
      (p ∈ Ideal.span (Set.range f) ↔
        ∃ q : Fin s → MvPolynomial (Fin k) K,
          p = ∑ i, q i * f i ∧
          (∀ i, (q i).totalDegree ≤ D' + 2 * ((D + k).choose k * D) ^ (2 ^ (k - 1))) ∧
          (∀ i, (q i).totalDegree ≤ D' + 2 * (2 * D) ^ (2 ^ (k - 1)))) := by
  have hle_sub : Submodule.span K (Set.range f) ≤ MvPolynomial.restrictTotalDegree (Fin k) K D := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change f i ∈ MvPolynomial.restrictTotalDegree (Fin k) K D
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact hf i
  have hr_le : r ≤ (D + k).choose k := by
    calc
      r = Module.finrank K (Submodule.span K (Set.range f)) :=
        ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin r)).symm
      _ ≤ Module.finrank K (MvPolynomial.restrictTotalDegree (Fin k) K D) :=
        Submodule.finrank_mono hle_sub
      _ ≤ (D + k).choose k := finrank_restrictTotalDegree_le K k D
  refine ⟨hr_le, ?_⟩
  constructor
  · intro hp_mem
    obtain ⟨q, hq, hdeg2⟩ :=
      (mem_ideal_span_iff_exists_totalDegree_le_two hk hD hf hp).mp hp_mem
    have h2_le : 2 ≤ (D + k).choose k := by
      have hk1 : k ≤ D + k := Nat.le_add_left k D
      have hch : (k + 1).choose k ≤ (D + k).choose k := by
        apply Nat.choose_le_choose
        omega
      rw [Nat.choose_succ_self_right] at hch
      omega
    refine ⟨q, hq, fun i ↦ (hdeg2 i).trans ?_, hdeg2⟩
    gcongr
  · rintro ⟨q, rfl, _⟩
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ (q i) (Ideal.subset_span ⟨i, rfl⟩)

/-- **Arbitrary generating sets**: for any (possibly infinite) subset
`S : Set (MvPolynomial (Fin k) K)` with `∀ g ∈ S, g.totalDegree ≤ D`, `p ∈ Ideal.span S` if and
only if there exist a finite subset `S₀ : Finset (MvPolynomial (Fin k) K)` with `↑S₀ ⊆ S` and
multipliers `q` such that `p = ∑ g ∈ S₀, q g * g` and each `(q g).totalDegree` is bounded by both
`D' + 2 * ((D + k).choose k * D) ^ (2 ^ (k - 1))` and `D' + 2 * (2 * D) ^ (2 ^ (k - 1))`. -/
theorem mem_ideal_span_set_iff_exists_totalDegree_le_choose {K : Type*} [Field K]
    {k D D' : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    {S : Set (MvPolynomial (Fin k) K)} (hS : ∀ g ∈ S, g.totalDegree ≤ D)
    {p : MvPolynomial (Fin k) K} (hp : p.totalDegree ≤ D') :
    p ∈ Ideal.span S ↔
      ∃ (S₀ : Finset (MvPolynomial (Fin k) K))
        (q : MvPolynomial (Fin k) K → MvPolynomial (Fin k) K),
        (↑S₀ ⊆ S) ∧ p = ∑ g ∈ S₀, q g * g ∧
        (∀ g ∈ S₀, (q g).totalDegree ≤ D' + 2 * ((D + k).choose k * D) ^ (2 ^ (k - 1))) ∧
        (∀ g ∈ S₀, (q g).totalDegree ≤ D' + 2 * (2 * D) ^ (2 ^ (k - 1))) := by
  classical
  constructor
  · intro hp_mem
    change p ∈ Submodule.span (MvPolynomial (Fin k) K) S at hp_mem
    rw [Submodule.mem_span_set] at hp_mem
    obtain ⟨c, hcS, hcsum⟩ := hp_mem
    let S₀ := c.support
    let f₀ : Fin S₀.card → MvPolynomial (Fin k) K := fun i ↦ (S₀.equivFin.symm i).1
    have hf₀ : ∀ i, (f₀ i).totalDegree ≤ D := fun i ↦
      hS (f₀ i) (hcS (S₀.equivFin.symm i).2)
    have hp_sub : p ∈ Ideal.span (Set.range f₀) := by
      change p ∈ Submodule.span (MvPolynomial (Fin k) K) (Set.range f₀)
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i ↦ c (f₀ i), ?_⟩
      calc
        ∑ i : Fin S₀.card, c (f₀ i) • f₀ i =
            ∑ g : S₀, c g.1 • g.1 := by
          rw [← Equiv.sum_comp S₀.equivFin.symm]
        _ = ∑ g ∈ S₀, c g • g := Finset.sum_coe_sort S₀ (fun g ↦ c g • g)
        _ = p := hcsum
    obtain ⟨q₀, hq₀_eq, hq₀_deg⟩ :=
      (mem_ideal_span_iff_exists_totalDegree_le_two hk hD hf₀ hp).mp hp_sub
    let q : MvPolynomial (Fin k) K → MvPolynomial (Fin k) K := fun g ↦
      if hg : g ∈ S₀ then q₀ (S₀.equivFin ⟨g, hg⟩) else 0
    have h2_le : 2 ≤ (D + k).choose k := by
      have hk1 : k ≤ D + k := Nat.le_add_left k D
      have hch : (k + 1).choose k ≤ (D + k).choose k := Nat.choose_le_choose k (by omega)
      rw [Nat.choose_succ_self_right] at hch
      omega
    refine ⟨S₀, q, hcS, ?_, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · rw [hq₀_eq, ← Finset.sum_coe_sort S₀ (fun g ↦ q g * g),
        ← Equiv.sum_comp S₀.equivFin.symm]
      refine Fintype.sum_congr _ _ fun i ↦ ?_
      dsimp [q, f₀]
      split_ifs with h
      · rw [Equiv.apply_symm_apply]
      · exact (h (S₀.equivFin.symm i).2).elim
    · dsimp [q]
      split_ifs
      refine (hq₀_deg _).trans ?_
      gcongr
    · dsimp [q]
      split_ifs
      exact hq₀_deg _
  · rintro ⟨S₀, q, hS₀, rfl, _⟩
    exact Ideal.sum_mem _ fun g hg ↦ Ideal.mul_mem_left _ (q g) (Ideal.subset_span (hS₀ hg))

end SpanBasis

/-! ### 3. Joint-Hypothesis Non-Vacuity Witness -/

section NonVacuity

example :
    ∃ (f : Fin 2 → MvPolynomial (Fin 2) ℚ) (p : MvPolynomial (Fin 2) ℚ)
      (q : Fin 2 → MvPolynomial (Fin 2) ℚ),
      (∀ i, (f i).totalDegree ≤ 1) ∧ p.totalDegree ≤ 1 ∧
      p ∈ Ideal.span (Set.range f) ∧
      p = ∑ i, q i * f i ∧ ∀ i, (q i).totalDegree ≤ 1 + 2 * (2 * 1) ^ (2 ^ (2 - 1)) := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0, X 1]
  let p : MvPolynomial (Fin 2) ℚ := X 0 + X 1
  have hf : ∀ i, (f i).totalDegree ≤ 1 := fun i ↦ by fin_cases i <;> simp [f, totalDegree_X]
  have hp : p.totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))
  have hmem : p ∈ Ideal.span (Set.range f) := by
    have h1 : (X 0 : MvPolynomial (Fin 2) ℚ) = f 0 := rfl
    have h2 : (X 1 : MvPolynomial (Fin 2) ℚ) = f 1 := rfl
    rw [show p = f 0 + f 1 by rfl]
    exact Ideal.add_mem _ (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
  obtain ⟨q, hq, hdeg⟩ :=
    (mem_ideal_span_iff_exists_totalDegree_le_two (k := 2) (D := 1) (s := 2) (D' := 1)
      (by decide) (by decide) hf hp).mp hmem
  exact ⟨f, p, q, hf, hp, hmem, hq, hdeg⟩

end NonVacuity

end PaperLib.RingTheory.MvPolynomial
