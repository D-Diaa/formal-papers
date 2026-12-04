module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.NumberTheory.NumberField.RegularSpecialization

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Chebyshev
import PaperLib.FieldTheory.Galois.BertiniNoether
import PaperLib.FieldTheory.Galois.BivariateSpecialization
import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import PaperLib.NumberTheory.FunctionField.ReductionChebotarev

/-!
# Cohen's Quantitative Hilbert Irreducibility Thin-Set Bound

This module gives an unconditional proof of S. D. Cohen's (1981) quantitative Hilbert
irreducibility thin-set bound for every integral monic regular Galois model `f : (ℤ[X])[X]` for
a group `G` over `ℚ`:

1. **Montgomery Large-Sieve `√T log T` Bound (`PaperLib.large_sieve_sqrt_log_bound`)**:
   if a set `S : Set ℕ` avoids at least `c * p` residue classes modulo every prime `p ≥ p₀`
   (with `0 < c < 1`), then combining `LargeSieve.montgomery_arithmetic_large_sieve` at
   `Q = Nat.sqrt T` with Chebyshev's lower bound `Chebyshev.pi_ge_of_four_le` gives a constant
   `C > 0` such that `|{t ∈ [1, T] : t ∈ S}| ≤ C * √T * log T` for all `T ≥ 2`.
2. **Factor-Resolvent Sieving and Main Theorem
   (`PaperLib.HasCohenThinSetBound`, `PaperLib.cohen_thin_set_bound_of_isRegularGaloisModel`)**:
   using `PaperLib.exists_regularGaloisModel_primitiveData`, any failure of Galois
   specialization outside the finitely many roots of `D_bad(t₀) = 0` forces `g(t₀, X)` to admit
   a monic integral factor corresponding to a proper nonempty subset `I ⊊ Gal(L₀ / RatFunc ℚ)`.
   This forces an integer root of an absolutely irreducible factor-resolvent `H_I : (ℤ[X])[Y]`
   of degree `≥ 2`. Combining Bertini–Noether good reduction
   (`PaperLib.bertini_noether_exists_bound`), the uniform function-field Chebotarev lower bound
   (`PaperLib.card_rootless_mod_p_ge`), and the large sieve bounds each subset's positive and
   negative exceptional parameters by `O_I(√T log T)`, and summing over all finitely many proper
   nonempty subsets `I` yields `PaperLib.HasCohenThinSetBound f G`.

## Main definitions

* `PaperLib.HasCohenThinSetBound`

## Main results

* `PaperLib.large_sieve_sqrt_log_bound`
* `PaperLib.hasCohenThinSetBound_def`
* `PaperLib.cohen_thin_set_bound_of_isRegularGaloisModel`

## References

* S. D. Cohen (1981), "The Distribution of Galois Groups and Hilbert's Irreducibility Theorem",
  *Proc. London Math. Soc.* (3) **43**, no. 2, 227–250 (DOI: `10.1112/plms/s3-43.2.227`);
* J.-P. Serre (1997), *Lectures on the Mordell–Weil Theorem*, 3rd ed., Aspects of Mathematics
  **E15**, Vieweg, Ch. 13 (§13.1) (DOI: `10.1007/978-3-663-10632-6`);
* H. L. Montgomery (1968), "A note on the large sieve", *J. London Math. Soc.* **43**, 93–98
  (DOI: `10.1112/jlms/s1-43.1.93`).
-/

public section

open Finset Polynomial
open scoped BigOperators IntermediateField

namespace PaperLib

/-! ### 1. Montgomery Large-Sieve `√T log T` Bound -/

section LargeSieveBound

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']
    ring
  have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  linarith

/-- **Large-sieve `√T log T` bound**: if a set `S : Set ℕ` avoids at least `c * p`
residue classes modulo `p` for every prime `p ≥ p₀` (with `0 < c < 1`), then there exists
`C > 0` such that for all `T ≥ 2`, `|{t ∈ [1, T] : t ∈ S}| ≤ C * √T * log T`. -/
theorem large_sieve_sqrt_log_bound (S : Set ℕ) (p₀ : ℕ) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (havoid : ∀ p : ℕ, p.Prime → p₀ ≤ p →
      c * (p : ℝ) ≤ (({a : ZMod p | ∀ t ∈ S, (t : ZMod p) ≠ a}).ncard : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 2 ≤ T →
      let _ : DecidablePred (· ∈ S) := Classical.decPred _
      (((Finset.Icc 1 T).filter (fun t : ℕ ↦ t ∈ S)).card : ℝ) ≤
        C * Real.sqrt T * Real.log T := by
  classical
  let p₁ : ℕ := max p₀ (max 4 (Nat.ceil (2 / c) + 1))
  have hp₁_p₀ : p₀ ≤ p₁ := le_max_left _ _
  have hp₁_4 : 4 ≤ p₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hp₁_c : 2 / c ≤ (p₁ : ℝ) := by
    have h1 : Nat.ceil (2 / c) ≤ p₁ :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact (Nat.le_ceil (2 / c)).trans (by exact_mod_cast h1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Q₀ : ℕ := max p₁ (Nat.ceil ((4 * (p₁ : ℝ) / Real.log 2) ^ 2) + 1)
  have hQ₀_p₁ : p₁ ≤ Q₀ := le_max_left _ _
  have hQ₀_4 : 4 ≤ Q₀ := hp₁_4.trans hQ₀_p₁
  let T₀ : ℕ := max 16 (Q₀ ^ 2)
  let C_small : ℝ := (T₀ : ℝ) / (Real.sqrt 2 * Real.log 2)
  let C_big : ℝ := ((1 + Real.pi) * 8) / (c * Real.log 2)
  let C : ℝ := max C_small C_big + 1
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ max C_small C_big := le_trans (by positivity) (le_max_right _ _)
    linarith
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  dsimp only
  have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hsqrtT_ge : Real.sqrt 2 ≤ Real.sqrt (T : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hT)
  by_cases hT_lt : T < T₀
  · have hcard_le :
        (((Finset.Icc 1 T).filter (fun t : ℕ ↦ t ∈ S)).card : ℝ) ≤ (T₀ : ℝ) := by
      have h1 : ((Finset.Icc 1 T).filter (fun t : ℕ ↦ t ∈ S)).card ≤ T := by
        calc ((Finset.Icc 1 T).filter (fun t : ℕ ↦ t ∈ S)).card
            ≤ (Finset.Icc 1 T).card := Finset.card_filter_le _ _
          _ = T := by simp
      exact_mod_cast h1.trans hT_lt.le
    have hden_le : Real.sqrt 2 * Real.log 2 ≤ Real.sqrt (T : ℝ) * Real.log (T : ℝ) :=
      mul_le_mul hsqrtT_ge hlogT_ge hlog2_pos.le (Real.sqrt_nonneg _)
    have hC_ge : C_small ≤ C := (le_max_left _ _).trans (by linarith)
    calc (((Finset.Icc 1 T).filter (fun t : ℕ ↦ t ∈ S)).card : ℝ)
        ≤ (T₀ : ℝ) := hcard_le
      _ = C_small * (Real.sqrt 2 * Real.log 2) := by
          dsimp [C_small]
          field_simp [hsqrt2_pos.ne', hlog2_pos.ne']
      _ ≤ C_small * (Real.sqrt (T : ℝ) * Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ ≤ C * (Real.sqrt (T : ℝ) * Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge
            (mul_nonneg (Real.sqrt_nonneg _) (hlog2_pos.le.trans hlogT_ge))
      _ = C * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by ring
  -- Large T ≥ T₀: apply Montgomery's arithmetic large sieve at Q = Nat.sqrt T
  push Not at hT_lt
  let Q : ℕ := Nat.sqrt T
  have hQ_ge_Q₀ : Q₀ ≤ Q := by
    have h1 : Q₀ ^ 2 ≤ T := le_trans (le_max_right _ _) hT_lt
    exact Nat.le_sqrt.mpr (by simpa [sq] using h1)
  have hQ_ge_4 : 4 ≤ Q := hQ₀_4.trans hQ_ge_Q₀
  have hQ_ge_1 : 1 ≤ Q := by omega
  have hQ_sq_le : (Q : ℝ) ^ 2 ≤ (T : ℝ) := by
    have h1 : Q * Q ≤ T := Nat.sqrt_le T
    exact_mod_cast (by simpa [sq] using h1 : Q ^ 2 ≤ T)
  have hQ_ge_half_sqrt : Real.sqrt (T : ℝ) / 2 ≤ (Q : ℝ) := by
    have hlt : T < (Q + 1) * (Q + 1) := Nat.lt_succ_sqrt T
    have hltR : (T : ℝ) < ((Q : ℝ) + 1) ^ 2 := by
      exact_mod_cast (by simpa [sq] using hlt : T < (Q + 1) ^ 2)
    have hsqrt_le : Real.sqrt (T : ℝ) ≤ (Q : ℝ) + 1 := by
      have h1 := Real.sqrt_le_sqrt hltR.le
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge_1
    linarith
  let A_nat : Finset ℕ := (Finset.Icc 1 T).filter (fun t : ℕ ↦ t ∈ S)
  let A : Finset ℤ := A_nat.image (fun t : ℕ ↦ (t : ℤ))
  have hcard_A : A.card = A_nat.card :=
    Finset.card_image_of_injective A_nat Nat.cast_injective
  let ω : ℕ → ℕ := fun p ↦ if p₁ ≤ p then Nat.floor (c * (p : ℝ)) else 0
  have hω_lt : ∀ p : ℕ, p.Prime → ω p < p := fun p hp ↦ by
    dsimp [ω]
    split_ifs with hge
    · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hlt : c * (p : ℝ) < (p : ℝ) := by nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hlt
    · exact hp.pos
  have hSifted : LargeSieve.IsSiftedUpTo 0 T Q ω A := by
    rw [LargeSieve.isSiftedUpTo_iff]
    refine ⟨?_, ?_⟩
    · intro n hn
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
      have htI := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro p _ hp
      refine ⟨hω_lt p hp, ?_⟩
      dsimp [ω]
      split_ifs with hge
      · have h_av : c * (p : ℝ) ≤
            (({a : ZMod p | ∀ t ∈ S, (t : ZMod p) ≠ a}).ncard : ℝ) :=
          havoid p hp (hp₁_p₀.trans hge)
        have hsub : {a : ZMod p | ∀ t ∈ S, (t : ZMod p) ≠ a} ⊆
            {a : ZMod p | ∀ n ∈ A, (n : ZMod p) ≠ a} := by
          intro a ha n hn
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
          have htS : t ∈ S := (Finset.mem_filter.mp ht).2
          simpa using ha t htS
        have hfin : ({a : ZMod p | ∀ n ∈ A, (n : ZMod p) ≠ a}).Finite := by
          have : NeZero p := ⟨hp.ne_zero⟩
          exact Set.toFinite _
        have hle_ncard : ({a : ZMod p | ∀ t ∈ S, (t : ZMod p) ≠ a}).ncard ≤
            Nat.card {h : ZMod p // ∀ n ∈ A, (n : ZMod p) ≠ h} := by
          change _ ≤ ({a : ZMod p | ∀ n ∈ A, (n : ZMod p) ≠ a}).ncard
          exact Set.ncard_le_ncard hsub hfin
        have hfl_le : Nat.floor (c * (p : ℝ)) ≤
            ({a : ZMod p | ∀ t ∈ S, (t : ZMod p) ≠ a}).ncard :=
          Nat.floor_le_of_le h_av
        exact hfl_le.trans hle_ncard
      · exact Nat.zero_le _
  have hLS := LargeSieve.montgomery_arithmetic_large_sieve (by omega : 1 ≤ T) hQ_ge_1 hSifted
  let P_set : Finset ℕ := (Finset.Icc p₁ Q).filter Nat.Prime
  have hP_sub : P_set ⊆ (Finset.Icc 1 Q).filter Squarefree := by
    intro p hp
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    have hp1 := (Finset.mem_Icc.mp hpI).1
    have hpQ := (Finset.mem_Icc.mp hpI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpQ⟩, hpP.squarefree⟩
  have hdenom_ge_sum :
      ∑ p ∈ P_set, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) ≤
        LargeSieve.largeSieveDenom Q ω := by
    rw [LargeSieve.largeSieveDenom_def]
    have hnn : ∀ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        0 ≤ ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := fun q _ ↦ by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hlt : (ω p : ℝ) < (p : ℝ) := by exact_mod_cast hω_lt p hpP
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun q hq _ ↦ hnn q hq
    refine le_trans ?_ hsum_le
    refine le_of_eq (Finset.sum_congr rfl fun p hp ↦ ?_)
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    rw [hpP.primeFactors, Finset.prod_singleton]
  have hterm_ge : ∀ p ∈ P_set,
      c / 2 ≤ (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := fun p hp ↦ by
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    have hp_ge : p₁ ≤ p := (Finset.mem_Icc.mp hpI).1
    have hcp_ge2 : 2 ≤ c * (p : ℝ) := by
      have hp_R : (p₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      have h1 : (2 / c) ≤ (p : ℝ) := hp₁_c.trans hp_R
      have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at h2
    have hω_eq : ω p = Nat.floor (c * (p : ℝ)) := by simp only [ω, hp_ge, ↓reduceIte]
    have hω_ge : (c / 2) * (p : ℝ) ≤ (ω p : ℝ) := by
      rw [hω_eq]
      have hlt : c * (p : ℝ) - 1 < (Nat.floor (c * (p : ℝ)) : ℝ) :=
        Nat.sub_one_lt_floor (c * (p : ℝ))
      linarith
    have hden_pos : 0 < (p : ℝ) - (ω p : ℝ) := by
      have hlt : (ω p : ℝ) < (p : ℝ) := by exact_mod_cast hω_lt p hpP
      linarith
    have hden_le : (p : ℝ) - (ω p : ℝ) ≤ (p : ℝ) := by
      have hnn : (0 : ℝ) ≤ (ω p : ℝ) := Nat.cast_nonneg _
      linarith
    rw [le_div_iff₀ hden_pos]
    calc (c / 2) * ((p : ℝ) - (ω p : ℝ))
        ≤ (c / 2) * (p : ℝ) := mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ ≤ (ω p : ℝ) := hω_ge
  have hpi_ge : (Q : ℝ) * Real.log 2 / Real.log (Q : ℝ) ≤ (Nat.primeCounting Q : ℝ) :=
    Chebyshev.pi_ge_of_four_le hQ_ge_4
  have hpi_ge_2p₁ : 2 * (p₁ : ℝ) ≤ (Q : ℝ) * Real.log 2 / Real.log (Q : ℝ) := by
    have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge_1
    have hlogQ_pos : 0 < Real.log (Q : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < Q by omega))
    have hlogQ_le : Real.log (Q : ℝ) ≤ 2 * Real.sqrt (Q : ℝ) := log_le_two_mul_sqrt hQ_ge1
    have hQ_ge_sq : (4 * (p₁ : ℝ) / Real.log 2) ^ 2 ≤ (Q : ℝ) := by
      have h1 : Nat.ceil ((4 * (p₁ : ℝ) / Real.log 2) ^ 2) ≤ Q :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hQ_ge_Q₀)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hsqrtQ_ge : 4 * (p₁ : ℝ) / Real.log 2 ≤ Real.sqrt (Q : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hQ_ge_sq
      rwa [Real.sqrt_sq (by positivity)] at h1
    rw [le_div_iff₀ hlogQ_pos]
    have hQ_eq : (Q : ℝ) = Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ) :=
      (Real.mul_self_sqrt (by positivity)).symm
    have hstep : 4 * (p₁ : ℝ) ≤ Real.sqrt (Q : ℝ) * Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_right hsqrtQ_ge hlog2_pos.le
      rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at h1
    have hstep2 : 2 * (p₁ : ℝ) * (2 * Real.sqrt (Q : ℝ)) ≤ (Q : ℝ) * Real.log 2 := by
      calc 2 * (p₁ : ℝ) * (2 * Real.sqrt (Q : ℝ))
          = (4 * (p₁ : ℝ)) * Real.sqrt (Q : ℝ) := by ring
        _ ≤ (Real.sqrt (Q : ℝ) * Real.log 2) * Real.sqrt (Q : ℝ) :=
            mul_le_mul_of_nonneg_right hstep (Real.sqrt_nonneg _)
        _ = (Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ)) * Real.log 2 := by ring
        _ = (Q : ℝ) * Real.log 2 := by rw [← hQ_eq]
    have hstep3 :
        2 * (p₁ : ℝ) * Real.log (Q : ℝ) ≤ 2 * (p₁ : ℝ) * (2 * Real.sqrt (Q : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogQ_le (by positivity)
    exact hstep3.trans hstep2
  have hP_card_ge : (Nat.primeCounting Q : ℝ) - (p₁ : ℝ) ≤ (P_set.card : ℝ) := by
    have hpi_eq : Nat.primeCounting Q = ((Finset.range (Q + 1)).filter Nat.Prime).card := by
      simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hsplit : ((Finset.range (Q + 1)).filter Nat.Prime) ⊆
        (Finset.range p₁) ∪ P_set := by
      intro p hp
      obtain ⟨hpR, hpP⟩ := Finset.mem_filter.mp hp
      have hpQ : p ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpR)
      by_cases hlt : p < p₁
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpQ⟩, hpP⟩)
    have hcard_le : Nat.primeCounting Q ≤ p₁ + P_set.card := by
      rw [hpi_eq]
      calc ((Finset.range (Q + 1)).filter Nat.Prime).card
          ≤ ((Finset.range p₁) ∪ P_set).card := Finset.card_le_card hsplit
        _ ≤ (Finset.range p₁).card + P_set.card := Finset.card_union_le _ _
        _ = p₁ + P_set.card := by rw [Finset.card_range]
    have hR : (Nat.primeCounting Q : ℝ) ≤ (p₁ : ℝ) + (P_set.card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  have hP_card_ge2 :
      (Q : ℝ) * Real.log 2 / (2 * Real.log (Q : ℝ)) ≤ (P_set.card : ℝ) := by
    have hhalf :
        (Q : ℝ) * Real.log 2 / (2 * Real.log (Q : ℝ)) =
          ((Q : ℝ) * Real.log 2 / Real.log (Q : ℝ)) / 2 := by ring
    linarith
  have hlogQ_le_logT : Real.log (Q : ℝ) ≤ Real.log (T : ℝ) := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    have hQ_le_T : (Q : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sqrt_le_self T
    exact Real.log_le_log hQ_pos hQ_le_T
  have hlogQ_pos : 0 < Real.log (Q : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Q by omega))
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_of_lt_of_le hlog2_pos hlogT_ge
  have hdenom_ge :
      (c * Real.log 2 / 8) * Real.sqrt (T : ℝ) / Real.log (T : ℝ) ≤
        LargeSieve.largeSieveDenom Q ω := by
    have h1 : (P_set.card : ℝ) * (c / 2) ≤ LargeSieve.largeSieveDenom Q ω := by
      calc (P_set.card : ℝ) * (c / 2)
          = ∑ _p ∈ P_set, (c / 2) := by simp
        _ ≤ ∑ p ∈ P_set, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) :=
            Finset.sum_le_sum hterm_ge
        _ ≤ LargeSieve.largeSieveDenom Q ω := hdenom_ge_sum
    have h2 : (Q : ℝ) * Real.log 2 / (2 * Real.log (T : ℝ)) ≤ (P_set.card : ℝ) := by
      refine le_trans ?_ hP_card_ge2
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : (Real.sqrt (T : ℝ) / 2) * Real.log 2 / (2 * Real.log (T : ℝ)) ≤
        (Q : ℝ) * Real.log 2 / (2 * Real.log (T : ℝ)) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hQ_ge_half_sqrt hlog2_pos.le) (by positivity)
    have h4 :
        ((Real.sqrt (T : ℝ) / 2) * Real.log 2 / (2 * Real.log (T : ℝ))) * (c / 2) ≤
          LargeSieve.largeSieveDenom Q ω :=
      (mul_le_mul_of_nonneg_right (h3.trans h2) (by positivity)).trans h1
    have h5 :
        ((Real.sqrt (T : ℝ) / 2) * Real.log 2 / (2 * Real.log (T : ℝ))) * (c / 2) =
          (c * Real.log 2 / 8) * Real.sqrt (T : ℝ) / Real.log (T : ℝ) := by ring
    rwa [h5] at h4
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := lt_of_lt_of_le hsqrt2_pos hsqrtT_ge
  have hden_pos : 0 < (c * Real.log 2 / 8) * Real.sqrt (T : ℝ) / Real.log (T : ℝ) := by
    positivity
  have hnum_le : (Q : ℝ) ^ 2 + Real.pi * (T : ℝ) ≤ (1 + Real.pi) * (T : ℝ) := by linarith
  have hA_le_big : (A.card : ℝ) ≤ C_big * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by
    calc (A.card : ℝ)
        ≤ ((Q : ℝ) ^ 2 + Real.pi * (T : ℝ)) / LargeSieve.largeSieveDenom Q ω := hLS
      _ ≤ ((1 + Real.pi) * (T : ℝ)) /
            ((c * Real.log 2 / 8) * Real.sqrt (T : ℝ) / Real.log (T : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hdenom_ge
      _ = C_big * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by
          have hT_sq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg T)
          dsimp [C_big]
          field_simp [hc0.ne', hlog2_pos.ne', hsqrtT_pos.ne', hlogT_pos.ne']
          nlinarith [hT_sq]
  have hC_big_le : C_big ≤ C := (le_max_right _ _).trans (by linarith)
  rw [← hcard_A]
  exact hA_le_big.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_big_le hsqrtT_pos.le) hlogT_pos.le)

end LargeSieveBound

/-! ### 2. Cohen's Quantitative Thin-Set Bound -/

section CohenMain

/-- Cohen's quantitative Hilbert irreducibility thin-set bound: there exists `C > 0` such that
for every `T ≥ 2`, the number of integers `t₀ ∈ [-T, T]` at which `f` fails to have a
`G`-Galois specialization is at most `C * √T * log T`. -/
@[expose] def HasCohenThinSetBound (f : (ℤ[X])[X]) (G : Type*) [Group G] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 2 ≤ T →
    let _ : DecidablePred (fun t₀ : ℤ ↦ HasGaloisSpecialization f G t₀) :=
      Classical.decPred _
    (((Finset.Icc (-(T : ℤ)) T).filter
        (fun t₀ : ℤ ↦ ¬ HasGaloisSpecialization f G t₀)).card : ℝ) ≤
      C * Real.sqrt T * Real.log T

/-- Definitional unfolding of `PaperLib.HasCohenThinSetBound`. -/
theorem hasCohenThinSetBound_def (f : (ℤ[X])[X]) (G : Type*) [Group G] :
    HasCohenThinSetBound f G ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 2 ≤ T →
        let _ : DecidablePred (fun t₀ : ℤ ↦ HasGaloisSpecialization f G t₀) :=
          Classical.decPred _
        (((Finset.Icc (-(T : ℤ)) T).filter
            (fun t₀ : ℤ ↦ ¬ HasGaloisSpecialization f G t₀)).card : ℝ) ≤
          C * Real.sqrt T * Real.log T :=
  Iff.rfl

private lemma factorResolvent_avoids_mod_p
    {Gal₀ : Type*} [Fintype Gal₀]
    {g A_g B_g : (ℤ[X])[X]} {Δ_g D₁ : ℤ[X]} {P : Gal₀ → (ℤ[X])[X]}
    (hg_monic : g.Monic) (hN_ge2 : 2 ≤ g.natDegree) (hN_eq_card : g.natDegree = Fintype.card Gal₀)
    (hΔg_ne : Δ_g ≠ 0) (hbez_g : A_g * g + B_g * derivative g = C Δ_g) (hD₁_ne : D₁ ≠ 0)
    (hdvd_gProd : ∀ k : ℕ,
      g ∣ (C (D₁ ^ g.natDegree * g.coeff k) -
        (∏ σ : Gal₀, (C (C D₁) * X - C (P σ))).coeff k))
    {BN_g : ℕ} (hBg_pos : 0 < BN_g)
    (hBg_bn : ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ BN_g) →
      Irreducible (mapIntBivariate (AlgebraicClosure (ZMod p)) g))
    {H_I A_I B_I : (ℤ[X])[X]} {Δ_I E_I : ℤ[X]} {W_I : Fin H_I.natDegree → (ℤ[X])[X]}
    (hHI_monic : H_I.Monic) (hHI_deg_ge2 : 2 ≤ H_I.natDegree)
    (hΔI_ne : Δ_I ≠ 0) (hbez_I : A_I * H_I + B_I * derivative H_I = C Δ_I) (hEI_ne : E_I ≠ 0)
    (hdvd_HIProd : ∀ k : ℕ,
      g ∣ (C (E_I ^ H_I.natDegree * H_I.coeff k) -
        (∏ j : Fin H_I.natDegree, (C (C E_I) * X - C (W_I j))).coeff k))
    {BN_I : ℕ} (hBI_pos : 0 < BN_I)
    (hBI_bn : ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ BN_I) →
      Irreducible (mapIntBivariate (AlgebraicClosure (ZMod p)) H_I)) :
    let N : ℕ := g.natDegree
    let S_I : Set ℕ := {t₀ : ℕ | ∃ z : ℤ, (specializeInt H_I t₀).eval z = 0}
    let S_I_neg : Set ℕ := {t : ℕ | ∃ z : ℤ, (specializeInt H_I (-(t : ℤ))).eval z = 0}
    ∃ p_I : ℕ, ∀ p : ℕ, p.Prime → p_I ≤ p →
      (1 / (2 * (N : ℝ))) * (p : ℝ) ≤
        (({a : ZMod p | ∀ t ∈ S_I, (t : ZMod p) ≠ a}).ncard : ℝ) ∧
      (1 / (2 * (N : ℝ))) * (p : ℝ) ≤
        (({b : ZMod p | ∀ t ∈ S_I_neg, (t : ZMod p) ≠ b}).ncard : ℝ) := by
  classical
  dsimp only
  let N : ℕ := g.natDegree
  let d_I : ℕ := H_I.natDegree
  let gProdY : ((ℤ[X])[X])[X] := ∏ σ : Gal₀, (C (C D₁) * X - C (P σ))
  let HIProdY : ((ℤ[X])[X])[X] := ∏ j : Fin d_I, (C (C E_I) * X - C (W_I j))
  let M_g : ℕ := (Finset.range (g.natDegree + 1)).sup (fun j ↦ (g.coeff j).natDegree)
  let C_err : ℝ :=
    (1 + 2 * ((M_g * N ^ 2 : ℕ) : ℝ)) +
      (N : ℝ) ^ 2 * ((Δ_g.natDegree + 1 : ℕ) : ℝ) +
      (N : ℝ) ^ 2 * 4 +
      ((Δ_I.natDegree + 1 : ℕ) : ℝ)
  let B_all : ℕ :=
    BN_g * BN_I * D₁.leadingCoeff.natAbs * Δ_g.leadingCoeff.natAbs *
      Δ_I.leadingCoeff.natAbs * E_I.leadingCoeff.natAbs
  have hBall_pos : 0 < B_all := by
    have h1 : 0 < D₁.leadingCoeff.natAbs :=
      Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hD₁_ne)
    have h2 : 0 < Δ_g.leadingCoeff.natAbs :=
      Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hΔg_ne)
    have h3 : 0 < Δ_I.leadingCoeff.natAbs :=
      Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hΔI_ne)
    have h4 : 0 < E_I.leadingCoeff.natAbs :=
      Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hEI_ne)
    positivity
  let p_I : ℕ := max (B_all + 1) (Nat.ceil ((2 * (N : ℝ) * C_err) ^ 2) + 1)
  let S_I : Set ℕ := {t₀ : ℕ | ∃ z : ℤ, (specializeInt H_I t₀).eval z = 0}
  let S_I_neg : Set ℕ := {t : ℕ | ∃ z : ℤ, (specializeInt H_I (-(t : ℤ))).eval z = 0}
  refine ⟨p_I, fun p hp hp_ge ↦ ?_⟩
  have _ : Fact p.Prime := ⟨hp⟩
  have hp_gt_B : B_all < p := lt_of_lt_of_le (Nat.lt_succ_self B_all)
    ((le_max_left _ _).trans hp_ge)
  have hndvd_B : ¬ (p ∣ B_all) := fun hdvd ↦
    not_le_of_gt hp_gt_B (Nat.le_of_dvd hBall_pos hdvd)
  have hndvd_Bg : ¬ (p ∣ BN_g) := fun h ↦ hndvd_B (by
    dsimp [B_all]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _)
  have hndvd_BI : ¬ (p ∣ BN_I) := fun h ↦ hndvd_B (by
    dsimp [B_all]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
  have hndvd_D₁ : ¬ ((p : ℤ) ∣ D₁.leadingCoeff) := fun h ↦ hndvd_B (by
    dsimp [B_all]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _) _) _) _)
  have hndvd_Δg : ¬ ((p : ℤ) ∣ Δ_g.leadingCoeff) := fun h ↦ hndvd_B (by
    dsimp [B_all]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _) _) _)
  have hndvd_ΔI : ¬ ((p : ℤ) ∣ Δ_I.leadingCoeff) := fun h ↦ hndvd_B (by
    dsimp [B_all]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _) _)
  have hndvd_EI : ¬ ((p : ℤ) ∣ E_I.leadingCoeff) := fun h ↦ hndvd_B (by
    dsimp [B_all]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _)
  -- Reduce g, H_I, Bézout identities, and splitting identities mod p
  let g_p : (ZMod p)[X][X] := mapIntBivariate (ZMod p) g
  let H_p : (ZMod p)[X][X] := mapIntBivariate (ZMod p) H_I
  have hgp_monic : g_p.Monic := mapIntBivariate_monic (ZMod p) hg_monic
  have hHp_monic : H_p.Monic := mapIntBivariate_monic (ZMod p) hHI_monic
  have hgp_deg : g_p.natDegree = N := natDegree_mapIntBivariate (ZMod p) hg_monic
  have hHp_deg : H_p.natDegree = d_I := natDegree_mapIntBivariate (ZMod p) hHI_monic
  have hgp_alg_irr : Irreducible (g_p.map
      (Polynomial.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) := by
    rw [← mapIntBivariate_algClosure_zmod p g]
    exact hBg_bn p hndvd_Bg
  have hHp_alg_irr : Irreducible (H_p.map
      (Polynomial.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) := by
    rw [← mapIntBivariate_algClosure_zmod p H_I]
    exact hBI_bn p hndvd_BI
  have hgp_irr : Irreducible (bivariateToRatFunc g_p) :=
    irreducible_bivariateToRatFunc_of_irreducible_algClosure hgp_monic hgp_alg_irr
  have hHp_irr : Irreducible (bivariateToRatFunc H_p) :=
    irreducible_bivariateToRatFunc_of_irreducible_algClosure hHp_monic hHp_alg_irr
  have _ : Fact (Irreducible (bivariateToRatFunc g_p)) := ⟨hgp_irr⟩
  have hgp_geom : IsIntegrallyClosedIn (ZMod p) (AdjoinRoot (bivariateToRatFunc g_p)) :=
    isIntegrallyClosedIn_adjoinRoot_of_irreducible_algClosure hgp_monic hgp_alg_irr
  let Δg_p : (ZMod p)[X] := Δ_g.map (Int.castRingHom (ZMod p))
  let ΔI_p : (ZMod p)[X] := Δ_I.map (Int.castRingHom (ZMod p))
  have hΔgp_ne : Δg_p ≠ 0 := map_intCast_ne_zero_of_not_dvd_leadingCoeff p hndvd_Δg
  have hΔIp_ne : ΔI_p ≠ 0 := map_intCast_ne_zero_of_not_dvd_leadingCoeff p hndvd_ΔI
  have hbez_gp : mapIntBivariate (ZMod p) A_g * g_p +
      mapIntBivariate (ZMod p) B_g * derivative g_p = C Δg_p := by
    have h1 := congrArg (mapIntBivariate (ZMod p)) hbez_g
    simpa [g_p, Δg_p, mapIntBivariate_def, Polynomial.derivative_map] using h1
  have hbez_Hp : mapIntBivariate (ZMod p) A_I * H_p +
      mapIntBivariate (ZMod p) B_I * derivative H_p = C ΔI_p := by
    have h1 := congrArg (mapIntBivariate (ZMod p)) hbez_I
    simpa [H_p, ΔI_p, mapIntBivariate_def, Polynomial.derivative_map] using h1
  -- Show g_p and H_p split in L_p := AdjoinRoot (bivariateToRatFunc g_p)
  let L_p := AdjoinRoot (bivariateToRatFunc g_p)
  let y_p : L_p := AdjoinRoot.root (bivariateToRatFunc g_p)
  let ev_p : (ℤ[X])[X] →+* L_p :=
    (Polynomial.aeval (R := RatFunc (ZMod p)) y_p).toRingHom.comp
      ((Polynomial.mapRingHom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))))
  have hev_p_eq : ∀ H : (ℤ[X])[X],
      ev_p H = Polynomial.aeval y_p (bivariateToRatFunc (mapIntBivariate (ZMod p) H)) :=
    fun H ↦ by
      simp [ev_p, bivariateToRatFunc_def, mapIntBivariate_def, Polynomial.map_map]
  have hgp_splits :
      ((bivariateToRatFunc g_p).map (algebraMap (RatFunc (ZMod p)) L_p)).Splits := by
    let d₁p : L_p := algebraMap (RatFunc (ZMod p)) L_p
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (D₁.map (Int.castRingHom (ZMod p))))
    have hd₁p_ne : d₁p ≠ 0 := by
      intro h0
      have h1 : algebraMap (ZMod p)[X] (RatFunc (ZMod p))
          (D₁.map (Int.castRingHom (ZMod p))) = 0 :=
        FaithfulSMul.algebraMap_injective _ _ (h0.trans (map_zero _).symm)
      have h2 : D₁.map (Int.castRingHom (ZMod p)) = 0 :=
        FaithfulSMul.algebraMap_injective _ _ (h1.trans (map_zero _).symm)
      exact map_intCast_ne_zero_of_not_dvd_leadingCoeff p hndvd_D₁ h2
    have h1 : gProdY.map ev_p =
        C (d₁p ^ N) * (bivariateToRatFunc g_p).map (algebraMap (RatFunc (ZMod p)) L_p) := by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
      have hzero := eval_modp_zero_of_dvd p (hdvd_gProd k) hgp_irr
      dsimp only at hzero
      have hsub : bivariateToRatFunc (mapIntBivariate (ZMod p)
          (C (D₁ ^ N * g.coeff k) - gProdY.coeff k)) =
          C (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
            ((D₁.map (Int.castRingHom (ZMod p))) ^ N *
              (g.coeff k).map (Int.castRingHom (ZMod p)))) -
          bivariateToRatFunc (mapIntBivariate (ZMod p) (gProdY.coeff k)) := by
        simp [bivariateToRatFunc_def, mapIntBivariate_def]
      rw [hsub, map_sub, Polynomial.aeval_C, sub_eq_zero] at hzero
      rw [hev_p_eq, ← hzero]
      simp [d₁p, g_p, bivariateToRatFunc_def, mapIntBivariate_def]; rfl
    have h2 : gProdY.map ev_p =
        C (d₁p ^ N) * ∏ σ : Gal₀, (X - C (ev_p (P σ) / d₁p)) := by
      simp only [gProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      have hfac : ∀ σ : Gal₀, C (ev_p (C D₁)) * X - C (ev_p (P σ)) =
          C d₁p * (X - C (ev_p (P σ) / d₁p)) := fun σ ↦ by
        have hc : ev_p (C D₁) = d₁p := by
          simp [hev_p_eq, d₁p, bivariateToRatFunc_def, mapIntBivariate_def]
        rw [hc, mul_sub, ← map_mul, mul_div_cancel₀ _ hd₁p_ne]
      have hN_eq : N = Fintype.card Gal₀ := hN_eq_card
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        ← map_pow, hN_eq]
    have hC_ne : (C (d₁p ^ N) : L_p[X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero N hd₁p_ne)
    have hprod_eq : (bivariateToRatFunc g_p).map (algebraMap (RatFunc (ZMod p)) L_p) =
        ∏ σ : Gal₀, (X - C (ev_p (P σ) / d₁p)) :=
      mul_left_cancel₀ hC_ne (h1.symm.trans h2)
    rw [hprod_eq]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hgp_gal : IsGalois (RatFunc (ZMod p)) L_p := by
    have hsep_gp : (bivariateToRatFunc g_p).Separable :=
      separable_bivariateToRatFunc_of_bezout hΔgp_ne hbez_gp
    have hsf : (bivariateToRatFunc g_p).IsSplittingField (RatFunc (ZMod p)) L_p := by
      refine ⟨hgp_splits, ?_⟩
      rw [eq_top_iff]
      intro z _
      have htop : Algebra.adjoin (RatFunc (ZMod p)) ({y_p} : Set L_p) = ⊤ :=
        AdjoinRoot.adjoinRoot_eq_top
      have hz : z ∈ Algebra.adjoin (RatFunc (ZMod p)) ({y_p} : Set L_p) := htop ▸ trivial
      refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_) hz
      exact Algebra.subset_adjoin ((Polynomial.mem_rootSet_of_ne hgp_irr.ne_zero).mpr
        (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]))
    exact IsGalois.of_separable_splitting_field hsep_gp
  have hHp_splits :
      ((bivariateToRatFunc H_p).map (algebraMap (RatFunc (ZMod p)) L_p)).Splits := by
    let eIp : L_p := algebraMap (RatFunc (ZMod p)) L_p
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (E_I.map (Int.castRingHom (ZMod p))))
    have heIp_ne : eIp ≠ 0 := by
      intro h0
      have h1 : algebraMap (ZMod p)[X] (RatFunc (ZMod p))
          (E_I.map (Int.castRingHom (ZMod p))) = 0 :=
        FaithfulSMul.algebraMap_injective _ _ (h0.trans (map_zero _).symm)
      have h2 : E_I.map (Int.castRingHom (ZMod p)) = 0 :=
        FaithfulSMul.algebraMap_injective _ _ (h1.trans (map_zero _).symm)
      exact map_intCast_ne_zero_of_not_dvd_leadingCoeff p hndvd_EI h2
    have h1 : HIProdY.map ev_p =
        C (eIp ^ d_I) * (bivariateToRatFunc H_p).map (algebraMap (RatFunc (ZMod p)) L_p) := by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
      have hzero := eval_modp_zero_of_dvd p (hdvd_HIProd k) hgp_irr
      dsimp only at hzero
      have hsub : bivariateToRatFunc (mapIntBivariate (ZMod p)
          (C (E_I ^ d_I * H_I.coeff k) - HIProdY.coeff k)) =
          C (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
            ((E_I.map (Int.castRingHom (ZMod p))) ^ d_I *
              (H_I.coeff k).map (Int.castRingHom (ZMod p)))) -
          bivariateToRatFunc (mapIntBivariate (ZMod p) (HIProdY.coeff k)) := by
        simp [bivariateToRatFunc_def, mapIntBivariate_def]
      rw [hsub, map_sub, Polynomial.aeval_C, sub_eq_zero] at hzero
      rw [hev_p_eq, ← hzero]
      simp [eIp, H_p, bivariateToRatFunc_def, mapIntBivariate_def]; rfl
    have h2 : HIProdY.map ev_p =
        C (eIp ^ d_I) * ∏ j : Fin d_I, (X - C (ev_p (W_I j) / eIp)) := by
      simp only [HIProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      have hfac : ∀ j : Fin d_I, C (ev_p (C E_I)) * X - C (ev_p (W_I j)) =
          C eIp * (X - C (ev_p (W_I j) / eIp)) := fun j ↦ by
        have hc : ev_p (C E_I) = eIp := by
          simp [hev_p_eq, eIp, bivariateToRatFunc_def, mapIntBivariate_def]
        rw [hc, mul_sub, ← map_mul, mul_div_cancel₀ _ heIp_ne]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← map_pow]
    have hC_ne : (C (eIp ^ d_I) : L_p[X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero d_I heIp_ne)
    have hprod_eq : (bivariateToRatFunc H_p).map (algebraMap (RatFunc (ZMod p)) L_p) =
        ∏ j : Fin d_I, (X - C (ev_p (W_I j) / eIp)) :=
      mul_left_cancel₀ hC_ne (h1.symm.trans h2)
    rw [hprod_eq]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hM_gp : ∀ j, (g_p.coeff j).natDegree ≤ M_g := fun j ↦ by
    have h1 : (g_p.coeff j).natDegree ≤ (g.coeff j).natDegree := by
      rw [show g_p.coeff j = (g.coeff j).map (Int.castRingHom (ZMod p)) by
        simp [g_p, mapIntBivariate_def]]
      exact Polynomial.natDegree_map_le
    by_cases hj : j < g.natDegree + 1
    · exact h1.trans (Finset.le_sup (f := fun i ↦ (g.coeff i).natDegree)
        (Finset.mem_range.mpr hj))
    · rw [show g.coeff j = 0 from Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.natDegree_zero] at h1
      exact h1.trans (Nat.zero_le M_g)
  have hcheb_p := card_rootless_mod_p_ge (Fq := ZMod p)
    hgp_monic (by omega) hM_gp hgp_irr hΔgp_ne hbez_gp hgp_geom hgp_gal
    hHp_monic (by omega) hHp_irr hΔIp_ne hbez_Hp hHp_splits
  -- Relate rootless residues of H_p to residues avoiding S_I and S_I_neg
  have hsub_avoid :
      {a : ZMod p | ∀ r : ZMod p, (H_p.map (Polynomial.evalRingHom a)).eval r ≠ 0} ⊆
        {a : ZMod p | ∀ t ∈ S_I, (t : ZMod p) ≠ a} := by
    intro a ha t ⟨z, hz⟩ hta
    have hroot : (H_p.map (Polynomial.evalRingHom a)).eval (z : ZMod p) = 0 := by
      rw [← hta, show (t : ZMod p) = ((t : ℤ) : ZMod p) by simp,
        mapIntBivariate_zmod_eval_eq p H_I (t : ℤ)]
      have h1 := congrArg (Int.castRingHom (ZMod p)) hz
      simpa [Polynomial.eval_map, Polynomial.eval₂_at_apply] using h1
    exact ha (z : ZMod p) hroot
  have hcard_le_avoid :
      (({a : ZMod p | ∀ r : ZMod p,
          (H_p.map (Polynomial.evalRingHom a)).eval r ≠ 0}).ncard : ℝ) ≤
      (({a : ZMod p | ∀ t ∈ S_I, (t : ZMod p) ≠ a}).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub_avoid (Set.toFinite _)
  have hsub_avoid_neg :
      Neg.neg '' {a : ZMod p | ∀ r : ZMod p,
        (H_p.map (Polynomial.evalRingHom a)).eval r ≠ 0} ⊆
        {b : ZMod p | ∀ t ∈ S_I_neg, (t : ZMod p) ≠ b} := by
    intro b ⟨a, ha, hab⟩ t ⟨z, hz⟩ htb
    subst hab
    have hneg_eq : ((-(t : ℤ) : ℤ) : ZMod p) = a := by
      rw [Int.cast_neg, Int.cast_natCast, htb, neg_neg]
    have hroot : (H_p.map (Polynomial.evalRingHom a)).eval (z : ZMod p) = 0 := by
      rw [← hneg_eq, mapIntBivariate_zmod_eval_eq p H_I (-(t : ℤ))]
      have h1 := congrArg (Int.castRingHom (ZMod p)) hz
      simpa [Polynomial.eval_map, Polynomial.eval₂_at_apply] using h1
    exact ha (z : ZMod p) hroot
  have hcard_le_avoid_neg :
      (({a : ZMod p | ∀ r : ZMod p,
          (H_p.map (Polynomial.evalRingHom a)).eval r ≠ 0}).ncard : ℝ) ≤
      (({b : ZMod p | ∀ t ∈ S_I_neg, (t : ZMod p) ≠ b}).ncard : ℝ) := by
    have hnc : ({a : ZMod p | ∀ r : ZMod p,
          (H_p.map (Polynomial.evalRingHom a)).eval r ≠ 0}).ncard =
        (Neg.neg '' {a : ZMod p | ∀ r : ZMod p,
          (H_p.map (Polynomial.evalRingHom a)).eval r ≠ 0}).ncard :=
      (Set.ncard_image_of_injective _ neg_injective).symm
    rw [hnc]
    exact_mod_cast Set.ncard_le_ncard hsub_avoid_neg (Set.toFinite _)
  -- Compare error term against p / (2 * N)
  have hΔg_deg : Δg_p.natDegree ≤ Δ_g.natDegree := Polynomial.natDegree_map_le
  have hΔI_deg : ΔI_p.natDegree ≤ Δ_I.natDegree := Polynomial.natDegree_map_le
  have hcard_ZMod : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, ZMod.card p]
  have hsqrt_p_ge : 2 * (N : ℝ) * C_err ≤ Real.sqrt (p : ℝ) := by
    have h1 : (2 * (N : ℝ) * C_err) ^ 2 ≤ (p : ℝ) := by
      have h2 : Nat.ceil ((2 * (N : ℝ) * C_err) ^ 2) ≤ p :=
        ((Nat.le_succ _).trans (le_max_right _ _)).trans hp_ge
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have hC_nn : 0 ≤ 2 * (N : ℝ) * C_err := by positivity
    simpa [Real.sqrt_sq hC_nn] using Real.sqrt_le_sqrt h1
  have herr_le_half : C_err * Real.sqrt (p : ℝ) ≤ (p : ℝ) / (2 * (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [le_div_iff₀ (by positivity)]
    have hp_eq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
    conv_rhs => rw [hp_eq]
    have h1 : C_err * (2 * (N : ℝ)) ≤ Real.sqrt (p : ℝ) := by linarith
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have hcheb_simp : (p : ℝ) / (N : ℝ) - C_err * Real.sqrt (p : ℝ) ≤
      (({a : ZMod p | ∀ r : ZMod p,
          (H_p.map (Polynomial.evalRingHom a)).eval r ≠ 0}).ncard : ℝ) := by
    rw [hcard_ZMod, hgp_deg] at hcheb_p
    have hce_le :
        ((1 + 2 * ((M_g * N ^ 2 : ℕ) : ℝ)) +
          (N : ℝ) ^ 2 * ((Δg_p.natDegree + 1 : ℕ) : ℝ) +
          (N : ℝ) ^ 2 * 4 +
          ((ΔI_p.natDegree + 1 : ℕ) : ℝ)) ≤ C_err := by
      dsimp [C_err]
      have h1 : ((Δg_p.natDegree + 1 : ℕ) : ℝ) ≤ ((Δ_g.natDegree + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hΔg_deg 1
      have h2 : ((ΔI_p.natDegree + 1 : ℕ) : ℝ) ≤ ((Δ_I.natDegree + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hΔI_deg 1
      have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hce_le (Real.sqrt_nonneg (p : ℝ))
    linarith
  have hmain :
      (1 / (2 * (N : ℝ))) * (p : ℝ) = (p : ℝ) / (N : ℝ) - (p : ℝ) / (2 * (N : ℝ)) := by
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp [hN_ne]; ring
  have hrootless_ge : (1 / (2 * (N : ℝ))) * (p : ℝ) ≤
      (({a : ZMod p | ∀ r : ZMod p,
          (H_p.map (Polynomial.evalRingHom a)).eval r ≠ 0}).ncard : ℝ) := by
    linarith
  exact ⟨hrootless_ge.trans hcard_le_avoid, hrootless_ge.trans hcard_le_avoid_neg⟩

private lemma exists_factorResolvent_sieve_data
    {L₀ : Type*} [Field L₀] [Algebra ℚ L₀] [Algebra (RatFunc ℚ) L₀]
    [FiniteDimensional (RatFunc ℚ) L₀] [IsGalois (RatFunc ℚ) L₀]
    (hreg_L₀ : Algebra.IsRegularExtension ℚ L₀)
    {β : L₀} {g A_g B_g : (ℤ[X])[X]} {Δ_g D₁ D_bad : ℤ[X]}
    {P : (L₀ ≃ₐ[RatFunc ℚ] L₀) → (ℤ[X])[X]}
    (hβ_int : IsIntegral (RatFunc ℚ) β) (hβ_top : (RatFunc ℚ)⟮β⟯ = ⊤)
    (hg_monic : g.Monic) (hg_min : genericRatFunc g = minpoly (RatFunc ℚ) β)
    (hg_prod : (genericRatFunc g).map (algebraMap (RatFunc ℚ) L₀) =
      ∏ σ : (L₀ ≃ₐ[RatFunc ℚ] L₀), (X - C (σ β)))
    (hN_ge2 : 2 ≤ g.natDegree) (hN_natcard : g.natDegree = Nat.card (L₀ ≃ₐ[RatFunc ℚ] L₀))
    (hΔg_ne : Δ_g ≠ 0) (hbez_g : A_g * g + B_g * derivative g = C Δ_g) (hD₁_ne : D₁ ≠ 0)
    (hDbad_factors : ∀ t₀ : ℤ, D_bad.eval t₀ ≠ 0 → D₁.eval t₀ ≠ 0 ∧ Δ_g.eval t₀ ≠ 0)
    (hP_eq : ∀ σ : (L₀ ≃ₐ[RatFunc ℚ] L₀),
      algebraMap (RatFunc ℚ) L₀ (intPolyToRatFunc D₁) * σ β =
        Polynomial.aeval β (genericRatFunc (P σ)))
    (hdvd_gProd : ∀ k : ℕ,
      g ∣ (C (D₁ ^ g.natDegree * g.coeff k) -
        (∏ σ : (L₀ ≃ₐ[RatFunc ℚ] L₀), (C (C D₁) * X - C (P σ))).coeff k))
    {BN_g : ℕ} (hBg_pos : 0 < BN_g)
    (hBg_bn : ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ BN_g) →
      Irreducible (mapIntBivariate (AlgebraicClosure (ZMod p)) g))
    (I_sub : {I : Finset (L₀ ≃ₐ[RatFunc ℚ] L₀) // I.Nonempty ∧ I ≠ Finset.univ}) :
    ∃ (H_I : (ℤ[X])[X]) (D_I : ℤ[X]) (k_I : ℕ) (C_I_pos C_I_neg : ℝ),
      0 < C_I_pos ∧ 0 < C_I_neg ∧
      (∀ t₀ : ℤ, D_bad.eval t₀ ≠ 0 →
        ∀ β₀ : AlgebraicClosure ℚ, Polynomial.aeval β₀ (specRat g t₀) = 0 →
        ∀ u : ℤ[X], u.map (algebraMap ℤ (AlgebraicClosure ℚ)) =
          ∏ σ ∈ I_sub.1, (X - C (Polynomial.aeval β₀ (specRat (P σ) t₀) /
            algebraMap ℚ (AlgebraicClosure ℚ) ((D₁.eval t₀ : ℤ) : ℚ))) →
        (specializeInt H_I t₀).eval (D_I.eval t₀ * u.coeff k_I) = 0) ∧
      (∀ T : ℕ, 2 ≤ T →
        let _ : DecidablePred
            (fun t₀ : ℕ ↦ ∃ z : ℤ, (specializeInt H_I t₀).eval z = 0) :=
          Classical.decPred _
        (((Finset.Icc 1 T).filter (fun t₀ : ℕ ↦
            ∃ z : ℤ, (specializeInt H_I t₀).eval z = 0)).card : ℝ) ≤
          C_I_pos * Real.sqrt T * Real.log T) ∧
      (∀ T : ℕ, 2 ≤ T →
        let _ : DecidablePred
            (fun t₀ : ℕ ↦ ∃ z : ℤ, (specializeInt H_I (-(t₀ : ℤ))).eval z = 0) :=
          Classical.decPred _
        (((Finset.Icc 1 T).filter (fun t₀ : ℕ ↦
            ∃ z : ℤ, (specializeInt H_I (-(t₀ : ℤ))).eval z = 0)).card : ℝ) ≤
          C_I_neg * Real.sqrt T * Real.log T) := by
  classical
  let K₀ := RatFunc ℚ
  let Gal₀ := L₀ ≃ₐ[K₀] L₀
  let N : ℕ := g.natDegree
  have hN_eq_card : N = Fintype.card Gal₀ := by
    rw [← Nat.card_eq_fintype_card]; exact hN_natcard
  have hg_irr : Irreducible (genericRatFunc g) := hg_min ▸ minpoly.irreducible hβ_int
  rcases I_sub with ⟨I, hI_ne, hI_proper⟩
  let U_I : L₀[X] := ∏ σ ∈ I, (X - C (σ β))
  have hU_I_monic : U_I.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hU_I_deg : U_I.natDegree = I.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hI_card_pos : 0 < I.card := Finset.card_pos.mpr hI_ne
  have hI_card_lt : I.card < N := by
    rw [hN_eq_card]
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ I, hI_proper⟩)
  -- Some coefficient α_I of U_I is not in K₀
  have hex_k : ∃ k : ℕ, U_I.coeff k ∉ Set.range (algebraMap K₀ L₀) := by
    by_contra hall
    push Not at hall
    choose c hc using hall
    let U_K : K₀[X] := ∑ k ∈ Finset.range (I.card + 1), C (c k) * X ^ k
    have hU_K_map : U_K.map (algebraMap K₀ L₀) = U_I := by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
      rw [Polynomial.coeff_map]
      by_cases hk : k < I.card + 1
      · simp only [U_K, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single k]
        · simp [hc k]
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · have h1 : U_K.coeff k = 0 := by
          simp only [U_K, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : k ≠ j := by
            have := Finset.mem_range.mp hj
            omega
          simp [hne]
        have h2 : U_I.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h1, map_zero, h2]
    have hU_K_monic : U_K.Monic := by
      have h1 : (U_K.map (algebraMap K₀ L₀)).Monic := hU_K_map ▸ hU_I_monic
      rw [Polynomial.Monic] at h1 ⊢
      rw [Polynomial.leadingCoeff_map_of_injective
        (FaithfulSMul.algebraMap_injective K₀ L₀)] at h1
      exact FaithfulSMul.algebraMap_injective K₀ L₀ (h1.trans (map_one _).symm)
    have hU_K_deg : U_K.natDegree = I.card := by
      rw [← hU_K_monic.natDegree_map (algebraMap K₀ L₀), hU_K_map, hU_I_deg]
    have hdvd_L :
        U_K.map (algebraMap K₀ L₀) ∣ (genericRatFunc g).map (algebraMap K₀ L₀) := by
      rw [hU_K_map, hg_prod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ I)
    have hdvd_K : U_K ∣ genericRatFunc g := by
      have hmod : (genericRatFunc g %ₘ U_K).map (algebraMap K₀ L₀) = 0 := by
        rw [Polynomial.map_modByMonic _ hU_K_monic]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd
          (hU_K_monic.map (algebraMap K₀ L₀))).mpr hdvd_L
      have hmod0 : genericRatFunc g %ₘ U_K = 0 :=
        Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective K₀ L₀)
          (hmod.trans (Polynomial.map_zero _).symm)
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hU_K_monic).mp hmod0
    obtain ⟨q, hq⟩ := hdvd_K
    rcases hg_irr.isUnit_or_isUnit hq with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg_g : (genericRatFunc g).natDegree = U_K.natDegree := by
        rw [hq, Polynomial.natDegree_mul hU_K_monic.ne_zero hu.ne_zero, h0, add_zero]
      rw [natDegree_genericRatFunc_of_monic hg_monic, hU_K_deg] at hdeg_g
      omega
  obtain ⟨k_I, hk_I_not⟩ := hex_k
  let α_I : L₀ := U_I.coeff k_I
  have hα_I_int : IsIntegral K₀ α_I := Algebra.IsIntegral.isIntegral α_I
  have hdeg_min_ge2 : 2 ≤ (minpoly K₀ α_I).natDegree := by
    have hpos : 0 < (minpoly K₀ α_I).natDegree := minpoly.natDegree_pos hα_I_int
    by_contra hlt
    have hdeg1 : (minpoly K₀ α_I).natDegree = 1 := by omega
    have hlin := Polynomial.eq_X_add_C_of_degree_le_one
      (Polynomial.degree_le_of_natDegree_le hdeg1.le)
    rw [show (minpoly K₀ α_I).coeff 1 = 1 by
      rw [← hdeg1]; exact (minpoly.monic hα_I_int).leadingCoeff, C_1, one_mul] at hlin
    have h0 : Polynomial.aeval α_I (minpoly K₀ α_I) = 0 := minpoly.aeval K₀ α_I
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    exact hk_I_not ⟨-((minpoly K₀ α_I).coeff 0), by
      rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
  obtain ⟨D_I, H_I, _, hHI_monic, hHI_deg_eq, hHI_min⟩ :=
    exists_monic_int_minpoly hα_I_int
  have hHI_deg_ge2 : 2 ≤ H_I.natDegree := hHI_deg_eq.symm ▸ hdeg_min_ge2
  let γ_I : L₀ := algebraMap K₀ L₀ (intPolyToRatFunc D_I) * α_I
  have hHI_irr : Irreducible (genericRatFunc H_I) :=
    hHI_min ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral γ_I)
  have hHI_sep : (genericRatFunc H_I).Separable := hHI_irr.separable
  obtain ⟨A_I, B_I, Δ_I, hΔI_ne, hbez_I⟩ := exists_bezout_int hHI_sep
  -- Polynomial identity for specialization: g ∣ eval_HI
  let U_I_Z : ((ℤ[X])[X])[X] := ∏ σ ∈ I, (C (C D₁) * X - C (P σ))
  let C_I : (ℤ[X])[X] := U_I_Z.coeff k_I
  let d_I : ℕ := H_I.natDegree
  let eval_HI : (ℤ[X])[X] :=
    ∑ j ∈ Finset.range (d_I + 1),
      C (H_I.coeff j * (D₁ ^ I.card) ^ (d_I - j) * D_I ^ j) * C_I ^ j
  have hdvd_eval_HI : g ∣ eval_HI := by
    refine dvd_of_aeval_root_eq_zero hg_monic hg_min ?_
    let evL₀ : (ℤ[X])[X] →+* L₀ :=
      (Polynomial.aeval (R := K₀) β).toRingHom.comp (Polynomial.mapRingHom intPolyToRatFunc)
    have hUIZ_map :
        U_I_Z.map evL₀ = C (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) * U_I := by
      simp only [U_I_Z, U_I, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      have hfac : ∀ σ : Gal₀, C (evL₀ (C D₁)) * X - C (evL₀ (P σ)) =
          C (algebraMap K₀ L₀ (intPolyToRatFunc D₁)) * (X - C (σ β)) := fun σ ↦ by
        have h1 : evL₀ (C D₁) = algebraMap K₀ L₀ (intPolyToRatFunc D₁) := by
          simp [evL₀, Polynomial.aeval_C]
        have h2 : evL₀ (P σ) = algebraMap K₀ L₀ (intPolyToRatFunc D₁) * σ β := by
          change Polynomial.aeval β ((P σ).map intPolyToRatFunc) = _
          rw [map_intPolyToRatFunc_eq_genericRatFunc, ← hP_eq σ]
        rw [h1, h2, mul_sub, ← map_mul]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow]
    have hCI_val : Polynomial.aeval β (genericRatFunc C_I) =
        algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card * α_I := by
      have hc := congrArg (fun p : L₀[X] ↦ p.coeff k_I) hUIZ_map
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
      rw [← map_intPolyToRatFunc_eq_genericRatFunc C_I]
      exact hc
    have hsum_eq : Polynomial.aeval β (genericRatFunc eval_HI) =
        (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) ^ d_I *
          Polynomial.aeval γ_I (genericRatFunc H_I) := by
      rw [← map_intPolyToRatFunc_eq_genericRatFunc eval_HI]
      conv_rhs =>
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap K₀ L₀)
          (n := d_I + 1)
            (Nat.lt_succ_of_le (by rw [natDegree_genericRatFunc_of_monic hHI_monic]))]
      rw [Finset.mul_sum]
      simp only [eval_HI, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, map_sum, map_mul, Polynomial.aeval_C, map_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ d_I := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_intPolyToRatFunc_eq_genericRatFunc, hCI_val, mul_pow,
        ← map_intPolyToRatFunc_eq_genericRatFunc H_I, Polynomial.coeff_map]
      simp only [γ_I, mul_pow]
      have hpow_add : (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) ^ (d_I - j) *
          (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) ^ j =
          (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) ^ d_I := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      calc algebraMap K₀ L₀ (intPolyToRatFunc (H_I.coeff j)) *
            (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) ^ (d_I - j) *
            algebraMap K₀ L₀ (intPolyToRatFunc D_I) ^ j *
            ((algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) ^ j * α_I ^ j)
          = ((algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) ^ (d_I - j) *
              (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) ^ j) *
            (algebraMap K₀ L₀ (intPolyToRatFunc (H_I.coeff j)) *
              (algebraMap K₀ L₀ (intPolyToRatFunc D_I) ^ j * α_I ^ j)) := by ring
        _ = (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ I.card) ^ d_I *
            (algebraMap K₀ L₀ (intPolyToRatFunc (H_I.coeff j)) *
              (algebraMap K₀ L₀ (intPolyToRatFunc D_I) ^ j * α_I ^ j)) := by rw [hpow_add]
    rw [hsum_eq, hHI_min, minpoly.aeval, mul_zero]
  -- Splitting identity of H_I in L₀ for mod-p splitting
  have hHI_splits_L₀ : ((genericRatFunc H_I).map (algebraMap K₀ L₀)).Splits := by
    rw [hHI_min]; exact (inferInstance : Normal K₀ L₀).splits γ_I
  obtain ⟨w, _, hHI_prod⟩ := exists_splitting_prod_eq_of_roots_nodup
    (monic_genericRatFunc hHI_monic) hHI_sep hHI_splits_L₀
  have hHI_deg_gen : (genericRatFunc H_I).natDegree = d_I :=
    natDegree_genericRatFunc_of_monic hHI_monic
  let w' : Fin d_I → L₀ := fun j ↦ w (finCongr hHI_deg_gen.symm j)
  have hHI_prod' : (genericRatFunc H_I).map (algebraMap K₀ L₀) =
      ∏ j : Fin d_I, (X - C (w' j)) := by
    rw [hHI_prod]
    exact (Fintype.prod_equiv (finCongr hHI_deg_gen.symm) _ _ fun _ ↦ rfl).symm
  obtain ⟨E_I, W_I, hEI_ne, hWI_eq⟩ := exists_poly_repr_of_mem_adjoin hβ_int hβ_top w'
  let HIProdY : ((ℤ[X])[X])[X] := ∏ j : Fin d_I, (C (C E_I) * X - C (W_I j))
  have hdvd_HIProd :
      ∀ k : ℕ, g ∣ (C (E_I ^ d_I * H_I.coeff k) - HIProdY.coeff k) := fun k ↦ by
    refine dvd_of_aeval_root_eq_zero hg_monic hg_min ?_
    let evL₀ : (ℤ[X])[X] →+* L₀ :=
      (Polynomial.aeval (R := K₀) β).toRingHom.comp (Polynomial.mapRingHom intPolyToRatFunc)
    have hev : HIProdY.map evL₀ =
        C (algebraMap K₀ L₀ (intPolyToRatFunc E_I) ^ d_I) *
          (genericRatFunc H_I).map (algebraMap K₀ L₀) := by
      rw [hHI_prod']
      simp only [HIProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      have hfac : ∀ j : Fin d_I, C (evL₀ (C E_I)) * X - C (evL₀ (W_I j)) =
          C (algebraMap K₀ L₀ (intPolyToRatFunc E_I)) * (X - C (w' j)) := fun j ↦ by
        have h1 : evL₀ (C E_I) = algebraMap K₀ L₀ (intPolyToRatFunc E_I) := by
          simp [evL₀, Polynomial.aeval_C]
        have h2 : evL₀ (W_I j) = algebraMap K₀ L₀ (intPolyToRatFunc E_I) * w' j := by
          change Polynomial.aeval β ((W_I j).map intPolyToRatFunc) = _
          rw [map_intPolyToRatFunc_eq_genericRatFunc, ← hWI_eq j]
        rw [h1, h2, mul_sub, ← map_mul]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← map_pow]
    have hcoeff := congrArg (fun p : L₀[X] ↦ p.coeff k) hev
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcoeff
    have hL :
        Polynomial.aeval β (genericRatFunc (C (E_I ^ d_I * H_I.coeff k) - HIProdY.coeff k)) =
        algebraMap K₀ L₀ (intPolyToRatFunc E_I) ^ d_I *
          algebraMap K₀ L₀ ((genericRatFunc H_I).coeff k) - evL₀ (HIProdY.coeff k) := by
      rw [map_sub genericRatFunc, map_sub,
        ← map_intPolyToRatFunc_eq_genericRatFunc (C (E_I ^ d_I * H_I.coeff k)),
        Polynomial.map_C, Polynomial.aeval_C, map_mul, map_pow, map_mul, map_pow,
        ← map_intPolyToRatFunc_eq_genericRatFunc H_I, Polynomial.coeff_map,
        ← map_intPolyToRatFunc_eq_genericRatFunc (HIProdY.coeff k)]
      rfl
    rw [hL, hcoeff, sub_self]
  -- Absolute irreducibility of H_I and Bertini–Noether bound
  have hHI_abs_irr : Irreducible (mapIntBivariate (AlgebraicClosure ℚ) H_I) := by
    have hHI_eq_biv : bivariateToRatFunc (mapIntBivariate ℚ H_I) = genericRatFunc H_I := by
      rw [bivariateToRatFunc_mapIntBivariate_rat, genericRatFunc_def]
    have _ : Fact (Irreducible (bivariateToRatFunc (mapIntBivariate ℚ H_I))) :=
      ⟨hHI_eq_biv.symm ▸ hHI_irr⟩
    have hγ_eval2 : Polynomial.eval₂ (algebraMap K₀ L₀) γ_I
        (bivariateToRatFunc (mapIntBivariate ℚ H_I)) = 0 := by
      rw [hHI_eq_biv, ← Polynomial.aeval_def, hHI_min, minpoly.aeval]
    let eHL_ring : AdjoinRoot (bivariateToRatFunc (mapIntBivariate ℚ H_I)) →+* L₀ :=
      AdjoinRoot.lift (algebraMap K₀ L₀) γ_I hγ_eval2
    let eHL : AdjoinRoot (bivariateToRatFunc (mapIntBivariate ℚ H_I)) →ₐ[ℚ] L₀ :=
      { eHL_ring with
        commutes' := fun q ↦ by
          change AdjoinRoot.lift (algebraMap K₀ L₀) γ_I hγ_eval2
            (AdjoinRoot.of _ (algebraMap ℚ K₀ q)) = algebraMap ℚ L₀ q
          rw [AdjoinRoot.lift_of]
          exact DFunLike.congr_fun (Subsingleton.elim
            ((algebraMap K₀ L₀).comp (algebraMap ℚ K₀)) (algebraMap ℚ L₀)) q }
    have hreg_H : Algebra.IsRegularExtension ℚ
        (AdjoinRoot (bivariateToRatFunc (mapIntBivariate ℚ H_I))) :=
      Algebra.IsRegularExtension.of_algHom eHL
    exact isAbsolutelyIrreducible_monic_of_isRegularExtension hHI_monic hreg_H
  obtain ⟨BN_I, hBI_pos, hBI_bn⟩ := bertini_noether_exists_bound hHI_monic hHI_abs_irr
  let S_I : Set ℕ := {t₀ : ℕ | ∃ z : ℤ, (specializeInt H_I t₀).eval z = 0}
  let S_I_neg : Set ℕ := {t : ℕ | ∃ z : ℤ, (specializeInt H_I (-(t : ℤ))).eval z = 0}
  obtain ⟨p_I, havoid_both⟩ := factorResolvent_avoids_mod_p hg_monic hN_ge2 hN_eq_card
    hΔg_ne hbez_g hD₁_ne hdvd_gProd hBg_pos hBg_bn hHI_monic hHI_deg_ge2 hΔI_ne hbez_I hEI_ne
    hdvd_HIProd hBI_pos hBI_bn
  obtain ⟨C_I_pos, hCI_pos_pos, hCI_pos_bound⟩ :=
    large_sieve_sqrt_log_bound S_I p_I (c := 1 / (2 * (N : ℝ)))
      (by positivity)
      (by have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
          rw [div_lt_one (by positivity)]; linarith)
      fun p hp hp_ge ↦ (havoid_both p hp hp_ge).1
  obtain ⟨C_I_neg, hCI_neg_pos, hCI_neg_bound⟩ :=
    large_sieve_sqrt_log_bound S_I_neg p_I (c := 1 / (2 * (N : ℝ)))
      (by positivity)
      (by have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
          rw [div_lt_one (by positivity)]; linarith)
      fun p hp hp_ge ↦ (havoid_both p hp hp_ge).2
  refine ⟨H_I, D_I, k_I, C_I_pos, C_I_neg, hCI_pos_pos, hCI_neg_pos, ?_,
    hCI_pos_bound, hCI_neg_bound⟩
  -- Specialization: u.map _ = ∏_{σ ∈ I} (X - C β_σ) ⇒ H_I(t₀, D_I(t₀) * u.coeff k_I) = 0
  intro t₀ hbad_ne β₀ hβ₀_root u hu_eq
  have hD₁_t : D₁.eval t₀ ≠ 0 := (hDbad_factors t₀ hbad_ne).1
  let d₁Q : AlgebraicClosure ℚ :=
    algebraMap ℚ (AlgebraicClosure ℚ) ((D₁.eval t₀ : ℤ) : ℚ)
  have hd₁Q_ne : d₁Q ≠ 0 := (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hD₁_t)
  let ev₀ : (ℤ[X])[X] →+* AlgebraicClosure ℚ :=
    (Polynomial.aeval (R := ℚ) β₀).toRingHom.comp
      ((Polynomial.mapRingHom (algebraMap ℤ ℚ)).comp
        (Polynomial.mapRingHom (Polynomial.evalRingHom t₀)))
  have hev₀_eq : ∀ H : (ℤ[X])[X],
      ev₀ H = Polynomial.aeval β₀ (specRat H t₀) := fun H ↦ by
    simp [ev₀, specRat_def, specializeInt_def, Polynomial.map_map]
  have hUIZ_ev : U_I_Z.map ev₀ =
      C (d₁Q ^ I.card) * u.map (algebraMap ℤ (AlgebraicClosure ℚ)) := by
    rw [hu_eq]
    simp only [U_I_Z, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    have hfac : ∀ σ : Gal₀, C (ev₀ (C D₁)) * X - C (ev₀ (P σ)) =
        C d₁Q * (X - C (Polynomial.aeval β₀ (specRat (P σ) t₀) / d₁Q)) := fun σ ↦ by
      have hc : ev₀ (C D₁) = d₁Q := by
        simp [hev₀_eq, d₁Q, specRat_def, specializeInt_def]
      rw [hc, hev₀_eq, mul_sub, ← map_mul, mul_div_cancel₀ _ hd₁Q_ne]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow]
    rfl
  have hCI_ev : Polynomial.aeval β₀ (specRat C_I t₀) =
      d₁Q ^ I.card * algebraMap ℤ (AlgebraicClosure ℚ) (u.coeff k_I) := by
    have hc := congrArg (fun p : (AlgebraicClosure ℚ)[X] ↦ p.coeff k_I) hUIZ_ev
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hc
    rwa [hev₀_eq] at hc
  have heval0 := eval_specRat_zero_of_dvd hdvd_eval_HI hβ₀_root
  have hsum_ev : Polynomial.aeval β₀ (specRat eval_HI t₀) =
      (d₁Q ^ I.card) ^ d_I *
        Polynomial.aeval (algebraMap ℤ (AlgebraicClosure ℚ) (D_I.eval t₀ * u.coeff k_I))
          (specRat H_I t₀) := by
    conv_rhs =>
      rw [Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' (algebraMap ℚ (AlgebraicClosure ℚ)) (n := d_I + 1)
          (Nat.lt_succ_of_le (by rw [natDegree_specRat_of_monic hHI_monic t₀]))]
    rw [Finset.mul_sum]
    simp only [eval_HI, specRat_def, specializeInt_def, Polynomial.map_C,
      map_sum, map_mul, Polynomial.aeval_C, map_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d_I := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hC_eval : Polynomial.aeval β₀
        (Polynomial.map (algebraMap ℤ ℚ) (Polynomial.map (Polynomial.evalRingHom t₀) C_I)) =
        d₁Q ^ I.card * algebraMap ℤ (AlgebraicClosure ℚ) (u.coeff k_I) := by
      simpa only [specRat_def, specializeInt_def] using hCI_ev
    rw [hC_eval, Polynomial.coeff_map, Polynomial.coeff_map,
      show algebraMap ℚ (AlgebraicClosure ℚ)
          (algebraMap ℤ ℚ ((Polynomial.evalRingHom t₀) D₁)) = d₁Q by simp [d₁Q],
      show algebraMap ℚ (AlgebraicClosure ℚ)
          (algebraMap ℤ ℚ ((Polynomial.evalRingHom t₀) D_I)) =
        algebraMap ℤ (AlgebraicClosure ℚ) (D_I.eval t₀) by simp,
      mul_pow, mul_pow]
    have hpow_add :
        (d₁Q ^ I.card) ^ (d_I - j) * (d₁Q ^ I.card) ^ j = (d₁Q ^ I.card) ^ d_I := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    calc _ = ((d₁Q ^ I.card) ^ (d_I - j) * (d₁Q ^ I.card) ^ j) *
          (algebraMap ℚ (AlgebraicClosure ℚ)
              (algebraMap ℤ ℚ ((Polynomial.evalRingHom t₀) (H_I.coeff j))) *
            (algebraMap ℤ (AlgebraicClosure ℚ) (D_I.eval t₀) ^ j *
              algebraMap ℤ (AlgebraicClosure ℚ) (u.coeff k_I) ^ j)) := by ring
      _ = _ := by rw [hpow_add]
  rw [hsum_ev] at heval0
  have hHI_zero : Polynomial.aeval (algebraMap ℤ (AlgebraicClosure ℚ)
      (D_I.eval t₀ * u.coeff k_I)) (specRat H_I t₀) = 0 :=
    (mul_eq_zero.mp heval0).resolve_left (pow_ne_zero _ (pow_ne_zero _ hd₁Q_ne))
  have hHI_int_map : algebraMap ℤ (AlgebraicClosure ℚ)
      ((specializeInt H_I t₀).eval (D_I.eval t₀ * u.coeff k_I)) = 0 := by
    have h1 : Polynomial.aeval (algebraMap ℤ (AlgebraicClosure ℚ)
        (D_I.eval t₀ * u.coeff k_I)) (specRat H_I t₀) =
        algebraMap ℤ (AlgebraicClosure ℚ)
          ((specializeInt H_I t₀).eval (D_I.eval t₀ * u.coeff k_I)) := by
      rw [specRat_def, Polynomial.aeval_def, ← Polynomial.eval_map,
        Polynomial.map_map]
      have hcomp : (algebraMap ℚ (AlgebraicClosure ℚ)).comp (algebraMap ℤ ℚ) =
          algebraMap ℤ (AlgebraicClosure ℚ) := by ext n; simp
      rw [hcomp, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact h1.symm.trans hHI_zero
  exact FaithfulSMul.algebraMap_injective ℤ (AlgebraicClosure ℚ)
    (hHI_int_map.trans (map_zero _).symm)

private lemma cohen_bound_of_resolvent_bounds.{u} {f : (ℤ[X])[X]} {G : Type u} [Group G]
    {SubType : Type*} [Finite SubType]
    {D_bad : ℤ[X]} (hD_bad_ne : D_bad ≠ 0)
    (H_I : SubType → (ℤ[X])[X]) (C_I_pos C_I_neg : SubType → ℝ)
    (hCI_pos_pos : ∀ I, 0 < C_I_pos I) (hCI_neg_pos : ∀ I, 0 < C_I_neg I)
    (hbad_cover : ∀ t₀ : ℤ, ¬ HasGaloisSpecialization f G t₀ →
      D_bad.eval t₀ = 0 ∨
        ∃ I : SubType, ∃ z : ℤ, (specializeInt (H_I I) t₀).eval z = 0)
    (hCI_pos_bound : ∀ I : SubType, ∀ T : ℕ, 2 ≤ T →
      let _ : DecidablePred
          (fun t₀ : ℕ ↦ ∃ z : ℤ, (specializeInt (H_I I) t₀).eval z = 0) :=
        Classical.decPred _
      (((Finset.Icc 1 T).filter (fun t₀ : ℕ ↦
          ∃ z : ℤ, (specializeInt (H_I I) t₀).eval z = 0)).card : ℝ) ≤
        C_I_pos I * Real.sqrt T * Real.log T)
    (hCI_neg_bound : ∀ I : SubType, ∀ T : ℕ, 2 ≤ T →
      let _ : DecidablePred
          (fun t₀ : ℕ ↦ ∃ z : ℤ, (specializeInt (H_I I) (-(t₀ : ℤ))).eval z = 0) :=
        Classical.decPred _
      (((Finset.Icc 1 T).filter (fun t₀ : ℕ ↦
          ∃ z : ℤ, (specializeInt (H_I I) (-(t₀ : ℤ))).eval z = 0)).card : ℝ) ≤
        C_I_neg I * Real.sqrt T * Real.log T) :
    HasCohenThinSetBound f G := by
  classical
  have _ : Fintype SubType := Fintype.ofFinite SubType
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let C_bad : ℝ := ((D_bad.natDegree + 1 : ℕ) : ℝ) / (Real.sqrt 2 * Real.log 2)
  let C_tot : ℝ := C_bad + (∑ I : SubType, (C_I_pos I + C_I_neg I)) + 1
  have hC_tot_pos : 0 < C_tot := by
    have h1 : 0 ≤ C_bad := by positivity
    have h2 : 0 ≤ ∑ I : SubType, (C_I_pos I + C_I_neg I) :=
      Finset.sum_nonneg fun I _ ↦ add_nonneg (hCI_pos_pos I).le (hCI_neg_pos I).le
    linarith
  refine ⟨C_tot, hC_tot_pos, fun T hT ↦ ?_⟩
  dsimp only
  let Bad_T : Finset ℤ := (Finset.Icc (-(T : ℤ)) T).filter
    (fun t₀ : ℤ ↦ ¬ HasGaloisSpecialization f G t₀)
  let Bad_D : Finset ℤ := (Finset.Icc (-(T : ℤ)) T).filter (fun t₀ : ℤ ↦ D_bad.eval t₀ = 0)
  let Bad_I_pos (I : SubType) : Finset ℕ := (Finset.Icc 1 T).filter
    (fun n : ℕ ↦ ∃ z : ℤ, (specializeInt (H_I I) (n : ℤ)).eval z = 0)
  let Bad_I_neg (I : SubType) : Finset ℕ := (Finset.Icc 1 T).filter
    (fun n : ℕ ↦ ∃ z : ℤ, (specializeInt (H_I I) (-(n : ℤ))).eval z = 0)
  have hsub_union :
      Bad_T ⊆ {(0 : ℤ)} ∪ Bad_D ∪
        (Finset.univ.biUnion fun I : SubType ↦ (Bad_I_pos I).image Int.ofNat) ∪
        (Finset.univ.biUnion fun I : SubType ↦
          (Bad_I_neg I).image (fun n : ℕ ↦ -(n : ℤ))) := by
    intro t₀ ht₀
    obtain ⟨htI, hfail⟩ := Finset.mem_filter.mp ht₀
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp htI
    rcases lt_trichotomy t₀ 0 with ht_neg | rfl | ht_pos
    · rcases hbad_cover t₀ hfail with hD0 | ⟨I, hI⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htI, hD0⟩)))
      · have hcast : -(t₀.natAbs : ℤ) = t₀ := by omega
        refine Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ I,
            Finset.mem_image.mpr ⟨t₀.natAbs, ?_, hcast⟩⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rwa [hcast]
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_singleton_self 0)))
    · rcases hbad_cover t₀ hfail with hD0 | ⟨I, hI⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htI, hD0⟩)))
      · have hcast : Int.ofNat t₀.toNat = t₀ := by change (t₀.toNat : ℤ) = t₀; omega
        refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ I,
            Finset.mem_image.mpr ⟨t₀.toNat, ?_, hcast⟩⟩))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        change ∃ z : ℤ, (specializeInt (H_I I) (Int.ofNat t₀.toNat)).eval z = 0
        rwa [hcast]
  have hBadD_card : Bad_D.card ≤ D_bad.natDegree := by
    have hsub : Bad_D ⊆ D_bad.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_bad_ne]
      exact (Finset.mem_filter.mp hz).2
    calc Bad_D.card
        ≤ D_bad.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ D_bad.roots.card := Multiset.toFinset_card_le _
      _ ≤ D_bad.natDegree := Polynomial.card_roots' D_bad
  have hcard_le_sum :
      (Bad_T.card : ℝ) ≤
        1 + (Bad_D.card : ℝ) +
          ∑ I : SubType, (((Bad_I_pos I).card : ℝ) + ((Bad_I_neg I).card : ℝ)) := by
    have hinj_neg : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) :=
      fun _ _ h ↦ Nat.cast_injective (neg_inj.mp h)
    have hnat : Bad_T.card ≤ 1 + Bad_D.card +
        ∑ I : SubType, ((Bad_I_pos I).card + (Bad_I_neg I).card) := by
      calc Bad_T.card
          ≤ ({(0 : ℤ)} ∪ Bad_D ∪
              (Finset.univ.biUnion fun I : SubType ↦ (Bad_I_pos I).image Int.ofNat) ∪
              (Finset.univ.biUnion fun I : SubType ↦
                (Bad_I_neg I).image (fun n : ℕ ↦ -(n : ℤ)))).card :=
            Finset.card_le_card hsub_union
        _ ≤ ({(0 : ℤ)} ∪ Bad_D ∪
              (Finset.univ.biUnion fun I : SubType ↦ (Bad_I_pos I).image Int.ofNat)).card +
              (Finset.univ.biUnion fun I : SubType ↦
                (Bad_I_neg I).image (fun n : ℕ ↦ -(n : ℤ))).card :=
            Finset.card_union_le _ _
        _ ≤ ({(0 : ℤ)} ∪ Bad_D).card +
              (Finset.univ.biUnion fun I : SubType ↦ (Bad_I_pos I).image Int.ofNat).card +
              (Finset.univ.biUnion fun I : SubType ↦
                (Bad_I_neg I).image (fun n : ℕ ↦ -(n : ℤ))).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (({(0 : ℤ)} : Finset ℤ).card + Bad_D.card) +
              (∑ I : SubType, ((Bad_I_pos I).image Int.ofNat).card) +
              (∑ I : SubType, ((Bad_I_neg I).image (fun n : ℕ ↦ -(n : ℤ))).card) :=
            Nat.add_le_add
              (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le)
              Finset.card_biUnion_le
        _ = 1 + Bad_D.card + ∑ I : SubType, ((Bad_I_pos I).card + (Bad_I_neg I).card) := by
            simp only [Finset.card_singleton,
              Finset.card_image_of_injective _ Int.ofNat_injective,
              Finset.card_image_of_injective _ hinj_neg,
              Finset.sum_add_distrib]
            omega
    exact_mod_cast hnat
  have hBadD_bound : 1 + (Bad_D.card : ℝ) ≤ C_bad * Real.sqrt T * Real.log T := by
    have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hT)
    have hsqrtT_ge : Real.sqrt 2 ≤ Real.sqrt (T : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hT)
    have hden_le : Real.sqrt 2 * Real.log 2 ≤ Real.sqrt (T : ℝ) * Real.log (T : ℝ) :=
      mul_le_mul hsqrtT_ge hlogT_ge hlog2_pos.le (Real.sqrt_nonneg _)
    calc 1 + (Bad_D.card : ℝ)
        ≤ ((D_bad.natDegree + 1 : ℕ) : ℝ) := by
          have : 1 + Bad_D.card ≤ D_bad.natDegree + 1 := by omega
          exact_mod_cast this
      _ = C_bad * (Real.sqrt 2 * Real.log 2) := by
          dsimp [C_bad]; field_simp [hsqrt2_pos.ne', hlog2_pos.ne']
      _ ≤ C_bad * (Real.sqrt (T : ℝ) * Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = C_bad * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by ring
  have hsum_I_bound :
      ∑ I : SubType, (((Bad_I_pos I).card : ℝ) + ((Bad_I_neg I).card : ℝ)) ≤
        (∑ I : SubType, (C_I_pos I + C_I_neg I)) * Real.sqrt T * Real.log T := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    have hpos := hCI_pos_bound I T hT
    have hneg := hCI_neg_bound I T hT
    dsimp only at hpos hneg
    calc (((Bad_I_pos I).card : ℝ) + ((Bad_I_neg I).card : ℝ))
        ≤ C_I_pos I * Real.sqrt T * Real.log T + C_I_neg I * Real.sqrt T * Real.log T :=
          add_le_add hpos hneg
      _ = (C_I_pos I + C_I_neg I) * Real.sqrt T * Real.log T := by ring
  have hprod_nn : 0 ≤ Real.sqrt (T : ℝ) * Real.log (T : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega)))
  calc (Bad_T.card : ℝ)
      ≤ 1 + (Bad_D.card : ℝ) +
          ∑ I : SubType, (((Bad_I_pos I).card : ℝ) + ((Bad_I_neg I).card : ℝ)) :=
        hcard_le_sum
    _ ≤ C_bad * Real.sqrt T * Real.log T +
          (∑ I : SubType, (C_I_pos I + C_I_neg I)) * Real.sqrt T * Real.log T :=
        add_le_add hBadD_bound hsum_I_bound
    _ = (C_bad + ∑ I : SubType, (C_I_pos I + C_I_neg I)) * (Real.sqrt T * Real.log T) := by
        ring
    _ ≤ C_tot * (Real.sqrt T * Real.log T) :=
        mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hprod_nn
    _ = C_tot * Real.sqrt T * Real.log T := by ring

/-- **Cohen's quantitative Hilbert irreducibility thin-set bound**: every integral monic regular
Galois model `f : (ℤ[X])[X]` for `G` over `ℚ` satisfies `PaperLib.HasCohenThinSetBound f G`. -/
theorem cohen_thin_set_bound_of_isRegularGaloisModel.{u} {f : (ℤ[X])[X]}
    {G : Type u} [Group G] (hf : IsRegularGaloisModel f G) :
    HasCohenThinSetBound f G := by
  classical
  by_cases hsub : Subsingleton G
  · refine ⟨1, one_pos, fun T hT ↦ ?_⟩
    dsimp only
    have hfilt : (Finset.Icc (-(T : ℤ)) T).filter
        (fun t₀ : ℤ ↦ ¬ HasGaloisSpecialization f G t₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t₀ _ hnot
      exact hnot (@hasGaloisSpecialization_of_subsingleton f G _ hsub hf t₀)
    rw [hfilt, Finset.card_empty, Nat.cast_zero, one_mul]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega)))
  have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
  have hreg_L₀ : Algebra.IsRegularExtension ℚ (genericRatFunc f).SplittingField :=
    hf.2.2.1
  let K₀ := RatFunc ℚ
  let L₀ := (genericRatFunc f).SplittingField
  have hf_sep : (genericRatFunc f).Separable := hf.2.1.separable
  have _ : FiniteDimensional K₀ L₀ :=
    Polynomial.IsSplittingField.finiteDimensional L₀ (genericRatFunc f)
  have _ : IsGalois K₀ L₀ := IsGalois.of_separable_splitting_field hf_sep
  let Gal₀ := L₀ ≃ₐ[K₀] L₀
  -- Step 1: Primitive-element specialization data from BivariateSpecialization
  obtain ⟨β, g, A_g, B_g, Δ_g, D₁, D_bad, P, hβ_int, hβ_top, hg_monic, hg_min, hg_prod,
      hg_abs_irr, hN_ge2, hN_natcard, hΔg_ne, hbez_g, hD₁_ne, hD_bad_ne, hDbad_factors,
      hP_eq, hdvd_gProd, hspec_gal, hreducible_subset⟩ :=
    @exists_regularGaloisModel_primitiveData f G _ hnt hf
  obtain ⟨BN_g, hBg_pos, hBg_bn⟩ := bertini_noether_exists_bound hg_monic hg_abs_irr
  -- Step 2: For each proper nonempty I ⊊ Gal₀, construct resolvent H_I with large-sieve bounds
  let SubType := {I : Finset Gal₀ // I.Nonempty ∧ I ≠ Finset.univ}
  have hfactor_data : ∀ I : SubType,
      ∃ (H_I : (ℤ[X])[X]) (D_I : ℤ[X]) (k_I : ℕ) (C_I_pos C_I_neg : ℝ),
        0 < C_I_pos ∧ 0 < C_I_neg ∧
        (∀ t₀ : ℤ, D_bad.eval t₀ ≠ 0 →
          ∀ β₀ : AlgebraicClosure ℚ, Polynomial.aeval β₀ (specRat g t₀) = 0 →
          ∀ u : ℤ[X], u.map (algebraMap ℤ (AlgebraicClosure ℚ)) =
            ∏ σ ∈ I.1, (X - C (Polynomial.aeval β₀ (specRat (P σ) t₀) /
              algebraMap ℚ (AlgebraicClosure ℚ) ((D₁.eval t₀ : ℤ) : ℚ))) →
          (specializeInt H_I t₀).eval (D_I.eval t₀ * u.coeff k_I) = 0) ∧
        (∀ T : ℕ, 2 ≤ T →
          let _ : DecidablePred
              (fun t₀ : ℕ ↦ ∃ z : ℤ, (specializeInt H_I t₀).eval z = 0) :=
            Classical.decPred _
          (((Finset.Icc 1 T).filter (fun t₀ : ℕ ↦
              ∃ z : ℤ, (specializeInt H_I t₀).eval z = 0)).card : ℝ) ≤
            C_I_pos * Real.sqrt T * Real.log T) ∧
        (∀ T : ℕ, 2 ≤ T →
          let _ : DecidablePred
              (fun t₀ : ℕ ↦ ∃ z : ℤ, (specializeInt H_I (-(t₀ : ℤ))).eval z = 0) :=
            Classical.decPred _
          (((Finset.Icc 1 T).filter (fun t₀ : ℕ ↦
              ∃ z : ℤ, (specializeInt H_I (-(t₀ : ℤ))).eval z = 0)).card : ℝ) ≤
            C_I_neg * Real.sqrt T * Real.log T) := fun I ↦
    exists_factorResolvent_sieve_data hreg_L₀ hβ_int hβ_top hg_monic hg_min hg_prod hN_ge2
      hN_natcard hΔg_ne hbez_g hD₁_ne hDbad_factors hP_eq hdvd_gProd hBg_pos hBg_bn I
  choose H_I D_I k_I C_I_pos C_I_neg hCI_pos_pos hCI_neg_pos hCI_spec hCI_pos_bound
      hCI_neg_bound using hfactor_data
  -- Step 3: Assemble the finite union bound over {0}, D_bad roots, and all I : SubType
  have hbad_cover : ∀ t₀ : ℤ, ¬ HasGaloisSpecialization f G t₀ →
      D_bad.eval t₀ = 0 ∨
        ∃ I : SubType, ∃ z : ℤ, (specializeInt (H_I I) t₀).eval z = 0 := by
    intro t₀ hfail
    by_cases hD0 : D_bad.eval t₀ = 0
    · exact Or.inl hD0
    right
    have hg_not_irr : ¬ Irreducible (specRat g t₀) := fun hirr ↦ hfail (hspec_gal t₀ hD0 hirr)
    obtain ⟨β₀, I, u, hβ₀_root, hI_ne, hI_proper, huC_eq⟩ :=
      hreducible_subset t₀ hD0 hg_not_irr
    let I_sub : SubType := ⟨I, hI_ne, hI_proper⟩
    exact ⟨I_sub, (D_I I_sub).eval t₀ * u.coeff (k_I I_sub),
      hCI_spec I_sub t₀ hD0 β₀ hβ₀_root u huC_eq⟩
  exact cohen_bound_of_resolvent_bounds hD_bad_ne H_I C_I_pos C_I_neg hCI_pos_pos hCI_neg_pos
    hbad_cover hCI_pos_bound hCI_neg_bound

end CohenMain

end PaperLib
