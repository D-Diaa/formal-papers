module

public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Computability.QueryComplexity.ApproximateDegreeDual

import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import PaperLib.Computability.QueryComplexity.DNFBoostStep
import PaperLib.Computability.QueryComplexity.FrequencyDualTruncation
import PaperLib.Computability.QueryComplexity.LagrangeGridDual
import PaperLib.Computability.QueryComplexity.SurjectivityLower

/-!
# Large-Error Approximate Degree Lower Bound for Polynomial-Size Constant-Width DNFs

This module proves unconditionally (under standard Lean axioms) Sherstov's theorem that for every
$\delta > 0$ and $c \ge 1$, there exist constants $k \in \mathbb{N}$, $C > 0$, and $n_0 \ge 2$
such that every $n \ge n_0$ admits a DNF formula $\varphi$ on `Fin n` of size at most $n^k$ and
width at most $k$ with
$\widetilde{\deg}_{1 - n^{-c}}(\varphi) > C n^{1 - \delta}$.

The proof constructs a Stage-$0$ monotone DNF $\mathrm{AND}_q \circ \mathrm{OR}_M^q$ attaining
exponent $\alpha_0 = 1/6$ at arbitrary polynomial error $N^{-c_0}$, iterates
`sherstov_dnf_boost_step` to drive the exponent $\alpha_j$ arbitrarily close to $1$ while
maintaining bounded jump ratios on the variable-count sequence, and pads to arbitrary $n \ge n_0$.

## Main results

* `PaperLib.QueryComplexity.sherstov_dnf_high_large_error_apdeg`: Sherstov's near-linear
  large-error approximate degree lower bound for polynomial-size, constant-width DNFs.

## References

* [A. A. Sherstov, *The approximate degree of DNF and CNF formulas*, SIAM J. Comput. 54(3) (2025),
  pp. 702–774; DOI: 10.1137/23M1614536]
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString Cslib.Logic.PL Polynomial

namespace PaperLib.QueryComplexity

/-! ### Symmetric Boolean lift of Family A (for Stage 0) -/

private noncomputable def symFamilyADual (B c d M : ℕ) (x : BitString M) : ℝ :=
  familyADual B c d (weight x) / (Nat.choose M (weight x) : ℝ)

private lemma symFamilyADual_spec {B c d M : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c) (hd : 1 ≤ d)
    (hM : c * d ^ 2 ≤ M) :
    let ρ := symFamilyADual B c d M
    (l1Norm ρ = 1) ∧
    (PureHighDegree ρ d) ∧
    (∑ x : BitString M, ρ x = 0) ∧
    (∀ x : BitString M, weight x = 0 → signedComponent ρ true x = 0) ∧
    (∑ x : BitString M, signedComponent ρ false x * (if 1 ≤ weight x then (1 : ℝ) else 0) ≤
      2 / (B : ℝ)) := by
  intro ρ
  set S := familyASupport B c d
  set ω := familyADual B c d
  obtain ⟨hω_l1, hω_orth, hω0, _, hω_err, _, _⟩ := familyADual_spec hB hc hd
  have hS_sub : S ⊆ Finset.range (M + 1) :=
    (familyASupport_subset_range (by omega) (by omega) hd).trans
      (Finset.range_mono (Nat.succ_le_succ hM))
  have hω_zero : ∀ t, t ∉ S → ω t = 0 := fun t ht => familyADual_eq_zero_of_not_mem B c d t ht
  have hlayer : ∀ g : ℕ → ℝ, ∑ x : BitString M, ρ x * g (weight x) = ∑ t ∈ S, ω t * g t := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := weight)
      (t := Finset.range (M + 1))
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [Fintype.card_fin] using weight_le (x := x))))]
    have hgroup : ∀ h ∈ Finset.range (M + 1),
        ∑ x ∈ Finset.univ.filter (fun x : BitString M => weight x = h), ρ x * g (weight x) =
          ω h * g h := by
      intro h hh
      have hhM : h ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hcard : #{x : BitString M | weight x = h} = Nat.choose M h := by
        simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin M) h
      have hcongr : ∑ x ∈ Finset.univ.filter (fun x : BitString M => weight x = h),
            ρ x * g (weight x) =
          ∑ _x ∈ Finset.univ.filter (fun x : BitString M => weight x = h),
            (ω h / (Nat.choose M h : ℝ)) * g h :=
        Finset.sum_congr rfl fun x hx => by
          have hw := (Finset.mem_filter.mp hx).2; simp only [ρ, symFamilyADual, hw]; rfl
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
      have hne : (Nat.choose M h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hhM).ne'
      field_simp [hne]
    rw [Finset.sum_congr rfl hgroup]
    exact (Finset.sum_subset hS_sub fun t _ hnot => by rw [hω_zero t hnot, zero_mul]).symm
  have hlayer_abs : ∀ g : ℕ → ℝ, ∑ x : BitString M, |ρ x| * g (weight x) =
      ∑ t ∈ S, |ω t| * g t := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := weight)
      (t := Finset.range (M + 1))
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [Fintype.card_fin] using weight_le (x := x))))]
    have hgroup : ∀ h ∈ Finset.range (M + 1),
        ∑ x ∈ Finset.univ.filter (fun x : BitString M => weight x = h), |ρ x| * g (weight x) =
          |ω h| * g h := by
      intro h hh
      have hhM : h ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hcard : #{x : BitString M | weight x = h} = Nat.choose M h := by
        simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin M) h
      have hpos : (0 : ℝ) < (Nat.choose M h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hhM)
      have hcongr : ∑ x ∈ Finset.univ.filter (fun x : BitString M => weight x = h),
            |ρ x| * g (weight x) =
          ∑ _x ∈ Finset.univ.filter (fun x : BitString M => weight x = h),
            (|ω h| / (Nat.choose M h : ℝ)) * g h :=
        Finset.sum_congr rfl fun x hx => by
          have hw := (Finset.mem_filter.mp hx).2
          simp only [ρ, symFamilyADual, hw, abs_div, abs_of_pos hpos]; rfl
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hpos.ne']
    rw [Finset.sum_congr rfl hgroup]
    exact (Finset.sum_subset hS_sub fun t _ hnot => by rw [hω_zero t hnot, abs_zero, zero_mul]).symm
  have hl1 : l1Norm ρ = 1 := by
    rw [l1Norm_eq_sum]
    have h1 := hlayer_abs (fun _ => 1)
    simp only [mul_one] at h1
    exact h1.trans hω_l1
  have hbal : ∑ x : BitString M, ρ x = 0 := by
    have h0 : ∑ t ∈ S, ω t = 0 := by simpa using hω_orth 1 (by simp)
    have h1 := hlayer (fun _ => 1)
    simp only [mul_one] at h1
    exact h1.trans h0
  have hphd : PureHighDegree ρ d := by
    rw [pureHighDegree_iff_fourierCoeff]
    intro T hT
    have hinner0 : innerSum ρ (chi ℝ T) = 0 := by
      have hp : chi ℝ T ∈ lowDegree ℝ (Fin M) d := lowDegree_mono hT (chi_mem_lowDegree T)
      obtain ⟨q, hq_deg, hq_avg⟩ := exists_natDegree_le_eval_eq_layerAverage hp
      rw [innerSum_eq_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := weight)
        (t := Finset.range (M + 1))
        (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          simpa [Fintype.card_fin] using weight_le (x := x))))]
      have hgroup : ∀ h ∈ Finset.range (M + 1),
          ∑ x ∈ Finset.univ.filter (fun x : BitString M => weight x = h), ρ x * chi ℝ T x =
            ω h * q.eval (h : ℝ) := by
        intro h hh
        have hhM : h ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
        have hcard : #{x : BitString M | weight x = h} = Nat.choose M h := by
          simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin M) h
        have havg : ∑ x ∈ Finset.univ.filter (fun x : BitString M => weight x = h), chi ℝ T x =
            (Nat.choose M h : ℝ) * q.eval (h : ℝ) := by
          have h1 := hq_avg h (by simpa [Fintype.card_fin] using hhM)
          rw [layerAverage, expect_eq_sum_div_card, hcard] at h1
          have hne : (Nat.choose M h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hhM).ne'
          rw [eq_div_iff hne] at h1; linarith
        have hcongr : ∑ x ∈ Finset.univ.filter (fun x : BitString M => weight x = h),
              ρ x * chi ℝ T x =
            (ω h / (Nat.choose M h : ℝ)) *
              ∑ x ∈ Finset.univ.filter (fun x : BitString M => weight x = h), chi ℝ T x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => by
            have hw := (Finset.mem_filter.mp hx).2; simp only [ρ, symFamilyADual, hw]; rfl
        rw [hcongr, havg]
        have hne : (Nat.choose M h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hhM).ne'
        field_simp [hne]
      rw [Finset.sum_congr rfl hgroup]
      have hsub : ∑ h ∈ Finset.range (M + 1), ω h * q.eval (h : ℝ) =
          ∑ t ∈ S, ω t * q.eval (t : ℝ) :=
        (Finset.sum_subset hS_sub fun t _ hnot => by rw [hω_zero t hnot, zero_mul]).symm
      rw [hsub]
      exact hω_orth q (hq_deg.trans (Nat.le_succ d))
    rw [innerSum_chi_eq_two_pow_mul_fourierCoeff] at hinner0
    exact (mul_eq_zero.mp hinner0).resolve_left (by positivity)
  have hzero_neg : ∀ x : BitString M, weight x = 0 → signedComponent ρ true x = 0 := by
    intro x hx
    have hpos : 0 < ρ x := by
      simp only [ρ, symFamilyADual, hx, Nat.choose_zero_right, Nat.cast_one, div_one]
      exact hω0
    rw [signedComponent_eq, signVal_true, neg_one_mul, abs_of_pos hpos]; ring
  have herr : ∑ x : BitString M, signedComponent ρ false x * (if 1 ≤ weight x then (1 : ℝ) else 0) ≤
      2 / (B : ℝ) := by
    have hrew : ∑ x : BitString M, signedComponent ρ false x * (if 1 ≤
      weight x then (1 : ℝ) else 0) =
        ∑ t ∈ S, (|ω t| + ω t) * (if 1 ≤ t then (1 : ℝ) else 0) := by
      have h1 : ∀ x : BitString M,
          signedComponent ρ false x * (if 1 ≤ weight x then (1 : ℝ) else 0) =
            |ρ x| * (if 1 ≤ weight x then (1 : ℝ) else 0) +
              ρ x * (if 1 ≤ weight x then (1 : ℝ) else 0) := fun x => by
        rw [signedComponent_eq, signVal_false, one_mul, add_mul]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, hlayer_abs (fun t => if 1 ≤ t then (1 : ℝ) else 0),
        hlayer (fun t => if 1 ≤ t then (1 : ℝ) else 0), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not S (fun t => 1 ≤ t ∧ 0 < ω t)]
    have hnot : ∑ t ∈ S with ¬ (1 ≤ t ∧
      0 < ω t), (|ω t| + ω t) * (if 1 ≤ t then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have hcond := (Finset.mem_filter.mp ht).2
        by_cases h1 : 1 ≤ t
        · have hle : ω t ≤ 0 := by by_contra hgt; push Not at hgt; exact hcond ⟨h1, hgt⟩
          rw [abs_of_nonpos hle]; ring
        · simp [h1]
    rw [hnot, add_zero]
    have hpos_sum : ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, (|ω t| + ω t) * (if 1 ≤ t then (1 : ℝ) else 0) =
        2 * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, ω t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => by
        obtain ⟨h1, hpos⟩ := (Finset.mem_filter.mp ht).2
        rw [abs_of_pos hpos]; simp [h1]; ring
    rw [hpos_sum]
    have h2 : 2 * (1 / (B : ℝ)) = 2 / (B : ℝ) := by ring
    linarith [hω_err]
  exact ⟨hl1, hphd, hbal, hzero_neg, herr⟩

/-! ### Stage-by-stage exponent recurrence and invariant -/

private noncomputable def αSeq (t : ℕ) : ℕ → ℝ
  | 0 => 1 / 6
  | j + 1 => ((1 + 2 * αSeq t j) / 3) / (1 + 3 / (t : ℝ))

private lemma αSeq_bounds {t : ℕ} (ht : 4 ≤ t) (j : ℕ) :
    1 / 6 ≤ αSeq t j ∧ αSeq t j < 1 / (1 + 9 / (t : ℝ)) := by
  have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden : 0 < 1 + 3 / (t : ℝ) := by positivity
  have hstar_den : 0 < 1 + 9 / (t : ℝ) := by positivity
  induction j with
  | zero =>
    constructor
    · exact le_rfl
    · simp only [αSeq]
      rw [div_lt_div_iff₀ (by norm_num) hstar_den]
      have h9 : 9 / (t : ℝ) ≤ 9 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
  | succ j ih =>
    obtain ⟨hlo, hhi⟩ := ih
    simp only [αSeq]
    constructor
    · rw [le_div_iff₀ hden]
      have h3 : 3 / (t : ℝ) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · rw [div_lt_iff₀ hden]
      have heq : (1 / (1 + 9 / (t : ℝ))) * (1 + 3 / (t : ℝ)) =
          (1 + 2 * (1 / (1 + 9 / (t : ℝ)))) / 3 := by
        have htne : (t : ℝ) ≠ 0 := by positivity
        field_simp [htne, hstar_den.ne']; ring
      rw [heq]; linarith

private lemma αSeq_gap {t : ℕ} (ht : 4 ≤ t) (j : ℕ) :
    1 / (1 + 9 / (t : ℝ)) - αSeq t j ≤ (2 / 3 : ℝ) ^ j := by
  have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden : 1 ≤ 1 + 3 / (t : ℝ) := by
    have : 0 ≤ 3 / (t : ℝ) := by positivity
    linarith
  have hstar_den : 0 < 1 + 9 / (t : ℝ) := by positivity
  induction j with
  | zero =>
    simp only [αSeq, pow_zero]
    have hle1 : 1 / (1 + 9 / (t : ℝ)) ≤ 1 := by
      rw [div_le_one hstar_den]
      have : 0 ≤ 9 / (t : ℝ) := by positivity
      linarith
    linarith
  | succ j ih =>
    have hhi := (αSeq_bounds ht j).2
    have heq : 1 / (1 + 9 / (t : ℝ)) - αSeq t (j + 1) =
        (2 / (3 * (1 + 3 / (t : ℝ)))) * (1 / (1 + 9 / (t : ℝ)) - αSeq t j) := by
      simp only [αSeq]
      have htne : (t : ℝ) ≠ 0 := by positivity
      have hden_ne : 1 + 3 / (t : ℝ) ≠ 0 := by linarith
      field_simp [htne, hstar_den.ne', hden_ne]; ring
    rw [heq, pow_succ']
    have hcoef : 2 / (3 * (1 + 3 / (t : ℝ))) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hdiff_nn : 0 ≤ 1 / (1 + 9 / (t : ℝ)) - αSeq t j := by linarith
    exact mul_le_mul hcoef ih hdiff_nn (by norm_num)

private def StageSpec (_t : ℕ) (α c_err : ℝ) : Prop :=
  ∃ (Nseq : ℕ → ℕ) (k A r₀ : ℕ) (C : ℝ),
    1 ≤ k ∧ 0 < C ∧ 2 ≤ A ∧
    (∀ r, r₀ ≤ r → 2 ^ r ≤ Nseq r ∧ Nseq r ≤ Nseq (r + 1) ∧ Nseq (r + 1) ≤ A * Nseq r) ∧
    (∀ r, r₀ ≤ r →
      ∃ (g : DNF (Fin (Nseq r))) (d : ℕ) (ψ : BitString (Nseq r) → ℝ),
        IsMonotoneDNF g ∧
        g.length ≤ (Nseq r) ^ k ∧
        (∀ u ∈ g, u.length ≤ k) ∧
        C * (Nseq r : ℝ) ^ α ≤ (d : ℝ) ∧
        l1Norm ψ = 1 ∧
        PureHighDegree ψ d ∧
        1 - (Nseq r : ℝ) ^ (-c_err) < innerSum ψ (fun x => signVal (g.eval x)))

/-! ### Stage 0: base monotone DNF (`α₀ = 1 / 6`) -/

private lemma sherstov_dnf_base_stage {t : ℕ} (c₀ : ℝ) (hc₀ : 1 ≤ c₀) :
    StageSpec t (αSeq t 0) c₀ := by
  set q := Nat.ceil (2 * c₀) + 4
  have hq6 : 6 ≤ q := by
    have h2 : (2 : ℝ) ≤ (Nat.ceil (2 * c₀) : ℝ) :=
      (by linarith : (2 : ℝ) ≤ 2 * c₀).trans (Nat.le_ceil _)
    have h2' : 2 ≤ Nat.ceil (2 * c₀) := by exact_mod_cast h2
    omega
  set r₀ := 13 * q + (Nat.clog 2 q + 1) * Nat.ceil c₀ + 20
  let Nseq : ℕ → ℕ := fun r => q * 2 ^ (6 * r)
  set C : ℝ := (q : ℝ) ^ (-(1 / 6 : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  refine ⟨Nseq, q, 64, r₀, C, by omega, hC_pos, by norm_num, ?_, ?_⟩
  · intro r hr
    refine ⟨?_, ?_, ?_⟩
    · calc 2 ^ r ≤ 2 ^ (6 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q * 2 ^ (6 * r) := Nat.le_mul_of_pos_left _ (by omega)
    · exact Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp only [Nseq]
      have hpow : 2 ^ (6 * (r + 1)) = 64 * 2 ^ (6 * r) := by
        rw [show 6 * (r + 1) = 6 * r + 6 by omega, pow_add]; ring
      rw [hpow]; linarith
  · intro r hr
    set M := 2 ^ (6 * r)
    set d_A := 2 ^ r
    set B := 2 ^ (4 * r - 12)
    set c_A := 100 * B
    have hB20 : 20 ≤ B :=
      (show 20 ≤ 2 ^ 5 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hd1 : 1 ≤ d_A := Nat.one_le_two_pow
    have hM_ge : c_A * d_A ^ 2 ≤ M := by
      have h1 : B * d_A ^ 2 = 2 ^ (6 * r - 12) := by
        simp only [B, d_A, ← pow_mul, ← pow_add]; congr 1; omega
      have h2 : 100 ≤ 2 ^ 12 := by norm_num
      calc c_A * d_A ^ 2 = 100 * (B * d_A ^ 2) := by simp only [c_A]; ring
        _ = 100 * 2 ^ (6 * r - 12) := by rw [h1]
        _ ≤ 2 ^ 12 * 2 ^ (6 * r - 12) := Nat.mul_le_mul_right _ h2
        _ = 2 ^ (6 * r) := by rw [← pow_add]; congr 1; omega
    let g : DNF (Fin (q * M)) := andOrDNF q M
    let ρ : BitString M → ℝ := symFamilyADual B c_A d_A M
    obtain ⟨hρ_l1, hρ_phd, hρ_bal, hρ_zero, hρ_err⟩ := symFamilyADual_spec hB20 le_rfl hd1 hM_ge
    let blk : BitString (q * M) → Fin q → BitString M := fun x i j => x (finProdFinEquiv (i, j))
    let blockEquiv : BitString (q * M) ≃ (Fin q → BitString M) :=
      (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
    have hblk_eq : ∀ x, blockEquiv x = blk x := fun x => by funext i j; simp [blockEquiv, blk]
    let ψ : BitString (q * M) → ℝ := fun x =>
      (1 / 2 : ℝ) * ((∏ i : Fin q, signedComponent ρ false (blk x i)) -
        (∏ i : Fin q, signedComponent ρ true (blk x i)))
    have hdisj : ∀ x : BitString (q * M),
        (∏ i : Fin q, signedComponent ρ false (blk x i)) *
          (∏ i : Fin q, signedComponent ρ true (blk x i)) = 0 := fun x => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin q))
        (signedComponent_mul_disjoint ρ (by decide) _)
    have hprod_sum1 : ∀ b_sign : Bool,
        ∑ x : BitString (q * M), ∏ i : Fin q, signedComponent ρ b_sign (blk x i) = 1 :=
          fun b_sign => by
      have heq := Fintype.sum_equiv blockEquiv
        (fun x : BitString (q * M) => ∏ i : Fin q, signedComponent ρ b_sign (blk x i))
        (fun X : Fin q → BitString M => ∏ i : Fin q, signedComponent ρ b_sign (X i))
        (fun x => by simp [hblk_eq x])
      rw [heq, ← Fintype.prod_sum (fun (_ : Fin q) (y : BitString M) => signedComponent ρ b_sign y)]
      exact Finset.prod_eq_one fun _ _ =>
        sum_signedComponent (by simpa [l1Norm_eq_sum] using hρ_l1) hρ_bal b_sign
    have hψ_l1 : l1Norm ψ = 1 := by
      rw [l1Norm_eq_sum]
      have habs : ∀ x : BitString (q * M),
          |ψ x| = (1 / 2 : ℝ) * ((∏ i : Fin q, signedComponent ρ false (blk x i)) +
            (∏ i : Fin q, signedComponent ρ true (blk x i))) := fun x => by
        set a := ∏ i : Fin q, signedComponent ρ false (blk x i)
        set b := ∏ i : Fin q, signedComponent ρ true (blk x i)
        have ha : 0 ≤ a := Finset.prod_nonneg fun _ _ => signedComponent_nonneg _ _ _
        have hb : 0 ≤ b := Finset.prod_nonneg fun _ _ => signedComponent_nonneg _ _ _
        have hψ_eq : ψ x = (1 / 2 : ℝ) * (a - b) := rfl
        rcases mul_eq_zero.mp (hdisj x) with ha0 | hb0
        · change a = 0 at ha0
          rw [hψ_eq, ha0, zero_sub, zero_add, abs_mul, abs_neg, abs_of_nonneg hb]; norm_num
        · change b = 0 at hb0
          rw [hψ_eq, hb0, sub_zero, add_zero, abs_mul, abs_of_nonneg ha]; norm_num
      simp_rw [habs, ← Finset.mul_sum, Finset.sum_add_distrib, hprod_sum1]
      norm_num
    have hψ_phd : PureHighDegree ψ d_A := by
      rw [pureHighDegree_iff_fourierCoeff]
      intro S hS
      have hinner0 : innerSum ψ (chi ℝ S) = 0 := by
        let S_blk : Fin q → Finset (Fin M) := fun i =>
          Finset.univ.filter fun j : Fin M => finProdFinEquiv (i, j) ∈ S
        have hchi_split : ∀ x : BitString (q * M),
            chi ℝ S x = ∏ i : Fin q, chi ℝ (S_blk i) (blk x i) := fun x => by
          simp only [chi_eq_prod_signVal]
          have hL : ∏ idx ∈ S, signVal (x idx) =
              ∏ idx : Fin (q * M), if idx ∈ S then signVal (x idx) else 1 := by
            rw [Finset.prod_ite_mem, Finset.univ_inter]
          rw [hL]
          rw [← Fintype.prod_equiv finProdFinEquiv
            (fun p : Fin q × Fin M =>
              if finProdFinEquiv p ∈ S then signVal (x (finProdFinEquiv p)) else 1)
            (fun idx : Fin (q * M) => if idx ∈ S then signVal (x idx) else 1)
            (fun _ => rfl), Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hR : ∏ j ∈ S_blk i, signVal (blk x i j) =
              ∏ j : Fin M, if j ∈ S_blk i then signVal (blk x i j) else 1 := by
            rw [Finset.prod_ite_mem, Finset.univ_inter]
          rw [hR]
          refine Finset.prod_congr rfl fun j _ => by simp [S_blk, blk]
        have hS_blk_card : ∀ i : Fin q, #(S_blk i) ≤ d_A := fun i => by
          have hsub : (S_blk i).image (fun j => finProdFinEquiv (i, j)) ⊆ S := by
            intro idx hidx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hidx
            exact (Finset.mem_filter.mp hj).2
          have hinj : Function.Injective (fun j : Fin M => finProdFinEquiv (i, j)) :=
            fun j₁ j₂ h => (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
          rw [← Finset.card_image_of_injective (S_blk i) hinj]
          exact (Finset.card_le_card hsub).trans hS
        rw [innerSum_eq_sum]
        have hstep : ∀ x : BitString (q * M),
            ψ x * chi ℝ S x =
              (1 / 2 : ℝ) * ((∏ i : Fin q,
                signedComponent ρ false (blk x i) * chi ℝ (S_blk i) (blk x i)) -
                (∏ i : Fin q, signedComponent ρ true (blk x i) * chi ℝ (S_blk i) (blk x i))) :=
                  fun x => by
          simp only [ψ, hchi_split x, Finset.prod_mul_distrib]; ring
        simp_rw [hstep, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hrew : ∀ b_sign : Bool,
            ∑ x : BitString (q * M),
              ∏ i : Fin q, signedComponent ρ b_sign (blk x i) * chi ℝ (S_blk i) (blk x i) =
            ∏ i : Fin q, ∑ y : BitString M, signedComponent ρ b_sign y * chi ℝ (S_blk i) y :=
              fun b_sign => by
          have heq := Fintype.sum_equiv blockEquiv
            (fun x : BitString (q * M) =>
              ∏ i : Fin q, signedComponent ρ b_sign (blk x i) * chi ℝ (S_blk i) (blk x i))
            (fun X : Fin q → BitString M =>
              ∏ i : Fin q, signedComponent ρ b_sign (X i) * chi ℝ (S_blk i) (X i))
            (fun x => by simp [hblk_eq x])
          rw [heq, ← Fintype.prod_sum (fun i y => signedComponent ρ b_sign y * chi ℝ (S_blk i) y)]
        rw [hrew false, hrew true]
        have heq_i : ∀ i : Fin q,
            ∑ y : BitString M, signedComponent ρ false y * chi ℝ (S_blk i) y =
            ∑ y : BitString M, signedComponent ρ true y * chi ℝ (S_blk i) y := by
          intro i
          have h0 : innerSum ρ (chi ℝ (S_blk i)) = 0 := by
            rw [innerSum_chi_eq_two_pow_mul_fourierCoeff,
              (pureHighDegree_iff_fourierCoeff ρ d_A).mp hρ_phd (S_blk i) (hS_blk_card i), mul_zero]
          have hdiff : (∑ y : BitString M, signedComponent ρ false y * chi ℝ (S_blk i) y) -
                (∑ y : BitString M, signedComponent ρ true y * chi ℝ (S_blk i) y) =
              2 * innerSum ρ (chi ℝ (S_blk i)) := by
            rw [← Finset.sum_sub_distrib, innerSum_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by
              simp only [signedComponent_eq, signVal_false, signVal_true]; ring
          linarith
        rw [Finset.prod_congr rfl fun i _ => heq_i i, sub_self, mul_zero]
      rw [innerSum_chi_eq_two_pow_mul_fourierCoeff] at hinner0
      exact (mul_eq_zero.mp hinner0).resolve_left (by positivity)
    have hψ_corr : 1 - (Nseq r : ℝ) ^ (-c₀) < innerSum ψ (fun x => signVal (g.eval x)) := by
      have hg_iff : ∀ x : BitString (q * M),
          g.eval x = true ↔ ∀ i : Fin q, 1 ≤ weight (blk x i) := fun x => by
        rw [eval_andOrDNF, decide_eq_true_eq]
        refine forall_congr' fun i => ?_
        constructor
        · rintro ⟨j, hj⟩
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        · intro h1
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < weight (blk x i))
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      have hneg_part : ∑ x : BitString (q * M),
          (∏ i : Fin q, signedComponent ρ true (blk x i)) * signVal (g.eval x) = -1 := by
        have hcongr : ∑ x : BitString (q * M),
              (∏ i : Fin q, signedComponent ρ true (blk x i)) * signVal (g.eval x) =
            ∑ x : BitString (q * M), -(∏ i : Fin q, signedComponent ρ true (blk x i)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : g.eval x = true
          · rw [hx, signVal_true]; ring
          · have hex : ∃ i₀ : Fin q, weight (blk x i₀) = 0 := by
              rw [hg_iff] at hx; push Not at hx; obtain ⟨i₀, hi₀⟩ := hx; exact ⟨i₀, by omega⟩
            obtain ⟨i₀, hi₀⟩ := hex
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hρ_zero _ hi₀)]; ring
        rw [hcongr, Finset.sum_neg_distrib, hprod_sum1 true]
      have hpos_part : 1 - 2 * (2 / (B : ℝ)) ^ q ≤ ∑ x : BitString (q * M),
          (∏ i : Fin q, signedComponent ρ false (blk x i)) * signVal (g.eval x) := by
        have hdiff : 1 - ∑ x : BitString (q * M),
              (∏ i : Fin q, signedComponent ρ false (blk x i)) * signVal (g.eval x) =
            2 * ∑ x : BitString (q * M), (∏ i : Fin q, signedComponent ρ false (blk x i)) *
              (if g.eval x = true then (1 : ℝ) else 0) := by
          calc 1 - ∑ x : BitString (q * M),
                (∏ i : Fin q, signedComponent ρ false (blk x i)) * signVal (g.eval x)
              = (∑ x : BitString (q * M), ∏ i : Fin q, signedComponent ρ false (blk x i)) -
                ∑ x : BitString (q * M),
                  (∏ i : Fin q, signedComponent ρ false (blk x i)) * signVal (g.eval x) := by
                  rw [hprod_sum1 false]
            _ = 2 * ∑ x : BitString (q * M), (∏ i : Fin q, signedComponent ρ false (blk x i)) *
                  (if g.eval x = true then (1 : ℝ) else 0) := by
                  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => by
                    cases g.eval x
                    · simp [signVal_false]
                    · simp [signVal_true]; ring
        have hbad : ∑ x : BitString (q * M), (∏ i : Fin q, signedComponent ρ false (blk x i)) *
              (if g.eval x = true then (1 : ℝ) else 0) ≤ (2 / (B : ℝ)) ^ q := by
          have heq := Fintype.sum_equiv blockEquiv
            (fun x : BitString (q * M) => (∏ i : Fin q, signedComponent ρ false (blk x i)) *
              (if g.eval x = true then (1 : ℝ) else 0))
            (fun X : Fin q → BitString M =>
              ∏ i : Fin q, (signedComponent ρ false (X i) * if 1 ≤
                weight (X i) then (1 : ℝ) else 0))
            (fun x => by
              simp only [hblk_eq x, Finset.prod_mul_distrib]
              by_cases hx : g.eval x = true
              · have hall := (hg_iff x).mp hx
                rw [ite_eq_left_iff.mpr fun h => absurd hx h, mul_one]
                have h1 : (∏ i : Fin q, if 1 ≤ weight (blk x i) then (1 : ℝ) else 0) = 1 :=
                  Finset.prod_eq_one fun i _ => by simp [hall i]
                rw [h1, mul_one]
              · rw [ite_eq_right_iff.mpr fun h => absurd h hx, mul_zero]
                rw [hg_iff] at hx; push Not at hx; obtain ⟨i₀, hi₀⟩ := hx
                have hnot : ¬ 1 ≤ weight (blk x i₀) := by omega
                have h0 : (∏ i : Fin q, if 1 ≤ weight (blk x i) then (1 : ℝ) else 0) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hnot])
                rw [h0, mul_zero])
          rw [heq, ← Fintype.prod_sum (fun (_ : Fin q) (y : BitString M) =>
            signedComponent ρ false y * if 1 ≤ weight y then (1 : ℝ) else 0)]
          calc ∏ _i : Fin q, ∑ y : BitString M,
                  signedComponent ρ false y * (if 1 ≤ weight y then (1 : ℝ) else 0)
              ≤ ∏ _i : Fin q, (2 / (B : ℝ)) :=
                Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun y _ =>
                  mul_nonneg (signedComponent_nonneg _ _ _) (by split_ifs <;> norm_num))
                  (fun _ _ => hρ_err)
            _ = (2 / (B : ℝ)) ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        linarith
      have hcorr_ge : 1 - (2 / (B : ℝ)) ^ q ≤ innerSum ψ (fun x => signVal (g.eval x)) := by
        rw [innerSum_eq_sum]
        have hrew : ∑ x : BitString (q * M), ψ x * signVal (g.eval x) =
            (1 / 2 : ℝ) * ((∑ x, (∏ i : Fin q,
              signedComponent ρ false (blk x i)) * signVal (g.eval x)) -
              (∑ x, (∏ i : Fin q, signedComponent ρ true (blk x i)) * signVal (g.eval x))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by simp only [ψ]; ring
        rw [hrew, hneg_part]; linarith
      have herr_lt : (2 / (B : ℝ)) ^ q < (Nseq r : ℝ) ^ (-c₀) := by
        have h2B : (2 / (B : ℝ)) ^ q = ((2 : ℝ) ^ ((4 * r - 13) * q))⁻¹ := by
          have h1 : (2 / (B : ℝ)) = ((2 : ℝ) ^ (4 * r - 13))⁻¹ := by
            simp only [B, Nat.cast_pow, Nat.cast_ofNat]
            have hsplit : (2 : ℝ) ^ (4 * r - 12) = 2 * (2 : ℝ) ^ (4 * r - 13) := by
              rw [← pow_succ']; congr 1; omega
            rw [hsplit]; field_simp
          rw [h1, inv_pow, ← pow_mul]
        have hN_pow : (Nseq r : ℝ) ^ c₀ ≤ (2 : ℝ) ^ ((Nat.clog 2 q + 6 * r) * Nat.ceil c₀) := by
          have hN_le : (Nseq r : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 q + 6 * r) := by
            have hnat : q * 2 ^ (6 * r) ≤ 2 ^ (Nat.clog 2 q + 6 * r) := by
              rw [pow_add]
              exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num : 1 < 2) q)
            exact_mod_cast hnat
          have h1 : (Nseq r : ℝ) ^ c₀ ≤ ((2 : ℝ) ^ (Nat.clog 2 q + 6 * r)) ^ c₀ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by linarith)
          have h2 : ((2 : ℝ) ^ (Nat.clog 2 q + 6 * r)) ^ c₀ ≤
              ((2 : ℝ) ^ (Nat.clog 2 q + 6 * r)) ^ (Nat.ceil c₀ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 q + 6 * r) := by
                exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (Nat.clog 2 q + 6 * r))
              exact this) (Nat.le_ceil c₀)
          refine h1.trans (h2.trans ?_)
          rw [Real.rpow_natCast, ← pow_mul]
        have hexp_lt : (Nat.clog 2 q + 6 * r) * Nat.ceil c₀ < (4 * r - 13) * q := by
          have h2ceil : 2 * Nat.ceil c₀ ≤ Nat.ceil (2 * c₀) + 1 := by
            have hlt : (Nat.ceil c₀ : ℝ) - 1 < c₀ := by
              have h1 := Nat.ceil_lt_add_one (show 0 ≤ c₀ by linarith)
              linarith
            have h2 : (2 * Nat.ceil c₀ : ℝ) < (Nat.ceil (2 * c₀) : ℝ) + 2 := by
              linarith [Nat.le_ceil (2 * c₀)]
            have hnat : 2 * Nat.ceil c₀ < Nat.ceil (2 * c₀) + 2 := by exact_mod_cast h2
            omega
          have h4q : 6 * Nat.ceil c₀ + 13 ≤ 4 * q := by simp only [q]; omega
          have h1 : (Nat.clog 2 q + 6 * r) * Nat.ceil c₀ =
              Nat.clog 2 q * Nat.ceil c₀ + r * (6 * Nat.ceil c₀) := by ring
          have h2 : (4 * r - 13) * q + 13 * q = r * (4 * q) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]; ring
          have h3 : r * (6 * Nat.ceil c₀) + 13 * r ≤ r * (4 * q) := by
            have := Nat.mul_le_mul_left r h4q; linarith
          have h5 : Nat.clog 2 q * Nat.ceil c₀ + 13 * q < 13 * r := by
            have : Nat.clog 2 q * Nat.ceil c₀ ≤ (Nat.clog 2 q + 1) * Nat.ceil c₀ :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        have hlt_pow : (2 : ℝ) ^ ((Nat.clog 2 q + 6 * r) * Nat.ceil c₀) <
            (2 : ℝ) ^ ((4 * r - 13) * q) := by
          exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hexp_lt
        rw [h2B, Real.rpow_neg (Nat.cast_nonneg _)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by positivity)) _)
          (lt_of_le_of_lt hN_pow hlt_pow)
      linarith
    have hdeg_ge : C * (Nseq r : ℝ) ^ (αSeq t 0) ≤ (d_A : ℝ) := by
      simp only [C, Nseq, αSeq, d_A, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.mul_rpow (Nat.cast_nonneg q) (by positivity), ← mul_assoc,
        ← Real.rpow_add (Nat.cast_pos.mpr (by omega)), neg_add_cancel, Real.rpow_zero, one_mul,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp : ((6 * r : ℕ) : ℝ) * (1 / 6 : ℝ) = (r : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hlen : g.length ≤ (Nseq r) ^ q := by
      rw [length_andOrDNF]
      exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left M (by omega)) q
    exact ⟨g, d_A, ψ, isMonotoneDNF_andOrDNF q M, hlen,
      fun u hu => (width_andOrDNF q M u hu).le, hdeg_ge, hψ_l1, hψ_phd, hψ_corr⟩

/-! ### Inductive boosting step on `StageSpec` -/

private lemma nat_clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a) (Nat.le_pow_clog (by norm_num) b)

private lemma two_pow_clog_le_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; simp
  · have hpos : 1 ≤ Nat.clog 2 n := by
      have : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
      omega
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hsplit : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

private lemma one_le_boostDim {t N : ℕ} (ht : 1 ≤ t) (hN : 1 ≤ N) : 1 ≤ boostDim t N := by
  simp only [boostDim_eq, boostWeightCutoff_eq]
  have hL : 1 ≤ boostBlockLen N := by rw [boostBlockLen_eq]; omega
  have hB : 1 ≤ boostBase t N := one_le_boostBase t N
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) hL) (Nat.mul_pos ht hB)

private lemma le_boostDim {t N : ℕ} (ht : 1 ≤ t) : N ≤ boostDim t N := by
  simp only [boostDim_eq, boostWeightCutoff_eq]
  have hL : 1 ≤ boostBlockLen N := by rw [boostBlockLen_eq]; omega
  have hB : 1 ≤ boostBase t N := one_le_boostBase t N
  have hprod : 1 ≤ 8 * boostBlockLen N * (t * boostBase t N) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hL) (Nat.mul_pos ht hB)
  calc N = N * 1 := (mul_one N).symm
    _ ≤ N * (8 * boostBlockLen N * (t * boostBase t N)) := Nat.mul_le_mul_left N hprod
    _ = 8 * N * boostBlockLen N * (t * boostBase t N) := by ring

private lemma boostDim_rpow_bounds {t N : ℕ} (ht : 4 ≤ t) (hN : 2 ^ 30 ≤ N)
    (h64 : (64 * t) ^ 3 ≤ N) :
    (boostDim t N : ℝ) ≤ (64 * (t : ℝ)) ^ 3 * (N : ℝ) ^ (1 + 3 / (t : ℝ)) ∧
      (boostDim t N : ℝ) ≤ (N : ℝ) ^ 4 := by
  set u := Nat.clog 2 N
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hL_rpow : (boostBlockLen N : ℝ) ≤ 64 * (t : ℝ) * (N : ℝ) ^ (1 / (t : ℝ)) := by
    have hpow_le : (2 : ℝ) ^ (u / t) ≤ (2 * (N : ℝ)) ^ (1 / (t : ℝ)) := by
      have hnat : 2 ^ (t * (u / t)) ≤ 2 * N :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le u t)).trans
          (two_pow_clog_le_two_mul (by omega))
      have hcast : ((2 : ℝ) ^ (u / t)) ^ (t : ℝ) ≤ 2 * (N : ℝ) := by
        rw [Real.rpow_natCast, ← pow_mul, mul_comm]; exact_mod_cast hnat
      have hr1 := Real.rpow_le_rpow (by positivity) hcast
        (show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one] at hr1
      exact hr1
    have h2rpow : (2 * (N : ℝ)) ^ (1 / (t : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / (t : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
      have h21 : (2 : ℝ) ^ (1 / (t : ℝ)) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / (t : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ t))
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h21 (by positivity)
    have hu_le : u ≤ 2 * t * 2 ^ (u / t) := by
      have hdiv := Nat.div_add_mod u t
      have hmod := Nat.mod_lt u (show 0 < t by omega)
      have h1 := nat_le_two_pow (u / t)
      have h2 : 1 ≤ 2 ^ (u / t) := Nat.one_le_two_pow
      have hm1 : t * (u / t) ≤ t * 2 ^ (u / t) := Nat.mul_le_mul_left t h1
      have hm2 : t ≤ t * 2 ^ (u / t) := Nat.le_mul_of_pos_right t h2
      have h2t : 2 * t * 2 ^ (u / t) = t * 2 ^ (u / t) + t * 2 ^ (u / t) := by ring
      omega
    have hL_le : boostBlockLen N ≤ 16 * u := by
      have hu30 : 30 ≤ u := by
        have h1 : Nat.clog 2 (2 ^ 30) ≤ u := Nat.clog_mono_right 2 hN
        simpa [Nat.clog_pow 2 30 (by norm_num)] using h1
      rw [boostBlockLen_eq]; omega
    have hcast : (boostBlockLen N : ℝ) ≤ 32 * (t : ℝ) * (2 : ℝ) ^ (u / t) := by
      have hnat : boostBlockLen N ≤ 32 * t * 2 ^ (u / t) := by
        calc boostBlockLen N ≤ 16 * u := hL_le
          _ ≤ 16 * (2 * t * 2 ^ (u / t)) := Nat.mul_le_mul_left 16 hu_le
          _ = 32 * t * 2 ^ (u / t) := by ring
      exact_mod_cast hnat
    calc (boostBlockLen N : ℝ) ≤ 32 * (t : ℝ) * (2 : ℝ) ^ (u / t) := hcast
      _ ≤ 32 * (t : ℝ) * (2 * (N : ℝ) ^ (1 / (t : ℝ))) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans h2rpow) (by positivity)
      _ = 64 * (t : ℝ) * (N : ℝ) ^ (1 / (t : ℝ)) := by ring
  have hN'_rpow : (boostDim t N : ℝ) ≤ (64 * (t : ℝ)) ^ 3 * (N : ℝ) ^ (1 + 3 / (t : ℝ)) := by
    set L := boostBlockLen N
    set M := N * L
    set v := Nat.clog 2 (M + 1)
    have hL_pos : 1 ≤ L := by simp only [L, boostBlockLen_eq]; omega
    have hM_pos : 1 ≤ M := Nat.mul_pos (by omega) hL_pos
    have hB_le : (boostBase t N : ℝ) ≤ 8 * (M : ℝ) ^ (1 / (t : ℝ)) := by
      have hexp : (v + t - 1) / t ≤ v / t + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have hdiv := Nat.div_add_mod v t
        have hmod := Nat.mod_lt v (show 0 < t by omega)
        have hmul : t * (v / t + 1) = t * (v / t) + t := by ring
        omega
      have hB1 : (boostBase t N : ℝ) ≤ 2 * (2 : ℝ) ^ (v / t) := by
        have hnat : boostBase t N ≤ 2 * 2 ^ (v / t) := by
          rw [boostBase_eq, ← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hnat
      have hpow_le : (2 : ℝ) ^ (v / t) ≤ (4 * (M : ℝ)) ^ (1 / (t : ℝ)) := by
        have hnat : 2 ^ (t * (v / t)) ≤ 4 * M := by
          have h1 := (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le v t)).trans
            (two_pow_clog_le_two_mul (by omega : 1 ≤ M + 1))
          omega
        have hcast : ((2 : ℝ) ^ (v / t)) ^ (t : ℝ) ≤ 4 * (M : ℝ) := by
          rw [Real.rpow_natCast, ← pow_mul, mul_comm]; exact_mod_cast hnat
        have hr1 := Real.rpow_le_rpow (by positivity) hcast
          (show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity)
        rw [← Real.rpow_mul (by positivity),
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hr1
        exact hr1
      have h4rpow : (4 * (M : ℝ)) ^ (1 / (t : ℝ)) ≤ 4 * (M : ℝ) ^ (1 / (t : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg M)]
        have h41 : (4 : ℝ) ^ (1 / (t : ℝ)) ≤ 4 := by
          calc (4 : ℝ) ^ (1 / (t : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                  rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ t))
            _ = 4 := Real.rpow_one 4
        exact mul_le_mul_of_nonneg_right h41 (by positivity)
      calc (boostBase t N : ℝ) ≤ 2 * (2 : ℝ) ^ (v / t) := hB1
        _ ≤ 2 * (4 * (M : ℝ) ^ (1 / (t : ℝ))) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans h4rpow) (by norm_num)
        _ = 8 * (M : ℝ) ^ (1 / (t : ℝ)) := by ring
    have hM_rpow : (M : ℝ) ≤ 64 * (t : ℝ) * (N : ℝ) ^ (1 + 1 / (t : ℝ)) := by
      simp only [M, Nat.cast_mul]
      calc (N : ℝ) * (L : ℝ) ≤ (N : ℝ) * (64 * (t : ℝ) * (N : ℝ) ^ (1 / (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hL_rpow (Nat.cast_nonneg N)
        _ = 64 * (t : ℝ) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / (t : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = 64 * (t : ℝ) * (N : ℝ) ^ (1 + 1 / (t : ℝ)) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]
    have hdim_eq : (boostDim t N : ℝ) = 8 * (t : ℝ) * (M : ℝ) * (boostBase t N : ℝ) := by
      simp only [boostDim_eq, boostWeightCutoff_eq, M, L, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hexp1 : 1 + 1 / (t : ℝ) ≤ 2 := by
      have : 1 / (t : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ t)
      linarith
    have hexp2 : (1 + 1 / (t : ℝ)) * (1 + 1 / (t : ℝ)) ≤ 1 + 3 / (t : ℝ) := by
      have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      have h1 : 1 / (t : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact htR
      have hsq : (1 / (t : ℝ)) * (1 / (t : ℝ)) ≤ 1 / (t : ℝ) :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by rw [one_mul])
      have hexp_eq : (1 + 1 / (t : ℝ)) * (1 + 1 / (t : ℝ)) =
          1 + 2 * (1 / (t : ℝ)) + (1 / (t : ℝ)) * (1 / (t : ℝ)) := by ring
      have h3 : 3 / (t : ℝ) = 3 * (1 / (t : ℝ)) := by ring
      linarith
    have h64t1 : (1 : ℝ) ≤ 64 * (t : ℝ) := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      linarith
    calc (boostDim t N : ℝ) = 8 * (t : ℝ) * (M : ℝ) * (boostBase t N : ℝ) := hdim_eq
      _ ≤ 8 * (t : ℝ) * (M : ℝ) * (8 * (M : ℝ) ^ (1 / (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 64 * (t : ℝ) * ((M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (1 / (t : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = 64 * (t : ℝ) * (M : ℝ) ^ (1 + 1 / (t : ℝ)) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr hM_pos)]
      _ ≤ 64 * (t : ℝ) * (64 * (t : ℝ) * (N : ℝ) ^ (1 + 1 / (t : ℝ))) ^ (1 + 1 / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg M) hM_rpow (by positivity)) (by positivity)
      _ = 64 * (t : ℝ) * ((64 * (t : ℝ)) ^ (1 + 1 / (t : ℝ)) *
            ((N : ℝ) ^ (1 + 1 / (t : ℝ))) ^ (1 + 1 / (t : ℝ))) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ 64 * (t : ℝ) * ((64 * (t : ℝ)) ^ (2 : ℝ) * (N : ℝ) ^ (1 + 3 / (t : ℝ))) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg N)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (Real.rpow_le_rpow_of_exponent_le h64t1 hexp1)
            (Real.rpow_le_rpow_of_exponent_le hN1 hexp2)
            (by positivity) (by positivity)) (by positivity)
      _ = (64 * (t : ℝ)) ^ 3 * (N : ℝ) ^ (1 + 3 / (t : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hN'_le_N4 : (boostDim t N : ℝ) ≤ (N : ℝ) ^ 4 := by
    have h64_le : (64 * (t : ℝ)) ^ 3 ≤ (N : ℝ) ^ 2 := by
      have hcast : (64 * (t : ℝ)) ^ 3 ≤ (N : ℝ) := by exact_mod_cast h64
      calc (64 * (t : ℝ)) ^ 3 ≤ (N : ℝ) := hcast
        _ = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN1 (Nat.cast_nonneg N)
        _ = (N : ℝ) ^ 2 := (sq _).symm
    have hNpow : (N : ℝ) ^ (1 + 3 / (t : ℝ)) ≤ (N : ℝ) ^ 2 := by
      have h1 : 1 + 3 / (t : ℝ) ≤ (2 : ℝ) := by
        have : 3 / (t : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 3 ≤ t)
        linarith
      calc (N : ℝ) ^ (1 + 3 / (t : ℝ)) ≤ (N : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 h1
        _ = (N : ℝ) ^ 2 := by norm_cast
    calc (boostDim t N : ℝ) ≤ (64 * (t : ℝ)) ^ 3 * (N : ℝ) ^ (1 + 3 / (t : ℝ)) := hN'_rpow
      _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := mul_le_mul h64_le hNpow (by positivity) (by positivity)
      _ = (N : ℝ) ^ 4 := by ring
  exact ⟨hN'_rpow, hN'_le_N4⟩

private lemma boostDim_mono {t N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) : boostDim t N₁ ≤ boostDim t N₂ := by
  have hL : boostBlockLen N₁ ≤ boostBlockLen N₂ := by
    simp only [boostBlockLen_eq]
    exact Nat.mul_le_mul_left 8 (Nat.add_le_add_right (Nat.clog_mono_right 2 hle) 16)
  have hW : boostWeightCutoff N₁ ≤ boostWeightCutoff N₂ := by
    simp only [boostWeightCutoff_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 hle) hL
  have hB : boostBase t N₁ ≤ boostBase t N₂ := by
    simp only [boostBase_eq]
    refine Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right ?_)
    have hM := Nat.mul_le_mul hle hL
    have hc := Nat.clog_mono_right 2 (Nat.add_le_add_right hM 1)
    omega
  simp only [boostDim_eq]
  exact Nat.mul_le_mul hW (Nat.mul_le_mul_left t hB)

private lemma boostDim_jump {t A N₁ N₂ : ℕ} (ht : 4 ≤ t) (hA2 : 2 ≤ A)
    (hAN₁ : A ≤ N₁) (hN₂ : N₂ ≤ A * N₁) :
    boostDim t N₂ ≤ 32 * A ^ 2 * boostDim t N₁ := by
  have hL2 : boostBlockLen N₂ ≤ 2 * boostBlockLen N₁ := by
    simp only [boostBlockLen_eq]
    have h1 : Nat.clog 2 N₂ ≤ Nat.clog 2 A + Nat.clog 2 N₁ :=
      (Nat.clog_mono_right 2 hN₂).trans (nat_clog_mul_le A N₁)
    have h2 : Nat.clog 2 A ≤ Nat.clog 2 N₁ := Nat.clog_mono_right 2 hAN₁
    omega
  have hW2 : boostWeightCutoff N₂ ≤ 2 * A * boostWeightCutoff N₁ := by
    simp only [boostWeightCutoff_eq]
    calc 8 * N₂ * boostBlockLen N₂ ≤ 8 * (A * N₁) * (2 * boostBlockLen N₁) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 hN₂) hL2
      _ = 2 * A * (8 * N₁ * boostBlockLen N₁) := by ring
  have hB2 : boostBase t N₂ ≤ 16 * A * boostBase t N₁ := by
    simp only [boostBase_eq]
    have hM2 : N₂ * boostBlockLen N₂ + 1 ≤ (2 * A) * (N₁ * boostBlockLen N₁ + 1) := by
      have h1 : N₂ * boostBlockLen N₂ ≤ (A * N₁) * (2 * boostBlockLen N₁) :=
        Nat.mul_le_mul hN₂ hL2
      nlinarith
    have hcl : Nat.clog 2 (N₂ * boostBlockLen N₂ + 1) ≤
        Nat.clog 2 (2 * A) + Nat.clog 2 (N₁ * boostBlockLen N₁ + 1) :=
      (Nat.clog_mono_right 2 hM2).trans (nat_clog_mul_le _ _)
    have hdiv : (Nat.clog 2 (N₂ * boostBlockLen N₂ + 1) + t - 1) / t ≤
        Nat.clog 2 (2 * A) + 1 + (Nat.clog 2 (N₁ * boostBlockLen N₁ + 1) + t - 1) / t := by
      have hstep1 : (Nat.clog 2 (N₂ * boostBlockLen N₂ + 1) + t - 1) / t ≤
          (Nat.clog 2 (2 * A) + (Nat.clog 2 (N₁ * boostBlockLen N₁ + 1) + t - 1)) / t :=
        Nat.div_le_div_right (by omega)
      have hstep2 : ∀ a b : ℕ, (a + b) / t ≤ a + 1 + b / t := fun a b => by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have hdivb := Nat.div_add_mod b t
        have hmodb := Nat.mod_lt b (show 0 < t by omega)
        nlinarith
      exact hstep1.trans (hstep2 _ _)
    have hpowA : 2 ^ (Nat.clog 2 (2 * A) + 1) ≤ 16 * A := by
      rw [pow_succ']
      have := two_pow_clog_le_two_mul (show 1 ≤ 2 * A by omega)
      omega
    calc 2 ^ ((Nat.clog 2 (N₂ * boostBlockLen N₂ + 1) + t - 1) / t)
        ≤ 2 ^ (Nat.clog 2 (2 * A) + 1 + (Nat.clog 2 (N₁ * boostBlockLen N₁ + 1) + t - 1) / t) :=
          Nat.pow_le_pow_right (by norm_num) hdiv
      _ = 2 ^ (Nat.clog 2 (2 * A) + 1) *
            2 ^ ((Nat.clog 2 (N₁ * boostBlockLen N₁ + 1) + t - 1) / t) := pow_add _ _ _
      _ ≤ 16 * A * 2 ^ ((Nat.clog 2 (N₁ * boostBlockLen N₁ + 1) + t - 1) / t) :=
          Nat.mul_le_mul_right _ hpowA
  simp only [boostDim_eq]
  calc boostWeightCutoff N₂ * (t * boostBase t N₂)
      ≤ (2 * A * boostWeightCutoff N₁) * (t * (16 * A * boostBase t N₁)) :=
        Nat.mul_le_mul hW2 (Nat.mul_le_mul_left t hB2)
    _ = 32 * A ^ 2 * (boostWeightCutoff N₁ * (t * boostBase t N₁)) := by ring

private lemma stageSpec_d_out_bounds {N K_err : ℕ} {α C₁ c_next : ℝ}
    (hC₁_pos : 0 < C₁) (hα_lo : 1 / 6 ≤ α) (hN_ge : 2 ^ 30 ≤ N)
    (hK : 2 / C₁ ≤ (K_err : ℝ))
    (hu_big : 6 * (2 * K_err * (52 * Nat.ceil c_next + 40) + 40) + 20 ≤ Nat.clog 2 N) :
    (C₁ / 2) * (N : ℝ) ^ α ≤ (Nat.floor (C₁ * (N : ℝ) ^ α) : ℝ) ∧
      3 + 4 * Nat.clog 2 N * Nat.ceil c_next ≤ Nat.floor (C₁ * (N : ℝ) ^ α) := by
  set u := Nat.clog 2 N
  have hu30 : 30 ≤ u := by
    have h1 : Nat.clog 2 (2 ^ 30) ≤ u := Nat.clog_mono_right 2 hN_ge
    simpa [Nat.clog_pow 2 30 (by norm_num)] using h1
  have h2um1_lt : 2 ^ (u - 1) < N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  set v := (u - 1) / 6
  have hv_ge : 2 * K_err * (52 * Nat.ceil c_next + 40) + 40 ≤ v := by omega
  have hNα_ge : (2 : ℝ) ^ v ≤ (N : ℝ) ^ α := by
    have h2v_le : (2 : ℝ) ^ (6 * v) ≤ (N : ℝ) := by
      have hnat : 2 ^ (6 * v) ≤ N :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : 6 * v ≤ u - 1)).trans h2um1_lt.le
      exact_mod_cast hnat
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    calc (2 : ℝ) ^ v = ((2 : ℝ) ^ (6 * v)) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
      _ ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h2v_le (by norm_num)
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hN1 hα_lo
  have h2v_sq : (v / 2) ^ 2 ≤ 2 ^ v := by
    have h1 := nat_le_two_pow (v / 2)
    calc (v / 2) ^ 2 = (v / 2) * (v / 2) := sq _
      _ ≤ 2 ^ (v / 2) * 2 ^ (v / 2) := Nat.mul_le_mul h1 h1
      _ = 2 ^ (2 * (v / 2)) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC₁_Nα_big :
      ((3 + 4 * u * Nat.ceil c_next + 10 : ℕ) : ℝ) ≤ (C₁ / 2) * (N : ℝ) ^ α := by
    have hlin : K_err * (3 + 4 * u * Nat.ceil c_next + 10) ≤ (v / 2) ^ 2 := by
      have h4u : 4 * u ≤ 52 * (v / 2) := by omega
      have h34 : 3 + 4 * u * Nat.ceil c_next + 10 ≤
          (52 * Nat.ceil c_next + 40) * (v / 2) := by
        have hm := Nat.mul_le_mul_right (Nat.ceil c_next) h4u
        calc 3 + 4 * u * Nat.ceil c_next + 10
            ≤ 52 * (v / 2) * Nat.ceil c_next + 40 * (v / 2) := by omega
          _ = (52 * Nat.ceil c_next + 40) * (v / 2) := by ring
      calc K_err * (3 + 4 * u * Nat.ceil c_next + 10)
          ≤ K_err * ((52 * Nat.ceil c_next + 40) * (v / 2)) := Nat.mul_le_mul_left _ h34
        _ = (K_err * (52 * Nat.ceil c_next + 40)) * (v / 2) := by ring
        _ ≤ (v / 2) * (v / 2) := Nat.mul_le_mul_right _ (by
            have h2K : 2 * (K_err * (52 * Nat.ceil c_next + 40)) =
                2 * K_err * (52 * Nat.ceil c_next + 40) := by ring
            omega)
        _ = (v / 2) ^ 2 := (sq _).symm
    have h2 : (2 / C₁) * ((3 + 4 * u * Nat.ceil c_next + 10 : ℕ) : ℝ) ≤ (2 : ℝ) ^ v := by
      have hcast : (K_err : ℝ) * ((3 + 4 * u * Nat.ceil c_next + 10 : ℕ) : ℝ) ≤ (2 : ℝ) ^ v := by
        exact_mod_cast hlin.trans h2v_sq
      exact (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)).trans hcast
    have h3 := h2.trans hNα_ge
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C₁ / 2 by positivity)
    have hcancel : (C₁ / 2) * ((2 / C₁) * ((3 + 4 * u * Nat.ceil c_next + 10 : ℕ) : ℝ)) =
        ((3 + 4 * u * Nat.ceil c_next + 10 : ℕ) : ℝ) := by field_simp [hC₁_pos.ne']
    linarith
  have hfloor_ge : C₁ * (N : ℝ) ^ α - 1 < (Nat.floor (C₁ * (N : ℝ) ^ α) : ℝ) :=
    Nat.sub_one_lt_floor _
  have hge10 : (10 : ℝ) ≤ (C₁ / 2) * (N : ℝ) ^ α := by
    have : (10 : ℝ) ≤ ((3 + 4 * u * Nat.ceil c_next + 10 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 10 ≤ 3 + 4 * u * Nat.ceil c_next + 10)
    linarith
  constructor
  · linarith
  · have hcast : ((3 + 4 * u * Nat.ceil c_next : ℕ) : ℝ) ≤ (Nat.floor (C₁ * (N : ℝ) ^ α) : ℝ) := by
      push_cast at hC₁_Nα_big ⊢; linarith
    exact_mod_cast hcast

private lemma stageSpec_m_cond {N d_out K_gap : ℕ} {α : ℝ}
    (hα_lt1 : α < 1) (hN_ge : 2 ^ 30 ≤ N) (hd_pos : 1 ≤ d_out)
    (hd_le : (d_out : ℝ) ≤ (N : ℝ) ^ α)
    (hK_pos : 1 ≤ K_gap) (hK : 12 / (1 - α) ≤ (K_gap : ℝ))
    (hu_big : K_gap * (20 * K_gap + 60) + 10 ≤ Nat.clog 2 N) :
    10 ≤ Nat.log 2 (N * boostBlockLen N / d_out) / 3 ∧
      5 * Nat.clog 2 N + 6 ≤ 2 ^ (Nat.log 2 (N * boostBlockLen N / d_out) / 3 - 2) := by
  set u := Nat.clog 2 N
  have hu30 : 30 ≤ u := by
    have h1 : Nat.clog 2 (2 ^ 30) ≤ u := Nat.clog_mono_right 2 hN_ge
    simpa [Nat.clog_pow 2 30 (by norm_num)] using h1
  have h2um1_lt : 2 ^ (u - 1) < N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  set v := (u - 1) / K_gap
  have hv_ge : 20 * K_gap + 60 ≤ v := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < K_gap)).mpr ?_
    rw [mul_comm]; omega
  have h1mα : 12 / (K_gap : ℝ) ≤ 1 - α := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := (div_le_iff₀ (by linarith : 0 < 1 - α)).mp hK
    linarith
  have hquot_ge : 2 ^ (12 * v) ≤ N * boostBlockLen N / d_out := by
    have h1 : (2 : ℝ) ^ (12 * v) ≤ (N : ℝ) ^ (1 - α) := by
      have h2 : ((12 * v : ℕ) : ℝ) ≤ ((u - 1 : ℕ) : ℝ) * (1 - α) := by
        have hvK : (v : ℝ) * (K_gap : ℝ) ≤ ((u - 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_mul_le_self (u - 1) K_gap)
        have hKpos : (0 : ℝ) < (K_gap : ℝ) := by positivity
        have h6 : (v : ℝ) * (K_gap : ℝ) * (12 / (K_gap : ℝ)) = ((12 * v : ℕ) : ℝ) := by
          push_cast; field_simp [hKpos.ne']
        calc ((12 * v : ℕ) : ℝ) = (v : ℝ) * (K_gap : ℝ) * (12 / (K_gap : ℝ)) := h6.symm
          _ ≤ ((u - 1 : ℕ) : ℝ) * (1 - α) :=
              mul_le_mul hvK h1mα (by positivity) (Nat.cast_nonneg _)
      calc (2 : ℝ) ^ (12 * v) = (2 : ℝ) ^ ((12 * v : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (((u - 1 : ℕ) : ℝ) * (1 - α)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
        _ = ((2 : ℝ) ^ (u - 1)) ^ (1 - α) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ ≤ (N : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2um1_lt.le) (by linarith)
    have h2 : (d_out : ℝ) * (2 : ℝ) ^ (12 * v) ≤ (N : ℝ) := by
      calc (d_out : ℝ) * (2 : ℝ) ^ (12 * v) ≤ (N : ℝ) ^ α * (N : ℝ) ^ (1 - α) :=
            mul_le_mul hd_le h1 (by positivity) (by positivity)
        _ = (N : ℝ) ^ (α + (1 - α)) := (Real.rpow_add (Nat.cast_pos.mpr (by omega)) _ _).symm
        _ = (N : ℝ) := by simp
    have hnat : d_out * 2 ^ (12 * v) ≤ N := by exact_mod_cast h2
    have hL1 : 1 ≤ boostBlockLen N := by rw [boostBlockLen_eq]; omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [mul_comm]; exact hnat.trans (Nat.le_mul_of_pos_right N hL1))
  have hm_ge : 4 * v ≤ Nat.log 2 (N * boostBlockLen N / d_out) / 3 := by
    have hlog : 12 * v ≤ Nat.log 2 (N * boostBlockLen N / d_out) := by
      have h1 := Nat.log_mono_right (b := 2) hquot_ge
      simpa [Nat.log_pow (by norm_num : 1 < 2)] using h1
    omega
  constructor
  · omega
  · have h2v_sq : v ^ 2 ≤ 2 ^ (2 * v) := by
      have h1 := nat_le_two_pow v
      calc v ^ 2 = v * v := sq v
        _ ≤ 2 ^ v * 2 ^ v := Nat.mul_le_mul h1 h1
        _ = 2 ^ (2 * v) := by rw [← pow_add, two_mul]
    have hu_le : u ≤ K_gap * v + K_gap + 1 := by
      have hdiv := Nat.div_add_mod (u - 1) K_gap
      have hmod := Nat.mod_lt (u - 1) (show 0 < K_gap by omega)
      have hv_eq : K_gap * v = K_gap * ((u - 1) / K_gap) := rfl
      omega
    have hlin : 5 * u + 6 ≤ v ^ 2 := by
      have h1 : 5 * (K_gap * v + K_gap + 1) + 6 ≤ (10 * K_gap + 11) * v := by
        have hKv : K_gap ≤ K_gap * v := Nat.le_mul_of_pos_right K_gap (by omega)
        calc 5 * (K_gap * v + K_gap + 1) + 6
            = 5 * (K_gap * v) + 5 * K_gap + 11 := by ring
          _ ≤ 5 * (K_gap * v) + 5 * (K_gap * v) + 11 * v := by omega
          _ = (10 * K_gap + 11) * v := by ring
      have h2 : (10 * K_gap + 11) * v ≤ v * v := Nat.mul_le_mul_right v (by omega)
      rw [sq]; omega
    exact (hlin.trans h2v_sq).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma stageSpec_step {t : ℕ} (ht : 4 ≤ t) {α c_next : ℝ}
    (hα_lo : 1 / 6 ≤ α) (hα_hi : α < 1 / (1 + 9 / (t : ℝ))) (hc : 1 ≤ c_next)
    (hprev : StageSpec t α (4 * c_next + 1)) :
    StageSpec t (((1 + 2 * α) / 3) / (1 + 3 / (t : ℝ))) c_next := by
  obtain ⟨Nseq, k, A, r₀, C, hk1, hC_pos, hA2, hN_prop, hstage⟩ := hprev
  set α' := ((1 + 2 * α) / 3) / (1 + 3 / (t : ℝ))
  set C₁ := min 1 C
  have hC₁_pos : 0 < C₁ := lt_min zero_lt_one hC_pos
  have hC₁_le1 : C₁ ≤ 1 := min_le_left 1 C
  have hC₁_leC : C₁ ≤ C := min_le_right 1 C
  have hα_lt1 : α < 1 := by
    have hstar : 1 / (1 + 9 / (t : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) < 9 / (t : ℝ) := by positivity
      linarith
    linarith
  have hα'_pos : 0 < α' := by
    have hden : 0 < 1 + 3 / (t : ℝ) := by positivity
    exact div_pos (by linarith) hden
  -- Choose threshold `r₁` large enough for all asymptotic inequalities
  set K_gap := Nat.ceil (12 / (1 - α)) + 1
  set K_err := Nat.ceil (2 / C₁) + 1
  set r₁ := max r₀ (max (Nat.clog 2 (64 * t) * 3 + 30)
    (max (Nat.clog 2 A + 20)
      (max (K_gap * (20 * K_gap + 60) + 10)
        (6 * (2 * K_err * (52 * Nat.ceil c_next + 40) + 40) + 20))))
  have hr1_r0 : r₀ ≤ r₁ := le_max_left _ _
  have hr1_64 : Nat.clog 2 (64 * t) * 3 + 30 ≤ r₁ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hr1_A : Nat.clog 2 A + 20 ≤ r₁ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hr1_gap : K_gap * (20 * K_gap + 60) + 10 ≤ r₁ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hr1_err : 6 * (2 * K_err * (52 * Nat.ceil c_next + 40) + 40) + 20 ≤ r₁ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  let Nseq' : ℕ → ℕ := fun r => boostDim t (Nseq r)
  set C' : ℝ := ((C₁ / 2) ^ 2) ^ (1 / 3 : ℝ) / (256 * ((64 * (t : ℝ)) ^ 3) ^ α')
  have hC'_pos : 0 < C' := by positivity
  have h10tk : 1 ≤ 10 * t * k := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hk1
  have h32A2 : 2 ≤ 32 * A ^ 2 := by
    have hA1 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A (by omega)
    omega
  refine ⟨Nseq', 10 * t * k, 32 * A ^ 2, r₁, C', h10tk, hC'_pos, h32A2, ?_, ?_⟩
  · intro r hr
    have hr0 : r₀ ≤ r := le_trans hr1_r0 hr
    obtain ⟨h2r, hmono, hjump⟩ := hN_prop r hr0
    have hAN : A ≤ Nseq r := by
      have h1 : A ≤ 2 ^ Nat.clog 2 A := Nat.le_pow_clog (by norm_num : 1 < 2) A
      have h2 : 2 ^ Nat.clog 2 A ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact h1.trans (h2.trans h2r)
    have hN_le_N' : Nseq r ≤ Nseq' r := le_boostDim (by omega)
    exact ⟨h2r.trans hN_le_N', boostDim_mono hmono, boostDim_jump ht hA2 hAN hjump⟩
  · intro r hr
    have hr0 : r₀ ≤ r := le_trans hr1_r0 hr
    set N := Nseq r
    obtain ⟨h2r, _, _⟩ := hN_prop r hr0
    obtain ⟨g, d, ψ, hg_mono, hg_len, hg_w, hd_ge, hψ_l1, hψ_phd, hψ_corr⟩ := hstage r hr0
    change IsMonotoneDNF g at hg_mono
    change g.length ≤ N ^ k at hg_len
    change ∀ u ∈ g, u.length ≤ k at hg_w
    change C * (N : ℝ) ^ α ≤ (d : ℝ) at hd_ge
    change l1Norm ψ = 1 at hψ_l1
    change PureHighDegree ψ d at hψ_phd
    change 1 - (N : ℝ) ^ (-(4 * c_next + 1)) < innerSum ψ (fun x => signVal (g.eval x)) at hψ_corr
    set u := Nat.clog 2 N
    have hu_ge_r : r ≤ u := by
      have h1 : Nat.clog 2 (2 ^ r) ≤ u := Nat.clog_mono_right 2 h2r
      simpa [Nat.clog_pow 2 r (by norm_num)] using h1
    have hN_ge_30 : 2 ^ 30 ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 30 ≤ r)).trans h2r
    have hN_ge_10 : 2 ^ 10 ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 10 ≤ r)).trans h2r
    have h64_nat : (64 * t) ^ 3 ≤ N := by
      have h1 : 64 * t ≤ 2 ^ Nat.clog 2 (64 * t) :=
        Nat.le_pow_clog (by norm_num : 1 < 2) (64 * t)
      have h2 : (64 * t) ^ 3 ≤ 2 ^ (Nat.clog 2 (64 * t) * 3) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left h1 3
      exact h2.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans h2r)
    obtain ⟨hN'_rpow, hN'_le_N4⟩ := boostDim_rpow_bounds ht hN_ge_30 h64_nat
    have hboost_pos : 1 ≤ boostDim t N := one_le_boostDim (by omega) (by omega)
    -- Set `d_out := ⌊C₁ * N^α⌋₊`
    set d_out := Nat.floor (C₁ * (N : ℝ) ^ α)
    have hd_out_le_d : d_out ≤ d := by
      refine Nat.floor_le_of_le ?_
      exact (mul_le_mul_of_nonneg_right hC₁_leC (by positivity)).trans hd_ge
    have hd_out_le_Nα : (d_out : ℝ) ≤ (N : ℝ) ^ α :=
      (Nat.floor_le (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hC₁_le1 (by positivity)).trans (by rw [one_mul]))
    have hd_out_hi : d_out ≤ N := by
      have h1 : (N : ℝ) ^ α ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        calc (N : ℝ) ^ α ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hα_lt1.le
          _ = (N : ℝ) := Real.rpow_one _
      exact_mod_cast hd_out_le_Nα.trans h1
    have hK_err_le : 2 / C₁ ≤ (K_err : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / C₁) ≤ K_err))
    have hd_out_ge_half : (C₁ / 2) * (N : ℝ) ^ α ≤ (d_out : ℝ) ∧
        3 + 4 * u * Nat.ceil c_next ≤ d_out :=
      stageSpec_d_out_bounds hC₁_pos hα_lo hN_ge_30 hK_err_le
        (le_trans hr1_err (le_trans hr hu_ge_r))
    have hd_out_lo : 4 ≤ d_out := by
      have h3le : 3 + 4 * u * Nat.ceil c_next ≤ d_out := hd_out_ge_half.2
      have hceil1 : 1 ≤ Nat.ceil c_next := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.le_ceil c_next; rw [h0] at this; norm_num at this; linarith)
      have hu1 : 1 ≤ u := by omega
      have hm : 1 ≤ u * Nat.ceil c_next := Nat.mul_pos hu1 hceil1
      have h4eq : 4 * u * Nat.ceil c_next = 4 * (u * Nat.ceil c_next) := by ring
      omega
    have hK_gap_le : 12 / (1 - α) ≤ (K_gap : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (12 / (1 - α)) ≤ K_gap))
    have hm_cond : 10 ≤ Nat.log 2 (N * boostBlockLen N / d_out) / 3 ∧
        5 * u + 6 ≤ 2 ^ (Nat.log 2 (N * boostBlockLen N / d_out) / 3 - 2) :=
      stageSpec_m_cond hα_lt1 hN_ge_30 (by omega) hd_out_le_Nα (by omega) hK_gap_le
        (le_trans hr1_gap (le_trans hr hu_ge_r))
    -- Verify error bound `N^(-(4 c_next + 1)) + 4 * 2^(-d_out) ≤ (boostDim t N)^(-c_next)`
    have hε_cond : (N : ℝ) ^ (-(4 * c_next + 1)) + 4 * (1 / 2 : ℝ) ^ d_out ≤
        (boostDim t N : ℝ) ^ (-c_next) := by
      have hN'_pow_le : (boostDim t N : ℝ) ^ c_next ≤ (N : ℝ) ^ (4 * c_next) := by
        calc (boostDim t N : ℝ) ^ c_next ≤ ((N : ℝ) ^ 4) ^ c_next :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hN'_le_N4 (by linarith)
          _ = (N : ℝ) ^ (4 * c_next) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; push_cast; rfl
      have hterm1 : (N : ℝ) ^ (-(4 * c_next + 1)) ≤
        (1 / 2 : ℝ) * (boostDim t N : ℝ) ^ (-c_next) := by
        have h1 : (N : ℝ) ^ (-(4 * c_next + 1)) = (N : ℝ)⁻¹ * ((N : ℝ) ^ (4 * c_next))⁻¹ := by
          rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_add (Nat.cast_pos.mpr (by omega)),
            Real.rpow_one, mul_inv, mul_comm]
        rw [h1, Real.rpow_neg (Nat.cast_nonneg _)]
        have hN2 : (N : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
        have hinv : ((N : ℝ) ^ (4 * c_next))⁻¹ ≤ ((boostDim t N : ℝ) ^ c_next)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hboost_pos) _) hN'_pow_le
        exact mul_le_mul hN2 hinv (by positivity) (by norm_num)
      have hterm2 : 4 * (1 / 2 : ℝ) ^ d_out ≤ (1 / 2 : ℝ) * (boostDim t N : ℝ) ^ (-c_next) := by
        have hN4c : (N : ℝ) ^ (4 * c_next) ≤ (2 : ℝ) ^ (4 * u * Nat.ceil c_next) := by
          have hNu : (N : ℝ) ≤ (2 : ℝ) ^ u := by
            exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) N
          have h1 : (N : ℝ) ^ (4 * c_next) ≤ ((2 : ℝ) ^ u) ^ (4 * c_next) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hNu (by linarith)
          have h2 : ((2 : ℝ) ^ u) ^ (4 * c_next) ≤
            ((2 : ℝ) ^ u) ^ ((4 * Nat.ceil c_next : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ u))
              (by push_cast; linarith [Nat.le_ceil c_next])
          refine h1.trans (h2.trans ?_)
          rw [Real.rpow_natCast, ← pow_mul]
          exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by ring))
        have h8_le : 8 * (boostDim t N : ℝ) ^ c_next ≤ (2 : ℝ) ^ d_out := by
          calc 8 * (boostDim t N : ℝ) ^ c_next ≤ 8 * (2 : ℝ) ^ (4 * u * Nat.ceil c_next) :=
                mul_le_mul_of_nonneg_left (hN'_pow_le.trans hN4c) (by norm_num)
            _ = (2 : ℝ) ^ (3 + 4 * u * Nat.ceil c_next) := by rw [pow_add]; norm_num
            _ ≤ (2 : ℝ) ^ d_out := pow_le_pow_right₀ (by norm_num) hd_out_ge_half.2
        rw [Real.rpow_neg (Nat.cast_nonneg _), one_div_pow, one_div]
        have hpos2 : (0 : ℝ) < (boostDim t N : ℝ) ^ c_next :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr hboost_pos) _
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 8 * (boostDim t N : ℝ) ^ c_next) h8_le
        have hrew : (8 * (boostDim t N : ℝ) ^ c_next)⁻¹ =
            (1 / 8 : ℝ) * ((boostDim t N : ℝ) ^ c_next)⁻¹ := by rw [mul_inv]; ring
        linarith
      linarith
    have hε_le1 : (boostDim t N : ℝ) ^ (-c_next) ≤ 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      have h1 : (1 : ℝ) ≤ (boostDim t N : ℝ) := by exact_mod_cast hboost_pos
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by linarith))
    -- Apply single-stage boosting theorem!
    obtain ⟨g', D', ψ', hg'_mono, hg'_len, hg'_w, hD'_cube, hψ'_l1, hψ'_phd, hψ'_corr⟩ :=
      sherstov_dnf_boost_step ht hN_ge_10 hd_out_lo hd_out_hi hm_cond.1 hm_cond.2
        hg_mono hg_w hψ_l1 (pureHighDegree_mono hψ_phd hd_out_le_d)
        (by positivity) hψ_corr hε_cond hε_le1
    -- Convert `(256 D')^3 ≥ d_out^2 * N * L` into `C' * (N')^α' ≤ D'`
    have hD'_ge : C' * (boostDim t N : ℝ) ^ α' ≤ (D' : ℝ) := by
      have hcubeR : ((C₁ / 2) ^ 2) * (N : ℝ) ^ (1 + 2 * α) ≤ (256 * (D' : ℝ)) ^ 3 := by
        have hL1 : (1 : ℝ) ≤ (boostBlockLen N : ℝ) := by
          exact_mod_cast (show 1 ≤ boostBlockLen N by rw [boostBlockLen_eq]; omega)
        have h1 : ((C₁ / 2) ^ 2) * (N : ℝ) ^ (1 + 2 * α) =
            ((C₁ / 2) * (N : ℝ) ^ α) ^ 2 * (N : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul (Nat.cast_nonneg N),
            Real.rpow_add (Nat.cast_pos.mpr (by omega)), Real.rpow_one]
          push_cast; rw [mul_comm α 2]; ring
        have h2 : ((C₁ / 2) * (N : ℝ) ^ α) ^ 2 * (N : ℝ) ≤
            (d_out : ℝ) ^ 2 * ((N : ℝ) * (boostBlockLen N : ℝ)) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hd_out_ge_half.1 2)
            (le_mul_of_one_le_right (Nat.cast_nonneg N) hL1) (Nat.cast_nonneg N) (by positivity)
        have h3 :
            (d_out : ℝ) ^ 2 * ((N : ℝ) * (boostBlockLen N : ℝ)) ≤ (256 * (D' : ℝ)) ^ 3 := by
          exact_mod_cast hD'_cube
        linarith
      have hroot :=
        Real.rpow_le_rpow (by positivity) hcubeR (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg N),
        ← Real.rpow_natCast (256 * (D' : ℝ)) 3, ← Real.rpow_mul (by positivity)] at hroot
      have h3inv : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
      rw [h3inv, Real.rpow_one] at hroot
      have hN'_α' : (boostDim t N : ℝ) ^ α' ≤
          ((64 * (t : ℝ)) ^ 3) ^ α' * (N : ℝ) ^ ((1 + 2 * α) * (1 / 3 : ℝ)) := by
        have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hN'_rpow hα'_pos.le
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (Nat.cast_nonneg N)] at h1
        have hexp_eq : (1 + 3 / (t : ℝ)) * α' = (1 + 2 * α) * (1 / 3 : ℝ) := by
          have hden : 1 + 3 / (t : ℝ) ≠ 0 := by positivity
          simp only [α']; field_simp [hden]
        rwa [hexp_eq] at h1
      have hden_pos : 0 < 256 * ((64 * (t : ℝ)) ^ 3) ^ α' := by positivity
      calc C' * (boostDim t N : ℝ) ^ α'
          ≤ C' * (((64 * (t : ℝ)) ^ 3) ^ α' * (N : ℝ) ^ ((1 + 2 * α) * (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hN'_α' hC'_pos.le
        _ = ((C₁ / 2) ^ 2) ^ (1 / 3 : ℝ) * (N : ℝ) ^ ((1 + 2 * α) * (1 / 3 : ℝ)) / 256 := by
            simp only [C']; field_simp [hden_pos.ne']
        _ ≤ (256 * (D' : ℝ)) / 256 := div_le_div_of_nonneg_right hroot (by norm_num)
        _ = (D' : ℝ) := by ring
    -- Bound DNF size and width
    have hg'_len' : g'.length ≤ (boostDim t N) ^ (10 * t * k) := by
      have hL_le : boostBlockLen N ≤ N := boostBlockLen_le_self hN_ge_10
      have hLW : boostBlockLen N * (boostWeightCutoff N) ^ 3 ≤ N ^ 8 := by
        have hW : boostWeightCutoff N ≤ 8 * N ^ 2 := by
          rw [boostWeightCutoff_eq]
          calc 8 * N * boostBlockLen N ≤ 8 * N * N := Nat.mul_le_mul_left _ hL_le
            _ = 8 * N ^ 2 := by ring
        have h512 : 512 ≤ N := (show 512 ≤ 2 ^ 10 by norm_num).trans hN_ge_10
        calc boostBlockLen N * (boostWeightCutoff N) ^ 3
            ≤ N * (8 * N ^ 2) ^ 3 := Nat.mul_le_mul hL_le (Nat.pow_le_pow_left hW 3)
          _ = 512 * N ^ 7 := by ring
          _ ≤ N * N ^ 7 := Nat.mul_le_mul_right _ h512
          _ = N ^ 8 := by ring
      have hN_le_N' : N ≤ boostDim t N := le_boostDim (by omega)
      calc g'.length ≤ g.length * (boostBlockLen N * (boostWeightCutoff N) ^ 3) ^ k := hg'_len
        _ ≤ N ^ k * (N ^ 8) ^ k := Nat.mul_le_mul hg_len (Nat.pow_le_pow_left hLW k)
        _ = N ^ (9 * k) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ (boostDim t N) ^ (9 * k) := Nat.pow_le_pow_left hN_le_N' _
        _ ≤ (boostDim t N) ^ (10 * t * k) :=
            Nat.pow_le_pow_right hboost_pos (Nat.mul_le_mul_right k (by omega))
    have hg'_w' : ∀ u ∈ g', u.length ≤ 10 * t * k := fun u hu =>
      (hg'_w u hu).trans (by
        have : 3 * t * k ≤ 10 * t * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_right t (by norm_num))
        nlinarith)
    exact ⟨g', D', ψ', hg'_mono, hg'_len', hg'_w', hD'_ge, hψ'_l1, hψ'_phd, hψ'_corr⟩

private lemma stageSpec_all {t : ℕ} (ht : 4 ≤ t) :
    ∀ (j : ℕ) (c_err : ℝ), 1 ≤ c_err → StageSpec t (αSeq t j) c_err
  | 0, c_err, hc => sherstov_dnf_base_stage c_err hc
  | j + 1, c_err, hc =>
    stageSpec_step ht (αSeq_bounds ht j).1 (αSeq_bounds ht j).2 hc
      (stageSpec_all ht j (4 * c_err + 1) (by linarith))

/-! ### Main theorem: Sherstov's DNF large-error approximate degree lower bound -/

/-- **Sherstov's large-error approximate degree lower bound for DNFs**:
for all $\delta > 0$ and $c \ge 1$, there exist constants $k \in \mathbb{N}$, $C > 0$, and
$n_0 \ge 2$ such that every $n \ge n_0$ admits a DNF formula $\varphi$ on `Fin n` with at most
$n^k$ terms of length at most $k$ satisfying
$\widetilde{\deg}_{1 - n^{-c}}(\varphi) > C n^{1 - \delta}$. -/
theorem sherstov_dnf_high_large_error_apdeg :
    ∀ (δ : ℝ), 0 < δ → ∀ (c : ℝ), 1 ≤ c →
      ∃ (k : ℕ) (C : ℝ) (n₀ : ℕ), 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n →
          ∃ φ : DNF (Fin n),
            φ.length ≤ n ^ k ∧ (∀ t ∈ φ, t.length ≤ k) ∧
              C * (n : ℝ) ^ (1 - δ) <
                (signApproxDegree (1 - (n : ℝ) ^ (-c)) (fun x => φ.eval x) : ℝ) := by
  intro δ hδ c hc
  set t := Nat.ceil (18 / δ) + 4
  have ht4 : 4 ≤ t := by omega
  have h9t : 9 / (t : ℝ) < δ / 2 := by
    have h1 : 18 / δ < (t : ℝ) := by
      have := Nat.le_ceil (18 / δ)
      have : (Nat.ceil (18 / δ) : ℝ) < (t : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (18 / δ) < t)
      linarith
    have h2 : 18 < (t : ℝ) * δ := (div_lt_iff₀ hδ).mp h1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (t : ℝ))]
    linarith
  have hstar_gt : 1 - δ / 2 < 1 / (1 + 9 / (t : ℝ)) := by
    have hden : 0 < 1 + 9 / (t : ℝ) := by positivity
    rw [lt_div_iff₀ hden]
    have hpos : (0 : ℝ) < 9 / (t : ℝ) := by positivity
    nlinarith
  obtain ⟨s, hs⟩ :=
    exists_pow_lt_of_lt_one (show 0 < δ / 2 by linarith) (show (2 / 3 : ℝ) < 1 by norm_num)
  have hαs_gt : 1 - δ < αSeq t s := by linarith [αSeq_gap ht4 s]
  obtain ⟨Nseq, k, A, r₀, C, _, hC_pos, hA2, hN_prop, hstage⟩ :=
    stageSpec_all ht4 s (c + 1) (by linarith)
  set C_fin : ℝ := C / (A : ℝ) ^ (αSeq t s)
  have hC_fin_pos : 0 < C_fin :=
    div_pos hC_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  set n₀ := max (Nseq r₀) (max (A ^ (Nat.ceil c + 2)) 2)
  refine ⟨k, C_fin, n₀, hC_fin_pos, le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro n hn
  have hn_ge_Nr0 : Nseq r₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge_A : A ^ (Nat.ceil c + 2) ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_ge_2 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  -- Find `r ≥ r₀` with `Nseq r ≤ n < Nseq (r + 1) ≤ A * Nseq r`
  have hex_above : ∃ r, r₀ ≤ r ∧ n < Nseq (r + 1) := by
    refine ⟨max r₀ n, le_max_left _ _, ?_⟩
    have h1 := (hN_prop (max r₀ n + 1) (by omega)).1
    have h2 : n < 2 ^ (max r₀ n + 1) :=
      lt_of_le_of_lt (nat_le_two_pow n) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact h2.trans_le h1
  classical
  set r := Nat.find hex_above
  have hr_spec : r₀ ≤ r ∧ n < Nseq (r + 1) := Nat.find_spec hex_above
  have hNr_le_n : Nseq r ≤ n := by
    by_cases hreq : r = r₀
    · rwa [hreq]
    · have hlt : r - 1 < r := by omega
      have hnot := Nat.find_min hex_above hlt
      push Not at hnot
      have h1 := hnot (by omega)
      rwa [show r - 1 + 1 = r by omega] at h1
  have hn_le_ANr : n ≤ A * Nseq r := le_trans hr_spec.2.le (hN_prop r hr_spec.1).2.2
  obtain ⟨g, d, ψ, _, hg_len, hg_w, hd_ge, hψ_l1, hψ_phd, hψ_corr⟩ := hstage r hr_spec.1
  let φ : DNF (Fin n) := padDNF hNr_le_n g
  have hφ_len : φ.length ≤ n ^ k := by
    rw [length_padDNF]
    exact hg_len.trans (Nat.pow_le_pow_left hNr_le_n k)
  have hφ_w : ∀ t_term ∈ φ, t_term.length ≤ k := width_padDNF_le hNr_le_n hg_w
  -- Error comparison: `1 - n^(-c) ≤ 1 - (Nseq r)^(-(c + 1))`
  have herr_le : (Nseq r : ℝ) ^ (-(c + 1)) ≤ (n : ℝ) ^ (-c) := by
    have hNr_pos : (0 : ℝ) < (Nseq r : ℝ) := Nat.cast_pos.mpr (by
      have := (hN_prop r hr_spec.1).1; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega)
    have hA_pow : (A : ℝ) ^ (c + 1) ≤ (n : ℝ) := by
      have h1 : (A : ℝ) ^ (c + 1) ≤ (A : ℝ) ^ ((Nat.ceil c + 2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ A))
          (by push_cast; linarith [Nat.le_ceil c])
      rw [Real.rpow_natCast] at h1
      exact h1.trans (by exact_mod_cast hn_ge_A)
    have hmul_le : (n : ℝ) ^ c ≤ (Nseq r : ℝ) ^ (c + 1) := by
      have h1 : (n : ℝ) ^ (c + 1) ≤ ((A : ℝ) * (Nseq r : ℝ)) ^ (c + 1) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_le_ANr) (by linarith)
      rw [Real.mul_rpow (Nat.cast_nonneg A) (Nat.cast_nonneg _),
        Real.rpow_add (Nat.cast_pos.mpr (by omega)), Real.rpow_one] at h1
      have h2 : (A : ℝ) ^ (c + 1) * (n : ℝ) ^ c ≤ (n : ℝ) ^ c * (n : ℝ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hA_pow (by positivity)
      have h3 :
          (A : ℝ) ^ (c + 1) * (n : ℝ) ^ c ≤ (A : ℝ) ^ (c + 1) * (Nseq r : ℝ) ^ (c + 1) :=
        h2.trans h1
      exact le_of_mul_le_mul_left h3 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    rw [Real.rpow_neg hNr_pos.le, Real.rpow_neg (Nat.cast_nonneg n)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hmul_le
  have hε_n_nn : 0 ≤ 1 - (n : ℝ) ^ (-c) := by
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ c :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    linarith [inv_le_one_of_one_le₀ h1]
  have hε_m_nn : 0 ≤ 1 - (Nseq r : ℝ) ^ (-(c + 1)) := by linarith
  have hd_lt_g : d < signApproxDegree (1 - (Nseq r : ℝ) ^ (-(c + 1))) (fun x => g.eval x) :=
    (lt_signApproxDegree_iff hε_m_nn (fun x => g.eval x)).mpr ⟨ψ, hψ_phd, hψ_l1, hψ_corr⟩
  have hdeg_le1 :
      signApproxDegree (1 - (Nseq r : ℝ) ^ (-(c + 1))) (fun x => g.eval x) ≤
        signApproxDegree (1 - (n : ℝ) ^ (-c)) (fun x => g.eval x) :=
    signApproxDegree_antitone hε_n_nn (by linarith) (fun x => g.eval x)
  have hdeg_le2 : signApproxDegree (1 - (n : ℝ) ^ (-c)) (fun x => g.eval x) ≤
      signApproxDegree (1 - (n : ℝ) ^ (-c)) (fun x => φ.eval x) :=
    signApproxDegree_le_padDNF hNr_le_n hε_n_nn g
  have hd_lt_φ :
      (d : ℝ) < (signApproxDegree (1 - (n : ℝ) ^ (-c)) (fun x => φ.eval x) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hd_lt_g (hdeg_le1.trans hdeg_le2)
  have hC_le_d : C_fin * (n : ℝ) ^ (1 - δ) ≤ (d : ℝ) := by
    have hαs_nn : 0 ≤ αSeq t s := by linarith [(αSeq_bounds ht4 s).1]
    have hn_rpow : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) ^ (αSeq t s) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hαs_gt.le
    have hn_le_m :
        (n : ℝ) ^ (αSeq t s) ≤ (A : ℝ) ^ (αSeq t s) * (Nseq r : ℝ) ^ (αSeq t s) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg A) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_le_ANr) hαs_nn
    have hA_pos : 0 < (A : ℝ) ^ (αSeq t s) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    calc C_fin * (n : ℝ) ^ (1 - δ)
        ≤ C_fin * (n : ℝ) ^ (αSeq t s) := mul_le_mul_of_nonneg_left hn_rpow hC_fin_pos.le
      _ ≤ C_fin * ((A : ℝ) ^ (αSeq t s) * (Nseq r : ℝ) ^ (αSeq t s)) :=
          mul_le_mul_of_nonneg_left hn_le_m hC_fin_pos.le
      _ = C * (Nseq r : ℝ) ^ (αSeq t s) := by simp only [C_fin]; field_simp [hA_pos.ne']
      _ ≤ (d : ℝ) := hd_ge
  exact ⟨φ, hφ_len, hφ_w, lt_of_le_of_lt hC_le_d hd_lt_φ⟩

end PaperLib.QueryComplexity
