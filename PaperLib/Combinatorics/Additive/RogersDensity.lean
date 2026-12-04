/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import PaperLib.Combinatorics.Additive.ProgressionDensity
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Rogers's Extremal Density Inequality for Arithmetic Progressions

This module formalizes C. A. Rogers's extremal density inequality for finite unions of arithmetic
progressions: among all finite families of residue classes modulo positive integers
`(m i)_{i ∈ s}`, the homogeneous union of multiples `{x : ℕ | ∃ i ∈ s, m i ∣ x}` attains the
minimum cardinality on every positive common-multiple period `[0, N)` and hence the minimum
asymptotic natural density.

The proof proceeds by prime-power Chinese Remainder Theorem fiberwise compression: on a period
`N = q * M` with `q = p ^ v_p(N)` and `Nat.Coprime q M`, clearing the shift modulo `q` while
preserving congruences modulo `M` leaves the active `M`-fiber index set unchanged, and on each
nonempty fiber the minimum prime-power gcd divides all other fiber gcds modulo `q`, collapsing the
cleared `q`-fiber to exact cardinality `q / d` while a single progression already contributes at
least `q / d` elements to the original `q`-fiber.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* Finite modular cardinality inequalities (`PaperLib.Nat`):
  `PaperLib.Nat.card_filter_le_of_prime_pow_coprime`,
  `PaperLib.Nat.card_filter_common_mul_dvd_le`,
  `PaperLib.Nat.card_filter_lcm_dvd_le_card_filter_lcm_dvd_sub`,
  `PaperLib.Nat.card_filter_lcm_dvd_le_card_filter_lcm_dvd_sub_fin`.
* Periodic density formulas and Rogers's asymptotic natural density inequality
  (`PaperLib.ProbabilityTheory`):
  `PaperLib.ProbabilityTheory.hasAsymptoticDensity_setOf_exists_dvd`,
  `PaperLib.ProbabilityTheory.hasAsymptoticDensity_setOf_exists_modEq`,
  `PaperLib.ProbabilityTheory.setAsymptoticDensity_biUnion_dvd_le`,
  `PaperLib.ProbabilityTheory.setAsymptoticDensity_iUnion_dvd_le_fin`.
* Strict-inequality and degenerate-modulus sharpness results:
  `PaperLib.ProbabilityTheory.setAsymptoticDensity_iUnion_dvd_two_two`,
  `PaperLib.ProbabilityTheory.setAsymptoticDensity_iUnion_modEq_two_two_zero_one`,
  `PaperLib.ProbabilityTheory.setAsymptoticDensity_iUnion_dvd_lt_modEq_two_two`,
  `PaperLib.Nat.lcm_univ_zero_singleton`,
  `PaperLib.Nat.card_filter_range_one_zero_gt_sub_one`,
  `PaperLib.ProbabilityTheory.natInitialDensity_iUnion_modEq_lt_dvd_zero_one`,
  `PaperLib.ProbabilityTheory.not_hasAsymptoticDensity_setOf_exists_dvd_zero_two_lcm`.

## References

* H. Halberstam and K. F. Roth, *Sequences* (1983), Springer-Verlag, New York, Chapter V, Theorem 2,
  p. 242, ISBN 978-0-387-90801-4.

## Tags

Rogers inequality, arithmetic progression, asymptotic density, natural density,
Chinese remainder theorem
-/

public section

open ProbabilityTheory

namespace PaperLib

private lemma one_le_lcm_of_pos {ι : Type*} (s : Finset ι) {m : ι → ℕ}
    (hm : ∀ i ∈ s, 1 ≤ m i) : 1 ≤ s.lcm m := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  obtain ⟨i, hi, hmi⟩ := Finset.lcm_eq_zero_iff.mp h0
  have := hm i hi
  omega

private lemma int_dvd_sub_mod_iff {d Q : ℕ} (hdQ : d ∣ Q) (x : ℕ) (c : ℤ) :
    (d : ℤ) ∣ ((x : ℤ) - c) ↔ (d : ℤ) ∣ (((x % Q : ℕ) : ℤ) - c) := by
  have hsub : (x : ℤ) - ((x % Q : ℕ) : ℤ) = (Q : ℤ) * ((x / Q : ℕ) : ℤ) := by
    have hdm : ((Q * (x / Q) + x % Q : ℕ) : ℤ) = (x : ℤ) :=
      congrArg Nat.cast (Nat.div_add_mod x Q)
    simp only [Nat.cast_add, Nat.cast_mul] at hdm
    linarith
  have hdvd_diff : (d : ℤ) ∣ ((x : ℤ) - ((x % Q : ℕ) : ℤ)) :=
    hsub ▸ dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hdQ) _
  have hsplit : (x : ℤ) - c =
      ((x : ℤ) - ((x % Q : ℕ) : ℤ)) + (((x % Q : ℕ) : ℤ) - c) := by ring
  rw [hsplit, dvd_add_right hdvd_diff]

namespace Nat

/-! ### Part 1: Prime-power CRT fiberwise compression and modular cardinality inequalities -/

private lemma card_filter_range_mul_dvd_sub {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (b : ℤ) :
    ((Finset.range (d * k)).filter (fun u : ℕ ↦ (d : ℤ) ∣ ((u : ℤ) - b))).card = k := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  let r : ℕ := (b % (d : ℤ)).toNat
  have hr_nonneg : 0 ≤ b % (d : ℤ) := Int.emod_nonneg b hd_pos.ne'
  have hr_lt_int : b % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos b hd_pos
  have hr_cast : (r : ℤ) = b % (d : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hbr_dvd : (d : ℤ) ∣ (b - (r : ℤ)) := by
    refine ⟨b / (d : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod b (d : ℤ)
    linarith [hr_cast]
  have hcongr : (Finset.range (d * k)).filter (fun u : ℕ ↦ (d : ℤ) ∣ ((u : ℤ) - b)) =
      (Finset.range (d * k)).filter (fun u : ℕ ↦ (d : ℤ) ∣ ((u : ℤ) - (r : ℤ))) := by
    refine Finset.filter_congr fun u _ ↦ ?_
    have heq : (u : ℤ) - (r : ℤ) = ((u : ℤ) - b) + (b - (r : ℤ)) := by ring
    rw [heq, dvd_add_left hbr_dvd]
  have himg : (Finset.range (d * k)).filter (fun u : ℕ ↦ (d : ℤ) ∣ ((u : ℤ) - (r : ℤ))) =
      (Finset.range k).image (fun j : ℕ ↦ d * j + r) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨fun ⟨hu_lt, m, hm⟩ ↦ ?_, fun ⟨j, hj, hju⟩ ↦ ?_⟩
    · have hm0 : 0 ≤ m := by
        have : -(d : ℤ) < (d : ℤ) * m := by linarith [hr_cast ▸ hr_lt_int]
        nlinarith
      have hmk : m < (k : ℤ) := by
        nlinarith [show (u : ℤ) < (d : ℤ) * (k : ℤ) by exact_mod_cast hu_lt]
      have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
      refine ⟨m.toNat, by exact_mod_cast hm_cast ▸ hmk, ?_⟩
      zify; rw [hm_cast]; linarith
    · subst hju
      exact ⟨by nlinarith, ⟨(j : ℤ), by push_cast; ring⟩⟩
  rw [hcongr, himg, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by nlinarith),
    Finset.card_range]

private lemma dvd_of_dvd_prime_pow_of_le {p e d₁ d₂ : ℕ} (hp : p.Prime) (hd₁ : d₁ ∣ p ^ e)
    (hd₂ : d₂ ∣ p ^ e) (hle : d₁ ≤ d₂) : d₁ ∣ d₂ := by
  obtain ⟨k₁, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
  obtain ⟨k₂, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₂
  exact Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle)

private lemma injOn_mod_prod_range {q M : ℕ} (hcop : Nat.Coprime q M) :
    Set.InjOn (fun x : ℕ ↦ (x % q, x % M)) (Finset.range (q * M)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_range] at hx hy
  have h1 : x ≡ y [MOD q] := (Prod.mk.inj hxy).1
  have h2 : x ≡ y [MOD M] := (Prod.mk.inj hxy).2
  have hqM : x ≡ y [MOD q * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hqM

private lemma image_mod_prod_range {q M : ℕ} (hq : 1 ≤ q) (hM : 1 ≤ M) (hcop : Nat.Coprime q M) :
    (Finset.range (q * M)).image (fun x : ℕ ↦ (x % q, x % M)) =
      Finset.range q ×ˢ Finset.range M := by
  refine Finset.eq_of_subset_of_card_le (fun uv huv ↦ ?_) ?_
  · rcases Finset.mem_image.mp huv with ⟨x, _, rfl⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt x hq), Finset.mem_range.mpr (Nat.mod_lt x hM)⟩
  · rw [Finset.card_image_of_injOn (injOn_mod_prod_range hcop), Finset.card_range,
      Finset.card_product, Finset.card_range, Finset.card_range]

private lemma int_dvd_sub_iff_gcd_and_gcd {q M m : ℕ} (hcop : Nat.Coprime q M) (hm : m ∣ q * M)
    (x : ℕ) (c : ℤ) :
    (m : ℤ) ∣ ((x : ℤ) - c) ↔
      ((m.gcd q : ℕ) : ℤ) ∣ (((x % q : ℕ) : ℤ) - c) ∧
        ((m.gcd M : ℕ) : ℤ) ∣ (((x % M : ℕ) : ℤ) - c) := by
  have hm_eq : m.gcd q * m.gcd M = m :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hm
  have hcop_m : Nat.Coprime (m.gcd q) (m.gcd M) := hcop.gcd_both m m
  rw [← int_dvd_sub_mod_iff (Nat.gcd_dvd_right m q) x c,
    ← int_dvd_sub_mod_iff (Nat.gcd_dvd_right m M) x c]
  simp only [Int.ofNat_dvd_left]
  refine ⟨fun h ↦ ⟨dvd_trans (Nat.gcd_dvd_left m q) h, dvd_trans (Nat.gcd_dvd_left m M) h⟩,
    fun ⟨h1, h2⟩ ↦ hm_eq ▸ hcop_m.mul_dvd_of_dvd_of_dvd h1 h2⟩

private lemma card_filter_coprime_mul_eq_sum {ι : Type*} (s : Finset ι) {m : ι → ℕ}
    {q M : ℕ} (hq : 1 ≤ q) (hM : 1 ≤ M) (hcop : Nat.Coprime q M)
    (hdvd : ∀ i ∈ s, m i ∣ q * M) (c : ι → ℤ) :
    ((Finset.range (q * M)).filter (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - c i))).card =
      ∑ v ∈ Finset.range M,
        ((Finset.range q).filter
          (fun u : ℕ ↦ ∃ i ∈ s.filter (fun i ↦ (((m i).gcd M : ℕ) : ℤ) ∣ ((v : ℤ) - c i)),
            (((m i).gcd q : ℕ) : ℤ) ∣ ((u : ℤ) - c i))).card := by
  let P : ℕ × ℕ → Prop := fun uv ↦
    ∃ i ∈ s, (((m i).gcd q : ℕ) : ℤ) ∣ ((uv.1 : ℤ) - c i) ∧
      (((m i).gcd M : ℕ) : ℤ) ∣ ((uv.2 : ℤ) - c i)
  have himg : ((Finset.range (q * M)).filter
      (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - c i))).image (fun x : ℕ ↦ (x % q, x % M)) =
        (Finset.range q ×ˢ Finset.range M).filter P := by
    ext uv
    simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨x, ⟨_, i, hi, hxi⟩, huv⟩ ↦ ?_, fun ⟨huv, hP⟩ ↦ ?_⟩
    · subst huv
      exact ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt x hq), Finset.mem_range.mpr (Nat.mod_lt x hM)⟩,
        i, hi, (int_dvd_sub_iff_gcd_and_gcd hcop (hdvd i hi) x (c i)).mp hxi⟩
    · rw [← image_mod_prod_range hq hM hcop, Finset.mem_image] at huv
      rcases huv with ⟨x, hx, rfl⟩
      rcases hP with ⟨i, hi, h1, h2⟩
      exact ⟨x, ⟨hx, i, hi, (int_dvd_sub_iff_gcd_and_gcd hcop (hdvd i hi) x (c i)).mpr ⟨h1, h2⟩⟩,
        rfl⟩
  have hinj : Set.InjOn (fun x : ℕ ↦ (x % q, x % M))
      ((Finset.range (q * M)).filter (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - c i))) :=
    (injOn_mod_prod_range hcop).mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product_right]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  exact propext ⟨fun ⟨i, hi, h1, h2⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨hi, h2⟩, h1⟩,
    fun ⟨i, hi, h1⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).1, h1, (Finset.mem_filter.mp hi).2⟩⟩

/-- **Prime-Power Chinese Remainder Fiberwise Compression**: if $q = p^e$ for a prime $p$ and
$M \ge 1$ are coprime, $m_i \mid q M$ for all $i \in s$, and integer shifts $(a'_i)$ satisfy
$q \mid a'_i$ and $a'_i \equiv a_i \pmod{M}$, then clearing the $q$-components does not increase
the union count on $\{0, \dots, q M - 1\}$. -/
theorem card_filter_le_of_prime_pow_coprime {ι : Type*} (s : Finset ι) {m : ι → ℕ}
    {q M p e : ℕ} (hM : 1 ≤ M) (hcop : Nat.Coprime q M) (hp : p.Prime)
    (hq_eq : q = p ^ e) (hdvd : ∀ i ∈ s, m i ∣ q * M) {a a' : ι → ℤ}
    (ha'0 : ∀ i ∈ s, (q : ℤ) ∣ a' i) (ha'M : ∀ i ∈ s, (M : ℤ) ∣ (a' i - a i)) :
    ((Finset.range (q * M)).filter (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - a' i))).card ≤
      ((Finset.range (q * M)).filter (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - a i))).card := by
  have hq : 1 ≤ q := by
    rw [hq_eq, ← Nat.pow_zero p]
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mpr (Nat.zero_le e)
  -- Step 1: Decompose counts fiberwise over `v ∈ [0, M)` and match active `M`-fiber index sets.
  rw [card_filter_coprime_mul_eq_sum s hq hM hcop hdvd a',
    card_filter_coprime_mul_eq_sum s hq hM hcop hdvd a]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hJ_eq : s.filter (fun i ↦ (((m i).gcd M : ℕ) : ℤ) ∣ ((v : ℤ) - a' i)) =
      s.filter (fun i ↦ (((m i).gcd M : ℕ) : ℤ) ∣ ((v : ℤ) - a i)) := by
    refine Finset.filter_congr fun i hi ↦ ?_
    have hm'M : (((m i).gcd M : ℕ) : ℤ) ∣ (M : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (m i) M)
    have hdiff : (((m i).gcd M : ℕ) : ℤ) ∣ (a' i - a i) := dvd_trans hm'M (ha'M i hi)
    have hsplit : (v : ℤ) - a i = ((v : ℤ) - a' i) + (a' i - a i) := by ring
    rw [hsplit, dvd_add_left hdiff]
  rw [hJ_eq]
  set J := s.filter (fun i ↦ (((m i).gcd M : ℕ) : ℤ) ∣ ((v : ℤ) - a i))
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · simp [hJ]
  · -- Step 2: On each nonempty fiber `J`, pick `i₀ ∈ J` minimizing `d = gcd(m i, q)`; since all
    -- `gcd(m i, q)` divide `p ^ e`, `d` divides every `gcd(m i, q)` for `i ∈ J`.
    obtain ⟨i₀, hi₀J, hi₀_min⟩ := J.exists_min_image (fun i ↦ (m i).gcd q) hJ
    set d := (m i₀).gcd q
    have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right (m i₀) q
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_q hq
    have hq_mul : q = d * (q / d) := (Nat.mul_div_cancel' hd_dvd_q).symm
    have hleft_eq : (Finset.range q).filter
        (fun u : ℕ ↦ ∃ i ∈ J, (((m i).gcd q : ℕ) : ℤ) ∣ ((u : ℤ) - a' i)) =
          (Finset.range q).filter (fun u : ℕ ↦ (d : ℤ) ∣ ((u : ℤ) - 0)) := by
      refine Finset.filter_congr fun u _ ↦ ?_
      rw [sub_zero]
      refine ⟨fun ⟨i, hiJ, hui⟩ ↦ ?_, fun hdu ↦ ?_⟩
      · have his : i ∈ s := (Finset.mem_filter.mp hiJ).1
        have hqi_a' : (((m i).gcd q : ℕ) : ℤ) ∣ a' i :=
          dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (m i) q)) (ha'0 i his)
        have hqi_u : (((m i).gcd q : ℕ) : ℤ) ∣ (u : ℤ) := by
          simpa only [sub_add_cancel] using dvd_add hui hqi_a'
        have hd_qi : d ∣ (m i).gcd q := dvd_of_dvd_prime_pow_of_le hp
          (hq_eq ▸ hd_dvd_q) (hq_eq ▸ Nat.gcd_dvd_right (m i) q) (hi₀_min i hiJ)
        exact dvd_trans (Int.ofNat_dvd.mpr hd_qi) hqi_u
      · have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀J).1
        have hd_a' : (d : ℤ) ∣ a' i₀ :=
          dvd_trans (Int.ofNat_dvd.mpr hd_dvd_q) (ha'0 i₀ hi₀s)
        exact ⟨i₀, hi₀J, Int.dvd_sub hdu hd_a'⟩
    -- Step 3: Collapse the cleared `q`-fiber to `q / d` and lower-bound the original fiber by `i₀`.
    have hsub : (Finset.range q).filter (fun u : ℕ ↦ (d : ℤ) ∣ ((u : ℤ) - a i₀)) ⊆
        (Finset.range q).filter
          (fun u : ℕ ↦ ∃ i ∈ J, (((m i).gcd q : ℕ) : ℤ) ∣ ((u : ℤ) - a i)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_r, hdu⟩
      exact Finset.mem_filter.mpr ⟨hu_r, i₀, hi₀J, hdu⟩
    calc ((Finset.range q).filter
          (fun u : ℕ ↦ ∃ i ∈ J, (((m i).gcd q : ℕ) : ℤ) ∣ ((u : ℤ) - a' i))).card
        = ((Finset.range (d * (q / d))).filter (fun u : ℕ ↦ (d : ℤ) ∣ ((u : ℤ) - 0))).card := by
          rw [hleft_eq, ← hq_mul]
      _ = q / d := card_filter_range_mul_dvd_sub hd_pos (q / d) 0
      _ = ((Finset.range (d * (q / d))).filter
            (fun u : ℕ ↦ (d : ℤ) ∣ ((u : ℤ) - a i₀))).card :=
          (card_filter_range_mul_dvd_sub hd_pos (q / d) (a i₀)).symm
      _ = ((Finset.range q).filter (fun u : ℕ ↦ (d : ℤ) ∣ ((u : ℤ) - a i₀))).card := by
          rw [← hq_mul]
      _ ≤ ((Finset.range q).filter
            (fun u : ℕ ↦ ∃ i ∈ J, (((m i).gcd q : ℕ) : ℤ) ∣ ((u : ℤ) - a i))).card :=
          Finset.card_le_card hsub

/-- **Rogers's Modular Cardinality Inequality (common-multiple form)**: for any finite family of
moduli $(m_i)_{i \in s}$, any positive common multiple $N \ge 1$ ($m_i \mid N$ for all $i \in s$),
and any integer shifts $(a_i)_{i \in s}$, the number of $x \in \{0, \dots, N - 1\}$ divisible by
some $m_i$ is at most the number of $x \in \{0, \dots, N - 1\}$ satisfying $m_i \mid (x - a_i)$
for some $i \in s$. -/
theorem card_filter_common_mul_dvd_le {ι : Type*} (s : Finset ι) {m : ι → ℕ}
    (a : ι → ℤ) {N : ℕ} (hN : 1 ≤ N) (hdvd : ∀ i ∈ s, m i ∣ N) :
    ((Finset.range N).filter (fun x : ℕ ↦ ∃ i ∈ s, m i ∣ x)).card ≤
      ((Finset.range N).filter (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - a i))).card := by
  classical
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  suffices hind : ∀ (P : Finset ℕ) (b : ι → ℤ),
      (∀ p ∈ N.primeFactors \ P, ∀ i ∈ s, ((ordProj[p] N : ℕ) : ℤ) ∣ b i) →
      ((Finset.range N).filter (fun x : ℕ ↦ ∃ i ∈ s, m i ∣ x)).card ≤
        ((Finset.range N).filter (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - b i))).card by
    exact hind N.primeFactors a (by simp)
  intro P
  induction P using Finset.induction_on with
  | empty =>
    -- Step 1 (Base case `P = ∅`): every primary part of `N` divides `b i`, so `m i ∣ b i`.
    intro b hb
    refine le_of_eq (congrArg Finset.card (Finset.filter_congr fun x _ ↦ exists_congr fun i ↦
      and_congr_right fun hi ↦ ?_))
    have hN_dvd : N ∣ (b i).natAbs := by
      refine (Nat.dvd_iff_prime_pow_dvd_dvd (b i).natAbs N).mpr fun p k hp hpk ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hpN : p ∣ N := dvd_trans (dvd_pow_self p hk) hpk
        have hp_mem : p ∈ N.primeFactors \ ∅ := by simp [Nat.mem_primeFactors, hp, hpN, hN0]
        have hord : ordProj[p] N ∣ (b i).natAbs := Int.ofNat_dvd_left.mp (hb p hp_mem i hi)
        exact dvd_trans ((hp.pow_dvd_iff_dvd_ordProj hN0).mp hpk) hord
    have hmi_dvd : (m i : ℤ) ∣ b i :=
      Int.ofNat_dvd_left.mpr (dvd_trans (hdvd i hi) hN_dvd)
    rw [dvd_sub_left hmi_dvd, Int.ofNat_dvd]
  | @insert p P hpP ih =>
    -- Step 2 (Inductive step): clear the `p`-primary shift component via Bézout CRT compression.
    intro b hb
    by_cases hpN : p ∈ N.primeFactors
    · have hp : p.Prime := (Nat.mem_primeFactors.mp hpN).1
      let q : ℕ := ordProj[p] N
      let M : ℕ := ordCompl[p] N
      have hqM : q * M = N := Nat.ordProj_mul_ordCompl_eq_self N p
      have hM : 1 ≤ M := Nat.ordCompl_pos p hN0
      have hcop : Nat.Coprime q M := (Nat.coprime_ordCompl hp hN0).pow_left (N.factorization p)
      have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q M + (M : ℤ) * Nat.gcdB q M := by
        simpa [Nat.coprime_iff_gcd_eq_one.mp hcop] using Nat.gcd_eq_gcd_ab q M
      let b' : ι → ℤ := fun i ↦ b i * ((q : ℤ) * Nat.gcdA q M)
      have hb'0 : ∀ i ∈ s, (q : ℤ) ∣ b' i := fun i _ ↦ ⟨b i * Nat.gcdA q M, by dsimp [b']; ring⟩
      have hb'M : ∀ i ∈ s, (M : ℤ) ∣ (b' i - b i) := fun i _ ↦ by
        refine ⟨-b i * Nat.gcdB q M, ?_⟩
        have hq1 : (q : ℤ) * Nat.gcdA q M - 1 = -(M : ℤ) * Nat.gcdB q M := by linarith
        calc b' i - b i = b i * ((q : ℤ) * Nat.gcdA q M - 1) := by dsimp [b']; ring
          _ = b i * (-(M : ℤ) * Nat.gcdB q M) := by rw [hq1]
          _ = (M : ℤ) * (-b i * Nat.gcdB q M) := by ring
      have hb'_ih : ∀ r ∈ N.primeFactors \ P, ∀ i ∈ s, ((ordProj[r] N : ℕ) : ℤ) ∣ b' i := by
        intro r hr i hi
        rcases eq_or_ne r p with rfl | hrp
        · exact hb'0 i hi
        · have hr' : r ∈ N.primeFactors \ insert p P := by
            rw [Finset.mem_sdiff] at hr
            rw [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨hr.1, not_or.mpr ⟨hrp, hr.2⟩⟩
          exact dvd_mul_of_dvd_left (hb r hr' i hi) _
      refine (ih b' hb'_ih).trans ?_
      rw [← hqM]
      exact card_filter_le_of_prime_pow_coprime s hM hcop hp rfl (hqM ▸ hdvd) hb'0 hb'M
    · refine ih b fun r hr i hi ↦ hb r ?_ i hi
      rw [Finset.mem_sdiff] at hr
      rw [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨hr.1, not_or.mpr ⟨fun hrp ↦ hpN (hrp ▸ hr.1), hr.2⟩⟩

/-- **Rogers's Modular Cardinality Inequality**: for any finite family of positive moduli
$(m_i)_{i \in s}$ ($m_i \ge 1$) with least common multiple $L = \mathrm{lcm}_{i \in s}(m_i)$ and
any integer shifts $(a_i)_{i \in s}$, the homogeneous union of multiples in $\{0, \dots, L - 1\}$
has cardinality at most that of the shifted congruence union. -/
theorem card_filter_lcm_dvd_le_card_filter_lcm_dvd_sub {ι : Type*} (s : Finset ι) {m : ι → ℕ}
    (hm : ∀ i ∈ s, 1 ≤ m i) (a : ι → ℤ) :
    ((Finset.range (s.lcm m)).filter (fun x : ℕ ↦ ∃ i ∈ s, m i ∣ x)).card ≤
      ((Finset.range (s.lcm m)).filter
        (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - a i))).card :=
  card_filter_common_mul_dvd_le s a (one_le_lcm_of_pos s hm) fun _ hi ↦ Finset.dvd_lcm hi

/-- Finite-tuple (`Fin ℓ`) specialization of
`PaperLib.Nat.card_filter_lcm_dvd_le_card_filter_lcm_dvd_sub`. -/
theorem card_filter_lcm_dvd_le_card_filter_lcm_dvd_sub_fin {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (a : Fin ℓ → ℤ) :
    ((Finset.range (Finset.univ.lcm n)).filter (fun x : ℕ ↦ ∃ i, n i ∣ x)).card ≤
      ((Finset.range (Finset.univ.lcm n)).filter
        (fun x : ℕ ↦ ∃ i, (n i : ℤ) ∣ ((x : ℤ) - a i))).card := by
  simpa using card_filter_lcm_dvd_le_card_filter_lcm_dvd_sub Finset.univ (fun i _ ↦ hn i) a

/-- Degenerate-modulus witness: at $m = (0)$, the least common multiple collapses to $0$. -/
theorem lcm_univ_zero_singleton : Finset.univ.lcm (![0] : Fin 1 → ℕ) = 0 := by
  decide

/-- Degenerate-modulus prefix witness: on $\{0\}$ ($N = 1$) with $m = (0)$ and $a = (1)$, the
homogeneous count ($1$) strictly exceeds the shifted count ($0$). -/
theorem card_filter_range_one_zero_gt_sub_one :
    ((Finset.range 1).filter
        (fun x : ℕ ↦ ∃ i : Fin 1, ((![0] : Fin 1 → ℕ) i : ℤ) ∣
          ((x : ℤ) - (![1] : Fin 1 → ℤ) i))).card <
      ((Finset.range 1).filter (fun x : ℕ ↦ ∃ i : Fin 1, (![0] : Fin 1 → ℕ) i ∣ x)).card := by
  decide

end Nat

namespace ProbabilityTheory

/-! ### Part 2: Asymptotic natural density Rogers inequality -/

private lemma hasAsymptoticDensity_of_periodic {L : ℕ} (hL : 1 ≤ L) (P : ℕ → Prop)
    [DecidablePred P] (hper : ∀ x : ℕ, P (x % L) ↔ P x) :
    HasAsymptoticDensity {x : ℕ | P x}
      ((((Finset.range L).filter P).card : ℝ) / (L : ℝ)) := by
  have hL0 : L ≠ 0 := Nat.ne_of_gt hL
  have : NeZero L := ⟨hL0⟩
  let R : Finset (ZMod L) := Finset.univ.filter (fun z : ZMod L ↦ P z.val)
  have hset : {x : ℕ | P x} = {x : ℕ | (x : ZMod L) ∈ R} := by
    ext x
    simp only [Set.mem_ofPred_eq, R, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.val_natCast, hper x]
  have hcard : R.card = ((Finset.range L).filter P).card := by
    have himg : R.image ZMod.val = (Finset.range L).filter P := by
      ext u
      simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      refine ⟨fun ⟨z, hz, hzu⟩ ↦ ⟨hzu ▸ ZMod.val_lt z, hzu ▸ hz⟩, fun ⟨hu_lt, huP⟩ ↦ ?_⟩
      refine ⟨(u : ZMod L), ?_, ?_⟩
      · rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt]
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt]
    rw [← himg, Finset.card_image_of_injective _ (ZMod.val_injective L)]
  rw [hset, ← hcard]
  exact hasAsymptoticDensity_setOf_natCast_mem hL0 R

/-- For any finite family of positive moduli $(m_i)_{i \in s}$ ($m_i \ge 1$) with
$L = \mathrm{lcm}_{i \in s}(m_i)$, the homogeneous divisibility union
$\{x \in \mathbb{N} \mid \exists i \in s,\; m_i \mid x\}$ has rational asymptotic natural density
$|\{0 \le x < L \mid \exists i \in s,\; m_i \mid x\}| / L$. -/
theorem hasAsymptoticDensity_setOf_exists_dvd {ι : Type*} (s : Finset ι) {m : ι → ℕ}
    (hm : ∀ i ∈ s, 1 ≤ m i) :
    HasAsymptoticDensity {x : ℕ | ∃ i ∈ s, m i ∣ x}
      ((((Finset.range (s.lcm m)).filter (fun x : ℕ ↦ ∃ i ∈ s, m i ∣ x)).card : ℝ) /
        ((s.lcm m : ℕ) : ℝ)) := by
  refine hasAsymptoticDensity_of_periodic (one_le_lcm_of_pos s hm)
    (fun x : ℕ ↦ ∃ i ∈ s, m i ∣ x) fun x ↦ ?_
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  exact Nat.dvd_mod_iff (Finset.dvd_lcm hi)

/-- For any finite family of positive moduli $(m_i)_{i \in s}$ ($m_i \ge 1$) with
$L = \mathrm{lcm}_{i \in s}(m_i)$ and integer shifts $(a_i)_{i \in s}$, the congruence union
$\{x \in \mathbb{N} \mid \exists i \in s,\; x \equiv a_i \pmod{m_i}\}$ has rational asymptotic
natural density $|\{0 \le x < L \mid \exists i \in s,\; m_i \mid (x - a_i)\}| / L$. -/
theorem hasAsymptoticDensity_setOf_exists_modEq {ι : Type*} (s : Finset ι) {m : ι → ℕ}
    (hm : ∀ i ∈ s, 1 ≤ m i) (a : ι → ℤ) :
    HasAsymptoticDensity {x : ℕ | ∃ i ∈ s, (x : ℤ) ≡ a i [ZMOD (m i : ℤ)]}
      ((((Finset.range (s.lcm m)).filter
          (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - a i))).card : ℝ) /
        ((s.lcm m : ℕ) : ℝ)) := by
  have hset : {x : ℕ | ∃ i ∈ s, (x : ℤ) ≡ a i [ZMOD (m i : ℤ)]} =
      {x : ℕ | ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - a i)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    rw [Int.modEq_iff_dvd, dvd_sub_comm]
  rw [hset]
  refine hasAsymptoticDensity_of_periodic (one_le_lcm_of_pos s hm)
    (fun x : ℕ ↦ ∃ i ∈ s, (m i : ℤ) ∣ ((x : ℤ) - a i)) fun x ↦ ?_
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  exact (int_dvd_sub_mod_iff (Finset.dvd_lcm hi) x (a i)).symm

/-- **Rogers's Extremal Density Inequality**: for any finite family of positive moduli
$(m_i)_{i \in s}$ ($m_i \ge 1$) and integer shifts $(a_i)_{i \in s}$, the asymptotic natural
density of $\{x \in \mathbb{N} \mid \exists i \in s,\; m_i \mid x\}$ is at most the asymptotic
natural density of $\{x \in \mathbb{N} \mid \exists i \in s,\; x \equiv a_i \pmod{m_i}\}$. -/
theorem setAsymptoticDensity_biUnion_dvd_le {ι : Type*} (s : Finset ι) {m : ι → ℕ}
    (hm : ∀ i ∈ s, 1 ≤ m i) (a : ι → ℤ) :
    setAsymptoticDensity {x : ℕ | ∃ i ∈ s, m i ∣ x} ≤
      setAsymptoticDensity {x : ℕ | ∃ i ∈ s, (x : ℤ) ≡ a i [ZMOD (m i : ℤ)]} := by
  rw [(hasAsymptoticDensity_setOf_exists_dvd s hm).setAsymptoticDensity_eq,
    (hasAsymptoticDensity_setOf_exists_modEq s hm a).setAsymptoticDensity_eq]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.card_filter_lcm_dvd_le_card_filter_lcm_dvd_sub s hm a))
    (Nat.cast_nonneg _)

/-- Finite-tuple (`Fin ℓ`) specialization of
`PaperLib.ProbabilityTheory.setAsymptoticDensity_biUnion_dvd_le`. -/
theorem setAsymptoticDensity_iUnion_dvd_le_fin {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (a : Fin ℓ → ℤ) :
    setAsymptoticDensity {x : ℕ | ∃ i, n i ∣ x} ≤
      setAsymptoticDensity {x : ℕ | ∃ i, (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]} := by
  simpa using setAsymptoticDensity_biUnion_dvd_le Finset.univ (fun i _ ↦ hn i) a

/-! ### Part 3: Strict-inequality and degenerate-modulus sharpness witnesses -/

/-- For $m = (2, 2)$, the homogeneous divisibility union has asymptotic natural density $1 / 2$. -/
theorem setAsymptoticDensity_iUnion_dvd_two_two :
    setAsymptoticDensity {x : ℕ | ∃ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i ∣ x} = 1 / 2 := by
  have hset : {x : ℕ | ∃ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i ∣ x} = {x : ℕ | Even x} := by
    ext x
    simp [Fin.exists_fin_two, even_iff_two_dvd]
  rw [hset]
  exact hasAsymptoticDensity_even.setAsymptoticDensity_eq

/-- For $m = (2, 2)$ and shifts $a = (0, 1)$, the congruence union covers $\mathbb{N}$ and has
asymptotic natural density $1$. -/
theorem setAsymptoticDensity_iUnion_modEq_two_two_zero_one :
    setAsymptoticDensity
      {x : ℕ | ∃ i : Fin 2,
        (x : ℤ) ≡ (![0, 1] : Fin 2 → ℤ) i [ZMOD ((![2, 2] : Fin 2 → ℕ) i : ℤ)]} = 1 := by
  have hset : {x : ℕ | ∃ i : Fin 2,
      (x : ℤ) ≡ (![0, 1] : Fin 2 → ℤ) i [ZMOD ((![2, 2] : Fin 2 → ℕ) i : ℤ)]} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat,
      Int.ModEq]
    omega
  rw [hset, setAsymptoticDensity_univ]

/-- Positive strict-inequality witness: for $m = (2, 2)$ and $a = (0, 1)$, Rogers's density
inequality is strict ($1 / 2 < 1$). -/
theorem setAsymptoticDensity_iUnion_dvd_lt_modEq_two_two :
    setAsymptoticDensity {x : ℕ | ∃ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i ∣ x} <
      setAsymptoticDensity
        {x : ℕ | ∃ i : Fin 2,
          (x : ℤ) ≡ (![0, 1] : Fin 2 → ℤ) i [ZMOD ((![2, 2] : Fin 2 → ℕ) i : ℤ)]} := by
  rw [setAsymptoticDensity_iUnion_dvd_two_two, setAsymptoticDensity_iUnion_modEq_two_two_zero_one]
  norm_num

/-- Sharpness witness at modulus $0$: for $m = (0)$ and $a = (1)$, the empirical initial density at
$n = 1$ satisfies $D_{\mathrm{shift}}(1) = 0 < 1 = D_{\mathrm{hom}}(1)$. -/
theorem natInitialDensity_iUnion_modEq_lt_dvd_zero_one :
    natInitialDensity
        {x : ℕ | ∃ i : Fin 1,
          (x : ℤ) ≡ (![1] : Fin 1 → ℤ) i [ZMOD ((![0] : Fin 1 → ℕ) i : ℤ)]} 1 <
      natInitialDensity {x : ℕ | ∃ i : Fin 1, (![0] : Fin 1 → ℕ) i ∣ x} 1 := by
  have hshift : {x : ℕ | ∃ i : Fin 1,
      (x : ℤ) ≡ (![1] : Fin 1 → ℤ) i [ZMOD ((![0] : Fin 1 → ℕ) i : ℤ)]} = {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.exists_fin_one,
      Matrix.cons_val_zero, Nat.cast_zero, Int.ModEq, Int.emod_zero]
    omega
  have hhom : {x : ℕ | ∃ i : Fin 1, (![0] : Fin 1 → ℕ) i ∣ x} = {0} := by
    ext x
    simp
  rw [hshift, hhom, natInitialDensity_def, natInitialDensity_def, natInitialCount_def,
    natInitialCount_def, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton]
  norm_num

/-- Sharpness witness for `PaperLib.ProbabilityTheory.hasAsymptoticDensity_setOf_exists_dvd`: when
$1 \le m_i$ is omitted ($m = (0, 2)$), the period $\mathrm{lcm}(0, 2) = 0$ collapses and the
period-ratio formula yields $0$ instead of the true asymptotic natural density $1 / 2$. -/
theorem not_hasAsymptoticDensity_setOf_exists_dvd_zero_two_lcm :
    ¬ HasAsymptoticDensity {x : ℕ | ∃ i : Fin 2, (![0, 2] : Fin 2 → ℕ) i ∣ x}
      ((((Finset.range (Finset.univ.lcm (![0, 2] : Fin 2 → ℕ))).filter
          (fun x : ℕ ↦ ∃ i : Fin 2, (![0, 2] : Fin 2 → ℕ) i ∣ x)).card : ℝ) /
        ((Finset.univ.lcm (![0, 2] : Fin 2 → ℕ) : ℕ) : ℝ)) := by
  have hlcm : Finset.univ.lcm (![0, 2] : Fin 2 → ℕ) = 0 := by decide
  have hset : {x : ℕ | ∃ i : Fin 2, (![0, 2] : Fin 2 → ℕ) i ∣ x} = {x : ℕ | Even x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_dvd_iff, even_iff_two_dvd]
    omega
  rw [hlcm, hset]
  simp only [Nat.cast_zero, div_zero]
  intro h0
  have heq := h0.unique hasAsymptoticDensity_even
  norm_num at heq

end ProbabilityTheory

end PaperLib
