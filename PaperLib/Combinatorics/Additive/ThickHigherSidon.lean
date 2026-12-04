module

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.PrimeCounting

/-!
# Bose–Chowla Sets and Thick Higher Sidon Constructions

This module develops finite base-`B` radix uniqueness on `ℕ`, the counting upper bound for
bounded $B_h[g]$ sets in `{1, ..., M} ⊂ ℤ`, the modular and integer Bose–Chowla constructions
of $p$-element $B_r$ sets in `ZMod (p ^ r - 1)` and `{1, ..., p ^ r - 1} ⊂ ℤ`, and the
resulting sequences of thick $B_{h-1}$ sets in `ℤ` whose $B_h[g]$-density tends to `0`.

## Main declarations

* `Nat.eq_of_sum_range_mul_pow_eq`: uniqueness of finite base-`B` radix expansions on `ℕ`.
* `Finset.choose_add_sub_one_le_of_isAddSidonOfOrder_Icc`,
  `Finset.card_pow_le_of_isAddSidonOfOrder_Icc`,
  `Finset.card_le_rpow_of_isAddSidonOfOrder_Icc`: counting upper bounds for $B_h[g]$ subsets
  of `{1, ..., M} ⊂ ℤ`.
* `ZMod.boseChowlaMap`, `ZMod.boseChowlaMap_inj`, `ZMod.boseChowlaSet`,
  `ZMod.boseChowlaSet_def`, `ZMod.mem_boseChowlaSet_iff`, `ZMod.card_boseChowlaSet`,
  `ZMod.isAddSidonOfOrder_boseChowlaSet`: modular Bose–Chowla $B_r$ set in `ZMod (p ^ r - 1)`.
* `Int.boseChowlaSet`, `Int.boseChowlaSet_def`, `Int.mem_boseChowlaSet_iff`,
  `Int.card_boseChowlaSet`, `Int.mem_boseChowlaSet_Icc`,
  `Int.isAddSidonOfOrder_boseChowlaSet`: integer Bose–Chowla $B_r$ set in
  `{1, ..., p ^ r - 1} ⊂ ℤ`.
* `Int.boseChowlaSeq`, `Int.boseChowlaSeq_of_le`, `Int.isAddSidonOfOrder_boseChowlaSeq`,
  `Int.mem_boseChowlaSeq_Icc`, `Int.tendsto_card_boseChowlaSeq`,
  `Int.tendsto_subcard_div_card_boseChowlaSeq`,
  `Int.exists_not_isAddSidonOfOrder_boseChowlaSeq`: sequences of finite $B_{h-1}$ sets in `ℤ`
  with vanishing $B_h[g]$-density.
* `ZMod.boseChowlaSet_three_two_witness`,
  `Int.exists_boseChowlaSeq_not_isAddSidonOfOrder_witness`: concrete non-vacuity and separation
  witnesses.
-/

public section

open Finset

namespace ZMod

private lemma boseChowla_mod_pos (p r : ℕ) [hp : Fact p.Prime] (hr : 2 ≤ r) :
    0 < p ^ r - 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpr_gt : p < p ^ r := by
    simpa using Nat.pow_lt_pow_right hp.out.one_lt (by omega : 1 < r)
  omega

private noncomputable def boseChowlaGen (p r : ℕ) [Fact p.Prime] : (GaloisField p r)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (GaloisField p r)ˣ))

private lemma boseChowlaGen_spec (p r : ℕ) [Fact p.Prime] :
    ∀ x : (GaloisField p r)ˣ, x ∈ Subgroup.zpowers (boseChowlaGen p r) :=
  Classical.choose_spec (IsCyclic.exists_generator (α := (GaloisField p r)ˣ))

private lemma boseChowlaGen_pow_card_sub_one (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    (boseChowlaGen p r : GaloisField p r) ^ (p ^ r - 1) = 1 := by
  have : Fintype (GaloisField p r)ˣ := Fintype.ofFinite (GaloisField p r)ˣ
  have hcard : Fintype.card (GaloisField p r)ˣ = p ^ r - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, GaloisField.card p r (by omega)]
  have hu : boseChowlaGen p r ^ (p ^ r - 1) = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  simpa using congrArg Units.val hu

private lemma exists_nat_pow_boseChowlaGen_eq (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r)
    (x : (GaloisField p r)ˣ) :
    ∃ d : ℕ, d < p ^ r - 1 ∧ (boseChowlaGen p r : GaloisField p r) ^ d = x := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (boseChowlaGen_spec p r x)
  have hM_pos : 0 < p ^ r - 1 := boseChowla_mod_pos p r hr
  let M : ℕ := p ^ r - 1
  let d : ℕ := (k % (M : ℤ)).toNat
  have hd_nonneg : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (by omega)
  have hd_coe : (d : ℤ) = k % (M : ℤ) := Int.toNat_of_nonneg hd_nonneg
  have hd_lt : d < M := Int.ofNat_lt.mp (hd_coe ▸ Int.emod_lt_of_pos k (by omega))
  refine ⟨d, hd_lt, ?_⟩
  have hu_pow : boseChowlaGen p r ^ M = 1 :=
    Units.ext (by simpa using boseChowlaGen_pow_card_sub_one p r hr)
  have hx_eq : boseChowlaGen p r ^ d = x := by
    rw [← hk, ← Int.mul_ediv_add_emod k M, zpow_add, zpow_mul, zpow_natCast, hu_pow, one_zpow,
      one_mul, ← hd_coe, zpow_natCast]
  simpa using congrArg Units.val hx_eq

private lemma boseChowlaGen_notMem_range_algebraMap (p r : ℕ) [hp : Fact p.Prime] (hr : 2 ≤ r) :
    (boseChowlaGen p r : GaloisField p r) ∉ Set.range (algebraMap (ZMod p) (GaloisField p r)) := by
  rintro ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact (boseChowlaGen p r).ne_zero hc.symm
  have hpow_p : (boseChowlaGen p r : GaloisField p r) ^ (p - 1) = 1 := by
    rw [← hc, ← map_pow, ZMod.pow_card_sub_one_eq_one hc_ne, map_one]
  have hu_pow : boseChowlaGen p r ^ (p - 1) = 1 := Units.ext (by simpa using hpow_p)
  have hord : orderOf (boseChowlaGen p r) = p ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (boseChowlaGen_spec p r),
      Nat.card_units, GaloisField.card p r (by omega)]
  have hdvd : p ^ r - 1 ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hu_pow
  have hp2 : 2 ≤ p := hp.out.two_le
  have hle : p ^ r - 1 ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have hpr_gt : p < p ^ r := by
    simpa using Nat.pow_lt_pow_right hp.out.one_lt (by omega : 1 < r)
  omega

private lemma boseChowlaGen_add_algebraMap_ne_zero (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r)
    (a : ZMod p) :
    (boseChowlaGen p r : GaloisField p r) + algebraMap (ZMod p) (GaloisField p r) a ≠ 0 := by
  intro h
  apply boseChowlaGen_notMem_range_algebraMap p r hr
  exact ⟨-a, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩

private noncomputable def boseChowlaExp (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) (a : ZMod p) : ℕ :=
  Classical.choose (exists_nat_pow_boseChowlaGen_eq p r hr
    (Units.mk0 _ (boseChowlaGen_add_algebraMap_ne_zero p r hr a)))

private lemma pow_boseChowlaExp_eq (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) (a : ZMod p) :
    (boseChowlaGen p r : GaloisField p r) ^ boseChowlaExp p r hr a =
      (boseChowlaGen p r : GaloisField p r) + algebraMap (ZMod p) (GaloisField p r) a :=
  (Classical.choose_spec (exists_nat_pow_boseChowlaGen_eq p r hr
    (Units.mk0 _ (boseChowlaGen_add_algebraMap_ne_zero p r hr a)))).2

/-- Discrete-logarithm map `ZMod p → ZMod (p ^ r - 1)` sending `a` to the exponent of
`θ + a` with respect to a cyclic generator `θ` of `(GaloisField p r)ˣ`. -/
noncomputable def boseChowlaMap (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) (a : ZMod p) :
    ZMod (p ^ r - 1) :=
  (boseChowlaExp p r hr a : ZMod (p ^ r - 1))

end ZMod

end

@[expose] public section

open Finset

namespace Nat

/-- Uniqueness of finite base-`B` radix expansions on `ℕ`: if `2 ≤ B` and `f, g : ℕ → ℕ` satisfy
`f j < B` and `g j < B` for all `j < K`, and their `K`-term base-`B` sums agree, then
`f j = g j` for every `j < K`. -/
theorem eq_of_sum_range_mul_pow_eq {B K : ℕ} {f g : ℕ → ℕ} (hB : 2 ≤ B)
    (hf : ∀ j < K, f j < B) (hg : ∀ j < K, g j < B)
    (hsum : ∑ j ∈ Finset.range K, f j * B ^ j = ∑ j ∈ Finset.range K, g j * B ^ j) :
    ∀ j < K, f j = g j := by
  induction K generalizing f g with
  | zero =>
    intro j hj
    exact (Nat.not_lt_zero j hj).elim
  | succ K ih =>
    have hB_pos : 0 < B := by omega
    have hsplit : ∀ u : ℕ → ℕ,
        ∑ j ∈ Finset.range (K + 1), u j * B ^ j =
          u 0 + B * ∑ j ∈ Finset.range K, u (j + 1) * B ^ j := by
      intro u
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsplit f, hsplit g] at hsum
    have hf0 : f 0 < B := hf 0 (Nat.zero_lt_succ K)
    have hg0 : g 0 < B := hg 0 (Nat.zero_lt_succ K)
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % B) hsum
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hmod
    have htail : ∑ j ∈ Finset.range K, f (j + 1) * B ^ j =
        ∑ j ∈ Finset.range K, g (j + 1) * B ^ j := by
      rw [h0] at hsum
      exact Nat.eq_of_mul_eq_mul_left hB_pos (Nat.add_left_cancel hsum)
    have hrest := ih (fun j hj ↦ hf (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ hg (j + 1) (Nat.succ_lt_succ hj)) htail
    intro j hj
    cases j with
    | zero => exact h0
    | succ j => exact hrest j (Nat.lt_of_succ_lt_succ hj)

end Nat

namespace Finset

private lemma pow_le_descFactorial_add_sub_one (n h : ℕ) :
    n ^ h ≤ (n + h - 1).descFactorial h := by
  induction h with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have h1 : n + (k' + 1 + 1) - 1 = n + (k' + 1) := by omega
      rw [h1, Nat.descFactorial_succ, show n + (k' + 1) - (k' + 1) = n by omega, pow_succ']
      have h2 : n + (k' + 1) - 1 = n + k' := by omega
      have ih' : n ^ (k' + 1) ≤ (n + k').descFactorial (k' + 1) := h2 ▸ ih
      exact Nat.mul_le_mul_left n (ih'.trans (Nat.descFactorial_le _ (by omega)))

/-- Multiset-count upper bound for bounded additive $B_h[g]$ sets: if `1 ≤ h` and
`S ⊆ {1, ..., M} ⊂ ℤ` is an additive $B_h[g]$ set, then `Nat.choose (#S + h - 1) h ≤ g * h * M`. -/
theorem choose_add_sub_one_le_of_isAddSidonOfOrder_Icc {h g M : ℕ} (hh : 1 ≤ h)
    {S : Finset ℤ} (hS : ∀ x ∈ S, (1 : ℤ) ≤ x ∧ x ≤ M)
    (hSidon : Set.IsAddSidonOfOrder (S : Set ℤ) h g) :
    Nat.choose (#S + h - 1) h ≤ g * h * M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hS_empty : S = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦ by have := hS x hx; omega
    rw [hS_empty, Finset.card_empty, zero_add, Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  · let I : Finset ℤ := Finset.Icc (h : ℤ) ((h * M : ℕ) : ℤ)
    let sumFn : Sym S h → ℤ := fun m ↦ ((m : Multiset S).map Subtype.val).sum
    have hmap : ∀ m ∈ (Finset.univ : Finset (Sym S h)), sumFn m ∈ I := by
      intro m _
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · calc (h : ℤ) = ((m : Multiset S).map Subtype.val).card • (1 : ℤ) := by simp
          _ ≤ ((m : Multiset S).map Subtype.val).sum := by
              refine Multiset.card_nsmul_le_sum fun x hx ↦ ?_
              obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
              exact (hS y.1 y.2).1
      · calc ((m : Multiset S).map Subtype.val).sum
            ≤ ((m : Multiset S).map Subtype.val).card • (M : ℤ) := by
              refine Multiset.sum_le_card_nsmul _ _ fun x hx ↦ ?_
              obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
              exact (hS y.1 y.2).2
          _ = ((h * M : ℕ) : ℤ) := by simp
    have hI_card : #I ≤ h * M := by
      have hle : h ≤ h * M := Nat.le_mul_of_pos_right h hM
      have hsub_eq : ((h * M : ℕ) : ℤ) + 1 - (h : ℤ) = ((h * M + 1 - h : ℕ) : ℤ) := by
        omega
      rw [Int.card_Icc, hsub_eq, Int.toNat_natCast]
      omega
    have hchoose : Nat.choose (#S + h - 1) h = #(Finset.univ : Finset (Sym S h)) := by
      rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]
    rw [hchoose, Finset.card_eq_sum_card_fiberwise hmap]
    calc ∑ s ∈ I, #{m : Sym S h | sumFn m = s}
        ≤ ∑ _s ∈ I, g := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          let F₀ : Finset (Sym S h) := Finset.univ.filter fun m ↦ sumFn m = s
          let F : Finset (Sym ℤ h) := F₀.image (Sym.map Subtype.val)
          have hF_card : #F = #F₀ :=
            Finset.card_image_of_injective F₀ (Sym.map_injective Subtype.coe_injective h)
          rw [← hF_card]
          refine hSidon s F fun m' hm' ↦ ?_
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
          have hm_sum : sumFn m = s := (Finset.mem_filter.mp hm).2
          refine ⟨fun a ha ↦ ?_, ?_⟩
          · obtain ⟨y, _, rfl⟩ := Sym.mem_map.mp ha
            exact Finset.mem_coe.mpr y.2
          · simpa [sumFn, Sym.coe_map] using hm_sum
      _ = #I * g := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (h * M) * g := Nat.mul_le_mul_right g hI_card
      _ = g * h * M := by ring

/-- Power-cardinality upper bound for bounded additive $B_h[g]$ sets: if `1 ≤ h` and
`S ⊆ {1, ..., M} ⊂ ℤ` is an additive $B_h[g]$ set, then
`(#S) ^ h ≤ g * h * h.factorial * M`. -/
theorem card_pow_le_of_isAddSidonOfOrder_Icc {h g M : ℕ} (hh : 1 ≤ h)
    {S : Finset ℤ} (hS : ∀ x ∈ S, (1 : ℤ) ≤ x ∧ x ≤ M)
    (hSidon : Set.IsAddSidonOfOrder (S : Set ℤ) h g) :
    (#S) ^ h ≤ g * h * h.factorial * M := by
  calc (#S) ^ h
      ≤ (#S + h - 1).descFactorial h := pow_le_descFactorial_add_sub_one #S h
    _ = h.factorial * Nat.choose (#S + h - 1) h :=
        Nat.descFactorial_eq_factorial_mul_choose (#S + h - 1) h
    _ ≤ h.factorial * (g * h * M) :=
        Nat.mul_le_mul_left h.factorial
          (choose_add_sub_one_le_of_isAddSidonOfOrder_Icc hh hS hSidon)
    _ = g * h * h.factorial * M := by ring

/-- Real root upper bound for bounded additive $B_h[g]$ sets: if `1 ≤ h` and
`S ⊆ {1, ..., M} ⊂ ℤ` is an additive $B_h[g]$ set, then
`(#S : ℝ) ≤ ((g * h * h.factorial * M : ℕ) : ℝ) ^ (1 / (h : ℝ))`. -/
theorem card_le_rpow_of_isAddSidonOfOrder_Icc {h g M : ℕ} (hh : 1 ≤ h)
    {S : Finset ℤ} (hS : ∀ x ∈ S, (1 : ℤ) ≤ x ∧ x ≤ M)
    (hSidon : Set.IsAddSidonOfOrder (S : Set ℤ) h g) :
    (#S : ℝ) ≤ ((g * h * h.factorial * M : ℕ) : ℝ) ^ (1 / (h : ℝ)) := by
  have hpow : (#S : ℝ) ^ (h : ℝ) ≤ ((g * h * h.factorial * M : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast card_pow_le_of_isAddSidonOfOrder_Icc hh hS hSidon
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hrpow := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
  rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hh_pos.ne', Real.rpow_one] at hrpow

end Finset

namespace ZMod

/-- The modular Bose–Chowla $B_r$ set in `ZMod (p ^ r - 1)` of cardinality `p`, constructed as
the image of `ZMod p` under `ZMod.boseChowlaMap p r hr`. -/
noncomputable def boseChowlaSet (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    Finset (ZMod (p ^ r - 1)) :=
  Finset.univ.image (boseChowlaMap p r hr)

/-- Definitional equality unfolding `ZMod.boseChowlaSet`. -/
theorem boseChowlaSet_def (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    boseChowlaSet p r hr = Finset.univ.image (boseChowlaMap p r hr) :=
  rfl

/-- Membership characterization for `ZMod.boseChowlaSet`. -/
@[simp, grind =]
theorem mem_boseChowlaSet_iff (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r)
    {y : ZMod (p ^ r - 1)} :
    y ∈ boseChowlaSet p r hr ↔ ∃ a : ZMod p, boseChowlaMap p r hr a = y := by
  simp [boseChowlaSet_def]

private lemma minpoly_natDegree_boseChowlaGen (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    (minpoly (ZMod p) (boseChowlaGen p r : GaloisField p r)).natDegree = r := by
  let K := GaloisField p r
  let θ : K := (boseChowlaGen p r : K)
  let E : IntermediateField (ZMod p) K := IntermediateField.adjoin (ZMod p) {θ}
  have hE_top : E = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · exact E.zero_mem
    · obtain ⟨d, _, hd⟩ := exists_nat_pow_boseChowlaGen_eq p r hr (Units.mk0 x hx)
      have hθ : θ ∈ E := IntermediateField.mem_adjoin_simple_self (ZMod p) θ
      have hpow : θ ^ d ∈ E := pow_mem hθ d
      simpa [θ, hd] using hpow
  have hfin : Module.finrank (ZMod p) E = (minpoly (ZMod p) θ).natDegree :=
    IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod p) θ)
  rw [← hfin, hE_top, IntermediateField.finrank_top']
  exact GaloisField.finrank p (by omega)

private lemma multiset_eq_of_sum_boseChowlaMap_eq (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r)
    {f g : Fin r → ZMod p}
    (hsum : ∑ i : Fin r, boseChowlaMap p r hr (f i) = ∑ i : Fin r, boseChowlaMap p r hr (g i)) :
    Finset.univ.val.map f = Finset.univ.val.map g := by
  let K := GaloisField p r
  let θ : K := (boseChowlaGen p r : K)
  have hM_eq : (∑ i : Fin r, boseChowlaExp p r hr (f i)) % (p ^ r - 1) =
      (∑ i : Fin r, boseChowlaExp p r hr (g i)) % (p ^ r - 1) := by
    have hcast : ((∑ i : Fin r, boseChowlaExp p r hr (f i) : ℕ) : ZMod (p ^ r - 1)) =
        ((∑ i : Fin r, boseChowlaExp p r hr (g i) : ℕ) : ZMod (p ^ r - 1)) := by
      simpa [boseChowlaMap] using hsum
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hpow_mod : ∀ n : ℕ, θ ^ n = θ ^ (n % (p ^ r - 1)) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n (p ^ r - 1)]
    rw [pow_add, pow_mul, boseChowlaGen_pow_card_sub_one p r hr, one_pow, one_mul]
  have hprod_eq : ∏ i : Fin r, (θ + algebraMap (ZMod p) K (f i)) =
      ∏ i : Fin r, (θ + algebraMap (ZMod p) K (g i)) := by
    calc ∏ i : Fin r, (θ + algebraMap (ZMod p) K (f i))
        = ∏ i : Fin r, θ ^ boseChowlaExp p r hr (f i) :=
          Finset.prod_congr rfl fun i _ ↦ (pow_boseChowlaExp_eq p r hr (f i)).symm
      _ = θ ^ ∑ i : Fin r, boseChowlaExp p r hr (f i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = θ ^ ((∑ i : Fin r, boseChowlaExp p r hr (f i)) % (p ^ r - 1)) := hpow_mod _
      _ = θ ^ ((∑ i : Fin r, boseChowlaExp p r hr (g i)) % (p ^ r - 1)) := by rw [hM_eq]
      _ = θ ^ ∑ i : Fin r, boseChowlaExp p r hr (g i) := (hpow_mod _).symm
      _ = ∏ i : Fin r, θ ^ boseChowlaExp p r hr (g i) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ = ∏ i : Fin r, (θ + algebraMap (ZMod p) K (g i)) :=
          Finset.prod_congr rfl fun i _ ↦ pow_boseChowlaExp_eq p r hr (g i)
  let Pf : Polynomial (ZMod p) := ∏ i : Fin r, (Polynomial.X - Polynomial.C (-f i))
  let Pg : Polynomial (ZMod p) := ∏ i : Fin r, (Polynomial.X - Polynomial.C (-g i))
  have hPf_monic : Pf.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (-f i)
  have hPg_monic : Pg.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (-g i)
  have hPf_deg : Pf.natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (-f i)]
    simp
  have hPg_deg : Pg.natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (-g i)]
    simp
  have haeval : Polynomial.aeval θ (Pf - Pg) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa [Pf, Pg, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_neg,
      sub_neg_eq_add] using hprod_eq
  have hpoly_eq : Pf = Pg := by
    by_contra hne
    have hsub_ne : Pf - Pg ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_eq : Pf.degree = Pg.degree := by
      rw [Polynomial.degree_eq_natDegree hPf_monic.ne_zero,
        Polynomial.degree_eq_natDegree hPg_monic.ne_zero, hPf_deg, hPg_deg]
    have hlc_eq : Pf.leadingCoeff = Pg.leadingCoeff := by
      rw [hPf_monic.leadingCoeff, hPg_monic.leadingCoeff]
    have hdeg_lt : (Pf - Pg).degree < (r : WithBot ℕ) := by
      calc (Pf - Pg).degree < Pf.degree :=
          Polynomial.degree_sub_lt_left hdeg_eq hPf_monic.ne_zero hlc_eq
        _ = (r : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hPf_monic.ne_zero, hPf_deg]
    have hlt : (Pf - Pg).natDegree < r :=
      (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr hdeg_lt
    have hmin : (minpoly (ZMod p) θ).natDegree ≤ (Pf - Pg).natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod p) θ haeval) hsub_ne
    rw [minpoly_natDegree_boseChowlaGen p r hr] at hmin
    omega
  have hroots : Pf.roots = Pg.roots := congrArg Polynomial.roots hpoly_eq
  have hPf_roots : Pf.roots = Finset.univ.val.map fun i : Fin r ↦ -f i := by
    have hprod_ms : Pf =
        ((Finset.univ.val.map fun i : Fin r ↦ -f i).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      exact Finset.prod_eq_multiset_prod Finset.univ fun i : Fin r ↦
        Polynomial.X - Polynomial.C (-f i)
    rw [hprod_ms, Polynomial.roots_multiset_prod_X_sub_C]
  have hPg_roots : Pg.roots = Finset.univ.val.map fun i : Fin r ↦ -g i := by
    have hprod_ms : Pg =
        ((Finset.univ.val.map fun i : Fin r ↦ -g i).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      exact Finset.prod_eq_multiset_prod Finset.univ fun i : Fin r ↦
        Polynomial.X - Polynomial.C (-g i)
    rw [hprod_ms, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hPf_roots, hPg_roots] at hroots
  have hneg := congrArg (Multiset.map Neg.neg) hroots
  simpa [Multiset.map_map, Function.comp_def] using hneg

private lemma boseChowlaMap_injective (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    Function.Injective (boseChowlaMap p r hr) := by
  intro a b hab
  let i₀ : Fin r := ⟨0, by omega⟩
  let f : Fin r → ZMod p := fun i ↦ if i = i₀ then a else 0
  let g : Fin r → ZMod p := fun i ↦ if i = i₀ then b else 0
  have hsum : ∑ i : Fin r, boseChowlaMap p r hr (f i) =
      ∑ i : Fin r, boseChowlaMap p r hr (g i) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ boseChowlaMap p r hr (f i))
        (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ boseChowlaMap p r hr (g i))
        (Finset.mem_univ i₀)]
    have hf0 : boseChowlaMap p r hr (f i₀) = boseChowlaMap p r hr a := by simp [f]
    have hg0 : boseChowlaMap p r hr (g i₀) = boseChowlaMap p r hr b := by simp [g]
    rw [hf0, hg0, hab]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [f, g, hne]
  have hms := multiset_eq_of_sum_boseChowlaMap_eq p r hr hsum
  by_contra hne
  rcases ne_or_eq a 0 with ha0 | rfl
  · have ha_mem : a ∈ Finset.univ.val.map f :=
      Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, by simp [f]⟩
    rw [hms] at ha_mem
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp ha_mem
    dsimp only [g] at hi
    split_ifs at hi
    · exact hne hi.symm
    · exact ha0 hi.symm
  · have hb_ne : b ≠ 0 := Ne.symm hne
    have hb_mem : b ∈ Finset.univ.val.map g :=
      Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, by simp [g]⟩
    rw [← hms] at hb_mem
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hb_mem
    dsimp only [f] at hi
    split_ifs at hi
    · exact hb_ne hi.symm
    · exact hb_ne hi.symm

/-- Injectivity equivalence for `ZMod.boseChowlaMap`. -/
@[simp, grind =]
theorem boseChowlaMap_inj (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) {a b : ZMod p} :
    boseChowlaMap p r hr a = boseChowlaMap p r hr b ↔ a = b :=
  (boseChowlaMap_injective p r hr).eq_iff

/-- The modular Bose–Chowla set `ZMod.boseChowlaSet p r hr` has cardinality `p`. -/
@[simp]
theorem card_boseChowlaSet (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    (boseChowlaSet p r hr).card = p := by
  rw [boseChowlaSet_def, Finset.card_image_of_injective _ (boseChowlaMap_injective p r hr),
    Finset.card_univ, ZMod.card]

/-- The modular Bose–Chowla set `ZMod.boseChowlaSet p r hr` is an additive $B_r$ set in
`ZMod (p ^ r - 1)`. -/
theorem isAddSidonOfOrder_boseChowlaSet (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    Set.IsAddSidonOfOrder (boseChowlaSet p r hr : Set (ZMod (p ^ r - 1))) r 1 := by
  classical
  intro s F hF
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  have hrep : ∀ m ∈ F, ∃ f : Fin r → ZMod p,
      (m : Multiset (ZMod (p ^ r - 1))) = (Finset.univ.val.map f).map (boseChowlaMap p r hr) := by
    intro m hm
    let l : List (ZMod (p ^ r - 1)) := Quotient.out (m : Multiset (ZMod (p ^ r - 1)))
    have hl_coe : (l : Multiset (ZMod (p ^ r - 1))) = (m : Multiset (ZMod (p ^ r - 1))) :=
      Quotient.out_eq _
    have hl_len : l.length = r := by simpa using congrArg Multiset.card hl_coe
    let u : Fin r → ZMod (p ^ r - 1) := fun i ↦ l[i.cast hl_len.symm]
    have hu_mem : ∀ i : Fin r, ∃ a : ZMod p, boseChowlaMap p r hr a = u i := by
      intro i
      have hui_list : u i ∈ l := List.getElem_mem _
      have hui_ms : u i ∈ (m : Multiset (ZMod (p ^ r - 1))) :=
        hl_coe ▸ Multiset.mem_coe.mpr hui_list
      exact (mem_boseChowlaSet_iff p r hr).mp (Finset.mem_coe.mp ((hF m hm).1 (u i) hui_ms))
    choose f hf using hu_mem
    refine ⟨f, ?_⟩
    have hlist : List.ofFn u = l := by
      refine List.ext_get (by simp [hl_len]) fun i hi₁ hi₂ ↦ ?_
      simp [u]
    have hms_u : (m : Multiset (ZMod (p ^ r - 1))) = Finset.univ.val.map u := by
      rw [← hl_coe, ← hlist, List.ofFn_eq_map, ← Multiset.map_coe]
      rfl
    rw [hms_u, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ (hf i).symm
  obtain ⟨f, hf⟩ := hrep m₁ hm₁
  obtain ⟨g, hg⟩ := hrep m₂ hm₂
  have hsum_f : ∑ i : Fin r, boseChowlaMap p r hr (f i) = s := by
    have hs1 := (hF m₁ hm₁).2
    rw [hf, Multiset.map_map] at hs1
    simpa [Finset.sum_eq_multiset_sum] using hs1
  have hsum_g : ∑ i : Fin r, boseChowlaMap p r hr (g i) = s := by
    have hs2 := (hF m₂ hm₂).2
    rw [hg, Multiset.map_map] at hs2
    simpa [Finset.sum_eq_multiset_sum] using hs2
  have hms_fg := multiset_eq_of_sum_boseChowlaMap_eq p r hr (hsum_f.trans hsum_g.symm)
  exact Subtype.ext
    (hf.trans ((congrArg (Multiset.map (boseChowlaMap p r hr)) hms_fg).trans hg.symm))

/-- Non-vacuity witness: for `p = 3` and `r = 2`, `ZMod.boseChowlaSet 3 2` is a `3`-element
additive $B_2[1]$ set in `ZMod (3 ^ 2 - 1)`. -/
theorem boseChowlaSet_three_two_witness :
    #(boseChowlaSet 3 2 (by decide)) = 3 ∧
      Set.IsAddSidonOfOrder (boseChowlaSet 3 2 (by decide) : Set (ZMod (3 ^ 2 - 1))) 2 1 :=
  ⟨card_boseChowlaSet 3 2 (by decide), isAddSidonOfOrder_boseChowlaSet 3 2 (by decide)⟩

end ZMod

namespace Int

/-- The lifted integer Bose–Chowla $B_r$ set in `{1, ..., p ^ r - 1} ⊂ ℤ` of cardinality `p`,
obtained by sending `x ∈ ZMod.boseChowlaSet p r hr` to `(x.val : ℤ) + 1`. -/
noncomputable def boseChowlaSet (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) : Finset ℤ :=
  (ZMod.boseChowlaSet p r hr).image fun x ↦ (x.val : ℤ) + 1

/-- Definitional equality unfolding `Int.boseChowlaSet`. -/
theorem boseChowlaSet_def (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    boseChowlaSet p r hr = (ZMod.boseChowlaSet p r hr).image fun x ↦ (x.val : ℤ) + 1 :=
  rfl

/-- Membership characterization for `Int.boseChowlaSet`. -/
@[simp, grind =]
theorem mem_boseChowlaSet_iff (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) {z : ℤ} :
    z ∈ boseChowlaSet p r hr ↔ ∃ x ∈ ZMod.boseChowlaSet p r hr, (x.val : ℤ) + 1 = z := by
  simp [boseChowlaSet_def]

/-- The integer Bose–Chowla set `Int.boseChowlaSet p r hr` has cardinality `p`. -/
@[simp]
theorem card_boseChowlaSet (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    #(boseChowlaSet p r hr) = p := by
  have : NeZero (p ^ r - 1) := ⟨(ZMod.boseChowla_mod_pos p r hr).ne'⟩
  rw [boseChowlaSet_def,
    Finset.card_image_of_injective _ (fun x y hxy ↦ ZMod.val_injective _ (by omega)),
    ZMod.card_boseChowlaSet]

/-- Every element of `Int.boseChowlaSet p r hr` lies in `{1, ..., p ^ r - 1} ⊂ ℤ`. -/
theorem mem_boseChowlaSet_Icc (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    ∀ x ∈ boseChowlaSet p r hr, (1 : ℤ) ≤ x ∧ x ≤ (p ^ r - 1 : ℕ) := by
  intro x hx
  have : NeZero (p ^ r - 1) := ⟨(ZMod.boseChowla_mod_pos p r hr).ne'⟩
  obtain ⟨y, _, rfl⟩ := (mem_boseChowlaSet_iff p r hr).mp hx
  have hy_lt : y.val < p ^ r - 1 := ZMod.val_lt y
  omega

/-- The integer Bose–Chowla set `Int.boseChowlaSet p r hr` is an additive $B_r$ set in `ℤ`. -/
theorem isAddSidonOfOrder_boseChowlaSet (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    Set.IsAddSidonOfOrder (boseChowlaSet p r hr : Set ℤ) r 1 := by
  classical
  have : NeZero (p ^ r - 1) := ⟨(ZMod.boseChowla_mod_pos p r hr).ne'⟩
  let ψ : ℤ → ZMod (p ^ r - 1) := fun x ↦ (x : ZMod (p ^ r - 1)) - 1
  have hψ_mem : ∀ x ∈ boseChowlaSet p r hr,
      ψ x ∈ ZMod.boseChowlaSet p r hr ∧ ((ψ x).val : ℤ) + 1 = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_boseChowlaSet_iff p r hr).mp hx
    have hψ_eq : ψ ((y.val : ℤ) + 1) = y := by
      dsimp only [ψ]
      push_cast
      rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
    rw [hψ_eq]
    exact ⟨hy, rfl⟩
  intro s F hF
  let F' : Finset (Sym (ZMod (p ^ r - 1)) r) := F.image (Sym.map ψ)
  have hF_inj : Set.InjOn (Sym.map ψ) (F : Set (Sym ℤ r)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hrec : ∀ m ∈ F, m.map (fun x ↦ ((ψ x).val : ℤ) + 1) = m := by
      intro m hm
      conv_rhs => rw [← Sym.map_id m]
      refine Sym.map_congr fun x hx ↦ ?_
      exact (hψ_mem x (Finset.mem_coe.mp ((hF m hm).1 x hx))).2
    have hcomp : Sym.map (fun y : ZMod (p ^ r - 1) ↦ (y.val : ℤ) + 1) (Sym.map ψ m₁) =
        Sym.map (fun y : ZMod (p ^ r - 1) ↦ (y.val : ℤ) + 1) (Sym.map ψ m₂) :=
      congrArg (Sym.map fun y : ZMod (p ^ r - 1) ↦ (y.val : ℤ) + 1) heq
    rw [Sym.map_map, Sym.map_map] at hcomp
    exact (hrec m₁ hm₁).symm.trans (hcomp.trans (hrec m₂ hm₂))
  have hF_card : #F = #F' := (Finset.card_image_of_injOn hF_inj).symm
  rw [hF_card]
  refine ZMod.isAddSidonOfOrder_boseChowlaSet p r hr ((s : ZMod (p ^ r - 1)) - r) F' fun m' hm' ↦ ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sym.mem_map.mp hy
    exact Finset.mem_coe.mpr (hψ_mem x (Finset.mem_coe.mp ((hF m hm).1 x hx))).1
  · have hsum_s : (m : Multiset ℤ).sum = s := (hF m hm).2
    rw [Sym.coe_map]
    have hcast_sum : ((m : Multiset ℤ).map ψ).sum =
        (((m : Multiset ℤ).sum : ℤ) : ZMod (p ^ r - 1)) - r := by
      have hsub : ∀ t : Multiset ℤ,
          (t.map (fun x : ℤ ↦ (x : ZMod (p ^ r - 1)) - 1)).sum =
            ((t.sum : ℤ) : ZMod (p ^ r - 1)) - (t.card : ZMod (p ^ r - 1)) := by
        intro t
        induction t using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, Multiset.card_cons,
            Nat.cast_add, Nat.cast_one, ih]
          ring
      have hcard_m : (m : Multiset ℤ).card = r := m.2
      have h := hsub (m : Multiset ℤ)
      rw [hcard_m] at h
      exact h
    rw [hcast_sum, hsum_s]

end Int

end

public section

open Finset

namespace Int

/-- Sequence `(F^{(h)}_i)_{i ≥ 0}` of thick $B_{h-1}$ sets in `ℤ_{>0}`: equals
`Finset.Icc (1 : ℤ) (i + 1)` when `h ≤ 2`, and `Int.boseChowlaSet (Nat.nth Nat.Prime i) (h - 1)`
when `3 ≤ h`. -/
noncomputable def boseChowlaSeq (h : ℕ) (i : ℕ) : Finset ℤ :=
  if h3 : 3 ≤ h then
    have : Fact (Nat.nth Nat.Prime i).Prime := ⟨Nat.prime_nth_prime i⟩
    boseChowlaSet (Nat.nth Nat.Prime i) (h - 1) (by omega)
  else
    Finset.Icc (1 : ℤ) ((i + 1 : ℕ) : ℤ)

end Int

end

@[expose] public section

open Finset

namespace Int

/-- Explicit interval formula for `Int.boseChowlaSeq h i` when `h ≤ 2`. -/
@[simp]
theorem boseChowlaSeq_of_le {h : ℕ} (hh : h ≤ 2) (i : ℕ) :
    boseChowlaSeq h i = Finset.Icc (1 : ℤ) ((i + 1 : ℕ) : ℤ) := by
  simp [boseChowlaSeq, show ¬ (3 ≤ h) by omega]

private lemma boseChowlaSeq_of_ge {h : ℕ} (h3 : 3 ≤ h) (i : ℕ) :
    let _ : Fact (Nat.nth Nat.Prime i).Prime := ⟨Nat.prime_nth_prime i⟩
    boseChowlaSeq h i = boseChowlaSet (Nat.nth Nat.Prime i) (h - 1) (by omega) := by
  simp [boseChowlaSeq, h3]

/-- Every term `Int.boseChowlaSeq h i` (`2 ≤ h`) is an additive $B_{h-1}$ set in `ℤ`. -/
theorem isAddSidonOfOrder_boseChowlaSeq {h : ℕ} (hh : 2 ≤ h) (i : ℕ) :
    Set.IsAddSidonOfOrder (boseChowlaSeq h i : Set ℤ) (h - 1) 1 := by
  by_cases h3 : 3 ≤ h
  · have : Fact (Nat.nth Nat.Prime i).Prime := ⟨Nat.prime_nth_prime i⟩
    rw [boseChowlaSeq_of_ge h3 i]
    exact isAddSidonOfOrder_boseChowlaSet (Nat.nth Nat.Prime i) (h - 1) (by omega)
  · have hh2 : h = 2 := by omega
    subst hh2
    simpa using Set.isAddSidonOfOrder_one (by decide : 1 ≤ 1)

/-- For `2 ≤ h`, every term `Int.boseChowlaSeq h i` is contained in `{1, ..., M}` for some
`M ≤ #(Int.boseChowlaSeq h i) ^ (h - 1)`. -/
theorem mem_boseChowlaSeq_Icc {h : ℕ} (hh : 2 ≤ h) (i : ℕ) :
    ∃ M : ℕ, M ≤ #(boseChowlaSeq h i) ^ (h - 1) ∧
      ∀ x ∈ boseChowlaSeq h i, (1 : ℤ) ≤ x ∧ x ≤ M := by
  by_cases h3 : 3 ≤ h
  · have : Fact (Nat.nth Nat.Prime i).Prime := ⟨Nat.prime_nth_prime i⟩
    rw [boseChowlaSeq_of_ge h3 i, card_boseChowlaSet]
    exact ⟨Nat.nth Nat.Prime i ^ (h - 1) - 1, Nat.sub_le _ _,
      mem_boseChowlaSet_Icc (Nat.nth Nat.Prime i) (h - 1) (by omega)⟩
  · have hh2 : h = 2 := by omega
    subst hh2
    rw [boseChowlaSeq_of_le (by decide) i]
    have hcard : #(Finset.Icc (1 : ℤ) ((i + 1 : ℕ) : ℤ)) = i + 1 := by
      have hsub : ((i + 1 : ℕ) : ℤ) + 1 - 1 = ((i + 1 : ℕ) : ℤ) := by omega
      rw [Int.card_Icc, hsub, Int.toNat_natCast]
    refine ⟨i + 1, by rw [hcard]; simp, fun x hx ↦ ?_⟩
    exact Finset.mem_Icc.mp hx

private lemma card_boseChowlaSeq_pos {h : ℕ} (hh : 2 ≤ h) (i : ℕ) :
    0 < #(boseChowlaSeq h i) := by
  by_cases h3 : 3 ≤ h
  · have : Fact (Nat.nth Nat.Prime i).Prime := ⟨Nat.prime_nth_prime i⟩
    rw [boseChowlaSeq_of_ge h3 i, card_boseChowlaSet]
    exact (Nat.prime_nth_prime i).pos
  · have hh2 : h = 2 := by omega
    subst hh2
    rw [boseChowlaSeq_of_le (by decide) i, Int.card_Icc]
    omega

/-- For `2 ≤ h`, the cardinality `#(Int.boseChowlaSeq h i)` diverges to `+∞` as `i → ∞`. -/
theorem tendsto_card_boseChowlaSeq {h : ℕ} (hh : 2 ≤ h) :
    Filter.Tendsto (fun i ↦ #(boseChowlaSeq h i)) Filter.atTop Filter.atTop := by
  by_cases h3 : 3 ≤ h
  · have hcard : (fun i ↦ #(boseChowlaSeq h i)) = Nat.nth Nat.Prime := by
      ext i
      have : Fact (Nat.nth Nat.Prime i).Prime := ⟨Nat.prime_nth_prime i⟩
      rw [boseChowlaSeq_of_ge h3 i, card_boseChowlaSet]
    rw [hcard]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  · have hh2 : h = 2 := by omega
    subst hh2
    have hcard : (fun i ↦ #(boseChowlaSeq 2 i)) = fun i ↦ i + 1 := by
      ext i
      rw [boseChowlaSeq_of_le (by decide) i, Int.card_Icc]
      omega
    rw [hcard]
    exact Filter.tendsto_add_atTop_nat 1

/-- Vanishing $B_h[g]$-density along `Int.boseChowlaSeq h`: for any `2 ≤ h`, `1 ≤ g`, and any
sequence of $B_h[g]$ subsets `S_i ⊆ Int.boseChowlaSeq h i` of cardinalities `b_i`,
`b_i / #(Int.boseChowlaSeq h i) → 0` as `i → ∞`. -/
theorem tendsto_subcard_div_card_boseChowlaSeq {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    (b : ℕ → ℕ)
    (hb : ∀ i, ∃ S ⊆ boseChowlaSeq h i, Set.IsAddSidonOfOrder (S : Set ℤ) h g ∧ #S = b i) :
    Filter.Tendsto (fun i ↦ (b i : ℝ) / #(boseChowlaSeq h i)) Filter.atTop (nhds 0) := by
  let N : ℕ → ℕ := fun i ↦ #(boseChowlaSeq h i)
  let C : ℝ := ((g * h * h.factorial : ℕ) : ℝ) ^ (1 / (h : ℝ))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hC_pos : 0 < C := by
    have hprod_pos : 0 < g * h * h.factorial :=
      Nat.mul_pos (Nat.mul_pos hg (by omega)) (Nat.factorial_pos h)
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hprod_pos) _
  have hnonneg : ∀ i, (0 : ℝ) ≤ (b i : ℝ) / (N i : ℝ) := fun i ↦ by positivity
  have hupper : ∀ i, (b i : ℝ) / (N i : ℝ) ≤ C * ((N i : ℝ) ^ (1 / (h : ℝ)))⁻¹ := by
    intro i
    obtain ⟨S, hS_sub, hS_sidon, hS_card⟩ := hb i
    obtain ⟨M, hM_le, hIcc⟩ := mem_boseChowlaSeq_Icc hh i
    have hbound := Finset.card_le_rpow_of_isAddSidonOfOrder_Icc (by omega : 1 ≤ h)
      (fun x hx ↦ hIcc x (hS_sub hx)) hS_sidon
    rw [hS_card] at hbound
    have hN_pos : (0 : ℝ) < (N i : ℝ) := Nat.cast_pos.mpr (card_boseChowlaSeq_pos hh i)
    have hM_rpow : ((g * h * h.factorial * M : ℕ) : ℝ) ^ (1 / (h : ℝ)) ≤
        C * (N i : ℝ) ^ (((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ))) := by
      have hmul_le : g * h * h.factorial * M ≤ g * h * h.factorial * (N i) ^ (h - 1) :=
        Nat.mul_le_mul_left _ hM_le
      have hmul_real : ((g * h * h.factorial * M : ℕ) : ℝ) ≤
          ((g * h * h.factorial : ℕ) : ℝ) * (N i : ℝ) ^ ((h - 1 : ℕ) : ℝ) := by
        have h1 : ((g * h * h.factorial * M : ℕ) : ℝ) ≤
            ((g * h * h.factorial * (N i) ^ (h - 1) : ℕ) : ℝ) := by exact_mod_cast hmul_le
        simpa [Real.rpow_natCast] using h1
      have hr1 := Real.rpow_le_rpow (by positivity) hmul_real
        (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg _)] at hr1
      exact hr1
    have hdiv : (b i : ℝ) / (N i : ℝ) ≤
        C * ((N i : ℝ) ^ (((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ))) / (N i : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hbound.trans hM_rpow) hN_pos.le
    have hexp : (N i : ℝ) ^ (((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ))) / (N i : ℝ) =
        ((N i : ℝ) ^ (1 / (h : ℝ)))⁻¹ := by
      have h_sub1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      have h_arith : ((h : ℝ) - 1) * (1 / (h : ℝ)) - 1 = -(1 / (h : ℝ)) := by
        field_simp [hh_pos.ne']
        ring
      conv_lhs =>
        arg 2
        rw [← Real.rpow_one (N i : ℝ)]
      rw [← Real.rpow_sub hN_pos, h_sub1, h_arith, Real.rpow_neg hN_pos.le]
    exact hdiv.trans_eq (by rw [hexp])
  have hlim_N : Filter.Tendsto (fun i ↦ (N i : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_card_boseChowlaSeq hh)
  have hlim_rpow : Filter.Tendsto (fun i ↦ (N i : ℝ) ^ (1 / (h : ℝ))) Filter.atTop Filter.atTop :=
    (_root_.tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (h : ℝ))).comp hlim_N
  have hlim_inv : Filter.Tendsto (fun i ↦ ((N i : ℝ) ^ (1 / (h : ℝ)))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlim_rpow
  have hlim_top : Filter.Tendsto (fun i ↦ C * ((N i : ℝ) ^ (1 / (h : ℝ)))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using hlim_inv.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_top hnonneg hupper

/-- For every `2 ≤ h` and `1 ≤ g`, there exists `i` such that `Int.boseChowlaSeq h i` is not an
additive $B_h[g]$ set in `ℤ`. -/
theorem exists_not_isAddSidonOfOrder_boseChowlaSeq {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) :
    ∃ i, ¬ Set.IsAddSidonOfOrder (boseChowlaSeq h i : Set ℤ) h g := by
  by_contra! hall
  have hlim := tendsto_subcard_div_card_boseChowlaSeq hh hg (fun i ↦ #(boseChowlaSeq h i))
    fun i ↦ ⟨boseChowlaSeq h i, Finset.Subset.rfl, hall i, rfl⟩
  have hone : (fun i ↦ (#(boseChowlaSeq h i) : ℝ) / #(boseChowlaSeq h i)) = fun _ ↦ 1 := by
    ext i
    have hpos : (0 : ℝ) < (#(boseChowlaSeq h i) : ℝ) :=
      Nat.cast_pos.mpr (card_boseChowlaSeq_pos hh i)
    exact div_self hpos.ne'
  rw [hone] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)

/-- Separation witness: the $B_2[1]$ Bose–Chowla sequence `Int.boseChowlaSeq 3` contains a term
that fails to be an additive $B_3[1]$ set in `ℤ`. -/
theorem exists_boseChowlaSeq_not_isAddSidonOfOrder_witness :
    ∃ i, ¬ Set.IsAddSidonOfOrder (boseChowlaSeq 3 i : Set ℤ) 3 1 :=
  exists_not_isAddSidonOfOrder_boseChowlaSeq (by decide) (by decide)

end Int
