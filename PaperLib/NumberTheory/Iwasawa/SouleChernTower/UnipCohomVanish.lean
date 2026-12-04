/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase

import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.Homological.CupProduct.Properties

/-!
# Unipotent `Kˣ`-Invariant Cohomology Vanishing via Base-`p` Digit Sums and Bockstein Cup Products

Proves Quillen's (1972) unipotent `Kˣ`-invariant vanishing lemma unconditionally under standard
Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Base-`p` Digit-Sum Non-Divisibility and `Kˣ`-Weight Vanishing (`\label{lem:sct-ucv-digit}`)**:
   for `2 ≤ p`, `1 ≤ d`, and nonnegative integers `c_0, …, c_{d-1}` with
   `1 ≤ ∑ c_r < d (p - 1)`, `p ^ d - 1` does not divide `∑ c_r p ^ r`. Consequently, over a finite
   field `K` of order `p ^ d`, every `Kˣ`-invariant `𝔽_p`-multilinear form on `(Fin n → K)` of
   arity `1 ≤ m < d (p - 1)` vanishes identically, and averaging over `Kˣ` annihilates every
   `𝔽_p`-multilinear form on duals of `Fin n → K` in this range.
2. **Carry-Cocycle Bockstein, Cup Generation, and Unipotent `Kˣ`-Invariants
   (`\label{thm:sct-ucv-unip}`)**:
   the explicit carry-cocycle Bockstein `β : Hom(G, 𝔽_p) → H²(G, 𝔽_p)` and cup product generate
   `H^j(Multiplicative (Fin n → K), 𝔽_p)` via `TorusKunnethBase.torusProdKunnethEquiv` uniformly
   for `p = 2` and odd primes `p`, forcing every `Kˣ`-invariant class in degree
   `1 ≤ j < d (p - 1)` to vanish.
3. **Ground Witnesses and Sharpness (`\label{prop:sct-ucv-ground}`)**:
   concrete non-divisibility and vanishing witnesses together with the sharp boundary witness at
   `m = d (p - 1)` (`p = 3, d = 1`, where `(x, y) ↦ x * y` is nonzero and `𝔽_3ˣ`-invariant).

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Section 11, Lemma 11, doi:10.2307/1970825.
* C. A. Weibel, *The $K$-Book*, Graduate Studies in Math. **145**, AMS, 2013,
  ISBN 978-0-8218-9132-2, Chapter IV, Section 1.
-/

public noncomputable section

open CategoryTheory Function Rep Rep.FiniteCyclicGroup groupCohomology TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower
open CyclicCohomologyRing CyclicTorusKunneth TorusKunnethBase
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnipCohomVanish

/-! ### 1. Base-`p` Digit-Sum Non-Divisibility and `Kˣ`-Weight Vanishing -/

section DigitSumAndWeights

/-- **Base-`p` Digit-Sum Non-Divisibility**: for `2 ≤ p`, `1 ≤ d`, and nonnegative coefficients
`c : Fin d → ℕ` with `1 ≤ ∑ r, c r < d * (p - 1)`, `p ^ d - 1` does not divide
`∑ r : Fin d, c r * p ^ r.val` (`\label{lem:sct-ucv-digit}`). -/
theorem not_pow_sub_one_dvd_of_digitSum_lt {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (c : Fin d → ℕ) (hpos : 1 ≤ ∑ r : Fin d, c r) (hlt : ∑ r : Fin d, c r < d * (p - 1)) :
    ¬ (p ^ d - 1 ∣ ∑ r : Fin d, c r * p ^ r.val) := by
  have hpd_ge : 2 ≤ p ^ d := le_trans hp (Nat.le_self_pow (by omega) p)
  suffices hstrong : ∀ S : ℕ, ∀ c : Fin d → ℕ, ∑ r : Fin d, c r = S →
      1 ≤ S → S < d * (p - 1) → ¬ (p ^ d - 1 ∣ ∑ r : Fin d, c r * p ^ r.val) from
    hstrong (∑ r, c r) c rfl hpos hlt
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro c hsum hpos' hlt' hdiv
    by_cases hbig : ∃ r : Fin d, p ≤ c r
    · obtain ⟨r₀, hr₀⟩ := hbig
      let r₁ : Fin d := ⟨(r₀.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      let c' : Fin d → ℕ := fun r ↦
        (if r = r₀ then c r - p else c r) + (if r = r₁ then 1 else 0)
      have hSge : p ≤ S := le_trans hr₀ (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ r₀))
      have hsum' : ∑ r : Fin d, c' r = S - (p - 1) := by
        have h1 : ∑ r : Fin d, (if r = r₀ then c r - p else c r) = S - p := by
          have hadd : (∑ r : Fin d, (if r = r₀ then c r - p else c r)) + p =
              ∑ r : Fin d, c r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
              ← Finset.add_sum_erase _ c (Finset.mem_univ r₀)]
            simp only [↓reduceIte]
            have heq : ∑ x ∈ Finset.univ.erase r₀, (if x = r₀ then c x - p else c x) =
                ∑ x ∈ Finset.univ.erase r₀, c x :=
              Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
            rw [heq]; omega
          omega
        have h2 : ∑ r : Fin d, (if r = r₁ then (1 : ℕ) else 0) = 1 := by simp
        simp only [c', Finset.sum_add_distrib, h1, h2]
        omega
      have hmod : (∑ r : Fin d, c' r * p ^ r.val) ≡
          (∑ r : Fin d, c r * p ^ r.val) [MOD p ^ d - 1] := by
        have hsplit : ∑ r : Fin d, c' r * p ^ r.val =
            (∑ r : Fin d, (if r = r₀ then c r - p else c r) * p ^ r.val) + p ^ r₁.val := by
          simp only [c', add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hsplit2 : ∑ r : Fin d, c r * p ^ r.val =
            (∑ r : Fin d, (if r = r₀ then c r - p else c r) * p ^ r.val) + p * p ^ r₀.val := by
          rw [← Finset.add_sum_erase _ (fun r ↦ c r * p ^ r.val) (Finset.mem_univ r₀),
            ← Finset.add_sum_erase _ (fun r ↦ (if r = r₀ then c r - p else c r) * p ^ r.val)
              (Finset.mem_univ r₀)]
          simp only [↓reduceIte]
          have heq : ∑ x ∈ Finset.univ.erase r₀,
              (if x = r₀ then c x - p else c x) * p ^ x.val =
              ∑ x ∈ Finset.univ.erase r₀, c x * p ^ x.val :=
            Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
          rw [heq]
          have hsub : (c r₀ - p) * p ^ r₀.val + p * p ^ r₀.val = c r₀ * p ^ r₀.val := by
            rw [← add_mul, Nat.sub_add_cancel hr₀]
          linarith
        rw [hsplit, hsplit2]
        refine Nat.ModEq.add_left _ ?_
        by_cases hlast : r₀.val + 1 < d
        · have hr1 : r₁.val = r₀.val + 1 := Nat.mod_eq_of_lt hlast
          rw [hr1, pow_succ']
        · have hr0eq : r₀.val + 1 = d := by omega
          have hr1 : r₁.val = 0 := by simp [r₁, hr0eq]
          rw [hr1, pow_zero, ← pow_succ', hr0eq]
          have hpd3 : 3 ≤ p ^ d := by
            by_cases hp2 : p = 2
            · subst hp2
              have hd2 : 2 ≤ d := by omega
              calc 3 ≤ 2 ^ 2 := by omega
                _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd2
            · calc 3 ≤ p := by omega
                _ ≤ p ^ d := Nat.le_self_pow (by omega) p
          have h1lt : 1 < p ^ d - 1 := by omega
          rw [Nat.ModEq, Nat.mod_eq_of_lt h1lt]
          have hmod1 : p ^ d = (p ^ d - 1) + 1 := by omega
          conv_rhs => lhs; rw [hmod1]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt h1lt]
      have hdiv' : p ^ d - 1 ∣ ∑ r : Fin d, c' r * p ^ r.val :=
        Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
      exact ih (S - (p - 1)) (by omega) c' hsum' (by omega) (by omega) hdiv'
    · push Not at hbig
      have hmul_all : ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
        intro k; induction k with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, mul_add, pow_succ']
          have h2 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
            rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
          linarith
      have hgeom : ∑ r : Fin d, (p - 1) * p ^ r.val = p ^ d - 1 := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ p ^ k) d]
        have := hmul_all d; omega
      have hle_sum : ∑ r : Fin d, c r * p ^ r.val ≤ ∑ r : Fin d, (p - 1) * p ^ r.val :=
        Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hbig r))
      have hpos_val : 0 < ∑ r : Fin d, c r * p ^ r.val := by
        have hex : ∃ r : Fin d, 0 < c r := by
          by_contra h0; push Not at h0
          have : ∑ r : Fin d, c r = 0 :=
            Finset.sum_eq_zero fun r _ ↦ Nat.eq_zero_of_le_zero (h0 r)
          omega
        obtain ⟨r, hr⟩ := hex
        exact lt_of_lt_of_le (Nat.mul_pos hr (pow_pos (by omega : 0 < p) r.val))
          (Finset.single_le_sum (f := fun i : Fin d ↦ c i * p ^ i.val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
      have heq_sum : ∑ r : Fin d, c r * p ^ r.val = p ^ d - 1 :=
        le_antisymm (hgeom ▸ hle_sum) (Nat.le_of_dvd hpos_val hdiv)
      have hall : ∀ r ∈ (Finset.univ : Finset (Fin d)),
          c r * p ^ r.val = (p - 1) * p ^ r.val :=
        (Finset.sum_eq_sum_iff_of_le fun r _ ↦
          Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hbig r))).mp (heq_sum.trans hgeom.symm)
      have hce : ∀ r : Fin d, c r = p - 1 := fun r ↦
        Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < p) r.val) (hall r (Finset.mem_univ r))
      have htot : ∑ r : Fin d, c r = d * (p - 1) := by simp [hce]
      omega

private lemma linearIndependent_frobenius_powers (p d : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] (hcard : Fintype.card K = p ^ d) :
    LinearIndependent K (fun r : Fin d ↦ (fun x : K ↦ x ^ (p ^ r.val))) := by
  classical
  have hp : p.Prime := Fact.out
  let χ : Fin d → (Kˣ →* K) := fun r ↦
    { toFun := fun u ↦ (u : K) ^ (p ^ r.val)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [mul_pow] }
  have hχ_inj : Function.Injective χ := by
    have hlt_absurd : ∀ r₁ r₂ : Fin d, χ r₁ = χ r₂ → r₁.val < r₂.val → False := by
      intro r₁ r₂ hEq hlt
      obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hord : orderOf ζ = p ^ d - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
          Fintype.card_units, hcard]
      have hval : (ζ : K) ^ (p ^ r₁.val) = (ζ : K) ^ (p ^ r₂.val) := DFunLike.congr_fun hEq ζ
      have hpow_u : ζ ^ (p ^ r₁.val) = ζ ^ (p ^ r₂.val) := Units.ext (by simpa using hval)
      have hsub : ζ ^ (p ^ r₂.val - p ^ r₁.val) = 1 := by
        have hle : p ^ r₁.val ≤ p ^ r₂.val := Nat.pow_le_pow_right hp.pos hlt.le
        rw [← mul_right_cancel_iff (a := ζ ^ (p ^ r₁.val)), ← pow_add, Nat.sub_add_cancel hle,
          one_mul, hpow_u]
      have hdvd : p ^ d - 1 ∣ p ^ r₂.val - p ^ r₁.val := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one hsub
      have h1d : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
      have hlt_sub : p ^ r₂.val - p ^ r₁.val < p ^ d - 1 := by
        have h1 : 0 < p ^ r₁.val := pow_pos hp.pos _
        have h2 : p ^ r₂.val < p ^ d := Nat.pow_lt_pow_right hp.one_lt r₂.isLt
        have h3 : 0 < p ^ r₂.val := pow_pos hp.pos _
        exact lt_of_lt_of_le (Nat.sub_lt h3 h1) (Nat.le_sub_one_of_lt h2)
      have hpos_sub : 0 < p ^ r₂.val - p ^ r₁.val :=
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt hlt)
      exact not_lt_of_ge (Nat.le_of_dvd hpos_sub hdvd) hlt_sub
    intro r₁ r₂ hEq
    rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
    · exact (hlt_absurd r₁ r₂ hEq hlt).elim
    · exact Fin.ext heq
    · exact (hlt_absurd r₂ r₁ hEq.symm hgt).elim
  have hli_u : LinearIndependent K (fun r : Fin d ↦ (χ r : Kˣ → K)) :=
    (linearIndependent_monoidHom Kˣ K).comp χ hχ_inj
  rw [Fintype.linearIndependent_iff] at hli_u ⊢
  intro g hg
  refine hli_u g (funext fun u ↦ ?_)
  have h1 := congrFun hg (u : K)
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, χ, MonoidHom.coe_mk, OneHom.coe_mk]
    using h1

private lemma linearIndependent_frobenius_multilinear (p d m : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] (hcard : Fintype.card K = p ^ d) :
    LinearIndependent K (fun f : Fin m → Fin d ↦
      (fun x : Fin m → K ↦ ∏ i : Fin m, (x i) ^ (p ^ (f i).val))) := by
  induction m with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg f
    have h0 := congrFun hg Fin.elim0
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fin.prod_univ_zero, smul_eq_mul,
      mul_one] at h0
    have hu : Unique (Fin 0 → Fin d) := ⟨⟨Fin.elim0⟩, fun h ↦ funext fun i ↦ Fin.elim0 i⟩
    have hf : f = default := Subsingleton.elim _ _
    rw [Fintype.sum_unique] at h0
    exact hf ▸ h0
  | succ m ih =>
    rw [Fintype.linearIndependent_iff]
    intro g hg f
    have h1 : ∀ y : Fin m → K, ∀ x₀ : K,
        ∑ r : Fin d,
          (∑ f' : Fin m → Fin d, g (Fin.cons r f') * ∏ i : Fin m, (y i) ^ (p ^ (f' i).val)) *
          x₀ ^ (p ^ r.val) = 0 := fun y x₀ ↦ by
      have hx := congrFun hg (Fin.cons x₀ y)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hx
      rw [← hx]
      let e : (Fin d × (Fin m → Fin d)) ≃ (Fin (m + 1) → Fin d) :=
        ⟨fun q ↦ Fin.cons q.1 q.2, fun h ↦ (h 0, Fin.tail h),
          fun ⟨r, f'⟩ ↦ by ext <;> simp,
          fun h ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]⟩
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f' _ ↦ ?_
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have h2 : ∀ y : Fin m → K,
        ∑ f' : Fin m → Fin d, g (Fin.cons (f 0) f') * ∏ i : Fin m, (y i) ^ (p ^ (f' i).val) = 0 :=
      fun y ↦ by
        have hli := (Fintype.linearIndependent_iff).mp
          (linearIndependent_frobenius_powers p d K hcard)
        exact hli _ (funext fun x₀ ↦ by simpa [smul_eq_mul] using h1 y x₀) (f 0)
    have h3 := (Fintype.linearIndependent_iff).mp ih (fun f' ↦ g (Fin.cons (f 0) f'))
      (funext fun y ↦ by simpa [smul_eq_mul] using h2 y) (Fin.tail f)
    simpa [Fin.cons_self_tail] using h3

private lemma add_pow_char_pow_local {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] [CharP K p]
    (k : ℕ) (x y : K) : (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]

private lemma frobenius_multilinear_expansion (p d m : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ d)
    (G : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin m ↦ K) K) :
    ∃ a : (Fin m → Fin d) → K,
      ∀ x : Fin m → K, G x = ∑ f : Fin m → Fin d, a f * ∏ i : Fin m, (x i) ^ (p ^ (f i).val) := by
  have hp : p.Prime := Fact.out
  have hfin_K : Module.finrank (ZMod p) K = d := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [hcard, ZMod.card p] at hc
    exact (Nat.pow_right_injective hp.two_le hc).symm
  have hbase : ∀ L : K →ₗ[ZMod p] K, ∃ a : Fin d → K,
      ∀ x : K, L x = ∑ r : Fin d, a r * x ^ (p ^ r.val) := by
    let frobMap (r : Fin d) : K →ₗ[ZMod p] K :=
      { toFun := fun x ↦ x ^ (p ^ r.val)
        map_add' := fun x y ↦ add_pow_char_pow_local r.val x y
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def, mul_pow]
          congr 1
          rw [← map_pow, ZMod.pow_card_pow] }
    have hli : LinearIndependent K frobMap := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      exact (Fintype.linearIndependent_iff).mp (linearIndependent_frobenius_powers p d K hcard) c
        (funext fun x ↦ by simpa [frobMap, smul_eq_mul] using LinearMap.congr_fun hc x)
    let b := Module.finBasisOfFinrankEq (ZMod p) K hfin_K
    let eHom : (K →ₗ[ZMod p] K) ≃ₗ[K] (Fin d → K) :=
      { toFun := fun L i ↦ L (b i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun v ↦ b.constr (ZMod p) v
        left_inv := fun L ↦ b.ext fun i ↦ by simp
        right_inv := fun v ↦ funext fun i ↦ by simp }
    have hfin_hom : Module.finrank K (K →ₗ[ZMod p] K) = d := by
      rw [eHom.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have _ : Module.Finite K (K →ₗ[ZMod p] K) := Module.Finite.equiv eHom.symm
    have hd_pos : 0 < d := by
      by_contra h0; have : d = 0 := by omega
      subst this; have h1 : 1 < Fintype.card K := Fintype.one_lt_card
      rw [hcard, pow_zero] at h1; omega
    let _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hsp : Submodule.span K (Set.range frobMap) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfin_hom])
    intro L
    have hmem : L ∈ Submodule.span K (Set.range frobMap) := hsp.symm ▸ Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun r ↦ c r, fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun hc.symm x
    simpa [Finsupp.sum_fintype, frobMap, smul_eq_mul] using hx
  induction m with
  | zero =>
    refine ⟨fun _ ↦ G Fin.elim0, fun x ↦ ?_⟩
    have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hx
    have hu : Unique (Fin 0 → Fin d) := ⟨⟨Fin.elim0⟩, fun h ↦ funext fun i ↦ Fin.elim0 i⟩
    rw [Fintype.sum_unique]; simp
  | succ m ih =>
    have hcons_upd : ∀ [DecidableEq (Fin m)] (x₀ : K) (y : Fin m → K) (i : Fin m) (z : K),
        Fin.cons x₀ (Function.update y i z) =
          Function.update (β := fun _ : Fin (m + 1) ↦ K) (Fin.cons x₀ y) i.succ z := by
      intro _ x₀ y i z; funext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
      · by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
    let Gslice (x₀ : K) : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin m ↦ K) K :=
      { toFun := fun y ↦ G (Fin.cons x₀ y)
        map_update_add' := fun y i u v ↦ by
          rw [hcons_upd, G.map_update_add, ← hcons_upd, ← hcons_upd]
        map_update_smul' := fun y i c u ↦ by
          rw [hcons_upd, G.map_update_smul, ← hcons_upd] }
    have hex : ∀ x₀ : K, ∃ a : (Fin m → Fin d) → K,
        ∀ y : Fin m → K, G (Fin.cons x₀ y) =
          ∑ f' : Fin m → Fin d, a f' * ∏ i : Fin m, (y i) ^ (p ^ (f' i).val) :=
      fun x₀ ↦ ih (Gslice x₀)
    choose a ha using hex
    have ha_lin : ∀ f' : Fin m → Fin d, ∃ c : Fin d → K,
        ∀ x₀ : K, a x₀ f' = ∑ r : Fin d, c r * x₀ ^ (p ^ r.val) := fun f' ↦ by
      have hli := (Fintype.linearIndependent_iff).mp
        (linearIndependent_frobenius_multilinear p d m K hcard)
      let L : K →ₗ[ZMod p] K :=
        { toFun := fun x₀ ↦ a x₀ f'
          map_add' := fun u v ↦ by
            have hsum : ∑ f'' : Fin m → Fin d, (a (u + v) f'' - a u f'' - a v f'') •
                (fun y : Fin m → K ↦ ∏ i : Fin m, (y i) ^ (p ^ (f'' i).val)) = 0 :=
              funext fun y ↦ by
              have hGadd : G (Fin.cons (u + v) y) = G (Fin.cons u y) + G (Fin.cons v y) := by
                have h0 := G.map_update_add (Fin.cons 0 y) 0 u v
                simpa using h0
              have hu := ha u y; have hv := ha v y; have huv := ha (u + v) y
              simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
              have : ∑ f'' : Fin m → Fin d, (a (u + v) f'' - a u f'' - a v f'') *
                  ∏ i : Fin m, (y i) ^ (p ^ (f'' i).val) =
                  G (Fin.cons (u + v) y) - G (Fin.cons u y) - G (Fin.cons v y) := by
                rw [huv, hu, hv, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [this, hGadd]; ring
            have h0 := hli (fun f'' ↦ a (u + v) f'' - a u f'' - a v f'') hsum f'
            exact sub_eq_zero.mp (by linear_combination h0)
          map_smul' := fun r u ↦ by
            simp only [RingHom.id_apply]
            have hsum : ∑ f'' : Fin m → Fin d, (a (r • u) f'' - r • a u f'') •
                (fun y : Fin m → K ↦ ∏ i : Fin m, (y i) ^ (p ^ (f'' i).val)) = 0 :=
              funext fun y ↦ by
              have hGsmul : G (Fin.cons (r • u) y) = r • G (Fin.cons u y) := by
                have h0 := G.map_update_smul (Fin.cons 0 y) 0 r u
                simpa using h0
              have hu := ha u y; have hru := ha (r • u) y
              simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
              have : ∑ f'' : Fin m → Fin d, (a (r • u) f'' - r • a u f'') *
                  ∏ i : Fin m, (y i) ^ (p ^ (f'' i).val) =
                  G (Fin.cons (r • u) y) - r • G (Fin.cons u y) := by
                rw [hru, hu, Finset.smul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun _ _ ↦ by rw [sub_mul, smul_mul_assoc]
              rw [this, hGsmul, sub_self]
            have h0 := hli (fun f'' ↦ a (r • u) f'' - r • a u f'') hsum f'
            exact sub_eq_zero.mp h0 }
      exact hbase L
    choose c hc using ha_lin
    refine ⟨fun f ↦ c (Fin.tail f) (f 0), fun x ↦ ?_⟩
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    conv_lhs => rw [hx]
    rw [ha (x 0) (Fin.tail x)]
    let e : (Fin d × (Fin m → Fin d)) ≃ (Fin (m + 1) → Fin d) :=
      ⟨fun q ↦ Fin.cons q.1 q.2, fun h ↦ (h 0, Fin.tail h),
        fun ⟨r, f'⟩ ↦ by ext <;> simp,
        fun h ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]⟩
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun f' _ ↦ ?_
    rw [hc f' (x 0), Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ]
    conv_rhs => rw [hx]; simp only [Fin.cons_zero, Fin.cons_succ]
    ring

/-- **`Kˣ`-Invariant Multilinear Vanishing**: over a finite field `K` of order `p ^ d`, every
`Kˣ`-invariant `𝔽_p`-multilinear form `F : (Fin m → (Fin n → K)) → 𝔽_p` of arity
`1 ≤ m < d * (p - 1)` vanishes identically (`\label{lem:sct-ucv-digit}`). -/
theorem multilinearMap_eq_zero_of_units_inv {p d n m : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ d) (hm1 : 1 ≤ m) (hm2 : m < d * (p - 1))
    (F : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin m ↦ (Fin n → K)) (ZMod p))
    (hinv : ∀ (u : Kˣ) (v : Fin m → Fin n → K), F (fun i ↦ (u : K) • v i) = F v) :
    F = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hd : 1 ≤ d := by
    by_contra hd0
    have : d = 0 := by omega
    subst this; simp at hm2
  have hcoeff : ∀ (idx : Fin m → Fin n) (x : Fin m → K),
      algebraMap (ZMod p) K (F (fun i ↦ x i • Pi.single (idx i) (1 : K))) = 0 := by
    intro idx
    let G : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin m ↦ K) K :=
      { toFun := fun x ↦ algebraMap (ZMod p) K (F (fun i ↦ x i • Pi.single (idx i) (1 : K)))
        map_update_add' := fun x i u v ↦ by
          have h1 : (fun j ↦ Function.update x i (u + v) j • Pi.single (idx j) (1 : K)) =
              Function.update (fun j ↦ x j • Pi.single (idx j) (1 : K)) i
                (u • Pi.single (idx i) (1 : K) + v • Pi.single (idx i) (1 : K)) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [add_smul]
            · simp [hj]
          rw [h1, F.map_update_add, map_add]
          congr 1
          · congr 1; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
          · congr 1; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
        map_update_smul' := fun x i c u ↦ by
          have h1 : (fun j ↦ Function.update x i (c • u) j • Pi.single (idx j) (1 : K)) =
              Function.update (fun j ↦ x j • Pi.single (idx j) (1 : K)) i
                (c • (u • Pi.single (idx i) (1 : K))) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [smul_assoc]
            · simp [hj]
          rw [h1, F.map_update_smul, smul_eq_mul, map_mul, ← Algebra.smul_def]
          simp only [RingHom.id_apply]
          congr 1; congr 1; congr 1; funext j; by_cases hj : j = i <;> simp [hj] }
    obtain ⟨a, ha⟩ := frobenius_multilinear_expansion p d m K hcard G
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord : orderOf ζ = p ^ d - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
        Fintype.card_units, hcard]
    have hGinv : ∀ x : Fin m → K, G (fun i ↦ (ζ : K) * x i) = G x := fun x ↦ by
      change algebraMap (ZMod p) K (F (fun i ↦ ((ζ : K) * x i) • Pi.single (idx i) (1 : K))) =
        algebraMap (ZMod p) K (F (fun i ↦ x i • Pi.single (idx i) (1 : K)))
      have hsm : (fun i ↦ ((ζ : K) * x i) • Pi.single (idx i) (1 : K)) =
          (fun i ↦ (ζ : K) • (x i • Pi.single (idx i) (1 : K))) :=
        funext fun i ↦ mul_smul _ _ _
      rw [hsm, hinv ζ]
    have ha0 : ∀ f : Fin m → Fin d, a f = 0 := by
      have hli := (Fintype.linearIndependent_iff).mp
        (linearIndependent_frobenius_multilinear p d m K hcard)
      have hdiff : ∑ f : Fin m → Fin d,
          (a f * ((ζ : K) ^ (∑ i : Fin m, p ^ (f i).val) - 1)) •
            (fun x : Fin m → K ↦ ∏ i : Fin m, (x i) ^ (p ^ (f i).val)) = 0 := funext fun x ↦ by
        have h1 := (ha (fun i ↦ (ζ : K) * x i)).symm.trans ((hGinv x).trans (ha x))
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        have hmul : ∑ f : Fin m → Fin d, a f * ∏ i : Fin m, ((ζ : K) * x i) ^ (p ^ (f i).val) =
            ∑ f : Fin m → Fin d,
              (a f * (ζ : K) ^ (∑ i : Fin m, p ^ (f i).val)) *
                ∏ i : Fin m, (x i) ^ (p ^ (f i).val) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          ring
        rw [hmul] at h1
        have hsub : ∑ f : Fin m → Fin d,
            (a f * ((ζ : K) ^ (∑ i : Fin m, p ^ (f i).val) - 1)) *
              ∏ i : Fin m, (x i) ^ (p ^ (f i).val) =
            (∑ f : Fin m → Fin d, (a f * (ζ : K) ^ (∑ i : Fin m, p ^ (f i).val)) *
              ∏ i : Fin m, (x i) ^ (p ^ (f i).val)) -
            (∑ f : Fin m → Fin d, a f * ∏ i : Fin m, (x i) ^ (p ^ (f i).val)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsub, h1, sub_self]
      intro f
      have hzf := hli _ hdiff f
      have hne : (ζ : K) ^ (∑ i : Fin m, p ^ (f i).val) - 1 ≠ 0 := by
        intro h0
        have hpow1 : ζ ^ (∑ i : Fin m, p ^ (f i).val) = 1 :=
          Units.ext (by simpa using sub_eq_zero.mp h0)
        have hdvd : p ^ d - 1 ∣ ∑ i : Fin m, p ^ (f i).val := by
          rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow1
        let c : Fin d → ℕ := fun r ↦ (Finset.univ.filter fun i : Fin m ↦ f i = r).card
        have hcsum : ∑ r : Fin d, c r = m := by
          have := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin m))
            (Finset.univ : Finset (Fin d)) f
          simpa [c] using this
        have hval_eq : ∑ i : Fin m, p ^ (f i).val = ∑ r : Fin d, c r * p ^ r.val := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (Finset.univ : Finset (Fin d)))
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
            Finset.sum_const, smul_eq_mul]
        rw [hval_eq] at hdvd
        exact not_pow_sub_one_dvd_of_digitSum_lt hp.two_le hd c (hcsum ▸ hm1) (hcsum ▸ hm2) hdvd
      exact (mul_eq_zero.mp hzf).resolve_right hne
    intro x
    change G x = 0
    rw [ha x]
    exact Finset.sum_eq_zero fun f _ ↦ by rw [ha0 f, zero_mul]
  have hF_single : ∀ (idx : Fin m → Fin n) (x : Fin m → K),
      F (fun i ↦ x i • Pi.single (idx i) (1 : K)) = 0 := fun idx x ↦
    (algebraMap (ZMod p) K).injective (by rw [map_zero]; exact hcoeff idx x)
  ext v
  have hdecomp : ∀ (k : ℕ) (hk : k ≤ m) (v : Fin m → Fin n → K),
      (∀ i : Fin m, k ≤ i.val → ∃ j : Fin n, ∃ c : K, v i = c • Pi.single j (1 : K)) →
      F v = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ v hv
      choose idx c hc using fun i ↦ hv i (Nat.zero_le _)
      have hv_eq : v = fun i ↦ c i • Pi.single (idx i) (1 : K) := funext hc
      rw [hv_eq]; exact hF_single idx c
    | succ k ih =>
      intro hk v hv
      let i₀ : Fin m := ⟨k, by omega⟩
      have hvi₀ : v i₀ = ∑ j : Fin n, v i₀ j • Pi.single j (1 : K) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      have hupd : v = Function.update v i₀ (∑ j : Fin n, v i₀ j • Pi.single j (1 : K)) := by
        rw [← hvi₀, Function.update_eq_self]
      rw [hupd, F.map_update_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ih (by omega) _ fun i hi ↦ ?_
      by_cases hEq : i = i₀
      · subst hEq; exact ⟨j, v i₀ j, by simp⟩
      · have hgt : k + 1 ≤ i.val := by
          have : i.val ≠ k := fun h ↦ hEq (Fin.ext h)
          omega
        simpa [Function.update_of_ne hEq] using hv i hgt
  exact hdecomp m le_rfl v fun i hi ↦ absurd hi (not_le_of_gt i.isLt)

/-- Scalar multiplication by `c : K` as a `ZMod p`-linear endomorphism of `Fin n → K`
(`\label{lem:sct-ucv-digit}`). -/
def unitsScaleLin {p : ℕ} (K : Type*) [Field K] [Algebra (ZMod p) K] (n : ℕ) (c : K) :
    (Fin n → K) →ₗ[ZMod p] (Fin n → K) :=
  (LinearMap.lsmul K (Fin n → K) c).restrictScalars (ZMod p)

/-- Averaging over `Kˣ` annihilates every `𝔽_p`-multilinear form on duals of `Fin n → K` of
arity `1 ≤ m < d * (p - 1)` valued in any `ZMod p`-module `W` (`\label{lem:sct-ucv-digit}`). -/
theorem sum_units_multilinear_dual_eq_zero {p d n m : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K] [DecidableEq K]
    (hcard : Fintype.card K = p ^ d) (hm1 : 1 ≤ m) (hm2 : m < d * (p - 1))
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (Φ : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin m ↦ ((Fin n → K) →ₗ[ZMod p] ZMod p)) W)
    (φ : Fin m → ((Fin n → K) →ₗ[ZMod p] ZMod p)) :
    ∑ u : Kˣ, Φ (fun i ↦ φ i ∘ₗ unitsScaleLin K n (u : K)) = 0 := by
  let D := (Fin n → K) →ₗ[ZMod p] ZMod p
  let _ : Module K D :=
    { smul := fun c ψ ↦ ψ ∘ₗ unitsScaleLin K n c
      one_smul := fun ψ ↦ LinearMap.ext fun v ↦ by
        change ψ ((1 : K) • v) = ψ v; rw [one_smul]
      mul_smul := fun a b ψ ↦ LinearMap.ext fun v ↦ by
        change ψ ((a * b) • v) = ψ (b • (a • v)); rw [← mul_smul, mul_comm]
      smul_zero := fun c ↦ LinearMap.ext fun v ↦ by rfl
      smul_add := fun c ψ₁ ψ₂ ↦ LinearMap.ext fun v ↦ by rfl
      add_smul := fun a b ψ ↦ LinearMap.ext fun v ↦ by
        change ψ ((a + b) • v) = ψ (a • v) + ψ (b • v); rw [add_smul, map_add]
      zero_smul := fun ψ ↦ LinearMap.ext fun v ↦ by
        change ψ ((0 : K) • v) = 0; rw [zero_smul, map_zero] }
  let _ : IsScalarTower (ZMod p) K D :=
    ⟨fun r c ψ ↦ LinearMap.ext fun v ↦ by
      change ψ ((r • c) • v) = r • ψ (c • v)
      rw [smul_assoc, map_smul]⟩
  have _ : Module.Finite K D := Module.Finite.of_restrictScalars_finite (ZMod p) K D
  have hfin_K : Module.finrank (ZMod p) K = d := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [hcard, ZMod.card p] at hc
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hc).symm
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    subst hd0; simp at hm2
  have hfin_D_K : Module.finrank K D = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) K D
    have hfin_D_p : Module.finrank (ZMod p) D = n * d := by
      rw [Subspace.dual_finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, hfin_K]
    rw [hfin_K, hfin_D_p, mul_comm d] at hmul
    exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
  let eD : (Fin n → K) ≃ₗ[K] D := (Module.finBasisOfFinrankEq K D hfin_D_K).equivFun.symm
  by_contra hne
  let bW := Module.Basis.ofVectorSpace (ZMod p) W
  have hrepr : bW.repr (∑ u : Kˣ, Φ (fun i ↦ φ i ∘ₗ unitsScaleLin K n (u : K))) ≠ 0 :=
    fun h0 ↦ hne (bW.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨wIdx, hwIdx⟩ := Finsupp.ne_iff.mp hrepr
  let η : W →ₗ[ZMod p] ZMod p := bW.coord wIdx
  have hη : η (∑ u : Kˣ, Φ (fun i ↦ φ i ∘ₗ unitsScaleLin K n (u : K))) ≠ 0 := hwIdx
  let F : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin m ↦ (Fin n → K)) (ZMod p) :=
    { toFun := fun v ↦ η (∑ u : Kˣ, Φ (fun i ↦ (u : K) • eD (v i)))
      map_update_add' := fun v i x y ↦ by
        rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have h1 : (fun j ↦ (u : K) • eD (Function.update v i (x + y) j)) =
            Function.update (fun j ↦ (u : K) • eD (v j)) i ((u : K) • eD x + (u : K) • eD y) := by
          funext j; by_cases hj : j = i
          · subst hj; simp [map_add, smul_add]
          · simp [hj]
        rw [h1, Φ.map_update_add, map_add]
        congr 1
        · congr 1; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
        · congr 1; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
      map_update_smul' := fun v i c x ↦ by
        rw [map_sum, map_sum, Finset.smul_sum]; simp only [RingHom.id_apply]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have heq_smul : ∀ (a : ZMod p) (w : Fin n → K), eD (a • w) = a • eD w := fun a w ↦ by
          rw [← algebraMap_smul K a w, map_smul]
          apply LinearMap.ext; intro z
          change eD w ((algebraMap (ZMod p) K a) • z) = a • eD w z
          rw [algebraMap_smul, map_smul]
        have h1 : (fun j ↦ (u : K) • eD (Function.update v i (c • x) j)) =
            Function.update (fun j ↦ (u : K) • eD (v j)) i (c • ((u : K) • eD x)) := by
          funext j; by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, heq_smul]
            apply LinearMap.ext; intro z; rfl
          · simp [hj]
        rw [h1, Φ.map_update_smul, map_smul]; simp only [RingHom.id_apply]
        congr 1; congr 1; congr 1; funext j; by_cases hj : j = i <;> simp [hj] }
  have hFinv : ∀ (u₀ : Kˣ) (v : Fin m → Fin n → K), F (fun i ↦ (u₀ : K) • v i) = F v := by
    intro u₀ v
    change η (∑ u : Kˣ, Φ (fun i ↦ (u : K) • eD ((u₀ : K) • v i))) =
      η (∑ u : Kˣ, Φ (fun i ↦ (u : K) • eD (v i)))
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight u₀) _ _ fun u ↦ ?_
    congr 1; funext i; rw [map_smul, ← mul_smul]; rfl
  have hF0 : F = 0 := multilinearMap_eq_zero_of_units_inv K hcard hm1 hm2 F hFinv
  have h0 := congrArg (fun M ↦ M (fun i ↦ eD.symm (φ i))) hF0
  simp only [zero_apply, F, MultilinearMap.coe_mk, LinearEquiv.apply_symm_apply] at h0
  exact hη h0

end DigitSumAndWeights

/-! ### 2. Carry-Cocycle Bockstein, Cup-Product Generation, and Unipotent `Kˣ`-Invariants -/

section BocksteinCupGeneration

private def bocksteinCocycle {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (φ : G →* Multiplicative (ZMod p)) : cocycles₂ (Rep.trivial (ZMod p) G (ZMod p)) :=
  ⟨fun q ↦ ((((φ q.1).toAdd.val + (φ q.2).toAdd.val) / p : ℕ) : ZMod p),
    (mem_cocycles₂_iff _).mpr fun a b c ↦ by
      have hp : 0 < p := (Fact.out : p.Prime).pos
      have h1 : (φ (a * b)).toAdd.val = ((φ a).toAdd.val + (φ b).toAdd.val) % p := by
        rw [map_mul, toAdd_mul]; exact ZMod.val_add (φ a).toAdd (φ b).toAdd
      have h2 : (φ (b * c)).toAdd.val = ((φ b).toAdd.val + (φ c).toAdd.val) % p := by
        rw [map_mul, toAdd_mul]; exact ZMod.val_add (φ b).toAdd (φ c).toAdd
      simp only [Representation.trivial_apply, h1, h2]
      set x := (φ a).toAdd.val; set y := (φ b).toAdd.val; set z := (φ c).toAdd.val
      have hdiv_eq : (y + z) / p + (x + (y + z) % p) / p = (x + y) / p + ((x + y) % p + z) / p := by
        have hL : p * ((y + z) / p + (x + (y + z) % p) / p) + (x + (y + z) % p) % p =
            x + y + z := by
          have := Nat.div_add_mod (y + z) p
          have := Nat.div_add_mod (x + (y + z) % p) p
          linarith
        have hR : p * ((x + y) / p + ((x + y) % p + z) / p) + ((x + y) % p + z) % p =
            x + y + z := by
          have := Nat.div_add_mod (x + y) p
          have := Nat.div_add_mod ((x + y) % p + z) p
          linarith
        have hmod : (x + (y + z) % p) % p = ((x + y) % p + z) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((x + y) % p), Nat.mod_mod,
            ← Nat.add_mod, add_assoc]
        have hmul : p * ((y + z) / p + (x + (y + z) % p) / p) =
            p * ((x + y) / p + ((x + y) % p + z) / p) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp hmul
      have hcast : (((y + z) / p + (x + (y + z) % p) / p : ℕ) : ZMod p) =
          (((x + y) / p + ((x + y) % p + z) / p : ℕ) : ZMod p) := congrArg Nat.cast hdiv_eq
      push_cast at hcast
      linear_combination -hcast⟩

private def h1OfHom {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (φ : G →* Multiplicative (ZMod p)) : groupCohomology (Rep.trivial (ZMod p) G (ZMod p)) 1 :=
  H1π (Rep.trivial (ZMod p) G (ZMod p))
    ⟨fun g ↦ (φ g).toAdd, (mem_cocycles₁_iff _).mpr fun a b ↦ by
      simp only [Representation.trivial_apply, map_mul, toAdd_mul]
      exact add_comm _ _⟩

private lemma h1OfHom_natural {p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [Group H]
    (f : H →* G) (φ : G →* Multiplicative (ZMod p)) :
    groupCohomology.map f (resTrivialSelf (ZMod p) f) 1 (h1OfHom φ) =
      h1OfHom (φ.comp f) := by
  let A₂ := Rep.trivial (ZMod p) G (ZMod p); let A₁ := Rep.trivial (ZMod p) H (ZMod p)
  change groupCohomology.map f (resTrivialSelf (ZMod p) f) 1 (π A₂ 1 ((isoCocycles₁ A₂).inv _)) =
    π A₁ 1 ((isoCocycles₁ A₁).inv _)
  rw [π_map_apply f (resTrivialSelf (ZMod p) f) 1]; congr 1
  apply (inhomogeneousCochains A₁).moduleCat_iCycles_injective 1
  change iCocycles A₁ 1 _ = iCocycles A₁ 1 _
  rw [(inhomogeneousCochains A₂).moduleCat_iCycles_cyclesMap_apply 1,
    isoCocycles₁_inv_comp_iCocycles_apply, isoCocycles₁_inv_comp_iCocycles_apply]; rfl

private lemma h1OfHom_add {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (φ ψ : G →* Multiplicative (ZMod p)) :
    h1OfHom (φ * ψ) = h1OfHom φ + h1OfHom ψ := by
  change H1π _ _ = H1π _ _ + H1π _ _
  rw [← map_add]; congr 1

private lemma h1OfHom_smul {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (c : ZMod p) (φ : G →* Multiplicative (ZMod p)) :
    h1OfHom (φ ^ c.val) = c • h1OfHom φ := by
  have hpow : ∀ n : ℕ, h1OfHom (φ ^ n) = (n : ZMod p) • h1OfHom φ := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_smul]
      change (H1π (Rep.trivial (ZMod p) G (ZMod p))).hom _ = 0
      rw [← map_zero (H1π (Rep.trivial (ZMod p) G (ZMod p))).hom]
      congr 1
    | succ n ih =>
      rw [pow_succ, h1OfHom_add, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  rw [hpow c.val, ZMod.natCast_zmod_val]

/-- Explicit carry-cocycle Bockstein `β : Hom(G, 𝔽_p) → H²(G, 𝔽_p)` (`\label{thm:sct-ucv-unip}`). -/
def bocksteinMap {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (φ : G →* Multiplicative (ZMod p)) : groupCohomology (Rep.trivial (ZMod p) G (ZMod p)) 2 :=
  H2π (Rep.trivial (ZMod p) G (ZMod p)) (bocksteinCocycle φ)

/-- Naturality of `bocksteinMap` under group homomorphisms (`\label{thm:sct-ucv-unip}`). -/
theorem bocksteinMap_natural {p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [Group H]
    (f : H →* G) (φ : G →* Multiplicative (ZMod p)) :
    groupCohomology.map f (resTrivialSelf (ZMod p) f) 2 (bocksteinMap φ) =
      bocksteinMap (φ.comp f) := by
  let A₂ := Rep.trivial (ZMod p) G (ZMod p); let A₁ := Rep.trivial (ZMod p) H (ZMod p)
  change groupCohomology.map f (resTrivialSelf (ZMod p) f) 2 (π A₂ 2 ((isoCocycles₂ A₂).inv _)) =
    π A₁ 2 ((isoCocycles₂ A₁).inv _)
  rw [π_map_apply f (resTrivialSelf (ZMod p) f) 2]; congr 1
  apply (inhomogeneousCochains A₁).moduleCat_iCycles_injective 2
  change iCocycles A₁ 2 _ = iCocycles A₁ 2 _
  rw [(inhomogeneousCochains A₂).moduleCat_iCycles_cyclesMap_apply 2,
    isoCocycles₂_inv_comp_iCocycles_apply, isoCocycles₂_inv_comp_iCocycles_apply]; rfl

/-- Additivity of `bocksteinMap` (`\label{thm:sct-ucv-unip}`). -/
theorem bocksteinMap_add {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (φ ψ : G →* Multiplicative (ZMod p)) :
    bocksteinMap (φ * ψ) = bocksteinMap φ + bocksteinMap ψ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [bocksteinMap, bocksteinMap, bocksteinMap, ← map_add, H2π_eq_iff]
  refine ⟨fun g ↦ -((((φ g).toAdd.val + (ψ g).toAdd.val) / p : ℕ) : ZMod p), funext fun ⟨g, h⟩ ↦ ?_⟩
  change (-((((φ h).toAdd.val + (ψ h).toAdd.val) / p : ℕ) : ZMod p)) -
      (-((((φ (g * h)).toAdd.val + (ψ (g * h)).toAdd.val) / p : ℕ) : ZMod p)) +
      (-((((φ g).toAdd.val + (ψ g).toAdd.val) / p : ℕ) : ZMod p)) =
    (((((φ * ψ) g).toAdd.val + ((φ * ψ) h).toAdd.val) / p : ℕ) : ZMod p) -
      ((((((φ g).toAdd.val + (φ h).toAdd.val) / p : ℕ) : ZMod p)) +
       ((((ψ g).toAdd.val + (ψ h).toAdd.val) / p : ℕ) : ZMod p))
  set a := (φ g).toAdd.val; set b := (ψ g).toAdd.val
  set c := (φ h).toAdd.val; set d := (ψ h).toAdd.val
  have hab : ((φ * ψ) g).toAdd.val = (a + b) % p := by
    rw [MonoidHom.mul_apply, toAdd_mul]; exact ZMod.val_add (φ g).toAdd (ψ g).toAdd
  have hcd : ((φ * ψ) h).toAdd.val = (c + d) % p := by
    rw [MonoidHom.mul_apply, toAdd_mul]; exact ZMod.val_add (φ h).toAdd (ψ h).toAdd
  have hac : (φ (g * h)).toAdd.val = (a + c) % p := by
    rw [map_mul, toAdd_mul]; exact ZMod.val_add (φ g).toAdd (φ h).toAdd
  have hbd : (ψ (g * h)).toAdd.val = (b + d) % p := by
    rw [map_mul, toAdd_mul]; exact ZMod.val_add (ψ g).toAdd (ψ h).toAdd
  rw [hab, hcd, hac, hbd]
  have hdiv : ((a + c) % p + (b + d) % p) / p + ((a + c) / p + (b + d) / p) =
      ((a + b) % p + (c + d) % p) / p + ((a + b) / p + (c + d) / p) := by
    have hL : p * (((a + c) % p + (b + d) % p) / p + ((a + c) / p + (b + d) / p)) +
        ((a + c) % p + (b + d) % p) % p = a + b + c + d := by
      have := Nat.div_add_mod (a + c) p
      have := Nat.div_add_mod (b + d) p
      have := Nat.div_add_mod ((a + c) % p + (b + d) % p) p
      linarith
    have hR : p * (((a + b) % p + (c + d) % p) / p + ((a + b) / p + (c + d) / p)) +
        ((a + b) % p + (c + d) % p) % p = a + b + c + d := by
      have := Nat.div_add_mod (a + b) p
      have := Nat.div_add_mod (c + d) p
      have := Nat.div_add_mod ((a + b) % p + (c + d) % p) p
      linarith
    have hmod : ((a + c) % p + (b + d) % p) % p = ((a + b) % p + (c + d) % p) % p := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((a + b) % p), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; ring
    exact Nat.eq_of_mul_eq_mul_left hp (by linarith)
  have hcast :
      ((((a + c) % p + (b + d) % p) / p + ((a + c) / p + (b + d) / p) : ℕ) : ZMod p) =
      ((((a + b) % p + (c + d) % p) / p + ((a + b) / p + (c + d) / p) : ℕ) : ZMod p) :=
    congrArg Nat.cast hdiv
  push_cast at hcast
  linear_combination hcast

private lemma bocksteinMap_smul {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (c : ZMod p) (φ : G →* Multiplicative (ZMod p)) :
    bocksteinMap (φ ^ c.val) = c • bocksteinMap φ := by
  have hpow : ∀ n : ℕ, bocksteinMap (φ ^ n) = (n : ZMod p) • bocksteinMap φ := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_smul, bocksteinMap]
      change (H2π (Rep.trivial (ZMod p) G (ZMod p))).hom _ = 0
      rw [← map_zero (H2π (Rep.trivial (ZMod p) G (ZMod p))).hom]
      congr 1; apply cocycles₂_ext; intro g h; simp [bocksteinCocycle]; rfl
    | succ n ih =>
      rw [pow_succ, bocksteinMap_add, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  rw [hpow c.val, ZMod.natCast_zmod_val]

private def elemHomToLinear {p n : ℕ} [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] :
    ((Fin n → K) →ₗ[ZMod p] ZMod p) → (Multiplicative (Fin n → K) →* Multiplicative (ZMod p)) :=
  fun ψ ↦
    { toFun := fun v ↦ Multiplicative.ofAdd (ψ v.toAdd)
      map_one' := by change Multiplicative.ofAdd (ψ 0) = 1; rw [map_zero]; rfl
      map_mul' := fun a b ↦ by
        change Multiplicative.ofAdd (ψ (a.toAdd + b.toAdd)) =
          Multiplicative.ofAdd (ψ a.toAdd) * Multiplicative.ofAdd (ψ b.toAdd)
        rw [map_add]; rfl }

private lemma elemHomToLinear_add {p n : ℕ} [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] (ψ₁ ψ₂ : (Fin n → K) →ₗ[ZMod p] ZMod p) :
    elemHomToLinear K (ψ₁ + ψ₂) = elemHomToLinear K ψ₁ * elemHomToLinear K ψ₂ :=
  MonoidHom.ext fun _ ↦ rfl

private lemma elemHomToLinear_smul {p n : ℕ} [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] (c : ZMod p) (ψ : (Fin n → K) →ₗ[ZMod p] ZMod p) :
    elemHomToLinear K (c • ψ) = (elemHomToLinear K ψ) ^ c.val :=
  MonoidHom.ext fun v ↦ by
    have hpow : ∀ (k : ℕ) (f : Multiplicative (Fin n → K) →* Multiplicative (ZMod p)),
        ((f ^ k) v).toAdd = (k : ZMod p) * (f v).toAdd := fun k f ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, MonoidHom.mul_apply, toAdd_mul, ih, Nat.cast_add, Nat.cast_one, add_mul,
          one_mul]
    apply Multiplicative.toAdd.injective
    rw [hpow c.val]
    change c * ψ v.toAdd = (c.val : ZMod p) * ψ v.toAdd
    rw [ZMod.natCast_zmod_val]

/-- Scalar multiplication by `u : Kˣ` on the additive group `Multiplicative (Fin n → K)`
(`\label{thm:sct-ucv-unip}`). -/
def unitsScaleMulAut {n : ℕ} (K : Type) [Field K] (u : Kˣ) :
    Multiplicative (Fin n → K) →* Multiplicative (Fin n → K) where
  toFun v := Multiplicative.ofAdd ((u : K) • v.toAdd)
  map_one' := by change Multiplicative.ofAdd ((u : K) • (0 : Fin n → K)) = 1; rw [smul_zero]; rfl
  map_mul' a b := by
    change Multiplicative.ofAdd ((u : K) • (a.toAdd + b.toAdd)) =
      Multiplicative.ofAdd ((u : K) • a.toAdd + (u : K) • b.toAdd)
    rw [smul_add]

/-- Evaluation formula for `unitsScaleMulAut` (`\label{thm:sct-ucv-unip}`). -/
@[simp] theorem unitsScaleMulAut_apply {n : ℕ} (K : Type) [Field K] (u : Kˣ)
    (v : Multiplicative (Fin n → K)) :
    unitsScaleMulAut K u v = Multiplicative.ofAdd ((u : K) • v.toAdd) := (rfl)

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → List β) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_prod_flatMap {α β : Type*} [Monoid β] (L : List α) (f : α → List β) :
    (L.flatMap f).prod = (L.map fun a ↦ (f a).prod).prod := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma map_resTrivialSelf_eq_id {k G₁ G₂ : Type} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (resTrivialSelf k φ) n x =
      groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x :=
  ConcreteCategory.congr_hom (groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) n) x

private lemma directSum_of_trivialCup_eq {k G : Type} [CommRing k] [Group G]
    {a b d : ℕ} (h : a + b = d) (x : groupCohomology (Rep.trivial k G k) a)
    (y : groupCohomology (Rep.trivial k G k) b) :
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) d
      (trivialCup k G a b d h x y) =
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) (a + b)
      (trivialCup k G a b (a + b) rfl x y) := by
  subst h; rfl

private lemma exists_ordered_expansion {p : ℕ} [Fact p.Prime] (gC : Multiplicative (ZMod p))
    (hgC : ∀ x, x ∈ Subgroup.zpowers gC)
    (hcardC : (Nat.card (Multiplicative (ZMod p)) : ZMod p) = 0) (N : ℕ) :
    ∀ (d : ℕ)
      (ξ : groupCohomology (Rep.trivial (ZMod p) (Fin N → Multiplicative (ZMod p)) (ZMod p)) d),
    ∃ L : List (ZMod p × DegTuple N d),
      DirectSum.of (fun r ↦ (groupCohomology
          (Rep.trivial (ZMod p) (Fin N → Multiplicative (ZMod p)) (ZMod p)) r : Type)) d ξ =
        (L.map fun q ↦ q.1 •
          ((List.finRange N).map fun i ↦
            cohomologyRingMap (k := ZMod p)
              (Pi.evalMonoidHom (fun _ : Fin N ↦ Multiplicative (ZMod p)) i)
              (DirectSum.of (fun r ↦ (groupCohomology
                  (Rep.trivial (ZMod p) (Multiplicative (ZMod p)) (ZMod p)) r : Type)) (q.2.1 i)
                (cyclicGen (ZMod p) gC hgC hcardC (q.2.1 i)))).prod).sum := by
  let C := Multiplicative (ZMod p)
  induction N with
  | zero =>
    intro d ξ
    cases d with
    | zero =>
      let c : ZMod p := (H0IsoOfIsTrivial (Rep.trivial (ZMod p) (Fin 0 → C) (ZMod p))).hom ξ
      refine ⟨[(c, ⟨Fin.elim0, by simp⟩)], ?_⟩
      have hξ : ξ = c • (H0IsoOfIsTrivial (Rep.trivial (ZMod p) (Fin 0 → C) (ZMod p))).inv 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
        exact ((H0IsoOfIsTrivial _).hom_inv_id_apply ξ).symm
      rw [hξ, List.map_singleton, List.sum_singleton, List.finRange_zero, List.map_nil,
        List.prod_nil]
      change DFinsupp.single 0 (c • _) = c • DFinsupp.single 0 _
      exact DFinsupp.single_smul _ _
    | succ d =>
      let e0 : (Fin 0 → C) ≃* PUnit :=
        { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ Fin.elim0,
          left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i, right_inv := fun _ ↦ rfl,
          map_mul' := fun _ _ ↦ rfl }
      let iso0 := groupCohomology.mapIso (A := Rep.trivial (ZMod p) PUnit (ZMod p))
        (B := Rep.trivial (ZMod p) (Fin 0 → C) (ZMod p)) e0 (LinearEquiv.refl _ _)
        (fun _ ↦ rfl) (d + 1)
      have _ := subsingleton_groupCohomology_punit (ZMod p) d
      have hsub : Subsingleton (groupCohomology (Rep.trivial (ZMod p) (Fin 0 → C) (ZMod p))
          (d + 1)) := (ConcreteCategory.bijective_of_isIso iso0.hom).1.subsingleton
      refine ⟨[], ?_⟩
      rw [hsub.elim ξ 0, map_zero]; rfl
  | succ N ih =>
    intro d ξ
    let eSplit : (Fin (N + 1) → C) ≃* (C × (Fin N → C)) :=
      { toFun := fun u ↦ (u 0, fun i ↦ u i.succ)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun u ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let isoSplit := groupCohomology.mapIso
      (A := Rep.trivial (ZMod p) (C × (Fin N → C)) (ZMod p))
      (B := Rep.trivial (ZMod p) (Fin (N + 1) → C) (ZMod p))
      eSplit (LinearEquiv.refl _ _) (fun _ ↦ rfl) d
    have hiso_inv : isoSplit.inv =
        groupCohomology.map eSplit.toMonoidHom
          (𝟙 (Rep.trivial (ZMod p) (Fin (N + 1) → C) (ZMod p))) d :=
      groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) d
    obtain ⟨β, hβ⟩ := (cyclicProdKunnethMap_bijective (ZMod p) gC hgC (Fin N → C) hcardC d).2
      (isoSplit.hom ξ)
    choose Ls hLs using fun r : Fin (d + 1) ↦ ih (d - r.val) (β r)
    let L : List (ZMod p × DegTuple (N + 1) d) :=
      (List.finRange (d + 1)).flatMap fun r ↦
        (Ls r).map fun q ↦
          (q.1, ⟨Fin.cons (α := fun _ ↦ ℕ) r.val q.2.1, by
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            have htail : (∑ i : Fin N, Fin.cons (α := fun _ ↦ ℕ) r.val q.2.1 i.succ) =
                d - r.val := by
              simpa [Fin.cons_succ] using q.2.2
            rw [htail]; omega⟩)
    refine ⟨L, ?_⟩
    have hξ_eq : ξ = groupCohomology.map eSplit.toMonoidHom
        (𝟙 (Rep.trivial (ZMod p) (Fin (N + 1) → C) (ZMod p))) d
        (cyclicProdKunnethMap (ZMod p) gC hgC (Fin N → C) hcardC d β) := by
      rw [hβ, ← hiso_inv, Iso.hom_inv_id_apply]
    rw [hξ_eq, ← cohomologyRingMap_of eSplit.toMonoidHom d]
    change cohomologyRingMap (k := ZMod p) eSplit.toMonoidHom
      (DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod p) (C × (Fin N → C)) (ZMod p)) t :
          Type)) d
        (∑ r : Fin (d + 1), trivialCup (ZMod p) (C × (Fin N → C)) r.val (d - r.val) d (by omega)
          (groupCohomology.map (MonoidHom.fst C (Fin N → C))
            (resTrivialSelf (ZMod p) (MonoidHom.fst C (Fin N → C))) r.val
            (cyclicGen (ZMod p) gC hgC hcardC r.val))
          (groupCohomology.map (MonoidHom.snd C (Fin N → C))
            (resTrivialSelf (ZMod p) (MonoidHom.snd C (Fin N → C))) (d - r.val) (β r)))) = _
    dsimp only [L]
    rw [map_sum, map_sum, Fin.sum_univ_def, List.map_flatMap, list_sum_flatMap]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    have hcup_of : DirectSum.of (fun t ↦ (groupCohomology
          (Rep.trivial (ZMod p) (C × (Fin N → C)) (ZMod p)) t : Type)) d
        (trivialCup (ZMod p) (C × (Fin N → C)) r.val (d - r.val) d (by omega)
          (groupCohomology.map (MonoidHom.fst C (Fin N → C))
            (resTrivialSelf (ZMod p) (MonoidHom.fst C (Fin N → C))) r.val
            (cyclicGen (ZMod p) gC hgC hcardC r.val))
          (groupCohomology.map (MonoidHom.snd C (Fin N → C))
            (resTrivialSelf (ZMod p) (MonoidHom.snd C (Fin N → C))) (d - r.val) (β r))) =
        cohomologyRingMap (k := ZMod p) (MonoidHom.fst C (Fin N → C))
          (DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod p) C (ZMod p)) t : Type)) r.val
            (cyclicGen (ZMod p) gC hgC hcardC r.val)) *
        cohomologyRingMap (k := ZMod p) (MonoidHom.snd C (Fin N → C))
          (DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod p) (Fin N → C) (ZMod p)) t :
            Type)) (d - r.val) (β r)) := by
      rw [cohomologyRingMap_of, cohomologyRingMap_of, DirectSum.of_mul_of,
        map_resTrivialSelf_eq_id, map_resTrivialSelf_eq_id]
      exact directSum_of_trivialCup_eq (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)) _ _
    have hmul_list_sum : ∀ (x : CohomologyRing (ZMod p) (Fin (N + 1) → C))
        (xs : List (CohomologyRing (ZMod p) (Fin (N + 1) → C))),
        x * xs.sum = (xs.map (x * ·)).sum := fun x xs ↦ by
      induction xs with
      | nil => simp
      | cons a t ih => simp [mul_add, ih]
    rw [hcup_of, map_mul, hLs r, map_list_sum, map_list_sum, hmul_list_sum, List.map_map,
      List.map_map, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun q _ ↦ ?_
    simp only [Function.comp_apply, map_smul, Algebra.mul_smul_comm]
    congr 1
    rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]
    have hfst : (MonoidHom.fst C (Fin N → C)).comp eSplit.toMonoidHom =
        Pi.evalMonoidHom (fun _ : Fin (N + 1) ↦ C) 0 := MonoidHom.ext fun _ ↦ rfl
    rw [hfst, List.finRange_succ, List.map_cons, List.prod_cons]
    congr 1
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply]
    rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← AlgHom.comp_apply,
      ← cohomologyRingMap_comp]
    have hcoord : (Pi.evalMonoidHom (fun _ : Fin N ↦ C) i).comp
        ((MonoidHom.snd C (Fin N → C)).comp eSplit.toMonoidHom) =
        Pi.evalMonoidHom (fun _ : Fin (N + 1) ↦ C) i.succ := MonoidHom.ext fun _ ↦ rfl
    rw [hcoord]; rfl

/-- **Unipotent `Kˣ`-Invariant Vanishing**: for a finite field `K` of order `p ^ d` and any
`n : ℕ`, every `Kˣ`-invariant class in `H^j(Multiplicative (Fin n → K), ZMod p)` vanishes for
all `1 ≤ j < d * (p - 1)` (`\label{thm:sct-ucv-unip}`). -/
theorem eq_zero_of_units_invariant_elemAbelian {p d n j : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ d) (hj1 : 1 ≤ j) (hj2 : j < d * (p - 1))
    (ξ : groupCohomology (Rep.trivial (ZMod p) (Multiplicative (Fin n → K)) (ZMod p)) j)
    (hinv : ∀ u : Kˣ, groupCohomology.map (unitsScaleMulAut K u)
      (𝟙 (Rep.trivial (ZMod p) (Multiplicative (Fin n → K)) (ZMod p))) j ξ = ξ) :
    ξ = 0 := by
  classical
  have hp : p.Prime := Fact.out
  let V := Multiplicative (Fin n → K)
  let C := Multiplicative (ZMod p)
  let gC : C := Multiplicative.ofAdd (1 : ZMod p)
  have hgC : ∀ x : C, x ∈ Subgroup.zpowers gC := fun x ↦ by
    refine ⟨(x.toAdd.val : ℤ), ?_⟩
    change gC ^ (x.toAdd.val : ℤ) = x
    rw [zpow_natCast]
    change Multiplicative.ofAdd ((x.toAdd.val : ℕ) • (1 : ZMod p)) = x
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hcardC_nat : Fintype.card C = p :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card p)
  have hcardC : (Nat.card C : ZMod p) = 0 := by
    rw [Nat.card_eq_fintype_card, hcardC_nat, ZMod.natCast_self]
  have hfin_K : Module.finrank (ZMod p) K = d := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [hcard, ZMod.card p] at hc
    exact (Nat.pow_right_injective hp.two_le hc).symm
  have hfin_V : Module.finrank (ZMod p) (Fin n → K) = n * d := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hfin_K]
  let bV := Module.finBasisOfFinrankEq (ZMod p) (Fin n → K) hfin_V
  let eG : V ≃* (Fin (n * d) → C) :=
    { toFun := fun v i ↦ Multiplicative.ofAdd (bV.repr v.toAdd i)
      invFun := fun q ↦ Multiplicative.ofAdd
        (bV.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (q i).toAdd))
      left_inv := fun v ↦ by
        have hf : (Finsupp.equivFunOnFinite.symm fun i ↦ bV.repr v.toAdd i) = bV.repr v.toAdd := by
          ext i; simp
        change Multiplicative.ofAdd
          (bV.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ bV.repr v.toAdd i)) = v
        rw [hf, LinearEquiv.symm_apply_apply]; rfl
      right_inv := fun q ↦ funext fun i ↦ by
        change Multiplicative.ofAdd (bV.repr (bV.repr.symm _) i) = q i
        rw [LinearEquiv.apply_symm_apply]; simp
      map_mul' := fun a b ↦ funext fun i ↦ by
        change Multiplicative.ofAdd (bV.repr (a.toAdd + b.toAdd) i) =
          Multiplicative.ofAdd (bV.repr a.toAdd i + bV.repr b.toAdd i)
        rw [map_add, Finsupp.add_apply] }
  let isoG := groupCohomology.mapIso (A := Rep.trivial (ZMod p) (Fin (n * d) → C) (ZMod p))
    (B := Rep.trivial (ZMod p) V (ZMod p)) eG (LinearEquiv.refl _ _) (fun _ ↦ rfl) j
  have hisoG_inv : isoG.inv =
      groupCohomology.map eG.toMonoidHom (𝟙 (Rep.trivial (ZMod p) V (ZMod p))) j :=
    groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) j
  obtain ⟨L, hL⟩ := exists_ordered_expansion gC hgC hcardC (n * d) j (isoG.hom ξ)
  have hlog : ∀ z : C, cyclicLog gC hgC z = z.toAdd.val := fun z ↦ by
    have hord : orderOf gC = p := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgC, Nat.card_eq_fintype_card, hcardC_nat]
    have hpow : gC ^ z.toAdd.val = z := by
      change Multiplicative.ofAdd (z.toAdd.val • (1 : ZMod p)) = z
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
    conv_lhs => rw [← hpow]
    rw [cyclicLog_pow, hord, Nat.mod_eq_of_lt z.toAdd.val_lt]
  have hgenOne : cyclicGenOne (ZMod p) gC hgC hcardC = h1OfHom (MonoidHom.id C) := by
    rw [cyclicGenOne_eq_H1π, h1OfHom]; congr 1
    apply cocycles₁_ext; intro x
    change (partialNormCocycle (Rep.trivial (ZMod p) C (ZMod p)) gC hgC ⟨1, _⟩ : C → ZMod p) x =
      x.toAdd
    rw [partialNormCocycle_apply]
    simp only [Representation.trivial_apply, Finset.sum_const, Finset.card_range, nsmul_one,
      hlog x, ZMod.natCast_zmod_val]
  have hgenTwo : cyclicGenTwo (ZMod p) gC hgC = bocksteinMap (MonoidHom.id C) := by
    rw [cyclicGenTwo_eq_H2π, bocksteinMap]; congr 1
    apply cocycles₂_ext; intro x y
    have hord : orderOf gC = p := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgC, Nat.card_eq_fintype_card, hcardC_nat]
    change carryCocycle (Rep.trivial (ZMod p) C (ZMod p)) gC hgC ⟨1, _⟩ (x, y) =
      (((x.toAdd.val + y.toAdd.val) / p : ℕ) : ZMod p)
    rw [carryCocycle_apply, hord, hlog x, hlog y]
    have hx := x.toAdd.val_lt; have hy := y.toAdd.val_lt
    split_ifs with hge
    · have : (x.toAdd.val + y.toAdd.val) / p = 1 := by apply Nat.div_eq_of_lt_le <;> omega
      rw [this, Nat.cast_one]
    · have : (x.toAdd.val + y.toAdd.val) / p = 0 := Nat.div_eq_of_lt (by omega)
      rw [this, Nat.cast_zero]
  have hring_deg : ∀ (u : Kˣ) (R : CohomologyRing (ZMod p) V),
      (cohomologyRingMap (k := ZMod p) (unitsScaleMulAut K u) R) j =
        groupCohomology.map (unitsScaleMulAut K u) (𝟙 (Rep.trivial (ZMod p) V (ZMod p))) j
          (R j) := fun u R ↦ by
    have hR : R = ∑ r ∈ R.support,
        DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod p) V (ZMod p)) t : Type)) r
          (R r) := (DFinsupp.sum_single (f := R)).symm
    have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → CohomologyRing (ZMod p) V),
        (∑ r ∈ s, f r) j = ∑ r ∈ s, (f r) j := fun s f ↦ by
      refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    conv_lhs => rw [hR, map_sum, hsum_app]
    by_cases hjmem : j ∈ R.support
    · rw [Finset.sum_eq_single j]
      · rw [cohomologyRingMap_of, DirectSum.of_eq_same]
      · intro r _ hrj; rw [cohomologyRingMap_of, DirectSum.of_eq_of_ne _ _ _ hrj.symm]
      · intro hn; exact absurd hjmem hn
    · have hRj0 : R j = 0 := DFinsupp.notMem_support_iff.mp hjmem
      rw [hRj0, map_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≠ j := fun h ↦ hjmem (h ▸ hr)
      rw [cohomologyRingMap_of, DirectSum.of_eq_of_ne _ _ _ hrj.symm]
  let ordTerm (e : DegTuple (n * d) j) : CohomologyRing (ZMod p) V :=
    cohomologyRingMap (k := ZMod p) eG.toMonoidHom
      (((List.finRange (n * d)).map fun i ↦
        cohomologyRingMap (k := ZMod p) (Pi.evalMonoidHom (fun _ : Fin (n * d) ↦ C) i)
          (DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod p) C (ZMod p)) r : Type))
            (e.1 i) (cyclicGen (ZMod p) gC hgC hcardC (e.1 i)))).prod)
  have hξ_list : ξ = (L.map fun q ↦ q.1 • (ordTerm q.2 j)).sum := by
    have hof : DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod p) V (ZMod p)) r : Type))
        j ξ = (L.map fun q ↦ q.1 • ordTerm q.2).sum := by
      have h1 : ξ = groupCohomology.map eG.toMonoidHom (𝟙 (Rep.trivial (ZMod p) V (ZMod p))) j
          (isoG.hom ξ) := by rw [← hisoG_inv, Iso.hom_inv_id_apply]
      rw [h1, ← cohomologyRingMap_of eG.toMonoidHom j, hL, map_list_sum, List.map_map]
      congr 1; refine List.map_congr_left fun q _ ↦ ?_
      simp only [Function.comp_apply, map_smul]; rfl
    have hcomp := congrArg (fun R : CohomologyRing (ZMod p) V ↦ R j) hof
    rw [DirectSum.of_eq_same] at hcomp
    refine hcomp.trans ?_
    clear hL hof hcomp
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      change (a.1 • ordTerm a.2) j + (t.map fun q ↦ q.1 • ordTerm q.2).sum j = _
      rw [ih]; rfl
  have hterm_avg : ∀ e : DegTuple (n * d) j,
      ∑ u : Kˣ, groupCohomology.map (unitsScaleMulAut K u)
        (𝟙 (Rep.trivial (ZMod p) V (ZMod p))) j (ordTerm e j) = 0 := by
    intro e
    let factorList : List (Bool × ((Fin n → K) →ₗ[ZMod p] ZMod p)) :=
      (List.finRange (n * d)).flatMap fun i ↦
        let ψi : (Fin n → K) →ₗ[ZMod p] ZMod p := (Finsupp.lapply i).comp bV.repr.toLinearMap
        let a := e.1 i % 2
        let b := e.1 i / 2
        (List.replicate a (false, ψi)) ++ (List.replicate b (true, ψi))
    have hdeg_sum : (factorList.map fun q ↦ if q.1 then 2 else 1).sum = j := by
      have h1 : ∀ i : Fin (n * d),
          (((List.replicate (e.1 i % 2) (false, (Finsupp.lapply i).comp bV.repr.toLinearMap) ++
            List.replicate (e.1 i / 2) (true, (Finsupp.lapply i).comp bV.repr.toLinearMap)).map
            fun q ↦ if q.1 then 2 else 1)).sum = e.1 i := fun i ↦ by
        simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
          smul_eq_mul, ↓reduceIte, Bool.false_eq_true, mul_one]
        have := Nat.div_add_mod (e.1 i) 2; omega
      simp only [factorList, List.map_flatMap, list_sum_flatMap]
      have hsum : ((List.finRange (n * d)).map fun i ↦ e.1 i).sum = ∑ i : Fin (n * d), e.1 i := by
        rw [Fin.sum_univ_def]
      exact (congrArg List.sum (List.map_congr_left fun i _ ↦ h1 i)).trans (hsum.trans e.2)
    set m := factorList.length
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : factorList.length = 0 := by omega
      have hnil : factorList = [] := List.length_eq_zero_iff.mp hm0
      rw [hnil] at hdeg_sum; simp at hdeg_sum; omega
    have hm2 : m < d * (p - 1) := by
      have hle : m ≤ (factorList.map fun q ↦ if q.1 then 2 else 1).sum := by
        change factorList.length ≤ _
        clear hdeg_sum hm1
        induction factorList with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          cases x.1 <;> simp <;> omega
      omega
    let kinds : Fin m → Bool := fun k ↦ (factorList[k]).1
    let ψs : Fin m → ((Fin n → K) →ₗ[ZMod p] ZMod p) := fun k ↦ (factorList[k]).2
    let factorObj (b : Bool) (ψ : (Fin n → K) →ₗ[ZMod p] ZMod p) : CohomologyRing (ZMod p) V :=
      if b then DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod p) V (ZMod p)) r : Type))
          2 (bocksteinMap (elemHomToLinear K ψ))
      else DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod p) V (ZMod p)) r : Type))
          1 (h1OfHom (elemHomToLinear K ψ))
    have hfactorObj_add (b : Bool) (ψ₁ ψ₂ : (Fin n → K) →ₗ[ZMod p] ZMod p) :
        factorObj b (ψ₁ + ψ₂) = factorObj b ψ₁ + factorObj b ψ₂ := by
      cases b <;> simp [factorObj, elemHomToLinear_add, h1OfHom_add, bocksteinMap_add, map_add]
    have hfactorObj_smul (b : Bool) (c : ZMod p) (ψ : (Fin n → K) →ₗ[ZMod p] ZMod p) :
        factorObj b (c • ψ) = c • factorObj b ψ := by
      cases b
      · simp only [factorObj, Bool.false_eq_true, ↓reduceIte, elemHomToLinear_smul, h1OfHom_smul]
        change DFinsupp.single 1 (c • _) = c • DFinsupp.single 1 _
        exact DFinsupp.single_smul _ _
      · simp only [factorObj, ↓reduceIte, elemHomToLinear_smul, bocksteinMap_smul]
        change DFinsupp.single 2 (c • _) = c • DFinsupp.single 2 _
        exact DFinsupp.single_smul _ _
    have hfactorObj_pull (b : Bool) (u : Kˣ) (ψ : (Fin n → K) →ₗ[ZMod p] ZMod p) :
        cohomologyRingMap (k := ZMod p) (unitsScaleMulAut K u) (factorObj b ψ) =
          factorObj b (ψ ∘ₗ unitsScaleLin K n (u : K)) := by
      have hcomp : (elemHomToLinear K ψ).comp (unitsScaleMulAut K u) =
          elemHomToLinear K (ψ ∘ₗ unitsScaleLin K n (u : K)) :=
        MonoidHom.ext fun _ ↦ rfl
      cases b
      · change cohomologyRingMap (k := ZMod p) (unitsScaleMulAut K u)
          (DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod p) V (ZMod p)) r : Type))
            1 (h1OfHom (elemHomToLinear K ψ))) = _
        rw [cohomologyRingMap_of]; simp only [factorObj, Bool.false_eq_true, ↓reduceIte]
        congr 1; rw [← map_resTrivialSelf_eq_id, h1OfHom_natural, hcomp]
      · change cohomologyRingMap (k := ZMod p) (unitsScaleMulAut K u)
          (DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod p) V (ZMod p)) r : Type))
            2 (bocksteinMap (elemHomToLinear K ψ))) = _
        rw [cohomologyRingMap_of]; simp only [factorObj, ↓reduceIte]
        congr 1; rw [← map_resTrivialSelf_eq_id, bocksteinMap_natural, hcomp]
    let Φ : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin m ↦ ((Fin n → K) →ₗ[ZMod p] ZMod p))
        (groupCohomology (Rep.trivial (ZMod p) V (ZMod p)) j) :=
      { toFun := fun f ↦ (((List.finRange m).map fun k ↦ factorObj (kinds k) (f k)).prod) j
        map_update_add' := fun f i x y ↦ by
          have hprod : ∀ (Ls : List (Fin m)), Ls.Nodup →
              (Ls.map fun k ↦ factorObj (kinds k) (Function.update f i (x + y) k)).prod =
              if i ∈ Ls then
                (Ls.map fun k ↦ factorObj (kinds k) (Function.update f i x k)).prod +
                (Ls.map fun k ↦ factorObj (kinds k) (Function.update f i y k)).prod
              else (Ls.map fun k ↦ factorObj (kinds k) (f k)).prod := by
            intro Ls hnd
            induction Ls with
            | nil => simp
            | cons a t ih =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.prod_cons, List.mem_cons]
              by_cases hai : i = a
              · subst hai
                simp only [true_or, ↓reduceIte, Function.update_self, hfactorObj_add, add_mul]
                have ht : ∀ z : (Fin n → K) →ₗ[ZMod p] ZMod p,
                    (t.map fun k ↦ factorObj (kinds k) (Function.update f i z k)) =
                    (t.map fun k ↦ factorObj (kinds k) (f k)) := fun z ↦
                  List.map_congr_left fun k hk ↦ by
                    rw [Function.update_of_ne (by rintro rfl; exact hnd.1 hk)]
                rw [ht (x + y), ht x, ht y]
              · have hne : a ≠ i := Ne.symm hai
                simp only [hai, false_or, Function.update_of_ne hne, ih hnd.2]
                split_ifs <;> simp [mul_add]
          have hmem : i ∈ List.finRange m := List.mem_finRange i
          have hp := hprod (List.finRange m) (List.nodup_finRange m)
          simp only [hmem, ↓reduceIte] at hp
          exact congrArg (fun R : CohomologyRing (ZMod p) V ↦ R j) hp
        map_update_smul' := fun f i c x ↦ by
          have hprod : ∀ (Ls : List (Fin m)), Ls.Nodup →
              (Ls.map fun k ↦ factorObj (kinds k) (Function.update f i (c • x) k)).prod =
              if i ∈ Ls then
                c • (Ls.map fun k ↦ factorObj (kinds k) (Function.update f i x k)).prod
              else (Ls.map fun k ↦ factorObj (kinds k) (f k)).prod := by
            intro Ls hnd
            induction Ls with
            | nil => simp
            | cons a t ih =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.prod_cons, List.mem_cons]
              by_cases hai : i = a
              · subst hai
                simp only [true_or, ↓reduceIte, Function.update_self, hfactorObj_smul,
                  Algebra.smul_mul_assoc]
                have ht : ∀ z : (Fin n → K) →ₗ[ZMod p] ZMod p,
                    (t.map fun k ↦ factorObj (kinds k) (Function.update f i z k)) =
                    (t.map fun k ↦ factorObj (kinds k) (f k)) := fun z ↦
                  List.map_congr_left fun k hk ↦ by
                    rw [Function.update_of_ne (by rintro rfl; exact hnd.1 hk)]
                rw [ht (c • x), ht x]
              · have hne : a ≠ i := Ne.symm hai
                simp only [hai, false_or, Function.update_of_ne hne, ih hnd.2]
                split_ifs <;> simp [Algebra.mul_smul_comm]
          have hmem : i ∈ List.finRange m := List.mem_finRange i
          have hp := hprod (List.finRange m) (List.nodup_finRange m)
          simp only [hmem, ↓reduceIte] at hp
          exact congrArg (fun R : CohomologyRing (ZMod p) V ↦ R j) hp }
    have hord_eq : ordTerm e = ((List.finRange m).map fun k ↦ factorObj (kinds k) (ψs k)).prod := by
      dsimp only [ordTerm]
      rw [map_list_prod, List.map_map]
      have hlist_eq : ((List.finRange m).map fun k ↦ factorObj (kinds k) (ψs k)) =
          factorList.map fun q ↦ factorObj q.1 q.2 := by
        apply List.ext_getElem
        · simp [m]
        · intro idx h1 h2; simp [kinds, ψs]
      rw [hlist_eq, List.map_flatMap, list_prod_flatMap]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply, List.map_append, List.map_replicate, List.prod_append,
        List.prod_replicate]
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]
      set φi := (Pi.evalMonoidHom (fun _ : Fin (n * d) ↦ C) i).comp eG.toMonoidHom
      have h1pull : cohomologyRingMap (k := ZMod p) φi
          (DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod p) C (ZMod p)) r : Type))
            1 (cyclicGenOne (ZMod p) gC hgC hcardC)) =
          factorObj false ((Finsupp.lapply i).comp bV.repr.toLinearMap) := by
        rw [cohomologyRingMap_of, hgenOne, ← map_resTrivialSelf_eq_id, h1OfHom_natural]
        simp only [factorObj, Bool.false_eq_true, ↓reduceIte]
        congr 1
      have h2pull : cohomologyRingMap (k := ZMod p) φi
          (DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod p) C (ZMod p)) r : Type))
            2 (cyclicGenTwo (ZMod p) gC hgC)) =
          factorObj true ((Finsupp.lapply i).comp bV.repr.toLinearMap) := by
        rw [cohomologyRingMap_of, hgenTwo, ← map_resTrivialSelf_eq_id, bocksteinMap_natural]
        simp only [factorObj, ↓reduceIte]
        congr 1
      rcases Nat.even_or_odd (e.1 i) with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hev : e.1 i = 2 * q := by omega
        have hmod0 : e.1 i % 2 = 0 := by omega
        have hdivq : e.1 i / 2 = q := by omega
        rw [hmod0, hdivq, pow_zero, one_mul, hev, cyclicGen_two_mul, of_cyclicGenEven_eq_pow,
          map_pow, h2pull]
      · have hmod1 : e.1 i % 2 = 1 := by omega
        have hdivq : e.1 i / 2 = q := by omega
        rw [hmod1, hdivq, pow_one, hq, cyclicGen_two_mul_add_one, of_cyclicGenOdd_eq_mul_pow,
          map_mul, map_pow, h1pull, h2pull]
    have hΦ_eq : ordTerm e j = Φ ψs := congrArg (fun R : CohomologyRing (ZMod p) V ↦ R j) hord_eq
    have hpull_Φ (u : Kˣ) :
        groupCohomology.map (unitsScaleMulAut K u) (𝟙 (Rep.trivial (ZMod p) V (ZMod p))) j (Φ ψs) =
          Φ (fun k ↦ ψs k ∘ₗ unitsScaleLin K n (u : K)) := by
      have hring : cohomologyRingMap (k := ZMod p) (unitsScaleMulAut K u)
          (((List.finRange m).map fun k ↦ factorObj (kinds k) (ψs k)).prod) =
          ((List.finRange m).map fun k ↦
            factorObj (kinds k) (ψs k ∘ₗ unitsScaleLin K n (u : K))).prod := by
        rw [map_list_prod, List.map_map]
        congr 1; refine List.map_congr_left fun k _ ↦ hfactorObj_pull _ _ _
      exact (hring_deg u _).symm.trans (congrArg (fun R : CohomologyRing (ZMod p) V ↦ R j) hring)
    simp_rw [hΦ_eq, hpull_Φ]
    exact sum_units_multilinear_dual_eq_zero K hcard hm1 hm2 Φ ψs
  have hsum_inv : ((Fintype.card Kˣ : ℕ) : ZMod p) • ξ = 0 := by
    have hL' : ∑ u : Kˣ, groupCohomology.map (unitsScaleMulAut K u)
        (𝟙 (Rep.trivial (ZMod p) V (ZMod p))) j ξ = ((Fintype.card Kˣ : ℕ) : ZMod p) • ξ := by
      refine (Finset.sum_congr rfl fun u _ ↦ hinv u).trans ?_
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod p)]
    rw [← hL']
    have hstep : ∀ Ls : List (ZMod p × DegTuple (n * d) j),
        ∑ u : Kˣ, groupCohomology.map (unitsScaleMulAut K u)
          (𝟙 (Rep.trivial (ZMod p) V (ZMod p))) j
          (Ls.map fun q ↦ q.1 • ordTerm q.2 j).sum = 0 := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, map_add, map_smul, Finset.sum_add_distrib, ih,
          add_zero, ← Finset.smul_sum, hterm_avg a.2, smul_zero]
    rw [hξ_list]; exact hstep L
  have hunit : ((Fintype.card Kˣ : ℕ) : ZMod p) ≠ 0 := by
    rw [Fintype.card_units, hcard]
    have hd_pos : 0 < d := by
      by_contra h0; have : d = 0 := by omega
      subst this; simp at hj2
    have hpd : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
    intro h0
    have hdvd : p ∣ p ^ d - 1 := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hsub : p ∣ p ^ d - (p ^ d - 1) := Nat.dvd_sub (dvd_pow_self p hd_pos.ne') hdvd
    rw [Nat.sub_sub_self hpd] at hsub
    exact hp.not_dvd_one hsub
  have h1 := congrArg (((Fintype.card Kˣ : ℕ) : ZMod p)⁻¹ • ·) hsum_inv
  rwa [smul_smul, inv_mul_cancel₀ hunit, one_smul, smul_zero] at h1

end BocksteinCupGeneration

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Concrete ground witnesses for `not_pow_sub_one_dvd_of_digitSum_lt` and
`eq_zero_of_units_invariant_elemAbelian` on `𝔽_5` (`\label{prop:sct-ucv-ground}`). -/
theorem ground_unipCohomVanish :
    (¬ (2 ^ 3 - 1 ∣ ∑ r : Fin 3, (fun i : Fin 3 ↦ if i.val < 2 then 1 else 0) r * 2 ^ r.val)) ∧
    (let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
     ∀ (ξ : groupCohomology (Rep.trivial (ZMod 5) (Multiplicative (Fin 1 → ZMod 5)) (ZMod 5)) 3),
       (∀ u : (ZMod 5)ˣ, groupCohomology.map (unitsScaleMulAut (ZMod 5) u)
         (𝟙 (Rep.trivial (ZMod 5) (Multiplicative (Fin 1 → ZMod 5)) (ZMod 5))) 3 ξ = ξ) →
       ξ = 0) := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨not_pow_sub_one_dvd_of_digitSum_lt (p := 2) (d := 3) le_rfl (by omega)
    (fun i : Fin 3 ↦ if i.val < 2 then 1 else 0) (by decide) (by decide),
    fun ξ hinv ↦ eq_zero_of_units_invariant_elemAbelian (p := 5) (d := 1) (ZMod 5)
      (by simp) (by omega) (by omega) ξ hinv⟩

/-- Sharpness at the boundary `m = d * (p - 1)`: over `𝔽_3` (`p = 3, d = 1`), the bilinear form
`(v 0 0) * (v 1 0)` of arity `m = 2 = 1 * (3 - 1)` is nonzero and `𝔽_3ˣ`-invariant
(`\label{prop:sct-ucv-ground}`). -/
theorem sharpness_unipCohomVanish :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ F : MultilinearMap (RingHom.id (ZMod 3)) (fun _ : Fin 2 ↦ (Fin 1 → ZMod 3)) (ZMod 3),
      (∀ (u : (ZMod 3)ˣ) (v : Fin 2 → Fin 1 → ZMod 3),
        F (fun i ↦ (u : ZMod 3) • v i) = F v) ∧ F ≠ 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F : MultilinearMap (RingHom.id (ZMod 3)) (fun _ : Fin 2 ↦ (Fin 1 → ZMod 3)) (ZMod 3) :=
    { toFun := fun v ↦ v 0 0 * v 1 0
      map_update_add' := fun v i x y ↦ by fin_cases i <;> simp [add_mul, mul_add]
      map_update_smul' := fun v i c x ↦ by
        fin_cases i <;> simp [mul_assoc, mul_left_comm] }
  refine ⟨F, fun u v ↦ ?_, fun h0 ↦ ?_⟩
  · change ((u : ZMod 3) * v 0 0) * ((u : ZMod 3) * v 1 0) = v 0 0 * v 1 0
    have hu2 : (u : ZMod 3) * (u : ZMod 3) = 1 := by
      have hne : (u : ZMod 3) ≠ 0 := Units.ne_zero u
      generalize (u : ZMod 3) = x at hne ⊢
      fin_cases x
      · exact absurd rfl hne
      · rfl
      · rfl
    calc ((u : ZMod 3) * v 0 0) * ((u : ZMod 3) * v 1 0)
        = ((u : ZMod 3) * (u : ZMod 3)) * (v 0 0 * v 1 0) := by ring
      _ = v 0 0 * v 1 0 := by rw [hu2, one_mul]
  · have h1 := congrArg (fun M : MultilinearMap (RingHom.id (ZMod 3))
        (fun _ : Fin 2 ↦ (Fin 1 → ZMod 3)) (ZMod 3) ↦
      M (fun _ _ ↦ (1 : ZMod 3))) h0
    simp [F] at h1

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnipCohomVanish
