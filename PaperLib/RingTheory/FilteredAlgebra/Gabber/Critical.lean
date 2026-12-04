/-
Copyright (c) 2026 Formal Papers Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Project
-/
module

public import PaperLib.RingTheory.FilteredAlgebra.Gabber.CaseOne

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Gabber's Critical Slope Theorem

This module completes the weighted-filtration slope analysis for `PaperLib.Gabber.LocalDeformation`:

1. Elementary one-sided Diophantine approximation `exists_rat_above_of_irrational`:
   for any irrational `α > 0` and `ε > 0`, there exist coprime `p, q : ℕ` with `1 ≤ q`
   and `0 < p - q * α < ε`.
2. The gap lemma (`LocalDeformation.gap_lemma_case2`): if every minimal prime of `Ann(GrMod p q)`
   not containing `grS p q` contains all `grGen p q t`, then `I_g ^ L.ℓ` kills `WK`, the
   `s`-saturated filtration bounds every `p'/q' ∈ E L` by `(L.ℓ * p) / (q * L.ℓ + 1)`,
   and hence `sSup (E L) ≤ (L.ℓ * p) / (q * L.ℓ + 1)`.
3. Main theorem `LocalDeformation.exists_critical_slope`: combining `2 ∈ E L`, `L.ℓ ∉ E L`,
   downward closure, openness on the right, `exists_rat_above_of_irrational`, Case 1, and
   Case 2 yields a critical rational slope `p / q > 2` with a homogeneous minimal prime
   `𝔮` of `Ann(GrMod p q)` satisfying `grS p q ∉ 𝔮`, `∃ t, grGen p q t ∉ 𝔮`,
   `1 ≤ Lq`, `Lq * p ≤ L.ℓ`, `length = Lq`, and separability over `κ[T]`.

## References

* O. Gabber, *The integrability of the characteristic variety*, Amer. J. Math. **103**
  (1981), no. 3, 445--468, Theorem I & §II (DOI: `10.2307/2374101`).
-/

public section

namespace PaperLib.Gabber

universe u

/-! ### 1. Elementary One-Sided Diophantine Approximation -/

/-- For any positive irrational `α` and `ε > 0`, there exist coprime naturals `p, q`
with `1 ≤ q` and `0 < p - q * α < ε`. -/
theorem exists_rat_above_of_irrational {α ε : ℝ} (hα_pos : 0 < α)
    (hα_irr : Irrational α) (hε : 0 < ε) :
    ∃ p q : ℕ, 1 ≤ q ∧ Nat.Coprime p q ∧
      (q : ℝ) * α < (p : ℝ) ∧ (p : ℝ) - (q : ℝ) * α < ε := by
  -- Choose `N : ℕ` with `1 / N < ε` and `1 ≤ N`.
  let N : ℕ := ⌈1 / ε⌉₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1N_lt : (1 : ℝ) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : 1 / ε < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp h2
  -- Pigeonhole on fractional parts `{k * α}` for `k ∈ Fin (N + 1)` into `N` buckets.
  let bucket : Fin (N + 1) → Fin N := fun k ↦
    ⟨⌊(N : ℝ) * Int.fract ((k.1 : ℝ) * α)⌋₊, by
      have hf0 : 0 ≤ Int.fract ((k.1 : ℝ) * α) := Int.fract_nonneg _
      have hf1 : Int.fract ((k.1 : ℝ) * α) < 1 := Int.fract_lt_one _
      have hmul : (N : ℝ) * Int.fract ((k.1 : ℝ) * α) < (N : ℝ) := by
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hN_pos.le hf0)).mpr hmul⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨j₀, k₀, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hordered : ∃ j k : Fin (N + 1), j.1 < k.1 ∧ bucket j = bucket k := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j₀, k₀, hlt, heq⟩
    · exact ⟨k₀, j₀, hgt, heq.symm⟩
  obtain ⟨j, k, hjk, hbuk⟩ := hordered
  -- Extract `|q₀ * α - m₀| < 1 / N`.
  let q₀ : ℕ := k.1 - j.1
  have hq₀_pos : 1 ≤ q₀ := by omega
  let m₀ : ℤ := ⌊(k.1 : ℝ) * α⌋ - ⌊(j.1 : ℝ) * α⌋
  have hdiff_eq : (q₀ : ℝ) * α - (m₀ : ℝ) =
      Int.fract ((k.1 : ℝ) * α) - Int.fract ((j.1 : ℝ) * α) := by
    have hkj : (q₀ : ℝ) = (k.1 : ℝ) - (j.1 : ℝ) := by
      dsimp only [q₀]; rw [Nat.cast_sub (le_of_lt hjk)]
    dsimp only [m₀]; push_cast
    rw [Int.fract, Int.fract, hkj]
    ring
  have habs_lt : |(q₀ : ℝ) * α - (m₀ : ℝ)| < 1 / (N : ℝ) := by
    rw [hdiff_eq]
    let b : ℕ := (bucket j).1
    have hbk : (bucket k).1 = b := congrArg Fin.val hbuk.symm
    have hj_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract ((j.1 : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have hj_hi : (N : ℝ) * Int.fract ((j.1 : ℝ) * α) < (b : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hk_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract ((k.1 : ℝ) * α) := by
      rw [← hbk]; exact Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have hk_hi : (N : ℝ) * Int.fract ((k.1 : ℝ) * α) < (b : ℝ) + 1 := by
      rw [← hbk]; exact Nat.lt_floor_add_one _
    rw [abs_lt]
    constructor
    · rw [← neg_div, lt_iff_not_ge]
      intro hge
      have h1 : -(1 : ℝ) ≥ (N : ℝ) * (Int.fract ((k.1 : ℝ) * α) - Int.fract ((j.1 : ℝ) * α)) := by
        have := mul_le_mul_of_nonneg_left hge hN_pos.le
        rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
      linarith
    · rw [lt_div_iff₀ hN_pos]
      linarith
  -- Helper: reducing `(p₁, q₁)` by `gcd` preserves `1 ≤ q` and `0 < p - q * α < ε`.
  have hreduce : ∀ (p₁ q₁ : ℕ), 1 ≤ q₁ → (q₁ : ℝ) * α < (p₁ : ℝ) →
      (p₁ : ℝ) - (q₁ : ℝ) * α < ε →
      ∃ p q : ℕ, 1 ≤ q ∧ Nat.Coprime p q ∧
        (q : ℝ) * α < (p : ℝ) ∧ (p : ℝ) - (q : ℝ) * α < ε := by
    intro p₁ q₁ hq₁ hlt hgap
    let g := Nat.gcd p₁ q₁
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p₁ (by omega)
    let p := p₁ / g
    let q := q₁ / g
    have hp_mul : g * p = p₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁ q₁)
    have hq_mul : g * q = q₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁ q₁)
    have hq_pos : 1 ≤ q := by
      have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq_mul; omega
      exact Nat.one_le_iff_ne_zero.mpr hq_ne
    have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
    have hg_R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hg_Rpos : (0 : ℝ) < (g : ℝ) := by linarith
    have hp_R : (g : ℝ) * (p : ℝ) = (p₁ : ℝ) := by exact_mod_cast hp_mul
    have hq_R : (g : ℝ) * (q : ℝ) = (q₁ : ℝ) := by exact_mod_cast hq_mul
    have hscaled : (g : ℝ) * ((p : ℝ) - (q : ℝ) * α) = (p₁ : ℝ) - (q₁ : ℝ) * α := by
      rw [mul_sub, ← mul_assoc, hp_R, hq_R]
    have hpos : 0 < (p : ℝ) - (q : ℝ) * α := by nlinarith
    refine ⟨p, q, hq_pos, hcop, by linarith, ?_⟩
    have : (p : ℝ) - (q : ℝ) * α ≤ (g : ℝ) * ((p : ℝ) - (q : ℝ) * α) :=
      le_mul_of_one_le_left hpos.le hg_R
    linarith
  have hne0 : (q₀ : ℝ) * α - (m₀ : ℝ) ≠ 0 := by
    intro h0
    have hq₀R : ((q₀ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show q₀ ≠ 0 by omega)
    have hα_rat : α = (m₀ : ℝ) / ((q₀ : ℤ) : ℝ) := by
      rw [eq_div_iff hq₀R]; push_cast; linarith
    exact (irrational_iff_ne_rational α).mp hα_irr m₀ q₀ (by exact_mod_cast (show q₀ ≠ 0 by omega))
      hα_rat
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · -- Case A: `q₀ * α < m₀`, so `0 < m₀ - q₀ * α < 1 / N < ε`.
    have hgap : (m₀ : ℝ) - (q₀ : ℝ) * α < 1 / (N : ℝ) := by
      rw [abs_lt] at habs_lt; linarith
    have hm₀_pos : (0 : ℤ) < m₀ := by
      have hqα : (0 : ℝ) < (q₀ : ℝ) * α := mul_pos (by exact_mod_cast hq₀_pos) hα_pos
      have : (0 : ℝ) < (m₀ : ℝ) := by linarith
      exact_mod_cast this
    let p₀ : ℕ := m₀.toNat
    have hp₀_eq : (p₀ : ℝ) = (m₀ : ℝ) := by
      have : (p₀ : ℤ) = m₀ := Int.toNat_of_nonneg hm₀_pos.le
      exact_mod_cast this
    exact hreduce p₀ q₀ hq₀_pos (by linarith) (by linarith)
  · -- Case B: `m₀ < q₀ * α`. Let `η = q₀ * α - m₀ ∈ (0, 1 / N)` and `t = ⌊1 / η⌋₊ ≥ 1`.
    let η : ℝ := (q₀ : ℝ) * α - (m₀ : ℝ)
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    have hη_lt : η < 1 / (N : ℝ) := by
      rw [abs_lt] at habs_lt; dsimp only [η]; linarith
    have h1N_le1 : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      have : 1 ≤ N := by dsimp only [N]; omega
      exact_mod_cast this
    have hη_lt1 : η < 1 := lt_of_lt_of_le hη_lt h1N_le1
    let t : ℕ := ⌊1 / η⌋₊
    have ht_pos : 1 ≤ t := Nat.le_floor (by exact_mod_cast (one_le_div hη_pos).mpr hη_lt1.le)
    have ht_le : (t : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
    have ht_gt : 1 / η < (t : ℝ) + 1 := Nat.lt_floor_add_one (1 / η)
    have htη_le : (t : ℝ) * η ≤ 1 := (le_div_iff₀ hη_pos).mp ht_le
    have htη_gt : 1 < ((t : ℝ) + 1) * η := (div_lt_iff₀ hη_pos).mp ht_gt
    let q₁ : ℕ := t * q₀
    have hq₁_pos : 1 ≤ q₁ := Nat.mul_pos ht_pos hq₀_pos
    let p₁_int : ℤ := (t : ℤ) * m₀ + 1
    have hdiff1 : (p₁_int : ℝ) - (q₁ : ℝ) * α = 1 - (t : ℝ) * η := by
      dsimp only [p₁_int, q₁, η]; push_cast; ring
    have hne1 : (p₁_int : ℝ) - (q₁ : ℝ) * α ≠ 0 := by
      intro h0
      have hq₁R : ((q₁ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show q₁ ≠ 0 by omega)
      have hα_rat : α = (p₁_int : ℝ) / ((q₁ : ℤ) : ℝ) := by
        rw [eq_div_iff hq₁R]; push_cast; linarith
      exact (irrational_iff_ne_rational α).mp hα_irr p₁_int q₁
        (by exact_mod_cast (show q₁ ≠ 0 by omega)) hα_rat
    have hpos1 : 0 < (p₁_int : ℝ) - (q₁ : ℝ) * α := by
      have hge0 : 0 ≤ (p₁_int : ℝ) - (q₁ : ℝ) * α := by linarith
      exact lt_of_le_of_ne hge0 (Ne.symm hne1)
    have hgap1 : (p₁_int : ℝ) - (q₁ : ℝ) * α < ε := by linarith
    have hp₁_pos : (0 : ℤ) < p₁_int := by
      have hqα : (0 : ℝ) < (q₁ : ℝ) * α := mul_pos (by exact_mod_cast hq₁_pos) hα_pos
      have : (0 : ℝ) < (p₁_int : ℝ) := by linarith
      exact_mod_cast this
    let p₁ : ℕ := p₁_int.toNat
    have hp₁_eq : (p₁ : ℝ) = (p₁_int : ℝ) := by
      have : (p₁ : ℤ) = p₁_int := Int.toNat_of_nonneg hp₁_pos.le
      exact_mod_cast this
    exact hreduce p₁ q₁ hq₁_pos (by linarith) (by linarith)


namespace LocalDeformation

variable (L : LocalDeformation.{u})

private lemma qlt' {p q : ℕ} (hpq : 2 * q < p) : q < p := by omega

/-! ### 3. Case 2: The Gap Lemma via the `s`-Saturated Filtration -/

/-- For `n ≥ 1`, every element of `I1Pow n` is a finite sum of `n`-fold products from `I_1`. -/
private theorem mem_I1Pow_closure_prod' {n : ℕ} (hn : 1 ≤ n) {x : L.R} (hx : x ∈ L.I1Pow n) :
    x ∈ AddSubmonoid.closure { r : L.R | ∃ f : Fin n → L.R,
      (∀ i, L.ρ (f i) = 0) ∧ r = (List.ofFn f).prod } := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [L.I1Pow_one] at hx
      exact AddSubmonoid.subset_closure ⟨fun _ ↦ x, fun _ ↦ L.mem_I1_iff.mp hx, by simp⟩
    | succ m =>
      rw [L.I1Pow_succ] at hx
      refine Submodule.mul_induction_on
        (C := fun w ↦ w ∈ AddSubmonoid.closure { r : L.R | ∃ f : Fin (m + 2) → L.R,
          (∀ i, L.ρ (f i) = 0) ∧ r = (List.ofFn f).prod }) hx ?_
        (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      intro a ha b hb
      have ha' := ih (by omega) ha
      refine AddSubmonoid.closure_induction (motive := fun a _ ↦
        a * b ∈ AddSubmonoid.closure { r : L.R | ∃ f : Fin (m + 2) → L.R,
          (∀ i, L.ρ (f i) = 0) ∧ r = (List.ofFn f).prod }) ?_ ?_ ?_ ha'
      · rintro _ ⟨f, hf, rfl⟩
        refine AddSubmonoid.subset_closure ⟨Fin.snoc f b, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa [Fin.snoc_last] using L.mem_I1_iff.mp hb
          · simpa [Fin.snoc_castSucc] using hf j
        · conv_rhs => rw [List.ofFn_succ', Fin.snoc_last, List.prod_concat]
          congr 1
          exact congrArg List.prod
            (congrArg List.ofFn (funext fun j ↦ by simp [Fin.snoc_castSucc]))
      · simp
      · intro u v _ _ hu hv; rw [add_mul]; exact add_mem hu hv

/-- Steps 1-3 of Case 2: if every minimal prime `𝔮` of `Ann(GrMod p q)` not containing `grS p q`
contains every `grGen p q t`, then a uniform power `grS ^ k0` kills every `L.ℓ`-fold `grGen`
product on `GrMod p q`. -/
private theorem exists_grS_pow_kill_grGen_prod {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    (∀ 𝔮 ∈ (Module.annihilator (L.GrRing p q) (L.GrMod p q)).minimalPrimes,
      L.grS p q ∉ 𝔮 → ∀ t : Fin L.numGen, L.grGen p q t ∈ 𝔮) →
    ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ (f : Fin L.ℓ → Fin L.numGen) (z : L.GrMod p q),
      (L.grS p q ^ k0 * ∏ i : Fin L.ℓ, L.grGen p q (f i)) • z = 0 := by
  classical
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq (qlt' hpq)
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
  let _ : Module (L.RK p q hq hpq) (L.WK p q hq (qlt' hpq)) := L.moduleRKWK p q hq hpq
  have _ : IsScalarTower L.RatFuncK (L.RK p q hq hpq) (L.WK p q hq (qlt' hpq)) :=
    L.isScalarTower_RK_WK p q hq hpq
  dsimp only
  intro hall
  obtain ⟨hfinWK, hdimWK⟩ := L.finite_and_finrank_WK_le (p := p) (q := q) hq (qlt' hpq)
  let J := Module.annihilator (L.GrRing p q) (L.GrMod p q)
  let J_K := Module.annihilator (L.RK p q hq hpq) (L.WK p q hq (qlt' hpq))
  -- Step 1: Every `toRK (grGen p q t)` belongs to `J_K.radical`.
  have hgen_rad : ∀ t : Fin L.numGen, L.toRK p q hq hpq (L.grGen p q t) ∈ J_K.radical := by
    intro t
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro 𝔪 h𝔪
    let 𝔮 : Ideal (L.GrRing p q) := 𝔪.comap (L.toRK p q hq hpq)
    have h𝔮_prime : 𝔮.IsPrime := Ideal.IsPrime.comap (L.toRK p q hq hpq) (hK := h𝔪.1.1)
    have hdisj :
        Disjoint (L.polySubmonoid p q hq hpq : Set (L.GrRing p q)) (𝔮 : Set (L.GrRing p q)) := by
      rw [Set.disjoint_left]
      intro s hs hmem
      have hunit : IsUnit (L.toRK p q hq hpq s) :=
        IsLocalization.map_units (L.RK p q hq hpq) ⟨s, hs⟩
      exact h𝔪.1.1.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 hmem hunit)
    have hJle : J ≤ 𝔮 := by
      intro r hr
      change L.toRK p q hq hpq r ∈ 𝔪
      refine h𝔪.1.2 (Module.mem_annihilator.mpr fun w ↦ ?_)
      induction w using LocalizedModule.induction_on with
      | h m s =>
        change L.mulEndRKHom p q hq hpq (L.toRK p q hq hpq r) (LocalizedModule.mk m s) = 0
        rw [L.mulEndRKHom_toRK_mk, Module.mem_annihilator.mp hr m,
          LocalizedModule.zero_mk]
    have h𝔮_min : 𝔮 ∈ J.minimalPrimes := by
      refine ⟨⟨h𝔮_prime, hJle⟩, fun 𝔭 ⟨h𝔭_prime, hJle𝔭⟩ h𝔭le𝔮 ↦ ?_⟩
      have hdisj_p :
          Disjoint (L.polySubmonoid p q hq hpq : Set (L.GrRing p q)) (𝔭 : Set (L.GrRing p q)) :=
        Set.disjoint_of_subset_right h𝔭le𝔮 hdisj
      let 𝔪' : Ideal (L.RK p q hq hpq) := 𝔭.map (L.toRK p q hq hpq)
      have h𝔪'_prime : 𝔪'.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint (L.polySubmonoid p q hq hpq) (L.RK p q hq hpq) 𝔭
          h𝔭_prime hdisj_p
      have hJK_le_m' : J_K ≤ 𝔪' := by
        intro a ha
        obtain ⟨r, s, rfl⟩ : ∃ r s, Localization.mk r s = a :=
          Localization.induction_on a fun z ↦ ⟨z.1, z.2, rfl⟩
        have hr_wk : ∀ m : L.GrMod p q, LocalizedModule.mk (r • m)
            (1 : nonZeroDivisors (Polynomial L.κ)) = 0 := fun m ↦ by
          have h0 : Localization.mk r s • LocalizedModule.mk m
              (1 : nonZeroDivisors (Polynomial L.κ)) = 0 := Module.mem_annihilator.mp ha _
          have h1 : L.toRK p q hq hpq s.1 • (Localization.mk r s •
              LocalizedModule.mk m (1 : nonZeroDivisors (Polynomial L.κ))) = 0 := by
            rw [h0, smul_zero]
          rw [smul_smul] at h1
          have hs_mul : L.toRK p q hq hpq s.1 * Localization.mk r s = L.toRK p q hq hpq r := by
            change Localization.mk s.1 1 * Localization.mk r s = Localization.mk r 1
            rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
            exact ⟨1, by simp [mul_comm]⟩
          rw [hs_mul] at h1
          change L.mulEndRKHom p q hq hpq (L.toRK p q hq hpq r) (LocalizedModule.mk m 1) = 0 at h1
          rw [L.mulEndRKHom_toRK_mk] at h1
          exact h1
        have _ : Module.Finite (L.GrRing p q) (L.GrMod p q) := L.moduleFinite_grMod p q
        obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := L.GrRing p q) (M := L.GrMod p q)
        have hkill_gen : ∀ z ∈ S, ∃ P : nonZeroDivisors (Polynomial L.κ),
            L.polyToGrRing p q hq (qlt' hpq) P.1 • (r • z) = 0 := fun z _ ↦ by
          have h0 := hr_wk z
          rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
          obtain ⟨P, hP⟩ := h0
          simp only [one_smul, smul_zero, Submonoid.smul_def] at hP
          change L.polyToGrRing p q hq (qlt' hpq) P.1 • (r • z) = 0 at hP
          exact ⟨P, hP⟩
        choose P hP using hkill_gen
        let Pprod : nonZeroDivisors (Polynomial L.κ) := ∏ z ∈ S.attach, P z.1 z.2
        have hPr_ann : L.polyToGrRing p q hq (qlt' hpq) Pprod.1 * r ∈ J := by
          rw [Module.mem_annihilator]
          intro m
          have hm : m ∈ Submodule.span (L.GrRing p q) (S : Set (L.GrMod p q)) := by rw [hS]; trivial
          refine Submodule.span_induction
            (p := fun m _ ↦ (L.polyToGrRing p q hq (qlt' hpq) Pprod.1 * r) • m = 0)
            ?_ ?_ ?_ ?_ hm
          · intro z hz
            obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun x : {x // x ∈ S} ↦ P x.1 x.2)
              (Finset.mem_attach S ⟨z, hz⟩)
            dsimp only [Pprod]
            rw [hQ, Submonoid.coe_mul, map_mul, mul_comm (L.polyToGrRing _ _ _ _ (P z hz).1),
              mul_assoc, mul_smul, mul_smul, hP z hz, smul_zero]
          · exact smul_zero _
          · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
          · intro a x _ hx; rw [smul_smul, mul_comm _ a, ← smul_smul, hx, smul_zero]
        have hr_mem : r ∈ 𝔭 := (h𝔭_prime.mem_or_mem (hJle𝔭 hPr_ann)).resolve_left (fun hPm ↦
          Set.disjoint_left.mp hdisj_p ⟨Pprod.1, Pprod.2, rfl⟩ hPm)
        have : Localization.mk r s = L.toRK p q hq hpq r * Localization.mk 1 s := by
          change Localization.mk r s = Localization.mk r 1 * Localization.mk 1 s
          rw [Localization.mk_mul, mul_one, one_mul]
        rw [this]
        exact 𝔪'.mul_mem_right _ (Ideal.mem_map_of_mem _ hr_mem)
      have hm'_le_m : 𝔪' ≤ 𝔪 := Ideal.map_le_iff_le_comap.mpr h𝔭le𝔮
      have heq_m : 𝔪' = 𝔪 := le_antisymm hm'_le_m (h𝔪.2 ⟨h𝔪'_prime, hJK_le_m'⟩ hm'_le_m)
      have hcomap_p : 𝔪'.comap (L.toRK p q hq hpq) = 𝔭 :=
        IsLocalization.under_map_of_isPrime_disjoint (L.polySubmonoid p q hq hpq) (L.RK p q hq hpq)
          h𝔭_prime hdisj_p
      rw [← hcomap_p, heq_m]
    have hgrS_not : L.grS p q ∉ 𝔮 := fun hmem ↦
      Set.disjoint_left.mp hdisj
        ⟨Polynomial.X, mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero,
          L.polyToGrRing_X p q hq (by omega)⟩ hmem
    exact hall 𝔮 h𝔮_min hgrS_not t
  -- Step 2: `I_g ^ L.ℓ • WK = 0` by descending `RatFuncK`-dimension of `I_g ^ n • ⊤`.
  let Ig : Ideal (L.RK p q hq hpq) :=
    Ideal.span (Set.range fun t : Fin L.numGen ↦ L.toRK p q hq hpq (L.grGen p q t))
  have hIg_nil : ∃ N : ℕ, Ig ^ N ≤ J_K := by
    have hpow : ∀ t : Fin L.numGen, ∃ n : ℕ, L.toRK p q hq hpq (L.grGen p q t) ^ n ∈ J_K :=
      fun t ↦ Ideal.mem_radical_iff.mp (hgen_rad t)
    choose n hn using hpow
    let N := (∑ t : Fin L.numGen, n t) + 1
    refine ⟨N, ?_⟩
    -- Show `Ig ^ N ≤ J_K` by checking every `N`-fold product has some `t` appearing `≥ n t` times.
    have hprod_mem : ∀ (k : ℕ) (f : Fin k → Fin L.numGen), N ≤ k →
        (∏ i : Fin k, L.toRK p q hq hpq (L.grGen p q (f i))) ∈ J_K := by
      intro k f hk
      have hex_t : ∃ t : Fin L.numGen, n t ≤ (Finset.univ.filter fun i ↦ f i = t).card := by
        by_contra hlt
        push Not at hlt
        have hsum_lt : ∑ t : Fin L.numGen, (Finset.univ.filter fun i ↦ f i = t).card ≤
            ∑ t : Fin L.numGen, n t :=
          Finset.sum_le_sum fun t _ ↦ Nat.le_of_lt (hlt t)
        have hpart : ∑ t : Fin L.numGen, (Finset.univ.filter fun i ↦ f i = t).card = k := by
          rw [← Finset.card_biUnion (by
            intro a _ b _ hab
            exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2))]
          have : Finset.univ.biUnion (fun t : Fin L.numGen ↦ Finset.univ.filter fun i ↦ f i = t) =
              Finset.univ := by
            ext i; simp
          rw [this, Finset.card_univ, Fintype.card_fin]
        dsimp only [N] at hk
        omega
      obtain ⟨t, ht⟩ := hex_t
      let A := Finset.univ.filter fun i : Fin k ↦ f i = t
      have hsplit : ∏ i : Fin k, L.toRK p q hq hpq (L.grGen p q (f i)) =
          (∏ i ∈ A, L.toRK p q hq hpq (L.grGen p q (f i))) *
          (∏ i ∈ Aᶜ, L.toRK p q hq hpq (L.grGen p q (f i))) :=
        (Finset.prod_mul_prod_compl A _).symm
      have hA : ∏ i ∈ A, L.toRK p q hq hpq (L.grGen p q (f i)) =
          L.toRK p q hq hpq (L.grGen p q t) ^ A.card := by
        calc ∏ i ∈ A, L.toRK p q hq hpq (L.grGen p q (f i))
            = ∏ _i ∈ A, L.toRK p q hq hpq (L.grGen p q t) :=
              Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
          _ = L.toRK p q hq hpq (L.grGen p q t) ^ A.card := Finset.prod_const _
      rw [hsplit, hA, ← Nat.sub_add_cancel ht, pow_add, mul_assoc]
      exact J_K.mul_mem_left _ (J_K.mul_mem_right _ (hn t))
    -- Induct on `k` to show `Ig ^ k` lies in the span of `k`-fold generator products.
    have hpow_le : ∀ k : ℕ, Ig ^ k ≤ Ideal.span
        { x | ∃ f : Fin k → Fin L.numGen,
          x = ∏ i : Fin k, L.toRK p q hq hpq (L.grGen p q (f i)) } := by
      intro k; induction k with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
        exact Ideal.subset_span ⟨Fin.elim0, by simp⟩
      | succ k ih =>
        rw [pow_succ, Ideal.mul_le]
        intro a ha b hb
        have ha' := ih ha
        refine Submodule.span_induction (p := fun a _ ↦ a * b ∈ Ideal.span _) ?_ ?_ ?_ ?_ ha'
        · rintro _ ⟨f, rfl⟩
          refine Submodule.span_induction (p := fun b _ ↦
              (∏ i : Fin k, L.toRK p q hq hpq (L.grGen p q (f i))) * b ∈ Ideal.span _)
            ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨t, rfl⟩
            refine Ideal.subset_span ⟨Fin.snoc f t, ?_⟩
            rw [Fin.prod_univ_castSucc, Fin.snoc_last]
            congr 1
            exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.snoc_castSucc]
          · simp
          · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
          · intro c x _ hx; rw [smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc]
            exact Ideal.mul_mem_left _ c hx
        · simp
        · intro x y _ _ hx hy; rw [add_mul]; exact add_mem hx hy
        · intro c x _ hx; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hx
    refine (hpow_le N).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨f, rfl⟩
    exact hprod_mem N f le_rfl
  have hIg_ell_zero :
      Ig ^ L.ℓ • (⊤ : Submodule (L.RK p q hq hpq) (L.WK p q hq (qlt' hpq))) = ⊥ := by
    let V : ℕ → Submodule (L.RK p q hq hpq) (L.WK p q hq (qlt' hpq)) := fun n ↦ Ig ^ n • ⊤
    have hanti : ∀ n, V (n + 1) ≤ V n := fun n ↦ by
      dsimp only [V]; rw [pow_succ', Submodule.mul_smul]
      exact Submodule.smul_le_right
    have hstab : ∀ n, V (n + 1) = V n → V n = ⊥ := by
      intro n hEq
      have hall_eq : ∀ m, V (n + m) = V n := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          dsimp only [V] at ih ⊢
          rw [show n + (m + 1) = (n + m) + 1 by omega, pow_succ', Submodule.mul_smul, ih,
            ← Submodule.mul_smul, ← pow_succ']
          exact hEq
      obtain ⟨N, hN⟩ := hIg_nil
      have hVN : V (n + N) = ⊥ := by
        rw [eq_bot_iff]
        dsimp only [V]
        rw [add_comm n N, pow_add, Submodule.mul_smul]
        refine (Submodule.smul_mono_left hN).trans ?_
        rw [Submodule.smul_le]
        intro a ha w _
        exact (Submodule.mem_bot _).mpr (Module.mem_annihilator.mp ha w)
      rw [← hall_eq N, hVN]
    have hdim_drop : ∀ n, V n = ⊥ ∨
        Module.finrank L.RatFuncK ((V n).restrictScalars L.RatFuncK) + n ≤
          Module.finrank L.RatFuncK (L.WK p q hq (qlt' hpq)) := by
      intro n; induction n with
      | zero =>
        right
        have htop : (V 0).restrictScalars L.RatFuncK = ⊤ := by
          dsimp only [V]; simp
        rw [htop, add_zero, finrank_top]
      | succ n ih =>
        rcases ih with hbot | hle
        · left; exact eq_bot_iff.mpr ((hanti n).trans hbot.le)
        · by_cases hEq : V (n + 1) = V n
          · left; rw [hEq]; exact hstab n hEq
          · right
            have hlt : (V (n + 1)).restrictScalars L.RatFuncK < (V n).restrictScalars L.RatFuncK :=
              lt_of_le_of_ne (hanti n) (fun h ↦ hEq (by ext x; exact SetLike.ext_iff.mp h x))
            have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
            omega
    rcases hdim_drop L.ℓ with hbot | hle
    · exact hbot
    · have hdim0 : Module.finrank L.RatFuncK ((V L.ℓ).restrictScalars L.RatFuncK) = 0 := by
        have hle' : Module.finrank L.RatFuncK ((V L.ℓ).restrictScalars L.RatFuncK) + L.ℓ ≤ L.ℓ :=
          hle.trans hdimWK
        have hle0 : Module.finrank L.RatFuncK ((V L.ℓ).restrictScalars L.RatFuncK) + L.ℓ ≤
            0 + L.ℓ := by rw [zero_add]; exact hle'
        exact Nat.le_zero.mp (Nat.le_of_add_le_add_right hle0)
      have hsub : Subsingleton ((V L.ℓ).restrictScalars L.RatFuncK) :=
        Module.finrank_zero_iff.mp hdim0
      rw [eq_bot_iff]
      intro x hx
      have h0 : (⟨x, hx⟩ : (V L.ℓ).restrictScalars L.RatFuncK) = 0 := Subsingleton.elim _ _
      exact (Submodule.mem_bot _).mpr (congrArg Subtype.val h0)
  -- Step 3: Uniform power `grS ^ k0` kills every `L.ℓ`-fold `grGen` product on `GrMod p q`.
  have _ : Module.Finite (L.GrRing p q) (L.GrMod p q) := L.moduleFinite_grMod p q
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := L.GrRing p q) (M := L.GrMod p q)
  have hpair : ∀ (f : Fin L.ℓ → Fin L.numGen) (z : {x // x ∈ S}),
      ∃ r : ℕ, (L.grS p q ^ r * ∏ i : Fin L.ℓ, L.grGen p q (f i)) • z.1 = 0 := by
    intro f z
    have hmem_Ig : (∏ i : Fin L.ℓ, L.toRK p q hq hpq (L.grGen p q (f i))) ∈ Ig ^ L.ℓ := by
      have hgen_prod : ∀ (k : ℕ) (g : Fin k → Fin L.numGen),
          (∏ i : Fin k, L.toRK p q hq hpq (L.grGen p q (g i))) ∈ Ig ^ k := fun k g ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Fin.prod_univ_castSucc, pow_succ]
          exact Ideal.mul_mem_mul (ih _) (Ideal.subset_span ⟨g (Fin.last k), rfl⟩)
      exact hgen_prod L.ℓ f
    have h0 : (∏ i : Fin L.ℓ, L.toRK p q hq hpq (L.grGen p q (f i))) •
        LocalizedModule.mk z.1 (1 : nonZeroDivisors (Polynomial L.κ)) = 0 := by
      have hmem : (∏ i : Fin L.ℓ, L.toRK p q hq hpq (L.grGen p q (f i))) •
          LocalizedModule.mk z.1 (1 : nonZeroDivisors (Polynomial L.κ)) ∈
          (⊥ : Submodule (L.RK p q hq hpq) (L.WK p q hq (qlt' hpq))) := by
        rw [← hIg_ell_zero]
        exact Submodule.smul_mem_smul hmem_Ig trivial
      exact (Submodule.mem_bot _).mp hmem
    rw [← map_prod] at h0
    change L.mulEndRKHom p q hq hpq (L.toRK p q hq hpq (∏ i, L.grGen p q (f i)))
        (LocalizedModule.mk z.1 1) = 0 at h0
    rw [L.mulEndRKHom_toRK_mk, ← LocalizedModule.zero_mk 1,
      LocalizedModule.mk_eq] at h0
    obtain ⟨P, hP⟩ := h0
    simp only [one_smul, smul_zero, Submonoid.smul_def] at hP
    have hP' : L.polyToGrRing p q hq (qlt' hpq) P.1 •
        ((∏ i : Fin L.ℓ, L.grGen p q (f i)) • z.1) = 0 := hP
    obtain ⟨r, hr⟩ := L.exists_grS_pow_smul_eq_zero_of_poly_smul_eq_zero hq (qlt' hpq)
      (nonZeroDivisors.ne_zero P.2) hP'
    exact ⟨r, by rwa [mul_smul]⟩
  choose r hr using hpair
  let k0 : ℕ := max 1 (Finset.univ.sup fun x : (Fin L.ℓ → Fin L.numGen) × {z // z ∈ S} ↦
    r x.1 x.2)
  refine ⟨k0, le_max_left _ _, fun f z ↦ ?_⟩
  have hz : z ∈ Submodule.span (L.GrRing p q) (S : Set (L.GrMod p q)) := by rw [hS]; trivial
  refine Submodule.span_induction
    (p := fun z _ ↦ (L.grS p q ^ k0 * ∏ i : Fin L.ℓ, L.grGen p q (f i)) • z = 0)
    ?_ ?_ ?_ ?_ hz
  · intro x hx
    have hle : r f ⟨x, hx⟩ ≤ k0 :=
      (Finset.le_sup (f := fun u : (Fin L.ℓ → Fin L.numGen) × {z // z ∈ S} ↦ r u.1 u.2)
        (Finset.mem_univ (f, ⟨x, hx⟩))).trans (le_max_right _ _)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, mul_smul, hr f ⟨x, hx⟩, smul_zero]
  · exact smul_zero _
  · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
  · intro a x _ hx; rw [smul_smul, mul_comm _ a, ← smul_smul, hx, smul_zero]

/-- Case 2 (Gabber's Gap Lemma): if `(p : ℝ) / q ∉ E L` (`1 ≤ q`, `2 * q < p`) and every
minimal prime `𝔮` of `Ann(GrMod p q)` with `grS p q ∉ 𝔮` contains every `grGen p q t`, then
every rational `p' / q' ∈ E L` satisfies `p' * (q * L.ℓ + 1) ≤ q' * L.ℓ * p`. -/
theorem gap_lemma_case2 {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p)
    (hnotE : ((p : ℝ) / (q : ℝ)) ∉ L.E) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    (∀ 𝔮 ∈ (Module.annihilator (L.GrRing p q) (L.GrMod p q)).minimalPrimes,
      L.grS p q ∉ 𝔮 → ∀ t : Fin L.numGen, L.grGen p q t ∈ 𝔮) →
    ∀ (p' q' : ℕ), 1 ≤ q' → ((p' : ℝ) / (q' : ℝ)) ∈ L.E →
      p' * (q * L.ℓ + 1) ≤ q' * L.ℓ * p := by
  classical
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  dsimp only
  intro hall
  obtain ⟨k0, hk0_pos, hkill⟩ := L.exists_grS_pow_kill_grGen_prod hq hpq hall
  -- Step 4: Translate `hkill` to `s^k0 • (I1Pow ℓ • GM p q n) ≤ GM p q (n + p*k0 + q*ℓ + 1)`.
  have hstep_GM : ∀ (n : ℕ) (a : L.R), a ∈ L.I1Pow L.ℓ → ∀ m ∈ L.GM p q n,
      (L.s ^ k0 * a) • m ∈ L.GM p q ((n + p * k0 + q * L.ℓ + 1 : ℕ) : ℤ) := by
    intro n a ha m hm
    have hcl := L.mem_I1Pow_closure_prod' L.ℓ_pos ha
    refine AddSubmonoid.closure_induction
      (motive := fun a _ ↦ (L.s ^ k0 * a) • m ∈ L.GM p q ((n + p * k0 + q * L.ℓ + 1 : ℕ) : ℤ))
      ?_ ?_ ?_ hcl
    · rintro _ ⟨f, hf, rfl⟩
      -- Expand each `f i = (∑ t, c i t * gen t) + s * y i` and prove for `List.ofFn f`.
      have hgen_prod_GM : ∀ (g : Fin L.ℓ → Fin L.numGen) (c : Fin L.ℓ → L.R),
          (L.s ^ k0 * (List.ofFn fun i ↦ c i * L.gen (g i)).prod) • m ∈
            L.GM p q ((n + p * k0 + q * L.ℓ + 1 : ℕ) : ℤ) := by
        intro g c
        -- Compute the image in `GrM p q (p * k0 + q * L.ℓ + n)` and show it is `0`.
        have hfactor_mem : ∀ i : Fin L.ℓ, c i * L.gen (g i) ∈ L.G p q q := fun i ↦ by
          have hc0 : c i ∈ L.G p q 0 := by rw [L.G_of_nonpos p q le_rfl]; trivial
          have hgq : L.gen (g i) ∈ L.G p q q := L.I1_le_G p q (L.gen_mem (g i))
          simpa using L.G_mul_le p q 0 q (Submodule.mul_mem_mul hc0 hgq)
        have hprod_in_G : ∀ (k : ℕ) (h : Fin k → L.R),
            (∀ i, h i ∈ L.G p q q) → (List.ofFn h).prod ∈ L.G p q ((q * k : ℕ) : ℤ) := by
          intro k h hh
          induction k with
          | zero => simp
          | succ k ih =>
            rw [List.ofFn_succ, List.prod_cons]
            have htail := ih (fun i ↦ h i.succ) (fun i ↦ hh i.succ)
            have hmul := L.G_mul_le p q q ((q * k : ℕ) : ℤ) (Submodule.mul_mem_mul (hh 0) htail)
            simpa [Nat.mul_succ, add_comm, Nat.cast_add] using hmul
        have hprod_G : (List.ofFn fun i ↦ c i * L.gen (g i)).prod ∈
            L.G p q ((q * L.ℓ : ℕ) : ℤ) := hprod_in_G L.ℓ _ hfactor_mem
        have hprod_gr : DirectSum.of (L.GrR p q) (q * L.ℓ)
            (L.mkGrR p q (q * L.ℓ) ⟨(List.ofFn fun i ↦ c i * L.gen (g i)).prod, hprod_G⟩) =
            (∏ i : Fin L.ℓ, L.kappaToGrRing (p := p) hq (L.ρ (c i))) *
              (∏ i : Fin L.ℓ, L.grGen p q (g i)) := by
          have hind : ∀ (k : ℕ) (g : Fin k → Fin L.numGen) (c : Fin k → L.R),
              DirectSum.of (L.GrR p q) (q * k)
                (L.mkGrR p q (q * k) ⟨(List.ofFn fun i ↦ c i * L.gen (g i)).prod,
                  hprod_in_G k _ (fun i ↦ by
                    have hc0 : c i ∈ L.G p q 0 := by rw [L.G_of_nonpos p q le_rfl]; trivial
                    simpa using L.G_mul_le p q 0 q
                      (Submodule.mul_mem_mul hc0 (L.I1_le_G p q (L.gen_mem (g i)))))⟩) =
              ∏ i : Fin k, (L.kappaToGrRing (p := p) hq (L.ρ (c i)) * L.grGen p q (g i)) := by
            intro k; induction k with
            | zero =>
              intro g c
              simp only [Nat.mul_zero, List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty,
                Finset.prod_empty]
              rfl
            | succ k ih =>
              intro g c
              rw [Fin.prod_univ_succ, ← ih (fun i ↦ g i.succ) (fun i ↦ c i.succ)]
              rw [L.kappaToGrRing_rho hq, L.grGen_def, L.grRing_of_mul_of, L.grRMul_mk,
                L.grRing_of_mul_of, L.grRMul_mk]
              have hdeg : 0 + q + q * k = q * (k + 1) := by ring
              have hof_r : ∀ {a b : ℕ} (h : a = b) (x : L.GrR p q a),
                  DirectSum.of (L.GrR p q) a x = DirectSum.of (L.GrR p q) b (h ▸ x) := by
                rintro a _ rfl x; rfl
              have hmk_r : ∀ {a b : ℕ} (h : a = b) (r : L.R) (hr : r ∈ L.G p q a),
                  h ▸ L.mkGrR p q a ⟨r, hr⟩ = L.mkGrR p q b ⟨r, h ▸ hr⟩ := by
                rintro a _ rfl r hr; rfl
              rw [hof_r hdeg.symm, hmk_r hdeg.symm]
              congr 2
              apply Subtype.ext
              change (List.ofFn fun i ↦ c i * L.gen (g i)).prod =
                c 0 * L.gen (g 0) * (List.ofFn fun i ↦ c i.succ * L.gen (g i.succ)).prod
              rw [List.ofFn_succ, List.prod_cons]
          rw [hind L.ℓ g c, Finset.prod_mul_distrib]
        have hzero_gr : (L.grS p q ^ k0 * DirectSum.of (L.GrR p q) (q * L.ℓ)
            (L.mkGrR p q (q * L.ℓ) ⟨(List.ofFn fun i ↦ c i * L.gen (g i)).prod, hprod_G⟩)) •
            DirectSum.of (L.GrM p q) n (L.mkGrM p q n ⟨m, hm⟩) = 0 := by
          rw [hprod_gr]
          have hrearr : L.grS p q ^ k0 *
              ((∏ i : Fin L.ℓ, L.kappaToGrRing (p := p) hq (L.ρ (c i))) *
                (∏ i : Fin L.ℓ, L.grGen p q (g i))) =
              (∏ i : Fin L.ℓ, L.kappaToGrRing (p := p) hq (L.ρ (c i))) *
              (L.grS p q ^ k0 * ∏ i : Fin L.ℓ, L.grGen p q (g i)) := by ring
          rw [hrearr, mul_smul, hkill g _, smul_zero]
        rw [L.grS_pow, L.grRing_of_mul_of, L.grRMul_mk, L.grMod_of_smul_of,
          L.grMSmul_mk] at hzero_gr
        have hcomp := congrArg (fun z : L.GrMod p q ↦ z (p * k0 + q * L.ℓ + n)) hzero_gr
        simp only [DirectSum.of_eq_same, DFinsupp.zero_apply] at hcomp
        rw [L.mkGrM_eq_zero_iff] at hcomp
        exact L.GM_antitone p q (by push_cast; omega) hcomp
      -- Induct on `k` to expand `(List.ofFn f).prod` into terms with all `gen` or at least one `s`.
      -- Use the closure directly on `S_ok`!
      let S_ok : Set L.R :=
        { r | r ∈ L.G p q ((q * L.ℓ + 1 : ℕ) : ℤ) ∨
          ∃ (g : Fin L.ℓ → Fin L.numGen) (c : Fin L.ℓ → L.R),
            r = (List.ofFn fun i ↦ c i * L.gen (g i)).prod }
      have hmem_cl : (List.ofFn f).prod ∈ AddSubmonoid.closure S_ok := by
        have hgeneral : ∀ (k : ℕ) (f : Fin k → L.R), (∀ i, L.ρ (f i) = 0) →
            (List.ofFn f).prod ∈ AddSubmonoid.closure
              { r | r ∈ L.G p q ((q * k + 1 : ℕ) : ℤ) ∨
                ∃ (g : Fin k → Fin L.numGen) (c : Fin k → L.R),
                  r = (List.ofFn fun i ↦ c i * L.gen (g i)).prod } := by
          intro k f hf; induction k with
          | zero =>
            exact AddSubmonoid.subset_closure (Or.inr ⟨Fin.elim0, Fin.elim0, by simp⟩)
          | succ k ih =>
            obtain ⟨c0, y0, hf0⟩ := L.gen_span (f 0) (hf 0)
            have htail_mem := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
            rw [List.ofFn_succ, List.prod_cons, hf0, add_mul, Finset.sum_mul]
            refine add_mem ?_ ?_
            · refine sum_mem fun t _ ↦ ?_
              refine AddSubmonoid.closure_induction
                (motive := fun u _ ↦ (c0 t * L.gen t) * u ∈ AddSubmonoid.closure _)
                ?_ ?_ ?_ htail_mem
              · rintro u (huG | ⟨g, c, rfl⟩)
                · refine AddSubmonoid.subset_closure (Or.inl ?_)
                  have hct : c0 t * L.gen t ∈ L.G p q q := by
                    have hc0 : c0 t ∈ L.G p q 0 := by rw [L.G_of_nonpos p q le_rfl]; trivial
                    simpa using L.G_mul_le p q 0 q
                      (Submodule.mul_mem_mul hc0 (L.I1_le_G p q (L.gen_mem t)))
                  exact L.G_antitone p q (by push_cast; ring_nf; omega)
                    (L.G_mul_le p q q _ (Submodule.mul_mem_mul hct huG))
                · refine AddSubmonoid.subset_closure
                    (Or.inr ⟨Fin.cons t g, Fin.cons (c0 t) c, ?_⟩)
                  rw [List.ofFn_succ]; simp
              · simp
              · intro x y _ _ hx hy; rw [mul_add (c0 t * L.gen t) x y]; exact add_mem hx hy
            · refine AddSubmonoid.subset_closure (Or.inl ?_)
              have hsy : L.s * y0 ∈ L.G p q p := by
                have hy0 : y0 ∈ L.G p q 0 := by rw [L.G_of_nonpos p q le_rfl]; trivial
                have hs : L.s ∈ L.G p q p := by simpa using L.s_pow_mem_G p q 1
                simpa using L.G_mul_le p q p 0 (Submodule.mul_mem_mul hs hy0)
              have htailG : (List.ofFn fun i : Fin k ↦ f i.succ).prod ∈
                  L.G p q ((q * k : ℕ) : ℤ) := by
                have h1 : ∀ (m : ℕ) (h : Fin m → L.R), (∀ i, L.ρ (h i) = 0) →
                    (List.ofFn h).prod ∈ L.G p q ((q * m : ℕ) : ℤ) := fun m h hh ↦ by
                  induction m with
                  | zero => simp
                  | succ m ihm =>
                    rw [List.ofFn_succ, List.prod_cons]
                    have := L.G_mul_le p q q ((q * m : ℕ) : ℤ)
                      (Submodule.mul_mem_mul (L.I1_le_G p q (hh 0)) (ihm _ (fun i ↦ hh i.succ)))
                    exact L.G_antitone p q (by push_cast; ring_nf; omega) this
                exact h1 k _ (fun i ↦ hf i.succ)
              exact L.G_antitone p q (by push_cast; ring_nf; omega)
                (L.G_mul_le p q p _ (Submodule.mul_mem_mul hsy htailG))
        exact hgeneral L.ℓ f hf
      refine AddSubmonoid.closure_induction
        (motive := fun r _ ↦ (L.s ^ k0 * r) • m ∈ L.GM p q ((n + p * k0 + q * L.ℓ + 1 : ℕ) : ℤ))
        ?_ ?_ ?_ hmem_cl
      · rintro r (hrG | ⟨g, c, rfl⟩)
        · have h1 := L.G_mul_le p q _ _ (Submodule.mul_mem_mul (L.s_pow_mem_G p q k0) hrG)
          have h2 := L.smul_mem_GM p q h1 hm
          exact L.GM_antitone p q (by push_cast; omega) h2
        · exact hgen_prod_GM g c
      · simp
      · intro x y _ _ hx hy; rw [mul_add, add_smul]; exact add_mem hx hy
    · simp
    · intro x y _ _ hx hy; rw [mul_add, add_smul]; exact add_mem hx hy
  -- Step 5: Define the `s`-saturated filtration `F : ℤ → Submodule L.R L.M`.
  let F : ℤ → Submodule L.R L.M := fun d ↦
    { carrier := { m | ∃ r : ℕ, L.s ^ r • m ∈ L.GM p q (d + (r * p : ℕ)) }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨r₁, hx⟩ ⟨r₂, hy⟩
        refine ⟨r₁ + r₂, ?_⟩
        rw [smul_add]
        refine add_mem ?_ ?_
        · rw [add_comm r₁ r₂, pow_add, mul_smul]
          have h1 := L.smul_mem_GM p q (L.s_pow_mem_G p q r₂) hx
          exact L.GM_antitone p q (by push_cast; ring_nf; omega) h1
        · rw [pow_add, mul_smul]
          have h2 := L.smul_mem_GM p q (L.s_pow_mem_G p q r₁) hy
          exact L.GM_antitone p q (by push_cast; ring_nf; omega) h2
      smul_mem' := by
        rintro a x ⟨r, hx⟩
        refine ⟨r, ?_⟩
        rw [smul_smul, L.s_pow_central r a, ← smul_smul]
        have ha : a ∈ L.G p q 0 := by rw [L.G_of_nonpos p q le_rfl]; trivial
        simpa using L.smul_mem_GM p q ha hx }
  have hF_anti : ∀ {d₁ d₂ : ℤ}, d₁ ≤ d₂ → F d₂ ≤ F d₁ := fun hd _ ⟨r, hr⟩ ↦
    ⟨r, L.GM_antitone p q (by omega) hr⟩
  have hF_s : ∀ (d : ℤ) (j : ℕ) (m : L.M), m ∈ F d → L.s ^ j • m ∈ F (d + (j * p : ℕ)) := by
    rintro d j m ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [smul_smul, ← pow_add, add_comm r j, pow_add, mul_smul]
    have h1 := L.smul_mem_GM p q (L.s_pow_mem_G p q j) hr
    exact L.GM_antitone p q (by push_cast; ring_nf; omega) h1
  have hF_I1 : ∀ (d : ℤ) (i : ℕ), L.I1Pow i • F d ≤ F (d + (i * q : ℕ)) := by
    intro d i; induction i with
    | zero =>
      intro w hw
      refine Submodule.smul_induction_on (p := fun w ↦ w ∈ F (d + (0 * q : ℕ))) hw ?_
        (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      intro a _ m hm; simpa using (F d).smul_mem a hm
    | succ i ih =>
      rw [show i + 1 = 1 + i by omega, ← L.I1Pow_mul_I1Pow, L.I1Pow_one, Submodule.mul_smul]
      intro w hw
      refine Submodule.smul_induction_on (p := fun w ↦ w ∈ F (d + ((1 + i) * q : ℕ))) hw ?_
        (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      intro a ha m hm
      obtain ⟨r, hr⟩ := ih hm
      refine ⟨r, ?_⟩
      rw [smul_smul, L.s_pow_central r a, ← smul_smul]
      have h1 := L.smul_mem_GM p q (L.I1_le_G p q ha) hr
      exact L.GM_antitone p q (by push_cast; ring_nf; omega) h1
  have hF_ell : ∀ (d : ℤ), 0 ≤ d → L.I1Pow L.ℓ • F d ≤ F (d + (q * L.ℓ + 1 : ℕ)) := by
    intro d hd w hw
    refine Submodule.smul_induction_on (p := fun w ↦ w ∈ F (d + (q * L.ℓ + 1 : ℕ))) hw ?_
      (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    intro a ha m ⟨r, hr⟩
    refine ⟨r + k0, ?_⟩
    have hnn : 0 ≤ d + (r * p : ℕ) := by omega
    let n : ℕ := (d + (r * p : ℕ)).toNat
    have hn_eq : (n : ℤ) = d + (r * p : ℕ) := Int.toNat_of_nonneg hnn
    rw [← hn_eq] at hr
    have hsm : L.s ^ (r + k0) • (a • m) = (L.s ^ k0 * a) • (L.s ^ r • m) := by
      rw [add_comm r k0, pow_add, mul_smul, mul_smul]
      congr 1
      rw [smul_smul, L.s_pow_central r a, ← smul_smul]
    rw [hsm]
    have hmem := hstep_GM n a ha (L.s ^ r • m) hr
    exact L.GM_antitone p q (by push_cast at hmem ⊢; ring_nf; omega) hmem
  have hF_I1_t : ∀ (d : ℤ), 0 ≤ d → ∀ (t : ℕ),
      L.I1Pow (t * L.ℓ) • F d ≤ F (d + (t * (q * L.ℓ + 1) : ℕ)) := by
    intro d hd t; induction t with
    | zero =>
      intro w hw
      refine Submodule.smul_induction_on (p := fun w ↦ w ∈ F (d + (0 * (q * L.ℓ + 1) : ℕ))) hw ?_
        (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      intro a _ m hm; simpa using (F d).smul_mem a hm
    | succ t ih =>
      rw [Nat.succ_mul, ← L.I1Pow_mul_I1Pow, Submodule.mul_smul]
      refine (Submodule.smul_mono le_rfl (hF_ell d hd)).trans ?_
      have h1 := ih
      have h2 : L.I1Pow (t * L.ℓ) • F (d + (q * L.ℓ + 1 : ℕ)) ≤
          F ((d + (q * L.ℓ + 1 : ℕ)) + (t * (q * L.ℓ + 1) : ℕ)) := by
        clear ih h1
        induction t with
        | zero =>
          intro w hw
          refine Submodule.smul_induction_on (p := fun w ↦ w ∈ F _) hw ?_
            (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
          intro a _ m hm; simpa using (F _).smul_mem a hm
        | succ t iht =>
          rw [Nat.succ_mul, ← L.I1Pow_mul_I1Pow, Submodule.mul_smul]
          refine (Submodule.smul_mono le_rfl (hF_ell _ (by omega))).trans ?_
          refine (Submodule.smul_mono le_rfl (hF_anti (le_refl _))).trans ?_
          -- Induct via `F d' ≤ F d'` cleanly using `t` induction directly below.
          exact le_trans (by
            have hstep' : ∀ (d' : ℤ), 0 ≤ d' → L.I1Pow (t * L.ℓ) • F d' ≤
                F (d' + (t * (q * L.ℓ + 1) : ℕ)) := by
              clear iht; intro d' hd'; induction t generalizing d' with
              | zero =>
                intro w hw
                refine Submodule.smul_induction_on (p := fun w ↦ w ∈ F _) hw ?_
                  (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
                intro a _ m hm; simpa using (F _).smul_mem a hm
              | succ s ihs =>
                rw [Nat.succ_mul, ← L.I1Pow_mul_I1Pow, Submodule.mul_smul]
                refine (Submodule.smul_mono le_rfl (hF_ell d' hd')).trans ?_
                exact (ihs _ (by omega)).trans (hF_anti (by push_cast; ring_nf; omega))
            exact hstep' _ (by omega)) (hF_anti (by push_cast; ring_nf; omega))
      exact h2.trans (hF_anti (by push_cast; ring_nf; omega))
  -- Step 6: Prove `p' * (q * L.ℓ + 1) ≤ q' * L.ℓ * p` by contradiction!
  intro p' q' hq' hp'q'
  by_contra hlt_not
  have hgt : q' * L.ℓ * p < p' * (q * L.ℓ + 1) := Nat.lt_of_not_ge hlt_not
  have hp'_pos : 1 ≤ p' := by
    rcases Nat.eq_zero_or_pos p' with rfl | hp'pos
    · simp at hgt
    · exact hp'pos
  obtain ⟨k, hk_pos, hle_sk⟩ := (L.rat_mem_E_iff hp'_pos hq').mp hp'q'
  -- Iterate `s^k • GM_{p', q'}(d) ≤ GM_{p', q'}(d + p' * k + 1)` `N = p'` times!
  let N : ℕ := p'
  have hiter : ∀ m : ℕ, L.sPowSubmodule (m * k) ≤ L.GM p' q' ((m * (p' * k + 1) : ℕ) : ℤ) := by
    intro m; induction m with
    | zero =>
      intro w _; rw [zero_mul, Nat.cast_zero, L.GM_of_nonpos p' q' le_rfl]; trivial
    | succ m ih =>
      rintro _ ⟨x, rfl⟩
      rw [show (m + 1) * k = k + m * k by ring, pow_add, mul_smul]
      have hx : L.s ^ (m * k) • x ∈ L.GM p' q' ((m * (p' * k + 1) : ℕ) : ℤ) := ih ⟨x, rfl⟩
      have h1 := L.s_pow_smul_mem_GM_of_le hle_sk hx
      exact L.GM_antitone p' q' (by push_cast; ring_nf; omega) h1
  -- Show `GM_{p', q'}(N * (p' * k + 1)) ≤ F (N * k * p + 1)`.
  have hGM'_le_F : L.GM p' q' ((N * (p' * k + 1) : ℕ) : ℤ) ≤ F ((N * k * p + 1 : ℕ) : ℤ) := by
    intro w hw
    refine Submodule.smul_induction_on (p := fun w ↦ w ∈ F ((N * k * p + 1 : ℕ) : ℤ)) hw ?_
      (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    intro r hr m _
    have hpos_N : (0 : ℤ) < ((N * (p' * k + 1) : ℕ) : ℤ) := by
      have : 0 < N * (p' * k + 1) := Nat.mul_pos hp'_pos (by omega)
      exact_mod_cast this
    refine L.G_induction p' q' (P := fun r ↦ r • m ∈ F ((N * k * p + 1 : ℕ) : ℤ))
      hr hpos_N ?_ (by simp) (fun _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂)
    intro i j hij x hx
    refine Submodule.mul_induction_on
      (C := fun x ↦ x • m ∈ F ((N * k * p + 1 : ℕ) : ℤ)) hx ?_
      (fun _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂)
    intro a ha b hb
    rcases hb with ⟨y, rfl⟩
    have hsm : (a * (y * L.s ^ j)) • m = a • (L.s ^ j • (y • m)) := by
      rw [← mul_smul, ← mul_smul]; congr 1
      rw [← L.s_pow_central j y, mul_assoc]
    rw [hsm]
    have h0 : y • m ∈ F 0 := ⟨0, by
      simp only [pow_zero, one_smul, zero_mul, Nat.cast_zero, add_zero]
      rw [L.GM_of_nonpos p q le_rfl]; trivial⟩
    have hj_mem : L.s ^ j • (y • m) ∈ F ((j * p : ℕ) : ℤ) := by
      simpa using hF_s 0 j (y • m) h0
    -- Write `i = t * L.ℓ + r0` with `r0 < L.ℓ`.
    let t := i / L.ℓ
    let r0 := i % L.ℓ
    have hi_eq : t * L.ℓ + r0 = i := by
      dsimp only [t, r0]; rw [mul_comm]; exact Nat.div_add_mod i L.ℓ
    have hr0_lt : r0 < L.ℓ := Nat.mod_lt i L.ℓ_pos
    have ha' : a ∈ L.I1Pow r0 * L.I1Pow (t * L.ℓ) := by
      rw [L.I1Pow_mul_I1Pow, add_comm, hi_eq]; exact ha
    have ha_F : a • (L.s ^ j • (y • m)) ∈
        F (((j * p + t * (q * L.ℓ + 1) + r0 * q : ℕ) : ℤ)) := by
      have h1 : L.I1Pow r0 • (L.I1Pow (t * L.ℓ) • F ((j * p : ℕ) : ℤ)) ≤
          F (((j * p + t * (q * L.ℓ + 1) + r0 * q : ℕ) : ℤ)) := by
        refine (Submodule.smul_mono le_rfl (hF_I1_t ((j * p : ℕ) : ℤ) (by positivity) t)).trans ?_
        exact (hF_I1 _ r0).trans (hF_anti (by push_cast; ring_nf; omega))
      apply h1
      rw [← Submodule.mul_smul]
      exact Submodule.smul_mem_smul ha' hj_mem
    -- Key arithmetic: `N * k * p + 1 ≤ j * p + t * (q * L.ℓ + 1) + r0 * q`!
    have hdeg_ge : N * k * p + 1 ≤ j * p + t * (q * L.ℓ + 1) + r0 * q := by
      have hij_nat : N * (p' * k + 1) ≤ q' * i + p' * j := by exact_mod_cast hij
      have ht_bound : i < t * L.ℓ + L.ℓ := by omega
      have hlin : p' * L.ℓ * (N * k * p) <
          p' * L.ℓ * (j * p + t * (q * L.ℓ + 1) + r0 * q) := by
        have hLHS_eq : p' * L.ℓ * (j * p + t * (q * L.ℓ + 1) + r0 * q) =
            p' * L.ℓ * p * j + p' * L.ℓ * q * (t * L.ℓ + r0) + p' * (t * L.ℓ) := by ring
        rw [hLHS_eq, hi_eq]
        have hstep1 : p' * (q * L.ℓ + 1) * i ≤
            p' * L.ℓ * q * i + p' * (t * L.ℓ) + p' * (L.ℓ - 1) := by
          have : i ≤ t * L.ℓ + (L.ℓ - 1) := by omega
          nlinarith
        have hstep2 : q' * L.ℓ * p * i ≤ p' * (q * L.ℓ + 1) * i :=
          Nat.mul_le_mul_right i (le_of_lt hgt)
        have hstep3 : L.ℓ * p * (N * (p' * k + 1)) ≤ L.ℓ * p * (q' * i + p' * j) :=
          Nat.mul_le_mul_left (L.ℓ * p) hij_nat
        have hstep4 : p' * (L.ℓ - 1) < L.ℓ * p * N := by
          dsimp only [N]
          have hp1 : 1 ≤ p := by omega
          have hsub : L.ℓ - 1 < L.ℓ * p :=
            lt_of_lt_of_le (Nat.sub_lt L.ℓ_pos Nat.one_pos) (Nat.le_mul_of_pos_right L.ℓ hp1)
          nlinarith
        nlinarith
      have hp'ell_pos : 0 < p' * L.ℓ := Nat.mul_pos hp'_pos L.ℓ_pos
      exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlin)
    exact hF_anti (by exact_mod_cast hdeg_ge) ha_F
  -- Deduce `∀ m : L.M, m ∈ F 1`, hence `s^R0 • M ≤ GM_{p,q}(p * R0 + 1)`, so `p / q ∈ E L`!
  have hall_F1 : ∀ m : L.M, m ∈ F 1 := fun m ↦ by
    have hmem : L.s ^ (N * k) • m ∈ F ((N * k * p + 1 : ℕ) : ℤ) :=
      hGM'_le_F (hiter N ⟨m, rfl⟩)
    obtain ⟨r, hr⟩ := hmem
    refine ⟨r + N * k, ?_⟩
    rw [pow_add, mul_smul]
    exact L.GM_antitone p q (by push_cast; ring_nf; omega) hr
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := L.R) (M := L.M)
  have hfind_r : ∀ z ∈ S, ∃ r : ℕ, L.s ^ r • z ∈ L.GM p q (1 + (r * p : ℕ)) :=
    fun z _ ↦ hall_F1 z
  choose r_z hr_z using hfind_r
  let R0 : ℕ := max 1 (S.attach.sup fun z ↦ r_z z.1 z.2)
  have hR0_pos : 0 < R0 := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hsR0_le : L.sPowSubmodule R0 ≤ L.GM p q ((p * R0 + 1 : ℕ) : ℤ) := by
    rintro _ ⟨m, rfl⟩
    have hm : m ∈ Submodule.span L.R (S : Set L.M) := by rw [hS]; trivial
    refine Submodule.span_induction
      (p := fun m _ ↦ L.s ^ R0 • m ∈ L.GM p q ((p * R0 + 1 : ℕ) : ℤ))
      ?_ ?_ ?_ ?_ hm
    · intro z hz
      have hle : r_z z hz ≤ R0 :=
        (Finset.le_sup (f := fun u : {x // x ∈ S} ↦ r_z u.1 u.2)
          (Finset.mem_attach S ⟨z, hz⟩)).trans (le_max_right _ _)
      have hpow : L.s ^ R0 = L.s ^ (R0 - r_z z hz) * L.s ^ (r_z z hz) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow, mul_smul]
      have h1 := L.smul_mem_GM p q (L.s_pow_mem_G p q (R0 - r_z z hz)) (hr_z z hz)
      have hdeg : ((p * R0 + 1 : ℕ) : ℤ) ≤
          ((p * (R0 - r_z z hz) : ℕ) : ℤ) + (1 + ((r_z z hz * p : ℕ) : ℤ)) := by
        push_cast
        have hsub : ((R0 - r_z z hz : ℕ) : ℤ) = (R0 : ℤ) - (r_z z hz : ℤ) :=
          Nat.cast_sub hle
        rw [hsub]; ring_nf; omega
      exact L.GM_antitone p q hdeg h1
    · simp
    · intro x y _ _ hx hy; rw [smul_add]; exact add_mem hx hy
    · intro a x _ hx
      rw [smul_smul, L.s_pow_central R0 a, ← smul_smul]
      have ha : a ∈ L.G p q 0 := by rw [L.G_of_nonpos p q le_rfl]; trivial
      simpa using L.smul_mem_GM p q ha hx
  exact hnotE ((L.rat_mem_E_iff (by omega) hq).mpr ⟨R0, hR0_pos, hsR0_le⟩)

/-! ### 4. Main Theorem: Existence of a Critical Slope -/

/-- **Gabber's Critical Slope Theorem**: for every `LocalDeformation`, there exist coprime `p, q`
with `1 ≤ q` and `2 * q < p`, and a homogeneous minimal prime `𝔮` of `Ann(GrMod p q)`
such that `grS p q ∉ 𝔮`, some `grGen p q t ∉ 𝔮`, the localized length `Lq` satisfies
`1 ≤ Lq` and `Lq * p ≤ L.ℓ`, and every element of `GrRing p q` is separable over `κ[T]`
modulo `𝔮`. -/
theorem exists_critical_slope :
    ∃ (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p),
      let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
      Nat.Coprime p q ∧
      ∃ (𝔮 : Ideal (L.GrRing p q))
        (h𝔮 : 𝔮 ∈ (Module.annihilator (L.GrRing p q) (L.GrMod p q)).minimalPrimes),
        have _ : 𝔮.IsPrime := h𝔮.1.1
        (∀ x ∈ 𝔮, ∀ n : ℕ, DirectSum.of (L.GrR p q) n (x n) ∈ 𝔮) ∧
        L.grS p q ∉ 𝔮 ∧
        (∃ t : Fin L.numGen, L.grGen p q t ∉ 𝔮) ∧
        (∃ Lq : ℕ, 1 ≤ Lq ∧ Lq * p ≤ L.ℓ ∧
          Module.length (Localization.AtPrime 𝔮)
            (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) = Lq) ∧
        (∀ x : L.GrRing p q, ∃ P : Polynomial (Polynomial L.κ),
          P.eval₂ (L.polyToGrRing p q hq (by omega)) x ∈ 𝔮 ∧
          P.derivative.eval₂ (L.polyToGrRing p q hq (by omega)) x ∉ 𝔮) := by
  classical
  -- `α = sSup (E L)` satisfies `2 < α ≤ L.ℓ`, `(0, α) ⊆ E L`, and `∀ x ≥ α, x ∉ E L`.
  have hE_nonempty : L.E.Nonempty := ⟨2, L.two_mem_E⟩
  have hE_bdd : BddAbove L.E := by
    refine ⟨(L.ℓ : ℝ), fun x hx ↦ ?_⟩
    by_contra hgt
    have hle : (L.ℓ : ℝ) ≤ x := le_of_not_ge hgt
    have hℓpos : (0 : ℝ) < (L.ℓ : ℝ) := by exact_mod_cast L.ℓ_pos
    exact L.ell_notMem_E (L.E_downward_closed hℓpos hle hx)
  let α : ℝ := sSup L.E
  have h2_lt_α : (2 : ℝ) < α := by
    obtain ⟨δ, hδ, hδE⟩ := L.E_open_right L.two_mem_E
    have hmem : (2 : ℝ) + δ / 2 ∈ L.E := hδE _ (by linarith) (by linarith)
    exact lt_of_lt_of_le (by linarith) (le_csSup hE_bdd hmem)
  have hα_pos : 0 < α := by linarith
  have hnotE_ge : ∀ x : ℝ, α ≤ x → x ∉ L.E := by
    intro x hx hxE
    obtain ⟨δ, hδ, hδE⟩ := L.E_open_right hxE
    have hmem : x + δ / 2 ∈ L.E := hδE _ (by linarith) (by linarith)
    have hle : x + δ / 2 ≤ α := le_csSup hE_bdd hmem
    linarith
  have hE_of_lt : ∀ x : ℝ, 0 < x → x < α → x ∈ L.E := by
    intro x hxpos hxlt
    obtain ⟨y, hyE, hxy⟩ := (lt_csSup_iff hE_bdd hE_nonempty).mp hxlt
    exact L.E_downward_closed hxpos hxy.le hyE
  -- Choose a rational `p / q ≥ α` with `Nat.Coprime p q`, `1 ≤ q`, `2 * q < p`,
  -- and `(L.ℓ * p) / (q * L.ℓ + 1) < α`.
  have hrat_choice : ∃ p q : ℕ, 1 ≤ q ∧ 2 * q < p ∧ Nat.Coprime p q ∧
      α ≤ (p : ℝ) / (q : ℝ) ∧ ((L.ℓ * p : ℕ) : ℝ) / ((q * L.ℓ + 1 : ℕ) : ℝ) < α := by
    by_cases hrat : ∃ r : ℚ, (r : ℝ) = α
    · obtain ⟨r, hr⟩ := hrat
      have hr_pos : 0 < r := by
        have : ((0 : ℚ) : ℝ) < (r : ℝ) := by simpa [hr] using hα_pos
        exact Rat.cast_lt.mp this
      have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      let p : ℕ := r.num.toNat
      let q : ℕ := r.den
      have hp_eq : (p : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
      have hq_pos : 1 ≤ q := r.den_pos
      have hcop : Nat.Coprime p q := by
        have := r.reduced
        rwa [← Int.natAbs_of_nonneg hnum_pos.le, ← hp_eq] at this
      have hpq_eq : (p : ℝ) / (q : ℝ) = α := by
        rw [← hr, Rat.cast_def, ← hp_eq]; rfl
      have h2q_lt_p : 2 * q < p := by
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        have : (2 : ℝ) * (q : ℝ) < (p : ℝ) := by
          rw [← lt_div_iff₀ hqR]; linarith
        exact_mod_cast this
      refine ⟨p, q, hq_pos, h2q_lt_p, hcop, hpq_eq.ge, ?_⟩
      have hden_pos : (0 : ℝ) < ((q * L.ℓ + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hden_pos, ← hpq_eq]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      rw [div_mul_eq_mul_div, lt_div_iff₀ hqR]
      push_cast; nlinarith
    · have hirr : Irrational α := by
        rw [Irrational]; simpa [Set.mem_range] using hrat
      have hε : 0 < α / (L.ℓ : ℝ) := div_pos hα_pos (by exact_mod_cast L.ℓ_pos)
      obtain ⟨p, q, hq_pos, hcop, hlt, hgap⟩ := exists_rat_above_of_irrational hα_pos hirr hε
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hα_le : α ≤ (p : ℝ) / (q : ℝ) := (le_div_iff₀ hqR).mpr (by linarith)
      have h2q_lt_p : 2 * q < p := by
        have : (2 : ℝ) * (q : ℝ) < (p : ℝ) := by nlinarith
        exact_mod_cast this
      have hgap_lt : ((L.ℓ * p : ℕ) : ℝ) / ((q * L.ℓ + 1 : ℕ) : ℝ) < α := by
        have hden_pos : (0 : ℝ) < ((q * L.ℓ + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hden_pos]
        have hℓR : (0 : ℝ) < (L.ℓ : ℝ) := by exact_mod_cast L.ℓ_pos
        have h1 : (L.ℓ : ℝ) * ((p : ℝ) - (q : ℝ) * α) < α := by
          have := (lt_div_iff₀ hℓR).mp hgap
          linarith
        push_cast; linarith
      exact ⟨p, q, hq_pos, h2q_lt_p, hcop, hα_le, hgap_lt⟩
  obtain ⟨p, q, hq, hpq, hcop, hα_le, hgap_lt⟩ := hrat_choice
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  have hnotE : ((p : ℝ) / (q : ℝ)) ∉ L.E := hnotE_ge _ hα_le
  -- Show Case 2 cannot hold, so there exists a minimal prime `𝔮` in Case 1!
  have hex_case1 : ∃ 𝔮 ∈ (Module.annihilator (L.GrRing p q) (L.GrMod p q)).minimalPrimes,
      L.grS p q ∉ 𝔮 ∧ ∃ t : Fin L.numGen, L.grGen p q t ∉ 𝔮 := by
    by_contra hnone
    push Not at hnone
    -- Pick a rational `p' / q'` strictly between `(L.ℓ * p) / (q * L.ℓ + 1)` and `α`.
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hgap_lt
    have hr_pos : 0 < r := by
      have h0 : (0 : ℝ) < ((L.ℓ * p : ℕ) : ℝ) / ((q * L.ℓ + 1 : ℕ) : ℝ) := by
        have h1 : 0 < L.ℓ * p := Nat.mul_pos L.ℓ_pos (by omega)
        positivity
      have : ((0 : ℚ) : ℝ) < (r : ℝ) := by simpa using lt_trans h0 hr_lo
      exact Rat.cast_lt.mp this
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    let p' : ℕ := r.num.toNat
    let q' : ℕ := r.den
    have hp'_eq : (p' : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    have hq'_pos : 1 ≤ q' := r.den_pos
    have hr_eq : (p' : ℝ) / (q' : ℝ) = (r : ℝ) := by
      rw [Rat.cast_def, ← hp'_eq]; rfl
    have hr_E : ((p' : ℝ) / (q' : ℝ)) ∈ L.E :=
      hE_of_lt _ (by rw [hr_eq]; exact_mod_cast hr_pos) (hr_eq.symm ▸ hr_hi)
    have hbound := L.gap_lemma_case2 hq hpq hnotE hnone p' q' hq'_pos hr_E
    have hlo' : ((L.ℓ * p : ℕ) : ℝ) / ((q * L.ℓ + 1 : ℕ) : ℝ) < (p' : ℝ) / (q' : ℝ) :=
      hr_eq.symm ▸ hr_lo
    have hden1 : (0 : ℝ) < ((q * L.ℓ + 1 : ℕ) : ℝ) := by positivity
    have hden2 : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
    rw [div_lt_div_iff₀ hden1 hden2] at hlo'
    have hlt_nat : q' * L.ℓ * p < p' * (q * L.ℓ + 1) := by
      have : ((q' * L.ℓ * p : ℕ) : ℝ) < ((p' * (q * L.ℓ + 1) : ℕ) : ℝ) := by
        push_cast at hlo' ⊢; linarith
      exact_mod_cast this
    omega
  obtain ⟨𝔮, h𝔮, hgrS, hgen⟩ := hex_case1
  obtain ⟨hhom, hLq, hsep⟩ := L.case1_of_minimalPrime hq hpq hcop 𝔮 h𝔮 hgrS hgen
  exact ⟨p, q, hq, hpq, hcop, 𝔮, h𝔮, hhom, hgrS, hgen, hLq, hsep⟩

end LocalDeformation

end PaperLib.Gabber
